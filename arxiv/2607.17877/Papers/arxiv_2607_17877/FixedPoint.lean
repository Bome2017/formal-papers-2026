module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Li, Zeyan Zhuang, Zixin Wang,
   Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief, "Task-Oriented Precoding for Edge
   Inference over Large-Scale MIMO Systems", arXiv:2607.17877 (v1),
   https://arxiv.org/abs/2607.17877. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17877.ResolventDefs
import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import PaperLib.Topology.MetricSpace.ThompsonContraction.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Fixed-Point Uniqueness, Convergence, and Sensitivity for the Resolvent System

Global Thompson-metric contraction, Algorithm 1 geometric convergence, MCR² deterministic-equivalent
equivalence, M-matrix invertibility, and real-analytic sensitivity ODE bounds for the coupled
resolvent fixed-point system (Section 4 and Appendix A of Hongru Li et al., *Task-Oriented
Precoding for Edge Inference over Large-Scale MIMO Systems*, `arXiv:2607.17877v1`), formalized
with standard Lean axioms.

## Main declarations

1. **Box absorption, Thompson contraction, and Algorithm 1 convergence**
   (`eq: de`, `alg:de fixed-point`):
   `fpStepReceive_ge_of_le`, `fpStepReceive_pos_and_le`, `fpStepTransmit_ge_of_le`,
   `fpStepTransmit_pos_and_le`, `resolventUpperBound`, `resolventLowerBound`, `alg1Step_pos`,
   `alg1Iterate_two_mem_box`, `existsUnique_isResolventFixedPoint`, `resolventDelta`,
   `resolventDeltaTilde`, `isResolventFixedPoint_resolventDelta`,
   `eq_resolventDelta_of_isResolventFixedPoint`, `tendsto_alg1Iterate_resolventFixedPoint`.
2. **MCR² fixed-point bridge** (`eq: de MCR2 equation`):
   `mcrOmegaTilde`, `trace_blockTxCorr_mul_mcrThetaTransmit`,
   `isMcrFixedPoint_iff_isResolventFixedPoint`, `existsUnique_isMcrFixedPoint`,
   `mcrDelta`, `mcrDeltaTilde`, `isMcrFixedPoint_mcrDelta`, `eq_mcrDelta_of_isMcrFixedPoint`,
   `tendsto_alg1Iterate_mcrFixedPoint`.
3. **M-matrix invertibility and sensitivity ODE** (`appendix-de-proof.tex` eqs. (66), (73)–(81)):
   `abs_mulVec_le_of_one_sub_nonneg`, `nonneg_mulVec_of_one_sub_nonneg`,
   `isUnit_one_sub_of_nonneg_mulVec_lt`, `resolventVec`, `resolventCoupling`,
   `resolventCoupling_nonneg`, `resolventCoupling_sq_le`, `resolventVec_pos`,
   `resolventDelta_identity_m_matrix`, `continuousAt_resolventDelta_pair`,
   `contDiffAt_resolventDelta_pair`, `hasDerivAt_resolventDelta_pair`, `resolventDelta_ode`,
   `resolventDelta_deriv_bounds`.
-/

public section

namespace Papers.arxiv_2607_17877

noncomputable section

open Filter Set
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Loewner Order, Box Bounds, and Thompson Contraction -/

private lemma smul_real_eq_coe_smul {m n : Type*} (r : ℝ) (A : Matrix m n ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private lemma posSemidef_real_smul {n : Type*} {r : ℝ} (hr : 0 ≤ r)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : ((r : ℂ) • A).PosSemidef :=
  smul_real_eq_coe_smul r A ▸ hA.smul hr

private lemma posDef_one_add_sum_smul {K : ℕ} {ι : Type*} [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) : (1 + ∑ k : Fin K, (δ k : ℂ) • Ω k).PosDef :=
  Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_sum Finset.univ fun k _ ↦ posSemidef_real_smul (hδ k) (hΩ k))

private lemma inv_real_smul {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (Y : Matrix n n ℂ) : (c • Y)⁻¹ = c⁻¹ • Y⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [smul_real_eq_coe_smul c Y, smul_real_eq_coe_smul c⁻¹ Y⁻¹]
    let _ : Invertible (c : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.mpr hc)
    by_cases hdet : IsUnit Y.det
    · rw [Matrix.inv_smul Y (c : ℂ) hdet, invOf_eq_inv, Complex.ofReal_inv]
    · have hcdet : ¬ IsUnit ((c : ℂ) • Y).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

private lemma posSemidef_le_l2_opNorm_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : A ≤ ‖A‖ • (1 : Matrix n n ℂ) := by
  by_cases hn : Nonempty n
  · rw [Matrix.le_iff, smul_real_eq_coe_smul]
    have hneg := hA.isHermitian.neg.posSemidef_sub_minEigenvalue_smul_one
    rw [hA.isHermitian.minEigenvalue_neg, ← hA.l2_opNorm_eq_maxEigenvalue] at hneg
    convert hneg using 1; ext i j; simp [sub_eq_add_neg, add_comm]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [Matrix.le_iff]
    convert Matrix.PosSemidef.zero using 1; ext i; exact isEmptyElim i

private lemma re_trace_mul_le_of_le {n : Type*} [Fintype n] {K X Y : Matrix n n ℂ}
    (hK : K.PosSemidef) (hXY : X ≤ Y) : (K * X).trace.re ≤ (K * Y).trace.re := by
  have h : 0 ≤ (K * (Y - X)).trace.re := by
    simpa using hK.re_trace_mul_nonneg (Matrix.le_iff.mp hXY)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h; linarith

private lemma re_trace_mul_real_smul {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (r : ℝ) :
    (A * (r • B)).trace.re = r * (A * B).trace.re := by
  rw [smul_real_eq_coe_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma smul_le_smul_of_nonneg_loewner {n : Type*} {c : ℝ} (hc : 0 ≤ c)
    {X Y : Matrix n n ℂ} (hXY : X ≤ Y) : c • X ≤ c • Y := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hXY).smul hc

private lemma sum_smul_le_norm_sum {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {δ : Fin K → ℝ} (hδ0 : ∀ k, 0 ≤ δ k) {U : ℝ} (hδU : ∀ k, δ k ≤ U) :
    ∑ k : Fin K, (δ k : ℂ) • Ω k ≤ (U * ∑ k : Fin K, ‖Ω k‖) • (1 : Matrix ι ι ℂ) := by
  calc ∑ k : Fin K, (δ k : ℂ) • Ω k
      = ∑ k : Fin K, δ k • Ω k :=
          Finset.sum_congr rfl fun k _ ↦ (smul_real_eq_coe_smul (δ k) (Ω k)).symm
    _ ≤ ∑ k : Fin K, U • (‖Ω k‖ • (1 : Matrix ι ι ℂ)) := Finset.sum_le_sum fun k _ ↦
        (smul_le_smul_of_nonneg_loewner (hδ0 k) (posSemidef_le_l2_opNorm_smul_one (hΩ k))).trans
          (by rw [Matrix.le_iff, ← sub_smul]
              exact (Matrix.PosDef.one.posSemidef.smul (norm_nonneg (Ω k))).smul
                (sub_nonneg.mpr (hδU k)))
    _ = (U * ∑ k : Fin K, ‖Ω k‖) • (1 : Matrix ι ι ℂ) := by
          simp only [smul_smul, ← Finset.sum_smul, ← Finset.mul_sum]

private lemma thetaReceive_le_inv_neg_smul_one {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {z : ℝ} (hz : z < 0) {δtilde : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde k) :
    thetaReceive Ω z δtilde ≤ (-z)⁻¹ • (1 : Matrix ιr ιr ℂ) := by
  have h1S : (1 : Matrix ιr ιr ℂ) ≤ 1 + ∑ k : Fin K, (δtilde k : ℂ) • Ω k := by
    rw [Matrix.le_iff, add_sub_cancel_left]
    exact Matrix.posSemidef_sum Finset.univ fun k _ ↦ posSemidef_real_smul (hδ k) (hΩ k)
  have hinv : (1 + ∑ k : Fin K, (δtilde k : ℂ) • Ω k)⁻¹ ≤ (1 : Matrix ιr ιr ℂ) := by
    simpa only [inv_one] using Matrix.PosDef.one.inv_le_inv h1S
  rw [thetaReceive_def, ← smul_real_eq_coe_smul, show (-z⁻¹ : ℝ) = (-z)⁻¹ by ring]
  exact smul_le_smul_of_nonneg_loewner (inv_nonneg.mpr (neg_pos.mpr hz).le) hinv

private lemma smul_one_le_thetaReceive {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {z : ℝ} (hz : z < 0) {δtilde : Fin K → ℝ} {U : ℝ}
    (hδ0 : ∀ k, 0 ≤ δtilde k) (hδU : ∀ k, δtilde k ≤ U) :
    (-z * (1 + U * ∑ k : Fin K, ‖Ω k‖))⁻¹ • (1 : Matrix ιr ιr ℂ) ≤
      thetaReceive Ω z δtilde := by
  have hS := posDef_one_add_sum_smul hΩ hδ0
  have hSle : 1 + ∑ k : Fin K, (δtilde k : ℂ) • Ω k ≤
      (1 + U * ∑ k : Fin K, ‖Ω k‖) • (1 : Matrix ιr ιr ℂ) := by
    rw [add_smul, one_smul]; exact add_le_add_right (sum_smul_le_norm_sum hΩ hδ0 hδU) 1
  have hinv := hS.inv_le_inv hSle
  rw [inv_real_smul, inv_one] at hinv
  have hscale := smul_le_smul_of_nonneg_loewner (inv_nonneg.mpr (neg_pos.mpr hz).le) hinv
  rw [thetaReceive_def, ← smul_real_eq_coe_smul, show (-z⁻¹ : ℝ) = (-z)⁻¹ by ring]
  rwa [smul_smul, ← mul_inv] at hscale

/-- Lower bound on `fpStepReceive` when `0 ≤ δtilde k ≤ U` for all `k`. -/
theorem fpStepReceive_ge_of_le {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {M : Fin K → ℕ} {z : ℝ} (hz : z < 0)
    {δtilde : Fin K → ℝ} {U : ℝ} (hδ0 : ∀ k, 0 ≤ δtilde k) (hδU : ∀ k, δtilde k ≤ U)
    (k : Fin K) :
    (-z * (1 + U * ∑ l : Fin K, ‖Ω l‖) * (M k : ℝ))⁻¹ * (Ω k).trace.re ≤
      fpStepReceive Ω M z δtilde k := by
  have hle := re_trace_mul_le_of_le (hΩ k) (smul_one_le_thetaReceive hΩ hz hδ0 hδU)
  rw [re_trace_mul_real_smul, Matrix.mul_one] at hle
  rw [fpStepReceive_apply]
  calc (-z * (1 + U * ∑ l : Fin K, ‖Ω l‖) * (M k : ℝ))⁻¹ * (Ω k).trace.re
      = (M k : ℝ)⁻¹ * ((-z * (1 + U * ∑ l : Fin K, ‖Ω l‖))⁻¹ * (Ω k).trace.re) := by
          rw [mul_inv, mul_inv]; ring
    _ ≤ (M k : ℝ)⁻¹ * (Ω k * thetaReceive Ω z δtilde).trace.re :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma fpStepTransmit_eq {K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Fin K → Matrix ι ι ℂ) (M : Fin K → ℕ) (z : ℝ) (δ : Fin K → ℝ) (k : Fin K) :
    fpStepTransmit Ω M z δ k = fpStepReceive Ω M z δ k := by
  rw [fpStepTransmit_apply, fpStepReceive_apply, thetaTransmit_def, thetaReceive_def]

/-- Lower bound on `fpStepTransmit` when `0 ≤ δ k ≤ U` for all `k`. -/
theorem fpStepTransmit_ge_of_le {K : ℕ} {ιt : Type*} [Fintype ιt] [DecidableEq ιt]
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    {M : Fin K → ℕ} {z : ℝ} (hz : z < 0)
    {δ : Fin K → ℝ} {U : ℝ} (hδ0 : ∀ k, 0 ≤ δ k) (hδU : ∀ k, δ k ≤ U)
    (k : Fin K) :
    (-z * (1 + U * ∑ l : Fin K, ‖Ωtilde l‖) * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re ≤
      fpStepTransmit Ωtilde M z δ k := by
  rw [fpStepTransmit_eq]; exact fpStepReceive_ge_of_le hΩt hz hδ0 hδU k

/-- Positivity and uniform upper bound for `fpStepReceive` on nonnegative vectors. -/
theorem fpStepReceive_pos_and_le {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0)
    {δtilde : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δtilde k) (k : Fin K) :
    0 < fpStepReceive Ω M z δtilde k ∧
      fpStepReceive Ω M z δtilde k ≤ (-z * (M k : ℝ))⁻¹ * (Ω k).trace.re := by
  let U := Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ δtilde
  have hδU : ∀ l, δtilde l ≤ U := fun l ↦ Finset.le_sup' δtilde (Finset.mem_univ l)
  have hU0 : 0 ≤ U := (hδ k).trans (hδU k)
  have hα : 0 < 1 + U * ∑ l : Fin K, ‖Ω l‖ := by
    linarith [mul_nonneg hU0 (Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ norm_nonneg (Ω l))]
  have hlow_pos : 0 < (-z * (1 + U * ∑ l : Fin K, ‖Ω l‖) * (M k : ℝ))⁻¹ * (Ω k).trace.re :=
    mul_pos (inv_pos.mpr (mul_pos (mul_pos (neg_pos.mpr hz) hα) (Nat.cast_pos.mpr (hM k))))
      (hΩ_tr k)
  have hup := re_trace_mul_le_of_le (hΩ k) (thetaReceive_le_inv_neg_smul_one hΩ hz hδ)
  rw [re_trace_mul_real_smul, Matrix.mul_one] at hup
  refine ⟨lt_of_lt_of_le hlow_pos (fpStepReceive_ge_of_le hΩ hz hδ hδU k), ?_⟩
  rw [fpStepReceive_apply]
  calc (M k : ℝ)⁻¹ * (Ω k * thetaReceive Ω z δtilde).trace.re
      ≤ (M k : ℝ)⁻¹ * ((-z)⁻¹ * (Ω k).trace.re) :=
          mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (-z * (M k : ℝ))⁻¹ * (Ω k).trace.re := by rw [mul_inv]; ring

/-- Positivity and uniform upper bound for `fpStepTransmit` on nonnegative vectors. -/
theorem fpStepTransmit_pos_and_le {K : ℕ} {ιt : Type*} [Fintype ιt] [DecidableEq ιt]
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) (k : Fin K) :
    0 < fpStepTransmit Ωtilde M z δ k ∧
      fpStepTransmit Ωtilde M z δ k ≤ (-z * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re := by
  rw [fpStepTransmit_eq]; exact fpStepReceive_pos_and_le hΩt hΩt_tr hM hz hδ k

/-- Uniform upper box bound for iterates of the resolvent fixed-point map. -/
def resolventUpperBound {K : ℕ} [NeZero K] {ιr ιt : Type*} [Fintype ιr] [Fintype ιt]
    (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ)
    (M : Fin K → ℕ) (z : ℝ) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty fun k ↦ (-z * (M k : ℝ))⁻¹ * (Ω k).trace.re)
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ (-z * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re)

/-- Definitional expansion of `resolventUpperBound`. -/
theorem resolventUpperBound_def {K : ℕ} [NeZero K] {ιr ιt : Type*} [Fintype ιr] [Fintype ιt]
    (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ) (M : Fin K → ℕ) (z : ℝ) :
    resolventUpperBound Ω Ωtilde M z =
      max (Finset.univ.sup' Finset.univ_nonempty fun k ↦ (-z * (M k : ℝ))⁻¹ * (Ω k).trace.re)
        (Finset.univ.sup' Finset.univ_nonempty fun k ↦
          (-z * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re) := by rfl

/-- Uniform lower box bound for iterates of the resolvent fixed-point map. -/
def resolventLowerBound {K : ℕ} [NeZero K] {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ)
    (M : Fin K → ℕ) (z : ℝ) : ℝ :=
  let U := resolventUpperBound Ω Ωtilde M z
  let αr := 1 + U * ∑ l : Fin K, ‖Ω l‖
  let αt := 1 + U * ∑ l : Fin K, ‖Ωtilde l‖
  min (Finset.univ.inf' Finset.univ_nonempty fun k ↦ (-z * αr * (M k : ℝ))⁻¹ * (Ω k).trace.re)
    (Finset.univ.inf' Finset.univ_nonempty fun k ↦ (-z * αt * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re)

/-- Definitional expansion of `resolventLowerBound`. -/
theorem resolventLowerBound_def {K : ℕ} [NeZero K] {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt] (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ)
    (M : Fin K → ℕ) (z : ℝ) :
    resolventLowerBound Ω Ωtilde M z =
      let U := resolventUpperBound Ω Ωtilde M z
      min (Finset.univ.inf' Finset.univ_nonempty fun k ↦
            (-z * (1 + U * ∑ l, ‖Ω l‖) * (M k : ℝ))⁻¹ * (Ω k).trace.re)
        (Finset.univ.inf' Finset.univ_nonempty fun k ↦
            (-z * (1 + U * ∑ l, ‖Ωtilde l‖) * (M k : ℝ))⁻¹ * (Ωtilde k).trace.re) := by rfl

/-- Positivity of `resolventUpperBound`. -/
theorem resolventUpperBound_pos {K : ℕ} [NeZero K] {ιr ιt : Type*} [Fintype ιr] [Fintype ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    0 < resolventUpperBound Ω Ωtilde M z := by
  rw [resolventUpperBound_def]
  have h0 : 0 < (-z * (M 0 : ℝ))⁻¹ * (Ω 0).trace.re :=
    mul_pos (inv_pos.mpr (mul_pos (neg_pos.mpr hz) (Nat.cast_pos.mpr (hM 0)))) (hΩ_tr 0)
  exact lt_of_lt_of_le (h0.trans_le (Finset.le_sup'
    (f := fun k ↦ (-z * (M k : ℝ))⁻¹ * (Ω k).trace.re) (Finset.mem_univ 0))) (le_max_left _ _)

/-- Positivity and upper comparability `0 < L ≤ U` for `resolventLowerBound` and
`resolventUpperBound`. -/
theorem resolventLowerBound_pos_and_le {K : ℕ} [NeZero K] {ιr ιt : Type*} [Fintype ιr]
    [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    0 < resolventLowerBound Ω Ωtilde M z ∧
      resolventLowerBound Ω Ωtilde M z ≤ resolventUpperBound Ω Ωtilde M z := by
  set U := resolventUpperBound Ω Ωtilde M z
  have hU : 0 < U := resolventUpperBound_pos hΩ_tr hM hz
  set αr := 1 + U * ∑ l : Fin K, ‖Ω l‖
  set αt := 1 + U * ∑ l : Fin K, ‖Ωtilde l‖
  have hαr : 1 ≤ αr := le_add_of_nonneg_right
    (mul_nonneg hU.le (Finset.sum_nonneg fun l _ ↦ norm_nonneg (Ω l)))
  have hαt : 1 ≤ αt := le_add_of_nonneg_right
    (mul_nonneg hU.le (Finset.sum_nonneg fun l _ ↦ norm_nonneg (Ωtilde l)))
  rw [resolventLowerBound_def]
  refine ⟨lt_min ?_ ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]; intro k _
    exact mul_pos (inv_pos.mpr (mul_pos (mul_pos (neg_pos.mpr hz) (by linarith))
      (Nat.cast_pos.mpr (hM k)))) (hΩ_tr k)
  · rw [Finset.lt_inf'_iff]; intro k _
    exact mul_pos (inv_pos.mpr (mul_pos (mul_pos (neg_pos.mpr hz) (by linarith))
      (Nat.cast_pos.mpr (hM k)))) (hΩt_tr k)
  · refine (min_le_left _ _).trans ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin K))).trans ?_)
    have hmz : 0 < -z * (M 0 : ℝ) := mul_pos (neg_pos.mpr hz) (Nat.cast_pos.mpr (hM 0))
    have hinv : (-z * αr * (M 0 : ℝ))⁻¹ ≤ (-z * (M 0 : ℝ))⁻¹ :=
      inv_anti₀ hmz (by rw [show -z * αr * (M 0 : ℝ) = (-z * (M 0 : ℝ)) * αr by ring]
                        exact le_mul_of_one_le_right hmz.le hαr)
    rw [resolventUpperBound_def]
    exact (mul_le_mul_of_nonneg_right hinv (hΩ_tr 0).le).trans ((Finset.le_sup'
      (f := fun k ↦ (-z * (M k : ℝ))⁻¹ * (Ω k).trace.re) (Finset.mem_univ 0)).trans
      (le_max_left _ _))

/-- `alg1Step` preserves coordinatewise strict positivity. -/
theorem alg1Step_pos {K : ℕ} {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0)
    {p : (Fin K → ℝ) × (Fin K → ℝ)} (hp1 : ∀ k, 0 ≤ p.1 k) (hp2 : ∀ k, 0 ≤ p.2 k) (k : Fin K) :
    0 < (alg1Step Ω Ωtilde M z p).1 k ∧ 0 < (alg1Step Ω Ωtilde M z p).2 k := by
  rw [alg1Step_apply]
  exact ⟨(fpStepReceive_pos_and_le hΩ hΩ_tr hM hz hp2 k).1,
    (fpStepTransmit_pos_and_le hΩt hΩt_tr hM hz hp1 k).1⟩

private lemma alg1Step_le_upperBound {K : ℕ} [NeZero K] {ιr ιt : Type*} [Fintype ιr]
    [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0)
    {p : (Fin K → ℝ) × (Fin K → ℝ)} (hp1 : ∀ k, 0 ≤ p.1 k) (hp2 : ∀ k, 0 ≤ p.2 k) (k : Fin K) :
    (alg1Step Ω Ωtilde M z p).1 k ≤ resolventUpperBound Ω Ωtilde M z ∧
      (alg1Step Ω Ωtilde M z p).2 k ≤ resolventUpperBound Ω Ωtilde M z := by
  rw [alg1Step_apply, resolventUpperBound_def]
  exact ⟨(fpStepReceive_pos_and_le hΩ hΩ_tr hM hz hp2 k).2.trans
      ((Finset.le_sup' (f := fun l ↦ (-z * (M l : ℝ))⁻¹ * (Ω l).trace.re)
        (Finset.mem_univ k)).trans (le_max_left _ _)),
    (fpStepTransmit_pos_and_le hΩt hΩt_tr hM hz hp1 k).2.trans
      ((Finset.le_sup' (f := fun l ↦ (-z * (M l : ℝ))⁻¹ * (Ωtilde l).trace.re)
        (Finset.mem_univ k)).trans (le_max_right _ _))⟩

/-- If both coordinates lie in `[0, U]`, `alg1Step` maps into `[L, U]`. -/
theorem alg1Step_mem_box_of_le_upperBound {K : ℕ} [NeZero K] {ιr ιt : Type*} [Fintype ιr]
    [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0)
    {p : (Fin K → ℝ) × (Fin K → ℝ)}
    (hp1 : ∀ k, 0 ≤ p.1 k ∧ p.1 k ≤ resolventUpperBound Ω Ωtilde M z)
    (hp2 : ∀ k, 0 ≤ p.2 k ∧ p.2 k ≤ resolventUpperBound Ω Ωtilde M z) (k : Fin K) :
    (alg1Step Ω Ωtilde M z p).1 k ∈
        Icc (resolventLowerBound Ω Ωtilde M z) (resolventUpperBound Ω Ωtilde M z) ∧
      (alg1Step Ω Ωtilde M z p).2 k ∈
        Icc (resolventLowerBound Ω Ωtilde M z) (resolventUpperBound Ω Ωtilde M z) := by
  have hup := alg1Step_le_upperBound hΩ hΩ_tr hΩt hΩt_tr hM hz
    (fun l ↦ (hp1 l).1) (fun l ↦ (hp2 l).1) k
  rw [alg1Step_apply] at hup ⊢; rw [resolventLowerBound_def]
  exact ⟨⟨(min_le_left _ _).trans ((Finset.inf'_le
      (fun l ↦ (-z * (1 + resolventUpperBound Ω Ωtilde M z * ∑ m, ‖Ω m‖) * (M l : ℝ))⁻¹ *
        (Ω l).trace.re) (Finset.mem_univ k)).trans
      (fpStepReceive_ge_of_le hΩ hz (fun l ↦ (hp2 l).1) (fun l ↦ (hp2 l).2) k)), hup.1⟩,
    ⟨(min_le_right _ _).trans ((Finset.inf'_le
      (fun l ↦ (-z * (1 + resolventUpperBound Ω Ωtilde M z * ∑ m, ‖Ωtilde m‖) * (M l : ℝ))⁻¹ *
        (Ωtilde l).trace.re) (Finset.mem_univ k)).trans
      (fpStepTransmit_ge_of_le hΩt hz (fun l ↦ (hp1 l).1) (fun l ↦ (hp1 l).2) k)), hup.2⟩⟩

/-- Every `t ≥ 2` iterate of `alg1Iterate` from nonnegative initial points stays in `[L, U]`. -/
theorem alg1Iterate_two_mem_box {K : ℕ} [NeZero K] {ιr ιt : Type*} [Fintype ιr] [DecidableEq ιr]
    [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0)
    {δ₀ δtilde₀ : Fin K → ℝ} (hδ₀ : ∀ k, 0 ≤ δ₀ k) (hδt₀ : ∀ k, 0 ≤ δtilde₀ k)
    {t : ℕ} (ht : 2 ≤ t) (k : Fin K) :
    (alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ t).1 k ∈
        Icc (resolventLowerBound Ω Ωtilde M z) (resolventUpperBound Ω Ωtilde M z) ∧
      (alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ t).2 k ∈
        Icc (resolventLowerBound Ω Ωtilde M z) (resolventUpperBound Ω Ωtilde M z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hL0 := (resolventLowerBound_pos_and_le hΩ_tr hΩt_tr hM hz).1.le
  suffices hgen : ∀ n l,
      (alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ (n + 2)).1 l ∈
          Icc (resolventLowerBound Ω Ωtilde M z) (resolventUpperBound Ω Ωtilde M z) ∧
        (alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ (n + 2)).2 l ∈
          Icc (resolventLowerBound Ω Ωtilde M z) (resolventUpperBound Ω Ωtilde M z) from hgen m k
  intro n; induction n with
  | zero =>
    intro l
    have h1p := alg1Step_pos hΩ hΩ_tr hΩt hΩt_tr hM hz (p := (δ₀, δtilde₀)) hδ₀ hδt₀
    have h1u := alg1Step_le_upperBound hΩ hΩ_tr hΩt hΩt_tr hM hz (p := (δ₀, δtilde₀)) hδ₀ hδt₀
    simpa [alg1Iterate_succ, alg1Iterate_zero] using alg1Step_mem_box_of_le_upperBound
      hΩ hΩ_tr hΩt hΩt_tr hM hz (fun j ↦ ⟨(h1p j).1.le, (h1u j).1⟩)
      (fun j ↦ ⟨(h1p j).2.le, (h1u j).2⟩) l
  | succ n ih =>
    intro l; rw [show n + 1 + 2 = (n + 2) + 1 by omega, alg1Iterate_succ]
    exact alg1Step_mem_box_of_le_upperBound hΩ hΩ_tr hΩt hΩt_tr hM hz
      (fun j ↦ ⟨hL0.trans (ih j).1.1, (ih j).1.2⟩)
      (fun j ↦ ⟨hL0.trans (ih j).2.1, (ih j).2.2⟩) l

private lemma loewner_one_add_le_alpha_mul {n : Type*} [DecidableEq n]
    {B B' : Matrix n n ℂ} {Λ r : ℝ} (hΛ : 0 ≤ Λ) (hr : 0 ≤ r)
    (hB'Λ : B' ≤ Λ • (1 : Matrix n n ℂ)) (hBB' : B ≤ Real.exp r • B') :
    1 + B ≤ (1 + (Λ / (1 + Λ)) * (Real.exp r - 1)) • ((1 : Matrix n n ℂ) + B') := by
  have h1Λ : 0 < 1 + Λ := by linarith
  have hexp : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr)
  set α := 1 + (Λ / (1 + Λ)) * (Real.exp r - 1)
  have h1 : α - 1 = ((Real.exp r - 1) * (1 + Λ)⁻¹) * Λ := by simp only [α]; field_simp; ring
  have h2 : α - Real.exp r = -((Real.exp r - 1) * (1 + Λ)⁻¹) := by
    simp only [α]; field_simp; ring
  have hdiff : α • ((1 : Matrix n n ℂ) + B') - (1 + Real.exp r • B') =
      ((Real.exp r - 1) * (1 + Λ)⁻¹) • (Λ • (1 : Matrix n n ℂ) - B') := by
    calc α • ((1 : Matrix n n ℂ) + B') - (1 + Real.exp r • B')
        = (α - 1) • (1 : Matrix n n ℂ) + (α - Real.exp r) • B' := by
          rw [smul_add, sub_smul, sub_smul, one_smul]; abel
      _ = ((Real.exp r - 1) * (1 + Λ)⁻¹) • (Λ • (1 : Matrix n n ℂ) - B') := by
          rw [h1, h2, smul_sub, ← smul_assoc, neg_smul, sub_eq_add_neg]; rfl
  have hpos1 : (α • ((1 : Matrix n n ℂ) + B') - (1 + Real.exp r • B')).PosSemidef := by
    rw [hdiff]; exact (Matrix.le_iff.mp hB'Λ).smul (mul_nonneg hexp (inv_nonneg.mpr h1Λ.le))
  have hpos2 : (1 + Real.exp r • B' - (1 + B)).PosSemidef := by
    rw [show (1 : Matrix n n ℂ) + Real.exp r • B' - (1 + B) = Real.exp r • B' - B by abel]
    exact Matrix.le_iff.mp hBB'
  rw [Matrix.le_iff]; convert hpos1.add hpos2 using 1; abel

private lemma sum_smul_le_exp_mul {K : ℕ} {ι : Type*}
    {Ω : Fin K → Matrix ι ι ℂ} (hΩ : ∀ k, (Ω k).PosSemidef)
    {δ δ' : Fin K → ℝ} {r : ℝ} (hle : ∀ k, δ k ≤ Real.exp r * δ' k) :
    ∑ k : Fin K, (δ k : ℂ) • Ω k ≤ Real.exp r • ∑ k : Fin K, (δ' k : ℂ) • Ω k := by
  rw [Matrix.le_iff, smul_real_eq_coe_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  have hcoef : ((Real.exp r : ℂ) * (δ' k : ℂ) - (δ k : ℂ)) =
      ((Real.exp r * δ' k - δ k : ℝ) : ℂ) := by push_cast; rfl
  rw [smul_smul, ← sub_smul, hcoef]
  exact posSemidef_real_smul (sub_nonneg.mpr (hle k)) (hΩ k)

private lemma thompsonDist_fpStepReceive_le {K : ℕ} {ιr : Type*} [Fintype ιr] [DecidableEq ιr]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0)
    {L U Λ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ) (hUΛ : U * ∑ k : Fin K, ‖Ω k‖ ≤ Λ)
    {δtilde δtilde' : Fin K → ℝ}
    (h1 : δtilde ∈ Metric.piIccBox (Fin K) L U)
    (h2 : δtilde' ∈ Metric.piIccBox (Fin K) L U) :
    Metric.thompsonDist (fpStepReceive Ω M z δtilde) (fpStepReceive Ω M z δtilde') ≤
      Real.log (1 + (Λ / (1 + Λ)) * (Real.exp (Metric.thompsonDist δtilde δtilde') - 1)) := by
  have hp1 : δtilde ∈ Metric.PosOrthant (Fin K) := Metric.piIccBox_subset_posOrthant hL h1
  have hp2 : δtilde' ∈ Metric.PosOrthant (Fin K) := Metric.piIccBox_subset_posOrthant hL h2
  set r := Metric.thompsonDist δtilde δtilde'
  have hr : 0 ≤ r := Metric.thompsonDist_nonneg hp1 hp2
  set α := 1 + (Λ / (1 + Λ)) * (Real.exp r - 1)
  have hα1 : 1 ≤ α := le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hΛ (by linarith)) (sub_nonneg.mpr (Real.one_le_exp hr)))
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hsand1 := (Metric.thompsonDist_le_iff_exp_mul hp1 hp2 hr).mp le_rfl
  have hsand2 := (Metric.thompsonDist_le_iff_exp_mul hp2 hp1 hr).mp
    (by rw [Metric.thompsonDist_comm])
  have hBΛ : ∀ {v : Fin K → ℝ}, v ∈ Metric.piIccBox (Fin K) L U →
      ∑ k : Fin K, (v k : ℂ) • Ω k ≤ Λ • (1 : Matrix ιr ιr ℂ) := fun {v} hv ↦ by
    refine (sum_smul_le_norm_sum hΩ (fun k ↦ (Metric.piIccBox_subset_posOrthant hL hv k).le)
      fun k ↦ (Metric.mem_piIccBox_iff.mp hv k).2).trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hUΛ)
  have hinv12 := (posDef_one_add_sum_smul hΩ fun k ↦ (hp1 k).le).inv_le_inv
    (loewner_one_add_le_alpha_mul hΛ hr (hBΛ h2) (sum_smul_le_exp_mul hΩ fun k ↦ (hsand1 k).2))
  have hinv21 := (posDef_one_add_sum_smul hΩ fun k ↦ (hp2 k).le).inv_le_inv
    (loewner_one_add_le_alpha_mul hΛ hr (hBΛ h1) (sum_smul_le_exp_mul hΩ fun k ↦ (hsand2 k).2))
  rw [inv_real_smul] at hinv12 hinv21
  have hθle : ∀ {u v : Fin K → ℝ},
      α⁻¹ • (1 + ∑ k, (v k : ℂ) • Ω k)⁻¹ ≤ (1 + ∑ k, (u k : ℂ) • Ω k)⁻¹ → ∀ k : Fin K,
      α⁻¹ * fpStepReceive Ω M z v k ≤ fpStepReceive Ω M z u k := by
    intro u v hinv k
    have hnz : (0 : ℝ) ≤ -z⁻¹ := by
      rw [show (-z⁻¹ : ℝ) = (-z)⁻¹ by ring]
      exact inv_nonneg.mpr (neg_pos.mpr hz).le
    have hθinv : α⁻¹ • thetaReceive Ω z v ≤ thetaReceive Ω z u := by
      rw [thetaReceive_def, thetaReceive_def, ← smul_real_eq_coe_smul, ← smul_real_eq_coe_smul,
        smul_comm α⁻¹ (-z⁻¹ : ℝ)]
      exact smul_le_smul_of_nonneg_loewner hnz hinv
    have htr := re_trace_mul_le_of_le (hΩ k) hθinv
    rw [re_trace_mul_real_smul] at htr
    have hmul := mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr (Nat.cast_nonneg (M k)))
    simpa only [fpStepReceive_apply, mul_left_comm] using hmul
  have hf1 : (fpStepReceive Ω M z δtilde) ∈ Metric.PosOrthant (Fin K) := fun k ↦
    (fpStepReceive_pos_and_le hΩ hΩ_tr hM hz (fun j ↦ (hp1 j).le) k).1
  have hf2 : (fpStepReceive Ω M z δtilde') ∈ Metric.PosOrthant (Fin K) := fun k ↦
    (fpStepReceive_pos_and_le hΩ hΩ_tr hM hz (fun j ↦ (hp2 j).le) k).1
  rw [Metric.thompsonDist_le_iff_exp_mul hf1 hf2 (Real.log_nonneg hα1), Real.exp_neg,
    Real.exp_log hα0]
  intro k
  refine ⟨hθle hinv12 k, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hθle hinv21 k) hα0.le
  rwa [← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul] at hmul

private lemma log_one_add_mul_exp_sub_one_le {θ T r : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hT : 0 < T) (hr0 : 0 ≤ r) (hrT : r ≤ T) :
    let c := Real.log (1 + θ * (Real.exp T - 1)) / T
    c ∈ Ico (0 : ℝ) 1 ∧ Real.log (1 + θ * (Real.exp r - 1)) ≤ c * r := by
  intro c
  have heT : 0 < Real.exp T - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hT)
  have hge : 1 ≤ 1 + θ * (Real.exp T - 1) := le_add_of_nonneg_right (mul_nonneg hθ0 heT.le)
  have hlt : 1 + θ * (Real.exp T - 1) < Real.exp T := by nlinarith
  refine ⟨⟨div_nonneg (Real.log_nonneg hge) hT.le, (div_lt_one hT).mpr
    (by simpa [Real.log_exp] using Real.log_lt_log (lt_of_lt_of_le zero_lt_one hge) hlt)⟩, ?_⟩
  set g : ℝ → ℝ := fun x ↦ (1 - θ) * Real.exp (-c * x) + θ * Real.exp ((1 - c) * x)
  have hcT : Real.exp (c * T) = 1 + θ * (Real.exp T - 1) := by
    simp only [c, div_mul_cancel₀ _ hT.ne']; exact Real.exp_log (lt_of_lt_of_le zero_lt_one hge)
  have hgT : g T = 1 := by
    have h1 : Real.exp (-c * T) = (1 + θ * (Real.exp T - 1))⁻¹ := by
      rw [neg_mul, Real.exp_neg, hcT]
    have h2 : Real.exp ((1 - c) * T) = Real.exp T * (1 + θ * (Real.exp T - 1))⁻¹ := by
      rw [sub_mul, one_mul, Real.exp_sub, hcT, div_eq_mul_inv]
    simp only [g, h1, h2]; have hne : 1 + θ * (Real.exp T - 1) ≠ 0 := by linarith
    field_simp; ring
  let t := r / T
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hT).mpr hrT)
  have hc1 := convexOn_exp.2 (Set.mem_univ (-c * 0)) (Set.mem_univ (-c * T))
    h1t (div_nonneg hr0 hT.le) (sub_add_cancel 1 t)
  have hc2 := convexOn_exp.2 (Set.mem_univ ((1 - c) * 0)) (Set.mem_univ ((1 - c) * T))
    h1t (div_nonneg hr0 hT.le) (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hc1 hc2
  rw [show (1 - t) * (-c * 0) + t * (-c * T) = -c * r by dsimp [t]; field_simp [hT.ne']; ring]
    at hc1
  rw [show (1 - t) * ((1 - c) * 0) + t * ((1 - c) * T) = (1 - c) * r by
    dsimp [t]; field_simp [hT.ne']; ring] at hc2
  have hgr : g r ≤ 1 := by
    have hg0 : g 0 = 1 := by simp [g]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hc1 (sub_nonneg.mpr hθ1.le))
      (mul_le_mul_of_nonneg_left hc2 hθ0)
    calc g r ≤ (1 - t) * g 0 + t * g T := hcomb.trans_eq (by simp only [g]; ring)
      _ = 1 := by rw [hg0, hgT]; ring
  have hmul : 1 + θ * (Real.exp r - 1) ≤ Real.exp (c * r) := by
    have hsub : Real.exp (c * r) * Real.exp (-c * r) = 1 := by
      rw [← Real.exp_add, show c * r + -c * r = 0 by ring, Real.exp_zero]
    have hadd : Real.exp (c * r) * Real.exp ((1 - c) * r) = Real.exp r := by
      rw [← Real.exp_add, show c * r + (1 - c) * r = r by ring]
    have heq : 1 + θ * (Real.exp r - 1) = Real.exp (c * r) * g r :=
      calc 1 + θ * (Real.exp r - 1)
          = (1 - θ) * (Real.exp (c * r) * Real.exp (-c * r)) +
              θ * (Real.exp (c * r) * Real.exp ((1 - c) * r)) := by rw [hsub, hadd]; ring
        _ = Real.exp (c * r) * g r := by simp only [g]; ring
    rw [heq]; nlinarith [Real.exp_pos (c * r)]
  simpa [Real.log_exp] using Real.log_le_log
    (by linarith [mul_nonneg hθ0 (sub_nonneg.mpr (Real.one_le_exp hr0))]) hmul

private lemma thompson_contraction_setup {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    let L := resolventLowerBound Ω Ωtilde M z
    let U := resolventUpperBound Ω Ωtilde M z
    let Box := Metric.sumElimBox (Metric.piIccBox (Fin K) L U) (Metric.piIccBox (Fin K) L U)
    let P : (Fin K ⊕ Fin K → ℝ) → (Fin K ⊕ Fin K → ℝ) :=
      fun w ↦ Sum.elim (fpStepReceive Ω M z (w ∘ Sum.inr)) (fpStepTransmit Ωtilde M z (w ∘ Sum.inl))
    ∃ c ∈ Ico (0 : ℝ) 1,
      ∃ wstar ∈ Metric.PosOrthant (Fin K ⊕ Fin K), P wstar = wstar ∧ wstar ∈ Box ∧
        (∀ y ∈ Metric.PosOrthant (Fin K ⊕ Fin K), P y = y → y = wstar) ∧
        (∀ w₀ ∈ Metric.PosOrthant (Fin K ⊕ Fin K),
          Tendsto (fun n ↦ P^[n] w₀) atTop (𝓝 wstar) ∧
          ∀ n : ℕ, 2 ≤ n →
            Metric.thompsonDist (P^[n] w₀) wstar ≤ c ^ (n - 2) * Real.log (U / L)) := by
  intro L U Box P
  obtain ⟨hL_pos, hLU⟩ := resolventLowerBound_pos_and_le hΩ_tr hΩt_tr hM hz
  have hU_pos : 0 < U := lt_of_lt_of_le hL_pos hLU
  let Λ := U * max (∑ k : Fin K, ‖Ω k‖) (∑ k : Fin K, ‖Ωtilde k‖)
  have hΛ : 0 ≤ Λ := mul_nonneg hU_pos.le
    (le_trans (Finset.sum_nonneg fun k _ ↦ norm_nonneg (Ω k)) (le_max_left _ _))
  let θ := Λ / (1 + Λ)
  have hθ0 : 0 ≤ θ := div_nonneg hΛ (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let T := max (Real.log (U / L)) 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c := Real.log (1 + θ * (Real.exp T - 1)) / T
  have hc_mem := (log_one_add_mul_exp_sub_one_le hθ0 hθ1 hT le_rfl hT.le).1
  have hB_sub := Metric.piIccBox_subset_posOrthant (ι := Fin K) (U := U) hL_pos
  have hK_sub := Metric.sumElimBox_subset_posOrthant hB_sub hB_sub
  have hsum_eq : ∀ y : Fin K ⊕ Fin K → ℝ, y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) :=
    fun y ↦ by ext (k | k) <;> rfl
  have hP_pos : MapsTo P (Metric.PosOrthant (Fin K ⊕ Fin K)) (Metric.PosOrthant (Fin K ⊕ Fin K)) :=
    fun w hw ↦ by
      have hw' := Metric.sumElim_mem_posOrthant_iff.mp (hsum_eq w ▸ hw)
      have hst := alg1Step_pos hΩ hΩ_tr hΩt hΩt_tr hM hz
        (p := (w ∘ Sum.inl, w ∘ Sum.inr)) (fun k ↦ (hw'.1 k).le) (fun k ↦ (hw'.2 k).le)
      simp only [alg1Step_apply] at hst
      exact Metric.sumElim_mem_posOrthant_iff.mpr ⟨fun k ↦ (hst k).1, fun k ↦ (hst k).2⟩
  have hP_maps : MapsTo P Box Box := fun w hw ↦ by
    have hw' := Metric.mem_sumElimBox_iff.mp hw
    have h1 := Metric.mem_piIccBox_iff.mp hw'.1; have h2 := Metric.mem_piIccBox_iff.mp hw'.2
    have hst := alg1Step_mem_box_of_le_upperBound hΩ hΩ_tr hΩt hΩt_tr hM hz
      (p := (w ∘ Sum.inl, w ∘ Sum.inr))
      (fun k ↦ ⟨hL_pos.le.trans (h1 k).1, (h1 k).2⟩)
      (fun k ↦ ⟨hL_pos.le.trans (h2 k).1, (h2 k).2⟩)
    simp only [alg1Step_apply] at hst
    exact Metric.sumElim_mem_sumElimBox_iff.mpr
      ⟨Metric.mem_piIccBox_iff.mpr fun k ↦ (hst k).1,
       Metric.mem_piIccBox_iff.mpr fun k ↦ (hst k).2⟩
  have hP_iter : ∀ n (a b : Fin K → ℝ), P^[n] (Sum.elim a b) =
      Sum.elim (alg1Iterate Ω Ωtilde M z a b n).1 (alg1Iterate Ω Ωtilde M z a b n).2 := by
    intro n a b; induction n with
    | zero => simp [alg1Iterate_zero]
    | succ n ih => rw [Function.iterate_succ_apply', ih, alg1Iterate_succ, alg1Step_apply]; rfl
  have hP_absorb2 : MapsTo (P^[2]) (Metric.PosOrthant (Fin K ⊕ Fin K)) Box := fun w hw ↦ by
    have hw' := Metric.sumElim_mem_posOrthant_iff.mp (hsum_eq w ▸ hw)
    rw [hsum_eq w, hP_iter 2 (w ∘ Sum.inl) (w ∘ Sum.inr)]
    have hbox := alg1Iterate_two_mem_box hΩ hΩ_tr hΩt hΩt_tr hM hz
      (fun k ↦ (hw'.1 k).le) (fun k ↦ (hw'.2 k).le) (le_rfl : 2 ≤ 2)
    exact Metric.sumElim_mem_sumElimBox_iff.mpr
      ⟨Metric.mem_piIccBox_iff.mpr fun k ↦ (hbox k).1,
       Metric.mem_piIccBox_iff.mpr fun k ↦ (hbox k).2⟩
  have hcontract : ∀ x ∈ Box, ∀ y ∈ Box,
      Metric.thompsonDist (P x) (P y) ≤ c * Metric.thompsonDist x y := fun x hx y hy ↦ by
    have hx' := Metric.mem_sumElimBox_iff.mp hx; have hy' := Metric.mem_sumElimBox_iff.mp hy
    have hPx := Metric.sumElim_mem_posOrthant_iff.mp (hsum_eq (P x) ▸ hK_sub (hP_maps hx))
    have hPy := Metric.sumElim_mem_posOrthant_iff.mp (hsum_eq (P y) ▸ hK_sub (hP_maps hy))
    have hdist_xy : Metric.thompsonDist x y =
        max (Metric.thompsonDist (x ∘ Sum.inl) (y ∘ Sum.inl))
          (Metric.thompsonDist (x ∘ Sum.inr) (y ∘ Sum.inr)) := by
      conv_lhs => rw [hsum_eq x, hsum_eq y]
      exact Metric.thompsonDist_sumElim_eq_max
        (hB_sub hx'.1) (hB_sub hy'.1) (hB_sub hx'.2) (hB_sub hy'.2)
    have hteq : ∀ u, fpStepTransmit Ωtilde M z u = fpStepReceive Ωtilde M z u :=
      fun u ↦ funext (fpStepTransmit_eq Ωtilde M z u)
    have hdist_P : Metric.thompsonDist (P x) (P y) =
        max (Metric.thompsonDist (fpStepReceive Ω M z (x ∘ Sum.inr))
              (fpStepReceive Ω M z (y ∘ Sum.inr)))
          (Metric.thompsonDist (fpStepReceive Ωtilde M z (x ∘ Sum.inl))
              (fpStepReceive Ωtilde M z (y ∘ Sum.inl))) := by
      change Metric.thompsonDist (Sum.elim _ (fpStepTransmit _ _ _ _))
        (Sum.elim _ (fpStepTransmit _ _ _ _)) = _
      rw [hteq, hteq]
      exact Metric.thompsonDist_sumElim_eq_max
        hPx.1 hPy.1 (hteq _ ▸ hPx.2) (hteq _ ▸ hPy.2)
    have hdl := thompsonDist_fpStepReceive_le hΩ hΩ_tr hM hz hL_pos hΛ
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hU_pos.le) hx'.2 hy'.2
    have hdr := thompsonDist_fpStepReceive_le hΩt hΩt_tr hM hz hL_pos hΛ
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hU_pos.le) hx'.1 hy'.1
    have hr1 := (Metric.thompsonDist_le_log_div_of_mem_piIccBox hL_pos hLU hx'.1 hy'.1).trans
      (le_max_left _ 1)
    have hr2 := (Metric.thompsonDist_le_log_div_of_mem_piIccBox hL_pos hLU hx'.2 hy'.2).trans
      (le_max_left _ 1)
    rw [hdist_P, hdist_xy]
    exact max_le
      ((hdl.trans (log_one_add_mul_exp_sub_one_le hθ0 hθ1 hT
        (Metric.thompsonDist_nonneg (hB_sub hx'.2) (hB_sub hy'.2)) hr2).2).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hc_mem.1))
      ((hdr.trans (log_one_add_mul_exp_sub_one_le hθ0 hθ1 hT
        (Metric.thompsonDist_nonneg (hB_sub hx'.1) (hB_sub hy'.1)) hr1).2).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hc_mem.1))
  obtain ⟨wstar, ⟨hw_pos, hw_fix, hw_box, hw_uniq, hw_conv, hw_bound⟩, _⟩ :=
    Metric.existsUnique_isFixedPt_of_thompson_eventually_contraction
      (Metric.nonempty_sumElimBox (Metric.nonempty_piIccBox hLU) (Metric.nonempty_piIccBox hLU))
      (Metric.isClosed_sumElimBox (Metric.isClosed_piIccBox L U) (Metric.isClosed_piIccBox L U))
      hK_sub hP_maps hc_mem hcontract hP_pos ⟨2, hP_absorb2⟩
  refine ⟨c, hc_mem, wstar, hw_pos, hw_fix, hw_box, hw_uniq, fun w₀ hw₀ ↦
    ⟨(hw_conv w₀ hw₀).1, fun n hn ↦ ?_⟩⟩
  have hm2' := Metric.mem_sumElimBox_iff.mp (hP_absorb2 hw₀)
  have hw' := Metric.mem_sumElimBox_iff.mp hw_box
  have hdiam : Metric.thompsonDist (P^[2] w₀) wstar ≤ Real.log (U / L) := by
    conv_lhs => rw [hsum_eq (P^[2] w₀), hsum_eq wstar]
    exact (Metric.thompsonDist_sumElim_eq_max
      (hB_sub hm2'.1) (hB_sub hw'.1) (hB_sub hm2'.2) (hB_sub hw'.2)).trans_le
      (max_le (Metric.thompsonDist_le_log_div_of_mem_piIccBox hL_pos hLU hm2'.1 hw'.1)
        (Metric.thompsonDist_le_log_div_of_mem_piIccBox hL_pos hLU hm2'.2 hw'.2))
  exact (hw_bound 2 hP_absorb2 w₀ hw₀ n hn).trans
    (mul_le_mul_of_nonneg_left hdiam (pow_nonneg hc_mem.1 _))

/-- Global existence and uniqueness of positive solutions to `IsResolventFixedPoint`. -/
theorem existsUnique_isResolventFixedPoint {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    ∃! p : (Fin K → ℝ) × (Fin K → ℝ), IsResolventFixedPoint Ω Ωtilde M z p.1 p.2 := by
  obtain ⟨_, _, wstar, hw_pos, hw_fix, _, hw_uniq, _⟩ :=
    thompson_contraction_setup hΩ hΩ_tr hΩt hΩt_tr hM hz
  refine ⟨(wstar ∘ Sum.inl, wstar ∘ Sum.inr), ?_, fun q hq ↦ ?_⟩
  · dsimp only; rw [isResolventFixedPoint_iff_alg1Step, alg1Step_apply]
    exact ⟨fun k ↦ ⟨hw_pos (Sum.inl k), hw_pos (Sum.inr k)⟩,
      Prod.ext (funext fun k ↦ congrFun hw_fix (Sum.inl k))
        (funext fun k ↦ congrFun hw_fix (Sum.inr k))⟩
  · dsimp only at hq; rw [isResolventFixedPoint_iff_alg1Step, alg1Step_apply] at hq
    have heq := hw_uniq (Sum.elim q.1 q.2)
      (Metric.sumElim_mem_posOrthant_iff.mpr ⟨fun k ↦ (hq.1 k).1, fun k ↦ (hq.1 k).2⟩)
      (by ext (k | k) <;> [exact congrFun (congrArg Prod.fst hq.2) k;
        exact congrFun (congrArg Prod.snd hq.2) k])
    exact Prod.ext (funext fun k ↦ congrFun heq (Sum.inl k))
      (funext fun k ↦ congrFun heq (Sum.inr k))

private def resolventDeltaPair {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ)
    (M : Fin K → ℕ) (z : ℝ) : (Fin K → ℝ) × (Fin K → ℝ) := by
  classical
  exact if h : ∃! p : (Fin K → ℝ) × (Fin K → ℝ), IsResolventFixedPoint Ω Ωtilde M z p.1 p.2
    then Classical.choose h.exists else (0, 0)

/-- Unique receive-side fixed-point solution `δ(z)` of `IsResolventFixedPoint`. -/
def resolventDelta {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ)
    (M : Fin K → ℕ) (z : ℝ) : Fin K → ℝ :=
  (resolventDeltaPair Ω Ωtilde M z).1

/-- Unique transmit-side fixed-point solution `δtilde(z)` of `IsResolventFixedPoint`. -/
def resolventDeltaTilde {K : ℕ} {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    (Ω : Fin K → Matrix ιr ιr ℂ) (Ωtilde : Fin K → Matrix ιt ιt ℂ)
    (M : Fin K → ℕ) (z : ℝ) : Fin K → ℝ :=
  (resolventDeltaPair Ω Ωtilde M z).2

/-- `(resolventDelta, resolventDeltaTilde)` solves `IsResolventFixedPoint`. -/
theorem isResolventFixedPoint_resolventDelta {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    IsResolventFixedPoint Ω Ωtilde M z
      (resolventDelta Ω Ωtilde M z) (resolventDeltaTilde Ω Ωtilde M z) := by
  classical
  have h := existsUnique_isResolventFixedPoint hΩ hΩ_tr hΩt hΩt_tr hM hz
  simpa only [resolventDelta, resolventDeltaTilde, resolventDeltaPair, h, ↓reduceDIte] using
    Classical.choose_spec h.exists

/-- Any positive solution of `IsResolventFixedPoint` equals `(resolventDelta, resolventDeltaTilde)`.
-/
theorem eq_resolventDelta_of_isResolventFixedPoint {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0)
    {δ δtilde : Fin K → ℝ} (hfp : IsResolventFixedPoint Ω Ωtilde M z δ δtilde) :
    δ = resolventDelta Ω Ωtilde M z ∧ δtilde = resolventDeltaTilde Ω Ωtilde M z := by
  have heq := (existsUnique_isResolventFixedPoint hΩ hΩ_tr hΩt hΩt_tr hM hz).unique
    (y₁ := (δ, δtilde)) hfp (isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Strict positivity of `resolventDelta`. -/
theorem resolventDelta_pos {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) (k : Fin K) :
    0 < resolventDelta Ω Ωtilde M z k :=
  (((isResolventFixedPoint_iff Ω Ωtilde M z _ _).mp
    (isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz)).1 k).1

/-- Strict positivity of `resolventDeltaTilde`. -/
theorem resolventDeltaTilde_pos {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) (k : Fin K) :
    0 < resolventDeltaTilde Ω Ωtilde M z k :=
  (((isResolventFixedPoint_iff Ω Ωtilde M z _ _).mp
    (isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz)).1 k).2

/-- Box containment of `(resolventDelta, resolventDeltaTilde)` in `[L, U]`. -/
theorem resolventDelta_mem_box {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) (k : Fin K) :
    resolventDelta Ω Ωtilde M z k ∈
        Icc (resolventLowerBound Ω Ωtilde M z) (resolventUpperBound Ω Ωtilde M z) ∧
      resolventDeltaTilde Ω Ωtilde M z k ∈
        Icc (resolventLowerBound Ω Ωtilde M z) (resolventUpperBound Ω Ωtilde M z) := by
  have hfp := (isResolventFixedPoint_iff_alg1Step Ω Ωtilde M z _ _).mp
    (isResolventFixedPoint_resolventDelta hΩ hΩ_tr hΩt hΩt_tr hM hz)
  have hfix : alg1Iterate Ω Ωtilde M z
      (resolventDelta Ω Ωtilde M z) (resolventDeltaTilde Ω Ωtilde M z) 2 =
      (resolventDelta Ω Ωtilde M z, resolventDeltaTilde Ω Ωtilde M z) := by
    rw [alg1Iterate_def]; exact Function.IsFixedPt.iterate hfp.2 2
  simpa only [hfix] using alg1Iterate_two_mem_box hΩ hΩ_tr hΩt hΩt_tr hM hz
    (fun j ↦ (hfp.1 j).1.le) (fun j ↦ (hfp.1 j).2.le) (le_rfl : 2 ≤ 2) k

/-- Global geometric convergence of Algorithm 1 (`alg1Iterate`) from any positive initial point
`(δ₀, δtilde₀)` to `(resolventDelta, resolventDeltaTilde)`. -/
theorem tendsto_alg1Iterate_resolventFixedPoint {K : ℕ} [NeZero K] {ιr ιt : Type*}
    [Fintype ιr] [DecidableEq ιr] [Fintype ιt] [DecidableEq ιt]
    {Ω : Fin K → Matrix ιr ιr ℂ} (hΩ : ∀ k, (Ω k).PosSemidef) (hΩ_tr : ∀ k, 0 < (Ω k).trace.re)
    {Ωtilde : Fin K → Matrix ιt ιt ℂ} (hΩt : ∀ k, (Ωtilde k).PosSemidef)
    (hΩt_tr : ∀ k, 0 < (Ωtilde k).trace.re)
    {M : Fin K → ℕ} (hM : ∀ k, 0 < M k) {z : ℝ} (hz : z < 0) :
    ∃ c ∈ Ico (0 : ℝ) 1, ∀ (δ₀ δtilde₀ : Fin K → ℝ), (∀ k, 0 < δ₀ k ∧ 0 < δtilde₀ k) →
      Tendsto (fun t ↦ alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ t) atTop
        (𝓝 (resolventDelta Ω Ωtilde M z, resolventDeltaTilde Ω Ωtilde M z)) ∧
      ∀ t : ℕ, 2 ≤ t → ∀ k : Fin K,
        |Real.log ((alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ t).1 k /
            resolventDelta Ω Ωtilde M z k)| ≤
          c ^ (t - 2) * Real.log (resolventUpperBound Ω Ωtilde M z /
            resolventLowerBound Ω Ωtilde M z) ∧
        |Real.log ((alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ t).2 k /
            resolventDeltaTilde Ω Ωtilde M z k)| ≤
          c ^ (t - 2) * Real.log (resolventUpperBound Ω Ωtilde M z /
            resolventLowerBound Ω Ωtilde M z) := by
  obtain ⟨c, hc_mem, wstar, hw_pos, hw_fix, _, _, hw_conv⟩ :=
    thompson_contraction_setup hΩ hΩ_tr hΩt hΩt_tr hM hz
  set P : (Fin K ⊕ Fin K → ℝ) → (Fin K ⊕ Fin K → ℝ) :=
    fun w ↦ Sum.elim (fpStepReceive Ω M z (w ∘ Sum.inr)) (fpStepTransmit Ωtilde M z (w ∘ Sum.inl))
  obtain ⟨hw1, hw2⟩ := eq_resolventDelta_of_isResolventFixedPoint hΩ hΩ_tr hΩt hΩt_tr hM hz (by
    rw [isResolventFixedPoint_iff_alg1Step, alg1Step_apply]
    exact ⟨fun k ↦ ⟨hw_pos (Sum.inl k), hw_pos (Sum.inr k)⟩,
      Prod.ext (funext fun k ↦ congrFun hw_fix (Sum.inl k))
        (funext fun k ↦ congrFun hw_fix (Sum.inr k))⟩)
  have hwstar_eq : wstar = Sum.elim (resolventDelta Ω Ωtilde M z)
      (resolventDeltaTilde Ω Ωtilde M z) := by
    ext (k | k) <;> [exact congrFun hw1 k; exact congrFun hw2 k]
  refine ⟨c, hc_mem, fun δ₀ δtilde₀ hinit ↦ ?_⟩
  have hP_iter : ∀ t : ℕ, P^[t] (Sum.elim δ₀ δtilde₀) =
      Sum.elim (alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ t).1
        (alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ t).2 := fun t ↦ by
    induction t with
    | zero => simp [alg1Iterate_zero]
    | succ t ih => rw [Function.iterate_succ_apply', ih, alg1Iterate_succ, alg1Step_apply]; rfl
  obtain ⟨htend, hbound⟩ := hw_conv (Sum.elim δ₀ δtilde₀)
    (Metric.sumElim_mem_posOrthant_iff.mpr ⟨fun k ↦ (hinit k).1, fun k ↦ (hinit k).2⟩)
  refine ⟨?_, fun t ht k ↦ ?_⟩
  · have hproj : ∀ (s : Fin K → Fin K ⊕ Fin K)
        (f : (Fin K ⊕ Fin K → ℝ) → Fin K → ℝ),
        (∀ x, f x = fun k ↦ x (s k)) → Continuous f := fun s f hf ↦ by
      rw [show f = fun x k ↦ x (s k) from funext hf]
      exact continuous_pi fun k ↦ continuous_apply (s k)
    have ht1 := ((hproj Sum.inl (· ∘ Sum.inl) fun _ ↦ rfl).continuousAt.tendsto.comp
        htend).congr (f₂ := fun n ↦ (alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ n).1) fun n ↦ by
      dsimp only [Function.comp_def]; rw [hP_iter n]; ext j; simp
    have ht2 := ((hproj Sum.inr (· ∘ Sum.inr) fun _ ↦ rfl).continuousAt.tendsto.comp
        htend).congr (f₂ := fun n ↦ (alg1Iterate Ω Ωtilde M z δ₀ δtilde₀ n).2) fun n ↦ by
      dsimp only [Function.comp_def]; rw [hP_iter n]; ext j; simp
    rw [hwstar_eq] at ht1 ht2; exact ht1.prodMk_nhds ht2
  · obtain ⟨hL_pos, hLU⟩ := resolventLowerBound_pos_and_le hΩ_tr hΩt_tr hM hz
    have hbox := alg1Iterate_two_mem_box hΩ hΩ_tr hΩt hΩt_tr hM hz
      (fun j ↦ (hinit j).1.le) (fun j ↦ (hinit j).2.le) ht
    have ht_pos : P^[t] (Sum.elim δ₀ δtilde₀) ∈ Metric.PosOrthant (Fin K ⊕ Fin K) := by
      rw [hP_iter t]
      exact Metric.sumElim_mem_posOrthant_iff.mpr
        ⟨fun j ↦ lt_of_lt_of_le hL_pos (hbox j).1.1, fun j ↦ lt_of_lt_of_le hL_pos (hbox j).2.1⟩
    have hcoord := (Metric.thompsonDist_le_iff ht_pos hw_pos (mul_nonneg (pow_nonneg hc_mem.1 _)
      (Real.log_nonneg ((one_le_div hL_pos).mpr hLU)))).mp (hbound t ht)
    exact ⟨by simpa [hP_iter t, hwstar_eq] using hcoord (Sum.inl k),
      by simpa [hP_iter t, hwstar_eq] using hcoord (Sum.inr k)⟩

/-! ### 2. MCR² Fixed-Point Bridge (`04-deterministic-equivalent.tex` eq. (19)) -/

/-- Sandwiched transmit correlation matrix `P^{1/2} \mathcal{T}_k P^{1/2}` reducing
`IsMcrFixedPoint` to `IsResolventFixedPoint`. -/
def mcrOmegaTilde {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (k : Fin K) :
    Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ :=
  CFC.sqrt P * blockTxCorr T k * CFC.sqrt P

/-- Definitional equality for `mcrOmegaTilde`. -/
theorem mcrOmegaTilde_def {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (k : Fin K) :
    mcrOmegaTilde T P k = CFC.sqrt P * blockTxCorr T k * CFC.sqrt P := by rfl

/-- `mcrOmegaTilde T P k` is positive semidefinite when `T k` and `P` are PSD. -/
theorem mcrOmegaTilde_posSemidef {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (_hP : P.PosSemidef) (k : Fin K) :
    (mcrOmegaTilde T P k).PosSemidef := by
  have hSh : (CFC.sqrt P)ᴴ = CFC.sqrt P :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian.eq
  rw [mcrOmegaTilde_def]
  simpa only [hSh] using (blockTxCorr_posSemidef (hT k)).mul_mul_conjTranspose_same (CFC.sqrt P)

/-- Trace invariance `(mcrOmegaTilde T P k).trace = (blockTxCorr T k * P).trace`. -/
theorem trace_mcrOmegaTilde {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef) (k : Fin K) :
    (mcrOmegaTilde T P k).trace = (blockTxCorr T k * P).trace := by
  rw [mcrOmegaTilde_def, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self P hP.nonneg]

/-- Real trace invariance `(mcrOmegaTilde T P k).trace.re = (blockTxCorr T k * P).trace.re`. -/
theorem trace_mcrOmegaTilde_re {K : ℕ} {N_t : Fin K → ℕ}
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef) (k : Fin K) :
    (mcrOmegaTilde T P k).trace.re = (blockTxCorr T k * P).trace.re := by
  rw [trace_mcrOmegaTilde T hP k]

/-- Cyclic similarity identity bridging `mcrThetaTransmit` and the resolvent inverse of
`mcrOmegaTilde`. -/
theorem trace_blockTxCorr_mul_mcrThetaTransmit {K : ℕ} {N_t : Fin K → ℕ}
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    {δ : Fin K → ℝ} (hδ : ∀ k, 0 ≤ δ k) (k : Fin K) :
    (blockTxCorr T k * P * mcrThetaTransmit T P δ).trace =
      (mcrOmegaTilde T P k * (1 + ∑ l : Fin K, (δ l : ℂ) • mcrOmegaTilde T P l)⁻¹).trace := by
  set S := CFC.sqrt P
  have hSsq : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  set A := 1 + blockDeltaMat T δ * P
  set B := 1 + ∑ l : Fin K, (δ l : ℂ) • mcrOmegaTilde T P l
  have hX : ∑ l : Fin K, (δ l : ℂ) • mcrOmegaTilde T P l = S * blockDeltaMat T δ * S := by
    simp only [S, mcrOmegaTilde_def, blockDeltaMat_eq_sum_blockTxCorr, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hSAB : S * A = B * S := by
    calc S * A = S + S * blockDeltaMat T δ * (S * S) := by
          simp only [A, Matrix.mul_add, Matrix.mul_one, hSsq, Matrix.mul_assoc]
      _ = B * S := by simp only [B, hX, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hAu := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_one_add_blockDelta_mul hT hP hδ)
  have hBu := (Matrix.isUnit_iff_isUnit_det B).mp
    (posDef_one_add_sum_smul (fun l ↦ mcrOmegaTilde_posSemidef hT hP l) hδ).isUnit
  have hinvS : B⁻¹ * S = S * A⁻¹ :=
    calc B⁻¹ * S = B⁻¹ * (S * A) * A⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAu, Matrix.mul_one]
      _ = (B⁻¹ * B) * S * A⁻¹ := by rw [hSAB]; simp only [Matrix.mul_assoc]
      _ = S * A⁻¹ := by rw [Matrix.nonsing_inv_mul B hBu, Matrix.one_mul]
  have hP_rw : blockTxCorr T k * P = blockTxCorr T k * (S * S) := by rw [hSsq]
  calc (blockTxCorr T k * P * mcrThetaTransmit T P δ).trace
      = (blockTxCorr T k * (S * (S * A⁻¹))).trace := by
        rw [mcrThetaTransmit_def, hP_rw]; simp only [A, Matrix.mul_assoc]
    _ = ((blockTxCorr T k * S * B⁻¹) * S).trace := by
        rw [← hinvS]; simp only [Matrix.mul_assoc]
    _ = (mcrOmegaTilde T P k * B⁻¹).trace := by
        rw [Matrix.trace_mul_comm, mcrOmegaTilde_def]; simp only [S, Matrix.mul_assoc]

/-- Exact equivalence between `IsMcrFixedPoint` and `IsResolventFixedPoint` at `z = -σsq`. -/
theorem isMcrFixedPoint_iff_isResolventFixedPoint {K N_r : ℕ} {N_t : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    {σsq : ℝ} (hσ : 0 < σsq) (δ δtilde : Fin K → ℝ) :
    IsMcrFixedPoint B T P σsq δ δtilde ↔
      IsResolventFixedPoint B (mcrOmegaTilde T P) N_t (-σsq) δ δtilde := by
  rw [isMcrFixedPoint_iff, isResolventFixedPoint_iff]
  refine and_congr_right fun hpos ↦ ?_
  have hθr : thetaReceive B (-σsq) δtilde = ((σsq⁻¹ : ℝ) : ℂ) • mcrThetaReceive B δtilde := by
    rw [thetaReceive_def, mcrThetaReceive_def, show (-(-σsq)⁻¹ : ℝ) = σsq⁻¹ by ring]
  have hθt : ∀ k, (blockTxCorr T k * P * mcrThetaTransmit T P δ).trace.re =
      σsq * (mcrOmegaTilde T P k *
        thetaTransmit (mcrOmegaTilde T P) (-σsq) δ).trace.re := fun k ↦ by
    rw [thetaTransmit_def, show (-(-σsq)⁻¹ : ℝ) = σsq⁻¹ by ring, ← smul_real_eq_coe_smul,
      re_trace_mul_real_smul, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul,
      trace_blockTxCorr_mul_mcrThetaTransmit hT hP (fun j ↦ (hpos j).1.le) k]
  have hscale : ∀ k, (σsq * (N_t k : ℝ))⁻¹ * σsq = (N_t k : ℝ)⁻¹ := fun k ↦ by
    by_cases hN : (N_t k : ℝ) = 0 <;> [simp [hN]; field_simp [hσ.ne', hN]]
  have hr : ∀ k, fpStepReceive B N_t (-σsq) δtilde k =
      (σsq * (N_t k : ℝ))⁻¹ * (B k * mcrThetaReceive B δtilde).trace.re := fun k ↦ by
    rw [fpStepReceive_apply, hθr, ← smul_real_eq_coe_smul, re_trace_mul_real_smul, ← mul_assoc,
      mul_comm (N_t k : ℝ)⁻¹, ← mul_inv]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨funext fun k ↦ by rw [hr k, h1 k], funext fun k ↦ ?_⟩
    rw [fpStepTransmit_apply, h2 k, hθt k, ← mul_assoc, hscale k]
  · rintro ⟨h1, h2⟩; refine ⟨fun k ↦ by rw [← hr k]; exact congrFun h1 k, fun k ↦ ?_⟩
    have hk := congrFun h2 k; rw [fpStepTransmit_apply] at hk
    rw [hθt k, ← mul_assoc, hscale k, hk]

/-- Global existence and uniqueness of positive solutions to `IsMcrFixedPoint`. -/
theorem existsUnique_isMcrFixedPoint {K N_r : ℕ} [NeZero K] {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * P).trace.re)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq) :
    ∃! p : (Fin K → ℝ) × (Fin K → ℝ), IsMcrFixedPoint B T P σsq p.1 p.2 := by
  simpa only [isMcrFixedPoint_iff_isResolventFixedPoint B hT hP hσ] using
    existsUnique_isResolventFixedPoint hB hB_tr (fun k ↦ mcrOmegaTilde_posSemidef hT hP k)
      (fun k ↦ (trace_mcrOmegaTilde_re T hP k).symm ▸ hTP_tr k) hNt (neg_lt_zero.mpr hσ)

/-- Unique receive-side fixed-point solution of `IsMcrFixedPoint`. -/
def mcrDelta {K N_r : ℕ} {N_t : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ) : Fin K → ℝ :=
  resolventDelta B (mcrOmegaTilde T P) N_t (-σsq)

/-- Definitional equality for `mcrDelta`. -/
theorem mcrDelta_def {K N_r : ℕ} {N_t : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ) :
    mcrDelta B T P σsq = resolventDelta B (mcrOmegaTilde T P) N_t (-σsq) := by rfl

/-- Unique transmit-side fixed-point solution of `IsMcrFixedPoint`. -/
def mcrDeltaTilde {K N_r : ℕ} {N_t : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ)
    (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ) : Fin K → ℝ :=
  resolventDeltaTilde B (mcrOmegaTilde T P) N_t (-σsq)

/-- Definitional equality for `mcrDeltaTilde`. -/
theorem mcrDeltaTilde_def {K N_r : ℕ} {N_t : Fin K → ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ) (T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ)
    (P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ) (σsq : ℝ) :
    mcrDeltaTilde B T P σsq = resolventDeltaTilde B (mcrOmegaTilde T P) N_t (-σsq) := by rfl

/-- `(mcrDelta, mcrDeltaTilde)` solves `IsMcrFixedPoint`. -/
theorem isMcrFixedPoint_mcrDelta {K N_r : ℕ} [NeZero K] {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * P).trace.re)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq) :
    IsMcrFixedPoint B T P σsq (mcrDelta B T P σsq) (mcrDeltaTilde B T P σsq) :=
  (isMcrFixedPoint_iff_isResolventFixedPoint B hT hP hσ _ _).mpr <|
    isResolventFixedPoint_resolventDelta hB hB_tr (fun k ↦ mcrOmegaTilde_posSemidef hT hP k)
      (fun k ↦ (trace_mcrOmegaTilde_re T hP k).symm ▸ hTP_tr k) hNt (neg_lt_zero.mpr hσ)

/-- Any positive solution of `IsMcrFixedPoint` equals `(mcrDelta, mcrDeltaTilde)`. -/
theorem eq_mcrDelta_of_isMcrFixedPoint {K N_r : ℕ} [NeZero K] {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * P).trace.re)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq)
    {δ δtilde : Fin K → ℝ} (hfp : IsMcrFixedPoint B T P σsq δ δtilde) :
    δ = mcrDelta B T P σsq ∧ δtilde = mcrDeltaTilde B T P σsq :=
  eq_resolventDelta_of_isResolventFixedPoint hB hB_tr (fun k ↦ mcrOmegaTilde_posSemidef hT hP k)
    (fun k ↦ (trace_mcrOmegaTilde_re T hP k).symm ▸ hTP_tr k) hNt (neg_lt_zero.mpr hσ)
    ((isMcrFixedPoint_iff_isResolventFixedPoint B hT hP hσ _ _).mp hfp)

/-- Global geometric convergence of Algorithm 1 to `(mcrDelta, mcrDeltaTilde)`. -/
theorem tendsto_alg1Iterate_mcrFixedPoint {K N_r : ℕ} [NeZero K] {N_t : Fin K → ℕ}
    {B : Fin K → Matrix (Fin N_r) (Fin N_r) ℂ}
    (hB : ∀ k, (B k).PosSemidef) (hB_tr : ∀ k, 0 < (B k).trace.re)
    {T : ∀ k, Matrix (Fin (N_t k)) (Fin (N_t k)) ℂ} (hT : ∀ k, (T k).PosSemidef)
    {P : Matrix (TxIdx K N_t) (TxIdx K N_t) ℂ} (hP : P.PosSemidef)
    (hTP_tr : ∀ k, 0 < (blockTxCorr T k * P).trace.re)
    (hNt : ∀ k, 0 < N_t k) {σsq : ℝ} (hσ : 0 < σsq) :
    ∃ c ∈ Ico (0 : ℝ) 1, ∀ (δ₀ δtilde₀ : Fin K → ℝ), (∀ k, 0 < δ₀ k ∧ 0 < δtilde₀ k) →
      Tendsto (fun t ↦ alg1Iterate B (mcrOmegaTilde T P) N_t (-σsq) δ₀ δtilde₀ t) atTop
        (𝓝 (mcrDelta B T P σsq, mcrDeltaTilde B T P σsq)) := by
  obtain ⟨c, hc, hconv⟩ := tendsto_alg1Iterate_resolventFixedPoint hB hB_tr
    (fun k ↦ mcrOmegaTilde_posSemidef hT hP k)
    (fun k ↦ (trace_mcrOmegaTilde_re T hP k).symm ▸ hTP_tr k) hNt (neg_lt_zero.mpr hσ)
  exact ⟨c, hc, fun δ₀ δtilde₀ hinit ↦ (hconv δ₀ δtilde₀ hinit).1⟩

end

end Papers.arxiv_2607_17877

end
