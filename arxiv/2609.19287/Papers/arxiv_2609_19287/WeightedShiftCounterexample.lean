module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Md. Ramiz Reza, Shanola S.
   Sequeira, "Sum of self-commutators of commuting operators", arXiv:2609.19287,
   https://arxiv.org/abs/2609.19287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.Spectral.TaylorSpectralMapping
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2609_19287.AppendixAndMixed
public import Papers.arxiv_2609_19287.WeightedShiftModel

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Analysis.InnerProductSpace.LinearCombination

/-!
# Example `q-hypo` (Part II): RKHS Model, Spectral Radius `1`, and Failure of Normaloidity

Second half of Example `\label{q-hypo}` (`sum-hyponormality.tex`, `L759–778`) of
`arXiv:2609.19287v1` (*Sum of self-commutators of commuting operators* by Sameer Chavan,
Md. Ramiz Reza, and Shanola S. Sequeira):

- RKHS `qHypoRKHS` on `Ball2 ⊆ ℂ²` with kernel `qHypoKernel`, feature map `qHypoFeature`, dense
  span via circle integrals, unitary equivalence `qHypoUnitary : WeightedShiftSpace ≃ₗᵢ[ℂ]
  qHypoRKHS`, orthogonal monomials `qHypoMonomial`, and intertwining `qHypoUnitary_intertwines`,
  under standard Lean axioms.
- Exact iteration `(tupleCPMap qHypoShift)^[k] 1`, Chu–Vandermonde identity, norm bounds for
  `k ≥ 3`, `jointSpectralRadius qHypoShift = 1`, `‖tupleCPMap qHypoShift 1‖ = 4 / 3`, and
  `qHypoShift_counterexample` (`¬ IsNormaloidTuple qHypoShift`).
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19287

open Filter Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace

/-! ### 1. Reproducing Kernel Hilbert Space `H_κ` on the Unit Ball `𝔹²` -/

section RKHSModel

/-- The open unit ball `𝔹² ⊆ ℂ²` (`sum-hyponormality.tex`, `L759`). -/
abbrev Ball2 : Type := Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The reproducing kernel `κ(z, w)` on `Ball2` (`sum-hyponormality.tex`, `L761–763`). Note that
in Mathlib's inner product convention `⟪w, z⟫_ℂ = z₀ w̄₀ + z₁ w̄₁`. -/
def qHypoKernel (z w : Ball2) : ℂ :=
  3 / (1 - ⟪(w : EuclideanSpace ℂ (Fin 2)), (z : EuclideanSpace ℂ (Fin 2))⟫_ℂ) - 2 -
    (3 / 2 : ℂ) * ⟪(w : EuclideanSpace ℂ (Fin 2)), (z : EuclideanSpace ℂ (Fin 2))⟫_ℂ -
    (3 / 2 : ℂ) * (z.1 0 * z.1 1 * star (w.1 0) * star (w.1 1))

/-- Explicit formula for `qHypoKernel`. -/
theorem qHypoKernel_def (z w : Ball2) :
    qHypoKernel z w =
      3 / (1 - ⟪(w : EuclideanSpace ℂ (Fin 2)), (z : EuclideanSpace ℂ (Fin 2))⟫_ℂ) - 2 -
        (3 / 2 : ℂ) * ⟪(w : EuclideanSpace ℂ (Fin 2)), (z : EuclideanSpace ℂ (Fin 2))⟫_ℂ -
        (3 / 2 : ℂ) * (z.1 0 * z.1 1 * star (w.1 0) * star (w.1 1)) := by rfl

private lemma inner_ball2_eq (w z : Ball2) :
    ⟪(w : EuclideanSpace ℂ (Fin 2)), (z : EuclideanSpace ℂ (Fin 2))⟫_ℂ =
      z.1 0 * star (w.1 0) + z.1 1 * star (w.1 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]

private lemma norm_sq_add_ball2_lt_one (z : Ball2) : ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 < 1 := by
  have hlt : ‖(z : EuclideanSpace ℂ (Fin 2))‖ < 1 := mem_ball_zero_iff.mp z.property
  have hsq : ‖(z : EuclideanSpace ℂ (Fin 2))‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg (z : EuclideanSpace ℂ (Fin 2))]
  rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq

private lemma ball2_cs_lt_one (z w : Ball2) :
    ‖z.1 0‖ * ‖w.1 0‖ + ‖z.1 1‖ * ‖w.1 1‖ < 1 := by
  have hz := norm_sq_add_ball2_lt_one z
  have hw := norm_sq_add_ball2_lt_one w
  have hsq : (‖z.1 0‖ * ‖w.1 0‖ + ‖z.1 1‖ * ‖w.1 1‖) ^ 2 < 1 := by
    have hcs : (‖z.1 0‖ * ‖w.1 0‖ + ‖z.1 1‖ * ‖w.1 1‖) ^ 2 ≤
        (‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2) * (‖w.1 0‖ ^ 2 + ‖w.1 1‖ ^ 2) := by
      nlinarith [sq_nonneg (‖z.1 0‖ * ‖w.1 1‖ - ‖z.1 1‖ * ‖w.1 0‖)]
    have hprod : (‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2) * (‖w.1 0‖ ^ 2 + ‖w.1 1‖ ^ 2) < 1 := by
      nlinarith [sq_nonneg ‖z.1 0‖, sq_nonneg ‖z.1 1‖, sq_nonneg ‖w.1 0‖, sq_nonneg ‖w.1 1‖]
    exact hcs.trans_lt hprod
  nlinarith [norm_nonneg (z.1 0), norm_nonneg (w.1 0), norm_nonneg (z.1 1), norm_nonneg (w.1 1)]

private def antidiagSigmaEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.1, p.1 - p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv := fun ⟨n, i⟩ ↦ by
    have h : i.1 + (n - i.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)
    change (⟨i.1 + (n - i.1), ⟨i.1, _⟩⟩ : Σ m, Fin (m + 1)) = ⟨n, i⟩
    exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (· + 1) h)).mpr rfl)
  right_inv := fun ⟨a, b⟩ ↦ by simp

private lemma antidiagSigmaEquiv_apply (n : ℕ) (i : Fin (n + 1)) :
    antidiagSigmaEquiv ⟨n, i⟩ = (i.1, n - i.1) := by rfl

private lemma sum_antidiag_choose {R : Type*} [CommSemiring R] (x y : R) (n : ℕ) :
    (∑ i : Fin (n + 1), ((i.1 + (n - i.1)).choose i.1 : R) * (x ^ i.1 * y ^ (n - i.1))) =
      (x + y) ^ n := by
  have h : (∑ i : Fin (n + 1), ((i.1 + (n - i.1)).choose i.1 : R) * (x ^ i.1 * y ^ (n - i.1))) =
      ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i) * (n.choose i : R) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)]; ring
  rw [h, ← add_pow]

private lemma choose_eq_div {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose n k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have hpos : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hpos]
  have h := Nat.choose_mul_factorial_mul_factorial hk
  rw [mul_assoc] at h; exact_mod_cast h

private lemma choose_add_eq_div (a b : ℕ) :
    ((a + b).choose a : ℝ) =
      ((a + b).factorial : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ)) := by
  simpa only [Nat.add_sub_cancel_left] using choose_eq_div (Nat.le_add_right a b)

private lemma summable_choose_mul_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y < 1) :
    Summable fun p : ℕ × ℕ ↦ 3 * ((p.1 + p.2).choose p.1 : ℝ) * x ^ p.1 * y ^ p.2 := by
  let g : ℕ × ℕ → ℝ := fun p ↦ 3 * ((p.1 + p.2).choose p.1 : ℝ) * x ^ p.1 * y ^ p.2
  change Summable g
  rw [← antidiagSigmaEquiv.summable_iff]
  refine (summable_sigma_of_nonneg fun ⟨n, i⟩ ↦ by
    dsimp [g]; rw [antidiagSigmaEquiv_apply]; positivity).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  have hrow : (fun n : ℕ ↦ ∑' i : Fin (n + 1), g (antidiagSigmaEquiv ⟨n, i⟩)) =
      fun n : ℕ ↦ 3 * (x + y) ^ n := funext fun n ↦ by
    rw [tsum_fintype]
    simp_rw [antidiagSigmaEquiv_apply, g, mul_assoc, ← Finset.mul_sum]
    rw [sum_antidiag_choose]
  change Summable fun n ↦ ∑' i : Fin (n + 1), g (antidiagSigmaEquiv ⟨n, i⟩)
  rw [hrow]; exact (summable_geometric_of_lt_one (by positivity) hxy).mul_left 3

private def qHypoFeatureFun (z : Ball2) (α : ℕ × ℕ) : ℂ :=
  (Real.sqrt ((monomialNormSq α)⁻¹) : ℂ) * star (z.1 0) ^ α.1 * star (z.1 1) ^ α.2

private lemma memℓp_qHypoFeatureFun (z : Ball2) : Memℓp (qHypoFeatureFun z) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have heq_norm : ∀ p : ℕ × ℕ, ‖qHypoFeatureFun z p‖ ^ (2 : ℝ≥0∞).toReal =
      (monomialNormSq p)⁻¹ * (‖z.1 0‖ ^ 2) ^ p.1 * (‖z.1 1‖ ^ 2) ^ p.2 := fun ⟨a, b⟩ ↦ by
    have hinv : 0 ≤ (monomialNormSq (a, b))⁻¹ := inv_nonneg.mpr (monomialNormSq_pos _).le
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℕ) by norm_num, Real.rpow_natCast]
    simp only [qHypoFeatureFun, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_star, mul_pow]
    rw [Real.sq_sqrt hinv, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2, pow_mul, pow_mul]
  simp_rw [heq_norm]
  have hsumm_g := summable_choose_mul_pow (sq_nonneg ‖z.1 0‖) (sq_nonneg ‖z.1 1‖)
    (norm_sq_add_ball2_lt_one z)
  refine hsumm_g.of_nonneg_of_le (fun p ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (monomialNormSq_pos p).le) (by positivity))
        (by positivity))
    fun ⟨a, b⟩ ↦ ?_
  have hle : (monomialNormSq (a, b))⁻¹ ≤ 3 * ((a + b).choose a : ℝ) := by
    refine (inv_anti₀ (by positivity : 0 < (1 / 3 : ℝ) * ((a.factorial * b.factorial : ℝ) /
      ((a + b).factorial : ℝ))) (monomialNormSq_ge_third (a, b))).trans_eq ?_
    rw [choose_add_eq_div a b]; field_simp
  dsimp only; gcongr

/-- Feature vectors `qHypoFeature z ∈ WeightedShiftSpace` realizing `qHypoKernel`. -/
def qHypoFeature (z : Ball2) : WeightedShiftSpace :=
  ⟨qHypoFeatureFun z, memℓp_qHypoFeatureFun z⟩

/-- Coordinate evaluation of `qHypoFeature z`. -/
@[simp, grind =] theorem qHypoFeature_apply (z : Ball2) (a b : ℕ) :
    qHypoFeature z (a, b) =
      (Real.sqrt ((monomialNormSq (a, b))⁻¹) : ℂ) * star (z.1 0) ^ a * star (z.1 1) ^ b := by
  rfl

private lemma summable_binom_complex {x y : ℂ} (hnorm : ‖x‖ + ‖y‖ < 1) :
    Summable fun p : ℕ × ℕ ↦ (3 : ℂ) * ((p.1 + p.2).choose p.1 : ℂ) * x ^ p.1 * y ^ p.2 := by
  have h := summable_choose_mul_pow (norm_nonneg x) (norm_nonneg y) hnorm
  refine (h.congr fun ⟨a, b⟩ ↦ ?_).of_norm
  simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]

/-- Reproducing kernel identity `⟪qHypoFeature z, qHypoFeature w⟫_ℂ = qHypoKernel z w`
(`sum-hyponormality.tex`, `L761–772`). -/
theorem inner_qHypoFeature_eq_qHypoKernel (z w : Ball2) :
    ⟪qHypoFeature z, qHypoFeature w⟫_ℂ = qHypoKernel z w := by
  let x : ℂ := z.1 0 * star (w.1 0)
  let y : ℂ := z.1 1 * star (w.1 1)
  have hxy_sum : x + y = ⟪(w : EuclideanSpace ℂ (Fin 2)), (z : EuclideanSpace ℂ (Fin 2))⟫_ℂ :=
    (inner_ball2_eq w z).symm
  have hnorm_xy : ‖x + y‖ < 1 := by
    rw [hxy_sum]; exact TauCeti.norm_inner_lt_one_of_mem_ball ℂ w z
  have hnorm_abs : ‖x‖ + ‖y‖ < 1 := by
    simpa [x, y, norm_mul, norm_star] using ball2_cs_lt_one z w
  let s : ℕ × ℕ → ℂ := fun ⟨a, b⟩ ↦ (3 : ℂ) * ((a + b).choose a : ℂ) * x ^ a * y ^ b
  have hs_summ : Summable s := summable_binom_complex hnorm_abs
  have ht_summ : Summable fun p : ℕ × ℕ ↦ ⟪qHypoFeature z p, qHypoFeature w p⟫_ℂ :=
    lp.summable_inner (qHypoFeature z) (qHypoFeature w)
  have ht_eq (a b : ℕ) : ⟪qHypoFeature z (a, b), qHypoFeature w (a, b)⟫_ℂ =
      ((monomialNormSq (a, b))⁻¹ : ℂ) * x ^ a * y ^ b := by
    rw [qHypoFeature_apply, qHypoFeature_apply, RCLike.inner_apply, map_mul, map_mul,
      map_pow, map_pow, Complex.conj_ofReal]
    simp only [starRingEnd_apply, star_star]
    have hsq : (Real.sqrt ((monomialNormSq (a, b))⁻¹) : ℂ) *
        (Real.sqrt ((monomialNormSq (a, b))⁻¹) : ℂ) = ((monomialNormSq (a, b))⁻¹ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (monomialNormSq_pos _).le),
        Complex.ofReal_inv]
    calc (Real.sqrt ((monomialNormSq (a, b))⁻¹) : ℂ) * star (w.1 0) ^ a * star (w.1 1) ^ b *
          ((Real.sqrt ((monomialNormSq (a, b))⁻¹) : ℂ) * z.1 0 ^ a * z.1 1 ^ b)
        = ((Real.sqrt ((monomialNormSq (a, b))⁻¹) : ℂ) *
            (Real.sqrt ((monomialNormSq (a, b))⁻¹) : ℂ)) *
            (z.1 0 * star (w.1 0)) ^ a * (z.1 1 * star (w.1 1)) ^ b := by
          rw [mul_pow, mul_pow]; ring
      _ = ((monomialNormSq (a, b))⁻¹ : ℂ) * x ^ a * y ^ b := by rw [hsq]
  let S₀ : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  let d : ℕ × ℕ → ℂ := fun p ↦ ⟪qHypoFeature z p, qHypoFeature w p⟫_ℂ - s p
  have hd_zero : ∀ p ∉ S₀, d p = 0 := fun ⟨a, b⟩ hp ↦ by
    have h00 : (a, b) ≠ (0, 0) := fun h ↦ hp (by simp [S₀, h])
    have h10 : (a, b) ≠ (1, 0) := fun h ↦ hp (by simp [S₀, h])
    have h01 : (a, b) ≠ (0, 1) := fun h ↦ hp (by simp [S₀, h])
    have h11 : (a, b) ≠ (1, 1) := fun h ↦ hp (by simp [S₀, h])
    dsimp only [d, s]
    have hinv : (monomialNormSq (a, b))⁻¹ = 3 * ((a + b).choose a : ℝ) := by
      rw [monomialNormSq_eq_general h00 h10 h01 h11, choose_add_eq_div a b]; field_simp
    have hinvC : ((monomialNormSq (a, b))⁻¹ : ℂ) = (3 : ℂ) * ((a + b).choose a : ℂ) := by
      exact_mod_cast hinv
    rw [ht_eq a b, hinvC, sub_self]
  have hd_summ : Summable d := ht_summ.sub hs_summ
  have hsplit : ∑' p : ℕ × ℕ, ⟪qHypoFeature z p, qHypoFeature w p⟫_ℂ =
      (∑' p : ℕ × ℕ, s p) + ∑ p ∈ S₀, d p := by
    have hcongr : (fun p : ℕ × ℕ ↦ ⟪qHypoFeature z p, qHypoFeature w p⟫_ℂ) =
        fun p ↦ s p + d p := funext fun p ↦ (add_sub_cancel _ _).symm
    rw [hcongr, hs_summ.tsum_add hd_summ, tsum_eq_sum hd_zero]
  have hs_val : ∑' p : ℕ × ℕ, s p = 3 / (1 - (x + y)) := by
    rw [← antidiagSigmaEquiv.tsum_eq]
    have hs_sig : Summable fun p : Σ n : ℕ, Fin (n + 1) ↦ s (antidiagSigmaEquiv p) :=
      antidiagSigmaEquiv.summable_iff.mpr hs_summ
    rw [hs_sig.tsum_sigma' fun _ ↦ Summable.of_finite]
    have hrow : (fun n : ℕ ↦ ∑' i : Fin (n + 1), s (antidiagSigmaEquiv ⟨n, i⟩)) =
        fun n : ℕ ↦ (3 : ℂ) * (x + y) ^ n := funext fun n ↦ by
      rw [tsum_fintype]
      simp_rw [antidiagSigmaEquiv_apply, s, mul_assoc, ← Finset.mul_sum]
      rw [sum_antidiag_choose]
    change ∑' n : ℕ, (∑' i : Fin (n + 1), s (antidiagSigmaEquiv ⟨n, i⟩)) = _
    rw [hrow, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_xy, div_eq_mul_inv]
  have hd_val : ∑ p ∈ S₀, d p = -2 - (3 / 2 : ℂ) * (x + y) - (3 / 2 : ℂ) * (x * y) := by
    have hS0 : ∑ p ∈ S₀, d p = d (0, 0) + d (1, 0) + d (0, 1) + d (1, 1) := by
      dsimp only [S₀]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    rw [hS0]
    simp only [d, s, ht_eq, monomialNormSq_zero_zero, monomialNormSq_one_zero,
      monomialNormSq_zero_one, monomialNormSq_one_one]
    norm_num; ring
  rw [lp.inner_eq_tsum, hsplit, hs_val, hd_val, qHypoKernel_def, hxy_sum]
  simp only [x, y]; ring

/-- The kernel `qHypoKernel` is positive semidefinite. -/
theorem posSemidef_qHypoKernel : Matrix.PosSemidef qHypoKernel :=
  TauCeti.posSemidef_of_inner_eq inner_qHypoFeature_eq_qHypoKernel

instance instFactPosSemidefQHypoKernelOp :
    Fact (TauCeti.positiveDefiniteKernelOperator qHypoKernel).PosSemidef :=
  ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator posSemidef_qHypoKernel⟩

/-- The reproducing kernel Hilbert space `H_κ` on `Ball2` associated to `qHypoKernel`
(`sum-hyponormality.tex`, `L759`). -/
abbrev qHypoRKHS : Type := RKHS.OfKernel (TauCeti.positiveDefiniteKernelOperator qHypoKernel)

private lemma norm_exp_nat_mul_I (k : ℕ) (θ : ℝ) :
    ‖Complex.exp ((k : ℂ) * Complex.I * θ)‖ = 1 := by
  rw [show (k : ℂ) * Complex.I * θ = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma eq_zero_of_tsum_mul_exp_eq_zero {u : ℕ → ℂ} (hu : Summable fun n ↦ ‖u n‖)
    (hsum : ∀ θ : ℝ, ∑' n : ℕ, u n * Complex.exp ((n : ℂ) * Complex.I * θ) = 0) :
    ∀ m : ℕ, u m = 0 := fun m ↦ by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let F : ℕ → ℝ → ℂ := fun n θ ↦ u n * Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * θ)
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (F n) μ := fun _ ↦
    (Continuous.integrableOn_Ioc (by fun_prop)).integrable
  have hF_norm : ∀ n : ℕ, ∫ θ, ‖F n θ‖ ∂μ = (2 * Real.pi) * ‖u n‖ := fun n ↦ by
    have hnorm (θ : ℝ) : ‖F n θ‖ = ‖u n‖ := by
      have hexp : ‖Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * θ)‖ = 1 := by
        rw [show (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
            (((((n : ℤ) - (m : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [show F n θ = u n * Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * θ) from rfl,
        norm_mul, hexp, mul_one]
    simp_rw [hnorm, MeasureTheory.integral_const, MeasureTheory.measureReal_def]
    dsimp only [μ]; rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
    (by simp_rw [hF_norm]; exact hu.mul_left _)
  have hzero_integrand : (fun θ : ℝ ↦ ∑' n : ℕ, F n θ) = fun _ ↦ 0 := by
    ext θ
    have hpow : ∀ n : ℕ, F n θ = Complex.exp (-(m : ℂ) * Complex.I * θ) *
          (u n * Complex.exp ((n : ℂ) * Complex.I * θ)) := fun n ↦ by
      dsimp only [F]; rw [← mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hpow, tsum_mul_left, hsum θ, mul_zero]
  rw [hzero_integrand, MeasureTheory.integral_zero] at hint_tsum
  have hterm : ∀ n : ℕ, ∫ θ, F n θ ∂μ = if n = m then u m * (2 * Real.pi : ℂ) else 0 := fun n ↦ by
    rw [show ∫ θ, F n θ ∂μ = ∫ θ in (0 : ℝ)..2 * Real.pi, F n θ from
      (intervalIntegral.integral_of_le (by positivity)).symm]
    simp_rw [F, intervalIntegral.integral_const_mul]
    by_cases hnm : n = m
    · subst hnm; simp [intervalIntegral.integral_const, sub_zero, mul_comm]
    · have hc : (((n : ℤ) - (m : ℤ) : ℂ)) * Complex.I ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hnm)))
          Complex.I_ne_zero
      rw [integral_exp_mul_complex hc]
      have hexp0 : Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (0 : ℝ)) = 1 := by simp
      have hexp2 : Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * (2 * Real.pi : ℝ)) = 1 := by
        rw [show (((n : ℤ) - (m : ℤ) : ℂ)) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
            (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I ((n : ℤ) - m)
      rw [hexp2, hexp0, sub_self, zero_div, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hnm]
  rw [tsum_congr hterm, tsum_ite_eq] at hint_tsum
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  exact mul_eq_zero.mp hint_tsum |>.resolve_right hpi_ne

private noncomputable def circlePoint (θ₁ θ₂ : ℝ) : Ball2 :=
  ⟨WithLp.toLp 2 ![((1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * θ₁),
      ((1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * θ₂)], by
    rw [mem_ball_zero_iff]
    have hsq : ‖WithLp.toLp 2 ![((1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * θ₁),
        ((1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * θ₂)]‖ ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
        show ‖Complex.exp (Complex.I * (θ₁ : ℂ))‖ = 1 by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ₁,
        show ‖Complex.exp (Complex.I * (θ₂ : ℂ))‖ = 1 by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ₂]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![((1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * θ₁),
      ((1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * θ₂)])]⟩

/-- The span of `Set.range qHypoFeature` is dense in `WeightedShiftSpace`. -/
theorem qHypoFeature_dense_span :
    (Submodule.span ℂ (Set.range qHypoFeature)).topologicalClosure = ⊤ := by
  refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_)
  have horth : ∀ w : Ball2, ⟪qHypoFeature w, f⟫_ℂ = 0 := fun w ↦
    (Submodule.mem_orthogonal _ _).mp hf (qHypoFeature w)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, rfl⟩))
  let c : ℕ × ℕ → ℂ := fun p ↦ (Real.sqrt ((monomialNormSq p)⁻¹) : ℂ) * f p
  let d : ℕ × ℕ → ℂ := fun p ↦ c p * ((1 / 3 : ℝ) : ℂ) ^ p.1 * ((1 / 3 : ℝ) : ℂ) ^ p.2
  let w₀ : Ball2 := circlePoint 0 0
  have hbound_norm : Summable fun p : ℕ × ℕ ↦ ‖d p‖ := by
    have heq : ∀ p : ℕ × ℕ, ‖d p‖ = ‖qHypoFeature w₀ p‖ * ‖f p‖ := fun ⟨a, b⟩ ↦ by
      simp only [d, c, qHypoFeature_apply, w₀, circlePoint, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_mul, norm_pow, Complex.norm_real, norm_star]
      ring
    simp_rw [heq]
    exact lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) (qHypoFeature w₀) f
  have hprod_summ (θ₁ θ₂ : ℝ) : Summable fun p : ℕ × ℕ ↦
      d p * Complex.exp ((p.1 : ℂ) * Complex.I * θ₁) *
        Complex.exp ((p.2 : ℂ) * Complex.I * θ₂) :=
    (hbound_norm.congr fun ⟨a, b⟩ ↦ by simp only [norm_mul, norm_exp_nat_mul_I, mul_one]).of_norm
  have hrow_norm_summ : Summable fun a : ℕ ↦ ∑' b : ℕ, ‖d (a, b)‖ :=
    ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hbound_norm).2
  have hcol_norm_summ (a : ℕ) : Summable fun b : ℕ ↦ ‖d (a, b)‖ :=
    ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hbound_norm).1 a
  have hcol_summ (θ₂ : ℝ) (a : ℕ) :
      Summable fun b : ℕ ↦ d (a, b) * Complex.exp ((b : ℂ) * Complex.I * θ₂) :=
    ((hcol_norm_summ a).congr fun b ↦ by simp only [norm_mul, norm_exp_nat_mul_I, mul_one]).of_norm
  have hvanish_theta (θ₁ θ₂ : ℝ) :
      ∑' a : ℕ, (∑' b : ℕ, d (a, b) * Complex.exp ((b : ℂ) * Complex.I * θ₂)) *
        Complex.exp ((a : ℂ) * Complex.I * θ₁) = 0 := by
    have h0 := horth (circlePoint θ₁ θ₂)
    rw [lp.inner_eq_tsum] at h0
    have hterm : ∀ p : ℕ × ℕ, ⟪qHypoFeature (circlePoint θ₁ θ₂) p, f p⟫_ℂ =
        d p * Complex.exp ((p.1 : ℂ) * Complex.I * θ₁) *
          Complex.exp ((p.2 : ℂ) * Complex.I * θ₂) := fun ⟨a, b⟩ ↦ by
      rw [qHypoFeature_apply, RCLike.inner_apply, map_mul, map_mul, map_pow, map_pow,
        Complex.conj_ofReal]
      simp only [starRingEnd_apply, star_star]
      have hz0 : (circlePoint θ₁ θ₂).1 0 = ((1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * θ₁) := rfl
      have hz1 : (circlePoint θ₁ θ₂).1 1 = ((1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * θ₂) := rfl
      rw [hz0, hz1, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      dsimp only [d, c]; ring_nf
    simp_rw [hterm] at h0
    have hrow_inner (a : ℕ) : Summable fun b : ℕ ↦ d (a, b) *
        Complex.exp ((a : ℂ) * Complex.I * θ₁) * Complex.exp ((b : ℂ) * Complex.I * θ₂) := by
      simpa only [mul_right_comm _ (Complex.exp ((a : ℂ) * Complex.I * θ₁))] using
        (hcol_summ θ₂ a).mul_right (Complex.exp ((a : ℂ) * Complex.I * θ₁))
    have hsplit := (hprod_summ θ₁ θ₂).tsum_prod' hrow_inner
    have hrow_eq (a : ℕ) :
        (∑' b : ℕ, d (a, b) * Complex.exp ((a : ℂ) * Complex.I * θ₁) *
          Complex.exp ((b : ℂ) * Complex.I * θ₂)) =
        (∑' b : ℕ, d (a, b) * Complex.exp ((b : ℂ) * Complex.I * θ₂)) *
          Complex.exp ((a : ℂ) * Complex.I * θ₁) := by
      rw [← tsum_mul_right]; exact tsum_congr fun b ↦ by ring
    simp_rw [hrow_eq] at hsplit; exact hsplit.symm.trans h0
  have houter_zero (θ₂ : ℝ) (a : ℕ) :
      ∑' b : ℕ, d (a, b) * Complex.exp ((b : ℂ) * Complex.I * θ₂) = 0 :=
    eq_zero_of_tsum_mul_exp_eq_zero
      (hrow_norm_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦
        tsum_of_norm_bounded (hcol_norm_summ k).hasSum fun b ↦ by
          rw [norm_mul, norm_exp_nat_mul_I, mul_one])
      (fun θ₁ ↦ hvanish_theta θ₁ θ₂) a
  have hinner_zero (a b : ℕ) : d (a, b) = 0 :=
    eq_zero_of_tsum_mul_exp_eq_zero (hcol_norm_summ a) (fun θ₂ ↦ houter_zero θ₂ a) b
  ext ⟨a, b⟩
  have h0 := hinner_zero a b
  have hsqrt : (Real.sqrt ((monomialNormSq (a, b))⁻¹) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (inv_pos.mpr (monomialNormSq_pos (a, b)))).ne'
  dsimp only [d, c] at h0; rw [mul_assoc, mul_eq_zero] at h0
  rcases h0 with hc0 | hpow0
  · exact mul_eq_zero.mp hc0 |>.resolve_left hsqrt
  · exact absurd hpow0 (mul_ne_zero (pow_ne_zero a (by norm_num)) (pow_ne_zero b (by norm_num)))

private def featureLinComb : (Ball2 →₀ ℂ) →ₗ[ℂ] WeightedShiftSpace :=
  Finsupp.linearCombination ℂ qHypoFeature

private def rkhsKerLinComb : (Ball2 →₀ ℂ) →ₗ[ℂ] qHypoRKHS :=
  Finsupp.linearCombination ℂ fun z : Ball2 ↦ RKHS.kerFun qHypoRKHS z 1

private lemma denseRange_featureLinComb : DenseRange featureLinComb := by
  change Dense (Set.range (featureLinComb : (Ball2 →₀ ℂ) → WeightedShiftSpace))
  rw [← LinearMap.coe_range, featureLinComb, Finsupp.range_linearCombination]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr qHypoFeature_dense_span

private lemma denseRange_rkhsKerLinComb : DenseRange rkhsKerLinComb := by
  change Dense (Set.range (rkhsKerLinComb : (Ball2 →₀ ℂ) → qHypoRKHS))
  rw [← LinearMap.coe_range, rkhsKerLinComb, Finsupp.range_linearCombination,
    Submodule.dense_iff_topologicalClosure_eq_top]
  refine top_unique ?_
  rw [← RKHS.kerFun_dense qHypoRKHS]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, v, rfl⟩
  rw [show RKHS.kerFun qHypoRKHS x v = v • RKHS.kerFun qHypoRKHS x 1 from by
    simpa [smul_eq_mul] using map_smul (RKHS.kerFun qHypoRKHS x) v (1 : ℂ)]
  exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)

private lemma norm_rkhsKerLinComb_eq (c : Ball2 →₀ ℂ) :
    ‖rkhsKerLinComb c‖ = ‖featureLinComb c‖ := by
  refine Finsupp.norm_linearCombination_eq_of_inner_eq c fun z w ↦ ?_
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel,
    TauCeti.positiveDefiniteKernelOperator_apply, mul_one, RCLike.inner_apply, map_one, mul_one,
    inner_qHypoFeature_eq_qHypoKernel]

/-- The canonical unitary equivalence `U : WeightedShiftSpace ≃ₗᵢ[ℂ] qHypoRKHS` sending
`qHypoFeature z` to `RKHS.kerFun qHypoRKHS z 1` (`sum-hyponormality.tex`, `L764–773`). -/
def qHypoUnitary : WeightedShiftSpace ≃ₗᵢ[ℂ] qHypoRKHS :=
  (LinearEquiv.refl ℂ (Ball2 →₀ ℂ)).extendOfIsometry featureLinComb rkhsKerLinComb
    denseRange_featureLinComb denseRange_rkhsKerLinComb norm_rkhsKerLinComb_eq

/-- Action of `qHypoUnitary` on feature vectors `qHypoFeature z`. -/
@[simp] theorem qHypoUnitary_feature (z : Ball2) :
    qHypoUnitary (qHypoFeature z) = RKHS.kerFun qHypoRKHS z 1 := by
  have h := LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ (Ball2 →₀ ℂ))
    featureLinComb rkhsKerLinComb denseRange_featureLinComb denseRange_rkhsKerLinComb
    norm_rkhsKerLinComb_eq (Finsupp.single z (1 : ℂ))
  simpa [qHypoUnitary, featureLinComb, rkhsKerLinComb] using h

/-- Reproducing evaluation formula `(qHypoUnitary f) z = ⟪qHypoFeature z, f⟫_ℂ` (`z : Ball2`). -/
theorem qHypoUnitary_apply (f : WeightedShiftSpace) (z : Ball2) :
    (qHypoUnitary f) z = ⟪qHypoFeature z, f⟫_ℂ := by
  have hin : ⟪RKHS.kerFun qHypoRKHS z (1 : ℂ), qHypoUnitary f⟫_ℂ = (qHypoUnitary f) z := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]
  rw [← hin, ← qHypoUnitary_feature z, LinearIsometryEquiv.inner_map_map]

/-- Orthogonal monomials `z^α` in `qHypoRKHS` (`sum-hyponormality.tex`, `L764–772`). -/
def qHypoMonomial (α : ℕ × ℕ) : qHypoRKHS :=
  Real.sqrt (monomialNormSq α) • qHypoUnitary (lp.single 2 α (1 : ℂ))

/-- Unfolding of `qHypoMonomial`. -/
theorem qHypoMonomial_def (α : ℕ × ℕ) :
    qHypoMonomial α = Real.sqrt (monomialNormSq α) • qHypoUnitary (lp.single 2 α (1 : ℂ)) := by
  rfl

private lemma qHypoMonomial_eq_coe_smul (α : ℕ × ℕ) :
    qHypoMonomial α = (Real.sqrt (monomialNormSq α) : ℂ) • qHypoUnitary (lp.single 2 α (1 : ℂ)) :=
  rfl

/-- Pointwise evaluation `(qHypoMonomial α) z = z.1 0 ^ α.1 * z.1 1 ^ α.2`. -/
@[simp, grind =] theorem qHypoMonomial_apply (α : ℕ × ℕ) (z : Ball2) :
    (qHypoMonomial α) z = z.1 0 ^ α.1 * z.1 1 ^ α.2 := by
  rw [qHypoMonomial_eq_coe_smul, RKHS.coe_smul, Pi.smul_apply, qHypoUnitary_apply,
    lp.inner_single_right, qHypoFeature_apply, RCLike.inner_apply, map_mul, map_mul, map_pow,
    map_pow, Complex.conj_ofReal, one_mul, smul_eq_mul]
  simp only [starRingEnd_apply, star_star]
  have hsqrt : (Real.sqrt (monomialNormSq α) : ℂ) *
      (Real.sqrt ((monomialNormSq α)⁻¹) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (monomialNormSq_pos α).le,
      mul_inv_cancel₀ (monomialNormSq_pos α).ne', Real.sqrt_one, Complex.ofReal_one]
  calc (Real.sqrt (monomialNormSq α) : ℂ) *
        ((Real.sqrt ((monomialNormSq α)⁻¹) : ℂ) * z.1 0 ^ α.1 * z.1 1 ^ α.2)
      = ((Real.sqrt (monomialNormSq α) : ℂ) * (Real.sqrt ((monomialNormSq α)⁻¹) : ℂ)) *
          (z.1 0 ^ α.1 * z.1 1 ^ α.2) := by ring
    _ = z.1 0 ^ α.1 * z.1 1 ^ α.2 := by rw [hsqrt, one_mul]

/-- Orthogonality of `qHypoMonomial` in `qHypoRKHS` with squared norms `monomialNormSq α`. -/
theorem inner_qHypoMonomial (α β : ℕ × ℕ) :
    ⟪qHypoMonomial α, qHypoMonomial β⟫_ℂ =
      if α = β then (monomialNormSq α : ℂ) else 0 := by
  rw [qHypoMonomial_eq_coe_smul, qHypoMonomial_eq_coe_smul, inner_smul_left, inner_smul_right,
    LinearIsometryEquiv.inner_map_map, lp.inner_single_right, lp.coeFn_single, Complex.conj_ofReal]
  by_cases h : α = β
  · subst h; simp [Pi.single_eq_same, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (monomialNormSq_pos _).le]
  · simp [h]

/-- Squared norm of the monomial `z^α` in `qHypoRKHS` (`sum-hyponormality.tex`, `L766–772`). -/
theorem norm_sq_qHypoMonomial (α : ℕ × ℕ) : ‖qHypoMonomial α‖ ^ 2 = monomialNormSq α := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_qHypoMonomial]; simp

/-- The orthogonal monomials `{z^α}` have dense span in `qHypoRKHS` (`L765`). -/
theorem qHypoMonomial_dense_span :
    (Submodule.span ℂ (Set.range qHypoMonomial)).topologicalClosure = ⊤ := by
  refine Submodule.orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun g hg ↦ ?_)
  have hf_zero : qHypoUnitary.symm g = 0 := by
    ext α
    have h0 : ⟪qHypoMonomial α, g⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hg (qHypoMonomial α)
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨α, rfl⟩))
    rw [qHypoMonomial_eq_coe_smul, inner_smul_left, Complex.conj_ofReal] at h0
    have hsqrt_ne : (Real.sqrt (monomialNormSq α) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (monomialNormSq_pos α)).ne'
    have h1 := mul_eq_zero.mp h0 |>.resolve_left hsqrt_ne
    have h2 : ⟪qHypoUnitary (lp.single 2 α (1 : ℂ)), qHypoUnitary (qHypoUnitary.symm g)⟫_ℂ =
        0 := by simpa only [LinearIsometryEquiv.apply_symm_apply] using h1
    rw [LinearIsometryEquiv.inner_map_map, lp.inner_single_left, RCLike.inner_apply, map_one,
      mul_one] at h2
    exact h2
  simpa using congrArg qHypoUnitary hf_zero

/-- The coordinate multiplication operator `M_{z_j}` on `qHypoRKHS` obtained by conjugating
`qHypoShiftOp j` by `qHypoUnitary` (`sum-hyponormality.tex`, `L773–775`). -/
def qHypoMulOp (j : Fin 2) : qHypoRKHS →L[ℂ] qHypoRKHS :=
  (qHypoUnitary.toContinuousLinearEquiv : WeightedShiftSpace →L[ℂ] qHypoRKHS) ∘L
    qHypoShiftOp j ∘L
    (qHypoUnitary.symm.toContinuousLinearEquiv : qHypoRKHS →L[ℂ] WeightedShiftSpace)

/-- Unfolding of `qHypoMulOp`. -/
theorem qHypoMulOp_def (j : Fin 2) :
    qHypoMulOp j =
      (qHypoUnitary.toContinuousLinearEquiv : WeightedShiftSpace →L[ℂ] qHypoRKHS) ∘L
        qHypoShiftOp j ∘L
        (qHypoUnitary.symm.toContinuousLinearEquiv : qHypoRKHS →L[ℂ] WeightedShiftSpace) := by
  rfl

private lemma sqrt_inv_eq_weight_mul_sqrt_inv {w m₁ m₂ : ℝ} (hw0 : 0 ≤ w)
    (hm1 : 0 < m₁) (hm2 : 0 < m₂) (hsq : w ^ 2 = m₂ / m₁) :
    (w : ℂ) * (Real.sqrt m₂⁻¹ : ℂ) = (Real.sqrt m₁⁻¹ : ℂ) := by
  have hr : w * Real.sqrt m₂⁻¹ = Real.sqrt m₁⁻¹ := by
    rw [← Real.sqrt_sq hw0, hsq, ← Real.sqrt_mul (div_nonneg hm2.le hm1.le),
      div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hm2.ne', one_mul]
  exact_mod_cast hr

private lemma qHypoShiftOp_adjoint_feature (j : Fin 2) (z : Ball2) :
    (qHypoShiftOp j).adjoint (qHypoFeature z) = star (z.1 j) • qHypoFeature z := by
  ext ⟨a, b⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rw [qHypoShiftOp_adjoint_zero_apply, lp.coeFn_smul, Pi.smul_apply, qHypoFeature_apply,
      qHypoFeature_apply, smul_eq_mul]
    have hsqrt := sqrt_inv_eq_weight_mul_sqrt_inv (qHypoWeight_nonneg 0 (a, b))
      (monomialNormSq_pos (a, b)) (monomialNormSq_pos (a + 1, b)) (qHypoWeight_sq_zero a b)
    rw [pow_succ', ← hsqrt]; ring
  · rw [qHypoShiftOp_adjoint_one_apply, lp.coeFn_smul, Pi.smul_apply, qHypoFeature_apply,
      qHypoFeature_apply, smul_eq_mul]
    have hsqrt := sqrt_inv_eq_weight_mul_sqrt_inv (qHypoWeight_nonneg 1 (a, b))
      (monomialNormSq_pos (a, b)) (monomialNormSq_pos (a, b + 1)) (qHypoWeight_sq_one a b)
    rw [pow_succ', ← hsqrt]; ring

/-- Pointwise coordinate multiplication action `(qHypoMulOp j g) z = z.1 j * g z` on
`qHypoRKHS` (`sum-hyponormality.tex`, `L773–774`). -/
@[simp, grind =] theorem qHypoMulOp_apply_eval (j : Fin 2) (g : qHypoRKHS) (z : Ball2) :
    (qHypoMulOp j g) z = z.1 j * g z := by
  have hcomp : qHypoMulOp j g = qHypoUnitary (qHypoShiftOp j (qHypoUnitary.symm g)) := by
    rw [qHypoMulOp_def]; rfl
  rw [hcomp, qHypoUnitary_apply, ← ContinuousLinearMap.adjoint_inner_left,
    qHypoShiftOp_adjoint_feature, inner_smul_left, starRingEnd_apply, star_star]
  have hgz : ⟪qHypoFeature z, qHypoUnitary.symm g⟫_ℂ = g z := by
    rw [← qHypoUnitary_apply (qHypoUnitary.symm g) z, LinearIsometryEquiv.apply_symm_apply]
  rw [hgz]

/-- Intertwining identity `U ∘ W_j = M_{z_j} ∘ U` (`sum-hyponormality.tex`, `L773`). -/
theorem qHypoUnitary_intertwines (j : Fin 2) :
    (qHypoUnitary.toContinuousLinearEquiv : WeightedShiftSpace →L[ℂ] qHypoRKHS) ∘L
        qHypoShiftOp j =
      qHypoMulOp j ∘L
        (qHypoUnitary.toContinuousLinearEquiv : WeightedShiftSpace →L[ℂ] qHypoRKHS) := by
  ext f z; simp [qHypoMulOp_def]

end RKHSModel

/-! ### 2. Joint Spectral Radius `r(W) = 1` vs `√‖φ_W(I)‖ = √(4/3)` -/

section JointSpectralRadiusCounterexample

/-- Diagonal eigenvalues of `(tupleCPMap qHypoShift)^[k] 1`. -/
def cpIterDiag : ℕ → ℕ × ℕ → ℝ
  | 0, _ => 1
  | k + 1, (a, b) =>
      qHypoWeight 0 (a, b) ^ 2 * cpIterDiag k (a + 1, b) +
        qHypoWeight 1 (a, b) ^ 2 * cpIterDiag k (a, b + 1)

private lemma cpIterDiag_nonneg (k : ℕ) (p : ℕ × ℕ) : 0 ≤ cpIterDiag k p := by
  induction k generalizing p with
  | zero => simp [cpIterDiag]
  | succ k ih =>
    rcases p with ⟨a, b⟩
    exact add_nonneg (mul_nonneg (sq_nonneg _) (ih _)) (mul_nonneg (sq_nonneg _) (ih _))

/-- Coordinatewise diagonal action of `(tupleCPMap qHypoShift)^[k] 1`. -/
theorem tupleCPMap_iterate_one_qHypoShift_apply (k : ℕ) (f : WeightedShiftSpace) (a b : ℕ) :
    ((tupleCPMap qHypoShift)^[k] (1 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace) f) (a, b) =
      (cpIterDiag k (a, b) : ℂ) * f (a, b) := by
  induction k generalizing f a b with
  | zero => simp [cpIterDiag]
  | succ k ih =>
    rw [Function.iterate_succ_apply', tupleCPMap_apply, Fin.sum_univ_two, add_apply, lp.coeFn_add,
      Pi.add_apply, qHypoShift_apply, qHypoShift_apply]
    change (qHypoShiftOp 0).adjoint
        (((tupleCPMap qHypoShift)^[k] 1) (qHypoShiftOp 0 f)) (a, b) +
      (qHypoShiftOp 1).adjoint
        (((tupleCPMap qHypoShift)^[k] 1) (qHypoShiftOp 1 f)) (a, b) = _
    rw [qHypoShiftOp_adjoint_zero_apply, qHypoShiftOp_adjoint_one_apply, ih _ (a + 1) b,
      ih _ a (b + 1), qHypoShiftOp_zero_apply, qHypoShiftOp_one_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      cpIterDiag]
    push_cast [sq]; ring

/-- Explicit binomial-ratio formula for `cpIterDiag k (a, b)`. -/
theorem cpIterDiag_eq_sum (k a b : ℕ) :
    cpIterDiag k (a, b) =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : ℝ) * (monomialNormSq (a + i, b + (k - i)) / monomialNormSq (a, b)) := by
  induction k generalizing a b with
  | zero => simp [cpIterDiag, (monomialNormSq_pos (a, b)).ne']
  | succ k ih =>
    rw [cpIterDiag, ih (a + 1) b, ih a (b + 1), qHypoWeight_sq_zero, qHypoWeight_sq_one,
      Finset.mul_sum, Finset.mul_sum]
    have hma1 : monomialNormSq (a + 1, b) ≠ 0 := (monomialNormSq_pos _).ne'
    have hmb1 : monomialNormSq (a, b + 1) ≠ 0 := (monomialNormSq_pos _).ne'
    let g : ℕ → ℝ := fun i ↦ monomialNormSq (a + i, b + (k + 1 - i)) / monomialNormSq (a, b)
    have ht1 : (∑ i ∈ Finset.range (k + 1),
        (monomialNormSq (a + 1, b) / monomialNormSq (a, b)) * ((Nat.choose k i : ℝ) *
          (monomialNormSq (a + 1 + i, b + (k - i)) / monomialNormSq (a + 1, b)))) =
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * g (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [g, show a + 1 + i = a + (i + 1) by omega, show k + 1 - (i + 1) = k - i by omega]
        field_simp [hma1]
    have ht2 : (∑ i ∈ Finset.range (k + 1),
        (monomialNormSq (a, b + 1) / monomialNormSq (a, b)) * ((Nat.choose k i : ℝ) *
          (monomialNormSq (a + i, b + 1 + (k - i)) / monomialNormSq (a, b + 1)))) =
        ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * g i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [g, show b + 1 + (k - i) = b + (k + 1 - i) by omega]
        field_simp [hmb1]
    have hsum1 : (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * g (i + 1)) =
        ∑ j ∈ Finset.range (k + 2),
          (if j = 0 then (0 : ℝ) else (Nat.choose k (j - 1) : ℝ)) * g j := by
      rw [Finset.sum_range_succ' (fun j ↦ (if j = 0 then (0 : ℝ) else
        (Nat.choose k (j - 1) : ℝ)) * g j) (k + 1)]
      simp only [↓reduceIte, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hsum2 : (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * g i) =
        ∑ j ∈ Finset.range (k + 2), (Nat.choose k j : ℝ) * g j := by
      rw [Finset.sum_range_succ (fun j ↦ (Nat.choose k j : ℝ) * g j) (k + 1),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
      simp
    rw [ht1, ht2, hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul]; congr 1
    rcases j with _ | j
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
      push_cast; ring

/-- Chu–Vandermonde identity proved via `PowerSeries.mk_one_pow_eq_mk_choose_add`. -/
theorem chuVandermonde_choose_add (a b k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), Nat.choose (a + i) a * Nat.choose (b + (k - i)) b =
      Nat.choose (a + b + k + 1) (a + b + 1) := by
  have hps : ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (a + 1)) *
      ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (b + 1)) =
      (PowerSeries.mk 1 : PowerSeries ℤ) ^ (a + b + 1 + 1) := by
    rw [← pow_add]; congr 1; omega
  have hcoeff := congrArg (PowerSeries.coeff k) hps
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.antidiagonal_eq_map, Finset.sum_map] at hcoeff
  simp only [PowerSeries.coeff_mk] at hcoeff
  change ∑ x ∈ Finset.range (k + 1),
      (Nat.choose (a + x) a : ℤ) * (Nat.choose (b + (k - x)) b : ℤ) = _ at hcoeff
  have hleft : (∑ i ∈ Finset.range (k + 1),
      (Nat.choose (a + i) a : ℤ) * (Nat.choose (b + (k - i)) b : ℤ)) =
      (Nat.choose (a + b + k + 1) (a + b + 1) : ℤ) := by
    simpa only [add_right_comm] using hcoeff
  exact_mod_cast hleft

private lemma cpIterDiag_zero_zero_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    cpIterDiag k (0, 0) = (k + 1 : ℝ) / 3 := by
  rw [cpIterDiag_eq_sum]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * (monomialNormSq (0 + i, 0 + (k - i)) / monomialNormSq (0, 0)) =
        (1 / 3 : ℝ) := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlt : ∀ x y, x + y < 3 → (i, k - i) ≠ (x, y) := fun x y hxy h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h; omega
    simp only [Nat.zero_add, monomialNormSq_zero_zero, div_one]
    rw [monomialNormSq_eq_general (hlt 0 0 (by decide)) (hlt 1 0 (by decide))
      (hlt 0 1 (by decide)) (hlt 1 1 (by decide)), Nat.add_sub_of_le hik, choose_eq_div hik]
    have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((k - i).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

private lemma cpIterDiag_upper_of_three_le {k : ℕ} (hk : 3 ≤ k) (a b : ℕ) :
    cpIterDiag k (a, b) ≤ (k : ℝ) + 1 := by
  rw [cpIterDiag_eq_sum]
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  have hb : (b.factorial : ℝ) ≠ 0 := by positivity
  have hk' : (k.factorial : ℝ) ≠ 0 := by positivity
  have hab' : ((a + b).factorial : ℝ) ≠ 0 := by positivity
  have habk' : ((a + b + k).factorial : ℝ) ≠ 0 := by positivity
  have hinv_le : (monomialNormSq (a, b))⁻¹ ≤
      3 * (((a + b).factorial : ℝ) / (a.factorial * b.factorial : ℝ)) := by
    refine (inv_anti₀ (by positivity : 0 < (1 / 3 : ℝ) * ((a.factorial * b.factorial : ℝ) /
      ((a + b).factorial : ℝ))) (monomialNormSq_ge_third (a, b))).trans_eq ?_
    field_simp [ha, hb, hab']
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (Nat.choose k i : ℝ) * (monomialNormSq (a + i, b + (k - i)) / monomialNormSq (a, b)) ≤
        ((Nat.choose (a + i) a * Nat.choose (b + (k - i)) b : ℕ) : ℝ) /
          (Nat.choose (a + b + k) k : ℝ) := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum_deg : a + i + (b + (k - i)) = a + b + k := by omega
    have hlt : ∀ x y, x + y < 3 → (a + i, b + (k - i)) ≠ (x, y) := fun x y hxy h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h; omega
    have hgen := monomialNormSq_eq_general (hlt 0 0 (by decide)) (hlt 1 0 (by decide))
      (hlt 0 1 (by decide)) (hlt 1 1 (by decide))
    have hm_nonneg : 0 ≤ monomialNormSq (a + i, b + (k - i)) := (monomialNormSq_pos _).le
    calc (Nat.choose k i : ℝ) *
          (monomialNormSq (a + i, b + (k - i)) / monomialNormSq (a, b))
        = (Nat.choose k i : ℝ) * monomialNormSq (a + i, b + (k - i)) *
            (monomialNormSq (a, b))⁻¹ := by ring
      _ ≤ (Nat.choose k i : ℝ) * monomialNormSq (a + i, b + (k - i)) *
            (3 * (((a + b).factorial : ℝ) / (a.factorial * b.factorial : ℝ))) := by gcongr
      _ = ((Nat.choose (a + i) a * Nat.choose (b + (k - i)) b : ℕ) : ℝ) /
            (Nat.choose (a + b + k) k : ℝ) := by
          have hc4 : (Nat.choose (a + b + k) k : ℝ) =
              ((a + b + k).factorial : ℝ) / (((a + b).factorial : ℝ) * (k.factorial : ℝ)) := by
            rw [choose_eq_div (Nat.le_add_left k (a + b)), Nat.add_sub_cancel, mul_comm]
          rw [hgen, hsum_deg, choose_eq_div hik, Nat.cast_mul, choose_add_eq_div a i,
            choose_add_eq_div b (k - i), hc4]
          have hi' : (i.factorial : ℝ) ≠ 0 := by positivity
          have hki' : ((k - i).factorial : ℝ) ≠ 0 := by positivity
          field_simp [ha, hb, hi', hki', hk', hab', habk']
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div]
  have hchu := congrArg ((↑) : ℕ → ℝ) (chuVandermonde_choose_add a b k)
  rw [Nat.cast_sum] at hchu; rw [hchu]
  have hratio : ((Nat.choose (a + b + k + 1) (a + b + 1) : ℝ) /
      (Nat.choose (a + b + k) k : ℝ)) = ((a + b + k + 1 : ℝ) / (a + b + 1 : ℝ)) := by
    have hc_num := choose_eq_div (show a + b + 1 ≤ a + b + k + 1 by omega)
    have hc_den := choose_eq_div (Nat.le_add_left k (a + b))
    rw [show a + b + k + 1 - (a + b + 1) = k by omega] at hc_num
    rw [Nat.add_sub_cancel] at hc_den
    have hfac1 : ((a + b + k + 1).factorial : ℝ) =
        ((a : ℝ) + (b : ℝ) + (k : ℝ) + 1) * ((a + b + k).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((a + b + 1).factorial : ℝ) =
        ((a : ℝ) + (b : ℝ) + 1) * ((a + b).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hc_num, hc_den, hfac1, hfac2]
    have h4 : (a : ℝ) + (b : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk', hab', habk', h4]
  rw [hratio, div_le_iff₀ (by positivity)]
  have hnonneg : (0 : ℝ) ≤ ((a : ℝ) + (b : ℝ)) * (k : ℝ) := by positivity
  linarith

private lemma opNorm_diag_lp_le {D : WeightedShiftSpace →L[ℂ] WeightedShiftSpace}
    {d : ℕ × ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ f p, D f p = (d p : ℂ) * f p) (hd : ∀ p, 0 ≤ d p ∧ d p ≤ B) :
    ‖D‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound D hB fun f ↦ ?_
  have hle : ‖D f‖ ≤ ‖(B : ℂ) • f‖ := by
    refine lp.norm_mono (by norm_num) fun p ↦ ?_
    rw [hD f p, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hd p).1,
      Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hd p).2 (norm_nonneg _)
  refine hle.trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hB]

private lemma abs_diag_le_opNorm {D : WeightedShiftSpace →L[ℂ] WeightedShiftSpace}
    {d : ℕ × ℕ → ℝ} (hD : ∀ f p, D f p = (d p : ℂ) * f p) (p : ℕ × ℕ) (hd0 : 0 ≤ d p) :
    d p ≤ ‖D‖ := by
  let e : WeightedShiftSpace := lp.single 2 p (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e, lp.norm_single]
  have h1 : d p = ‖D e p‖ := by
    rw [hD e p, lp.coeFn_single, Pi.single_eq_same, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hd0]
  calc d p = ‖D e p‖ := h1
    _ ≤ ‖D e‖ := lp.norm_apply_le_norm (by norm_num) (D e) p
    _ ≤ ‖D‖ * ‖e‖ := D.le_opNorm e
    _ = ‖D‖ := by rw [he, mul_one]

/-- Lower bound `‖(tupleCPMap qHypoShift)^[k] 1‖ ≥ (k + 1) / 3` for `k ≥ 3`. -/
theorem opNorm_tupleCPMap_iterate_one_qHypoShift_lower {k : ℕ} (hk : 3 ≤ k) :
    (k + 1 : ℝ) / 3 ≤
      ‖(tupleCPMap qHypoShift)^[k] (1 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace)‖ := by
  have hle := abs_diag_le_opNorm
    (fun f ⟨a, b⟩ ↦ tupleCPMap_iterate_one_qHypoShift_apply k f a b) (0, 0)
    (cpIterDiag_nonneg k (0, 0))
  rwa [cpIterDiag_zero_zero_of_three_le hk] at hle

/-- Upper bound `‖(tupleCPMap qHypoShift)^[k] 1‖ ≤ k + 1` for `k ≥ 3`. -/
theorem opNorm_tupleCPMap_iterate_one_qHypoShift_upper {k : ℕ} (hk : 3 ≤ k) :
    ‖(tupleCPMap qHypoShift)^[k] (1 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace)‖ ≤
      (k : ℝ) + 1 :=
  opNorm_diag_lp_le (by positivity)
    (fun f ⟨a, b⟩ ↦ tupleCPMap_iterate_one_qHypoShift_apply k f a b)
    fun ⟨a, b⟩ ↦ ⟨cpIterDiag_nonneg k (a, b), cpIterDiag_upper_of_three_le hk a b⟩

/-- `‖(tupleCPMap qHypoShift)^[k] 1‖ ^ (1 / k) → 1` as `k → ∞`. -/
theorem tendsto_opNorm_tupleCPMap_iterate_one_qHypoShift :
    Tendsto
      (fun k : ℕ ↦
        ‖(tupleCPMap qHypoShift)^[k] (1 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace)‖ ^
          (1 / (k : ℝ)))
      atTop (𝓝 1) := by
  have hupper : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    have hlin : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h0 := (tendsto_rpow_div_mul_add 1 1 (-1) (by norm_num)).comp hlin
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [Function.comp_def]
    congr 2; ring
  have hconst : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 / 3 : ℝ) ^ x) 0 :=
      Real.continuousAt_const_rpow (by norm_num)
    have hlim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp hlim
  have hlower : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) / 3) ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    have hmul := hupper.mul hconst
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [div_eq_mul_inv, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with k hk
    exact Real.rpow_le_rpow (by positivity) (opNorm_tupleCPMap_iterate_one_qHypoShift_lower hk)
      (by positivity)
  · filter_upwards [eventually_ge_atTop 3] with k hk
    exact Real.rpow_le_rpow (norm_nonneg _) (opNorm_tupleCPMap_iterate_one_qHypoShift_upper hk)
      (by positivity)

/-- **Joint spectral radius of `qHypoShift`** (`sum-hyponormality.tex`, `L776`):
`ContinuousLinearMap.jointSpectralRadius qHypoShift = 1`. -/
theorem jointSpectralRadius_qHypoShift :
    ContinuousLinearMap.jointSpectralRadius qHypoShift = 1 := by
  have h1 := tendsto_opNorm_tupleCPMap_iterate_one_qHypoShift
  have h2 := ContinuousLinearMap.tendsto_opNorm_cpSum_pow_sq
    (fun j k ↦ (ContinuousLinearMap.isCommutingTuple_iff _).mp isCommutingTuple_qHypoShift j k)
  have hfn : (fun X : WeightedShiftSpace →L[ℂ] WeightedShiftSpace ↦
      ∑ j : Fin 2, (qHypoShift j).adjoint * X * qHypoShift j) =
      (tupleCPMap qHypoShift :
        (WeightedShiftSpace →L[ℂ] WeightedShiftSpace) →
          WeightedShiftSpace →L[ℂ] WeightedShiftSpace) :=
    (tupleCPMap_def qHypoShift).symm
  rw [hfn] at h2
  have hsq : ContinuousLinearMap.jointSpectralRadius qHypoShift ^ 2 = 1 :=
    tendsto_nhds_unique h2 h1
  nlinarith [ContinuousLinearMap.jointSpectralRadius_nonneg qHypoShift]

private lemma cpIterDiag_one_le_gen {a b : ℕ}
    (h00 : (a, b) ≠ (0, 0)) (h01 : (a, b) ≠ (0, 1))
    (h10 : (a, b) ≠ (1, 0)) (h11 : (a, b) ≠ (1, 1)) :
    cpIterDiag 1 (a, b) ≤ 4 / 3 := by
  have h2le : 2 ≤ a + b := by
    by_contra h
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
      first | exact h00 rfl | exact h01 rfl | exact h10 rfl | exact h11 rfl | omega
  simp only [cpIterDiag, mul_one]
  rw [qHypoWeight_zero_eq_general h00 h01 h10 h11, qHypoWeight_one_eq_zero_swap,
    qHypoWeight_zero_eq_general
      (fun h ↦ h00 (Prod.ext (by simp_all) (by simp_all)))
      (fun h ↦ h10 (Prod.ext (by simp_all) (by simp_all)))
      (fun h ↦ h01 (Prod.ext (by simp_all) (by simp_all)))
      (fun h ↦ h11 (Prod.ext (by simp_all) (by simp_all))),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), add_comm (b : ℝ) (a : ℝ)]
  have hden : (0 : ℝ) < (a : ℝ) + (b : ℝ) + 1 := by positivity
  rw [← add_div, div_le_iff₀ hden]
  have h2 : (2 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast h2le
  linarith

/-- **Norm of `tupleCPMap qHypoShift 1`** (`sum-hyponormality.tex`, `L776`):
`‖tupleCPMap qHypoShift 1‖ = 4 / 3`. -/
theorem norm_tupleCPMap_qHypoShift_one :
    ‖(tupleCPMap qHypoShift (1 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace) :
        WeightedShiftSpace →L[ℂ] WeightedShiftSpace)‖ = 4 / 3 := by
  have hdiag : ∀ (f : WeightedShiftSpace) (p : ℕ × ℕ),
      (tupleCPMap qHypoShift (1 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace)) f p =
        (cpIterDiag 1 p : ℂ) * f p := fun f ⟨a, b⟩ ↦ by
    simpa using tupleCPMap_iterate_one_qHypoShift_apply 1 f a b
  have hbound : ∀ p : ℕ × ℕ, 0 ≤ cpIterDiag 1 p ∧ cpIterDiag 1 p ≤ 4 / 3 := fun ⟨a, b⟩ ↦ by
    refine ⟨cpIterDiag_nonneg 1 (a, b), ?_⟩
    by_cases hgen : (a, b) ≠ (0, 0) ∧ (a, b) ≠ (0, 1) ∧ (a, b) ≠ (1, 0) ∧ (a, b) ≠ (1, 1)
    · exact cpIterDiag_one_le_gen hgen.1 hgen.2.1 hgen.2.2.1 hgen.2.2.2
    · have hlt : a ≤ 1 ∧ b ≤ 1 := by
        by_contra h; apply hgen; refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq <;> omega
      have hm20 : monomialNormSq (2, 0) = 1 / 3 := by
        rw [monomialNormSq_eq_general (by decide) (by decide) (by decide) (by decide)]
        norm_num [Nat.factorial]
      have hm02 : monomialNormSq (0, 2) = 1 / 3 := by
        rw [monomialNormSq_eq_general (by decide) (by decide) (by decide) (by decide)]
        norm_num [Nat.factorial]
      have hm21 : monomialNormSq (2, 1) = 1 / 9 := by
        rw [monomialNormSq_eq_general (by decide) (by decide) (by decide) (by decide)]
        norm_num [Nat.factorial]
      have hm12 : monomialNormSq (1, 2) = 1 / 9 := by
        rw [monomialNormSq_eq_general (by decide) (by decide) (by decide) (by decide)]
        norm_num [Nat.factorial]
      rcases hlt with ⟨ha, hb⟩
      interval_cases a <;> interval_cases b <;>
        norm_num [cpIterDiag, qHypoWeight_sq_zero, qHypoWeight_sq_one, hm20, hm02, hm21, hm12]
  have hup := opNorm_diag_lp_le (by norm_num) hdiag hbound
  have hlo := abs_diag_le_opNorm hdiag (0, 0) (cpIterDiag_nonneg 1 (0, 0))
  have h00 : cpIterDiag 1 (0, 0) = 4 / 3 := by
    norm_num [cpIterDiag, qHypoWeight_sq_zero, qHypoWeight_sq_one]
  rw [h00] at hlo
  exact le_antisymm hup hlo

/-- `qHypoShift` is **not** a normaloid 2-tuple (`sum-hyponormality.tex`, `L776`). -/
theorem not_isNormaloidTuple_qHypoShift : ¬ IsNormaloidTuple qHypoShift := by
  intro h
  have heq := (isNormaloidTuple_iff.mp h).2
  rw [jointSpectralRadius_qHypoShift, norm_tupleCPMap_qHypoShift_one] at heq
  have hsq : (1 : ℝ) ^ 2 = (√(4 / 3 : ℝ)) ^ 2 := congrArg (· ^ 2) heq
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Example `\label{q-hypo}` (`sum-hyponormality.tex`, `L708–778`)**: `qHypoShift` is a
commuting, sum-hyponormal unilateral weighted 2-shift on `WeightedShiftSpace` whose components are
not hyponormal, which is unitarily equivalent via `qHypoUnitary` to the coordinate multiplication
tuple `qHypoMulOp` on `qHypoRKHS`, and which satisfies `jointSpectralRadius qHypoShift = 1` and
`‖tupleCPMap qHypoShift 1‖ = 4 / 3`, so `¬ IsNormaloidTuple qHypoShift`. -/
theorem qHypoShift_counterexample :
    ContinuousLinearMap.IsCommutingTuple qHypoShift ∧
      IsSumHyponormal qHypoShift ∧
      ¬ (qHypoShift 0).IsHyponormal ∧
      ¬ (qHypoShift 1).IsHyponormal ∧
      (∀ j : Fin 2,
        (qHypoUnitary.toContinuousLinearEquiv : WeightedShiftSpace →L[ℂ] qHypoRKHS) ∘L
          qHypoShiftOp j =
          qHypoMulOp j ∘L
            (qHypoUnitary.toContinuousLinearEquiv : WeightedShiftSpace →L[ℂ] qHypoRKHS)) ∧
      ContinuousLinearMap.jointSpectralRadius qHypoShift = 1 ∧
      ‖(tupleCPMap qHypoShift (1 : WeightedShiftSpace →L[ℂ] WeightedShiftSpace) :
        WeightedShiftSpace →L[ℂ] WeightedShiftSpace)‖ = 4 / 3 ∧
      ¬ IsNormalTuple qHypoShift ∧
      ¬ IsNormaloidTuple qHypoShift :=
  ⟨isCommutingTuple_qHypoShift, isSumHyponormal_qHypoShift, not_isHyponormal_qHypoShift_zero,
    not_isHyponormal_qHypoShift_one, qHypoUnitary_intertwines, jointSpectralRadius_qHypoShift,
    norm_tupleCPMap_qHypoShift_one, fun hN ↦
      not_isHyponormal_qHypoShift_zero (hN.isHyponormalTuple.isHyponormal 0),
    not_isNormaloidTuple_qHypoShift⟩

end JointSpectralRadiusCounterexample

end Papers.arxiv_2609_19287
