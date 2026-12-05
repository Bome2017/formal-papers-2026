module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Farnia, Mohammad Jalali, Azim
   Ospanov, "Exposing Diversity Bias in Deep Generative Models: Statistical Origins and
   Correction of Diversity Error", arXiv:2602.14682 (v1), https://arxiv.org/abs/2602.14682v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2602_14682.Preliminaries
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Empirical-Support Entropy Projection and Sampling-Time Guidance

Formalizes Section 7.1 and Appendix B of Farnia, Jalali, and Ospanov (`arXiv:2602.14682v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- reweighted empirical measures on the probability simplex and fixed-support squared MMD/KD;
- empirical-support kernel covariance, von Neumann entropy (log-Vendi), concavity on the
  simplex (Proposition 3), and spectral equivalence with weighted Gram matrices;
- Fréchet gradient of empirical-support VNE and primal–dual exponentiated-gradient projection
  (Algorithm 1);
- order-2 inverse-RKE empirical-support projection via the Hadamard square of the Gram matrix
  (Algorithm 2) and sampling-time inverse-RKE diffusion guidance.
-/

namespace Papers.arxiv_2602_14682

open Filter
open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

public section

/-! ### Probability Simplex and Reweighted Empirical Measures -/

/-- The standard probability simplex `Δ_M = {q ∈ ℝ^M | q ≥ 0 ∧ ∑_i q_i = 1}`. -/
@[expose] def probSimplex (M : ℕ) : Set (Fin M → ℝ) :=
  {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}

/-- Defining formula for `probSimplex`. -/
theorem probSimplex_def (M : ℕ) : probSimplex M = {q | (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1} := rfl

/-- Membership characterization for `probSimplex`. -/
@[simp] theorem mem_probSimplex_iff {M : ℕ} {q : Fin M → ℝ} :
    q ∈ probSimplex M ↔ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 := Iff.rfl

/-- The probability simplex `Δ_M` is a convex subset of `Fin M → ℝ`. -/
theorem convex_probSimplex (M : ℕ) : Convex ℝ (probSimplex M) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hq₁.1 i)) (mul_nonneg hb (hq₂.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hq₁.2, hq₂.2, mul_one, hab]

/-- The uniform weight vector `q_0 = (1 / M) 𝟏` on `Fin M`. -/
@[expose] noncomputable def uniformWeights (M : ℕ) : Fin M → ℝ := fun _ => (M : ℝ)⁻¹

/-- Defining formula for `uniformWeights`. -/
theorem uniformWeights_def (M : ℕ) : uniformWeights M = fun _ => (M : ℝ)⁻¹ := rfl

/-- Coordinate evaluation of `uniformWeights`. -/
@[simp] theorem uniformWeights_apply (M : ℕ) (i : Fin M) : uniformWeights M i = (M : ℝ)⁻¹ := rfl

/-- For `1 ≤ M`, `uniformWeights M` lies in `probSimplex M`. -/
theorem uniformWeights_mem_probSimplex {M : ℕ} (hM : 1 ≤ M) :
    uniformWeights M ∈ probSimplex M := by
  refine ⟨fun _ => inv_nonneg.2 (Nat.cast_nonneg M), ?_⟩
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp [mul_inv_cancel₀ hM0]

/-- The reweighted empirical measure `Q_q = ∑_{i=1}^M q_i δ_{x_i}` supported on `{x_i}`. -/
@[expose] noncomputable def reweightedEmpiricalMeasure {X : Type*} [MeasurableSpace X] {M : ℕ}
    (x : Fin M → X) (q : Fin M → ℝ) : MeasureTheory.Measure X :=
  ∑ i : Fin M, (ENNReal.ofReal (q i)) • MeasureTheory.Measure.dirac (x i)

/-- Defining formula for `reweightedEmpiricalMeasure`. -/
theorem reweightedEmpiricalMeasure_def {X : Type*} [MeasurableSpace X] {M : ℕ}
    (x : Fin M → X) (q : Fin M → ℝ) :
    reweightedEmpiricalMeasure x q =
      ∑ i : Fin M, (ENNReal.ofReal (q i)) • MeasureTheory.Measure.dirac (x i) := rfl

/-- For `q ∈ probSimplex M`, `reweightedEmpiricalMeasure x q` is a probability measure. -/
theorem isProbabilityMeasure_reweightedEmpiricalMeasure {X : Type*} [MeasurableSpace X] {M : ℕ}
    (x : Fin M → X) {q : Fin M → ℝ} (hq : q ∈ probSimplex M) :
    MeasureTheory.IsProbabilityMeasure (reweightedEmpiricalMeasure x q) where
  measure_univ := by
    simp [reweightedEmpiricalMeasure_def,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq.1 i), hq.2]

/-! ### Squared MMD / KD on a Fixed Support -/

/-- Squared kernel distance `KD^2(Q_q, Q_{q'}) = ∑_{i,j} (q_i - q'_i)(q_j - q'_j) K_{ij}`. -/
@[expose] def empiricalSupportKDSq {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (q q' : Fin M → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i - q' i) * (q j - q' j) * K i j

/-- Defining formula for `empiricalSupportKDSq`. -/
theorem empiricalSupportKDSq_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (q q' : Fin M → ℝ) :
    empiricalSupportKDSq K q q' = ∑ i, ∑ j, (q i - q' i) * (q j - q' j) * K i j := rfl

/-- Matrix-vector quadratic form identity `KD^2(Q_q, Q_{q'}) = (q - q')ᵀ K (q - q')`. -/
theorem empiricalSupportKDSq_eq_dotProduct_mulVec {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (q q' : Fin M → ℝ) :
    empiricalSupportKDSq K q q' = (q - q') ⬝ᵥ K.mulVec (q - q') := by
  simp only [empiricalSupportKDSq_def, dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- When `K` is positive semidefinite, `empiricalSupportKDSq K q q'` is nonnegative. -/
theorem empiricalSupportKDSq_nonneg {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosSemidef)
    (q q' : Fin M → ℝ) : 0 ≤ empiricalSupportKDSq K q q' := by
  rw [empiricalSupportKDSq_eq_dotProduct_mulVec]
  simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hK).2 (q - q')

/-- `empiricalSupportKDSq K q q = 0`. -/
@[simp] theorem empiricalSupportKDSq_self {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (q : Fin M → ℝ) :
    empiricalSupportKDSq K q q = 0 := by
  simp [empiricalSupportKDSq_def]

private theorem quad_convex_combination_identity {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (u v : Fin M → ℝ) (a b : ℝ) (hab : a + b = 1) :
    a * (u ⬝ᵥ K.mulVec u) + b * (v ⬝ᵥ K.mulVec v) -
      (a • u + b • v) ⬝ᵥ K.mulVec (a • u + b • v) =
      a * b * ((u - v) ⬝ᵥ K.mulVec (u - v)) := by
  have hlin : K.mulVec (a • u + b • v) = a • K.mulVec u + b • K.mulVec v := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hsub : K.mulVec (u - v) = K.mulVec u - K.mulVec v := Matrix.mulVec_sub K u v
  rw [hlin, hsub]
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← sub_eq_zero]
  have hcomb :
      (∑ i : Fin M, a * (u i * K.mulVec u i)) + (∑ i : Fin M, b * (v i * K.mulVec v i)) -
        (∑ i : Fin M, (a * u i + b * v i) * (a * K.mulVec u i + b * K.mulVec v i)) -
        (∑ i : Fin M, a * b * ((u i - v i) * (K.mulVec u i - K.mulVec v i))) =
      (a - a ^ 2 - a * b) * (∑ i, u i * K.mulVec u i) +
        (b - b ^ 2 - a * b) * (∑ i, v i * K.mulVec v i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hcomb]
  have ha1 : a - a ^ 2 - a * b = 0 := by linear_combination -a * hab
  have hb1 : b - b ^ 2 - a * b = 0 := by linear_combination -b * hab
  rw [ha1, hb1]; ring

/-- For PSD `K`, `q ↦ empiricalSupportKDSq K q q₀` is convex on `Set.univ`. -/
theorem convexOn_empiricalSupportKDSq {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosSemidef)
    (q₀ : Fin M → ℝ) : ConvexOn ℝ Set.univ (fun q => empiricalSupportKDSq K q q₀) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, empiricalSupportKDSq_eq_dotProduct_mulVec]
  have hcomb : (a • q₁ + b • q₂) - q₀ = a • (q₁ - q₀) + b • (q₂ - q₀) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination q₀ i * hab
  rw [hcomb]
  have hid := quad_convex_combination_identity K (q₁ - q₀) (q₂ - q₀) a b hab
  have hnonneg : 0 ≤ a * b * ((q₁ - q₀ - (q₂ - q₀)) ⬝ᵥ K.mulVec (q₁ - q₀ - (q₂ - q₀))) :=
    mul_nonneg (mul_nonneg ha hb)
      (by simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.1 hK).2 (q₁ - q₀ - (q₂ - q₀)))
  linarith

/-- Continuous linear functional `dq ↦ dq ⬝ᵥ g` (`∑ i, dq i * g i`) on `Fin M → ℝ`
representing inner product with a gradient vector `g : Fin M → ℝ`. -/
def dotProductCLM {M : ℕ} (g : Fin M → ℝ) : (Fin M → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin M, (g i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) i

/-- Defining formula for `dotProductCLM`. -/
theorem dotProductCLM_def {M : ℕ} (g : Fin M → ℝ) :
    dotProductCLM g =
      ∑ i : Fin M, (g i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) i := by
  rfl

/-- Evaluation of `dotProductCLM g` on a perturbation `dq : Fin M → ℝ`. -/
@[simp] theorem dotProductCLM_apply {M : ℕ} (g dq : Fin M → ℝ) :
    dotProductCLM g dq = dq ⬝ᵥ g := by
  simp only [dotProductCLM_def, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct, mul_comm]

/-- Fréchet derivative of fixed-support squared kernel distance `q ↦ (q - q₀)ᵀ K (q - q₀)`
for any real symmetric (`IsHermitian`) matrix `K`: its differential is
`dotProductCLM (2 K (q - q₀))`. -/
theorem hasFDerivAt_empiricalSupportKDSq {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : K.IsHermitian) (q₀ q : Fin M → ℝ) :
    HasFDerivAt (fun q' => empiricalSupportKDSq K q' q₀)
      (dotProductCLM ((2 : ℝ) • K.mulVec (q - q₀))) q := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsymm : ∀ i j : Fin M, K j i = K i j := fun i j => by
    simpa using congrArg (fun A => A i j) hK
  have hrem : ∀ h : Fin M → ℝ,
      empiricalSupportKDSq K (q + h) q₀ - empiricalSupportKDSq K q q₀ -
          dotProductCLM ((2 : ℝ) • K.mulVec (q - q₀)) h =
        ∑ i : Fin M, ∑ j : Fin M, h i * h j * K i j := fun h => by
    have hsplit :
        (∑ i : Fin M, ∑ j : Fin M, (q i + h i - q₀ i) * (q j + h j - q₀ j) * K i j) -
          (∑ i : Fin M, ∑ j : Fin M, (q i - q₀ i) * (q j - q₀ j) * K i j) =
        (∑ i : Fin M, ∑ j : Fin M, (q i - q₀ i) * h j * K i j) +
          (∑ i : Fin M, ∑ j : Fin M, h i * (q j - q₀ j) * K i j) +
          ∑ i : Fin M, ∑ j : Fin M, h i * h j * K i j := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hswap :
        (∑ i : Fin M, ∑ j : Fin M, (q i - q₀ i) * h j * K i j) =
          ∑ i : Fin M, ∑ j : Fin M, h i * (q j - q₀ j) * K i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsymm i j]
      ring
    have hlin : dotProductCLM ((2 : ℝ) • K.mulVec (q - q₀)) h =
        2 * ∑ i : Fin M, ∑ j : Fin M, h i * (q j - q₀ j) * K i j := by
      simp only [dotProductCLM_apply, dotProduct, Pi.smul_apply, Matrix.mulVec, Pi.sub_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [empiricalSupportKDSq_def, Pi.add_apply]
    linarith [hsplit, hswap, hlin]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let B : ℝ := (M : ℝ) ^ 2 * ‖K‖ + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Fin M → ℝ) (div_pos hc hB_pos)] with h hh
  have hh_norm : ‖h‖ < c / B := by simpa [Metric.mem_ball, dist_zero_right] using hh
  rw [hrem h, Real.norm_eq_abs]
  have hbound : |∑ i : Fin M, ∑ j : Fin M, h i * h j * K i j| ≤
      (M : ℝ) ^ 2 * ‖K‖ * ‖h‖ ^ 2 := by
    calc |∑ i : Fin M, ∑ j : Fin M, h i * h j * K i j|
        ≤ ∑ i : Fin M, ∑ j : Fin M, |h i * h j * K i j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin M, ∑ _j : Fin M, (‖h‖ * ‖h‖ * ‖K‖) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hi : |h i| ≤ ‖h‖ := Real.norm_eq_abs (h i) ▸ norm_le_pi_norm h i
          have hj : |h j| ≤ ‖h‖ := Real.norm_eq_abs (h j) ▸ norm_le_pi_norm h j
          have hkij : |K i j| ≤ ‖K‖ :=
            Real.norm_eq_abs (K i j) ▸ (norm_le_pi_norm (K i) j).trans (norm_le_pi_norm K i)
          exact mul_le_mul (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _))
            hkij (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (M : ℝ) ^ 2 * ‖K‖ * ‖h‖ ^ 2 := by simp [sq]; ring
  have hBh : B * ‖h‖ ≤ c := by
    have := (lt_div_iff₀ hB_pos).1 hh_norm
    linarith
  calc |∑ i : Fin M, ∑ j : Fin M, h i * h j * K i j|
      ≤ (M : ℝ) ^ 2 * ‖K‖ * ‖h‖ ^ 2 := hbound
    _ ≤ B * ‖h‖ ^ 2 := by
        dsimp [B]; nlinarith [sq_nonneg ‖h‖]
    _ = (B * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hBh (norm_nonneg h)

/-! ### Empirical-Support VNE, Concavity, Gradient, and Weighted Gram Matrices -/

/-- The empirical-support kernel covariance matrix `C(q) = ∑_{i=1}^M q_i φ(x_i) φ(x_i)ᵀ`. -/
@[expose] def weightedKernelCovariance {X : Type*} {d M : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (x : Fin M → X) (q : Fin M → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin M, q i • Matrix.vecMulVec (φ (x i)) (φ (x i))

/-- Defining formula for `weightedKernelCovariance`. -/
theorem weightedKernelCovariance_def {X : Type*} {d M : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (x : Fin M → X) (q : Fin M → ℝ) :
    weightedKernelCovariance φ x q =
      ∑ i : Fin M, q i • Matrix.vecMulVec (φ (x i)) (φ (x i)) := rfl

/-- Entrywise formula for `weightedKernelCovariance`. -/
@[simp] theorem weightedKernelCovariance_apply {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (q : Fin M → ℝ) (r c : Fin d) :
    weightedKernelCovariance φ x q r c = ∑ i : Fin M, q i * (φ (x i) r * φ (x i) c) := by
  simp [weightedKernelCovariance_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- At uniform weights `q_0 = M⁻¹ 𝟏`, `weightedKernelCovariance` agrees with
`empiricalKernelCovariance`. -/
theorem weightedKernelCovariance_uniform {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) :
    weightedKernelCovariance φ x (uniformWeights M) = empiricalKernelCovariance φ x := by
  rw [empiricalKernelCovariance_eq_avg_vecMulVec, weightedKernelCovariance_def, Finset.smul_sum]
  rfl

private theorem vecMulVec_posSemidef {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · have hquad : star w ⬝ᵥ (Matrix.vecMulVec v v).mulVec w = (∑ i : Fin d, w i * v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial, sq,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]; exact sq_nonneg _

/-- For componentwise nonnegative weights `q ≥ 0`, `weightedKernelCovariance φ x q` is PSD. -/
theorem weightedKernelCovariance_posSemidef {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    (weightedKernelCovariance φ x q).PosSemidef := by
  rw [weightedKernelCovariance_def]
  refine Finset.sum_induction _
    (fun (A : Matrix (Fin d) (Fin d) ℝ) => A.PosSemidef)
    (fun _ _ hA hB => hA.add hB) Matrix.PosSemidef.zero fun i _ => ?_
  exact (vecMulVec_posSemidef (φ (x i))).smul (hq i)

/-- Under a normalized kernel and `q ∈ probSimplex M`,
`(weightedKernelCovariance φ x q).trace = 1`. -/
theorem trace_weightedKernelCovariance {X : Type*} {d M : ℕ} {k : X → X → ℝ}
    (hk : IsNormalizedPDKernel k) {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ)
    (x : Fin M → X) {q : Fin M → ℝ} (hq : q ∈ probSimplex M) :
    (weightedKernelCovariance φ x q).trace = 1 := by
  have htr_i : ∀ i : Fin M, (Matrix.vecMulVec (φ (x i)) (φ (x i))).trace = 1 := fun i => by
    have hinner : ⟪φ (x i), φ (x i)⟫ = 1 := by rw [← hφ (x i) (x i), hk.diag_one]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, mul_comm] using
      hinner
  rw [weightedKernelCovariance_def, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, htr_i, mul_one, hq.2]

/-- The empirical-support von Neumann entropy `H_{VNE}(q) = H(C(q))`. -/
@[expose] noncomputable def empiricalSupportVNE {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (q : Fin M → ℝ) : ℝ :=
  (weightedKernelCovariance φ x q).vonNeumannEntropy

/-- Defining formula for `empiricalSupportVNE`. -/
theorem empiricalSupportVNE_def {X : Type*} {d M : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (x : Fin M → X) (q : Fin M → ℝ) :
    empiricalSupportVNE φ x q = (weightedKernelCovariance φ x q).vonNeumannEntropy := rfl

private def weightedKernelCovarianceLinearMap {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) :
    (Fin M → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun := weightedKernelCovariance φ x
  map_add' q₁ q₂ := by
    simp only [weightedKernelCovariance_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c q := by
    simp only [weightedKernelCovariance_def, Pi.smul_apply, smul_eq_mul, mul_smul,
      Finset.smul_sum, RingHom.id_apply]

/-- Proposition 3 (`prop:app_vne_concavity`): `q ↦ H_{VNE}(q)` is concave on `probSimplex M`. -/
theorem empiricalSupportVNE_concaveOn_simplex {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) :
    ConcaveOn ℝ (probSimplex M) (empiricalSupportVNE φ x) := by
  have hcomp : ConcaveOn ℝ
      ((weightedKernelCovarianceLinearMap φ x) ⁻¹' {ρ : Matrix (Fin d) (Fin d) ℝ | ρ.PosSemidef})
      (empiricalSupportVNE φ x) :=
    Matrix.concaveOn_vonNeumannEntropy.comp_linearMap (weightedKernelCovarianceLinearMap φ x)
  exact ⟨convex_probSimplex M, fun q₁ hq₁ q₂ hq₂ a b ha hb hab =>
    hcomp.2 (weightedKernelCovariance_posSemidef φ x hq₁.1)
      (weightedKernelCovariance_posSemidef φ x hq₂.1) ha hb hab⟩

/-- Corollary of Proposition 3: for every `ρ ∈ ℝ`, the superlevel set
`{q ∈ Δ_M | ρ ≤ H_{VNE}(q)}` is convex. -/
theorem convex_empiricalSupportVNESuperlevelSet {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (ρ : ℝ) :
    Convex ℝ {q ∈ probSimplex M | ρ ≤ empiricalSupportVNE φ x q} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨convex_probSimplex M hq₁.1 hq₂.1 ha hb hab, ?_⟩
  have hconc := (empiricalSupportVNE_concaveOn_simplex φ x).2 hq₁.1 hq₂.1 ha hb hab
  have hlin : ρ ≤ a * empiricalSupportVNE φ x q₁ + b * empiricalSupportVNE φ x q₂ := by
    calc ρ = (a + b) * ρ := by rw [hab, one_mul]
      _ = a * ρ + b * ρ := add_mul a b ρ
      _ ≤ a * empiricalSupportVNE φ x q₁ + b * empiricalSupportVNE φ x q₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁.2 ha) (mul_le_mul_of_nonneg_left hq₂.2 hb)
  exact hlin.trans hconc

/-- The weighted Gram matrix `A(q) = diag(√q) K diag(√q)`. -/
@[expose] noncomputable def weightedGramMatrix {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (q : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun i => Real.sqrt (q i)) * K * Matrix.diagonal (fun i => Real.sqrt (q i))

/-- Defining formula for `weightedGramMatrix`. -/
theorem weightedGramMatrix_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (q : Fin M → ℝ) :
    weightedGramMatrix K q =
      Matrix.diagonal (fun i => Real.sqrt (q i)) * K *
        Matrix.diagonal (fun i => Real.sqrt (q i)) := rfl

/-- Entrywise formula for `weightedGramMatrix`. -/
@[simp] theorem weightedGramMatrix_apply {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (q : Fin M → ℝ)
    (i j : Fin M) : weightedGramMatrix K q i j = Real.sqrt (q i) * K i j * Real.sqrt (q j) := by
  simp [weightedGramMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]

/-- Spectral equivalence (`eq:app_Aq`): for `q ≥ 0` and `k(x, y) = ⟪φ(x), φ(y)⟫`,
`H_{VNE}(q) = H(diag(√q) K diag(√q))`. -/
theorem empiricalSupportVNE_eq_weightedGramMatrix {X : Type*} {d M : ℕ} {k : X → X → ℝ}
    {φ : X → EuclideanSpace ℝ (Fin d)} (hφ : HasFeatureMap k φ) (x : Fin M → X)
    {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    empiricalSupportVNE φ x q =
      (weightedGramMatrix (sampleGramMatrix k x) q).vonNeumannEntropy := by
  let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i => Real.sqrt (q i))
  let B : Matrix (Fin M) (Fin d) ℝ := D * featureMatrix φ x
  have hBB : B * Bᴴ = weightedGramMatrix (sampleGramMatrix k x) q := by
    calc B * Bᴴ = (D * featureMatrix φ x) * ((featureMatrix φ x)ᵀ * D) := by
          simp [B, D, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
            Matrix.diagonal_transpose]
      _ = D * (featureMatrix φ x * (featureMatrix φ x)ᵀ) * D := by
          simp only [Matrix.mul_assoc]
      _ = weightedGramMatrix (sampleGramMatrix k x) q := by
          rw [← sampleGramMatrix_eq_mul_transpose hφ x, weightedGramMatrix_def]
  have hDD : D * D = Matrix.diagonal q := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Matrix.mul_apply, Matrix.diagonal_apply, Real.mul_self_sqrt (hq i)]
    · simp [D, hij, Matrix.mul_apply, Matrix.diagonal_apply]
  have hBB' : Bᴴ * B = weightedKernelCovariance φ x q := by
    have hmul : Bᴴ * B = (featureMatrix φ x)ᵀ * ((D * D) * featureMatrix φ x) := by
      simp only [B, D, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hmul, hDD]
    ext r c
    simp only [weightedKernelCovariance_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      featureMatrix_apply]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [empiricalSupportVNE_def, ← hBB, ← hBB', vonNeumannEntropy_conjTranspose_mul_self_eq B]

/-- For any positive semidefinite Gram matrix `K`, `weightedGramMatrix K q` is positive
semidefinite. -/
theorem weightedGramMatrix_posSemidef {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosSemidef)
    (q : Fin M → ℝ) : (weightedGramMatrix K q).PosSemidef := by
  let D : Matrix (Fin M) (Fin M) ℝ := Matrix.diagonal (fun i => Real.sqrt (q i))
  have hD : Dᴴ = D := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hmul : weightedGramMatrix K q = D * K * Dᴴ := by
    rw [hD, weightedGramMatrix_def]
  rw [hmul]
  exact hK.mul_mul_conjTranspose_same D

/-- For any unit-diagonal matrix `K` and `q ∈ probSimplex M`,
`(weightedGramMatrix K q).trace = 1`. -/
theorem trace_weightedGramMatrix {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    (hdiag : ∀ i, K i i = 1) {q : Fin M → ℝ} (hq : q ∈ probSimplex M) :
    (weightedGramMatrix K q).trace = 1 := by
  have hterm : ∀ i : Fin M, Real.sqrt (q i) * K i i * Real.sqrt (q i) = q i := fun i => by
    rw [hdiag i, mul_one, Real.mul_self_sqrt (hq.1 i)]
  simp only [Matrix.trace, Matrix.diag_apply, weightedGramMatrix_apply, hterm, hq.2]

/-- For any PSD Gram matrix `K` and `q ≥ 0`, `(weightedGramMatrix K q).vonNeumannEntropy` equals
`empiricalSupportVNE (gramSqrtFeature K) id q` via the Hermitian square root `cfc Real.sqrt K`. -/
theorem weightedGramMatrix_vonNeumannEntropy_eq_gramSqrt {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : K.PosSemidef) {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i) :
    (weightedGramMatrix K q).vonNeumannEntropy =
      empiricalSupportVNE (gramSqrtFeature K) id q := by
  have hgram : sampleGramMatrix (fun i j : Fin M => K i j) id = K := by ext i j; rfl
  rw [← hgram]
  exact (empiricalSupportVNE_eq_weightedGramMatrix (hasFeatureMap_gramSqrtFeature hK) id hq).symm

/-- **Proposition 3 in Gram-matrix form (`eq:main_posthoc_projection`, `prop:app_vne_concavity`)**:
for any positive semidefinite Gram matrix `K : Matrix (Fin M) (Fin M) ℝ` (without requiring a
finite-dimensional RKHS feature map), `q ↦ H(diag(√q) K diag(√q))` is concave on `probSimplex M`. -/
theorem weightedGramMatrix_vonNeumannEntropy_concaveOn_simplex {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosSemidef) :
    ConcaveOn ℝ (probSimplex M) (fun q => (weightedGramMatrix K q).vonNeumannEntropy) := by
  refine ⟨convex_probSimplex M, fun q₁ hq₁ q₂ hq₂ a b ha hb hab => ?_⟩
  have hq_comb : a • q₁ + b • q₂ ∈ probSimplex M := convex_probSimplex M hq₁ hq₂ ha hb hab
  dsimp only
  rw [weightedGramMatrix_vonNeumannEntropy_eq_gramSqrt hK hq₁.1,
    weightedGramMatrix_vonNeumannEntropy_eq_gramSqrt hK hq₂.1,
    weightedGramMatrix_vonNeumannEntropy_eq_gramSqrt hK hq_comb.1]
  exact (empiricalSupportVNE_concaveOn_simplex (gramSqrtFeature K) id).2 hq₁ hq₂ ha hb hab

/-- Convexity of the Gram-matrix VNE superlevel set
`{q ∈ Δ_M | ρ ≤ H(diag(√q) K diag(√q))}` for any PSD matrix `K`. -/
theorem convex_weightedGramMatrix_vonNeumannEntropy_superlevelSet {M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosSemidef) (ρ : ℝ) :
    Convex ℝ {q ∈ probSimplex M | ρ ≤ (weightedGramMatrix K q).vonNeumannEntropy} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  refine ⟨convex_probSimplex M hq₁.1 hq₂.1 ha hb hab, ?_⟩
  have hconc := (weightedGramMatrix_vonNeumannEntropy_concaveOn_simplex hK).2
    hq₁.1 hq₂.1 ha hb hab
  have hlin : ρ ≤ a * (weightedGramMatrix K q₁).vonNeumannEntropy +
      b * (weightedGramMatrix K q₂).vonNeumannEntropy := by
    calc ρ = (a + b) * ρ := by rw [hab, one_mul]
      _ = a * ρ + b * ρ := add_mul a b ρ
      _ ≤ a * (weightedGramMatrix K q₁).vonNeumannEntropy +
            b * (weightedGramMatrix K q₂).vonNeumannEntropy :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁.2 ha) (mul_le_mul_of_nonneg_left hq₂.2 hb)
  exact hlin.trans hconc

/-- Concavity of `q ↦ H(diag(√q) K(x) diag(√q))` on `probSimplex M` for any normalized PSD kernel
`k` (including infinite-dimensional RKHS kernels such as `gaussianRBFKernel σ`). -/
theorem sampleGramMatrix_weighted_vonNeumannEntropy_concaveOn_simplex {X : Type*} {M : ℕ}
    {k : X → X → ℝ} (hk : IsNormalizedPDKernel k) (x : Fin M → X) :
    ConcaveOn ℝ (probSimplex M)
      (fun q => (weightedGramMatrix (sampleGramMatrix k x) q).vonNeumannEntropy) :=
  weightedGramMatrix_vonNeumannEntropy_concaveOn_simplex (sampleGramMatrix_posSemidef hk x)

/-- Partial derivative component `∂H_{VNE}(q)/∂q_i = -tr(φ(x_i)φ(x_i)ᵀ (log C(q) + I))`. -/
@[expose] noncomputable def empiricalSupportVNEGrad {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (q : Fin M → ℝ) (i : Fin M) : ℝ :=
  -((Matrix.vecMulVec (φ (x i)) (φ (x i)) *
    (cfc Real.log (weightedKernelCovariance φ x q) + 1)).trace)

/-- Defining formula for `empiricalSupportVNEGrad`. -/
theorem empiricalSupportVNEGrad_def {X : Type*} {d M : ℕ} (φ : X → EuclideanSpace ℝ (Fin d))
    (x : Fin M → X) (q : Fin M → ℝ) (i : Fin M) :
    empiricalSupportVNEGrad φ x q i =
      -((Matrix.vecMulVec (φ (x i)) (φ (x i)) *
        (cfc Real.log (weightedKernelCovariance φ x q) + 1)).trace) := rfl

/-- Quadratic form representation (`eq:app_vne_grad`):
`∂H_{VNE}(q)/∂q_i = -⟨φ(x_i), (log C(q) + I) φ(x_i)⟩`. -/
theorem empiricalSupportVNEGrad_eq_neg_dotProduct_mulVec {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (q : Fin M → ℝ) (i : Fin M) :
    empiricalSupportVNEGrad φ x q i =
      -((φ (x i) : Fin d → ℝ) ⬝ᵥ
        (cfc Real.log (weightedKernelCovariance φ x q) + 1).mulVec (φ (x i))) := by
  rw [empiricalSupportVNEGrad_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring

/-- First-order directional derivative identity (`eq:app_vne_diff`):
`∑_i dq_i (∂H_{VNE}(q)/∂q_i) = -tr((∑_i dq_i φ(x_i)φ(x_i)ᵀ)(log C(q) + I))`. -/
theorem sum_mul_empiricalSupportVNEGrad_eq_neg_trace {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (q dq : Fin M → ℝ) :
    ∑ i, dq i * empiricalSupportVNEGrad φ x q i =
      -((∑ i, dq i • Matrix.vecMulVec (φ (x i)) (φ (x i))) *
        (cfc Real.log (weightedKernelCovariance φ x q) + 1)).trace := by
  rw [Finset.sum_mul, Matrix.trace_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [empiricalSupportVNEGrad_def, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_neg]

private theorem vonNeumannEntropy_sub_le_of_ker_le {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (hle : LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin) :
    X.vonNeumannEntropy - Y.vonNeumannEntropy ≤
      -((X - Y) * (cfc Real.log Y + 1)).trace := by
  have hrel := hX.re_trace_sub_trace_le_relativeEntropy hY
  rw [hX.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub hle] at hrel
  have hreal : RCLike.re (X.trace - Y.trace) ≤
      -X.vonNeumannEntropy - RCLike.re (X * cfc Real.log Y).trace :=
    EReal.coe_le_coe_iff.1 hrel
  have hY_ent := hY.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  simp only [RCLike.re_to_real] at hreal hY_ent
  have hexp : ((X - Y) * (cfc Real.log Y + 1)).trace =
      (X * cfc Real.log Y).trace - (Y * cfc Real.log Y).trace + (X.trace - Y.trace) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_add, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add]
    ring
  linarith

private theorem vonNeumannEntropy_sub_sandwich {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : LinearMap.ker B.mulVecLin = LinearMap.ker A.mulVecLin) :
    |B.vonNeumannEntropy - A.vonNeumannEntropy - (-((B - A) * (cfc Real.log A + 1)).trace)| ≤
      |((B - A) * (cfc Real.log B - cfc Real.log A)).trace| := by
  have hup := vonNeumannEntropy_sub_le_of_ker_le hB hA hker.ge
  have hlow := vonNeumannEntropy_sub_le_of_ker_le hA hB hker.le
  have hrew : ((A - B) * (cfc Real.log B + 1)).trace -
      (-((B - A) * (cfc Real.log A + 1)).trace) =
      -((B - A) * (cfc Real.log B - cfc Real.log A)).trace := by
    have hAB : A - B = -(B - A) := by abel
    have hsub : (cfc Real.log B + 1 : Matrix (Fin d) (Fin d) ℝ) - (cfc Real.log A + 1) =
        cfc Real.log B - cfc Real.log A := by abel
    rw [hAB, Matrix.neg_mul, Matrix.trace_neg, ← hsub, Matrix.mul_sub, Matrix.trace_sub]
    ring
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hle := le_abs_self (((B - A) * (cfc Real.log B - cfc Real.log A)).trace)
    linarith
  · have hge := abs_nonneg (((B - A) * (cfc Real.log B - cfc Real.log A)).trace)
    linarith

private theorem cfc_posSemidef_of_nonneg_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) :
    (cfc f A).PosSemidef := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Matrix (Fin d) (Fin d) ℝ := hA.eigenvectorUnitary
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun i => f (hA.eigenvalues i))
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal fun i => hf (hA.eigenvalues i)
  change (U * D * star U).PosSemidef
  rw [Matrix.star_eq_conjTranspose]
  exact hD.mul_mul_conjTranspose_same U

private theorem inner_toEuclideanLin_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪M.toEuclideanLin u, v⟫ = ⟪u, M.toEuclideanLin v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  have hsymm : ∀ r c : Fin d, M c r = M r c := fun r c => by
    simpa using congrArg (fun X => X r c) hM
  change v.ofLp ⬝ᵥ star (M *ᵥ u.ofLp) = (M *ᵥ v.ofLp) ⬝ᵥ star u.ofLp
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [hsymm r c]
  ring

private theorem ker_toEuclideanLin_eq_of_ker_mulVecLin_eq {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ}
    (hker : LinearMap.ker B.mulVecLin = LinearMap.ker A.mulVecLin) :
    LinearMap.ker B.toEuclideanLin = LinearMap.ker A.toEuclideanLin := by
  ext u
  have hmem : ∀ M : Matrix (Fin d) (Fin d) ℝ,
      u ∈ LinearMap.ker M.toEuclideanLin ↔ u.ofLp ∈ LinearMap.ker M.mulVecLin := fun M => by
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact congrArg WithLp.ofLp h
    · exact (WithLp.equiv 2 (Fin d → ℝ)).injective h
  rw [hmem B, hmem A, hker]

private noncomputable def zeroInd (t : ℝ) : ℝ := if t = 0 then 1 else 0

private theorem cfc_log_add_zeroProj_eq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : LinearMap.ker B.mulVecLin = LinearMap.ker A.mulVecLin) :
    cfc Real.log (B + cfc zeroInd A) = cfc Real.log B := by
  let P0 : Matrix (Fin d) (Fin d) ℝ := cfc zeroInd A
  have hP0 : P0.PosSemidef := cfc_posSemidef_of_nonneg_real hA.1 fun t => by
    dsimp [zeroInd]; split_ifs <;> norm_num
  have hBP0 : (B + P0).IsHermitian := hB.1.add hP0.1
  have hkerE := ker_toEuclideanLin_eq_of_ker_mulVecLin_eq hker
  let b := hA.1.eigenvectorBasis
  have hbA : ∀ i : Fin d, A.toEuclideanLin (b i) = (hA.1.eigenvalues i) • b i := fun i => by
    simp [b]
  have hbP0 : ∀ i : Fin d, P0.toEuclideanLin (b i) = zeroInd (hA.1.eigenvalues i) • b i :=
    fun i => by
      simpa [P0, b] using hA.1.toEuclideanLin_cfc_apply_of_apply_eq_smul zeroInd
        (hA.1.toEuclideanLin_eigenvectorBasis i)
  have hP0_expand : ∀ u : EuclideanSpace ℝ (Fin d),
      P0.toEuclideanLin u = ∑ i : Fin d, ⟪b i, u⟫ • (zeroInd (hA.1.eigenvalues i) • b i) :=
    fun u => by
      conv_lhs => rw [← b.sum_repr' u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smul, hbP0 i]
  have hP0_on_ker : ∀ u ∈ LinearMap.ker A.toEuclideanLin, P0.toEuclideanLin u = u :=
    fun u hu => by
      rw [LinearMap.mem_ker] at hu
      rw [hP0_expand u]
      conv_rhs => rw [← b.sum_repr' u]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : hA.1.eigenvalues i = 0
      · simp [zeroInd, h0]
      · have horth : ⟪b i, u⟫ = 0 := by
          have h1 : hA.1.eigenvalues i * ⟪b i, u⟫ = 0 := by
            calc hA.1.eigenvalues i * ⟪b i, u⟫
                = ⟪(hA.1.eigenvalues i) • b i, u⟫ := (real_inner_smul_left _ _ _).symm
              _ = ⟪A.toEuclideanLin (b i), u⟫ := by rw [hbA i]
              _ = ⟪b i, A.toEuclideanLin u⟫ := inner_toEuclideanLin_symm hA.1 (b i) u
              _ = 0 := by rw [hu, inner_zero_right]
          exact (mul_eq_zero.1 h1).resolve_left h0
        simp [horth]
  have hP0_comp_B : ∀ v : EuclideanSpace ℝ (Fin d), P0.toEuclideanLin (B.toEuclideanLin v) = 0 :=
    fun v => by
      rw [hP0_expand (B.toEuclideanLin v)]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h0 : hA.1.eigenvalues i = 0
      · have hbi_kerA : b i ∈ LinearMap.ker A.toEuclideanLin := by
          rw [LinearMap.mem_ker, hbA i, h0, zero_smul]
        have hbi_kerB : B.toEuclideanLin (b i) = 0 :=
          LinearMap.mem_ker.1 (hkerE ▸ hbi_kerA)
        have horth : ⟪b i, B.toEuclideanLin v⟫ = 0 := by
          rw [← inner_toEuclideanLin_symm hB.1 (b i) v, hbi_kerB, inner_zero_left]
        simp [horth]
      · simp [zeroInd, h0]
  let wb := hB.1.eigenvectorBasis
  have heq_lin : (cfc Real.log (B + P0)).toEuclideanLin = (cfc Real.log B).toEuclideanLin := by
    refine wb.toBasis.ext fun j => ?_
    rw [OrthonormalBasis.coe_toBasis]
    let μ := hB.1.eigenvalues j
    have hBw : B.toEuclideanLin (wb j) = μ • wb j := by
      simp [wb, μ]
    have hlogB : (cfc Real.log B).toEuclideanLin (wb j) = (Real.log μ) • wb j :=
      hB.1.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log (μ := μ) hBw
    by_cases hμ : μ = 0
    · have hBw0 : B.toEuclideanLin (wb j) = 0 := by rw [hBw, hμ, zero_smul]
      have hP0w : P0.toEuclideanLin (wb j) = wb j :=
        hP0_on_ker (wb j) (hkerE ▸ LinearMap.mem_ker.2 hBw0)
      have hBP0w : (B + P0).toEuclideanLin (wb j) = ((1 : ℝ) : ℝ) • wb j := by
        simp [Matrix.toEuclideanLin, hBw0, hP0w]
      have hlogBP0 : (cfc Real.log (B + P0)).toEuclideanLin (wb j) = (Real.log 1) • wb j :=
        hBP0.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log (μ := (1 : ℝ)) hBP0w
      rw [hlogBP0, hlogB, hμ, Real.log_one, Real.log_zero]
    · have hP0w : P0.toEuclideanLin (wb j) = 0 := by
        calc P0.toEuclideanLin (wb j)
            = μ⁻¹ • P0.toEuclideanLin (μ • wb j) := by
                rw [LinearMap.map_smul, inv_smul_smul₀ hμ]
          _ = μ⁻¹ • P0.toEuclideanLin (B.toEuclideanLin (wb j)) := by rw [hBw]
          _ = 0 := by rw [hP0_comp_B, smul_zero]
      have hBP0w : (B + P0).toEuclideanLin (wb j) = μ • wb j := by
        have hadd : (B + P0).toEuclideanLin (wb j) =
            B.toEuclideanLin (wb j) + P0.toEuclideanLin (wb j) := by
          simp [Matrix.toEuclideanLin]
        rw [hadd, hBw, hP0w, add_zero]
      have hlogBP0 : (cfc Real.log (B + P0)).toEuclideanLin (wb j) = (Real.log μ) • wb j :=
        hBP0.toEuclideanLin_cfc_apply_of_apply_eq_smul Real.log (μ := μ) hBP0w
      rw [hlogBP0, hlogB]
  ext r c
  let ec : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single c 1)
  have hrc : (cfc Real.log (B + P0) *ᵥ Pi.single c 1) r =
      (cfc Real.log B *ᵥ Pi.single c 1) r :=
    congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun heq_lin ec)) r
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hrc

private theorem abs_inner_toEuclideanLin_le_norm {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    |⟪u, D.toEuclideanLin u⟫| ≤ (d : ℝ) ^ 2 * ‖D‖ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change |(D *ᵥ u.ofLp) ⬝ᵥ star u.ofLp| ≤ (d : ℝ) ^ 2 * ‖D‖
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
  calc |∑ r : Fin d, ∑ c : Fin d, D r c * u c * u r|
      ≤ ∑ r : Fin d, ∑ c : Fin d, |D r c * u c * u r| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _r : Fin d, ∑ _c : Fin d, (‖D‖ * 1 * 1) := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
        rw [abs_mul, abs_mul]
        have hur : |u r| ≤ 1 := by simpa [hu] using PiLp.norm_apply_le u r
        have huc : |u c| ≤ 1 := by simpa [hu] using PiLp.norm_apply_le u c
        have hdrc : |D r c| ≤ ‖D‖ :=
          Real.norm_eq_abs (D r c) ▸ (norm_le_pi_norm (D r) c).trans (norm_le_pi_norm D r)
        exact mul_le_mul (mul_le_mul hdrc huc (abs_nonneg _) (norm_nonneg _))
          hur (abs_nonneg _) (mul_nonneg (norm_nonneg _) zero_le_one)
    _ = (d : ℝ) ^ 2 * ‖D‖ := by simp [sq]; ring

private theorem abs_trace_mul_le_norm {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) :
    |(X * Y).trace| ≤ (d : ℝ) ^ 2 * ‖X‖ * ‖Y‖ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  calc |∑ r : Fin d, ∑ c : Fin d, X r c * Y c r|
      ≤ ∑ r : Fin d, ∑ c : Fin d, |X r c * Y c r| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _r : Fin d, ∑ _c : Fin d, (‖X‖ * ‖Y‖) := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
        rw [abs_mul]
        have hx : |X r c| ≤ ‖X‖ :=
          Real.norm_eq_abs (X r c) ▸ (norm_le_pi_norm (X r) c).trans (norm_le_pi_norm X r)
        have hy : |Y c r| ≤ ‖Y‖ :=
          Real.norm_eq_abs (Y c r) ▸ (norm_le_pi_norm (Y c) r).trans (norm_le_pi_norm Y c)
        exact mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) ^ 2 * ‖X‖ * ‖Y‖ := by simp [sq]; ring

private theorem hasFDerivAt_vonNeumannEntropy_comp_of_ker_eq {M d : ℕ}
    (L : (Fin M → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (q : Fin M → ℝ) (hAq : (L q).PosSemidef)
    (hloc : ∀ᶠ q' in 𝓝 q, (L q').PosSemidef ∧
      LinearMap.ker (L q').mulVecLin = LinearMap.ker (L q).mulVecLin) :
    HasFDerivAt (fun q' => (L q').vonNeumannEntropy)
      (dotProductCLM (fun i => -((L (Pi.single i 1) * (cfc Real.log (L q) + 1)).trace))) q := by
  let A := L q
  let g : Fin M → ℝ := fun i => -((L (Pi.single i 1) * (cfc Real.log A + 1)).trace)
  have hlin_eq : ∀ h : Fin M → ℝ,
      dotProductCLM g h = -((L h * (cfc Real.log A + 1)).trace) := fun h => by
    have hh : h = ∑ i : Fin M, h i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hh, map_sum]
    simp only [g, dotProductCLM_apply, dotProduct, map_smul, Finset.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, ← Finset.sum_neg_distrib, mul_neg]
  have htendsto_log : Tendsto (fun q' => cfc Real.log (L q')) (𝓝 q) (𝓝 (cfc Real.log A)) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hconst : (fun q' : Fin M → ℝ => cfc Real.log (L q')) = fun _ => cfc Real.log A := by
        ext q' r; exact Fin.elim0 r
      rw [hconst]
      exact tendsto_const_nhds
    · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
      let P0 : Matrix (Fin d) (Fin d) ℝ := cfc zeroInd A
      have hP0 : P0.PosSemidef := cfc_posSemidef_of_nonneg_real hAq.1 fun t => by
        dsimp [zeroInd]; split_ifs <;> norm_num
      let b := hAq.1.eigenvectorBasis
      let lamTilde : Fin d → ℝ := fun i =>
        if hAq.1.eigenvalues i = 0 then 1 else hAq.1.eigenvalues i
      have hlam_pos : ∀ i : Fin d, 0 < lamTilde i := fun i => by
        dsimp [lamTilde]
        split_ifs with h0
        · exact zero_lt_one
        · exact lt_of_le_of_ne (hAq.eigenvalues_nonneg i) (Ne.symm h0)
      let ε : ℝ := (Finset.univ.inf' Finset.univ_nonempty lamTilde) / 2
      have hε_pos : 0 < ε :=
        div_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => hlam_pos i) zero_lt_two
      have h2ε_le : ∀ i : Fin d, 2 * ε ≤ lamTilde i := fun i => by
        have hinf := Finset.inf'_le lamTilde (Finset.mem_univ i)
        dsimp [ε]; linarith
      have hAP0_eig : ∀ i : Fin d, (A + P0).toEuclideanLin (b i) = (lamTilde i) • b i := fun i => by
        have h1 : (A + P0).toEuclideanLin (b i) =
            A.toEuclideanLin (b i) + P0.toEuclideanLin (b i) := by
          simp [Matrix.toEuclideanLin]
        have hbA : A.toEuclideanLin (b i) = (hAq.1.eigenvalues i) • b i := by
          simp [A, b]
        have hbP0 : P0.toEuclideanLin (b i) = zeroInd (hAq.1.eigenvalues i) • b i := by
          simpa [P0, A, b] using hAq.1.toEuclideanLin_cfc_apply_of_apply_eq_smul zeroInd
            (hAq.1.toEuclideanLin_eigenvectorBasis i)
        rw [h1, hbA, hbP0]
        dsimp [lamTilde, zeroInd]
        by_cases h0 : hAq.1.eigenvalues i = 0 <;> simp [h0]
      have hAP0_quad : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          2 * ε ≤ ⟪u, (A + P0).toEuclideanLin u⟫ := fun u hu => by
        have hnorm_sum : ∑ i : Fin d, ⟪b i, u⟫ ^ 2 = 1 := by
          have hrepr := congrArg (fun w => ⟪w, u⟫) (b.sum_repr' u)
          rw [sum_inner, real_inner_self_eq_norm_sq, hu, one_pow] at hrepr
          simpa only [real_inner_smul_left, sq] using hrepr
        have hquad_sum : ⟪u, (A + P0).toEuclideanLin u⟫ =
            ∑ i : Fin d, lamTilde i * ⟪b i, u⟫ ^ 2 := by
          have hexp_u : (A + P0).toEuclideanLin u =
              ∑ i : Fin d, ⟪b i, u⟫ • ((lamTilde i) • b i) := by
            conv_lhs => rw [← b.sum_repr' u]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [LinearMap.map_smul, hAP0_eig i]
          rw [hexp_u, inner_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm u (b i)]
          ring
        rw [hquad_sum]
        calc 2 * ε = 2 * ε * ∑ i : Fin d, ⟪b i, u⟫ ^ 2 := by rw [hnorm_sum, mul_one]
          _ = ∑ i : Fin d, (2 * ε) * ⟪b i, u⟫ ^ 2 := Finset.mul_sum _ _ _
          _ ≤ ∑ i : Fin d, lamTilde i * ⟪b i, u⟫ ^ 2 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h2ε_le i) (sq_nonneg _)
      let fε : ℝ → ℝ := fun t => Real.log (max t ε)
      have hfε_cont : Continuous fε :=
        Continuous.log (continuous_id.max continuous_const) fun t =>
          (lt_of_lt_of_le hε_pos (le_max_right t ε)).ne'
      have hdiff_tend : Tendsto (fun q' => L q' - A) (𝓝 q) (𝓝 0) := by
        simpa [A, sub_self] using (L.continuous.tendsto q).sub (tendsto_const_nhds (x := A))
      have hsmall : ∀ᶠ q' in 𝓝 q, ‖L q' - A‖ < ε / ((d : ℝ) ^ 2 + 1) := by
        have hball := Metric.ball_mem_nhds (0 : Matrix (Fin d) (Fin d) ℝ)
          (div_pos hε_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 2 + 1))
        filter_upwards [hdiff_tend hball] with q' hq'
        simpa [Metric.mem_ball, dist_zero_right] using hq'
      have heq_ev : ∀ᶠ q' in 𝓝 q, cfc Real.log (L q') = cfc fε (L q' + P0) ∧
          (L q' + P0).IsHermitian := by
        filter_upwards [hloc, hsmall] with q' hq'_loc hq'_sm
        have hBP0 : (L q' + P0).IsHermitian := hq'_loc.1.1.add hP0.1
        refine ⟨?_, hBP0⟩
        rw [← cfc_log_add_zeroProj_eq hAq hq'_loc.1 hq'_loc.2, hBP0.cfc_eq, hBP0.cfc_eq,
          Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc]
        congr 2
        ext j
        let vj := hBP0.eigenvectorBasis j
        have hvj_norm : ‖vj‖ = 1 := hBP0.eigenvectorBasis.orthonormal.1 j
        have hvj_eig : ⟪vj, (L q' + P0).toEuclideanLin vj⟫ = hBP0.eigenvalues j := by
          have hvj_app : (L q' + P0).toEuclideanLin vj = (hBP0.eigenvalues j) • vj := by
            simpa [vj] using hBP0.toEuclideanLin_eigenvectorBasis j
          rw [hvj_app, real_inner_smul_right, real_inner_self_eq_norm_sq, hvj_norm, one_pow,
            mul_one]
        have hvj_split : ⟪vj, (L q' + P0).toEuclideanLin vj⟫ =
            ⟪vj, (A + P0).toEuclideanLin vj⟫ + ⟪vj, (L q' - A).toEuclideanLin vj⟫ := by
          have hmat : L q' + P0 = (A + P0) + (L q' - A) := by abel
          have hlin : (L q' + P0).toEuclideanLin vj =
              (A + P0).toEuclideanLin vj + (L q' - A).toEuclideanLin vj := by
            rw [hmat]; simp [Matrix.toEuclideanLin]
          rw [hlin, inner_add_right]
        have hpert : |⟪vj, (L q' - A).toEuclideanLin vj⟫| ≤ ε := by
          have h1 := abs_inner_toEuclideanLin_le_norm (L q' - A) hvj_norm
          have h2 : ‖L q' - A‖ * ((d : ℝ) ^ 2 + 1) < ε :=
            (lt_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2 + 1)).1 hq'_sm
          nlinarith [norm_nonneg (L q' - A)]
        have hge_ε : ε ≤ hBP0.eigenvalues j := by
          have hlow_vj := hAP0_quad vj hvj_norm
          have hpert_low := neg_abs_le ⟪vj, (L q' - A).toEuclideanLin vj⟫
          linarith
        dsimp [fε]
        rw [max_eq_left hge_ε]
      have heq_at_q : cfc Real.log A = cfc fε (A + P0) :=
        (heq_ev.self_of_nhds).1
      have hcont_at : ContinuousWithinAt (cfc fε : Matrix (Fin d) (Fin d) ℝ → _)
          {M | M.IsHermitian} (A + P0) :=
        (TauCeti.continuousOn_matrix_cfc hfε_cont) (A + P0) (hAq.1.add hP0.1)
      have hmap_tend : Tendsto (fun q' => L q' + P0) (𝓝 q)
          (𝓝[{M | M.IsHermitian}] (A + P0)) :=
        tendsto_nhdsWithin_iff.2 ⟨(L.continuous.tendsto q).add (tendsto_const_nhds (x := P0)),
          heq_ev.mono fun _ h => h.2⟩
      have hfε_tend : Tendsto (fun q' => cfc fε (L q' + P0)) (𝓝 q) (𝓝 (cfc fε (A + P0))) :=
        hcont_at.tendsto.comp hmap_tend
      rw [heq_at_q]
      exact hfε_tend.congr' (heq_ev.mono fun _ h => h.1.symm)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hadd_tend : Tendsto (fun h : Fin M → ℝ => q + h) (𝓝 0) (𝓝 q) := by
    have hc : Continuous (fun h : Fin M → ℝ => q + h) := continuous_const.add continuous_id
    simpa [add_zero] using hc.tendsto 0
  have hlog_zero : Tendsto (fun h : Fin M → ℝ => cfc Real.log (L (q + h)) - cfc Real.log A)
      (𝓝 0) (𝓝 0) := by
    simpa [sub_self] using
      (htendsto_log.comp hadd_tend).sub (tendsto_const_nhds (x := cfc Real.log A))
  let Lbound : ℝ := ∑ i : Fin M, ‖L (Pi.single i 1)‖
  have hLbound_nn : 0 ≤ Lbound := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hL_norm_le : ∀ h : Fin M → ℝ, ‖L h‖ ≤ Lbound * ‖h‖ := fun h => by
    have hh : h = ∑ i : Fin M, h i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hh, map_sum]
    calc ‖∑ i : Fin M, L (h i • Pi.single i 1)‖
        ≤ ∑ i : Fin M, ‖L (h i • Pi.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin M, ‖L (Pi.single i 1)‖ * ‖h‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          have hi : |h i| ≤ ‖h‖ := Real.norm_eq_abs (h i) ▸ norm_le_pi_norm h i
          linarith [mul_le_mul_of_nonneg_right hi (norm_nonneg (L (Pi.single i 1)))]
      _ = Lbound * ‖h‖ := (Finset.sum_mul _ _ _).symm
  let Knorm : ℝ := (d : ℝ) ^ 2 * Lbound + 1
  have hKnorm_pos : 0 < Knorm := by dsimp [Knorm]; positivity
  have hsmall_log : ∀ᶠ h in 𝓝 (0 : Fin M → ℝ),
      ‖cfc Real.log (L (q + h)) - cfc Real.log A‖ < c / Knorm := by
    have hball := Metric.ball_mem_nhds (0 : Matrix (Fin d) (Fin d) ℝ) (div_pos hc hKnorm_pos)
    filter_upwards [hlog_zero hball] with h hh
    simpa [Metric.mem_ball, dist_zero_right] using hh
  filter_upwards [hadd_tend hloc, hsmall_log] with h hh_loc hh_log
  rw [Real.norm_eq_abs, hlin_eq h]
  have hLsub : L (q + h) - A = L h := by simp [A, map_add]
  have hsand := vonNeumannEntropy_sub_sandwich hAq hh_loc.1 hh_loc.2
  rw [hLsub] at hsand
  have htr_le := abs_trace_mul_le_norm (L h) (cfc Real.log (L (q + h)) - cfc Real.log A)
  have hLh_le : ‖L h‖ ≤ Lbound * ‖h‖ := hL_norm_le h
  have hlog_le : ‖cfc Real.log (L (q + h)) - cfc Real.log A‖ * Knorm ≤ c :=
    ((lt_div_iff₀ hKnorm_pos).1 hh_log).le
  calc |(L (q + h)).vonNeumannEntropy - A.vonNeumannEntropy -
          (-((L h * (cfc Real.log A + 1)).trace))|
      ≤ |(L h * (cfc Real.log (L (q + h)) - cfc Real.log A)).trace| := hsand
    _ ≤ (d : ℝ) ^ 2 * ‖L h‖ * ‖cfc Real.log (L (q + h)) - cfc Real.log A‖ := htr_le
    _ ≤ (d : ℝ) ^ 2 * (Lbound * ‖h‖) * ‖cfc Real.log (L (q + h)) - cfc Real.log A‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLh_le (sq_nonneg _)) (norm_nonneg _)
    _ ≤ (‖cfc Real.log (L (q + h)) - cfc Real.log A‖ * Knorm) * ‖h‖ := by
        dsimp [Knorm]
        nlinarith [norm_nonneg h, norm_nonneg (cfc Real.log (L (q + h)) - cfc Real.log A)]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlog_le (norm_nonneg h)

private theorem ker_weightedKernelCovariance_eq_of_pos {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) {q q' : Fin M → ℝ}
    (hq : ∀ i, 0 < q i) (hq' : ∀ i, 0 < q' i) :
    LinearMap.ker (weightedKernelCovariance φ x q').mulVecLin =
      LinearMap.ker (weightedKernelCovariance φ x q).mulVecLin := by
  have hchar : ∀ {w : Fin M → ℝ}, (∀ i, 0 < w i) → ∀ v : Fin d → ℝ,
      v ∈ LinearMap.ker (weightedKernelCovariance φ x w).mulVecLin ↔
        ∀ i : Fin M, ((φ (x i) : Fin d → ℝ) ⬝ᵥ v) = 0 := by
    intro w hw v
    rw [LinearMap.mem_ker]
    refine ⟨fun hv i => ?_, fun hall => ?_⟩
    · have hquad0 : v ⬝ᵥ (weightedKernelCovariance φ x w).mulVec v = 0 := by
        change v ⬝ᵥ (weightedKernelCovariance φ x w).mulVecLin v = 0
        rw [hv, dotProduct_zero]
      have hquad_sum : v ⬝ᵥ (weightedKernelCovariance φ x w).mulVec v =
          ∑ j : Fin M, w j * ((φ (x j) : Fin d → ℝ) ⬝ᵥ v) ^ 2 := by
        have hrow : ∀ r : Fin d,
            v r * (weightedKernelCovariance φ x w).mulVec v r =
              ∑ j : Fin M, w j * (v r * φ (x j) r * ((φ (x j) : Fin d → ℝ) ⬝ᵥ v)) := fun r => by
          simp only [Matrix.mulVec, dotProduct, weightedKernelCovariance_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
        simp only [dotProduct, hrow]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [sq, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
      rw [hquad_sum] at hquad0
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hw j).le (sq_nonneg _)).1 hquad0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.1 ((mul_eq_zero.1 hterm0).resolve_left (hw i).ne')
    · ext r
      have hr : (weightedKernelCovariance φ x w).mulVec v r =
          ∑ i : Fin M, w i * φ (x i) r * ((φ (x i) : Fin d → ℝ) ⬝ᵥ v) := by
        simp only [Matrix.mulVec, dotProduct, weightedKernelCovariance_apply, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
      change (weightedKernelCovariance φ x w).mulVec v r = 0
      rw [hr]
      exact Finset.sum_eq_zero fun i _ => by rw [hall i, mul_zero]
  ext v
  rw [hchar hq' v, hchar hq v]

/-- **Fréchet derivative of empirical-support VNE on the positive orthant (`eq:app_vne_diff`,
`eq:app_vne_grad`)**: for any `q : Fin M → ℝ` with strictly positive weights `∀ i, 0 < q i`
(even when `C(q)` has nontrivial kernel, e.g. `d > M`), `empiricalSupportVNE φ x` is Fréchet
differentiable at `q` with gradient `empiricalSupportVNEGrad φ x q`. -/
theorem hasFDerivAt_empiricalSupportVNE_of_pos {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) {q : Fin M → ℝ}
    (hq : ∀ i, 0 < q i) :
    HasFDerivAt (empiricalSupportVNE φ x)
      (dotProductCLM (empiricalSupportVNEGrad φ x q)) q := by
  let L : (Fin M → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (weightedKernelCovarianceLinearMap φ x).toContinuousLinearMap
  have hopen : IsOpen {q' : Fin M → ℝ | ∀ i : Fin M, 0 < q' i} := by
    have heq : {q' : Fin M → ℝ | ∀ i : Fin M, 0 < q' i} =
        ⋂ i : Fin M, (fun q' : Fin M → ℝ => q' i) ⁻¹' Set.Ioi (0 : ℝ) := by
      ext q'; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  have hloc : ∀ᶠ q' in 𝓝 q, (L q').PosSemidef ∧
      LinearMap.ker (L q').mulVecLin = LinearMap.ker (L q).mulVecLin := by
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    exact ⟨weightedKernelCovariance_posSemidef φ x fun i => (hq' i).le,
      ker_weightedKernelCovariance_eq_of_pos φ x hq hq'⟩
  have hfderiv := hasFDerivAt_vonNeumannEntropy_comp_of_ker_eq L q
    (weightedKernelCovariance_posSemidef φ x fun i => (hq i).le) hloc
  have hgrad_eq : (fun i : Fin M => -((L (Pi.single i 1) * (cfc Real.log (L q) + 1)).trace)) =
      empiricalSupportVNEGrad φ x q := by
    ext i
    have hLi : L (Pi.single i 1) = Matrix.vecMulVec (φ (x i)) (φ (x i)) := by
      change weightedKernelCovariance φ x (Pi.single i 1) = _
      rw [weightedKernelCovariance_def, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hLi]
    rfl
  rw [hgrad_eq] at hfderiv
  exact hfderiv

/-- **Fréchet derivative of empirical-support VNE at positive-definite covariance
(`eq:app_vne_diff`, `eq:app_vne_grad`)**: whenever `(weightedKernelCovariance φ x q).PosDef` holds,
`empiricalSupportVNE φ x` is Fréchet differentiable at `q` with gradient
`empiricalSupportVNEGrad φ x q`. -/
theorem hasFDerivAt_empiricalSupportVNE_of_posDef {X : Type*} {d M : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) {q : Fin M → ℝ}
    (hpd : (weightedKernelCovariance φ x q).PosDef) :
    HasFDerivAt (empiricalSupportVNE φ x)
      (dotProductCLM (empiricalSupportVNEGrad φ x q)) q := by
  let L : (Fin M → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (weightedKernelCovarianceLinearMap φ x).toContinuousLinearMap
  have hHerm : ∀ w : Fin M → ℝ, (L w).IsHermitian := fun w => by
    ext r c
    change weightedKernelCovariance φ x w c r = weightedKernelCovariance φ x w r c
    simp [mul_comm]
  have hker_of_posDef : ∀ {B : Matrix (Fin d) (Fin d) ℝ}, B.PosDef →
      LinearMap.ker B.mulVecLin = ⊥ := by
    intro B hB
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv_ne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hB).2 hv_ne
    rw [LinearMap.mem_ker] at hv
    change 0 < star v ⬝ᵥ B.mulVecLin v at hpos
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hloc : ∀ᶠ q' in 𝓝 q, (L q').PosSemidef ∧
      LinearMap.ker (L q').mulVecLin = LinearMap.ker (L q).mulVecLin := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · refine Filter.Eventually.of_forall fun q' => ?_
      have h0 : L q' = L q := by ext r; exact Fin.elim0 r
      rw [h0]
      exact ⟨hpd.posSemidef, rfl⟩
    · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
      let b := hpd.1.eigenvectorBasis
      let ε : ℝ := (Finset.univ.inf' Finset.univ_nonempty hpd.1.eigenvalues) / 2
      have hε_pos : 0 < ε :=
        div_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ => hpd.eigenvalues_pos i)
          zero_lt_two
      have h2ε_le : ∀ i : Fin d, 2 * ε ≤ hpd.1.eigenvalues i := fun i => by
        have hinf := Finset.inf'_le hpd.1.eigenvalues (Finset.mem_univ i)
        dsimp [ε]; linarith
      have hAq_quad : ∀ u : EuclideanSpace ℝ (Fin d),
          2 * ε * ‖u‖ ^ 2 ≤ ⟪u, (L q).toEuclideanLin u⟫ := fun u => by
        have hnorm_sum : ‖u‖ ^ 2 = ∑ i : Fin d, ⟪b i, u⟫ ^ 2 := by
          have hrepr := congrArg (fun w => ⟪w, u⟫) (b.sum_repr' u)
          rw [sum_inner, real_inner_self_eq_norm_sq] at hrepr
          simpa only [real_inner_smul_left, sq] using hrepr.symm
        have hexp_u : (L q).toEuclideanLin u =
            ∑ i : Fin d, ⟪b i, u⟫ • ((hpd.1.eigenvalues i) • b i) := by
          conv_lhs => rw [← b.sum_repr' u]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [LinearMap.map_smul]
          have hb_eig : (L q).toEuclideanLin (b i) = (hpd.1.eigenvalues i) • b i :=
            hpd.1.toEuclideanLin_eigenvectorBasis i
          rw [hb_eig]
        rw [hnorm_sum, Finset.mul_sum, hexp_u, inner_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (b i) u]
        calc 2 * ε * ⟪b i, u⟫ ^ 2
            ≤ hpd.1.eigenvalues i * ⟪b i, u⟫ ^ 2 :=
              mul_le_mul_of_nonneg_right (h2ε_le i) (sq_nonneg _)
          _ = ⟪b i, u⟫ * (hpd.1.eigenvalues i * ⟪b i, u⟫) := by ring
      have hdiff_tend : Tendsto (fun q' => L q' - L q) (𝓝 q) (𝓝 0) := by
        simpa [sub_self] using (L.continuous.tendsto q).sub (tendsto_const_nhds (x := L q))
      have hball := Metric.ball_mem_nhds (0 : Matrix (Fin d) (Fin d) ℝ)
        (div_pos hε_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 2 + 1))
      filter_upwards [hdiff_tend hball] with q' hq'
      have hq'_sm : ‖L q' - L q‖ < ε / ((d : ℝ) ^ 2 + 1) := by
        simpa [Metric.mem_ball, dist_zero_right] using hq'
      have hq'_pd : (L q').PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨hHerm q', fun v hv => ?_⟩
        let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
        have hu_ne : u ≠ 0 := fun h0 => hv (congrArg WithLp.ofLp h0)
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
        let u1 : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
        have hu1_norm : ‖u1‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
        have hpert1 : |⟪u1, (L q' - L q).toEuclideanLin u1⟫| ≤ ε := by
          have h1 := abs_inner_toEuclideanLin_le_norm (L q' - L q) hu1_norm
          have h2 : ‖L q' - L q‖ * ((d : ℝ) ^ 2 + 1) < ε :=
            (lt_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2 + 1)).1 hq'_sm
          nlinarith [norm_nonneg (L q' - L q)]
        have hpert_u : |⟪u, (L q' - L q).toEuclideanLin u⟫| ≤ ε * ‖u‖ ^ 2 := by
          have hu_eq : u = ‖u‖ • u1 := by
            dsimp [u1]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
          conv_lhs => rw [hu_eq]
          rw [LinearMap.map_smul, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
            abs_of_pos hu_pos]
          nlinarith [hpert1]
        have hsplit : ⟪u, (L q').toEuclideanLin u⟫ =
            ⟪u, (L q).toEuclideanLin u⟫ + ⟪u, (L q' - L q).toEuclideanLin u⟫ := by
          have hmat : L q' = L q + (L q' - L q) := by abel
          have hlin : (L q').toEuclideanLin u =
              (L q).toEuclideanLin u + (L q' - L q).toEuclideanLin u := by
            rw [hmat]; simp [Matrix.toEuclideanLin]
          rw [hlin, inner_add_right]
        have hdot_eq : star v ⬝ᵥ (L q').mulVec v = ⟪u, (L q').toEuclideanLin u⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          change star v ⬝ᵥ (L q').mulVec v = ((L q').mulVec v) ⬝ᵥ star v
          exact dotProduct_comm _ _
        rw [hdot_eq, hsplit]
        have hlow := hAq_quad u
        have hpert_low := neg_abs_le ⟪u, (L q' - L q).toEuclideanLin u⟫
        have hεu_pos : 0 < ε * ‖u‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos hu_pos)
        linarith
      exact ⟨hq'_pd.posSemidef, (hker_of_posDef hq'_pd).trans (hker_of_posDef hpd).symm⟩
  have hfderiv := hasFDerivAt_vonNeumannEntropy_comp_of_ker_eq L q hpd.posSemidef hloc
  have hgrad_eq : (fun i : Fin M => -((L (Pi.single i 1) * (cfc Real.log (L q) + 1)).trace)) =
      empiricalSupportVNEGrad φ x q := by
    ext i
    have hLi : L (Pi.single i 1) = Matrix.vecMulVec (φ (x i)) (φ (x i)) := by
      change weightedKernelCovariance φ x (Pi.single i 1) = _
      rw [weightedKernelCovariance_def, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hLi]
    rfl
  rw [hgrad_eq] at hfderiv
  exact hfderiv

/-! ### Empirical-Support VNE Projection and Algorithm 1 -/

/-- Lagrangian `ℱ(q, λ) = (q - q_0)ᵀ K (q - q_0) + λ (ρ - H_{VNE}(q))` (`eq:app_vne_proj`). -/
@[expose] noncomputable def vneProjLagrangian {X : Type*} {d M : ℕ}
    (K : Matrix (Fin M) (Fin M) ℝ) (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X)
    (ρ lam : ℝ) (q : Fin M → ℝ) : ℝ :=
  empiricalSupportKDSq K q (uniformWeights M) + lam * (ρ - empiricalSupportVNE φ x q)

/-- Defining formula for `vneProjLagrangian`. -/
theorem vneProjLagrangian_def {X : Type*} {d M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (ρ lam : ℝ) (q : Fin M → ℝ) :
    vneProjLagrangian K φ x ρ lam q =
      empiricalSupportKDSq K q (uniformWeights M) + lam * (ρ - empiricalSupportVNE φ x q) := rfl

/-- Primal gradient `∇_q ℱ(q, λ) = 2 K (q - q_0) - λ ∇_q H_{VNE}(q)`. -/
@[expose] noncomputable def vneProjLagrangianGrad {X : Type*} {d M : ℕ}
    (K : Matrix (Fin M) (Fin M) ℝ) (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X)
    (lam : ℝ) (q : Fin M → ℝ) (i : Fin M) : ℝ :=
  2 * (K.mulVec (q - uniformWeights M) i) - lam * empiricalSupportVNEGrad φ x q i

/-- Defining formula for `vneProjLagrangianGrad`. -/
theorem vneProjLagrangianGrad_def {X : Type*} {d M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (lam : ℝ) (q : Fin M → ℝ) :
    vneProjLagrangianGrad K φ x lam q =
      fun i => 2 * (K.mulVec (q - uniformWeights M) i) -
        lam * empiricalSupportVNEGrad φ x q i := rfl

/-- Coordinate formula for `vneProjLagrangianGrad`. -/
@[simp] theorem vneProjLagrangianGrad_apply {X : Type*} {d M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (lam : ℝ) (q : Fin M → ℝ) (i : Fin M) :
    vneProjLagrangianGrad K φ x lam q i =
      2 * (K.mulVec (q - uniformWeights M) i) - lam * empiricalSupportVNEGrad φ x q i := rfl

/-- Fréchet derivative of the empirical-support VNE Lagrangian `vneProjLagrangian` on the positive
orthant `∀ i, 0 < q i` (`Y_appendix.tex` line 106). -/
theorem hasFDerivAt_vneProjLagrangian_of_pos {X : Type*} {d M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.IsHermitian)
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (ρ lam : ℝ) {q : Fin M → ℝ}
    (hq : ∀ i, 0 < q i) :
    HasFDerivAt (vneProjLagrangian K φ x ρ lam)
      (dotProductCLM (vneProjLagrangianGrad K φ x lam q)) q := by
  have h1 := hasFDerivAt_empiricalSupportKDSq hK (uniformWeights M) q
  have h2 := ((hasFDerivAt_const ρ q).sub (hasFDerivAt_empiricalSupportVNE_of_pos φ x hq)).const_mul
    lam
  refine (h1.add h2).congr_fderiv ?_
  ext dq
  simp only [add_apply, smul_apply, neg_apply, zero_sub, dotProductCLM_apply, dotProduct,
    Pi.smul_apply, vneProjLagrangianGrad_apply, smul_eq_mul, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Fréchet derivative of `vneProjLagrangian` whenever `(weightedKernelCovariance φ x q).PosDef`
holds (`Y_appendix.tex` line 106). -/
theorem hasFDerivAt_vneProjLagrangian_of_posDef {X : Type*} {d M : ℕ}
    {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.IsHermitian)
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (ρ lam : ℝ) {q : Fin M → ℝ}
    (hpd : (weightedKernelCovariance φ x q).PosDef) :
    HasFDerivAt (vneProjLagrangian K φ x ρ lam)
      (dotProductCLM (vneProjLagrangianGrad K φ x lam q)) q := by
  have h1 := hasFDerivAt_empiricalSupportKDSq hK (uniformWeights M) q
  have h2 := ((hasFDerivAt_const ρ q).sub
    (hasFDerivAt_empiricalSupportVNE_of_posDef φ x hpd)).const_mul lam
  refine (h1.add h2).congr_fderiv ?_
  ext dq
  simp only [add_apply, smul_apply, neg_apply, zero_sub, dotProductCLM_apply, dotProduct,
    Pi.smul_apply, vneProjLagrangianGrad_apply, smul_eq_mul, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Exponentiated-gradient (KL mirror descent) update on the probability simplex:
`q'_{i} = (q_i exp(-η g_i)) / ∑_j q_j exp(-η g_j)`. -/
@[expose] noncomputable def expGradStep {M : ℕ} (eta : ℝ) (q g : Fin M → ℝ) : Fin M → ℝ :=
  fun i => (q i * Real.exp (-eta * g i)) / ∑ j : Fin M, q j * Real.exp (-eta * g j)

/-- Defining formula for `expGradStep`. -/
theorem expGradStep_def {M : ℕ} (eta : ℝ) (q g : Fin M → ℝ) :
    expGradStep eta q g =
      fun i => (q i * Real.exp (-eta * g i)) / ∑ j : Fin M, q j * Real.exp (-eta * g j) := rfl

/-- Coordinate formula for `expGradStep`. -/
@[simp] theorem expGradStep_apply {M : ℕ} (eta : ℝ) (q g : Fin M → ℝ) (i : Fin M) :
    expGradStep eta q g i =
      (q i * Real.exp (-eta * g i)) / ∑ j : Fin M, q j * Real.exp (-eta * g j) := rfl

/-- One primal–dual iteration of Algorithm 1 (`alg:app_vne_proj`):
updates `q_{t+1}` via exponentiated gradient on `∇_q ℱ(q_t, λ_t)` and
`λ_{t+1} = max(0, λ_t + γ (ρ - H_{VNE}(q_{t+1})))`. -/
@[expose] noncomputable def vneProjStep {X : Type*} {d M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (ρ eta gamma : ℝ)
    (state : (Fin M → ℝ) × ℝ) : (Fin M → ℝ) × ℝ :=
  let g := vneProjLagrangianGrad K φ x state.2 state.1
  let q' := expGradStep eta state.1 g
  let lam' := max 0 (state.2 + gamma * (ρ - empiricalSupportVNE φ x q'))
  (q', lam')

/-- Defining formula for `vneProjStep`. -/
theorem vneProjStep_def {X : Type*} {d M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (ρ eta gamma : ℝ)
    (state : (Fin M → ℝ) × ℝ) :
    vneProjStep K φ x ρ eta gamma state =
      let g := vneProjLagrangianGrad K φ x state.2 state.1
      let q' := expGradStep eta state.1 g
      let lam' := max 0 (state.2 + gamma * (ρ - empiricalSupportVNE φ x q'))
      (q', lam') := rfl

/-- Exponentiated-gradient updates preserve membership in `probSimplex M`. -/
theorem expGradStep_mem_probSimplex {M : ℕ} (eta : ℝ) {q : Fin M → ℝ} (hq : q ∈ probSimplex M)
    (g : Fin M → ℝ) : expGradStep eta q g ∈ probSimplex M := by
  have hterm_nonneg : ∀ i : Fin M, 0 ≤ q i * Real.exp (-eta * g i) := fun i =>
    mul_nonneg (hq.1 i) (Real.exp_nonneg _)
  have hex_pos : ∃ j₀ : Fin M, 0 < q j₀ := by
    by_contra! hle
    have hsum_le : ∑ j : Fin M, q j ≤ 0 := Finset.sum_nonpos fun j _ => hle j
    linarith [hq.2]
  rcases hex_pos with ⟨j₀, hj₀⟩
  have hZ_pos : 0 < ∑ j : Fin M, q j * Real.exp (-eta * g j) :=
    lt_of_lt_of_le (mul_pos hj₀ (Real.exp_pos _))
      (Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ j₀))
  refine ⟨fun i => div_nonneg (hterm_nonneg i) hZ_pos.le, ?_⟩
  simp only [expGradStep_apply, ← Finset.sum_div]
  exact div_self hZ_pos.ne'

/-- Every iteration of Algorithm 1 preserves `(q_t ∈ probSimplex M ∧ 0 ≤ λ_t)`. -/
theorem vneProjStep_invariant {X : Type*} {d M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (φ : X → EuclideanSpace ℝ (Fin d)) (x : Fin M → X) (ρ eta gamma : ℝ)
    {state : (Fin M → ℝ) × ℝ} (hstate : state.1 ∈ probSimplex M ∧ 0 ≤ state.2) :
    (vneProjStep K φ x ρ eta gamma state).1 ∈ probSimplex M ∧
      0 ≤ (vneProjStep K φ x ρ eta gamma state).2 :=
  ⟨expGradStep_mem_probSimplex eta hstate.1 _, le_max_left 0 _⟩

/-! ### Order-2 (RKE) Empirical-Support Projection and Algorithm 2 -/

/-- The entrywise Hadamard square `K̃ = K ⊙ K` (`K̃_{ij} = K_{ij}^2`). -/
@[expose] def hadamardSq {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  K ⊙ K

/-- Defining formula for `hadamardSq`. -/
theorem hadamardSq_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) : hadamardSq K = K ⊙ K := rfl

/-- Entrywise formula for `hadamardSq`. -/
@[simp] theorem hadamardSq_apply {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (i j : Fin M) :
    hadamardSq K i j = K i j ^ 2 := by
  simp [hadamardSq_def, Matrix.hadamard_apply, sq]

/-- Empirical-support inverse-RKE `Inverse-RKE(Q_q) = qᵀ (K ⊙ K) q` (`eq:app_irke_q`). -/
@[expose] def empiricalSupportInverseRKE {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (q : Fin M → ℝ) : ℝ :=
  q ⬝ᵥ (hadamardSq K).mulVec q

/-- Defining formula for `empiricalSupportInverseRKE`. -/
theorem empiricalSupportInverseRKE_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (q : Fin M → ℝ) :
    empiricalSupportInverseRKE K q = q ⬝ᵥ (hadamardSq K).mulVec q := rfl

/-- Double-sum expansion `Inverse-RKE(Q_q) = ∑_{i,j} q_i q_j K_{ij}^2`. -/
theorem empiricalSupportInverseRKE_eq_sum_sq {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ)
    (q : Fin M → ℝ) :
    empiricalSupportInverseRKE K q = ∑ i, ∑ j, q i * q j * K i j ^ 2 := by
  simp only [empiricalSupportInverseRKE_def, dotProduct, Matrix.mulVec, hadamardSq_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Schur product theorem: if `K` is PSD, then `K ⊙ K` is PSD. -/
theorem hadamardSq_posSemidef {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosSemidef) :
    (hadamardSq K).PosSemidef := hK.hadamard hK

/-- For PSD `K`, `q ↦ empiricalSupportInverseRKE K q` is convex on `Set.univ`. -/
theorem convexOn_empiricalSupportInverseRKE {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : K.PosSemidef) : ConvexOn ℝ Set.univ (empiricalSupportInverseRKE K) := by
  have heq : empiricalSupportInverseRKE K = fun q => empiricalSupportKDSq (hadamardSq K) q 0 := by
    ext q
    simp [empiricalSupportInverseRKE_eq_sum_sq, empiricalSupportKDSq_def]
  rw [heq]
  exact convexOn_empiricalSupportKDSq (hadamardSq_posSemidef hK) 0

/-- Penalized order-2 projection objective `(q - q_0)ᵀ K (q - q_0) + λ qᵀ (K ⊙ K) q`
(`eq:app_rke_pen`). -/
@[expose] noncomputable def rkePenalizedObj {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (lam : ℝ)
    (q : Fin M → ℝ) : ℝ :=
  empiricalSupportKDSq K q (uniformWeights M) + lam * empiricalSupportInverseRKE K q

/-- Defining formula for `rkePenalizedObj`. -/
theorem rkePenalizedObj_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (lam : ℝ) (q : Fin M → ℝ) :
    rkePenalizedObj K lam q =
      empiricalSupportKDSq K q (uniformWeights M) + lam * empiricalSupportInverseRKE K q := rfl

/-- For PSD `K` and `0 ≤ λ`, `rkePenalizedObj K lam` is convex on `Set.univ`. -/
theorem convexOn_rkePenalizedObj {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 ≤ lam) : ConvexOn ℝ Set.univ (rkePenalizedObj K lam) :=
  (convexOn_empiricalSupportKDSq hK (uniformWeights M)).add
    ((convexOn_empiricalSupportInverseRKE hK).smul hlam)

/-- Gradient `∇_q ((q - q_0)ᵀ K (q - q_0) + λ qᵀ K̃ q) = 2 K (q - q_0) + 2 λ K̃ q`. -/
@[expose] noncomputable def rkePenalizedGrad {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (lam : ℝ)
    (q : Fin M → ℝ) : Fin M → ℝ :=
  (2 : ℝ) • K.mulVec (q - uniformWeights M) + (2 * lam) • (hadamardSq K).mulVec q

/-- Defining formula for `rkePenalizedGrad`. -/
theorem rkePenalizedGrad_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (lam : ℝ) (q : Fin M → ℝ) :
    rkePenalizedGrad K lam q =
      (2 : ℝ) • K.mulVec (q - uniformWeights M) + (2 * lam) • (hadamardSq K).mulVec q := rfl

/-- Coordinate formula for `rkePenalizedGrad`. -/
@[simp] theorem rkePenalizedGrad_apply {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (lam : ℝ)
    (q : Fin M → ℝ) (i : Fin M) :
    rkePenalizedGrad K lam q i =
      2 * K.mulVec (q - uniformWeights M) i + 2 * lam * (hadamardSq K).mulVec q i := rfl

/-- Fréchet derivative of `empiricalSupportInverseRKE K` (`q ↦ qᵀ (K ⊙ K) q`) for any real
symmetric (`IsHermitian`) matrix `K`. -/
theorem hasFDerivAt_empiricalSupportInverseRKE {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : K.IsHermitian) (q : Fin M → ℝ) :
    HasFDerivAt (empiricalSupportInverseRKE K)
      (dotProductCLM ((2 : ℝ) • (hadamardSq K).mulVec q)) q := by
  have hK2 : (hadamardSq K).IsHermitian := by
    ext i j
    have hij : K j i = K i j := by simpa using congrArg (fun A => A i j) hK
    simp [Matrix.conjTranspose_apply, hij]
  have heq : empiricalSupportInverseRKE K = fun q' => empiricalSupportKDSq (hadamardSq K) q' 0 := by
    ext q'
    simp [empiricalSupportInverseRKE_eq_sum_sq, empiricalSupportKDSq_def]
  rw [heq]
  simpa [sub_zero] using hasFDerivAt_empiricalSupportKDSq hK2 0 q

/-- **Fréchet derivative of the penalized order-2 RKE projection objective (`eq:app_rke_pen`,
`Y_appendix.tex` lines 150–154)**: for any real symmetric (`IsHermitian`) matrix `K`,
`rkePenalizedObj K lam` is Fréchet differentiable at every `q : Fin M → ℝ` with gradient
`rkePenalizedGrad K lam q = 2 K (q - q₀) + 2 λ (K ⊙ K) q`. -/
theorem hasFDerivAt_rkePenalizedObj {M : ℕ} {K : Matrix (Fin M) (Fin M) ℝ}
    (hK : K.IsHermitian) (lam : ℝ) (q : Fin M → ℝ) :
    HasFDerivAt (rkePenalizedObj K lam)
      (dotProductCLM (rkePenalizedGrad K lam q)) q := by
  have h1 := hasFDerivAt_empiricalSupportKDSq hK (uniformWeights M) q
  have h2 := (hasFDerivAt_empiricalSupportInverseRKE hK q).const_mul lam
  refine (h1.add h2).congr_fderiv ?_
  ext dq
  simp only [add_apply, smul_apply, dotProductCLM_apply,
    dotProduct, Pi.smul_apply, rkePenalizedGrad_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- One exponentiated-gradient step of Algorithm 2 (`alg:app_rke_proj`). -/
@[expose] noncomputable def rkeProjStep {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (lam eta : ℝ)
    (q : Fin M → ℝ) : Fin M → ℝ :=
  expGradStep eta q (rkePenalizedGrad K lam q)

/-- Defining formula for `rkeProjStep`. -/
theorem rkeProjStep_def {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (lam eta : ℝ) (q : Fin M → ℝ) :
    rkeProjStep K lam eta q = expGradStep eta q (rkePenalizedGrad K lam q) := rfl

/-- Every step of Algorithm 2 preserves membership in `probSimplex M`. -/
theorem rkeProjStep_mem_probSimplex {M : ℕ} (K : Matrix (Fin M) (Fin M) ℝ) (lam eta : ℝ)
    {q : Fin M → ℝ} (hq : q ∈ probSimplex M) :
    rkeProjStep K lam eta q ∈ probSimplex M :=
  expGradStep_mem_probSimplex eta hq _

/-! ### Sampling-Time Inverse-RKE Guidance -/

/-- Memory-bank inverse-RKE guidance objective
`𝒥_{Inverse-RKE}(z; ℳ) = m⁻¹ ∑_{i=1}^m k(z, z^{(i)})^2` (`eq:irke_latent_final`). -/
@[expose] noncomputable def guidanceInverseRKEObjective {Z : Type*} (k : Z → Z → ℝ) {m : ℕ}
    (mem : Fin m → Z) (z : Z) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, k z (mem i) ^ 2

/-- Defining formula for `guidanceInverseRKEObjective`. -/
theorem guidanceInverseRKEObjective_def {Z : Type*} (k : Z → Z → ℝ) {m : ℕ} (mem : Fin m → Z)
    (z : Z) :
    guidanceInverseRKEObjective k mem z = (m : ℝ)⁻¹ * ∑ i : Fin m, k z (mem i) ^ 2 := rfl

/-- The guidance objective `guidanceInverseRKEObjective k mem z` is always nonnegative. -/
theorem guidanceInverseRKEObjective_nonneg {Z : Type*} (k : Z → Z → ℝ) {m : ℕ}
    (mem : Fin m → Z) (z : Z) : 0 ≤ guidanceInverseRKEObjective k mem z :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- For a normalized PSD kernel, `guidanceInverseRKEObjective k mem z ≤ 1`. -/
theorem guidanceInverseRKEObjective_le_one {Z : Type*} {k : Z → Z → ℝ}
    (hk : IsNormalizedPDKernel k) {m : ℕ} (mem : Fin m → Z) (z : Z) :
    guidanceInverseRKEObjective k mem z ≤ 1 := by
  rw [guidanceInverseRKEObjective_def]
  have hsum : ∑ i : Fin m, k z (mem i) ^ 2 ≤ (m : ℝ) := by
    calc ∑ i : Fin m, k z (mem i) ^ 2 ≤ ∑ _i : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => sq_kernel_le_one hk z (mem i)
      _ = (m : ℝ) := by simp
  calc (m : ℝ)⁻¹ * ∑ i : Fin m, k z (mem i) ^ 2 ≤ (m : ℝ)⁻¹ * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg m))
    _ ≤ 1 := inv_mul_le_one

/-- Guided reverse-step update `z_{t-1} = z̃_{t-1} - η_t ∇_z 𝒥`
(`eq:diffusion_irke_guidance_final`). -/
@[expose] def guidanceUpdate {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (eta : ℝ)
    (zProposal gradJ : Z) : Z :=
  zProposal - eta • gradJ

/-- Defining formula for `guidanceUpdate`. -/
theorem guidanceUpdate_def {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (eta : ℝ)
    (zProposal gradJ : Z) : guidanceUpdate eta zProposal gradJ = zProposal - eta • gradJ := rfl

/-- At zero step size `η = 0`, `guidanceUpdate` leaves the proposal unchanged. -/
@[simp] theorem guidanceUpdate_zero_step {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (zProposal gradJ : Z) : guidanceUpdate (0 : ℝ) zProposal gradJ = zProposal := by
  simp [guidanceUpdate_def]

/-! ### Non-Vacuity Witnesses -/

/-- Orthonormal basis feature map on `Bool` realizing `boolDeltaKernel`. -/
@[expose] noncomputable def boolBasisFeature (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i => if b = decide (i = 1) then 1 else 0

private theorem hasFeatureMap_boolBasisFeature :
    HasFeatureMap boolDeltaKernel boolBasisFeature := by
  intro a b
  rw [boolDeltaKernel_apply, EuclideanSpace.inner_eq_star_dotProduct]
  cases a <;> cases b <;>
    simp [boolBasisFeature, dotProduct, Fin.sum_univ_two, mul_comm]

/-- On `boolTwoSample` under `uniformWeights 2`, `empiricalSupportVNE` equals `Real.log 2`. -/
theorem empiricalSupportVNE_boolTwoSample_uniform :
    empiricalSupportVNE boolBasisFeature boolTwoSample (uniformWeights 2) = Real.log 2 := by
  rw [empiricalSupportVNE_def, weightedKernelCovariance_uniform,
    ← sampleLogVendi_eq_empiricalKernelCovariance hasFeatureMap_boolBasisFeature boolTwoSample,
    sampleLogVendi_boolTwoSample]

/-- On `boolTwoSample` under `uniformWeights 2`, `empiricalSupportInverseRKE` equals `1 / 2`. -/
theorem empiricalSupportInverseRKE_boolTwoSample_uniform :
    empiricalSupportInverseRKE (sampleGramMatrix boolDeltaKernel boolTwoSample)
      (uniformWeights 2) = (2 : ℝ)⁻¹ := by
  rw [empiricalSupportInverseRKE_eq_sum_sq]
  simp only [Fin.sum_univ_two, uniformWeights_apply, sampleGramMatrix_apply,
    boolTwoSample_apply, boolDeltaKernel_apply]
  norm_num

end

end Papers.arxiv_2602_14682
