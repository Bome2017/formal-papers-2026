module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Papers.arxiv_2601_00151.Defs

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Statistics.TimeSeries.MixingCovariance
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.Probability.Martingale.MaximalInequality.L2

/-!
# Matrix Norms, Shift-Stationarity, and Scalar Poisson Infrastructure

Formalizes Euclidean/Frobenius matrix norm equivalence, coercivity lower bounds, Remark 2
shift-stationarity invariance of Gordin $L^2$ norms, stochastic-approximation recursion
adaptedness/measurability, and scalar Poisson potential series from Section 2.1 of
`arXiv:2601.00151v1` under standard Lean axioms.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 2.1
  (Remark 2) and Appendices A–B.

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Matrix Norm Inequalities and Coercivity Lower Bound -/

section MatrixNormAndCoercivity

/-- Spectral norm is bounded above by Frobenius norm on $d \times d$ real matrices. -/
theorem spectralNorm_le_frobeniusNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm A ≤ frobeniusNorm A := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun v ↦ ?_
  have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF_sq : frobeniusNorm A ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
    rw [frobeniusNorm_def, Real.sq_sqrt hnn]
  have hv_sq : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 = ∑ j : Fin d, (w.ofLp j) ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (frobeniusNorm A * ‖v‖) ^ 2 := by
    rw [hv_sq, mul_pow, hF_sq, hv_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : (A.toEuclideanLin v).ofLp i = ∑ j : Fin d, A i j * v.ofLp j := by
      change (A.mulVec v.ofLp) i = _; simp [Matrix.mulVec, dotProduct]
    rw [hrow]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v.ofLp j)
  exact le_of_sq_le_sq hsq (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg v))

private lemma sum_col_sq_le_spectralNorm_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    ∑ i : Fin d, (A i j) ^ 2 ≤ spectralNorm A ^ 2 := by
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hcol : ∀ i : Fin d, (A.toEuclideanLin ej).ofLp i = A i j := fun i ↦ by
    change (A.mulVec ej.ofLp) i = A i j; simp [ej, Matrix.mulVec, dotProduct]
  have hnorm_sq : ‖A.toEuclideanLin ej‖ ^ 2 = ∑ i : Fin d, (A i j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [hcol, Real.norm_eq_abs, sq_abs]
  have hle := norm_toEuclideanLin_le_spectralNorm A ej
  rw [show ‖ej‖ = 1 by simp [ej], mul_one] at hle
  nlinarith [norm_nonneg (A.toEuclideanLin ej), spectralNorm_nonneg A]

/-- Every matrix entry is bounded in absolute value by the spectral norm. -/
theorem abs_apply_le_spectralNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |A i j| ≤ spectralNorm A := by
  have hsq : |A i j| ^ 2 ≤ spectralNorm A ^ 2 := by
    rw [sq_abs]
    exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg (A k j)) (Finset.mem_univ i)).trans
      (sum_col_sq_le_spectralNorm_sq A j)
  exact le_of_sq_le_sq hsq (spectralNorm_nonneg A)

/-- Frobenius norm is bounded above by $\sqrt{d}$ times the spectral norm. -/
theorem frobeniusNorm_le_sqrt_mul_spectralNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusNorm A ≤ √(d : ℝ) * spectralNorm A := by
  rw [frobeniusNorm_def]
  have hsum : ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 ≤ (d : ℝ) * spectralNorm A ^ 2 := by
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun j _ ↦ sum_col_sq_le_spectralNorm_sq A j).trans_eq (by simp)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (spectralNorm_nonneg A)])

theorem spectralNorm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (-A) = spectralNorm A := by
  rw [spectralNorm_def, spectralNorm_def, map_neg, map_neg, norm_neg]

theorem spectralNorm_sub_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (A - B) = spectralNorm (B - A) := by
  rw [← neg_sub, spectralNorm_neg]

theorem spectralNorm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (A - B) ≤ spectralNorm A + spectralNorm B := by
  rw [spectralNorm_def, spectralNorm_def, spectralNorm_def, map_sub, map_sub]
  exact norm_sub_le _ _

theorem spectralNorm_add_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  rw [spectralNorm_def, spectralNorm_def, spectralNorm_def, map_add, map_add]
  exact norm_add_le _ _

theorem measurable_spectralNorm_of_entries {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j : Fin d, Measurable[m] fun ω ↦ M ω i j) :
    Measurable[m] fun ω ↦ spectralNorm (M ω) := by
  let L : (Fin d × Fin d → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun f ↦ LinearMap.toContinuousLinearMap
        (Matrix.of fun i j ↦ f (i, j)).toEuclideanLin
      map_add' := fun f₁ f₂ ↦ by
        rw [show (Matrix.of fun i j ↦ (f₁ + f₂) (i, j)) =
          (Matrix.of fun i j ↦ f₁ (i, j)) + Matrix.of fun i j ↦ f₂ (i, j) by ext; rfl,
          map_add, map_add]
      map_smul' := fun c f ↦ by
        rw [show (Matrix.of fun i j ↦ (c • f) (i, j)) =
          c • Matrix.of fun i j ↦ f (i, j) by ext; rfl, map_smul, map_smul, RingHom.id_apply] }
  have hg_cont : Continuous (fun f : Fin d × Fin d → ℝ ↦ ‖L f‖) :=
    continuous_norm.comp L.continuous_of_finiteDimensional
  let : MeasurableSpace Ω := m
  have hmap : Measurable (fun ω : Ω ↦ fun p : Fin d × Fin d ↦ M ω p.1 p.2) :=
    Measurable.of_eval fun p ↦ hM p.1 p.2
  have heq : (fun ω ↦ spectralNorm (M ω)) = fun ω ↦ ‖L (fun p ↦ M ω p.1 p.2)‖ :=
    funext fun ω ↦ spectralNorm_def (M ω)
  rw [heq]
  exact hg_cont.measurable.comp hmap

theorem stronglyMeasurable_euclidean_of_coord {X : Type*} {m : MeasurableSpace X} {ι : Type*}
    [Finite ι] {v : X → EuclideanSpace ℝ ι}
    (hv : ∀ i : ι, Measurable[m] fun x ↦ (v x).ofLp i) :
    StronglyMeasurable[m] v := by
  classical
  cases nonempty_fintype ι
  rw [show v = fun x ↦ ∑ i : ι, (v x).ofLp i • EuclideanSpace.single i (1 : ℝ) by
    ext x j; simp [Pi.single_apply]]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (hv i).stronglyMeasurable.smul_const (EuclideanSpace.single i (1 : ℝ))

/-- A coercive $d \times d$ matrix satisfies a uniform positive quadratic lower bound
$\sigma_{\min} \|v\|^2 \le \langle v, A v \rangle$ with $\sigma_{\min} > 0$. -/
theorem IsCoerciveMatrix.exists_pos_lower_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsCoerciveMatrix A) :
    ∃ σMin > 0, ∀ v : EuclideanSpace ℝ (Fin d), σMin * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun v ↦ by simp [Subsingleton.elim v 0]⟩
  · let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    have hSne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp [S]⟩
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫
    have hq : Continuous q :=
      continuous_id.inner (LinearMap.toContinuousLinearMap A.toEuclideanLin).continuous
    obtain ⟨v0, hv0S, hv0_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
      hSne hq.continuousOn
    have hv0_ne : v0 ≠ 0 := fun h0 ↦ by simp [h0] at hv0S
    refine ⟨q v0, isCoerciveMatrix_iff.mp hA v0 hv0_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have huS : ‖v‖⁻¹ • v ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hmin : q v0 ≤ (‖v‖ ^ 2)⁻¹ * q v := by
        refine (hv0_min huS).trans_eq ?_
        simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
      rwa [show (‖v‖ ^ 2)⁻¹ * q v * ‖v‖ ^ 2 = q v by field_simp [hvn.ne']] at hmul

/-- Every coercive $d \times d$ matrix induces a bijection on `EuclideanSpace ℝ (Fin d)`, so
$A \theta^* = b$ admits a unique solution $\theta^*$ for every $b$. -/
theorem IsCoerciveMatrix.existsUnique_mulVec_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsCoerciveMatrix A) (b : EuclideanSpace ℝ (Fin d)) :
    ∃! θStar : EuclideanSpace ℝ (Fin d), A.toEuclideanLin θStar = b := by
  have hinj : Function.Injective A.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos := isCoerciveMatrix_iff.mp hA v hne
    rw [hv, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  exact Function.Bijective.existsUnique ⟨hinj, LinearMap.surjective_of_injective hinj⟩ b

end MatrixNormAndCoercivity

/-! ### Remark 2: Shift-Stationarity Invariance of Gordin Series $L^2$ Norms -/

section Remark2ShiftStationary

theorem measurable_ennrealGordinMatrixSum {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {d : ℕ} (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ) (π : Measure α)
    (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (Z : ℕ → Ω → α) (t : ℕ) :
    Measurable[ℱ t] (ennrealGordinMatrixSum P ℱ π A_fn Z t) := by
  have hdef := funext (ennrealGordinMatrixSum_def P ℱ π A_fn Z t)
  have hterm : ∀ k : ℕ, Measurable[ℱ t] (fun ω ↦ ENNReal.ofReal
      (spectralNorm (condExpMatrix P (ℱ t) (fun ω' ↦ A_fn (Z (t + k) ω')) ω -
        statMeanMatrix π A_fn))) := fun k ↦ by
    have hentry : ∀ i j : Fin d, Measurable[ℱ t] (fun ω ↦
        (condExpMatrix P (ℱ t) (fun ω' ↦ A_fn (Z (t + k) ω')) ω - statMeanMatrix π A_fn) i j) :=
      fun i j ↦ by
        let : MeasurableSpace Ω := ℱ t
        simpa only [Matrix.sub_apply, condExpMatrix_apply] using
          (@stronglyMeasurable_condExp Ω ℝ (ℱ t) mΩ P _ _ _).measurable.fun_sub measurable_const
    let : MeasurableSpace Ω := ℱ t
    exact (measurable_spectralNorm_of_entries hentry).ennreal_ofReal
  let : MeasurableSpace Ω := ℱ t
  rw [hdef]; exact Measurable.tsum hterm

theorem measurable_ennrealGordinVecSum {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {d : ℕ} (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ) (π : Measure α)
    (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α) (t : ℕ) :
    Measurable[ℱ t] (ennrealGordinVecSum P ℱ π b_fn Z t) := by
  have hdef := funext (ennrealGordinVecSum_def P ℱ π b_fn Z t)
  let : MeasurableSpace Ω := ℱ t
  rw [hdef]
  exact Measurable.tsum fun k ↦
    (((@stronglyMeasurable_condExp Ω (EuclideanSpace ℝ (Fin d)) (ℱ t) mΩ P _ _ _).sub
      stronglyMeasurable_const).norm.measurable).ennreal_ofReal

private lemma shift_invariance_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ≥0∞} {T : Ω → Ω} (hT : MeasurePreserving T P P)
    (hY_meas : ∀ s, Measurable (Y s)) (hstep : ∀ s, Y (s + 1) =ᵐ[P] Y s ∘ T) (t : ℕ) :
    (∫⁻ ω, (Y t ω) ^ 2 ∂P = ∫⁻ ω, (Y 0 ω) ^ 2 ∂P) ∧
      eLpNorm (fun ω ↦ (Y t ω).toReal) 2 P = eLpNorm (fun ω ↦ (Y 0 ω).toReal) 2 P := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    have h1 : ∫⁻ ω, (Y (s + 1) ω) ^ 2 ∂P = ∫⁻ ω, (Y s ω) ^ 2 ∂P :=
      (lintegral_congr_ae ((hstep s).mono fun ω hω ↦ by simp [hω])).trans
        (hT.lintegral_comp ((hY_meas s).pow_const 2))
    have hae_real : (fun ω ↦ (Y (s + 1) ω).toReal) =ᵐ[P] (fun ω ↦ (Y s ω).toReal) ∘ T :=
      (hstep s).mono fun ω hω ↦ by dsimp [Function.comp_apply] at hω ⊢; rw [hω]
    have h2 : eLpNorm (fun ω ↦ (Y (s + 1) ω).toReal) 2 P =
        eLpNorm (fun ω ↦ (Y s ω).toReal) 2 P := by
      rw [eLpNorm_congr_ae hae_real,
        eLpNorm_comp_measurePreserving (hY_meas s).ennreal_toReal.aestronglyMeasurable hT]
    exact ⟨h1.trans ih.1, h2.trans ih.2⟩

/-- **Remark 2 (Matrix Gordin series)**: If `Z` is shift-stationary along a measure-preserving
transformation `T : Ω → Ω` with `Z (t + 1) = Z t ∘ T` and `ℱ (t + 1) = (ℱ t).comap T`, then
$\|Y_t^A\|_2^2 = \|Y_0^A\|_2^2$ in `ℝ≥0∞` (and `eLpNorm (gordinMatrixSum ... t) 2 P =
eLpNorm (gordinMatrixSum ... 0) 2 P`) for all $t \in \mathbb{N}$. -/
theorem lintegral_ennrealGordinMatrixSum_sq_eq_zero_of_shift
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {π : Measure α}
    {A_fn : α → Matrix (Fin d) (Fin d) ℝ} {Z : ℕ → Ω → α} {T : Ω → Ω}
    (hT : MeasurePreserving T P P) (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hZ_shift : ∀ t : ℕ, Z (t + 1) = Z t ∘ T)
    (hℱ_shift : ∀ t : ℕ, ℱ (t + 1) = (ℱ t).comap T) (t : ℕ) :
    (∫⁻ ω, (ennrealGordinMatrixSum P ℱ π A_fn Z t ω) ^ 2 ∂P =
      ∫⁻ ω, (ennrealGordinMatrixSum P ℱ π A_fn Z 0 ω) ^ 2 ∂P) ∧
    eLpNorm (gordinMatrixSum P ℱ π A_fn Z t) 2 P =
      eLpNorm (gordinMatrixSum P ℱ π A_fn Z 0) 2 P := by
  have hstep : ∀ s : ℕ, ennrealGordinMatrixSum P ℱ π A_fn Z (s + 1) =ᵐ[P]
      ennrealGordinMatrixSum P ℱ π A_fn Z s ∘ T := fun s ↦ by
    have hcond : ∀ k : ℕ, ∀ i j : Fin d,
        P[fun ω' ↦ A_fn (Z (s + 1 + k) ω') i j | ℱ (s + 1)] =ᵐ[P]
          P[fun ω' ↦ A_fn (Z (s + k) ω') i j | ℱ s] ∘ T := fun k i j ↦ by
      rw [show (fun ω' ↦ A_fn (Z (s + 1 + k) ω') i j) =
        (fun ω' ↦ A_fn (Z (s + k) ω') i j) ∘ T by
        rw [show s + 1 + k = (s + k) + 1 by omega, hZ_shift (s + k)]; rfl, hℱ_shift s]
      exact hT.condExp_comap (ℱ.le s)
        ((hA_meas i j).comp (hZ_meas (s + k))).aestronglyMeasurable
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hcond k i)]
      with ω hω
    simp only [Function.comp_apply, ennrealGordinMatrixSum_def]
    congr 1 with k
    rw [show condExpMatrix P (ℱ (s + 1)) (fun ω' ↦ A_fn (Z (s + 1 + k) ω')) ω =
        condExpMatrix P (ℱ s) (fun ω' ↦ A_fn (Z (s + k) ω')) (T ω) by
      ext i j; simp [condExpMatrix_apply, hω k i j]]
  rw [funext (gordinMatrixSum_apply P ℱ π A_fn Z t),
    funext (gordinMatrixSum_apply P ℱ π A_fn Z 0)]
  exact shift_invariance_step hT
    (fun s ↦ (measurable_ennrealGordinMatrixSum P ℱ π A_fn Z s).mono (ℱ.le s) le_rfl) hstep t

/-- **Remark 2 (Vector Gordin series)**: If `Z` is shift-stationary along a measure-preserving
transformation `T : Ω → Ω` with `Z (t + 1) = Z t ∘ T` and `ℱ (t + 1) = (ℱ t).comap T`, then
$\|Y_t^b\|_2^2 = \|Y_0^b\|_2^2$ in `ℝ≥0∞` (and `eLpNorm (gordinVecSum ... t) 2 P =
eLpNorm (gordinVecSum ... 0) 2 P`) for all $t \in \mathbb{N}$. -/
theorem lintegral_ennrealGordinVecSum_sq_eq_zero_of_shift
    {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {π : Measure α}
    {b_fn : α → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → α} {T : Ω → Ω}
    (hT : MeasurePreserving T P P) (hZ_meas : ∀ t : ℕ, Measurable (Z t))
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    (hZ_shift : ∀ t : ℕ, Z (t + 1) = Z t ∘ T)
    (hℱ_shift : ∀ t : ℕ, ℱ (t + 1) = (ℱ t).comap T) (t : ℕ) :
    (∫⁻ ω, (ennrealGordinVecSum P ℱ π b_fn Z t ω) ^ 2 ∂P =
      ∫⁻ ω, (ennrealGordinVecSum P ℱ π b_fn Z 0 ω) ^ 2 ∂P) ∧
    eLpNorm (gordinVecSum P ℱ π b_fn Z t) 2 P =
      eLpNorm (gordinVecSum P ℱ π b_fn Z 0) 2 P := by
  have hb_sm : ∀ m : ℕ, StronglyMeasurable (fun ω' ↦ b_fn (Z m ω')) := fun m ↦
    stronglyMeasurable_euclidean_of_coord fun i ↦ (hb_meas i).comp (hZ_meas m)
  have hstep : ∀ s : ℕ, ennrealGordinVecSum P ℱ π b_fn Z (s + 1) =ᵐ[P]
      ennrealGordinVecSum P ℱ π b_fn Z s ∘ T := fun s ↦ by
    have hcond : ∀ k : ℕ, P[fun ω' ↦ b_fn (Z (s + 1 + k) ω') | ℱ (s + 1)] =ᵐ[P]
        P[fun ω' ↦ b_fn (Z (s + k) ω') | ℱ s] ∘ T := fun k ↦ by
      rw [show (fun ω' ↦ b_fn (Z (s + 1 + k) ω')) = (fun ω' ↦ b_fn (Z (s + k) ω')) ∘ T by
        rw [show s + 1 + k = (s + k) + 1 by omega, hZ_shift (s + k)]; rfl, hℱ_shift s]
      exact hT.condExp_comap (ℱ.le s) (hb_sm (s + k)).aestronglyMeasurable
    filter_upwards [ae_all_iff.mpr hcond] with ω hω
    simp only [Function.comp_apply, ennrealGordinVecSum_def]
    congr 1 with k
    exact congrArg (fun v ↦ ENNReal.ofReal ‖v - statMeanVec π b_fn‖) (hω k)
  rw [funext (gordinVecSum_apply P ℱ π b_fn Z t), funext (gordinVecSum_apply P ℱ π b_fn Z 0)]
  exact shift_invariance_step hT
    (fun s ↦ (measurable_ennrealGordinVecSum P ℱ π b_fn Z s).mono (ℱ.le s) le_rfl) hstep t

end Remark2ShiftStationary

/-! ### Adaptedness, Stopping-Time Measurability, and Recursion Identities -/

section SARecursionLemmas

/-- Coordinatewise measurability of an `EuclideanSpace ℝ (Fin d)`-valued map implies strong
measurability. -/
theorem stronglyMeasurable_of_measurable_coord {X : Type*} {m : MeasurableSpace X} {d : ℕ}
    {v : X → EuclideanSpace ℝ (Fin d)} (hv : ∀ i : Fin d, Measurable[m] fun x ↦ (v x).ofLp i) :
    StronglyMeasurable[m] v :=
  stronglyMeasurable_euclidean_of_coord hv

/-- Adaptedness of the linear stochastic approximation iterates `θ_t` to `ℱ_t` whenever `θ₀` is
`ℱ_0`-measurable and `Z_t` is `ℱ_{t+1}`-measurable. -/
theorem stronglyMeasurable_linearSAIter {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {d : ℕ} {ℱ : Filtration ℕ mΩ}
    {A_fn : α → Matrix (Fin d) (Fin d) ℝ} {b_fn : α → EuclideanSpace ℝ (Fin d)}
    {αSeq : ℕ → ℝ} {θ₀ : Ω → EuclideanSpace ℝ (Fin d)} {Z : ℕ → Ω → α}
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    (hZ_meas : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t))
    (hθ₀_meas : StronglyMeasurable[ℱ 0] θ₀) (t : ℕ) :
    StronglyMeasurable[ℱ t] (linearSAIter A_fn b_fn αSeq θ₀ Z t) := by
  induction t with
  | zero => rw [linearSAIter_zero]; exact hθ₀_meas
  | succ s ih =>
    refine stronglyMeasurable_euclidean_of_coord fun i ↦ ?_
    let : MeasurableSpace Ω := ℱ (s + 1)
    have hθs : StronglyMeasurable (linearSAIter A_fn b_fn αSeq θ₀ Z s) :=
      ih.mono (ℱ.mono (Nat.le_succ s))
    have hcoord : ∀ j : Fin d, Measurable fun ω ↦
        (linearSAIter A_fn b_fn αSeq θ₀ Z s ω).ofLp j := fun j ↦
      ((EuclideanSpace.proj j).continuous.comp_stronglyMeasurable hθs).measurable
    have hZs : Measurable (Z s) := hZ_meas s
    have hform : (fun ω ↦ (linearSAIter A_fn b_fn αSeq θ₀ Z (s + 1) ω).ofLp i) =
        fun ω ↦ (linearSAIter A_fn b_fn αSeq θ₀ Z s ω).ofLp i + αSeq s *
          (-(∑ j : Fin d, A_fn (Z s ω) i j * (linearSAIter A_fn b_fn αSeq θ₀ Z s ω).ofLp j) +
            (b_fn (Z s ω)).ofLp i) := by
      ext ω; rw [linearSAIter_succ]
      simp [Matrix.mulVec, dotProduct]; ring
    rw [hform]
    exact (hcoord i).add (measurable_const.mul
      ((Finset.measurable_sum Finset.univ fun j _ ↦
        ((hA_meas i j).comp hZs).mul (hcoord j)).neg.add ((hb_meas i).comp hZs)))

/-- The pre-exit event `{t + 1 ≤ σ(C)}` is `ℱ_t`-measurable for adapted iterates `θ`. -/
theorem measurableSet_coe_add_one_le_saStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} {ℱ : Filtration ℕ mΩ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ s : ℕ, StronglyMeasurable[ℱ s] (θ s))
    (θStar : EuclideanSpace ℝ (Fin d)) (C : ℝ) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω} := by
  have hset : {ω | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω} =
      ⋂ s ∈ Finset.range (t + 1), {ω | ‖θ s ω - θStar‖ ^ 2 ≤ C} := by
    ext ω
    change ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω ↔
      ω ∈ ⋂ s ∈ Finset.range (t + 1), {ω | ‖θ s ω - θStar‖ ^ 2 ≤ C}
    rw [coe_add_one_le_saStoppingTime_iff, Set.mem_iInter₂]
    exact ⟨fun h s hs ↦ h s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)),
      fun h s hs ↦ h s (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hs))⟩
  let : MeasurableSpace Ω := ℱ t
  rw [hset]
  refine Finset.measurableSet_biInter (Finset.range (t + 1)) fun s hs ↦ ?_
  have hsm : StronglyMeasurable (θ s) :=
    (hθ s).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
  exact measurableSet_Iic.preimage
    (((hsm.sub stronglyMeasurable_const).norm.measurable).pow_const 2)

/-- Spectral norm bound for the stationary expectation matrix `statMeanMatrix π A_fn`. -/
theorem spectralNorm_statMeanMatrix_le {α : Type*} [MeasurableSpace α] {d : ℕ}
    {π : Measure α} [IsProbabilityMeasure π] {A_fn : α → Matrix (Fin d) (Fin d) ℝ}
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    {K : ℝ} (hK0 : 0 ≤ K) (hAK : ∀ z : α, spectralNorm (A_fn z) ≤ K) :
    spectralNorm (statMeanMatrix π A_fn) ≤ K := by
  rw [spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun v ↦ ?_
  let g : α → EuclideanSpace ℝ (Fin d) := fun z ↦ (A_fn z).toEuclideanLin v
  have hg_sm : StronglyMeasurable g := stronglyMeasurable_euclidean_of_coord fun i ↦ by
    have hrow : (fun z ↦ (g z).ofLp i) = fun z ↦ ∑ j : Fin d, A_fn z i j * v.ofLp j := by
      ext z; change (A_fn z).mulVec v.ofLp i = _; simp [Matrix.mulVec, dotProduct]
    rw [hrow]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ (hA_meas i j).mul_const _
  have hg_bdd : ∀ z : α, ‖g z‖ ≤ K * ‖v‖ := fun z ↦
    (norm_toEuclideanLin_le_spectralNorm (A_fn z) v).trans
      (mul_le_mul_of_nonneg_right (hAK z) (norm_nonneg v))
  have hg_int : Integrable g π :=
    Integrable.of_bound hg_sm.aestronglyMeasurable (K * ‖v‖) (ae_of_all _ hg_bdd)
  have heq : (statMeanMatrix π A_fn).toEuclideanLin v = ∫ z, g z ∂π := by
    ext i
    have hc := (EuclideanSpace.proj i).integral_comp_comm hg_int
    have hrow : ∀ z, EuclideanSpace.proj i (g z) = ∑ j : Fin d, A_fn z i j * v.ofLp j := fun z ↦ by
      change (A_fn z).mulVec v.ofLp i = _; simp [Matrix.mulVec, dotProduct]
    simp_rw [hrow] at hc
    change ((statMeanMatrix π A_fn).mulVec v.ofLp) i = (EuclideanSpace.proj i) (∫ z, g z ∂π)
    rw [← hc, integral_finsetSum Finset.univ fun j _ ↦
      (Integrable.of_bound (hA_meas i j).aestronglyMeasurable K (ae_of_all _ fun z ↦ by
        simpa [Real.norm_eq_abs] using
          (abs_apply_le_spectralNorm (A_fn z) i j).trans (hAK z))).mul_const _]
    simp [Matrix.mulVec, dotProduct, statMeanMatrix_apply, integral_mul_const]
  change ‖(statMeanMatrix π A_fn).toEuclideanLin v‖ ≤ K * ‖v‖
  rw [heq]
  exact (norm_integral_le_integral_norm g).trans
    ((integral_mono hg_int.norm (integrable_const _) hg_bdd).trans_eq (by simp))

/-- Euclidean norm bound for the stationary expectation vector `statMeanVec π b_fn`. -/
theorem norm_statMeanVec_le {α : Type*} [MeasurableSpace α] {d : ℕ}
    {π : Measure α} [IsProbabilityMeasure π] {b_fn : α → EuclideanSpace ℝ (Fin d)}
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    {K : ℝ} (hbK : ∀ z : α, ‖b_fn z‖ ≤ K) :
    ‖statMeanVec π b_fn‖ ≤ K := by
  have hb_int : Integrable b_fn π := Integrable.of_bound
    (stronglyMeasurable_euclidean_of_coord hb_meas).aestronglyMeasurable K (ae_of_all _ hbK)
  rw [statMeanVec_def]
  exact (norm_integral_le_integral_norm b_fn).trans
    ((integral_mono hb_int.norm (integrable_const K) hbK).trans_eq (by simp))

/-- Linear growth bound `‖M_t‖ ≤ 2 * K * (1 + ‖θStar‖) * (‖θ_t - θStar‖ + 1)` for the zero-mean
perturbation vector `saNoiseTerm`. -/
theorem norm_saNoiseTerm_le {Ω α : Type*} [MeasurableSpace α] {d : ℕ}
    {π : Measure α} [IsProbabilityMeasure π]
    {A_fn : α → Matrix (Fin d) (Fin d) ℝ} {b_fn : α → EuclideanSpace ℝ (Fin d)}
    (hA_meas : ∀ i j : Fin d, Measurable fun z ↦ A_fn z i j)
    (hb_meas : ∀ i : Fin d, Measurable fun z ↦ (b_fn z).ofLp i)
    {K : ℝ} (hK0 : 0 ≤ K) (hAK : ∀ z : α, spectralNorm (A_fn z) ≤ K)
    (hbK : ∀ z : α, ‖b_fn z‖ ≤ K)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (θStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    ‖saNoiseTerm π A_fn b_fn θ Z t ω‖ ≤
      2 * K * (1 + ‖θStar‖) * (‖θ t ω - θStar‖ + 1) := by
  rw [saNoiseTerm_apply]
  have hA_mean := spectralNorm_statMeanMatrix_le (π := π) hA_meas hK0 hAK
  have hb_mean := norm_statMeanVec_le (π := π) hb_meas hbK
  have h1 : ‖(statMeanMatrix π A_fn - A_fn (Z t ω)).toEuclideanLin (θ t ω)‖ ≤
      2 * K * (‖θ t ω - θStar‖ + ‖θStar‖) := by
    have hsp : spectralNorm (statMeanMatrix π A_fn - A_fn (Z t ω)) ≤ 2 * K := by
      linarith [spectralNorm_sub_le (statMeanMatrix π A_fn) (A_fn (Z t ω)), hAK (Z t ω)]
    have hθ : ‖θ t ω‖ ≤ ‖θ t ω - θStar‖ + ‖θStar‖ := by
      simpa using norm_add_le (θ t ω - θStar) θStar
    exact (norm_toEuclideanLin_le_spectralNorm _ _).trans (by nlinarith [norm_nonneg (θ t ω)])
  have h2 : ‖b_fn (Z t ω) - statMeanVec π b_fn‖ ≤ 2 * K := by
    linarith [norm_sub_le (b_fn (Z t ω)) (statMeanVec π b_fn), hbK (Z t ω)]
  have htri := norm_add_le ((statMeanMatrix π A_fn - A_fn (Z t ω)).toEuclideanLin (θ t ω))
    (b_fn (Z t ω) - statMeanVec π b_fn)
  have h12 := htri.trans (add_le_add h1 h2)
  have hprod : 0 ≤ ‖θ t ω - θStar‖ * ‖θStar‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg θStar, norm_nonneg (θ t ω - θStar), hK0, hprod]

/-- Centered error recursion `δ_{t+1} = δ_t + α_t (-A δ_t + M_t)` when `A θStar = b`. -/
theorem linearSAIter_sub_eq {Ω α : Type*} [MeasurableSpace α] {d : ℕ}
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ)
    (b_fn : α → EuclideanSpace ℝ (Fin d)) (αSeq : ℕ → ℝ)
    (θ₀ : Ω → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    {θStar : EuclideanSpace ℝ (Fin d)}
    (hθStar : (statMeanMatrix π A_fn).toEuclideanLin θStar = statMeanVec π b_fn)
    (t : ℕ) (ω : Ω) :
    linearSAIter A_fn b_fn αSeq θ₀ Z (t + 1) ω - θStar =
      (linearSAIter A_fn b_fn αSeq θ₀ Z t ω - θStar) +
        αSeq t • (-(statMeanMatrix π A_fn).toEuclideanLin
          (linearSAIter A_fn b_fn αSeq θ₀ Z t ω - θStar) +
          saNoiseTerm π A_fn b_fn (linearSAIter A_fn b_fn αSeq θ₀ Z) Z t ω) := by
  rw [linearSAIter_succ, saNoiseTerm_apply, ← hθStar]
  simp only [map_sub, LinearMap.sub_apply, neg_sub, smul_add]
  module


end SARecursionLemmas

/-! ### Scalar Poisson Potential Infrastructure -/

section ScalarPoisson

theorem ennreal_le_of_sq_le_sq {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  rcases le_or_gt a b with hab | hlt
  · exact hab
  · rcases eq_or_ne b 0 with rfl | hb0
    · rw [zero_pow two_ne_zero, nonpos_iff_eq_zero, pow_eq_zero_iff two_ne_zero] at h; exact h.le
    · exact (not_lt_of_ge h (by
        simpa only [sq] using (ENNReal.mul_lt_mul_left hb0 (ne_top_of_lt hlt) hlt).trans_le
          (mul_le_mul' le_rfl hlt.le))).elim

theorem lintegral_ofReal_sq_eq_eLpNorm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hnn : ∀ ω, 0 ≤ f ω) :
    ∫⁻ ω, (ENNReal.ofReal (f ω)) ^ 2 ∂P = eLpNorm f 2 P ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, one_div]
  simp_rw [show ∀ ω, ‖f ω‖ₑ ^ (2 : ℝ) = (ENNReal.ofReal (f ω)) ^ 2 from fun ω ↦ by
    rw [Real.eNorm_eq_ofReal (hnn ω), ENNReal.rpow_two]]
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]


/-- Extended nonnegative tail sum $\sum_{m=0}^\infty |E[u_{t+m} \mid \mathcal{F}_t]|$ used to
guard absolute convergence of the scalar Poisson potential. -/
noncomputable def scalarAbsTail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ) (u : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' m : ℕ, ENNReal.ofReal |P[u (t + m) | ℱ t] ω|

theorem scalarAbsTail_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ) (u : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    scalarAbsTail P ℱ u t ω =
      ∑' m : ℕ, ENNReal.ofReal |P[u (t + m) | ℱ t] ω| := by rfl

/-- Scalar Poisson potential $\sum_{k=0}^\infty E[u_{t+k} \mid \mathcal{F}_t]$, zero-guarded on
infinite absolute tail sums. -/
noncomputable def scalarPoisson {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ) (u : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, if scalarAbsTail P ℱ u t ω < ⊤ then P[u (t + k) | ℱ t] ω else 0

theorem scalarPoisson_props {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {u : ℕ → Ω → ℝ} (hu_int : ∀ m : ℕ, Integrable (u m) P)
    {Y : ℕ → Ω → ℝ≥0∞} (hY_meas : ∀ t : ℕ, Measurable (Y t))
    {B : ℝ} (hB0 : 0 ≤ B) (hY_L2 : ∀ t : ℕ, ∫⁻ ω, (Y t ω) ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2))
    (hu_Y : ∀ t : ℕ, ∀ᵐ ω ∂P, scalarAbsTail P ℱ u t ω ≤ Y t ω) (t : ℕ) :
    StronglyMeasurable[ℱ t] (scalarPoisson P ℱ u t) ∧
      (∀ᵐ ω ∂P, |scalarPoisson P ℱ u t ω| ≤ (Y t ω).toReal) ∧
      MemLp (scalarPoisson P ℱ u t) 2 P ∧
      P[fun ω ↦ u t ω + scalarPoisson P ℱ u (t + 1) ω | ℱ t] =ᵐ[P] scalarPoisson P ℱ u t := by
  have hT_meas : ∀ s : ℕ, Measurable[ℱ s] (scalarAbsTail P ℱ u s) := fun s ↦ by
    let : MeasurableSpace Ω := ℱ s
    exact Measurable.tsum fun m ↦
      (continuous_abs.measurable.comp
        (stronglyMeasurable_condExp (m := ℱ s) (μ := P) (f := u (s + m))).measurable).ennreal_ofReal
  let term : ℕ → ℕ → Ω → ℝ := fun s k ω ↦
    if scalarAbsTail P ℱ u s ω < ⊤ then P[u (s + k) | ℱ s] ω else 0
  have hterm_sm : ∀ s k : ℕ, StronglyMeasurable[ℱ s] (term s k) := fun s k ↦ by
    let : MeasurableSpace Ω := ℱ s
    have hset : MeasurableSet {ω : Ω | scalarAbsTail P ℱ u s ω < ⊤} :=
      measurableSet_lt (hT_meas s) measurable_const
    have heq : term s k = Set.indicator {ω | scalarAbsTail P ℱ u s ω < ⊤}
        (fun ω ↦ P[u (s + k) | ℱ s] ω) := by
      ext ω; simp [term, Set.indicator_apply]
    rw [heq]
    exact (stronglyMeasurable_condExp (m := ℱ s) (μ := P) (f := u (s + k))).indicator hset
  have hsum_abs_le : ∀ (s : ℕ) (ω : Ω) (I : Finset ℕ),
      scalarAbsTail P ℱ u s ω < ⊤ →
        ∑ k ∈ I, |P[u (s + k) | ℱ s] ω| ≤ (scalarAbsTail P ℱ u s ω).toReal := by
    intro s ω I hlt
    rw [← ENNReal.ofReal_le_iff_le_toReal hlt.ne,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact sum_le_tsum I
  have hterm_sum : ∀ (s : ℕ) (ω : Ω), Summable (fun k ↦ term s k ω) := fun s ω ↦ by
    by_cases hlt : scalarAbsTail P ℱ u s ω < ⊤
    · simp only [term, hlt, ↓reduceIte]
      exact (summable_of_sum_le (fun _ ↦ abs_nonneg _) fun I ↦ hsum_abs_le s ω I hlt).of_abs
    · simp only [term, hlt, ↓reduceIte]; exact summable_zero
  let S : ℕ → ℕ → Ω → ℝ := fun s N ω ↦ ∑ k ∈ Finset.range N, term s k ω
  have hS_tend : ∀ (s : ℕ) (ω : Ω), Tendsto (fun N ↦ S s N ω) atTop
      (𝓝 (scalarPoisson P ℱ u s ω)) := fun s ω ↦ (hterm_sum s ω).hasSum.tendsto_sum_nat
  have hS_bdd : ∀ (s N : ℕ) (ω : Ω), |S s N ω| ≤ (scalarAbsTail P ℱ u s ω).toReal := by
    intro s N ω
    by_cases hlt : scalarAbsTail P ℱ u s ω < ⊤
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [term, hlt, ↓reduceIte] using hsum_abs_le s ω (Finset.range N) hlt
    · have htop : scalarAbsTail P ℱ u s ω = ⊤ := top_unique (not_lt.mp hlt)
      simp [S, term, htop]
  have hΦ_bdd_T : ∀ (s : ℕ) (ω : Ω), |scalarPoisson P ℱ u s ω| ≤
      (scalarAbsTail P ℱ u s ω).toReal := fun s ω ↦
    le_of_tendsto (continuous_abs.tendsto _ |>.comp (hS_tend s ω))
      (Eventually.of_forall fun N ↦ hS_bdd s N ω)
  have hΦ_sm : ∀ s : ℕ, StronglyMeasurable[ℱ s] (scalarPoisson P ℱ u s) := fun s ↦ by
    let : MeasurableSpace Ω := ℱ s
    exact stronglyMeasurable_of_tendsto atTop
      (fun N ↦ Finset.stronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hterm_sm s k)
      (tendsto_pi_nhds.mpr (hS_tend s))
  have hY_props : ∀ s : ℕ, (∀ᵐ ω ∂P, scalarAbsTail P ℱ u s ω < ⊤ ∧
      (scalarAbsTail P ℱ u s ω).toReal ≤ (Y s ω).toReal) ∧
      MemLp (fun ω ↦ (Y s ω).toReal) 2 P := fun s ↦ by
    have hY_lt : ∀ᵐ ω ∂P, Y s ω < ⊤ := by
      filter_upwards [ae_lt_top ((hY_meas s).pow_const 2)
        ((hY_L2 s).trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
      by_contra hge
      rw [top_unique (not_lt.mp hge)] at hω; simp at hω
    have hT_le : ∀ᵐ ω ∂P, scalarAbsTail P ℱ u s ω < ⊤ ∧
        (scalarAbsTail P ℱ u s ω).toReal ≤ (Y s ω).toReal := by
      filter_upwards [hu_Y s, hY_lt] with ω hle hlt
      exact ⟨hle.trans_lt hlt, ENNReal.toReal_mono hlt.ne hle⟩
    have heLp : eLpNorm (fun ω ↦ (Y s ω).toReal) 2 P ≤ ENNReal.ofReal B := by
      refine ennreal_le_of_sq_le_sq ?_
      rw [← lintegral_ofReal_sq_eq_eLpNorm_sq (hY_meas s).ennreal_toReal.aestronglyMeasurable
        (fun _ ↦ ENNReal.toReal_nonneg)]
      exact ((lintegral_mono fun ω ↦ pow_le_pow_left' ENNReal.ofReal_toReal_le 2).trans
        (hY_L2 s)).trans_eq (ENNReal.ofReal_pow hB0 2)
    exact ⟨hT_le, heLp.trans_lt ENNReal.ofReal_lt_top⟩
  have hT_L2 : ∀ s : ℕ, MemLp (fun ω ↦ (scalarAbsTail P ℱ u s ω).toReal) 2 P := fun s ↦
    (hY_props s).2.mono' ((hT_meas s).mono (ℱ.le s) le_rfl).ennreal_toReal.aestronglyMeasurable
      ((hY_props s).1.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]; exact hω.2)
  have hΦ_L2 : ∀ s : ℕ, MemLp (scalarPoisson P ℱ u s) 2 P := fun s ↦
    (hT_L2 s).mono' ((hΦ_sm s).mono (ℱ.le s)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hΦ_bdd_T s ω)
  have hΦ_ae_Y : ∀ᵐ ω ∂P, |scalarPoisson P ℱ u t ω| ≤ (Y t ω).toReal :=
    (hY_props t).1.mono fun ω hω ↦ (hΦ_bdd_T t ω).trans hω.2
  refine ⟨hΦ_sm t, hΦ_ae_Y, hΦ_L2 t, ?_⟩
  have hset_eq : ∀ (s : ℕ) (F : Set Ω), MeasurableSet[ℱ s] F →
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ∫ ω in F, u (s + k) ω ∂P) atTop
        (𝓝 (∫ ω in F, scalarPoisson P ℱ u s ω ∂P)) := by
    intro s F hF
    have hdom : Tendsto (fun N ↦ ∫ ω in F, S s N ω ∂P) atTop
        (𝓝 (∫ ω in F, scalarPoisson P ℱ u s ω ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun ω ↦ (scalarAbsTail P ℱ u s ω).toReal)
        (fun N ↦ ((Finset.stronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
          hterm_sm s k).mono (ℱ.le s)).aestronglyMeasurable)
        ((hT_L2 s).integrable one_le_two).integrableOn
        (fun N ↦ ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hS_bdd s N ω)
        (ae_of_all _ (hS_tend s))
    refine hdom.congr' (Eventually.of_forall fun N ↦ ?_)
    have hterm_int : ∀ k : ℕ, IntegrableOn (term s k) F P := fun k ↦
      (((hT_L2 s).integrable one_le_two).mono'
        ((hterm_sm s k).mono (ℱ.le s)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          by_cases hlt : scalarAbsTail P ℱ u s ω < ⊤
          · simpa [term, hlt] using hsum_abs_le s ω {k} hlt
          · simp [term, hlt])).integrableOn
    rw [show (∫ ω in F, S s N ω ∂P) = ∑ k ∈ Finset.range N, ∫ ω in F, term s k ω ∂P from
      integral_finsetSum (Finset.range N) fun k _ ↦ hterm_int k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hae_k : term s k =ᵐ[P] P[u (s + k) | ℱ s] :=
      (hY_props s).1.mono fun ω hω ↦ by simp [term, hω.1]
    rw [setIntegral_congr_ae (ℱ.le s F hF) (hae_k.mono fun _ h hmem ↦ h),
      setIntegral_condExp (ℱ.le s) (hu_int (s + k)) hF]
  have hsum_int : Integrable (fun ω ↦ u t ω + scalarPoisson P ℱ u (t + 1) ω) P :=
    (hu_int t).add ((hΦ_L2 (t + 1)).integrable one_le_two)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hsum_int
    (fun F _ _ ↦ ((hΦ_L2 t).integrable one_le_two).integrableOn) (fun F hF _ ↦ ?_)
    (hΦ_sm t).aestronglyMeasurable).symm
  have ht0 := (hset_eq t F hF).comp (tendsto_add_atTop_nat 1)
  have ht1 := tendsto_const_nhds (x := ∫ ω in F, u t ω ∂P) |>.add
    (hset_eq (t + 1) F (ℱ.mono (Nat.le_succ t) F hF))
  have hcongr : ∀ N : ℕ, (∑ k ∈ Finset.range (N + 1), ∫ ω in F, u (t + k) ω ∂P) =
      (∫ ω in F, u t ω ∂P) + ∑ k ∈ Finset.range N, ∫ ω in F, u (t + 1 + k) ω ∂P := fun N ↦ by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show t + (k + 1) = t + 1 + k by omega]
  have heq_lim := tendsto_nhds_unique (ht0.congr hcongr) ht1
  rw [heq_lim, ← integral_add (hu_int t).integrableOn
    (((hΦ_L2 (t + 1)).integrable one_le_two).integrableOn)]

/-- Centered matrix coordinate error $\bar{A}_{ij} - A_{ij}(Z_m)$ along process $Z$. -/
noncomputable def uMatCoord {Ω α : Type*} [MeasurableSpace α] {d : ℕ}
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (Z : ℕ → Ω → α)
    (i j : Fin d) (m : ℕ) (ω : Ω) : ℝ :=
  statMeanMatrix π A_fn i j - A_fn (Z m ω) i j

@[simp]
theorem uMatCoord_apply {Ω α : Type*} [MeasurableSpace α] {d : ℕ}
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ) (Z : ℕ → Ω → α)
    (i j : Fin d) (m : ℕ) (ω : Ω) :
    uMatCoord π A_fn Z i j m ω = statMeanMatrix π A_fn i j - A_fn (Z m ω) i j := by rfl

/-- Centered vector coordinate error $b_i(Z_m) - \bar{b}_i$ along process $Z$. -/
noncomputable def uVecCoord {Ω α : Type*} [MeasurableSpace α] {d : ℕ}
    (π : Measure α) (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (i : Fin d) (m : ℕ) (ω : Ω) : ℝ :=
  (b_fn (Z m ω)).ofLp i - (statMeanVec π b_fn).ofLp i

@[simp]
theorem uVecCoord_apply {Ω α : Type*} [MeasurableSpace α] {d : ℕ}
    (π : Measure α) (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (i : Fin d) (m : ℕ) (ω : Ω) :
    uVecCoord π b_fn Z i m ω =
      (b_fn (Z m ω)).ofLp i - (statMeanVec π b_fn).ofLp i := by rfl

/-- Bilinear scalar Poisson potential associated with centered stochastic-approximation noise at
parameter vector `v` and time `t`. -/
noncomputable def poissonPot {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {d : ℕ} (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ)
    (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (θStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  (∑ i : Fin d, ∑ j : Fin d,
    (v - θStar).ofLp i * v.ofLp j * scalarPoisson P ℱ (uMatCoord π A_fn Z i j) t ω) +
  ∑ i : Fin d, (v - θStar).ofLp i * scalarPoisson P ℱ (uVecCoord π b_fn Z i) t ω

theorem poissonPot_def {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {d : ℕ} (P : @Measure Ω mΩ) (ℱ : Filtration ℕ mΩ)
    (π : Measure α) (A_fn : α → Matrix (Fin d) (Fin d) ℝ)
    (b_fn : α → EuclideanSpace ℝ (Fin d)) (Z : ℕ → Ω → α)
    (θStar : EuclideanSpace ℝ (Fin d)) (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    poissonPot P ℱ π A_fn b_fn Z θStar t v ω =
      (∑ i : Fin d, ∑ j : Fin d,
        (v - θStar).ofLp i * v.ofLp j * scalarPoisson P ℱ (uMatCoord π A_fn Z i j) t ω) +
      ∑ i : Fin d, (v - θStar).ofLp i * scalarPoisson P ℱ (uVecCoord π b_fn Z i) t ω := by rfl

/-- Indicator $\mathbf{1}_{\{t + 1 \le \sigma(C)\}}$ of survival prior to exit threshold `C`. -/
noncomputable def stopInd {Ω : Type*} {d : ℕ}
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (C : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'} (fun _ ↦ (1 : ℝ)) ω

@[simp]
theorem stopInd_apply {Ω : Type*} {d : ℕ}
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    (C : ℝ) (t : ℕ) (ω : Ω) :
    stopInd θ θStar C t ω =
      Set.indicator {ω' | ((t + 1 : ℕ) : ℕ∞) ≤ saStoppingTime θ θStar C ω'}
        (fun _ ↦ (1 : ℝ)) ω := by
  rfl

theorem condExp_finsetSum_ae_eq_zero {Ω ι : Type*} {m mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf_int : ∀ i ∈ s, Integrable (f i) P)
    (hf_zero : ∀ i ∈ s, P[f i | m] =ᵐ[P] 0) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun ω : Ω ↦ ∑ i ∈ (∅ : Finset ι), f i ω) = 0 := by ext; simp
    rw [h0, condExp_zero]
  | @insert a s ha ih =>
    have hsum_eq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        f a + fun ω ↦ ∑ i ∈ s, f i ω := by ext ω; simp [Finset.sum_insert ha]
    rw [hsum_eq]
    have ha_int := hf_int a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finsetSum s fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi)
    filter_upwards [condExp_add ha_int hs_int m, hf_zero a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_zero i (Finset.mem_insert_of_mem hi))] with ω hadd h0a h0s
    simp [hadd, h0a, h0s]

theorem sum_Icc_telescope {f : ℕ → ℝ} {n k : ℕ} (hnk : n ≤ k) :
    ∑ t ∈ Finset.Icc n k, (f t - f (t + 1)) = f n - f (k + 1) := by
  induction k, hnk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih]
    ring

end ScalarPoisson

end Papers.arxiv_2601_00151
