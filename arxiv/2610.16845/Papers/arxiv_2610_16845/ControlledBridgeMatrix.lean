module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2610_16845.ControlledBridge
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Controlled Study Bridge: General-Dimension Matrix Recursion and Four-Cell Specializations

Formalization of the general-dimension `n` expected-risk matrix recursion and its 4-cell binary
specializations in Section 4 (`sec:theory-bridge`) and Appendix F (`sec:empirical-methods`) of
`arXiv:2610.16845v1` under standard Lean axioms (re-exporting `ControlledBridge`):

1. General-dimension `n` error iterates `augmentedErrorIterate`, second-moment matrix
   `secondMomentMatrix`, standing assumptions `IsFreshGeneralSGD`, and the exact matrix recursion
   `errorCovMatrix_zero` / `errorCovMatrix_succ`.
2. Trace risk representation `general_rareRisk_eq_half_trace`.
3. Four-cell discrete law specializations `fourCell_step_operator_eq`, `fourCell_secondMoment_eq`,
   and `fourCell_cond_rare_secondMoment_eq`.

## Source correspondence

* `sec:theory-bridge` (`main.tex` lines 624–734) and `sec:empirical-methods` (`main.tex` lines
  2222–2236) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix

/-! ### 4. General-Dimension Exact Expected-Risk Matrix Recursion (`main.tex:2222-2236`) -/

section GeneralMatrixRecursion

/-- Transformed coefficient error iterates `e_k` in dimension `n`, initialized at `e_0 = -θ*`
with step `e_{k+1} = (I - η z_k z_kᵀ) e_k + (η ε_k) z_k` (`main.tex:2225-2234`). -/
noncomputable def augmentedErrorIterate {Ω : Type*} {n : ℕ} (η : ℝ)
    (z : ℕ → Ω → Fin n → ℝ) (θStar : Fin n → ℝ) (ε : ℕ → Ω → ℝ) : ℕ → Ω → Fin n → ℝ
  | 0 => fun _ ↦ -θStar
  | k + 1 => fun ω ↦
      rankOneStepMatrix η (z k ω) *ᵥ augmentedErrorIterate η z θStar ε k ω +
        (η * ε k ω) • z k ω

@[simp]
lemma augmentedErrorIterate_zero {Ω : Type*} {n : ℕ} (η : ℝ)
    (z : ℕ → Ω → Fin n → ℝ) (θStar : Fin n → ℝ) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    augmentedErrorIterate η z θStar ε 0 ω = -θStar := by rfl

lemma augmentedErrorIterate_succ {Ω : Type*} {n : ℕ} (η : ℝ)
    (z : ℕ → Ω → Fin n → ℝ) (θStar : Fin n → ℝ) (ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    augmentedErrorIterate η z θStar ε (k + 1) ω =
      rankOneStepMatrix η (z k ω) *ᵥ augmentedErrorIterate η z θStar ε k ω +
        (η * ε k ω) • z k ω := by rfl

/-- Second-moment matrix `E[v vᵀ]` of an `n`-dimensional random vector `v : Ω → Fin n → ℝ`. -/
noncomputable def secondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (v : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, v ω i * v ω j ∂P

lemma secondMomentMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (v : Ω → Fin n → ℝ) :
    secondMomentMatrix P v = Matrix.of fun i j ↦ ∫ ω, v ω i * v ω j ∂P := by rfl

@[simp]
lemma secondMomentMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (v : Ω → Fin n → ℝ) (i j : Fin n) :
    secondMomentMatrix P v i j = ∫ ω, v ω i * v ω j ∂P := by rfl

lemma secondMomentMatrix_transpose {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (v : Ω → Fin n → ℝ) :
    (secondMomentMatrix P v)ᵀ = secondMomentMatrix P v := by
  ext i j
  simp [mul_comm]

/-- Standing probabilistic assumptions for general-dimension `n` fresh-observation SGD with
a.e. bounded features and conditionally mean-zero homoscedastic noise (`main.tex:2224-2236`). -/
structure IsFreshGeneralSGD {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (z : ℕ → Ω → Fin n → ℝ) (ε : ℕ → Ω → ℝ) (σSq : ℝ) : Prop where
  /-- Nonnegative observation-noise variance `0 ≤ σSq`. -/
  hσSq_nonneg : 0 ≤ σSq
  /-- Measurability of feature vectors. -/
  measurable_z : ∀ k, Measurable (z k)
  /-- Measurability of observation noise. -/
  measurable_ε : ∀ k, Measurable (ε k)
  /-- Almost-everywhere coordinatewise bound on each feature vector `z_k`. -/
  bdd_z : ∀ k, ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ i : Fin n, |z k ω i| ≤ B
  /-- Square-integrability of observation noise. -/
  memLp_ε : ∀ k, MemLp (ε k) 2 P
  /-- Conditional mean-zero noise `E[ε_k | z_k] = 0`. -/
  condExp_ε : ∀ k,
    P[ε k | MeasurableSpace.comap (z k) inferInstance] =ᵐ[P] 0
  /-- Conditional homoscedastic noise second moment `E[ε_k² | z_k] = σSq`. -/
  condExp_ε_sq : ∀ k,
    P[(fun ω ↦ (ε k ω) ^ 2) |
      MeasurableSpace.comap (z k) inferInstance] =ᵐ[P] fun _ ↦ σSq
  /-- Fresh independent observations across updates `k ∈ ℕ`. -/
  indep_obs : iIndepFun (fun k ω ↦ (z k ω, ε k ω)) P

private noncomputable def genObs {Ω : Type*} {n : ℕ}
    (z : ℕ → Ω → Fin n → ℝ) (ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : (Fin n → ℝ) × ℝ :=
  (z k ω, ε k ω)

private lemma measurable_genObs {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {z : ℕ → Ω → Fin n → ℝ} {ε : ℕ → Ω → ℝ}
    (hz : ∀ k, Measurable (z k)) (hε : ∀ k, Measurable (ε k)) (k : ℕ) :
    Measurable (genObs z ε k) :=
  (hz k).prodMk (hε k)

private lemma measurable_augmentedErrorIterate_blockSigma {Ω : Type*} {n : ℕ}
    (η : ℝ) (z : ℕ → Ω → Fin n → ℝ) (θStar : Fin n → ℝ) (ε : ℕ → Ω → ℝ) (k : ℕ) :
    Measurable[TauCeti.Probability.blockSigma (genObs z ε) (Set.Iio k)]
      (augmentedErrorIterate η z θStar ε k) := by
  induction k with
  | zero =>
      let m0 := TauCeti.Probability.blockSigma (genObs z ε) (Set.Iio 0)
      rw [(@measurable_pi_iff _ (Fin n) (fun _ ↦ ℝ) m0 _ _)]
      intro i
      change Measurable[m0] (fun ω ↦ augmentedErrorIterate η z θStar ε 0 ω i)
      simp only [augmentedErrorIterate_zero, Pi.neg_apply]
      exact measurable_const
  | succ k ih =>
      let m := TauCeti.Probability.blockSigma (genObs z ε) (Set.Iio (k + 1))
      let mk := TauCeti.Probability.blockSigma (genObs z ε) (Set.Iio k)
      have hsub : Set.Iio k ⊆ Set.Iio (k + 1) := fun r hr ↦ Nat.lt_trans hr (Nat.lt_succ_self k)
      have hmono := TauCeti.Probability.blockSigma_mono (Z := genObs z ε) hsub
      have hih : ∀ j : Fin n, Measurable[m] (fun ω ↦ augmentedErrorIterate η z θStar ε k ω j) :=
        fun j ↦ ((@measurable_pi_iff _ (Fin n) (fun _ ↦ ℝ) mk _ _).mp ih j).mono hmono le_rfl
      have hZk : Measurable[m] (genObs z ε k) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := genObs z ε)
          (Set.mem_Iio.mpr (Nat.lt_succ_self k))
      have hzk_m : Measurable[m] (z k) := measurable_fst.comp hZk
      have hzk_coord : ∀ j : Fin n, Measurable[m] (fun ω ↦ z k ω j) := fun j ↦
        (@measurable_pi_iff _ (Fin n) (fun _ ↦ ℝ) m _ _).mp hzk_m j
      have hεk_m : Measurable[m] (ε k) := measurable_snd.comp hZk
      rw [(@measurable_pi_iff _ (Fin n) (fun _ ↦ ℝ) m _ _)]
      intro i
      have heq : (fun ω ↦ augmentedErrorIterate η z θStar ε (k + 1) ω i) =
          fun ω ↦ augmentedErrorIterate η z θStar ε k ω i -
            η * (∑ j : Fin n, z k ω j * augmentedErrorIterate η z θStar ε k ω j) * z k ω i +
              (η * ε k ω) * z k ω i := by
        ext ω
        simp only [augmentedErrorIterate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          rankOneStepMatrix_mulVec, dotProduct]
      change Measurable[m] (fun ω ↦ augmentedErrorIterate η z θStar ε (k + 1) ω i)
      rw [heq]
      have hdot : Measurable[m]
          (fun ω ↦ ∑ j : Fin n, z k ω j * augmentedErrorIterate η z θStar ε k ω j) :=
        Finset.measurable_sum Finset.univ fun j _ ↦ (hzk_coord j).mul (hih j)
      exact ((hih i).sub ((measurable_const.mul hdot).mul (hzk_coord i))).add
        ((measurable_const.mul hεk_m).mul (hzk_coord i))

private lemma measurable_augmentedErrorIterate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {z : ℕ → Ω → Fin n → ℝ} {ε : ℕ → Ω → ℝ}
    (hz : ∀ k, Measurable (z k)) (hε : ∀ k, Measurable (ε k))
    (η : ℝ) (θStar : Fin n → ℝ) (k : ℕ) :
    Measurable (augmentedErrorIterate η z θStar ε k) :=
  (measurable_augmentedErrorIterate_blockSigma η z θStar ε k).mono
    (TauCeti.Probability.blockSigma_le (Set.Iio k) fun m _ ↦ measurable_genObs hz hε m)
    le_rfl

private lemma measurable_trainSigma_augmentedErrorIterate {Ω : Type*} {n : ℕ}
    (η : ℝ) (z : ℕ → Ω → Fin n → ℝ) (θStar : Fin n → ℝ) (ε : ℕ → Ω → ℝ) (k : ℕ) :
    Measurable[MeasurableSpace.comap (fun ω m ↦ (z m ω, ε m ω)) inferInstance]
      (augmentedErrorIterate η z θStar ε k) := by
  refine (measurable_augmentedErrorIterate_blockSigma η z θStar ε k).mono ?_ le_rfl
  rw [TauCeti.Probability.blockSigma_le_iff]
  intro m _
  exact (measurable_pi_apply (X := fun _ ↦ (Fin n → ℝ) × ℝ) m).comp
    (Measurable.of_comap_le le_rfl)

private lemma indepFun_augmentedErrorIterate_obs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {z : ℕ → Ω → Fin n → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsFreshGeneralSGD P z ε σSq) (η : ℝ) (θStar : Fin n → ℝ) (k : ℕ) :
    IndepFun (augmentedErrorIterate η z θStar ε k) (fun ω ↦ (z k ω, ε k ω)) P := by
  have hind : ProbabilityTheory.Indep
      (TauCeti.Probability.blockSigma (genObs z ε) (Set.Iio k))
      (TauCeti.Probability.blockSigma (genObs z ε) {k}) P :=
    TauCeti.Probability.indep_blockSigma_of_disjoint h.indep_obs
      (measurable_genObs h.measurable_z h.measurable_ε)
      (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)
  rw [IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le hind
    (measurable_augmentedErrorIterate_blockSigma η z θStar ε k).comap_le
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := genObs z ε)
      (Set.mem_singleton k)).comap_le

private lemma memLp_two_mul_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {C : ℝ} (hf : Measurable f) (hfC : ∀ᵐ ω ∂P, ‖f ω‖ ≤ C)
    (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have hfm : AEStronglyMeasurable (fun ω ↦ f ω * g ω) P :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hfm]
  have hg2 : Integrable (fun ω ↦ g ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hf2 : ∀ᵐ ω ∂P, ‖f ω ^ 2‖ ≤ C ^ 2 := by
    filter_upwards [hfC] with ω hω
    simpa [Real.norm_eq_abs, sq_abs] using sq_le_sq' (by linarith [norm_nonneg (f ω)]) hω
  simpa [mul_pow] using hg2.bdd_mul (hf.pow_const 2).aestronglyMeasurable hf2

private lemma memLp_augmentedErrorIterate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {z : ℕ → Ω → Fin n → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsFreshGeneralSGD P z ε σSq) (η : ℝ) (θStar : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ augmentedErrorIterate η z θStar ε k ω i) 2 P := by
  induction k generalizing i with
  | zero =>
      simp only [augmentedErrorIterate_zero, Pi.neg_apply]
      exact memLp_const (-θStar i)
  | succ k ih =>
      obtain ⟨B, hB⟩ := h.bdd_z k
      have hz_coord : ∀ j : Fin n, Measurable (fun ω ↦ z k ω j) := fun j ↦
        (measurable_pi_iff.mp (h.measurable_z k)) j
      have hzbnd : ∀ j : Fin n, ∀ᵐ ω ∂P, ‖z k ω j‖ ≤ B := fun j ↦ by
        filter_upwards [hB] with ω hω
        simpa [Real.norm_eq_abs] using hω j
      have hterm1 : ∀ j : Fin n,
          MemLp (fun ω ↦ (η * (z k ω i * z k ω j)) *
            augmentedErrorIterate η z θStar ε k ω j) 2 P := fun j ↦ by
        have hcoef_m : Measurable (fun ω ↦ η * (z k ω i * z k ω j)) :=
          measurable_const.mul ((hz_coord i).mul (hz_coord j))
        have hcoef_b : ∀ᵐ ω ∂P, ‖η * (z k ω i * z k ω j)‖ ≤ |η| * (B * B) := by
          filter_upwards [hB] with ω hω
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hω i) (hω j) (abs_nonneg _) (le_trans (abs_nonneg _) (hω i)))
            (abs_nonneg _)
        exact memLp_two_mul_bdd hcoef_m hcoef_b (ih j)
      have hsum : MemLp (fun ω ↦ ∑ j : Fin n, (η * (z k ω i * z k ω j)) *
          augmentedErrorIterate η z θStar ε k ω j) 2 P :=
        memLp_finsetSum Finset.univ fun j _ ↦ hterm1 j
      have hnoise : MemLp (fun ω ↦ (η * z k ω i) * ε k ω) 2 P := by
        have hm : Measurable (fun ω ↦ η * z k ω i) := measurable_const.mul (hz_coord i)
        have hb : ∀ᵐ ω ∂P, ‖η * z k ω i‖ ≤ |η| * B := by
          filter_upwards [hB] with ω hω
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hω i) (abs_nonneg _)
        exact memLp_two_mul_bdd hm hb (h.memLp_ε k)
      have heq : (fun ω ↦ augmentedErrorIterate η z θStar ε (k + 1) ω i) =
          fun ω ↦ (augmentedErrorIterate η z θStar ε k ω i -
            ∑ j : Fin n, (η * (z k ω i * z k ω j)) *
              augmentedErrorIterate η z θStar ε k ω j) +
            (η * z k ω i) * ε k ω := by
        ext ω
        simp only [augmentedErrorIterate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          rankOneStepMatrix_mulVec, dotProduct]
        have : η * (∑ j : Fin n, z k ω j * augmentedErrorIterate η z θStar ε k ω j) *
            z k ω i = ∑ j : Fin n, (η * (z k ω i * z k ω j)) *
              augmentedErrorIterate η z θStar ε k ω j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [this]
        ring
      rw [heq]
      exact ((ih i).sub hsum).add hnoise

private lemma integral_z_fn_mul_noise_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {z : ℕ → Ω → Fin n → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsFreshGeneralSGD P z ε σSq) (k : ℕ)
    (φ : (Fin n → ℝ) → ℝ) (hφ : Measurable φ)
    (hφb : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖φ (z k ω)‖ ≤ C) :
    ∫ ω, φ (z k ω) * ε k ω ∂P = 0 := by
  obtain ⟨C, hC⟩ := hφb
  have hm : Measurable (fun ω ↦ φ (z k ω)) := hφ.comp (h.measurable_z k)
  have hint : Integrable (fun ω ↦ φ (z k ω) * ε k ω) P :=
    ((h.memLp_ε k).integrable one_le_two).bdd_mul hm.aestronglyMeasurable hC
  have hmz : MeasurableSpace.comap (z k) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    (h.measurable_z k).comap_le
  have hφm : StronglyMeasurable[MeasurableSpace.comap (z k) inferInstance]
      (fun ω ↦ φ (z k ω)) :=
    (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hce := condExp_mul_of_stronglyMeasurable_left hφm hint ((h.memLp_ε k).integrable one_le_two)
  have hce0 : P[fun ω ↦ φ (z k ω) * ε k ω |
      MeasurableSpace.comap (z k) inferInstance] =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [hce, h.condExp_ε k] with ω hω1 hω2
    have hω1' : P[fun ω ↦ φ (z k ω) * ε k ω |
        MeasurableSpace.comap (z k) inferInstance] ω =
        φ (z k ω) * (P[ε k | MeasurableSpace.comap (z k) inferInstance]) ω := hω1
    rw [hω1', hω2]
    simp
  rw [← integral_condExp hmz, integral_congr_ae hce0, integral_zero]

private lemma integral_z_fn_mul_noise_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {z : ℕ → Ω → Fin n → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsFreshGeneralSGD P z ε σSq) (k : ℕ)
    (φ : (Fin n → ℝ) → ℝ) (hφ : Measurable φ)
    (hφb : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖φ (z k ω)‖ ≤ C) :
    ∫ ω, φ (z k ω) * ε k ω ^ 2 ∂P = σSq * ∫ ω, φ (z k ω) ∂P := by
  obtain ⟨C, hC⟩ := hφb
  have hm : Measurable (fun ω ↦ φ (z k ω)) := hφ.comp (h.measurable_z k)
  have hε2 : Integrable (fun ω ↦ ε k ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (h.measurable_ε k).aestronglyMeasurable).mp (h.memLp_ε k)
  have hint : Integrable (fun ω ↦ φ (z k ω) * ε k ω ^ 2) P :=
    hε2.bdd_mul hm.aestronglyMeasurable hC
  have hmz : MeasurableSpace.comap (z k) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    (h.measurable_z k).comap_le
  have hφm : StronglyMeasurable[MeasurableSpace.comap (z k) inferInstance]
      (fun ω ↦ φ (z k ω)) :=
    (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hce := condExp_mul_of_stronglyMeasurable_left hφm hint hε2
  have hceσ : P[fun ω ↦ φ (z k ω) * ε k ω ^ 2 |
      MeasurableSpace.comap (z k) inferInstance] =ᵐ[P] fun ω ↦ σSq * φ (z k ω) := by
    filter_upwards [hce, h.condExp_ε_sq k] with ω hω1 hω2
    have hω1' : P[fun ω ↦ φ (z k ω) * ε k ω ^ 2 |
        MeasurableSpace.comap (z k) inferInstance] ω =
        φ (z k ω) * (P[fun ω ↦ ε k ω ^ 2 |
          MeasurableSpace.comap (z k) inferInstance]) ω := hω1
    rw [hω1', hω2]
    ring
  rw [← integral_condExp hmz, integral_congr_ae hceσ, integral_const_mul]

/-- Initial second-moment matrix `Q_0 = θ* θ*ᵀ` (`main.tex:2230-2231`). -/
theorem errorCovMatrix_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (η : ℝ) (z : ℕ → Ω → Fin n → ℝ)
    (θStar : Fin n → ℝ) (ε : ℕ → Ω → ℝ) :
    secondMomentMatrix P (augmentedErrorIterate η z θStar ε 0) =
      Matrix.of fun i j ↦ θStar i * θStar j := by
  ext i j
  simp [secondMomentMatrix_apply]

/-- General-dimension `n` exact matrix recursion (`main.tex:2229-2231`):
`Q_{k+1} = E[(I - η z_k z_kᵀ) Q_k (I - η z_k z_kᵀ)ᵀ] + (η² σSq) • E[z_k z_kᵀ]`. -/
theorem errorCovMatrix_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {z : ℕ → Ω → Fin n → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsFreshGeneralSGD P z ε σSq) (η : ℝ) (θStar : Fin n → ℝ) (k : ℕ) :
    let Qk := secondMomentMatrix P (augmentedErrorIterate η z θStar ε k)
    secondMomentMatrix P (augmentedErrorIterate η z θStar ε (k + 1)) =
      Matrix.of (fun i j ↦ ∫ ω, (rankOneStepMatrix η (z k ω) * Qk *
          (rankOneStepMatrix η (z k ω))ᵀ) i j ∂P) +
        (η ^ 2 * σSq) • secondMomentMatrix P (z k) := by
  intro Qk
  ext i j
  rw [secondMomentMatrix_apply, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, secondMomentMatrix_apply]
  obtain ⟨B, hB⟩ := h.bdd_z k
  let e := augmentedErrorIterate η z θStar ε k
  have he_L2 : ∀ r : Fin n, MemLp (fun ω ↦ e ω r) 2 P :=
    memLp_augmentedErrorIterate h η θStar k
  have he_m : Measurable e :=
    measurable_augmentedErrorIterate h.measurable_z h.measurable_ε η θStar k
  have hind := indepFun_augmentedErrorIterate_obs h η θStar k
  let M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun x ↦ rankOneStepMatrix η x
  have hM_m : ∀ r c : Fin n, Measurable (fun x : Fin n → ℝ ↦ M x r c) := fun r c ↦ by
    simp only [M, rankOneStepMatrix_apply]
    exact measurable_const.sub (measurable_const.mul
      ((measurable_pi_apply r).mul (measurable_pi_apply c)))
  have hM_b : ∀ r c : Fin n, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖M (z k ω) r c‖ ≤ C := fun r c ↦ by
    refine ⟨1 + |η| * (B * B), ?_⟩
    filter_upwards [hB] with ω hω
    rw [Real.norm_eq_abs]
    simp only [M, rankOneStepMatrix_apply]
    have h1 : |(if r = c then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |η * (z k ω r * z k ω c)| ≤ |η| * (B * B) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hω r) (hω c) (abs_nonneg _) (le_trans (abs_nonneg _) (hω r)))
        (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hz_b : ∀ r : Fin n, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖z k ω r‖ ≤ C := fun r ↦
    ⟨B, by filter_upwards [hB] with ω hω; simpa [Real.norm_eq_abs] using hω r⟩
  let termA : Fin n → Fin n → Ω → ℝ := fun r s ω ↦
    (M (z k ω) i r * M (z k ω) j s) * (e ω r * e ω s)
  let termB : Fin n → Ω → ℝ := fun r ω ↦
    (M (z k ω) i r * (η * z k ω j) * ε k ω) * e ω r
  let termC : Fin n → Ω → ℝ := fun s ω ↦
    (M (z k ω) j s * (η * z k ω i) * ε k ω) * e ω s
  let termN : Ω → ℝ := fun ω ↦ (η ^ 2 * (z k ω i * z k ω j)) * ε k ω ^ 2
  have hiA : ∀ r s : Fin n, Integrable (termA r s) P := fun r s ↦ by
    obtain ⟨C1, hC1⟩ := hM_b i r
    obtain ⟨C2, hC2⟩ := hM_b j s
    have hf_m : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ M p.1 i r * M p.1 j s) :=
      ((hM_m i r).comp measurable_fst).mul ((hM_m j s).comp measurable_fst)
    have hf_int : Integrable (fun ω ↦ M (z k ω) i r * M (z k ω) j s) P := by
      refine Integrable.of_bound
        (hf_m.comp ((h.measurable_z k).prodMk (h.measurable_ε k))).aestronglyMeasurable
        (C1 * C2) ?_
      filter_upwards [hC1, hC2] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (norm_nonneg _) h1)
    have hg_m : Measurable (fun v : Fin n → ℝ ↦ v r * v s) :=
      (measurable_pi_apply r).mul (measurable_pi_apply s)
    have hg_int : Integrable (fun ω ↦ e ω r * e ω s) P := (he_L2 r).integrable_mul (he_L2 s)
    exact (hind.symm.comp hf_m hg_m).integrable_mul hf_int hg_int
  have hiB : ∀ r : Fin n, Integrable (termB r) P := fun r ↦ by
    obtain ⟨C1, hC1⟩ := hM_b i r
    obtain ⟨C2, hC2⟩ := hz_b j
    have hφ_m : Measurable (fun x : Fin n → ℝ ↦ M x i r * (η * x j)) :=
      (hM_m i r).mul (measurable_const.mul (measurable_pi_apply j))
    have hf_m : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ M p.1 i r * (η * p.1 j) * p.2) :=
      (hφ_m.comp measurable_fst).mul measurable_snd
    have hb_prod : ∀ᵐ ω ∂P, ‖M (z k ω) i r * (η * z k ω j)‖ ≤ C1 * (|η| * C2) := by
      filter_upwards [hC1, hC2] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (norm_nonneg _) h1)
    have hf_int : Integrable (fun ω ↦ M (z k ω) i r * (η * z k ω j) * ε k ω) P :=
      ((h.memLp_ε k).integrable one_le_two).bdd_mul
        (hφ_m.comp (h.measurable_z k)).aestronglyMeasurable hb_prod
    have hg_m : Measurable (fun v : Fin n → ℝ ↦ v r) := measurable_pi_apply r
    exact (hind.symm.comp hf_m hg_m).integrable_mul hf_int ((he_L2 r).integrable one_le_two)
  have hiC : ∀ s : Fin n, Integrable (termC s) P := fun s ↦ by
    obtain ⟨C1, hC1⟩ := hM_b j s
    obtain ⟨C2, hC2⟩ := hz_b i
    have hφ_m : Measurable (fun x : Fin n → ℝ ↦ M x j s * (η * x i)) :=
      (hM_m j s).mul (measurable_const.mul (measurable_pi_apply i))
    have hf_m : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ M p.1 j s * (η * p.1 i) * p.2) :=
      (hφ_m.comp measurable_fst).mul measurable_snd
    have hb_prod : ∀ᵐ ω ∂P, ‖M (z k ω) j s * (η * z k ω i)‖ ≤ C1 * (|η| * C2) := by
      filter_upwards [hC1, hC2] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (norm_nonneg _) h1)
    have hf_int : Integrable (fun ω ↦ M (z k ω) j s * (η * z k ω i) * ε k ω) P :=
      ((h.memLp_ε k).integrable one_le_two).bdd_mul
        (hφ_m.comp (h.measurable_z k)).aestronglyMeasurable hb_prod
    have hg_m : Measurable (fun v : Fin n → ℝ ↦ v s) := measurable_pi_apply s
    exact (hind.symm.comp hf_m hg_m).integrable_mul hf_int ((he_L2 s).integrable one_le_two)
  have hiN : Integrable termN P := by
    have hε2 : Integrable (fun ω ↦ ε k ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (h.measurable_ε k).aestronglyMeasurable).mp (h.memLp_ε k)
    have hφ_m : Measurable (fun ω ↦ η ^ 2 * (z k ω i * z k ω j)) :=
      measurable_const.mul (((measurable_pi_apply i).comp (h.measurable_z k)).mul
        ((measurable_pi_apply j).comp (h.measurable_z k)))
    have hφ_b : ∀ᵐ ω ∂P, ‖η ^ 2 * (z k ω i * z k ω j)‖ ≤ η ^ 2 * (B * B) := by
      filter_upwards [hB] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg η)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hω i) (hω j) (abs_nonneg _) (le_trans (abs_nonneg _) (hω i)))
        (sq_nonneg η)
    exact hε2.bdd_mul hφ_m.aestronglyMeasurable hφ_b
  have hexp :
      (fun ω ↦ augmentedErrorIterate η z θStar ε (k + 1) ω i *
          augmentedErrorIterate η z θStar ε (k + 1) ω j) =
        fun ω ↦ ((∑ r : Fin n, ∑ s : Fin n, termA r s ω) +
          ((∑ r : Fin n, termB r ω) + (∑ s : Fin n, termC s ω))) + termN ω := by
    ext ω
    simp only [augmentedErrorIterate_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    have hM_eval : ∀ r c, rankOneStepMatrix η (z k ω) r c = M (z k ω) r c := fun _ _ ↦ rfl
    simp_rw [hM_eval]
    have hAB :
        (∑ r : Fin n, M (z k ω) i r * e ω r) * (∑ s : Fin n, M (z k ω) j s * e ω s) =
          ∑ r : Fin n, ∑ s : Fin n, termA r s ω := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [termA]; ring
    have hBsum :
        (∑ r : Fin n, M (z k ω) i r * e ω r) * (η * ε k ω * z k ω j) =
          ∑ r : Fin n, termB r ω := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [termB]; ring
    have hCsum :
        (η * ε k ω * z k ω i) * (∑ s : Fin n, M (z k ω) j s * e ω s) =
          ∑ s : Fin n, termC s ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [termC]; ring
    have hN : (η * ε k ω * z k ω i) * (η * ε k ω * z k ω j) = termN ω := by
      simp only [termN]; ring
    linarith
  have heA : ∀ r s : Fin n, ∫ ω, termA r s ω ∂P =
      (∫ ω, M (z k ω) i r * M (z k ω) j s ∂P) * Qk r s := fun r s ↦ by
    have hf_m : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ M p.1 i r * M p.1 j s) :=
      ((hM_m i r).comp measurable_fst).mul ((hM_m j s).comp measurable_fst)
    have hg_m : Measurable (fun v : Fin n → ℝ ↦ v r * v s) :=
      (measurable_pi_apply r).mul (measurable_pi_apply s)
    have hsp := (hind.symm.comp hf_m hg_m).integral_fun_mul_eq_mul_integral
      (hf_m.comp (measurable_genObs h.measurable_z h.measurable_ε k)).aestronglyMeasurable
      (hg_m.comp he_m).aestronglyMeasurable
    exact hsp
  have heB : ∀ r : Fin n, ∫ ω, termB r ω ∂P = 0 := fun r ↦ by
    have hφ_m : Measurable (fun x : Fin n → ℝ ↦ M x i r * (η * x j)) :=
      (hM_m i r).mul (measurable_const.mul (measurable_pi_apply j))
    have hf_m : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ M p.1 i r * (η * p.1 j) * p.2) :=
      (hφ_m.comp measurable_fst).mul measurable_snd
    have hg_m : Measurable (fun v : Fin n → ℝ ↦ v r) := measurable_pi_apply r
    have hsp := (hind.symm.comp hf_m hg_m).integral_fun_mul_eq_mul_integral
      (hf_m.comp (measurable_genObs h.measurable_z h.measurable_ε k)).aestronglyMeasurable
      (hg_m.comp he_m).aestronglyMeasurable
    dsimp only [Function.comp_def] at hsp
    have h0 : ∫ ω, M (z k ω) i r * (η * z k ω j) * ε k ω ∂P = 0 := by
      obtain ⟨C1, hC1⟩ := hM_b i r
      obtain ⟨C2, hC2⟩ := hz_b j
      refine integral_z_fn_mul_noise_eq_zero h k (fun x ↦ M x i r * (η * x j)) hφ_m
        ⟨C1 * (|η| * C2), ?_⟩
      filter_upwards [hC1, hC2] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (norm_nonneg _) h1)
    change (∫ ω, (fun p : (Fin n → ℝ) × ℝ ↦ M p.1 i r * (η * p.1 j) * p.2) (z k ω, ε k ω) *
        (fun v : Fin n → ℝ ↦ v r) (e ω) ∂P) = 0
    rw [hsp, h0, zero_mul]
  have heC : ∀ s : Fin n, ∫ ω, termC s ω ∂P = 0 := fun s ↦ by
    have hφ_m : Measurable (fun x : Fin n → ℝ ↦ M x j s * (η * x i)) :=
      (hM_m j s).mul (measurable_const.mul (measurable_pi_apply i))
    have hf_m : Measurable (fun p : (Fin n → ℝ) × ℝ ↦ M p.1 j s * (η * p.1 i) * p.2) :=
      (hφ_m.comp measurable_fst).mul measurable_snd
    have hg_m : Measurable (fun v : Fin n → ℝ ↦ v s) := measurable_pi_apply s
    have hsp := (hind.symm.comp hf_m hg_m).integral_fun_mul_eq_mul_integral
      (hf_m.comp (measurable_genObs h.measurable_z h.measurable_ε k)).aestronglyMeasurable
      (hg_m.comp he_m).aestronglyMeasurable
    dsimp only [Function.comp_def] at hsp
    have h0 : ∫ ω, M (z k ω) j s * (η * z k ω i) * ε k ω ∂P = 0 := by
      obtain ⟨C1, hC1⟩ := hM_b j s
      obtain ⟨C2, hC2⟩ := hz_b i
      refine integral_z_fn_mul_noise_eq_zero h k (fun x ↦ M x j s * (η * x i)) hφ_m
        ⟨C1 * (|η| * C2), ?_⟩
      filter_upwards [hC1, hC2] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (le_trans (norm_nonneg _) h1)
    change (∫ ω, (fun p : (Fin n → ℝ) × ℝ ↦ M p.1 j s * (η * p.1 i) * p.2) (z k ω, ε k ω) *
        (fun v : Fin n → ℝ ↦ v s) (e ω) ∂P) = 0
    rw [hsp, h0, zero_mul]
  have heN : ∫ ω, termN ω ∂P = η ^ 2 * σSq * ∫ ω, z k ω i * z k ω j ∂P := by
    have hφ_m : Measurable (fun x : Fin n → ℝ ↦ η ^ 2 * (x i * x j)) :=
      measurable_const.mul ((measurable_pi_apply i).mul (measurable_pi_apply j))
    have hφ_b : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖η ^ 2 * (z k ω i * z k ω j)‖ ≤ C := by
      refine ⟨η ^ 2 * (B * B), ?_⟩
      filter_upwards [hB] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg η)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hω i) (hω j) (abs_nonneg _) (le_trans (abs_nonneg _) (hω i)))
        (sq_nonneg η)
    have hsq := integral_z_fn_mul_noise_sq h k (fun x ↦ η ^ 2 * (x i * x j)) hφ_m hφ_b
    change ∫ ω, η ^ 2 * (z k ω i * z k ω j) * ε k ω ^ 2 ∂P = _ at hsq
    rw [hsq, integral_const_mul]
    ring
  have hint_A_row : ∀ r : Fin n, Integrable (fun ω ↦ ∑ s : Fin n, termA r s ω) P := fun r ↦
    integrable_finsetSum Finset.univ fun s _ ↦ hiA r s
  have hint_A : Integrable (fun ω ↦ ∑ r : Fin n, ∑ s : Fin n, termA r s ω) P :=
    integrable_finsetSum Finset.univ fun r _ ↦ hint_A_row r
  have hint_B : Integrable (fun ω ↦ ∑ r : Fin n, termB r ω) P :=
    integrable_finsetSum Finset.univ fun r _ ↦ hiB r
  have hint_C : Integrable (fun ω ↦ ∑ s : Fin n, termC s ω) P :=
    integrable_finsetSum Finset.univ fun s _ ↦ hiC s
  have hM_int : ∀ r s : Fin n, Integrable (fun ω ↦ M (z k ω) i r * Qk r s * M (z k ω) j s) P :=
    fun r s ↦ by
      obtain ⟨C1, hC1⟩ := hM_b i r
      obtain ⟨C2, hC2⟩ := hM_b j s
      have hm : Measurable (fun ω ↦ M (z k ω) i r * Qk r s * M (z k ω) j s) :=
        (((hM_m i r).comp (h.measurable_z k)).mul measurable_const).mul
          ((hM_m j s).comp (h.measurable_z k))
      refine Integrable.of_bound hm.aestronglyMeasurable (C1 * |Qk r s| * C2) ?_
      filter_upwards [hC1, hC2] with ω h1 h2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h1 le_rfl (abs_nonneg _) (le_trans (norm_nonneg _) h1))
        h2 (abs_nonneg _) (mul_nonneg (le_trans (norm_nonneg _) h1) (abs_nonneg _))
  have hQ_eq : ∫ ω, (M (z k ω) * Qk * (M (z k ω))ᵀ) i j ∂P =
      ∑ r : Fin n, ∑ s : Fin n, (∫ ω, M (z k ω) i r * M (z k ω) j s ∂P) * Qk r s := by
    have hfun : (fun ω ↦ (M (z k ω) * Qk * (M (z k ω))ᵀ) i j) =
        fun ω ↦ ∑ r : Fin n, ∑ s : Fin n, M (z k ω) i r * Qk r s * M (z k ω) j s := by
      ext ω
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfun, integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hM_int r s]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ hM_int r s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hmul : (fun ω ↦ M (z k ω) i r * Qk r s * M (z k ω) j s) =
        fun ω ↦ Qk r s * (M (z k ω) i r * M (z k ω) j s) := by ext ω; ring
    rw [hmul, integral_const_mul]
    ring
  rw [hexp, integral_add (f := fun ω ↦ (∑ r : Fin n, ∑ s : Fin n, termA r s ω) +
      ((∑ r : Fin n, termB r ω) + (∑ s : Fin n, termC s ω))) (g := termN)
      (hint_A.add (hint_B.add hint_C)) hiN,
    integral_add (f := fun ω ↦ ∑ r : Fin n, ∑ s : Fin n, termA r s ω)
      (g := fun ω ↦ (∑ r : Fin n, termB r ω) + (∑ s : Fin n, termC s ω))
      hint_A (hint_B.add hint_C),
    integral_add (f := fun ω ↦ ∑ r : Fin n, termB r ω) (g := fun ω ↦ ∑ s : Fin n, termC s ω)
      hint_B hint_C,
    integral_finsetSum _ fun r _ ↦ hint_A_row r,
    integral_finsetSum _ fun r _ ↦ hiB r, integral_finsetSum _ fun s _ ↦ hiC s]
  have hsumB0 : ∑ r : Fin n, ∫ ω, termB r ω ∂P = 0 :=
    Finset.sum_eq_zero fun r _ ↦ heB r
  have hsumC0 : ∑ s : Fin n, ∫ ω, termC s ω ∂P = 0 :=
    Finset.sum_eq_zero fun s _ ↦ heC s
  rw [hsumB0, hsumC0, add_zero, add_zero, heN]
  have hA_eq : ∑ r : Fin n, ∫ ω, ∑ s : Fin n, termA r s ω ∂P =
      ∑ r : Fin n, ∑ s : Fin n, (∫ ω, M (z k ω) i r * M (z k ω) j s ∂P) * Qk r s := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_finsetSum _ fun s _ ↦ hiA r s]
    exact Finset.sum_congr rfl fun s _ ↦ heA r s
  rw [hA_eq, ← hQ_eq]

/-- Exact rare-subgroup expected-risk trace identity (`main.tex:2234-2235`):
`(1/2) E[(zTestᵀ e_k)² | JTest = 1] = (1/2) tr(Q_k E[zTest zTestᵀ | JTest = 1])`. -/
theorem general_rareRisk_eq_half_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {z : ℕ → Ω → Fin n → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsFreshGeneralSGD P z ε σSq) (η : ℝ) (θStar : Fin n → ℝ) (k : ℕ)
    {zTest : Ω → Fin n → ℝ} {JTest : Ω → ℝ}
    (hzTest_m : Measurable zTest) (hJTest_m : Measurable JTest)
    (hJTest_pos : P {ω | JTest ω = 1} ≠ 0)
    (hzTest_bdd : ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ i : Fin n, |zTest ω i| ≤ B)
    (hindep : IndepFun (fun ω ↦ (zTest ω, JTest ω)) (fun ω m ↦ (z m ω, ε m ω)) P) :
    (1 / 2 : ℝ) * ∫ ω,
        (∑ i : Fin n, zTest ω i * augmentedErrorIterate η z θStar ε k ω i) ^ 2
        ∂(P[|{ω | JTest ω = 1}]) =
      (1 / 2 : ℝ) * (secondMomentMatrix P (augmentedErrorIterate η z θStar ε k) *
        secondMomentMatrix (P[|{ω | JTest ω = 1}]) zTest).trace := by
  let s : Set Ω := {ω | JTest ω = 1}
  have hs : MeasurableSet s := hJTest_m (measurableSet_singleton 1)
  let e := augmentedErrorIterate η z θStar ε k
  have he_L2 : ∀ i : Fin n, MemLp (fun ω ↦ e ω i) 2 P :=
    memLp_augmentedErrorIterate h η θStar k
  have he_train : Measurable[MeasurableSpace.comap (fun ω m ↦ (z m ω, ε m ω)) inferInstance] e :=
    measurable_trainSigma_augmentedErrorIterate η z θStar ε k
  obtain ⟨B, hB⟩ := hzTest_bdd
  have hs_pos : P s ≠ 0 := hJTest_pos
  have hcond_split : ∀ (i j : Fin n),
      Integrable (fun ω ↦ (zTest ω i * zTest ω j) * (e ω i * e ω j)) (P[|s]) ∧
      ∫ ω, (zTest ω i * zTest ω j) * (e ω i * e ω j) ∂(P[|s]) =
        (∫ ω, zTest ω i * zTest ω j ∂(P[|s])) * (∫ ω, e ω i * e ω j ∂P) := fun i j ↦ by
    let F : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ p.1 i * p.1 j
    have hF_m : Measurable F :=
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_fst)
    let f1 : Ω → ℝ := s.indicator (fun ω ↦ zTest ω i * zTest ω j)
    let G : Ω → ℝ := fun ω ↦ e ω i * e ω j
    have hf1_comap :
        Measurable[MeasurableSpace.comap (fun ω ↦ (zTest ω, JTest ω)) inferInstance] f1 := by
      have hpre : s = (fun ω ↦ (zTest ω, JTest ω)) ⁻¹' {p : (Fin n → ℝ) × ℝ | p.2 = 1} := by
        ext ω; simp [s]
      have hs' : MeasurableSet[
          MeasurableSpace.comap (fun ω ↦ (zTest ω, JTest ω)) inferInstance] s := by
        rw [hpre]
        exact measurableSet_preimage (Measurable.of_comap_le le_rfl)
          (measurable_snd (measurableSet_singleton 1))
      exact (hF_m.comp (Measurable.of_comap_le le_rfl)).indicator hs'
    have hGm :
        Measurable[MeasurableSpace.comap (fun ω m ↦ (z m ω, ε m ω)) inferInstance] G :=
      ((measurable_pi_apply i).comp he_train).mul ((measurable_pi_apply j).comp he_train)
    have hind' : IndepFun f1 G P := by
      rw [IndepFun_iff_Indep]
      exact ProbabilityTheory.indep_of_indep_of_le
        ((IndepFun_iff_Indep _ _ _).mp hindep) hf1_comap.comap_le hGm.comap_le
    have hf1_m : Measurable f1 :=
      (((measurable_pi_apply i).comp hzTest_m).mul
        ((measurable_pi_apply j).comp hzTest_m)).indicator hs
    have hf1_int : Integrable f1 P := by
      refine Integrable.of_bound hf1_m.aestronglyMeasurable (B * B) ?_
      filter_upwards [hB] with ω hω
      by_cases hωs : ω ∈ s
      · simp only [f1, Set.indicator_of_mem hωs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hω i) (hω j) (abs_nonneg _) (le_trans (abs_nonneg _) (hω i))
      · simp only [f1, Set.indicator_of_notMem hωs, norm_zero]
        exact mul_nonneg (le_trans (abs_nonneg _) (hω i)) (le_trans (abs_nonneg _) (hω i))
    have hG_int : Integrable G P := (he_L2 i).integrable_mul (he_L2 j)
    have hprod_int : Integrable (fun ω ↦ f1 ω * G ω) P := hind'.integrable_mul hf1_int hG_int
    have hprod_eq : (fun ω ↦ f1 ω * G ω) =
        s.indicator (fun ω ↦ (zTest ω i * zTest ω j) * (e ω i * e ω j)) := by
      ext ω
      by_cases hωs : ω ∈ s <;> simp [f1, G, hωs]
    have hcond_int : Integrable (fun ω ↦ (zTest ω i * zTest ω j) * (e ω i * e ω j)) (P[|s]) := by
      rw [ProbabilityTheory.cond]
      refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr hs_pos)
      change IntegrableOn (fun ω ↦ (zTest ω i * zTest ω j) * (e ω i * e ω j)) s P
      rw [← integrable_indicator_iff hs, ← hprod_eq]
      exact hprod_int
    have hcond_eq : ∀ g : Ω → ℝ, ∫ ω, g ω ∂(P[|s]) = (P.real s)⁻¹ * ∫ ω, s.indicator g ω ∂P :=
      fun g ↦ by
        rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
          smul_eq_mul, integral_indicator hs]
    have hint_prod : ∫ ω, f1 ω * G ω ∂P = (∫ ω, f1 ω ∂P) * (∫ ω, G ω ∂P) :=
      hind'.integral_fun_mul_eq_mul_integral hf1_m.aestronglyMeasurable hG_int.aestronglyMeasurable
    refine ⟨hcond_int, ?_⟩
    rw [hcond_eq (fun ω ↦ (zTest ω i * zTest ω j) * (e ω i * e ω j)),
      hcond_eq (fun ω ↦ zTest ω i * zTest ω j), ← hprod_eq]
    change (P.real s)⁻¹ * ∫ ω, f1 ω * G ω ∂P = _
    rw [hint_prod]
    ring
  have hsq_eq : (fun ω ↦ (∑ i : Fin n, zTest ω i * e ω i) ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (zTest ω i * zTest ω j) * (e ω i * e ω j) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsq_eq, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ (hcond_split i j).1]
  have hsum_eq :
      ∑ i : Fin n, ∫ ω, (∑ j : Fin n, (zTest ω i * zTest ω j) * (e ω i * e ω j)) ∂(P[|s]) =
        ∑ i : Fin n, ∑ j : Fin n,
          (∫ ω, zTest ω i * zTest ω j ∂(P[|s])) * (∫ ω, e ω i * e ω j ∂P) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hcond_split i j).1]
    exact Finset.sum_congr rfl fun j _ ↦ (hcond_split i j).2
  rw [hsum_eq]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, secondMomentMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun ω ↦ zTest ω j * zTest ω i) = fun ω ↦ zTest ω i * zTest ω j from
    funext fun ω ↦ mul_comm _ _]
  ring

/-- Four-cell probability-weighted sum `(1/2) q F(T,T) + (1/2)(1-q) F(T,F) + (1/2) q F(F,T) +
(1/2)(1-q) F(F,F)` for `I ~ Ber(1/2)`, `J ~ Ber(q)`, `I ⟂ J`. -/
noncomputable def fourCellWeightedSum {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (q : ℝ) (F : Bool × Bool → α) : α :=
  ((1 / 2 : ℝ) * q) • F (true, true) +
    ((1 / 2 : ℝ) * (1 - q)) • F (true, false) +
    ((1 / 2 : ℝ) * q) • F (false, true) +
    ((1 / 2 : ℝ) * (1 - q)) • F (false, false)

lemma fourCellWeightedSum_def {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (q : ℝ) (F : Bool × Bool → α) :
    fourCellWeightedSum q F =
      ((1 / 2 : ℝ) * q) • F (true, true) +
        ((1 / 2 : ℝ) * (1 - q)) • F (true, false) +
        ((1 / 2 : ℝ) * q) • F (false, true) +
        ((1 / 2 : ℝ) * (1 - q)) • F (false, false) := by rfl

/-- Evaluation of a 4-cell map `zCell : Bool × Bool → α` on `{0, 1} × {0, 1} ⊂ ℝ × ℝ`. -/
noncomputable def binaryCellCoord {α : Type*} (zCell : Bool × Bool → α) (x y : ℝ) : α :=
  if x = 1 then (if y = 1 then zCell (true, true) else zCell (true, false))
  else (if y = 1 then zCell (false, true) else zCell (false, false))

lemma binaryCellCoord_def {α : Type*} (zCell : Bool × Bool → α) (x y : ℝ) :
    binaryCellCoord zCell x y =
      if x = 1 then (if y = 1 then zCell (true, true) else zCell (true, false))
      else (if y = 1 then zCell (false, true) else zCell (false, false)) := by rfl

@[simp]
lemma binaryCellCoord_one_one {α : Type*} (zCell : Bool × Bool → α) :
    binaryCellCoord zCell 1 1 = zCell (true, true) := by simp [binaryCellCoord]

@[simp]
lemma binaryCellCoord_one_zero {α : Type*} (zCell : Bool × Bool → α) :
    binaryCellCoord zCell 1 0 = zCell (true, false) := by simp [binaryCellCoord]

@[simp]
lemma binaryCellCoord_zero_one {α : Type*} (zCell : Bool × Bool → α) :
    binaryCellCoord zCell 0 1 = zCell (false, true) := by simp [binaryCellCoord]

@[simp]
lemma binaryCellCoord_zero_zero {α : Type*} (zCell : Bool × Bool → α) :
    binaryCellCoord zCell 0 0 = zCell (false, false) := by simp [binaryCellCoord]

private lemma integral_binaryCell_fn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {I J : Ω → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hI : HasLaw I (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) P)
    (hJ : HasLaw J (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq0, hq1⟩) P)
    (hind : IndepFun I J P) (g : Bool × Bool → ℝ) :
    ∫ ω, binaryCellCoord g (I ω) (J ω) ∂P = fourCellWeightedSum q g := by
  let μI := bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩
  let μJ := bernoulliMeasure (1 : ℝ) 0 ⟨q, hq0, hq1⟩
  have : IsProbabilityMeasure P := ⟨by
    have hmem := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hI.map_eq
    rw [Measure.map_apply_of_aemeasurable hI.aemeasurable MeasurableSet.univ,
      Set.preimage_univ] at hmem
    rw [hmem]
    exact measure_univ⟩
  have hlaw : HasLaw (fun ω ↦ (I ω, J ω)) (μI.prod μJ) P := hind.hasLaw_prod hI hJ
  let F : ℝ × ℝ → ℝ := fun p ↦ binaryCellCoord g p.1 p.2
  have hF : Measurable F := by
    change Measurable (fun p : ℝ × ℝ ↦
      if p.1 = 1 then (if p.2 = 1 then g (true, true) else g (true, false))
      else (if p.2 = 1 then g (false, true) else g (false, false)))
    refine Measurable.ite (measurable_fst (measurableSet_singleton 1))
      (Measurable.ite (measurable_snd (measurableSet_singleton 1))
        measurable_const measurable_const)
      (Measurable.ite (measurable_snd (measurableSet_singleton 1))
        measurable_const measurable_const)
  have hint : Integrable F (μI.prod μJ) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    exact ⟨Filter.Eventually.of_forall fun _ ↦ integrable_bernoulliMeasure _ _ _ _,
      integrable_bernoulliMeasure _ _ _ _⟩
  have hcomp := hlaw.integral_comp hF.aestronglyMeasurable
  dsimp [Function.comp_def] at hcomp
  rw [show (fun ω ↦ binaryCellCoord g (I ω) (J ω)) = fun ω ↦ F (I ω, J ω) from rfl, hcomp,
    integral_prod F hint]
  rw [show (fun x : ℝ ↦ ∫ y : ℝ, F (x, y) ∂μJ) =
      fun x ↦ q * F (x, 1) + (1 - q) * F (x, 0) from funext fun x ↦ by
        rw [integral_bernoulliMeasure]; simp [smul_eq_mul]]
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul, F, binaryCellCoord_one_one,
    binaryCellCoord_one_zero, binaryCellCoord_zero_one, binaryCellCoord_zero_zero,
    fourCellWeightedSum_def]
  norm_num
  ring

/-- Four-cell specialization of the expected second-moment step operator
`E_z[(I - η z zᵀ) Q (I - η z zᵀ)ᵀ]`. -/
theorem fourCell_step_operator_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (zCell : Bool × Bool → Fin n → ℝ) {I J : Ω → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hI : HasLaw I (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) P)
    (hJ : HasLaw J (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq0, hq1⟩) P)
    (hind : IndepFun I J P) (η : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    let z : Ω → Fin n → ℝ := fun ω ↦ binaryCellCoord zCell (I ω) (J ω)
    Matrix.of (fun i j ↦
        ∫ ω, (rankOneStepMatrix η (z ω) * Q * (rankOneStepMatrix η (z ω))ᵀ) i j ∂P) =
      fourCellWeightedSum q
        (fun c ↦ rankOneStepMatrix η (zCell c) * Q * (rankOneStepMatrix η (zCell c))ᵀ) := by
  intro z
  ext i j
  let g : Bool × Bool → ℝ := fun c ↦
    (rankOneStepMatrix η (zCell c) * Q * (rankOneStepMatrix η (zCell c))ᵀ) i j
  have heq : (fun ω ↦ (rankOneStepMatrix η (z ω) * Q * (rankOneStepMatrix η (z ω))ᵀ) i j) =
      fun ω ↦ binaryCellCoord g (I ω) (J ω) := by
    ext ω
    simp only [z, g, binaryCellCoord]
    split_ifs <;> rfl
  rw [Matrix.of_apply, heq, integral_binaryCell_fn P hq0 hq1 hI hJ hind g]
  simp [fourCellWeightedSum_def, g]

/-- Four-cell specialization of `E_z[z zᵀ]`. -/
theorem fourCell_secondMoment_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (zCell : Bool × Bool → Fin n → ℝ) {I J : Ω → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hI : HasLaw I (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) P)
    (hJ : HasLaw J (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq0, hq1⟩) P)
    (hind : IndepFun I J P) :
    secondMomentMatrix P (fun ω ↦ binaryCellCoord zCell (I ω) (J ω)) =
      fourCellWeightedSum q (fun c ↦ Matrix.of fun i j ↦ zCell c i * zCell c j) := by
  ext i j
  let g : Bool × Bool → ℝ := fun c ↦ zCell c i * zCell c j
  have heq : (fun ω ↦ binaryCellCoord zCell (I ω) (J ω) i * binaryCellCoord zCell (I ω) (J ω) j) =
      fun ω ↦ binaryCellCoord g (I ω) (J ω) := by
    ext ω
    simp only [g, binaryCellCoord]
    split_ifs <;> rfl
  rw [secondMomentMatrix_apply, heq, integral_binaryCell_fn P hq0 hq1 hI hJ hind g]
  simp [fourCellWeightedSum_def, g]

/-- Four-cell rare-subgroup second moment `E[z zᵀ | J = 1]` (`main.tex:2235`). -/
theorem fourCell_cond_rare_secondMoment_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (zCell : Bool × Bool → Fin n → ℝ)
    {I J : Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hIm : Measurable I) (hJm : Measurable J)
    (hI : HasLaw I (bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num, by norm_num⟩) P)
    (hJ : HasLaw J (bernoulliMeasure (1 : ℝ) 0 ⟨q, hq0.le, hq1.le⟩) P)
    (hind : IndepFun I J P) :
    secondMomentMatrix (P[|{ω | J ω = 1}]) (fun ω ↦ binaryCellCoord zCell (I ω) (J ω)) =
      (1 / 2 : ℝ) • Matrix.of (fun i j ↦ zCell (true, true) i * zCell (true, true) j) +
        (1 / 2 : ℝ) • Matrix.of (fun i j ↦ zCell (false, true) i * zCell (false, true) j) := by
  obtain ⟨hILaw, hJae⟩ := hasLaw_cond_JTest_eq_one P hq0 hq1 hIm hJm hI hJ hind
  ext i j
  let φ : ℝ → ℝ := fun x ↦
    if x = 1 then zCell (true, true) i * zCell (true, true) j
    else zCell (false, true) i * zCell (false, true) j
  have hae : (fun ω ↦ binaryCellCoord zCell (I ω) (J ω) i *
      binaryCellCoord zCell (I ω) (J ω) j) =ᵐ[P[|{ω | J ω = 1}]] fun ω ↦ φ (I ω) := by
    filter_upwards [hJae] with ω hω
    simp only [binaryCellCoord, φ, hω, ↓reduceIte]
    split_ifs <;> rfl
  have hφ_m : Measurable φ :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  have hcomp := hILaw.integral_comp hφ_m.aestronglyMeasurable
  dsimp [Function.comp_def] at hcomp
  rw [secondMomentMatrix_apply, integral_congr_ae hae, hcomp, integral_bernoulliMeasure]
  simp only [smul_eq_mul, φ, ↓reduceIte, zero_ne_one, Matrix.add_apply,
    Matrix.smul_apply, Matrix.of_apply]
  norm_num

end GeneralMatrixRecursion

end Papers.arxiv_2610_16845
