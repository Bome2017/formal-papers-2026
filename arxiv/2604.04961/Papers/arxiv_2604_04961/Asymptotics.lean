module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Vallarino, "Identification and
   Inference in Nonlinear Dynamic Network Models", arXiv:2604.04961 (v1),
   https://arxiv.org/abs/2604.04961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateMartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.Ergodic.StationaryProcess
public import Papers.arxiv_2604_04961.Defs

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Topology.Instances.Matrix

/-!
# Nonlinear Dynamic Network Models: Ergodic Laws of Large Numbers and Martingale CLT

Asymptotic foundations for Sections 5--7 of Diego Vallarino, *"Identification and Inference in
Nonlinear Dynamic Network Models"* (`arXiv:2604.04961v1`), derived from the dynamic network DGP
`z_{t+1} = [(1 - δ) I + A₀ D_f] z_t + ε_t`:
- `popMoment_eq_zero_of_dgp`: population moment restriction `popMoment δ D_f Γ₀ Γ₁ A₀ = 0`.
- `ae_tendsto_sampleCov_of_ergodic`, `ae_tendsto_sampleLagCov_of_ergodic`,
  `tendsto_measureReal_sampleCov_of_ergodic`, `tendsto_measureReal_sampleLagCov_of_ergodic`,
  `tendsto_measureReal_sampleMoment_of_ergodic`, `tendsto_measureReal_deviationMatrix_of_ergodic`,
  `ae_tendsto_sSup_gmmObjective_sub_popGmmObjective`,
  `tendsto_measureReal_sSup_gmmObjective_sub_popGmmObjective`: ergodic & uniform GMM LLNs.
- `momentVec_eq_vec_vecMulVec_of_dgp`, `tendstoInDistribution_sqrt_sampleMoment_of_dgp`:
  martingale difference CLT `√T vec(M̂(A₀)) →ᵈ N(0, Γ₀ ⊗ₖ Ω)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Papers.arxiv_2604_04961

/-! ### Private Helpers -/

section Helpers

private lemma indepFun_of_measurable_of_indep {Ω₀ E F : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω₀}
    {m₁ m₂ : MeasurableSpace Ω₀} (hind : Indep m₁ m₂ P)
    {X : Ω₀ → E} {Y : Ω₀ → F} (hX : Measurable[m₁] X) (hY : Measurable[m₂] Y) : X ⟂ᵢ[P] Y := by
  rw [Indep_iff] at hind; rw [IndepFun_iff]
  exact fun t1 t2 ht1 ht2 ↦
    hind t1 t2 (measurable_iff_comap_le.mp hX _ ht1) (measurable_iff_comap_le.mp hY _ ht2)

private lemma sampleCov_apply_eq_range {n : Type*} (z : ℕ → n → ℝ) (T : ℕ) (i j : n) :
    sampleCov z T i j = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, z t i * z t j := by
  rw [sampleCov_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun t ↦ Matrix.vecMulVec (z t) (z t) i j)]
  simp only [Matrix.vecMulVec_apply]

private lemma sampleLagCov_apply_eq_range {n : Type*} (z : ℕ → n → ℝ) (T : ℕ) (i j : n) :
    sampleLagCov z T i j = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, z (t + 1) i * z t j := by
  rw [sampleLagCov_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun t ↦ Matrix.vecMulVec (z (t + 1)) (z t) i j)]
  simp only [Matrix.vecMulVec_apply]

private lemma aemeasurable_cesaro_outer {n Ω₀ : Type*} [Finite n] [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {u v : ℕ → Ω₀ → n → ℝ}
    (hu : ∀ t, AEMeasurable (u t) P) (hv : ∀ t, AEMeasurable (v t) P) (T : ℕ) :
    AEMeasurable (fun ω ↦ (T : ℝ)⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (u t.val ω) (v t.val ω)) P := by
  refine aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ ?_
  have hfun : (fun ω ↦ ((T : ℝ)⁻¹ • ∑ t : Fin T, Matrix.vecMulVec (u t.val ω) (v t.val ω)) i j) =
      fun ω ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, u t ω i * v t ω j := funext fun ω ↦ by
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun t ↦ Matrix.vecMulVec (u t ω) (v t ω) i j)]
    simp only [Matrix.vecMulVec_apply]
  rw [hfun]
  exact aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun t _ ↦
    ((measurable_pi_apply i).comp_aemeasurable (hu t)).mul
      ((measurable_pi_apply j).comp_aemeasurable (hv t)))

private lemma aemeasurable_sampleCov {n Ω₀ : Type*} [Finite n] [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {z : ℕ → Ω₀ → n → ℝ} (hz : ∀ t, AEMeasurable (z t) P) (T : ℕ) :
    AEMeasurable (fun ω ↦ sampleCov (fun t ↦ z t ω) T) P := aemeasurable_cesaro_outer hz hz T

private lemma aemeasurable_sampleLagCov {n Ω₀ : Type*} [Finite n] [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {z : ℕ → Ω₀ → n → ℝ} (hz : ∀ t, AEMeasurable (z t) P) (T : ℕ) :
    AEMeasurable (fun ω ↦ sampleLagCov (fun t ↦ z t ω) T) P :=
  aemeasurable_cesaro_outer (fun t ↦ hz (t + 1)) hz T

private lemma abs_entry_le_frobenius {n : Type*} [Fintype n] (X : Matrix n n ℝ) (i j : n) :
    |X i j| ≤ ‖X‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg X)
  rw [Matrix.frobenius_norm_sq_eq_sum_sq, sq_abs]
  exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (X i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (X i' j'))
      (Finset.mem_univ i))

private lemma memLp_coord_of_stationary {n Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {z : ℕ → Ω₀ → n → ℝ} (hz : IsStationaryProcess z P)
    (hz0 : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) (t : ℕ) (i : n) : MemLp (fun ω ↦ z t ω i) 2 P :=
  ((hz.comp_measurable (measurable_pi_apply i)).memLp_iff t 2).mpr (hz0 i)

private lemma norm_toLp_vec_eq_frob {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    ‖WithLp.toLp 2 X.vec‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_sq_eq_sum_sq, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [Real.norm_eq_abs, sq_abs]

private lemma tendsto_measureReal_frob_ge_of_tendsto_ae {n Ω₀ : Type*} [Fintype n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : ℕ → Ω₀ → Matrix n n ℝ} {C : Matrix n n ℝ}
    (hX : ∀ T, AEMeasurable (X T) P) (hae : ∀ᵐ ω ∂P, Tendsto (fun T ↦ X T ω) atTop (𝓝 C))
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun T ↦ P.real {ω | ε ≤ ‖X T ω - C‖}) atTop (𝓝 0) := by
  let φ : Matrix n n ℝ → EuclideanSpace ℝ (n × n) := fun M ↦ WithLp.toLp 2 M.vec
  have hφ_cont : Continuous φ := (EuclideanSpace.equiv (n × n) ℝ).symm.continuous.comp
    (continuous_pi fun p ↦ continuous_apply_apply p.2 p.1)
  refine (tendsto_measureReal_dist_ge_of_tendsto_ae
    (fun T ↦ hφ_cont.measurable.comp_aemeasurable (hX T))
    (hae.mono fun _ hω ↦ (hφ_cont.tendsto C).comp hω) hε).congr fun T ↦ ?_
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, dist_eq_norm]
  exact Iff.of_eq (congrArg (ε ≤ ·) (norm_toLp_vec_eq_frob (X T ω - C)))

private lemma abs_weightedVecNormSq_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix (n × n) (n × n) ℝ) (X Y : Matrix n n ℝ) :
    |weightedVecNormSq W X - weightedVecNormSq W Y| ≤ ‖W‖ * ‖X - Y‖ * (‖X‖ + ‖Y‖) := by
  let x : EuclideanSpace ℝ (n × n) := WithLp.toLp 2 X.vec
  let y : EuclideanSpace ℝ (n × n) := WithLp.toLp 2 Y.vec
  let T : EuclideanSpace ℝ (n × n) →ₗ[ℝ] EuclideanSpace ℝ (n × n) := Matrix.toEuclideanLin W
  have hinner (M : Matrix n n ℝ) :
      weightedVecNormSq W M = ⟪WithLp.toLp 2 M.vec, T (WithLp.toLp 2 M.vec)⟫ := by
    rw [weightedVecNormSq_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]; rfl
  have hdecomp : weightedVecNormSq W X - weightedVecNormSq W Y = ⟪x - y, T x⟫ + ⟪y, T (x - y)⟫ := by
    rw [hinner X, hinner Y, inner_sub_left, map_sub, inner_sub_right]; dsimp only [x, y, T]; ring
  rw [hdecomp]
  calc |⟪x - y, T x⟫ + ⟪y, T (x - y)⟫| ≤ |⟪x - y, T x⟫| + |⟪y, T (x - y)⟫| := abs_add_le _ _
    _ ≤ ‖x - y‖ * ‖T x‖ + ‖y‖ * ‖T (x - y)‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖x - y‖ * (‖W‖ * ‖x‖) + ‖y‖ * (‖W‖ * ‖x - y‖) := add_le_add
        (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_frobenius_mul W x)
          (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_frobenius_mul W (x - y))
          (norm_nonneg _))
    _ = ‖W‖ * ‖X - Y‖ * (‖X‖ + ‖Y‖) := by
        have hxy : ‖x - y‖ = ‖X - Y‖ := norm_toLp_vec_eq_frob (X - Y)
        rw [norm_toLp_vec_eq_frob X, norm_toLp_vec_eq_frob Y, hxy]; ring

private lemma uniform_sSup_gmmObjective_bound {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f Γ₀ Γ₁ : Matrix n n ℝ) (W : Matrix (n × n) (n × n) ℝ)
    {𝒜 : Set (Matrix n n ℝ)} (h𝒜 : Bornology.IsBounded 𝒜) :
    ∃ C : ℝ, 0 < C ∧ ∀ Γ₀_hat Γ₁_hat : Matrix n n ℝ,
      sSup ((fun A ↦ |gmmObjective δ D_f Γ₀_hat Γ₁_hat W A -
        popGmmObjective δ D_f Γ₀ Γ₁ W A|) '' 𝒜) ≤
        C * (‖Γ₀_hat - Γ₀‖ + ‖Γ₁_hat - Γ₁‖ + (‖Γ₀_hat - Γ₀‖ + ‖Γ₁_hat - Γ₁‖) ^ 2) := by
  obtain ⟨R₀, hR₀⟩ := h𝒜.exists_norm_le
  let R : ℝ := max R₀ 0
  let K₁ : ℝ := max (|1 - δ| * ‖(1 : Matrix n n ℝ)‖ + R * ‖D_f‖) 1
  have hK₁_ge1 : 1 ≤ K₁ := le_max_right _ _
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le hK₁_ge1
  let K₂ : ℝ := ‖Γ₁‖ + K₁ * ‖Γ₀‖
  have hK₂_nn : 0 ≤ K₂ := by positivity
  let C : ℝ := ‖W‖ * K₁ * (K₁ + 2 * K₂) + 1
  refine ⟨C, by positivity, fun Γ₀_hat Γ₁_hat ↦ ?_⟩
  let d : ℝ := ‖Γ₀_hat - Γ₀‖ + ‖Γ₁_hat - Γ₁‖
  have hd_nn : 0 ≤ d := by positivity
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.image_empty, Real.sSup_empty]; positivity
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨A, hA, rfl⟩; dsimp only
    have hB_norm : ‖effectiveOperator δ D_f A‖ ≤ K₁ := by
      rw [effectiveOperator_def]
      calc ‖(1 - δ) • (1 : Matrix n n ℝ) + A * D_f‖
          ≤ |1 - δ| * ‖(1 : Matrix n n ℝ)‖ + ‖A‖ * ‖D_f‖ := (norm_add_le _ _).trans (by
              rw [norm_smul,
                Real.norm_eq_abs]; exact add_le_add_right (Matrix.frobenius_norm_mul A D_f) _)
        _ ≤ K₁ := (add_le_add_right (mul_le_mul_of_nonneg_right
            ((hR₀ A hA).trans (le_max_left _ _)) (norm_nonneg D_f)) _).trans (le_max_left _ _)
    have hXY_norm : ‖sampleMoment δ D_f Γ₀_hat Γ₁_hat A - popMoment δ D_f Γ₀ Γ₁ A‖ ≤ K₁ * d := by
      rw [sampleMoment_def, popMoment_def, sub_sub_sub_comm, ← Matrix.mul_sub]
      calc ‖(Γ₁_hat - Γ₁) - effectiveOperator δ D_f A * (Γ₀_hat - Γ₀)‖
          ≤ ‖Γ₁_hat - Γ₁‖ + ‖effectiveOperator δ D_f A‖ * ‖Γ₀_hat - Γ₀‖ :=
            (norm_sub_le _ _).trans (add_le_add_right (Matrix.frobenius_norm_mul _ _) _)
        _ ≤ K₁ * ‖Γ₁_hat - Γ₁‖ + K₁ * ‖Γ₀_hat - Γ₀‖ := add_le_add
            (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK₁_ge1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg _))
        _ = K₁ * d := by dsimp only [d]; ring
    have hY_norm : ‖popMoment δ D_f Γ₀ Γ₁ A‖ ≤ K₂ := by
      rw [popMoment_def]
      exact ((norm_sub_le _ _).trans (add_le_add_right (Matrix.frobenius_norm_mul _ _) _)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg Γ₀)) _)
    have hX_norm : ‖sampleMoment δ D_f Γ₀_hat Γ₁_hat A‖ ≤ K₁ * d + K₂ := by
      have htri := norm_add_le (sampleMoment δ D_f Γ₀_hat Γ₁_hat A - popMoment δ D_f Γ₀ Γ₁ A)
        (popMoment δ D_f Γ₀ Γ₁ A)
      rw [sub_add_cancel] at htri; linarith
    have h1 : |weightedVecNormSq W (sampleMoment δ D_f Γ₀_hat Γ₁_hat A) -
        weightedVecNormSq W (popMoment δ D_f Γ₀ Γ₁ A)| ≤ ‖W‖ * (K₁ * d) * (K₁ * d + 2 * K₂) :=
      (abs_weightedVecNormSq_sub_le W _ _).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hXY_norm (norm_nonneg W)) (by linarith)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg W) (mul_nonneg hK₁_pos.le hd_nn)))
    have hc1 : ‖W‖ * K₁ ^ 2 ≤ C := by
      have : 0 ≤ ‖W‖ * K₁ * (2 * K₂) := by positivity
      dsimp only [C]; nlinarith [sq K₁]
    have hc2 : ‖W‖ * K₁ * (2 * K₂) ≤ C := by
      have : 0 ≤ ‖W‖ * K₁ ^ 2 := by positivity
      dsimp only [C]; nlinarith [sq K₁]
    rw [gmmObjective_def, popGmmObjective_def]; nlinarith [sq_nonneg d]

end Helpers

/-! ### 1. Population Moment Restriction from the DGP -/

section PopulationMoment

/-- **Population moment restriction**: `M(A₀) = Γ₁ - [(1 - δ) I + A₀ D_f] Γ₀ = 0` under the DGP. -/
theorem popMoment_eq_zero_of_dgp {n Ω₀ : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {δ : ℝ} {D_f A₀ : Matrix n n ℝ} {z ε : ℕ → Ω₀ → n → ℝ}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω₀›}
    (hz_dgp : ∀ t ω, z (t + 1) ω = effectiveOperator δ D_f A₀ *ᵥ z t ω + ε t ω)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) (hε_memLp0 : ∀ i, MemLp (fun ω ↦ ε 0 ω i) 2 P)
    (hε_indep0 : Indep (ℱ 0) (MeasurableSpace.comap (ε 0) inferInstance) P)
    (hz0_meas : StronglyMeasurable[ℱ 0] (z 0)) (hε0_mean : ∀ i, ∫ ω, ε 0 ω i ∂P = 0) :
    popMoment δ D_f (Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P)
      (Matrix.of fun i j ↦ ∫ ω, z 1 ω i * z 0 ω j ∂P) A₀ = 0 := by
  let B : Matrix n n ℝ := effectiveOperator δ D_f A₀
  rw [popMoment_def, sub_eq_zero]; ext i j; rw [Matrix.of_apply, Matrix.mul_apply]
  have hind_ij : (fun ω ↦ z 0 ω j) ⟂ᵢ[P] (fun ω ↦ ε 0 ω i) :=
    indepFun_of_measurable_of_indep hε_indep0
      ((continuous_apply j).comp_stronglyMeasurable hz0_meas).measurable
      ((measurable_pi_apply i).comp (comap_measurable (ε 0)))
  have hint_prod (k : n) : Integrable (fun ω ↦ B i k * (z 0 ω k * z 0 ω j)) P :=
    ((hz_memLp k).integrable_mul (hz_memLp j)).const_mul (B i k)
  have hdecomp : (fun ω ↦ z 1 ω i * z 0 ω j) =
      fun ω ↦ (∑ k : n, B i k * (z 0 ω k * z 0 ω j)) + ε 0 ω i * z 0 ω j := by
    ext ω; rw [hz_dgp 0 ω]
    simp only [B, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, add_mul]
    exact congrArg (· + ε 0 ω i * z 0 ω j) (Finset.sum_congr rfl fun k _ ↦ by ring)
  have heps_zero : ∫ ω, ε 0 ω i * z 0 ω j ∂P = 0 := by
    have hcomm : (fun ω ↦ ε 0 ω i * z 0 ω j) = fun ω ↦ z 0 ω j * ε 0 ω i := funext fun ω ↦ by ring
    rw [hcomm, hind_ij.integral_fun_mul_eq_mul_integral
      (hz_memLp j).aestronglyMeasurable (hε_memLp0 i).aestronglyMeasurable, hε0_mean i, mul_zero]
  have hint_sum := integral_add (integrable_finsetSum Finset.univ fun k _ ↦ hint_prod k)
    ((hε_memLp0 i).integrable_mul (hz_memLp j))
  simp only [Pi.mul_apply] at hint_sum
  rw [hdecomp, hint_sum, heps_zero, add_zero, integral_finsetSum Finset.univ fun k _ ↦ hint_prod k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]; simp only [B, Matrix.of_apply]

end PopulationMoment

/-! ### 2. Ergodic Sample Covariance and Moment Laws of Large Numbers -/

section ErgodicLLN

/-- **Almost-sure convergence of the sample covariance matrix**: `Γ̂₀(T) → Γ₀` almost surely. -/
theorem ae_tendsto_sampleCov_of_ergodic {n Ω₀ : Type*} [Finite n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {z : ℕ → Ω₀ → n → ℝ} (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun T ↦ sampleCov (fun t ↦ z t ω) T) atTop
      (𝓝 (Matrix.of fun i j ↦ ∫ ω', z 0 ω' i * z 0 ω' j ∂P)) := by
  have hentry (p : n × n) : ∀ᵐ ω ∂P,
      Tendsto (fun T ↦ sampleCov (fun t ↦ z t ω) T p.1 p.2) atTop
        (𝓝 (∫ ω', z 0 ω' p.1 * z 0 ω' p.2 ∂P)) := by
    filter_upwards [hz_erg.ae_tendsto_cesaro_integral (f := fun x : n → ℝ ↦ x p.1 * x p.2)
      ((measurable_pi_apply p.1).mul (measurable_pi_apply p.2))
      ((hz_memLp p.1).integrable_mul (hz_memLp p.2))] with ω hω
    simpa only [sampleCov_apply_eq_range] using hω
  filter_upwards [eventually_all.mpr hentry] with ω hω
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hω (i, j)

/-- **Almost-sure convergence of the sample lag-1 autocovariance**: `Γ̂₁(T) → Γ₁` a.s. -/
theorem ae_tendsto_sampleLagCov_of_ergodic {n Ω₀ : Type*} [Finite n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {z : ℕ → Ω₀ → n → ℝ} (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun T ↦ sampleLagCov (fun t ↦ z t ω) T) atTop
      (𝓝 (Matrix.of fun i j ↦ ∫ ω', z 1 ω' i * z 0 ω' j ∂P)) := by
  let Φ : (ℕ → (n → ℝ)) → (n → ℝ) × (n → ℝ) := fun x ↦ (x 0, x 1)
  let W : ℕ → Ω₀ → (n → ℝ) × (n → ℝ) := slidingBlockFactor Φ z
  have hW_erg : IsErgodicProcess W P :=
    hz_erg.slidingBlockFactor ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hentry (p : n × n) : ∀ᵐ ω ∂P,
      Tendsto (fun T ↦ sampleLagCov (fun t ↦ z t ω) T p.1 p.2) atTop
        (𝓝 (∫ ω', z 1 ω' p.1 * z 0 ω' p.2 ∂P)) := by
    let ψ : (n → ℝ) × (n → ℝ) → ℝ := fun q ↦ q.2 p.1 * q.1 p.2
    have hψ : Measurable ψ := ((measurable_pi_apply p.1).comp measurable_snd).mul
      ((measurable_pi_apply p.2).comp measurable_fst)
    have hint : Integrable (fun ω ↦ ψ (W 0 ω)) P :=
      (funext fun ω ↦ by simp [W, Φ, ψ] : (fun ω ↦ ψ (W 0 ω)) = fun ω ↦ z 1 ω p.1 * z 0 ω p.2) ▸
        (memLp_coord_of_stationary hz_erg.isStationaryProcess hz_memLp 1 p.1).integrable_mul
          (hz_memLp p.2)
    filter_upwards [hW_erg.ae_tendsto_cesaro_integral hψ hint] with ω hω
    have hterm : (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ψ (W t ω)) =
        fun T ↦ sampleLagCov (fun t ↦ z t ω) T p.1 p.2 := funext fun T ↦ by
      rw [sampleLagCov_apply_eq_range]; simp [W, Φ, ψ]
    have hlim : (∫ ω', ψ (W 0 ω') ∂P) = ∫ ω', z 1 ω' p.1 * z 0 ω' p.2 ∂P :=
      integral_congr_ae (.of_forall fun ω' ↦ by simp [W, Φ, ψ])
    rwa [hterm, hlim] at hω
  filter_upwards [eventually_all.mpr hentry] with ω hω
  exact tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hω (i, j)

/-- **Convergence in probability of the sample covariance matrix**: `Γ̂₀(T) →ᵖ Γ₀`. -/
theorem tendsto_measureReal_sampleCov_of_ergodic {n Ω₀ : Type*} [Fintype n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {z : ℕ → Ω₀ → n → ℝ} (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤ ‖sampleCov (fun t ↦ z t ω) T -
      (Matrix.of fun i j ↦ ∫ ω', z 0 ω' i * z 0 ω' j ∂P)‖}) atTop (𝓝 0) :=
  tendsto_measureReal_frob_ge_of_tendsto_ae (aemeasurable_sampleCov hz_erg.aemeasurable)
    (ae_tendsto_sampleCov_of_ergodic hz_erg hz_memLp) hε

/-- **Convergence in probability of the sample lag-1 autocovariance matrix**: `Γ̂₁(T) →ᵖ Γ₁`. -/
theorem tendsto_measureReal_sampleLagCov_of_ergodic {n Ω₀ : Type*} [Fintype n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {z : ℕ → Ω₀ → n → ℝ} (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤ ‖sampleLagCov (fun t ↦ z t ω) T -
      (Matrix.of fun i j ↦ ∫ ω', z 1 ω' i * z 0 ω' j ∂P)‖}) atTop (𝓝 0) :=
  tendsto_measureReal_frob_ge_of_tendsto_ae (aemeasurable_sampleLagCov hz_erg.aemeasurable)
    (ae_tendsto_sampleLagCov_of_ergodic hz_erg hz_memLp) hε

/-- **Convergence in probability of the sample moment matrix**: `M̂(A) →ᵖ M(A)` for every `A`. -/
theorem tendsto_measureReal_sampleMoment_of_ergodic {n Ω₀ : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (δ : ℝ) (D_f A : Matrix n n ℝ) {z : ℕ → Ω₀ → n → ℝ} (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
      ‖sampleMoment δ D_f (sampleCov (fun t ↦ z t ω) T) (sampleLagCov (fun t ↦ z t ω) T) A -
        popMoment δ D_f
          (Matrix.of fun i j ↦ ∫ ω', z 0 ω' i * z 0 ω' j ∂P)
          (Matrix.of fun i j ↦ ∫ ω', z 1 ω' i * z 0 ω' j ∂P) A‖}) atTop (𝓝 0) := by
  simp_rw [sampleMoment_def, popMoment_def]
  refine tendsto_measureReal_frob_ge_of_tendsto_ae
    (fun T ↦ (aemeasurable_sampleLagCov hz_erg.aemeasurable T).sub
      (aemeasurable_const.mul (aemeasurable_sampleCov hz_erg.aemeasurable T))) ?_ hε
  filter_upwards [ae_tendsto_sampleCov_of_ergodic hz_erg hz_memLp,
    ae_tendsto_sampleLagCov_of_ergodic hz_erg hz_memLp] with ω h0 h1
  exact h1.sub (tendsto_const_nhds.mul h0)

/-- **Convergence in probability of the empirical deviation matrix**: `Δ̂(T) →ᵖ Δ`. -/
theorem tendsto_measureReal_deviationMatrix_of_ergodic {n Ω₀ : Type*} [Fintype n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (δ : ℝ) {z : ℕ → Ω₀ → n → ℝ} (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤
      ‖deviationMatrix δ (sampleCov (fun t ↦ z t ω) T) (sampleLagCov (fun t ↦ z t ω) T) -
        deviationMatrix δ
          (Matrix.of fun i j ↦ ∫ ω', z 0 ω' i * z 0 ω' j ∂P)
          (Matrix.of fun i j ↦ ∫ ω', z 1 ω' i * z 0 ω' j ∂P)‖}) atTop (𝓝 0) := by
  simp_rw [deviationMatrix_def]
  refine tendsto_measureReal_frob_ge_of_tendsto_ae
    (fun T ↦ (aemeasurable_sampleLagCov hz_erg.aemeasurable T).sub
      ((aemeasurable_sampleCov hz_erg.aemeasurable T).const_smul (1 - δ))) ?_ hε
  filter_upwards [ae_tendsto_sampleCov_of_ergodic hz_erg hz_memLp,
    ae_tendsto_sampleLagCov_of_ergodic hz_erg hz_memLp] with ω h0 h1
  exact h1.sub (h0.const_smul (1 - δ))

/-- **Almost-sure uniform convergence of the sample GMM objective** on any bounded parameter set
`𝒜 : Set (Matrix n n ℝ)`. -/
theorem ae_tendsto_sSup_gmmObjective_sub_popGmmObjective {n Ω₀ : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (δ : ℝ) (D_f : Matrix n n ℝ) (W : Matrix (n × n) (n × n) ℝ)
    {𝒜 : Set (Matrix n n ℝ)} (h𝒜 : Bornology.IsBounded 𝒜)
    {z : ℕ → Ω₀ → n → ℝ} (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun T ↦ sSup ((fun A ↦
      |gmmObjective δ D_f (sampleCov (fun t ↦ z t ω) T) (sampleLagCov (fun t ↦ z t ω) T) W A -
        popGmmObjective δ D_f
          (Matrix.of fun i j ↦ ∫ ω', z 0 ω' i * z 0 ω' j ∂P)
          (Matrix.of fun i j ↦ ∫ ω', z 1 ω' i * z 0 ω' j ∂P) W A|) '' 𝒜)) atTop (𝓝 0) := by
  obtain ⟨C, _, hmod⟩ := uniform_sSup_gmmObjective_bound δ D_f
    (Matrix.of fun i j ↦ ∫ ω', z 0 ω' i * z 0 ω' j ∂P)
    (Matrix.of fun i j ↦ ∫ ω', z 1 ω' i * z 0 ω' j ∂P) W h𝒜
  filter_upwards [ae_tendsto_sampleCov_of_ergodic hz_erg hz_memLp,
    ae_tendsto_sampleLagCov_of_ergodic hz_erg hz_memLp] with ω h0 h1
  have hd : Tendsto (fun T ↦
      ‖sampleCov (fun t ↦ z t ω) T - (Matrix.of fun i j ↦ ∫ ω', z 0 ω' i * z 0 ω' j ∂P)‖ +
      ‖sampleLagCov (fun t ↦ z t ω) T - (Matrix.of fun i j ↦ ∫ ω', z 1 ω' i * z 0 ω' j ∂P)‖)
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp h0).add (tendsto_iff_norm_sub_tendsto_zero.mp h1)
  exact squeeze_zero (fun _ ↦ Real.sSup_nonneg (by rintro _ ⟨A, _, rfl⟩; exact abs_nonneg _))
    (fun _ ↦ hmod _ _) (by simpa using (hd.add (hd.pow 2)).const_mul C)

/-- **Uniform convergence in probability of the sample GMM objective** on any bounded parameter
set `𝒜 : Set (Matrix n n ℝ)`. -/
theorem tendsto_measureReal_sSup_gmmObjective_sub_popGmmObjective {n Ω₀ : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    (δ : ℝ) (D_f : Matrix n n ℝ) (W : Matrix (n × n) (n × n) ℝ)
    {𝒜 : Set (Matrix n n ℝ)} (h𝒜 : Bornology.IsBounded 𝒜)
    {z : ℕ → Ω₀ → n → ℝ} (hz_erg : IsErgodicProcess z P)
    (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ P.real {ω | ε ≤ sSup ((fun A ↦
      |gmmObjective δ D_f (sampleCov (fun t ↦ z t ω) T) (sampleLagCov (fun t ↦ z t ω) T) W A -
        popGmmObjective δ D_f
          (Matrix.of fun i j ↦ ∫ ω', z 0 ω' i * z 0 ω' j ∂P)
          (Matrix.of fun i j ↦ ∫ ω', z 1 ω' i * z 0 ω' j ∂P) W A|) '' 𝒜)}) atTop (𝓝 0) := by
  let Γ₀ : Matrix n n ℝ := Matrix.of fun i j ↦ ∫ ω', z 0 ω' i * z 0 ω' j ∂P
  let Γ₁ : Matrix n n ℝ := Matrix.of fun i j ↦ ∫ ω', z 1 ω' i * z 0 ω' j ∂P
  obtain ⟨C, _, hmod⟩ := uniform_sSup_gmmObjective_bound δ D_f Γ₀ Γ₁ W h𝒜
  let U : ℕ → Ω₀ → ℝ := fun T ω ↦
    let d := ‖sampleCov (fun t ↦ z t ω) T - Γ₀‖ + ‖sampleLagCov (fun t ↦ z t ω) T - Γ₁‖
    C * (d + d ^ 2)
  have hU_meas (T : ℕ) : AEMeasurable (U T) P := by
    have hd := ((continuous_norm.comp (continuous_sub_right Γ₀)).measurable.comp_aemeasurable
      (aemeasurable_sampleCov hz_erg.aemeasurable T)).add
      ((continuous_norm.comp (continuous_sub_right Γ₁)).measurable.comp_aemeasurable
        (aemeasurable_sampleLagCov hz_erg.aemeasurable T))
    exact aemeasurable_const.mul (hd.add (hd.pow_const 2))
  have hU_ae : ∀ᵐ ω ∂P, Tendsto (fun T ↦ U T ω) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_sampleCov_of_ergodic hz_erg hz_memLp,
      ae_tendsto_sampleLagCov_of_ergodic hz_erg hz_memLp] with ω h0 h1
    have hd : Tendsto (fun T ↦
        ‖sampleCov (fun t ↦ z t ω) T - Γ₀‖ + ‖sampleLagCov (fun t ↦ z t ω) T - Γ₁‖)
        atTop (𝓝 0) := by
      simpa only [add_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp h0).add (tendsto_iff_norm_sub_tendsto_zero.mp h1)
    simpa only [U, add_zero, mul_zero, sq] using (hd.add (hd.pow 2)).const_mul C
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_dist_ge_of_tendsto_ae hU_meas hU_ae hε)
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  exact (hω.trans (hmod _ _)).trans (le_abs_self _)

end ErgodicLLN

/-! ### 3. Martingale Difference CLT for the Normalized Sample Moment -/

section MartingaleCLT

/-- **Per-period moment vectorization identity**:
`momentVec δ D_f A₀ z_curr z_next = vec(eps z_currᵀ)`. -/
theorem momentVec_eq_vec_vecMulVec_of_dgp {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f A₀ : Matrix n n ℝ) (z_curr z_next eps : n → ℝ)
    (h : z_next = effectiveOperator δ D_f A₀ *ᵥ z_curr + eps) :
    momentVec δ D_f A₀ z_curr z_next = (Matrix.vecMulVec eps z_curr).vec := by
  rw [momentVec_def]; congr 1; ext i j; rw [h]
  change (effectiveOperator δ D_f A₀ *ᵥ z_curr + eps) i * z_curr j -
    (effectiveOperator δ D_f A₀ * Matrix.vecMulVec z_curr z_curr) i j = eps i * z_curr j
  simp only [Pi.add_apply, add_mul, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  have hsum : (∑ x : n, effectiveOperator δ D_f A₀ i x * z_curr x * z_curr j) =
      ∑ x : n, effectiveOperator δ D_f A₀ i x * (z_curr x * z_curr j) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  linarith

private lemma scaled_momentVec_apply {n : Type*} [Fintype n] [DecidableEq n]
    (δ : ℝ) (D_f A₀ : Matrix n n ℝ) (z_curr z_next eps : n → ℝ)
    (h : z_next = effectiveOperator δ D_f A₀ *ᵥ z_curr + eps) (T : ℕ) (p : n × n) :
    ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ z_curr z_next) p =
      (√(T : ℝ))⁻¹ * (eps p.2 * z_curr p.1) := by
  rw [momentVec_eq_vec_vecMulVec_of_dgp δ D_f A₀ z_curr z_next eps h]
  change (√(T : ℝ))⁻¹ * Matrix.vecMulVec eps z_curr p.2 p.1 = _; simp [Matrix.vecMulVec_apply]

private lemma memLp_eps_mul_z {n Ω₀ : Type*} {m : MeasurableSpace Ω₀} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {z_t eps_t : Ω₀ → n → ℝ}
    (hind : Indep m (MeasurableSpace.comap eps_t inferInstance) P)
    (hz_sm : StronglyMeasurable[m] z_t) (hz_mem : ∀ i, MemLp (fun ω ↦ z_t ω i) 2 P)
    (hε_mem : ∀ j, MemLp (fun ω ↦ eps_t ω j) 2 P) (i j : n) :
    MemLp (fun ω ↦ eps_t ω j * z_t ω i) 2 P := by
  have hind_ij : (fun ω ↦ z_t ω i) ⟂ᵢ[P] (fun ω ↦ eps_t ω j) :=
    indepFun_of_measurable_of_indep hind
      ((continuous_apply i).comp_stronglyMeasurable hz_sm).measurable
      ((measurable_pi_apply j).comp (comap_measurable eps_t))
  have hsq_int : Integrable (fun ω ↦ (eps_t ω j * z_t ω i) ^ 2) P :=
    (funext fun ω ↦ by ring : (fun ω ↦ (eps_t ω j * z_t ω i) ^ 2) =
      fun ω ↦ (z_t ω i) ^ 2 * (eps_t ω j) ^ 2) ▸
      (hind_ij.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
        (hz_mem i).integrable_sq (hε_mem j).integrable_sq
  exact (memLp_two_iff_integrable_sq
    ((hε_mem j).aestronglyMeasurable.mul (hz_mem i).aestronglyMeasurable)).mpr hsq_int

private lemma condExp_eps_mul_z_ae_eq_zero {n Ω₀ : Type*} {m : MeasurableSpace Ω₀}
    [mΩ₀ : MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] (hm : m ≤ mΩ₀)
    {z_t eps_t : Ω₀ → n → ℝ} (hm_eps : MeasurableSpace.comap eps_t inferInstance ≤ mΩ₀)
    (hind : Indep m (MeasurableSpace.comap eps_t inferInstance) P)
    (hz_sm : StronglyMeasurable[m] z_t) (hz_mem : ∀ i, MemLp (fun ω ↦ z_t ω i) 2 P)
    (hε_mem : ∀ j, MemLp (fun ω ↦ eps_t ω j) 2 P) (hε_mean : ∀ j, ∫ ω, eps_t ω j ∂P = 0)
    (i j : n) : P[fun ω ↦ eps_t ω j * z_t ω i | m] =ᵐ[P] 0 := by
  have hcomm : (fun ω ↦ eps_t ω j * z_t ω i) = (fun ω ↦ z_t ω i) * (fun ω ↦ eps_t ω j) :=
    funext fun ω ↦ by simp [mul_comm]
  have hfg_int : Integrable ((fun ω ↦ z_t ω i) * (fun ω ↦ eps_t ω j)) P :=
    hcomm ▸ (memLp_eps_mul_z hind hz_sm hz_mem hε_mem i j).integrable one_le_two
  rw [hcomm]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := P)
    ((continuous_apply i).comp_stronglyMeasurable hz_sm) hfg_int ((hε_mem j).integrable one_le_two),
    condExp_indep_eq (μ := P) (f := fun ω ↦ eps_t ω j) hm_eps hm
      ((measurable_pi_apply j).comp (comap_measurable eps_t)).stronglyMeasurable hind.symm]
    with ω h1 h2
  simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, hε_mean j, mul_zero]

private lemma condExp_eps_mul_z_prod_ae_eq {n Ω₀ : Type*} {m : MeasurableSpace Ω₀}
    [mΩ₀ : MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P] (hm : m ≤ mΩ₀)
    {Ω : Matrix n n ℝ} {z_t eps_t : Ω₀ → n → ℝ}
    (hm_eps : MeasurableSpace.comap eps_t inferInstance ≤ mΩ₀)
    (hind : Indep m (MeasurableSpace.comap eps_t inferInstance) P)
    (hz_sm : StronglyMeasurable[m] z_t) (hz_mem : ∀ i, MemLp (fun ω ↦ z_t ω i) 2 P)
    (hε_mem : ∀ j, MemLp (fun ω ↦ eps_t ω j) 2 P)
    (hε_cov : ∀ j j', ∫ ω, eps_t ω j * eps_t ω j' ∂P = Ω j j') (i j i' j' : n) :
    P[fun ω ↦ (eps_t ω j * z_t ω i) * (eps_t ω j' * z_t ω i') | m] =ᵐ[P]
      fun ω ↦ (z_t ω i * z_t ω i') * Ω j j' := by
  let f : Ω₀ → ℝ := fun ω ↦ z_t ω i * z_t ω i'
  let g : Ω₀ → ℝ := fun ω ↦ eps_t ω j * eps_t ω j'
  have hf_sm : StronglyMeasurable[m] f := ((continuous_apply i).comp_stronglyMeasurable hz_sm).mul
    ((continuous_apply i').comp_stronglyMeasurable hz_sm)
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap eps_t inferInstance] g :=
    ((measurable_pi_apply j).comp (comap_measurable eps_t)).stronglyMeasurable.mul
      ((measurable_pi_apply j').comp (comap_measurable eps_t)).stronglyMeasurable
  have hfg_eq : (fun ω ↦ (eps_t ω j * z_t ω i) * (eps_t ω j' * z_t ω i')) = f * g :=
    funext fun ω ↦ by dsimp only [f, g, Pi.mul_apply]; ring
  have hfg_int : Integrable (f * g) P := hfg_eq ▸
    (memLp_eps_mul_z hind hz_sm hz_mem hε_mem i j).integrable_mul
      (memLp_eps_mul_z hind hz_sm hz_mem hε_mem i' j')
  rw [hfg_eq]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := P) hf_sm hfg_int
    ((hε_mem j).integrable_mul (hε_mem j')),
    condExp_indep_eq (μ := P) (f := g) hm_eps hm hg_sm hind.symm] with ω h1 h2
  simp only [Pi.mul_apply] at h1 h2; rw [h1, h2, hε_cov j j']

private lemma isMartingaleDiffArray_scaled_momentVec {n Ω₀ : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {δ : ℝ} {D_f A₀ : Matrix n n ℝ} {z ε : ℕ → Ω₀ → n → ℝ}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω₀›}
    (hz_dgp : ∀ t ω, z (t + 1) ω = effectiveOperator δ D_f A₀ *ᵥ z t ω + ε t ω)
    (hz_stat : IsStationaryProcess z P) (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P)
    (hz_meas : ∀ t, StronglyMeasurable[ℱ t] (z t))
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t))
    (hε_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (ε t) inferInstance) P)
    (hε_mean : ∀ t i, ∫ ω, ε t ω i ∂P = 0) (hε_memLp : ∀ t i, MemLp (fun ω ↦ ε t ω i) 2 P) :
    IsMartingaleDiffArray
      (fun T t ω ↦ WithLp.toLp 2 ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω) (z (t + 1) ω)))
      (fun _ ↦ ℱ) (fun T ↦ T) (fun _ ↦ P) := by
  rw [isMartingaleDiffArray_iff]; intro T t _
  let Ξ_Tt : Ω₀ → EuclideanSpace ℝ (n × n) :=
    fun ω ↦ WithLp.toLp 2 ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω) (z (t + 1) ω))
  have hcoord (p : n × n) : (fun ω ↦ Ξ_Tt ω p) = fun ω ↦ (√(T : ℝ))⁻¹ * (ε t ω p.2 * z t ω p.1) :=
    funext fun ω ↦ scaled_momentVec_apply δ D_f A₀ (z t ω) (z (t + 1) ω) (ε t ω) (hz_dgp t ω) T p
  have hcoord_memLp (p : n × n) : MemLp (fun ω ↦ Ξ_Tt ω p) 2 P :=
    (hcoord p).symm ▸ (memLp_eps_mul_z (hε_indep t) (hz_meas t)
      (memLp_coord_of_stationary hz_stat hz_memLp t) (hε_memLp t) p.1 p.2).const_mul _
  have hsm : StronglyMeasurable[ℱ (t + 1)] Ξ_Tt := by
    have hsum_eq : Ξ_Tt = fun ω ↦ ∑ p : n × n, (Ξ_Tt ω p) •
        (WithLp.toLp 2 (Pi.single p (1 : ℝ)) : EuclideanSpace ℝ (n × n)) := by
      ext ω q; rw [WithLp.ofLp_sum]; simp [Pi.single_apply]
    rw [hsum_eq]
    refine Finset.stronglyMeasurable_fun_sum _ fun p _ ↦
      StronglyMeasurable.smul_const ?_ _
    rw [hcoord p]
    exact (((continuous_apply p.2).comp_stronglyMeasurable (hε_meas t)).mul
      (((continuous_apply p.1).comp_stronglyMeasurable (hz_meas t)).mono
        (ℱ.mono (Nat.le_succ t)))).const_mul _
  have hmem : MemLp Ξ_Tt 2 P := by
    refine (memLp_two_iff_integrable_sq_norm
      (hsm.mono (ℱ.le (t + 1))).aestronglyMeasurable).mpr ?_
    have hnorm : (fun ω ↦ ‖Ξ_Tt ω‖ ^ 2) = fun ω ↦ ∑ p : n × n, (Ξ_Tt ω p) ^ 2 :=
      funext fun ω ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]; exact integrable_finsetSum _ fun p _ ↦ (hcoord_memLp p).integrable_sq
  have hm_eps : MeasurableSpace.comap (ε t) inferInstance ≤ ‹MeasurableSpace Ω₀› :=
    measurable_iff_comap_le.mp ((hε_meas t).mono (ℱ.le (t + 1))).measurable
  refine ⟨hsm, hmem, hmem.integrable one_le_two, ?_⟩
  have hall : ∀ p : n × n, ∀ᵐ ω ∂P, (P[Ξ_Tt | ℱ t] ω) p = 0 := fun p ↦ by
    let proj : EuclideanSpace ℝ (n × n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) p
    have hce_coord : P[fun ω ↦ Ξ_Tt ω p | ℱ t] =ᵐ[P] 0 := by
      rw [show (fun ω ↦ Ξ_Tt ω p) = (√(T : ℝ))⁻¹ • fun ω ↦ ε t ω p.2 * z t ω p.1 from
        funext fun ω ↦ by simp [congrFun (hcoord p) ω]]
      filter_upwards [condExp_smul (μ := P) (√(T : ℝ))⁻¹
        (fun ω ↦ ε t ω p.2 * z t ω p.1) (ℱ t),
        condExp_eps_mul_z_ae_eq_zero (ℱ.le t) hm_eps (hε_indep t) (hz_meas t)
          (memLp_coord_of_stationary hz_stat hz_memLp t) (hε_memLp t) (hε_mean t) p.1 p.2]
        with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    filter_upwards [proj.comp_condExp_comm (m := ℱ t) (hmem.integrable one_le_two), hce_coord]
      with ω hc1 hc2
    exact hc1.trans hc2
  filter_upwards [eventually_all.mpr hall] with ω hω
  exact PiLp.ext fun p ↦ hω p

private lemma isMultivariateCondLindebergArray_scaled_momentVec {n Ω₀ : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {δ : ℝ} {D_f A₀ : Matrix n n ℝ} {z ε : ℕ → Ω₀ → n → ℝ}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω₀›}
    (hz_dgp : ∀ t ω, z (t + 1) ω = effectiveOperator δ D_f A₀ *ᵥ z t ω + ε t ω)
    (hz_stat : IsStationaryProcess z P) (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P)
    (hz_meas : ∀ t, StronglyMeasurable[ℱ t] (z t))
    (hε_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (ε t) inferInstance) P)
    (hε_memLp : ∀ t i, MemLp (fun ω ↦ ε t ω i) 2 P) :
    IsMultivariateCondLindebergArray
      (fun T t ω ↦ WithLp.toLp 2 ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω) (z (t + 1) ω)))
      (fun _ ↦ ℱ) (fun T ↦ T) (fun _ ↦ P) := by
  rw [isMultivariateCondLindebergArray_iff]; intro p
  refine IsUncondLindebergArray.isCondLindebergArray (isUncondLindebergArray_iff.mpr fun η hη ↦ ?_)
  let B : Matrix n n ℝ := effectiveOperator δ D_f A₀
  let X : ℕ → Ω₀ → ℝ := fun t ω ↦ ε t ω p.2 * z t ω p.1
  let Φ : (ℕ → (n → ℝ)) → ℝ := fun path ↦ (path 1 p.2 - (B *ᵥ path 0) p.2) * path 0 p.1
  have hΦ : Measurable Φ := by
    have h2 : Measurable (fun path : ℕ → (n → ℝ) ↦ (B *ᵥ path 0) p.2) := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul ((measurable_pi_apply k).comp (measurable_pi_apply 0))
    refine Measurable.mul (Measurable.sub ?_ h2) ?_
    · exact (measurable_pi_apply p.2).comp (measurable_pi_apply 1)
    · exact (measurable_pi_apply p.1).comp (measurable_pi_apply 0)
  have hX_ident (t : ℕ) : IdentDistrib (X t) (X 0) P P :=
    (funext fun s ↦ funext fun ω ↦ by
      have heps : ε s ω = z (s + 1) ω - B *ᵥ z s ω := by rw [hz_dgp s ω]; simp [B]
      simp [X, Φ, heps] : X = slidingBlockFactor Φ z) ▸
      (hz_stat.slidingBlockFactor hΦ).identDistrib_coord t
  have hX0_mem : MemLp (X 0) 2 P :=
    memLp_eps_mul_z (hε_indep 0) (hz_meas 0) hz_memLp (hε_memLp 0) p.1 p.2
  have hX0_sq_int : Integrable (fun ω ↦ (X 0 ω) ^ 2) P := hX0_mem.integrable_sq
  let F : ℕ → Ω₀ → ℝ := fun T ω ↦
    {ω' | η * √(T : ℝ) < |X 0 ω'|}.indicator (fun ω' ↦ (X 0 ω') ^ 2) ω
  have hF_meas (T : ℕ) : AEStronglyMeasurable (F T) P :=
    hX0_sq_int.aestronglyMeasurable.indicator₀
      ((continuous_abs.aemeasurable.comp_aemeasurable
        hX0_mem.aemeasurable).nullMeasurable measurableSet_Ioi)
  have hF_bound (T : ℕ) : ∀ᵐ ω ∂P, ‖F T ω‖ ≤ (X 0 ω) ^ 2 := .of_forall fun ω ↦ by
    dsimp only [F]; by_cases hω : η * √(T : ℝ) < |X 0 ω| <;> simp [hω, sq_nonneg]
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun T ↦ F T ω) atTop (𝓝 0) := .of_forall fun ω ↦ by
    have hsqrt : Tendsto (fun T : ℕ ↦ η * √(T : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hη (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsqrt.eventually_gt_atTop |X 0 ω|] with T hT
    dsimp only [F]; rw [Set.indicator_of_notMem (not_lt.mpr hT.le)]
  have hdct : Tendsto (fun T ↦ ∫ ω, F T ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (X 0 ω) ^ 2)
      (.of_forall hF_meas) (.of_forall hF_bound) hX0_sq_int hF_lim
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  let S : Set ℝ := {r : ℝ | η * √(T : ℝ) < |r|}
  let ψ : ℝ → ℝ := S.indicator fun r ↦ r ^ 2
  have hψ_meas : Measurable ψ :=
    (continuous_pow 2).measurable.indicator (s := S) (continuous_abs.measurable measurableSet_Ioi)
  have hsingle (t : ℕ) :
      (∫ ω in {ω | η < |WithLp.toLp 2 ((√(T : ℝ))⁻¹ •
        momentVec δ D_f A₀ (z t ω) (z (t + 1) ω)) p|},
        (WithLp.toLp 2 ((√(T : ℝ))⁻¹ •
          momentVec δ D_f A₀ (z t ω) (z (t + 1) ω)) p) ^ 2 ∂P) = (T : ℝ)⁻¹ * ∫ ω, F T ω ∂P := by
    have hval (ω : Ω₀) :=
      scaled_momentVec_apply δ D_f A₀ (z t ω) (z (t + 1) ω) (ε t ω) (hz_dgp t ω) T p
    have hset : {ω | η < |WithLp.toLp 2 ((√(T : ℝ))⁻¹ •
        momentVec δ D_f A₀ (z t ω) (z (t + 1) ω)) p|} = {ω | η * √(T : ℝ) < |X t ω|} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [hval ω, abs_mul, abs_of_pos (inv_pos.mpr hsqrt_pos), inv_mul_eq_div,
        lt_div_iff₀ hsqrt_pos]
    have hsq_fn : (fun ω ↦ (WithLp.toLp 2 ((√(T : ℝ))⁻¹ •
        momentVec δ D_f A₀ (z t ω) (z (t + 1) ω)) p) ^ 2) = fun ω ↦ (T : ℝ)⁻¹ * (X t ω) ^ 2 :=
      funext fun ω ↦ by
        change ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω) (z (t + 1) ω)) p ^ 2 =
          (T : ℝ)⁻¹ * X t ω ^ 2
        rw [hval ω, mul_pow, inv_pow, Real.sq_sqrt hT_pos.le]
    have hnull : NullMeasurableSet {ω | η * √(T : ℝ) < |X t ω|} P :=
      (continuous_abs.aemeasurable.comp_aemeasurable
        (hX_ident t).aemeasurable_fst).nullMeasurable measurableSet_Ioi
    rw [hset, hsq_fn, ← integral_indicator₀ hnull]
    have hind_smul : {ω' | η * √(T : ℝ) < |X t ω'|}.indicator (fun ω' ↦ (T : ℝ)⁻¹ * (X t ω') ^ 2) =
        fun ω' ↦ (T : ℝ)⁻¹ * (ψ ∘ X t) ω' := funext fun ω' ↦ by
      by_cases hω' : η * √(T : ℝ) < |X t ω'| <;> simp [ψ, S, hω']
    have hcomp0 : (ψ ∘ X 0) = F T := funext fun ω' ↦ by
      dsimp only [F]; by_cases hω' : η * √(T : ℝ) < |X 0 ω'| <;> simp [ψ, S, hω']
    rw [hind_smul, integral_const_mul, ← hcomp0, ((hX_ident t).comp hψ_meas).integral_eq]
  calc ∫ ω, F T ω ∂P
      = ((T : ℝ) * (T : ℝ)⁻¹) * ∫ ω, F T ω ∂P := by rw [mul_inv_cancel₀ hT_pos.ne', one_mul]
    _ = ∑ _ ∈ Finset.range T, (T : ℝ)⁻¹ * ∫ ω, F T ω ∂P := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ = _ := Finset.sum_congr rfl fun t _ ↦ (hsingle t).symm

private lemma tendsto_measureReal_condCov_scaled_momentVec {n Ω₀ : Type*} [Fintype n]
    [DecidableEq n] [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {δ : ℝ} {D_f A₀ Ω : Matrix n n ℝ} {z ε : ℕ → Ω₀ → n → ℝ}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω₀›}
    (hz_dgp : ∀ t ω, z (t + 1) ω = effectiveOperator δ D_f A₀ *ᵥ z t ω + ε t ω)
    (hz_erg : IsErgodicProcess z P) (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P)
    (hz_meas : ∀ t, StronglyMeasurable[ℱ t] (z t))
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t))
    (hε_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (ε t) inferInstance) P)
    (hε_memLp : ∀ t i, MemLp (fun ω ↦ ε t ω i) 2 P)
    (hε_cov : ∀ t i j, ∫ ω, ε t ω i * ε t ω j ∂P = Ω i j)
    (a b : n × n) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    Tendsto (fun T ↦ P.real {ω | ε₀ ≤
      |(∑ t ∈ Finset.range T, P[fun ω' ↦
        ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω') (z (t + 1) ω')) a *
        ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω') (z (t + 1) ω')) b | ℱ t] ω) -
        ((Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P) ⊗ₖ Ω) a b|}) atTop (𝓝 0) := by
  let Γ₀ : Matrix n n ℝ := Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P
  have hsum_ae (T : ℕ) (hT : 1 ≤ T) : ∀ᵐ ω ∂P,
      (∑ t ∈ Finset.range T, P[fun ω' ↦
        ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω') (z (t + 1) ω')) a *
        ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω') (z (t + 1) ω')) b | ℱ t] ω) =
      sampleCov (fun t ↦ z t ω) T a.1 b.1 * Ω a.2 b.2 := by
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hall : ∀ t : Fin T, ∀ᵐ ω ∂P,
        P[fun ω' ↦
          ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t.1 ω') (z (t.1 + 1) ω')) a *
          ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t.1 ω') (z (t.1 + 1) ω')) b | ℱ t.1] ω =
        (T : ℝ)⁻¹ * ((z t.1 ω a.1 * z t.1 ω b.1) * Ω a.2 b.2) := fun t ↦ by
      have hm_eps : MeasurableSpace.comap (ε t.1) inferInstance ≤ ‹MeasurableSpace Ω₀› :=
        measurable_iff_comap_le.mp ((hε_meas t.1).mono (ℱ.le (t.1 + 1))).measurable
      have hfun : (fun ω' ↦
          ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t.1 ω') (z (t.1 + 1) ω')) a *
          ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t.1 ω') (z (t.1 + 1) ω')) b) =
          (T : ℝ)⁻¹ • fun ω' ↦ (ε t.1 ω' a.2 * z t.1 ω' a.1) * (ε t.1 ω' b.2 * z t.1 ω' b.1) :=
        funext fun ω' ↦ by
          rw [scaled_momentVec_apply δ D_f A₀ (z t.1 ω') (z (t.1 + 1) ω') (ε t.1 ω')
            (hz_dgp t.1 ω') T a, scaled_momentVec_apply δ D_f A₀ (z t.1 ω') (z (t.1 + 1) ω')
            (ε t.1 ω') (hz_dgp t.1 ω') T b]
          simp only [Pi.smul_apply, smul_eq_mul]
          calc ((√(T : ℝ))⁻¹ * (ε t.1 ω' a.2 * z t.1 ω' a.1)) *
                ((√(T : ℝ))⁻¹ * (ε t.1 ω' b.2 * z t.1 ω' b.1))
              = ((√(T : ℝ))⁻¹) ^ 2 *
                  ((ε t.1 ω' a.2 * z t.1 ω' a.1) * (ε t.1 ω' b.2 * z t.1 ω' b.1)) := by ring
            _ = (T : ℝ)⁻¹ * ((ε t.1 ω' a.2 * z t.1 ω' a.1) * (ε t.1 ω' b.2 * z t.1 ω' b.1)) := by
                rw [inv_pow, Real.sq_sqrt hT_pos.le]
      rw [hfun]
      filter_upwards [condExp_smul (μ := P) (T : ℝ)⁻¹
        (fun ω' ↦ (ε t.1 ω' a.2 * z t.1 ω' a.1) * (ε t.1 ω' b.2 * z t.1 ω' b.1)) (ℱ t.1),
        condExp_eps_mul_z_prod_ae_eq (ℱ.le t.1) hm_eps (hε_indep t.1) (hz_meas t.1)
          (memLp_coord_of_stationary hz_erg.isStationaryProcess hz_memLp t.1)
          (hε_memLp t.1) (hε_cov t.1) a.1 a.2 b.1 b.2] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2]
    filter_upwards [eventually_all.mpr hall] with ω hω
    calc (∑ t ∈ Finset.range T, P[fun ω' ↦
          ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω') (z (t + 1) ω')) a *
          ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω') (z (t + 1) ω')) b | ℱ t] ω)
        = ∑ t ∈ Finset.range T, (T : ℝ)⁻¹ * ((z t ω a.1 * z t ω b.1) * Ω a.2 b.2) :=
          Finset.sum_congr rfl fun t ht ↦ hω ⟨t, Finset.mem_range.mp ht⟩
      _ = sampleCov (fun t ↦ z t ω) T a.1 b.1 * Ω a.2 b.2 := by
          rw [sampleCov_apply_eq_range, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hcov_prob : Tendsto (fun T ↦ P.real {ω | ε₀ ≤
      |sampleCov (fun t ↦ z t ω) T a.1 b.1 * Ω a.2 b.2 - Γ₀ a.1 b.1 * Ω a.2 b.2|}) atTop (𝓝 0) := by
    by_cases hΩ : Ω a.2 b.2 = 0
    · refine tendsto_const_nhds.congr fun T ↦ ?_
      rw [show {ω | ε₀ ≤ |sampleCov (fun t ↦ z t ω) T a.1 b.1 * Ω a.2 b.2 -
          Γ₀ a.1 b.1 * Ω a.2 b.2|} = ∅ by ext ω; simp [hΩ, not_le_of_gt hε₀], measureReal_empty]
    · have hΩ_pos : 0 < |Ω a.2 b.2| := abs_pos.mpr hΩ
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
        (tendsto_measureReal_sampleCov_of_ergodic hz_erg hz_memLp _ (div_pos hε₀ hΩ_pos))
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have habs : ε₀ ≤ |sampleCov (fun t ↦ z t ω) T a.1 b.1 - Γ₀ a.1 b.1| * |Ω a.2 b.2| := by
        simpa only [← sub_mul, abs_mul] using hω
      have hentry : |sampleCov (fun t ↦ z t ω) T a.1 b.1 - Γ₀ a.1 b.1| ≤
          ‖sampleCov (fun t ↦ z t ω) T - Γ₀‖ :=
        abs_entry_le_frobenius (sampleCov (fun t ↦ z t ω) T - Γ₀) a.1 b.1
      rw [div_le_iff₀ hΩ_pos]
      exact habs.trans (mul_le_mul_of_nonneg_right hentry hΩ_pos.le)
  refine hcov_prob.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  refine measureReal_congr ((hsum_ae T hT).mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, Γ₀, hω]; rfl

/-- **Asymptotic normality of the normalized sample moment vector**: under the dynamic network DGP
`z_{t+1} = [(1 - δ) I + A₀ D_f] z_t + ε_t` with stationary ergodic `{z_t}` and adapted martingale
difference innovations `{ε_t}` having covariance `Ω`,
`√T vec(M̂(A₀))` converges in distribution to `N(0, Γ₀ ⊗ₖ Ω)`. -/
theorem tendstoInDistribution_sqrt_sampleMoment_of_dgp {n Ω₀ Ω' : Type*}
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {δ : ℝ} {D_f A₀ Ω : Matrix n n ℝ} {z ε : ℕ → Ω₀ → n → ℝ}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω₀›} {Z : Ω' → EuclideanSpace ℝ (n × n)}
    (hz_dgp : ∀ t ω, z (t + 1) ω = effectiveOperator δ D_f A₀ *ᵥ z t ω + ε t ω)
    (hz_erg : IsErgodicProcess z P) (hz_memLp : ∀ i, MemLp (fun ω ↦ z 0 ω i) 2 P)
    (hz_meas : ∀ t, StronglyMeasurable[ℱ t] (z t))
    (hε_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ε t))
    (hε_indep : ∀ t, Indep (ℱ t) (MeasurableSpace.comap (ε t) inferInstance) P)
    (hε_mean : ∀ t i, ∫ ω, ε t ω i ∂P = 0) (hε_memLp : ∀ t i, MemLp (fun ω ↦ ε t ω i) 2 P)
    (hε_cov : ∀ t i j, ∫ ω, ε t ω i * ε t ω j ∂P = Ω i j)
    (hZ : HasLaw Z
      (multivariateGaussian 0 ((Matrix.of fun i j ↦ ∫ ω, z 0 ω i * z 0 ω j ∂P) ⊗ₖ Ω)) Q) :
    TendstoInDistribution
      (fun (T : ℕ) ω ↦ WithLp.toLp 2 (√(T : ℝ) •
        (sampleMoment δ D_f (sampleCov (fun t ↦ z t ω) T)
          (sampleLagCov (fun t ↦ z t ω) T) A₀).vec)) atTop Z (fun _ ↦ P) Q := by
  have hclt := IsMartingaleDiffArray.tendstoInDistribution_sum_multivariate_of_condLindeberg
    (isMartingaleDiffArray_scaled_momentVec hz_dgp hz_erg.isStationaryProcess hz_memLp
      hz_meas hε_meas hε_indep hε_mean hε_memLp)
    (tendsto_measureReal_condCov_scaled_momentVec hz_dgp hz_erg hz_memLp
      hz_meas hε_meas hε_indep hε_memLp hε_cov)
    (isMultivariateCondLindebergArray_scaled_momentVec hz_dgp hz_erg.isStationaryProcess
      hz_memLp hz_meas hε_indep hε_memLp) hZ
  have hsum_eq : (fun T ω ↦ ∑ t ∈ Finset.range T,
      WithLp.toLp 2 ((√(T : ℝ))⁻¹ • momentVec δ D_f A₀ (z t ω) (z (t + 1) ω))) =
      fun (T : ℕ) ω ↦ WithLp.toLp 2 (√(T : ℝ) •
        (sampleMoment δ D_f (sampleCov (fun t ↦ z t ω) T)
          (sampleLagCov (fun t ↦ z t ω) T) A₀).vec) := by
    funext T ω; ext p
    have hmean := congrFun (mean_momentVec_eq_sampleMoment_vec δ D_f A₀ (fun t ↦ z t ω) T) p
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hmean
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ momentVec δ D_f A₀ (z t ω) (z (t + 1) ω) p)] at hmean
    rw [WithLp.ofLp_sum]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← hmean]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
      calc (√(T : ℝ))⁻¹ * ∑ t ∈ Finset.range T, momentVec δ D_f A₀ (z t ω) (z (t + 1) ω) p
          = √(T : ℝ) * (((√(T : ℝ))⁻¹ * (√(T : ℝ))⁻¹) * ∑ t ∈ Finset.range T,
              momentVec δ D_f A₀ (z t ω) (z (t + 1) ω) p) := by
            rw [← mul_assoc, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hT_pos).ne']
        _ = √(T : ℝ) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
              momentVec δ D_f A₀ (z t ω) (z (t + 1) ω) p) := by
            rw [← mul_inv, Real.mul_self_sqrt hT_pos.le]
  rwa [hsum_eq] at hclt

end MartingaleCLT

end Papers.arxiv_2604_04961
