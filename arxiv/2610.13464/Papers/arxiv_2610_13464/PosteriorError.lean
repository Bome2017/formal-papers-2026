module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Sheelo, Tal Golan, Ari Pakman,
   "Gaussian BROJA Partial Information Decomposition in Closed Form", arXiv:2610.13464 (v1),
   https://arxiv.org/abs/2610.13464. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Independence.Conditional
public import TauCeti.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Probability.Independence.CondExp

/-!
# Average Posterior-Error Covariance and Estimation Data Processing

This module formalizes the average posterior-error covariance matrix $\bar{\Gamma}_A$ of a random
target vector $M$ given an experiment $A$, its disintegration into conditional covariance matrices,
its total-covariance trace decomposition, and the estimation-theoretic data-processing inequality
(Lemma 1 of `arXiv:2610.13464v1`).

## Main declarations

* `condMean`, `condMean_def`, `avgPostCov`, `avgPostCov_def`, `avgPostCov_apply`.
* `isHermitian_avgPostCov`, `posSemidef_avgPostCov`, `dotProduct_mulVec_avgPostCov`.
* `avgPostCov_le_of_condIndepFun` (Lemma 1, `lem:posterior-mse`), `avgPostCov_le_covMatrix`.
* `trace_mul_avgPostCov_add_integral_condMean`, `ae_memLp_two_condKernel`,
  `condMean_ae_eq_integral_condKernel`, `integrable_covMatrix_condKernel`,
  `avgPostCov_eq_integral_covMatrix_condKernel`.

## Source correspondence

Formalizes Appendix B.1 (`supp:posterior-error-lemmas`, Equation `eq:average-posterior-error` and
Lemma 1 `lem:posterior-mse` / `eq:posterior-error-order`) of Ohad Sheelo, Tal Golan, and
Ari Pakman, "Gaussian BROJA Partial Information Decomposition in Closed Form"
(`arXiv:2610.13464v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2610_13464

section PosteriorErrorCovariance

/-- Conditional mean `E[M | A]` of a `EuclideanSpace ℝ ιM`-valued random vector `M` given `A`. -/
noncomputable def condMean {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] (M : Ω → EuclideanSpace ℝ ιM) (A : Ω → α) (P : Measure Ω) :
    Ω → EuclideanSpace ℝ ιM :=
  P[M | MeasurableSpace.comap A inferInstance]

/-- Definitional unfolding of `condMean`. -/
theorem condMean_def {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] (M : Ω → EuclideanSpace ℝ ιM) (A : Ω → α) (P : Measure Ω) :
    condMean M A P = P[M | MeasurableSpace.comap A inferInstance] := by
  rfl

/-- Average posterior-error covariance matrix
`Γ̄_A = E[(M - E[M | A])(M - E[M | A])ᵀ]` (`eq:average-posterior-error`). -/
noncomputable def avgPostCov {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] (M : Ω → EuclideanSpace ℝ ιM) (A : Ω → α) (P : Measure Ω) :
    Matrix ιM ιM ℝ :=
  fun i j ↦ ∫ ω, (M ω i - condMean M A P ω i) * (M ω j - condMean M A P ω j) ∂P

/-- Definitional unfolding of `avgPostCov`. -/
theorem avgPostCov_def {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] (M : Ω → EuclideanSpace ℝ ιM) (A : Ω → α) (P : Measure Ω) :
    avgPostCov M A P =
      fun i j ↦ ∫ ω, (M ω i - condMean M A P ω i) * (M ω j - condMean M A P ω j) ∂P := by
  rfl

/-- Entrywise evaluation of `avgPostCov`. -/
@[simp, grind =]
theorem avgPostCov_apply {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] (M : Ω → EuclideanSpace ℝ ιM) (A : Ω → α) (P : Measure Ω) (i j : ιM) :
    avgPostCov M A P i j =
      ∫ ω, (M ω i - condMean M A P ω i) * (M ω j - condMean M A P ω j) ∂P := by
  rfl

/-- The average posterior-error covariance matrix `avgPostCov M A P` is symmetric (Hermitian). -/
theorem isHermitian_avgPostCov {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] (M : Ω → EuclideanSpace ℝ ιM) (A : Ω → α) (P : Measure Ω) :
    (avgPostCov M A P).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  intro i j
  simp only [avgPostCov_apply, mul_comm]

/-- Each coordinate of the posterior estimation error `M - E[M | A]` belongs to `L²(P)` when
`M ∈ L²(P)`. -/
theorem memLp_coord_sub_condMean {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] {P : Measure Ω}
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P) (A : Ω → α) (i : ιM) :
    MemLp (fun ω ↦ M ω i - condMean M A P ω i) 2 P :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hM.sub (hM.condExp one_le_two))

private lemma inner_toEuclideanLin_eq_sum {ιM : Type*} [Fintype ιM] [DecidableEq ιM]
    (B : Matrix ιM ιM ℝ) (x y : EuclideanSpace ℝ ιM) :
    ⟪B.toEuclideanLin x, y⟫ = ∑ i, ∑ j, B i j * (x j * y i) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Integrability of quadratic/bilinear Euclidean inner products `⟪B X, Y⟫` for `X, Y ∈ L²(P)`. -/
theorem integrable_inner_toEuclideanLin {Ω ιM : Type*} [MeasurableSpace Ω]
    [Fintype ιM] [DecidableEq ιM] {P : Measure Ω}
    (B : Matrix ιM ιM ℝ) {X Y : Ω → EuclideanSpace ℝ ιM}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪B.toEuclideanLin (X ω), Y ω⟫) P := by
  simp_rw [inner_toEuclideanLin_eq_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hX).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hY)).const_mul (B i j)

private lemma integral_inner_toEuclideanLin_eq_trace {Ω ιM : Type*} [MeasurableSpace Ω]
    [Fintype ιM] [DecidableEq ιM] {P : Measure Ω}
    (B : Matrix ιM ιM ℝ) {X Y : Ω → EuclideanSpace ℝ ιM}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (C : Matrix ιM ιM ℝ)
    (hC : ∀ i j, ∫ ω, X ω i * Y ω j ∂P = C i j) :
    ∫ ω, ⟪B.toEuclideanLin (X ω), Y ω⟫ ∂P = (B * C).trace := by
  have hint : ∀ i j, Integrable (fun ω ↦ B i j * (X ω j * Y ω i)) P := fun i j ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hX).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hY)).const_mul (B i j)
  simp_rw [inner_toEuclideanLin_eq_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hC j i]

/-- Quadratic form of `avgPostCov M A P` along any vector `v : ιM → ℝ` as a mean-square error. -/
theorem dotProduct_mulVec_avgPostCov {Ω α ιM : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype ιM] {P : Measure Ω}
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P) (A : Ω → α) (v : ιM → ℝ) :
    v ⬝ᵥ (avgPostCov M A P *ᵥ v) =
      ∫ ω, (∑ i, v i * (M ω i - condMean M A P ω i)) ^ 2 ∂P := by
  have hint : ∀ i j, Integrable
      (fun ω ↦ v i * ((M ω i - condMean M A P ω i) * (M ω j - condMean M A P ω j)) * v j) P :=
    fun i j ↦ (((memLp_coord_sub_condMean hM A i).integrable_mul
      (memLp_coord_sub_condMean hM A j)).const_mul (v i)).mul_const (v j)
  have hexp : ∀ ω, (∑ i, v i * (M ω i - condMean M A P ω i)) ^ 2 =
      ∑ i, ∑ j, v i * ((M ω i - condMean M A P ω i) *
        (M ω j - condMean M A P ω j)) * v j := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, integral_const_mul, avgPostCov_apply]
  ring

/-- The average posterior-error covariance matrix `avgPostCov M A P` is positive semidefinite
whenever `M ∈ L²(P)`. -/
theorem posSemidef_avgPostCov {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] {P : Measure Ω}
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P) (A : Ω → α) :
    (avgPostCov M A P).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_avgPostCov M A P, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_avgPostCov hM A v]
  exact integral_nonneg fun ω ↦ sq_nonneg _

private lemma dotProduct_mulVec_avgPostCov_eq_condExp {Ω α ιM : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ιM]
    {P : Measure Ω} [IsFiniteMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P) (A : Ω → α) (v : ιM → ℝ) :
    v ⬝ᵥ (avgPostCov M A P *ᵥ v) =
      ∫ ω, ((fun ω' ↦ ∑ i, v i * M ω' i) ω -
        P[fun ω' ↦ ∑ i, v i * M ω' i | MeasurableSpace.comap A inferInstance] ω) ^ 2 ∂P := by
  rw [dotProduct_mulVec_avgPostCov hM A v]
  let T : EuclideanSpace ℝ ιM →L[ℝ] ℝ :=
    ∑ i, v i • EuclideanSpace.proj (𝕜 := ℝ) i
  have hT_apply : ∀ y : EuclideanSpace ℝ ιM, T y = ∑ i, v i * y i := fun y ↦ by
    simp [T, sum_apply, smul_apply, smul_eq_mul]
  have hcomm : (fun ω ↦ ∑ i, v i * condMean M A P ω i) =ᵐ[P]
      P[fun ω' ↦ ∑ i, v i * M ω' i | MeasurableSpace.comap A inferInstance] := by
    simpa [Function.comp_def, hT_apply, condMean_def] using
      T.comp_condExp_comm (m := MeasurableSpace.comap A inferInstance) (hM.integrable one_le_two)
  refine integral_congr_ae ?_
  filter_upwards [hcomm] with ω hω
  rw [← hω, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma integral_sub_condExp_mul_eq_zero {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : StronglyMeasurable[m] g) (hg2 : MemLp g 2 P) :
    ∫ ω, (f ω - P[f | m] ω) * g ω ∂P = 0 := by
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg2
  have hcfg_int : Integrable (fun ω ↦ P[f | m] ω * g ω) P :=
    (hf.condExp one_le_two).integrable_mul hg2
  have hpull := condExp_mul_of_stronglyMeasurable_right hg hfg_int (hf.integrable one_le_two)
  have heq : ∫ ω, f ω * g ω ∂P = ∫ ω, P[f | m] ω * g ω ∂P := by
    calc ∫ ω, f ω * g ω ∂P
        = ∫ ω, P[fun ω' ↦ f ω' * g ω' | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, (P[f | m] * g) ω ∂P := integral_congr_ae hpull
      _ = ∫ ω, P[f | m] ω * g ω ∂P := rfl
  simp_rw [sub_mul]
  rw [integral_sub hfg_int hcfg_int, heq, sub_self]

private lemma integral_sub_condExp_sq_le_of_orthog {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm₂ : m₂ ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 P)
    (horth : StronglyMeasurable[m₂] (fun ω ↦ P[f | m₂] ω - P[f | m₁] ω)) :
    ∫ ω, (f ω - P[f | m₂] ω) ^ 2 ∂P ≤ ∫ ω, (f ω - P[f | m₁] ω) ^ 2 ∂P := by
  have hf2 : MemLp (fun ω ↦ f ω - P[f | m₂] ω) 2 P := hf.sub (hf.condExp one_le_two)
  have h12 : MemLp (fun ω ↦ P[f | m₂] ω - P[f | m₁] ω) 2 P :=
    (hf.condExp one_le_two).sub (hf.condExp one_le_two)
  have hcross : ∫ ω, (f ω - P[f | m₂] ω) * (P[f | m₂] ω - P[f | m₁] ω) ∂P = 0 :=
    integral_sub_condExp_mul_eq_zero hm₂ hf horth h12
  have hint2 : Integrable (fun ω ↦ (f ω - P[f | m₂] ω) ^ 2) P := hf2.integrable_sq
  have hint_cross : Integrable
      (fun ω ↦ 2 * ((f ω - P[f | m₂] ω) * (P[f | m₂] ω - P[f | m₁] ω))) P :=
    (hf2.integrable_mul h12).const_mul 2
  have hint12 : Integrable (fun ω ↦ (P[f | m₂] ω - P[f | m₁] ω) ^ 2) P := h12.integrable_sq
  have hint2c : Integrable (fun ω ↦ (f ω - P[f | m₂] ω) ^ 2 +
      2 * ((f ω - P[f | m₂] ω) * (P[f | m₂] ω - P[f | m₁] ω))) P := hint2.add hint_cross
  have hexp : (fun ω ↦ (f ω - P[f | m₁] ω) ^ 2) =
      fun ω ↦ ((f ω - P[f | m₂] ω) ^ 2 +
        2 * ((f ω - P[f | m₂] ω) * (P[f | m₂] ω - P[f | m₁] ω))) +
        (P[f | m₂] ω - P[f | m₁] ω) ^ 2 := funext fun ω ↦ by ring
  rw [hexp, integral_add hint2c hint12, integral_add hint2 hint_cross,
    integral_const_mul, hcross, mul_zero, add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun ω ↦ sq_nonneg _)

private lemma condExp_sup_eq_of_condIndep_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {mZ mA mF : MeasurableSpace Ω}
    (hmZ : mZ ≤ mΩ) (hmA : mA ≤ mΩ) (hmF : mF ≤ mΩ)
    (hCI : CondIndep mZ mA mF hmZ P)
    {h : Ω → ℝ} (hh_nonneg : ∀ ω, 0 ≤ h ω) (hh : Measurable[mF] h) (hh_int : Integrable h P) :
    P[h | mA ⊔ mZ] =ᵐ[P] P[h | mZ] := by
  have hsimple : ∀ s : @SimpleFunc Ω mF ℝ,
      P[s | mA ⊔ mZ] =ᵐ[P] P[s | mZ] := by
    intro s
    refine @SimpleFunc.induction Ω ℝ mF _
      (fun s ↦ P[s | mA ⊔ mZ] =ᵐ[P] P[s | mZ]) ?_ ?_ s
    · intro c H hH
      have hs_eq : ⇑((@SimpleFunc.const Ω ℝ mF c).piecewise H hH (@SimpleFunc.const Ω ℝ mF 0)) =
          c • H.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : ω ∈ H <;> simp [hω]
      rw [hs_eq]
      filter_upwards [condExp_smul (m := mA ⊔ mZ) c (H.indicator (fun _ ↦ (1 : ℝ))),
        condExp_smul (m := mZ) c (H.indicator (fun _ ↦ (1 : ℝ))),
        TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmA hmZ hmF hCI hH]
        with ω h1 h2 h3
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2, h3]
    · intro s₁ s₂ _ hs₁ hs₂
      have hint1 : Integrable (s₁ : Ω → ℝ) P :=
        Integrable.of_bound (s₁.measurable.mono hmF le_rfl).aestronglyMeasurable
          ((s₁.range.sup (fun x ↦ ‖x‖₊) : NNReal) : ℝ)
          (Eventually.of_forall fun ω ↦ by
            exact_mod_cast Finset.le_sup (f := fun x ↦ ‖x‖₊) (s₁.mem_range_self ω))
      have hint2 : Integrable (s₂ : Ω → ℝ) P :=
        Integrable.of_bound (s₂.measurable.mono hmF le_rfl).aestronglyMeasurable
          ((s₂.range.sup (fun x ↦ ‖x‖₊) : NNReal) : ℝ)
          (Eventually.of_forall fun ω ↦ by
            exact_mod_cast Finset.le_sup (f := fun x ↦ ‖x‖₊) (s₂.mem_range_self ω))
      have hadd : (⇑(s₁ + s₂) : Ω → ℝ) = s₁ + s₂ := rfl
      rw [hadd]
      filter_upwards [condExp_add hint1 hint2 (mA ⊔ mZ), condExp_add hint1 hint2 mZ, hs₁, hs₂]
        with ω ha1 ha2 h1 h2
      simp only [Pi.add_apply] at ha1 ha2 ⊢
      rw [ha1, ha2, h1, h2]
  let h_enn : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (h ω)
  have hh_enn : Measurable[mF] h_enn := ENNReal.measurable_ofReal.comp hh
  let sn : ℕ → @SimpleFunc Ω mF ℝ :=
    fun n ↦ (@SimpleFunc.eapprox Ω mF h_enn n).map ENNReal.toReal
  have hsn_le : ∀ n ω, sn n ω ≤ h ω := fun n ω ↦ by
    have hle : (@SimpleFunc.eapprox Ω mF h_enn n) ω ≤ h_enn ω :=
      (le_iSup (fun k ↦ ((@SimpleFunc.eapprox Ω mF h_enn k : @SimpleFunc Ω mF ℝ≥0∞) ω))
        n).trans_eq (@SimpleFunc.iSup_eapprox_apply Ω mF h_enn hh_enn ω)
    simpa [sn, h_enn, ENNReal.toReal_ofReal (hh_nonneg ω)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hsn_tendsto : ∀ ω, Tendsto (fun n ↦ sn n ω) atTop (𝓝 (h ω)) := fun ω ↦ by
    have hlim := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
      (@SimpleFunc.tendsto_eapprox Ω mF h_enn hh_enn ω)
    rw [ENNReal.toReal_ofReal (hh_nonneg ω)] at hlim
    exact hlim
  have hsn_int : ∀ n, Integrable (fun ω ↦ sn n ω) P := fun n ↦ by
    refine hh_int.mono' ((sn n).measurable.mono hmF le_rfl).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω ↦
      (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le (hsn_le n ω)
  have hle_sup : mA ⊔ mZ ≤ mΩ := sup_le hmA hmZ
  have ht1 : Tendsto (fun n ↦ condExpL1 hle_sup P (fun ω ↦ sn n ω)) atTop
      (𝓝 (condExpL1 hle_sup P h)) :=
    tendsto_condExpL1_of_dominated_convergence hle_sup h (fun n ↦ (hsn_int n).1) hh_int
      (fun n ↦ Eventually.of_forall fun ω ↦
        (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le (hsn_le n ω))
      (Eventually.of_forall hsn_tendsto)
  have ht2 : Tendsto (fun n ↦ condExpL1 hmZ P (fun ω ↦ sn n ω)) atTop
      (𝓝 (condExpL1 hmZ P h)) :=
    tendsto_condExpL1_of_dominated_convergence hmZ h (fun n ↦ (hsn_int n).1) hh_int
      (fun n ↦ Eventually.of_forall fun ω ↦
        (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le (hsn_le n ω))
      (Eventually.of_forall hsn_tendsto)
  have hL1_eq : ∀ n, condExpL1 hle_sup P (fun ω ↦ sn n ω) = condExpL1 hmZ P (fun ω ↦ sn n ω) := by
    intro n
    ext1
    exact (condExp_ae_eq_condExpL1 hle_sup (fun ω ↦ sn n ω)).symm.trans
      ((hsimple (sn n)).trans (condExp_ae_eq_condExpL1 hmZ (fun ω ↦ sn n ω)))
  have hlim_eq : condExpL1 hle_sup P h = condExpL1 hmZ P h :=
    tendsto_nhds_unique_of_eventuallyEq ht1 ht2 (Eventually.of_forall hL1_eq)
  exact (condExp_ae_eq_condExpL1 hle_sup h).trans
    ((Lp.ext_iff.mp hlim_eq).trans (condExp_ae_eq_condExpL1 hmZ h).symm)

private lemma condExp_sup_eq_of_condIndep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {mZ mA mF : MeasurableSpace Ω}
    (hmZ : mZ ≤ mΩ) (hmA : mA ≤ mΩ) (hmF : mF ≤ mΩ)
    (hCI : CondIndep mZ mA mF hmZ P)
    {f : Ω → ℝ} (hf : StronglyMeasurable[mF] f) (hf_int : Integrable f P) :
    P[f | mA ⊔ mZ] =ᵐ[P] P[f | mZ] := by
  let fpos : Ω → ℝ := fun ω ↦ max (f ω) 0
  let fneg : Ω → ℝ := fun ω ↦ max (-f ω) 0
  have hpos := condExp_sup_eq_of_condIndep_nonneg hmZ hmA hmF hCI
    (fun ω ↦ le_max_right _ _) (hf.measurable.max measurable_const) hf_int.pos_part
  have hneg := condExp_sup_eq_of_condIndep_nonneg hmZ hmA hmF hCI
    (fun ω ↦ le_max_right _ _) (hf.measurable.neg.max measurable_const) hf_int.neg_part
  have hf_eq : f = fpos - fneg := funext fun ω ↦ (max_zero_sub_max_neg_zero_eq_self (f ω)).symm
  rw [hf_eq]
  filter_upwards [condExp_sub hf_int.pos_part hf_int.neg_part (mA ⊔ mZ),
    condExp_sub hf_int.pos_part hf_int.neg_part mZ, hpos, hneg] with ω hs1 hs2 hp hn
  simp only [fpos, fneg, Pi.sub_apply, Pi.neg_apply] at hs1 hs2 hp hn ⊢
  rw [hs1, hs2, hp, hn]

/-- **Garbling cannot improve posterior mean-square error (`lem:posterior-mse`)**: if `M` has
finite second moments and `M - Z - A` is a Markov chain (`M ⟂ᵢ[Z, hZ; P] A`), then
`avgPostCov M Z P ≤ avgPostCov M A P` in the Loewner order. -/
theorem avgPostCov_le_of_condIndepFun {Ω αZ αA ιM : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace αZ] [MeasurableSpace αA] [Fintype ιM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P)
    {Z : Ω → αZ} (hZ : Measurable Z) {A : Ω → αA} (hA : Measurable A)
    (hci : M ⟂ᵢ[Z, hZ; P] A) :
    avgPostCov M Z P ≤ avgPostCov M A P := by
  let M' : Ω → EuclideanSpace ℝ ιM := hM.aestronglyMeasurable.mk M
  have hM'_meas : Measurable M' := hM.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hMM' : M =ᵐ[P] M' := hM.aestronglyMeasurable.ae_eq_mk
  have hci' : M' ⟂ᵢ[Z, hZ; P] A := hci.congr'
    (Measure.ae_ae_of_ae_comp ((condExpKernel_comp_trim (μ := P) hZ.comap_le).symm ▸ hMM'))
    (Eventually.of_forall fun _ ↦ EventuallyEq.rfl)
  rw [condIndepFun_iff_condIndep] at hci'
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_avgPostCov M A P).sub (isHermitian_avgPostCov M Z P), fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
    dotProduct_mulVec_avgPostCov_eq_condExp hM Z v,
    dotProduct_mulVec_avgPostCov_eq_condExp hM A v]
  let f : Ω → ℝ := fun ω ↦ ∑ i, v i * M ω i
  let f' : Ω → ℝ := fun ω ↦ ∑ i, v i * M' ω i
  have hff' : f =ᵐ[P] f' := by filter_upwards [hMM'] with ω hω; simp [f, f', hω]
  have hf_mem : MemLp f 2 P := by
    have hfeq : f = ∑ i, fun ω ↦ v i * M ω i := by ext ω; simp [f]
    rw [hfeq]
    exact memLp_finsetSum' _ fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hM).const_mul (v i)
  have hf'_mem : MemLp f' 2 P := hf_mem.ae_eq hff'
  have hf'_sm : StronglyMeasurable[MeasurableSpace.comap M' inferInstance] f' := by
    have hf'_eq : f' = ∑ i, fun ω ↦ v i * M' ω i := by ext ω; simp [f']
    rw [hf'_eq]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).comp_stronglyMeasurable
        (comap_measurable M').stronglyMeasurable
  have hdrop := condExp_sup_eq_of_condIndep hZ.comap_le hA.comap_le hM'_meas.comap_le
    hci'.symm hf'_sm (hf'_mem.integrable one_le_two)
  have horth : StronglyMeasurable[MeasurableSpace.comap A inferInstance ⊔
      MeasurableSpace.comap Z inferInstance]
      (fun ω ↦ P[f' | MeasurableSpace.comap A inferInstance ⊔
        MeasurableSpace.comap Z inferInstance] ω -
        P[f' | MeasurableSpace.comap A inferInstance] ω) :=
    stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono le_sup_left)
  have hle_sup := integral_sub_condExp_sq_le_of_orthog (sup_le hA.comap_le hZ.comap_le)
    hf'_mem horth
  have heqZ : ∫ ω, (f ω - P[f | MeasurableSpace.comap Z inferInstance] ω) ^ 2 ∂P =
      ∫ ω, (f' ω - P[f' | MeasurableSpace.comap A inferInstance ⊔
        MeasurableSpace.comap Z inferInstance] ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hff', condExp_congr_ae (m := MeasurableSpace.comap Z inferInstance) hff',
      hdrop] with ω h1 h2 h3
    rw [h1, h2, ← h3]
  have heqA : ∫ ω, (f ω - P[f | MeasurableSpace.comap A inferInstance] ω) ^ 2 ∂P =
      ∫ ω, (f' ω - P[f' | MeasurableSpace.comap A inferInstance] ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hff', condExp_congr_ae (m := MeasurableSpace.comap A inferInstance) hff']
      with ω h1 h2
    rw [h1, h2]
  rw [heqZ, heqA]
  exact hle_sup

/-- The average posterior-error covariance matrix is bounded above in the Loewner order by the
unconditional covariance matrix: `avgPostCov M A P ≤ TauCeti.covMatrix (P.map M)`. -/
theorem avgPostCov_le_covMatrix {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P)
    {A : Ω → α} (hA : Measurable A) :
    avgPostCov M A P ≤ TauCeti.covMatrix (P.map M) := by
  have hcomap_bot :
      MeasurableSpace.comap (fun _ : Ω ↦ ()) (inferInstance : MeasurableSpace Unit) = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro _ ⟨s, _, rfl⟩
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨⟨⟩, hs⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun ⟨⟩ ↦ hs
      rw [huniv]; simp
  have hcov_eq : avgPostCov M (fun _ : Ω ↦ ()) P = TauCeti.covMatrix (P.map M) := by
    ext i j
    rw [avgPostCov_apply, TauCeti.covMatrix_apply, condMean_def, hcomap_bot, condExp_bot,
      covariance_map (by fun_prop) (by fun_prop) hM.aemeasurable, covariance]
    have hi : (∫ x, M x ∂P) i = ∫ x, M x i ∂P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hM.integrable one_le_two)).symm
    have hj : (∫ x, M x ∂P) j = ∫ x, M x j ∂P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hM.integrable one_le_two)).symm
    dsimp only
    rw [hi, hj]
    rfl
  rw [← hcov_eq, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_avgPostCov M _ P).sub (isHermitian_avgPostCov M A P), fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
    dotProduct_mulVec_avgPostCov_eq_condExp hM A v,
    dotProduct_mulVec_avgPostCov_eq_condExp hM (fun _ : Ω ↦ ()) v]
  let f : Ω → ℝ := fun ω ↦ ∑ i, v i * M ω i
  have hf_mem : MemLp f 2 P := by
    have hfeq : f = ∑ i, fun ω ↦ v i * M ω i := by ext ω; simp [f]
    rw [hfeq]
    exact memLp_finsetSum' _ fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hM).const_mul (v i)
  have horth : StronglyMeasurable[MeasurableSpace.comap A inferInstance]
      (fun ω ↦ P[f | MeasurableSpace.comap A inferInstance] ω -
        P[f | MeasurableSpace.comap (fun _ : Ω ↦ ()) (inferInstance : MeasurableSpace Unit)] ω) :=
    stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (hcomap_bot ▸ bot_le))
  exact integral_sub_condExp_sq_le_of_orthog hA.comap_le hf_mem horth

/-- **Total-covariance trace identity**: for any symmetric matrix `B`,
`tr(B Γ̄_A) + E[⟪B(E[M|A] - E[M]), E[M|A] - E[M]⟫] = tr(B Σ_M)`. -/
theorem trace_mul_avgPostCov_add_integral_condMean {Ω α ιM : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ιM] [DecidableEq ιM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P)
    {A : Ω → α} (hA : Measurable A)
    {B : Matrix ιM ιM ℝ} (hB : B.IsHermitian) :
    (B * avgPostCov M A P).trace +
        ∫ ω, ⟪B.toEuclideanLin (condMean M A P ω - ∫ ω', M ω' ∂P),
          condMean M A P ω - ∫ ω', M ω' ∂P⟫ ∂P =
      (B * TauCeti.covMatrix (P.map M)).trace := by
  set μ_M : EuclideanSpace ℝ ιM := ∫ ω', M ω' ∂P
  set M_hat : Ω → EuclideanSpace ℝ ιM := condMean M A P
  have hM_hat_mem : MemLp M_hat 2 P := hM.condExp one_le_two
  have h_err_mem : MemLp (fun ω ↦ M ω - M_hat ω) 2 P := hM.sub hM_hat_mem
  have h_cen_mem : MemLp (fun ω ↦ M_hat ω - μ_M) 2 P := hM_hat_mem.sub (memLp_const μ_M)
  have hsym : B.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have h_tot : ∫ ω, ⟪B.toEuclideanLin (M ω - μ_M), M ω - μ_M⟫ ∂P =
      (B * TauCeti.covMatrix (P.map M)).trace := by
    have hcont :
        Continuous (fun y : EuclideanSpace ℝ ιM ↦ ⟪B.toEuclideanLin (y - μ_M), y - μ_M⟫) :=
      (B.toEuclideanLin.toContinuousLinearMap.continuous.comp
        (continuous_id.sub continuous_const)).inner (continuous_id.sub continuous_const)
    have hmap : ∫ ω, ⟪B.toEuclideanLin (M ω - μ_M), M ω - μ_M⟫ ∂P =
        ∫ y, ⟪B.toEuclideanLin (y - μ_M), y - μ_M⟫ ∂(P.map M) :=
      (integral_map hM.aemeasurable hcont.aestronglyMeasurable).symm
    have hμ_map : μ_M = ∫ y, y ∂(P.map M) :=
      (integral_map hM.aemeasurable aestronglyMeasurable_id).symm
    have hM_map_mem : MemLp id 2 (P.map M) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hM.aemeasurable).2 hM
    rw [hmap, hμ_map]
    exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      (P.map M) hM_map_mem B
  have h_err_eq : ∫ ω, ⟪B.toEuclideanLin (M ω - M_hat ω), M ω - M_hat ω⟫ ∂P =
      (B * avgPostCov M A P).trace :=
    integral_inner_toEuclideanLin_eq_trace B h_err_mem h_err_mem (avgPostCov M A P)
      fun i j ↦ (avgPostCov_apply M A P i j).symm
  have h_cross : ∫ ω, ⟪B.toEuclideanLin (M ω - M_hat ω), M_hat ω - μ_M⟫ ∂P = 0 := by
    rw [integral_inner_toEuclideanLin_eq_trace B h_err_mem h_cen_mem 0 fun i j ↦ ?_]
    · simp
    · have hM_i : MemLp (fun ω ↦ M ω i) 2 P := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hM
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm
        (m := MeasurableSpace.comap A inferInstance) (hM.integrable one_le_two)
      have h_ae : (fun ω ↦ (M ω i - M_hat ω i) * (M_hat ω j - μ_M j)) =ᵐ[P]
          fun ω ↦ (M ω i - P[fun ω' ↦ M ω' i | MeasurableSpace.comap A inferInstance] ω) *
            (M_hat ω j - μ_M j) := by
        filter_upwards [hcomm] with ω hω
        have hω' : M_hat ω i = P[fun ω' ↦ M ω' i | MeasurableSpace.comap A inferInstance] ω := hω
        rw [hω']
      have hg_sm : StronglyMeasurable[MeasurableSpace.comap A inferInstance]
          (fun ω ↦ M_hat ω j - μ_M j) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_stronglyMeasurable
          stronglyMeasurable_condExp).sub stronglyMeasurable_const
      simp only [PiLp.sub_apply, Matrix.zero_apply]
      rw [integral_congr_ae h_ae]
      exact integral_sub_condExp_mul_eq_zero hA.comap_le hM_i hg_sm
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' h_cen_mem)
  have hpt : (fun ω ↦ ⟪B.toEuclideanLin (M ω - μ_M), M ω - μ_M⟫) =
      fun ω ↦ (⟪B.toEuclideanLin (M ω - M_hat ω), M ω - M_hat ω⟫ +
        2 * ⟪B.toEuclideanLin (M ω - M_hat ω), M_hat ω - μ_M⟫) +
        ⟪B.toEuclideanLin (M_hat ω - μ_M), M_hat ω - μ_M⟫ := by
    ext ω
    have hsplit : M ω - μ_M = (M ω - M_hat ω) + (M_hat ω - μ_M) := by abel
    have hcross_sym : ⟪B.toEuclideanLin (M_hat ω - μ_M), M ω - M_hat ω⟫ =
        ⟪B.toEuclideanLin (M ω - M_hat ω), M_hat ω - μ_M⟫ :=
      (real_inner_comm _ _).trans (hsym (M ω - M_hat ω) (M_hat ω - μ_M)).symm
    rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, hcross_sym]
    ring
  have hint1 := integrable_inner_toEuclideanLin B h_err_mem h_err_mem
  have hint2 := (integrable_inner_toEuclideanLin B h_err_mem h_cen_mem).const_mul 2
  have hint3 := integrable_inner_toEuclideanLin B h_cen_mem h_cen_mem
  have hadd12 : Integrable (fun ω ↦ ⟪B.toEuclideanLin (M ω - M_hat ω), M ω - M_hat ω⟫ +
      2 * ⟪B.toEuclideanLin (M ω - M_hat ω), M_hat ω - μ_M⟫) P := hint1.add hint2
  rw [← h_tot, ← h_err_eq, hpt, integral_add hadd12 hint3, integral_add hint1 hint2,
    integral_const_mul, h_cross, mul_zero, add_zero]

/-- For `(ρ.fst)`-almost every `a`, the conditional law `ρ.condKernel a` of `M` given `A = a` has
finite second moments. -/
theorem ae_memLp_two_condKernel {Ω α ιM : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype ιM] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P)
    {A : Ω → α} (hA : Measurable A) :
    let ρ := P.map (fun ω ↦ (A ω, M ω))
    ∀ᵐ a ∂ρ.fst, MemLp id 2 (ρ.condKernel a) := by
  intro ρ
  have hsq_P : Integrable (fun ω ↦ ‖M ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  have hsq_sm : StronglyMeasurable (fun p : α × EuclideanSpace ℝ ιM ↦ ‖p.2‖ ^ 2) := by
    fun_prop
  have hsq_ρ : Integrable (fun p : α × EuclideanSpace ℝ ιM ↦ ‖p.2‖ ^ 2) ρ :=
    (integrable_map_measure hsq_sm.aestronglyMeasurable (hA.aemeasurable.prodMk hM.aemeasurable)).2
      hsq_P
  filter_upwards [hsq_ρ.condKernel_ae] with a ha
  exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ha

/-- Representation of `condMean M A P` via the regular conditional kernel `ρ.condKernel`. -/
theorem condMean_ae_eq_integral_condKernel {Ω α ιM : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ιM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P)
    {A : Ω → α} (hA : Measurable A) :
    let ρ := P.map (fun ω ↦ (A ω, M ω))
    AEStronglyMeasurable (fun a ↦ ∫ y, y ∂(ρ.condKernel a)) ρ.fst ∧
      condMean M A P =ᵐ[P] fun ω ↦ ∫ y, y ∂(ρ.condKernel (A ω)) := by
  intro ρ
  have hAM_meas : AEMeasurable (fun ω ↦ (A ω, M ω)) P := hA.aemeasurable.prodMk hM.aemeasurable
  have hfst : ρ.fst = P.map A := Measure.fst_map_prodMk₀ hA.aemeasurable hM.aemeasurable
  have hcond_eq : ∀ᵐ a ∂ρ.fst, condDistrib M A P a = ρ.condKernel a :=
    eq_condKernel_of_measure_eq_compProd (ρ := ρ) (condDistrib M A P)
      (by rw [hfst, compProd_map_condDistrib hA.aemeasurable hM.aemeasurable])
  have hid_ρ : Integrable (fun p : α × EuclideanSpace ℝ ιM ↦ p.2) ρ :=
    (integrable_map_measure measurable_snd.aemeasurable.aestronglyMeasurable hAM_meas).2
      (hM.integrable one_le_two)
  refine ⟨hid_ρ.1.integral_condKernel, ?_⟩
  have hcd := condExp_ae_eq_integral_condDistrib' hA (hM.integrable one_le_two)
  have hae_A : ∀ᵐ ω ∂P, condDistrib M A P (A ω) = ρ.condKernel (A ω) :=
    ae_of_ae_map hA.aemeasurable (hfst ▸ hcond_eq)
  filter_upwards [hcd, hae_A] with ω h1 h2
  rw [condMean_def, h1, h2]

private lemma integrable_and_integral_covMatrix_condKernel {Ω α ιM : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ιM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P)
    {A : Ω → α} (hA : Measurable A) (i j : ιM) :
    let ρ := P.map (fun ω ↦ (A ω, M ω))
    Integrable (fun a ↦ TauCeti.covMatrix (ρ.condKernel a) i j) ρ.fst ∧
      avgPostCov M A P i j = ∫ a, TauCeti.covMatrix (ρ.condKernel a) i j ∂ρ.fst := by
  intro ρ
  have hAM_meas : AEMeasurable (fun ω ↦ (A ω, M ω)) P := hA.aemeasurable.prodMk hM.aemeasurable
  let m_cond : α → EuclideanSpace ℝ ιM := fun a ↦ ∫ y, y ∂(ρ.condKernel a)
  obtain ⟨hm_cond_asm, hcm_ae⟩ := condMean_ae_eq_integral_condKernel hM hA
  have h_err_ae : (fun ω ↦ (M ω i - condMean M A P ω i) * (M ω j - condMean M A P ω j)) =ᵐ[P]
      fun ω ↦ (M ω i - m_cond (A ω) i) * (M ω j - m_cond (A ω) j) := by
    filter_upwards [hcm_ae] with ω hω; rw [hω]
  let g : α × EuclideanSpace ℝ ιM → ℝ :=
    fun p ↦ (p.2 i - m_cond p.1 i) * (p.2 j - m_cond p.1 j)
  have hg_asm : AEStronglyMeasurable g ρ := by
    have hpi : AEStronglyMeasurable (fun p : α × EuclideanSpace ℝ ιM ↦ p.2 i) ρ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        measurable_snd).aemeasurable.aestronglyMeasurable
    have hpj : AEStronglyMeasurable (fun p : α × EuclideanSpace ℝ ιM ↦ p.2 j) ρ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        measurable_snd).aemeasurable.aestronglyMeasurable
    have hqmp : QuasiMeasurePreserving Prod.fst ρ ρ.fst := ⟨measurable_fst.aemeasurable, .rfl⟩
    have hmi : AEStronglyMeasurable (fun p : α × EuclideanSpace ℝ ιM ↦ m_cond p.1 i) ρ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        hm_cond_asm).comp_quasiMeasurePreserving hqmp
    have hmj : AEStronglyMeasurable (fun p : α × EuclideanSpace ℝ ιM ↦ m_cond p.1 j) ρ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable
        hm_cond_asm).comp_quasiMeasurePreserving hqmp
    exact (hpi.sub hmi).mul (hpj.sub hmj)
  have hg_int_ρ : Integrable g ρ := (integrable_map_measure hg_asm hAM_meas).2
    (((memLp_coord_sub_condMean hM A i).integrable_mul
      (memLp_coord_sub_condMean hM A j)).congr h_err_ae)
  have hae_cov : (fun a ↦ ∫ y, g (a, y) ∂(ρ.condKernel a)) =ᵐ[ρ.fst]
      fun a ↦ TauCeti.covMatrix (ρ.condKernel a) i j := by
    filter_upwards [ae_memLp_two_condKernel hM hA] with a ha_mem
    have hprob : IsProbabilityMeasure (ρ.condKernel a) := inferInstance
    have hi : (∫ y, y ∂(ρ.condKernel a)) i = ∫ y, y i ∂(ρ.condKernel a) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (ha_mem.integrable one_le_two)).symm
    have hj : (∫ y, y ∂(ρ.condKernel a)) j = ∫ y, y j ∂(ρ.condKernel a) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (ha_mem.integrable one_le_two)).symm
    rw [TauCeti.covMatrix_apply, covariance]
    dsimp only [g, m_cond]
    rw [hi, hj]
  refine ⟨hg_int_ρ.integral_condKernel.congr hae_cov, ?_⟩
  rw [avgPostCov_apply, integral_congr_ae h_err_ae, ← integral_map hAM_meas hg_asm]
  have hg_int_cp : Integrable g (ρ.fst ⊗ₘ ρ.condKernel) := by rwa [ρ.disintegrate ρ.condKernel]
  have hdis : ∫ p, g p ∂ρ = ∫ a, ∫ y, g (a, y) ∂(ρ.condKernel a) ∂ρ.fst := by
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    exact integral_compProd hg_int_cp
  exact hdis.trans (integral_congr_ae hae_cov)

/-- Entrywise integrability of the conditional covariance matrix
`TauCeti.covMatrix (ρ.condKernel a)` with respect to `ρ.fst`. -/
theorem integrable_covMatrix_condKernel {Ω α ιM : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ιM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P)
    {A : Ω → α} (hA : Measurable A) (i j : ιM) :
    let ρ := P.map (fun ω ↦ (A ω, M ω))
    Integrable (fun a ↦ TauCeti.covMatrix (ρ.condKernel a) i j) ρ.fst :=
  (integrable_and_integral_covMatrix_condKernel hM hA i j).1

/-- Disintegration of the average posterior-error covariance (`eq:average-posterior-error`):
`avgPostCov M A P` equals the `(P.map A)`-expectation of the conditional covariance matrices
`TauCeti.covMatrix (ρ.condKernel a)`. -/
theorem avgPostCov_eq_integral_covMatrix_condKernel {Ω α ιM : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype ιM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → EuclideanSpace ℝ ιM} (hM : MemLp M 2 P)
    {A : Ω → α} (hA : Measurable A) (i j : ιM) :
    let ρ := P.map (fun ω ↦ (A ω, M ω))
    avgPostCov M A P i j = ∫ a, TauCeti.covMatrix (ρ.condKernel a) i j ∂ρ.fst :=
  (integrable_and_integral_covMatrix_condKernel hM hA i j).2

end PosteriorErrorCovariance

end Papers.arxiv_2610_13464
