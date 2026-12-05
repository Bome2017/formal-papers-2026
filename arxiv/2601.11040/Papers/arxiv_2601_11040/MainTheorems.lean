module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, "Certifying unknown-basis
   pure-state entanglement dimensionality with few measurement settings", arXiv:2601.11040,
   https://arxiv.org/abs/2601.11040. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2601_11040.HaarCoherence
public import Papers.arxiv_2601_11040.MatrixChernoff
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Probability.Product
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Probability.Moments.SubGaussian.Matrix

/-!
# Main Theorems: Pauli Sampling, Haar Rotations, and Noise Robustness

This module proves the headline theorems of `arXiv:2601.11040` unconditionally under standard
Lean axioms:

## Main definitions
- `nonIdUniformSample`: uniform i.i.d. probability measure on `K`-tuples of non-identity
  operator-basis indices `{a : κ // a ≠ idIdx}`.

## Main results
- `theorem_main`, `theorem_main_one`: **Theorem 1** (`theorem:main`, `main.tex:291-300`),
  showing `K > 6 μ₀ log(χ / η)` random Pauli samples achieve
  `rank({|ṽ_P⟩}_{P ∈ S}) = χ² - 1` with probability at least `1 - η`.
- `corollary_main`, `corollary_main_one`: **Corollary 1** (`coro:main`, `main.tex:305-315`),
  showing that under a Haar-random unitary `U ∈ U(d)`,
  `K > 2880 π² χ² log(d χ² / η) log(χ / η)` random Pauli samples achieve
  `rank({|ṽ_{U† P U}⟩}_{P ∈ S}) = χ² - 1` with probability at least `1 - η`.
- `projectedCM_worst_case_recovery`, `projectedCM_haar_rotated_recovery`: the full bipartite
  projected correlation matrix recovery theorem (**Informal Theorem**, `main.tex:250-252`),
  recovering `rank(T_{S ∪ {I}}) = χ²` with `O(d χ log(χ / η))` samples in the worst case
  (hence `O(d χ² log(χ / η))`) and `O(χ² log(d χ² / η) log(χ / η))` after local Haar
  rotations `U_A ⊗ U_B`.
- `noise_singularValues_bound`, `noise_singularValues_high_prob`: **Proposition 1**
  (`main.tex:325-327`), bounding all singular values of a sub-Gaussian measurement noise
  matrix `δT_S` by `O(√|S| ε)` with high probability via
  `TauCeti.Probability.Moments.SubGaussian.Matrix`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal NNReal Kronecker InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2601_11040

/-! ### Section 1: Uniform i.i.d. sampling measure on non-identity operators -/

/-- Nonempty instance on `{a : κ // a ≠ idIdx}` whenever `2 ≤ Fintype.card κ`. -/
theorem nonempty_subtype_ne_of_two_le_card {κ : Type*} [Fintype κ] (idIdx : κ)
    (hcard : 2 ≤ Fintype.card κ) : Nonempty {a : κ // a ≠ idIdx} := by
  classical
  have hpos : 0 < (Finset.univ.erase idIdx).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ idIdx), Finset.card_univ]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨a, (Finset.mem_erase.mp ha).1⟩⟩

/-- The uniform i.i.d. probability measure on `K`-tuples of elements of a nonempty finite type
`α`, defined via `Cslib.Probability.PMF.uniformOfFintype`. -/
@[expose] def uniformTupleMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (K : ℕ) : Measure (Fin K → α) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin K → α)).toMeasure

instance uniformTupleMeasure_isProbability (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] (K : ℕ) :
    IsProbabilityMeasure (uniformTupleMeasure α K) := by
  dsimp [uniformTupleMeasure]
  infer_instance

/-- `uniformTupleMeasure α K` agrees with the `K`-fold product of the single-coordinate
uniform measure. -/
theorem uniformTupleMeasure_eq_pi (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (K : ℕ) :
    uniformTupleMeasure α K =
      Measure.pi (fun _ : Fin K ↦ (Cslib.Probability.PMF.uniformOfFintype α).toMeasure) := by
  have hpmf : Cslib.Probability.PMF.uniformOfFintype (Fin K → α) =
      Cslib.Probability.PMF.pi (fun _ : Fin K ↦ Cslib.Probability.PMF.uniformOfFintype α) := by
    ext ω
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, Cslib.Probability.PMF.pi_apply,
      ENNReal.inv_pow]
  rw [uniformTupleMeasure, hpmf, Cslib.Probability.PMF.toMeasure_pi]

/-- Coordinate projections under `uniformTupleMeasure α K` are mutually independent. -/
theorem iIndepFun_eval_uniformTupleMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (K : ℕ) :
    iIndepFun (fun (k : Fin K) (ω : Fin K → α) ↦ ω k) (uniformTupleMeasure α K) := by
  rw [uniformTupleMeasure_eq_pi]
  exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)

/-- Expectation of a function of the `k`-th coordinate under `uniformTupleMeasure α K`. -/
theorem integral_eval_uniformTupleMeasure {α E : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : ℕ) (k : Fin K) (f : α → E) :
    ∫ ω, f (ω k) ∂uniformTupleMeasure α K =
      (Fintype.card α : ℝ)⁻¹ • ∑ a : α, f a := by
  rw [uniformTupleMeasure_eq_pi]
  have hmp : MeasurePreserving (fun ω : Fin K → α ↦ ω k)
      (Measure.pi (fun _ : Fin K ↦ (Cslib.Probability.PMF.uniformOfFintype α).toMeasure))
      (Cslib.Probability.PMF.uniformOfFintype α).toMeasure :=
    measurePreserving_eval (fun _ : Fin K ↦ (Cslib.Probability.PMF.uniformOfFintype α).toMeasure) k
  have hint :
      ∫ ω, f (ω k)
          ∂Measure.pi (fun _ : Fin K ↦ (Cslib.Probability.PMF.uniformOfFintype α).toMeasure) =
        ∫ a, f a ∂(Cslib.Probability.PMF.uniformOfFintype α).toMeasure := by
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map (measurable_pi_apply k).aemeasurable
      MeasureTheory.AEStronglyMeasurable.of_discrete]
  rw [hint, MeasureTheory.integral_fintype (Integrable.of_finite)]
  have hmass (a : α) :
      ((Cslib.Probability.PMF.uniformOfFintype α).toMeasure).real {a} =
        (Fintype.card α : ℝ)⁻¹ := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a),
      Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hmass]
  rw [← Finset.smul_sum]

/-- Uniform i.i.d. measure on `K`-tuples of non-identity basis indices `{a : κ // a ≠ idIdx}`. -/
@[expose] def nonIdUniformSample {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ]
    (idIdx : κ) [Nonempty {a : κ // a ≠ idIdx}] (K : ℕ) :
    Measure (Fin K → {a : κ // a ≠ idIdx}) :=
  uniformTupleMeasure {a : κ // a ≠ idIdx} K

instance nonIdUniformSample_isProbability {κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] (idIdx : κ) [Nonempty {a : κ // a ≠ idIdx}] (K : ℕ) :
    IsProbabilityMeasure (nonIdUniformSample idIdx K) := by
  dsimp [nonIdUniformSample]
  infer_instance

/-- An injective linear map preserves the `finrank` of any submodule. -/
theorem finrank_map_of_injective {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M →ₗ[ℂ] N) (hf : Function.Injective f)
    (S : Submodule ℂ M) :
    Module.finrank ℂ (S.map f) = Module.finrank ℂ S := by
  have hrange : LinearMap.range (f.domRestrict S) = S.map f := by
    ext y; simp [Submodule.mem_map]
  rw [← hrange]
  exact (LinearEquiv.ofInjective (f.domRestrict S)
    (fun x y h ↦ Subtype.ext (hf h))).finrank_eq.symm

/-! ### Section 2: Orthonormal coordinates on `(ℂ ∙ |e_I⟩)ᗮ` and Theorem 1 (`theorem:main`) -/

/-- Dimension of the orthogonal complement `(ℂ ∙ diagUnitVec χ)ᗮ` is `χ² - 1` for `χ ≥ 1`. -/
private theorem finrank_orthogonal_diagUnitVec {χ : ℕ} (hχ : 1 ≤ χ) :
    Module.finrank ℂ (ℂ ∙ diagUnitVec χ)ᗮ = χ ^ 2 - 1 := by
  have hnorm : ‖diagUnitVec χ‖ = 1 := norm_diagUnitVec hχ
  have hne : diagUnitVec χ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hspan : Module.finrank ℂ (ℂ ∙ diagUnitVec χ) = 1 := finrank_span_singleton hne
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ diagUnitVec χ)
  rw [hspan, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin] at hadd
  rw [sq]
  omega

/-- Auxiliary isometric coordinate map from `(ℂ ∙ diagUnitVec χ)ᗮ` to `ℂ^{χ² - 1}`. -/
private def projSubspaceBasis {χ : ℕ} (hχ : 1 ≤ χ) :
    OrthonormalBasis (Fin (χ ^ 2 - 1)) ℂ (ℂ ∙ diagUnitVec χ)ᗮ :=
  (stdOrthonormalBasis ℂ (ℂ ∙ diagUnitVec χ)ᗮ).reindex
    (finCongr (finrank_orthogonal_diagUnitVec hχ))

/-- Membership of `projFrameVec l A` in `(ℂ ∙ diagUnitVec χ)ᗮ`. -/
private theorem projFrameVec_mem_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {χ : ℕ} (hχ : 1 ≤ χ)
    (l : Fin χ → EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) :
    projFrameVec l A ∈ (ℂ ∙ diagUnitVec χ)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  exact inner_diagUnitVec_projFrameVec hχ l A

/-- **Theorem 1 (`theorem:main`, `main.tex:291-300`), trivial case `χ = 1`**:
for `χ = 1`, `χ² - 1 = 0` and every projected frame vector vanishes identically, so the span
has dimension `0 = χ² - 1` deterministically for every `K`. -/
theorem theorem_main_one
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ} [Nonempty {a : κ // a ≠ idIdx}]
    (l : Fin 1 → EuclideanSpace ℂ ι) (K : ℕ) :
    (nonIdUniformSample idIdx K).real
        {ω | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec l (P (ω k).1))) = 0} = 1 := by
  have hall : {ω : Fin K → {a : κ // a ≠ idIdx} | Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec l (P (ω k).1))) = 0} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hle : Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec l (P (ω k).1)) ≤
        (ℂ ∙ diagUnitVec 1)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact projFrameVec_mem_orthogonal (by omega) l (P (ω k).1)
    have hfin : Module.finrank ℂ
        (Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec l (P (ω k).1))) ≤
        Module.finrank ℂ (ℂ ∙ diagUnitVec 1)ᗮ := Submodule.finrank_mono hle
    rw [finrank_orthogonal_diagUnitVec (by omega)] at hfin
    exact Nat.le_zero.mp hfin
  rw [hall]
  simp [Measure.real, measure_univ]

/-- **Theorem 1 (`theorem:main`, `main.tex:291-300`)**:
Let `P` be a Hermitian operator basis in dimension `d ≥ 2`, `l` an orthonormal Schmidt basis
of size `χ ≥ 2`, and `0 < η ≤ 1`. If `K > 6 μ₀ log(χ / η)`, then sampling `K` non-identity
operators i.i.d. uniformly yields
`rank({|ṽ_P⟩}_{P ∈ S}) = χ² - 1` with probability at least `1 - η`. -/
theorem theorem_main
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {P : κ → Matrix ι ι ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    (hd : 2 ≤ Fintype.card ι) {χ : ℕ} (hχ : 2 ≤ χ)
    {l : Fin χ → EuclideanSpace ℂ ι} (hl : Orthonormal ℂ l)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {K : ℕ}
    [Nonempty {a : κ // a ≠ idIdx}]
    (hK : 6 * muZero P idIdx l * Real.log ((χ : ℝ) / η) < (K : ℝ)) :
    1 - η ≤ (nonIdUniformSample idIdx K).real
        {ω | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec l (P (ω k).1))) =
          χ ^ 2 - 1} := by
  have hχ1 : 1 ≤ χ := by omega
  have hn : 1 ≤ χ ^ 2 - 1 := by
    have : 4 ≤ χ ^ 2 := by nlinarith
    omega
  have hd_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hd2_gt : (1 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd
    nlinarith
  have hcard_sub : Fintype.card {a : κ // a ≠ idIdx} = Fintype.card ι ^ 2 - 1 := by
    have h1 : Fintype.card {a : κ // a ≠ idIdx} = (Finset.univ.erase idIdx).card := by
      rw [Fintype.card_subtype]
      congr 1; ext a; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ idIdx), Finset.card_univ, hP.card_eq, sq]
  have hcard_sub_real : (Fintype.card {a : κ // a ≠ idIdx} : ℝ) =
      (Fintype.card ι : ℝ) ^ 2 - 1 := by
    rw [hcard_sub]
    have h1le : 1 ≤ Fintype.card ι ^ 2 := by nlinarith
    rw [Nat.cast_sub h1le]
    simp
  have hsub_pos : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 - 1 := sub_pos.mpr hd2_gt
  let bW := projSubspaceBasis hχ1
  let scale : ℝ := Real.sqrt ((Fintype.card ι : ℝ) ^ 2 - 1)
  have hscale_pos : 0 < scale := Real.sqrt_pos.mpr hsub_pos
  -- Coordinate representation of the scaled projected frame vectors in `ℂ^{χ² - 1}`.
  let vecOf : {a : κ // a ≠ idIdx} → EuclideanSpace ℂ (Fin (χ ^ 2 - 1)) := fun a ↦
    (scale : ℂ) • bW.repr ⟨projFrameVec l (P a.1), projFrameVec_mem_orthogonal hχ1 l (P a.1)⟩
  let v : Fin K → (Fin K → {a : κ // a ≠ idIdx}) → EuclideanSpace ℂ (Fin (χ ^ 2 - 1)) :=
    fun k ω ↦ vecOf (ω k)
  have : DiscreteMeasurableSpace {a : κ // a ≠ idIdx} :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hvecOf_meas : Measurable vecOf := measurable_of_countable vecOf
  have hv_meas (k : Fin K) : Measurable (v k) := hvecOf_meas.comp (measurable_pi_apply k)
  have hv_indep : iIndepFun v (nonIdUniformSample idIdx K) := by
    dsimp only [nonIdUniformSample, v]
    have hbase := iIndepFun_eval_uniformTupleMeasure {a : κ // a ≠ idIdx} K
    exact hbase.comp (fun _ ↦ vecOf) (fun _ ↦ hvecOf_meas)
  -- Isotropy: `𝔼[v_k v_k†] = I_{χ² - 1}`.
  have hv_iso (k : Fin K) :
      ∫ ω, Matrix.vecMulVec (v k ω).ofLp (star (v k ω).ofLp) ∂nonIdUniformSample idIdx K = 1 := by
    dsimp only [nonIdUniformSample, v]
    rw [integral_eval_uniformTupleMeasure K k
      (fun a ↦ Matrix.vecMulVec (vecOf a).ofLp (star (vecOf a).ofLp))]
    rw [hcard_sub_real]
    ext r s
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.one_apply]
    -- Compute each summand via `bW.repr_apply_apply`.
    have hterm (a : {a : κ // a ≠ idIdx}) :
        (vecOf a).ofLp r * star ((vecOf a).ofLp s) =
          (((Fintype.card ι : ℝ) ^ 2 - 1 : ℝ) : ℂ) *
            (⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), projFrameVec l (P a.1)⟫_ℂ *
              ⟪projFrameVec l (P a.1), (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ) := by
      have hr : (vecOf a).ofLp r =
          (scale : ℂ) * ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), projFrameVec l (P a.1)⟫_ℂ := by
        simp [vecOf, bW.repr_apply_apply, Submodule.coe_inner]
      have hs : (vecOf a).ofLp s =
          (scale : ℂ) * ⟪(bW s : EuclideanSpace ℂ (Fin χ × Fin χ)), projFrameVec l (P a.1)⟫_ℂ := by
        simp [vecOf, bW.repr_apply_apply, Submodule.coe_inner]
      rw [hr, hs, star_mul, Complex.star_def, Complex.conj_ofReal, inner_conj_symm]
      have hsc : (scale : ℂ) * (scale : ℂ) = (((Fintype.card ι : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hsub_pos.le]
      calc
        (scale : ℂ) * ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), projFrameVec l (P a.1)⟫_ℂ *
            (⟪projFrameVec l (P a.1), (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ * (scale : ℂ))
          = ((scale : ℂ) * (scale : ℂ)) *
              (⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), projFrameVec l (P a.1)⟫_ℂ *
                ⟪projFrameVec l (P a.1), (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ) := by ring
        _ = _ := by rw [hsc]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    -- Convert subtype sum to `Finset.univ.erase idIdx` and apply `sum_projFrameVec_outer_eq`.
    have hsum_erase :
        ∑ a : {a : κ // a ≠ idIdx},
            ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), projFrameVec l (P a.1)⟫_ℂ *
              ⟪projFrameVec l (P a.1), (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ =
          ∑ a ∈ Finset.univ.erase idIdx,
            ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), projFrameVec l (P a)⟫_ℂ *
              ⟪projFrameVec l (P a), (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ := by
      refine Finset.sum_bij (fun a _ ↦ a.1)
        (fun a _ ↦ Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩)
        (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_erase]
    let M : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℂ :=
      ∑ a ∈ Finset.univ.erase idIdx,
        Matrix.vecMulVec (projFrameVec l (P a)).ofLp (star (projFrameVec l (P a)).ofLp)
    have hM_eq : M = 1 - Matrix.vecMulVec (diagUnitVec χ).ofLp (star (diagUnitVec χ).ofLp) := by
      ext p q
      simpa [M, Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply] using
        sum_projFrameVec_outer_eq hP hχ1 hl p q
    have hinner_M :
        ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)),
          M.toEuclideanLin (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ =
          ∑ a ∈ Finset.univ.erase idIdx,
            ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), projFrameVec l (P a)⟫_ℂ *
              ⟪projFrameVec l (P a), (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ := by
      have hrhs (a : κ) :
          ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)),
            (Matrix.vecMulVec (projFrameVec l (P a)).ofLp
              (star (projFrameVec l (P a)).ofLp)).toEuclideanLin
              (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ =
            ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), projFrameVec l (P a)⟫_ℂ *
              ⟪projFrameVec l (P a), (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
      have hM_app : M.toEuclideanLin (bW s : EuclideanSpace ℂ (Fin χ × Fin χ)) =
          ∑ a ∈ Finset.univ.erase idIdx,
            (Matrix.vecMulVec (projFrameVec l (P a)).ofLp
              (star (projFrameVec l (P a)).ofLp)).toEuclideanLin
              (bW s : EuclideanSpace ℂ (Fin χ × Fin χ)) := by
        dsimp only [M]
        rw [map_sum, LinearMap.sum_apply]
      rw [hM_app, inner_sum]
      exact Finset.sum_congr rfl fun a _ ↦ hrhs a
    have hinner_rhs :
        ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)),
          M.toEuclideanLin (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ =
          if r = s then 1 else 0 := by
      rw [hM_eq, map_sub, LinearMap.sub_apply, inner_sub_right]
      have h1 : ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)),
          ((1 : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℂ).toEuclideanLin
            (bW s : EuclideanSpace ℂ (Fin χ × Fin χ)))⟫_ℂ = if r = s then 1 else 0 := by
        have hlin : (1 : Matrix (Fin χ × Fin χ) (Fin χ × Fin χ) ℂ).toEuclideanLin
            (bW s : EuclideanSpace ℂ (Fin χ × Fin χ)) =
            (bW s : EuclideanSpace ℂ (Fin χ × Fin χ)) := by
          ext p; simp
        rw [hlin]
        have hortho := orthonormal_iff_ite.mp bW.orthonormal r s
        simpa [Submodule.coe_inner] using hortho
      have h2 : ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)),
          (Matrix.vecMulVec (diagUnitVec χ).ofLp (star (diagUnitVec χ).ofLp)).toEuclideanLin
            (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ = 0 := by
        have heq : ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)),
            (Matrix.vecMulVec (diagUnitVec χ).ofLp (star (diagUnitVec χ).ofLp)).toEuclideanLin
              (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ =
            ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), diagUnitVec χ⟫_ℂ *
              ⟪diagUnitVec χ, (bW s : EuclideanSpace ℂ (Fin χ × Fin χ))⟫_ℂ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        rw [heq]
        have hperp : ⟪(bW r : EuclideanSpace ℂ (Fin χ × Fin χ)), diagUnitVec χ⟫_ℂ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW r).2
        rw [hperp, zero_mul]
      rw [h1, h2, sub_zero]
    rw [← hinner_M, hinner_rhs]
    have hne : (((Fintype.card ι : ℝ) ^ 2 - 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsub_pos.ne'
    have hsmul : (((Fintype.card ι : ℝ) ^ 2 - 1)⁻¹ : ℝ) •
        ((((Fintype.card ι : ℝ) ^ 2 - 1 : ℝ) : ℂ) * (if r = s then (1 : ℂ) else 0)) =
        if r = s then 1 else 0 := by
      rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    exact hsmul
  -- Norm bound: `‖v k ω‖ ≤ √(muZero P idIdx l)`.
  have hv_norm (k : Fin K) :
      ∀ᵐ ω ∂nonIdUniformSample idIdx K, ‖v k ω‖ ≤ Real.sqrt (muZero P idIdx l) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hsq : ‖v k ω‖ ^ 2 ≤ muZero P idIdx l := by
      dsimp only [v, vecOf]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale_pos, mul_pow,
        Real.sq_sqrt hsub_pos.le, LinearIsometryEquiv.norm_map]
      exact norm_sq_scaled_projFrameVec_le_muZero P idIdx hχ1 l (ω k).2
    exact (Real.le_sqrt (norm_nonneg _) (muZero_nonneg P idIdx l)).mpr hsq
  -- Threshold comparison: `2 μ₀ log(2(χ²-1)/η) ≤ 6 μ₀ log(χ/η) < K`.
  have hN_lt : 2 * muZero P idIdx l * Real.log (2 * ((χ ^ 2 - 1 : ℕ) : ℝ) / η) < (K : ℝ) := by
    have hχ_real : (2 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
    have hlog_le : Real.log (2 * ((χ ^ 2 - 1 : ℕ) : ℝ) / η) ≤ 3 * Real.log ((χ : ℝ) / η) := by
      have harg_pos : 0 < 2 * ((χ ^ 2 - 1 : ℕ) : ℝ) / η := by
        have hpos : (0 : ℝ) < ((χ ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < χ ^ 2 - 1)
        positivity
      have harg_le : 2 * ((χ ^ 2 - 1 : ℕ) : ℝ) / η ≤ ((χ : ℝ) / η) ^ 3 := by
        have hnat : ((χ ^ 2 - 1 : ℕ) : ℝ) = (χ : ℝ) ^ 2 - 1 := by
          rw [Nat.cast_sub (by nlinarith : 1 ≤ χ ^ 2)]
          simp
        rw [hnat, div_pow]
        have hnum : 2 * ((χ : ℝ) ^ 2 - 1) ≤ (χ : ℝ) ^ 3 := by nlinarith
        have hη_sq : η ^ 2 ≤ 1 := by nlinarith
        have hden : 2 * ((χ : ℝ) ^ 2 - 1) * η ^ 2 ≤ (χ : ℝ) ^ 3 := by
          have hnn : 0 ≤ 2 * ((χ : ℝ) ^ 2 - 1) := by nlinarith
          nlinarith
        rw [div_le_div_iff₀ hη0 (pow_pos hη0 3)]
        nlinarith
      calc
        Real.log (2 * ((χ ^ 2 - 1 : ℕ) : ℝ) / η)
          ≤ Real.log (((χ : ℝ) / η) ^ 3) := Real.log_le_log harg_pos harg_le
        _ = 3 * Real.log ((χ : ℝ) / η) := by rw [Real.log_pow]; norm_num
    have hmu0 : 0 ≤ muZero P idIdx l := muZero_nonneg P idIdx l
    nlinarith
  have hmain := isotropic_sample_full_rank hn (muZero_nonneg P idIdx l) hη0 hη1
    hv_meas hv_indep hv_iso hv_norm hN_lt
  -- Transport span finrank back from `ℂ^{χ² - 1}` to `ℂ^{χ × χ}`.
  refine hmain.trans (measureReal_mono fun ω hω ↦ ?_)
  let f : (ℂ ∙ diagUnitVec χ)ᗮ →ₗ[ℂ] EuclideanSpace ℂ (Fin (χ ^ 2 - 1)) :=
    (scale : ℂ) • bW.repr.toLinearMap
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hsc_ne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale_pos.ne'
    exact bW.repr.injective (smul_right_injective _ hsc_ne hxy)
  let g : (ℂ ∙ diagUnitVec χ)ᗮ →ₗ[ℂ] EuclideanSpace ℂ (Fin χ × Fin χ) :=
    (ℂ ∙ diagUnitVec χ)ᗮ.subtype
  have hg_inj : Function.Injective g := Subtype.val_injective
  let S₀ : Submodule ℂ (ℂ ∙ diagUnitVec χ)ᗮ := Submodule.span ℂ
    (Set.range fun k : Fin K ↦
      (⟨projFrameVec l (P (ω k).1), projFrameVec_mem_orthogonal hχ1 l (P (ω k).1)⟩ :
        (ℂ ∙ diagUnitVec χ)ᗮ))
  have hmap_f : S₀.map f = Submodule.span ℂ (Set.range fun k : Fin K ↦ v k ω) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hmap_g : S₀.map g =
      Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec l (P (ω k).1)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hfin_f : Module.finrank ℂ (S₀.map f) = Module.finrank ℂ S₀ :=
    finrank_map_of_injective f hf_inj S₀
  have hfin_g : Module.finrank ℂ (S₀.map g) = Module.finrank ℂ S₀ :=
    finrank_map_of_injective g hg_inj S₀
  change Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin K ↦ v k ω)) = χ ^ 2 - 1 at hω
  change Module.finrank ℂ
    (Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec l (P (ω k).1))) = χ ^ 2 - 1
  rw [← hmap_g, hfin_g, ← hfin_f, hmap_f]
  exact hω

/-! ### Section 3: Measurability and Corollary 1 (`coro:main`, `main.tex:305-315`) -/

/-- Conjugating `P` by `U` equals rotating the Schmidt vectors `l_i ↦ U l_i` inside `frameVec`. -/
theorem frameVec_conj_unitary {d χ : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (l : Fin χ → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin d) (Fin d) ℂ) :
    frameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * A * (U : Matrix (Fin d) (Fin d) ℂ)) =
      frameVec (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i)) A := by
  ext ⟨i, j⟩
  simp only [frameVec_apply]
  congr 1
  have hmul :
      (((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * A * (U : Matrix (Fin d) (Fin d) ℂ)).toEuclideanLin)
        (l j) = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ.toEuclideanLin
          (A.toEuclideanLin ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j))) := by
    ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Conjugating `P` by `U` equals rotating Schmidt vectors `l_i ↦ U l_i` in `projFrameVec`. -/
theorem projFrameVec_conj_unitary {d χ : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (l : Fin χ → EuclideanSpace ℂ (Fin d)) (A : Matrix (Fin d) (Fin d) ℂ) :
    projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * A * (U : Matrix (Fin d) (Fin d) ℂ)) =
      projFrameVec (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i)) A := by
  simp only [projFrameVec_eq, frameVec_conj_unitary]

/-- Helper: a finite family of vectors in `ℂ^n` spans `ℂ^n` iff its Gram matrix `Mᴴ M` has
nonzero determinant. -/
private theorem finrank_span_eq_iff_det_gram_ne_zero {K n : ℕ}
    (v : Fin K → EuclideanSpace ℂ (Fin n)) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = n ↔
      (let M : Matrix (Fin K) (Fin n) ℂ := Matrix.of fun k a ↦ star ((v k).ofLp a)
       (Mᴴ * M).det ≠ 0) := by
  dsimp only
  let M : Matrix (Fin K) (Fin n) ℂ := Matrix.of fun k a ↦ star ((v k).ofLp a)
  have hrange : LinearMap.range (Matrix.toEuclideanLin Mᴴ) = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hcomb : Matrix.toEuclideanLin Mᴴ w = ∑ k : Fin K, w.ofLp k • v k := by
        ext a
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, M,
          Finset.sum_apply, mul_comm]
      rw [hcomb]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨EuclideanSpace.single k 1, ?_⟩
      ext a
      simp [Matrix.toLpLin_apply, Matrix.conjTranspose_apply, M]
  have hfin_iff : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = n ↔
      Function.Injective M.toEuclideanLin := by
    rw [← hrange, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.finrank_range_adjoint]
    have hrn := LinearMap.finrank_range_add_finrank_ker M.toEuclideanLin
    rw [finrank_euclideanSpace_fin] at hrn
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega
  have hinj_iff : Function.Injective M.toEuclideanLin ↔
      Function.Injective (Mᴴ * M).toEuclideanLin := by
    constructor
    · intro hinj x y hxy
      have h0 : (Mᴴ * M).toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hinner : ⟪x - y, (Mᴴ * M).toEuclideanLin (x - y)⟫_ℂ = 0 := by rw [h0, inner_zero_right]
      have hmul :
          (Mᴴ * M).toEuclideanLin (x - y) = Mᴴ.toEuclideanLin (M.toEuclideanLin (x - y)) := by
        ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at hinner
      have hnorm0 : ‖M.toEuclideanLin (x - y)‖ = 0 := by
        have hre := congr_arg Complex.re hinner
        simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.zero_re] at hre
        nlinarith [norm_nonneg (M.toEuclideanLin (x - y))]
      have hM0 : M.toEuclideanLin (x - y) = 0 := norm_eq_zero.mp hnorm0
      exact sub_eq_zero.mp (hinj (by rwa [map_zero]))
    · intro hinj x y hxy
      apply hinj
      have hmul (z : EuclideanSpace ℂ (Fin n)) :
          (Mᴴ * M).toEuclideanLin z = Mᴴ.toEuclideanLin (M.toEuclideanLin z) := by
        ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hmul, hmul, hxy]
  have hdet_iff : Function.Injective (Mᴴ * M).toEuclideanLin ↔ (Mᴴ * M).det ≠ 0 := by
    have heq : Function.Injective (Mᴴ * M).toEuclideanLin ↔
        Function.Injective (Mᴴ * M).mulVecLin := by
      constructor
      · intro h x y hxy
        have := h (a₁ := WithLp.toLp 2 x) (a₂ := WithLp.toLp 2 y) (by
          ext a; exact congr_fun hxy a)
        exact funext fun a ↦ congr_fun (congr_arg WithLp.ofLp this) a
      · intro h x y hxy
        have := h (a₁ := x.ofLp) (a₂ := y.ofLp) (funext fun a ↦
          congr_fun (congr_arg WithLp.ofLp hxy) a)
        ext a; exact congr_fun this a
    rw [heq]
    constructor
    · intro hinj
      have hsurj : Function.Surjective (Mᴴ * M).mulVecLin :=
        LinearMap.injective_iff_surjective.mp hinj
      let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
        LinearEquiv.ofBijective (Mᴴ * M).mulVecLin ⟨hinj, hsurj⟩
      let B : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
      have hBA : B * (Mᴴ * M) = 1 := by
        ext i j
        have hB : B.mulVecLin = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
        have hcomp : (B * (Mᴴ * M)) *ᵥ (Pi.single j (1 : ℂ)) = Pi.single j (1 : ℂ) := by
          rw [← Matrix.mulVec_mulVec]
          change B.mulVecLin ((Mᴴ * M).mulVecLin (Pi.single j (1 : ℂ))) = _
          rw [hB]
          exact e.symm_apply_apply (Pi.single j (1 : ℂ))
        have hi := congr_fun hcomp i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using hi
      intro hdet0
      have h1 := congr_arg Matrix.det hBA
      rw [Matrix.det_mul, hdet0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    · intro hne
      have hunit : IsUnit (Mᴴ * M) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
      rcases hunit with ⟨u, hu⟩
      intro x y hxy
      have h1 : (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℂ) *ᵥ ((Mᴴ * M) *ᵥ x) =
          (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℂ) *ᵥ ((Mᴴ * M) *ᵥ y) :=
        congr_arg ((↑(u⁻¹) : Matrix (Fin n) (Fin n) ℂ) *ᵥ ·) hxy
      have hinv : (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℂ) * (Mᴴ * M) = 1 := by
        rw [← hu]; exact u.inv_mul
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
        Matrix.one_mulVec] at h1
      exact h1
  exact hfin_iff.trans (hinj_iff.trans hdet_iff)

private theorem continuous_finset_sum_local {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x ↦ by simp [Pi.add_apply, Finset.sum_insert ha]

private theorem continuous_finset_prod_local {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x ↦ by simp [Pi.mul_apply, Finset.prod_insert ha]

private theorem continuous_matrix_conjTranspose_fin {d : ℕ} :
    Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ Aᴴ) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun A ↦ Aᴴ
       map_add' := fun A B ↦ Matrix.conjTranspose_add A B
       map_smul' := fun (c : ℝ) A ↦ by
         ext i j
         simp [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul] } :
      Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ)

/-- For fixed sample `s`, the set of unitaries `U` achieving full projected frame rank is open
in `U(d)`, hence Borel measurable. -/
private theorem isOpen_fullRank_unitary {d χ K : ℕ} (hχ : 1 ≤ χ)
    {κ : Type*} (P : κ → Matrix (Fin d) (Fin d) ℂ)
    (l : Fin χ → EuclideanSpace ℂ (Fin d)) (s : Fin K → κ) :
    IsOpen {U : Matrix.unitaryGroup (Fin d) ℂ |
      Module.finrank ℂ (Submodule.span ℂ
        (Set.range fun k : Fin K ↦
          projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (s k) *
            (U : Matrix (Fin d) (Fin d) ℂ)))) = χ ^ 2 - 1} := by
  let bW := projSubspaceBasis hχ
  let coord : Matrix.unitaryGroup (Fin d) ℂ → Fin K → EuclideanSpace ℂ (Fin (χ ^ 2 - 1)) :=
    fun U k ↦ bW.repr ⟨projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (s k) *
      (U : Matrix (Fin d) (Fin d) ℂ)), projFrameVec_mem_orthogonal hχ l _⟩
  let detFn : Matrix.unitaryGroup (Fin d) ℂ → ℂ := fun U ↦
    let M : Matrix (Fin K) (Fin (χ ^ 2 - 1)) ℂ := Matrix.of fun k a ↦ star ((coord U k).ofLp a)
    (Mᴴ * M).det
  have hset : {U : Matrix.unitaryGroup (Fin d) ℂ |
      Module.finrank ℂ (Submodule.span ℂ
        (Set.range fun k : Fin K ↦
          projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (s k) *
            (U : Matrix (Fin d) (Fin d) ℂ)))) = χ ^ 2 - 1} = detFn ⁻¹' {0}ᶜ := by
    ext U
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    change _ ↔ detFn U ≠ 0
    have hdet : Module.finrank ℂ (Submodule.span ℂ (Set.range (coord U))) = χ ^ 2 - 1 ↔
        detFn U ≠ 0 := finrank_span_eq_iff_det_gram_ne_zero (coord U)
    rw [← hdet]
    let S₀ : Submodule ℂ (ℂ ∙ diagUnitVec χ)ᗮ := Submodule.span ℂ
      (Set.range fun k : Fin K ↦
        (⟨projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (s k) *
          (U : Matrix (Fin d) (Fin d) ℂ)), projFrameVec_mem_orthogonal hχ l _⟩ :
          (ℂ ∙ diagUnitVec χ)ᗮ))
    have h1 : S₀.map bW.repr.toLinearMap = Submodule.span ℂ (Set.range (coord U)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    have h2 : S₀.map (ℂ ∙ diagUnitVec χ)ᗮ.subtype = Submodule.span ℂ
        (Set.range fun k : Fin K ↦
          projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (s k) *
            (U : Matrix (Fin d) (Fin d) ℂ))) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← h1, ← h2, finrank_map_of_injective bW.repr.toLinearMap bW.repr.injective S₀,
      finrank_map_of_injective (ℂ ∙ diagUnitVec χ)ᗮ.subtype Subtype.val_injective S₀]
  rw [hset]
  refine isOpen_compl_singleton.preimage ?_
  have hcoord_entry (k : Fin K) (a : Fin (χ ^ 2 - 1)) :
      Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ ↦ star ((coord U k).ofLp a) := by
    refine continuous_star.comp ?_
    have hproj_cont : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
        projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (s k) *
          (U : Matrix (Fin d) (Fin d) ℂ))) := by
      have hmat : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
          (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (s k) * (U : Matrix (Fin d) (Fin d) ℂ)) :=
        ((continuous_matrix_conjTranspose_fin.comp continuous_subtype_val).mul
          continuous_const).mul continuous_subtype_val
      have hframe_add (A B : Matrix (Fin d) (Fin d) ℂ) :
          frameVec l (A + B) = frameVec l A + frameVec l B := by
        ext ⟨i, j⟩; simp only [frameVec_apply, WithLp.ofLp_add, Pi.add_apply, map_add,
          LinearMap.add_apply, inner_add_right]; ring
      have hframe_smul (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
          frameVec l (c • A) = c • frameVec l A := by
        ext ⟨i, j⟩; simp only [frameVec_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          map_smul, LinearMap.smul_apply, inner_smul_right]; ring
      have hpf : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ projFrameVec l A) :=
        LinearMap.continuous_of_finiteDimensional
          ({ toFun := fun A ↦ projFrameVec l A
             map_add' := fun A B ↦ by
               simp only [projFrameVec_eq, hframe_add, inner_add_right, add_smul]
               abel
             map_smul' := fun c A ↦ by
               simp only [projFrameVec_eq, hframe_smul, inner_smul_right, smul_sub, smul_smul,
                 RingHom.id_apply] } :
            Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin χ × Fin χ))
      exact hpf.comp hmat
    have hcoord_cont : Continuous (fun U ↦ coord U k) :=
      bW.repr.continuous.comp (hproj_cont.subtype_mk _)
    exact (continuous_apply a).comp
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (χ ^ 2 - 1) ↦ ℂ)).continuous.comp hcoord_cont)
  have hgram_entry (a b : Fin (χ ^ 2 - 1)) :
      Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
        let M : Matrix (Fin K) (Fin (χ ^ 2 - 1)) ℂ := Matrix.of fun k c ↦ star ((coord U k).ofLp c)
        (Mᴴ * M) a b := by
    have heq (U : Matrix.unitaryGroup (Fin d) ℂ) :
        (let M : Matrix (Fin K) (Fin (χ ^ 2 - 1)) ℂ := Matrix.of fun k c ↦ star ((coord U k).ofLp c)
         (Mᴴ * M) a b) =
        ∑ k : Fin K, star (star ((coord U k).ofLp a)) * star ((coord U k).ofLp b) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [heq]
    refine continuous_finset_sum_local fun k _ ↦ ?_
    exact (continuous_star.comp (hcoord_entry k a)).mul (hcoord_entry k b)
  have hdet_eq (U : Matrix.unitaryGroup (Fin d) ℂ) :
      detFn U = ∑ σ : Equiv.Perm (Fin (χ ^ 2 - 1)),
        (Equiv.Perm.sign σ : ℂ) *
          ∏ i : Fin (χ ^ 2 - 1),
            (let M : Matrix (Fin K) (Fin (χ ^ 2 - 1)) ℂ :=
               Matrix.of fun k c ↦ star ((coord U k).ofLp c)
             (Mᴴ * M) (σ i) i) := by
    simp only [detFn, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact (continuous_finset_sum_local fun σ _ ↦
    continuous_const.mul (continuous_finset_prod_local fun i _ ↦ hgram_entry (σ i) i)).congr
    fun U ↦ (hdet_eq U).symm

/-- Continuity of `U ↦ muZero P idIdx (U • l)` on `U(d)`. -/
private theorem continuous_muZero_unitary {d χ : ℕ}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix (Fin d) (Fin d) ℂ) (idIdx : κ)
    (l : Fin χ → EuclideanSpace ℂ (Fin d)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ ↦
      muZero P idIdx (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))) := by
  refine continuous_muZero_of_continuous P idIdx fun k ↦ ?_
  have hlin : Continuous fun A : Matrix (Fin d) (Fin d) ℂ ↦ A.toEuclideanLin (l k) :=
    LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun A ↦ A.toEuclideanLin (l k)
         map_add' := fun A B ↦ by ext i; simp [Matrix.toLpLin_apply]
         map_smul' := fun c A ↦ by ext i; simp [Matrix.toLpLin_apply] } :
        Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] EuclideanSpace ℂ (Fin d))
  exact hlin.comp continuous_subtype_val

/-- **Corollary 1 (`coro:main`, `main.tex:305-315`), trivial case `χ = 1`**:
for `χ = 1`, `χ² - 1 = 0` holds deterministically on the joint space `U(d) × S_K`. -/
theorem corollary_main_one
    {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ} [Nonempty {a : κ // a ≠ idIdx}]
    (l : Fin 1 → EuclideanSpace ℂ (Fin d)) (K : ℕ) :
    ((haarUnitaryMeasure d).prod (nonIdUniformSample idIdx K)).real
        {p | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin K ↦
            projFrameVec l ((p.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (p.2 k).1 *
              (p.1 : Matrix (Fin d) (Fin d) ℂ)))) = 0} = 1 := by
  have hall : {p : Matrix.unitaryGroup (Fin d) ℂ × (Fin K → {a : κ // a ≠ idIdx}) |
      Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin K ↦
        projFrameVec l ((p.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (p.2 k).1 *
          (p.1 : Matrix (Fin d) (Fin d) ℂ)))) = 0} = Set.univ := by
    ext ⟨U, ω⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hle : Submodule.span ℂ (Set.range fun k : Fin K ↦
        projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (ω k).1 *
          (U : Matrix (Fin d) (Fin d) ℂ))) ≤ (ℂ ∙ diagUnitVec 1)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact projFrameVec_mem_orthogonal (by omega) l _
    have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin K ↦
        projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (ω k).1 *
          (U : Matrix (Fin d) (Fin d) ℂ)))) ≤ Module.finrank ℂ (ℂ ∙ diagUnitVec 1)ᗮ :=
      Submodule.finrank_mono hle
    rw [finrank_orthogonal_diagUnitVec (by omega)] at hfin
    exact Nat.le_zero.mp hfin
  rw [hall]
  simp [Measure.real, measure_univ]

/-- **Corollary 1 (`coro:main`, `main.tex:305-315`)**:
Let `P` be a Hermitian operator basis in dimension `d ≥ 2` with `‖P a‖ ≤ 1`, `l` an
orthonormal Schmidt basis of size `χ ≥ 2`, and `0 < η ≤ 1`. Under the product of the
normalized Haar measure on `U(d)` and `K` independent uniform non-identity operator samples, if
`K > 2880 π² χ² log(d χ² / η) log(χ / η)`, then
`rank({|ṽ_{U† P U}⟩}_{P ∈ S}) = χ² - 1` with probability at least `1 - η`. -/
theorem corollary_main
    {d : ℕ} (hd : 2 ≤ d) {χ : ℕ} (hχ : 2 ≤ χ)
    {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    (hP_norm : ∀ a, ‖P a‖ ≤ 1)
    {l : Fin χ → EuclideanSpace ℂ (Fin d)} (hl : Orthonormal ℂ l)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {K : ℕ}
    [Nonempty {a : κ // a ≠ idIdx}]
    (hK : 2880 * Real.pi ^ 2 * (χ : ℝ) ^ 2 *
        Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η) * Real.log ((χ : ℝ) / η) < (K : ℝ)) :
    1 - η ≤ ((haarUnitaryMeasure d).prod (nonIdUniformSample idIdx K)).real
        {p | Module.finrank ℂ
          (Submodule.span ℂ (Set.range fun k : Fin K ↦
            projFrameVec l ((p.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (p.2 k).1 *
              (p.1 : Matrix (Fin d) (Fin d) ℂ)))) = χ ^ 2 - 1} := by
  let μU := haarUnitaryMeasure d
  let ν := nonIdUniformSample idIdx K
  let Good : Set (Matrix.unitaryGroup (Fin d) ℂ × (Fin K → {a : κ // a ≠ idIdx})) :=
    {p | Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun k : Fin K ↦
        projFrameVec l ((p.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (p.2 k).1 *
          (p.1 : Matrix (Fin d) (Fin d) ℂ)))) = χ ^ 2 - 1}
  have hGood_meas : MeasurableSet Good := by
    have hunion : Good = ⋃ s : Fin K → {a : κ // a ≠ idIdx},
        {U : Matrix.unitaryGroup (Fin d) ℂ |
          Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin K ↦
            projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (s k).1 *
              (U : Matrix (Fin d) (Fin d) ℂ)))) = χ ^ 2 - 1} ×ˢ ({s} : Set _) := by
      ext ⟨U, s⟩
      simp only [Good, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · intro h; exact ⟨s, h, rfl⟩
      · rintro ⟨s', hs', rfl⟩; exact hs'
    rw [hunion]
    refine MeasurableSet.iUnion fun s ↦ ?_
    have : DiscreteMeasurableSpace (Fin K → {a : κ // a ≠ idIdx}) :=
      MeasurableSingletonClass.toDiscreteMeasurableSpace
    exact (isOpen_fullRank_unitary (by omega) P l (fun k ↦ (s k).1)).measurableSet.prod
      (measurableSet_singleton s)
  -- Set `η₁ = η / (χ² + χ)` so that `((χ² + χ) / 2) * η₁ = η / 2`.
  let η₁ : ℝ := η / ((χ : ℝ) ^ 2 + (χ : ℝ))
  have hχ_real : (2 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hχ_den : (0 : ℝ) < (χ : ℝ) ^ 2 + (χ : ℝ) := by nlinarith
  have hη₁_pos : 0 < η₁ := div_pos hη0 hχ_den
  have hη₁_le : η₁ ≤ 1 := by
    dsimp [η₁]; rw [div_le_one hχ_den]; nlinarith
  let B : ℝ := 120 * Real.pi ^ 2 * (χ : ℝ) ^ 2 * Real.log ((d : ℝ) / η₁)
  let BadU : Set (Matrix.unitaryGroup (Fin d) ℂ) :=
    {U | B ≤ muZero P idIdx (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))}
  have hBadU_meas : MeasurableSet BadU :=
    (isClosed_le continuous_const (continuous_muZero_unitary P idIdx l)).measurableSet
  have hBadU_prob : μU.real BadU ≤ η / 2 := by
    have htail := haar_unitary_muU_tail hd (by omega : 1 ≤ χ) hP hP_norm hl hη₁_pos hη₁_le
    refine htail.trans_eq ?_
    dsimp [η₁]
    field_simp [hχ_den.ne']
  -- Show `6 * B * log(χ / (η / 2)) ≤ 2880 π² χ² log(d χ² / η) log(χ / η) < K`.
  have hB_K : 6 * B * Real.log ((χ : ℝ) / (η / 2)) < (K : ℝ) := by
    have hlog1 : Real.log ((d : ℝ) / η₁) ≤ 2 * Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η) := by
      have harg1 : (d : ℝ) / η₁ = (d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) / η := by
        dsimp [η₁]; field_simp [hχ_den.ne', hη0.ne']
      rw [harg1]
      have hpos1 : 0 < (d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) / η := by positivity
      have hle1 : (d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) / η ≤
          ((d : ℝ) * (χ : ℝ) ^ 2 / η) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hη0 (sq_pos_of_pos hη0)]
        have h1 : (χ : ℝ) ^ 2 + (χ : ℝ) ≤ 2 * (χ : ℝ) ^ 2 := by nlinarith
        have h2 : (d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) ≤ 2 * (d : ℝ) * (χ : ℝ) ^ 2 := by nlinarith
        have h3 : 2 ≤ (d : ℝ) * (χ : ℝ) ^ 2 := by nlinarith
        have h4 : (d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) ≤ ((d : ℝ) * (χ : ℝ) ^ 2) ^ 2 := by nlinarith
        have hη_sq : η ^ 2 ≤ η := by nlinarith
        have h5 : (d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) * η ^ 2 ≤
            ((d : ℝ) * (χ : ℝ) ^ 2) ^ 2 * η := by
          have hnn : 0 ≤ (d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) := by positivity
          calc
            (d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) * η ^ 2
              ≤ (d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) * η := mul_le_mul_of_nonneg_left hη_sq hnn
            _ ≤ ((d : ℝ) * (χ : ℝ) ^ 2) ^ 2 * η := mul_le_mul_of_nonneg_right h4 hη0.le
        exact h5
      calc
        Real.log ((d : ℝ) * ((χ : ℝ) ^ 2 + (χ : ℝ)) / η)
          ≤ Real.log (((d : ℝ) * (χ : ℝ) ^ 2 / η) ^ 2) := Real.log_le_log hpos1 hle1
        _ = 2 * Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η) := by rw [Real.log_pow]; norm_num
    have hlog2 : Real.log ((χ : ℝ) / (η / 2)) ≤ 2 * Real.log ((χ : ℝ) / η) := by
      have harg2 : (χ : ℝ) / (η / 2) = 2 * ((χ : ℝ) / η) := by ring
      rw [harg2, Real.log_mul two_ne_zero (div_pos (by positivity) hη0).ne']
      have h2le : (2 : ℝ) ≤ (χ : ℝ) / η := by rw [le_div_iff₀ hη0]; nlinarith
      have hlog2_le := Real.log_le_log two_pos h2le
      linarith
    have hlog1_nn : 0 ≤ Real.log ((d : ℝ) / η₁) :=
      Real.log_nonneg (by rw [one_le_div hη₁_pos]; linarith)
    have hlog2_nn : 0 ≤ Real.log ((χ : ℝ) / (η / 2)) :=
      Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)
    have hlog1_rhs_nn : 0 ≤ Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η) := by linarith
    have hcoeff_nn : 0 ≤ 6 * (120 * Real.pi ^ 2 * (χ : ℝ) ^ 2) := by positivity
    have hprod_le : Real.log ((d : ℝ) / η₁) * Real.log ((χ : ℝ) / (η / 2)) ≤
        4 * (Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η) * Real.log ((χ : ℝ) / η)) := by
      calc
        Real.log ((d : ℝ) / η₁) * Real.log ((χ : ℝ) / (η / 2))
          ≤ (2 * Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η)) * (2 * Real.log ((χ : ℝ) / η)) :=
            mul_le_mul hlog1 hlog2 hlog2_nn (by linarith)
        _ = 4 * (Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η) * Real.log ((χ : ℝ) / η)) := by ring
    have hstep : 6 * B * Real.log ((χ : ℝ) / (η / 2)) ≤
        2880 * Real.pi ^ 2 * (χ : ℝ) ^ 2 *
          Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η) * Real.log ((χ : ℝ) / η) := by
      dsimp [B]
      have hlhs : 6 * (120 * Real.pi ^ 2 * (χ : ℝ) ^ 2 * Real.log ((d : ℝ) / η₁)) *
          Real.log ((χ : ℝ) / (η / 2)) =
          6 * (120 * Real.pi ^ 2 * (χ : ℝ) ^ 2) *
            (Real.log ((d : ℝ) / η₁) * Real.log ((χ : ℝ) / (η / 2))) := by ring
      have hrhs : 2880 * Real.pi ^ 2 * (χ : ℝ) ^ 2 *
          Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η) * Real.log ((χ : ℝ) / η) =
          6 * (120 * Real.pi ^ 2 * (χ : ℝ) ^ 2) *
            (4 * (Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / η) * Real.log ((χ : ℝ) / η))) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hprod_le hcoeff_nn
    linarith
  -- Apply Tonelli (`Measure.prod_apply`) to `Goodᶜ`.
  have hbad_le : (μU.prod ν) Goodᶜ ≤ ENNReal.ofReal η := by
    rw [Measure.prod_apply hGood_meas.compl]
    have hpoint (U : Matrix.unitaryGroup (Fin d) ℂ) :
        ν (Prod.mk U ⁻¹' Goodᶜ) ≤
          BadU.indicator (fun _ ↦ (1 : ℝ≥0∞)) U + ENNReal.ofReal (η / 2) := by
      by_cases hU : U ∈ BadU
      · rw [Set.indicator_of_mem hU]
        exact (prob_le_one (μ := ν)).trans le_self_add
      · rw [Set.indicator_of_notMem hU, zero_add]
        have hmu_lt : muZero P idIdx (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i)) <
            B := lt_of_not_ge hU
        have hlog2_nn : 0 ≤ Real.log ((χ : ℝ) / (η / 2)) :=
          Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)
        have hKU :
            6 * muZero P idIdx (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i)) *
              Real.log ((χ : ℝ) / (η / 2)) < (K : ℝ) := by
          have h1 :
              6 * muZero P idIdx (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i)) *
                Real.log ((χ : ℝ) / (η / 2)) ≤ 6 * B * Real.log ((χ : ℝ) / (η / 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) hlog2_nn
          linarith
        have hlU : Orthonormal ℂ (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i)) := by
          rw [orthonormal_iff_ite]
          intro i j
          have hUU : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
            Matrix.mem_unitaryGroup_iff'.mp U.2
          have hstep : ⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i),
              (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j)⟫_ℂ = ⟪l i, l j⟫_ℂ := by
            rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
            have hcomp : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ.toEuclideanLin
                ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l j)) = l j := by
              ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hUU]
            rw [hcomp]
          rw [hstep, orthonormal_iff_ite.mp hl i j]
        have hslice := theorem_main hP (by simpa [Fintype.card_fin] using hd) hχ hlU
          (by positivity : 0 < η / 2) (by linarith : η / 2 ≤ 1) hKU
        have hslice_eq : Prod.mk U ⁻¹' Good =
            {ω | Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin K ↦
              projFrameVec (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))
                (P (ω k).1))) = χ ^ 2 - 1} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Good]
          have hfun : (fun k : Fin K ↦
              projFrameVec l ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (ω k).1 *
                (U : Matrix (Fin d) (Fin d) ℂ))) =
              (fun k : Fin K ↦
                projFrameVec (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))
                  (P (ω k).1)) :=
            funext fun k ↦ projFrameVec_conj_unitary U l (P (ω k).1)
          rw [hfun]
        have hmeas_slice : MeasurableSet (Prod.mk U ⁻¹' Good) :=
          hGood_meas.preimage (measurable_const.prodMk measurable_id)
        have hcompl_real : ν.real (Prod.mk U ⁻¹' Goodᶜ) ≤ η / 2 := by
          have heq : Prod.mk U ⁻¹' Goodᶜ = (Prod.mk U ⁻¹' Good)ᶜ := rfl
          rw [heq, probReal_compl_eq_one_sub hmeas_slice, hslice_eq]
          linarith
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
        exact ENNReal.ofReal_le_ofReal hcompl_real
    calc
      ∫⁻ U, ν (Prod.mk U ⁻¹' Goodᶜ) ∂μU
        ≤ ∫⁻ U, (BadU.indicator (fun _ ↦ (1 : ℝ≥0∞)) U + ENNReal.ofReal (η / 2)) ∂μU :=
          lintegral_mono hpoint
      _ = (∫⁻ U, BadU.indicator (fun _ ↦ (1 : ℝ≥0∞)) U ∂μU) +
            ∫⁻ _U, ENNReal.ofReal (η / 2) ∂μU :=
          lintegral_add_right _ measurable_const
      _ = μU BadU + ENNReal.ofReal (η / 2) := by
          rw [lintegral_indicator hBadU_meas, setLIntegral_one, lintegral_const,
            measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
          have h1 : μU BadU ≤ ENNReal.ofReal (η / 2) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μU _)]
            exact ENNReal.ofReal_le_ofReal hBadU_prob
          exact add_le_add h1 le_rfl
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hbad_real : (μU.prod ν).real Goodᶜ ≤ η := by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le).trans_eq
      (ENNReal.toReal_ofReal hη0.le)
  rw [probReal_compl_eq_one_sub hGood_meas] at hbad_real
  linarith

/-! ### Section 4: Full Bipartite Projected CM Recovery (`main.tex:250-252`) -/

/-- **Informal Theorem (Worst-Case Part, `main.tex:250-252`)**:
For any bipartite pure state `ψ ∈ ℂ^{d × d}` (`d ≥ 2`) with Schmidt rank `χ ≥ 2`, any unitary
Hermitian operator basis `P`, and any `0 < η ≤ 1`, sampling `K > 6 d χ log(2 χ / η)` random
non-identity operators i.i.d. uniformly recovers `rank(T_{S ∪ {I}}) = χ²` with probability at
least `1 - η` (a fortiori `O(d χ² log(χ / η))` suffices). -/
theorem projectedCM_worst_case_recovery
    {d : ℕ} (hd : 2 ≤ d)
    {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    (hunit : ∀ a, P a ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d × Fin d))
    (hχ : 2 ≤ schmidtRank ψ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {K : ℕ}
    [Nonempty {a : κ // a ≠ idIdx}]
    (hK : 6 * (d : ℝ) * (schmidtRank ψ : ℝ) *
        Real.log (2 * (schmidtRank ψ : ℝ) / η) < (K : ℝ)) :
    1 - η ≤ (nonIdUniformSample idIdx K).real
        {ω | (projectedCM P ψ
          (insert idIdx (Finset.univ.image fun k : Fin K ↦ (ω k).1))).rank =
          (schmidtRank ψ) ^ 2} := by
  set χ := schmidtRank ψ
  obtain ⟨lam, l, r, hlam, hl, hr, _, hψ⟩ := exists_schmidtDecomposition ψ
  have hlog_nn : 0 ≤ Real.log ((χ : ℝ) / (η / 2)) := by
    have hχ_real : (2 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
    exact Real.log_nonneg (by rw [one_le_div (by positivity)]; linarith)
  have hlog_eq : Real.log ((χ : ℝ) / (η / 2)) = Real.log (2 * (χ : ℝ) / η) := by
    congr 1; ring
  have hmul : muZero P idIdx l ≤ (d : ℝ) * (χ : ℝ) := by
    simpa [Fintype.card_fin] using muZero_le_card_mul_chi (idIdx := idIdx) hunit hl
  have hmur : muZero P idIdx r ≤ (d : ℝ) * (χ : ℝ) := by
    simpa [Fintype.card_fin] using muZero_le_card_mul_chi (idIdx := idIdx) hunit hr
  have hKl : 6 * muZero P idIdx l * Real.log ((χ : ℝ) / (η / 2)) < (K : ℝ) := by
    rw [hlog_eq]
    have h1 : 6 * muZero P idIdx l * Real.log (2 * (χ : ℝ) / η) ≤
        6 * (d : ℝ) * (χ : ℝ) * Real.log (2 * (χ : ℝ) / η) := by
      have : 0 ≤ Real.log (2 * (χ : ℝ) / η) := by rwa [← hlog_eq]
      nlinarith
    linarith
  have hKr : 6 * muZero P idIdx r * Real.log ((χ : ℝ) / (η / 2)) < (K : ℝ) := by
    rw [hlog_eq]
    have h1 : 6 * muZero P idIdx r * Real.log (2 * (χ : ℝ) / η) ≤
        6 * (d : ℝ) * (χ : ℝ) * Real.log (2 * (χ : ℝ) / η) := by
      have : 0 ≤ Real.log (2 * (χ : ℝ) / η) := by rwa [← hlog_eq]
      nlinarith
    linarith
  let ν := nonIdUniformSample idIdx K
  let GoodL : Set (Fin K → {a : κ // a ≠ idIdx}) :=
    {ω | Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec l (P (ω k).1))) = χ ^ 2 - 1}
  let GoodR : Set (Fin K → {a : κ // a ≠ idIdx}) :=
    {ω | Module.finrank ℂ
      (Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec r (P (ω k).1))) = χ ^ 2 - 1}
  have hL := theorem_main hP (by simpa [Fintype.card_fin] using hd) hχ hl
    (by positivity : 0 < η / 2) (by linarith : η / 2 ≤ 1) hKl
  have hR := theorem_main hP (by simpa [Fintype.card_fin] using hd) hχ hr
    (by positivity : 0 < η / 2) (by linarith : η / 2 ≤ 1) hKr
  have : DiscreteMeasurableSpace (Fin K → {a : κ // a ≠ idIdx}) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hBadL : ν.real GoodLᶜ ≤ η / 2 := by
    rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete)]; linarith
  have hBadR : ν.real GoodRᶜ ≤ η / 2 := by
    rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete)]; linarith
  have hsub : GoodL ∩ GoodR ⊆ {ω | (projectedCM P ψ
      (insert idIdx (Finset.univ.image fun k : Fin K ↦ (ω k).1))).rank = χ ^ 2} := by
    intro ω ⟨hωL, hωR⟩
    let S : Finset κ := Finset.univ.image fun k : Fin K ↦ (ω k).1
    have hspan_eq (u : Fin χ → EuclideanSpace ℂ (Fin d)) :
        Submodule.span ℂ ((fun a ↦ projFrameVec u (P a)) '' (S : Set κ)) =
          Submodule.span ℂ (Set.range fun k : Fin K ↦ projFrameVec u (P (ω k).1)) := by
      congr 1
      ext x
      simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, S, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨(ω k).1, ⟨k, rfl⟩, rfl⟩
    exact rank_projectedCM_eq_sq_of_projFrame_full_rank hP (by omega : 1 ≤ χ) hlam hl hr hψ S
      (by rw [hspan_eq]; exact hωL) (by rw [hspan_eq]; exact hωR)
  have hinter : 1 - η ≤ ν.real (GoodL ∩ GoodR) := by
    have hcompl : (GoodL ∩ GoodR)ᶜ = GoodLᶜ ∪ GoodRᶜ := Set.compl_inter _ _
    have hbad : ν.real (GoodL ∩ GoodR)ᶜ ≤ η := by
      rw [hcompl]
      exact (measureReal_union_le GoodLᶜ GoodRᶜ).trans (by linarith)
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete] at hbad
    linarith
  exact hinter.trans (measureReal_mono hsub)

/-- Applying local unitaries `U_A ⊗ U_B` transforms a Schmidt decomposition
`∑_i √λ_i |l_i⟩⊗|r_i⟩` into `∑_i √λ_i |U_A l_i⟩⊗|U_B r_i⟩`. -/
private theorem kronecker_toEuclideanLin_schmidt {d χ : ℕ}
    (U_A U_B : Matrix (Fin d) (Fin d) ℂ)
    (lam : Fin χ → ℝ) (l r : Fin χ → EuclideanSpace ℂ (Fin d)) :
    (U_A ⊗ₖ U_B).toEuclideanLin
      (∑ i : Fin χ, (Real.sqrt (lam i) : ℂ) • Cslib.Quantum.prodState (l i) (r i)) =
      ∑ i : Fin χ, (Real.sqrt (lam i) : ℂ) •
        Cslib.Quantum.prodState (U_A.toEuclideanLin (l i)) (U_B.toEuclideanLin (r i)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  congr 1
  ext ⟨a, b⟩
  have h := congr_fun (Cslib.Quantum.kronecker_mulVec_prodState U_A U_B (l i) (r i)) (a, b)
  simpa [Matrix.toLpLin_apply] using h

/-- **Informal Theorem (Typical / Local-Haar-Rotated Part, `main.tex:250-252`)**:
For any bipartite pure state `ψ ∈ ℂ^{d × d}` (`d ≥ 2`) with Schmidt rank `χ ≥ 2`, any
Hermitian operator basis `P` with `‖P a‖ ≤ 1`, and any `0 < η ≤ 1`, applying independent local
Haar-random unitaries `U_A ⊗ U_B` and sampling
`K > 2880 π² χ² log(2 d χ² / η) log(2 χ / η)` random non-identity operators recovers
`rank(T_{S ∪ {I}}((U_A ⊗ U_B)|ψ⟩)) = χ²` with probability at least `1 - η`. -/
theorem projectedCM_haar_rotated_recovery
    {d : ℕ} (hd : 2 ≤ d)
    {κ : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {P : κ → Matrix (Fin d) (Fin d) ℂ} {idIdx : κ}
    (hP : IsHermitianOperatorBasis P idIdx)
    (hP_norm : ∀ a, ‖P a‖ ≤ 1)
    (ψ : EuclideanSpace ℂ (Fin d × Fin d))
    (hχ : 2 ≤ schmidtRank ψ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {K : ℕ}
    [Nonempty {a : κ // a ≠ idIdx}]
    (hK : 2880 * Real.pi ^ 2 * (schmidtRank ψ : ℝ) ^ 2 *
        Real.log (2 * (d : ℝ) * (schmidtRank ψ : ℝ) ^ 2 / η) *
        Real.log (2 * (schmidtRank ψ : ℝ) / η) < (K : ℝ)) :
    1 - η ≤ ((haarUnitaryMeasure d).prod
        ((haarUnitaryMeasure d).prod (nonIdUniformSample idIdx K))).real
        {q | (projectedCM P
          (((q.1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
            (q.2.1 : Matrix (Fin d) (Fin d) ℂ)).toEuclideanLin ψ)
          (insert idIdx (Finset.univ.image fun k : Fin K ↦ (q.2.2 k).1))).rank =
          (schmidtRank ψ) ^ 2} := by
  set χ := schmidtRank ψ
  obtain ⟨lam, l, r, hlam, hl, hr, _, hψ⟩ := exists_schmidtDecomposition ψ
  let μU := haarUnitaryMeasure d
  let ν := nonIdUniformSample idIdx K
  let μAll := μU.prod (μU.prod ν)
  have hK' : 2880 * Real.pi ^ 2 * (χ : ℝ) ^ 2 *
      Real.log ((d : ℝ) * (χ : ℝ) ^ 2 / (η / 2)) * Real.log ((χ : ℝ) / (η / 2)) < (K : ℝ) := by
    have h1 : (d : ℝ) * (χ : ℝ) ^ 2 / (η / 2) = 2 * (d : ℝ) * (χ : ℝ) ^ 2 / η := by ring
    have h2 : (χ : ℝ) / (η / 2) = 2 * (χ : ℝ) / η := by ring
    rw [h1, h2]
    exact hK
  have hA := corollary_main hd hχ hP hP_norm hl (by positivity : 0 < η / 2)
    (by linarith : η / 2 ≤ 1) hK'
  have hB := corollary_main hd hχ hP hP_norm hr (by positivity : 0 < η / 2)
    (by linarith : η / 2 ≤ 1) hK'
  let projA : Matrix.unitaryGroup (Fin d) ℂ ×
      (Matrix.unitaryGroup (Fin d) ℂ × (Fin K → {a : κ // a ≠ idIdx})) →
      Matrix.unitaryGroup (Fin d) ℂ × (Fin K → {a : κ // a ≠ idIdx}) :=
    fun q ↦ (q.1, q.2.2)
  let projB : Matrix.unitaryGroup (Fin d) ℂ ×
      (Matrix.unitaryGroup (Fin d) ℂ × (Fin K → {a : κ // a ≠ idIdx})) →
      Matrix.unitaryGroup (Fin d) ℂ × (Fin K → {a : κ // a ≠ idIdx}) :=
    fun q ↦ (q.2.1, q.2.2)
  have hmpA : MeasurePreserving projA μAll (μU.prod ν) := by
    have h1 : MeasurePreserving (fun p : Matrix.unitaryGroup (Fin d) ℂ ×
        (Fin K → {a : κ // a ≠ idIdx}) ↦ p.2) (μU.prod ν) ν :=
      MeasureTheory.measurePreserving_snd
    exact (MeasurePreserving.id μU).prod h1
  have hmpB : MeasurePreserving projB μAll (μU.prod ν) :=
    MeasureTheory.measurePreserving_snd
  let GoodPair (u : Fin χ → EuclideanSpace ℂ (Fin d)) :
      Set (Matrix.unitaryGroup (Fin d) ℂ × (Fin K → {a : κ // a ≠ idIdx})) :=
    {p | Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin K ↦
      projFrameVec u ((p.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (p.2 k).1 *
        (p.1 : Matrix (Fin d) (Fin d) ℂ)))) = χ ^ 2 - 1}
  have hGood_meas (u : Fin χ → EuclideanSpace ℂ (Fin d)) : MeasurableSet (GoodPair u) := by
    have hunion : GoodPair u = ⋃ s : Fin K → {a : κ // a ≠ idIdx},
        {U : Matrix.unitaryGroup (Fin d) ℂ |
          Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : Fin K ↦
            projFrameVec u ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (s k).1 *
              (U : Matrix (Fin d) (Fin d) ℂ)))) = χ ^ 2 - 1} ×ˢ ({s} : Set _) := by
      ext ⟨U, s⟩
      simp only [GoodPair, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨s, h, rfl⟩, fun ⟨_, hs, h⟩ ↦ h ▸ hs⟩
    rw [hunion]
    refine MeasurableSet.iUnion fun s ↦ ?_
    have : DiscreteMeasurableSpace (Fin K → {a : κ // a ≠ idIdx}) :=
      MeasurableSingletonClass.toDiscreteMeasurableSpace
    exact (isOpen_fullRank_unitary (by omega) P u (fun k ↦ (s k).1)).measurableSet.prod
      (measurableSet_singleton s)
  have hBadA : μAll.real (projA ⁻¹' (GoodPair l)ᶜ) ≤ η / 2 := by
    rw [Measure.real, hmpA.measure_preimage (hGood_meas l).compl.nullMeasurableSet]
    have : (μU.prod ν).real (GoodPair l)ᶜ ≤ η / 2 := by
      rw [probReal_compl_eq_one_sub (hGood_meas l)]
      linarith
    exact this
  have hBadB : μAll.real (projB ⁻¹' (GoodPair r)ᶜ) ≤ η / 2 := by
    rw [Measure.real, hmpB.measure_preimage (hGood_meas r).compl.nullMeasurableSet]
    have : (μU.prod ν).real (GoodPair r)ᶜ ≤ η / 2 := by
      rw [probReal_compl_eq_one_sub (hGood_meas r)]
      linarith
    exact this
  let GoodAll := (projA ⁻¹' GoodPair l) ∩ (projB ⁻¹' GoodPair r)
  have hGoodAll_meas : MeasurableSet GoodAll :=
    ((hGood_meas l).preimage hmpA.measurable).inter ((hGood_meas r).preimage hmpB.measurable)
  have hGoodAll_prob : 1 - η ≤ μAll.real GoodAll := by
    have hbad : μAll.real GoodAllᶜ ≤ η := by
      have heq : GoodAllᶜ = (projA ⁻¹' (GoodPair l)ᶜ) ∪ (projB ⁻¹' (GoodPair r)ᶜ) := by
        ext x; simp [GoodAll]
      rw [heq]
      exact (measureReal_union_le _ _).trans (by linarith)
    rw [probReal_compl_eq_one_sub hGoodAll_meas] at hbad
    linarith
  have hortho_unit (U : Matrix.unitaryGroup (Fin d) ℂ) {u : Fin χ → EuclideanSpace ℂ (Fin d)}
      (hu : Orthonormal ℂ u) :
      Orthonormal ℂ (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (u i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hUU : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    have hstep : ⟪(U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (u i),
        (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (u j)⟫_ℂ = ⟪u i, u j⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have h1 : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ.toEuclideanLin
          ((U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (u j)) = u j := by
        ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hUU]
      rw [h1]
    rw [hstep, orthonormal_iff_ite.mp hu i j]
  refine hGoodAll_prob.trans (measureReal_mono fun ⟨U_A, U_B, ω⟩ ⟨hωA, hωB⟩ ↦ ?_)
  let S : Finset κ := Finset.univ.image fun k : Fin K ↦ (ω k).1
  have hψ' :
      ((U_A : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (U_B : Matrix (Fin d) (Fin d) ℂ)).toEuclideanLin ψ =
      ∑ i : Fin χ, (Real.sqrt (lam i) : ℂ) •
        Cslib.Quantum.prodState ((U_A : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (l i))
          ((U_B : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (r i)) := by
    rw [hψ, kronecker_toEuclideanLin_schmidt]
  have hspan_eq (U : Matrix.unitaryGroup (Fin d) ℂ) (u : Fin χ → EuclideanSpace ℂ (Fin d)) :
      Submodule.span ℂ ((fun a ↦ projFrameVec
          (fun i ↦ (U : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (u i)) (P a)) '' (S : Set κ)) =
        Submodule.span ℂ (Set.range fun k : Fin K ↦
          projFrameVec u ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * P (ω k).1 *
            (U : Matrix (Fin d) (Fin d) ℂ))) := by
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, S, Finset.mem_image, Finset.mem_univ,
      true_and, projFrameVec_conj_unitary]
    constructor
    · rintro ⟨a, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨(ω k).1, ⟨k, rfl⟩, rfl⟩
  exact rank_projectedCM_eq_sq_of_projFrame_full_rank hP (by omega : 1 ≤ χ) hlam
    (hortho_unit U_A hl) (hortho_unit U_B hr) hψ' S
    (by rw [hspan_eq]; exact hωA) (by rw [hspan_eq]; exact hωB)

/-! ### Section 5: Proposition 1 (`main.tex:325-327`) — Measurement Noise Singular Values -/

/-- **Proposition 1 (`main.tex:325-327`) — explicit sub-Gaussian tail**:
Let `δT : Ω → Matrix m m ℝ` be a random measurement-error matrix with independent entries,
each having a sub-Gaussian MGF with variance proxy `ε²`. Then for every `t ≥ 0`, with
probability at least `1 - 2 exp(-t²)`, EVERY singular value of `δT` is at most
`8 ε (2 √|m| + t)`. Proved directly via Vershynin Theorem 4.4.5
(`ProbabilityTheory.iIndepFun.measureReal_matrix_l2_opNorm_gt_le` in `TauCeti`). -/
theorem noise_singularValues_bound
    {Ω m : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δT : Ω → Matrix m m ℝ}
    (hindep : iIndepFun (fun p : m × m ↦ fun ω ↦ δT ω p.1 p.2) μ)
    {ε : ℝ≥0} (hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ δT ω i j) (ε ^ 2) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ k : ℕ,
        8 * (ε : ℝ) * (2 * Real.sqrt (Fintype.card m) + t) <
          (Matrix.toEuclideanLin (δT ω)).singularValues k} ≤
      2 * Real.exp (-(t ^ 2)) := by
  have htail := hindep.measureReal_matrix_l2_opNorm_gt_le hsub ht
  have hsub_set : {ω | ∃ k : ℕ,
      8 * (ε : ℝ) * (2 * Real.sqrt (Fintype.card m) + t) <
        (Matrix.toEuclideanLin (δT ω)).singularValues k} ⊆
      {ω | 8 * (ε : ℝ) * (Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card m) + t) <
        ‖δT ω‖} := by
    intro ω ⟨k, hk⟩
    have hle : (Matrix.toEuclideanLin (δT ω)).singularValues k ≤ ‖δT ω‖ := by
      have h0 : (Matrix.toEuclideanLin (δT ω)).singularValues k ≤
          (Matrix.toEuclideanLin (δT ω)).singularValues 0 :=
        (Matrix.toEuclideanLin (δT ω)).singularValues_antitone (Nat.zero_le k)
      rw [← LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] at h0
      exact h0.trans_eq (by rw [Matrix.l2_opNorm_def]; rfl)
    have h2 : Real.sqrt (Fintype.card m) + Real.sqrt (Fintype.card m) + t =
        2 * Real.sqrt (Fintype.card m) + t := by ring
    rw [h2]
    exact lt_of_lt_of_le hk hle
  exact (measureReal_mono hsub_set).trans htail

/-- **Proposition 1 (`main.tex:325-327`) — canonical `O(√|S| ε)` high-probability specialization**:
Setting `t = √|m|` in `noise_singularValues_bound` shows that with probability at least
`1 - 2 exp(-|m|)`, every singular value of `δT_S` is at most `24 √|m| ε`, and consequently
every singular value of `T_S + δT_S` differs from that of `T_S` by at most `24 √|m| ε`. -/
theorem noise_singularValues_high_prob
    {Ω m : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δT : Ω → Matrix m m ℝ}
    (hindep : iIndepFun (fun p : m × m ↦ fun ω ↦ δT ω p.1 p.2) μ)
    {ε : ℝ≥0} (hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ δT ω i j) (ε ^ 2) μ) :
    μ.real {ω | ∃ k : ℕ,
        24 * Real.sqrt (Fintype.card m) * (ε : ℝ) <
          (Matrix.toEuclideanLin (δT ω)).singularValues k} ≤
      2 * Real.exp (-(Fintype.card m : ℝ)) := by
  have h := noise_singularValues_bound hindep hsub (Real.sqrt_nonneg (Fintype.card m))
  have hsq : (Real.sqrt (Fintype.card m)) ^ 2 = (Fintype.card m : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  rw [hsq] at h
  convert h using 3
  ext ω
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

/-- Weyl perturbation consequence of Proposition 1 (`main.tex:322-327`): for any deterministic
real correlation matrix `T_S` and sub-Gaussian measurement error `δT_S`, the singular values of
`T_S + δT_S` deviate from those of `T_S` by at most `24 √|S| ε` outside probability
`2 exp(-|S|)`. -/
theorem perturbedCM_singularValues_high_prob
    {Ω m : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (T_S : Matrix m m ℝ) {δT : Ω → Matrix m m ℝ}
    (hindep : iIndepFun (fun p : m × m ↦ fun ω ↦ δT ω p.1 p.2) μ)
    {ε : ℝ≥0} (hsub : ∀ i j, HasSubgaussianMGF (fun ω ↦ δT ω i j) (ε ^ 2) μ) :
    μ.real {ω | ∃ k : ℕ,
        24 * Real.sqrt (Fintype.card m) * (ε : ℝ) <
          |(Matrix.toEuclideanLin (T_S + δT ω)).singularValues k -
            (Matrix.toEuclideanLin T_S).singularValues k|} ≤
      2 * Real.exp (-(Fintype.card m : ℝ)) := by
  refine (measureReal_mono ?_).trans (noise_singularValues_high_prob hindep hsub)
  intro ω ⟨k, hk⟩
  refine ⟨0, ?_⟩
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (Matrix.toEuclideanLin (T_S + δT ω)) (Matrix.toEuclideanLin T_S) k
  have hsub_lin : Matrix.toEuclideanLin (T_S + δT ω) - Matrix.toEuclideanLin T_S =
      Matrix.toEuclideanLin (δT ω) := by
    rw [map_add, add_sub_cancel_left]
  rw [hsub_lin, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] at hweyl
  exact lt_of_lt_of_le hk hweyl

end Papers.arxiv_2601_11040
