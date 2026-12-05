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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2601_11040.LiebConcavity
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Tropp's Matrix Chernoff Bound and Appendix A (`thm:singularv`, `coro:isotropic`)

This module proves the random-matrix concentration results of Appendix A (`main.tex:386-432`)
of `arXiv:2601.11040` unconditionally under standard Lean axioms from Lieb's concavity theorem:

## Main results
- `integral_re_trace_exp_sum_le`: Tropp's master tail bound for independent bounded Hermitian
  random matrices.
- `vershynin_minSingularValue_tail_explicit`, `vershynin_minSingularValue_tail`:
  **Theorem** (`thm:singularv`, Vershynin Theorem 5.41) with explicit constant $c = 1 / 2$.
- `isotropic_sample_full_rank`, `isotropic_sample_full_rank_of_two_le`:
  **Corollary** (`coro:isotropic`), showing $O(\mu \ln(n / \eta))$ isotropic samples span
  $\mathbb{C}^n$ with probability at least $1 - \eta$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Real NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2601_11040

/-! ### Section 4: Tropp's master tail bound for independent bounded Hermitian matrices -/

/-- Closed bounded positive-definite box `{A Hermitian | c₁ • 1 ≤ A ≤ c₂ • 1}`. -/
private def posBox (n : Type*) [DecidableEq n] (c₁ c₂ : ℝ) : Set (Matrix n n ℂ) :=
  {A | A.IsHermitian ∧ c₁ • (1 : Matrix n n ℂ) ≤ A ∧ A ≤ c₂ • (1 : Matrix n n ℂ)}

private theorem continuous_matrix_exp {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℂ)
  exact NormedSpace.exp_continuous

private theorem continuous_matrix_trace {n : Type*} [Fintype n] :
    Continuous (Matrix.trace : Matrix n n ℂ → ℂ) := by
  have hdiag (a : n) : Continuous fun A : Matrix n n ℂ ↦ A a a :=
    (continuous_apply a).comp (continuous_apply a)
  have hsum : ∀ s : Finset n, Continuous fun A : Matrix n n ℂ ↦ ∑ i ∈ s, A i i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hdiag a).add ih
  exact hsum Finset.univ

private theorem re_trace_cfc_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ i : n, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc]
  have hconj : ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary)
      (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues))).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)).trace := by
    simp only [Unitary.conjStarAlgAut_apply]
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [hconj, Matrix.trace_diagonal]
  simp

private theorem isClosed_posBox {n : Type*} [Finite n] [DecidableEq n] (c₁ c₂ : ℝ) :
    IsClosed (posBox n c₁ c₂) := by
  have := Fintype.ofFinite n
  have hcont_ct : Continuous (Matrix.conjTranspose : Matrix n n ℂ → Matrix n n ℂ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hH : IsClosed {A : Matrix n n ℂ | A.IsHermitian} :=
    isClosed_eq hcont_ct continuous_id
  have hpsd_closed : IsClosed {M : Matrix n n ℂ | M.PosSemidef} := by
    have heq : {M : Matrix n n ℂ | M.PosSemidef} =
        {M : Matrix n n ℂ | M.IsHermitian} ∩
          ⋂ v : n → ℂ, {M : Matrix n n ℂ | 0 ≤ (star v ⬝ᵥ M *ᵥ v).re} := by
      ext M
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hM
        change M.PosSemidef at hM
        rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM
        exact ⟨hM.1, fun v ↦ (Complex.nonneg_iff.mp (hM.2 v)).1⟩
      · rintro ⟨hM, hre⟩
        change M.PosSemidef
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hM, fun v ↦ Complex.nonneg_iff.mpr ⟨hre v, ?_⟩⟩
        have hconj : star (star v ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ v := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hij := congr_fun (congr_fun hM i) j
          simp only [Matrix.conjTranspose_apply] at hij
          rw [← hij]; ring
        have him := congr_arg Complex.im hconj
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
    rw [heq]
    refine hH.inter (isClosed_iInter fun v ↦ ?_)
    have hcont : Continuous fun M : Matrix n n ℂ ↦ (star v ⬝ᵥ M *ᵥ v).re := by
      refine Complex.continuous_re.comp ?_
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact isClosed_le continuous_const hcont
  have h1 : IsClosed {A : Matrix n n ℂ | c₁ • (1 : Matrix n n ℂ) ≤ A} := by
    have hsub : {A : Matrix n n ℂ | c₁ • (1 : Matrix n n ℂ) ≤ A} =
        (fun A : Matrix n n ℂ ↦ A - c₁ • 1) ⁻¹' {M | M.PosSemidef} := by
      ext A; simp [Matrix.le_iff]
    rw [hsub]
    exact hpsd_closed.preimage (continuous_id.sub continuous_const)
  have h2 : IsClosed {A : Matrix n n ℂ | A ≤ c₂ • (1 : Matrix n n ℂ)} := by
    have hsub : {A : Matrix n n ℂ | A ≤ c₂ • (1 : Matrix n n ℂ)} =
        (fun A : Matrix n n ℂ ↦ c₂ • 1 - A) ⁻¹' {M | M.PosSemidef} := by
      ext A; simp [Matrix.le_iff]
    rw [hsub]
    exact hpsd_closed.preimage (continuous_const.sub continuous_id)
  exact hH.inter (h1.inter h2)

private theorem isCompact_posBox {n : Type*} [Finite n] [DecidableEq n] (c₁ c₂ : ℝ) :
    IsCompact (posBox n c₁ c₂) := by
  have := Fintype.ofFinite n
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_posBox c₁ c₂) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix n n ℂ)]
  refine ⟨max |c₁| |c₂|, fun A hA ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hAherm : A.IsHermitian := hA.1
  have hlow := (smul_one_le_hermitian_iff_le_eigenvalues hAherm c₁).mp hA.2.1
  have hhigh := (hermitian_le_smul_one_iff_eigenvalues_le hAherm c₂).mp hA.2.2
  have hspec : A = (hAherm.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i ↦ (hAherm.eigenvalues i : ℂ)) *
      (hAherm.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    simpa [Function.comp_def, Matrix.star_eq_conjTranspose] using hAherm.spectral_theorem
  have hUnorm : ‖(hAherm.eigenvectorUnitary : Matrix n n ℂ)‖ ≤ 1 := by
    have hU : (hAherm.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        (hAherm.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hAherm.eigenvectorUnitary.2
    have hsq : ‖(hAherm.eigenvectorUnitary : Matrix n n ℂ)‖ *
        ‖(hAherm.eigenvectorUnitary : Matrix n n ℂ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hU]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (hAherm.eigenvectorUnitary : Matrix n n ℂ)]
  have hAnorm : ‖A‖ ≤ ‖Matrix.diagonal (fun i ↦ (hAherm.eigenvalues i : ℂ))‖ := by
    calc
      ‖A‖ = ‖(hAherm.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal (fun i ↦ (hAherm.eigenvalues i : ℂ)) *
          (hAherm.eigenvectorUnitary : Matrix n n ℂ)ᴴ‖ := congrArg norm hspec
      _ ≤ ‖(hAherm.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal (fun i ↦ (hAherm.eigenvalues i : ℂ))‖ *
            ‖(hAherm.eigenvectorUnitary : Matrix n n ℂ)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(hAherm.eigenvectorUnitary : Matrix n n ℂ)‖ *
            ‖Matrix.diagonal (fun i ↦ (hAherm.eigenvalues i : ℂ))‖) *
            ‖(hAherm.eigenvectorUnitary : Matrix n n ℂ)‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Matrix.diagonal (fun i ↦ (hAherm.eigenvalues i : ℂ))‖) * 1 := by
          have hd0 : 0 ≤ ‖Matrix.diagonal (fun i ↦ (hAherm.eigenvalues i : ℂ))‖ := norm_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hUnorm hd0) hUnorm (norm_nonneg _)
            (by positivity)
      _ = ‖Matrix.diagonal (fun i ↦ (hAherm.eigenvalues i : ℂ))‖ := by ring
  refine hAnorm.trans ?_
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · have : -max |c₁| |c₂| ≤ -|c₁| := neg_le_neg (le_max_left _ _)
    linarith [neg_abs_le c₁, hlow i]
  · exact (hhigh i).trans ((le_abs_self c₂).trans (le_max_right _ _))

private theorem convex_posBox {n : Type*} [DecidableEq n] (c₁ c₂ : ℝ) :
    Convex ℝ (posBox n c₁ c₂) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul (star_trivial a)).add (hY.1.smul (star_trivial b)), ?_, ?_⟩
  · rw [Matrix.le_iff]
    have heq : a • X + b • Y - c₁ • (1 : Matrix n n ℂ) =
        a • (X - c₁ • 1) + b • (Y - c₁ • 1) := by
      calc
        a • X + b • Y - c₁ • (1 : Matrix n n ℂ)
          = a • X + b • Y - (a + b) • (c₁ • (1 : Matrix n n ℂ)) := by rw [hab, one_smul]
        _ = a • (X - c₁ • 1) + b • (Y - c₁ • 1) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [heq]
    exact ((Matrix.le_iff.mp hX.2.1).smul ha).add ((Matrix.le_iff.mp hY.2.1).smul hb)
  · rw [Matrix.le_iff]
    have heq : c₂ • (1 : Matrix n n ℂ) - (a • X + b • Y) =
        a • (c₂ • 1 - X) + b • (c₂ • 1 - Y) := by
      calc
        c₂ • (1 : Matrix n n ℂ) - (a • X + b • Y)
          = (a + b) • (c₂ • (1 : Matrix n n ℂ)) - (a • X + b • Y) := by rw [hab, one_smul]
        _ = a • (c₂ • 1 - X) + b • (c₂ • 1 - Y) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [heq]
    exact ((Matrix.le_iff.mp hX.2.2).smul ha).add ((Matrix.le_iff.mp hY.2.2).smul hb)

private theorem integral_mem_posBox {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ : ℝ} {A : Ω → Matrix n n ℂ}
    (hA_int : Integrable A P) (hA_box : ∀ᵐ ω ∂P, A ω ∈ posBox n c₁ c₂) :
    (∫ ω, A ω ∂P) ∈ posBox n c₁ c₂ :=
  (convex_posBox c₁ c₂).integral_mem (isClosed_posBox c₁ c₂) hA_box hA_int

private theorem integral_le_of_ae_le {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω} {A B : Ω → Matrix n n ℂ}
    (hA : Integrable A P) (hB : Integrable B P) (hle : ∀ᵐ ω ∂P, A ω ≤ B ω) :
    ∫ ω, A ω ∂P ≤ ∫ ω, B ω ∂P := by
  rw [Matrix.le_iff, ← integral_sub hB hA]
  have hHerm : (∫ ω, (B ω - A ω) ∂P).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply]
    have hconj_int : ∀ (r c : n) (M : Ω → Matrix n n ℂ), Integrable M P →
        (∫ ω, M ω ∂P) r c = ∫ ω, M ω r c ∂P := fun r c M hM ↦ by
      let ev : Matrix n n ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X ↦ X r c
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      exact (ev.integral_comp_comm hM).symm
    rw [hconj_int j i (fun ω ↦ B ω - A ω) (hB.sub hA),
      hconj_int i j (fun ω ↦ B ω - A ω) (hB.sub hA)]
    have hstar : star (∫ ω, (B ω - A ω) j i ∂P) = ∫ ω, star ((B ω - A ω) j i) ∂P := by
      simpa only [Complex.star_def, Complex.conjCLE_apply] using
        (Complex.conjCLE.integral_comp_comm (μ := P) (fun ω ↦ (B ω - A ω) j i)).symm
    rw [hstar]
    refine integral_congr_ae (hle.mono fun ω hω ↦ ?_)
    have hH := (Matrix.le_iff.mp hω).1
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH i) j
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v ↦ ?_⟩
  let qf : Matrix n n ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ star v ⬝ᵥ X *ᵥ v
        map_add' := fun X Y ↦ by simp [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c X ↦ by
          simp [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }
  have hq : star v ⬝ᵥ (∫ ω, (B ω - A ω) ∂P) *ᵥ v =
      ∫ ω, (star v ⬝ᵥ (B ω - A ω) *ᵥ v) ∂P :=
    (qf.integral_comp_comm (hB.sub hA)).symm
  rw [hq, Complex.nonneg_iff]
  have hint_q : Integrable (fun ω ↦ star v ⬝ᵥ (B ω - A ω) *ᵥ v) P :=
    qf.integrable_comp (hB.sub hA)
  constructor
  · have hre : (∫ ω, (star v ⬝ᵥ (B ω - A ω) *ᵥ v) ∂P).re =
        ∫ ω, (star v ⬝ᵥ (B ω - A ω) *ᵥ v).re ∂P :=
      (Complex.reCLM.integral_comp_comm hint_q).symm
    rw [hre]
    exact integral_nonneg_of_ae (hle.mono fun ω hω ↦
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (Matrix.le_iff.mp hω)).2 v)).1)
  · have him : (∫ ω, (star v ⬝ᵥ (B ω - A ω) *ᵥ v) ∂P).im =
        ∫ ω, (star v ⬝ᵥ (B ω - A ω) *ᵥ v).im ∂P :=
      (Complex.imCLM.integral_comp_comm hint_q).symm
    rw [him]
    exact (integral_eq_zero_of_ae (hle.mono fun ω hω ↦
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (Matrix.le_iff.mp hω)).2 v)).2.symm)).symm

private theorem exp_mem_posBox {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℂ} (hY : Y.IsHermitian) {a b : ℝ}
    (ha : a • (1 : Matrix n n ℂ) ≤ Y) (hb : Y ≤ b • (1 : Matrix n n ℂ)) :
    NormedSpace.exp Y ∈ posBox n (Real.exp a) (Real.exp b) := by
  refine ⟨hY.exp, ?_, ?_⟩
  · have hlow := (smul_one_le_hermitian_iff_le_eigenvalues hY a).mp ha
    have h1 : Real.exp a • (1 : Matrix n n ℂ) = cfc (fun _ : ℝ ↦ Real.exp a) Y := by
      rw [cfc_const (Real.exp a) Y, Algebra.algebraMap_eq_smul_one]
    rw [h1, exp_hermitian_eq_cfc hY]
    exact cfc_real_le_of_le hY fun i ↦ Real.exp_le_exp.mpr (hlow i)
  · have hhigh := (hermitian_le_smul_one_iff_eigenvalues_le hY b).mp hb
    have h1 : Real.exp b • (1 : Matrix n n ℂ) = cfc (fun _ : ℝ ↦ Real.exp b) Y := by
      rw [cfc_const (Real.exp b) Y, Algebra.algebraMap_eq_smul_one]
    rw [h1, exp_hermitian_eq_cfc hY]
    exact cfc_real_le_of_le hY fun i ↦ Real.exp_le_exp.mpr (hhigh i)

private theorem integrable_of_ae_mem_posBox {Ω n : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ : ℝ} {A : Ω → Matrix n n ℂ}
    (hA_meas : AEStronglyMeasurable A P) (hA_box : ∀ᵐ ω ∂P, A ω ∈ posBox n c₁ c₂) :
    Integrable A P := by
  obtain ⟨R, hR⟩ := (isCompact_posBox (n := n) c₁ c₂).isBounded.subset_closedBall 0
  refine Integrable.of_bound hA_meas R (hA_box.mono fun ω hω ↦ ?_)
  have hm := hR hω
  rwa [Metric.mem_closedBall, dist_zero_right] at hm

private theorem continuousOn_liebTraceExp {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) :
    ContinuousOn (liebTraceExp H) {A : Matrix n n ℂ | A.PosDef} := by
  have hlog : ContinuousOn (cfc Real.log : Matrix n n ℂ → Matrix n n ℂ)
      {A : Matrix n n ℂ | A.PosDef} :=
    (Matrix.contDiffOn_cfc_log (n := n) (𝕜 := ℂ) (k := 1)).continuousOn
  have hadd : ContinuousOn (fun A : Matrix n n ℂ ↦ H + cfc Real.log A)
      {A : Matrix n n ℂ | A.PosDef} := continuousOn_const.add hlog
  have htr : Continuous fun X : Matrix n n ℂ ↦ X.trace.re :=
    Complex.continuous_re.comp continuous_matrix_trace
  exact htr.comp_continuousOn (continuous_matrix_exp.comp_continuousOn hadd)

/-- **One-step Lieb–Jensen bound**: for a deterministic Hermitian `H` and a bounded Hermitian
random matrix `Y`, `𝔼[Re Tr exp(H + Y)] ≤ Re Tr exp(H + log 𝔼[exp Y])`. -/
theorem integral_re_trace_exp_add_le
    {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {a b : ℝ}
    {Y : Ω → Matrix n n ℂ} (hY_meas : Measurable Y)
    (hY_herm : ∀ᵐ ω ∂P, (Y ω).IsHermitian)
    (hY_lo : ∀ᵐ ω ∂P, a • (1 : Matrix n n ℂ) ≤ Y ω)
    (hY_hi : ∀ᵐ ω ∂P, Y ω ≤ b • (1 : Matrix n n ℂ)) :
    ∫ ω, (NormedSpace.exp (H + Y ω)).trace.re ∂P ≤
      (NormedSpace.exp (H + cfc Real.log (∫ ω, NormedSpace.exp (Y ω) ∂P))).trace.re := by
  let A : Ω → Matrix n n ℂ := fun ω ↦ NormedSpace.exp (Y ω)
  have hA_meas : Measurable A := continuous_matrix_exp.measurable.comp hY_meas
  have hA_box : ∀ᵐ ω ∂P, A ω ∈ posBox n (Real.exp a) (Real.exp b) := by
    filter_upwards [hY_herm, hY_lo, hY_hi] with ω h1 h2 h3
    exact exp_mem_posBox h1 h2 h3
  have hsub : posBox n (Real.exp a) (Real.exp b) ⊆ {X : Matrix n n ℂ | X.PosDef} :=
    fun X hX ↦ hermitian_posDef_of_smul_one_le hX.1 (Real.exp_pos a) hX.2.1
  have hA_int : Integrable A P := integrable_of_ae_mem_posBox hA_meas.aestronglyMeasurable hA_box
  have hconc : ConcaveOn ℝ (posBox n (Real.exp a) (Real.exp b)) (liebTraceExp H) :=
    (concaveOn_liebTraceExp hH).subset hsub (convex_posBox (Real.exp a) (Real.exp b))
  have hcont : ContinuousOn (liebTraceExp H) (posBox n (Real.exp a) (Real.exp b)) :=
    (continuousOn_liebTraceExp H).mono hsub
  have hg_int : Integrable (liebTraceExp H ∘ A) P := by
    have hcomp_cont : ContinuousOn (liebTraceExp H) (posBox n (Real.exp a) (Real.exp b)) := hcont
    obtain ⟨M, hM⟩ := ((isCompact_posBox (n := n) (Real.exp a) (Real.exp b)).image_of_continuousOn
      hcomp_cont).isBounded.subset_closedBall 0
    have hae_eq : (fun ω ↦ liebTraceExp H (A ω)) =ᵐ[P]
        fun ω ↦ (NormedSpace.exp (H + Y ω)).trace.re := by
      filter_upwards [hY_herm] with ω hω
      simp only [liebTraceExp_eq, A, hω.cfc_log_exp]
    have hae_meas : AEStronglyMeasurable (liebTraceExp H ∘ A) P := by
      have hm : Measurable fun ω ↦ (NormedSpace.exp (H + Y ω)).trace.re :=
        Complex.continuous_re.measurable.comp <| continuous_matrix_trace.measurable.comp <|
          continuous_matrix_exp.measurable.comp (measurable_const.add hY_meas)
      exact hm.aestronglyMeasurable.congr hae_eq.symm
    refine Integrable.of_bound hae_meas M (hA_box.mono fun ω hω ↦ ?_)
    have hm := hM ⟨A ω, hω, rfl⟩
    rwa [Metric.mem_closedBall, dist_zero_right] at hm
  have hjensen := hconc.le_map_integral hcont (isClosed_posBox (Real.exp a) (Real.exp b))
    hA_box hA_int hg_int
  have hlhs : ∫ ω, (NormedSpace.exp (H + Y ω)).trace.re ∂P =
      ∫ ω, (liebTraceExp H ∘ A) ω ∂P := by
    refine integral_congr_ae (hY_herm.mono fun ω hω ↦ ?_)
    simp only [Function.comp_apply, liebTraceExp_eq, A, hω.cfc_log_exp]
  rw [hlhs]
  exact hjensen

/-- **Tropp's Master Tail Bound** (subadditivity of the matrix CGF):
for independent bounded Hermitian random matrices `Y_1, ..., Y_N`,
`𝔼[Re Tr exp(H + ∑_i Y_i)] ≤ Re Tr exp(H + ∑_i log 𝔼[exp Y_i])`. -/
theorem integral_re_trace_exp_sum_le
    {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {Y : Fin N → Ω → Matrix n n ℂ} {a b : ℝ}
    (hindep : iIndepFun Y P) (hY_meas : ∀ i, Measurable (Y i))
    (hY_herm : ∀ i, ∀ᵐ ω ∂P, (Y i ω).IsHermitian)
    (hY_lo : ∀ i, ∀ᵐ ω ∂P, a • (1 : Matrix n n ℂ) ≤ Y i ω)
    (hY_hi : ∀ i, ∀ᵐ ω ∂P, Y i ω ≤ b • (1 : Matrix n n ℂ)) :
    ∀ (s : Finset (Fin N)) {H : Matrix n n ℂ}, H.IsHermitian →
      ∫ ω, (NormedSpace.exp (H + ∑ i ∈ s, Y i ω)).trace.re ∂P ≤
        (NormedSpace.exp
          (H + ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (Y i ω) ∂P))).trace.re := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro H _
    simp
  | @insert k s hk ih =>
    intro H hH
    -- Express the joint distribution of `(S_s, Y_k)` as a product measure using independence.
    let S : Ω → Matrix n n ℂ := fun ω ↦ ∑ i ∈ s, Y i ω
    have hS_meas : Measurable S := Finset.measurable_sum s fun i _ ↦ hY_meas i
    have hSY_indep : IndepFun S (Y k) P := by
      have hfin := hindep.indepFun_finset s {k} (Finset.disjoint_singleton_right.mpr hk) hY_meas
      have h1 : Measurable (fun f : s → Matrix n n ℂ ↦ ∑ i : s, f i) :=
        Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
      have h2 : Measurable (fun f : ({k} : Finset (Fin N)) → Matrix n n ℂ ↦
          f ⟨k, Finset.mem_singleton_self k⟩) := measurable_pi_apply _
      have hcomp := hfin.comp h1 h2
      have heq1 : ((fun f : s → Matrix n n ℂ ↦ ∑ i : s, f i) ∘ fun ω (i : s) ↦ Y i.1 ω) = S := by
        funext ω; exact Finset.sum_coe_sort s (fun i ↦ Y i ω)
      rw [heq1] at hcomp
      exact hcomp
    have hprod_eq : P.map (fun ω ↦ (S ω, Y k ω)) = (P.map S).prod (P.map (Y k)) :=
      (indepFun_iff_map_prod_eq_prod_map_map hS_meas.aemeasurable
        (hY_meas k).aemeasurable).mp hSY_indep
    have : IsProbabilityMeasure (P.map S) :=
      (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map (Y k)) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas k).aemeasurable).mpr inferInstance
    -- Check boundedness of `S` and `Y k` on compact boxes so the integrand is bounded/integrable.
    have hS_box : ∀ᵐ ω ∂P,
        (S ω).IsHermitian ∧ (s.card * a) • (1 : Matrix n n ℂ) ≤ S ω ∧
          S ω ≤ (s.card * b) • (1 : Matrix n n ℂ) := by
      have hall_h : ∀ᵐ ω ∂P, ∀ i ∈ s, (Y i ω).IsHermitian :=
        ae_ball_iff (Finset.countable_toSet s) |>.mpr fun i _ ↦ hY_herm i
      have hall_lo : ∀ᵐ ω ∂P, ∀ i ∈ s, a • (1 : Matrix n n ℂ) ≤ Y i ω :=
        ae_ball_iff (Finset.countable_toSet s) |>.mpr fun i _ ↦ hY_lo i
      have hall_hi : ∀ᵐ ω ∂P, ∀ i ∈ s, Y i ω ≤ b • (1 : Matrix n n ℂ) :=
        ae_ball_iff (Finset.countable_toSet s) |>.mpr fun i _ ↦ hY_hi i
      filter_upwards [hall_h, hall_lo, hall_hi] with ω hh hlo hhi
      refine ⟨?_, ?_, ?_⟩
      · exact Matrix.isHermitian_iff_isSelfAdjoint.mpr <|
          Finset.sum_induction (fun i ↦ Y i ω) IsSelfAdjoint (fun _ _ ha hb ↦ ha.add hb)
            (IsSelfAdjoint.zero _)
            (fun i hi ↦ Matrix.isHermitian_iff_isSelfAdjoint.mp (hh i hi))
      · rw [Matrix.le_iff]
        have heq : S ω - (s.card * a) • (1 : Matrix n n ℂ) =
            ∑ i ∈ s, (Y i ω - a • (1 : Matrix n n ℂ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        rw [heq]
        exact Finset.sum_induction (fun i ↦ Y i ω - a • (1 : Matrix n n ℂ)) Matrix.PosSemidef
          (fun _ _ hx hy ↦ hx.add hy) Matrix.PosSemidef.zero
          (fun i hi ↦ Matrix.le_iff.mp (hlo i hi))
      · rw [Matrix.le_iff]
        have heq : (s.card * b) • (1 : Matrix n n ℂ) - S ω =
            ∑ i ∈ s, (b • (1 : Matrix n n ℂ) - Y i ω) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        rw [heq]
        exact Finset.sum_induction (fun i ↦ b • (1 : Matrix n n ℂ) - Y i ω) Matrix.PosSemidef
          (fun _ _ hx hy ↦ hx.add hy) Matrix.PosSemidef.zero
          (fun i hi ↦ Matrix.le_iff.mp (hhi i hi))
    have hS_map_box : ∀ᵐ X ∂(P.map S), X ∈ posBox n (s.card * a) (s.card * b) := by
      have hclosed := isClosed_posBox (n := n) (s.card * a) (s.card * b)
      exact (ae_map_iff hS_meas.aemeasurable hclosed.measurableSet).mpr hS_box
    have hYk_map_box : ∀ᵐ Z ∂(P.map (Y k)), Z ∈ posBox n a b := by
      have hclosed := isClosed_posBox (n := n) a b
      refine (ae_map_iff (hY_meas k).aemeasurable hclosed.measurableSet).mpr ?_
      filter_upwards [hY_herm k, hY_lo k, hY_hi k] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    let Φ : Matrix n n ℂ × Matrix n n ℂ → ℝ := fun p ↦
      (NormedSpace.exp (H + p.1 + p.2)).trace.re
    have hΦ_cont : Continuous Φ :=
      Complex.continuous_re.comp <| continuous_matrix_trace.comp <|
        continuous_matrix_exp.comp <|
          (continuous_const.add continuous_fst).add continuous_snd
    have hΦ_int : Integrable Φ ((P.map S).prod (P.map (Y k))) := by
      let A1 := posBox n (s.card * a) (s.card * b)
      let A2 := posBox n a b
      let K : Set (Matrix n n ℂ × Matrix n n ℂ) := A1 ×ˢ A2
      have hK_comp : IsCompact K := (isCompact_posBox _ _).prod (isCompact_posBox _ _)
      obtain ⟨M, hM⟩ := (hK_comp.image hΦ_cont).isBounded.subset_closedBall 0
      refine Integrable.of_bound hΦ_cont.aestronglyMeasurable M ?_
      have hprod_ae : ∀ᵐ p ∂((P.map S).prod (P.map (Y k))), p ∈ K := by
        rw [ae_iff]
        have hsub : {p : Matrix n n ℂ × Matrix n n ℂ | ¬ p ∈ K} ⊆
            (A1ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ A2ᶜ) := by
          intro p hp
          by_cases h1 : p.1 ∈ A1
          · exact Or.inr ⟨trivial, fun h2 ↦ hp ⟨h1, h2⟩⟩
          · exact Or.inl ⟨h1, trivial⟩
        have hA1 : (P.map S) A1ᶜ = 0 := ae_iff.mp hS_map_box
        have hA2 : (P.map (Y k)) A2ᶜ = 0 := ae_iff.mp hYk_map_box
        refine le_antisymm ?_ zero_le
        calc
          ((P.map S).prod (P.map (Y k))) {p | ¬ p ∈ K}
            ≤ ((P.map S).prod (P.map (Y k))) ((A1ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ A2ᶜ)) :=
              measure_mono hsub
          _ ≤ ((P.map S).prod (P.map (Y k))) (A1ᶜ ×ˢ Set.univ) +
              ((P.map S).prod (P.map (Y k))) (Set.univ ×ˢ A2ᶜ) := measure_union_le _ _
          _ = (P.map S) A1ᶜ * (P.map (Y k)) Set.univ +
              (P.map S) Set.univ * (P.map (Y k)) A2ᶜ := by
              rw [Measure.prod_prod, Measure.prod_prod]
          _ = 0 := by simp [hA1, hA2]
      filter_upwards [hprod_ae] with p hp
      have hm := hM ⟨p, hp, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right] at hm
    -- Apply Fubini + one-step Lieb–Jensen on the inner integral in `Y k`.
    set Lk : Matrix n n ℂ := cfc Real.log (∫ ω, NormedSpace.exp (Y k ω) ∂P)
    have hLk_eq : ∫ Z, NormedSpace.exp Z ∂(P.map (Y k)) = ∫ ω, NormedSpace.exp (Y k ω) ∂P :=
      integral_map (hY_meas k).aemeasurable continuous_matrix_exp.aestronglyMeasurable
    have hLk_herm : Lk.IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)
    have hinner_le : ∀ᵐ X ∂(P.map S),
        ∫ Z, Φ (X, Z) ∂(P.map (Y k)) ≤
          (NormedSpace.exp ((H + Lk) + X)).trace.re := by
      filter_upwards [hS_map_box] with X hX
      have hstep := integral_re_trace_exp_add_le (P := P.map (Y k)) (H := H + X)
        (hH.add hX.1) measurable_id
        (hYk_map_box.mono fun Z hZ ↦ hZ.1)
        (hYk_map_box.mono fun Z hZ ↦ hZ.2.1)
        (hYk_map_box.mono fun Z hZ ↦ hZ.2.2)
      simp only [id_eq] at hstep
      rw [hLk_eq] at hstep
      have hstep' : ∫ Z, (NormedSpace.exp (H + X + Z)).trace.re ∂(P.map (Y k)) ≤
          (NormedSpace.exp (H + X + Lk)).trace.re := hstep
      have hcomm : (H + X) + Lk = (H + Lk) + X := by abel
      simpa only [Φ, hcomm] using hstep'
    have hrhs_int : Integrable (fun X ↦ (NormedSpace.exp ((H + Lk) + X)).trace.re) (P.map S) := by
      have hcont : Continuous fun X : Matrix n n ℂ ↦
          (NormedSpace.exp ((H + Lk) + X)).trace.re :=
        Complex.continuous_re.comp <| continuous_matrix_trace.comp <|
          continuous_matrix_exp.comp (continuous_const.add continuous_id)
      obtain ⟨M, hM⟩ := ((isCompact_posBox (n :=
        n) (s.card * a) (s.card * b)).image hcont).isBounded.subset_closedBall 0
      refine Integrable.of_bound hcont.aestronglyMeasurable M (hS_map_box.mono fun X hX ↦ ?_)
      have hm := hM ⟨X, hX, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right] at hm
    have hrew_lhs :
        ∫ ω, (NormedSpace.exp (H + ∑ i ∈ insert k s, Y i ω)).trace.re ∂P =
          ∫ p, Φ p ∂((P.map S).prod (P.map (Y k))) := by
      rw [← hprod_eq, integral_map (hS_meas.prodMk (hY_meas k)).aemeasurable
        hΦ_cont.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [Φ, S, Finset.sum_insert hk]
      congr 3; abel
    calc
      ∫ ω, (NormedSpace.exp (H + ∑ i ∈ insert k s, Y i ω)).trace.re ∂P
        = ∫ p, Φ p ∂((P.map S).prod (P.map (Y k))) := hrew_lhs
      _ = ∫ X, ∫ Z, Φ (X, Z) ∂(P.map (Y k)) ∂(P.map S) := integral_prod Φ hΦ_int
      _ ≤ ∫ X, (NormedSpace.exp ((H + Lk) + X)).trace.re ∂(P.map S) :=
          integral_mono_ae hΦ_int.integral_prod_left hrhs_int hinner_le
      _ = ∫ ω, (NormedSpace.exp ((H + Lk) + S ω)).trace.re ∂P := by
          exact integral_map hS_meas.aemeasurable (by
            refine Continuous.aestronglyMeasurable ?_
            exact Complex.continuous_re.comp <| continuous_matrix_trace.comp <|
              continuous_matrix_exp.comp (continuous_const.add continuous_id))
      _ ≤ (NormedSpace.exp ((H + Lk) +
            ∑ i ∈ s, cfc Real.log (∫ ω, NormedSpace.exp (Y i ω) ∂P))).trace.re :=
          ih (hH.add hLk_herm)
      _ = (NormedSpace.exp (H +
            ∑ i ∈ insert k s, cfc Real.log (∫ ω, NormedSpace.exp (Y i ω) ∂P))).trace.re := by
          rw [Finset.sum_insert hk]; congr 3; abel

/-! ### Section 5: Vershynin Theorem 5.41 (`thm:singularv`) & Corollary `coro:isotropic` -/

private theorem scalar_chernoff_exponent {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    -(1 - δ) * Real.log (1 - δ) - δ ≤ -(δ ^ 2 / 2) := by
  -- Use `f(x) = (1 - x) log (1 - x) + x - x² / 2` has `f(0) = 0` and `f'(x) = -log(1 - x) - x ≥ 0`.
  let f : ℝ → ℝ := fun x ↦ (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) δ,
      HasDerivAt f (-Real.log (1 - x) - x) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) ((-1) / (1 - x)) x :=
      h1.log hx1.ne'
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x))) x := h1.mul h2
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * x / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have h5 : HasDerivAt f
        ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x)) + 1 - 2 * x / 2) x :=
      (h3.add (hasDerivAt_id x)).sub h4
    refine h5.congr_deriv ?_
    field_simp [hx1.ne']
    ring
  have hf_mono : MonotoneOn f (Set.Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) ?_ ?_ ?_
    · exact fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hf_deriv x hx').deriv]
      have hx1 : 0 < 1 - x := by linarith [hx'.2]
      have hlog := Real.log_le_sub_one_of_pos hx1
      linarith
  have h0 : f 0 ≤ f δ := hf_mono (Set.left_mem_Icc.mpr hδ0) (Set.right_mem_Icc.mpr hδ0) hδ0
  simp only [f, sub_zero, Real.log_one, mul_zero, add_zero, zero_pow two_ne_zero, zero_div] at h0
  linarith

private theorem rankOne_outer_le_norm_sq {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → ℂ) :
    let X : Matrix n n ℂ := Matrix.vecMulVec (star v) v
    X.PosSemidef ∧ X ≤ (‖WithLp.toLp 2 v‖ ^ 2) • (1 : Matrix n n ℂ) := by
  intro X
  have hH : X.IsHermitian := by
    ext a b
    simp [X, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hpsd : X.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun u ↦ ?_⟩
    have hq : star u ⬝ᵥ X *ᵥ u = star (v ⬝ᵥ u) * (v ⬝ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec, X, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
        star_mul', Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.nonneg_iff,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  refine ⟨hpsd, ?_⟩
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (star_trivial _)).sub hH, fun u ↦ ?_⟩
  have hq : star u ⬝ᵥ ((‖WithLp.toLp 2 v‖ ^ 2) • (1 : Matrix n n ℂ) - X) *ᵥ u =
      ((‖WithLp.toLp 2 v‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 - ‖v ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : star u ⬝ᵥ u = ((‖WithLp.toLp 2 u‖ ^ 2 : ℝ) : ℂ) := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 u)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] using h
    have h2 : star u ⬝ᵥ X *ᵥ u = ((‖v ⬝ᵥ u‖ ^ 2 : ℝ) : ℂ) := by
      have hq' : star u ⬝ᵥ X *ᵥ u = star (v ⬝ᵥ u) * (v ⬝ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec, X, Matrix.vecMulVec_apply, Pi.star_apply, star_sum,
          star_mul', Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hq', Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      Complex.real_smul, h1, h2]
    push_cast; ring
  rw [hq, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, sub_nonneg]
  refine ⟨?_, rfl⟩
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 (star v)) (WithLp.toLp 2 u)
  have hinner : ⟪WithLp.toLp 2 (star v), WithLp.toLp 2 u⟫_ℂ = v ⬝ᵥ u := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hnorm_star : ‖WithLp.toLp 2 (star v)‖ = ‖WithLp.toLp 2 v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp
  rw [hinner, hnorm_star] at hcs
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  simpa [mul_pow] using hsq

private theorem min_singularValue_sq_le_eigenvalues {N n : ℕ} (hn : 1 ≤ n)
    (M : Matrix (Fin N) (Fin n) ℂ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self M
    ∀ i : Fin n, ((Matrix.toEuclideanLin M).singularValues (n - 1)) ^ 2 ≤ hG.eigenvalues i := by
  intro hG i
  have hsymm : (LinearMap.adjoint (Matrix.toEuclideanLin M) ∘ₗ Matrix.toEuclideanLin M) =
      Matrix.toEuclideanLin (Mᴴ * M) := by
    ext v k
    rw [LinearMap.comp_apply, (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm]
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have heig_mem : hG.eigenvalues i ∈
      Set.range ((Matrix.toEuclideanLin M).isSymmetric_adjoint_comp_self.eigenvalues
        finrank_euclideanSpace_fin) := by
    by_contra hnot
    let T := LinearMap.adjoint (Matrix.toEuclideanLin M) ∘ₗ Matrix.toEuclideanLin M
    let hT := (Matrix.toEuclideanLin M).isSymmetric_adjoint_comp_self
    let b := hT.eigenvectorBasis finrank_euclideanSpace_fin
    let v := hG.eigenvectorBasis i
    have hv_ne : v ≠ 0 := hG.eigenvectorBasis.orthonormal.ne_zero i
    have hTv : T v = (hG.eigenvalues i : ℂ) • v := by
      dsimp only [T]; rw [hsymm]; ext k
      simpa [Matrix.toLpLin_apply, v] using congr_fun (hG.mulVec_eigenvectorBasis i) k
    have horth (j : Fin n) : ⟪b j, v⟫_ℂ = 0 := by
      have hne : (hG.eigenvalues i : ℂ) ≠ (hT.eigenvalues finrank_euclideanSpace_fin j : ℂ) := by
        intro heq
        exact hnot ⟨j, (Complex.ofReal_inj.mp heq).symm⟩
      have h1' : ⟪T (b j), v⟫_ℂ = ⟪b j, T v⟫_ℂ := hT (b j) v
      have hTb : T (b j) = (hT.eigenvalues finrank_euclideanSpace_fin j : ℂ) • b j :=
        hT.apply_eigenvectorBasis finrank_euclideanSpace_fin j
      rw [hTb, hTv, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1'
      have hdiff : ((hG.eigenvalues i : ℂ) - (hT.eigenvalues finrank_euclideanSpace_fin j : ℂ)) *
          ⟪b j, v⟫_ℂ = 0 := by linear_combination -h1'
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have hv0 : v = 0 := by
      have hexp := (b.sum_repr' v).symm
      rw [hexp]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [horth j, zero_smul]
    exact hv_ne hv0
  obtain ⟨j, hj⟩ := heig_mem
  have hsq : ((Matrix.toEuclideanLin M).singularValues j) ^ 2 = hG.eigenvalues i := by
    rw [(Matrix.toEuclideanLin M).sq_singularValues_fin finrank_euclideanSpace_fin j, hj]
  rw [← hsq]
  have hjle : (j : ℕ) ≤ n - 1 := by omega
  have hanti := (Matrix.toEuclideanLin M).singularValues_antitone hjle
  exact pow_le_pow_left₀ ((Matrix.toEuclideanLin M).singularValues_nonneg _) hanti 2

/-- **Theorem (`thm:singularv`, `main.tex:402-408`) — explicit constant `c = 1 / 2`**:
For an `N × n` complex random matrix `M` (`n ≥ 1`) whose rows are independent isotropic random
vectors with `‖M_i‖₂ ≤ √m` almost surely, and every `ε ≥ 0`,
`P { s_min(M) ≥ √N - ε √m } ≥ 1 - 2 n exp(-ε² / 2)`. -/
theorem vershynin_minSingularValue_tail_explicit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm_nn : 0 ≤ m)
    {M : Ω → Matrix (Fin N) (Fin n) ℂ}
    (hM_meas : ∀ i : Fin N, Measurable (fun ω ↦ M ω i))
    (hM_indep : iIndepFun (fun i ω ↦ M ω i) P)
    (hM_iso : ∀ i : Fin N, ∫ ω, Matrix.vecMulVec (star (M ω i)) (M ω i) ∂P = 1)
    (hM_norm : ∀ i : Fin N, ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (M ω i)‖ ≤ Real.sqrt m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    1 - 2 * (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * ε ^ 2) ≤
      P.real {ω | Real.sqrt N - ε * Real.sqrt m ≤
        (Matrix.toEuclideanLin (M ω)).singularValues (n - 1)} := by
  classical
  -- Step 0: Trivial cases when `ε √m ≥ √N` or `N = 0` or `ε = 0`.
  by_cases htriv : Real.sqrt N ≤ ε * Real.sqrt m
  · have huniv : {ω | Real.sqrt N - ε * Real.sqrt m ≤
        (Matrix.toEuclideanLin (M ω)).singularValues (n - 1)} = Set.univ := by
      ext ω
      simp only [Set.mem_univ, iff_true]
      change Real.sqrt N - ε * Real.sqrt m ≤ (Matrix.toEuclideanLin (M ω)).singularValues (n - 1)
      linarith [(Matrix.toEuclideanLin (M ω)).singularValues_nonneg (n - 1)]
    rw [huniv, probReal_univ]
    have hpos : 0 ≤ 2 * (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * ε ^ 2) := by positivity
    linarith
  push Not at htriv
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero, Real.sqrt_zero] at htriv
    linarith [mul_nonneg hε (Real.sqrt_nonneg m)]
  by_cases hε0 : ε = 0
  · subst hε0
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hneg : 1 - 2 * (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * 0 ^ 2) ≤ 0 := by
      norm_num; linarith
    exact hneg.trans measureReal_nonneg
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  -- Isotropy forces `n ≤ m`, hence `0 < m` and `1 ≤ m`.
  have hm_ge_n : (n : ℝ) ≤ m := by
    let i0 : Fin N := ⟨0, hN_pos⟩
    have hiso0 := hM_iso i0
    have hX_meas : Measurable fun ω ↦ Matrix.vecMulVec (star (M ω i0)) (M ω i0) := by
      refine Matrix.measurable_iff.mpr fun a b ↦ ?_
      exact (continuous_star.measurable.comp ((measurable_pi_apply a).comp (hM_meas i0))).mul
        ((measurable_pi_apply b).comp (hM_meas i0))
    have hX_int : Integrable (fun ω ↦ Matrix.vecMulVec (star (M ω i0)) (M ω i0)) P := by
      refine integrable_of_ae_mem_posBox (c₁ := 0) (c₂ := m) hX_meas.aestronglyMeasurable ?_
      filter_upwards [hM_norm i0] with ω hω
      have hro := rankOne_outer_le_norm_sq (M ω i0)
      refine ⟨hro.1.isHermitian, by simpa [Matrix.le_iff] using hro.1, ?_⟩
      have hsq : ‖WithLp.toLp 2 (M ω i0)‖ ^ 2 ≤ m := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hω 2
        rwa [Real.sq_sqrt hm_nn] at h
      exact hro.2.trans (by
        rw [Matrix.le_iff, ← sub_smul]
        exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hsq))
    have htr_eq : (n : ℝ) =
        ∫ ω, (Matrix.vecMulVec (star (M ω i0)) (M ω i0)).trace.re ∂P := by
      let trRe : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
        Complex.reCLM.comp (LinearMap.toContinuousLinearMap
          { toFun := Matrix.trace
            map_add' := Matrix.trace_add
            map_smul' := fun c A ↦ Matrix.trace_smul c A })
      have h := trRe.integral_comp_comm hX_int
      rw [hiso0] at h
      simpa [trRe] using h.symm
    rw [htr_eq]
    have hle_ae : ∀ᵐ ω ∂P,
        (Matrix.vecMulVec (star (M ω i0)) (M ω i0)).trace.re ≤ m := by
      filter_upwards [hM_norm i0] with ω hω
      have htr_norm : (Matrix.vecMulVec (star (M ω i0)) (M ω i0)).trace.re =
          ‖WithLp.toLp 2 (M ω i0)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [htr_norm]
      have h := pow_le_pow_left₀ (norm_nonneg _) hω 2
      rwa [Real.sq_sqrt hm_nn] at h
    have hint_re : Integrable
        (fun ω ↦ (Matrix.vecMulVec (star (M ω i0)) (M ω i0)).trace.re) P := by
      let trRe : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
        Complex.reCLM.comp (LinearMap.toContinuousLinearMap
          { toFun := Matrix.trace
            map_add' := Matrix.trace_add
            map_smul' := fun c A ↦ Matrix.trace_smul c A })
      exact trRe.integrable_comp hX_int
    calc
      ∫ ω, (Matrix.vecMulVec (star (M ω i0)) (M ω i0)).trace.re ∂P
        ≤ ∫ _ω, m ∂P := integral_mono_ae hint_re (integrable_const m) hle_ae
      _ = m := by simp
  have hm_pos : 0 < m := lt_of_lt_of_le (by exact_mod_cast hn) hm_ge_n
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  -- Step 1: Set `δ = ε √m / √N ∈ (0, 1)` and `θ = -log(1 - δ) / m > 0`.
  set δ := ε * Real.sqrt m / Real.sqrt N
  have hδ0 : 0 < δ :=
    div_pos (mul_pos hε_pos (Real.sqrt_pos.mpr hm_pos)) (Real.sqrt_pos.mpr hN_real)
  have hδ1 : δ < 1 := (div_lt_one (Real.sqrt_pos.mpr hN_real)).mpr htriv
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  set θ := -Real.log (1 - δ) / m
  have hθ : 0 < θ := div_pos (neg_pos.mpr (Real.log_neg h1δ (by linarith))) hm_pos
  have hexp_θm : Real.exp (-(θ * m)) = 1 - δ := by
    have harg : -(θ * m) = Real.log (1 - δ) := by dsimp [θ]; field_simp [hm_pos.ne']
    rw [harg, Real.exp_log h1δ]
  -- Step 2: Apply Tropp's master tail bound to `Y_i(ω) = (-θ) • X_i(ω)`.
  let X : Fin N → Ω → Matrix (Fin n) (Fin n) ℂ :=
    fun i ω ↦ Matrix.vecMulVec (star (M ω i)) (M ω i)
  let Y : Fin N → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦ (-θ) • X i ω
  have hX_meas (i : Fin N) : Measurable (X i) := by
    refine Matrix.measurable_iff.mpr fun a b ↦ ?_
    exact (continuous_star.measurable.comp ((measurable_pi_apply a).comp (hM_meas i))).mul
      ((measurable_pi_apply b).comp (hM_meas i))
  have hY_meas (i : Fin N) : Measurable (Y i) := (hX_meas i).const_smul (-θ)
  have hY_indep : iIndepFun Y P := by
    refine hM_indep.comp (fun _ v ↦ (-θ) • Matrix.vecMulVec (star v) v) (fun _ ↦ ?_)
    refine (Matrix.measurable_iff.mpr fun a b ↦ ?_).const_smul (-θ)
    exact (continuous_star.measurable.comp
      (measurable_pi_apply (X := fun _ : Fin n ↦ ℂ) a)).mul
      (measurable_pi_apply (X := fun _ : Fin n ↦ ℂ) b)
  have hX_ae (i : Fin N) : ∀ᵐ ω ∂P, (X i ω).PosSemidef ∧
    X i ω ≤ m • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    filter_upwards [hM_norm i] with ω hω
    have hro := rankOne_outer_le_norm_sq (M ω i)
    refine ⟨hro.1, hro.2.trans ?_⟩
    have hsq : ‖WithLp.toLp 2 (M ω i)‖ ^ 2 ≤ m := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hω 2
      rwa [Real.sq_sqrt hm_nn] at h
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hsq)
  have hY_herm (i : Fin N) : ∀ᵐ ω ∂P, (Y i ω).IsHermitian :=
    (hX_ae i).mono fun ω hω ↦ hω.1.isHermitian.smul (star_trivial (-θ))
  have hY_lo (i : Fin N) : ∀ᵐ ω ∂P, (-(θ * m)) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ Y i ω := by
    filter_upwards [hX_ae i] with ω hω
    rw [Matrix.le_iff]
    have heq : Y i ω - (-(θ * m)) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        θ • (m • (1 : Matrix (Fin n) (Fin n) ℂ) - X i ω) := by
      simp only [Y, smul_sub, smul_smul, neg_smul, sub_neg_eq_add]; abel
    rw [heq]
    exact (Matrix.le_iff.mp hω.2).smul hθ.le
  have hY_hi (i : Fin N) : ∀ᵐ ω ∂P, Y i ω ≤ (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    filter_upwards [hX_ae i] with ω hω
    rw [Matrix.le_iff]
    have heq : (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Y i ω = θ • X i ω := by
      simp [Y]
    rw [heq]
    exact hω.1.smul hθ.le
  have hmaster := integral_re_trace_exp_sum_le hY_indep hY_meas hY_herm hY_lo hY_hi Finset.univ
    Matrix.isHermitian_zero
  simp only [zero_add] at hmaster
  -- Step 3: Bound each `log 𝔼[exp Y_i] ≤ (-δ / m) • 1`.
  have hlog_le (i : Fin N) :
      cfc Real.log (∫ ω, NormedSpace.exp (Y i ω) ∂P) ≤
        (-(δ / m)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    have hX_int : Integrable (X i) P :=
      integrable_of_ae_mem_posBox (c₁ := 0) (c₂ := m) (hX_meas i).aestronglyMeasurable
        ((hX_ae i).mono fun ω hω ↦ ⟨hω.1.isHermitian, by simpa [Matrix.le_iff] using hω.1, hω.2⟩)
    have hexp_box : ∀ᵐ ω ∂P, NormedSpace.exp (Y i ω) ∈ posBox (Fin n) (Real.exp (-(θ * m))) 1 := by
      filter_upwards [hY_herm i, hY_lo i, hY_hi i] with ω h1 h2 h3
      simpa using exp_mem_posBox h1 h2 h3
    have hexp_int : Integrable (fun ω ↦ NormedSpace.exp (Y i ω)) P :=
      integrable_of_ae_mem_posBox
        (continuous_matrix_exp.measurable.comp (hY_meas i)).aestronglyMeasurable
        hexp_box
    have havg_box := integral_mem_posBox hexp_int hexp_box
    have havg_pd : (∫ ω, NormedSpace.exp (Y i ω) ∂P).PosDef :=
      hermitian_posDef_of_smul_one_le havg_box.1 (Real.exp_pos _) havg_box.2.1
    have hpt_le : ∀ᵐ ω ∂P,
        NormedSpace.exp (Y i ω) ≤ (1 : Matrix (Fin n) (Fin n) ℂ) - (δ / m) • X i ω := by
      filter_upwards [hX_ae i] with ω hω
      have h := exp_neg_smul_le_one_sub hω.1 hm_pos hθ hω.2
      rw [hexp_θm] at h
      have hsub : 1 - (1 - δ) = δ := by ring
      rwa [hsub] at h
    have hsmul_int : Integrable (fun ω ↦ (δ / m) • X i ω) P := hX_int.smul (δ / m)
    have hrhs_int : Integrable (fun ω ↦ (1 : Matrix (Fin n) (Fin n) ℂ) - (δ / m) • X i ω) P :=
      (integrable_const _).sub hsmul_int
    have havg_le : ∫ ω, NormedSpace.exp (Y i ω) ∂P ≤
      (1 - δ / m) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      have hle := integral_le_of_ae_le hexp_int hrhs_int hpt_le
      rw [integral_sub (integrable_const _) hsmul_int, integral_const, probReal_univ,
        one_smul, integral_smul, hM_iso i] at hle
      simpa [sub_smul] using hle
    have hα : 0 < 1 - δ / m := by
      have hm1 : 1 ≤ m := le_trans (by exact_mod_cast hn) hm_ge_n
      have : δ / m < 1 := (div_lt_one hm_pos).mpr (lt_of_lt_of_le hδ1 hm1)
      linarith
    have h1 := cfc_log_le_smul_one_of_le_smul_one havg_pd havg_le
    have h2 : Real.log (1 - δ / m) ≤ -(δ / m) := by
      linarith [Real.log_le_sub_one_of_pos hα]
    exact h1.trans (by
      rw [Matrix.le_iff, ← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr h2))
  have hsum_herm : (∑ i : Fin N, cfc Real.log (∫ ω, NormedSpace.exp (Y i ω) ∂P)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr <|
      Finset.sum_induction _ IsSelfAdjoint (fun _ _ hx hy ↦ hx.add hy) (IsSelfAdjoint.zero _)
        (fun i _ ↦ cfc_predicate Real.log _)
  have hsum_le : ∑ i : Fin N, cfc Real.log (∫ ω, NormedSpace.exp (Y i ω) ∂P) ≤
      (-(N * δ / m)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.le_iff]
    have heq : (-(N * δ / m)) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        ∑ i : Fin N, cfc Real.log (∫ ω, NormedSpace.exp (Y i ω) ∂P) =
        ∑ i : Fin N, ((-(δ / m)) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          cfc Real.log (∫ ω, NormedSpace.exp (Y i ω) ∂P)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 2; ring
    rw [heq]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ hx hy ↦ hx.add hy)
      Matrix.PosSemidef.zero (fun i _ ↦ Matrix.le_iff.mp (hlog_le i))
  have htr_bound : ∫ ω, (NormedSpace.exp (∑ i : Fin N, Y i ω)).trace.re ∂P ≤
      (n : ℝ) * Real.exp (-(N * δ / m)) := by
    refine hmaster.trans ?_
    simpa [Fintype.card_fin] using re_trace_exp_le_of_le_smul_one hsum_herm hsum_le
  -- Step 4: Markov's inequality on `exp(-θ s_min(M)^2) ≤ Re Tr exp(-θ Mᴴ M)`.
  have hsum_eq (ω : Ω) : ∑ i : Fin N, Y i ω = (-θ) • ((M ω)ᴴ * M ω) := by
    simp only [Y, ← Finset.smul_sum]
    congr 1
    ext a b
    simp [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]
  let bad : Set Ω :=
    {ω | (Matrix.toEuclideanLin (M ω)).singularValues (n - 1) < Real.sqrt N - ε * Real.sqrt m}
  have hbad_le : P.real bad ≤ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * ε ^ 2) := by
    -- On `bad`, `s_min(M)^2 < (1 - δ)^2 N ≤ (1 - δ) N`, so `exp(-θ (1 - δ) N) ≤ Re Tr exp(-θ Mᴴ
    -- M)`.
    have hpt_markov : ∀ ω ∈ bad,
        Real.exp (-(θ * (1 - δ) * N)) ≤ (NormedSpace.exp (∑ i : Fin N, Y i ω)).trace.re := by
      intro ω hω
      rw [hsum_eq ω]
      have hG := Matrix.isHermitian_conjTranspose_mul_self (M ω)
      have hnegG : ((-θ) • ((M ω)ᴴ * M ω)).IsHermitian :=
        hG.smul (star_trivial (-θ))
      have htr : (NormedSpace.exp ((-θ) • ((M ω)ᴴ * M ω))).trace.re =
          ∑ j : Fin n, Real.exp (-(θ * hG.eigenvalues j)) := by
        have hcomp : NormedSpace.exp ((-θ) • ((M ω)ᴴ * M ω)) =
            cfc (fun x : ℝ ↦ Real.exp (-(θ * x))) ((M ω)ᴴ * M ω) := by
          rw [exp_hermitian_eq_cfc hnegG]
          have hsmul : (-θ) • ((M ω)ᴴ * M ω) = cfc (fun x : ℝ ↦ (-θ) * x) ((M ω)ᴴ * M ω) := by
            rw [cfc_const_mul (-θ) (fun x : ℝ ↦ x) _, cfc_id' ℝ _]
          rw [hsmul, ← cfc_comp' Real.exp (fun x : ℝ ↦ (-θ) * x) _
            (by fun_prop) (by fun_prop) hG.isSelfAdjoint]
          exact cfc_congr fun x _ ↦ by ring_nf
        rw [hcomp, re_trace_cfc_eq_sum hG]
      rw [htr]
      -- Pick the index `j₀` achieving `s_min(M)^2` (actually ANY `j` has `hG.eigenvalues j ≥
      -- s_min^2`,
      -- wait: we need the MINIMUM eigenvalue `λ_min(Mᴴ M) = s_min(M)^2`, so ONE term has
      -- `hG.eigenvalues j₀ = s_min(M)^2`!).
      have hex_min : ∃ j₀ : Fin n, hG.eigenvalues j₀ =
          ((Matrix.toEuclideanLin (M ω)).singularValues (n - 1)) ^ 2 := by
        -- `s_{n-1}(M)^2` is an eigenvalue of `Mᴴ * M`!
        have hlt : n - 1 < Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) := by
          rw [finrank_euclideanSpace_fin]; omega
        have hev :=
          (Matrix.toEuclideanLin (M ω)).hasEigenvalue_adjoint_comp_self_sq_singularValues hlt
        have hsymm :
            (LinearMap.adjoint (Matrix.toEuclideanLin (M ω)) ∘ₗ Matrix.toEuclideanLin (M ω)) =
            Matrix.toEuclideanLin ((M ω)ᴴ * M ω) := by
          ext v k
          rw [LinearMap.comp_apply, (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (M ω)).symm]
          simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hsymm] at hev
        have hne_bot := Module.End.hasEigenvalue_iff.mp hev
        rw [Submodule.ne_bot_iff] at hne_bot
        obtain ⟨v, hv_mem, hv_ne⟩ := hne_bot
        rw [Module.End.mem_eigenspace_iff] at hv_mem
        by_contra hnone
        push Not at hnone
        have horth (j : Fin n) : ⟪hG.eigenvectorBasis j, v⟫_ℂ = 0 := by
          have hne : (hG.eigenvalues j : ℂ) ≠
              (((Matrix.toEuclideanLin (M ω)).singularValues (n - 1) ^ 2 : ℝ) : ℂ) := by
            exact_mod_cast hnone j
          have h1 : ⟪Matrix.toEuclideanLin ((M ω)ᴴ * M ω) (hG.eigenvectorBasis j), v⟫_ℂ =
              ⟪hG.eigenvectorBasis j, Matrix.toEuclideanLin ((M ω)ᴴ * M ω) v⟫_ℂ := by
            rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              hG.eq]
          have hTj : Matrix.toEuclideanLin ((M ω)ᴴ * M ω) (hG.eigenvectorBasis j) =
              (hG.eigenvalues j : ℂ) • hG.eigenvectorBasis j := by
            ext k; simpa [Matrix.toLpLin_apply] using congr_fun (hG.mulVec_eigenvectorBasis j) k
          rw [hTj, hv_mem, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
          have hdiff : ((hG.eigenvalues j : ℂ) -
              (((Matrix.toEuclideanLin (M ω)).singularValues (n - 1) ^ 2 : ℝ) : ℂ)) *
              ⟪hG.eigenvectorBasis j, v⟫_ℂ = 0 := by
            rw [Complex.ofReal_pow]; linear_combination h1
          exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
        have hv0 : v = 0 := by
          rw [(hG.eigenvectorBasis.sum_repr' v).symm]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [horth j, zero_smul]
        exact hv_ne hv0
      obtain ⟨j₀, hj₀⟩ := hex_min
      have hsq_lt : hG.eigenvalues j₀ ≤ (1 - δ) * N := by
        rw [hj₀]
        have hs0 := (Matrix.toEuclideanLin (M ω)).singularValues_nonneg (n - 1)
        have hdiff : Real.sqrt N - ε * Real.sqrt m = (1 - δ) * Real.sqrt N := by
          dsimp [δ]; field_simp [(Real.sqrt_pos.mpr hN_real).ne']
        change (Matrix.toEuclideanLin (M ω)).singularValues (n - 1) <
          Real.sqrt N - ε * Real.sqrt m at hω
        rw [hdiff] at hω
        have hsq := pow_le_pow_left₀ hs0 hω.le 2
        rw [mul_pow, Real.sq_sqrt hN_real.le] at hsq
        have hsq_le : (1 - δ) ^ 2 ≤ 1 - δ := by nlinarith
        exact hsq.trans (mul_le_mul_of_nonneg_right hsq_le hN_real.le)
      have hsingle : Real.exp (-(θ * (1 - δ) * N)) ≤ Real.exp (-(θ * hG.eigenvalues j₀)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith
      exact hsingle.trans (Finset.single_le_sum
        (f := fun j ↦ Real.exp (-(θ * hG.eigenvalues j)))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))
    -- Integrate the pointwise Markov inequality over `P`.
    have hint_lhs : Integrable (fun ω ↦ (NormedSpace.exp (∑ i : Fin N, Y i ω)).trace.re) P := by
      have hm : Measurable fun ω ↦ (NormedSpace.exp (∑ i : Fin N, Y i ω)).trace.re :=
        Complex.continuous_re.measurable.comp <| continuous_matrix_trace.measurable.comp <|
          continuous_matrix_exp.measurable.comp <|
            Finset.measurable_sum Finset.univ fun i _ ↦ hY_meas i
      have hbox : ∀ᵐ ω ∂P, (∑ i : Fin N, Y i ω) ∈ posBox (Fin n) (-(N * θ * m)) 0 := by
        have hall_h : ∀ᵐ ω ∂P, ∀ i : Fin N, (Y i ω).IsHermitian :=
          ae_all_iff.mpr hY_herm
        have hall_lo : ∀ᵐ ω ∂P, ∀ i : Fin N, (-(θ * m)) • (1 : Matrix (Fin n) (Fin n) ℂ) ≤ Y i ω :=
          ae_all_iff.mpr hY_lo
        have hall_hi : ∀ᵐ ω ∂P, ∀ i : Fin N, Y i ω ≤ (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
          ae_all_iff.mpr hY_hi
        filter_upwards [hall_h, hall_lo, hall_hi] with ω hh hlo hhi
        refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr <|
          Finset.sum_induction _ IsSelfAdjoint (fun _ _ hx hy ↦ hx.add hy) (IsSelfAdjoint.zero _)
            (fun i _ ↦ Matrix.isHermitian_iff_isSelfAdjoint.mp (hh i)), ?_, ?_⟩
        · rw [Matrix.le_iff]
          have heq : ∑ i : Fin N, Y i ω - (-(N * θ * m)) • (1 : Matrix (Fin n) (Fin n) ℂ) =
              ∑ i : Fin N, (Y i ω - (-(θ * m)) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
            congr 2; ring
          rw [heq]
          exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ hx hy ↦ hx.add hy)
            Matrix.PosSemidef.zero (fun i _ ↦ Matrix.le_iff.mp (hlo i))
        · rw [Matrix.le_iff]
          have heq : (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ i : Fin N, Y i ω =
              ∑ i : Fin N, ((0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Y i ω) := by
            simp
          rw [heq]
          exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ hx hy ↦ hx.add hy)
            Matrix.PosSemidef.zero (fun i _ ↦ Matrix.le_iff.mp (hhi i))
      have hcont : Continuous fun Z : Matrix (Fin n) (Fin n) ℂ ↦ (NormedSpace.exp Z).trace.re :=
        Complex.continuous_re.comp (continuous_matrix_trace.comp continuous_matrix_exp)
      obtain ⟨R, hR⟩ := ((isCompact_posBox (n :=
        Fin n) (-(N * θ * m)) 0).image hcont).isBounded.subset_closedBall 0
      refine Integrable.of_bound hm.aestronglyMeasurable R (hbox.mono fun ω hω ↦ ?_)
      have hm' := hR ⟨_, hω, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right] at hm'
    have hnonneg : ∀ ω, 0 ≤ (NormedSpace.exp (∑ i : Fin N, Y i ω)).trace.re := fun ω ↦ by
      rw [hsum_eq ω]
      have hG := (Matrix.isHermitian_conjTranspose_mul_self (M ω)).smul (star_trivial (-θ))
      -- `exp_hermitian_eq_cfc` gives sum of positive exponentials.
      rw [exp_hermitian_eq_cfc hG, re_trace_cfc_eq_sum hG]
      exact Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le
    have hmarkov : Real.exp (-(θ * (1 - δ) * N)) * P.real bad ≤
        ∫ ω, (NormedSpace.exp (∑ i : Fin N, Y i ω)).trace.re ∂P := by
      have hset : P.real bad ≤
          (∫ ω, (NormedSpace.exp (∑ i : Fin N, Y i ω)).trace.re ∂P) /
            Real.exp (-(θ * (1 - δ) * N)) := by
        have hsub : bad ⊆ {ω | Real.exp (-(θ * (1 - δ) * N)) ≤
            (NormedSpace.exp (∑ i : Fin N, Y i ω)).trace.re} := hpt_markov
        refine (measureReal_mono hsub).trans ?_
        have hmk := mul_meas_ge_le_integral_of_nonneg (.of_forall hnonneg) hint_lhs
          (Real.exp (-(θ * (1 - δ) * N)))
        rw [le_div_iff₀' (Real.exp_pos _)]
        exact hmk
      rwa [le_div_iff₀' (Real.exp_pos _)] at hset
    have hbound1 : P.real bad ≤
        (n : ℝ) * Real.exp (θ * (1 - δ) * N - N * δ / m) := by
      have h1 : P.real bad ≤
          ((n : ℝ) * Real.exp (-(N * δ / m))) / Real.exp (-(θ * (1 - δ) * N)) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans htr_bound)
      calc
        P.real bad ≤ ((n : ℝ) * Real.exp (-(N * δ / m))) / Real.exp (-(θ * (1 - δ) * N)) := h1
        _ = (n : ℝ) * Real.exp (θ * (1 - δ) * N - N * δ / m) := by
            rw [mul_div_assoc, ← Real.exp_sub]
            congr 2; ring
    refine hbound1.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    have hexp_eq : θ * (1 - δ) * N - N * δ / m =
        (N / m) * (-(1 - δ) * Real.log (1 - δ) - δ) := by
      dsimp [θ]; field_simp [hm_pos.ne']
    rw [hexp_eq]
    have hsc := scalar_chernoff_exponent hδ0.le hδ1
    calc
      (N / m) * (-(1 - δ) * Real.log (1 - δ) - δ)
        ≤ (N / m) * (-(δ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hsc (div_nonneg hN_real.le hm_pos.le)
      _ = -(1 / 2 : ℝ) * ε ^ 2 := by
          dsimp [δ]
          rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hN_real.le]
          field_simp [hm_pos.ne', hN_real.ne']
  -- Step 5: Convert failure bound `P.real bad ≤ n exp(-ε²/2)` to success bound.
  have hcompl : {ω | Real.sqrt N - ε * Real.sqrt m ≤
      (Matrix.toEuclideanLin (M ω)).singularValues (n - 1)} = badᶜ := by
    ext ω; simp [bad]
  have hbad_meas : MeasurableSet bad := by
    have hM_all : Measurable M :=
      Matrix.measurable_iff.mpr fun i j ↦ (measurable_pi_apply j).comp (hM_meas i)
    have hcont_sv : Continuous fun A : Matrix (Fin N) (Fin n) ℂ ↦
        (Matrix.toEuclideanLin A).singularValues (n - 1) := by
      rw [Metric.continuous_iff]
      intro A δ hδ
      refine ⟨δ, hδ, fun B hB ↦ ?_⟩
      rw [Real.dist_eq]
      have hlip := LinearMap.abs_singularValues_sub_singularValues_le
        (Matrix.toEuclideanLin B) (Matrix.toEuclideanLin A) (n - 1)
      have hsub : Matrix.toEuclideanLin B - Matrix.toEuclideanLin A =
          Matrix.toEuclideanLin (B - A) := (map_sub Matrix.toEuclideanLin B A).symm
      rw [hsub] at hlip
      have hnorm : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B - A))‖ =
          ‖B - A‖ := by
        rw [Matrix.l2_opNorm_def]; rfl
      rw [hnorm, ← dist_eq_norm] at hlip
      exact hlip.trans_lt hB
    exact measurableSet_lt (hcont_sv.measurable.comp hM_all) measurable_const
  rw [hcompl, probReal_compl_eq_one_sub hbad_meas]
  have htwo : (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * ε ^ 2) ≤
      2 * (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * ε ^ 2) := by
    have : 0 ≤ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * ε ^ 2) := by positivity
    linarith
  linarith

/-- **Theorem (`thm:singularv`, `main.tex:402-408`)** — existential constant form
(Vershynin Theorem 5.41 / Tropp Theorem 1.6.2). -/
theorem vershynin_minSingularValue_tail :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {N n : ℕ}, 1 ≤ n → ∀ {m : ℝ}, 0 ≤ m →
        ∀ {M : Ω → Matrix (Fin N) (Fin n) ℂ},
          (∀ i : Fin N, Measurable (fun ω ↦ M ω i)) →
          iIndepFun (fun i ω ↦ M ω i) P →
          (∀ i : Fin N, ∫ ω, Matrix.vecMulVec (star (M ω i)) (M ω i) ∂P = 1) →
          (∀ i : Fin N, ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (M ω i)‖ ≤ Real.sqrt m) →
          ∀ {ε : ℝ}, 0 ≤ ε →
            1 - 2 * (n : ℝ) * Real.exp (-c * ε ^ 2) ≤
              P.real {ω | Real.sqrt N - ε * Real.sqrt m ≤
                (Matrix.toEuclideanLin (M ω)).singularValues (n - 1)} := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro Ω _ P _ N n hn m hm M hmeas hindep hiso hnorm ε hε
  simpa [neg_mul] using
    vershynin_minSingularValue_tail_explicit hn hm hmeas hindep hiso hnorm hε

/-- **Corollary (`coro:isotropic`, `main.tex:412-420`) — explicit threshold**:
If `v_1, ..., v_N ∈ ℂ^n` (`n ≥ 1`) are independent isotropic random vectors with
`‖v_i‖₂ ≤ √μ` a.s., and `N > 2 μ ln(2 n / η)` (`0 < η ≤ 1`), then
`dim span {v_1, ..., v_N} = n` with probability at least `1 - η`. -/
theorem isotropic_sample_full_rank
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N n : ℕ} (hn : 1 ≤ n) {μ η : ℝ} (hμ : 0 ≤ μ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {v : Fin N → Ω → EuclideanSpace ℂ (Fin n)}
    (hv_meas : ∀ i : Fin N, Measurable (v i))
    (hv_indep : iIndepFun v P)
    (hv_iso : ∀ i : Fin N,
      ∫ ω, Matrix.vecMulVec (v i ω).ofLp (star (v i ω).ofLp) ∂P = 1)
    (hv_norm : ∀ i : Fin N, ∀ᵐ ω ∂P, ‖v i ω‖ ≤ Real.sqrt μ)
    (hN : 2 * μ * Real.log (2 * (n : ℝ) / η) < (N : ℝ)) :
    1 - η ≤
      P.real {ω | Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin N ↦ v i ω)) = n} := by
  let M : Ω → Matrix (Fin N) (Fin n) ℂ := fun ω ↦ Matrix.of fun i a ↦ star ((v i ω).ofLp a)
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → Fin n → ℂ) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurable
  have hM_meas (i : Fin N) : Measurable (fun ω ↦ M ω i) := by
    refine measurable_pi_iff.mpr fun a ↦ ?_
    exact continuous_star.measurable.comp
      ((measurable_pi_apply a).comp (hofLp_meas.comp (hv_meas i)))
  have hM_indep : iIndepFun (fun i ω ↦ M ω i) P := by
    refine hv_indep.comp (fun _ x a ↦ star (x.ofLp a)) (fun _ ↦ ?_)
    refine measurable_pi_iff.mpr fun a ↦ continuous_star.measurable.comp
      ((measurable_pi_apply a).comp hofLp_meas)
  have hM_iso (i : Fin N) : ∫ ω, Matrix.vecMulVec (star (M ω i)) (M ω i) ∂P = 1 := by
    convert hv_iso i using 2
    ext ω a b
    simp [M, Matrix.vecMulVec_apply]
  have hM_norm (i : Fin N) : ∀ᵐ ω ∂P, ‖WithLp.toLp 2 (M ω i)‖ ≤ Real.sqrt μ := by
    filter_upwards [hv_norm i] with ω hω
    have hnorm_eq : ‖WithLp.toLp 2 (M ω i)‖ = ‖v i ω‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp [M]
    rwa [hnorm_eq]
  have hratio : 1 < 2 * (n : ℝ) / η := by
    rw [one_lt_div hη0]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) / η) := Real.log_pos hratio
  set ε := Real.sqrt (2 * Real.log (2 * (n : ℝ) / η))
  have hε : 0 ≤ ε := Real.sqrt_nonneg _
  have htail := vershynin_minSingularValue_tail_explicit hn hμ hM_meas hM_indep hM_iso hM_norm hε
  have hprob_eq : 2 * (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * ε ^ 2) = η := by
    have hsq : ε ^ 2 = 2 * Real.log (2 * (n : ℝ) / η) := Real.sq_sqrt (by positivity)
    rw [hsq]
    have harg : -(1 / 2 : ℝ) * (2 * Real.log (2 * (n : ℝ) / η)) = -Real.log (2 * (n : ℝ) / η) := by
      ring
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hn_ne, hη0.ne']
  rw [hprob_eq] at htail
  have hpos_rhs : 0 < Real.sqrt N - ε * Real.sqrt μ := by
    rw [sub_pos]
    have hsq : (ε * Real.sqrt μ) ^ 2 < (Real.sqrt N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hμ, Real.sq_sqrt (Nat.cast_nonneg N)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg N) hsq
  refine htail.trans (measureReal_mono fun ω hω ↦ ?_)
  have hsv_pos : 0 < (Matrix.toEuclideanLin (M ω)).singularValues (n - 1) :=
    lt_of_lt_of_le hpos_rhs hω
  have hinj : Function.Injective (Matrix.toEuclideanLin (M ω)) := by
    rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos]
    intro i hi
    rw [finrank_euclideanSpace_fin] at hi
    exact lt_of_lt_of_le hsv_pos
      ((Matrix.toEuclideanLin (M ω)).singularValues_antitone (by omega : i ≤ n - 1))
  -- Injectivity of `M ω` implies `range ((M ω)ᴴ)` has dimension `n`, and its columns are `v i ω`!
  have hfin_adj : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (M ω)ᴴ)) = n := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.finrank_range_adjoint,
      LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hrange : LinearMap.range (Matrix.toEuclideanLin (M ω)ᴴ) =
      Submodule.span ℂ (Set.range fun i : Fin N ↦ v i ω) := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hcomb : Matrix.toEuclideanLin (M ω)ᴴ w = ∑ i : Fin N, w.ofLp i • v i ω := by
        ext a
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, M,
          Finset.sum_apply, mul_comm]
      rw [hcomb]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨EuclideanSpace.single i 1, ?_⟩
      ext a
      simp [Matrix.toLpLin_apply, Matrix.conjTranspose_apply, M]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin N ↦ v i ω)) = n
  rw [← hrange, hfin_adj]

/-- **Corollary (`coro:isotropic`, `main.tex:412-420`)** for `n ≥ 2` with the exact `O(μ ln(n/η))`
sample complexity threshold `N > 4 μ ln(n / η)`. -/
theorem isotropic_sample_full_rank_of_two_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N n : ℕ} (hn : 2 ≤ n) {μ η : ℝ} (hμ : 0 ≤ μ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {v : Fin N → Ω → EuclideanSpace ℂ (Fin n)}
    (hv_meas : ∀ i : Fin N, Measurable (v i))
    (hv_indep : iIndepFun v P)
    (hv_iso : ∀ i : Fin N,
      ∫ ω, Matrix.vecMulVec (v i ω).ofLp (star (v i ω).ofLp) ∂P = 1)
    (hv_norm : ∀ i : Fin N, ∀ᵐ ω ∂P, ‖v i ω‖ ≤ Real.sqrt μ)
    (hN : 4 * μ * Real.log ((n : ℝ) / η) < (N : ℝ)) :
    1 - η ≤
      P.real {ω | Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin N ↦ v i ω)) = n} := by
  have hn1 : 1 ≤ n := by omega
  have h2le : (2 : ℝ) ≤ (n : ℝ) / η := by
    rw [le_div_iff₀ hη0]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hlog_le : Real.log (2 * (n : ℝ) / η) ≤ 2 * Real.log ((n : ℝ) / η) := by
    rw [mul_div_assoc, Real.log_mul two_ne_zero (div_pos (by positivity) hη0).ne']
    have h2 : Real.log 2 ≤ Real.log ((n : ℝ) / η) := Real.log_le_log two_pos h2le
    linarith
  have hN' : 2 * μ * Real.log (2 * (n : ℝ) / η) < (N : ℝ) := by
    have : 2 * μ * Real.log (2 * (n : ℝ) / η) ≤ 4 * μ * Real.log ((n : ℝ) / η) := by
      nlinarith
    linarith
  exact isotropic_sample_full_rank hn1 hμ hη0 hη1 hv_meas hv_indep hv_iso hv_norm hN'


end Papers.arxiv_2601_11040
