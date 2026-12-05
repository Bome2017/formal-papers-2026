module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.ScalarMulOperators
public import Papers.arxiv_2609_23098.HilbertSchmidtMatrices

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# Lifted `L²(π; S₂^d)` Markov Operator, Spectral Gap Preservation, and León–Perron Factorization

Formalization of the Section 3 lifted Hilbert space `L²(π; S₂^d)`, constant projection `Π`,
lifted Markov transition operator `P̃`, exact spectral gap preservation `‖P̃ - Π‖ = ‖P - Π‖`,
and León–Perron contraction factorization `P̃ = Q_λ^{1/2} K Q_λ^{1/2}` (`‖K‖ = 1`) from Oleksii
Kachaiev, *"A short operator proof of Hoeffding inequalities for Markov chains"*
(`arXiv:2609.23098v1`).

## Main declarations

* `LiftedL2`: the Bochner Hilbert space `Lp (HSMatrix d) 2 π`.
* `liftedConstId`, `liftedEmbed`, `liftedConstProj`: the constant identity matrix function `𝐈`,
  constant embedding `J : HSMatrix d →L[ℂ] LiftedL2 d π`, and orthogonal projection `Π = J J†`.
* `liftedMarkovOp`: the lifted Markov transition operator `(P̃ G)(x) = ∫ x', G x' ∂P x` on
  `LiftedL2 d π`.
* `norm_liftedMarkovOp_sub_liftedConstProj_eq`: exact spectral gap preservation
  `‖P̃ - Π‖ = ‖P - Π‖` for nonempty `d`.
* `liftedLeonPerronOp`, `liftedLeonPerronSqrt`, `liftedContractionFactorOp`: the lifted
  León–Perron operator `Q_λ = Π + λ (I - Π)`, its positive square root `Q_λ^{1/2}`, and the
  contraction factor `K` satisfying `‖K‖ = 1` and `P̃ = Q_λ^{1/2} K Q_λ^{1/2}`.

## Source correspondence

* Section 3, Notation & Setup (`main.tex`, lines 620–646):
  `LiftedL2`, `liftedConstId`, `liftedEmbed`, `liftedConstProj`, `liftedMarkovOp`,
  `norm_liftedMarkovOp_sub_liftedConstProj_eq`, `liftedLeonPerronOp`, `liftedLeonPerronSqrt`,
  `liftedContractionFactorOp`, `norm_liftedContractionFactorOp_le_one`,
  `norm_liftedContractionFactorOp_eq_one`,
  `liftedMarkovOp_eq_leonPerronSqrt_mul_contractionFactorOp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct

section LiftedOperators

/-- Local rational normed-algebra structure on complex continuous endomorphisms. -/
local instance instNormedAlgebraRatCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The lifted Bochner Hilbert space `L²(π; S₂^d)` of square-integrable Hilbert–Schmidt
matrix-valued functions. -/
abbrev LiftedL2 (d : Type*) [Fintype d] (π : Measure 𝒳) : Type _ :=
  Lp (HSMatrix d) 2 π

/-- The constant identity matrix function `𝐈(x) = I_d` in `LiftedL2 d π`. -/
def liftedConstId (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] : LiftedL2 d π :=
  (memLp_const (1 : HSMatrix d)).toLp (fun _ ↦ (1 : HSMatrix d))

/-- Definition lemma for `liftedConstId`. -/
theorem liftedConstId_def (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] :
    liftedConstId d π = (memLp_const (1 : HSMatrix d)).toLp (fun _ ↦ (1 : HSMatrix d)) :=
  (rfl)

/-- `liftedConstId d π` is `π`-almost everywhere equal to `(1 : HSMatrix d)`. -/
theorem liftedConstId_ae_eq (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] :
    (liftedConstId d π : 𝒳 → HSMatrix d) =ᵐ[π] fun _ ↦ (1 : HSMatrix d) :=
  (memLp_const (1 : HSMatrix d)).coeFn_toLp

/-- Squared `L²(π; S₂^d)` norm of `liftedConstId d π` equals `Fintype.card d`. -/
@[simp]
theorem norm_liftedConstId_sq (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] : ‖liftedConstId d π‖ ^ 2 = Fintype.card d := by
  rw [liftedConstId_def, Lp.norm_toLp,
    eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero π)]; simp

/-- Inner product with `liftedConstId d π` on the left reduces to the `π`-integral. -/
theorem inner_liftedConstId_eq_integral (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (G : LiftedL2 d π) :
    inner ℂ (liftedConstId d π) G = inner ℂ (1 : HSMatrix d) (∫ x, G x ∂π) := by
  rw [L2.inner_def, ← integral_inner ((Lp.memLp G).integrable one_le_two) (1 : HSMatrix d)]
  exact integral_congr_ae (by filter_upwards [liftedConstId_ae_eq d π] with x hx; simp [hx])

/-- Constant-function embedding `J : HSMatrix d →L[ℂ] LiftedL2 d π`, `(J Z)(x) = Z`. -/
def liftedEmbed (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] : HSMatrix d →L[ℂ] LiftedL2 d π :=
  LinearMap.mkContinuous
    { toFun := fun Z ↦ (memLp_const Z).toLp (fun _ ↦ Z)
      map_add' := fun Z₁ Z₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_const (Z₁ + Z₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_const Z₁).toLp (fun _ ↦ Z₁))
            ((memLp_const Z₂).toLp (fun _ ↦ Z₂)),
          (memLp_const Z₁).coeFn_toLp, (memLp_const Z₂).coeFn_toLp] with x h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
      map_smul' := fun c Z ↦ by
        apply Lp.ext
        filter_upwards [(memLp_const (c • Z)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_const Z).toLp (fun _ ↦ Z)),
          (memLp_const Z).coeFn_toLp] with x hc hsmul hZ
        simp only [RingHom.id_apply] at hc ⊢; rw [hc, hsmul, Pi.smul_apply, hZ] }
    1 fun Z ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
        eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero π)]; simp

/-- Definition lemma for `liftedEmbed`. -/
theorem liftedEmbed_def (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (Z : HSMatrix d) :
    liftedEmbed d π Z = (memLp_const Z).toLp (fun _ ↦ Z) :=
  (rfl)

/-- `liftedEmbed d π Z` is `π`-almost everywhere equal to `Z`. -/
theorem liftedEmbed_ae_eq (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (Z : HSMatrix d) :
    (liftedEmbed d π Z : 𝒳 → HSMatrix d) =ᵐ[π] fun _ ↦ Z :=
  (memLp_const Z).coeFn_toLp

/-- `liftedEmbed d π` is an isometry: `‖J Z‖ = ‖Z‖`. -/
@[simp]
theorem norm_liftedEmbed (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (Z : HSMatrix d) : ‖liftedEmbed d π Z‖ = ‖Z‖ := by
  rw [liftedEmbed_def, Lp.norm_toLp,
    eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero π)]; simp

/-- Embedding `1 : HSMatrix d` gives `liftedConstId d π`. -/
@[simp]
theorem liftedEmbed_one (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] : liftedEmbed d π 1 = liftedConstId d π := by
  apply Lp.ext
  filter_upwards [liftedEmbed_ae_eq d π 1, liftedConstId_ae_eq d π] with x h1 h2; rw [h1, h2]

/-- The adjoint `J† : LiftedL2 d π →L[ℂ] HSMatrix d` computes the Bochner `π`-expectation:
`J† G = ∫ x, G x ∂π`. -/
@[simp]
theorem liftedEmbed_adjoint (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (G : LiftedL2 d π) :
    ContinuousLinearMap.adjoint (liftedEmbed d π) G = ∫ x, G x ∂π := by
  refine ext_inner_left ℂ fun Z ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def,
    ← integral_inner ((Lp.memLp G).integrable one_le_two) Z]
  exact integral_congr_ae (by filter_upwards [liftedEmbed_ae_eq d π Z] with x hx; simp [hx])

/-- Orthogonal projection `Π = J J†` onto constant `HSMatrix d`-valued functions in
`LiftedL2 d π`. -/
def liftedConstProj (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] : LiftedL2 d π →L[ℂ] LiftedL2 d π :=
  liftedEmbed d π ∘L ContinuousLinearMap.adjoint (liftedEmbed d π)

/-- Definition lemma for `liftedConstProj`. -/
theorem liftedConstProj_def (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] :
    liftedConstProj d π = liftedEmbed d π ∘L ContinuousLinearMap.adjoint (liftedEmbed d π) :=
  (rfl)

/-- Pointwise action of `liftedConstProj d π`: `(Π G)(x) = ∫ x', G x' ∂π`. -/
@[simp]
theorem liftedConstProj_apply (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (G : LiftedL2 d π) :
    liftedConstProj d π G = liftedEmbed d π (∫ x, G x ∂π) := by
  rw [liftedConstProj_def, ContinuousLinearMap.comp_apply, liftedEmbed_adjoint]

/-- `liftedConstProj d π` fixes constant embeddings `liftedEmbed d π Z`. -/
theorem liftedConstProj_liftedEmbed (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (Z : HSMatrix d) :
    liftedConstProj d π (liftedEmbed d π Z) = liftedEmbed d π Z := by
  rw [liftedConstProj_apply, integral_congr_ae (liftedEmbed_ae_eq d π Z), integral_const,
    probReal_univ, one_smul]

/-- `liftedConstProj d π` fixes `liftedConstId d π`. -/
theorem liftedConstProj_liftedConstId (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] :
    liftedConstProj d π (liftedConstId d π) = liftedConstId d π := by
  rw [← liftedEmbed_one, liftedConstProj_liftedEmbed]

/-- `liftedConstProj d π` is self-adjoint on `LiftedL2 d π`. -/
theorem isSelfAdjoint_liftedConstProj (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] : IsSelfAdjoint (liftedConstProj d π) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', liftedConstProj_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- `liftedConstProj d π` is idempotent: `Π * Π = Π`. -/
@[simp]
theorem liftedConstProj_mul_liftedConstProj (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] :
    liftedConstProj d π * liftedConstProj d π = liftedConstProj d π := by
  ext G : 1; change liftedConstProj d π (liftedConstProj d π G) = liftedConstProj d π G
  rw [liftedConstProj_apply (G := G), liftedConstProj_liftedEmbed]

/-- The operator norm of `liftedConstProj d π` is at most `1`. -/
theorem norm_liftedConstProj_le_one (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] : ‖liftedConstProj d π‖ ≤ 1 := by
  have hJ : ‖liftedEmbed d π‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Z ↦ by rw [norm_liftedEmbed, one_mul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul hJ hJ (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma inner_liftedConstProj_sub (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (G : LiftedL2 d π) :
    inner ℂ (liftedConstProj d π G) ((1 - liftedConstProj d π) G) = 0 := by
  have h1 :
      ContinuousLinearMap.adjoint (liftedConstProj d π) ((1 - liftedConstProj d π) G) = 0 := by
    rw [(isSelfAdjoint_liftedConstProj d π).adjoint_eq]
    change (liftedConstProj d π * (1 - liftedConstProj d π)) G = 0
    rw [mul_sub, mul_one, liftedConstProj_mul_liftedConstProj, sub_self, zero_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, h1, inner_zero_right]

private lemma norm_liftedConstProj_add_of_orth (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] {T : LiftedL2 d π →L[ℂ] LiftedL2 d π}
    (hLT : liftedConstProj d π * T = 0) (hRT : T * liftedConstProj d π = 0) :
    ‖liftedConstProj d π + T‖ ≤ max 1 ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left 1 ‖T‖)) fun G ↦ ?_
  set u := liftedConstProj d π G; set v := (1 - liftedConstProj d π) G
  have huv : u + v = G := by simp [u, v]
  have hpyth_G : ‖G‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) u v
    rw [huv, RCLike.re_to_complex, inner_liftedConstProj_sub, Complex.zero_re] at this; linarith
  have hTv : T G = T v := by
    have hTu : T u = 0 := by change (T * liftedConstProj d π) G = 0; rw [hRT, zero_apply]
    rw [← huv, map_add, hTu, zero_add]
  have horth_out : (inner ℂ u (T v)).re = 0 := by
    have hadj : ContinuousLinearMap.adjoint (liftedConstProj d π) (T v) = 0 := by
      rw [(isSelfAdjoint_liftedConstProj d π).adjoint_eq]
      change (liftedConstProj d π * T) v = 0; rw [hLT, zero_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right, Complex.zero_re]
  have hpyth_out : ‖(liftedConstProj d π + T) G‖ ^ 2 = ‖u‖ ^ 2 + ‖T v‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) u (T v)
    rw [← show (liftedConstProj d π + T) G = u + T v by rw [add_apply, hTv],
      RCLike.re_to_complex, horth_out] at this; linarith
  set M := max 1 ‖T‖
  have hTv_le : ‖T v‖ ≤ M * ‖v‖ :=
    (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_max_right 1 ‖T‖) (norm_nonneg v))
  have hsq : ‖(liftedConstProj d π + T) G‖ ^ 2 ≤ (M * ‖G‖) ^ 2 := by
    calc
      ‖(liftedConstProj d π + T) G‖ ^ 2 = ‖u‖ ^ 2 + ‖T v‖ ^ 2 := hpyth_out
      _ ≤ (M * ‖u‖) ^ 2 + (M * ‖v‖) ^ 2 := by
        gcongr; nlinarith [le_max_left 1 ‖T‖, norm_nonneg u]
      _ = (M * ‖G‖) ^ 2 := by rw [mul_pow M ‖G‖, hpyth_G]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-! ### Lifted Markov operator and spectral gap preservation -/

private def liftedMarkovFun {d : Type*} [Fintype d]
    (P : Kernel 𝒳 𝒳) (G : 𝒳 → HSMatrix d) (x : 𝒳) : HSMatrix d :=
  ∫ x', G x' ∂P x

private lemma integrable_comp_of_inv {P : Kernel 𝒳 𝒳} {π : Measure 𝒳}
    (hπ : P.Invariant π) {E : Type*} [NormedAddCommGroup E] {g : 𝒳 → E}
    (hg : Integrable g π) : Integrable g (P ∘ₘ π) := by
  have hdef : P ∘ₘ π = π := hπ.def; rwa [hdef]

private lemma integral_kernel_bochner_eq {P : Kernel 𝒳 𝒳} {π : Measure 𝒳} (hπ : P.Invariant π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : 𝒳 → E} (hg : Integrable g π) :
    ∫ x, ∫ x', g x' ∂P x ∂π = ∫ x, g x ∂π := by
  have hcomp : ∫ x', g x' ∂(P ∘ₘ π) = ∫ x, ∫ x', g x' ∂P x ∂π := by
    rw [Measure.comp_eq_comp_const_apply]
    have hg'' : Integrable g ((P ∘ₖ Kernel.const Unit π) ()) := by
      simpa [Kernel.comp_apply] using integrable_comp_of_inv hπ hg
    simpa [Kernel.const_apply] using ProbabilityTheory.Kernel.integral_comp hg''
  rw [← hcomp]; have hdef : P ∘ₘ π = π := hπ.def; rw [hdef]

private lemma sq_integral_le_integral_sq' {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {g : 𝒳 → ℝ} (hg : MemLp g 2 μ) : (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set c := ∫ x, g x ∂μ
  have hnonneg : 0 ≤ ∫ x, (g x ^ 2 - 2 * c * g x + c ^ 2) ∂μ :=
    integral_nonneg fun x ↦ by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (g x - c)]
  have h1 := integral_sub hg.integrable_sq ((hg.integrable one_le_two).const_mul (2 * c))
  have h2 := integral_add (hg.integrable_sq.sub ((hg.integrable one_le_two).const_mul (2 * c)))
    (integrable_const (c ^ 2))
  simp only [Pi.sub_apply, integral_const_mul, integral_const, probReal_univ, one_smul] at h1 h2
  dsimp [c] at hnonneg; linarith

private lemma norm_sq_Lp_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Measure 𝒳) (f : Lp E 2 π) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂π := by
  rw [← RCLike.ofReal_inj (K := ℂ)]; push_cast
  rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]; norm_cast

private lemma memLp_liftedMarkovFun_and_norm_le {d : Type*} [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] {π : Measure 𝒳} (hπ : P.Invariant π) (G : LiftedL2 d π) :
    MemLp (liftedMarkovFun P G) 2 π ∧ eLpNorm (liftedMarkovFun P G) 2 π ≤ eLpNorm G 2 π := by
  have hmeas : AEStronglyMeasurable (liftedMarkovFun P G) π :=
    (Lp.stronglyMeasurable G).integral_kernel.aestronglyMeasurable
  have hsq_int : Integrable (fun x ↦ ‖G x‖ ^ 2) π := (Lp.memLp G).norm.integrable_sq
  have hsq_comp : Integrable (fun x ↦ ‖G x‖ ^ 2) (P ∘ₘ π) := integrable_comp_of_inv hπ hsq_int
  have hint_dom : Integrable (fun x ↦ ∫ x', ‖G x'‖ ^ 2 ∂P x) π :=
    (Measure.integrable_integral_norm_of_integrable_comp hsq_comp).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hpt : ∀ᵐ x ∂π, ‖liftedMarkovFun P G x‖ ^ 2 ≤ ∫ x', ‖G x'‖ ^ 2 ∂P x := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hsq_comp] with x hx
    have hmem : MemLp (fun x' ↦ ‖G x'‖) 2 (P x) :=
      (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable G).norm.aestronglyMeasurable).mpr hx
    exact (sq_le_sq₀ (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _) |>.mpr
      (norm_integral_le_integral_norm _)).trans (sq_integral_le_integral_sq' hmem)
  have hmarkov_sq : Integrable (fun x ↦ ‖liftedMarkovFun P G x‖ ^ 2) π :=
    hint_dom.mono' (hmeas.norm.pow 2) (by
      filter_upwards [hpt] with x hx; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hx)
  have hmem_m : MemLp (liftedMarkovFun P G) 2 π :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr hmarkov_sq
  refine ⟨hmem_m, ?_⟩
  have hnorm_sq_eq (f : 𝒳 → HSMatrix d) (hf : MemLp f 2 π) :
      (eLpNorm f 2 π).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂π := by
    rw [← Lp.norm_toLp f hf, norm_sq_Lp_eq_integral]
    exact integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; simp [hx])
  have hsq_real : (eLpNorm (liftedMarkovFun P G) 2 π).toReal ^ 2 ≤ (eLpNorm G 2 π).toReal ^ 2 := by
    rw [hnorm_sq_eq _ hmem_m, hnorm_sq_eq _ (Lp.memLp G)]
    exact (integral_mono_ae hmarkov_sq hint_dom hpt).trans
      (integral_kernel_bochner_eq hπ hsq_int).le
  have htoReal : (eLpNorm (liftedMarkovFun P G) 2 π).toReal ≤ (eLpNorm G 2 π).toReal := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (liftedMarkovFun P G) 2 π),
      ENNReal.toReal_nonneg (a := eLpNorm G 2 π)]
  exact (ENNReal.toReal_le_toReal hmem_m.eLpNorm_ne_top (Lp.eLpNorm_ne_top G)).mp htoReal

/-- The lifted Markov transition operator `(P̃ G)(x) = ∫ x', G x' ∂P x` on `LiftedL2 d π`
associated with a `π`-invariant Markov kernel `P`. -/
def liftedMarkovOp (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    LiftedL2 d π →L[ℂ] LiftedL2 d π :=
  LinearMap.mkContinuous
    { toFun := fun G ↦ (memLp_liftedMarkovFun_and_norm_le P hπ G).1.toLp (liftedMarkovFun P G)
      map_add' := fun G₁ G₂ ↦ by
        apply Lp.ext
        have hsum_ae : ((G₁ + G₂ : LiftedL2 d π) : 𝒳 → HSMatrix d) =ᵐ[P ∘ₘ π]
            fun x ↦ G₁ x + G₂ x := by
          have hdef : P ∘ₘ π = π := hπ.def
          rw [hdef]
          exact Lp.coeFn_add G₁ G₂
        filter_upwards [(memLp_liftedMarkovFun_and_norm_le P hπ (G₁ + G₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_liftedMarkovFun_and_norm_le P hπ G₁).1.toLp (liftedMarkovFun P G₁))
            ((memLp_liftedMarkovFun_and_norm_le P hπ G₂).1.toLp (liftedMarkovFun P G₂)),
          (memLp_liftedMarkovFun_and_norm_le P hπ G₁).1.coeFn_toLp,
          (memLp_liftedMarkovFun_and_norm_le P hπ G₂).1.coeFn_toLp,
          Measure.ae_integrable_of_integrable_comp
            (integrable_comp_of_inv hπ ((Lp.memLp G₁).integrable one_le_two)),
          Measure.ae_integrable_of_integrable_comp
            (integrable_comp_of_inv hπ ((Lp.memLp G₂).integrable one_le_two)),
          Measure.ae_ae_of_ae_comp hsum_ae] with x hx12 hxadd hx1 hx2 hi1x hi2x hsumx
        rw [hx12, hxadd, Pi.add_apply, hx1, hx2]
        dsimp [liftedMarkovFun]
        rw [← integral_add hi1x hi2x]
        exact integral_congr_ae hsumx
      map_smul' := fun c G ↦ by
        apply Lp.ext
        have hsmul_ae : ((c • G : LiftedL2 d π) : 𝒳 → HSMatrix d) =ᵐ[P ∘ₘ π]
            fun x ↦ c • G x := by
          have hdef : P ∘ₘ π = π := hπ.def
          rw [hdef]
          exact Lp.coeFn_smul c G
        filter_upwards [(memLp_liftedMarkovFun_and_norm_le P hπ (c • G)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_liftedMarkovFun_and_norm_le P hπ G).1.toLp (liftedMarkovFun P G)),
          (memLp_liftedMarkovFun_and_norm_le P hπ G).1.coeFn_toLp,
          Measure.ae_ae_of_ae_comp hsmul_ae] with x hxc hxsmul hxG hsmulx
        simp only [RingHom.id_apply, hxsmul, Pi.smul_apply] at hxc ⊢
        rw [hxc, hxG]
        dsimp [liftedMarkovFun]
        rw [integral_congr_ae hsmulx, integral_smul] }
    1 fun G ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top G) (memLp_liftedMarkovFun_and_norm_le P hπ G).2

/-- Pointwise a.e. representation `(liftedMarkovOp d P π hπ G)(x) = ∫ x', G x' ∂P x`. -/
theorem liftedMarkovOp_ae_eq (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (G : LiftedL2 d π) :
    (liftedMarkovOp d P π hπ G : 𝒳 → HSMatrix d) =ᵐ[π] fun x ↦ ∫ x', G x' ∂P x :=
  (memLp_liftedMarkovFun_and_norm_le P hπ G).1.coeFn_toLp

/-- `liftedMarkovOp d P π hπ` is a contraction on `LiftedL2 d π`: `‖P̃‖ ≤ 1`. -/
theorem norm_liftedMarkovOp_le_one (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    ‖liftedMarkovOp d P π hπ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `liftedMarkovOp d P π hπ` fixes constant embeddings `liftedEmbed d π Z`. -/
@[simp]
theorem liftedMarkovOp_liftedEmbed (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (Z : HSMatrix d) :
    liftedMarkovOp d P π hπ (liftedEmbed d π Z) = liftedEmbed d π Z := by
  apply Lp.ext
  have hae_comp : (liftedEmbed d π Z : 𝒳 → HSMatrix d) =ᵐ[P ∘ₘ π] fun _ ↦ Z := by
    have hdef : P ∘ₘ π = π := hπ.def
    rw [hdef]
    exact liftedEmbed_ae_eq d π Z
  filter_upwards [liftedMarkovOp_ae_eq d P π hπ (liftedEmbed d π Z), liftedEmbed_ae_eq d π Z,
    Measure.ae_ae_of_ae_comp hae_comp] with x hPx hZx haex
  rw [hPx, hZx, integral_congr_ae haex, integral_const, probReal_univ, one_smul]

/-- `liftedMarkovOp d P π hπ` fixes `liftedConstId d π`. -/
@[simp]
theorem liftedMarkovOp_liftedConstId (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    liftedMarkovOp d P π hπ (liftedConstId d π) = liftedConstId d π := by
  rw [← liftedEmbed_one, liftedMarkovOp_liftedEmbed]

/-- Invariance of `π` implies `∫ x, (P̃ G)(x) ∂π = ∫ x, G(x) ∂π` for all `G ∈ LiftedL2 d π`. -/
theorem integral_liftedMarkovOp (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (G : LiftedL2 d π) :
    ∫ x, (liftedMarkovOp d P π hπ G) x ∂π = ∫ x, G x ∂π := by
  rw [integral_congr_ae (liftedMarkovOp_ae_eq d P π hπ G)]
  exact integral_kernel_bochner_eq hπ ((Lp.memLp G).integrable one_le_two)

/-- Right-multiplying `liftedMarkovOp` by `liftedConstProj` yields `liftedConstProj`: `P̃ Π = Π`. -/
@[simp]
theorem liftedMarkovOp_mul_liftedConstProj (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    liftedMarkovOp d P π hπ * liftedConstProj d π = liftedConstProj d π := by
  ext G : 1
  change liftedMarkovOp d P π hπ (liftedConstProj d π G) = liftedConstProj d π G
  rw [liftedConstProj_apply, liftedMarkovOp_liftedEmbed]

/-- Left-multiplying `liftedMarkovOp` by `liftedConstProj` yields `liftedConstProj`: `Π P̃ = Π`. -/
@[simp]
theorem liftedConstProj_mul_liftedMarkovOp (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    liftedConstProj d π * liftedMarkovOp d P π hπ = liftedConstProj d π := by
  ext G : 1
  change liftedConstProj d π (liftedMarkovOp d P π hπ G) = liftedConstProj d π G
  simp [integral_liftedMarkovOp]

/-! ### Exact spectral gap preservation `‖P̃ - Π‖ = ‖P - Π‖` -/

private def postCompLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (π : Measure 𝒳) (T : E →L[ℂ] F) :
    Lp E 2 π →L[ℂ] Lp F 2 π :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ T.compLp g
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [T.coeFn_compLp (g₁ + g₂), Lp.coeFn_add (T.compLp g₁) (T.compLp g₂),
          T.coeFn_compLp g₁, T.coeFn_compLp g₂, Lp.coeFn_add g₁ g₂] with x h12 hadd h1 h2 hsum
        rw [h12, hadd, Pi.add_apply, h1, h2, hsum, Pi.add_apply, map_add]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [T.coeFn_compLp (c • g), Lp.coeFn_smul c (T.compLp g),
          T.coeFn_compLp g, Lp.coeFn_smul c g] with x hc hsmul hg hsm
        simp only [RingHom.id_apply] at hc ⊢
        rw [hc, hsmul, Pi.smul_apply, hg, hsm, Pi.smul_apply, map_smul] }
    ‖T‖ fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def,
        ← ENNReal.toReal_ofReal (norm_nonneg T), ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) ?_
      have hsmul : eLpNorm ((‖T‖ : ℂ) • (g : 𝒳 → E)) 2 π = ENNReal.ofReal ‖T‖ * eLpNorm g 2 π := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg T)]
      rw [← hsmul]
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable (T.compLp g)) ?_
      filter_upwards [T.coeFn_compLp g] with x hx
      rw [hx, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg T)]
      exact T.le_opNorm (g x)

private lemma norm_postCompLp_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (π : Measure 𝒳) (T : E →L[ℂ] F) :
    ‖postCompLp π T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

private def coordL2 (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (i j : d) : LiftedL2 d π →L[ℂ] Lp ℂ 2 π :=
  postCompLp π (entryCLM d i j)

private lemma coordL2_ae_eq {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (i j : d) (G : LiftedL2 d π) :
    (coordL2 d π i j G : 𝒳 → ℂ) =ᵐ[π] fun x ↦ (G x).toMatrix i j := by
  dsimp only [coordL2, postCompLp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards [(entryCLM d i j).coeFn_compLp G] with x hx
  exact hx.trans (entryCLM_apply i j (G x))

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (π : Measure 𝒳)
    (f : ι → 𝒳 → ℝ) (hf : ∀ i ∈ s, Integrable (f i) π) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) π ∧ ∫ x, ∑ i ∈ s, f i x ∂π = ∑ i ∈ s, ∫ x, f i x ∂π := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hsum_int, hsum_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨ha_int.add hsum_int, by rw [integral_add ha_int hsum_int, hsum_eq]⟩

private lemma norm_sq_LiftedL2_eq_sum {d : Type*} [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) (G : LiftedL2 d π) : ‖G‖ ^ 2 = ∑ i : d, ∑ j : d, ‖coordL2 d π i j G‖ ^ 2 := by
  have hint_entry (i j : d) : Integrable (fun x ↦ ‖(G x).toMatrix i j‖ ^ 2) π :=
    ((Lp.memLp (coordL2 d π i j G)).norm.integrable_sq).congr
      (by filter_upwards [coordL2_ae_eq π i j G] with x hx; simp [hx])
  have hcoord_norm (i j : d) : ‖coordL2 d π i j G‖ ^ 2 = ∫ x, ‖(G x).toMatrix i j‖ ^ 2 ∂π := by
    rw [norm_sq_Lp_eq_integral]
    exact integral_congr_ae (by filter_upwards [coordL2_ae_eq π i j G] with x hx; rw [hx])
  rw [norm_sq_Lp_eq_integral]
  simp_rw [hcoord_norm, HSMatrix.norm_sq_eq_sum]
  rw [(integrable_finset_sum_real _ π _ fun i _ ↦
    (integrable_finset_sum_real _ π _ fun j _ ↦ hint_entry i j).1).2]
  exact Finset.sum_congr rfl fun i _ ↦ (integrable_finset_sum_real _ π _ fun j _ ↦ hint_entry i j).2

/-- Exact preservation of the `L²(π)` spectral radius under lifting to `L²(π; S₂^d)`:
`‖P̃ - Π‖ = ‖P - Π‖`. -/
theorem norm_liftedMarkovOp_sub_liftedConstProj_eq (d : Type*) [Fintype d] [DecidableEq d]
    [Nonempty d] (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    ‖liftedMarkovOp d P π hπ - liftedConstProj d π‖ = ‖markovOp P π hπ - constProj π‖ := by
  set D := markovOp P π hπ - constProj π
  set D_lift := liftedMarkovOp d P π hπ - liftedConstProj d π
  have hcoord_P (i j : d) (G : LiftedL2 d π) :
      coordL2 d π i j (liftedMarkovOp d P π hπ G) = markovOp P π hπ (coordL2 d π i j G) := by
    apply Lp.ext
    have hi_comp : Integrable (G : 𝒳 → HSMatrix d) (P ∘ₘ π) :=
      integrable_comp_of_inv hπ ((Lp.memLp G).integrable one_le_two)
    have hae_coord : (coordL2 d π i j G : 𝒳 → ℂ) =ᵐ[P ∘ₘ π] fun x ↦ (G x).toMatrix i j := by
      have hdef : P ∘ₘ π = π := hπ.def; rw [hdef]; exact coordL2_ae_eq π i j G
    filter_upwards [coordL2_ae_eq π i j (liftedMarkovOp d P π hπ G),
      liftedMarkovOp_ae_eq d P π hπ G, markovOp_ae_eq P π hπ (coordL2 d π i j G),
      Measure.ae_integrable_of_integrable_comp hi_comp,
      Measure.ae_ae_of_ae_comp hae_coord] with x h1 h2 h3 hix hcx
    rw [h1, h2, h3, integral_congr_ae hcx]; simp only [← entryCLM_apply]
    exact (((entryCLM d i j).restrictScalars ℝ).integral_comp_comm hix).symm
  have hcoord_Pi (i j : d) (G : LiftedL2 d π) :
      coordL2 d π i j (liftedConstProj d π G) = constProj π (coordL2 d π i j G) := by
    apply Lp.ext
    have hi : Integrable (G : 𝒳 → HSMatrix d) π := (Lp.memLp G).integrable one_le_two
    rw [liftedConstProj_apply, constProj_apply_eq_integral]
    filter_upwards [coordL2_ae_eq π i j (liftedEmbed d π (∫ x', G x' ∂π)),
      liftedEmbed_ae_eq d π (∫ x', G x' ∂π), constOne_ae_eq π,
      Lp.coeFn_smul (∫ x, (coordL2 d π i j G) x ∂π) (constOne π)] with x h1 h2 h3 hsm
    rw [h1, h2, hsm, Pi.smul_apply, h3, smul_eq_mul, mul_one,
      integral_congr_ae (coordL2_ae_eq π i j G)]
    simp only [← entryCLM_apply]
    exact (((entryCLM d i j).restrictScalars ℝ).integral_comp_comm hi).symm
  have hcoord : ∀ (i j : d) (G : LiftedL2 d π),
      coordL2 d π i j (D_lift G) = D (coordL2 d π i j G) := fun i j G ↦ by
    simp only [D_lift, D, sub_apply, map_sub, hcoord_P, hcoord_Pi]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun G ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, norm_sq_LiftedL2_eq_sum π (D_lift G), norm_sq_LiftedL2_eq_sum π G, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hcoord, ← mul_pow]; gcongr; exact D.le_opNorm _
  · obtain ⟨i₀⟩ := ‹Nonempty d›
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D_lift) fun h ↦ ?_
    let sG : LiftedL2 d π := postCompLp π (singleCLM d i₀ i₀) h
    have hinv : coordL2 d π i₀ i₀ sG = h := by
      apply Lp.ext
      filter_upwards [coordL2_ae_eq π i₀ i₀ sG, (singleCLM d i₀ i₀).coeFn_compLp h] with x h1 h2
      rw [h1]; change (((singleCLM d i₀ i₀).compLp h : 𝒳 → HSMatrix d) x).toMatrix i₀ i₀ = h x
      rw [h2]; simp [singleCLM_apply]
    have hnorm_single : ‖sG‖ = ‖h‖ := by
      refine (sq_eq_sq₀ (norm_nonneg sG) (norm_nonneg h)).mp ?_
      rw [norm_sq_Lp_eq_integral, norm_sq_Lp_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [(singleCLM d i₀ i₀).coeFn_compLp h] with x hx
      change ‖((singleCLM d i₀ i₀).compLp h : 𝒳 → HSMatrix d) x‖ ^ 2 = ‖h x‖ ^ 2
      rw [hx, norm_singleCLM]
    have hc : ‖coordL2 d π i₀ i₀‖ ≤ 1 :=
      (norm_postCompLp_le π (entryCLM d i₀ i₀)).trans (norm_entryCLM_le d i₀ i₀)
    calc
      ‖D h‖ = ‖coordL2 d π i₀ i₀ (D_lift sG)‖ := by rw [← hinv, hcoord]
      _ ≤ ‖D_lift sG‖ :=
        ((coordL2 d π i₀ i₀).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
      _ ≤ ‖D_lift‖ * ‖h‖ := by rw [← hnorm_single]; exact D_lift.le_opNorm _

/-! ### Lifted León–Perron operator and contraction factorization -/

/-- The lifted León–Perron operator `Q_λ = Π + λ (I - Π)` on `LiftedL2 d π`. -/
def liftedLeonPerronOp (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) : LiftedL2 d π →L[ℂ] LiftedL2 d π :=
  liftedConstProj d π + (lam : ℂ) • (1 - liftedConstProj d π)

/-- Definition lemma for `liftedLeonPerronOp`. -/
theorem liftedLeonPerronOp_def (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    liftedLeonPerronOp d π lam = liftedConstProj d π + (lam : ℂ) • (1 - liftedConstProj d π) :=
  (rfl)

/-- `liftedLeonPerronOp d π lam` fixes `liftedConstId d π`. -/
@[simp]
theorem liftedLeonPerronOp_liftedConstId (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    liftedLeonPerronOp d π lam (liftedConstId d π) = liftedConstId d π := by
  rw [liftedLeonPerronOp_def, add_apply, smul_apply, sub_apply, one_apply_eq_self,
    liftedConstProj_liftedConstId, sub_self, smul_zero, add_zero]

/-- `liftedLeonPerronOp d π lam` is self-adjoint for every real `lam`. -/
theorem isSelfAdjoint_liftedLeonPerronOp (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    IsSelfAdjoint (liftedLeonPerronOp d π lam) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', liftedLeonPerronOp_def, map_add,
    (isSelfAdjoint_liftedConstProj d π).adjoint_eq, map_smulₛₗ, Complex.conj_ofReal,
    map_sub, ContinuousLinearMap.adjoint_one, (isSelfAdjoint_liftedConstProj d π).adjoint_eq]

private lemma liftedConstProj_mul_one_sub (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] :
    liftedConstProj d π * (1 - liftedConstProj d π) = 0 := by
  rw [mul_sub, mul_one, liftedConstProj_mul_liftedConstProj, sub_self]

private lemma one_sub_mul_liftedConstProj (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] :
    (1 - liftedConstProj d π) * liftedConstProj d π = 0 := by
  rw [sub_mul, one_mul, liftedConstProj_mul_liftedConstProj, sub_self]

/-- The positive square root `Q_λ^{1/2} = Π + √λ (I - Π)` on `LiftedL2 d π`. -/
def liftedLeonPerronSqrt (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) : LiftedL2 d π →L[ℂ] LiftedL2 d π :=
  liftedConstProj d π + (Real.sqrt lam : ℂ) • (1 - liftedConstProj d π)

/-- Definition lemma for `liftedLeonPerronSqrt`. -/
theorem liftedLeonPerronSqrt_def (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    liftedLeonPerronSqrt d π lam =
      liftedConstProj d π + (Real.sqrt lam : ℂ) • (1 - liftedConstProj d π) :=
  (rfl)

/-- `liftedLeonPerronSqrt d π lam` fixes `liftedConstId d π`. -/
@[simp]
theorem liftedLeonPerronSqrt_liftedConstId (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    liftedLeonPerronSqrt d π lam (liftedConstId d π) = liftedConstId d π := by
  rw [liftedLeonPerronSqrt_def, add_apply, smul_apply, sub_apply, one_apply_eq_self,
    liftedConstProj_liftedConstId, sub_self, smul_zero, add_zero]

/-- `liftedLeonPerronSqrt d π lam` is self-adjoint for every real `lam`. -/
theorem isSelfAdjoint_liftedLeonPerronSqrt (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (lam : ℝ) :
    IsSelfAdjoint (liftedLeonPerronSqrt d π lam) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', liftedLeonPerronSqrt_def, map_add,
    (isSelfAdjoint_liftedConstProj d π).adjoint_eq, map_smulₛₗ, Complex.conj_ofReal,
    map_sub, ContinuousLinearMap.adjoint_one, (isSelfAdjoint_liftedConstProj d π).adjoint_eq]

/-- `liftedLeonPerronSqrt d π lam` squares to `liftedLeonPerronOp d π lam` for `0 ≤ lam`. -/
theorem liftedLeonPerronSqrt_mul_liftedLeonPerronSqrt (d : Type*) [Fintype d] [DecidableEq d]
    (π : Measure 𝒳) [IsProbabilityMeasure π] {lam : ℝ} (h0 : 0 ≤ lam) :
    liftedLeonPerronSqrt d π lam * liftedLeonPerronSqrt d π lam = liftedLeonPerronOp d π lam := by
  have h11 : (1 - liftedConstProj d π) * (1 - liftedConstProj d π) = 1 - liftedConstProj d π := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, liftedConstProj_mul_liftedConstProj]; abel
  simp only [liftedLeonPerronSqrt_def, liftedLeonPerronOp_def, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, liftedConstProj_mul_liftedConstProj, liftedConstProj_mul_one_sub,
    one_sub_mul_liftedConstProj, h11, smul_smul, smul_zero, add_zero, zero_add]
  congr 2
  exact_mod_cast Real.mul_self_sqrt h0

/-- The lifted contraction factor `K` in `P̃ = Q_λ^{1/2} K Q_λ^{1/2}`, defined as
`Π + λ⁻¹ (P̃ - Π)` for `λ ≠ 0` and `I` for `λ = 0`. -/
def liftedContractionFactorOp (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (lam : ℝ) :
    LiftedL2 d π →L[ℂ] LiftedL2 d π :=
  if lam = 0 then 1
  else liftedConstProj d π + ((lam⁻¹ : ℝ) : ℂ) • (liftedMarkovOp d P π hπ - liftedConstProj d π)

/-- Definition lemma for `liftedContractionFactorOp`. -/
theorem liftedContractionFactorOp_def (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (lam : ℝ) :
    liftedContractionFactorOp d P π hπ lam =
      if lam = 0 then 1
      else liftedConstProj d π +
        ((lam⁻¹ : ℝ) : ℂ) • (liftedMarkovOp d P π hπ - liftedConstProj d π) :=
  (rfl)

/-- `liftedContractionFactorOp d P π hπ lam` fixes `liftedConstId d π`. -/
@[simp]
theorem liftedContractionFactorOp_liftedConstId (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (lam : ℝ) :
    liftedContractionFactorOp d P π hπ lam (liftedConstId d π) = liftedConstId d π := by
  rw [liftedContractionFactorOp_def]
  split_ifs
  · simp
  · rw [add_apply, smul_apply, sub_apply, liftedMarkovOp_liftedConstId,
      liftedConstProj_liftedConstId, sub_self, smul_zero, add_zero]

/-- For `0 ≤ lam` and `‖P̃ - Π‖ ≤ lam`, `liftedContractionFactorOp` is nonexpansive: `‖K‖ ≤ 1`. -/
theorem norm_liftedContractionFactorOp_le_one (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : ‖liftedMarkovOp d P π hπ - liftedConstProj d π‖ ≤ lam) :
    ‖liftedContractionFactorOp d P π hπ lam‖ ≤ 1 := by
  rw [liftedContractionFactorOp_def]
  split_ifs with hzero
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  · have hpos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hzero)
    set T := ((lam⁻¹ : ℝ) : ℂ) • (liftedMarkovOp d P π hπ - liftedConstProj d π)
    have hLT : liftedConstProj d π * T = 0 := by
      ext G : 1; change liftedConstProj d π (((lam⁻¹ : ℝ) : ℂ) •
        (liftedMarkovOp d P π hπ - liftedConstProj d π) G) = 0
      rw [map_smul, ← mul_apply_eq_comp, mul_sub, liftedConstProj_mul_liftedMarkovOp,
        liftedConstProj_mul_liftedConstProj, sub_self, zero_apply, smul_zero]
    have hRT : T * liftedConstProj d π = 0 := by
      ext G : 1; change ((lam⁻¹ : ℝ) : ℂ) • ((liftedMarkovOp d P π hπ - liftedConstProj d π)
        (liftedConstProj d π G)) = 0
      rw [← mul_apply_eq_comp, sub_mul, liftedMarkovOp_mul_liftedConstProj,
        liftedConstProj_mul_liftedConstProj, sub_self, zero_apply, smul_zero]
    have hT_norm : ‖T‖ ≤ 1 := by
      refine (norm_smul_le ((lam⁻¹ : ℝ) : ℂ)
        (liftedMarkovOp d P π hπ - liftedConstProj d π)).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h0), inv_mul_le_iff₀ hpos, mul_one]
      exact hlam
    exact (norm_liftedConstProj_add_of_orth d π hLT hRT).trans (max_le le_rfl hT_norm)

/-- For any `lam ≥ ‖P̃ - Π‖` with `0 ≤ lam` and `[Nonempty d]`, `‖K‖ = 1`
(since `K 𝐈 = 𝐈` and `‖𝐈‖ = √d > 0`). -/
theorem norm_liftedContractionFactorOp_eq_one (d : Type*) [Fintype d] [DecidableEq d]
    [Nonempty d] (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : ‖liftedMarkovOp d P π hπ - liftedConstProj d π‖ ≤ lam) :
    ‖liftedContractionFactorOp d P π hπ lam‖ = 1 := by
  refine le_antisymm (norm_liftedContractionFactorOp_le_one d P π hπ h0 hlam) ?_
  have hpos : 0 < ‖liftedConstId d π‖ := by
    have hsq : 0 < ‖liftedConstId d π‖ ^ 2 := by
      rw [norm_liftedConstId_sq]; exact Nat.cast_pos.mpr Fintype.card_pos
    nlinarith [norm_nonneg (liftedConstId d π)]
  have h1 := (liftedContractionFactorOp d P π hπ lam).le_opNorm (liftedConstId d π)
  rw [liftedContractionFactorOp_liftedConstId] at h1
  conv_lhs at h1 => rw [← one_mul ‖liftedConstId d π‖]
  exact le_of_mul_le_mul_right h1 hpos

/-- Lifted León–Perron contraction factorization: `P̃ = Q_λ^{1/2} K Q_λ^{1/2}` whenever
`0 ≤ lam` and `‖P̃ - Π‖ ≤ lam`. -/
theorem liftedMarkovOp_eq_leonPerronSqrt_mul_contractionFactorOp
    (d : Type*) [Fintype d] [DecidableEq d]
    (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {lam : ℝ} (h0 : 0 ≤ lam) (hlam : ‖liftedMarkovOp d P π hπ - liftedConstProj d π‖ ≤ lam) :
    liftedMarkovOp d P π hπ =
      liftedLeonPerronSqrt d π lam * liftedContractionFactorOp d P π hπ lam *
        liftedLeonPerronSqrt d π lam := by
  by_cases hzero : lam = 0
  · subst hzero
    have hP : liftedMarkovOp d P π hπ = liftedConstProj d π :=
      sub_eq_zero.mp (norm_le_zero_iff.mp hlam)
    simp [hP, liftedLeonPerronSqrt_def, liftedContractionFactorOp_def]
  · have hK : liftedContractionFactorOp d P π hπ lam =
        liftedConstProj d π +
          ((lam⁻¹ : ℝ) : ℂ) • (liftedMarkovOp d P π hπ - liftedConstProj d π) := by
      rw [liftedContractionFactorOp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hzero]
    set D := liftedMarkovOp d P π hπ - liftedConstProj d π
    set R := 1 - liftedConstProj d π
    have hPD : liftedConstProj d π * D = 0 := by simp [D, mul_sub]
    have hDP : D * liftedConstProj d π = 0 := by simp [D, sub_mul]
    have hPR : liftedConstProj d π * R = 0 := liftedConstProj_mul_one_sub d π
    have hRP : R * liftedConstProj d π = 0 := one_sub_mul_liftedConstProj d π
    have hRD : R * D = D := by rw [sub_mul, one_mul, hPD, sub_zero]
    have hDR : D * R = D := by rw [mul_sub, mul_one, hDP, sub_zero]
    rw [hK, liftedLeonPerronSqrt_def]
    change liftedMarkovOp d P π hπ =
      (liftedConstProj d π + (Real.sqrt lam : ℂ) • R) *
        (liftedConstProj d π + ((lam⁻¹ : ℝ) : ℂ) • D) *
        (liftedConstProj d π + (Real.sqrt lam : ℂ) • R)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, liftedConstProj_mul_liftedConstProj,
      hPD, hDP, hPR, hRP, hRD, hDR, smul_smul, smul_zero, add_zero, zero_add]
    have hscalar : ((Real.sqrt lam : ℂ) * ((lam⁻¹ : ℝ) : ℂ)) * (Real.sqrt lam : ℂ) = 1 := by
      have hr : Real.sqrt lam * lam⁻¹ * Real.sqrt lam = 1 := by
        calc
          Real.sqrt lam * lam⁻¹ * Real.sqrt lam = (Real.sqrt lam * Real.sqrt lam) * lam⁻¹ := by ring
          _ = lam * lam⁻¹ := by rw [Real.mul_self_sqrt h0]
          _ = 1 := mul_inv_cancel₀ hzero
      exact_mod_cast hr
    rw [← mul_assoc, hscalar, one_smul]
    simp [D]

end LiftedOperators

end

end Papers.arxiv_2609_23098
