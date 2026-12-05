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

public import Papers.arxiv_2609_23098.MarkovOperators

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Integral

/-!
# Real-Space Complexification Norm Invariance and Multiplication Operators on `L²(π)`

Formalization of the complexification invariance `‖P - Π‖_{L²(π;ℂ)} = ‖P - Π‖_{L²(π;ℝ)}` and
bounded multiplication operators `M_g` and `M_f` on `Lp ℂ 2 π` from Section 2 of
Oleksii Kachaiev, *"A short operator proof of Hoeffding inequalities for Markov chains"*
(`arXiv:2609.23098v1`).

## Main declarations

* `constOneReal`, `realConstProj`, `realMarkovOp`: real `Lp ℝ 2 π` counterparts of `1`, `Π`,
  and `P`.
* `norm_markovOp_sub_constProj_real_eq`: complexification norm invariance
  `‖markovOp P π hπ - constProj π‖ = ‖realMarkovOp P π hπ - realConstProj π‖`.
* `mulOp`, `mulOp_ae_eq`, `norm_mulOp_le`: bounded multiplication operators on `Lp ℂ 2 π`.
* `realMulOp`, `realMulOp_ae_eq`, `isSelfAdjoint_realMulOp`, `realMulOp_mul_realMulOp`,
  `realMulOp_exp_half_sq`: self-adjoint real multiplication operators and half-exponential square.
* `bounded_exp_mul`, `bounded_exp_mul_half`, `bounded_sqrt_of_bdd`, `bounded_exp_mul_half_of_Icc`:
  uniform bound witnesses for exponential and square-root observables.

## Source correspondence

* Section 2, Notation & Setup (`main.tex`, lines 228–235):
  `mulOp`, `realMulOp`, `realMarkovOp`, `realConstProj`,
  `norm_markovOp_sub_constProj_real_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct

section RealComplexification

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma integrable_comp_invariant {P : Kernel 𝒳 𝒳} {π : Measure 𝒳}
    (hπ : P.Invariant π) {E : Type*} [NormedAddCommGroup E] {g : 𝒳 → E}
    (hg : Integrable g π) : Integrable g (P ∘ₘ π) := by
  have hdef : P ∘ₘ π = π := hπ.def
  rwa [hdef]

private lemma integral_kernel_real_eq {P : Kernel 𝒳 𝒳}
    {π : Measure 𝒳} (hπ : P.Invariant π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : 𝒳 → E}
    (hg : Integrable g π) :
    ∫ x, ∫ x', g x' ∂P x ∂π = ∫ x, g x ∂π := by
  have hg' : Integrable g (P ∘ₘ π) := integrable_comp_invariant hπ hg
  have hcomp : ∫ x', g x' ∂(P ∘ₘ π) = ∫ x, ∫ x', g x' ∂P x ∂π := by
    rw [Measure.comp_eq_comp_const_apply]
    have hg'' : Integrable g ((P ∘ₖ Kernel.const Unit π) ()) := by
      simpa [Kernel.comp_apply] using hg'
    simpa [Kernel.const_apply] using ProbabilityTheory.Kernel.integral_comp hg''
  rw [← hcomp]
  have hdef : P ∘ₘ π = π := hπ.def
  rw [hdef]

private lemma sq_integral_le_integral_sq_real {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {g : 𝒳 → ℝ} (hg : MemLp g 2 μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set c := ∫ x, g x ∂μ
  have hg1 : Integrable g μ := hg.integrable one_le_two
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ := hg.integrable_sq
  have hnonneg : 0 ≤ ∫ x, (g x ^ 2 - 2 * c * g x + c ^ 2) ∂μ := by
    refine integral_nonneg fun x ↦ ?_
    have : g x ^ 2 - 2 * c * g x + c ^ 2 = (g x - c) ^ 2 := by ring
    rw [this]
    exact sq_nonneg _
  have hlin : ∫ x, (g x ^ 2 - 2 * c * g x + c ^ 2) ∂μ =
      (∫ x, g x ^ 2 ∂μ) - 2 * c * (∫ x, g x ∂μ) + c ^ 2 := by
    have hsub := integral_sub hg2 (hg1.const_mul (2 * c))
    have hadd := integral_add (hg2.sub (hg1.const_mul (2 * c))) (integrable_const (c ^ 2))
    simp only [Pi.sub_apply, integral_const_mul, integral_const,
      probReal_univ, one_smul] at hadd hsub
    linarith
  rw [hlin] at hnonneg
  dsimp [c] at hnonneg
  linarith

/-- The constant function `x ↦ (1 : ℝ)` in `Lp ℝ 2 π`. -/
def constOneReal (π : Measure 𝒳) [IsProbabilityMeasure π] : Lp ℝ 2 π :=
  (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))

/-- Definition lemma for `constOneReal`. -/
theorem constOneReal_def (π : Measure 𝒳) [IsProbabilityMeasure π] :
    constOneReal π = (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) :=
  (rfl)

/-- `constOneReal π` is `π`-almost everywhere equal to `1`. -/
theorem constOneReal_ae_eq (π : Measure 𝒳) [IsProbabilityMeasure π] :
    (constOneReal π : 𝒳 → ℝ) =ᵐ[π] fun _ ↦ (1 : ℝ) :=
  (memLp_const (1 : ℝ)).coeFn_toLp

/-- Taking the real inner product with `constOneReal π` computes the `π`-integral. -/
theorem inner_constOneReal_eq_integral (π : Measure 𝒳) [IsProbabilityMeasure π]
    (h : Lp ℝ 2 π) :
    inner ℝ (constOneReal π) h = ∫ x, h x ∂π := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [constOneReal_ae_eq π] with x hx
  simp [hx]

/-- Orthogonal projection `Π_ℝ h = (∫ x, h x ∂π) • 1` onto real constants in `Lp ℝ 2 π`. -/
def realConstProj (π : Measure 𝒳) [IsProbabilityMeasure π] : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π :=
  InnerProductSpace.rankOne ℝ (constOneReal π) (constOneReal π)

/-- Definition lemma for `realConstProj`. -/
theorem realConstProj_def (π : Measure 𝒳) [IsProbabilityMeasure π] :
    realConstProj π = InnerProductSpace.rankOne ℝ (constOneReal π) (constOneReal π) :=
  (rfl)

/-- Pointwise action of `realConstProj π` as scalar multiplication by the `π`-integral. -/
theorem realConstProj_apply_eq_integral (π : Measure 𝒳) [IsProbabilityMeasure π]
    (h : Lp ℝ 2 π) :
    realConstProj π h = (∫ x, h x ∂π) • constOneReal π := by
  rw [realConstProj_def, InnerProductSpace.rankOne_apply, inner_constOneReal_eq_integral]

private def realMarkovFun (P : Kernel 𝒳 𝒳) (h : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  ∫ x', h x' ∂P x

private lemma memLp_realMarkovFun_and_norm_le (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    {π : Measure 𝒳} (hπ : P.Invariant π) (h : Lp ℝ 2 π) :
    MemLp (realMarkovFun P h) 2 π ∧
      eLpNorm (realMarkovFun P h) 2 π ≤ eLpNorm h 2 π := by
  have hmeas : AEStronglyMeasurable (realMarkovFun P h) π :=
    (Lp.stronglyMeasurable h).integral_kernel.aestronglyMeasurable
  have hsq_int : Integrable (fun x ↦ ‖h x‖ ^ 2) π := (Lp.memLp h).norm.integrable_sq
  have hsq_comp : Integrable (fun x ↦ ‖h x‖ ^ 2) (P ∘ₘ π) :=
    integrable_comp_invariant hπ hsq_int
  have hae_sq : ∀ᵐ x ∂π, Integrable (fun x' ↦ ‖h x'‖ ^ 2) (P x) :=
    Measure.ae_integrable_of_integrable_comp hsq_comp
  have hint_dom : Integrable (fun x ↦ ∫ x', ‖h x'‖ ^ 2 ∂P x) π :=
    (Measure.integrable_integral_norm_of_integrable_comp hsq_comp).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hpt : ∀ᵐ x ∂π, ‖realMarkovFun P h x‖ ^ 2 ≤ ∫ x', ‖h x'‖ ^ 2 ∂P x := by
    filter_upwards [hae_sq] with x hx
    have hmem : MemLp (fun x' ↦ ‖h x'‖) 2 (P x) :=
      (memLp_two_iff_integrable_sq (Lp.stronglyMeasurable h).norm.aestronglyMeasurable).mpr hx
    calc
      ‖realMarkovFun P h x‖ ^ 2 ≤ (∫ x', ‖h x'‖ ∂P x) ^ 2 := by
        gcongr
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ x', ‖h x'‖ ^ 2 ∂P x := sq_integral_le_integral_sq_real hmem
  have hmarkov_sq : Integrable (fun x ↦ ‖realMarkovFun P h x‖ ^ 2) π :=
    hint_dom.mono' (hmeas.norm.pow 2) (by
      filter_upwards [hpt] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hx)
  have hmem_m : MemLp (realMarkovFun P h) 2 π :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr hmarkov_sq
  refine ⟨hmem_m, ?_⟩
  have hnorm_sq_eq (f : 𝒳 → ℝ) (hf : MemLp f 2 π) :
      (eLpNorm f 2 π).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂π := by
    rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs, sq]
  have hsq_real : (eLpNorm (realMarkovFun P h) 2 π).toReal ^ 2 ≤ (eLpNorm h 2 π).toReal ^ 2 := by
    rw [hnorm_sq_eq _ hmem_m, hnorm_sq_eq _ (Lp.memLp h)]
    calc
      ∫ x, ‖realMarkovFun P h x‖ ^ 2 ∂π ≤ ∫ x, ∫ x', ‖h x'‖ ^ 2 ∂P x ∂π :=
        integral_mono_ae hmarkov_sq hint_dom hpt
      _ = ∫ x, ‖h x‖ ^ 2 ∂π := integral_kernel_real_eq hπ hsq_int
  have htoReal : (eLpNorm (realMarkovFun P h) 2 π).toReal ≤ (eLpNorm h 2 π).toReal := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (realMarkovFun P h) 2 π),
      ENNReal.toReal_nonneg (a := eLpNorm h 2 π)]
  exact (ENNReal.toReal_le_toReal hmem_m.eLpNorm_ne_top (Lp.eLpNorm_ne_top h)).mp htoReal

/-- Real-valued Markov transition operator `(P h)(x) = ∫ x', h x' ∂P x` on `Lp ℝ 2 π`. -/
def realMarkovOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_realMarkovFun_and_norm_le P hπ h).1.toLp (realMarkovFun P h)
      map_add' := fun h₁ h₂ ↦ by
        apply Lp.ext
        have hi₁ : Integrable (h₁ : 𝒳 → ℝ) (P ∘ₘ π) :=
          integrable_comp_invariant hπ ((Lp.memLp h₁).integrable one_le_two)
        have hi₂ : Integrable (h₂ : 𝒳 → ℝ) (P ∘ₘ π) :=
          integrable_comp_invariant hπ ((Lp.memLp h₂).integrable one_le_two)
        have hsum_ae : ((h₁ + h₂ : Lp ℝ 2 π) : 𝒳 → ℝ) =ᵐ[P ∘ₘ π] fun x ↦ h₁ x + h₂ x := by
          have hdef : P ∘ₘ π = π := hπ.def
          rw [hdef]
          exact Lp.coeFn_add h₁ h₂
        filter_upwards [(memLp_realMarkovFun_and_norm_le P hπ (h₁ + h₂)).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_realMarkovFun_and_norm_le P hπ h₁).1.toLp (realMarkovFun P h₁))
            ((memLp_realMarkovFun_and_norm_le P hπ h₂).1.toLp (realMarkovFun P h₂)),
          (memLp_realMarkovFun_and_norm_le P hπ h₁).1.coeFn_toLp,
          (memLp_realMarkovFun_and_norm_le P hπ h₂).1.coeFn_toLp,
          Measure.ae_integrable_of_integrable_comp hi₁,
          Measure.ae_integrable_of_integrable_comp hi₂,
          Measure.ae_ae_of_ae_comp hsum_ae] with x hx12 hxadd hx1 hx2 hi1x hi2x hsumx
        rw [hx12, hxadd, Pi.add_apply, hx1, hx2]
        dsimp [realMarkovFun]
        rw [← integral_add hi1x hi2x]
        exact integral_congr_ae hsumx
      map_smul' := fun c h ↦ by
        apply Lp.ext
        have hsmul_ae : ((c • h : Lp ℝ 2 π) : 𝒳 → ℝ) =ᵐ[P ∘ₘ π] fun x ↦ c • h x := by
          have hdef : P ∘ₘ π = π := hπ.def
          rw [hdef]
          exact Lp.coeFn_smul c h
        filter_upwards [(memLp_realMarkovFun_and_norm_le P hπ (c • h)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_realMarkovFun_and_norm_le P hπ h).1.toLp (realMarkovFun P h)),
          (memLp_realMarkovFun_and_norm_le P hπ h).1.coeFn_toLp,
          Measure.ae_ae_of_ae_comp hsmul_ae] with x hxc hxsmul hxh hsmulx
        simp only [RingHom.id_apply, hxsmul, Pi.smul_apply] at hxc ⊢
        rw [hxc, hxh]
        dsimp [realMarkovFun]
        rw [integral_congr_ae hsmulx, integral_smul, smul_eq_mul] }
    1
    fun h ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h) (memLp_realMarkovFun_and_norm_le P hπ h).2

/-- Almost-everywhere pointwise representation `(realMarkovOp P π hπ h)(x) = ∫ x', h x' ∂P x`. -/
theorem realMarkovOp_ae_eq (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (h : Lp ℝ 2 π) :
    (realMarkovOp P π hπ h : 𝒳 → ℝ) =ᵐ[π] fun x ↦ ∫ x', h x' ∂P x :=
  (memLp_realMarkovFun_and_norm_le P hπ h).1.coeFn_toLp

private def toComplexLp (π : Measure 𝒳) : Lp ℝ 2 π →L[ℝ] Lp ℂ 2 π :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ Complex.ofRealCLM.compLp u
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        filter_upwards [Complex.ofRealCLM.coeFn_compLp (u₁ + u₂),
          Lp.coeFn_add (Complex.ofRealCLM.compLp u₁) (Complex.ofRealCLM.compLp u₂),
          Complex.ofRealCLM.coeFn_compLp u₁, Complex.ofRealCLM.coeFn_compLp u₂,
          Lp.coeFn_add u₁ u₂] with x h12 hadd h1 h2 hsum
        rw [h12, hadd, Pi.add_apply, h1, h2, hsum, Pi.add_apply, map_add]
      map_smul' := fun r u ↦ by
        apply Lp.ext
        filter_upwards [Complex.ofRealCLM.coeFn_compLp (r • u),
          Lp.coeFn_smul r (Complex.ofRealCLM.compLp u),
          Complex.ofRealCLM.coeFn_compLp u, Lp.coeFn_smul r u] with x hr hsm hu hsu
        simp only [RingHom.id_apply] at hr ⊢
        rw [hr, hsm, Pi.smul_apply, hu, hsu, Pi.smul_apply, map_smul] }
    1 fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hnorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
      exact (ContinuousLinearMap.norm_compLp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg u) hnorm))

private lemma toComplexLp_ae_eq (π : Measure 𝒳) (u : Lp ℝ 2 π) :
    (toComplexLp π u : 𝒳 → ℂ) =ᵐ[π] fun x ↦ (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp u

private lemma norm_sq_toComplexLp_add_I_smul (π : Measure 𝒳) (u v : Lp ℝ 2 π) :
    ‖toComplexLp π u + Complex.I • toComplexLp π v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hnorm_sq (f : Lp ℝ 2 π) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂π := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  have hnorm_sq_c (f : Lp ℂ 2 π) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂π := by
    rw [← RCLike.ofReal_inj (K := ℂ)]
    push_cast
    rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), L2.inner_def]
    simp_rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hint_u : Integrable (fun x ↦ ‖u x‖ ^ 2) π := (Lp.memLp u).norm.integrable_sq
  have hint_v : Integrable (fun x ↦ ‖v x‖ ^ 2) π := (Lp.memLp v).norm.integrable_sq
  rw [hnorm_sq_c, hnorm_sq u, hnorm_sq v, ← integral_add hint_u hint_v]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (toComplexLp π u) (Complex.I • toComplexLp π v),
    Lp.coeFn_smul Complex.I (toComplexLp π v),
    toComplexLp_ae_eq π u, toComplexLp_ae_eq π v] with x hx1 hx2 hxu hxv
  rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
  change ‖(toComplexLp π u : 𝒳 → ℂ) x + Complex.I * (toComplexLp π v : 𝒳 → ℂ) x‖ ^ 2 = _
  rw [hxu, hxv, mul_comm Complex.I _, Complex.sq_norm, Complex.normSq_add_mul_I, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

private lemma norm_toComplexLp (π : Measure 𝒳) (u : Lp ℝ 2 π) :
    ‖toComplexLp π u‖ = ‖u‖ := by
  have h := norm_sq_toComplexLp_add_I_smul π u 0
  simp only [map_zero, smul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma markovOp_sub_constProj_toComplexLp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) (u : Lp ℝ 2 π) :
    (markovOp P π hπ - constProj π) (toComplexLp π u) =
      toComplexLp π ((realMarkovOp P π hπ - realConstProj π) u) := by
  have hP : markovOp P π hπ (toComplexLp π u) = toComplexLp π (realMarkovOp P π hπ u) := by
    apply Lp.ext
    have hi : Integrable (u : 𝒳 → ℝ) (P ∘ₘ π) :=
      integrable_comp_invariant hπ ((Lp.memLp u).integrable one_le_two)
    have hae_comp : (toComplexLp π u : 𝒳 → ℂ) =ᵐ[P ∘ₘ π] fun x ↦ (u x : ℂ) := by
      have hdef : P ∘ₘ π = π := hπ.def
      rw [hdef]
      exact toComplexLp_ae_eq π u
    filter_upwards [markovOp_ae_eq P π hπ (toComplexLp π u),
      toComplexLp_ae_eq π (realMarkovOp P π hπ u),
      realMarkovOp_ae_eq P π hπ u, Measure.ae_ae_of_ae_comp hae_comp,
      Measure.ae_integrable_of_integrable_comp hi] with x hx1 hx2 hx3 hcomp _
    rw [hx1, hx2, hx3, integral_congr_ae hcomp, integral_complex_ofReal]
  have hPi : constProj π (toComplexLp π u) = toComplexLp π (realConstProj π u) := by
    apply Lp.ext
    rw [constProj_apply_eq_integral, realConstProj_apply_eq_integral]
    filter_upwards [Lp.coeFn_smul (∫ x, (toComplexLp π u) x ∂π) (constOne π),
      constOne_ae_eq π, toComplexLp_ae_eq π ((∫ x, u x ∂π) • constOneReal π),
      Lp.coeFn_smul (∫ x, u x ∂π) (constOneReal π), constOneReal_ae_eq π]
      with x h1 h2 h3 h4 h5
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, mul_one, h3, h4, Pi.smul_apply, h5, smul_eq_mul,
      mul_one, integral_congr_ae (toComplexLp_ae_eq π u), integral_complex_ofReal]
  rw [sub_apply, sub_apply, map_sub, hP, hPi]

/-- Complexification norm invariance (`main.tex`, line 235): the operator norm of `P - Π` on
`Lp ℂ 2 π` equals its operator norm on the real Hilbert space `Lp ℝ 2 π`. -/
theorem norm_markovOp_sub_constProj_real_eq (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (π : Measure 𝒳) [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    ‖markovOp P π hπ - constProj π‖ = ‖realMarkovOp P π hπ - realConstProj π‖ := by
  set Dℂ := markovOp P π hπ - constProj π
  set Dℝ := realMarkovOp P π hπ - realConstProj π
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Dℝ) fun h ↦ ?_
    set u : Lp ℝ 2 π := Complex.reCLM.compLp h
    set v : Lp ℝ 2 π := Complex.imCLM.compLp h
    have hh : h = toComplexLp π u + Complex.I • toComplexLp π v := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (toComplexLp π u) (Complex.I • toComplexLp π v),
        Lp.coeFn_smul Complex.I (toComplexLp π v),
        Complex.ofRealCLM.coeFn_compLp u, Complex.ofRealCLM.coeFn_compLp v,
        Complex.reCLM.coeFn_compLp h, Complex.imCLM.coeFn_compLp h]
        with x hxadd hxsmul hxu hxv hre him
      rw [hxadd, Pi.add_apply, hxsmul, Pi.smul_apply]
      change h x = (toComplexLp π u : 𝒳 → ℂ) x + Complex.I * (toComplexLp π v : 𝒳 → ℂ) x
      have hu' : (toComplexLp π u : 𝒳 → ℂ) x = (u x : ℂ) := hxu
      have hv' : (toComplexLp π v : 𝒳 → ℂ) x = (v x : ℂ) := hxv
      have hur : u x = (h x).re := hre
      have hvr : v x = (h x).im := him
      rw [hu', hv', hur, hvr, mul_comm Complex.I _, Complex.re_add_im]
    have hD : Dℂ h = toComplexLp π (Dℝ u) + Complex.I • toComplexLp π (Dℝ v) := by
      calc
        Dℂ h = Dℂ (toComplexLp π u + Complex.I • toComplexLp π v) := by rw [← hh]
        _ = Dℂ (toComplexLp π u) + Complex.I • Dℂ (toComplexLp π v) := by rw [map_add, map_smul]
        _ = toComplexLp π (Dℝ u) + Complex.I • toComplexLp π (Dℝ v) := by
          rw [markovOp_sub_constProj_toComplexLp, markovOp_sub_constProj_toComplexLp]
    have hnorm_h : ‖h‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      conv_lhs => rw [hh]
      exact norm_sq_toComplexLp_add_I_smul π u v
    have hsq : ‖Dℂ h‖ ^ 2 ≤ (‖Dℝ‖ * ‖h‖) ^ 2 := by
      rw [hD, norm_sq_toComplexLp_add_I_smul]
      calc
        ‖Dℝ u‖ ^ 2 + ‖Dℝ v‖ ^ 2 ≤ (‖Dℝ‖ * ‖u‖) ^ 2 + (‖Dℝ‖ * ‖v‖) ^ 2 := by
          gcongr
          · exact Dℝ.le_opNorm u
          · exact Dℝ.le_opNorm v
        _ = ‖Dℝ‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
        _ = (‖Dℝ‖ * ‖h‖) ^ 2 := by rw [← hnorm_h]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Dℂ) fun u ↦ ?_
    calc
      ‖Dℝ u‖ = ‖toComplexLp π (Dℝ u)‖ := (norm_toComplexLp π (Dℝ u)).symm
      _ = ‖Dℂ (toComplexLp π u)‖ := by rw [← markovOp_sub_constProj_toComplexLp]
      _ ≤ ‖Dℂ‖ * ‖toComplexLp π u‖ := Dℂ.le_opNorm _
      _ = ‖Dℂ‖ * ‖u‖ := by rw [norm_toComplexLp]

end RealComplexification

section MulOperators

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma memLp_mul_and_norm_le (π : Measure 𝒳)
    {g : 𝒳 → ℂ} (hg : Measurable g) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C)
    (h : Lp ℂ 2 π) :
    MemLp (fun x ↦ g x * h x) 2 π ∧
      eLpNorm (fun x ↦ g x * h x) 2 π ≤ ENNReal.ofReal C * eLpNorm h 2 π := by
  have hm : AEStronglyMeasurable (fun x ↦ g x * h x) π :=
    hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h)
  have hmem := (Lp.memLp h).of_le_mul hm (Eventually.of_forall fun x ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  refine ⟨hmem, ?_⟩
  have hsmul : eLpNorm ((C : ℂ) • (h : 𝒳 → ℂ)) 2 π = ENNReal.ofReal C * eLpNorm h 2 π := by
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hC0]
  rw [← hsmul]
  refine eLpNorm_mono_ae hm (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

omit [MeasurableSpace 𝒳] in
private lemma exists_nonneg_bound {g : 𝒳 → ℂ} (hb : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩

/-- Pointwise multiplication operator `(M_g h)(x) = g(x) h(x)` on `Lp ℂ 2 π` for a bounded
measurable complex-valued observable `g : 𝒳 → ℂ`. -/
def mulOp (π : Measure 𝒳) (g : 𝒳 → ℂ)
    {hg : Measurable g} {hb : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C} :
    Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  let hC := Classical.choose_spec (exists_nonneg_bound hb)
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_mul_and_norm_le π hg hC.1 hC.2 h).1.toLp (fun x ↦ g x * h x)
      map_add' := fun h₁ h₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_and_norm_le π hg hC.1 hC.2 (h₁ + h₂)).1.coeFn_toLp,
          Lp.coeFn_add
            ((memLp_mul_and_norm_le π hg hC.1 hC.2 h₁).1.toLp (fun x ↦ g x * h₁ x))
            ((memLp_mul_and_norm_le π hg hC.1 hC.2 h₂).1.toLp (fun x ↦ g x * h₂ x)),
          (memLp_mul_and_norm_le π hg hC.1 hC.2 h₁).1.coeFn_toLp,
          (memLp_mul_and_norm_le π hg hC.1 hC.2 h₂).1.coeFn_toLp,
          Lp.coeFn_add h₁ h₂] with x hx12 hxadd hx1 hx2 hsum
        rw [hx12, hxadd, Pi.add_apply, hx1, hx2, hsum, Pi.add_apply, mul_add]
      map_smul' := fun c h ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_and_norm_le π hg hC.1 hC.2 (c • h)).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_and_norm_le π hg hC.1 hC.2 h).1.toLp (fun x ↦ g x * h x)),
          (memLp_mul_and_norm_le π hg hC.1 hC.2 h).1.coeFn_toLp,
          Lp.coeFn_smul c h] with x hxc hxsmul hxh hsmul
        simp only [RingHom.id_apply, hxsmul, Pi.smul_apply, smul_eq_mul] at hxc ⊢
        rw [hxc, hxh, hsmul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    (Classical.choose (exists_nonneg_bound hb))
    fun h ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      calc
        (eLpNorm (fun x ↦ g x * h x) 2 π).toReal ≤
            (ENNReal.ofReal (Classical.choose (exists_nonneg_bound hb)) * eLpNorm h 2 π).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h))
            (memLp_mul_and_norm_le π hg hC.1 hC.2 h).2
        _ = Classical.choose (exists_nonneg_bound hb) * (eLpNorm h 2 π).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.1]

/-- Almost-everywhere pointwise representation `(mulOp π g h)(x) = g(x) h(x)`. -/
theorem mulOp_ae_eq (π : Measure 𝒳) (g : 𝒳 → ℂ)
    {hg : Measurable g} {hb : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C} (h : Lp ℂ 2 π) :
    (mulOp π g (hg := hg) (hb := hb) h : 𝒳 → ℂ) =ᵐ[π] fun x ↦ g x * h x := by
  let hC := Classical.choose_spec (exists_nonneg_bound hb)
  exact (memLp_mul_and_norm_le π hg hC.1 hC.2 h).1.coeFn_toLp

/-- Operator norm bound `‖mulOp π g‖ ≤ C` when `0 ≤ C` and `‖g x‖ ≤ C` for all `x`. -/
theorem norm_mulOp_le (π : Measure 𝒳) (g : 𝒳 → ℂ)
    {hg : Measurable g} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖g x‖ ≤ C) :
    ‖mulOp π g (hg := hg) (hb := ⟨C, hC⟩)‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun h ↦ ?_
  rw [Lp.norm_def, Lp.norm_def]
  have hae := mulOp_ae_eq π g (hg := hg) (hb := ⟨C, hC⟩) h
  rw [eLpNorm_congr_ae hae]
  calc
    (eLpNorm (fun x ↦ g x * h x) 2 π).toReal ≤ (ENNReal.ofReal C * eLpNorm h 2 π).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top h))
        (memLp_mul_and_norm_le π hg hC0 hC h).2
    _ = C * (eLpNorm h 2 π).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]

/-- Real-valued specialization `(M_f h)(x) = f(x) h(x)` on `Lp ℂ 2 π` for a bounded measurable
real-valued observable `f : 𝒳 → ℝ`. -/
def realMulOp (π : Measure 𝒳) (f : 𝒳 → ℝ)
    {hf : Measurable f} {hb : ∃ C : ℝ, ∀ x, |f x| ≤ C} :
    Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  mulOp π (fun x ↦ (f x : ℂ)) (hg := Complex.measurable_ofReal.comp hf)
    (hb := let ⟨C, hC⟩ := hb; ⟨C, fun x ↦ by simpa [Complex.norm_real] using hC x⟩)

/-- Almost-everywhere pointwise representation `(realMulOp π f h)(x) = (f x : ℂ) * h x`. -/
theorem realMulOp_ae_eq (π : Measure 𝒳) (f : 𝒳 → ℝ)
    {hf : Measurable f} {hb : ∃ C : ℝ, ∀ x, |f x| ≤ C} (h : Lp ℂ 2 π) :
    (realMulOp π f (hf := hf) (hb := hb) h : 𝒳 → ℂ) =ᵐ[π] fun x ↦ (f x : ℂ) * h x :=
  mulOp_ae_eq π (fun x ↦ (f x : ℂ)) h

/-- Real-valued multiplication operators `realMulOp π f` are self-adjoint on `Lp ℂ 2 π`. -/
theorem isSelfAdjoint_realMulOp (π : Measure 𝒳) (f : 𝒳 → ℝ)
    {hf : Measurable f} {hb : ∃ C : ℝ, ∀ x, |f x| ≤ C} :
    IsSelfAdjoint (realMulOp π f (hf := hf) (hb := hb)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  rw [ContinuousLinearMap.coe_coe, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [realMulOp_ae_eq π f (hf := hf) (hb := hb) u,
    realMulOp_ae_eq π f (hf := hf) (hb := hb) v] with x hxu hxv
  rw [hxu, hxv, RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- Composition of two real multiplication operators multiplies their symbols pointwise. -/
theorem realMulOp_mul_realMulOp (π : Measure 𝒳)
    (f₁ f₂ : 𝒳 → ℝ) {hf₁ : Measurable f₁} {hb₁ : ∃ C : ℝ, ∀ x, |f₁ x| ≤ C}
    {hf₂ : Measurable f₂} {hb₂ : ∃ C : ℝ, ∀ x, |f₂ x| ≤ C}
    {hf₁₂ : Measurable (fun x ↦ f₁ x * f₂ x)}
    {hb₁₂ : ∃ C : ℝ, ∀ x, |f₁ x * f₂ x| ≤ C} :
    realMulOp π f₁ (hf := hf₁) (hb := hb₁) * realMulOp π f₂ (hf := hf₂) (hb := hb₂) =
      realMulOp π (fun x ↦ f₁ x * f₂ x) (hf := hf₁₂) (hb := hb₁₂) := by
  ext h
  change ((realMulOp π f₁ (hf := hf₁) (hb := hb₁)
    (realMulOp π f₂ (hf := hf₂) (hb := hb₂) h) : Lp ℂ 2 π) : 𝒳 → ℂ) =ᵐ[π]
    ((realMulOp π (fun x ↦ f₁ x * f₂ x) (hf := hf₁₂) (hb := hb₁₂) h : Lp ℂ 2 π) : 𝒳 → ℂ)
  filter_upwards [realMulOp_ae_eq π f₁ (hf := hf₁) (hb := hb₁)
      (realMulOp π f₂ (hf := hf₂) (hb := hb₂) h),
    realMulOp_ae_eq π f₂ (hf := hf₂) (hb := hb₂) h,
    realMulOp_ae_eq π (fun x ↦ f₁ x * f₂ x) (hf := hf₁₂) (hb := hb₁₂) h] with x hx1 hx2 hx12
  rw [hx1, hx2, hx12, Complex.ofReal_mul, mul_assoc]

/-- Squaring `M_{exp(θ f / 2)}` yields `M_{exp(θ f)}`. -/
theorem realMulOp_exp_half_sq (π : Measure 𝒳)
    (f : 𝒳 → ℝ) (θ : ℝ)
    {hf_half : Measurable (fun x ↦ Real.exp (θ * f x / 2))}
    {hb_half : ∃ C : ℝ, ∀ x, |Real.exp (θ * f x / 2)| ≤ C}
    {hf_full : Measurable (fun x ↦ Real.exp (θ * f x))}
    {hb_full : ∃ C : ℝ, ∀ x, |Real.exp (θ * f x)| ≤ C} :
    realMulOp π (fun x ↦ Real.exp (θ * f x / 2)) (hf := hf_half) (hb := hb_half) *
        realMulOp π (fun x ↦ Real.exp (θ * f x / 2)) (hf := hf_half) (hb := hb_half) =
      realMulOp π (fun x ↦ Real.exp (θ * f x)) (hf := hf_full) (hb := hb_full) := by
  have heq : (fun x ↦ Real.exp (θ * f x / 2) * Real.exp (θ * f x / 2)) =
      fun x ↦ Real.exp (θ * f x) := by
    ext x
    rw [← Real.exp_add, add_halves]
  have hf_prod : Measurable (fun x ↦ Real.exp (θ * f x / 2) * Real.exp (θ * f x / 2)) := by
    rw [heq]; exact hf_full
  have hb_prod : ∃ C : ℝ, ∀ x, |Real.exp (θ * f x / 2) * Real.exp (θ * f x / 2)| ≤ C := by
    simp_rw [← Real.exp_add, add_halves]
    exact hb_full
  rw [realMulOp_mul_realMulOp π (fun x ↦ Real.exp (θ * f x / 2))
    (fun x ↦ Real.exp (θ * f x / 2)) (hf₁₂ := hf_prod) (hb₁₂ := hb_prod)]
  congr 1

omit [MeasurableSpace 𝒳] in
/-- Boundedness of `x ↦ Real.exp (θ * g x)` for uniformly bounded `g`. -/
theorem bounded_exp_mul {g : 𝒳 → ℝ} (hb : ∃ C : ℝ, ∀ x, |g x| ≤ C) (θ : ℝ) :
    ∃ B : ℝ, ∀ x, |Real.exp (θ * g x)| ≤ B := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨Real.exp (|θ| * C), fun x ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc
    θ * g x ≤ |θ * g x| := le_abs_self _
    _ = |θ| * |g x| := abs_mul θ (g x)
    _ ≤ |θ| * C := mul_le_mul_of_nonneg_left (hC x) (abs_nonneg θ)

omit [MeasurableSpace 𝒳] in
/-- Boundedness of `x ↦ Real.exp (θ * g x / 2)` for uniformly bounded `g`. -/
theorem bounded_exp_mul_half {g : 𝒳 → ℝ} (hb : ∃ C : ℝ, ∀ x, |g x| ≤ C) (θ : ℝ) :
    ∃ B : ℝ, ∀ x, |Real.exp (θ * g x / 2)| ≤ B := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨Real.exp (|θ| * C / 2), fun x ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc
    θ * g x / 2 ≤ |θ * g x / 2| := le_abs_self _
    _ = |θ| * |g x| / 2 := by rw [abs_div, abs_mul]; norm_num
    _ ≤ |θ| * C / 2 := by
      gcongr
      exact hC x

omit [MeasurableSpace 𝒳] in
/-- Upper bound on `|Real.sqrt (m x)|` from a uniform upper bound on `m`. -/
theorem bounded_sqrt_of_bdd {m : 𝒳 → ℝ} (hmb : ∃ C : ℝ, ∀ x, m x ≤ C) :
    ∃ C : ℝ, ∀ x, |Real.sqrt (m x)| ≤ C := by
  obtain ⟨C, hC⟩ := hmb
  exact ⟨Real.sqrt (max C 0), fun x ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((hC x).trans (le_max_left C 0))⟩

omit [MeasurableSpace 𝒳] in
/-- Uniform bound on `|Real.exp (θ * f x / 2)|` when `f x ∈ [a, b]`. -/
theorem bounded_exp_mul_half_of_Icc {a b : ℝ} {f : 𝒳 → ℝ}
    (hf_mem : ∀ x, f x ∈ Set.Icc a b) (θ : ℝ) :
    ∃ C : ℝ, ∀ x, |Real.exp (θ * f x / 2)| ≤ C := by
  refine ⟨Real.exp (|θ| * max |a| |b| / 2), fun x ↦ ?_⟩
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hfx : |f x| ≤ max |a| |b| := abs_le_max_abs_abs (hf_mem x).1 (hf_mem x).2
  calc
    θ * f x / 2 ≤ |θ * f x / 2| := le_abs_self _
    _ = |θ| * |f x| / 2 := by rw [abs_div, abs_mul]; norm_num
    _ ≤ |θ| * max |a| |b| / 2 := by gcongr

end MulOperators

end

end Papers.arxiv_2609_23098
