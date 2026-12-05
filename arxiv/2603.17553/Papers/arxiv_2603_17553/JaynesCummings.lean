module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On dynamical
   semigroup for damped driven Jaynes-Cummings equations", arXiv:2603.17553 (v1),
   https://arxiv.org/abs/2603.17553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17553.Counterexample
public import Papers.arxiv_2603_17553.DissipatorRepair
public import Papers.arxiv_2603_17553.PhotonCutoff
public import TauCeti.Analysis.Semigroups.ExponentialShift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

/-!
# Master Semigroup Generation, Quasi-Contractive Shift, and Non-Vacuity

This module establishes the full well-posedness theory for the damped driven Jaynes–Cummings
master equation $\dot{\rho}(t) = \mathbb{A}\rho(t)$ on `HermitianHS F`:

1. **Exponential-shift generator**: `stronglyContinuousSemigroup_expShift_generator` identifies
   the generator of `S.expShift μ` as `S.generator + ((-μ) • id).toPMap ⊤`.
2. **Unconditional contraction semigroups**: m-dissipativity of $\overline{\mathbb{A}}$,
   contraction semigroup generation, classical solutions on $\mathcal{D}(\overline{\mathbb{A}})$,
   and generalised solutions for every `IsPhysicalJCPumping` operator with $D = 0$ ($\gamma \in
   \mathbb{R}$), $D = D_1 - c I$ ($c \ge 1/2$, $\gamma \ge 0$), and $D = D_{\mathrm{sym}}$
   ($\gamma \ge 0$).
3. **Unshifted basic dissipator $D_1$**: exponential-shift quasi-contraction semigroup of growth
   bound $(\gamma/2, 1)$ for $\gamma \ge 0$ (and $(\gamma(\frac{1}{2} - c), 1)$ for all
   $c \in \mathbb{R}$), paired with a no-go theorem for contraction semigroups when $\gamma > 0$.
4. **Canonical Fock-space non-vacuity**: joint well-posedness instantiations on
   `CanonicalBosonSpace` at $\omega_c = \omega_a = p = \gamma = 1$ with the nonzero rank-one state
   `ketBraDiag canonicalBosonBasis 0 .plus` for $A^e \in \{0, a + a^\dagger, a^\dagger a\}$.

## Source correspondence

Formalizes the corrected semigroup generation and Cauchy-problem well-posedness results
corresponding to `arXiv:2603.17553v1` (`Klas-QQ-60-Ex-S-aa.tex`), Theorem 2.4
and Lemma 2.2 / Remark 2.1, together with the exponential-shift repair for $D_1$.

All results in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_17553

noncomputable section

open Filter Topology
open scoped InnerProductSpace

universe u

section ExpShiftGenerator

private lemma expShift_tendsto_genQuot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (μ : ℝ) {x : X}
    (hx : x ∈ S.domain) :
    Filter.Tendsto (fun t : ℝ ↦ (1 / t) • ((S.expShift μ).realOperator t x - x))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩ + (-μ) • x)) := by
  have hexp_cont : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(μ * t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ Real.exp (-(μ * t))) 0 := by fun_prop
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (-(μ * t))) (-μ) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(μ * t)) (-μ) 0 := by
      have h : HasDerivAt (fun t : ℝ ↦ (-μ) * t) (-μ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-μ)
      simpa [neg_mul] using h
    have hmul : Real.exp (-(μ * 0)) * (-μ) = -μ := by simp
    exact hmul ▸ hlin.exp
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (Real.exp (-(μ * t)) - 1) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-μ)) := by
    simpa [smul_eq_mul, div_eq_inv_mul, mul_comm] using hexp_deriv.tendsto_slope_zero_right
  have hcomb := (hexp_cont.smul (S.generator_tendsto ⟨x, hx⟩)).add
    (hslope.smul (tendsto_const_nhds (x := x)))
  rw [one_smul] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [S.expShift_realOperator_apply_of_nonneg μ t (le_of_lt ht)]
  simp only [div_eq_inv_mul]
  module

/-- The generator of the exponentially shifted semigroup `S.expShift μ` equals
`S.generator + ((-μ) • id).toPMap ⊤`. -/
theorem stronglyContinuousSemigroup_expShift_generator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (μ : ℝ) :
    (S.expShift μ).generator =
      S.generator +
        ((((-μ : ℝ) • ContinuousLinearMap.id ℝ X : X →L[ℝ] X) : X →ₗ[ℝ] X)).toPMap ⊤ := by
  let B : X →L[ℝ] X := (-μ : ℝ) • ContinuousLinearMap.id ℝ X
  have hdom : (S.expShift μ).generator.domain =
      (S.generator + (B : X →ₗ[ℝ] X).toPMap ⊤).domain := by
    rw [LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq,
      (S.expShift μ).generator_domain, S.generator_domain]
    refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hx' := (((S.expShift μ).expShift (-μ)).mem_domain_iff_tendsto x).mpr
        ⟨_, expShift_tendsto_genQuot (S.expShift μ) (-μ) hx⟩
      simpa [S.expShift_expShift μ (-μ)] using hx'
    · exact ((S.expShift μ).mem_domain_iff_tendsto x).mpr ⟨_, expShift_tendsto_genQuot S μ hx⟩
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  have hxS : x ∈ S.domain := by rw [← S.generator_domain]; exact (Submodule.mem_inf.mp hx₂).1
  have hxμ : x ∈ (S.expShift μ).domain := by rw [← (S.expShift μ).generator_domain]; exact hx₁
  have hL : (S.expShift μ).generator ⟨x, hx₁⟩ =
      S.generator ⟨x, by rw [S.generator_domain]; exact hxS⟩ + (-μ) • x :=
    (S.expShift μ).generator_eq_of_tendsto hxμ (expShift_tendsto_genQuot S μ hxS)
  have hR1 : S.generator ⟨x, (Submodule.mem_inf.mp hx₂).1⟩ =
      S.generator ⟨x, by rw [S.generator_domain]; exact hxS⟩ := rfl
  have hR2 : (((B : X →ₗ[ℝ] X).toPMap ⊤) ⟨x, (Submodule.mem_inf.mp hx₂).2⟩ : X) = (-μ) • x :=
    rfl
  change (S.expShift μ).generator ⟨x, hx₁⟩ = (S.generator + (B : X →ₗ[ℝ] X).toPMap ⊤) ⟨x, hx₂⟩
  rw [LinearPMap.add_apply, hL, hR1, hR2]

end ExpShiftGenerator

section UnconditionalContractionSemigroups

private lemma jcGeneratorPMap_zero_eq {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) (ωc ωa p γ : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe1 : IsPolynomialPumping ket Ae) (hAe2 : IsSymmetricPumping ket Ae)
    (hD2 : IsSymmetricDissipator ket 0) :
    jcGeneratorPMap ket ωc ωa p γ Ae 0 hAe1 hAe2 hD2 =
      jcGeneratorPMap ket ωc ωa p 0 Ae 0 hAe1 hAe2 hD2 := by
  have hD0 : dissipatorOnCore ket 0 hD2 = 0 := LinearMap.ext fun _ ↦ HermitianHS.ext (by simp)
  refine LinearPMap.ext (by simp) fun x hx₁ _ ↦ ?_
  let ρ : finiteRankCore ket := ⟨x, hx₁⟩
  change (jcGeneratorPMap ket ωc ωa p γ Ae 0 hAe1 hAe2 hD2 ρ : HermitianHS F) =
    (jcGeneratorPMap ket ωc ωa p 0 Ae 0 hAe1 hAe2 hD2 ρ : HermitianHS F)
  simp [jcGeneratorPMap_apply, hD0]

private lemma jcGeneratorPMap_congr_dissipator {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p γ : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe1 : IsPolynomialPumping ket Ae) (hAe2 : IsSymmetricPumping ket Ae)
    {D₁ D₂ : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket} (hD : D₁ = D₂)
    (hD12 : IsSymmetricDissipator ket D₁) (hD22 : IsSymmetricDissipator ket D₂) :
    jcGeneratorPMap ket ωc ωa p γ Ae D₁ hAe1 hAe2 hD12 =
      jcGeneratorPMap ket ωc ωa p γ Ae D₂ hAe1 hAe2 hD22 := by
  subst hD; rfl

/-- Unconditional m-dissipativity of the closure of `jcGeneratorPMap` for physical pumping `Ae` and
zero dissipator `D = 0` (for any real coupling `γ`). -/
theorem isMDissipative_jcGeneratorPMap_closure_zero {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p γ : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) (hAe : IsPhysicalJCPumping ket Ae) :
    TauCeti.Semigroups.IsMDissipative
      (jcGeneratorPMap ket ωc ωa p γ Ae 0 hAe.isPolynomialPumping hAe.isSymmetricPumping
        (isSymmetricDissipator_zero ket)).closure := by
  rw [jcGeneratorPMap_zero_eq]
  exact isMDissipative_jcGeneratorPMap_closure ket ωc ωa p 0 Ae 0 hAe.isPolynomialPumping
    hAe.isSymmetricPumping (isPolynomialDissipator_zero ket) (isSymmetricDissipator_zero ket)
    (isNonposDissipator_zero ket) le_rfl (inner_jcGeneratorPMap_adjoint_zero_nonpos ket ωc ωa p 0
      Ae hAe (isSymmetricDissipator_zero ket))

/-- Unconditional contraction semigroup generation, classical solutions on `D(Ā)`, and
generalised solutions for physical pumping `Ae` and zero dissipator `D = 0` (any `γ : ℝ`). -/
theorem exists_contractionSemigroup_jcGeneratorPMap_zero {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p γ : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket)) (hAe : IsPhysicalJCPumping ket Ae) :
    ∃ U : TauCeti.Semigroups.ContractionSemigroup (HermitianHS F),
      U.toStronglyContinuousSemigroup.generator =
        (jcGeneratorPMap ket ωc ωa p γ Ae 0 hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_zero ket)).closure ∧
      (∀ ρ₀ : (jcGeneratorPMap ket ωc ωa p γ Ae 0 hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_zero ket)).closure.domain,
        TauCeti.Semigroups.IsClassicalSolution
          (jcGeneratorPMap ket ωc ωa p γ Ae 0 hAe.isPolynomialPumping hAe.isSymmetricPumping
            (isSymmetricDissipator_zero ket)).closure (ρ₀ : HermitianHS F)
          (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t (ρ₀ : HermitianHS F))) ∧
      (∀ (ρ₀ : HermitianHS F) (t : ℝ), 0 ≤ t →
        ‖U.toStronglyContinuousSemigroup.realOperator t ρ₀‖ ≤ ‖ρ₀‖) ∧
      (∀ ρ₀ : HermitianHS F,
        IsGeneralisedSolution ket ωc ωa p γ Ae 0 hAe.isPolynomialPumping
          hAe.isSymmetricPumping (isPolynomialDissipator_zero ket) (isSymmetricDissipator_zero ket)
          (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t ρ₀)) := by
  obtain ⟨U, hU_gen, hU_cl, hU_norm, _⟩ := exists_contractionSemigroup_jcGeneratorPMap ket ωc ωa p 0
    Ae 0 hAe.isPolynomialPumping hAe.isSymmetricPumping (isPolynomialDissipator_zero ket)
    (isSymmetricDissipator_zero ket) (isNonposDissipator_zero ket) le_rfl
    (inner_jcGeneratorPMap_adjoint_zero_nonpos ket ωc ωa p 0 Ae hAe
      (isSymmetricDissipator_zero ket))
  have hAeq := jcGeneratorPMap_zero_eq ket ωc ωa p γ Ae hAe.isPolynomialPumping
    hAe.isSymmetricPumping (isSymmetricDissipator_zero ket)
  have hU_gen' : U.toStronglyContinuousSemigroup.generator =
      (jcGeneratorPMap ket ωc ωa p γ Ae 0 hAe.isPolynomialPumping hAe.isSymmetricPumping
        (isSymmetricDissipator_zero ket)).closure := by rw [hAeq]; exact hU_gen
  refine ⟨U, hU_gen', fun ρ₀ ↦ ?_, hU_norm, fun ρ₀ ↦ isGeneralisedSolution_semigroup_orbit ket
    ωc ωa p γ Ae 0 hAe.isPolynomialPumping hAe.isSymmetricPumping (isPolynomialDissipator_zero ket)
    (isSymmetricDissipator_zero ket) U.toStronglyContinuousSemigroup hU_gen' ρ₀⟩
  have hdom : (ρ₀ : HermitianHS F) ∈ (jcGeneratorPMap ket ωc ωa p 0 Ae 0 hAe.isPolynomialPumping
      hAe.isSymmetricPumping (isSymmetricDissipator_zero ket)).closure.domain := by
    rw [← hAeq]; exact ρ₀.2
  simpa only [hAeq] using hU_cl ⟨(ρ₀ : HermitianHS F), hdom⟩

/-- Unconditional m-dissipativity of the closure of `jcGeneratorPMap` for physical pumping `Ae` and
shifted basic dissipator `D₁ - c I` whenever `1 / 2 ≤ c` and `0 ≤ γ`. -/
theorem isMDissipative_jcGeneratorPMap_closure_shiftedBasicDissipator {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (ωc ωa p γ c : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe : IsPhysicalJCPumping ket Ae) (hc : 1 / 2 ≤ c) (hγ : 0 ≤ γ) :
    TauCeti.Semigroups.IsMDissipative
      (jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
        hAe.isPolynomialPumping hAe.isSymmetricPumping
        (isSymmetricDissipator_shiftedBasicDissipator ket c)).closure :=
  isMDissipative_jcGeneratorPMap_closure ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
    hAe.isPolynomialPumping hAe.isSymmetricPumping
    (isPolynomialDissipator_shiftedBasicDissipator ket c)
    (isSymmetricDissipator_shiftedBasicDissipator ket c)
    (isNonposDissipator_shiftedBasicDissipator_of_half_le ket hc) hγ
    (inner_jcGeneratorPMap_adjoint_shiftedBasicDissipator_nonpos ket ωc ωa p γ c Ae hAe
      (isSymmetricDissipator_shiftedBasicDissipator ket c) hc hγ)

/-- Unconditional contraction semigroup generation and well-posedness for physical pumping `Ae`
and shifted basic dissipator `D₁ - c I` whenever `1 / 2 ≤ c` and `0 ≤ γ`. -/
theorem exists_contractionSemigroup_jcGeneratorPMap_shiftedBasicDissipator {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (ωc ωa p γ c : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe : IsPhysicalJCPumping ket Ae) (hc : 1 / 2 ≤ c) (hγ : 0 ≤ γ) :
    ∃ U : TauCeti.Semigroups.ContractionSemigroup (HermitianHS F),
      U.toStronglyContinuousSemigroup.generator =
        (jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_shiftedBasicDissipator ket c)).closure ∧
      (∀ ρ₀ : (jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_shiftedBasicDissipator ket c)).closure.domain,
        TauCeti.Semigroups.IsClassicalSolution
          (jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
            hAe.isPolynomialPumping hAe.isSymmetricPumping
            (isSymmetricDissipator_shiftedBasicDissipator ket c)).closure (ρ₀ : HermitianHS F)
          (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t (ρ₀ : HermitianHS F))) ∧
      (∀ (ρ₀ : HermitianHS F) (t : ℝ), 0 ≤ t →
        ‖U.toStronglyContinuousSemigroup.realOperator t ρ₀‖ ≤ ‖ρ₀‖) ∧
      (∀ ρ₀ : HermitianHS F,
        IsGeneralisedSolution ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isPolynomialDissipator_shiftedBasicDissipator ket c)
          (isSymmetricDissipator_shiftedBasicDissipator ket c)
          (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t ρ₀)) :=
  exists_contractionSemigroup_jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
    hAe.isPolynomialPumping hAe.isSymmetricPumping
    (isPolynomialDissipator_shiftedBasicDissipator ket c)
    (isSymmetricDissipator_shiftedBasicDissipator ket c)
    (isNonposDissipator_shiftedBasicDissipator_of_half_le ket hc) hγ
    (inner_jcGeneratorPMap_adjoint_shiftedBasicDissipator_nonpos ket ωc ωa p γ c Ae hAe
      (isSymmetricDissipator_shiftedBasicDissipator ket c) hc hγ)

/-- Unconditional m-dissipativity of the closure of `jcGeneratorPMap` for physical pumping `Ae` and
symmetric dissipator `D_sym = D₁ + D_{a†}` whenever `0 ≤ γ`. -/
theorem isMDissipative_jcGeneratorPMap_closure_symmetricDissipator {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (ωc ωa p γ : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe : IsPhysicalJCPumping ket Ae) (hγ : 0 ≤ γ) :
    TauCeti.Semigroups.IsMDissipative
      (jcGeneratorPMap ket ωc ωa p γ Ae (symmetricDissipator ket)
        hAe.isPolynomialPumping hAe.isSymmetricPumping
        (isSymmetricDissipator_symmetricDissipator ket)).closure :=
  isMDissipative_jcGeneratorPMap_closure ket ωc ωa p γ Ae (symmetricDissipator ket)
    hAe.isPolynomialPumping hAe.isSymmetricPumping (isPolynomialDissipator_symmetricDissipator ket)
    (isSymmetricDissipator_symmetricDissipator ket) (isNonposDissipator_symmetricDissipator ket) hγ
    (inner_jcGeneratorPMap_adjoint_symmetricDissipator_nonpos ket ωc ωa p γ Ae hAe
      (isSymmetricDissipator_symmetricDissipator ket) hγ)

/-- Unconditional contraction semigroup generation and well-posedness for physical pumping `Ae`
and symmetric dissipator `D_sym = D₁ + D_{a†}` whenever `0 ≤ γ`. -/
theorem exists_contractionSemigroup_jcGeneratorPMap_symmetricDissipator {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (ωc ωa p γ : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe : IsPhysicalJCPumping ket Ae) (hγ : 0 ≤ γ) :
    ∃ U : TauCeti.Semigroups.ContractionSemigroup (HermitianHS F),
      U.toStronglyContinuousSemigroup.generator =
        (jcGeneratorPMap ket ωc ωa p γ Ae (symmetricDissipator ket)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_symmetricDissipator ket)).closure ∧
      (∀ ρ₀ : (jcGeneratorPMap ket ωc ωa p γ Ae (symmetricDissipator ket)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_symmetricDissipator ket)).closure.domain,
        TauCeti.Semigroups.IsClassicalSolution
          (jcGeneratorPMap ket ωc ωa p γ Ae (symmetricDissipator ket)
            hAe.isPolynomialPumping hAe.isSymmetricPumping
            (isSymmetricDissipator_symmetricDissipator ket)).closure (ρ₀ : HermitianHS F)
          (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t (ρ₀ : HermitianHS F))) ∧
      (∀ (ρ₀ : HermitianHS F) (t : ℝ), 0 ≤ t →
        ‖U.toStronglyContinuousSemigroup.realOperator t ρ₀‖ ≤ ‖ρ₀‖) ∧
      (∀ ρ₀ : HermitianHS F,
        IsGeneralisedSolution ket ωc ωa p γ Ae (symmetricDissipator ket)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isPolynomialDissipator_symmetricDissipator ket)
          (isSymmetricDissipator_symmetricDissipator ket)
          (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t ρ₀)) :=
  exists_contractionSemigroup_jcGeneratorPMap ket ωc ωa p γ Ae (symmetricDissipator ket)
    hAe.isPolynomialPumping hAe.isSymmetricPumping (isPolynomialDissipator_symmetricDissipator ket)
    (isSymmetricDissipator_symmetricDissipator ket) (isNonposDissipator_symmetricDissipator ket) hγ
    (inner_jcGeneratorPMap_adjoint_symmetricDissipator_nonpos ket ωc ωa p γ Ae hAe
      (isSymmetricDissipator_symmetricDissipator ket) hγ)

end UnconditionalContractionSemigroups

section BasicDissipatorQuasiContractionAndObstruction

private lemma dissipatorOnCore_shiftedBasicDissipator_eq_half {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (c : ℝ) (ρ : finiteRankCore ket) :
    dissipatorOnCore ket (shiftedBasicDissipator ket c)
        (isSymmetricDissipator_shiftedBasicDissipator ket c) ρ =
      dissipatorOnCore ket (shiftedBasicDissipator ket (1 / 2))
        (isSymmetricDissipator_shiftedBasicDissipator ket (1 / 2)) ρ +
        (1 / 2 - c) • (ρ : HermitianHS F) := by
  apply HermitianHS.ext
  rw [HermitianHS.toHilbertSchmidtOp_add, HermitianHS.toHilbertSchmidtOp_smul,
    toHilbertSchmidtOp_dissipatorOnCore, toHilbertSchmidtOp_dissipatorOnCore,
    shiftedBasicDissipator_apply, shiftedBasicDissipator_apply, Submodule.coe_sub,
    Submodule.coe_sub, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
    coe_toComplexCore]
  have h1 : (((1 / 2 : ℝ) : ℂ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have h2 : (((1 / 2 - c : ℝ) : ℂ) : ℂ) • ρ.1.toHilbertSchmidtOp =
      ((1 / 2 : ℂ) - (c : ℂ)) • ρ.1.toHilbertSchmidtOp := by push_cast; rfl
  rw [h2, sub_smul, h1]; abel

/-- Strongly continuous quasi-contraction semigroup for `shiftedBasicDissipator ket c` at any
real shift `c : ℝ` and `0 ≤ γ`, obtained by exponentially shifting the `c = 1 / 2` contraction
semigroup. -/
theorem exists_semigroup_jcGeneratorPMap_shiftedBasicDissipator {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (ωc ωa p γ c : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe : IsPhysicalJCPumping ket Ae) (hγ : 0 ≤ γ) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup (HermitianHS F),
      S.generator =
        (jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_shiftedBasicDissipator ket c)).closure ∧
      S.HasGrowthBound (γ * (1 / 2 - c)) 1 ∧
      (∀ (ρ₀ : HermitianHS F) (t : ℝ), 0 ≤ t →
        ‖S.realOperator t ρ₀‖ ≤ Real.exp (γ * (1 / 2 - c) * t) * ‖ρ₀‖) ∧
      (∀ ρ₀ : (jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_shiftedBasicDissipator ket c)).closure.domain,
        TauCeti.Semigroups.IsClassicalSolution
          (jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
            hAe.isPolynomialPumping hAe.isSymmetricPumping
            (isSymmetricDissipator_shiftedBasicDissipator ket c)).closure (ρ₀ : HermitianHS F)
          (fun t ↦ S.realOperator t (ρ₀ : HermitianHS F))) ∧
      (∀ ρ₀ : HermitianHS F,
        IsGeneralisedSolution ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isPolynomialDissipator_shiftedBasicDissipator ket c)
          (isSymmetricDissipator_shiftedBasicDissipator ket c)
          (fun t ↦ S.realOperator t ρ₀)) := by
  let A_half := jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket (1 / 2))
    hAe.isPolynomialPumping hAe.isSymmetricPumping
    (isSymmetricDissipator_shiftedBasicDissipator ket (1 / 2))
  let A_c := jcGeneratorPMap ket ωc ωa p γ Ae (shiftedBasicDissipator ket c)
    hAe.isPolynomialPumping hAe.isSymmetricPumping
    (isSymmetricDissipator_shiftedBasicDissipator ket c)
  obtain ⟨U, hU_gen, _, _, _⟩ :=
    exists_contractionSemigroup_jcGeneratorPMap_shiftedBasicDissipator ket ωc ωa p γ (1 / 2)
      Ae hAe le_rfl hγ
  let μ : ℝ := -(γ * (1 / 2 - c))
  let S := U.toStronglyContinuousSemigroup.expShift μ
  let B : HermitianHS F →L[ℝ] HermitianHS F :=
    (γ * (1 / 2 - c)) • ContinuousLinearMap.id ℝ (HermitianHS F)
  have hAc_eq : A_c = A_half + (B : HermitianHS F →ₗ[ℝ] HermitianHS F).toPMap ⊤ := by
    refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
    · rw [LinearPMap.add_domain, LinearMap.toPMap_domain, inf_top_eq,
        jcGeneratorPMap_domain, jcGeneratorPMap_domain]
    · let ρ : finiteRankCore ket := ⟨x, hx₁⟩
      have hAc : (A_c ⟨x, hx₁⟩ : HermitianHS F) = A_c ρ := rfl
      have hAh : (A_half ⟨x, (Submodule.mem_inf.mp hx₂).1⟩ : HermitianHS F) = A_half ρ := rfl
      have hBx : (((B : HermitianHS F →ₗ[ℝ] HermitianHS F).toPMap ⊤)
          ⟨x, (Submodule.mem_inf.mp hx₂).2⟩ : HermitianHS F) = (γ * (1 / 2 - c)) • x := rfl
      change (A_c ⟨x, hx₁⟩ : HermitianHS F) =
        (A_half ⟨x, (Submodule.mem_inf.mp hx₂).1⟩ : HermitianHS F) +
          (((B : HermitianHS F →ₗ[ℝ] HermitianHS F).toPMap ⊤)
            ⟨x, (Submodule.mem_inf.mp hx₂).2⟩ : HermitianHS F)
      rw [hAc, hAh, hBx]
      dsimp only [A_c, A_half]
      rw [jcGeneratorPMap_apply, jcGeneratorPMap_apply,
        dissipatorOnCore_shiftedBasicDissipator_eq_half, smul_add, smul_smul]
      abel
  have hS_gen : S.generator = A_c.closure := by
    rw [stronglyContinuousSemigroup_expShift_generator, hU_gen]
    have hnegμ : -μ = γ * (1 / 2 - c) := by dsimp [μ]; ring
    rw [hnegμ]
    change A_half.closure + B.toPMap ⊤ = A_c.closure
    rw [hAc_eq, LinearPMap.closure_add_toPMap_top]
  have hb : S.HasGrowthBound (γ * (1 / 2 - c)) 1 := by
    have hb0 := U.hasGrowthBound.expShift (lambda := μ)
    have hμ : 0 - μ = γ * (1 / 2 - c) := by dsimp [μ]; ring
    rwa [hμ] at hb0
  refine ⟨S, hS_gen, hb, fun ρ₀ t ht ↦ ?_, fun ρ₀ ↦ ?_,
    fun ρ₀ ↦ isGeneralisedSolution_semigroup_orbit ket ωc ωa p γ Ae
      (shiftedBasicDissipator ket c) hAe.isPolynomialPumping hAe.isSymmetricPumping
      (isPolynomialDissipator_shiftedBasicDissipator ket c)
      (isSymmetricDissipator_shiftedBasicDissipator ket c) S hS_gen ρ₀⟩
  · calc ‖S.realOperator t ρ₀‖
        ≤ ‖S.realOperator t‖ * ‖ρ₀‖ := (S.realOperator t).le_opNorm ρ₀
      _ ≤ (1 * Real.exp (γ * (1 / 2 - c) * t)) * ‖ρ₀‖ :=
          mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg ρ₀)
      _ = Real.exp (γ * (1 / 2 - c) * t) * ‖ρ₀‖ := by rw [one_mul]
  · have hmem : (ρ₀ : HermitianHS F) ∈ S.domain := by
      rw [← S.generator_domain, hS_gen]; exact ρ₀.2
    simpa only [hS_gen] using S.isClassicalSolution_realOperator ⟨(ρ₀ : HermitianHS F), hmem⟩

/-- Strongly continuous quasi-contraction semigroup of growth bound `(γ / 2, 1)` for the
unshifted basic dissipator `D₁ = basicDissipator ket` when `0 ≤ γ`. -/
theorem exists_semigroup_jcGeneratorPMap_basicDissipator {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (ωc ωa p γ : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe : IsPhysicalJCPumping ket Ae) (hγ : 0 ≤ γ) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup (HermitianHS F),
      S.generator =
        (jcGeneratorPMap ket ωc ωa p γ Ae (basicDissipator ket)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_basicDissipator ket)).closure ∧
      S.HasGrowthBound (γ / 2) 1 ∧
      (∀ (ρ₀ : HermitianHS F) (t : ℝ), 0 ≤ t →
        ‖S.realOperator t ρ₀‖ ≤ Real.exp ((γ / 2) * t) * ‖ρ₀‖) ∧
      (∀ ρ₀ : (jcGeneratorPMap ket ωc ωa p γ Ae (basicDissipator ket)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isSymmetricDissipator_basicDissipator ket)).closure.domain,
        TauCeti.Semigroups.IsClassicalSolution
          (jcGeneratorPMap ket ωc ωa p γ Ae (basicDissipator ket)
            hAe.isPolynomialPumping hAe.isSymmetricPumping
            (isSymmetricDissipator_basicDissipator ket)).closure (ρ₀ : HermitianHS F)
          (fun t ↦ S.realOperator t (ρ₀ : HermitianHS F))) ∧
      (∀ ρ₀ : HermitianHS F,
        IsGeneralisedSolution ket ωc ωa p γ Ae (basicDissipator ket)
          hAe.isPolynomialPumping hAe.isSymmetricPumping
          (isPolynomialDissipator_basicDissipator ket)
          (isSymmetricDissipator_basicDissipator ket)
          (fun t ↦ S.realOperator t ρ₀)) := by
  have hDeq : shiftedBasicDissipator ket 0 = basicDissipator ket :=
    LinearMap.ext fun T ↦ by simp [shiftedBasicDissipator_apply]
  have hAeq := jcGeneratorPMap_congr_dissipator ket ωc ωa p γ Ae hAe.isPolynomialPumping
    hAe.isSymmetricPumping hDeq (isSymmetricDissipator_shiftedBasicDissipator ket 0)
    (isSymmetricDissipator_basicDissipator ket)
  obtain ⟨S, hS_gen, hb, hnorm, _, _⟩ :=
    exists_semigroup_jcGeneratorPMap_shiftedBasicDissipator ket ωc ωa p γ 0 Ae hAe hγ
  have hS_gen' : S.generator =
      (jcGeneratorPMap ket ωc ωa p γ Ae (basicDissipator ket) hAe.isPolynomialPumping
        hAe.isSymmetricPumping (isSymmetricDissipator_basicDissipator ket)).closure := by
    rw [← hAeq]; exact hS_gen
  have hγ2 : γ * (1 / 2 - 0) = γ / 2 := by ring
  rw [hγ2] at hb hnorm
  refine ⟨S, hS_gen', hb, hnorm, fun ρ₀ ↦ ?_,
    fun ρ₀ ↦ isGeneralisedSolution_semigroup_orbit ket ωc ωa p γ Ae (basicDissipator ket)
      hAe.isPolynomialPumping hAe.isSymmetricPumping (isPolynomialDissipator_basicDissipator ket)
      (isSymmetricDissipator_basicDissipator ket) S hS_gen' ρ₀⟩
  have hmem : (ρ₀ : HermitianHS F) ∈ S.domain := by
    rw [← S.generator_domain, hS_gen']; exact ρ₀.2
  simpa only [hS_gen'] using S.isClassicalSolution_realOperator ⟨(ρ₀ : HermitianHS F), hmem⟩

/-- Impossibility of contraction semigroup generation for the unshifted basic dissipator `D₁`:
for any polynomial symmetric pumping `Ae` and `0 < γ`, `A₁` is not dissipative, `A₁.closure` is not
m-dissipative, and `A₁.closure` generates no contraction semigroup on `HermitianHS F`. -/
theorem not_contractionSemigroup_jcGeneratorPMap_basicDissipator {F : Type u}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)
    (ωc ωa p γ : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (hAe1 : IsPolynomialPumping ket Ae) (hAe2 : IsSymmetricPumping ket Ae) (hγ : 0 < γ) :
    ¬ TauCeti.Semigroups.IsDissipative
        (jcGeneratorPMap ket ωc ωa p γ Ae (basicDissipator ket)
          hAe1 hAe2 (isSymmetricDissipator_basicDissipator ket)) ∧
      ¬ TauCeti.Semigroups.IsMDissipative
        (jcGeneratorPMap ket ωc ωa p γ Ae (basicDissipator ket)
          hAe1 hAe2 (isSymmetricDissipator_basicDissipator ket)).closure ∧
      ¬ ∃ U : TauCeti.Semigroups.ContractionSemigroup (HermitianHS F),
          U.toStronglyContinuousSemigroup.generator =
            (jcGeneratorPMap ket ωc ωa p γ Ae (basicDissipator ket)
              hAe1 hAe2 (isSymmetricDissipator_basicDissipator ket)).closure := by
  let A₁ := jcGeneratorPMap ket ωc ωa p γ Ae (basicDissipator ket)
    hAe1 hAe2 (isSymmetricDissipator_basicDissipator ket)
  let ρ := rampCounterexampleState ket
  have hρ_dom : (ρ : HermitianHS F) ∈ A₁.domain := ρ.2
  have hval : ⟪(ρ : HermitianHS F), A₁ ⟨(ρ : HermitianHS F), hρ_dom⟩⟫_ℝ = γ := by
    change ⟪(ρ : HermitianHS F), A₁ ρ⟫_ℝ = γ
    rw [jcGeneratorPMap_apply, inner_add_right, real_inner_smul_right,
      inner_liouvillianOnCore_self, inner_basicDissipator_rampCounterexampleState_eq_one,
      zero_add, mul_one]
  have hnotA₁ : ¬ TauCeti.Semigroups.IsDissipative A₁ := by
    intro hdiss
    have hle := (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos A₁).mp hdiss
      ⟨(ρ : HermitianHS F), hρ_dom⟩
    rw [real_inner_comm, hval] at hle
    exact not_lt_of_ge hle hγ
  have hnotCl : ¬ TauCeti.Semigroups.IsDissipative A₁.closure := by
    intro hdiss
    have hle := (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos A₁.closure).mp hdiss
      ⟨(ρ : HermitianHS F), A₁.le_closure.1 hρ_dom⟩
    have happ : A₁.closure ⟨(ρ : HermitianHS F), A₁.le_closure.1 hρ_dom⟩ =
        A₁ ⟨(ρ : HermitianHS F), hρ_dom⟩ := (A₁.le_closure.2 rfl).symm
    rw [real_inner_comm, happ, hval] at hle
    exact not_lt_of_ge hle hγ
  have hd : Dense (A₁.domain : Set (HermitianHS F)) :=
    dense_jcGeneratorPMap_domain ket ωc ωa p γ Ae (basicDissipator ket) hAe1 hAe2
      (isSymmetricDissipator_basicDissipator ket)
  have hc : A₁.IsClosable :=
    isClosable_jcGeneratorPMap ket ωc ωa p γ Ae (basicDissipator ket) hAe1 hAe2
      (isSymmetricDissipator_basicDissipator ket) (isPolynomialDissipator_basicDissipator ket)
  exact ⟨hnotA₁, fun hm ↦ hnotCl ((isMDissipative_closure_iff_isDissipative_adjoint hd hc).mp hm).1,
    fun hex ↦ hnotCl ((exists_contractionSemigroup_closure_iff hd hc).mp hex).1⟩

end BasicDissipatorQuasiContractionAndObstruction

section CanonicalBosonSpaceNonVacuity

open TauCeti.Semigroups

/-- Every diagonal ket-bra basis state `ketBraDiag ket n s` is nonzero. -/
theorem ketBraDiag_ne_zero {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (ket : HilbertBasis ℕ ℂ F) (n : ℕ) (s : SpinSign) :
    ketBraDiag ket n s ≠ 0 := by
  intro h0
  have h1 : ‖ketBraDiag ket n s‖ = 1 := by
    rw [HermitianHS.norm_def, toHilbertSchmidtOp_ketBraDiag, norm_ketBraOp]
  rw [h0, norm_zero] at h1
  norm_num at h1

private lemma isPhysicalJCPumping_canonical_cases
    (Ae : Module.End ℂ ↥(finiteKetSubmodule canonicalBosonBasis))
    (h : Ae = 0 ∨ Ae = evalBosonPoly canonicalBosonBasis (bpAnnihil + bpCreate) ∨
      Ae = numberOp canonicalBosonBasis) :
    IsPhysicalJCPumping canonicalBosonBasis Ae := by
  rcases h with rfl | rfl | rfl
  · exact isPhysicalJCPumping_zero canonicalBosonBasis
  · exact isPhysicalJCPumping_annihil_add_create canonicalBosonBasis
  · exact isPhysicalJCPumping_numberOp canonicalBosonBasis

private lemma ketBraDiag_mem_jcGeneratorPMap_closure_domain {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F) (ωc ωa p γ : ℝ)
    (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket)
    (hAe1 : IsPolynomialPumping ket Ae) (hAe2 : IsSymmetricPumping ket Ae)
    (hD2 : IsSymmetricDissipator ket D) (n : ℕ) (s : SpinSign) :
    ketBraDiag ket n s ∈
      (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2).closure.domain :=
  (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2).le_closure.1
    (by rw [jcGeneratorPMap_domain]; exact ketBraDiag_mem_finiteRankCore ket n s)

/-- Joint non-vacuity and well-posedness on `CanonicalBosonSpace` at `ωc = ωa = p = γ = 1` for
`D = symmetricDissipator canonicalBosonBasis` and `Ae ∈ {0, a + a†, a† a}`. -/
theorem canonicalBosonSpace_symmetricDissipator_wellPosed :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 ∧
      ketBraDiag canonicalBosonBasis 0 .plus ≠ 0 ∧
      ∀ Ae : Module.End ℂ ↥(finiteKetSubmodule canonicalBosonBasis),
        (Ae = 0 ∨ Ae = evalBosonPoly canonicalBosonBasis (bpAnnihil + bpCreate) ∨
          Ae = numberOp canonicalBosonBasis) →
        ∃ hAe : IsPhysicalJCPumping canonicalBosonBasis Ae,
          let A_sym := jcGeneratorPMap canonicalBosonBasis 1 1 1 1 Ae
            (symmetricDissipator canonicalBosonBasis) hAe.isPolynomialPumping
            hAe.isSymmetricPumping (isSymmetricDissipator_symmetricDissipator canonicalBosonBasis)
          IsMDissipative A_sym.closure ∧
            ketBraDiag canonicalBosonBasis 0 .plus ∈ A_sym.closure.domain ∧
            ∃ U : ContractionSemigroup (HermitianHS CanonicalBosonSpace),
              U.toStronglyContinuousSemigroup.generator = A_sym.closure ∧
              (∀ ρ₀ : A_sym.closure.domain, IsClassicalSolution A_sym.closure ρ₀
                (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t ρ₀)) ∧
              (∀ (ρ₀ : HermitianHS CanonicalBosonSpace) (t : ℝ), 0 ≤ t →
                ‖U.toStronglyContinuousSemigroup.realOperator t ρ₀‖ ≤ ‖ρ₀‖) ∧
              (∀ ρ₀, IsGeneralisedSolution canonicalBosonBasis 1 1 1 1 Ae
                (symmetricDissipator canonicalBosonBasis) hAe.isPolynomialPumping
                hAe.isSymmetricPumping (isPolynomialDissipator_symmetricDissipator _)
                (isSymmetricDissipator_symmetricDissipator _)
                (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t ρ₀)) := by
  refine ⟨one_pos, one_pos, one_ne_zero, one_pos, ketBraDiag_ne_zero _ 0 .plus, fun Ae hc ↦ ?_⟩
  have hAe := isPhysicalJCPumping_canonical_cases Ae hc
  exact ⟨hAe, isMDissipative_jcGeneratorPMap_closure_symmetricDissipator _ 1 1 1 1 Ae hAe
      zero_le_one,
    ketBraDiag_mem_jcGeneratorPMap_closure_domain _ 1 1 1 1 Ae _ _ _ _ 0 .plus,
    exists_contractionSemigroup_jcGeneratorPMap_symmetricDissipator _ 1 1 1 1 Ae hAe zero_le_one⟩

/-- Joint non-vacuity and well-posedness on `CanonicalBosonSpace` at `ωc = ωa = p = γ = 1` for
`D = shiftedBasicDissipator canonicalBosonBasis (1 / 2)` and `Ae ∈ {0, a + a†, a† a}`. -/
theorem canonicalBosonSpace_shiftedBasicDissipator_wellPosed :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 ∧
      ketBraDiag canonicalBosonBasis 0 .plus ≠ 0 ∧
      ∀ Ae : Module.End ℂ ↥(finiteKetSubmodule canonicalBosonBasis),
        (Ae = 0 ∨ Ae = evalBosonPoly canonicalBosonBasis (bpAnnihil + bpCreate) ∨
          Ae = numberOp canonicalBosonBasis) →
        ∃ hAe : IsPhysicalJCPumping canonicalBosonBasis Ae,
          let A_half := jcGeneratorPMap canonicalBosonBasis 1 1 1 1 Ae
            (shiftedBasicDissipator canonicalBosonBasis (1 / 2)) hAe.isPolynomialPumping
            hAe.isSymmetricPumping
            (isSymmetricDissipator_shiftedBasicDissipator canonicalBosonBasis (1 / 2))
          IsMDissipative A_half.closure ∧
            ketBraDiag canonicalBosonBasis 0 .plus ∈ A_half.closure.domain ∧
            ∃ U : ContractionSemigroup (HermitianHS CanonicalBosonSpace),
              U.toStronglyContinuousSemigroup.generator = A_half.closure ∧
              (∀ ρ₀ : A_half.closure.domain, IsClassicalSolution A_half.closure ρ₀
                (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t ρ₀)) ∧
              (∀ (ρ₀ : HermitianHS CanonicalBosonSpace) (t : ℝ), 0 ≤ t →
                ‖U.toStronglyContinuousSemigroup.realOperator t ρ₀‖ ≤ ‖ρ₀‖) ∧
              (∀ ρ₀, IsGeneralisedSolution canonicalBosonBasis 1 1 1 1 Ae
                (shiftedBasicDissipator canonicalBosonBasis (1 / 2))
                hAe.isPolynomialPumping hAe.isSymmetricPumping
                (isPolynomialDissipator_shiftedBasicDissipator _ (1 / 2))
                (isSymmetricDissipator_shiftedBasicDissipator _ (1 / 2))
                (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t ρ₀)) := by
  refine ⟨one_pos, one_pos, one_ne_zero, one_pos, ketBraDiag_ne_zero _ 0 .plus, fun Ae hc ↦ ?_⟩
  have hAe := isPhysicalJCPumping_canonical_cases Ae hc
  exact ⟨hAe, isMDissipative_jcGeneratorPMap_closure_shiftedBasicDissipator _ 1 1 1 1 (1 / 2) Ae
      hAe le_rfl zero_le_one,
    ketBraDiag_mem_jcGeneratorPMap_closure_domain _ 1 1 1 1 Ae _ _ _ _ 0 .plus,
    exists_contractionSemigroup_jcGeneratorPMap_shiftedBasicDissipator _ 1 1 1 1 (1 / 2) Ae hAe
      le_rfl zero_le_one⟩

/-- Joint non-vacuity and well-posedness on `CanonicalBosonSpace` at `ωc = ωa = p = γ = 1` for
the zero dissipator `D = 0` and `Ae ∈ {0, a + a†, a† a}`. -/
theorem canonicalBosonSpace_zeroDissipator_wellPosed :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 ∧
      ketBraDiag canonicalBosonBasis 0 .plus ≠ 0 ∧
      ∀ Ae : Module.End ℂ ↥(finiteKetSubmodule canonicalBosonBasis),
        (Ae = 0 ∨ Ae = evalBosonPoly canonicalBosonBasis (bpAnnihil + bpCreate) ∨
          Ae = numberOp canonicalBosonBasis) →
        ∃ hAe : IsPhysicalJCPumping canonicalBosonBasis Ae,
          let A_zero := jcGeneratorPMap canonicalBosonBasis 1 1 1 1 Ae 0 hAe.isPolynomialPumping
            hAe.isSymmetricPumping (isSymmetricDissipator_zero canonicalBosonBasis)
          IsMDissipative A_zero.closure ∧
            ketBraDiag canonicalBosonBasis 0 .plus ∈ A_zero.closure.domain ∧
            ∃ U : ContractionSemigroup (HermitianHS CanonicalBosonSpace),
              U.toStronglyContinuousSemigroup.generator = A_zero.closure ∧
              (∀ ρ₀ : A_zero.closure.domain, IsClassicalSolution A_zero.closure ρ₀
                (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t ρ₀)) ∧
              (∀ (ρ₀ : HermitianHS CanonicalBosonSpace) (t : ℝ), 0 ≤ t →
                ‖U.toStronglyContinuousSemigroup.realOperator t ρ₀‖ ≤ ‖ρ₀‖) ∧
              (∀ ρ₀, IsGeneralisedSolution canonicalBosonBasis 1 1 1 1 Ae 0
                hAe.isPolynomialPumping hAe.isSymmetricPumping (isPolynomialDissipator_zero _)
                (isSymmetricDissipator_zero _)
                (fun t ↦ U.toStronglyContinuousSemigroup.realOperator t ρ₀)) := by
  refine ⟨one_pos, one_pos, one_ne_zero, one_pos, ketBraDiag_ne_zero _ 0 .plus, fun Ae hc ↦ ?_⟩
  have hAe := isPhysicalJCPumping_canonical_cases Ae hc
  exact ⟨hAe, isMDissipative_jcGeneratorPMap_closure_zero _ 1 1 1 1 Ae hAe,
    ketBraDiag_mem_jcGeneratorPMap_closure_domain _ 1 1 1 1 Ae 0 _ _ _ 0 .plus,
    exists_contractionSemigroup_jcGeneratorPMap_zero _ 1 1 1 1 Ae hAe⟩

/-- Joint non-vacuity for the unshifted basic dissipator `D₁` on `CanonicalBosonSpace` at
`ωc = ωa = p = γ = 1` and `Ae ∈ {0, a + a†, a† a}`: `A₁.closure` generates a quasi-contractive
`C₀`-semigroup of growth bound `(1 / 2, 1)` while contraction generation fails. -/
theorem canonicalBosonSpace_basicDissipator_wellPosed :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧ (0 : ℝ) < 1 ∧
      ketBraDiag canonicalBosonBasis 0 .plus ≠ 0 ∧
      ∀ Ae : Module.End ℂ ↥(finiteKetSubmodule canonicalBosonBasis),
        (Ae = 0 ∨ Ae = evalBosonPoly canonicalBosonBasis (bpAnnihil + bpCreate) ∨
          Ae = numberOp canonicalBosonBasis) →
        ∃ hAe : IsPhysicalJCPumping canonicalBosonBasis Ae,
          let A₁ := jcGeneratorPMap canonicalBosonBasis 1 1 1 1 Ae
            (basicDissipator canonicalBosonBasis) hAe.isPolynomialPumping hAe.isSymmetricPumping
            (isSymmetricDissipator_basicDissipator canonicalBosonBasis)
          ketBraDiag canonicalBosonBasis 0 .plus ∈ A₁.closure.domain ∧
            (¬ IsDissipative A₁ ∧ ¬ IsMDissipative A₁.closure ∧
              ¬ ∃ U : ContractionSemigroup (HermitianHS CanonicalBosonSpace),
                  U.toStronglyContinuousSemigroup.generator = A₁.closure) ∧
            ∃ S : StronglyContinuousSemigroup (HermitianHS CanonicalBosonSpace),
              S.generator = A₁.closure ∧ S.HasGrowthBound (1 / 2 : ℝ) 1 ∧
              (∀ (ρ₀ : HermitianHS CanonicalBosonSpace) (t : ℝ), 0 ≤ t →
                ‖S.realOperator t ρ₀‖ ≤ Real.exp ((1 / 2 : ℝ) * t) * ‖ρ₀‖) ∧
              (∀ ρ₀ : A₁.closure.domain, IsClassicalSolution A₁.closure ρ₀
                (fun t ↦ S.realOperator t ρ₀)) ∧
              (∀ ρ₀, IsGeneralisedSolution canonicalBosonBasis 1 1 1 1 Ae
                (basicDissipator canonicalBosonBasis) hAe.isPolynomialPumping
                hAe.isSymmetricPumping (isPolynomialDissipator_basicDissipator _)
                (isSymmetricDissipator_basicDissipator _) (fun t ↦ S.realOperator t ρ₀)) := by
  refine ⟨one_pos, one_pos, one_ne_zero, one_pos, ketBraDiag_ne_zero _ 0 .plus, fun Ae hc ↦ ?_⟩
  have hAe := isPhysicalJCPumping_canonical_cases Ae hc
  exact ⟨hAe, ketBraDiag_mem_jcGeneratorPMap_closure_domain _ 1 1 1 1 Ae _ _ _ _ 0 .plus,
    not_contractionSemigroup_jcGeneratorPMap_basicDissipator _ 1 1 1 1 Ae
      hAe.isPolynomialPumping hAe.isSymmetricPumping one_pos,
    exists_semigroup_jcGeneratorPMap_basicDissipator _ 1 1 1 1 Ae hAe zero_le_one⟩

end CanonicalBosonSpaceNonVacuity

end

end Papers.arxiv_2603_17553
