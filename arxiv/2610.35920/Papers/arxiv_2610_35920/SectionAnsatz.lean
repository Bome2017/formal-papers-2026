module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Yang Eng, "Geometric priors for
   single-patch neural Calabi--Yau metrics on the quintic: a conservative fixed-$ψ$ Ablation
   study", arXiv:2610.35920, https://arxiv.org/abs/2610.35920, DOI:
   https://doi.org/10.1088/2632-2153/ae7494. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: D Yang Eng
- Title: "Geometric priors for single-patch neural Calabi-Yau metrics on the quintic:
  a conservative fixed-ψ Ablation study"
- Source: arXiv:2610.35920 (v1), https://arxiv.org/abs/2610.35920
  (2026 Mach. Learn.: Sci. Technol. 7 035049, DOI: 10.1088/2632-2153/ae7494)
- Copyright (c) 2026 D Yang Eng. Licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer of warranties: the source work is provided "as is" without warranties of
  any kind, as set out in Section 5 of CC BY 4.0.
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from
  the mathematical formulations in the source paper.
- Non-endorsement notice: nothing in this adaptation implies endorsement by the
  original author or licensor.
-/

public import Papers.arxiv_2610_35920.DworkQuintic

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Algebraic Section-Pure Potential Ansatz, Hypersurface Section Dimension, and Bergman Positivity

Formalization under standard Lean axioms of the degree-$k$ monomial section space, quintic
hypersurface section quotient dimensions, Gram Hermitian parameterization $H = A A^\dagger$,
section-pure Kähler potential $K_{\mathrm{sec}}(z) = \log(s(z)^\dagger H s(z))$, projective
chart-transition covariance, closed-form Bergman Hessian, and universal Kähler positivity from
D Yang Eng, *Geometric priors for single-patch neural Calabi–Yau metrics on the quintic: a
conservative fixed-$\psi$ Ablation study* (`arXiv:2610.35920v1`, Sections 3.3–3.4 and Section 4.5):

1. **Homogeneous multi-indices and stars-and-bars counting**: `homogExponents k` has cardinality
   `(k + 4).choose 4` ($1, 5, 35, 210$ at $k = 0, 1, 3, 6$) and is nonempty for every $k$.
2. **Ambient homogeneous finrank and quintic section quotient**: defines `quinticSectionSubmodule`,
   characterizes the homogeneous ideal intersection for $k < 5$ and $5 \le k$, and proves its
   dimension is `(k + 4).choose 4` for $k < 5$ ($35$ at $k = 3$) and
   `(k + 4).choose 4 - (k - 1).choose 4` for $5 \le k$ ($205$ at $k = 6$) for every $\psi$.
3. **Monomial sections, Gram matrix, and section-pure potential**: defines `monomialSection`,
   `sectionVec`, `gramHermitian`, `sectionQuadForm`, and `sectionPotential`, proving
   $s(\lambda z) = \lambda^k s(z)$, positive semidefiniteness/definiteness of $A A^\dagger$, and
   $K_{\mathrm{sec}}(\lambda z) = K_{\mathrm{sec}}(z) + 2 k \log |\lambda|$.
4. **Affine section potential, chart transition, Bergman Hessian, and positivity**: defines
   `affineSectionPotential` and `affineSectionDeriv`, proving smoothness, Hermitian/Kähler
   symmetries, chart-transition covariance, the closed-form Bergman quotient Hessian, and strict
   positivity of `complexHessian`, `inducedMetric`, and `potentialEta` for $1 \le k$ and `H.PosDef`.

## Main declarations

- `homogExponents`, `homogExponents_def`, `mem_homogExponents_iff`, `mem_homogExponents_iff_degree`,
  `card_homogExponents`, `card_homogExponents_zero`, `card_homogExponents_one`,
  `card_homogExponents_three`, `card_homogExponents_six`, `nonempty_homogExponents`
- `finrank_homogeneousSubmodule_fin_five`, `finrank_homogeneousSubmodule_fin_five_three`,
  `finrank_homogeneousSubmodule_fin_five_six`, `quinticSectionSubmodule`,
  `quinticSectionSubmodule_def`, `dworkQuinticPoly_ne_zero`,
  `homogeneousSubmodule_inf_span_dworkQuinticPoly_of_lt_five`, `mulDworkQuinticPolyEquiv`,
  `coe_mulDworkQuinticPolyEquiv_apply`, `finrank_quinticSectionSubmodule_of_lt_five`,
  `finrank_quinticSectionSubmodule_three`, `finrank_quinticSectionSubmodule_of_five_le`,
  `finrank_quinticSectionSubmodule_six`
- `monomialSection`, `monomialSection_def`, `monomialSection_eq_aeval_monomial`,
  `monomialSection_zero`, `monomialSection_single`, `monomialSection_affineLift`,
  `monomialSection_smul`, `sectionVec`, `sectionVec_def`, `sectionVec_apply`, `sectionVec_smul`,
  `sectionVec_ne_zero`, `gramHermitian`, `gramHermitian_def`, `gramHermitian_isHermitian`,
  `gramHermitian_posSemidef`, `gramHermitian_posDef_of_isUnit`, `gramHermitian_one`,
  `sectionQuadForm`, `sectionQuadForm_def`, `ofReal_sectionQuadForm_eq`, `sectionQuadForm_nonneg`,
  `sectionQuadForm_pos`, `sectionQuadForm_one_eq_sum_norm_pow`, `sectionQuadForm_smul`,
  `sectionPotential`, `sectionPotential_def`, `sectionPotential_smul`,
  `sectionPotential_smul_of_posDef`
- `affineSectionPotential`, `affineSectionPotential_def`,
  `sectionPotential_eq_affineSectionPotential_add_log`, `contDiffAt_affineSectionPotential`,
  `complexHessian_affineSectionPotential_isHermitian`,
  `complexHessian_affineSectionPotential_wirtDel_comm`, `contDiffAt_affineChartCoords_affineLift`,
  `complexHessian_affineSectionPotential_chartTransition`, `affineSectionDeriv`,
  `affineSectionDeriv_def`, `affineSectionDeriv_apply`, `affineSectionDeriv_eq`,
  `complexHessian_affineSectionPotential_apply`, `complexHessian_affineSectionPotential_posDef`,
  `inducedMetric_affineSectionPotential_posDef`, `potentialEta_affineSectionPotential_pos`

## Source correspondence

- `\label{sec:methodology}` (`methodology_section.tex`, Sections 3.3–3.4, lines 71–133):
  `homogExponents`, `card_homogExponents`, `card_homogExponents_three`, `quinticSectionSubmodule`,
  `finrank_quinticSectionSubmodule_three`, `finrank_quinticSectionSubmodule_six`, `monomialSection`,
  `sectionVec`, `gramHermitian`, `sectionQuadForm`, `sectionPotential`,
  `sectionPotential_smul_of_posDef`, `affineSectionPotential`,
  `complexHessian_affineSectionPotential_chartTransition`, `affineSectionDeriv`,
  `complexHessian_affineSectionPotential_apply`, `complexHessian_affineSectionPotential_posDef`,
  `inducedMetric_affineSectionPotential_posDef`, `potentialEta_affineSectionPotential_pos`.
- `\label{sec:results-supplementary-controls}` (`results_section.tex`, Section 4.5, lines 126, 140):
  `gramHermitian_one`, `sectionQuadForm_one_eq_sum_norm_pow`, `card_homogExponents_six`,
  `finrank_homogeneousSubmodule_fin_five_six`, `finrank_quinticSectionSubmodule_six`.
-/

@[expose] public section

namespace Papers.arxiv_2610_35920

open Finset Matrix MvPolynomial Topology
open scoped ComplexOrder ContDiff Matrix

/-! ### 1. Degree-$k$ Homogeneous Multi-Indices and Stars-and-Bars Counting -/

section HomogExponents

/-- Degree-`k` multi-indices `α : Fin 5 →₀ ℕ` in five homogeneous variables with `∑ i, α i = k`. -/
def homogExponents (k : ℕ) : Finset (Fin 5 →₀ ℕ) := (Finset.univ : Finset (Fin 5)).finsuppAntidiag k

/-- Definitional unfolding of `homogExponents`. -/
theorem homogExponents_def (k : ℕ) :
    homogExponents k = (Finset.univ : Finset (Fin 5)).finsuppAntidiag k := rfl

/-- Membership in `homogExponents k` holds iff the five exponents sum to `k`. -/
@[simp, grind =] theorem mem_homogExponents_iff {k : ℕ} {α : Fin 5 →₀ ℕ} :
    α ∈ homogExponents k ↔ ∑ i : Fin 5, α i = k := by simp [homogExponents_def]

/-- Characterization of `homogExponents k` via `Finsupp.degree`. -/
theorem mem_homogExponents_iff_degree {k : ℕ} {α : Fin 5 →₀ ℕ} :
    α ∈ homogExponents k ↔ α.degree = k := by rw [mem_homogExponents_iff, Finsupp.degree_eq_sum]

/-- **Stars-and-bars count** `#(homogExponents k) = (k + 4).choose 4`. -/
@[simp, grind =] theorem card_homogExponents (k : ℕ) :
    (homogExponents k).card = (k + 4).choose 4 := by
  rw [homogExponents_def, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ,
    Fintype.card_fin, show 5 + k - 1 = k + 4 by omega, ← Nat.choose_symm_add]

/-- At degree `k = 0`, `homogExponents 0` has `1` element. -/
theorem card_homogExponents_zero : (homogExponents 0).card = 1 := by
  rw [card_homogExponents]; decide

/-- At degree `k = 1`, `homogExponents 1` has `5` elements. -/
theorem card_homogExponents_one : (homogExponents 1).card = 5 := by rw [card_homogExponents]; decide

/-- At degree `k = 3`, `homogExponents 3` has `35` elements (`binom(7, 4) = 35`). -/
theorem card_homogExponents_three : (homogExponents 3).card = 35 := by
  rw [card_homogExponents]; decide

/-- At degree `k = 6`, `homogExponents 6` has `210` elements (`binom(10, 4) = 210`). -/
theorem card_homogExponents_six : (homogExponents 6).card = 210 := by
  rw [card_homogExponents]; decide

/-- For every degree `k : ℕ`, `homogExponents k` is nonempty. -/
theorem nonempty_homogExponents (k : ℕ) : (homogExponents k).Nonempty :=
  ⟨Finsupp.single 0 k, by simp⟩

end HomogExponents

/-! ### 2. Ambient Homogeneous Polynomial Finrank and Quintic Hypersurface Section Quotient -/

section QuinticSectionQuotient

/-- Dimension `(k + 4).choose 4` of degree-`k` homogeneous polynomials in five variables. -/
theorem finrank_homogeneousSubmodule_fin_five (k : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k) = (k + 4).choose 4 := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
    show 5 + k - 1 = k + 4 by omega, ← Nat.choose_symm_add]

/-- Ambient degree-`3` homogeneous polynomials in five variables have dimension `35`. -/
theorem finrank_homogeneousSubmodule_fin_five_three :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ 3) = 35 := by
  rw [finrank_homogeneousSubmodule_fin_five]; decide

/-- Ambient degree-`6` homogeneous polynomials in five variables have dimension `210`. -/
theorem finrank_homogeneousSubmodule_fin_five_six :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ 6) = 210 := by
  rw [finrank_homogeneousSubmodule_fin_five]; decide

/-- Degree-`k` algebraic section space on the Dwork quintic hypersurface `Q_ψ = 0`, realized in
`MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {dworkQuinticPoly ψ}`. -/
noncomputable def quinticSectionSubmodule (ψ : ℂ) (k : ℕ) :
    Submodule ℂ (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {dworkQuinticPoly ψ}) :=
  (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k).map
    (Ideal.Quotient.mkₐ ℂ (Ideal.span {dworkQuinticPoly ψ})).toLinearMap

/-- Definitional unfolding of `quinticSectionSubmodule`. -/
theorem quinticSectionSubmodule_def (ψ : ℂ) (k : ℕ) :
    quinticSectionSubmodule ψ k =
      (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k).map
        (Ideal.Quotient.mkₐ ℂ (Ideal.span {dworkQuinticPoly ψ})).toLinearMap := rfl

/-- For every `ψ : ℂ`, `dworkQuinticPoly ψ` is nonzero in `MvPolynomial (Fin 5) ℂ`. -/
theorem dworkQuinticPoly_ne_zero (ψ : ℂ) : dworkQuinticPoly ψ ≠ 0 := fun h0 ↦ by
  let z : Fin 5 → ℂ := ![1, 0, 0, 0, 0]
  have heval0 : dworkQuinticEval ψ z = 0 := by rw [dworkQuinticEval_def, h0, map_zero]
  have heval1 : dworkQuinticEval ψ z = 1 := by
    rw [dworkQuinticEval_eq, Fin.sum_univ_five, Fin.prod_univ_five]; simp [z]
  exact one_ne_zero (heval1.symm.trans heval0)

private lemma homogeneousComponent_dworkQuinticPoly_mul (ψ : ℂ) (k : ℕ)
    (r : MvPolynomial (Fin 5) ℂ) :
    MvPolynomial.homogeneousComponent k (dworkQuinticPoly ψ * r) =
      if 5 ≤ k then dworkQuinticPoly ψ * MvPolynomial.homogeneousComponent (k - 5) r else 0 := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent r]
  rw [Finset.mul_sum, map_sum]
  have hterm (m : ℕ) :
      MvPolynomial.homogeneousComponent k
          (dworkQuinticPoly ψ * MvPolynomial.homogeneousComponent m r) =
        if k = 5 + m then dworkQuinticPoly ψ * MvPolynomial.homogeneousComponent m r else 0 :=
    MvPolynomial.homogeneousComponent_of_mem
      ((isHomogeneous_dworkQuinticPoly ψ).mul (MvPolynomial.homogeneousComponent_isHomogeneous m r))
  simp_rw [hterm]
  split_ifs with hk
  · by_cases hmem : k - 5 ∈ Finset.range (r.totalDegree + 1)
    · rw [Finset.sum_eq_single (k - 5)]
      · split_ifs <;> first | rfl | omega
      · intro m _ hm; split_ifs <;> first | rfl | omega
      · intro hnot; exact absurd hmem hnot
    · have hlt : r.totalDegree < k - 5 := by rw [Finset.mem_range, not_lt] at hmem; omega
      rw [Finset.sum_eq_zero, MvPolynomial.homogeneousComponent_eq_zero (k - 5) r hlt, mul_zero]
      intro m hm; rw [Finset.mem_range] at hm; split_ifs <;> first | rfl | omega
  · refine Finset.sum_eq_zero fun m _ ↦ ?_; split_ifs <;> first | rfl | omega

/-- For degrees `k < 5`, no nonzero degree-`k` homogeneous polynomial lies in
`Ideal.span {dworkQuinticPoly ψ}`. -/
theorem homogeneousSubmodule_inf_span_dworkQuinticPoly_of_lt_five {k : ℕ} (hk : k < 5) (ψ : ℂ) :
    MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k ⊓
      (Ideal.span {dworkQuinticPoly ψ}).restrictScalars ℂ = ⊥ := by
  rw [eq_bot_iff]; intro p hp
  rw [Submodule.mem_inf, MvPolynomial.mem_homogeneousSubmodule, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton] at hp
  obtain ⟨hp_hom, r, rfl⟩ := hp
  have hcomp := homogeneousComponent_dworkQuinticPoly_mul ψ k r
  have hnot : ¬ 5 ≤ k := by omega
  simp only [MvPolynomial.homogeneousComponent_eq_self hp_hom, hnot, ↓reduceIte] at hcomp
  rw [Submodule.mem_bot]; exact hcomp

/-- For `5 ≤ k`, multiplication by `dworkQuinticPoly ψ` is a `ℂ`-linear isomorphism onto the
degree-`k` homogeneous part of `Ideal.span {dworkQuinticPoly ψ}`. -/
noncomputable def mulDworkQuinticPolyEquiv {k : ℕ} (hk : 5 ≤ k) (ψ : ℂ) :
    MvPolynomial.homogeneousSubmodule (Fin 5) ℂ (k - 5) ≃ₗ[ℂ]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k ⊓
        (Ideal.span {dworkQuinticPoly ψ}).restrictScalars ℂ) :=
  let f : MvPolynomial.homogeneousSubmodule (Fin 5) ℂ (k - 5) →ₗ[ℂ]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k ⊓
        (Ideal.span {dworkQuinticPoly ψ}).restrictScalars ℂ) :=
    { toFun := fun q ↦ ⟨dworkQuinticPoly ψ * q.1, Submodule.mem_inf.mpr ⟨by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hmul := (isHomogeneous_dworkQuinticPoly ψ).mul q.2
        rwa [show 5 + (k - 5) = k by omega] at hmul, by
        rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton]; exact ⟨q.1, rfl⟩⟩⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (mul_add _ q₁.1 q₂.1)
      map_smul' := fun c q ↦ Subtype.ext (mul_smul_comm c (dworkQuinticPoly ψ) q.1) }
  LinearEquiv.ofBijective f
    ⟨fun q₁ q₂ h ↦ Subtype.ext <|
        mul_right_injective₀ (dworkQuinticPoly_ne_zero ψ) (congrArg Subtype.val h),
      fun ⟨p, hp⟩ ↦ by
        rw [Submodule.mem_inf, MvPolynomial.mem_homogeneousSubmodule,
          Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at hp
        obtain ⟨hp_hom, r, rfl⟩ := hp
        refine ⟨⟨MvPolynomial.homogeneousComponent (k - 5) r,
            MvPolynomial.homogeneousComponent_mem (k - 5) r⟩, Subtype.ext ?_⟩
        have hcomp := homogeneousComponent_dworkQuinticPoly_mul ψ k r
        simp only [MvPolynomial.homogeneousComponent_eq_self hp_hom, hk, ↓reduceIte] at hcomp
        exact hcomp.symm⟩

@[simp, grind =] theorem coe_mulDworkQuinticPolyEquiv_apply {k : ℕ} (hk : 5 ≤ k) (ψ : ℂ)
    (q : MvPolynomial.homogeneousSubmodule (Fin 5) ℂ (k - 5)) :
    ((mulDworkQuinticPolyEquiv hk ψ q :
        ↥(MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k ⊓
          (Ideal.span {dworkQuinticPoly ψ}).restrictScalars ℂ)) :
      MvPolynomial (Fin 5) ℂ) = dworkQuinticPoly ψ * q.1 := rfl

private lemma finrank_quinticSectionSubmodule_add_finrank_inf (ψ : ℂ) (k : ℕ) :
    Module.finrank ℂ (quinticSectionSubmodule ψ k) +
      Module.finrank ℂ
        ↥(MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k ⊓
          (Ideal.span {dworkQuinticPoly ψ}).restrictScalars ℂ) = (k + 4).choose 4 := by
  let V := MvPolynomial.homogeneousSubmodule (Fin 5) ℂ k
  let I := Ideal.span {dworkQuinticPoly ψ}
  let f : V →ₗ[ℂ] MvPolynomial (Fin 5) ℂ ⧸ I :=
    (Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp V.subtype
  have hrange : LinearMap.range f = quinticSectionSubmodule ψ k := by
    rw [quinticSectionSubmodule_def, LinearMap.range_comp, Submodule.range_subtype]
  have hmap : Submodule.map V.subtype (LinearMap.ker f) = V ⊓ I.restrictScalars ℂ := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      Submodule.restrictScalars_mem, f, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun ⟨q, hqI, hqp⟩ ↦ ⟨hqp ▸ q.2, hqp ▸ hqI⟩, fun ⟨hpV, hpI⟩ ↦ ⟨⟨p, hpV⟩, hpI, rfl⟩⟩
  have hker : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ ↥(V ⊓ I.restrictScalars ℂ) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective V.subtype V.injective_subtype (LinearMap.ker f)).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rwa [hrange, hker, finrank_homogeneousSubmodule_fin_five k] at hrn

/-- For degrees `k < 5` and every `ψ : ℂ`, `quinticSectionSubmodule ψ k` has full dimension
`(k + 4).choose 4`. -/
theorem finrank_quinticSectionSubmodule_of_lt_five {k : ℕ} (hk : k < 5) (ψ : ℂ) :
    Module.finrank ℂ (quinticSectionSubmodule ψ k) = (k + 4).choose 4 := by
  have hsum := finrank_quinticSectionSubmodule_add_finrank_inf ψ k
  rwa [homogeneousSubmodule_inf_span_dworkQuinticPoly_of_lt_five hk ψ, finrank_bot,
    add_zero] at hsum

/-- At degree `k = 3`, `quinticSectionSubmodule ψ 3` has dimension `35` for every `ψ : ℂ`. -/
theorem finrank_quinticSectionSubmodule_three (ψ : ℂ) :
    Module.finrank ℂ (quinticSectionSubmodule ψ 3) = 35 := by
  rw [finrank_quinticSectionSubmodule_of_lt_five (by decide : 3 < 5) ψ]; decide

/-- For degrees `5 ≤ k` and every `ψ : ℂ`, `quinticSectionSubmodule ψ k` has dimension
`(k + 4).choose 4 - (k - 1).choose 4`. -/
theorem finrank_quinticSectionSubmodule_of_five_le {k : ℕ} (hk : 5 ≤ k) (ψ : ℂ) :
    Module.finrank ℂ (quinticSectionSubmodule ψ k) = (k + 4).choose 4 - (k - 1).choose 4 := by
  have hsum := finrank_quinticSectionSubmodule_add_finrank_inf ψ k
  rw [← (mulDworkQuinticPolyEquiv hk ψ).finrank_eq, finrank_homogeneousSubmodule_fin_five (k - 5),
    show k - 5 + 4 = k - 1 by omega] at hsum
  omega

/-- At degree `k = 6`, `quinticSectionSubmodule ψ 6` has `205 = 210 - 5` independent sections. -/
theorem finrank_quinticSectionSubmodule_six (ψ : ℂ) :
    Module.finrank ℂ (quinticSectionSubmodule ψ 6) = 205 := by
  rw [finrank_quinticSectionSubmodule_of_five_le (by decide : 5 ≤ 6) ψ]; decide

end QuinticSectionQuotient

/-! ### 3. Monomial Section Vector, Gram Hermitian Matrix, and Section-Pure Potential -/

section SectionPotential

/-- Monomial section `s_α(z) = ∏_{i = 0}^4 z_i^{α_i}` evaluated at `z : Fin 5 → ℂ`. -/
noncomputable def monomialSection (α : Fin 5 →₀ ℕ) (z : Fin 5 → ℂ) : ℂ := ∏ i : Fin 5, z i ^ α i

/-- Definitional unfolding of `monomialSection`. -/
theorem monomialSection_def (α : Fin 5 →₀ ℕ) (z : Fin 5 → ℂ) :
    monomialSection α z = ∏ i : Fin 5, z i ^ α i := rfl

/-- Identification of `monomialSection α z` with polynomial evaluation of `monomial α 1`. -/
theorem monomialSection_eq_aeval_monomial (α : Fin 5 →₀ ℕ) (z : Fin 5 → ℂ) :
    monomialSection α z = MvPolynomial.aeval z (MvPolynomial.monomial α 1) := by
  rw [monomialSection_def, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]

@[simp, grind =] theorem monomialSection_zero (z : Fin 5 → ℂ) : monomialSection 0 z = 1 := by
  simp [monomialSection_def]

/-- Pure-power specialization `monomialSection (Finsupp.single i m) z = z i ^ m`. -/
@[simp, grind =] theorem monomialSection_single (i : Fin 5) (m : ℕ) (z : Fin 5 → ℂ) :
    monomialSection (Finsupp.single i m) z = z i ^ m := by
  rw [monomialSection_def, Finset.prod_eq_single i]
  · rw [Finsupp.single_eq_same]
  · intro j _ hji; rw [Finsupp.single_eq_of_ne hji, pow_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- In the `i₀`-th affine lift, `monomialSection α` evaluates to `∏ j, w j ^ α (i₀.succAbove j)`. -/
theorem monomialSection_affineLift (α : Fin 5 →₀ ℕ) (i₀ : Fin 5) (w : Fin 4 → ℂ) :
    monomialSection α (affineLift i₀ w) = ∏ j : Fin 4, w j ^ α (i₀.succAbove j) := by
  rw [monomialSection_def, Fin.prod_univ_succAbove _ i₀, affineLift_same, one_pow, one_mul]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [affineLift_succAbove]

/-- Homogeneous rescaling `monomialSection α (c • z) = c ^ (∑ i, α i) * monomialSection α z`. -/
theorem monomialSection_smul (α : Fin 5 →₀ ℕ) (c : ℂ) (z : Fin 5 → ℂ) :
    monomialSection α (c • z) = c ^ (∑ i : Fin 5, α i) * monomialSection α z := by
  simp only [monomialSection_def, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- The vector `s(z) : homogExponents k → ℂ` of all degree-`k` homogeneous monomial sections. -/
noncomputable def sectionVec (k : ℕ) (z : Fin 5 → ℂ) : homogExponents k → ℂ :=
  fun α ↦ monomialSection α.1 z

/-- Definitional unfolding of `sectionVec`. -/
theorem sectionVec_def (k : ℕ) (z : Fin 5 → ℂ) :
    sectionVec k z = fun α ↦ monomialSection α.1 z := rfl

@[simp, grind =] theorem sectionVec_apply (k : ℕ) (z : Fin 5 → ℂ) (α : homogExponents k) :
    sectionVec k z α = monomialSection α.1 z := rfl

/-- Projective rescaling law `s(c • z) = c ^ k • s(z)` for the degree-`k` section vector. -/
theorem sectionVec_smul (k : ℕ) (c : ℂ) (z : Fin 5 → ℂ) :
    sectionVec k (c • z) = c ^ k • sectionVec k z := by
  ext α
  rw [sectionVec_apply, Pi.smul_apply, smul_eq_mul, sectionVec_apply, monomialSection_smul,
    mem_homogExponents_iff.mp α.2]

/-- Base-point-freeness: for every `k : ℕ` and nonzero `z ≠ 0` in `ℂ⁵`, `sectionVec k z ≠ 0`. -/
theorem sectionVec_ne_zero (k : ℕ) {z : Fin 5 → ℂ} (hz : z ≠ 0) : sectionVec k z ≠ 0 := by
  obtain ⟨i, hzi⟩ : ∃ i : Fin 5, z i ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (funext hall)
  intro h0
  have hval := congr_fun h0 ⟨Finsupp.single i k, by simp⟩
  simp only [sectionVec_apply, monomialSection_single, Pi.zero_apply] at hval
  exact pow_ne_zero k hzi hval

/-- Gram Hermitian parameterization `H = A * Aᴴ` associated to a learnable complex matrix `A`. -/
noncomputable def gramHermitian {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := A * Aᴴ

/-- Definitional unfolding of `gramHermitian`. -/
theorem gramHermitian_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    gramHermitian A = A * Aᴴ := rfl

/-- For every square complex matrix `A`, `gramHermitian A = A * Aᴴ` is Hermitian. -/
theorem gramHermitian_isHermitian {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (gramHermitian A).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self A

/-- For every square complex matrix `A`, `gramHermitian A = A * Aᴴ` is positive semidefinite. -/
theorem gramHermitian_posSemidef {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (gramHermitian A).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A

/-- Whenever `IsUnit A`, `gramHermitian A = A * Aᴴ` is strictly positive definite. -/
theorem gramHermitian_posDef_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsUnit A) : (gramHermitian A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (gramHermitian_isHermitian A) fun v hv ↦ ?_
  obtain ⟨u, rfl⟩ := hA
  let w : ι → ℂ := (u : Matrix ι ι ℂ)ᴴ.mulVec v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| by
    have hleft : (↑u⁻¹ : Matrix ι ι ℂ)ᴴ * (u : Matrix ι ι ℂ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    calc v = (1 : Matrix ι ι ℂ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((↑u⁻¹ : Matrix ι ι ℂ)ᴴ * (u : Matrix ι ι ℂ)ᴴ).mulVec v := by rw [hleft]
      _ = (↑u⁻¹ : Matrix ι ι ℂ)ᴴ.mulVec w := (Matrix.mulVec_mulVec v _ _).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  obtain ⟨k₀, hwk₀⟩ : ∃ k₀ : ι, w k₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hw_ne (funext hall)
  have hquad : star v ⬝ᵥ (gramHermitian (u : Matrix ι ι ℂ)).mulVec v =
      ((∑ k : ι, ‖w k‖ ^ 2 : ℝ) : ℂ) := by
    rw [gramHermitian_def, ← Matrix.mulVec_mulVec]; change star v ⬝ᵥ (u : Matrix ι ι ℂ).mulVec w = _
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.ofReal_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwk : (∑ i : ι, star (v i) * ((u : Matrix ι ι ℂ) i k * w k)) = star (w k) * w k := by
      simp only [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
        star_star, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hwk, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hquad]; exact RCLike.ofReal_pos.mpr (Finset.sum_pos' (fun k _ ↦ sq_nonneg ‖w k‖)
    ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (norm_pos_iff.mpr hwk₀)⟩)

@[simp, grind =] theorem gramHermitian_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    gramHermitian (1 : Matrix ι ι ℂ) = 1 := by
  rw [gramHermitian_def, Matrix.conjTranspose_one, Matrix.mul_one]

/-- Real section quadratic form `Re(s(z)ᴴ H s(z))` of a degree-`k` section matrix `H`. -/
noncomputable def sectionQuadForm {k : ℕ} (H : Matrix (homogExponents k) (homogExponents k) ℂ)
    (z : Fin 5 → ℂ) : ℝ := (star (sectionVec k z) ⬝ᵥ H.mulVec (sectionVec k z)).re

/-- Definitional unfolding of `sectionQuadForm`. -/
theorem sectionQuadForm_def {k : ℕ} (H : Matrix (homogExponents k) (homogExponents k) ℂ)
    (z : Fin 5 → ℂ) :
    sectionQuadForm H z = (star (sectionVec k z) ⬝ᵥ H.mulVec (sectionVec k z)).re := rfl

private lemma conj_dotProduct_mulVec_of_isHermitian {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (u v : ι → ℂ) :
    star (star u ⬝ᵥ H.mulVec v) = star v ⬝ᵥ H.mulVec u := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : star (H i j) = H j i := by
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j) i
  rw [hij]; ring

/-- For Hermitian `H`, `s(z)ᴴ H s(z)` is real and equals `(sectionQuadForm H z : ℂ)`. -/
theorem ofReal_sectionQuadForm_eq {k : ℕ} {H : Matrix (homogExponents k) (homogExponents k) ℂ}
    (hH : H.IsHermitian) (z : Fin 5 → ℂ) :
    (sectionQuadForm H z : ℂ) = star (sectionVec k z) ⬝ᵥ H.mulVec (sectionVec k z) :=
  sectionQuadForm_def H z ▸ Complex.conj_eq_iff_re.mp
    (conj_dotProduct_mulVec_of_isHermitian hH (sectionVec k z) (sectionVec k z))

/-- For positive-semidefinite `H`, `0 ≤ sectionQuadForm H z` for every `z : Fin 5 → ℂ`. -/
theorem sectionQuadForm_nonneg {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosSemidef) (z : Fin 5 → ℂ) :
    0 ≤ sectionQuadForm H z := hH.re_dotProduct_nonneg (sectionVec k z)

/-- For positive-definite `H` and nonzero `z ≠ 0`, `0 < sectionQuadForm H z`. -/
theorem sectionQuadForm_pos {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {z : Fin 5 → ℂ} (hz : z ≠ 0) : 0 < sectionQuadForm H z :=
  (RCLike.pos_iff.mp (hH.dotProduct_mulVec_pos (sectionVec_ne_zero k hz))).1

/-- For `H = 1`, `sectionQuadForm 1 z = ∑ α ∈ homogExponents k, ‖monomialSection α z‖ ^ 2`. -/
theorem sectionQuadForm_one_eq_sum_norm_pow (k : ℕ) (z : Fin 5 → ℂ) :
    sectionQuadForm (1 : Matrix (homogExponents k) (homogExponents k) ℂ) z =
      ∑ α ∈ homogExponents k, ‖monomialSection α z‖ ^ 2 := by
  rw [sectionQuadForm_def, Matrix.one_mulVec, dotProduct, Complex.re_sum,
    ← Finset.sum_coe_sort (homogExponents k) (fun α ↦ ‖monomialSection α z‖ ^ 2)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Pi.star_apply, sectionVec_apply, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Projective rescaling `sectionQuadForm H (c • z) = ‖c‖ ^ (2 * k) * sectionQuadForm H z`. -/
theorem sectionQuadForm_smul {k : ℕ} (H : Matrix (homogExponents k) (homogExponents k) ℂ)
    (c : ℂ) (z : Fin 5 → ℂ) : sectionQuadForm H (c • z) = ‖c‖ ^ (2 * k) * sectionQuadForm H z := by
  rw [sectionQuadForm_def, sectionQuadForm_def, sectionVec_smul, star_smul,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hnorm : star (c ^ k) * c ^ k = ((‖c‖ ^ (2 * k) : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_pow, ← pow_mul, mul_comm k 2]
  rw [hnorm, Complex.re_ofReal_mul]

/-- The algebraic section-pure Kähler potential `K_sec(z) = log (sectionQuadForm H z)`. -/
noncomputable def sectionPotential {k : ℕ} (H : Matrix (homogExponents k) (homogExponents k) ℂ)
    (z : Fin 5 → ℂ) : ℝ := Real.log (sectionQuadForm H z)

/-- Definitional unfolding of `sectionPotential`. -/
theorem sectionPotential_def {k : ℕ} (H : Matrix (homogExponents k) (homogExponents k) ℂ)
    (z : Fin 5 → ℂ) : sectionPotential H z = Real.log (sectionQuadForm H z) := rfl

/-- Gauge law `K_sec(c • z) = K_sec(z) + (2 * k) * log ‖c‖` when `c ≠ 0`, `sectionQuadForm ≠ 0`. -/
theorem sectionPotential_smul {k : ℕ} {H : Matrix (homogExponents k) (homogExponents k) ℂ}
    {c : ℂ} (hc : c ≠ 0) {z : Fin 5 → ℂ} (hq : sectionQuadForm H z ≠ 0) :
    sectionPotential H (c • z) = sectionPotential H z + (2 * k : ℝ) * Real.log ‖c‖ := by
  have hc_pow : ‖c‖ ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) (norm_ne_zero_iff.mpr hc)
  rw [sectionPotential_def, sectionPotential_def, sectionQuadForm_smul, Real.log_mul hc_pow hq,
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, add_comm]

/-- Gauge law `K_sec(c • z) = K_sec(z) + (2 * k) * log ‖c‖` for `H.PosDef`, `c ≠ 0`, and `z ≠ 0`. -/
theorem sectionPotential_smul_of_posDef {k : ℕ} {H : Matrix (homogExponents k) (homogExponents k) ℂ}
    (hH : H.PosDef) {c : ℂ} (hc : c ≠ 0) {z : Fin 5 → ℂ} (hz : z ≠ 0) :
    sectionPotential H (c • z) = sectionPotential H z + (2 * k : ℝ) * Real.log ‖c‖ :=
  sectionPotential_smul hc (sectionQuadForm_pos hH hz).ne'

end SectionPotential

/-! ### 4. Affine Section Potential, Chart-Transition Covariance, Bergman Hessian, and Positivity -/

section AffineSectionHessian

/-- Local representation `w ↦ sectionPotential H (affineLift i₀ w)` in the `i₀`-th affine chart. -/
noncomputable def affineSectionPotential (i₀ : Fin 5) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (w : Fin 4 → ℂ) : ℝ :=
  sectionPotential H (affineLift i₀ w)

/-- Definitional unfolding of `affineSectionPotential`. -/
theorem affineSectionPotential_def (i₀ : Fin 5) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) (w : Fin 4 → ℂ) :
    affineSectionPotential i₀ H w = sectionPotential H (affineLift i₀ w) := rfl

/-- On `{z : z i₀ ≠ 0}` for `H.PosDef`, `sectionPotential H z` equals
`affineSectionPotential i₀ H (affineChartCoords i₀ z) + (2 * k) * log ‖z i₀‖`. -/
theorem sectionPotential_eq_affineSectionPotential_add_log (i₀ : Fin 5) {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {z : Fin 5 → ℂ} (hz : z i₀ ≠ 0) :
    sectionPotential H z =
      affineSectionPotential i₀ H (affineChartCoords i₀ z) + (2 * k : ℝ) * Real.log ‖z i₀‖ := by
  conv_lhs => rw [← smul_affineLift_affineChartCoords i₀ hz]
  rw [sectionPotential_smul_of_posDef hH hz (affineLift_ne_zero i₀ _), affineSectionPotential_def]

private lemma contDiff_affineLift (i₀ : Fin 5) : ContDiff ℂ ∞ (affineLift i₀) := by
  rw [contDiff_pi]; intro l; refine Fin.succAboveCases i₀ ?_ (fun j ↦ ?_) l
  · rw [show (fun u : Fin 4 → ℂ ↦ affineLift i₀ u i₀) = fun _ ↦ 1 from
      funext fun u ↦ affineLift_same i₀ u]; exact contDiff_const
  · rw [show (fun u : Fin 4 → ℂ ↦ affineLift i₀ u (i₀.succAbove j)) = fun u ↦ u j from
      funext fun u ↦ affineLift_succAbove i₀ u j]; exact contDiff_apply ℂ (fun _ : Fin 4 ↦ ℂ) j

private lemma contDiff_monomialSection_affineLift (α : Fin 5 →₀ ℕ) (i₀ : Fin 5) :
    ContDiff ℂ ∞ (fun u : Fin 4 → ℂ ↦ monomialSection α (affineLift i₀ u)) := by
  rw [show (fun u : Fin 4 → ℂ ↦ monomialSection α (affineLift i₀ u)) =
      fun u ↦ ∏ j : Fin 4, u j ^ α (i₀.succAbove j) from
      funext fun u ↦ monomialSection_affineLift α i₀ u]
  exact contDiff_prod fun j _ ↦ (contDiff_apply ℂ (fun _ : Fin 4 ↦ ℂ) j).pow (α (i₀.succAbove j))

private lemma contDiff_sectionQuadForm_affineLift (i₀ : Fin 5) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ) :
    ContDiff ℝ ∞ (fun u : Fin 4 → ℂ ↦ sectionQuadForm H (affineLift i₀ u)) := by
  have heq : (fun u : Fin 4 → ℂ ↦ sectionQuadForm H (affineLift i₀ u)) =
      fun u ↦ Complex.reCLM (∑ α : homogExponents k, ∑ β : homogExponents k,
        star (monomialSection α.1 (affineLift i₀ u)) *
          (H α β * monomialSection β.1 (affineLift i₀ u))) := by
    ext u; simp [sectionQuadForm_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [heq]; refine Complex.reCLM.contDiff.comp (ContDiff.sum fun α _ ↦ ContDiff.sum fun β _ ↦ ?_)
  exact (Complex.conjCLE.contDiff.comp
    ((contDiff_monomialSection_affineLift α.1 i₀).restrict_scalars ℝ)).mul
    (contDiff_const.mul ((contDiff_monomialSection_affineLift β.1 i₀).restrict_scalars ℝ))

/-- For positive-definite `H`, `affineSectionPotential i₀ H` is `ℝ`-smooth (`C^∞`) at every `w`. -/
theorem contDiffAt_affineSectionPotential {i₀ : Fin 5} {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef) (w : Fin 4 → ℂ) :
    ContDiffAt ℝ ∞ (affineSectionPotential i₀ H) w :=
  ((contDiff_sectionQuadForm_affineLift i₀ H).log fun u ↦
    (sectionQuadForm_pos hH (affineLift_ne_zero i₀ u)).ne').contDiffAt

/-- For positive-definite `H`, `complexHessian (affineSectionPotential i₀ H) w` is Hermitian. -/
theorem complexHessian_affineSectionPotential_isHermitian {i₀ : Fin 5} {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef) (w : Fin 4 → ℂ) :
    (complexHessian (affineSectionPotential i₀ H) w).IsHermitian :=
  complexHessian_isHermitian ((contDiffAt_affineSectionPotential hH w).of_le (by simp))

/-- Kähler closure symmetry `∂_{w_l} H_{i j̄}(w) = ∂_{w_i} H_{l j̄}(w)` of `affineSectionPotential`.
-/
theorem complexHessian_affineSectionPotential_wirtDel_comm {i₀ : Fin 5} {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    (w : Fin 4 → ℂ) (i j l : Fin 4) :
    TauCeti.wirtDel (fun u ↦ complexHessian (affineSectionPotential i₀ H) u i j) w l =
      TauCeti.wirtDel (fun u ↦ complexHessian (affineSectionPotential i₀ H) u l j) w i :=
  complexHessian_wirtDel_comm ((contDiffAt_affineSectionPotential hH w).of_le (by simp)) i j l

/-- Holomorphic `C^∞` regularity of `u ↦ affineChartCoords i₁ (affineLift i₀ u)` when
`(affineLift i₀ w) i₁ ≠ 0`. -/
theorem contDiffAt_affineChartCoords_affineLift (i₀ i₁ : Fin 5) {w : Fin 4 → ℂ}
    (hw : affineLift i₀ w i₁ ≠ 0) :
    ContDiffAt ℂ ∞ (fun u ↦ affineChartCoords i₁ (affineLift i₀ u)) w := by
  rw [contDiffAt_pi]; intro j
  exact (((contDiff_apply ℂ (fun _ : Fin 5 ↦ ℂ) (i₁.succAbove j)).comp
    (contDiff_affineLift i₀)).contDiffAt).div
    (((contDiff_apply ℂ (fun _ : Fin 5 ↦ ℂ) i₁).comp (contDiff_affineLift i₀)).contDiffAt) hw

/-- **Projective chart-transition covariance of the section-pure Kähler Hessian**: on the overlap
`(affineLift i₀ w) i₁ ≠ 0`, for positive-definite `H`, `complexHessian` transforms by the
holomorphic Jacobian `Jᵀ * complexHessian (affineSectionPotential i₁ H) (Φ w) * J.map star`. -/
theorem complexHessian_affineSectionPotential_chartTransition (i₀ i₁ : Fin 5) {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {w : Fin 4 → ℂ} (hw : affineLift i₀ w i₁ ≠ 0) :
    let Φ : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u ↦ affineChartCoords i₁ (affineLift i₀ u)
    let J : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun a b ↦ fderiv ℂ Φ w (TauCeti.stdReVec b) a
    complexHessian (affineSectionPotential i₀ H) w =
      Jᵀ * complexHessian (affineSectionPotential i₁ H) (Φ w) * J.map star := by
  intro Φ J
  let h : (Fin 4 → ℂ) → ℂ := fun u ↦ affineLift i₀ u i₁
  have hh_holo : ContDiff ℂ ∞ h :=
    (contDiff_apply ℂ (fun _ : Fin 5 ↦ ℂ) i₁).comp (contDiff_affineLift i₀)
  have hh_ne : ∀ᶠ u in nhds w, h u ≠ 0 := hh_holo.continuous.continuousAt.eventually_ne hw
  have hev : affineSectionPotential i₀ H =ᶠ[nhds w]
      fun u ↦ (affineSectionPotential i₁ H ∘ Φ) u + (2 * k : ℝ) * Real.log ‖h u‖ :=
    hh_ne.mono fun _ hu ↦ sectionPotential_eq_affineSectionPotential_add_log i₁ hH hu
  have hΦ_c2 : ContDiffAt ℂ 2 Φ w := (contDiffAt_affineChartCoords_affineLift i₀ i₁ hw).of_le
    (by simp)
  have hK₁_at : ContDiffAt ℝ 2 (affineSectionPotential i₁ H) (Φ w) :=
    (contDiffAt_affineSectionPotential hH (Φ w)).of_le (by simp)
  have hlog_c2 : ContDiffAt ℝ 2 (fun u ↦ (2 * k : ℝ) * Real.log ‖h u‖) w := by
    have hsq_ev : (fun u ↦ (2 * k : ℝ) * Real.log ‖h u‖) =ᶠ[nhds w]
        fun u ↦ ((k : ℝ) * Real.log (‖h u‖ ^ 2)) := by
      filter_upwards [hh_ne] with u _; rw [Real.log_pow]; push_cast; ring
    have hnorm_sq : ContDiff ℝ ∞ (fun u ↦ ‖h u‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (hh_holo.restrict_scalars ℝ)
    exact (contDiffAt_const.mul ((hnorm_sq.of_le (by simp)).contDiffAt.log
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)))).congr_of_eventuallyEq hsq_ev
  rw [complexHessian_congr_of_eventuallyEq hev,
    complexHessian_add (hK₁_at.comp w (hΦ_c2.restrict_scalars ℝ)) hlog_c2,
    complexHessian_comp_holo hK₁_at hΦ_c2,
    complexHessian_const_mul_log_norm_eq_zero ((hh_holo.of_le (by simp)).contDiffAt) hw (2 * k),
    add_zero]

/-- Complex coordinate derivative `∂_{w_a} s(affineLift i₀ w)` of the degree-`k` section vector. -/
noncomputable def affineSectionDeriv (i₀ : Fin 5) (k : ℕ) (w : Fin 4 → ℂ) (a : Fin 4) :
    homogExponents k → ℂ :=
  fun α ↦ fderiv ℂ (fun u ↦ monomialSection α.1 (affineLift i₀ u)) w (TauCeti.stdReVec a)

/-- Definitional unfolding of `affineSectionDeriv`. -/
theorem affineSectionDeriv_def (i₀ : Fin 5) (k : ℕ) (w : Fin 4 → ℂ) (a : Fin 4) :
    affineSectionDeriv i₀ k w a =
      fun α ↦ fderiv ℂ (fun u ↦ monomialSection α.1 (affineLift i₀ u)) w (TauCeti.stdReVec a) :=
  rfl

@[simp, grind =] theorem affineSectionDeriv_apply (i₀ : Fin 5) (k : ℕ) (w : Fin 4 → ℂ)
    (a : Fin 4) (α : homogExponents k) :
    affineSectionDeriv i₀ k w a α =
      fderiv ℂ (fun u ↦ monomialSection α.1 (affineLift i₀ u)) w (TauCeti.stdReVec a) := rfl

/-- Explicit monomial partial-derivative formula for `affineSectionDeriv i₀ k w a α`. -/
theorem affineSectionDeriv_eq (i₀ : Fin 5) (k : ℕ) (w : Fin 4 → ℂ) (a : Fin 4)
    (α : homogExponents k) :
    affineSectionDeriv i₀ k w a α =
      if α.1 (i₀.succAbove a) = 0 then 0
      else (α.1 (i₀.succAbove a) : ℂ) * w a ^ (α.1 (i₀.succAbove a) - 1) *
        ∏ j ∈ Finset.univ.erase a, w j ^ α.1 (i₀.succAbove j) := by
  let m : Fin 4 → ℕ := fun j ↦ α.1 (i₀.succAbove j)
  let L (j : Fin 4) : (Fin 4 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) j
  have hfactor (j : Fin 4) : HasFDerivAt (fun u : Fin 4 → ℂ ↦ u j ^ m j)
      (((m j : ℂ) * w j ^ (m j - 1)) • L j) w := by
    refine ((hasDerivAt_pow (m j) (w j)).hasFDerivAt.comp w (L j).hasFDerivAt).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 4)))
    (g := fun j (u : Fin 4 → ℂ) ↦ u j ^ m j) (fun j _ ↦ hfactor j)
  have hf_eq : (fun u : Fin 4 → ℂ ↦ monomialSection α.1 (affineLift i₀ u)) =
      fun u ↦ ∏ j ∈ (Finset.univ : Finset (Fin 4)), u j ^ m j :=
    funext fun u ↦ monomialSection_affineLift α.1 i₀ u
  rw [affineSectionDeriv_apply, hf_eq, hprod.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, L,
    ContinuousLinearMap.proj_apply, TauCeti.stdReVec_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte, mul_one]; split_ifs with hm
    · simp [m, hm]
    · dsimp only [m]; ring
  · intro j _ hja; simp [hja]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma contDiff_affineSectionDeriv_coord (i₀ : Fin 5) (k : ℕ) (b : Fin 4)
    (α : homogExponents k) :
    ContDiff ℂ ∞ (fun u : Fin 4 → ℂ ↦ affineSectionDeriv i₀ k u b α) :=
  ((contDiff_monomialSection_affineLift α.1 i₀).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const

private lemma wirtDel_holo {m : ℕ} {ψ : (Fin m → ℂ) → ℂ} {ζ : Fin m → ℂ}
    (hψ : DifferentiableAt ℂ ψ ζ) (a : Fin m) :
    TauCeti.wirtDel ψ ζ a = fderiv ℂ ψ ζ (TauCeti.stdReVec a) := by
  rw [TauCeti.wirtDel_def, (hψ.hasFDerivAt.restrictScalars ℝ).fderiv,
    ContinuousLinearMap.coe_restrictScalars', ← TauCeti.I_smul_stdReVec, map_smul]
  simp only [smul_eq_mul, ← mul_assoc, Complex.I_mul_I]; ring

private lemma wirtDelBar_holo {m : ℕ} {ψ : (Fin m → ℂ) → ℂ} {ζ : Fin m → ℂ}
    (hψ : DifferentiableAt ℂ ψ ζ) (a : Fin m) : TauCeti.wirtDelBar ψ ζ a = 0 := by
  rw [TauCeti.wirtDelBar_def, (hψ.hasFDerivAt.restrictScalars ℝ).fderiv,
    ContinuousLinearMap.coe_restrictScalars', ← TauCeti.I_smul_stdReVec, map_smul]
  simp only [smul_eq_mul, ← mul_assoc, Complex.I_mul_I]; ring

private lemma wirtDel_ofReal_inv_ne {n : ℕ} {g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℝ g z) (hne : g z ≠ 0) (a : Fin n) :
    TauCeti.wirtDel (fun w ↦ (g w : ℂ)⁻¹) z a =
      -((g z : ℂ) ^ 2)⁻¹ * TauCeti.wirtDel (fun w ↦ (g w : ℂ)) z a := by
  let gInv : (Fin n → ℂ) → ℝ := fun w ↦ (g w)⁻¹
  have hinv : DifferentiableAt ℝ gInv z := hg.inv hne
  have hderiv (v : Fin n → ℂ) : fderiv ℝ gInv z v = -(g z ^ 2)⁻¹ * fderiv ℝ g z v := by
    simpa [gInv, Function.comp_def, ContinuousLinearMap.comp_apply, mul_comm] using
      congrArg (fun L ↦ L v) ((hasDerivAt_inv hne).hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  rw [show (fun w ↦ (g w : ℂ)⁻¹) = fun w ↦ (gInv w : ℂ) from funext fun w ↦ by simp [gInv],
    TauCeti.wirtDel_def, TauCeti.fderiv_ofReal_apply hinv, TauCeti.fderiv_ofReal_apply hinv,
    hderiv, hderiv, TauCeti.wirtDel_def, TauCeti.fderiv_ofReal_apply hg,
    TauCeti.fderiv_ofReal_apply hg]
  push_cast; simp only [smul_eq_mul]; ring

private lemma wirtDel_holo_sesq (i₀ : Fin 5) {k : ℕ}
    (H : Matrix (homogExponents k) (homogExponents k) ℂ)
    {dC : homogExponents k → (Fin 4 → ℂ) → ℂ} {w : Fin 4 → ℂ}
    (hd : ∀ α, DifferentiableAt ℂ (dC α) w) (a : Fin 4) :
    TauCeti.wirtDel (fun u ↦ ∑ α : homogExponents k,
      star (dC α u) * ∑ β : homogExponents k, H α β * monomialSection β.1 (affineLift i₀ u)) w a =
      ∑ α : homogExponents k,
        star (dC α w) * ∑ β : homogExponents k, H α β * affineSectionDeriv i₀ k w a β := by
  let sC (β : homogExponents k) : (Fin 4 → ℂ) → ℂ := fun u ↦ monomialSection β.1 (affineLift i₀ u)
  have hs_holo (β : homogExponents k) : DifferentiableAt ℂ (sC β) w :=
    (contDiff_monomialSection_affineLift β.1 i₀).differentiable (by simp) w
  have hs_R (β : homogExponents k) : DifferentiableAt ℝ (sC β) w := (hs_holo β).restrictScalars ℝ
  have hdst_R (α : homogExponents k) : DifferentiableAt ℝ (fun u ↦ star (dC α u)) w :=
    Complex.conjCLE.differentiableAt.comp w ((hd α).restrictScalars ℝ)
  have hterm_R (α β : homogExponents k) : DifferentiableAt ℝ (fun u ↦ H α β * sC β u) w :=
    (differentiableAt_const (H α β)).fun_mul (hs_R β)
  have hlin_R (α : homogExponents k) :
      DifferentiableAt ℝ (fun u ↦ ∑ β : homogExponents k, H α β * sC β u) w :=
    DifferentiableAt.fun_sum fun β _ ↦ hterm_R α β
  change TauCeti.wirtDel (fun u ↦ ∑ α : homogExponents k,
    star (dC α u) * ∑ β : homogExponents k, H α β * sC β u) w a = _
  rw [TauCeti.wirtDel_sum Finset.univ (fun α _ ↦ (hdst_R α).fun_mul (hlin_R α)) a]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [TauCeti.wirtDel_mul (hdst_R α) (hlin_R α) a,
    TauCeti.wirtDel_conj ((hd α).restrictScalars ℝ) a, wirtDelBar_holo (hd α) a, star_zero,
    zero_mul, zero_add, TauCeti.wirtDel_sum Finset.univ (fun β _ ↦ hterm_R α β) a]
  congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hsmul : (fun u ↦ H α β * sC β u) = fun u ↦ H α β • sC β u := rfl
  rw [hsmul, TauCeti.wirtDel_const_smul (H α β) (hs_R β) a, wirtDel_holo (hs_holo β) a,
    smul_eq_mul, affineSectionDeriv_apply]

/-- **Closed-form Bergman quotient formula** for the ambient complex Hessian of
`affineSectionPotential i₀ H` at `w : Fin 4 → ℂ` when `H` is positive definite. -/
theorem complexHessian_affineSectionPotential_apply (i₀ : Fin 5) {k : ℕ}
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    (w : Fin 4 → ℂ) (a b : Fin 4) :
    complexHessian (affineSectionPotential i₀ H) w a b =
      ((sectionQuadForm H (affineLift i₀ w) : ℂ) *
          (star (affineSectionDeriv i₀ k w b) ⬝ᵥ H.mulVec (affineSectionDeriv i₀ k w a)) -
        (star (sectionVec k (affineLift i₀ w)) ⬝ᵥ H.mulVec (affineSectionDeriv i₀ k w a)) *
          (star (affineSectionDeriv i₀ k w b) ⬝ᵥ H.mulVec (sectionVec k (affineLift i₀ w)))) /
        (sectionQuadForm H (affineLift i₀ w) : ℂ) ^ 2 := by
  let Q : (Fin 4 → ℂ) → ℝ := fun u ↦ sectionQuadForm H (affineLift i₀ u)
  have hQ_pos (u : Fin 4 → ℂ) : 0 < Q u := sectionQuadForm_pos hH (affineLift_ne_zero i₀ u)
  have hQ_diff (u : Fin 4 → ℂ) : DifferentiableAt ℝ Q u :=
    (contDiff_sectionQuadForm_affineLift i₀ H).differentiable (by simp) u
  have hs_all (u : Fin 4 → ℂ) (α : homogExponents k) :
      DifferentiableAt ℂ (fun v ↦ monomialSection α.1 (affineLift i₀ v)) u :=
    (contDiff_monomialSection_affineLift α.1 i₀).differentiable (by simp) u
  have hdel_Q_all (u : Fin 4 → ℂ) (c : Fin 4) : TauCeti.wirtDel (fun v ↦ (Q v : ℂ)) u c =
      star (sectionVec k (affineLift i₀ u)) ⬝ᵥ H.mulVec (affineSectionDeriv i₀ k u c) := by
    have hQ_eq : (fun v ↦ (Q v : ℂ)) = fun v ↦ ∑ α : homogExponents k,
        star (monomialSection α.1 (affineLift i₀ v)) *
          ∑ β : homogExponents k, H α β * monomialSection β.1 (affineLift i₀ v) := by
      ext v; dsimp only [Q]; rw [ofReal_sectionQuadForm_eq hH.isHermitian]
      simp [dotProduct, Matrix.mulVec]
    rw [hQ_eq, wirtDel_holo_sesq i₀ H (hs_all u) c]; rfl
  let B : (Fin 4 → ℂ) → ℂ := fun u ↦
    star (affineSectionDeriv i₀ k u b) ⬝ᵥ H.mulVec (sectionVec k (affineLift i₀ u))
  have hfirst : (fun u ↦ TauCeti.wirtDelBar (fun v ↦ (affineSectionPotential i₀ H v : ℂ)) u b) =
      fun u ↦ (Q u : ℂ)⁻¹ * B u := funext fun u ↦ by
    change TauCeti.wirtDelBar (fun v ↦ (Real.log (Q v) : ℂ)) u b = _
    rw [TauCeti.wirtDelBar_ofReal_log (hQ_diff u) (hQ_pos u) b,
      ← TauCeti.star_wirtDel_ofReal (hQ_diff u) b, hdel_Q_all u b,
      conj_dotProduct_mulVec_of_isHermitian hH.isHermitian]
  have hd_holo (α : homogExponents k) :
      DifferentiableAt ℂ (fun u ↦ affineSectionDeriv i₀ k u b α) w :=
    (contDiff_affineSectionDeriv_coord i₀ k b α).differentiable (by simp) w
  have hB_eq : B = fun u ↦ ∑ α : homogExponents k, star (affineSectionDeriv i₀ k u b α) *
      ∑ β : homogExponents k, H α β * monomialSection β.1 (affineLift i₀ u) := by
    ext u; simp [B, dotProduct, Matrix.mulVec]
  have hB_diff : DifferentiableAt ℝ B w := hB_eq ▸ DifferentiableAt.fun_sum fun α _ ↦
    (Complex.conjCLE.differentiableAt.comp w ((hd_holo α).restrictScalars ℝ)).fun_mul
      (DifferentiableAt.fun_sum fun β _ ↦
        (differentiableAt_const (H α β)).fun_mul ((hs_all w β).restrictScalars ℝ))
  have hdel_B : TauCeti.wirtDel B w a =
      star (affineSectionDeriv i₀ k w b) ⬝ᵥ H.mulVec (affineSectionDeriv i₀ k w a) := by
    rw [hB_eq, wirtDel_holo_sesq i₀ H hd_holo a]; rfl
  have hQw_ne : (Q w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hQ_pos w).ne'
  have hQinv_diff : DifferentiableAt ℝ (fun u ↦ (Q u : ℂ)⁻¹) w :=
    (Complex.ofRealCLM.differentiableAt.comp w (hQ_diff w)).inv hQw_ne
  rw [complexHessian_apply, hfirst, TauCeti.wirtDel_mul hQinv_diff hB_diff a,
    wirtDel_ofReal_inv_ne (hQ_diff w) (hQ_pos w).ne' a, hdel_Q_all w a, hdel_B]
  dsimp only [Q, B]; field_simp [hQw_ne]; ring

private lemma affineSection_dirDeriv_linearIndependent (i₀ : Fin 5) {k : ℕ} (hk : 1 ≤ k)
    (w : Fin 4 → ℂ) {v : Fin 4 → ℂ} (hv : v ≠ 0) (c : ℂ) :
    (∑ a : Fin 4, star (v a) • affineSectionDeriv i₀ k w a) ≠
      c • sectionVec k (affineLift i₀ w) := by
  intro heq
  let α₀ : homogExponents k := ⟨Finsupp.single i₀ k, by simp⟩
  have hα₀_const : (fun u : Fin 4 → ℂ ↦ monomialSection α₀.1 (affineLift i₀ u)) = fun _ ↦ 1 :=
    funext fun u ↦ by simp [α₀]
  have hd_α₀ (a : Fin 4) : affineSectionDeriv i₀ k w a α₀ = 0 := by
    rw [affineSectionDeriv_apply, hα₀_const]; simp
  have hc0 : c = 0 := by
    have h0 := congr_fun heq α₀
    simp only [Finset.sum_apply, Pi.smul_apply, hd_α₀, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, sectionVec_apply, α₀, monomialSection_single, affineLift_same,
      one_pow, mul_one] at h0
    exact h0.symm
  obtain ⟨a₀, hva₀⟩ : ∃ a₀ : Fin 4, v a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  let α₁ : homogExponents k :=
    ⟨Finsupp.single i₀ (k - 1) + Finsupp.single (i₀.succAbove a₀) 1, by
      rw [mem_homogExponents_iff_degree, map_add, Finsupp.degree_single, Finsupp.degree_single]
      omega⟩
  have hα₁_coord :
      (fun u : Fin 4 → ℂ ↦ monomialSection α₁.1 (affineLift i₀ u)) = fun u ↦ u a₀ := by
    ext u; rw [monomialSection_affineLift, Finset.prod_eq_single a₀]
    · simp [α₁, Finsupp.single_eq_of_ne (Fin.ne_succAbove i₀ a₀).symm]
    · intro j _ hja₀
      have hne2 : i₀.succAbove a₀ ≠ i₀.succAbove j :=
        fun h ↦ hja₀ (Fin.succAbove_right_injective h).symm
      simp [α₁, Finsupp.single_eq_of_ne (Fin.ne_succAbove i₀ j).symm,
        Finsupp.single_eq_of_ne hne2.symm]
    · intro ha₀; exact absurd (Finset.mem_univ a₀) ha₀
  have hd_α₁ (a : Fin 4) : affineSectionDeriv i₀ k w a α₁ = if a = a₀ then 1 else 0 := by
    rw [affineSectionDeriv_apply, hα₁_coord,
      show fderiv ℂ (fun u : Fin 4 → ℂ ↦ u a₀) w =
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) a₀ from
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ ℂ) a₀).hasFDerivAt.fderiv]
    simp [TauCeti.stdReVec_apply, eq_comm]
  have h1 := congr_fun heq α₁
  rw [hc0, zero_smul] at h1
  simp only [Finset.sum_apply, Pi.smul_apply, hd_α₁, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h1
  exact star_ne_zero.mpr hva₀ h1

private lemma mulVec_sum_smul {m n ι : Type*} [Fintype n] (M : Matrix m n ℂ) (s : Finset ι)
    (c : ι → ℂ) (f : ι → n → ℂ) :
    M.mulVec (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • M.mulVec (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.mulVec_add, Matrix.mulVec_smul, ih]

/-- **Universal Kähler positivity of the section-pure potential**: for every degree `1 ≤ k`,
positive-definite Gram matrix `H`, affine chart `i₀ : Fin 5`, and point `w : Fin 4 → ℂ`,
`complexHessian (affineSectionPotential i₀ H) w` is strictly positive definite. -/
theorem complexHessian_affineSectionPotential_posDef (i₀ : Fin 5) {k : ℕ} (hk : 1 ≤ k)
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef) (w : Fin 4 → ℂ) :
    (complexHessian (affineSectionPotential i₀ H) w).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (complexHessian_affineSectionPotential_isHermitian hH w) fun v hv ↦ ?_
  set s := sectionVec k (affineLift i₀ w)
  set d := affineSectionDeriv i₀ k w
  set u := ∑ a : Fin 4, star (v a) • d a
  set qR : ℝ := sectionQuadForm H (affineLift i₀ w)
  have hqR_pos : 0 < qR := sectionQuadForm_pos hH (affineLift_ne_zero i₀ w)
  have hqC_ne : (qR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqR_pos.ne'
  set qu : ℂ := star u ⬝ᵥ H.mulVec u
  set qsu : ℂ := star s ⬝ᵥ H.mulVec u
  set qus : ℂ := star u ⬝ᵥ H.mulVec s
  have hqs : star s ⬝ᵥ H.mulVec s = (qR : ℂ) := (ofReal_sectionQuadForm_eq hH.isHermitian _).symm
  let c : ℂ := qsu / (qR : ℂ)
  let r := u - c • s
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr (affineSection_dirDeriv_linearIndependent i₀ hk w hv c)
  have hr_pos : 0 < (star r ⬝ᵥ H.mulVec r).re :=
    (RCLike.pos_iff.mp (hH.dotProduct_mulVec_pos hr_ne)).1
  have hr_real : ((star r ⬝ᵥ H.mulVec r).re : ℂ) = star r ⬝ᵥ H.mulVec r :=
    Complex.conj_eq_iff_re.mp (conj_dotProduct_mulVec_of_isHermitian hH.isHermitian r r)
  have hus_conj : qus = star qsu :=
    (conj_dotProduct_mulVec_of_isHermitian hH.isHermitian s u).symm
  have hmul_u : H.mulVec u = ∑ a : Fin 4, star (v a) • H.mulVec (d a) :=
    mulVec_sum_smul H Finset.univ (fun a ↦ star (v a)) d
  have hst_u : star u = ∑ b : Fin 4, v b • star (d b) := by ext α; simp [u]
  have hquad_u :
      (∑ a : Fin 4, ∑ b : Fin 4, star (v a) * (star (d b) ⬝ᵥ H.mulVec (d a)) * v b) = qu := by
    rw [Finset.sum_comm]; change _ = star u ⬝ᵥ H.mulVec u
    rw [hst_u, hmul_u, sum_dotProduct]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [dotProduct_smul, smul_eq_mul]; ring
  have hlin_s_da : (∑ a : Fin 4, star (v a) * (star s ⬝ᵥ H.mulVec (d a))) = qsu := by
    change _ = star s ⬝ᵥ H.mulVec u; rw [hmul_u, dotProduct_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [dotProduct_smul, smul_eq_mul]
  have hlin_db_s : (∑ b : Fin 4, (star (d b) ⬝ᵥ H.mulVec s) * v b) = qus := by
    change _ = star u ⬝ᵥ H.mulVec s; rw [hst_u, sum_dotProduct]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_dotProduct, smul_eq_mul, mul_comm]
  have hexp_hess :
      star v ⬝ᵥ (complexHessian (affineSectionPotential i₀ H) w).mulVec v =
        ((qR : ℂ) * qu - qsu * qus) / (qR : ℂ) ^ 2 := by
    rw [dotProduct]; simp_rw [Pi.star_apply]
    have hrow (a : Fin 4) :
        star (v a) * ((complexHessian (affineSectionPotential i₀ H) w).mulVec v a) =
          ((qR : ℂ) * ∑ b : Fin 4, star (v a) * (star (d b) ⬝ᵥ H.mulVec (d a)) * v b -
            (star (v a) * (star s ⬝ᵥ H.mulVec (d a))) *
              ∑ b : Fin 4, (star (d b) ⬝ᵥ H.mulVec s) * v b) / (qR : ℂ) ^ 2 := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      have hcol (b : Fin 4) :
          star (v a) * (complexHessian (affineSectionPotential i₀ H) w a b * v b) =
            ((qR : ℂ) * (star (v a) * (star (d b) ⬝ᵥ H.mulVec (d a)) * v b) -
              (star (v a) * (star s ⬝ᵥ H.mulVec (d a))) *
                ((star (d b) ⬝ᵥ H.mulVec s) * v b)) / (qR : ℂ) ^ 2 := by
        rw [complexHessian_affineSectionPotential_apply i₀ hH w a b]; ring
      rw [Finset.sum_congr rfl fun b _ ↦ hcol b, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ ↦ hrow a, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hquad_u, hlin_db_s, ← Finset.sum_mul, hlin_s_da]
  have hr_expand : star r ⬝ᵥ H.mulVec r = ((qR : ℂ) * qu - qsu * qus) / (qR : ℂ) := by
    change star (u - c • s) ⬝ᵥ H.mulVec (u - c • s) = _
    rw [star_sub, star_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hqs]
    change qu - c * qus - (star c * qsu - star c * (c * (qR : ℂ))) = _; dsimp only [c]
    rw [hus_conj, star_div₀, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def]
    field_simp [hqC_ne]; ring
  have hfinal : star v ⬝ᵥ (complexHessian (affineSectionPotential i₀ H) w).mulVec v =
      (((star r ⬝ᵥ H.mulVec r).re / qR : ℝ) : ℂ) := by
    rw [hexp_hess, Complex.ofReal_div, hr_real, hr_expand]; field_simp [hqC_ne]
  rw [hfinal]; exact RCLike.ofReal_pos.mpr (div_pos hr_pos hqR_pos)

/-- For degree `1 ≤ k` and positive-definite `H`, the `3 × 3` induced tangent metric pulled back
from `complexHessian (affineSectionPotential i₀ H) w` is strictly positive definite. -/
theorem inducedMetric_affineSectionPotential_posDef (i₀ : Fin 5) {k : ℕ} (hk : 1 ≤ k)
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    (w g : Fin 4 → ℂ) (δ : Fin 4) :
    (inducedMetric (complexHessian (affineSectionPotential i₀ H) w) g δ).PosDef :=
  inducedMetric_posDef (complexHessian_affineSectionPotential_posDef i₀ hk hH w) g δ

/-- For degree `1 ≤ k`, positive-definite `H`, and `dworkAffineGrad ψ w δ ≠ 0`, the Monge–Ampère
scalar density `potentialEta (affineSectionPotential i₀ H) ψ w δ` is strictly positive. -/
theorem potentialEta_affineSectionPotential_pos (i₀ : Fin 5) {k : ℕ} (hk : 1 ≤ k)
    {H : Matrix (homogExponents k) (homogExponents k) ℂ} (hH : H.PosDef)
    {ψ : ℂ} {w : Fin 4 → ℂ} {δ : Fin 4} (hg : dworkAffineGrad ψ w δ ≠ 0) :
    0 < potentialEta (affineSectionPotential i₀ H) ψ w δ :=
  potentialEta_pos (complexHessian_affineSectionPotential_posDef i₀ hk hH w) hg

end AffineSectionHessian

end Papers.arxiv_2610_35920
