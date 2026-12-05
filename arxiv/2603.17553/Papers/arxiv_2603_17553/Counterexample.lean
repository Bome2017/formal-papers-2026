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

public import Papers.arxiv_2603_17553.Semigroup
public import Papers.arxiv_2603_17553.LimitCircle
public import Papers.arxiv_2603_17553.DissipatorRepair

/-!
# Limit-Circle Counterexample Refuting the Un-Repaired Semigroup Generation Claim

This module combines the Hilbert-space Lumer–Phillips obstruction from `Semigroup.lean`, the
explicit limit-circle boson polynomial `limitCirclePoly`, pumping `limitCirclePumpingPoly`, and
deficiency state `limitCircleState` from `LimitCircle.lean`, and the nonpositivity proof for
`symmetricDissipator` from `DissipatorRepair.lean` to prove that hypotheses **H1–H3** together
with all standing positivity assumptions ($\omega_c > 0$, $\omega_a > 0$, $p \in \mathbb{R}$,
$\gamma > 0$) do not imply m-dissipativity or contraction-semigroup generation of
$\overline{\mathbb{A}}$ without full-domain dissipativity of $\mathbb{A}^\dagger$.

## Main Declarations

* `limitCircleState_mem_adjoint_domain_symmetricDissipator`,
  `adjoint_jcGeneratorPMap_limitCircleState_symmetricDissipator`,
  `inner_adjoint_limitCircleState_symmetricDissipator`: membership of `limitCircleState ket` in
  $\mathcal{D}(\mathbb{A}^\dagger)$ and explicit adjoint action for `D = symmetricDissipator ket`.
* `limitCircleState_mem_adjoint_domain_zero`, `adjoint_jcGeneratorPMap_limitCircleState_zero`,
  `inner_adjoint_limitCircleState_zero`, `inner_adjoint_limitCircleState_zero_pos`: membership and
  positive quadratic form of $\mathbb{A}^\dagger$ on `limitCircleState ket` for `D = 0`.
* `not_contractionSemigroup_limitCircle_zero`: failure of m-dissipativity and contraction-semigroup
  generation for `D = 0` and any `0 < M`.
* `limitCircleAmp`, `counterexample_unrepaired_theorem_symmetricDissipator`: full counterexample
  for ANY Hilbert basis `ket` and ANY real parameters `ωc`, `ωa`, `γ`, with nonzero dissipator
  `D = symmetricDissipator ket` satisfying **H1–H3** and pumping `Ae` satisfying **H1–H2**.
* `counterexample_canonicalBosonSpace`, `exists_counterexample_unrepaired_canonicalBosonSpace`:
  concrete instantiation on `CanonicalBosonSpace` with $\omega_c = \omega_a = p = \gamma = 1$.

This construction demonstrates why hypotheses **H1–H3** alone do not suffice for Theorem 2.4(i)
in `arXiv:2603.17553v1`: Lemma 4.1 verifies dissipativity of $\mathbb{A}^\dagger$ only on the
finite-rank core $\mathcal{D}$, whereas the rank-one state `limitCircleState ket` lies in
$\mathcal{D}(\mathbb{A}^\dagger) \setminus \mathcal{D}$ with strictly positive
$\langle \sigma, \mathbb{A}^\dagger \sigma \rangle_{\mathrm{HS}} > 0$ for large amplitude $M$.

All results in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_17553

noncomputable section

open scoped InnerProductSpace

universe u

section AdjointMembershipAndAction

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (ket : HilbertBasis ℕ ℂ F)

/-- The zero dissipator satisfies the symmetry hypothesis **H2**. -/
theorem isSymmetricDissipator_zero :
    IsSymmetricDissipator ket (0 : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket) := by
  rw [isSymmetricDissipator_iff_complexCoreStar]
  intro T
  simp

/-- The zero dissipator satisfies the core nonpositivity hypothesis **H3**. -/
theorem isNonposDissipator_zero :
    IsNonposDissipator ket 0 (isPolynomialDissipator_zero ket)
      (isSymmetricDissipator_zero ket) := by
  rw [isNonposDissipator_iff]
  intro ρ
  have hd : dissipatorOnCore ket 0 (isSymmetricDissipator_zero ket) ρ = 0 := by
    apply HermitianHS.ext
    rw [toHilbertSchmidtOp_dissipatorOnCore, LinearMap.zero_apply, Submodule.coe_zero,
      HermitianHS.toHilbertSchmidtOp_zero]
  have hf : formalAdjointOnCore ket 0 (isPolynomialDissipator_zero ket)
      (isSymmetricDissipator_zero ket) ρ = 0 := by
    apply HermitianHS.ext
    rw [toHilbertSchmidtOp_formalAdjointOnCore, formalAdjointComplexDissipator_zero,
      LinearMap.zero_apply, Submodule.coe_zero, HermitianHS.toHilbertSchmidtOp_zero]
  rw [hd, hf, inner_zero_right]
  exact ⟨le_rfl, le_rfl⟩

/-- Exact generator pairing of `limitCircleState ket` on `finiteRankCore ket` for `D = 0`. -/
theorem inner_limitCircleState_jcGeneratorPMap_zero (M ωc ωa γ : ℝ)
    {hAe1 : IsPolynomialPumping ket (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))}
    {hAe2 : IsSymmetricPumping ket (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))}
    (hD2 : IsSymmetricDissipator ket 0) (ρ : finiteRankCore ket) :
    ⟪limitCircleState ket,
      jcGeneratorPMap ket ωc ωa 1 γ
        (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0 hAe1 hAe2 hD2 ρ⟫_ℝ =
      ⟪(2 * M) • limitCircleState ket, (ρ : HermitianHS F)⟫_ℝ := by
  have hd : dissipatorOnCore ket 0 hD2 ρ = 0 := by
    apply HermitianHS.ext
    rw [toHilbertSchmidtOp_dissipatorOnCore, LinearMap.zero_apply, Submodule.coe_zero,
      HermitianHS.toHilbertSchmidtOp_zero]
  rw [jcGeneratorPMap_apply, hd, smul_zero, add_zero, inner_limitCircleState_liouvillianOnCore,
    real_inner_smul_left]

private lemma jcGeneratorPMap_mem_adjoint_domain_of_inner
    (ωc ωa p γ : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket)
    (hAe1 : IsPolynomialPumping ket Ae) (hAe2 : IsSymmetricPumping ket Ae)
    (hD2 : IsSymmetricDissipator ket D) {x y : HermitianHS F}
    (hinner : ∀ ρ : finiteRankCore ket,
      ⟪x, jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 ρ⟫_ℝ = ⟪y, (ρ : HermitianHS F)⟫_ℝ) :
    x ∈ (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2).adjoint.domain := by
  refine LinearPMap.mem_adjoint_domain_of_exists x ⟨y, fun σ ↦ ?_⟩
  let σ' : finiteRankCore ket :=
    ⟨(σ : HermitianHS F), by
      rw [← jcGeneratorPMap_domain ket ωc ωa p γ Ae D hAe1 hAe2 hD2]
      exact σ.2⟩
  have hσeq : jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 σ =
      jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 σ' := by
    congr 1
  change ⟪y, (σ' : HermitianHS F)⟫_ℝ =
    ⟪x, jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 σ⟫_ℝ
  rw [hσeq, hinner σ']

private lemma jcGeneratorPMap_adjoint_apply_of_inner
    (ωc ωa p γ : ℝ) (Ae : Module.End ℂ ↥(finiteKetSubmodule ket))
    (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket)
    (hAe1 : IsPolynomialPumping ket Ae) (hAe2 : IsSymmetricPumping ket Ae)
    (hD2 : IsSymmetricDissipator ket D) {x y : HermitianHS F}
    (hx : x ∈ (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2).adjoint.domain)
    (hinner : ∀ ρ : finiteRankCore ket,
      ⟪x, jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 ρ⟫_ℝ = ⟪y, (ρ : HermitianHS F)⟫_ℝ) :
    (jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2).adjoint ⟨x, hx⟩ = y := by
  refine LinearPMap.adjoint_apply_eq
    (dense_jcGeneratorPMap_domain ket ωc ωa p γ Ae D hAe1 hAe2 hD2) ⟨x, hx⟩ fun σ ↦ ?_
  let σ' : finiteRankCore ket :=
    ⟨(σ : HermitianHS F), by
      rw [← jcGeneratorPMap_domain ket ωc ωa p γ Ae D hAe1 hAe2 hD2]
      exact σ.2⟩
  have hσeq : jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 σ =
      jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 σ' := by
    congr 1
  change ⟪y, (σ' : HermitianHS F)⟫_ℝ =
    ⟪x, jcGeneratorPMap ket ωc ωa p γ Ae D hAe1 hAe2 hD2 σ⟫_ℝ
  rw [hσeq, hinner σ']

/-- `limitCircleState ket` lies in the adjoint domain of `jcGeneratorPMap` for
`D = symmetricDissipator ket` and `limitCirclePumpingPoly`. -/
theorem limitCircleState_mem_adjoint_domain_symmetricDissipator (M ωc ωa γ : ℝ) :
    limitCircleState ket ∈
      (jcGeneratorPMap ket ωc ωa 1 γ
        (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))
        (symmetricDissipator ket)
        (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricDissipator_symmetricDissipator ket)).adjoint.domain :=
  jcGeneratorPMap_mem_adjoint_domain_of_inner ket ωc ωa 1 γ
    (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) (symmetricDissipator ket)
    (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
    (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
    (isSymmetricDissipator_symmetricDissipator ket)
    (inner_limitCircleState_jcGeneratorPMap ket M ωc ωa γ
      (isSymmetricDissipator_symmetricDissipator ket))

/-- Explicit action of `A†` on `limitCircleState ket` for `D = symmetricDissipator ket`. -/
theorem adjoint_jcGeneratorPMap_limitCircleState_symmetricDissipator (M ωc ωa γ : ℝ) :
    (jcGeneratorPMap ket ωc ωa 1 γ
      (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))
      (symmetricDissipator ket)
      (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
      (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
      (isSymmetricDissipator_symmetricDissipator ket)).adjoint
        ⟨limitCircleState ket,
          limitCircleState_mem_adjoint_domain_symmetricDissipator ket M ωc ωa γ⟩ =
      (2 * M) • limitCircleState ket + γ • dissipatorDualVec ket :=
  jcGeneratorPMap_adjoint_apply_of_inner ket ωc ωa 1 γ
    (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) (symmetricDissipator ket)
    (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
    (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
    (isSymmetricDissipator_symmetricDissipator ket)
    (limitCircleState_mem_adjoint_domain_symmetricDissipator ket M ωc ωa γ)
    (inner_limitCircleState_jcGeneratorPMap ket M ωc ωa γ
      (isSymmetricDissipator_symmetricDissipator ket))

/-- Exact adjoint quadratic form on `limitCircleState ket` for `D = symmetricDissipator ket`. -/
theorem inner_adjoint_limitCircleState_symmetricDissipator (M ωc ωa γ : ℝ) :
    ⟪limitCircleState ket,
      (jcGeneratorPMap ket ωc ωa 1 γ
        (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa))
        (symmetricDissipator ket)
        (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricDissipator_symmetricDissipator ket)).adjoint
          ⟨limitCircleState ket,
            limitCircleState_mem_adjoint_domain_symmetricDissipator ket M ωc ωa γ⟩⟫_ℝ =
      (2 * M) * ‖limitCircleState ket‖ ^ 2 +
        γ * ⟪limitCircleState ket, dissipatorDualVec ket⟫_ℝ := by
  rw [adjoint_jcGeneratorPMap_limitCircleState_symmetricDissipator, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- `limitCircleState ket` lies in the adjoint domain of `jcGeneratorPMap` for `D = 0` and
`limitCirclePumpingPoly`. -/
theorem limitCircleState_mem_adjoint_domain_zero (M ωc ωa γ : ℝ) :
    limitCircleState ket ∈
      (jcGeneratorPMap ket ωc ωa 1 γ
        (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0
        (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricDissipator_zero ket)).adjoint.domain :=
  jcGeneratorPMap_mem_adjoint_domain_of_inner ket ωc ωa 1 γ
    (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0
    (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
    (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
    (isSymmetricDissipator_zero ket)
    (inner_limitCircleState_jcGeneratorPMap_zero ket M ωc ωa γ (isSymmetricDissipator_zero ket))

/-- Explicit action of `A†` on `limitCircleState ket` for `D = 0`. -/
theorem adjoint_jcGeneratorPMap_limitCircleState_zero (M ωc ωa γ : ℝ) :
    (jcGeneratorPMap ket ωc ωa 1 γ
      (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0
      (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
      (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
      (isSymmetricDissipator_zero ket)).adjoint
        ⟨limitCircleState ket, limitCircleState_mem_adjoint_domain_zero ket M ωc ωa γ⟩ =
      (2 * M) • limitCircleState ket :=
  jcGeneratorPMap_adjoint_apply_of_inner ket ωc ωa 1 γ
    (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0
    (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
    (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
    (isSymmetricDissipator_zero ket)
    (limitCircleState_mem_adjoint_domain_zero ket M ωc ωa γ)
    (inner_limitCircleState_jcGeneratorPMap_zero ket M ωc ωa γ (isSymmetricDissipator_zero ket))

/-- Exact adjoint quadratic form on `limitCircleState ket` for `D = 0`. -/
theorem inner_adjoint_limitCircleState_zero (M ωc ωa γ : ℝ) :
    ⟪limitCircleState ket,
      (jcGeneratorPMap ket ωc ωa 1 γ
        (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0
        (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricDissipator_zero ket)).adjoint
          ⟨limitCircleState ket, limitCircleState_mem_adjoint_domain_zero ket M ωc ωa γ⟩⟫_ℝ =
      (2 * M) * ‖limitCircleState ket‖ ^ 2 := by
  rw [adjoint_jcGeneratorPMap_limitCircleState_zero, real_inner_smul_right,
    real_inner_self_eq_norm_sq]

/-- Positivity of the adjoint quadratic form on `limitCircleState ket` for `D = 0` when
`0 < M`. -/
theorem inner_adjoint_limitCircleState_zero_pos (M ωc ωa γ : ℝ) (hM : 0 < M) :
    0 < ⟪limitCircleState ket,
      (jcGeneratorPMap ket ωc ωa 1 γ
        (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0
        (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
        (isSymmetricDissipator_zero ket)).adjoint
          ⟨limitCircleState ket, limitCircleState_mem_adjoint_domain_zero ket M ωc ωa γ⟩⟫_ℝ := by
  rw [inner_adjoint_limitCircleState_zero]
  have h1 : 1 ≤ ‖limitCircleState ket‖ := one_le_norm_limitCircleState ket
  have hsq : 0 < ‖limitCircleState ket‖ ^ 2 := by nlinarith
  exact mul_pos (by linarith) hsq

end AdjointMembershipAndAction

section MasterCounterexamples

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `symmetricDissipator ket` is a nonzero dissipator for every Hilbert basis `ket`. -/
theorem symmetricDissipator_ne_zero (ket : HilbertBasis ℕ ℂ F) :
    symmetricDissipator ket ≠ 0 := by
  intro h0
  have htrace := re_operatorTrace_nonHermitianCoreCounterexample ket
  rw [h0, LinearMap.zero_apply, Submodule.coe_zero,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.operatorTrace_zero, Complex.zero_re] at htrace
  norm_num at htrace

/-- For `D = 0` and any `0 < M`, the limit-circle generator satisfies all core hypotheses yet is
neither m-dissipative nor the generator of a contraction semigroup. -/
theorem not_contractionSemigroup_limitCircle_zero (ket : HilbertBasis ℕ ℂ F)
    (ωc ωa γ M : ℝ) (hM : 0 < M) :
    ¬ TauCeti.Semigroups.IsMDissipative
        (jcGeneratorPMap ket ωc ωa 1 γ
          (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0
          (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
          (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
          (isSymmetricDissipator_zero ket)).closure ∧
      ¬ ∃ U : TauCeti.Semigroups.ContractionSemigroup (HermitianHS F),
          U.toStronglyContinuousSemigroup.generator =
            (jcGeneratorPMap ket ωc ωa 1 γ
              (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0
              (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
              (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
              (isSymmetricDissipator_zero ket)).closure :=
  not_exists_contractionSemigroup_jcGeneratorPMap_of_exists_adjoint_pos ket ωc ωa 1 γ
    (evalBosonPoly ket (limitCirclePumpingPoly M ωc ωa)) 0
    (isPolynomialPumping_limitCirclePumping ket M ωc ωa)
    (isSymmetricPumping_limitCirclePumping ket M ωc ωa)
    (isPolynomialDissipator_zero ket) (isSymmetricDissipator_zero ket)
    ⟨⟨limitCircleState ket, limitCircleState_mem_adjoint_domain_zero ket M ωc ωa γ⟩,
      inner_adjoint_limitCircleState_zero_pos ket M ωc ωa γ hM⟩

/-- Pumping amplitude `1 + |γ| * ‖dissipatorDualVec ket‖` overcoming the symmetric dissipator
dual term on `limitCircleState ket`. -/
def limitCircleAmp (ket : HilbertBasis ℕ ℂ F) (γ : ℝ) : ℝ :=
  1 + |γ| * ‖dissipatorDualVec ket‖

/-- Definitional unfolding of `limitCircleAmp`. -/
theorem limitCircleAmp_def (ket : HilbertBasis ℕ ℂ F) (γ : ℝ) :
    limitCircleAmp ket γ = 1 + |γ| * ‖dissipatorDualVec ket‖ := by rfl

/-- Positivity of the adjoint quadratic form on `limitCircleState ket` for
`D = symmetricDissipator ket` at amplitude `limitCircleAmp ket γ`. -/
theorem inner_adjoint_limitCircleState_symmetricDissipator_pos
    (ket : HilbertBasis ℕ ℂ F) (ωc ωa γ : ℝ) :
    0 < ⟪limitCircleState ket,
      (jcGeneratorPMap ket ωc ωa 1 γ
        (evalBosonPoly ket (limitCirclePumpingPoly (limitCircleAmp ket γ) ωc ωa))
        (symmetricDissipator ket)
        (isPolynomialPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa)
        (isSymmetricPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa)
        (isSymmetricDissipator_symmetricDissipator ket)).adjoint
          ⟨limitCircleState ket, limitCircleState_mem_adjoint_domain_symmetricDissipator
            ket (limitCircleAmp ket γ) ωc ωa γ⟩⟫_ℝ := by
  rw [inner_adjoint_limitCircleState_symmetricDissipator, limitCircleAmp_def]
  have hnorm : 1 ≤ ‖limitCircleState ket‖ := one_le_norm_limitCircleState ket
  have hd_nonneg : 0 ≤ ‖dissipatorDualVec ket‖ := norm_nonneg _
  have hγ_nonneg : 0 ≤ |γ| := abs_nonneg γ
  have hcs : -(|γ| * ‖limitCircleState ket‖ * ‖dissipatorDualVec ket‖) ≤
      γ * ⟪limitCircleState ket, dissipatorDualVec ket⟫_ℝ := by
    have hinner : |γ * ⟪limitCircleState ket, dissipatorDualVec ket⟫_ℝ| ≤
        |γ| * ‖limitCircleState ket‖ * ‖dissipatorDualVec ket‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hγ_nonneg
    linarith [(abs_le.mp hinner).1]
  have hle : ‖limitCircleState ket‖ ≤ ‖limitCircleState ket‖ ^ 2 := by nlinarith
  have hsq1 : |γ| * ‖limitCircleState ket‖ * ‖dissipatorDualVec ket‖ ≤
      (|γ| * ‖dissipatorDualVec ket‖) * ‖limitCircleState ket‖ ^ 2 := by
    calc |γ| * ‖limitCircleState ket‖ * ‖dissipatorDualVec ket‖
        = (|γ| * ‖dissipatorDualVec ket‖) * ‖limitCircleState ket‖ := by ring
      _ ≤ (|γ| * ‖dissipatorDualVec ket‖) * ‖limitCircleState ket‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hγ_nonneg hd_nonneg)
  have hsq2 : 1 ≤ ‖limitCircleState ket‖ ^ 2 := by nlinarith
  have hpos : 0 ≤ |γ| * ‖limitCircleState ket‖ * ‖dissipatorDualVec ket‖ := by positivity
  have hexp :
      2 * (1 + |γ| * ‖dissipatorDualVec ket‖) * ‖limitCircleState ket‖ ^ 2 +
          γ * ⟪limitCircleState ket, dissipatorDualVec ket⟫_ℝ =
        2 * ‖limitCircleState ket‖ ^ 2 +
          2 * ((|γ| * ‖dissipatorDualVec ket‖) * ‖limitCircleState ket‖ ^ 2) +
          γ * ⟪limitCircleState ket, dissipatorDualVec ket⟫_ℝ := by
    ring
  rw [hexp]
  linarith

/-- Full counterexample with nonzero dissipator `symmetricDissipator ket`: for every Hilbert basis
`ket` and all real parameters `ωc`, `ωa`, `γ`, the pumping `Ae` satisfies **H1–H2**,
`symmetricDissipator ket` satisfies **H1–H3**, yet `A.closure` is neither m-dissipative nor the
generator of any contraction semigroup on `HermitianHS F`. -/
theorem counterexample_unrepaired_theorem_symmetricDissipator
    (ket : HilbertBasis ℕ ℂ F) (ωc ωa γ : ℝ) :
    IsPolynomialPumping ket
        (evalBosonPoly ket (limitCirclePumpingPoly (limitCircleAmp ket γ) ωc ωa)) ∧
      IsSymmetricPumping ket
        (evalBosonPoly ket (limitCirclePumpingPoly (limitCircleAmp ket γ) ωc ωa)) ∧
      IsPolynomialDissipator ket (symmetricDissipator ket) ∧
      IsSymmetricDissipator ket (symmetricDissipator ket) ∧
      IsNonposDissipator ket (symmetricDissipator ket)
        (isPolynomialDissipator_symmetricDissipator ket)
        (isSymmetricDissipator_symmetricDissipator ket) ∧
      symmetricDissipator ket ≠ 0 ∧
      ¬ TauCeti.Semigroups.IsMDissipative
          (jcGeneratorPMap ket ωc ωa 1 γ
            (evalBosonPoly ket (limitCirclePumpingPoly (limitCircleAmp ket γ) ωc ωa))
            (symmetricDissipator ket)
            (isPolynomialPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa)
            (isSymmetricPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa)
            (isSymmetricDissipator_symmetricDissipator ket)).closure ∧
      ¬ ∃ U : TauCeti.Semigroups.ContractionSemigroup (HermitianHS F),
          U.toStronglyContinuousSemigroup.generator =
            (jcGeneratorPMap ket ωc ωa 1 γ
              (evalBosonPoly ket (limitCirclePumpingPoly (limitCircleAmp ket γ) ωc ωa))
              (symmetricDissipator ket)
              (isPolynomialPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa)
              (isSymmetricPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa)
              (isSymmetricDissipator_symmetricDissipator ket)).closure := by
  have hobs := not_exists_contractionSemigroup_jcGeneratorPMap_of_exists_adjoint_pos ket ωc ωa 1 γ
    (evalBosonPoly ket (limitCirclePumpingPoly (limitCircleAmp ket γ) ωc ωa))
    (symmetricDissipator ket)
    (isPolynomialPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa)
    (isSymmetricPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa)
    (isPolynomialDissipator_symmetricDissipator ket)
    (isSymmetricDissipator_symmetricDissipator ket)
    ⟨⟨limitCircleState ket, limitCircleState_mem_adjoint_domain_symmetricDissipator
        ket (limitCircleAmp ket γ) ωc ωa γ⟩,
      inner_adjoint_limitCircleState_symmetricDissipator_pos ket ωc ωa γ⟩
  exact ⟨isPolynomialPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa,
    isSymmetricPumping_limitCirclePumping ket (limitCircleAmp ket γ) ωc ωa,
    isPolynomialDissipator_symmetricDissipator ket,
    isSymmetricDissipator_symmetricDissipator ket,
    isNonposDissipator_symmetricDissipator ket,
    symmetricDissipator_ne_zero ket, hobs.1, hobs.2⟩

/-- Concrete counterexample on `CanonicalBosonSpace` with strictly positive parameters
`ωc = 1`, `ωa = 1`, `p = 1`, `γ = 1` and explicit nonzero dissipator
`symmetricDissipator canonicalBosonBasis`. -/
theorem counterexample_canonicalBosonSpace :
    IsPolynomialPumping canonicalBosonBasis
        (evalBosonPoly canonicalBosonBasis
          (limitCirclePumpingPoly (limitCircleAmp canonicalBosonBasis 1) 1 1)) ∧
      IsSymmetricPumping canonicalBosonBasis
        (evalBosonPoly canonicalBosonBasis
          (limitCirclePumpingPoly (limitCircleAmp canonicalBosonBasis 1) 1 1)) ∧
      IsPolynomialDissipator canonicalBosonBasis (symmetricDissipator canonicalBosonBasis) ∧
      IsSymmetricDissipator canonicalBosonBasis (symmetricDissipator canonicalBosonBasis) ∧
      IsNonposDissipator canonicalBosonBasis (symmetricDissipator canonicalBosonBasis)
        (isPolynomialDissipator_symmetricDissipator canonicalBosonBasis)
        (isSymmetricDissipator_symmetricDissipator canonicalBosonBasis) ∧
      symmetricDissipator canonicalBosonBasis ≠ 0 ∧
      ¬ TauCeti.Semigroups.IsMDissipative
          (jcGeneratorPMap canonicalBosonBasis 1 1 1 1
            (evalBosonPoly canonicalBosonBasis
              (limitCirclePumpingPoly (limitCircleAmp canonicalBosonBasis 1) 1 1))
            (symmetricDissipator canonicalBosonBasis)
            (isPolynomialPumping_limitCirclePumping canonicalBosonBasis
              (limitCircleAmp canonicalBosonBasis 1) 1 1)
            (isSymmetricPumping_limitCirclePumping canonicalBosonBasis
              (limitCircleAmp canonicalBosonBasis 1) 1 1)
            (isSymmetricDissipator_symmetricDissipator canonicalBosonBasis)).closure ∧
      ¬ ∃ U : TauCeti.Semigroups.ContractionSemigroup (HermitianHS CanonicalBosonSpace),
          U.toStronglyContinuousSemigroup.generator =
            (jcGeneratorPMap canonicalBosonBasis 1 1 1 1
              (evalBosonPoly canonicalBosonBasis
                (limitCirclePumpingPoly (limitCircleAmp canonicalBosonBasis 1) 1 1))
              (symmetricDissipator canonicalBosonBasis)
              (isPolynomialPumping_limitCirclePumping canonicalBosonBasis
                (limitCircleAmp canonicalBosonBasis 1) 1 1)
              (isSymmetricPumping_limitCirclePumping canonicalBosonBasis
                (limitCircleAmp canonicalBosonBasis 1) 1 1)
              (isSymmetricDissipator_symmetricDissipator canonicalBosonBasis)).closure :=
  counterexample_unrepaired_theorem_symmetricDissipator canonicalBosonBasis 1 1 1

/-- Existential counterexample on `CanonicalBosonSpace` refuting contraction-semigroup generation
under strictly positive standing parameters and hypotheses **H1–H3**. -/
theorem exists_counterexample_unrepaired_canonicalBosonSpace :
    ∃ (ωc ωa p γ : ℝ)
      (Ae : Module.End ℂ ↥(finiteKetSubmodule canonicalBosonBasis))
      (D : finiteRankComplexCore canonicalBosonBasis →ₗ[ℂ]
        finiteRankComplexCore canonicalBosonBasis)
      (hAe1 : IsPolynomialPumping canonicalBosonBasis Ae)
      (hAe2 : IsSymmetricPumping canonicalBosonBasis Ae)
      (hD1 : IsPolynomialDissipator canonicalBosonBasis D)
      (hD2 : IsSymmetricDissipator canonicalBosonBasis D),
      0 < ωc ∧ 0 < ωa ∧ p ≠ 0 ∧ 0 < γ ∧ D ≠ 0 ∧
        IsNonposDissipator canonicalBosonBasis D hD1 hD2 ∧
        ¬ TauCeti.Semigroups.IsMDissipative
            (jcGeneratorPMap canonicalBosonBasis ωc ωa p γ Ae D hAe1 hAe2 hD2).closure ∧
        ¬ ∃ U : TauCeti.Semigroups.ContractionSemigroup (HermitianHS CanonicalBosonSpace),
            U.toStronglyContinuousSemigroup.generator =
              (jcGeneratorPMap canonicalBosonBasis ωc ωa p γ Ae D hAe1 hAe2 hD2).closure := by
  have h := counterexample_canonicalBosonSpace
  exact ⟨1, 1, 1, 1,
    evalBosonPoly canonicalBosonBasis
      (limitCirclePumpingPoly (limitCircleAmp canonicalBosonBasis 1) 1 1),
    symmetricDissipator canonicalBosonBasis,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    one_pos, one_pos, one_ne_zero, one_pos,
    h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end MasterCounterexamples

end

end Papers.arxiv_2603_17553
