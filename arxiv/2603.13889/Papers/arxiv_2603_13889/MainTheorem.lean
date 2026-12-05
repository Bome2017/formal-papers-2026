module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Kaczorowski, Alberto Perelli, "A note
   on the invariants of the $L$-functions", arXiv:2603.13889v1, https://arxiv.org/abs/2603.13889v1,
   DOI: https://doi.org/10.7169/facm/240908-15-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13889.Transform

/-!
# Main Theorem: Invariants of $L$-Functions and Stable Rational Extensions

Formalizes the main theorem and auxiliary structural results of Jerzy Kaczorowski and Alberto
Perelli, *A note on the invariants of the $L$-functions* (`arXiv:2603.13889v1`, Funct. Approx.
Comment. Math. 73 (2025), no. 1, 91–96): a function $I(\omega, Q, \boldsymbol{\lambda},
\boldsymbol{\mu})$ of functional-equation data is an invariant if and only if it admits a rational
extension $I^*(R, \omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$ that is stable under the
Legendre–Gauss multiplication formula and the Euler factorial formulae.

## Main declarations

- `isInvariant_of_stable_rationalExtension`, `isInvariantFor_of_stable_rationalExtension`,
  `isSelbergInvariant_of_stable_rationalExtension`: sufficiency of a stable rational extension
  (Section 3, first paragraph).
- `eq_of_isReduced_stable_mult`, `eq_of_commensurable_stable_mult`,
  `isInvariant_of_depends_on_im_stable_mult`: Section 1 special cases where the factorial formula
  is avoided (reduced Gamma factors or $\gamma$-class number $h_F = 1$) or the rational prefactor
  can be ignored (functions depending only on $\omega, Q, \boldsymbol{\lambda},
  \mathrm{Im}(\boldsymbol{\mu})$).
- `canonicalRationalExtension`, `canonicalRationalExtension_eq_of_toRatFunc_eq`: explicit
  construction $\tilde{I}(\omega^*, q, (H^*(n; R\gamma))_{n=0}^\infty)$ of a stable rational
  extension from any invariant $I$ via Kaczorowski–Perelli (2002) Theorem 1 (Section 3), together
  with invariance under common-factor cancellation in `RatFunc ℂ`.
- `invariant_iff_exists_stable_rationalExtension`: main characterization theorem on admissible
  Gamma factors (Section 1, Theorem).
- `selbergInvariant_iff_exists_stable_rationalExtension`: $\mathcal{S}^\sharp$-wide
  characterization across all $F \in \mathcal{S}^\sharp$.
- `invariantFor_iff_exists_stable_rationalExtension`: relative characterization for a fixed
  $F \in \mathcal{S}^\sharp$.
- `tupleInvariant_iff_exists_stable_rationalExtension`: tuple-indexed data characterization on
  $(\omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$.
- `isInvariant_degree`, `isInvariant_structuralConductor`, `isInvariant_invRootNumber`,
  `isInvariant_hInvariant`, `isInvariantFor_riemannZeta_invariants`, `not_isInvariant_conductor`:
  instantiations on $d_F, q_F, \omega_F, H_F(n)$, $\zeta(s) \in \mathcal{S}^\sharp$, and a
  non-invariance witness for raw $Q$.

## Source correspondence

- `note-invar.tex` (`arXiv:2603.13889v1`):
  - Section 1 (`\label{prop}`, Theorem, $h_F = 1$, reduced, and $\mathrm{Im}(\boldsymbol{\mu})$
    remarks): `invariant_iff_exists_stable_rationalExtension`,
    `selbergInvariant_iff_exists_stable_rationalExtension`,
    `invariantFor_iff_exists_stable_rationalExtension`,
    `tupleInvariant_iff_exists_stable_rationalExtension`,
    `eq_of_isReduced_stable_mult`, `eq_of_commensurable_stable_mult`,
    `isInvariant_of_depends_on_im_stable_mult`.
  - Section 1 & Section 2 (invariance of $d_F, q_F, \omega_F, H_F(n)$):
    `isInvariant_degree`, `isInvariant_structuralConductor`, `isInvariant_invRootNumber`,
    `isInvariant_hInvariant`.
  - Section 3 (sufficiency and explicit construction
    $\tilde{I}(\omega^*, q, (H^*(n; R\gamma))_{n=0}^\infty)$):
    `isInvariant_of_stable_rationalExtension`, `canonicalRationalExtension`,
    `rationalExtension_canonicalRationalExtension`,
    `isStableUnderFormulae_canonicalRationalExtension`.

## Formalization Notes

None.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2603_13889

open SelbergClass

/-! ### 1. Sufficiency and Section 1 Special Cases -/

private lemma eq_of_stable_extension_eq {I : GammaFactor → ℂ}
    {IStar : RationalGammaFactor → ℂ} (hstab : IsStableUnderFormulae IStar)
    {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible)
    (heq : FunctionalEquationEquiv g₁ g₂)
    (hext : ∀ {rg : RationalGammaFactor}, rg.IsAdmissible → rg.IsConstant →
      (rg.gamma = g₁ ∨ rg.gamma = g₂) → IStar rg = I rg.gamma) :
    I g₁ = I g₂ := by
  obtain ⟨κ, hκ, hreach⟩ := formulaReachable_of_functionalEquationEquiv hg₁ hg₂ heq
  let rg₁ := RationalGammaFactor.ofGammaFactor g₁
  let rg₂ : RationalGammaFactor := { leadCoeff := κ, zeros := 0, poles := 0, gamma := g₂ }
  have hadm₁ : rg₁.IsAdmissible := (RationalGammaFactor.isAdmissible_ofGammaFactor_iff g₁).mpr hg₁
  have hadm₂ : rg₂.IsAdmissible := (RationalGammaFactor.isAdmissible_def rg₂).mpr ⟨hκ, hg₂⟩
  have hconst₁ : rg₁.IsConstant := by simp [rg₁]
  have hconst₂ : rg₂.IsConstant := (RationalGammaFactor.isConstant_def rg₂).mpr rfl
  calc I g₁ = I rg₁.gamma := by simp [rg₁]
    _ = IStar rg₁ := (hext hadm₁ hconst₁ (Or.inl (by simp [rg₁]))).symm
    _ = IStar rg₂ := hstab.eq_of_formulaReachable hadm₁ hreach
    _ = I g₂ := hext hadm₂ hconst₂ (Or.inr rfl)

/-- **Main Theorem (Sufficiency, Section 3 of `arXiv:2603.13889v1`).**
If $I$ admits a rational extension $I^*$ that is stable under the multiplication and factorial
formulae, then $I$ takes equal values on all functional-equation-equivalent admissible Gamma
factors. -/
theorem isInvariant_of_stable_rationalExtension {I : GammaFactor → ℂ}
    {IStar : RationalGammaFactor → ℂ}
    (hext : RationalExtension I IStar) (hstab : IsStableUnderFormulae IStar) :
    IsInvariant I := by
  rw [rationalExtension_def] at hext
  rw [isInvariant_def]
  intro g₁ g₂ hg₁ hg₂ heq
  exact eq_of_stable_extension_eq hstab hg₁ hg₂ heq fun hadm hconst _ ↦ hext hadm hconst

/-- Relative sufficiency for a specific $L$-function $F \in \mathcal{S}^\sharp$. -/
theorem isInvariantFor_of_stable_rationalExtension {F : ExtendedSelbergFunction}
    (hF : F.IsExtendedSelbergClass) {I : GammaFactor → ℂ}
    {IStar : RationalGammaFactor → ℂ}
    (hext : RationalExtension I IStar) (hstab : IsStableUnderFormulae IStar) :
    IsInvariantFor F I :=
  IsInvariant.isInvariantFor hF (isInvariant_of_stable_rationalExtension hext hstab)

/-- $\mathcal{S}^\sharp$-wide sufficiency: any function admitting a stable rational extension is
an invariant across all $F \in \mathcal{S}^\sharp$. -/
theorem isSelbergInvariant_of_stable_rationalExtension {I : GammaFactor → ℂ}
    {IStar : RationalGammaFactor → ℂ}
    (hext : RationalExtension I IStar) (hstab : IsStableUnderFormulae IStar) :
    IsSelbergInvariant I :=
  (isInvariant_of_stable_rationalExtension hext hstab).isSelbergInvariant

private lemma eq_of_multSymmReachable_stable_mult {I : GammaFactor → ℂ}
    (hmult : ∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → MultStep rg rg' →
      I rg.gamma = I rg'.gamma)
    {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible)
    (hreach : MultSymmReachable (RationalGammaFactor.ofGammaFactor g₁)
      (RationalGammaFactor.ofGammaFactor g₂)) :
    I g₁ = I g₂ := by
  have hadm₀ : (RationalGammaFactor.ofGammaFactor g₁).IsAdmissible :=
    (RationalGammaFactor.isAdmissible_ofGammaFactor_iff g₁).mpr hg₁
  have hgen : ∀ {u v : RationalGammaFactor}, u.IsAdmissible → MultSymmReachable u v →
      I u.gamma = I v.gamma := by
    intro u v hadm hmr
    rw [multSymmReachable_def] at hmr
    induction hmr with
    | refl => rfl
    | @tail b c h_ab h_bc ih =>
      have hadm_b : b.IsAdmissible :=
        FormulaReachable.isAdmissible
          (MultSymmReachable.formulaReachable ((multSymmReachable_def _ _).mpr h_ab)) hadm
      rw [multSymmStep_def] at h_bc
      rcases h_bc with hs | hs
      · exact ih.trans (hmult hadm_b hs)
      · exact ih.trans (hmult (hs.isAdmissible_of_right hadm_b) hs).symm
  simpa using hgen hadm₀ hreach

/-- **Section 1 Reduced-Case Remark (`arXiv:2603.13889v1`, Section 1).**
For *reduced* Gamma factors ($0 \le \mathrm{Re}(\mu_j) < 1$), stability under the Legendre–Gauss
multiplication formula alone (without any rational extension or factorial-formula stability)
already implies equality on functional-equation-equivalent reduced Gamma factors. -/
theorem eq_of_isReduced_stable_mult {I : GammaFactor → ℂ}
    (hmult : ∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → MultStep rg rg' →
      I rg.gamma = I rg'.gamma)
    {g₁ g₂ : GammaFactor} (hred₁ : g₁.IsReduced) (hred₂ : g₂.IsReduced)
    (heq : FunctionalEquationEquiv g₁ g₂) :
    I g₁ = I g₂ :=
  eq_of_multSymmReachable_stable_mult hmult hred₁.isAdmissible
    (multSymmReachable_of_isReduced_functionalEquationEquiv hred₁ hred₂ heq)

/-- **Section 1 Commensurable-Scale ($h_F = 1$) Remark (`arXiv:2603.13889v1`, Section 1).**
When all scales $\lambda_j$ are mutually commensurable ($\lambda_i / \lambda_j \in \mathbb{Q}$,
i.e. $\gamma$-class number $h_F = 1$), stability under the Legendre–Gauss multiplication formula
alone already implies equality on functional-equation-equivalent admissible Gamma factors. -/
theorem eq_of_commensurable_stable_mult {I : GammaFactor → ℂ}
    (hmult : ∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → MultStep rg rg' →
      I rg.gamma = I rg'.gamma)
    {g₁ g₂ : GammaFactor} (hg₁ : g₁.IsAdmissible) (hg₂ : g₂.IsAdmissible)
    (hcomm : ∀ p ∈ g₁.factors, ∀ q ∈ g₁.factors,
      ∃ (a b : ℕ), a ≠ 0 ∧ b ≠ 0 ∧ (b : ℝ) * p.1 = (a : ℝ) * q.1)
    (heq : FunctionalEquationEquiv g₁ g₂) :
    I g₁ = I g₂ :=
  eq_of_multSymmReachable_stable_mult hmult hg₁
    (multSymmReachable_of_commensurable_functionalEquationEquiv hg₁ hg₂ hcomm heq)

/-- **Section 1 Imaginary-Shift Remark (`arXiv:2603.13889v1`, Section 1).**
If $I$ is stable under the multiplication formula and depends only on
$\omega, Q, \boldsymbol{\lambda}$, and $\mathrm{Im}(\boldsymbol{\mu})$ (ignoring
$\mathrm{Re}(\boldsymbol{\mu})$), then $I^*(R\gamma) := I(\gamma)$ (ignoring $R(s)$) is a stable
rational extension of $I$, so $I$ is globally an invariant. -/
theorem isInvariant_of_depends_on_im_stable_mult {I : GammaFactor → ℂ}
    (hmult : ∀ {rg rg' : RationalGammaFactor}, rg.IsAdmissible → MultStep rg rg' →
      I rg.gamma = I rg'.gamma)
    (him : ∀ {g₁ g₂ : GammaFactor}, g₁.IsAdmissible → g₂.IsAdmissible →
      g₁.omega = g₂.omega → g₁.conductor = g₂.conductor →
      g₁.factors.map (fun p ↦ (p.1, p.2.im)) = g₂.factors.map (fun p ↦ (p.1, p.2.im)) →
      I g₁ = I g₂) :
    IsInvariant I := by
  refine isInvariant_of_stable_rationalExtension (I := I) (IStar := fun rg ↦ I rg.gamma)
    ((rationalExtension_def _ _).mpr fun _ _ ↦ rfl)
    ((isStableUnderFormulae_def _).mpr ⟨fun hadm hs ↦ hmult hadm hs, ?_, ?_⟩)
  · intro rg rg' hadm hs
    have hadm' := hs.isAdmissible hadm
    rw [factExpandStep_def] at hs
    obtain ⟨lam, mu, M, _, _, hf, _, _, _, hω, hQ, hf'⟩ := hs
    exact him hadm.gamma_isAdmissible hadm'.gamma_isAdmissible hω.symm hQ.symm (by simp [hf, hf'])
  · intro rg rg' hadm hs
    have hadm' := hs.isAdmissible hadm
    rw [factContractStep_def] at hs
    obtain ⟨lam, mu, M, _, _, hf, _, _, _, hω, hQ, hf'⟩ := hs
    exact him hadm.gamma_isAdmissible hadm'.gamma_isAdmissible hω.symm hQ.symm (by simp [hf, hf'])

/-! ### 2. Explicit Construction of the Stable Rational Extension (Section 3) -/

/-- Choose a canonical admissible `GammaFactor` realizing a given `BasicInvariants` triple
$(\omega^*, q, (H_n)_{n \in \mathbb{N}})$ whenever one exists. -/
noncomputable def gammaFactorOfBasicInvariants (d : BasicInvariants) : GammaFactor := by
  classical
  exact if h : ∃ g : GammaFactor, g.IsAdmissible ∧ basicInvariantsOfGammaFactor g = d then
    Classical.choose h
  else
    { omega := 1, conductor := 1, factors := 0 }

/-- The induced function $\tilde{I}(\omega^*, q, (H_n)_{n=0}^\infty)$ on basic invariant triples. -/
noncomputable def factorThroughBasicInvariants (I : GammaFactor → ℂ) (d : BasicInvariants) : ℂ :=
  I (gammaFactorOfBasicInvariants d)

theorem factorThroughBasicInvariants_def (I : GammaFactor → ℂ) (d : BasicInvariants) :
    factorThroughBasicInvariants I d = I (gammaFactorOfBasicInvariants d) := by rfl

/-- When $I$ is an invariant, $I(\gamma) = \tilde{I}(\omega^*, q, (H_n(\gamma))_{n=0}^\infty)$ for
every admissible `GammaFactor` $\gamma$, by Kaczorowski–Perelli (2002) Theorem 1. -/
theorem factorThroughBasicInvariants_basicInvariantsOfGammaFactor {I : GammaFactor → ℂ}
    (hI : IsInvariant I) {g : GammaFactor} (hg : g.IsAdmissible) :
    factorThroughBasicInvariants I (basicInvariantsOfGammaFactor g) = I g := by
  classical
  have hex : ∃ g' : GammaFactor,
      g'.IsAdmissible ∧ basicInvariantsOfGammaFactor g' = basicInvariantsOfGammaFactor g :=
    ⟨g, hg, rfl⟩
  have hdef : gammaFactorOfBasicInvariants (basicInvariantsOfGammaFactor g) =
      Classical.choose hex := dite_eq_left hex
  have hspec := Classical.choose_spec hex
  rw [factorThroughBasicInvariants_def, hdef]
  exact ((isInvariant_def I).mp hI) hspec.1 hg
    (functionalEquationEquiv_of_basicInvariants_eq hspec.1 hg hspec.2)

/-- **Explicit Stable Rational Extension (`arXiv:2603.13889v1`, Section 3).**
Given $I$, define
$$I^*(R, \omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu}) :=
  \tilde{I}\bigl(\omega^*,\, q,\, (H^*(n; R\gamma))_{n=0}^\infty\bigr).$$ -/
noncomputable def canonicalRationalExtension (I : GammaFactor → ℂ)
    (rg : RationalGammaFactor) : ℂ :=
  factorThroughBasicInvariants I rg.basicInvariants

theorem canonicalRationalExtension_def (I : GammaFactor → ℂ) (rg : RationalGammaFactor) :
    canonicalRationalExtension I rg = factorThroughBasicInvariants I rg.basicInvariants := by rfl

/-- `canonicalRationalExtension I` depends only on the rational function `rg.toRatFunc : RatFunc ℂ`
and `rg.gamma` (cancelling common linear factors $(s - \alpha)/(s - \alpha)$ leaves $I^*$
unchanged). -/
theorem canonicalRationalExtension_eq_of_toRatFunc_eq (I : GammaFactor → ℂ)
    {rg₁ rg₂ : RationalGammaFactor} (h₁ : rg₁.leadCoeff ≠ 0) (h₂ : rg₂.leadCoeff ≠ 0)
    (hrat : rg₁.toRatFunc = rg₂.toRatFunc) (hgam : rg₁.gamma = rg₂.gamma) :
    canonicalRationalExtension I rg₁ = canonicalRationalExtension I rg₂ := by
  rw [canonicalRationalExtension_def, canonicalRationalExtension_def,
    basicInvariants_eq_of_toRatFunc_eq h₁ h₂ hrat hgam]

/-- Whenever $I$ is an invariant, `canonicalRationalExtension I` is a rational extension of $I$. -/
theorem rationalExtension_canonicalRationalExtension {I : GammaFactor → ℂ}
    (hI : IsInvariant I) :
    RationalExtension I (canonicalRationalExtension I) := by
  rw [rationalExtension_def]
  intro rg hadm hconst
  rw [canonicalRationalExtension_def, RationalGammaFactor.basicInvariants_eq_of_isConstant hconst]
  exact factorThroughBasicInvariants_basicInvariantsOfGammaFactor hI hadm.gamma_isAdmissible

/-- For every function $I$, `canonicalRationalExtension I` is stable under the multiplication and
factorial formulae because $\omega^*$, $q$, and $H^*(n; R\gamma)$ are invariant under all three
transformations. -/
theorem isStableUnderFormulae_canonicalRationalExtension (I : GammaFactor → ℂ) :
    IsStableUnderFormulae (canonicalRationalExtension I) := by
  rw [isStableUnderFormulae_def]
  refine ⟨?_, ?_, ?_⟩
  · intro rg rg' _ hstep
    rw [canonicalRationalExtension_def, canonicalRationalExtension_def,
      basicInvariants_eq_of_multStep hstep]
  · intro rg rg' _ hstep
    rw [canonicalRationalExtension_def, canonicalRationalExtension_def,
      basicInvariants_eq_of_factExpandStep hstep]
  · intro rg rg' _ hstep
    rw [canonicalRationalExtension_def, canonicalRationalExtension_def,
      basicInvariants_eq_of_factContractStep hstep]

/-! ### 3. Main Characterization Theorems -/

/-- **Main Theorem (`arXiv:2603.13889v1`, Section 1).**
A function $I$ of admissible Gamma-factor data is an invariant if and only if it has a rational
extension $I^*$ that is stable under the Legendre–Gauss multiplication formula and the Euler
factorial formulae. -/
theorem invariant_iff_exists_stable_rationalExtension (I : GammaFactor → ℂ) :
    IsInvariant I ↔
      ∃ IStar : RationalGammaFactor → ℂ,
        RationalExtension I IStar ∧ IsStableUnderFormulae IStar :=
  ⟨fun hI ↦ ⟨canonicalRationalExtension I,
      rationalExtension_canonicalRationalExtension hI,
      isStableUnderFormulae_canonicalRationalExtension I⟩,
   fun ⟨_, hext, hstab⟩ ↦ isInvariant_of_stable_rationalExtension hext hstab⟩

/-- **$\mathcal{S}^\sharp$-Wide Characterization (`arXiv:2603.13889v1`, Section 1).**
A function $I$ of admissible Gamma-factor data depends only on $F \in \mathcal{S}^\sharp$ across
all $F \in \mathcal{S}^\sharp$ (`IsSelbergInvariant I`) if and only if there exists a formula-stable
function $I^*$ on rational-extended Gamma factors agreeing with $I$ on every constant-extended
Gamma factor of every $F \in \mathcal{S}^\sharp$. -/
theorem selbergInvariant_iff_exists_stable_rationalExtension (I : GammaFactor → ℂ) :
    IsSelbergInvariant I ↔
      ∃ IStar : RationalGammaFactor → ℂ,
        (∀ {F : ExtendedSelbergFunction} {rg : RationalGammaFactor},
          F.IsExtendedSelbergClass → rg.IsAdmissible → rg.IsConstant →
          HasFunctionalEquation F.funVal rg.gamma → IStar rg = I rg.gamma) ∧
        IsStableUnderFormulae IStar := by
  classical
  constructor
  · intro hIS
    let realizable (g : GammaFactor) : Prop :=
      ∃ F : ExtendedSelbergFunction, F.IsExtendedSelbergClass ∧ HasFunctionalEquation F.funVal g
    let I_glob : GammaFactor → ℂ := fun g ↦ if realizable g then I g else 0
    have hI_glob : IsInvariant I_glob := by
      rw [isInvariant_def]
      intro g₁ g₂ hg₁ hg₂ heq
      by_cases hr₁ : realizable g₁
      · obtain ⟨F, hF, hfe₁⟩ := hr₁
        have hfe₂ : HasFunctionalEquation F.funVal g₂ :=
          HasFunctionalEquation.of_functionalEquationEquiv hfe₁ heq
        have hr₂ : realizable g₂ := ⟨F, hF, hfe₂⟩
        have h1 : realizable g₁ := ⟨F, hF, hfe₁⟩
        simp only [I_glob, h1, hr₂, ↓reduceIte]
        exact ((isInvariantFor_def F I).mp ((isSelbergInvariant_def I).mp hIS hF))
          hg₁ hg₂ hfe₁ hfe₂
      · have hr₂ : ¬ realizable g₂ := fun ⟨F, hF, hfe₂⟩ ↦
          hr₁ ⟨F, hF, HasFunctionalEquation.of_functionalEquationEquiv hfe₂ heq.symm⟩
        simp [I_glob, hr₁, hr₂]
    refine ⟨canonicalRationalExtension I_glob, ?_,
      isStableUnderFormulae_canonicalRationalExtension I_glob⟩
    intro F rg hF hadm hconst hfe
    have hext := (rationalExtension_def _ _).mp
      (rationalExtension_canonicalRationalExtension hI_glob) hadm hconst
    have hr : realizable rg.gamma := ⟨F, hF, hfe⟩
    rw [hext]
    simp [I_glob, hr]
  · rintro ⟨IStar, hext, hstab⟩
    rw [isSelbergInvariant_def]
    intro F hF
    rw [isInvariantFor_def]
    intro g₁ g₂ hg₁ hg₂ hfe₁ hfe₂
    have heq : FunctionalEquationEquiv g₁ g₂ :=
      (functionalEquationEquiv_def g₁ g₂).mpr (hF.gammaFactor_eq_const_mul hg₁ hg₂ hfe₁ hfe₂)
    exact eq_of_stable_extension_eq hstab hg₁ hg₂ heq fun hadm hconst hor ↦ by
      rcases hor with hrg | hrg <;> exact hext hF hadm hconst (hrg ▸ ‹_›)

/-- Relative characterization for a fixed $L$-function $F \in \mathcal{S}^\sharp$: $I$ is an
invariant for $F$ if and only if there exists a formula-stable function $I^*$ on rational-extended
Gamma factors that agrees with $I$ on every constant-extended Gamma factor of $F$. -/
theorem invariantFor_iff_exists_stable_rationalExtension {F : ExtendedSelbergFunction}
    (hF : F.IsExtendedSelbergClass) (I : GammaFactor → ℂ) :
    IsInvariantFor F I ↔
      ∃ IStar : RationalGammaFactor → ℂ,
        (∀ {rg : RationalGammaFactor}, rg.IsAdmissible → rg.IsConstant →
          HasFunctionalEquation F.funVal rg.gamma → IStar rg = I rg.gamma) ∧
        IsStableUnderFormulae IStar := by
  classical
  constructor
  · intro hIF
    obtain ⟨gF, hgF, hfeF, _⟩ := hF.exists_gammaFactor
    let I_glob : GammaFactor → ℂ := fun g ↦
      if FunctionalEquationEquiv g gF then I g else I gF
    have hI_glob : IsInvariant I_glob := by
      rw [isInvariant_def]
      intro g₁ g₂ hg₁ hg₂ heq₁₂
      by_cases h1 : FunctionalEquationEquiv g₁ gF
      · have h2 : FunctionalEquationEquiv g₂ gF := heq₁₂.symm.trans h1
        simp only [I_glob, h1, h2, ↓reduceIte]
        exact ((isInvariantFor_def F I).mp hIF) hg₁ hg₂
          (HasFunctionalEquation.of_functionalEquationEquiv hfeF h1.symm)
          (HasFunctionalEquation.of_functionalEquationEquiv hfeF h2.symm)
      · have h2 : ¬ FunctionalEquationEquiv g₂ gF := fun h2 ↦ h1 (heq₁₂.trans h2)
        simp [I_glob, h1, h2]
    refine ⟨canonicalRationalExtension I_glob, ?_,
      isStableUnderFormulae_canonicalRationalExtension I_glob⟩
    intro rg hadm hconst hfe
    have hext := (rationalExtension_def _ _).mp
      (rationalExtension_canonicalRationalExtension hI_glob) hadm hconst
    rw [hext]
    have heqF : FunctionalEquationEquiv rg.gamma gF :=
      (functionalEquationEquiv_def rg.gamma gF).mpr
        (hF.gammaFactor_eq_const_mul hadm.gamma_isAdmissible hgF hfe hfeF)
    simp [I_glob, heqF]
  · rintro ⟨IStar, hext, hstab⟩
    rw [isInvariantFor_def]
    intro g₁ g₂ hg₁ hg₂ hfe₁ hfe₂
    have heq : FunctionalEquationEquiv g₁ g₂ :=
      (functionalEquationEquiv_def g₁ g₂).mpr (hF.gammaFactor_eq_const_mul hg₁ hg₂ hfe₁ hfe₂)
    exact eq_of_stable_extension_eq hstab hg₁ hg₂ heq fun hadm hconst hor ↦ by
      rcases hor with hrg | hrg <;> exact hext hadm hconst (hrg ▸ ‹_›)

private lemma gammaFactorOfData_toList (g : GammaFactor) :
    gammaFactorOfData g.omega g.conductor
      (fun i : Fin g.factors.toList.length ↦ (g.factors.toList[i]).1)
      (fun i : Fin g.factors.toList.length ↦ (g.factors.toList[i]).2) = g := by
  refine GammaFactor.ext (by simp) (by simp) ?_
  have hdef :
      (gammaFactorOfData g.omega g.conductor
        (fun i : Fin g.factors.toList.length ↦ (g.factors.toList[i]).1)
        (fun i : Fin g.factors.toList.length ↦ (g.factors.toList[i]).2)).factors =
        Multiset.ofList ((List.finRange g.factors.toList.length).map fun i ↦
          ((g.factors.toList[i]).1, (g.factors.toList[i]).2)) := by
    rw [gammaFactorOfData_factors]
    rfl
  have hlist :
      ((List.finRange g.factors.toList.length).map fun i ↦
        ((g.factors.toList[i]).1, (g.factors.toList[i]).2)) = g.factors.toList :=
    List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
  rw [hdef, hlist, Multiset.coe_toList]

/-- Tuple-indexed data formulation of the Main Theorem directly on
$I(\omega, Q, \boldsymbol{\lambda}, \boldsymbol{\mu})$. -/
theorem tupleInvariant_iff_exists_stable_rationalExtension
    (ITuple : ∀ {r : ℕ}, ℂ → ℝ → (Fin r → ℝ) → (Fin r → ℂ) → ℂ) :
    (∀ {r₁ r₂ : ℕ} {ω₁ ω₂ : ℂ} {Q₁ Q₂ : ℝ} {lam₁ : Fin r₁ → ℝ} {mu₁ : Fin r₁ → ℂ}
      {lam₂ : Fin r₂ → ℝ} {mu₂ : Fin r₂ → ℂ},
      (gammaFactorOfData ω₁ Q₁ lam₁ mu₁).IsAdmissible →
      (gammaFactorOfData ω₂ Q₂ lam₂ mu₂).IsAdmissible →
      FunctionalEquationEquiv (gammaFactorOfData ω₁ Q₁ lam₁ mu₁)
        (gammaFactorOfData ω₂ Q₂ lam₂ mu₂) →
      ITuple ω₁ Q₁ lam₁ mu₁ = ITuple ω₂ Q₂ lam₂ mu₂) ↔
    ∃ IStar : RationalGammaFactor → ℂ,
      (∀ {r : ℕ} {rg : RationalGammaFactor} {lam : Fin r → ℝ} {mu : Fin r → ℂ},
        rg.IsAdmissible → rg.IsConstant →
        rg.gamma = gammaFactorOfData rg.gamma.omega rg.gamma.conductor lam mu →
        IStar rg = ITuple rg.gamma.omega rg.gamma.conductor lam mu) ∧
      IsStableUnderFormulae IStar := by
  constructor
  · intro hinv
    let I : GammaFactor → ℂ := fun g ↦
      let l := g.factors.toList
      ITuple g.omega g.conductor (fun i : Fin l.length ↦ (l[i]).1)
        (fun i : Fin l.length ↦ (l[i]).2)
    have hI_data : ∀ {r : ℕ} (ω : ℂ) (Q : ℝ) (lam : Fin r → ℝ) (mu : Fin r → ℂ),
        (gammaFactorOfData ω Q lam mu).IsAdmissible →
        I (gammaFactorOfData ω Q lam mu) = ITuple ω Q lam mu := by
      intro r ω Q lam mu hadm
      have hto := gammaFactorOfData_toList (gammaFactorOfData ω Q lam mu)
      have heq : FunctionalEquationEquiv
          (gammaFactorOfData (gammaFactorOfData ω Q lam mu).omega
            (gammaFactorOfData ω Q lam mu).conductor
            (fun i : Fin (gammaFactorOfData ω Q lam mu).factors.toList.length ↦
              ((gammaFactorOfData ω Q lam mu).factors.toList[i]).1)
            (fun i : Fin (gammaFactorOfData ω Q lam mu).factors.toList.length ↦
              ((gammaFactorOfData ω Q lam mu).factors.toList[i]).2))
          (gammaFactorOfData ω Q lam mu) := by
        rw [hto]
        exact FunctionalEquationEquiv.refl _
      have hadm_list :
          (gammaFactorOfData (gammaFactorOfData ω Q lam mu).omega
            (gammaFactorOfData ω Q lam mu).conductor
            (fun i : Fin (gammaFactorOfData ω Q lam mu).factors.toList.length ↦
              ((gammaFactorOfData ω Q lam mu).factors.toList[i]).1)
            (fun i : Fin (gammaFactorOfData ω Q lam mu).factors.toList.length ↦
              ((gammaFactorOfData ω Q lam mu).factors.toList[i]).2)).IsAdmissible := by
        rwa [hto]
      simpa [I] using hinv hadm_list hadm heq
    have hI : IsInvariant I := by
      rw [isInvariant_def]
      intro g₁ g₂ hg₁ hg₂ heq
      have hg₁_eq := gammaFactorOfData_toList g₁
      have hg₂_eq := gammaFactorOfData_toList g₂
      dsimp [I]
      rw [← hg₁_eq] at hg₁ heq
      rw [← hg₂_eq] at hg₂ heq
      exact hinv hg₁ hg₂ heq
    obtain ⟨IStar, hext, hstab⟩ := (invariant_iff_exists_stable_rationalExtension I).mp hI
    refine ⟨IStar, ?_, hstab⟩
    intro r rg lam mu hadm hconst hrg
    have hadm_data :
        (gammaFactorOfData rg.gamma.omega rg.gamma.conductor lam mu).IsAdmissible := by
      rw [← hrg]
      exact hadm.gamma_isAdmissible
    rw [(rationalExtension_def _ _).mp hext hadm hconst, hrg,
      hI_data rg.gamma.omega rg.gamma.conductor lam mu hadm_data]
    simp
  · rintro ⟨IStar, hext, hstab⟩ r₁ r₂ ω₁ ω₂ Q₁ Q₂ lam₁ mu₁ lam₂ mu₂ hg₁ hg₂ heq
    obtain ⟨κ, hκ, hreach⟩ := formulaReachable_of_functionalEquationEquiv hg₁ hg₂ heq
    let rg₁ := RationalGammaFactor.ofGammaFactor (gammaFactorOfData ω₁ Q₁ lam₁ mu₁)
    let rg₂ : RationalGammaFactor :=
      { leadCoeff := κ, zeros := 0, poles := 0, gamma := gammaFactorOfData ω₂ Q₂ lam₂ mu₂ }
    have hadm₁ : rg₁.IsAdmissible :=
      (RationalGammaFactor.isAdmissible_ofGammaFactor_iff _).mpr hg₁
    have hadm₂ : rg₂.IsAdmissible := (RationalGammaFactor.isAdmissible_def rg₂).mpr ⟨hκ, hg₂⟩
    have hconst₁ : rg₁.IsConstant := by simp [rg₁]
    have hconst₂ : rg₂.IsConstant := (RationalGammaFactor.isConstant_def rg₂).mpr rfl
    have h1 : IStar rg₁ = ITuple ω₁ Q₁ lam₁ mu₁ := by
      simpa [rg₁] using hext (lam := lam₁) (mu := mu₁) hadm₁ hconst₁ (by simp [rg₁])
    have h2 : IStar rg₂ = ITuple ω₂ Q₂ lam₂ mu₂ := by
      simpa [rg₂] using hext (lam := lam₂) (mu := mu₂) hadm₂ hconst₂ (by simp [rg₂])
    exact h1.symm.trans ((hstab.eq_of_formulaReachable hadm₁ hreach).trans h2)

/-! ### 4. Instantiation on Classical Invariants, $\zeta(s)$, and Non-Invariance Witness -/

/-- The degree $d_F = 2 \sum_{j=1}^r \lambda_j$ is an invariant (`arXiv:2603.13889v1`, Section 1),
proved via `isInvariant_of_depends_on_im_stable_mult`. -/
theorem isInvariant_degree : IsInvariant (fun g : GammaFactor ↦ (g.degree : ℂ)) := by
  refine isInvariant_of_depends_on_im_stable_mult
    (fun _ h ↦ by simp [degree_eq_of_multStep h]) fun _ _ _ _ hmap ↦ ?_
  have hfst := congrArg (Multiset.map Prod.fst) hmap
  simp only [Multiset.map_map, Function.comp_apply] at hfst
  rw [GammaFactor.degree_def, GammaFactor.degree_def, hfst]

/-- The structural conductor $q_F = (2\pi)^{d_F} Q^2 \prod_{j=1}^r \lambda_j^{2\lambda_j}$ is an
invariant (`arXiv:2603.13889v1`, Section 1). -/
theorem isInvariant_structuralConductor :
    IsInvariant (fun g : GammaFactor ↦ (g.structuralConductor : ℂ)) := by
  refine isInvariant_of_depends_on_im_stable_mult
    (fun _ h ↦ by simp [structuralConductor_eq_of_multStep h]) fun _ _ _ hQ hmap ↦ ?_
  have hfst := congrArg (Multiset.map Prod.fst) hmap
  simp only [Multiset.map_map, Function.comp_apply] at hfst
  have hdeg : ∀ a b : GammaFactor,
      a.factors.map Prod.fst = b.factors.map Prod.fst → a.degree = b.degree := fun a b h ↦ by
    rw [GammaFactor.degree_def, GammaFactor.degree_def, h]
  have harch : ∀ a b : GammaFactor,
      a.factors.map Prod.fst = b.factors.map Prod.fst →
        a.archLambdaProd = b.archLambdaProd := fun a b h ↦ by
    rw [GammaFactor.archLambdaProd_def, GammaFactor.archLambdaProd_def]
    have h2 := congrArg (Multiset.map fun x : ℝ ↦ x ^ (2 * x)) h
    simpa [Multiset.map_map] using congrArg Multiset.prod h2
  rw [GammaFactor.structuralConductor_def, GammaFactor.structuralConductor_def,
    hdeg _ _ hfst, hQ, harch _ _ hfst]

/-- The invariant root number $\omega_F = \omega \prod_{j=1}^r \lambda_j^{-2i\mathrm{Im}(\mu_j)}$
is an invariant (`arXiv:2603.13889v1`, Section 1). -/
theorem isInvariant_invRootNumber : IsInvariant GammaFactor.invRootNumber := by
  refine isInvariant_of_depends_on_im_stable_mult
    (fun _ h ↦ invRootNumber_eq_of_multStep h) fun _ _ hω _ hmap ↦ ?_
  rw [GammaFactor.invRootNumber_def, GammaFactor.invRootNumber_def, hω]
  have h2 := congrArg
    (Multiset.map fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (-(2 * Complex.I * (q.2 : ℂ)))) hmap
  simp only [Multiset.map_map, Function.comp_apply] at h2
  rw [congrArg Multiset.prod h2]

/-- For every $n \in \mathbb{N}$, the Kaczorowski–Perelli Bernoulli invariant
$H_F(n) = 2 \sum_{j=1}^r B_n(\mu_j) / \lambda_j^{n-1}$ is an invariant with stable rational
extension $H^*(n; R\gamma)$ (`arXiv:2603.13889v1`, Sections 1–2). -/
theorem isInvariant_hInvariant (n : ℕ) : IsInvariant (fun g : GammaFactor ↦ g.hInvariant n) := by
  refine isInvariant_of_stable_rationalExtension (I := fun g : GammaFactor ↦ g.hInvariant n)
    (IStar := fun rg ↦ rg.hStarInvariant n)
    ((rationalExtension_def _ _).mpr fun _ hc ↦
      RationalGammaFactor.hStarInvariant_eq_hInvariant_of_isConstant hc n)
    ((isStableUnderFormulae_def _).mpr
      ⟨fun _ h ↦ hStarInvariant_eq_of_multStep h n,
       fun _ h ↦ hStarInvariant_eq_of_factExpandStep h n,
       fun _ h ↦ hStarInvariant_eq_of_factContractStep h n⟩)

/-- Concrete instantiation on the Riemann zeta function $\zeta(s) \in \mathcal{S}^\sharp$:
$d_\zeta$, $q_\zeta$, $\omega_\zeta$, and $H_\zeta(n)$ are independent of the choice of admissible
Gamma factor in the functional equation of $\zeta(s)$. -/
theorem isInvariantFor_riemannZeta_invariants :
    IsInvariantFor SelbergLFunction.riemannZeta.toExtendedSelbergFunction
      (fun g : GammaFactor ↦ (g.degree : ℂ)) ∧
    IsInvariantFor SelbergLFunction.riemannZeta.toExtendedSelbergFunction
      (fun g : GammaFactor ↦ (g.structuralConductor : ℂ)) ∧
    IsInvariantFor SelbergLFunction.riemannZeta.toExtendedSelbergFunction
      GammaFactor.invRootNumber ∧
    ∀ n : ℕ, IsInvariantFor SelbergLFunction.riemannZeta.toExtendedSelbergFunction
      (fun g : GammaFactor ↦ g.hInvariant n) :=
  ⟨IsInvariant.isInvariantFor isExtendedSelbergClass_riemannZeta isInvariant_degree,
   IsInvariant.isInvariantFor isExtendedSelbergClass_riemannZeta isInvariant_structuralConductor,
   IsInvariant.isInvariantFor isExtendedSelbergClass_riemannZeta isInvariant_invRootNumber,
   fun n ↦ IsInvariant.isInvariantFor isExtendedSelbergClass_riemannZeta
     (isInvariant_hInvariant n)⟩

/-- Hypothesis-sharpness / non-triviality witness: the raw conductor parameter $Q$ (without the
$(2\pi)^{d_F} \prod \lambda_j^{2\lambda_j}$ normalization of $q_F$) is **not** an invariant,
because Legendre–Gauss doubling transforms $Q = 1$ on $\Gamma(s)$ into $Q' = 2$ on
$\Gamma(s/2)\Gamma((s + 1)/2)$, and hence admits no formula-stable rational extension. -/
theorem not_isInvariant_conductor :
    ¬ IsInvariant (fun g : GammaFactor ↦ (g.conductor : ℂ)) ∧
      ¬ ∃ IStar : RationalGammaFactor → ℂ,
          RationalExtension (fun g : GammaFactor ↦ (g.conductor : ℂ)) IStar ∧
          IsStableUnderFormulae IStar := by
  have hnot : ¬ IsInvariant (fun g : GammaFactor ↦ (g.conductor : ℂ)) := by
    intro hinv
    let g₁ : GammaFactor := { omega := 1, conductor := 1, factors := {(1, 0)} }
    let rg₁ := RationalGammaFactor.ofGammaFactor g₁
    let g₂ : GammaFactor :=
      { omega := 1 * starRingEnd ℂ (multFormulaConst 2 0) / multFormulaConst 2 0
        conductor := 1 * (2 : ℝ) ^ (1 : ℝ)
        factors := ((Finset.range 2).val.map fun k : ℕ ↦ ((1 : ℝ) / 2, (0 + (k : ℂ)) / 2)) + 0 }
    let rg₂ : RationalGammaFactor := { leadCoeff := 1, zeros := 0, poles := 0, gamma := g₂ }
    have hg₁_adm : g₁.IsAdmissible :=
      (GammaFactor.isAdmissible_def g₁).mpr ⟨by simp [g₁], zero_lt_one, fun p hp ↦ by
        simp only [g₁, Multiset.mem_singleton] at hp; subst hp; norm_num⟩
    have hrg₁_adm : rg₁.IsAdmissible :=
      (RationalGammaFactor.isAdmissible_ofGammaFactor_iff g₁).mpr hg₁_adm
    have hstep : MultStep rg₁ rg₂ :=
      (multStep_def rg₁ rg₂).mpr
        ⟨1, 0, 0, 2, zero_lt_one, le_rfl, two_ne_zero,
         by simp [rg₁, g₁], by simp [rg₁, rg₂], by simp [rg₁, rg₂], by simp [rg₁, rg₂],
         by simp [rg₁, rg₂, g₁, g₂], by simp [rg₁, rg₂, g₁, g₂],
         by simp [rg₂, g₂]⟩
    have hrg₂_adm : rg₂.IsAdmissible := hstep.isAdmissible hrg₁_adm
    obtain ⟨c, hc, heval, hω⟩ := eval_eq_const_mul_of_multStep hrg₁_adm hstep
    have heq : FunctionalEquationEquiv g₁ g₂ :=
      (functionalEquationEquiv_def g₁ g₂).mpr ⟨c, hc, fun s ↦ by
        have hs := heval s
        simpa [rg₁, rg₂, RationalGammaFactor.eval_def] using hs,
        by simpa [rg₁, rg₂] using hω⟩
    have hcond_eq := ((isInvariant_def _).mp hinv) hg₁_adm hrg₂_adm.gamma_isAdmissible heq
    have h12 : (1 : ℝ) = 1 * (2 : ℝ) ^ (1 : ℝ) := Complex.ofReal_injective hcond_eq
    norm_num at h12
  exact ⟨hnot, mt (invariant_iff_exists_stable_rationalExtension _).mpr hnot⟩

end Papers.arxiv_2603_13889
