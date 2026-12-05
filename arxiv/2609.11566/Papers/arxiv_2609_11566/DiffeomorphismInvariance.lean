module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanya Li, "Diffeomorphism Invariance of
   the Favre-Filtered Compressible Navier--Stokes System under Spacetime Dilation",
   arXiv:2609.11566, https://arxiv.org/abs/2609.11566. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11566.NavierStokesSystem
public import Papers.arxiv_2609_11566.SpacetimeFormsFlow

/-!
# Diffeomorphism Transformation Theorem, Infinitesimal Criterion, and Witnesses

Sections 5 and 6 of Yuanya Li, *"Diffeomorphism Invariance of the Favre-Filtered Compressible
Navier--Stokes System under Spacetime Dilation"* (`arXiv:2609.11566`).

This module establishes:
- **First-jet equation submanifold bridge (Definition 1.8, Definition 3.6, Theorem 5.1(iv)–(v))**:
  `jetResidualMap_jet_eq_lesResidualMap` and `augmentedJetResidualMap_jet_eq`, identifying the
  pointwise first-jet residual on `FirstJetBundle.jet` with `lesResidualMap` and
  `augmentedResidualMap`;
- **Main theorem (Theorem 5.1, parts (i)–(vi))**:
  (i) `spacetimeDilation` is a `C^∞` diffeomorphism;
  (ii) `spacetimeDilationHom` is a smooth one-parameter group;
  (iii) `configPullback` is a Fréchet diffeomorphism (`IsBastianiDiffeomorph`);
  (iv) the augmented first-jet prolongation `augmentedJetProlongation` maps the augmented equation
       submanifold `ℰ̃ ⊂ J^1 ℰ × ℝ` onto itself;
  (v) a field configuration satisfies the `(Lt, Lx)` system iff its pullback satisfies the `L = 1`
      system in `(t, x)` coordinates;
  (vi) the solution sets for different `L > 0` coincide under `Φ̃_L` and `Φ_L` and are canonically
       homeomorphic (`augmentedSolutionHomeomorph`, `scaledLesSolutionHomeomorph`,
       `lesSolutionZeroQDotHomeomorph`), with matching kernel tangent spaces;
- **Explicit diffeomorphism transformation expression (Corollary 5.2)**:
  `∂_μ ∘ ϕ_L^* = ϕ_L^* ∘ (Λ_L ∂)_μ` with `Λ_L = L · I_4`, and form-invariance of the PDE system
  (`formInvariance_expression`);
- **Infinitesimal criterion (Proposition 6.1)**:
  prolonged dilation generator `pr^(1) X_dil(p, u, Du) = (t ∂_t + x_i ∂_{x_i}, 0, -Du)` obtained
  by differentiating `j^1 ϕ_L` at `L = 1` (`hasDerivAt_jetProlongation_one`), and its directional
  derivatives on the jet residuals:
  `ℒ_{pr^(1) X_dil} R_α = -R_α` (`α = 0, 1, 2, 3`) and `ℒ_{pr^(1) X_dil} R_4 = -R_4 + Q̇ω`
  (and their on-shell restrictions).

(Compiling genuine-carrier counterexamples and non-trivial LES solution witnesses live in
`Papers.«arxiv-2609.11566».CounterexamplesWitnesses`.)

## Main declarations

- `jetResidualMap`, `JetEquationSubmanifold`, `jetResidualMap_jet_eq_lesResidualMap`,
  `augmentedJetResidualMap`, `AugmentedJetEquationSubmanifold`, `augmentedJetResidualMap_jet_eq`,
  `augmentedJetProlongation`, `augmentedJetEquationSubmanifold_invariant`: first-jet PDE equation
  submanifolds and prolongations (Definition 1.8, Definition 3.6, Theorem 5.1(iv)).
- `main_theorem_diffeomorphism_invariance`, `scaledLesSolutionHomeomorph`,
  `scaledLesSolutionHomeomorph_isBastianiDiffeomorph`, `scaledLesSolutionSet_eq_image`,
  `lesSolutionZeroQDotHomeomorph`, `lesSolutionZeroQDotHomeomorph_isBastianiDiffeomorph`,
  `augmentedSolutionHomeomorph`, `augmentedSolutionHomeomorph_isBastianiDiffeomorph`:
  Theorem 5.1(i)–(vi).
- `spacetimeDeriv`, `spacetimeDeriv_comp_pullbackField`, `formInvariance_expression`:
  Corollary 5.2.
- `prolongedDilationGenerator`, `hasDerivAt_jetProlongation_one`, `lieDeriv_jetResidual_zero`,
  `lieDeriv_jetResidual_momentum`, `lieDeriv_jetResidual_energy`,
  `lieDeriv_jetResidual_zero_on_shell`, `lieDeriv_jetResidual_momentum_on_shell`,
  `lieDeriv_jetResidual_energy_on_shell`: Proposition 6.1.

## Source correspondence

- `diffeomorphism_one.tex`:
  - Theorem 5.1 (`\label{thm:main}`): `main_theorem_diffeomorphism_invariance`,
    `augmentedJetEquationSubmanifold_invariant`, `scaledLesSolutionHomeomorph`,
    `scaledLesSolutionHomeomorph_isBastianiDiffeomorph`, `scaledLesSolutionSet_eq_image`,
    `lesSolutionZeroQDotHomeomorph`, `augmentedSolutionHomeomorph`,
    `augmentedSolutionHomeomorph_isBastianiDiffeomorph`.
  - Corollary 5.2: `spacetimeDeriv_comp_pullbackField`, `formInvariance_expression`.
  - Proposition 6.1 (`\label{sec:infinitesimal}`): `prolongedDilationGenerator`,
    `hasDerivAt_jetProlongation_one`, `lieDeriv_jetResidual_zero`,
    `lieDeriv_jetResidual_momentum`, `lieDeriv_jetResidual_energy`,
    `lieDeriv_jetResidual_zero_on_shell`, `lieDeriv_jetResidual_momentum_on_shell`,
    `lieDeriv_jetResidual_energy_on_shell`.

## Scope and conventions

- Definition 1.8 / Theorem 4.7 / Theorem 5.1(iv)–(vi) (`diffeomorphism_one.tex:666-753, 926-976`):
  `augmentedJetEquationSubmanifold_invariant`, `scaledLesSolutionHomeomorph`, and
  `augmentedSolutionHomeomorph` establish exact invariance both under the dilated-operator chart
  `scaledLesResidualMap` and under the source-weighted action
  `Φ̃_L(u, 𝒬) = (ϕ_L^* u, L ϕ_L^* 𝒬)` (see `CounterexamplesWitnesses.lean` for counterexamples).
- Proposition 6.1 (`diffeomorphism_one.tex:1024`) writes `ℒ_{pr^(1) X_dil} R_4 = -R_4 - Q̇ω`,
  whereas direct evaluation (`diffeomorphism_one.tex:1066`, `lieDeriv_jetResidual_energy`) gives
  `-R_4 + Q̇ω`.
-/

@[expose] public section

noncomputable section

open Filter LocallyConvex Set TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_11566

/-! ### First-Jet Equation Submanifold and Prolongation Invariance (Theorem 5.1(iv)) -/

/-- Partial derivative along coordinate `μ ∈ Fin 4` (`0 ↦ ∂_t`, `1..3 ↦ ∂_{x_i}`) of a fibre
component `c : ConfigFiber →L[ℝ] ℝ` evaluated on a first-jet derivative
`Du : Spacetime →L[ℝ] ConfigFiber`. -/
def jetPartial (μ : Fin 4) (c : ConfigFiber →L[ℝ] ℝ)
    (Du : Spacetime →L[ℝ] ConfigFiber) : ℝ :=
  c (Du (Fin.cases dtVec dxVec μ))

@[simp]
theorem jetPartial_smul (μ : Fin 4) (c : ConfigFiber →L[ℝ] ℝ) (a : ℝ)
    (Du : Spacetime →L[ℝ] ConfigFiber) :
    jetPartial μ c (a • Du) = a * jetPartial μ c Du := by
  simp [jetPartial, map_smul, smul_eq_mul]

@[simp]
theorem jetPartial_zero (μ : Fin 4) (c : ConfigFiber →L[ℝ] ℝ) :
    jetPartial μ c 0 = 0 := by
  simp [jetPartial]

/-- Product-rule expansion `∂_μ(f · g) = (∂_μ f) g + f (∂_μ g)` on a first jet `(u, Du)`. -/
def jetProdPartial (μ : Fin 4) (c₁ c₂ : ConfigFiber →L[ℝ] ℝ)
    (j : FirstJetFiber) : ℝ :=
  jetPartial μ c₁ j.2 * c₂ j.1 + c₁ j.1 * jetPartial μ c₂ j.2

@[simp]
theorem jetProdPartial_zero (μ : Fin 4) (c₁ c₂ : ConfigFiber →L[ℝ] ℝ) (u : ConfigFiber) :
    jetProdPartial μ c₁ c₂ (u, 0) = 0 := by
  simp [jetProdPartial]

@[simp]
theorem jetProdPartial_scale (μ : Fin 4) (c₁ c₂ : ConfigFiber →L[ℝ] ℝ)
    (a : ℝ) (u : ConfigFiber) (Du : Spacetime →L[ℝ] ConfigFiber) :
    jetProdPartial μ c₁ c₂ (u, a • Du) = a * jetProdPartial μ c₁ c₂ (u, Du) := by
  simp only [jetProdPartial, jetPartial_smul]
  ring

/-- Triple-product derivative `∂_μ(f · g · h)` on a first jet `(u, Du)`. -/
def jetTripleProdPartial (μ : Fin 4) (c₁ c₂ c₃ : ConfigFiber →L[ℝ] ℝ)
    (j : FirstJetFiber) : ℝ :=
  jetPartial μ c₁ j.2 * c₂ j.1 * c₃ j.1 +
    c₁ j.1 * jetPartial μ c₂ j.2 * c₃ j.1 +
    c₁ j.1 * c₂ j.1 * jetPartial μ c₃ j.2

@[simp]
theorem jetTripleProdPartial_zero (μ : Fin 4) (c₁ c₂ c₃ : ConfigFiber →L[ℝ] ℝ)
    (u : ConfigFiber) :
    jetTripleProdPartial μ c₁ c₂ c₃ (u, 0) = 0 := by
  simp [jetTripleProdPartial]

@[simp]
theorem jetTripleProdPartial_scale (μ : Fin 4) (c₁ c₂ c₃ : ConfigFiber →L[ℝ] ℝ)
    (a : ℝ) (u : ConfigFiber) (Du : Spacetime →L[ℝ] ConfigFiber) :
    jetTripleProdPartial μ c₁ c₂ c₃ (u, a • Du) =
      a * jetTripleProdPartial μ c₁ c₂ c₃ (u, Du) := by
  simp only [jetTripleProdPartial, jetPartial_smul]
  ring

/-- Pointwise first-jet residual map `R_α(p, u, Du)` (`α ∈ Fin 5`) on the first jet space
`J^1 ℰ`. -/
def jetResidualMap (z : Spacetime × FirstJetFiber) : EuclideanSpace ℝ (Fin 5) :=
  let j := z.2
  WithLp.toLp 2 fun α : Fin 5 ↦
    match α with
    | ⟨0, _⟩ =>
        jetPartial 0 barrhoFiber j.2 +
          ∑ i : Fin 3, jetProdPartial i.succ barrhoFiber (tiluFiber i) j
    | ⟨1, _⟩ =>
        jetProdPartial 0 barrhoFiber (tiluFiber 0) j +
          ∑ k : Fin 3, (jetTripleProdPartial k.succ barrhoFiber (tiluFiber 0) (tiluFiber k) j +
            (if (0 : Fin 3) = k then jetPartial k.succ barpFiber j.2 else 0) -
            jetPartial k.succ (bartauFiber 0 k) j.2) +
          ∑ k : Fin 3, jetPartial k.succ (tauSgsFiber 0 k) j.2
    | ⟨2, _⟩ =>
        jetProdPartial 0 barrhoFiber (tiluFiber 1) j +
          ∑ k : Fin 3, (jetTripleProdPartial k.succ barrhoFiber (tiluFiber 1) (tiluFiber k) j +
            (if (1 : Fin 3) = k then jetPartial k.succ barpFiber j.2 else 0) -
            jetPartial k.succ (bartauFiber 1 k) j.2) +
          ∑ k : Fin 3, jetPartial k.succ (tauSgsFiber 1 k) j.2
    | ⟨3, _⟩ =>
        jetProdPartial 0 barrhoFiber (tiluFiber 2) j +
          ∑ k : Fin 3, (jetTripleProdPartial k.succ barrhoFiber (tiluFiber 2) (tiluFiber k) j +
            (if (2 : Fin 3) = k then jetPartial k.succ barpFiber j.2 else 0) -
            jetPartial k.succ (bartauFiber 2 k) j.2) +
          ∑ k : Fin 3, jetPartial k.succ (tauSgsFiber 2 k) j.2
    | ⟨4, _⟩ =>
        jetProdPartial 0 barrhoFiber barEFiber j +
          ∑ i : Fin 3, (jetTripleProdPartial i.succ barrhoFiber barEFiber (tiluFiber i) j +
            jetProdPartial i.succ barpFiber (tiluFiber i) j +
            jetPartial i.succ (barqFiber i) j.2 -
            ∑ k : Fin 3, jetProdPartial i.succ (tiluFiber k) (bartauFiber i k) j) +
          ∑ i : Fin 3, jetPartial i.succ (hSgsFiber i) j.2 +
          ∑ i : Fin 3, ∑ k : Fin 3, jetPartial i.succ (sigmaSgsFiber i k) j.2 +
          qDotFiber j.1

@[simp]
theorem jetResidualMap_zero_deriv_energy (p : Spacetime) (u : ConfigFiber) :
    jetResidualMap (p, (u, 0)) 4 = qDotFiber u := by
  simp [jetResidualMap]

/-- First-jet equation submanifold `ℰ = {z ∈ J^1 ℰ : R(z) = 0} ⊂ J^1 ℰ`. -/
def JetEquationSubmanifold : Set (Spacetime × FirstJetFiber) :=
  {z : Spacetime × FirstJetFiber | jetResidualMap z = 0}

/-! ### Bridge between First-Jet Evaluation (`FirstJetBundle.jet`) and PDE Residuals -/

private theorem smoothMap_sum_apply {ι : Type*} (s : Finset ι) {U : Opens Spacetime}
    (f : ι → SmoothMap U ℝ) (p : U) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private theorem lineDeriv_postcomp_apply {U : Opens Spacetime} (c : ConfigFiber →L[ℝ] ℝ)
    (u : SmoothMap U ConfigFiber) (v : Spacetime) (p : U) :
    SmoothMap.lineDerivCLM ℝ v (postcompSmoothCLM c u) p = c (fderiv ℝ u.extend p.1 v) := by
  have hcongr : (postcompSmoothCLM c u).extend =ᶠ[𝓝 p.1] (c ∘ u.extend) := by
    filter_upwards [U.isOpen.mem_nhds p.2] with y hy
    rw [(postcompSmoothCLM c u).extend_apply_of_mem hy, Function.comp_apply,
      u.extend_apply_of_mem hy, postcompSmoothCLM_apply]
  have hu : DifferentiableAt ℝ u.extend p.1 :=
    (u.contDiffAt_extend p.2).differentiableAt (by simp)
  rw [SmoothMap.lineDerivCLM_apply_eq_fderiv, hcongr.fderiv_eq,
    (c.hasFDerivAt.comp p.1 hu.hasFDerivAt).fderiv]
  rfl

private theorem lineDeriv_mul_apply {U : Opens Spacetime} (f g : SmoothMap U ℝ)
    (v : Spacetime) (p : U) :
    SmoothMap.lineDerivCLM ℝ v (f * g) p =
      SmoothMap.lineDerivCLM ℝ v f p * g p + f p * SmoothMap.lineDerivCLM ℝ v g p := by
  have hcongr : (f * g).extend =ᶠ[𝓝 p.1] (f.extend * g.extend) := by
    filter_upwards [U.isOpen.mem_nhds p.2] with y hy
    rw [(f * g).extend_apply_of_mem hy, Pi.mul_apply, mul_apply, f.extend_apply_of_mem hy,
      g.extend_apply_of_mem hy]
  have hf : DifferentiableAt ℝ f.extend p.1 :=
    (f.contDiffAt_extend p.2).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ g.extend p.1 :=
    (g.contDiffAt_extend p.2).differentiableAt (by simp)
  rw [SmoothMap.lineDerivCLM_apply_eq_fderiv, hcongr.fderiv_eq,
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv, SmoothMap.lineDerivCLM_apply_eq_fderiv,
    SmoothMap.lineDerivCLM_apply_eq_fderiv, f.extend_coe, g.extend_coe]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem lineDeriv_triple_apply {U : Opens Spacetime} (f g h : SmoothMap U ℝ)
    (v : Spacetime) (p : U) :
    SmoothMap.lineDerivCLM ℝ v (f * g * h) p =
      SmoothMap.lineDerivCLM ℝ v f p * g p * h p +
        f p * SmoothMap.lineDerivCLM ℝ v g p * h p +
        f p * g p * SmoothMap.lineDerivCLM ℝ v h p := by
  rw [lineDeriv_mul_apply (f * g) h v p, lineDeriv_mul_apply f g v p, mul_apply]
  ring

private theorem lineDeriv_add_apply {U : Opens Spacetime} (f g : SmoothMap U ℝ)
    (v : Spacetime) (p : U) :
    SmoothMap.lineDerivCLM ℝ v (f + g) p =
      SmoothMap.lineDerivCLM ℝ v f p + SmoothMap.lineDerivCLM ℝ v g p := by
  rw [map_add, add_apply]

private theorem lineDeriv_sub_apply {U : Opens Spacetime} (f g : SmoothMap U ℝ)
    (v : Spacetime) (p : U) :
    SmoothMap.lineDerivCLM ℝ v (f - g) p =
      SmoothMap.lineDerivCLM ℝ v f p - SmoothMap.lineDerivCLM ℝ v g p := by
  rw [map_sub, sub_apply]

private theorem lineDeriv_sum_apply {ι : Type*} (s : Finset ι) {U : Opens Spacetime}
    (f : ι → SmoothMap U ℝ) (v : Spacetime) (p : U) :
    SmoothMap.lineDerivCLM ℝ v (∑ i ∈ s, f i) p =
      ∑ i ∈ s, SmoothMap.lineDerivCLM ℝ v (f i) p := by
  rw [map_sum, smoothMap_sum_apply]

private theorem lineDeriv_ite_zero_apply {U : Opens Spacetime} (P : Prop) [Decidable P]
    (f : SmoothMap U ℝ) (v : Spacetime) (p : U) :
    SmoothMap.lineDerivCLM ℝ v (if P then f else 0) p =
      if P then SmoothMap.lineDerivCLM ℝ v f p else 0 := by
  split_ifs <;> simp

private theorem jetPartial_fderiv_eq {I : Opens ℝ} {Ω : Opens Space3} (μ : Fin 4)
    (c : ConfigFiber →L[ℝ] ℝ) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    jetPartial μ c (fderiv ℝ u.extend p.1) =
      SmoothMap.lineDerivCLM ℝ (Fin.cases dtVec dxVec μ) (postcompSmoothCLM c u) p :=
  (lineDeriv_postcomp_apply c u _ p).symm

private theorem jetProdPartial_fderiv_eq {I : Opens ℝ} {Ω : Opens Space3} (μ : Fin 4)
    (c₁ c₂ : ConfigFiber →L[ℝ] ℝ) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    jetProdPartial μ c₁ c₂ (u.extend p.1, fderiv ℝ u.extend p.1) =
      SmoothMap.lineDerivCLM ℝ (Fin.cases dtVec dxVec μ)
        (postcompSmoothCLM c₁ u * postcompSmoothCLM c₂ u) p := by
  rw [jetProdPartial, jetPartial_fderiv_eq, jetPartial_fderiv_eq,
    lineDeriv_mul_apply (postcompSmoothCLM c₁ u) (postcompSmoothCLM c₂ u) _ p]
  simp [postcompSmoothCLM_apply]

private theorem jetTripleProdPartial_fderiv_eq {I : Opens ℝ} {Ω : Opens Space3} (μ : Fin 4)
    (c₁ c₂ c₃ : ConfigFiber →L[ℝ] ℝ) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    jetTripleProdPartial μ c₁ c₂ c₃ (u.extend p.1, fderiv ℝ u.extend p.1) =
      SmoothMap.lineDerivCLM ℝ (Fin.cases dtVec dxVec μ)
        (postcompSmoothCLM c₁ u * postcompSmoothCLM c₂ u * postcompSmoothCLM c₃ u) p := by
  rw [jetTripleProdPartial, jetPartial_fderiv_eq, jetPartial_fderiv_eq, jetPartial_fderiv_eq,
    lineDeriv_triple_apply (postcompSmoothCLM c₁ u) (postcompSmoothCLM c₂ u)
      (postcompSmoothCLM c₃ u) _ p]
  simp [postcompSmoothCLM_apply]

private theorem jetResidualMap_fderiv_momentum {I : Opens ℝ} {Ω : Opens Space3}
    (i : Fin 3) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    jetProdPartial 0 barrhoFiber (tiluFiber i) (u.extend p.1, fderiv ℝ u.extend p.1) +
      ∑ k : Fin 3, (jetTripleProdPartial k.succ barrhoFiber (tiluFiber i) (tiluFiber k)
          (u.extend p.1, fderiv ℝ u.extend p.1) +
        (if i = k then jetPartial k.succ barpFiber (fderiv ℝ u.extend p.1) else 0) -
        jetPartial k.succ (bartauFiber i k) (fderiv ℝ u.extend p.1)) +
      ∑ k : Fin 3, jetPartial k.succ (tauSgsFiber i k) (fderiv ℝ u.extend p.1) =
    momentumResidual i u p := by
  rw [jetProdPartial_fderiv_eq, momentumResidual_def, add_apply, add_apply,
    smoothMap_sum_apply, smoothMap_sum_apply]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jetTripleProdPartial_fderiv_eq, jetPartial_fderiv_eq, jetPartial_fderiv_eq, Fin.cases_succ,
      ← lineDeriv_ite_zero_apply (i = k) (postcompSmoothCLM barpFiber u) (dxVec k) p,
      ← lineDeriv_add_apply _ _ (dxVec k) p, ← lineDeriv_sub_apply _ _ (dxVec k) p]
    rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jetPartial_fderiv_eq, Fin.cases_succ]
    rfl

private theorem jetResidualMap_fderiv_energy {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    jetProdPartial 0 barrhoFiber barEFiber (u.extend p.1, fderiv ℝ u.extend p.1) +
      ∑ i : Fin 3, (jetTripleProdPartial i.succ barrhoFiber barEFiber (tiluFiber i)
          (u.extend p.1, fderiv ℝ u.extend p.1) +
        jetProdPartial i.succ barpFiber (tiluFiber i) (u.extend p.1, fderiv ℝ u.extend p.1) +
        jetPartial i.succ (barqFiber i) (fderiv ℝ u.extend p.1) -
        ∑ k : Fin 3, jetProdPartial i.succ (tiluFiber k) (bartauFiber i k)
          (u.extend p.1, fderiv ℝ u.extend p.1)) +
      ∑ i : Fin 3, jetPartial i.succ (hSgsFiber i) (fderiv ℝ u.extend p.1) +
      ∑ i : Fin 3, ∑ k : Fin 3, jetPartial i.succ (sigmaSgsFiber i k) (fderiv ℝ u.extend p.1) +
      qDotFiber (u.extend p.1) =
    energyResidual u p := by
  rw [jetProdPartial_fderiv_eq, energyResidual_def, energyDerivResidual_def]
  simp only [add_apply, smoothMap_sum_apply]
  have hB :
      ∑ i : Fin 3, (jetTripleProdPartial i.succ barrhoFiber barEFiber (tiluFiber i)
          (u.extend p.1, fderiv ℝ u.extend p.1) +
        jetProdPartial i.succ barpFiber (tiluFiber i) (u.extend p.1, fderiv ℝ u.extend p.1) +
        jetPartial i.succ (barqFiber i) (fderiv ℝ u.extend p.1) -
        ∑ k : Fin 3, jetProdPartial i.succ (tiluFiber k) (bartauFiber i k)
          (u.extend p.1, fderiv ℝ u.extend p.1)) =
      ∑ i : Fin 3, dxDeriv i
        ((barrhoField u * barEField u + barpField u) * tiluField i u +
          barqField i u - ∑ j : Fin 3, tiluField j u * bartauField i j u) p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jetTripleProdPartial_fderiv_eq, jetProdPartial_fderiv_eq, jetPartial_fderiv_eq,
      Fin.cases_succ]
    have hsum : ∑ k : Fin 3, jetProdPartial i.succ (tiluFiber k) (bartauFiber i k)
        (u.extend p.1, fderiv ℝ u.extend p.1) =
        SmoothMap.lineDerivCLM ℝ (dxVec i)
          (∑ k : Fin 3, tiluField k u * bartauField i k u) p := by
      rw [lineDeriv_sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [jetProdPartial_fderiv_eq, Fin.cases_succ]
      rfl
    rw [hsum, ← lineDeriv_add_apply _ _ (dxVec i) p, ← lineDeriv_add_apply _ _ (dxVec i) p,
      ← lineDeriv_sub_apply _ _ (dxVec i) p]
    have hdist : (barrhoField u * barEField u + barpField u) * tiluField i u =
        barrhoField u * barEField u * tiluField i u + barpField u * tiluField i u :=
      add_mul _ _ _
    rw [hdist]
    rfl
  have hC :
      ∑ i : Fin 3, jetPartial i.succ (hSgsFiber i) (fderiv ℝ u.extend p.1) =
      ∑ i : Fin 3, dxDeriv i (hSgsField i u) p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jetPartial_fderiv_eq, Fin.cases_succ]
    rfl
  have hD :
      ∑ i : Fin 3, ∑ k : Fin 3, jetPartial i.succ (sigmaSgsFiber i k) (fderiv ℝ u.extend p.1) =
      ∑ i : Fin 3, ∑ k : Fin 3, dxDeriv i (sigmaSgsField i k u) p := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [jetPartial_fderiv_eq, Fin.cases_succ]
    rfl
  have hq : qDotFiber (u.extend p.1) = qDotField u p := by
    simp [qDotField_apply]
  rw [hB, hC, hD, hq]
  rfl

/-- **First-jet evaluation bridge**: evaluating `jetResidualMap` on `(p, j^1_p u)` reproduces
`lesResidualMap u p` identically. -/
theorem jetResidualMap_jet_eq_lesResidualMap {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    jetResidualMap (p.1,
      TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
        (u.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1) =
      lesResidualMap u p := by
  have hj : (TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
      (u.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1 : FirstJetFiber) =
      (u.extend p.1, fderiv ℝ u.extend p.1) :=
    Prod.ext (TauCeti.FirstJetBundle.jet_trivial_fst ConfigFiber _ p.1)
      (TauCeti.FirstJetBundle.jet_trivial_snd ConfigFiber _ p.1)
  change jetResidualMap (p.1, (TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
    (u.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1 :
      FirstJetFiber)) = lesResidualMap u p
  rw [hj]
  ext α
  fin_cases α
  · change jetPartial 0 barrhoFiber (fderiv ℝ u.extend p.1) +
        ∑ i : Fin 3, jetProdPartial i.succ barrhoFiber (tiluFiber i)
          (u.extend p.1, fderiv ℝ u.extend p.1) =
      lesResidualMap u p 0
    rw [lesResidualMap_apply_zero, continuityResidual_def, add_apply, smoothMap_sum_apply,
      jetPartial_fderiv_eq, Fin.cases_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [jetProdPartial_fderiv_eq, Fin.cases_succ]
    rfl
  · change _ = lesResidualMap u p 1
    rw [lesResidualMap_apply_one]
    exact jetResidualMap_fderiv_momentum 0 u p
  · change _ = lesResidualMap u p 2
    rw [lesResidualMap_apply_two]
    exact jetResidualMap_fderiv_momentum 1 u p
  · change _ = lesResidualMap u p 3
    rw [lesResidualMap_apply_three]
    exact jetResidualMap_fderiv_momentum 2 u p
  · change _ = lesResidualMap u p 4
    rw [lesResidualMap_apply_four]
    exact jetResidualMap_fderiv_energy u p

/-- A configuration `u` belongs to `lesSolutionSet I Ω` iff its first-jet graph lies inside
`JetEquationSubmanifold`. -/
theorem mem_lesSolutionSet_iff_jet_mem {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) :
    u ∈ lesSolutionSet I Ω ↔
      ∀ p : spacetimeDomain I Ω,
        (p.1, TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
          (u.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1) ∈
          JetEquationSubmanifold := by
  simp only [mem_lesSolutionSet, JetEquationSubmanifold]
  constructor
  · intro h p
    exact (jetResidualMap_jet_eq_lesResidualMap u p).trans (by rw [h]; rfl)
  · intro h
    ext p α
    have hp := (jetResidualMap_jet_eq_lesResidualMap u p).symm.trans (h p)
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v α) hp

/-- Scaling of continuity and momentum components (`α = 0, 1, 2, 3`) under `jetProlongation L`:
`R_α(j^1 ϕ_L(z)) = L⁻¹ · R_α(z)`. -/
theorem jetResidualMap_jetProlongation_homog (L : ℝ) (z : Spacetime × FirstJetFiber)
    (α : Fin 5) (hα : α ≠ 4) :
    jetResidualMap (jetProlongation L z) α = L⁻¹ * jetResidualMap z α := by
  rcases z with ⟨p, ⟨u, Du⟩⟩
  rw [jetProlongation_def]
  dsimp only
  fin_cases α
  · simp [jetResidualMap, Finset.mul_sum, mul_add]
  · simp [jetResidualMap, Finset.mul_sum, mul_add, mul_sub]
  · simp [jetResidualMap, Finset.mul_sum, mul_add, mul_sub]
  · simp [jetResidualMap, Finset.mul_sum, mul_add, mul_sub]
  · exact absurd rfl hα

/-- Scaling of the energy component (`α = 4`) under `jetProlongation L`:
`R_4(j^1 ϕ_L(z)) = L⁻¹ · (R_4(z) - Q̇ω) + Q̇ω`. -/
theorem jetResidualMap_jetProlongation_energy (L : ℝ) (z : Spacetime × FirstJetFiber) :
    jetResidualMap (jetProlongation L z) 4 =
      L⁻¹ * (jetResidualMap z 4 - qDotFiber z.2.1) + qDotFiber z.2.1 := by
  rcases z with ⟨p, ⟨u, Du⟩⟩
  rw [jetProlongation_def]
  dsimp only
  simp only [jetResidualMap, WithLp.ofLp_toLp, jetProdPartial_scale,
    jetTripleProdPartial_scale, jetPartial_smul, Finset.mul_sum, mul_add, mul_sub]
  ring

/-- Augmented first-jet residual map `R̃(p, u, Du, 𝒬)` replacing `Q̇ω` with the independent
source variable `𝒬`. -/
def augmentedJetResidualMap (w : (Spacetime × FirstJetFiber) × ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 fun α : Fin 5 ↦
    if α = 4 then jetResidualMap w.1 4 - qDotFiber w.1.2.1 + w.2 else jetResidualMap w.1 α

/-- Augmented first-jet prolongation `j̃^1 ϕ_L((p, u, Du), 𝒬) = ((L • p, u, L⁻¹ • Du), L⁻¹ · 𝒬)`. -/
def augmentedJetProlongation (L : ℝ) (w : (Spacetime × FirstJetFiber) × ℝ) :
    (Spacetime × FirstJetFiber) × ℝ :=
  (jetProlongation L w.1, L⁻¹ * w.2)

/-- Augmented first-jet equation submanifold `ℰ̃ = {w : R̃(w) = 0}`. -/
def AugmentedJetEquationSubmanifold : Set ((Spacetime × FirstJetFiber) × ℝ) :=
  {w | augmentedJetResidualMap w = 0}

/-- Evaluation of `augmentedJetResidualMap` on `((p, j^1_p u), 𝒬(p))` equals
`augmentedResidualMap (u, 𝒬) p`. -/
theorem augmentedJetResidualMap_jet_eq {I : Opens ℝ} {Ω : Opens Space3}
    (w : AugmentedConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    augmentedJetResidualMap
        ((p.1, TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
          (w.1.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1),
          w.2 p) =
      augmentedResidualMap w p := by
  have hj : (TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
      (w.1.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1 : FirstJetFiber) =
      (w.1.extend p.1, fderiv ℝ w.1.extend p.1) :=
    Prod.ext (TauCeti.FirstJetBundle.jet_trivial_fst ConfigFiber _ p.1)
      (TauCeti.FirstJetBundle.jet_trivial_snd ConfigFiber _ p.1)
  have hjet := jetResidualMap_jet_eq_lesResidualMap w.1 p
  change augmentedJetResidualMap
      ((p.1, (TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
        (w.1.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1 :
          FirstJetFiber)), w.2 p) =
    augmentedResidualMap w p
  change jetResidualMap (p.1, (TauCeti.FirstJetBundle.jet 𝓘(ℝ, Spacetime) ConfigFiber
      (w.1.extend : ∀ x : Spacetime, Bundle.Trivial Spacetime ConfigFiber x) p.1 :
        FirstJetFiber)) =
    lesResidualMap w.1 p at hjet
  rw [hj] at hjet ⊢
  ext α
  fin_cases α
  · change jetResidualMap (p.1, (w.1.extend p.1, fderiv ℝ w.1.extend p.1)) 0 =
      augmentedResidualMap w p 0
    rw [augmentedResidualMap_apply_zero, ← lesResidualMap_apply_zero, ← hjet]
  · change jetResidualMap (p.1, (w.1.extend p.1, fderiv ℝ w.1.extend p.1)) 1 =
      augmentedResidualMap w p 1
    rw [augmentedResidualMap_apply_one, ← lesResidualMap_apply_one, ← hjet]
  · change jetResidualMap (p.1, (w.1.extend p.1, fderiv ℝ w.1.extend p.1)) 2 =
      augmentedResidualMap w p 2
    rw [augmentedResidualMap_apply_two, ← lesResidualMap_apply_two, ← hjet]
  · change jetResidualMap (p.1, (w.1.extend p.1, fderiv ℝ w.1.extend p.1)) 3 =
      augmentedResidualMap w p 3
    rw [augmentedResidualMap_apply_three, ← lesResidualMap_apply_three, ← hjet]
  · change jetResidualMap (p.1, (w.1.extend p.1, fderiv ℝ w.1.extend p.1)) 4 -
        qDotFiber (w.1.extend p.1) + w.2 p =
      augmentedResidualMap w p 4
    have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 4) hjet
    rw [lesResidualMap_apply_four, energyResidual_def, add_apply] at h4
    rw [h4, augmentedResidualMap_apply_four, w.1.extend_coe, qDotField_apply]
    ring

/-- Exact scaling of `augmentedJetResidualMap` under `augmentedJetProlongation L`:
`R̃(j̃^1 ϕ_L(w)) = L⁻¹ • R̃(w)`. -/
theorem augmentedJetResidualMap_prolongation (L : ℝ)
    (w : (Spacetime × FirstJetFiber) × ℝ) :
    augmentedJetResidualMap (augmentedJetProlongation L w) =
      L⁻¹ • augmentedJetResidualMap w := by
  rcases w with ⟨⟨p, ⟨u, Du⟩⟩, q⟩
  ext α
  fin_cases α
  · simp [augmentedJetResidualMap, augmentedJetProlongation,
      jetResidualMap_jetProlongation_homog L (p, (u, Du)) 0 (by decide), smul_eq_mul]
  · simp [augmentedJetResidualMap, augmentedJetProlongation,
      jetResidualMap_jetProlongation_homog L (p, (u, Du)) 1 (by decide), smul_eq_mul]
  · simp [augmentedJetResidualMap, augmentedJetProlongation,
      jetResidualMap_jetProlongation_homog L (p, (u, Du)) 2 (by decide), smul_eq_mul]
  · simp [augmentedJetResidualMap, augmentedJetProlongation,
      jetResidualMap_jetProlongation_homog L (p, (u, Du)) 3 (by decide), smul_eq_mul]
  · dsimp [augmentedJetResidualMap, augmentedJetProlongation, PiLp.smul_apply]
    rw [jetResidualMap_jetProlongation_energy]
    dsimp only
    ring

/-- **Invariance of the augmented first-jet equation submanifold**:
`j̃^1 ϕ_L(ℰ̃) = ℰ̃` for every `L > 0`. -/
theorem augmentedJetEquationSubmanifold_invariant {L : ℝ} (hL : 0 < L) :
    augmentedJetProlongation L '' AugmentedJetEquationSubmanifold =
      AugmentedJetEquationSubmanifold := by
  ext w
  simp only [mem_image, AugmentedJetEquationSubmanifold, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w₀, hw₀, rfl⟩
    rw [augmentedJetResidualMap_prolongation L, hw₀, smul_zero]
  · intro hw
    refine ⟨augmentedJetProlongation L⁻¹ w, ?_, ?_⟩
    · rw [augmentedJetResidualMap_prolongation L⁻¹, hw, smul_zero]
    · dsimp only [augmentedJetProlongation]
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
      · rw [jetProlongation_fst, jetProlongation_fst]
        exact smul_inv_smul₀ hL.ne' w.1.1
      · rw [jetProlongation_snd_fst, jetProlongation_snd_fst]
      · rw [jetProlongation_snd_snd, jetProlongation_snd_snd, inv_inv, inv_smul_smul₀ hL.ne']
      · rw [inv_inv, inv_mul_cancel_left₀ hL.ne']

/-- When `Q̇ω = 0`, `jetProlongation L` preserves the source-free first-jet equation submanifold
`{z ∈ JetEquationSubmanifold | qDotFiber z.2.1 = 0}`. -/
theorem jetEquationSubmanifoldZeroQDot_invariant {L : ℝ} (hL : 0 < L) :
    jetProlongation L '' {z ∈ JetEquationSubmanifold | qDotFiber z.2.1 = 0} =
      {z ∈ JetEquationSubmanifold | qDotFiber z.2.1 = 0} := by
  ext z
  simp only [mem_image, JetEquationSubmanifold, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z₀, ⟨hz₀, hq₀⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · ext α
      by_cases hα : α = 4
      · subst hα
        have hz4 : jetResidualMap z₀ 4 = 0 := congrArg (fun v ↦ v 4) hz₀
        simp [jetResidualMap_jetProlongation_energy, hz4, hq₀]
      · simp [jetResidualMap_jetProlongation_homog L z₀ α hα, congrArg (fun v ↦ v α) hz₀]
    · rw [jetProlongation_snd_fst]
      exact hq₀
  · rintro ⟨hz, hq⟩
    refine ⟨jetProlongation L⁻¹ z, ⟨?_, ?_⟩, ?_⟩
    · ext α
      by_cases hα : α = 4
      · subst hα
        have hz4 : jetResidualMap z 4 = 0 := congrArg (fun v ↦ v 4) hz
        simp [jetResidualMap_jetProlongation_energy, hz4, hq]
      · simp [jetResidualMap_jetProlongation_homog L⁻¹ z α hα, congrArg (fun v ↦ v α) hz]
    · rw [jetProlongation_snd_fst]
      exact hq
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [jetProlongation_fst, jetProlongation_fst]
        exact smul_inv_smul₀ hL.ne' z.1
      · rw [jetProlongation_snd_fst, jetProlongation_snd_fst]
      · rw [jetProlongation_snd_snd, jetProlongation_snd_snd, inv_inv, inv_smul_smul₀ hL.ne']

/-! ### Main Theorem 5.1: Diffeomorphism Transformation & Canonical Solution Homeomorphism -/

/-- Canonical homeomorphism between source-free (`Q̇ω = 0`) LES solution sets `𝒮_{L,0}` and
`𝒮_{1,0}` induced by restricting the topological linear isomorphism `Φ_L`. -/
def lesSolutionZeroQDotHomeomorph (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) :
    ↥{u ∈ lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L) | qDotField u = 0} ≃ₜ
      ↥{u ∈ lesSolutionSet I Ω | qDotField u = 0} where
  toFun u := ⟨configPullback I Ω L hL u.1, by
    have hpb : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (f : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) F),
        pullbackField I Ω L hL f = 0 ↔ f = 0 := fun f ↦ (pullbackField I Ω L hL).map_eq_zero_iff
    have hq_pull : ∀ v : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L),
        qDotField (configPullback I Ω L hL v) = pullbackField I Ω L hL (qDotField v) := fun v ↦
      pullbackField_postcompSmoothCLM I Ω L hL qDotFiber v
    refine ⟨?_, ?_⟩
    · have h1 := lesResidualMap_pullback_of_qDot_eq_zero I Ω L hL u.1 u.2.2
      have h2 : pullbackField I Ω L hL (lesResidualMap u.1) = 0 := (hpb _).2 u.2.1
      rw [h2, smul_zero] at h1
      exact h1
    · rw [hq_pull u.1, (hpb _).2 u.2.2]⟩
  invFun v := ⟨(configPullback I Ω L hL).symm v.1, by
    have hpb : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (f : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) F),
        pullbackField I Ω L hL f = 0 ↔ f = 0 := fun f ↦ (pullbackField I Ω L hL).map_eq_zero_iff
    have hq_pull : ∀ u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L),
        qDotField (configPullback I Ω L hL u) = pullbackField I Ω L hL (qDotField u) := fun u ↦
      pullbackField_postcompSmoothCLM I Ω L hL qDotFiber u
    have h0 : configPullback I Ω L hL ((configPullback I Ω L hL).symm v.1) = v.1 :=
      (configPullback I Ω L hL).apply_symm_apply v.1
    have hq' : qDotField ((configPullback I Ω L hL).symm v.1) = 0 := by
      have hq1 := congrArg qDotField h0
      rw [hq_pull, v.2.2] at hq1
      exact (hpb _).1 hq1
    refine ⟨?_, hq'⟩
    have hres := lesResidualMap_pullback_of_qDot_eq_zero I Ω L hL
      ((configPullback I Ω L hL).symm v.1) hq'
    rw [h0, v.2.1] at hres
    exact (hpb _).1 ((smul_eq_zero.mp hres.symm).resolve_left hL.ne')⟩
  left_inv u := Subtype.ext ((configPullback I Ω L hL).symm_apply_apply u.1)
  right_inv v := Subtype.ext ((configPullback I Ω L hL).apply_symm_apply v.1)
  continuous_toFun :=
    ((configPullback I Ω L hL).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((configPullback I Ω L hL).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Canonical homeomorphism between the `(t, x)` LES solution set on `(LI) × (LΩ)` and the
dilated-coordinate `(Lt, Lx_i)` LES solution set `scaledLesSolutionSet I Ω L` for arbitrary
energy source `Q̇ω`, induced by `Φ_L = configPullback I Ω L hL`. -/
def scaledLesSolutionHomeomorph (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) :
    ↥(lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L)) ≃ₜ
      ↥(scaledLesSolutionSet I Ω L) where
  toFun u := ⟨configPullback I Ω L hL u.1,
    (scaledLesResidualMap_pullback_eq_zero_iff I Ω L hL u.1).2 u.2⟩
  invFun v := ⟨(configPullback I Ω L hL).symm v.1, by
    have h0 := (scaledLesResidualMap_pullback_eq_zero_iff I Ω L hL
      ((configPullback I Ω L hL).symm v.1)).1
    rw [(configPullback I Ω L hL).apply_symm_apply] at h0
    exact h0 v.2⟩
  left_inv u := Subtype.ext ((configPullback I Ω L hL).symm_apply_apply u.1)
  right_inv v := Subtype.ext ((configPullback I Ω L hL).apply_symm_apply v.1)
  continuous_toFun :=
    ((configPullback I Ω L hL).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((configPullback I Ω L hL).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Set-theoretic image equality `Φ_L(𝒮_{(LI)×(LΩ)}) = 𝒮_L` for the dilated-coordinate LES
system. -/
theorem scaledLesSolutionSet_eq_image (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) :
    configPullback I Ω L hL '' lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L) =
      scaledLesSolutionSet I Ω L := by
  ext v
  simp only [mem_image, mem_lesSolutionSet, mem_scaledLesSolutionSet]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (scaledLesResidualMap_pullback_eq_zero_iff I Ω L hL u).2 hu
  · intro hv
    refine ⟨(configPullback I Ω L hL).symm v, ?_, (configPullback I Ω L hL).apply_symm_apply v⟩
    have h0 := (scaledLesResidualMap_pullback_eq_zero_iff I Ω L hL
      ((configPullback I Ω L hL).symm v)).1
    rw [(configPullback I Ω L hL).apply_symm_apply] at h0
    exact h0 hv

/-- **Canonical homeomorphism between full augmented LES solution spaces `𝒮̃_L ≃ₜ 𝒮̃_1`**: for
arbitrary energy source `𝒬`, the augmented pullback `Φ̃_L(u, 𝒬) = (ϕ_L^* u, L ϕ_L^* 𝒬)` restricts
to a homeomorphism between the solution sets. -/
def augmentedSolutionHomeomorph (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) :
    ↥(augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L)) ≃ₜ
      ↥(augmentedSolutionSet I Ω) where
  toFun w := ⟨augmentedPullback I Ω L hL w.1,
    (augmentedResidualMap_pullback_eq_zero_iff I Ω L hL w.1).2 w.2⟩
  invFun w := ⟨(augmentedPullback I Ω L hL).symm w.1, by
    have h0 := (augmentedResidualMap_pullback_eq_zero_iff I Ω L hL
      ((augmentedPullback I Ω L hL).symm w.1)).1
    rw [(augmentedPullback I Ω L hL).apply_symm_apply] at h0
    exact h0 w.2⟩
  left_inv w := Subtype.ext ((augmentedPullback I Ω L hL).symm_apply_apply w.1)
  right_inv w := Subtype.ext ((augmentedPullback I Ω L hL).apply_symm_apply w.1)
  continuous_toFun :=
    ((augmentedPullback I Ω L hL).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((augmentedPullback I Ω L hL).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Set-theoretic image equality `Φ̃_L(𝒮̃_L) = 𝒮̃_1` for the augmented LES solution spaces. -/
theorem augmentedPullback_image_solutionSet (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) :
    augmentedPullback I Ω L hL '' augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L) =
      augmentedSolutionSet I Ω := by
  ext w
  simp only [mem_image, mem_augmentedSolutionSet]
  constructor
  · rintro ⟨w₀, hw₀, rfl⟩
    exact (augmentedResidualMap_pullback_eq_zero_iff I Ω L hL w₀).2 hw₀
  · intro hw
    refine ⟨(augmentedPullback I Ω L hL).symm w, ?_,
      (augmentedPullback I Ω L hL).apply_symm_apply w⟩
    have h0 := (augmentedResidualMap_pullback_eq_zero_iff I Ω L hL
      ((augmentedPullback I Ω L hL).symm w)).1
    rw [(augmentedPullback I Ω L hL).apply_symm_apply] at h0
    exact h0 hw

/-- Preservation of formal tangent spaces `ker(D𝒫_L)` by `Φ_L`:
`D(𝒫_L)(Φ_L u)[Φ_L δu] = 0 ↔ D𝒫(u)[δu] = 0`. -/
theorem directionalDeriv_scaledLesResidualMap_pullback_eq_zero_iff
    (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u δu : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    directionalDeriv (scaledLesResidualMap L)
        (configPullback I Ω L hL u) (configPullback I Ω L hL δu) = 0 ↔
      directionalDeriv lesResidualMap u δu = 0 := by
  rw [directionalDeriv_scaledLesResidualMap_pullback, (pullbackField I Ω L hL).map_eq_zero_iff]
  exact Iff.rfl

/-- Preservation of formal tangent spaces `ker(D𝒫̃)` by the augmented dilation pullback `Φ̃_L`:
`D𝒫̃(Φ̃_L w)[Φ̃_L δw] = 0 ↔ D𝒫̃(w)[δw] = 0`. -/
theorem directionalDeriv_augmentedResidualMap_pullback_eq_zero_iff
    (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (w δw : AugmentedConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    directionalDeriv augmentedResidualMap
        (augmentedPullback I Ω L hL w) (augmentedPullback I Ω L hL δw) = 0 ↔
      directionalDeriv augmentedResidualMap w δw = 0 := by
  rw [directionalDeriv_augmentedResidualMap_pullback, smul_eq_zero, or_iff_right hL.ne',
    (pullbackField I Ω L hL).map_eq_zero_iff]
  exact Iff.rfl

/-- Equipping `scaledLesSolutionSet I Ω L` with `FrechetManifold.pushforward` transported along
`scaledLesSolutionHomeomorph I Ω L hL` from any `FrechetManifold` structure on the `L = 1`
solution space `lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L)` makes
`scaledLesSolutionHomeomorph I Ω L hL` (whose underlying map is `configPullback I Ω L hL`) a
Bastiani `C^∞` diffeomorphism. -/
theorem scaledLesSolutionHomeomorph_isBastianiDiffeomorph (I : Opens ℝ) (Ω : Opens Space3)
    (L : ℝ) (hL : 0 < L)
    [FrechetManifold ↥(lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L))] :
    let _ : FrechetManifold ↥(scaledLesSolutionSet I Ω L) :=
      FrechetManifold.pushforward (scaledLesSolutionHomeomorph I Ω L hL)
    IsBastianiDiffeomorph (scaledLesSolutionHomeomorph I Ω L hL :
      ↥(lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L)) →
        ↥(scaledLesSolutionSet I Ω L)) :=
  isBastianiDiffeomorph_pushforward (scaledLesSolutionHomeomorph I Ω L hL)

/-- Equipping `augmentedSolutionSet I Ω` with `FrechetManifold.pushforward` transported along
`augmentedSolutionHomeomorph I Ω L hL` from any `FrechetManifold` structure on
`augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L)` makes
`augmentedSolutionHomeomorph I Ω L hL` (whose underlying map is `augmentedPullback I Ω L hL`) a
Bastiani `C^∞` diffeomorphism. -/
theorem augmentedSolutionHomeomorph_isBastianiDiffeomorph (I : Opens ℝ) (Ω : Opens Space3)
    (L : ℝ) (hL : 0 < L)
    [FrechetManifold ↥(augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L))] :
    let _ : FrechetManifold ↥(augmentedSolutionSet I Ω) :=
      FrechetManifold.pushforward (augmentedSolutionHomeomorph I Ω L hL)
    IsBastianiDiffeomorph (augmentedSolutionHomeomorph I Ω L hL :
      ↥(augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L)) →
        ↥(augmentedSolutionSet I Ω)) :=
  isBastianiDiffeomorph_pushforward (augmentedSolutionHomeomorph I Ω L hL)

/-- Equipping the source-free target solution space with `FrechetManifold.pushforward` transported
along `lesSolutionZeroQDotHomeomorph I Ω L hL` makes `lesSolutionZeroQDotHomeomorph I Ω L hL` a
Bastiani `C^∞` diffeomorphism. -/
theorem lesSolutionZeroQDotHomeomorph_isBastianiDiffeomorph (I : Opens ℝ) (Ω : Opens Space3)
    (L : ℝ) (hL : 0 < L)
    [FrechetManifold ↥{u ∈ lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L) |
      qDotField u = 0}] :
    let _ : FrechetManifold ↥{u ∈ lesSolutionSet I Ω | qDotField u = 0} :=
      FrechetManifold.pushforward (lesSolutionZeroQDotHomeomorph I Ω L hL)
    IsBastianiDiffeomorph (lesSolutionZeroQDotHomeomorph I Ω L hL :
      ↥{u ∈ lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L) | qDotField u = 0} →
        ↥{u ∈ lesSolutionSet I Ω | qDotField u = 0}) :=
  isBastianiDiffeomorph_pushforward (lesSolutionZeroQDotHomeomorph I Ω L hL)

/-- **Main diffeomorphism transformation theorem** for every `L > 0` and open spacetime domain
`I × Ω`:
(i) `spacetimeDilation I Ω L hL` is a `C^∞` diffeomorphism `(I × Ω) ≃ₘ^∞ (LI × LΩ)`;
(ii) `spacetimeDilationHom` is a smooth one-parameter group homomorphism
`ℝ_{>0} →* Diff(Spacetime)`;
(iii) `configPullback I Ω L hL` is a Bastiani `C^∞` diffeomorphism of configuration manifolds;
(iv) `augmentedJetProlongation L` maps the augmented first-jet equation submanifold onto itself
(and `jetProlongation L` preserves the source-free first-jet submanifold);
(v) solution-set equivalences both in the dilated-derivative `(Lt, Lx)` chart under `Φ_L` and in
the augmented source-weighted space under `Φ̃_L`;
(vi) canonical image equalities, solution-space homeomorphisms explicitly induced by `Φ_L` and
`Φ̃_L`, Fréchet diffeomorphisms under the transported manifold structures, and tangent-kernel
equivalences. -/
theorem main_theorem_diffeomorphism_invariance (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) :
    let _ : FrechetManifold (ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :=
      configSpace_frechetManifold _ _
    let _ : FrechetManifold (ConfigSpace I Ω) := configSpace_frechetManifold I Ω
    ((ContMDiff 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) ∞ (spacetimeDilation I Ω L hL) ∧
        ContMDiff 𝓘(ℝ, Spacetime) 𝓘(ℝ, Spacetime) ∞ (spacetimeDilation I Ω L hL).symm ∧
        Function.Bijective (spacetimeDilation I Ω L hL)) ∧
      ∀ p : spacetimeDomain I Ω,
        ((spacetimeDilation I Ω L hL p : dilatedDomain I Ω L) : Spacetime) =
          spacetimeDilationMap L p.1) ∧
    (spacetimeDilationHom 1 = 1 ∧
      (∀ L₁ L₂ : {r : ℝ // 0 < r},
        spacetimeDilationHom (L₁ * L₂) = spacetimeDilationHom L₁ * spacetimeDilationHom L₂) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Spacetime)) 𝓘(ℝ, Spacetime) ∞
        (fun q : ℝ × Spacetime ↦ spacetimeDilationMap q.1 q.2)) ∧
    IsBastianiDiffeomorph (configPullback I Ω L hL :
      ConfigSpace (dilatedTime I L) (dilatedSpace Ω L) → ConfigSpace I Ω) ∧
    ((augmentedJetProlongation L '' AugmentedJetEquationSubmanifold =
        AugmentedJetEquationSubmanifold) ∧
      (jetProlongation L '' {z ∈ JetEquationSubmanifold | qDotFiber z.2.1 = 0} =
        {z ∈ JetEquationSubmanifold | qDotFiber z.2.1 = 0})) ∧
    ((∀ u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L),
        configPullback I Ω L hL u ∈ scaledLesSolutionSet I Ω L ↔
          u ∈ lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L)) ∧
      (∀ w : AugmentedConfigSpace (dilatedTime I L) (dilatedSpace Ω L),
        augmentedPullback I Ω L hL w ∈ augmentedSolutionSet I Ω ↔
          w ∈ augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L))) ∧
    ((configPullback I Ω L hL '' lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L) =
        scaledLesSolutionSet I Ω L) ∧
      (∀ u : ↥(lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L)),
        (scaledLesSolutionHomeomorph I Ω L hL u : ConfigSpace I Ω) =
          configPullback I Ω L hL u.1) ∧
      (∀ [FrechetManifold ↥(lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L))],
        let _ : FrechetManifold ↥(scaledLesSolutionSet I Ω L) :=
          FrechetManifold.pushforward (scaledLesSolutionHomeomorph I Ω L hL)
        IsBastianiDiffeomorph (scaledLesSolutionHomeomorph I Ω L hL :
          ↥(lesSolutionSet (dilatedTime I L) (dilatedSpace Ω L)) →
            ↥(scaledLesSolutionSet I Ω L))) ∧
      (∀ u δu : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L),
        directionalDeriv (scaledLesResidualMap L)
            (configPullback I Ω L hL u) (configPullback I Ω L hL δu) = 0 ↔
          directionalDeriv lesResidualMap u δu = 0) ∧
      (augmentedPullback I Ω L hL '' augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L) =
        augmentedSolutionSet I Ω) ∧
      (∀ w : ↥(augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L)),
        (augmentedSolutionHomeomorph I Ω L hL w : AugmentedConfigSpace I Ω) =
          augmentedPullback I Ω L hL w.1) ∧
      (∀ [FrechetManifold ↥(augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L))],
        let _ : FrechetManifold ↥(augmentedSolutionSet I Ω) :=
          FrechetManifold.pushforward (augmentedSolutionHomeomorph I Ω L hL)
        IsBastianiDiffeomorph (augmentedSolutionHomeomorph I Ω L hL :
          ↥(augmentedSolutionSet (dilatedTime I L) (dilatedSpace Ω L)) →
            ↥(augmentedSolutionSet I Ω))) ∧
      (∀ w δw : AugmentedConfigSpace (dilatedTime I L) (dilatedSpace Ω L),
        directionalDeriv augmentedResidualMap
            (augmentedPullback I Ω L hL w) (augmentedPullback I Ω L hL δw) = 0 ↔
          directionalDeriv augmentedResidualMap w δw = 0)) := by
  refine ⟨⟨⟨(spacetimeDilation I Ω L hL).contMDiff,
        (spacetimeDilation I Ω L hL).symm.contMDiff,
        (spacetimeDilation I Ω L hL).bijective⟩, fun p ↦ rfl⟩,
    ⟨map_one spacetimeDilationHom, fun L₁ L₂ ↦ map_mul spacetimeDilationHom L₁ L₂,
      contMDiff_spacetimeDilation_joint⟩,
    configPullback_isBastianiDiffeomorph I Ω L hL,
    ⟨augmentedJetEquationSubmanifold_invariant hL, jetEquationSubmanifoldZeroQDot_invariant hL⟩,
    ⟨fun u ↦ scaledLesResidualMap_pullback_eq_zero_iff I Ω L hL u,
      fun w ↦ augmentedResidualMap_pullback_eq_zero_iff I Ω L hL w⟩,
    ⟨scaledLesSolutionSet_eq_image I Ω L hL,
      fun _ ↦ rfl,
      @scaledLesSolutionHomeomorph_isBastianiDiffeomorph I Ω L hL,
      directionalDeriv_scaledLesResidualMap_pullback_eq_zero_iff I Ω L hL,
      augmentedPullback_image_solutionSet I Ω L hL,
      fun _ ↦ rfl,
      @augmentedSolutionHomeomorph_isBastianiDiffeomorph I Ω L hL,
      directionalDeriv_augmentedResidualMap_pullback_eq_zero_iff I Ω L hL⟩⟩

/-! ### Corollary 5.2: Explicit Diffeomorphism Transformation Expression -/

/-- Spacetime coordinate partial derivative operator `∂_μ` (`μ ∈ Fin 4`, with `0 ↦ ∂_t` and
`1..3 ↦ ∂_{x_i}`). -/
def spacetimeDeriv {U : Opens Spacetime} (μ : Fin 4) :
    SmoothMap U ℝ →L[ℝ] SmoothMap U ℝ :=
  Fin.cases dtDeriv dxDeriv μ

/-- **Explicit diffeomorphism transformation expression**:
`∂_μ ∘ ϕ_L^* = ϕ_L^* ∘ (L ∂)_μ` for every spacetime coordinate `μ ∈ Fin 4`. -/
theorem spacetimeDeriv_comp_pullbackField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (μ : Fin 4) (f : SmoothMap (dilatedDomain I Ω L) ℝ) :
    spacetimeDeriv μ (pullbackField I Ω L hL f) =
      L • pullbackField I Ω L hL (spacetimeDeriv μ f) := by
  cases μ using Fin.cases with
  | zero => exact dtDeriv_pullbackField I Ω L hL f
  | succ i => exact dxDeriv_pullbackField I Ω L hL i f

/-- **Form-invariance of the Favre-filtered compressible Navier--Stokes system**: under
`(t, x, u, 𝒬) ↦ (Lt, Lx, u, L^{-1} 𝒬)`, the residual operator transforms by the exact Jacobian
factor `L` (`𝒫̃(Φ̃_L(u, 𝒬)) = L • ϕ_L^*(𝒫̃(u, 𝒬))`) and every component equation is preserved. -/
theorem formInvariance_expression (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (w : AugmentedConfigSpace (dilatedTime I L) (dilatedSpace Ω L))
    (p : spacetimeDomain I Ω) (α : Fin 5) :
    augmentedResidualMap (augmentedPullback I Ω L hL w) p α =
      L * augmentedResidualMap w
        ⟨spacetimeDilationMap L p.1, mapsTo_spacetimeDilationMap I Ω L hL p.2⟩ α := by
  have h := congrArg (fun F ↦ F p α) (augmentedResidualMap_pullback I Ω L hL w)
  have hp : pullbackField I Ω L hL (augmentedResidualMap w) p =
      augmentedResidualMap w
        ⟨spacetimeDilationMap L p.1, mapsTo_spacetimeDilationMap I Ω L hL p.2⟩ :=
    pullbackField_apply I Ω L hL (augmentedResidualMap w) p
  rw [smul_apply, PiLp.smul_apply, smul_eq_mul, hp] at h
  exact h

/-! ### Section 6, Proposition 6.1: Infinitesimal Criterion and Lie Derivative -/

/-- Prolonged infinitesimal generator `pr^(1) X_dil(p, u, Du) = (X_dil(p), (0, -Du))` on the
first jet space `Spacetime × FirstJetFiber`. -/
def prolongedDilationGenerator (z : Spacetime × FirstJetFiber) : Spacetime × FirstJetFiber :=
  (dilationGenerator z.1, (0, -z.2.2))

@[simp]
theorem prolongedDilationGenerator_fst (z : Spacetime × FirstJetFiber) :
    (prolongedDilationGenerator z).1 = z.1 := rfl

@[simp]
theorem prolongedDilationGenerator_snd_fst (z : Spacetime × FirstJetFiber) :
    (prolongedDilationGenerator z).2.1 = 0 := rfl

@[simp]
theorem prolongedDilationGenerator_snd_snd (z : Spacetime × FirstJetFiber) :
    (prolongedDilationGenerator z).2.2 = -z.2.2 := rfl

/-- Differentiating the prolonged dilation `L ↦ j^1 ϕ_L(z)` at `L = 1` yields the prolonged
infinitesimal generator `pr^(1) X_dil(z)`. -/
theorem hasDerivAt_jetProlongation_one (z : Spacetime × FirstJetFiber) :
    HasDerivAt (fun L : ℝ ↦ jetProlongation L z) (prolongedDilationGenerator z) 1 := by
  have h1 : HasDerivAt (fun L : ℝ ↦ spacetimeDilationMap L z.1) (dilationGenerator z.1) 1 :=
    hasDerivAt_spacetimeDilationMap_one z.1
  have h2 : HasDerivAt (fun _ : ℝ ↦ z.2.1) (0 : ConfigFiber) 1 :=
    hasDerivAt_const 1 z.2.1
  have hinv : HasDerivAt (fun L : ℝ ↦ L⁻¹) (-1 : ℝ) 1 := by
    simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0))
  have h3 : HasDerivAt (fun L : ℝ ↦ L⁻¹ • z.2.2) (-z.2.2) 1 := by
    simpa using hinv.smul_const z.2.2
  exact h1.prodMk (h2.prodMk h3)

/-- Helper: directional derivative of a bilinear pairing `B(u, Du)` along `(0, -Du)` equals
`-B(u, Du)` because `B` is linear in `Du`. -/
private theorem hasDirectionalDerivAt_jetLinear (φ : FirstJetFiber → ℝ)
    (_h0 : ∀ u : ConfigFiber, φ (u, 0) = 0)
    (hlin : ∀ (u : ConfigFiber) (a : ℝ) (Du : Spacetime →L[ℝ] ConfigFiber),
      φ (u, a • Du) = a * φ (u, Du))
    (z : Spacetime × FirstJetFiber) :
    HasDirectionalDerivAt (fun w : Spacetime × FirstJetFiber ↦ φ w.2)
      (-φ z.2) z (prolongedDilationGenerator z) := by
  have hev : (fun s : ℝ ↦ s⁻¹ • (φ (z + s • prolongedDilationGenerator z).2 - φ z.2)) =ᶠ[𝓝[≠] 0]
      fun _ ↦ -φ z.2 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    have h2 : (z + s • prolongedDilationGenerator z).2 = (z.2.1, (1 - s) • z.2.2) := by
      refine Prod.ext (by simp [prolongedDilationGenerator]) (ContinuousLinearMap.ext fun w ↦ ?_)
      dsimp [prolongedDilationGenerator]
      simp only [add_apply, smul_apply, neg_apply]
      module
    rw [h2, hlin, smul_eq_mul]
    field_simp [hs']
    ring
  exact tendsto_const_nhds.congr' hev.symm

/-- **Infinitesimal Lie derivative of the continuity residual**: `ℒ_{pr^(1) X_dil} R_0 = -R_0`. -/
theorem lieDeriv_jetResidual_zero (z : Spacetime × FirstJetFiber) :
    directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w 0)
      z (prolongedDilationGenerator z) = -jetResidualMap z 0 := by
  refine (hasDirectionalDerivAt_jetLinear (fun j ↦ jetResidualMap (0, j) 0)
    (fun u ↦ by simp [jetResidualMap, jetPartial, jetProdPartial])
    (fun u a Du ↦ by
      simp only [jetResidualMap, WithLp.ofLp_toLp, jetPartial_smul, jetProdPartial_scale,
        Finset.mul_sum, mul_add]) z).directionalDeriv_eq

/-- **Infinitesimal Lie derivative of the momentum residuals**: `ℒ_{pr^(1) X_dil} R_i = -R_i`. -/
theorem lieDeriv_jetResidual_momentum (i : Fin 3) (z : Spacetime × FirstJetFiber) :
    directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w i.succ.castSucc)
      z (prolongedDilationGenerator z) = -jetResidualMap z i.succ.castSucc := by
  fin_cases i
  · change directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w 1)
        z (prolongedDilationGenerator z) = -jetResidualMap z 1
    refine (hasDirectionalDerivAt_jetLinear (fun j ↦ jetResidualMap (0, j) 1)
      (fun u ↦ by simp [jetResidualMap, jetPartial, jetProdPartial, jetTripleProdPartial])
      (fun u a Du ↦ by
        simp only [jetResidualMap, WithLp.ofLp_toLp, jetPartial_smul, jetProdPartial_scale,
          jetTripleProdPartial_scale, Finset.mul_sum, mul_add, mul_sub, mul_ite, mul_zero])
      z).directionalDeriv_eq
  · change directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w 2)
        z (prolongedDilationGenerator z) = -jetResidualMap z 2
    refine (hasDirectionalDerivAt_jetLinear (fun j ↦ jetResidualMap (0, j) 2)
      (fun u ↦ by simp [jetResidualMap, jetPartial, jetProdPartial, jetTripleProdPartial])
      (fun u a Du ↦ by
        simp only [jetResidualMap, WithLp.ofLp_toLp, jetPartial_smul, jetProdPartial_scale,
          jetTripleProdPartial_scale, Finset.mul_sum, mul_add, mul_sub, mul_ite, mul_zero])
      z).directionalDeriv_eq
  · change directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w 3)
        z (prolongedDilationGenerator z) = -jetResidualMap z 3
    refine (hasDirectionalDerivAt_jetLinear (fun j ↦ jetResidualMap (0, j) 3)
      (fun u ↦ by simp [jetResidualMap, jetPartial, jetProdPartial, jetTripleProdPartial])
      (fun u a Du ↦ by
        simp only [jetResidualMap, WithLp.ofLp_toLp, jetPartial_smul, jetProdPartial_scale,
          jetTripleProdPartial_scale, Finset.mul_sum, mul_add, mul_sub, mul_ite, mul_zero])
      z).directionalDeriv_eq

/-- **Infinitesimal Lie derivative of the energy residual**:
`ℒ_{pr^(1) X_dil} R_4 = -R_4 + Q̇ω`. -/
theorem lieDeriv_jetResidual_energy (z : Spacetime × FirstJetFiber) :
    directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w 4)
      z (prolongedDilationGenerator z) = -jetResidualMap z 4 + qDotFiber z.2.1 := by
  let D : FirstJetFiber → ℝ := fun j ↦ jetResidualMap (0, j) 4 - qDotFiber j.1
  have hD : HasDirectionalDerivAt (fun w : Spacetime × FirstJetFiber ↦ D w.2)
      (-D z.2) z (prolongedDilationGenerator z) :=
    hasDirectionalDerivAt_jetLinear D
      (fun u ↦ by simp [D, jetResidualMap, jetPartial, jetProdPartial, jetTripleProdPartial])
      (fun u a Du ↦ by
        simp only [D, jetResidualMap, WithLp.ofLp_toLp, add_sub_cancel_right, jetPartial_smul,
          jetProdPartial_scale, jetTripleProdPartial_scale, Finset.mul_sum, mul_add, mul_sub]) z
  have hQ : HasDirectionalDerivAt (fun w : Spacetime × FirstJetFiber ↦ qDotFiber w.2.1)
      0 z (prolongedDilationGenerator z) := by
    have hev : (fun s : ℝ ↦ s⁻¹ • (qDotFiber (z + s • prolongedDilationGenerator z).2.1 -
        qDotFiber z.2.1)) =ᶠ[𝓝[≠] 0] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with s _
      simp [prolongedDilationGenerator]
    exact tendsto_const_nhds.congr' hev.symm
  have hsum := hD.add hQ
  have hfn : (fun w : Spacetime × FirstJetFiber ↦ D w.2 + qDotFiber w.2.1) =
      (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w 4) := by
    funext w
    simp [D, jetResidualMap]
  rw [hfn] at hsum
  have heq := hsum.directionalDeriv_eq
  rw [heq]
  simp only [D, jetResidualMap]
  ring

/-- On the equation submanifold `JetEquationSubmanifold`, the Lie derivative of the continuity
residual along `pr^(1) X_dil` vanishes: `ℒ_{pr^(1) X_dil} R_0 = 0`. -/
theorem lieDeriv_jetResidual_zero_on_shell {z : Spacetime × FirstJetFiber}
    (hz : z ∈ JetEquationSubmanifold) :
    directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w 0)
      z (prolongedDilationGenerator z) = 0 := by
  have h0 : jetResidualMap z 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 0) hz
  rw [lieDeriv_jetResidual_zero, h0, neg_zero]

/-- On the equation submanifold `JetEquationSubmanifold`, the Lie derivative of each momentum
residual along `pr^(1) X_dil` vanishes: `ℒ_{pr^(1) X_dil} R_i = 0`. -/
theorem lieDeriv_jetResidual_momentum_on_shell (i : Fin 3) {z : Spacetime × FirstJetFiber}
    (hz : z ∈ JetEquationSubmanifold) :
    directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w i.succ.castSucc)
      z (prolongedDilationGenerator z) = 0 := by
  have hi : jetResidualMap z i.succ.castSucc = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v i.succ.castSucc) hz
  rw [lieDeriv_jetResidual_momentum, hi, neg_zero]

/-- On the equation submanifold `JetEquationSubmanifold`, the Lie derivative of the unaugmented
energy residual along `pr^(1) X_dil` equals `Q̇ω` (vanishing iff `Q̇ω = 0`). -/
theorem lieDeriv_jetResidual_energy_on_shell {z : Spacetime × FirstJetFiber}
    (hz : z ∈ JetEquationSubmanifold) :
    directionalDeriv (fun w : Spacetime × FirstJetFiber ↦ jetResidualMap w 4)
      z (prolongedDilationGenerator z) = qDotFiber z.2.1 := by
  have h4 : jetResidualMap z 4 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 4) hz
  rw [lieDeriv_jetResidual_energy, h4, neg_zero, zero_add]

end Papers.arxiv_2609_11566

end
