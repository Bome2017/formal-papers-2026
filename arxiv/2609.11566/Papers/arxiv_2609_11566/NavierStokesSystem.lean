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

public import Papers.arxiv_2609_11566.ConfigurationJet

/-!
# Favre-Filtered Compressible Navier--Stokes System and Dilation Equivariance

Sections 1, 4, and 5 (scaled-coordinate residual operators and Fréchet regularity) of Yuanya Li,
*"Diffeomorphism Invariance of the Favre-Filtered Compressible Navier--Stokes System under
Spacetime Dilation"* (`arXiv:2609.11566`).

This module formalizes the Favre-filtered compressible Navier--Stokes differential operator with
subgrid-scale closure terms and energy source `Q̇ω`:
- continuity residual `continuityResidual` (`R_0`), momentum residuals `momentumResidual i`
  (`R_1, R_2, R_3`), energy derivative operator `energyDerivResidual`, full energy residual
  `energyResidual` (`R_4`), the combined 5-component residual operator `lesResidualMap`, and the
  solution set (equation submanifold) `lesSolutionSet` (Definition 1.8, Remark 1.9);
- equation-by-equation transformation laws under spacetime dilation pullback `Φ_L` for the
  continuity equation (Proposition 4.1, Corollary 4.2), momentum equations (Proposition 4.3,
  Corollary 4.4), and energy equation (Proposition 4.5, Remark 4.6);
- exact active and passive energy residual identities showing the `(1 - L) ϕ_L^* Q̇ω` source
  discrepancy when `Q̇ω` is pulled back with weight `1` rather than `L` (Theorem 4.7);
- the augmented configuration space `AugmentedConfigSpace I Ω = ConfigSpace I Ω × C^∞(I × Ω, ℝ)`
  with density-weighted source transformation `Φ̃_L(u, 𝒬) = (ϕ_L^* u, L ϕ_L^* 𝒬)` and exact
  equivariance `𝒫̃(Φ̃_L(u, 𝒬)) = L ϕ_L^*(𝒫̃(u, 𝒬))` and solution-set equivalence (Definition 4.8,
  Theorem 4.9, Remark 4.10);
- the dilated-coordinate residual operator `scaledLesResidualMap L` and solution set
  `scaledLesSolutionSet I Ω L` matching the `(Lt, Lx_i)` PDE system, together with Bastiani
  `C^∞` smoothness, continuity, closedness of solution sets, and commutation of linearization
  (`directionalDeriv`) with dilation pullback (Remark 1.9, Theorem 5.1).

## Main declarations

- `continuityResidual`, `momentumResidual`, `energyDerivResidual`, `energyResidual`,
  `lesResidualMap`, `lesSolutionSet`: the 5-component Favre-filtered compressible Navier--Stokes
  residual map and solution set (Definition 1.8).
- `continuityResidual_pullback`, `continuityResidual_pullback_eq_zero_iff`,
  `continuityResidual_passive_eq_zero_iff`: continuity equivariance (Proposition 4.1,
  Corollary 4.2).
- `momentumResidual_pullback`, `momentumResidual_pullback_eq_zero_iff`,
  `momentumResidual_passive_eq_zero_iff`: momentum equivariance (Proposition 4.3, Corollary 4.4).
- `energyDerivResidual_pullback`, `energyResidual_pullback`, `energyResidual_passive_eq`:
  energy residual transformation in active and passive coordinates (Proposition 4.5, Remark 4.6).
- `lesResidualMap_pullback_of_qDot_eq_zero`, `energyResidual_pullback_diff`,
  `lesResidualMap_pullback_energy_diff`: homogeneous equivariance and exact unaugmented source
  discrepancy (Theorem 4.7).
- `AugmentedConfigSpace`, `augmentedResidualMap`, `augmentedPullback`, `augmentedSolutionSet`,
  `augmentedResidualMap_pullback`, `augmentedResidualMap_pullback_eq_zero_iff`: augmented
  configuration space, weight-`L` dilation action, and full equivariance (Definition 4.8,
  Theorem 4.9, Remark 4.10).
- `scaledLesResidualMap`, `scaledLesSolutionSet`, `scaledLesResidualMap_pullback`,
  `scaledLesResidualMap_pullback_eq_zero_iff`: dilated-coordinate `(Lt, Lx_i)` residual operator
  and pullback identity (Theorem 5.1).
- `contDiffBastianiSmoothOn_lesResidualMap`, `contDiffBastianiSmoothOn_scaledLesResidualMap`,
  `contDiffBastianiSmoothOn_augmentedResidualMap`, `isClosed_lesSolutionSet`,
  `isClosed_scaledLesSolutionSet`, `isClosed_augmentedSolutionSet`,
  `directionalDeriv_scaledLesResidualMap_pullback`,
  `directionalDeriv_augmentedResidualMap_pullback`: Bastiani smoothness, closedness of solution
  sets, and linearization commutation (Remark 1.9, Theorem 5.1(vi)).

## Source correspondence

- `diffeomorphism_one.tex`:
  - Definition 1.8 (`\label{sec:infdim}`): `continuityResidual`, `momentumResidual`,
    `energyDerivResidual`, `energyResidual`, `lesResidualMap`, `lesSolutionSet`.
  - Remark 1.9 (`\label{sec:infdim}`): `contDiffBastianiSmoothOn_lesResidualMap`,
    `isBastianiSmoothMap_lesResidualMap`, `isClosed_lesSolutionSet`.
  - Proposition 4.1 (`\label{prop:continuity}`): `continuityResidual_pullback`,
    `continuityResidual_pullback_eq_zero_iff`.
  - Corollary 4.2: `continuityResidual_passive_eq_zero_iff`.
  - Proposition 4.3 (`\label{prop:momentum}`): `momentumResidual_pullback`,
    `momentumResidual_pullback_eq_zero_iff`.
  - Corollary 4.4: `momentumResidual_passive_eq_zero_iff`.
  - Proposition 4.5 & Remark 4.6 (`\label{prop:energy}`): `energyDerivResidual_pullback`,
    `energyResidual_pullback`, `energyResidual_passive_eq`.
  - Theorem 4.7 (`\label{thm:equivariance}`): `lesResidualMap_pullback_of_qDot_eq_zero`,
    `energyResidual_pullback_diff`, `lesResidualMap_pullback_energy_diff`.
  - Definition 4.8, Theorem 4.9 & Remark 4.10 (`\label{thm:full-equivariance}`):
    `AugmentedConfigSpace`, `augmentedResidualMap`, `augmentedPullback`, `augmentedSolutionSet`,
    `augmentedResidualMap_pullback`, `augmentedResidualMap_pullback_eq_zero_iff`.
  - Theorem 5.1 (`\label{thm:main}`, eqs. `(eq:c)`–`(eq:e)` & `(vi)`):
    `inv_smul_continuityResidual`, `inv_smul_momentumResidual`, `inv_smul_energyDerivResidual`,
    `scaledLesResidualMap`, `scaledLesSolutionSet`, `scaledLesResidualMap_pullback`,
    `scaledLesResidualMap_pullback_eq_zero_iff`, `contDiffBastianiSmoothOn_scaledLesResidualMap`,
    `isClosed_scaledLesSolutionSet`, `directionalDeriv_scaledLesResidualMap_pullback`,
    `directionalDeriv_augmentedResidualMap_pullback`.

## Scope and conventions

- In Definition 1.8 (`diffeomorphism_one.tex:194`), the target of `𝒫` is written `C^∞(M, ℝ^3)`
  despite `𝒫_1` having 3 spatial components (`i = 1, 2, 3`); `lesResidualMap` uses the true
  5-dimensional target `EuclideanSpace ℝ (Fin 5)` matching Theorem 4.7
  (`diffeomorphism_one.tex:742`).
- In Proposition 4.5 (`diffeomorphism_one.tex:666-725`) and Theorem 4.7
  (`diffeomorphism_one.tex:740-753`), active solution-set equivalence on `𝒫` for `L ≠ 1` requires
  either expressing the target system in the dilated `(Lt, Lx_i)` operators
  (`scaledLesResidualMap`) or transforming the source term with weight `L` (Definition 4.8 and
  Theorem 4.9, `diffeomorphism_one.tex:804-874`); `energyResidual_pullback_diff`,
  `lesResidualMap_pullback_energy_diff`, `scaledLesResidualMap_pullback`, and
  `augmentedResidualMap_pullback` record both the exact unaugmented difference and the exact
  invariance identities.
-/

@[expose] public section

noncomputable section

open LocallyConvex Set Filter TopologicalSpace
open scoped ContDiff Manifold

namespace Papers.arxiv_2609_11566

/-! ### Definition 1.8: PDE Residual Operators and Equation Submanifold -/

/-- Continuity residual `R_0[u] = ∂_t ρ̄ + ∑_i ∂_{x_i}(ρ̄ ũ_i)`. -/
def continuityResidual {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    SmoothMap (spacetimeDomain I Ω) ℝ :=
  dtDeriv (barrhoField u) +
    ∑ i : Fin 3, dxDeriv i (barrhoField u * tiluField i u)

theorem continuityResidual_def {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    continuityResidual u =
      dtDeriv (barrhoField u) + ∑ i : Fin 3, dxDeriv i (barrhoField u * tiluField i u) :=
  rfl

/-- Momentum residual `R_{1,i}[u]` (`i ∈ Fin 3`) of the Favre-filtered compressible LES system. -/
def momentumResidual {I : Opens ℝ} {Ω : Opens Space3} (i : Fin 3) (u : ConfigSpace I Ω) :
    SmoothMap (spacetimeDomain I Ω) ℝ :=
  dtDeriv (barrhoField u * tiluField i u) +
    ∑ j : Fin 3, dxDeriv j
      (barrhoField u * tiluField i u * tiluField j u +
        (if i = j then barpField u else 0) - bartauField i j u) +
    ∑ j : Fin 3, dxDeriv j (tauSgsField i j u)

theorem momentumResidual_def {I : Opens ℝ} {Ω : Opens Space3} (i : Fin 3)
    (u : ConfigSpace I Ω) :
    momentumResidual i u =
      dtDeriv (barrhoField u * tiluField i u) +
        ∑ j : Fin 3, dxDeriv j
          (barrhoField u * tiluField i u * tiluField j u +
            (if i = j then barpField u else 0) - bartauField i j u) +
        ∑ j : Fin 3, dxDeriv j (tauSgsField i j u) :=
  rfl

/-- Derivative part `D_energy[u]` of the energy equation (all first-order flux divergence terms
without the zero-order source `Q̇ω`). -/
def energyDerivResidual {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    SmoothMap (spacetimeDomain I Ω) ℝ :=
  dtDeriv (barrhoField u * barEField u) +
    ∑ i : Fin 3, dxDeriv i
      ((barrhoField u * barEField u + barpField u) * tiluField i u +
        barqField i u - ∑ j : Fin 3, tiluField j u * bartauField i j u) +
    ∑ i : Fin 3, dxDeriv i (hSgsField i u) +
    ∑ i : Fin 3, ∑ j : Fin 3, dxDeriv i (sigmaSgsField i j u)

theorem energyDerivResidual_def {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    energyDerivResidual u =
      dtDeriv (barrhoField u * barEField u) +
        ∑ i : Fin 3, dxDeriv i
          ((barrhoField u * barEField u + barpField u) * tiluField i u +
            barqField i u - ∑ j : Fin 3, tiluField j u * bartauField i j u) +
        ∑ i : Fin 3, dxDeriv i (hSgsField i u) +
        ∑ i : Fin 3, ∑ j : Fin 3, dxDeriv i (sigmaSgsField i j u) :=
  rfl

/-- Full energy residual `R_4[u] = D_energy[u] + Q̇ω`. -/
def energyResidual {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    SmoothMap (spacetimeDomain I Ω) ℝ :=
  energyDerivResidual u + qDotField u

theorem energyResidual_def {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    energyResidual u = energyDerivResidual u + qDotField u :=
  rfl

/-- Assemble five scalar smooth fields `(r₀, r₁, r₂, r₃, r₄)` into a smooth `ℝ⁵`-valued map. -/
def packFiveResiduals {U : Opens Spacetime} (r : Fin 5 → SmoothMap U ℝ) :
    SmoothMap U (EuclideanSpace ℝ (Fin 5)) :=
  SmoothMap.ofContDiffOn
    (fun p ↦ WithLp.toLp 2 (fun k : Fin 5 ↦ (r k).extend p))
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k ↦ (r k).contDiffOn_extend))

@[simp]
theorem packFiveResiduals_apply {U : Opens Spacetime} (r : Fin 5 → SmoothMap U ℝ)
    (p : U) (k : Fin 5) :
    packFiveResiduals r p k = r k p := by
  change (r k).extend p.1 = r k p
  exact (r k).extend_coe p

/-- Decomposition of `packFiveResiduals r` as a linear combination of coordinate-inclusion
postcompositions. -/
theorem packFiveResiduals_eq_sum {U : Opens Spacetime} (r : Fin 5 → SmoothMap U ℝ) :
    packFiveResiduals r =
      ∑ k : Fin 5,
        postcompSmoothCLM
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k (1 : ℝ))) (r k) := by
  ext p i
  rw [packFiveResiduals_apply, Fin.sum_univ_five]
  fin_cases i <;>
    simp [add_apply, PiLp.add_apply, postcompSmoothCLM_apply]

/-- Combined 5-component Favre-filtered compressible Navier--Stokes residual operator
`𝒫 = (R_0, R_1, R_2, R_3, R_4) : ConfigSpace I Ω → SmoothMap (I × Ω) (EuclideanSpace ℝ (Fin 5))`. -/
def lesResidualMap {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    SmoothMap (spacetimeDomain I Ω) (EuclideanSpace ℝ (Fin 5)) :=
  packFiveResiduals ![continuityResidual u, momentumResidual 0 u, momentumResidual 1 u,
    momentumResidual 2 u, energyResidual u]

theorem lesResidualMap_def {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    lesResidualMap u =
      packFiveResiduals ![continuityResidual u, momentumResidual 0 u, momentumResidual 1 u,
        momentumResidual 2 u, energyResidual u] :=
  rfl

@[simp]
theorem lesResidualMap_apply_zero {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    lesResidualMap u p 0 = continuityResidual u p :=
  packFiveResiduals_apply _ p 0

@[simp]
theorem lesResidualMap_apply_one {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    lesResidualMap u p 1 = momentumResidual 0 u p :=
  packFiveResiduals_apply _ p 1

@[simp]
theorem lesResidualMap_apply_two {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    lesResidualMap u p 2 = momentumResidual 1 u p :=
  packFiveResiduals_apply _ p 2

@[simp]
theorem lesResidualMap_apply_three {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    lesResidualMap u p 3 = momentumResidual 2 u p :=
  packFiveResiduals_apply _ p 3

@[simp]
theorem lesResidualMap_apply_four {I : Opens ℝ} {Ω : Opens Space3}
    (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    lesResidualMap u p 4 = energyResidual u p :=
  packFiveResiduals_apply _ p 4

/-- Characterization of `lesResidualMap u = 0` by vanishing of all five component residuals. -/
theorem lesResidualMap_eq_zero_iff {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    lesResidualMap u = 0 ↔
      continuityResidual u = 0 ∧
        (∀ i : Fin 3, momentumResidual i u = 0) ∧
        energyResidual u = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · ext p
      simpa using congrArg (fun F ↦ F p 0) h
    · ext p
      fin_cases i
      · simpa using congrArg (fun F ↦ F p 1) h
      · simpa using congrArg (fun F ↦ F p 2) h
      · simpa using congrArg (fun F ↦ F p 3) h
    · ext p
      simpa using congrArg (fun F ↦ F p 4) h
  · rintro ⟨hc, hm, he⟩
    ext p k
    fin_cases k
    · simpa using congrArg (fun f ↦ f p) hc
    · simpa using congrArg (fun f ↦ f p) (hm 0)
    · simpa using congrArg (fun f ↦ f p) (hm 1)
    · simpa using congrArg (fun f ↦ f p) (hm 2)
    · simpa using congrArg (fun f ↦ f p) he

/-- The equation submanifold (solution set) `𝒮_{I × Ω} = {u ∈ 𝒞_{I × Ω} : 𝒫(u) = 0}`. -/
def lesSolutionSet (I : Opens ℝ) (Ω : Opens Space3) : Set (ConfigSpace I Ω) :=
  {u : ConfigSpace I Ω | lesResidualMap u = 0}

@[simp]
theorem mem_lesSolutionSet {I : Opens ℝ} {Ω : Opens Space3} {u : ConfigSpace I Ω} :
    u ∈ lesSolutionSet I Ω ↔ lesResidualMap u = 0 :=
  Iff.rfl

/-! ### Helper Lemmas: Pullback Commutation with Algebraic Operations -/

private def pbField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) F ≃L[ℝ]
      SmoothMap (spacetimeDomain I Ω) F :=
  pullbackField I Ω L hL

private theorem pullbackField_apply' (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) F)
    (p : spacetimeDomain I Ω) :
    pullbackField I Ω L hL f p =
      f ⟨spacetimeDilationMap L p.1, mapsTo_spacetimeDilationMap I Ω L hL p.2⟩ :=
  pullbackField_apply I Ω L hL f p

private theorem pbField_sub (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f g : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) ℝ) :
    pbField I Ω L hL (f - g) = pbField I Ω L hL f - pbField I Ω L hL g :=
  map_sub (pbField I Ω L hL) f g

private theorem pbField_add (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f g : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) ℝ) :
    pbField I Ω L hL (f + g) = pbField I Ω L hL f + pbField I Ω L hL g :=
  map_add (pbField I Ω L hL) f g

private theorem pbField_mul (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f g : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) ℝ) :
    pbField I Ω L hL (f * g) = pbField I Ω L hL f * pbField I Ω L hL g :=
  pullbackField_mul I Ω L hL f g

private theorem pbField_sum {ι : Type*} (s : Finset ι)
    (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f : ι → SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) ℝ) :
    pbField I Ω L hL (∑ i ∈ s, f i) = ∑ i ∈ s, pbField I Ω L hL (f i) :=
  map_sum (pbField I Ω L hL) f s

private theorem pbField_ite_zero (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (P : Prop) [Decidable P]
    (f : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) ℝ) :
    pbField I Ω L hL (if P then f else 0) =
      if P then pbField I Ω L hL f else 0 := by
  split_ifs
  · rfl
  · exact (pbField I Ω L hL).map_zero

private theorem pullbackField_add' (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f g : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) ℝ) :
    pullbackField I Ω L hL (f + g) = pullbackField I Ω L hL f + pullbackField I Ω L hL g :=
  map_add (pullbackField I Ω L hL) f g

private theorem pullbackField_eq_zero_iff' (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) F) :
    pullbackField I Ω L hL f = 0 ↔ f = 0 :=
  (pullbackField I Ω L hL).map_eq_zero_iff

private theorem pbField_postcompSmoothCLM (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (M : ConfigFiber →L[ℝ] F₂)
    (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    postcompSmoothCLM M (configPullback I Ω L hL u) =
      pbField I Ω L hL (postcompSmoothCLM M u) :=
  pullbackField_postcompSmoothCLM I Ω L hL M u

private theorem pullbackField_postcompSmoothCLM' (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (M : ConfigFiber →L[ℝ] F₂)
    (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    postcompSmoothCLM M (configPullback I Ω L hL u) =
      pullbackField I Ω L hL (postcompSmoothCLM M u) :=
  pullbackField_postcompSmoothCLM I Ω L hL M u

private theorem dtDeriv_pbField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (f : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) ℝ) :
    dtDeriv (pbField I Ω L hL f) = L • pbField I Ω L hL (dtDeriv f) :=
  dtDeriv_pullbackField I Ω L hL f

private theorem dxDeriv_pbField (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (i : Fin 3) (f : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) ℝ) :
    dxDeriv i (pbField I Ω L hL f) = L • pbField I Ω L hL (dxDeriv i f) :=
  dxDeriv_pullbackField I Ω L hL i f

/-! ### Proposition 4.1 & Corollary 4.2: Continuity Equation Equivariance -/

/-- **Continuity equation equivariance**: `R_0[Φ_L(u)] = L · ϕ_L^*(R_0[u])`. -/
theorem continuityResidual_pullback (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    continuityResidual (configPullback I Ω L hL u) =
      L • pullbackField I Ω L hL (continuityResidual u) := by
  change continuityResidual (configPullback I Ω L hL u) =
    L • pbField I Ω L hL (continuityResidual u)
  rw [continuityResidual_def, continuityResidual_def]
  have hrho : barrhoField (configPullback I Ω L hL u) =
      pbField I Ω L hL (barrhoField u) :=
    pbField_postcompSmoothCLM I Ω L hL barrhoFiber u
  have hvel : ∀ i : Fin 3, tiluField i (configPullback I Ω L hL u) =
      pbField I Ω L hL (tiluField i u) := fun i ↦
    pbField_postcompSmoothCLM I Ω L hL (tiluFiber i) u
  rw [hrho]
  simp_rw [hvel, ← pbField_mul]
  rw [dtDeriv_pbField]
  simp_rw [dxDeriv_pbField, ← Finset.smul_sum, ← pbField_sum, ← smul_add, ← pbField_add]

/-- **Continuity solution equivalence**: `R_0[Φ_L(u)] = 0 ↔ R_0[u] = 0` for `L > 0`. -/
theorem continuityResidual_pullback_eq_zero_iff (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    continuityResidual (configPullback I Ω L hL u) = 0 ↔ continuityResidual u = 0 := by
  rw [continuityResidual_pullback, smul_eq_zero, or_iff_right hL.ne', pullbackField_eq_zero_iff']

/-- **Passive continuity equation in dilated coordinates `(T, X) = (L t, L x)`**:
for `g = pushforwardConfig I Ω L hL u`, `R_0[g] = 0 ↔ R_0[u] = 0`. -/
theorem continuityResidual_passive_eq_zero_iff (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) (u : ConfigSpace I Ω) :
    continuityResidual (pushforwardConfig I Ω L hL u) = 0 ↔ continuityResidual u = 0 := by
  let g := pushforwardConfig I Ω L hL u
  have hu : configPullback I Ω L hL g = u := by
    refine SmoothMap.ext fun p ↦ ?_
    rw [configPullback_apply]
    dsimp only [g]
    exact (pushforwardConfig_apply I Ω L hL u
      ⟨spacetimeDilationMap L p.1, mapsTo_spacetimeDilationMap I Ω L hL p.2⟩).trans
      (congrArg u (Subtype.ext (by simp [spacetimeDilationMap_apply, inv_smul_smul₀ hL.ne'])))
  have h := continuityResidual_pullback_eq_zero_iff I Ω L hL g
  rw [hu] at h
  exact h.symm

/-! ### Proposition 4.3 & Corollary 4.4: Momentum Equation Equivariance -/

/-- **Momentum equation equivariance**: `R_i[Φ_L(u)] = L · ϕ_L^*(R_i[u])` for each spatial
component `i ∈ Fin 3`. -/
theorem momentumResidual_pullback (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (i : Fin 3) (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    momentumResidual i (configPullback I Ω L hL u) =
      L • pullbackField I Ω L hL (momentumResidual i u) := by
  change momentumResidual i (configPullback I Ω L hL u) =
    L • pbField I Ω L hL (momentumResidual i u)
  rw [momentumResidual_def, momentumResidual_def]
  have hrho : barrhoField (configPullback I Ω L hL u) =
      pbField I Ω L hL (barrhoField u) :=
    pbField_postcompSmoothCLM I Ω L hL barrhoFiber u
  have hvel : ∀ j : Fin 3, tiluField j (configPullback I Ω L hL u) =
      pbField I Ω L hL (tiluField j u) := fun j ↦
    pbField_postcompSmoothCLM I Ω L hL (tiluFiber j) u
  have hp : barpField (configPullback I Ω L hL u) =
      pbField I Ω L hL (barpField u) :=
    pbField_postcompSmoothCLM I Ω L hL barpFiber u
  have htau : ∀ j : Fin 3, bartauField i j (configPullback I Ω L hL u) =
      pbField I Ω L hL (bartauField i j u) := fun j ↦
    pbField_postcompSmoothCLM I Ω L hL (bartauFiber i j) u
  have hsgs : ∀ j : Fin 3, tauSgsField i j (configPullback I Ω L hL u) =
      pbField I Ω L hL (tauSgsField i j u) := fun j ↦
    pbField_postcompSmoothCLM I Ω L hL (tauSgsFiber i j) u
  rw [hrho, hp]
  simp_rw [hvel, htau, hsgs, ← pbField_mul, ← pbField_ite_zero,
    ← pbField_add, ← pbField_sub]
  rw [dtDeriv_pbField]
  simp_rw [dxDeriv_pbField, ← Finset.smul_sum, ← pbField_sum, ← smul_add, ← pbField_add]

/-- **Momentum solution equivalence**: `R_i[Φ_L(u)] = 0 ↔ R_i[u] = 0` for `L > 0`. -/
theorem momentumResidual_pullback_eq_zero_iff (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) (i : Fin 3) (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    momentumResidual i (configPullback I Ω L hL u) = 0 ↔ momentumResidual i u = 0 := by
  rw [momentumResidual_pullback, smul_eq_zero, or_iff_right hL.ne', pullbackField_eq_zero_iff']

/-- **Passive momentum equation in dilated coordinates `(T, X) = (L t, L x)`**:
for `g = pushforwardConfig I Ω L hL u`, `R_i[g] = 0 ↔ R_i[u] = 0`. -/
theorem momentumResidual_passive_eq_zero_iff (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) (i : Fin 3) (u : ConfigSpace I Ω) :
    momentumResidual i (pushforwardConfig I Ω L hL u) = 0 ↔ momentumResidual i u = 0 := by
  let g := pushforwardConfig I Ω L hL u
  have hu : configPullback I Ω L hL g = u := by
    refine SmoothMap.ext fun p ↦ ?_
    rw [configPullback_apply]
    dsimp only [g]
    exact (pushforwardConfig_apply I Ω L hL u
      ⟨spacetimeDilationMap L p.1, mapsTo_spacetimeDilationMap I Ω L hL p.2⟩).trans
      (congrArg u (Subtype.ext (by simp [spacetimeDilationMap_apply, inv_smul_smul₀ hL.ne'])))
  have h := momentumResidual_pullback_eq_zero_iff I Ω L hL i g
  rw [hu] at h
  exact h.symm

/-! ### Proposition 4.5, Remark 4.6 & Theorem 4.7: Energy Equation and Combined System -/

/-- Derivative part `D_energy[u]` of the energy residual scales by `L` under `Φ_L`. -/
theorem energyDerivResidual_pullback (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    energyDerivResidual (configPullback I Ω L hL u) =
      L • pullbackField I Ω L hL (energyDerivResidual u) := by
  change energyDerivResidual (configPullback I Ω L hL u) =
    L • pbField I Ω L hL (energyDerivResidual u)
  rw [energyDerivResidual_def, energyDerivResidual_def]
  have hrho : barrhoField (configPullback I Ω L hL u) =
      pbField I Ω L hL (barrhoField u) :=
    pbField_postcompSmoothCLM I Ω L hL barrhoFiber u
  have hE : barEField (configPullback I Ω L hL u) =
      pbField I Ω L hL (barEField u) :=
    pbField_postcompSmoothCLM I Ω L hL barEFiber u
  have hp : barpField (configPullback I Ω L hL u) =
      pbField I Ω L hL (barpField u) :=
    pbField_postcompSmoothCLM I Ω L hL barpFiber u
  have hvel : ∀ i : Fin 3, tiluField i (configPullback I Ω L hL u) =
      pbField I Ω L hL (tiluField i u) := fun i ↦
    pbField_postcompSmoothCLM I Ω L hL (tiluFiber i) u
  have hq : ∀ i : Fin 3, barqField i (configPullback I Ω L hL u) =
      pbField I Ω L hL (barqField i u) := fun i ↦
    pbField_postcompSmoothCLM I Ω L hL (barqFiber i) u
  have htau : ∀ i j : Fin 3, bartauField i j (configPullback I Ω L hL u) =
      pbField I Ω L hL (bartauField i j u) := fun i j ↦
    pbField_postcompSmoothCLM I Ω L hL (bartauFiber i j) u
  have hh : ∀ i : Fin 3, hSgsField i (configPullback I Ω L hL u) =
      pbField I Ω L hL (hSgsField i u) := fun i ↦
    pbField_postcompSmoothCLM I Ω L hL (hSgsFiber i) u
  have hsig : ∀ i j : Fin 3, sigmaSgsField i j (configPullback I Ω L hL u) =
      pbField I Ω L hL (sigmaSgsField i j u) := fun i j ↦
    pbField_postcompSmoothCLM I Ω L hL (sigmaSgsFiber i j) u
  rw [hrho, hE, hp]
  simp only [hvel, hq, htau, hh, hsig, ← pbField_mul, ← pbField_sum, ← pbField_add, ← pbField_sub,
    dtDeriv_pbField, dxDeriv_pbField, ← Finset.smul_sum, ← smul_add]

/-- **Full energy residual transformation under unaugmented pullback `Φ_L`**:
`R_4[Φ_L(u)] = L · ϕ_L^*(D_energy[u]) + ϕ_L^*(Q̇ω)`. -/
theorem energyResidual_pullback (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    energyResidual (configPullback I Ω L hL u) =
      L • pullbackField I Ω L hL (energyDerivResidual u) +
        pullbackField I Ω L hL (qDotField u) := by
  have hq : qDotField (configPullback I Ω L hL u) =
      pullbackField I Ω L hL (qDotField u) :=
    pullbackField_postcompSmoothCLM' I Ω L hL qDotFiber u
  rw [energyResidual_def, energyDerivResidual_pullback, hq]

/-- **Exact source discrepancy in the unaugmented energy residual**:
`R_4[Φ_L(u)] - L · ϕ_L^*(R_4[u]) = (1 - L) • ϕ_L^*(Q̇ω)`. -/
theorem energyResidual_pullback_diff (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    energyResidual (configPullback I Ω L hL u) -
      L • pullbackField I Ω L hL (energyResidual u) =
      (1 - L) • pullbackField I Ω L hL (qDotField u) := by
  rw [energyResidual_pullback, energyResidual_def, pullbackField_add', smul_add, sub_smul, one_smul]
  abel

/-- **Passive energy equation in dilated coordinates `(T, X) = (L t, L x)`**:
for `g = pushforwardConfig I Ω L hL u`,
`D_energy[g] + L⁻¹ • (Q̇ω ∘ ϕ_L^{-1}) = L⁻¹ • (R_4[u] ∘ ϕ_L^{-1})`. -/
theorem energyResidual_passive_eq (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u : ConfigSpace I Ω) :
    let g := pushforwardConfig I Ω L hL u
    let u' : ConfigSpace (dilatedTime (dilatedTime I L) L⁻¹)
        (dilatedSpace (dilatedSpace Ω L) L⁻¹) :=
      SmoothMap.ofContDiffOn u.extend (by
        rw [dilatedTime_inv I hL.ne', dilatedSpace_inv Ω hL.ne']
        exact u.contDiffOn_extend)
    energyDerivResidual g +
      L⁻¹ • pullbackField (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL)
        (qDotField u') =
      L⁻¹ • pullbackField (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL)
        (energyResidual u') := by
  intro g u'
  have hg : g = configPullback (dilatedTime I L) (dilatedSpace Ω L) L⁻¹ (inv_pos.mpr hL) u' := by
    refine SmoothMap.ext fun q ↦ ?_
    simp only [g, u', configPullback_apply, SmoothMap.ofContDiffOn_apply]
    exact (pushforwardConfig_apply I Ω L hL u q).trans
      (u.extend_apply_of_mem (mapsTo_spacetimeDilationMap_inv I Ω L q.2)).symm
  rw [hg, energyDerivResidual_pullback, energyResidual_def, pullbackField_add', smul_add]

/-- When the energy source `Q̇ω = 0`, the unaugmented 5-component residual operator is strictly
equivariant: `𝒫(Φ_L(u)) = L · ϕ_L^*(𝒫(u))`. -/
theorem lesResidualMap_pullback_of_qDot_eq_zero (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L))
    (hq : qDotField u = 0) :
    lesResidualMap (configPullback I Ω L hL u) =
      L • pullbackField I Ω L hL (lesResidualMap u) := by
  have hq' : qDotField (configPullback I Ω L hL u) = pullbackField I Ω L hL (qDotField u) :=
    pullbackField_postcompSmoothCLM' I Ω L hL qDotFiber u
  ext p k
  fin_cases k
  · simp [continuityResidual_pullback, pullbackField_apply']
  · simp [momentumResidual_pullback, pullbackField_apply']
  · simp [momentumResidual_pullback, pullbackField_apply']
  · simp [momentumResidual_pullback, pullbackField_apply']
  · simp [energyResidual_def, energyDerivResidual_pullback, hq', hq, pullbackField_apply']

/-- Pointwise energy-component difference of the 5-component residual operator under unaugmented
pullback `Φ_L`: `(𝒫(Φ_L(u)) - L • ϕ_L^*(𝒫(u)))(p) 4 = (1 - L) * (ϕ_L^*(Q̇ω))(p)`. -/
theorem lesResidualMap_pullback_energy_diff (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L))
    (p : spacetimeDomain I Ω) :
    (lesResidualMap (configPullback I Ω L hL u) -
        L • pullbackField I Ω L hL (lesResidualMap u)) p 4 =
      (1 - L) * pullbackField I Ω L hL (qDotField u) p := by
  simp only [sub_apply, smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    lesResidualMap_apply_four, smul_eq_mul, pullbackField_apply']
  have h := congrArg (fun f ↦ f p) (energyResidual_pullback_diff I Ω L hL u)
  simpa [sub_apply, smul_apply, smul_eq_mul, pullbackField_apply'] using h

/-! ### Definition 4.8, Theorem 4.9 & Remark 4.10: Augmented Configuration Space -/

/-- Augmented configuration space `𝒞̃ = 𝒞 × C^∞(I × Ω, ℝ)` pairing the field tuple `u` with a
density-weighted energy source field `𝒬`. -/
abbrev AugmentedConfigSpace (I : Opens ℝ) (Ω : Opens Space3) : Type :=
  ConfigSpace I Ω × SmoothMap (spacetimeDomain I Ω) ℝ

/-- `AugmentedConfigSpace I Ω` is a real Fréchet space as a product of Fréchet spaces. -/
theorem augmentedConfigSpace_isFrechetSpace (I : Opens ℝ) (Ω : Opens Space3) :
    IsFrechetSpace ℝ (AugmentedConfigSpace I Ω) :=
  IsFrechetSpace.prod

/-- Canonical Fréchet manifold structure on `AugmentedConfigSpace I Ω`. -/
@[instance_reducible]
def augmentedConfigSpace_frechetManifold (I : Opens ℝ) (Ω : Opens Space3) :
    FrechetManifold (AugmentedConfigSpace I Ω) :=
  @frechetManifoldOfFrechetSpace (AugmentedConfigSpace I Ω) _ _ _ IsFrechetSpace.prod

/-- Augmented 5-component residual map `𝒫̃(u, 𝒬)` obtained by replacing `Q̇ω` in the energy
equation with the independent source density field `𝒬`. -/
def augmentedResidualMap {I : Opens ℝ} {Ω : Opens Space3} (w : AugmentedConfigSpace I Ω) :
    SmoothMap (spacetimeDomain I Ω) (EuclideanSpace ℝ (Fin 5)) :=
  packFiveResiduals ![continuityResidual w.1, momentumResidual 0 w.1, momentumResidual 1 w.1,
    momentumResidual 2 w.1, energyDerivResidual w.1 + w.2]

theorem augmentedResidualMap_def {I : Opens ℝ} {Ω : Opens Space3}
    (w : AugmentedConfigSpace I Ω) :
    augmentedResidualMap w =
      packFiveResiduals ![continuityResidual w.1, momentumResidual 0 w.1, momentumResidual 1 w.1,
        momentumResidual 2 w.1, energyDerivResidual w.1 + w.2] :=
  rfl

@[simp]
theorem augmentedResidualMap_apply_zero {I : Opens ℝ} {Ω : Opens Space3}
    (w : AugmentedConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    augmentedResidualMap w p 0 = continuityResidual w.1 p :=
  packFiveResiduals_apply _ p 0

@[simp]
theorem augmentedResidualMap_apply_one {I : Opens ℝ} {Ω : Opens Space3}
    (w : AugmentedConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    augmentedResidualMap w p 1 = momentumResidual 0 w.1 p :=
  packFiveResiduals_apply _ p 1

@[simp]
theorem augmentedResidualMap_apply_two {I : Opens ℝ} {Ω : Opens Space3}
    (w : AugmentedConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    augmentedResidualMap w p 2 = momentumResidual 1 w.1 p :=
  packFiveResiduals_apply _ p 2

@[simp]
theorem augmentedResidualMap_apply_three {I : Opens ℝ} {Ω : Opens Space3}
    (w : AugmentedConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    augmentedResidualMap w p 3 = momentumResidual 2 w.1 p :=
  packFiveResiduals_apply _ p 3

@[simp]
theorem augmentedResidualMap_apply_four {I : Opens ℝ} {Ω : Opens Space3}
    (w : AugmentedConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    augmentedResidualMap w p 4 = energyDerivResidual w.1 p + w.2 p :=
  packFiveResiduals_apply _ p 4

/-- Characterization of `augmentedResidualMap w = 0` by vanishing of all five components. -/
theorem augmentedResidualMap_eq_zero_iff {I : Opens ℝ} {Ω : Opens Space3}
    (w : AugmentedConfigSpace I Ω) :
    augmentedResidualMap w = 0 ↔
      continuityResidual w.1 = 0 ∧
        (∀ i : Fin 3, momentumResidual i w.1 = 0) ∧
        energyDerivResidual w.1 + w.2 = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · ext p
      simpa using congrArg (fun F ↦ F p 0) h
    · ext p
      fin_cases i
      · simpa using congrArg (fun F ↦ F p 1) h
      · simpa using congrArg (fun F ↦ F p 2) h
      · simpa using congrArg (fun F ↦ F p 3) h
    · ext p
      simpa [add_apply] using congrArg (fun F ↦ F p 4) h
  · rintro ⟨hc, hm, he⟩
    ext p k
    fin_cases k
    · simpa using congrArg (fun f ↦ f p) hc
    · simpa using congrArg (fun f ↦ f p) (hm 0)
    · simpa using congrArg (fun f ↦ f p) (hm 1)
    · simpa using congrArg (fun f ↦ f p) (hm 2)
    · simpa [add_apply] using congrArg (fun f ↦ f p) he

/-- Augmented dilation pullback `Φ̃_L(u, 𝒬) = (ϕ_L^* u, L · ϕ_L^* 𝒬)` as a topological
`ℝ`-linear isomorphism. -/
def augmentedPullback (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L) :
    AugmentedConfigSpace (dilatedTime I L) (dilatedSpace Ω L) ≃L[ℝ]
      AugmentedConfigSpace I Ω :=
  let fwd : SmoothMap (dilatedDomain I Ω L) ℝ →L[ℝ]
      SmoothMap (spacetimeDomain I Ω) ℝ :=
    L • (pullbackField I Ω L hL).toContinuousLinearMap
  let inv : SmoothMap (spacetimeDomain I Ω) ℝ →L[ℝ]
      SmoothMap (dilatedDomain I Ω L) ℝ :=
    L⁻¹ • (pullbackField I Ω L hL).symm.toContinuousLinearMap
  let scaled : SmoothMap (dilatedDomain I Ω L) ℝ ≃L[ℝ]
      SmoothMap (spacetimeDomain I Ω) ℝ :=
    { toLinearMap := fwd.toLinearMap
      invFun := inv
      left_inv := fun f ↦ by
        change L⁻¹ • (pullbackField I Ω L hL).symm (L • pullbackField I Ω L hL f) = f
        rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ hL.ne', one_smul]
      right_inv := fun g ↦ by
        change L • pullbackField I Ω L hL (L⁻¹ • (pullbackField I Ω L hL).symm g) = g
        rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ hL.ne', one_smul]
      continuous_toFun := fwd.continuous
      continuous_invFun := inv.continuous }
  let scaled' : SmoothMap (spacetimeDomain (dilatedTime I L) (dilatedSpace Ω L)) ℝ ≃L[ℝ]
      SmoothMap (spacetimeDomain I Ω) ℝ := scaled
  (configPullback I Ω L hL).prodCongr scaled'

@[simp]
theorem augmentedPullback_apply (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (w : AugmentedConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    augmentedPullback I Ω L hL w =
      (configPullback I Ω L hL w.1, L • pullbackField I Ω L hL w.2) :=
  rfl

/-- Augmented solution set `𝒮̃_{I × Ω} = {(u, 𝒬) ∈ 𝒞̃_{I × Ω} : 𝒫̃(u, 𝒬) = 0}`. -/
def augmentedSolutionSet (I : Opens ℝ) (Ω : Opens Space3) : Set (AugmentedConfigSpace I Ω) :=
  {w : AugmentedConfigSpace I Ω | augmentedResidualMap w = 0}

@[simp]
theorem mem_augmentedSolutionSet {I : Opens ℝ} {Ω : Opens Space3}
    {w : AugmentedConfigSpace I Ω} :
    w ∈ augmentedSolutionSet I Ω ↔ augmentedResidualMap w = 0 :=
  Iff.rfl

/-- **Full equivariance with density-weighted source**:
`𝒫̃(Φ̃_L(u, 𝒬)) = L · ϕ_L^*(𝒫̃(u, 𝒬))` for every `L > 0` and `(u, 𝒬) ∈ 𝒞̃`. -/
theorem augmentedResidualMap_pullback (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (w : AugmentedConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    augmentedResidualMap (augmentedPullback I Ω L hL w) =
      L • pullbackField I Ω L hL (augmentedResidualMap w) := by
  ext p k
  fin_cases k
  · simp [continuityResidual_pullback, pullbackField_apply']
  · simp [momentumResidual_pullback, pullbackField_apply']
  · simp [momentumResidual_pullback, pullbackField_apply']
  · simp [momentumResidual_pullback, pullbackField_apply']
  · simp [energyDerivResidual_pullback, pullbackField_apply', mul_add]

/-- **Exact solution-set equivalence for the full compressible LES system with source**:
`𝒫̃(Φ̃_L(u, 𝒬)) = 0 ↔ 𝒫̃(u, 𝒬) = 0` for every `L > 0`. -/
theorem augmentedResidualMap_pullback_eq_zero_iff (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) (w : AugmentedConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    augmentedResidualMap (augmentedPullback I Ω L hL w) = 0 ↔ augmentedResidualMap w = 0 := by
  rw [augmentedResidualMap_pullback, smul_eq_zero, or_iff_right hL.ne', pullbackField_eq_zero_iff']

/-! ### Theorem 5.1: Dilated-Coordinate Residual Operator `(Lt, Lx_i)` -/

/-- The scaled continuity residual `L⁻¹ • R_0[u]` equals the continuity operator written in the
dilated-coordinate derivatives `∂/∂(L t)` and `∂/∂(L x_i)`. -/
theorem inv_smul_continuityResidual {I : Opens ℝ} {Ω : Opens Space3}
    (L : ℝ) (u : ConfigSpace I Ω) :
    L⁻¹ • continuityResidual u =
      scaledDtDeriv L (barrhoField u) +
        ∑ i : Fin 3, scaledDxDeriv L i (barrhoField u * tiluField i u) := by
  simp [continuityResidual_def, smul_add, Finset.smul_sum]

/-- The scaled momentum residual `L⁻¹ • R_{1,i}[u]` equals the momentum operator written in the
dilated-coordinate derivatives `∂/∂(L t)` and `∂/∂(L x_j)`. -/
theorem inv_smul_momentumResidual {I : Opens ℝ} {Ω : Opens Space3}
    (L : ℝ) (i : Fin 3) (u : ConfigSpace I Ω) :
    L⁻¹ • momentumResidual i u =
      scaledDtDeriv L (barrhoField u * tiluField i u) +
        ∑ j : Fin 3, scaledDxDeriv L j
          (barrhoField u * tiluField i u * tiluField j u +
            (if i = j then barpField u else 0) - bartauField i j u) +
        ∑ j : Fin 3, scaledDxDeriv L j (tauSgsField i j u) := by
  rw [momentumResidual_def]
  simp only [scaledDtDeriv_apply, scaledDxDeriv_apply, map_add, map_sub, smul_add, smul_sub,
    Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The scaled energy derivative residual `L⁻¹ • D_energy[u]` equals the energy flux-divergence
operator written in the dilated-coordinate derivatives `∂/∂(L t)` and `∂/∂(L x_i)`. -/
theorem inv_smul_energyDerivResidual {I : Opens ℝ} {Ω : Opens Space3}
    (L : ℝ) (u : ConfigSpace I Ω) :
    L⁻¹ • energyDerivResidual u =
      scaledDtDeriv L (barrhoField u * barEField u) +
        ∑ i : Fin 3, scaledDxDeriv L i
          ((barrhoField u * barEField u + barpField u) * tiluField i u +
            barqField i u - ∑ j : Fin 3, tiluField j u * bartauField i j u) +
        ∑ i : Fin 3, scaledDxDeriv L i (hSgsField i u) +
        ∑ i : Fin 3, ∑ j : Fin 3, scaledDxDeriv L i (sigmaSgsField i j u) := by
  rw [energyDerivResidual_def]
  simp only [scaledDtDeriv_apply, scaledDxDeriv_apply, map_add, map_sub, map_sum, smul_add,
    smul_sub, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Five-component PDE residual operator `𝒫_L` written with dilated-coordinate derivatives
`∂/∂(L t)` and `∂/∂(L x_i)` and unscaled source `+ Q̇ω`. -/
def scaledLesResidualMap {I : Opens ℝ} {Ω : Opens Space3} (L : ℝ) (u : ConfigSpace I Ω) :
    SmoothMap (spacetimeDomain I Ω) (EuclideanSpace ℝ (Fin 5)) :=
  packFiveResiduals ![L⁻¹ • continuityResidual u, L⁻¹ • momentumResidual 0 u,
    L⁻¹ • momentumResidual 1 u, L⁻¹ • momentumResidual 2 u,
    L⁻¹ • energyDerivResidual u + qDotField u]

theorem scaledLesResidualMap_def {I : Opens ℝ} {Ω : Opens Space3} (L : ℝ)
    (u : ConfigSpace I Ω) :
    scaledLesResidualMap L u =
      packFiveResiduals ![L⁻¹ • continuityResidual u, L⁻¹ • momentumResidual 0 u,
        L⁻¹ • momentumResidual 1 u, L⁻¹ • momentumResidual 2 u,
        L⁻¹ • energyDerivResidual u + qDotField u] :=
  rfl

@[simp]
theorem scaledLesResidualMap_apply_zero {I : Opens ℝ} {Ω : Opens Space3}
    (L : ℝ) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    scaledLesResidualMap L u p 0 = L⁻¹ * continuityResidual u p :=
  packFiveResiduals_apply _ p 0

@[simp]
theorem scaledLesResidualMap_apply_one {I : Opens ℝ} {Ω : Opens Space3}
    (L : ℝ) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    scaledLesResidualMap L u p 1 = L⁻¹ * momentumResidual 0 u p :=
  packFiveResiduals_apply _ p 1

@[simp]
theorem scaledLesResidualMap_apply_two {I : Opens ℝ} {Ω : Opens Space3}
    (L : ℝ) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    scaledLesResidualMap L u p 2 = L⁻¹ * momentumResidual 1 u p :=
  packFiveResiduals_apply _ p 2

@[simp]
theorem scaledLesResidualMap_apply_three {I : Opens ℝ} {Ω : Opens Space3}
    (L : ℝ) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    scaledLesResidualMap L u p 3 = L⁻¹ * momentumResidual 2 u p :=
  packFiveResiduals_apply _ p 3

@[simp]
theorem scaledLesResidualMap_apply_four {I : Opens ℝ} {Ω : Opens Space3}
    (L : ℝ) (u : ConfigSpace I Ω) (p : spacetimeDomain I Ω) :
    scaledLesResidualMap L u p 4 = L⁻¹ * energyDerivResidual u p + qDotField u p :=
  packFiveResiduals_apply _ p 4

/-- Characterization of `scaledLesResidualMap L u = 0` by vanishing of all five dilated-coordinate
component equations. -/
theorem scaledLesResidualMap_eq_zero_iff {I : Opens ℝ} {Ω : Opens Space3}
    (L : ℝ) (u : ConfigSpace I Ω) :
    scaledLesResidualMap L u = 0 ↔
      L⁻¹ • continuityResidual u = 0 ∧
        (∀ i : Fin 3, L⁻¹ • momentumResidual i u = 0) ∧
        L⁻¹ • energyDerivResidual u + qDotField u = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · ext p
      simpa [smul_apply] using congrArg (fun F ↦ F p 0) h
    · ext p
      fin_cases i
      · simpa [smul_apply] using congrArg (fun F ↦ F p 1) h
      · simpa [smul_apply] using congrArg (fun F ↦ F p 2) h
      · simpa [smul_apply] using congrArg (fun F ↦ F p 3) h
    · ext p
      simpa [add_apply, smul_apply] using congrArg (fun F ↦ F p 4) h
  · rintro ⟨hc, hm, he⟩
    ext p k
    fin_cases k
    · simpa [smul_apply] using congrArg (fun f ↦ f p) hc
    · simpa [smul_apply] using congrArg (fun f ↦ f p) (hm 0)
    · simpa [smul_apply] using congrArg (fun f ↦ f p) (hm 1)
    · simpa [smul_apply] using congrArg (fun f ↦ f p) (hm 2)
    · simpa [add_apply, smul_apply] using congrArg (fun f ↦ f p) he

/-- Solution set `𝒮_L = {u ∈ 𝒞_{I × Ω} | 𝒫_L(u) = 0}` of the `(Lt, Lx_i)` PDE system. -/
def scaledLesSolutionSet (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) : Set (ConfigSpace I Ω) :=
  {u : ConfigSpace I Ω | scaledLesResidualMap L u = 0}

@[simp]
theorem mem_scaledLesSolutionSet {I : Opens ℝ} {Ω : Opens Space3} {L : ℝ}
    {u : ConfigSpace I Ω} :
    u ∈ scaledLesSolutionSet I Ω L ↔ scaledLesResidualMap L u = 0 :=
  Iff.rfl

@[simp]
theorem scaledLesResidualMap_one {I : Opens ℝ} {Ω : Opens Space3} (u : ConfigSpace I Ω) :
    scaledLesResidualMap 1 u = lesResidualMap u := by
  ext p k
  fin_cases k <;> simp [energyResidual_def]

theorem scaledLesResidualMap_one_eq {I : Opens ℝ} {Ω : Opens Space3} :
    (@scaledLesResidualMap I Ω 1) = lesResidualMap :=
  funext scaledLesResidualMap_one

@[simp]
theorem scaledLesSolutionSet_one (I : Opens ℝ) (Ω : Opens Space3) :
    scaledLesSolutionSet I Ω 1 = lesSolutionSet I Ω := by
  ext u
  simp

/-- **Exact pullback identity for the dilated-coordinate residual operator**:
`𝒫_L(Φ_L(u)) = ϕ_L^*(𝒫_1(u))` for every `L > 0` and `u ∈ 𝒞_{(LI) × (LΩ)}` (including arbitrary
nonzero source `Q̇ω`). -/
theorem scaledLesResidualMap_pullback (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) (hL : 0 < L)
    (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    scaledLesResidualMap L (configPullback I Ω L hL u) =
      pullbackField I Ω L hL (lesResidualMap u) := by
  ext p k
  fin_cases k
  · simp [continuityResidual_pullback, pullbackField_apply', inv_mul_cancel_left₀ hL.ne']
  · simp [momentumResidual_pullback, pullbackField_apply', inv_mul_cancel_left₀ hL.ne']
  · simp [momentumResidual_pullback, pullbackField_apply', inv_mul_cancel_left₀ hL.ne']
  · simp [momentumResidual_pullback, pullbackField_apply', inv_mul_cancel_left₀ hL.ne']
  · have hq : qDotField (configPullback I Ω L hL u) =
        pullbackField I Ω L hL (qDotField u) :=
      pullbackField_postcompSmoothCLM' I Ω L hL qDotFiber u
    simp [energyDerivResidual_pullback, hq, energyResidual_def, pullbackField_apply',
      inv_mul_cancel_left₀ hL.ne']

/-- **Exact solution-set equivalence between the `(Lt, Lx_i)` system and the `L = 1` system**:
`𝒫_L(Φ_L(u)) = 0 ↔ 𝒫(u) = 0` for every `L > 0`. -/
theorem scaledLesResidualMap_pullback_eq_zero_iff (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ)
    (hL : 0 < L) (u : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    scaledLesResidualMap L (configPullback I Ω L hL u) = 0 ↔ lesResidualMap u = 0 := by
  rw [scaledLesResidualMap_pullback, pullbackField_eq_zero_iff']

/-! ### Remark 1.9 & Theorem 5.1(vi): Bastiani Smoothness, Closedness, and Linearization -/

private theorem contDiffBastianiSmoothOn_sum {α G ι : Type*}
    [AddCommGroup α] [Module ℝ α] [TopologicalSpace α] [ContinuousAdd α] [ContinuousSMul ℝ α]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G] [ContinuousAdd G]
    (s : Finset ι) {f : ι → α → G} {U : Set α} (hU : IsOpen U)
    (hf : ∀ i ∈ s, ContDiffBastianiSmoothOn (f i) U) :
    ContDiffBastianiSmoothOn (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using contDiffBastianiSmoothOn_const (0 : G) U
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hU

/-- Assembling five Bastiani smooth scalar-field maps via `packFiveResiduals` yields a Bastiani
smooth `ℝ⁵`-valued field map. -/
theorem contDiffBastianiSmoothOn_packFiveResiduals {α : Type*}
    [AddCommGroup α] [Module ℝ α] [TopologicalSpace α] [ContinuousAdd α] [ContinuousSMul ℝ α]
    {U : Opens Spacetime} {r : α → Fin 5 → SmoothMap U ℝ} {V : Set α} (hV : IsOpen V)
    (hr : ∀ k : Fin 5, ContDiffBastianiSmoothOn (fun x ↦ r x k) V) :
    ContDiffBastianiSmoothOn (fun x ↦ packFiveResiduals (r x)) V := by
  have hsum : ContDiffBastianiSmoothOn
      (fun x ↦ ∑ k : Fin 5,
        postcompSmoothCLM
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k (1 : ℝ))) (r x k)) V :=
    contDiffBastianiSmoothOn_sum Finset.univ hV fun k _ ↦
      (hr k).clm_comp hV
        (postcompSmoothCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k 1)))
  exact hsum.congr hV fun x _ ↦ packFiveResiduals_eq_sum (r x)

/-- The continuity residual operator `continuityResidual` is Bastiani `C^∞` on `ConfigSpace I Ω`. -/
theorem contDiffBastianiSmoothOn_continuityResidual (I : Opens ℝ) (Ω : Opens Space3) :
    ContDiffBastianiSmoothOn (@continuityResidual I Ω) Set.univ := by
  have hrho := (@barrhoField I Ω).contDiffBastianiSmoothOn Set.univ
  have hvel : ∀ i : Fin 3, ContDiffBastianiSmoothOn (@tiluField I Ω i) Set.univ :=
    fun i ↦ (@tiluField I Ω i).contDiffBastianiSmoothOn Set.univ
  have hdt := hrho.clm_comp isOpen_univ dtDeriv
  have hdx := contDiffBastianiSmoothOn_sum Finset.univ isOpen_univ fun i _ ↦
    (smoothMap_mul_contDiffBastianiSmoothOn hrho (hvel i) isOpen_univ).clm_comp
      isOpen_univ (dxDeriv i)
  exact hdt.add hdx isOpen_univ

/-- Each momentum residual operator `momentumResidual i` is Bastiani `C^∞` on `ConfigSpace I Ω`. -/
theorem contDiffBastianiSmoothOn_momentumResidual (I : Opens ℝ) (Ω : Opens Space3) (i : Fin 3) :
    ContDiffBastianiSmoothOn (@momentumResidual I Ω i) Set.univ := by
  have hrho := (@barrhoField I Ω).contDiffBastianiSmoothOn Set.univ
  have hvel : ∀ j : Fin 3, ContDiffBastianiSmoothOn (@tiluField I Ω j) Set.univ :=
    fun j ↦ (@tiluField I Ω j).contDiffBastianiSmoothOn Set.univ
  have hp := (@barpField I Ω).contDiffBastianiSmoothOn Set.univ
  have htau : ∀ j : Fin 3, ContDiffBastianiSmoothOn (@bartauField I Ω i j) Set.univ :=
    fun j ↦ (@bartauField I Ω i j).contDiffBastianiSmoothOn Set.univ
  have hsgs : ∀ j : Fin 3, ContDiffBastianiSmoothOn (@tauSgsField I Ω i j) Set.univ :=
    fun j ↦ (@tauSgsField I Ω i j).contDiffBastianiSmoothOn Set.univ
  have hdt := (smoothMap_mul_contDiffBastianiSmoothOn hrho (hvel i) isOpen_univ).clm_comp
    isOpen_univ dtDeriv
  have hflux := contDiffBastianiSmoothOn_sum Finset.univ isOpen_univ fun j _ ↦ by
    have hconv := smoothMap_mul_contDiffBastianiSmoothOn
      (smoothMap_mul_contDiffBastianiSmoothOn hrho (hvel i) isOpen_univ) (hvel j) isOpen_univ
    have hpress : ContDiffBastianiSmoothOn
        (fun u : ConfigSpace I Ω ↦ if i = j then barpField u else 0) Set.univ := by
      split_ifs
      · exact hp
      · exact contDiffBastianiSmoothOn_const 0 Set.univ
    exact ((hconv.add hpress isOpen_univ).sub (htau j) isOpen_univ).clm_comp
      isOpen_univ (dxDeriv j)
  have hdiv_sgs := contDiffBastianiSmoothOn_sum Finset.univ isOpen_univ fun j _ ↦
    (hsgs j).clm_comp isOpen_univ (dxDeriv j)
  exact (hdt.add hflux isOpen_univ).add hdiv_sgs isOpen_univ

/-- The derivative part `energyDerivResidual` of the energy operator is Bastiani `C^∞` on
`ConfigSpace I Ω`. -/
theorem contDiffBastianiSmoothOn_energyDerivResidual (I : Opens ℝ) (Ω : Opens Space3) :
    ContDiffBastianiSmoothOn (@energyDerivResidual I Ω) Set.univ := by
  have hrho := (@barrhoField I Ω).contDiffBastianiSmoothOn Set.univ
  have hE := (@barEField I Ω).contDiffBastianiSmoothOn Set.univ
  have hp := (@barpField I Ω).contDiffBastianiSmoothOn Set.univ
  have hvel : ∀ i : Fin 3, ContDiffBastianiSmoothOn (@tiluField I Ω i) Set.univ :=
    fun i ↦ (@tiluField I Ω i).contDiffBastianiSmoothOn Set.univ
  have hq : ∀ i : Fin 3, ContDiffBastianiSmoothOn (@barqField I Ω i) Set.univ :=
    fun i ↦ (@barqField I Ω i).contDiffBastianiSmoothOn Set.univ
  have htau : ∀ i j : Fin 3, ContDiffBastianiSmoothOn (@bartauField I Ω i j) Set.univ :=
    fun i j ↦ (@bartauField I Ω i j).contDiffBastianiSmoothOn Set.univ
  have hh : ∀ i : Fin 3, ContDiffBastianiSmoothOn (@hSgsField I Ω i) Set.univ :=
    fun i ↦ (@hSgsField I Ω i).contDiffBastianiSmoothOn Set.univ
  have hsig : ∀ i j : Fin 3, ContDiffBastianiSmoothOn (@sigmaSgsField I Ω i j) Set.univ :=
    fun i j ↦ (@sigmaSgsField I Ω i j).contDiffBastianiSmoothOn Set.univ
  have hrhoE := smoothMap_mul_contDiffBastianiSmoothOn hrho hE isOpen_univ
  have hdt := hrhoE.clm_comp isOpen_univ dtDeriv
  have hflux := contDiffBastianiSmoothOn_sum Finset.univ isOpen_univ fun i _ ↦ by
    have hconv := smoothMap_mul_contDiffBastianiSmoothOn (hrhoE.add hp isOpen_univ)
      (hvel i) isOpen_univ
    have hwork := contDiffBastianiSmoothOn_sum Finset.univ isOpen_univ fun j _ ↦
      smoothMap_mul_contDiffBastianiSmoothOn (hvel j) (htau i j) isOpen_univ
    exact ((hconv.add (hq i) isOpen_univ).sub hwork isOpen_univ).clm_comp isOpen_univ (dxDeriv i)
  have hh_div := contDiffBastianiSmoothOn_sum Finset.univ isOpen_univ fun i _ ↦
    (hh i).clm_comp isOpen_univ (dxDeriv i)
  have hsig_div := contDiffBastianiSmoothOn_sum Finset.univ isOpen_univ fun i _ ↦
    contDiffBastianiSmoothOn_sum Finset.univ isOpen_univ fun j _ ↦
      (hsig i j).clm_comp isOpen_univ (dxDeriv i)
  exact ((hdt.add hflux isOpen_univ).add hh_div isOpen_univ).add hsig_div isOpen_univ

/-- The full energy residual operator `energyResidual` is Bastiani `C^∞` on `ConfigSpace I Ω`. -/
theorem contDiffBastianiSmoothOn_energyResidual (I : Opens ℝ) (Ω : Opens Space3) :
    ContDiffBastianiSmoothOn (@energyResidual I Ω) Set.univ :=
  (contDiffBastianiSmoothOn_energyDerivResidual I Ω).add
    ((@qDotField I Ω).contDiffBastianiSmoothOn Set.univ) isOpen_univ

/-- The 5-component Favre-filtered compressible Navier--Stokes residual map `lesResidualMap` is
Bastiani `C^∞` on `ConfigSpace I Ω`. -/
theorem contDiffBastianiSmoothOn_lesResidualMap (I : Opens ℝ) (Ω : Opens Space3) :
    ContDiffBastianiSmoothOn (@lesResidualMap I Ω) Set.univ := by
  refine contDiffBastianiSmoothOn_packFiveResiduals isOpen_univ fun k ↦ ?_
  fin_cases k
  · exact contDiffBastianiSmoothOn_continuityResidual I Ω
  · exact contDiffBastianiSmoothOn_momentumResidual I Ω 0
  · exact contDiffBastianiSmoothOn_momentumResidual I Ω 1
  · exact contDiffBastianiSmoothOn_momentumResidual I Ω 2
  · exact contDiffBastianiSmoothOn_energyResidual I Ω

/-- `lesResidualMap` is a Bastiani smooth map between Fréchet manifolds. -/
theorem isBastianiSmoothMap_lesResidualMap (I : Opens ℝ) (Ω : Opens Space3) :
    IsBastianiSmoothMap (@lesResidualMap I Ω) :=
  (isBastianiSmoothMap_iff_contDiffBastianiSmoothOn _).mpr
    (contDiffBastianiSmoothOn_lesResidualMap I Ω)

/-- Continuity of `lesResidualMap` in the Fréchet `C^∞` topology. -/
theorem continuous_lesResidualMap (I : Opens ℝ) (Ω : Opens Space3) :
    Continuous (@lesResidualMap I Ω) :=
  continuousOn_univ.mp
    ((contDiffBastianiSmoothOn_lesResidualMap I Ω).continuousOn isOpen_univ)

/-- The solution set `lesSolutionSet I Ω` is closed in `ConfigSpace I Ω`. -/
theorem isClosed_lesSolutionSet (I : Opens ℝ) (Ω : Opens Space3) :
    IsClosed (lesSolutionSet I Ω) :=
  isClosed_singleton.preimage (continuous_lesResidualMap I Ω)

/-- The dilated-coordinate residual map `scaledLesResidualMap L` is Bastiani `C^∞` on
`ConfigSpace I Ω`. -/
theorem contDiffBastianiSmoothOn_scaledLesResidualMap (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) :
    ContDiffBastianiSmoothOn (@scaledLesResidualMap I Ω L) Set.univ := by
  refine contDiffBastianiSmoothOn_packFiveResiduals isOpen_univ fun k ↦ ?_
  fin_cases k
  · exact (contDiffBastianiSmoothOn_continuityResidual I Ω).const_smul isOpen_univ L⁻¹
  · exact (contDiffBastianiSmoothOn_momentumResidual I Ω 0).const_smul isOpen_univ L⁻¹
  · exact (contDiffBastianiSmoothOn_momentumResidual I Ω 1).const_smul isOpen_univ L⁻¹
  · exact (contDiffBastianiSmoothOn_momentumResidual I Ω 2).const_smul isOpen_univ L⁻¹
  · exact ((contDiffBastianiSmoothOn_energyDerivResidual I Ω).const_smul isOpen_univ L⁻¹).add
      ((@qDotField I Ω).contDiffBastianiSmoothOn Set.univ) isOpen_univ

/-- `scaledLesResidualMap L` is a Bastiani smooth map between Fréchet manifolds. -/
theorem isBastianiSmoothMap_scaledLesResidualMap (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) :
    IsBastianiSmoothMap (@scaledLesResidualMap I Ω L) :=
  (isBastianiSmoothMap_iff_contDiffBastianiSmoothOn _).mpr
    (contDiffBastianiSmoothOn_scaledLesResidualMap I Ω L)

/-- Continuity of `scaledLesResidualMap L` in the Fréchet `C^∞` topology. -/
theorem continuous_scaledLesResidualMap (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) :
    Continuous (@scaledLesResidualMap I Ω L) :=
  continuousOn_univ.mp
    ((contDiffBastianiSmoothOn_scaledLesResidualMap I Ω L).continuousOn isOpen_univ)

/-- The dilated-coordinate solution set `scaledLesSolutionSet I Ω L` is closed in
`ConfigSpace I Ω`. -/
theorem isClosed_scaledLesSolutionSet (I : Opens ℝ) (Ω : Opens Space3) (L : ℝ) :
    IsClosed (scaledLesSolutionSet I Ω L) :=
  isClosed_singleton.preimage (continuous_scaledLesResidualMap I Ω L)

/-- The augmented residual map `augmentedResidualMap` is Bastiani `C^∞` on
`AugmentedConfigSpace I Ω`. -/
theorem contDiffBastianiSmoothOn_augmentedResidualMap (I : Opens ℝ) (Ω : Opens Space3) :
    ContDiffBastianiSmoothOn (@augmentedResidualMap I Ω) Set.univ := by
  let fstCLM := ContinuousLinearMap.fst ℝ (ConfigSpace I Ω) (SmoothMap (spacetimeDomain I Ω) ℝ)
  let sndCLM := ContinuousLinearMap.snd ℝ (ConfigSpace I Ω) (SmoothMap (spacetimeDomain I Ω) ℝ)
  refine contDiffBastianiSmoothOn_packFiveResiduals isOpen_univ fun k ↦ ?_
  fin_cases k
  · exact (contDiffBastianiSmoothOn_continuityResidual I Ω).comp_clm_right isOpen_univ fstCLM
  · exact (contDiffBastianiSmoothOn_momentumResidual I Ω 0).comp_clm_right isOpen_univ fstCLM
  · exact (contDiffBastianiSmoothOn_momentumResidual I Ω 1).comp_clm_right isOpen_univ fstCLM
  · exact (contDiffBastianiSmoothOn_momentumResidual I Ω 2).comp_clm_right isOpen_univ fstCLM
  · exact ((contDiffBastianiSmoothOn_energyDerivResidual I Ω).comp_clm_right isOpen_univ fstCLM).add
      (sndCLM.contDiffBastianiSmoothOn Set.univ) isOpen_univ

/-- `augmentedResidualMap` is a Bastiani smooth map between Fréchet manifolds. -/
theorem isBastianiSmoothMap_augmentedResidualMap (I : Opens ℝ) (Ω : Opens Space3) :
    let _ : IsFrechetSpace ℝ (AugmentedConfigSpace I Ω) := IsFrechetSpace.prod
    IsBastianiSmoothMap (@augmentedResidualMap I Ω) := by
  let _ : IsFrechetSpace ℝ (AugmentedConfigSpace I Ω) := IsFrechetSpace.prod
  exact (isBastianiSmoothMap_iff_contDiffBastianiSmoothOn _).mpr
    (contDiffBastianiSmoothOn_augmentedResidualMap I Ω)

/-- Continuity of `augmentedResidualMap` on `AugmentedConfigSpace I Ω`. -/
theorem continuous_augmentedResidualMap (I : Opens ℝ) (Ω : Opens Space3) :
    Continuous (@augmentedResidualMap I Ω) :=
  continuousOn_univ.mp
    ((contDiffBastianiSmoothOn_augmentedResidualMap I Ω).continuousOn isOpen_univ)

/-- The augmented solution set `augmentedSolutionSet I Ω` is closed in
`AugmentedConfigSpace I Ω`. -/
theorem isClosed_augmentedSolutionSet (I : Opens ℝ) (Ω : Opens Space3) :
    IsClosed (augmentedSolutionSet I Ω) :=
  isClosed_singleton.preimage (continuous_augmentedResidualMap I Ω)

/-- **Linearization of `scaledLesResidualMap L` commutes with dilation pullback `Φ_L`**:
`D(𝒫_L)(Φ_L u)[Φ_L δu] = ϕ_L^*(D𝒫(u)[δu])` for every `L > 0`. -/
theorem directionalDeriv_scaledLesResidualMap_pullback (I : Opens ℝ) (Ω : Opens Space3)
    (L : ℝ) (hL : 0 < L)
    (u δu : ConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    directionalDeriv (scaledLesResidualMap L)
      (configPullback I Ω L hL u) (configPullback I Ω L hL δu) =
      pullbackField I Ω L hL (directionalDeriv lesResidualMap u δu) := by
  have hd : HasDirectionalDerivAt lesResidualMap (directionalDeriv lesResidualMap u δu)
      ((configPullback I Ω L hL).symm (configPullback I Ω L hL u))
      ((configPullback I Ω L hL).symm (configPullback I Ω L hL δu)) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact (contDiffBastianiSmoothOn_lesResidualMap (dilatedTime I L) (dilatedSpace Ω L) 1)
      |>.hasDirectionalDerivAt (mem_univ u) δu
  have hcomp : HasDirectionalDerivAt
      (fun z ↦ pullbackField I Ω L hL (lesResidualMap ((configPullback I Ω L hL).symm z)))
      (pullbackField I Ω L hL (directionalDeriv lesResidualMap u δu))
      (configPullback I Ω L hL u) (configPullback I Ω L hL δu) :=
    (hd.comp_clm_right (configPullback I Ω L hL).symm.toContinuousLinearMap).clm_comp
      (pullbackField I Ω L hL).toContinuousLinearMap
  have hfun : (fun z ↦
      pullbackField I Ω L hL (lesResidualMap ((configPullback I Ω L hL).symm z))) =
      scaledLesResidualMap (I := I) (Ω := Ω) L := by
    funext z
    rw [← scaledLesResidualMap_pullback I Ω L hL ((configPullback I Ω L hL).symm z),
      ContinuousLinearEquiv.apply_symm_apply]
  rw [← hfun]
  exact hcomp.directionalDeriv_eq

/-- **Linearization of `augmentedResidualMap` commutes with `Φ̃_L` up to the Jacobian factor `L`**:
`D𝒫̃(Φ̃_L w)[Φ̃_L δw] = L • ϕ_L^*(D𝒫̃(w)[δw])` for every `L > 0`. -/
theorem directionalDeriv_augmentedResidualMap_pullback (I : Opens ℝ) (Ω : Opens Space3)
    (L : ℝ) (hL : 0 < L)
    (w δw : AugmentedConfigSpace (dilatedTime I L) (dilatedSpace Ω L)) :
    directionalDeriv augmentedResidualMap
      (augmentedPullback I Ω L hL w) (augmentedPullback I Ω L hL δw) =
      L • pullbackField I Ω L hL (directionalDeriv augmentedResidualMap w δw) := by
  have hd : HasDirectionalDerivAt augmentedResidualMap
      (directionalDeriv augmentedResidualMap w δw)
      ((augmentedPullback I Ω L hL).symm (augmentedPullback I Ω L hL w))
      ((augmentedPullback I Ω L hL).symm (augmentedPullback I Ω L hL δw)) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    exact (contDiffBastianiSmoothOn_augmentedResidualMap (dilatedTime I L) (dilatedSpace Ω L) 1)
      |>.hasDirectionalDerivAt (mem_univ w) δw
  have hcomp : HasDirectionalDerivAt
      (fun z ↦ L • pullbackField I Ω L hL
        (augmentedResidualMap ((augmentedPullback I Ω L hL).symm z)))
      (L • pullbackField I Ω L hL (directionalDeriv augmentedResidualMap w δw))
      (augmentedPullback I Ω L hL w) (augmentedPullback I Ω L hL δw) :=
    ((hd.comp_clm_right (augmentedPullback I Ω L hL).symm.toContinuousLinearMap).clm_comp
      (pullbackField I Ω L hL).toContinuousLinearMap).smul L
  have hfun : (fun z ↦ L • pullbackField I Ω L hL
      (augmentedResidualMap ((augmentedPullback I Ω L hL).symm z))) =
      augmentedResidualMap (I := I) (Ω := Ω) := by
    funext z
    rw [← augmentedResidualMap_pullback I Ω L hL ((augmentedPullback I Ω L hL).symm z),
      ContinuousLinearEquiv.apply_symm_apply]
  rw [← hfun]
  exact hcomp.directionalDeriv_eq

end Papers.arxiv_2609_11566

end
