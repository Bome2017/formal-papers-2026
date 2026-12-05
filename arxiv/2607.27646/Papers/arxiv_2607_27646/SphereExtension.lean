/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-Ruei Lin, "Metric Rigidity in Anchored
   Sobolev Spaces on Intervals", arXiv:2607.27646v1, https://arxiv.org/abs/2607.27646. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.27646/README.md.
-/

public import PaperLib.Analysis.Normed.PositiveSphere.LpIsometryExtension
public import PaperLib.Analysis.Normed.PositiveSphere.LpNormAdditive
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2607_27646.CauchyRepresentation
public import Papers.arxiv_2607_27646.Rigidity

import Mathlib.Tactic.TFAE

/-!
# Positive-Sphere Isometric Extension and Differentiability-Order Rigidity

This module establishes the positive-sphere extension theorems and full order-geometric rigidity
equivalences for complex anchored Sobolev spaces $W^{k,p}(\Omega)$ on bounded open intervals
(`1 ≤ p ≤ ∞`) under standard Lean axioms:

1. **Positive-sphere $L^p$ and $L^\infty$ extension**: every surjective isometry between positive
   unit spheres of complex $L^p$ spaces (`1 ≤ p ≤ ∞`) over arbitrary measure spaces extends
   uniquely to a complex-linear isometric order isomorphism, and for $p = \infty$ this extension
   is a unique $C^*$-algebra $*$-isomorphism.
2. **Positive-sphere Tingley extension and Taylor--Cauchy representation on $W^{k,p}(\Omega)$**:
   every surjective isometry $\Delta : S(W^{k,p}(\Omega_1))^+ \to S(W^{k,p}(\Omega_2))^+$ extends
   uniquely to a complex-linear isometric order isomorphism $\widetilde{\Delta}$, uniquely
   represented by a coordinate permutation $\pi \in \mathfrak{S}_k$ and an interval $L^p$ order
   isomorphism $\Lambda : L^p(\Omega_1) \to L^p(\Omega_2)$ via the single-integral Cauchy
   remainder formula, resolving the positive-sphere Tingley problem affirmatively.
3. **Full differentiability-order rigidity**: equivalence of $k_1 = k_2$ with the existence of
   complex-linear isometric order isomorphisms, surjective positive-sphere isometries, surjective
   positive-sphere phase-isometries (`1 ≤ p ≤ ∞`), and—when `1 < p < ∞`—surjective positive-sphere
   norm-additive maps, together with unique Taylor--Cauchy extensions in all cases and forward
   norm-additive existence across `1 ≤ p ≤ ∞`.
4. **Concrete intended-domain witnesses**: explicit positive and negative witnesses on $(0, 1)$
   and $(1, 3)$ at $p = 2$.

## Main declarations

* `Papers.«arxiv-2607.27646».existsUnique_lp_isometricOrderIso_of_positiveUnitSphere`
* `Papers.«arxiv-2607.27646».existsUnique_linfty_starAlgEquiv_of_positiveUnitSphere`
* `Papers.«arxiv-2607.27646».linfty_orderIso_extension_eq_starAlgEquiv`
* `Papers.«arxiv-2607.27646».anchoredSobolev_orderIso_cauchyRepresentation`
* `Papers.«arxiv-2607.27646».existsUnique_anchoredSobolev_orderIso_of_positiveUnitSphere_isometry`
* `Papers.«arxiv-2607.27646».anchoredSobolev_positiveUnitSphere_isometry_extension_full`
* `Papers.«arxiv-2607.27646».positiveTingleyProblem_anchoredSobolev`
* `Papers.«arxiv-2607.27646».existsUnique_extension_of_surjective_isometry`
* `Papers.«arxiv-2607.27646».existsUnique_extension_of_surjective_phaseIsometry`
* `Papers.«arxiv-2607.27646».existsUnique_extension_of_surjective_isNormAdditiveMap`
* `Papers.«arxiv-2607.27646».anchoredSobolev_rigidity_tfae`
* `Papers.«arxiv-2607.27646».anchoredSobolev_rigidity_tfae_of_lt`
* `Papers.«arxiv-2607.27646».exists_positiveUnitSphereNormAdditive_of_rigidity`
* `Papers.«arxiv-2607.27646».nonempty_positiveUnitSphere_anchoredSobolev_two`
* `Papers.«arxiv-2607.27646».concrete_anchoredSobolev_sphere_extension_witness`
* `Papers.«arxiv-2607.27646».not_exists_positiveUnitSphere_isometry_one_two`

## Source correspondence

* `METRIC_RIGIDITY_IN_ANCHORED_SOBOLEV_SPACES_ON_INTERVALS.tex`
  (`arXiv:2607.27646v1`):
  - `\label{Tingley}` (Problem 1): `positiveTingleyProblem_anchoredSobolev`.
  - `\label{prop:2.3}` (Proposition 2.3):
    `existsUnique_lp_isometricOrderIso_of_positiveUnitSphere`,
    `existsUnique_linfty_starAlgEquiv_of_positiveUnitSphere`,
    `linfty_orderIso_extension_eq_starAlgEquiv`.
  - `\label{thm:2.6}` (Theorem 2.6):
    `existsUnique_anchoredSobolev_orderIso_of_positiveUnitSphere_isometry`,
    `anchoredSobolev_orderIso_cauchyRepresentation`,
    `anchoredSobolev_positiveUnitSphere_isometry_extension_full`.
  - `\label{thm:2.8}` (Theorem 3.1): `anchoredSobolev_rigidity_tfae`,
    `anchoredSobolev_rigidity_tfae_of_lt`, `existsUnique_extension_of_surjective_isometry`,
    `existsUnique_extension_of_surjective_phaseIsometry`,
    `existsUnique_extension_of_surjective_isNormAdditiveMap`.
  - `\label{rmk:2.9}` (Remark 3.2(1) and concluding $p = 2$ separation discussion):
    `exists_positiveUnitSphereNormAdditive_of_rigidity`,
    `not_exists_positiveUnitSphere_isometry_one_two`.
-/

public section

open MeasureTheory Set
open scoped ComplexOrder ENNReal

namespace Papers.arxiv_2607_27646

section LpPositiveSphereExtension

variable {Γ₁ Γ₂ : Type*} [MeasurableSpace Γ₁] [MeasurableSpace Γ₂]
  {ν₁ : Measure Γ₁} {ν₂ : Measure Γ₂}

/-- Every surjective isometry between the positive unit spheres of complex $L^p$ spaces
(`1 ≤ p ≤ ∞`) over arbitrary measure spaces extends uniquely to a complex-linear isometric order
isomorphism on the whole spaces. -/
theorem existsUnique_lp_isometricOrderIso_of_positiveUnitSphere
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Δ : NormedSpace.positiveUnitSphere (Lp ℂ p ν₁) →
      NormedSpace.positiveUnitSphere (Lp ℂ p ν₂)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! Φ : Lp ℂ p ν₁ ≃ₗᵢ[ℂ] Lp ℂ p ν₂,
      NormedSpace.IsComplexLinearIsometricOrderIso Φ ∧
        ∀ u : NormedSpace.positiveUnitSphere (Lp ℂ p ν₁), Φ u.1 = (Δ u).1 :=
  Lp.existsUnique_isComplexLinearIsometricOrderIso_of_positiveUnitSphere hsurj hiso

/-- Every surjective isometry between the positive unit spheres of complex $L^\infty$ spaces over
arbitrary measure spaces extends uniquely to a $\mathbb{C}$-algebra $*$-isomorphism
`Lp ℂ ∞ ν₁ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν₂`. -/
theorem existsUnique_linfty_starAlgEquiv_of_positiveUnitSphere
    {Δ : NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν₁) →
      NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν₂)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! e : Lp ℂ ∞ ν₁ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν₂,
      ∀ u : NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν₁), e u.1 = (Δ u).1 :=
  Lp.existsUnique_starAlgEquiv_of_positiveUnitSphere hsurj hiso

/-- Any complex-linear isometric extension and any $*$-isomorphism extension of the same map on
`NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν₁)` coincide everywhere on `Lp ℂ ∞ ν₁`. -/
theorem linfty_orderIso_extension_eq_starAlgEquiv
    {Δ : NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν₁) →
      NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν₂)}
    {Φ : Lp ℂ ∞ ν₁ ≃ₗᵢ[ℂ] Lp ℂ ∞ ν₂} {e : Lp ℂ ∞ ν₁ ≃⋆ₐ[ℂ] Lp ℂ ∞ ν₂}
    (hΦ : ∀ u : NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν₁), Φ u.1 = (Δ u).1)
    (he : ∀ u : NormedSpace.positiveUnitSphere (Lp ℂ ∞ ν₁), e u.1 = (Δ u).1) :
    Φ = Lp.linearIsometryEquivOfStarAlgEquiv e ∧ ∀ f : Lp ℂ ∞ ν₁, Φ f = e f := by
  have hlin : Φ.toLinearIsometry.toLinearMap =
      (Lp.linearIsometryEquivOfStarAlgEquiv e).toLinearIsometry.toLinearMap :=
    Lp.eq_of_eqOn_positiveUnitSphere _ _ fun u hu ↦
      (hΦ ⟨u, hu⟩).trans (he ⟨u, hu⟩).symm
  have heq : Φ = Lp.linearIsometryEquivOfStarAlgEquiv e :=
    LinearIsometryEquiv.ext fun f ↦ LinearMap.congr_fun hlin f
  exact ⟨heq, fun f ↦ by rw [heq, Lp.linearIsometryEquivOfStarAlgEquiv_apply]⟩

end LpPositiveSphereExtension

section SameOrderPositiveSphereExtension

variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
  {hab₁ : a₁ < b₁} {hab₂ : a₂ < b₂} {hx₁ : x₁ ∈ Set.Ioo a₁ b₁} {hx₂ : x₂ ∈ Set.Ioo a₂ b₂}

private lemma derivAt_symm_atomCoord (i r : Fin k) :
    ((anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁).symm (atomCoord k a₁ b₁ p i)).derivAt r =
      if r = i then 1 else 0 := by
  let J₁ := anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁
  rw [← toLpLinear_apply_inl k hab₁ hx₁ (J₁.symm (atomCoord k a₁ b₁ p i)) r,
    ← anchoredSobolevToLpEquiv_apply, J₁.apply_symm_apply, atomCoord_apply_inl]

private lemma topDeriv_symm_contCoord
    (g : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ))) :
    ((anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁).symm
      (contCoord k a₁ b₁ p g)).topDeriv = g := by
  let J₁ := anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁
  let f : AnchoredSobolev k p hab₁ hx₁ := J₁.symm (contCoord k a₁ b₁ p g)
  have hf_pts : ∀ j : Fin k, f.derivAt j = 0 := fun j ↦ by
    rw [← toLpLinear_apply_inl k hab₁ hx₁ f j, ← anchoredSobolevToLpEquiv_apply,
      J₁.apply_symm_apply, contCoord_apply_inl]
  have hcont : contCoord k a₁ b₁ p f.topDeriv = contCoord k a₁ b₁ p g := by
    have hJf : J₁ f = contCoord k a₁ b₁ p g := J₁.apply_symm_apply _
    rw [anchoredSobolevToLpEquiv_apply, toLpLinear_apply] at hJf
    have hsum : ∑ j : Fin k, f.derivAt j • atomCoord k a₁ b₁ p j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hf_pts j, zero_smul]
    rwa [hsum, zero_add] at hJf
  exact (contCoord k a₁ b₁ p).injective hcont

private lemma unique_perm_of_derivAt_eq
    {Δ_ext : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂}
    {π₁ π₂ : Equiv.Perm (Fin k)}
    (hπ₁ : ∀ (f : AnchoredSobolev k p hab₁ hx₁) (j : Fin k),
      (Δ_ext f).derivAt j = f.derivAt (π₁ j))
    (hπ₂ : ∀ (f : AnchoredSobolev k p hab₁ hx₁) (j : Fin k),
      (Δ_ext f).derivAt j = f.derivAt (π₂ j)) :
    π₁ = π₂ := by
  refine Equiv.ext fun j ↦ ?_
  let f := (anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁).symm (atomCoord k a₁ b₁ p (π₁ j))
  have heq : f.derivAt (π₁ j) = f.derivAt (π₂ j) := (hπ₁ f j).symm.trans (hπ₂ f j)
  rw [derivAt_symm_atomCoord (hab₁ := hab₁) (hx₁ := hx₁) (π₁ j) (π₁ j),
    derivAt_symm_atomCoord (hab₁ := hab₁) (hx₁ := hx₁) (π₁ j) (π₂ j)] at heq
  simp only [↓reduceIte] at heq
  by_contra hne
  have hne' : π₂ j ≠ π₁ j := Ne.symm hne
  simp only [hne', ↓reduceIte, one_ne_zero] at heq

private lemma unique_topDerivMap_of_topDeriv_eq
    {Δ_ext : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂}
    {Λ₁ Λ₂ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ))}
    (hΛ₁ : ∀ f : AnchoredSobolev k p hab₁ hx₁, (Δ_ext f).topDeriv = Λ₁ f.topDeriv)
    (hΛ₂ : ∀ f : AnchoredSobolev k p hab₁ hx₁, (Δ_ext f).topDeriv = Λ₂ f.topDeriv) :
    Λ₁ = Λ₂ := by
  refine LinearIsometryEquiv.ext fun g ↦ ?_
  let f := (anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁).symm (contCoord k a₁ b₁ p g)
  have htop : f.topDeriv = g := topDeriv_symm_contCoord (hab₁ := hab₁) (hx₁ := hx₁) g
  calc Λ₁ g = Λ₁ f.topDeriv := by rw [htop]
    _ = (Δ_ext f).topDeriv := (hΛ₁ f).symm
    _ = Λ₂ f.topDeriv := hΛ₂ f
    _ = Λ₂ g := by rw [htop]

/-- Every complex-linear isometric order isomorphism
`Δ_ext : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂` determines a unique
permutation `π : Equiv.Perm (Fin k)` and a unique complex-linear isometric order isomorphism
`Λ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
  Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ))`
representing the anchored derivatives, top weak derivative, and almost-everywhere function value
via Taylor's polynomial and Cauchy's single-integral operator `complexCauchyIntegral`. -/
theorem anchoredSobolev_orderIso_cauchyRepresentation
    (Δ_ext : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂)
    (hΔ_ext : NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext) :
    ∃! π : Equiv.Perm (Fin k),
      ∃! Λ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
          Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)),
        NormedSpace.IsComplexLinearIsometricOrderIso Λ ∧
        (∀ f : AnchoredSobolev k p hab₁ hx₁, ∀ j : Fin k,
          (Δ_ext f).derivAt j = f.derivAt (π j)) ∧
        (∀ f : AnchoredSobolev k p hab₁ hx₁, (Δ_ext f).topDeriv = Λ f.topDeriv) ∧
        (∀ f : AnchoredSobolev k p hab₁ hx₁,
          ((Δ_ext f).value : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
            fun x ↦ ∑ j : Fin k, f.derivAt (π j) *
                (((x - x₂) ^ j.1 / (Nat.factorial j.1 : ℝ) : ℝ) : ℂ) +
              complexCauchyIntegral x₂ k (Λ f.topDeriv : ℝ → ℂ) x) := by
  obtain ⟨π, Λ, hΛ_ord, hpts, htop, _⟩ := anchoredSobolev_isOrderIso_representation Δ_ext hΔ_ext
  have hval : ∀ f : AnchoredSobolev k p hab₁ hx₁,
      ((Δ_ext f).value : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
        fun x ↦ ∑ j : Fin k, f.derivAt (π j) *
            (((x - x₂) ^ j.1 / (Nat.factorial j.1 : ℝ) : ℝ) : ℂ) +
          complexCauchyIntegral x₂ k (Λ f.topDeriv : ℝ → ℂ) x := fun f ↦ by
    simpa only [hpts f, htop f] using (Δ_ext f).value_ae_eq_taylor_add_cauchyIntegral
  refine ⟨π, ⟨Λ, ⟨hΛ_ord, hpts, htop, hval⟩, fun Λ' ⟨_, _, htop', _⟩ ↦
    unique_topDerivMap_of_topDeriv_eq htop' htop⟩, fun π' ⟨Λ', ⟨_, hpts', _, _⟩, _⟩ ↦
    unique_perm_of_derivAt_eq hpts' hpts⟩

/-- Every surjective isometry between the positive unit spheres of two anchored Sobolev spaces of
the same differentiability order `k` (`1 ≤ p ≤ ∞`) extends uniquely to a complex-linear isometric
order isomorphism on the whole spaces. -/
theorem existsUnique_anchoredSobolev_orderIso_of_positiveUnitSphere_isometry
    {Δ : NormedSpace.positiveUnitSphere (AnchoredSobolev k p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k p hab₂ hx₂)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! Δ_ext : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂,
      NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext ∧
        ∀ f : NormedSpace.positiveUnitSphere (AnchoredSobolev k p hab₁ hx₁),
          Δ_ext f.1 = (Δ f).1 := by
  let J₁ := anchoredSobolevToLpEquiv k (p := p) hab₁ hx₁
  let J₂ := anchoredSobolevToLpEquiv k (p := p) hab₂ hx₂
  have hJ₁ := anchoredSobolevToLpEquiv_isOrderIso k (p := p) hab₁ hx₁
  have hJ₂ := anchoredSobolevToLpEquiv_isOrderIso k (p := p) hab₂ hx₂
  let e₁ := hJ₁.positiveUnitSphereIsometryEquiv
  let e₂ := hJ₂.positiveUnitSphereIsometryEquiv
  obtain ⟨Φ, ⟨hΦ_ord, hΦ_sph⟩, _⟩ :=
    existsUnique_lp_isometricOrderIso_of_positiveUnitSphere (Δ := fun u ↦ e₂ (Δ (e₁.symm u)))
      (e₂.surjective.comp (hsurj.comp e₁.symm.surjective))
      (e₂.isometry.comp (hiso.comp e₁.symm.isometry))
  let Δ_ext : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂ :=
    J₁.trans (Φ.trans J₂.symm)
  have hΔ_ord : NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext :=
    hJ₁.trans (hΦ_ord.trans hJ₂.symm)
  have hΔ_sph : ∀ f : NormedSpace.positiveUnitSphere (AnchoredSobolev k p hab₁ hx₁),
      Δ_ext f.1 = (Δ f).1 := fun f ↦ by
    change J₂.symm (Φ (e₁ f).1) = (Δ f).1
    rw [hΦ_sph (e₁ f)]
    change J₂.symm (J₂ (Δ (e₁.symm (e₁ f))).1) = (Δ f).1
    rw [e₁.symm_apply_apply, J₂.symm_apply_apply]
  exact ⟨Δ_ext, ⟨hΔ_ord, hΔ_sph⟩, fun Δ' ⟨_, hΔ'_sph⟩ ↦
    unique_complexLinearIsometricOrderIso_of_eqOn_positiveUnitSphere Δ' Δ_ext fun f hf ↦
      (hΔ'_sph ⟨f, hf⟩).trans (hΔ_sph ⟨f, hf⟩).symm⟩

/-- Combined positive-sphere isometric extension and unique Taylor--Cauchy coordinate
representation for anchored Sobolev spaces of order `k` (`1 ≤ p ≤ ∞`). -/
theorem anchoredSobolev_positiveUnitSphere_isometry_extension_full
    {Δ : NormedSpace.positiveUnitSphere (AnchoredSobolev k p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k p hab₂ hx₂)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    ∃! Δ_ext : AnchoredSobolev k p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k p hab₂ hx₂,
      NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext ∧
      (∀ u : NormedSpace.positiveUnitSphere (AnchoredSobolev k p hab₁ hx₁),
        Δ_ext u.1 = (Δ u).1) ∧
      ∃! π : Equiv.Perm (Fin k),
        ∃! Λ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
            Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)),
          NormedSpace.IsComplexLinearIsometricOrderIso Λ ∧
          (∀ f : AnchoredSobolev k p hab₁ hx₁, ∀ j : Fin k,
            (Δ_ext f).derivAt j = f.derivAt (π j)) ∧
          (∀ f : AnchoredSobolev k p hab₁ hx₁, (Δ_ext f).topDeriv = Λ f.topDeriv) ∧
          (∀ f : AnchoredSobolev k p hab₁ hx₁,
            ((Δ_ext f).value : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
              fun x ↦ ∑ j : Fin k, f.derivAt (π j) *
                  (((x - x₂) ^ j.1 / (Nat.factorial j.1 : ℝ) : ℝ) : ℂ) +
                complexCauchyIntegral x₂ k (Λ f.topDeriv : ℝ → ℂ) x) := by
  obtain ⟨Δ_ext, ⟨hΔ_ord, hΔ_sph⟩, hΔ_uniq⟩ :=
    existsUnique_anchoredSobolev_orderIso_of_positiveUnitSphere_isometry hsurj hiso
  refine ⟨Δ_ext, ⟨hΔ_ord, hΔ_sph, anchoredSobolev_orderIso_cauchyRepresentation Δ_ext hΔ_ord⟩,
    fun Δ' ⟨hΔ'_ord, hΔ'_sph, _⟩ ↦ hΔ_uniq Δ' ⟨hΔ'_ord, hΔ'_sph⟩⟩

/-- Affirmative solution to the positive-sphere Tingley problem for complex anchored Sobolev
spaces `AnchoredSobolev k p hab₁ hx₁` and `AnchoredSobolev k p hab₂ hx₂` (`1 ≤ p ≤ ∞`, `k : ℕ`). -/
theorem positiveTingleyProblem_anchoredSobolev
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hx₁ : x₁ ∈ Set.Ioo a₁ b₁) (hx₂ : x₂ ∈ Set.Ioo a₂ b₂) :
    PositiveTingleyProblem ℂ (AnchoredSobolev k p hab₁ hx₁) (AnchoredSobolev k p hab₂ hx₂) := by
  rw [positiveTingleyProblem_iff]
  intro Δ hsurj hiso
  obtain ⟨Δ_ext, ⟨_, hΔ_sph⟩, _⟩ :=
    existsUnique_anchoredSobolev_orderIso_of_positiveUnitSphere_isometry hsurj hiso
  exact ⟨Δ_ext, hΔ_sph⟩

end SameOrderPositiveSphereExtension

section DifferentOrdersRigidityAndExtensions

variable {k₁ k₂ : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a₁ b₁ a₂ b₂ x₁ x₂ : ℝ}
  {hab₁ : a₁ < b₁} {hab₂ : a₂ < b₂} {hx₁ : x₁ ∈ Set.Ioo a₁ b₁} {hx₂ : x₂ ∈ Set.Ioo a₂ b₂}

/-- Every surjective isometry `Δ` between the positive unit spheres of
`AnchoredSobolev k₁ p hab₁ hx₁` and `AnchoredSobolev k₂ p hab₂ hx₂` (`1 ≤ p ≤ ∞`) forces
`k₁ = k₂` and extends uniquely to a complex-linear isometric order isomorphism represented by a
unique coordinate bijection `π : Fin k₂ ≃ Fin k₁` and a unique interval $L^p$ order isomorphism
`Λ` via Cauchy's integral formula. -/
theorem existsUnique_extension_of_surjective_isometry
    {Δ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂)}
    (hsurj : Function.Surjective Δ) (hiso : Isometry Δ) :
    k₁ = k₂ ∧
    ∃! Δ_ext : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂,
      NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext ∧
      (∀ u : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁),
        Δ_ext u.1 = (Δ u).1) ∧
      ∃! π : Fin k₂ ≃ Fin k₁,
        ∃! Λ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
            Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)),
          NormedSpace.IsComplexLinearIsometricOrderIso Λ ∧
          (∀ f : AnchoredSobolev k₁ p hab₁ hx₁, ∀ j : Fin k₂,
            (Δ_ext f).derivAt j = f.derivAt (π j)) ∧
          (∀ f : AnchoredSobolev k₁ p hab₁ hx₁, (Δ_ext f).topDeriv = Λ f.topDeriv) ∧
          (∀ f : AnchoredSobolev k₁ p hab₁ hx₁,
            ((Δ_ext f).value : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
              fun x ↦ ∑ j : Fin k₂, f.derivAt (π j) *
                  (((x - x₂) ^ j.1 / (Nat.factorial j.1 : ℝ) : ℝ) : ℂ) +
                complexCauchyIntegral x₂ k₂ (Λ f.topDeriv : ℝ → ℂ) x) := by
  let J₁ := anchoredSobolevToLpEquiv k₁ (p := p) hab₁ hx₁
  let J₂ := anchoredSobolevToLpEquiv k₂ (p := p) hab₂ hx₂
  have hJ₁ := anchoredSobolevToLpEquiv_isOrderIso k₁ (p := p) hab₁ hx₁
  have hJ₂ := anchoredSobolevToLpEquiv_isOrderIso k₂ (p := p) hab₂ hx₂
  let e₁ := hJ₁.positiveUnitSphereIsometryEquiv
  let e₂ := hJ₂.positiveUnitSphereIsometryEquiv
  obtain ⟨Φ, ⟨hΦ_ord, _⟩, _⟩ :=
    existsUnique_lp_isometricOrderIso_of_positiveUnitSphere
      (Δ := fun u ↦ e₂ (Δ (e₁.symm u)))
      (e₂.surjective.comp (hsurj.comp e₁.symm.surjective))
      (e₂.isometry.comp (hiso.comp e₁.symm.isometry))
  have hk : k₁ = k₂ :=
    eq_of_isComplexLinearIsometricOrderIso (J₁.trans (Φ.trans J₂.symm))
      (hJ₁.trans (hΦ_ord.trans hJ₂.symm))
  subst hk
  exact ⟨rfl, anchoredSobolev_positiveUnitSphere_isometry_extension_full hsurj hiso⟩

/-- Every surjective phase-isometry `T` between the positive unit spheres of
`AnchoredSobolev k₁ p hab₁ hx₁` and `AnchoredSobolev k₂ p hab₂ hx₂` (`1 ≤ p ≤ ∞`) forces
`k₁ = k₂` and extends uniquely to a complex-linear isometric order isomorphism with the explicit
Taylor--Cauchy coordinate representation. -/
theorem existsUnique_extension_of_surjective_phaseIsometry
    {T : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂)}
    (hsurj : Function.Surjective T) (hT : NormedSpace.IsPhaseIsometry T) :
    k₁ = k₂ ∧
    ∃! Δ_ext : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂,
      NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext ∧
      (∀ u : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁),
        Δ_ext u.1 = (T u).1) ∧
      ∃! π : Fin k₂ ≃ Fin k₁,
        ∃! Λ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
            Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)),
          NormedSpace.IsComplexLinearIsometricOrderIso Λ ∧
          (∀ f : AnchoredSobolev k₁ p hab₁ hx₁, ∀ j : Fin k₂,
            (Δ_ext f).derivAt j = f.derivAt (π j)) ∧
          (∀ f : AnchoredSobolev k₁ p hab₁ hx₁, (Δ_ext f).topDeriv = Λ f.topDeriv) ∧
          (∀ f : AnchoredSobolev k₁ p hab₁ hx₁,
            ((Δ_ext f).value : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
              fun x ↦ ∑ j : Fin k₂, f.derivAt (π j) *
                  (((x - x₂) ^ j.1 / (Nat.factorial j.1 : ℝ) : ℝ) : ℂ) +
                complexCauchyIntegral x₂ k₂ (Λ f.topDeriv : ℝ → ℂ) x) :=
  existsUnique_extension_of_surjective_isometry hsurj
    (isometry_and_isNormAdditive_of_isPhaseIsometry hT).1

/-- For `1 < p < ∞`, every surjective norm-additive map `φ` between the positive unit spheres of
`AnchoredSobolev k₁ p hab₁ hx₁` and `AnchoredSobolev k₂ p hab₂ hx₂` forces `k₁ = k₂` and extends
uniquely to a complex-linear isometric order isomorphism with the explicit Taylor--Cauchy
coordinate representation. -/
theorem existsUnique_extension_of_surjective_isNormAdditiveMap
    (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {φ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
      NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂)}
    (hsurj : Function.Surjective φ) (hφ : NormedSpace.IsNormAdditiveMap φ) :
    k₁ = k₂ ∧
    ∃! Δ_ext : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂,
      NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext ∧
      (∀ u : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁),
        Δ_ext u.1 = (φ u).1) ∧
      ∃! π : Fin k₂ ≃ Fin k₁,
        ∃! Λ : Lp ℂ p (volume.restrict (intervalOpen a₁ b₁ : Set ℝ)) ≃ₗᵢ[ℂ]
            Lp ℂ p (volume.restrict (intervalOpen a₂ b₂ : Set ℝ)),
          NormedSpace.IsComplexLinearIsometricOrderIso Λ ∧
          (∀ f : AnchoredSobolev k₁ p hab₁ hx₁, ∀ j : Fin k₂,
            (Δ_ext f).derivAt j = f.derivAt (π j)) ∧
          (∀ f : AnchoredSobolev k₁ p hab₁ hx₁, (Δ_ext f).topDeriv = Λ f.topDeriv) ∧
          (∀ f : AnchoredSobolev k₁ p hab₁ hx₁,
            ((Δ_ext f).value : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo a₂ b₂)]
              fun x ↦ ∑ j : Fin k₂, f.derivAt (π j) *
                  (((x - x₂) ^ j.1 / (Nat.factorial j.1 : ℝ) : ℝ) : ℂ) +
                complexCauchyIntegral x₂ k₂ (Λ f.topDeriv : ℝ → ℂ) x) := by
  have hbij := bijective_of_surjective_isNormAdditiveMap hp1 hp_top hsurj hφ
  let J₁ := anchoredSobolevToLpEquiv k₁ (p := p) hab₁ hx₁
  let J₂ := anchoredSobolevToLpEquiv k₂ (p := p) hab₂ hx₂
  have hJ₁ := anchoredSobolevToLpEquiv_isOrderIso k₁ (p := p) hab₁ hx₁
  have hJ₂ := anchoredSobolevToLpEquiv_isOrderIso k₂ (p := p) hab₂ hx₂
  let e₁ := hJ₁.positiveUnitSphereIsometryEquiv
  let e₂ := hJ₂.positiveUnitSphereIsometryEquiv
  let Φ_sph : NormedSpace.positiveUnitSphere (Lp ℂ p (augmentedMeasure k₁ a₁ b₁)) →
      NormedSpace.positiveUnitSphere (Lp ℂ p (augmentedMeasure k₂ a₂ b₂)) :=
    fun u ↦ e₂ (φ (e₁.symm u))
  have hΦ_norm : NormedSpace.IsNormAdditiveMap Φ_sph := by
    rw [NormedSpace.isNormAdditiveMap_iff]
    intro u v
    calc ‖(Φ_sph u : Lp ℂ p (augmentedMeasure k₂ a₂ b₂)) +
            (Φ_sph v : Lp ℂ p (augmentedMeasure k₂ a₂ b₂))‖
        = ‖J₂ (φ (e₁.symm u)).1 + J₂ (φ (e₁.symm v)).1‖ := rfl
      _ = ‖J₂ ((φ (e₁.symm u)).1 + (φ (e₁.symm v)).1)‖ := by rw [← map_add]
      _ = ‖(φ (e₁.symm u)).1 + (φ (e₁.symm v)).1‖ := J₂.norm_map _
      _ = ‖(e₁.symm u).1 + (e₁.symm v).1‖ := hφ (e₁.symm u) (e₁.symm v)
      _ = ‖J₁.symm u.1 + J₁.symm v.1‖ := rfl
      _ = ‖J₁.symm (u.1 + v.1)‖ := by rw [← map_add]
      _ = ‖u.1 + v.1‖ := J₁.symm.norm_map _
  obtain ⟨Φ, ⟨hΦ_ord, hΦ_sph⟩, _⟩ :=
    Lp.existsUnique_isComplexLinearIsometricOrderIso_of_isNormAdditiveMap hp1 hp_top
      (e₂.surjective.comp (hbij.2.comp e₁.symm.surjective)) hΦ_norm
  let Δ_ext : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂ :=
    J₁.trans (Φ.trans J₂.symm)
  have hΔ_ord : NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext :=
    hJ₁.trans (hΦ_ord.trans hJ₂.symm)
  have hΔ_sph : ∀ u : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁),
      Δ_ext u.1 = (φ u).1 := fun u ↦ by
    change J₂.symm (Φ (e₁ u).1) = (φ u).1
    rw [hΦ_sph (e₁ u)]
    change J₂.symm (J₂ (φ (e₁.symm (e₁ u))).1) = (φ u).1
    rw [e₁.symm_apply_apply, J₂.symm_apply_apply]
  have hk : k₁ = k₂ := eq_of_isComplexLinearIsometricOrderIso Δ_ext hΔ_ord
  subst hk
  exact ⟨rfl, Δ_ext, ⟨hΔ_ord, hΔ_sph, anchoredSobolev_orderIso_cauchyRepresentation Δ_ext hΔ_ord⟩,
    fun Δ' ⟨_, hΔ'_sph, _⟩ ↦
      unique_complexLinearIsometricOrderIso_of_eqOn_positiveUnitSphere Δ' Δ_ext fun f hf ↦
        (hΔ'_sph ⟨f, hf⟩).trans (hΔ_sph ⟨f, hf⟩).symm⟩

/-- Order-geometric rigidity of the differentiability order across `1 ≤ p ≤ ∞`: equality of
differentiability orders `k₁ = k₂` is equivalent to the existence of a complex-linear isometric
order isomorphism, a surjective positive-sphere isometry, or a surjective positive-sphere
phase-isometry between `AnchoredSobolev k₁ p hab₁ hx₁` and `AnchoredSobolev k₂ p hab₂ hx₂`. -/
theorem anchoredSobolev_rigidity_tfae
    (k₁ k₂ : ℕ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hx₁ : x₁ ∈ Set.Ioo a₁ b₁) (hx₂ : x₂ ∈ Set.Ioo a₂ b₂) :
    List.TFAE
      [k₁ = k₂,
       ∃ Δ_ext : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂,
         NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext,
       ∃ Δ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
           NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂),
         Function.Surjective Δ ∧ Isometry Δ,
       ∃ T : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
           NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂),
         Function.Surjective T ∧ NormedSpace.IsPhaseIsometry T] := by
  tfae_have 1 → 2 := exists_isComplexLinearIsometricOrderIso_of_eq hab₁ hab₂ hx₁ hx₂
  tfae_have 2 → 4 := fun ⟨_, hΔ_ext⟩ ↦ exists_positiveUnitSpherePhaseIsometry_of_isOrderIso hΔ_ext
  tfae_have 4 → 3 := fun ⟨T, hsurj, hT⟩ ↦
    ⟨T, hsurj, (isometry_and_isNormAdditive_of_isPhaseIsometry hT).1⟩
  tfae_have 3 → 2 := fun ⟨_, hsurj, hiso⟩ ↦
    let ⟨_, Δ_ext, ⟨hΔ_ord, _, _⟩, _⟩ := existsUnique_extension_of_surjective_isometry hsurj hiso
    ⟨Δ_ext, hΔ_ord⟩
  tfae_have 2 → 1 := fun ⟨Δ_ext, hΔ_ext⟩ ↦ eq_of_isComplexLinearIsometricOrderIso Δ_ext hΔ_ext
  tfae_finish

/-- Five-way order-geometric rigidity equivalence in the strictly convex range `1 < p < ∞`:
`k₁ = k₂` is equivalent to the existence of a complex-linear isometric order isomorphism, a
surjective positive-sphere isometry, a surjective positive-sphere phase-isometry, or a surjective
positive-sphere norm-additive map. -/
theorem anchoredSobolev_rigidity_tfae_of_lt
    (k₁ k₂ : ℕ) (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hx₁ : x₁ ∈ Set.Ioo a₁ b₁) (hx₂ : x₂ ∈ Set.Ioo a₂ b₂) :
    List.TFAE
      [k₁ = k₂,
       ∃ Δ_ext : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂,
         NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext,
       ∃ Δ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
           NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂),
         Function.Surjective Δ ∧ Isometry Δ,
       ∃ T : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
           NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂),
         Function.Surjective T ∧ NormedSpace.IsPhaseIsometry T,
       ∃ φ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
           NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂),
         Function.Surjective φ ∧ NormedSpace.IsNormAdditiveMap φ] := by
  tfae_have 1 → 2 := exists_isComplexLinearIsometricOrderIso_of_eq hab₁ hab₂ hx₁ hx₂
  tfae_have 2 → 4 := fun ⟨_, hΔ_ext⟩ ↦ exists_positiveUnitSpherePhaseIsometry_of_isOrderIso hΔ_ext
  tfae_have 4 → 3 := fun ⟨T, hsurj, hT⟩ ↦
    ⟨T, hsurj, (isometry_and_isNormAdditive_of_isPhaseIsometry hT).1⟩
  tfae_have 3 → 2 := fun ⟨_, hsurj, hiso⟩ ↦
    let ⟨_, Δ_ext, ⟨hΔ_ord, _, _⟩, _⟩ := existsUnique_extension_of_surjective_isometry hsurj hiso
    ⟨Δ_ext, hΔ_ord⟩
  tfae_have 2 → 1 := fun ⟨Δ_ext, hΔ_ext⟩ ↦ eq_of_isComplexLinearIsometricOrderIso Δ_ext hΔ_ext
  tfae_have 4 → 5 := fun ⟨T, hsurj, hT⟩ ↦
    ⟨T, hsurj, (isometry_and_isNormAdditive_of_isPhaseIsometry hT).2⟩
  tfae_have 5 → 2 := fun ⟨_, hsurj, hφ⟩ ↦
    let ⟨_, Δ_ext, ⟨hΔ_ord, _, _⟩, _⟩ :=
      existsUnique_extension_of_surjective_isNormAdditiveMap hp1 hp_top hsurj hφ
    ⟨Δ_ext, hΔ_ord⟩
  tfae_finish

/-- Across the entire range `1 ≤ p ≤ ∞` (including the endpoints `p = 1` and `p = ∞`), each of
the four equivalent rigidity conditions implies the existence of a surjective norm-additive map
between the positive unit spheres. -/
theorem exists_positiveUnitSphereNormAdditive_of_rigidity
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hx₁ : x₁ ∈ Set.Ioo a₁ b₁) (hx₂ : x₂ ∈ Set.Ioo a₂ b₂)
    (h : k₁ = k₂ ∨
      (∃ Δ_ext : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂,
        NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext) ∨
      (∃ Δ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
          NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂),
        Function.Surjective Δ ∧ Isometry Δ) ∨
      (∃ T : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
          NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂),
        Function.Surjective T ∧ NormedSpace.IsPhaseIsometry T)) :
    ∃ φ : NormedSpace.positiveUnitSphere (AnchoredSobolev k₁ p hab₁ hx₁) →
        NormedSpace.positiveUnitSphere (AnchoredSobolev k₂ p hab₂ hx₂),
      Function.Surjective φ ∧ NormedSpace.IsNormAdditiveMap φ := by
  have htfae := anchoredSobolev_rigidity_tfae (p := p) k₁ k₂ hab₁ hab₂ hx₁ hx₂
  have ⟨_, hΔ_ext⟩ : ∃ Δ_ext : AnchoredSobolev k₁ p hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev k₂ p hab₂ hx₂,
      NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext := by
    rcases h with h1 | h2 | h3 | h4
    · exact (htfae.out 1 2).mp h1
    · exact h2
    · exact (htfae.out 3 2).mp h3
    · exact (htfae.out 4 2).mp h4
  exact exists_positiveUnitSphereNormAdditive_of_isOrderIso hΔ_ext

end DifferentOrdersRigidityAndExtensions

section IntendedDomainWitnesses

/-- Concrete witness in the positive unit sphere of $W^{2,2}(0, 1)$ anchored at $x_1 = 1/2$,
constructed from the zeroth atomic coordinate `atomCoord 2 0 1 2 0`. -/
theorem nonempty_positiveUnitSphere_anchoredSobolev_two :
    ∃ u : NormedSpace.positiveUnitSphere
        (AnchoredSobolev 2 2 (by norm_num : (0 : ℝ) < 1)
          (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)),
      u.1.derivAt 0 = 1 ∧ u.1.derivAt 1 = 0 := by
  let hab₁ : (0 : ℝ) < 1 := by norm_num
  let hx₁ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let J₁ := anchoredSobolevToLpEquiv 2 (p := 2) hab₁ hx₁
  have hJ₁ := anchoredSobolevToLpEquiv_isOrderIso 2 (p := 2) hab₁ hx₁
  let a₀ : Lp ℂ 2 (augmentedMeasure 2 0 1) := atomCoord 2 0 1 2 0
  have ha₀_mem : J₁.symm a₀ ∈ NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₁ hx₁) := by
    rw [NormedSpace.mem_positiveUnitSphere_iff, J₁.symm.norm_map, hJ₁.symm]
    exact ⟨norm_atomCoord 2 0 1 2 0, atomCoord_nonneg 2 0 1 2 0⟩
  exact ⟨⟨J₁.symm a₀, ha₀_mem⟩,
    by simpa using derivAt_symm_atomCoord (k := 2) (p := 2) (hab₁ := hab₁) (hx₁ := hx₁) 0 0,
    by simpa using derivAt_symm_atomCoord (k := 2) (p := 2) (hab₁ := hab₁) (hx₁ := hx₁) 0 1⟩

/-- Concrete positive rigidity and sphere-extension witness between $W^{2,2}(0, 1)$ anchored at
$1/2$ and $W^{2,2}(1, 3)$ anchored at $2$: exhibits the affine surjective map between the positive
unit spheres that is simultaneously an isometry, a phase-isometry, and norm-additive, and
instantiates both the unique complex-linear isometric order-isomorphism extension and the five-way
rigidity equivalence. -/
theorem concrete_anchoredSobolev_sphere_extension_witness :
    let hab₁ : (0 : ℝ) < 1 := by norm_num
    let hx₁ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    let hab₂ : (1 : ℝ) < 3 := by norm_num
    let hx₂ : (2 : ℝ) ∈ Set.Ioo (1 : ℝ) 3 := by norm_num
    (∃ Δ : NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₁ hx₁) →
        NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₂ hx₂),
      Function.Surjective Δ ∧ Isometry Δ ∧
      NormedSpace.IsPhaseIsometry Δ ∧ NormedSpace.IsNormAdditiveMap Δ ∧
      ∃! Δ_ext : AnchoredSobolev 2 2 hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev 2 2 hab₂ hx₂,
        NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext ∧
          ∀ f : NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₁ hx₁),
            Δ_ext f.1 = (Δ f).1) ∧
    List.TFAE
      [(2 : ℕ) = 2,
       ∃ Δ_ext : AnchoredSobolev 2 2 hab₁ hx₁ ≃ₗᵢ[ℂ] AnchoredSobolev 2 2 hab₂ hx₂,
         NormedSpace.IsComplexLinearIsometricOrderIso Δ_ext,
       ∃ Δ : NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₁ hx₁) →
           NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₂ hx₂),
         Function.Surjective Δ ∧ Isometry Δ,
       ∃ T : NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₁ hx₁) →
           NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₂ hx₂),
         Function.Surjective T ∧ NormedSpace.IsPhaseIsometry T,
       ∃ φ : NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₁ hx₁) →
           NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₂ hx₂),
         Function.Surjective φ ∧ NormedSpace.IsNormAdditiveMap φ] := by
  intro hab₁ hx₁ hab₂ hx₂
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isComplexLinearIsometricOrderIso_of_eq (p := 2) hab₁ hab₂ hx₁ hx₂
    (rfl : (2 : ℕ) = 2)
  let Δ := hΦ₀.restrictPositiveUnitSphere
  have hsurj : Function.Surjective Δ := hΦ₀.surjective_restrictPositiveUnitSphere
  have hiso : Isometry Δ := hΦ₀.positiveUnitSphereIsometryEquiv.isometry
  refine ⟨⟨Δ, hsurj, hiso, hΦ₀.isPhaseIsometry_restrictPositiveUnitSphere,
    hΦ₀.isNormAdditiveMap_restrictPositiveUnitSphere,
    existsUnique_anchoredSobolev_orderIso_of_positiveUnitSphere_isometry hsurj hiso⟩,
    anchoredSobolev_rigidity_tfae_of_lt (p := 2) 2 2 (by norm_num) (by simp) hab₁ hab₂ hx₁ hx₂⟩

/-- Concrete negative rigidity witness on $(0, 1)$ and $(1, 3)$ at $p = 2$: although $W^{1,2}(0, 1)$
and $W^{2,2}(1, 3)$ are both infinite-dimensional separable complex Hilbert spaces, there exists no
surjective isometry, surjective phase-isometry, or surjective norm-additive map between their
positive unit spheres because $1 \ne 2$. -/
theorem not_exists_positiveUnitSphere_isometry_one_two :
    let hab₁ : (0 : ℝ) < 1 := by norm_num
    let hx₁ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    let hab₂ : (1 : ℝ) < 3 := by norm_num
    let hx₂ : (2 : ℝ) ∈ Set.Ioo (1 : ℝ) 3 := by norm_num
    (¬ ∃ Δ : NormedSpace.positiveUnitSphere (AnchoredSobolev 1 2 hab₁ hx₁) →
          NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₂ hx₂),
        Function.Surjective Δ ∧ Isometry Δ) ∧
    (¬ ∃ T : NormedSpace.positiveUnitSphere (AnchoredSobolev 1 2 hab₁ hx₁) →
          NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₂ hx₂),
        Function.Surjective T ∧ NormedSpace.IsPhaseIsometry T) ∧
    (¬ ∃ φ : NormedSpace.positiveUnitSphere (AnchoredSobolev 1 2 hab₁ hx₁) →
          NormedSpace.positiveUnitSphere (AnchoredSobolev 2 2 hab₂ hx₂),
        Function.Surjective φ ∧ NormedSpace.IsNormAdditiveMap φ) := by
  intro hab₁ hx₁ hab₂ hx₂
  have htfae := anchoredSobolev_rigidity_tfae_of_lt (p := 2) 1 2 (by norm_num) (by simp)
    hab₁ hab₂ hx₁ hx₂
  have hne : (1 : ℕ) ≠ 2 := by decide
  exact ⟨fun h ↦ hne ((htfae.out 3 1).mp h),
    fun h ↦ hne ((htfae.out 4 1).mp h),
    fun h ↦ hne ((htfae.out 5 1).mp h)⟩

end IntendedDomainWitnesses

end Papers.arxiv_2607_27646
