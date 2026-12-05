module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06403.DiracEigenspaces

/-!
# Equivariant Spin Lens-Space Bundle (`arXiv:2606.06403`, Section 2.5)

This module formalizes the finite-level round equivariant spin lens-space package
`𝒳^{[k]}_{p,q} = (L(p, q), 𝔰, ρ₁, g_{round}, k)` (`EquivariantSpinLensSpace`) carrying the
underlying `3`-manifold `LensSpace3 p q`, the lifted spin-deck generator `spinDeckGen`
(uniquely forced to equal `oddSpinDeckGen p` when `p` is odd), the coordinate torus and
residual circle actions `torusAction` and `circleAction`, the positive and negative spherical
Dirac eigenspaces `posEigenspace` and `negEigenspace` with their `Spin(2)`-representations,
and the reduced spin-Fourier residue `reducedResidue` descending directly from `spinFourierChar`
on those Dirac eigenspaces via `spin_fourier_character_formula`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06403

open Complex LaurentPolynomial SphereThreeDirac
open scoped Manifold ContDiff

/-- **Definition (`§2.5`, Equivariant spin lens-space package).**
Finite-level round equivariant spin lens-space structure
`𝒳^{[k]}_{p,q} = (L(p, q), 𝔰, ρ₁, g_{round}, k)` bundling the odd lens order `p`, quotient
parameter `q ∈ (ℤ/pℤ)ˣ`, Dirac eigenvalue level `k`, and unique odd-`p` spin-deck generator `ζ_p`
(`ζ_p^p = 1`, `ζ_p^2 = exp(2πi / p)`). -/
structure EquivariantSpinLensSpace where
  /-- Order `p` of the cyclic lens quotient `L(p, q) = S³ / ℤ_p`. -/
  p : ℕ
  /-- Positivity of `p`. -/
  neZero : NeZero p
  /-- Oddness of `p`, guaranteeing uniqueness of the spin structure `𝔰` on `L(p, q)`. -/
  odd_p : Odd p
  /-- Quotient rotation parameter `q ∈ (ℤ/pℤ)ˣ`. -/
  q : (ZMod p)ˣ
  /-- Tracked Dirac eigenvalue level `k` (`λ_k^± = ±(k + 3/2)`). -/
  level : ℕ
  /-- Lifted `ℤ_p`-deck generator `ζ_p ∈ Spin(2)` for the spin structure `𝔰`. -/
  spinDeckGen : Circle
  /-- Order-`p` cocycle condition `ζ_p^p = 1` for the spin lift. -/
  spinDeck_pow : spinDeckGen ^ p = 1
  /-- Double-cover relation `ζ_p^2 = exp(2πi / p)` over `SO(2)`. -/
  spinDeck_sq :
    ((spinDeckGen ^ 2 : Circle) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

instance instNeZeroEquivariantSpinLensSpaceP (X : EquivariantSpinLensSpace) : NeZero X.p :=
  X.neZero

namespace EquivariantSpinLensSpace

/-- Construct an equivariant spin lens-space package `𝒳^{[k]}_{p,q}` using the unique odd-`p`
spin-deck lift `oddSpinDeckGen p`. -/
def mkCanonical (p : ℕ) [NeZero p] (odd_p : Odd p) (q : (ZMod p)ˣ) (level : ℕ) :
    EquivariantSpinLensSpace where
  p := p
  neZero := inferInstance
  odd_p := odd_p
  q := q
  level := level
  spinDeckGen := oddSpinDeckGen p
  spinDeck_pow := oddSpinDeckGen_pow_p odd_p
  spinDeck_sq := oddSpinDeckGen_sq (NeZero.pos p)

/-- Uniqueness of the spin-deck generator: `X.spinDeckGen = oddSpinDeckGen X.p`. -/
theorem spinDeckGen_eq (X : EquivariantSpinLensSpace) :
    X.spinDeckGen = oddSpinDeckGen X.p := by
  refine oddSpinDeckGen_unique X.odd_p X.spinDeck_pow ?_
  simpa [Circle.coe_pow] using X.spinDeck_sq

/-- Underlying smooth three-dimensional lens space `L(p, q)`. -/
abbrev manifold (X : EquivariantSpinLensSpace) : Type :=
  LensSpace3 X.p X.q

/-- Analytic `3`-manifold structure on `X.manifold`. -/
theorem manifoldStructure (X : EquivariantSpinLensSpace) :
    IsManifold (𝓡 3) ω X.manifold :=
  lensSpace3_isManifold X.p X.q

/-- Coordinate `T²` action on `X.manifold`. -/
abbrev torusAction (X : EquivariantSpinLensSpace) :
    CoordTorus2 → X.manifold → X.manifold :=
  t2LensAct X.p X.q

/-- Lifted coordinate circle action `ρ₁` rotating `z₁` on `X.manifold`. -/
abbrev circleAction (X : EquivariantSpinLensSpace) :
    Circle → X.manifold → X.manifold :=
  coordCircleAct X.p X.q

/-- Positive spherical Dirac eigenspace `ℰ_k^+(p, q) ⊂ C(S³, ℂ²)` of `L(p, q)` at level
`λ_k^+ = k + 3/2`. -/
abbrev posEigenspace (X : EquivariantSpinLensSpace) :
    Submodule ℂ C(S3Point, ℂ × ℂ) :=
  DiracSphereEigenspacePlus X.p X.q X.level

/-- Negative spherical Dirac eigenspace `ℰ_k^-(p, q) ⊂ C(S³, ℂ²)` of `L(p, q)` at level
`λ_k^- = -(k + 3/2)`. -/
abbrev negEigenspace (X : EquivariantSpinLensSpace) :
    Submodule ℂ C(S3Point, ℂ × ℂ) :=
  DiracSphereEigenspaceMinus X.p X.q X.level

/-- `Spin(2)`-representation on the positive Dirac eigenspace `X.posEigenspace`. -/
abbrev posSpin2Rep (X : EquivariantSpinLensSpace) :
    Representation ℂ Spin2 X.posEigenspace :=
  diracSphereSpin2RepPlus X.p X.q X.level

/-- `Spin(2)`-representation on the negative Dirac eigenspace `X.negEigenspace`. -/
abbrev negSpin2Rep (X : EquivariantSpinLensSpace) :
    Representation ℂ Spin2 X.negEigenspace :=
  diracSphereSpin2RepMinus X.p X.q X.level

/-- Virtual `Spin(2)`-Fourier character `χ_Spin(E_k^+) - χ_Spin(E_k^-)` computed directly from
the Dirac eigenspaces of `X`. -/
def virtualSpinChar (X : EquivariantSpinLensSpace) : RSpin :=
  spinFourierChar X.posSpin2Rep - spinFourierChar X.negSpin2Rep

/-- Agreement of `X.virtualSpinChar` with `shellCharDiff X.p X.q X.level`. -/
theorem virtualSpinChar_eq_shellCharDiff (X : EquivariantSpinLensSpace) :
    X.virtualSpinChar = shellCharDiff X.p X.q X.level := by
  have hsf := spin_fourier_character_formula X.p X.odd_p X.q X.level
  rw [virtualSpinChar, hsf.2.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2,
    shellCharDiff_def]

/-- The Dirac eigenspace virtual character `X.virtualSpinChar` is reflection-invariant. -/
theorem virtualSpinChar_mem_invariant (X : EquivariantSpinLensSpace) :
    X.virtualSpinChar ∈ RSpinInvariant := by
  rw [X.virtualSpinChar_eq_shellCharDiff]
  exact shellCharDiff_mem_invariant X.p X.q X.level

/-- Reduced spin-Fourier residue `[χ_Spin(E_k^+) - χ_Spin(E_k^-)]_red ∈ R̃_spin` attached to `X`,
descending directly from `spinFourierChar` on `X.posSpin2Rep` and `X.negSpin2Rep`. -/
def reducedResidue (X : EquivariantSpinLensSpace) : RSpinReduced :=
  toRSpinReduced ⟨X.virtualSpinChar, X.virtualSpinChar_mem_invariant⟩

/-- Agreement of the Dirac-eigenspace reduced residue `X.reducedResidue` with the combinatorial
congruence-shell difference `shellRedDiff X.p X.q X.level`. -/
theorem reducedResidue_eq_shellRedDiff (X : EquivariantSpinLensSpace) :
    X.reducedResidue = shellRedDiff X.p X.q X.level := by
  rw [reducedResidue, shellRedDiff_def]
  congr 1
  exact Subtype.ext X.virtualSpinChar_eq_shellCharDiff

/-- Evaluation of `reducedResidue` on a canonical package `mkCanonical p odd_p q level`. -/
@[simp]
theorem mkCanonical_reducedResidue (p : ℕ) [NeZero p] (odd_p : Odd p) (q : (ZMod p)ˣ)
    (level : ℕ) :
    (mkCanonical p odd_p q level).reducedResidue = shellRedDiff p q level :=
  (mkCanonical p odd_p q level).reducedResidue_eq_shellRedDiff

/-- Positive `Spin(2)`-character `χ_Spin(X.posSpin2Rep)` agrees with `shellCharPos`. -/
theorem spinFourierChar_posSpin2Rep (X : EquivariantSpinLensSpace) :
    spinFourierChar X.posSpin2Rep = shellCharPos X.p X.q X.level :=
  (spin_fourier_character_formula X.p X.odd_p X.q X.level).2.2.2.2.2.2.2.2.2.2.2.1

/-- Negative `Spin(2)`-character `χ_Spin(X.negSpin2Rep)` agrees with `shellCharNeg`. -/
theorem spinFourierChar_negSpin2Rep (X : EquivariantSpinLensSpace) :
    spinFourierChar X.negSpin2Rep = shellCharNeg X.p X.q X.level :=
  (spin_fourier_character_formula X.p X.odd_p X.q X.level).2.2.2.2.2.2.2.2.2.2.2.2

/-- Orientation-reversed equivariant spin lens-space package `𝒳^{[k]}_{p, -q}`. -/
@[expose] def neg (X : EquivariantSpinLensSpace) : EquivariantSpinLensSpace where
  p := X.p
  neZero := X.neZero
  odd_p := X.odd_p
  q := -X.q
  level := X.level
  spinDeckGen := X.spinDeckGen
  spinDeck_pow := X.spinDeck_pow
  spinDeck_sq := X.spinDeck_sq

/-- Coordinate-exchanged equivariant spin lens-space package `𝒳^{[k]}_{p, q⁻¹}`. -/
@[expose] def coordExchange (X : EquivariantSpinLensSpace) : EquivariantSpinLensSpace where
  p := X.p
  neZero := X.neZero
  odd_p := X.odd_p
  q := X.q⁻¹
  level := X.level
  spinDeckGen := X.spinDeckGen
  spinDeck_pow := X.spinDeck_pow
  spinDeck_sq := X.spinDeck_sq

end EquivariantSpinLensSpace

/-- **Proposition (`§2.5`, Equivariant nature of the residue).**
The reduced spin-Fourier residue is attached to `𝒳^{[k]}_{p,q}` rather than the bare unoriented
smooth or topological manifold type of `L(p, q)`: the analytic diffeomorphism
`lensNegDiffeomorph : L(p, q) ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ L(p, -q)` and underlying homeomorphism
`lensNegHomeomorph : L(p, q) ≃ₜ L(p, -q)` reverse the sign of `Δ̃_k`, while the
coordinate-exchange analytic diffeomorphism
`lensInvDiffeomorph : L(p, q) ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ L(p, q⁻¹)` and homeomorphism
`lensInvHomeomorph : L(p, q) ≃ₜ L(p, q⁻¹)` swap the `T²` coordinates
(`lensInvDiffeomorph_t2LensAct`, `lensInvHomeomorph_t2LensAct`) and yield distinct
`reducedResidue` values (e.g. on `L(7, 2) ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ L(7, 4)`) despite equal ordinary Dirac
dimensions on `posEigenspace` and `negEigenspace`. -/
theorem equivariant_nature_of_residue (X : EquivariantSpinLensSpace) :
    (Nonempty (X.manifold ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ X.neg.manifold) ∧
      Nonempty (X.manifold ≃ₜ X.neg.manifold) ∧
      X.neg.reducedResidue = -X.reducedResidue) ∧
      (Nonempty (X.manifold ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ X.coordExchange.manifold) ∧
        Nonempty (X.manifold ≃ₜ X.coordExchange.manifold) ∧
        (∀ (g : CoordTorus2) (y : X.manifold),
          lensInvDiffeomorph X.p X.q (X.torusAction g y) =
            X.coordExchange.torusAction (g.2, g.1) (lensInvDiffeomorph X.p X.q y)) ∧
        (∀ (g : CoordTorus2) (y : X.manifold),
          lensInvHomeomorph X.p X.q (X.torusAction g y) =
            X.coordExchange.torusAction (g.2, g.1) (lensInvHomeomorph X.p X.q y))) ∧
      ∃ (X₂ : EquivariantSpinLensSpace),
        Nonempty (X₂.manifold ≃ₘ^ω⟮𝓡 3, 𝓡 3⟯ X₂.coordExchange.manifold) ∧
          Nonempty (X₂.manifold ≃ₜ X₂.coordExchange.manifold) ∧
          LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (spinFourierChar X₂.posSpin2Rep) =
            LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
              (spinFourierChar X₂.coordExchange.posSpin2Rep) ∧
          LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (spinFourierChar X₂.negSpin2Rep) =
            LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
              (spinFourierChar X₂.coordExchange.negSpin2Rep) ∧
          X₂.reducedResidue ≠ X₂.coordExchange.reducedResidue := by
  refine ⟨⟨⟨lensNegDiffeomorph X.p X.q⟩, ⟨lensNegHomeomorph X.p X.q⟩, ?_⟩, ?_, ?_⟩
  · rw [X.neg.reducedResidue_eq_shellRedDiff, X.reducedResidue_eq_shellRedDiff]
    exact (orientation_sign_rule X.p X.q X.level).2.2.2
  · refine ⟨⟨lensInvDiffeomorph X.p X.q⟩, ⟨lensInvHomeomorph X.p X.q⟩,
      fun g y ↦ lensInvDiffeomorph_t2LensAct X.p X.q g y,
      fun g y ↦ lensInvHomeomorph_t2LensAct X.p X.q g y⟩
  · obtain ⟨q₂, hne⟩ :=
      (action_dependence_coord_exchange 7 (ZMod.unitOfCoprime 2 (by decide)) 2).2.2.2
    let X₂ : EquivariantSpinLensSpace :=
      EquivariantSpinLensSpace.mkCanonical 7 (by decide) q₂ 2
    have hact := action_dependence_coord_exchange 7 q₂ 2
    refine ⟨X₂, ⟨lensInvDiffeomorph X₂.p X₂.q⟩, ⟨lensInvHomeomorph X₂.p X₂.q⟩, ?_, ?_, ?_⟩
    · rw [X₂.spinFourierChar_posSpin2Rep, X₂.coordExchange.spinFourierChar_posSpin2Rep]
      exact hact.2.1.symm
    · rw [X₂.spinFourierChar_negSpin2Rep, X₂.coordExchange.spinFourierChar_negSpin2Rep]
      exact hact.2.2.1.symm
    · rw [X₂.reducedResidue_eq_shellRedDiff, X₂.coordExchange.reducedResidue_eq_shellRedDiff]
      exact hne

end Papers.arxiv_2606_06403
