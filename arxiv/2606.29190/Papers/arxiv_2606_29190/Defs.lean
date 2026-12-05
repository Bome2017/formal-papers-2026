module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wang, "Geometry of BPS Attractor,
   Hessian, and Spectral Flows", arXiv:2606.29190 (v3), https://arxiv.org/abs/2606.29190.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

namespace Papers.arxiv_2606_29190

/-!
# Definitions for *Geometry of BPS Attractor, Hessian, and Spectral Flows* (`arXiv:2606.29190v3`)

This module defines the differential-geometric, combinatorial, quantum-torus, and spectral-network
objects studied in Qiang Wang, *Geometry of BPS Attractor, Hessian, and Spectral Flows*
(`arXiv:2606.29190v3`, `main.tex`), stated on canonical Kähler,
Riemannian, symplectic, and quantum-torus carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Main declarations

* `rotatedCentralCharge`, `wallPotential`, `marginalStabilityWall`: phase-rotated central charge
  `e^{-iϑ} Z(u)`, wall potential `f(u) = Im(e^{-iϑ} Z(u))`, and wall of marginal stability
  `{u | Z(u) ≠ 0 ∧ e^{-iϑ} Z(u) ∈ ℝ_{>0}}`.
* `safVectorField`, `hfVectorField`, `characteristicHFVectorField`, `canonicalComplexStructure`,
  `IsHermitianMetric`: split attractor flow `V_SAF = -∇|Z|`, gradient Hessian flow
  `V_HF = -∇ Im(e^{-iϑ} Z)`, characteristic (Hamiltonian) Hessian flow `V_charHF = -J V_HF`
  defined via `TauCeti.Manifold.mgradient`, canonical complex structure, and Hermitian metric
  compatibility `⟪J x u, J x v⟫ = ⟪u, v⟫` (paired with `TauCeti.SmoothTwoForm.IsKahler`).
* `specialKahlerPotential`, `rigidCentralCharge`: local special Kähler potential
  `K = Im(∑_i X̄^i F_i)` and holomorphic rigid central charge `∑_i (q_i X^i - p^i F_i)`.
* `SplitAttractorTree`, `SplitAttractorTree.depth`, `SplitAttractorTree.leafCount`,
  `h1NarayanaFormula`, `tropicalDiskTerm`: rooted binary split attractor trees, Cecotti–Vafa
  Narayana BPS index formula for Argyres–Douglas `H_1`, and multiple-cover tropical disk series
  weights.
* `QuantumDilogConeRep`, `LocalSplittingIdentity`, `Lemma6_2_Rank1_Claim`,
  `Lemma6_2_MutationSequenceClaim`: faithful positive-cone representations of the quantum torus
  over `ℂ` with `q = exp(2πi ℏ)`, universal twisted multiplication
  `U_{γ₁} U_{γ₂} = q^{⟨γ₁, γ₂⟩/2} U_{γ₁ + γ₂}`, non-nilpotent charge monomials, convergent
  infinite-product quantum dilogarithm, and the `v3` Lemma 6.2 (`lem:local`) predicates for
  `|m| = 1` pentagon splitting and `m > 1` finite cluster mutation sequences.
* `su2SWDiffCoeff`, `IsSU2StokesWallAt`, `su2SpectralNetwork`, `IsSU2StokesWallLift`,
  `SU2LiftProjectionClaim`: `SU(2)` Hitchin / Seiberg–Witten spectral network locus, coupled
  Stokes-wall lift predicate, and the lift–projection duality statement of `thm:lift`.

## Source correspondence

* Proposition 1.1 (`\label{prop:orth}`, `main.tex:50–60`) & Section 3 (`\label{eq:SAF}`,
  `main.tex:95–135`):
  `marginalStabilityWall`, `safVectorField`, `hfVectorField`, `characteristicHFVectorField`,
  `canonicalComplexStructure`, `IsHermitianMetric`.
* Definition 2.1 (`main.tex:83–90`): `specialKahlerPotential`, `rigidCentralCharge`.
* Theorem 1.2 (`\label{thm:lift}`, `main.tex:63–65`) & Section 5 (`main.tex:167–228`):
  `IsSU2StokesWallAt`, `su2SpectralNetwork`, `IsSU2StokesWallLift`, `SU2LiftProjectionClaim`.
* Section 6.5, Definition 6.1 (`main.tex:255–257`), & Lemma 6.2 (`\label{lem:local}`,
  `main.tex:259–273`): `SplitAttractorTree`, `SplitAttractorTree.depth`, `QuantumDilogConeRep`,
  `LocalSplittingIdentity`, `Lemma6_2_Rank1_Claim`, `Lemma6_2_MutationSequenceClaim`.
* Section 7.6 (`main.tex:421–429`, Narayana formula `main.tex:424`) & Section 8.4, Corollary 8.1
  (`\label{cor:SU(N)tropical}`,
  `main.tex:473–482`): `h1NarayanaFormula`, `tropicalDiskTerm`.

## Formalization notes

Statements `lem:local` (`|m| > 1`), `lem:indstep`, `thm:lift`, and the classical-automorphism
commutativity step in `cor:SU(N)tropical` are formally refuted in `QuantumTorusRefutations` and
`SpectralNetworks`; see `Papers/arxiv_2606_29190/README.md`.
-/

@[expose] public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold
open TauCeti

section KahlerFlows

/-- The phase-rotated central charge `e^{-iϑ} Z(u)`. -/
noncomputable def rotatedCentralCharge {M : Type*} (Z : M → ℂ) (ϑ : ℝ) (u : M) : ℂ :=
  Complex.exp (-Complex.I * (ϑ : ℂ)) * Z u

@[simp]
theorem rotatedCentralCharge_apply {M : Type*} (Z : M → ℂ) (ϑ : ℝ) (u : M) :
    rotatedCentralCharge Z ϑ u = Complex.exp (-Complex.I * (ϑ : ℂ)) * Z u := rfl

/-- The imaginary part `Im(e^{-iϑ} Z(u))` whose zero locus defines the marginal stability wall. -/
noncomputable def wallPotential {M : Type*} (Z : M → ℂ) (ϑ : ℝ) (u : M) : ℝ :=
  (rotatedCentralCharge Z ϑ u).im

@[simp]
theorem wallPotential_apply {M : Type*} (Z : M → ℂ) (ϑ : ℝ) (u : M) :
    wallPotential Z ϑ u = (rotatedCentralCharge Z ϑ u).im := rfl

/-- The wall of marginal stability `{u : M | Z(u) ≠ 0 ∧ ∃ r > 0, e^{-iϑ} Z(u) = r}` where the
central charge `Z(u)` is nonzero and has phase `ϑ`. -/
def marginalStabilityWall {M : Type*} (Z : M → ℂ) (ϑ : ℝ) : Set M :=
  {u : M | Z u ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ rotatedCentralCharge Z ϑ u = (r : ℂ)}

@[simp]
theorem mem_marginalStabilityWall {M : Type*} (Z : M → ℂ) (ϑ : ℝ) (u : M) :
    u ∈ marginalStabilityWall Z ϑ ↔
      Z u ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ rotatedCentralCharge Z ϑ u = (r : ℂ) := Iff.rfl

/-- Local special Kähler potential `K(z) = ∑_i Im(conj(X_i(z)) * F_i(z))` associated to period
maps `X, F : Fin r → M → ℂ`. -/
def specialKahlerPotential {r : ℕ} {M : Type*} (X F : Fin r → M → ℂ) (z : M) : ℝ :=
  ∑ i : Fin r, (star (X i z) * F i z).im

@[simp]
theorem specialKahlerPotential_apply {r : ℕ} {M : Type*} (X F : Fin r → M → ℂ) (z : M) :
    specialKahlerPotential X F z = ∑ i : Fin r, (star (X i z) * F i z).im := rfl

/-- Holomorphic rigid special Kähler central charge `Z_{(p, q)}(z) = ∑_i (q_i X_i(z) - p_i F_i(z))`
for electromagnetic charge vectors `p, q : Fin r → ℤ`. -/
def rigidCentralCharge {r : ℕ} {M : Type*} (X F : Fin r → M → ℂ) (p q : Fin r → ℤ) (z : M) : ℂ :=
  ∑ i : Fin r, ((q i : ℂ) * X i z - (p i : ℂ) * F i z)

@[simp]
theorem rigidCentralCharge_apply {r : ℕ} {M : Type*}
    (X F : Fin r → M → ℂ) (p q : Fin r → ℤ) (z : M) :
    rigidCentralCharge X F p q z = ∑ i : Fin r, ((q i : ℂ) * X i z - (p i : ℂ) * F i z) := rfl

section SAFAndHF

variable (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The split attractor flow vector field `V_SAF(u) = -∇ ‖Z(u)‖` on a Riemannian complex manifold
`M` modeled on `E`. -/
noncomputable def safVectorField (Z : M → ℂ) (u : M) : TangentSpace 𝓘(ℝ, E) u :=
  -TauCeti.Manifold.mgradient 𝓘(ℝ, E) (fun x ↦ ‖Z x‖) u

theorem safVectorField_def (Z : M → ℂ) (u : M) :
    safVectorField E Z u = -TauCeti.Manifold.mgradient 𝓘(ℝ, E) (fun x ↦ ‖Z x‖) u := rfl

/-- The gradient Hessian flow vector field `V_HF(u) = -∇ Im(e^{-iϑ} Z(u))` on a Riemannian complex
manifold `M` modeled on `E`. -/
noncomputable def hfVectorField (Z : M → ℂ) (ϑ : ℝ) (u : M) : TangentSpace 𝓘(ℝ, E) u :=
  -TauCeti.Manifold.mgradient 𝓘(ℝ, E) (wallPotential Z ϑ) u

theorem hfVectorField_def (Z : M → ℂ) (ϑ : ℝ) (u : M) :
    hfVectorField E Z ϑ u = -TauCeti.Manifold.mgradient 𝓘(ℝ, E) (wallPotential Z ϑ) u := rfl

end SAFAndHF

/-- The characteristic (Hamiltonian) Hessian flow vector field `V_charHF(u) = -J(u)(V_HF(u))`
obtained by rotating `V_HF` by `-J`. -/
noncomputable def characteristicHFVectorField
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (Z : M → ℂ) (ϑ : ℝ) (u : M) :
    TangentSpace 𝓘(ℝ, E) u :=
  -J u (hfVectorField E Z ϑ u)

theorem characteristicHFVectorField_def
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (Z : M → ℂ) (ϑ : ℝ) (u : M) :
    characteristicHFVectorField J Z ϑ u = -J u (hfVectorField E Z ϑ u) := rfl

/-- The canonical smooth almost complex structure induced by the complex manifold charts of `M`. -/
noncomputable abbrev canonicalComplexStructure (E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    SmoothAlmostComplexStructure 𝓘(ℝ, E) M :=
  SmoothAlmostComplexStructure.ofComplexManifold E M

/-- Hermitian metric compatibility `⟪J x u, J x v⟫ = ⟪u, v⟫` for a smooth almost complex
structure `J` on a Riemannian manifold `M`. -/
def IsHermitianMetric
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) : Prop :=
  ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x), ⟪J x u, J x v⟫ = ⟪u, v⟫

theorem isHermitianMetric_iff
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) :
    IsHermitianMetric J ↔
      ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x), ⟪J x u, J x v⟫ = ⟪u, v⟫ := Iff.rfl

end KahlerFlows

section TreesAndCombinatorics

/-- A finite rooted binary split attractor tree whose leaves carry elementary attractor charges
and whose internal vertices record binary charge splittings. -/
inductive SplitAttractorTree (Γ : Type*) where
  /-- Leaf vertex corresponding to an attractor point of an elementary charge `γ`. -/
  | leaf (γ : Γ) : SplitAttractorTree Γ
  /-- Internal splitting vertex of total charge `γ` with left and right branch subtrees. -/
  | node (γ : Γ) (left right : SplitAttractorTree Γ) : SplitAttractorTree Γ
  deriving DecidableEq

/-- The root charge carried by a split attractor tree. -/
def SplitAttractorTree.rootCharge {Γ : Type*} : SplitAttractorTree Γ → Γ
  | .leaf γ => γ
  | .node γ _ _ => γ

/-- The maximal number of internal splitting vertices along a path from the root to a leaf. -/
def SplitAttractorTree.depth {Γ : Type*} : SplitAttractorTree Γ → ℕ
  | .leaf _ => 0
  | .node _ l r => 1 + max l.depth r.depth

@[simp]
theorem SplitAttractorTree.depth_leaf {Γ : Type*} (γ : Γ) :
    (SplitAttractorTree.leaf γ).depth = 0 := rfl

@[simp]
theorem SplitAttractorTree.depth_node {Γ : Type*} (γ : Γ) (l r : SplitAttractorTree Γ) :
    (SplitAttractorTree.node γ l r).depth = 1 + max l.depth r.depth := rfl

/-- The number of elementary attractor leaves in a finite split attractor tree. -/
def SplitAttractorTree.leafCount {Γ : Type*} : SplitAttractorTree Γ → ℕ
  | .leaf _ => 1
  | .node _ l r => l.leafCount + r.leafCount

@[simp]
theorem SplitAttractorTree.leafCount_leaf {Γ : Type*} (γ : Γ) :
    (SplitAttractorTree.leaf γ).leafCount = 1 := rfl

@[simp]
theorem SplitAttractorTree.leafCount_node {Γ : Type*} (γ : Γ) (l r : SplitAttractorTree Γ) :
    (SplitAttractorTree.node γ l r).leafCount = l.leafCount + r.leafCount := rfl

/-- Cecotti–Vafa Narayana BPS index formula
`Ω(n, m) = C(n + m, n) * C(n + m, n + 1) / (n + m)` for Argyres–Douglas `H_1` charges
`n α₁ + m α₂`. -/
noncomputable def h1NarayanaFormula (n m : ℕ) : ℚ :=
  ((Nat.choose (n + m) n * Nat.choose (n + m) (n + 1) : ℕ) : ℚ) / ((n + m : ℕ) : ℚ)

theorem h1NarayanaFormula_def (n m : ℕ) :
    h1NarayanaFormula n m =
      ((Nat.choose (n + m) n * Nat.choose (n + m) (n + 1) : ℕ) : ℚ) / ((n + m : ℕ) : ℚ) := rfl

/-- The `(k + 1)`-st multiple-cover tropical disk series term
`(1 / (k + 1)) * C(k + ht, ht - 1) * exp(-(k + 1) * s)` for root height `ht` and action `s`. -/
noncomputable def tropicalDiskTerm (ht : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  (1 / ((k + 1 : ℕ) : ℝ)) * (Nat.choose (k + ht) (ht - 1) : ℝ) *
    Real.exp (-(((k + 1 : ℕ) : ℝ) * s))

theorem tropicalDiskTerm_def (ht : ℕ) (s : ℝ) (k : ℕ) :
    tropicalDiskTerm ht s k =
      (1 / ((k + 1 : ℕ) : ℝ)) * (Nat.choose (k + ht) (ht - 1) : ℝ) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) * s)) := rfl

end TreesAndCombinatorics

section QuantumTorusAndLiftStatements

/-- Data of a positive-cone representation of a quantum torus algebra over `ℂ` at coupling
`q = exp(2πi ℏ)`, with non-nilpotent charge monomials `U_γ` satisfying
`U_{γ₁} * U_{γ₂} = q^{⟨γ₁, γ₂⟩ / 2} U_{γ₁ + γ₂}` across an additive submonoid `cone ⊆ Γ` and a
convergent infinite-product quantum dilogarithm `E(U_γ) = ∏_{n=0}^∞ (1 - q^{n+1/2} U_γ)⁻¹` on all
nonzero cone charges. -/
structure QuantumDilogConeRep (Γ : Type*) [AddCommGroup Γ]
    (pairing : Γ → Γ → ℤ) (A : Type*) [Ring A] [Algebra ℂ A] [TopologicalSpace A] where
  /-- Complex Planck constant `ℏ` parametrizing `q = exp(2πi ℏ)`. -/
  hbar : ℂ
  /-- Quantum deformation parameter `q = exp(2πi ℏ)`. -/
  q : ℂ
  /-- Invertible half-power `q^{1/2} = exp(πi ℏ)`. -/
  qHalf : ℂˣ
  /-- Exponential relation `q = exp(2πi ℏ)`. -/
  q_eq_exp : q = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * hbar)
  /-- Exponential relation `q^{1/2} = exp(πi ℏ)`. -/
  qHalf_eq_exp : (qHalf : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I * hbar)
  /-- Square identity `(q^{1/2})^2 = q`. -/
  qHalf_sq : (qHalf : ℂ) ^ 2 = q
  /-- Non-degeneracy `q ≠ 1`. -/
  hq_ne_one : q ≠ 1
  /-- Additive positive cone of charges on which the completed quantum torus is defined. -/
  cone : AddSubmonoid Γ
  /-- Charge monomial map `γ ↦ U_γ`. -/
  chargeMonomial : Γ → A
  /-- Unit normalization `U_0 = 1`. -/
  chargeMonomial_zero : chargeMonomial 0 = 1
  /-- Quantum torus multiplication law `U_{γ₁} U_{γ₂} = (q^{1/2})^{⟨γ₁, γ₂⟩} U_{γ₁ + γ₂}` on
  `cone`. -/
  chargeMonomial_mul : ∀ {γ₁ γ₂ : Γ}, γ₁ ∈ cone → γ₂ ∈ cone →
    chargeMonomial γ₁ * chargeMonomial γ₂ =
      ((qHalf ^ pairing γ₁ γ₂ : ℂˣ) : ℂ) • chargeMonomial (γ₁ + γ₂)
  /-- Non-nilpotency `(U_γ)^k ≠ 0` for all cone charges `γ ∈ cone` and exponents `k : ℕ`. -/
  chargeMonomial_pow_ne_zero : ∀ {γ : Γ}, γ ∈ cone → ∀ k : ℕ, chargeMonomial γ ^ k ≠ 0
  /-- Quantum dilogarithm operator `E : A → A`. -/
  dilog : A → A
  /-- Convergent infinite-product characterization `E(σ U_γ) = ∏_{n=0}^∞ (1 - q^{n+1/2} σ U_γ)⁻¹`
  for every sign `σ ∈ {1, -1}` and nonzero charge `γ ∈ cone`. -/
  dilog_tendsto : ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ {γ : Γ}, γ ∈ cone → γ ≠ 0 → ∃ u : ℕ → Aˣ,
    (∀ n : ℕ, (u n : A) = 1 - (q ^ n * (qHalf : ℂ) * (σ : ℂ)) • chargeMonomial γ) ∧
    Filter.Tendsto
      (fun N : ℕ ↦ ((List.range N).map (fun n ↦ (((u n)⁻¹ : Aˣ) : A))).prod)
      Filter.atTop (nhds (dilog ((σ : ℂ) • chargeMonomial γ)))

/-- The ordered three-factor quantum dilogarithm identity
`E(U₁) * E(U₂) = E(U₂) * E(U₁₂)^m * E(U₁)` for positive pairing `m`. -/
def LocalSplittingIdentity {A : Type*} [Ring A] (dilog : A → A) (U₁ U₂ U₁₂ : A) (m : ℕ) : Prop :=
  dilog U₁ * dilog U₂ = dilog U₂ * (dilog U₁₂ ^ m) * dilog U₁

/-- `v3` Lemma 6.2 (`lem:local`, `|m| = 1`): for every skew-symmetric `ℤ`-bilinear charge lattice
`(Γ, pairing)`, charges `Γ₁, Γ₂` with `⟨Γ₁, Γ₂⟩ = m ∈ {1, -1}` aligned on a marginal stability
wall of a holomorphic `ℤ`-linear central charge `Z`, and Hausdorff topological positive-cone quantum
torus representation `QD` containing `Γ₁, Γ₂` as nonzero cone charges, the five-term quantum
pentagon identity holds (with `Γ₁, Γ₂` ordered according to the sign of `m`). -/
def Lemma6_2_Rank1_Claim : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] (pairing : Γ → Γ → ℤ),
    (∀ γ₁ γ₂, pairing γ₁ γ₂ = -pairing γ₂ γ₁) →
    (∀ γ₁ γ₂ γ₃, pairing (γ₁ + γ₂) γ₃ = pairing γ₁ γ₃ + pairing γ₂ γ₃) →
    (∀ γ₁ γ₂ γ₃, pairing γ₁ (γ₂ + γ₃) = pairing γ₁ γ₂ + pairing γ₁ γ₃) →
    ∀ (Γ₁ Γ₂ : Γ) (m : ℤ), (m = 1 ∨ m = -1) → pairing Γ₁ Γ₂ = m →
    ∀ (Z : Γ → ℂ → ℂ) (u₀ : ℂ) (ϑ : ℝ),
      (∀ γ₁ γ₂ u, Z (γ₁ + γ₂) u = Z γ₁ u + Z γ₂ u) →
      (∀ γ u, Z (-γ) u = -Z γ u) →
      (∀ γ, Differentiable ℂ (Z γ)) →
      u₀ ∈ marginalStabilityWall (Z Γ₁) ϑ →
      u₀ ∈ marginalStabilityWall (Z Γ₂) ϑ →
    ∀ (A : Type) [Ring A] [Algebra ℂ A] [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
      (QD : QuantumDilogConeRep Γ pairing A),
      Γ₁ ∈ QD.cone → Γ₂ ∈ QD.cone →
      Γ₁ ≠ 0 → Γ₂ ≠ 0 → Γ₁ + Γ₂ ≠ 0 →
      if m = 1 then
        LocalSplittingIdentity QD.dilog
          (QD.chargeMonomial Γ₁) (QD.chargeMonomial Γ₂)
          (QD.chargeMonomial (Γ₁ + Γ₂)) 1
      else
        LocalSplittingIdentity QD.dilog
          (QD.chargeMonomial Γ₂) (QD.chargeMonomial Γ₁)
          (QD.chargeMonomial (Γ₁ + Γ₂)) 1

/-- `v3` Lemma 6.2 (`lem:local`, `m > 1`): for every skew-symmetric `ℤ`-bilinear charge lattice
`(Γ, pairing)`, charges `Γ₁, Γ₂` with `⟨Γ₁, Γ₂⟩ = m > 1` aligned on a marginal stability wall of a
holomorphic `ℤ`-linear central charge `Z`, and Hausdorff topological positive-cone quantum torus
representation `QD` containing `Γ₁, Γ₂` as nonzero cone charges, there exists a finite cluster
mutation sequence of intermediate charges `γ : Fin L → Γ` satisfying
`E(U_{Γ₁}) * E(U_{Γ₂}) = E(U_{Γ₂}) * (∏ i, E(σᵢ U_{γᵢ})^{eᵢ}) * E(U_{Γ₁})`. -/
def Lemma6_2_MutationSequenceClaim : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] (pairing : Γ → Γ → ℤ),
    (∀ γ₁ γ₂, pairing γ₁ γ₂ = -pairing γ₂ γ₁) →
    (∀ γ₁ γ₂ γ₃, pairing (γ₁ + γ₂) γ₃ = pairing γ₁ γ₃ + pairing γ₂ γ₃) →
    (∀ γ₁ γ₂ γ₃, pairing γ₁ (γ₂ + γ₃) = pairing γ₁ γ₂ + pairing γ₁ γ₃) →
    ∀ (Γ₁ Γ₂ : Γ) (m : ℕ), 1 < m → pairing Γ₁ Γ₂ = (m : ℤ) →
    ∀ (Z : Γ → ℂ → ℂ) (u₀ : ℂ) (ϑ : ℝ),
      (∀ γ₁ γ₂ u, Z (γ₁ + γ₂) u = Z γ₁ u + Z γ₂ u) →
      (∀ γ u, Z (-γ) u = -Z γ u) →
      (∀ γ, Differentiable ℂ (Z γ)) →
      u₀ ∈ marginalStabilityWall (Z Γ₁) ϑ →
      u₀ ∈ marginalStabilityWall (Z Γ₂) ϑ →
    ∀ (A : Type) [Ring A] [Algebra ℂ A] [TopologicalSpace A] [T2Space A] [IsTopologicalRing A]
      (QD : QuantumDilogConeRep Γ pairing A),
      Γ₁ ∈ QD.cone → Γ₂ ∈ QD.cone →
      Γ₁ ≠ 0 → Γ₂ ≠ 0 → Γ₁ + Γ₂ ≠ 0 →
      ∃ (L : ℕ) (γ : Fin L → Γ) (σ : Fin L → ℤ) (e : Fin L → ℤ) (u : Fin L → Aˣ),
        (∀ i, γ i ∈ QD.cone ∧ γ i ≠ 0 ∧ γ i ≠ Γ₁ ∧ γ i ≠ Γ₂ ∧
          (σ i = 1 ∨ σ i = -1) ∧
          (u i : A) = QD.dilog ((σ i : ℂ) • QD.chargeMonomial (γ i))) ∧
        QD.dilog (QD.chargeMonomial Γ₁) * QD.dilog (QD.chargeMonomial Γ₂) =
          QD.dilog (QD.chargeMonomial Γ₂) *
            ((List.ofFn fun i : Fin L ↦ ((u i ^ e i : Aˣ) : A))).prod *
            QD.dilog (QD.chargeMonomial Γ₁)

/-- Quadratic differential coefficient `q_2(p; u) = p^2 - u` of the scale-free `SU(2)` Hitchin
spectral cover `y^2 = p^2 - u` on `ℂ`. -/
def su2SWDiffCoeff (u p : ℂ) : ℂ := p ^ 2 - u

/-- Local Stokes wall condition `e^{-iϑ} (2 y p'(0)) ∈ ℝ_{>0}` along a smooth trajectory
`p : ℝ → ℂ` on the base curve `ℂ` at Hitchin base parameter `u ∈ ℂ` on a spectral sheet
`y^2 = p(0)^2 - u`. -/
def IsSU2StokesWallAt (ϑ : ℝ) (u : ℂ) (p : ℝ → ℂ) : Prop :=
  ∃ (y v : ℂ) (r : ℝ), 0 < r ∧ y ^ 2 = su2SWDiffCoeff u (p 0) ∧ HasDerivAt p v 0 ∧
    Complex.exp (-Complex.I * (ϑ : ℂ)) * (2 * y * v) = (r : ℂ)

/-- Spectral network subset `W_ϑ ⊆ ℂ × ℂ` consisting of pairs `(u, p₀)` lying on an `SU(2)`
Stokes trajectory at base parameter `u`. -/
def su2SpectralNetwork (ϑ : ℝ) : Set (ℂ × ℂ) :=
  {up : ℂ × ℂ | ∃ p : ℝ → ℂ, p 0 = up.2 ∧ IsSU2StokesWallAt ϑ up.1 p}

/-- Differentiable coupled Stokes-wall lift `p : ℝ → ℂ` along a Hitchin base curve
`c : ℝ → ℂ` on `Set.Ioo a b`: at every `t ∈ Set.Ioo a b`, `p(t)` avoids the branch locus
`p(t)^2 = c(t)` and the shifted curve `τ ↦ p (t + τ)` satisfies the local `SU(2)` Stokes
differential equation `IsSU2StokesWallAt ϑ (c t) (fun τ ↦ p (t + τ))` (so `p` is
differentiable at `t`, `(c t, p t) ∈ su2SpectralNetwork ϑ` via `p` itself, and
`e^{-iϑ} (2 y p'(t)) ∈ ℝ_{>0}` along `y^2 = p(t)^2 - c(t)`). -/
def IsSU2StokesWallLift (ϑ : ℝ) (c p : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ t ∈ Set.Ioo a b, (p t) ^ 2 ≠ c t ∧ IsSU2StokesWallAt ϑ (c t) (fun τ ↦ p (t + τ))

/-- Lift–projection duality statement on the regular `SU(2)` Hitchin base `ℂ \ {0}` with charge
lattice `ℤ × ℤ` and central charge map `Z : ℤ × ℤ → ℂ → ℂ`, asserting both projection equality
with the union of characteristic Hessian flow lines and existence plus uniqueness on `(a, b)`
(`Set.EqOn`) of a smooth coupled Stokes-wall lift `IsSU2StokesWallLift ϑ c p a b` for every
wall-aligned characteristic Hessian flow trajectory avoiding `0`. -/
def SU2LiftProjectionClaim (Z : ℤ × ℤ → ℂ → ℂ) : Prop :=
  ∀ ϑ : ℝ,
    ({u : ℂ | u ≠ 0 ∧ u ∈ Prod.fst '' su2SpectralNetwork ϑ} =
      {u : ℂ | u ≠ 0 ∧ ∃ (γ : ℤ × ℤ) (a b : ℝ) (c : ℝ → ℂ),
        a < 0 ∧ 0 < b ∧ c 0 = u ∧
        (∀ t ∈ Set.Ioo a b, c t ∈ marginalStabilityWall (Z γ) ϑ) ∧
        (∀ t ∈ Set.Ioo a b, HasDerivAt c (characteristicHFVectorField
          (canonicalComplexStructure ℂ ℂ) (Z γ) ϑ (c t)) t)}) ∧
    (∀ (γ : ℤ × ℤ) (a b : ℝ) (c : ℝ → ℂ),
      a < 0 → 0 < b →
      (∀ t ∈ Set.Ioo a b, c t ≠ 0) →
      (∀ t ∈ Set.Ioo a b, c t ∈ marginalStabilityWall (Z γ) ϑ) →
      (∀ t ∈ Set.Ioo a b, HasDerivAt c (characteristicHFVectorField
        (canonicalComplexStructure ℂ ℂ) (Z γ) ϑ (c t)) t) →
      ∃ p : ℝ → ℂ, IsSU2StokesWallLift ϑ c p a b ∧
        ∀ p' : ℝ → ℂ, IsSU2StokesWallLift ϑ c p' a b → Set.EqOn p' p (Set.Ioo a b))

end QuantumTorusAndLiftStatements

end

end Papers.arxiv_2606_29190
