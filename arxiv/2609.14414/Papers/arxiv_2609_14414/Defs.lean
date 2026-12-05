module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reznichenko E. A., Sadovnichiy Yu., "A New
   Approach to Universal Measurability", arXiv:2609.14414, https://arxiv.org/abs/2609.14414.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14414.CompactRiesz
public import PaperLib.Topology.ContinuousMap.CEmbedded
public import PaperLib.Topology.Separation.PSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Compactification.StoneCech

import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Core Definitions for Universal Measurability via Alternating Measures

Defines the measure spaces $M(K)$, $U(K)$, $M^+(K)$, $U^+(K)$, $P(K)$ on compact Hausdorff
spaces $K$ via `WeakDual ℝ C(K, ℝ)` and the signed Riesz--Markov--Kakutani correspondence, the
measure classes $M_k(X)$ and subfunctors $Q_k(X)$ inside $M(\beta X)$ for $k \in
\{d, \beta, R, \tau, \sigma, a\}$ and $Q \in \{M, M^+, U, U^+, P\}$, universal $[p, q]$- and
$Q_{[p,q]}$-measurability predicates, $G_\delta$-density, pushforward mappings $M(\beta f)$,
and perfectly $\kappa$-normal spaces.

## Main declarations

- `Papers.arxiv_2609_14414.MeasureDual`, `Papers.arxiv_2609_14414.measureDualToSignedMeasure`,
  `Papers.arxiv_2609_14414.measureDualVariation`,
  `Papers.arxiv_2609_14414.unitBallMeasures`, `Papers.arxiv_2609_14414.nonnegMeasures`,
  `Papers.arxiv_2609_14414.probMeasures`.
- `Papers.arxiv_2609_14414.MeasureClass`, `Papers.arxiv_2609_14414.FunctorClass`,
  `Papers.arxiv_2609_14414.isMeasureClass`, `Papers.arxiv_2609_14414.measureSpace`.
- `Papers.arxiv_2609_14414.IsCEmbeddedIn`, `Papers.arxiv_2609_14414.IsCStarEmbeddedIn`,
  `Papers.arxiv_2609_14414.IsGδDense`, `Papers.arxiv_2609_14414.IsGδDenseIn`.
- `Papers.arxiv_2609_14414.IsUniversallyPQMeasurable`,
  `Papers.arxiv_2609_14414.IsUniversallyQPQMeasurable`,
  `Papers.arxiv_2609_14414.IsUniversallyQPQStarMeasurable`.
- `Papers.arxiv_2609_14414.measureDualMap`, `Papers.arxiv_2609_14414.stoneCechMap`,
  `Papers.arxiv_2609_14414.IsPerfectlyKappaNormal`.

## Source correspondence

- `gums-en-corrected.tex` (§1.1 `L536-563`, §1.2 `L570-578`, §1.3
  `L639-656`, §1.4 `L716-727`, §2 `L813-886`, `arXiv:2609.14414v2`).
-/

public section

namespace Papers.arxiv_2609_14414

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### 1. Dual spaces of measures on compact Hausdorff spaces -/

section MeasureDual

variable (K : Type*) [TopologicalSpace K]

/-- The weak* dual space $M(K) = C(K, \mathbb{R})^*$ of signed Radon measures on a compact
Hausdorff space $K$. -/
abbrev MeasureDual : Type _ := WeakDual ℝ C(K, ℝ)

/-- Canonical `ℝ`-linear equivalence between `MeasureDual K` and `StrongDual ℝ C(K, ℝ)`. -/
noncomputable def measureDualToStrong : MeasureDual K ≃ₗ[ℝ] StrongDual ℝ C(K, ℝ) :=
  WeakDual.toStrongDual

lemma measureDualToStrong_def :
    (measureDualToStrong K : MeasureDual K →ₗ[ℝ] StrongDual ℝ C(K, ℝ)) =
      (WeakDual.toStrongDual : WeakDual ℝ C(K, ℝ) ≃ₗ[ℝ] StrongDual ℝ C(K, ℝ)) := by
  rw [measureDualToStrong]

@[simp]
lemma measureDualToStrong_apply (μ : MeasureDual K) (f : C(K, ℝ)) :
    measureDualToStrong K μ f = μ f := by
  rw [measureDualToStrong]; rfl

@[simp]
lemma measureDualToStrong_symm_apply (φ : StrongDual ℝ C(K, ℝ)) (f : C(K, ℝ)) :
    (measureDualToStrong K).symm φ f = φ f := by
  rw [measureDualToStrong]; rfl

/-- Evaluation map as a continuous linear functional on `MeasureDual K` for `h : C(K, ℝ)`. -/
noncomputable def evalDualCLM (h : C(K, ℝ)) : MeasureDual K →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun μ ↦ μ h
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := WeakDual.eval_continuous h

@[simp]
lemma evalDualCLM_apply (h : C(K, ℝ)) (μ : MeasureDual K) : evalDualCLM K h μ = μ h := by
  rw [evalDualCLM]; rfl

/-- Dirac functional `δ_x` in `MeasureDual K`. -/
noncomputable def diracDual (x : K) : MeasureDual K :=
  (WeakDual.toStrongDual (𝕜 := ℝ) (E := C(K, ℝ))).symm
    { toLinearMap :=
        { toFun := fun f ↦ f x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_eval_const x }

@[simp]
lemma diracDual_apply (x : K) (f : C(K, ℝ)) : diracDual K x f = f x := by
  rw [diracDual]; rfl

end MeasureDual

section CompactRieszBridge

section CompactOnly

variable (K : Type*) [TopologicalSpace K] [CompactSpace K]

/-- The unit ball $U(K) = \{\mu \in M(K) : \|\mu\| \le 1\}$. -/
def unitBallMeasures : Set (MeasureDual K) :=
  {μ | ‖measureDualToStrong K μ‖ ≤ 1}

lemma unitBallMeasures_def :
    unitBallMeasures K = {μ | ‖measureDualToStrong K μ‖ ≤ 1} := by
  rw [unitBallMeasures]

@[simp]
lemma mem_unitBallMeasures_iff {μ : MeasureDual K} :
    μ ∈ unitBallMeasures K ↔ ‖measureDualToStrong K μ‖ ≤ 1 := by
  rw [unitBallMeasures]; rfl

end CompactOnly

section FunctionalSubsets

variable (K : Type*) [TopologicalSpace K]

/-- The cone $M^+(K)$ of nonnegative functionals in $M(K)$. -/
def nonnegMeasures : Set (MeasureDual K) :=
  {μ | ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ μ f}

lemma nonnegMeasures_def :
    nonnegMeasures K = {μ | ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ μ f} := by
  rw [nonnegMeasures]

@[simp]
lemma mem_nonnegMeasures_iff {μ : MeasureDual K} :
    μ ∈ nonnegMeasures K ↔ ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ μ f := by
  rw [nonnegMeasures]; rfl

/-- The probability measures $P(K) = \{\mu \in M^+(K) : \mu(1) = 1\}$ on $K$. -/
def probMeasures : Set (MeasureDual K) :=
  {μ ∈ nonnegMeasures K | μ 1 = 1}

lemma probMeasures_def :
    probMeasures K = {μ ∈ nonnegMeasures K | μ 1 = 1} := by
  rw [probMeasures]

@[simp]
lemma mem_probMeasures_iff {μ : MeasureDual K} :
    μ ∈ probMeasures K ↔ μ ∈ nonnegMeasures K ∧ μ 1 = 1 := by
  rw [probMeasures]; rfl

end FunctionalSubsets

section UnitNonneg

variable (K : Type*) [TopologicalSpace K] [CompactSpace K]

/-- The nonnegative unit ball $U^+(K) = U(K) \cap M^+(K)$. -/
def unitBallNonnegMeasures : Set (MeasureDual K) :=
  unitBallMeasures K ∩ nonnegMeasures K

lemma unitBallNonnegMeasures_def :
    unitBallNonnegMeasures K = unitBallMeasures K ∩ nonnegMeasures K := by
  rw [unitBallNonnegMeasures]

@[simp]
lemma mem_unitBallNonnegMeasures_iff {μ : MeasureDual K} :
    μ ∈ unitBallNonnegMeasures K ↔ μ ∈ unitBallMeasures K ∧ μ ∈ nonnegMeasures K := by
  rw [unitBallNonnegMeasures]; rfl

end UnitNonneg

section CompactT2Riesz

variable (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- Regular Borel `SignedMeasure K` (with `borel K`) representing `μ : MeasureDual K` via the
Riesz--Markov--Kakutani theorem. -/
noncomputable def measureDualToSignedMeasure (μ : MeasureDual K) :
    @SignedMeasure K (borel K) :=
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  ((signedRieszCompactEquiv (K := K)).symm (measureDualToStrong K μ)).1

lemma measureDualToSignedMeasure_def (μ : MeasureDual K) :
    measureDualToSignedMeasure K μ =
      (let : MeasurableSpace K := borel K
       have : BorelSpace K := ⟨rfl⟩
       ((signedRieszCompactEquiv (K := K)).symm (measureDualToStrong K μ)).1) := by
  rw [measureDualToSignedMeasure]

lemma integralContinuousMap_measureDualToSignedMeasure (μ : MeasureDual K) (f : C(K, ℝ)) :
    let _ : MeasurableSpace K := borel K
    let _ : BorelSpace K := ⟨rfl⟩
    VectorMeasure.integralContinuousMap (measureDualToSignedMeasure K μ) f =
      measureDualToStrong K μ f := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  set σ := (signedRieszCompactEquiv (K := K)).symm (measureDualToStrong K μ)
  have h := DFunLike.congr_fun
    ((signedRieszCompactEquiv_symm_eq_iff (measureDualToStrong K μ) σ).mp rfl) f
  simpa [measureDualToSignedMeasure, σ] using h

/-- Regularity of the total variation of `measureDualToSignedMeasure μ`. -/
theorem regular_variation_measureDualToSignedMeasure (μ : MeasureDual K) :
    let _ : MeasurableSpace K := borel K
    (measureDualToSignedMeasure K μ).variation.Regular := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  exact VectorMeasure.mem_regularSubmodule.mp
    ((signedRieszCompactEquiv (K := K)).symm (measureDualToStrong K μ)).2

/-- Total variation measure $|\mu|$ of `μ : MeasureDual K` on `(K, borel K)`. -/
noncomputable def measureDualVariation (μ : MeasureDual K) : @Measure K (borel K) :=
  let : MeasurableSpace K := borel K
  (measureDualToSignedMeasure K μ).variation

lemma measureDualVariation_def (μ : MeasureDual K) :
    measureDualVariation K μ =
      (let : MeasurableSpace K := borel K; (measureDualToSignedMeasure K μ).variation) := by
  rw [measureDualVariation]

/-- Total variation `measureDualVariation K μ` is a regular finite Borel measure on `K`. -/
theorem regular_measureDualVariation (μ : MeasureDual K) :
    let _ : MeasurableSpace K := borel K
    (measureDualVariation K μ).Regular :=
  regular_variation_measureDualToSignedMeasure K μ

/-- Positive Jordan part $\mu^+$ of `μ : MeasureDual K`. -/
noncomputable def measureDualPosPart (μ : MeasureDual K) : @Measure K (borel K) :=
  let : MeasurableSpace K := borel K
  (measureDualToSignedMeasure K μ).toJordanDecomposition.posPart

lemma measureDualPosPart_def (μ : MeasureDual K) :
    measureDualPosPart K μ =
      (let : MeasurableSpace K := borel K
       (measureDualToSignedMeasure K μ).toJordanDecomposition.posPart) := by
  rw [measureDualPosPart]

/-- Negative Jordan part $\mu^-$ of `μ : MeasureDual K`. -/
noncomputable def measureDualNegPart (μ : MeasureDual K) : @Measure K (borel K) :=
  let : MeasurableSpace K := borel K
  (measureDualToSignedMeasure K μ).toJordanDecomposition.negPart

lemma measureDualNegPart_def (μ : MeasureDual K) :
    measureDualNegPart K μ =
      (let : MeasurableSpace K := borel K
       (measureDualToSignedMeasure K μ).toJordanDecomposition.negPart) := by
  rw [measureDualNegPart]

/-- Integral representation of `μ : MeasureDual K` via its Jordan parts. -/
theorem measureDual_apply_eq_integral (μ : MeasureDual K) (f : C(K, ℝ)) :
    let _ : MeasurableSpace K := borel K
    μ f = ∫ x, f x ∂(measureDualPosPart K μ) - ∫ x, f x ∂(measureDualNegPart K μ) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have h1 := integralContinuousMap_measureDualToSignedMeasure K μ f
  dsimp only at h1
  rw [integralContinuousMap_apply_eq_integral] at h1
  simpa [measureDualPosPart, measureDualNegPart] using h1.symm

end CompactT2Riesz

end CompactRieszBridge

/-! ### 2. Measure classes, subfunctors, and universal measurability predicates -/

section MeasureClasses

/-- The six classes of measures on a Tychonoff space $X$ considered in the paper:
discrete (`d`), compactly supported (`beta`), Radon (`R`), $\tau$-additive (`tau`),
$\sigma$-additive on Baire sets (`sigma`), and finitely additive on Baire sets (`a`). -/
inductive MeasureClass : Type
  | d | beta | R | tau | sigma | a
  deriving DecidableEq, Repr

/-- The five measure functor families: alternating (`M`), nonnegative (`MPlus`),
unit-ball (`U`), nonnegative unit-ball (`UPlus`), and probability (`P`). -/
inductive FunctorClass : Type
  | M | MPlus | U | UPlus | P
  deriving DecidableEq, Repr

section BaseSpace

/-- Membership of `μ : MeasureDual (StoneCech X)` in $M_k(X)$ according to conditions
$(M_d)$--$(M_a)$ (`gums-en-corrected.tex:545-559`). -/
def isMeasureClass (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    Set (MeasureDual (StoneCech X)) :=
  match k with
  | .d => {μ | ∃ C : Set X, C.Countable ∧
      (measureDualVariation (StoneCech X) μ) (stoneCechUnit '' C)ᶜ = 0}
  | .beta => {μ | ∃ K : Set X, IsCompact K ∧
      (measureDualVariation (StoneCech X) μ) (stoneCechUnit '' K)ᶜ = 0}
  | .R => {μ | ∃ S : Set X, IsSigmaCompact S ∧
      (measureDualVariation (StoneCech X) μ) (stoneCechUnit '' S)ᶜ = 0}
  | .tau => {μ | ∀ K : Set (StoneCech X), IsCompact K →
      K ⊆ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ →
      (measureDualVariation (StoneCech X) μ) K = 0}
  | .sigma => {μ | ∀ K : Set (StoneCech X), IsCompact K → IsGδ K →
      K ⊆ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ →
      (measureDualVariation (StoneCech X) μ) K = 0}
  | .a => Set.univ

@[simp]
lemma mem_isMeasureClass_d {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ isMeasureClass .d X ↔
      ∃ C : Set X, C.Countable ∧
        (measureDualVariation (StoneCech X) μ) (stoneCechUnit '' C)ᶜ = 0 := by
  rw [isMeasureClass]; rfl

@[simp]
lemma mem_isMeasureClass_beta {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ isMeasureClass .beta X ↔
      ∃ K : Set X, IsCompact K ∧
        (measureDualVariation (StoneCech X) μ) (stoneCechUnit '' K)ᶜ = 0 := by
  rw [isMeasureClass]; rfl

@[simp]
lemma mem_isMeasureClass_R {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ isMeasureClass .R X ↔
      ∃ S : Set X, IsSigmaCompact S ∧
        (measureDualVariation (StoneCech X) μ) (stoneCechUnit '' S)ᶜ = 0 := by
  rw [isMeasureClass]; rfl

@[simp]
lemma mem_isMeasureClass_tau {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ isMeasureClass .tau X ↔
      ∀ K : Set (StoneCech X), IsCompact K →
        K ⊆ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ →
        (measureDualVariation (StoneCech X) μ) K = 0 := by
  rw [isMeasureClass]; rfl

@[simp]
lemma mem_isMeasureClass_sigma {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ isMeasureClass .sigma X ↔
      ∀ K : Set (StoneCech X), IsCompact K → IsGδ K →
        K ⊆ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ →
        (measureDualVariation (StoneCech X) μ) K = 0 := by
  rw [isMeasureClass]; rfl

@[simp]
lemma mem_isMeasureClass_a {X : Type*} [TopologicalSpace X]
    {μ : MeasureDual (StoneCech X)} :
    μ ∈ isMeasureClass .a X := by
  rw [isMeasureClass]; exact Set.mem_univ μ

/-- The subspace $Q_k(X) \subseteq M(\beta X)$ for $Q \in \{M, M^+, U, U^+, P\}$ and
$k \in \{d, \beta, R, \tau, \sigma, a\}$. -/
def measureSpace (Q : FunctorClass) (k : MeasureClass) (X : Type*)
    [TopologicalSpace X] : Set (MeasureDual (StoneCech X)) :=
  match Q with
  | .M => isMeasureClass k X
  | .MPlus => isMeasureClass k X ∩ nonnegMeasures (StoneCech X)
  | .U => isMeasureClass k X ∩ unitBallMeasures (StoneCech X)
  | .UPlus => isMeasureClass k X ∩ unitBallNonnegMeasures (StoneCech X)
  | .P => isMeasureClass k X ∩ probMeasures (StoneCech X)

@[simp]
lemma measureSpace_M (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    measureSpace .M k X = isMeasureClass k X := by
  rw [measureSpace]

@[simp]
lemma measureSpace_MPlus (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    measureSpace .MPlus k X = isMeasureClass k X ∩ nonnegMeasures (StoneCech X) := by
  rw [measureSpace]

@[simp]
lemma measureSpace_U (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    measureSpace .U k X = isMeasureClass k X ∩ unitBallMeasures (StoneCech X) := by
  rw [measureSpace]

@[simp]
lemma measureSpace_UPlus (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    measureSpace .UPlus k X = isMeasureClass k X ∩ unitBallNonnegMeasures (StoneCech X) := by
  rw [measureSpace]

@[simp]
lemma measureSpace_P (k : MeasureClass) (X : Type*) [TopologicalSpace X] :
    measureSpace .P k X = isMeasureClass k X ∩ probMeasures (StoneCech X) := by
  rw [measureSpace]

end BaseSpace

/-! ### 3. Embedding, $G_\delta$-density, universal measurability, and pushforwards -/

section TopologicalEmbeddings

variable {Z : Type*} [TopologicalSpace Z]

/-- A subset $M \subseteq Z$ is *$G_\delta$-dense* in $Z$ if $M$ meets every nonempty $G_\delta$
subset of $Z$. -/
def IsGδDense (M : Set Z) : Prop :=
  ∀ G : Set Z, IsGδ G → G.Nonempty → (M ∩ G).Nonempty

@[simp]
lemma isGδDense_iff {M : Set Z} :
    IsGδDense M ↔ ∀ G : Set Z, IsGδ G → G.Nonempty → (M ∩ G).Nonempty := by
  rw [IsGδDense]

/-- Subset `A` is $C$-embedded in subspace `B` (`A ⊆ B` and `IsCEmbedded` in `B`). -/
def IsCEmbeddedIn (A B : Set Z) : Prop :=
  A ⊆ B ∧ TopologicalSpace.IsCEmbedded ((Subtype.val : B → Z) ⁻¹' A)

lemma isCEmbeddedIn_def (A B : Set Z) :
    IsCEmbeddedIn A B = (A ⊆ B ∧ TopologicalSpace.IsCEmbedded ((Subtype.val : B → Z) ⁻¹' A)) := by
  rw [IsCEmbeddedIn]

@[simp]
lemma isCEmbeddedIn_iff {A B : Set Z} :
    IsCEmbeddedIn A B ↔
      A ⊆ B ∧ TopologicalSpace.IsCEmbedded ((Subtype.val : B → Z) ⁻¹' A) := by
  rw [IsCEmbeddedIn]

/-- Subset `A` is $C^*$-embedded in subspace `B` (`A ⊆ B` and `IsCStarEmbedded` in `B`). -/
def IsCStarEmbeddedIn (A B : Set Z) : Prop :=
  A ⊆ B ∧ TopologicalSpace.IsCStarEmbedded ((Subtype.val : B → Z) ⁻¹' A)

lemma isCStarEmbeddedIn_def (A B : Set Z) :
    IsCStarEmbeddedIn A B =
      (A ⊆ B ∧ TopologicalSpace.IsCStarEmbedded ((Subtype.val : B → Z) ⁻¹' A)) := by
  rw [IsCStarEmbeddedIn]

@[simp]
lemma isCStarEmbeddedIn_iff {A B : Set Z} :
    IsCStarEmbeddedIn A B ↔
      A ⊆ B ∧ TopologicalSpace.IsCStarEmbedded ((Subtype.val : B → Z) ⁻¹' A) := by
  rw [IsCStarEmbeddedIn]

/-- Subset `A` is $G_\delta$-dense in subspace `B` (`A ⊆ B` and `IsGδDense` in `B`). -/
def IsGδDenseIn (A B : Set Z) : Prop :=
  A ⊆ B ∧ IsGδDense ((Subtype.val : B → Z) ⁻¹' A)

@[simp]
lemma isGδDenseIn_iff {A B : Set Z} :
    IsGδDenseIn A B ↔ A ⊆ B ∧ IsGδDense ((Subtype.val : B → Z) ⁻¹' A) := by
  rw [IsGδDenseIn]

end TopologicalEmbeddings

/-- A space $Z$ is *perfectly $\kappa$-normal* if the closure of every open subset is a zero set.
-/
def IsPerfectlyKappaNormal (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ U : Set Z, IsOpen U → closure U ∈ TopologicalSpace.zeroSets Z

lemma isPerfectlyKappaNormal_def (Z : Type*) [TopologicalSpace Z] :
    IsPerfectlyKappaNormal Z = ∀ U : Set Z, IsOpen U → closure U ∈ TopologicalSpace.zeroSets Z := by
  rw [IsPerfectlyKappaNormal]

@[simp]
lemma isPerfectlyKappaNormal_iff {Z : Type*} [TopologicalSpace Z] :
    IsPerfectlyKappaNormal Z ↔ ∀ U : Set Z, IsOpen U → closure U ∈ TopologicalSpace.zeroSets Z := by
  rw [IsPerfectlyKappaNormal]

section UniversalMeasurability

variable (Q : FunctorClass) (p q : MeasureClass) (X : Type*) [TopologicalSpace X]

/-- $X$ is *universally $[p, q]$-measurable* if $M_p(X) = M_q(X)$. -/
def IsUniversallyPQMeasurable : Prop := isMeasureClass p X = isMeasureClass q X

@[simp]
lemma isUniversallyPQMeasurable_iff :
    IsUniversallyPQMeasurable p q X ↔ isMeasureClass p X = isMeasureClass q X := by
  rw [IsUniversallyPQMeasurable]

/-- $X$ is *universally $p$-measurable* if $M_p(X) = M_R(X)$. -/
def IsUniversallyPMeasurable : Prop := IsUniversallyPQMeasurable p .R X

@[simp]
lemma isUniversallyPMeasurable_iff :
    IsUniversallyPMeasurable p X ↔ IsUniversallyPQMeasurable p .R X := by
  rw [IsUniversallyPMeasurable]

/-- $X$ is *universally $p$-measure zero* if $M_p(X) = M_d(X)$. -/
def IsUniversallyPMeasureZero : Prop := IsUniversallyPQMeasurable p .d X

@[simp]
lemma isUniversallyPMeasureZero_iff :
    IsUniversallyPMeasureZero p X ↔ IsUniversallyPQMeasurable p .d X := by
  rw [IsUniversallyPMeasureZero]

/-- $X$ is *universally $Q_{[p,q]}$-measurable* if $Q_p(X)$ is $C$-embedded in $Q_q(X)$. -/
def IsUniversallyQPQMeasurable : Prop :=
  IsCEmbeddedIn (measureSpace Q p X) (measureSpace Q q X)

@[simp]
lemma isUniversallyQPQMeasurable_iff :
    IsUniversallyQPQMeasurable Q p q X ↔
      IsCEmbeddedIn (measureSpace Q p X) (measureSpace Q q X) := by
  rw [IsUniversallyQPQMeasurable]

/-- $X$ is *universally $Q^*_{[p,q]}$-measurable* if $Q_p(X)$ is $C^*$-embedded in $Q_q(X)$. -/
def IsUniversallyQPQStarMeasurable : Prop :=
  IsCStarEmbeddedIn (measureSpace Q p X) (measureSpace Q q X)

@[simp]
lemma isUniversallyQPQStarMeasurable_iff :
    IsUniversallyQPQStarMeasurable Q p q X ↔
      IsCStarEmbeddedIn (measureSpace Q p X) (measureSpace Q q X) := by
  rw [IsUniversallyQPQStarMeasurable]

/-- $X$ is *universally $Q_p$-measurable* ($Q_R(X)$ $C$-embedded in $Q_p(X)$). -/
def IsUniversallyQPMeasurable : Prop := IsUniversallyQPQMeasurable Q .R p X

@[simp]
lemma isUniversallyQPMeasurable_iff :
    IsUniversallyQPMeasurable Q p X ↔ IsUniversallyQPQMeasurable Q .R p X := by
  rw [IsUniversallyQPMeasurable]

/-- $X$ is *universally $Q^*_p$-measurable* ($Q_R(X)$ $C^*$-embedded in $Q_p(X)$). -/
def IsUniversallyQPStarMeasurable : Prop := IsUniversallyQPQStarMeasurable Q .R p X

@[simp]
lemma isUniversallyQPStarMeasurable_iff :
    IsUniversallyQPStarMeasurable Q p X ↔ IsUniversallyQPQStarMeasurable Q .R p X := by
  rw [IsUniversallyQPStarMeasurable]

/-- $X$ is *universally $Q_p$-measure zero* ($Q_d(X)$ $C$-embedded in $Q_p(X)$). -/
def IsUniversallyQPMeasureZero : Prop := IsUniversallyQPQMeasurable Q .d p X

@[simp]
lemma isUniversallyQPMeasureZero_iff :
    IsUniversallyQPMeasureZero Q p X ↔ IsUniversallyQPQMeasurable Q .d p X := by
  rw [IsUniversallyQPMeasureZero]

/-- $X$ is *universally $Q^*_p$-measure zero* ($Q_d(X)$ $C^*$-embedded in $Q_p(X)$). -/
def IsUniversallyQPStarMeasureZero : Prop := IsUniversallyQPQStarMeasurable Q .d p X

@[simp]
lemma isUniversallyQPStarMeasureZero_iff :
    IsUniversallyQPStarMeasureZero Q p X ↔ IsUniversallyQPQStarMeasurable Q .d p X := by
  rw [IsUniversallyQPStarMeasureZero]

end UniversalMeasurability

section Pushforwards

/-- The continuous linear pushforward $M(f) : M(K) \to M(L)$ given by $M(f)(\mu)(h) =
\mu(h \circ f)$. -/
noncomputable def measureDualMap {K L : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] (f : C(K, L)) :
    MeasureDual K →L[ℝ] MeasureDual L where
  toLinearMap :=
    { toFun := fun μ ↦ (WeakDual.toStrongDual (𝕜 := ℝ) (E := C(L, ℝ))).symm
        ((measureDualToStrong K μ).comp
          (LinearMap.mkContinuous
            ({ toFun := fun h : C(L, ℝ) ↦ h.comp f
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } : C(L, ℝ) →ₗ[ℝ] C(K, ℝ))
            1 fun h ↦ by
              rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg h)]
              intro x
              exact ContinuousMap.norm_coe_le_norm h (f x)))
      map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
      map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }
  cont := WeakDual.continuous_of_continuous_eval fun h ↦
    WeakDual.eval_continuous (h.comp f)

@[simp]
lemma measureDualMap_apply {K L : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace L] [CompactSpace L] (f : C(K, L)) (μ : MeasureDual K) (h : C(L, ℝ)) :
    measureDualMap f μ h = μ (h.comp f) := by
  rw [measureDualMap]; rfl

/-- The continuous Stone--Čech extension $\beta f : \beta X \to \beta Y$ of $f : C(X, Y)$. -/
noncomputable def stoneCechMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(StoneCech X, StoneCech Y) :=
  ⟨stoneCechExtend (continuous_stoneCechUnit.comp f.continuous),
    continuous_stoneCechExtend (continuous_stoneCechUnit.comp f.continuous)⟩

@[simp]
lemma coe_stoneCechMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    (stoneCechMap f : StoneCech X → StoneCech Y) =
      stoneCechExtend (continuous_stoneCechUnit.comp f.continuous) := by
  rw [stoneCechMap]; rfl

@[simp]
lemma stoneCechMap_apply_unit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) :
    stoneCechMap f (stoneCechUnit x) = stoneCechUnit (f x) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp f.continuous) x

end Pushforwards

end MeasureClasses

end Papers.arxiv_2609_14414
