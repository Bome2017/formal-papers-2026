module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Blois, Ben-Hur Eidt, Paulo Lupatini,
   Osmar R. Severiano, "Shadowing phenomenon for composition operators on the Hardy space
   $H^2(\mathbb{D})$", arXiv:2603.10575, https://arxiv.org/abs/2603.10575v2, DOI:
   https://doi.org/10.4153/s000843952610280x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import PaperLib.Dynamics.LinearDynamics.Shadowing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

import PaperLib.Dynamics.LinearDynamics.HilbertShadowing
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Shadowing in Linear Dynamics

This module formalizes the general Banach-space and Hilbert-space linear dynamics background for
composition operators on Hardy spaces, proved under standard Lean axioms, reusing
`ContinuousLinearMap.rightSpectrum`, `Dynamics.HasLinearShadowing`, and
`Dynamics.hasLinearShadowing_of_disjoint_rightSpectrum`.

## Main declarations

* `Papers.arxiv_2603_10575.AreSimilar`: operator similarity $T_1 = U^{-1} T_2 U$ via a
  continuous linear equivalence $U$, preserving spectra and `ContinuousLinearMap.rightSpectrum`.
* `Papers.arxiv_2603_10575.IsPseudoOrbit`, `Papers.arxiv_2603_10575.Shadows`,
  `Papers.arxiv_2603_10575.HasPositiveShadowing`: nonnegative-integer ($\mathbb{N}_0$,
  $n \ge 0$) $\delta$-pseudo-orbits, $\varepsilon$-shadowing, and the positive shadowing
  property.
* `Papers.arxiv_2603_10575.naturalPseudoOrbit`: the partial-sum $\delta$-pseudo-orbit generated
  by a nonzero vector $x$.
* `Papers.arxiv_2603_10575.HasTwoSidedShadowing`,
  `Papers.arxiv_2603_10575.hasTwoSidedShadowing_iff_hasLinearShadowing`,
  `Papers.arxiv_2603_10575.HasTwoSidedShadowing.hasPositiveShadowing`: two-sided
  ($\mathbb{Z}$-indexed) shadowing property, its bridge to `Dynamics.HasLinearShadowing`, and its
  implication for positive shadowing.
* `Papers.arxiv_2603_10575.AreSimilar.hasPositiveShadowing_iff`: invariance of the positive
  shadowing property under operator similarity.
* `Papers.arxiv_2603_10575.restrictedInverseOn`,
  `Papers.arxiv_2603_10575.IsGeneralizedHyperbolic`: generalized hyperbolic operators on complex
  Banach spaces and their canonical right-inverse compression on the expanding summand.
* `Papers.arxiv_2603_10575.IsGeneralizedHyperbolic.hasPositiveShadowing`: every generalized
  hyperbolic operator satisfies the positive shadowing property.
* `Papers.arxiv_2603_10575.HasPositiveShadowing.disjoint_rightSpectrum`,
  `Papers.arxiv_2603_10575.HasTwoSidedShadowing.disjoint_rightSpectrum`,
  `Papers.arxiv_2603_10575.hasTwoSidedShadowing_iff_disjoint_rightSpectrum`: Pituk's
  right-spectrum characterization of shadowing on complex Hilbert spaces.

## Source correspondence

* `Arquivo_corrigido.tex` (`arXiv:2603.10575v2`), Section 2 and
  Subsection 2.1 (lines 102–169), Definitions 2.1, 2.2, 2.4 and Proposition 2.3,
  plus Theorem A (`\label{Pituk}`, lines 519–520).
-/

public section

namespace Papers.arxiv_2603_10575

open Filter Finset Set Topology
open scoped ENNReal NNReal

/-! ### Operator similarity and spectral invariance -/

section RightSpectrumAndSimilarity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Two continuous linear operators $T_1 \in \mathcal{B}(X_1)$ and $T_2 \in \mathcal{B}(X_2)$ are
*similar* if $T_1 = U^{-1} T_2 U$ for some continuous linear equivalence $U : X_1 \simeq_L X_2$. -/
@[expose] def AreSimilar {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (T₁ : X₁ →L[𝕜] X₁) (T₂ : X₂ →L[𝕜] X₂) : Prop :=
  ∃ U : X₁ ≃L[𝕜] X₂,
    T₁ = U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap

theorem areSimilar_def {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (T₁ : X₁ →L[𝕜] X₁) (T₂ : X₂ →L[𝕜] X₂) :
    AreSimilar T₁ T₂ =
      (∃ U : X₁ ≃L[𝕜] X₂,
        T₁ = U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap) :=
  rfl

@[simp]
theorem areSimilar_iff {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂} :
    AreSimilar T₁ T₂ ↔
      ∃ U : X₁ ≃L[𝕜] X₂,
        T₁ = U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap :=
  Iff.rfl

private def conjAlgEquiv {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (U : X₁ ≃L[𝕜] X₂) : (X₂ →L[𝕜] X₂) ≃ₐ[𝕜] (X₁ →L[𝕜] X₁) where
  toFun S := U.symm.toContinuousLinearMap ∘L S ∘L U.toContinuousLinearMap
  invFun R := U.toContinuousLinearMap ∘L R ∘L U.symm.toContinuousLinearMap
  left_inv S := by ext x; simp
  right_inv R := by ext x; simp
  map_mul' A B := by ext x; simp
  map_add' A B := by ext x; simp
  commutes' c := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]

/-- Powers of a conjugate continuous linear operator satisfy $(U^{-1} T_2 U)^n = U^{-1} T_2^n U$. -/
theorem conj_pow {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    (U : X₁ ≃L[𝕜] X₂) (T₂ : X₂ →L[𝕜] X₂) (n : ℕ) :
    (U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap) ^ n =
      U.symm.toContinuousLinearMap ∘L (T₂ ^ n) ∘L U.toContinuousLinearMap :=
  ((conjAlgEquiv U).map_pow T₂ n).symm

/-- Operator similarity is reflexive. -/
theorem AreSimilar.refl {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] X) : AreSimilar T T :=
  ⟨ContinuousLinearEquiv.refl 𝕜 X, by ext x; simp⟩

/-- Operator similarity is symmetric. -/
theorem AreSimilar.symm {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂} (h : AreSimilar T₁ T₂) :
    AreSimilar T₂ T₁ := by
  rcases h with ⟨U, rfl⟩
  refine ⟨U.symm, ?_⟩
  ext x
  simp

/-- Operator similarity is transitive. -/
theorem AreSimilar.trans {X₁ X₂ X₃ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    [NormedAddCommGroup X₃] [NormedSpace 𝕜 X₃]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂} {T₃ : X₃ →L[𝕜] X₃}
    (h₁₂ : AreSimilar T₁ T₂) (h₂₃ : AreSimilar T₂ T₃) :
    AreSimilar T₁ T₃ := by
  rcases h₁₂ with ⟨U₁, rfl⟩
  rcases h₂₃ with ⟨U₂, rfl⟩
  refine ⟨U₁.trans U₂, ?_⟩
  ext x
  simp

/-- Similar operators have similar $n$-th powers for every $n \in \mathbb{N}$. -/
theorem AreSimilar.pow {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂} (h : AreSimilar T₁ T₂) (n : ℕ) :
    AreSimilar (T₁ ^ n) (T₂ ^ n) := by
  rcases h with ⟨U, rfl⟩
  exact ⟨U, conj_pow U T₂ n⟩

/-- Scalar multiples of similar operators by the same scalar are similar. -/
theorem AreSimilar.smul {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂} (h : AreSimilar T₁ T₂) (c : 𝕜) :
    AreSimilar (c • T₁) (c • T₂) := by
  rcases h with ⟨U, rfl⟩
  refine ⟨U, ?_⟩
  ext x
  simp

/-- Similar operators have identical spectra. -/
theorem AreSimilar.spectrum_eq {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂} (h : AreSimilar T₁ T₂) :
    spectrum 𝕜 T₁ = spectrum 𝕜 T₂ := by
  rcases h with ⟨U, rfl⟩
  exact AlgEquiv.spectrum_eq (conjAlgEquiv U) T₂

/-- Similar operators have identical right spectra. -/
theorem AreSimilar.rightSpectrum_eq {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂} (h : AreSimilar T₁ T₂) :
    ContinuousLinearMap.rightSpectrum 𝕜 T₁ = ContinuousLinearMap.rightSpectrum 𝕜 T₂ := by
  rcases h with ⟨U, rfl⟩
  ext μ
  simp only [ContinuousLinearMap.mem_rightSpectrum_iff,
    ContinuousLinearMap.isRightInvertible_iff, not_iff_not]
  let φ := conjAlgEquiv U
  have hsub : (U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap) - μ • 1 =
      φ (T₂ - μ • 1) := by
    ext x
    simp [φ, conjAlgEquiv]
  constructor
  · rintro ⟨R₁, hR₁⟩
    refine ⟨φ.symm R₁, ?_⟩
    change (φ T₂ - μ • 1) * R₁ = 1 at hR₁
    change (T₂ - μ • 1) * φ.symm R₁ = 1
    apply φ.injective
    rw [map_mul, φ.apply_symm_apply, map_one, ← hsub]
    exact hR₁
  · rintro ⟨R₂, hR₂⟩
    refine ⟨φ R₂, ?_⟩
    change (T₂ - μ • 1) * R₂ = 1 at hR₂
    change ((U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap) - μ • 1) * φ R₂ = 1
    rw [hsub, ← map_mul, hR₂, map_one]

end RightSpectrumAndSimilarity

/-! ### Pseudo-orbits and shadowing properties -/

section PseudoOrbitsAndShadowing

/-- A sequence $(x_n)_{n \ge 0}$ in $X$ is a $\delta$-*pseudo-orbit* of $T$ if
$\|T x_n - x_{n+1}\| \le \delta$ for every $n \in \mathbb{N}_0$. -/
@[expose] def IsPseudoOrbit {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (T : X →L[𝕜] X) (δ : ℝ) (x : ℕ → X) : Prop :=
  ∀ n : ℕ, ‖T (x n) - x (n + 1)‖ ≤ δ

theorem isPseudoOrbit_def {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (T : X →L[𝕜] X) (δ : ℝ) (x : ℕ → X) :
    IsPseudoOrbit T δ x = (∀ n : ℕ, ‖T (x n) - x (n + 1)‖ ≤ δ) :=
  rfl

@[simp]
theorem isPseudoOrbit_iff {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] {T : X →L[𝕜] X} {δ : ℝ} {x : ℕ → X} :
    IsPseudoOrbit T δ x ↔ ∀ n : ℕ, ‖T (x n) - x (n + 1)‖ ≤ δ :=
  Iff.rfl

/-- The forward orbit of $z \in X$ under $T$ $\varepsilon$-*shadows* a sequence $(x_n)_{n \ge 0}$
if $\|T^n z - x_n\| \le \varepsilon$ for every $n \in \mathbb{N}_0$. -/
@[expose] def Shadows {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    (T : X →L[𝕜] X) (ε : ℝ) (x : ℕ → X) (z : X) : Prop :=
  ∀ n : ℕ, ‖(T ^ n) z - x n‖ ≤ ε

theorem shadows_def {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    (T : X →L[𝕜] X) (ε : ℝ) (x : ℕ → X) (z : X) :
    Shadows T ε x z = (∀ n : ℕ, ‖(T ^ n) z - x n‖ ≤ ε) :=
  rfl

@[simp]
theorem shadows_iff {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]
    {T : X →L[𝕜] X} {ε : ℝ} {x : ℕ → X} {z : X} :
    Shadows T ε x z ↔ ∀ n : ℕ, ‖(T ^ n) z - x n‖ ≤ ε :=
  Iff.rfl

/-- An operator $T$ has the *positive shadowing* property (indexed over
$\mathbb{N}_0 = \{0, 1, 2, \dots\}$) if for every $\varepsilon > 0$ there exists $\delta > 0$
such that every $\delta$-pseudo-orbit of $T$ is $\varepsilon$-shadowed by the orbit of some
point $z \in X$. -/
@[expose] def HasPositiveShadowing {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (T : X →L[𝕜] X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℕ → X, IsPseudoOrbit T δ x → ∃ z : X, Shadows T ε x z

theorem hasPositiveShadowing_def {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] (T : X →L[𝕜] X) :
    HasPositiveShadowing T =
      (∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℕ → X, IsPseudoOrbit T δ x → ∃ z : X, Shadows T ε x z) :=
  rfl

@[simp]
theorem hasPositiveShadowing_iff {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] {T : X →L[𝕜] X} :
    HasPositiveShadowing T ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℕ → X, IsPseudoOrbit T δ x → ∃ z : X, Shadows T ε x z :=
  Iff.rfl

/-- Criterion refuting positive shadowing: if for some $\varepsilon > 0$ and every $\delta > 0$
there exists a $\delta$-pseudo-orbit that no orbit $\varepsilon$-shadows, then $T$ fails positive
shadowing. -/
theorem not_hasPositiveShadowing_of_forall_delta {𝕜 X : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] {T : X →L[𝕜] X} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ δ : ℝ, 0 < δ → ∃ x : ℕ → X, IsPseudoOrbit T δ x ∧
      ∀ z : X, ∃ n : ℕ, ε < ‖(T ^ n) z - x n‖) :
    ¬ HasPositiveShadowing T := by
  intro hT
  obtain ⟨δ, hδ, hshad⟩ := hT ε hε
  obtain ⟨x, hx, hbad⟩ := h δ hδ
  obtain ⟨z, hz⟩ := hshad x hx
  obtain ⟨n, hlt⟩ := hbad z
  exact (hz n).not_gt hlt

/-- The natural $\delta$-pseudo-orbit generated by $x \in X$ under a complex linear operator $T$,
defined by $x_n = (\delta / \|x\|) \sum_{j=0}^{n-1} T^j x$. -/
@[expose] noncomputable def naturalPseudoOrbit {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (T : X →L[ℂ] X) (δ : ℝ) (x : X) (n : ℕ) : X :=
  ((δ / ‖x‖ : ℝ) : ℂ) • ∑ j ∈ Finset.range n, (T ^ j) x

theorem naturalPseudoOrbit_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (δ : ℝ) (x : X) :
    naturalPseudoOrbit T δ x =
      fun n ↦ ((δ / ‖x‖ : ℝ) : ℂ) • ∑ j ∈ Finset.range n, (T ^ j) x :=
  rfl

@[simp]
theorem naturalPseudoOrbit_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (δ : ℝ) (x : X) (n : ℕ) :
    naturalPseudoOrbit T δ x n = ((δ / ‖x‖ : ℝ) : ℂ) • ∑ j ∈ Finset.range n, (T ^ j) x :=
  rfl

/-- At $n = 1$, the natural $\delta$-pseudo-orbit equals $(\delta / \|x\|) x$. -/
theorem naturalPseudoOrbit_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (δ : ℝ) (x : X) :
    naturalPseudoOrbit T δ x 1 = ((δ / ‖x‖ : ℝ) : ℂ) • x := by
  simp

/-- When $\|x\| = 1$, the natural $\delta$-pseudo-orbit simplifies to
$\delta \sum_{j=0}^{n-1} T^j x$. -/
theorem naturalPseudoOrbit_of_norm_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (δ : ℝ) {x : X} (hx : ‖x‖ = 1) (n : ℕ) :
    naturalPseudoOrbit T δ x n = (δ : ℂ) • ∑ j ∈ Finset.range n, (T ^ j) x := by
  simp [hx]

/-- The natural $\delta$-pseudo-orbit satisfies the telescoping step identity
$T x_n = x_{n+1} - x_1$ for every $n \in \mathbb{N}$. -/
theorem map_naturalPseudoOrbit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (δ : ℝ) (x : X) (n : ℕ) :
    T (naturalPseudoOrbit T δ x n) =
      naturalPseudoOrbit T δ x (n + 1) - naturalPseudoOrbit T δ x 1 := by
  simp only [naturalPseudoOrbit_apply, map_smul, map_sum, Finset.range_one,
    Finset.sum_singleton, pow_zero, one_apply_eq_self]
  rw [Finset.sum_range_succ', pow_zero, one_apply_eq_self, smul_add,
    add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', mul_apply_eq_comp]

/-- Every step defect $\|T x_n - x_{n+1}\|$ of the natural $\delta$-pseudo-orbit generated by a
nonzero vector $x$ equals $\delta$. -/
theorem norm_map_naturalPseudoOrbit_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {δ : ℝ} {x : X} (hx : x ≠ 0) (hδ : 0 < δ) (n : ℕ) :
    ‖T (naturalPseudoOrbit T δ x n) - naturalPseudoOrbit T δ x (n + 1)‖ = δ := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [map_naturalPseudoOrbit, sub_sub_cancel_left, norm_neg, naturalPseudoOrbit_one, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (div_pos hδ hxnorm).le, div_mul_cancel₀ _ hxnorm.ne']

/-- For any nonzero $x \in X$ and $\delta > 0$, `naturalPseudoOrbit T δ x` is a $\delta$-pseudo-
orbit of $T$. -/
theorem isPseudoOrbit_naturalPseudoOrbit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {δ : ℝ} {x : X} (hx : x ≠ 0) (hδ : 0 < δ) :
    IsPseudoOrbit T δ (naturalPseudoOrbit T δ x) := by
  intro n
  exact (norm_map_naturalPseudoOrbit_sub T hx hδ n).le

/-- Two-sided ($\mathbb{Z}$-indexed) shadowing property for an invertible continuous linear
operator $U : X \simeq_L X$. -/
@[expose] def HasTwoSidedShadowing {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (U : X ≃L[𝕜] X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℤ → X, (∀ n : ℤ, ‖U (x n) - x (n + 1)‖ ≤ δ) →
      ∃ z : X, ∀ n : ℤ, ‖(U ^ n) z - x n‖ ≤ ε

theorem hasTwoSidedShadowing_def {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (U : X ≃L[𝕜] X) :
    HasTwoSidedShadowing U =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℤ → X, (∀ n : ℤ, ‖U (x n) - x (n + 1)‖ ≤ δ) →
          ∃ z : X, ∀ n : ℤ, ‖(U ^ n) z - x n‖ ≤ ε) :=
  rfl

@[simp]
theorem hasTwoSidedShadowing_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {U : X ≃L[𝕜] X} :
    HasTwoSidedShadowing U ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℤ → X, (∀ n : ℤ, ‖U (x n) - x (n + 1)‖ ≤ δ) →
          ∃ z : X, ∀ n : ℤ, ‖(U ^ n) z - x n‖ ≤ ε :=
  Iff.rfl

/-- On a normed space, two-sided $\mathbb{Z}$-indexed shadowing coincides with
`Dynamics.HasLinearShadowing`. -/
theorem hasTwoSidedShadowing_iff_hasLinearShadowing {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (U : X ≃L[𝕜] X) :
    HasTwoSidedShadowing U ↔ Dynamics.HasLinearShadowing U := by
  rw [hasTwoSidedShadowing_iff, Dynamics.hasLinearShadowing_iff]
  constructor
  · intro h V hV
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨δ, hδ, hshad⟩ := h (r / 2) (half_pos hr)
    refine ⟨Metric.closedBall 0 δ, Metric.closedBall_mem_nhds 0 hδ, fun x hx ↦ ?_⟩
    have hx' : ∀ n : ℤ, ‖U (x n) - x (n + 1)‖ ≤ δ := fun n ↦ by
      have hmem : x (n + 1) - U (x n) ∈ Metric.closedBall (0 : X) δ := hx n
      rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev] at hmem
      exact hmem
    obtain ⟨z, hz⟩ := hshad x hx'
    refine ⟨z, fun n ↦ hrV ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_sub_rev]
    exact (hz n).trans_lt (half_lt_self hr)
  · intro h ε hε
    obtain ⟨U', hU', hshad⟩ := h (Metric.ball (0 : X) ε) (Metric.ball_mem_nhds 0 hε)
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU'
    refine ⟨r / 2, half_pos hr, fun x hx ↦ ?_⟩
    have hx' : Dynamics.IsLinearPseudoTrajectory U U' x := fun n ↦ by
      apply hrU
      rw [Metric.mem_ball, dist_zero_right, norm_sub_rev]
      exact (hx n).trans_lt (half_lt_self hr)
    obtain ⟨z, hz⟩ := hshad x hx'
    refine ⟨z, fun n ↦ ?_⟩
    have hmem : x n - (U ^ n) z ∈ Metric.ball (0 : X) ε := hz n
    rw [Metric.mem_ball, dist_zero_right, norm_sub_rev] at hmem
    exact hmem.le

private lemma toContinuousLinearMap_pow_apply {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X]
    [AddCommMonoid X] [Module 𝕜 X] (U : X ≃L[𝕜] X) (k : ℕ) (z : X) :
    (U.toContinuousLinearMap ^ k) z = (U ^ k) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
    rfl

/-- Every invertible operator with the two-sided shadowing property also has the positive shadowing
property. -/
theorem HasTwoSidedShadowing.hasPositiveShadowing {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {U : X ≃L[𝕜] X}
    (h : HasTwoSidedShadowing U) :
    HasPositiveShadowing U.toContinuousLinearMap := by
  intro ε hε
  obtain ⟨δ, hδ, hshad⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  let y : ℤ → X := fun n ↦ if 0 ≤ n then x n.toNat else (U ^ n) (x 0)
  have hy : ∀ n : ℤ, ‖U (y n) - y (n + 1)‖ ≤ δ := by
    intro n
    by_cases hn0 : 0 ≤ n
    · have hn1 : 0 ≤ n + 1 := by omega
      have hnat : (n + 1).toNat = n.toNat + 1 := by omega
      simp only [y, hn0, hn1, ↓reduceIte, hnat]
      exact hx n.toNat
    · by_cases hnm1 : n = -1
      · subst hnm1
        have h1 : ¬ (0 ≤ (-1 : ℤ)) := by omega
        have h2 : (0 : ℤ) ≤ (-1 : ℤ) + 1 := by omega
        have hnat0 : ((-1 : ℤ) + 1).toNat = 0 := rfl
        simp only [y, h1, h2, ↓reduceIte, hnat0, zpow_neg_one]
        change ‖U (U.symm (x 0)) - x 0‖ ≤ δ
        simp [hδ.le]
      · have hlt : n + 1 < 0 := by omega
        have h2 : ¬ (0 ≤ n + 1) := not_le.mpr hlt
        simp only [y, hn0, h2, ↓reduceIte]
        have hmul : U ((U ^ n) (x 0)) = (U ^ (n + 1)) (x 0) := by
          change (U * U ^ n) (x 0) = (U ^ (n + 1)) (x 0)
          rw [← zpow_one_add, add_comm 1 n]
        rw [hmul, sub_self, norm_zero]
        exact hδ.le
  obtain ⟨z, hz⟩ := hshad y hy
  refine ⟨z, fun k ↦ ?_⟩
  have hkZ : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  have hyk : y (k : ℤ) = x k := by simp [y, hkZ]
  rw [toContinuousLinearMap_pow_apply, ← zpow_natCast, ← hyk]
  exact hz (k : ℤ)

/-! ### Similarity invariance of positive shadowing -/

private theorem hasPositiveShadowing_of_areSimilar {𝕜 X₁ X₂ : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂}
    (hsim : AreSimilar T₁ T₂) (h₁ : HasPositiveShadowing T₁) :
    HasPositiveShadowing T₂ := by
  rcases hsim with ⟨U, rfl⟩
  intro ε hε
  let c₁ : ℝ := max ‖U.toContinuousLinearMap‖ 1
  let c₂ : ℝ := max ‖U.symm.toContinuousLinearMap‖ 1
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨δ₁, hδ₁, hshad₁⟩ := h₁ (ε / c₁) (div_pos hε hc₁)
  refine ⟨δ₁ / c₂, div_pos hδ₁ hc₂, fun y hy ↦ ?_⟩
  let x : ℕ → X₁ := fun n ↦ U.symm (y n)
  have hx : IsPseudoOrbit (U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap) δ₁ x := by
    intro n
    have heq : (U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap) (x n) - x (n + 1) =
        U.symm.toContinuousLinearMap (T₂ (y n) - y (n + 1)) := by
      simp [x, map_sub]
    rw [heq]
    calc
      ‖U.symm.toContinuousLinearMap (T₂ (y n) - y (n + 1))‖
          ≤ ‖U.symm.toContinuousLinearMap‖ * ‖T₂ (y n) - y (n + 1)‖ :=
        U.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ c₂ * (δ₁ / c₂) := by
        gcongr
        · exact le_max_left _ _
        · exact hy n
      _ = δ₁ := mul_div_cancel₀ δ₁ hc₂.ne'
  obtain ⟨z₁, hz₁⟩ := hshad₁ x hx
  refine ⟨U z₁, fun n ↦ ?_⟩
  have hpow : (T₂ ^ n) (U z₁) - y n =
      U.toContinuousLinearMap
        (((U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap) ^ n) z₁ - x n) := by
    rw [conj_pow U T₂ n]
    simp [x, map_sub]
  rw [hpow]
  calc
    ‖U.toContinuousLinearMap
        (((U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap) ^ n) z₁ - x n)‖
        ≤ ‖U.toContinuousLinearMap‖ *
            ‖((U.symm.toContinuousLinearMap ∘L T₂ ∘L U.toContinuousLinearMap) ^ n) z₁ - x n‖ :=
      U.toContinuousLinearMap.le_opNorm _
    _ ≤ c₁ * (ε / c₁) := by
      gcongr
      · exact le_max_left _ _
      · exact hz₁ n
    _ = ε := mul_div_cancel₀ ε hc₁.ne'

/-- Similar continuous linear operators satisfy the positive shadowing property simultaneously. -/
theorem AreSimilar.hasPositiveShadowing_iff {𝕜 X₁ X₂ : Type*}
    [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [NormedAddCommGroup X₂] [NormedSpace 𝕜 X₂]
    {T₁ : X₁ →L[𝕜] X₁} {T₂ : X₂ →L[𝕜] X₂} (h : AreSimilar T₁ T₂) :
    HasPositiveShadowing T₁ ↔ HasPositiveShadowing T₂ :=
  ⟨hasPositiveShadowing_of_areSimilar h, hasPositiveShadowing_of_areSimilar h.symm⟩

end PseudoOrbitsAndShadowing

/-! ### Generalized hyperbolic operators and Bernardes–Messaoudi shadowing -/

section GeneralizedHyperbolic

private lemma range_domRestrict_eq_image {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (N : Submodule ℂ X) :
    Set.range (T.domRestrict N) = T '' (N : Set X) := by
  ext y
  simp

/-- Given a closed subspace $N$ of a complex Banach space $X$ on which $T$ is injective, $T(N)$ is
closed, and $N \subseteq T(N)$, the restricted inverse $(T|_N)^{-1}|_N : N \to N$ as a continuous
linear map obtained via Banach's open mapping theorem. -/
noncomputable def restrictedInverseOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) (N : Submodule ℂ X)
    (hN : IsClosed (N : Set X)) (hinj : Set.InjOn T (N : Set X))
    (hTN : IsClosed (T '' (N : Set X))) (hsub : (N : Set X) ⊆ T '' (N : Set X)) :
    N →L[ℂ] N :=
  have : CompleteSpace N := hN.completeSpace_coe
  have hinj' : Function.Injective (T.domRestrict N) := by
    rwa [ContinuousLinearMap.coe_domRestrict, ← Set.injOn_iff_injective]
  have hclo' : IsClosed (Set.range (T.domRestrict N)) := by
    rwa [range_domRestrict_eq_image]
  have hmem : ∀ y : N, (N.subtypeL y : X) ∈ LinearMap.range (T.domRestrict N).toLinearMap := by
    intro y
    change (y : X) ∈ Set.range (T.domRestrict N)
    rw [range_domRestrict_eq_image]
    exact hsub y.2
  ((T.domRestrict N).equivRange hinj' hclo').symm.toContinuousLinearMap ∘L
    N.subtypeL.codRestrict (LinearMap.range (T.domRestrict N).toLinearMap) hmem

@[simp]
theorem map_restrictedInverseOn_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) (N : Submodule ℂ X)
    (hN : IsClosed (N : Set X)) (hinj : Set.InjOn T (N : Set X))
    (hTN : IsClosed (T '' (N : Set X))) (hsub : (N : Set X) ⊆ T '' (N : Set X)) (y : N) :
    T (restrictedInverseOn T N hN hinj hTN hsub y) = y := by
  have : CompleteSpace N := hN.completeSpace_coe
  have hinj' : Function.Injective (T.domRestrict N) := by
    rwa [ContinuousLinearMap.coe_domRestrict, ← Set.injOn_iff_injective]
  have hclo' : IsClosed (Set.range (T.domRestrict N)) := by
    rwa [range_domRestrict_eq_image]
  have hmem : ∀ z : N, (N.subtypeL z : X) ∈ LinearMap.range (T.domRestrict N).toLinearMap := by
    intro z
    change (z : X) ∈ Set.range (T.domRestrict N)
    rw [range_domRestrict_eq_image]
    exact hsub z.2
  let e := (T.domRestrict N).equivRange hinj' hclo'
  let y' : LinearMap.range (T.domRestrict N).toLinearMap := ⟨(y : X), hmem y⟩
  change (T.domRestrict N) (e.symm y') = (y : X)
  have he : e (e.symm y') = y' := e.apply_symm_apply y'
  exact congrArg Subtype.val he

/-- Any continuous linear right inverse $V : N \to N$ of $T$ on $N$ coincides with
`restrictedInverseOn`. -/
theorem restrictedInverseOn_eq_of_rightInverse {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (T : X →L[ℂ] X) (N : Submodule ℂ X)
    (hN : IsClosed (N : Set X)) (hinj : Set.InjOn T (N : Set X))
    (hTN : IsClosed (T '' (N : Set X))) (hsub : (N : Set X) ⊆ T '' (N : Set X))
    (V : N →L[ℂ] N) (hV : ∀ y : N, T (V y) = y) :
    restrictedInverseOn T N hN hinj hTN hsub = V := by
  ext y
  exact hinj (restrictedInverseOn T N hN hinj hTN hsub y).2 (V y).2 <| by
    rw [map_restrictedInverseOn_apply, hV]

/-- A continuous linear operator $T$ on a complex Banach space $X$ is *generalized hyperbolic* if
$X$ decomposes as a direct sum $M \oplus N$ of closed subspaces such that:
(1) $T(M) \subseteq M$ and $r(T|_M) < 1$;
(2) $T|_N : N \to T(N)$ is bijective, $T(N)$ is closed, $N \subseteq T(N)$, and
$r((T|_N)^{-1}|_N) < 1$. -/
@[expose] def IsGeneralizedHyperbolic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) : Prop :=
  ∃ M N : Submodule ℂ X,
    ∃ (_hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X)),
      IsCompl M N ∧
      (∃ hM_inv : ∀ x ∈ M, T x ∈ M, spectralRadius ℂ (T.restrict hM_inv) < 1) ∧
      (∃ (hinj : Set.InjOn T (N : Set X)) (hTN : IsClosed (T '' (N : Set X)))
          (hsub : (N : Set X) ⊆ T '' (N : Set X)),
        spectralRadius ℂ (restrictedInverseOn T N hN_closed hinj hTN hsub) < 1)

theorem isGeneralizedHyperbolic_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →L[ℂ] X) :
    IsGeneralizedHyperbolic T =
      (∃ M N : Submodule ℂ X,
        ∃ (_hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X)),
          IsCompl M N ∧
          (∃ hM_inv : ∀ x ∈ M, T x ∈ M, spectralRadius ℂ (T.restrict hM_inv) < 1) ∧
          (∃ (hinj : Set.InjOn T (N : Set X)) (hTN : IsClosed (T '' (N : Set X)))
              (hsub : (N : Set X) ⊆ T '' (N : Set X)),
            spectralRadius ℂ (restrictedInverseOn T N hN_closed hinj hTN hsub) < 1)) :=
  rfl

@[simp]
theorem isGeneralizedHyperbolic_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {T : X →L[ℂ] X} :
    IsGeneralizedHyperbolic T ↔
      ∃ M N : Submodule ℂ X,
        ∃ (_hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X)),
          IsCompl M N ∧
          (∃ hM_inv : ∀ x ∈ M, T x ∈ M, spectralRadius ℂ (T.restrict hM_inv) < 1) ∧
          (∃ (hinj : Set.InjOn T (N : Set X)) (hTN : IsClosed (T '' (N : Set X)))
              (hsub : (N : Set X) ⊆ T '' (N : Set X)),
            spectralRadius ℂ (restrictedInverseOn T N hN_closed hinj hTN hsub) < 1) :=
  Iff.rfl

/-- Constructor for `IsGeneralizedHyperbolic` from an explicit continuous linear right inverse
$V : N \to N$ satisfying $T(V y) = y$ and $r(V) < 1$. -/
theorem IsGeneralizedHyperbolic.of_rightInverse {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X}
    (M N : Submodule ℂ X) (hM_closed : IsClosed (M : Set X)) (hN_closed : IsClosed (N : Set X))
    (hCompl : IsCompl M N) (hM_inv : ∀ x ∈ M, T x ∈ M)
    (hrM : spectralRadius ℂ (T.restrict hM_inv) < 1)
    (hinj : Set.InjOn T (N : Set X)) (hTN : IsClosed (T '' (N : Set X)))
    (V : N →L[ℂ] N) (hV : ∀ y : N, T (V y) = y) (hrV : spectralRadius ℂ V < 1) :
    IsGeneralizedHyperbolic T := by
  have hsub : (N : Set X) ⊆ T '' (N : Set X) := fun y hy ↦
    ⟨(V ⟨y, hy⟩ : X), (V ⟨y, hy⟩).2, hV ⟨y, hy⟩⟩
  refine ⟨M, N, hM_closed, hN_closed, hCompl, ⟨hM_inv, hrM⟩, ⟨hinj, hTN, hsub, ?_⟩⟩
  rwa [restrictedInverseOn_eq_of_rightInverse T N hN_closed hinj hTN hsub V hV]

/-- Upper bound on the spectral radius of a complex Banach-space operator from geometric bounds on
positive power norms $\|A^n\| \le C r^n$ ($n \ge 1$). -/
theorem spectralRadius_le_of_norm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) {C r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n : ℕ, 1 ≤ n → ‖A ^ n‖ ≤ C * r ^ n) :
    spectralRadius ℂ A ≤ ENNReal.ofReal r := by
  rw [spectrum.spectralRadius_eq_gelfandRadius]
  refine ENNReal.ofReal_le_ofReal (gelfandRadius_le_of_bound (C := max C ‖(1 : E →L[ℂ] E)‖) hr ?_)
  intro n
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact (h n (Nat.one_le_iff_ne_zero.mpr hn0)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr n))

private lemma exists_norm_pow_le_of_spectralRadius_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (hA : spectralRadius ℂ A < 1) :
    ∃ C > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ n : ℕ, ‖A ^ n‖ ≤ C * r ^ n := by
  have hg : gelfandRadius A < 1 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one] at hA
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hA
  have hgnn : 0 ≤ gelfandRadius A := gelfandRadius_nonneg A
  let r : ℝ := (gelfandRadius A + 1) / 2
  have hr_gt : gelfandRadius A < r := by dsimp [r]; linarith
  obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hr_gt
  exact ⟨C, hC, r, by dsimp [r]; linarith, by dsimp [r]; linarith, hpow⟩

private lemma coe_restrict_pow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) {M : Submodule ℂ X} (hM : ∀ x ∈ M, T x ∈ M) (k : ℕ) (m : M) :
    (((T.restrict hM) ^ k) m : X) = (T ^ k) (m : X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp,
      ContinuousLinearMap.coe_restrict_apply, ih, mul_apply_eq_comp]

/-- Every generalized hyperbolic operator on a complex Banach space satisfies the positive
shadowing property (Bernardes–Messaoudi). -/
theorem IsGeneralizedHyperbolic.hasPositiveShadowing {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X}
    (hT : IsGeneralizedHyperbolic T) : HasPositiveShadowing T := by
  rcases hT with ⟨M, N, hM_closed, hN_closed, hCompl, ⟨hM_inv, hrM⟩, ⟨hinj, hTN, hsub, hrN⟩⟩
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have : CompleteSpace N := hN_closed.completeSpace_coe
  have hTop : M.IsTopCompl N := Submodule.IsCompl.isTopCompl_of_isClosed hCompl hM_closed hN_closed
  let PM : X →L[ℂ] M := M.projectionOntoL N hTop
  let PN : X →L[ℂ] N := N.projectionOntoL M hTop.symm
  let TM : M →L[ℂ] M := T.restrict hM_inv
  let SN : N →L[ℂ] N := restrictedInverseOn T N hN_closed hinj hTN hsub
  obtain ⟨CM, hCM, rM, hrM0, hrM1, hpowM⟩ := exists_norm_pow_le_of_spectralRadius_lt_one TM hrM
  obtain ⟨CN, hCN, rN, hrN0, hrN1, hpowN⟩ := exists_norm_pow_le_of_spectralRadius_lt_one SN hrN
  intro ε hε
  have h1rM : 0 < 1 - rM := sub_pos.mpr hrM1
  have h1rN : 0 < 1 - rN := sub_pos.mpr hrN1
  let B : ℝ := CM * (1 - rM)⁻¹ * ‖PM‖ + CN * (1 - rN)⁻¹ * ‖PN‖ + 1
  have hB : 0 < B := by positivity
  let δ : ℝ := ε / B
  have hδ : 0 < δ := div_pos hε hB
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  let d : ℕ → X := fun k ↦ T (y k) - y (k + 1)
  have hd : ∀ k : ℕ, ‖d k‖ ≤ δ := fun k ↦ hy k
  let uM : ℕ → M := fun k ↦ ∑ j ∈ Finset.range k, (TM ^ (k - 1 - j)) (PM (d j))
  let g : ℕ → ℕ → N := fun k j ↦ (SN ^ (j + 1)) (PN (d (k + j)))
  have hg_bound : ∀ k j : ℕ, ‖g k j‖ ≤ (CN * ‖PN‖ * δ) * rN ^ j := by
    intro k j
    calc
      ‖g k j‖ ≤ ‖SN ^ (j + 1)‖ * ‖PN (d (k + j))‖ := (SN ^ (j + 1)).le_opNorm _
      _ ≤ (CN * rN ^ (j + 1)) * (‖PN‖ * δ) := by
        gcongr
        · exact hpowN (j + 1)
        · exact (PN.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hd (k + j)) (norm_nonneg PN))
      _ ≤ (CN * rN ^ j) * (‖PN‖ * δ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCN.le) (by positivity)
        exact pow_le_pow_of_le_one hrN0.le hrN1.le (Nat.le_succ j)
      _ = (CN * ‖PN‖ * δ) * rN ^ j := by ring
  have hg_sum_norm : ∀ k : ℕ, Summable (fun j : ℕ ↦ ‖g k j‖) := fun k ↦
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hg_bound k)
      ((summable_geometric_of_lt_one hrN0.le hrN1).mul_left _)
  have hg_sum : ∀ k : ℕ, Summable (g k) := fun k ↦ (hg_sum_norm k).of_norm
  let uN : ℕ → N := fun k ↦ -∑' j : ℕ, g k j
  have huM_step : ∀ k : ℕ, uM (k + 1) = TM (uM k) + PM (d k) := by
    intro k
    simp only [uM, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_apply_eq_self, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsub_eq : k - j = (k - 1 - j) + 1 := by omega
    rw [hsub_eq, pow_succ', mul_apply_eq_comp]
  have huN_step : ∀ k : ℕ, (uN (k + 1) : X) = T (uN k : X) + (PN (d k) : X) := by
    intro k
    have hmap : T (uN k : X) = -∑' j : ℕ, (T.domRestrict N) (g k j) := by
      change (T.domRestrict N) (uN k) = _
      rw [map_neg, (T.domRestrict N).map_tsum (hg_sum k)]
    have hterm : ∀ j : ℕ, (T.domRestrict N) (g k j) = ((SN ^ j) (PN (d (k + j))) : X) := by
      intro j
      simp only [g, pow_succ', mul_apply_eq_comp,
        ContinuousLinearMap.domRestrict_apply]
      exact map_restrictedInverseOn_apply T N hN_closed hinj hTN hsub _
    simp_rw [hterm] at hmap
    have htail_sum : Summable (fun j : ℕ ↦ ((SN ^ j) (PN (d (k + j))) : X)) := by
      have := (hg_sum k).mapL (T.domRestrict N)
      simpa only [Function.comp_def, hterm] using this
    rw [htail_sum.tsum_eq_zero_add] at hmap
    have hshift : (∑' j : ℕ, ((SN ^ (j + 1)) (PN (d (k + (j + 1)))) : X)) =
        -(uN (k + 1) : X) := by
      have hcoe := N.subtypeL.map_tsum (hg_sum (k + 1))
      simp only [Submodule.coe_subtypeL, Submodule.coe_subtype] at hcoe
      simp only [uN, Submodule.coe_neg, neg_neg]
      rw [hcoe]
      refine tsum_congr fun j ↦ ?_
      simp [g, Nat.add_assoc, Nat.add_comm 1 j]
    simp only [pow_zero, one_apply_eq_self, Nat.add_zero] at hmap
    rw [hshift] at hmap
    rw [hmap]
    abel
  let e : ℕ → X := fun k ↦ (uM k : X) + (uN k : X)
  have he_step : ∀ k : ℕ, e (k + 1) = T (e k) + d k := by
    intro k
    have hproj : (PM (d k) : X) + (PN (d k) : X) = d k :=
      M.projectionL_add_projectionL_eq_self hTop (d k)
    calc
      e (k + 1) = (uM (k + 1) : X) + (uN (k + 1) : X) := rfl
      _ = (T (uM k : X) + (PM (d k) : X)) + (T (uN k : X) + (PN (d k) : X)) := by
        rw [huM_step k, Submodule.coe_add, ContinuousLinearMap.coe_restrict_apply, huN_step k]
      _ = (T (uM k : X) + T (uN k : X)) + ((PM (d k) : X) + (PN (d k) : X)) := by abel
      _ = T (e k) + d k := by rw [← map_add, hproj]
  let w : X := y 0 + e 0
  have hw_eq : ∀ k : ℕ, (T ^ k) w - y k = e k := by
    intro k
    induction k with
    | zero => simp [w]
    | succ k ih =>
      have hk : (T ^ k) w = e k + y k := sub_eq_iff_eq_add.mp ih
      rw [pow_succ', mul_apply_eq_comp, hk, map_add, he_step k]
      simp only [d]
      abel
  refine ⟨w, fun k ↦ ?_⟩
  rw [hw_eq k]
  have huM_norm : ‖(uM k : X)‖ ≤ CM * (1 - rM)⁻¹ * ‖PM‖ * δ := by
    rw [Submodule.norm_coe]
    calc
      ‖uM k‖ ≤ ∑ j ∈ Finset.range k, ‖(TM ^ (k - 1 - j)) (PM (d j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range k, (CM * ‖PM‖ * δ) * rM ^ (k - 1 - j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc
          ‖(TM ^ (k - 1 - j)) (PM (d j))‖
              ≤ ‖TM ^ (k - 1 - j)‖ * ‖PM (d j)‖ := (TM ^ (k - 1 - j)).le_opNorm _
          _ ≤ (CM * rM ^ (k - 1 - j)) * (‖PM‖ * δ) := by
            gcongr
            · exact hpowM _
            · exact (PM.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hd j) (norm_nonneg PM))
          _ = (CM * ‖PM‖ * δ) * rM ^ (k - 1 - j) := by ring
      _ = ∑ j ∈ Finset.range k, (CM * ‖PM‖ * δ) * rM ^ j :=
        Finset.sum_range_reflect (fun j ↦ (CM * ‖PM‖ * δ) * rM ^ j) k
      _ ≤ ∑' j : ℕ, (CM * ‖PM‖ * δ) * rM ^ j :=
        ((summable_geometric_of_lt_one hrM0.le hrM1).mul_left _).sum_le_tsum (Finset.range k)
          (fun _ _ ↦ by positivity)
      _ = (CM * ‖PM‖ * δ) * (1 - rM)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hrM0.le hrM1]
      _ = CM * (1 - rM)⁻¹ * ‖PM‖ * δ := by ring
  have huN_norm : ‖(uN k : X)‖ ≤ CN * (1 - rN)⁻¹ * ‖PN‖ * δ := by
    rw [Submodule.norm_coe, norm_neg]
    calc
      ‖∑' j : ℕ, g k j‖ ≤ ∑' j : ℕ, ‖g k j‖ := norm_tsum_le_tsum_norm (hg_sum_norm k)
      _ ≤ ∑' j : ℕ, (CN * ‖PN‖ * δ) * rN ^ j :=
        (hg_sum_norm k).tsum_le_tsum (hg_bound k)
          ((summable_geometric_of_lt_one hrN0.le hrN1).mul_left _)
      _ = (CN * ‖PN‖ * δ) * (1 - rN)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hrN0.le hrN1]
      _ = CN * (1 - rN)⁻¹ * ‖PN‖ * δ := by ring
  calc
    ‖e k‖ ≤ ‖(uM k : X)‖ + ‖(uN k : X)‖ := norm_add_le _ _
    _ ≤ CM * (1 - rM)⁻¹ * ‖PM‖ * δ + CN * (1 - rN)⁻¹ * ‖PN‖ * δ := add_le_add huM_norm huN_norm
    _ ≤ B * δ := by
      have : CM * (1 - rM)⁻¹ * ‖PM‖ * δ + CN * (1 - rN)⁻¹ * ‖PN‖ * δ + δ = B * δ := by
        simp only [B]; ring
      linarith
    _ = ε := mul_div_cancel₀ ε hB.ne'

end GeneralizedHyperbolic

/-! ### Pituk's right-spectrum characterization -/

section PitukTheoremA

open scoped InnerProduct InnerProductSpace

private lemma isRightInvertible_of_adjoint_norm_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} {c : ℝ} (hc : 0 < c)
    (hbound : ∀ y : H, c * ‖y‖ ≤ ‖(A†) y‖) : A.IsRightInvertible := by
  let P : H →L[ℂ] H := A.comp (A†)
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hP_bound : ∀ y : H, c ^ 2 * ‖y‖ ≤ ‖P y‖ := by
    intro y
    by_cases hy0 : y = 0
    · subst hy0
      rw [norm_zero, mul_zero, map_zero, norm_zero]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have h1 : c * ‖y‖ ≤ ‖(A†) y‖ := hbound y
      have hinner : ((‖(A†) y‖ ^ 2 : ℝ) : ℂ) = ⟪y, P y⟫_ℂ := by
        calc
          ((‖(A†) y‖ ^ 2 : ℝ) : ℂ) = ⟪(A†) y, (A†) y⟫_ℂ := by
            simp [inner_self_eq_norm_sq_to_K]
          _ = ⟪y, P y⟫_ℂ := ContinuousLinearMap.adjoint_inner_left A ((A†) y) y
      have hcs : ‖(A†) y‖ ^ 2 ≤ ‖y‖ * ‖P y‖ := by
        have hre : ‖(A†) y‖ ^ 2 = (⟪y, P y⟫_ℂ).re := by
          rw [← hinner, Complex.ofReal_re]
        rw [hre]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm y (P y))
      have hsq : (c ^ 2 * ‖y‖) * ‖y‖ ≤ ‖P y‖ * ‖y‖ := by
        calc
          (c ^ 2 * ‖y‖) * ‖y‖ = (c * ‖y‖) * (c * ‖y‖) := by ring
          _ ≤ ‖(A†) y‖ * ‖(A†) y‖ := mul_le_mul h1 h1 (by positivity) (norm_nonneg _)
          _ = ‖(A†) y‖ ^ 2 := (sq _).symm
          _ ≤ ‖y‖ * ‖P y‖ := hcs
          _ = ‖P y‖ * ‖y‖ := mul_comm _ _
      exact le_of_mul_le_mul_right hsq hyn
  have hinj : Function.Injective P := by
    intro x y hxy
    have hdiff : c ^ 2 * ‖x - y‖ ≤ ‖P (x - y)‖ := hP_bound (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at hdiff
    have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  have hclo : IsClosed (P.range : Set H) := by
    refine isSeqClosed_iff_isClosed.mp fun {u} {z} hu hz ↦ ?_
    choose x hx using fun n ↦ LinearMap.mem_range.mp (hu n)
    have hcauch : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hz_cauch : CauchySeq u := hz.cauchySeq
      rw [Metric.cauchySeq_iff] at hz_cauch
      obtain ⟨N, hN⟩ := hz_cauch (c ^ 2 * ε) (mul_pos hc2 hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hxm : P (x m) = u m := hx m
      have hxn : P (x n) = u n := hx n
      have hlt : c ^ 2 * ‖x m - x n‖ < c ^ 2 * ε := by
        calc
          c ^ 2 * ‖x m - x n‖ ≤ ‖P (x m - x n)‖ := hP_bound (x m - x n)
          _ = dist (u m) (u n) := by rw [map_sub, hxm, hxn, dist_eq_norm]
          _ < c ^ 2 * ε := hN m hm n hn
      exact lt_of_mul_lt_mul_left hlt hc2.le
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauch
    have hPy : Tendsto u atTop (𝓝 (P y)) :=
      (P.continuous.tendsto y |>.comp hy).congr fun n ↦ hx n
    rw [tendsto_nhds_unique hz hPy]
    exact ⟨y, rfl⟩
  have horth : P.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hPz : ⟪z, P z⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ z).mp hz (P z) ⟨z, rfl⟩)
    have hinner : ((‖(A†) z‖ ^ 2 : ℝ) : ℂ) = ⟪z, P z⟫_ℂ := by
      calc
        ((‖(A†) z‖ ^ 2 : ℝ) : ℂ) = ⟪(A†) z, (A†) z⟫_ℂ := by
          simp [inner_self_eq_norm_sq_to_K]
        _ = ⟪z, P z⟫_ℂ := ContinuousLinearMap.adjoint_inner_left A ((A†) z) z
    rw [hPz] at hinner
    have hnorm0 : ‖(A†) z‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hinner
      rw [Complex.ofReal_re, Complex.zero_re] at hre
      exact hre
    have hAz : (A†) z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hle : c * ‖z‖ ≤ 0 := by
      calc
        c * ‖z‖ ≤ ‖(A†) z‖ := hbound z
        _ = 0 := by rw [hAz, norm_zero]
    have hnormz : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    exact norm_eq_zero.mp hnormz
  have htop : P.range = ⊤ :=
    hclo.submodule_topologicalClosure_eq.symm.trans
      (Submodule.topologicalClosure_eq_top_iff.mpr horth)
  have hsurj : Function.Surjective P := LinearMap.range_eq_top.mp htop
  let e : H ≃L[ℂ] H :=
    (LinearEquiv.ofBijective (P : H →ₗ[ℂ] H) ⟨hinj, hsurj⟩).toContinuousLinearEquivOfContinuous
      P.continuous
  refine ⟨(A†).comp e.symm.toContinuousLinearMap, ?_⟩
  ext y
  change P (e.symm y) = y
  exact e.apply_symm_apply y

private lemma exists_unit_norm_adjoint_lt_of_not_isRightInvertible {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : ¬ A.IsRightInvertible) {η : ℝ} (hη : 0 < η) :
    ∃ y : H, ‖y‖ = 1 ∧ ‖(A†) y‖ < η := by
  have hnot : ¬ ∀ v : H, (η / 2) * ‖v‖ ≤ ‖(A†) v‖ :=
    fun h ↦ hA (isRightInvertible_of_adjoint_norm_bound (half_pos hη) h)
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot
  have hv0 : v ≠ 0 := by
    intro h0
    subst h0
    rw [map_zero, norm_zero, mul_zero] at hv
    exact lt_irrefl 0 hv
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvnorm.le),
      inv_mul_cancel₀ hvnorm.ne']
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvnorm.le)]
    calc
      ‖v‖⁻¹ * ‖(A†) v‖ < ‖v‖⁻¹ * ((η / 2) * ‖v‖) :=
        mul_lt_mul_of_pos_left hv (inv_pos.mpr hvnorm)
      _ = (η / 2) * (‖v‖⁻¹ * ‖v‖) := by ring
      _ = η / 2 := by rw [inv_mul_cancel₀ hvnorm.ne', mul_one]
      _ < η := half_lt_self hη

private noncomputable def pitukPseudoOrbit {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : H →L[ℂ] H) (δ : ℝ) (μ : ℂ) (y : H) (N : ℕ) : ℕ → H :=
  Nat.rec 0 fun k xk ↦ T xk - if k < N then (δ : ℂ) • (μ ^ (k + 1) • y) else 0

private lemma pitukPseudoOrbit_succ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (δ : ℝ) (μ : ℂ) (y : H) (N k : ℕ) :
    pitukPseudoOrbit T δ μ y N (k + 1) =
      T (pitukPseudoOrbit T δ μ y N k) -
        if k < N then (δ : ℂ) • (μ ^ (k + 1) • y) else 0 :=
  rfl

/-- Pituk's necessary condition: if a bounded linear operator $T$ on a complex Hilbert space has
the positive shadowing property, then its right spectrum is disjoint from the unit circle. -/
theorem HasPositiveShadowing.disjoint_rightSpectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : HasPositiveShadowing T) :
    Disjoint (ContinuousLinearMap.rightSpectrum ℂ T) (Metric.sphere (0 : ℂ) 1) := by
  rw [Set.disjoint_left]
  intro μ hμ hsphere
  have hnot : ¬ (T - μ • (1 : H →L[ℂ] H)).IsRightInvertible :=
    ContinuousLinearMap.mem_rightSpectrum_iff.mp hμ
  have hμ_norm : ‖μ‖ = 1 := (dist_zero_right μ).symm.trans (Metric.mem_sphere.mp hsphere)
  have hμ_conj : (starRingEnd ℂ) μ * μ = 1 := by
    rw [mul_comm, Complex.mul_conj', hμ_norm]
    norm_num
  obtain ⟨δ, hδ, hshad⟩ := hT 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
  have hN_mul : 4 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  obtain ⟨y, hy_norm, hy_adj⟩ :=
    exists_unit_norm_adjoint_lt_of_not_isRightInvertible hnot (half_pos hδ)
  let x : ℕ → H := pitukPseudoOrbit T δ μ y N
  have hx : IsPseudoOrbit T δ x := by
    intro k
    have hstep : T (x k) - x (k + 1) =
        if k < N then (δ : ℂ) • (μ ^ (k + 1) • y) else 0 := by
      dsimp [x]
      rw [pitukPseudoOrbit_succ]
      abel
    rw [hstep]
    split_ifs
    · rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le, norm_pow,
        hμ_norm, hy_norm, one_pow, mul_one, mul_one]
    · rw [norm_zero]
      exact hδ.le
  obtain ⟨z, hz⟩ := hshad x hx
  let e : ℕ → H := fun k ↦ (T ^ k) z - x k
  have he : ∀ k : ℕ, ‖e k‖ ≤ 1 := hz
  let f : ℕ → ℂ := fun k ↦ ⟪e k, μ ^ k • y⟫_ℂ
  have hf_norm : ∀ k : ℕ, ‖f k‖ ≤ 1 := fun k ↦ by
    calc
      ‖f k‖ ≤ ‖e k‖ * ‖μ ^ k • y‖ := norm_inner_le_norm _ _
      _ = ‖e k‖ * (‖μ‖ ^ k * ‖y‖) := by rw [norm_smul, norm_pow]
      _ = ‖e k‖ := by rw [hμ_norm, hy_norm, one_pow, mul_one, mul_one]
      _ ≤ 1 := he k
  have hstep_e : ∀ k : ℕ, k < N → e (k + 1) = T (e k) + (δ : ℂ) • (μ ^ (k + 1) • y) := by
    intro k hk
    have hx_succ : x (k + 1) = T (x k) - (δ : ℂ) • (μ ^ (k + 1) • y) := by
      dsimp [x]
      rw [pitukPseudoOrbit_succ]
      split_ifs
      rfl
    dsimp [e]
    rw [pow_succ', mul_apply_eq_comp, hx_succ, map_sub]
    abel
  have hconj_delta : (starRingEnd ℂ) (δ : ℂ) = (δ : ℂ) := Complex.conj_ofReal δ
  have hf_step : ∀ k : ℕ, k < N →
      f (k + 1) - f k =
        (δ : ℂ) + μ ^ (k + 1) * ⟪e k, ((T - μ • (1 : H →L[ℂ] H))†) y⟫_ℂ := by
    intro k hk
    let w : H := μ ^ (k + 1) • y
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_smul, norm_pow, hμ_norm, hy_norm, one_pow, one_mul]
    have hw_self : ⟪w, w⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw_norm]
      norm_num
    have hfk : f k = ⟪μ • e k, w⟫_ℂ := by
      dsimp [f, w]
      calc
        ⟪e k, μ ^ k • y⟫_ℂ = μ ^ k * ⟪e k, y⟫_ℂ := inner_smul_right _ _ _
        _ = (starRingEnd ℂ μ * μ) * μ ^ k * ⟪e k, y⟫_ℂ := by rw [hμ_conj, one_mul]
        _ = starRingEnd ℂ μ * ((μ * μ ^ k) * ⟪e k, y⟫_ℂ) := by ring
        _ = starRingEnd ℂ μ * ⟪e k, μ ^ (k + 1) • y⟫_ℂ := by
          rw [← pow_succ', inner_smul_right]
        _ = ⟪μ • e k, μ ^ (k + 1) • y⟫_ℂ := (inner_smul_left _ _ _).symm
    have hf_succ : f (k + 1) = ⟪T (e k), w⟫_ℂ + (δ : ℂ) := by
      dsimp [f, w]
      rw [hstep_e k hk, inner_add_left, inner_smul_left, hconj_delta, hw_self, mul_one]
    have hdiff : ⟪T (e k), w⟫_ℂ - ⟪μ • e k, w⟫_ℂ =
        μ ^ (k + 1) * ⟪e k, ((T - μ • (1 : H →L[ℂ] H))†) y⟫_ℂ := by
      rw [← inner_sub_left]
      have hsub : T (e k) - μ • e k = (T - μ • (1 : H →L[ℂ] H)) (e k) := by
        simp only [sub_apply, smul_apply, one_apply_eq_self]
      rw [hsub, ← ContinuousLinearMap.adjoint_inner_right]
      dsimp [w]
      rw [map_smul, inner_smul_right]
    rw [hf_succ, hfk]
    calc
      ⟪T (e k), w⟫_ℂ + (δ : ℂ) - ⟪μ • e k, w⟫_ℂ
          = (δ : ℂ) + (⟪T (e k), w⟫_ℂ - ⟪μ • e k, w⟫_ℂ) := by ring
      _ = (δ : ℂ) + μ ^ (k + 1) * ⟪e k, ((T - μ • (1 : H →L[ℂ] H))†) y⟫_ℂ := by rw [hdiff]
  let err : ℕ → ℂ := fun k ↦ μ ^ (k + 1) * ⟪e k, ((T - μ • (1 : H →L[ℂ] H))†) y⟫_ℂ
  have hsum : (N : ℂ) * (δ : ℂ) = (f N - f 0) - ∑ k ∈ Finset.range N, err k := by
    have htele : ∑ k ∈ Finset.range N, (f (k + 1) - f k) =
        ∑ k ∈ Finset.range N, ((δ : ℂ) + err k) :=
      Finset.sum_congr rfl fun k hk ↦ hf_step k (Finset.mem_range.mp hk)
    rw [Finset.sum_range_sub f N, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at htele
    exact eq_sub_of_add_eq htele.symm
  have herr_le : ∀ k ∈ Finset.range N, ‖err k‖ ≤ δ / 2 := fun k _ ↦ by
    dsimp [err]
    rw [norm_mul, norm_pow, hμ_norm, one_pow, one_mul]
    calc
      ‖⟪e k, ((T - μ • (1 : H →L[ℂ] H))†) y⟫_ℂ‖
          ≤ ‖e k‖ * ‖((T - μ • (1 : H →L[ℂ] H))†) y‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (δ / 2) := mul_le_mul (he k) hy_adj.le (norm_nonneg _) zero_le_one
      _ = δ / 2 := one_mul _
  have hN_le : (N : ℝ) * δ ≤ 2 + (N : ℝ) * δ / 2 := by
    have hnorm_lhs : ‖(N : ℂ) * (δ : ℂ)‖ = (N : ℝ) * δ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    calc
      (N : ℝ) * δ = ‖(N : ℂ) * (δ : ℂ)‖ := hnorm_lhs.symm
      _ = ‖(f N - f 0) - ∑ k ∈ Finset.range N, err k‖ := by rw [hsum]
      _ ≤ ‖f N - f 0‖ + ‖∑ k ∈ Finset.range N, err k‖ := norm_sub_le _ _
      _ ≤ (‖f N‖ + ‖f 0‖) + ∑ k ∈ Finset.range N, ‖err k‖ :=
        add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
      _ ≤ (1 + 1) + ∑ _k ∈ Finset.range N, (δ / 2) :=
        add_le_add (add_le_add (hf_norm N) (hf_norm 0)) (Finset.sum_le_sum herr_le)
      _ = 2 + (N : ℝ) * δ / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  linarith

/-- Pituk's necessary condition for invertible operators: if an invertible operator $U$ on a
complex Hilbert space has the two-sided shadowing property, then its right spectrum is disjoint
from the unit circle. -/
theorem HasTwoSidedShadowing.disjoint_rightSpectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H ≃L[ℂ] H} (hU : HasTwoSidedShadowing U) :
    Disjoint (ContinuousLinearMap.rightSpectrum ℂ U.toContinuousLinearMap)
      (Metric.sphere (0 : ℂ) 1) :=
  hU.hasPositiveShadowing.disjoint_rightSpectrum

/-- Pituk's characterization of shadowing on complex Hilbert spaces: an invertible bounded linear
operator $U$ on a complex Hilbert space has the two-sided shadowing property if and only if its
right spectrum is disjoint from the unit circle. -/
theorem hasTwoSidedShadowing_iff_disjoint_rightSpectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃L[ℂ] H) :
    HasTwoSidedShadowing U ↔
      Disjoint (ContinuousLinearMap.rightSpectrum ℂ U.toContinuousLinearMap)
        (Metric.sphere (0 : ℂ) 1) :=
  ⟨HasTwoSidedShadowing.disjoint_rightSpectrum, fun hdisj ↦
    (hasTwoSidedShadowing_iff_hasLinearShadowing U).mpr
      (Dynamics.hasLinearShadowing_of_disjoint_rightSpectrum U hdisj)⟩

end PitukTheoremA

end Papers.arxiv_2603_10575
