module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gopal Datt, Ritesh Pal, "On φ-Normality
   of Harmonic Mappings and Their Families", arXiv:2609.19829 (v1),
   https://arxiv.org/abs/2609.19829. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative
public import Mathlib.Analysis.Meromorphic.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Definitions for `arXiv:2609.19829v1`

Core Section 1 and Section 2 definitions for Gopal Datt and Ritesh Pal,
*On φ-Normality of Harmonic Mappings and Their Families* (`arXiv:2609.19829v1`):
meromorphic and harmonic spherical derivatives, higher-order extended spherical derivatives,
smoothly increasing weight functions `φ`, `φ`-normality for harmonic mappings and families,
and zero multiplicity for holomorphic and harmonic mappings, together with basic Wirtinger and
affine-rescaling bridge lemmas.
-/

namespace Papers.arxiv_2609_19829

open Complex Filter Metric Set Topology InnerProductSpace

public section

/-- The spherical derivative `f^#(z) = |f'(z)| / (1 + |f(z)|^2)` of a complex function
(`eq:sphder`, `Results_on_harmonic.tex:109`), delegating to `Complex.sphericalDeriv`. -/
noncomputable def meromorphicSphericalDeriv (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Complex.sphericalDeriv f z

lemma meromorphicSphericalDeriv_def (f : ℂ → ℂ) :
    meromorphicSphericalDeriv f = fun z ↦ ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) :=
  funext (Complex.sphericalDeriv_complex_eq f)

@[simp]
lemma meromorphicSphericalDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    meromorphicSphericalDeriv f z = ‖deriv f z‖ / (1 + ‖f z‖ ^ 2) :=
  Complex.sphericalDeriv_complex_eq f z

lemma meromorphicSphericalDeriv_eq_sphericalDeriv (f : ℂ → ℂ) (z : ℂ) :
    meromorphicSphericalDeriv f z = Complex.sphericalDeriv f z := by rfl

/-- Normal meromorphic function in the unit disc `𝔻` (`Definition 1.1`,
`Results_on_harmonic.tex:131`). Evaluates on the analytic locus to avoid pole totalization
artifacts. -/
def IsNormalMeromorphic (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f (ball (0 : ℂ) 1) ∧
    BddAbove ((fun z ↦ (1 - ‖z‖ ^ 2) * meromorphicSphericalDeriv f z) ''
      {z ∈ ball (0 : ℂ) 1 | AnalyticAt ℂ f z})

lemma isNormalMeromorphic_iff (f : ℂ → ℂ) :
    IsNormalMeromorphic f ↔
      MeromorphicOn f (ball (0 : ℂ) 1) ∧
        BddAbove ((fun z ↦ (1 - ‖z‖ ^ 2) * meromorphicSphericalDeriv f z) ''
          {z ∈ ball (0 : ℂ) 1 | AnalyticAt ℂ f z}) := Iff.rfl

/-- Analytic-part `k`-th derivative `h^{(k)}` recovered canonically from a harmonic mapping
`f = h + conj ∘ g` via `planarWirtingerDeriv` (`Results_on_harmonic.tex:189`). For `k = 0`,
returns `0` since individual constants `h(z₀), g(z₀)` require a basepoint normalization. -/
noncomputable def harmonicAnalyticDeriv (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | k + 1, z => iteratedDeriv k (planarWirtingerDeriv f) z

/-- Co-analytic-part `k`-th derivative `g^{(k)}` recovered canonically from a harmonic mapping
`f = h + conj ∘ g` via `planarWirtingerDerivBar` (`Results_on_harmonic.tex:189`). For `k = 0`,
returns `0`. -/
noncomputable def harmonicCoanalyticDeriv (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | k + 1, z => iteratedDeriv k (fun w ↦ starRingEnd ℂ (planarWirtingerDerivBar f w)) z

/-- Iterated harmonic derivative `f^{(i)} = h^{(i)} + conj(g^{(i)})` for `i ≥ 1` and
`f^{(0)} = f` (`Results_on_harmonic.tex:328,894`). -/
noncomputable def harmonicIteratedDeriv (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, z => f z
  | k + 1, z =>
      harmonicAnalyticDeriv f (k + 1) z + starRingEnd ℂ (harmonicCoanalyticDeriv f (k + 1) z)

@[simp]
lemma harmonicAnalyticDeriv_zero (f : ℂ → ℂ) (z : ℂ) :
    harmonicAnalyticDeriv f 0 z = 0 := by rfl

@[simp]
lemma harmonicAnalyticDeriv_succ (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    harmonicAnalyticDeriv f (k + 1) z = iteratedDeriv k (planarWirtingerDeriv f) z := by rfl

@[simp]
lemma harmonicCoanalyticDeriv_zero (f : ℂ → ℂ) (z : ℂ) :
    harmonicCoanalyticDeriv f 0 z = 0 := by rfl

@[simp]
lemma harmonicCoanalyticDeriv_succ (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    harmonicCoanalyticDeriv f (k + 1) z =
      iteratedDeriv k (fun w ↦ starRingEnd ℂ (planarWirtingerDerivBar f w)) z := by rfl

@[simp]
lemma harmonicIteratedDeriv_zero (f : ℂ → ℂ) (z : ℂ) :
    harmonicIteratedDeriv f 0 z = f z := by rfl

@[simp]
lemma harmonicIteratedDeriv_succ (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    harmonicIteratedDeriv f (k + 1) z =
      harmonicAnalyticDeriv f (k + 1) z + starRingEnd ℂ (harmonicCoanalyticDeriv f (k + 1) z) := by
  rfl

/-- The harmonic spherical derivative `f^#(z) = (|h'(z)| + |g'(z)|) / (1 + |f(z)|^2)`
(`eq:sphderhar`, `Results_on_harmonic.tex:178`). -/
noncomputable def harmonicSphericalDeriv (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) / (1 + ‖f z‖ ^ 2)

lemma harmonicSphericalDeriv_def (f : ℂ → ℂ) :
    harmonicSphericalDeriv f = fun z ↦
      (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) / (1 + ‖f z‖ ^ 2) := by rfl

@[simp]
lemma harmonicSphericalDeriv_apply (f : ℂ → ℂ) (z : ℂ) :
    harmonicSphericalDeriv f z =
      (‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖) / (1 + ‖f z‖ ^ 2) := by rfl

lemma harmonicSphericalDeriv_eq_maxDirectionalStretch (f : ℂ → ℂ) (z : ℂ) :
    harmonicSphericalDeriv f z = maxDirectionalStretch f z / (1 + ‖f z‖ ^ 2) := by
  simp [harmonicSphericalDeriv, maxDirectionalStretch_apply]

lemma harmonicSphericalDeriv_nonneg (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ harmonicSphericalDeriv f z := by
  unfold harmonicSphericalDeriv
  positivity

/-- The extended harmonic spherical derivative of order `k`,
`f^{\#(k)}(z) = (|h^{(k)}(z)| + |g^{(k)}(z)|) / (1 + |f(z)|^{k+1})`
(`eq:Ksphderhar`, `Results_on_harmonic.tex:188`). -/
noncomputable def harmonicExtendedSphericalDeriv (f : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℝ :=
  (‖harmonicAnalyticDeriv f k z‖ + ‖harmonicCoanalyticDeriv f k z‖) / (1 + ‖f z‖ ^ (k + 1))

lemma harmonicExtendedSphericalDeriv_def (f : ℂ → ℂ) (k : ℕ) :
    harmonicExtendedSphericalDeriv f k = fun z ↦
      (‖harmonicAnalyticDeriv f k z‖ + ‖harmonicCoanalyticDeriv f k z‖) /
        (1 + ‖f z‖ ^ (k + 1)) := by rfl

@[simp]
lemma harmonicExtendedSphericalDeriv_apply (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    harmonicExtendedSphericalDeriv f k z =
      (‖harmonicAnalyticDeriv f k z‖ + ‖harmonicCoanalyticDeriv f k z‖) /
        (1 + ‖f z‖ ^ (k + 1)) := by rfl

lemma harmonicExtendedSphericalDeriv_one (f : ℂ → ℂ) (z : ℂ) :
    harmonicExtendedSphericalDeriv f 1 z = harmonicSphericalDeriv f z := by
  simp [harmonicExtendedSphericalDeriv, harmonicSphericalDeriv]

lemma harmonicExtendedSphericalDeriv_nonneg (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    0 ≤ harmonicExtendedSphericalDeriv f k z := by
  unfold harmonicExtendedSphericalDeriv
  positivity

/-- A continuous increasing weight function `φ : [0, 1) → (0, ∞)` is *smoothly increasing*
(`Results_on_harmonic.tex:197-211`) if `φ(r)(1 - r) ≥ 1` on `[0, 1)`, `φ(r)(1 - r) → ∞` as
`r → 1⁻`, and `φ(|a + z / φ(|a|)|) / φ(|a|) → 1` as `|a| → 1⁻` uniformly on compact subsets
of `ℂ`. -/
def IsSmoothlyIncreasing (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ico 0 1) ∧
    (∀ r ∈ Ico (0 : ℝ) 1, 0 < φ r) ∧
    MonotoneOn φ (Ico 0 1) ∧
    (∀ r ∈ Ico (0 : ℝ) 1, 1 ≤ φ r * (1 - r)) ∧
    Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) atTop ∧
    (∀ K : Set ℂ, IsCompact K → ∀ ε > 0, ∃ δ ∈ Ico (0 : ℝ) 1,
      ∀ a : ℂ, δ ≤ ‖a‖ → ‖a‖ < 1 → ∀ z ∈ K,
        ‖a + z / (φ ‖a‖ : ℂ)‖ < 1 ∧
        |φ ‖a + z / (φ ‖a‖ : ℂ)‖ / φ ‖a‖ - 1| < ε)

lemma isSmoothlyIncreasing_def (φ : ℝ → ℝ) :
    IsSmoothlyIncreasing φ ↔
      ContinuousOn φ (Ico 0 1) ∧
        (∀ r ∈ Ico (0 : ℝ) 1, 0 < φ r) ∧
        MonotoneOn φ (Ico 0 1) ∧
        (∀ r ∈ Ico (0 : ℝ) 1, 1 ≤ φ r * (1 - r)) ∧
        Tendsto (fun r : ℝ ↦ φ r * (1 - r)) (𝓝[<] 1) atTop ∧
        (∀ K : Set ℂ, IsCompact K → ∀ ε > 0, ∃ δ ∈ Ico (0 : ℝ) 1,
          ∀ a : ℂ, δ ≤ ‖a‖ → ‖a‖ < 1 → ∀ z ∈ K,
            ‖a + z / (φ ‖a‖ : ℂ)‖ < 1 ∧
            |φ ‖a + z / (φ ‖a‖ : ℂ)‖ / φ ‖a‖ - 1| < ε) := Iff.rfl

/-- `φ`-normal meromorphic function in the unit disc `𝔻` (`Results_on_harmonic.tex:214`). -/
def IsPhiNormalMeromorphic (φ : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f (ball (0 : ℂ) 1) ∧
    BddAbove ((fun z ↦ meromorphicSphericalDeriv f z / φ ‖z‖) ''
      {z ∈ ball (0 : ℂ) 1 | AnalyticAt ℂ f z})

lemma isPhiNormalMeromorphic_iff (φ : ℝ → ℝ) (f : ℂ → ℂ) :
    IsPhiNormalMeromorphic φ f ↔
      MeromorphicOn f (ball (0 : ℂ) 1) ∧
        BddAbove ((fun z ↦ meromorphicSphericalDeriv f z / φ ‖z‖) ''
          {z ∈ ball (0 : ℂ) 1 | AnalyticAt ℂ f z}) := Iff.rfl

/-- Normal harmonic mapping in the unit disc `𝔻` (`Definition 1.2`,
`Results_on_harmonic.tex:168-180`). -/
def IsNormalHarmonic (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
    BddAbove ((fun z ↦ (1 - ‖z‖ ^ 2) * harmonicSphericalDeriv f z) '' ball (0 : ℂ) 1)

lemma isNormalHarmonic_iff (f : ℂ → ℂ) :
    IsNormalHarmonic f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
        BddAbove ((fun z ↦ (1 - ‖z‖ ^ 2) * harmonicSphericalDeriv f z) '' ball (0 : ℂ) 1) :=
  Iff.rfl

/-- `φ`-normal harmonic mapping in the unit disc `𝔻` (`Definition 1.3`,
`Results_on_harmonic.tex:224`). -/
def IsPhiNormalHarmonic (φ : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
    BddAbove ((fun z ↦ harmonicSphericalDeriv f z / φ ‖z‖) '' ball (0 : ℂ) 1)

lemma isPhiNormalHarmonic_iff (φ : ℝ → ℝ) (f : ℂ → ℂ) :
    IsPhiNormalHarmonic φ f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧
        BddAbove ((fun z ↦ harmonicSphericalDeriv f z / φ ‖z‖) '' ball (0 : ℂ) 1) := Iff.rfl

/-- `φ`-normal family of harmonic mappings in `𝔻` (`Definition 1.4`,
`Results_on_harmonic.tex:245`). -/
def IsPhiNormalHarmonicFamily (φ : ℝ → ℝ) (F : Set (ℂ → ℂ)) : Prop :=
  (∀ f ∈ F, HarmonicOnNhd f (ball (0 : ℂ) 1)) ∧
    ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ∃ M > 0,
      ∀ f ∈ F, ∀ z ∈ K, harmonicSphericalDeriv f z / φ ‖z‖ < M

lemma isPhiNormalHarmonicFamily_iff (φ : ℝ → ℝ) (F : Set (ℂ → ℂ)) :
    IsPhiNormalHarmonicFamily φ F ↔
      (∀ f ∈ F, HarmonicOnNhd f (ball (0 : ℂ) 1)) ∧
        ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K → ∃ M > 0,
          ∀ f ∈ F, ∀ z ∈ K, harmonicSphericalDeriv f z / φ ‖z‖ < M := Iff.rfl

/-- Every zero of `f - a` on domain `D` has holomorphic multiplicity at least `m`
(`Results_on_harmonic.tex:734-754`). -/
def HasZeroMultiplicityGe (f : ℂ → ℂ) (D : Set ℂ) (a : ℂ) (m : ℕ) : Prop :=
  ∀ z ∈ D, f z = a → ∀ i : ℕ, 1 ≤ i → i < m → iteratedDeriv i f z = 0

lemma hasZeroMultiplicityGe_iff (f : ℂ → ℂ) (D : Set ℂ) (a : ℂ) (m : ℕ) :
    HasZeroMultiplicityGe f D a m ↔
      ∀ z ∈ D, f z = a → ∀ i : ℕ, 1 ≤ i → i < m → iteratedDeriv i f z = 0 := Iff.rfl

/-- Every zero of `f - a` on domain `D` has harmonic multiplicity at least `m`, i.e.
`h^{(i)}(z) = g^{(i)}(z) = 0` for `1 ≤ i < m` (`Results_on_harmonic.tex:900,1308-1346`). -/
def HasHarmonicZeroMultiplicityGe (f : ℂ → ℂ) (D : Set ℂ) (a : ℂ) (m : ℕ) : Prop :=
  ∀ z ∈ D, f z = a → ∀ i : ℕ, 1 ≤ i → i < m →
    harmonicAnalyticDeriv f i z = 0 ∧ harmonicCoanalyticDeriv f i z = 0

lemma hasHarmonicZeroMultiplicityGe_iff (f : ℂ → ℂ) (D : Set ℂ) (a : ℂ) (m : ℕ) :
    HasHarmonicZeroMultiplicityGe f D a m ↔
      ∀ z ∈ D, f z = a → ∀ i : ℕ, 1 ≤ i → i < m →
        harmonicAnalyticDeriv f i z = 0 ∧ harmonicCoanalyticDeriv f i z = 0 := Iff.rfl

/-! ### Wirtinger, `h + conj g`, and affine-rescaling bridge lemmas -/

private lemma planarWirtingerDeriv_eventuallyEq {f h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (heq : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w)) :
    planarWirtingerDeriv f =ᶠ[𝓝 z] deriv h := by
  have hhd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ h w :=
    hh.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have hgd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w :=
    hg.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  filter_upwards [heq.eventually_nhds, hhd, hgd] with w hw hhw hgw
  rw [Filter.EventuallyEq.planarWirtingerDeriv hw, planarWirtingerDeriv_add_conj hhw hgw]

private lemma planarWirtingerDerivBar_conj_eventuallyEq {f h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (heq : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w)) :
    (fun w ↦ starRingEnd ℂ (planarWirtingerDerivBar f w)) =ᶠ[𝓝 z] deriv g := by
  have hhd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ h w :=
    hh.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have hgd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w :=
    hg.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  filter_upwards [heq.eventually_nhds, hhd, hgd] with w hw hhw hgw
  rw [Filter.EventuallyEq.planarWirtingerDerivBar hw, planarWirtingerDerivBar_add_conj hhw hgw]
  simp

lemma harmonicAnalyticDeriv_add_conj {f h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (heq : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w)) :
    ∀ {k : ℕ}, 1 ≤ k → harmonicAnalyticDeriv f k z = iteratedDeriv k h z
  | k + 1, _ => by
      rw [harmonicAnalyticDeriv_succ, iteratedDeriv_succ']
      exact (planarWirtingerDeriv_eventuallyEq hh hg heq).iteratedDeriv_eq k

lemma harmonicCoanalyticDeriv_add_conj {f h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (heq : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w)) :
    ∀ {k : ℕ}, 1 ≤ k → harmonicCoanalyticDeriv f k z = iteratedDeriv k g z
  | k + 1, _ => by
      rw [harmonicCoanalyticDeriv_succ, iteratedDeriv_succ']
      exact (planarWirtingerDerivBar_conj_eventuallyEq hh hg heq).iteratedDeriv_eq k

lemma harmonicIteratedDeriv_add_conj {f h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (heq : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w)) :
    ∀ i : ℕ, harmonicIteratedDeriv f i z = iteratedDeriv i h z + starRingEnd ℂ (iteratedDeriv i g z)
  | 0 => by simpa using heq.eq_of_nhds
  | i + 1 => by
      rw [harmonicIteratedDeriv_succ,
        harmonicAnalyticDeriv_add_conj hh hg heq (Nat.succ_pos i),
        harmonicCoanalyticDeriv_add_conj hh hg heq (Nat.succ_pos i)]

lemma harmonicSphericalDeriv_add_conj {f h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (heq : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w)) :
    harmonicSphericalDeriv f z = (‖deriv h z‖ + ‖deriv g z‖) / (1 + ‖f z‖ ^ 2) := by
  have h1 := (planarWirtingerDeriv_eventuallyEq hh hg heq).eq_of_nhds
  have h2 := congrArg (starRingEnd ℂ)
    (planarWirtingerDerivBar_conj_eventuallyEq hh hg heq).eq_of_nhds
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply] at h2
  simp [harmonicSphericalDeriv, h1, h2]

lemma harmonicExtendedSphericalDeriv_add_conj {f h g : ℂ → ℂ} {z : ℂ}
    (hh : AnalyticAt ℂ h z) (hg : AnalyticAt ℂ g z)
    (heq : f =ᶠ[𝓝 z] fun w ↦ h w + starRingEnd ℂ (g w)) {k : ℕ} (hk : 1 ≤ k) :
    harmonicExtendedSphericalDeriv f k z =
      (‖iteratedDeriv k h z‖ + ‖iteratedDeriv k g z‖) / (1 + ‖f z‖ ^ (k + 1)) := by
  rw [harmonicExtendedSphericalDeriv_apply,
    harmonicAnalyticDeriv_add_conj hh hg heq hk,
    harmonicCoanalyticDeriv_add_conj hh hg heq hk]

lemma harmonicSphericalDeriv_congr {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    harmonicSphericalDeriv f₁ z = harmonicSphericalDeriv f₂ z := by
  simp only [harmonicSphericalDeriv_apply, h.planarWirtingerDeriv, h.planarWirtingerDerivBar,
    h.eq_of_nhds]

lemma harmonicAnalyticDeriv_congr {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) (k : ℕ) :
    harmonicAnalyticDeriv f₁ k z = harmonicAnalyticDeriv f₂ k z := by
  cases k with
  | zero => rfl
  | succ m =>
      have hw : planarWirtingerDeriv f₁ =ᶠ[𝓝 z] planarWirtingerDeriv f₂ := by
        filter_upwards [h.eventually_nhds] with w hw
        exact Filter.EventuallyEq.planarWirtingerDeriv hw
      exact hw.iteratedDeriv_eq m

lemma harmonicCoanalyticDeriv_congr {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) (k : ℕ) :
    harmonicCoanalyticDeriv f₁ k z = harmonicCoanalyticDeriv f₂ k z := by
  cases k with
  | zero => rfl
  | succ m =>
      have hw : (fun w ↦ starRingEnd ℂ (planarWirtingerDerivBar f₁ w)) =ᶠ[𝓝 z]
          (fun w ↦ starRingEnd ℂ (planarWirtingerDerivBar f₂ w)) := by
        filter_upwards [h.eventually_nhds] with w hw
        exact congrArg (starRingEnd ℂ) (Filter.EventuallyEq.planarWirtingerDerivBar hw)
      exact hw.iteratedDeriv_eq m

lemma harmonicExtendedSphericalDeriv_congr {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) (k : ℕ) :
    harmonicExtendedSphericalDeriv f₁ k z = harmonicExtendedSphericalDeriv f₂ k z := by
  rw [harmonicExtendedSphericalDeriv_apply, harmonicExtendedSphericalDeriv_apply,
    harmonicAnalyticDeriv_congr h k, harmonicCoanalyticDeriv_congr h k, h.eq_of_nhds]

lemma harmonicOnNhd_comp_affine {f : ℂ → ℂ} {U : Set ℂ} {c : ℝ} (z₀ : ℂ)
    (hf : HarmonicOnNhd f U) {V : Set ℂ} (hUV : ∀ ζ ∈ V, z₀ + (c : ℂ) * ζ ∈ U) :
    HarmonicOnNhd (fun ζ ↦ f (z₀ + (c : ℂ) * ζ)) V := by
  intro ζ hζ
  have h1 : HarmonicAt f (z₀ + (c : ℂ) * ζ) := hf (z₀ + (c : ℂ) * ζ) (hUV ζ hζ)
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt (f := f)) _ h1
  obtain ⟨h, g, hh, hg, _, hfg⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball (fun w hw ↦ hsub hw)
  have haff_cont : ContinuousAt (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ζ := by fun_prop
  have hmem : (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ⁻¹' ball (z₀ + (c : ℂ) * ζ) R ∈ 𝓝 ζ :=
    haff_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ hR)
  have haff_an : AnalyticAt ℂ (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ζ := by fun_prop
  have hhh : AnalyticAt ℂ (fun w ↦ h (z₀ + (c : ℂ) * w)) ζ :=
    (hh _ (Metric.mem_ball_self hR)).comp_of_eq haff_an rfl
  have hgg : AnalyticAt ℂ (fun w ↦ g (z₀ + (c : ℂ) * w)) ζ :=
    (hg _ (Metric.mem_ball_self hR)).comp_of_eq haff_an rfl
  refine (harmonicAt_congr_nhds ?_).2
    ((AnalyticAt.harmonicAt hhh).add (AnalyticAt.harmonicAt_conj hgg))
  filter_upwards [hmem] with w hw
  exact hfg _ hw

lemma harmonicSphericalDeriv_comp_real_affine {f : ℂ → ℂ} {z₀ ζ : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hf : HarmonicAt f (z₀ + (c : ℂ) * ζ)) :
    harmonicSphericalDeriv (fun w ↦ f (z₀ + (c : ℂ) * w)) ζ =
      c * harmonicSphericalDeriv f (z₀ + (c : ℂ) * ζ) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp [harmonicSphericalDeriv, planarWirtingerDeriv_const, planarWirtingerDerivBar_const]
  · have hfd : DifferentiableAt ℝ f (z₀ + (c : ℂ) * ζ) := hf.1.differentiableAt two_ne_zero
    have haff : DifferentiableAt ℝ (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ζ := by fun_prop
    have hcomp : (fun w ↦ f (z₀ + (c : ℂ) * w)) = f ∘ (fun w ↦ z₀ + (c : ℂ) * w) := rfl
    have haff_d : DifferentiableAt ℂ (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ζ := by fun_prop
    have haff_deriv : deriv (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ζ = (c : ℂ) := by
      simp
    have hW_aff : planarWirtingerDeriv (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ζ = (c : ℂ) := by
      rw [planarWirtingerDeriv_of_differentiableAt haff_d, haff_deriv]
    have hWb_aff : planarWirtingerDerivBar (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ζ = 0 :=
      planarWirtingerDerivBar_of_differentiableAt haff_d
    have hW1 : planarWirtingerDeriv (fun w ↦ f (z₀ + (c : ℂ) * w)) ζ =
        (c : ℂ) * planarWirtingerDeriv f (z₀ + (c : ℂ) * ζ) := by
      rw [hcomp, planarWirtingerDeriv_comp (g := f) (F := fun w ↦ z₀ + (c : ℂ) * w) hfd haff,
        hW_aff, hWb_aff]
      simp [mul_comm]
    have hW2 : planarWirtingerDerivBar (fun w ↦ f (z₀ + (c : ℂ) * w)) ζ =
        (c : ℂ) * planarWirtingerDerivBar f (z₀ + (c : ℂ) * ζ) := by
      rw [hcomp, planarWirtingerDerivBar_comp (g := f) (F := fun w ↦ z₀ + (c : ℂ) * w) hfd haff,
        hW_aff, hWb_aff]
      simp [mul_comm]
    rw [harmonicSphericalDeriv_apply, harmonicSphericalDeriv_apply, hW1, hW2, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hc]
    ring

private lemma iteratedDeriv_comp_const_add_const_mul (h : ℂ → ℂ) (z₀ c : ℂ) (k : ℕ) (ζ : ℂ) :
    iteratedDeriv k (fun w ↦ h (z₀ + c * w)) ζ = c ^ k * iteratedDeriv k h (z₀ + c * ζ) := by
  have h1 : (fun w ↦ h (z₀ + c * w)) = (fun u ↦ h (z₀ + u)) ∘ (c * ·) := rfl
  rw [h1]
  have h2 := congrFun (TauCeti.iteratedDeriv_comp_mul_left k c (fun u ↦ h (z₀ + u))) ζ
  simpa [Function.comp_def, iteratedDeriv_comp_const_add, smul_eq_mul] using h2

lemma harmonicExtendedSphericalDeriv_comp_real_affine {f : ℂ → ℂ} {z₀ ζ : ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hf : HarmonicAt f (z₀ + (c : ℂ) * ζ)) {k : ℕ} (hk : 1 ≤ k) :
    harmonicExtendedSphericalDeriv (fun w ↦ f (z₀ + (c : ℂ) * w)) k ζ =
      c ^ k * harmonicExtendedSphericalDeriv f k (z₀ + (c : ℂ) * ζ) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hconst : (fun w ↦ f (z₀ + ((0 : ℝ) : ℂ) * w)) = fun _ ↦ f z₀ := by funext w; simp
    have h0 : harmonicExtendedSphericalDeriv (fun _ ↦ f z₀) k ζ = 0 := by
      cases k with
      | zero => omega
      | succ m =>
          have hp1 : planarWirtingerDeriv (fun _ : ℂ ↦ f z₀) = 0 := by
            funext w; simp [planarWirtingerDeriv_const]
          have hp2 : (fun w : ℂ ↦ starRingEnd ℂ (planarWirtingerDerivBar (fun _ ↦ f z₀) w)) =
              0 := by
            funext w; simp [planarWirtingerDerivBar_const]
          simp [harmonicExtendedSphericalDeriv, hp1]
    rw [hconst, h0, zero_pow (by omega), zero_mul]
  · obtain ⟨R, hR, hfB⟩ : ∃ R > 0, HarmonicOnNhd f (ball (z₀ + (c : ℂ) * ζ) R) := by
      rcases Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt (f := f)) _ hf with ⟨R, hR, hsub⟩
      exact ⟨R, hR, fun w hw ↦ hsub hw⟩
    obtain ⟨h, g, hh, hg, _, hfg⟩ :=
      Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hfB
    have hhh : AnalyticAt ℂ h (z₀ + (c : ℂ) * ζ) := hh _ (Metric.mem_ball_self hR)
    have hgg : AnalyticAt ℂ g (z₀ + (c : ℂ) * ζ) := hg _ (Metric.mem_ball_self hR)
    have haff_cont : ContinuousAt (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ζ := by fun_prop
    have hball_nhds : (fun w ↦ z₀ + (c : ℂ) * w) ⁻¹' ball (z₀ + (c : ℂ) * ζ) R ∈ 𝓝 ζ :=
      haff_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ hR)
    have heq_f : f =ᶠ[𝓝 (z₀ + (c : ℂ) * ζ)] fun w ↦ h w + starRingEnd ℂ (g w) := by
      filter_upwards [Metric.ball_mem_nhds _ hR] with w hw using hfg w hw
    have heq_F : (fun w ↦ f (z₀ + (c : ℂ) * w)) =ᶠ[𝓝 ζ]
        fun w ↦ h (z₀ + (c : ℂ) * w) + starRingEnd ℂ (g (z₀ + (c : ℂ) * w)) := by
      filter_upwards [hball_nhds] with w hw using hfg _ hw
    have haff_an : AnalyticAt ℂ (fun w : ℂ ↦ z₀ + (c : ℂ) * w) ζ := by fun_prop
    have hh_comp : AnalyticAt ℂ (fun w ↦ h (z₀ + (c : ℂ) * w)) ζ :=
      hhh.comp_of_eq haff_an rfl
    have hg_comp : AnalyticAt ℂ (fun w ↦ g (z₀ + (c : ℂ) * w)) ζ :=
      hgg.comp_of_eq haff_an rfl
    rw [harmonicExtendedSphericalDeriv_add_conj hh_comp hg_comp heq_F hk,
      harmonicExtendedSphericalDeriv_add_conj hhh hgg heq_f hk]
    have hiter_h := iteratedDeriv_comp_const_add_const_mul h z₀ (c : ℂ) k ζ
    have hiter_g := iteratedDeriv_comp_const_add_const_mul g z₀ (c : ℂ) k ζ
    rw [hiter_h, hiter_g, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc]
    ring

end

end Papers.arxiv_2609_19829
