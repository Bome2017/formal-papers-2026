module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Hsuan Ho, "The Ding--Song--Sun
   inequality via a maximum principle", arXiv:2609.10528, https://arxiv.org/abs/2609.10528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Density

/-!
# Setting and Core Definitions for the Ding--Song--Sun Inequality

This module formalizes the setting and core definitions of Section 1.1, Section 2, and
Section 3.2 of Fu-Hsuan Ho, *The Ding--Song--Sun inequality via a maximum principle*
(`arXiv:2609.10528`):

1. **Ellis--Monroe--Newman potential class (`Definition 1.1`, `\label{def:class}`)**:
   - `emnSupport a` and `emnPosSupport a`: open support `(-a, a)` and half-interval `[0, a)` for
     `0 < a ≤ ∞` (`a : ℝ≥0∞`).
   - `emnPotentialPartition a V`, `emnPotentialDensity a V`, and `emnPotentialMeasure a V`
     (`\label{eq:potential-class}`): single-site normalization constant `Z_v`, density, and
     probability measure `\nu_v(dx) = Z_v⁻¹ 1_{|x| < a_v} e^{-V_v(x)} dx`.
   - `IsEMNPotential a V` and `IsEMNSingleSiteMeasure ν`: the potential class of Definition 1.1.
   - `quadraticTiltMeasure ν c` and `symmetricRestrictMeasure ν L`: quadratic modification
     `e^{-c x^2}` and symmetric restriction to `[-L, L]` from Lemma 2.1 (`\label{lem:one-site}`).
   - `phiFourPotential α β` and `sinhGordonPotential α β`: benchmark potentials from Remark 1.2.
2. **Continuous-spin ferromagnetic Gibbs model (`\label{eq:gibbs}`)**:
   - `IsFerromagneticCoupling J`: symmetric ferromagnetic couplings `J_{uv} = J_{vu} ≥ 0` with
     `J_{vv} = 0`.
   - `gibbsExponent J g x`, `gibbsWeight J g x`, `gibbsPartition J ν g`, `gibbsMeasure J ν g`,
     `magnetization J ν o g`, and `spinCov J ν g o v`.
3. **One-site log-moment generating function and magnetization (Section 2)**:
   - `oneSitePartition ν s`, `oneSiteTiltedMeasure ν s`, and `oneSiteMagnetization ν s`.
4. **Rank-one interpolation and magnetization deficit (Section 3.2, `\label{eq:interpolation}`,
   `\label{eq:deficit}`)**:
   - `interpExponent K w t f x`, `interpWeight K w t f x`, `interpPartition K w ν t f`,
     `interpMeasure K w ν t f`, `interpMagnetization K w ν o t f`, and
     `magnetizationDeficit K w ν k g o t q r`.

## Main declarations

* `Papers.«arxiv-2609.10528».emnSupport`
* `Papers.«arxiv-2609.10528».emnPosSupport`
* `Papers.«arxiv-2609.10528».emnPotentialPartition`
* `Papers.«arxiv-2609.10528».emnPotentialDensity`
* `Papers.«arxiv-2609.10528».emnPotentialMeasure`
* `Papers.«arxiv-2609.10528».IsEMNPotential`
* `Papers.«arxiv-2609.10528».IsEMNSingleSiteMeasure`
* `Papers.«arxiv-2609.10528».quadraticTiltMeasure`
* `Papers.«arxiv-2609.10528».symmetricRestrictMeasure`
* `Papers.«arxiv-2609.10528».phiFourPotential`
* `Papers.«arxiv-2609.10528».sinhGordonPotential`
* `Papers.«arxiv-2609.10528».IsFerromagneticCoupling`
* `Papers.«arxiv-2609.10528».gibbsExponent`
* `Papers.«arxiv-2609.10528».gibbsWeight`
* `Papers.«arxiv-2609.10528».gibbsPartition`
* `Papers.«arxiv-2609.10528».gibbsMeasure`
* `Papers.«arxiv-2609.10528».magnetization`
* `Papers.«arxiv-2609.10528».spinCov`
* `Papers.«arxiv-2609.10528».oneSitePartition`
* `Papers.«arxiv-2609.10528».oneSiteTiltedMeasure`
* `Papers.«arxiv-2609.10528».oneSiteMagnetization`
* `Papers.«arxiv-2609.10528».interpExponent`
* `Papers.«arxiv-2609.10528».interpWeight`
* `Papers.«arxiv-2609.10528».interpPartition`
* `Papers.«arxiv-2609.10528».interpMeasure`
* `Papers.«arxiv-2609.10528».interpMagnetization`
* `Papers.«arxiv-2609.10528».magnetizationDeficit`
* `Papers.«arxiv-2609.10528».posCoordFinset`
-/

public section

namespace Papers.arxiv_2609_10528

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. Ellis--Monroe--Newman Single-Site Potential Class (Definition 1.1) -/

/-- The open symmetric support `(-a, a) = {x : ℝ | |x| < a}` for `a : ℝ≥0∞`
(Definition 1.1, `\label{def:class}`). When `a = ⊤`, this is `Set.univ = (-∞, ∞)`. -/
def emnSupport (a : ℝ≥0∞) : Set ℝ :=
  {x : ℝ | ENNReal.ofReal |x| < a}

/-- Definitional expansion of `emnSupport`. -/
theorem emnSupport_def (a : ℝ≥0∞) :
    emnSupport a = {x : ℝ | ENNReal.ofReal |x| < a} := by rfl

@[simp]
theorem mem_emnSupport_iff {a : ℝ≥0∞} {x : ℝ} :
    x ∈ emnSupport a ↔ ENNReal.ofReal |x| < a := by rfl

@[simp]
theorem emnSupport_top : emnSupport ⊤ = Set.univ := by
  ext x
  simp [emnSupport]

theorem emnSupport_ofReal {r : ℝ} (hr : 0 < r) :
    emnSupport (ENNReal.ofReal r) = Set.Ioo (-r) r := by
  ext x
  rw [mem_emnSupport_iff, ENNReal.ofReal_lt_ofReal_iff hr, abs_lt, Set.mem_Ioo]

theorem neg_mem_emnSupport_iff {a : ℝ≥0∞} {x : ℝ} :
    -x ∈ emnSupport a ↔ x ∈ emnSupport a := by
  simp [emnSupport]

theorem isOpen_emnSupport (a : ℝ≥0∞) : IsOpen (emnSupport a) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  · rcases eq_or_ne a 0 with rfl | ha0
    · convert isOpen_empty
      ext x
      simp [emnSupport]
    · have hr : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
      have ha_eq : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
      rw [ha_eq, emnSupport_ofReal hr]
      exact isOpen_Ioo

theorem measurableSet_emnSupport (a : ℝ≥0∞) : MeasurableSet (emnSupport a) :=
  (isOpen_emnSupport a).measurableSet

theorem zero_mem_emnSupport {a : ℝ≥0∞} (ha : 0 < a) : (0 : ℝ) ∈ emnSupport a := by
  simpa [emnSupport] using ha

/-- The positive half-interval `[0, a) = {x : ℝ | 0 ≤ x ∧ x < a}` on which `V_v'` is convex in
Definition 1.1 (`\label{def:class}`). -/
def emnPosSupport (a : ℝ≥0∞) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < a}

/-- Definitional expansion of `emnPosSupport`. -/
theorem emnPosSupport_def (a : ℝ≥0∞) :
    emnPosSupport a = {x : ℝ | 0 ≤ x ∧ ENNReal.ofReal x < a} := by rfl

@[simp]
theorem mem_emnPosSupport_iff {a : ℝ≥0∞} {x : ℝ} :
    x ∈ emnPosSupport a ↔ 0 ≤ x ∧ ENNReal.ofReal x < a := by rfl

@[simp]
theorem emnPosSupport_top : emnPosSupport ⊤ = Set.Ici 0 := by
  ext x
  simp [emnPosSupport]

theorem emnPosSupport_ofReal {r : ℝ} (hr : 0 < r) :
    emnPosSupport (ENNReal.ofReal r) = Set.Ico 0 r := by
  ext x
  rw [mem_emnPosSupport_iff, Set.mem_Ico]
  constructor
  · rintro ⟨hx0, hxa⟩
    exact ⟨hx0, (ENNReal.ofReal_lt_ofReal_iff hr).mp hxa⟩
  · rintro ⟨hx0, hxr⟩
    exact ⟨hx0, (ENNReal.ofReal_lt_ofReal_iff hr).mpr hxr⟩

theorem emnPosSupport_subset_emnSupport (a : ℝ≥0∞) :
    emnPosSupport a ⊆ emnSupport a := by
  intro x hx
  rw [mem_emnPosSupport_iff] at hx
  rw [mem_emnSupport_iff, abs_of_nonneg hx.1]
  exact hx.2

theorem convex_emnPosSupport (a : ℝ≥0∞) : Convex ℝ (emnPosSupport a) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [emnPosSupport_top]
    exact convex_Ici 0
  · rcases eq_or_ne a 0 with rfl | ha0
    · convert convex_empty
      ext x
      simp [emnPosSupport]
    · have hr : 0 < a.toReal := ENNReal.toReal_pos ha0 ha
      have ha_eq : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
      rw [ha_eq, emnPosSupport_ofReal hr]
      exact convex_Ico 0 a.toReal

/-- Single-site normalizing partition function `Z_v := \int_{-a_v}^{a_v} e^{-V_v(x)} dx`
from Definition 1.1 (`\label{def:class}`). -/
noncomputable def emnPotentialPartition (a : ℝ≥0∞) (V : ℝ → ℝ) : ℝ :=
  ∫ x in emnSupport a, Real.exp (-V x)

/-- Definitional expansion of `emnPotentialPartition`. -/
theorem emnPotentialPartition_def (a : ℝ≥0∞) (V : ℝ → ℝ) :
    emnPotentialPartition a V = ∫ x in emnSupport a, Real.exp (-V x) := by rfl

/-- Single-site probability density `Z_v⁻¹ 1_{|x| < a_v} e^{-V_v(x)}` with respect to Lebesgue
measure from Definition 1.1 (`\label{eq:potential-class}`). -/
noncomputable def emnPotentialDensity (a : ℝ≥0∞) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  (emnSupport a).indicator (fun y ↦ Real.exp (-V y) / emnPotentialPartition a V) x

/-- Definitional expansion of `emnPotentialDensity`. -/
theorem emnPotentialDensity_def (a : ℝ≥0∞) (V : ℝ → ℝ) (x : ℝ) :
    emnPotentialDensity a V x =
      (emnSupport a).indicator (fun y ↦ Real.exp (-V y) / emnPotentialPartition a V) x := by rfl

@[simp]
theorem emnPotentialDensity_of_mem {a : ℝ≥0∞} {V : ℝ → ℝ} {x : ℝ} (hx : x ∈ emnSupport a) :
    emnPotentialDensity a V x = Real.exp (-V x) / emnPotentialPartition a V :=
  Set.indicator_of_mem hx _

@[simp]
theorem emnPotentialDensity_of_notMem {a : ℝ≥0∞} {V : ℝ → ℝ} {x : ℝ} (hx : x ∉ emnSupport a) :
    emnPotentialDensity a V x = 0 :=
  Set.indicator_of_notMem hx _

/-- Single-site probability measure `\nu_v(dx) = Z_v⁻¹ 1_{|x| < a_v} e^{-V_v(x)} dx`
from Definition 1.1 (`\label{eq:potential-class}`). -/
noncomputable def emnPotentialMeasure (a : ℝ≥0∞) (V : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (emnPotentialDensity a V x))

/-- Definitional expansion of `emnPotentialMeasure`. -/
theorem emnPotentialMeasure_def (a : ℝ≥0∞) (V : ℝ → ℝ) :
    emnPotentialMeasure a V =
      volume.withDensity (fun x ↦ ENNReal.ofReal (emnPotentialDensity a V x)) := by rfl

/-- Predicate characterizing an Ellis--Monroe--Newman potential pair `(a, V)` as in
Definition 1.1 (`\label{def:class}`): `0 < a ≤ ∞`, `V ∈ C¹((-a, a))` is even on `(-a, a)`,
`V'` is convex on `[0, a)`, and `Z := \int_{-a}^a e^{-V(x)} dx < ∞`. -/
def IsEMNPotential (a : ℝ≥0∞) (V : ℝ → ℝ) : Prop :=
  0 < a ∧
  ContDiffOn ℝ 1 V (emnSupport a) ∧
  (∀ x ∈ emnSupport a, V (-x) = V x) ∧
  ConvexOn ℝ (emnPosSupport a) (deriv V) ∧
  IntegrableOn (fun x ↦ Real.exp (-V x)) (emnSupport a) volume

/-- Definitional expansion of `IsEMNPotential`. -/
theorem isEMNPotential_def (a : ℝ≥0∞) (V : ℝ → ℝ) :
    IsEMNPotential a V =
      (0 < a ∧
       ContDiffOn ℝ 1 V (emnSupport a) ∧
       (∀ x ∈ emnSupport a, V (-x) = V x) ∧
       ConvexOn ℝ (emnPosSupport a) (deriv V) ∧
       IntegrableOn (fun x ↦ Real.exp (-V x)) (emnSupport a) volume) := by rfl

@[simp]
theorem isEMNPotential_iff {a : ℝ≥0∞} {V : ℝ → ℝ} :
    IsEMNPotential a V ↔
      0 < a ∧
      ContDiffOn ℝ 1 V (emnSupport a) ∧
      (∀ x ∈ emnSupport a, V (-x) = V x) ∧
      ConvexOn ℝ (emnPosSupport a) (deriv V) ∧
      IntegrableOn (fun x ↦ Real.exp (-V x)) (emnSupport a) volume := by rfl

/-- Predicate stating that a Borel measure `\nu` on `ℝ` belongs to the single-site potential class
of Definition 1.1 (`\label{def:class}`, `\label{eq:potential-class}`). -/
def IsEMNSingleSiteMeasure (ν : Measure ℝ) : Prop :=
  ∃ (a : ℝ≥0∞) (V : ℝ → ℝ), IsEMNPotential a V ∧ ν = emnPotentialMeasure a V

/-- Definitional expansion of `IsEMNSingleSiteMeasure`. -/
theorem isEMNSingleSiteMeasure_def (ν : Measure ℝ) :
    IsEMNSingleSiteMeasure ν =
      (∃ (a : ℝ≥0∞) (V : ℝ → ℝ), IsEMNPotential a V ∧ ν = emnPotentialMeasure a V) := by rfl

@[simp]
theorem isEMNSingleSiteMeasure_iff {ν : Measure ℝ} :
    IsEMNSingleSiteMeasure ν ↔
      ∃ (a : ℝ≥0∞) (V : ℝ → ℝ), IsEMNPotential a V ∧ ν = emnPotentialMeasure a V := by rfl

/-- Quadratic modification and renormalization of a single-site measure `\nu` by `e^{-c x^2}`
(Lemma 2.1, `\label{lem:one-site}`). -/
noncomputable def quadraticTiltMeasure (ν : Measure ℝ) (c : ℝ) : Measure ℝ :=
  ν.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-c * x ^ 2) / ∫ y, Real.exp (-c * y ^ 2) ∂ν))

/-- Definitional expansion of `quadraticTiltMeasure`. -/
theorem quadraticTiltMeasure_def (ν : Measure ℝ) (c : ℝ) :
    quadraticTiltMeasure ν c =
      ν.withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-c * x ^ 2) / ∫ y, Real.exp (-c * y ^ 2) ∂ν)) := by
  rfl

/-- Symmetric restriction of a single-site measure `\nu` to `[-L, L]` and renormalization
(Lemma 2.1, `\label{lem:one-site}`, and Section 3.1, `\label{sec:truncation}`). -/
noncomputable def symmetricRestrictMeasure (ν : Measure ℝ) (L : ℝ) : Measure ℝ :=
  ν.withDensity
    (fun x ↦ ENNReal.ofReal ((Set.Icc (-L) L).indicator (fun _ ↦ 1 / ν.real (Set.Icc (-L) L)) x))

/-- Definitional expansion of `symmetricRestrictMeasure`. -/
theorem symmetricRestrictMeasure_def (ν : Measure ℝ) (L : ℝ) :
    symmetricRestrictMeasure ν L =
      ν.withDensity (fun x ↦
        ENNReal.ofReal ((Set.Icc (-L) L).indicator (fun _ ↦ 1 / ν.real (Set.Icc (-L) L)) x)) := by
  rfl

/-- The `\varphi^4` single-site potential `V(x) = \alpha x^4 + \beta x^2` from Remark 1.2. -/
def phiFourPotential (α β : ℝ) (x : ℝ) : ℝ :=
  α * x ^ 4 + β * x ^ 2

/-- Definitional expansion of `phiFourPotential`. -/
theorem phiFourPotential_def (α β : ℝ) (x : ℝ) :
    phiFourPotential α β x = α * x ^ 4 + β * x ^ 2 := by rfl

@[simp]
theorem phiFourPotential_apply (α β x : ℝ) :
    phiFourPotential α β x = α * x ^ 4 + β * x ^ 2 := by rfl

/-- The sinh-Gordon (`\cosh`) single-site potential `V(x) = \alpha \cosh x + \beta x^2`
from Remark 1.2. -/
noncomputable def sinhGordonPotential (α β : ℝ) (x : ℝ) : ℝ :=
  α * Real.cosh x + β * x ^ 2

/-- Definitional expansion of `sinhGordonPotential`. -/
theorem sinhGordonPotential_def (α β : ℝ) (x : ℝ) :
    sinhGordonPotential α β x = α * Real.cosh x + β * x ^ 2 := by rfl

@[simp]
theorem sinhGordonPotential_apply (α β x : ℝ) :
    sinhGordonPotential α β x = α * Real.cosh x + β * x ^ 2 := by rfl

/-! ### 2. Multi-Site Continuous-Spin Ferromagnetic Gibbs Model (Section 1.1) -/

/-- Standing coupling conditions for a finite ferromagnetic graph model (Section 1.1, lines 89--91):
`J_{uv} = J_{vu} ≥ 0` and `J_{vv} = 0`. -/
def IsFerromagneticCoupling {V : Type*} (J : Matrix V V ℝ) : Prop :=
  J.IsSymm ∧ ProbabilityTheory.IsFerromagnetic J ∧ ∀ v : V, J v v = 0

/-- Definitional expansion of `IsFerromagneticCoupling`. -/
theorem isFerromagneticCoupling_def {V : Type*} (J : Matrix V V ℝ) :
    IsFerromagneticCoupling J =
      (J.IsSymm ∧ ProbabilityTheory.IsFerromagnetic J ∧ ∀ v : V, J v v = 0) := by rfl

@[simp]
theorem isFerromagneticCoupling_iff {V : Type*} {J : Matrix V V ℝ} :
    IsFerromagneticCoupling J ↔
      J.IsSymm ∧ ProbabilityTheory.IsFerromagnetic J ∧ ∀ v : V, J v v = 0 := by rfl

theorem IsFerromagneticCoupling.nonneg {V : Type*} {J : Matrix V V ℝ}
    (hJ : IsFerromagneticCoupling J) (u v : V) : 0 ≤ J u v := by
  by_cases huv : u = v
  · subst huv
    rw [hJ.2.2 u]
  · exact (ProbabilityTheory.isFerromagnetic_iff.mp hJ.2.1) u v huv

theorem IsFerromagneticCoupling.symm_apply {V : Type*} {J : Matrix V V ℝ}
    (hJ : IsFerromagneticCoupling J) (u v : V) : J u v = J v u := by
  have h := congr_fun (congr_fun hJ.1 u) v
  simpa [Matrix.transpose_apply] using h.symm

/-- Interaction and field exponent `\frac{1}{2} \sum_{u,v} J_{uv} x_u x_v + \sum_v g_v x_v`
appearing in the Gibbs measure (`\label{eq:gibbs}`). Under `IsFerromagneticCoupling J`,
`\frac{1}{2} \sum_{u,v} J_{uv} x_u x_v` equals `\sum_{u < v} J_{uv} x_u x_v` for any linear order
on `V`. -/
noncomputable def gibbsExponent {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (g : V → ℝ) (x : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, J u v * x u * x v) + ∑ v : V, g v * x v

/-- Definitional expansion of `gibbsExponent`. -/
theorem gibbsExponent_def {V : Type*} [Fintype V] (J : Matrix V V ℝ) (g : V → ℝ) (x : V → ℝ) :
    gibbsExponent J g x =
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, J u v * x u * x v) + ∑ v : V, g v * x v := by rfl

/-- Unnormalized Gibbs Boltzmann weight `\exp(\sum_{u<v} J_{uv} x_u x_v + \sum_v g_v x_v)`
from `\eqref{eq:gibbs}`. -/
noncomputable def gibbsWeight {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (g : V → ℝ) (x : V → ℝ) : ℝ :=
  Real.exp (gibbsExponent J g x)

/-- Definitional expansion of `gibbsWeight`. -/
theorem gibbsWeight_def {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (g : V → ℝ) (x : V → ℝ) :
    gibbsWeight J g x = Real.exp (gibbsExponent J g x) := by rfl

theorem gibbsWeight_pos {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (g : V → ℝ) (x : V → ℝ) : 0 < gibbsWeight J g x :=
  Real.exp_pos _

theorem gibbsWeight_nonneg {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (g : V → ℝ) (x : V → ℝ) : 0 ≤ gibbsWeight J g x :=
  (Real.exp_pos _).le

/-- Partition function
`Z(g) = \int \exp(\sum_{u<v} J_{uv} x_u x_v + \sum_v g_v x_v) \prod_v \nu_v(dx_v)`
from `\eqref{eq:gibbs}`. -/
noncomputable def gibbsPartition {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) (g : V → ℝ) : ℝ :=
  ∫ x, gibbsWeight J g x ∂Measure.pi ν

/-- Definitional expansion of `gibbsPartition`. -/
theorem gibbsPartition_def {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) (g : V → ℝ) :
    gibbsPartition J ν g = ∫ x, gibbsWeight J g x ∂Measure.pi ν := by rfl

/-- Continuous-spin Gibbs probability measure `\mu_g` defined in `\eqref{eq:gibbs}`. -/
noncomputable def gibbsMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) (g : V → ℝ) : Measure (V → ℝ) :=
  (Measure.pi ν).withDensity (fun x ↦ ENNReal.ofReal (gibbsWeight J g x / gibbsPartition J ν g))

/-- Definitional expansion of `gibbsMeasure`. -/
theorem gibbsMeasure_def {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) (g : V → ℝ) :
    gibbsMeasure J ν g =
      (Measure.pi ν).withDensity
        (fun x ↦ ENNReal.ofReal (gibbsWeight J g x / gibbsPartition J ν g)) := by rfl

/-- Site magnetization `m_o(g) = \int x_o \mu_g(dx)` at vertex `o \in V` and external field `g`
(Section 1.1, line 107). -/
noncomputable def magnetization {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) (o : V) (g : V → ℝ) : ℝ :=
  ∫ x, x o ∂gibbsMeasure J ν g

/-- Definitional expansion of `magnetization`. -/
theorem magnetization_def {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) (o : V) (g : V → ℝ) :
    magnetization J ν o g = ∫ x, x o ∂gibbsMeasure J ν g := by rfl

/-- Spin-spin covariance `\Cov_g(x_o, x_v)` under `\mu_g` (Section 1.1, lines 105, 168, 180),
defined via Mathlib's canonical `ProbabilityTheory.covariance`. -/
noncomputable def spinCov {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) (g : V → ℝ) (o v : V) : ℝ :=
  cov[fun x : V → ℝ ↦ x o, fun x : V → ℝ ↦ x v; gibbsMeasure J ν g]

/-- Definitional expansion of `spinCov`. -/
theorem spinCov_def {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) (g : V → ℝ) (o v : V) :
    spinCov J ν g o v = cov[fun x : V → ℝ ↦ x o, fun x : V → ℝ ↦ x v; gibbsMeasure J ν g] := by
  rfl

@[simp]
theorem spinCov_eq_covariance {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) (g : V → ℝ) (o v : V) :
    spinCov J ν g o v = cov[fun x : V → ℝ ↦ x o, fun x : V → ℝ ↦ x v; gibbsMeasure J ν g] := by
  rfl

/-! ### 3. One-Site Log-Partition Function and Magnetization (Section 2) -/

/-- One-site exponential moment `Z(s) = \int e^{s x} \nu(dx)` (Section 2, line 201). -/
noncomputable def oneSitePartition (ν : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x, Real.exp (s * x) ∂ν

/-- Definitional expansion of `oneSitePartition`. -/
theorem oneSitePartition_def (ν : Measure ℝ) (s : ℝ) :
    oneSitePartition ν s = ∫ x, Real.exp (s * x) ∂ν := by rfl

/-- One-site exponentially tilted measure `\nu_s(dx) = Z(s)⁻¹ e^{s x} \nu(dx)` (Section 2). -/
noncomputable def oneSiteTiltedMeasure (ν : Measure ℝ) (s : ℝ) : Measure ℝ :=
  ν.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (s * x) / oneSitePartition ν s))

/-- Definitional expansion of `oneSiteTiltedMeasure`. -/
theorem oneSiteTiltedMeasure_def (ν : Measure ℝ) (s : ℝ) :
    oneSiteTiltedMeasure ν s =
      ν.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (s * x) / oneSitePartition ν s)) := by rfl

/-- One-site magnetization `m(s) = \frac{d}{ds} \log \int e^{s x} \nu(dx)`
(Section 2, line 201). -/
noncomputable def oneSiteMagnetization (ν : Measure ℝ) (s : ℝ) : ℝ :=
  deriv (fun t ↦ Real.log (oneSitePartition ν t)) s

/-- Definitional expansion of `oneSiteMagnetization`. -/
theorem oneSiteMagnetization_def (ν : Measure ℝ) (s : ℝ) :
    oneSiteMagnetization ν s = deriv (fun t ↦ Real.log (oneSitePartition ν t)) s := by rfl

/-! ### 4. Rank-One Interpolation and Magnetization Deficit (Section 3.2) -/

/-- Exponent in the rank-one interpolated partition function `\eqref{eq:interpolation}`:
`\frac{1}{2} \sum_{u,v} K_{uv} x_u x_v + f \cdot x + \frac{t}{2} (w \cdot x)^2`
`- \frac{1}{2} \sum_v w_v^2 x_v^2`. -/
noncomputable def interpExponent {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f : V → ℝ) (x : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, K u v * x u * x v) +
    (∑ v : V, f v * x v) +
    (t / 2 : ℝ) * (∑ v : V, w v * x v) ^ 2 -
    (1 / 2 : ℝ) * (∑ v : V, w v ^ 2 * x v ^ 2)

/-- Definitional expansion of `interpExponent`. -/
theorem interpExponent_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f : V → ℝ) (x : V → ℝ) :
    interpExponent K w t f x =
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, K u v * x u * x v) +
        (∑ v : V, f v * x v) +
        (t / 2 : ℝ) * (∑ v : V, w v * x v) ^ 2 -
        (1 / 2 : ℝ) * (∑ v : V, w v ^ 2 * x v ^ 2) := by rfl

/-- Unnormalized integrand `\exp(interpExponent K w t f x)` in `\eqref{eq:interpolation}`. -/
noncomputable def interpWeight {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f : V → ℝ) (x : V → ℝ) : ℝ :=
  Real.exp (interpExponent K w t f x)

/-- Definitional expansion of `interpWeight`. -/
theorem interpWeight_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f : V → ℝ) (x : V → ℝ) :
    interpWeight K w t f x = Real.exp (interpExponent K w t f x) := by rfl

theorem interpWeight_pos {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (t : ℝ) (f : V → ℝ) (x : V → ℝ) :
    0 < interpWeight K w t f x :=
  Real.exp_pos _

/-- Rank-one interpolated partition function `Z(t, f)` defined in `\eqref{eq:interpolation}`. -/
noncomputable def interpPartition {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (t : ℝ) (f : V → ℝ) : ℝ :=
  ∫ x, interpWeight K w t f x ∂Measure.pi ν

/-- Definitional expansion of `interpPartition`. -/
theorem interpPartition_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (t : ℝ) (f : V → ℝ) :
    interpPartition K w ν t f = ∫ x, interpWeight K w t f x ∂Measure.pi ν := by rfl

/-- Gibbs measure at interpolation parameter `(t, f)` obtained by normalizing the integrand in
`\eqref{eq:interpolation}` (Section 3.2, lines 312--314). -/
noncomputable def interpMeasure {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (t : ℝ) (f : V → ℝ) :
    Measure (V → ℝ) :=
  (Measure.pi ν).withDensity
    (fun x ↦ ENNReal.ofReal (interpWeight K w t f x / interpPartition K w ν t f))

/-- Definitional expansion of `interpMeasure`. -/
theorem interpMeasure_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (t : ℝ) (f : V → ℝ) :
    interpMeasure K w ν t f =
      (Measure.pi ν).withDensity
        (fun x ↦ ENNReal.ofReal (interpWeight K w t f x / interpPartition K w ν t f)) := by rfl

/-- Interpolated site magnetization `m_o(t, f)` from `\eqref{eq:interpolation}`. -/
noncomputable def interpMagnetization {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (o : V) (t : ℝ) (f : V → ℝ) : ℝ :=
  ∫ x, x o ∂interpMeasure K w ν t f

/-- Definitional expansion of `interpMagnetization`. -/
theorem interpMagnetization_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (o : V) (t : ℝ) (f : V → ℝ) :
    interpMagnetization K w ν o t f = ∫ x, x o ∂interpMeasure K w ν t f := by rfl

/-- Interpolated covariance `\Cov_{t,f}(x_o, x_v)` under `interpMeasure K w ν t f`
(Section 3.2, lines 312--314). -/
noncomputable def interpCov {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (t : ℝ) (f : V → ℝ) (o v : V) : ℝ :=
  cov[fun x : V → ℝ ↦ x o, fun x : V → ℝ ↦ x v; interpMeasure K w ν t f]

/-- Definitional expansion of `interpCov`. -/
theorem interpCov_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (t : ℝ) (f : V → ℝ) (o v : V) :
    interpCov K w ν t f o v =
      cov[fun x : V → ℝ ↦ x o, fun x : V → ℝ ↦ x v; interpMeasure K w ν t f] := by rfl

/-- Magnetization deficit `D_o(t, q, r) = 2 m_o^0 - m_o^+ - m_o^-` defined in `\eqref{eq:deficit}`,
where `m^0 = m(t, k + q w)` and `m^\pm = m(t, k + (q \pm r) w \pm g)`. -/
noncomputable def magnetizationDeficit {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k g : V → ℝ)
    (o : V) (t q r : ℝ) : ℝ :=
  2 * interpMagnetization K w ν o t (k + q • w) -
    interpMagnetization K w ν o t (k + (q + r) • w + g) -
    interpMagnetization K w ν o t (k + (q - r) • w - g)

/-- Definitional expansion of `magnetizationDeficit`. -/
theorem magnetizationDeficit_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k g : V → ℝ)
    (o : V) (t q r : ℝ) :
    magnetizationDeficit K w ν k g o t q r =
      2 * interpMagnetization K w ν o t (k + q • w) -
        interpMagnetization K w ν o t (k + (q + r) • w + g) -
        interpMagnetization K w ν o t (k + (q - r) • w - g) := by rfl

/-- Set of vertices `V_+ = {v \in V : h_v > 0}` where the field increment `h` is strictly positive
(Section 3.3, line 433). -/
noncomputable def posCoordFinset {V : Type*} [Fintype V] (h : V → ℝ) : Finset V :=
  @Finset.filter V (fun v ↦ 0 < h v) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `posCoordFinset`. -/
theorem posCoordFinset_def {V : Type*} [Fintype V] (h : V → ℝ) :
    posCoordFinset h =
      @Finset.filter V (fun v ↦ 0 < h v) (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_posCoordFinset_iff {V : Type*} [Fintype V] {h : V → ℝ} {v : V} :
    v ∈ posCoordFinset h ↔ 0 < h v := by
  simp [posCoordFinset]

/-! ### 5. Foundational Properties, Normalization, and Global Spin-Flip Symmetry -/

theorem IsEMNPotential.emnPotentialPartition_pos {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) : 0 < emnPotentialPartition a V := by
  rw [emnPotentialPartition_def, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun x ↦ Real.exp (-V x)) ∩ emnSupport a = emnSupport a := by
      ext x
      simp [Function.mem_support, Real.exp_ne_zero]
    rw [hsupp, pos_iff_ne_zero]
    exact (isOpen_emnSupport a).measure_ne_zero volume ⟨0, zero_mem_emnSupport h.1⟩
  · exact Eventually.of_forall fun x ↦ (Real.exp_pos _).le
  · exact h.2.2.2.2

theorem IsEMNPotential.emnPotentialDensity_nonneg {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) (x : ℝ) : 0 ≤ emnPotentialDensity a V x := by
  rw [emnPotentialDensity_def]
  exact Set.indicator_nonneg (fun y _ ↦ div_nonneg (Real.exp_pos _).le
    h.emnPotentialPartition_pos.le) x

theorem IsEMNPotential.emnPotentialDensity_neg {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) (x : ℝ) :
    emnPotentialDensity a V (-x) = emnPotentialDensity a V x := by
  by_cases hx : x ∈ emnSupport a
  · have hnx : -x ∈ emnSupport a := neg_mem_emnSupport_iff.mpr hx
    rw [emnPotentialDensity_of_mem hnx, emnPotentialDensity_of_mem hx, h.2.2.1 x hx]
  · have hnx : -x ∉ emnSupport a := fun h' ↦ hx (neg_mem_emnSupport_iff.mp h')
    rw [emnPotentialDensity_of_notMem hnx, emnPotentialDensity_of_notMem hx]

theorem IsEMNPotential.integrable_emnPotentialDensity {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) : Integrable (emnPotentialDensity a V) volume := by
  rw [funext (emnPotentialDensity_def a V), integrable_indicator_iff (measurableSet_emnSupport a)]
  exact h.2.2.2.2.div_const (emnPotentialPartition a V)

theorem IsEMNPotential.aemeasurable_emnPotentialDensity {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) : AEMeasurable (emnPotentialDensity a V) volume :=
  h.integrable_emnPotentialDensity.aemeasurable

theorem IsEMNPotential.integral_emnPotentialDensity {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) : ∫ x, emnPotentialDensity a V x = 1 := by
  rw [funext (emnPotentialDensity_def a V), integral_indicator (measurableSet_emnSupport a),
    MeasureTheory.integral_div, ← emnPotentialPartition_def,
    div_self h.emnPotentialPartition_pos.ne']

theorem IsEMNPotential.isProbabilityMeasure {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) : IsProbabilityMeasure (emnPotentialMeasure a V) := by
  refine ⟨?_⟩
  rw [emnPotentialMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable_emnPotentialDensity
      (Eventually.of_forall h.emnPotentialDensity_nonneg),
    h.integral_emnPotentialDensity, ENNReal.ofReal_one]

theorem IsEMNSingleSiteMeasure.isProbabilityMeasure {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) : IsProbabilityMeasure ν := by
  rcases hν with ⟨a, V, h, rfl⟩
  exact h.isProbabilityMeasure

theorem IsEMNPotential.integral_emnPotentialMeasure {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) (f : ℝ → ℝ) :
    ∫ x, f x ∂emnPotentialMeasure a V =
      (∫ x in emnSupport a, f x * Real.exp (-V x)) / emnPotentialPartition a V := by
  rw [emnPotentialMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal h.aemeasurable_emnPotentialDensity
      (Eventually.of_forall h.emnPotentialDensity_nonneg)]
  have hcongr : (fun x ↦ emnPotentialDensity a V x • f x) =
      (emnSupport a).indicator
        (fun x ↦ (f x * Real.exp (-V x)) / emnPotentialPartition a V) := by
    ext x
    by_cases hx : x ∈ emnSupport a
    · rw [Set.indicator_of_mem hx, emnPotentialDensity_of_mem hx, smul_eq_mul]
      ring
    · rw [Set.indicator_of_notMem hx, emnPotentialDensity_of_notMem hx, zero_smul]
  rw [hcongr, integral_indicator (measurableSet_emnSupport a), MeasureTheory.integral_div]

theorem IsEMNPotential.integrable_emnPotentialMeasure_iff {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) {f : ℝ → ℝ} :
    Integrable f (emnPotentialMeasure a V) ↔
      IntegrableOn (fun x ↦ f x * Real.exp (-V x)) (emnSupport a) volume := by
  rw [emnPotentialMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff h.aemeasurable_emnPotentialDensity
      (Eventually.of_forall h.emnPotentialDensity_nonneg)]
  have hcongr : (fun x ↦ emnPotentialDensity a V x • f x) =
      (emnSupport a).indicator
        (fun x ↦ (f x * Real.exp (-V x)) / emnPotentialPartition a V) := by
    ext x
    by_cases hx : x ∈ emnSupport a
    · rw [Set.indicator_of_mem hx, emnPotentialDensity_of_mem hx, smul_eq_mul]
      ring
    · rw [Set.indicator_of_notMem hx, emnPotentialDensity_of_notMem hx, zero_smul]
  rw [hcongr, integrable_indicator_iff (measurableSet_emnSupport a)]
  constructor
  · intro hint
    have hmul := hint.mul_const (emnPotentialPartition a V)
    simpa only [IntegrableOn, div_mul_cancel₀ _ h.emnPotentialPartition_pos.ne'] using hmul
  · intro hint
    exact hint.div_const (emnPotentialPartition a V)

theorem IsEMNPotential.measurePreserving_neg {a : ℝ≥0∞} {V : ℝ → ℝ}
    (h : IsEMNPotential a V) :
    MeasurePreserving Neg.neg (emnPotentialMeasure a V) (emnPotentialMeasure a V) := by
  refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_neg hs, emnPotentialMeasure_def,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) (volume : Measure ℝ) :=
    ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hcomp := hmp.setLIntegral_comp_preimage_emb hemb
    (fun x ↦ ENNReal.ofReal (emnPotentialDensity a V x)) s
  simpa [h.emnPotentialDensity_neg] using hcomp

theorem IsEMNSingleSiteMeasure.measurePreserving_neg {ν : Measure ℝ}
    (hν : IsEMNSingleSiteMeasure ν) : MeasurePreserving Neg.neg ν ν := by
  rcases hν with ⟨a, V, h, rfl⟩
  exact h.measurePreserving_neg

theorem gibbsExponent_neg_neg {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (g x : V → ℝ) :
    gibbsExponent J (-g) (-x) = gibbsExponent J g x := by
  simp only [gibbsExponent_def, Pi.neg_apply, mul_neg, neg_mul, neg_neg]

theorem gibbsWeight_neg_neg {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (g x : V → ℝ) :
    gibbsWeight J (-g) (-x) = gibbsWeight J g x := by
  rw [gibbsWeight_def, gibbsWeight_def, gibbsExponent_neg_neg]

theorem continuous_gibbsExponent {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (g : V → ℝ) : Continuous (gibbsExponent J g) := by
  unfold gibbsExponent
  fun_prop

theorem continuous_gibbsWeight {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (g : V → ℝ) : Continuous (gibbsWeight J g) := by
  unfold gibbsWeight
  exact Real.continuous_exp.comp (continuous_gibbsExponent J g)

theorem gibbsPartition_pos {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    {g : V → ℝ} (hint : Integrable (gibbsWeight J g) (Measure.pi ν)) :
    0 < gibbsPartition J ν g := by
  rw [gibbsPartition_def, ← MeasureTheory.setIntegral_univ,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (gibbsWeight J g) ∩ Set.univ = Set.univ := by
      ext x
      simp [Function.mem_support, (gibbsWeight_pos J g x).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  · exact Eventually.of_forall fun x ↦ gibbsWeight_nonneg J g x
  · exact hint.integrableOn

theorem isProbabilityMeasure_gibbsMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ) [∀ v, IsProbabilityMeasure (ν v)]
    {g : V → ℝ} (hint : Integrable (gibbsWeight J g) (Measure.pi ν)) :
    IsProbabilityMeasure (gibbsMeasure J ν g) := by
  have hZ : 0 < gibbsPartition J ν g := gibbsPartition_pos J ν hint
  have hdens_int : Integrable (fun x ↦ gibbsWeight J g x / gibbsPartition J ν g)
      (Measure.pi ν) := hint.div_const (gibbsPartition J ν g)
  have hdens_nn : ∀ x, 0 ≤ gibbsWeight J g x / gibbsPartition J ν g :=
    fun x ↦ div_nonneg (gibbsWeight_nonneg J g x) hZ.le
  refine ⟨?_⟩
  rw [gibbsMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hdens_int (Eventually.of_forall hdens_nn),
    MeasureTheory.integral_div, ← gibbsPartition_def, div_self hZ.ne', ENNReal.ofReal_one]

theorem integral_gibbsMeasure {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (ν : V → Measure ℝ)
    {g : V → ℝ} (hZ : 0 ≤ gibbsPartition J ν g) (F : (V → ℝ) → ℝ) :
    ∫ x, F x ∂gibbsMeasure J ν g =
      (∫ x, F x * gibbsWeight J g x ∂Measure.pi ν) / gibbsPartition J ν g := by
  have hmeas : AEMeasurable (fun x ↦ gibbsWeight J g x / gibbsPartition J ν g) (Measure.pi ν) :=
    ((continuous_gibbsWeight J g).measurable.div_const _).aemeasurable
  have hnn : ∀ x, 0 ≤ gibbsWeight J g x / gibbsPartition J ν g :=
    fun x ↦ div_nonneg (gibbsWeight_nonneg J g x) hZ
  rw [gibbsMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hmeas (Eventually.of_forall hnn)]
  have hcongr : (fun x ↦ (gibbsWeight J g x / gibbsPartition J ν g) • F x) =
      fun x ↦ (F x * gibbsWeight J g x) / gibbsPartition J ν g := by
    ext x
    rw [smul_eq_mul]
    ring
  rw [hcongr, MeasureTheory.integral_div]

theorem measurePreserving_neg_pi {V : Type*} [Fintype V]
    {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v)) :
    MeasurePreserving (fun x : V → ℝ ↦ -x) (Measure.pi ν) (Measure.pi ν) := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).isProbabilityMeasure
  exact measurePreserving_pi ν ν fun v ↦ (hν v).measurePreserving_neg

theorem gibbsPartition_neg {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    (g : V → ℝ) :
    gibbsPartition J ν (-g) = gibbsPartition J ν g := by
  rw [gibbsPartition_def, gibbsPartition_def]
  have hmp := measurePreserving_neg_pi hν
  have hemb : MeasurableEmbedding (fun x : V → ℝ ↦ -x) :=
    (MeasurableEquiv.neg (V → ℝ)).measurableEmbedding
  rw [← hmp.integral_comp hemb (gibbsWeight J (-g))]
  congr 1
  ext x
  exact gibbsWeight_neg_neg J g x

theorem magnetization_neg {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    (o : V) (g : V → ℝ) :
    magnetization J ν o (-g) = -magnetization J ν o g := by
  have hZ_nn : 0 ≤ gibbsPartition J ν g :=
    integral_nonneg fun x ↦ gibbsWeight_nonneg J g x
  have hZ_neg_nn : 0 ≤ gibbsPartition J ν (-g) := by
    rw [gibbsPartition_neg J hν g]
    exact hZ_nn
  rw [magnetization_def, magnetization_def, integral_gibbsMeasure J ν hZ_neg_nn,
    integral_gibbsMeasure J ν hZ_nn, gibbsPartition_neg J hν g]
  have hmp := measurePreserving_neg_pi hν
  have hemb : MeasurableEmbedding (fun x : V → ℝ ↦ -x) :=
    (MeasurableEquiv.neg (V → ℝ)).measurableEmbedding
  rw [← hmp.integral_comp hemb (fun x ↦ x o * gibbsWeight J (-g) x)]
  have hcongr : (fun x : V → ℝ ↦ (-x) o * gibbsWeight J (-g) (-x)) =
      fun x : V → ℝ ↦ -(x o * gibbsWeight J g x) := by
    ext x
    rw [Pi.neg_apply, gibbsWeight_neg_neg, neg_mul]
  rw [hcongr, integral_neg, neg_div]

theorem magnetization_zero {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    (o : V) :
    magnetization J ν o 0 = 0 := by
  have h := magnetization_neg J hν o 0
  rw [neg_zero] at h
  linarith

/-- Equivalence of the two forms of the Ding--Song--Sun inequality `\eqref{eq:dss}` and
`\eqref{eq:midpoint}` in Theorem 1.3 via global spin-flip symmetry `m_o(-f) = -m_o(f)`
(Section 1.1, lines 148--160). -/
theorem dss_ineq_iff_midpoint_nonneg {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) {ν : V → Measure ℝ} (hν : ∀ v, IsEMNSingleSiteMeasure (ν v))
    (o : V) (g h : V → ℝ) :
    (magnetization J ν o (g + h) - magnetization J ν o (g - h) ≤
      2 * magnetization J ν o h) ↔
      0 ≤ 2 * magnetization J ν o h - magnetization J ν o (h + g) -
        magnetization J ν o (h - g) := by
  have hflip : magnetization J ν o (g - h) = -magnetization J ν o (h - g) := by
    have hneg : g - h = -(h - g) := by ext v; simp [sub_eq_add_neg]
    rw [hneg, magnetization_neg J hν o (h - g)]
  have hcomm : g + h = h + g := add_comm g h
  rw [hflip, hcomm]
  constructor <;> intro hineq <;> linarith

theorem gibbsExponent_eq_sum_lt {V : Type*} [Fintype V] [LinearOrder V]
    {J : Matrix V V ℝ} (hJ : IsFerromagneticCoupling J) (g x : V → ℝ) :
    gibbsExponent J g x =
      (∑ u : V, ∑ v ∈ Finset.univ.filter (u < ·), J u v * x u * x v) + ∑ v : V, g v * x v := by
  rw [gibbsExponent_def]
  congr 1
  have hdouble : (∑ u : V, ∑ v : V, J u v * x u * x v) =
      2 * (∑ u : V, ∑ v ∈ Finset.univ.filter (u < ·), J u v * x u * x v) := by
    have hsplit : ∀ u : V, (∑ v : V, J u v * x u * x v) =
        (∑ v ∈ Finset.univ.filter (u < ·), J u v * x u * x v) +
        (∑ v ∈ Finset.univ.filter (· < u), J u v * x u * x v) := fun u ↦ by
      rw [← Finset.sum_union]
      · refine Finset.sum_bij_ne_zero (fun v _ _ ↦ v) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_
          (fun _ _ _ ↦ rfl)
        · intro v _ hne
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          rcases lt_trichotomy u v with hlt | rfl | hgt
          · exact Or.inl ⟨Finset.mem_univ v, hlt⟩
          · exfalso
            apply hne
            simp [hJ.2.2 u]
          · exact Or.inr ⟨Finset.mem_univ v, hgt⟩
        · intro v hv hne
          exact ⟨v, Finset.mem_univ v, hne, rfl⟩
      · rw [Finset.disjoint_filter]
        intro v _ h1 h2
        exact lt_asymm h1 h2
    simp_rw [hsplit, Finset.sum_add_distrib, two_mul]
    congr 1
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ (fun p hp ↦ ⟨⟨p.2, p.1⟩, ?_, rfl⟩) ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      cases h
      rfl
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · rintro ⟨u, v⟩ _
      dsimp
      rw [hJ.symm_apply u v]
      ring
  linarith

end Papers.arxiv_2609_10528

end
