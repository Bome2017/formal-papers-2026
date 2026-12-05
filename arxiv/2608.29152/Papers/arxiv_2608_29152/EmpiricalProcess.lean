module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Belomestny, "Uniform Statistical
   Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on
   the Regularization Parameter", arXiv:2608.29152 (v1), https://arxiv.org/abs/2608.29152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29152.Basic
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Normalized Gibbs Kernel Sections and Empirical Process Entropy Bounds

Normalized population and parameterized Gibbs sections (`r_x^ν`, `s_y^μ`, `s_{u,y}^μ`, `r_{u,x}^ν`),
covering-number transfer under Lipschitz parameterizations, and the Dudley–McDiarmid concentration
inequality for bounded classes on compact metric spaces, formalized from Sections 3 and 4 of
Denis Belomestny, *Uniform Statistical Convergence of Empirical Sinkhorn Potentials with
Exponential and Polynomial Dependence on the Regularization Parameter* (`arXiv:2608.29152v1`).

## Main declarations

- `Papers.«arxiv-2608.29152».normSectionY`, `Papers.«arxiv-2608.29152».normSectionX`,
  `Papers.«arxiv-2608.29152».normSectionContinuousY`,
  `Papers.«arxiv-2608.29152».normSectionContinuousX`,
  `Papers.«arxiv-2608.29152».normSectionClassY`, `Papers.«arxiv-2608.29152».normSectionClassX`:
  normalized population Gibbs kernel sections and their continuous function classes.
- `Papers.«arxiv-2608.29152».paramSectionX`, `Papers.«arxiv-2608.29152».paramSectionY`,
  `Papers.«arxiv-2608.29152».paramSectionClassX`, `Papers.«arxiv-2608.29152».paramSectionClassY`:
  parameterized Gibbs sections invariant to additive potential shifts.
- `Papers.«arxiv-2608.29152».coveringNumber_range_le_of_lipschitzWith`,
  `Papers.«arxiv-2608.29152».supCoveringNumber_le_coveringNumber`: covering-number transfer and
  uniform-net bridge.
- `Papers.«arxiv-2608.29152».dudleyConst`, `Papers.«arxiv-2608.29152».empirical_process_sup_bound`:
  Lemma 3.5 (`lem:emp-process`), bounding `sup_{h ∈ F} |(P_n - P) h|` via Dudley's entropy
  integral and McDiarmid's concentration inequality.

## Source correspondence

- Equations (3.1)–(3.2): `normSectionY`, `normSectionX`, `normSectionClassY`, `normSectionClassX`.
- Lemma 3.5 (`lem:emp-process`): `dudleyConst`, `empirical_process_sup_bound`.
- Equations (4.1)–(4.2): `paramSectionX`, `paramSectionY`, `paramSectionClassX`,
  `paramSectionClassY`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_29152

/-! ### 1. Normalized Gibbs Kernel Sections -/

section Sections

variable {X Y : Type*}

/-- Normalized right-marginal Gibbs section
`r_x^ν(y) := exp((g(y) - c(x, y)) / ε) / ∫ z, exp((g(z) - c(x, z)) / ε) dν(z)`. -/
def normSectionY [MeasurableSpace Y] (c : X × Y → ℝ) (ε : ℝ) (ν : Measure Y)
    (g : Y → ℝ) (x : X) (y : Y) : ℝ :=
  Real.exp ((g y - c (x, y)) / ε) / ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν

/-- Definitional expansion of `normSectionY`. -/
theorem normSectionY_def [MeasurableSpace Y] (c : X × Y → ℝ) (ε : ℝ) (ν : Measure Y)
    (g : Y → ℝ) (x : X) (y : Y) :
    normSectionY c ε ν g x y =
      Real.exp ((g y - c (x, y)) / ε) / ∫ z, Real.exp ((g z - c (x, z)) / ε) ∂ν := by
  rfl

/-- Normalized left-marginal Gibbs section
`s_y^μ(x) := exp((f(x) - c(x, y)) / ε) / ∫ z, exp((f(z) - c(z, y)) / ε) dμ(z)`. -/
def normSectionX [MeasurableSpace X] (c : X × Y → ℝ) (ε : ℝ) (μ : Measure X)
    (f : X → ℝ) (y : Y) (x : X) : ℝ :=
  Real.exp ((f x - c (x, y)) / ε) / ∫ z, Real.exp ((f z - c (z, y)) / ε) ∂μ

/-- Definitional expansion of `normSectionX`. -/
theorem normSectionX_def [MeasurableSpace X] (c : X × Y → ℝ) (ε : ℝ) (μ : Measure X)
    (f : X → ℝ) (y : Y) (x : X) :
    normSectionX c ε μ f y x =
      Real.exp ((f x - c (x, y)) / ε) / ∫ z, Real.exp ((f z - c (z, y)) / ε) ∂μ := by
  rfl

/-- Parameterized left-marginal Gibbs section `s_{u,y}^μ(x)`. -/
def paramSectionX [MeasurableSpace X] (c : X × Y → ℝ) (ε : ℝ) (μ : Measure X)
    (u : X → ℝ) (y : Y) (x : X) : ℝ :=
  normSectionX c ε μ u y x

/-- Definitional expansion of `paramSectionX`. -/
theorem paramSectionX_def [MeasurableSpace X] (c : X × Y → ℝ) (ε : ℝ) (μ : Measure X)
    (u : X → ℝ) (y : Y) (x : X) :
    paramSectionX c ε μ u y x = normSectionX c ε μ u y x := by
  rfl

/-- Parameterized right-marginal Gibbs section `r_{u,x}^ν(y)` with `g_u := T_μ^X u`. -/
def paramSectionY [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → ℝ) (ε : ℝ)
    (μ : Measure X) (ν : Measure Y) (u : X → ℝ) (x : X) (y : Y) : ℝ :=
  normSectionY c ε ν (sinkhornOpX c ε μ u) x y

/-- Definitional expansion of `paramSectionY`. -/
theorem paramSectionY_def [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → ℝ) (ε : ℝ)
    (μ : Measure X) (ν : Measure Y) (u : X → ℝ) (x : X) (y : Y) :
    paramSectionY c ε μ ν u x y = normSectionY c ε ν (sinkhornOpX c ε μ u) x y := by
  rfl

/-- `normSectionY` integrates to `1` against `ν` when the denominator is positive. -/
theorem integral_normSectionY [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) (g : C(Y, ℝ)) (x : X) :
    ∫ y, normSectionY c ε ν g x y ∂ν = 1 := by
  obtain ⟨Bg, hBg⟩ :=
    isCompact_univ.bddAbove_image (continuous_norm.comp g.continuous).continuousOn
  have hgB : ∀ y, |g y| ≤ max Bg 0 := fun y ↦ (hBg ⟨y, mem_univ y, rfl⟩).trans (le_max_left Bg 0)
  have hpos := integral_exp_sub_div_pos ν hc hε g.continuous.measurable hgB x
  simp only [normSectionY_def, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ hpos.ne'

/-- `normSectionX` integrates to `1` against `μ` when the denominator is positive. -/
theorem integral_normSectionX [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) (y : Y) :
    ∫ x, normSectionX c ε μ f y x ∂μ = 1 :=
  integral_normSectionY μ (hc.comp continuous_swap) hε f y

/-- Shifting `u` by a constant leaves `paramSectionX` invariant when the Gibbs kernel is
integrable. -/
theorem paramSectionX_add_const [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (c : X × Y → ℝ) (ε : ℝ) {u : X → ℝ} (a : ℝ) (y : Y) (x : X)
    (hint : Integrable (fun z ↦ Real.exp ((u z - c (z, y)) / ε)) μ) :
    paramSectionX c ε μ (fun z ↦ u z + a) y x = paramSectionX c ε μ u y x := by
  simp only [paramSectionX_def, normSectionX_def]
  have hnum : Real.exp ((u x + a - c (x, y)) / ε) =
      Real.exp ((u x - c (x, y)) / ε) * Real.exp (a / ε) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden : (∫ z, Real.exp ((u z + a - c (z, y)) / ε) ∂μ) =
      (∫ z, Real.exp ((u z - c (z, y)) / ε) ∂μ) * Real.exp (a / ε) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have hpos : 0 < ∫ z, Real.exp ((u z - c (z, y)) / ε) ∂μ := integral_exp_pos hint
  rw [hnum, hden]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-- Shifting `u` by a constant leaves `paramSectionY` invariant for bounded measurable `u`
and continuous `c` on compact spaces. -/
theorem paramSectionY_add_const [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε) {u : X → ℝ}
    (hm : Measurable u) {B : ℝ} (hB : ∀ z, |u z| ≤ B) (a : ℝ) (x : X) (y : Y) :
    paramSectionY c ε μ ν (fun z ↦ u z + a) x y = paramSectionY c ε μ ν u x y := by
  simp only [paramSectionY_def, normSectionY_def]
  have hgu : ∀ z, sinkhornOpX c ε μ (fun w ↦ u w + a) z = sinkhornOpX c ε μ u z - a := fun z ↦
    sinkhornOpX_add_const μ c hε z
      (integrable_exp_sub_div μ (hc.comp continuous_swap) hε hm hB z) a
  simp_rw [hgu]
  have hnum : Real.exp ((sinkhornOpX c ε μ u y - a - c (x, y)) / ε) =
      Real.exp ((sinkhornOpX c ε μ u y - c (x, y)) / ε) * Real.exp (-a / ε) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden : (∫ z, Real.exp ((sinkhornOpX c ε μ u z - a - c (x, z)) / ε) ∂ν) =
      (∫ z, Real.exp ((sinkhornOpX c ε μ u z - c (x, z)) / ε) ∂ν) * Real.exp (-a / ε) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  rw [hnum, hden]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-- Continuous bundled section `r_x^ν ∈ C(Y, ℝ)`. -/
def normSectionContinuousY [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (ν : Measure Y) (g : C(Y, ℝ)) (x : X) : C(Y, ℝ) where
  toFun := normSectionY c ε ν g x
  continuous_toFun := by
    refine Continuous.div_const ?_ _
    exact Real.continuous_exp.comp
      ((g.continuous.sub (hc.comp (continuous_const.prodMk continuous_id))).div_const ε)

/-- Pointwise evaluation of `normSectionContinuousY`. -/
@[simp]
theorem normSectionContinuousY_apply [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (ν : Measure Y) (g : C(Y, ℝ)) (x : X) (y : Y) :
    normSectionContinuousY c hc ε ν g x y = normSectionY c ε ν g x y := by
  rfl

/-- Continuous bundled section `s_y^μ ∈ C(X, ℝ)`. -/
def normSectionContinuousX [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (f : C(X, ℝ)) (y : Y) : C(X, ℝ) where
  toFun := normSectionX c ε μ f y
  continuous_toFun := (normSectionContinuousY (c ∘ Prod.swap) (hc.comp continuous_swap)
    ε μ f y).continuous

/-- Pointwise evaluation of `normSectionContinuousX`. -/
@[simp]
theorem normSectionContinuousX_apply [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (f : C(X, ℝ)) (y : Y) (x : X) :
    normSectionContinuousX c hc ε μ f y x = normSectionX c ε μ f y x := by
  rfl

/-- The class `R_{ν,ε} = {r_x^ν : x ∈ X} ⊆ C(Y, ℝ)`. -/
def normSectionClassY [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (ν : Measure Y) (g : C(Y, ℝ)) : Set C(Y, ℝ) :=
  Set.range (normSectionContinuousY c hc ε ν g)

/-- Membership in `normSectionClassY`. -/
@[simp]
theorem mem_normSectionClassY_iff [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (ν : Measure Y) (g : C(Y, ℝ)) (h : C(Y, ℝ)) :
    h ∈ normSectionClassY c hc ε ν g ↔ ∃ x : X, normSectionContinuousY c hc ε ν g x = h := by
  rfl

/-- The class `R_{μ,ε} = {s_y^μ : y ∈ Y} ⊆ C(X, ℝ)`. -/
def normSectionClassX [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (f : C(X, ℝ)) : Set C(X, ℝ) :=
  Set.range (normSectionContinuousX c hc ε μ f)

/-- Membership in `normSectionClassX`. -/
@[simp]
theorem mem_normSectionClassX_iff [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (f : C(X, ℝ)) (h : C(X, ℝ)) :
    h ∈ normSectionClassX c hc ε μ f ↔ ∃ y : Y, normSectionContinuousX c hc ε μ f y = h := by
  rfl

/-- Continuous bundled parameterized section `s_{u,y}^μ ∈ C(X, ℝ)`. -/
def paramSectionContinuousX [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (u : C(X, ℝ)) (y : Y) : C(X, ℝ) :=
  normSectionContinuousX c hc ε μ u y

/-- Pointwise evaluation of `paramSectionContinuousX`. -/
@[simp]
theorem paramSectionContinuousX_apply [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (u : C(X, ℝ)) (y : Y) (x : X) :
    paramSectionContinuousX c hc ε μ u y x = paramSectionX c ε μ u y x := by
  rfl

/-- Continuous bundled parameterized section `r_{u,x}^ν ∈ C(Y, ℝ)`. -/
def paramSectionContinuousY [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (u : C(X, ℝ)) (x : X) : C(Y, ℝ) :=
  normSectionContinuousY c hc ε ν
    ⟨sinkhornOpX c ε μ u, continuous_sinkhornOpX μ hc hε u.continuous.measurable
      (B := sSup (Set.range fun z ↦ |u z|)) fun z ↦
        le_csSup (isCompact_range (continuous_abs.comp u.continuous)).bddAbove
          (mem_range_self z)⟩ x

/-- Pointwise evaluation of `paramSectionContinuousY`. -/
@[simp]
theorem paramSectionContinuousY_apply [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (u : C(X, ℝ)) (x : X) (y : Y) :
    paramSectionContinuousY c hc hε μ ν u x y = paramSectionY c ε μ ν u x y := by
  rfl

/-- Shifting `u : C(X, ℝ)` by a constant leaves `paramSectionContinuousX` invariant. -/
theorem paramSectionContinuousX_add_const [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] (u : C(X, ℝ)) (a : ℝ) (y : Y) :
    paramSectionContinuousX c hc ε μ (u + ContinuousMap.const X a) y =
      paramSectionContinuousX c hc ε μ u y := by
  obtain ⟨Bu, hBu⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp u.continuous).continuousOn
  have huB : ∀ z, |u z| ≤ max Bu 0 := fun z ↦ (hBu ⟨z, mem_univ z, rfl⟩).trans (le_max_left Bu 0)
  ext x
  simp only [paramSectionContinuousX_apply]
  exact paramSectionX_add_const μ c ε a y x
    (integrable_exp_sub_div μ (hc.comp continuous_swap) hε u.continuous.measurable huB y)

/-- Shifting `u : C(X, ℝ)` by a constant leaves `paramSectionContinuousY` invariant. -/
theorem paramSectionContinuousY_add_const [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (u : C(X, ℝ)) (a : ℝ) (x : X) :
    paramSectionContinuousY c hc hε μ ν (u + ContinuousMap.const X a) x =
      paramSectionContinuousY c hc hε μ ν u x := by
  obtain ⟨Bu, hBu⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp u.continuous).continuousOn
  have huB : ∀ z, |u z| ≤ max Bu 0 := fun z ↦ (hBu ⟨z, mem_univ z, rfl⟩).trans (le_max_left Bu 0)
  ext y
  simp only [paramSectionContinuousY_apply]
  exact paramSectionY_add_const μ ν hc hε u.continuous.measurable huB a x y

/-- Uniform parameterized section class `S_{μ,ε} = {s_{u,y}^μ : [u] ∈ U_ε, y ∈ Y} ⊆ C(X, ℝ)`. -/
def paramSectionClassX [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (U : Set (PotentialQuotient X)) : Set C(X, ℝ) :=
  {h : C(X, ℝ) | ∃ (u : C(X, ℝ)) (y : Y),
    Submodule.Quotient.mk (p := constSubmodule X) u ∈ U ∧
      h = paramSectionContinuousX c hc ε μ u y}

/-- Membership in `paramSectionClassX`. -/
@[simp]
theorem mem_paramSectionClassX_iff [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
    (c : X × Y → ℝ) (hc : Continuous c) (ε : ℝ)
    (μ : Measure X) (U : Set (PotentialQuotient X)) (h : C(X, ℝ)) :
    h ∈ paramSectionClassX c hc ε μ U ↔ ∃ (u : C(X, ℝ)) (y : Y),
      Submodule.Quotient.mk (p := constSubmodule X) u ∈ U ∧
        h = paramSectionContinuousX c hc ε μ u y := by
  rfl

/-- Uniform parameterized section class `S_{ν,ε} = {r_{u,x}^ν : [u] ∈ U_ε, x ∈ X} ⊆ C(Y, ℝ)`. -/
def paramSectionClassY [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (U : Set (PotentialQuotient X)) : Set C(Y, ℝ) :=
  {h : C(Y, ℝ) | ∃ (u : C(X, ℝ)) (x : X),
    Submodule.Quotient.mk (p := constSubmodule X) u ∈ U ∧
      h = paramSectionContinuousY c hc hε μ ν u x}

/-- Membership in `paramSectionClassY`. -/
@[simp]
theorem mem_paramSectionClassY_iff [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y]
    (c : X × Y → ℝ) (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (U : Set (PotentialQuotient X)) (h : C(Y, ℝ)) :
    h ∈ paramSectionClassY c hc hε μ ν U ↔ ∃ (u : C(X, ℝ)) (x : X),
      Submodule.Quotient.mk (p := constSubmodule X) u ∈ U ∧
        h = paramSectionContinuousY c hc hε μ ν u x := by
  rfl

end Sections

/-! ### 2. Covering-Number Transfer and Lemma 3.5 (`lem:emp-process`) -/

section CoveringAndConcentration

/-- Covering number of the range of an `L`-Lipschitz map (`L > 0`):
`N(t, range φ) ≤ N(t / L, univ)`. -/
theorem coveringNumber_range_le_of_lipschitzWith {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β]
    {L : ℝ≥0} (hL : 0 < L) {φ : α → β} (hφ : LipschitzWith L φ) (t : ℝ≥0) :
    Metric.coveringNumber t (Set.range φ) ≤ Metric.coveringNumber (t / L) (Set.univ : Set α) := by
  conv_rhs => rw [Metric.coveringNumber]
  simp only [le_iInf_iff]
  intro C _ hC
  have hcov : Metric.IsCover t (Set.range φ) (φ '' C) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨c, hcC, hdist⟩ := hC (mem_univ x)
    refine ⟨φ c, Set.mem_image_of_mem φ hcC, ?_⟩
    calc edist (φ x) (φ c)
        ≤ (L : ℝ≥0∞) * edist x c := hφ x c
      _ ≤ (L : ℝ≥0∞) * ((t / L : ℝ≥0) : ℝ≥0∞) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (t : ℝ≥0∞) := by
          rw [ENNReal.coe_div hL.ne', ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.mpr hL.ne')
            ENNReal.coe_ne_top]
  exact (hcov.coveringNumber_le_encard (Set.image_subset_range φ C)).trans
    (encard_image_le φ C)

/-- On a compact space `Z`, `ProbabilityTheory.supCoveringNumber univ t` of a set of continuous
functions is bounded above by `Metric.coveringNumber (Real.toNNReal t)` in the supremum norm. -/
theorem supCoveringNumber_le_coveringNumber {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {t : ℝ} (ht : 0 ≤ t) (F : Set C(Z, ℝ)) :
    ProbabilityTheory.supCoveringNumber Set.univ t ((⇑) '' F) ≤
      Metric.coveringNumber (Real.toNNReal t) F := by
  by_cases htop : Metric.coveringNumber (Real.toNNReal t) F = ⊤
  · rw [htop]; exact le_top
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber htop
  classical
  let 𝒩 : Finset (Z → ℝ) := hC_fin.toFinset.image fun g : C(Z, ℝ) ↦ (g : Z → ℝ)
  have hnet : ProbabilityTheory.IsSupNet Set.univ t ((⇑) '' F) 𝒩 := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hgC, hdist⟩ := hC_cov hf
    refine ⟨(g : Z → ℝ), Finset.mem_image_of_mem _ (hC_fin.mem_toFinset.mpr hgC), fun z _ ↦ ?_⟩
    have hnorm : dist f g ≤ t := by
      rw [dist_edist]
      have hle : edist f g ≤ ENNReal.ofReal t := by
        simpa [Real.toNNReal, ENNReal.ofReal] using hdist
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal ht)
    exact (ContinuousMap.dist_apply_le_dist z).trans hnorm
  calc ProbabilityTheory.supCoveringNumber Set.univ t ((⇑) '' F)
      ≤ (𝒩.card : ℕ∞) := hnet.supCoveringNumber_le_card
    _ ≤ (hC_fin.toFinset.card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    _ = C.encard := by rw [Set.Finite.encard_eq_coe_toFinset_card hC_fin]
    _ = Metric.coveringNumber (Real.toNNReal t) F := hC_card

/-- Universal Dudley chaining constant `C_D = 48` for bounded empirical processes. -/
def dudleyConst : ℝ := 48

/-- Definitional expansion of `dudleyConst`. -/
theorem dudleyConst_def : dudleyConst = 48 := by rfl

/-- For a class `F ⊆ C(Z, ℝ)` of continuous functions on a
compact metric space `Z` taking values in `[0, B]` (`0 < B`) with finite covering numbers on
`(0, B)` and integrable two-sided Dudley entropy integral `Γ(F) = absDudleyEntropyIntegral B F`,
i.i.d. observations `Z_1, ..., Z_n ~ P` (`0 < n`) satisfy
`sup_{h ∈ F} |(P_n - P) h| ≤ (C_D / √n) * (Γ(F) + B * √(log (2 / δ)))`
with probability at least `1 - δ` for every `δ ∈ (0, 1)`. -/
theorem empirical_process_sup_bound {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {F : Set C(Z, ℝ)} {B : ℝ} (hB : 0 < B)
    (hF_range : ∀ f ∈ F, ∀ z : Z, f z ∈ Set.Icc 0 B)
    (hcov_fin : ∀ u ∈ Set.Ioo 0 B, Metric.coveringNumber (Real.toNNReal u) F ≠ ⊤)
    (hint : ∀ t ∈ Set.Icc 0 B,
      IntervalIntegrable
        (fun u ↦ √(Real.log (2 * ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ))))
        volume t B)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → Z |
        ProbabilityTheory.empiricalSupDiscrepancy P ((⇑) '' F) x ≤
          (dudleyConst / √(n : ℝ)) *
            (ProbabilityTheory.absDudleyEntropyIntegral B F + B * √(Real.log (2 / δ)))} := by
  let 𝒢 : Set (Z → ℝ) := (⇑) '' F
  have hsep : ProbabilityTheory.HasCountablePointwiseDense 𝒢 := by
    have hcont : ∀ z : Z, Continuous fun f : F ↦ (f.1 : Z → ℝ) z := fun z ↦
      (continuous_eval_const z).comp continuous_subtype_val
    have heq : 𝒢 = Set.range fun f : F ↦ (f.1 : Z → ℝ) := by
      ext g; simp [𝒢]
    rw [heq, ← Set.image_univ]
    exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous Set.univ
      (fun f : F ↦ (f.1 : Z → ℝ)) hcont
  have hmeas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨f, _, rfl⟩; exact f.continuous.measurable
  have hbdd : ∀ g ∈ 𝒢, ∀ z : Z, |g z| ≤ B := by
    rintro _ ⟨f, hf, rfl⟩ z
    exact abs_le.mpr ⟨by linarith [(hF_range f hf z).1], (hF_range f hf z).2⟩
  have hpac := ProbabilityTheory.measureReal_empiricalSupDiscrepancy_le_two_mul_absRad_add_ge
    P hn hsep hmeas hB.le hbdd hδ hδ1.le
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · simp only [Set.image_empty, ProbabilityTheory.empiricalSupDiscrepancy_empty,
      ProbabilityTheory.absDudleyEntropyIntegral_empty, zero_add]
    have hnonneg : 0 ≤ (dudleyConst / √(n : ℝ)) * (B * √(Real.log (2 / δ))) := by
      rw [dudleyConst_def]; positivity
    have huniv : {x : Fin n → Z | (0 : ℝ) ≤ (dudleyConst / √(n : ℝ)) *
        (B * √(Real.log (2 / δ)))} = Set.univ := by
      ext x; simp [hnonneg]
    rw [huniv, probReal_univ]
    linarith
  let 𝒢₀ : Set (Z → ℝ) := insert (0 : Z → ℝ) 𝒢
  have h0_mem : (0 : Z → ℝ) ∈ 𝒢₀ := Set.mem_insert 0 𝒢
  have hsep₀ : ProbabilityTheory.HasCountablePointwiseDense 𝒢₀ :=
    (ProbabilityTheory.hasCountablePointwiseDense_singleton 0).union hsep
  have hmeas₀ : ∀ g ∈ 𝒢₀, Measurable g := by
    rintro g (rfl | hg)
    · exact measurable_const
    · exact hmeas g hg
  have hbdd₀ : ∀ g ∈ 𝒢₀, ∀ z : Z, |g z| ≤ B := by
    rintro g (rfl | hg) z
    · simp [hB.le]
    · exact hbdd g hg z
  have hrad_sum_le : ∀ {x : Fin n → Z} {g : Z → ℝ}, (∀ i, |g (x i)| ≤ B) →
      ∀ ε : Fin n → ℤˣ, |((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ *
        ∑ i, ((ε i : ℤ) : ℝ) * g (x i)| ≤ B := by
    intro x g hg ε
    have hp : (0 : ℝ) < Fintype.card (Fin n) := Nat.cast_pos.mpr (by simpa using hn)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hp.le)).trans ?_
    calc ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ i, |((ε i : ℤ) : ℝ) * g (x i)|
        ≤ ((Fintype.card (Fin n) : ℕ) : ℝ)⁻¹ * ∑ _i : Fin n, B := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hp.le)
          rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hg i]
      _ = B := by simp [hn0]
  have hrad_mono : ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P 𝒢 ≤
      ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P 𝒢₀ := by
    obtain ⟨𝒢', hsub', hcnt', hlim'⟩ := hsep
    let 𝒢₀' : Set (Z → ℝ) := insert (0 : Z → ℝ) 𝒢'
    have hsub₀' : 𝒢₀' ⊆ 𝒢₀ := Set.insert_subset_insert hsub'
    have hcnt₀' : 𝒢₀'.Countable := hcnt'.insert 0
    have hlim₀' : ∀ g ∈ 𝒢₀, ∃ u : ℕ → Z → ℝ, (∀ k, u k ∈ 𝒢₀') ∧
        ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (g z)) := by
      rintro g (rfl | hg)
      · exact ⟨fun _ ↦ 0, fun _ ↦ Set.mem_insert 0 𝒢', fun _ ↦ tendsto_const_nhds⟩
      · obtain ⟨u, hu, hlim⟩ := hlim' g hg
        exact ⟨u, fun k ↦ Set.mem_insert_of_mem 0 (hu k), hlim⟩
    rw [ProbabilityTheory.absPopulationRademacherComplexity_eq_of_pointwiseDense
        P (Fin n) hsub' hbdd hlim',
      ProbabilityTheory.absPopulationRademacherComplexity_eq_of_pointwiseDense
        P (Fin n) hsub₀' hbdd₀ hlim₀',
      ProbabilityTheory.absPopulationRademacherComplexity_def,
      ProbabilityTheory.absPopulationRademacherComplexity_def]
    refine integral_mono ?_ ?_ fun x ↦ ?_
    · exact ProbabilityTheory.integrable_absEmpiricalRademacherComplexity_of_bdd P hcnt'
        (fun g hg ↦ hmeas g (hsub' hg)) hB.le (fun g hg ↦ hbdd g (hsub' hg))
    · exact ProbabilityTheory.integrable_absEmpiricalRademacherComplexity_of_bdd P hcnt₀'
        (fun g hg ↦ hmeas₀ g (hsub₀' hg)) hB.le (fun g hg ↦ hbdd₀ g (hsub₀' hg))
    · simp only [ProbabilityTheory.absEmpiricalRademacherComplexity_def]
      refine Finset.expect_le_expect fun ε _ ↦ csSup_le_csSup ?_ ?_ ?_
      · refine ⟨B, ?_⟩
        rintro _ ⟨g, hg, rfl⟩
        exact hrad_sum_le (fun i ↦ hbdd₀ g (hsub₀' hg) (x i)) ε
      · obtain ⟨f₀, hf₀⟩ := hF_ne
        obtain ⟨u, hu, _⟩ := hlim' (f₀ : Z → ℝ) (Set.mem_image_of_mem _ hf₀)
        exact ⟨_, ⟨u 0, hu 0, rfl⟩⟩
      · exact Set.image_mono (Set.subset_insert 0 𝒢')
  let N : ℝ → ℝ := fun u ↦ 2 * ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ)
  have hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < B → N b ≤ N a := by
    intro a b ha hab hb
    have hcov_anti : Metric.coveringNumber (Real.toNNReal b) F ≤
        Metric.coveringNumber (Real.toNNReal a) F :=
      Metric.coveringNumber_anti (Real.toNNReal_le_toNNReal hab)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hcov_fin a ⟨ha, hab.trans_lt hb⟩)
    have htoNat : (Metric.coveringNumber (Real.toNNReal b) F).toNat ≤
        (Metric.coveringNumber (Real.toNNReal a) F).toNat := by
      rw [← hk, ENat.toNat_natCast]
      exact ENat.toNat_le_of_le_natCast (by simpa [← hk] using hcov_anti)
    dsimp [N]
    gcongr
  have hN_ge : ∀ u ∈ Set.Ioo 0 B, 1 ≤ N u := by
    intro u hu
    have hpos_cov : 0 < Metric.coveringNumber (Real.toNNReal u) F :=
      Metric.coveringNumber_pos_iff.mpr hF_ne
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hcov_fin u hu)
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      simp [← hk] at hpos_cov
    have h1 : 1 ≤ (Metric.coveringNumber (Real.toNNReal u) F).toNat := by
      rw [← hk, ENat.toNat_natCast]
      exact Nat.pos_of_ne_zero hk0
    dsimp [N]
    have h1r : (1 : ℝ) ≤ ((Metric.coveringNumber (Real.toNNReal u) F).toNat : ℝ) := by
      exact_mod_cast h1
    linarith
  have hN_cov : ∀ u ∈ Set.Ioo 0 B,
      ProbabilityTheory.supCoveringNumber Set.univ u 𝒢₀ ≤ ENNReal.ofReal (N u) := by
    intro u hu
    have hpos_cov : 0 < Metric.coveringNumber (Real.toNNReal u) F :=
      Metric.coveringNumber_pos_iff.mpr hF_ne
    have hcov_one : (1 : ℕ∞) ≤ Metric.coveringNumber (Real.toNNReal u) F := by
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hcov_fin u hu)
      have hk0 : k ≠ 0 := by
        intro h0
        subst h0
        simp [← hk] at hpos_cov
      rw [← hk]
      exact_mod_cast Nat.pos_of_ne_zero hk0
    have hunion : ProbabilityTheory.supCoveringNumber Set.univ u 𝒢₀ ≤
        ProbabilityTheory.supCoveringNumber Set.univ u {(0 : Z → ℝ)} +
          ProbabilityTheory.supCoveringNumber Set.univ u 𝒢 := by
      rw [show 𝒢₀ = {(0 : Z → ℝ)} ∪ 𝒢 from Set.insert_eq 0 𝒢]
      exact ProbabilityTheory.supCoveringNumber_union_le Set.univ u {(0 : Z → ℝ)} 𝒢
    have hsing : ProbabilityTheory.supCoveringNumber Set.univ u {(0 : Z → ℝ)} = 1 :=
      ProbabilityTheory.supCoveringNumber_singleton Set.univ hu.1.le 0
    have hsup_le : ProbabilityTheory.supCoveringNumber Set.univ u 𝒢 ≤
        Metric.coveringNumber (Real.toNNReal u) F :=
      supCoveringNumber_le_coveringNumber hu.1.le F
    have hle_two : ProbabilityTheory.supCoveringNumber Set.univ u 𝒢₀ ≤
        2 * Metric.coveringNumber (Real.toNNReal u) F := by
      calc ProbabilityTheory.supCoveringNumber Set.univ u 𝒢₀
          ≤ 1 + Metric.coveringNumber (Real.toNNReal u) F :=
            hunion.trans (hsing ▸ add_le_add le_rfl hsup_le)
        _ ≤ Metric.coveringNumber (Real.toNNReal u) F +
            Metric.coveringNumber (Real.toNNReal u) F :=
            add_le_add hcov_one le_rfl
        _ = 2 * Metric.coveringNumber (Real.toNNReal u) F := (two_mul _).symm
    have hcoe : (2 * Metric.coveringNumber (Real.toNNReal u) F : ℕ∞).toENNReal =
        ENNReal.ofReal (N u) := by
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hcov_fin u hu)
      dsimp [N]
      rw [← hk, ENat.toNat_natCast,
        show (2 * (k : ℕ∞) : ℕ∞) = ((2 * k : ℕ) : ℕ∞) by norm_cast,
        show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by norm_cast,
        ENNReal.ofReal_natCast, ← ENat.toENNReal_coe]
    exact (ENat.toENNReal_mono hle_two).trans_eq hcoe
  have hdudley :=
    ProbabilityTheory.absPopulationRademacherComplexity_le_dudley_truncated_of_zero_mem
      P hn (by simp : P Set.univᶜ = 0) h0_mem hsep₀ hmeas₀ hB.le hbdd₀ hB
      (fun g hg y _ ↦ hbdd₀ g hg y) hN_anti hN_ge hN_cov le_rfl hB.le hint
  rw [mul_zero, zero_add] at hdudley
  have hrad_bd : 2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P 𝒢 ≤
      (dudleyConst / √(n : ℝ)) * ProbabilityTheory.absDudleyEntropyIntegral B F := by
    rw [ProbabilityTheory.absDudleyEntropyIntegral_eq_intervalIntegral hB.le F, dudleyConst_def]
    calc 2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P 𝒢
        ≤ 2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P 𝒢₀ :=
          mul_le_mul_of_nonneg_left hrad_mono zero_le_two
      _ ≤ 2 * ((24 / √(n : ℝ)) * ∫ u in (0 : ℝ)..B, √(Real.log (N u))) :=
          mul_le_mul_of_nonneg_left hdudley zero_le_two
      _ = (48 / √(n : ℝ)) * ∫ u in (0 : ℝ)..B, √(Real.log (N u)) := by ring
  have hdev_bd : B * √(2 * Real.log (1 / δ) / (n : ℝ)) ≤
      (dudleyConst / √(n : ℝ)) * (B * √(Real.log (2 / δ))) := by
    have hlog : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
      Real.log_le_log (one_div_pos.mpr hδ) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
    have hsqrt2 : √2 ≤ dudleyConst := by
      rw [dudleyConst_def]
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    have hsqrt_div : √(2 * Real.log (1 / δ) / (n : ℝ)) =
        (√2 / √(n : ℝ)) * √(Real.log (1 / δ)) := by
      rw [mul_div_assoc, Real.sqrt_mul zero_le_two, Real.sqrt_div (Real.log_nonneg
        ((one_le_div hδ).mpr hδ1.le))]
      ring
    rw [hsqrt_div]
    calc B * ((√2 / √(n : ℝ)) * √(Real.log (1 / δ)))
        = (√2 / √(n : ℝ)) * (B * √(Real.log (1 / δ))) := by ring
      _ ≤ (dudleyConst / √(n : ℝ)) * (B * √(Real.log (2 / δ))) :=
          mul_le_mul (div_le_div_of_nonneg_right hsqrt2 (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog) hB.le) (by positivity)
            (by rw [dudleyConst_def]; positivity)
  refine hpac.trans (measureReal_mono fun x hx ↦ ?_)
  have hx' : ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 x ≤
      2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P 𝒢 +
        B * √(2 * Real.log (1 / δ) / (n : ℝ)) := hx
  calc ProbabilityTheory.empiricalSupDiscrepancy P 𝒢 x
      ≤ 2 * ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P 𝒢 +
          B * √(2 * Real.log (1 / δ) / (n : ℝ)) := hx'
    _ ≤ (dudleyConst / √(n : ℝ)) * ProbabilityTheory.absDudleyEntropyIntegral B F +
          (dudleyConst / √(n : ℝ)) * (B * √(Real.log (2 / δ))) := add_le_add hrad_bd hdev_bd
    _ = (dudleyConst / √(n : ℝ)) *
          (ProbabilityTheory.absDudleyEntropyIntegral B F + B * √(Real.log (2 / δ))) := by ring

end CoveringAndConcentration

end Papers.arxiv_2608_29152
