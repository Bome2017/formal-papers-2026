module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kejun Liu, "Metric completion of the
   Bender--Brody--Müller Hamiltonian: dilation spectrum and missing eigenstates",
   arXiv:2607.19067 (v1), https://arxiv.org/abs/2607.19067. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Half-Line Shift Algebra and Metric Operator for the Bender--Brody--Müller Model

This module constructs the half-line Hilbert space `L²(ℝ₊)`, the smooth compactly supported test
core `𝓓₀ = C_c^∞(0, ∞)`, the unilateral right-shift operator `Ŝ`, the shift-difference operator
`Δ = I - Ŝ`, and the bounded positive metric operator `η₀ = Δ† Δ = 2I - Ŝ - Ŝ†` (along with the
scaled metric `η̂ = Δ† Δ / 4`) for `arXiv:2607.19067v1`.

## Main declarations

* `Papers.«arxiv-2607.19067».HalfLineL2`: the complex Hilbert space `L²(ℝ₊)` with respect to
  Lebesgue measure restricted to `(0, ∞)`.
* `Papers.«arxiv-2607.19067».TestDomain`, `Papers.«arxiv-2607.19067».testDomainToL2`,
  `Papers.«arxiv-2607.19067».testDomainSubmodule`: the test space `C_c^∞(0, ∞)` and its dense
  embedding into `L²(ℝ₊)`.
* `Papers.«arxiv-2607.19067».rightShift`, `Papers.«arxiv-2607.19067».shiftDiff`: the isometric
  right shift `Ŝ` and injective shift-difference operator `Δ = I - Ŝ` on `L²(ℝ₊)`.
* `Papers.«arxiv-2607.19067».testRightShift`, `Papers.«arxiv-2607.19067».testShiftDiff`,
  `Papers.«arxiv-2607.19067».shiftDiff_mem_testDomainSubmodule`: preservation of `C_c^∞(0, ∞)`
  under `Ŝ` and `Δ`.
* `Papers.«arxiv-2607.19067».bbmMetricOp`, `Papers.«arxiv-2607.19067».bbmCandidateMetric`: the
  natural positive metric operator `η₀ = Δ† Δ = 2I - Ŝ - Ŝ†` and scaled metric `η̂ = Δ† Δ / 4`.

## Source correspondence

* Half-line shift and metric definitions (`main.tex` `eq:shift-d`, `eq:eta0`; `supp.tex`
  `eq:S-eta0`): `rightShift`, `shiftDiff`, `bbmMetricOp`, `bbmCandidateMetric`.
* Lemma S1 (`supp.tex` `lem:S-delta-domain`): `testRightShift`, `testShiftDiff`,
  `testDomainToL2_testShiftDiff`, `shiftDiff_mem_testDomainSubmodule`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19067

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder Distributions ENNReal Topology
open scoped BoundedContinuousFunction

/-! ### Half-line Hilbert carrier and smooth compactly supported core -/

/-- The open positive half-line `(0, ∞)` as an open subset of `ℝ`. -/
def posHalfLineOpens : Opens ℝ :=
  ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

theorem posHalfLineOpens_def : posHalfLineOpens = ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩ :=
  (rfl)

@[simp]
theorem coe_posHalfLineOpens : (posHalfLineOpens : Set ℝ) = Set.Ioi (0 : ℝ) :=
  (rfl)

@[simp]
theorem mem_posHalfLineOpens_iff {x : ℝ} : x ∈ posHalfLineOpens ↔ 0 < x :=
  Iff.rfl

/-- Lebesgue measure on `ℝ` restricted to the positive half-line `(0, ∞)`. -/
def halfLineMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))

theorem halfLineMeasure_def :
    halfLineMeasure = (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)) :=
  (rfl)

/-- `halfLineMeasure` is σ-finite. -/
instance instSigmaFiniteHalfLineMeasure : SigmaFinite halfLineMeasure := by
  rw [halfLineMeasure_def]
  infer_instance

/-- `halfLineMeasure` is finite on compact subsets of `ℝ`. -/
instance instIsFiniteMeasureOnCompactsHalfLineMeasure :
    IsFiniteMeasureOnCompacts halfLineMeasure := by
  rw [halfLineMeasure_def]
  infer_instance

/-- Singletons have measure zero with respect to `halfLineMeasure`. -/
instance instNullSingletonClassHalfLineMeasure : NullSingletonClass halfLineMeasure := by
  rw [halfLineMeasure_def]
  infer_instance

/-- Almost-everywhere quantification under `halfLineMeasure` reduces to Lebesgue almost-everywhere
quantification on `(0, ∞)`. -/
theorem ae_halfLineMeasure_iff {p : ℝ → Prop} :
    (∀ᵐ x ∂halfLineMeasure, p x) ↔ ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → p x := by
  rw [halfLineMeasure_def]
  exact ae_restrict_iff' measurableSet_Ioi

/-- The complex Hilbert space `L²(ℝ₊)` of square-integrable functions on `(0, ∞)`. -/
abbrev HalfLineL2 : Type :=
  Lp ℂ 2 halfLineMeasure

/-- The half-line Hilbert space `L²(ℝ₊)` contains nonzero states. -/
instance instNontrivialHalfLineL2 : Nontrivial HalfLineL2 := by
  have hmeas : halfLineMeasure (Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [halfLineMeasure_def, Measure.restrict_apply measurableSet_Ioc,
      Set.Ioc_inter_Ioi, max_self, Real.volume_Ioc]
    norm_num
  have hlt : halfLineMeasure (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by simp [hmeas]
  refine ⟨indicatorConstLp 2 measurableSet_Ioc hlt (1 : ℂ), 0, fun h ↦ ?_⟩
  have hn := congrArg norm h
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real_def, hmeas] at hn
  norm_num at hn

/-- The space `C_c^∞(0, ∞)` of complex-valued smooth test functions compactly supported in
`(0, ∞)`. -/
abbrev TestDomain : Type :=
  𝓓(posHalfLineOpens, ℂ)

/-- Complex-linear embedding of `C_c^∞(0, ∞)` into `L²(ℝ₊)`. -/
def testDomainToL2 : TestDomain →ₗ[ℂ] HalfLineL2 where
  toFun ψ := TestFunction.ambientToLp 2 halfLineMeasure ψ
  map_add' φ ψ := map_add (TestFunction.ambientToLp 2 halfLineMeasure) φ ψ
  map_smul' c ψ := by
    simp only [TestFunction.ambientToLp_apply, RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq rfl)

theorem testDomainToL2_def (ψ : TestDomain) :
    testDomainToL2 ψ = TestFunction.ambientToLp 2 halfLineMeasure ψ :=
  (rfl)

/-- Embedding `C_c^∞(0, ∞)` into `L²(ℝ₊)` is continuous for the inductive-limit test topology. -/
theorem continuous_testDomainToL2 : Continuous testDomainToL2 :=
  (TestFunction.ambientToLp 2 halfLineMeasure).continuous

/-- A representative of `testDomainToL2 ψ` agrees almost everywhere on `(0, ∞)` with `ψ`. -/
theorem coeFn_testDomainToL2 (ψ : TestDomain) :
    (testDomainToL2 ψ : ℝ → ℂ) =ᵐ[halfLineMeasure] (ψ : ℝ → ℂ) :=
  TestFunction.coeFn_ambientToLp ψ

/-- Pairing a test function in `C_c^∞(0, ∞)` on the left with any `u ∈ L²(ℝ₊)` as an integral
over `(0, ∞)`. -/
theorem inner_left_testDomainToL2 (φ : TestDomain) (u : HalfLineL2) :
    ⟪testDomainToL2 φ, u⟫_ℂ = ∫ x in Set.Ioi (0 : ℝ), star (φ x) * (u : ℝ → ℂ) x := by
  rw [L2.inner_def, ← halfLineMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testDomainToL2 φ] with x hφ
  rw [hφ, RCLike.inner_apply', RCLike.star_def]

/-- Pairing any `u ∈ L²(ℝ₊)` on the left with a test function in `C_c^∞(0, ∞)` as an integral
over `(0, ∞)`. -/
theorem inner_right_testDomainToL2 (u : HalfLineL2) (ψ : TestDomain) :
    ⟪u, testDomainToL2 ψ⟫_ℂ = ∫ x in Set.Ioi (0 : ℝ), star ((u : ℝ → ℂ) x) * ψ x := by
  rw [L2.inner_def, ← halfLineMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testDomainToL2 ψ] with x hψ
  rw [hψ, RCLike.inner_apply', RCLike.star_def]

/-- The `L²(ℝ₊)` inner product of two test functions equals `∫_{x > 0} conj(φ x) * ψ x dx`. -/
theorem inner_testDomainToL2 (φ ψ : TestDomain) :
    ⟪testDomainToL2 φ, testDomainToL2 ψ⟫_ℂ =
      ∫ x in Set.Ioi (0 : ℝ), star (φ x) * ψ x := by
  rw [inner_left_testDomainToL2, ← halfLineMeasure_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testDomainToL2 ψ] with x hψ
  rw [hψ]

/-- Squared `L²(ℝ₊)` norm of a test function on `(0, ∞)`. -/
theorem norm_testDomainToL2_sq (ψ : TestDomain) :
    ‖testDomainToL2 ψ‖ ^ 2 = ∫ x in Set.Ioi (0 : ℝ), ‖ψ x‖ ^ 2 := by
  rw [testDomainToL2_def, TestFunction.norm_ambientToLp_sq, halfLineMeasure_def]

/-- Two test functions in `C_c^∞(0, ∞)` with the same `L²(ℝ₊)` class are identical. -/
theorem testDomainToL2_injective : Function.Injective testDomainToL2 := by
  rw [injective_iff_map_eq_zero]
  intro ψ hψ
  ext x
  simp only [FunLike.coe_zero, Pi.zero_apply]
  by_contra hx
  have hx_pos : 0 < x := ψ.tsupport_subset (subset_tsupport ψ hx)
  have hopen : IsOpen ({y : ℝ | ψ y ≠ 0} ∩ Set.Ioi 0) :=
    (isOpen_ne_fun ψ.continuous continuous_const).inter isOpen_Ioi
  have hpos : volume ({y : ℝ | ψ y ≠ 0} ∩ Set.Ioi 0) ≠ 0 :=
    hopen.measure_ne_zero volume ⟨x, hx, hx_pos⟩
  have hae : ∀ᵐ y ∂halfLineMeasure, ψ y = 0 := by
    refine (coeFn_testDomainToL2 ψ).symm.trans ?_
    rw [hψ]
    exact Lp.coeFn_zero ℂ 2 halfLineMeasure
  have hzero : halfLineMeasure {y : ℝ | ψ y ≠ 0} = 0 := ae_iff.1 hae
  rw [halfLineMeasure_def, Measure.restrict_apply' measurableSet_Ioi] at hzero
  exact hpos hzero

/-- Smooth compactly supported functions on `(0, ∞)` have dense range in `L²(ℝ₊)`. -/
theorem denseRange_testDomainToL2 : DenseRange testDomainToL2 := by
  let μ₀ : Measure posHalfLineOpens := (volume : Measure ℝ).comap Subtype.val
  have hmp : MeasurePreserving (Subtype.val : posHalfLineOpens → ℝ) μ₀ halfLineMeasure := by
    refine ⟨measurable_subtype_coe, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_subtype_coe hs]
    dsimp only [μ₀]
    exact (posHalfLineOpens.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding.comap_apply
      volume (Subtype.val ⁻¹' s)).trans (by
        rw [Subtype.image_preimage_coe, coe_posHalfLineOpens, Set.inter_comm,
          halfLineMeasure_def, Measure.restrict_apply hs])
  let e : HalfLineL2 →ₗᵢ[ℂ] Lp ℂ 2 μ₀ := Lp.compMeasurePreservingₗᵢ ℂ Subtype.val hmp
  have he_test (φ : TestDomain) : e (testDomainToL2 φ) = TestFunction.toLp 2 μ₀ φ := by
    rw [Lp.ext_iff]
    refine (Lp.coeFn_compMeasurePreserving (testDomainToL2 φ) hmp).trans ?_
    refine (hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_testDomainToL2 φ)).trans ?_
    exact (TestFunction.coeFn_toLp φ).symm
  have hreg : μ₀.Regular :=
    Measure.Regular.comap' volume posHalfLineOpens.isOpen.isOpenEmbedding_subtypeVal
  have hdense := TestFunction.denseRange_toLp (Ω := posHalfLineOpens) (F := ℂ) (n := ⊤)
    (p := 2) (μ := μ₀) (by norm_num)
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.1 (hdense (e u)) ε hε
  refine ⟨testDomainToL2 φ, ⟨φ, rfl⟩, ?_⟩
  rwa [← e.isometry.dist_eq, he_test]

/-- The dense subspace `𝓓₀ = C_c^∞(0, ∞)` viewed as a `ℂ`-submodule of `L²(ℝ₊)`. -/
def testDomainSubmodule : Submodule ℂ HalfLineL2 :=
  LinearMap.range testDomainToL2

theorem testDomainSubmodule_def : testDomainSubmodule = LinearMap.range testDomainToL2 :=
  (rfl)

@[simp]
theorem mem_testDomainSubmodule_iff {u : HalfLineL2} :
    u ∈ testDomainSubmodule ↔ ∃ ψ : TestDomain, testDomainToL2 ψ = u :=
  Iff.rfl

/-- The submodule `𝓓₀ = C_c^∞(0, ∞)` is dense in `L²(ℝ₊)`. -/
theorem dense_testDomainSubmodule : Dense (testDomainSubmodule : Set HalfLineL2) :=
  denseRange_testDomainToL2

/-! ### Half-line shift algebra and natural metric operator -/

/-- Pointwise right shift `(Ŝ ψ)(x) = ψ(x - 1) 1_{x > 1}` for complex functions on `ℝ`. -/
def rightShiftFun (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 1 < x then ψ (x - 1) else 0

theorem rightShiftFun_def (ψ : ℝ → ℂ) (x : ℝ) :
    rightShiftFun ψ x = if 1 < x then ψ (x - 1) else 0 :=
  (rfl)

theorem rightShiftFun_of_gt_one (ψ : ℝ → ℂ) {x : ℝ} (hx : 1 < x) :
    rightShiftFun ψ x = ψ (x - 1) := by
  simp [rightShiftFun, hx]

theorem rightShiftFun_of_le_one (ψ : ℝ → ℂ) {x : ℝ} (hx : x ≤ 1) :
    rightShiftFun ψ x = 0 := by
  simp [rightShiftFun, not_lt.mpr hx]

private theorem rightShiftFun_eq_indicator (ψ : ℝ → ℂ) :
    rightShiftFun ψ = (Set.Ioi (1 : ℝ)).indicator (fun x ↦ ψ (x - 1)) := by
  ext x
  simp [rightShiftFun, Set.indicator_apply]

/-- Pointwise shift difference `(Δ ψ)(x) = ψ(x) - (Ŝ ψ)(x)` for complex functions on `ℝ`. -/
def shiftDiffFun (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ψ x - rightShiftFun ψ x

theorem shiftDiffFun_def (ψ : ℝ → ℂ) :
    shiftDiffFun ψ = fun x ↦ ψ x - rightShiftFun ψ x :=
  (rfl)

theorem shiftDiffFun_apply (ψ : ℝ → ℂ) (x : ℝ) :
    shiftDiffFun ψ x = ψ x - rightShiftFun ψ x :=
  (rfl)

theorem shiftDiffFun_of_gt_one (ψ : ℝ → ℂ) {x : ℝ} (hx : 1 < x) :
    shiftDiffFun ψ x = ψ x - ψ (x - 1) := by
  rw [shiftDiffFun_apply, rightShiftFun_of_gt_one ψ hx]

theorem shiftDiffFun_of_le_one (ψ : ℝ → ℂ) {x : ℝ} (hx : x ≤ 1) :
    shiftDiffFun ψ x = ψ x := by
  rw [shiftDiffFun_apply, rightShiftFun_of_le_one ψ hx, sub_zero]

private theorem measurePreserving_sub_one_Ioi :
    MeasurePreserving (fun x : ℝ ↦ x - 1)
      (halfLineMeasure.restrict (Set.Ioi (1 : ℝ))) halfLineMeasure := by
  have hsub : halfLineMeasure.restrict (Set.Ioi (1 : ℝ)) =
      (volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ)) := by
    rw [halfLineMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_left zero_le_one]
  refine ⟨by measurability, ?_⟩
  ext s hs
  rw [Measure.map_apply (by measurability) hs, hsub, halfLineMeasure_def,
    Measure.restrict_apply (hs.preimage (by measurability)), Measure.restrict_apply hs]
  have hset : ((fun x : ℝ ↦ x - 1) ⁻¹' s ∩ Set.Ioi 1) =
      (fun x : ℝ ↦ x - 1) ⁻¹' (s ∩ Set.Ioi 0) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  rw [hset, (measurePreserving_sub_right volume (1 : ℝ)).measure_preimage
    (hs.inter measurableSet_Ioi).nullMeasurableSet]

private theorem measurePreserving_add_one_Ioi :
    MeasurePreserving (fun x : ℝ ↦ x + 1)
      halfLineMeasure (halfLineMeasure.restrict (Set.Ioi (1 : ℝ))) := by
  have hsub : halfLineMeasure.restrict (Set.Ioi (1 : ℝ)) =
      (volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ)) := by
    rw [halfLineMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_left zero_le_one]
  refine ⟨by measurability, ?_⟩
  ext s hs
  rw [Measure.map_apply (by measurability) hs, hsub, halfLineMeasure_def,
    Measure.restrict_apply (hs.preimage (by measurability)), Measure.restrict_apply hs]
  have hset : (fun x : ℝ ↦ x + 1) ⁻¹' s ∩ Set.Ioi 0 =
      (fun x : ℝ ↦ x + 1) ⁻¹' (s ∩ Set.Ioi 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  rw [hset, (measurePreserving_add_right volume (1 : ℝ)).measure_preimage
    (hs.inter measurableSet_Ioi).nullMeasurableSet]

private theorem memLp_rightShiftFun (ψ : HalfLineL2) :
    MemLp (rightShiftFun (ψ : ℝ → ℂ)) 2 halfLineMeasure := by
  rw [rightShiftFun_eq_indicator,
    memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet]
  exact (Lp.memLp ψ).comp_measurePreserving measurePreserving_sub_one_Ioi

private theorem eLpNorm_rightShiftFun (ψ : HalfLineL2) :
    eLpNorm (rightShiftFun (ψ : ℝ → ℂ)) 2 halfLineMeasure = eLpNorm ψ 2 halfLineMeasure := by
  rw [rightShiftFun_eq_indicator,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet]
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ) measurePreserving_sub_one_Ioi

/-- The isometric unilateral right-shift operator `Ŝ` on `L²(ℝ₊)`. -/
def rightShift : HalfLineL2 →L[ℂ] HalfLineL2 :=
  LinearMap.mkContinuous
    { toFun ψ := (memLp_rightShiftFun ψ).toLp (rightShiftFun (ψ : ℝ → ℂ))
      map_add' φ ψ := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        have hsub : (fun x : ℝ ↦ ((φ + ψ : HalfLineL2) : ℝ → ℂ) (x - 1)) =ᵐ[
            halfLineMeasure.restrict (Set.Ioi (1 : ℝ))]
            fun x ↦ (φ : ℝ → ℂ) (x - 1) + (ψ : ℝ → ℂ) (x - 1) :=
          measurePreserving_sub_one_Ioi.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add φ ψ)
        filter_upwards [ae_restrict_iff' measurableSet_Ioi |>.1 hsub] with x hx
        by_cases hx1 : 1 < x
        · rw [rightShiftFun_of_gt_one _ hx1, Pi.add_apply, rightShiftFun_of_gt_one _ hx1,
            rightShiftFun_of_gt_one _ hx1]
          exact hx hx1
        · simp [rightShiftFun_of_le_one _ (not_lt.1 hx1)]
      map_smul' c ψ := by
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        have hsub : (fun x : ℝ ↦ ((c • ψ : HalfLineL2) : ℝ → ℂ) (x - 1)) =ᵐ[
            halfLineMeasure.restrict (Set.Ioi (1 : ℝ))]
            fun x ↦ c • (ψ : ℝ → ℂ) (x - 1) :=
          measurePreserving_sub_one_Ioi.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c ψ)
        filter_upwards [ae_restrict_iff' measurableSet_Ioi |>.1 hsub] with x hx
        by_cases hx1 : 1 < x
        · rw [rightShiftFun_of_gt_one _ hx1, Pi.smul_apply, rightShiftFun_of_gt_one _ hx1]
          exact hx hx1
        · simp [rightShiftFun_of_le_one _ (not_lt.1 hx1)] }
    1
    (fun ψ ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def,
        eLpNorm_rightShiftFun])

/-- `rightShift ψ` is represented almost everywhere on `(0, ∞)` by `rightShiftFun ψ`. -/
theorem coeFn_rightShift (ψ : HalfLineL2) :
    (rightShift ψ : ℝ → ℂ) =ᵐ[halfLineMeasure] rightShiftFun (ψ : ℝ → ℂ) :=
  MemLp.coeFn_toLp (memLp_rightShiftFun ψ)

/-- The unilateral right shift preserves the `L²(ℝ₊)` norm. -/
@[simp]
theorem norm_rightShift_apply (ψ : HalfLineL2) : ‖rightShift ψ‖ = ‖ψ‖ := by
  change ‖(memLp_rightShiftFun ψ).toLp (rightShiftFun (ψ : ℝ → ℂ))‖ = ‖ψ‖
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_rightShiftFun]

/-- The unilateral right shift on `L²(ℝ₊)` is an isometry. -/
theorem isometry_rightShift : Isometry rightShift :=
  AddMonoidHomClass.isometry_of_norm rightShift norm_rightShift_apply

private theorem memLp_leftShiftFun (g : HalfLineL2) :
    MemLp (fun x : ℝ ↦ (g : ℝ → ℂ) (x + 1)) 2 halfLineMeasure :=
  ((Lp.memLp g).restrict (Set.Ioi (1 : ℝ))).comp_measurePreserving measurePreserving_add_one_Ioi

private def leftShiftOp : HalfLineL2 →L[ℂ] HalfLineL2 :=
  LinearMap.mkContinuous
    { toFun g := (memLp_leftShiftFun g).toLp (fun x : ℝ ↦ (g : ℝ → ℂ) (x + 1))
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        exact measurePreserving_add_one_Ioi.quasiMeasurePreserving.ae_eq_comp
          (ae_restrict_of_ae (Lp.coeFn_add f g))
      map_smul' c g := by
        simp only [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        exact measurePreserving_add_one_Ioi.quasiMeasurePreserving.ae_eq_comp
          (ae_restrict_of_ae (Lp.coeFn_smul c g)) }
    1
    (fun g ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      have heq : eLpNorm (fun x : ℝ ↦ (g : ℝ → ℂ) (x + 1)) 2 halfLineMeasure =
          eLpNorm (g : ℝ → ℂ) 2 (halfLineMeasure.restrict (Set.Ioi (1 : ℝ))) :=
        eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g).restrict
          measurePreserving_add_one_Ioi
      rw [heq]
      exact ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top (eLpNorm_restrict_le _ _ _ _))

private theorem rightShift_adjoint_eq_leftShiftOp : rightShift.adjoint = leftShiftOp := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g ψ
  rw [L2.inner_def, L2.inner_def]
  have hcoe : (leftShiftOp g : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ (g : ℝ → ℂ) (x + 1) :=
    MemLp.coeFn_toLp (memLp_leftShiftFun g)
  have hL : (∫ x, ⟪(leftShiftOp g : ℝ → ℂ) x, (ψ : ℝ → ℂ) x⟫_ℂ ∂halfLineMeasure) =
      ∫ x, ⟪(g : ℝ → ℂ) (x + 1), (ψ : ℝ → ℂ) x⟫_ℂ ∂halfLineMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    rw [hx]
  have hR : (∫ x, ⟪(g : ℝ → ℂ) x, (rightShift ψ : ℝ → ℂ) x⟫_ℂ ∂halfLineMeasure) =
      ∫ x in Set.Ioi (1 : ℝ), ⟪(g : ℝ → ℂ) x, (ψ : ℝ → ℂ) (x - 1)⟫_ℂ ∂halfLineMeasure := by
    have h1 : (∫ x, ⟪(g : ℝ → ℂ) x, (rightShift ψ : ℝ → ℂ) x⟫_ℂ ∂halfLineMeasure) =
        ∫ x, (Set.Ioi (1 : ℝ)).indicator
          (fun x ↦ ⟪(g : ℝ → ℂ) x, (ψ : ℝ → ℂ) (x - 1)⟫_ℂ) x ∂halfLineMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_rightShift ψ] with x hx
      rw [hx]
      by_cases hx1 : 1 < x
      · simp [rightShiftFun_of_gt_one _ hx1, hx1]
      · simp [rightShiftFun_of_le_one _ (not_lt.1 hx1), hx1]
    rw [h1, integral_indicator measurableSet_Ioi]
  have hmp : MeasurePreserving (MeasurableEquiv.addRight (1 : ℝ))
      halfLineMeasure (halfLineMeasure.restrict (Set.Ioi (1 : ℝ))) :=
    measurePreserving_add_one_Ioi
  rw [hL, hR, ← hmp.integral_comp']
  simp [MeasurableEquiv.coe_addRight, add_sub_cancel_right]

/-- The adjoint `Ŝ†` of the right shift acts almost everywhere as the left shift
`(Ŝ† g)(x) = g(x + 1)` on `(0, ∞)`. -/
theorem coeFn_rightShift_adjoint (g : HalfLineL2) :
    (rightShift.adjoint g : ℝ → ℂ) =ᵐ[halfLineMeasure] fun x ↦ (g : ℝ → ℂ) (x + 1) := by
  rw [rightShift_adjoint_eq_leftShiftOp]
  exact MemLp.coeFn_toLp (memLp_leftShiftFun g)

/-- The right shift on `L²(ℝ₊)` satisfies the unilateral isometry relation `Ŝ† Ŝ = I`. -/
@[simp]
theorem rightShift_adjoint_comp_rightShift :
    rightShift.adjoint.comp rightShift = ContinuousLinearMap.id ℂ HalfLineL2 := by
  apply ContinuousLinearMap.ext
  intro φ
  refine ext_inner_right ℂ fun ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.id_apply]
  let li : HalfLineL2 →ₗᵢ[ℂ] HalfLineL2 :=
    { rightShift.toLinearMap with norm_map' := norm_rightShift_apply }
  exact li.inner_map_map φ ψ

@[simp]
theorem rightShift_adjoint_rightShift (ψ : HalfLineL2) :
    rightShift.adjoint (rightShift ψ) = ψ :=
  congrFun (congrArg DFunLike.coe rightShift_adjoint_comp_rightShift) ψ

/-- The half-line shift-difference operator `Δ = I - Ŝ` on `L²(ℝ₊)`. -/
def shiftDiff : HalfLineL2 →L[ℂ] HalfLineL2 :=
  ContinuousLinearMap.id ℂ HalfLineL2 - rightShift

theorem shiftDiff_def : shiftDiff = ContinuousLinearMap.id ℂ HalfLineL2 - rightShift :=
  (rfl)

theorem shiftDiff_apply (ψ : HalfLineL2) : shiftDiff ψ = ψ - rightShift ψ :=
  (rfl)

/-- `shiftDiff ψ` agrees almost everywhere on `(0, ∞)` with `shiftDiffFun ψ`. -/
theorem coeFn_shiftDiff (ψ : HalfLineL2) :
    (shiftDiff ψ : ℝ → ℂ) =ᵐ[halfLineMeasure] shiftDiffFun (ψ : ℝ → ℂ) := by
  rw [shiftDiff_apply]
  filter_upwards [Lp.coeFn_sub ψ (rightShift ψ), coeFn_rightShift ψ] with x hsub hr
  rw [hsub, Pi.sub_apply, hr, shiftDiffFun_apply]

/-- Algebraic decomposition `Δ† = I - Ŝ†` of the shift-difference adjoint. -/
theorem shiftDiff_adjoint_eq :
    shiftDiff.adjoint = ContinuousLinearMap.id ℂ HalfLineL2 - rightShift.adjoint := by
  rw [shiftDiff_def, map_sub, ContinuousLinearMap.adjoint_id]

/-- `shiftDiff.adjoint g` acts almost everywhere on `(0, ∞)` as `g(x) - g(x + 1)`. -/
theorem coeFn_shiftDiff_adjoint (g : HalfLineL2) :
    (shiftDiff.adjoint g : ℝ → ℂ) =ᵐ[halfLineMeasure]
      fun x ↦ (g : ℝ → ℂ) x - (g : ℝ → ℂ) (x + 1) := by
  rw [shiftDiff_adjoint_eq, sub_apply, ContinuousLinearMap.id_apply]
  filter_upwards [Lp.coeFn_sub g (rightShift.adjoint g),
    coeFn_rightShift_adjoint g] with x hsub hr
  rw [hsub, Pi.sub_apply, hr]

/-- Operator-norm bound `‖Δ‖ ≤ 2` on `L²(ℝ₊)`. -/
theorem norm_shiftDiff_le : ‖shiftDiff‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ψ ↦ ?_
  calc
    ‖shiftDiff ψ‖ = ‖ψ - rightShift ψ‖ := rfl
    _ ≤ ‖ψ‖ + ‖rightShift ψ‖ := norm_sub_le _ _
    _ = 2 * ‖ψ‖ := by rw [norm_rightShift_apply]; ring

/-- The shift-difference operator `Δ = I - Ŝ` on `L²(ℝ₊)` has trivial kernel. -/
theorem ker_shiftDiff : LinearMap.ker shiftDiff.toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  rw [LinearMap.mem_ker] at hψ
  have heq : ψ = rightShift ψ := sub_eq_zero.1 hψ
  have hae0 : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x →
      (ψ : ℝ → ℂ) x = rightShiftFun (ψ : ℝ → ℂ) x := by
    refine ae_halfLineMeasure_iff.1 ?_
    change (ψ : ℝ → ℂ) =ᵐ[halfLineMeasure] rightShiftFun (ψ : ℝ → ℂ)
    conv_lhs => rw [heq]
    exact coeFn_rightShift ψ
  have hind : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioc (0 : ℝ) n →
      (ψ : ℝ → ℂ) x = 0 := by
    intro n
    induction n with
    | zero =>
      filter_upwards with x hx
      simp at hx
    | succ n ih =>
      have ih_shift : ∀ᵐ x ∂(volume : Measure ℝ), x - 1 ∈ Set.Ioc (0 : ℝ) n →
          (ψ : ℝ → ℂ) (x - 1) = 0 :=
        (measurePreserving_sub_right volume (1 : ℝ)).quasiMeasurePreserving.ae ih
      filter_upwards [hae0, ih_shift] with x hx0 hxs hxmem
      rcases hxmem with ⟨hxpos, hxle⟩
      rw [hx0 hxpos]
      by_cases hx1 : 1 < x
      · rw [rightShiftFun_of_gt_one _ hx1]
        exact hxs ⟨by linarith, by push_cast at hxle; linarith⟩
      · exact rightShiftFun_of_le_one _ (not_lt.1 hx1)
  have hall : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℕ, x ∈ Set.Ioc (0 : ℝ) n →
      (ψ : ℝ → ℂ) x = 0 := ae_all_iff.2 hind
  rw [Lp.ext_iff]
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 halfLineMeasure).symm
  refine ae_halfLineMeasure_iff.2 ?_
  filter_upwards [hall] with x hx hxpos
  obtain ⟨n, hn⟩ := exists_nat_ge x
  exact hx n ⟨hxpos, hn⟩

/-- The shift-difference operator `Δ = I - Ŝ` is injective on `L²(ℝ₊)`. -/
theorem shiftDiff_injective : Function.Injective shiftDiff :=
  LinearMap.ker_eq_bot.1 ker_shiftDiff

private theorem mapsTo_add_one_posHalfLineOpens :
    MapsTo (· + (1 : ℝ)) posHalfLineOpens posHalfLineOpens := by
  intro x hx
  simp only [coe_posHalfLineOpens, Set.mem_Ioi] at hx ⊢
  linarith

/-- Right-shift operator `Ŝ` on smooth compactly supported test functions on `(0, ∞)`. -/
def testRightShift : TestDomain →ₗ[ℂ] TestDomain where
  toFun ψ := TauCeti.translateTestFunction mapsTo_add_one_posHalfLineOpens ψ
  map_add' φ ψ := by
    ext x
    simp [TauCeti.translateTestFunction_apply]
  map_smul' c ψ := by
    ext x
    simp [TauCeti.translateTestFunction_apply]

theorem testRightShift_eq_sub (ψ : TestDomain) (x : ℝ) :
    testRightShift ψ x = ψ (x - 1) :=
  TauCeti.translateTestFunction_apply mapsTo_add_one_posHalfLineOpens ψ x

@[simp]
theorem testRightShift_apply (ψ : TestDomain) (x : ℝ) :
    testRightShift ψ x = rightShiftFun ψ x := by
  rw [testRightShift_eq_sub, rightShiftFun_def]
  split_ifs with hx
  · rfl
  · refine ψ.zero_on_compl ?_
    simp only [coe_posHalfLineOpens, Set.mem_compl_iff, Set.mem_Ioi, not_lt]
    linarith

/-- Continuous `ℝ`-linear right-shift map on `C_c^∞(0, ∞)` with the LF test-function topology. -/
def testRightShiftCLM : TestDomain →L[ℝ] TestDomain :=
  TestFunction.mkCLM ℝ (fun ψ ↦ testRightShift ψ) (map_add testRightShift)
    (fun c ψ ↦ map_smul testRightShift (c : ℂ) ψ) fun K hK ↦ by
      let K' : Compacts ℝ := K.map (· + (1 : ℝ)) (by fun_prop)
      have hK' : (K' : Set ℝ) ⊆ posHalfLineOpens := by
        rintro _ ⟨x, hx, rfl⟩
        exact mapsTo_add_one_posHalfLineOpens (hK hx)
      let S : 𝓓_{K}(ℝ, ℂ) → 𝓓_{K'}(ℝ, ℂ) := fun f ↦
        ⟨fun y ↦ f (y - 1), f.contDiff.comp (contDiff_id.sub contDiff_const), fun y hy ↦
          f.zero_on_compl fun hmem ↦ hy ⟨y - 1, hmem, sub_add_cancel y 1⟩⟩
      have hS : Continuous S := by
        rw [ContDiffMapSupportedIn.continuous_iff_comp]
        intro i
        let g : C(ℝ, ℝ) := ⟨fun y ↦ y - 1, by fun_prop⟩
        have heq : ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i ∘ S =
            (fun F : ℝ →ᵇ (ℝ [×i]→L[ℝ] ℂ) ↦ F.compContinuous g) ∘
              ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i := by
          ext f y : 2
          simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply,
            BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, S, g]
          exact iteratedFDeriv_comp_sub i (1 : ℝ) y
        rw [heq]
        exact (BoundedContinuousFunction.continuous_compContinuous g).comp
          (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i).continuous
      have hcomp : (fun ψ : TestDomain ↦ testRightShift ψ) ∘ TestFunction.ofSupportedIn hK =
          TestFunction.ofSupportedIn hK' ∘ S := by
        ext f y
        exact testRightShift_eq_sub (TestFunction.ofSupportedIn hK f) y
      rw [hcomp]
      exact (TestFunction.continuous_ofSupportedIn hK').comp hS

@[simp]
theorem testRightShiftCLM_apply (ψ : TestDomain) :
    testRightShiftCLM ψ = testRightShift ψ :=
  (rfl)

/-- Right-shifting on `C_c^∞(0, ∞)` is continuous for the test-function topology. -/
theorem continuous_testRightShift : Continuous testRightShift :=
  testRightShiftCLM.continuous

/-- Shift-difference operator `Δ = I - Ŝ` on smooth compactly supported test functions on
`(0, ∞)`. -/
def testShiftDiff : TestDomain →ₗ[ℂ] TestDomain := LinearMap.id - testRightShift

theorem testShiftDiff_def : testShiftDiff = LinearMap.id - testRightShift := (rfl)

@[simp]
theorem testShiftDiff_apply (ψ : TestDomain) (x : ℝ) :
    testShiftDiff ψ x = shiftDiffFun ψ x := by
  change ψ x - testRightShift ψ x = shiftDiffFun ψ x
  rw [testRightShift_apply, shiftDiffFun_apply]

/-- Continuous `ℝ`-linear shift-difference map `Δ = I - Ŝ` on `C_c^∞(0, ∞)`. -/
def testShiftDiffCLM : TestDomain →L[ℝ] TestDomain :=
  ContinuousLinearMap.id ℝ TestDomain - testRightShiftCLM

@[simp]
theorem testShiftDiffCLM_apply (ψ : TestDomain) : testShiftDiffCLM ψ = testShiftDiff ψ := (rfl)

/-- The shift-difference map `Δ = I - Ŝ` is continuous on `C_c^∞(0, ∞)`. -/
theorem continuous_testShiftDiff : Continuous testShiftDiff := testShiftDiffCLM.continuous

/-- Embedding `C_c^∞(0, ∞)` into `L²(ℝ₊)` intertwines `testRightShift` with `rightShift`. -/
@[simp]
theorem testDomainToL2_testRightShift (ψ : TestDomain) :
    testDomainToL2 (testRightShift ψ) = rightShift (testDomainToL2 ψ) := by
  rw [Lp.ext_iff]
  refine (coeFn_testDomainToL2 (testRightShift ψ)).trans ?_
  have hsub : (fun x : ℝ ↦ (testDomainToL2 ψ : ℝ → ℂ) (x - 1)) =ᵐ[
      halfLineMeasure.restrict (Set.Ioi (1 : ℝ))] fun x ↦ ψ (x - 1) :=
    measurePreserving_sub_one_Ioi.quasiMeasurePreserving.ae_eq_comp (coeFn_testDomainToL2 ψ)
  refine Filter.EventuallyEq.trans ?_ (coeFn_rightShift (testDomainToL2 ψ)).symm
  filter_upwards [ae_restrict_iff' measurableSet_Ioi |>.1 hsub] with x hx
  rw [testRightShift_apply]
  by_cases hx1 : 1 < x
  · rw [rightShiftFun_of_gt_one _ hx1, rightShiftFun_of_gt_one _ hx1, hx hx1]
  · rw [rightShiftFun_of_le_one _ (not_lt.1 hx1), rightShiftFun_of_le_one _ (not_lt.1 hx1)]

/-- Embedding `C_c^∞(0, ∞)` into `L²(ℝ₊)` intertwines `testShiftDiff` with `shiftDiff`. -/
@[simp]
theorem testDomainToL2_testShiftDiff (ψ : TestDomain) :
    testDomainToL2 (testShiftDiff ψ) = shiftDiff (testDomainToL2 ψ) := by
  rw [testShiftDiff_def, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    testDomainToL2_testRightShift, shiftDiff_apply]

/-- The shift-difference operator `Δ = I - Ŝ` maps the test submodule `𝓓₀ = C_c^∞(0, ∞)` into
itself. -/
theorem shiftDiff_mem_testDomainSubmodule {u : HalfLineL2} (hu : u ∈ testDomainSubmodule) :
    shiftDiff u ∈ testDomainSubmodule := by
  rcases hu with ⟨ψ, rfl⟩
  exact ⟨testShiftDiff ψ, testDomainToL2_testShiftDiff ψ⟩

/-- The natural bounded positive metric operator `η₀ = Δ† Δ` on `L²(ℝ₊)`. -/
def bbmMetricOp : HalfLineL2 →L[ℂ] HalfLineL2 :=
  shiftDiff.adjoint.comp shiftDiff

theorem bbmMetricOp_def : bbmMetricOp = shiftDiff.adjoint.comp shiftDiff :=
  (rfl)

theorem bbmMetricOp_apply (ψ : HalfLineL2) :
    bbmMetricOp ψ = shiftDiff.adjoint (shiftDiff ψ) :=
  (rfl)

/-- The normalized candidate metric operator `η̂ = Δ† Δ / 4` on `L²(ℝ₊)`. -/
def bbmCandidateMetric : HalfLineL2 →L[ℂ] HalfLineL2 :=
  (1 / 4 : ℂ) • bbmMetricOp

theorem bbmCandidateMetric_def : bbmCandidateMetric = (1 / 4 : ℂ) • bbmMetricOp :=
  (rfl)

theorem bbmCandidateMetric_apply (ψ : HalfLineL2) :
    bbmCandidateMetric ψ = (1 / 4 : ℂ) • bbmMetricOp ψ :=
  (rfl)

/-- Expansion `η₀ = 2I - Ŝ - Ŝ†` of the natural metric operator on `L²(ℝ₊)`. -/
theorem bbmMetricOp_eq_two_sub_shifts :
    bbmMetricOp =
      (2 : ℂ) • ContinuousLinearMap.id ℂ HalfLineL2 - rightShift - rightShift.adjoint := by
  apply ContinuousLinearMap.ext
  intro ψ
  simp only [bbmMetricOp_apply, shiftDiff_adjoint_eq, shiftDiff_apply, map_sub,
    sub_apply, ContinuousLinearMap.id_apply, rightShift_adjoint_rightShift, smul_apply]
  rw [two_smul]
  abel

/-- The `η₀` form equals the `L²(ℝ₊)` inner product of shift differences:
`⟪φ, η₀ ψ⟫ = ⟪Δ φ, Δ ψ⟫`. -/
theorem inner_bbmMetricOp_eq_inner_shiftDiff (φ ψ : HalfLineL2) :
    ⟪φ, bbmMetricOp ψ⟫_ℂ = ⟪shiftDiff φ, shiftDiff ψ⟫_ℂ := by
  rw [bbmMetricOp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic form identity `⟪ψ, η₀ ψ⟫ = ‖Δ ψ‖²` on `L²(ℝ₊)`. -/
theorem inner_bbmMetricOp_self (ψ : HalfLineL2) :
    ⟪ψ, bbmMetricOp ψ⟫_ℂ = ((‖shiftDiff ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_bbmMetricOp_eq_inner_shiftDiff, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `η₀ = Δ† Δ` is a positive bounded operator on `L²(ℝ₊)`. -/
theorem isPositive_bbmMetricOp : bbmMetricOp.IsPositive := by
  rw [bbmMetricOp_def]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self shiftDiff

/-- `η₀ = Δ† Δ` is self-adjoint on `L²(ℝ₊)`. -/
theorem isSelfAdjoint_bbmMetricOp : IsSelfAdjoint bbmMetricOp :=
  isPositive_bbmMetricOp.isSelfAdjoint

/-- The normalized candidate metric `η̂ = Δ† Δ / 4` is positive on `L²(ℝ₊)`. -/
theorem isPositive_bbmCandidateMetric : bbmCandidateMetric.IsPositive := by
  rw [bbmCandidateMetric_def]
  exact isPositive_bbmMetricOp.smul_of_nonneg (Complex.nonneg_iff.2 ⟨by norm_num, by norm_num⟩)

/-- The normalized candidate metric `η̂ = Δ† Δ / 4` is self-adjoint on `L²(ℝ₊)`. -/
theorem isSelfAdjoint_bbmCandidateMetric : IsSelfAdjoint bbmCandidateMetric :=
  isPositive_bbmCandidateMetric.isSelfAdjoint

/-- `η₀ = Δ† Δ` has trivial kernel in `L²(ℝ₊)`. -/
theorem ker_bbmMetricOp : LinearMap.ker bbmMetricOp.toLinearMap = ⊥ := by
  rw [bbmMetricOp_def]
  exact (ContinuousLinearMap.ker_adjoint_comp_self shiftDiff).trans ker_shiftDiff

/-- Operator-norm bound `‖η₀‖ ≤ 4` on `L²(ℝ₊)`. -/
theorem norm_bbmMetricOp_le_four : ‖bbmMetricOp‖ ≤ 4 := by
  rw [bbmMetricOp_def, ContinuousLinearMap.norm_adjoint_comp_self]
  have h0 : 0 ≤ ‖shiftDiff‖ := norm_nonneg _
  nlinarith [norm_shiftDiff_le]

/-- The smooth test core `C_c^∞(0, ∞)` endowed with the `η₀`-metric inner product
`⟪φ, ψ⟫_{η₀} = ⟪Δ φ, Δ ψ⟫_{L²(ℝ₊)}`. -/
@[ext]
structure BbmCore where
  /-- Wrap a test function in `C_c^∞(0, ∞)` as an element of the `η₀`-metric core. -/
  ofTestDomain ::
  /-- Underlying smooth compactly supported test function on `(0, ∞)`. -/
  toTestDomain : TestDomain

end Papers.arxiv_2607_19067
