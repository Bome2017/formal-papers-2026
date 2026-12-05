module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Coordinate Conditional Expectations, Essential Suprema, and Gap Moments

This module develops the coordinatewise conditional expectation, essential supremum, and upper-gap
moment machinery on finite product probability spaces `Measure.pi P` over `Fin n → 𝒳`, formalized
in Lean under standard Lean axioms.

For a measurable function `f : (Fin n → 𝒳) → ℝ`, the $k$-th coordinate essential supremum
$\sup_k f(x) = \mathrm{ess\,sup}_{z \sim P_k} f(x_{-k}, z)$ is defined in `EReal`
(`coordEssSup`) alongside its real projection (`coordEssSupReal`), avoiding totalization artifacts
when the essential supremum is $+\infty$. The $k$-th coordinate gap $D_k(x) = \sup_k f(x) - f(x)$
(`coordGapENN`, `coordGap`), its conditional $p$-th moment (`condGapMomentENN`, `condGapMoment`),
and the uniform sum bound $V = \left\|\sum_{k=1}^n \mathbb{E}^{(k)}[D_k^p]\right\|_{L_\infty}$
(`mcdiarmidVarianceENN`, `mcdiarmidVariance`) are studied under the heavy-tailed moment condition
$p > 1$ and $V < \infty$.

Using independent-copy hybrid telescoping vectors `hybridVec`, we prove that $V < \infty$ with
$p > 1$ implies that $f$ is almost surely bounded above, belongs to $L^p(P)$, is integrable, and
satisfies $\|f - \mathbb{E}[f]\|_{L^p(P)} \le 2 n V^{1/p}$.

## Main declarations

- `Papers.arxiv_2610_21103.condCoordExpectation`, `Papers.arxiv_2610_21103.condCoordLIntegral`:
  coordinatewise conditional expectation and lower Lebesgue integral, with linearity,
  monotonicity, measurability, Fubini commutation, tower identity, and equivalence to
  `MeasureTheory.condExp`.
- `Papers.arxiv_2610_21103.coordEssSup`, `Papers.arxiv_2610_21103.coordEssSupReal`:
  `EReal`-valued coordinate essential supremum and its real projection, with rational threshold
  characterization and measurability.
- `Papers.arxiv_2610_21103.coordGapENN`, `Papers.arxiv_2610_21103.coordGap`:
  coordinate upper gap in `ℝ≥0∞` and `ℝ`, measurability, and almost-everywhere nonnegativity.
- `Papers.arxiv_2610_21103.condGapMomentENN`, `Papers.arxiv_2610_21103.condGapMoment`,
  `Papers.arxiv_2610_21103.mcdiarmidVarianceENN`,
  `Papers.arxiv_2610_21103.mcdiarmidVariance`: conditional $p$-th moments and uniform variance
  bound $V$, together with almost-everywhere finiteness of `coordEssSup` and `condGapMomentENN`.
- `Papers.arxiv_2610_21103.hybridVec`,
  `Papers.arxiv_2610_21103.ae_le_const_of_mcdiarmidVarianceENN_lt_top`: hybrid telescoping
  vectors and almost-sure upper boundedness of $f$ under finite $V$.
- `Papers.arxiv_2610_21103.memLp_of_mcdiarmidVarianceENN_lt_top`,
  `Papers.arxiv_2610_21103.integrable_rpow_abs_of_mcdiarmidVarianceENN_lt_top`,
  `Papers.arxiv_2610_21103.integrable_of_mcdiarmidVarianceENN_lt_top`,
  `Papers.arxiv_2610_21103.eLpNorm_sub_integral_le_of_mcdiarmid`: $L^p$ membership,
  integrability, and centered $L^p$ bound under finite $V$.

## Source correspondence

Source file: `main_arxiv.tex` (`arXiv:2610.21103`):

- Section 3 setup: `condCoordExpectation`, `condCoordLIntegral`, `coordEssSup`, `coordEssSupReal`,
  `coordGapENN`, `coordGap`, `condGapMomentENN`, `condGapMoment`.
- Assumption `\label{ass:McDiarmid's}`: `mcdiarmidVarianceENN`, `mcdiarmidVariance`,
  `coordEssSup_lt_top_ae`, `condGapMomentENN_lt_top_ae`,
  `condGapMoment_ae_eq_condCoordExpectation`, `sum_condGapMoment_ae_le_mcdiarmidVariance`.
- Proposition `\label{prop:bound}`: `hybridVec`, `ae_le_const_of_mcdiarmidVarianceENN_lt_top`.
- Proposition `\label{prop:McDiarmid's}` (first part and remark):
  `memLp_of_mcdiarmidVarianceENN_lt_top`, `integrable_rpow_abs_of_mcdiarmidVarianceENN_lt_top`,
  `integrable_of_mcdiarmidVarianceENN_lt_top`, `eLpNorm_sub_integral_le_of_mcdiarmid`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_21103

/-! ### Coordinate Conditional Expectation and Lower Lebesgue Integral -/

section CondCoord

/-- Coordinate conditional expectation $\mathbb{E}^{(k)}[u](x)$ integrating `u` over the `k`-th
coordinate with respect to `P k` while holding all other coordinates of `x` fixed. -/
def condCoordExpectation {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (u : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) : ℝ :=
  ∫ z, u (Function.update x k z) ∂(P k)

/-- Coordinate conditional lower Lebesgue integral $\int_{\mathcal{X}} g(x_{-k}, z) \, dP_k(z)$
for an `ℝ≥0∞`-valued function `g`. -/
def condCoordLIntegral {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (g : (Fin n → 𝒳) → ℝ≥0∞) (k : Fin n) (x : Fin n → 𝒳) : ℝ≥0∞ :=
  ∫⁻ z, g (Function.update x k z) ∂(P k)

/-- Definitional unfolding of `condCoordExpectation`. -/
theorem condCoordExpectation_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (u : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    condCoordExpectation P u k x = ∫ z, u (Function.update x k z) ∂(P k) := rfl

/-- Definitional unfolding of `condCoordLIntegral`. -/
theorem condCoordLIntegral_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (g : (Fin n → 𝒳) → ℝ≥0∞) (k : Fin n) (x : Fin n → 𝒳) :
    condCoordLIntegral P g k x = ∫⁻ z, g (Function.update x k z) ∂(P k) := rfl

@[simp, grind =]
theorem condCoordExpectation_apply {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (u : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    condCoordExpectation P u k x = ∫ z, u (Function.update x k z) ∂(P k) := rfl

@[simp, grind =]
theorem condCoordLIntegral_apply {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (g : (Fin n → 𝒳) → ℝ≥0∞) (k : Fin n) (x : Fin n → 𝒳) :
    condCoordLIntegral P g k x = ∫⁻ z, g (Function.update x k z) ∂(P k) := rfl

/-- Updating coordinate `k` does not affect `condCoordExpectation` in coordinate `k`. -/
theorem condCoordExpectation_update_self {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (u : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) (y : 𝒳) :
    condCoordExpectation P u k (Function.update x k y) = condCoordExpectation P u k x := by
  simp

/-- Updating coordinate `k` does not affect `condCoordLIntegral` in coordinate `k`. -/
theorem condCoordLIntegral_update_self {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (g : (Fin n → 𝒳) → ℝ≥0∞) (k : Fin n) (x : Fin n → 𝒳) (y : 𝒳) :
    condCoordLIntegral P g k (Function.update x k y) = condCoordLIntegral P g k x := by
  simp

/-- Coordinate conditional expectation of a constant function under a probability measure. -/
theorem condCoordExpectation_const {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (c : ℝ) (k : Fin n) [IsProbabilityMeasure (P k)]
    (x : Fin n → 𝒳) :
    condCoordExpectation P (fun _ ↦ c) k x = c := by
  simp

/-- Additivity of coordinate conditional expectation under slice integrability. -/
theorem condCoordExpectation_add {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} {u v : (Fin n → 𝒳) → ℝ} {k : Fin n} {x : Fin n → 𝒳}
    (hu : Integrable (fun z ↦ u (Function.update x k z)) (P k))
    (hv : Integrable (fun z ↦ v (Function.update x k z)) (P k)) :
    condCoordExpectation P (fun y ↦ u y + v y) k x =
      condCoordExpectation P u k x + condCoordExpectation P v k x := by
  simp [integral_add hu hv]

/-- Scalar homogeneity of coordinate conditional expectation. -/
theorem condCoordExpectation_const_mul {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (c : ℝ) (u : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    condCoordExpectation P (fun y ↦ c * u y) k x = c * condCoordExpectation P u k x := by
  simp [integral_const_mul]

/-- Pointwise monotonicity of coordinate conditional expectation under slice integrability. -/
theorem condCoordExpectation_mono {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} {u v : (Fin n → 𝒳) → ℝ} {k : Fin n} {x : Fin n → 𝒳}
    (hu : Integrable (fun z ↦ u (Function.update x k z)) (P k))
    (hv : Integrable (fun z ↦ v (Function.update x k z)) (P k))
    (huv : ∀ z, u (Function.update x k z) ≤ v (Function.update x k z)) :
    condCoordExpectation P u k x ≤ condCoordExpectation P v k x := by
  simpa using integral_mono hu hv huv

/-- Almost-everywhere monotonicity of coordinate conditional expectation on a slice. -/
theorem condCoordExpectation_mono_ae {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} {u v : (Fin n → 𝒳) → ℝ} {k : Fin n} {x : Fin n → 𝒳}
    (hu : Integrable (fun z ↦ u (Function.update x k z)) (P k))
    (hv : Integrable (fun z ↦ v (Function.update x k z)) (P k))
    (huv : ∀ᵐ z ∂(P k), u (Function.update x k z) ≤ v (Function.update x k z)) :
    condCoordExpectation P u k x ≤ condCoordExpectation P v k x := by
  simpa using integral_mono_ae hu hv huv

/-- Measurability of `condCoordLIntegral` for a measurable `ℝ≥0∞`-valued function via Tonelli. -/
theorem measurable_condCoordLIntegral {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {g : (Fin n → 𝒳) → ℝ≥0∞} (hg : Measurable g) (k : Fin n)
    [SFinite (P k)] :
    Measurable (condCoordLIntegral P g k) := by
  have hm : Measurable (fun q : (Fin n → 𝒳) × 𝒳 ↦ g (Function.update q.1 k q.2)) :=
    hg.comp measurable_update'
  exact hm.lintegral_prod_right'

/-- Measurability of `condCoordExpectation` for any measurable real-valued function. -/
theorem measurable_condCoordExpectation {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {u : (Fin n → 𝒳) → ℝ} (hu : Measurable u) (k : Fin n)
    [SFinite (P k)] :
    Measurable (condCoordExpectation P u k) := by
  have hm : Measurable (fun q : (Fin n → 𝒳) × 𝒳 ↦ u (Function.update q.1 k q.2)) :=
    hu.comp measurable_update'
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Integrability of `condCoordExpectation P u k` under the product measure `Measure.pi P`. -/
theorem integrable_condCoordExpectation {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    {u : (Fin n → 𝒳) → ℝ} (hu : Integrable u (Measure.pi P)) (k : Fin n) :
    Integrable (condCoordExpectation P u k) (Measure.pi P) := by
  have hmp := TauCeti.measurePreserving_update_prod_pi P k
  have hint : Integrable (fun q : (Fin n → 𝒳) × 𝒳 ↦ u (Function.update q.1 k q.2))
      ((Measure.pi P).prod (P k)) :=
    hmp.integrable_comp_of_integrable hu
  exact hint.integral_prod_left

/-- Tower identity: the expectation of `condCoordExpectation P u k` under `Measure.pi P` equals
the expectation of `u`. -/
theorem integral_condCoordExpectation {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    {u : (Fin n → 𝒳) → ℝ} (hu : Integrable u (Measure.pi P)) (k : Fin n) :
    ∫ x, condCoordExpectation P u k x ∂(Measure.pi P) = ∫ x, u x ∂(Measure.pi P) :=
  TauCeti.integral_integral_update_pi P k hu

/-- Commutativity of coordinate conditional lower Lebesgue integrals by Tonelli's theorem. -/
theorem condCoordLIntegral_comm {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {g : (Fin n → 𝒳) → ℝ≥0∞} (hg : Measurable g)
    (i j : Fin n) (x : Fin n → 𝒳) [SFinite (P i)] [SFinite (P j)] :
    condCoordLIntegral P (condCoordLIntegral P g j) i x =
      condCoordLIntegral P (condCoordLIntegral P g i) j x := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp only [condCoordLIntegral_apply]
    have hm : Measurable (fun p : 𝒳 × 𝒳 ↦ g (Function.update (Function.update x i p.1) j p.2)) :=
      hg.comp (measurable_update'.comp
        ((measurable_update'.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun z ↦ lintegral_congr fun y ↦ ?_
    rw [Function.update_comm hij.symm]

/-- Pointwise commutativity of coordinate conditional expectations under two-coordinate slice
integrability. -/
theorem condCoordExpectation_comm {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {u : (Fin n → 𝒳) → ℝ} (i j : Fin n) (x : Fin n → 𝒳)
    [SFinite (P i)] [SFinite (P j)]
    (hu : Integrable (fun p : 𝒳 × 𝒳 ↦ u (Function.update (Function.update x i p.1) j p.2))
      ((P i).prod (P j))) :
    condCoordExpectation P (condCoordExpectation P u j) i x =
      condCoordExpectation P (condCoordExpectation P u i) j x := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp only [condCoordExpectation_apply]
    rw [integral_integral_swap hu]
    refine integral_congr_ae (ae_of_all _ fun z ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    dsimp only
    rw [Function.update_comm hij.symm]

/-- Pointwise commutativity of coordinate conditional expectations for bounded measurable
functions. -/
theorem condCoordExpectation_comm_of_norm_le {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {u : (Fin n → 𝒳) → ℝ} (hu : Measurable u)
    {C : ℝ} (hC : ∀ y, |u y| ≤ C) (i j : Fin n) (x : Fin n → 𝒳)
    [IsFiniteMeasure (P i)] [IsFiniteMeasure (P j)] :
    condCoordExpectation P (condCoordExpectation P u j) i x =
      condCoordExpectation P (condCoordExpectation P u i) j x := by
  refine condCoordExpectation_comm P i j x ?_
  have hm : Measurable (fun p : 𝒳 × 𝒳 ↦ u (Function.update (Function.update x i p.1) j p.2)) :=
    hu.comp (measurable_update'.comp
      ((measurable_update'.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun p ↦ by simpa using hC _)

/-- Almost-everywhere commutativity of coordinate conditional expectations for integrable
functions on `Measure.pi P`. -/
theorem condCoordExpectation_comm_ae {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ l, IsProbabilityMeasure (P l)]
    {u : (Fin n → 𝒳) → ℝ} (hu : Integrable u (Measure.pi P)) (i j : Fin n) :
    condCoordExpectation P (condCoordExpectation P u j) i =ᵐ[Measure.pi P]
      condCoordExpectation P (condCoordExpectation P u i) j := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · have hmp := TauCeti.measurePreserving_update_update P hij
    filter_upwards [(hmp.integrable_comp_of_integrable hu).prod_right_ae] with x hx
    exact condCoordExpectation_comm P i j x hx

/-- Equivalence between `condCoordExpectation P u k` and Mathlib's measure-theoretic conditional
expectation `MeasureTheory.condExp` with respect to the sub-$\sigma$-algebra generated by all
coordinates other than `k`. -/
theorem condCoordExpectation_ae_eq_condExp {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    {u : (Fin n → 𝒳) → ℝ} (hu : Integrable u (Measure.pi P)) (k : Fin n) :
    condCoordExpectation P u k =ᵐ[Measure.pi P]
      (Measure.pi P)[u | MeasurableSpace.comap
        (fun x (j : {j : Fin n // j ≠ k}) ↦ x j.1) inferInstance] := by
  classical
  let proj : (Fin n → 𝒳) → ({j : Fin n // j ≠ k} → 𝒳) := fun x j ↦ x j.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
  have hm : MeasurableSpace.comap proj MeasurableSpace.pi ≤ MeasurableSpace.pi :=
    hproj_meas.comap_le
  have : IsFiniteMeasure ((Measure.pi P).trim hm) := isFiniteMeasure_trim hm
  have hproj_upd : ∀ (x : Fin n → 𝒳) (z : 𝒳), proj (Function.update x k z) = proj x := by
    intro x z
    ext j
    simp [proj, Function.update_of_ne j.2]
  let ins : ({j : Fin n // j ≠ k} → 𝒳) → 𝒳 → (Fin n → 𝒳) :=
    fun y z i ↦ if h : i = k then z else y ⟨i, h⟩
  have hins_eq : ∀ (x : Fin n → 𝒳) (z : 𝒳), Function.update x k z = ins (proj x) z := by
    intro x z
    ext i
    by_cases hi : i = k
    · subst hi; simp [ins]
    · simp [ins, proj, hi]
  have hins_meas : Measurable (fun p : ({j : Fin n // j ≠ k} → 𝒳) × 𝒳 ↦ ins p.1 p.2) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i = k
    · subst hi; simp only [ins, ↓reduceDIte]; exact measurable_snd
    · simp only [ins, hi, ↓reduceDIte]
      exact (measurable_pi_apply (⟨i, hi⟩ : {j : Fin n // j ≠ k})).comp measurable_fst
  let u' : (Fin n → 𝒳) → ℝ := hu.1.mk u
  have hsm_u' : StronglyMeasurable[MeasurableSpace.comap proj MeasurableSpace.pi]
      (condCoordExpectation P u' k) := by
    have hH : StronglyMeasurable
        (fun y : {j : Fin n // j ≠ k} → 𝒳 ↦ ∫ z, u' (ins y z) ∂(P k)) :=
      (hu.1.stronglyMeasurable_mk.comp_measurable hins_meas).integral_prod_right'
    have hfun : condCoordExpectation P u' k =
        fun x ↦ ∫ z, u' (ins (proj x) z) ∂(P k) := by
      ext x
      simp only [condCoordExpectation_apply, hins_eq]
    rw [hfun]
    exact hH.comp_measurable (comap_measurable proj)
  have hae_u : condCoordExpectation P u k =ᵐ[Measure.pi P] condCoordExpectation P u' k := by
    have hmp := TauCeti.measurePreserving_update_prod_pi P k
    filter_upwards
      [Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae_eq_comp hu.1.ae_eq_mk)] with x hx
    exact integral_congr_ae hx
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hu
    (fun s _ _ ↦ (integrable_condCoordExpectation hu k).integrableOn) (fun s hs _ ↦ ?_)
    (hsm_u'.aestronglyMeasurable.congr hae_u.symm)
  obtain ⟨t, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hs_meas : MeasurableSet (proj ⁻¹' t) := hm _ hs
  rw [← integral_indicator hs_meas, ← integral_indicator hs_meas]
  have hind : (proj ⁻¹' t).indicator (condCoordExpectation P u k) =
      condCoordExpectation P ((proj ⁻¹' t).indicator u) k := by
    ext x
    by_cases hx : x ∈ proj ⁻¹' t
    · have hmem : ∀ z, Function.update x k z ∈ proj ⁻¹' t := fun z ↦ by
        simpa only [Set.mem_preimage, hproj_upd x z] using hx
      simp [hx, hmem]
    · have hnmem : ∀ z, Function.update x k z ∉ proj ⁻¹' t := fun z ↦ by
        simpa only [Set.mem_preimage, hproj_upd x z] using hx
      simp [hx, hnmem]
  rw [hind]
  exact integral_condCoordExpectation (hu.indicator hs_meas) k

end CondCoord

/-! ### Coordinate Essential Supremum -/

section CoordEssSup

/-- Coordinate essential supremum $\sup_k f(x) = \mathrm{ess\,sup}_{z \sim P_k} f(x_{-k}, z)$
taking values in `EReal` so that unbounded coordinates are represented faithfully by `⊤`. -/
def coordEssSup {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) : EReal :=
  essSup (fun z ↦ (f (Function.update x k z) : EReal)) (P k)

/-- Real projection `(coordEssSup P f k x).toReal` of the coordinate essential supremum. -/
def coordEssSupReal {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) : ℝ :=
  (coordEssSup P f k x).toReal

/-- Definitional unfolding of `coordEssSup`. -/
theorem coordEssSup_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    coordEssSup P f k x = essSup (fun z ↦ (f (Function.update x k z) : EReal)) (P k) := rfl

/-- Definitional unfolding of `coordEssSupReal`. -/
theorem coordEssSupReal_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    coordEssSupReal P f k x = (coordEssSup P f k x).toReal := rfl

/-- Updating coordinate `k` does not affect `coordEssSup` in coordinate `k`. -/
@[simp, grind =]
theorem coordEssSup_update_self {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) (y : 𝒳) :
    coordEssSup P f k (Function.update x k y) = coordEssSup P f k x := by
  simp only [coordEssSup_def, Function.update_idem]

/-- Updating coordinate `k` does not affect `coordEssSupReal` in coordinate `k`. -/
@[simp, grind =]
theorem coordEssSupReal_update_self {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) (y : 𝒳) :
    coordEssSupReal P f k (Function.update x k y) = coordEssSupReal P f k x := by
  simp only [coordEssSupReal_def, coordEssSup_update_self]

/-- Under a probability measure on coordinate `k`, `coordEssSup` is strictly greater than `⊥`. -/
theorem bot_lt_coordEssSup {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} (f : (Fin n → 𝒳) → ℝ) (k : Fin n) [IsProbabilityMeasure (P k)]
    (x : Fin n → 𝒳) :
    ⊥ < coordEssSup P f k x := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hae : ∀ᵐ z ∂(P k), (f (Function.update x k z) : EReal) ≤ coordEssSup P f k x :=
    ae_le_essSup
  rw [hbot] at hae
  obtain ⟨z, hz⟩ := hae.exists
  exact absurd hz (not_le_of_gt (EReal.bot_lt_coe _))

/-- When `coordEssSup P f k x < ⊤`, `f (Function.update x k z)` is `P k`-almost everywhere bounded
above by `coordEssSupReal P f k x`. -/
theorem ae_le_coordEssSupReal {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} {f : (Fin n → 𝒳) → ℝ} {k : Fin n} {x : Fin n → 𝒳}
    (htop : coordEssSup P f k x < ⊤) :
    ∀ᵐ z ∂(P k), f (Function.update x k z) ≤ coordEssSupReal P f k x := by
  rcases eq_or_ne (P k) 0 with h0 | hne
  · simp [h0]
  · have hbot : coordEssSup P f k x ≠ ⊥ := by
      intro hbot
      have : (ae (P k)).NeBot := ae_neBot.mpr hne
      have hae : ∀ᵐ z ∂(P k), (f (Function.update x k z) : EReal) ≤ coordEssSup P f k x :=
        ae_le_essSup
      rw [hbot] at hae
      obtain ⟨z, hz⟩ := hae.exists
      exact absurd hz (not_le_of_gt (EReal.bot_lt_coe _))
    have hcoe : ((coordEssSupReal P f k x : ℝ) : EReal) = coordEssSup P f k x :=
      EReal.coe_toReal htop.ne hbot
    filter_upwards [ae_le_essSup (f := fun z ↦ (f (Function.update x k z) : EReal)) (μ := P k)]
      with z hz
    rw [← EReal.coe_le_coe_iff, hcoe]
    exact hz

/-- If `f (Function.update x k z) ≤ c` holds `P k`-almost everywhere under a probability measure,
then `coordEssSupReal P f k x ≤ c`. -/
theorem coordEssSupReal_le_of_ae_le {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} {f : (Fin n → 𝒳) → ℝ} {k : Fin n} [IsProbabilityMeasure (P k)]
    {x : Fin n → 𝒳} {c : ℝ} (hc : ∀ᵐ z ∂(P k), f (Function.update x k z) ≤ c) :
    coordEssSupReal P f k x ≤ c := by
  have hle : coordEssSup P f k x ≤ (c : EReal) :=
    essSup_le_of_ae_le (c : EReal) (hc.mono fun z hz ↦ EReal.coe_le_coe_iff.mpr hz)
  have hbot : coordEssSup P f k x ≠ ⊥ := (bot_lt_coordEssSup f k x).ne'
  simpa only [coordEssSupReal_def, EReal.toReal_coe] using
    EReal.toReal_le_toReal hle hbot (EReal.coe_ne_top c)

private theorem ereal_exists_rat_btwn {c d : EReal} (h : c < d) :
    ∃ q : ℚ, c < (q : ℝ) ∧ ((q : ℝ) : EReal) < d := by
  induction c using EReal.rec with
  | bot =>
    induction d using EReal.rec with
    | bot => simp at h
    | coe y =>
      refine ⟨⌊y⌋ - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr ?_⟩
      push_cast
      linarith [Int.floor_le y]
    | top => exact ⟨0, by simp, by simp⟩
  | coe x =>
    induction d using EReal.rec with
    | bot => simp at h
    | coe y =>
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.mp h)
      exact ⟨q, EReal.coe_lt_coe_iff.mpr h1, EReal.coe_lt_coe_iff.mpr h2⟩
    | top =>
      refine ⟨⌈x⌉ + 1, EReal.coe_lt_coe_iff.mpr ?_, EReal.coe_lt_top _⟩
      push_cast
      linarith [Int.le_ceil x]
  | top => simp at h

/-- Rational threshold characterization of `coordEssSup P f k x ≤ c`. -/
theorem coordEssSup_le_iff {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) (c : EReal) :
    coordEssSup P f k x ≤ c ↔
      ∀ q : ℚ, c < (q : ℝ) → P k {z | (q : ℝ) < f (Function.update x k z)} = 0 := by
  constructor
  · intro h q hq
    have hlt : coordEssSup P f k x < ((q : ℝ) : EReal) := lt_of_le_of_lt h hq
    exact measure_mono_null (fun z hz ↦ not_lt_of_gt (EReal.coe_lt_coe_iff.mpr hz))
      (ae_iff.mp (ae_lt_of_essSup_lt hlt))
  · intro h
    by_contra! hlt
    obtain ⟨q, hcq, hqess⟩ := ereal_exists_rat_btwn hlt
    have hae : ∀ᵐ z ∂(P k), (f (Function.update x k z) : EReal) ≤ ((q : ℝ) : EReal) := by
      have h0 : P k {z | (q : ℝ) < f (Function.update x k z)} = 0 := h q hcq
      have hnot : ∀ᵐ z ∂(P k), ¬ ((q : ℝ) < f (Function.update x k z)) :=
        ae_iff.mpr (by simpa using h0)
      filter_upwards [hnot] with z hz
      exact EReal.coe_le_coe_iff.mpr (not_lt.mp hz)
    exact absurd (essSup_le_of_ae_le ((q : ℝ) : EReal) hae) (not_le_of_gt hqess)

/-- Measurability of `coordEssSup P f k` via rational thresholding and Tonelli's theorem. -/
theorem measurable_coordEssSup {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) (k : Fin n)
    [SFinite (P k)] :
    Measurable (coordEssSup P f k) := by
  refine measurable_of_Iic fun c ↦ ?_
  have hset : coordEssSup P f k ⁻¹' Iic c =
      ⋂ q : {q : ℚ // c < (q : ℝ)},
        {x : Fin n → 𝒳 | P k {z | (q.1 : ℝ) < f (Function.update x k z)} = 0} := by
    ext x
    simp only [mem_preimage, mem_Iic, coordEssSup_le_iff, mem_iInter, Subtype.forall,
      mem_ofPred_eq]
  rw [hset]
  refine MeasurableSet.iInter fun q ↦ ?_
  let S : Set ((Fin n → 𝒳) × 𝒳) := {p | (q.1 : ℝ) < f (Function.update p.1 k p.2)}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hf.comp measurable_update')
  have hmeas_int : Measurable (fun x : Fin n → 𝒳 ↦ ∫⁻ z, S.indicator 1 (x, z) ∂(P k)) :=
    (measurable_const.indicator hS).lintegral_prod_right'
  have heq : (fun x : Fin n → 𝒳 ↦ P k {z | (q.1 : ℝ) < f (Function.update x k z)}) =
      fun x : Fin n → 𝒳 ↦ ∫⁻ z, S.indicator 1 (x, z) ∂(P k) := by
    ext x
    have hpre : {z | (q.1 : ℝ) < f (Function.update x k z)} = Prod.mk x ⁻¹' S := rfl
    rw [hpre, ← lintegral_indicator_one (measurable_prodMk_left hS)]
    rfl
  have hpre0 : {x : Fin n → 𝒳 | P k {z | (q.1 : ℝ) < f (Function.update x k z)} = 0} =
      (fun x : Fin n → 𝒳 ↦ P k {z | (q.1 : ℝ) < f (Function.update x k z)}) ⁻¹' {0} := rfl
  rw [hpre0, heq]
  exact hmeas_int (measurableSet_singleton 0)

/-- Measurability of `coordEssSupReal P f k` for measurable `f`. -/
theorem measurable_coordEssSupReal {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) (k : Fin n)
    [SFinite (P k)] :
    Measurable (coordEssSupReal P f k) :=
  (measurable_coordEssSup P hf k).ereal_toReal

end CoordEssSup

/-! ### Coordinate Upper Gap -/

section CoordGap

/-- `ℝ≥0∞`-valued coordinate upper gap $(\sup_k f(x) - f(x))_+$ in `ℝ≥0∞`. -/
def coordGapENN {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) : ℝ≥0∞ :=
  (coordEssSup P f k x - (f x : EReal)).toENNReal

/-- Real-valued coordinate upper gap $D_k(x) = \sup_k f(x) - f(x)$. -/
def coordGap {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) : ℝ :=
  coordEssSupReal P f k x - f x

/-- Definitional unfolding of `coordGapENN`. -/
theorem coordGapENN_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    coordGapENN P f k x = (coordEssSup P f k x - (f x : EReal)).toENNReal := rfl

/-- Definitional unfolding of `coordGap`. -/
theorem coordGap_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    coordGap P f k x = coordEssSupReal P f k x - f x := rfl

private theorem measurable_ereal_sub_coe :
    Measurable (fun p : EReal × ℝ ↦ p.1 - (p.2 : EReal)) := by
  refine EReal.measurable_of_real_prod ?_ ?_ ?_
  · have hcoe : (fun p : ℝ × ℝ ↦ (p.1 : EReal) - (p.2 : EReal)) =
        fun p : ℝ × ℝ ↦ ((p.1 - p.2 : ℝ) : EReal) := by
      ext p
      exact (EReal.coe_sub p.1 p.2).symm
    rw [hcoe]
    exact (measurable_fst.sub measurable_snd).coe_real_ereal
  · have hbot : (fun r : ℝ ↦ (⊥ : EReal) - (r : EReal)) = fun _ ↦ ⊥ := by
      ext r
      exact EReal.bot_sub (r : EReal)
    rw [hbot]
    exact measurable_const
  · have htop : (fun r : ℝ ↦ (⊤ : EReal) - (r : EReal)) = fun _ ↦ ⊤ := by
      ext r
      exact EReal.top_sub_coe r
    rw [htop]
    exact measurable_const

/-- Measurability of `coordGapENN P f k` for measurable `f`. -/
theorem measurable_coordGapENN {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) (k : Fin n)
    [SFinite (P k)] :
    Measurable (coordGapENN P f k) :=
  (measurable_ereal_sub_coe.comp ((measurable_coordEssSup P hf k).prodMk hf)).ereal_toENNReal

/-- Measurability of `coordGap P f k` for measurable `f`. -/
theorem measurable_coordGap {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) (k : Fin n)
    [SFinite (P k)] :
    Measurable (coordGap P f k) :=
  (measurable_coordEssSupReal P hf k).sub hf

/-- Under `∀ᵐ x ∂(Measure.pi P), coordEssSup P f k x < ⊤`, the coordinate gap `coordGap P f k x`
is almost everywhere nonnegative on the product space. -/
theorem coordGap_nonneg_ae {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) (k : Fin n)
    (htop : ∀ᵐ x ∂(Measure.pi P), coordEssSup P f k x < ⊤) :
    ∀ᵐ x ∂(Measure.pi P), 0 ≤ coordGap P f k x := by
  have hS : MeasurableSet
      {q : (Fin n → 𝒳) × 𝒳 | f (Function.update q.1 k q.2) ≤ coordEssSupReal P f k q.1} :=
    measurableSet_le (hf.comp measurable_update')
      ((measurable_coordEssSupReal P hf k).comp measurable_fst)
  have hae_prod : ∀ᵐ q ∂((Measure.pi P).prod (P k)),
      f (Function.update q.1 k q.2) ≤ coordEssSupReal P f k (Function.update q.1 k q.2) := by
    simp_rw [coordEssSupReal_update_self]
    exact (Measure.ae_prod_iff_ae_ae hS).2 (htop.mono fun _ hx ↦ ae_le_coordEssSupReal hx)
  have hmp := TauCeti.measurePreserving_update_prod_pi P k
  have hE : MeasurableSet {x : Fin n → 𝒳 | f x ≤ coordEssSupReal P f k x} :=
    measurableSet_le hf (measurable_coordEssSupReal P hf k)
  have hae_le : ∀ᵐ x ∂(Measure.pi P), f x ≤ coordEssSupReal P f k x := by
    rw [← hmp.map_eq, ae_map_iff hmp.aemeasurable hE]
    exact hae_prod
  filter_upwards [hae_le] with x hx
  exact sub_nonneg.mpr hx

/-- Almost-everywhere agreement between `ENNReal.ofReal (coordGap P f k x)` and
`coordGapENN P f k x` when `coordEssSup P f k x < ⊤` almost everywhere. -/
theorem ofReal_coordGap_ae_eq {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} (f : (Fin n → 𝒳) → ℝ) (k : Fin n) [IsProbabilityMeasure (P k)]
    (htop : ∀ᵐ x ∂(Measure.pi P), coordEssSup P f k x < ⊤) :
    (fun x ↦ ENNReal.ofReal (coordGap P f k x)) =ᵐ[Measure.pi P] coordGapENN P f k := by
  filter_upwards [htop] with x hx
  have hbot : coordEssSup P f k x ≠ ⊥ := (bot_lt_coordEssSup f k x).ne'
  have hcoe : ((coordEssSupReal P f k x : ℝ) : EReal) = coordEssSup P f k x :=
    EReal.coe_toReal hx.ne hbot
  rw [coordGapENN_def, coordGap_def, ← hcoe, ← EReal.coe_sub, EReal.real_coe_toENNReal]

end CoordGap

/-! ### Conditional Gap Moments and Uniform Variance Bound -/

section GapMoments

/-- Conditional $p$-th moment $\mathbb{E}^{(k)}[D_k^p](x)$ in `ℝ≥0∞`. -/
def condGapMomentENN {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) (k : Fin n) (x : Fin n → 𝒳) : ℝ≥0∞ :=
  ∫⁻ z, (coordGapENN P f k (Function.update x k z)) ^ p ∂(P k)

/-- Real projection of the conditional $p$-th moment $\mathbb{E}^{(k)}[D_k^p](x)$. -/
def condGapMoment {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) (k : Fin n) (x : Fin n → 𝒳) : ℝ :=
  (condGapMomentENN P f p k x).toReal

/-- Essential supremum $V = \left\|\sum_{k=1}^n \mathbb{E}^{(k)}[D_k^p]\right\|_{L_\infty(P)}$
in `ℝ≥0∞`. -/
def mcdiarmidVarianceENN {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) : ℝ≥0∞ :=
  essSup (fun x ↦ ∑ k : Fin n, condGapMomentENN P f p k x) (Measure.pi P)

/-- Real projection of the uniform conditional gap moment bound `mcdiarmidVarianceENN P f p`. -/
def mcdiarmidVariance {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) : ℝ :=
  (mcdiarmidVarianceENN P f p).toReal

/-- Definitional unfolding of `condGapMomentENN`. -/
theorem condGapMomentENN_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    condGapMomentENN P f p k x = ∫⁻ z, (coordGapENN P f k (Function.update x k z)) ^ p ∂(P k) :=
  rfl

/-- Definitional unfolding of `condGapMoment`. -/
theorem condGapMoment_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    condGapMoment P f p k x = (condGapMomentENN P f p k x).toReal := rfl

/-- Definitional unfolding of `mcdiarmidVarianceENN`. -/
theorem mcdiarmidVarianceENN_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) :
    mcdiarmidVarianceENN P f p =
      essSup (fun x ↦ ∑ k : Fin n, condGapMomentENN P f p k x) (Measure.pi P) := rfl

/-- Definitional unfolding of `mcdiarmidVariance`. -/
theorem mcdiarmidVariance_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) :
    mcdiarmidVariance P f p = (mcdiarmidVarianceENN P f p).toReal := rfl

/-- Updating coordinate `k` does not affect `condGapMomentENN` in coordinate `k`. -/
@[simp, grind =]
theorem condGapMomentENN_update_self {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) (k : Fin n)
    (x : Fin n → 𝒳) (y : 𝒳) :
    condGapMomentENN P f p k (Function.update x k y) = condGapMomentENN P f p k x := by
  simp only [condGapMomentENN_def, Function.update_idem]

/-- Updating coordinate `k` does not affect `condGapMoment` in coordinate `k`. -/
@[simp, grind =]
theorem condGapMoment_update_self {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) (k : Fin n)
    (x : Fin n → 𝒳) (y : 𝒳) :
    condGapMoment P f p k (Function.update x k y) = condGapMoment P f p k x := by
  simp only [condGapMoment_def, condGapMomentENN_update_self]

/-- Nonnegativity of `condGapMoment`. -/
theorem condGapMoment_nonneg {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) (k : Fin n) (x : Fin n → 𝒳) :
    0 ≤ condGapMoment P f p k x :=
  ENNReal.toReal_nonneg

/-- Nonnegativity of `mcdiarmidVariance`. -/
theorem mcdiarmidVariance_nonneg {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (f : (Fin n → 𝒳) → ℝ) (p : ℝ) :
    0 ≤ mcdiarmidVariance P f p :=
  ENNReal.toReal_nonneg

/-- Measurability of `condGapMomentENN P f p k` for measurable `f`. -/
theorem measurable_condGapMomentENN {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) (p : ℝ) (k : Fin n)
    [SFinite (P k)] :
    Measurable (condGapMomentENN P f p k) :=
  (((measurable_coordGapENN P hf k).comp measurable_update').pow_const p).lintegral_prod_right'

/-- Measurability of `condGapMoment P f p k` for measurable `f`. -/
theorem measurable_condGapMoment {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) (p : ℝ) (k : Fin n)
    [SFinite (P k)] :
    Measurable (condGapMoment P f p k) :=
  (measurable_condGapMomentENN P hf p k).ennreal_toReal

/-- When `mcdiarmidVarianceENN P f p < ⊤`, each conditional $p$-th moment `condGapMomentENN P f p k`
is finite almost everywhere under `Measure.pi P`. -/
theorem condGapMomentENN_lt_top_ae {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} {f : (Fin n → 𝒳) → ℝ} {p : ℝ}
    (hV : mcdiarmidVarianceENN P f p < ⊤) (k : Fin n) :
    ∀ᵐ x ∂(Measure.pi P), condGapMomentENN P f p k x < ⊤ := by
  filter_upwards [ENNReal.ae_le_essSup
    (f := fun x ↦ ∑ j : Fin n, condGapMomentENN P f p j x) (μ := Measure.pi P)] with x hx
  exact lt_of_le_of_lt
    (Finset.single_le_sum (f := fun j ↦ condGapMomentENN P f p j x)
      (fun _ _ ↦ zero_le) (Finset.mem_univ k))
    (lt_of_le_of_lt hx hV)

/-- When `1 < p` and `mcdiarmidVarianceENN P f p < ⊤`, the coordinate essential supremum
`coordEssSup P f k x` is strictly below `⊤` almost everywhere under `Measure.pi P`. -/
theorem coordEssSup_lt_top_ae {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    {f : (Fin n → 𝒳) → ℝ} {p : ℝ} (hp1 : 1 < p)
    (hV : mcdiarmidVarianceENN P f p < ⊤) (k : Fin n) :
    ∀ᵐ x ∂(Measure.pi P), coordEssSup P f k x < ⊤ := by
  filter_upwards [condGapMomentENN_lt_top_ae hV k] with x hx
  by_contra! htop
  have htop_eq : coordEssSup P f k x = ⊤ := top_le_iff.mp htop
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hconst : (fun z : 𝒳 ↦ (coordGapENN P f k (Function.update x k z)) ^ p) = fun _ ↦ ⊤ := by
    ext z
    rw [coordGapENN_def, coordEssSup_update_self, htop_eq, EReal.top_sub_coe,
      EReal.toENNReal_top, ENNReal.top_rpow_of_pos hp0]
  have hmom_top : condGapMomentENN P f p k x = ⊤ := by
    rw [condGapMomentENN_def, hconst, lintegral_const, measure_univ, mul_one]
  exact absurd (hmom_top ▸ hx) (lt_irrefl ⊤)

/-- Almost-everywhere agreement between `condGapMoment P f p k` and the real conditional
expectation `condCoordExpectation P (fun y ↦ coordGap P f k y ^ p) k`. -/
theorem condGapMoment_ae_eq_condCoordExpectation {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) {p : ℝ} (hp1 : 1 < p)
    (hV : mcdiarmidVarianceENN P f p < ⊤) (k : Fin n) :
    condGapMoment P f p k =ᵐ[Measure.pi P]
      condCoordExpectation P (fun y ↦ coordGap P f k y ^ p) k := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1.le
  have htop := coordEssSup_lt_top_ae hp1 hV k
  have hnonneg := coordGap_nonneg_ae hf k htop
  have hmp := TauCeti.measurePreserving_update_prod_pi P k
  have hS_nonneg :
      MeasurableSet {q : (Fin n → 𝒳) × 𝒳 | 0 ≤ coordGap P f k (Function.update q.1 k q.2)} :=
    measurableSet_le measurable_const ((measurable_coordGap P hf k).comp measurable_update')
  have hae_slice_nonneg : ∀ᵐ x ∂(Measure.pi P),
      ∀ᵐ z ∂(P k), 0 ≤ coordGap P f k (Function.update x k z) := by
    refine (Measure.ae_prod_iff_ae_ae hS_nonneg).1 ?_
    exact hmp.quasiMeasurePreserving.tendsto_ae.eventually hnonneg
  filter_upwards [htop, hae_slice_nonneg] with x hx_top hx_nn
  have hbot : coordEssSup P f k x ≠ ⊥ := (bot_lt_coordEssSup f k x).ne'
  have hcoe : ((coordEssSupReal P f k x : ℝ) : EReal) = coordEssSup P f k x :=
    EReal.coe_toReal hx_top.ne hbot
  have hmeas_slice : AEStronglyMeasurable
      (fun z ↦ coordGap P f k (Function.update x k z) ^ p) (P k) :=
    (((measurable_coordGap P hf k).comp
      (measurable_update'.comp
        (measurable_const.prodMk measurable_id))).pow_const p).aestronglyMeasurable
  rw [condCoordExpectation_apply, condGapMoment_def, condGapMomentENN_def,
    integral_eq_lintegral_of_nonneg_ae (hx_nn.mono fun z hz ↦ Real.rpow_nonneg hz p) hmeas_slice]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hx_nn] with z hz
  have hgap_eq : coordGapENN P f k (Function.update x k z) =
      ENNReal.ofReal (coordGap P f k (Function.update x k z)) := by
    rw [coordGapENN_def, coordEssSup_update_self, coordGap_def, coordEssSupReal_update_self,
      ← hcoe, ← EReal.coe_sub, EReal.real_coe_toENNReal]
  rw [hgap_eq, ENNReal.ofReal_rpow_of_nonneg hz hp0]

/-- Almost everywhere on `Measure.pi P`, the sum of conditional $p$-th moments of the coordinate
gaps is at most `mcdiarmidVariance P f p`. -/
theorem sum_condGapMoment_ae_le_mcdiarmidVariance {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} {f : (Fin n → 𝒳) → ℝ} {p : ℝ}
    (hV : mcdiarmidVarianceENN P f p < ⊤) :
    ∀ᵐ x ∂(Measure.pi P), ∑ k : Fin n, condGapMoment P f p k x ≤ mcdiarmidVariance P f p := by
  filter_upwards [ENNReal.ae_le_essSup
    (f := fun x ↦ ∑ j : Fin n, condGapMomentENN P f p j x) (μ := Measure.pi P)] with x hx
  have hfin : ∀ k ∈ (Finset.univ : Finset (Fin n)), condGapMomentENN P f p k x ≠ ⊤ := fun k _ ↦
    (lt_of_le_of_lt
      (Finset.single_le_sum (f := fun j ↦ condGapMomentENN P f p j x)
        (fun _ _ ↦ zero_le) (Finset.mem_univ k))
      (lt_of_le_of_lt hx hV)).ne
  simp only [condGapMoment_def, mcdiarmidVariance_def]
  rw [← ENNReal.toReal_sum hfin]
  exact ENNReal.toReal_mono hV.ne hx

end GapMoments

/-! ### Hybrid Telescoping Vectors and Essential Upper Boundedness -/

section HybridAndBound

/-- Hybrid telescoping vector $H^{(k)}(x, y)$ agreeing with `y` on coordinates `< k` and with `x`
on coordinates `≥ k`. -/
def hybridVec {n : ℕ} {𝒳 : Type*} (x y : Fin n → 𝒳) (k : ℕ) (i : Fin n) : 𝒳 :=
  if (i : ℕ) < k then y i else x i

/-- Definitional unfolding of `hybridVec`. -/
theorem hybridVec_def {n : ℕ} {𝒳 : Type*} (x y : Fin n → 𝒳) (k : ℕ) (i : Fin n) :
    hybridVec x y k i = if (i : ℕ) < k then y i else x i := rfl

/-- At step `0`, `hybridVec x y 0` equals `x`. -/
@[simp, grind =]
theorem hybridVec_zero {n : ℕ} {𝒳 : Type*} (x y : Fin n → 𝒳) :
    hybridVec x y 0 = x := by
  ext i
  simp [hybridVec_def]

/-- At step `n`, `hybridVec x y n` equals `y`. -/
@[simp, grind =]
theorem hybridVec_self {n : ℕ} {𝒳 : Type*} (x y : Fin n → 𝒳) :
    hybridVec x y n = y := by
  ext i
  simp [hybridVec_def, i.isLt]

/-- Advancing from `k` to `k + 1` updates coordinate `k` of `hybridVec x y k` to `y k`. -/
theorem hybridVec_succ {n : ℕ} {𝒳 : Type*} (x y : Fin n → 𝒳) (k : Fin n) :
    hybridVec x y (k + 1) = Function.update (hybridVec x y k) k (y k) := by
  ext i
  rcases eq_or_ne i k with rfl | hik
  · simp [hybridVec_def]
  · rw [Function.update_of_ne hik, hybridVec_def, hybridVec_def]
    have hlt : ((i : ℕ) < (k : ℕ) + 1) ↔ ((i : ℕ) < (k : ℕ)) := by
      have : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
      omega
    simp only [hlt]

/-- Stepping back from `k + 1` to `k` updates coordinate `k` of `hybridVec x y (k + 1)` to `x k`. -/
theorem hybridVec_eq_update_succ {n : ℕ} {𝒳 : Type*} (x y : Fin n → 𝒳) (k : Fin n) :
    hybridVec x y k = Function.update (hybridVec x y (k + 1)) k (x k) := by
  ext i
  rcases eq_or_ne i k with rfl | hik
  · simp [hybridVec_def]
  · rw [Function.update_of_ne hik, hybridVec_def, hybridVec_def]
    have hlt : ((i : ℕ) < (k : ℕ)) ↔ ((i : ℕ) < (k : ℕ) + 1) := by
      have : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hik (Fin.ext h)
      omega
    simp only [hlt]

/-- Updating `y` at coordinate `k` with `w` turns `hybridVec x y (k + 1)` into
`Function.update (hybridVec x y k) k w`. -/
theorem hybridVec_update_right {n : ℕ} {𝒳 : Type*} (x y : Fin n → 𝒳) (k : Fin n) (w : 𝒳) :
    hybridVec x (Function.update y k w) (k + 1) = Function.update (hybridVec x y k) k w := by
  rw [hybridVec_succ, Function.update_self]
  congr 1
  ext i
  by_cases hi : (i : ℕ) < k
  · have hik : i ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hi
    simp [hybridVec_def, hi, Function.update_of_ne hik]
  · simp [hybridVec_def, hi]

/-- Joint measurability of `hybridVec` on `(Fin n → 𝒳) × (Fin n → 𝒳)`. -/
theorem measurable_hybridVec {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] (k : ℕ) :
    Measurable (fun p : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ hybridVec p.1 p.2 k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : (i : ℕ) < k
  · simp only [hybridVec_def, hi, ↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_snd
  · simp only [hybridVec_def, hi, ↓reduceIte]
    exact (measurable_pi_apply i).comp measurable_fst

/-- For every `k : ℕ`, the hybrid vector map `(x, y) ↦ hybridVec x y k` pushes
`(Measure.pi P).prod (Measure.pi P)` forward to `Measure.pi P`. -/
theorem measurePreserving_hybridVec {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ i, IsProbabilityMeasure (P i)] (k : ℕ) :
    MeasurePreserving (fun p : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ hybridVec p.1 p.2 k)
      ((Measure.pi P).prod (Measure.pi P)) (Measure.pi P) := by
  refine ⟨measurable_hybridVec k, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_hybridVec k) (MeasurableSet.univ_pi hs)]
  let s₁ : Fin n → Set 𝒳 := fun i ↦ if (i : ℕ) < k then Set.univ else s i
  let s₂ : Fin n → Set 𝒳 := fun i ↦ if (i : ℕ) < k then s i else Set.univ
  have hpre : (fun p : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ hybridVec p.1 p.2 k) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod, hybridVec_def, s₁, s₂]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi : (i : ℕ) < k
        · simp [hi]
        · simpa [hi] using h i
      · by_cases hi : (i : ℕ) < k
        · simpa [hi] using h i
        · simp [hi]
    · rintro ⟨hx, hy⟩ i
      by_cases hi : (i : ℕ) < k
      · simpa [hi] using hy i
      · simpa [hi] using hx i
  rw [hpre, Measure.prod_prod]
  simp_rw [Measure.pi_pi]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < k
  · simp [s₁, s₂, hi]
  · simp [s₁, s₂, hi]

private lemma lintegral_hybridVec_coordGapENN_rpow_le {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) (p : ℝ) (k : Fin n) :
    ∀ᵐ x ∂(Measure.pi P),
      ∫⁻ y, coordGapENN P f k (hybridVec x y (k + 1)) ^ p ∂(Measure.pi P) ≤
        mcdiarmidVarianceENN P f p := by
  have hS : MeasurableSet {q : (Fin n → 𝒳) × (Fin n → 𝒳) |
      condGapMomentENN P f p k (hybridVec q.1 q.2 k) ≤ mcdiarmidVarianceENN P f p} :=
    measurableSet_le ((measurable_condGapMomentENN P hf p k).comp (measurable_hybridVec k))
      measurable_const
  have hae_mom : ∀ᵐ z ∂(Measure.pi P), condGapMomentENN P f p k z ≤ mcdiarmidVarianceENN P f p := by
    filter_upwards [ENNReal.ae_le_essSup
      (f := fun z ↦ ∑ j : Fin n, condGapMomentENN P f p j z) (μ := Measure.pi P)] with z hz
    exact le_trans
      (Finset.single_le_sum (f := fun j ↦ condGapMomentENN P f p j z)
        (fun _ _ ↦ zero_le) (Finset.mem_univ k))
      hz
  have hae_prod : ∀ᵐ q ∂((Measure.pi P).prod (Measure.pi P)),
      condGapMomentENN P f p k (hybridVec q.1 q.2 k) ≤ mcdiarmidVarianceENN P f p :=
    (measurePreserving_hybridVec P k).quasiMeasurePreserving.tendsto_ae.eventually hae_mom
  filter_upwards [(Measure.ae_prod_iff_ae_ae hS).1 hae_prod] with x hx
  have hmeas_y : Measurable (fun y : Fin n → 𝒳 ↦ coordGapENN P f k (hybridVec x y (k + 1)) ^ p) :=
    ((measurable_coordGapENN P hf k).comp
      ((measurable_hybridVec (k + 1)).comp (measurable_const.prodMk measurable_id))).pow_const p
  rw [← TauCeti.lintegral_pi_update P hmeas_y k]
  have hid : (fun y : Fin n → 𝒳 ↦
      ∫⁻ w, coordGapENN P f k (hybridVec x (Function.update y k w) (k + 1)) ^ p ∂(P k)) =
      fun y : Fin n → 𝒳 ↦ condGapMomentENN P f p k (hybridVec x y k) := by
    ext y
    simp only [condGapMomentENN_def, hybridVec_update_right]
  rw [hid]
  calc
    ∫⁻ y, condGapMomentENN P f p k (hybridVec x y k) ∂(Measure.pi P)
        ≤ ∫⁻ _, mcdiarmidVarianceENN P f p ∂(Measure.pi P) := lintegral_mono_ae hx
    _ = mcdiarmidVarianceENN P f p := by simp

private lemma ae_prod_hybridVec_diff_le {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) {p : ℝ} (hp1 : 1 < p)
    (hV : mcdiarmidVarianceENN P f p < ⊤) :
    ∀ᵐ q ∂((Measure.pi P).prod (Measure.pi P)),
      ∀ k : Fin n,
        0 ≤ coordGap P f k (hybridVec q.1 q.2 k) ∧
        0 ≤ coordGap P f k (hybridVec q.1 q.2 (k + 1)) ∧
        f (hybridVec q.1 q.2 k) - f (hybridVec q.1 q.2 (k + 1)) ≤
          coordGap P f k (hybridVec q.1 q.2 (k + 1)) ∧
        f (hybridVec q.1 q.2 (k + 1)) - f (hybridVec q.1 q.2 k) ≤
          coordGap P f k (hybridVec q.1 q.2 k) := by
  rw [ae_all_iff]
  intro k
  have htop := coordEssSup_lt_top_ae hp1 hV k
  have hnn := coordGap_nonneg_ae hf k htop
  have hmp0 := (measurePreserving_hybridVec P k).quasiMeasurePreserving.tendsto_ae
  have hmp1 := (measurePreserving_hybridVec P (k + 1)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [hmp0.eventually hnn, hmp1.eventually hnn] with q hq0 hq1
  have hsup : coordEssSupReal P f k (hybridVec q.1 q.2 k) =
      coordEssSupReal P f k (hybridVec q.1 q.2 (k + 1)) := by
    rw [hybridVec_eq_update_succ q.1 q.2 k, coordEssSupReal_update_self]
  refine ⟨hq0, hq1, ?_, ?_⟩
  · rw [coordGap_def, ← hsup]
    linarith [coordGap_def P f k (hybridVec q.1 q.2 k)]
  · rw [coordGap_def, hsup]
    linarith [coordGap_def P f k (hybridVec q.1 q.2 (k + 1))]

private lemma eLpNorm_coordGap_le {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ j, IsProbabilityMeasure (P j)]
    {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) {p : ℝ} (hp1 : 1 < p)
    (hV : mcdiarmidVarianceENN P f p < ⊤) (k : Fin n) :
    eLpNorm (coordGap P f k) (ENNReal.ofReal p) (Measure.pi P) ≤
      mcdiarmidVarianceENN P f p ^ (1 / p) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top
    (measurable_coordGap P hf k).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have htop := coordEssSup_lt_top_ae hp1 hV k
  have hnn := coordGap_nonneg_ae hf k htop
  have hofR := ofReal_coordGap_ae_eq f k htop
  have hlin : ∫⁻ z, ‖coordGap P f k z‖ₑ ^ p ∂(Measure.pi P) =
      ∫⁻ z, coordGapENN P f k z ^ p ∂(Measure.pi P) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hnn, hofR] with z hz hzr
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hz, hzr]
  rw [hlin, ← TauCeti.lintegral_pi_update P ((measurable_coordGapENN P hf k).pow_const p) k]
  have hae_mom : ∀ᵐ z ∂(Measure.pi P), condGapMomentENN P f p k z ≤ mcdiarmidVarianceENN P f p := by
    filter_upwards [ENNReal.ae_le_essSup
      (f := fun z ↦ ∑ j : Fin n, condGapMomentENN P f p j z) (μ := Measure.pi P)] with z hz
    exact le_trans
      (Finset.single_le_sum (f := fun j ↦ condGapMomentENN P f p j z)
        (fun _ _ ↦ zero_le) (Finset.mem_univ k))
      hz
  calc
    ∫⁻ z, ∫⁻ w, coordGapENN P f k (Function.update z k w) ^ p ∂(P k) ∂(Measure.pi P)
        = ∫⁻ z, condGapMomentENN P f p k z ∂(Measure.pi P) := rfl
    _ ≤ ∫⁻ _, mcdiarmidVarianceENN P f p ∂(Measure.pi P) := lintegral_mono_ae hae_mom
    _ = mcdiarmidVarianceENN P f p := by simp

/-- If `1 < p` and `mcdiarmidVarianceENN P f p < ⊤`, then `f` is almost surely bounded above
under `Measure.pi P`. -/
theorem ae_le_const_of_mcdiarmidVarianceENN_lt_top
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ k, IsProbabilityMeasure (P k)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hV : mcdiarmidVarianceENN P f p < ⊤) :
    ∃ b : ℝ, ∀ᵐ x ∂(Measure.pi P), f x ≤ b := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_one_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hS_diff : MeasurableSet {q : (Fin n → 𝒳) × (Fin n → 𝒳) |
      max (f q.1 - f q.2) 0 ≤ ∑ k : Fin n, coordGap P f k (hybridVec q.1 q.2 (k + 1))} :=
    measurableSet_le ((hf.comp measurable_fst).sub (hf.comp measurable_snd) |>.max
      measurable_const) (Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_coordGap P hf k).comp (measurable_hybridVec (k + 1)))
  have hae_diff : ∀ᵐ q ∂((Measure.pi P).prod (Measure.pi P)),
      max (f q.1 - f q.2) 0 ≤ ∑ k : Fin n, coordGap P f k (hybridVec q.1 q.2 (k + 1)) := by
    filter_upwards [ae_prod_hybridVec_diff_le hf hp1 hV] with q hq
    refine max_le ?_ (Finset.sum_nonneg fun k _ ↦ (hq k).2.1)
    have htele : f q.1 - f q.2 =
        ∑ k : Fin n, (f (hybridVec q.1 q.2 k) - f (hybridVec q.1 q.2 (k + 1))) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        f (hybridVec q.1 q.2 k) - f (hybridVec q.1 q.2 (k + 1))) n,
        Finset.sum_range_sub' (fun k : ℕ ↦ f (hybridVec q.1 q.2 k)) n,
        hybridVec_zero, hybridVec_self]
    rw [htele]
    exact Finset.sum_le_sum fun k _ ↦ (hq k).2.2.1
  have hae_nn_y : ∀ k : Fin n, ∀ᵐ x ∂(Measure.pi P), ∀ᵐ y ∂(Measure.pi P),
      0 ≤ coordGap P f k (hybridVec x y (k + 1)) := by
    intro k
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const
      ((measurable_coordGap P hf k).comp (measurable_hybridVec (k + 1))))).1 ?_
    exact (measurePreserving_hybridVec P (k + 1)).quasiMeasurePreserving.tendsto_ae.eventually
      (coordGap_nonneg_ae hf k (coordEssSup_lt_top_ae hp1 hV k))
  have hae_ofR_y : ∀ k : Fin n, ∀ᵐ x ∂(Measure.pi P), ∀ᵐ y ∂(Measure.pi P),
      ENNReal.ofReal (coordGap P f k (hybridVec x y (k + 1))) =
        coordGapENN P f k (hybridVec x y (k + 1)) := by
    intro k
    let φ1 : (Fin n → 𝒳) × (Fin n → 𝒳) → ℝ≥0∞ :=
      fun q ↦ ENNReal.ofReal (coordGap P f k (hybridVec q.1 q.2 (k + 1)))
    let φ2 : (Fin n → 𝒳) × (Fin n → 𝒳) → ℝ≥0∞ :=
      fun q ↦ coordGapENN P f k (hybridVec q.1 q.2 (k + 1))
    have hm1 : Measurable φ1 :=
      ((measurable_coordGap P hf k).comp (measurable_hybridVec (k + 1))).ennreal_ofReal
    have hm2 : Measurable φ2 :=
      (measurable_coordGapENN P hf k).comp (measurable_hybridVec (k + 1))
    let S : Set ((Fin n → 𝒳) × (Fin n → 𝒳)) := {q | φ1 q = φ2 q}
    have hS : MeasurableSet S := by
      have hSeq : S = {q | φ1 q ≤ φ2 q} ∩ {q | φ2 q ≤ φ1 q} := by
        ext q
        exact le_antisymm_iff
      rw [hSeq]
      exact (measurableSet_le hm1 hm2).inter (measurableSet_le hm2 hm1)
    exact (Measure.ae_prod_iff_ae_ae hS).1
      ((measurePreserving_hybridVec P (k + 1)).quasiMeasurePreserving.tendsto_ae.eventually
        (ofReal_coordGap_ae_eq f k (coordEssSup_lt_top_ae hp1 hV k)))
  have hae_x_bound : ∀ᵐ x ∂(Measure.pi P),
      ∫⁻ y, ENNReal.ofReal (max (f x - f y) 0 ^ p) ∂(Measure.pi P) ≤
        ENNReal.ofReal ((n : ℝ) ^ p * mcdiarmidVariance P f p) := by
    filter_upwards [(Measure.ae_prod_iff_ae_ae hS_diff).1 hae_diff,
      ae_all_iff.2 hae_nn_y, ae_all_iff.2 hae_ofR_y,
      ae_all_iff.2 (lintegral_hybridVec_coordGapENN_rpow_le hf p)]
      with x hx_diff hx_nn hx_ofR hx_mom
    let h : (Fin n → 𝒳) → ℝ := fun y ↦ max (f x - f y) 0
    let g : Fin n → (Fin n → 𝒳) → ℝ := fun k y ↦ coordGap P f k (hybridVec x y (k + 1))
    have hm_h : AEStronglyMeasurable h (Measure.pi P) :=
      ((measurable_const.sub hf).max measurable_const).aestronglyMeasurable
    have hm_g : ∀ k : Fin n, AEStronglyMeasurable (g k) (Measure.pi P) := fun k ↦
      ((measurable_coordGap P hf k).comp
        ((measurable_hybridVec (k + 1)).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    have hnorm_le : ∀ᵐ y ∂(Measure.pi P), ‖h y‖ₑ ≤ ‖(∑ k ∈ Finset.univ, g k) y‖ₑ := by
      filter_upwards [hx_diff] with y hy
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa only [Finset.sum_apply] using le_trans hy (le_abs_self _)
    have hg_bound : ∀ k : Fin n,
        eLpNorm (g k) (ENNReal.ofReal p) (Measure.pi P) ≤ mcdiarmidVarianceENN P f p ^ (1 / p) := by
      intro k
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top (hm_g k), hp_toReal]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      calc
        ∫⁻ y, ‖g k y‖ₑ ^ p ∂(Measure.pi P)
            = ∫⁻ y, coordGapENN P f k (hybridVec x y (k + 1)) ^ p ∂(Measure.pi P) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hx_nn k, hx_ofR k] with y hy_nn hy_ofR
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy_nn, hy_ofR]
        _ ≤ mcdiarmidVarianceENN P f p := hx_mom k
    have hLp_h : eLpNorm h (ENNReal.ofReal p) (Measure.pi P) ≤
        (n : ℝ≥0∞) * mcdiarmidVarianceENN P f p ^ (1 / p) := by
      calc
        eLpNorm h (ENNReal.ofReal p) (Measure.pi P)
            ≤ eLpNorm (∑ k ∈ Finset.univ, g k) (ENNReal.ofReal p) (Measure.pi P) :=
          eLpNorm_mono_eNorm_ae hm_h hnorm_le
        _ ≤ ∑ k ∈ Finset.univ, eLpNorm (g k) (ENNReal.ofReal p) (Measure.pi P) :=
          eLpNorm_sum_le hp_one_le
        _ ≤ ∑ _k : Fin n, mcdiarmidVarianceENN P f p ^ (1 / p) :=
          Finset.sum_le_sum fun k _ ↦ hg_bound k
        _ = (n : ℝ≥0∞) * mcdiarmidVarianceENN P f p ^ (1 / p) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrpow_h : ∫⁻ y, ENNReal.ofReal (h y ^ p) ∂(Measure.pi P) =
        eLpNorm h (ENNReal.ofReal p) (Measure.pi P) ^ p := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hm_h, hp_toReal]
      simp only [one_div]
      rw [ENNReal.rpow_inv_rpow hp0.ne']
      refine lintegral_congr fun y ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _),
        ENNReal.ofReal_rpow_of_nonneg (le_max_right _ _) hp0.le]
    rw [hrpow_h]
    calc
      eLpNorm h (ENNReal.ofReal p) (Measure.pi P) ^ p
          ≤ ((n : ℝ≥0∞) * mcdiarmidVarianceENN P f p ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hLp_h hp0.le
      _ = (n : ℝ≥0∞) ^ p * (mcdiarmidVarianceENN P f p ^ (1 / p)) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ = (n : ℝ≥0∞) ^ p * mcdiarmidVarianceENN P f p := by
        simp only [one_div]
        rw [ENNReal.rpow_inv_rpow hp0.ne']
      _ = ENNReal.ofReal ((n : ℝ) ^ p * mcdiarmidVariance P f p) := by
        rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) hp0.le,
          ← ENNReal.ofReal_toReal hV.ne,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) p), mcdiarmidVariance_def]
  have hex_M : ∃ M : ℕ, 0 < (Measure.pi P) {y : Fin n → 𝒳 | f y ≤ (M : ℝ)} := by
    by_contra! hzero
    have hunion : (⋃ M : ℕ, {y : Fin n → 𝒳 | f y ≤ (M : ℝ)}) = Set.univ := by
      ext y
      simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
      exact exists_nat_ge (f y)
    have hnull : (Measure.pi P) Set.univ = 0 := by
      rw [← hunion]
      exact measure_iUnion_null fun M ↦ nonpos_iff_eq_zero.mp (hzero M)
    simp at hnull
  obtain ⟨M, hM_pos⟩ := hex_M
  let A : Set (Fin n → 𝒳) := {y | f y ≤ (M : ℝ)}
  have hA_meas : MeasurableSet A := measurableSet_le hf measurable_const
  have hA_ne_top : (Measure.pi P) A ≠ ⊤ := measure_ne_top (Measure.pi P) A
  let ρ : ℝ := ((Measure.pi P) A).toReal
  have hρ_pos : 0 < ρ := ENNReal.toReal_pos hM_pos.ne' hA_ne_top
  have hρ_ofReal : ENNReal.ofReal ρ = (Measure.pi P) A := ENNReal.ofReal_toReal hA_ne_top
  have hV_nonneg : 0 ≤ mcdiarmidVariance P f p := mcdiarmidVariance_nonneg P f p
  refine ⟨(M : ℝ) + (n : ℝ) * (mcdiarmidVariance P f p / ρ) ^ (1 / p), ?_⟩
  filter_upwards [hae_x_bound] with x hx
  have hle_prod : ENNReal.ofReal (max (f x - (M : ℝ)) 0 ^ p * ρ) ≤
      ENNReal.ofReal ((n : ℝ) ^ p * mcdiarmidVariance P f p) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_max_right _ _) p), hρ_ofReal]
    calc
      ENNReal.ofReal (max (f x - (M : ℝ)) 0 ^ p) * (Measure.pi P) A
          = ∫⁻ _ in A, ENNReal.ofReal (max (f x - (M : ℝ)) 0 ^ p) ∂(Measure.pi P) :=
        (setLIntegral_const A _).symm
      _ ≤ ∫⁻ y in A, ENNReal.ofReal (max (f x - f y) 0 ^ p) ∂(Measure.pi P) := by
        refine setLIntegral_mono' hA_meas fun y (hy : f y ≤ (M : ℝ)) ↦ ?_
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _) ?_ hp0.le)
        exact max_le_max_right 0 (sub_le_sub_left hy (f x))
      _ ≤ ∫⁻ y, ENNReal.ofReal (max (f x - f y) 0 ^ p) ∂(Measure.pi P) :=
        setLIntegral_le_lintegral _ _
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ p * mcdiarmidVariance P f p) := hx
  have hreal_prod : max (f x - (M : ℝ)) 0 ^ p * ρ ≤ (n : ℝ) ^ p * mcdiarmidVariance P f p :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)
      hV_nonneg)).mp hle_prod
  have hdiv : max (f x - (M : ℝ)) 0 ^ p ≤
      ((n : ℝ) * (mcdiarmidVariance P f p / ρ) ^ (1 / p)) ^ p := by
    have hdiv_nonneg : 0 ≤ mcdiarmidVariance P f p / ρ := div_nonneg hV_nonneg hρ_pos.le
    rw [Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg hdiv_nonneg _)]
    simp only [one_div]
    rw [Real.rpow_inv_rpow hdiv_nonneg hp0.ne']
    exact ((le_div_iff₀ hρ_pos).mpr hreal_prod).trans_eq
      (mul_div_assoc ((n : ℝ) ^ p) (mcdiarmidVariance P f p) ρ)
  have hrhs_nonneg : 0 ≤ (n : ℝ) * (mcdiarmidVariance P f p / ρ) ^ (1 / p) :=
    mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (div_nonneg hV_nonneg hρ_pos.le) _)
  have hmax : max (f x - (M : ℝ)) 0 ≤ (n : ℝ) * (mcdiarmidVariance P f p / ρ) ^ (1 / p) :=
    (Real.rpow_le_rpow_iff (le_max_right _ _) hrhs_nonneg hp0).mp hdiv
  linarith [le_max_left (f x - (M : ℝ)) 0]

end HybridAndBound

/-! ### $L^p$ Membership, Integrability, and Centered $L^p$ Bound -/

section LpAndMoments

/-- Independent-copy $L^p$ bound: for $p > 1$ and $V < \infty$,
$\|f(X) - f(Y)\|_{L^p(P \otimes P)} \le 2 n V^{1/p}$. -/
theorem eLpNorm_prod_sub_le_of_mcdiarmid
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ k, IsProbabilityMeasure (P k)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hV : mcdiarmidVarianceENN P f p < ⊤) :
    eLpNorm (fun q : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ f q.1 - f q.2) (ENNReal.ofReal p)
        ((Measure.pi P).prod (Measure.pi P)) ≤
      ENNReal.ofReal (2 * (n : ℝ) * mcdiarmidVariance P f p ^ (1 / p)) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hp_one_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  let μ2 : Measure ((Fin n → 𝒳) × (Fin n → 𝒳)) := (Measure.pi P).prod (Measure.pi P)
  let Δ : Fin n → (Fin n → 𝒳) × (Fin n → 𝒳) → ℝ :=
    fun k q ↦ f (hybridVec q.1 q.2 k) - f (hybridVec q.1 q.2 (k + 1))
  let g0 : Fin n → (Fin n → 𝒳) × (Fin n → 𝒳) → ℝ :=
    fun k q ↦ coordGap P f k (hybridVec q.1 q.2 k)
  let g1 : Fin n → (Fin n → 𝒳) × (Fin n → 𝒳) → ℝ :=
    fun k q ↦ coordGap P f k (hybridVec q.1 q.2 (k + 1))
  have hm_Δ : ∀ k : Fin n, AEStronglyMeasurable (Δ k) μ2 := fun k ↦
    ((hf.comp (measurable_hybridVec k)).sub
      (hf.comp (measurable_hybridVec (k + 1)))).aestronglyMeasurable
  have htele : (fun q : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ f q.1 - f q.2) =
      ∑ k ∈ Finset.univ, Δ k := by
    ext q
    simp only [Finset.sum_apply, Δ]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      f (hybridVec q.1 q.2 k) - f (hybridVec q.1 q.2 (k + 1))) n,
      Finset.sum_range_sub' (fun k : ℕ ↦ f (hybridVec q.1 q.2 k)) n,
      hybridVec_zero, hybridVec_self]
  have hΔ_le : ∀ k : Fin n, ∀ᵐ q ∂μ2, ‖Δ k q‖ₑ ≤ ‖(g0 k + g1 k) q‖ₑ := by
    intro k
    filter_upwards [ae_prod_hybridVec_diff_le hf hp1 hV] with q hq
    obtain ⟨_, _, h01, h10⟩ := hq k
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    have habs : |Δ k q| ≤ g0 k q + g1 k q := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact habs.trans (le_abs_self _)
  have hg0_norm : ∀ k : Fin n,
      eLpNorm (g0 k) (ENNReal.ofReal p) μ2 ≤ mcdiarmidVarianceENN P f p ^ (1 / p) := by
    intro k
    change eLpNorm (coordGap P f k ∘ fun q : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ hybridVec q.1 q.2 k)
      (ENNReal.ofReal p) μ2 ≤ mcdiarmidVarianceENN P f p ^ (1 / p)
    rw [eLpNorm_comp_measurePreserving (measurable_coordGap P hf k).aestronglyMeasurable
      (measurePreserving_hybridVec P k)]
    exact eLpNorm_coordGap_le hf hp1 hV k
  have hg1_norm : ∀ k : Fin n,
      eLpNorm (g1 k) (ENNReal.ofReal p) μ2 ≤ mcdiarmidVarianceENN P f p ^ (1 / p) := by
    intro k
    change eLpNorm
      (coordGap P f k ∘ fun q : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ hybridVec q.1 q.2 (k + 1))
      (ENNReal.ofReal p) μ2 ≤ mcdiarmidVarianceENN P f p ^ (1 / p)
    rw [eLpNorm_comp_measurePreserving (measurable_coordGap P hf k).aestronglyMeasurable
      (measurePreserving_hybridVec P (k + 1))]
    exact eLpNorm_coordGap_le hf hp1 hV k
  have hΔ_norm : ∀ k : Fin n,
      eLpNorm (Δ k) (ENNReal.ofReal p) μ2 ≤ 2 * mcdiarmidVarianceENN P f p ^ (1 / p) := by
    intro k
    calc
      eLpNorm (Δ k) (ENNReal.ofReal p) μ2
          ≤ eLpNorm (g0 k + g1 k) (ENNReal.ofReal p) μ2 :=
        eLpNorm_mono_eNorm_ae (hm_Δ k) (hΔ_le k)
      _ ≤ eLpNorm (g0 k) (ENNReal.ofReal p) μ2 + eLpNorm (g1 k) (ENNReal.ofReal p) μ2 :=
        eLpNorm_add_le hp_one_le
      _ ≤ mcdiarmidVarianceENN P f p ^ (1 / p) + mcdiarmidVarianceENN P f p ^ (1 / p) :=
        add_le_add (hg0_norm k) (hg1_norm k)
      _ = 2 * mcdiarmidVarianceENN P f p ^ (1 / p) := (two_mul _).symm
  have hV_nonneg : 0 ≤ mcdiarmidVariance P f p := mcdiarmidVariance_nonneg P f p
  calc
    eLpNorm (fun q : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ f q.1 - f q.2) (ENNReal.ofReal p) μ2
        = eLpNorm (∑ k ∈ Finset.univ, Δ k) (ENNReal.ofReal p) μ2 := by rw [htele]
    _ ≤ ∑ k ∈ Finset.univ, eLpNorm (Δ k) (ENNReal.ofReal p) μ2 :=
      eLpNorm_sum_le hp_one_le
    _ ≤ ∑ _k : Fin n, 2 * mcdiarmidVarianceENN P f p ^ (1 / p) :=
      Finset.sum_le_sum fun k _ ↦ hΔ_norm k
    _ = (n : ℝ≥0∞) * (2 * mcdiarmidVarianceENN P f p ^ (1 / p)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 2 * (n : ℝ≥0∞) * mcdiarmidVarianceENN P f p ^ (1 / p) := by ring
    _ = ENNReal.ofReal (2 * (n : ℝ) * mcdiarmidVariance P f p ^ (1 / p)) := by
      have hV_coe : mcdiarmidVarianceENN P f p ^ (1 / p) =
          ENNReal.ofReal (mcdiarmidVariance P f p ^ (1 / p)) := by
        rw [mcdiarmidVariance_def,
          ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hV.ne]
      rw [hV_coe, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Nat.cast_nonneg n))]

/-- Under $p > 1$ and $V < \infty$, $f$ belongs to $L^p(\mathrm{Measure.pi}\ P)$. -/
theorem memLp_of_mcdiarmidVarianceENN_lt_top
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ k, IsProbabilityMeasure (P k)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hV : mcdiarmidVarianceENN P f p < ⊤) :
    MemLp f (ENNReal.ofReal p) (Measure.pi P) := by
  have hmem_prod : MemLp (fun q : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ f q.1 - f q.2)
      (ENNReal.ofReal p) ((Measure.pi P).prod (Measure.pi P)) :=
    lt_of_le_of_lt (eLpNorm_prod_sub_le_of_mcdiarmid hf hp1 hV) ENNReal.ofReal_lt_top
  have hmem_swap : MemLp (fun q : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ f q.2 - f q.1)
      (ENNReal.ofReal p) ((Measure.pi P).prod (Measure.pi P)) :=
    hmem_prod.comp_measurePreserving (Measure.measurePreserving_swap)
  obtain ⟨y₀, hy₀⟩ := hmem_swap.ae_memLp_prod_right.exists
  have hfun : f = fun x ↦ (f x - f y₀) + f y₀ := by
    ext x
    ring
  rw [hfun]
  exact hy₀.add (memLp_const (f y₀))

/-- Under $p > 1$ and $V < \infty$, $|f|^p$ is integrable under `Measure.pi P`. -/
theorem integrable_rpow_abs_of_mcdiarmidVarianceENN_lt_top
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ k, IsProbabilityMeasure (P k)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hV : mcdiarmidVarianceENN P f p < ⊤) :
    Integrable (fun x ↦ |f x| ^ p) (Measure.pi P) := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1.le
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0] using
    (memLp_of_mcdiarmidVarianceENN_lt_top hf hp1 hV).integrable_norm_rpow'

/-- Under $p > 1$ and $V < \infty$, $f$ is integrable under `Measure.pi P`. -/
theorem integrable_of_mcdiarmidVarianceENN_lt_top
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ k, IsProbabilityMeasure (P k)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hV : mcdiarmidVarianceENN P f p < ⊤) :
    Integrable f (Measure.pi P) :=
  (memLp_of_mcdiarmidVarianceENN_lt_top hf hp1 hV).integrable (ENNReal.one_le_ofReal.mpr hp1.le)

/-- Centered $L^p$ bound: for $p > 1$ and $V < \infty$,
$\|f - \mathbb{E}[f]\|_{L^p(P)} \le 2 n V^{1/p}$. -/
theorem eLpNorm_sub_integral_le_of_mcdiarmid
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] {P : Fin n → Measure 𝒳}
    [∀ k, IsProbabilityMeasure (P k)] {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f)
    {p : ℝ} (hp1 : 1 < p) (hV : mcdiarmidVarianceENN P f p < ⊤) :
    eLpNorm (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) (ENNReal.ofReal p) (Measure.pi P) ≤
      ENNReal.ofReal (2 * (n : ℝ) * mcdiarmidVariance P f p ^ (1 / p)) := by
  have hf_int := integrable_of_mcdiarmidVarianceENN_lt_top hf hp1 hV
  have hp_one_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
  have hpt : ∀ x : Fin n → 𝒳,
      ‖f x - ∫ y, f y ∂(Measure.pi P)‖ₑ ≤
        eLpNorm (fun y ↦ f x - f y) (ENNReal.ofReal p) (Measure.pi P) := by
    intro x
    have hint_sub : Integrable (fun y ↦ f x - f y) (Measure.pi P) :=
      (integrable_const (f x)).sub hf_int
    have heq : f x - ∫ y, f y ∂(Measure.pi P) = ∫ y, (f x - f y) ∂(Measure.pi P) := by
      simp [integral_sub (integrable_const (f x)) hf_int]
    rw [heq]
    calc
      ‖∫ y, (f x - f y) ∂(Measure.pi P)‖ₑ
          ≤ ∫⁻ y, ‖f x - f y‖ₑ ∂(Measure.pi P) := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (fun y ↦ f x - f y) 1 (Measure.pi P) :=
        (eLpNorm_one_eq_lintegral_eNorm hint_sub.aestronglyMeasurable).symm
      _ ≤ eLpNorm (fun y ↦ f x - f y) (ENNReal.ofReal p) (Measure.pi P) :=
        eLpNorm_le_eLpNorm_of_exponent_le hp_one_le
  have hmeas_sub : AEStronglyMeasurable
      (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) (Measure.pi P) :=
    (hf.sub measurable_const).aestronglyMeasurable
  have hmeas_prod : AEStronglyMeasurable
      (fun q : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ f q.1 - f q.2)
      ((Measure.pi P).prod (Measure.pi P)) :=
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).aestronglyMeasurable
  calc
    eLpNorm (fun x ↦ f x - ∫ y, f y ∂(Measure.pi P)) (ENNReal.ofReal p) (Measure.pi P)
        = eLpNorm (fun x ↦ ‖f x - ∫ y, f y ∂(Measure.pi P)‖ₑ) (ENNReal.ofReal p) (Measure.pi P) :=
      (eLpNorm_eNorm _ hmeas_sub).symm
    _ ≤ eLpNorm (fun x ↦ eLpNorm (fun y ↦ f x - f y) (ENNReal.ofReal p) (Measure.pi P))
          (ENNReal.ofReal p) (Measure.pi P) :=
      eLpNorm_mono_eNorm hmeas_sub.eNorm.aestronglyMeasurable fun x ↦
        by simpa only [eNorm_eq_self] using hpt x
    _ = eLpNorm (fun q : (Fin n → 𝒳) × (Fin n → 𝒳) ↦ f q.1 - f q.2) (ENNReal.ofReal p)
          ((Measure.pi P).prod (Measure.pi P)) :=
      (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hmeas_prod).symm
    _ ≤ ENNReal.ofReal (2 * (n : ℝ) * mcdiarmidVariance P f p ^ (1 / p)) :=
      eLpNorm_prod_sub_le_of_mcdiarmid hf hp1 hV

end LpAndMoments

end Papers.arxiv_2610_21103
