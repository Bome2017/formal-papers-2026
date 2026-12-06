module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, John Gómez, Jorge Mateu,
   Ronny Vallejos, "Effective Sample Size for Functional Spatial Data", arXiv:2601.20812 (v1),
   https://arxiv.org/abs/2601.20812. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.CovarianceBilin

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Hilbert Space $L^2([0, 1])$, Scalar ESS, and Covariance Operators

This module formalizes Subsection 2.1 and the first half of Subsection 2.2 of *Effective Sample
Size for Functional Spatial Data*
(`arXiv:2601.20812v1`) by Alfredo Alegría, John Gómez, Jorge Mateu, and Ronny Vallejos:

1. **Canonical Hilbert space $\mathcal{H} = L^2([0, 1])$**:
   equips `[0, 1]` with `unitIntervalMeas` and defines `FunctionalSpace := Lp ℝ 2 unitIntervalMeas`
   as a nontrivial finite-open-positive measure Hilbert space.
2. **Effective Sample Size (ESS) for scalar random fields**:
   defines `scalarCorrMatrix` and Griffith's `scalarESS`, proving `scalarESS = 1` under perfect
   positive correlation (`scalarESS_eq_one_of_all_one`), `scalarESS = n` under uncorrelated
   observations (`scalarESS_eq_card_of_indep`), `1 ≤ scalarESS ≤ n` when $0 \le r \le 1$ and
   $r(\bm{0}) = 1$ (`one_le_scalarESS_and_le_card`), and `n < scalarESS` when net correlation is
   negative with positive total (`card_lt_scalarESS_of_sum_lt`).
3. **Functional random fields, mean functions, and covariance operators**:
   defines `meanFunc`, `crossCovOperator`, and `covOperator`, establishing weak-form and Bochner
   integral characterizations together with adjoint symmetry (`crossCovOperator_adjoint`).

## Main declarations (in `Papers.arxiv_2601_20812`)

- `unitIntervalMeas`, `unitIntervalMeas_def`, `FunctionalSpace`, `instNontrivialFunctionalSpace`.
- `scalarCorrMatrix`, `scalarESS`, `scalarESS_eq_quadForm`, `scalarESS_eq_one_of_all_one`,
  `scalarESS_eq_card_of_indep`, `one_le_scalarESS_and_le_card`, `card_lt_scalarESS_of_sum_lt`.
- `meanFunc`, `inner_meanFunc_eq`, `crossCovOperator`, `covOperator`, `memLp_inner_const`,
  `inner_crossCovOperator_eq`, `crossCovOperator_apply`, `inner_covOperator_eq`,
  `covOperator_apply`, `crossCovOperator_adjoint`.

## Source correspondence (`main.tex`, lines 213–269)

- Subsection 2.1 (, , lines 216–249): `scalarCorrMatrix`,
  `scalarESS`, `scalarESS_eq_quadForm`, `scalarESS_eq_one_of_all_one`,
  `scalarESS_eq_card_of_indep`, `one_le_scalarESS_and_le_card`, `card_lt_scalarESS_of_sum_lt`.
- Subsection 2.2 (lines 254–269): `unitIntervalMeas`, `FunctionalSpace`, `meanFunc`,
  `inner_meanFunc_eq`, `crossCovOperator`, `covOperator`, `inner_crossCovOperator_eq`,
  `crossCovOperator_apply`, `inner_covOperator_eq`, `covOperator_apply`,
  `crossCovOperator_adjoint`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2601_20812

/-! ### Canonical Hilbert space $L^2([0, 1])$ -/

section FunctionalSpace

/-- The canonical Lebesgue subtype measure on the closed unit interval `[0, 1]`. -/
def unitIntervalMeas : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume

/-- Definitional characterization of `unitIntervalMeas`. -/
theorem unitIntervalMeas_def :
    unitIntervalMeas = Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume := by rfl

instance instIsFiniteMeasureUnitIntervalMeas : IsFiniteMeasure unitIntervalMeas :=
  inferInstanceAs
    (IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) volume))

instance instIsOpenPosMeasureUnitIntervalMeas : unitIntervalMeas.IsOpenPosMeasure :=
  isOpenPosMeasure_comap_subtype_Icc zero_lt_one

/-- The canonical real Hilbert space $\mathcal{H} = L^2([0, 1])$. -/
abbrev FunctionalSpace : Type := Lp ℝ 2 unitIntervalMeas

instance instNontrivialFunctionalSpace : Nontrivial FunctionalSpace :=
  instNontrivialLpComapIccZeroOne

/-! ### Section 2.1: Effective Sample Size for scalar random fields -/

/-- Spatial correlation matrix $\mathbf{R} = [r(\bm{s}_i - \bm{s}_j)]_{i,j=1}^n$ for a scalar
correlation function $r : \mathbb{R}^d \to \mathbb{R}$ and spatial locations
$\bm{s}_1, \dots, \bm{s}_n \in \mathbb{R}^d$. -/
def scalarCorrMatrix {d n : ℕ} (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ r (s i - s j)

/-- Definitional characterization of `scalarCorrMatrix`. -/
theorem scalarCorrMatrix_def {d n : ℕ} (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    scalarCorrMatrix r s = Matrix.of fun i j ↦ r (s i - s j) := by rfl

/-- Entrywise evaluation of `scalarCorrMatrix`. -/
@[simp, grind =]
theorem scalarCorrMatrix_apply {d n : ℕ} (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    scalarCorrMatrix r s i j = r (s i - s j) := by rfl

/-- Griffith's variance-inflation effective sample size
$\mathrm{ESS} = n^2 \left( \sum_{i=1}^n \sum_{j=1}^n r(\bm{s}_i - \bm{s}_j) \right)^{-1}$
for a scalar spatial random field. -/
def scalarESS {d n : ℕ} (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, r (s i - s j))⁻¹

/-- Definitional characterization of `scalarESS`. -/
theorem scalarESS_def {d n : ℕ} (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    scalarESS r s = (n : ℝ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, r (s i - s j))⁻¹ := by rfl

/-- Pointwise evaluation of `scalarESS`. -/
theorem scalarESS_apply {d n : ℕ} (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    scalarESS r s = (n : ℝ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, r (s i - s j))⁻¹ := by rfl

/-- Quadratic-form expression
$\mathrm{ESS} = n^2 (\mathbf{1}_n^\top \mathbf{R} \mathbf{1}_n)^{-1}$ for `scalarESS`. -/
theorem scalarESS_eq_quadForm {d n : ℕ} (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : scalarESS r s = (n : ℝ) ^ 2 *
      ((fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ
        (scalarCorrMatrix r s *ᵥ fun _ : Fin n ↦ (1 : ℝ)))⁻¹ := by
  rw [scalarESS_apply]; congr 2
  simp only [dotProduct, Matrix.mulVec, scalarCorrMatrix_apply, one_mul, mul_one]

/-- Under perfect positive correlation $r(\bm{s}_i - \bm{s}_j) = 1$, $\mathrm{ESS} = 1$. -/
theorem scalarESS_eq_one_of_all_one {d n : ℕ} (hn : 0 < n) (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) (h1 : ∀ i j : Fin n, r (s i - s j) = 1) :
    scalarESS r s = 1 := by
  rw [scalarESS_apply, show (∑ i : Fin n, ∑ j : Fin n, r (s i - s j)) = (n : ℝ) ^ 2
    by simp [h1, sq], mul_inv_cancel₀ (by positivity)]

/-- Under uncorrelated observations $r(\bm{s}_i - \bm{s}_j) = \mathbf{1}_{i = j}$,
$\mathrm{ESS} = n$. -/
theorem scalarESS_eq_card_of_indep {d n : ℕ} (hn : 0 < n) (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d))
    (hind : ∀ i j : Fin n, r (s i - s j) = if i = j then 1 else 0) : scalarESS r s = n := by
  rw [scalarESS_apply, show (∑ i : Fin n, ∑ j : Fin n, r (s i - s j)) = (n : ℝ) by simp [hind],
    sq, mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), mul_one]

/-- For nonnegative correlation functions bounded above by $1$ with $r(\bm{0}) = 1$,
$1 \le \mathrm{ESS} \le n$. -/
theorem one_le_scalarESS_and_le_card {d n : ℕ} (hn : 0 < n) (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d)) (hr0 : r 0 = 1)
    (hr_bounds : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ r h ∧ r h ≤ 1) :
    1 ≤ scalarESS r s ∧ scalarESS r s ≤ n := by
  rw [scalarESS_apply]; set S : ℝ := ∑ i : Fin n, ∑ j : Fin n, r (s i - s j)
  have hS_lower : (n : ℝ) ≤ S :=
    (by simp [hr0] : (n : ℝ) = ∑ i : Fin n, r (s i - s i)).trans_le
      (Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun j ↦ r (s i - s j))
        (fun j _ ↦ (hr_bounds _).1) (Finset.mem_univ i))
  have hS_upper : S ≤ (n : ℝ) ^ 2 := (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ (hr_bounds _).2).trans_eq (by simp [sq])
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hS_pos : 0 < S := hn_pos.trans_le hS_lower
  exact ⟨(one_le_div hS_pos).2 hS_upper |>.trans_eq (div_eq_mul_inv _ _),
    (div_le_iff₀ hS_pos).2 (sq (n : ℝ) ▸ mul_le_mul_of_nonneg_left hS_lower hn_pos.le)
      |>.trans_eq' (div_eq_mul_inv _ _)⟩

/-- Under negative spatial correlation reducing the total correlation sum below $n$ (while
remaining positive), Griffith's scalar effective sample size exceeds the nominal sample size:
$\mathrm{ESS} > n$. -/
theorem card_lt_scalarESS_of_sum_lt {d n : ℕ} (hn : 0 < n) (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Fin n → EuclideanSpace ℝ (Fin d))
    (hS_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, r (s i - s j))
    (hS_lt : ∑ i : Fin n, ∑ j : Fin n, r (s i - s j) < n) :
    (n : ℝ) < scalarESS r s := by
  rw [scalarESS_apply, ← div_eq_mul_inv, lt_div_iff₀ hS_pos]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc (n : ℝ) * ∑ i : Fin n, ∑ j : Fin n, r (s i - s j)
      < (n : ℝ) * n := mul_lt_mul_of_pos_left hS_lt hn_pos
    _ = (n : ℝ) ^ 2 := by ring

end FunctionalSpace

/-! ### Section 2.2: Mean functions and covariance operators -/

section CovarianceOperators

/-- Mean function $\mu_{\bm{s}} = \mathbb{E}[\chi_{\bm{s}}] \in \mathcal{H}$ of a functional
random field. -/
def meanFunc {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (s : EuclideanSpace ℝ (Fin d)) :
    FunctionalSpace := ∫ ω, χ s ω ∂P

/-- Definitional characterization of `meanFunc`. -/
theorem meanFunc_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (s : EuclideanSpace ℝ (Fin d)) :
    meanFunc P χ s = ∫ ω, χ s ω ∂P := by rfl

/-- Pointwise evaluation of `meanFunc`. -/
theorem meanFunc_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (s : EuclideanSpace ℝ (Fin d)) :
    meanFunc P χ s = ∫ ω, χ s ω ∂P := by rfl

/-- Weak characterization of the mean function:
$\mathbb{E}[\langle \chi_{\bm{s}}, f \rangle] = \langle \mu_{\bm{s}}, f \rangle$
for all $f \in \mathcal{H}$. -/
theorem inner_meanFunc_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (s : EuclideanSpace ℝ (Fin d))
    (hχ : Integrable (χ s) P) (f : FunctionalSpace) :
    ∫ ω, ⟪χ s ω, f⟫_ℝ ∂P = ⟪meanFunc P χ s, f⟫_ℝ := by
  rw [meanFunc_apply, real_inner_comm f (∫ ω, χ s ω ∂P), ← integral_inner hχ f]
  exact integral_congr_ae (.of_forall fun ω ↦ real_inner_comm f (χ s ω))

/-- Cross-covariance operator $C_{X, Y} : \mathcal{H} \to_L \mathcal{H}$ of two
$\mathcal{H}$-valued random variables $X, Y$, constructed via `covarianceBilin` on the
$L^2$-product Hilbert space `WithLp 2 (FunctionalSpace × FunctionalSpace)`. -/
def crossCovOperator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → FunctionalSpace) : FunctionalSpace →L[ℝ] FunctionalSpace :=
  let _ : MeasurableSpace (WithLp 2 (FunctionalSpace × FunctionalSpace)) :=
    borel (WithLp 2 (FunctionalSpace × FunctionalSpace))
  let _ : BorelSpace (WithLp 2 (FunctionalSpace × FunctionalSpace)) := ⟨rfl⟩
  let e : FunctionalSpace × FunctionalSpace →L[ℝ]
      WithLp 2 (FunctionalSpace × FunctionalSpace) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ FunctionalSpace
      FunctionalSpace).symm.toContinuousLinearMap
  InnerProductSpace.continuousLinearMapOfBilin
    (ContinuousLinearMap.bilinearComp
      (covarianceBilin (P.map (fun ω ↦ WithLp.toLp 2 (X ω, Y ω))))
      (e.comp (ContinuousLinearMap.inl ℝ FunctionalSpace FunctionalSpace))
      (e.comp (ContinuousLinearMap.inr ℝ FunctionalSpace FunctionalSpace)))

/-- Covariance operator $C_{\bm{s}_1, \bm{s}_2} : \mathcal{H} \to_L \mathcal{H}$ of a
functional random field at spatial locations $\bm{s}_1, \bm{s}_2 \in \mathbb{R}^d$. -/
def covOperator {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    FunctionalSpace →L[ℝ] FunctionalSpace := crossCovOperator P (χ s₁) (χ s₂)

/-- Definitional characterization of `covOperator`. -/
theorem covOperator_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace) (s₁ s₂ : EuclideanSpace ℝ (Fin d)) :
    covOperator P χ s₁ s₂ = crossCovOperator P (χ s₁) (χ s₂) := by rfl

private abbrev ProdL2 := WithLp 2 (FunctionalSpace × FunctionalSpace)

/-- Square-integrability of inner-product projections `ω ↦ ⟪Y ω, f⟫_ℝ` whenever
`Y ∈ L²(P; FunctionalSpace)`. -/
theorem memLp_inner_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → FunctionalSpace} (hY : MemLp Y 2 P) (f : FunctionalSpace) :
    MemLp (fun ω ↦ ⟪Y ω, f⟫_ℝ) 2 P :=
  MemLp.of_le_mul (c := ‖f‖) hY.norm
    (continuous_inner.comp_aestronglyMeasurable
      (hY.aestronglyMeasurable.prodMk aestronglyMeasurable_const))
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg (Y ω)), mul_comm]; exact norm_inner_le_norm (Y ω) f)

/-- Inner-product pairing identity for `crossCovOperator`:
$\langle C_{X, Y} f, g \rangle = \mathbb{E}[\langle X - \mathbb{E}[X], f \rangle
\langle Y - \mathbb{E}[Y], g \rangle]$. -/
theorem inner_crossCovOperator_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X Y : Ω → FunctionalSpace) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (f g : FunctionalSpace) : ⟪crossCovOperator P X Y f, g⟫_ℝ =
      ∫ ω, ⟪X ω - ∫ ω', X ω' ∂P, f⟫_ℝ * ⟪Y ω - ∫ ω', Y ω' ∂P, g⟫_ℝ ∂P := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology FunctionalSpace := inferInstance
  let _ : MeasurableSpace ProdL2 := borel ProdL2
  let _ : BorelSpace ProdL2 := ⟨rfl⟩
  let φ : Ω → ProdL2 := fun ω ↦ WithLp.toLp 2 (X ω, Y ω)
  let μ : Measure ProdL2 := P.map φ
  have hφ_meas : AEStronglyMeasurable φ P :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ FunctionalSpace
      FunctionalSpace).symm.continuous.comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk hY.aestronglyMeasurable)
  have hφ_memLp : MemLp φ 2 P := (memLp_two_iff_integrable_sq_norm hφ_meas).2 (by
    simp_rw [WithLp.prod_norm_sq_eq_of_L2]
    exact hX.norm.integrable_sq.add hY.norm.integrable_sq)
  have hid_memLp : MemLp id 2 μ :=
    (memLp_map_measure_iff aestronglyMeasurable_id hφ_meas.aemeasurable).2 hφ_memLp
  have _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map (μ := P) (f := φ)
  let e : FunctionalSpace × FunctionalSpace →L[ℝ] ProdL2 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ FunctionalSpace
      FunctionalSpace).symm.toContinuousLinearMap
  have hmean : (∫ x, id x ∂μ) = WithLp.toLp 2 (∫ ω, X ω ∂P, ∫ ω, Y ω ∂P) := by
    rw [integral_map hφ_meas.aemeasurable aestronglyMeasurable_id]
    have hpair := (hX.integrable one_le_two).prodMk (hY.integrable one_le_two)
    change ∫ ω, e (X ω, Y ω) ∂P = e (∫ ω, X ω ∂P, ∫ ω, Y ω ∂P)
    rw [e.integral_comp_comm hpair]
    exact congrArg e (Prod.ext (fst_integral hpair) (snd_integral hpair))
  let inlL2 := e.comp (ContinuousLinearMap.inl ℝ FunctionalSpace FunctionalSpace)
  let inrL2 := e.comp (ContinuousLinearMap.inr ℝ FunctionalSpace FunctionalSpace)
  rw [crossCovOperator, InnerProductSpace.continuousLinearMapOfBilin_apply,
    ContinuousLinearMap.bilinearComp_apply]
  change covarianceBilin μ (inlL2 f) (inrL2 g) = _
  rw [covarianceBilin_apply hid_memLp, integral_map hφ_meas.aemeasurable
    (by fun_prop : Continuous fun z : ProdL2 ↦
      ⟪inlL2 f, z - μ[id]⟫_ℝ * ⟪inrL2 g, z - μ[id]⟫_ℝ).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_); dsimp only
  rw [show φ ω - ∫ x, id x ∂μ =
      WithLp.toLp 2 (X ω - ∫ ω', X ω' ∂P, Y ω - ∫ ω', Y ω' ∂P) by rw [hmean]; rfl]
  change ⟪WithLp.toLp 2 (f, (0 : FunctionalSpace)),
      WithLp.toLp 2 (X ω - ∫ ω', X ω' ∂P, Y ω - ∫ ω', Y ω' ∂P)⟫_ℝ *
    ⟪WithLp.toLp 2 ((0 : FunctionalSpace), g),
      WithLp.toLp 2 (X ω - ∫ ω', X ω' ∂P, Y ω - ∫ ω', Y ω' ∂P)⟫_ℝ = _
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp [real_inner_comm]

/-- Bochner integral representation of `crossCovOperator`:
$C_{X, Y}(f) = \mathbb{E}[\langle X - \mathbb{E}[X], f \rangle (Y - \mathbb{E}[Y])]$. -/
theorem crossCovOperator_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X Y : Ω → FunctionalSpace) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (f : FunctionalSpace) : crossCovOperator P X Y f =
      ∫ ω, ⟪X ω - ∫ ω', X ω' ∂P, f⟫_ℝ • (Y ω - ∫ ω', Y ω' ∂P) ∂P := by
  let μX : FunctionalSpace := ∫ ω', X ω' ∂P; let μY : FunctionalSpace := ∫ ω', Y ω' ∂P
  have hint : Integrable (fun ω ↦ ⟪X ω - μX, f⟫_ℝ • (Y ω - μY)) P :=
    memLp_one_iff_integrable.1
      ((memLp_inner_const (hX.sub (memLp_const μX)) f).smul (hY.sub (memLp_const μY)))
  refine ext_inner_right ℝ fun g ↦ ?_
  rw [inner_crossCovOperator_eq P X Y hX hY f g,
    real_inner_comm g (∫ ω, ⟪X ω - μX, f⟫_ℝ • (Y ω - μY) ∂P), ← integral_inner hint g]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [μX, μY]; rw [inner_smul_right, real_inner_comm g (Y ω - _), mul_comm]

/-- Inner-product pairing identity for `covOperator`:
$\langle C_{\bm{s}_1, \bm{s}_2} f, g \rangle =
\mathbb{E}[\langle \chi_{\bm{s}_1} - \mu_{\bm{s}_1}, f \rangle
\langle \chi_{\bm{s}_2} - \mu_{\bm{s}_2}, g \rangle]$. -/
theorem inner_covOperator_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P)
    (f g : FunctionalSpace) : ⟪covOperator P χ s₁ s₂ f, g⟫_ℝ =
      ∫ ω, ⟪χ s₁ ω - meanFunc P χ s₁, f⟫_ℝ * ⟪χ s₂ ω - meanFunc P χ s₂, g⟫_ℝ ∂P :=
  inner_crossCovOperator_eq P (χ s₁) (χ s₂) h₁ h₂ f g

/-- Bochner integral representation of `covOperator`:
$C_{\bm{s}_1, \bm{s}_2}(f) =
\mathbb{E}[\langle \chi_{\bm{s}_1} - \mu_{\bm{s}_1}, f \rangle (\chi_{\bm{s}_2} - \mu_{\bm{s}_2})]$.
-/
theorem covOperator_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsFiniteMeasure P] (χ : EuclideanSpace ℝ (Fin d) → Ω → FunctionalSpace)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : MemLp (χ s₁) 2 P) (h₂ : MemLp (χ s₂) 2 P)
    (f : FunctionalSpace) : covOperator P χ s₁ s₂ f =
      ∫ ω, ⟪χ s₁ ω - meanFunc P χ s₁, f⟫_ℝ • (χ s₂ ω - meanFunc P χ s₂) ∂P :=
  crossCovOperator_apply P (χ s₁) (χ s₂) h₁ h₂ f

/-- Adjoint identity for cross-covariance operators:
$(C_{X, Y})^* = C_{Y, X}$. -/
theorem crossCovOperator_adjoint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X Y : Ω → FunctionalSpace) :
    (crossCovOperator P X Y).adjoint = crossCovOperator P Y X := by
  let h2 : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let hsc : SecondCountableTopology FunctionalSpace := inferInstance
  let _ : MeasurableSpace ProdL2 := borel ProdL2
  let _ : BorelSpace ProdL2 := ⟨rfl⟩
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  let e : FunctionalSpace × FunctionalSpace →L[ℝ] ProdL2 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ FunctionalSpace
      FunctionalSpace).symm.toContinuousLinearMap
  let inlL2 := e.comp (ContinuousLinearMap.inl ℝ FunctionalSpace FunctionalSpace)
  let inrL2 := e.comp (ContinuousLinearMap.inr ℝ FunctionalSpace FunctionalSpace)
  rw [real_inner_comm _ f, crossCovOperator, crossCovOperator,
    InnerProductSpace.continuousLinearMapOfBilin_apply,
    InnerProductSpace.continuousLinearMapOfBilin_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.bilinearComp_apply]
  let φ : Ω → ProdL2 := fun ω ↦ WithLp.toLp 2 (X ω, Y ω)
  let ψ : Ω → ProdL2 := fun ω ↦ WithLp.toLp 2 (Y ω, X ω)
  change covarianceBilin (P.map ψ) (inlL2 f) (inrL2 g) =
    covarianceBilin (P.map φ) (inlL2 g) (inrL2 f)
  have hinj := (WithLp.equiv 2 (FunctionalSpace × FunctionalSpace)).injective
  let swapL2 : ProdL2 ≃ₗᵢ[ℝ] ProdL2 :=
    { toFun := fun z ↦ WithLp.toLp 2 ((WithLp.ofLp z).snd, (WithLp.ofLp z).fst)
      invFun := fun z ↦ WithLp.toLp 2 ((WithLp.ofLp z).snd, (WithLp.ofLp z).fst)
      left_inv := fun _ ↦ hinj (Prod.ext rfl rfl)
      right_inv := fun _ ↦ hinj (Prod.ext rfl rfl)
      map_add' := fun _ _ ↦ hinj (Prod.ext rfl rfl)
      map_smul' := fun _ _ ↦ hinj (Prod.ext rfl rfl)
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2, add_comm]; rfl }
  let swapCLM : ProdL2 →L[ℝ] ProdL2 := swapL2
  by_cases hφ : AEMeasurable φ P
  · have hadj : swapCLM.adjoint = swapCLM :=
      ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦ by
        simp [swapCLM, swapL2, WithLp.prod_inner_apply, add_comm]).symm
    have hψ : AEMeasurable ψ P := swapCLM.continuous.measurable.comp_aemeasurable hφ
    have hmap_eq : P.map ψ = (P.map φ).map swapCLM := by
      ext s hs; rw [Measure.map_apply swapCLM.continuous.measurable hs,
        Measure.map_apply_of_aemeasurable hφ (swapCLM.continuous.measurable hs),
        Measure.map_apply_of_aemeasurable hψ hs]; rfl
    rw [hmap_eq]
    by_cases hid : MemLp id 2 (P.map φ)
    · have _ := Measure.isFiniteMeasure_map (μ := P) (f := φ)
      rw [covarianceBilin_map hid swapCLM, hadj,
        show swapCLM (inlL2 f) = inrL2 f from hinj (Prod.ext rfl rfl),
        show swapCLM (inrL2 g) = inlL2 g from hinj (Prod.ext rfl rfl), covarianceBilin_comm]
    · have hid' : ¬ MemLp id 2 ((P.map φ).map swapCLM) := fun hmem ↦ by
        have hback : MemLp (⇑swapL2.symm ∘ id ∘ ⇑swapCLM) 2 (P.map φ) :=
          (swapL2.symm : ProdL2 →L[ℝ] ProdL2).comp_memLp'
            ((memLp_map_measure_iff aestronglyMeasurable_id
              swapCLM.continuous.measurable.aemeasurable).1 hmem)
        rw [show (⇑swapL2.symm ∘ id ∘ ⇑swapCLM) = id from funext fun z ↦ swapL2.left_inv z]
          at hback
        exact hid hback
      rw [covarianceBilin_of_not_memLp hid, covarianceBilin_of_not_memLp hid']; simp
  · have hψ : ¬ AEMeasurable ψ P := fun h ↦
      hφ (swapL2.symm.continuous.measurable.comp_aemeasurable h)
    have hdirac : ∀ z : ProdL2, covarianceBilin (Measure.dirac z) = 0 := fun z ↦ by
      have hmem : MemLp id 2 (Measure.dirac z) :=
        (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 (integrable_dirac (by simp))
      ext u v; rw [covarianceBilin_apply hmem, integral_dirac, integral_dirac, id_eq, sub_self,
        inner_zero_right, zero_mul]; simp
    obtain rfl | hP := eq_or_ne P 0
    · simp
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hφ hP,
        Measure.map_of_not_aemeasurable_of_ne_zero hψ hP]
      simp only [hdirac, zero_apply]

end CovarianceOperators

end Papers.arxiv_2601_20812
