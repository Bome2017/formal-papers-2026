module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Ali Mengütürk, "From Triangular
   Array Progression to Near-Log-Concave State Transitions", arXiv:2608.03956,
   https://arxiv.org/abs/2608.03956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2608_03956.EntropyAndStochastic
public import Papers.arxiv_2608_03956.NearLogConcavity

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Log-Concave Random Variables, Infinite Product Measures, Moments, and Limiting Dynamics

This module formalizes Sections 3–4 (lines 583–886) of Levent Ali Mengütürk's preprint *From
Triangular Array Progression to Near-Log-Concave State Transitions* (`arXiv:2608.03956`), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsNearLogConcaveRV`, `triPMF`, `triMeasure`, `triMeasure_isProbabilityMeasure`,
  `triRV_isLogConcave_of_le_four`, `triRV_isNearLogConcave_one`: near-log-concave random variables
  of degree $r$ on ordered finite real supports $\mathbf{D}$, canonical probability measures
  $\mu^{(n)}$ induced by $\mathcal{T}^{(1)}_{n,*}$, log-concavity for $n \in \{2, 3, 4\}$, and
  near-log-concavity of degree $1$ for $n \ge 5$.
* `triSubtypePMF`, `muStar`, `muStar_isProbabilityMeasure`, `muStar_map_eval`,
  `muStar_iIndepFun`: infinite product probability space $(\mathbf{D}^*, \mathcal{E}^*, \mu^*)$
  and mutual independence of the coordinate projections $Y^{(n)}$.
* `triMoment`, `triVariance`, `shiftedTriMoment`, `shiftedTriVariance`, `triMoment_one_eq`,
  `triMoment_two_eq`, `triVariance_eq`, `shiftedTriVariance_eq`, `tendsto_triVariance`,
  `tendsto_shiftedTriVariance`: exact first and second moments, variance formula, and convergence
  of variance to $59/16$ for $X^{(n)}$ on $\{1, \dots, n + 1\}$ and shifted $X^{(n,q)}$ on
  $\{q, \dots, n + q\}$.
* `shiftedProb`, `limitFamilyProb`, `hasSum_limitFamilyProb`, `limitProb`, `limitPMF`,
  `hasSum_limitProb_one`, `hasSum_limitProb_two`, `limitVariance_eq`,
  `tendsto_shifted_expectation`, `tendsto_shifted_of_bounded`, `tendsto_shannonEntropy`: shifted
  variables $Z^{(n)} = n - X^{(n)}$, limiting probability mass function $f(z) = (5 + 3z)/2^{z+4}$,
  general family $(a + bz)/2^{z+c}$, convergence in distribution and of moments, and convergence of
  Shannon entropy $\mathcal{S}^{(1,n)}$.

## Source correspondence

Source file: `Triangular_Array_Progression.tex` (Sections 3–4):

* `\label{nearlogconcaverandomvariable}`: `IsNearLogConcaveRV`, `isNearLogConcaveRV_def`,
  `isNearLogConcaveRV_zero_iff`, `isNearLogConcaveRV_mono`.
* `\label{nearlogconcaverandomvariableprop}`, `\label{probmeasure}`: `triPMF`, `triMeasure`,
  `triMeasure_isProbabilityMeasure`, `triMeasure_singleton`, `triRV_isLogConcave_of_le_four`,
  `triRV_isNearLogConcave_one`, `triMeasure_isLogConcave_of_le_four`,
  `triMeasure_isNearLogConcave_one`.
* Infinite product space remark (lines 625–636): `triSubtypePMF`, `muStar`,
  `muStar_isProbabilityMeasure`, `muStar_map_eval`, `muStar_iIndepFun`.
* `\label{momentforspecific}`, `\label{reducedprobexp}`, `\label{firstmomentcalc}`,
  `\label{secondmomentcalc}`, `\label{variancestatic}`, Remark (lines 809–815): `triMoment`,
  `triVariance`, `shiftedTriMoment`, `shiftedTriVariance`, `triMoment_one_eq`,
  `triMoment_two_eq`, `triVariance_eq`, `shiftedTriVariance_eq`, `tendsto_triVariance`,
  `tendsto_shiftedTriVariance`.
* `\label{reducedprobexpshifted}`, `\label{keylimitmassfunction}`,
  `\label{keylimitmassfunctionsumidentity}`, `\label{limitrandomvariable}`, entropy limit
  (line 867), Remark (lines 871–885): `shiftedProb`, `limitFamilyProb`, `hasSum_limitFamilyProb`,
  `limitProb`, `limitPMF`, `hasSum_limitProb_one`, `hasSum_limitProb_two`, `limitVariance_eq`,
  `tendsto_shifted_expectation`, `tendsto_shifted_of_bounded`, `tendsto_shannonEntropy`.

## Formalization notes

* In Definition 2.24 (line 594 of `Triangular_Array_Progression.tex`, `arXiv:2608.03956v6`), the
  interior index set is printed as $\mathcal{I}_{|\mathbf{D}|} = \{2, \dots, |\mathbf{D}|\}$
  rather than $\{2, \dots, |\mathbf{D}| - 1\}$ (which is stated in Proposition 2.25 right below,
  line 612); at $j = |\mathbf{D}|$, $d_{j+1}$ is undefined and $|\mathcal{I}_{|\mathbf{D}|}|$ would
  be $|\mathbf{D}| - 1$ rather than $|\mathbf{D}| - 2$.
-/

@[expose] public section

namespace Papers.arxiv_2608_03956

open MeasureTheory Filter Topology

/-! ### 1. Near-Log-Concave Random Variables and Induced Measures -/

section NearLogConcaveRV

/-- A random variable $X : \Omega \to \mathbb{R}$ on a measure space
$(\Omega, \mathcal{F}, \mathbb{P})$ supported on a finite set
$\mathbf{D} \subset \mathbb{R}$ with $|\mathbf{D}| = n + 1 \ge 3$ is *near-log-concave of
degree $r$* if $k \mapsto \mathbb{P}(X = d_{k+1})$ along the sorted enumeration
$d_1 < \dots < d_{n+1}$ of $\mathbf{D}$ is near-log-concave of degree $r$. -/
noncomputable def IsNearLogConcaveRV {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (X : Ω → ℝ) (D : Finset ℝ) {n : ℕ} (hcard : D.card = n + 1) (r : ℕ) : Prop :=
  IsNearLogConcaveFin (fun k : Fin (n + 1) ↦ ℙ.real {ω | X ω = D.orderEmbOfFin hcard k}) r

/-- Definitional equation for `IsNearLogConcaveRV`. -/
lemma isNearLogConcaveRV_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (X : Ω → ℝ) (D : Finset ℝ) {n : ℕ} (hcard : D.card = n + 1) (r : ℕ) :
    IsNearLogConcaveRV ℙ X D hcard r ↔
      IsNearLogConcaveFin (fun k : Fin (n + 1) ↦ ℙ.real {ω | X ω = D.orderEmbOfFin hcard k}) r :=
  Iff.rfl

/-- Near-log-concavity of degree `0` for a random variable is equivalent to log-concavity of its
ordered probability mass function for `2 ≤ n` (`3 ≤ D.card`). -/
theorem isNearLogConcaveRV_zero_iff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (X : Ω → ℝ) (D : Finset ℝ) {n : ℕ} (hcard : D.card = n + 1) (hn : 2 ≤ n) :
    IsNearLogConcaveRV ℙ X D hcard 0 ↔
      IsLogConcaveFin (fun k : Fin (n + 1) ↦ ℙ.real {ω | X ω = D.orderEmbOfFin hcard k}) :=
  isNearLogConcaveFin_zero_iff hn

/-- Monotonicity of `IsNearLogConcaveRV` in the degree `r`. -/
theorem isNearLogConcaveRV_mono {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (X : Ω → ℝ) (D : Finset ℝ) {n r₁ r₂ : ℕ} (hcard : D.card = n + 1)
    (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ n - 2) (h : IsNearLogConcaveRV ℙ X D hcard r₁) :
    IsNearLogConcaveRV ℙ X D hcard r₂ :=
  isNearLogConcaveFin_mono h h12 hr₂

/-- The finite probability mass function on `Fin (n + 1)` given by row $n$ of
$\mathcal{T}^{(1)}$. -/
noncomputable def triPMF (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun k : Fin (n + 1) ↦ ENNReal.ofReal (probTriArray n (k.1 + 1))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (probTriArray_pos (by omega) (by omega)).le)]
    have hsum : ∑ k : Fin (n + 1), probTriArray n (k.1 + 1) = 1 := by
      rw [← probTriArray_sum_eq_one n]
      refine Finset.sum_bij (fun (k : Fin (n + 1)) _ ↦ k.1 + 1)
        (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a _ b _ h ↦ Fin.ext (by omega))
        (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Icc] at hj; omega⟩, Finset.mem_univ _,
          by rw [Finset.mem_Icc] at hj; dsimp only; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsum, ENNReal.ofReal_one])

/-- Evaluation of `triPMF n` at `k : Fin (n + 1)`. -/
@[simp]
lemma triPMF_apply (n : ℕ) (k : Fin (n + 1)) :
    triPMF n k = ENNReal.ofReal (probTriArray n (k.1 + 1)) := by
  simp [triPMF]

/-- Pushforward probability measure $\mu^{(n)}$ on $\mathbb{R}$ supported on an ordered finite
set $\mathbf{D}^{(n)} \subset \mathbb{R}$ of cardinality $n + 1$ with weights
$\mathcal{T}^{(1)}_{n,j}$. -/
noncomputable def triMeasure (n : ℕ) (D : Finset ℝ) (hcard : D.card = n + 1) : Measure ℝ :=
  (triPMF n).toMeasure.map (D.orderEmbOfFin hcard)

/-- `triMeasure n D hcard` is a probability measure. -/
instance triMeasure_isProbabilityMeasure (n : ℕ) (D : Finset ℝ) (hcard : D.card = n + 1) :
    IsProbabilityMeasure (triMeasure n D hcard) := by
  dsimp [triMeasure]
  infer_instance

/-- Singleton mass of `triMeasure n D hcard` at the `k`-th sorted element $d^{(n)}_{k+1}$. -/
theorem triMeasure_singleton (n : ℕ) (D : Finset ℝ) (hcard : D.card = n + 1) (k : Fin (n + 1)) :
    (triMeasure n D hcard).real {D.orderEmbOfFin hcard k} = probTriArray n (k.1 + 1) := by
  rw [triMeasure, measureReal_def,
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hpre : (D.orderEmbOfFin hcard) ⁻¹' {D.orderEmbOfFin hcard k} = {k} := by
    ext x
    simp [(D.orderEmbOfFin hcard).injective.eq_iff]
  rw [hpre, PMF.toMeasure_apply_singleton (triPMF n) k (measurableSet_singleton k), triPMF_apply,
    ENNReal.toReal_ofReal (probTriArray_pos (by omega) (by omega)).le]

/-- Proposition `\ref{nearlogconcaverandomvariableprop}` (Part 1): for $n \in \{2, 3, 4\}$, any
random variable $X^{(n)}$ with $\mathbb{P}(X^{(n)} = d^{(n)}_j) = \mathcal{T}^{(1)}_{n,j}$ is
near-log-concave of degree `0` (i.e., log-concave on $\mathcal{I}_{|\mathbf{D}^{(n)}|}$). -/
theorem triRV_isLogConcave_of_le_four {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (X : Ω → ℝ) (D : Finset ℝ) {n : ℕ} (hcard : D.card = n + 1) (hn2 : 2 ≤ n) (hn4 : n ≤ 4)
    (hpmf : ∀ k : Fin (n + 1), ℙ.real {ω | X ω = D.orderEmbOfFin hcard k} =
      probTriArray n (k.1 + 1)) :
    IsNearLogConcaveRV ℙ X D hcard 0 := by
  rw [isNearLogConcaveRV_zero_iff ℙ X D hcard hn2, isLogConcaveFin_iff]
  intro k hk
  rw [hpmf, hpmf, hpmf]
  have hlc := (isLogConcaveFin_iff).mp (triRowReal_isLogConcaveFin_of_le_four hn2 hn4) k hk
  simp only [triRowReal_apply, probTriArray_eq_div_two_pow] at hlc ⊢
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hlc (inv_nonneg.mpr hpos.le)
  have h1 : (triArray n (k + 1) : ℝ) / (2 : ℝ) ^ n *
      ((triArray n (k + 1 + 1 + 1) : ℝ) / (2 : ℝ) ^ n) =
      (triArray n (k + 1) : ℝ) * (triArray n (k + 1 + 1 + 1) : ℝ) * (((2 : ℝ) ^ n) ^ 2)⁻¹ := by
    ring
  have h2 : ((triArray n (k + 1 + 1) : ℝ) / (2 : ℝ) ^ n) ^ 2 =
      (triArray n (k + 1 + 1) : ℝ) ^ 2 * (((2 : ℝ) ^ n) ^ 2)⁻¹ := by
    ring
  rw [h1, h2]
  exact hmul

/-- Proposition `\ref{nearlogconcaverandomvariableprop}` (Part 2): for every $n \ge 5$, any
random variable $X^{(n)}$ with $\mathbb{P}(X^{(n)} = d^{(n)}_j) = \mathcal{T}^{(1)}_{n,j}$ is
near-log-concave of degree `1` with witness
$\mathcal{I}_{|\mathbf{D}^{(n)}|} \setminus \{4\}$. -/
theorem triRV_isNearLogConcave_one {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (X : Ω → ℝ) (D : Finset ℝ) {n : ℕ} (hcard : D.card = n + 1) (hn : 5 ≤ n)
    (hpmf : ∀ k : Fin (n + 1), ℙ.real {ω | X ω = D.orderEmbOfFin hcard k} =
      probTriArray n (k.1 + 1)) :
    IsNearLogConcaveRV ℙ X D hcard 1 := by
  have hsc := scaledTriRow_isNearLogConcaveFin_one zero_lt_one hn
  rw [isNearLogConcaveRV_def]
  convert hsc using 1
  ext k
  rw [hpmf, scaledTriRow_apply, probTriArray_def]

/-- Remark `\ref{probmeasure}`: the canonical pushforward measure $\mu^{(n)}$ makes the identity
random variable on $(\mathbb{R}, \mu^{(n)})$ log-concave for $n \in \{2, 3, 4\}$. -/
theorem triMeasure_isLogConcave_of_le_four (D : Finset ℝ) {n : ℕ} (hcard : D.card = n + 1)
    (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    IsNearLogConcaveRV (triMeasure n D hcard) id D hcard 0 :=
  triRV_isLogConcave_of_le_four _ id D hcard hn2 hn4 (triMeasure_singleton n D hcard)

/-- Remark `\ref{probmeasure}`: the canonical pushforward measure $\mu^{(n)}$ makes the identity
random variable on $(\mathbb{R}, \mu^{(n)})$ near-log-concave of degree `1` for every $n \ge 5$. -/
theorem triMeasure_isNearLogConcave_one (D : Finset ℝ) {n : ℕ} (hcard : D.card = n + 1)
    (hn : 5 ≤ n) :
    IsNearLogConcaveRV (triMeasure n D hcard) id D hcard 1 :=
  triRV_isNearLogConcave_one _ id D hcard hn (triMeasure_singleton n D hcard)

end NearLogConcaveRV

/-! ### 2. Infinite Product Space (D*, E*, mu*) and Mutual Independence -/

section InfiniteProductSpace

/-- The probability mass function on the finite subtype `↥D` (equipped with the discrete
$\sigma$-algebra $\mathcal{P}(\mathbf{D}^{(n)})$) assigning weight $\mathcal{T}^{(1)}_{m+2, k+1}$
to the `k`-th sorted element of `D`. -/
noncomputable def triSubtypePMF (m : ℕ) (D : Finset ℝ) (hcard : D.card = m + 3) : PMF ↥D :=
  (triPMF (m + 2)).map (fun k : Fin (m + 3) ↦
    (⟨D.orderEmbOfFin hcard k, D.orderEmbOfFin_mem hcard k⟩ : ↥D))

/-- The infinite product probability measure $\mu^* = \bigotimes_{n=2}^{\infty} \mu^{(n)}$ on
$\mathbf{D}^* = \prod_{n=2}^{\infty} \mathbf{D}^{(n)}$ (indexed by `m = n - 2 : ℕ`). -/
noncomputable def muStar (D : ℕ → Finset ℝ) (hcard : ∀ k, (D k).card = k + 3) :
    Measure (∀ k : ℕ, ↥(D k)) :=
  Measure.infinitePi (fun k ↦ (triSubtypePMF k (D k) (hcard k)).toMeasure)

/-- `muStar D hcard` is a probability measure on $\mathbf{D}^*$. -/
instance muStar_isProbabilityMeasure (D : ℕ → Finset ℝ) (hcard : ∀ k, (D k).card = k + 3) :
    IsProbabilityMeasure (muStar D hcard) := by
  dsimp [muStar]
  infer_instance

/-- The `m`-th coordinate projection $Y^{(m+2)} : \mathbf{D}^* \to \mathbf{D}^{(m+2)}$ pushes
$\mu^*$ forward to $\mu^{(m+2)}$. -/
theorem muStar_map_eval (D : ℕ → Finset ℝ) (hcard : ∀ k, (D k).card = k + 3) (m : ℕ) :
    (muStar D hcard).map (fun ω : ∀ k : ℕ, ↥(D k) ↦ ω m) =
      (triSubtypePMF m (D m) (hcard m)).toMeasure :=
  Measure.infinitePi_map_eval (μ := fun k ↦ (triSubtypePMF k (D k) (hcard k)).toMeasure) m

/-- The coordinate projections $Y^{(n)}(\omega^*) = \omega^*_n$ ($n = m + 2 \ge 2$) are mutually
independent under $\mu^*$. -/
theorem muStar_iIndepFun (D : ℕ → Finset ℝ) (hcard : ∀ k, (D k).card = k + 3) :
    ProbabilityTheory.iIndepFun (fun m (ω : ∀ k : ℕ, ↥(D k)) ↦ ω m) (muStar D hcard) :=
  ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)

end InfiniteProductSpace

/-! ### 3. Moments and Convergent Variance of X^(n) and Shifted X^(n,q) -/

section MomentsAndVariance

/-- The $m$-th moment $\langle \mathbf{M} \rangle_{\mathbf{D}^{(n,*)}}^{(m)}$ of $X^{(n)}$ on
$\mathbf{D}^{(n,*)} = \{1, \dots, n + 1\}$ (`Eq. \ref{momentforspecific}`). -/
noncomputable def triMoment (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (n + 1), (j : ℝ) ^ m * probTriArray n j

/-- The variance $\mathrm{Var}[X^{(n)}] = \mathbb{E}[(X^{(n)})^2] - \mathbb{E}[X^{(n)}]^2$. -/
noncomputable def triVariance (n : ℕ) : ℝ :=
  triMoment n 2 - (triMoment n 1) ^ 2

/-- The $m$-th moment of the shifted random variable $X^{(n,q)}$ supported on
$\mathbf{D}^{(n,q)} = \{q, \dots, n + q\}$ (`Remark lines 809–815`). -/
noncomputable def shiftedTriMoment (n q m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (n + 1), ((j + q - 1 : ℕ) : ℝ) ^ m * probTriArray n j

/-- The variance $\mathrm{Var}[X^{(n,q)}]$ of the shifted random variable $X^{(n,q)}$. -/
noncomputable def shiftedTriVariance (n q : ℕ) : ℝ :=
  shiftedTriMoment n q 2 - (shiftedTriMoment n q 1) ^ 2

private lemma sum_Icc_four_to_n_diff {n : ℕ} (hn : 4 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 4 n, f j * (triArray (n + 1) j : ℝ) =
      (∑ j ∈ Finset.Icc 4 n, f j * (triArray n j : ℝ)) +
        3 * ∑ j ∈ Finset.Icc 4 n, f j * (2 : ℝ) ^ (j - 4) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hstep := triArray_step_col (n := n + 1) (by omega : 1 ≤ j) (by omega : j ≤ n + 1 - 1)
  rw [Nat.add_sub_cancel, colStep_eq_three_mul_pow hj.1] at hstep
  rw [hstep]
  push_cast
  ring

private lemma unscaledMoment_diff {n : ℕ} (hn : 4 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 (n + 2), f j * (triArray (n + 1) j : ℝ) =
      (∑ j ∈ Finset.Icc 1 (n + 1), f j * (triArray n j : ℝ)) +
        f 2 + 2 * f 3 + 3 * (∑ j ∈ Finset.Icc 4 n, f j * (2 : ℝ) ^ (j - 4)) +
        f (n + 1) * (5 * (2 : ℝ) ^ (n - 3) - 1) + f (n + 2) := by
  have split1 : ∑ j ∈ Finset.Icc 1 (n + 2), f j * (triArray (n + 1) j : ℝ) =
      f 1 * (triArray (n + 1) 1 : ℝ) + f 2 * (triArray (n + 1) 2 : ℝ) +
      f 3 * (triArray (n + 1) 3 : ℝ) +
      (∑ j ∈ Finset.Icc 4 n, f j * (triArray (n + 1) j : ℝ)) +
      f (n + 1) * (triArray (n + 1) (n + 1) : ℝ) +
      f (n + 2) * (triArray (n + 1) (n + 2) : ℝ) := by
    have h1 : Finset.Icc 1 (n + 2) = insert 1 (insert 2 (insert 3
        (insert (n + 1) (insert (n + 2) (Finset.Icc 4 n))))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have split0 : ∑ j ∈ Finset.Icc 1 (n + 1), f j * (triArray n j : ℝ) =
      f 1 * (triArray n 1 : ℝ) + f 2 * (triArray n 2 : ℝ) +
      f 3 * (triArray n 3 : ℝ) +
      (∑ j ∈ Finset.Icc 4 n, f j * (triArray n j : ℝ)) +
      f (n + 1) * (triArray n (n + 1) : ℝ) := by
    have h0 : Finset.Icc 1 (n + 1) = insert 1 (insert 2 (insert 3
        (insert (n + 1) (Finset.Icc 4 n)))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h0, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  rw [split1, split0, sum_Icc_four_to_n_diff hn f]
  have hc1a : (triArray (n + 1) 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one (n + 1)
  have hc1b : (triArray n 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one n
  have hc2a : (triArray (n + 1) 2 : ℝ) = (n : ℝ) + 1 := by
    exact_mod_cast triArray_col_two (by omega : 1 ≤ n + 1)
  have hc2b : (triArray n 2 : ℝ) = (n : ℝ) := by
    exact_mod_cast triArray_col_two (by omega : 1 ≤ n)
  have hc3a : (triArray (n + 1) 3 : ℝ) = 2 * (n : ℝ) - 1 := by
    have h := triArray_col_three (by omega : 2 ≤ n + 1)
    have h' : (triArray (n + 1) 3 : ℝ) = ((2 * (n + 1) - 3 : ℕ) : ℝ) := by exact_mod_cast h
    rw [h', Nat.cast_sub (by omega)]
    push_cast
    ring
  have hc3b : (triArray n 3 : ℝ) = 2 * (n : ℝ) - 3 := by
    have h := triArray_col_three (by omega : 2 ≤ n)
    have h' : (triArray n 3 : ℝ) = ((2 * n - 3 : ℕ) : ℝ) := by exact_mod_cast h
    rw [h', Nat.cast_sub (by omega)]
    push_cast
    ring
  have hdiag : (triArray (n + 1) (n + 1) : ℝ) = 5 * (2 : ℝ) ^ (n - 3) := by
    have h := triArray_diag_eq_five_mul_pow (by omega : 4 ≤ n + 1)
    have hsub : n + 1 - 4 = n - 3 := by omega
    rw [hsub] at h
    exact_mod_cast h
  have hsup1 : (triArray (n + 1) (n + 2) : ℝ) = 1 := by
    exact_mod_cast triArray_superdiag (n + 1)
  have hsup0 : (triArray n (n + 1) : ℝ) = 1 := by
    exact_mod_cast triArray_superdiag n
  rw [hc1a, hc1b, hc2a, hc2b, hc3a, hc3b, hdiag, hsup1, hsup0]
  ring

private lemma sum_Icc_four_to_n_mul_pow {n : ℕ} (hn : 4 ≤ n) :
    ∑ j ∈ Finset.Icc 4 n, (j : ℝ) * (2 : ℝ) ^ (j - 4) =
      ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 3) - 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ m hm ih =>
    have hsplit : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    have hsub1 : m + 1 - 4 = m - 3 := by omega
    have hsub2 : m + 1 - 3 = m - 3 + 1 := by omega
    rw [hsub1, hsub2, pow_succ]
    push_cast
    ring

private lemma sum_Icc_four_to_n_sq_pow {n : ℕ} (hn : 4 ≤ n) :
    ∑ j ∈ Finset.Icc 4 n, (j : ℝ) ^ 2 * (2 : ℝ) ^ (j - 4) =
      ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 3) * (2 : ℝ) ^ (n - 3) - 6 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ m hm ih =>
    have hsplit : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    have hsub1 : m + 1 - 4 = m - 3 := by omega
    have hsub2 : m + 1 - 3 = m - 3 + 1 := by omega
    rw [hsub1, hsub2, pow_succ]
    push_cast
    ring

private lemma rewrite_moment_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 (n + 1), f j * probTriArray n j) =
      (∑ j ∈ Finset.Icc 1 (n + 1), f j * (triArray n j : ℝ)) / (2 : ℝ) ^ n := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [probTriArray_eq_div_two_pow]
  ring

/-- Exact closed form for the first moment $\langle \mathbf{M} \rangle_{\mathbf{D}^{(n,*)}}^{(1)}$
for every $n \ge 2$ (Equation (40)). -/
theorem triMoment_one_eq {n : ℕ} (hn : 2 ≤ n) :
    triMoment n 1 = (n : ℝ) - 7 / 4 + (3 * (n : ℝ) + 1) / (2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    simp only [Nat.add_zero, triMoment, pow_one, probTriArray_eq_div_two_pow]
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : (triArray 2 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one 2
    have h2 : (triArray 2 2 : ℝ) = 2 := by exact_mod_cast triArray_two_two
    have h3 : (triArray 2 3 : ℝ) = 1 := by exact_mod_cast triArray_superdiag 2
    rw [h1, h2, h3]
    norm_num
  | succ k ih =>
    rcases k with _ | _ | k
    · simp only [Nat.zero_add, triMoment, pow_one, probTriArray_eq_div_two_pow]
      rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h1 : (triArray 3 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one 3
      have h2 : (triArray 3 2 : ℝ) = 3 := by exact_mod_cast triArray_col_two (by decide)
      have h3 : (triArray 3 3 : ℝ) = 3 := by exact_mod_cast triArray_three_three
      have h4 : (triArray 3 4 : ℝ) = 1 := by exact_mod_cast triArray_superdiag 3
      rw [h1, h2, h3, h4]
      norm_num
    · simp only [triMoment, pow_one, probTriArray_eq_div_two_pow]
      rw [show Finset.Icc 1 (2 + 2 + 1) = {1, 2, 3, 4, 5} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have h1 : (triArray 4 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one 4
      have h2 : (triArray 4 2 : ℝ) = 4 := by exact_mod_cast triArray_col_two (by decide)
      have h3 : (triArray 4 3 : ℝ) = 5 := by exact_mod_cast triArray_col_three (by decide)
      have h4 : (triArray 4 4 : ℝ) = 5 := by exact_mod_cast triArray_diag_eq_five_mul_pow le_rfl
      have h5 : (triArray 4 5 : ℝ) = 1 := by exact_mod_cast triArray_superdiag 4
      rw [h1, h2, h3, h4, h5]
      norm_num
    · set m := 2 + (k + 2)
      have hm4 : 4 ≤ m := by omega
      have hunscaled : ∑ j ∈ Finset.Icc 1 (m + 1), (j : ℝ) * (triArray m j : ℝ) =
          triMoment m 1 * (2 : ℝ) ^ m := by
        simp only [triMoment, pow_one]
        rw [rewrite_moment_sum]
        field_simp
      have hidx : 2 + (k + 2 + 1) = m + 1 := by omega
      rw [hidx]
      simp only [triMoment, pow_one]
      rw [show m + 1 + 1 = m + 2 by rfl,
        rewrite_moment_sum (m + 1) (fun j : ℕ ↦ (j : ℝ)),
        unscaledMoment_diff hm4 (fun j : ℕ ↦ (j : ℝ)),
        sum_Icc_four_to_n_mul_pow hm4, hunscaled, ih (Nat.le_add_right 2 (k + 2))]
      have hexp : m - 3 + 4 = m + 1 := by omega
      have hexp' : m - 3 + 3 = m := by omega
      have hpow_shift : (2 : ℝ) ^ (m - 3) * 16 = (2 : ℝ) ^ (m + 1) := by
        calc (2 : ℝ) ^ (m - 3) * 16 = (2 : ℝ) ^ (m - 3) * (2 : ℝ) ^ 4 := by norm_num
          _ = (2 : ℝ) ^ (m - 3 + 4) := (pow_add 2 _ 4).symm
          _ = (2 : ℝ) ^ (m + 1) := by rw [hexp]
      have hpow_m : (2 : ℝ) ^ (m - 3) * 8 = (2 : ℝ) ^ m := by
        calc (2 : ℝ) ^ (m - 3) * 8 = (2 : ℝ) ^ (m - 3) * (2 : ℝ) ^ 3 := by norm_num
          _ = (2 : ℝ) ^ (m - 3 + 3) := (pow_add 2 _ 3).symm
          _ = (2 : ℝ) ^ m := by rw [hexp']
      push_cast
      rw [← hpow_shift, ← hpow_m]
      field_simp
      ring

/-- Exact closed form for the second moment $\langle \mathbf{M} \rangle_{\mathbf{D}^{(n,*)}}^{(2)}$
for every $n \ge 2$ (Equation (41)). -/
theorem triMoment_two_eq {n : ℕ} (hn : 2 ≤ n) :
    triMoment n 2 =
      (n : ℝ) ^ 2 - 7 * (n : ℝ) / 2 + 27 / 4 + ((n : ℝ) ^ 2 + 6 * (n : ℝ) - 13) / (2 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    simp only [Nat.add_zero, triMoment, probTriArray_eq_div_two_pow]
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h1 : (triArray 2 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one 2
    have h2 : (triArray 2 2 : ℝ) = 2 := by exact_mod_cast triArray_two_two
    have h3 : (triArray 2 3 : ℝ) = 1 := by exact_mod_cast triArray_superdiag 2
    rw [h1, h2, h3]
    norm_num
  | succ k ih =>
    rcases k with _ | _ | k
    · simp only [Nat.zero_add, triMoment, probTriArray_eq_div_two_pow]
      rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h1 : (triArray 3 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one 3
      have h2 : (triArray 3 2 : ℝ) = 3 := by exact_mod_cast triArray_col_two (by decide)
      have h3 : (triArray 3 3 : ℝ) = 3 := by exact_mod_cast triArray_three_three
      have h4 : (triArray 3 4 : ℝ) = 1 := by exact_mod_cast triArray_superdiag 3
      rw [h1, h2, h3, h4]
      norm_num
    · simp only [triMoment, probTriArray_eq_div_two_pow]
      rw [show Finset.Icc 1 (2 + 2 + 1) = {1, 2, 3, 4, 5} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have h1 : (triArray 4 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one 4
      have h2 : (triArray 4 2 : ℝ) = 4 := by exact_mod_cast triArray_col_two (by decide)
      have h3 : (triArray 4 3 : ℝ) = 5 := by exact_mod_cast triArray_col_three (by decide)
      have h4 : (triArray 4 4 : ℝ) = 5 := by exact_mod_cast triArray_diag_eq_five_mul_pow le_rfl
      have h5 : (triArray 4 5 : ℝ) = 1 := by exact_mod_cast triArray_superdiag 4
      rw [h1, h2, h3, h4, h5]
      norm_num
    · set m := 2 + (k + 2)
      have hm4 : 4 ≤ m := by omega
      have hunscaled : ∑ j ∈ Finset.Icc 1 (m + 1), (j : ℝ) ^ 2 * (triArray m j : ℝ) =
          triMoment m 2 * (2 : ℝ) ^ m := by
        simp only [triMoment]
        rw [rewrite_moment_sum]
        field_simp
      have hidx : 2 + (k + 2 + 1) = m + 1 := by omega
      rw [hidx]
      simp only [triMoment]
      rw [show m + 1 + 1 = m + 2 by rfl,
        rewrite_moment_sum (m + 1) (fun j : ℕ ↦ (j : ℝ) ^ 2),
        unscaledMoment_diff hm4 (fun j : ℕ ↦ (j : ℝ) ^ 2),
        sum_Icc_four_to_n_sq_pow hm4, hunscaled, ih (Nat.le_add_right 2 (k + 2))]
      have hexp : m - 3 + 4 = m + 1 := by omega
      have hexp' : m - 3 + 3 = m := by omega
      have hpow_shift : (2 : ℝ) ^ (m - 3) * 16 = (2 : ℝ) ^ (m + 1) := by
        calc (2 : ℝ) ^ (m - 3) * 16 = (2 : ℝ) ^ (m - 3) * (2 : ℝ) ^ 4 := by norm_num
          _ = (2 : ℝ) ^ (m - 3 + 4) := (pow_add 2 _ 4).symm
          _ = (2 : ℝ) ^ (m + 1) := by rw [hexp]
      have hpow_m : (2 : ℝ) ^ (m - 3) * 8 = (2 : ℝ) ^ m := by
        calc (2 : ℝ) ^ (m - 3) * 8 = (2 : ℝ) ^ (m - 3) * (2 : ℝ) ^ 3 := by norm_num
          _ = (2 : ℝ) ^ (m - 3 + 3) := (pow_add 2 _ 3).symm
          _ = (2 : ℝ) ^ m := by rw [hexp']
      push_cast
      rw [← hpow_shift, ← hpow_m]
      field_simp
      ring

/-- Exact closed form for the variance $\mathrm{Var}[X^{(n)}]$ for every $n \ge 2$
(`Eq. \ref{variancestatic}`). -/
theorem triVariance_eq {n : ℕ} (hn : 2 ≤ n) :
    triVariance n =
      59 / 16 - (10 * (n : ℝ) ^ 2 - 29 * (n : ℝ) + 19) / (2 : ℝ) ^ (n + 1) -
        (9 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 1) / (4 : ℝ) ^ n := by
  rw [triVariance, triMoment_two_eq hn, triMoment_one_eq hn]
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
  rw [h4, h2]
  field_simp
  ring

/-- Translation invariance of variance: for any shift $q \ge 1$ and $n \ge 0$,
$\mathrm{Var}[X^{(n,q)}] = \mathrm{Var}[X^{(n)}]$. -/
theorem shiftedTriVariance_eq (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    shiftedTriVariance n q = triVariance n := by
  have hsum1 : ∑ j ∈ Finset.Icc 1 (n + 1), probTriArray n j = 1 := probTriArray_sum_eq_one n
  have hcast : ∀ j : ℕ, 1 ≤ j → ((j + q - 1 : ℕ) : ℝ) = (j : ℝ) + ((q : ℝ) - 1) := by
    intro j hj
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hm1 : shiftedTriMoment n q 1 = triMoment n 1 + ((q : ℝ) - 1) := by
    simp only [shiftedTriMoment, triMoment, pow_one]
    calc ∑ j ∈ Finset.Icc 1 (n + 1), ((j + q - 1 : ℕ) : ℝ) * probTriArray n j
        = ∑ j ∈ Finset.Icc 1 (n + 1), ((j : ℝ) + ((q : ℝ) - 1)) * probTriArray n j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hcast j (Finset.mem_Icc.mp hj).1]
      _ = ∑ j ∈ Finset.Icc 1 (n + 1),
            ((j : ℝ) * probTriArray n j + ((q : ℝ) - 1) * probTriArray n j) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j ∈ Finset.Icc 1 (n + 1), (j : ℝ) * probTriArray n j) +
            ((q : ℝ) - 1) * ∑ j ∈ Finset.Icc 1 (n + 1), probTriArray n j := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (∑ j ∈ Finset.Icc 1 (n + 1), (j : ℝ) * probTriArray n j) + ((q : ℝ) - 1) := by
          rw [hsum1, mul_one]
  have hm2 : shiftedTriMoment n q 2 =
      triMoment n 2 + 2 * ((q : ℝ) - 1) * triMoment n 1 + ((q : ℝ) - 1) ^ 2 := by
    simp only [shiftedTriMoment, triMoment, pow_one]
    calc ∑ j ∈ Finset.Icc 1 (n + 1), ((j + q - 1 : ℕ) : ℝ) ^ 2 * probTriArray n j
        = ∑ j ∈ Finset.Icc 1 (n + 1), ((j : ℝ) + ((q : ℝ) - 1)) ^ 2 * probTriArray n j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hcast j (Finset.mem_Icc.mp hj).1]
      _ = ∑ j ∈ Finset.Icc 1 (n + 1),
            (((j : ℝ) ^ 2 * probTriArray n j +
              2 * ((q : ℝ) - 1) * ((j : ℝ) * probTriArray n j)) +
              ((q : ℝ) - 1) ^ 2 * probTriArray n j) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j ∈ Finset.Icc 1 (n + 1), (j : ℝ) ^ 2 * probTriArray n j) +
            2 * ((q : ℝ) - 1) * (∑ j ∈ Finset.Icc 1 (n + 1), (j : ℝ) * probTriArray n j) +
            ((q : ℝ) - 1) ^ 2 * ∑ j ∈ Finset.Icc 1 (n + 1), probTriArray n j := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = (∑ j ∈ Finset.Icc 1 (n + 1), (j : ℝ) ^ 2 * probTriArray n j) +
            2 * ((q : ℝ) - 1) * (∑ j ∈ Finset.Icc 1 (n + 1), (j : ℝ) * probTriArray n j) +
            ((q : ℝ) - 1) ^ 2 := by
          rw [hsum1, mul_one]
  rw [shiftedTriVariance, hm2, hm1, triVariance]
  ring

private lemma tendsto_pow_two_mul_half_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k / (2 : ℝ) ^ n) atTop (nhds 0) := by
  have h := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)).tendsto_atTop_zero
  refine h.congr fun n ↦ ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

/-- The variance $\mathrm{Var}[X^{(n)}]$ converges to $59/16$ as $n \to \infty$. -/
theorem tendsto_triVariance :
    Tendsto triVariance atTop (nhds (59 / 16 : ℝ)) := by
  have hev : ∀ᶠ n in atTop, triVariance n =
      59 / 16 - 5 * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n) + (29 / 2) * ((n : ℝ) / (2 : ℝ) ^ n) -
        (19 / 2) * (1 / (2 : ℝ) ^ n) - 9 * ((n : ℝ) ^ 2 / (4 : ℝ) ^ n) -
        6 * ((n : ℝ) / (4 : ℝ) ^ n) - (1 / (4 : ℝ) ^ n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [triVariance_eq hn, pow_succ]
    field_simp
    ring
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have h4_2 : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k / (4 : ℝ) ^ n) atTop (nhds 0) := by
    intro k
    have h := (summable_pow_mul_geometric_of_norm_lt_one k
      (show ‖(1 / 4 : ℝ)‖ < 1 by norm_num)).tendsto_atTop_zero
    refine h.congr fun n ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  have h1 := tendsto_pow_two_mul_half_pow 1
  have h2 := tendsto_pow_two_mul_half_pow 0
  simp only [pow_one, pow_zero] at h1 h2
  have h4_1 := h4_2 1
  have h4_0 := h4_2 0
  simp only [pow_one, pow_zero] at h4_1 h4_0
  simpa using ((((((tendsto_const_nhds (x := (59 / 16 : ℝ))).sub
    ((tendsto_pow_two_mul_half_pow 2).const_mul 5)).add
    (h1.const_mul (29 / 2))).sub
    (h2.const_mul (19 / 2))).sub
    ((h4_2 2).const_mul 9)).sub
    (h4_1.const_mul 6)).sub h4_0

/-- Remark (lines 809–815): for every shift $q \ge 1$, $\mathrm{Var}[X^{(n,q)}] \to 59/16$ as
$n \to \infty$. -/
theorem tendsto_shiftedTriVariance {q : ℕ} (hq : 1 ≤ q) :
    Tendsto (fun n ↦ shiftedTriVariance n q) atTop (nhds (59 / 16 : ℝ)) := by
  simpa [shiftedTriVariance_eq _ hq] using tendsto_triVariance

end MomentsAndVariance

/-! ### 4. Shifted Variable Z^(n) = n - X^(n), Limiting PMF Z, and Entropy Convergence -/

section LimitingDistribution

/-- The probability mass function of the shifted variable $Z^{(n)} = n - X^{(n)}$ on
$\{-1, 0, \dots, n - 1\}$, defined by $\mathbb{P}(Z^{(n)} = z) = \mathbb{P}(X^{(n)} = n - z)$. -/
noncomputable def shiftedProb (n : ℕ) (z : ℤ) : ℝ :=
  if -1 ≤ z ∧ z ≤ (n : ℤ) - 1 then probTriArray n (n - z).toNat else 0

/-- Equation `\ref{reducedprobexpshifted}`: for $n \ge 4$ and $0 \le z \le n - 4$,
$\mathbb{P}(Z^{(n)} = z) = \frac{5 + 3z}{2^{z+4}}$. -/
theorem shiftedProb_eq_of_le {n z : ℕ} (hn : 4 ≤ n) (hz : z ≤ n - 4) :
    shiftedProb n (z : ℤ) = (5 + 3 * (z : ℝ)) / (2 : ℝ) ^ (z + 4) := by
  rw [shiftedProb, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  have htoNat : ((n : ℤ) - (z : ℤ)).toNat = n - z := by omega
  have hsub : n - (n - z) = z := by omega
  rw [htoNat, probTriArray_closedForm (by omega : 4 ≤ n - z) (by omega : n - z ≤ n),
    Nat.cast_sub (by omega : z ≤ n), hsub]
  ring

/-- At $z = -1$ (corresponding to $j = n + 1$), $\mathbb{P}(Z^{(n)} = -1) = 2^{-n}$. -/
theorem shiftedProb_neg_one (n : ℕ) :
    shiftedProb n (-1) = 1 / (2 : ℝ) ^ n := by
  rw [shiftedProb, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  have htoNat : ((n : ℤ) - (-1 : ℤ)).toNat = n + 1 := by omega
  rw [htoNat, probTriArray_superdiag]

/-- $\lim_{n \to \infty} \mathbb{P}(Z^{(n)} = -1) = 0$. -/
theorem tendsto_shiftedProb_neg_one :
    Tendsto (fun n ↦ shiftedProb n (-1)) atTop (nhds 0) := by
  simpa [shiftedProb_neg_one] using tendsto_pow_two_mul_half_pow 0

/-- Equation `\ref{keylimitmassfunction}`: for every $z \ge 0$,
$\lim_{n \to \infty} \mathbb{P}(Z^{(n)} = z) = \frac{5 + 3z}{2^{z+4}}$. -/
theorem tendsto_shiftedProb_nat (z : ℕ) :
    Tendsto (fun n ↦ shiftedProb n (z : ℤ)) atTop
      (nhds ((5 + 3 * (z : ℝ)) / (2 : ℝ) ^ (z + 4))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (z + 4)] with n hn
  exact (shiftedProb_eq_of_le (by omega) (by omega)).symm

/-- The broader two-parameter family of probability mass functions on $\mathbb{N}$
(`Remark lines 871–885`): $f(z; a, b, c) = \frac{a + bz}{2^{z+c}}$ for $z \ge 0$. -/
noncomputable def limitFamilyProb (a b c z : ℕ) : ℝ :=
  ((a : ℝ) + (b : ℝ) * (z : ℝ)) / (2 : ℝ) ^ (z + c)

/-- Non-negativity of $f(z; a, b, c)$ for all $z \ge 0$. -/
lemma limitFamilyProb_nonneg (a b c z : ℕ) : 0 ≤ limitFamilyProb a b c z := by
  dsimp [limitFamilyProb]
  positivity

/-- Remark (lines 876–883): for $a, b, c \in \mathbb{N}$ with $c \ge 1$ and $a + b = 2^{c-1}$,
$\sum_{z=0}^{\infty} f(z; a, b, c) = 1$. -/
theorem hasSum_limitFamilyProb {a b c : ℕ} (hc : 1 ≤ c) (hab : a + b = 2 ^ (c - 1)) :
    HasSum (limitFamilyProb a b c) 1 := by
  have h1 : HasSum (fun z : ℕ ↦ ((a : ℝ) / (2 : ℝ) ^ c) * ((1 / 2 : ℝ) ^ z))
      (((a : ℝ) / (2 : ℝ) ^ c) * 2) :=
    hasSum_geometric_two.mul_left _
  have h2_raw := hasSum_coe_mul_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  have h2_val : ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2) = 2 := by norm_num
  rw [h2_val] at h2_raw
  have h2 : HasSum (fun z : ℕ ↦ ((b : ℝ) / (2 : ℝ) ^ c) * ((z : ℝ) * (1 / 2 : ℝ) ^ z))
      (((b : ℝ) / (2 : ℝ) ^ c) * 2) :=
    h2_raw.mul_left _
  have hsum := h1.add h2
  have htot : ((a : ℝ) / (2 : ℝ) ^ c) * 2 + ((b : ℝ) / (2 : ℝ) ^ c) * 2 = 1 := by
    have hab' : (a : ℝ) + (b : ℝ) = (2 : ℝ) ^ (c - 1) := by exact_mod_cast hab
    have hc_pow : (2 : ℝ) ^ c = (2 : ℝ) ^ (c - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hc]
    calc ((a : ℝ) / (2 : ℝ) ^ c) * 2 + ((b : ℝ) / (2 : ℝ) ^ c) * 2
        = (((a : ℝ) + (b : ℝ)) * 2) / (2 : ℝ) ^ c := by ring
      _ = ((2 : ℝ) ^ (c - 1) * 2) / ((2 : ℝ) ^ (c - 1) * 2) := by rw [hab', hc_pow]
      _ = 1 := by field_simp
  rw [htot] at hsum
  refine hsum.congr_fun fun z ↦ ?_
  dsimp [limitFamilyProb]
  simp_rw [pow_add, one_div, inv_pow]
  field_simp

/-- The limiting probability mass function $f(z) = \frac{5 + 3z}{2^{z+4}}$ for $z \ge 0$
(`Eq. \ref{limitrandomvariable}`). -/
noncomputable def limitProb (z : ℕ) : ℝ :=
  limitFamilyProb 5 3 4 z

/-- Positivity of `limitProb z`. -/
lemma limitProb_pos (z : ℕ) : 0 < limitProb z := by
  dsimp [limitProb, limitFamilyProb]
  positivity

/-- Non-negativity of `limitProb z`. -/
lemma limitProb_nonneg (z : ℕ) : 0 ≤ limitProb z :=
  (limitProb_pos z).le

/-- Equation `\ref{keylimitmassfunctionsumidentity}`:
$\sum_{z=0}^{\infty} \frac{5 + 3z}{2^{z+4}} = 1$. -/
theorem hasSum_limitProb : HasSum limitProb 1 :=
  hasSum_limitFamilyProb (by decide) (by decide)

/-- The limiting distribution $Z$ on $\mathbb{N}$ as a canonical `PMF ℕ`. -/
noncomputable def limitPMF : PMF ℕ :=
  ⟨fun z ↦ ENNReal.ofReal (limitProb z), by
    have hs := CompleteLattice.summable (f := fun z ↦ ENNReal.ofReal (limitProb z)).hasSum
    rwa [← ENNReal.ofReal_tsum_of_nonneg limitProb_nonneg hasSum_limitProb.summable,
      hasSum_limitProb.tsum_eq, ENNReal.ofReal_one] at hs⟩

/-- Evaluation of `limitPMF` at `z : ℕ`. -/
@[simp]
lemma limitPMF_apply (z : ℕ) :
    limitPMF z = ENNReal.ofReal (limitProb z) := rfl

private lemma hasSum_sq_half_pow :
    HasSum (fun z : ℕ ↦ (z : ℝ) ^ 2 * (1 / 2 : ℝ) ^ z) 6 := by
  have hsum2 : Summable (fun z : ℕ ↦ (z : ℝ) ^ 2 * (1 / 2 : ℝ) ^ z) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  set S2 : ℝ := ∑' z : ℕ, (z : ℝ) ^ 2 * (1 / 2 : ℝ) ^ z
  have hS2 : HasSum (fun z : ℕ ↦ (z : ℝ) ^ 2 * (1 / 2 : ℝ) ^ z) S2 := hsum2.hasSum
  have hshift : HasSum (fun z : ℕ ↦ ((z + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (z + 1)) S2 := by
    convert (hasSum_nat_add_iff' (f := fun z : ℕ ↦ (z : ℝ) ^ 2 * (1 / 2 : ℝ) ^ z) 1).mpr
      hS2 using 1
    simp
  have h1_raw := hasSum_coe_mul_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  rw [show ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2) = 2 by norm_num] at h1_raw
  have hrhs := (hS2.add (h1_raw.mul_left 2)).add hasSum_geometric_two
  have hlhs : HasSum (fun z : ℕ ↦ ((z : ℝ) ^ 2 + 2 * (z : ℝ) + 1) * (1 / 2 : ℝ) ^ z) (2 * S2) := by
    refine (hshift.mul_left 2).congr_fun fun z ↦ ?_
    rw [pow_succ]
    push_cast
    ring
  have hrhs' : HasSum (fun z : ℕ ↦ ((z : ℝ) ^ 2 + 2 * (z : ℝ) + 1) * (1 / 2 : ℝ) ^ z)
      (S2 + 2 * 2 + 2) := by
    refine hrhs.congr_fun fun z ↦ ?_
    ring
  have heq : 2 * S2 = S2 + 2 * 2 + 2 := hlhs.unique hrhs'
  have hval : S2 = 6 := by linarith
  rwa [hval] at hS2

private lemma hasSum_cube_half_pow :
    HasSum (fun z : ℕ ↦ (z : ℝ) ^ 3 * (1 / 2 : ℝ) ^ z) 26 := by
  have hsum3 : Summable (fun z : ℕ ↦ (z : ℝ) ^ 3 * (1 / 2 : ℝ) ^ z) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  set S3 : ℝ := ∑' z : ℕ, (z : ℝ) ^ 3 * (1 / 2 : ℝ) ^ z
  have hS3 : HasSum (fun z : ℕ ↦ (z : ℝ) ^ 3 * (1 / 2 : ℝ) ^ z) S3 := hsum3.hasSum
  have hshift : HasSum (fun z : ℕ ↦ ((z + 1 : ℕ) : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (z + 1)) S3 := by
    convert (hasSum_nat_add_iff' (f := fun z : ℕ ↦ (z : ℝ) ^ 3 * (1 / 2 : ℝ) ^ z) 1).mpr
      hS3 using 1
    simp
  have h1_raw := hasSum_coe_mul_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  rw [show ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2) = 2 by norm_num] at h1_raw
  have hrhs := ((hS3.add (hasSum_sq_half_pow.mul_left 3)).add
    (h1_raw.mul_left 3)).add hasSum_geometric_two
  have hlhs : HasSum (fun z : ℕ ↦ ((z : ℝ) ^ 3 + 3 * (z : ℝ) ^ 2 + 3 * (z : ℝ) + 1) *
      (1 / 2 : ℝ) ^ z) (2 * S3) := by
    refine (hshift.mul_left 2).congr_fun fun z ↦ ?_
    rw [pow_succ]
    push_cast
    ring
  have hrhs' : HasSum (fun z : ℕ ↦ ((z : ℝ) ^ 3 + 3 * (z : ℝ) ^ 2 + 3 * (z : ℝ) + 1) *
      (1 / 2 : ℝ) ^ z) (S3 + 3 * 6 + 3 * 2 + 2) := by
    refine hrhs.congr_fun fun z ↦ ?_
    ring
  have heq : 2 * S3 = S3 + 3 * 6 + 3 * 2 + 2 := hlhs.unique hrhs'
  have hval : S3 = 26 := by linarith
  rwa [hval] at hS3

/-- First moment of the limiting distribution (`Eq. line 850`): $\mathbb{E}[Z] = 7/4$. -/
theorem hasSum_limitProb_one :
    HasSum (fun z : ℕ ↦ (z : ℝ) * limitProb z) (7 / 4 : ℝ) := by
  have h1_raw := hasSum_coe_mul_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
  rw [show ((1 / 2 : ℝ) / (1 - (1 / 2 : ℝ)) ^ 2) = 2 by norm_num] at h1_raw
  have htot := (h1_raw.mul_left (5 / 16 : ℝ)).add (hasSum_sq_half_pow.mul_left (3 / 16 : ℝ))
  rw [show (5 / 16 : ℝ) * 2 + (3 / 16 : ℝ) * 6 = 7 / 4 by norm_num] at htot
  refine htot.congr_fun fun z ↦ ?_
  dsimp [limitProb, limitFamilyProb]
  simp_rw [pow_add, one_div, inv_pow]
  ring

/-- Second moment of the limiting distribution (`Eq. line 850`): $\mathbb{E}[Z^2] = 27/4$. -/
theorem hasSum_limitProb_two :
    HasSum (fun z : ℕ ↦ (z : ℝ) ^ 2 * limitProb z) (27 / 4 : ℝ) := by
  have htot := (hasSum_sq_half_pow.mul_left (5 / 16 : ℝ)).add
    (hasSum_cube_half_pow.mul_left (3 / 16 : ℝ))
  rw [show (5 / 16 : ℝ) * 6 + (3 / 16 : ℝ) * 26 = 27 / 4 by norm_num] at htot
  refine htot.congr_fun fun z ↦ ?_
  dsimp [limitProb, limitFamilyProb]
  simp_rw [pow_add, one_div, inv_pow]
  ring

/-- Limiting variance (`Eq. line 850`): $\mathrm{Var}[Z] = 27/4 - (7/4)^2 = 59/16$. -/
theorem limitVariance_eq :
    (∑' z : ℕ, (z : ℝ) ^ 2 * limitProb z) - (∑' z : ℕ, (z : ℝ) * limitProb z) ^ 2 =
      59 / 16 := by
  rw [hasSum_limitProb_two.tsum_eq, hasSum_limitProb_one.tsum_eq]
  norm_num

private lemma shifted_sum_decomp {n : ℕ} (hn : 4 ≤ n) (g : ℤ → ℝ) :
    (∑ z ∈ Finset.Icc (-1 : ℤ) ((n : ℤ) - 1), g z * shiftedProb n z) =
      g (-1) * (1 / (2 : ℝ) ^ n) +
      (∑ k ∈ Finset.range (n - 3), g k * limitProb k) +
      g ((n : ℤ) - 3) * ((2 * (n : ℝ) - 3) / (2 : ℝ) ^ n) +
      g ((n : ℤ) - 2) * ((n : ℝ) / (2 : ℝ) ^ n) +
      g ((n : ℤ) - 1) * (1 / (2 : ℝ) ^ n) := by
  have hset : Finset.Icc (-1 : ℤ) ((n : ℤ) - 1) =
      insert (-1 : ℤ) (insert ((n : ℤ) - 3) (insert ((n : ℤ) - 2) (insert ((n : ℤ) - 1)
        ((Finset.range (n - 3)).image Nat.cast)))) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hz
      by_cases hneg : z = -1
      · exact Or.inl hneg
      · by_cases h3 : z = (n : ℤ) - 3
        · exact Or.inr (Or.inl h3)
        · by_cases h2 : z = (n : ℤ) - 2
          · exact Or.inr (Or.inr (Or.inl h2))
          · by_cases h1 : z = (n : ℤ) - 1
            · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
            · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨z.toNat, by omega, by omega⟩)))
    · rintro (rfl | rfl | rfl | rfl | ⟨k, hk, rfl⟩) <;> omega
  have hnotneg : (-1 : ℤ) ∉ insert ((n : ℤ) - 3) (insert ((n : ℤ) - 2) (insert ((n : ℤ) - 1)
      ((Finset.range (n - 3)).image Nat.cast))) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rintro ⟨k, _, hk⟩
    omega
  rw [hset, Finset.sum_insert hnotneg,
    Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega),
    Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
  have hm1 : shiftedProb n (-1) = 1 / (2 : ℝ) ^ n := shiftedProb_neg_one n
  have hn3 : shiftedProb n ((n : ℤ) - 3) = (2 * (n : ℝ) - 3) / (2 : ℝ) ^ n := by
    rw [shiftedProb, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    have htoNat : ((n : ℤ) - ((n : ℤ) - 3)).toNat = 3 := by omega
    rw [htoNat, probTriArray_eq_div_two_pow]
    have hc3 : (triArray n 3 : ℝ) = ((2 * n - 3 : ℕ) : ℝ) := by
      exact_mod_cast triArray_col_three (by omega)
    rw [hc3, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hn2 : shiftedProb n ((n : ℤ) - 2) = (n : ℝ) / (2 : ℝ) ^ n := by
    rw [shiftedProb, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    have htoNat : ((n : ℤ) - ((n : ℤ) - 2)).toNat = 2 := by omega
    rw [htoNat, probTriArray_eq_div_two_pow]
    have hc2 : (triArray n 2 : ℝ) = (n : ℝ) := by exact_mod_cast triArray_col_two (by omega)
    rw [hc2]
  have hn1 : shiftedProb n ((n : ℤ) - 1) = 1 / (2 : ℝ) ^ n := by
    rw [shiftedProb, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    have htoNat : ((n : ℤ) - ((n : ℤ) - 1)).toNat = 1 := by omega
    rw [htoNat, probTriArray_eq_div_two_pow]
    have hc1 : (triArray n 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one n
    rw [hc1]
  have hrange : ∑ k ∈ Finset.range (n - 3), g k * shiftedProb n k =
      ∑ k ∈ Finset.range (n - 3), g k * limitProb k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [shiftedProb_eq_of_le hn (by omega)]
    rfl
  rw [hm1, hn3, hn2, hn1, hrange]
  ring

/-- General expectation convergence theorem for $Z^{(n)} = n - X^{(n)} \xrightarrow{d} Z$:
for any observable $g : \mathbb{Z} \to \mathbb{R}$ integrable against `limitProb` whose three
left-tail boundary contributions vanish as $n \to \infty$,
$\mathbb{E}[g(Z^{(n)})] \to \mathbb{E}[g(Z)]$. -/
theorem tendsto_shifted_expectation {g : ℤ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ g k * limitProb k))
    (hb3 : Tendsto (fun n : ℕ ↦ g ((n : ℤ) - 3) * ((2 * (n : ℝ) - 3) / (2 : ℝ) ^ n)) atTop (nhds 0))
    (hb2 : Tendsto (fun n : ℕ ↦ g ((n : ℤ) - 2) * ((n : ℝ) / (2 : ℝ) ^ n)) atTop (nhds 0))
    (hb1 : Tendsto (fun n : ℕ ↦ g ((n : ℤ) - 1) * (1 / (2 : ℝ) ^ n)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ ∑ z ∈ Finset.Icc (-1 : ℤ) ((n : ℤ) - 1), g z * shiftedProb n z)
      atTop (nhds (∑' k : ℕ, g k * limitProb k)) := by
  have hneg1 : Tendsto (fun n : ℕ ↦ g (-1) * (1 / (2 : ℝ) ^ n)) atTop (nhds 0) := by
    simpa using (tendsto_pow_two_mul_half_pow 0).const_mul (g (-1))
  have hpartial : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n - 3), g k * limitProb k)
      atTop (nhds (∑' k : ℕ, g k * limitProb k)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 3)
  have hcomb := (((hneg1.add hpartial).add hb3).add hb2).add hb1
  rw [zero_add, add_zero, add_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact (shifted_sum_decomp hn g).symm

/-- Convergence in distribution $Z^{(n)} \xrightarrow{d} Z$ (`Eq. line 842`): for every bounded
test function $g : \mathbb{Z} \to \mathbb{R}$, $\mathbb{E}[g(Z^{(n)})] \to \mathbb{E}[g(Z)]$. -/
theorem tendsto_shifted_of_bounded {g : ℤ → ℝ} {C : ℝ} (hC : ∀ z : ℤ, |g z| ≤ C) :
    Tendsto (fun n : ℕ ↦ ∑ z ∈ Finset.Icc (-1 : ℤ) ((n : ℤ) - 1), g z * shiftedProb n z)
      atTop (nhds (∑' k : ℕ, g k * limitProb k)) := by
  have hsum : Summable (fun k : ℕ ↦ g k * limitProb k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ C * limitProb k)
      (hasSum_limitProb.summable.mul_left C) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (limitProb_nonneg k)]
    exact mul_le_mul_of_nonneg_right (hC k) (limitProb_nonneg k)
  have h1 := tendsto_pow_two_mul_half_pow 1
  have h0 := tendsto_pow_two_mul_half_pow 0
  simp only [pow_one, pow_zero] at h1 h0
  have hb3 : Tendsto (fun n : ℕ ↦ g ((n : ℤ) - 3) * ((2 * (n : ℝ) - 3) / (2 : ℝ) ^ n))
      atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom : Tendsto (fun n : ℕ ↦ C * (2 * ((n : ℝ) / (2 : ℝ) ^ n) - 3 * (1 / (2 : ℝ) ^ n)))
        atTop (nhds 0) := by
      simpa only [mul_zero, sub_zero] using
        ((h1.const_mul 2).sub (h0.const_mul 3)).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hpos : 0 ≤ (2 * (n : ℝ) - 3) / (2 : ℝ) ^ n := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact div_nonneg (by linarith) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    calc |g ((n : ℤ) - 3)| * ((2 * (n : ℝ) - 3) / (2 : ℝ) ^ n)
        ≤ C * ((2 * (n : ℝ) - 3) / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right (hC _) hpos
      _ = C * (2 * ((n : ℝ) / (2 : ℝ) ^ n) - 3 * (1 / (2 : ℝ) ^ n)) := by ring
  have hb2 : Tendsto (fun n : ℕ ↦ g ((n : ℤ) - 2) * ((n : ℝ) / (2 : ℝ) ^ n)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) / (2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa only [mul_zero] using h1.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards with n
    have hpos : 0 ≤ (n : ℝ) / (2 : ℝ) ^ n := div_nonneg (Nat.cast_nonneg n) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (hC _) hpos
  have hb1 : Tendsto (fun n : ℕ ↦ g ((n : ℤ) - 1) * (1 / (2 : ℝ) ^ n)) atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdom : Tendsto (fun n : ℕ ↦ C * (1 / (2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa only [mul_zero] using h0.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards with n
    have hpos : 0 ≤ 1 / (2 : ℝ) ^ n := div_nonneg zero_le_one (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (hC _) hpos
  exact tendsto_shifted_expectation hsum hb3 hb2 hb1

/-- Convergence of Shannon entropy (`Eq. line 867`):
$\lim_{n \to \infty} \mathcal{S}^{(1,n)} =
-\sum_{z=0}^{\infty} \log\left(\frac{5+3z}{2^{z+4}}\right)\frac{5+3z}{2^{z+4}}$. -/
theorem tendsto_shannonEntropy :
    Tendsto shannonEntropy atTop (nhds (-∑' z : ℕ, Real.log (limitProb z) * limitProb z)) := by
  have hlimit_le_one : ∀ z : ℕ, limitProb z ≤ 1 := by
    intro z
    have hle := hasSum_limitProb.summable.le_tsum z (fun k _ ↦ limitProb_nonneg k)
    rwa [hasSum_limitProb.tsum_eq] at hle
  have hsummable_ent : Summable (fun z : ℕ ↦ Real.negMulLog (limitProb z)) := by
    have hdom : Summable (fun z : ℕ ↦ ((z : ℝ) + 4) * Real.log 2 * limitProb z) := by
      have h1 := hasSum_limitProb_one.summable.mul_left (Real.log 2)
      have h2 := hasSum_limitProb.summable.mul_left (4 * Real.log 2)
      refine (h1.add h2).congr fun z ↦ ?_
      ring
    refine Summable.of_nonneg_of_le
      (fun z ↦ Real.negMulLog_nonneg (limitProb_nonneg z) (hlimit_le_one z))
      (fun z ↦ ?_) hdom
    rw [Real.negMulLog_def]
    have hlow : (1 / (2 : ℝ) ^ (z + 4)) ≤ limitProb z := by
      dsimp [limitProb, limitFamilyProb]
      gcongr
      linarith [show (0 : ℝ) ≤ (z : ℝ) by positivity]
    have hlog_le : -Real.log (limitProb z) ≤ ((z : ℝ) + 4) * Real.log 2 := by
      have h1 := Real.log_le_log (by positivity) hlow
      rw [one_div, Real.log_inv, Real.log_pow] at h1
      push_cast at h1
      linarith
    nlinarith [limitProb_nonneg z]
  have htsum_eq : (∑' z : ℕ, Real.negMulLog (limitProb z)) =
      -∑' z : ℕ, Real.log (limitProb z) * limitProb z := by
    rw [← tsum_neg]
    refine tsum_congr fun z ↦ ?_
    rw [Real.negMulLog_def]
    ring
  rw [← htsum_eq]
  have h0 : Tendsto (fun n : ℕ ↦ Real.negMulLog (1 / (2 : ℝ) ^ n)) atTop (nhds 0) := by
    have ht := tendsto_pow_two_mul_half_pow 0
    simp only [pow_zero] at ht
    simpa only [Function.comp_def, Real.negMulLog_zero] using
      Real.continuous_negMulLog.continuousAt.tendsto.comp ht
  have h1 : Tendsto (fun n : ℕ ↦ Real.negMulLog ((n : ℝ) / (2 : ℝ) ^ n)) atTop (nhds 0) := by
    have ht := tendsto_pow_two_mul_half_pow 1
    simp only [pow_one] at ht
    simpa only [Function.comp_def, Real.negMulLog_zero] using
      Real.continuous_negMulLog.continuousAt.tendsto.comp ht
  have h3 : Tendsto (fun n : ℕ ↦ Real.negMulLog ((2 * (n : ℝ) - 3) / (2 : ℝ) ^ n))
      atTop (nhds 0) := by
    have ht1 := tendsto_pow_two_mul_half_pow 1
    have ht0 := tendsto_pow_two_mul_half_pow 0
    simp only [pow_one, pow_zero] at ht1 ht0
    have ht : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) - 3) / (2 : ℝ) ^ n) atTop (nhds 0) := by
      have hsub := (ht1.const_mul 2).sub (ht0.const_mul 3)
      simp only [mul_zero, sub_zero] at hsub
      refine hsub.congr fun n ↦ ?_
      ring
    simpa only [Function.comp_def, Real.negMulLog_zero] using
      Real.continuous_negMulLog.continuousAt.tendsto.comp ht
  have hpartial : Tendsto (fun n : ℕ ↦ ∑ z ∈ Finset.range (n - 3), Real.negMulLog (limitProb z))
      atTop (nhds (∑' z : ℕ, Real.negMulLog (limitProb z))) :=
    hsummable_ent.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 3)
  have hcomb := (((h0.add hpartial).add h3).add h1).add h0
  rw [zero_add, add_zero, add_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [shannonEntropy_def, shannonSum_def]
  change (1 / (2 : ℝ) ^ n).negMulLog + (∑ z ∈ Finset.range (n - 3), (limitProb z).negMulLog) +
      ((2 * (n : ℝ) - 3) / (2 : ℝ) ^ n).negMulLog + ((n : ℝ) / (2 : ℝ) ^ n).negMulLog +
      (1 / (2 : ℝ) ^ n).negMulLog =
    ∑ j ∈ Finset.Icc 1 (n + 1), (probTriArray n j).negMulLog
  have hset : Finset.Icc 1 (n + 1) =
      insert (n + 1) (insert 3 (insert 2 (insert 1 (Finset.Icc 4 n)))) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp),
    Finset.sum_insert (by simp),
    Finset.sum_insert (by simp)]
  have hp_sup : probTriArray n (n + 1) = 1 / (2 : ℝ) ^ n := probTriArray_superdiag n
  have hp3 : probTriArray n 3 = (2 * (n : ℝ) - 3) / (2 : ℝ) ^ n := by
    rw [probTriArray_eq_div_two_pow]
    have hc3 : (triArray n 3 : ℝ) = ((2 * n - 3 : ℕ) : ℝ) := by
      exact_mod_cast triArray_col_three (by omega)
    rw [hc3, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hp2 : probTriArray n 2 = (n : ℝ) / (2 : ℝ) ^ n := by
    rw [probTriArray_eq_div_two_pow]
    have hc2 : (triArray n 2 : ℝ) = (n : ℝ) := by exact_mod_cast triArray_col_two (by omega)
    rw [hc2]
  have hp1 : probTriArray n 1 = 1 / (2 : ℝ) ^ n := by
    rw [probTriArray_eq_div_two_pow]
    have hc1 : (triArray n 1 : ℝ) = 1 := by exact_mod_cast triArray_col_one n
    rw [hc1]
  have hmid : ∑ j ∈ Finset.Icc 4 n, Real.negMulLog (probTriArray n j) =
      ∑ z ∈ Finset.range (n - 3), Real.negMulLog (limitProb z) := by
    refine Finset.sum_bij (fun j _ ↦ n - j)
      (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun z hz ↦ ⟨n - z, by rw [Finset.mem_range] at hz; rw [Finset.mem_Icc]; omega,
        by rw [Finset.mem_range] at hz; omega⟩)
      (fun j hj ↦ ?_)
    rw [Finset.mem_Icc] at hj
    rw [probTriArray_closedForm hj.1 hj.2]
    dsimp [limitProb, limitFamilyProb]
    rw [Nat.cast_sub hj.2]
  rw [hp_sup, hp3, hp2, hp1, hmid]
  ring

end LimitingDistribution

/-! ### 5. Verified Boundary & Moment Witnesses -/

section ErrataWitnesses

/-- Witness for `README.md#formalization-notes` (Definition 2.24, line 594):
for $|\mathbf{D}| = 3$ (`n = 2`), $\mathcal{I}_{|\mathbf{D}|} = \{2, \dots, |\mathbf{D}| - 1\}$
has cardinality $1 = |\mathbf{D}| - 2$, whereas $\{2, \dots, |\mathbf{D}|\}$ has cardinality $2$ and
includes the right boundary index $j = 3$ where $j + 1 = 4$ exceeds $|\mathbf{D}|$. -/
theorem errata_nearLogConcaveRV_index_bound :
    (interiorFinset 2).card = 1 ∧ (Finset.Icc 2 3).card = 2 := by
  decide

/-- Numerical sanity check at $n = 2$ for Equation (40) (`+`-signed in `arXiv:2608.03956v6`):
$\langle \mathbf{M} \rangle_{\mathbf{D}^{(2,*)}}^{(1)} = 2$, alongside the arithmetic value of the
alternative minus-signed expression $-3/2$. -/
theorem errata_firstMoment_sign_n2 :
    triMoment 2 1 = 2 ∧
      (2 : ℝ) - 7 / 4 - (3 * 2 + 1) / (2 : ℝ) ^ (2 : ℕ) = -3 / 2 := by
  constructor
  · rw [triMoment_one_eq (by decide)]
    norm_num
  · norm_num

/-- Numerical sanity check at $n = 2$ for Equation (41) (`+`-signed in `arXiv:2608.03956v6`):
$\langle \mathbf{M} \rangle_{\mathbf{D}^{(2,*)}}^{(2)} = 9/2$, alongside the arithmetic value of
the alternative minus-signed expression $3$. -/
theorem errata_secondMoment_sign_n2 :
    triMoment 2 2 = 9 / 2 ∧
      (2 : ℝ) ^ 2 - 7 * 2 / 2 + 27 / 4 - (2 ^ 2 + 6 * 2 - 13) / (2 : ℝ) ^ (2 : ℕ) = 3 := by
  constructor
  · rw [triMoment_two_eq (by decide)]
    norm_num
  · norm_num

end ErrataWitnesses

end Papers.arxiv_2608_03956
