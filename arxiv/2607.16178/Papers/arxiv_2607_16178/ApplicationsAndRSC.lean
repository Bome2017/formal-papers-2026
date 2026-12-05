module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Samberg, YoonHaeng Hur, Yuehaw
   Khoo, Nir Sharon, "Cluster-Aware Matching via Laplacian Optimal Transport", arXiv:2607.16178
   (v1), https://arxiv.org/abs/2607.16178. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2607_16178.SpectralProjection

import Mathlib.Algebra.Order.Star.Real

/-!
# Matching Objectives, Weighted Profiles, and Refined Simultaneous Clustering

Formalizes Sections 2.1, 4, and Appendix B's 1D Wasserstein-1 sorted $\ell_1$ theory of
Samberg, Hur, Khoo, and Sharon, *"Cluster-Aware Matching via Laplacian Optimal Transport"*,
`arXiv:2607.16178v1`, under standard Lean axioms:

- **Quadratic matching, Gromov-Wasserstein, and discrete OT (Section 2.1,
  `\eqref{eq:quadratic_matching}`, `\eqref{eq:gw}`, `\eqref{eq:discrete_ot}`)**:
  `quadraticMatchingObjective`, `quadraticMatchingValue`,
  `exists_isMinOn_quadraticMatchingObjective`, `gwObjective`, `gwValue`,
  `exists_isMinOn_gwObjective`, `discreteOTObjective`, `discreteOTValue`,
  `exists_isMinOn_discreteOTObjective`.
- **Weighted profile measures and 1D Wasserstein-1 (Section 2.1, Appendix B)**: `profileMeasure`,
  `wassersteinEDist_one_finiteProbMeasure_eq_discreteOTValue`,
  `toReal_wassersteinEDist_one_finiteProbMeasure`, `profileCostMatrix`,
  `profileCostMatrix_eq_discreteOTValue`, `uniformProb`, `empiricalW1`,
  `wassersteinEDist_one_uniformProbMeasure_eq`, `abs_weightedMean_sub_le_wasserstein`,
  `empiricalW1_eq_l1_of_monotone`, `empiricalW1_eq_sorted_l1`.
- **Refined Simultaneous Clustering (Section 4, Algorithm 1 `alg:RSC`, `\eqref{eq:switch_X}`,
  `\eqref{eq:switch_Y}`)**: switch-matrix factorization, PSD refinement, optimal $k$-means
  WCSS assignments (`optimalKMeansAssignment`, `optimalKMeansPartition`), and full 6-step
  `rscAlgorithm` (`rscRefinedLaplacians`, `spectralClusteringPartition`, `rscAlgorithm_spec`).

## Source correspondence

- Section `\ref{sec:preliminaries}` (`main.tex` L166–182): Eqs `(1)`–`(3)`, profile measures
  $\mu_i, \nu_j$, and profile cost matrix $C_{ij} = W_1(\mu_i, \nu_j)$.
- Section `\ref{sec:rsc}` (`main.tex` L534–585): Algorithm `alg:RSC` (Steps 1–6) and switch
  matrices.
- Appendix `\ref{appendix:stock market}` (`main.tex` L887–891): uniform 1D Wasserstein-1 sorted
  $\ell_1$ formula.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16178

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ENNReal

/-! ### 1. Quadratic, Gromov-Wasserstein, and Discrete Optimal Transport Objectives -/

/-- Quadratic matching objective $\sum_{i, i'} |A_{ii'} - B_{\sigma(i)\sigma(i')}|^p$
(`\eqref{eq:quadratic_matching}`). -/
noncomputable def quadraticMatchingObjective {n : ℕ} (p : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ i', |A i i' - B (σ i) (σ i')| ^ p

theorem quadraticMatchingObjective_def {n : ℕ} (p : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    quadraticMatchingObjective p A B σ = ∑ i, ∑ i', |A i i' - B (σ i) (σ i')| ^ p := by rfl

/-- Nonnegativity of `quadraticMatchingObjective` for exponent `0 < p`. -/
theorem quadraticMatchingObjective_nonneg {n : ℕ} {p : ℝ} (hp : 0 < p)
    (A B : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    0 ≤ quadraticMatchingObjective p A B σ := by
  rw [quadraticMatchingObjective_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦ ?_
  by_cases h0 : |A i i' - B (σ i) (σ i')| = 0
  · simp [h0, Real.zero_rpow hp.ne']
  · exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) p).le

/-- Exact identity matching of a matrix with itself gives `0` quadratic matching cost when
`0 < p`. -/
theorem quadraticMatchingObjective_self_eq_zero {n : ℕ} {p : ℝ} (hp : 0 < p)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    quadraticMatchingObjective p A A (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [quadraticMatchingObjective_def, Real.zero_rpow hp.ne']

/-- Optimal quadratic matching value $\min_{\sigma \in \mathcal{S}_n} \sum_{i, i'}
|A_{ii'} - B_{\sigma(i)\sigma(i')}|^p$ from `\eqref{eq:quadratic_matching}`. -/
noncomputable def quadraticMatchingValue {n : ℕ} (p : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (quadraticMatchingObjective p A B '' Set.univ)

theorem quadraticMatchingValue_def {n : ℕ} (p : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    quadraticMatchingValue p A B = sInf (quadraticMatchingObjective p A B '' Set.univ) := by rfl

/-- Attainment of `quadraticMatchingValue p A B` over `Equiv.Perm (Fin n)` for `0 < p`. -/
theorem exists_isMinOn_quadraticMatchingObjective {n : ℕ} {p : ℝ} (hp : 0 < p)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ σ ∈ (Set.univ : Set (Equiv.Perm (Fin n))),
      IsMinOn (quadraticMatchingObjective p A B) Set.univ σ ∧
        quadraticMatchingValue p A B = quadraticMatchingObjective p A B σ ∧
        0 ≤ quadraticMatchingValue p A B := by
  rcases Finset.univ.exists_min_image (quadraticMatchingObjective p A B)
      ⟨1, Finset.mem_univ _⟩ with ⟨σ, _, hmin⟩
  have hisMin : IsMinOn (quadraticMatchingObjective p A B) Set.univ σ := fun τ _ ↦
    hmin τ (Finset.mem_univ τ)
  have hval : quadraticMatchingValue p A B = quadraticMatchingObjective p A B σ := by
    rw [quadraticMatchingValue_def]
    refine IsLeast.csInf_eq ⟨⟨σ, Set.mem_univ σ, rfl⟩, ?_⟩
    rintro _ ⟨τ, _, rfl⟩
    exact hmin τ (Finset.mem_univ τ)
  exact ⟨σ, Set.mem_univ σ, hisMin, hval,
    hval ▸ quadraticMatchingObjective_nonneg hp A B σ⟩

theorem quadraticMatchingValue_le {n : ℕ} (p : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    quadraticMatchingValue p A B ≤ quadraticMatchingObjective p A B σ := by
  rw [quadraticMatchingValue_def, Set.image_univ]
  exact csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨σ, rfl⟩

/-- Gromov-Wasserstein objective $\sum_{i,i',j,j'} |A_{ii'} - B_{jj'}|^p \pi_{ij} \pi_{i'j'}$
from `\eqref{eq:gw}`. -/
noncomputable def gwObjective {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ i', ∑ j, ∑ j', |A i i' - B j j'| ^ p * P i j * P i' j'

theorem gwObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ) (A : Matrix ι ι ℝ)
    (B : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) :
    gwObjective p A B P =
      ∑ i, ∑ i', ∑ j, ∑ j', |A i i' - B j j'| ^ p * P i j * P i' j' := by rfl

/-- Nonnegativity of `gwObjective` on entrywise nonnegative couplings for exponent `0 < p`. -/
theorem gwObjective_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ} (hp : 0 < p)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    0 ≤ gwObjective p A B P := by
  rw [gwObjective_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦ ?_
  by_cases h0 : |A i i' - B j j'| = 0
  · simp [h0, Real.zero_rpow hp.ne']
  · exact mul_nonneg (mul_nonneg
      (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) p).le (hP i j))
      (hP i' j')

/-- Continuity of `gwObjective p A B`. -/
theorem continuous_gwObjective {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    Continuous (gwObjective p A B) := by
  rw [show gwObjective p A B = fun P ↦
      ∑ i, ∑ i', ∑ j, ∑ j', |A i i' - B j j'| ^ p * P i j * P i' j' from
    funext (gwObjective_def p A B)]
  fun_prop

/-- Gromov-Wasserstein optimal value $\min_{\pi \in \Pi_{a, b}} \sum_{i,i',j,j'}
|A_{ii'} - B_{jj'}|^p \pi_{ij} \pi_{i'j'}$ from `\eqref{eq:gw}`. -/
noncomputable def gwValue {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : ℝ :=
  sInf (gwObjective p A B '' Matrix.transportPolytope a b)

theorem gwValue_def {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℝ)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    gwValue p A B a b = sInf (gwObjective p A B '' Matrix.transportPolytope a b) := by rfl

/-- Existence of a minimizer and nonnegativity for the Gromov-Wasserstein problem `\eqref{eq:gw}`
under `0 < p` and nonempty coupling polytope `Matrix.transportPolytope a b`. -/
theorem exists_isMinOn_gwObjective {ι κ : Type*} [Fintype ι] [Fintype κ] {p : ℝ} (hp : 0 < p)
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (hne : (Matrix.transportPolytope a b).Nonempty) :
    ∃ P ∈ Matrix.transportPolytope a b,
      IsMinOn (gwObjective p A B) (Matrix.transportPolytope a b) P ∧
        gwValue p A B a b = gwObjective p A B P ∧ 0 ≤ gwValue p A B a b := by
  rcases (isCompact_transportPolytope a b).exists_isMinOn hne
      (continuous_gwObjective p A B).continuousOn with ⟨P, hP, hmin⟩
  have hval : gwValue p A B a b = gwObjective p A B P := by
    rw [gwValue_def]
    refine IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    exact isMinOn_iff.mp hmin Q hQ
  exact ⟨P, hP, hmin, hval,
    hval ▸ gwObjective_nonneg hp A B (Matrix.mem_transportPolytope.mp hP).1⟩

/-- Discrete optimal transport objective $\langle \pi, C \rangle$. -/
noncomputable def discreteOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C P : Matrix ι κ ℝ) : ℝ := ⟪P, C⟫

theorem discreteOTObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C P : Matrix ι κ ℝ) : discreteOTObjective C P = ⟪P, C⟫ := by rfl

/-- Coordinatewise formula for `discreteOTObjective`. -/
theorem discreteOTObjective_eq_sum_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C P : Matrix ι κ ℝ) : discreteOTObjective C P = ∑ i, ∑ j, P i j * C i j := by
  rw [discreteOTObjective_def, Matrix.frobenius_real_inner_eq_sum_mul]

@[simp]
theorem entropicOTObjective_zero_eq_discreteOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C P : Matrix ι κ ℝ) : entropicOTObjective 0 C P = discreteOTObjective C P := by
  simp [entropicOTObjective_def, discreteOTObjective_def]

/-- Discrete optimal transport value $\min_{\pi \in \Pi_{a,b}} \langle \pi, C \rangle$
from `\eqref{eq:discrete_ot}`. -/
noncomputable def discreteOTValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : ℝ :=
  sInf (discreteOTObjective C '' Matrix.transportPolytope a b)

theorem discreteOTValue_def {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ)
    (C : Matrix ι κ ℝ) :
    discreteOTValue a b C = sInf (discreteOTObjective C '' Matrix.transportPolytope a b) := by rfl

@[simp]
theorem entropicOTValue_zero_eq_discreteOTValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    entropicOTValue 0 a b C = discreteOTValue a b C := by
  simp [entropicOTValue_def, discreteOTValue_def]

/-- Existence of a minimizer for `discreteOTValue a b C` on `Matrix.transportPolytope a b`. -/
theorem exists_isMinOn_discreteOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty) (C : Matrix ι κ ℝ) :
    ∃ P ∈ Matrix.transportPolytope a b,
      IsMinOn (discreteOTObjective C) (Matrix.transportPolytope a b) P ∧
        discreteOTValue a b C = discreteOTObjective C P := by
  have hfun : entropicOTObjective 0 C = discreteOTObjective C :=
    funext (entropicOTObjective_zero_eq_discreteOTObjective C)
  simpa [hfun] using exists_isMinOn_entropicOTObjective 0 hne C

/-- `discreteOTValue a b C` bounds `discreteOTObjective C P` from below for feasible couplings. -/
theorem discreteOTValue_le_of_mem {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (C : Matrix ι κ ℝ) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    discreteOTValue a b C ≤ discreteOTObjective C P := by
  simpa using entropicOTValue_le_of_mem 0 C hP

/-! ### 2. Weighted Profile Measures, Profile Cost Matrix, and 1D Wasserstein-1 -/

/-- Weighted 1D empirical profile measure $\sum_{i} w_i \delta_{x_i}$ built via canonical
`MeasureTheory.finiteProbMeasure`. -/
noncomputable def profileMeasure {ι : Type*} [Fintype ι] (x : ι → ℝ) (w : ι → ℝ) :
    MeasureTheory.Measure ℝ :=
  MeasureTheory.finiteProbMeasure x w

theorem profileMeasure_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (w : ι → ℝ) :
    profileMeasure x w = MeasureTheory.finiteProbMeasure x w := by rfl

/-- `MeasureTheory.IsWeightVec w` holds if and only if `w ∈ probSimplex ι`. -/
theorem isWeightVec_iff_mem_probSimplex {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    MeasureTheory.IsWeightVec w ↔ w ∈ probSimplex ι := by
  rw [MeasureTheory.isWeightVec_iff, mem_probSimplex_iff]

/-- Every weighted profile measure with `w ∈ probSimplex ι` is a probability measure. -/
theorem isProbabilityMeasure_profileMeasure {ι : Type*} [Fintype ι] (x : ι → ℝ) {w : ι → ℝ}
    (hw : w ∈ probSimplex ι) : MeasureTheory.IsProbabilityMeasure (profileMeasure x w) :=
  MeasureTheory.isProbabilityMeasure_finiteProbMeasure x
    ((isWeightVec_iff_mem_probSimplex w).mpr hw)

/-- Equivalence between `MeasureTheory.IsDiscreteCoupling a b P` and
`P ∈ Matrix.transportPolytope a b`. -/
theorem isDiscreteCoupling_iff_mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    MeasureTheory.IsDiscreteCoupling a b P ↔ P ∈ Matrix.transportPolytope a b :=
  (MeasureTheory.isDiscreteCoupling_iff a b (fun i j ↦ P i j)).trans
    (by rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def])

/-- Exact representation of `TauCeti.wassersteinEDist 1` between weighted 1D finite probability
measures as `discreteOTValue` for the $|\cdot - \cdot|$ cost matrix. -/
theorem wassersteinEDist_one_finiteProbMeasure_eq_discreteOTValue {ι κ : Type*}
    [Fintype ι] [Fintype κ] {w : ι → ℝ} {v : κ → ℝ}
    (hw : w ∈ probSimplex ι) (hv : v ∈ probSimplex κ) (x : ι → ℝ) (y : κ → ℝ) :
    TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure x w)
        (MeasureTheory.finiteProbMeasure y v) =
      ENNReal.ofReal (discreteOTValue w v (Matrix.of fun i j ↦ |x i - y j|)) := by
  let C : Matrix ι κ ℝ := Matrix.of fun i j ↦ |x i - y j|
  have hsum_eq (P : Matrix ι κ ℝ) (hP0 : ∀ i j, 0 ≤ P i j) :
      (∑ i, ∑ j, ENNReal.ofReal (P i j) * edist (x i) (y j) ^ (1 : ℝ≥0∞).toReal) =
        ENNReal.ofReal (discreteOTObjective C P) := by
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist, Real.dist_eq,
      discreteOTObjective_eq_sum_mul, C, Matrix.of_apply]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hP0 i j) (abs_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hP0 i j) (abs_nonneg _)]
    exact Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_mul (hP0 i j)).symm
  refine le_antisymm ?_ ?_
  · rcases exists_isMinOn_discreteOTObjective (transportPolytope_nonempty hw hv) C with
      ⟨P, hP, _, hval⟩
    have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
      one_ne_zero ENNReal.one_ne_top x y (isDiscreteCoupling_iff_mem_transportPolytope.mpr hP)
    rw [hsum_eq P (Matrix.mem_transportPolytope.mp hP).1, ← hval] at hle
    simpa using hle
  · rcases MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq one_ne_zero
        ENNReal.one_ne_top x y ((isWeightVec_iff_mem_probSimplex w).mpr hw)
        ((isWeightVec_iff_mem_probSimplex v).mpr hv) with ⟨W, hW_dc, hW_eq⟩
    have hW_mem : Matrix.of W ∈ Matrix.transportPolytope w v :=
      isDiscreteCoupling_iff_mem_transportPolytope.mp hW_dc
    have hpow : TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure x w)
        (MeasureTheory.finiteProbMeasure y v) =
          ENNReal.ofReal (discreteOTObjective C (Matrix.of W)) := by
      simpa using hW_eq.trans (hsum_eq (Matrix.of W) hW_dc.nonneg)
    rw [hpow]
    exact ENNReal.ofReal_le_ofReal (discreteOTValue_le_of_mem C hW_mem)

/-- Real-valued exact identity `(TauCeti.wassersteinEDist 1 (finiteProbMeasure x w)
(finiteProbMeasure y v)).toReal = discreteOTValue w v |x - y|`. -/
theorem toReal_wassersteinEDist_one_finiteProbMeasure {ι κ : Type*}
    [Fintype ι] [Fintype κ] {w : ι → ℝ} {v : κ → ℝ}
    (hw : w ∈ probSimplex ι) (hv : v ∈ probSimplex κ) (x : ι → ℝ) (y : κ → ℝ) :
    (TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure x w)
        (MeasureTheory.finiteProbMeasure y v)).toReal =
      discreteOTValue w v (Matrix.of fun i j ↦ |x i - y j|) := by
  let C : Matrix ι κ ℝ := Matrix.of fun i j ↦ |x i - y j|
  rcases exists_isMinOn_discreteOTObjective (transportPolytope_nonempty hw hv) C with
    ⟨P, hP, _, hval⟩
  have hnn : 0 ≤ discreteOTValue w v C := by
    rw [hval, discreteOTObjective_eq_sum_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg ((Matrix.mem_transportPolytope.mp hP).1 i j) (by simp [C])
  rw [wassersteinEDist_one_finiteProbMeasure_eq_discreteOTValue hw hv x y,
    ENNReal.toReal_ofReal hnn]

/-- Profile-based transport cost matrix $C_{ij} = W_1(\mu_i, \nu_j)$ (`main.tex` L178, L567,
L584, L614), where $\mu_i = \sum_{i'} a_{i'} \delta_{A_{ii'}}$ and
$\nu_j = \sum_{j'} b_{j'} \delta_{B_{jj'}}$. -/
noncomputable def profileCostMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦
    (TauCeti.wassersteinEDist 1 (profileMeasure (A i) a) (profileMeasure (B j) b)).toReal

theorem profileCostMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (i : ι) (j : κ) :
    profileCostMatrix A B a b i j =
      (TauCeti.wassersteinEDist 1 (profileMeasure (A i) a) (profileMeasure (B j) b)).toReal := by
  rfl

theorem profileCostMatrix_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (i : ι) (j : κ) :
    0 ≤ profileCostMatrix A B a b i j :=
  ENNReal.toReal_nonneg

/-- For `a ∈ probSimplex ι` and `b ∈ probSimplex κ`, `profileCostMatrix A B a b i j` coincides with
the discrete 1D OT value between rows `A i` and `B j`. -/
theorem profileCostMatrix_eq_discreteOTValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex κ) (i : ι) (j : κ) :
    profileCostMatrix A B a b i j =
      discreteOTValue a b (Matrix.of fun i' j' ↦ |A i i' - B j j'|) :=
  toReal_wassersteinEDist_one_finiteProbMeasure ha hb (A i) (B j)

/-- Weighted mean-difference lower bound on 1D `TauCeti.wassersteinEDist 1`:
$|\sum_i w_i x_i - \sum_j v_j y_j| \le W_1(\mu_{x,w}, \nu_{y,v})$. -/
theorem abs_weightedMean_sub_le_wasserstein {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : ι → ℝ} {v : κ → ℝ} (hw : w ∈ probSimplex ι) (hv : v ∈ probSimplex κ)
    (x : ι → ℝ) (y : κ → ℝ) :
    |∑ i, w i * x i - ∑ j, v j * y j| ≤
      (TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure x w)
        (MeasureTheory.finiteProbMeasure y v)).toReal := by
  let C : Matrix ι κ ℝ := Matrix.of fun i j ↦ |x i - y j|
  rw [toReal_wassersteinEDist_one_finiteProbMeasure hw hv x y]
  rcases exists_isMinOn_discreteOTObjective (transportPolytope_nonempty hw hv) C with
    ⟨P, hP, _, hval⟩
  rw [hval, discreteOTObjective_eq_sum_mul]
  rcases Matrix.mem_transportPolytope.mp hP with ⟨hP0, hPm⟩
  have hmean : ∑ i, w i * x i - ∑ j, v j * y j = ∑ i, ∑ j, P i j * (x i - y j) := by
    rw [show ∑ i, ∑ j, P i j * (x i - y j) = ∑ i, ∑ j, P i j * (x i + -y j) from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      hPm.sum_sum_mul_add x (fun j ↦ -y j)]
    simp [sub_eq_add_neg]
  rw [hmean]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (hP0 i j)]; simp [C]

/-- The uniform probability vector `(1/n, ..., 1/n)` on `Fin n`. -/
noncomputable def uniformProb (n : ℕ) : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
@[simp] theorem uniformProb_apply (n : ℕ) (k : Fin n) : uniformProb n k = (n : ℝ)⁻¹ := by rfl

/-- For `0 < n`, `uniformProb n` belongs to `probSimplex (Fin n)`. -/
theorem uniformProb_mem_probSimplex {n : ℕ} (hn : 0 < n) :
    uniformProb n ∈ probSimplex (Fin n) := by
  rw [mem_probSimplex_iff]
  simp only [uniformProb_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  exact ⟨fun _ ↦ by positivity, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')⟩

/-- Bridge from `uniformProb n` to `MeasureTheory.IsWeightVec`. -/
theorem isWeightVec_uniformProb {n : ℕ} (hn : 0 < n) :
    MeasureTheory.IsWeightVec (uniformProb n) :=
  (isWeightVec_iff_mem_probSimplex _).mpr (uniformProb_mem_probSimplex hn)

/-- `MeasureTheory.finiteProbMeasure x (uniformProb n)` equals
`MeasureTheory.uniformProbMeasure x`. -/
theorem finiteProbMeasure_uniformProb_eq {n : ℕ} (x : Fin n → ℝ) :
    MeasureTheory.finiteProbMeasure x (uniformProb n) = MeasureTheory.uniformProbMeasure x := by
  rw [MeasureTheory.uniformProbMeasure_def]
  congr 1; ext _; simp [uniformProb_apply]

/-- Empirical 1D Wasserstein-1 distance $W_1(\mu, \nu)$ between uniform empirical measures
supported at `x : Fin n → ℝ` and `y : Fin m → ℝ`. -/
noncomputable def empiricalW1 {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  discreteOTValue (uniformProb n) (uniformProb m) (Matrix.of fun k l ↦ |x k - y l|)

theorem empiricalW1_def {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    empiricalW1 x y =
      discreteOTValue (uniformProb n) (uniformProb m) (Matrix.of fun k l ↦ |x k - y l|) := by rfl

/-- Exact bridge equating `TauCeti.wassersteinEDist 1` on `MeasureTheory.uniformProbMeasure` to
`ENNReal.ofReal (empiricalW1 x y)`. -/
theorem wassersteinEDist_one_uniformProbMeasure_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    TauCeti.wassersteinEDist 1 (MeasureTheory.uniformProbMeasure x)
        (MeasureTheory.uniformProbMeasure y) = ENNReal.ofReal (empiricalW1 x y) := by
  rw [← finiteProbMeasure_uniformProb_eq x, ← finiteProbMeasure_uniformProb_eq y, empiricalW1_def]
  exact wassersteinEDist_one_finiteProbMeasure_eq_discreteOTValue
    (uniformProb_mem_probSimplex hn) (uniformProb_mem_probSimplex hm) x y

/-- Real-valued exact bridge from `TauCeti.wassersteinEDist 1` on `MeasureTheory.uniformProbMeasure`
to `empiricalW1 x y`. -/
theorem toReal_wassersteinEDist_one_uniformProbMeasure {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (TauCeti.wassersteinEDist 1 (MeasureTheory.uniformProbMeasure x)
        (MeasureTheory.uniformProbMeasure y)).toReal = empiricalW1 x y := by
  rw [← finiteProbMeasure_uniformProb_eq x, ← finiteProbMeasure_uniformProb_eq y, empiricalW1_def]
  exact toReal_wassersteinEDist_one_finiteProbMeasure
    (uniformProb_mem_probSimplex hn) (uniformProb_mem_probSimplex hm) x y

private lemma sub_eq_sum_steps_of_mem_orderEmb {N : ℕ} {S : Finset ℝ} (hS : S.card = N + 1)
    {a : ℝ} (ha : a ∈ S) :
    let z := S.orderEmbOfFin hS
    a - z 0 = ∑ m : Fin N, (z m.succ - z m.castSucc) * (if z m.succ ≤ a then (1 : ℝ) else 0) := by
  intro z
  have hmem : a ∈ Set.range z := by simpa [z, Finset.range_orderEmbOfFin] using ha
  rcases hmem with ⟨p, rfl⟩
  have hiff : ∀ m : Fin N, z m.succ ≤ z p ↔ m.1 < p.1 := fun m ↦ by
    rw [z.le_iff_le]; change m.1 + 1 ≤ p.1 ↔ m.1 < p.1; omega
  have hsum : ∑ m : Fin N, (z m.succ - z m.castSucc) * (if z m.succ ≤ z p then (1 : ℝ) else 0) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 < p.1), (z m.succ - z m.castSucc) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun m ↦ ?_) fun _ _ ↦ rfl
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hiff m
  rw [hsum]
  let g : ℕ → ℝ := fun k ↦ if hk : k ≤ N then z ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  have hbij : ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 < p.1), (z m.succ - z m.castSucc) =
      ∑ k ∈ Finset.range p.1, (g (k + 1) - g k) := by
    refine Finset.sum_bij (fun m _ ↦ m.1)
      (fun _ hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.le_of_lt_succ p.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      (fun m _ ↦ ?_)
    have hk1 : m.1 + 1 ≤ N := m.2
    have hk0 : m.1 ≤ N := Nat.le_of_lt m.2
    simp [g, hk1, hk0, Fin.succ, Fin.castSucc]
    rfl
  rw [hbij, Finset.sum_range_sub g p.1]
  simp [g, Nat.le_of_lt_succ p.2]

private lemma abs_sub_eq_sum_steps_of_mem_orderEmb {N : ℕ} {S : Finset ℝ} (hS : S.card = N + 1)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    let z := S.orderEmbOfFin hS
    |a - b| = ∑ m : Fin N, (z m.succ - z m.castSucc) *
      |(if z m.succ ≤ a then (1 : ℝ) else 0) - (if z m.succ ≤ b then 1 else 0)| := by
  intro z
  have hmono_diff : ∀ {u v : ℝ}, u ∈ S → v ∈ S → u ≤ v →
      |u - v| = ∑ m : Fin N, (z m.succ - z m.castSucc) *
        |(if z m.succ ≤ u then (1 : ℝ) else 0) - (if z m.succ ≤ v then 1 else 0)| := by
    intro u v hu_in hv_in huv
    have hstep : ∀ m : Fin N,
        |(if z m.succ ≤ u then (1 : ℝ) else 0) - (if z m.succ ≤ v then 1 else 0)| =
          (if z m.succ ≤ v then (1 : ℝ) else 0) - (if z m.succ ≤ u then 1 else 0) := fun m ↦ by
      split_ifs with h1 h2
      · norm_num
      · exact absurd (h1.trans huv) h2
      · norm_num
      · norm_num
    simp_rw [hstep, mul_sub, Finset.sum_sub_distrib]
    rw [← sub_eq_sum_steps_of_mem_orderEmb hS hu_in, ← sub_eq_sum_steps_of_mem_orderEmb hS hv_in,
      abs_of_nonpos (sub_nonpos.mpr huv)]
    ring
  rcases le_total a b with hab | hba
  · exact hmono_diff ha hb hab
  · rw [abs_sub_comm]
    simpa only [abs_sub_comm] using hmono_diff hb ha hba

private lemma sum_abs_sub_monotone_indicator {n : ℕ} {u v : Fin n → ℝ}
    (hu : Monotone u) (hv : Monotone v) (hu01 : ∀ k, u k = 0 ∨ u k = 1)
    (hv01 : ∀ k, v k = 0 ∨ v k = 1) :
    ∑ k, |u k - v k| = |∑ k, u k - ∑ k, v k| := by
  have htrich : (∀ k, u k ≤ v k) ∨ (∀ k, v k ≤ u k) := by
    by_cases hex : ∃ k₀, v k₀ < u k₀
    · right
      rcases hex with ⟨k₀, hk₀⟩
      have hu0 : u k₀ = 1 := (hu01 k₀).resolve_left fun h ↦ by
        rcases hv01 k₀ with hv0 | hv1 <;> linarith
      have hv0 : v k₀ = 0 := (hv01 k₀).resolve_right fun h ↦ by linarith
      intro k
      rcases le_total k₀ k with hk | hk
      · have : u k = 1 := le_antisymm ((hu01 k).elim (· ▸ zero_le_one) le_of_eq)
          (hu0 ▸ hu hk)
        rcases hv01 k with h | h <;> linarith
      · have hv_nonneg : 0 ≤ v k := (hv01 k).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ zero_le_one)
        have : v k = 0 := le_antisymm (hv0 ▸ hv hk) hv_nonneg
        rcases hu01 k with h | h <;> linarith
    · left; push Not at hex; exact hex
  rcases htrich with huv | hvu
  · rw [Finset.sum_congr rfl fun k _ ↦ abs_of_nonpos (sub_nonpos.mpr (huv k)),
      abs_of_nonpos (sub_nonpos.mpr (Finset.sum_le_sum fun k _ ↦ huv k))]
    simp [Finset.sum_sub_distrib]
  · rw [Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (sub_nonneg.mpr (hvu k)),
      abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun k _ ↦ hvu k)),
      Finset.sum_sub_distrib]

private lemma discreteOTValue_uniformZero (C : Matrix (Fin 0) (Fin 0) ℝ) :
    discreteOTValue (uniformProb 0) (uniformProb 0) C = 0 := by
  have hne : (Matrix.transportPolytope (uniformProb 0) (uniformProb 0)).Nonempty :=
    ⟨0, mem_transportPolytope_iff_mulVec_one.mpr
      ⟨fun i ↦ Fin.elim0 i, funext fun i ↦ Fin.elim0 i, funext fun i ↦ Fin.elim0 i⟩⟩
  rcases exists_isMinOn_discreteOTObjective hne C with ⟨P, _, _, hval⟩
  rw [hval, discreteOTObjective_eq_sum_mul]; simp

/-- Exact sorted $\ell_1$ formula $W_1(\mu_x, \mu_y) = \frac{1}{n} \sum_{k=1}^n |x_k - y_k|$
for monotone sequences `x, y : Fin n → ℝ` (Appendix B). -/
theorem empiricalW1_eq_l1_of_monotone {n : ℕ} {x y : Fin n → ℝ}
    (hx : Monotone x) (hy : Monotone y) :
    empiricalW1 x y = (n : ℝ)⁻¹ * ∑ k, |x k - y k| := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [empiricalW1_def, discreteOTValue_uniformZero]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hle : empiricalW1 x y ≤ (n : ℝ)⁻¹ * ∑ k, |x k - y k| := by
    let C : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l ↦ |x k - y l|
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l ↦ if k = l then (n : ℝ)⁻¹ else 0
    have hP : P ∈ Matrix.transportPolytope (uniformProb n) (uniformProb n) := by
      rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
      refine ⟨fun k l ↦ by dsimp [P]; split_ifs <;> positivity, fun k ↦ ?_, fun l ↦ ?_⟩
      · simp [P, uniformProb_apply]
      · simp [P, uniformProb_apply]
    refine (discreteOTValue_le_of_mem C hP).trans_eq ?_
    rw [discreteOTObjective_eq_sum_mul]
    simp [P, C, ← Finset.mul_sum]
  refine le_antisymm hle ?_
  have hne : (Matrix.transportPolytope (uniformProb n) (uniformProb n)).Nonempty :=
    transportPolytope_nonempty (uniformProb_mem_probSimplex hn) (uniformProb_mem_probSimplex hn)
  rcases exists_isMinOn_discreteOTObjective hne (Matrix.of fun k l ↦ |x k - y l|) with
    ⟨P, hP, _, hval⟩
  rw [empiricalW1_def, hval, discreteOTObjective_eq_sum_mul]
  let S : Finset ℝ := Finset.univ.image x ∪ Finset.univ.image y
  have hSne : S.Nonempty := ⟨x ⟨0, hn⟩, Finset.mem_union_left _
    (Finset.mem_image_of_mem x (Finset.mem_univ _))⟩
  obtain ⟨N, hS⟩ := Nat.exists_eq_succ_of_ne_zero hSne.card_pos.ne'
  let z := S.orderEmbOfFin hS
  have hxS : ∀ k, x k ∈ S := fun k ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ k))
  have hyS : ∀ l, y l ∈ S := fun l ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ l))
  let indX : Fin N → Fin n → ℝ := fun m k ↦ if z m.succ ≤ x k then 1 else 0
  let indY : Fin N → Fin n → ℝ := fun m l ↦ if z m.succ ≤ y l then 1 else 0
  have hstep_bd : ∀ m : Fin N,
      (n : ℝ)⁻¹ * ∑ k, |indX m k - indY m k| ≤ ∑ k, ∑ l, P k l * |indX m k - indY m l| := by
    intro m
    have hindX_mono : Monotone (indX m) := fun i j hij ↦ by
      dsimp [indX]; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans (hx hij)) h2
      · exact zero_le_one
      · exact le_rfl
    have hindY_mono : Monotone (indY m) := fun i j hij ↦ by
      dsimp [indY]; split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans (hy hij)) h2
      · exact zero_le_one
      · exact le_rfl
    rw [sum_abs_sub_monotone_indicator hindX_mono hindY_mono
      (fun k ↦ by dsimp [indX]; split_ifs <;> simp)
      (fun l ↦ by dsimp [indY]; split_ifs <;> simp)]
    rcases Matrix.mem_transportPolytope.mp hP with ⟨hP0, hPm⟩
    have hdiff : (n : ℝ)⁻¹ * (∑ k, indX m k - ∑ l, indY m l) =
        ∑ k, ∑ l, P k l * (indX m k - indY m l) := by
      have hlin := hPm.sum_sum_mul_add (indX m) (fun l ↦ -indY m l)
      have heq : ∑ k, ∑ l, P k l * (indX m k - indY m l) =
          ∑ k, ∑ l, P k l * (indX m k + -indY m l) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq, hlin]
      simp [uniformProb_apply, ← Finset.mul_sum, sub_eq_add_neg, mul_add]
    rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), ← abs_mul, hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [abs_mul, abs_of_nonneg (hP0 k l)]
  have hsum_step : (n : ℝ)⁻¹ * ∑ k, |x k - y k| =
      ∑ m : Fin N, (z m.succ - z m.castSucc) * ((n : ℝ)⁻¹ * ∑ k, |indX m k - indY m k|) := by
    simp_rw [abs_sub_eq_sum_steps_of_mem_orderEmb hS (hxS _) (hyS _)]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (n : ℝ)⁻¹ (z m.succ - z m.castSucc), mul_assoc]
  have hrhs_step : ∑ k, ∑ l, P k l * (Matrix.of fun k l ↦ |x k - y l|) k l =
      ∑ m : Fin N, (z m.succ - z m.castSucc) *
        (∑ k, ∑ l, P k l * |indX m k - indY m l|) := by
    simp only [Matrix.of_apply]
    simp_rw [abs_sub_eq_sum_steps_of_mem_orderEmb hS (hxS _) (hyS _), Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ l : Fin n, ∑ k : Fin n, ∑ m : Fin N,
        P k l * ((z m.succ - z m.castSucc) * |indX m k - indY m l|)) =
        ∑ l : Fin n, ∑ m : Fin N, ∑ k : Fin n,
          P k l * ((z m.succ - z m.castSucc) * |indX m k - indY m l|) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_step, hrhs_step]
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hstep_bd m) ?_
  exact sub_nonneg.mpr (z.monotone (Fin.castSucc_le_succ m))

/-- Exact sorted $\ell_1$ formula $W_1(\mu_x, \mu_y) = \frac{1}{n} \sum_{k=1}^n |x_{\sigma(k)} -
y_{\tau(k)}|$ via `Tuple.sort` (Appendix B). -/
theorem empiricalW1_eq_sorted_l1 {n : ℕ} (x y : Fin n → ℝ) :
    empiricalW1 x y = (n : ℝ)⁻¹ * ∑ k, |x (Tuple.sort x k) - y (Tuple.sort y k)| := by
  let σ := Tuple.sort x; let τ := Tuple.sort y
  have hrew : empiricalW1 x y = empiricalW1 (x ∘ σ) (y ∘ τ) := by
    have hL (u v : Fin n → ℝ) (α β : Equiv.Perm (Fin n)) :
        discreteOTValue (uniformProb n) (uniformProb n)
            (Matrix.of fun k l ↦ |u (α k) - v (β l)|) ≤
          discreteOTValue (uniformProb n) (uniformProb n) (Matrix.of fun k l ↦ |u k - v l|) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [discreteOTValue_uniformZero]
      have hne := transportPolytope_nonempty (uniformProb_mem_probSimplex (Nat.pos_of_ne_zero hn0))
        (uniformProb_mem_probSimplex (Nat.pos_of_ne_zero hn0))
      rcases exists_isMinOn_discreteOTObjective hne (Matrix.of fun k l ↦ |u k - v l|) with
        ⟨P, hP, _, hval⟩
      rw [hval, discreteOTObjective_eq_sum_mul]
      let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k l ↦ P (α k) (β l)
      have hQ : Q ∈ Matrix.transportPolytope (uniformProb n) (uniformProb n) := by
        rcases Matrix.mem_transportPolytope.mp hP with ⟨hP0, hPm⟩
        rw [Matrix.hasMarginals_def] at hPm
        rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
        refine ⟨fun k l ↦ hP0 (α k) (β l), fun k ↦ ?_, fun l ↦ ?_⟩
        · simpa [Q, uniformProb_apply] using
            (Equiv.sum_comp β (fun l' ↦ P (α k) l')).trans (hPm.1 (α k))
        · simpa [Q, uniformProb_apply] using
            (Equiv.sum_comp α (fun k' ↦ P k' (β l))).trans (hPm.2 (β l))
      refine (discreteOTValue_le_of_mem _ hQ).trans_eq ?_
      rw [discreteOTObjective_eq_sum_mul]
      simpa [Q] using (Equiv.sum_comp α fun k ↦ ∑ l, P k (β l) * |u k - v (β l)|).trans
        (Finset.sum_congr rfl fun k _ ↦ Equiv.sum_comp β fun l ↦ P k l * |u k - v l|)
    rw [empiricalW1_def, empiricalW1_def]
    refine le_antisymm ?_ (hL x y σ τ)
    have h1 := hL (x ∘ σ) (y ∘ τ) σ.symm τ.symm
    simpa [Function.comp_apply, Equiv.apply_symm_apply] using h1
  rw [hrew]
  exact empiricalW1_eq_l1_of_monotone (Tuple.monotone_sort x) (Tuple.monotone_sort y)

/-- Canonical `TauCeti.wassersteinEDist 1` sorted $\ell_1$ formula on `uniformProbMeasure`. -/
theorem toReal_wassersteinEDist_one_uniformProbMeasure_eq_sorted_l1 {n : ℕ} (hn : 0 < n)
    (x y : Fin n → ℝ) :
    (TauCeti.wassersteinEDist 1 (MeasureTheory.uniformProbMeasure x)
        (MeasureTheory.uniformProbMeasure y)).toReal =
      (n : ℝ)⁻¹ * ∑ k, |x (Tuple.sort x k) - y (Tuple.sort y k)| := by
  rw [toReal_wassersteinEDist_one_uniformProbMeasure hn hn, empiricalW1_eq_sorted_l1]

/-! ### 3. Refined Simultaneous Clustering (RSC), K-Means, and Full Algorithm 1 -/

/-- Cluster-membership indicator matrix $M \in \{0, 1\}^{\iota \times \gamma}$. -/
def clusterIndicatorMatrix {ι γ : Type*} [DecidableEq γ] (c : ι → γ) : Matrix ι γ ℝ :=
  Matrix.of fun i g ↦ if c i = g then 1 else 0

@[simp]
theorem clusterIndicatorMatrix_apply {ι γ : Type*} [DecidableEq γ] (c : ι → γ)
    (i : ι) (g : γ) : clusterIndicatorMatrix c i g = if c i = g then 1 else 0 := by rfl

/-- Gram factorization $\pi_{\mathsf{switch}} = M M^\top$ of the switch matrix. -/
theorem switchMatrix_eq_indicator_mul_transpose {ι γ : Type*} [Fintype γ] [DecidableEq γ]
    (c : ι → γ) :
    switchMatrix c = clusterIndicatorMatrix c * (clusterIndicatorMatrix c)ᵀ := by
  ext i j
  rw [switchMatrix_def, Matrix.mul_apply]
  simp only [clusterIndicatorMatrix_apply, Matrix.transpose_apply]
  have hterm : ∀ g : γ,
      (if c i = g then (1 : ℝ) else 0) * (if c j = g then 1 else 0) =
        if g = c i then (if c i = c j then 1 else 0) else 0 := fun g ↦ by
    by_cases h : g = c i
    · subst h; simp [eq_comm]
    · simp [Ne.symm h, h]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `switchMatrix c` is positive semidefinite for any cluster map `c` on a finite index type. -/
theorem posSemidef_switchMatrix {ι α : Type*} [Finite ι] (c : ι → α) :
    (switchMatrix c).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  let s : Finset α := Finset.univ.image c
  let c' : ι → s := fun i ↦ ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
  have hsw : switchMatrix c = switchMatrix c' := by
    ext i j; simp only [switchMatrix_def, Subtype.ext_iff, c']
  rw [hsw, switchMatrix_eq_indicator_mul_transpose c',
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose (clusterIndicatorMatrix c')

/-- Multiplying by `switchMatrix c` removes precisely all cross-cluster edges from
`similarityGraph K`. -/
theorem similarityGraph_refinedSimilarity_adj {ι α : Type*} {K : Matrix ι ι ℝ}
    (hK : K.IsSymm) (c : ι → α) (i j : ι) :
    (similarityGraph (refinedSimilarity K c)).Adj i j ↔
      (similarityGraph K).Adj i j ∧ c i = c j := by
  classical
  rw [similarityGraph_adj_of_isSymm (isSymm_refinedSimilarity hK c),
    similarityGraph_adj_of_isSymm hK, refinedSimilarity_apply]
  by_cases hcij : c i = c j <;> simp [hcij]

/-- When `c` is constant on connected components of `similarityGraph K`, RSC refinement leaves a
symmetric nonnegative similarity matrix `K` unchanged. -/
theorem refinedSimilarity_eq_self_of_isBlockConstant {ι α : Type*} {r : ℕ}
    {K : Matrix ι ι ℝ} (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix)
    {A : Fin r → Finset ι} (hA : IsComponentPartition (similarityGraph K) A)
    {c : ι → α} (hc : IsBlockConstant A c) :
    refinedSimilarity K c = K := by
  classical
  ext i j
  rw [refinedSimilarity_apply]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hpos : 0 < K i j
    · have hadj : (similarityGraph K).Adj i j :=
        (similarityGraph_adj_of_isSymm hKsym i j).mpr ⟨hij, hpos⟩
      simp [(hA.isBlockConstant_iff_reachable c).mp hc i j hadj.reachable]
    · simp [le_antisymm (not_lt.mp hpos) (hKnn i j)]

/-- Row vectors of `M : Matrix ι d ℝ` embedded into `EuclideanSpace ℝ d`. -/
def rowPoints {ι d : Type*} (M : Matrix ι d ℝ) : ι → EuclideanSpace ℝ d :=
  fun i ↦ WithLp.toLp 2 (M i)

@[simp]
theorem rowPoints_apply {ι d : Type*} (M : Matrix ι d ℝ) (i : ι) :
    rowPoints M i = WithLp.toLp 2 (M i) := by rfl

/-- Within-cluster sum of squares objective of a `k`-cluster assignment `assign : ι → Fin k` with
optimal empirical centroids `(voronoiCluster Finset.univ assign c).centroid ℝ x`
(`PaperLib/Statistics/Clustering/KMeans.lean`). -/
noncomputable def assignmentWCSS {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (x : ι → E) (assign : ι → Fin k) : ℝ :=
  ProbabilityTheory.partitionWCSS Finset.univ
    (ProbabilityTheory.voronoiCluster Finset.univ assign) x
    (fun c ↦ (ProbabilityTheory.voronoiCluster Finset.univ assign c).centroid ℝ x)

/-- Existence of a globally WCSS-optimal `k`-means clustering assignment over all partitions of `ι`
into `k` clusters and all center configurations `μ : Fin k → E`. -/
theorem exists_optimalKMeansAssignment {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) (x : ι → E) :
    ∃ assign : ι → Fin k,
      ∀ K : Fin k → Finset ι,
        ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K →
        ∀ μ : Fin k → E,
          assignmentWCSS x assign ≤ ProbabilityTheory.partitionWCSS Finset.univ K x μ := by
  classical
  have hne : (Finset.univ : Finset (ι → Fin k)).Nonempty := ⟨fun _ ↦ ⟨0, hk⟩, Finset.mem_univ _⟩
  rcases Finset.univ.exists_min_image (assignmentWCSS x) hne with ⟨assign, _, hmin⟩
  refine ⟨assign, fun K hK μ ↦ ?_⟩
  let assignK : ι → Fin k := fun i ↦ Classical.choose (hK.exists_mem_of_mem (Finset.mem_univ i))
  have hpart : ∀ c : Fin k, ProbabilityTheory.voronoiCluster Finset.univ assignK c = K c := by
    intro c
    ext i
    rw [ProbabilityTheory.mem_voronoiCluster_iff]
    constructor
    · rintro ⟨_, rfl⟩
      exact (Classical.choose_spec (hK.exists_mem_of_mem (Finset.mem_univ i))).2
    · intro hic
      refine ⟨Finset.mem_univ i, ?_⟩
      have hspec := (Classical.choose_spec (hK.exists_mem_of_mem (Finset.mem_univ i))).2
      by_contra hne_c
      exact Finset.disjoint_left.mp
        (hK.disjoint (Finset.mem_univ (assignK i)) (Finset.mem_univ c) hne_c) hspec hic
  have hmin_assign : assignmentWCSS x assign ≤ assignmentWCSS x assignK :=
    hmin assignK (Finset.mem_univ assignK)
  have heq : assignmentWCSS x assignK =
      ProbabilityTheory.partitionWCSS Finset.univ K x (fun c ↦ (K c).centroid ℝ x) := by
    have hpart_fun : ProbabilityTheory.voronoiCluster Finset.univ assignK = K := funext hpart
    simp only [assignmentWCSS, hpart_fun]
  exact hmin_assign.trans
    (heq.le.trans (ProbabilityTheory.partitionWCSS_centroid_le Finset.univ K x μ))

/-- Canonical WCSS-optimal `k`-means cluster assignment for `x : ι → E` (`0 < k`). -/
noncomputable def optimalKMeansAssignment {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) (x : ι → E) :
    ι → Fin k :=
  Classical.choose (exists_optimalKMeansAssignment hk x)

/-- Canonical WCSS-optimal `k`-means cluster partition `Fin k → Finset ι`. -/
noncomputable def optimalKMeansPartition {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) (x : ι → E) :
    Fin k → Finset ι :=
  ProbabilityTheory.voronoiCluster Finset.univ (optimalKMeansAssignment hk x)

theorem optimalKMeansPartition_isClusterPartition {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) (x : ι → E) :
    ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ
      (optimalKMeansPartition hk x) :=
  ProbabilityTheory.isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _

theorem optimalKMeansAssignment_le_partitionWCSS {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k) (x : ι → E)
    {K : Fin k → Finset ι}
    (hK : ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K) (μ : Fin k → E) :
    assignmentWCSS x (optimalKMeansAssignment hk x) ≤
      ProbabilityTheory.partitionWCSS Finset.univ K x μ :=
  Classical.choose_spec (exists_optimalKMeansAssignment hk x) K hK μ

/-- Step 3 of Algorithm 1 (`alg:RSC`): `k'`-means cluster assignment on rows of `π*`. -/
noncomputable def rscStep3RowCluster {n m k' : ℕ} (hk' : 0 < k')
    (lamX lamY lam : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ)
    (K_X : Matrix (Fin n) (Fin n) ℝ) (K_Y : Matrix (Fin m) (Fin m) ℝ) :
    Fin n → Fin k' :=
  optimalKMeansAssignment hk'
    (rowPoints (lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian K_Y.outLaplacian))

/-- Step 3 of Algorithm 1 (`alg:RSC`): `k'`-means cluster assignment on columns of `π*`. -/
noncomputable def rscStep3ColCluster {n m k' : ℕ} (hk' : 0 < k')
    (lamX lamY lam : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ)
    (K_X : Matrix (Fin n) (Fin n) ℝ) (K_Y : Matrix (Fin m) (Fin m) ℝ) :
    Fin m → Fin k' :=
  optimalKMeansAssignment hk'
    (rowPoints (lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian K_Y.outLaplacian)ᵀ)

/-- Steps 1–5 of Algorithm 1 (`alg:RSC`): solve LapOT, apply `k'`-means clustering to the rows and
columns of `π*` (`\eqref{eq:switch_X}`, `\eqref{eq:switch_Y}`), refine `K_X, K_Y`, and return the
refined Laplacians `(L̃_X, L̃_Y)`. -/
noncomputable def rscRefinedLaplacians {n m k' : ℕ} (hk' : 0 < k')
    (lamX lamY lam : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ)
    (K_X : Matrix (Fin n) (Fin n) ℝ) (K_Y : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ :=
  let cX := rscStep3RowCluster hk' lamX lamY lam a b C K_X K_Y
  let cY := rscStep3ColCluster hk' lamX lamY lam a b C K_X K_Y
  ((refinedSimilarity K_X cX).outLaplacian, (refinedSimilarity K_Y cY).outLaplacian)

/-- Well-posedness of the LapOT subproblem in Step 2 of Algorithm 1. -/
theorem lapOTMinimizer_outLaplacian_mem_and_isMinOn {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY)
    (hlam : 0 < lam) {a : ι → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι κ ℝ) {K_X : Matrix ι ι ℝ} {K_Y : Matrix κ κ ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix) :
    let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian K_Y.outLaplacian
    P ∈ Matrix.transportPolytope a b ∧
      IsMinOn (lapOTObjective lamX lamY lam C K_X.outLaplacian K_Y.outLaplacian)
        (Matrix.transportPolytope a b) P :=
  ⟨lapOTMinimizer_mem hlamX hlamY hlam hne C (posSemidef_outLaplacian hKXsym hKXnn)
      (posSemidef_outLaplacian hKYsym hKYnn),
    isMinOn_lapOTMinimizer hlamX hlamY hlam hne C (posSemidef_outLaplacian hKXsym hKXnn)
      (posSemidef_outLaplacian hKYsym hKYnn)⟩

/-- Soundness of Steps 1–5 of Algorithm 1 under admissible LapOT parameters (`0 ≤ lamX, lamY`,
`0 < lam`, nonempty polytope): LapOT solves the Step 2 subproblem and the refined Laplacians are
symmetric and PSD. -/
theorem rscRefinedLaplacians_isSymm_and_posSemidef {n m k' : ℕ} (hk' : 0 < k')
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) (Fin m) ℝ) {K_X : Matrix (Fin n) (Fin n) ℝ} {K_Y : Matrix (Fin m) (Fin m) ℝ}
    (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix) :
    let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian K_Y.outLaplacian
    let L := rscRefinedLaplacians hk' lamX lamY lam a b C K_X K_Y
    P ∈ Matrix.transportPolytope a b ∧
      IsMinOn (lapOTObjective lamX lamY lam C K_X.outLaplacian K_Y.outLaplacian)
        (Matrix.transportPolytope a b) P ∧
      L.1.IsSymm ∧ L.1.PosSemidef ∧ L.2.IsSymm ∧ L.2.PosSemidef := by
  have hP := lapOTMinimizer_outLaplacian_mem_and_isMinOn hlamX hlamY hlam hne C
    hKXsym hKXnn hKYsym hKYnn
  exact ⟨hP.1, hP.2, (Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_refinedSimilarity hKXsym _),
    posSemidef_outLaplacian_refinedSimilarity hKXsym hKXnn _,
    (Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_refinedSimilarity hKYsym _),
    posSemidef_outLaplacian_refinedSimilarity hKYsym hKYnn _⟩

/-- Spectral embedding `Φ_k : Matrix (Fin n) (Fin k) ℝ` formed by the first `k` ascending
eigenvectors of a symmetric Laplacian `L`. -/
noncomputable def spectralClusterEmbedding {n k : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) (hkn : k ≤ n) : Matrix (Fin n) (Fin k) ℝ :=
  spectralSubmatrix (exists_isAscendingEigenDecomp hL).choose hkn

/-- Spectral eigenvalues `μ : Fin n → ℝ` chosen for `spectralClusterEmbedding hL`. -/
noncomputable def spectralClusterEigenvalues {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) : Fin n → ℝ :=
  (exists_isAscendingEigenDecomp hL).choose_spec.choose

theorem spectralClusterEmbedding_isAscendingEigenDecomp {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) :
    IsAscendingEigenDecomp L (exists_isAscendingEigenDecomp hL).choose
      (spectralClusterEigenvalues hL) :=
  (exists_isAscendingEigenDecomp hL).choose_spec.choose_spec

/-- `spectralClusterEmbedding hL hkn` attains the Rayleigh-Fan spectral trace minimum. -/
theorem rowLaplacianQuad_spectralClusterEmbedding_eq {n k : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) (hkn : k ≤ n) :
    rowLaplacianQuad L (spectralClusterEmbedding hL hkn) =
      ∑ j : Fin k, spectralClusterEigenvalues hL (Fin.castLE hkn j) :=
  rowLaplacianQuad_spectralSubmatrix (spectralClusterEmbedding_isAscendingEigenDecomp hL) hkn

/-- `spectralClusterEmbedding hL hkn` minimizes `rowLaplacianQuad L Q` over all matrices `Q` with
orthonormal columns (`Qᵀ * Q = 1`). -/
theorem rowLaplacianQuad_spectralClusterEmbedding_le {n k : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) (hkn : k ≤ n) {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) :
    rowLaplacianQuad L (spectralClusterEmbedding hL hkn) ≤ rowLaplacianQuad L Q :=
  (rowLaplacianQuad_spectralClusterEmbedding_eq hL hkn).trans_le
    (sum_eigenvalues_le_rowLaplacianQuad_of_orthonormal
      (spectralClusterEmbedding_isAscendingEigenDecomp hL) hkn hQ)

/-- Step 6 spectral clustering: `k`-means partition of the rows of `spectralClusterEmbedding`. -/
noncomputable def spectralClusteringPartition {n k : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsSymm) (hk_pos : 0 < k) (hkn : k ≤ n) : Fin k → Finset (Fin n) :=
  optimalKMeansPartition hk_pos (rowPoints (spectralClusterEmbedding hL hkn))

/-- Full 6-step Algorithm 1 (`alg:RSC`, Refined Simultaneous Clustering): solves Step 2 LapOT,
clusters rows and columns into `k'` groups (Step 3), builds refined similarity graphs and
Laplacians (Steps 4–5), and applies `k`-cluster spectral clustering to `L̃_X` and `L̃_Y` (Step 6)
to output the final `k`-cluster partitions of `Fin n` and `Fin m`. -/
noncomputable def rscAlgorithm {n m k' k : ℕ} (hk' : 0 < k') (hk_pos : 0 < k)
    (hkn : k ≤ n) (hkm : k ≤ m) {K_X : Matrix (Fin n) (Fin n) ℝ} (hKXsym : K_X.IsSymm)
    {K_Y : Matrix (Fin m) (Fin m) ℝ} (hKYsym : K_Y.IsSymm)
    (lamX lamY lam : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) (C : Matrix (Fin n) (Fin m) ℝ) :
    (Fin k → Finset (Fin n)) × (Fin k → Finset (Fin m)) :=
  let L := rscRefinedLaplacians hk' lamX lamY lam a b C K_X K_Y
  have hLX : L.1.IsSymm :=
    (Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_refinedSimilarity hKXsym _)
  have hLY : L.2.IsSymm :=
    (Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_refinedSimilarity hKYsym _)
  (spectralClusteringPartition hLX hk_pos hkn, spectralClusteringPartition hLY hk_pos hkm)

/-- Complete soundness theorem for all 6 steps of Algorithm 1 (`alg:RSC`): under admissible LapOT
hyperparameters and symmetric nonnegative similarity matrices, (i) Step 2 yields the unique
LapOT minimizer `π*`, (ii) Step 3 yields WCSS-optimal `k'`-cluster partitions on rows and columns
of `π*` and PSD switch matrices, (iii) Steps 4–5 produce symmetric nonnegative refined similarities
and symmetric PSD refined Laplacians `(L̃_X, L̃_Y)`, and (iv) Step 6 produces ascending eigenbases
minimizing the spectral ratio-cut relaxation trace bound and WCSS-optimal final `k`-cluster
partitions `(clustersX, clustersY)`. -/
theorem rscAlgorithm_spec {n m k' k : ℕ} (hk' : 0 < k') (hk_pos : 0 < k)
    (hkn : k ≤ n) (hkm : k ≤ m)
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : Fin n → ℝ} {b : Fin m → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix (Fin n) (Fin m) ℝ)
    {K_X : Matrix (Fin n) (Fin n) ℝ} (hKXsym : K_X.IsSymm) (hKXnn : K_X.IsNonnegWeightMatrix)
    {K_Y : Matrix (Fin m) (Fin m) ℝ} (hKYsym : K_Y.IsSymm) (hKYnn : K_Y.IsNonnegWeightMatrix) :
    let P := lapOTMinimizer lamX lamY lam a b C K_X.outLaplacian K_Y.outLaplacian
    let cX := rscStep3RowCluster hk' lamX lamY lam a b C K_X K_Y
    let cY := rscStep3ColCluster hk' lamX lamY lam a b C K_X K_Y
    let L := rscRefinedLaplacians hk' lamX lamY lam a b C K_X K_Y
    let res := rscAlgorithm hk' hk_pos hkn hkm hKXsym hKYsym lamX lamY lam a b C
    P ∈ Matrix.transportPolytope a b ∧
      IsMinOn (lapOTObjective lamX lamY lam C K_X.outLaplacian K_Y.outLaplacian)
        (Matrix.transportPolytope a b) P ∧
      (∀ K : Fin k' → Finset (Fin n),
        ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K →
        ∀ μ : Fin k' → EuclideanSpace ℝ (Fin m),
          assignmentWCSS (rowPoints P) cX ≤
            ProbabilityTheory.partitionWCSS Finset.univ K (rowPoints P) μ) ∧
      (∀ K : Fin k' → Finset (Fin m),
        ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K →
        ∀ μ : Fin k' → EuclideanSpace ℝ (Fin n),
          assignmentWCSS (rowPoints Pᵀ) cY ≤
            ProbabilityTheory.partitionWCSS Finset.univ K (rowPoints Pᵀ) μ) ∧
      (switchMatrix cX).PosSemidef ∧ (switchMatrix cY).PosSemidef ∧
      L.1.IsSymm ∧ L.1.PosSemidef ∧ L.2.IsSymm ∧ L.2.PosSemidef ∧
      ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ res.1 ∧
      ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ res.2 ∧
      (∀ hLX : L.1.IsSymm,
        (∀ Q : Matrix (Fin n) (Fin k) ℝ, Qᵀ * Q = 1 →
          rowLaplacianQuad L.1 (spectralClusterEmbedding hLX hkn) ≤ rowLaplacianQuad L.1 Q) ∧
        (∀ K : Fin k → Finset (Fin n),
          ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K →
          ∀ μ : Fin k → EuclideanSpace ℝ (Fin k),
            ProbabilityTheory.partitionWCSS Finset.univ res.1
                (rowPoints (spectralClusterEmbedding hLX hkn))
                (fun c ↦ (res.1 c).centroid ℝ (rowPoints (spectralClusterEmbedding hLX hkn))) ≤
              ProbabilityTheory.partitionWCSS Finset.univ K
                (rowPoints (spectralClusterEmbedding hLX hkn)) μ)) ∧
      (∀ hLY : L.2.IsSymm,
        (∀ Q : Matrix (Fin m) (Fin k) ℝ, Qᵀ * Q = 1 →
          rowLaplacianQuad L.2 (spectralClusterEmbedding hLY hkm) ≤ rowLaplacianQuad L.2 Q) ∧
        (∀ K : Fin k → Finset (Fin m),
          ProbabilityTheory.IsClusterPartition Finset.univ Finset.univ K →
          ∀ μ : Fin k → EuclideanSpace ℝ (Fin k),
            ProbabilityTheory.partitionWCSS Finset.univ res.2
                (rowPoints (spectralClusterEmbedding hLY hkm))
                (fun c ↦ (res.2 c).centroid ℝ (rowPoints (spectralClusterEmbedding hLY hkm))) ≤
              ProbabilityTheory.partitionWCSS Finset.univ K
                (rowPoints (spectralClusterEmbedding hLY hkm)) μ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (lapOTMinimizer_outLaplacian_mem_and_isMinOn hlamX hlamY hlam hne C
      hKXsym hKXnn hKYsym hKYnn).1
  · exact (lapOTMinimizer_outLaplacian_mem_and_isMinOn hlamX hlamY hlam hne C
      hKXsym hKXnn hKYsym hKYnn).2
  · intro K hK μ; exact optimalKMeansAssignment_le_partitionWCSS hk' _ hK μ
  · intro K hK μ; exact optimalKMeansAssignment_le_partitionWCSS hk' _ hK μ
  · exact posSemidef_switchMatrix _
  · exact posSemidef_switchMatrix _
  · exact (Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_refinedSimilarity hKXsym _)
  · exact posSemidef_outLaplacian_refinedSimilarity hKXsym hKXnn _
  · exact (Matrix.isSymm_outLaplacian_iff _).mpr (isSymm_refinedSimilarity hKYsym _)
  · exact posSemidef_outLaplacian_refinedSimilarity hKYsym hKYnn _
  · exact optimalKMeansPartition_isClusterPartition hk_pos _
  · exact optimalKMeansPartition_isClusterPartition hk_pos _
  · intro hLX
    refine ⟨fun Q hQ ↦ rowLaplacianQuad_spectralClusterEmbedding_le hLX hkn hQ, fun K hK μ ↦ ?_⟩
    exact optimalKMeansAssignment_le_partitionWCSS hk_pos
      (rowPoints (spectralClusterEmbedding hLX hkn)) hK μ
  · intro hLY
    refine ⟨fun Q hQ ↦ rowLaplacianQuad_spectralClusterEmbedding_le hLY hkm hQ, fun K hK μ ↦ ?_⟩
    exact optimalKMeansAssignment_le_partitionWCSS hk_pos
      (rowPoints (spectralClusterEmbedding hLY hkm)) hK μ

end Papers.arxiv_2607_16178
