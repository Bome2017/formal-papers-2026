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

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.Data.Matrix.EntropicTransport

/-!
# Core Objectives and Convexity for Laplacian Optimal Transport

This module formalizes the probability-simplex, Shannon-entropy, entropic optimal transport, and
Laplacian Optimal Transport (LapOT) objectives and well-posedness results of Sections 1, 2.1, and
2.2 of Gabriel Samberg, YoonHaeng Hur, Yuehaw Khoo, and Nir Sharon, *"Cluster-Aware Matching via
Laplacian Optimal Transport"*, `arXiv:2607.16178v1`, under standard Lean axioms.

## Main declarations

- **Probability simplex and Shannon entropy**:
  `probSimplex`, `vecEntropy`, `matrixEntropy`, `concaveOn_matrixEntropy`,
  `strictConcaveOn_matrixEntropy`.
- **Coupling polytope and entropic optimal transport**:
  `isCompact_transportPolytope`, `convex_transportPolytope`, `mem_transportPolytope_iff_mulVec_one`,
  `entropicOTObjective`, `entropicOTValue`, `entropicTransportObjective_eq_entropicOTObjective_add`,
  `exists_isMinOn_entropicOTObjective`, `entropicOTValue_le_of_mem`.
- **Laplacian regularization and LapOT**:
  `rowLaplacianQuad`, `colLaplacianQuad`, `rowLaplacianQuad_outLaplacian_eq_half_sum`,
  `colLaplacianQuad_outLaplacian_eq_half_sum`, `lapOTQuadObjective`, `lapOTObjective`,
  `lapOTValue`, `strictConvexOn_lapOTObjective`, `existsUnique_isMinOn_lapOTObjective`,
  `lapOTMinimizer`.

## Source correspondence

- Notation (`main.tex` L154–156): `probSimplex`, `vecEntropy`, `matrixEntropy`,
  `Matrix.transportPolytope`.
- Section `\ref{sec:preliminaries}` (`main.tex` L180–189, `\eqref{eq:entropic_ot}`):
  `entropicOTObjective`, `entropicOTValue`.
- Section `\ref{sec:lapot}` (`main.tex` L211–235, `\eqref{eq:laplacian_terms}`,
  `\eqref{eq:LapOT}`): `rowLaplacianQuad`, `colLaplacianQuad`,
  `rowLaplacianQuad_outLaplacian_eq_half_sum`, `colLaplacianQuad_outLaplacian_eq_half_sum`,
  `lapOTQuadObjective`, `lapOTObjective`, `lapOTValue`, `existsUnique_isMinOn_lapOTObjective`,
  `lapOTMinimizer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16178

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Probability Simplex and Vector/Matrix Shannon Entropy -/

/-- The probability simplex $\Delta_\iota = \{a \in \mathbb{R}_+^\iota : \sum_i a_i = 1\}$,
realized as the weight-vector image of `Convexity.StdSimplex ℝ ι`. -/
def probSimplex (ι : Type*) : Set (ι → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)

@[simp]
theorem mem_probSimplex_iff {ι : Type*} [Fintype ι] {a : ι → ℝ} :
    a ∈ probSimplex ι ↔ (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 := by
  rw [probSimplex, Convexity.StdSimplex.range_toFun_comp_weights]
  simp

/-- Any index type supporting a probability vector in `probSimplex ι` is nonempty. -/
theorem nonempty_of_mem_probSimplex {ι : Type*} {a : ι → ℝ}
    (ha : a ∈ probSimplex ι) : Nonempty ι := by
  rcases ha with ⟨t, _⟩
  exact t.nonempty

/-- The unnormalized Shannon entropy $H(v) = -\sum_i v_i (\log(v_i) - 1)$ of a finite real vector
`v : ι → ℝ`. -/
noncomputable def vecEntropy {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  -∑ i, v i * (Real.log (v i) - 1)

theorem vecEntropy_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecEntropy v = -∑ i, v i * (Real.log (v i) - 1) := by
  rfl

/-- Coordinatewise rewrite of `vecEntropy` in terms of `Real.negMulLog`. -/
theorem vecEntropy_eq_sum_negMulLog_add {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecEntropy v = ∑ i, (Real.negMulLog (v i) + v i) := by
  rw [vecEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.negMulLog_def]
  ring

@[simp]
theorem vecEntropy_zero {ι : Type*} [Fintype ι] : vecEntropy (0 : ι → ℝ) = 0 := by
  simp [vecEntropy_def]

/-- `vecEntropy` is continuous on `ι → ℝ`. -/
theorem continuous_vecEntropy {ι : Type*} [Fintype ι] :
    Continuous (vecEntropy (ι := ι)) := by
  have h : (vecEntropy : (ι → ℝ) → ℝ) = fun v ↦ ∑ i, (Real.negMulLog (v i) + v i) :=
    funext vecEntropy_eq_sum_negMulLog_add
  rw [h]
  have hterm : ∀ i : ι, Continuous fun v : ι → ℝ ↦ Real.negMulLog (v i) + v i := fun i ↦
    (Real.continuous_negMulLog.comp (continuous_apply i)).add (continuous_apply i)
  fun_prop

/-- The unnormalized Shannon entropy $H(P) = -\sum_{i,j} P_{ij} (\log(P_{ij}) - 1)$ of a real
matrix `P : Matrix ι κ ℝ`. -/
noncomputable def matrixEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) : ℝ :=
  -∑ i, ∑ j, P i j * (Real.log (P i j) - 1)

theorem matrixEntropy_def {ι κ : Type*} [Fintype ι] [Fintype κ] (P : Matrix ι κ ℝ) :
    matrixEntropy P = -∑ i, ∑ j, P i j * (Real.log (P i j) - 1) := by
  rfl

/-- Entrywise rewrite of `matrixEntropy` via `Real.negMulLog`. -/
theorem matrixEntropy_eq_sum_negMulLog_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) :
    matrixEntropy P = ∑ i, ∑ j, (Real.negMulLog (P i j) + P i j) := by
  rw [matrixEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.negMulLog_def]
  ring

@[simp]
theorem matrixEntropy_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    matrixEntropy (0 : Matrix ι κ ℝ) = 0 := by
  simp [matrixEntropy_def]

@[simp]
theorem matrixEntropy_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) :
    matrixEntropy Pᵀ = matrixEntropy P := by
  simp only [matrixEntropy_def, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- `matrixEntropy` is continuous everywhere on `Matrix ι κ ℝ`. -/
theorem continuous_matrixEntropy {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (matrixEntropy (ι := ι) (κ := κ)) := by
  have h : (matrixEntropy : Matrix ι κ ℝ → ℝ) =
      fun P ↦ ∑ i, ∑ j, (Real.negMulLog (P i j) + P i j) :=
    funext matrixEntropy_eq_sum_negMulLog_add
  rw [h]
  have hij : ∀ (i : ι) (j : κ), Continuous fun P : Matrix ι κ ℝ ↦ P i j := fun i j ↦
    (continuous_apply j).comp (continuous_apply i)
  have hterm : ∀ (i : ι) (j : κ),
      Continuous fun P : Matrix ι κ ℝ ↦ Real.negMulLog (P i j) + P i j := fun i j ↦
    (Real.continuous_negMulLog.comp (hij i j)).add (hij i j)
  fun_prop

private lemma strictConcaveOn_scalar_entropy :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ Real.negMulLog t + t) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h1 := Real.strictConcaveOn_negMulLog.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  linarith

private lemma concaveOn_scalar_entropy :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ Real.negMulLog t + t) :=
  strictConcaveOn_scalar_entropy.concaveOn

/-- `matrixEntropy` is concave on the cone of entrywise nonnegative matrices. -/
theorem concaveOn_matrixEntropy {ι κ : Type*} [Fintype ι] [Fintype κ] :
    ConcaveOn ℝ {P : Matrix ι κ ℝ | ∀ i j, 0 ≤ P i j} matrixEntropy := by
  refine ⟨fun P hP Q hQ a b ha hb _ i j ↦ add_nonneg (mul_nonneg ha (hP i j))
    (mul_nonneg hb (hQ i j)), fun P hP Q hQ a b ha hb hab ↦ ?_⟩
  rw [matrixEntropy_eq_sum_negMulLog_add, matrixEntropy_eq_sum_negMulLog_add,
    matrixEntropy_eq_sum_negMulLog_add]
  simp only [smul_eq_mul, Finset.mul_sum, Matrix.add_apply, Matrix.smul_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact concaveOn_scalar_entropy.2 (hP i j) (hQ i j) ha hb hab

/-- `matrixEntropy` is strictly concave on the cone of entrywise nonnegative matrices. -/
theorem strictConcaveOn_matrixEntropy {ι κ : Type*} [Fintype ι] [Fintype κ] :
    StrictConcaveOn ℝ {P : Matrix ι κ ℝ | ∀ i j, 0 ≤ P i j} matrixEntropy := by
  refine ⟨concaveOn_matrixEntropy.1, fun P hP Q hQ hPQ a b ha hb hab ↦ ?_⟩
  have hex : ∃ p : ι × κ, P p.1 p.2 ≠ Q p.1 p.2 := by
    by_contra hall
    push Not at hall
    exact hPQ (Matrix.ext fun i j ↦ hall (i, j))
  rcases hex with ⟨⟨i₀, j₀⟩, hij₀⟩
  rw [matrixEntropy_eq_sum_negMulLog_add, matrixEntropy_eq_sum_negMulLog_add,
    matrixEntropy_eq_sum_negMulLog_add]
  simp only [smul_eq_mul, Finset.mul_sum, Matrix.add_apply, Matrix.smul_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦
      concaveOn_scalar_entropy.2 (hP i j) (hQ i j) ha.le hb.le hab
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun j _ ↦
      concaveOn_scalar_entropy.2 (hP i₀ j) (hQ i₀ j) ha.le hb.le hab)
      ⟨j₀, Finset.mem_univ j₀, ?_⟩
    exact strictConcaveOn_scalar_entropy.2 (hP i₀ j₀) (hQ i₀ j₀) hij₀ ha hb hab

/-! ### 2. Couplings and Entropic Optimal Transport -/

/-- Compactness of `Matrix.transportPolytope a b`. -/
theorem isCompact_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) :
    IsCompact (Matrix.transportPolytope a b) := by
  have heq : Matrix.transportPolytope a b =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ P.HasMarginals a b} :=
    Set.ext fun _ ↦ Matrix.mem_transportPolytope
  rw [heq]
  exact Matrix.isCompact_setOf_nonneg_hasMarginals a b

/-- Convexity of `Matrix.transportPolytope a b`. -/
theorem convex_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) :
    Convex ℝ (Matrix.transportPolytope a b) := by
  have heq : Matrix.transportPolytope a b =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ P.HasMarginals a b} :=
    Set.ext fun _ ↦ Matrix.mem_transportPolytope
  rw [heq]
  exact Matrix.convex_setOf_nonneg_hasMarginals a b

/-- Characterization of `Matrix.transportPolytope a b` via matrix-vector row/column sum equations
$P 1 = a$ and $P^\top 1 = b$. -/
theorem mem_transportPolytope_iff_mulVec_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ} :
    P ∈ Matrix.transportPolytope a b ↔
      (∀ i j, 0 ≤ P i j) ∧ P *ᵥ 1 = a ∧ Pᵀ *ᵥ 1 = b := by
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  refine and_congr_right' ⟨fun ⟨ha, hb⟩ ↦ ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩,
    fun ⟨ha, hb⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · simp [Matrix.mulVec, dotProduct, ha i]
  · simp [Matrix.mulVec, dotProduct, hb j]
  · have hi := congrFun ha i
    simpa [Matrix.mulVec, dotProduct] using hi
  · have hj := congrFun hb j
    simpa [Matrix.mulVec, dotProduct] using hj

/-- The outer product $a b^\top$ belongs to `Matrix.transportPolytope a b` whenever `a` and `b`
lie in `probSimplex ι` and `probSimplex κ`. -/
theorem vecMulVec_mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex κ) :
    Matrix.vecMulVec a b ∈ Matrix.transportPolytope a b := by
  rcases mem_probSimplex_iff.mp ha with ⟨ha0, hasum⟩
  rcases mem_probSimplex_iff.mp hb with ⟨hb0, hbsum⟩
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  refine ⟨fun i j ↦ mul_nonneg (ha0 i) (hb0 j), fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [Matrix.vecMulVec_apply, ← Finset.mul_sum, hbsum]
  · simp [Matrix.vecMulVec_apply, ← Finset.sum_mul, hasum]

/-- The coupling polytope `Matrix.transportPolytope a b` is nonempty for probability marginals
`a ∈ probSimplex ι` and `b ∈ probSimplex κ`. -/
theorem transportPolytope_nonempty {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex ι) (hb : b ∈ probSimplex κ) :
    (Matrix.transportPolytope a b).Nonempty :=
  ⟨Matrix.vecMulVec a b, vecMulVec_mem_transportPolytope ha hb⟩

/-- Every coupling between probability vectors `a ∈ probSimplex ι` and `b` has total entry sum
equal to `1`. -/
theorem sum_sum_eq_one_of_mem_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : a ∈ probSimplex ι) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    ∑ i, ∑ j, P i j = 1 := by
  rcases Matrix.mem_transportPolytope.mp hP with ⟨_, hPm⟩
  rcases mem_probSimplex_iff.mp ha with ⟨_, hasum⟩
  rw [hPm.sum_sum_eq, hasum]

/-- The entropic optimal transport objective $\langle \pi, C \rangle - \varepsilon H(\pi)$ from
equation `(4)`. -/
noncomputable def entropicOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (eps : ℝ) (C P : Matrix ι κ ℝ) : ℝ :=
  ⟪P, C⟫ - eps * matrixEntropy P

theorem entropicOTObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (eps : ℝ) (C P : Matrix ι κ ℝ) :
    entropicOTObjective eps C P = ⟪P, C⟫ - eps * matrixEntropy P := by
  rfl

/-- Continuity of `entropicOTObjective eps C`. -/
theorem continuous_entropicOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (eps : ℝ) (C : Matrix ι κ ℝ) :
    Continuous (entropicOTObjective eps C) := by
  have h : entropicOTObjective eps C = fun P ↦ ⟪P, C⟫ - eps * matrixEntropy P :=
    funext (entropicOTObjective_def eps C)
  rw [h]
  exact (continuous_id.inner continuous_const).sub (continuous_const.mul continuous_matrixEntropy)

/-- The entropic optimal transport value
$\mathsf{OT}_\varepsilon(a, b, C) = \min_{\pi \in \Pi_{a,b}}
(\langle \pi, C \rangle - \varepsilon H(\pi))$ (also denoted $\tau_\lambda(C)$ in Section 3). -/
noncomputable def entropicOTValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    (eps : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) : ℝ :=
  sInf (entropicOTObjective eps C '' Matrix.transportPolytope a b)

theorem entropicOTValue_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (eps : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ) :
    entropicOTValue eps a b C =
      sInf (entropicOTObjective eps C '' Matrix.transportPolytope a b) := by
  rfl

/-- Exact constant-offset bridge between `C.entropicTransportObjective eps a b P` (defined via
Kullback-Leibler divergence against $a \otimes b$) and `entropicOTObjective eps C P` on couplings
with nonzero marginals. -/
theorem entropicTransportObjective_eq_entropicOTObjective_add {ι κ : Type*}
    [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, a i ≠ 0) (hb : ∀ j, b j ≠ 0)
    (eps : ℝ) (C : Matrix ι κ ℝ) {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope a b) :
    C.entropicTransportObjective eps a b P =
      entropicOTObjective eps C P +
        eps * (∑ i, a i - ∑ i, a i * Real.log (a i) - ∑ j, b j * Real.log (b j)) := by
  rcases Matrix.mem_transportPolytope.mp hP with ⟨_, hPm⟩
  have hlog : ∀ i j, P i j * Real.log (Matrix.vecMulVec a b i j) =
      P i j * (Real.log (a i) + Real.log (b j)) := fun i j ↦ by
    rw [Matrix.vecMulVec_apply, Real.log_mul (ha i) (hb j)]
  have hsum_ab : ∑ i, ∑ j, P i j * Real.log (Matrix.vecMulVec a b i j) =
      ∑ i, a i * Real.log (a i) + ∑ j, b j * Real.log (b j) := by
    simp_rw [hlog]
    exact hPm.sum_sum_mul_add (fun i ↦ Real.log (a i)) (fun j ↦ Real.log (b j))
  have hsum_P : ∑ i, ∑ j, P i j = ∑ i, a i := hPm.sum_sum_eq
  have hlhs : C.entropicTransportObjective eps a b P =
      (∑ i, ∑ j, C i j * P i j) +
        eps * ((∑ i, ∑ j, P i j * (Real.log (P i j) - 1)) + (∑ i, a i) -
          (∑ i, a i * Real.log (a i) + ∑ j, b j * Real.log (b j))) := by
    rw [Matrix.entropicTransportObjective_def, Matrix.relEntropy_def]
    have hrel :
        ∑ i, ∑ j, (P i j * Real.log (P i j) - P i j * Real.log (Matrix.vecMulVec a b i j)) =
          (∑ i, ∑ j, P i j * (Real.log (P i j) - 1)) + (∑ i, ∑ j, P i j) -
            ∑ i, ∑ j, P i j * Real.log (Matrix.vecMulVec a b i j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrel, hsum_ab, hsum_P]
  have hrhs : entropicOTObjective eps C P =
      (∑ i, ∑ j, P i j * C i j) - eps * (-∑ i, ∑ j, P i j * (Real.log (P i j) - 1)) := by
    rw [entropicOTObjective_def, matrixEntropy_def, Matrix.frobenius_real_inner_eq_sum_mul]
  have hcomm : ∑ i, ∑ j, C i j * P i j = ∑ i, ∑ j, P i j * C i j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  linarith

/-- Existence of a minimizer achieving `entropicOTValue eps a b C` on
`Matrix.transportPolytope a b`. -/
theorem exists_isMinOn_entropicOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (eps : ℝ) {a : ι → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι κ ℝ) :
    ∃ P ∈ Matrix.transportPolytope a b,
      IsMinOn (entropicOTObjective eps C) (Matrix.transportPolytope a b) P ∧
        entropicOTValue eps a b C = entropicOTObjective eps C P := by
  rcases (isCompact_transportPolytope a b).exists_isMinOn hne
      (continuous_entropicOTObjective eps C).continuousOn with ⟨P, hP, hmin⟩
  refine ⟨P, hP, hmin, IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, ?_⟩⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact isMinOn_iff.mp hmin Q hQ

/-- `entropicOTValue eps a b C` bounds `entropicOTObjective eps C P` from below for every feasible
coupling `P ∈ Matrix.transportPolytope a b`. -/
theorem entropicOTValue_le_of_mem {ι κ : Type*} [Fintype ι] [Fintype κ]
    (eps : ℝ) {a : ι → ℝ} {b : κ → ℝ} (C : Matrix ι κ ℝ) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    entropicOTValue eps a b C ≤ entropicOTObjective eps C P := by
  rcases exists_isMinOn_entropicOTObjective eps ⟨P, hP⟩ C with ⟨_, _, hmin, hval⟩
  rw [hval]
  exact isMinOn_iff.mp hmin P hP

/-! ### 3. Laplacian Regularization Terms and Laplacian Optimal Transport -/

/-- Row Laplacian quadratic regularization term $\langle \pi, L_X \pi \rangle$. -/
noncomputable def rowLaplacianQuad {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L_X : Matrix ι ι ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  ⟪P, L_X * P⟫

theorem rowLaplacianQuad_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L_X : Matrix ι ι ℝ) (P : Matrix ι κ ℝ) :
    rowLaplacianQuad L_X P = ⟪P, L_X * P⟫ := by
  rfl

/-- Column Laplacian quadratic regularization term $\langle \pi, \pi L_Y \rangle$. -/
noncomputable def colLaplacianQuad {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L_Y : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) : ℝ :=
  ⟪P, P * L_Y⟫

theorem colLaplacianQuad_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L_Y : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) :
    colLaplacianQuad L_Y P = ⟪P, P * L_Y⟫ := by
  rfl

/-- Trace expression $\langle \pi, L_X \pi \rangle = \mathrm{tr}(\pi^\top L_X \pi)$ from
equation `(5)`. -/
theorem rowLaplacianQuad_eq_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L_X : Matrix ι ι ℝ) (P : Matrix ι κ ℝ) :
    rowLaplacianQuad L_X P = (Pᵀ * L_X * P).trace := by
  rw [rowLaplacianQuad_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Trace expression $\langle \pi, \pi L_Y \rangle = \mathrm{tr}(\pi L_Y \pi^\top)$ from
equation `(5)`. -/
theorem colLaplacianQuad_eq_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (L_Y : Matrix κ κ ℝ) (P : Matrix ι κ ℝ) :
    colLaplacianQuad L_Y P = (P * L_Y * Pᵀ).trace := by
  rw [colLaplacianQuad_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_cycle, Matrix.mul_assoc]

@[simp]
theorem colLaplacianQuad_eq_rowLaplacianQuad_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L_Y : Matrix κ κ ℝ} (hL : L_Y.IsSymm) (P : Matrix ι κ ℝ) :
    colLaplacianQuad L_Y P = rowLaplacianQuad L_Y Pᵀ := by
  rw [colLaplacianQuad_def, rowLaplacianQuad_def, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : (L_Y * Pᵀ) j i = (P * L_Y) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hL.apply j k, mul_comm]
  simp [Matrix.transpose_apply, hmul]

private lemma diag_transpose_mul_mul_apply {ι κ : Type*} [Fintype ι]
    (L : Matrix ι ι ℝ) (P : Matrix ι κ ℝ) (j : κ) :
    (Pᵀ * L * P) j j = (fun i ↦ P i j) ⬝ᵥ (L *ᵥ fun i ↦ P i j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring

/-- Row-difference Dirichlet identity from equation `(5)`:
$\langle \pi, L_X \pi \rangle = \frac{1}{2}\sum_{i,i'} (K_X)_{ii'} \|\pi_i - \pi_{i'}\|_2^2$ for
any symmetric similarity matrix $K_X$ with $L_X = \mathrm{diag}(K_X 1) - K_X$. -/
theorem rowLaplacianQuad_outLaplacian_eq_half_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {K_X : Matrix ι ι ℝ} (hK : K_X.IsSymm) (P : Matrix ι κ ℝ) :
    rowLaplacianQuad K_X.outLaplacian P =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ i' : ι, K_X i i' * ‖WithLp.toLp 2 (P i - P i')‖ ^ 2 := by
  rw [rowLaplacianQuad_eq_trace, Matrix.trace]
  have hcol : ∀ j : κ, (Pᵀ * K_X.outLaplacian * P) j j =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ i' : ι, K_X i i' * (P i j - P i' j) ^ 2 := fun j ↦ by
    rw [diag_transpose_mul_mul_apply,
      Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet hK.isWeightBalanced, one_div]
  simp_rw [Matrix.diag_apply, hcol]
  rw [← Finset.mul_sum]
  have hnorm : ∀ i i' : ι, ‖WithLp.toLp 2 (P i - P i')‖ ^ 2 = ∑ j : κ, (P i j - P i' j) ^ 2 := by
    intro i i'
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  refine congrArg ((1 / 2 : ℝ) * ·) ?_
  simp_rw [hnorm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- Column-difference Dirichlet identity from equation `(5)`:
$\langle \pi, \pi L_Y \rangle =
\frac{1}{2}\sum_{j,j'} (K_Y)_{jj'} \|\pi^\top_j - \pi^\top_{j'}\|_2^2$
for any symmetric similarity matrix $K_Y$ with $L_Y = \mathrm{diag}(K_Y 1) - K_Y$. -/
theorem colLaplacianQuad_outLaplacian_eq_half_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {K_Y : Matrix κ κ ℝ} (hK : K_Y.IsSymm) (P : Matrix ι κ ℝ) :
    colLaplacianQuad K_Y.outLaplacian P =
      (1 / 2 : ℝ) * ∑ j : κ, ∑ j' : κ, K_Y j j' * ‖WithLp.toLp 2 (Pᵀ j - Pᵀ j')‖ ^ 2 := by
  have hL : K_Y.outLaplacian.IsSymm := (Matrix.isSymm_outLaplacian_iff K_Y).mpr hK
  rw [colLaplacianQuad_eq_rowLaplacianQuad_transpose hL,
    rowLaplacianQuad_outLaplacian_eq_half_sum hK]

/-- Nonnegativity of `rowLaplacianQuad L_X P` when `L_X` is positive semidefinite. -/
theorem rowLaplacianQuad_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L_X : Matrix ι ι ℝ} (hL : L_X.PosSemidef) (P : Matrix ι κ ℝ) :
    0 ≤ rowLaplacianQuad L_X P := by
  rw [rowLaplacianQuad_eq_trace, Matrix.trace]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [Matrix.diag_apply, diag_transpose_mul_mul_apply]
  simpa only [star_trivial] using hL.dotProduct_mulVec_nonneg (fun i ↦ P i j)

/-- Nonnegativity of `colLaplacianQuad L_Y P` when `L_Y` is positive semidefinite. -/
theorem colLaplacianQuad_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L_Y : Matrix κ κ ℝ} (hL : L_Y.PosSemidef) (P : Matrix ι κ ℝ) :
    0 ≤ colLaplacianQuad L_Y P := by
  have hsym : L_Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hL.isHermitian
  rw [colLaplacianQuad_eq_rowLaplacianQuad_transpose hsym]
  exact rowLaplacianQuad_nonneg hL Pᵀ

private lemma frobenius_smul_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ℝ) (A B : Matrix ι κ ℝ) : ⟪r • A, B⟫ = r * ⟪A, B⟫ := by
  simpa using Matrix.frobenius_inner_smul_left (𝕜 := ℝ) r A B

private lemma frobenius_smul_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ℝ) (A B : Matrix ι κ ℝ) : ⟪A, r • B⟫ = r * ⟪A, B⟫ := by
  rw [real_inner_comm, frobenius_smul_left, real_inner_comm]

/-- Convexity of `rowLaplacianQuad L_X` when `L_X` is positive semidefinite. -/
theorem convexOn_rowLaplacianQuad (κ : Type*) {ι : Type*} [Fintype ι] [Fintype κ]
    {L_X : Matrix ι ι ℝ} (hL : L_X.PosSemidef) :
    ConvexOn ℝ Set.univ (rowLaplacianQuad L_X (κ := κ)) := by
  have hsym : L_X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hL.isHermitian
  refine ⟨convex_univ, fun P _ Q _ a b ha hb hab ↦ ?_⟩
  have hdiff : 0 ≤ a * b * rowLaplacianQuad L_X (P - Q) :=
    mul_nonneg (mul_nonneg ha hb) (rowLaplacianQuad_nonneg hL (P - Q))
  have hid : a * rowLaplacianQuad L_X P + b * rowLaplacianQuad L_X Q -
      rowLaplacianQuad L_X (a • P + b • Q) = a * b * rowLaplacianQuad L_X (P - Q) := by
    have hPQ : ⟪Q, L_X * P⟫ = ⟪P, L_X * Q⟫ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.trace_transpose (Qᵀ * (L_X * P))]
      simp [Matrix.transpose_mul, hsym.eq, Matrix.mul_assoc]
    simp only [rowLaplacianQuad_def, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      frobenius_smul_left, frobenius_smul_right, hPQ]
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring
  simp only [smul_eq_mul]
  linarith

/-- Convexity of `colLaplacianQuad L_Y` when `L_Y` is positive semidefinite. -/
theorem convexOn_colLaplacianQuad (ι : Type*) {κ : Type*} [Fintype ι] [Fintype κ]
    {L_Y : Matrix κ κ ℝ} (hL : L_Y.PosSemidef) :
    ConvexOn ℝ Set.univ (colLaplacianQuad L_Y (ι := ι)) := by
  have hsym : L_Y.IsSymm := Matrix.isHermitian_iff_isSymm.mp hL.isHermitian
  refine ⟨convex_univ, fun P _ Q _ a b ha hb hab ↦ ?_⟩
  simpa only [colLaplacianQuad_eq_rowLaplacianQuad_transpose hsym, Matrix.transpose_add,
    Matrix.transpose_smul] using (convexOn_rowLaplacianQuad ι hL).2 trivial trivial ha hb hab

/-- For a symmetric nonnegative similarity matrix `K`, `K.outLaplacian` is positive semidefinite. -/
theorem posSemidef_outLaplacian {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hKsym : K.IsSymm) (hKnn : K.IsNonnegWeightMatrix) :
    K.outLaplacian.PosSemidef := by
  rw [← Matrix.symOutLaplacian_eq_of_isSymm hKsym]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hKnn hKsym.isWeightBalanced

/-- The unregularized quadratic part
$q(\pi) = \langle \pi, C \rangle + \lambda_x \langle \pi, L_X \pi \rangle
  + \lambda_y \langle \pi, \pi L_Y \rangle$
of the LapOT objective from Section 2.3. -/
noncomputable def lapOTQuadObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (P : Matrix ι κ ℝ) : ℝ :=
  ⟪P, C⟫ + lamX * rowLaplacianQuad L_X P + lamY * colLaplacianQuad L_Y P

theorem lapOTQuadObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (P : Matrix ι κ ℝ) :
    lapOTQuadObjective lamX lamY C L_X L_Y P =
      ⟪P, C⟫ + lamX * rowLaplacianQuad L_X P + lamY * colLaplacianQuad L_Y P := by
  rfl

/-- The full Laplacian Optimal Transport objective
$F(\pi) = \langle \pi, C \rangle + \lambda_x \langle \pi, L_X \pi \rangle
  + \lambda_y \langle \pi, \pi L_Y \rangle - \lambda H(\pi)$
from equation `(6)` and Proposition 2. -/
noncomputable def lapOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (P : Matrix ι κ ℝ) : ℝ :=
  ⟪P, C⟫ + lamX * rowLaplacianQuad L_X P + lamY * colLaplacianQuad L_Y P -
    lam * matrixEntropy P

theorem lapOTObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (P : Matrix ι κ ℝ) :
    lapOTObjective lamX lamY lam C L_X L_Y P =
      ⟪P, C⟫ + lamX * rowLaplacianQuad L_X P + lamY * colLaplacianQuad L_Y P -
        lam * matrixEntropy P := by
  rfl

theorem lapOTObjective_eq_quad_sub_entropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (P : Matrix ι κ ℝ) :
    lapOTObjective lamX lamY lam C L_X L_Y P =
      lapOTQuadObjective lamX lamY C L_X L_Y P - lam * matrixEntropy P := by
  rw [lapOTObjective_def, lapOTQuadObjective_def]

/-- When $\lambda_x = \lambda_y = 0$, `lapOTObjective` reduces to `entropicOTObjective`. -/
@[simp]
theorem lapOTObjective_zero_reg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (P : Matrix ι κ ℝ) :
    lapOTObjective 0 0 lam C L_X L_Y P = entropicOTObjective lam C P := by
  simp [lapOTObjective_def, entropicOTObjective_def]

/-- Continuity of `lapOTObjective`. -/
theorem continuous_lapOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ) :
    Continuous (lapOTObjective lamX lamY lam C L_X L_Y) := by
  have hrow : Continuous (rowLaplacianQuad L_X (κ := κ)) := by
    have hr : rowLaplacianQuad L_X (κ := κ) = fun P ↦ ⟪P, L_X * P⟫ :=
      funext (rowLaplacianQuad_def L_X)
    rw [hr]
    exact continuous_id.inner (Continuous.matrix_mul continuous_const continuous_id)
  have hcol : Continuous (colLaplacianQuad L_Y (ι := ι)) := by
    have hc : colLaplacianQuad L_Y (ι := ι) = fun P ↦ ⟪P, P * L_Y⟫ :=
      funext (colLaplacianQuad_def L_Y)
    rw [hc]
    exact continuous_id.inner (Continuous.matrix_mul continuous_id continuous_const)
  have h : lapOTObjective lamX lamY lam C L_X L_Y =
      fun P ↦ ⟪P, C⟫ + lamX * rowLaplacianQuad L_X P + lamY * colLaplacianQuad L_Y P -
        lam * matrixEntropy P :=
    funext (lapOTObjective_def lamX lamY lam C L_X L_Y)
  rw [h]
  exact (((continuous_id.inner continuous_const).add (continuous_const.mul hrow)).add
    (continuous_const.mul hcol)).sub (continuous_const.mul continuous_matrixEntropy)

/-- Strict convexity of `lapOTObjective` on the nonnegative orthant when `0 ≤ lamX`, `0 ≤ lamY`,
`0 < lam`, and `L_X, L_Y` are positive semidefinite. -/
theorem strictConvexOn_lapOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    StrictConvexOn ℝ {P : Matrix ι κ ℝ | ∀ i j, 0 ≤ P i j}
      (lapOTObjective lamX lamY lam C L_X L_Y) := by
  refine ⟨concaveOn_matrixEntropy.1, fun P hP Q hQ hPQ a b ha hb hab ↦ ?_⟩
  have hlin : ⟪a • P + b • Q, C⟫ = a * ⟪P, C⟫ + b * ⟪Q, C⟫ := by
    rw [inner_add_left, frobenius_smul_left, frobenius_smul_left]
  have hrow :=
    (convexOn_rowLaplacianQuad κ hLX).2 (Set.mem_univ P) (Set.mem_univ Q) ha.le hb.le hab
  have hcol :=
    (convexOn_colLaplacianQuad ι hLY).2 (Set.mem_univ P) (Set.mem_univ Q) ha.le hb.le hab
  have hent := strictConcaveOn_matrixEntropy.2 hP hQ hPQ ha hb hab
  simp only [smul_eq_mul] at hrow hcol hent ⊢
  have hrow' : lamX * rowLaplacianQuad L_X (a • P + b • Q) ≤
      a * (lamX * rowLaplacianQuad L_X P) + b * (lamX * rowLaplacianQuad L_X Q) := by
    nlinarith
  have hcol' : lamY * colLaplacianQuad L_Y (a • P + b • Q) ≤
      a * (lamY * colLaplacianQuad L_Y P) + b * (lamY * colLaplacianQuad L_Y Q) := by
    nlinarith
  have hent' : -lam * matrixEntropy (a • P + b • Q) <
      a * (-lam * matrixEntropy P) + b * (-lam * matrixEntropy Q) := by
    nlinarith
  simp only [lapOTObjective_def, hlin]
  linarith

/-- The optimal value $\mathsf{LapOT}_{\lambda_x, \lambda_y, \lambda}(a, b, C, L_X, L_Y)$ over
`Matrix.transportPolytope a b` from equation `(6)`. -/
noncomputable def lapOTValue {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ)
    (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ) : ℝ :=
  sInf (lapOTObjective lamX lamY lam C L_X L_Y '' Matrix.transportPolytope a b)

theorem lapOTValue_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ)
    (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ) :
    lapOTValue lamX lamY lam a b C L_X L_Y =
      sInf (lapOTObjective lamX lamY lam C L_X L_Y '' Matrix.transportPolytope a b) := by
  rfl

/-- Existence and uniqueness of the optimal coupling minimizing `lapOTObjective` over
`Matrix.transportPolytope a b` when `0 ≤ lamX`, `0 ≤ lamY`, `0 < lam`, `L_X` and `L_Y` are
positive semidefinite, and `Matrix.transportPolytope a b` is nonempty. -/
theorem existsUnique_isMinOn_lapOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    ∃! P : Matrix ι κ ℝ,
      P ∈ Matrix.transportPolytope a b ∧
        IsMinOn (lapOTObjective lamX lamY lam C L_X L_Y) (Matrix.transportPolytope a b) P := by
  rcases (isCompact_transportPolytope a b).exists_isMinOn hne
      (continuous_lapOTObjective lamX lamY lam C L_X L_Y).continuousOn with ⟨P, hP, hmin⟩
  refine ⟨P, ⟨hP, hmin⟩, fun Q ⟨hQ, hQmin⟩ ↦ ?_⟩
  by_contra hQP
  have hP0 := (Matrix.mem_transportPolytope.mp hP).1
  have hQ0 := (Matrix.mem_transportPolytope.mp hQ).1
  have hsc := strictConvexOn_lapOTObjective hlamX hlamY hlam C hLX hLY
  have hmid_mem : (1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • P ∈ Matrix.transportPolytope a b :=
    (convex_transportPolytope a b) hQ hP (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsc.2 hQ0 hP0 hQP (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hleP : lapOTObjective lamX lamY lam C L_X L_Y P ≤
      lapOTObjective lamX lamY lam C L_X L_Y ((1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • P) :=
    isMinOn_iff.mp hmin _ hmid_mem
  have hleQ : lapOTObjective lamX lamY lam C L_X L_Y Q ≤
      lapOTObjective lamX lamY lam C L_X L_Y P :=
    isMinOn_iff.mp hQmin P hP
  simp only [smul_eq_mul] at hlt
  linarith

/-- The unique optimal coupling $\pi^\star$ solving
$\mathsf{LapOT}_{\lambda_x, \lambda_y, \lambda}(a, b, C, L_X, L_Y)$ when well-posed (and `0`
otherwise). -/
noncomputable def lapOTMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) (a : ι → ℝ) (b : κ → ℝ) (C : Matrix ι κ ℝ)
    (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ) : Matrix ι κ ℝ := by
  classical
  exact if h : 0 ≤ lamX ∧ 0 ≤ lamY ∧ 0 < lam ∧ (Matrix.transportPolytope a b).Nonempty ∧
      L_X.PosSemidef ∧ L_Y.PosSemidef then
    (existsUnique_isMinOn_lapOTObjective h.1 h.2.1 h.2.2.1 h.2.2.2.1 C h.2.2.2.2.1
      h.2.2.2.2.2).exists.choose
  else 0

theorem lapOTMinimizer_mem {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    lapOTMinimizer lamX lamY lam a b C L_X L_Y ∈ Matrix.transportPolytope a b := by
  classical
  have hcond : 0 ≤ lamX ∧ 0 ≤ lamY ∧ 0 < lam ∧ (Matrix.transportPolytope a b).Nonempty ∧
      L_X.PosSemidef ∧ L_Y.PosSemidef := ⟨hlamX, hlamY, hlam, hne, hLX, hLY⟩
  unfold lapOTMinimizer
  simp only [hcond]
  exact (existsUnique_isMinOn_lapOTObjective hlamX hlamY hlam hne C hLX hLY).exists.choose_spec.1

theorem isMinOn_lapOTMinimizer {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : κ → ℝ} (hne : (Matrix.transportPolytope a b).Nonempty)
    (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) :
    IsMinOn (lapOTObjective lamX lamY lam C L_X L_Y) (Matrix.transportPolytope a b)
      (lapOTMinimizer lamX lamY lam a b C L_X L_Y) := by
  classical
  have hcond : 0 ≤ lamX ∧ 0 ≤ lamY ∧ 0 < lam ∧ (Matrix.transportPolytope a b).Nonempty ∧
      L_X.PosSemidef ∧ L_Y.PosSemidef := ⟨hlamX, hlamY, hlam, hne, hLX, hLY⟩
  unfold lapOTMinimizer
  simp only [hcond]
  exact (existsUnique_isMinOn_lapOTObjective hlamX hlamY hlam hne C hLX hLY).exists.choose_spec.2

theorem eq_lapOTMinimizer_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {lamX lamY lam : ℝ} (hlamX : 0 ≤ lamX) (hlamY : 0 ≤ lamY) (hlam : 0 < lam)
    {a : ι → ℝ} {b : κ → ℝ} (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.PosSemidef) (hLY : L_Y.PosSemidef) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b) :
    P = lapOTMinimizer lamX lamY lam a b C L_X L_Y ↔
      IsMinOn (lapOTObjective lamX lamY lam C L_X L_Y) (Matrix.transportPolytope a b) P := by
  have hne : (Matrix.transportPolytope a b).Nonempty := ⟨P, hP⟩
  constructor
  · rintro rfl
    exact isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY
  · intro hmin
    exact (existsUnique_isMinOn_lapOTObjective hlamX hlamY hlam hne C hLX hLY).unique
      ⟨hP, hmin⟩ ⟨lapOTMinimizer_mem hlamX hlamY hlam hne C hLX hLY,
        isMinOn_lapOTMinimizer hlamX hlamY hlam hne C hLX hLY⟩

theorem lapOTValue_eq_lapOTObjective_of_isMinOn {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY lam : ℝ) {a : ι → ℝ} {b : κ → ℝ} (C : Matrix ι κ ℝ)
    (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ) {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope a b)
    (hmin : IsMinOn (lapOTObjective lamX lamY lam C L_X L_Y) (Matrix.transportPolytope a b) P) :
    lapOTValue lamX lamY lam a b C L_X L_Y = lapOTObjective lamX lamY lam C L_X L_Y P := by
  refine IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact isMinOn_iff.mp hmin Q hQ

end Papers.arxiv_2607_16178
