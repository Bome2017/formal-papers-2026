module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varun Sivashankar, "Upper bound on the
   $k$-th eigenvalue of a graph", arXiv:2603.28738, https://arxiv.org/abs/2603.28738v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions and Constants for Upper Bounds on Graph Eigenvalues

This module defines the shared mathematical objects, spectral extremal constants, spherical
positive-semidefinite kernel predicates, polynomial kernels, and rank-`r` orthogonal projection
predicates studied in Varun Sivashankar, *Upper bound on the $k$-th eigenvalue of a graph*
(`arXiv:2603.28738v1`).

## Main declarations

* `Papers.arxiv_2603_28738.alphaConst`: the universal coefficient
  `((k - 2) * √(k + 1) + 2) / (2 * k * (k - 1))` appearing in the upper bound on `λ_k(G)`.
* `Papers.arxiv_2603_28738.betaConst`: the rank-`r` projection `ℓ₁` bound coefficient
  `(r + √(r + 2)) / (1 + √(r + 2))`.
* `Papers.arxiv_2603_28738.nikiforovSet`, `Papers.arxiv_2603_28738.nikiforovConst`:
  Nikiforov's extremal ratio `c_k = sup { λ_k(G) / |V(G)| : |V(G)| ≥ k }`.
* `Papers.arxiv_2603_28738.IsSphericalPSD`: positive semidefiniteness of a scalar kernel
  `f : ℝ → ℝ` on the unit sphere `S^{r-1} ⊆ ℝ^r`.
* `Papers.arxiv_2603_28738.f2Kernel`, `Papers.arxiv_2603_28738.f4Kernel`: the degree-2 and
  degree-4 spherical polynomial kernels `t^2 - 1/r` and `t^4 - 3/(r(r+2))`.
* `Papers.arxiv_2603_28738.phiMap`: the traceless rank-one matrix embedding
  `u ↦ u uᵀ - (1/r) I_r`.
* `Papers.arxiv_2603_28738.entrywiseL1Norm`: the entrywise `ℓ₁` norm `∑ i, ∑ j, |Q i j|`.
* `Papers.arxiv_2603_28738.IsRankOrthogonalProjection`: the predicate that a real square matrix
  `Q` satisfies `Q * Q = Q`, `Qᵀ = Q`, and `Q.rank = r`.
* `Papers.arxiv_2603_28738.sParam`, `Papers.arxiv_2603_28738.aCoeff`,
  `Papers.arxiv_2603_28738.bCoeff`, `Papers.arxiv_2603_28738.gammaCoeff`: the explicit
  coefficients of the quartic scalar majorant for `|t|` on `[-1, 1]`.

## Source correspondence

* `main.tex` lines 106-113 (`nikiforovConst`)
* `main.tex` lines 129-142, `\label{thm:main-general}` (`alphaConst`)
* `main.tex` lines 160-184, Definition 2.1 & `\label{lem:psd2}`
  (`IsSphericalPSD`, `f2Kernel`, `f4Kernel`, `phiMap`)
* `main.tex` lines 228-239, `\label{thm:l1-proj}`
  (`entrywiseL1Norm`, `IsRankOrthogonalProjection`, `betaConst`)
* `main.tex` lines 352-371, `\label{lem:scalar-majorant}`
  (`sParam`, `aCoeff`, `bCoeff`, `gammaCoeff`)

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes on prose remarks.
-/

public section

namespace Papers.arxiv_2603_28738

open scoped Matrix

/-! ### 1. Spectral and Projection Bound Constants -/

/-- The upper-bound coefficient `α_k = ((k - 2) √(k + 1) + 2) / (2 k (k - 1))` for the `k`-th
adjacency eigenvalue of an `n`-vertex simple graph. -/
noncomputable def alphaConst (k : ℕ) : ℝ :=
  (((k : ℝ) - 2) * Real.sqrt ((k : ℝ) + 1) + 2) / (2 * (k : ℝ) * ((k : ℝ) - 1))

theorem alphaConst_def (k : ℕ) :
    alphaConst k =
      (((k : ℝ) - 2) * Real.sqrt ((k : ℝ) + 1) + 2) / (2 * (k : ℝ) * ((k : ℝ) - 1)) := by
  rfl

/-- The entrywise `ℓ₁` upper-bound coefficient `β_r = (r + √(r + 2)) / (1 + √(r + 2))` for rank-`r`
orthogonal projections. -/
noncomputable def betaConst (r : ℕ) : ℝ :=
  ((r : ℝ) + Real.sqrt ((r : ℝ) + 2)) / (1 + Real.sqrt ((r : ℝ) + 2))

theorem betaConst_def (r : ℕ) :
    betaConst r = ((r : ℝ) + Real.sqrt ((r : ℝ) + 2)) / (1 + Real.sqrt ((r : ℝ) + 2)) := by
  rfl

/-- The auxiliary parameter `s = √(r + 2)` used in the quartic scalar majorant. -/
noncomputable def sParam (r : ℕ) : ℝ :=
  Real.sqrt ((r : ℝ) + 2)

theorem sParam_def (r : ℕ) : sParam r = Real.sqrt ((r : ℝ) + 2) := by rfl

@[simp, grind =]
theorem sParam_sq (r : ℕ) : sParam r ^ 2 = (r : ℝ) + 2 := by
  rw [sParam_def, Real.sq_sqrt (by positivity)]

theorem sParam_pos (r : ℕ) : 0 < sParam r := by
  rw [sParam_def]
  exact Real.sqrt_pos.mpr (by positivity)

theorem two_le_sParam {r : ℕ} (hr : 2 ≤ r) : 2 ≤ sParam r := by
  rw [sParam_def]
  have hr' : (2 : ℝ) ^ 2 ≤ (r : ℝ) + 2 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  calc
    (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((r : ℝ) + 2) := Real.sqrt_le_sqrt hr'

/-- The constant-term coefficient `a_r = (s^2 + s - 2) / (r (s + 1))` of the scalar majorant. -/
noncomputable def aCoeff (r : ℕ) : ℝ :=
  (sParam r ^ 2 + sParam r - 2) / ((r : ℝ) * (sParam r + 1))

theorem aCoeff_def (r : ℕ) :
    aCoeff r = (sParam r ^ 2 + sParam r - 2) / ((r : ℝ) * (sParam r + 1)) := by
  rfl

/-- The quadratic-kernel coefficient `b_r = s (s^2 + 2 s + 3) / (2 (s + 1)^2)` of the scalar
majorant. -/
noncomputable def bCoeff (r : ℕ) : ℝ :=
  sParam r * (sParam r ^ 2 + 2 * sParam r + 3) / (2 * (sParam r + 1) ^ 2)

theorem bCoeff_def (r : ℕ) :
    bCoeff r = sParam r * (sParam r ^ 2 + 2 * sParam r + 3) / (2 * (sParam r + 1) ^ 2) := by
  rfl

/-- The quartic-kernel coefficient `γ_r = s^3 / (2 (s + 1)^2)` of the scalar majorant. -/
noncomputable def gammaCoeff (r : ℕ) : ℝ :=
  sParam r ^ 3 / (2 * (sParam r + 1) ^ 2)

theorem gammaCoeff_def (r : ℕ) :
    gammaCoeff r = sParam r ^ 3 / (2 * (sParam r + 1) ^ 2) := by
  rfl

/-- `β_r` is strictly positive for every `r : ℕ`. -/
theorem betaConst_pos (r : ℕ) : 0 < betaConst r := by
  rw [betaConst_def]
  have hs : 0 < Real.sqrt ((r : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- For `r ≥ 1`, `a_r * r = β_r`. -/
theorem aCoeff_mul_eq_betaConst {r : ℕ} (hr : 1 ≤ r) :
    aCoeff r * (r : ℝ) = betaConst r := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hs1 : sParam r + 1 ≠ 0 := by linarith [sParam_pos r]
  have hs2 : 1 + sParam r ≠ 0 := by linarith [sParam_pos r]
  rw [aCoeff_def, betaConst_def, sParam_sq, ← sParam_def]
  field_simp
  ring

/-- `α_k` is strictly positive for every `k ≥ 2`. -/
theorem alphaConst_pos {k : ℕ} (hk : 2 ≤ k) : 0 < alphaConst k := by
  rw [alphaConst_def]
  have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hnum : 0 < ((k : ℝ) - 2) * Real.sqrt ((k : ℝ) + 1) + 2 := by positivity
  have hden : 0 < 2 * (k : ℝ) * ((k : ℝ) - 1) := by positivity
  exact div_pos hnum hden

/-- Algebraic rationalization connecting `β_{k-1} / (2 (k - 1))` and `α_k` for every `k ≥ 2`. -/
theorem betaConst_pred_div_eq_alphaConst {k : ℕ} (hk : 2 ≤ k) :
    betaConst (k - 1) / (2 * ((k : ℝ) - 1)) = alphaConst k := by
  rw [betaConst_def, alphaConst_def]
  have h1k : 1 ≤ k := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    simpa using Nat.cast_sub h1k
  rw [hcast]
  have hrad : (k : ℝ) - 1 + 2 = (k : ℝ) + 1 := by ring
  rw [hrad]
  set u : ℝ := Real.sqrt ((k : ℝ) + 1)
  have hu_sq : u ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hden1 : 1 + u ≠ 0 := by linarith
  have hden2 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [hu_sq]

/-- Exact evaluation `α_2 = 1 / 2`. -/
@[simp]
theorem alphaConst_two : alphaConst 2 = 1 / 2 := by
  rw [alphaConst_def]
  norm_num

/-- Exact evaluation `α_3 = 1 / 3` recovering Tang's coefficient. -/
@[simp]
theorem alphaConst_three : alphaConst 3 = 1 / 3 := by
  rw [alphaConst_def]
  push_cast
  have h4 : Real.sqrt (3 + 1) = 2 := by
    rw [show (3 : ℝ) + 1 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [h4]
  norm_num

/-- Exact evaluation `α_4 = (√5 + 1) / 12` matching Linz's construction for `k = 4`. -/
theorem alphaConst_four : alphaConst 4 = (Real.sqrt 5 + 1) / 12 := by
  rw [alphaConst_def]
  push_cast
  rw [show (4 : ℝ) + 1 = 5 by norm_num]
  ring

/-- Exact evaluation `α_8 = 5 / 28`. -/
theorem alphaConst_eight : alphaConst 8 = 5 / 28 := by
  rw [alphaConst_def]
  push_cast
  have h9 : Real.sqrt (8 + 1) = 3 := by
    rw [show (8 : ℝ) + 1 = (3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [h9]
  norm_num

/-- Exact evaluation `α_24 = 7 / 69`. -/
theorem alphaConst_twentyFour : alphaConst 24 = 7 / 69 := by
  rw [alphaConst_def]
  push_cast
  have h25 : Real.sqrt (24 + 1) = 5 := by
    rw [show (24 : ℝ) + 1 = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [h25]
  norm_num

/-! ### 2. Nikiforov's Extremal Eigenvalue Ratio `c_k` -/

/-- The set of normalized `k`-th adjacency eigenvalues `λ_k(G) / |V(G)|` over all simple graphs on
at least `k` vertices (represented canonically on `Fin n` up to graph isomorphism). -/
noncomputable def nikiforovSet (k : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (n : ℕ) (hn : k ≤ n) (hk : 1 ≤ k) (G : SimpleGraph (Fin n)),
    x = @SimpleGraph.adjEigenvalues (Fin n) _ _ G (Classical.decRel G.Adj)
      ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ / (n : ℝ)}

theorem nikiforovSet_def (k : ℕ) :
    nikiforovSet k =
      {x : ℝ | ∃ (n : ℕ) (hn : k ≤ n) (hk : 1 ≤ k) (G : SimpleGraph (Fin n)),
        x = @SimpleGraph.adjEigenvalues (Fin n) _ _ G (Classical.decRel G.Adj)
          ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ / (n : ℝ)} := by
  rfl

/-- Nikiforov's extremal constant `c_k = sup { λ_k(G) / |V(G)| : |V(G)| ≥ k }`. -/
noncomputable def nikiforovConst (k : ℕ) : ℝ :=
  sSup (nikiforovSet k)

theorem nikiforovConst_def (k : ℕ) : nikiforovConst k = sSup (nikiforovSet k) := by rfl

private theorem adjEigenvalues_congr_decidable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @SimpleGraph.adjEigenvalues V _ _ G d₁ = @SimpleGraph.adjEigenvalues V _ _ G d₂ := by
  rw [Subsingleton.elim d₁ d₂]

/-- Every finite simple graph `G` on any vertex type `V` with `k ≤ Fintype.card V` and `1 ≤ k`
contributes its normalized `k`-th eigenvalue `λ_k(G) / |V|` to `nikiforovSet k`. -/
theorem adjEigenvalues_div_card_mem_nikiforovSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hn : k ≤ Fintype.card V) :
    G.adjEigenvalues ⟨k - 1, by omega⟩ / (Fintype.card V : ℝ) ∈ nikiforovSet k := by
  classical
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let he : G ≃g SimpleGraph.map e.toEmbedding G := SimpleGraph.Iso.map e G
  refine ⟨n, hn, hk, SimpleGraph.map e.toEmbedding G, ?_⟩
  have hiso := SimpleGraph.Iso.adjEigenvalues_eq he
  have hval :
      G.adjEigenvalues ⟨k - 1, by omega⟩ =
        @SimpleGraph.adjEigenvalues (Fin n) _ _ (SimpleGraph.map e.toEmbedding G)
          (Classical.decRel (SimpleGraph.map e.toEmbedding G).Adj)
          ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ := by
    have h1 := congrFun hiso ⟨k - 1, by omega⟩
    simp only [Function.comp_apply, finCongr_apply, Fin.cast_mk] at h1
    rw [h1]
    exact congrFun (adjEigenvalues_congr_decidable (SimpleGraph.map e.toEmbedding G) _ _) _
  rw [hval]

/-- For every `k ≥ 1`, `nikiforovSet k` is nonempty (witnessed by the edgeless graph on `k`
vertices). -/
theorem nikiforovSet_nonempty {k : ℕ} (hk : 1 ≤ k) : (nikiforovSet k).Nonempty := by
  refine ⟨(⊥ : SimpleGraph (Fin k)).adjEigenvalues
    ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ / (k : ℝ), ?_⟩
  simpa [Fintype.card_fin] using
    adjEigenvalues_div_card_mem_nikiforovSet (⊥ : SimpleGraph (Fin k)) hk
      (by rw [Fintype.card_fin])

/-! ### 3. Spherical Positive-Semidefinite Kernels and Projection Predicates -/

/-- A function `f : ℝ → ℝ` is positive semidefinite on the unit sphere `S^{r-1} ⊆ ℝ^r` if for
every finite tuple of unit vectors `u : Fin n → EuclideanSpace ℝ (Fin r)` (`‖u i‖ = 1`), the
kernel matrix `(f ⟪u i, u j⟫_ℝ)_{i,j}` is positive semidefinite. -/
def IsSphericalPSD (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin r)),
    (∀ i, u i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) →
      Matrix.PosSemidef (Matrix.of fun i j : Fin n ↦ f (inner ℝ (u i) (u j)))

theorem isSphericalPSD_def (r : ℕ) (f : ℝ → ℝ) :
    IsSphericalPSD r f =
      ∀ (n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin r)),
        (∀ i, u i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) →
          Matrix.PosSemidef (Matrix.of fun i j : Fin n ↦ f (inner ℝ (u i) (u j))) := by
  rfl

@[simp, grind =]
theorem isSphericalPSD_iff {r : ℕ} {f : ℝ → ℝ} :
    IsSphericalPSD r f ↔
      ∀ (n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin r)),
        (∀ i, u i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1) →
          Matrix.PosSemidef (Matrix.of fun i j : Fin n ↦ f (inner ℝ (u i) (u j))) := by
  rfl

/-- Equivalence of `IsSphericalPSD r f` with positive semidefiniteness of kernel matrices indexed
by arbitrary finite types `ι`. -/
theorem isSphericalPSD_iff_fintype {r : ℕ} {f : ℝ → ℝ} :
    IsSphericalPSD r f ↔
      ∀ (ι : Type) [Fintype ι] (u : ι → EuclideanSpace ℝ (Fin r)),
        (∀ i, ‖u i‖ = 1) →
          Matrix.PosSemidef (Matrix.of fun i j : ι ↦ f (inner ℝ (u i) (u j))) := by
  constructor
  · intro hf ι _ u hu
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    have hfin := hf (Fintype.card ι) (u ∘ e.symm) fun j ↦ by
      simp [hu (e.symm j)]
    have hre := hfin.submatrix e
    convert hre using 1
    ext i j
    simp
  · intro hf n u hu
    exact hf (Fin n) u fun i ↦ by simpa using hu i

/-- The degree-2 spherical polynomial kernel `f_2^r(t) = t^2 - 1 / r`. -/
noncomputable def f2Kernel (r : ℕ) (t : ℝ) : ℝ :=
  t ^ 2 - 1 / (r : ℝ)

theorem f2Kernel_def (r : ℕ) (t : ℝ) : f2Kernel r t = t ^ 2 - 1 / (r : ℝ) := by rfl

@[simp, grind =]
theorem f2Kernel_apply (r : ℕ) (t : ℝ) : f2Kernel r t = t ^ 2 - 1 / (r : ℝ) := by rfl

theorem f2Kernel_neg (r : ℕ) (t : ℝ) : f2Kernel r (-t) = f2Kernel r t := by
  rw [f2Kernel_apply, f2Kernel_apply]
  ring

/-- The degree-4 spherical polynomial kernel `f_4^r(t) = t^4 - 3 / (r (r + 2))`. -/
noncomputable def f4Kernel (r : ℕ) (t : ℝ) : ℝ :=
  t ^ 4 - 3 / ((r : ℝ) * ((r : ℝ) + 2))

theorem f4Kernel_def (r : ℕ) (t : ℝ) :
    f4Kernel r t = t ^ 4 - 3 / ((r : ℝ) * ((r : ℝ) + 2)) := by
  rfl

@[simp, grind =]
theorem f4Kernel_apply (r : ℕ) (t : ℝ) :
    f4Kernel r t = t ^ 4 - 3 / ((r : ℝ) * ((r : ℝ) + 2)) := by
  rfl

theorem f4Kernel_neg (r : ℕ) (t : ℝ) : f4Kernel r (-t) = f4Kernel r t := by
  rw [f4Kernel_apply, f4Kernel_apply]
  ring

/-- The traceless rank-one matrix embedding `φ(u) = u uᵀ - (1 / r) I_r` for `u ∈ ℝ^r`. -/
noncomputable def phiMap (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.vecMulVec u.ofLp u.ofLp - (1 / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)

theorem phiMap_def (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) :
    phiMap r u =
      Matrix.vecMulVec u.ofLp u.ofLp - (1 / (r : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  rfl

@[simp, grind =]
theorem phiMap_apply (r : ℕ) (u : EuclideanSpace ℝ (Fin r)) (a b : Fin r) :
    phiMap r u a b =
      u.ofLp a * u.ofLp b - (1 / (r : ℝ)) * ((1 : Matrix (Fin r) (Fin r) ℝ) a b) := by
  simp [phiMap_def, Matrix.vecMulVec_apply]

/-- The entrywise `ℓ₁` norm `‖Q‖₁ = ∑ i, ∑ j, |Q i j|` of a finite real matrix. -/
def entrywiseL1Norm {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, |Q i j|

theorem entrywiseL1Norm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : Matrix ι κ ℝ) :
    entrywiseL1Norm Q = ∑ i : ι, ∑ j : κ, |Q i j| := by
  rfl

@[simp]
theorem entrywiseL1Norm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (Q : Matrix ι κ ℝ) :
    0 ≤ entrywiseL1Norm Q :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Predicate that `Q ∈ ℝ^{ι × ι}` is a rank-`r` orthogonal projection (`Q^2 = Q`, `Qᵀ = Q`, and
`Q.rank = r`). -/
def IsRankOrthogonalProjection {ι : Type*} [Fintype ι]
    (r : ℕ) (Q : Matrix ι ι ℝ) : Prop :=
  Q * Q = Q ∧ Qᵀ = Q ∧ Q.rank = r

theorem isRankOrthogonalProjection_def {ι : Type*} [Fintype ι]
    (r : ℕ) (Q : Matrix ι ι ℝ) :
    IsRankOrthogonalProjection r Q = (Q * Q = Q ∧ Qᵀ = Q ∧ Q.rank = r) := by
  rfl

@[simp, grind =]
theorem isRankOrthogonalProjection_iff {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} :
    IsRankOrthogonalProjection r Q ↔ Q * Q = Q ∧ Qᵀ = Q ∧ Q.rank = r := by
  rfl

theorem IsRankOrthogonalProjection.mul_self {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) : Q * Q = Q :=
  hQ.1

theorem IsRankOrthogonalProjection.transpose_eq {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) : Qᵀ = Q :=
  hQ.2.1

theorem IsRankOrthogonalProjection.isHermitian {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) : Q.IsHermitian := by
  simpa [Matrix.IsHermitian] using hQ.2.1

theorem IsRankOrthogonalProjection.rank_eq {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) : Q.rank = r :=
  hQ.2.2

theorem IsRankOrthogonalProjection.posSemidef {ι : Type*} [Fintype ι]
    {r : ℕ} {Q : Matrix ι ι ℝ} (hQ : IsRankOrthogonalProjection r Q) : Q.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hQ.isHermitian, fun x ↦ ?_⟩
  have h1 : star x ⬝ᵥ Q *ᵥ x = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
    calc
      star x ⬝ᵥ Q *ᵥ x = x ⬝ᵥ (Q * Q) *ᵥ x := by rw [hQ.mul_self, star_trivial]
      _ = x ⬝ᵥ Qᵀ *ᵥ (Q *ᵥ x) := by rw [hQ.transpose_eq, Matrix.mulVec_mulVec]
      _ = (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

end Papers.arxiv_2603_28738
