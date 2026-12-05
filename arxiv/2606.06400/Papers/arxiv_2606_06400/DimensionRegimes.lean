module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk Mulder, "Analytic patch trees: branch
   interface inheritance and fractal dimension fields", arXiv:2606.06400 (v1),
   https://arxiv.org/abs/2606.06400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06400.HigherDimFoliation
public import Papers.arxiv_2606_06400.HigherDimRealisation
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real

/-!
# Patch Dimension versus Branching Dimension and Analytical Regimes

Formalization of Section 5.2 of Henk Mulder, *Analytic patch trees:
branch interface inheritance and fractal dimension fields* (`arXiv:2606.06400v1`), establishing the
independence and analytical regime classification of patch dimension, interface dimension,
embedding dimension, and branching dimension via contractive conformal iterated function systems
and higher-dimensional analytic patch trees, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `patchDim`, `interfaceDim`, `embeddingDim`, `stateDim`, `branchingDim`, `similarityBranchingDim`,
  `interfaceDim_eq_patchDim_sub_one`, `interfaceDim_and_patchDim_eq_dimH`: intrinsic dimension
  invariants of a `HigherDimPatchTree` and their identification with the Hausdorff dimensions of
  the transverse interface domain and full patch domain.
- `dimDiscrepancy`, `dimRatio`, `dimInvRatio`, `IsCombinedRegime`, `IsCombinedRatioRegime`,
  `IsGeometricRegimeGap`, `IsGeometricRegimeRatio`, `IsOperationalRegimeGap`,
  `IsOperationalRegimeRatio`, `not_geometric_and_operational_ratio`: additive and multiplicative
  predicates characterizing the combined ($d_p \approx d_b$), geometric ($d_p \ll d_b$), and
  operational ($d_p \gg d_b$) regimes and their mutual exclusivity.
- `cubeIdxEquiv`, `cubeCorner`, `unitCube`, `openCubeNbhd`, `cubeSubdivisionMap`,
  `isConformalIFS_cubeSubdivision`, `dimH_cubeSubdivision_eq`, `affineIFSPatchTree`: contractive
  $2^d$-branch cube-subdivision similarity conformal IFS with exact Hausdorff dimension
  $\log(2^d) / \log(1 / r)$ and canonical contractive affine-IFS `HigherDimAnalyticPatchTree`
  realisation for arbitrary $(n, e, N, r)$.
- `witness_geometricRegime`, `witness_combinedRegime`, `witness_operationalRegime`,
  `exists_geometricRegime_of_threshold`, `exists_operationalRegime_of_threshold`,
  `exists_combinedRegime_exact`: explicit witnesses and arbitrary-threshold realizability theorems
  across all three analytical regimes.

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Section 5.2: `patchDim` through `exists_combinedRegime_exact`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06400

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

/-! ### Section 1: Dimension Invariants and Regime Predicates -/

section DimensionRegimes

/-- Patch dimension $d_p = n + 1$ of a `HigherDimPatchTree N n m e`. -/
def patchDim {N n m e : ℕ} (_T : HigherDimPatchTree N n m e) : ℝ := ((n + 1 : ℕ) : ℝ)

/-- Transverse interface dimension $d_{\mathrm{int}} = n$ of a `HigherDimPatchTree N n m e`. -/
def interfaceDim {N n m e : ℕ} (_T : HigherDimPatchTree N n m e) : ℝ := (n : ℝ)

/-- Ambient Euclidean embedding dimension $e$ of a `HigherDimPatchTree N n m e`. -/
def embeddingDim {N n m e : ℕ} (_T : HigherDimPatchTree N n m e) : ℝ := (e : ℝ)

/-- Internal generator state-space dimension $m$ of a `HigherDimPatchTree N n m e`. -/
def stateDim {N n m e : ℕ} (_T : HigherDimPatchTree N n m e) : ℝ := (m : ℝ)

/-- Slice-dependent branching dimension $d_b(c) = \log N / \log(1 / (\rho_0(c)\,A^L))$ at
transverse interface coordinate $c$. -/
def branchingDim {n : ℕ} (N : ℕ) (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ) (c : Fin n → ℝ) : ℝ :=
  higherDimSliceDim N ρ₀ A L c

/-- Similarity branching dimension $d_b = \log N / \log(1 / r)$ of an $N$-branching homogeneous
contractive system with ratio $r$. -/
def similarityBranchingDim (N : ℕ) (r : ℝ) : ℝ := Real.log N / Real.log (1 / r)

/-- Explicit formula for `patchDim`. -/
lemma patchDim_def {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    patchDim T = ((n + 1 : ℕ) : ℝ) := by rfl

/-- Simp evaluation formula for `patchDim`. -/
@[simp, grind =]
lemma patchDim_apply {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    patchDim T = (n : ℝ) + 1 := by
  simp [patchDim]

/-- Explicit formula for `interfaceDim`. -/
lemma interfaceDim_def {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    interfaceDim T = (n : ℝ) := by rfl

/-- Simp evaluation formula for `interfaceDim`. -/
@[simp, grind =]
lemma interfaceDim_apply {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    interfaceDim T = (n : ℝ) := by rfl

/-- Explicit formula for `embeddingDim`. -/
lemma embeddingDim_def {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    embeddingDim T = (e : ℝ) := by rfl

/-- Simp evaluation formula for `embeddingDim`. -/
@[simp, grind =]
lemma embeddingDim_apply {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    embeddingDim T = (e : ℝ) := by rfl

/-- Explicit formula for `stateDim`. -/
lemma stateDim_def {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    stateDim T = (m : ℝ) := by rfl

/-- Simp evaluation formula for `stateDim`. -/
@[simp, grind =]
lemma stateDim_apply {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    stateDim T = (m : ℝ) := by rfl

/-- Explicit unfolding of `branchingDim` in terms of `higherDimSliceDim`. -/
lemma branchingDim_def {n : ℕ} (N : ℕ) (ρ₀ : (Fin n → ℝ) → ℝ) (A L : ℝ) (c : Fin n → ℝ) :
    branchingDim N ρ₀ A L c = higherDimSliceDim N ρ₀ A L c := by rfl

/-- Explicit formula for `similarityBranchingDim`. -/
lemma similarityBranchingDim_def (N : ℕ) (r : ℝ) :
    similarityBranchingDim N r = Real.log N / Real.log (1 / r) := by rfl

/-- Identification of `branchingDim` with `similarityBranchingDim` evaluated at
`higherDimSliceContraction`. -/
theorem branchingDim_eq_similarityBranchingDim {n : ℕ} (N : ℕ) (ρ₀ : (Fin n → ℝ) → ℝ)
    (A L : ℝ) (c : Fin n → ℝ) :
    branchingDim N ρ₀ A L c = similarityBranchingDim N (higherDimSliceContraction ρ₀ A L c) := by
  rw [branchingDim_def, higherDimSliceDim_apply, similarityBranchingDim_def]

/-- Codimension-one relation $d_{\mathrm{int}} = d_p - 1 \ge 0$ and $d_p \ge 1$ for every
`HigherDimPatchTree`. -/
theorem interfaceDim_eq_patchDim_sub_one {N n m e : ℕ} (T : HigherDimPatchTree N n m e) :
    1 ≤ patchDim T ∧ interfaceDim T = patchDim T - 1 ∧ 0 ≤ interfaceDim T := by
  simp only [patchDim_def, interfaceDim_def, Nat.cast_add, Nat.cast_one]
  exact ⟨by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n], by ring, Nat.cast_nonneg n⟩

/-- When all side lengths $W_i$ and depth $L$ are strictly positive, the Hausdorff dimensions of
the transverse interface domain and full patch domain equal `interfaceDim T` and `patchDim T`. -/
theorem interfaceDim_and_patchDim_eq_dimH {N n m e : ℕ} (T : HigherDimPatchTree N n m e)
    (hW : ∀ i : Fin n, 0 < T.W i) (hL : 0 < T.L) :
    dimH (hyperrectDomain T.W) = ENNReal.ofReal (interfaceDim T) ∧
      dimH (hyperrectDomain (Fin.snoc (α := fun _ ↦ ℝ) T.W T.L)) =
        ENNReal.ofReal (patchDim T) := by
  have hWL : ∀ i : Fin (n + 1), 0 < Fin.snoc (α := fun _ ↦ ℝ) T.W T.L i :=
    Fin.lastCases (by simpa using hL) fun j ↦ by simpa using hW j
  simp only [interfaceDim_def, patchDim_def, ENNReal.ofReal_natCast]
  exact ⟨(dimH_hyperrectDomain hW).2, (dimH_hyperrectDomain hWL).2⟩

/-- Absolute dimension discrepancy $|d_p - d_b|$ between patch dimension and branching dimension. -/
def dimDiscrepancy (d_p d_b : ℝ) : ℝ := |d_p - d_b|

/-- Simp evaluation formula for `dimDiscrepancy`. -/
@[simp, grind =]
lemma dimDiscrepancy_apply (d_p d_b : ℝ) : dimDiscrepancy d_p d_b = |d_p - d_b| := by rfl

/-- Ratio $d_b / d_p$ of branching dimension to patch dimension. -/
def dimRatio (d_p d_b : ℝ) : ℝ := d_b / d_p

/-- Simp evaluation formula for `dimRatio`. -/
@[simp, grind =]
lemma dimRatio_apply (d_p d_b : ℝ) : dimRatio d_p d_b = d_b / d_p := by rfl

/-- Inverse ratio $d_p / d_b$ of patch dimension to branching dimension. -/
def dimInvRatio (d_p d_b : ℝ) : ℝ := d_p / d_b

/-- Simp evaluation formula for `dimInvRatio`. -/
@[simp, grind =]
lemma dimInvRatio_apply (d_p d_b : ℝ) : dimInvRatio d_p d_b = d_p / d_b := by rfl

/-- Additive combined-regime predicate $|d_p - d_b| \le \varepsilon$ ($d_p \approx d_b$). -/
def IsCombinedRegime (ε d_p d_b : ℝ) : Prop := dimDiscrepancy d_p d_b ≤ ε

/-- Simp characterization of `IsCombinedRegime`. -/
@[simp, grind =]
lemma isCombinedRegime_iff (ε d_p d_b : ℝ) :
    IsCombinedRegime ε d_p d_b ↔ |d_p - d_b| ≤ ε := by
  simp [IsCombinedRegime]

/-- Multiplicative combined-regime predicate $(1 - \delta) d_p \le d_b \le (1 + \delta) d_p$. -/
def IsCombinedRatioRegime (δ d_p d_b : ℝ) : Prop := (1 - δ) * d_p ≤ d_b ∧ d_b ≤ (1 + δ) * d_p

/-- Simp characterization of `IsCombinedRatioRegime`. -/
@[simp, grind =]
lemma isCombinedRatioRegime_iff (δ d_p d_b : ℝ) :
    IsCombinedRatioRegime δ d_p d_b ↔ (1 - δ) * d_p ≤ d_b ∧ d_b ≤ (1 + δ) * d_p := Iff.rfl

/-- Additive geometric-regime predicate $d_p + M \le d_b$ ($d_p \ll d_b$). -/
def IsGeometricRegimeGap (M d_p d_b : ℝ) : Prop := d_p + M ≤ d_b

/-- Simp characterization of `IsGeometricRegimeGap`. -/
@[simp, grind =]
lemma isGeometricRegimeGap_iff (M d_p d_b : ℝ) :
    IsGeometricRegimeGap M d_p d_b ↔ d_p + M ≤ d_b := Iff.rfl

/-- Multiplicative geometric-regime predicate $\kappa\,d_p \le d_b$ ($d_p \ll d_b$). -/
def IsGeometricRegimeRatio (κ d_p d_b : ℝ) : Prop := κ * d_p ≤ d_b

/-- Simp characterization of `IsGeometricRegimeRatio`. -/
@[simp, grind =]
lemma isGeometricRegimeRatio_iff (κ d_p d_b : ℝ) :
    IsGeometricRegimeRatio κ d_p d_b ↔ κ * d_p ≤ d_b := Iff.rfl

/-- Additive operational-regime predicate $d_b + M \le d_p$ ($d_p \gg d_b$). -/
def IsOperationalRegimeGap (M d_p d_b : ℝ) : Prop := d_b + M ≤ d_p

/-- Simp characterization of `IsOperationalRegimeGap`. -/
@[simp, grind =]
lemma isOperationalRegimeGap_iff (M d_p d_b : ℝ) :
    IsOperationalRegimeGap M d_p d_b ↔ d_b + M ≤ d_p := Iff.rfl

/-- Multiplicative operational-regime predicate $\kappa\,d_b \le d_p$ ($d_p \gg d_b$). -/
def IsOperationalRegimeRatio (κ d_p d_b : ℝ) : Prop := κ * d_b ≤ d_p

/-- Simp characterization of `IsOperationalRegimeRatio`. -/
@[simp, grind =]
lemma isOperationalRegimeRatio_iff (κ d_p d_b : ℝ) :
    IsOperationalRegimeRatio κ d_p d_b ↔ κ * d_b ≤ d_p := Iff.rfl

/-- Mutual exclusivity of the geometric and operational ratio regimes for any factor $\kappa > 1$
and positive dimensions $d_p, d_b > 0$. -/
theorem not_geometric_and_operational_ratio {κ d_p d_b : ℝ} (hκ : 1 < κ)
    (hp : 0 < d_p) (hb : 0 < d_b)
    (hg : IsGeometricRegimeRatio κ d_p d_b) (ho : IsOperationalRegimeRatio κ d_p d_b) : False :=
  lt_asymm ((lt_mul_of_one_lt_left hp hκ).trans_le hg)
    ((lt_mul_of_one_lt_left hb hκ).trans_le ho)

/-! ### Section 2: Contractive Cube-Subdivision Conformal IFS and Affine Patch Tree Builder -/

/-- Canonical equivalence indexing the $2^d$ binary hypercube vertices by `Fin (2 ^ d)`. -/
def cubeIdxEquiv (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → Fin 2) :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin d → Fin 2) = 2 ^ d)).symm

/-- Binary hypercube vertex $v_k \in \{0, 1\}^d \subseteq \mathbb{R}^d$ indexed by
$k \in \mathrm{Fin}(2^d)$. -/
def cubeCorner (d : ℕ) (k : Fin (2 ^ d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ ((cubeIdxEquiv d k i : ℕ) : ℝ))

/-- Closed unit hypercube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Bounded open hypercube $(-1 / 2, 3 / 2)^d \subseteq \mathbb{R}^d$ enclosing `unitCube d`. -/
def openCubeNbhd (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2)}

/-- Contractive similarity map $S_k(x) = r x + (1 - r) v_k$ contracting toward hypercube corner
$v_k \in \{0, 1\}^d$. -/
def cubeSubdivisionMap (d : ℕ) (r : ℝ) (k : Fin (2 ^ d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  r • x + (1 - r) • cubeCorner d k

private lemma norm_fderiv_cubeSubdivisionMap {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr₀ : 0 < r)
    (k : Fin (2 ^ d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (cubeSubdivisionMap d r k) x‖ = r := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp at this⟩⟩
  have hf : HasFDerivAt (cubeSubdivisionMap d r k)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := by
    have heq : cubeSubdivisionMap d r k = fun y ↦ r • y + (1 - r) • cubeCorner d k := rfl
    rw [heq]; exact ((hasFDerivAt_id x).const_smul r).add_const _
  rw [hf.fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg hr₀.le]

/-- For every $d \ge 1$ and $r \in (0, 1 / 2]$, `cubeSubdivisionMap d r` forms a similarity
`Dynamics.IsConformalIFS` on `unitCube d` and `openCubeNbhd d`. -/
theorem isConformalIFS_cubeSubdivision {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    Dynamics.IsConformalIFS (cubeSubdivisionMap d r) (unitCube d) (openCubeNbhd d) := by
  let toE : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  have hX_eq : unitCube d = toE '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [unitCube, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      Set.mem_Icc, true_implies]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  have hV_eq :
      openCubeNbhd d = toE '' (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (3 / 2)) := by
    ext x; simp only [openCubeNbhd, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      Set.mem_Ioo, true_implies]
    exact ⟨fun h ↦ ⟨x.ofLp, h, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  have hint_eq :
      interior (unitCube d) = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo 0 1} := by
    have h1 : toE '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) =
        toE.toHomeomorph '' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := rfl
    rw [hX_eq, h1, ← toE.toHomeomorph.image_interior, interior_pi_set Set.finite_univ]
    ext x; simp only [interior_Icc, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h ↦ ⟨x.ofLp, h, rfl⟩⟩
  have hV_open : IsOpen (openCubeNbhd d) := by
    have h1 : openCubeNbhd d =
        toE.toHomeomorph '' (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (-1 / 2 : ℝ) (3 / 2)) := hV_eq
    rw [h1]
    exact toE.toHomeomorph.isOpen_image.mpr (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  have hbd_V : Bornology.IsBounded (openCubeNbhd d) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
    refine ⟨2 * (d : ℝ), fun x hx ↦ ?_⟩; rw [mem_closedBall, dist_zero_right]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsq : ‖x‖ ^ 2 ≤ (2 * (d : ℝ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _ : Fin d, (2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hxi := hx i
            rw [Real.norm_eq_abs, sq_le_sq, abs_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_le]
            exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
        _ = (d : ℝ) * (2 : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ (2 * (d : ℝ)) ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hcone : ∃ c₀ > 0, ∀ x ∈ unitCube d, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      c₀ * ρ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤
        (volume (ball x ρ ∩ interior (unitCube d))).toReal := by
    refine ⟨(1 / (2 * (d : ℝ))) ^ d, by positivity, fun x hx ρ hρ ↦ ?_⟩
    let δ : ℝ := ρ / (2 * (d : ℝ))
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hδ_pos : 0 < δ := div_pos hρ.1 (by positivity)
    have hδ_half : δ < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith [hρ.2]
    let a : Fin d → ℝ := fun i ↦ if x i ≤ 1 / 2 then x i else x i - δ
    let box : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (a i) (a i + δ)
    let B : Set (EuclideanSpace ℝ (Fin d)) := toE '' box
    have hB_sub : B ⊆ ball x ρ ∩ interior (unitCube d) := by
      rintro y ⟨z, hz, rfl⟩
      have hy_int : ∀ i : Fin d, (toE z) i ∈ Set.Ioo 0 1 := fun i ↦ by
        have hzi : z i ∈ Set.Ioo (a i) (a i + δ) := hz i trivial
        rcases le_or_gt (x i) (1 / 2) with hle | hgt
        · simp only [a, hle, ↓reduceIte] at hzi
          exact ⟨(hx i).1.trans_lt hzi.1, hzi.2.trans (by linarith)⟩
        · simp only [a, hgt.not_ge, ↓reduceIte] at hzi
          change z i ∈ Set.Ioo 0 1
          exact ⟨by linarith [hzi.1], by linarith [hzi.2, (hx i).2]⟩
      have hdist : dist (toE z) x < ρ := by
        have hsq : dist (toE z) x ^ 2 < ρ ^ 2 := by
          rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
          have hterm : ∀ i : Fin d, ‖(toE z - x) i‖ ^ 2 < δ ^ 2 := fun i ↦ by
            have hzi : z i ∈ Set.Ioo (a i) (a i + δ) := hz i trivial
            rw [Real.norm_eq_abs, sq_lt_sq, abs_abs, abs_of_pos hδ_pos, abs_lt]
            change -δ < z i - x i ∧ z i - x i < δ
            rcases le_or_gt (x i) (1 / 2) with hle | hgt
            · simp only [a, hle, ↓reduceIte] at hzi
              exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
            · simp only [a, hgt.not_ge, ↓reduceIte] at hzi
              exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
          have hsum_lt : ∑ i : Fin d, ‖(toE z - x) i‖ ^ 2 < ∑ _ : Fin d, δ ^ 2 :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i _ ↦ hterm i
          refine hsum_lt.trans_le ?_; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hdδ : (d : ℝ) * δ = ρ / 2 := by dsimp [δ]; field_simp [hd_pos.ne']
          calc (d : ℝ) * δ ^ 2 ≤ (d : ℝ) ^ 2 * δ ^ 2 :=
                mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg δ)
            _ = (ρ / 2) ^ 2 := by rw [← mul_pow, hdδ]
            _ ≤ ρ ^ 2 := by nlinarith [hρ.1]
        exact lt_of_pow_lt_pow_left₀ 2 hρ.1.le hsq
      rw [hint_eq]; exact ⟨mem_ball.mpr hdist, hy_int⟩
    have hvol_B : volume B = ENNReal.ofReal (δ ^ d) := by
      have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' box = B := by
        ext y; simp only [Set.mem_preimage, MeasurableEquiv.coe_toLp_symm, B, Set.mem_image]
        exact ⟨fun h ↦ ⟨y.ofLp, h, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact hz⟩
      rw [← hpre,
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
        Real.volume_pi_Ioo]
      simp [ENNReal.ofReal_pow hδ_pos.le]
    have htoReal : (volume B).toReal ≤ (volume (ball x ρ ∩ interior (unitCube d))).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
        (measure_mono inter_subset_left)) (measure_mono hB_sub)
    rw [hvol_B, ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le d)] at htoReal
    simpa [finrank_euclideanSpace_fin, δ, div_eq_mul_inv, mul_pow, mul_comm] using htoReal
  have hfin2 : ∀ u : Fin 2, u = 0 ∨ u = 1 := fun u ↦ by fin_cases u <;> simp
  have hcoord : ∀ k (x : EuclideanSpace ℝ (Fin d)) i,
      (cubeSubdivisionMap d r k x) i =
        r * x i + (if cubeIdxEquiv d k i = 0 then 0 else 1 - r) := fun k x i ↦ by
    simp only [cubeSubdivisionMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cubeCorner]
    rcases hfin2 (cubeIdxEquiv d k i) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hS_fderiv : ∀ k x, HasFDerivAt (cubeSubdivisionMap d r k)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := fun k x ↦ by
    have heq : cubeSubdivisionMap d r k = fun y ↦ r • y + (1 - r) • cubeCorner d k := rfl
    rw [heq]; exact ((hasFDerivAt_id x).const_smul r).add_const _
  have hW_fderiv : ∀ w : Dynamics.Word (Fin (2 ^ d)), ∀ x,
      HasFDerivAt (Dynamics.wordMap (cubeSubdivisionMap d r) w)
        ((r ^ w.length) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := fun w ↦ by
    induction w with
    | nil => intro x; simpa using hasFDerivAt_id x
    | cons k u ih =>
      intro x; rw [Dynamics.wordMap_cons]
      have hcomp : (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).comp
          ((r ^ u.length) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) =
          (r ^ (k :: u).length) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
        ext y; simp only [ContinuousLinearMap.coe_comp, FunLike.coe_smul,
          ContinuousLinearMap.coe_id', Pi.smul_apply, smul_eq_mul, Function.comp_apply, id_eq,
          PiLp.smul_apply, List.length_cons, pow_succ']; ring
      exact hcomp ▸ (hS_fderiv k _).comp x (ih x)
  have hS_cont : ∀ k, Continuous (fderiv ℝ (cubeSubdivisionMap d r k)) := fun k ↦ by
    rw [show fderiv ℝ (cubeSubdivisionMap d r k) =
        fun _ ↦ r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) from
      funext fun x ↦ (hS_fderiv k x).fderiv]
    exact continuous_const
  refine ⟨inferInstance, ⟨⟨0, Nat.pow_pos (by norm_num)⟩⟩,
    hX_eq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image toE.continuous,
    hX_eq ▸ ((convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1).isConnected
      (Set.univ_pi_nonempty_iff.mpr fun _ ↦ ⟨0, by norm_num, by norm_num⟩)).image _
      toE.continuous.continuousOn,
    ⟨toE (fun _ ↦ 1 / 2), by rw [hint_eq]; intro i; change (1 / 2 : ℝ) ∈ _; norm_num⟩,
    fun k x hx i ↦ ?_, fun k x hx ↦ ?_, fun k₁ k₂ hne ↦ ?_, hcone, hV_open, hbd_V,
    hV_eq ▸ ((convex_pi fun _ _ ↦ convex_Ioo (-1 / 2 : ℝ) (3 / 2)).isConnected
      (Set.univ_pi_nonempty_iff.mpr fun _ ↦ ⟨0, by norm_num, by norm_num⟩)).image _
      toE.continuous.continuousOn,
    fun x hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩,
    fun k x hx i ↦ ?_, fun k ↦ ?_, fun k x _ y _ hxy ↦ ?_,
    fun k ↦
      (contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hS_fderiv k x).differentiableAt,
        hS_cont k⟩).contDiffOn,
    ⟨1, zero_lt_one, fun k ↦ ⟨0, fun x _ y _ ↦ by simp [fun z ↦ (hS_fderiv k z).fderiv]⟩⟩,
    fun k x _ ↦ ⟨_, hS_fderiv k x, isConformalMap_const_smul hr₀.ne'⟩,
    ⟨3 / 4, ⟨by norm_num, by norm_num⟩, fun k x _ ↦ by
      rw [norm_fderiv_cubeSubdivisionMap hd hr₀ k x]; linarith⟩,
    ⟨1, le_rfl, fun w x _ y _ ↦ by
      rw [(hW_fderiv w y).fderiv, (hW_fderiv w x).fderiv, one_mul]⟩⟩
  · have hxi := hx i; rw [hcoord k x i, Set.mem_Icc]; split_ifs
    · exact ⟨by nlinarith [mul_nonneg hr₀.le hxi.1],
        by nlinarith [mul_le_mul_of_nonneg_left hxi.2 hr₀.le]⟩
    · exact ⟨by nlinarith [mul_nonneg hr₀.le hxi.1],
        by nlinarith [mul_le_mul_of_nonneg_left hxi.2 hr₀.le]⟩
  · rw [hint_eq] at hx ⊢; intro i; have hxi := hx i; rw [hcoord k x i, Set.mem_Ioo]; split_ifs
    · exact ⟨by nlinarith [mul_pos hr₀ hxi.1], by nlinarith [mul_lt_mul_of_pos_left hxi.2 hr₀]⟩
    · exact ⟨by nlinarith [mul_pos hr₀ hxi.1], by nlinarith [mul_lt_mul_of_pos_left hxi.2 hr₀]⟩
  · dsimp only; rw [hint_eq, Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h ↦ hne ((cubeIdxEquiv d).injective h))
    have hco := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hxy
    rw [hcoord k₁ x i, hcoord k₂ y i] at hco
    rcases hfin2 (cubeIdxEquiv d k₁ i) with h10 | h11 <;>
      rcases hfin2 (cubeIdxEquiv d k₂ i) with h20 | h21
    · exact hi (h10.trans h20.symm)
    · simp only [h10, h21, ↓reduceIte, Fin.reduceEq] at hco
      nlinarith [mul_lt_mul_of_pos_left (hx i).2 hr₀, mul_lt_mul_of_pos_left (hy i).1 hr₀]
    · simp only [h11, h20, ↓reduceIte, Fin.reduceEq] at hco
      nlinarith [mul_lt_mul_of_pos_left (hx i).1 hr₀, mul_lt_mul_of_pos_left (hy i).2 hr₀]
    · exact hi (h11.trans h21.symm)
  · have hxi := hx i; rw [hcoord k x i, Set.mem_Ioo]
    have h_low : -1 / 2 * r < r * x i := by
      nlinarith [mul_pos hr₀ (by linarith [hxi.1] : 0 < x i + 1 / 2)]
    have h_hi : r * x i < 3 / 2 * r := by
      nlinarith [mul_pos hr₀ (by linarith [hxi.2] : 0 < 3 / 2 - x i)]
    split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩
  · let eS : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      { toFun := cubeSubdivisionMap d r k
        invFun y := r⁻¹ • (y - (1 - r) • cubeCorner d k)
        left_inv x := by simp [cubeSubdivisionMap, hr₀.ne']
        right_inv y := by simp [cubeSubdivisionMap, hr₀.ne']
        continuous_toFun := by
          change Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ r • x + (1 - r) • cubeCorner d k)
          exact ((continuous_id : Continuous (id : EuclideanSpace ℝ (Fin d) → _)).const_smul r).add
            continuous_const
        continuous_invFun := by fun_prop }
    exact eS.isOpen_image.mpr hV_open
  · simp only [cubeSubdivisionMap, add_right_cancel_iff] at hxy
    exact smul_right_injective (EuclideanSpace ℝ (Fin d)) hr₀.ne' hxy

/-- Exact Hausdorff dimension `dimH limitSet = ENNReal.ofReal (similarityBranchingDim (2 ^ d) r)`
for `isConformalIFS_cubeSubdivision`. -/
theorem dimH_cubeSubdivision_eq {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    dimH (isConformalIFS_cubeSubdivision hd hr₀ hr₁).limitSet =
      ENNReal.ofReal (similarityBranchingDim (2 ^ d) r) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp at this⟩⟩
  have hr_lt : r < 1 := hr₁.trans_lt (by norm_num)
  have h2d : (1 : ℝ) ≤ (2 ^ d : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℕ) := by positivity
  have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr₀).mpr hr_lt)
  have hsum : ∑' _ : Fin (2 ^ d), r ^ similarityBranchingDim (2 ^ d) r = 1 := by
    have hrpow : r ^ similarityBranchingDim (2 ^ d) r = ((2 ^ d : ℕ) : ℝ)⁻¹ := by
      rw [similarityBranchingDim, Real.rpow_def_of_pos hr₀,
        show Real.log r = - Real.log (1 / r) by rw [one_div, Real.log_inv, neg_neg]]
      have harg : -Real.log (1 / r) * (Real.log ((2 ^ d : ℕ) : ℝ) / Real.log (1 / r)) =
          -Real.log ((2 ^ d : ℕ) : ℝ) := by field_simp [hlog_pos.ne']
      rw [harg, Real.exp_neg, Real.exp_log h2d_pos]
    simp [hrpow, Finset.card_univ, Fintype.card_fin]
  exact (isConformalIFS_cubeSubdivision hd hr₀ hr₁).dimH_limitSet_eq_of_similarity_tsum_eq_one
    (c := fun _ ↦ r) (fun k x _ ↦ norm_fderiv_cubeSubdivisionMap hd hr₀ k x)
    (div_nonneg (Real.log_nonneg h2d) hlog_pos.le) hsum

/-- Dyadic evaluation $\log(2^d) / \log 2 = d$ for `similarityBranchingDim (2 ^ d) (1 / 2)`. -/
theorem similarityBranchingDim_two_pow_half (d : ℕ) :
    similarityBranchingDim (2 ^ d) (1 / 2) = (d : ℝ) := by
  rw [similarityBranchingDim, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    show (1 / (1 / 2 : ℝ)) = 2 by norm_num]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Evaluation `similarityBranchingDim 2 (1 / 4) = 1 / 2`. -/
theorem similarityBranchingDim_two_quarter :
    similarityBranchingDim 2 (1 / 4) = 1 / 2 := by
  rw [similarityBranchingDim, show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
    Real.log_pow, Nat.cast_ofNat]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

private lemma wordMap_affine_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {S : Fin N → E → E} {r : ℝ} {b : Fin N → E} (hS : ∀ k x, S k x = r • x + b k)
    (u : Dynamics.Word (Fin N)) :
    ∃ c : E, ∀ x : E, Dynamics.wordMap S u x = r ^ u.length • x + c := by
  induction u with
  | nil => exact ⟨0, fun x ↦ by simp⟩
  | cons k u ih =>
    obtain ⟨c, hc⟩ := ih; refine ⟨r • c + b k, fun x ↦ ?_⟩
    rw [Dynamics.wordMap_cons, Function.comp_apply, hS, hc, smul_add, smul_smul,
      List.length_cons, pow_succ']; abel

/-- Canonical contractive affine-IFS `HigherDimAnalyticPatchTree` of patch dimension $n + 1$,
interface dimension $n$, and embedding/state dimension $e$. -/
def affineIFSPatchTree (n e N : ℕ) (he : 1 ≤ e) (r : ℝ)
    (b : Fin N → EuclideanSpace ℝ (Fin e)) : HigherDimAnalyticPatchTree N n e e :=
  let e₀ : EuclideanSpace ℝ (Fin e) := EuclideanSpace.single ⟨0, he⟩ (1 : ℝ)
  let rootLin : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun s := s (Fin.last n) / 2 + (∑ j : Fin n, s (Fin.castSucc j)) / (2 * ((n : ℝ) + 1))
      map_add' s t := by simp [Finset.sum_add_distrib]; ring
      map_smul' a s := by simp [← Finset.mul_sum]; ring }
  let S : Fin N → EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin e) := fun k x ↦ r • x + b k
  let st : Dynamics.Word (Fin N) → (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin e) :=
    fun w s ↦ Dynamics.wordMap S w.reverse (rootLin s • e₀)
  let sysW : Dynamics.Word (Fin N) → HigherDimGeneratorSystem (n + 1) e := fun w ↦
    { V i _ _ := (r ^ w.length * rootLin (Pi.single i 1)) • e₀ }
  let tr : Dynamics.Word (Fin N) → Fin N →
      EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin e) :=
    fun w k x ↦ S k (x - (r ^ w.length / 2) • e₀)
  have hst_aff : ∀ w, ∃ c : EuclideanSpace ℝ (Fin e),
      ∀ s, st w s = (r ^ w.length * rootLin s) • e₀ + c := fun w ↦ by
    obtain ⟨c, hc⟩ := wordMap_affine_eq (S := S) (r := r) (b := b) (fun _ _ ↦ rfl) w.reverse
    exact ⟨c, fun s ↦ by simp [st, hc, List.length_reverse, mul_smul]⟩
  have hsol : ∀ w, IsHigherDimGeneratorSolOn (sysW w) (st w) Set.univ := fun w ↦
    (isHigherDimGeneratorSolOn_iff _ _ _).mpr fun s _ i ↦ by
      obtain ⟨c, hc⟩ := hst_aff w
      have hupd : ∀ t : ℝ, rootLin (Function.update s i t) =
          rootLin s + (t - s i) * rootLin (Pi.single i 1) := fun t ↦ by
        have h : Function.update s i t = s + (t - s i) • Pi.single i (1 : ℝ) := by
          ext k; by_cases hk : k = i <;> simp [hk, Function.update_of_ne]
        rw [h, map_add, map_smul, smul_eq_mul]
      have hEq : (fun t : ℝ ↦ st w (Function.update s i t)) =
          fun t : ℝ ↦ ((t - s i) * (r ^ w.length * rootLin (Pi.single i 1))) • e₀ +
            ((r ^ w.length * rootLin s) • e₀ + c) := by
        ext t k; rw [hc, hupd]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hder : HasDerivAt (fun t : ℝ ↦
          ((t - s i) * (r ^ w.length * rootLin (Pi.single i 1))) • e₀ +
            ((r ^ w.length * rootLin s) • e₀ + c))
          ((r ^ w.length * rootLin (Pi.single i 1)) • e₀) (s i) := by
        simpa using (((hasDerivAt_id (s i)).sub_const (s i)).mul_const
          (r ^ w.length * rootLin (Pi.single i 1))).smul_const e₀ |>.add_const
          ((r ^ w.length * rootLin s) • e₀ + c)
      rw [← hEq] at hder; exact hder
  { W := fun _ ↦ 1
    L := 1
    hW _ := zero_le_one
    hL := zero_le_one
    sys := sysW
    transport := tr
    proj := id
    state := st
    sol_state w := (hsol w).mono (Set.subset_univ _)
    inherited_state w k := (isHigherDimInheritedBoundaryData_iff _ _ _ _ _).mpr fun c _ ↦ by
      obtain ⟨c₀, hc₀⟩ := wordMap_affine_eq (S := S) (r := r) (b := b) (fun _ _ ↦ rfl) w.reverse
      have hsn : Fin.snoc (α := fun _ ↦ ℝ) c 1 =
          Fin.snoc (α := fun _ ↦ ℝ) c 0 + Pi.single (Fin.last n) (1 : ℝ) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      have hlast : rootLin (Pi.single (Fin.last n) 1) = 1 / 2 := by
        simp [rootLin, Fin.castSucc_ne_last]
      have hsub : st w (Fin.snoc (α := fun _ ↦ ℝ) c 1) - (r ^ w.length / 2) • e₀ =
          st w (Fin.snoc (α := fun _ ↦ ℝ) c 0) := by
        simp only [st, hc₀, List.length_reverse, hsn, map_add, hlast, add_smul, smul_add]
        have hhalf : r ^ w.length • ((1 / 2 : ℝ) • e₀) = (r ^ w.length / 2) • e₀ := by
          rw [smul_smul]; ring_nf
        rw [hhalf]; abel
      have hgoal : st (w ++ [k]) (Fin.snoc (α := fun _ ↦ ℝ) c 0) =
          S k (st w (Fin.snoc (α := fun _ ↦ ℝ) c 0)) := by
        simp [st, List.reverse_append, Dynamics.wordMap_cons]
      rw [hgoal, ← hsub]
    domNbhd _ := Set.univ
    stateNbhd _ := Set.univ
    isOpen_domNbhd _ := isOpen_univ
    patchDomain_subset _ := Set.subset_univ _
    isOpen_stateNbhd _ := isOpen_univ
    analytic_V _ _ := analyticOnNhd_const
    compatible w := (isHigherDimFrobeniusCompatibleOn_iff _ _).mpr fun p _ i j ↦ by simp [sysW]
    analytic_transport w k := by
      have heq : tr w k = fun x ↦ r • x + (b k - r • ((r ^ w.length / 2) • e₀)) := by
        ext x _
        simp only [tr, S, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact ((r • ContinuousLinearMap.id ℝ _).analyticOnNhd Set.univ).add analyticOnNhd_const
    analytic_state w := by
      obtain ⟨c, hc⟩ := hst_aff w
      rw [show st w = fun s ↦ ((r ^ w.length • rootLin.toContinuousLinearMap) s) • e₀ + c from
        funext fun s ↦ by simp [hc, mul_smul]]
      exact (((r ^ w.length • rootLin.toContinuousLinearMap).analyticOnNhd Set.univ).smul
        analyticOnNhd_const).add analyticOnNhd_const
    sol_state_nbhd := hsol
    analytic_proj := analyticOnNhd_id }

/-! ### Section 3: Explicit Witnesses and Arbitrary-Threshold Regime Realizability -/

/-- **Geometric regime witness ($d_p = 1 < 3 = d_b$)**: 1-D patch (`n = 0`) with 8-branch CIFS. -/
theorem witness_geometricRegime :
    let T := affineIFSPatchTree 0 3 8 (by norm_num) (1 / 2)
      (fun k ↦ (1 / 2 : ℝ) • cubeCorner 3 k)
    let hcifs := isConformalIFS_cubeSubdivision (d := 3) (by norm_num)
      (r := 1 / 2) (by norm_num) (by norm_num)
    let d_p := patchDim T.toHigherDimPatchTree
    let d_b := similarityBranchingDim 8 (1 / 2)
    d_p = 1 ∧ interfaceDim T.toHigherDimPatchTree = 0 ∧
      embeddingDim T.toHigherDimPatchTree = 3 ∧ d_b = 3 ∧
      dimH hcifs.limitSet = ENNReal.ofReal d_b ∧
      d_p < d_b ∧ IsGeometricRegimeGap 2 d_p d_b ∧ IsGeometricRegimeRatio 3 d_p d_b := by
  have hd3 := dimH_cubeSubdivision_eq (d := 3) (by norm_num) (r := 1 / 2)
    (by norm_num) (by norm_num)
  rw [similarityBranchingDim_two_pow_half 3] at hd3
  have hdb : similarityBranchingDim 8 (1 / 2) = 3 := by
    simpa using similarityBranchingDim_two_pow_half 3
  have hdb' : similarityBranchingDim 8 (2⁻¹ : ℝ) = 3 := by simpa using hdb
  refine ⟨by simp [patchDim], by simp [interfaceDim], by simp [embeddingDim], hdb,
    hd3.trans (by rw [hdb]; norm_num), ?_, ?_, ?_⟩
  · simp [patchDim, hdb']
  · simp [IsGeometricRegimeGap, patchDim, hdb']; norm_num
  · simp [IsGeometricRegimeRatio, patchDim, hdb']

/-- **Combined regime witness ($d_p = 2 = d_b$, plus $d_p = 2, d_b = 1$)**: 2-D patch with
4-branch CIFS ($d_b = 2$) and 2-branch binary CIFS ($d_b = 1$). -/
theorem witness_combinedRegime :
    let T := affineIFSPatchTree 1 2 4 (by norm_num) (1 / 2)
      (fun k ↦ (1 / 2 : ℝ) • cubeCorner 2 k)
    let hcifs4 := isConformalIFS_cubeSubdivision (d := 2) (by norm_num)
      (r := 1 / 2) (by norm_num) (by norm_num)
    let hcifs2 := isConformalIFS_cubeSubdivision (d := 1) (by norm_num)
      (r := 1 / 2) (by norm_num) (by norm_num)
    patchDim T.toHigherDimPatchTree = 2 ∧ interfaceDim T.toHigherDimPatchTree = 1 ∧
      embeddingDim T.toHigherDimPatchTree = 2 ∧ similarityBranchingDim 4 (1 / 2) = 2 ∧
      dimH hcifs4.limitSet = ENNReal.ofReal 2 ∧
      dimDiscrepancy (patchDim T.toHigherDimPatchTree) (similarityBranchingDim 4 (1 / 2)) = 0 ∧
      (∀ ε : ℝ, 0 ≤ ε →
        IsCombinedRegime ε (patchDim T.toHigherDimPatchTree) (similarityBranchingDim 4 (1 / 2))) ∧
      similarityBranchingDim 2 (1 / 2) = 1 ∧ dimH hcifs2.limitSet = ENNReal.ofReal 1 := by
  have hd4 := dimH_cubeSubdivision_eq (d := 2) (by norm_num) (r := 1 / 2)
    (by norm_num) (by norm_num)
  have hd2 := dimH_cubeSubdivision_eq (d := 1) (by norm_num) (r := 1 / 2)
    (by norm_num) (by norm_num)
  rw [similarityBranchingDim_two_pow_half 2] at hd4
  rw [similarityBranchingDim_two_pow_half 1] at hd2
  have hb4 : similarityBranchingDim 4 (1 / 2) = 2 := by
    simpa using similarityBranchingDim_two_pow_half 2
  have hb4' : similarityBranchingDim 4 (2⁻¹ : ℝ) = 2 := by simpa using hb4
  have hb2 : similarityBranchingDim 2 (1 / 2) = 1 := by
    simpa using similarityBranchingDim_two_pow_half 1
  refine ⟨by simp [patchDim], by simp [interfaceDim], by simp [embeddingDim], hb4,
    by simpa using hd4, ?_, fun ε hε ↦ ?_, hb2, by simpa using hd2⟩
  · simp [dimDiscrepancy, patchDim, hb4']
  · simpa [IsCombinedRegime, dimDiscrepancy, patchDim, hb4'] using hε

/-- **Operational regime witness ($d_p = 5 > 1 / 2 = d_b$)**: 5-D patch (`n = 4`) with binary
$r = 1 / 4$ CIFS. -/
theorem witness_operationalRegime :
    let T := affineIFSPatchTree 4 1 2 (by norm_num) (1 / 4)
      (fun k ↦ (3 / 4 : ℝ) • cubeCorner 1 k)
    let hcifs := isConformalIFS_cubeSubdivision (d := 1) (by norm_num)
      (r := 1 / 4) (by norm_num) (by norm_num)
    let d_p := patchDim T.toHigherDimPatchTree
    let d_b := similarityBranchingDim 2 (1 / 4)
    d_p = 5 ∧ interfaceDim T.toHigherDimPatchTree = 4 ∧
      embeddingDim T.toHigherDimPatchTree = 1 ∧ d_b = 1 / 2 ∧
      dimH hcifs.limitSet = ENNReal.ofReal d_b ∧
      d_b < d_p ∧ IsOperationalRegimeGap (9 / 2) d_p d_b ∧
      IsOperationalRegimeRatio 10 d_p d_b := by
  have hd1 := dimH_cubeSubdivision_eq (d := 1) (by norm_num) (r := 1 / 4)
    (by norm_num) (by norm_num)
  have hdb : similarityBranchingDim 2 (1 / 4) = 1 / 2 := similarityBranchingDim_two_quarter
  have hd1' : dimH (isConformalIFS_cubeSubdivision (d := 1) (by norm_num)
      (r := 1 / 4) (by norm_num) (by norm_num)).limitSet = ENNReal.ofReal (1 / 2) := by
    simpa only [pow_one, similarityBranchingDim_two_quarter] using hd1
  refine ⟨by simp [patchDim], by simp [interfaceDim], by simp [embeddingDim], hdb,
    hd1'.trans (by rw [hdb]), ?_, ?_, ?_⟩
  · dsimp only [patchDim]; rw [hdb]; norm_num
  · dsimp only [IsOperationalRegimeGap, patchDim]; rw [hdb]; norm_num
  · dsimp only [IsOperationalRegimeRatio, patchDim]; rw [hdb]; norm_num

/-- Asymptotic geometric-regime realizability for arbitrary threshold `(M, κ)`. -/
theorem exists_geometricRegime_of_threshold (n : ℕ) (M κ : ℝ) :
    ∃ (d : ℕ) (hd : 1 ≤ d) (T : HigherDimAnalyticPatchTree (2 ^ d) n d d),
      let hcifs := isConformalIFS_cubeSubdivision hd (r := 1 / 2) (by norm_num) (by norm_num)
      let d_p := patchDim T.toHigherDimPatchTree
      let d_b := similarityBranchingDim (2 ^ d) (1 / 2)
      d_p = ((n + 1 : ℕ) : ℝ) ∧ dimH hcifs.limitSet = ENNReal.ofReal d_b ∧
        IsGeometricRegimeGap M d_p d_b ∧ IsGeometricRegimeRatio κ d_p d_b := by
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (max (((n + 1 : ℕ) : ℝ) + M) (κ * ((n + 1 : ℕ) : ℝ)))
  let d : ℕ := max 1 d₀; have hd : 1 ≤ d := le_max_left 1 d₀
  have hdb : similarityBranchingDim (2 ^ d) (2⁻¹ : ℝ) = (d : ℝ) := by
    rw [← one_div]; exact similarityBranchingDim_two_pow_half d
  refine ⟨d, hd, affineIFSPatchTree n d (2 ^ d) hd (1 / 2) (fun k ↦ (1 / 2 : ℝ) • cubeCorner d k),
    by simp, dimH_cubeSubdivision_eq hd (r := 1 / 2) (by norm_num) (by norm_num),
    ?_, ?_⟩
  · have h1 : ((n + 1 : ℕ) : ℝ) + M ≤ (d : ℝ) :=
      ((le_max_left _ _).trans hd₀.le).trans (Nat.cast_le.mpr (le_max_right 1 d₀))
    simpa [IsGeometricRegimeGap, patchDim_def, hdb] using h1
  · have h2 : κ * ((n + 1 : ℕ) : ℝ) ≤ (d : ℝ) :=
      ((le_max_right _ _).trans hd₀.le).trans (Nat.cast_le.mpr (le_max_right 1 d₀))
    simpa [IsGeometricRegimeRatio, patchDim_def, hdb] using h2

/-- Asymptotic operational-regime realizability for arbitrary threshold `(M, κ)`. -/
theorem exists_operationalRegime_of_threshold {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (M κ : ℝ) :
    ∃ (n : ℕ) (T : HigherDimAnalyticPatchTree (2 ^ d) n d d),
      let hcifs := isConformalIFS_cubeSubdivision hd hr₀ hr₁
      let d_p := patchDim T.toHigherDimPatchTree
      let d_b := similarityBranchingDim (2 ^ d) r
      dimH hcifs.limitSet = ENNReal.ofReal d_b ∧
        IsOperationalRegimeGap M d_p d_b ∧ IsOperationalRegimeRatio κ d_p d_b := by
  let d_b := similarityBranchingDim (2 ^ d) r
  obtain ⟨n, hn⟩ := exists_nat_gt (max (d_b + M) (κ * d_b))
  refine ⟨n, affineIFSPatchTree n d (2 ^ d) hd r (fun k ↦ (1 - r) • cubeCorner d k),
    dimH_cubeSubdivision_eq hd hr₀ hr₁, ?_, ?_⟩
  · have h1 : d_b + M ≤ ((n + 1 : ℕ) : ℝ) :=
      ((le_max_left _ _).trans hn.le).trans (by exact_mod_cast Nat.le_succ n)
    simpa [IsOperationalRegimeGap, patchDim_def, d_b] using h1
  · have h2 : κ * d_b ≤ ((n + 1 : ℕ) : ℝ) :=
      ((le_max_right _ _).trans hn.le).trans (by exact_mod_cast Nat.le_succ n)
    simpa [IsOperationalRegimeRatio, patchDim_def, d_b] using h2

/-- Exact combined-regime realizability for every patch dimension $d_p = n + 1 \ge 1$. -/
theorem exists_combinedRegime_exact (n : ℕ) :
    ∃ (T : HigherDimAnalyticPatchTree (2 ^ (n + 1)) n (n + 1) (n + 1)),
      let hcifs := isConformalIFS_cubeSubdivision (d := n + 1) (by omega)
        (r := 1 / 2) (by norm_num) (by norm_num)
      patchDim T.toHigherDimPatchTree = ((n + 1 : ℕ) : ℝ) ∧
        similarityBranchingDim (2 ^ (n + 1)) (1 / 2) = ((n + 1 : ℕ) : ℝ) ∧
        dimH hcifs.limitSet = ENNReal.ofReal (patchDim T.toHigherDimPatchTree) ∧
        dimDiscrepancy (patchDim T.toHigherDimPatchTree)
          (similarityBranchingDim (2 ^ (n + 1)) (1 / 2)) = 0 := by
  have hdb : similarityBranchingDim (2 ^ (n + 1)) (2⁻¹ : ℝ) = ((n + 1 : ℕ) : ℝ) := by
    rw [← one_div]; exact similarityBranchingDim_two_pow_half (n + 1)
  refine ⟨affineIFSPatchTree n (n + 1) (2 ^ (n + 1)) (by omega) (1 / 2)
      (fun k ↦ (1 / 2 : ℝ) • cubeCorner (n + 1) k), by simp,
    similarityBranchingDim_two_pow_half (n + 1), ?_, ?_⟩
  · rw [dimH_cubeSubdivision_eq (d := n + 1) (by omega) (r := 1 / 2) (by norm_num) (by norm_num),
      similarityBranchingDim_two_pow_half (n + 1), patchDim_def]
  · simp [dimDiscrepancy, hdb]

end DimensionRegimes

end Papers.arxiv_2606_06400
