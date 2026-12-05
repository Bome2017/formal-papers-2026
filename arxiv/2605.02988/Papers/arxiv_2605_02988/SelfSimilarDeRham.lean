module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Leung, "Shifted Lévy's Dragon
   Curve and Directed Graph", arXiv:2605.02988 (v1), https://arxiv.org/abs/2605.02988. Original
   paper copyright (c) 2026 Jonathan Leung, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Self-Similar Sets, de Rham's Functional Equation, and Lévy's Dragon Curve

This module formalizes self-similar sets, symbolic coding limits, de Rham's functional equation,
and Lévy's dragon curve from Sections 1 and 2 of Jonathan Leung, *Shifted Lévy's Dragon Curve and
Directed Graph* (`arXiv:2605.02988v1`), proved under standard Lean axioms:

1. **Hutchinson's theorem on $\mathbb{R}^n$ and coding sequences**: existence and uniqueness of the
   nonempty compact self-similar set $X \subseteq \mathbb{R}^n$, finite word compositions
   `ifsWordMap`, Cauchy convergence, basepoint independence, `seqCons` equivariance, and continuity
   of `ifsCodingLimit`, and equality between the attractor and the range of `ifsCodingLimit`.
2. **de Rham's functional equation**: doubling maps `deRhamLeft` and `deRhamRight` on
   `unitInterval`, `IsDeRhamSolution`, bounded uniqueness (`eq_of_isDeRhamSolution_of_isBounded`),
   the Banach-space and planar compatibility criteria (`existsUnique_continuous_deRham_iff`,
   `existsUnique_continuous_deRham_r2_iff`), and attractor parameterization
   (`range_deRhamSolution_eq_attractor`).
3. **Lévy's dragon curve $L$, triangle stages, and parameterization**: `levyAlpha` $= (1 - i)/2$,
   branch similarities `levyPsi₀` and `levyPsi₁` forming `levyIFS`, the attractor `levyDragon`,
   Hausdorff convergence of `levyApproxStage` from `levyTriangle₀`, and the continuous de Rham
   curve `levyCurve` with $\mathrm{range}(\text{`levyCurve`}) = \text{`levyDragon`}$.

## Main declarations

- `Papers.arxiv_2605_02988.existsUnique_selfSimilar_compacts`,
  `Papers.arxiv_2605_02988.existsUnique_selfSimilar_set`,
  `Papers.arxiv_2605_02988.ifsWordMap`, `Papers.arxiv_2605_02988.ifsCodingLimit`,
  `Papers.arxiv_2605_02988.attractor_eq_range_ifsCodingLimit`,
  `Papers.arxiv_2605_02988.selfSimilarSet_eq_range_codingLimit`: Hutchinson's theorem on
  $\mathbb{R}^n$ and symbolic coding representation.
- `Papers.arxiv_2605_02988.deRhamLeft`, `Papers.arxiv_2605_02988.deRhamRight`,
  `Papers.arxiv_2605_02988.IsDeRhamSolution`,
  `Papers.arxiv_2605_02988.eq_of_isDeRhamSolution_of_isBounded`,
  `Papers.arxiv_2605_02988.exists_continuous_deRham_iff`,
  `Papers.arxiv_2605_02988.existsUnique_continuous_deRham_iff`,
  `Papers.arxiv_2605_02988.existsUnique_continuous_deRham_r2_iff`,
  `Papers.arxiv_2605_02988.range_deRhamSolution_eq_attractor`: de Rham's functional equation and
  existence-uniqueness theory.
- `Papers.arxiv_2605_02988.levyAlpha`, `Papers.arxiv_2605_02988.levyPsi₀`,
  `Papers.arxiv_2605_02988.levyPsi₁`, `Papers.arxiv_2605_02988.levyIFS`,
  `Papers.arxiv_2605_02988.levyDragonCompacts`, `Papers.arxiv_2605_02988.levyDragon`,
  `Papers.arxiv_2605_02988.levyTriangle₀`, `Papers.arxiv_2605_02988.levyApproxStage`,
  `Papers.arxiv_2605_02988.tendsto_levyApproxStage_levyDragonCompacts`,
  `Papers.arxiv_2605_02988.IsLevyDeRhamSolution`,
  `Papers.arxiv_2605_02988.existsUnique_continuous_levyDeRham`,
  `Papers.arxiv_2605_02988.levyCurve`,
  `Papers.arxiv_2605_02988.range_levyCurve_eq_levyDragon`: Lévy's dragon curve, triangle stages,
  and continuous de Rham curve.

## Source correspondence

- Section 1, `eq:levy`: `levyAlpha`, `levyAlpha_def`, `levyPsi₀`, `levyPsi₀_def`, `levyPsi₁`,
  `levyPsi₁_def`, `levyIFS`, `levyIFS_def`, `levyDragonCompacts`, `levyDragonCompacts_def`,
  `levyDragon`, `levyDragon_def`, `levyDragon_eq_union`, `existsUnique_levyDragon`.
- Section 1, `fig:construction`: `levyTriangle₀`, `levyTriangle₀_def`, `levyTriangleCompacts₀`,
  `levyTriangleCompacts₀_def`, `levyApproxStage`, `levyApproxStage_def`,
  `tendsto_levyApproxStage_levyDragonCompacts`.
- Sections 1–2 (coding representation): `seqCons`, `seqCons_def`, `ifsWordMap`,
  `exists_tendsto_ifsWordMap`, `ifsCodingLimit`, `ifsCodingLimit_def`, `tendsto_ifsCodingLimit`,
  `ifsCodingLimit_indep`, `ifsCodingLimit_seqCons`, `continuous_ifsCodingLimit`,
  `attractor_eq_range_ifsCodingLimit`, `selfSimilarSet_eq_range_codingLimit`,
  `levyDragon_eq_range_codingLimit`.
- Section 2, `eq:self-similar` and `th:hutchinson`: `existsUnique_selfSimilar_compacts`,
  `existsUnique_selfSimilar_set`.
- Section 2, `func: gene` and de Rham's theorem: `deRhamLeft`, `deRhamLeft_def`, `deRhamRight`,
  `deRhamRight_def`, `IsDeRhamSolution`, `isDeRhamSolution_def`,
  `eq_of_isDeRhamSolution_of_isBounded`, `exists_continuous_deRham_iff`,
  `existsUnique_continuous_deRham_iff`, `existsUnique_continuous_deRham_r2_iff`,
  `range_deRhamSolution_eq_attractor`.
- Section 2, `eq:deLevy` and Lévy curve corollary: `IsLevyDeRhamSolution`,
  `isLevyDeRhamSolution_def`, `existsUnique_continuous_levyDeRham`, `levyCurve`, `levyCurve_def`,
  `continuous_levyCurve`, `isLevyDeRhamSolution_levyCurve`, `eq_levyCurve_of_isBounded_solution`,
  `levyCurve_zero`, `levyCurve_one`, `levyCurve_half`, `range_levyCurve_eq_levyDragon`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_02988

open Filter Set TopologicalSpace
open scoped NNReal Topology

/-! ### 1. Hutchinson's Theorem on $\mathbb{R}^n$ and Coding Sequence Representation -/

/-- Unique nonempty compact subset $K \in \mathcal{K}(\mathbb{R}^n)$ satisfying
$K = \bigcup_{i < m} \varphi_i(K)$ for a nonempty finite family of contracting similarities. -/
theorem existsUnique_selfSimilar_compacts {n m : ℕ} (hm : 0 < m) {r : Fin m → ℝ}
    {φ : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin m, Dynamics.IsContractingSimilarity (r i) (φ i)) :
    ∃! K : NonemptyCompacts (EuclideanSpace ℝ (Fin n)),
      (K : Set (EuclideanSpace ℝ (Fin n))) = ⋃ i : Fin m, φ i '' (K : Set _) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hw : Dynamics.IsHyperbolicIFS φ := Dynamics.isHyperbolicIFS_of_isContractingSimilarity hφ
  exact ⟨hw.attractor, (Dynamics.iUnion_image_attractor hw).symm,
    fun _ hK ↦ Dynamics.eq_attractor_of_iUnion_image_eq hw hK.symm⟩

/-- Hutchinson's theorem on $\mathbb{R}^n$: unique nonempty compact self-similar set
$X \subseteq \mathbb{R}^n$ satisfying $X = \bigcup_{i < m} \varphi_i(X)$. -/
theorem existsUnique_selfSimilar_set {n m : ℕ} (hm : 0 < m) {r : Fin m → ℝ}
    {φ : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin m, Dynamics.IsContractingSimilarity (r i) (φ i)) :
    ∃! X : Set (EuclideanSpace ℝ (Fin n)),
      X.Nonempty ∧ IsCompact X ∧ X = ⋃ i : Fin m, φ i '' X := by
  obtain ⟨K, hK_eq, hK_uniq⟩ := existsUnique_selfSimilar_compacts hm hφ
  refine ⟨(K : Set (EuclideanSpace ℝ (Fin n))), ⟨K.nonempty, K.isCompact, hK_eq⟩, ?_⟩
  rintro X ⟨hX_ne, hX_comp, hX_eq⟩
  exact congr_arg
    (fun B : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) ↦ (B : Set (EuclideanSpace ℝ (Fin n))))
    (hK_uniq ⟨⟨X, hX_comp⟩, hX_ne⟩ hX_eq)

/-- Prepend a head symbol `i` to an infinite coding sequence $\omega : \mathbb{N} \to \iota$. -/
def seqCons {ι : Type*} (i : ι) (ω : ℕ → ι) : ℕ → ι | 0 => i | n + 1 => ω n
/-- Definitional characterization of `seqCons`. -/
lemma seqCons_def {ι : Type*} (i : ι) (ω : ℕ → ι) :
    seqCons i ω = fun k ↦ Nat.casesOn k i ω := by ext (_ | _) <;> rfl
/-- Evaluation of `seqCons` at index $0$. -/
@[simp, grind =] lemma seqCons_zero {ι : Type*} (i : ι) (ω : ℕ → ι) :
    seqCons i ω 0 = i := by rfl
/-- Evaluation of `seqCons` at a successor index $n + 1$. -/
@[simp, grind =] lemma seqCons_succ {ι : Type*} (i : ι) (ω : ℕ → ι) (n : ℕ) :
    seqCons i ω (n + 1) = ω n := by rfl
/-- Head-tail decomposition of $\omega : \mathbb{N} \to \iota$ via `seqCons`. -/
lemma seqCons_head_tail {ι : Type*} (ω : ℕ → ι) :
    seqCons (ω 0) (fun n ↦ ω (n + 1)) = ω := by ext (_ | _) <;> rfl

/-- Finite prefix word composition $(\varphi_{\omega_0} \circ \dots \circ
\varphi_{\omega_{k-1}})(z)$ along $\omega : \mathbb{N} \to \iota$. -/
def ifsWordMap {ι X : Type*} (φ : ι → X → X) (ω : ℕ → ι) : ℕ → X → X
  | 0, z => z
  | k + 1, z => ifsWordMap φ ω k (φ (ω k) z)
/-- Evaluation of `ifsWordMap` at word length $0$. -/
@[simp, grind =] lemma ifsWordMap_zero {ι X : Type*} (φ : ι → X → X) (ω : ℕ → ι) (z : X) :
    ifsWordMap φ ω 0 z = z := by rfl
/-- Recursive step for `ifsWordMap` at word length $k + 1$. -/
@[simp, grind =] lemma ifsWordMap_succ {ι X : Type*} (φ : ι → X → X) (ω : ℕ → ι) (k : ℕ) (z : X) :
    ifsWordMap φ ω (k + 1) z = ifsWordMap φ ω k (φ (ω k) z) := by rfl
/-- Prepending `i` via `seqCons` applies $\varphi_i$ on the outside of `ifsWordMap`. -/
@[grind =] lemma ifsWordMap_cons {ι X : Type*} (φ : ι → X → X) (i : ι) (ω : ℕ → ι)
    (k : ℕ) (z : X) : ifsWordMap φ (seqCons i ω) (k + 1) z = φ i (ifsWordMap φ ω k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [ifsWordMap_succ, seqCons_succ, ih, ← ifsWordMap_succ]

/-- `ifsWordMap φ ω k z` depends only on the first $k$ symbols $\omega_0, \dots, \omega_{k-1}$. -/
lemma ifsWordMap_congr {ι X : Type*} (φ : ι → X → X) {ω₁ ω₂ : ℕ → ι} {k : ℕ}
    (hω : ∀ j < k, ω₁ j = ω₂ j) (z : X) : ifsWordMap φ ω₁ k z = ifsWordMap φ ω₂ k z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [ifsWordMap_succ, ifsWordMap_succ, hω k (Nat.lt_succ_self k)]
    exact ih (fun j hj ↦ hω j (Nat.lt_succ_of_lt hj)) (φ (ω₂ k) z)

/-- Geometric contraction bound for `ifsWordMap` under `Dynamics.IsHyperbolicIFSWith`. -/
lemma dist_ifsWordMap_le {ι X : Type*} [PseudoMetricSpace X] {r : ℝ≥0} {φ : ι → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r φ) (ω : ℕ → ι) (k : ℕ) (x y : X) :
    dist (ifsWordMap φ ω k x) (ifsWordMap φ ω k y) ≤ (r : ℝ) ^ k * dist x y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    calc dist (ifsWordMap φ ω (k + 1) x) (ifsWordMap φ ω (k + 1) y)
        ≤ (r : ℝ) ^ k * dist (φ (ω k) x) (φ (ω k) y) := ih _ _
      _ ≤ (r : ℝ) ^ k * ((r : ℝ) * dist x y) := by gcongr; exact hr.dist_le_mul (ω k) x y
      _ = (r : ℝ) ^ (k + 1) * dist x y := by ring

private lemma exists_dist_branch_bound {ι X : Type*} [PseudoMetricSpace X] [Finite ι]
    (φ : ι → X → X) (z₀ : X) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ι, dist z₀ (φ i z₀) ≤ M := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i : ι ↦ dist z₀ (φ i z₀))).bddAbove
  exact ⟨max C 0, le_max_right C 0, fun i ↦ (hC (mem_range_self i)).trans (le_max_left C 0)⟩

private lemma dist_ifsWordMap_succ_le {ι X : Type*} [PseudoMetricSpace X] {r : ℝ≥0}
    {φ : ι → X → X} (hr : Dynamics.IsHyperbolicIFSWith r φ) {z₀ : X} {M : ℝ}
    (hM : ∀ i : ι, dist z₀ (φ i z₀) ≤ M) (ω : ℕ → ι) (k : ℕ) :
    dist (ifsWordMap φ ω k z₀) (ifsWordMap φ ω (k + 1) z₀) ≤ M * (r : ℝ) ^ k := by
  calc dist (ifsWordMap φ ω k z₀) (ifsWordMap φ ω (k + 1) z₀)
      ≤ (r : ℝ) ^ k * dist z₀ (φ (ω k) z₀) := dist_ifsWordMap_le hr ω k z₀ (φ (ω k) z₀)
    _ ≤ (r : ℝ) ^ k * M := by gcongr; exact hM (ω k)
    _ = M * (r : ℝ) ^ k := mul_comm _ _

/-- Every coding orbit $k \mapsto \text{`ifsWordMap`}\ \varphi\ \omega\ k\ z_0$ of a finite
hyperbolic IFS is a Cauchy sequence. -/
theorem cauchySeq_ifsWordMap {ι X : Type*} [MetricSpace X] [Finite ι] {φ : ι → X → X}
    (hw : Dynamics.IsHyperbolicIFS φ) (z₀ : X) (ω : ℕ → ι) :
    CauchySeq (fun k ↦ ifsWordMap φ ω k z₀) := by
  obtain ⟨r, hr⟩ := id hw; obtain ⟨M, _, hM⟩ := exists_dist_branch_bound φ z₀
  exact cauchySeq_of_le_geometric (r : ℝ) M (NNReal.coe_lt_one.mpr hr.lt_one)
    (dist_ifsWordMap_succ_le hr hM ω)

section CodingLimit

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Finite ι] {φ : ι → X → X}

/-- Convergence of `ifsWordMap φ ω k z₀` as $k \to \infty$ on a complete metric space. -/
theorem exists_tendsto_ifsWordMap (hw : Dynamics.IsHyperbolicIFS φ) (z₀ : X) (ω : ℕ → ι) :
    ∃ x : X, Tendsto (fun k ↦ ifsWordMap φ ω k z₀) atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete (cauchySeq_ifsWordMap hw z₀ ω)
/-- Symbolic coding limit $\lim_{k \to \infty} (\varphi_{\omega_0} \circ \dots \circ
\varphi_{\omega_{k-1}})(z_0)$ of a finite hyperbolic IFS on a complete metric space. -/
noncomputable def ifsCodingLimit (hw : Dynamics.IsHyperbolicIFS φ) (z₀ : X) (ω : ℕ → ι) : X :=
  (exists_tendsto_ifsWordMap hw z₀ ω).choose
/-- Definitional equality for `ifsCodingLimit`. -/
lemma ifsCodingLimit_def (hw : Dynamics.IsHyperbolicIFS φ) (z₀ : X) (ω : ℕ → ι) :
    ifsCodingLimit hw z₀ ω = (exists_tendsto_ifsWordMap hw z₀ ω).choose := by rfl
/-- `ifsWordMap φ ω k z₀` converges to `ifsCodingLimit hw z₀ ω` as $k \to \infty$. -/
theorem tendsto_ifsCodingLimit (hw : Dynamics.IsHyperbolicIFS φ) (z₀ : X) (ω : ℕ → ι) :
    Tendsto (fun k ↦ ifsWordMap φ ω k z₀) atTop (𝓝 (ifsCodingLimit hw z₀ ω)) :=
  (exists_tendsto_ifsWordMap hw z₀ ω).choose_spec

/-- Independence of `ifsCodingLimit` from the basepoint $z_0 \in X$. -/
theorem ifsCodingLimit_indep (hw : Dynamics.IsHyperbolicIFS φ) (z₀ z₁ : X) (ω : ℕ → ι) :
    ifsCodingLimit hw z₀ ω = ifsCodingLimit hw z₁ ω := by
  obtain ⟨r, hr⟩ := id hw
  have hdist := (tendsto_ifsCodingLimit hw z₀ ω).dist (tendsto_ifsCodingLimit hw z₁ ω)
  have hzero : Tendsto (fun k ↦ (r : ℝ) ^ k * dist z₀ z₁) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r)
        (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (dist z₀ z₁)
  exact dist_le_zero.mp
    (le_of_tendsto_of_tendsto' hdist hzero fun k ↦ dist_ifsWordMap_le hr ω k z₀ z₁)

/-- Equivariance of `ifsCodingLimit` under prepending a symbol via `seqCons`. -/
@[simp, grind =]
theorem ifsCodingLimit_seqCons (hw : Dynamics.IsHyperbolicIFS φ) (z₀ : X) (i : ι) (ω : ℕ → ι) :
    ifsCodingLimit hw z₀ (seqCons i ω) = φ i (ifsCodingLimit hw z₀ ω) := by
  have h₁ := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_ifsCodingLimit hw z₀ (seqCons i ω))
  have h₂ : Tendsto (fun k ↦ ifsWordMap φ (seqCons i ω) (k + 1) z₀) atTop
      (𝓝 (φ i (ifsCodingLimit hw z₀ ω))) := by
    simp only [ifsWordMap_cons]
    exact ((hw.continuous i).tendsto _).comp (tendsto_ifsCodingLimit hw z₀ ω)
  exact tendsto_nhds_unique h₁ h₂

/-- Continuity of $\omega \mapsto \text{`ifsCodingLimit`}(\omega)$ on $\mathbb{N} \to \iota$. -/
theorem continuous_ifsCodingLimit [TopologicalSpace ι] [DiscreteTopology ι]
    (hw : Dynamics.IsHyperbolicIFS φ) (z₀ : X) : Continuous (ifsCodingLimit hw z₀) := by
  obtain ⟨r, hr⟩ := id hw; obtain ⟨M, _, hM⟩ := exists_dist_branch_bound φ z₀
  have hr_lt : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr hr.lt_one
  have htail : ∀ (ω' : ℕ → ι) (n : ℕ),
      dist (ifsWordMap φ ω' n z₀) (ifsCodingLimit hw z₀ ω') ≤
        M * (r : ℝ) ^ n / (1 - (r : ℝ)) := fun ω' n ↦
    dist_le_of_le_geometric_of_tendsto (r : ℝ) M hr_lt
      (dist_ifsWordMap_succ_le hr hM ω') (tendsto_ifsCodingLimit hw z₀ ω') n
  rw [continuous_iff_continuousAt]; intro ω; rw [Metric.continuousAt_iff']; intro ε hε
  have hpow_zero : Tendsto (fun n : ℕ ↦ M * (r : ℝ) ^ n / (1 - (r : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r) hr_lt).const_mul M).div_const
        (1 - (r : ℝ))
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hpow_zero).2 (ε / 2) (half_pos hε)).exists
  let U : Set (ℕ → ι) := ⋂ j ∈ Finset.range N, (fun ω' : ℕ → ι ↦ ω' j) ⁻¹' {ω j}
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun j _ ↦ (isOpen_discrete {ω j}).preimage (continuous_apply j)
  refine Filter.mem_of_superset (hU_open.mem_nhds (by simp [U])) fun ω' hω' ↦ ?_
  have hcongr : ifsWordMap φ ω' N z₀ = ifsWordMap φ ω N z₀ :=
    ifsWordMap_congr φ (fun j hj ↦ Set.mem_iInter₂.mp hω' j (Finset.mem_range.mpr hj)) z₀
  calc dist (ifsCodingLimit hw z₀ ω') (ifsCodingLimit hw z₀ ω)
      ≤ dist (ifsCodingLimit hw z₀ ω') (ifsWordMap φ ω' N z₀) +
          dist (ifsWordMap φ ω' N z₀) (ifsCodingLimit hw z₀ ω) := dist_triangle _ _ _
    _ = dist (ifsWordMap φ ω' N z₀) (ifsCodingLimit hw z₀ ω') +
          dist (ifsWordMap φ ω N z₀) (ifsCodingLimit hw z₀ ω) := by rw [dist_comm, hcongr]
    _ ≤ M * (r : ℝ) ^ N / (1 - (r : ℝ)) + M * (r : ℝ) ^ N / (1 - (r : ℝ)) :=
        add_le_add (htail ω' N) (htail ω N)
    _ < ε / 2 + ε / 2 := add_lt_add hN hN
    _ = ε := add_halves ε

/-- For any $z_0 \in X$, the attractor of a finite nonempty hyperbolic IFS equals the range of
`ifsCodingLimit hw z₀`. -/
theorem attractor_eq_range_ifsCodingLimit_of_point [Nonempty ι]
    (hw : Dynamics.IsHyperbolicIFS φ) (z₀ : X) :
    have : Nonempty X := ⟨z₀⟩
    (hw.attractor : Set X) = Set.range (ifsCodingLimit hw z₀) := by
  have : Nonempty X := ⟨z₀⟩
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let B : NonemptyCompacts X :=
    ⟨⟨Set.range (ifsCodingLimit hw z₀), isCompact_range (continuous_ifsCodingLimit hw z₀)⟩,
      Set.range_nonempty (ifsCodingLimit hw z₀)⟩
  have hself : (⋃ i : ι, φ i '' (B : Set X)) = (B : Set X) := by
    ext x; simp only [B, NonemptyCompacts.coe_mk, Compacts.coe_mk, mem_iUnion, mem_image, mem_range]
    constructor
    · rintro ⟨i, _, ⟨ω, rfl⟩, rfl⟩; exact ⟨seqCons i ω, ifsCodingLimit_seqCons hw z₀ i ω⟩
    · rintro ⟨ω, rfl⟩
      refine ⟨ω 0, ifsCodingLimit hw z₀ (fun n ↦ ω (n + 1)), ⟨fun n ↦ ω (n + 1), rfl⟩, ?_⟩
      rw [← ifsCodingLimit_seqCons hw z₀ (ω 0) (fun n ↦ ω (n + 1)), seqCons_head_tail]
  exact congr_arg (fun K : NonemptyCompacts X ↦ (K : Set X))
    (Dynamics.eq_attractor_of_iUnion_image_eq hw hself).symm

/-- When $X$ has a zero element, the attractor equals the range of `ifsCodingLimit hw 0`. -/
theorem attractor_eq_range_ifsCodingLimit [Nonempty ι] [Zero X] (hw : Dynamics.IsHyperbolicIFS φ) :
    have : Nonempty X := ⟨0⟩
    (hw.attractor : Set X) = Set.range (ifsCodingLimit hw 0) :=
  attractor_eq_range_ifsCodingLimit_of_point hw 0

end CodingLimit

/-- Coding sequence representation of a self-similar set $X \subseteq \mathbb{R}^n$. -/
theorem selfSimilarSet_eq_range_codingLimit {n m : ℕ} (hm : 0 < m) {r : Fin m → ℝ}
    {φ : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i : Fin m, Dynamics.IsContractingSimilarity (r i) (φ i))
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    (hX_eq : X = ⋃ i : Fin m, φ i '' X) :
    X = Set.range (ifsCodingLimit (Dynamics.isHyperbolicIFS_of_isContractingSimilarity hφ) 0) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let hw := Dynamics.isHyperbolicIFS_of_isContractingSimilarity hφ
  let B : NonemptyCompacts (EuclideanSpace ℝ (Fin n)) := ⟨⟨X, hX_comp⟩, hX_ne⟩
  have hB : B = hw.attractor := Dynamics.eq_attractor_of_iUnion_image_eq hw hX_eq.symm
  exact (congr_arg SetLike.coe hB).trans (attractor_eq_range_ifsCodingLimit hw)

/-! ### 2. de Rham's Functional Equation and Continuous Parameterization -/

/-- Left doubling map $x \mapsto 2x$ on `unitInterval` for $x \le 1/2$. -/
def deRhamLeft {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) : unitInterval :=
  ⟨2 * (x : ℝ), ⟨by have := x.2.1; linarith, by linarith⟩⟩
/-- Definitional equality for `deRhamLeft`. -/
lemma deRhamLeft_def {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) :
    deRhamLeft hx = ⟨2 * (x : ℝ), ⟨by have := x.2.1; linarith, by linarith⟩⟩ := by rfl
/-- Real coercion of `deRhamLeft`. -/
@[simp, norm_cast, grind =] lemma coe_deRhamLeft {x : unitInterval} (hx : (x : ℝ) ≤ 1 / 2) :
    (deRhamLeft hx : ℝ) = 2 * (x : ℝ) := by rfl
/-- Evaluation of `deRhamLeft` at $0$. -/
@[simp, grind =] lemma deRhamLeft_zero (hx : ((0 : unitInterval) : ℝ) ≤ 1 / 2) :
    deRhamLeft hx = 0 := by apply Subtype.ext; simp

/-- Right doubling-and-shift map $x \mapsto 2x - 1$ on `unitInterval` for $1/2 \le x$. -/
def deRhamRight {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) : unitInterval :=
  ⟨2 * (x : ℝ) - 1, ⟨by linarith, by have := x.2.2; linarith⟩⟩
/-- Definitional equality for `deRhamRight`. -/
lemma deRhamRight_def {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) :
    deRhamRight hx = ⟨2 * (x : ℝ) - 1, ⟨by linarith, by have := x.2.2; linarith⟩⟩ := by rfl
/-- Real coercion of `deRhamRight`. -/
@[simp, norm_cast, grind =] lemma coe_deRhamRight {x : unitInterval} (hx : 1 / 2 ≤ (x : ℝ)) :
    (deRhamRight hx : ℝ) = 2 * (x : ℝ) - 1 := by rfl
/-- Evaluation of `deRhamRight` at $1$. -/
@[simp, grind =] lemma deRhamRight_one (hx : 1 / 2 ≤ ((1 : unitInterval) : ℝ)) :
    deRhamRight hx = 1 := by apply Subtype.ext; change 2 * (1 : ℝ) - 1 = 1; norm_num
/-- Evaluation of `deRhamRight` at $1/2$. -/
@[grind =] lemma deRhamRight_half
    (hx : 1 / 2 ≤ ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ)) :
    deRhamRight hx = 0 := by apply Subtype.ext; change 2 * (1 / 2 : ℝ) - 1 = 0; norm_num

/-- Predicate stating that $f : [0, 1] \to E$ satisfies de Rham's functional equation
$f(x) = \varphi_0(f(2x))$ for $0 \le x < 1/2$ and $f(x) = \varphi_1(f(2x - 1))$ for
$1/2 \le x \le 1$. -/
def IsDeRhamSolution {E : Type*} (φ₀ φ₁ : E → E) (f : unitInterval → E) : Prop :=
  (∀ (x : unitInterval) (hx : (x : ℝ) < 1 / 2), f x = φ₀ (f (deRhamLeft hx.le))) ∧
    (∀ (x : unitInterval) (hx : 1 / 2 ≤ (x : ℝ)), f x = φ₁ (f (deRhamRight hx)))
/-- Definitional equality for `IsDeRhamSolution`. -/
lemma isDeRhamSolution_def {E : Type*} (φ₀ φ₁ : E → E) (f : unitInterval → E) :
    IsDeRhamSolution φ₀ φ₁ f =
      ((∀ (x : unitInterval) (hx : (x : ℝ) < 1 / 2), f x = φ₀ (f (deRhamLeft hx.le))) ∧
        (∀ (x : unitInterval) (hx : 1 / 2 ≤ (x : ℝ)), f x = φ₁ (f (deRhamRight hx)))) := by rfl
/-- Simp characterization of `IsDeRhamSolution`. -/
@[simp, grind =] lemma isDeRhamSolution_iff {E : Type*} {φ₀ φ₁ : E → E} {f : unitInterval → E} :
    IsDeRhamSolution φ₀ φ₁ f ↔
      (∀ (x : unitInterval) (hx : (x : ℝ) < 1 / 2), f x = φ₀ (f (deRhamLeft hx.le))) ∧
        (∀ (x : unitInterval) (hx : 1 / 2 ≤ (x : ℝ)), f x = φ₁ (f (deRhamRight hx))) := by rfl
/-- Left branch identity $f(x) = \varphi_0(f(2x))$ for $x < 1/2$. -/
lemma IsDeRhamSolution.left_branch {E : Type*} {φ₀ φ₁ : E → E} {f : unitInterval → E}
    (hf : IsDeRhamSolution φ₀ φ₁ f) (x : unitInterval) (hx : (x : ℝ) < 1 / 2) :
    f x = φ₀ (f (deRhamLeft hx.le)) := hf.1 x hx
/-- Right branch identity $f(x) = \varphi_1(f(2x - 1))$ for $1/2 \le x$. -/
lemma IsDeRhamSolution.right_branch {E : Type*} {φ₀ φ₁ : E → E} {f : unitInterval → E}
    (hf : IsDeRhamSolution φ₀ φ₁ f) (x : unitInterval) (hx : 1 / 2 ≤ (x : ℝ)) :
    f x = φ₁ (f (deRhamRight hx)) := hf.2 x hx
/-- Any solution of de Rham's functional equation fixes $f(0)$ under $\varphi_0$. -/
lemma IsDeRhamSolution.map_zero_eq {E : Type*} {φ₀ φ₁ : E → E} {f : unitInterval → E}
    (hf : IsDeRhamSolution φ₀ φ₁ f) : f 0 = φ₀ (f 0) := by
  have h0 : ((0 : unitInterval) : ℝ) < 1 / 2 := by norm_num
  simpa using hf.left_branch 0 h0
/-- Any solution of de Rham's functional equation fixes $f(1)$ under $\varphi_1$. -/
lemma IsDeRhamSolution.map_one_eq {E : Type*} {φ₀ φ₁ : E → E} {f : unitInterval → E}
    (hf : IsDeRhamSolution φ₀ φ₁ f) : f 1 = φ₁ (f 1) := by
  have h1 : 1 / 2 ≤ ((1 : unitInterval) : ℝ) := by norm_num
  simpa using hf.right_branch 1 h1
/-- Any solution of de Rham's functional equation satisfies $f(1/2) = \varphi_1(f(0))$. -/
lemma IsDeRhamSolution.map_half_eq {E : Type*} {φ₀ φ₁ : E → E} {f : unitInterval → E}
    (hf : IsDeRhamSolution φ₀ φ₁ f) : f ⟨1 / 2, by norm_num⟩ = φ₁ (f 0) := by
  have hhalf : 1 / 2 ≤ ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) := by norm_num
  rw [hf.right_branch ⟨1 / 2, by norm_num⟩ hhalf]
  congr 2; apply Subtype.ext; change 2 * (1 / 2 : ℝ) - 1 = 0; norm_num
/-- Any de Rham solution maps $0$ to $\mathrm{Fix}(\varphi_0)$. -/
lemma IsDeRhamSolution.map_zero_eq_fixedPoint {E : Type*} [MetricSpace E] [CompleteSpace E]
    [Nonempty E] {K₀ : ℝ≥0} {φ₀ φ₁ : E → E} (hφ₀ : ContractingWith K₀ φ₀)
    {f : unitInterval → E} (hf : IsDeRhamSolution φ₀ φ₁ f) :
    f 0 = hφ₀.fixedPoint φ₀ := hφ₀.fixedPoint_unique hf.map_zero_eq.symm
/-- Any de Rham solution maps $1$ to $\mathrm{Fix}(\varphi_1)$. -/
lemma IsDeRhamSolution.map_one_eq_fixedPoint {E : Type*} [MetricSpace E] [CompleteSpace E]
    [Nonempty E] {K₁ : ℝ≥0} {φ₀ φ₁ : E → E} (hφ₁ : ContractingWith K₁ φ₁)
    {f : unitInterval → E} (hf : IsDeRhamSolution φ₀ φ₁ f) :
    f 1 = hφ₁.fixedPoint φ₁ := hφ₁.fixedPoint_unique hf.map_one_eq.symm

/-- Bounded uniqueness for de Rham's functional equation: if $\varphi_0, \varphi_1$ are strict
contractions on a metric space $E$, any two bounded solutions of `IsDeRhamSolution φ₀ φ₁` agree. -/
theorem eq_of_isDeRhamSolution_of_isBounded {E : Type*} [MetricSpace E] {K₀ K₁ : ℝ≥0}
    {φ₀ φ₁ : E → E} (hφ₀ : ContractingWith K₀ φ₀) (hφ₁ : ContractingWith K₁ φ₁)
    {f g : unitInterval → E} (hf : IsDeRhamSolution φ₀ φ₁ f) (hg : IsDeRhamSolution φ₀ φ₁ g)
    (hf_bdd : Bornology.IsBounded (Set.range f))
    (hg_bdd : Bornology.IsBounded (Set.range g)) : f = g := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (hf_bdd.union hg_bdd)
  let M : ℝ := max C 0
  have hM : ∀ x : unitInterval, dist (f x) (g x) ≤ M := fun x ↦
    (hC (mem_union_left _ (mem_range_self x)) (mem_union_right _ (mem_range_self x))).trans
      (le_max_left C 0)
  let K : ℝ≥0 := max K₀ K₁
  have hK_lt : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr (max_lt hφ₀.1 hφ₁.1)
  have hiter : ∀ (n : ℕ) (x : unitInterval), dist (f x) (g x) ≤ (K : ℝ) ^ n * M := fun n ↦ by
    induction n with
    | zero => intro x; simpa using hM x
    | succ n ih =>
      intro x; rcases lt_or_ge (x : ℝ) (1 / 2) with hx | hx
      · rw [hf.left_branch x hx, hg.left_branch x hx]
        calc dist (φ₀ (f (deRhamLeft hx.le))) (φ₀ (g (deRhamLeft hx.le)))
            ≤ (K₀ : ℝ) * dist (f (deRhamLeft hx.le)) (g (deRhamLeft hx.le)) := hφ₀.dist_le_mul _ _
          _ ≤ (K : ℝ) * ((K : ℝ) ^ n * M) := by
              gcongr
              · exact NNReal.coe_le_coe.mpr (le_max_left K₀ K₁)
              · exact ih (deRhamLeft hx.le)
          _ = (K : ℝ) ^ (n + 1) * M := by ring
      · rw [hf.right_branch x hx, hg.right_branch x hx]
        calc dist (φ₁ (f (deRhamRight hx))) (φ₁ (g (deRhamRight hx)))
            ≤ (K₁ : ℝ) * dist (f (deRhamRight hx)) (g (deRhamRight hx)) := hφ₁.dist_le_mul _ _
          _ ≤ (K : ℝ) * ((K : ℝ) ^ n * M) := by
              gcongr
              · exact NNReal.coe_le_coe.mpr (le_max_right K₀ K₁)
              · exact ih (deRhamRight hx)
          _ = (K : ℝ) ^ (n + 1) * M := by ring
  funext x
  have hzero : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg K) hK_lt).mul_const M
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hzero (hiter · x))

/-- Uniqueness of continuous solutions to de Rham's functional equation on any metric space. -/
theorem eq_of_continuous_isDeRhamSolution {E : Type*} [MetricSpace E] {K₀ K₁ : ℝ≥0}
    {φ₀ φ₁ : E → E} (hφ₀ : ContractingWith K₀ φ₀) (hφ₁ : ContractingWith K₁ φ₁)
    {f g : unitInterval → E} (hf_cont : Continuous f) (hf : IsDeRhamSolution φ₀ φ₁ f)
    (hg_cont : Continuous g) (hg : IsDeRhamSolution φ₀ φ₁ g) : f = g :=
  eq_of_isDeRhamSolution_of_isBounded hφ₀ hφ₁ hf hg
    (isCompact_range hf_cont).isBounded (isCompact_range hg_cont).isBounded

/-- Necessary fixed-point compatibility $\varphi_1(\mathrm{Fix}(\varphi_0)) =
\varphi_0(\mathrm{Fix}(\varphi_1))$ for a continuous solution to de Rham's functional equation. -/
theorem fixedPoint_comm_of_continuous_isDeRhamSolution {E : Type*} [MetricSpace E]
    [CompleteSpace E] [Nonempty E] {K₀ K₁ : ℝ≥0} {φ₀ φ₁ : E → E}
    (hφ₀ : ContractingWith K₀ φ₀) (hφ₁ : ContractingWith K₁ φ₁)
    {f : unitInterval → E} (hf_cont : Continuous f) (hf_sol : IsDeRhamSolution φ₀ φ₁ f) :
    φ₁ (hφ₀.fixedPoint φ₀) = φ₀ (hφ₁.fixedPoint φ₁) := by
  have hf0 : f 0 = hφ₀.fixedPoint φ₀ := hf_sol.map_zero_eq_fixedPoint hφ₀
  have hf1 : f 1 = hφ₁.fixedPoint φ₁ := hf_sol.map_one_eq_fixedPoint hφ₁
  have hhalf_val : f ⟨1 / 2, by norm_num⟩ = φ₁ (hφ₀.fixedPoint φ₀) := by
    rw [hf_sol.map_half_eq, hf0]
  have hpow_le : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := fun k ↦ pow_le_one₀ (by norm_num) (by norm_num)
  let xSeq : ℕ → unitInterval := fun k ↦
    ⟨1 / 2 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k,
      ⟨by have := hpow_le k; linarith,
       by have : (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
          linarith⟩⟩
  have hx_lt : ∀ k : ℕ, (xSeq k : ℝ) < 1 / 2 := fun k ↦ by
    change 1 / 2 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k < 1 / 2
    have : (0 : ℝ) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
    linarith
  have hpow_zero : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hx_tendsto : Tendsto xSeq atTop (𝓝 ⟨1 / 2, by norm_num⟩) := by
    rw [tendsto_subtype_rng]
    simpa [xSeq] using tendsto_const_nhds.sub (hpow_zero.const_mul (1 / 4 : ℝ))
  have hy_tendsto : Tendsto (fun k : ℕ ↦ deRhamLeft (hx_lt k).le) atTop (𝓝 (1 : unitInterval)) := by
    rw [tendsto_subtype_rng]
    have heq : (fun k : ℕ ↦ (deRhamLeft (hx_lt k).le : ℝ)) =
        fun k : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; change 2 * (1 / 2 - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) = _; ring
    rw [heq]; simpa using tendsto_const_nhds.sub (hpow_zero.const_mul (1 / 2 : ℝ))
  have hleft_lim : Tendsto (fun k : ℕ ↦ f (xSeq k)) atTop (𝓝 (φ₁ (hφ₀.fixedPoint φ₀))) := by
    rw [← hhalf_val]; exact (hf_cont.tendsto _).comp hx_tendsto
  have hright_lim : Tendsto (fun k : ℕ ↦ φ₀ (f (deRhamLeft (hx_lt k).le))) atTop
      (𝓝 (φ₀ (hφ₁.fixedPoint φ₁))) := by
    rw [← hf1]
    exact (hφ₀.toLipschitzWith.continuous.tendsto _).comp ((hf_cont.tendsto _).comp hy_tendsto)
  have hseq_eq : (fun k : ℕ ↦ f (xSeq k)) = fun k : ℕ ↦ φ₀ (f (deRhamLeft (hx_lt k).le)) :=
    funext fun k ↦ hf_sol.left_branch (xSeq k) (hx_lt k)
  rw [hseq_eq] at hleft_lim; exact tendsto_nhds_unique hleft_lim hright_lim

private noncomputable def deRhamStepFun {E : Type*} (φ₀ φ₁ : E → E) (g : unitInterval → E)
    (x : unitInterval) : E :=
  if hx : (x : ℝ) < 1 / 2 then φ₀ (g (deRhamLeft hx.le))
  else φ₁ (g (deRhamRight (not_lt.mp hx)))

private lemma continuous_deRhamStepFun {E : Type*} [TopologicalSpace E] {φ₀ φ₁ : E → E}
    (hφ₀ : Continuous φ₀) (hφ₁ : Continuous φ₁) {g : unitInterval → E} (hg : Continuous g)
    (hjoin : φ₁ (g 0) = φ₀ (g 1)) : Continuous (deRhamStepFun φ₀ φ₁ g) := by
  let gL : unitInterval → E := fun x ↦ φ₀ (g (Set.projIcc 0 1 zero_le_one (2 * (x : ℝ))))
  let gR : unitInterval → E := fun x ↦ φ₁ (g (Set.projIcc 0 1 zero_le_one (2 * (x : ℝ) - 1)))
  have hgL : Continuous gL :=
    hφ₀.comp (hg.comp (continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)))
  have hgR : Continuous gR :=
    hφ₁.comp (hg.comp (continuous_projIcc.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)))
  let A₀ : Set unitInterval := {x : unitInterval | (x : ℝ) ≤ 1 / 2}
  let A₁ : Set unitInterval := {x : unitInterval | 1 / 2 ≤ (x : ℝ)}
  have hA₀ : IsClosed A₀ := isClosed_le continuous_subtype_val continuous_const
  have hA₁ : IsClosed A₁ := isClosed_le continuous_const continuous_subtype_val
  have honL : ContinuousOn (deRhamStepFun φ₀ φ₁ g) A₀ := by
    refine hgL.continuousOn.congr fun x hx ↦ ?_
    unfold deRhamStepFun; split_ifs with hlt
    · have hmem : 2 * (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by have := x.2.1; linarith, by linarith⟩
      simp only [gL, Set.projIcc_of_mem zero_le_one hmem]; rfl
    · have hxeq : (x : ℝ) = 1 / 2 := le_antisymm hx (not_lt.mp hlt)
      have hright0 : deRhamRight (not_lt.mp hlt) = 0 := by
        apply Subtype.ext; change 2 * (x : ℝ) - 1 = 0; linarith
      have hproj1 : Set.projIcc 0 1 zero_le_one (2 * (x : ℝ)) = (1 : unitInterval) := by
        have hmem : 2 * (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [Set.projIcc_of_mem zero_le_one hmem]
        apply Subtype.ext; change 2 * (x : ℝ) = 1; linarith
      simp only [gL, hright0, hproj1, hjoin]
  have honR : ContinuousOn (deRhamStepFun φ₀ φ₁ g) A₁ := by
    refine hgR.continuousOn.congr fun x hx ↦ ?_
    unfold deRhamStepFun; split_ifs with hlt
    · exact absurd hx hlt.not_ge
    · have hmem : 2 * (x : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by have := x.2.2; linarith⟩
      simp only [gR, Set.projIcc_of_mem zero_le_one hmem]; rfl
  have huniv : A₀ ∪ A₁ = Set.univ := by
    ext x; simp only [A₀, A₁, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total (x : ℝ) (1 / 2)
  rw [← continuousOn_univ, ← huniv]; exact honL.union_of_isClosed honR hA₀ hA₁

/-- Existence criterion for de Rham's functional equation on any real Banach space. -/
theorem exists_continuous_deRham_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K₀ K₁ : ℝ≥0} {φ₀ φ₁ : E → E}
    (hφ₀ : ContractingWith K₀ φ₀) (hφ₁ : ContractingWith K₁ φ₁) :
    (∃ f : unitInterval → E, Continuous f ∧ IsDeRhamSolution φ₀ φ₁ f) ↔
      φ₁ (hφ₀.fixedPoint φ₀) = φ₀ (hφ₁.fixedPoint φ₁) := by
  constructor
  · rintro ⟨f, hf_cont, hf_sol⟩
    exact fixedPoint_comm_of_continuous_isDeRhamSolution hφ₀ hφ₁ hf_cont hf_sol
  · intro hjoin
    let p₀ : E := hφ₀.fixedPoint φ₀; let p₁ : E := hφ₁.fixedPoint φ₁
    have : CompleteSpace C(unitInterval, E) :=
      (ContinuousMap.isometryEquivBoundedOfCompact unitInterval E).completeSpace_iff.mpr
        inferInstance
    have heval : ∀ x : unitInterval, Continuous (fun g : C(unitInterval, E) ↦ g x) := fun x ↦
      (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ by
        simpa using ContinuousMap.dist_apply_le_dist (f := g₁) (g := g₂) x).continuous
    let S : Set C(unitInterval, E) := {g | g 0 = p₀ ∧ g 1 = p₁}
    have hS_closed : IsClosed S :=
      (isClosed_eq (heval 0) continuous_const).inter (isClosed_eq (heval 1) continuous_const)
    have : CompleteSpace S := hS_closed.completeSpace_coe
    let gInit : C(unitInterval, E) :=
      ⟨fun x ↦ (1 - (x : ℝ)) • p₀ + (x : ℝ) • p₁,
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)⟩
    have : Nonempty S := ⟨⟨gInit, by simp [S, gInit]⟩⟩
    let T : S → S := fun g ↦
      ⟨⟨deRhamStepFun φ₀ φ₁ g.1,
          continuous_deRhamStepFun hφ₀.toLipschitzWith.continuous hφ₁.toLipschitzWith.continuous
            g.1.continuous (by rw [g.2.1, g.2.2]; exact hjoin)⟩, by
        constructor
        · change deRhamStepFun φ₀ φ₁ g.1 0 = p₀; unfold deRhamStepFun
          have h0 : ((0 : unitInterval) : ℝ) < 1 / 2 := by norm_num
          split_ifs with hlt
          · rw [deRhamLeft_zero, g.2.1]; exact hφ₀.fixedPoint_isFixedPt
          · exact absurd h0 hlt
        · change deRhamStepFun φ₀ φ₁ g.1 1 = p₁; unfold deRhamStepFun
          have h1 : ¬ ((1 : unitInterval) : ℝ) < 1 / 2 := by norm_num
          split_ifs with hlt
          · exact absurd hlt h1
          · rw [deRhamRight_one, g.2.2]; exact hφ₁.fixedPoint_isFixedPt⟩
    let K : ℝ≥0 := max K₀ K₁
    have hT_lip : LipschitzWith K T := by
      refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
      change dist (T g₁ : C(unitInterval, E)) (T g₂ : C(unitInterval, E)) ≤
        (K : ℝ) * dist (g₁ : C(unitInterval, E)) (g₂ : C(unitInterval, E))
      refine (ContinuousMap.dist_le (by positivity)).mpr fun x ↦ ?_
      change dist (deRhamStepFun φ₀ φ₁ g₁.1 x) (deRhamStepFun φ₀ φ₁ g₂.1 x) ≤ _
      unfold deRhamStepFun; split_ifs with hx
      · calc dist (φ₀ (g₁.1 (deRhamLeft hx.le))) (φ₀ (g₂.1 (deRhamLeft hx.le)))
            ≤ (K₀ : ℝ) * dist (g₁.1 (deRhamLeft hx.le)) (g₂.1 (deRhamLeft hx.le)) :=
              hφ₀.dist_le_mul _ _
          _ ≤ (K : ℝ) * dist (g₁ : C(unitInterval, E)) (g₂ : C(unitInterval, E)) := by
              gcongr
              · exact NNReal.coe_le_coe.mpr (le_max_left K₀ K₁)
              · exact ContinuousMap.dist_apply_le_dist _
      · calc dist (φ₁ (g₁.1 (deRhamRight (not_lt.mp hx))))
              (φ₁ (g₂.1 (deRhamRight (not_lt.mp hx))))
            ≤ (K₁ : ℝ) * dist (g₁.1 (deRhamRight (not_lt.mp hx)))
                (g₂.1 (deRhamRight (not_lt.mp hx))) := hφ₁.dist_le_mul _ _
          _ ≤ (K : ℝ) * dist (g₁ : C(unitInterval, E)) (g₂ : C(unitInterval, E)) := by
              gcongr
              · exact NNReal.coe_le_coe.mpr (le_max_right K₀ K₁)
              · exact ContinuousMap.dist_apply_le_dist _
    have hT_contr : ContractingWith K T := ⟨max_lt hφ₀.1 hφ₁.1, hT_lip⟩
    let fS : S := hT_contr.fixedPoint T
    have hfS_fix : T fS = fS := hT_contr.fixedPoint_isFixedPt
    refine ⟨fS.1, fS.1.continuous, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hpt : deRhamStepFun φ₀ φ₁ fS.1 x = fS.1 x := congr_arg (fun u : S ↦ u.1 x) hfS_fix
      unfold deRhamStepFun at hpt; split_ifs at hpt; exact hpt.symm
    · have hpt : deRhamStepFun φ₀ φ₁ fS.1 x = fS.1 x := congr_arg (fun u : S ↦ u.1 x) hfS_fix
      unfold deRhamStepFun at hpt; split_ifs at hpt with hlt
      · exact absurd hx hlt.not_ge
      · exact hpt.symm

/-- de Rham's theorem (1957) on any real Banach space: there exists a unique continuous solution
$f : [0, 1] \to E$ of `IsDeRhamSolution φ₀ φ₁` if and only if
$\varphi_1(\mathrm{Fix}(\varphi_0)) = \varphi_0(\mathrm{Fix}(\varphi_1))$. -/
theorem existsUnique_continuous_deRham_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K₀ K₁ : ℝ≥0} {φ₀ φ₁ : E → E}
    (hφ₀ : ContractingWith K₀ φ₀) (hφ₁ : ContractingWith K₁ φ₁) :
    (∃! f : unitInterval → E, Continuous f ∧ IsDeRhamSolution φ₀ φ₁ f) ↔
      φ₁ (hφ₀.fixedPoint φ₀) = φ₀ (hφ₁.fixedPoint φ₁) := by
  rw [← exists_continuous_deRham_iff hφ₀ hφ₁]
  exact ⟨ExistsUnique.exists, fun ⟨f, hf_cont, hf_sol⟩ ↦
    ⟨f, ⟨hf_cont, hf_sol⟩, fun _ ⟨hg_cont, hg_sol⟩ ↦
      eq_of_continuous_isDeRhamSolution hφ₀ hφ₁ hg_cont hg_sol hf_cont hf_sol⟩⟩

/-- Planar specialization of de Rham's theorem on $\mathbb{R}^2$. -/
theorem existsUnique_continuous_deRham_r2_iff {K₀ K₁ : ℝ≥0}
    {φ₀ φ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ₀ : ContractingWith K₀ φ₀) (hφ₁ : ContractingWith K₁ φ₁) :
    (∃! f : unitInterval → EuclideanSpace ℝ (Fin 2),
        Continuous f ∧ IsDeRhamSolution φ₀ φ₁ f) ↔
      φ₁ (hφ₀.fixedPoint φ₀) = φ₀ (hφ₁.fixedPoint φ₁) :=
  existsUnique_continuous_deRham_iff hφ₀ hφ₁

/-- The image $f([0, 1])$ of any continuous solution to de Rham's functional equation for a
hyperbolic two-map IFS $\{\varphi_0, \varphi_1\}$ equals the Hutchinson attractor. -/
theorem range_deRhamSolution_eq_attractor {E : Type*} [MetricSpace E] [CompleteSpace E]
    [Nonempty E] {φ : Fin 2 → E → E} (hw : Dynamics.IsHyperbolicIFS φ)
    {f : unitInterval → E} (hf_cont : Continuous f)
    (hf_sol : IsDeRhamSolution (φ 0) (φ 1) f) :
    Set.range f = (hw.attractor : Set E) := by
  obtain ⟨r, hr⟩ := id hw
  have hφ₀ : ContractingWith r (φ 0) := hr.contractingWith 0
  have hφ₁ : ContractingWith r (φ 1) := hr.contractingWith 1
  have hjoin := fixedPoint_comm_of_continuous_isDeRhamSolution hφ₀ hφ₁ hf_cont hf_sol
  let B : NonemptyCompacts E := ⟨⟨Set.range f, isCompact_range hf_cont⟩, Set.range_nonempty f⟩
  have hself : (⋃ i : Fin 2, φ i '' (B : Set E)) = (B : Set E) := by
    ext z; simp only [B, NonemptyCompacts.coe_mk, Compacts.coe_mk, mem_iUnion, mem_image, mem_range]
    constructor
    · rintro ⟨i, _, ⟨u, rfl⟩, rfl⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rcases lt_or_eq_of_le u.2.2 with hu | hu
        · let x : unitInterval := ⟨(u : ℝ) / 2, ⟨by have := u.2.1; linarith, by linarith⟩⟩
          have hx : (x : ℝ) < 1 / 2 := by change (u : ℝ) / 2 < 1 / 2; linarith
          have hleft : deRhamLeft hx.le = u := by
            apply Subtype.ext; change 2 * ((u : ℝ) / 2) = (u : ℝ); ring
          exact ⟨x, by rw [hf_sol.left_branch x hx, hleft]⟩
        · have hu1 : u = 1 := Subtype.ext hu
          refine ⟨⟨1 / 2, by norm_num⟩, ?_⟩
          rw [hu1, hf_sol.map_half_eq, hf_sol.map_zero_eq_fixedPoint hφ₀,
            hf_sol.map_one_eq_fixedPoint hφ₁, hjoin]
      · let x : unitInterval :=
          ⟨((u : ℝ) + 1) / 2, ⟨by have := u.2.1; linarith, by have := u.2.2; linarith⟩⟩
        have hx : 1 / 2 ≤ (x : ℝ) := by change 1 / 2 ≤ ((u : ℝ) + 1) / 2; have := u.2.1; linarith
        have hright : deRhamRight hx = u := by
          apply Subtype.ext; change 2 * (((u : ℝ) + 1) / 2) - 1 = (u : ℝ); ring
        exact ⟨x, by rw [hf_sol.right_branch x hx, hright]⟩
    · rintro ⟨x, rfl⟩
      rcases lt_or_ge (x : ℝ) (1 / 2) with hx | hx
      · exact ⟨0, f (deRhamLeft hx.le), ⟨deRhamLeft hx.le, rfl⟩, (hf_sol.left_branch x hx).symm⟩
      · exact ⟨1, f (deRhamRight hx), ⟨deRhamRight hx, rfl⟩, (hf_sol.right_branch x hx).symm⟩
  exact congr_arg (fun K : NonemptyCompacts E ↦ (K : Set E))
    (Dynamics.eq_attractor_of_iUnion_image_eq hw hself)

/-! ### 3. Lévy's IFS, Dragon Curve $L$, Triangle Stages, and de Rham Curve -/

/-- The complex similarity factor $\alpha = (1 - i) / 2$ of Lévy's dragon curve. -/
noncomputable def levyAlpha : ℂ := (1 - Complex.I) / 2
/-- Definitional equality for `levyAlpha`. -/
lemma levyAlpha_def : levyAlpha = (1 - Complex.I) / 2 := by rfl
/-- Real part of `levyAlpha`. -/
@[simp, grind =] lemma levyAlpha_re : levyAlpha.re = 1 / 2 := by simp [levyAlpha]
/-- Imaginary part of `levyAlpha`. -/
@[simp, grind =] lemma levyAlpha_im : levyAlpha.im = -1 / 2 := by simp [levyAlpha]
/-- Complementary factor $1 - \alpha = (1 + i) / 2$. -/
lemma one_sub_levyAlpha : 1 - levyAlpha = (1 + Complex.I) / 2 := by rw [levyAlpha_def]; ring
/-- `levyAlpha` is nonzero. -/
lemma levyAlpha_ne_zero : levyAlpha ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h; simp at hre
/-- $1 - \text{`levyAlpha`}$ is nonzero. -/
lemma one_sub_levyAlpha_ne_zero : 1 - levyAlpha ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h; simp at hre; norm_num at hre
/-- Multiplicative inverse $\alpha^{-1} = 1 + i$. -/
lemma levyAlpha_inv : levyAlpha⁻¹ = 1 + Complex.I := by
  refine inv_eq_of_mul_eq_one_right ?_; rw [levyAlpha_def]; ring_nf; rw [Complex.I_sq]; norm_num
/-- Quarter-turn rotation identity $i \alpha = 1 - \alpha$. -/
lemma mul_I_levyAlpha : Complex.I * levyAlpha = 1 - levyAlpha := by
  rw [levyAlpha_def]; ring_nf; rw [Complex.I_sq]; ring
/-- Quotient identity $(1 - \alpha) / \alpha = i$. -/
lemma one_sub_div_levyAlpha : (1 - levyAlpha) / levyAlpha = Complex.I := by
  rw [← mul_I_levyAlpha, mul_div_cancel_right₀ _ levyAlpha_ne_zero]
/-- Product identity $\alpha (1 - \alpha) = 1 / 2$. -/
lemma levyAlpha_mul_one_sub : levyAlpha * (1 - levyAlpha) = (1 / 2 : ℂ) := by
  rw [levyAlpha_def]; ring_nf; rw [Complex.I_sq]; norm_num
/-- Complex norm $\|\alpha\| = \sqrt{2} / 2$. -/
lemma norm_levyAlpha : ‖levyAlpha‖ = Real.sqrt 2 / 2 := by
  have hsq₁ : ‖levyAlpha‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, levyAlpha_re, levyAlpha_im]; norm_num
  have hsq₂ : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hsq₁.trans hsq₂.symm)
/-- Complex norm $\|1 - \alpha\| = \sqrt{2} / 2$. -/
lemma norm_one_sub_levyAlpha : ‖1 - levyAlpha‖ = Real.sqrt 2 / 2 := by
  rw [← mul_I_levyAlpha, norm_mul, Complex.norm_I, one_mul, norm_levyAlpha]
/-- Strict sub-unit norm bound $\|\alpha\| < 1$. -/
lemma norm_levyAlpha_lt_one : ‖levyAlpha‖ < 1 := by
  rw [norm_levyAlpha]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
/-- Strict sub-unit norm bound $\|1 - \alpha\| < 1$. -/
lemma norm_one_sub_levyAlpha_lt_one : ‖1 - levyAlpha‖ < 1 := by
  rw [norm_one_sub_levyAlpha, ← norm_levyAlpha]; exact norm_levyAlpha_lt_one
/-- First contracting similarity $\psi_0(z) = \alpha z$ of Lévy's iterated function system. -/
noncomputable def levyPsi₀ (z : ℂ) : ℂ := levyAlpha * z
/-- Definitional equality for `levyPsi₀`. -/
lemma levyPsi₀_def : levyPsi₀ = fun z : ℂ ↦ levyAlpha * z := by rfl
/-- Pointwise evaluation of `levyPsi₀`. -/
@[simp, grind =] lemma levyPsi₀_apply (z : ℂ) : levyPsi₀ z = levyAlpha * z := by rfl
/-- Second contracting similarity $\psi_1(z) = (1 - \alpha) z + \alpha$ of Lévy's IFS. -/
noncomputable def levyPsi₁ (z : ℂ) : ℂ := (1 - levyAlpha) * z + levyAlpha
/-- Definitional equality for `levyPsi₁`. -/
lemma levyPsi₁_def : levyPsi₁ = fun z : ℂ ↦ (1 - levyAlpha) * z + levyAlpha := by rfl
/-- Pointwise evaluation of `levyPsi₁`. -/
@[simp, grind =] lemma levyPsi₁_apply (z : ℂ) :
    levyPsi₁ z = (1 - levyAlpha) * z + levyAlpha := by rfl
/-- Indexed two-branch iterated function system `levyIFS` $= (\psi_0, \psi_1)$ on $\mathbb{C}$. -/
noncomputable def levyIFS : Fin 2 → ℂ → ℂ := fun i ↦ if i = 0 then levyPsi₀ else levyPsi₁
/-- Definitional equality for `levyIFS`. -/
lemma levyIFS_def : levyIFS = fun i : Fin 2 ↦ if i = 0 then levyPsi₀ else levyPsi₁ := by rfl
/-- Branch $0$ of `levyIFS` is `levyPsi₀`. -/
@[simp, grind =] lemma levyIFS_zero : levyIFS 0 = levyPsi₀ := by rfl
/-- Branch $1$ of `levyIFS` is `levyPsi₁`. -/
@[simp, grind =] lemma levyIFS_one : levyIFS 1 = levyPsi₁ := by rfl

/-- `levyPsi₀` is a contracting similarity on $\mathbb{C}$ with ratio $\sqrt{2} / 2$. -/
theorem isContractingSimilarity_levyPsi₀ :
    Dynamics.IsContractingSimilarity (Real.sqrt 2 / 2) levyPsi₀ := by
  refine ⟨by positivity, by rw [← norm_levyAlpha]; exact norm_levyAlpha_lt_one, fun x y ↦ ?_⟩
  simp only [levyPsi₀_apply, dist_eq_norm, ← mul_sub, norm_mul, norm_levyAlpha]
/-- `levyPsi₁` is a contracting similarity on $\mathbb{C}$ with ratio $\sqrt{2} / 2$. -/
theorem isContractingSimilarity_levyPsi₁ :
    Dynamics.IsContractingSimilarity (Real.sqrt 2 / 2) levyPsi₁ := by
  refine ⟨by positivity, by rw [← norm_one_sub_levyAlpha]; exact norm_one_sub_levyAlpha_lt_one,
    fun x y ↦ ?_⟩
  simp only [levyPsi₁_apply, dist_eq_norm]
  have hsub : (1 - levyAlpha) * x + levyAlpha - ((1 - levyAlpha) * y + levyAlpha) =
      (1 - levyAlpha) * (x - y) := by ring
  rw [hsub, norm_mul, norm_one_sub_levyAlpha]
/-- Every branch of `levyIFS` is a contracting similarity with ratio $\sqrt{2} / 2$. -/
theorem isContractingSimilarity_levyIFS (i : Fin 2) :
    Dynamics.IsContractingSimilarity (Real.sqrt 2 / 2) (levyIFS i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact isContractingSimilarity_levyPsi₀
  · exact isContractingSimilarity_levyPsi₁
/-- `levyIFS` is a hyperbolic iterated function system on $\mathbb{C}$. -/
theorem isHyperbolicIFS_levyIFS : Dynamics.IsHyperbolicIFS levyIFS :=
  Dynamics.isHyperbolicIFS_of_isContractingSimilarity isContractingSimilarity_levyIFS
/-- The unique Banach fixed point of `levyPsi₀` is $0$. -/
@[simp, grind =] theorem fixedPoint_levyPsi₀ {K : ℝ≥0} (h : ContractingWith K levyPsi₀) :
    h.fixedPoint levyPsi₀ = 0 := (h.fixedPoint_unique (by simp [Function.IsFixedPt])).symm
/-- The unique Banach fixed point of `levyPsi₁` is $1$. -/
@[simp, grind =] theorem fixedPoint_levyPsi₁ {K : ℝ≥0} (h : ContractingWith K levyPsi₁) :
    h.fixedPoint levyPsi₁ = 1 := (h.fixedPoint_unique (by simp [Function.IsFixedPt])).symm

/-- Lévy's dragon curve bundled in `TopologicalSpace.NonemptyCompacts ℂ`. -/
noncomputable def levyDragonCompacts : NonemptyCompacts ℂ := isHyperbolicIFS_levyIFS.attractor
/-- Definitional equality for `levyDragonCompacts`. -/
lemma levyDragonCompacts_def : levyDragonCompacts = isHyperbolicIFS_levyIFS.attractor := by rfl
/-- Lévy's dragon curve $L \subseteq \mathbb{C}$, the unique nonempty compact attractor of
$\{\psi_0, \psi_1\}$. -/
noncomputable def levyDragon : Set ℂ := (levyDragonCompacts : Set ℂ)
/-- Definitional equality for `levyDragon`. -/
lemma levyDragon_def : levyDragon = (levyDragonCompacts : Set ℂ) := by rfl
/-- Coercion of `levyDragonCompacts` to `Set ℂ` is `levyDragon`. -/
@[simp, norm_cast, grind =]
lemma coe_levyDragonCompacts : (levyDragonCompacts : Set ℂ) = levyDragon := by rfl
/-- `levyDragon` is nonempty. -/
theorem levyDragon_nonempty : levyDragon.Nonempty := levyDragonCompacts.nonempty
/-- `levyDragon` is compact. -/
theorem isCompact_levyDragon : IsCompact levyDragon := levyDragonCompacts.isCompact

private lemma iUnion_levyIFS_image (S : Set ℂ) :
    (⋃ i : Fin 2, levyIFS i '' S) = levyPsi₀ '' S ∪ levyPsi₁ '' S := by
  ext z; simp only [mem_iUnion, mem_union]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact Or.inl hi
  · exact Or.inr hi

/-- Self-similarity equation $L = \psi_0(L) \cup \psi_1(L)$ for `levyDragon`. -/
theorem levyDragon_eq_union : levyDragon = levyPsi₀ '' levyDragon ∪ levyPsi₁ '' levyDragon := by
  rw [← iUnion_levyIFS_image, levyDragon_def, levyDragonCompacts_def]
  exact (Dynamics.iUnion_image_attractor isHyperbolicIFS_levyIFS).symm

/-- `levyDragon` is the unique nonempty compact subset $L \subseteq \mathbb{C}$ satisfying
$L = \psi_0(L) \cup \psi_1(L)$. -/
theorem existsUnique_levyDragon :
    ∃! L : Set ℂ, L.Nonempty ∧ IsCompact L ∧ L = levyPsi₀ '' L ∪ levyPsi₁ '' L := by
  refine ⟨levyDragon, ⟨levyDragon_nonempty, isCompact_levyDragon, levyDragon_eq_union⟩, ?_⟩
  rintro L ⟨hL_ne, hL_comp, hL_eq⟩
  let B : NonemptyCompacts ℂ := ⟨⟨L, hL_comp⟩, hL_ne⟩
  have hB_union : (⋃ i : Fin 2, levyIFS i '' (B : Set ℂ)) = (B : Set ℂ) := by
    change (⋃ i : Fin 2, levyIFS i '' L) = L; rw [iUnion_levyIFS_image]; exact hL_eq.symm
  exact congr_arg (fun K : NonemptyCompacts ℂ ↦ (K : Set ℂ))
    (Dynamics.eq_attractor_of_iUnion_image_eq isHyperbolicIFS_levyIFS hB_union)

/-- Coding sequence representation of `levyDragon`. -/
theorem levyDragon_eq_range_codingLimit :
    levyDragon = Set.range (ifsCodingLimit isHyperbolicIFS_levyIFS 0) :=
  attractor_eq_range_ifsCodingLimit isHyperbolicIFS_levyIFS
/-- $0$ belongs to `levyDragon`. -/
theorem zero_mem_levyDragon : (0 : ℂ) ∈ levyDragon := by
  rw [levyDragon_eq_range_codingLimit]; refine ⟨fun _ ↦ 0, ?_⟩
  have hconst : ∀ k : ℕ, ifsWordMap levyIFS (fun _ ↦ 0) k 0 = 0 := fun k ↦ by
    induction k with | zero => rfl | succ k ih => simpa [ifsWordMap_succ] using ih
  exact tendsto_nhds_unique (tendsto_ifsCodingLimit isHyperbolicIFS_levyIFS 0 (fun _ ↦ 0))
    (by simp [hconst])
/-- $1$ belongs to `levyDragon`. -/
theorem one_mem_levyDragon : (1 : ℂ) ∈ levyDragon := by
  rw [levyDragon_eq_range_codingLimit]; refine ⟨fun _ ↦ 1, ?_⟩
  rw [ifsCodingLimit_indep isHyperbolicIFS_levyIFS 0 1 (fun _ ↦ 1)]
  have hconst : ∀ k : ℕ, ifsWordMap levyIFS (fun _ ↦ 1) k 1 = 1 := fun k ↦ by
    induction k with | zero => rfl | succ k ih => simpa [ifsWordMap_succ] using ih
  exact tendsto_nhds_unique (tendsto_ifsCodingLimit isHyperbolicIFS_levyIFS 1 (fun _ ↦ 1))
    (by simp [hconst])
/-- `levyAlpha` belongs to `levyDragon`. -/
theorem levyAlpha_mem_levyDragon : levyAlpha ∈ levyDragon := by
  rw [levyDragon_eq_union]; exact Or.inr ⟨0, zero_mem_levyDragon, by simp⟩

/-- Initial isosceles right triangle $A_0 = \mathrm{conv}\{0, 1, \frac{1}{2} - \frac{i}{2}\}$ in
the construction of Lévy's dragon curve. -/
noncomputable def levyTriangle₀ : Set ℂ :=
  convexHull ℝ ({0, 1, (1 / 2 : ℂ) - Complex.I / 2} : Set ℂ)
/-- Definitional equality for `levyTriangle₀`. -/
lemma levyTriangle₀_def :
    levyTriangle₀ = convexHull ℝ ({0, 1, (1 / 2 : ℂ) - Complex.I / 2} : Set ℂ) := by rfl
/-- `levyTriangle₀` is nonempty. -/
theorem levyTriangle₀_nonempty : levyTriangle₀.Nonempty := ⟨0, subset_convexHull ℝ _ (by simp)⟩
/-- `levyTriangle₀` is compact. -/
theorem isCompact_levyTriangle₀ : IsCompact levyTriangle₀ :=
  (((Set.finite_singleton _).insert _).insert _).isCompact_convexHull ℝ
/-- `levyTriangle₀` bundled in `TopologicalSpace.NonemptyCompacts ℂ`. -/
noncomputable def levyTriangleCompacts₀ : NonemptyCompacts ℂ :=
  ⟨⟨levyTriangle₀, isCompact_levyTriangle₀⟩, levyTriangle₀_nonempty⟩
/-- Definitional equality for `levyTriangleCompacts₀`. -/
lemma levyTriangleCompacts₀_def :
    levyTriangleCompacts₀ =
      ⟨⟨levyTriangle₀, isCompact_levyTriangle₀⟩, levyTriangle₀_nonempty⟩ := by rfl
/-- Coercion of `levyTriangleCompacts₀` to `Set ℂ` is `levyTriangle₀`. -/
@[simp, norm_cast, grind =]
lemma coe_levyTriangleCompacts₀ : (levyTriangleCompacts₀ : Set ℂ) = levyTriangle₀ := by rfl

/-- Stage-$n$ compact approximation $A_n = \mathcal{H}_{\psi}^{[n]}(A_0)$ of Lévy's dragon curve. -/
noncomputable def levyApproxStage (n : ℕ) : NonemptyCompacts ℂ :=
  (Dynamics.hutchinsonOp levyIFS isHyperbolicIFS_levyIFS.continuous)^[n] levyTriangleCompacts₀
/-- Definitional equality for `levyApproxStage`. -/
lemma levyApproxStage_def (n : ℕ) :
    levyApproxStage n =
      (Dynamics.hutchinsonOp levyIFS isHyperbolicIFS_levyIFS.continuous)^[n]
        levyTriangleCompacts₀ := by rfl
/-- Stage $0$ of `levyApproxStage` is `levyTriangleCompacts₀`. -/
@[simp, grind =] lemma levyApproxStage_zero : levyApproxStage 0 = levyTriangleCompacts₀ := by rfl
/-- Recursive step $A_{n+1} = \mathcal{H}_{\psi}(A_n)$ for `levyApproxStage`. -/
@[simp, grind =] lemma levyApproxStage_succ (n : ℕ) :
    levyApproxStage (n + 1) =
      Dynamics.hutchinsonOp levyIFS isHyperbolicIFS_levyIFS.continuous (levyApproxStage n) :=
  Function.iterate_succ_apply' _ n _
/-- Hausdorff convergence of `levyApproxStage` to `levyDragonCompacts`. -/
theorem tendsto_levyApproxStage_levyDragonCompacts :
    Tendsto levyApproxStage atTop (𝓝 levyDragonCompacts) :=
  Dynamics.tendsto_iterate_hutchinsonOp isHyperbolicIFS_levyIFS levyTriangleCompacts₀

/-- Predicate stating that $f : [0, 1] \to \mathbb{C}$ satisfies Lévy's de Rham functional
equation. -/
def IsLevyDeRhamSolution (f : unitInterval → ℂ) : Prop := IsDeRhamSolution levyPsi₀ levyPsi₁ f
/-- Definitional equality for `IsLevyDeRhamSolution`. -/
lemma isLevyDeRhamSolution_def (f : unitInterval → ℂ) :
    IsLevyDeRhamSolution f = IsDeRhamSolution levyPsi₀ levyPsi₁ f := by rfl
/-- Simp characterization of `IsLevyDeRhamSolution`. -/
@[simp, grind =] lemma isLevyDeRhamSolution_iff {f : unitInterval → ℂ} :
    IsLevyDeRhamSolution f ↔ IsDeRhamSolution levyPsi₀ levyPsi₁ f := by rfl
/-- Existence and uniqueness of a continuous solution $f : [0, 1] \to \mathbb{C}$ to
`IsLevyDeRhamSolution`. -/
theorem existsUnique_continuous_levyDeRham :
    ∃! f : unitInterval → ℂ, Continuous f ∧ IsLevyDeRhamSolution f := by
  simp only [isLevyDeRhamSolution_iff]
  rw [existsUnique_continuous_deRham_iff isContractingSimilarity_levyPsi₀.contractingWith
      isContractingSimilarity_levyPsi₁.contractingWith]
  simp

/-- The unique continuous complex-valued curve $f : [0, 1] \to \mathbb{C}$ solving Lévy's de Rham
functional equation. -/
noncomputable def levyCurve : unitInterval → ℂ := existsUnique_continuous_levyDeRham.exists.choose
/-- Definitional equality for `levyCurve`. -/
lemma levyCurve_def : levyCurve = existsUnique_continuous_levyDeRham.exists.choose := by rfl
/-- `levyCurve` is continuous on $[0, 1]$. -/
theorem continuous_levyCurve : Continuous levyCurve :=
  existsUnique_continuous_levyDeRham.exists.choose_spec.1
/-- `levyCurve` satisfies `IsLevyDeRhamSolution`. -/
theorem isLevyDeRhamSolution_levyCurve : IsLevyDeRhamSolution levyCurve :=
  existsUnique_continuous_levyDeRham.exists.choose_spec.2
/-- Any bounded solution $f : [0, 1] \to \mathbb{C}$ of `IsLevyDeRhamSolution` equals
`levyCurve`. -/
theorem eq_levyCurve_of_isBounded_solution {f : unitInterval → ℂ}
    (hf : IsLevyDeRhamSolution f) (hbdd : Bornology.IsBounded (Set.range f)) : f = levyCurve :=
  eq_of_isDeRhamSolution_of_isBounded
    isContractingSimilarity_levyPsi₀.contractingWith
    isContractingSimilarity_levyPsi₁.contractingWith
    hf isLevyDeRhamSolution_levyCurve hbdd (isCompact_range continuous_levyCurve).isBounded
/-- Any continuous solution $f : [0, 1] \to \mathbb{C}$ of `IsLevyDeRhamSolution` equals
`levyCurve`. -/
theorem eq_levyCurve_of_continuous_solution {f : unitInterval → ℂ}
    (hf_cont : Continuous f) (hf : IsLevyDeRhamSolution f) : f = levyCurve :=
  eq_levyCurve_of_isBounded_solution hf (isCompact_range hf_cont).isBounded
/-- Endpoint value `levyCurve 0 = 0`. -/
@[simp, grind =] theorem levyCurve_zero : levyCurve 0 = 0 := by
  simpa using isLevyDeRhamSolution_levyCurve.map_zero_eq_fixedPoint
    isContractingSimilarity_levyPsi₀.contractingWith
/-- Endpoint value `levyCurve 1 = 1`. -/
@[simp, grind =] theorem levyCurve_one : levyCurve 1 = 1 := by
  simpa using isLevyDeRhamSolution_levyCurve.map_one_eq_fixedPoint
    isContractingSimilarity_levyPsi₁.contractingWith
/-- Midpoint value `levyCurve (1 / 2) = levyAlpha`. -/
theorem levyCurve_half : levyCurve ⟨1 / 2, by norm_num⟩ = levyAlpha := by
  rw [isLevyDeRhamSolution_levyCurve.map_half_eq, levyCurve_zero, levyPsi₁_apply]; ring
/-- The image $f([0, 1])$ of `levyCurve` equals Lévy's dragon curve `levyDragon`. -/
theorem range_levyCurve_eq_levyDragon : Set.range levyCurve = levyDragon :=
  range_deRhamSolution_eq_attractor isHyperbolicIFS_levyIFS continuous_levyCurve
    isLevyDeRhamSolution_levyCurve

end Papers.arxiv_2605_02988
