module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillaume Lecomte, "The Certification Limits of KS-Type Layer Relaxations: A Square-Root Ceiling
and Its Breakdown", arXiv:2607.12134 (v1), https://arxiv.org/abs/2607.12134. Original paper
copyright (c) 2026 Guillaume Lecomte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_12134/README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Separable Bilinear Layer Relaxations and Witness Axioms

This module formalizes the foundational definitions and algebraic infrastructure for separable
bilinear (Kuznetsov--Sahinidis-type) one-dimensional layer relaxations, admissible layer
compositions, span exclusion and certified relaxation spans, sound reference sequences, low-energy
witness axioms, and the inter-layer kernel sums and rate constants governing the square-root
deficit ceiling.

## Main declarations

- `Papers.arxiv_2607_12134.LayerSpace`, `Papers.arxiv_2607_12134.configSize`: configuration
spaces equipped with an
  energy functional $E : X \to \mathbb{R}$, positive layer span $D \ge 1$, positive integer layer
  populations $n_k \ge 1$, and total configuration size $N = \sum_k n_k$.
- `Papers.arxiv_2607_12134.BilinearLayerRelaxation`: separable bilinear layer relaxations $(g,
\kappa)$ with
  `singletonCost` ($\gamma = g(1)$), `IsNormalized` ($\gamma = 0$), `relaxationEnergy`
  ($E_{\mathrm{LB}}(n)$), and `IsLowerBoundOn` ($E_{\mathrm{LB}}(n(x)) \le E(x)$).
- `Papers.arxiv_2607_12134.layerCompositions`,
`Papers.arxiv_2607_12134.BilinearLayerRelaxation.minRelaxationEnergy`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.IsExcludedSpan`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.relaxationSpan`: admissible compositions
  $n \in \mathbb{N}_{\ge 1}^D$ of size $N$, minimum relaxation energy on span $D$, span exclusion
  against a reference $V_{\mathrm{ref}}$, and the largest non-excluded span $\rho(N)$.
- `Papers.arxiv_2607_12134.refFromSeq`, `Papers.arxiv_2607_12134.refSup`,
`Papers.arxiv_2607_12134.IsSoundRefOn`: per-unit-size
  reference sequences $V_{\mathrm{ref}}(N) = -u_N N$, uniform upper bound
  $\bar{u} = \sup_{N \ge 1} u_N$, and soundness on size-$N$ fibers.
- `Papers.arxiv_2607_12134.chainArmPop`, `Papers.arxiv_2607_12134.HasPairWitness`,
`Papers.arxiv_2607_12134.HasChainArmWitness`:
  the chain-with-arm layer profile on $2n$ layers and the low-energy witness axioms `(W1)` and
  `(W2)`.
- `Papers.arxiv_2607_12134.BilinearLayerRelaxation.allOnesCoupling`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.armPotential`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.upperArmPotential`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.relaxationEnergy_chainArmPop`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.nearestBound`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.ceilingBudget`,
  `Papers.arxiv_2607_12134.BilinearLayerRelaxation.ceilingRate`: all-ones coupling sum $B_m$, arm
  potential
  $\Phi_m(c)$ and upper envelope $\overline{\Phi}_m$, chain-with-arm relaxation energy identity,
  and ceiling constants $\kappa_0$, $w$, and $v$.

## Source correspondence

- : class of configuration spaces, separable bilinear layer relaxations, and
  witness axioms (`LayerSpace`, `BilinearLayerRelaxation`, `HasPairWitness`,
  `HasChainArmWitness`).
- : configuration space with energy, occupied-layer span, and positive layer
  populations (`LayerSpace`, `configSize`, `one_le_configSize`, `span_le_configSize`,
  `span_eq_configSize_iff`).
- , : separable bilinear layer relaxation, relaxation energy
  functional $E_{\mathrm{LB}}$, validity, normalization, span exclusion, relaxation span $\rho(N)$,
  reference sequence, and soundness (`BilinearLayerRelaxation`,
  `BilinearLayerRelaxation.singletonCost`, `BilinearLayerRelaxation.IsNormalized`,
  `BilinearLayerRelaxation.relaxationEnergy`, `BilinearLayerRelaxation.IsLowerBoundOn`,
  `layerCompositions`, `BilinearLayerRelaxation.minRelaxationEnergy`,
  `BilinearLayerRelaxation.IsExcludedSpan`, `BilinearLayerRelaxation.relaxationSpan`, `refFromSeq`,
  `refSup`, `IsSoundRefOn`).
- : adjacent-pair witness `(W1)` and chain-with-arm witness `(W2)`
  (`chainArmPop`, `HasPairWitness`, `HasChainArmWitness`).
- : kernel coupling sums $B_m$, $\Phi_m(c)$, $\overline{\Phi}_m$ and ceiling
  constants $\kappa_0$, $w$, $v$ (`BilinearLayerRelaxation.allOnesCoupling`,
  `BilinearLayerRelaxation.armPotential`, `BilinearLayerRelaxation.upperArmPotential`,
  `BilinearLayerRelaxation.nearestBound`, `BilinearLayerRelaxation.ceilingBudget`,
  `BilinearLayerRelaxation.ceilingRate`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12134

universe u

/-! ### Configuration Spaces and Layer Populations -/

/-- A configuration space equipped with an energy functional $E : X \to \mathbb{R}$, a positive
occupied-layer span $D \ge 1$, and positive integer layer populations
$n_0, \dots, n_{D-1} \ge 1$. -/
class LayerSpace (X : Type u) where
  /-- Configuration energy $E(x)$. -/
  energy : X → ℝ
  /-- Number of occupied layers $D \ge 1$ (the profile span). -/
  span : X → ℕ
  /-- Positive integer population $n_k \ge 1$ in the $k$-th layer ($0$-indexed for
  $1 \le k \le D$). -/
  layerPop : (x : X) → Fin (span x) → ℕ
  /-- Every configuration has positive span $D \ge 1$. -/
  span_pos : ∀ x : X, 1 ≤ span x
  /-- Every layer in a configuration's span has population at least $1$. -/
  layerPop_pos : ∀ (x : X) (k : Fin (span x)), 1 ≤ layerPop x k

/-- Total configuration size $N = \sum_{k=0}^{D-1} n_k$ of a configuration $x$. -/
def configSize {X : Type u} [LayerSpace X] (x : X) : ℕ :=
  ∑ k : Fin (LayerSpace.span x), LayerSpace.layerPop x k

/-- Unfolding equation for `configSize`. -/
theorem configSize_def {X : Type u} [LayerSpace X] (x : X) :
    configSize x = ∑ k : Fin (LayerSpace.span x), LayerSpace.layerPop x k := by
  rfl

/-- Every configuration has total size at least its occupied-layer span. -/
theorem span_le_configSize {X : Type u} [LayerSpace X] (x : X) :
    LayerSpace.span x ≤ configSize x := by
  calc
    LayerSpace.span x = ∑ _k : Fin (LayerSpace.span x), 1 := by simp
    _ ≤ ∑ k : Fin (LayerSpace.span x), LayerSpace.layerPop x k :=
      Finset.sum_le_sum fun k _ ↦ LayerSpace.layerPop_pos x k

/-- Every configuration has total size $N \ge 1$. -/
theorem one_le_configSize {X : Type u} [LayerSpace X] (x : X) :
    1 ≤ configSize x :=
  (LayerSpace.span_pos x).trans (span_le_configSize x)

/-- A configuration's occupied-layer span equals its total size if and only if every layer has
population $1$. -/
theorem span_eq_configSize_iff {X : Type u} [LayerSpace X] {x : X} :
    LayerSpace.span x = configSize x ↔
      ∀ k : Fin (LayerSpace.span x), LayerSpace.layerPop x k = 1 := by
  constructor
  · intro h k
    have hsum : ∑ _j : Fin (LayerSpace.span x), 1 =
        ∑ j : Fin (LayerSpace.span x), LayerSpace.layerPop x j := by
      simpa [configSize] using h
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin (LayerSpace.span x))),
        1 ≤ LayerSpace.layerPop x j :=
      fun j _ ↦ LayerSpace.layerPop_pos x j
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum k (Finset.mem_univ k)).symm
  · intro h
    simp [configSize, h]

/-! ### Separable Bilinear Layer Relaxations -/

/-- A separable bilinear layer relaxation $(g, \kappa)$ consisting of a per-layer population cost
$g : \mathbb{N} \to \mathbb{R}$ and a nonnegative inter-layer coupling kernel
$\kappa : \mathbb{N} \to \mathbb{R}$ on positive layer distances $d \ge 1$. -/
@[ext]
structure BilinearLayerRelaxation where
  /-- Per-layer population cost $g : \mathbb{N} \to \mathbb{R}$. -/
  layerCost : ℕ → ℝ
  /-- Inter-layer coupling kernel $\kappa : \mathbb{N} \to \mathbb{R}$, evaluated on $d \ge 1$. -/
  kernel : ℕ → ℝ
  /-- Nonnegativity $\kappa(d) \ge 0$ for every layer distance $d \ge 1$. -/
  kernel_nonneg : ∀ d : ℕ, 1 ≤ d → 0 ≤ kernel d

/-- Singleton-layer cost $\gamma := g(1)$ of a bilinear layer relaxation. -/
def BilinearLayerRelaxation.singletonCost (R : BilinearLayerRelaxation) : ℝ :=
  R.layerCost 1

/-- Unfolding equation for `BilinearLayerRelaxation.singletonCost`. -/
theorem BilinearLayerRelaxation.singletonCost_def (R : BilinearLayerRelaxation) :
    R.singletonCost = R.layerCost 1 := by
  rfl

/-- Normalization predicate $\gamma = g(1) = 0$ on a bilinear layer relaxation. -/
def BilinearLayerRelaxation.IsNormalized (R : BilinearLayerRelaxation) : Prop :=
  R.singletonCost = 0

/-- Unfolding equation for `BilinearLayerRelaxation.IsNormalized`. -/
theorem BilinearLayerRelaxation.isNormalized_def (R : BilinearLayerRelaxation) :
    R.IsNormalized = (R.singletonCost = 0) := by
  rfl

@[simp, grind =]
theorem BilinearLayerRelaxation.isNormalized_iff {R : BilinearLayerRelaxation} :
    R.IsNormalized ↔ R.singletonCost = 0 := by
  rfl

/-- Separable bilinear layer relaxation energy
$E_{\mathrm{LB}}(n) = \sum_{k=0}^{D-1} g(n_k) - \sum_{0 \le i < j < D} \kappa(j - i)\, n_i n_j$. -/
def BilinearLayerRelaxation.relaxationEnergy (R : BilinearLayerRelaxation) {D : ℕ}
    (n : Fin D → ℕ) : ℝ :=
  (∑ k : Fin D, R.layerCost (n k)) -
    ∑ i : Fin D, ∑ j ∈ Finset.Ioi i, R.kernel ((j : ℕ) - (i : ℕ)) * (n i : ℝ) * (n j : ℝ)

/-- Unfolding equation for `BilinearLayerRelaxation.relaxationEnergy`. -/
theorem BilinearLayerRelaxation.relaxationEnergy_def (R : BilinearLayerRelaxation) {D : ℕ}
    (n : Fin D → ℕ) :
    R.relaxationEnergy n =
      (∑ k : Fin D, R.layerCost (n k)) -
        ∑ i : Fin D, ∑ j ∈ Finset.Ioi i, R.kernel ((j : ℕ) - (i : ℕ)) * (n i : ℝ) * (n j : ℝ) := by
  rfl

@[simp, grind =]
theorem BilinearLayerRelaxation.relaxationEnergy_zero_span (R : BilinearLayerRelaxation)
    (n : Fin 0 → ℕ) :
    R.relaxationEnergy n = 0 := by
  simp [relaxationEnergy]

@[simp]
theorem BilinearLayerRelaxation.relaxationEnergy_one_span (R : BilinearLayerRelaxation)
    (n : Fin 1 → ℕ) :
    R.relaxationEnergy n = R.layerCost (n 0) := by
  simp [relaxationEnergy]

/-- On two occupied layers, the relaxation energy equals
$g(n_0) + g(n_1) - \kappa(1)\, n_0 n_1$. -/
theorem BilinearLayerRelaxation.relaxationEnergy_two_span (R : BilinearLayerRelaxation)
    (n : Fin 2 → ℕ) :
    R.relaxationEnergy n =
      R.layerCost (n 0) + R.layerCost (n 1) - R.kernel 1 * (n 0 : ℝ) * (n 1 : ℝ) := by
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by
    ext j
    fin_cases j <;> simp
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by
    ext j
    fin_cases j <;> simp
  simp [relaxationEnergy, Fin.sum_univ_two, hIoi0, hIoi1]

/-- Reindexing a layer population vector along an equality of spans via `Fin.cast` preserves
`relaxationEnergy`. -/
theorem BilinearLayerRelaxation.relaxationEnergy_cast (R : BilinearLayerRelaxation) {D₁ D₂ : ℕ}
    (h : D₁ = D₂) (n : Fin D₂ → ℕ) :
    R.relaxationEnergy (fun k : Fin D₁ ↦ n (k.cast h)) = R.relaxationEnergy n := by
  subst h
  rfl

/-- Validity of a separable bilinear layer relaxation on a configuration space $X$:
$E_{\mathrm{LB}}(n(x)) \le E(x)$ for every configuration $x \in X$. -/
def BilinearLayerRelaxation.IsLowerBoundOn (R : BilinearLayerRelaxation) (X : Type u)
    [LayerSpace X] : Prop :=
  ∀ x : X, R.relaxationEnergy (LayerSpace.layerPop x) ≤ LayerSpace.energy x

/-- Unfolding equation for `BilinearLayerRelaxation.IsLowerBoundOn`. -/
theorem BilinearLayerRelaxation.isLowerBoundOn_def (R : BilinearLayerRelaxation) (X : Type u)
    [LayerSpace X] :
    R.IsLowerBoundOn X =
      ∀ x : X, R.relaxationEnergy (LayerSpace.layerPop x) ≤ LayerSpace.energy x := by
  rfl

@[simp, grind =]
theorem BilinearLayerRelaxation.isLowerBoundOn_iff {R : BilinearLayerRelaxation} {X : Type u}
    [LayerSpace X] :
    R.IsLowerBoundOn X ↔
      ∀ x : X, R.relaxationEnergy (LayerSpace.layerPop x) ≤ LayerSpace.energy x := by
  rfl

/-- Applying lower-bound validity of `R` on `X` to a configuration `x`. -/
theorem BilinearLayerRelaxation.IsLowerBoundOn.relaxationEnergy_le {R : BilinearLayerRelaxation}
    {X : Type u} [LayerSpace X] (hR : R.IsLowerBoundOn X) (x : X) :
    R.relaxationEnergy (LayerSpace.layerPop x) ≤ LayerSpace.energy x :=
  hR x

/-! ### Admissible Layer Compositions, Span Exclusion, and Relaxation Span -/

/-- Finite set of admissible positive integer layer compositions
$n : \mathrm{Fin}\, D \to \mathbb{N}$ satisfying $1 \le n_k$ for all $k$ and
$\sum_{k=0}^{D-1} n_k = N$. -/
def layerCompositions (N D : ℕ) : Finset (Fin D → ℕ) :=
  (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc 1 N).filter fun n ↦ ∑ k : Fin D, n k = N

/-- Unfolding equation for `layerCompositions`. -/
theorem layerCompositions_def (N D : ℕ) :
    layerCompositions N D =
      (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc 1 N).filter fun n ↦ ∑ k : Fin D, n k = N := by
  rfl

@[simp, grind =]
theorem mem_layerCompositions_iff {N D : ℕ} {n : Fin D → ℕ} :
    n ∈ layerCompositions N D ↔ (∀ k : Fin D, 1 ≤ n k) ∧ ∑ k : Fin D, n k = N := by
  simp only [layerCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun ⟨h, hsum⟩ ↦ ⟨fun k ↦ (h k).1, hsum⟩, fun ⟨hpos, hsum⟩ ↦ ⟨fun k ↦ ⟨hpos k, ?_⟩, hsum⟩⟩
  calc
    n k ≤ ∑ j : Fin D, n j :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (Finset.mem_univ k)
    _ = N := hsum

/-- Every configuration's layer population vector is an admissible composition of its total size
on its occupied-layer span. -/
theorem layerPop_mem_layerCompositions {X : Type u} [LayerSpace X] (x : X) :
    LayerSpace.layerPop x ∈ layerCompositions (configSize x) (LayerSpace.span x) :=
  mem_layerCompositions_iff.mpr ⟨LayerSpace.layerPop_pos x, configSize_def x ▸ rfl⟩

/-- Reindexing a configuration's layer population vector along span and size equalities yields an
admissible composition in `layerCompositions N D`. -/
theorem layerPop_cast_mem_layerCompositions {X : Type u} [LayerSpace X] (x : X) {N D : ℕ}
    (hN : configSize x = N) (hD : LayerSpace.span x = D) :
    (fun k : Fin D ↦ LayerSpace.layerPop x (k.cast hD.symm)) ∈ layerCompositions N D := by
  subst hN
  subst hD
  exact layerPop_mem_layerCompositions x

/-- For $N \ge 1$, the set of admissible compositions of $N$ into $D$ positive layers is nonempty
if and only if $1 \le D \le N$. -/
theorem layerCompositions_nonempty_iff {N D : ℕ} (hN : 1 ≤ N) :
    (layerCompositions N D).Nonempty ↔ 1 ≤ D ∧ D ≤ N := by
  constructor
  · rintro ⟨n, hn⟩
    rw [mem_layerCompositions_iff] at hn
    rcases hn with ⟨hpos, hsum⟩
    have hDN : D ≤ N := by
      calc
        D = ∑ _k : Fin D, 1 := by simp
        _ ≤ ∑ k : Fin D, n k := Finset.sum_le_sum fun k _ ↦ hpos k
        _ = N := hsum
    have hD1 : 1 ≤ D := by
      rcases Nat.eq_zero_or_pos D with rfl | hDpos
      · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
        omega
      · exact hDpos
    exact ⟨hD1, hDN⟩
  · rintro ⟨hD1, hDN⟩
    let k₀ : Fin D := ⟨0, hD1⟩
    refine ⟨fun k : Fin D ↦ 1 + if k = k₀ then N - D else 0, ?_⟩
    rw [mem_layerCompositions_iff]
    refine ⟨fun k ↦ Nat.le_add_right 1 _, ?_⟩
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    omega

/-- For $N \ge 1$, there are no admissible compositions of $N$ into $0$ layers. -/
theorem layerCompositions_eq_empty_of_zero_right {N : ℕ} (hN : 1 ≤ N) :
    layerCompositions N 0 = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty, layerCompositions_nonempty_iff hN]
  omega

/-- Whenever $N < D$, there are no admissible compositions of $N$ into $D$ positive layers. -/
theorem layerCompositions_eq_empty_of_lt {N D : ℕ} (h : N < D) :
    layerCompositions N D = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  rw [mem_layerCompositions_iff] at hn
  have hDN : D ≤ N := by
    calc
      D = ∑ _k : Fin D, 1 := by simp
      _ ≤ ∑ k : Fin D, n k := Finset.sum_le_sum fun k _ ↦ hn.1 k
      _ = N := hn.2
  omega

/-- At full span $D = N$, the unique admissible composition is the all-ones vector. -/
theorem layerCompositions_self {N : ℕ} :
    layerCompositions N N = {fun _ : Fin N ↦ 1} := by
  ext n
  rw [mem_layerCompositions_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hpos, hsum⟩
    have h1 : ∑ _k : Fin N, 1 = ∑ k : Fin N, n k := by simpa using hsum.symm
    have hle : ∀ k ∈ (Finset.univ : Finset (Fin N)), 1 ≤ n k := fun k _ ↦ hpos k
    funext k
    exact ((Finset.sum_eq_sum_iff_of_le hle).mp h1 k (Finset.mem_univ k)).symm
  · rintro rfl
    simp

/-- At span $D = 1$ with $N \ge 1$, the unique admissible composition places all $N$ elements in
the single layer. -/
theorem layerCompositions_one {N : ℕ} (hN : 1 ≤ N) :
    layerCompositions N 1 = {fun _ : Fin 1 ↦ N} := by
  ext n
  rw [mem_layerCompositions_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hsum⟩
    rw [Fin.sum_univ_one] at hsum
    funext k
    rw [Fin.eq_zero k]
    exact hsum
  · rintro rfl
    exact ⟨fun _ ↦ hN, by simp⟩

/-- Minimum relaxation energy
$\min \{E_{\mathrm{LB}}(n) : n \in \mathbb{N}_{\ge 1}^D,\ \sum_k n_k = N\}$ over a nonempty
admissible composition set. -/
noncomputable def BilinearLayerRelaxation.minRelaxationEnergy (R : BilinearLayerRelaxation)
    (N D : ℕ) (h : (layerCompositions N D).Nonempty) : ℝ :=
  (layerCompositions N D).inf' h fun n ↦ R.relaxationEnergy n

/-- Unfolding equation for `BilinearLayerRelaxation.minRelaxationEnergy`. -/
theorem BilinearLayerRelaxation.minRelaxationEnergy_def (R : BilinearLayerRelaxation)
    (N D : ℕ) (h : (layerCompositions N D).Nonempty) :
    R.minRelaxationEnergy N D h =
      (layerCompositions N D).inf' h fun n ↦ R.relaxationEnergy n := by
  rfl

/-- Every admissible composition in `layerCompositions N D` has relaxation energy at least
`minRelaxationEnergy`. -/
theorem BilinearLayerRelaxation.minRelaxationEnergy_le {R : BilinearLayerRelaxation} {N D : ℕ}
    (h : (layerCompositions N D).Nonempty) {n : Fin D → ℕ} (hn : n ∈ layerCompositions N D) :
    R.minRelaxationEnergy N D h ≤ R.relaxationEnergy n := by
  exact Finset.inf'_le _ hn

/-- Characterization of lower bounds on `BilinearLayerRelaxation.minRelaxationEnergy`. -/
theorem BilinearLayerRelaxation.le_minRelaxationEnergy_iff {R : BilinearLayerRelaxation}
    {N D : ℕ} (h : (layerCompositions N D).Nonempty) {b : ℝ} :
    b ≤ R.minRelaxationEnergy N D h ↔
      ∀ n ∈ layerCompositions N D, b ≤ R.relaxationEnergy n := by
  rw [minRelaxationEnergy_def, Finset.le_inf'_iff]

/-- Span exclusion predicate at configuration size $N$: span $D$ is excluded relative to
$V_{\mathrm{ref}}$ when $V_{\mathrm{ref}}(N) < E_{\mathrm{LB}}(n)$ for every admissible
composition $n \in \mathrm{layerCompositions}\, N\, D$. -/
def BilinearLayerRelaxation.IsExcludedSpan (R : BilinearLayerRelaxation) (Vref : ℕ → ℝ)
    (N D : ℕ) : Prop :=
  ∀ n ∈ layerCompositions N D, Vref N < R.relaxationEnergy n

/-- Unfolding equation for `BilinearLayerRelaxation.IsExcludedSpan`. -/
theorem BilinearLayerRelaxation.isExcludedSpan_def (R : BilinearLayerRelaxation) (Vref : ℕ → ℝ)
    (N D : ℕ) :
    R.IsExcludedSpan Vref N D = ∀ n ∈ layerCompositions N D, Vref N < R.relaxationEnergy n := by
  rfl

@[simp, grind =]
theorem BilinearLayerRelaxation.isExcludedSpan_iff {R : BilinearLayerRelaxation} {Vref : ℕ → ℝ}
    {N D : ℕ} :
    R.IsExcludedSpan Vref N D ↔ ∀ n ∈ layerCompositions N D, Vref N < R.relaxationEnergy n := by
  rfl

/-- On a nonempty admissible composition set, span $D$ is excluded at size $N$ if and only if
$V_{\mathrm{ref}}(N)$ lies strictly below `minRelaxationEnergy`. -/
theorem BilinearLayerRelaxation.isExcludedSpan_iff_lt_minRelaxationEnergy
    {R : BilinearLayerRelaxation} {Vref : ℕ → ℝ} {N D : ℕ}
    (h : (layerCompositions N D).Nonempty) :
    R.IsExcludedSpan Vref N D ↔ Vref N < R.minRelaxationEnergy N D h := by
  rw [isExcludedSpan_iff, minRelaxationEnergy_def, Finset.lt_inf'_iff]

/-- Span $D$ is not excluded at size $N$ if and only if there exists an admissible composition
$n \in \mathrm{layerCompositions}\, N\, D$ with $E_{\mathrm{LB}}(n) \le V_{\mathrm{ref}}(N)$. -/
theorem BilinearLayerRelaxation.not_isExcludedSpan_iff_exists {R : BilinearLayerRelaxation}
    {Vref : ℕ → ℝ} {N D : ℕ} :
    ¬ R.IsExcludedSpan Vref N D ↔
      ∃ n ∈ layerCompositions N D, R.relaxationEnergy n ≤ Vref N := by
  simp only [isExcludedSpan_iff, not_forall, not_lt, exists_prop]

/-- Relaxation span $\rho(N) = \max \{1 \le D \le N : D \text{ not excluded}\}$, equal to $0$
when every span in $\{1, \dots, N\}$ is excluded. -/
noncomputable def BilinearLayerRelaxation.relaxationSpan (R : BilinearLayerRelaxation)
    (Vref : ℕ → ℝ) (N : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun D ↦ ¬ R.IsExcludedSpan Vref N D) (Classical.decPred _)
    (Finset.Icc 1 N)).sup id

/-- Unfolding equation for `BilinearLayerRelaxation.relaxationSpan`. -/
theorem BilinearLayerRelaxation.relaxationSpan_def (R : BilinearLayerRelaxation) (Vref : ℕ → ℝ)
    (N : ℕ) :
    R.relaxationSpan Vref N =
      (@Finset.filter ℕ (fun D ↦ ¬ R.IsExcludedSpan Vref N D) (Classical.decPred _)
        (Finset.Icc 1 N)).sup id := by
  rfl

@[simp, grind =]
theorem BilinearLayerRelaxation.relaxationSpan_zero (R : BilinearLayerRelaxation)
    (Vref : ℕ → ℝ) :
    R.relaxationSpan Vref 0 = 0 := by
  classical
  simp [relaxationSpan]

/-- The relaxation span $\rho(N)$ never exceeds $N$. -/
theorem BilinearLayerRelaxation.relaxationSpan_le (R : BilinearLayerRelaxation) (Vref : ℕ → ℝ)
    (N : ℕ) :
    R.relaxationSpan Vref N ≤ N := by
  rw [relaxationSpan_def]
  refine Finset.sup_le fun D hD ↦ ?_
  exact (Finset.mem_Icc.mp
    ((@Finset.mem_filter ℕ (fun D ↦ ¬ R.IsExcludedSpan Vref N D) (Classical.decPred _)
      (Finset.Icc 1 N) D).mp hD).1).2

/-- Every non-excluded span $D \in \{1, \dots, N\}$ is bounded above by $\rho(N)$. -/
theorem BilinearLayerRelaxation.le_relaxationSpan_of_not_isExcludedSpan
    {R : BilinearLayerRelaxation} {Vref : ℕ → ℝ} {N D : ℕ} (hD1 : 1 ≤ D) (hDN : D ≤ N)
    (hNot : ¬ R.IsExcludedSpan Vref N D) :
    D ≤ R.relaxationSpan Vref N := by
  rw [relaxationSpan_def]
  refine Finset.le_sup (f := id) ?_
  exact (@Finset.mem_filter ℕ (fun D ↦ ¬ R.IsExcludedSpan Vref N D) (Classical.decPred _)
    (Finset.Icc 1 N) D).mpr ⟨Finset.mem_Icc.mpr ⟨hD1, hDN⟩, hNot⟩

/-- Whenever $\rho(N) \ge 1$, the span $\rho(N)$ itself is not excluded at size $N$. -/
theorem BilinearLayerRelaxation.not_isExcludedSpan_relaxationSpan
    {R : BilinearLayerRelaxation} {Vref : ℕ → ℝ} {N : ℕ}
    (hpos : 1 ≤ R.relaxationSpan Vref N) :
    ¬ R.IsExcludedSpan Vref N (R.relaxationSpan Vref N) := by
  let s := @Finset.filter ℕ (fun D ↦ ¬ R.IsExcludedSpan Vref N D) (Classical.decPred _)
    (Finset.Icc 1 N)
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hzero : R.relaxationSpan Vref N = 0 := by
      rw [relaxationSpan_def]
      change s.sup id = 0
      simp [hemp]
    omega
  obtain ⟨D, hDs, hsup⟩ := Finset.exists_mem_eq_sup s hs id
  have hEq : R.relaxationSpan Vref N = D := by
    rw [relaxationSpan_def]
    exact hsup
  rw [hEq]
  exact ((@Finset.mem_filter ℕ (fun D ↦ ¬ R.IsExcludedSpan Vref N D) (Classical.decPred _)
    (Finset.Icc 1 N) D).mp hDs).2

/-- Every span $D \in \{1, \dots, N\}$ strictly above $\rho(N)$ is excluded at size $N$. -/
theorem BilinearLayerRelaxation.isExcludedSpan_of_relaxationSpan_lt
    {R : BilinearLayerRelaxation} {Vref : ℕ → ℝ} {N D : ℕ} (hD1 : 1 ≤ D) (hDN : D ≤ N)
    (hlt : R.relaxationSpan Vref N < D) :
    R.IsExcludedSpan Vref N D := by
  by_contra hNot
  exact absurd (R.le_relaxationSpan_of_not_isExcludedSpan hD1 hDN hNot) (not_le_of_gt hlt)

/-- The relaxation span $\rho(N)$ vanishes if and only if every span $D \in \{1, \dots, N\}$ is
excluded. -/
theorem BilinearLayerRelaxation.relaxationSpan_eq_zero_iff {R : BilinearLayerRelaxation}
    {Vref : ℕ → ℝ} {N : ℕ} :
    R.relaxationSpan Vref N = 0 ↔
      ∀ D ∈ Finset.Icc 1 N, R.IsExcludedSpan Vref N D := by
  constructor
  · intro h0 D hD
    rcases Finset.mem_Icc.mp hD with ⟨hD1, hDN⟩
    exact R.isExcludedSpan_of_relaxationSpan_lt hD1 hDN (by omega)
  · intro hall
    rcases Nat.eq_zero_or_pos (R.relaxationSpan Vref N) with h0 | hpos
    · exact h0
    · exfalso
      have hle : R.relaxationSpan Vref N ≤ N := R.relaxationSpan_le Vref N
      exact R.not_isExcludedSpan_relaxationSpan hpos
        (hall _ (Finset.mem_Icc.mpr ⟨hpos, hle⟩))

/-- For $N \ge 1$, the relaxation span equals $N$ if and only if the full span $D = N$ is not
excluded. -/
theorem BilinearLayerRelaxation.relaxationSpan_eq_self_iff {R : BilinearLayerRelaxation}
    {Vref : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) :
    R.relaxationSpan Vref N = N ↔ ¬ R.IsExcludedSpan Vref N N := by
  constructor
  · intro hEq
    have hpos : 1 ≤ R.relaxationSpan Vref N := by omega
    have hNot := R.not_isExcludedSpan_relaxationSpan hpos
    rwa [hEq] at hNot
  · intro hNot
    exact le_antisymm (R.relaxationSpan_le Vref N)
      (R.le_relaxationSpan_of_not_isExcludedSpan hN le_rfl hNot)

/-! ### Reference Sequences and Soundness -/

/-- Reference energy sequence $V_{\mathrm{ref}}(N) = -u_N N$ associated with a per-unit-size
sequence $u : \mathbb{N} \to \mathbb{R}$. -/
def refFromSeq (u : ℕ → ℝ) (N : ℕ) : ℝ :=
  -u N * (N : ℝ)

/-- Unfolding equation for `refFromSeq`. -/
theorem refFromSeq_def (u : ℕ → ℝ) :
    refFromSeq u = fun N ↦ -u N * (N : ℝ) := by
  rfl

@[simp, grind =]
theorem refFromSeq_apply (u : ℕ → ℝ) (N : ℕ) :
    refFromSeq u N = -u N * (N : ℝ) := by
  rfl

/-- Uniform reference bound $\bar{u} := \sup_{N \ge 1} u_N$. -/
noncomputable def refSup (u : ℕ → ℝ) : ℝ :=
  sSup (u '' Set.Ici 1)

/-- Unfolding equation for `refSup`. -/
theorem refSup_def (u : ℕ → ℝ) :
    refSup u = sSup (u '' Set.Ici 1) := by
  rfl

/-- Every value $u_N$ with $N \ge 1$ is at most $\bar{u}$ when $(u_N)_{N \ge 1}$ is bounded
above. -/
theorem le_refSup {u : ℕ → ℝ} (hBdd : BddAbove (u '' Set.Ici 1)) {N : ℕ} (hN : 1 ≤ N) :
    u N ≤ refSup u :=
  le_csSup hBdd ⟨N, Set.mem_Ici.mpr hN, rfl⟩

/-- If $u_1 \ge 0$ and $(u_N)_{N \ge 1}$ is bounded above, then $\bar{u} \ge 0$. -/
theorem refSup_nonneg {u : ℕ → ℝ} (hu1 : 0 ≤ u 1) (hBdd : BddAbove (u '' Set.Ici 1)) :
    0 ≤ refSup u :=
  hu1.trans (le_refSup hBdd le_rfl)

/-- Any uniform upper bound on $(u_N)_{N \ge 1}$ bounds `refSup u` above. -/
theorem refSup_le {u : ℕ → ℝ} {B : ℝ} (hB : ∀ N : ℕ, 1 ≤ N → u N ≤ B) :
    refSup u ≤ B :=
  csSup_le ⟨u 1, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ fun _ ⟨N, hN, hEq⟩ ↦
    hEq ▸ hB N (Set.mem_Ici.mp hN)

/-- For a bounded-above sequence $u$ and $N \ge 1$, $-\bar{u}\, N \le V_{\mathrm{ref}}(N)$. -/
theorem neg_refSup_mul_le_refFromSeq {u : ℕ → ℝ} (hBdd : BddAbove (u '' Set.Ici 1)) {N : ℕ}
    (hN : 1 ≤ N) :
    -refSup u * (N : ℝ) ≤ refFromSeq u N := by
  rw [refFromSeq_apply]
  have hu : -refSup u ≤ -u N := neg_le_neg (le_refSup hBdd hN)
  exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg N)

/-- Soundness of a reference $V_{\mathrm{ref}} : \mathbb{N} \to \mathbb{R}$ on a configuration
space $X$: for every size $N \ge 1$, the size-$N$ fiber is nonempty and $V_{\mathrm{ref}}(N)$ is
at least every lower bound on $\{E(x) : |x| = N\}$ (equivalently,
$\inf_{|x| = N} E(x) \le V_{\mathrm{ref}}(N)$ whenever bounded below). -/
def IsSoundRefOn (X : Type u) [LayerSpace X] (Vref : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (∃ x : X, configSize x = N) ∧
      ∀ B : ℝ, (∀ x : X, configSize x = N → B ≤ LayerSpace.energy x) → B ≤ Vref N

/-- Unfolding equation for `IsSoundRefOn`. -/
theorem isSoundRefOn_def (X : Type u) [LayerSpace X] (Vref : ℕ → ℝ) :
    IsSoundRefOn X Vref =
      ∀ N : ℕ, 1 ≤ N →
        (∃ x : X, configSize x = N) ∧
          ∀ B : ℝ, (∀ x : X, configSize x = N → B ≤ LayerSpace.energy x) → B ≤ Vref N := by
  rfl

/-- Equivalence characterization of `IsSoundRefOn`. -/
theorem isSoundRefOn_iff {X : Type u} [LayerSpace X] {Vref : ℕ → ℝ} :
    IsSoundRefOn X Vref ↔
      ∀ N : ℕ, 1 ≤ N →
        (∃ x : X, configSize x = N) ∧
          ∀ B : ℝ, (∀ x : X, configSize x = N → B ≤ LayerSpace.energy x) → B ≤ Vref N := by
  rfl

/-- If every size $N \ge 1$ admits a feasible configuration $x$ with $E(x) \le V_{\mathrm{ref}}(N)$,
then $V_{\mathrm{ref}}$ is sound on $X$. -/
theorem isSoundRefOn_of_exists_energy_le {X : Type u} [LayerSpace X] {Vref : ℕ → ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → ∃ x : X, configSize x = N ∧ LayerSpace.energy x ≤ Vref N) :
    IsSoundRefOn X Vref := by
  intro N hN
  obtain ⟨x, hxN, hxE⟩ := h N hN
  exact ⟨⟨x, hxN⟩, fun B hB ↦ (hB x hxN).trans hxE⟩

/-! ### Low-Energy Witness Axioms -/

/-- Layer population profile of the chain-with-arm witness on $2n$ layers: population $n$ at the
central layer $c = n$ ($0$-indexed $n - 1$) and population $1$ at every other layer. -/
def chainArmPop (n : ℕ) : Fin (2 * n) → ℕ :=
  fun k ↦ if (k : ℕ) = n - 1 then n else 1

/-- Unfolding equation for `chainArmPop`. -/
theorem chainArmPop_def (n : ℕ) :
    chainArmPop n = fun k : Fin (2 * n) ↦ if (k : ℕ) = n - 1 then n else 1 := by
  rfl

/-- Pointwise evaluation of `chainArmPop`. -/
theorem chainArmPop_apply (n : ℕ) (k : Fin (2 * n)) :
    chainArmPop n k = if (k : ℕ) = n - 1 then n else 1 := by
  rfl

/-- For $n \ge 2$, every layer of `chainArmPop n` has population at least $1$. -/
theorem one_le_chainArmPop {n : ℕ} (hn : 2 ≤ n) (k : Fin (2 * n)) :
    1 ≤ chainArmPop n k := by
  dsimp [chainArmPop]
  split_ifs
  · exact le_trans (by decide : 1 ≤ 2) hn
  · exact le_rfl

/-- At the central layer $c = n - 1$ ($0$-indexed), `chainArmPop n` has population $n$. -/
theorem chainArmPop_center {n : ℕ} (hn : 2 ≤ n) :
    chainArmPop n ⟨n - 1, by omega⟩ = n := by
  simp [chainArmPop]

/-- Away from the central layer $n - 1$, `chainArmPop n` has population $1$. -/
theorem chainArmPop_ne_center {n : ℕ} {k : Fin (2 * n)} (hk : (k : ℕ) ≠ n - 1) :
    chainArmPop n k = 1 := by
  simp [chainArmPop, hk]

/-- For $n \ge 2$, the total size of `chainArmPop n` across all $2n$ layers is $3n - 1$. -/
theorem sum_chainArmPop {n : ℕ} (hn : 2 ≤ n) :
    ∑ k : Fin (2 * n), chainArmPop n k = 3 * n - 1 := by
  let c : Fin (2 * n) := ⟨n - 1, by omega⟩
  have hsplit : ∀ k : Fin (2 * n), chainArmPop n k = 1 + if k = c then n - 1 else 0 := by
    intro k
    dsimp [chainArmPop]
    by_cases hkc : k = c
    · subst hkc
      simp only [c, ↓reduceIte]
      omega
    · have hkval : (k : ℕ) ≠ n - 1 := fun hval ↦ hkc (Fin.ext hval)
      simp [hkc, hkval]
  calc
    ∑ k : Fin (2 * n), chainArmPop n k =
        ∑ k : Fin (2 * n), (1 + if k = c then n - 1 else 0) :=
      Finset.sum_congr rfl fun k _ ↦ hsplit k
    _ = (∑ _k : Fin (2 * n), 1) + ∑ k : Fin (2 * n), (if k = c then n - 1 else 0) :=
      Finset.sum_add_distrib
    _ = 2 * n + (n - 1) := by
      simp [Finset.sum_ite_eq']
    _ = 3 * n - 1 := by omega

/-- For $n \ge 2$, `chainArmPop n` belongs to `layerCompositions (3 * n - 1) (2 * n)`. -/
theorem chainArmPop_mem_layerCompositions {n : ℕ} (hn : 2 ≤ n) :
    chainArmPop n ∈ layerCompositions (3 * n - 1) (2 * n) :=
  mem_layerCompositions_iff.mpr ⟨one_le_chainArmPop hn, sum_chainArmPop hn⟩

/-- Witness axiom `(W1)`: existence of a two-layer singleton configuration with profile $(1, 1)$
and energy at most $-1$. -/
class HasPairWitness (X : Type u) [LayerSpace X] : Prop where
  /-- Existence of a configuration with span $2$, singleton layers, and energy at most $-1$. -/
  exists_pair_witness :
    ∃ x : X, ∃ h : LayerSpace.span x = 2,
      (∀ k : Fin 2, LayerSpace.layerPop x (k.cast h.symm) = 1) ∧ LayerSpace.energy x ≤ -1

/-- Witness axiom `(W2)`: for every $n \ge 2$, existence of a configuration on $2n$ layers with
layer populations `chainArmPop n` and energy at most $-(3n - 2)$. -/
class HasChainArmWitness (X : Type u) [LayerSpace X] : Prop where
  /-- Existence of a $2n$-layer chain-with-arm configuration with energy at most $-(3n - 2)$. -/
  exists_chain_arm_witness :
    ∀ n : ℕ, 2 ≤ n →
      ∃ x : X, ∃ h : LayerSpace.span x = 2 * n,
        (∀ k : Fin (2 * n), LayerSpace.layerPop x (k.cast h.symm) = chainArmPop n k) ∧
          LayerSpace.energy x ≤ -(3 * (n : ℝ) - 2)

/-! ### Kernel Coupling Sums and Ceiling Rate Constants -/

/-- Total inter-layer coupling $B_m = \sum_{d=1}^{m-1} (m - d)\, \kappa(d)$ on an $m$-layer
all-ones profile. -/
def BilinearLayerRelaxation.allOnesCoupling (R : BilinearLayerRelaxation) (m : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico 1 m, ((m - d : ℕ) : ℝ) * R.kernel d

/-- Unfolding equation for `BilinearLayerRelaxation.allOnesCoupling`. -/
theorem BilinearLayerRelaxation.allOnesCoupling_def (R : BilinearLayerRelaxation) (m : ℕ) :
    R.allOnesCoupling m = ∑ d ∈ Finset.Ico 1 m, ((m - d : ℕ) : ℝ) * R.kernel d := by
  rfl

@[simp, grind =]
theorem BilinearLayerRelaxation.allOnesCoupling_zero (R : BilinearLayerRelaxation) :
    R.allOnesCoupling 0 = 0 := by
  simp [allOnesCoupling]

@[simp, grind =]
theorem BilinearLayerRelaxation.allOnesCoupling_one (R : BilinearLayerRelaxation) :
    R.allOnesCoupling 1 = 0 := by
  simp [allOnesCoupling]

/-- On $m = 2$ layers, the all-ones coupling sum equals $\kappa(1)$. -/
theorem BilinearLayerRelaxation.allOnesCoupling_two (R : BilinearLayerRelaxation) :
    R.allOnesCoupling 2 = R.kernel 1 := by
  have hIco : Finset.Ico 1 2 = {1} := by decide
  simp [allOnesCoupling, hIco]

/-- On $m = 3$ layers, the all-ones coupling sum equals $2\kappa(1) + \kappa(2)$. -/
theorem BilinearLayerRelaxation.allOnesCoupling_three (R : BilinearLayerRelaxation) :
    R.allOnesCoupling 3 = 2 * R.kernel 1 + R.kernel 2 := by
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  rw [allOnesCoupling_def, hIco, Finset.sum_pair (by decide)]
  norm_num

/-- Because $\kappa(d) \ge 0$ for all $d \ge 1$, the all-ones coupling sum $B_m$ is nonnegative. -/
theorem BilinearLayerRelaxation.allOnesCoupling_nonneg (R : BilinearLayerRelaxation) (m : ℕ) :
    0 ≤ R.allOnesCoupling m := by
  rw [allOnesCoupling_def]
  refine Finset.sum_nonneg fun d hd ↦ ?_
  exact mul_nonneg (Nat.cast_nonneg _) (R.kernel_nonneg d (Finset.mem_Ico.mp hd).1)

private lemma sum_Ioi_sub_eq_sum_Ico_mul (f : ℕ → ℝ) :
    ∀ m : ℕ,
      (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, f ((j : ℕ) - (i : ℕ))) =
        ∑ d ∈ Finset.Ico 1 m, ((m - d : ℕ) : ℝ) * f d
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]
    have hLast : Finset.Ioi (Fin.last m) = ∅ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
      exact Fin.le_last j
    have hStep : ∀ i : Fin m,
        (∑ j ∈ Finset.Ioi i.castSucc, f ((j : ℕ) - (i.castSucc : ℕ))) =
          (∑ j ∈ Finset.Ioi i, f ((j : ℕ) - (i : ℕ))) + f (m - (i : ℕ)) := by
      intro i
      have hSet : Finset.Ioi i.castSucc =
          insert (Fin.last m) ((Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp [Fin.castSucc_lt_last]
        · intro j₀
          simp [Fin.castSucc_ne_last]
      have hNotMem :
          Fin.last m ∉ (Finset.Ioi i).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
        simp [Fin.castSucc_ne_last]
      rw [hSet, Finset.sum_insert hNotMem, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Fin.val_last, Fin.val_castSucc]
      ring
    simp only [hLast, Finset.sum_empty, add_zero, hStep, Finset.sum_add_distrib,
      sum_Ioi_sub_eq_sum_Ico_mul f m]
    have hRev : (∑ i : Fin m, f (m - (i : ℕ))) = ∑ d ∈ Finset.Ico 1 (m + 1), f d := by
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ m - (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_Ico]
        have hi : (i : ℕ) < m := i.isLt
        omega
      · intro i₁ _ i₂ _ heq
        ext
        have h₁ : (i₁ : ℕ) < m := i₁.isLt
        have h₂ : (i₂ : ℕ) < m := i₂.isLt
        omega
      · intro d hd
        rcases Finset.mem_Ico.mp hd with ⟨hd1, hdm⟩
        exact ⟨⟨m - d, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _
        rfl
    rw [hRev]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hIns : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
        ext d
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIns, Finset.sum_insert Finset.right_notMem_Ico,
        Finset.sum_insert Finset.right_notMem_Ico]
      have hTail :
          (∑ d ∈ Finset.Ico 1 m, ((m - d : ℕ) : ℝ) * f d) + ∑ d ∈ Finset.Ico 1 m, f d =
            ∑ d ∈ Finset.Ico 1 m, ((m + 1 - d : ℕ) : ℝ) * f d := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hdlt : d < m := (Finset.mem_Ico.mp hd).2
        have hsub : m + 1 - d = (m - d) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]
        ring
      have hm1 : m + 1 - m = 1 := by omega
      rw [hm1, Nat.cast_one, one_mul]
      linarith [hTail]

/-- Identity equating the upper-triangular pairwise distance sum
$\sum_{0 \le i < j < m} \kappa(j - i)$ to `allOnesCoupling`. -/
theorem BilinearLayerRelaxation.sum_Ioi_kernel_sub_eq_allOnesCoupling
    (R : BilinearLayerRelaxation) (m : ℕ) :
    (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, R.kernel ((j : ℕ) - (i : ℕ))) = R.allOnesCoupling m :=
  sum_Ioi_sub_eq_sum_Ico_mul R.kernel m

/-- On the $m$-layer all-ones composition, $E_{\mathrm{LB}}(1, \dots, 1) = m \gamma - B_m$. -/
theorem BilinearLayerRelaxation.relaxationEnergy_allOnes (R : BilinearLayerRelaxation) (m : ℕ) :
    R.relaxationEnergy (fun _ : Fin m ↦ 1) = (m : ℝ) * R.singletonCost - R.allOnesCoupling m := by
  rw [relaxationEnergy_def, ← sum_Ioi_kernel_sub_eq_allOnesCoupling]
  simp [singletonCost_def]

/-- Arm-to-chain coupling potential
$\Phi_m(c) = \sum_{j \in \{1, \dots, m\} \setminus \{c\}} \kappa(|c - j|)$. -/
def BilinearLayerRelaxation.armPotential (R : BilinearLayerRelaxation) (m c : ℕ) : ℝ :=
  ∑ j ∈ (Finset.Icc 1 m).erase c, R.kernel (Int.natAbs ((c : ℤ) - (j : ℤ)))

/-- Unfolding equation for `BilinearLayerRelaxation.armPotential`. -/
theorem BilinearLayerRelaxation.armPotential_def (R : BilinearLayerRelaxation) (m c : ℕ) :
    R.armPotential m c =
      ∑ j ∈ (Finset.Icc 1 m).erase c, R.kernel (Int.natAbs ((c : ℤ) - (j : ℤ))) := by
  rfl

/-- Position-independent upper envelope $\overline{\Phi}_m = 2 \sum_{d=1}^{m-1} \kappa(d)$ for the
arm potential. -/
def BilinearLayerRelaxation.upperArmPotential (R : BilinearLayerRelaxation) (m : ℕ) : ℝ :=
  2 * ∑ d ∈ Finset.Ico 1 m, R.kernel d

/-- Unfolding equation for `BilinearLayerRelaxation.upperArmPotential`. -/
theorem BilinearLayerRelaxation.upperArmPotential_def (R : BilinearLayerRelaxation) (m : ℕ) :
    R.upperArmPotential m = 2 * ∑ d ∈ Finset.Ico 1 m, R.kernel d := by
  rfl

/-- Nonnegativity of the upper arm potential $\overline{\Phi}_m \ge 0$. -/
theorem BilinearLayerRelaxation.upperArmPotential_nonneg (R : BilinearLayerRelaxation) (m : ℕ) :
    0 ≤ R.upperArmPotential m := by
  rw [upperArmPotential_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun d hd ↦ ?_)
  exact R.kernel_nonneg d (Finset.mem_Ico.mp hd).1

/-- For every layer index $1 \le c \le m$, $\Phi_m(c) \le \overline{\Phi}_m$. -/
theorem BilinearLayerRelaxation.armPotential_le_upperArmPotential {m c : ℕ}
    (R : BilinearLayerRelaxation) (hc1 : 1 ≤ c) (hcm : c ≤ m) :
    R.armPotential m c ≤ R.upperArmPotential m := by
  have hPart : (Finset.Icc 1 m).erase c = Finset.Ico 1 c ∪ Finset.Ioc c m := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨hne, h1, hm⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hgt, hm⟩
    · rintro (⟨h1, hlt⟩ | ⟨hgt, hm⟩)
      · exact ⟨ne_of_lt hlt, h1, hlt.le.trans hcm⟩
      · exact ⟨ne_of_gt hgt, hc1.trans hgt.le, hm⟩
  have hDisj : Disjoint (Finset.Ico 1 c) (Finset.Ioc c m) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_Ico.mp hj1).2
    have h2 := (Finset.mem_Ioc.mp hj2).1
    omega
  rw [armPotential_def, hPart, Finset.sum_union hDisj, upperArmPotential_def, two_mul]
  refine add_le_add ?_ ?_
  · have hLeftEq :
        (∑ j ∈ Finset.Ico 1 c, R.kernel (Int.natAbs ((c : ℤ) - (j : ℤ)))) =
          ∑ d ∈ (Finset.Ico 1 c).image (fun j ↦ c - j), R.kernel d := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < c := (Finset.mem_Ico.mp hj).2
        have hnat : Int.natAbs ((c : ℤ) - (j : ℤ)) = c - j := by omega
        rw [hnat]
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp at heq
        have h₁ : j₁ < c := (Finset.mem_Ico.mp hj₁).2
        have h₂ : j₂ < c := (Finset.mem_Ico.mp hj₂).2
        omega
    rw [hLeftEq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d hd _ ↦
      R.kernel_nonneg d (Finset.mem_Ico.mp hd).1
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjc⟩
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · have hRightEq :
        (∑ j ∈ Finset.Ioc c m, R.kernel (Int.natAbs ((c : ℤ) - (j : ℤ)))) =
          ∑ d ∈ (Finset.Ioc c m).image (fun j ↦ j - c), R.kernel d := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjgt : c < j := (Finset.mem_Ioc.mp hj).1
        have hnat : Int.natAbs ((c : ℤ) - (j : ℤ)) = j - c := by omega
        rw [hnat]
      · intro j₁ hj₁ j₂ hj₂ heq
        dsimp at heq
        have h₁ : c < j₁ := (Finset.mem_Ioc.mp hj₁).1
        have h₂ : c < j₂ := (Finset.mem_Ioc.mp hj₂).1
        omega
    rw [hRightEq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d hd _ ↦
      R.kernel_nonneg d (Finset.mem_Ico.mp hd).1
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
    rcases Finset.mem_Ioc.mp hj with ⟨hjc, hjm⟩
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

private lemma sum_layerCost_chainArmPop (R : BilinearLayerRelaxation) {n : ℕ} (hn : 2 ≤ n) :
    (∑ k : Fin (2 * n), R.layerCost (chainArmPop n k)) =
      (2 * (n : ℝ) - 1) * R.singletonCost + R.layerCost n := by
  let c₀ : Fin (2 * n) := ⟨n - 1, by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
  have hc₀ : R.layerCost (chainArmPop n c₀) = R.layerCost n := by
    simp [c₀, chainArmPop]
  have hRest : (∑ k ∈ Finset.univ.erase c₀, R.layerCost (chainArmPop n k)) =
      ∑ _k ∈ Finset.univ.erase c₀, R.singletonCost := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : (k : ℕ) ≠ n - 1 := fun hv ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hv)
    rw [chainArmPop_ne_center hne, R.singletonCost_def]
  rw [hc₀, hRest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast]
  ring

private lemma sum_Ioi_chainArmPop_eq (R : BilinearLayerRelaxation) {n : ℕ} (hn : 2 ≤ n) :
    (∑ i : Fin (2 * n), ∑ j ∈ Finset.Ioi i,
        R.kernel ((j : ℕ) - (i : ℕ)) * (chainArmPop n i : ℝ) * (chainArmPop n j : ℝ)) =
      R.allOnesCoupling (2 * n) + ((n : ℝ) - 1) * R.armPotential (2 * n) n := by
  let c₀ : Fin (2 * n) := ⟨n - 1, by omega⟩
  have hPoint : ∀ (i : Fin (2 * n)), ∀ j ∈ Finset.Ioi i,
      R.kernel ((j : ℕ) - (i : ℕ)) * (chainArmPop n i : ℝ) * (chainArmPop n j : ℝ) =
        R.kernel ((j : ℕ) - (i : ℕ)) +
          ((if i = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0) +
            (if j = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0)) := by
    intro i j hij
    have hlt : i < j := Finset.mem_Ioi.mp hij
    by_cases hi : i = c₀
    · have hj : j ≠ c₀ := by
        intro hjc
        rw [hi, hjc] at hlt
        exact lt_irrefl _ hlt
      subst hi
      have hci : chainArmPop n c₀ = n := by simp [c₀, chainArmPop]
      have hcj : chainArmPop n j = 1 := chainArmPop_ne_center fun hv ↦ hj (Fin.ext hv)
      simp only [hci, hcj, Nat.cast_one, mul_one, ↓reduceIte, hj, add_zero]
      ring
    · have hci : chainArmPop n i = 1 := chainArmPop_ne_center fun hv ↦ hi (Fin.ext hv)
      by_cases hj : j = c₀
      · subst hj
        have hcj : chainArmPop n c₀ = n := by simp [c₀, chainArmPop]
        simp only [hci, hcj, Nat.cast_one, mul_one, hi, ↓reduceIte, zero_add]
        ring
      · have hcj : chainArmPop n j = 1 := chainArmPop_ne_center fun hv ↦ hj (Fin.ext hv)
        simp [hci, hcj, hi, hj]
  have hSplit :
      (∑ i : Fin (2 * n), ∑ j ∈ Finset.Ioi i,
          R.kernel ((j : ℕ) - (i : ℕ)) * (chainArmPop n i : ℝ) * (chainArmPop n j : ℝ)) =
        (∑ i : Fin (2 * n), ∑ j ∈ Finset.Ioi i, R.kernel ((j : ℕ) - (i : ℕ))) +
          ((∑ i : Fin (2 * n), ∑ j ∈ Finset.Ioi i,
              if i = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0) +
            ∑ i : Fin (2 * n), ∑ j ∈ Finset.Ioi i,
              if j = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0) := by
    trans ∑ i : Fin (2 * n),
      ((∑ j ∈ Finset.Ioi i, R.kernel ((j : ℕ) - (i : ℕ))) +
        ((∑ j ∈ Finset.Ioi i,
            if i = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0) +
          ∑ j ∈ Finset.Ioi i,
            if j = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (hPoint i)
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hSplit, R.sum_Ioi_kernel_sub_eq_allOnesCoupling]
  have hUpper :
      (∑ i : Fin (2 * n), ∑ j ∈ Finset.Ioi i,
          if i = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0) =
        ((n : ℝ) - 1) *
          ∑ d ∈ Finset.Ioc n (2 * n), R.kernel (Int.natAbs ((n : ℤ) - (d : ℤ))) := by
    have hCollapse :
        (∑ i : Fin (2 * n), ∑ j ∈ Finset.Ioi i,
            if i = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0) =
          ∑ j ∈ Finset.Ioi c₀, R.kernel ((j : ℕ) - (c₀ : ℕ)) * ((n : ℝ) - 1) := by
      trans ∑ i : Fin (2 * n),
          if i = c₀ then
            ∑ j ∈ Finset.Ioi c₀, R.kernel ((j : ℕ) - (c₀ : ℕ)) * ((n : ℝ) - 1)
          else 0
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = c₀
        · subst hi; simp
        · simp [hi]
      · simp [Finset.sum_ite_eq']
    rw [hCollapse, ← Finset.sum_mul, mul_comm]
    congr 1
    refine Finset.sum_bij (fun (j : Fin (2 * n)) _ ↦ (j : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : n - 1 < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
      have hlt2 : (j : ℕ) < 2 * n := j.isLt
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ heq
      ext; omega
    · intro d hd
      rcases Finset.mem_Ioc.mp hd with ⟨hd1, hd2⟩
      refine ⟨⟨d - 1, by omega⟩, ?_, by dsimp; omega⟩
      rw [Finset.mem_Ioi, Fin.lt_def]
      dsimp [c₀]; omega
    · intro j hj
      have hlt : n - 1 < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
      have hnat : (j : ℕ) - (c₀ : ℕ) = Int.natAbs ((n : ℤ) - (((j : ℕ) + 1 : ℕ) : ℤ)) := by
        dsimp [c₀]; omega
      rw [hnat]
  have hLower :
      (∑ i : Fin (2 * n), ∑ j ∈ Finset.Ioi i,
          if j = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0) =
        ((n : ℝ) - 1) *
          ∑ d ∈ Finset.Ico 1 n, R.kernel (Int.natAbs ((n : ℤ) - (d : ℤ))) := by
    have hCollapse :
        (∑ i : Fin (2 * n), ∑ j ∈ Finset.Ioi i,
            if j = c₀ then R.kernel ((j : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0) =
          ∑ i ∈ Finset.Iio c₀, R.kernel ((c₀ : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) := by
      trans ∑ i : Fin (2 * n),
          if i < c₀ then R.kernel ((c₀ : ℕ) - (i : ℕ)) * ((n : ℝ) - 1) else 0
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_ite_eq']
        simp [Finset.mem_Ioi]
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext i; simp [Finset.mem_Iio]
    rw [hCollapse, ← Finset.sum_mul, mul_comm]
    congr 1
    refine Finset.sum_bij (fun (i : Fin (2 * n)) _ ↦ (i : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro i hi
      have hlt : (i : ℕ) < n - 1 := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ heq
      ext; omega
    · intro d hd
      rcases Finset.mem_Ico.mp hd with ⟨hd1, hd2⟩
      refine ⟨⟨d - 1, by omega⟩, ?_, by dsimp; omega⟩
      rw [Finset.mem_Iio, Fin.lt_def]
      dsimp [c₀]; omega
    · intro i hi
      have hlt : (i : ℕ) < n - 1 := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
      have hnat : (c₀ : ℕ) - (i : ℕ) = Int.natAbs ((n : ℤ) - (((i : ℕ) + 1 : ℕ) : ℤ)) := by
        dsimp [c₀]; omega
      rw [hnat]
  have hPart : (Finset.Icc 1 (2 * n)).erase n = Finset.Ico 1 n ∪ Finset.Ioc n (2 * n) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hDisj : Disjoint (Finset.Ico 1 n) (Finset.Ioc n (2 * n)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := (Finset.mem_Ico.mp hd1).2
    have h2 := (Finset.mem_Ioc.mp hd2).1
    omega
  rw [hUpper, hLower, R.armPotential_def, hPart, Finset.sum_union hDisj]
  ring

/-- Relaxation energy of the chain-with-arm witness profile `chainArmPop n` ($n \ge 2$):
$E_{\mathrm{LB}}(n_{\mathrm{arm}}) = (2n - 1)\gamma + g(n) - B_{2n} - (n - 1)\Phi_{2n}(n)$. -/
theorem BilinearLayerRelaxation.relaxationEnergy_chainArmPop (R : BilinearLayerRelaxation)
    {n : ℕ} (hn : 2 ≤ n) :
    R.relaxationEnergy (chainArmPop n) =
      (2 * (n : ℝ) - 1) * R.singletonCost + R.layerCost n -
        R.allOnesCoupling (2 * n) - ((n : ℝ) - 1) * R.armPotential (2 * n) n := by
  rw [relaxationEnergy_def, sum_layerCost_chainArmPop R hn, sum_Ioi_chainArmPop_eq R hn]
  ring

/-- Nearest-neighbour lower-bound constant $\kappa_0 := 1 + 2\gamma$. -/
def BilinearLayerRelaxation.nearestBound (R : BilinearLayerRelaxation) : ℝ :=
  1 + 2 * R.singletonCost

/-- Unfolding equation for `BilinearLayerRelaxation.nearestBound`. -/
theorem BilinearLayerRelaxation.nearestBound_def (R : BilinearLayerRelaxation) :
    R.nearestBound = 1 + 2 * R.singletonCost := by
  rfl

/-- Above the singleton-cost threshold $\gamma > -1/2$, `nearestBound` is strictly positive. -/
theorem BilinearLayerRelaxation.nearestBound_pos {R : BilinearLayerRelaxation}
    (hγ : -(1 / 2 : ℝ) < R.singletonCost) :
    0 < R.nearestBound := by
  rw [nearestBound_def]
  linarith

/-- For a normalized relaxation ($\gamma = 0$), $\kappa_0 = 1$. -/
theorem BilinearLayerRelaxation.nearestBound_of_isNormalized {R : BilinearLayerRelaxation}
    (hR : R.IsNormalized) :
    R.nearestBound = 1 := by
  rw [nearestBound_def, isNormalized_iff.mp hR]
  ring

/-- Per-unit-size kernel-mass and singleton-cost budget $w := \bar{u} + \max(\gamma, 0)$. -/
noncomputable def BilinearLayerRelaxation.ceilingBudget (R : BilinearLayerRelaxation)
    (u : ℕ → ℝ) : ℝ :=
  refSup u + max R.singletonCost 0

/-- Unfolding equation for `BilinearLayerRelaxation.ceilingBudget`. -/
theorem BilinearLayerRelaxation.ceilingBudget_def (R : BilinearLayerRelaxation) (u : ℕ → ℝ) :
    R.ceilingBudget u = refSup u + max R.singletonCost 0 := by
  rfl

/-- When $u_1 \ge 0$ and $(u_N)_{N \ge 1}$ is bounded above, the budget $w$ is nonnegative. -/
theorem BilinearLayerRelaxation.ceilingBudget_nonneg {R : BilinearLayerRelaxation} {u : ℕ → ℝ}
    (hu1 : 0 ≤ u 1) (hBdd : BddAbove (u '' Set.Ici 1)) :
    0 ≤ R.ceilingBudget u :=
  add_nonneg (refSup_nonneg hu1 hBdd) (le_max_right _ _)

/-- For a normalized relaxation ($\gamma = 0$), $w = \bar{u}$. -/
theorem BilinearLayerRelaxation.ceilingBudget_of_isNormalized {R : BilinearLayerRelaxation}
    (hR : R.IsNormalized) (u : ℕ → ℝ) :
    R.ceilingBudget u = refSup u := by
  rw [ceilingBudget_def, isNormalized_iff.mp hR, max_self, add_zero]

/-- For every $N \ge 1$ under a bounded-above reference sequence, $u_N + \gamma \le w$. -/
theorem BilinearLayerRelaxation.add_singletonCost_le_ceilingBudget {R : BilinearLayerRelaxation}
    {u : ℕ → ℝ} (hBdd : BddAbove (u '' Set.Ici 1)) {N : ℕ} (hN : 1 ≤ N) :
    u N + R.singletonCost ≤ R.ceilingBudget u :=
  add_le_add (le_refSup hBdd hN) (le_max_left _ _)

/-- Square-root deficit rate constant $v := w / \kappa_0$. -/
noncomputable def BilinearLayerRelaxation.ceilingRate (R : BilinearLayerRelaxation)
    (u : ℕ → ℝ) : ℝ :=
  R.ceilingBudget u / R.nearestBound

/-- Unfolding equation for `BilinearLayerRelaxation.ceilingRate`. -/
theorem BilinearLayerRelaxation.ceilingRate_def (R : BilinearLayerRelaxation) (u : ℕ → ℝ) :
    R.ceilingRate u = R.ceilingBudget u / R.nearestBound := by
  rfl

/-- Above the threshold $\gamma > -1/2$, with $u_1 \ge 0$ and bounded-above $(u_N)_{N \ge 1}$,
the rate constant $v$ is nonnegative. -/
theorem BilinearLayerRelaxation.ceilingRate_nonneg {R : BilinearLayerRelaxation} {u : ℕ → ℝ}
    (hγ : -(1 / 2 : ℝ) < R.singletonCost) (hu1 : 0 ≤ u 1) (hBdd : BddAbove (u '' Set.Ici 1)) :
    0 ≤ R.ceilingRate u :=
  div_nonneg (R.ceilingBudget_nonneg hu1 hBdd) (R.nearestBound_pos hγ).le

/-- For a normalized relaxation ($\gamma = 0$), $v = \bar{u}$. -/
theorem BilinearLayerRelaxation.ceilingRate_of_isNormalized {R : BilinearLayerRelaxation}
    (hR : R.IsNormalized) (u : ℕ → ℝ) :
    R.ceilingRate u = refSup u := by
  rw [ceilingRate_def, R.ceilingBudget_of_isNormalized hR, R.nearestBound_of_isNormalized hR,
    div_one]

/-- Above the threshold $\gamma > -1/2$, $\kappa_0 v = w$. -/
theorem BilinearLayerRelaxation.nearestBound_mul_ceilingRate {R : BilinearLayerRelaxation}
    (hγ : -(1 / 2 : ℝ) < R.singletonCost) (u : ℕ → ℝ) :
    R.nearestBound * R.ceilingRate u = R.ceilingBudget u :=
  mul_div_cancel₀ _ (ne_of_gt (R.nearestBound_pos hγ))

end Papers.arxiv_2607_12134
