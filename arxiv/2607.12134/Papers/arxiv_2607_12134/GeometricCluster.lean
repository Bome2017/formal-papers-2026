module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guillaume Lecomte, "The Certification Limits of KS-Type Layer Relaxations: A Square-Root Ceiling
and Its Breakdown", arXiv:2607.12134 (v1), https://arxiv.org/abs/2607.12134. Original paper
copyright (c) 2026 Guillaume Lecomte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_12134/README.md. -/

public import PaperLib.Analysis.PotentialTheory.PairPotential.Basic
public import Papers.arxiv_2607_12134.Defs

/-!
# Oriented Euclidean Cluster Layer Configurations and Pair-Potential Witnesses

This module constructs the three-dimensional oriented fully-spanning cluster configuration space
on `EuclideanSpace ℝ (Fin 3)` cut into unit slabs $L_k = \{p \in \mathbb{R}^3 : k - 1 \le p_0 < k\}$
along the $x$-axis, equips it with its canonical `Papers.arxiv_2607_12134.LayerSpace` instance for
an
arbitrary radial pair potential $V : \mathbb{R} \to \mathbb{R}$, establishes the witness axioms
`HasPairWitness` and `HasChainArmWitness` for unit-normalized attractive-tail pair potentials
(including Lennard--Jones, Morse, and Mie), analyzes the three-atom Lennard--Jones chain witness
$X_3$, and proves lower-bound validity of the conservative Lennard--Jones bilinear layer
relaxation for all singleton costs $\gamma \le 0$.

## Main declarations

- `Papers.arxiv_2607_12134.unitLayer`, `Papers.arxiv_2607_12134.sub_lt_dist_of_mem_unitLayer`:
half-open unit slabs
  $L_k = \{p \in \mathbb{R}^3 : k - 1 \le p_0 < k\}$ partitioning $\mathbb{R}^3$ and strict
  inter-slab Euclidean distance lower bounds.
- `Papers.arxiv_2607_12134.xExtent`, `Papers.arxiv_2607_12134.xExtent_le_diam`,
  `Papers.arxiv_2607_12134.diam_eq_xExtent_of_forall_dist_le`: $x$-coordinate extent of finite
  point sets in
  $\mathbb{R}^3$ and axial diameter characterization.
- `Papers.arxiv_2607_12134.ClusterConfig`,
`Papers.arxiv_2607_12134.instLayerSpaceClusterConfig`,
  `Papers.arxiv_2607_12134.ClusterConfig.span_sub_two_lt_diam_and_diam_lt_span`,
  `Papers.arxiv_2607_12134.LennardJonesCluster`: oriented fully-spanning 3D cluster
  configurations, canonical
  `LayerSpace` structure, and the span-diameter relation $D - 2 < \mathrm{diam}\, X < D$.
- `Papers.arxiv_2607_12134.hasPairWitness_clusterConfig`,
`Papers.arxiv_2607_12134.hasChainArmWitness_clusterConfig`,
  `Papers.arxiv_2607_12134.instHasPairWitnessLennardJonesCluster`,
  `Papers.arxiv_2607_12134.instHasChainArmWitnessLennardJonesCluster`,
  `Papers.arxiv_2607_12134.hasPairWitness_morse`,
  `Papers.arxiv_2607_12134.hasChainArmWitness_morse`,
  `Papers.arxiv_2607_12134.hasPairWitness_mie`,
  `Papers.arxiv_2607_12134.hasChainArmWitness_mie`: verification of `(W1)`
  and `(W2)` on `ClusterConfig V` and specializations to Lennard--Jones, Morse, and Mie potentials.
- `Papers.arxiv_2607_12134.threeAtomChain`, `Papers.arxiv_2607_12134.energy_threeAtomChain`,
  `Papers.arxiv_2607_12134.two_mul_kernel_one_add_kernel_two_ge`: the three-atom axial chain $X_3$
  with exact
  Lennard--Jones energy $-8319 / 4096$ and the resulting $2\kappa(1) + \kappa(2)$ lower bound.
- `Papers.arxiv_2607_12134.conservativeLJRelaxation`,
  `Papers.arxiv_2607_12134.isLowerBoundOn_conservativeLJRelaxation`: the conservative
  Lennard--Jones
  separable bilinear layer relaxation with singleton cost $\gamma \le 0$ and nearest-layer kernel
  $\kappa(1) = 1$.

## Source correspondence

- , : oriented 3D unit-layer geometry, fully spanning
  cluster configurations, and span-diameter bounds (`unitLayer`, `xExtent`, `ClusterConfig`,
  `instLayerSpaceClusterConfig`, `ClusterConfig.span_sub_two_lt_diam_and_diam_lt_span`,
  `LennardJonesCluster`).
- , , : adjacent-pair and
  chain-with-arm witnesses for Lennard--Jones, general attractive-tail pair potentials, Morse, and
  Mie (`hasPairWitness_clusterConfig`, `hasChainArmWitness_clusterConfig`,
  `instHasPairWitnessLennardJonesCluster`, `instHasChainArmWitnessLennardJonesCluster`,
  `hasPairWitness_morse`, `hasChainArmWitness_morse`, `hasPairWitness_mie`,
  `hasChainArmWitness_mie`).
- : conservative Lennard--Jones layer relaxation saturating $\kappa(1) = 1$ at
  $\gamma = 0$ (`conservativeLJRelaxation`, `singletonCost_conservativeLJRelaxation`,
  `isNormalized_conservativeLJRelaxation_zero`, `kernel_one_conservativeLJRelaxation`,
  `isLowerBoundOn_conservativeLJRelaxation`).
- : three-atom chain $X_3$ and the kernel sum inequality
  $2\kappa(1) + \kappa(2) \ge 3\gamma + 8319/4096$ (`threeAtomChain`, `span_threeAtomChain`,
  `layerPop_threeAtomChain`, `energy_threeAtomChain`, `two_mul_kernel_one_add_kernel_two_ge`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12134

open PotentialTheory
open scoped BigOperators

/-! ### 1. Unit Slabs Along the $x$-Axis -/

section UnitLayers

private lemma abs_sub_coord_le_dist (x y : EuclideanSpace ℝ (Fin 3)) (m : Fin 3) :
    |x m - y m| ≤ dist x y := by
  have hsq : (x m - y m) ^ 2 ≤ dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hterm : (x m - y m) ^ 2 = dist (x m) (y m) ^ 2 := by
      rw [Real.dist_eq, sq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (dist (x i) (y i))) (Finset.mem_univ m)
  have habs : |x m - y m| ≤ |dist x y| := sq_le_sq.mp hsq
  rwa [abs_of_nonneg dist_nonneg] at habs

private lemma toLp_vec3_zero (x y z : ℝ) :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 0 = x := by
  rfl

private lemma toLp_vec3_one (x y z : ℝ) :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 1 = y := by
  rfl

private lemma toLp_vec3_two (x y z : ℝ) :
    (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) 2 = z := by
  rfl

private lemma vec3_dist_sq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (!₂[x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)) !₂[x₂, y₂, z₂] ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, toLp_vec3_zero, toLp_vec3_zero,
    toLp_vec3_one, toLp_vec3_one, toLp_vec3_two, toLp_vec3_two]
  simp only [Real.dist_eq, sq_abs]

/-- Half-open unit slab $L_k = \{p \in \mathbb{R}^3 : k - 1 \le p_0 < k\}$ along the first
coordinate axis of `EuclideanSpace ℝ (Fin 3)`. -/
def unitLayer (k : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { p | (k : ℝ) - 1 ≤ p 0 ∧ p 0 < (k : ℝ) }

/-- Unfolding identity for `unitLayer`. -/
theorem unitLayer_def (k : ℤ) :
    unitLayer k = { p | (k : ℝ) - 1 ≤ p 0 ∧ p 0 < (k : ℝ) } := by
  rfl

/-- Membership characterization for the half-open unit slab `unitLayer k`. -/
@[simp, grind =]
theorem mem_unitLayer_iff {k : ℤ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ unitLayer k ↔ (k : ℝ) - 1 ≤ p 0 ∧ p 0 < (k : ℝ) := by
  rfl

/-- Every point $p \in \mathbb{R}^3$ belongs to the unit slab $L_{\lfloor p_0 \rfloor + 1}$. -/
theorem mem_unitLayer_floor_add_one (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ unitLayer (⌊p 0⌋ + 1) := by
  rw [mem_unitLayer_iff, Int.cast_add, Int.cast_one, add_sub_cancel_right]
  exact ⟨Int.floor_le (p 0), Int.lt_floor_add_one (p 0)⟩

/-- Distinct unit slabs cannot contain a common point. -/
theorem eq_of_mem_unitLayer {p : EuclideanSpace ℝ (Fin 3)} {k₁ k₂ : ℤ}
    (h₁ : p ∈ unitLayer k₁) (h₂ : p ∈ unitLayer k₂) : k₁ = k₂ := by
  rw [mem_unitLayer_iff] at h₁ h₂
  have hlt₁ : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith
  have hlt₂ : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by linarith
  have hi₁ : k₁ < k₂ + 1 := by exact_mod_cast hlt₁
  have hi₂ : k₂ < k₁ + 1 := by exact_mod_cast hlt₂
  omega

/-- Distinct integer indices yield disjoint unit slabs. -/
theorem disjoint_unitLayer {k₁ k₂ : ℤ} (hne : k₁ ≠ k₂) :
    Disjoint (unitLayer k₁) (unitLayer k₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_unitLayer h₁ h₂)

/-- Points in unit layers separated by index difference $j - i \ge 2$ sit at Euclidean distance
strictly exceeding $j - i - 1 \ge 1$. -/
theorem sub_lt_dist_of_mem_unitLayer {x y : EuclideanSpace ℝ (Fin 3)} {k₀ : ℤ} {i j : ℕ}
    (hx : x ∈ unitLayer (k₀ + (i : ℤ))) (hy : y ∈ unitLayer (k₀ + (j : ℤ)))
    (hij : i + 2 ≤ j) :
    ((j - i - 1 : ℕ) : ℝ) < dist x y := by
  rw [mem_unitLayer_iff, Int.cast_add, Int.cast_natCast] at hx hy
  have hcast : ((j - i - 1 : ℕ) : ℝ) = (j : ℝ) - (i : ℝ) - 1 := by
    have h1 : i + 1 ≤ j := by omega
    have h2 : i ≤ j := by omega
    rw [Nat.sub_sub, Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    ring
  have hdiff : ((j - i - 1 : ℕ) : ℝ) < y 0 - x 0 := by
    rw [hcast]
    linarith [hx.2, hy.1]
  have habs : y 0 - x 0 ≤ |x 0 - y 0| := by
    rw [abs_sub_comm]
    exact le_abs_self (y 0 - x 0)
  exact hdiff.trans_le (habs.trans (abs_sub_coord_le_dist x y 0))

end UnitLayers

/-! ### 2. Axial $x$-Extent and Euclidean Diameter -/

section XExtent

/-- Coordinate extent $\max_{p \in X} p_0 - \min_{p \in X} p_0$ of a finite subset of
$\mathbb{R}^3$ along the $x$-axis ($0$ on the empty set). -/
noncomputable def xExtent (pts : Finset (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  if h : pts.Nonempty then pts.sup' h (fun p ↦ p 0) - pts.inf' h (fun p ↦ p 0) else 0

/-- Unfolding identity for `xExtent`. -/
theorem xExtent_def (pts : Finset (EuclideanSpace ℝ (Fin 3))) :
    xExtent pts =
      if h : pts.Nonempty then pts.sup' h (fun p ↦ p 0) - pts.inf' h (fun p ↦ p 0) else 0 := by
  rfl

/-- The $x$-extent of the empty configuration is zero. -/
@[simp]
theorem xExtent_empty : xExtent ∅ = 0 := by
  simp [xExtent_def]

/-- The $x$-extent of any finite point set is nonnegative. -/
theorem xExtent_nonneg (pts : Finset (EuclideanSpace ℝ (Fin 3))) : 0 ≤ xExtent pts := by
  rw [xExtent_def]
  split_ifs with h
  · have ⟨p, hp⟩ := h
    have hle₁ : pts.inf' h (fun q ↦ q 0) ≤ p 0 := Finset.inf'_le (fun q ↦ q 0) hp
    have hle₂ : p 0 ≤ pts.sup' h (fun q ↦ q 0) := Finset.le_sup' (fun q ↦ q 0) hp
    linarith
  · exact le_rfl

/-- Every pair of points in `pts` has $x$-coordinate difference at most `xExtent pts`. -/
theorem abs_sub_apply_zero_le_xExtent {pts : Finset (EuclideanSpace ℝ (Fin 3))}
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ pts) (hq : q ∈ pts) :
    |p 0 - q 0| ≤ xExtent pts := by
  have h : pts.Nonempty := ⟨p, hp⟩
  rw [xExtent_def]
  simp only [h, ↓reduceDIte, abs_le]
  have hp_inf : pts.inf' h (fun r ↦ r 0) ≤ p 0 := Finset.inf'_le (fun r ↦ r 0) hp
  have hp_sup : p 0 ≤ pts.sup' h (fun r ↦ r 0) := Finset.le_sup' (fun r ↦ r 0) hp
  have hq_inf : pts.inf' h (fun r ↦ r 0) ≤ q 0 := Finset.inf'_le (fun r ↦ r 0) hq
  have hq_sup : q 0 ≤ pts.sup' h (fun r ↦ r 0) := Finset.le_sup' (fun r ↦ r 0) hq
  exact ⟨by linarith, by linarith⟩

/-- The $x$-extent of a finite configuration never exceeds its Euclidean diameter. -/
theorem xExtent_le_diam (pts : Finset (EuclideanSpace ℝ (Fin 3))) :
    xExtent pts ≤ Metric.diam (pts : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [xExtent_def]
  split_ifs with h
  · obtain ⟨q, hq, hq_eq⟩ := Finset.exists_mem_eq_sup' h (fun r ↦ r 0)
    obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_inf' h (fun r ↦ r 0)
    rw [hq_eq, hp_eq]
    calc
      q 0 - p 0 ≤ |q 0 - p 0| := le_abs_self _
      _ ≤ dist q p := abs_sub_coord_le_dist q p 0
      _ ≤ Metric.diam (pts : Set (EuclideanSpace ℝ (Fin 3))) :=
        Metric.dist_le_diam_of_mem pts.finite_toSet.isBounded hq hp
  · exact Metric.diam_nonneg

/-- Sufficient condition for axial orientation: if `p, q ∈ pts` satisfy `p 0 ≤ q 0` and every pair
in `pts` has Euclidean distance at most `q 0 - p 0`, then both `xExtent pts` and `Metric.diam pts`
equal `q 0 - p 0`. -/
theorem diam_eq_xExtent_of_forall_dist_le {pts : Finset (EuclideanSpace ℝ (Fin 3))}
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ pts) (hq : q ∈ pts) (hpq : p 0 ≤ q 0)
    (hdist : ∀ x ∈ pts, ∀ y ∈ pts, dist x y ≤ q 0 - p 0) :
    xExtent pts = q 0 - p 0 ∧ Metric.diam (pts : Set (EuclideanSpace ℝ (Fin 3))) = q 0 - p 0 := by
  have hlow : q 0 - p 0 ≤ xExtent pts :=
    (le_abs_self _).trans (abs_sub_apply_zero_le_xExtent hq hp)
  have hmid : xExtent pts ≤ Metric.diam (pts : Set (EuclideanSpace ℝ (Fin 3))) :=
    xExtent_le_diam pts
  have hhigh : Metric.diam (pts : Set (EuclideanSpace ℝ (Fin 3))) ≤ q 0 - p 0 :=
    Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr hpq) hdist
  exact ⟨by linarith, by linarith⟩

end XExtent

/-! ### 3. Oriented Fully-Spanning 3D Cluster Configurations -/

section ClusterLayerSpace

/-- An oriented, fully-spanning finite 3D cluster configuration for radial pair potential `V`:
a nonempty finite set `pts ⊂ ℝ³` partitioned across `numLayers ≥ 1` consecutive nonempty unit slabs
`L_{minLayer}, …, L_{minLayer + numLayers - 1}` whose Euclidean diameter is realized along the
$x$-axis (`xExtent pts = Metric.diam pts`). -/
@[ext]
structure ClusterConfig (V : ℝ → ℝ) where
  /-- Underlying finite set of atomic positions in $\mathbb{R}^3$. -/
  pts : Finset (EuclideanSpace ℝ (Fin 3))
  /-- Nonemptiness of the configuration. -/
  pts_nonempty : pts.Nonempty
  /-- Integer index $k_0 \in \mathbb{Z}$ of the lowest occupied unit slab $L_{k_0}$. -/
  minLayer : ℤ
  /-- Number $D \ge 1$ of consecutive occupied unit slabs. -/
  numLayers : ℕ
  /-- Positivity $D \ge 1$ of the occupied-layer span. -/
  numLayers_pos : 1 ≤ numLayers
  /-- Every point of `pts` belongs to one of the $D$ consecutive slabs $L_{k_0 + k}$. -/
  pts_subset_layers : ∀ p ∈ pts, ∃ k : Fin numLayers, p ∈ unitLayer (minLayer + (k : ℤ))
  /-- Every slab $L_{k_0 + k}$ ($0 \le k < D$) contains at least one point of `pts`. -/
  layer_nonempty : ∀ k : Fin numLayers, ∃ p ∈ pts, p ∈ unitLayer (minLayer + (k : ℤ))
  /-- Axial orientation: the $x$-coordinate extent equals the Euclidean diameter. -/
  oriented_xExtent : xExtent pts = Metric.diam (pts : Set (EuclideanSpace ℝ (Fin 3)))

/-- Default one-atom configuration at the origin in slab $L_1$. -/
noncomputable instance instInhabitedClusterConfig (V : ℝ → ℝ) : Inhabited (ClusterConfig V) :=
  ⟨{ pts := {!₂[0, 0, 0]}
     pts_nonempty := Finset.singleton_nonempty _
     minLayer := 1
     numLayers := 1
     numLayers_pos := le_rfl
     pts_subset_layers := by
       intro p hp
       rw [Finset.mem_singleton] at hp
       subst hp
       refine ⟨⟨0, zero_lt_one⟩, ?_⟩
       simp [mem_unitLayer_iff]
     layer_nonempty := by
       intro k
       fin_cases k
       refine ⟨!₂[0, 0, 0], Finset.mem_singleton_self _, ?_⟩
       simp [mem_unitLayer_iff]
     oriented_xExtent := by
       have hd := diam_eq_xExtent_of_forall_dist_le
         (Finset.mem_singleton_self (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)))
         (Finset.mem_singleton_self (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)))
         le_rfl
         (fun x hx y hy ↦ by
           rw [Finset.mem_singleton] at hx hy
           subst hx hy
           simp)
       exact hd.1.trans hd.2.symm }⟩

/-- Subset of atoms of `X` lying in the $k$-th occupied unit slab $L_{k_0 + k}$. -/
noncomputable def ClusterConfig.layerFinset {V : ℝ → ℝ} (X : ClusterConfig V)
    (k : Fin X.numLayers) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  @Finset.filter _ (fun p ↦ p ∈ unitLayer (X.minLayer + (k : ℤ))) (Classical.decPred _) X.pts

/-- Unfolding identity for `ClusterConfig.layerFinset`. -/
theorem ClusterConfig.layerFinset_def {V : ℝ → ℝ} (X : ClusterConfig V) (k : Fin X.numLayers) :
    X.layerFinset k =
      @Finset.filter _ (fun p ↦ p ∈ unitLayer (X.minLayer + (k : ℤ))) (Classical.decPred _)
        X.pts := by
  rfl

/-- Membership characterization for `ClusterConfig.layerFinset`. -/
@[simp, grind =]
theorem ClusterConfig.mem_layerFinset_iff {V : ℝ → ℝ} {X : ClusterConfig V}
    {k : Fin X.numLayers} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ X.layerFinset k ↔ p ∈ X.pts ∧ p ∈ unitLayer (X.minLayer + (k : ℤ)) := by
  rw [layerFinset_def]
  exact @Finset.mem_filter _ (fun q ↦ q ∈ unitLayer (X.minLayer + (k : ℤ)))
    (Classical.decPred _) X.pts p

/-- The per-layer atom sets `X.layerFinset k` are pairwise disjoint across `Fin X.numLayers`. -/
theorem ClusterConfig.pairwiseDisjoint_layerFinset {V : ℝ → ℝ} (X : ClusterConfig V) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin X.numLayers)) X.layerFinset := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro p hpi hpj
  have hi := (X.mem_layerFinset_iff.mp hpi).2
  have hj := (X.mem_layerFinset_iff.mp hpj).2
  have heq := eq_of_mem_unitLayer hi hj
  exact hij (Fin.ext (by omega))

/-- The disjoint union of `X.layerFinset k` over all `k : Fin X.numLayers` recovers `X.pts`. -/
theorem ClusterConfig.biUnion_layerFinset_eq_pts {V : ℝ → ℝ} (X : ClusterConfig V) :
    Finset.univ.biUnion X.layerFinset = X.pts := by
  ext p
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_layerFinset_iff]
  exact ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦
    let ⟨k, hk⟩ := X.pts_subset_layers p hp
    ⟨k, hp, hk⟩⟩

/-- Every occupied layer `X.layerFinset k` of a `ClusterConfig` is nonempty. -/
theorem ClusterConfig.layerFinset_nonempty {V : ℝ → ℝ} (X : ClusterConfig V)
    (k : Fin X.numLayers) : (X.layerFinset k).Nonempty := by
  obtain ⟨p, hp, hk⟩ := X.layer_nonempty k
  exact ⟨p, X.mem_layerFinset_iff.mpr ⟨hp, hk⟩⟩

/-- Canonical `LayerSpace` instance on `ClusterConfig V` with pairwise cluster energy
`PairPotential.clusterEnergy V X.pts`, span `X.numLayers`, and layer populations
`(X.layerFinset k).card`. -/
noncomputable instance instLayerSpaceClusterConfig (V : ℝ → ℝ) :
    LayerSpace (ClusterConfig V) where
  energy X := PairPotential.clusterEnergy V X.pts
  span X := X.numLayers
  layerPop X k := (X.layerFinset k).card
  span_pos X := X.numLayers_pos
  layerPop_pos X k := Finset.card_pos.mpr (X.layerFinset_nonempty k)

/-- Total configuration size of `X : ClusterConfig V` equals its atom count `X.pts.card`. -/
@[simp]
theorem configSize_clusterConfig {V : ℝ → ℝ} (X : ClusterConfig V) :
    configSize X = X.pts.card := by
  rw [configSize_def]
  change ∑ k : Fin X.numLayers, (X.layerFinset k).card = X.pts.card
  rw [← Finset.card_biUnion (by simpa only [Finset.coe_univ] using X.pairwiseDisjoint_layerFinset),
    X.biUnion_layerFinset_eq_pts]

/-- Span-diameter enclosure for oriented fully-spanning 3D cluster configurations:
$D - 2 < \mathrm{diam}(X) < D$ where $D = \mathrm{numLayers}$. -/
theorem ClusterConfig.span_sub_two_lt_diam_and_diam_lt_span {V : ℝ → ℝ} (X : ClusterConfig V) :
    (X.numLayers : ℝ) - 2 < Metric.diam (X.pts : Set (EuclideanSpace ℝ (Fin 3))) ∧
      Metric.diam (X.pts : Set (EuclideanSpace ℝ (Fin 3))) < (X.numLayers : ℝ) := by
  rw [← X.oriented_xExtent]
  constructor
  · let k₀ : Fin X.numLayers := ⟨0, X.numLayers_pos⟩
    let k₁ : Fin X.numLayers := ⟨X.numLayers - 1, Nat.sub_lt X.numLayers_pos zero_lt_one⟩
    obtain ⟨p₀, hp₀, hm₀⟩ := X.layer_nonempty k₀
    obtain ⟨p₁, hp₁, hm₁⟩ := X.layer_nonempty k₁
    rw [mem_unitLayer_iff] at hm₀ hm₁
    simp only [k₀, k₁, Nat.cast_zero, add_zero, Int.cast_add, Int.cast_natCast] at hm₀ hm₁
    have hsub_cast : ((X.numLayers - 1 : ℕ) : ℝ) = (X.numLayers : ℝ) - 1 := by
      rw [Nat.cast_sub X.numLayers_pos, Nat.cast_one]
    rw [hsub_cast] at hm₁
    have hdiff : (X.numLayers : ℝ) - 2 < p₁ 0 - p₀ 0 := by linarith [hm₀.2, hm₁.1]
    have habs : p₁ 0 - p₀ 0 ≤ |p₁ 0 - p₀ 0| := le_abs_self _
    exact hdiff.trans_le (habs.trans (abs_sub_apply_zero_le_xExtent hp₁ hp₀))
  · have hne : X.pts.Nonempty := X.pts_nonempty
    rw [xExtent_def]
    simp only [hne, ↓reduceDIte]
    obtain ⟨q, hq, hq_eq⟩ := Finset.exists_mem_eq_sup' hne (fun r ↦ r 0)
    obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_inf' hne (fun r ↦ r 0)
    obtain ⟨kq, hkq⟩ := X.pts_subset_layers q hq
    obtain ⟨kp, hkp⟩ := X.pts_subset_layers p hp
    rw [mem_unitLayer_iff, Int.cast_add, Int.cast_natCast] at hkq hkp
    have hkq_le : (kq : ℝ) ≤ (X.numLayers : ℝ) - 1 := by
      have hklt : (kq : ℕ) + 1 ≤ X.numLayers := kq.isLt
      have hcast : ((kq : ℕ) : ℝ) + 1 ≤ (X.numLayers : ℝ) := by exact_mod_cast hklt
      linarith
    have hkp_nonneg : (0 : ℝ) ≤ (kp : ℝ) := Nat.cast_nonneg _
    rw [hq_eq, hp_eq]
    linarith [hkq.2, hkp.1]

/-- Oriented fully-spanning 3D cluster configuration space governed by the unit-normalized
Lennard--Jones $(12, 6)$ pair potential. -/
abbrev LennardJonesCluster : Type := ClusterConfig PairPotential.lennardJones

end ClusterLayerSpace

/-! ### 4. Adjacent-Pair and Chain-with-Arm Witnesses for Pair Potentials -/

section PairAndChainArmWitnesses

/-- Energy bound for a collinear unit-spaced array of `L ≥ 1` atoms under a pair potential `V`
satisfying $V(1) = -1$ and $V(r) \le 0$ for $r \ge \sqrt{2}$. -/
private lemma clusterEnergy_unitLine_le {V : ℝ → ℝ} (hV1 : V 1 = -1)
    (hV_tail : ∀ r : ℝ, Real.sqrt 2 ≤ r → V r ≤ 0) {L : ℕ} (hL : 1 ≤ L)
    (f : Fin L ↪ EuclideanSpace ℝ (Fin 3))
    (hdist : ∀ i j : Fin L, dist (f i) (f j) = |(i : ℝ) - (j : ℝ)|) :
    PairPotential.clusterEnergy V (Finset.univ.map f) ≤ -((L : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [PairPotential.clusterEnergy_map_fin_eq_sum_Ioi, Fin.sum_univ_castSucc]
  have hLast : Finset.Ioi (Fin.last m) = ∅ := by
    ext j
    simp [Fin.le_last]
  rw [hLast, Finset.sum_empty, add_zero]
  have hRow : ∀ i : Fin m,
      (∑ j ∈ Finset.Ioi i.castSucc, V (dist (f i.castSucc) (f j))) ≤ -1 := by
    intro i
    have hmem : i.succ ∈ Finset.Ioi i.castSucc := Finset.mem_Ioi.mpr Fin.castSucc_lt_succ
    rw [← Finset.add_sum_erase _ _ hmem]
    have hAdj : V (dist (f i.castSucc) (f i.succ)) = -1 := by
      rw [hdist, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have habs : |(i : ℝ) - ((i : ℝ) + 1)| = 1 := by
        rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
      rw [habs, hV1]
    have hRest :
        (∑ j ∈ (Finset.Ioi i.castSucc).erase i.succ, V (dist (f i.castSucc) (f j))) ≤ 0 := by
      refine Finset.sum_nonpos fun j hj ↦ ?_
      rcases Finset.mem_erase.mp hj with ⟨hne, hjIoi⟩
      have hlt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hjIoi)
      have hne_val : (j : ℕ) ≠ (i : ℕ) + 1 := fun hv ↦ hne (Fin.ext hv)
      have hge2 : (i : ℕ) + 2 ≤ (j : ℕ) := by omega
      have hge2_real : (2 : ℝ) ≤ dist (f i.castSucc) (f j) := by
        rw [hdist, Fin.val_castSucc, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
        have hc : ((i : ℕ) : ℝ) + 2 ≤ (j : ℕ) := by exact_mod_cast hge2
        linarith
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      exact hV_tail _ (hsqrt2.trans hge2_real)
    linarith
  calc
    (∑ i : Fin m, ∑ j ∈ Finset.Ioi i.castSucc, V (dist (f i.castSucc) (f j))) ≤
        ∑ _i : Fin m, (-1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hRow i
    _ = -(((m + 1 : ℕ) : ℝ) - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      ring

/-- Every pair potential `V` normalized by $V(1) = -1$ satisfies the adjacent-pair witness axiom
`HasPairWitness` on `ClusterConfig V`, realized by $\{(0, 0, 0), (1, 0, 0)\}$ in $L_1, L_2$. -/
theorem hasPairWitness_clusterConfig {V : ℝ → ℝ} (hV1 : V 1 = -1) :
    HasPairWitness (ClusterConfig V) := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  have hp₀₁_dist : dist p₀ p₁ = 1 := by
    have hsq : dist p₀ p₁ ^ 2 = 1 ^ 2 := by
      dsimp only [p₀, p₁]
      rw [vec3_dist_sq]
      norm_num
    nlinarith [ @dist_nonneg _ _ p₀ p₁ ]
  have hp₀₁_ne : p₀ ≠ p₁ := fun h ↦ by
    have hd : dist p₀ p₁ = 0 := by simp [h]
    linarith
  have hp₀_L1 : p₀ ∈ unitLayer 1 := by
    simp [p₀, mem_unitLayer_iff]
  have hp₁_not_L1 : p₁ ∉ unitLayer 1 := by
    simp [p₁, mem_unitLayer_iff]
  have hp₁_L2 : p₁ ∈ unitLayer 2 := by
    norm_num [p₁, mem_unitLayer_iff]
  have hp₀_not_L2 : p₀ ∉ unitLayer 2 := by
    norm_num [p₀, mem_unitLayer_iff]
  let X : ClusterConfig V :=
    { pts := {p₀, p₁}
      pts_nonempty := ⟨p₀, by simp⟩
      minLayer := 1
      numLayers := 2
      numLayers_pos := by decide
      pts_subset_layers := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨0, by simpa using hp₀_L1⟩
        · rw [Finset.mem_singleton] at hp'
          subst hp'
          exact ⟨1, by simpa using hp₁_L2⟩
      layer_nonempty := by
        intro k
        fin_cases k
        · exact ⟨p₀, by simp, by simpa using hp₀_L1⟩
        · exact ⟨p₁, by simp, by simpa using hp₁_L2⟩
      oriented_xExtent := by
        have hd := diam_eq_xExtent_of_forall_dist_le
          (pts := {p₀, p₁}) (p := p₀) (q := p₁) (by simp) (by simp)
          (by simp [p₀, p₁])
          (fun x hx y hy ↦ by
            have hsub : p₁ 0 - p₀ 0 = 1 := by simp [p₀, p₁]
            rw [hsub]
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · simp
            · rw [Finset.mem_singleton] at hy'
              subst hy'
              exact hp₀₁_dist.le
            · rw [Finset.mem_singleton] at hx'
              subst hx'
              rw [dist_comm]
              exact hp₀₁_dist.le
            · rw [Finset.mem_singleton] at hx' hy'
              subst hx' hy'
              simp)
        exact hd.1.trans hd.2.symm }
  refine ⟨⟨X, rfl, ?_, ?_⟩⟩
  · intro k
    fin_cases k
    · have hf : X.layerFinset 0 = {p₀} := by
        ext p
        simp only [ClusterConfig.mem_layerFinset_iff, Finset.mem_insert, Finset.mem_singleton, X]
        constructor
        · rintro ⟨rfl | rfl, hL⟩
          · rfl
          · exact absurd (by simpa using hL) hp₁_not_L1
        · rintro rfl
          exact ⟨Or.inl rfl, by simpa using hp₀_L1⟩
      change (X.layerFinset 0).card = 1
      rw [hf, Finset.card_singleton]
    · have hf : X.layerFinset 1 = {p₁} := by
        ext p
        simp only [ClusterConfig.mem_layerFinset_iff, Finset.mem_insert, Finset.mem_singleton, X]
        constructor
        · rintro ⟨rfl | rfl, hL⟩
          · exact absurd (by simpa using hL) hp₀_not_L2
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, by simpa using hp₁_L2⟩
      change (X.layerFinset 1).card = 1
      rw [hf, Finset.card_singleton]
  · change PairPotential.clusterEnergy V {p₀, p₁} ≤ -1
    rw [PairPotential.clusterEnergy_pair hp₀₁_ne, hp₀₁_dist, hV1]

/-- Every pair potential `V` satisfying $V(1) = -1$ and $V(r) \le 0$ for all $r \ge \sqrt{2}$
satisfies the chain-with-arm witness axiom `HasChainArmWitness` on `ClusterConfig V`. -/
theorem hasChainArmWitness_clusterConfig {V : ℝ → ℝ} (hV1 : V 1 = -1)
    (hV_tail : ∀ r : ℝ, Real.sqrt 2 ≤ r → V r ≤ 0) :
    HasChainArmWitness (ClusterConfig V) := by
  refine ⟨fun n hn ↦ ?_⟩
  let chainEmb : Fin (2 * n) ↪ EuclideanSpace ℝ (Fin 3) :=
    ⟨fun k ↦ !₂[(k : ℝ) + 1 / 2, 0, 0], fun k₁ k₂ h ↦ by
      have h0 : (!₂[(k₁ : ℝ) + 1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 =
          (!₂[(k₂ : ℝ) + 1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 := congrArg (· 0) h
      rw [toLp_vec3_zero, toLp_vec3_zero] at h0
      have hk : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hk)⟩
  have hChainApply : ∀ k : Fin (2 * n),
      chainEmb k = !₂[(k : ℝ) + 1 / 2, 0, 0] := fun _ ↦ rfl
  let armEmb : Fin (n - 1) ↪ EuclideanSpace ℝ (Fin 3) :=
    ⟨fun i ↦ !₂[((n - 1 : ℕ) : ℝ) + 1 / 2, (i : ℝ) + 1, 0], fun i₁ i₂ h ↦ by
      have h1 : (!₂[((n - 1 : ℕ) : ℝ) + 1 / 2, (i₁ : ℝ) + 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 =
          (!₂[((n - 1 : ℕ) : ℝ) + 1 / 2, (i₂ : ℝ) + 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 :=
        congrArg (· 1) h
      rw [toLp_vec3_one, toLp_vec3_one] at h1
      have hi : (i₁ : ℝ) = (i₂ : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hi)⟩
  have hArmApply : ∀ i : Fin (n - 1),
      armEmb i = !₂[((n - 1 : ℕ) : ℝ) + 1 / 2, (i : ℝ) + 1, 0] := fun _ ↦ rfl
  let chainSet : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.map chainEmb
  let armSet : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.map armEmb
  have hDisj : Disjoint chainSet armSet := by
    rw [Finset.disjoint_left]
    intro p hpC hpA
    rcases Finset.mem_map.mp hpC with ⟨k, _, rfl⟩
    rcases Finset.mem_map.mp hpA with ⟨i, _, hEq⟩
    have hy : (armEmb i) 1 = (chainEmb k) 1 := congrArg (· 1) hEq
    rw [hArmApply, hChainApply, toLp_vec3_one, toLp_vec3_one] at hy
    have hipos : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  have hChainLayer : ∀ k : Fin (2 * n), chainEmb k ∈ unitLayer (1 + (k : ℤ)) := by
    intro k
    rw [mem_unitLayer_iff, Int.cast_add, Int.cast_one, Int.cast_natCast, hChainApply,
      toLp_vec3_zero]
    constructor <;> linarith
  let kc : Fin (2 * n) := ⟨n - 1, by omega⟩
  have hArmLayer : ∀ i : Fin (n - 1), armEmb i ∈ unitLayer (1 + (kc : ℤ)) := by
    intro i
    rw [mem_unitLayer_iff, Int.cast_add, Int.cast_one, Int.cast_natCast, hArmApply,
      toLp_vec3_zero]
    dsimp only [kc]
    constructor <;> linarith
  have hChainDist : ∀ k₁ k₂ : Fin (2 * n),
      dist (chainEmb k₁) (chainEmb k₂) = |(k₁ : ℝ) - (k₂ : ℝ)| := by
    intro k₁ k₂
    have hsq : dist (chainEmb k₁) (chainEmb k₂) ^ 2 = |(k₁ : ℝ) - (k₂ : ℝ)| ^ 2 := by
      rw [hChainApply, hChainApply, vec3_dist_sq, sq_abs]
      ring
    exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq
  have hArmDist : ∀ i₁ i₂ : Fin (n - 1),
      dist (armEmb i₁) (armEmb i₂) = |(i₁ : ℝ) - (i₂ : ℝ)| := by
    intro i₁ i₂
    have hsq : dist (armEmb i₁) (armEmb i₂) ^ 2 = |(i₁ : ℝ) - (i₂ : ℝ)| ^ 2 := by
      rw [hArmApply, hArmApply, vec3_dist_sq, sq_abs]
      ring
    exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq
  have hMixedDistSq : ∀ (k : Fin (2 * n)) (i : Fin (n - 1)),
      dist (chainEmb k) (armEmb i) ^ 2 =
        ((k : ℝ) - ((n - 1 : ℕ) : ℝ)) ^ 2 + ((i : ℝ) + 1) ^ 2 := by
    intro k i
    rw [hChainApply, hArmApply, vec3_dist_sq]
    ring
  let kFirst : Fin (2 * n) := ⟨0, by omega⟩
  let kLast : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hSubExt : (chainEmb kLast) 0 - (chainEmb kFirst) 0 = 2 * (n : ℝ) - 1 := by
    rw [hChainApply, hChainApply, toLp_vec3_zero, toLp_vec3_zero]
    dsimp only [kFirst, kLast]
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * n := by omega
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, Nat.cast_zero]
    ring
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hPairwiseLe : ∀ x ∈ chainSet ∪ armSet, ∀ y ∈ chainSet ∪ armSet,
      dist x y ≤ (chainEmb kLast) 0 - (chainEmb kFirst) 0 := by
    rw [hSubExt]
    have hSubNonneg : (0 : ℝ) ≤ 2 * (n : ℝ) - 1 := by linarith
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hxC | hxA <;>
      rcases Finset.mem_union.mp hy with hyC | hyA
    · rcases Finset.mem_map.mp hxC with ⟨k₁, _, rfl⟩
      rcases Finset.mem_map.mp hyC with ⟨k₂, _, rfl⟩
      rw [hChainDist, abs_le]
      have hk₁ : (k₁ : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have hlt : (k₁ : ℕ) + 1 ≤ 2 * n := k₁.isLt
        have hc : (k₁ : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast hlt
        linarith
      have hk₂ : (k₂ : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have hlt : (k₂ : ℕ) + 1 ≤ 2 * n := k₂.isLt
        have hc : (k₂ : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast hlt
        linarith
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k₁],
        by linarith [Nat.cast_nonneg (α := ℝ) k₂]⟩
    · rcases Finset.mem_map.mp hxC with ⟨k, _, rfl⟩
      rcases Finset.mem_map.mp hyA with ⟨i, _, rfl⟩
      rw [← sq_le_sq₀ dist_nonneg hSubNonneg, hMixedDistSq]
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hn1_cast]
      have hk_hi : (k : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have hlt : (k : ℕ) + 1 ≤ 2 * n := k.isLt
        have hc : (k : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast hlt
        linarith
      have hk_lo : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hi_hi : (i : ℝ) + 1 ≤ (n : ℝ) - 1 := by
        have hlt : (i : ℕ) + 1 ≤ n - 1 := i.isLt
        have hc : (i : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        rwa [hn1_cast] at hc
      have hi_lo : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
      have hkx_sq : ((k : ℝ) - ((n : ℝ) - 1)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        nlinarith
      have hiy_sq : ((i : ℝ) + 1) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ hi_lo hi_hi 2
      nlinarith
    · rcases Finset.mem_map.mp hxA with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp hyC with ⟨k, _, rfl⟩
      rw [dist_comm, ← sq_le_sq₀ dist_nonneg hSubNonneg, hMixedDistSq]
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hn1_cast]
      have hk_hi : (k : ℝ) ≤ 2 * (n : ℝ) - 1 := by
        have hlt : (k : ℕ) + 1 ≤ 2 * n := k.isLt
        have hc : (k : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast hlt
        linarith
      have hk_lo : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hi_hi : (i : ℝ) + 1 ≤ (n : ℝ) - 1 := by
        have hlt : (i : ℕ) + 1 ≤ n - 1 := i.isLt
        have hc : (i : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        rwa [hn1_cast] at hc
      have hi_lo : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
      have hkx_sq : ((k : ℝ) - ((n : ℝ) - 1)) ^ 2 ≤ (n : ℝ) ^ 2 := by
        nlinarith
      have hiy_sq : ((i : ℝ) + 1) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ hi_lo hi_hi 2
      nlinarith
    · rcases Finset.mem_map.mp hxA with ⟨i₁, _, rfl⟩
      rcases Finset.mem_map.mp hyA with ⟨i₂, _, rfl⟩
      rw [hArmDist, abs_le]
      have hi₁ : (i₁ : ℝ) ≤ (n : ℝ) - 2 := by
        have hlt : (i₁ : ℕ) + 2 ≤ n := by omega
        have hc : (i₁ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hlt
        linarith
      have hi₂ : (i₂ : ℝ) ≤ (n : ℝ) - 2 := by
        have hlt : (i₂ : ℕ) + 2 ≤ n := by omega
        have hc : (i₂ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hlt
        linarith
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i₁],
        by linarith [Nat.cast_nonneg (α := ℝ) i₂]⟩
  let X : ClusterConfig V :=
    { pts := chainSet ∪ armSet
      pts_nonempty := ⟨chainEmb kFirst, Finset.mem_union_left _ (Finset.mem_map_of_mem _ (by simp))⟩
      minLayer := 1
      numLayers := 2 * n
      numLayers_pos := by omega
      pts_subset_layers := by
        intro p hp
        rcases Finset.mem_union.mp hp with hpC | hpA
        · rcases Finset.mem_map.mp hpC with ⟨k, _, rfl⟩
          exact ⟨k, hChainLayer k⟩
        · rcases Finset.mem_map.mp hpA with ⟨i, _, rfl⟩
          exact ⟨kc, hArmLayer i⟩
      layer_nonempty := by
        intro k
        exact ⟨chainEmb k, Finset.mem_union_left _ (Finset.mem_map_of_mem _ (by simp)),
          hChainLayer k⟩
      oriented_xExtent := by
        have hd := diam_eq_xExtent_of_forall_dist_le
          (p := chainEmb kFirst) (q := chainEmb kLast)
          (Finset.mem_union_left _ (Finset.mem_map_of_mem _ (by simp)))
          (Finset.mem_union_left _ (Finset.mem_map_of_mem _ (by simp)))
          (by linarith [hSubExt])
          hPairwiseLe
        exact hd.1.trans hd.2.symm }
  refine ⟨X, rfl, ?_, ?_⟩
  · intro k
    change (X.layerFinset k).card = chainArmPop n k
    by_cases hkc : k = kc
    · subst hkc
      have hf : X.layerFinset kc = insert (chainEmb kc) armSet := by
        ext p
        simp only [ClusterConfig.mem_layerFinset_iff, Finset.mem_union, Finset.mem_insert, X]
        constructor
        · rintro ⟨hpC | hpA, hL⟩
          · rcases Finset.mem_map.mp hpC with ⟨k', _, rfl⟩
            have heq := eq_of_mem_unitLayer (hChainLayer k') hL
            have hk' : k' = kc := Fin.ext (by omega)
            subst hk'
            exact Or.inl rfl
          · exact Or.inr hpA
        · rintro (rfl | hpA)
          · exact ⟨Or.inl (Finset.mem_map_of_mem _ (by simp)), hChainLayer kc⟩
          · rcases Finset.mem_map.mp hpA with ⟨i, hi, rfl⟩
            exact ⟨Or.inr (Finset.mem_map_of_mem _ hi), hArmLayer i⟩
      have hNotMemArm : chainEmb kc ∉ armSet :=
        Finset.disjoint_left.mp hDisj (Finset.mem_map_of_mem _ (by simp))
      rw [hf, Finset.card_insert_of_notMem hNotMemArm]
      simp only [armSet, Finset.card_map, Finset.card_univ, Fintype.card_fin, kc,
        chainArmPop_apply, ↓reduceIte]
      omega
    · have hf : X.layerFinset k = {chainEmb k} := by
        ext p
        simp only [ClusterConfig.mem_layerFinset_iff, Finset.mem_union, Finset.mem_singleton, X]
        constructor
        · rintro ⟨hpC | hpA, hL⟩
          · rcases Finset.mem_map.mp hpC with ⟨k', _, rfl⟩
            have heq := eq_of_mem_unitLayer (hChainLayer k') hL
            have hk' : k' = k := Fin.ext (by omega)
            subst hk'
            rfl
          · rcases Finset.mem_map.mp hpA with ⟨i, _, rfl⟩
            have heq := eq_of_mem_unitLayer (hArmLayer i) hL
            exact absurd (Fin.ext (by omega)) hkc
        · rintro rfl
          exact ⟨Or.inl (Finset.mem_map_of_mem _ (by simp)), hChainLayer k⟩
      have hne_val : (k : ℕ) ≠ n - 1 := fun hv ↦ hkc (Fin.ext hv)
      rw [hf, Finset.card_singleton, chainArmPop_ne_center hne_val]
  · change PairPotential.clusterEnergy V (chainSet ∪ armSet) ≤ -(3 * (n : ℝ) - 2)
    rw [PairPotential.clusterEnergy_disjoint_union hDisj]
    have hChainMem : chainEmb kc ∈ chainSet := Finset.mem_map_of_mem _ (by simp)
    rw [← Finset.add_sum_erase _ _ hChainMem]
    let colEmb : Fin n ↪ EuclideanSpace ℝ (Fin 3) :=
      ⟨fun i ↦ !₂[((n - 1 : ℕ) : ℝ) + 1 / 2, (i : ℝ), 0], fun i₁ i₂ h ↦ by
        have h1 : (!₂[((n - 1 : ℕ) : ℝ) + 1 / 2, (i₁ : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) 1 =
            (!₂[((n - 1 : ℕ) : ℝ) + 1 / 2, (i₂ : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) 1 :=
          congrArg (· 1) h
        rw [toLp_vec3_one, toLp_vec3_one] at h1
        exact Fin.ext (Nat.cast_injective h1)⟩
    have hColApply : ∀ i : Fin n,
        colEmb i = !₂[((n - 1 : ℕ) : ℝ) + 1 / 2, (i : ℝ), 0] := fun _ ↦ rfl
    have hColDist : ∀ i₁ i₂ : Fin n, dist (colEmb i₁) (colEmb i₂) = |(i₁ : ℝ) - (i₂ : ℝ)| := by
      intro i₁ i₂
      have hsq : dist (colEmb i₁) (colEmb i₂) ^ 2 = |(i₁ : ℝ) - (i₂ : ℝ)| ^ 2 := by
        rw [hColApply, hColApply, vec3_dist_sq, sq_abs]
        ring
      exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq
    have hColEq : Finset.univ.map colEmb = {chainEmb kc} ∪ armSet := by
      ext p
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, armSet]
      constructor
      · rintro ⟨j, rfl⟩
        rcases eq_or_ne (j : ℕ) 0 with hj0 | hjpos
        · left
          have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj, hColApply, hChainApply]
          simp [kc]
        · right
          refine ⟨⟨(j : ℕ) - 1, by omega⟩, ?_⟩
          rw [hArmApply, hColApply]
          dsimp only
          have hsub : (((j : ℕ) - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
            rw [Nat.cast_sub (Nat.pos_iff_ne_zero.mpr hjpos), Nat.cast_one, sub_add_cancel]
          rw [hsub]
      · rintro (rfl | ⟨i, rfl⟩)
        · refine ⟨⟨0, by omega⟩, ?_⟩
          rw [hColApply, hChainApply]
          simp [kc]
        · refine ⟨⟨(i : ℕ) + 1, by omega⟩, ?_⟩
          rw [hColApply, hArmApply]
          simp
    have hDisjSing : Disjoint ({chainEmb kc} : Finset (EuclideanSpace ℝ (Fin 3))) armSet := by
      rw [Finset.disjoint_singleton_left]
      exact Finset.disjoint_left.mp hDisj hChainMem
    have hColEnergy :
        PairPotential.clusterEnergy V armSet + ∑ y ∈ armSet, V (dist (chainEmb kc) y) =
          PairPotential.clusterEnergy V (Finset.univ.map colEmb) := by
      rw [hColEq, PairPotential.clusterEnergy_disjoint_union hDisjSing,
        PairPotential.clusterEnergy_singleton, zero_add, Finset.sum_singleton]
    have hChainBound : PairPotential.clusterEnergy V chainSet ≤ -(((2 * n : ℕ) : ℝ) - 1) :=
      clusterEnergy_unitLine_le hV1 hV_tail (by omega) chainEmb hChainDist
    have hColBound :
        PairPotential.clusterEnergy V (Finset.univ.map colEmb) ≤ -((n : ℝ) - 1) :=
      clusterEnergy_unitLine_le hV1 hV_tail (by omega) colEmb hColDist
    have hMixedNonpos :
        (∑ x ∈ chainSet.erase (chainEmb kc), ∑ y ∈ armSet, V (dist x y)) ≤ 0 := by
      refine Finset.sum_nonpos fun x hx ↦ Finset.sum_nonpos fun y hy ↦ ?_
      rcases Finset.mem_erase.mp hx with ⟨hne_xc, hxC⟩
      rcases Finset.mem_map.mp hxC with ⟨k, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩
      have hkne : (k : ℕ) ≠ n - 1 := fun hv ↦ hne_xc (congrArg chainEmb (Fin.ext hv))
      have hk_sq : (1 : ℝ) ≤ ((k : ℝ) - ((n - 1 : ℕ) : ℝ)) ^ 2 := by
        have hge1 : 1 ≤ |(k : ℝ) - ((n - 1 : ℕ) : ℝ)| := by
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hc : (k : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
            rw [abs_of_nonpos (by linarith)]
            linarith
          · have hc : ((n - 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]
            linarith
        nlinarith [abs_nonneg ((k : ℝ) - ((n - 1 : ℕ) : ℝ)),
          sq_abs ((k : ℝ) - ((n - 1 : ℕ) : ℝ))]
      have hi_sq : (1 : ℝ) ≤ ((i : ℝ) + 1) ^ 2 := by
        have hipos : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hdist_sq : 2 ≤ dist (chainEmb k) (armEmb i) ^ 2 := by
        rw [hMixedDistSq]
        linarith
      have hsqrt : Real.sqrt 2 ≤ dist (chainEmb k) (armEmb i) :=
        Real.sqrt_le_iff.mpr ⟨dist_nonneg, hdist_sq⟩
      exact hV_tail _ hsqrt
    rw [Nat.cast_mul, Nat.cast_ofNat] at hChainBound
    linarith [hColEnergy, hChainBound, hColBound, hMixedNonpos]

/-- The oriented 3D Lennard--Jones cluster space satisfies `HasPairWitness`. -/
instance instHasPairWitnessLennardJonesCluster : HasPairWitness LennardJonesCluster :=
  hasPairWitness_clusterConfig PairPotential.lennardJones_one

/-- The oriented 3D Lennard--Jones cluster space satisfies `HasChainArmWitness`. -/
instance instHasChainArmWitnessLennardJonesCluster : HasChainArmWitness LennardJonesCluster :=
  hasChainArmWitness_clusterConfig PairPotential.lennardJones_one fun _ hr ↦
    PairPotential.lennardJones_nonpos_of_ge_sqrt_two hr

/-- The oriented 3D Morse cluster space satisfies `HasPairWitness` at every stiffness `a`. -/
theorem hasPairWitness_morse {a : ℝ} : HasPairWitness (ClusterConfig (PairPotential.morse a)) :=
  hasPairWitness_clusterConfig (PairPotential.morse_one a)

/-- For every positive stiffness `0 < a`, the oriented 3D Morse cluster space satisfies
`HasChainArmWitness`. -/
theorem hasChainArmWitness_morse {a : ℝ} (ha : 0 < a) :
    HasChainArmWitness (ClusterConfig (PairPotential.morse a)) :=
  hasChainArmWitness_clusterConfig (PairPotential.morse_one a) fun _ hr ↦
    PairPotential.morse_nonpos_of_ge_sqrt_two ha hr

/-- For `q < p`, the oriented 3D Mie $(p, q)$ cluster space satisfies `HasPairWitness`. -/
theorem hasPairWitness_mie {p q : ℝ} (hpq : q < p) :
    HasPairWitness (ClusterConfig (PairPotential.mie p q)) :=
  hasPairWitness_clusterConfig (PairPotential.mie_one hpq)

/-- For `0 < q < p`, the oriented 3D Mie $(p, q)$ cluster space satisfies `HasChainArmWitness`. -/
theorem hasChainArmWitness_mie {p q : ℝ} (hq : 0 < q) (hpq : q < p) :
    HasChainArmWitness (ClusterConfig (PairPotential.mie p q)) :=
  hasChainArmWitness_clusterConfig (PairPotential.mie_one hpq) fun _ hr ↦
    PairPotential.mie_nonpos_of_ge_sqrt_two hq hpq hr

end PairAndChainArmWitnesses

/-! ### 5. Three-Atom Lennard--Jones Chain Witness $X_3$ -/

section ThreeAtomChain

private noncomputable def threeAtomEmb : Fin 3 ↪ EuclideanSpace ℝ (Fin 3) :=
  ⟨fun k ↦ !₂[(k : ℝ) + 1 / 2, 0, 0], fun k₁ k₂ h ↦ by
    have h0 : (!₂[(k₁ : ℝ) + 1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 =
        (!₂[(k₂ : ℝ) + 1 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 := congrArg (· 0) h
    rw [toLp_vec3_zero, toLp_vec3_zero] at h0
    have hk : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hk)⟩

@[simp]
private lemma threeAtomEmb_apply (k : Fin 3) :
    threeAtomEmb k = !₂[(k : ℝ) + 1 / 2, 0, 0] :=
  rfl

private lemma threeAtomEmb_dist (k₁ k₂ : Fin 3) :
    dist (threeAtomEmb k₁) (threeAtomEmb k₂) = |(k₁ : ℝ) - (k₂ : ℝ)| := by
  have hsq : dist (threeAtomEmb k₁) (threeAtomEmb k₂) ^ 2 = |(k₁ : ℝ) - (k₂ : ℝ)| ^ 2 := by
    rw [threeAtomEmb_apply, threeAtomEmb_apply, vec3_dist_sq, sq_abs]
    ring
  exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp hsq

private lemma threeAtomEmb_mem_unitLayer (k : Fin 3) :
    threeAtomEmb k ∈ unitLayer (1 + (k : ℤ)) := by
  rw [mem_unitLayer_iff, Int.cast_add, Int.cast_one, Int.cast_natCast, threeAtomEmb_apply,
    toLp_vec3_zero]
  constructor <;> linarith

/-- Three-atom collinear Lennard--Jones chain
$X_3 = \{(1/2, 0, 0), (3/2, 0, 0), (5/2, 0, 0)\}$ occupying unit slabs $L_1, L_2, L_3$ with
diameter $2$. -/
noncomputable def threeAtomChain : LennardJonesCluster where
  pts := Finset.univ.map threeAtomEmb
  pts_nonempty := ⟨threeAtomEmb 0, Finset.mem_map_of_mem _ (by simp)⟩
  minLayer := 1
  numLayers := 3
  numLayers_pos := by decide
  pts_subset_layers := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨k, _, rfl⟩
    exact ⟨k, threeAtomEmb_mem_unitLayer k⟩
  layer_nonempty := by
    intro k
    exact ⟨threeAtomEmb k, Finset.mem_map_of_mem _ (by simp), threeAtomEmb_mem_unitLayer k⟩
  oriented_xExtent := by
    have hSub : (threeAtomEmb 2) 0 - (threeAtomEmb 0) 0 = 2 := by
      rw [threeAtomEmb_apply, threeAtomEmb_apply, toLp_vec3_zero, toLp_vec3_zero]
      norm_num
    have hd := diam_eq_xExtent_of_forall_dist_le
      (pts := Finset.univ.map threeAtomEmb)
      (p := threeAtomEmb 0) (q := threeAtomEmb 2)
      (Finset.mem_map_of_mem _ (by simp))
      (Finset.mem_map_of_mem _ (by simp))
      (by linarith [hSub])
      (fun x hx y hy ↦ by
        rw [hSub]
        rcases Finset.mem_map.mp hx with ⟨k₁, _, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨k₂, _, rfl⟩
        rw [threeAtomEmb_dist, abs_le]
        have hk₁ : (k₁ : ℝ) ≤ 2 := by
          have hlt : (k₁ : ℕ) ≤ 2 := by omega
          exact_mod_cast hlt
        have hk₂ : (k₂ : ℝ) ≤ 2 := by
          have hlt : (k₂ : ℕ) ≤ 2 := by omega
          exact_mod_cast hlt
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) k₁],
          by linarith [Nat.cast_nonneg (α := ℝ) k₂]⟩)
    exact hd.1.trans hd.2.symm

/-- Unfolding identity for the point set of `threeAtomChain`. -/
theorem threeAtomChain_pts_def :
    threeAtomChain.pts =
      {!₂[(1 / 2 : ℝ), 0, 0], !₂[(3 / 2 : ℝ), 0, 0], !₂[(5 / 2 : ℝ), 0, 0]} := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  change Finset.univ.map threeAtomEmb = _
  rw [huniv]
  ext p
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, threeAtomEmb_apply]
  constructor
  · rintro ⟨k, rfl | rfl | rfl, rfl⟩
    · left; norm_num
    · right; left; norm_num
    · right; right; norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, by norm_num⟩
    · exact ⟨1, Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨2, Or.inr (Or.inr rfl), by norm_num⟩

/-- The three-atom chain `threeAtomChain` has occupied-layer span $3$. -/
theorem span_threeAtomChain : LayerSpace.span threeAtomChain = 3 := by
  rfl

/-- Every layer in `threeAtomChain` has population $1$. -/
theorem layerPop_threeAtomChain (k : Fin (LayerSpace.span threeAtomChain)) :
    LayerSpace.layerPop threeAtomChain k = 1 := by
  let k' : Fin 3 := k
  change (threeAtomChain.layerFinset k').card = 1
  have hf : threeAtomChain.layerFinset k' = {threeAtomEmb k'} := by
    ext p
    rw [ClusterConfig.mem_layerFinset_iff, Finset.mem_singleton]
    change (p ∈ Finset.univ.map threeAtomEmb ∧ p ∈ unitLayer (1 + (k' : ℤ))) ↔ p = threeAtomEmb k'
    constructor
    · rintro ⟨hp, hL⟩
      rcases Finset.mem_map.mp hp with ⟨k₀, _, rfl⟩
      have heq := eq_of_mem_unitLayer (threeAtomEmb_mem_unitLayer k₀) hL
      have hk₀ : k₀ = k' := Fin.ext (by omega)
      subst hk₀
      rfl
    · rintro rfl
      exact ⟨Finset.mem_map_of_mem _ (Finset.mem_univ k'), threeAtomEmb_mem_unitLayer k'⟩
  rw [hf, Finset.card_singleton]

/-- Exact Lennard--Jones energy $E(X_3) = 2 V_{\mathrm{LJ}}(1) + V_{\mathrm{LJ}}(2) = -8319 / 4096$
of the three-atom chain. -/
theorem energy_threeAtomChain : LayerSpace.energy threeAtomChain = -8319 / 4096 := by
  change PairPotential.clusterEnergy PairPotential.lennardJones
    (Finset.univ.map threeAtomEmb) = -8319 / 4096
  rw [PairPotential.clusterEnergy_map_fin_eq_sum_Ioi, Fin.sum_univ_three]
  have hIoi0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hIoi2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [hIoi0, hIoi1, hIoi2, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
  simp only [threeAtomEmb_dist, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one,
    Fin.val_two, Nat.cast_ofNat]
  rw [show |(0 : ℝ) - 1| = 1 by norm_num, show |(0 : ℝ) - 2| = 2 by norm_num,
    show |(1 : ℝ) - 2| = 1 by norm_num, PairPotential.lennardJones_one,
    PairPotential.lennardJones_two]
  norm_num

/-- Every separable bilinear layer relaxation valid on `LennardJonesCluster` satisfies
$3\gamma + 8319 / 4096 \le 2\kappa(1) + \kappa(2)$. -/
theorem two_mul_kernel_one_add_kernel_two_ge (R : BilinearLayerRelaxation)
    (hR : R.IsLowerBoundOn LennardJonesCluster) :
    3 * R.singletonCost + 8319 / 4096 ≤ 2 * R.kernel 1 + R.kernel 2 := by
  have hle := hR.relaxationEnergy_le threeAtomChain
  rw [energy_threeAtomChain] at hle
  have hpop : (fun k : Fin 3 ↦ LayerSpace.layerPop threeAtomChain k) = fun _ : Fin 3 ↦ 1 := by
    funext k
    exact layerPop_threeAtomChain k
  change R.relaxationEnergy (fun k : Fin 3 ↦ LayerSpace.layerPop threeAtomChain k) ≤
    -8319 / 4096 at hle
  rw [hpop, R.relaxationEnergy_allOnes 3, R.allOnesCoupling_three] at hle
  norm_num at hle
  linarith

end ThreeAtomChain

/-! ### 6. Conservative Lennard--Jones Bilinear Layer Relaxation -/

section ConservativeRelaxation

/-- Conservative Lennard--Jones separable bilinear layer relaxation with singleton cost `γ`
($g(1) = \gamma$, $g(n) = -\binom{n}{2}$ for $n \ge 2$) and conservative slab kernel
($\kappa(1) = 1$, $\kappa(d) = -V_{\mathrm{LJ}}(d - 1)$ for $d \ge 2$). -/
noncomputable def conservativeLJRelaxation (γ : ℝ) : BilinearLayerRelaxation where
  layerCost n := if n = 1 then γ else -((n : ℝ) * ((n : ℝ) - 1)) / 2
  kernel d :=
    if d = 0 then 0 else if d = 1 then 1 else -PairPotential.lennardJones ((d - 1 : ℕ) : ℝ)
  kernel_nonneg d hd := by
    have hd0 : d ≠ 0 := by omega
    rcases eq_or_ne d 1 with rfl | hd1
    · simp
    · simp only [hd0, hd1, ↓reduceIte]
      have hge1 : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        have hnat : 1 ≤ d - 1 := by omega
        exact_mod_cast hnat
      linarith [PairPotential.lennardJones_neg_of_ge_one hge1]

/-- Unfolding identity for `(conservativeLJRelaxation γ).layerCost`. -/
theorem layerCost_conservativeLJRelaxation (γ : ℝ) (n : ℕ) :
    (conservativeLJRelaxation γ).layerCost n =
      if n = 1 then γ else -((n : ℝ) * ((n : ℝ) - 1)) / 2 := by
  rfl

/-- Unfolding identity for `(conservativeLJRelaxation γ).kernel`. -/
theorem kernel_conservativeLJRelaxation (γ : ℝ) (d : ℕ) :
    (conservativeLJRelaxation γ).kernel d =
      if d = 0 then 0
      else if d = 1 then 1
      else -PairPotential.lennardJones ((d - 1 : ℕ) : ℝ) := by
  rfl

/-- The singleton-layer cost of `conservativeLJRelaxation γ` is `γ`. -/
@[simp, grind =]
theorem singletonCost_conservativeLJRelaxation (γ : ℝ) :
    (conservativeLJRelaxation γ).singletonCost = γ := by
  simp [BilinearLayerRelaxation.singletonCost_def, layerCost_conservativeLJRelaxation]

/-- At `γ = 0`, `conservativeLJRelaxation 0` is normalized. -/
theorem isNormalized_conservativeLJRelaxation_zero :
    (conservativeLJRelaxation 0).IsNormalized := by
  rw [BilinearLayerRelaxation.isNormalized_iff, singletonCost_conservativeLJRelaxation]

/-- The nearest-layer kernel value of `conservativeLJRelaxation γ` equals `1`. -/
@[simp, grind =]
theorem kernel_one_conservativeLJRelaxation (γ : ℝ) :
    (conservativeLJRelaxation γ).kernel 1 = 1 := by
  simp [kernel_conservativeLJRelaxation]

/-- For every nonpositive singleton cost $\gamma \le 0$, `conservativeLJRelaxation γ` is a valid
lower bound on `LennardJonesCluster`. -/
theorem isLowerBoundOn_conservativeLJRelaxation {γ : ℝ} (hγ : γ ≤ 0) :
    (conservativeLJRelaxation γ).IsLowerBoundOn LennardJonesCluster := by
  rw [BilinearLayerRelaxation.isLowerBoundOn_iff]
  intro X
  change (conservativeLJRelaxation γ).relaxationEnergy (fun k ↦ (X.layerFinset k).card) ≤
    PairPotential.clusterEnergy PairPotential.lennardJones X.pts
  rw [BilinearLayerRelaxation.relaxationEnergy_def, ← X.biUnion_layerFinset_eq_pts,
    PairPotential.clusterEnergy_biUnion_fin X.pairwiseDisjoint_layerFinset]
  have hIntra : ∀ k : Fin X.numLayers,
      (conservativeLJRelaxation γ).layerCost (X.layerFinset k).card ≤
        PairPotential.clusterEnergy PairPotential.lennardJones (X.layerFinset k) := by
    intro k
    rw [layerCost_conservativeLJRelaxation]
    split_ifs with hc1
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
      rw [hp, PairPotential.clusterEnergy_singleton]
      exact hγ
    · have hbound := PairPotential.mul_choose_two_le_clusterEnergy
        (X := X.layerFinset k) (V := PairPotential.lennardJones) (c := -1)
        (fun x _ y _ _ ↦ PairPotential.neg_one_le_lennardJones (dist x y))
      linarith
  have hInter : ∀ (i : Fin X.numLayers), ∀ j ∈ Finset.Ioi i,
      -((conservativeLJRelaxation γ).kernel ((j : ℕ) - (i : ℕ)) *
          ((X.layerFinset i).card : ℝ) * ((X.layerFinset j).card : ℝ)) ≤
        ∑ x ∈ X.layerFinset i, ∑ y ∈ X.layerFinset j,
          PairPotential.lennardJones (dist x y) := by
    intro i j hj
    have hlt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    have hPoint : ∀ x ∈ X.layerFinset i, ∀ y ∈ X.layerFinset j,
        -(conservativeLJRelaxation γ).kernel ((j : ℕ) - (i : ℕ)) ≤
          PairPotential.lennardJones (dist x y) := by
      intro x hx y hy
      rw [kernel_conservativeLJRelaxation]
      have hd0 : (j : ℕ) - (i : ℕ) ≠ 0 := by omega
      rcases eq_or_ne ((j : ℕ) - (i : ℕ)) 1 with hd1 | hd_ge2
      · simp only [hd1, ↓reduceIte]
        exact PairPotential.neg_one_le_lennardJones (dist x y)
      · simp only [hd0, hd_ge2, ↓reduceIte, neg_neg]
        have hij2 : (i : ℕ) + 2 ≤ (j : ℕ) := by omega
        have hxL := (X.mem_layerFinset_iff.mp hx).2
        have hyL := (X.mem_layerFinset_iff.mp hy).2
        have hdist_gt := sub_lt_dist_of_mem_unitLayer hxL hyL hij2
        have hsub_eq : (j : ℕ) - (i : ℕ) - 1 = (j : ℕ) - (i : ℕ) - 1 := rfl
        have hge1 : (1 : ℝ) ≤ (((j : ℕ) - (i : ℕ) - 1 : ℕ) : ℝ) := by
          have hnat : 1 ≤ (j : ℕ) - (i : ℕ) - 1 := by omega
          exact_mod_cast hnat
        have hanti := PairPotential.antitoneOn_neg_lennardJones
          (Set.mem_Ici.mpr hge1)
          (Set.mem_Ici.mpr (hge1.trans hdist_gt.le))
          hdist_gt.le
        dsimp only at hanti
        linarith
    calc
      -((conservativeLJRelaxation γ).kernel ((j : ℕ) - (i : ℕ)) *
          ((X.layerFinset i).card : ℝ) * ((X.layerFinset j).card : ℝ)) =
          ∑ _x ∈ X.layerFinset i, ∑ _y ∈ X.layerFinset j,
            (-(conservativeLJRelaxation γ).kernel ((j : ℕ) - (i : ℕ))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ ∑ x ∈ X.layerFinset i, ∑ y ∈ X.layerFinset j,
            PairPotential.lennardJones (dist x y) :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hPoint x hx y hy
  have hIntraSum :
      (∑ k : Fin X.numLayers, (conservativeLJRelaxation γ).layerCost (X.layerFinset k).card) ≤
        ∑ k : Fin X.numLayers, PairPotential.clusterEnergy PairPotential.lennardJones
          (X.layerFinset k) :=
    Finset.sum_le_sum fun k _ ↦ hIntra k
  have hInterSum :
      -(∑ i : Fin X.numLayers, ∑ j ∈ Finset.Ioi i,
          (conservativeLJRelaxation γ).kernel ((j : ℕ) - (i : ℕ)) *
            ((X.layerFinset i).card : ℝ) * ((X.layerFinset j).card : ℝ)) ≤
        ∑ i : Fin X.numLayers, ∑ j ∈ Finset.Ioi i,
          ∑ x ∈ X.layerFinset i, ∑ y ∈ X.layerFinset j,
            PairPotential.lennardJones (dist x y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j hj ↦ hInter i j hj
  linarith

end ConservativeRelaxation

end Papers.arxiv_2607_12134
