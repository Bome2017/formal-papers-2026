module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Poojan Shah, "Noisy k-means++ is Not too
   Noisy", arXiv:2608.02318, https://arxiv.org/abs/2608.02318. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Core Definitions for Noisy $k$-Means++

Core Euclidean $k$-means objective, optimal $k$-means cost and cluster partitions, noisy
$D^2$-sampling distributions, harmonic numbers, and bounded supermartingales for
Poojan Shah, *"Noisy $k$-means++ is Not too Noisy"* (`arXiv:2608.02318`).

## Main definitions

- `pointCost`, `kmeansCost`, `centroid`, `optCost`: Euclidean $k$-means objective $\varphi(X, C)$,
  cluster centroid $\mu(A)$, and optimal cost $\mathrm{OPT}_k(X)$.
- `IsOptimalPartition`: optimal $k$-cluster partition of $X$ achieving $\mathrm{OPT}_k(X)$.
- `noiseRatio`: multiplicative noise ratio $r = (1 + \varepsilon) / (1 - \varepsilon)$.
- `uniformDist`, `d2Prob`, `IsNoisyDist`: uniform, exact $D^2$, and $\varepsilon$-noisy
  distributions on a finite Euclidean dataset $X$.
- `harmonicNum`: $k$-th harmonic number $\mathcal{H}_k = \sum_{m=1}^k 1/m$.
- `IsBoundedSupermartingale`: bounded supermartingale with respect to a filtration
  (`main.tex:222-230`).

## Main results

- `kmeansCost_singleton_eq_centroid_add`: Euclidean bias–variance identity
  $\varphi(A, \{y\}) = \varphi(A, \{\mu(A)\}) + |A| \cdot \|y - \mu(A)\|^2$.
- `exists_optimal_partition`: existence of an optimal $k$-cluster partition of $X$ for
  $1 \le k \le |X|$.
- `noiseRatio_pow_four_le`: $((1 + \varepsilon)/(1 - \varepsilon))^4 \le 1 + 160\varepsilon$ for
  $0 \le \varepsilon \le 1/2$.
- `bounded_supermartingale_tower`: tower property of bounded supermartingales
  (Lemma `lem:tower`, `main.tex:232-238`).
-/

public section

namespace Papers.arxiv_2608_02318

open MeasureTheory
open scoped BigOperators

section KMeans

variable {d : ℕ}

/-- Pointwise $k$-means cost $\varphi(x, C) = \min_{c \in C} \|x - c\|^2$, defaulting to `0`
when `C` is empty. -/
noncomputable def pointCost (x : EuclideanSpace ℝ (Fin d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if hC : C.Nonempty then C.inf' hC (fun c ↦ ‖x - c‖ ^ 2) else 0

/-- $k$-means cost $\varphi(X, C) = \sum_{x \in X} \min_{c \in C} \|x - c\|^2$. -/
noncomputable def kmeansCost (X C : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ x ∈ X, pointCost x C

/-- Centroid $\mu(A) = |A|^{-1} \sum_{x \in A} x$ of a finite point set $A \subset \mathbb{R}^d$. -/
noncomputable def centroid (A : Finset (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  (A.card : ℝ)⁻¹ • ∑ x ∈ A, x

/-- Optimal $k$-means cost $\mathrm{OPT}_k(X) = \inf_{|C| = k} \varphi(X, C)$. -/
noncomputable def optCost (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k ∧ kmeansCost X C = v}

/-- `A` is an optimal $k$-cluster partition of `X` into nonempty pairwise disjoint clusters
satisfying $\mathrm{OPT}_k(X) = \sum_{\nu \in [k]} \mathrm{OPT}_1(A_\nu)$. -/
structure IsOptimalPartition (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ)
    (A : Fin k → Finset (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- Every optimal cluster $A_\nu$ is nonempty. -/
  nonempty : ∀ ν, (A ν).Nonempty
  /-- Distinct optimal clusters are disjoint. -/
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (A i) (A j))
  /-- The optimal clusters cover $X$. -/
  biUnion_eq : Finset.univ.biUnion A = X
  /-- Optimal $k$-means cost equals the sum of optimal $1$-means costs. -/
  cost_eq : optCost X k = ∑ ν : Fin k, optCost (A ν) 1

theorem pointCost_eq_inf' (x : EuclideanSpace ℝ (Fin d))
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    pointCost x C = C.inf' hC (fun c ↦ ‖x - c‖ ^ 2) := by
  simp [pointCost, hC]

@[simp]
theorem pointCost_empty (x : EuclideanSpace ℝ (Fin d)) :
    pointCost x ∅ = 0 := by
  simp [pointCost]

@[simp]
theorem pointCost_singleton (x c : EuclideanSpace ℝ (Fin d)) :
    pointCost x {c} = ‖x - c‖ ^ 2 := by
  simp [pointCost]

theorem pointCost_nonneg (x : EuclideanSpace ℝ (Fin d))
    (C : Finset (EuclideanSpace ℝ (Fin d))) :
    0 ≤ pointCost x C := by
  by_cases hC : C.Nonempty
  · rw [pointCost_eq_inf' x hC]
    exact Finset.le_inf' hC _ fun c _ ↦ sq_nonneg _
  · simp [pointCost, hC]

theorem pointCost_le (x : EuclideanSpace ℝ (Fin d))
    {C : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ C) :
    pointCost x C ≤ ‖x - c‖ ^ 2 := by
  have hC : C.Nonempty := ⟨c, hc⟩
  rw [pointCost_eq_inf' x hC]
  exact Finset.inf'_le (fun c' ↦ ‖x - c'‖ ^ 2) hc

theorem exists_mem_pointCost_eq (x : EuclideanSpace ℝ (Fin d))
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    ∃ c ∈ C, pointCost x C = ‖x - c‖ ^ 2 := by
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hC (fun c ↦ ‖x - c‖ ^ 2)
  exact ⟨c, hc, by rw [pointCost_eq_inf' x hC, hmin]⟩

theorem pointCost_eq_zero_of_mem {x : EuclideanSpace ℝ (Fin d)}
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hx : x ∈ C) :
    pointCost x C = 0 := by
  apply le_antisymm _ (pointCost_nonneg x C)
  simpa using pointCost_le x hx

theorem pointCost_pos_of_not_mem {x : EuclideanSpace ℝ (Fin d)}
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) (hx : x ∉ C) :
    0 < pointCost x C := by
  obtain ⟨c, hc, hEq⟩ := exists_mem_pointCost_eq x hC
  rw [hEq]
  have hne : x - c ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx (h ▸ hc))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

theorem pointCost_anti (x : EuclideanSpace ℝ (Fin d))
    {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin d))} (hC₁ : C₁.Nonempty) (hsub : C₁ ⊆ C₂) :
    pointCost x C₂ ≤ pointCost x C₁ := by
  have hC₂ : C₂.Nonempty := hC₁.mono hsub
  rw [pointCost_eq_inf' x hC₁, pointCost_eq_inf' x hC₂]
  exact Finset.inf'_mono (fun c ↦ ‖x - c‖ ^ 2) hsub hC₁

theorem pointCost_triangle (x y : EuclideanSpace ℝ (Fin d))
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C.Nonempty) :
    pointCost x C ≤ 2 * ‖x - y‖ ^ 2 + 2 * pointCost y C := by
  obtain ⟨c, hc, hy⟩ := exists_mem_pointCost_eq y hC
  have h1 : pointCost x C ≤ ‖x - c‖ ^ 2 := pointCost_le x hc
  have htri : ‖x - c‖ ≤ ‖x - y‖ + ‖y - c‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - c)
  have hsq : ‖x - c‖ ^ 2 ≤ (‖x - y‖ + ‖y - c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : (‖x - y‖ + ‖y - c‖) ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y - c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x - y‖ - ‖y - c‖)]
  linarith

theorem kmeansCost_eq_sum (X C : Finset (EuclideanSpace ℝ (Fin d))) :
    kmeansCost X C = ∑ x ∈ X, pointCost x C := by rfl

theorem centroid_eq (A : Finset (EuclideanSpace ℝ (Fin d))) :
    centroid A = (A.card : ℝ)⁻¹ • ∑ x ∈ A, x := by rfl

@[simp]
theorem kmeansCost_empty_left (C : Finset (EuclideanSpace ℝ (Fin d))) :
    kmeansCost ∅ C = 0 := by
  simp [kmeansCost]

@[simp]
theorem kmeansCost_empty_right (X : Finset (EuclideanSpace ℝ (Fin d))) :
    kmeansCost X ∅ = 0 := by
  simp [kmeansCost]

theorem kmeansCost_singleton_right (X : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    kmeansCost X {c} = ∑ x ∈ X, ‖x - c‖ ^ 2 := by
  simp [kmeansCost]

theorem kmeansCost_nonneg (X C : Finset (EuclideanSpace ℝ (Fin d))) :
    0 ≤ kmeansCost X C :=
  Finset.sum_nonneg fun x _ ↦ pointCost_nonneg x C

theorem kmeansCost_anti (X : Finset (EuclideanSpace ℝ (Fin d)))
    {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin d))} (hC₁ : C₁.Nonempty) (hsub : C₁ ⊆ C₂) :
    kmeansCost X C₂ ≤ kmeansCost X C₁ :=
  Finset.sum_le_sum fun x _ ↦ pointCost_anti x hC₁ hsub

theorem kmeansCost_mono_left {X₁ X₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hsub : X₁ ⊆ X₂) (C : Finset (EuclideanSpace ℝ (Fin d))) :
    kmeansCost X₁ C ≤ kmeansCost X₂ C :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ pointCost_nonneg x C

theorem kmeansCost_union_disjoint {X₁ X₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint X₁ X₂) (C : Finset (EuclideanSpace ℝ (Fin d))) :
    kmeansCost (X₁ ∪ X₂) C = kmeansCost X₁ C + kmeansCost X₂ C :=
  Finset.sum_union hdisj

theorem kmeansCost_biUnion {ι : Type*} (s : Finset ι)
    (A : ι → Finset (EuclideanSpace ℝ (Fin d)))
    (hdisj : (s : Set ι).PairwiseDisjoint A) (C : Finset (EuclideanSpace ℝ (Fin d))) :
    kmeansCost (s.biUnion A) C = ∑ i ∈ s, kmeansCost (A i) C :=
  Finset.sum_biUnion hdisj

theorem kmeansCost_pos_of_card_lt {X C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC : C.Nonempty) (hlt : C.card < X.card) :
    0 < kmeansCost X C := by
  have hnot : ¬ X ⊆ C := fun hsub ↦ not_le_of_gt hlt (Finset.card_le_card hsub)
  obtain ⟨x, hxX, hxC⟩ := Finset.not_subset.mp hnot
  exact Finset.sum_pos' (fun y _ ↦ pointCost_nonneg y C)
    ⟨x, hxX, pointCost_pos_of_not_mem hC hxC⟩

/-- Euclidean bias–variance identity: for any nonempty finite set $A \subset \mathbb{R}^d$ and
point $y \in \mathbb{R}^d$,
$\varphi(A, \{y\}) = \varphi(A, \{\mu(A)\}) + |A| \cdot \|y - \mu(A)\|^2$. -/
theorem kmeansCost_singleton_eq_centroid_add {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : A.Nonempty) (y : EuclideanSpace ℝ (Fin d)) :
    kmeansCost A {y} =
      kmeansCost A {centroid A} + (A.card : ℝ) * ‖y - centroid A‖ ^ 2 := by
  classical
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  have hsum_zero : ∑ x ∈ A, (x - centroid A) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, centroid,
      smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]
  have hcross : ∑ x ∈ A, inner ℝ (x - centroid A) (centroid A - y) = 0 := by
    rw [← sum_inner, hsum_zero, inner_zero_left]
  have hterm : ∀ x ∈ A,
      ‖x - y‖ ^ 2 = ‖x - centroid A‖ ^ 2 +
        2 * inner ℝ (x - centroid A) (centroid A - y) + ‖y - centroid A‖ ^ 2 := by
    intro x _
    have hsplit : x - y = (x - centroid A) + (centroid A - y) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev (centroid A) y]
  rw [kmeansCost_singleton_right, kmeansCost_singleton_right]
  calc
    ∑ x ∈ A, ‖x - y‖ ^ 2
        = ∑ x ∈ A, (‖x - centroid A‖ ^ 2 +
            2 * inner ℝ (x - centroid A) (centroid A - y) + ‖y - centroid A‖ ^ 2) :=
          Finset.sum_congr rfl hterm
    _ = (∑ x ∈ A, ‖x - centroid A‖ ^ 2) +
          2 * (∑ x ∈ A, inner ℝ (x - centroid A) (centroid A - y)) +
          ∑ _x ∈ A, ‖y - centroid A‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ x ∈ A, ‖x - centroid A‖ ^ 2) + (A.card : ℝ) * ‖y - centroid A‖ ^ 2 := by
          rw [hcross, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- Average single-center cost of sampling uniformly from a cluster $A$:
$\frac{1}{|A|} \sum_{y \in A} \varphi(A, \{y\}) = 2 \varphi(A, \{\mu(A)\})$. -/
theorem sum_kmeansCost_singleton_eq_two_mul {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : A.Nonempty) :
    ∑ y ∈ A, kmeansCost A {y} = 2 * (A.card : ℝ) * kmeansCost A {centroid A} := by
  have hsum : ∑ y ∈ A, kmeansCost A {y} =
      ∑ y ∈ A, (kmeansCost A {centroid A} + (A.card : ℝ) * ‖y - centroid A‖ ^ 2) :=
    Finset.sum_congr rfl fun y _ ↦ kmeansCost_singleton_eq_centroid_add hA y
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← kmeansCost_singleton_right]
  ring

theorem optCost_nonneg (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    0 ≤ optCost X k := by
  apply Real.sInf_nonneg
  rintro v ⟨C, -, rfl⟩
  exact kmeansCost_nonneg X C

theorem optCost_le_of_card_eq {X C : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hC : C.card = k) :
    optCost X k ≤ kmeansCost X C := by
  apply csInf_le
  · exact ⟨0, by rintro v ⟨C', -, rfl⟩; exact kmeansCost_nonneg X C'⟩
  · exact ⟨C, hC, rfl⟩

/-- Lower-bound criterion for `optCost`: if $k \le |X|$ and every $k$-point center set has cost
at least $b$, then $b \le \mathrm{OPT}_k(X)$. -/
theorem le_optCost_of_forall_card_eq {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ} {b : ℝ}
    (hkk : k ≤ X.card) (h : ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = k →
      b ≤ kmeansCost X C) :
    b ≤ optCost X k := by
  apply le_csInf
  · obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq hkk
    exact ⟨kmeansCost X C, C, hC, rfl⟩
  · rintro v ⟨C, hC, rfl⟩
    exact h C hC

/-- Optimal $1$-means cost of a nonempty finite set is attained at its centroid. -/
theorem optCost_one_eq_centroid {A : Finset (EuclideanSpace ℝ (Fin d))} (hA : A.Nonempty) :
    optCost A 1 = kmeansCost A {centroid A} := by
  apply le_antisymm
  · exact optCost_le_of_card_eq (Finset.card_singleton (centroid A))
  · apply le_csInf
    · exact ⟨kmeansCost A {centroid A}, {centroid A}, Finset.card_singleton _, rfl⟩
    · rintro v ⟨C, hC, rfl⟩
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hC
      rw [kmeansCost_singleton_eq_centroid_add hA y]
      have hnn : 0 ≤ (A.card : ℝ) * ‖y - centroid A‖ ^ 2 :=
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      linarith

/-- For any finite set $X$ and partition `A : Fin k → Finset _` of $X$ with $k \le |X|$,
$\mathrm{OPT}_k(X) \le \sum_{\nu} \varphi(A_\nu, \{\mu(A_\nu)\})$. -/
private theorem optCost_le_sum_partition {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hkk : k ≤ X.card) (A : Fin k → Finset (EuclideanSpace ℝ (Fin d)))
    (hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hunion : Finset.univ.biUnion A = X) :
    optCost X k ≤ ∑ ν : Fin k, kmeansCost (A ν) {centroid (A ν)} := by
  classical
  let C0 : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Finset.univ.filter fun ν : Fin k ↦ (A ν).Nonempty).image fun ν ↦ centroid (A ν)
  have hC0_le : C0.card ≤ k := by
    calc
      C0.card ≤ (Finset.univ.filter fun ν : Fin k ↦ (A ν).Nonempty).card :=
        Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Fintype.card_fin k
  have hdiff_le : k - C0.card ≤ (X \ C0).card := by
    have h1 : X.card ≤ (X \ C0).card + C0.card := by
      calc
        X.card ≤ (X ∪ C0).card := Finset.card_le_card Finset.subset_union_left
        _ = (X \ C0).card + C0.card := by
          rw [← Finset.sdiff_union_self_eq_union,
            Finset.card_union_of_disjoint disjoint_sdiff_self_left]
    omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hdiff_le
  have hPdisj : Disjoint C0 P :=
    Disjoint.mono_right hPsub disjoint_sdiff_self_right
  let C : Finset (EuclideanSpace ℝ (Fin d)) := C0 ∪ P
  have hCcard : C.card = k := by
    rw [Finset.card_union_of_disjoint hPdisj, hPcard]
    omega
  have hle : optCost X k ≤ kmeansCost X C := optCost_le_of_card_eq hCcard
  have hsplit : kmeansCost X C = ∑ ν : Fin k, kmeansCost (A ν) C := by
    rw [← hunion, kmeansCost_biUnion]
    intro i _ j _ hij
    exact hdisj hij
  rw [hsplit] at hle
  refine le_trans hle (Finset.sum_le_sum fun ν _ ↦ ?_)
  by_cases hne : (A ν).Nonempty
  · have hmem : centroid (A ν) ∈ C :=
      Finset.mem_union_left P (Finset.mem_image.mpr
        ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
    exact kmeansCost_anti (A ν) (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr hmem)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Moving one point out of a cluster into an empty cluster cannot increase the sum of
within-cluster centroid costs. -/
private theorem move_point_to_empty_cluster_le {k : ℕ}
    {A : Fin k → Finset (EuclideanSpace ℝ (Fin d))} {i₀ i₁ : Fin k}
    (hne_idx : i₀ ≠ i₁) (hempty : A i₀ = ∅) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let B : Fin k → Finset (EuclideanSpace ℝ (Fin d)) :=
      fun i ↦ if i = i₀ then {x₀} else if i = i₁ then (A i₁).erase x₀ else A i
    ∑ i : Fin k, kmeansCost (B i) {centroid (B i)} ≤
      ∑ i : Fin k, kmeansCost (A i) {centroid (A i)} := by
  classical
  intro B
  have hB0 : kmeansCost (B i₀) {centroid (B i₀)} = 0 := by
    have hBi0 : B i₀ = {x₀} := by simp [B]
    rw [hBi0]
    have hcent : centroid ({x₀} : Finset (EuclideanSpace ℝ (Fin d))) = x₀ := by
      simp [centroid]
    rw [hcent, kmeansCost_singleton_right]
    simp
  have hA0 : kmeansCost (A i₀) {centroid (A i₀)} = 0 := by
    rw [hempty, kmeansCost_empty_left]
  have hB1 : kmeansCost (B i₁) {centroid (B i₁)} ≤
      kmeansCost (A i₁) {centroid (A i₁)} := by
    have hBi1 : B i₁ = (A i₁).erase x₀ := by
      change (if i₁ = i₀ then {x₀} else if i₁ = i₁ then (A i₁).erase x₀ else A i₁) = _
      simp [hne_idx.symm]
    rw [hBi1]
    by_cases hne : ((A i₁).erase x₀).Nonempty
    · have h1 : kmeansCost ((A i₁).erase x₀) {centroid ((A i₁).erase x₀)} ≤
          kmeansCost ((A i₁).erase x₀) {centroid (A i₁)} := by
        rw [← optCost_one_eq_centroid hne]
        exact optCost_le_of_card_eq (Finset.card_singleton _)
      exact le_trans h1 (kmeansCost_mono_left (Finset.erase_subset x₀ (A i₁)) _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, kmeansCost_empty_left]
      exact kmeansCost_nonneg _ _
  have hother : ∀ i : Fin k, i ≠ i₀ → i ≠ i₁ → B i = A i := by
    intro i h1 h2; simp [B, h1, h2]
  have hsum_B : ∑ i : Fin k, kmeansCost (B i) {centroid (B i)} =
      kmeansCost (B i₀) {centroid (B i₀)} + kmeansCost (B i₁) {centroid (B i₁)} +
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, kmeansCost (B i) {centroid (B i)} := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi1_mem : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hi1_mem, add_assoc]
  have hsum_A : ∑ i : Fin k, kmeansCost (A i) {centroid (A i)} =
      kmeansCost (A i₀) {centroid (A i₀)} + kmeansCost (A i₁) {centroid (A i₁)} +
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, kmeansCost (A i) {centroid (A i)} := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi1_mem : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hi1_mem, add_assoc]
  have htail :
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁, kmeansCost (B i) {centroid (B i)} =
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁, kmeansCost (A i) {centroid (A i)} := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [hother i hi0 hi1]
  linarith

/-- Given any partition of `X` into `k` pairwise disjoint clusters (possibly with empty parts)
when `k ≤ X.card`, we can eliminate all empty parts without increasing the centroid cost. -/
private theorem exists_nonempty_partition_le {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hkk : k ≤ X.card) :
    ∀ n : ℕ, ∀ A : Fin k → Finset (EuclideanSpace ℝ (Fin d)),
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
      Finset.univ.biUnion A = X →
      (Finset.univ.filter fun i : Fin k ↦ A i = ∅).card ≤ n →
      ∃ B : Fin k → Finset (EuclideanSpace ℝ (Fin d)),
        (∀ i, (B i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
        Finset.univ.biUnion B = X ∧
        ∑ i : Fin k, kmeansCost (B i) {centroid (B i)} ≤
          ∑ i : Fin k, kmeansCost (A i) {centroid (A i)} := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hdisj hunion hcnt
    refine ⟨A, ?_, hdisj, hunion, le_rfl⟩
    intro i
    by_contra hne
    have hempty : A i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hpos : 0 < (Finset.univ.filter fun j : Fin k ↦ A j = ∅).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hempty⟩⟩
    omega
  | succ n ih =>
    intro A hdisj hunion hcnt
    by_cases hall : ∀ i : Fin k, (A i).Nonempty
    · exact ⟨A, hall, hdisj, hunion, le_rfl⟩
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hcard_sum : ∑ i : Fin k, (A i).card = X.card := by
        rw [← hunion, Finset.card_biUnion]
        intro i _ j _ hij
        exact hdisj hij
      have hex_ge2 : ∃ i₁ : Fin k, 2 ≤ (A i₁).card := by
        by_contra hlt2
        push Not at hlt2
        have hsum_le : ∑ i : Fin k, (A i).card ≤ k - 1 := by
          have hle1 : ∀ i ∈ Finset.univ.erase i₀, (A i).card ≤ 1 := by
            intro i _; have := hlt2 i; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, Finset.card_empty, zero_add]
          calc
            ∑ i ∈ Finset.univ.erase i₀, (A i).card ≤
                ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_le_sum hle1
            _ = (Finset.univ.erase i₀).card := by simp
            _ = k - 1 := by simp
        have hkpos : 0 < k := Fin.pos i₀
        omega
      obtain ⟨i₁, hi₁_card⟩ := hex_ge2
      have hne_idx : i₀ ≠ i₁ := by
        rintro rfl; rw [hi₀, Finset.card_empty] at hi₁_card; omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < (A i₁).card)
      let B : Fin k → Finset (EuclideanSpace ℝ (Fin d)) :=
        fun i ↦ if i = i₀ then {x₀} else if i = i₁ then (A i₁).erase x₀ else A i
      have hBi0 : B i₀ = {x₀} := by simp [B]
      have hBi1 : B i₁ = (A i₁).erase x₀ := by
        change (if i₁ = i₀ then {x₀} else if i₁ = i₁ then (A i₁).erase x₀ else A i₁) = _
        simp [hne_idx.symm]
      have hBother : ∀ r, r ≠ i₀ → r ≠ i₁ → B r = A r := fun r h1 h2 ↦ by simp [B, h1, h2]
      have hBdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
        intro i j hij
        have hsub : ∀ r, r ≠ i₀ → B r ⊆ A r := by
          intro r hr
          by_cases hr1 : r = i₁
          · rw [hr1, hBi1]; exact Finset.erase_subset _ _
          · rw [hBother r hr hr1]
        by_cases hi : i = i₀
        · rw [hi, hBi0]
          have hj0 : j ≠ i₀ := fun h ↦ hij (hi.trans h.symm)
          by_cases hj1 : j = i₁
          · rw [hj1, hBi1]
            exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x₀ (A i₁))
          · rw [hBother j hj0 hj1]
            exact Finset.disjoint_singleton_left.mpr fun hmem ↦
              Finset.disjoint_left.mp (hdisj (Ne.symm hj1)) hx₀ hmem
        · by_cases hj : j = i₀
          · rw [hj, hBi0]
            by_cases hi1 : i = i₁
            · rw [hi1, hBi1]
              exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase x₀ (A i₁))
            · rw [hBother i hi hi1]
              exact Finset.disjoint_singleton_right.mpr fun hmem ↦
                Finset.disjoint_left.mp (hdisj (Ne.symm hi1)) hx₀ hmem
          · exact (hdisj hij).mono (hsub i hi) (hsub j hj)
      have hBunion : Finset.univ.biUnion B = X := by
        rw [← hunion]
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          by_cases h1 : i = i₀
          · rw [h1, hBi0, Finset.mem_singleton] at hi
            exact ⟨i₁, hi ▸ hx₀⟩
          · by_cases h2 : i = i₁
            · rw [h2, hBi1] at hi
              exact ⟨i₁, Finset.mem_of_mem_erase hi⟩
            · rw [hBother i h1 h2] at hi
              exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩
          by_cases h2 : i = i₁
          · rw [h2] at hi
            by_cases hx : x = x₀
            · exact ⟨i₀, by rw [hBi0, hx]; exact Finset.mem_singleton_self _⟩
            · exact ⟨i₁, by rw [hBi1]; exact Finset.mem_erase.mpr ⟨hx, hi⟩⟩
          · have h1 : i ≠ i₀ := by rintro rfl; simp [hi₀] at hi
            exact ⟨i, by rw [hBother i h1 h2]; exact hi⟩
      have hBempty_ssub : (Finset.univ.filter fun i : Fin k ↦ B i = ∅) ⊂
          (Finset.univ.filter fun i : Fin k ↦ A i = ∅) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_cases h1 : i = i₀
          · exfalso
            rw [h1, hBi0] at hi
            exact Finset.singleton_ne_empty x₀ hi.2
          · by_cases h2 : i = i₁
            · exfalso
              have hcard_er : ((A i₁).erase x₀).card = (A i₁).card - 1 :=
                Finset.card_erase_of_mem hx₀
              rw [h2, hBi1] at hi
              rw [hi.2, Finset.card_empty] at hcard_er
              omega
            · rw [hBother i h1 h2] at hi
              exact hi.2
        · intro heq
          have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ A i = ∅) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
          rw [← heq, Finset.mem_filter, hBi0] at hmem
          exact Finset.singleton_ne_empty x₀ hmem.2
      have hBcnt : (Finset.univ.filter fun i : Fin k ↦ B i = ∅).card ≤ n := by
        have hlt := Finset.card_lt_card hBempty_ssub
        omega
      obtain ⟨B', hB'ne, hB'disj, hB'union, hB'cost⟩ := ih B hBdisj hBunion hBcnt
      exact ⟨B', hB'ne, hB'disj, hB'union,
        le_trans hB'cost (move_point_to_empty_cluster_le hne_idx hi₀ x₀)⟩

/-- Every finite point set $X \subset \mathbb{R}^d$ with $1 \le k \le |X|$ admits an optimal
$k$-cluster partition $A_1, \dots, A_k$ into nonempty pairwise disjoint clusters satisfying
$\mathrm{OPT}_k(X) = \sum_{\nu \in [k]} \mathrm{OPT}_1(A_\nu)$. -/
theorem exists_optimal_partition {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hk1 : 1 ≤ k) (hkk : k ≤ X.card) :
    ∃ A : Fin k → Finset (EuclideanSpace ℝ (Fin d)), IsOptimalPartition X k A := by
  classical
  let mkPart : (X → Fin k) → Fin k → Finset (EuclideanSpace ℝ (Fin d)) :=
    fun f i ↦ X.filter fun x ↦ ∃ hx : x ∈ X, f ⟨x, hx⟩ = i
  let partCost : (X → Fin k) → ℝ :=
    fun f ↦ ∑ i : Fin k, kmeansCost (mkPart f i) {centroid (mkPart f i)}
  have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hne_univ : (Finset.univ : Finset (X → Fin k)).Nonempty := Finset.univ_nonempty
  obtain ⟨f₀, -, hf₀_min⟩ := Finset.exists_min_image Finset.univ partCost hne_univ
  have hmkDisj : ∀ f, Pairwise (fun i j ↦ Disjoint (mkPart f i) (mkPart f j)) := by
    intro f i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [mkPart, Finset.mem_filter] at hxi hxj
    obtain ⟨hx, hi⟩ := hxi.2
    obtain ⟨_, hj⟩ := hxj.2
    exact hij (hi.symm.trans hj)
  have hmkUnion : ∀ f, Finset.univ.biUnion (mkPart f) = X := by
    intro f
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mkPart, Finset.mem_filter]
    constructor
    · rintro ⟨_, hx, -⟩; exact hx
    · intro hx; exact ⟨f ⟨x, hx⟩, hx, hx, rfl⟩
  have hopt_ge : partCost f₀ ≤ optCost X k := by
    apply le_csInf
    · obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq hkk
      exact ⟨kmeansCost X C, C, hC, rfl⟩
    · rintro v ⟨C, hCcard, rfl⟩
      have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
      let e : Fin k ≃ C := (Fintype.equivFinOfCardEq (by simp [hCcard])).symm
      have hpick : ∀ x : X, ∃ i : Fin k, pointCost x.1 C = ‖x.1 - (e i).1‖ ^ 2 := by
        intro x
        obtain ⟨c, hc, hEq⟩ := exists_mem_pointCost_eq x.1 hCne
        refine ⟨e.symm ⟨c, hc⟩, ?_⟩
        simpa using hEq
      choose f hf using hpick
      have hle_f : partCost f₀ ≤ partCost f := hf₀_min f (Finset.mem_univ _)
      refine le_trans hle_f ?_
      have hsplit : kmeansCost X C = ∑ i : Fin k, kmeansCost (mkPart f i) C := by
        rw [← hmkUnion f, kmeansCost_biUnion]
        intro i _ j _ hij
        exact hmkDisj f hij
      rw [hsplit]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hne : (mkPart f i).Nonempty
      · have h1 : kmeansCost (mkPart f i) {centroid (mkPart f i)} ≤
            kmeansCost (mkPart f i) {(e i).1} := by
          rw [← optCost_one_eq_centroid hne]
          exact optCost_le_of_card_eq (Finset.card_singleton _)
        refine le_trans h1 ?_
        rw [kmeansCost_singleton_right, kmeansCost]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        simp only [mkPart, Finset.mem_filter] at hx
        obtain ⟨hxX, hi⟩ := hx.2
        have hfx := hf ⟨x, hxX⟩
        rw [hi] at hfx
        exact le_of_eq hfx.symm
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, kmeansCost_empty_left]
        exact kmeansCost_nonneg _ _
  obtain ⟨B, hBne, hBdisj, hBunion, hBcost⟩ :=
    exists_nonempty_partition_le hkk k (mkPart f₀) (hmkDisj f₀) (hmkUnion f₀)
      (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin k)) _)
  refine ⟨B, hBne, hBdisj, hBunion, ?_⟩
  have hsum_eq : ∑ ν : Fin k, optCost (B ν) 1 =
      ∑ ν : Fin k, kmeansCost (B ν) {centroid (B ν)} :=
    Finset.sum_congr rfl fun ν _ ↦ optCost_one_eq_centroid (hBne ν)
  rw [hsum_eq]
  exact le_antisymm (optCost_le_sum_partition hkk B hBdisj hBunion) (le_trans hBcost hopt_ge)

end KMeans

section NoiseAndHarmonic

/-- Multiplicative noise ratio $r = (1 + \varepsilon) / (1 - \varepsilon)$. -/
noncomputable def noiseRatio (ε : ℝ) : ℝ :=
  (1 + ε) / (1 - ε)

theorem noiseRatio_eq (ε : ℝ) : noiseRatio ε = (1 + ε) / (1 - ε) := by rfl

theorem noiseRatio_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : 0 < noiseRatio ε := by
  unfold noiseRatio
  exact div_pos (by linarith) (by linarith)

theorem one_le_noiseRatio {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : 1 ≤ noiseRatio ε := by
  unfold noiseRatio
  rw [one_le_div (by linarith)]
  linarith

/-- For $0 \le \varepsilon \le 1/2$,
$((1 + \varepsilon) / (1 - \varepsilon))^4 \le 1 + 160 \varepsilon$
(Theorem `thm:main`, `main.tex:127, 1045-1051`). -/
theorem noiseRatio_pow_four_le {ε : ℝ} (hε0 : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2) :
    noiseRatio ε ^ 4 ≤ 1 + 160 * ε := by
  unfold noiseRatio
  have hden : 0 < 1 - ε := by linarith
  rw [div_pow, div_le_iff₀ (pow_pos hden 4)]
  have hquad : 0 ≤ 30 * (ε - 7 / 10) ^ 2 + 43 / 10 := by positivity
  have hfac : 0 ≤ 8 * ε * (1 - 2 * ε) *
      (30 * (ε - 7 / 10) ^ 2 + 43 / 10 + 5 * ε ^ 2 * (1 - 2 * ε)) := by
    have h1 : 0 ≤ 1 - 2 * ε := by linarith
    positivity
  linarith [hfac]

/-- Uniform distribution on a finite point set $X \subset \mathbb{R}^d$. -/
noncomputable def uniformDist {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x ∈ X then (X.card : ℝ)⁻¹ else 0

/-- Exact $D^2$-sampling distribution $p_C(x) = \varphi(x, C) / \varphi(X, C)$ on $X$. -/
noncomputable def d2Prob {d : ℕ} (X C : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x ∈ X then pointCost x C / kmeansCost X C else 0

/-- A normalized distribution `q` on `X` is $\varepsilon$-noisy relative to `p` when
$(1 - \varepsilon) p(x) \le q(x) \le (1 + \varepsilon) p(x)$ for all $x \in X$
(`main.tex:112-114, 158-167`). -/
structure IsNoisyDist {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (p q : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) : Prop where
  /-- `q` vanishes outside `X`. -/
  zero_of_not_mem : ∀ x, x ∉ X → q x = 0
  /-- `q` sums to `1` over `X`. -/
  sum_eq_one : ∑ x ∈ X, q x = 1
  /-- Lower multiplicative bound $(1 - \varepsilon) p(x) \le q(x)$ on $X$. -/
  lower : ∀ x ∈ X, (1 - ε) * p x ≤ q x
  /-- Upper multiplicative bound $q(x) \le (1 + \varepsilon) p(x)$ on $X$. -/
  upper : ∀ x ∈ X, q x ≤ (1 + ε) * p x

theorem uniformDist_of_mem {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    uniformDist X x = (X.card : ℝ)⁻¹ := by
  simp [uniformDist, hx]

theorem d2Prob_of_mem {d : ℕ} {X C : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    d2Prob X C x = pointCost x C / kmeansCost X C := by
  simp [d2Prob, hx]

theorem d2Prob_of_not_mem {d : ℕ} {X C : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ X) :
    d2Prob X C x = 0 := by
  simp [d2Prob, hx]

theorem uniformDist_nonneg {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ uniformDist X x := by
  unfold uniformDist
  split_ifs <;> positivity

theorem sum_uniformDist {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) :
    ∑ x ∈ X, uniformDist X x = 1 := by
  have hcard : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hX)
  calc
    ∑ x ∈ X, uniformDist X x = ∑ _x ∈ X, (X.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun x hx ↦ by simp [uniformDist, hx]
    _ = (X.card : ℝ) * (X.card : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := mul_inv_cancel₀ hcard

theorem d2Prob_nonneg {d : ℕ} (X C : Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ d2Prob X C x := by
  unfold d2Prob
  split_ifs
  · exact div_nonneg (pointCost_nonneg x C) (kmeansCost_nonneg X C)
  · exact le_rfl

theorem sum_d2Prob {d : ℕ} {X C : Finset (EuclideanSpace ℝ (Fin d))}
    (hpos : 0 < kmeansCost X C) :
    ∑ x ∈ X, d2Prob X C x = 1 := by
  calc
    ∑ x ∈ X, d2Prob X C x = ∑ x ∈ X, pointCost x C / kmeansCost X C :=
      Finset.sum_congr rfl fun x hx ↦ by simp [d2Prob, hx]
    _ = (∑ x ∈ X, pointCost x C) / kmeansCost X C := (Finset.sum_div _ _ _).symm
    _ = 1 := div_self (ne_of_gt hpos)

theorem isNoisyDist_nonneg {d : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))}
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hp : ∀ x ∈ X, 0 ≤ p x) (hε1 : ε ≤ 1) (hq : IsNoisyDist X p q ε)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ q x := by
  by_cases hx : x ∈ X
  · exact le_trans (mul_nonneg (by linarith) (hp x hx)) (hq.lower x hx)
  · rw [hq.zero_of_not_mem x hx]

/-- The $k$-th harmonic number $\mathcal{H}_k = \sum_{m=1}^k \frac{1}{m}$ (`main.tex:1065`). -/
noncomputable def harmonicNum (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 k, (m : ℝ)⁻¹

theorem harmonicNum_eq_sum (k : ℕ) :
    harmonicNum k = ∑ m ∈ Finset.Icc 1 k, (m : ℝ)⁻¹ := by rfl

theorem harmonicNum_zero : harmonicNum 0 = 0 := by
  simp [harmonicNum]

theorem harmonicNum_succ (k : ℕ) :
    harmonicNum (k + 1) = harmonicNum k + ((k + 1 : ℕ) : ℝ)⁻¹ := by
  unfold harmonicNum
  have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Elementary harmonic bound $\sum_{m=1}^n \frac{1}{m} \le \ln n + 1$ for $n \ge 1$. -/
theorem harmonicNum_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    harmonicNum n ≤ Real.log n + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [harmonicNum]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      rw [harmonicNum_succ]
      have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hstep : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log (k + 2 : ℕ) - Real.log (k + 1 : ℕ) := by
        have hratio_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) :=
          div_pos hpos1 hpos2
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at hlog
        have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(((k + 2 : ℕ) : ℝ)⁻¹) := by
          field_simp [ne_of_gt hpos2]
          push_cast
          ring
        linarith
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast
      rw [hcast]
      linarith

/-- Harmonic bound used in Lemma `lem:upper-bound-potential` (`main.tex:838`):
$\sum_{h=1}^{k-1} \frac{1}{h} \le \ln k + 1$ for all $k \ge 1$. -/
theorem harmonicNum_pred_le_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    harmonicNum (k - 1) ≤ Real.log k + 1 := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      simp [harmonicNum]
    | succ r =>
      have h1 := harmonicNum_le_log_add_one (n := r + 1) (by omega)
      have hlog : Real.log (r + 1 : ℕ) ≤ Real.log (r + 2 : ℕ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ (r + 1))
      have hcast : ((r + 1 + 1 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) := by norm_cast
      change harmonicNum (r + 1) ≤ Real.log ((r + 1 + 1 : ℕ) : ℝ) + 1
      rw [hcast]
      linarith

theorem harmonicNum_ge_three_halves {k : ℕ} (hk : 2 ≤ k) :
    (3 : ℝ) / 2 ≤ harmonicNum k := by
  have hsub : Finset.Icc 1 2 ⊆ Finset.Icc 1 k := Finset.Icc_subset_Icc_right hk
  have hle : harmonicNum 2 ≤ harmonicNum k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by positivity
  have h2 : harmonicNum 2 = 3 / 2 := by
    rw [harmonicNum_succ, harmonicNum_succ, harmonicNum_zero]
    norm_num
  linarith

theorem harmonic_ratio_ge_third {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / 3 ≤ (harmonicNum k - 1) / harmonicNum k := by
  have h32 : (3 : ℝ) / 2 ≤ harmonicNum k := harmonicNum_ge_three_halves hk
  have hpos : 0 < harmonicNum k := by linarith
  rw [le_div_iff₀ hpos]
  linarith

end NoiseAndHarmonic

section Supermartingale

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A bounded supermartingale with respect to a filtration `ℱ` (`main.tex:222-230`):
`f` is a `MeasureTheory.Supermartingale` and is uniformly bounded almost surely by some `M`. -/
structure IsBoundedSupermartingale (f : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    Prop where
  /-- Supermartingale property with respect to `(ℱ, μ)`. -/
  supermartingale : Supermartingale f ℱ μ
  /-- Almost-sure uniform bound $|f_j| \le M$. -/
  bounded : ∃ M : ℝ, ∀ j, ∀ᵐ ω ∂μ, |f j ω| ≤ M

/-- **Lemma 2.3 (`lem:tower`, `main.tex:232-238`)**: Tower property of bounded supermartingales.
For every bounded supermartingale $(\rho_j)_{j \ge 0}$ and every $0 \le s < k$,
$\mathbf{E}[\rho_k \mid \mathcal{E}_s] \le \rho_s$ almost surely. -/
theorem bounded_supermartingale_tower {ρ : ℕ → Ω → ℝ} {ℰ : Filtration ℕ m0} {μ : Measure Ω}
    (hρ : IsBoundedSupermartingale ρ ℰ μ) {s k : ℕ} (hsk : s < k) :
    μ[ρ k | ℰ s] ≤ᵐ[μ] ρ s :=
  hρ.supermartingale.condExp_ae_le (Nat.le_of_lt hsk)

end Supermartingale

end Papers.arxiv_2608_02318

end
