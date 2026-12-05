module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy R. Lederman, David Silva-Sánchez,
   Ziling Chen, Gilles Mordant, Amnon Balanov, Tamir Bendory, "The Catastrophic Failure of The
   k-Means Algorithm in High Dimensions, and How Hartigan's Algorithm Avoids It",
   arXiv:2602.09936 (v1), https://arxiv.org/abs/2602.09936. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09936.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lloyd's and Hartigan's $k$-Means Algorithms: Updates, WCSS Descent, and Fixed Points

Formalizes the deterministic dynamics and fixed-point characterizations of Lloyd's batch
$k$-means algorithm and Hartigan's 1-swap $k$-means algorithm (`arXiv:2602.09936v1`, Section 2.2
and Appendix B):

- Lloyd single-sample reassignment `lloydAssignPoint`, batch update `lloydStep`, trajectory
  `lloydIterate`, fixed-point predicate `IsLloydFixedPoint`, and monotone WCSS descent
  `kmeansWCSS_lloydStep_le` (via `ProbabilityTheory.partitionWCSS_lloydStep_le`).
- Hartigan weighted squared distance `hartiganWeightedDistSq`, 1-swap update `hartiganMovePoint`,
  exact 1-swap WCSS change identity `kmeansWCSS_hartiganMovePoint_sub`, 1-swap fixed-point
  predicate `IsHartiganFixedPoint`, equivalence `isHartiganFixedPoint_iff_wcss_le` with 1-swap
  WCSS local optimality, and inclusion `isLloydFixedPoint_of_isHartiganFixedPoint` of Hartigan
  fixed points inside Lloyd fixed points.

## Main declarations

- `lloydAssignPoint`, `lloydStep`, `lloydIterate`, `IsLloydFixedPoint`,
  `isLloydFixedPoint_iff_lloydStep_eq`, `kmeansWCSS_lloydStep_le`, `kmeansWCSS_lloydIterate_le`.
- `hartiganWeightedDistSq`, `hartiganMovePoint`, `IsHartiganFixedPoint`,
  `kmeansWCSS_hartiganMovePoint_sub`, `isHartiganFixedPoint_iff_wcss_le`,
  `isLloydFixedPoint_of_isHartiganFixedPoint`.

## Source correspondence (`main.tex`)

- `\label{sec:preliminaries:Lloyd}`, `\label{alg:Lloyd}`: `lloydAssignPoint`, `lloydStep`,
  `lloydIterate`, `IsLloydFixedPoint`, `kmeansWCSS_lloydStep_le`.
- `\label{eq:hartigan_distance_inline}`, `\label{alg:Hartigan}`: `hartiganWeightedDistSq`,
  `hartiganMovePoint`, `IsHartiganFixedPoint`, `kmeansWCSS_hartiganMovePoint_sub`,
  `isHartiganFixedPoint_iff_wcss_le`.
- Section 1.3 (line 243): `isLloydFixedPoint_of_isHartiganFixedPoint`.
-/

public section

noncomputable section

open ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2602_09936

/-! ### Lloyd's Algorithm Update, Fixed Points, and WCSS Descent -/

/-- One sample's updated cluster label under Lloyd's assignment step (`sec:preliminaries:Lloyd`,
`alg:Lloyd`), keeping the current label on ties. -/
def lloydAssignPoint {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : Fin 2 :=
  if ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2 <
      ‖x i - clusterCentroid z x (z i)‖ ^ 2 then
    otherLabel (z i)
  else
    z i

lemma lloydAssignPoint_def {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    lloydAssignPoint z x i =
      (if ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2 <
          ‖x i - clusterCentroid z x (z i)‖ ^ 2 then
        otherLabel (z i)
      else z i) := by rfl

lemma lloydAssignPoint_norm_le {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) (k : Fin 2) :
    ‖x i - clusterCentroid z x (lloydAssignPoint z x i)‖ ≤
      ‖x i - clusterCentroid z x k‖ := by
  rcases fin2_eq_or_eq_otherLabel (z i) k with rfl | rfl
  · dsimp only [lloydAssignPoint]
    split_ifs with h
    · exact ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h).le
    · exact le_rfl
  · dsimp only [lloydAssignPoint]
    split_ifs with h
    · exact le_rfl
    · push Not at h
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- One synchronous Lloyd iteration updating every sample's assignment simultaneously
(`alg:Lloyd`). -/
def lloydStep {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → Fin 2 :=
  fun i ↦ lloydAssignPoint z x i

lemma lloydStep_def {n d : ℕ} (z : Fin n → Fin 2) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    lloydStep z x = fun i ↦ lloydAssignPoint z x i := by rfl

@[simp, grind =]
lemma lloydStep_apply {n d : ℕ} (z : Fin n → Fin 2) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : lloydStep z x i = lloydAssignPoint z x i := by rfl

/-- Repeated Lloyd iteration starting from `z` for `t` steps (`alg:Lloyd`). -/
def lloydIterate {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℕ → (Fin n → Fin 2)
  | 0 => z
  | t + 1 => lloydStep (lloydIterate z x t) x

@[simp]
lemma lloydIterate_zero {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : lloydIterate z x 0 = z := by rfl

@[simp]
lemma lloydIterate_succ {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    lloydIterate z x (t + 1) = lloydStep (lloydIterate z x t) x := by rfl

/-- Predicate asserting that `z` is a fixed point of Lloyd's update on dataset `x`: no sample
is strictly closer to the alternative centroid (`sec:AnalysisLloyd`,
`cor:maindiff:typical:all0`). -/
def IsLloydFixedPoint {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n,
    ‖x i - clusterCentroid z x (z i)‖ ^ 2 ≤
      ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2

lemma isLloydFixedPoint_def {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsLloydFixedPoint z x = (∀ i : Fin n,
      ‖x i - clusterCentroid z x (z i)‖ ^ 2 ≤
        ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2) := by rfl

@[simp, grind =]
lemma isLloydFixedPoint_iff {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsLloydFixedPoint z x ↔ ∀ i : Fin n,
      ‖x i - clusterCentroid z x (z i)‖ ^ 2 ≤
        ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2 := by exact Iff.rfl

lemma isLloydFixedPoint_iff_lloydStep_eq {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsLloydFixedPoint z x ↔ lloydStep z x = z := by
  constructor
  · intro h
    funext i
    rw [lloydStep_apply, lloydAssignPoint_def, ite_eq_right_iff.mpr]
    intro hlt
    exact absurd hlt (not_lt.mpr (h i))
  · intro h i
    have hi := congr_fun h i
    rw [lloydStep_apply, lloydAssignPoint_def] at hi
    by_contra hlt
    push Not at hlt
    rw [ite_eq_left_iff.mpr (fun hneg ↦ absurd hlt hneg)] at hi
    exact (otherLabel_ne (z i)) hi

/-- Lloyd's update never increases `kmeansWCSS` (`sec:preliminaries:Lloyd`), proved directly from
`ProbabilityTheory.partitionWCSS_lloydStep_le`. -/
theorem kmeansWCSS_lloydStep_le {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    kmeansWCSS (lloydStep z x) x ≤ kmeansWCSS z x := by
  rw [kmeansWCSS_def, kmeansWCSS_def]
  have h := partitionWCSS_lloydStep_le (isClusterPartition_cluster z)
    (fun _ _ ↦ Finset.mem_univ _) x (clusterCentroid z x)
    (fun i _ k _ ↦ lloydAssignPoint_norm_le z x i k)
  have hvc : voronoiCluster Finset.univ (lloydAssignPoint z x) = cluster (lloydStep z x) := by
    funext c; rw [cluster_def, lloydStep_def]
  have hcc : (fun c ↦ (cluster (lloydStep z x) c).centroid ℝ x) =
      clusterCentroid (lloydStep z x) x := by
    funext c; rw [clusterCentroid_def]
  rw [hvc] at h
  rwa [hcc] at h

/-- Repeated Lloyd updates monotonically decrease `kmeansWCSS` (`sec:preliminaries:Lloyd`). -/
theorem kmeansWCSS_lloydIterate_le {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    kmeansWCSS (lloydIterate z x (t + 1)) x ≤ kmeansWCSS (lloydIterate z x t) x :=
  kmeansWCSS_lloydStep_le _ x

/-! ### Hartigan's Weighted Distance, 1-Swap WCSS Identity, and Fixed Points -/

/-- Hartigan's weighted squared distance $\Delta_H^2(x_i, C_j)$ (`eq:hartigan_distance_inline`).
For the current cluster (`z i = j`), the factor is $|C_j| / (|C_j| - 1)$; for the alternative
cluster (`z i ≠ j`), the factor is $|C_j| / (|C_j| + 1)$. -/
def hartiganWeightedDistSq {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (z : Fin n → Fin 2) (i : Fin n) (j : Fin 2) : ℝ :=
  if z i = j then
    (((cluster z j).card : ℝ) / ((cluster z j).card - 1)) * ‖x i - clusterCentroid z x j‖ ^ 2
  else
    (((cluster z j).card : ℝ) / ((cluster z j).card + 1)) * ‖x i - clusterCentroid z x j‖ ^ 2

lemma hartiganWeightedDistSq_def {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (z : Fin n → Fin 2) (i : Fin n) (j : Fin 2) :
    hartiganWeightedDistSq x z i j =
      (if z i = j then
        (((cluster z j).card : ℝ) / ((cluster z j).card - 1)) *
          ‖x i - clusterCentroid z x j‖ ^ 2
      else
        (((cluster z j).card : ℝ) / ((cluster z j).card + 1)) *
          ‖x i - clusterCentroid z x j‖ ^ 2) := by
  rfl

@[simp]
lemma hartiganWeightedDistSq_self {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (z : Fin n → Fin 2) (i : Fin n) :
    hartiganWeightedDistSq x z i (z i) =
      (((cluster z (z i)).card : ℝ) / ((cluster z (z i)).card - 1)) *
        ‖x i - clusterCentroid z x (z i)‖ ^ 2 := by
  simp [hartiganWeightedDistSq_def]

@[simp]
lemma hartiganWeightedDistSq_other {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (z : Fin n → Fin 2) (i : Fin n) :
    hartiganWeightedDistSq x z i (otherLabel (z i)) =
      (((cluster z (otherLabel (z i))).card : ℝ) /
          ((cluster z (otherLabel (z i))).card + 1)) *
        ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2 := by
  simp [hartiganWeightedDistSq_def, (otherLabel_ne (z i)).symm]

/-- Reassigning a single sample `i` to the complementary cluster (`alg:Hartigan`). -/
def hartiganMovePoint {n : ℕ} (z : Fin n → Fin 2) (i : Fin n) : Fin n → Fin 2 :=
  Function.update z i (otherLabel (z i))

lemma hartiganMovePoint_def {n : ℕ} (z : Fin n → Fin 2) (i : Fin n) :
    hartiganMovePoint z i = Function.update z i (otherLabel (z i)) := by rfl

lemma cluster_hartiganMovePoint_self {n : ℕ} (z : Fin n → Fin 2) (i : Fin n) :
    cluster (hartiganMovePoint z i) (z i) = (cluster z (z i)).erase i := by
  ext k
  simp only [mem_cluster_iff, hartiganMovePoint_def, Finset.mem_erase]
  by_cases hki : k = i
  · subst hki; simp [otherLabel_ne]
  · simp [hki]

lemma cluster_hartiganMovePoint_other {n : ℕ} (z : Fin n → Fin 2) (i : Fin n) :
    cluster (hartiganMovePoint z i) (otherLabel (z i)) =
      insert i (cluster z (otherLabel (z i))) := by
  ext k
  simp only [mem_cluster_iff, hartiganMovePoint_def, Finset.mem_insert]
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki]

lemma isNonemptyBipartition_hartiganMovePoint {n : ℕ} {z : Fin n → Fin 2}
    {i : Fin n} (hcard : 1 < (cluster z (z i)).card) :
    IsNonemptyBipartition (hartiganMovePoint z i) := by
  have hself : (cluster (hartiganMovePoint z i) (z i)).Nonempty := by
    rw [cluster_hartiganMovePoint_self, ← Finset.card_pos,
      Finset.card_erase_of_mem ((mem_cluster_iff z (z i) i).mpr rfl)]
    omega
  have hother : (cluster (hartiganMovePoint z i) (otherLabel (z i))).Nonempty := by
    rw [cluster_hartiganMovePoint_other]
    exact Finset.insert_nonempty _ _
  rw [isNonemptyBipartition_iff]
  rcases fin2_eq_or_eq_otherLabel (z i) 0 with h0 | h0 <;>
    rcases fin2_eq_or_eq_otherLabel (z i) 1 with h1 | h1
  · exact absurd (h0.trans h1.symm) (by decide)
  · rw [h0, h1]; exact ⟨hself, hother⟩
  · rw [h0, h1]; exact ⟨hother, hself⟩
  · exact absurd (h0.trans h1.symm) (by decide)

/-- Private helper: WCSS change upon removing one element `i ∈ s` from a cluster `s` of size
`|s| > 1`. -/
private lemma clusterWCSS_erase_sub_self {n d : ℕ} {s : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ s) (hcard : 1 < s.card) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    clusterWCSS (s.erase i) x ((s.erase i).centroid ℝ x) -
        clusterWCSS s x (s.centroid ℝ x) =
      -((s.card : ℝ) / ((s.card : ℝ) - 1)) * ‖x i - s.centroid ℝ x‖ ^ 2 := by
  have hse : (s.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
  have hsplit := clusterWCSS_eq_centroid_add hse x (s.centroid ℝ x)
  have hdiff : clusterWCSS s x (s.centroid ℝ x) =
      clusterWCSS (s.erase i) x (s.centroid ℝ x) + ‖x i - s.centroid ℝ x‖ ^ 2 := by
    simp only [clusterWCSS_apply]
    rw [← Finset.add_sum_erase s (fun k ↦ ‖x k - s.centroid ℝ x‖ ^ 2) hi, add_comm]
  have hsum_ce : ∑ k ∈ s.erase i, (x k - s.centroid ℝ x) = -(x i - s.centroid ℝ x) := by
    have h0 := Finset.sum_sub_centroid ℝ ⟨i, hi⟩ x
    rw [← Finset.add_sum_erase _ _ hi] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hcent_diff : (s.erase i).centroid ℝ x - s.centroid ℝ x =
      (-((s.erase i).card : ℝ)⁻¹) • (x i - s.centroid ℝ x) := by
    have h1 := (s.erase i).centroid_vsub_eq_smul_sum_vsub ℝ (p := x) hse (s.centroid ℝ x)
    simp only [vsub_eq_sub, hsum_ce, smul_neg, ← neg_smul] at h1
    exact h1
  have hnorm_diff : ‖(s.erase i).centroid ℝ x - s.centroid ℝ x‖ ^ 2 =
      ((s.erase i).card : ℝ)⁻¹ ^ 2 * ‖x i - s.centroid ℝ x‖ ^ 2 := by
    rw [hcent_diff, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
      abs_of_nonneg (Nat.cast_nonneg _), mul_pow]
  have hcard_e : ((s.erase i).card : ℝ) = (s.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi, Nat.cast_sub (by omega : 1 ≤ s.card), Nat.cast_one]
  have hce_pos : (0 : ℝ) < (s.card : ℝ) - 1 := by
    have : (1 : ℝ) < s.card := by exact_mod_cast hcard
    linarith
  rw [hdiff, hsplit, hnorm_diff, hcard_e]
  field_simp [hce_pos.ne']
  ring

/-- Private helper: WCSS change upon inserting one element `i ∉ s` into a nonempty cluster `s`. -/
private lemma clusterWCSS_insert_sub_self {n d : ℕ} {s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ s) (hs : s.Nonempty) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    clusterWCSS (insert i s) x ((insert i s).centroid ℝ x) -
        clusterWCSS s x (s.centroid ℝ x) =
      ((s.card : ℝ) / ((s.card : ℝ) + 1)) * ‖x i - s.centroid ℝ x‖ ^ 2 := by
  have hsi : (insert i s).Nonempty := Finset.insert_nonempty _ _
  have hsplit := clusterWCSS_eq_centroid_add hs x ((insert i s).centroid ℝ x)
  have hdiff : clusterWCSS (insert i s) x ((insert i s).centroid ℝ x) =
      clusterWCSS s x ((insert i s).centroid ℝ x) +
        ‖x i - (insert i s).centroid ℝ x‖ ^ 2 := by
    simp only [clusterWCSS_apply, Finset.sum_insert hi, add_comm]
  have hsum_c : ∑ k ∈ s, (x k - s.centroid ℝ x) = 0 := Finset.sum_sub_centroid ℝ hs x
  have hcent_diff : (insert i s).centroid ℝ x - s.centroid ℝ x =
      (((insert i s).card : ℝ)⁻¹) • (x i - s.centroid ℝ x) := by
    have h1 := (insert i s).centroid_vsub_eq_smul_sum_vsub ℝ (p := x) hsi (s.centroid ℝ x)
    simp only [vsub_eq_sub, Finset.sum_insert hi, hsum_c, add_zero] at h1
    exact h1
  have hcard_i : ((insert i s).card : ℝ) = (s.card : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
  have hxi_diff : x i - (insert i s).centroid ℝ x =
      ((s.card : ℝ) / ((s.card : ℝ) + 1)) • (x i - s.centroid ℝ x) := by
    have hs1 : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
    calc x i - (insert i s).centroid ℝ x
        = (x i - s.centroid ℝ x) - ((insert i s).centroid ℝ x - s.centroid ℝ x) := by abel
      _ = (1 : ℝ) • (x i - s.centroid ℝ x) -
            (((insert i s).card : ℝ)⁻¹) • (x i - s.centroid ℝ x) := by rw [one_smul, hcent_diff]
      _ = (1 - ((s.card : ℝ) + 1)⁻¹) • (x i - s.centroid ℝ x) := by rw [← sub_smul, hcard_i]
      _ = ((s.card : ℝ) / ((s.card : ℝ) + 1)) • (x i - s.centroid ℝ x) := by
          congr 1; field_simp [hs1.ne']; ring
  have hnorm_xi : ‖x i - (insert i s).centroid ℝ x‖ ^ 2 =
      ((s.card : ℝ) / ((s.card : ℝ) + 1)) ^ 2 * ‖x i - s.centroid ℝ x‖ ^ 2 := by
    rw [hxi_diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  have hnorm_cc : ‖s.centroid ℝ x - (insert i s).centroid ℝ x‖ ^ 2 =
      (((s.card : ℝ) + 1)⁻¹) ^ 2 * ‖x i - s.centroid ℝ x‖ ^ 2 := by
    rw [norm_sub_rev, hcent_diff, hcard_i, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_pow]
  have hs1 : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
  rw [hdiff, hsplit, hnorm_xi, hnorm_cc]
  field_simp [hs1.ne']
  ring

/-- **Hartigan 1-swap WCSS identity** (`alg:Hartigan`): moving sample `i` from a
cluster `z i` of size `> 1` to the complementary cluster changes total `kmeansWCSS` by exactly
$\Delta_H^2(x_i, C_{\overline{j}}) - \Delta_H^2(x_i, C_j)$. -/
theorem kmeansWCSS_hartiganMovePoint_sub {n d : ℕ} {z : Fin n → Fin 2}
    (hz : IsNonemptyBipartition z) {i : Fin n} (hcard : 1 < (cluster z (z i)).card)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    kmeansWCSS (hartiganMovePoint z i) x - kmeansWCSS z x =
      hartiganWeightedDistSq x z i (otherLabel (z i)) -
        hartiganWeightedDistSq x z i (z i) := by
  rw [kmeansWCSS_def, kmeansWCSS_def, partitionWCSS_apply, partitionWCSS_apply,
    fin2_sum_other (z i), fin2_sum_other (z i)]
  simp only [clusterCentroid_def, cluster_hartiganMovePoint_self, cluster_hartiganMovePoint_other]
  have hi_self : i ∈ cluster z (z i) := (mem_cluster_iff z (z i) i).mpr rfl
  have hi_other : i ∉ cluster z (otherLabel (z i)) := by
    rw [mem_cluster_iff]; exact (otherLabel_ne (z i)).symm
  have h1 := clusterWCSS_erase_sub_self hi_self hcard x
  have h2 := clusterWCSS_insert_sub_self hi_other (hz.nonempty (otherLabel (z i))) x
  rw [hartiganWeightedDistSq_other, hartiganWeightedDistSq_self, clusterCentroid_def,
    clusterCentroid_def]
  linarith

/-- Predicate asserting that `z` is a 1-swap fixed point of Hartigan's algorithm on dataset `x`:
for every sample `i` whose current cluster has size `> 1`, its Hartigan weighted distance to its
current cluster does not exceed that to the other cluster
(`thm:single_parition:single_sample_fixed`, `alg:Hartigan`). -/
def IsHartiganFixedPoint {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin n, 1 < (cluster z (z i)).card →
    hartiganWeightedDistSq x z i (z i) ≤ hartiganWeightedDistSq x z i (otherLabel (z i))

lemma isHartiganFixedPoint_def {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsHartiganFixedPoint z x = (∀ i : Fin n, 1 < (cluster z (z i)).card →
      hartiganWeightedDistSq x z i (z i) ≤ hartiganWeightedDistSq x z i (otherLabel (z i))) := by
  rfl

@[simp, grind =]
lemma isHartiganFixedPoint_iff {n d : ℕ} (z : Fin n → Fin 2)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsHartiganFixedPoint z x ↔ ∀ i : Fin n, 1 < (cluster z (z i)).card →
      hartiganWeightedDistSq x z i (z i) ≤ hartiganWeightedDistSq x z i (otherLabel (z i)) := by
  exact Iff.rfl

/-- A bipartition `z` is a Hartigan fixed point if and only if no valid 1-swap move strictly
decreases `kmeansWCSS`. -/
theorem isHartiganFixedPoint_iff_wcss_le {n d : ℕ} {z : Fin n → Fin 2}
    (hz : IsNonemptyBipartition z) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsHartiganFixedPoint z x ↔
      ∀ i : Fin n, 1 < (cluster z (z i)).card →
        kmeansWCSS z x ≤ kmeansWCSS (hartiganMovePoint z i) x := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hsub := kmeansWCSS_hartiganMovePoint_sub hz hi x
    linarith [h i hi]
  · have hsub := kmeansWCSS_hartiganMovePoint_sub hz hi x
    linarith [h i hi]

/-- Every Hartigan 1-swap fixed point whose clusters have size `> 1` is also a Lloyd fixed point
(Telgarsky & Vattani 2010; Slonim et al. 2013). -/
theorem isLloydFixedPoint_of_isHartiganFixedPoint {n d : ℕ} {z : Fin n → Fin 2}
    (hsize : ∀ k : Fin 2, 1 < (cluster z k).card)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hh : IsHartiganFixedPoint z x) :
    IsLloydFixedPoint z x := by
  intro i
  have h1 := hh i (hsize (z i))
  rw [hartiganWeightedDistSq_self, hartiganWeightedDistSq_other] at h1
  set c₁ : ℝ := ((cluster z (z i)).card : ℝ)
  set c₂ : ℝ := ((cluster z (otherLabel (z i))).card : ℝ)
  have hc₁ : 1 < c₁ := by dsimp only [c₁]; exact_mod_cast hsize (z i)
  have hc₂ : 0 ≤ c₂ := Nat.cast_nonneg _
  have hw₁ : 1 ≤ c₁ / (c₁ - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hw₂ : c₂ / (c₂ + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hd₁ : 0 ≤ ‖x i - clusterCentroid z x (z i)‖ ^ 2 := sq_nonneg _
  have hd₂ : 0 ≤ ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2 := sq_nonneg _
  calc ‖x i - clusterCentroid z x (z i)‖ ^ 2
      ≤ (c₁ / (c₁ - 1)) * ‖x i - clusterCentroid z x (z i)‖ ^ 2 :=
        le_mul_of_one_le_left hd₁ hw₁
    _ ≤ (c₂ / (c₂ + 1)) * ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2 := h1
    _ ≤ 1 * ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hw₂ hd₂
    _ = ‖x i - clusterCentroid z x (otherLabel (z i))‖ ^ 2 := one_mul _

end Papers.arxiv_2602_09936

end
