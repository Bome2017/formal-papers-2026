module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2608_13374.DiskPerturbation

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Probabilistic Shift Selection for Superimposed Disk Perturbations

This module formalizes the union of shifted $(d - 1)$-dimensional closed disks, its Euclidean
distance function $\Phi(x) = d\bigl(x, \bigcup_{j = 1}^m D(u_j, z_j, r)\bigr)$, the
shift-interaction discrepancy functional $\mathcal{D}_{\mathcal{Z}}$, and the probabilistic
existence of shifts $z_1, \dots, z_m \in B_{1/4}(0)$ achieving
$\mathcal{D}_{\mathcal{Z}} \le C_{g, d} m \rho^2 r^{d - 1}$ under standard Lean axioms for
`arXiv:2608.13374v1`.

## Main declarations

- `diskUnionSet`: union $\bigcup_{j = 1}^m D(u_j, z_j, r)$ of $m$ shifted $(d - 1)$-dimensional
  closed disks in `EuclideanSpace ℝ (Fin d)`, together with compactness, closedness,
  measurability, and nonemptiness APIs.
- `diskUnionDist`: Euclidean distance
  $\Phi(x) = \mathrm{infDist}(x, \bigcup_{j = 1}^m D(u_j, z_j, r))$ to `diskUnionSet`, together
  with `1`-Lipschitz continuity, nonnegativity, and vanishing on each constituent disk.
- `shiftDiscrepancy`: average shift-interaction functional $\mathcal{D}_{\mathcal{Z}}$ measuring
  how closely $\Phi(x + s \rho u_j)$ tracks the single-disk normal distance $\rho |s|$.
- `exists_shifts_shiftDiscrepancy_le`: probabilistic existence of centers $z_i \in B_{1/4}(0)$
  controlling `shiftDiscrepancy` by $C m \rho^2 r^{d - 1}$ whenever $0 < \rho < r$.

## Source correspondence

- `main_ams.tex` (`arXiv:2608.13374v1`), Section 2.2
  (`\label{sec:sharp_prelim}`), `\label{lem: estimate}` and `\label{eq: dist bound}`:
  `diskUnionSet`, `diskUnionDist`, `shiftDiscrepancy`, `exists_shifts_shiftDiscrepancy_le`.

-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_13374

/-! ### 1. Union of shifted disks and its distance function -/

section DiskUnion

/-- Union $\bigcup_{j = 1}^m D(u_j, z_j, r)$ of $m$ shifted $(d - 1)$-dimensional closed disks in
`EuclideanSpace ℝ (Fin d)`. -/
def diskUnionSet (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ j : Fin m, diskSet d (u j) (z j) r

/-- Definitional equation for `diskUnionSet`. -/
theorem diskUnionSet_def (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    diskUnionSet d m u z r = ⋃ j : Fin m, diskSet d (u j) (z j) r := by
  rw [diskUnionSet]

/-- Membership characterization for `diskUnionSet`. -/
@[simp, grind =]
theorem mem_diskUnionSet_iff {d m : ℕ}
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z : Fin m → EuclideanSpace ℝ (Fin d)} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ diskUnionSet d m u z r ↔ ∃ j : Fin m, x ∈ diskSet d (u j) (z j) r := by
  rw [diskUnionSet_def, mem_iUnion]

/-- Each constituent disk `diskSet d (u j) (z j) r` is contained in `diskUnionSet d m u z r`. -/
theorem subset_diskUnionSet {d m : ℕ}
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (j : Fin m) :
    diskSet d (u j) (z j) r ⊆ diskUnionSet d m u z r :=
  fun _ hx ↦ mem_diskUnionSet_iff.mpr ⟨j, hx⟩

/-- For `m = 0`, `diskUnionSet` is empty. -/
@[simp]
theorem diskUnionSet_zero (d : ℕ)
    (u : Fin 0 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin 0 → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    diskUnionSet d 0 u z r = ∅ := by
  ext x
  simp [mem_diskUnionSet_iff]

/-- Compactness of `diskUnionSet`. -/
theorem isCompact_diskUnionSet (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsCompact (diskUnionSet d m u z r) := by
  rw [diskUnionSet_def]
  exact isCompact_iUnion fun j ↦ isCompact_diskSet d (u j) (z j) r

/-- Closedness of `diskUnionSet`. -/
theorem isClosed_diskUnionSet (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsClosed (diskUnionSet d m u z r) :=
  (isCompact_diskUnionSet d m u z r).isClosed

/-- Measurability of `diskUnionSet`. -/
theorem measurableSet_diskUnionSet (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (diskUnionSet d m u z r) :=
  (isClosed_diskUnionSet d m u z r).measurableSet

/-- Nonemptiness of `diskUnionSet` when `1 ≤ m` and `0 ≤ r`. -/
theorem diskUnionSet_nonempty {d m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (diskUnionSet d m u z r).Nonempty :=
  ⟨z ⟨0, hm⟩, subset_diskUnionSet u z r ⟨0, hm⟩ (center_mem_diskSet (u ⟨0, hm⟩) (z ⟨0, hm⟩) hr)⟩

/-- Euclidean distance $\Phi(x) = \mathrm{infDist}\bigl(x, \bigcup_{j = 1}^m D(u_j, z_j, r)\bigr)$
from $x \in \mathbb{R}^d$ to `diskUnionSet d m u z r`. -/
def diskUnionDist (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist x (diskUnionSet d m u z r)

/-- Definitional equation for `diskUnionDist`. -/
theorem diskUnionDist_def (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    diskUnionDist d m u z r x = Metric.infDist x (diskUnionSet d m u z r) := by
  rw [diskUnionDist]

/-- `diskUnionDist` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_diskUnionDist (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    LipschitzWith 1 (diskUnionDist d m u z r) := by
  have heq : diskUnionDist d m u z r = fun x ↦ Metric.infDist x (diskUnionSet d m u z r) :=
    funext (diskUnionDist_def d m u z r)
  rw [heq]
  exact Metric.lipschitz_infDist_pt (diskUnionSet d m u z r)

/-- Continuity of `diskUnionDist`. -/
@[fun_prop]
theorem continuous_diskUnionDist (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Continuous (diskUnionDist d m u z r) :=
  (lipschitzWith_diskUnionDist d m u z r).continuous

/-- Measurability of `diskUnionDist`. -/
@[fun_prop]
theorem measurable_diskUnionDist (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Measurable (diskUnionDist d m u z r) :=
  (continuous_diskUnionDist d m u z r).measurable

/-- Nonnegativity of `diskUnionDist`. -/
theorem diskUnionDist_nonneg (d m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diskUnionDist d m u z r x := by
  rw [diskUnionDist_def]
  exact Metric.infDist_nonneg

/-- `diskUnionDist` vanishes on `diskUnionSet`. -/
theorem diskUnionDist_eq_zero_of_mem_diskUnionSet {d m : ℕ}
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z : Fin m → EuclideanSpace ℝ (Fin d)} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ diskUnionSet d m u z r) :
    diskUnionDist d m u z r x = 0 := by
  rw [diskUnionDist_def]
  exact Metric.infDist_zero_of_mem hx

/-- `diskUnionDist` vanishes on every constituent disk `diskSet d (u j) (z j) r`. -/
theorem diskUnionDist_eq_zero_of_mem_diskSet {d m : ℕ}
    {u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z : Fin m → EuclideanSpace ℝ (Fin d)} {r : ℝ} {j : Fin m} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ diskSet d (u j) (z j) r) :
    diskUnionDist d m u z r x = 0 :=
  diskUnionDist_eq_zero_of_mem_diskUnionSet (subset_diskUnionSet u z r j hx)

/-- `diskUnionDist` is bounded above by the distance to any constituent disk (`0 ≤ r`). -/
theorem diskUnionDist_le_infDist_diskSet {d m : ℕ}
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    diskUnionDist d m u z r x ≤ Metric.infDist x (diskSet d (u j) (z j) r) := by
  rw [diskUnionDist_def]
  exact Metric.infDist_le_infDist_of_subset (subset_diskUnionSet u z r j)
    ⟨z j, center_mem_diskSet (u j) (z j) hr⟩

end DiskUnion

/-! ### 2. Shift-interaction discrepancy functional and probabilistic shift selection -/

section ShiftDiscrepancy

/-- Average shift-interaction discrepancy
$$\mathcal{D}_{\mathcal{Z}} := \frac{1}{m} \sum_{j = 1}^m \int_{\mathbb{R}^d}
\int_{-1}^1 |g(s)|\,|\Phi(x + s \rho u_j) - \rho |s||\,ds\,d\lambda_{(u_j, z_j, r)}(x)$$
measuring the interaction between normal shifts of distinct disks in `diskUnionSet`. -/
def shiftDiscrepancy (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m,
    ∫ x, (∫ s in Set.Icc (-1 : ℝ) 1,
      |g s| * |diskUnionDist d m u z r
        (x + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - ρ * (|s|)|)
      ∂diskMeasure d hd (u j) (z j) r hr

/-- Definitional equation for `shiftDiscrepancy`. -/
theorem shiftDiscrepancy_def (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    shiftDiscrepancy d hd g m u z r hr ρ =
      (m : ℝ)⁻¹ * ∑ j : Fin m,
        ∫ x, (∫ s in Set.Icc (-1 : ℝ) 1,
          |g s| * |diskUnionDist d m u z r
            (x + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - ρ * (|s|)|)
          ∂diskMeasure d hd (u j) (z j) r hr := by
  rw [shiftDiscrepancy]

/-- Nonnegativity of `shiftDiscrepancy`. -/
theorem shiftDiscrepancy_nonneg (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ) (m : ℕ)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    0 ≤ shiftDiscrepancy d hd g m u z r hr ρ := by
  rw [shiftDiscrepancy_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun j _ ↦ ?_)
  refine integral_nonneg fun x ↦ setIntegral_nonneg measurableSet_Icc fun s _ ↦ ?_
  positivity

/-- For `m = 0`, `shiftDiscrepancy` vanishes. -/
@[simp]
theorem shiftDiscrepancy_zero (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (u : Fin 0 → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin 0 → EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (ρ : ℝ) :
    shiftDiscrepancy d hd g 0 u z r hr ρ = 0 := by
  simp [shiftDiscrepancy_def]

private lemma infDist_diskSet_eq_sub_center (d : ℕ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (w : EuclideanSpace ℝ (Fin d)) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (diskSet d v w r) = Metric.infDist (x - w) (diskSet d v 0 r) := by
  have himg : (w + ·) '' diskSet d v 0 r = diskSet d v w r := by
    ext y
    simp only [mem_image, mem_diskSet_iff, sub_zero]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      simpa using ⟨hq1, hq2⟩
    · rintro ⟨hy1, hy2⟩
      exact ⟨y - w, ⟨hy1, hy2⟩, add_sub_cancel w y⟩
  have hx : x = w + (x - w) := (add_sub_cancel w x).symm
  conv_lhs => rw [hx, ← himg]
  exact Metric.infDist_image (isometry_add_left w)

private lemma infDist_add_smul_normal_diskSet {d : ℕ}
    {v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {w x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hx : x ∈ diskSet d v w r) (t : ℝ) :
    Metric.infDist (x + t • (v : EuclideanSpace ℝ (Fin d))) (diskSet d v w r) = |t| := by
  have hv_norm : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hle : Metric.infDist (x + t • (v : EuclideanSpace ℝ (Fin d))) (diskSet d v w r) ≤ |t| := by
    refine (Metric.infDist_le_dist_of_mem hx).trans_eq ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
  refine le_antisymm hle ((Metric.le_infDist ⟨x, hx⟩).mpr fun x' hx' ↦ ?_)
  have hx_orth : ⟪(v : EuclideanSpace ℝ (Fin d)), x - w⟫ = 0 := (mem_diskSet_iff.mp hx).1
  have hx'_orth : ⟪(v : EuclideanSpace ℝ (Fin d)), x' - w⟫ = 0 := (mem_diskSet_iff.mp hx').1
  have hdiff_orth : ⟪x - x', t • (v : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, show x - x' = (x - w) - (x' - w) by abel,
      inner_sub_right, hx_orth, hx'_orth, sub_self, mul_zero]
  have hsq : |t| ^ 2 ≤ ‖(x - x') + t • (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    rw [norm_add_sq_real, hdiff_orth, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    nlinarith [sq_nonneg ‖x - x'‖]
  rw [dist_eq_norm, show x + t • (v : EuclideanSpace ℝ (Fin d)) - x' =
      (x - x') + t • (v : EuclideanSpace ℝ (Fin d)) by abel]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

private lemma diskUnionDist_eq_finset_inf {d m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (x : EuclideanSpace ℝ (Fin d)) :
    diskUnionDist d m u z r x =
      have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ Metric.infDist (x - z i) (diskSet d (u i) 0 r)) := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [← infDist_diskSet_eq_sub_center]
    exact diskUnionDist_le_infDist_diskSet u z hr i x
  · rw [diskUnionDist_def]
    refine (Metric.le_infDist (diskUnionSet_nonempty hm u z hr)).mpr fun x' hx' ↦ ?_
    obtain ⟨i, hi⟩ := mem_diskUnionSet_iff.mp hx'
    calc Finset.univ.inf' Finset.univ_nonempty
          (fun k ↦ Metric.infDist (x - z k) (diskSet d (u k) 0 r))
        ≤ Metric.infDist (x - z i) (diskSet d (u i) 0 r) :=
          Finset.inf'_le _ (Finset.mem_univ i)
      _ = Metric.infDist x (diskSet d (u i) (z i) r) :=
          (infDist_diskSet_eq_sub_center d (u i) (z i) r x).symm
      _ ≤ dist x x' := Metric.infDist_le_dist_of_mem hi

private lemma continuous_finset_inf_apply {X ι : Type*} [TopologicalSpace X]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have ha : Continuous (f a) := hf a (Finset.mem_cons_self a t)
    have ht : Continuous (fun x ↦ t.inf' hne (fun i ↦ f i x)) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun i ↦ f i x)) =
        fun x ↦ min (f a x) (t.inf' hne (fun i ↦ f i x)) := by
      ext x
      exact Finset.inf'_cons hne _
    rw [heq]
    exact ha.min ht

private lemma continuous_uncurry_diskUnionDist {d m : ℕ} (hm : 1 ≤ m)
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      diskUnionDist d m u p.1 r p.2) := by
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have heq : (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      diskUnionDist d m u p.1 r p.2) =
      fun p ↦ Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ Metric.infDist (p.2 - p.1 i) (diskSet d (u i) 0 r)) := by
    ext p
    exact diskUnionDist_eq_finset_inf hm u p.1 hr p.2
  rw [heq]
  refine continuous_finset_inf_apply Finset.univ_nonempty fun i _ ↦ ?_
  exact (Metric.continuous_infDist_pt (diskSet d (u i) 0 r)).comp
    (continuous_snd.sub ((continuous_apply i).comp continuous_fst))

private lemma abs_diskUnionDist_sub_le_sum_indicator {d m : ℕ}
    (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : Fin m → EuclideanSpace ℝ (Fin d)) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (j : Fin m) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ diskSet d (u j) 0 1) (s : ℝ) :
    |diskUnionDist d m u z r
        (z j + r • y + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - ρ * (|s|)| ≤
      (ρ * |s|) * ∑ i ∈ Finset.univ.erase j,
        if Metric.infDist ((z j + r • y + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - z i)
            (diskSet d (u i) 0 r) ≤ ρ * |s| then (1 : ℝ) else 0 := by
  set x : EuclideanSpace ℝ (Fin d) := z j + r • y
  have hx_mem : x ∈ diskSet d (u j) (z j) r := by
    obtain ⟨hy_orth, hy_norm⟩ := mem_diskSet_iff.mp hy
    rw [sub_zero] at hy_orth hy_norm
    rw [mem_diskSet_iff]
    refine ⟨?_, ?_⟩
    · simp [x, real_inner_smul_right, hy_orth]
    · simp only [x, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr hy_norm
  set w₀ : EuclideanSpace ℝ (Fin d) := x + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))
  have hsingle : Metric.infDist w₀ (diskSet d (u j) (z j) r) = ρ * |s| := by
    rw [infDist_add_smul_normal_diskSet hx_mem (s * ρ), abs_mul, abs_of_nonneg hρ, mul_comm]
  have hle : diskUnionDist d m u z r w₀ ≤ ρ * |s| :=
    (diskUnionDist_le_infDist_diskSet u z hr j w₀).trans_eq hsingle
  have habs :
      |diskUnionDist d m u z r w₀ - ρ * (|s|)| = ρ * |s| - diskUnionDist d m u z r w₀ := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [habs]
  have hsum_nonneg : ∀ i ∈ Finset.univ.erase j, (0 : ℝ) ≤
      if Metric.infDist (w₀ - z i) (diskSet d (u i) 0 r) ≤ ρ * |s| then (1 : ℝ) else 0 := by
    intro i _
    split_ifs <;> norm_num
  by_cases hex : ∃ i ∈ Finset.univ.erase j,
      Metric.infDist (w₀ - z i) (diskSet d (u i) 0 r) ≤ ρ * |s|
  · obtain ⟨i₀, hi₀_mem, hi₀_le⟩ := hex
    have h1_le : (1 : ℝ) ≤ ∑ i ∈ Finset.univ.erase j,
        if Metric.infDist (w₀ - z i) (diskSet d (u i) 0 r) ≤ ρ * |s| then (1 : ℝ) else 0 := by
      calc (1 : ℝ)
          = if Metric.infDist (w₀ - z i₀) (diskSet d (u i₀) 0 r) ≤ ρ * |s| then 1 else 0 := by
            simp [hi₀_le]
        _ ≤ _ := Finset.single_le_sum hsum_nonneg hi₀_mem
    have hnonneg_dist := diskUnionDist_nonneg d m u z r w₀
    calc ρ * |s| - diskUnionDist d m u z r w₀
        ≤ (ρ * |s|) * 1 := by linarith
      _ ≤ (ρ * |s|) * ∑ i ∈ Finset.univ.erase j,
            if Metric.infDist (w₀ - z i) (diskSet d (u i) 0 r) ≤ ρ * |s| then 1 else 0 :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
  · push Not at hex
    have hge : ρ * |s| ≤ diskUnionDist d m u z r w₀ := by
      rw [diskUnionDist_def]
      refine (Metric.le_infDist ⟨x, subset_diskUnionSet u z r j hx_mem⟩).mpr fun x' hx' ↦ ?_
      obtain ⟨i, hi⟩ := mem_diskUnionSet_iff.mp hx'
      by_cases hij : i = j
      · subst hij
        rw [← hsingle]
        exact Metric.infDist_le_dist_of_mem hi
      · have hi_erase : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        have hgt := hex i hi_erase
        rw [← infDist_diskSet_eq_sub_center] at hgt
        exact hgt.le.trans (Metric.infDist_le_dist_of_mem hi)
    have hzero : ρ * |s| - diskUnionDist d m u z r w₀ = 0 := by linarith
    rw [hzero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg hsum_nonneg)

private lemma exists_orthonormalBasis_zero_eq {d : ℕ} (hd : 1 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      b ⟨0, hd⟩ = (v : EuclideanSpace ℝ (Fin d)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let f : Fin d → EuclideanSpace ℝ (Fin d) := fun _ ↦ (v : EuclideanSpace ℝ (Fin d))
  have horth : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [mem_singleton_iff] at ha hb
    subst ha hb
    simp [f, mem_sphere_zero_iff_norm.mp v.2]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb i₀ (mem_singleton i₀)⟩

private lemma inner_le_of_infDist_diskSet_le {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {r t : ℝ} (hr : 0 ≤ r) {q : EuclideanSpace ℝ (Fin d)}
    (hq : Metric.infDist (-q) (diskSet d v 0 r) ≤ t) :
    |⟪(v : EuclideanSpace ℝ (Fin d)), q⟫| ≤ t ∧
      ∀ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 → |⟪e, q⟫| ≤ r + t := by
  have hne : (diskSet d v 0 r).Nonempty := ⟨0, center_mem_diskSet v 0 hr⟩
  have hv_norm : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  refine ⟨?_, fun e he ↦ ?_⟩
  · refine (Metric.le_infDist hne |>.mpr fun x' hx' ↦ ?_).trans hq
    have hx'_orth : ⟪(v : EuclideanSpace ℝ (Fin d)), x'⟫ = 0 := by
      simpa using (mem_diskSet_iff.mp hx').1
    calc |⟪(v : EuclideanSpace ℝ (Fin d)), q⟫|
        = |⟪(v : EuclideanSpace ℝ (Fin d)), q + x'⟫| := by
          rw [inner_add_right, hx'_orth, add_zero]
      _ ≤ ‖(v : EuclideanSpace ℝ (Fin d))‖ * ‖q + x'‖ := abs_real_inner_le_norm _ _
      _ = dist (-q) x' := by
          rw [hv_norm, one_mul, dist_eq_norm, show -q - x' = -(q + x') by abel, norm_neg]
  · have hsub : |⟪e, q⟫| - r ≤ Metric.infDist (-q) (diskSet d v 0 r) := by
      refine (Metric.le_infDist hne).mpr fun x' hx' ↦ ?_
      have hx'_norm : ‖x'‖ ≤ r := by simpa using (mem_diskSet_iff.mp hx').2
      have htri : |⟪e, q⟫| ≤ r + dist (-q) x' := by
        calc |⟪e, q⟫|
            = |⟪e, (q + x') - x'⟫| := by rw [add_sub_cancel_right]
          _ = |⟪e, q + x'⟫ - ⟪e, x'⟫| := by rw [inner_sub_right]
          _ ≤ |⟪e, q + x'⟫| + |⟪e, x'⟫| := abs_sub _ _
          _ ≤ ‖e‖ * ‖q + x'‖ + ‖e‖ * ‖x'‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ = dist (-q) x' + ‖x'‖ := by
              rw [he, one_mul, one_mul, dist_eq_norm, show -q - x' = -(q + x') by abel, norm_neg]
          _ ≤ r + dist (-q) x' := by linarith
      linarith
    linarith

private lemma volume_infDist_diskSet_le {d : ℕ} (hd : 2 ≤ d)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (htr : t ≤ r) :
    volume {z : EuclideanSpace ℝ (Fin d) |
        Metric.infDist (w₀ - z) (diskSet d v 0 r) ≤ t} ≤
      ENNReal.ofReal (2 * (4 : ℝ) ^ (d - 1) * t * r ^ (d - 1)) := by
  have hd1 : 1 ≤ d := by omega
  let i₀ : Fin d := ⟨0, hd1⟩
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero_eq hd1 v
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he_mp : MeasurePreserving e volume volume :=
    b.measurePreserving_measurableEquiv.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have he_apply : ∀ (q : EuclideanSpace ℝ (Fin d)) (k : Fin d), e q k = ⟪b k, q⟫ :=
    fun q k ↦ b.repr_apply_apply q k
  let B_coord : Fin d → Set ℝ := fun k ↦
    if k = i₀ then Set.Icc (-t) t else Set.Icc (-(2 * r)) (2 * r)
  have hsub : {z : EuclideanSpace ℝ (Fin d) | Metric.infDist (w₀ - z) (diskSet d v 0 r) ≤ t} ⊆
      (fun z ↦ z - w₀) ⁻¹' (e ⁻¹' Set.pi Set.univ B_coord) := by
    intro z hz
    have hq : Metric.infDist (-(z - w₀)) (diskSet d v 0 r) ≤ t := by
      rw [neg_sub]
      exact hz
    obtain ⟨hv_le, he_le⟩ := inner_le_of_infDist_diskSet_le v hr.le hq
    intro k _
    rw [he_apply]
    dsimp [B_coord]
    split_ifs with hk
    · subst hk
      rw [hb0]
      exact abs_le.mp hv_le
    · have hbk_norm : ‖b k‖ = 1 := b.orthonormal.1 k
      have hrt : |⟪b k, z - w₀⟫| ≤ 2 * r :=
        (he_le (b k) hbk_norm).trans (by linarith)
      exact abs_le.mp hrt
  refine (measure_mono hsub).trans ?_
  have htrans : volume ((fun z : EuclideanSpace ℝ (Fin d) ↦ z - w₀) ⁻¹'
      (e ⁻¹' Set.pi Set.univ B_coord)) = volume (e ⁻¹' Set.pi Set.univ B_coord) := by
    simp only [sub_eq_add_neg, measure_preimage_add_right]
  rw [htrans, he_mp.measure_preimage_equiv (Set.pi Set.univ B_coord),
    MeasureTheory.volume_pi, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi0 : volume (B_coord i₀) = ENNReal.ofReal (2 * t) := by
    simp only [B_coord, ↓reduceIte, Real.volume_Icc]
    ring_nf
  have hrest : ∏ k ∈ Finset.univ.erase i₀, volume (B_coord k) =
      ENNReal.ofReal ((4 * r) ^ (d - 1)) := by
    have hcongr : ∀ k ∈ Finset.univ.erase i₀,
        volume (B_coord k) = ENNReal.ofReal (4 * r) := fun k hk ↦ by
      have hne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      simp only [B_coord, hne, ↓reduceIte, Real.volume_Icc]
      ring_nf
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
      ENNReal.ofReal_pow (by positivity)]
  rw [hi0, hrest, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congr_arg ENNReal.ofReal ?_)
  rw [mul_pow]
  ring

private lemma map_pair_pi_eq_prod {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {i j : ι} (hij : i ≠ j) :
    (Measure.pi (fun _ : ι ↦ μ)).map (fun z ↦ (z i, z j)) = μ.prod μ := by
  classical
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have hm : Measurable (fun z : ι → α ↦ (z i, z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun z : ι → α ↦ (z i, z j)) ⁻¹' (s ×ˢ t) =
      Set.pi Set.univ (fun k ↦ if k = i then s else if k = j then t else Set.univ) := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ_pi]
    constructor
    · rintro ⟨hzi, hzj⟩ k
      split_ifs with hki hkj
      · exact hki ▸ hzi
      · exact hkj ▸ hzj
      · trivial
    · intro h
      have hi := h i
      have hj := h j
      simp only [↓reduceIte, hij.symm] at hi hj
      exact ⟨hi, hj⟩
  rw [hpre, Measure.pi_pi]
  let f : ι → ℝ≥0∞ := fun k ↦ μ (if k = i then s else if k = j then t else Set.univ)
  change ∏ k ∈ Finset.univ, f k = μ s * μ t
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hfi : f i = μ s := by simp [f]
  have hfj : f j = μ t := by simp [f, hij.symm]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [f, hki, hkj]
  rw [hfi, hfj, hrest, mul_one]

/-- **Probabilistic existence of non-interacting disk shifts**: for every dimension $d \ge 2$ and
moment-vanishing weight function $g$, there exists $C > 0$ depending only on $(d, g)$ such that
for every $m \in \mathbb{N}$, unit-vector family $u : \mathrm{Fin}\,m \to \mathbb{S}^{d - 1}$, and
scales $0 < \rho < r$, there exist centers $z_1, \dots, z_m \in B_{1/4}(0)$ satisfying
$$\mathcal{D}_{\mathcal{Z}} \le C m \rho^2 r^{d - 1}.$$ -/
theorem exists_shifts_shiftDiscrepancy_le (d : ℕ) (hd : 2 ≤ d) (g : ℝ → ℝ)
    (hg : IsMomentWeight d g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ)
      (u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      {r ρ : ℝ} (hr : 0 < r), 0 < ρ → ρ < r →
      ∃ z : Fin m → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin m, z i ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) ∧
        shiftDiscrepancy d hd g m u z r hr ρ ≤ C * (m : ℝ) * ρ ^ 2 * r ^ (d - 1) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_ne_zero : volume B ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by norm_num))
      (measure_mono Metric.ball_subset_closedBall))
  have hB_ne_top : volume B ≠ (⊤ : ℝ≥0∞) := (isCompact_closedBall 0 (1 / 4)).measure_lt_top.ne
  have hvolB_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_ne_zero hB_ne_top
  let cg2 : ℝ := ∫ s in Set.Icc (-1 : ℝ) 1, |g s| * s ^ 2
  have hcg2_nonneg : 0 ≤ cg2 :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦ by positivity
  let C₀ : ℝ := (volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) * cg2
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  let C : ℝ := C₀ + 1
  refine ⟨C, by positivity, fun m u {r ρ} hr hρ hρr ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
    simp
  have hm : 1 ≤ m := hm_pos
  let μB : Measure (EuclideanSpace ℝ (Fin d)) := (volume B)⁻¹ • volume.restrict B
  have : IsProbabilityMeasure μB :=
    ⟨by rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hB_ne_zero hB_ne_top]⟩
  let P : Measure (Fin m → EuclideanSpace ℝ (Fin d)) := Measure.pi (fun _ : Fin m ↦ μB)
  have hμB_B : μB B = 1 := by
    rw [smul_apply, Measure.restrict_apply hB_meas, inter_self, smul_eq_mul,
      ENNReal.inv_mul_cancel hB_ne_zero hB_ne_top]
  have hP_supp : P {z : Fin m → EuclideanSpace ℝ (Fin d) | ∀ i : Fin m, z i ∈ B}ᶜ = 0 := by
    have hset : {z : Fin m → EuclideanSpace ℝ (Fin d) | ∀ i : Fin m, z i ∈ B} =
        Set.pi Set.univ (fun _ : Fin m ↦ B) := by
      ext z; simp
    have hm_pi : MeasurableSet (Set.pi Set.univ (fun _ : Fin m ↦ B)) :=
      MeasurableSet.univ_pi fun _ ↦ hB_meas
    rw [hset, prob_compl_eq_zero_iff hm_pi, Measure.pi_pi]
    simp [hμB_B]
  let lam₀ : Fin m → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ diskMeasure d hd (u j) 0 1 one_pos
  let μS : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have : IsFiniteMeasure μS := ⟨by simp [μS]⟩
  let K : Fin m → (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun j z p ↦ |g p.2| * |diskUnionDist d m u z r
      (z j + r • p.1 + (p.2 * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - ρ * (|p.2|)|
  have hg_cont : Continuous g := hg.continuous
  have hK_cont : ∀ j : Fin m,
      Continuous (Function.uncurry (K j)) := fun j ↦ by
    have harg : Continuous
        (fun q : (Fin m → EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          (q.1, q.1 j + r • q.2.1 + (q.2.2 * ρ) • (u j : EuclideanSpace ℝ (Fin d)))) := by
      fun_prop
    have hdu := (continuous_uncurry_diskUnionDist hm u hr.le).comp harg
    exact ((hg_cont.abs.comp (continuous_snd.comp continuous_snd)).mul
      ((hdu.sub (continuous_const.mul (continuous_abs.comp
        (continuous_snd.comp continuous_snd)))).abs))
  have h_ofReal_eq : ∀ z : Fin m → EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (shiftDiscrepancy d hd g m u z r hr ρ) =
        ENNReal.ofReal (m : ℝ)⁻¹ * ∑ j : Fin m,
          ∫⁻ p, ENNReal.ofReal (K j z p) ∂((lam₀ j).prod μS) := fun z ↦ by
    rw [shiftDiscrepancy_def, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg m)),
      ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        integral_nonneg fun x ↦ setIntegral_nonneg measurableSet_Icc fun s _ ↦ by positivity]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let Hx : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ∫ s in Set.Icc (-1 : ℝ) 1,
        |g s| * |diskUnionDist d m u z r
          (x + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - ρ * (|s|)|
    have hHx_cont : Continuous Hx := by
      have heq_iv : Hx = fun x ↦ ∫ s in (-1 : ℝ)..1,
          |g s| * |diskUnionDist d m u z r
            (x + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - ρ * (|s|)| := by
        ext x
        rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      rw [heq_iv]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) (-1) 1
    have hmap_eq : ∫ x, Hx x ∂diskMeasure d hd (u j) (z j) r hr =
        ∫ y, Hx (z j + r • y) ∂(lam₀ j) := by
      rw [diskMeasure_eq_map_zero_one d hd (u j) (z j) r hr,
        integral_map (by fun_prop : Measurable _).aemeasurable hHx_cont.aestronglyMeasurable]
    obtain ⟨B_max, hB_max⟩ := (isCompact_diskSet d (u j) 0 1).exists_bound_of_continuousOn
      (hHx_cont.comp (by fun_prop : Continuous fun y ↦ z j + r • y)).continuousOn
    have hHy_int : Integrable (fun y ↦ Hx (z j + r • y)) (lam₀ j) := by
      refine Integrable.of_bound
        (hHx_cont.comp (by fun_prop)).aestronglyMeasurable (max B_max 0) ?_
      filter_upwards [ae_iff.mpr (diskMeasure_compl_diskSet_eq_zero d hd (u j) 0 1 one_pos)]
        with y hy
      exact (hB_max y hy).trans (le_max_left _ _)
    rw [hmap_eq, ofReal_integral_eq_lintegral_ofReal hHy_int
      (Filter.Eventually.of_forall fun y ↦
        setIntegral_nonneg measurableSet_Icc fun s _ ↦ by positivity),
      lintegral_prod _ (by
        exact ((hK_cont j).comp (continuous_const.prodMk continuous_id)
          ).measurable.ennreal_ofReal.aemeasurable)]
    refine lintegral_congr fun y ↦ ?_
    have hs_int : Integrable (fun s ↦ K j z (y, s)) μS :=
      ((hK_cont j).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        ).integrableOn_Icc
    exact ofReal_integral_eq_lintegral_ofReal hs_int
      (Filter.Eventually.of_forall fun s ↦ by dsimp [K]; positivity)
  have hpair_prob : ∀ (j i : Fin m), i ≠ j →
      ∀ (y : EuclideanSpace ℝ (Fin d)) {s : ℝ}, s ∈ Set.Icc (-1 : ℝ) 1 →
      P {z : Fin m → EuclideanSpace ℝ (Fin d) |
        Metric.infDist ((z j + r • y + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - z i)
          (diskSet d (u i) 0 r) ≤ ρ * |s|} ≤
        ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) *
          (ρ * |s|) * r ^ (d - 1)) := fun j i hij y {s} hs ↦ by
    have hs_abs : |s| ≤ 1 := abs_le.mpr hs
    have ht0 : 0 ≤ ρ * |s| := by positivity
    have htr : ρ * |s| ≤ r := by
      calc ρ * |s| ≤ ρ * 1 := mul_le_mul_of_nonneg_left hs_abs hρ.le
        _ ≤ r := by linarith
    let E_pair : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {q | Metric.infDist ((q.2 + r • y + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - q.1)
        (diskSet d (u i) 0 r) ≤ ρ * |s|}
    have hE_meas : MeasurableSet E_pair :=
      (isClosed_le ((Metric.continuous_infDist_pt _).comp (by fun_prop))
        continuous_const).measurableSet
    have hpre_eq : {z : Fin m → EuclideanSpace ℝ (Fin d) |
        Metric.infDist ((z j + r • y + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - z i)
          (diskSet d (u i) 0 r) ≤ ρ * |s|} = (fun z ↦ (z i, z j)) ⁻¹' E_pair := rfl
    rw [hpre_eq, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
        hE_meas, map_pair_pi_eq_prod μB hij, Measure.prod_apply_symm hE_meas]
    have hslice_le : ∀ zj : EuclideanSpace ℝ (Fin d),
        μB ((fun zi ↦ (zi, zj)) ⁻¹' E_pair) ≤
          ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) *
            (ρ * |s|) * r ^ (d - 1)) := fun zj ↦ by
      have hμB_le : μB ((fun zi ↦ (zi, zj)) ⁻¹' E_pair) ≤
          (volume B)⁻¹ * volume ((fun zi ↦ (zi, zj)) ⁻¹' E_pair) := by
        dsimp [μB]
        rw [smul_apply, smul_eq_mul]
        exact mul_le_mul_right (Measure.restrict_apply_le B _) _
      refine hμB_le.trans ?_
      have hvol := volume_infDist_diskSet_le hd (u i)
        (zj + r • y + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) hr ht0 htr
      have hinv_eq : (volume B)⁻¹ = ENNReal.ofReal (volume B).toReal⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hvolB_pos, ENNReal.ofReal_toReal hB_ne_top]
      calc (volume B)⁻¹ * volume ((fun zi ↦ (zi, zj)) ⁻¹' E_pair)
          ≤ ENNReal.ofReal (volume B).toReal⁻¹ *
              ENNReal.ofReal (2 * (4 : ℝ) ^ (d - 1) * (ρ * |s|) * r ^ (d - 1)) := by
            rw [hinv_eq]
            exact mul_le_mul_right hvol _
        _ = ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) *
              (ρ * |s|) * r ^ (d - 1)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            ring_nf
    calc ∫⁻ zj, μB ((fun zi ↦ (zi, zj)) ⁻¹' E_pair) ∂μB
        ≤ ∫⁻ _zj, ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) *
            (ρ * |s|) * r ^ (d - 1)) ∂μB := lintegral_mono hslice_le
      _ = ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) *
            (ρ * |s|) * r ^ (d - 1)) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hexp_le : ∫⁻ z, ENNReal.ofReal (shiftDiscrepancy d hd g m u z r hr ρ) ∂P ≤
      ENNReal.ofReal (C₀ * (m : ℝ) * ρ ^ 2 * r ^ (d - 1)) := by
    simp_rw [h_ofReal_eq]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ by
      exact Measurable.lintegral_prod_right'
        (hK_cont j).measurable.ennreal_ofReal)]
    rw [lintegral_finsetSum Finset.univ
      (f := fun j z ↦ ∫⁻ p, ENNReal.ofReal (K j z p) ∂((lam₀ j).prod μS)) fun j _ ↦
        Measurable.lintegral_prod_right' (hK_cont j).measurable.ennreal_ofReal]
    have hj_bound : ∀ j : Fin m,
        ∫⁻ z, (∫⁻ p, ENNReal.ofReal (K j z p) ∂((lam₀ j).prod μS)) ∂P ≤
          ENNReal.ofReal (C₀ * (m : ℝ) * ρ ^ 2 * r ^ (d - 1)) := fun j ↦ by
      rw [lintegral_lintegral_swap (hK_cont j).measurable.ennreal_ofReal.aemeasurable]
      have hae_prod : ∀ᵐ p ∂((lam₀ j).prod μS),
          p.1 ∈ diskSet d (u j) 0 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
        have h1 : ∀ᵐ y ∂(lam₀ j), y ∈ diskSet d (u j) 0 1 :=
          ae_iff.mpr (diskMeasure_compl_diskSet_eq_zero d hd (u j) 0 1 one_pos)
        have h2 : ∀ᵐ s ∂μS, s ∈ Set.Icc (-1 : ℝ) 1 :=
          ae_restrict_mem measurableSet_Icc
        exact (Measure.quasiMeasurePreserving_fst.ae h1).and
          (Measure.quasiMeasurePreserving_snd.ae h2)
      have hp_bound : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ,
          p.1 ∈ diskSet d (u j) 0 1 → p.2 ∈ Set.Icc (-1 : ℝ) 1 →
          ∫⁻ z, ENNReal.ofReal (K j z p) ∂P ≤
            ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) * (m : ℝ) *
              ρ ^ 2 * r ^ (d - 1) * (|g p.2| * p.2 ^ 2)) := fun ⟨y, s⟩ hy hs ↦ by
        let Ev : Fin m → Set (Fin m → EuclideanSpace ℝ (Fin d)) := fun i ↦
          {z | Metric.infDist ((z j + r • y + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - z i)
            (diskSet d (u i) 0 r) ≤ ρ * |s|}
        have hEv_meas : ∀ i : Fin m, MeasurableSet (Ev i) := fun i ↦
          (isClosed_le ((Metric.continuous_infDist_pt _).comp
            ((((continuous_apply j).add continuous_const).add continuous_const).sub
              (continuous_apply i))) continuous_const).measurableSet
        have hpt : ∀ z : Fin m → EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (K j z (y, s)) ≤
              ENNReal.ofReal (|g s| * (ρ * |s|)) *
                ∑ i ∈ Finset.univ.erase j, (Ev i).indicator 1 z := fun z ↦ by
          have hreal := abs_diskUnionDist_sub_le_sum_indicator u z hr.le hρ.le j hy s
          have hmul := mul_le_mul_of_nonneg_left hreal (abs_nonneg (g s))
          refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
          rw [← mul_assoc, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by split_ifs <;> norm_num)]
          gcongr with i
          by_cases hmem : z ∈ Ev i
          · have hmem' : Metric.infDist
                ((z j + r • y + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - z i)
                (diskSet d (u i) 0 r) ≤ ρ * |s| := hmem
            simp [Set.indicator_of_mem hmem, hmem']
          · have hmem' : ¬Metric.infDist
                ((z j + r • y + (s * ρ) • (u j : EuclideanSpace ℝ (Fin d))) - z i)
                (diskSet d (u i) 0 r) ≤ ρ * |s| := hmem
            simp [Set.indicator_of_notMem hmem, hmem']
        refine (lintegral_mono hpt).trans ?_
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ ↦
            measurable_one.indicator (hEv_meas i)),
          lintegral_finsetSum _ fun i _ ↦ measurable_one.indicator (hEv_meas i)]
        have hsum_le : ∑ i ∈ Finset.univ.erase j, ∫⁻ z, (Ev i).indicator 1 z ∂P ≤
            (m : ℝ≥0∞) * ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) *
              (ρ * |s|) * r ^ (d - 1)) := by
          calc ∑ i ∈ Finset.univ.erase j, ∫⁻ z, (Ev i).indicator 1 z ∂P
              = ∑ i ∈ Finset.univ.erase j, P (Ev i) :=
                Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_one (hEv_meas i)
            _ ≤ ∑ _i ∈ Finset.univ.erase j,
                  ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) *
                    (ρ * |s|) * r ^ (d - 1)) :=
                Finset.sum_le_sum fun i hi ↦ hpair_prob j i (Finset.mem_erase.mp hi).1 y hs
            _ = ((Finset.univ.erase j).card : ℝ≥0∞) *
                  ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) *
                    (ρ * |s|) * r ^ (d - 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) *
                  (ρ * |s|) * r ^ (d - 1)) := by
                gcongr
                exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := j)).trans_eq
                  (Finset.card_fin m)
        refine (mul_le_mul_right hsum_le _).trans ?_
        rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
          ← ENNReal.ofReal_mul (by positivity)]
        refine le_of_eq (congr_arg ENNReal.ofReal ?_)
        have hsq_s : |s| * |s| = s ^ 2 := by rw [← sq_abs]; ring
        calc |g s| * (ρ * |s|) *
              ((m : ℝ) * ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) * (ρ * |s|) * r ^ (d - 1)))
            = (volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) * (m : ℝ) * ρ ^ 2 * r ^ (d - 1) *
                (|g s| * (|s| * |s|)) := by ring
          _ = (volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) * (m : ℝ) * ρ ^ 2 * r ^ (d - 1) *
                (|g s| * s ^ 2) := by rw [hsq_s]
      refine (lintegral_mono_ae (hae_prod.mono fun p hp ↦ hp_bound p hp.1 hp.2)).trans ?_
      have hprod_const :
          ∫⁻ p, ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) * (m : ℝ) *
              ρ ^ 2 * r ^ (d - 1) * (|g p.2| * p.2 ^ 2)) ∂((lam₀ j).prod μS) =
            ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) * (m : ℝ) *
              ρ ^ 2 * r ^ (d - 1)) * ∫⁻ s, ENNReal.ofReal (|g s| * s ^ 2) ∂μS := by
        rw [lintegral_prod _ (by fun_prop)]
        trans ∫⁻ _ : EuclideanSpace ℝ (Fin d),
          (ENNReal.ofReal ((volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) * (m : ℝ) *
            ρ ^ 2 * r ^ (d - 1)) * ∫⁻ s, ENNReal.ofReal (|g s| * s ^ 2) ∂μS) ∂(lam₀ j)
        · refine lintegral_congr fun _ ↦ ?_
          simp only [ENNReal.ofReal_mul
            (p := (volume B).toReal⁻¹ * 2 * (4 : ℝ) ^ (d - 1) * (m : ℝ) * ρ ^ 2 * r ^ (d - 1))
            (by positivity)]
          exact lintegral_const_mul _ (by fun_prop)
        · rw [lintegral_const, measure_univ, mul_one]
      have hcg2_eq : ∫⁻ s, ENNReal.ofReal (|g s| * s ^ 2) ∂μS = ENNReal.ofReal cg2 :=
        (ofReal_integral_eq_lintegral_ofReal
          (f := fun s ↦ |g s| * s ^ 2) (μ := μS)
          (by fun_prop : Continuous fun s ↦ |g s| * s ^ 2).integrableOn_Icc
          (Filter.Eventually.of_forall fun s ↦ by positivity)).symm
      rw [hprod_const, hcg2_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine le_of_eq (congr_arg ENNReal.ofReal ?_)
      dsimp [C₀, cg2]
      ring
    calc ENNReal.ofReal (m : ℝ)⁻¹ * ∑ j : Fin m,
            ∫⁻ z, (∫⁻ p, ENNReal.ofReal (K j z p) ∂((lam₀ j).prod μS)) ∂P
        ≤ ENNReal.ofReal (m : ℝ)⁻¹ * ∑ _j : Fin m,
            ENNReal.ofReal (C₀ * (m : ℝ) * ρ ^ 2 * r ^ (d - 1)) := by
          gcongr with j
          exact hj_bound j
      _ = ENNReal.ofReal (C₀ * (m : ℝ) * ρ ^ 2 * r ^ (d - 1)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast m,
            ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg m)),
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), ENNReal.ofReal_one, one_mul]
  by_contra hnone
  push Not at hnone
  have hae_gt : ∀ᵐ z ∂P,
      ENNReal.ofReal (C * (m : ℝ) * ρ ^ 2 * r ^ (d - 1)) ≤
        ENNReal.ofReal (shiftDiscrepancy d hd g m u z r hr ρ) := by
    filter_upwards [ae_iff.mpr hP_supp] with z hz
    exact ENNReal.ofReal_le_ofReal (hnone z hz).le
  have hlower : ENNReal.ofReal (C * (m : ℝ) * ρ ^ 2 * r ^ (d - 1)) ≤
      ∫⁻ z, ENNReal.ofReal (shiftDiscrepancy d hd g m u z r hr ρ) ∂P := by
    calc ENNReal.ofReal (C * (m : ℝ) * ρ ^ 2 * r ^ (d - 1))
        = ∫⁻ _z, ENNReal.ofReal (C * (m : ℝ) * ρ ^ 2 * r ^ (d - 1)) ∂P := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono_ae hae_gt
  have hstrict : ENNReal.ofReal (C₀ * (m : ℝ) * ρ ^ 2 * r ^ (d - 1)) <
      ENNReal.ofReal (C * (m : ℝ) * ρ ^ 2 * r ^ (d - 1)) := by
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr ?_
    have hpos_scale : 0 < (m : ℝ) * ρ ^ 2 * r ^ (d - 1) := by positivity
    dsimp [C]
    linarith
  exact (hstrict.trans_le (hlower.trans hexp_le)).false

end ShiftDiscrepancy

end Papers.arxiv_2608_13374
