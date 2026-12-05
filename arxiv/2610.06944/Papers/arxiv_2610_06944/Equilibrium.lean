module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alper Ferudun, "Equilibria of
   Inverse-Square Repulsion on the Line Are Arithmetic Progressions", arXiv:2610.06944 (v1),
   https://arxiv.org/abs/2610.06944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Equilibria on the Real Line and Increasing Enumerations

This module formalizes Riesz $s$-equilibria on the real line and their bi-infinite increasing
enumerations, proved under standard Lean axioms.

For $s > 1$, an $s$-equilibrium $X \subseteq \mathbb{R}$ is a nontrivial locally finite set at
which the total inverse-$s$-power force is finite and the net signed force vanishes at every
point. Summability of the total force at a single point already enforces local finiteness and
uniform finite-point density bounds (`finite_Icc_and_ncard_le_of_summable_at_one_point`) as well as
total-force summability at every real point. Every $s$-equilibrium is unbounded above and below and
therefore admits a strictly increasing enumeration $a : \mathbb{Z} \to \mathbb{R}$ with
$a_n \to \pm\infty$ as $n \to \pm\infty$, unique up to integer index shifts.

## Main declarations

* `Papers.«arxiv-2610.06944».IsLocallyFiniteSet`: subsets of $\mathbb{R}$ whose intersection with
  every closed interval $[a, b]$ is finite.
* `Papers.«arxiv-2610.06944».IsSEquilibrium`: nontrivial locally finite subsets $X \subseteq
  \mathbb{R}$ with summable inverse-$s$-power total force and zero signed net force at every
  point.
* `Papers.«arxiv-2610.06944».IsIncreasingEnumeration`: strictly increasing bijections from
  $\mathbb{Z}$ onto $X \subseteq \mathbb{R}$.
* `Papers.«arxiv-2610.06944».gapSeq`, `Papers.«arxiv-2610.06944».leftForce`,
  `Papers.«arxiv-2610.06944».rightForce`: consecutive gaps $g_n = a_{n+1} - a_n$ and one-sided
  forces $F_n^-$, $F_n^+$, with force balance $F_n^- = F_n^+$ (`leftForce_eq_rightForce`).

## Source correspondence

* `def:eq` (`eq:E1`, `eq:E2`) and the single-point finiteness remark: `IsLocallyFiniteSet`,
  `IsSEquilibrium`, `finite_Icc_and_ncard_le_of_summable_at_one_point`,
  `isLocallyFiniteSet_of_summable_at_one_point`, `summable_at_all_points_of_summable_at_one_point`.
* `lem:order`: `IsSEquilibrium.not_bddAbove`, `IsSEquilibrium.not_bddBelow`,
  `IsSEquilibrium.exists_increasing_enumeration`, `increasing_enumeration_unique_shift`,
  `IsIncreasingEnumeration.tendsto_atTop`, `IsIncreasingEnumeration.tendsto_atBot`.
* `sec:gaps` one-sided forces: `gapSeq`, `leftForce`, `rightForce`, `leftForce_eq_rightForce`.
-/

@[expose] public section

open Filter
open scoped Pointwise Topology

namespace Papers.arxiv_2610_06944

/-! ### Locally finite sets and $s$-equilibria on $\mathbb{R}$ -/

/-- A subset $X \subseteq \mathbb{R}$ is locally finite in the sense of configurations on the line
if every closed interval $[a, b]$ contains only finitely many points of $X$. -/
def IsLocallyFiniteSet (X : Set ℝ) : Prop :=
  ∀ a b : ℝ, (X ∩ Set.Icc a b).Finite

/-- Unfolding characterization of `IsLocallyFiniteSet`. -/
theorem isLocallyFiniteSet_def (X : Set ℝ) :
    IsLocallyFiniteSet X = ∀ a b : ℝ, (X ∩ Set.Icc a b).Finite :=
  rfl

@[simp, grind =]
theorem isLocallyFiniteSet_iff {X : Set ℝ} :
    IsLocallyFiniteSet X ↔ ∀ a b : ℝ, (X ∩ Set.Icc a b).Finite :=
  Iff.rfl

/-- Local finiteness via closed intervals is equivalent to having finite intersection with every
bounded subset of $\mathbb{R}$. -/
theorem isLocallyFiniteSet_iff_isBounded {X : Set ℝ} :
    IsLocallyFiniteSet X ↔ ∀ B : Set ℝ, Bornology.IsBounded B → (X ∩ B).Finite := by
  refine ⟨fun h B hB ↦ ?_, fun h a b ↦ h (Set.Icc a b) (Metric.isBounded_Icc a b)⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hB
  refine (h (-R) R).subset fun x hx ↦ ⟨hx.1, ?_⟩
  have hxB := hR hx.2
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hxB
  exact hxB

/-- A locally finite subset of $\mathbb{R}$ has finite intersection with every bounded set. -/
theorem IsLocallyFiniteSet.finite_inter_isBounded {X B : Set ℝ}
    (hX : IsLocallyFiniteSet X) (hB : Bornology.IsBounded B) :
    (X ∩ B).Finite :=
  isLocallyFiniteSet_iff_isBounded.mp hX B hB

/-- A locally finite subset of $\mathbb{R}$ meets every closed interval $[a, b]$ in a finite set. -/
theorem IsLocallyFiniteSet.finite_inter_Icc {X : Set ℝ} (hX : IsLocallyFiniteSet X) (a b : ℝ) :
    (X ∩ Set.Icc a b).Finite :=
  hX a b

/-- A locally finite subset of $\mathbb{R}$ meets every open interval $(a, b)$ in a finite set. -/
theorem IsLocallyFiniteSet.finite_inter_Ioo {X : Set ℝ} (hX : IsLocallyFiniteSet X) (a b : ℝ) :
    (X ∩ Set.Ioo a b).Finite :=
  (hX a b).subset (Set.inter_subset_inter_right X Set.Ioo_subset_Icc_self)

/-- A locally finite subset of $\mathbb{R}$ meets every half-open interval $[a, b)$ in a finite
set. -/
theorem IsLocallyFiniteSet.finite_inter_Ico {X : Set ℝ} (hX : IsLocallyFiniteSet X) (a b : ℝ) :
    (X ∩ Set.Ico a b).Finite :=
  (hX a b).subset (Set.inter_subset_inter_right X Set.Ico_subset_Icc_self)

/-- A locally finite subset of $\mathbb{R}$ meets every half-open interval $(a, b]$ in a finite
set. -/
theorem IsLocallyFiniteSet.finite_inter_Ioc {X : Set ℝ} (hX : IsLocallyFiniteSet X) (a b : ℝ) :
    (X ∩ Set.Ioc a b).Finite :=
  (hX a b).subset (Set.inter_subset_inter_right X Set.Ioc_subset_Icc_self)

/-- Reflection across the origin preserves local finiteness on $\mathbb{R}$. -/
theorem IsLocallyFiniteSet.neg {X : Set ℝ} (hX : IsLocallyFiniteSet X) :
    IsLocallyFiniteSet (-X) := by
  intro a b
  have hsub : (-X) ∩ Set.Icc a b ⊆ (fun x : ℝ ↦ -x) '' (X ∩ Set.Icc (-b) (-a)) := by
    rintro x ⟨hxX, hab⟩
    refine ⟨-x, ⟨Set.mem_neg.mp hxX, ?_⟩, neg_neg x⟩
    exact ⟨neg_le_neg hab.2, neg_le_neg hab.1⟩
  exact ((hX (-b) (-a)).image _).subset hsub

/-- An $s$-equilibrium on $\mathbb{R}$ is a nontrivial locally finite subset $X \subseteq
\mathbb{R}$ such that for every $x \in X$, the total inverse-$s$-power force
$\sum_{y \in X \setminus \{x\}} |y - x|^{-s}$ is summable and the signed net force
$\sum_{y \in X \setminus \{x\}} \mathrm{sgn}(y - x) |y - x|^{-s}$ vanishes. -/
def IsSEquilibrium (s : ℝ) (X : Set ℝ) : Prop :=
  X.Nontrivial ∧ IsLocallyFiniteSet X ∧
    (∀ x ∈ X, Summable fun y : ↑(X \ {x}) ↦ |(y : ℝ) - x| ^ (-s)) ∧
    (∀ x ∈ X, ∑' y : ↑(X \ {x}), Real.sign ((y : ℝ) - x) * |(y : ℝ) - x| ^ (-s) = 0)

/-- Unfolding characterization of `IsSEquilibrium`. -/
theorem isSEquilibrium_def (s : ℝ) (X : Set ℝ) :
    IsSEquilibrium s X =
      (X.Nontrivial ∧ IsLocallyFiniteSet X ∧
        (∀ x ∈ X, Summable fun y : ↑(X \ {x}) ↦ |(y : ℝ) - x| ^ (-s)) ∧
        (∀ x ∈ X, ∑' y : ↑(X \ {x}), Real.sign ((y : ℝ) - x) * |(y : ℝ) - x| ^ (-s) = 0)) :=
  rfl

@[simp, grind =]
theorem isSEquilibrium_iff {s : ℝ} {X : Set ℝ} :
    IsSEquilibrium s X ↔
      X.Nontrivial ∧ IsLocallyFiniteSet X ∧
        (∀ x ∈ X, Summable fun y : ↑(X \ {x}) ↦ |(y : ℝ) - x| ^ (-s)) ∧
        (∀ x ∈ X, ∑' y : ↑(X \ {x}), Real.sign ((y : ℝ) - x) * |(y : ℝ) - x| ^ (-s) = 0) :=
  Iff.rfl

/-- Every $s$-equilibrium contains at least two distinct points. -/
theorem IsSEquilibrium.nontrivial {s : ℝ} {X : Set ℝ} (hX : IsSEquilibrium s X) :
    X.Nontrivial :=
  hX.1

/-- Every $s$-equilibrium is locally finite on $\mathbb{R}$. -/
theorem IsSEquilibrium.locallyFinite {s : ℝ} {X : Set ℝ} (hX : IsSEquilibrium s X) :
    IsLocallyFiniteSet X :=
  hX.2.1

/-- Total inverse-$s$-power force is summable at every point of an $s$-equilibrium. -/
theorem IsSEquilibrium.summable_total_force {s : ℝ} {X : Set ℝ} (hX : IsSEquilibrium s X)
    {x : ℝ} (hx : x ∈ X) :
    Summable fun y : ↑(X \ {x}) ↦ |(y : ℝ) - x| ^ (-s) :=
  hX.2.2.1 x hx

/-- Signed net force vanishes at every point of an $s$-equilibrium. -/
theorem IsSEquilibrium.net_force_eq_zero {s : ℝ} {X : Set ℝ} (hX : IsSEquilibrium s X)
    {x : ℝ} (hx : x ∈ X) :
    ∑' y : ↑(X \ {x}), Real.sign ((y : ℝ) - x) * |(y : ℝ) - x| ^ (-s) = 0 :=
  hX.2.2.2 x hx

/-- Total-force summability makes the signed net-force series absolutely summable at every point
of an $s$-equilibrium. -/
theorem IsSEquilibrium.summable_net_force {s : ℝ} {X : Set ℝ} (hX : IsSEquilibrium s X)
    {x : ℝ} (hx : x ∈ X) :
    Summable fun y : ↑(X \ {x}) ↦ Real.sign ((y : ℝ) - x) * |(y : ℝ) - x| ^ (-s) := by
  refine Summable.of_norm_bounded (hX.summable_total_force hx) fun y ↦ ?_
  have hpos : 0 ≤ |(y : ℝ) - x| ^ (-s) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
  have hsgn : |Real.sign ((y : ℝ) - x)| ≤ 1 := by
    rcases Real.sign_apply_eq ((y : ℝ) - x) with h | h | h <;> simp [h]
  exact mul_le_of_le_one_left hpos hsgn

private def negDiffEquiv (X : Set ℝ) (x : ℝ) : ↑((-X) \ {x}) ≃ ↑(X \ {-x}) where
  toFun y := ⟨-(y : ℝ), Set.mem_neg.mp y.2.1, fun h ↦ y.2.2 (by
    have h1 : -(y : ℝ) = -x := Set.mem_singleton_iff.mp h
    exact Set.mem_singleton_iff.mpr (by linarith))⟩
  invFun y := ⟨-(y : ℝ), Set.mem_neg.mpr (by simpa using y.2.1), fun h ↦ y.2.2 (by
    have h1 : -(y : ℝ) = x := Set.mem_singleton_iff.mp h
    exact Set.mem_singleton_iff.mpr (by linarith))⟩
  left_inv y := Subtype.ext (neg_neg _)
  right_inv y := Subtype.ext (neg_neg _)

/-- Reflection across the origin preserves $s$-equilibria. -/
theorem IsSEquilibrium.neg {s : ℝ} {X : Set ℝ} (hX : IsSEquilibrium s X) :
    IsSEquilibrium s (-X) := by
  refine ⟨?_, hX.locallyFinite.neg, ?_, ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hX.nontrivial
    exact ⟨-x, Set.mem_neg.mpr (by simpa using hx), -y, Set.mem_neg.mpr (by simpa using hy),
      neg_inj.ne.mpr hxy⟩
  · intro x hx
    have hx' : -x ∈ X := Set.mem_neg.mp hx
    rw [← (negDiffEquiv X x).symm.summable_iff]
    refine (hX.summable_total_force hx').congr fun y ↦ ?_
    have habs : |-(y : ℝ) - x| = |(y : ℝ) - (-x)| := by
      rw [← abs_neg]; ring_nf
    simp [negDiffEquiv, habs]
  · intro x hx
    have hx' : -x ∈ X := Set.mem_neg.mp hx
    rw [← (negDiffEquiv X x).symm.tsum_eq]
    have hterm : (fun y : ↑(X \ {-x}) ↦
        Real.sign (-(y : ℝ) - x) * |-(y : ℝ) - x| ^ (-s)) =
        fun y : ↑(X \ {-x}) ↦ -(Real.sign ((y : ℝ) - (-x)) * |(y : ℝ) - (-x)| ^ (-s)) := by
      ext y
      have hsub : -(y : ℝ) - x = -((y : ℝ) - (-x)) := by ring
      rw [hsub, Real.sign_neg, abs_neg, neg_mul]
    simp only [negDiffEquiv, Equiv.coe_fn_symm_mk]
    rw [hterm, tsum_neg, hX.net_force_eq_zero hx', neg_zero]

/-- If the total inverse-$s$-power force is summable at a single point $x_0$ with $s > 0$, then
every symmetric closed interval $[x_0 - M, x_0 + M]$ ($M \ge 0$) meets $X$ in a finite set of
cardinality at most $1 + M^s \sum_{y \in X \setminus \{x_0\}} |y - x_0|^{-s}$. -/
theorem finite_Icc_and_ncard_le_of_summable_at_one_point {s : ℝ} {X : Set ℝ} {x₀ : ℝ}
    (hs : 0 < s) (hsum : Summable fun y : ↑(X \ {x₀}) ↦ |(y : ℝ) - x₀| ^ (-s))
    {M : ℝ} (hM : 0 ≤ M) :
    (X ∩ Set.Icc (x₀ - M) (x₀ + M)).Finite ∧
      ((X ∩ Set.Icc (x₀ - M) (x₀ + M)).ncard : ℝ) ≤
        1 + M ^ s * ∑' y : ↑(X \ {x₀}), |(y : ℝ) - x₀| ^ (-s) := by
  have htsum_nonneg : 0 ≤ ∑' y : ↑(X \ {x₀}), |(y : ℝ) - x₀| ^ (-s) :=
    tsum_nonneg fun _ ↦ by positivity
  rcases hM.eq_or_lt with rfl | hMpos
  · have hsub : X ∩ Set.Icc (x₀ - 0) (x₀ + 0) ⊆ {x₀} := by
      rintro y ⟨-, hy1, hy2⟩
      exact Set.mem_singleton_iff.mpr (by linarith)
    refine ⟨(Set.finite_singleton x₀).subset hsub, ?_⟩
    have h1 : ((X ∩ Set.Icc (x₀ - 0) (x₀ + 0)).ncard : ℝ) ≤ 1 := by
      exact_mod_cast (Set.ncard_le_ncard hsub (Set.finite_singleton x₀)).trans (by simp)
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (0 : ℝ) ^ s) htsum_nonneg]
  · let S : Set ↑(X \ {x₀}) := {y | (y : ℝ) ∈ Set.Icc (x₀ - M) (x₀ + M)}
    have hlow : ∀ y ∈ S, M ^ (-s) ≤ |(y : ℝ) - x₀| ^ (-s) := fun y hy ↦ by
      have hd_pos : 0 < |(y : ℝ) - x₀| := abs_pos.mpr (sub_ne_zero.mpr y.2.2)
      have hd_le : |(y : ℝ) - x₀| ≤ M :=
        abs_sub_le_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [Real.rpow_neg hMpos.le, Real.rpow_neg hd_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos s) (Real.rpow_le_rpow hd_pos.le hd_le hs.le)
    have hS_fin : S.Finite := by
      have hev := hsum.tendsto_cofinite_zero.eventually
        (gt_mem_nhds (Real.rpow_pos_of_pos hMpos (-s)))
      rw [Filter.Eventually, Filter.mem_cofinite] at hev
      exact hev.subset fun y hy (hlt : |(y : ℝ) - x₀| ^ (-s) < M ^ (-s)) ↦
        not_lt_of_ge (hlow y hy) hlt
    have himg : Subtype.val '' S = (X ∩ Set.Icc (x₀ - M) (x₀ + M)) \ {x₀} := by
      ext y
      simp only [S, Set.mem_image, Subtype.exists, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨z, ⟨hzX, hzne⟩, hzI, hzy⟩ ↦ hzy ▸ ⟨⟨hzX, hzI⟩, hzne⟩,
        fun ⟨⟨hyX, hyI⟩, hyne⟩ ↦ ⟨y, ⟨hyX, hyne⟩, hyI, rfl⟩⟩
    have hdiff_fin : ((X ∩ Set.Icc (x₀ - M) (x₀ + M)) \ {x₀}).Finite := himg ▸ hS_fin.image _
    have hI_sub : X ∩ Set.Icc (x₀ - M) (x₀ + M) ⊆
        insert x₀ ((X ∩ Set.Icc (x₀ - M) (x₀ + M)) \ {x₀}) := by
      intro y hy
      by_cases hyx : y = x₀
      · rw [hyx]; exact Set.mem_insert x₀ _
      · exact Set.mem_insert_of_mem x₀ ⟨hy, hyx⟩
    refine ⟨(hdiff_fin.insert x₀).subset hI_sub, ?_⟩
    have hcard_S : (S.ncard : ℝ) * M ^ (-s) ≤ ∑' y : ↑(X \ {x₀}), |(y : ℝ) - x₀| ^ (-s) := by
      rw [Set.ncard_eq_toFinset_card S hS_fin,
        (by simp : (hS_fin.toFinset.card : ℝ) * M ^ (-s) = ∑ _y ∈ hS_fin.toFinset, M ^ (-s))]
      exact (Finset.sum_le_sum fun y hy ↦ hlow y (hS_fin.mem_toFinset.mp hy)).trans
        (hsum.sum_le_tsum hS_fin.toFinset fun _ _ ↦ by positivity)
    have hmul := mul_le_mul_of_nonneg_left hcard_S (Real.rpow_pos_of_pos hMpos s).le
    have hcancel : M ^ s * ((S.ncard : ℝ) * M ^ (-s)) = (S.ncard : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hMpos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hncard_I : (X ∩ Set.Icc (x₀ - M) (x₀ + M)).ncard ≤ S.ncard + 1 :=
      (Set.ncard_le_ncard hI_sub (hdiff_fin.insert x₀)).trans <|
        (Set.ncard_insert_le _ _).trans_eq <| by
          rw [← himg, Set.ncard_image_of_injective S Subtype.val_injective]
    have hncard_I_real : ((X ∩ Set.Icc (x₀ - M) (x₀ + M)).ncard : ℝ) ≤ (S.ncard : ℝ) + 1 := by
      exact_mod_cast hncard_I
    linarith

/-- Summability of the total inverse-$s$-power force ($s > 0$) at a single point $x_0$ already
implies that $X$ is locally finite. -/
theorem isLocallyFiniteSet_of_summable_at_one_point {s : ℝ} {X : Set ℝ} {x₀ : ℝ}
    (hs : 0 < s) (hsum : Summable fun y : ↑(X \ {x₀}) ↦ |(y : ℝ) - x₀| ^ (-s)) :
    IsLocallyFiniteSet X := by
  intro a b
  let M : ℝ := max 0 (max |a - x₀| |b - x₀|)
  have hfin := (finite_Icc_and_ncard_le_of_summable_at_one_point hs hsum
    (le_max_left 0 (max |a - x₀| |b - x₀|))).1
  refine hfin.subset fun y ⟨hyX, hay, hyb⟩ ↦ ⟨hyX, ?_⟩
  have haM : |a - x₀| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hbM : |b - x₀| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  rw [abs_le] at haM hbM
  exact ⟨by linarith, by linarith⟩

/-- Summability of the total inverse-$s$-power force ($s > 0$) at a single point $x_0$ implies
summability of the total force at every point $x \in \mathbb{R}$. -/
theorem summable_at_all_points_of_summable_at_one_point {s : ℝ} {X : Set ℝ} {x₀ : ℝ}
    (hs : 0 < s) (hsum : Summable fun y : ↑(X \ {x₀}) ↦ |(y : ℝ) - x₀| ^ (-s)) (x : ℝ) :
    Summable fun y : ↑(X \ {x}) ↦ |(y : ℝ) - x| ^ (-s) := by
  have hloc : IsLocallyFiniteSet X := isLocallyFiniteSet_of_summable_at_one_point hs hsum
  let R : ℝ := 2 * |x - x₀| + 1
  have hR_pos : 0 < R := by positivity
  let B : Set ↑(X \ {x}) := {y | |(y : ℝ) - x₀| ≤ R}
  have hB_fin : B.Finite := by
    have hI : Finite ↑(X ∩ Set.Icc (x₀ - R) (x₀ + R)) := hloc (x₀ - R) (x₀ + R)
    let toI : ↑B → ↑(X ∩ Set.Icc (x₀ - R) (x₀ + R)) := fun y ↦ ⟨(y.1 : ℝ), (y.1).2.1, by
      have hyB : |(y.1 : ℝ) - x₀| ≤ R := y.2
      rw [abs_sub_le_iff] at hyB
      exact ⟨by linarith, by linarith⟩⟩
    exact Set.finite_coe_iff.mp <| Finite.of_injective toI fun u v huv ↦
      Subtype.ext <| Subtype.ext <|
        congrArg (fun q : ↑(X ∩ Set.Icc (x₀ - R) (x₀ + R)) ↦ (q : ℝ)) huv
  rw [← hB_fin.summable_compl_iff]
  let toX₀ : ↑Bᶜ → ↑(X \ {x₀}) := fun z ↦ ⟨(z.1 : ℝ), (z.1).2.1, fun hzx₀ ↦ z.2 (by
    change |((z.1 : ℝ) - x₀)| ≤ R
    rw [hzx₀, sub_self, abs_zero]
    exact hR_pos.le)⟩
  have hinj : Function.Injective toX₀ := fun u v huv ↦
    Subtype.ext <| Subtype.ext <| congrArg (fun q : ↑(X \ {x₀}) ↦ (q : ℝ)) huv
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun z ↦ ?_)
    ((hsum.comp_injective hinj).mul_left ((2 : ℝ) ^ s))
  have hzR : R < |(z.1 : ℝ) - x₀| := not_le.mp z.2
  have hd0_pos : 0 < |(z.1 : ℝ) - x₀| := hR_pos.trans hzR
  have hhalf : |(z.1 : ℝ) - x₀| / 2 ≤ |(z.1 : ℝ) - x| := by
    linarith [abs_sub_le (z.1 : ℝ) x x₀]
  have hdx_pos : 0 < |(z.1 : ℝ) - x| := lt_of_lt_of_le (half_pos hd0_pos) hhalf
  calc
    |(z.1 : ℝ) - x| ^ (-s) = (|(z.1 : ℝ) - x| ^ s)⁻¹ := Real.rpow_neg hdx_pos.le s
    _ ≤ ((|(z.1 : ℝ) - x₀| / 2) ^ s)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (half_pos hd0_pos) s)
          (Real.rpow_le_rpow (half_pos hd0_pos).le hhalf hs.le)
    _ = (2 : ℝ) ^ s * |(toX₀ z : ℝ) - x₀| ^ (-s) := by
        change ((|(z.1 : ℝ) - x₀| / 2) ^ s)⁻¹ = (2 : ℝ) ^ s * |(z.1 : ℝ) - x₀| ^ (-s)
        rw [Real.div_rpow hd0_pos.le zero_le_two, inv_div, div_eq_mul_inv,
          Real.rpow_neg hd0_pos.le s]

/-! ### Unboundedness and strictly increasing enumerations (`lem:order`) -/

/-- A sequence $a : \mathbb{Z} \to \mathbb{R}$ is an increasing enumeration of $X \subseteq
\mathbb{R}$ if it is strictly increasing and its range equals $X$. -/
def IsIncreasingEnumeration (X : Set ℝ) (a : ℤ → ℝ) : Prop :=
  StrictMono a ∧ Set.range a = X

/-- Unfolding characterization of `IsIncreasingEnumeration`. -/
theorem isIncreasingEnumeration_def (X : Set ℝ) (a : ℤ → ℝ) :
    IsIncreasingEnumeration X a = (StrictMono a ∧ Set.range a = X) :=
  rfl

@[simp, grind =]
theorem isIncreasingEnumeration_iff {X : Set ℝ} {a : ℤ → ℝ} :
    IsIncreasingEnumeration X a ↔ StrictMono a ∧ Set.range a = X :=
  Iff.rfl

/-- Every increasing enumeration is strictly increasing. -/
theorem IsIncreasingEnumeration.strictMono {X : Set ℝ} {a : ℤ → ℝ}
    (ha : IsIncreasingEnumeration X a) : StrictMono a :=
  ha.1

/-- The range of an increasing enumeration of $X$ is $X$. -/
theorem IsIncreasingEnumeration.range_eq {X : Set ℝ} {a : ℤ → ℝ}
    (ha : IsIncreasingEnumeration X a) : Set.range a = X :=
  ha.2

/-- Every value of an increasing enumeration of $X$ belongs to $X$. -/
theorem IsIncreasingEnumeration.mem {X : Set ℝ} {a : ℤ → ℝ}
    (ha : IsIncreasingEnumeration X a) (n : ℤ) : a n ∈ X :=
  ha.2 ▸ Set.mem_range_self n

/-- If $a$ is an increasing enumeration of $X$, then $m \mapsto -a_{-m}$ is an increasing
enumeration of $-X$. -/
theorem IsIncreasingEnumeration.neg {X : Set ℝ} {a : ℤ → ℝ}
    (ha : IsIncreasingEnumeration X a) :
    IsIncreasingEnumeration (-X) (fun m : ℤ ↦ -a (-m)) := by
  refine ⟨fun m n hmn ↦ neg_lt_neg (ha.strictMono (neg_lt_neg hmn)), ?_⟩
  ext x
  simp only [Set.mem_range, Set.mem_neg]
  exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (neg_neg (a (-m))).symm ▸ ha.mem (-m),
    fun hx ↦ let ⟨k, hk⟩ := ha.range_eq.symm ▸ hx; ⟨-k, by simp [hk]⟩⟩

/-- Every $s$-equilibrium is unbounded above. -/
theorem IsSEquilibrium.not_bddAbove {s : ℝ} {X : Set ℝ} (hX : IsSEquilibrium s X) :
    ¬ BddAbove X := by
  intro ⟨B, hB⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hX.nontrivial
  let m : ℝ := min u v
  have hS_fin : (X ∩ Set.Icc m B).Finite := hX.locallyFinite m B
  have hS_ne : hS_fin.toFinset.Nonempty :=
    ⟨u, hS_fin.mem_toFinset.mpr ⟨hu, min_le_left u v, hB hu⟩⟩
  let x : ℝ := hS_fin.toFinset.max' hS_ne
  have hxS : x ∈ X ∩ Set.Icc m B := hS_fin.mem_toFinset.mp (Finset.max'_mem _ hS_ne)
  have hmax : ∀ y ∈ X, y ≤ x := fun y hy ↦
    if hym : m ≤ y then Finset.le_max' _ y (hS_fin.mem_toFinset.mpr ⟨hy, hym, hB hy⟩)
    else (le_of_not_ge hym).trans hxS.2.1
  obtain ⟨y₀, hy₀X, hy₀x⟩ : ∃ y₀ ∈ X, y₀ < x :=
    if hux : u = x then ⟨v, hv, lt_of_le_of_ne (hmax v hv) (hux ▸ huv.symm)⟩
    else ⟨u, hu, lt_of_le_of_ne (hmax u hu) hux⟩
  have hterm : (fun y : ↑(X \ {x}) ↦ Real.sign ((y : ℝ) - x) * |(y : ℝ) - x| ^ (-s)) =
      fun y : ↑(X \ {x}) ↦ -(|(y : ℝ) - x| ^ (-s)) := by
    ext y
    rw [Real.sign_of_neg (sub_neg.mpr (lt_of_le_of_ne (hmax y.1 y.2.1) y.2.2)), neg_one_mul]
  have hpos : 0 < ∑' y : ↑(X \ {x}), |(y : ℝ) - x| ^ (-s) :=
    (hX.summable_total_force hxS.1).tsum_pos (fun _ ↦ by positivity) ⟨y₀, hy₀X, hy₀x.ne⟩
      (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hy₀x.ne)) (-s))
  have hzero := hX.net_force_eq_zero hxS.1
  rw [hterm, tsum_neg] at hzero
  linarith

/-- Every $s$-equilibrium is unbounded below. -/
theorem IsSEquilibrium.not_bddBelow {s : ℝ} {X : Set ℝ} (hX : IsSEquilibrium s X) :
    ¬ BddBelow X := fun ⟨m, hm⟩ ↦
  hX.neg.not_bddAbove ⟨-m, fun _ hx ↦ by linarith [hm (Set.mem_neg.mp hx)]⟩

/-- Every increasing enumeration of a subset unbounded above tends to $+\infty$ at $+\infty$. -/
theorem IsIncreasingEnumeration.tendsto_atTop {X : Set ℝ} {a : ℤ → ℝ}
    (ha : IsIncreasingEnumeration X a) (hub : ¬ BddAbove X) :
    Tendsto a atTop atTop := by
  refine ha.strictMono.monotone.tendsto_atTop_atTop fun b ↦ ?_
  obtain ⟨y, hyX, hby⟩ := not_bddAbove_iff.mp hub b
  obtain ⟨n, rfl⟩ := ha.range_eq.symm ▸ hyX
  exact ⟨n, hby.le⟩

/-- Every increasing enumeration of a subset unbounded below tends to $-\infty$ at $-\infty$. -/
theorem IsIncreasingEnumeration.tendsto_atBot {X : Set ℝ} {a : ℤ → ℝ}
    (ha : IsIncreasingEnumeration X a) (hlb : ¬ BddBelow X) :
    Tendsto a atBot atBot := by
  have hub : ¬ BddAbove (-X) := fun ⟨B, hB⟩ ↦ hlb ⟨-B, fun x hx ↦ by
    have hx' : -x ∈ -X := by rw [Set.mem_neg, neg_neg]; exact hx
    linarith [hB hx']⟩
  rw [Filter.tendsto_atBot_atBot]
  intro b
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (ha.neg.tendsto_atTop hub) (-b)
  refine ⟨-N, fun n hn ↦ ?_⟩
  have h1 : -b ≤ -a (- -n) := hN (-n) (by omega)
  rw [neg_neg] at h1
  linarith

private lemma exists_least_gt_of_locallyFinite {X : Set ℝ}
    (hloc : IsLocallyFiniteSet X) (hub : ¬ BddAbove X) (x : ℝ) :
    ∃ y ∈ X, x < y ∧ ∀ z ∈ X, x < z → y ≤ z := by
  obtain ⟨B, hBX, hxB⟩ := not_bddAbove_iff.mp hub x
  have hfin : (X ∩ Set.Ioc x B).Finite := hloc.finite_inter_Ioc x B
  have hne : hfin.toFinset.Nonempty := ⟨B, hfin.mem_toFinset.mpr ⟨hBX, hxB, le_rfl⟩⟩
  have hy_mem := hfin.mem_toFinset.mp (Finset.min'_mem _ hne)
  refine ⟨hfin.toFinset.min' hne, hy_mem.1, hy_mem.2.1, fun z hzX hxz ↦ ?_⟩
  by_cases hzB : z ≤ B
  · exact Finset.min'_le _ z (hfin.mem_toFinset.mpr ⟨hzX, hxz, hzB⟩)
  · exact hy_mem.2.2.trans (le_of_not_ge hzB)

private lemma exists_greatest_lt_of_locallyFinite {X : Set ℝ}
    (hloc : IsLocallyFiniteSet X) (hlb : ¬ BddBelow X) (x : ℝ) :
    ∃ y ∈ X, y < x ∧ ∀ z ∈ X, z < x → z ≤ y := by
  obtain ⟨A, hAX, hAx⟩ := not_bddBelow_iff.mp hlb x
  have hfin : (X ∩ Set.Ico A x).Finite := hloc.finite_inter_Ico A x
  have hne : hfin.toFinset.Nonempty := ⟨A, hfin.mem_toFinset.mpr ⟨hAX, le_rfl, hAx⟩⟩
  have hy_mem := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
  refine ⟨hfin.toFinset.max' hne, hy_mem.1, hy_mem.2.2, fun z hzX hzx ↦ ?_⟩
  by_cases hAz : A ≤ z
  · exact Finset.le_max' _ z (hfin.mem_toFinset.mpr ⟨hzX, hAz, hzx⟩)
  · exact (le_of_not_ge hAz).trans hy_mem.2.1

/-- Any locally finite subset of $\mathbb{R}$ that is unbounded above and below admits a strictly
increasing enumeration indexed by $\mathbb{Z}$ tending to $\pm\infty$ at $\pm\infty$. -/
theorem exists_increasing_enumeration_of_locallyFinite {X : Set ℝ}
    (hloc : IsLocallyFiniteSet X) (hub : ¬ BddAbove X) (hlb : ¬ BddBelow X) :
    ∃ a : ℤ → ℝ, IsIncreasingEnumeration X a ∧
      Tendsto a atTop atTop ∧ Tendsto a atBot atBot := by
  classical
  obtain ⟨x₀, hx₀, -⟩ := not_bddAbove_iff.mp hub 0
  let nextPt : ℝ → ℝ := fun x ↦ (exists_least_gt_of_locallyFinite hloc hub x).choose
  have hnext_spec := fun x ↦ (exists_least_gt_of_locallyFinite hloc hub x).choose_spec
  let prevPt : ℝ → ℝ := fun x ↦ (exists_greatest_lt_of_locallyFinite hloc hlb x).choose
  have hprev_spec := fun x ↦ (exists_greatest_lt_of_locallyFinite hloc hlb x).choose_spec
  have hnp : ∀ w ∈ X, w = nextPt (prevPt w) := fun w hwX ↦ le_antisymm
    (le_of_not_gt fun hlt ↦ (lt_irrefl _) ((hnext_spec (prevPt w)).2.1.trans_le
      ((hprev_spec w).2.2 _ (hnext_spec _).1 hlt)))
    ((hnext_spec (prevPt w)).2.2 w hwX (hprev_spec w).2.1)
  let a : ℤ → ℝ := fun
    | Int.ofNat k => nextPt^[k] x₀
    | Int.negSucc k => prevPt^[k + 1] x₀
  have ha_zero : a 0 = x₀ := rfl
  have ha_mem : ∀ n : ℤ, a n ∈ X := fun
    | Int.ofNat 0 => hx₀
    | Int.ofNat (k + 1) => by
      change nextPt^[k + 1] x₀ ∈ X
      rw [Function.iterate_succ_apply']; exact (hnext_spec _).1
    | Int.negSucc k => by
      change prevPt^[k + 1] x₀ ∈ X
      rw [Function.iterate_succ_apply']; exact (hprev_spec _).1
  have ha_step : ∀ n : ℤ, a (n + 1) = nextPt (a n) := fun
    | Int.ofNat k => Function.iterate_succ_apply' nextPt k x₀
    | Int.negSucc 0 => hnp x₀ hx₀
    | Int.negSucc (k + 1) => by
      change prevPt^[k + 1] x₀ = nextPt (prevPt^[k + 2] x₀)
      rw [Function.iterate_succ_apply' prevPt (k + 1) x₀]
      exact hnp _ (ha_mem (Int.negSucc k))
  have hstrict : StrictMono a := strictMono_int_of_lt_succ fun n ↦
    ha_step n ▸ (hnext_spec (a n)).2.1
  have hno_between : ∀ n : ℤ, ∀ z ∈ X, a n < z → a (n + 1) ≤ z := fun n z hzX hlt ↦
    ha_step n ▸ (hnext_spec (a n)).2.2 z hzX hlt
  have hrange : Set.range a = X := by
    refine Set.Subset.antisymm (Set.range_subset_iff.mpr ha_mem) fun y hyX ↦ ?_
    rcases lt_trichotomy y x₀ with hy_lt | rfl | hy_gt
    · let K : ℕ := (X ∩ Set.Ico y x₀).ncard
      let idxNeg : ℕ → ℤ := fun k ↦ -((k : ℤ) + 1)
      have hreach : ∃ k : ℕ, a (idxNeg k) ≤ y := by
        by_contra! hgt
        let f : Fin (K + 1) → ℝ := fun i ↦ a (idxNeg i.1)
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          have heq : idxNeg i.1 = idxNeg j.1 := hstrict.injective hij
          dsimp only [idxNeg] at heq; exact Fin.ext (by omega)
        have hf_sub : f '' Set.univ ⊆ X ∩ Set.Ico y x₀ := by
          rintro _ ⟨i, -, rfl⟩
          refine ⟨ha_mem (idxNeg i.1), (hgt i.1).le, ?_⟩
          simpa only [ha_zero] using hstrict (show idxNeg i.1 < 0 by dsimp only [idxNeg]; omega)
        have h1 : (f '' Set.univ).ncard = K + 1 := by
          rw [Set.ncard_image_of_injective Set.univ hf_inj, Set.ncard_univ, Nat.card_fin]
        have h2 := Set.ncard_le_ncard hf_sub (hloc.finite_inter_Ico y x₀)
        omega
      rcases (Nat.find_spec hreach).eq_or_lt with heq | hlt
      · exact ⟨idxNeg (Nat.find hreach), heq⟩
      · exfalso
        rcases hfind : Nat.find hreach with _ | k'
        · rw [hfind] at hlt
          have hle0 := hno_between (idxNeg 0) y hyX hlt
          exact (lt_irrefl y) (hy_lt.trans_le (by simpa [idxNeg, ha_zero] using hle0))
        · rw [hfind] at hlt
          have hprev_gt : y < a (idxNeg k') := not_le.mp (Nat.find_min hreach (by omega))
          have hn1 : idxNeg (k' + 1) + 1 = idxNeg k' := by dsimp only [idxNeg]; omega
          exact (lt_irrefl y) (hprev_gt.trans_le (hn1 ▸ hno_between (idxNeg (k' + 1)) y hyX hlt))
    · exact ⟨0, ha_zero⟩
    · let K : ℕ := (X ∩ Set.Ioc x₀ y).ncard
      let idxPos : ℕ → ℤ := fun k ↦ (k : ℤ) + 1
      have hreach : ∃ k : ℕ, y ≤ a (idxPos k) := by
        by_contra! hlt
        let f : Fin (K + 1) → ℝ := fun i ↦ a (idxPos i.1)
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          have heq : idxPos i.1 = idxPos j.1 := hstrict.injective hij
          dsimp only [idxPos] at heq; exact Fin.ext (by omega)
        have hf_sub : f '' Set.univ ⊆ X ∩ Set.Ioc x₀ y := by
          rintro _ ⟨i, -, rfl⟩
          refine ⟨ha_mem (idxPos i.1), ?_, (hlt i.1).le⟩
          have h0lt : (0 : ℤ) < idxPos i.1 := by dsimp only [idxPos]; omega
          simpa only [ha_zero] using hstrict h0lt
        have h1 : (f '' Set.univ).ncard = K + 1 := by
          rw [Set.ncard_image_of_injective Set.univ hf_inj, Set.ncard_univ, Nat.card_fin]
        have h2 := Set.ncard_le_ncard hf_sub (hloc.finite_inter_Ioc x₀ y)
        omega
      rcases (Nat.find_spec hreach).eq_or_lt with heq | hlt
      · exact ⟨idxPos (Nat.find hreach), heq.symm⟩
      · exfalso
        rcases hfind : Nat.find hreach with _ | k'
        · rw [hfind] at hlt
          exact (lt_irrefl y) (hlt.trans_le (hno_between 0 y hyX (ha_zero.symm ▸ hy_gt)))
        · rw [hfind] at hlt
          have hprev_lt : a (idxPos k') < y := not_le.mp (Nat.find_min hreach (by omega))
          have hn1 : idxPos k' + 1 = idxPos (k' + 1) := by dsimp only [idxPos]; push_cast; ring
          exact (lt_irrefl y) (hlt.trans_le (hn1 ▸ hno_between (idxPos k') y hyX hprev_lt))
  have ha_enum : IsIncreasingEnumeration X a := ⟨hstrict, hrange⟩
  exact ⟨a, ha_enum, ha_enum.tendsto_atTop hub, ha_enum.tendsto_atBot hlb⟩

/-- Every $s$-equilibrium admits a strictly increasing enumeration $a : \mathbb{Z} \to \mathbb{R}$
with $a_n \to \pm\infty$ as $n \to \pm\infty$. -/
theorem IsSEquilibrium.exists_increasing_enumeration {s : ℝ} {X : Set ℝ}
    (hX : IsSEquilibrium s X) :
    ∃ a : ℤ → ℝ, IsIncreasingEnumeration X a ∧
      Tendsto a atTop atTop ∧ Tendsto a atBot atBot :=
  exists_increasing_enumeration_of_locallyFinite hX.locallyFinite hX.not_bddAbove hX.not_bddBelow

/-- Any two strictly increasing enumerations of the same subset $X \subseteq \mathbb{R}$ differ by
a constant integer shift of the index. -/
theorem increasing_enumeration_unique_shift {X : Set ℝ} {a b : ℤ → ℝ}
    (ha : IsIncreasingEnumeration X a) (hb : IsIncreasingEnumeration X b) :
    ∃ k : ℤ, ∀ n : ℤ, b n = a (n + k) := by
  have hmemA : ∀ n : ℤ, ∃ m : ℤ, b n = a m := fun n ↦
    let ⟨m, hm⟩ := ha.range_eq.symm ▸ hb.mem n; ⟨m, hm.symm⟩
  have hmemB : ∀ m : ℤ, ∃ n : ℤ, a m = b n := fun m ↦
    let ⟨n, hn⟩ := hb.range_eq.symm ▸ ha.mem m; ⟨n, hn.symm⟩
  let φ : ℤ → ℤ := fun n ↦ (hmemA n).choose
  have hφ : ∀ n : ℤ, b n = a (φ n) := fun n ↦ (hmemA n).choose_spec
  let ψ : ℤ → ℤ := fun m ↦ (hmemB m).choose
  have hψ : ∀ m : ℤ, a m = b (ψ m) := fun m ↦ (hmemB m).choose_spec
  have hφ_mono : StrictMono φ := fun i j hij ↦ by
    by_contra! hle
    exact (lt_irrefl _) ((hb.strictMono hij).trans_le (hφ i ▸ hφ j ▸ ha.strictMono.monotone hle))
  have hψ_mono : StrictMono ψ := fun i j hij ↦ by
    by_contra! hle
    exact (lt_irrefl _) ((ha.strictMono hij).trans_le (hψ i ▸ hψ j ▸ hb.strictMono.monotone hle))
  have hleft : ∀ n : ℤ, ψ (φ n) = n := fun n ↦
    hb.strictMono.injective (by rw [← hψ (φ n), hφ n])
  have hstep : ∀ n : ℤ, φ (n + 1) = φ n + 1 := fun n ↦ by
    have hle1 : φ n + 1 ≤ φ (n + 1) := Int.add_one_le_iff.mpr (hφ_mono (lt_add_one n))
    refine le_antisymm ?_ hle1
    by_contra! hgt
    have h1 : n < ψ (φ n + 1) := by simpa only [hleft n] using hψ_mono (lt_add_one (φ n))
    have h2 : ψ (φ n + 1) < n + 1 := by simpa only [hleft (n + 1)] using hψ_mono hgt
    omega
  refine ⟨φ 0, fun n ↦ ?_⟩
  have hφ_eq : φ n = n + φ 0 := by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hstep k, ih]; omega
    | pred k ih =>
      have hk := hstep (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hk
      omega
  rw [hφ n, hφ_eq]

/-! ### Consecutive gaps and one-sided forces -/

/-- Consecutive gap $g_n = a_{n+1} - a_n$ of an integer-indexed sequence $a : \mathbb{Z} \to
\mathbb{R}$. -/
def gapSeq (a : ℤ → ℝ) (n : ℤ) : ℝ :=
  a (n + 1) - a n

/-- Unfolding characterization of `gapSeq`. -/
theorem gapSeq_def (a : ℤ → ℝ) (n : ℤ) :
    gapSeq a n = a (n + 1) - a n :=
  rfl

@[simp, grind =]
theorem gapSeq_apply (a : ℤ → ℝ) (n : ℤ) :
    gapSeq a n = a (n + 1) - a n :=
  rfl

/-- Every consecutive gap of a strictly increasing sequence is strictly positive. -/
theorem gapSeq_pos {a : ℤ → ℝ} (ha : StrictMono a) (n : ℤ) :
    0 < gapSeq a n :=
  sub_pos.mpr (ha (lt_add_one n))

/-- Every consecutive gap of a strictly increasing sequence is nonnegative. -/
theorem gapSeq_nonneg {a : ℤ → ℝ} (ha : StrictMono a) (n : ℤ) :
    0 ≤ gapSeq a n :=
  (gapSeq_pos ha n).le

/-- Consecutive gaps of the reflected sequence $k \mapsto -a_{-k}$ satisfy
$g_{-a_{-\bullet}}(m) = g_a(-m - 1)$. -/
theorem gapSeq_neg (a : ℤ → ℝ) (m : ℤ) :
    gapSeq (fun k : ℤ ↦ -a (-k)) m = gapSeq a (-m - 1) := by
  simp only [gapSeq_apply, show -(m + 1) = -m - 1 by omega, show -m - 1 + 1 = -m by omega]
  ring

/-- One-sided repulsive force $F_n^- = \sum_{i < n} (a_n - a_i)^{-s}$ exerted on $a_n$ from the
left. -/
noncomputable def leftForce (s : ℝ) (a : ℤ → ℝ) (n : ℤ) : ℝ :=
  ∑' i : {i : ℤ // i < n}, (a n - a i.1) ^ (-s)

/-- Unfolding characterization of `leftForce`. -/
theorem leftForce_def (s : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    leftForce s a n = ∑' i : {i : ℤ // i < n}, (a n - a i.1) ^ (-s) :=
  rfl

@[simp, grind =]
theorem leftForce_apply (s : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    leftForce s a n = ∑' i : {i : ℤ // i < n}, (a n - a i.1) ^ (-s) :=
  rfl

/-- One-sided repulsive force $F_n^+ = \sum_{i > n} (a_i - a_n)^{-s}$ exerted on $a_n$ from the
right. -/
noncomputable def rightForce (s : ℝ) (a : ℤ → ℝ) (n : ℤ) : ℝ :=
  ∑' i : {i : ℤ // n < i}, (a i.1 - a n) ^ (-s)

/-- Unfolding characterization of `rightForce`. -/
theorem rightForce_def (s : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    rightForce s a n = ∑' i : {i : ℤ // n < i}, (a i.1 - a n) ^ (-s) :=
  rfl

@[simp, grind =]
theorem rightForce_apply (s : ℝ) (a : ℤ → ℝ) (n : ℤ) :
    rightForce s a n = ∑' i : {i : ℤ // n < i}, (a i.1 - a n) ^ (-s) :=
  rfl

private noncomputable def enumDiffEquiv {X : Set ℝ} {a : ℤ → ℝ}
    (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    {j : ℤ // j ≠ n} ≃ ↑(X \ {a n}) where
  toFun j := ⟨a j.1, ha.mem j.1, fun h ↦
    j.2 (ha.strictMono.injective (Set.mem_singleton_iff.mp h))⟩
  invFun y :=
    have hex : ∃ j : ℤ, a j = (y : ℝ) := Set.mem_range.mp (ha.range_eq.symm ▸ y.2.1)
    ⟨hex.choose, fun h ↦ y.2.2 (Set.mem_singleton_iff.mpr (by rw [← hex.choose_spec, h]))⟩
  left_inv j := Subtype.ext <|
    ha.strictMono.injective (show ∃ k : ℤ, a k = a j.1 from ⟨j.1, rfl⟩).choose_spec
  right_inv y := Subtype.ext <|
    (Set.mem_range.mp (ha.range_eq.symm ▸ y.2.1) : ∃ k : ℤ, a k = (y : ℝ)).choose_spec

/-- Equivalence between `({i : ℤ // i < n} ⊕ {i : ℤ // n < i})` and `{j : ℤ // j ≠ n}`. -/
def neEquivLtSumGt (n : ℤ) :
    ({i : ℤ // i < n} ⊕ {i : ℤ // n < i}) ≃ {j : ℤ // j ≠ n} where
  toFun
    | Sum.inl i => ⟨i.1, i.2.ne⟩
    | Sum.inr i => ⟨i.1, i.2.ne'⟩
  invFun j :=
    if h : j.1 < n then Sum.inl ⟨j.1, h⟩
    else Sum.inr ⟨j.1, lt_of_le_of_ne (not_lt.mp h) j.2.symm⟩
  left_inv
    | Sum.inl i => by simp [i.2]
    | Sum.inr i => by simp [not_lt.mpr i.2.le]
  right_inv j := by by_cases h : j.1 < n <;> simp [h]

@[simp, grind =]
theorem neEquivLtSumGt_inl (n : ℤ) (i : {i : ℤ // i < n}) :
    neEquivLtSumGt n (Sum.inl i) = ⟨i.1, i.2.ne⟩ :=
  rfl

@[simp, grind =]
theorem neEquivLtSumGt_inr (n : ℤ) (i : {i : ℤ // n < i}) :
    neEquivLtSumGt n (Sum.inr i) = ⟨i.1, i.2.ne'⟩ :=
  rfl

@[simp, grind =]
theorem neEquivLtSumGt_symm_of_lt {n : ℤ} (j : {j : ℤ // j ≠ n}) (h : j.1 < n) :
    (neEquivLtSumGt n).symm j = Sum.inl ⟨j.1, h⟩ := by
  simp [neEquivLtSumGt, h]

@[simp, grind =]
theorem neEquivLtSumGt_symm_of_gt {n : ℤ} (j : {j : ℤ // j ≠ n}) (h : n < j.1) :
    (neEquivLtSumGt n).symm j = Sum.inr ⟨j.1, h⟩ := by
  simp [neEquivLtSumGt, not_lt.mpr h.le]

/-- Summability over $\{j \in \mathbb{Z} : j \ne n\}$ of the unsigned force $|a_j - a_n|^{-s}$
at every particle of an $s$-equilibrium. -/
theorem summable_ne_dist_rpow {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable fun j : {j : ℤ // j ≠ n} ↦ |a j.1 - a n| ^ (-s) :=
  (enumDiffEquiv ha n).summable_iff.mpr (hX.summable_total_force (ha.mem n))

/-- Summability over $\{j \in \mathbb{Z} : j \ne n\}$ of the signed force
$\mathrm{sgn}(a_j - a_n) |a_j - a_n|^{-s}$ at every particle of an $s$-equilibrium. -/
theorem summable_ne_signed_force {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable fun j : {j : ℤ // j ≠ n} ↦ Real.sign (a j.1 - a n) * |a j.1 - a n| ^ (-s) :=
  (enumDiffEquiv ha n).summable_iff.mpr (hX.summable_net_force (ha.mem n))

/-- Vanishing of the signed force sum over $\{j \in \mathbb{Z} : j \ne n\}$ at every particle of an
$s$-equilibrium. -/
theorem tsum_ne_signed_force_eq_zero {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    ∑' j : {j : ℤ // j ≠ n}, Real.sign (a j.1 - a n) * |a j.1 - a n| ^ (-s) = 0 := by
  have heq := (enumDiffEquiv ha n).tsum_eq
    (fun y : ↑(X \ {a n}) ↦ Real.sign ((y : ℝ) - a n) * |(y : ℝ) - a n| ^ (-s))
  rwa [hX.net_force_eq_zero (ha.mem n)] at heq

/-- The left force series converges at every particle of an $s$-equilibrium. -/
theorem summable_leftForce {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable fun i : {i : ℤ // i < n} ↦ (a n - a i.1) ^ (-s) := by
  have hsum := (neEquivLtSumGt n).summable_iff.mpr (summable_ne_dist_rpow hX ha n)
  refine (hsum.comp_injective Sum.inl_injective).congr fun i ↦ ?_
  change |a i.1 - a n| ^ (-s) = (a n - a i.1) ^ (-s)
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha.strictMono i.2))]

/-- The right force series converges at every particle of an $s$-equilibrium. -/
theorem summable_rightForce {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    Summable fun i : {i : ℤ // n < i} ↦ (a i.1 - a n) ^ (-s) := by
  have hsum := (neEquivLtSumGt n).summable_iff.mpr (summable_ne_dist_rpow hX ha n)
  refine (hsum.comp_injective Sum.inr_injective).congr fun i ↦ ?_
  change |a i.1 - a n| ^ (-s) = (a i.1 - a n) ^ (-s)
  rw [abs_of_pos (sub_pos.mpr (ha.strictMono i.2))]

/-- Nonnegativity of `leftForce` for any strictly increasing configuration. -/
theorem leftForce_nonneg {a : ℤ → ℝ} (ha : StrictMono a) (s : ℝ) (n : ℤ) :
    0 ≤ leftForce s a n :=
  tsum_nonneg fun i ↦ Real.rpow_nonneg (sub_pos.mpr (ha i.2)).le _

/-- Nonnegativity of `rightForce` for any strictly increasing configuration. -/
theorem rightForce_nonneg {a : ℤ → ℝ} (ha : StrictMono a) (s : ℝ) (n : ℤ) :
    0 ≤ rightForce s a n :=
  tsum_nonneg fun i ↦ Real.rpow_nonneg (sub_pos.mpr (ha i.2)).le _

/-- Decomposition of the total force on $a_n$ as the sum of the left and right forces
$F_n^- + F_n^+$. -/
theorem tsum_ne_dist_rpow_eq_add {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    (∑' j : {j : ℤ // j ≠ n}, |a j.1 - a n| ^ (-s)) =
      leftForce s a n + rightForce s a n := by
  rw [← (neEquivLtSumGt n).tsum_eq]
  have hsum := (neEquivLtSumGt n).summable_iff.mpr (summable_ne_dist_rpow hX ha n)
  change ∑' x, ((fun j ↦ |a j.1 - a n| ^ (-s)) ∘ neEquivLtSumGt n) x =
    leftForce s a n + rightForce s a n
  rw [(hsum.comp_injective Sum.inl_injective).tsum_sum (hsum.comp_injective Sum.inr_injective)]
  congr 1
  · refine tsum_congr fun i ↦ ?_
    change |a i.1 - a n| ^ (-s) = (a n - a i.1) ^ (-s)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (ha.strictMono i.2))]
  · refine tsum_congr fun i ↦ ?_
    change |a i.1 - a n| ^ (-s) = (a i.1 - a n) ^ (-s)
    rw [abs_of_pos (sub_pos.mpr (ha.strictMono i.2))]

/-- Force balance at $a_n$ equates the finite one-sided forces $F_n^- = F_n^+$. -/
theorem leftForce_eq_rightForce {s : ℝ} {X : Set ℝ} {a : ℤ → ℝ}
    (hX : IsSEquilibrium s X) (ha : IsIncreasingEnumeration X a) (n : ℤ) :
    leftForce s a n = rightForce s a n := by
  have hzero := tsum_ne_signed_force_eq_zero hX ha n
  rw [← (neEquivLtSumGt n).tsum_eq] at hzero
  have hsum := (neEquivLtSumGt n).summable_iff.mpr (summable_ne_signed_force hX ha n)
  let f : ({i : ℤ // i < n} ⊕ {i : ℤ // n < i}) → ℝ :=
    (fun j : {j : ℤ // j ≠ n} ↦
      Real.sign (a j.1 - a n) * |a j.1 - a n| ^ (-s)) ∘ neEquivLtSumGt n
  change ∑' x, f x = 0 at hzero
  rw [(hsum.comp_injective Sum.inl_injective).tsum_sum
    (hsum.comp_injective Sum.inr_injective)] at hzero
  have hleft_eq : (∑' i : {i : ℤ // i < n}, f (.inl i)) = -leftForce s a n := by
    rw [leftForce_apply, ← tsum_neg]
    refine tsum_congr fun i ↦ ?_
    change Real.sign (a i.1 - a n) * |a i.1 - a n| ^ (-s) = -((a n - a i.1) ^ (-s))
    have hlt := ha.strictMono i.2
    rw [Real.sign_of_neg (sub_neg.mpr hlt), abs_sub_comm, abs_of_pos (sub_pos.mpr hlt), neg_one_mul]
  have hright_eq : (∑' i : {i : ℤ // n < i}, f (.inr i)) = rightForce s a n := by
    rw [rightForce_apply]
    refine tsum_congr fun i ↦ ?_
    change Real.sign (a i.1 - a n) * |a i.1 - a n| ^ (-s) = (a i.1 - a n) ^ (-s)
    have hgt := ha.strictMono i.2
    rw [Real.sign_of_pos (sub_pos.mpr hgt), abs_of_pos (sub_pos.mpr hgt), one_mul]
  linarith

end Papers.arxiv_2610_06944
