module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Hencl, Yi Ru-Ya Zhang, "Bounded
   continuous weak quasiregular mappings that fail to be quasiregular", arXiv:2605.01535 (v1),
   https://arxiv.org/abs/2605.01535, DOI: https://doi.org/10.1090/proc/17827. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Hausdorff Dimension Lower Bound for Separated Homogeneous Ball Cantor Sets

This module develops a self-contained Hausdorff dimension lower bound (`dimH_cantorBallSet_ge`) for
homogeneous $M$-ary Cantor sets constructed as nested intersections of well-separated closed balls
of geometrically shrinking radii $r_k = r_0 \lambda^k$ in a finite-dimensional real inner product
space $E$, used in the proof of Theorem 1.3 (`\label{dimension}`, lines 491–511) of Stanislav
Hencl and Yi Ru-Ya Zhang, *Bounded Continuous weak quasiregular mappings that fail to be
quasiregular* (`arXiv:2605.01535`,
`arXiv:2605.01535`
`Bounded_weak_quasiregular_mappings_that_fail_to_be_quasiregular.tex`):

1. **Separated homogeneous ball Cantor sets** (`cantorBallSet`, `IsSeparatedBallCantorTree`):
   at each level $k \in \mathbb{N}$, a tree of $M^k$ centers $z_k(w)$
   ($w : \mathrm{Fin} k \to \mathrm{Fin} M$) with antitone radii $r_k > 0$ such that
   the $M$ children of each ball lie inside the parent closed ball and have centers separated by at
   least $3 r_{k+1}$.
2. **Separation and unique-branch intersection** (`IsSeparatedBallCantorTree.dist_ge_of_ne`,
   `IsSeparatedBallCantorTree.unique_word_of_diam_le`): any subset $U \subseteq E$ with
   $\mathrm{diam}(U) < r_k$ can intersect at most one level-$k$ Cantor ball.
3. **Compactness and Hausdorff dimension lower bound** (`isCompact_cantorBallSet`,
   `dimH_cantorBallSet_ge`): when $E$ is finite-dimensional, $r_k = r_0 \lambda^k$
   ($0 < \lambda < 1$), $2 \le M$, and $1 \le M \lambda^s$ ($s \ge 0$), we have
   $\dim_{\mathcal{H}}(\mathcal{C}) \ge s$.

## Main declarations

* `Papers.«arxiv-2605.01535».cantorBallSet`,
  `Papers.«arxiv-2605.01535».cantorBallSet_def`.
* `Papers.«arxiv-2605.01535».IsSeparatedBallCantorTree`.
* `Papers.«arxiv-2605.01535».isCompact_cantorBallSet`,
  `Papers.«arxiv-2605.01535».exists_mem_cantorBallSet_of_word`.
* `Papers.«arxiv-2605.01535».dimH_cantorBallSet_ge`.

## Source correspondence

* `arXiv:2605.01535`:
  * Lines 491–511 (`\label{dimension}`, Theorem 1.3): `cantorBallSet`,
    `IsSeparatedBallCantorTree`, `dimH_cantorBallSet_ge`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ENNReal MeasureTheory NNReal

namespace Papers.arxiv_2605_01535

section SeparatedBallCantor

variable {E : Type*} [NormedAddCommGroup E]

/-- Truncation of an infinite branch `ω : ℕ → α` to its length-`k` prefix `Fin k → α`. -/
def branchPrefix {α : Type*} (ω : ℕ → α) (k : ℕ) : Fin k → α :=
  fun i ↦ ω i.1

@[simp]
theorem branchPrefix_zero {α : Type*} (ω : ℕ → α) :
    branchPrefix ω 0 = Fin.elim0 := by
  ext i; exact Fin.elim0 i

@[simp]
theorem branchPrefix_succ {α : Type*} (ω : ℕ → α) (k : ℕ) :
    branchPrefix ω (k + 1) = Fin.snoc (branchPrefix ω k) (ω k) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [branchPrefix]
  · simp [branchPrefix]

/-- **Homogeneous $M$-ary ball Cantor set** defined as the nested intersection over levels
`k : ℕ` of the union of closed balls `closedBall (z k w) (r k)` indexed by words
`w : Fin k → Fin M`. -/
def cantorBallSet {M : ℕ} (z : ∀ k : ℕ, (Fin k → Fin M) → E) (r : ℕ → ℝ) : Set E :=
  ⋂ k : ℕ, ⋃ w : Fin k → Fin M, closedBall (z k w) (r k)

theorem cantorBallSet_def {M : ℕ} (z : ∀ k : ℕ, (Fin k → Fin M) → E) (r : ℕ → ℝ) :
    cantorBallSet z r = ⋂ k : ℕ, ⋃ w : Fin k → Fin M, closedBall (z k w) (r k) := rfl

theorem mem_cantorBallSet_iff {M : ℕ} {z : ∀ k : ℕ, (Fin k → Fin M) → E} {r : ℕ → ℝ} {x : E} :
    x ∈ cantorBallSet z r ↔ ∀ k : ℕ, ∃ w : Fin k → Fin M, x ∈ closedBall (z k w) (r k) := by
  simp [cantorBallSet]

/-- **Separated homogeneous ball Cantor tree**: a tree of centers `z k w` and antitone positive
radii `r k` with branching factor `M` where every child closed ball lies inside its parent closed
ball and sibling centers at the same parent are separated by at least `3 * r (k + 1)`. -/
def IsSeparatedBallCantorTree {M : ℕ} (z : ∀ k : ℕ, (Fin k → Fin M) → E) (r : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < r k) ∧
    Antitone r ∧
    (∀ (k : ℕ) (w : Fin k → Fin M) (i : Fin M),
      closedBall (z (k + 1) (Fin.snoc w i)) (r (k + 1)) ⊆ closedBall (z k w) (r k)) ∧
    (∀ (k : ℕ) (w : Fin k → Fin M),
      Pairwise (fun i j : Fin M ↦
        3 * r (k + 1) ≤ dist (z (k + 1) (Fin.snoc w i)) (z (k + 1) (Fin.snoc w j))))

theorem IsSeparatedBallCantorTree.radius_pos {M : ℕ} {z : ∀ k : ℕ, (Fin k → Fin M) → E}
    {r : ℕ → ℝ} (h : IsSeparatedBallCantorTree z r) (k : ℕ) : 0 < r k := h.1 k

theorem IsSeparatedBallCantorTree.antitone_radius {M : ℕ} {z : ∀ k : ℕ, (Fin k → Fin M) → E}
    {r : ℕ → ℝ} (h : IsSeparatedBallCantorTree z r) : Antitone r := h.2.1

theorem IsSeparatedBallCantorTree.child_subset {M : ℕ} {z : ∀ k : ℕ, (Fin k → Fin M) → E}
    {r : ℕ → ℝ} (h : IsSeparatedBallCantorTree z r) (k : ℕ) (w : Fin k → Fin M) (i : Fin M) :
    closedBall (z (k + 1) (Fin.snoc w i)) (r (k + 1)) ⊆ closedBall (z k w) (r k) :=
  h.2.2.1 k w i

theorem IsSeparatedBallCantorTree.sibling_sep {M : ℕ} {z : ∀ k : ℕ, (Fin k → Fin M) → E}
    {r : ℕ → ℝ} (h : IsSeparatedBallCantorTree z r) (k : ℕ) (w : Fin k → Fin M) :
    Pairwise (fun i j : Fin M ↦
      3 * r (k + 1) ≤ dist (z (k + 1) (Fin.snoc w i)) (z (k + 1) (Fin.snoc w j))) :=
  h.2.2.2 k w

/-- Ancestor containment along any prefix: a level-`(k + m)` closed ball is contained in its
level-`k` ancestor closed ball. -/
theorem IsSeparatedBallCantorTree.descendant_subset {M : ℕ} {z : ∀ k : ℕ, (Fin k → Fin M) → E}
    {r : ℕ → ℝ} (h : IsSeparatedBallCantorTree z r) :
    ∀ (m k : ℕ) (w : Fin (k + m) → Fin M),
      closedBall (z (k + m) w) (r (k + m)) ⊆
        closedBall (z k (fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k m)⟩)) (r k)
  | 0, k, w => by
    have hw : (fun i : Fin k ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k 0)⟩) = w := by
      ext i; rfl
    rw [hw]
    simp
  | m + 1, k, w => by
    let w' : Fin (k + m) → Fin M := Fin.init w
    have hsnoc : Fin.snoc w' (w (Fin.last (k + m))) = w := Fin.snoc_init_self w
    have hstep : closedBall (z (k + m + 1) w) (r (k + m + 1)) ⊆
        closedBall (z (k + m) w') (r (k + m)) := by
      simpa only [Nat.add_assoc, hsnoc] using h.child_subset (k + m) w' (w (Fin.last (k + m)))
    exact hstep.trans (h.descendant_subset m k w')

private lemma closedBall_tree_congr {M : ℕ} (z : ∀ k : ℕ, (Fin k → Fin M) → E) (r : ℕ → ℝ)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (v₁ : Fin n₁ → Fin M) (v₂ : Fin n₂ → Fin M)
    (hv : ∀ (i : ℕ) (hi₁ : i < n₁) (hi₂ : i < n₂), v₁ ⟨i, hi₁⟩ = v₂ ⟨i, hi₂⟩) :
    closedBall (z n₁ v₁) (r n₁) = closedBall (z n₂ v₂) (r n₂) := by
  subst hn
  have heq : v₁ = v₂ := funext fun i ↦ hv i.1 i.2 i.2
  rw [heq]

/-- Distinct words at the same level `k` produce closed balls separated by at least `r k`. -/
theorem IsSeparatedBallCantorTree.dist_ge_of_ne {M : ℕ} {z : ∀ k : ℕ, (Fin k → Fin M) → E}
    {r : ℕ → ℝ} (h : IsSeparatedBallCantorTree z r) {k : ℕ} {w₁ w₂ : Fin k → Fin M}
    (hne : w₁ ≠ w₂) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ closedBall (z k w₁) (r k)) (hx₂ : x₂ ∈ closedBall (z k w₂) (r k)) :
    r k ≤ dist x₁ x₂ := by
  have hdiff : ∃ i : Fin k, w₁ i ≠ w₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ w₁ i ≠ w₂ i
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hdiff
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  let m₀ : Fin k := S.min' hSne
  have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hSne
  have hm₀_ne : w₁ m₀ ≠ w₂ m₀ := (Finset.mem_filter.1 hm₀_mem).2
  have hm₀_min : ∀ j : Fin k, j < m₀ → w₁ j = w₂ j := by
    intro j hj
    by_contra hjne
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjne⟩
    exact not_lt_of_ge (Finset.min'_le S j hjS) hj
  let d : ℕ := k - (m₀.1 + 1)
  have hk_eq : m₀.1 + 1 + d = k := Nat.add_sub_cancel' m₀.2
  let u₁ : Fin (m₀.1 + 1 + d) → Fin M := fun i ↦ w₁ ⟨i.1, by omega⟩
  let u₂ : Fin (m₀.1 + 1 + d) → Fin M := fun i ↦ w₂ ⟨i.1, by omega⟩
  let p : Fin m₀.1 → Fin M := fun j ↦ w₁ ⟨j.1, Nat.lt_trans j.2 m₀.2⟩
  have hu₁_anc : closedBall (z k w₁) (r k) ⊆
      closedBall (z (m₀.1 + 1) (Fin.snoc p (w₁ m₀))) (r (m₀.1 + 1)) := by
    have hsub1 : closedBall (z (m₀.1 + 1 + d) u₁) (r (m₀.1 + 1 + d)) =
        closedBall (z k w₁) (r k) :=
      closedBall_tree_congr z r hk_eq u₁ w₁ fun _ _ _ ↦ rfl
    have h1 := h.descendant_subset d (m₀.1 + 1) u₁
    have hpref1 : (fun i : Fin (m₀.1 + 1) ↦
        u₁ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = Fin.snoc p (w₁ m₀) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [u₁]
      · simp [u₁, p]
    rw [hsub1, hpref1] at h1
    exact h1
  have hu₂_anc : closedBall (z k w₂) (r k) ⊆
      closedBall (z (m₀.1 + 1) (Fin.snoc p (w₂ m₀))) (r (m₀.1 + 1)) := by
    have hsub2 : closedBall (z (m₀.1 + 1 + d) u₂) (r (m₀.1 + 1 + d)) =
        closedBall (z k w₂) (r k) :=
      closedBall_tree_congr z r hk_eq u₂ w₂ fun _ _ _ ↦ rfl
    have h2 := h.descendant_subset d (m₀.1 + 1) u₂
    have hpref2 : (fun i : Fin (m₀.1 + 1) ↦
        u₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = Fin.snoc p (w₂ m₀) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [u₂]
      · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
        exact congrArg Fin.val (hm₀_min ⟨j.1, Nat.lt_trans j.2 m₀.2⟩ j.2).symm
    rw [hsub2, hpref2] at h2
    exact h2
  have hx₁' : dist x₁ (z (m₀.1 + 1) (Fin.snoc p (w₁ m₀))) ≤ r (m₀.1 + 1) :=
    mem_closedBall.1 (hu₁_anc hx₁)
  have hx₂' : dist x₂ (z (m₀.1 + 1) (Fin.snoc p (w₂ m₀))) ≤ r (m₀.1 + 1) :=
    mem_closedBall.1 (hu₂_anc hx₂)
  have hsep : 3 * r (m₀.1 + 1) ≤
      dist (z (m₀.1 + 1) (Fin.snoc p (w₁ m₀))) (z (m₀.1 + 1) (Fin.snoc p (w₂ m₀))) :=
    h.sibling_sep m₀.1 p hm₀_ne
  have htri : dist (z (m₀.1 + 1) (Fin.snoc p (w₁ m₀))) (z (m₀.1 + 1) (Fin.snoc p (w₂ m₀))) ≤
      dist (z (m₀.1 + 1) (Fin.snoc p (w₁ m₀))) x₁ + dist x₁ x₂ +
        dist x₂ (z (m₀.1 + 1) (Fin.snoc p (w₂ m₀))) := by
    calc dist (z (m₀.1 + 1) (Fin.snoc p (w₁ m₀))) (z (m₀.1 + 1) (Fin.snoc p (w₂ m₀)))
        ≤ dist (z (m₀.1 + 1) (Fin.snoc p (w₁ m₀))) x₂ +
            dist x₂ (z (m₀.1 + 1) (Fin.snoc p (w₂ m₀))) := dist_triangle _ _ _
      _ ≤ (dist (z (m₀.1 + 1) (Fin.snoc p (w₁ m₀))) x₁ + dist x₁ x₂) +
            dist x₂ (z (m₀.1 + 1) (Fin.snoc p (w₂ m₀))) :=
          add_le_add_left (dist_triangle _ _ _) _
  have hr_anti : r k ≤ r (m₀.1 + 1) := h.antitone_radius m₀.2
  rw [dist_comm x₁] at hx₁'
  linarith

/-- Any set `U : Set E` with `ediam U < ENNReal.ofReal (r k)` can intersect at most one level-`k`
Cantor closed ball `closedBall (z k w) (r k)`. -/
theorem IsSeparatedBallCantorTree.unique_word_of_ediam_lt {M : ℕ}
    {z : ∀ k : ℕ, (Fin k → Fin M) → E} {r : ℕ → ℝ} (h : IsSeparatedBallCantorTree z r)
    {k : ℕ} {U : Set E} (hdiam : Metric.ediam U < ENNReal.ofReal (r k))
    {w₁ w₂ : Fin k → Fin M}
    (h1 : (U ∩ closedBall (z k w₁) (r k)).Nonempty)
    (h2 : (U ∩ closedBall (z k w₂) (r k)).Nonempty) :
    w₁ = w₂ := by
  by_contra hne
  obtain ⟨x₁, hx₁U, hx₁B⟩ := h1
  obtain ⟨x₂, hx₂U, hx₂B⟩ := h2
  have hdist : r k ≤ dist x₁ x₂ := h.dist_ge_of_ne hne hx₁B hx₂B
  have hed : ENNReal.ofReal (r k) ≤ Metric.ediam U := by
    calc ENNReal.ofReal (r k) ≤ ENNReal.ofReal (dist x₁ x₂) := ENNReal.ofReal_le_ofReal hdist
      _ = edist x₁ x₂ := (edist_dist x₁ x₂).symm
      _ ≤ Metric.ediam U := Metric.edist_le_ediam_of_mem hx₁U hx₂U
  exact not_lt_of_ge hed hdiam

/-- Compactness of `cantorBallSet z r` in a proper metric space. -/
theorem isCompact_cantorBallSet [ProperSpace E] {M : ℕ}
    (z : ∀ k : ℕ, (Fin k → Fin M) → E) (r : ℕ → ℝ) :
    IsCompact (cantorBallSet z r) := by
  have h0 : IsCompact (⋃ w : Fin 0 → Fin M, closedBall (z 0 w) (r 0)) :=
    isCompact_iUnion fun w ↦ isCompact_closedBall (z 0 w) (r 0)
  have hcl : IsClosed (cantorBallSet z r) :=
    isClosed_iInter fun k ↦ isClosed_iUnion_of_finite fun w ↦ isClosed_closedBall
  exact h0.of_isClosed_subset hcl (iInter_subset _ 0)

/-- Every finite word `w : Fin k → Fin M` extends to a point `x ∈ cantorBallSet z r` lying in
`closedBall (z k w) (r k)` whenever `1 ≤ M` and `E` is proper. -/
theorem IsSeparatedBallCantorTree.exists_mem_cantorBallSet_of_word [ProperSpace E]
    {M : ℕ} (hM : 1 ≤ M) {z : ∀ k : ℕ, (Fin k → Fin M) → E} {r : ℕ → ℝ}
    (h : IsSeparatedBallCantorTree z r) (k : ℕ) (w : Fin k → Fin M) :
    ∃ x ∈ cantorBallSet z r, x ∈ closedBall (z k w) (r k) := by
  let i₀ : Fin M := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hM⟩
  let ω : ℕ → Fin M := fun n ↦ if hn : n < k then w ⟨n, hn⟩ else i₀
  have hpref : branchPrefix ω k = w := by
    ext i; simp [branchPrefix, ω, i.2]
  let B : ℕ → Set E := fun m ↦ closedBall (z m (branchPrefix ω m)) (r m)
  have hB_anti : ∀ m : ℕ, B (m + 1) ⊆ B m := fun m ↦ by
    dsimp [B]
    rw [branchPrefix_succ]
    exact h.child_subset m (branchPrefix ω m) (ω m)
  have hB_ne : ∀ m, (B m).Nonempty := fun m ↦
    ⟨z m (branchPrefix ω m), mem_closedBall_self (h.radius_pos m).le⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B
    hB_anti hB_ne (isCompact_closedBall _ _) fun _ ↦ isClosed_closedBall
  refine ⟨x, mem_cantorBallSet_iff.2 fun m ↦ ?_, ?_⟩
  · exact ⟨branchPrefix ω m, mem_iInter.1 hx m⟩
  · rw [← hpref]
    exact mem_iInter.1 hx k

/-- Finite word-counting bound for a finite cover of `cantorBallSet z r`: if `M ≥ 1` and
finitely many sets `t j` (`j ∈ J`) cover `cantorBallSet z r` with each `ediam (t j) < r (k j)`
and `k j ≤ N`, then `1 ≤ ∑ j ∈ J, ((M : ℝ)⁻¹) ^ (k j)`. -/
theorem IsSeparatedBallCantorTree.one_le_sum_inv_pow_of_finset_cover [ProperSpace E]
    {M : ℕ} (hM : 1 ≤ M) {z : ∀ k : ℕ, (Fin k → Fin M) → E} {r : ℕ → ℝ}
    (h : IsSeparatedBallCantorTree z r)
    {ι : Type*} (J : Finset ι) (t : ι → Set E) (k : ι → ℕ) (N : ℕ)
    (hkN : ∀ j ∈ J, k j ≤ N)
    (hdiam : ∀ j ∈ J, Metric.ediam (t j) < ENNReal.ofReal (r (k j)))
    (hcov : cantorBallSet z r ⊆ ⋃ j ∈ J, t j) :
    (1 : ℝ) ≤ ∑ j ∈ J, ((M : ℝ)⁻¹) ^ (k j) := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  let W : Finset (Fin N → Fin M) := Finset.univ
  have hW_sub : W ⊆ J.biUnion fun j ↦
      W.filter fun w ↦ (t j ∩ closedBall (z N w) (r N)).Nonempty := by
    intro w _
    obtain ⟨x, hxC, hxB⟩ := h.exists_mem_cantorBallSet_of_word hM N w
    obtain ⟨j, hjJ, hxt⟩ := mem_iUnion₂.1 (hcov hxC)
    exact Finset.mem_biUnion.2 ⟨j, hjJ, Finset.mem_filter.2 ⟨Finset.mem_univ w, ⟨x, hxt, hxB⟩⟩⟩
  have hcard_each : ∀ j ∈ J,
      (W.filter fun w ↦ (t j ∩ closedBall (z N w) (r N)).Nonempty).card ≤ M ^ (N - k j) := by
    intro j hj
    let d : ℕ := N - k j
    have hkd : k j + d = N := Nat.add_sub_cancel' (hkN j hj)
    let trunc : (Fin N → Fin M) → (Fin (k j) → Fin M) :=
      fun w i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (hkN j hj)⟩
    let S_j := W.filter fun w ↦ (t j ∩ closedBall (z N w) (r N)).Nonempty
    by_cases hS : S_j.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hS
      have hw₀_hit : (t j ∩ closedBall (z N w₀) (r N)).Nonempty :=
        (Finset.mem_filter.1 hw₀).2
      have huniq : ∀ w ∈ S_j, trunc w = trunc w₀ := by
        intro w hw
        have hw_hit : (t j ∩ closedBall (z N w) (r N)).Nonempty :=
          (Finset.mem_filter.1 hw).2
        have hhit_anc : ∀ u : Fin N → Fin M,
            (t j ∩ closedBall (z N u) (r N)).Nonempty →
            (t j ∩ closedBall (z (k j) (trunc u)) (r (k j))).Nonempty := by
          intro u ⟨x, hxt, hxu⟩
          let u' : Fin (k j + d) → Fin M := fun i ↦ u ⟨i.1, by omega⟩
          have hdesc := h.descendant_subset d (k j) u'
          have hsub_eq : closedBall (z (k j + d) u') (r (k j + d)) =
              closedBall (z N u) (r N) :=
            closedBall_tree_congr z r hkd u' u fun _ _ _ ↦ rfl
          rw [hsub_eq] at hdesc
          exact ⟨x, hxt, hdesc hxu⟩
        exact h.unique_word_of_ediam_lt (hdiam j hj) (hhit_anc w hw_hit) (hhit_anc w₀ hw₀_hit)
      -- Map `S_j` injectively into `Fin d → Fin M` via suffix coordinates.
      let tail : (Fin N → Fin M) → (Fin d → Fin M) :=
        fun w i ↦ w ⟨k j + i.1, by omega⟩
      have hinj : Set.InjOn tail (S_j : Set (Fin N → Fin M)) := by
        intro w₁ hw₁ w₂ hw₂ htail
        ext idx
        by_cases hidx : idx.1 < k j
        · exact congrArg Fin.val ((congrFun (huniq w₁ hw₁) ⟨idx.1, hidx⟩).trans
            (congrFun (huniq w₂ hw₂) ⟨idx.1, hidx⟩).symm)
        · have hsub_lt : idx.1 - k j < d := by omega
          have heq_idx : (⟨k j + (idx.1 - k j), by omega⟩ : Fin N) = idx :=
            Fin.ext (by dsimp; omega)
          have h1 := congrFun htail ⟨idx.1 - k j, hsub_lt⟩
          dsimp [tail] at h1
          rw [heq_idx] at h1
          exact congrArg Fin.val h1
      calc S_j.card = (S_j.image tail).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin d → Fin M)).card := Finset.card_le_univ _
        _ = M ^ d := by simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      simp [S_j, hS]
  have hcard_tot : M ^ N ≤ ∑ j ∈ J, M ^ (N - k j) := by
    calc M ^ N = W.card := by simp [W]
      _ ≤ (J.biUnion fun j ↦
            W.filter fun w ↦ (t j ∩ closedBall (z N w) (r N)).Nonempty).card :=
          Finset.card_le_card hW_sub
      _ ≤ ∑ j ∈ J, (W.filter fun w ↦ (t j ∩ closedBall (z N w) (r N)).Nonempty).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ J, M ^ (N - k j) := Finset.sum_le_sum hcard_each
  have hcard_real : ((M : ℝ) ^ N) ≤ ∑ j ∈ J, (M : ℝ) ^ (N - k j) := by
    exact_mod_cast hcard_tot
  have hMN_pos : (0 : ℝ) < (M : ℝ) ^ N := pow_pos hM_pos N
  have hdiv := div_le_div_of_nonneg_right hcard_real hMN_pos.le
  rw [div_self hMN_pos.ne', Finset.sum_div] at hdiv
  refine hdiv.trans_eq (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hsplit : (M : ℝ) ^ N = (M : ℝ) ^ (N - k j) * (M : ℝ) ^ (k j) := by
    rw [← pow_add, Nat.sub_add_cancel (hkN j hj)]
  rw [hsplit, div_mul_eq_div_div, div_self (pow_pos hM_pos _).ne', inv_pow, one_div]

/-- **Hausdorff dimension lower bound for separated homogeneous ball Cantor sets**
(`arXiv:2605.01535`, lines 491–511): in a finite-dimensional real inner product space `E`, if
`z, r` form a separated homogeneous `M`-ary ball Cantor tree (`2 ≤ M`) with geometric radii
`r k = r₀ * λ ^ k` (`0 < r₀`, `0 < λ < 1`), then `ENNReal.ofReal s ≤ dimH (cantorBallSet z r)`
for every `s ≥ 0` satisfying `1 ≤ (M : ℝ) * λ ^ s`. -/
theorem dimH_cantorBallSet_ge [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {M : ℕ} (hM : 2 ≤ M) {z : ∀ k : ℕ, (Fin k → Fin M) → E} {r : ℕ → ℝ}
    (h : IsSeparatedBallCantorTree z r)
    {r₀ lam : ℝ} (hr₀ : 0 < r₀) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hr_eq : ∀ k : ℕ, r k = r₀ * lam ^ k)
    {s : ℝ} (hs : 0 ≤ s) (hcrit : 1 ≤ (M : ℝ) * lam ^ s) :
    ENNReal.ofReal s ≤ dimH (cantorBallSet z r) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let d : ℝ≥0 := ⟨s, hs⟩
    have hd_pos : 0 < (d : ℝ) := hs_pos
    have hd_coe : (d : ℝ≥0∞) = ENNReal.ofReal s := by
      rw [ENNReal.ofReal]
      exact congrArg ENNReal.ofNNReal (Subtype.ext (Real.coe_toNNReal s hs).symm)
    rw [← hd_coe]
    refine le_dimH_of_hausdorffMeasure_ne_zero ?_
    have hM_ge1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
    have hinvM_le : (M : ℝ)⁻¹ ≤ lam ^ s := by
      rw [inv_le_iff_one_le_mul₀' hM_pos]
      exact hcrit
    let c₀ : ℝ := (r₀ * lam ^ 2) ^ s
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) s
    suffices hlb : ENNReal.ofReal c₀ ≤ μH[d] (cantorBallSet z r) by
      intro hzero
      rw [hzero] at hlb
      exact not_lt_of_ge hlb (ENNReal.ofReal_pos.2 hc₀_pos)
    rw [hausdorffMeasure_apply]
    refine le_iSup₂_of_le (ENNReal.ofReal (r 1)) (ENNReal.ofReal_pos.2 (h.radius_pos 1)) ?_
    refine le_iInf₂ fun t hcov ↦ le_iInf fun ht_diam ↦ ?_
    -- Split covers into nonempty non-subsingleton sets and subsingletons, inflate slightly, and
    -- extract a finite subcover by compactness of `cantorBallSet z r`.
    by_cases htop : ∑' n : ℕ, ⨆ (_ : (t n).Nonempty),
        (Metric.ediam (t n)) ^ (d : ℝ) = ∞
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε_pos _ ↦ ?_
      let ε_real : ℝ := (ε : ℝ)
      have hε_real : 0 < ε_real := NNReal.coe_pos.2 hε_pos
      have hgeom_sum : Summable (fun n : ℕ ↦ ε_real / 2 ^ (n + 2)) := by
        have h1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        refine (h1.mul_left (ε_real / 4)).congr fun n ↦ ?_
        rw [pow_add, one_div_pow]; norm_num; ring
      -- For each `n`, construct an open neighborhood `U n` of `t n ∩ C` with controlled diameter.
      have hex_open : ∀ n : ℕ, ∃ (U : Set E) (k : ℕ),
          IsOpen U ∧ t n ∩ cantorBallSet z r ⊆ U ∧
          Metric.ediam U < ENNReal.ofReal (r k) ∧
          ENNReal.ofReal (c₀ * ((M : ℝ)⁻¹) ^ k) ≤
            (⨆ (_ : (t n).Nonempty), (Metric.ediam (t n)) ^ (d : ℝ)) +
              ENNReal.ofReal (ε_real / 2 ^ (n + 2)) := by
        intro n
        by_cases hsub : (t n ∩ cantorBallSet z r).Subsingleton
        · -- Subsingleton intersection: cover the at most one point by a tiny open ball.
          have hpos_term : 0 < ε_real / 2 ^ (n + 2) := by positivity
          have hM_tend : Tendsto (fun m : ℕ ↦ c₀ * ((M : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
            have h1 : Tendsto (fun m : ℕ ↦ ((M : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hM_pos.le)
                (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < M)))
            simpa using h1.const_mul c₀
          obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hM_tend.eventually (gt_mem_nhds hpos_term))
          let ρ₀ : ℝ := r k₀ / 4
          have hρ₀_pos : 0 < ρ₀ := div_pos (h.radius_pos k₀) zero_lt_four
          by_cases hne : (t n ∩ cantorBallSet z r).Nonempty
          · obtain ⟨x₀, hx₀⟩ := hne
            refine ⟨Metric.ball x₀ ρ₀, k₀, isOpen_ball, ?_, ?_, ?_⟩
            · intro y hy
              rw [hsub hy hx₀]
              exact mem_ball_self hρ₀_pos
            · calc Metric.ediam (Metric.ball x₀ ρ₀) ≤ ENNReal.ofReal (2 * ρ₀) :=
                    Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ by
                      linarith [dist_triangle_right x y x₀, mem_ball.1 hx, mem_ball.1 hy]
                _ < ENNReal.ofReal (r k₀) :=
                    (ENNReal.ofReal_lt_ofReal_iff (h.radius_pos k₀)).2
                      (by dsimp [ρ₀]; linarith [h.radius_pos k₀])
            · exact (ENNReal.ofReal_le_ofReal (hk₀ k₀ le_rfl).le).trans le_add_self
          · rw [Set.not_nonempty_iff_eq_empty] at hne
            refine ⟨∅, k₀, isOpen_empty, by simp [hne], ?_, ?_⟩
            · simp [ENNReal.ofReal_pos.2 (h.radius_pos k₀)]
            · exact (ENNReal.ofReal_le_ofReal (hk₀ k₀ le_rfl).le).trans le_add_self
        · -- Non-subsingleton intersection: `0 < diam (t n) ≤ r 1`.
          have htn_nonsub : ¬Set.Subsingleton (t n) := fun hs' ↦ hsub (hs'.anti inter_subset_left)
          have htn_ne : (t n).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact htn_nonsub (hemp ▸ Set.subsingleton_empty)
          have hdiam_ne_top : Metric.ediam (t n) ≠ ∞ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam n)
          have hdiam_pos : 0 < Metric.diam (t n) := by
            rw [Metric.diam, ENNReal.toReal_pos_iff]
            refine ⟨?_, lt_top_iff_ne_top.2 hdiam_ne_top⟩
            rw [pos_iff_ne_zero]
            intro h0
            exact htn_nonsub (Metric.ediam_eq_zero_iff.1 h0)
          have hdiam_le_r1 : Metric.diam (t n) ≤ r 1 := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam n)
            rwa [ENNReal.toReal_ofReal (h.radius_pos 1).le] at h1
          -- Find `k ≥ 1` with `r (k + 1) < diam (t n) ≤ r k`.
          have hex_k : ∃ k : ℕ, 1 ≤ k ∧ r (k + 1) < Metric.diam (t n) ∧
              Metric.diam (t n) ≤ r k := by
            have hr_tend : Tendsto r atTop (𝓝 0) := by
              have h1 : Tendsto (fun m : ℕ ↦ r₀ * lam ^ m) atTop (𝓝 0) := by
                simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul r₀
              exact h1.congr fun m ↦ (hr_eq m).symm
            obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hr_tend.eventually (gt_mem_nhds hdiam_pos))
            let S_k := (Finset.Icc 1 (N₁ + 1)).filter fun m ↦ Metric.diam (t n) ≤ r m
            have hSk_ne : S_k.Nonempty := ⟨1, Finset.mem_filter.2
              ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, hdiam_le_r1⟩⟩
            let k := S_k.max' hSk_ne
            have hk_mem := Finset.max'_mem S_k hSk_ne
            have hk_ge1 : 1 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk_mem).1).1
            have hk_le_r : Metric.diam (t n) ≤ r k := (Finset.mem_filter.1 hk_mem).2
            have hk1_lt : r (k + 1) < Metric.diam (t n) := by
              by_contra hle
              rw [not_lt] at hle
              have hk_lt_N1 : k + 1 ≤ N₁ + 1 := by
                by_contra hgt
                have hrk_lt : r k < Metric.diam (t n) := hN₁ k (by omega)
                linarith
              have hk1_mem : k + 1 ∈ S_k := Finset.mem_filter.2
                ⟨Finset.mem_Icc.2 ⟨by omega, hk_lt_N1⟩, hle⟩
              exact not_lt_of_ge (Finset.le_max' S_k (k + 1) hk1_mem) (Nat.lt_succ_self k)
            exact ⟨k, hk_ge1, hk1_lt, hk_le_r⟩
          obtain ⟨k, hk1, hk1_lt, hk_le_r⟩ := hex_k
          -- Choose `η > 0` so `thickening η (t n)` is open, contains `t n`, and has
          -- `ediam (thickening η (t n)) < ENNReal.ofReal (r (k - 1))`.
          have hr_strict : r k < r (k - 1) := by
            rw [hr_eq k, hr_eq (k - 1)]
            have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
            conv_lhs => rw [hk_eq, pow_succ]
            have hlt1 : r₀ * (lam ^ (k - 1) * lam) < r₀ * (lam ^ (k - 1) * 1) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlam1 (pow_pos hlam0 _)) hr₀
            linarith
          let η : ℝ := (r (k - 1) - r k) / 4
          have hη_pos : 0 < η := by dsimp [η]; linarith
          refine ⟨Metric.thickening η (t n), k - 1, Metric.isOpen_thickening,
            inter_subset_left.trans (Metric.self_subset_thickening hη_pos _), ?_, ?_⟩
          · calc Metric.ediam (Metric.thickening η (t n))
                ≤ ENNReal.ofReal (r k + 2 * η) :=
                  Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦ by
                    obtain ⟨x', hx', hxx'⟩ := Metric.mem_thickening_iff.1 hx
                    obtain ⟨y', hy', hyy'⟩ := Metric.mem_thickening_iff.1 hy
                    have hx'y' : dist x' y' ≤ r k :=
                      (Metric.dist_le_diam_of_mem
                        (not_not.1 (Metric.ediam_eq_top_iff_unbounded.not.1 hdiam_ne_top))
                        hx' hy').trans hk_le_r
                    linarith [dist_triangle4 x x' y' y, dist_comm y y']
              _ < ENNReal.ofReal (r (k - 1)) :=
                  (ENNReal.ofReal_lt_ofReal_iff (h.radius_pos (k - 1))).2 (by dsimp [η]; linarith)
          · have hstep1 : c₀ * ((M : ℝ)⁻¹) ^ (k - 1) ≤ (r (k + 1)) ^ s := by
              have hinv_pow : ((M : ℝ)⁻¹) ^ (k - 1) ≤ (lam ^ s) ^ (k - 1) :=
                pow_le_pow_left₀ (inv_nonneg.2 hM_pos.le) hinvM_le (k - 1)
              have hk_eq : k + 1 = 2 + (k - 1) := by omega
              calc c₀ * ((M : ℝ)⁻¹) ^ (k - 1)
                  ≤ c₀ * (lam ^ s) ^ (k - 1) := mul_le_mul_of_nonneg_left hinv_pow hc₀_pos.le
                _ = (r₀ * lam ^ 2) ^ s * (lam ^ (k - 1)) ^ s := by
                    dsimp [c₀]
                    rw [← Real.rpow_natCast (lam ^ s) (k - 1), ← Real.rpow_mul hlam0.le,
                      mul_comm s, Real.rpow_mul hlam0.le, Real.rpow_natCast]
                _ = (r₀ * lam ^ 2 * lam ^ (k - 1)) ^ s :=
                    (Real.mul_rpow (by positivity) (pow_nonneg hlam0.le _)).symm
                _ = (r₀ * lam ^ (k + 1)) ^ s := by
                    rw [hk_eq, pow_add]; ring_nf
                _ = (r (k + 1)) ^ s := by rw [hr_eq (k + 1)]
            have hstep2 : (r (k + 1)) ^ s ≤ (Metric.diam (t n)) ^ (d : ℝ) :=
              Real.rpow_le_rpow (h.radius_pos (k + 1)).le hk1_lt.le hs
            have hsup_eq : (⨆ (_ : (t n).Nonempty),
                (Metric.ediam (t n)) ^ (d : ℝ)) =
                ENNReal.ofReal ((Metric.diam (t n)) ^ (d : ℝ)) := by
              rw [ciSup_pos htn_ne, Metric.diam,
                ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg d.coe_nonneg,
                ENNReal.ofReal_toReal hdiam_ne_top]
            rw [hsup_eq]
            exact (ENNReal.ofReal_le_ofReal (hstep1.trans hstep2)).trans le_self_add
      choose U k hU_open hU_cov hU_diam hU_cost using hex_open
      have hC_cov : cantorBallSet z r ⊆ ⋃ n : ℕ, U n := by
        intro x hxC
        obtain ⟨n, hxn⟩ := mem_iUnion.1 (hcov hxC)
        exact mem_iUnion.2 ⟨n, hU_cov n ⟨hxn, hxC⟩⟩
      obtain ⟨J, hJ⟩ := (isCompact_cantorBallSet z r).elim_finite_subcover U hU_open hC_cov
      let N : ℕ := J.sup k
      have hkN : ∀ j ∈ J, k j ≤ N := fun j hj ↦ Finset.le_sup hj
      have hsum_one := h.one_le_sum_inv_pow_of_finset_cover hM_ge1 J U k N hkN
        (fun j _ ↦ hU_diam j) hJ
      have hc₀_sum : ENNReal.ofReal c₀ ≤
          ∑ j ∈ J, ENNReal.ofReal (c₀ * ((M : ℝ)⁻¹) ^ (k j)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc c₀ = c₀ * 1 := (mul_one c₀).symm
          _ ≤ c₀ * ∑ j ∈ J, ((M : ℝ)⁻¹) ^ (k j) :=
              mul_le_mul_of_nonneg_left hsum_one hc₀_pos.le
          _ = ∑ j ∈ J, c₀ * ((M : ℝ)⁻¹) ^ (k j) := Finset.mul_sum _ _ _
      calc ENNReal.ofReal c₀
          ≤ ∑ j ∈ J, ENNReal.ofReal (c₀ * ((M : ℝ)⁻¹) ^ (k j)) := hc₀_sum
        _ ≤ ∑ j ∈ J,
              ((⨆ (_ : (t j).Nonempty), (Metric.ediam (t j)) ^ (d : ℝ)) +
                ENNReal.ofReal (ε_real / 2 ^ (j + 2))) :=
            Finset.sum_le_sum fun j _ ↦ hU_cost j
        _ = (∑ j ∈ J, ⨆ (_ : (t j).Nonempty), (Metric.ediam (t j)) ^ (d : ℝ)) +
              ∑ j ∈ J, ENNReal.ofReal (ε_real / 2 ^ (j + 2)) :=
            Finset.sum_add_distrib
        _ ≤ (∑' n : ℕ, ⨆ (_ : (t n).Nonempty), (Metric.ediam (t n)) ^ (d : ℝ)) +
              ∑' n : ℕ, ENNReal.ofReal (ε_real / 2 ^ (n + 2)) :=
            add_le_add (sum_le_tsum J) (sum_le_tsum J)
        _ ≤ (∑' n : ℕ, ⨆ (_ : (t n).Nonempty), (Metric.ediam (t n)) ^ (d : ℝ)) +
              (ε : ℝ≥0∞) := by
            gcongr
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeom_sum]
            have htsum_eq : ∑' n : ℕ, ε_real / 2 ^ (n + 2) = ε_real / 2 := by
              have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
                rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                norm_num
              have h2 : (∑' n : ℕ, ε_real / 2 ^ (n + 2)) =
                  (ε_real / 4) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by
                rw [← tsum_mul_left]
                refine tsum_congr fun n ↦ ?_
                rw [pow_add, one_div_pow]; norm_num; ring
              rw [h2, h1]; ring
            rw [htsum_eq]
            have hcoe_ε : (ε : ℝ≥0∞) = ENNReal.ofReal ε_real := (ENNReal.ofReal_coe_nnreal).symm
            rw [hcoe_ε]
            exact ENNReal.ofReal_le_ofReal (by linarith)

end SeparatedBallCantor

end Papers.arxiv_2605_01535
