module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeraj Rajindran Nair, Christopher Ferrie,
   "Local tensor-train surrogates for quantum learning models", arXiv:2604.25631,
   https://arxiv.org/abs/2604.25631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Taylor Model and Factorial Feature Embedding

Formalizes Sections 2, 3, and the derivative-scaling lemma of Section 5 of
*Local tensor-train surrogates for quantum learning models* (`arXiv:2604.25631`):

- `def:patch`: local $\ell^\infty$-hypercube patch `patch`, normalized coordinate
  `normalizedCoord`, and unit hypercube `unitCube`.
- `ass:smooth`: local smoothness on `patch x₀ r` (`ContDiffOn ℝ (p + 1) g (patch x₀ r)`) and
  derivative bounds `derivBound` ($C_{p+1}^{(x)}$) and `derivBoundLe` ($C_{\le p}^{(x)}$).
- `thm:taylor`: multivariate Taylor polynomial `taylorPoly` and truncation error bound
  `taylor_truncation_error`.
- `def:features`: factorial feature vector `factorialFeature` and box-indexed tensor-product
  feature map `featureMap`.
- `def:Astar`: embedded Taylor coefficient tensor `taylorCoeffTensor` and chain-rule equivalence
  `taylorCoeffTensor_eq_normalized`.
- `lem:taylor_ip`: inner-product identity `taylorPoly_eq_frobInner`.
- `lem:bessel`: modified Bessel constant `modifiedBesselI0Two` ($I_0(2)$), feature norm constant
  `featureNormConst` ($K = \sqrt{I_0(2)}$), and uniform bound `frobNorm_featureMap_le`.
- `lem:lambda_star`: radius-dependent Frobenius norm bound `lambdaStar` and
  `frobNorm_taylorCoeffTensor_le`.
- `lem:scale_derivs`: normalized derivative scaling `normalizedDerivBound_le`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators Nat

namespace Papers.arxiv_2604_25631

/-! ### Patch and Normalized Coordinates (`def:patch`) -/

/-- The $\ell^\infty$-hypercube patch $\mathcal{B}(x_0, r) = \{x \in \mathbb{R}^N :
\|x - x_0\|_\infty \le r\}$ (Definition `def:patch`). -/
def patch {N : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) : Set (Fin N → ℝ) :=
  Metric.closedBall x₀ r

/-- The unit hypercube $[-1, 1]^N \subset \mathbb{R}^N$. -/
def unitCube (N : ℕ) : Set (Fin N → ℝ) :=
  Metric.closedBall (0 : Fin N → ℝ) 1

/-- Normalized coordinate $\xi = (x - x_0) / r$ (componentwise, Definition `def:patch`). -/
def normalizedCoord {N : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (x i - x₀ i) / r

/-- Normalized local target function $f(\xi) = g(x_0 + r \xi)$ (Definition `ass:smooth`). -/
def normalizedTarget {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) :
    (Fin N → ℝ) → ℝ :=
  fun ξ ↦ g (x₀ + r • ξ)

lemma mem_patch_iff {N : ℕ} {x₀ x : Fin N → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ patch x₀ r ↔ ∀ i : Fin N, |x i - x₀ i| ≤ r := by
  simp only [patch, Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq]

lemma mem_unitCube_iff {N : ℕ} {ξ : Fin N → ℝ} :
    ξ ∈ unitCube N ↔ ∀ i : Fin N, |ξ i| ≤ 1 := by
  simp only [unitCube, Metric.mem_closedBall, dist_pi_le_iff zero_le_one, Pi.zero_apply,
    Real.dist_eq, sub_zero]

lemma normalizedCoord_mem_unitCube {N : ℕ} {x₀ x : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ patch x₀ r) : normalizedCoord x₀ r x ∈ unitCube N := by
  rw [mem_unitCube_iff]
  intro i
  rw [normalizedCoord, abs_div, abs_of_pos hr, div_le_one hr]
  exact (mem_patch_iff hr.le).mp hx i

lemma affineMap_mem_patch {N : ℕ} {x₀ ξ : Fin N → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hξ : ξ ∈ unitCube N) : x₀ + r • ξ ∈ patch x₀ r := by
  rw [mem_patch_iff hr]
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
    abs_of_nonneg hr]
  calc r * |ξ i| ≤ r * 1 := mul_le_mul_of_nonneg_left (mem_unitCube_iff.mp hξ i) hr
    _ = r := mul_one r

lemma add_smul_normalizedCoord {N : ℕ} {x₀ x : Fin N → ℝ} {r : ℝ} (hr : r ≠ 0) :
    x₀ + r • normalizedCoord x₀ r x = x := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, normalizedCoord]
  field_simp
  ring

lemma normalizedCoord_add_smul {N : ℕ} {x₀ ξ : Fin N → ℝ} {r : ℝ} (hr : r ≠ 0) :
    normalizedCoord x₀ r (x₀ + r • ξ) = ξ := by
  ext i
  simp only [normalizedCoord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  field_simp

lemma isCompact_patch {N : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) : IsCompact (patch x₀ r) :=
  isCompact_closedBall x₀ r

lemma isClosed_patch {N : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) : IsClosed (patch x₀ r) :=
  Metric.isClosed_closedBall

lemma continuous_normalizedCoord {N : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) :
    Continuous (normalizedCoord x₀ r) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : Fin N → ℝ ↦ (x i - x₀ i) / r
  fun_prop

lemma convex_patch {N : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) : Convex ℝ (patch x₀ r) :=
  convex_closedBall x₀ r

lemma uniqueDiffOn_patch {N : ℕ} (x₀ : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (patch x₀ r) := by
  have hpi : patch x₀ r = Set.univ.pi fun i : Fin N ↦ Set.Icc (x₀ i - r) (x₀ i + r) := by
    ext x
    rw [mem_patch_iff hr.le, Set.mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    rw [abs_le, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hpi]
  exact UniqueDiffOn.univ_pi fun i ↦ uniqueDiffOn_Icc (by linarith)

lemma uniqueDiffOn_unitCube (N : ℕ) : UniqueDiffOn ℝ (unitCube N) :=
  uniqueDiffOn_patch (0 : Fin N → ℝ) zero_lt_one

lemma patch_subset_closure_interior {N : ℕ} (x₀ : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    patch x₀ r ⊆ closure (interior (patch x₀ r)) := by
  intro x hx
  have hball : Metric.ball x₀ r ⊆ interior (patch x₀ r) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  exact closure_mono hball ((closure_ball x₀ hr.ne').symm ▸ hx)

/-! ### Multi-Index Combinatorics and Partial Derivatives -/

/-- Total degree $|\alpha| = \sum_{i=1}^N \alpha_i$ of a multi-index $\alpha \in \mathbb{N}_0^N$. -/
def multiIndexSum {N : ℕ} (α : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, α i

/-- Multi-index factorial $\alpha! = \prod_{i=1}^N \alpha_i!$. -/
def multiIndexFact {N : ℕ} (α : Fin N → ℕ) : ℕ :=
  ∏ i : Fin N, (α i)!

/-- Monomial $\xi^\alpha = \prod_{i=1}^N \xi_i^{\alpha_i}$. -/
def multiIndexPow {N : ℕ} (ξ : Fin N → ℝ) (α : Fin N → ℕ) : ℝ :=
  ∏ i : Fin N, (ξ i) ^ (α i)

/-- The simplex of multi-indices of exact total degree $m$:
$\{\alpha \in \mathbb{N}_0^N : |\alpha| = m\}$. -/
def multiIndexExact (N m : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.range (m + 1)).filter fun α ↦ multiIndexSum α = m

/-- The simplex of multi-indices of total degree at most $p$:
$\{\alpha \in \mathbb{N}_0^N : |\alpha| \le p\}$. -/
def multiIndexSimplex (N p : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.range (p + 1)).filter fun α ↦ multiIndexSum α ≤ p

lemma mem_multiIndexExact_iff {N m : ℕ} {α : Fin N → ℕ} :
    α ∈ multiIndexExact N m ↔ multiIndexSum α = m := by
  simp only [multiIndexExact, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ multiIndexSum α :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma mem_multiIndexSimplex_iff {N p : ℕ} {α : Fin N → ℕ} :
    α ∈ multiIndexSimplex N p ↔ multiIndexSum α ≤ p := by
  simp only [multiIndexSimplex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ multiIndexSum α :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma multiIndexFact_pos {N : ℕ} (α : Fin N → ℕ) : 0 < multiIndexFact α :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

/-- Canonical list of coordinates containing `α i` copies of each `i : Fin N`. -/
def multiIndexList {N : ℕ} (α : Fin N → ℕ) : List (Fin N) :=
  (List.finRange N).flatMap fun i ↦ List.replicate (α i) i

lemma multiIndexList_length {N : ℕ} (α : Fin N → ℕ) :
    (multiIndexList α).length = multiIndexSum α := by
  simp only [multiIndexList, List.length_flatMap, List.length_replicate, multiIndexSum]
  rw [← Fin.sum_univ_def]

lemma multiIndexList_count {N : ℕ} (α : Fin N → ℕ) (i : Fin N) :
    (multiIndexList α).count i = α i := by
  simp only [multiIndexList, List.count_flatMap]
  rw [← Fin.sum_univ_def]
  have hterm : ∀ x : Fin N, (List.replicate (α x) x).count i = if x = i then α x else 0 := by
    intro x
    rw [List.count_replicate]
    by_cases h : x = i
    · subst h; simp
    · simp [h]
  simp [hterm]

/-- Canonical tuple `Fin |α| → Fin N` hitting each coordinate `i` exactly `α i` times. -/
def multiIndexCoord {N : ℕ} (α : Fin N → ℕ) (j : Fin (multiIndexSum α)) : Fin N :=
  (multiIndexList α).get (j.cast (multiIndexList_length α).symm)

lemma card_filter_multiIndexCoord {N : ℕ} (α : Fin N → ℕ) (i : Fin N) :
    (Finset.univ.filter fun j : Fin (multiIndexSum α) ↦ multiIndexCoord α j = i).card = α i := by
  have h1 := multiIndexList_count α i
  rw [List.count_eq_countP, List.countP_eq_length_filter] at h1
  rw [← h1]
  have heq : ∀ (l : List (Fin N)),
      (Finset.univ.filter fun j : Fin l.length ↦ l.get j = i).card =
        (l.filter (· == i)).length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.filter_cons, beq_iff_eq]
      have hcard :
          (Finset.univ.filter fun j : Fin (t.length + 1) ↦ (a :: t).get j = i).card =
            (if a = i then 1 else 0) +
              (Finset.univ.filter fun j : Fin t.length ↦ t.get j = i).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ]
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ, Finset.card_filter]
        rfl
      rw [hcard, ih]
      split_ifs <;> simp [Nat.add_comm]
  rw [← heq (multiIndexList α)]
  refine Finset.card_bij (fun j _ ↦ j.cast (multiIndexList_length α).symm) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro j hj
    refine ⟨j.cast (multiIndexList_length α), ?_, by ext; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj

/-- Multi-index partial derivative $\partial_x^\alpha g(x)$ within a set $s \subseteq \mathbb{R}^N$,
defined via `iteratedFDerivWithin` evaluated on the canonical tuple of standard basis vectors
containing $\alpha_i$ copies of $e_i$. -/
def partialDerivWithin {N : ℕ} (α : Fin N → ℕ) (g : (Fin N → ℝ) → ℝ)
    (s : Set (Fin N → ℝ)) (x : Fin N → ℝ) : ℝ :=
  iteratedFDerivWithin ℝ (multiIndexSum α) g s x
    (fun j ↦ Pi.single (multiIndexCoord α j) (1 : ℝ))

/-- Derivative supremum $C_{p+1}^{(x)} = \sup_{x \in \mathcal{B}(x_0, r)}
\max_{|\alpha| = p+1} |\partial_x^\alpha g(x)|$ (Definition `ass:smooth`). -/
def derivBound {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) : ℝ :=
  sSup {t : ℝ | ∃ x ∈ patch x₀ r, ∃ α ∈ multiIndexExact N (p + 1),
    t = |partialDerivWithin α g (patch x₀ r) x|}

/-- Derivative supremum $C_{\le p}^{(x)} = \sup_{x \in \mathcal{B}(x_0, r)}
\max_{0 \le |\alpha| \le p} |\partial_x^\alpha g(x)|$ (Definition `ass:smooth`). -/
def derivBoundLe {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) : ℝ :=
  sSup {t : ℝ | ∃ x ∈ patch x₀ r, ∃ α ∈ multiIndexSimplex N p,
    t = |partialDerivWithin α g (patch x₀ r) x|}

/-- Normalized derivative supremum $C_{p+1}^{(\xi)} = \sup_{\xi \in [-1,1]^N}
\max_{|\alpha| = p+1} |\partial_\xi^\alpha f(\xi)|$ (Lemma `lem:scale_derivs`). -/
def normalizedDerivBound {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) : ℝ :=
  derivBound (normalizedTarget g x₀ r) (0 : Fin N → ℝ) 1 p

lemma continuousOn_partialDerivWithin {N : ℕ} {g : (Fin N → ℝ) → ℝ} {s : Set (Fin N → ℝ)}
    {m : ℕ} (hg : ContDiffOn ℝ m g s) (hs : UniqueDiffOn ℝ s)
    {α : Fin N → ℕ} (hα : multiIndexSum α ≤ m) :
    ContinuousOn (partialDerivWithin α g s) s := by
  unfold partialDerivWithin
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ (multiIndexSum α) g s) s :=
    hg.continuousOn_iteratedFDerivWithin (by exact_mod_cast hα) hs
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiIndexSum α) ↦ Fin N → ℝ) ℝ
    (fun j ↦ Pi.single (multiIndexCoord α j) (1 : ℝ))).continuous.comp_continuousOn hcont

lemma bddAbove_derivSet_exact {N : ℕ} {g : (Fin N → ℝ) → ℝ} {x₀ : Fin N → ℝ} {r : ℝ} {p : ℕ}
    (hr : 0 < r) (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r)) :
    BddAbove {t : ℝ | ∃ x ∈ patch x₀ r, ∃ α ∈ multiIndexExact N (p + 1),
      t = |partialDerivWithin α g (patch x₀ r) x|} := by
  have hα_bdd : ∀ α : {α // α ∈ multiIndexExact N (p + 1)},
      BddAbove ((fun x ↦ |partialDerivWithin α.1 g (patch x₀ r) x|) '' patch x₀ r) := by
    intro α
    have hcont : ContinuousOn (fun x ↦ |partialDerivWithin α.1 g (patch x₀ r) x|) (patch x₀ r) :=
      (continuousOn_partialDerivWithin hg (uniqueDiffOn_patch x₀ hr)
        (mem_multiIndexExact_iff.mp α.2).le).abs
    exact ((isCompact_patch x₀ r).image_of_continuousOn hcont).bddAbove
  choose M hM using hα_bdd
  refine ⟨∑ α : {α // α ∈ multiIndexExact N (p + 1)}, max (M α) 0, ?_⟩
  rintro t ⟨x, hx, α, hα, rfl⟩
  let α' : {α // α ∈ multiIndexExact N (p + 1)} := ⟨α, hα⟩
  have hle : |partialDerivWithin α g (patch x₀ r) x| ≤ max (M α') 0 :=
    (hM α' ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  exact hle.trans (Finset.single_le_sum (fun β _ ↦ le_max_right (M β) 0) (Finset.mem_univ α'))

lemma bddAbove_derivSet_simplex {N : ℕ} {g : (Fin N → ℝ) → ℝ} {x₀ : Fin N → ℝ} {r : ℝ} {p : ℕ}
    (hr : 0 < r) (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r)) :
    BddAbove {t : ℝ | ∃ x ∈ patch x₀ r, ∃ α ∈ multiIndexSimplex N p,
      t = |partialDerivWithin α g (patch x₀ r) x|} := by
  have hα_bdd : ∀ α : {α // α ∈ multiIndexSimplex N p},
      BddAbove ((fun x ↦ |partialDerivWithin α.1 g (patch x₀ r) x|) '' patch x₀ r) := by
    intro α
    have hle : multiIndexSum α.1 ≤ p + 1 := Nat.le_succ_of_le (mem_multiIndexSimplex_iff.mp α.2)
    have hcont : ContinuousOn (fun x ↦ |partialDerivWithin α.1 g (patch x₀ r) x|) (patch x₀ r) :=
      (continuousOn_partialDerivWithin hg (uniqueDiffOn_patch x₀ hr) hle).abs
    exact ((isCompact_patch x₀ r).image_of_continuousOn hcont).bddAbove
  choose M hM using hα_bdd
  refine ⟨∑ α : {α // α ∈ multiIndexSimplex N p}, max (M α) 0, ?_⟩
  rintro t ⟨x, hx, α, hα, rfl⟩
  let α' : {α // α ∈ multiIndexSimplex N p} := ⟨α, hα⟩
  have hle : |partialDerivWithin α g (patch x₀ r) x| ≤ max (M α') 0 :=
    (hM α' ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  exact hle.trans (Finset.single_le_sum (fun β _ ↦ le_max_right (M β) 0) (Finset.mem_univ α'))

lemma abs_partialDerivWithin_le_derivBound {N : ℕ} {g : (Fin N → ℝ) → ℝ} {x₀ : Fin N → ℝ}
    {r : ℝ} {p : ℕ} (hr : 0 < r) (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r))
    {x : Fin N → ℝ} (hx : x ∈ patch x₀ r) {α : Fin N → ℕ} (hα : multiIndexSum α = p + 1) :
    |partialDerivWithin α g (patch x₀ r) x| ≤ derivBound g x₀ r p :=
  le_csSup (bddAbove_derivSet_exact hr hg) ⟨x, hx, α, mem_multiIndexExact_iff.mpr hα, rfl⟩

lemma abs_partialDerivWithin_le_derivBoundLe {N : ℕ} {g : (Fin N → ℝ) → ℝ} {x₀ : Fin N → ℝ}
    {r : ℝ} {p : ℕ} (hr : 0 < r) (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r))
    {x : Fin N → ℝ} (hx : x ∈ patch x₀ r) {α : Fin N → ℕ} (hα : multiIndexSum α ≤ p) :
    |partialDerivWithin α g (patch x₀ r) x| ≤ derivBoundLe g x₀ r p :=
  le_csSup (bddAbove_derivSet_simplex hr hg) ⟨x, hx, α, mem_multiIndexSimplex_iff.mpr hα, rfl⟩

lemma derivBound_nonneg {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) :
    0 ≤ derivBound g x₀ r p := by
  apply Real.sSup_nonneg
  rintro t ⟨_, _, _, _, rfl⟩
  exact abs_nonneg _

lemma derivBoundLe_nonneg {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) :
    0 ≤ derivBoundLe g x₀ r p := by
  apply Real.sSup_nonneg
  rintro t ⟨_, _, _, _, rfl⟩
  exact abs_nonneg _

/-! ### Symmetry of `iteratedFDerivWithin` and Multivariate Taylor Theorem (`thm:taylor`) -/

private lemma contDiffOn_iteratedFDerivWithin_right {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {m i j : ℕ} (hf : ContDiffOn ℝ m f s) (hs : UniqueDiffOn ℝ s)
    (hij : j + i ≤ m) :
    ContDiffOn ℝ j (iteratedFDerivWithin ℝ i f s) s :=
  fun x hx ↦ (hf x hx).iteratedFDerivWithin_right hs (by exact_mod_cast hij) hx

private lemma iteratedFDerivWithin_swap_adjacent {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {m k : ℕ} (hf : ContDiffOn ℝ m f s) (hs : UniqueDiffOn ℝ s)
    (hcl : s ⊆ closure (interior s))
    (hkm : k + 2 ≤ m) {x : E} (hx : x ∈ s) (i : Fin (k + 1)) (v : Fin (k + 2) → E) :
    iteratedFDerivWithin ℝ (k + 2) f s x (v ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDerivWithin ℝ (k + 2) f s x v := by
  induction k generalizing f m x with
  | zero =>
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    have h2 : ContDiffWithinAt ℝ 2 f s x := (hf x hx).of_le (by exact_mod_cast hkm)
    have hsym : IsSymmSndFDerivWithinAt ℝ f s x :=
      h2.isSymmSndFDerivWithinAt (by simp) hs (hcl hx) hx
    have hcons := hsym.iteratedFDerivWithin_cons hs hx (v := v 1) (w := v 0)
    have hv1 : (v ∘ Equiv.swap (0 : Fin 1).castSucc (0 : Fin 1).succ) = ![v 1, v 0] := by
      ext j
      fin_cases j <;> simp
    have hv2 : v = ![v 0, v 1] := by
      ext j
      fin_cases j <;> simp
    rw [hv1, hcons, ← hv2]
  | succ k ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have hfd : ContDiffOn ℝ 2 (iteratedFDerivWithin ℝ (k + 1) f s) s :=
        contDiffOn_iteratedFDerivWithin_right hf hs (j := 2) (by omega)
      have hsym : IsSymmSndFDerivWithinAt ℝ (iteratedFDerivWithin ℝ (k + 1) f s) s x :=
        (hfd x hx).isSymmSndFDerivWithinAt (by simp) hs (hcl hx) hx
      have hdiff_fd : DifferentiableWithinAt ℝ
          (fderivWithin ℝ (iteratedFDerivWithin ℝ (k + 1) f s) s) s x :=
        (hfd.fderivWithin hs (m := 1) (by norm_num)).differentiableOn (by simp) x hx
      have h1 : ∀ w : Fin (k + 3) → E,
          iteratedFDerivWithin ℝ (k + 3) f s x w =
            fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ (k + 1) f s) s) s x
              (w 0) (w 1) (Fin.tail (Fin.tail w)) := by
        intro w
        rw [iteratedFDerivWithin_succ_apply_left, iteratedFDerivWithin_succ_eq_comp_left]
        let iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) ↦ E) F).symm
        let isoL : (E →L[ℝ] E [×k + 1]→L[ℝ] F) →L[ℝ] E [×k + 2]→L[ℝ] F :=
          iso.toContinuousLinearEquiv.toContinuousLinearMap
        have hcomp :
            fderivWithin ℝ (iso ∘ fderivWithin ℝ (iteratedFDerivWithin ℝ (k + 1) f s) s) s x =
              isoL.comp
                (fderivWithin ℝ (fderivWithin ℝ (iteratedFDerivWithin ℝ (k + 1) f s) s) s x) :=
          (isoL.hasFDerivAt.comp_hasFDerivWithinAt x
            hdiff_fd.hasFDerivWithinAt).fderivWithin (hs x hx)
        rw [hcomp]
        rfl
      rw [h1, h1]
      have htail : Fin.tail (Fin.tail (v ∘ Equiv.swap (0 : Fin (k + 2)).castSucc
          (0 : Fin (k + 2)).succ)) = Fin.tail (Fin.tail v) := by
        ext r
        have hne0 : r.succ.succ ≠ (0 : Fin (k + 3)) := Fin.succ_ne_zero _
        have hne1 : r.succ.succ ≠ (1 : Fin (k + 3)) := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
        simp only [Fin.tail, Function.comp_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one]
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      have h0 : (v ∘ Equiv.swap (0 : Fin (k + 2)).castSucc (0 : Fin (k + 2)).succ) 0 = v 1 := by
        simp
      have h1' : (v ∘ Equiv.swap (0 : Fin (k + 2)).castSucc (0 : Fin (k + 2)).succ) 1 = v 0 := by
        simp
      rw [htail, h0, h1']
      exact congrFun (congrArg DFunLike.coe (hsym.eq (v 1) (v 0))) (Fin.tail (Fin.tail v))
    · have heq_fn :
          (fun y ↦ iteratedFDerivWithin ℝ (k + 2) f s y
            ((v ∘ Equiv.swap j.succ.castSucc j.succ.succ) ∘ Fin.succ)) =ᶠ[nhdsWithin x s]
          (fun y ↦ iteratedFDerivWithin ℝ (k + 2) f s y (v ∘ Fin.succ)) := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hswap : (v ∘ Equiv.swap j.succ.castSucc j.succ.succ) ∘ Fin.succ =
            (v ∘ Fin.succ) ∘ Equiv.swap j.castSucc j.succ := by
          ext r
          simp only [Function.comp_apply]
          congr 1
          by_cases hr1 : r = j.castSucc
          · subst hr1; simp
          · by_cases hr2 : r = j.succ
            · subst hr2; simp
            · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2, Equiv.swap_apply_of_ne_of_ne]
              · intro h; exact hr1 (Fin.succ_injective _ h)
              · intro h; exact hr2 (Fin.succ_injective _ h)
        rw [hswap]
        exact ih hf (by omega) hy j (v ∘ Fin.succ)
      have hdiff_iter : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ (k + 2) f s) s x :=
        (contDiffOn_iteratedFDerivWithin_right hf hs (j := 1) (by omega)).differentiableOn
          (by simp) x hx
      have happly : ∀ w : Fin (k + 3) → E,
          iteratedFDerivWithin ℝ (k + 3) f s x w =
            fderivWithin ℝ (fun y ↦ iteratedFDerivWithin ℝ (k + 2) f s y (Fin.tail w)) s x
              (w 0) := by
        intro w
        rw [iteratedFDerivWithin_succ_apply_left]
        let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 2) ↦ E) F (Fin.tail w)
        have hcomp := (ev.hasFDerivAt.comp_hasFDerivWithinAt x
          hdiff_iter.hasFDerivWithinAt).fderivWithin (hs x hx)
        exact (congrFun (congrArg DFunLike.coe hcomp) (w 0)).symm
      rw [happly, happly]
      have h0 : (v ∘ Equiv.swap j.succ.castSucc j.succ.succ) 0 = v 0 := by
        have hne1 : (0 : Fin (k + 3)) ≠ j.succ.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne2 : (0 : Fin (k + 3)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
        simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [h0]
      have hfd_eq := heq_fn.fderivWithin_eq (𝕜 := ℝ) (heq_fn.self_of_nhdsWithin hx)
      exact congrFun (congrArg DFunLike.coe hfd_eq) (v 0)

private lemma iteratedFDerivWithin_perm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} {m k : ℕ} (hf : ContDiffOn ℝ m f s) (hs : UniqueDiffOn ℝ s)
    (hcl : s ⊆ closure (interior s))
    (hkm : k ≤ m) {x : E} (hx : x ∈ s) (σ : Equiv.Perm (Fin k)) (v : Fin k → E) :
    iteratedFDerivWithin ℝ k f s x (v ∘ σ) = iteratedFDerivWithin ℝ k f s x v := by
  cases k with
  | zero =>
    congr 1
    ext i
    exact i.elim0
  | succ k =>
    cases k with
    | zero =>
      congr 1
      ext i
      have hi : σ i = i := Fin.ext (by have := (σ i).isLt; have := i.isLt; omega)
      simp [hi]
    | succ k =>
      have hswap_gen : ∀ (a b : Fin (k + 2)) (w : Fin (k + 2) → E),
          iteratedFDerivWithin ℝ (k + 2) f s x (w ∘ Equiv.swap a b) =
            iteratedFDerivWithin ℝ (k + 2) f s x w := by
        intro a b
        have hadj : ∀ (i : Fin (k + 1)) (w : Fin (k + 2) → E),
            iteratedFDerivWithin ℝ (k + 2) f s x (w ∘ Equiv.swap i.castSucc i.succ) =
              iteratedFDerivWithin ℝ (k + 2) f s x w :=
          fun i w ↦ iteratedFDerivWithin_swap_adjacent hf hs hcl hkm hx i w
        suffices hlt : ∀ (d : ℕ) (a b : Fin (k + 2)), a.val + d = b.val →
            ∀ w : Fin (k + 2) → E,
              iteratedFDerivWithin ℝ (k + 2) f s x (w ∘ Equiv.swap a b) =
                iteratedFDerivWithin ℝ (k + 2) f s x w by
          intro w
          rcases lt_trichotomy a.val b.val with h | h | h
          · exact hlt (b.val - a.val) a b (by omega) w
          · have hab : a = b := Fin.ext h
            subst hab; simp
          · rw [Equiv.swap_comm]
            exact hlt (a.val - b.val) b a (by omega) w
        intro d
        induction d with
        | zero =>
          intro a b hab w
          have : a = b := Fin.ext (by omega)
          subst this; simp
        | succ d ihd =>
          intro a b hab w
          cases d with
          | zero =>
            have ha_lt : a.val < k + 1 := by omega
            let i : Fin (k + 1) := ⟨a.val, ha_lt⟩
            have hi1 : i.castSucc = a := Fin.ext rfl
            have hi2 : i.succ = b := Fin.ext (by simp [i]; omega)
            rw [← hi1, ← hi2]
            exact hadj i w
          | succ d =>
            have hc_lt : a.val + d + 1 < k + 2 := by omega
            let c : Fin (k + 2) := ⟨a.val + d + 1, hc_lt⟩
            have hi_lt : c.val < k + 1 := by simp [c]; omega
            let i : Fin (k + 1) := ⟨c.val, hi_lt⟩
            have hi1 : i.castSucc = c := Fin.ext rfl
            have hi2 : i.succ = b := Fin.ext (by simp [i, c]; omega)
            have hconj : Equiv.swap a b =
                (Equiv.swap c b) * (Equiv.swap a c) * (Equiv.swap c b) := by
              ext r
              have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; simp [c] at this; omega
              have hab' : a ≠ b := fun h ↦ by have := congrArg Fin.val h; omega
              have hcb : c ≠ b := fun h ↦ by have := congrArg Fin.val h; simp [c] at this; omega
              simp only [Equiv.Perm.coe_mul, Function.comp_apply]
              by_cases hr1 : r = a
              · subst hr1
                rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac hab',
                  Equiv.swap_apply_left, Equiv.swap_apply_left]
              · by_cases hr2 : r = b
                · subst hr2
                  rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
                    Equiv.swap_apply_of_ne_of_ne hac hab']
                · by_cases hr3 : r = c
                  · subst hr3
                    rw [Equiv.swap_apply_of_ne_of_ne hac.symm hcb, Equiv.swap_apply_left,
                      Equiv.swap_apply_of_ne_of_ne hab'.symm hcb.symm, Equiv.swap_apply_right]
                  · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2,
                      Equiv.swap_apply_of_ne_of_ne hr3 hr2,
                      Equiv.swap_apply_of_ne_of_ne hr1 hr3,
                      Equiv.swap_apply_of_ne_of_ne hr3 hr2]
            have hcomp : w ∘ Equiv.swap a b =
                ((w ∘ Equiv.swap c b) ∘ Equiv.swap a c) ∘ Equiv.swap c b := by
              rw [hconj]; rfl
            rw [hcomp, ← hi1, ← hi2, hadj i, hi1, ihd a c (by simp [c]; omega), ← hi1, hadj i]
      refine Equiv.Perm.swap_induction_on σ (fun w ↦ by simp) (fun τ a b _ hτ w ↦ ?_) v
      have hmul : w ∘ (Equiv.swap a b * τ) = (w ∘ Equiv.swap a b) ∘ τ := rfl
      rw [hmul, hτ, hswap_gen a b w]

private lemma iteratedDerivWithin_comp_line {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    {x₀ v : Fin N → ℝ} {s : Set (Fin N → ℝ)} (hs : UniqueDiffOn ℝ s)
    (hline : Set.MapsTo (fun t : ℝ ↦ x₀ + t • v) (Set.Icc (0 : ℝ) 1) s)
    {m : ℕ} (hg : ContDiffOn ℝ m g s) (k : ℕ) (hk : k ≤ m) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (fun u : ℝ ↦ g (x₀ + u • v)) (Set.Icc (0 : ℝ) 1) t =
        iteratedFDerivWithin ℝ k g s (x₀ + t • v) (fun _ ↦ v) := by
  induction k with
  | zero =>
    intro t _
    simp [iteratedDerivWithin_zero, iteratedFDerivWithin_zero_apply]
  | succ k ih =>
    intro t ht
    rw [iteratedDerivWithin_succ]
    have hfun :
        Set.EqOn (iteratedDerivWithin k (fun u : ℝ ↦ g (x₀ + u • v)) (Set.Icc (0 : ℝ) 1))
          (fun u ↦ iteratedFDerivWithin ℝ k g s (x₀ + u • v) (fun _ ↦ v))
          (Set.Icc (0 : ℝ) 1) := fun u hu ↦ ih (Nat.le_of_succ_le hk) u hu
    rw [derivWithin_congr hfun (hfun ht)]
    have hdiff_iter :
        DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k g s) s (x₀ + t • v) :=
      (contDiffOn_iteratedFDerivWithin_right hg hs (j := 1) (by omega)).differentiableOn
        (by simp) _ (hline ht)
    have hline_deriv : HasDerivWithinAt (fun u : ℝ ↦ x₀ + u • v) v (Set.Icc (0 : ℝ) 1) t := by
      have h1 := (hasDerivAt_id t).smul_const v
      simpa using (h1.const_add x₀).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Fin N → ℝ) ℝ (fun _ ↦ v)
    have hcomp_deriv :
        HasFDerivWithinAt (fun y ↦ iteratedFDerivWithin ℝ k g s y (fun _ ↦ v))
          (ev.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ k g s) s (x₀ + t • v)))
          s (x₀ + t • v) :=
      ev.hasFDerivAt.comp_hasFDerivWithinAt _ hdiff_iter.hasFDerivWithinAt
    have hchain :
        HasDerivWithinAt (fun u ↦ iteratedFDerivWithin ℝ k g s (x₀ + u • v) (fun _ ↦ v))
          ((ev.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ k g s) s (x₀ + t • v))) v)
          (Set.Icc (0 : ℝ) 1) t :=
      hcomp_deriv.comp_hasDerivWithinAt (f := fun u : ℝ ↦ x₀ + u • v) t hline_deriv hline
    rw [hchain.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    rw [iteratedFDerivWithin_succ_apply_left]
    rfl

private lemma iteratedFDerivWithin_apply_const_eq_sum {N : ℕ} (k : ℕ)
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Fin N → ℝ) ℝ) (v : Fin N → ℝ) :
    L (fun _ ↦ v) =
      ∑ c : Fin k → Fin N, (∏ j : Fin k, v (c j)) * L (fun j ↦ Pi.single (c j) (1 : ℝ)) := by
  have hv : v = ∑ i : Fin N, v i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hfun : (fun _ : Fin k ↦ v) = fun _ ↦ ∑ i : Fin N, v i • Pi.single i (1 : ℝ) := by
    funext _; exact hv
  rw [hfun, ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [smul_eq_mul]

private lemma card_fiber_count_mul_fact {N k : ℕ} (α : Fin N → ℕ) (hα : multiIndexSum α = k) :
    (Finset.univ.filter fun c : Fin k → Fin N ↦
      ∀ i : Fin N, (Finset.univ.filter fun j ↦ c j = i).card = α i).card * multiIndexFact α =
      k ! := by
  classical
  subst hα
  let c₀ : Fin (multiIndexSum α) → Fin N := multiIndexCoord α
  let S := Finset.univ.filter fun c : Fin (multiIndexSum α) → Fin N ↦
    ∀ i : Fin N, (Finset.univ.filter fun j ↦ c j = i).card = α i
  have hmaps : ∀ σ : Equiv.Perm (Fin (multiIndexSum α)), (c₀ ∘ σ) ∈ S := by
    intro σ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    intro i
    have hbij : (Finset.univ.filter fun j ↦ c₀ (σ j) = i).card =
        (Finset.univ.filter fun j ↦ c₀ j = i).card := by
      refine Finset.card_bij (fun j _ ↦ σ j) ?_ ?_ ?_
      · intro j hj; simpa using hj
      · intro j₁ _ j₂ _ h; exact σ.injective h
      · intro j hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
    rw [hbij]
    exact card_filter_multiIndexCoord α i
  have hfiber : ∀ c ∈ S,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (multiIndexSum α)) ↦ c₀ ∘ σ = c).card =
        multiIndexFact α := by
    intro c hc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hex_equiv : ∀ i : Fin N,
        {j : Fin (multiIndexSum α) // c j = i} ≃ {j : Fin (multiIndexSum α) // c₀ j = i} := by
      intro i
      refine Fintype.equivOfCardEq ?_
      simp only [Fintype.card_subtype, hc i]
      exact (card_filter_multiIndexCoord α i).symm
    let e_dom : Fin (multiIndexSum α) ≃ Σ i : Fin N, {j : Fin (multiIndexSum α) // c j = i} :=
      (Equiv.sigmaFiberEquiv c).symm
    let e_cod : (Σ i : Fin N, {j : Fin (multiIndexSum α) // c₀ j = i}) ≃ Fin (multiIndexSum α) :=
      Equiv.sigmaFiberEquiv c₀
    let τ : Equiv.Perm (Fin (multiIndexSum α)) :=
      (e_dom.trans (Equiv.sigmaCongrRight hex_equiv)).trans e_cod
    have hτ : c₀ ∘ τ = c := by
      funext j
      change c₀ (hex_equiv (c j) ⟨j, rfl⟩).1 = c j
      exact (hex_equiv (c j) ⟨j, rfl⟩).2
    let F := ∀ i : Fin N, Equiv.Perm {j : Fin (multiIndexSum α) // c₀ j = i}
    have hcardF : Fintype.card F = multiIndexFact α := by
      simp only [F, Fintype.card_pi, Fintype.card_perm, Fintype.card_subtype, multiIndexFact]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [card_filter_multiIndexCoord α i]
    rw [← hcardF, ← Finset.card_univ]
    refine Finset.card_bij
      (fun σ hσ i ↦
        { toFun := fun ⟨j, hj⟩ ↦ ⟨(σ * τ⁻¹) j, by
            have hσ' : c₀ ∘ σ = c := (Finset.mem_filter.mp hσ).2
            have h1 : c₀ (σ (τ⁻¹ j)) = c (τ⁻¹ j) := congrFun hσ' (τ⁻¹ j)
            have h2 : c (τ⁻¹ j) = c₀ j := by
              have := congrFun hτ (τ⁻¹ j); simpa using this.symm
            rw [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, hj]⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨(τ * σ⁻¹) j, by
            have hσ' : c₀ ∘ σ = c := (Finset.mem_filter.mp hσ).2
            have h1 : c₀ (τ (σ⁻¹ j)) = c (σ⁻¹ j) := congrFun hτ (σ⁻¹ j)
            have h2 : c (σ⁻¹ j) = c₀ j := by
              have := congrFun hσ' (σ⁻¹ j); simpa using this.symm
            rw [Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, hj]⟩
          left_inv := fun ⟨j, _⟩ ↦ by ext; simp
          right_inv := fun ⟨j, _⟩ ↦ by ext; simp })
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ h
      have hmul : σ₁ * τ⁻¹ = σ₂ * τ⁻¹ := by
        ext j
        have h' := congrArg (fun f ↦ (f (c₀ j) ⟨j, rfl⟩).1) h
        exact congrArg Fin.val (by simpa using h')
      exact mul_right_cancel hmul
    · intro f _
      let ρ : Equiv.Perm (Fin (multiIndexSum α)) :=
        ((Equiv.sigmaFiberEquiv c₀).symm.trans (Equiv.sigmaCongrRight f)).trans
          (Equiv.sigmaFiberEquiv c₀)
      have hρ : c₀ ∘ ρ = c₀ := by
        funext j
        change c₀ (f (c₀ j) ⟨j, rfl⟩).1 = c₀ j
        exact (f (c₀ j) ⟨j, rfl⟩).2
      refine ⟨ρ * τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext j
        change (c₀ ∘ ρ) (τ j) = c j
        rw [hρ]
        exact congrFun hτ j
      · funext i
        ext ⟨j, hj⟩
        simp only [mul_inv_cancel_right]
        change ((ρ j : Fin (multiIndexSum α)) : ℕ) = ((f i ⟨j, hj⟩).1 : ℕ)
        subst hj
        rfl
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin (multiIndexSum α)) ↦ c₀ ∘ σ)
    (s := Finset.univ) (t := S) (fun σ _ ↦ hmaps σ)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hpart
  exact hpart.symm

/-- Total-degree-$p$ Taylor polynomial on the normalized patch (Theorem `thm:taylor`):
$T_p(\xi) = \sum_{|\alpha| \le p} \frac{r^{|\alpha|}}{\alpha!} (\partial^\alpha g)(x_0)\xi^\alpha$.
-/
def taylorPoly {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ)
    (ξ : Fin N → ℝ) : ℝ :=
  ∑ α ∈ multiIndexSimplex N p,
    (r ^ (multiIndexSum α) / (multiIndexFact α : ℝ)) *
      partialDerivWithin α g (patch x₀ r) x₀ * multiIndexPow ξ α

private lemma iteratedFDerivWithin_const_eq_taylor_layer {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    {x₀ : Fin N → ℝ} {r : ℝ} {m k : ℕ} (hr : 0 < r) (hg : ContDiffOn ℝ m g (patch x₀ r))
    (hkm : k ≤ m) (ξ : Fin N → ℝ) :
    ((k ! : ℝ)⁻¹) *
        iteratedFDerivWithin ℝ k g (patch x₀ r) x₀ (fun _ ↦ r • ξ) =
      ∑ α ∈ multiIndexExact N k,
        (r ^ (multiIndexSum α) / (multiIndexFact α : ℝ)) *
          partialDerivWithin α g (patch x₀ r) x₀ * multiIndexPow ξ α := by
  classical
  have hx₀ : x₀ ∈ patch x₀ r := Metric.mem_closedBall_self hr.le
  rw [iteratedFDerivWithin_apply_const_eq_sum]
  let countOf : (Fin k → Fin N) → (Fin N → ℕ) :=
    fun c i ↦ (Finset.univ.filter fun j ↦ c j = i).card
  have hcount_mem : ∀ c : Fin k → Fin N, countOf c ∈ multiIndexExact N k := by
    intro c
    rw [mem_multiIndexExact_iff, multiIndexSum]
    simpa [countOf] using (Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
      (t := Finset.univ) (g := c)).trans (by simp)
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := countOf)
    (t := multiIndexExact N k) (fun c _ ↦ hcount_mem c)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_sum : multiIndexSum α = k := mem_multiIndexExact_iff.mp hα
  have hterm : ∀ c ∈ Finset.univ.filter (fun c : Fin k → Fin N ↦ countOf c = α),
      (k ! : ℝ)⁻¹ * ((∏ j : Fin k, (r • ξ) (c j)) *
        iteratedFDerivWithin ℝ k g (patch x₀ r) x₀ (fun j ↦ Pi.single (c j) (1 : ℝ))) =
      (k ! : ℝ)⁻¹ * (r ^ k * multiIndexPow ξ α * partialDerivWithin α g (patch x₀ r) x₀) := by
    intro c hc
    have hc_eq : countOf c = α := (Finset.mem_filter.mp hc).2
    have hex_equiv : ∀ i : Fin N,
        {j : Fin k // c j = i} ≃ {j : Fin (multiIndexSum α) // multiIndexCoord α j = i} := by
      intro i
      refine Fintype.equivOfCardEq ?_
      simp only [Fintype.card_subtype, card_filter_multiIndexCoord α i]
      exact congrFun hc_eq i
    let e : Fin k ≃ Fin (multiIndexSum α) :=
      ((Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight hex_equiv)).trans
        (Equiv.sigmaFiberEquiv (multiIndexCoord α))
    have he : ∀ j : Fin k, multiIndexCoord α (e j) = c j := by
      intro j
      change multiIndexCoord α (hex_equiv (c j) ⟨j, rfl⟩).1 = c j
      exact (hex_equiv (c j) ⟨j, rfl⟩).2
    have hprod : ∏ j : Fin k, (r • ξ) (c j) = r ^ k * multiIndexPow ξ α := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [← Finset.prod_fiberwise_of_maps_to (g := c) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcongr : ∏ j ∈ Finset.univ.filter (fun j ↦ c j = i), ξ (c j) =
          ∏ _j ∈ Finset.univ.filter (fun j ↦ c j = i), ξ i :=
        Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.prod_const]
      have hcard : (Finset.univ.filter fun j ↦ c j = i).card = α i := congrFun hc_eq i
      rw [hcard]
    have hderiv :
        iteratedFDerivWithin ℝ k g (patch x₀ r) x₀ (fun j ↦ Pi.single (c j) (1 : ℝ)) =
          partialDerivWithin α g (patch x₀ r) x₀ := by
      subst hα_sum
      have hfun : (fun j ↦ Pi.single (c j) (1 : ℝ)) =
          (fun j ↦ Pi.single (multiIndexCoord α j) (1 : ℝ)) ∘ e := by
        ext j
        simp [he j]
      rw [hfun]
      exact iteratedFDerivWithin_perm hg (uniqueDiffOn_patch x₀ hr)
        (patch_subset_closure_interior x₀ hr) hkm hx₀ e
        (fun j ↦ Pi.single (multiIndexCoord α j) (1 : ℝ))
    rw [hprod, hderiv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hfib_card :
      ((Finset.univ.filter fun c : Fin k → Fin N ↦ countOf c = α).card : ℝ) *
        (multiIndexFact α : ℝ) = (k ! : ℝ) := by
    have hnat := card_fiber_count_mul_fact α hα_sum
    have hfilter_eq :
        (Finset.univ.filter fun c : Fin k → Fin N ↦ countOf c = α) =
        (Finset.univ.filter fun c : Fin k → Fin N ↦
          ∀ i : Fin N, (Finset.univ.filter fun j ↦ c j = i).card = α i) := by
      ext c
      simp [countOf, funext_iff]
    rw [hfilter_eq]
    exact_mod_cast hnat
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf_ne : (multiIndexFact α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiIndexFact_pos α).ne'
  have hratio :
      ((Finset.univ.filter fun c : Fin k → Fin N ↦ countOf c = α).card : ℝ) * (k ! : ℝ)⁻¹ =
        (multiIndexFact α : ℝ)⁻¹ := by
    field_simp
    linarith [hfib_card]
  rw [hα_sum]
  calc ((Finset.univ.filter fun c : Fin k → Fin N ↦ countOf c = α).card : ℝ) *
        ((k ! : ℝ)⁻¹ * (r ^ k * multiIndexPow ξ α * partialDerivWithin α g (patch x₀ r) x₀))
      = (((Finset.univ.filter fun c : Fin k → Fin N ↦ countOf c = α).card : ℝ) * (k ! : ℝ)⁻¹) *
        (r ^ k * multiIndexPow ξ α * partialDerivWithin α g (patch x₀ r) x₀) := by ring
    _ = (multiIndexFact α : ℝ)⁻¹ *
        (r ^ k * multiIndexPow ξ α * partialDerivWithin α g (patch x₀ r) x₀) := by rw [hratio]
    _ = r ^ k / (multiIndexFact α : ℝ) * partialDerivWithin α g (patch x₀ r) x₀ *
        multiIndexPow ξ α := by ring

/-- **Theorem `thm:taylor` (Taylor truncation error)**: For $g \in C^{p+1}(\mathcal{B}(x_0, r))$
and every $\xi \in [-1, 1]^N$,
$|g(x_0 + r\xi) - T_p(\xi)| \le \frac{C_{p+1}^{(x)} r^{p+1} N^{p+1}}{(p+1)!}$. -/
theorem taylor_truncation_error {N : ℕ} {g : (Fin N → ℝ) → ℝ} {x₀ : Fin N → ℝ} {r : ℝ} {p : ℕ}
    (hr : 0 < r) (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r))
    {ξ : Fin N → ℝ} (hξ : ξ ∈ unitCube N) :
    |g (x₀ + r • ξ) - taylorPoly g x₀ r p ξ| ≤
      derivBound g x₀ r p * r ^ (p + 1) * (N : ℝ) ^ (p + 1) / ((p + 1)! : ℝ) := by
  have hg_nat : ContDiffOn ℝ ((p + 1 : ℕ) : WithTop ℕ∞) g (patch x₀ r) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hg
  let ψ : ℝ → ℝ := fun t ↦ g (x₀ + t • (r • ξ))
  have hline : Set.MapsTo (fun t : ℝ ↦ x₀ + t • (r • ξ)) (Set.Icc (0 : ℝ) 1) (patch x₀ r) := by
    intro t ht
    change x₀ + t • (r • ξ) ∈ patch x₀ r
    rw [smul_smul, mul_comm, ← smul_smul]
    refine affineMap_mem_patch hr.le ?_
    rw [mem_unitCube_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
    calc t * |ξ i| ≤ 1 * 1 :=
          mul_le_mul ht.2 (mem_unitCube_iff.mp hξ i) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hψ_cd : ContDiffOn ℝ (p + 1) ψ (Set.Icc (0 : ℝ) 1) := by
    have haff : ContDiff ℝ (p + 1) (fun t : ℝ ↦ x₀ + t • (r • ξ)) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    exact hg.comp haff.contDiffOn hline
  have hψ_p : ContDiffOn ℝ p ψ (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hψ_cd.of_le (by norm_cast; omega)
  have hψ_diff :
      DifferentiableOn ℝ (iteratedDerivWithin p ψ (Set.uIcc (0 : ℝ) 1)) (Set.uIoo (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one, Set.uIoo_of_le zero_le_one]
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hu
    have hfun : Set.EqOn (iteratedDerivWithin p ψ (Set.Icc (0 : ℝ) 1))
        (fun s ↦ iteratedFDerivWithin ℝ p g (patch x₀ r) (x₀ + s • (r • ξ)) (fun _ ↦ r • ξ))
        (Set.Icc (0 : ℝ) 1) :=
      fun s hs ↦ iteratedDerivWithin_comp_line (uniqueDiffOn_patch x₀ hr) hline hg_nat p
        (Nat.le_succ p) s hs
    have hdiff_iter :
        DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ p g (patch x₀ r)) (patch x₀ r)
          (x₀ + u • (r • ξ)) :=
      (contDiffOn_iteratedFDerivWithin_right hg_nat (uniqueDiffOn_patch x₀ hr) (j := 1)
        (by omega)).differentiableOn (by simp) _ (hline hu')
    have hline_deriv :
        HasDerivWithinAt (fun s : ℝ ↦ x₀ + s • (r • ξ)) (r • ξ) (Set.Icc (0 : ℝ) 1) u := by
      have h1 := (hasDerivAt_id u).smul_const (r • ξ)
      simpa using (h1.const_add x₀).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin p ↦ Fin N → ℝ) ℝ (fun _ ↦ r • ξ)
    have hcomp_deriv :
        HasFDerivWithinAt (fun y ↦ iteratedFDerivWithin ℝ p g (patch x₀ r) y (fun _ ↦ r • ξ))
          (ev.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ p g (patch x₀ r))
            (patch x₀ r) (x₀ + u • (r • ξ))))
          (patch x₀ r) (x₀ + u • (r • ξ)) :=
      ev.hasFDerivAt.comp_hasFDerivWithinAt _ hdiff_iter.hasFDerivWithinAt
    have hd_icc : DifferentiableWithinAt ℝ
        (fun s ↦ iteratedFDerivWithin ℝ p g (patch x₀ r) (x₀ + s • (r • ξ)) (fun _ ↦ r • ξ))
        (Set.Icc (0 : ℝ) 1) u :=
      (hcomp_deriv.comp_hasDerivWithinAt (f := fun s : ℝ ↦ x₀ + s • (r • ξ)) u hline_deriv
        hline).differentiableWithinAt
    exact (hd_icc.congr hfun (hfun hu')).mono Set.Ioo_subset_Icc_self
  obtain ⟨t, ht, hrem⟩ := taylor_mean_remainder_lagrange zero_ne_one hψ_p hψ_diff
  rw [Set.uIoo_of_le zero_le_one] at ht
  rw [Set.uIcc_of_le zero_le_one] at hrem
  have htaylor_eq : taylorWithinEval ψ p (Set.Icc (0 : ℝ) 1) 0 1 = taylorPoly g x₀ r p ξ := by
    rw [taylor_within_apply]
    simp only [sub_zero, one_pow, smul_eq_mul, mul_one]
    have hlayer : ∀ k ∈ Finset.range (p + 1),
        ((k ! : ℝ)⁻¹) * iteratedDerivWithin k ψ (Set.Icc (0 : ℝ) 1) 0 =
          ∑ α ∈ multiIndexExact N k,
            (r ^ (multiIndexSum α) / (multiIndexFact α : ℝ)) *
              partialDerivWithin α g (patch x₀ r) x₀ * multiIndexPow ξ α := by
      intro k hk
      have hk_le : k ≤ p + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
      have hderiv := iteratedDerivWithin_comp_line (uniqueDiffOn_patch x₀ hr) hline hg k hk_le 0
        ⟨le_refl 0, zero_le_one⟩
      simp only [zero_smul, add_zero] at hderiv
      rw [hderiv]
      exact iteratedFDerivWithin_const_eq_taylor_layer hr hg hk_le ξ
    rw [Finset.sum_congr rfl hlayer]
    rw [taylorPoly, ← Finset.sum_fiberwise_of_maps_to (g := multiIndexSum)
      (t := Finset.range (p + 1)) (fun α hα ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (mem_multiIndexSimplex_iff.mp hα)))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext α
    simp only [Finset.mem_filter, mem_multiIndexExact_iff, mem_multiIndexSimplex_iff]
    constructor
    · intro h
      exact ⟨h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hk), h⟩
    · exact And.right
  have hψ1 : ψ 1 = g (x₀ + r • ξ) := by simp [ψ]
  rw [← hψ1, ← htaylor_eq, hrem]
  simp only [sub_zero, one_pow, mul_one, abs_div, Nat.abs_cast]
  have hfact_pos : (0 : ℝ) < ((p + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff_of_pos_right hfact_pos]
  have hderiv_t := iteratedDerivWithin_comp_line (uniqueDiffOn_patch x₀ hr) hline hg (p + 1)
    (le_refl _) t (Set.Ioo_subset_Icc_self ht)
  rw [hderiv_t, iteratedFDerivWithin_apply_const_eq_sum]
  set z : Fin N → ℝ := x₀ + t • (r • ξ)
  have hz : z ∈ patch x₀ r := hline (Set.Ioo_subset_Icc_self ht)
  calc |∑ c : Fin (p + 1) → Fin N,
          (∏ j : Fin (p + 1), (r • ξ) (c j)) *
            iteratedFDerivWithin ℝ (p + 1) g (patch x₀ r) z
              (fun j ↦ Pi.single (c j) (1 : ℝ))|
      ≤ ∑ c : Fin (p + 1) → Fin N,
          |(∏ j : Fin (p + 1), (r • ξ) (c j)) *
            iteratedFDerivWithin ℝ (p + 1) g (patch x₀ r) z
              (fun j ↦ Pi.single (c j) (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : Fin (p + 1) → Fin N, derivBound g x₀ r p * r ^ (p + 1) := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        rw [abs_mul]
        have hmon : |∏ j : Fin (p + 1), (r • ξ) (c j)| ≤ r ^ (p + 1) := by
          rw [Finset.abs_prod]
          calc ∏ j : Fin (p + 1), |(r • ξ) (c j)|
              ≤ ∏ _j : Fin (p + 1), r := by
                gcongr with j _
                simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
                calc r * |ξ (c j)| ≤ r * 1 :=
                      mul_le_mul_of_nonneg_left (mem_unitCube_iff.mp hξ (c j)) hr.le
                  _ = r := mul_one r
            _ = r ^ (p + 1) := by simp
        let α : Fin N → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin (p + 1) ↦ c j = i).card
        have hα_sum : multiIndexSum α = p + 1 := by
          simpa [multiIndexSum, α] using (Finset.sum_card_fiberwise_eq_card_filter
            (s := Finset.univ) (t := Finset.univ) (g := c)).trans (by simp)
        have hex_equiv : ∀ i : Fin N,
            {j : Fin (p + 1) // c j = i} ≃
              {j : Fin (multiIndexSum α) // multiIndexCoord α j = i} := by
          intro i
          refine Fintype.equivOfCardEq ?_
          rw [Fintype.card_subtype, Fintype.card_subtype, card_filter_multiIndexCoord α i]
        let e : Fin (p + 1) ≃ Fin (multiIndexSum α) :=
          ((Equiv.sigmaFiberEquiv c).symm.trans (Equiv.sigmaCongrRight hex_equiv)).trans
            (Equiv.sigmaFiberEquiv (multiIndexCoord α))
        have hderiv_eq :
            iteratedFDerivWithin ℝ (p + 1) g (patch x₀ r) z
                (fun j ↦ Pi.single (c j) (1 : ℝ)) =
              partialDerivWithin α g (patch x₀ r) z := by
          have he : ∀ j, multiIndexCoord α (e j) = c j := fun j ↦ by
            change multiIndexCoord α (hex_equiv (c j) ⟨j, rfl⟩).1 = c j
            exact (hex_equiv (c j) ⟨j, rfl⟩).2
          let e' : Equiv.Perm (Fin (p + 1)) := e.trans (finCongr hα_sum)
          have hfun : (fun j ↦ Pi.single (c j) (1 : ℝ)) =
              (fun j ↦ Pi.single (multiIndexCoord α (j.cast hα_sum.symm)) (1 : ℝ)) ∘ e' := by
            ext j; simp [e', he j]
          rw [hfun, iteratedFDerivWithin_perm hg_nat (uniqueDiffOn_patch x₀ hr)
            (patch_subset_closure_interior x₀ hr) (le_refl _) hz e']
          unfold partialDerivWithin
          have hcast : ∀ (k : ℕ) (hk : multiIndexSum α = k),
              iteratedFDerivWithin ℝ k g (patch x₀ r) z
                  (fun j ↦ Pi.single (multiIndexCoord α (j.cast hk.symm)) (1 : ℝ)) =
                iteratedFDerivWithin ℝ (multiIndexSum α) g (patch x₀ r) z
                  (fun j ↦ Pi.single (multiIndexCoord α j) (1 : ℝ)) := by
            rintro _ rfl; rfl
          exact hcast (p + 1) hα_sum
        have hder_le : |iteratedFDerivWithin ℝ (p + 1) g (patch x₀ r) z
            (fun j ↦ Pi.single (c j) (1 : ℝ))| ≤ derivBound g x₀ r p := by
          rw [hderiv_eq]
          exact abs_partialDerivWithin_le_derivBound hr hg hz hα_sum
        calc |∏ j : Fin (p + 1), (r • ξ) (c j)| *
              |iteratedFDerivWithin ℝ (p + 1) g (patch x₀ r) z
                (fun j ↦ Pi.single (c j) (1 : ℝ))|
            ≤ r ^ (p + 1) * derivBound g x₀ r p :=
              mul_le_mul hmon hder_le (abs_nonneg _) (pow_nonneg hr.le _)
          _ = derivBound g x₀ r p * r ^ (p + 1) := mul_comm _ _
    _ = derivBound g x₀ r p * r ^ (p + 1) * (N : ℝ) ^ (p + 1) := by
        simp [Finset.sum_const, Fintype.card_fin]
        ring

/-! ### Factorial Feature Map and Embedded Taylor Tensor (`def:features`, `def:Astar`) -/

/-- Box multi-index type $\{0, 1, \ldots, p\}^N$. -/
abbrev BoxIndex (N p : ℕ) := Fin N → Fin (p + 1)

/-- Order-$N$ real tensor indexed by the box $\{0, 1, \ldots, p\}^N$. -/
abbrev BoxTensor (N p : ℕ) := BoxIndex N p → ℝ

/-- Frobenius inner product $\langle A, B \rangle = \sum_{\alpha \in \{0,\ldots,p\}^N}
A[\alpha] B[\alpha]$ on box tensors. -/
def frobInner {N p : ℕ} (A B : BoxTensor N p) : ℝ :=
  ∑ α : BoxIndex N p, A α * B α

/-- Frobenius norm $\|A\|_F = \sqrt{\sum_{\alpha \in \{0,\ldots,p\}^N} A[\alpha]^2}$
on box tensors. -/
def frobNorm {N p : ℕ} (A : BoxTensor N p) : ℝ :=
  Real.sqrt (∑ α : BoxIndex N p, (A α) ^ 2)

lemma frobInner_eq_sum {N p : ℕ} (A B : BoxTensor N p) :
    frobInner A B = ∑ α : BoxIndex N p, A α * B α := by
  unfold frobInner; rfl

lemma frobInner_sub_left {N p : ℕ} (A B C : BoxTensor N p) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma frobNorm_zero {N p : ℕ} : frobNorm (0 : BoxTensor N p) = 0 := by
  simp [frobNorm]

lemma frobNorm_nonneg {N p : ℕ} (A : BoxTensor N p) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {N p : ℕ} (A : BoxTensor N p) :
    (frobNorm A) ^ 2 = ∑ α : BoxIndex N p, (A α) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma abs_frobInner_le {N p : ℕ} (A B : BoxTensor N p) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BoxIndex N p)) A B
  have hsq : (frobInner A B) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [mul_pow, frobNorm_sq, frobNorm_sq]
    exact hcs
  have hnn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [sq_abs (frobInner A B), sq_nonneg (|frobInner A B| - frobNorm A * frobNorm B)]

/-- Factorial feature vector $v(\xi_i)_k = \xi_i^k / k!$ for $k = 0, \dots, p$
(Definition `def:features`). -/
def factorialFeature (p : ℕ) (t : ℝ) : Fin (p + 1) → ℝ :=
  fun k ↦ t ^ (k : ℕ) / ((k : ℕ)! : ℝ)

/-- Tensor-product feature map
$\Phi(\xi)[\alpha] = \prod_{i=1}^N \frac{\xi_i^{\alpha_i}}{\alpha_i!}$
(Definition `def:features`). -/
def featureMap {N : ℕ} (p : ℕ) (ξ : Fin N → ℝ) : BoxTensor N p :=
  fun α ↦ ∏ i : Fin N, factorialFeature p (ξ i) (α i)

lemma continuous_featureMap {N : ℕ} (p : ℕ) : Continuous (featureMap (N := N) p) := by
  refine continuous_pi fun α ↦ ?_
  change Continuous fun ξ : Fin N → ℝ ↦ ∏ i : Fin N, (ξ i) ^ (α i : ℕ) / ((α i : ℕ)! : ℝ)
  fun_prop

/-- Convert a box index $\alpha \in \{0, \dots, p\}^N$ to a natural-valued multi-index. -/
def boxToNat {N p : ℕ} (α : BoxIndex N p) : Fin N → ℕ :=
  fun i ↦ (α i : ℕ)

/-- Embedded Taylor coefficient tensor $A^\star \in \mathbb{R}^{(p+1)^N}$ (Definition `def:Astar`):
$A^\star[\alpha] = r^{|\alpha|} (\partial^\alpha g)(x_0)$ if $|\alpha| \le p$, and $0$ otherwise. -/
def taylorCoeffTensor {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) :
    BoxTensor N p :=
  fun α ↦
    if multiIndexSum (boxToNat α) ≤ p then
      r ^ (multiIndexSum (boxToNat α)) * partialDerivWithin (boxToNat α) g (patch x₀ r) x₀
    else
      0

/-- **Lemma `lem:taylor_ip` (Taylor polynomial as inner product)**:
$T_p(\xi) = \langle A^\star, \Phi(\xi) \rangle$ for all $\xi \in \mathbb{R}^N$. -/
theorem taylorPoly_eq_frobInner {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ)
    (ξ : Fin N → ℝ) :
    taylorPoly g x₀ r p ξ = frobInner (taylorCoeffTensor g x₀ r p) (featureMap p ξ) := by
  classical
  unfold frobInner taylorCoeffTensor featureMap factorialFeature
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  unfold taylorPoly
  refine Finset.sum_bij
    (fun α hα i ↦ ⟨α i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans (mem_multiIndexSimplex_iff.mp hα))⟩) ?_ ?_ ?_ ?_
  · intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_multiIndexSimplex_iff.mp hα
  · intro α₁ _ α₂ _ h
    ext i
    exact congrArg Fin.val (congrFun h i)
  · intro β hβ
    refine ⟨boxToNat β, mem_multiIndexSimplex_iff.mpr (Finset.mem_filter.mp hβ).2, ?_⟩
    ext i
    rfl
  · intro α hα
    have hbox : boxToNat (fun i : Fin N ↦ (⟨α i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (mem_multiIndexSimplex_iff.mp hα))⟩ : Fin (p + 1))) = α := rfl
    rw [hbox]
    simp only [multiIndexPow, multiIndexFact, Nat.cast_prod, Finset.prod_div_distrib]
    ring

/-! ### Modified Bessel Constant and Feature Norm Bound (`lem:bessel`) -/

/-- Modified Bessel function value $I_0(2) = \sum_{k=0}^\infty \frac{1}{(k!)^2}$
(Lemma `lem:bessel`). -/
def modifiedBesselI0Two : ℝ :=
  ∑' k : ℕ, (1 : ℝ) / ((k ! : ℝ) ^ 2)

/-- Feature-norm constant $K = \sqrt{I_0(2)}$ (Lemma `lem:bessel`). -/
def featureNormConst : ℝ :=
  Real.sqrt modifiedBesselI0Two

lemma summable_inv_factorial_sq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k ! : ℝ) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (Real.summable_pow_div_factorial 1)
  simp only [one_pow]
  gcongr
  have h1 : (1 : ℝ) ≤ (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  nlinarith

lemma modifiedBesselI0Two_pos : 0 < modifiedBesselI0Two := by
  have h0 : (1 : ℝ) / ((0 ! : ℝ) ^ 2) ≤ modifiedBesselI0Two :=
    summable_inv_factorial_sq.le_tsum 0 (fun k _ ↦ by positivity)
  norm_num at h0
  linarith

lemma featureNormConst_pos : 0 < featureNormConst :=
  Real.sqrt_pos.mpr modifiedBesselI0Two_pos

lemma featureNormConst_sq : featureNormConst ^ 2 = modifiedBesselI0Two :=
  Real.sq_sqrt modifiedBesselI0Two_pos.le

/-- **Lemma `lem:bessel` (Bessel feature norm bound)**:
For all $\xi \in [-1, 1]^N$, $\|\Phi(\xi)\|_F \le K^N$ where $K = \sqrt{I_0(2)}$. -/
theorem frobNorm_featureMap_le {N : ℕ} (p : ℕ) {ξ : Fin N → ℝ} (hξ : ξ ∈ unitCube N) :
    frobNorm (featureMap p ξ) ≤ featureNormConst ^ N := by
  have hsq : (frobNorm (featureMap p ξ)) ^ 2 ≤ (featureNormConst ^ N) ^ 2 := by
    rw [frobNorm_sq]
    have hfact : ∑ α : BoxIndex N p, (featureMap p ξ α) ^ 2 =
        ∏ i : Fin N, ∑ k : Fin (p + 1), (factorialFeature p (ξ i) k) ^ 2 := by
      simp only [featureMap]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.prod_pow]
    rw [hfact, ← pow_mul, mul_comm N 2, pow_mul, featureNormConst_sq]
    calc ∏ i : Fin N, ∑ k : Fin (p + 1), (factorialFeature p (ξ i) k) ^ 2
        ≤ ∏ _i : Fin N, modifiedBesselI0Two := by
          gcongr with i _
          have hcoord : |ξ i| ≤ 1 := mem_unitCube_iff.mp hξ i
          have hterm : ∑ k : Fin (p + 1), (factorialFeature p (ξ i) k) ^ 2 ≤
              ∑ k ∈ Finset.range (p + 1), (1 : ℝ) / ((k ! : ℝ) ^ 2) := by
            simp only [factorialFeature]
            rw [Fin.sum_univ_eq_sum_range (fun k ↦ (ξ i ^ k / (k ! : ℝ)) ^ 2)]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [div_pow]
            gcongr
            have hpow : |ξ i ^ k| ≤ 1 := by
              rw [abs_pow]
              exact pow_le_one₀ (abs_nonneg _) hcoord
            nlinarith [sq_abs (ξ i ^ k), abs_nonneg (ξ i ^ k)]
          exact hterm.trans (summable_inv_factorial_sq.sum_le_tsum (Finset.range (p + 1))
            (fun k _ ↦ by positivity))
      _ = modifiedBesselI0Two ^ N := by simp
  have hnn : 0 ≤ featureNormConst ^ N := pow_nonneg featureNormConst_pos.le N
  nlinarith [frobNorm_nonneg (featureMap p ξ),
    sq_nonneg (frobNorm (featureMap p ξ) - featureNormConst ^ N)]

/-! ### Radius-Dependent Coefficient Norm Bound (`lem:lambda_star`) -/

/-- Radius-dependent Frobenius norm budget (Lemma `lem:lambda_star`):
$\Lambda^\star(r) = C_{\le p}^{(x)} \left(\sum_{m=0}^p \binom{N + m - 1}{m} r^{2m}\right)^{1/2}$. -/
def lambdaStar {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) : ℝ :=
  derivBoundLe g x₀ r p *
    Real.sqrt (∑ m ∈ Finset.range (p + 1), ((N + m - 1).choose m : ℝ) * r ^ (2 * m))

lemma lambdaStar_nonneg {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) :
    0 ≤ lambdaStar g x₀ r p :=
  mul_nonneg (derivBoundLe_nonneg g x₀ r p) (Real.sqrt_nonneg _)

lemma card_multiIndexExact (N m : ℕ) :
    (multiIndexExact N m).card = (N + m - 1).choose m := by
  classical
  have hcard_sym : Fintype.card (Sym (Fin N) m) = (N + m - 1).choose m := by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [← hcard_sym, ← Finset.card_univ]
  refine Finset.card_bij
    (fun α hα ↦ ⟨Multiset.ofList (multiIndexList α), by
      rw [Multiset.coe_card, multiIndexList_length, mem_multiIndexExact_iff.mp hα]⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro α₁ _ α₂ _ h
    have hm : Multiset.ofList (multiIndexList α₁) = Multiset.ofList (multiIndexList α₂) :=
      congrArg Subtype.val h
    ext i
    have hc := congrArg (Multiset.count i) hm
    simpa [Multiset.coe_count, multiIndexList_count] using hc
  · intro s _
    let α : Fin N → ℕ := fun i ↦ s.1.count i
    have hα_sum : multiIndexSum α = m := by
      have hsub : ∑ i ∈ s.1.toFinset, s.1.count i = ∑ i : Fin N, s.1.count i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        exact Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hi)
      rw [multiIndexSum, ← hsub, Multiset.toFinset_sum_count_eq, s.2]
    refine ⟨α, mem_multiIndexExact_iff.mpr hα_sum, ?_⟩
    apply Subtype.ext
    ext i
    simp [Multiset.coe_count, multiIndexList_count, α]

/-- **Lemma `lem:lambda_star` ($r$-dependent upper bound on $\|A^\star\|_F$)**:
For $g \in C^{p+1}(\mathcal{B}(x_0, r))$,
$\|A^\star\|_F \le \Lambda^\star(r)$. -/
theorem frobNorm_taylorCoeffTensor_le {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    {x₀ : Fin N → ℝ} {r : ℝ} {p : ℕ} (hr : 0 < r)
    (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r)) :
    frobNorm (taylorCoeffTensor g x₀ r p) ≤ lambdaStar g x₀ r p := by
  classical
  have hx₀ : x₀ ∈ patch x₀ r := Metric.mem_closedBall_self hr.le
  have hsum_nn :
      0 ≤ ∑ m ∈ Finset.range (p + 1), ((N + m - 1).choose m : ℝ) * r ^ (2 * m) :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _)
  have hsq : (frobNorm (taylorCoeffTensor g x₀ r p)) ^ 2 ≤ (lambdaStar g x₀ r p) ^ 2 := by
    rw [frobNorm_sq, lambdaStar, mul_pow, Real.sq_sqrt hsum_nn]
    unfold taylorCoeffTensor
    have hsimp :
        ∑ α : BoxIndex N p,
            (if multiIndexSum (boxToNat α) ≤ p then
              r ^ multiIndexSum (boxToNat α) * partialDerivWithin (boxToNat α) g (patch x₀ r) x₀
            else 0) ^ 2 =
          ∑ α ∈ multiIndexSimplex N p,
            (r ^ multiIndexSum α * partialDerivWithin α g (patch x₀ r) x₀) ^ 2 := by
      have hite : ∀ α : BoxIndex N p,
          (if multiIndexSum (boxToNat α) ≤ p then
            r ^ multiIndexSum (boxToNat α) * partialDerivWithin (boxToNat α) g (patch x₀ r) x₀
          else 0) ^ 2 =
          if multiIndexSum (boxToNat α) ≤ p then
            (r ^ multiIndexSum (boxToNat α) * partialDerivWithin (boxToNat α) g (patch x₀ r) x₀) ^ 2
          else 0 := fun α ↦ by split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun α _ ↦ boxToNat α) ?_ ?_ ?_ ?_
      · intro α hα
        exact mem_multiIndexSimplex_iff.mpr (Finset.mem_filter.mp hα).2
      · intro α₁ _ α₂ _ h
        ext i; exact congrFun h i
      · intro β hβ
        have hβ' : multiIndexSum β ≤ p := mem_multiIndexSimplex_iff.mp hβ
        refine ⟨fun i ↦ ⟨β i, Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hβ')⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hβ'
        · ext i; rfl
      · intro _ _; rfl
    rw [hsimp, ← Finset.sum_fiberwise_of_maps_to (g := multiIndexSum)
      (t := Finset.range (p + 1)) (fun α hα ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (mem_multiIndexSimplex_iff.mp hα))), Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hfilt :
        (multiIndexSimplex N p).filter (fun α ↦ multiIndexSum α = m) = multiIndexExact N m := by
      ext α
      simp only [Finset.mem_filter, mem_multiIndexSimplex_iff, mem_multiIndexExact_iff]
      exact ⟨And.right, fun h ↦ ⟨h ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hm), h⟩⟩
    rw [hfilt]
    calc ∑ α ∈ multiIndexExact N m,
            (r ^ multiIndexSum α * partialDerivWithin α g (patch x₀ r) x₀) ^ 2
        ≤ ∑ _α ∈ multiIndexExact N m, (derivBoundLe g x₀ r p) ^ 2 * r ^ (2 * m) := by
          refine Finset.sum_le_sum fun α hα ↦ ?_
          have hαm : multiIndexSum α = m := mem_multiIndexExact_iff.mp hα
          have hαp : multiIndexSum α ≤ p := hαm ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hm)
          have hder := abs_partialDerivWithin_le_derivBoundLe hr hg hx₀ hαp
          have hsq_der : (partialDerivWithin α g (patch x₀ r) x₀) ^ 2 ≤
              (derivBoundLe g x₀ r p) ^ 2 := by
            nlinarith [sq_abs (partialDerivWithin α g (patch x₀ r) x₀),
              abs_nonneg (partialDerivWithin α g (patch x₀ r) x₀),
              derivBoundLe_nonneg g x₀ r p]
          rw [hαm, mul_pow, ← pow_mul, mul_comm m 2]
          calc r ^ (2 * m) * partialDerivWithin α g (patch x₀ r) x₀ ^ 2
              ≤ r ^ (2 * m) * derivBoundLe g x₀ r p ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_der (pow_nonneg hr.le _)
            _ = derivBoundLe g x₀ r p ^ 2 * r ^ (2 * m) := mul_comm _ _
      _ = derivBoundLe g x₀ r p ^ 2 * (((N + m - 1).choose m : ℝ) * r ^ (2 * m)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_multiIndexExact N m]
          ring
  nlinarith [frobNorm_nonneg (taylorCoeffTensor g x₀ r p), lambdaStar_nonneg g x₀ r p,
    sq_nonneg (frobNorm (taylorCoeffTensor g x₀ r p) - lambdaStar g x₀ r p)]

/-! ### Chain Rule Scaling (`lem:scale_derivs` and `def:Astar` equivalence) -/

private lemma iteratedFDerivWithin_normalizedTarget {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    {x₀ : Fin N → ℝ} {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hg : ContDiffOn ℝ m g (patch x₀ r)) (k : ℕ) (hk : k ≤ m)
    {ξ : Fin N → ℝ} (hξ : ξ ∈ unitCube N) (v : Fin k → Fin N → ℝ) :
    iteratedFDerivWithin ℝ k (normalizedTarget g x₀ r) (unitCube N) ξ v =
      r ^ k * iteratedFDerivWithin ℝ k g (patch x₀ r) (x₀ + r • ξ) v := by
  let L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := r • ContinuousLinearMap.id ℝ (Fin N → ℝ)
  have hmaps : Set.MapsTo (fun η : Fin N → ℝ ↦ x₀ + L η) (unitCube N) (patch x₀ r) :=
    fun η hη ↦ affineMap_mem_patch hr.le hη
  have haff_fderiv : ∀ η, HasFDerivAt (fun η : Fin N → ℝ ↦ x₀ + L η) L η :=
    fun η ↦ L.hasFDerivAt.const_add x₀
  induction k generalizing ξ with
  | zero =>
    simp [iteratedFDerivWithin_zero_apply, normalizedTarget]
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hk
    have hfun : Set.EqOn
        (fun η ↦ iteratedFDerivWithin ℝ k (normalizedTarget g x₀ r) (unitCube N) η (Fin.tail v))
        (fun η ↦ r ^ k * iteratedFDerivWithin ℝ k g (patch x₀ r) (x₀ + L η) (Fin.tail v))
        (unitCube N) := fun η hη ↦ ih hk_le hη (Fin.tail v)
    have hdiff_lhs : DifferentiableWithinAt ℝ
        (iteratedFDerivWithin ℝ k (normalizedTarget g x₀ r) (unitCube N)) (unitCube N) ξ := by
      have haff_cd : ContDiffOn ℝ m (fun η : Fin N → ℝ ↦ x₀ + L η) (unitCube N) :=
        (contDiff_const.add L.contDiff).contDiffOn
      have hcd_norm : ContDiffOn ℝ m (normalizedTarget g x₀ r) (unitCube N) :=
        hg.comp haff_cd hmaps
      exact (contDiffOn_iteratedFDerivWithin_right hcd_norm (uniqueDiffOn_unitCube N) (j := 1)
        (by omega)).differentiableOn (by simp) ξ hξ
    have hdiff_rhs : DifferentiableWithinAt ℝ
        (iteratedFDerivWithin ℝ k g (patch x₀ r)) (patch x₀ r) (x₀ + L ξ) :=
      (contDiffOn_iteratedFDerivWithin_right hg (uniqueDiffOn_patch x₀ hr) (j := 1)
        (by omega)).differentiableOn (by simp) _ (hmaps hξ)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ Fin N → ℝ) ℝ (Fin.tail v)
    have hderiv_lhs :
        fderivWithin ℝ
            (fun η ↦ iteratedFDerivWithin ℝ k (normalizedTarget g x₀ r) (unitCube N) η
              (Fin.tail v))
            (unitCube N) ξ (v 0) =
          iteratedFDerivWithin ℝ (k + 1) (normalizedTarget g x₀ r) (unitCube N) ξ v := by
      rw [iteratedFDerivWithin_succ_apply_left]
      have hcomp := (ev.hasFDerivAt.comp_hasFDerivWithinAt ξ
        hdiff_lhs.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_unitCube N ξ hξ)
      exact congrFun (congrArg DFunLike.coe hcomp) (v 0)
    have hderiv_rhs :
        HasFDerivWithinAt
          (fun η ↦ r ^ k * iteratedFDerivWithin ℝ k g (patch x₀ r) (x₀ + L η) (Fin.tail v))
          ((r ^ k • (ev.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (patch x₀ r))
            (patch x₀ r) (x₀ + L ξ)))).comp L)
          (unitCube N) ξ := by
      have h1 : HasFDerivWithinAt
          (fun y ↦ iteratedFDerivWithin ℝ k g (patch x₀ r) y (Fin.tail v))
          (ev.comp (fderivWithin ℝ (iteratedFDerivWithin ℝ k g (patch x₀ r))
            (patch x₀ r) (x₀ + L ξ)))
          (patch x₀ r) (x₀ + L ξ) :=
        ev.hasFDerivAt.comp_hasFDerivWithinAt _ hdiff_rhs.hasFDerivWithinAt
      have h2 := h1.comp ξ (haff_fderiv ξ).hasFDerivWithinAt hmaps
      exact h2.const_smul (r ^ k)
    rw [← hderiv_lhs, fderivWithin_congr hfun (hfun hξ),
      hderiv_rhs.fderivWithin (uniqueDiffOn_unitCube N ξ hξ)]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, L, ContinuousLinearMap.id_apply, map_smul, ev,
      ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDerivWithin_succ_apply_left, pow_succ]
    ring

/-- Chain-rule identity for normalized multi-index partial derivatives (Definition `def:Astar` and
Lemma `lem:scale_derivs`):
$\partial_\xi^\alpha f(\xi) = r^{|\alpha|} (\partial_x^\alpha g)(x_0 + r \xi)$. -/
theorem partialDerivWithin_normalizedTarget {N : ℕ} {g : (Fin N → ℝ) → ℝ} {x₀ : Fin N → ℝ}
    {r : ℝ} (hr : 0 < r) {m : ℕ} (hg : ContDiffOn ℝ m g (patch x₀ r))
    {α : Fin N → ℕ} (hα : multiIndexSum α ≤ m) {ξ : Fin N → ℝ} (hξ : ξ ∈ unitCube N) :
    partialDerivWithin α (normalizedTarget g x₀ r) (unitCube N) ξ =
      r ^ (multiIndexSum α) * partialDerivWithin α g (patch x₀ r) (x₀ + r • ξ) :=
  iteratedFDerivWithin_normalizedTarget hr hg (multiIndexSum α) hα hξ
    (fun j ↦ Pi.single (multiIndexCoord α j) (1 : ℝ))

/-- Equivalence of `taylorCoeffTensor` with normalized derivatives at $0$ (Definition `def:Astar`):
$A^\star[\alpha] = \partial_\xi^\alpha f(0)$ for $|\alpha| \le p$, and $0$ otherwise. -/
theorem taylorCoeffTensor_eq_normalized {N : ℕ} {g : (Fin N → ℝ) → ℝ} {x₀ : Fin N → ℝ}
    {r : ℝ} {p : ℕ} (hr : 0 < r) (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r))
    (α : BoxIndex N p) :
    taylorCoeffTensor g x₀ r p α =
      if multiIndexSum (boxToNat α) ≤ p then
        partialDerivWithin (boxToNat α) (normalizedTarget g x₀ r) (unitCube N) 0
      else 0 := by
  unfold taylorCoeffTensor
  split_ifs with h
  · have h0 : (0 : Fin N → ℝ) ∈ unitCube N := Metric.mem_closedBall_self zero_le_one
    have hchain := partialDerivWithin_normalizedTarget hr hg (Nat.le_succ_of_le h) h0
    simp only [smul_zero, add_zero] at hchain
    exact hchain.symm
  · rfl

/-- **Lemma `lem:scale_derivs` (Relation between $x$- and $\xi$-derivative bounds)**:
$C_{p+1}^{(\xi)} \le r^{p+1} C_{p+1}^{(x)}$. -/
theorem normalizedDerivBound_le {N : ℕ} {g : (Fin N → ℝ) → ℝ} {x₀ : Fin N → ℝ} {r : ℝ} {p : ℕ}
    (hr : 0 < r) (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r)) :
    normalizedDerivBound g x₀ r p ≤ r ^ (p + 1) * derivBound g x₀ r p := by
  unfold normalizedDerivBound derivBound
  by_cases hne :
      {t : ℝ | ∃ ξ ∈ patch (0 : Fin N → ℝ) 1, ∃ α ∈ multiIndexExact N (p + 1),
        t = |partialDerivWithin α (normalizedTarget g x₀ r) (patch (0 : Fin N → ℝ) 1) ξ|}.Nonempty
  · refine csSup_le hne ?_
    rintro t ⟨ξ, hξ, α, hα, rfl⟩
    have hα_eq : multiIndexSum α = p + 1 := mem_multiIndexExact_iff.mp hα
    have hξ' : ξ ∈ unitCube N := hξ
    have hchain := partialDerivWithin_normalizedTarget hr hg hα_eq.le hξ'
    change |partialDerivWithin α (normalizedTarget g x₀ r) (unitCube N) ξ| ≤ _
    rw [hchain, hα_eq, abs_mul, abs_of_pos (pow_pos hr _)]
    exact mul_le_mul_of_nonneg_left
      (abs_partialDerivWithin_le_derivBound hr hg (affineMap_mem_patch hr.le hξ') hα_eq)
      (pow_nonneg hr.le _)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact mul_nonneg (pow_nonneg hr.le _) (derivBound_nonneg g x₀ r p)

end Papers.arxiv_2604_25631
