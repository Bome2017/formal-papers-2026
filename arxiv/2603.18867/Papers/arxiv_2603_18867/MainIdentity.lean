module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael S. Floater, "A divided difference
   identity for a class of multiple integrals", arXiv:2603.18867,
   https://arxiv.org/abs/2603.18867. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2603_18867.RectangleCalculus
public import Papers.arxiv_2603_18867.VandermondeDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Divided Difference Identity for Vandermonde Multiple Integrals

Formalization of Sections 1, 2, 4 (Lemma 7), and 6 of Michael S. Floater, *A divided difference
identity for a class of multiple integrals* (`arXiv:2603.18867v1`), establishing the Vandermonde
product-sum chain rule, the divided-difference identity over sequential rectangles, the
Vandermonde multiple integral corollary, the matrix inversion between `x` and `y` nodes, the
divided-difference integral representation, worked `n = 1, 2` examples, and an explicit
non-vacuity witness on `n = 2`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_18867.diffOpEWithin_vandermondeProd_eq_zero`,
  `Papers.arxiv_2603_18867.vandermondeProd_mul_iteratedDerivWithin_sumCoord`,
  `Papers.arxiv_2603_18867.vandermondeProd_mul_iteratedDeriv_sumCoord_of_isOpen`: the
  Vandermonde chain rule annihilating all positive-order elementary mixed partials of `V`.
* `Papers.arxiv_2603_18867.yNodes`, `Papers.arxiv_2603_18867.yNodes_eq_sum_sub`,
  `Papers.arxiv_2603_18867.strictMono_yNodes`, `Papers.arxiv_2603_18867.image_sumCoord_seqRect`,
  `Papers.arxiv_2603_18867.vandermondeProd_yNodes_eq`: dual divided-difference nodes `y_i`,
  their ordering, the image identity `sumCoord '' seqRect x = [y_0, y_n]`, and `V(y) = V(x)`.
* `Papers.arxiv_2603_18867.mixMatrix`, `Papers.arxiv_2603_18867.mixMatrixInv`,
  `Papers.arxiv_2603_18867.mixMatrix_mul_mixMatrixInv`,
  `Papers.arxiv_2603_18867.mixMatrixInv_mul_mixMatrix`, `Papers.arxiv_2603_18867.xNodesOfY`:
  explicit linear transformation `y = M x` and its inverse `x = M⁻¹ y`.
* `Papers.arxiv_2603_18867.hasZeroProperty_vandermondeProd_mul_comp_sumCoord`,
  `Papers.arxiv_2603_18867.neg_one_pow_mul_vandermondeProd_seqVertex`: the adjacent-diagonal
  zero property for `V(t) f(s(t))` and vertex Vandermonde cofactor identity.
* `Papers.arxiv_2603_18867.rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord`,
  `Papers.arxiv_2603_18867.setIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord`,
  `Papers.arxiv_2603_18867.rectIntegral_vandermondeProd`,
  `Papers.arxiv_2603_18867.setIntegral_vandermondeProd`,
  `Papers.arxiv_2603_18867.dividedDiff_eq_inv_vandermondeProd_mul_rectIntegral`: the main
  divided-difference integral identity, Vandermonde integral corollary, and divided-difference
  inversion formula.
* `Papers.arxiv_2603_18867.rectIntegral_ddid_n_one`,
  `Papers.arxiv_2603_18867.rectIntegral_ddid_n_two`,
  `Papers.arxiv_2603_18867.rectIntegral_vandermondeProd_n_two`,
  `Papers.arxiv_2603_18867.dividedDiff_n_two_eq_integral`,
  `Papers.arxiv_2603_18867.ddid_nonvacuity_witness_n_two`,
  `Papers.arxiv_2603_18867.dividedDiff_nonvacuity_witness_n_two`: worked `n = 1, 2` examples and
  intended-domain non-vacuity witnesses.

## Source correspondence

* `ddvand.tex`:
  - Section 1 (Eqs. (1)–(7), Theorem 1, Corollary 1, and `n = 1, 2` examples).
  - Section 2 (`M`, `M⁻¹`, Eq. (8), `V(x) = V(y)`, divided-difference integral formula,
    and `n = 2` example).
  - Section 4 (Lemma 7).
  - Section 6 (Eq. (24) and proof of Theorem 1).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_18867

open Filter Finset MeasureTheory Set Topology
open scoped ContDiff Interval Matrix

/-! ### 1. Vandermonde chain rule (Section 4, Lemma 7) -/

section VandermondeChainRule

private lemma partialDerivWithin_univ_eq_partialDeriv {n : ℕ} (i : Fin n)
    (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    partialDerivWithin Set.univ i φ t = partialDeriv i φ t := by
  rw [partialDerivWithin_apply, fderivWithin_univ, partialDeriv_apply]

private lemma partialDerivListWithin_univ_eq_mixedPartialList {n : ℕ} (is : List (Fin n))
    (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    partialDerivListWithin Set.univ is φ t = mixedPartialList is φ t := by
  induction is generalizing t with
  | nil => simp
  | cons i is ih =>
    have hfun : partialDerivListWithin Set.univ is φ = mixedPartialList is φ := funext ih
    rw [partialDerivListWithin_cons, mixedPartialList_cons, hfun,
      partialDerivWithin_univ_eq_partialDeriv]

private lemma diffOpEWithin_univ_eq_diffOpE {n k : ℕ} (φ : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) :
    diffOpEWithin Set.univ k φ t = diffOpE k φ t := by
  rw [diffOpEWithin_def, diffOpE_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [subsetPartialWithin_def, partialDerivListWithin_univ_eq_mixedPartialList]

/-- Within any `UniqueDiffOn` domain `Ω ⊆ ℝⁿ`, the elementary symmetric mixed-derivative
operator `diffOpEWithin Ω k` annihilates `Lagrange.vandermondeProd` for `1 ≤ k ≤ n`. -/
theorem diffOpEWithin_vandermondeProd_eq_zero {n k : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) (hk1 : 1 ≤ k) (hkn : k ≤ n) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    diffOpEWithin Ω k (Lagrange.vandermondeProd (R := ℝ) (m := n)) t = 0 := by
  rw [diffOpEWithin_eq_univ hΩ (contDiff_vandermondeProd _) (by exact_mod_cast le_top) ht,
    diffOpEWithin_univ_eq_diffOpE, diffOpE_vandermondeProd_eq_zero hk1 hkn t]

/-- Vandermonde product-and-sum chain rule on `Ω`:
`V(t) f^{(n)}(s(t)) = ∂ⁿ/(∂t₀⋯∂t_{n-1}) (V(t) f(s(t)))`. -/
theorem vandermondeProd_mul_iteratedDerivWithin_sumCoord {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : UniqueDiffOn ℝ Ω) (hΩ_int : Ω ⊆ closure (interior Ω))
    {J : Set ℝ} (hJ_uniq : UniqueDiffOn ℝ J) (hJ : ∀ t ∈ Ω, sumCoord t ∈ J)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f J) {t : Fin n → ℝ} (ht : t ∈ Ω) :
    Lagrange.vandermondeProd t * iteratedDerivWithin n f J (sumCoord t) =
      partialDerivListWithin Ω (List.finRange n)
        (fun u ↦ Lagrange.vandermondeProd u * f (sumCoord u)) t := by
  have hE := diffOpEWithin_mul_comp_sumCoord hΩ hΩ_int hJ_uniq hJ
    (contDiff_vandermondeProd n).contDiffOn hf ht
  rw [diffOpEWithin_self] at hE
  rw [hE, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range n,
      diffOpEWithin Ω (k + 1) (Lagrange.vandermondeProd (R := ℝ) (m := n)) t *
        iteratedDerivWithin (n - (k + 1)) f J (sumCoord t) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [diffOpEWithin_vandermondeProd_eq_zero hΩ (Nat.succ_le_succ (Nat.zero_le k)) hk_lt ht,
      zero_mul]
  rw [hrest, zero_add, Nat.sub_zero, diffOpEWithin_zero]

/-- For `1 ≤ n`, the image of an open set `Ω ⊆ ℝⁿ` under `sumCoord` is open in `ℝ`. -/
theorem isOpen_image_sumCoord {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) :
    IsOpen (sumCoord '' Ω) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨t, ht, rfl⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let g : ℝ → Fin n → ℝ := fun v ↦ Function.update t i₀ (t i₀ + (v - sumCoord t))
  have hg_cont : Continuous g := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      simp only [g, Function.update_self]
      exact continuous_const.add (continuous_id.sub continuous_const)
    · simp only [g, Function.update_of_ne hi]
      exact continuous_const
  have hg_at : g (sumCoord t) = t := by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [g]
    · simp [g, Function.update_of_ne hi]
  have hg_mem : g ⁻¹' Ω ∈ 𝓝 (sumCoord t) :=
    hg_cont.continuousAt.preimage_mem_nhds (by rw [hg_at]; exact hΩ.mem_nhds ht)
  refine Filter.mem_of_superset hg_mem fun v hv ↦ ⟨g v, hv, ?_⟩
  rw [sumCoord_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hsum : ∑ i ∈ Finset.univ.erase i₀, g v i = ∑ i ∈ Finset.univ.erase i₀, t i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ t
  rw [hsum]
  dsimp only [g]
  rw [Function.update_self, add_assoc, add_comm (v - sumCoord t), ← add_assoc,
    Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← sumCoord_apply, add_sub_cancel]

/-- Open-domain formulation of the product-and-sum chain rule for `E_n(ψ · (f ∘ s))` with
`f ∈ Cⁿ(s(Ω))` when `1 ≤ n`. -/
theorem diffOpEWithin_mul_comp_sumCoord_of_isOpen {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) {ψ : (Fin n → ℝ) → ℝ} {f : ℝ → ℝ}
    (hψ : ContDiffOn ℝ n ψ Ω) (hf : ContDiffOn ℝ n f (sumCoord '' Ω))
    {t : Fin n → ℝ} (ht : t ∈ Ω) :
    diffOpEWithin Ω n (fun u ↦ ψ u * f (sumCoord u)) t =
      ∑ k ∈ Finset.range (n + 1),
        diffOpEWithin Ω k ψ t * iteratedDeriv (n - k) f (sumCoord t) := by
  have hJ_open : IsOpen (sumCoord '' Ω) := isOpen_image_sumCoord hn hΩ
  have hJ_uniq : UniqueDiffOn ℝ (sumCoord '' Ω) := hJ_open.uniqueDiffOn
  have hΩ_int : Ω ⊆ closure (interior Ω) := by
    rw [hΩ.interior_eq]
    exact subset_closure
  rw [diffOpEWithin_mul_comp_sumCoord hΩ.uniqueDiffOn hΩ_int hJ_uniq
    (fun u hu ↦ ⟨u, hu, rfl⟩) hψ hf ht]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : ((n - k : ℕ) : ℕ∞ω) ≤ (n : ℕ∞ω) := by
    exact_mod_cast Nat.sub_le n k
  have hf_at : ContDiffAt ℝ (n - k) f (sumCoord t) :=
    (hf.contDiffAt (hJ_open.mem_nhds ⟨t, ht, rfl⟩)).of_le hle
  rw [iteratedDerivWithin_eq_iteratedDeriv hJ_uniq hf_at ⟨t, ht, rfl⟩]

/-- Open-domain formulation of the Vandermonde chain rule: if `Ω ⊆ ℝⁿ` is open (`1 ≤ n`) and
`f ∈ Cⁿ(s(Ω))`, then `V(t) f^{(n)}(s(t)) = ∂ⁿ/(∂t₀⋯∂t_{n-1}) (V(t) f(s(t)))`. -/
theorem vandermondeProd_mul_iteratedDeriv_sumCoord_of_isOpen {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f (sumCoord '' Ω))
    {t : Fin n → ℝ} (ht : t ∈ Ω) :
    Lagrange.vandermondeProd t * iteratedDeriv n f (sumCoord t) =
      partialDerivListWithin Ω (List.finRange n)
        (fun u ↦ Lagrange.vandermondeProd u * f (sumCoord u)) t := by
  have hJ_open : IsOpen (sumCoord '' Ω) := isOpen_image_sumCoord hn hΩ
  have hJ_uniq : UniqueDiffOn ℝ (sumCoord '' Ω) := hJ_open.uniqueDiffOn
  have hΩ_int : Ω ⊆ closure (interior Ω) := by
    rw [hΩ.interior_eq]
    exact subset_closure
  have hf_at : ContDiffAt ℝ n f (sumCoord t) := hf.contDiffAt (hJ_open.mem_nhds ⟨t, ht, rfl⟩)
  rw [← iteratedDerivWithin_eq_iteratedDeriv hJ_uniq hf_at ⟨t, ht, rfl⟩]
  exact vandermondeProd_mul_iteratedDerivWithin_sumCoord hΩ.uniqueDiffOn hΩ_int hJ_uniq
    (fun u hu ↦ ⟨u, hu, rfl⟩) hf ht

end VandermondeChainRule

/-! ### 2. Dual nodes `yNodes` and linear transformation `M` (Sections 1 & 2) -/

section NodesAndMatrix

/-- The dual divided-difference node `y_i = ∑_{j ≠ n - i} x_j = sumCoord (seqVertex x i)` for
`x : Fin (n + 1) → ℝ` and `i : Fin (n + 1)`. -/
def yNodes {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  sumCoord (seqVertex x i)

/-- Unapplied unfolding equation for `yNodes`. -/
theorem yNodes_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    yNodes x = fun i ↦ sumCoord (seqVertex x i) :=
  rfl

/-- Evaluates `yNodes x i` as `sumCoord (seqVertex x i)`. -/
@[simp, grind =]
theorem yNodes_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    yNodes x i = sumCoord (seqVertex x i) :=
  rfl

/-- Alternative expression `y_i = (∑_{j=0}^n x_j) - x_{n - i}`. -/
theorem yNodes_eq_sum_sub {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    yNodes x i = (∑ j : Fin (n + 1), x j) - x i.rev := by
  rw [yNodes_apply, sumCoord_apply]
  have hsum : ∑ j : Fin (n + 1), x j = x i.rev + ∑ j : Fin n, x (i.rev.succAbove j) :=
    Fin.sum_univ_succAbove x i.rev
  simp only [seqVertex_apply]
  linarith

/-- Sum-over-erased expression `y_i = ∑_{j ≠ n - i} x_j`. -/
theorem yNodes_eq_sum_erase {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    yNodes x i = ∑ j ∈ Finset.univ.erase i.rev, x j := by
  rw [yNodes_eq_sum_sub, ← Finset.add_sum_erase _ _ (Finset.mem_univ i.rev), add_sub_cancel_left]

/-- Lower endpoint `y₀ = x₀ + ⋯ + x_{n-1}`. -/
theorem yNodes_zero {n : ℕ} (x : Fin (n + 1) → ℝ) :
    yNodes x 0 = ∑ j : Fin n, x j.castSucc := by
  rw [yNodes_apply, sumCoord_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seqVertex_apply, Fin.rev_zero]
  exact congrArg x (congrFun Fin.succAbove_last j)

/-- Upper endpoint `yₙ = x₁ + ⋯ + xₙ`. -/
theorem yNodes_last {n : ℕ} (x : Fin (n + 1) → ℝ) :
    yNodes x (Fin.last n) = ∑ j : Fin n, x j.succ := by
  rw [yNodes_apply, sumCoord_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [seqVertex_apply, Fin.rev_last]
  exact congrArg x (congrFun Fin.succAbove_zero j)

/-- Difference identity `y_j - y_i = x_{n - i} - x_{n - j}`. -/
theorem yNodes_sub_yNodes {n : ℕ} (x : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    yNodes x j - yNodes x i = x i.rev - x j.rev := by
  rw [yNodes_eq_sum_sub, yNodes_eq_sum_sub]
  ring

/-- Strictly increasing `x` yields strictly increasing `yNodes x`. -/
theorem strictMono_yNodes {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x) :
    StrictMono (yNodes x) := by
  intro i j hij
  rw [← sub_pos, yNodes_sub_yNodes, sub_pos]
  exact hx (Fin.rev_lt_rev.mpr hij)

/-- For `1 ≤ n` and strictly increasing `x`, `y₀ < yₙ`. -/
theorem yNodes_zero_lt_last {n : ℕ} (hn : 1 ≤ n) {x : Fin (n + 1) → ℝ} (hx : StrictMono x) :
    yNodes x 0 < yNodes x (Fin.last n) :=
  strictMono_yNodes hx (Fin.lt_def.mpr hn)

/-- Any `t ∈ seqRect x` satisfies `y₀ ≤ sumCoord t ≤ yₙ`. -/
theorem sumCoord_mem_Icc_yNodes_of_mem_seqRect {n : ℕ} {x : Fin (n + 1) → ℝ} {t : Fin n → ℝ}
    (ht : t ∈ seqRect x) :
    sumCoord t ∈ Set.Icc (yNodes x 0) (yNodes x (Fin.last n)) := by
  rw [yNodes_zero, yNodes_last]
  exact sumCoord_mem_Icc_of_mem_seqRect ht

/-- Exact image identity `s(R(x)) = [y₀, yₙ]` for monotone `x`. -/
theorem image_sumCoord_seqRect {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x) :
    sumCoord '' seqRect x = Set.Icc (yNodes x 0) (yNodes x (Fin.last n)) := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact sumCoord_mem_Icc_yNodes_of_mem_seqRect ht
  · intro hu
    have h0_mem : seqVertex x 0 ∈ seqRect x := seqVertex_mem_seqRect hx 0
    have hn_mem : seqVertex x (Fin.last n) ∈ seqRect x :=
      seqVertex_mem_seqRect hx (Fin.last n)
    rcases eq_or_lt_of_le (hu.1.trans hu.2) with h_eq | h_lt
    · have hu0 : u = yNodes x 0 := le_antisymm (hu.2.trans_eq h_eq.symm) hu.1
      exact ⟨seqVertex x 0, h0_mem, by rw [← yNodes_apply, hu0]⟩
    · let θ : ℝ := (u - yNodes x 0) / (yNodes x (Fin.last n) - yNodes x 0)
      have hden_pos : 0 < yNodes x (Fin.last n) - yNodes x 0 := sub_pos.mpr h_lt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hu.1) hden_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right hu.2 _)
      let t : Fin n → ℝ := fun i ↦
        (1 - θ) * seqVertex x 0 i + θ * seqVertex x (Fin.last n) i
      have ht_mem : t ∈ seqRect x := by
        rw [mem_seqRect_iff]
        intro i
        rw [mem_seqRect_iff] at h0_mem hn_mem
        exact (convex_Icc (x i.castSucc) (x i.succ)) (h0_mem i) (hn_mem i)
          (sub_nonneg.mpr hθ1) hθ0 (by ring)
      refine ⟨t, ht_mem, ?_⟩
      calc
        sumCoord t = (1 - θ) * sumCoord (seqVertex x 0) +
            θ * sumCoord (seqVertex x (Fin.last n)) := by
          simp only [sumCoord_apply, t, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 - θ) * yNodes x 0 + θ * yNodes x (Fin.last n) := rfl
        _ = yNodes x 0 + θ * (yNodes x (Fin.last n) - yNodes x 0) := by ring
        _ = u := by
          dsimp only [θ]
          rw [div_mul_cancel₀ _ hden_pos.ne', add_sub_cancel]

/-- Equality of Vandermonde products `V(yNodes x) = V(x)`. -/
theorem vandermondeProd_yNodes_eq {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Lagrange.vandermondeProd (yNodes x) = Lagrange.vandermondeProd x := by
  rw [Lagrange.vandermondeProd_apply, Lagrange.vandermondeProd_apply,
    Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ ⟨p.2.rev, p.1.rev⟩) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    have hi : i₁ = i₂ := Fin.rev_injective (congrArg Sigma.snd h)
    have hj : j₁ = j₂ := Fin.rev_injective (congrArg Sigma.fst h)
    subst hi; subst hj; rfl
  · intro ⟨r, s⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    refine ⟨⟨s.rev, r.rev⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact Fin.rev_lt_rev.mpr hq
    · simp [Fin.rev_rev]
  · intro ⟨i, j⟩ _
    exact yNodes_sub_yNodes x i j

/-- The `(n + 1) × (n + 1)` transformation matrix `M` with `0` on the anti-diagonal (`j = i.rev`)
and `1` elsewhere, satisfying `yNodes x = M *ᵥ x`. -/
def mixMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if j = i.rev then 0 else 1

/-- Unapplied unfolding equation for `mixMatrix`. -/
theorem mixMatrix_def (n : ℕ) :
    mixMatrix n = Matrix.of fun i j ↦ if j = i.rev then 0 else 1 :=
  rfl

/-- Entrywise evaluation of `mixMatrix`. -/
@[simp, grind =]
theorem mixMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    mixMatrix n i j = if j = i.rev then 0 else 1 :=
  rfl

/-- Matrix-vector representation `M *ᵥ x = yNodes x`. -/
theorem mixMatrix_mulVec {n : ℕ} (x : Fin (n + 1) → ℝ) :
    mixMatrix n *ᵥ x = yNodes x := by
  ext i
  rw [Matrix.mulVec, dotProduct, yNodes_eq_sum_sub,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i.rev)]
  have hzero : mixMatrix n i i.rev * x i.rev = 0 := by simp
  have hrest : ∑ j ∈ Finset.univ.erase i.rev, mixMatrix n i j * x j =
      ∑ j ∈ Finset.univ.erase i.rev, x j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [hzero, zero_add, hrest, ← Finset.add_sum_erase _ _ (Finset.mem_univ i.rev),
    add_sub_cancel_left]

/-- The explicit inverse matrix `M⁻¹` of `mixMatrix n` for `n ≥ 1`, with `(1 - n) / n` on the
anti-diagonal (`j = i.rev`) and `1 / n` elsewhere. -/
def mixMatrixInv (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ (if j = i.rev then 1 - (n : ℝ) else 1) / (n : ℝ)

/-- Unapplied unfolding equation for `mixMatrixInv`. -/
theorem mixMatrixInv_def (n : ℕ) :
    mixMatrixInv n = Matrix.of fun i j ↦ (if j = i.rev then 1 - (n : ℝ) else 1) / (n : ℝ) :=
  rfl

/-- Entrywise evaluation of `mixMatrixInv`. -/
@[simp, grind =]
theorem mixMatrixInv_apply (n : ℕ) (i j : Fin (n + 1)) :
    mixMatrixInv n i j = (if j = i.rev then 1 - (n : ℝ) else 1) / (n : ℝ) :=
  rfl

/-- Right-inverse identity `M * M⁻¹ = 1` for `n ≥ 1`. -/
theorem mixMatrix_mul_mixMatrixInv {n : ℕ} (hn : 1 ≤ n) :
    mixMatrix n * mixMatrixInv n = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i.rev)]
  have h_irev : mixMatrix n i i.rev * mixMatrixInv n i.rev k = 0 := by simp
  rw [h_irev, zero_add]
  by_cases hik : i = k
  · subst hik
    have hsum : ∑ j ∈ Finset.univ.erase i.rev, mixMatrix n i j * mixMatrixInv n j i =
        ∑ _j ∈ Finset.univ.erase i.rev, (1 / (n : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ i.rev := (Finset.mem_erase.mp hj).1
      have hrev : i ≠ j.rev := fun h ↦ hjne (by rw [h, Fin.rev_rev])
      simp [hjne, hrev]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div_cancel hn_ne,
      ite_eq_left rfl]
  · have hkrev_mem : k.rev ∈ Finset.univ.erase i.rev :=
      Finset.mem_erase.mpr ⟨fun h ↦ hik (Fin.rev_injective h).symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hkrev_mem]
    have h_krev : mixMatrix n i k.rev * mixMatrixInv n k.rev k = (1 - (n : ℝ)) / (n : ℝ) := by
      have hk_ne : k.rev ≠ i.rev := (Finset.mem_erase.mp hkrev_mem).1
      simp [hk_ne]
    have hsum : ∑ j ∈ (Finset.univ.erase i.rev).erase k.rev,
          mixMatrix n i j * mixMatrixInv n j k =
        ∑ _j ∈ (Finset.univ.erase i.rev).erase k.rev, (1 / (n : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_k : j ≠ k.rev := (Finset.mem_erase.mp hj).1
      have hj_i : j ≠ i.rev := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hkr_ne : k ≠ j.rev := fun h ↦ hj_k (by rw [h, Fin.rev_rev])
      simp [hj_i, hkr_ne]
    rw [h_krev, hsum, Finset.sum_const, Finset.card_erase_of_mem hkrev_mem,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul, ite_eq_right (fun h ↦ (hik h).elim)]
    have hcard : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hcard]
    field_simp [hn_ne]
    ring

/-- Left-inverse identity `M⁻¹ * M = 1` for `n ≥ 1`. -/
theorem mixMatrixInv_mul_mixMatrix {n : ℕ} (hn : 1 ≤ n) :
    mixMatrixInv n * mixMatrix n = 1 := by
  have hsym_M : (mixMatrix n)ᵀ = mixMatrix n := by
    ext i j
    rw [Matrix.transpose_apply, mixMatrix_apply, mixMatrix_apply]
    by_cases h : i = j.rev
    · have h' : j = i.rev := by rw [h, Fin.rev_rev]
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : j ≠ i.rev := fun hc ↦ h (by rw [hc, Fin.rev_rev])
      rw [ite_eq_right (fun hc ↦ (h hc).elim), ite_eq_right (fun hc ↦ (h' hc).elim)]
  have hsym_Minv : (mixMatrixInv n)ᵀ = mixMatrixInv n := by
    ext i j
    rw [Matrix.transpose_apply, mixMatrixInv_apply, mixMatrixInv_apply]
    by_cases h : i = j.rev
    · have h' : j = i.rev := by rw [h, Fin.rev_rev]
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : j ≠ i.rev := fun hc ↦ h (by rw [hc, Fin.rev_rev])
      rw [ite_eq_right (fun hc ↦ (h hc).elim), ite_eq_right (fun hc ↦ (h' hc).elim)]
  have ht := congrArg Matrix.transpose (mixMatrix_mul_mixMatrixInv hn)
  rwa [Matrix.transpose_mul, hsym_M, hsym_Minv, Matrix.transpose_one] at ht

/-- For `n ≥ 1`, `mixMatrix n` is invertible in the matrix ring. -/
theorem isUnit_mixMatrix {n : ℕ} (hn : 1 ≤ n) : IsUnit (mixMatrix n) :=
  ⟨⟨mixMatrix n, mixMatrixInv n, mixMatrix_mul_mixMatrixInv hn, mixMatrixInv_mul_mixMatrix hn⟩,
    rfl⟩

/-- Explicit formula recovering `x` from `y`:
`x_i = ((∑_{j=0}^n y_j) - n * y_{n - i}) / n`. -/
def xNodesOfY {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ((∑ j : Fin (n + 1), y j) - (n : ℝ) * y i.rev) / (n : ℝ)

/-- Unapplied unfolding equation for `xNodesOfY`. -/
theorem xNodesOfY_def {n : ℕ} (y : Fin (n + 1) → ℝ) :
    xNodesOfY y = fun i ↦ ((∑ j : Fin (n + 1), y j) - (n : ℝ) * y i.rev) / (n : ℝ) :=
  rfl

/-- Evaluates `xNodesOfY y i`. -/
@[simp, grind =]
theorem xNodesOfY_apply {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    xNodesOfY y i = ((∑ j : Fin (n + 1), y j) - (n : ℝ) * y i.rev) / (n : ℝ) :=
  rfl

/-- Matrix-vector form `xNodesOfY y = M⁻¹ *ᵥ y` for `n ≥ 1`. -/
theorem xNodesOfY_eq_mixMatrixInv_mulVec {n : ℕ} (hn : 1 ≤ n) (y : Fin (n + 1) → ℝ) :
    xNodesOfY y = mixMatrixInv n *ᵥ y := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i
  rw [xNodesOfY_apply, Matrix.mulVec, dotProduct]
  have hsum_lhs : ∑ j : Fin (n + 1), y j = y i.rev + ∑ j ∈ Finset.univ.erase i.rev, y j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i.rev)).symm
  have hsum_rhs : ∑ j : Fin (n + 1), mixMatrixInv n i j * y j =
      mixMatrixInv n i i.rev * y i.rev +
        ∑ j ∈ Finset.univ.erase i.rev, mixMatrixInv n i j * y j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i.rev)).symm
  have h_irev : mixMatrixInv n i i.rev * y i.rev = ((1 - (n : ℝ)) * y i.rev) / (n : ℝ) := by
    simp [div_mul_eq_mul_div]
  have hrest : ∑ j ∈ Finset.univ.erase i.rev, mixMatrixInv n i j * y j =
      (∑ j ∈ Finset.univ.erase i.rev, y j) / (n : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1, div_eq_mul_inv, mul_comm]
  rw [hsum_lhs, hsum_rhs, h_irev, hrest]
  field_simp [hn_ne]
  ring

/-- Left-inverse relation `yNodes (xNodesOfY y) = y` for `n ≥ 1`. -/
theorem yNodes_xNodesOfY {n : ℕ} (hn : 1 ≤ n) (y : Fin (n + 1) → ℝ) :
    yNodes (xNodesOfY y) = y := by
  rw [← mixMatrix_mulVec, xNodesOfY_eq_mixMatrixInv_mulVec hn, Matrix.mulVec_mulVec,
    mixMatrix_mul_mixMatrixInv hn, Matrix.one_mulVec]

/-- Right-inverse relation `xNodesOfY (yNodes x) = x` for `n ≥ 1`. -/
theorem xNodesOfY_yNodes {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) :
    xNodesOfY (yNodes x) = x := by
  rw [xNodesOfY_eq_mixMatrixInv_mulVec hn, ← mixMatrix_mulVec, Matrix.mulVec_mulVec,
    mixMatrixInv_mul_mixMatrix hn, Matrix.one_mulVec]

/-- For `1 ≤ n`, strictly increasing `y` produces strictly increasing `xNodesOfY y`. -/
theorem strictMono_xNodesOfY {n : ℕ} (hn : 1 ≤ n) {y : Fin (n + 1) → ℝ} (hy : StrictMono y) :
    StrictMono (xNodesOfY y) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro i j hij
  rw [xNodesOfY_apply, xNodesOfY_apply, div_lt_div_iff_of_pos_right hn_pos, sub_lt_sub_iff_left]
  exact mul_lt_mul_of_pos_left (hy (Fin.rev_lt_rev.mpr hij)) hn_pos

/-- Vandermonde preservation `V(xNodesOfY y) = V(y)` for `n ≥ 1`. -/
theorem vandermondeProd_xNodesOfY {n : ℕ} (hn : 1 ≤ n) (y : Fin (n + 1) → ℝ) :
    Lagrange.vandermondeProd (xNodesOfY y) = Lagrange.vandermondeProd y := by
  conv_rhs => rw [← yNodes_xNodesOfY hn y]
  exact (vandermondeProd_yNodes_eq (xNodesOfY y)).symm

end NodesAndMatrix

/-! ### 3. Main divided-difference identity, corollaries, and examples (Sections 1, 2, & 6) -/

section MainIdentity

/-- `Lagrange.vandermondeProd` satisfies `HasZeroProperty`. -/
theorem hasZeroProperty_vandermondeProd {n : ℕ} :
    HasZeroProperty (Lagrange.vandermondeProd (R := ℝ) (m := n)) := by
  rw [hasZeroProperty_iff]
  intro t i hti
  rw [Lagrange.vandermondeProd_apply, Finset.prod_eq_zero_iff]
  let r₀ : Fin n := ⟨i.1, by omega⟩
  let s₀ : Fin n := ⟨i.1 + 1, by omega⟩
  refine ⟨r₀, Finset.mem_univ r₀,
    Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, ?_⟩)
      (sub_eq_zero.mpr hti.symm)⟩
  exact Fin.lt_def.mpr (by simp [r₀, s₀])

/-- Any product `t ↦ Lagrange.vandermondeProd t * f (sumCoord t)` satisfies `HasZeroProperty`. -/
theorem hasZeroProperty_vandermondeProd_mul_comp_sumCoord {n : ℕ} (f : ℝ → ℝ) :
    HasZeroProperty (fun t : Fin n → ℝ ↦ Lagrange.vandermondeProd t * f (sumCoord t)) := by
  rw [hasZeroProperty_iff]
  intro t i hti
  have hz := hasZeroProperty_vandermondeProd (n := n) t i hti
  rw [hz, zero_mul]

private lemma card_filter_lt_eq_sub {n : ℕ} (k : Fin (n + 1)) :
    (Finset.filter (k < ·) (Finset.univ : Finset (Fin (n + 1)))).card = n - k.1 := by
  have hset : Finset.filter (k < ·) (Finset.univ : Finset (Fin (n + 1))) = Finset.Ioi k := by
    ext j; simp
  rw [hset, Fin.card_Ioi]
  omega

/-- Sign-and-cofactor relation for reduced vertices of `R(x)`:
`(-1)^(n - i) * V(seqVertex x i) = (-1)^n * vandermondeCofactor x i.rev`. -/
theorem neg_one_pow_mul_vandermondeProd_seqVertex_eq_cofactor {n : ℕ} (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    (-1 : ℝ) ^ (n - i.1) * Lagrange.vandermondeProd (seqVertex x i) =
      (-1 : ℝ) ^ n * Lagrange.vandermondeCofactor x i.rev := by
  let k : Fin (n + 1) := i.rev
  have hk_val : k.1 = n - i.1 := by
    dsimp only [k]
    rw [Fin.val_rev]
    omega
  have hcard : (Finset.filter (k < ·) (Finset.univ : Finset (Fin (n + 1)))).card = i.1 := by
    rw [card_filter_lt_eq_sub k, hk_val]
    omega
  have hsign : (-1 : ℝ) ^ (n - i.1) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ i.1 := by
    have hadd : n = (n - i.1) + i.1 := by omega
    calc
      (-1 : ℝ) ^ (n - i.1) = (-1 : ℝ) ^ (n - i.1) * ((-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ i.1) := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
      _ = (-1 : ℝ) ^ ((n - i.1) + i.1) * (-1 : ℝ) ^ i.1 := by
        rw [pow_add]; ring
      _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ i.1 := by rw [← hadd]
  have hprod : Lagrange.vandermondeProd (seqVertex x i) =
      ∏ r ∈ Finset.univ.erase k,
        ∏ s ∈ (Finset.filter (r < ·) Finset.univ).erase k, (x s - x r) := by
    rw [Lagrange.vandermondeProd_apply]
    refine Finset.prod_bij (fun r' _ ↦ k.succAbove r') ?_ ?_ ?_ ?_
    · intro r' _
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k r', Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ h
      exact Fin.succAbove_right_injective h
    · intro r hr
      obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hr).1
      exact ⟨r', Finset.mem_univ r', hr'⟩
    · intro r' _
      refine Finset.prod_bij (fun s' _ ↦ k.succAbove s') ?_ ?_ ?_ ?_
      · intro s' hs'
        rw [Finset.mem_filter] at hs'
        exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne k s',
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.strictMono_succAbove k hs'.2⟩⟩
      · intro s₁ _ s₂ _ h
        exact Fin.succAbove_right_injective h
      · intro s hs
        rw [Finset.mem_erase, Finset.mem_filter] at hs
        obtain ⟨s', rfl⟩ := Fin.exists_succAbove_eq hs.1
        have hlt : r' < s' := (Fin.strictMono_succAbove k).lt_iff_lt.mp hs.2.2
        exact ⟨s', Finset.mem_filter.mpr ⟨Finset.mem_univ s', hlt⟩, rfl⟩
      · intro s' _; rfl
  rw [Lagrange.vandermondeCofactor_apply, hcard, hsign, hprod]
  ring

/-- Polynomial denominator-clearing identity at each vertex `seqVertex x i`:
`(-1)^(n - i) * V(seqVertex x i) * ∏_{j ≠ i} (y_i - y_j) = V(x)`. -/
theorem neg_one_pow_mul_vandermondeProd_seqVertex_mul {n : ℕ} (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    (-1 : ℝ) ^ (n - i.1) * Lagrange.vandermondeProd (seqVertex x i) *
        ∏ j ∈ Finset.univ.erase i, (yNodes x i - yNodes x j) =
      Lagrange.vandermondeProd x := by
  have hy_prod : ∏ j ∈ Finset.univ.erase i, (yNodes x i - yNodes x j) =
      (-1 : ℝ) ^ n * ∏ r ∈ Finset.univ.erase i.rev, (x i.rev - x r) := by
    have hbij : ∏ j ∈ Finset.univ.erase i, (yNodes x i - yNodes x j) =
        ∏ r ∈ Finset.univ.erase i.rev, (x r - x i.rev) := by
      refine Finset.prod_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.rev_injective h), Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h
        exact Fin.rev_injective h
      · intro r hr
        refine ⟨r.rev, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hr).1 ?_,
          Finset.mem_univ _⟩, Fin.rev_rev r⟩
        rw [← h, Fin.rev_rev]
      · intro j _
        exact yNodes_sub_yNodes x j i
    rw [hbij]
    have hneg : ∀ r : Fin (n + 1), x r - x i.rev = (-1 : ℝ) * (x i.rev - x r) := fun r ↦ by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  rw [neg_one_pow_mul_vandermondeProd_seqVertex_eq_cofactor, hy_prod]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    (-1 : ℝ) ^ n * Lagrange.vandermondeCofactor x i.rev *
        ((-1 : ℝ) ^ n * ∏ r ∈ Finset.univ.erase i.rev, (x i.rev - x r))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
          (Lagrange.vandermondeCofactor x i.rev *
            ∏ r ∈ Finset.univ.erase i.rev, (x i.rev - x r)) := by ring
    _ = Lagrange.vandermondeProd x := by
        rw [hsq, one_mul, ← Lagrange.vandermondeProd_eq_vandermondeCofactor_mul]

/-- Explicit vertex cofactor weight for strictly increasing `x`:
`(-1)^(n - i) * V(seqVertex x i) = V(x) * ∏_{j ≠ i} (y_i - y_j)⁻¹`. -/
theorem neg_one_pow_mul_vandermondeProd_seqVertex {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (n + 1)) :
    (-1 : ℝ) ^ (n - i.1) * Lagrange.vandermondeProd (seqVertex x i) =
      Lagrange.vandermondeProd x * ∏ j ∈ Finset.univ.erase i, (yNodes x i - yNodes x j)⁻¹ := by
  have hy_inj : Function.Injective (yNodes x) := (strictMono_yNodes hx).injective
  have hne : ∏ j ∈ Finset.univ.erase i, (yNodes x i - yNodes x j) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact sub_ne_zero.mpr (hy_inj.ne (Finset.mem_erase.mp hj).1.symm)
  rw [Finset.prod_inv_distrib, ← neg_one_pow_mul_vandermondeProd_seqVertex_mul x i, mul_assoc,
    mul_inv_cancel₀ hne, mul_one]

/-- Divided-difference integral identity: for `n ≥ 1`, strictly increasing
`x : Fin (n + 1) → ℝ`, and `f ∈ Cⁿ[y₀, yₙ]`,
`∫_{R(x)} V(t) f^{(n)}(t₀ + ⋯ + t_{n-1}) dt = V(x) * [y₀, ..., yₙ]f`. -/
theorem rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc (yNodes x 0) (yNodes x (Fin.last n)))) :
    rectIntegral (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)
      (fun t ↦ Lagrange.vandermondeProd t *
        iteratedDerivWithin n f (Set.Icc (yNodes x 0) (yNodes x (Fin.last n))) (sumCoord t)) =
      Lagrange.vandermondeProd x * Lagrange.dividedDiff (yNodes x) f := by
  let J : Set ℝ := Set.Icc (yNodes x 0) (yNodes x (Fin.last n))
  have hJ_uniq : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (yNodes_zero_lt_last hn hx)
  have hΩ_uniq : UniqueDiffOn ℝ (seqRect x) := uniqueDiffOn_seqRect hx
  have hΩ_int : seqRect x ⊆ closure (interior (seqRect x)) := seqRect_subset_closure_interior hx
  let φ : (Fin n → ℝ) → ℝ := fun u ↦ Lagrange.vandermondeProd u * f (sumCoord u)
  have hφ_cd : ContDiffOn ℝ n φ (seqRect x) :=
    (contDiff_vandermondeProd n).contDiffOn.mul
      (hf.comp contDiff_sumCoord.contDiffOn fun _ ht ↦ sumCoord_mem_Icc_yNodes_of_mem_seqRect ht)
  have hz : HasZeroProperty φ := hasZeroProperty_vandermondeProd_mul_comp_sumCoord f
  have hcongr : Set.EqOn
      (fun t ↦ Lagrange.vandermondeProd t * iteratedDerivWithin n f J (sumCoord t))
      (partialDerivListWithin (seqRect x) (List.finRange n) φ) (seqRect x) := fun t ht ↦
    vandermondeProd_mul_iteratedDerivWithin_sumCoord hΩ_uniq hΩ_int hJ_uniq
      (fun _ hu ↦ sumCoord_mem_Icc_yNodes_of_mem_seqRect hu) hf ht
  have hab : ∀ i : Fin n, x i.castSucc ≤ x i.succ := fun i ↦ (hx i.castSucc_lt_succ).le
  rw [rectIntegral_congr hab (by simpa only [seqRect_def] using hcongr), ← seqRect_def,
    rectIntegral_partialDerivListWithin_seqRect_of_zeroProperty hx hφ_cd hz]
  rw [Lagrange.dividedDiff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [φ]
  rw [← yNodes_apply x i]
  have hterm : (-1 : ℝ) ^ (n - i.1) *
        (Lagrange.vandermondeProd (seqVertex x i) * f (yNodes x i)) =
      ((-1 : ℝ) ^ (n - i.1) * Lagrange.vandermondeProd (seqVertex x i)) * f (yNodes x i) := by
    ring
  rw [hterm, neg_one_pow_mul_vandermondeProd_seqVertex hx i]
  ring

/-- Global-`Cⁿ` form of the main divided-difference identity. -/
theorem rectIntegral_vandermondeProd_mul_iteratedDeriv_sumCoord {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    rectIntegral (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)
      (fun t ↦ Lagrange.vandermondeProd t * iteratedDeriv n f (sumCoord t)) =
      Lagrange.vandermondeProd x * Lagrange.dividedDiff (yNodes x) f := by
  let J : Set ℝ := Set.Icc (yNodes x 0) (yNodes x (Fin.last n))
  have hJ_uniq : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (yNodes_zero_lt_last hn hx)
  have hcongr : Set.EqOn
      (fun t ↦ Lagrange.vandermondeProd t * iteratedDeriv n f (sumCoord t))
      (fun t ↦ Lagrange.vandermondeProd t * iteratedDerivWithin n f J (sumCoord t))
      (boxSet (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)) := by
    intro t ht
    have hmem : sumCoord t ∈ J := sumCoord_mem_Icc_yNodes_of_mem_seqRect (by rwa [seqRect_def])
    dsimp only
    rw [iteratedDerivWithin_eq_iteratedDeriv hJ_uniq hf.contDiffAt hmem]
  have hab : ∀ i : Fin n, x i.castSucc ≤ x i.succ := fun i ↦ (hx i.castSucc_lt_succ).le
  rw [rectIntegral_congr hab hcongr]
  exact rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord hn hx hf.contDiffOn

/-- Bochner `Measure.pi` set-integral counterpart of the main divided-difference identity. -/
theorem setIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc (yNodes x 0) (yNodes x (Fin.last n)))) :
    ∫ t in seqRect x, Lagrange.vandermondeProd t *
        iteratedDerivWithin n f (Set.Icc (yNodes x 0) (yNodes x (Fin.last n))) (sumCoord t)
        ∂Measure.pi (fun _ ↦ volume) =
      Lagrange.vandermondeProd x * Lagrange.dividedDiff (yNodes x) f := by
  let J : Set ℝ := Set.Icc (yNodes x 0) (yNodes x (Fin.last n))
  have hJ_uniq : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (yNodes_zero_lt_last hn hx)
  have hcont_f : ContinuousOn (iteratedDerivWithin n f J) J :=
    hf.continuousOn_iteratedDerivWithin le_rfl hJ_uniq
  have hcont : ContinuousOn
      (fun t ↦ Lagrange.vandermondeProd t * iteratedDerivWithin n f J (sumCoord t))
      (seqRect x) :=
    (contDiff_vandermondeProd n).continuous.continuousOn.mul
      (hcont_f.comp (contDiff_sumCoord (m := 0)).continuous.continuousOn
        fun _ ht ↦ sumCoord_mem_Icc_yNodes_of_mem_seqRect ht)
  have hab : ∀ i : Fin n, x i.castSucc ≤ x i.succ := fun i ↦ (hx i.castSucc_lt_succ).le
  rw [seqRect_def, ← rectIntegral_eq_setIntegral hab (by simpa only [← seqRect_def] using hcont)]
  exact rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord hn hx hf

/-- Global-`Cⁿ` Bochner `Measure.pi` set-integral counterpart of the main identity. -/
theorem setIntegral_vandermondeProd_mul_iteratedDeriv_sumCoord {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ∫ t in seqRect x, Lagrange.vandermondeProd t * iteratedDeriv n f (sumCoord t)
        ∂Measure.pi (fun _ ↦ volume) =
      Lagrange.vandermondeProd x * Lagrange.dividedDiff (yNodes x) f := by
  have hcont : ContinuousOn
      (fun t ↦ Lagrange.vandermondeProd t * iteratedDeriv n f (sumCoord t)) (seqRect x) :=
    (contDiff_vandermondeProd n).continuous.continuousOn.mul
      ((hf.continuous_iteratedDeriv n le_rfl).comp
        (contDiff_sumCoord (m := 0)).continuous).continuousOn
  have hab : ∀ i : Fin n, x i.castSucc ≤ x i.succ := fun i ↦ (hx i.castSucc_lt_succ).le
  rw [seqRect_def, ← rectIntegral_eq_setIntegral hab (by simpa only [← seqRect_def] using hcont)]
  exact rectIntegral_vandermondeProd_mul_iteratedDeriv_sumCoord hn hx hf

/-- Vandermonde integral formula over a sequential rectangle: for `n ≥ 1` and strictly
increasing `x`, `∫_{R(x)} V(t) dt = (1 / n!) * V(x)`. -/
theorem rectIntegral_vandermondeProd {n : ℕ} (hn : 1 ≤ n) {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) :
    rectIntegral (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)
      (Lagrange.vandermondeProd (R := ℝ) (m := n)) =
      (1 / (n.factorial : ℝ)) * Lagrange.vandermondeProd x := by
  let f : ℝ → ℝ := fun α ↦ α ^ n / (n.factorial : ℝ)
  have hf_cd : ContDiff ℝ n f := (contDiff_id.pow n).div_const (n.factorial : ℝ)
  have hf_deriv : ∀ u : ℝ, iteratedDeriv n f u = 1 := fun u ↦ by
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfeq : f = fun α : ℝ ↦ (n.factorial : ℝ)⁻¹ * α ^ n := by
      ext α; simp [f, div_eq_inv_mul]
    rw [hfeq, iteratedDeriv_const_mul_field, iteratedDeriv_pow n n, Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one, inv_mul_cancel₀ hfac_ne]
  have hdd : Lagrange.dividedDiff (yNodes x) f = 1 / (n.factorial : ℝ) := by
    rw [Lagrange.dividedDiff_eq_coeff_interpolate (strictMono_yNodes hx).injective f]
    have hvs : Set.InjOn (yNodes x) (Finset.univ : Finset (Fin (n + 1))) :=
      (strictMono_yNodes hx).injective.injOn
    let P : Polynomial ℝ := Polynomial.C ((n.factorial : ℝ)⁻¹) * Polynomial.X ^ n
    have hdeg : P.degree < ↑(Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      calc
        P.degree ≤ (Polynomial.C ((n.factorial : ℝ)⁻¹)).degree + (Polynomial.X ^ n).degree :=
          Polynomial.degree_mul_le _ _
        _ ≤ 0 + (n : WithBot ℕ) := add_le_add Polynomial.degree_C_le (by simp)
        _ = (n : WithBot ℕ) := zero_add _
        _ < ((n + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
    have heval : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
        P.eval (yNodes x i) = (f ∘ yNodes x) i := fun i _ ↦ by
      simp [P, f, div_eq_inv_mul]
    rw [← Lagrange.eq_interpolate_of_eval_eq (f ∘ yNodes x) hvs hdeg heval]
    simp [P, one_div]
  have hmain := rectIntegral_vandermondeProd_mul_iteratedDeriv_sumCoord hn hx hf_cd
  simp_rw [hf_deriv, mul_one] at hmain
  rw [hmain, hdd, mul_comm]

/-- Bochner `Measure.pi` set-integral counterpart of the Vandermonde integral formula. -/
theorem setIntegral_vandermondeProd {n : ℕ} (hn : 1 ≤ n) {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) :
    ∫ t in seqRect x, Lagrange.vandermondeProd (R := ℝ) (m := n) t ∂Measure.pi (fun _ ↦ volume) =
      (1 / (n.factorial : ℝ)) * Lagrange.vandermondeProd x := by
  have hab : ∀ i : Fin n, x i.castSucc ≤ x i.succ := fun i ↦ (hx i.castSucc_lt_succ).le
  rw [seqRect_def, ← rectIntegral_eq_setIntegral hab
    (contDiff_vandermondeProd n).continuous.continuousOn]
  exact rectIntegral_vandermondeProd hn hx

/-- Divided-difference integral representation: for `n ≥ 1`, strictly increasing
`y : Fin (n + 1) → ℝ`, and `f ∈ Cⁿ[y₀, yₙ]`, letting `x = xNodesOfY y`,
`[y₀, ..., yₙ]f = (V(y))⁻¹ * ∫_{R(x)} V(t) f^{(n)}(t₀ + ⋯ + t_{n-1}) dt`. -/
theorem dividedDiff_eq_inv_vandermondeProd_mul_rectIntegral {n : ℕ} (hn : 1 ≤ n)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc (y 0) (y (Fin.last n)))) :
    Lagrange.dividedDiff y f =
      (Lagrange.vandermondeProd y)⁻¹ *
        rectIntegral (fun i ↦ xNodesOfY y i.castSucc) (fun i ↦ xNodesOfY y i.succ)
          (fun t ↦ Lagrange.vandermondeProd t *
            iteratedDerivWithin n f (Set.Icc (y 0) (y (Fin.last n))) (sumCoord t)) := by
  have hy_x : yNodes (xNodesOfY y) = y := yNodes_xNodesOfY hn y
  have hx_sm : StrictMono (xNodesOfY y) := strictMono_xNodesOfY hn hy
  have hf_x : ContDiffOn ℝ n f
      (Set.Icc (yNodes (xNodesOfY y) 0) (yNodes (xNodesOfY y) (Fin.last n))) := by
    simpa only [hy_x] using hf
  have hmain := rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord hn hx_sm hf_x
  rw [hy_x, vandermondeProd_xNodesOfY hn y] at hmain
  have hV_ne : Lagrange.vandermondeProd y ≠ 0 := by
    rw [Lagrange.vandermondeProd_apply]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_
    exact sub_ne_zero.mpr (ne_of_gt (hy (Finset.mem_filter.mp hs).2))
  rw [hmain, ← mul_assoc, inv_mul_cancel₀ hV_ne, one_mul]

/-- Bochner `Measure.pi` set-integral counterpart of the divided-difference integral formula. -/
theorem dividedDiff_eq_inv_vandermondeProd_mul_setIntegral {n : ℕ} (hn : 1 ≤ n)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc (y 0) (y (Fin.last n)))) :
    Lagrange.dividedDiff y f =
      (Lagrange.vandermondeProd y)⁻¹ *
        ∫ t in seqRect (xNodesOfY y), Lagrange.vandermondeProd t *
          iteratedDerivWithin n f (Set.Icc (y 0) (y (Fin.last n))) (sumCoord t)
          ∂Measure.pi (fun _ ↦ volume) := by
  have hy_x : yNodes (xNodesOfY y) = y := yNodes_xNodesOfY hn y
  have hx_sm : StrictMono (xNodesOfY y) := strictMono_xNodesOfY hn hy
  have hf_x : ContDiffOn ℝ n f
      (Set.Icc (yNodes (xNodesOfY y) 0) (yNodes (xNodesOfY y) (Fin.last n))) := by
    simpa only [hy_x] using hf
  have hmain := setIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord hn hx_sm hf_x
  rw [hy_x, vandermondeProd_xNodesOfY hn y] at hmain
  have hV_ne : Lagrange.vandermondeProd y ≠ 0 := by
    rw [Lagrange.vandermondeProd_apply]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun s hs ↦ ?_
    exact sub_ne_zero.mpr (ne_of_gt (hy (Finset.mem_filter.mp hs).2))
  rw [hmain, ← mul_assoc, inv_mul_cancel₀ hV_ne, one_mul]

/-! ### 4. Worked `n = 1, 2` examples and non-vacuity witness -/

private lemma vandermondeProd_fin_two (a b : ℝ) :
    Lagrange.vandermondeProd (![a, b] : Fin 2 → ℝ) = b - a := by
  rw [Lagrange.vandermondeProd_apply, Fin.prod_univ_two]
  have h0 : Finset.filter ((0 : Fin 2) < ·) Finset.univ = {1} := by decide
  have h1 : Finset.filter ((1 : Fin 2) < ·) Finset.univ = ∅ := by decide
  rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]
  rfl

private lemma vandermondeProd_fin_three (x : Fin 3 → ℝ) :
    Lagrange.vandermondeProd x = (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) := by
  rw [Lagrange.vandermondeProd_apply, Fin.prod_univ_three]
  have h0 : Finset.filter ((0 : Fin 3) < ·) Finset.univ = {1, 2} := by decide
  have h1 : Finset.filter ((1 : Fin 3) < ·) Finset.univ = {2} := by decide
  have h2 : Finset.filter ((2 : Fin 3) < ·) Finset.univ = ∅ := by decide
  rw [h0, h1, h2, Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Explicit `n = 1` divided-difference integral identity:
`∫_{x₀}^{x₁} f'(t) dt = (x₁ - x₀) * [y₀, y₁]f = (x₁ - x₀) * [x₀, x₁]f`. -/
theorem rectIntegral_ddid_n_one {x : Fin 2 → ℝ} (hx : x 0 < x 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc (x 0) (x 1))) :
    (∫ t in (x 0)..(x 1), derivWithin f (Set.Icc (x 0) (x 1)) t) =
        (x 1 - x 0) * Lagrange.dividedDiff (yNodes x) f ∧
      (x 1 - x 0) * Lagrange.dividedDiff (yNodes x) f =
        (x 1 - x 0) * Lagrange.dividedDiff x f := by
  have hx_sm : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i; exact hx
  have hy_eq : yNodes x = x := by
    ext i
    fin_cases i
    · rw [yNodes_eq_sum_sub, Fin.sum_univ_two]; change x 0 + x 1 - x 1 = x 0; ring
    · rw [yNodes_eq_sum_sub, Fin.sum_univ_two]; change x 0 + x 1 - x 0 = x 1; ring
  have hJ : Set.Icc (yNodes x 0) (yNodes x (Fin.last 1)) = Set.Icc (x 0) (x 1) := by
    rw [hy_eq]; rfl
  have hmain := rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord (n := 1) le_rfl hx_sm
    (by rwa [hJ])
  rw [rectIntegral_succ, rectIntegral_zero] at hmain
  have hV1 : ∀ t : ℝ, Lagrange.vandermondeProd (Fin.cons t (0 : Fin 0 → ℝ)) = 1 := fun t ↦ by
    rw [Lagrange.vandermondeProd_apply, Fin.prod_univ_one]
    have h0 : Finset.filter ((0 : Fin 1) < ·) Finset.univ = ∅ := by decide
    rw [h0, Finset.prod_empty]
  have hs1 : ∀ t : ℝ, sumCoord (Fin.cons t (0 : Fin 0 → ℝ)) = t := fun t ↦ by
    simp [sumCoord_apply]
  have hVx : Lagrange.vandermondeProd x = x 1 - x 0 := by
    rw [Lagrange.vandermondeProd_apply, Fin.prod_univ_two]
    have h0 : Finset.filter ((0 : Fin 2) < ·) Finset.univ = {1} := by decide
    have h1 : Finset.filter ((1 : Fin 2) < ·) Finset.univ = ∅ := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]
  have hcast0 : (0 : Fin 1).castSucc = 0 := rfl
  have hsucc0 : (0 : Fin 1).succ = 1 := rfl
  simp_rw [hV1, one_mul, hs1, hJ, iteratedDerivWithin_one, hcast0, hsucc0, hVx] at hmain
  exact ⟨hmain, by rw [hy_eq]⟩

/-- Explicit `n = 2` divided-difference integral identity:
`∫_{x₁}^{x₂} ∫_{x₀}^{x₁} (t₁ - t₀) f''(t₀ + t₁) dt₀ dt₁ =
  (x₁ - x₀)(x₂ - x₀)(x₂ - x₁) * [x₀ + x₁, x₀ + x₂, x₁ + x₂]f`. -/
theorem rectIntegral_ddid_n_two {x : Fin 3 → ℝ} (hx01 : x 0 < x 1) (hx12 : x 1 < x 2)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc (x 0 + x 1) (x 1 + x 2))) :
    (∫ t₁ in (x 1)..(x 2), ∫ t₀ in (x 0)..(x 1),
        (t₁ - t₀) * iteratedDerivWithin 2 f (Set.Icc (x 0 + x 1) (x 1 + x 2)) (t₀ + t₁)) =
      (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) *
        Lagrange.dividedDiff ![x 0 + x 1, x 0 + x 2, x 1 + x 2] f := by
  have hx_sm : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · exact hx01
    · exact hx12
  have hy_eq : yNodes x = ![x 0 + x 1, x 0 + x 2, x 1 + x 2] := by
    ext i
    fin_cases i
    · rw [yNodes_eq_sum_sub, Fin.sum_univ_three]; change x 0 + x 1 + x 2 - x 2 = x 0 + x 1; ring
    · rw [yNodes_eq_sum_sub, Fin.sum_univ_three]; change x 0 + x 1 + x 2 - x 1 = x 0 + x 2; ring
    · rw [yNodes_eq_sum_sub, Fin.sum_univ_three]; change x 0 + x 1 + x 2 - x 0 = x 1 + x 2; ring
  have hy0 : yNodes x 0 = x 0 + x 1 := by rw [hy_eq]; rfl
  have hy2 : yNodes x (Fin.last 2) = x 1 + x 2 := by rw [hy_eq]; rfl
  have hmain := rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord (n := 2) (by decide)
    hx_sm (by simpa only [hy0, hy2, Nat.cast_ofNat] using hf)
  rw [rectIntegral_succ, rectIntegral_succ, rectIntegral_zero] at hmain
  have hcons : ∀ t₀ t₁ : ℝ, Fin.cons t₀ (Fin.cons t₁ (0 : Fin 0 → ℝ)) = ![t₀, t₁] := fun t₀ t₁ ↦ by
    ext i; fin_cases i <;> rfl
  have hsum2 : ∀ t₀ t₁ : ℝ, sumCoord (![t₀, t₁] : Fin 2 → ℝ) = t₀ + t₁ := fun t₀ t₁ ↦ by
    simp [sumCoord_apply, Fin.sum_univ_two]
  have ha0 : (0 : Fin 2).castSucc = 0 := rfl
  have hb0 : (0 : Fin 2).succ = 1 := rfl
  have ha1 : Fin.tail (fun i : Fin 2 ↦ x i.castSucc) 0 = x 1 := rfl
  have hb1 : Fin.tail (fun i : Fin 2 ↦ x i.succ) 0 = x 2 := rfl
  simp_rw [hcons, vandermondeProd_fin_two, hsum2, hy0, hy2] at hmain
  rw [hy_eq, vandermondeProd_fin_three, ha0, hb0, ha1, hb1] at hmain
  exact hmain

/-- Explicit `n = 2` Vandermonde rectangle integral:
`∫_{x₁}^{x₂} ∫_{x₀}^{x₁} (t₁ - t₀) dt₀ dt₁ = (1/2)(x₁ - x₀)(x₂ - x₀)(x₂ - x₁)`. -/
theorem rectIntegral_vandermondeProd_n_two {x : Fin 3 → ℝ} (hx01 : x 0 < x 1) (hx12 : x 1 < x 2) :
    (∫ t₁ in (x 1)..(x 2), ∫ t₀ in (x 0)..(x 1), (t₁ - t₀)) =
      (1 / 2 : ℝ) * ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) := by
  have hx_sm : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · exact hx01
    · exact hx12
  have hcor := rectIntegral_vandermondeProd (n := 2) (by decide) hx_sm
  rw [rectIntegral_succ, rectIntegral_succ, rectIntegral_zero] at hcor
  have hcons : ∀ t₀ t₁ : ℝ, Fin.cons t₀ (Fin.cons t₁ (0 : Fin 0 → ℝ)) = ![t₀, t₁] := fun t₀ t₁ ↦ by
    ext i; fin_cases i <;> rfl
  have ha0 : (0 : Fin 2).castSucc = 0 := rfl
  have hb0 : (0 : Fin 2).succ = 1 := rfl
  have ha1 : Fin.tail (fun i : Fin 2 ↦ x i.castSucc) 0 = x 1 := rfl
  have hb1 : Fin.tail (fun i : Fin 2 ↦ x i.succ) 0 = x 2 := rfl
  simp_rw [hcons, vandermondeProd_fin_two] at hcor
  rw [vandermondeProd_fin_three, ha0, hb0, ha1, hb1] at hcor
  norm_num at hcor
  exact hcor

/-- Explicit `n = 2` divided-difference integral representation:
`[y₀, y₁, y₂]f = V(y)⁻¹ * ∫_{x₁}^{x₂} ∫_{x₀}^{x₁} (t₁ - t₀) f''(t₀ + t₁) dt₀ dt₁` with
`x₀ = (y₀ + y₁ - y₂)/2`, `x₁ = (y₀ - y₁ + y₂)/2`, `x₂ = (-y₀ + y₁ + y₂)/2`. -/
theorem dividedDiff_n_two_eq_integral {y : Fin 3 → ℝ} (hy01 : y 0 < y 1) (hy12 : y 1 < y 2)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc (y 0) (y 2))) :
    Lagrange.dividedDiff y f =
      ((y 1 - y 0) * (y 2 - y 0) * (y 2 - y 1))⁻¹ *
        ∫ t₁ in ((y 0 - y 1 + y 2) / 2)..((-y 0 + y 1 + y 2) / 2),
          ∫ t₀ in ((y 0 + y 1 - y 2) / 2)..((y 0 - y 1 + y 2) / 2),
            (t₁ - t₀) * iteratedDerivWithin 2 f (Set.Icc (y 0) (y 2)) (t₀ + t₁) := by
  have hy_sm : StrictMono y := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · exact hy01
    · exact hy12
  have hlast2 : Fin.last 2 = (2 : Fin 3) := rfl
  have hmain := dividedDiff_eq_inv_vandermondeProd_mul_rectIntegral (n := 2) (by decide) hy_sm
    (by simpa only [hlast2, Nat.cast_ofNat] using hf)
  have hrev0 : (0 : Fin 3).rev = 2 := rfl
  have hrev1 : (1 : Fin 3).rev = 1 := rfl
  have hrev2 : (2 : Fin 3).rev = 0 := rfl
  have hx0 : xNodesOfY y 0 = (y 0 + y 1 - y 2) / 2 := by
    rw [xNodesOfY_apply, Fin.sum_univ_three, hrev0]; norm_num; ring
  have hx1 : xNodesOfY y 1 = (y 0 - y 1 + y 2) / 2 := by
    rw [xNodesOfY_apply, Fin.sum_univ_three, hrev1]; norm_num; ring
  have hx2 : xNodesOfY y 2 = (-y 0 + y 1 + y 2) / 2 := by
    rw [xNodesOfY_apply, Fin.sum_univ_three, hrev2]; norm_num; ring
  rw [rectIntegral_succ, rectIntegral_succ, rectIntegral_zero] at hmain
  have hcons : ∀ t₀ t₁ : ℝ, Fin.cons t₀ (Fin.cons t₁ (0 : Fin 0 → ℝ)) = ![t₀, t₁] := fun t₀ t₁ ↦ by
    ext i; fin_cases i <;> rfl
  have hsum2 : ∀ t₀ t₁ : ℝ, sumCoord (![t₀, t₁] : Fin 2 → ℝ) = t₀ + t₁ := fun t₀ t₁ ↦ by
    simp [sumCoord_apply, Fin.sum_univ_two]
  have ha0 : (0 : Fin 2).castSucc = 0 := rfl
  have hb0 : (0 : Fin 2).succ = 1 := rfl
  have ha1 : Fin.tail (fun i : Fin 2 ↦ xNodesOfY y i.castSucc) 0 = xNodesOfY y 1 := rfl
  have hb1 : Fin.tail (fun i : Fin 2 ↦ xNodesOfY y i.succ) 0 = xNodesOfY y 2 := rfl
  simp_rw [hcons, vandermondeProd_fin_two, hsum2] at hmain
  rw [vandermondeProd_fin_three, ha0, hb0, ha1, hb1, hx0, hx1, hx2, hlast2] at hmain
  exact hmain

/-- Explicit `n = 2` non-vacuity witness with `x = ![0, 1, 3]` and `f(u) = u³`, verifying joint
consistency of the divided-difference integral identity hypotheses and `48 = 48`. -/
theorem ddid_nonvacuity_witness_n_two :
    let x : Fin 3 → ℝ := ![0, 1, 3]
    let f : ℝ → ℝ := fun u ↦ u ^ 3
    StrictMono x ∧
      ContDiffOn ℝ 2 f (Set.Icc (yNodes x 0) (yNodes x (Fin.last 2))) ∧
      rectIntegral (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)
        (fun t ↦ Lagrange.vandermondeProd t *
          iteratedDerivWithin 2 f (Set.Icc (yNodes x 0) (yNodes x (Fin.last 2))) (sumCoord t)) =
        48 ∧
      Lagrange.vandermondeProd x * Lagrange.dividedDiff (yNodes x) f = 48 := by
  intro x f
  have hx_sm : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [x]
  have hf_cd : ContDiffOn ℝ 2 f (Set.Icc (yNodes x 0) (yNodes x (Fin.last 2))) :=
    (contDiff_id.pow 3).contDiffOn
  have hy_eq : yNodes x = ![1, 3, 4] := by
    ext i
    fin_cases i
    · rw [yNodes_eq_sum_sub, Fin.sum_univ_three]; change x 0 + x 1 + x 2 - x 2 = 1; norm_num [x]
    · rw [yNodes_eq_sum_sub, Fin.sum_univ_three]; change x 0 + x 1 + x 2 - x 1 = 3; norm_num [x]
    · rw [yNodes_eq_sum_sub, Fin.sum_univ_three]; change x 0 + x 1 + x 2 - x 0 = 4; norm_num [x]
  have hV_val : Lagrange.vandermondeProd x = 6 := by
    rw [vandermondeProd_fin_three]
    norm_num [x]
  have hdd_val : Lagrange.dividedDiff (yNodes x) f = 8 := by
    rw [hy_eq, Lagrange.dividedDiff_apply, Fin.sum_univ_three]
    have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    simp only [h0, h1, h2]
    rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    norm_num [f]
  have hrhs : Lagrange.vandermondeProd x * Lagrange.dividedDiff (yNodes x) f = 48 := by
    rw [hV_val, hdd_val]
    norm_num
  have hlhs : rectIntegral (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)
      (fun t ↦ Lagrange.vandermondeProd t *
        iteratedDerivWithin 2 f (Set.Icc (yNodes x 0) (yNodes x (Fin.last 2))) (sumCoord t)) =
      48 := by
    rw [rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord (n := 2) (by decide) hx_sm
      hf_cd, hrhs]
  exact ⟨hx_sm, hf_cd, hlhs, hrhs⟩

/-- Explicit `n = 2` non-vacuity witness for the Section 2 divided-difference integral
representation with `y = ![1, 3, 4]` and `f(u) = u³`, verifying `xNodesOfY y = ![0, 1, 3]` and
`[1, 3, 4] f = 8`. -/
theorem dividedDiff_nonvacuity_witness_n_two :
    let y : Fin 3 → ℝ := ![1, 3, 4]
    let f : ℝ → ℝ := fun u ↦ u ^ 3
    StrictMono y ∧
      ContDiffOn ℝ 2 f (Set.Icc (y 0) (y (Fin.last 2))) ∧
      xNodesOfY y = ![0, 1, 3] ∧
      Lagrange.dividedDiff y f = 8 ∧
      (Lagrange.vandermondeProd y)⁻¹ *
        rectIntegral (fun i ↦ xNodesOfY y i.castSucc) (fun i ↦ xNodesOfY y i.succ)
          (fun t ↦ Lagrange.vandermondeProd t *
            iteratedDerivWithin 2 f (Set.Icc (y 0) (y (Fin.last 2))) (sumCoord t)) = 8 := by
  intro y f
  have hy_sm : StrictMono y := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [y]
  have hf_cd : ContDiffOn ℝ 2 f (Set.Icc (y 0) (y (Fin.last 2))) :=
    (contDiff_id.pow 3).contDiffOn
  have hx_eq : xNodesOfY y = ![0, 1, 3] := by
    ext i
    fin_cases i
    · rw [xNodesOfY_apply, Fin.sum_univ_three]
      change (y 0 + y 1 + y 2 - (2 : ℝ) * y 2) / (2 : ℝ) = 0
      norm_num [y]
    · rw [xNodesOfY_apply, Fin.sum_univ_three]
      change (y 0 + y 1 + y 2 - (2 : ℝ) * y 1) / (2 : ℝ) = 1
      norm_num [y]
    · rw [xNodesOfY_apply, Fin.sum_univ_three]
      change (y 0 + y 1 + y 2 - (2 : ℝ) * y 0) / (2 : ℝ) = 3
      norm_num [y]
  have hdd_val : Lagrange.dividedDiff y f = 8 := by
    rw [Lagrange.dividedDiff_apply, Fin.sum_univ_three]
    have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    simp only [h0, h1, h2]
    rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    norm_num [y, f]
  have hrhs := (dividedDiff_eq_inv_vandermondeProd_mul_rectIntegral (n := 2) (by decide)
    hy_sm hf_cd).symm.trans hdd_val
  exact ⟨hy_sm, hf_cd, hx_eq, hdd_val, hrhs⟩

end MainIdentity

end Papers.arxiv_2603_18867
