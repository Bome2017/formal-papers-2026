module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pahan Dewasurendra, Subhashini
   Jayawardhana, "Self-Bounding Regret Matching+ in Potential Games and Product-Simplex
   Optimization", arXiv:2608.17417, https://arxiv.org/abs/2608.17417. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2608_17417.SmoothSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic

/-!
# Cyclic Block RM+ for Smooth Optimization over Products of Simplices

This module formalizes Section 3.2 (`sec:product`) and Appendix D (`app:product`) of
`arXiv:2608.17417`:

* `ProductSpace`, `productSimplex`, `productRange`, `productKKTGap`: Euclidean product space
  `∏_{i=1}^n ℝ^{m_i}`, product simplex `𝒳 = ∏_{i=1}^n Δ_{m_i}`, range `Δ_f`, and product KKT
  gap `Gap_Π(x) = max_{y ∈ 𝒳} ⟨y - x, ∇ f(x)⟩` (`eq:productgap`).
* `activeBlock`, `blockFirstPosNorm`, `trajectoryDelta`: cyclic activation indexing and the
  trajectory-dependent positive-state lower bound `δ ∈ (0, 1]` (also reused in `PotentialGames`).
* `rmPlus_strategy_l1Norm_diff_le_of_delta`: universal movement bound
  `‖x' - x‖₁ ≤ (2 √m / δ) ‖q‖₂` covering nonzero states, leaving the origin, and staying at `0`
  (`eq:productnormalization`, also reused in `PotentialGames`).
* `cyclic_product_simplex_optimization` (**Theorem 5**, `thm:product`, Equations
  `eq:productconstants1`–`eq:productconstants3`, `eq:productrate`, `eq:endpointtransfer`):
  uniform block state bounds `‖r_i‖₂ ≤ M_i`, global squared path budget `∑_{k ≥ 1} S_k ≤ Q`,
  common-endpoint transfer `Gap_Π(x^k) ≤ C_Π √S_k`, `O(ε^{-2})` cycle complexity, and
  asymptotic convergence `Gap_Π(x^k) → 0`.
-/

public section

namespace Papers.arxiv_2608_17417

open Finset Filter Cslib.GameTheory
open scoped RealInnerProductSpace Topology

section CyclicIndexingAndDelta

/-- Active block index `t mod n` at activation `t` in cyclic order `0, 1, ..., n - 1`. -/
def activeBlock (n : ℕ) [NeZero n] (t : ℕ) : Fin n :=
  ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩

/-- At activation `k * n + i`, the active block is `i`. -/
theorem activeBlock_mul_add {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    activeBlock n (k * n + i.val) = i := by
  ext
  simp [activeBlock, Nat.mod_eq_of_lt i.isLt]

/-- Decomposition of a sum over `K` full cycles (`K * n` activations) into cycles and blocks. -/
theorem sum_range_mul_eq_sum_cycles {n : ℕ} (g : ℕ → ℝ) (K : ℕ) :
    ∑ t ∈ range (K * n), g t = ∑ k ∈ range K, ∑ i : Fin n, g (k * n + i.val) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ,
      Fin.sum_univ_eq_sum_range (fun j ↦ g (K * n + j))]

/-- First positive value of a nonnegative norm sequence `R : ℕ → ℝ` (defaulting to `1` if
`R k = 0` for all `k`). -/
noncomputable def blockFirstPosNorm (R : ℕ → ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ k, 0 < R k then R (Nat.find h) else 1

/-- `blockFirstPosNorm R` is always strictly positive. -/
theorem blockFirstPosNorm_pos (R : ℕ → ℝ) : 0 < blockFirstPosNorm R := by
  unfold blockFirstPosNorm
  split_ifs with h
  · exact Nat.find_spec h
  · exact zero_lt_one

/-- If `R` is monotone and `0 < R k`, then `blockFirstPosNorm R ≤ R k`. -/
theorem blockFirstPosNorm_le_of_pos {R : ℕ → ℝ} (hmono : Monotone R) {k : ℕ} (hk : 0 < R k) :
    blockFirstPosNorm R ≤ R k := by
  unfold blockFirstPosNorm
  have hex : ∃ j, 0 < R j := ⟨k, hk⟩
  rw [dite_eq_left hex]
  exact hmono (Nat.find_min' hex hk)

/-- Trajectory-dependent positive-state lower bound `δ` from Theorems 5 and 9: the minimum of `1`,
every positive initial state norm, and every first positive state norm of a zero-initialized
block that ever leaves the origin (omitting blocks that remain at `0` forever). -/
noncomputable def trajectoryDelta {n : ℕ} [NeZero n] (R : Fin n → ℕ → ℝ) : ℝ :=
  min 1 (univ.inf' (univ_nonempty (α := Fin n)) fun i ↦ blockFirstPosNorm (R i))

/-- `0 < trajectoryDelta R` always. -/
theorem trajectoryDelta_pos {n : ℕ} [NeZero n] (R : Fin n → ℕ → ℝ) :
    0 < trajectoryDelta R := by
  unfold trajectoryDelta
  refine lt_min zero_lt_one ?_
  rw [lt_inf'_iff]
  intro i _
  exact blockFirstPosNorm_pos (R i)

/-- `trajectoryDelta R ≤ 1` always. -/
theorem trajectoryDelta_le_one {n : ℕ} [NeZero n] (R : Fin n → ℕ → ℝ) :
    trajectoryDelta R ≤ 1 :=
  min_le_left _ _

/-- For any block `i` with monotone norms `R i`, every positive state norm satisfies `δ ≤ R i k`. -/
theorem trajectoryDelta_le_of_pos {n : ℕ} [NeZero n] {R : Fin n → ℕ → ℝ} {i : Fin n}
    (hmono : Monotone (R i)) {k : ℕ} (hk : 0 < R i k) :
    trajectoryDelta R ≤ R i k := by
  calc trajectoryDelta R
      ≤ univ.inf' univ_nonempty (fun j ↦ blockFirstPosNorm (R j)) := min_le_right _ _
    _ ≤ blockFirstPosNorm (R i) := inf'_le _ (mem_univ i)
    _ ≤ R i k := blockFirstPosNorm_le_of_pos hmono hk

/-- **Strategy movement bound (`eq:productnormalization`, Appendix D & Appendix E)**:
for a single RM+ step on `ι`, if `0 < δ` bounds every nonzero pre- and post-state Euclidean norm
below, then `‖x' - x‖₁ ≤ (2 √m / δ) ‖q‖₂` (and hence `‖x' - x‖₂ ≤ (2 √m / δ) ‖q‖₂`). -/
theorem rmPlus_strategy_l1Norm_diff_le_of_delta {ι : Type*} [Fintype ι] {r x u : ι → ℝ}
    (h : IsConsistentRegretState r x) {δ : ℝ} (hδpos : 0 < δ)
    (hpos_r : r ≠ 0 → δ ≤ l2Norm r)
    (hpos_r' : rmPlusNextState r x u ≠ 0 → δ ≤ l2Norm (rmPlusNextState r x u)) :
    l1Norm (rmPlusNextStrategy r x u - x) ≤
      2 * Real.sqrt (Fintype.card ι : ℝ) / δ * l2Norm (rmPlusStepIncrement r x u) := by
  set r' := rmPlusNextState r x u
  set x' := rmPlusNextStrategy r x u
  set q := rmPlusStepIncrement r x u
  set m := Fintype.card ι
  have hm_pos : 0 < m := Fintype.card_pos_iff.2 (let ⟨a, _⟩ := h.isMixedStrategy.exists_pos; ⟨a⟩)
  by_cases hr'0 : r' = 0
  · have hx' : x' = x := rmPlusNextStrategy_of_eq_zero hr'0
    rw [hx', sub_self, l1Norm_zero]
    have : 0 ≤ l2Norm q := l2Norm_nonneg q
    positivity
  · by_cases hr0 : r = 0
    · -- Leaving the origin: `q = r'`, `‖q‖₂ ≥ δ`, and `‖x' - x‖₁ ≤ 2 ≤ 2 √m`.
      have hq_eq : q = r' := by
        funext a
        dsimp only [q]
        rw [rmPlusStepIncrement_apply]
        change r' a - r a = r' a
        rw [hr0, Pi.zero_apply, sub_zero]
      have hq_ge : δ ≤ l2Norm q := hq_eq ▸ hpos_r' hr'0
      have hx'_mix := isMixedStrategy_rmPlusNextStrategy r h.isMixedStrategy u
      have hx_diff : l1Norm (x' - x) ≤ 2 := by
        have htri : l1Norm (x' - x) ≤ l1Norm x' + l1Norm (-x) := by
          simpa [sub_eq_add_neg] using l1Norm_add_le x' (-x)
        have hneg : l1Norm (-x) = l1Norm x := by
          rw [l1Norm_eq_sum, l1Norm_eq_sum]
          exact sum_congr rfl fun a _ ↦ abs_neg (x a)
        rw [hneg, l1Norm_of_nonneg hx'_mix.nonneg, l1Norm_of_nonneg h.isMixedStrategy.nonneg,
          hx'_mix.sum_eq_one, h.isMixedStrategy.sum_eq_one] at htri
        linarith
      have hsqrt_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
        exact_mod_cast hm_pos
      have h1_le : 1 ≤ l2Norm q / δ := (one_le_div hδpos).2 hq_ge
      calc l1Norm (x' - x)
          ≤ 2 := hx_diff
        _ ≤ 2 * Real.sqrt (m : ℝ) := by linarith
        _ = 2 * Real.sqrt (m : ℝ) * 1 := (mul_one _).symm
        _ ≤ 2 * Real.sqrt (m : ℝ) * (l2Norm q / δ) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = 2 * Real.sqrt (m : ℝ) / δ * l2Norm q := by ring
    · -- Both states are nonzero: `s, s' ≥ δ`, apply `eq:normlip`.
      have hs_ge : δ ≤ ∑ a, r a := by
        rw [← l1Norm_of_nonneg h.nonneg]
        exact (hpos_r hr0).trans (l2Norm_le_l1Norm r)
      have hs'_ge : δ ≤ ∑ a, r' a := by
        rw [← l1Norm_of_nonneg (rmPlusNextState_nonneg r x u)]
        exact (hpos_r' hr'0).trans (l2Norm_le_l1Norm r')
      have hs_pos : 0 < ∑ a, r a := lt_of_lt_of_le hδpos hs_ge
      have hs'_pos : 0 < ∑ a, r' a := lt_of_lt_of_le hδpos hs'_ge
      have hinv1 : (∑ a, r a)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδpos hs_ge
      have hinv2 : (∑ a, r' a)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδpos hs'_ge
      have hq_eq : r' - r = q := funext fun a ↦ (rmPlusStepIncrement_apply r x u a).symm
      have hx_eq : x = (∑ a, r a)⁻¹ • r := h.eq_normalize hr0
      have hx'_eq : x' = (∑ a, r' a)⁻¹ • r' := rmPlusNextStrategy_of_ne_zero hr'0
      calc l1Norm (x' - x)
          = l1Norm (x - x') := l1Norm_sub_comm _ _
        _ ≤ l1Norm (r - r') * ((∑ a, r a)⁻¹ + (∑ a, r' a)⁻¹) := by
            rw [hx_eq, hx'_eq]
            exact l1Norm_normalize_sub_le h.nonneg (rmPlusNextState_nonneg r x u) hs_pos hs'_pos
        _ = l1Norm q * ((∑ a, r a)⁻¹ + (∑ a, r' a)⁻¹) := by rw [l1Norm_sub_comm r r', hq_eq]
        _ ≤ l1Norm q * (δ⁻¹ + δ⁻¹) :=
            mul_le_mul_of_nonneg_left (add_le_add hinv1 hinv2) (l1Norm_nonneg q)
        _ ≤ (Real.sqrt (m : ℝ) * l2Norm q) * (δ⁻¹ + δ⁻¹) :=
            mul_le_mul_of_nonneg_right (l1Norm_le_sqrt_card_mul_l2Norm q) (by positivity)
        _ = 2 * Real.sqrt (m : ℝ) / δ * l2Norm q := by ring

end CyclicIndexingAndDelta

section ProductSimplexSpace

section ProductBasic

variable {n : ℕ} {S : Fin n → Type*}

/-- Euclidean product space `∏_{i=1}^n ℝ^{m_i}` with the `L²` product inner product. -/
abbrev ProductSpace (S : Fin n → Type*) :=
  PiLp 2 (fun i : Fin n ↦ EuclideanSpace ℝ (S i))

/-- Construct an element of `ProductSpace S` from block coordinate vectors `x : ∀ i, S i → ℝ`. -/
def mkProductSpace (x : ∀ i, S i → ℝ) : ProductSpace S :=
  WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (x i))

/-- Extract block `i`'s coordinate vector from `x : ProductSpace S`. -/
def blockOfProduct (x : ProductSpace S) (i : Fin n) : S i → ℝ :=
  (x.ofLp i).ofLp

/-- Round-trip identity `blockOfProduct (mkProductSpace x) i = x i`. -/
theorem blockOfProduct_mkProductSpace (x : ∀ i, S i → ℝ) (i : Fin n) :
    blockOfProduct (mkProductSpace x) i = x i := by
  rfl

/-- Coordinate formula for `blockOfProduct`. -/
theorem blockOfProduct_apply (x : ProductSpace S) (i : Fin n) (a : S i) :
    blockOfProduct x i a = (x.ofLp i).ofLp a := by
  rfl

end ProductBasic

variable {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)]

/-- Squared Euclidean norm on `ProductSpace S` decomposes as the sum of squared block `ℓ₂` norms.
-/
theorem norm_sq_mkProductSpace_sub (x y : ∀ i, S i → ℝ) :
    ‖mkProductSpace x - mkProductSpace y‖ ^ 2 = ∑ i : Fin n, l2Norm (x i - y i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [l2Norm_eq_euclideanNorm]
  rfl

/-- Inner product on `ProductSpace S` decomposes as the double sum over blocks and actions. -/
theorem inner_mkProductSpace (x y : ProductSpace S) :
    ⟪x, y⟫ = ∑ i : Fin n, ∑ a : S i, blockOfProduct x i a * blockOfProduct y i a := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  change blockOfProduct y i a * blockOfProduct x i a = _
  ring

/-- The product of simplices `𝒳 = ∏_{i=1}^n Δ_{m_i}` inside `ProductSpace S`. -/
def productSimplex (S : Fin n → Type*) [∀ i, Fintype (S i)] : Set (ProductSpace S) :=
  { x | ∀ i, IsMixedStrategy (blockOfProduct x i) }

/-- Membership characterization for `productSimplex`. -/
theorem mem_productSimplex_iff {x : ProductSpace S} :
    x ∈ productSimplex S ↔ ∀ i, IsMixedStrategy (blockOfProduct x i) :=
  Iff.rfl

/-- `productSimplex S` is convex. -/
theorem convex_productSimplex : Convex ℝ (productSimplex S) := by
  intro x hx y hy a b ha hb hab i
  have hxi : (x.ofLp i) ∈ simplexSet (S i) := mem_simplexSet_iff.2 (hx i)
  have hyi : (y.ofLp i) ∈ simplexSet (S i) := mem_simplexSet_iff.2 (hy i)
  exact mem_simplexSet_iff.1 (convex_simplexSet hxi hyi ha hb hab)

/-- `productSimplex S` is closed in `ProductSpace S`. -/
theorem isClosed_productSimplex : IsClosed (productSimplex S) := by
  have h : productSimplex S =
      ⋂ i : Fin n, (fun x : ProductSpace S ↦ x.ofLp i) ⁻¹' simplexSet (S i) := by
    ext x
    simp only [productSimplex, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
      mem_simplexSet_iff, blockOfProduct]
  rw [h]
  refine isClosed_iInter fun i ↦ isClosed_simplexSet.preimage ?_
  exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun j : Fin n ↦ EuclideanSpace ℝ (S j)))

/-- `productSimplex S` is bounded (contained in the closed ball of radius `√n`). -/
theorem productSimplex_subset_closedBall :
    productSimplex S ⊆ Metric.closedBall (0 : ProductSpace S) (Real.sqrt (n : ℝ)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (n : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin n, ‖x.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) ^ 2 := sum_le_sum fun i _ ↦ by
          have hi : ‖x.ofLp i‖ ≤ 1 := by
            have := simplexSet_subset_closedBall (mem_simplexSet_iff.2 (hx i))
            simpa [Metric.mem_closedBall, dist_zero_right] using this
          exact pow_le_pow_left₀ (norm_nonneg _) hi 2
      _ = (n : ℝ) := by simp
  rw [← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

/-- `productSimplex S` is compact in `ProductSpace S`. -/
theorem isCompact_productSimplex : IsCompact (productSimplex S) :=
  (isCompact_closedBall (0 : ProductSpace S) (Real.sqrt (n : ℝ))).of_isClosed_subset
    isClosed_productSimplex productSimplex_subset_closedBall

/-- `productSimplex S` is nonempty whenever each action set `S i` is nonempty. -/
theorem nonempty_productSimplex [∀ i, Nonempty (S i)] : (productSimplex S).Nonempty := by
  classical
  exact ⟨mkProductSpace (fun i ↦ Pi.single (Classical.arbitrary (S i)) 1),
    fun i ↦ isMixedStrategy_single _⟩

/-- The objective range `Δ_f = sup_{x ∈ 𝒳} f(x) - inf_{x ∈ 𝒳} f(x)` on `productSimplex S`. -/
noncomputable def productRange (f : ProductSpace S → ℝ) : ℝ :=
  sSup (f '' productSimplex S) - sInf (f '' productSimplex S)

/-- Attainment of the maximum and minimum of a continuous objective on `productSimplex S`. -/
theorem exists_max_min_on_productSimplex [∀ i, Nonempty (S i)] {f : ProductSpace S → ℝ}
    (hf : ContinuousOn f (productSimplex S)) :
    ∃ xMax ∈ productSimplex S, ∃ xMin ∈ productSimplex S,
      (∀ x ∈ productSimplex S, f x ≤ f xMax) ∧
      (∀ x ∈ productSimplex S, f xMin ≤ f x) ∧
      productRange f = f xMax - f xMin := by
  obtain ⟨xMax, hxMax, hMax⟩ := isCompact_productSimplex.exists_isMaxOn nonempty_productSimplex hf
  obtain ⟨xMin, hxMin, hMin⟩ := isCompact_productSimplex.exists_isMinOn nonempty_productSimplex hf
  have hsup : sSup (f '' productSimplex S) = f xMax :=
    IsGreatest.csSup_eq ⟨⟨xMax, hxMax, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hMax hx⟩
  have hinf : sInf (f '' productSimplex S) = f xMin :=
    IsLeast.csInf_eq ⟨⟨xMin, hxMin, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hMin hx⟩
  exact ⟨xMax, hxMax, xMin, hxMin, fun x hx ↦ hMax hx, fun x hx ↦ hMin hx,
    by rw [productRange, hsup, hinf]⟩

/-- Any two points in `productSimplex S` satisfy `f y - f x ≤ productRange f`. -/
theorem sub_le_productRange [∀ i, Nonempty (S i)] {f : ProductSpace S → ℝ}
    (hf : ContinuousOn f (productSimplex S)) {x y : ProductSpace S}
    (hx : x ∈ productSimplex S) (hy : y ∈ productSimplex S) :
    f y - f x ≤ productRange f := by
  obtain ⟨xMax, -, xMin, -, hMax, hMin, hR⟩ := exists_max_min_on_productSimplex hf
  rw [hR]
  linarith [hMax y hy, hMin x hx]

/-- `productRange f` is nonnegative. -/
theorem productRange_nonneg [∀ i, Nonempty (S i)] {f : ProductSpace S → ℝ}
    (hf : ContinuousOn f (productSimplex S)) : 0 ≤ productRange f := by
  obtain ⟨x, hx⟩ := nonempty_productSimplex (S := S)
  linarith [sub_le_productRange hf hx hx]

/-- The product KKT gap `Gap_Π(x) = ∑_i (max_a ∇_i f(x)[a] - ⟨x_i, ∇_i f(x)⟩)`
(Equation `eq:productgap`). -/
noncomputable def productKKTGap (f : ProductSpace S → ℝ) (x : ProductSpace S) : ℝ :=
  ∑ i : Fin n, simplexGapOfUtility (blockOfProduct x i) (blockOfProduct (gradient f x) i)

/-- Nonnegativity of `productKKTGap f x` for `x ∈ productSimplex S`. -/
theorem productKKTGap_nonneg (f : ProductSpace S → ℝ) {x : ProductSpace S}
    (hx : x ∈ productSimplex S) : 0 ≤ productKKTGap f x :=
  sum_nonneg fun i _ ↦ simplexGapOfUtility_nonneg (mem_productSimplex_iff.1 hx i) _

/-- Equation `eq:productgap`: `productKKTGap f x = sup_{y ∈ 𝒳} ⟨y - x, ∇ f(x)⟩`. -/
theorem productKKTGap_eq_sSup [∀ i, Nonempty (S i)] (f : ProductSpace S → ℝ)
    (x : ProductSpace S) :
    productKKTGap f x = sSup ((fun y ↦ ⟪y - x, gradient f x⟫) '' productSimplex S) := by
  classical
  have hmax : ∀ i : Fin n, ∃ a₀ : S i, ∀ a : S i,
      blockOfProduct (gradient f x) i a ≤ blockOfProduct (gradient f x) i a₀ := by
    intro i
    obtain ⟨a₀, -, ha₀⟩ := exists_max_image univ (blockOfProduct (gradient f x) i) univ_nonempty
    exact ⟨a₀, fun a ↦ ha₀ a (mem_univ a)⟩
  choose aMax haMax using hmax
  have hgap_i : ∀ i : Fin n,
      simplexGapOfUtility (blockOfProduct x i) (blockOfProduct (gradient f x) i) =
        blockOfProduct (gradient f x) i (aMax i) -
          ∑ a : S i, blockOfProduct x i a * blockOfProduct (gradient f x) i a := by
    intro i
    rw [simplexGapOfUtility_eq_sup'_sub]
    have hsup : univ.sup' univ_nonempty (blockOfProduct (gradient f x) i) =
        blockOfProduct (gradient f x) i (aMax i) :=
      le_antisymm (sup'_le _ _ fun a _ ↦ haMax i a) (le_sup' _ (mem_univ (aMax i)))
    rw [hsup]
  have hinner : ∀ y : ProductSpace S,
      ⟪y - x, gradient f x⟫ =
        ∑ i : Fin n, ((∑ a : S i, blockOfProduct y i a * blockOfProduct (gradient f x) i a) -
          ∑ a : S i, blockOfProduct x i a * blockOfProduct (gradient f x) i a) := by
    intro y
    rw [inner_mkProductSpace]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    change (blockOfProduct y i a - blockOfProduct x i a) * blockOfProduct (gradient f x) i a = _
    ring
  symm
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨mkProductSpace (fun i ↦ Pi.single (aMax i) 1),
      mem_productSimplex_iff.2 fun i ↦ isMixedStrategy_single (aMax i), ?_⟩
    dsimp only
    rw [hinner, productKKTGap]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hgap_i i]
    have hsingle : ∑ a : S i,
        blockOfProduct (mkProductSpace (fun j ↦ Pi.single (aMax j) (1 : ℝ))) i a *
          blockOfProduct (gradient f x) i a = blockOfProduct (gradient f x) i (aMax i) := by
      rw [sum_eq_single (aMax i)]
      · simp [blockOfProduct_mkProductSpace]
      · intro b _ hb; simp [blockOfProduct_mkProductSpace, Pi.single_eq_of_ne hb]
      · intro h; exact absurd (mem_univ (aMax i)) h
    rw [hsingle]
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [hinner, productKKTGap]
    refine sum_le_sum fun i _ ↦ ?_
    rw [hgap_i i]
    have hle : ∑ a : S i, blockOfProduct y i a * blockOfProduct (gradient f x) i a ≤
        blockOfProduct (gradient f x) i (aMax i) :=
      (mem_productSimplex_iff.1 hy i).dotProduct_le_of_forall_le (haMax i)
    linarith

end ProductSimplexSpace

section CyclicBlockRMPlus

variable {n : ℕ} [NeZero n] {S : Fin n → Type*} [∀ i, Fintype (S i)]

/-- Activation-indexed cyclic block RM+ trajectory on `ProductSpace S`:
at activation `t`, block `i = activeBlock n t` observes `∇_i f(x^t)` and executes one RM+ update
while all other blocks remain unchanged. End of cycle `k` is activation `k * n`. -/
noncomputable def cyclicBlockIter (f : ProductSpace S → ℝ)
    (r₀ x₀ : ∀ i, S i → ℝ) : ℕ → (∀ i, S i → ℝ) × (∀ i, S i → ℝ)
  | 0 => (r₀, x₀)
  | t + 1 =>
    let p := cyclicBlockIter f r₀ x₀ t
    let i := activeBlock n t
    let u := blockOfProduct (gradient f (mkProductSpace p.2)) i
    (Function.update p.1 i (rmPlusNextState (p.1 i) (p.2 i) u),
      Function.update p.2 i (rmPlusNextStrategy (p.1 i) (p.2 i) u))

/-- Block regret states at activation `t`. -/
noncomputable def cyclicBlockState (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (t : ℕ) : ∀ i, S i → ℝ :=
  (cyclicBlockIter f r₀ x₀ t).1

/-- Block strategy profile at activation `t`. -/
noncomputable def cyclicBlockProfile (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (t : ℕ) : ∀ i, S i → ℝ :=
  (cyclicBlockIter f r₀ x₀ t).2

/-- Strategy profile at the end of cycle `k` (`k = 0` is the initial profile `x₀`). -/
noncomputable def cyclicEndProfile (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) : ProductSpace S :=
  mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n))

/-- Utility vector observed by block `i` during cycle `k` (at activation `k * n + i`). -/
noncomputable def cyclicBlockUtility (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) : S i → ℝ :=
  blockOfProduct (gradient f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) i

/-- State increment `q_{i,k}` of block `i` during cycle `k` (0-indexed: cycle `k` maps `x^k` to
`x^{k+1}`). -/
noncomputable def cyclicBlockIncrement (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) : S i → ℝ :=
  rmPlusStepIncrement
    (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
    (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
    (cyclicBlockUtility f r₀ x₀ k i)

/-- Forward gain `D_{i,k}` of block `i` during cycle `k`. -/
noncomputable def cyclicBlockForwardGain (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) : ℝ :=
  rmPlusForwardGain
    (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
    (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
    (cyclicBlockUtility f r₀ x₀ k i)

/-- Total squared state motion `S_k = ∑_i ‖q_{i,k}‖₂^2` in cycle `k`. -/
noncomputable def cyclicCycleSqMotion (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) : ℝ :=
  ∑ i : Fin n, l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2

/-- Trajectory-dependent `δ` for cyclic block RM+ (defined on cycle-end Euclidean norms). -/
noncomputable def cyclicDelta (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ) : ℝ :=
  trajectoryDelta (fun i k ↦ l2Norm (cyclicBlockState f r₀ x₀ (k * n) i))

/-- Non-active blocks are unchanged by activation `t`. -/
theorem cyclicBlock_unchanged_of_ne (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (t : ℕ) {j : Fin n} (hj : j ≠ activeBlock n t) :
    cyclicBlockState f r₀ x₀ (t + 1) j = cyclicBlockState f r₀ x₀ t j ∧
      cyclicBlockProfile f r₀ x₀ (t + 1) j = cyclicBlockProfile f r₀ x₀ t j := by
  exact ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _⟩

/-- Active block `i = activeBlock n t` performs one RM+ step at activation `t`. -/
theorem cyclicBlock_active_step (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ) (t : ℕ) :
    let i := activeBlock n t
    let u := blockOfProduct (gradient f (mkProductSpace (cyclicBlockProfile f r₀ x₀ t))) i
    cyclicBlockState f r₀ x₀ (t + 1) i =
        rmPlusNextState (cyclicBlockState f r₀ x₀ t i) (cyclicBlockProfile f r₀ x₀ t i) u ∧
      cyclicBlockProfile f r₀ x₀ (t + 1) i =
        rmPlusNextStrategy (cyclicBlockState f r₀ x₀ t i) (cyclicBlockProfile f r₀ x₀ t i) u := by
  exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩

/-- Every block remains in a consistent RM+ state at every activation `t`. -/
theorem isConsistentRegretState_cyclicBlock (f : ProductSpace S → ℝ) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (t : ℕ) (i : Fin n) :
    IsConsistentRegretState (cyclicBlockState f r₀ x₀ t i) (cyclicBlockProfile f r₀ x₀ t i) := by
  induction t generalizing i with
  | zero => exact h₀ i
  | succ t ih =>
    by_cases hact : i = activeBlock n t
    · subst hact
      have hstep := cyclicBlock_active_step f r₀ x₀ t
      rw [hstep.1, hstep.2]
      exact isConsistentRegretState_next (ih _) _
    · have hunc := cyclicBlock_unchanged_of_ne f r₀ x₀ t hact
      rw [hunc.1, hunc.2]
      exact ih i

/-- Before block `i` activates in cycle `k` (`j ≤ i`), block `i` has not moved since `k * n`. -/
theorem cyclicBlock_eq_start_of_le (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) {j : ℕ} (hj : j ≤ i.val) :
    cyclicBlockState f r₀ x₀ (k * n + j) i = cyclicBlockState f r₀ x₀ (k * n) i ∧
      cyclicBlockProfile f r₀ x₀ (k * n + j) i = cyclicBlockProfile f r₀ x₀ (k * n) i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : j < n := lt_of_lt_of_le (by omega) i.isLt.le
    have hne : i ≠ activeBlock n (k * n + j) := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [activeBlock, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt] at hval
      omega
    have hunc := cyclicBlock_unchanged_of_ne f r₀ x₀ (k * n + j) hne
    have hprev := ih (by omega)
    exact ⟨by rw [← Nat.add_assoc, hunc.1, hprev.1], by rw [← Nat.add_assoc, hunc.2, hprev.2]⟩

/-- After block `i` activates in cycle `k` (`i < j ≤ n`), block `i` stays at its post-update
state `k * n + i + 1` through the end of cycle `k`. -/
theorem cyclicBlock_eq_post_of_gt (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) {j : ℕ} (hgt : i.val < j) (hle : j ≤ n) :
    cyclicBlockState f r₀ x₀ (k * n + j) i = cyclicBlockState f r₀ x₀ (k * n + i.val + 1) i ∧
      cyclicBlockProfile f r₀ x₀ (k * n + j) i =
        cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hgt
  clear hgt
  induction d with
  | zero => simp [Nat.add_assoc]
  | succ d ih =>
    have hlt : d + i.val + 1 < n := by omega
    have hne : i ≠ activeBlock n (k * n + (d + i.val + 1)) := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [activeBlock, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt] at hval
      omega
    have hunc := cyclicBlock_unchanged_of_ne f r₀ x₀ (k * n + (d + i.val + 1)) hne
    have hprev := ih (by omega)
    have hassoc : k * n + (d + 1 + (i.val + 1)) = k * n + (d + i.val + 1) + 1 := by omega
    rw [hassoc]
    have hprev_eq : d + (i.val + 1) = d + i.val + 1 := by omega
    rw [hprev_eq] at hprev
    exact ⟨hunc.1.trans hprev.1, hunc.2.trans hprev.2⟩

/-- Cycle-to-cycle transition of block `i`: its cycle-end sequence `(k ↦ (r_{k*n} i, x_{k*n} i))`
evolves by exact one-step RM+ updates with utility `cyclicBlockUtility f r₀ x₀ k i`. -/
theorem cyclicBlock_cycle_transition (f : ProductSpace S → ℝ) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) :
    cyclicBlockState f r₀ x₀ ((k + 1) * n) i =
        rmPlusNextState (cyclicBlockState f r₀ x₀ (k * n) i)
          (cyclicBlockProfile f r₀ x₀ (k * n) i) (cyclicBlockUtility f r₀ x₀ k i) ∧
      cyclicBlockProfile f r₀ x₀ ((k + 1) * n) i =
        rmPlusNextStrategy (cyclicBlockState f r₀ x₀ (k * n) i)
          (cyclicBlockProfile f r₀ x₀ (k * n) i) (cyclicBlockUtility f r₀ x₀ k i) := by
  have hpre := cyclicBlock_eq_start_of_le f r₀ x₀ k i le_rfl
  have hpost := cyclicBlock_eq_post_of_gt f r₀ x₀ k i i.isLt le_rfl
  have hact := cyclicBlock_active_step f r₀ x₀ (k * n + i.val)
  have hab : activeBlock n (k * n + i.val) = i := activeBlock_mul_add k i
  rw [hab] at hact
  rw [Nat.succ_mul, hpost.1, hpost.2, hact.1, hact.2, hpre.1, hpre.2]
  exact ⟨rfl, rfl⟩

/-- Monotonicity of block `i`'s Euclidean state norm across cycles. -/
theorem cyclicBlock_l2Norm_mono (f : ProductSpace S → ℝ) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (i : Fin n) :
    Monotone (fun k ↦ l2Norm (cyclicBlockState f r₀ x₀ (k * n) i)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [(cyclicBlock_cycle_transition f r₀ x₀ k i).1]
  exact rmPlus_l2Norm_le_next (isConsistentRegretState_cyclicBlock f h₀ (k * n) i) _

/-- Constants `H_i, A, E, J_i, M_i, W, Q, C_Π` from Equations
`eq:productconstants1`–`eq:productconstants3`. -/
noncomputable def productMaxCard (S : Fin n → Type*) [∀ i, Fintype (S i)] : ℕ :=
  univ.sup' univ_nonempty fun i : Fin n ↦ Fintype.card (S i)

/-- Every block cardinality is at most `productMaxCard S`. -/
theorem le_productMaxCard (S : Fin n → Type*) [∀ i, Fintype (S i)] (i : Fin n) :
    Fintype.card (S i) ≤ productMaxCard S :=
  le_sup' (fun j : Fin n ↦ Fintype.card (S j)) (mem_univ i)

/-- `A = ∑_i m_i H_i^2` (Equation `eq:productconstants1`). -/
noncomputable def productLowMotionSum (S : Fin n → Type*) [∀ i, Fintype (S i)] (G L : ℝ) : ℝ :=
  ∑ i : Fin n, (Fintype.card (S i) : ℝ) * smoothThreshold (Fintype.card (S i)) G L ^ 2

/-- `E = 2 L A / δ^2` (Equation `eq:productconstants1`). -/
noncomputable def productLowLoss (S : Fin n → Type*) [∀ i, Fintype (S i)] (G L δ : ℝ) : ℝ :=
  2 * L * productLowMotionSum S G L / δ ^ 2

/-- `M_i = max {‖r_i^0‖₂, H_i} + 2 √(m_i - 1) (Δ_f + E)` (Equation `eq:productconstants2`). -/
noncomputable def productBlockStateBound (S : Fin n → Type*) [∀ i, Fintype (S i)]
    (r₀ : ∀ i, S i → ℝ) (G L Δ δ : ℝ) (i : Fin n) : ℝ :=
  max (l2Norm (r₀ i)) (smoothThreshold (Fintype.card (S i)) G L) +
    2 * Real.sqrt (Fintype.card (S i) - 1 : ℕ) * (Δ + productLowLoss S G L δ)

/-- `W = max_i √(m_i) M_i` (Equation `eq:productconstants3`). -/
noncomputable def productMaxL1Bound (S : Fin n → Type*) [∀ i, Fintype (S i)]
    (r₀ : ∀ i, S i → ℝ) (G L Δ δ : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i : Fin n ↦
    Real.sqrt (Fintype.card (S i) : ℝ) * productBlockStateBound S r₀ G L Δ δ i

/-- `Q = ∑_i H_i^2 + 2 W (Δ_f + E)` (Equation `eq:productconstants3`). -/
noncomputable def productPathBudget (S : Fin n → Type*) [∀ i, Fintype (S i)]
    (r₀ : ∀ i, S i → ℝ) (G L Δ δ : ℝ) : ℝ :=
  (∑ i : Fin n, smoothThreshold (Fintype.card (S i)) G L ^ 2) +
    2 * productMaxL1Bound S r₀ G L Δ δ * (Δ + productLowLoss S G L δ)

/-- `C_Π = √n + 2 n √(2 m) L / δ` (Equation `eq:productconstants3`). -/
noncomputable def productTransferConst (S : Fin n → Type*) [∀ i, Fintype (S i)]
    (L δ : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) +
    2 * (n : ℝ) * Real.sqrt (2 * (productMaxCard S : ℝ)) * L / δ

/-- **Endpoint transfer inequality (Equation `eq:endpointtransfer`, Appendix D)**:
for every cycle `k`, `Gap_Π(x^{k+1}) ≤ C_Π √(S_k)`. -/
theorem cyclicBlock_endpoint_transfer [∀ i, Nonempty (S i)] {f : ProductSpace S → ℝ} {L : NNReal}
    (hlip : LipschitzOnWith L (gradient f) (productSimplex S))
    {r₀ x₀ : ∀ i, S i → ℝ} (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (k : ℕ) :
    productKKTGap f (cyclicEndProfile f r₀ x₀ (k + 1)) ≤
      productTransferConst S (L : ℝ) (cyclicDelta f r₀ x₀) *
        Real.sqrt (cyclicCycleSqMotion f r₀ x₀ k) := by
  set δ := cyclicDelta f r₀ x₀
  set m := productMaxCard S
  set Sk := cyclicCycleSqMotion f r₀ x₀ k
  have hδpos : 0 < δ := trajectoryDelta_pos _
  have hSk0 : 0 ≤ Sk := sum_nonneg fun i _ ↦ sq_nonneg _
  -- Strategy movement bound for each block `j` in cycle `k`.
  have hmove_j : ∀ j : Fin n,
      l2Norm (cyclicBlockProfile f r₀ x₀ ((k + 1) * n) j -
          cyclicBlockProfile f r₀ x₀ (k * n) j) ≤
        2 * Real.sqrt (Fintype.card (S j) : ℝ) / δ *
          l2Norm (cyclicBlockIncrement f r₀ x₀ k j) := by
    intro j
    have hpre := cyclicBlock_eq_start_of_le f r₀ x₀ k j le_rfl
    have htrans := cyclicBlock_cycle_transition f r₀ x₀ k j
    have hcons := isConsistentRegretState_cyclicBlock f h₀ (k * n) j
    have hmono := cyclicBlock_l2Norm_mono f h₀ j
    have hinc_eq : cyclicBlockIncrement f r₀ x₀ k j =
        rmPlusStepIncrement (cyclicBlockState f r₀ x₀ (k * n) j)
          (cyclicBlockProfile f r₀ x₀ (k * n) j) (cyclicBlockUtility f r₀ x₀ k j) := by
      unfold cyclicBlockIncrement
      rw [hpre.1, hpre.2]
    rw [htrans.2, hinc_eq]
    refine (l2Norm_le_l1Norm _).trans ?_
    refine rmPlus_strategy_l1Norm_diff_le_of_delta hcons hδpos
      (fun hne ↦ trajectoryDelta_le_of_pos
        (R := fun i k ↦ l2Norm (cyclicBlockState f r₀ x₀ (k * n) i)) hmono (l2Norm_pos_iff.2 hne))
      ?_
    intro hne'
    have hne'' : cyclicBlockState f r₀ x₀ ((k + 1) * n) j ≠ 0 := by rwa [htrans.1]
    have hle := trajectoryDelta_le_of_pos
      (R := fun i k ↦ l2Norm (cyclicBlockState f r₀ x₀ (k * n) i)) hmono (l2Norm_pos_iff.2 hne'')
    rwa [htrans.1] at hle
  -- Bound each block `i`'s endpoint gap by `‖q_{i,k}‖₂ + (2 √(2m) L / δ) √S_k`.
  have hblock_gap : ∀ i : Fin n,
      simplexGapOfUtility (blockOfProduct (cyclicEndProfile f r₀ x₀ (k + 1)) i)
          (blockOfProduct (gradient f (cyclicEndProfile f r₀ x₀ (k + 1))) i) ≤
        l2Norm (cyclicBlockIncrement f r₀ x₀ k i) +
          2 * Real.sqrt (2 * (m : ℝ)) * (L : ℝ) / δ * Real.sqrt Sk := by
    intro i
    set z := mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val))
    set xEnd := cyclicEndProfile f r₀ x₀ (k + 1)
    have hpre := cyclicBlock_eq_start_of_le f r₀ x₀ k i le_rfl
    have htrans := cyclicBlock_cycle_transition f r₀ x₀ k i
    have hcons := isConsistentRegretState_cyclicBlock f h₀ (k * n) i
    have hinc_eq : cyclicBlockIncrement f r₀ x₀ k i =
        rmPlusStepIncrement (cyclicBlockState f r₀ x₀ (k * n) i)
          (cyclicBlockProfile f r₀ x₀ (k * n) i) (cyclicBlockUtility f r₀ x₀ k i) := by
      unfold cyclicBlockIncrement
      rw [hpre.1, hpre.2]
    -- Post-update gap against the activation gradient `∇_i f(z)` is `≤ ‖q_{i,k}‖₂` (`eq:postgap`).
    have hpost_gap : simplexGapOfUtility (blockOfProduct xEnd i)
        (cyclicBlockUtility f r₀ x₀ k i) ≤ l2Norm (cyclicBlockIncrement f r₀ x₀ k i) := by
      have hxb : blockOfProduct xEnd i =
          rmPlusNextStrategy (cyclicBlockState f r₀ x₀ (k * n) i)
            (cyclicBlockProfile f r₀ x₀ (k * n) i) (cyclicBlockUtility f r₀ x₀ k i) :=
        htrans.2
      have hD0 : 0 ≤ rmPlusForwardGain (cyclicBlockState f r₀ x₀ (k * n) i)
          (cyclicBlockProfile f r₀ x₀ (k * n) i) (cyclicBlockUtility f r₀ x₀ k i) :=
        rmPlus_forwardGain_nonneg hcons _
      have hgap_rel : simplexGapOfUtility (blockOfProduct xEnd i)
          (cyclicBlockUtility f r₀ x₀ k i) =
          simplexGapOfUtility (cyclicBlockProfile f r₀ x₀ (k * n) i)
            (cyclicBlockUtility f r₀ x₀ k i) -
          rmPlusForwardGain (cyclicBlockState f r₀ x₀ (k * n) i)
            (cyclicBlockProfile f r₀ x₀ (k * n) i) (cyclicBlockUtility f r₀ x₀ k i) := by
        rw [simplexGapOfUtility_eq_sup'_sub, simplexGapOfUtility_eq_sup'_sub,
          hxb, rmPlusForwardGain_eq_sum]
        simp only [sub_mul, sum_sub_distrib]
        ring
      have hgap_q := simplexGapOfUtility_le_l2Norm_stepIncrement hcons.nonneg
        hcons.isMixedStrategy (cyclicBlockUtility f r₀ x₀ k i)
      rw [hgap_rel, hinc_eq]
      linarith
    -- Distance bound `‖xEnd - z‖ ≤ (2 √m / δ) √S_k`.
    have hdist_sq : ‖xEnd - z‖ ^ 2 ≤ 4 * (m : ℝ) / δ ^ 2 * Sk := by
      dsimp only [xEnd, cyclicEndProfile, z]
      rw [norm_sq_mkProductSpace_sub]
      calc ∑ j : Fin n,
            l2Norm (cyclicBlockProfile f r₀ x₀ ((k + 1) * n) j -
              cyclicBlockProfile f r₀ x₀ (k * n + i.val) j) ^ 2
          ≤ ∑ j : Fin n,
              l2Norm (cyclicBlockProfile f r₀ x₀ ((k + 1) * n) j -
                cyclicBlockProfile f r₀ x₀ (k * n) j) ^ 2 := by
            refine sum_le_sum fun j _ ↦ ?_
            by_cases hlt : j.val < i.val
            · have h1 := (cyclicBlock_eq_post_of_gt f r₀ x₀ k j hlt i.isLt.le).2
              have h2 := (cyclicBlock_eq_post_of_gt f r₀ x₀ k j j.isLt le_rfl).2
              rw [Nat.succ_mul, h2, h1, sub_self, l2Norm_zero, zero_pow two_ne_zero]
              exact sq_nonneg _
            · have h1 := (cyclicBlock_eq_start_of_le f r₀ x₀ k j (j := i.val) (by omega)).2
              rw [h1]
        _ ≤ ∑ j : Fin n,
              (2 * Real.sqrt (Fintype.card (S j) : ℝ) / δ *
                l2Norm (cyclicBlockIncrement f r₀ x₀ k j)) ^ 2 :=
            sum_le_sum fun j _ ↦ pow_le_pow_left₀ (l2Norm_nonneg _) (hmove_j j) 2
        _ = ∑ j : Fin n,
              4 * (Fintype.card (S j) : ℝ) / δ ^ 2 *
                l2Norm (cyclicBlockIncrement f r₀ x₀ k j) ^ 2 := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            ring
        _ ≤ ∑ j : Fin n,
              4 * (m : ℝ) / δ ^ 2 * l2Norm (cyclicBlockIncrement f r₀ x₀ k j) ^ 2 := by
            refine sum_le_sum fun j _ ↦ ?_
            have hmj : (Fintype.card (S j) : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast le_sup' (fun j' : Fin n ↦ Fintype.card (S j')) (mem_univ j)
            gcongr
        _ = 4 * (m : ℝ) / δ ^ 2 * Sk := by rw [← mul_sum]; rfl
    have hdist : ‖xEnd - z‖ ≤ 2 * Real.sqrt (m : ℝ) / δ * Real.sqrt Sk := by
      have hrhs0 : 0 ≤ 2 * Real.sqrt (m : ℝ) / δ * Real.sqrt Sk := by positivity
      rw [← sq_le_sq₀ (norm_nonneg _) hrhs0]
      have hrew : (2 * Real.sqrt (m : ℝ) / δ * Real.sqrt Sk) ^ 2 =
          4 * (m : ℝ) / δ ^ 2 * Sk := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hSk0]
        ring
      rw [hrew]
      exact hdist_sq
    -- Gradient Lipschitz bound on block `i`.
    have hgrad_diff : l2Norm (blockOfProduct (gradient f xEnd) i -
        cyclicBlockUtility f r₀ x₀ k i) ≤ (L : ℝ) * ‖xEnd - z‖ := by
      have hblock_le : l2Norm (blockOfProduct (gradient f xEnd) i -
          cyclicBlockUtility f r₀ x₀ k i) ≤ ‖gradient f xEnd - gradient f z‖ := by
        have hsq : l2Norm (blockOfProduct (gradient f xEnd) i -
            cyclicBlockUtility f r₀ x₀ k i) ^ 2 ≤ ‖gradient f xEnd - gradient f z‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          have hterm : l2Norm (blockOfProduct (gradient f xEnd) i -
              cyclicBlockUtility f r₀ x₀ k i) ^ 2 =
              ‖(gradient f xEnd - gradient f z).ofLp i‖ ^ 2 := by
            rw [l2Norm_eq_euclideanNorm]
            rfl
          rw [hterm]
          exact single_le_sum
            (f := fun j : Fin n ↦ ‖(gradient f xEnd - gradient f z).ofLp j‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) (mem_univ i)
        exact (sq_le_sq₀ (l2Norm_nonneg _) (norm_nonneg _)).1 hsq
      have hxEnd_mem : xEnd ∈ productSimplex S := mem_productSimplex_iff.2 fun j ↦
        (isConsistentRegretState_cyclicBlock f h₀ ((k + 1) * n) j).isMixedStrategy
      have hz_mem : z ∈ productSimplex S := mem_productSimplex_iff.2 fun j ↦
        (isConsistentRegretState_cyclicBlock f h₀ (k * n + i.val) j).isMixedStrategy
      have hl := hlip.dist_le_mul xEnd hxEnd_mem z hz_mem
      rw [dist_eq_norm, dist_eq_norm] at hl
      exact hblock_le.trans hl
    have hlip_gap := simplexGapOfUtility_sub_le
      (p := blockOfProduct xEnd i)
      (isConsistentRegretState_cyclicBlock f h₀ ((k + 1) * n) i).isMixedStrategy
      (blockOfProduct (gradient f xEnd) i) (cyclicBlockUtility f r₀ x₀ k i)
    have hsqrt2m : Real.sqrt 2 * Real.sqrt (m : ℝ) = Real.sqrt (2 * (m : ℝ)) :=
      (Real.sqrt_mul (by norm_num) (m : ℝ)).symm
    calc simplexGapOfUtility (blockOfProduct xEnd i) (blockOfProduct (gradient f xEnd) i)
        ≤ simplexGapOfUtility (blockOfProduct xEnd i) (cyclicBlockUtility f r₀ x₀ k i) +
            Real.sqrt 2 * l2Norm (blockOfProduct (gradient f xEnd) i -
              cyclicBlockUtility f r₀ x₀ k i) := by linarith
      _ ≤ l2Norm (cyclicBlockIncrement f r₀ x₀ k i) +
            Real.sqrt 2 * ((L : ℝ) * (2 * Real.sqrt (m : ℝ) / δ * Real.sqrt Sk)) := by
          have h1 : l2Norm (blockOfProduct (gradient f xEnd) i -
              cyclicBlockUtility f r₀ x₀ k i) ≤
              (L : ℝ) * (2 * Real.sqrt (m : ℝ) / δ * Real.sqrt Sk) :=
            hgrad_diff.trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg L))
          have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
          linarith
      _ = l2Norm (cyclicBlockIncrement f r₀ x₀ k i) +
            2 * Real.sqrt (2 * (m : ℝ)) * (L : ℝ) / δ * Real.sqrt Sk := by
          rw [← hsqrt2m]
          ring
  -- Sum over `i : Fin n` and apply Cauchy–Schwarz `∑_i ‖q_{i,k}‖₂ ≤ √n √S_k`.
  have hcs_q : ∑ i : Fin n, l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ≤
      Real.sqrt (n : ℝ) * Real.sqrt Sk := by
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ))
      (fun i ↦ l2Norm (cyclicBlockIncrement f r₀ x₀ k i))
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    have hlhs0 : 0 ≤ ∑ i : Fin n, l2Norm (cyclicBlockIncrement f r₀ x₀ k i) :=
      sum_nonneg fun i _ ↦ l2Norm_nonneg _
    have hrhs0 : 0 ≤ Real.sqrt (n : ℝ) * Real.sqrt Sk := by positivity
    rw [← sq_le_sq₀ hlhs0 hrhs0, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hSk0]
    exact hcs
  calc productKKTGap f (cyclicEndProfile f r₀ x₀ (k + 1))
      ≤ ∑ i : Fin n, (l2Norm (cyclicBlockIncrement f r₀ x₀ k i) +
          2 * Real.sqrt (2 * (m : ℝ)) * (L : ℝ) / δ * Real.sqrt Sk) :=
        sum_le_sum fun i _ ↦ hblock_gap i
    _ = (∑ i : Fin n, l2Norm (cyclicBlockIncrement f r₀ x₀ k i)) +
          (n : ℝ) * (2 * Real.sqrt (2 * (m : ℝ)) * (L : ℝ) / δ * Real.sqrt Sk) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt Sk +
          (n : ℝ) * (2 * Real.sqrt (2 * (m : ℝ)) * (L : ℝ) / δ * Real.sqrt Sk) := by linarith
    _ = productTransferConst S (L : ℝ) δ * Real.sqrt Sk := by
        unfold productTransferConst
        ring

/-- **Theorem 5 (Cyclic product-simplex optimization, `thm:product`, Equations `eq:productrate`
and `eq:endpointtransfer`)**:
for an `L`-smooth objective `f` on `𝒳 = ∏_{i=1}^n Δ_{m_i}` with range `Δ_f` and block-gradient
coordinate range `≤ G`, cyclic block RM+ from any consistent initial states satisfies:
1. At every activation `t` and every block `i`, `‖r_i‖₂ ≤ M_i`;
2. `Summable S` and `∑' k, S_k ≤ Q` (with `∑_{k < K} S_k ≤ Q` for every `K`);
3. For every `K ≥ 1`, `∃ k < K, Gap_Π(x^{k+1}) ≤ C_Π √(Q / K)`;
4. For every `ε > 0` and `K ≥ 1` with `C_Π^2 Q / ε^2 ≤ K`, `∃ k < K, Gap_Π(x^{k+1}) ≤ ε`;
5. `Gap_Π(x^{k+1}) → 0` as `k → ∞`. -/
theorem cyclic_product_simplex_optimization [∀ i, Nonempty (S i)] {f : ProductSpace S → ℝ}
    {L : NNReal} {G : ℝ}
    (hf : ∀ x ∈ productSimplex S, DifferentiableAt ℝ f x)
    (hlip : LipschitzOnWith L (gradient f) (productSimplex S))
    (hG : ∀ x ∈ productSimplex S, ∀ i (a b : S i),
      |blockOfProduct (gradient f x) i a - blockOfProduct (gradient f x) i b| ≤ G)
    {r₀ x₀ : ∀ i, S i → ℝ} (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) :
    let δ := cyclicDelta f r₀ x₀
    let Δ := productRange f
    let M := productBlockStateBound S r₀ G (L : ℝ) Δ δ
    let Q := productPathBudget S r₀ G (L : ℝ) Δ δ
    let Cprod := productTransferConst S (L : ℝ) δ
    let Sseq := cyclicCycleSqMotion f r₀ x₀
    (∀ t i, l2Norm (cyclicBlockState f r₀ x₀ t i) ≤ M i) ∧
    (Summable Sseq ∧ ∑' k, Sseq k ≤ Q) ∧
    (∀ K : ℕ, 1 ≤ K → ∃ k < K,
      productKKTGap f (cyclicEndProfile f r₀ x₀ (k + 1)) ≤ Cprod * Real.sqrt (Q / (K : ℝ))) ∧
    (∀ ε > 0, ∀ K : ℕ, 1 ≤ K → Cprod ^ 2 * Q / ε ^ 2 ≤ (K : ℝ) →
      ∃ k < K, productKKTGap f (cyclicEndProfile f r₀ x₀ (k + 1)) ≤ ε) ∧
    Tendsto (fun k : ℕ ↦ productKKTGap f (cyclicEndProfile f r₀ x₀ (k + 1))) atTop (𝓝 0) := by
  classical
  intro δ Δ M Q Cprod Sseq
  have hcont : ContinuousOn f (productSimplex S) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hΔ0 : 0 ≤ Δ := productRange_nonneg hcont
  have hδpos : 0 < δ := trajectoryDelta_pos _
  have hG0 : 0 ≤ G := by
    let i0 : Fin n := ⟨0, NeZero.pos n⟩
    obtain ⟨a⟩ := ‹∀ i, Nonempty (S i)› i0
    have hx0 : mkProductSpace x₀ ∈ productSimplex S :=
      mem_productSimplex_iff.2 fun i ↦ (h₀ i).isMixedStrategy
    simpa using hG (mkProductSpace x₀) hx0 i0 a a
  have hH_nonneg : ∀ i, 0 ≤ smoothThreshold (Fintype.card (S i)) G (L : ℝ) :=
    fun i ↦ smoothThreshold_nonneg (Fintype.card (S i)) hG0 (L : ℝ)
  have hA0 : 0 ≤ productLowMotionSum S G (L : ℝ) :=
    sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hE0 : 0 ≤ productLowLoss S G (L : ℝ) δ := by
    dsimp only [productLowLoss]
    positivity
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i ↦ by
    dsimp only [M, productBlockStateBound]
    have h1 : 0 ≤ max (l2Norm (r₀ i)) (smoothThreshold (Fintype.card (S i)) G (L : ℝ)) :=
      le_trans (l2Norm_nonneg _) (le_max_left _ _)
    have h2 : 0 ≤ 2 * Real.sqrt (Fintype.card (S i) - 1 : ℕ) * (Δ + productLowLoss S G (L : ℝ) δ) :=
      by positivity
    linarith
  have hW_nonneg : 0 ≤ productMaxL1Bound S r₀ G (L : ℝ) Δ δ := by
    let i0 : Fin n := ⟨0, NeZero.pos n⟩
    have h0 : 0 ≤ Real.sqrt (Fintype.card (S i0) : ℝ) * M i0 :=
      mul_nonneg (Real.sqrt_nonneg _) (hM_nonneg i0)
    dsimp only [productMaxL1Bound]
    exact h0.trans (le_sup'
      (fun j : Fin n ↦ Real.sqrt (Fintype.card (S j) : ℝ) * M j) (mem_univ i0))
  have hQ0 : 0 ≤ Q := by
    dsimp only [Q, productPathBudget]
    have h1 : 0 ≤ ∑ i : Fin n, smoothThreshold (Fintype.card (S i)) G (L : ℝ) ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ 2 * productMaxL1Bound S r₀ G (L : ℝ) Δ δ *
        (Δ + productLowLoss S G (L : ℝ) δ) := by positivity
    linarith
  have hCprod0 : 0 ≤ Cprod := by
    dsimp only [Cprod, productTransferConst]
    positivity
  -- Core finite-prefix bounds: `‖r_{k*n, i}‖₂ ≤ M i` and `∑_{k < K} S_k ≤ Q`.
  have hcore : (∀ k i, l2Norm (cyclicBlockState f r₀ x₀ (k * n) i) ≤ M i) ∧
      (∀ K, ∑ k ∈ range K, Sseq k ≤ Q) := by
    rcases hG0.eq_or_lt with rfl | hGpos
    · -- Degenerate case `G = 0`: every block gradient is constant, so states never move.
      have hfixed : ∀ t i, cyclicBlockState f r₀ x₀ t i = r₀ i := by
        intro t
        induction t with
        | zero => intro i; rfl
        | succ t ih =>
          intro i
          by_cases hact : i = activeBlock n t
          · subst hact
            have hstep := cyclicBlock_active_step f r₀ x₀ t
            have hcons := isConsistentRegretState_cyclicBlock f h₀ t (activeBlock n t)
            have hxmem : mkProductSpace (cyclicBlockProfile f r₀ x₀ t) ∈ productSimplex S :=
              mem_productSimplex_iff.2 fun j ↦
                (isConsistentRegretState_cyclicBlock f h₀ t j).isMixedStrategy
            have hzero := rmPlus_eq_of_range_zero hcons (hG _ hxmem (activeBlock n t))
            rw [hstep.1, hzero.2.1, ih]
          · rw [(cyclicBlock_unchanged_of_ne f r₀ x₀ t hact).1, ih]
      have hS0 : ∀ k, Sseq k = 0 := by
        intro k
        refine sum_eq_zero fun i _ ↦ ?_
        have hcons := isConsistentRegretState_cyclicBlock f h₀ (k * n + i.val) i
        have hxmem : mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)) ∈
            productSimplex S :=
          mem_productSimplex_iff.2 fun j ↦
            (isConsistentRegretState_cyclicBlock f h₀ (k * n + i.val) j).isMixedStrategy
        have hzero := rmPlus_eq_of_range_zero hcons (hG _ hxmem i)
        change l2Norm (rmPlusStepIncrement
          (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
          (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
          (blockOfProduct (gradient f
            (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) i)) ^ 2 = 0
        rw [hzero.2.2.1, l2Norm_zero, zero_pow two_ne_zero]
      refine ⟨fun k i ↦ ?_, fun K ↦ ?_⟩
      · rw [hfixed (k * n) i]
        dsimp only [M, productBlockStateBound]
        have h1 : l2Norm (r₀ i) ≤ max (l2Norm (r₀ i))
            (smoothThreshold (Fintype.card (S i)) 0 (L : ℝ)) := le_max_left _ _
        have h2 : 0 ≤ 2 * Real.sqrt (Fintype.card (S i) - 1 : ℕ) *
            (Δ + productLowLoss S 0 (L : ℝ) δ) := by positivity
        linarith
      · rw [sum_eq_zero fun k _ ↦ hS0 k]
        exact hQ0
    · -- Generic case `0 < G`.
      let H : Fin n → ℝ := fun i ↦ smoothThreshold (Fintype.card (S i)) G (L : ℝ)
      let R : Fin n → ℕ → ℝ := fun i k ↦ l2Norm (cyclicBlockState f r₀ x₀ (k * n) i)
      let isHigh : Fin n → ℕ → Prop := fun i k ↦ H i ≤ R i (k + 1)
      have hmono : ∀ i, Monotone (R i) := fun i ↦ cyclicBlock_l2Norm_mono f h₀ i
      -- Step 1: Per-block low-update squared state budget `∑_{low k < K} ‖q_{i,k}‖₂^2 ≤ H_i^2`.
      have hlow_q : ∀ (K : ℕ) (i : Fin n),
          ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
            l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2 ≤ H i ^ 2 := by
        intro K i
        set Lset := (range K).filter (fun k ↦ ¬ isHigh i k)
        by_cases hne : Lset.Nonempty
        · let kMax := Lset.max' hne
          have hkMax_mem : kMax ∈ Lset := max'_mem Lset hne
          have hkMax_low : R i (kMax + 1) < H i := not_le.1 (mem_filter.1 hkMax_mem).2
          have hsub : Lset ⊆ range (kMax + 1) := fun k hk ↦
            mem_range.2 (Nat.lt_succ_of_le (le_max' Lset k hk))
          have hterm_le : ∀ k, l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2 ≤
              R i (k + 1) ^ 2 - R i k ^ 2 := by
            intro k
            have hpre := cyclicBlock_eq_start_of_le f r₀ x₀ k i le_rfl
            have htrans := cyclicBlock_cycle_transition f r₀ x₀ k i
            have hcons := isConsistentRegretState_cyclicBlock f h₀ (k * n) i
            have hinc : cyclicBlockIncrement f r₀ x₀ k i =
                rmPlusStepIncrement (cyclicBlockState f r₀ x₀ (k * n) i)
                  (cyclicBlockProfile f r₀ x₀ (k * n) i) (cyclicBlockUtility f r₀ x₀ k i) := by
              unfold cyclicBlockIncrement
              rw [hpre.1, hpre.2]
            rw [hinc]
            have hle :=
              rmPlus_sq_stepIncrement_le_sq_norm_sub hcons (cyclicBlockUtility f r₀ x₀ k i)
            dsimp only [R]
            rw [htrans.1]
            exact hle
          calc ∑ k ∈ Lset, l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2
              ≤ ∑ k ∈ Lset, (R i (k + 1) ^ 2 - R i k ^ 2) :=
                sum_le_sum fun k _ ↦ hterm_le k
            _ ≤ ∑ k ∈ range (kMax + 1), (R i (k + 1) ^ 2 - R i k ^ 2) :=
                sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by
                  have := hmono i (Nat.le_succ k)
                  nlinarith [l2Norm_nonneg (cyclicBlockState f r₀ x₀ (k * n) i)]
            _ = R i (kMax + 1) ^ 2 - R i 0 ^ 2 := sum_range_sub (fun k ↦ R i k ^ 2) (kMax + 1)
            _ ≤ R i (kMax + 1) ^ 2 := by nlinarith [sq_nonneg (R i 0)]
            _ ≤ H i ^ 2 := pow_le_pow_left₀ (l2Norm_nonneg _) hkMax_low.le 2
        · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]
          exact sq_nonneg _
      -- Step 2: Single-activation objective change inequalities (both general & high-state).
      have hact_change : ∀ (k : ℕ) (i : Fin n),
          let z := mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val))
          let y := mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))
          f y - f z ≥ cyclicBlockForwardGain f r₀ x₀ k i -
            (L : ℝ) / 2 * (4 * (Fintype.card (S i) : ℝ) / δ ^ 2 *
              l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2) ∧
          (isHigh i k → f y - f z ≥ cyclicBlockForwardGain f r₀ x₀ k i / 2) := by
        intro k i z y
        have hcons := isConsistentRegretState_cyclicBlock f h₀ (k * n + i.val) i
        have hz_mem : z ∈ productSimplex S := mem_productSimplex_iff.2 fun j ↦
          (isConsistentRegretState_cyclicBlock f h₀ (k * n + i.val) j).isMixedStrategy
        have hy_mem : y ∈ productSimplex S := mem_productSimplex_iff.2 fun j ↦
          (isConsistentRegretState_cyclicBlock f h₀ (k * n + i.val + 1) j).isMixedStrategy
        have hab : activeBlock n (k * n + i.val) = i := activeBlock_mul_add k i
        have hact := cyclicBlock_active_step f r₀ x₀ (k * n + i.val)
        rw [hab] at hact
        have hquad := smooth_lower_bound_on_convex convex_productSimplex hf hlip hz_mem hy_mem
        -- `⟪∇ f(z), y - z⟫ = D_{i,k}` and `‖y - z‖ = ‖x_i^+ - x_i‖₂`.
        have hinner : ⟪gradient f z, y - z⟫ = cyclicBlockForwardGain f r₀ x₀ k i := by
          rw [inner_mkProductSpace]
          rw [sum_eq_single i]
          · rw [cyclicBlockForwardGain, rmPlusForwardGain_eq_sum]
            refine sum_congr rfl fun a _ ↦ ?_
            have hdiff : blockOfProduct (y - z) i a =
                rmPlusNextStrategy (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
                  (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
                  (cyclicBlockUtility f r₀ x₀ k i) a -
                cyclicBlockProfile f r₀ x₀ (k * n + i.val) i a := by
              change cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1) i a -
                cyclicBlockProfile f r₀ x₀ (k * n + i.val) i a = _
              rw [hact.2]
              rfl
            rw [hdiff]
            change cyclicBlockUtility f r₀ x₀ k i a * _ = _
            ring
          · intro j _ hji
            refine sum_eq_zero fun a _ ↦ ?_
            have hunc := (cyclicBlock_unchanged_of_ne f r₀ x₀ (k * n + i.val) (hab.symm ▸ hji)).2
            have h0 : blockOfProduct (y - z) j a = 0 := by
              change cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1) j a -
                cyclicBlockProfile f r₀ x₀ (k * n + i.val) j a = 0
              rw [hunc, sub_self]
            rw [h0, mul_zero]
          · intro h; exact absurd (mem_univ i) h
        have hnorm_sq : ‖y - z‖ ^ 2 =
            l2Norm (rmPlusNextStrategy (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
                (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
                (cyclicBlockUtility f r₀ x₀ k i) -
              cyclicBlockProfile f r₀ x₀ (k * n + i.val) i) ^ 2 := by
          rw [norm_sq_mkProductSpace_sub, sum_eq_single i]
          · rw [hact.2]
            rfl
          · intro j _ hji
            have hunc := (cyclicBlock_unchanged_of_ne f r₀ x₀ (k * n + i.val) (hab.symm ▸ hji)).2
            rw [hunc, sub_self, l2Norm_zero, zero_pow two_ne_zero]
          · intro h; exact absurd (mem_univ i) h
        rw [hinner, hnorm_sq] at hquad
        -- Part 1: general bound via `rmPlus_strategy_l1Norm_diff_le_of_delta`.
        have hpre := cyclicBlock_eq_start_of_le f r₀ x₀ k i le_rfl
        have htrans := cyclicBlock_cycle_transition f r₀ x₀ k i
        have hpos_r : cyclicBlockState f r₀ x₀ (k * n + i.val) i ≠ 0 →
            δ ≤ l2Norm (cyclicBlockState f r₀ x₀ (k * n + i.val) i) := by
          rw [hpre.1]
          exact fun hne ↦ trajectoryDelta_le_of_pos (hmono i) (l2Norm_pos_iff.2 hne)
        have hpos_r' : rmPlusNextState (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockUtility f r₀ x₀ k i) ≠ 0 →
            δ ≤ l2Norm (rmPlusNextState (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockUtility f r₀ x₀ k i)) := by
          have heq : rmPlusNextState (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockUtility f r₀ x₀ k i) =
              cyclicBlockState f r₀ x₀ ((k + 1) * n) i := by
            rw [hpre.1, hpre.2, htrans.1]
          rw [heq]
          exact fun hne ↦ trajectoryDelta_le_of_pos (hmono i) (l2Norm_pos_iff.2 hne)
        have hdiff_l2 := (l2Norm_le_l1Norm _).trans
          (rmPlus_strategy_l1Norm_diff_le_of_delta hcons hδpos hpos_r hpos_r')
        have hdiff_sq :
            l2Norm (rmPlusNextStrategy (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
                (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
                (cyclicBlockUtility f r₀ x₀ k i) -
              cyclicBlockProfile f r₀ x₀ (k * n + i.val) i) ^ 2 ≤
            4 * (Fintype.card (S i) : ℝ) / δ ^ 2 *
              l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2 := by
          have h1 := pow_le_pow_left₀ (l2Norm_nonneg _) hdiff_l2 2
          have hrew : (2 * Real.sqrt (Fintype.card (S i) : ℝ) / δ *
              l2Norm (cyclicBlockIncrement f r₀ x₀ k i)) ^ 2 =
              4 * (Fintype.card (S i) : ℝ) / δ ^ 2 *
                l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            ring
          rw [← hrew]
          exact h1
        have hpart1 : f y - f z ≥ cyclicBlockForwardGain f r₀ x₀ k i -
            (L : ℝ) / 2 * (4 * (Fintype.card (S i) : ℝ) / δ ^ 2 *
              l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2) := by
          have hLmul := mul_le_mul_of_nonneg_left hdiff_sq
            (div_nonneg (NNReal.coe_nonneg L) (by norm_num : (0 : ℝ) ≤ 2))
          linarith
        -- Part 2: high-state ascent via `rmPlus_high_state_smooth_cost`.
        refine ⟨hpart1, fun hhi ↦ ?_⟩
        have hhigh' : smoothThreshold (Fintype.card (S i)) G (L : ℝ) ≤
            l2Norm (rmPlusNextState (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockUtility f r₀ x₀ k i)) := by
          have heq : rmPlusNextState (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockUtility f r₀ x₀ k i) =
              cyclicBlockState f r₀ x₀ ((k + 1) * n) i := by
            rw [hpre.1, hpre.2, htrans.1]
          rw [heq]
          exact hhi
        have hcost := rmPlus_high_state_smooth_cost hcons hGpos (hG z hz_mem i) L hhigh'
        have hcostD : (L : ℝ) / 2 *
            l2Norm (rmPlusNextStrategy (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
                (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
                (cyclicBlockUtility f r₀ x₀ k i) -
              cyclicBlockProfile f r₀ x₀ (k * n + i.val) i) ^ 2 ≤
            cyclicBlockForwardGain f r₀ x₀ k i / 2 := hcost.2.2.2
        linarith
      -- Step 3: High-update forward gain budget over any `K` cycles:
      -- `∑_i ∑_{high k < K} D_{i,k} ≤ 2 (Δ + E)`.
      have hhigh_D : ∀ K,
          ∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
            cyclicBlockForwardGain f r₀ x₀ k i ≤
          2 * (Δ + productLowLoss S G (L : ℝ) δ) := by
        intro K
        -- Sum objective changes over all `K * n` activations.
        have htele : ∑ k ∈ range K, ∑ i : Fin n,
            (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
              f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) ≤ Δ := by
          rw [← sum_range_mul_eq_sum_cycles
            (fun t ↦ f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (t + 1))) -
              f (mkProductSpace (cyclicBlockProfile f r₀ x₀ t))) K,
            sum_range_sub (fun t ↦ f (mkProductSpace (cyclicBlockProfile f r₀ x₀ t))) (K * n)]
          exact sub_le_productRange hcont
            (mem_productSimplex_iff.2 fun j ↦ (h₀ j).isMixedStrategy)
            (mem_productSimplex_iff.2 fun j ↦
              (isConsistentRegretState_cyclicBlock f h₀ (K * n) j).isMixedStrategy)
        rw [sum_comm] at htele
        have hsplit : ∀ i : Fin n,
            ∑ k ∈ range K,
              (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
                f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) =
            (∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
              (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
                f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val))))) +
            ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
              (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
                f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) :=
          fun i ↦ (sum_filter_add_sum_filter_not (range K) (fun k ↦ isHigh i k) _).symm
        have hhigh_lb : (∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
            cyclicBlockForwardGain f r₀ x₀ k i) / 2 ≤
            ∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
              (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
                f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) := by
          rw [sum_div]
          refine sum_le_sum fun i _ ↦ ?_
          rw [sum_div]
          exact sum_le_sum fun k hk ↦ (hact_change k i).2 (mem_filter.1 hk).2
        have hlow_lb : -(productLowLoss S G (L : ℝ) δ) ≤
            ∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
              (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
                f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) := by
          have hblock_low : ∀ i : Fin n,
              -((L : ℝ) / 2 * (4 * (Fintype.card (S i) : ℝ) / δ ^ 2 * H i ^ 2)) ≤
              ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
                (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
                  f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) := by
            intro i
            have h1 : ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
                (-((L : ℝ) / 2 * (4 * (Fintype.card (S i) : ℝ) / δ ^ 2 *
                  l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2))) ≤
                ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
                  (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
                    f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) := by
              refine sum_le_sum fun k _ ↦ ?_
              have hD0 : 0 ≤ cyclicBlockForwardGain f r₀ x₀ k i := rmPlus_forwardGain_nonneg
                (isConsistentRegretState_cyclicBlock f h₀ (k * n + i.val) i)
                (cyclicBlockUtility f r₀ x₀ k i)
              have hac := (hact_change k i).1
              linarith
            have h2 : ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
                (-((L : ℝ) / 2 * (4 * (Fintype.card (S i) : ℝ) / δ ^ 2 *
                  l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2))) =
                -((L : ℝ) / 2 * (4 * (Fintype.card (S i) : ℝ) / δ ^ 2 *
                  ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
                    l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2)) := by
              rw [sum_neg_distrib, ← mul_sum, ← mul_sum]
            rw [h2] at h1
            have h3 : (L : ℝ) / 2 * (4 * (Fintype.card (S i) : ℝ) / δ ^ 2 *
                ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
                  l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2) ≤
                (L : ℝ) / 2 * (4 * (Fintype.card (S i) : ℝ) / δ ^ 2 * H i ^ 2) := by
              gcongr
              exact hlow_q K i
            linarith
          have hsum_low := sum_le_sum fun i (_ : i ∈ univ) ↦ hblock_low i
          have hrew : ∑ i : Fin n,
              -((L : ℝ) / 2 * (4 * (Fintype.card (S i) : ℝ) / δ ^ 2 * H i ^ 2)) =
              -(productLowLoss S G (L : ℝ) δ) := by
            unfold productLowLoss productLowMotionSum
            rw [sum_neg_distrib, mul_sum, sum_div]
            congr 1
            refine sum_congr rfl fun i _ ↦ ?_
            dsimp only [H]
            ring
          rw [hrew] at hsum_low
          exact hsum_low
        have hsum_split : ∑ i : Fin n, ∑ k ∈ range K,
            (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
              f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) =
            (∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
              (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
                f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val))))) +
            ∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
              (f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val + 1))) -
                f (mkProductSpace (cyclicBlockProfile f r₀ x₀ (k * n + i.val)))) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ hsplit i
        linarith
      -- Step 4: Uniform block state bound `R i K ≤ M i`.
      have hR_le_M : ∀ K i, R i K ≤ M i := by
        intro K i
        by_cases hreach : ∃ k ≤ K, H i ≤ R i k
        · let k₀ := Nat.find hreach
          have hk₀_le : k₀ ≤ K := (Nat.find_spec hreach).1
          have hk₀_hi : H i ≤ R i k₀ := (Nat.find_spec hreach).2
          have hstart_le : R i (k₀ - 1) ≤ max (l2Norm (r₀ i)) (H i) := by
            cases hk₀_eq : k₀ with
            | zero =>
              dsimp only [R]
              rw [Nat.zero_sub, Nat.zero_mul]
              exact le_max_left _ _
            | succ j =>
              simp only [Nat.add_sub_cancel]
              have hlt : R i j < H i := by
                by_contra hge
                push Not at hge
                have hjlt : j < k₀ := by omega
                exact Nat.find_min hreach hjlt ⟨by omega, hge⟩
              exact hlt.le.trans (le_max_right _ _)
          have hall_hi : ∀ k ∈ Ico (k₀ - 1) K, isHigh i k := fun k hk ↦
            hk₀_hi.trans (hmono i (by have := (mem_Ico.1 hk).1; omega))
          have hcharge : R i K - R i (k₀ - 1) ≤
              Real.sqrt (Fintype.card (S i) - 1 : ℕ) *
                ∑ k ∈ Ico (k₀ - 1) K, cyclicBlockForwardGain f r₀ x₀ k i := by
            have htele : R i K - R i (k₀ - 1) =
                ∑ k ∈ Ico (k₀ - 1) K, (R i (k + 1) - R i k) := by
              rw [sum_Ico_eq_sub _ (by omega : k₀ - 1 ≤ K),
                sum_range_sub (fun k ↦ R i k) K, sum_range_sub (fun k ↦ R i k) (k₀ - 1)]
              ring
            rw [htele, mul_sum]
            refine sum_le_sum fun k _ ↦ ?_
            have hpre := cyclicBlock_eq_start_of_le f r₀ x₀ k i le_rfl
            have htrans := cyclicBlock_cycle_transition f r₀ x₀ k i
            have hcons := isConsistentRegretState_cyclicBlock f h₀ (k * n) i
            have hsc := rmPlus_sharp_charge hcons (cyclicBlockUtility f r₀ x₀ k i)
            dsimp only [R]
            rw [htrans.1]
            have hDeq : cyclicBlockForwardGain f r₀ x₀ k i =
                rmPlusForwardGain (cyclicBlockState f r₀ x₀ (k * n) i)
                  (cyclicBlockProfile f r₀ x₀ (k * n) i) (cyclicBlockUtility f r₀ x₀ k i) := by
              unfold cyclicBlockForwardGain
              rw [hpre.1, hpre.2]
            rw [hDeq]
            exact hsc
          have hD_le : ∑ k ∈ Ico (k₀ - 1) K, cyclicBlockForwardGain f r₀ x₀ k i ≤
              2 * (Δ + productLowLoss S G (L : ℝ) δ) := by
            have hsub : Ico (k₀ - 1) K ⊆ (range K).filter (fun k ↦ isHigh i k) := fun k hk ↦
              mem_filter.2 ⟨mem_range.2 (mem_Ico.1 hk).2, hall_hi k hk⟩
            have hD0 : ∀ j k, 0 ≤ cyclicBlockForwardGain f r₀ x₀ k j := fun j k ↦
              rmPlus_forwardGain_nonneg
                (isConsistentRegretState_cyclicBlock f h₀ (k * n + j.val) j) _
            calc ∑ k ∈ Ico (k₀ - 1) K, cyclicBlockForwardGain f r₀ x₀ k i
                ≤ ∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
                    cyclicBlockForwardGain f r₀ x₀ k i :=
                  sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hD0 i k
              _ ≤ ∑ j : Fin n, ∑ k ∈ (range K).filter (fun k ↦ isHigh j k),
                    cyclicBlockForwardGain f r₀ x₀ k j :=
                  single_le_sum
                    (f := fun j : Fin n ↦ ∑ k ∈ (range K).filter (fun k ↦ isHigh j k),
                      cyclicBlockForwardGain f r₀ x₀ k j)
                    (fun j _ ↦ sum_nonneg fun k _ ↦ hD0 j k) (mem_univ i)
              _ ≤ 2 * (Δ + productLowLoss S G (L : ℝ) δ) := hhigh_D K
          have hmul :=
            mul_le_mul_of_nonneg_left hD_le (Real.sqrt_nonneg (Fintype.card (S i) - 1 : ℕ))
          dsimp only [M, productBlockStateBound]
          linarith
        · push Not at hreach
          have hlt := hreach K le_rfl
          have h1 : H i ≤ max (l2Norm (r₀ i)) (H i) := le_max_right _ _
          have h2 : 0 ≤ 2 * Real.sqrt (Fintype.card (S i) - 1 : ℕ) *
              (Δ + productLowLoss S G (L : ℝ) δ) := by positivity
          dsimp only [M, productBlockStateBound]
          linarith
      -- Step 5: Global squared path budget `∑_{k < K} S_k ≤ Q`.
      have hpath_le_Q : ∀ K, ∑ k ∈ range K, Sseq k ≤ Q := by
        intro K
        dsimp only [Sseq, cyclicCycleSqMotion]
        rw [sum_comm]
        have hsplit : ∀ i : Fin n,
            ∑ k ∈ range K, l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2 =
              (∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
                l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2) +
              ∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
                l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2 :=
          fun i ↦ by
            rw [add_comm]
            exact (sum_filter_add_sum_filter_not (range K) (fun k ↦ isHigh i k) _).symm
        have hhigh_q : ∀ i : Fin n, ∀ k ∈ (range K).filter (fun k ↦ isHigh i k),
            l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2 ≤
              productMaxL1Bound S r₀ G (L : ℝ) Δ δ * cyclicBlockForwardGain f r₀ x₀ k i := by
          intro i k _
          have hpre := cyclicBlock_eq_start_of_le f r₀ x₀ k i le_rfl
          have htrans := cyclicBlock_cycle_transition f r₀ x₀ k i
          have hcons := isConsistentRegretState_cyclicBlock f h₀ (k * n + i.val) i
          have hstep := rmPlus_sq_stepIncrement_le_l1Norm_mul_forwardGain hcons
            (cyclicBlockUtility f r₀ x₀ k i)
          have hr'_eq : rmPlusNextState (cyclicBlockState f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockProfile f r₀ x₀ (k * n + i.val) i)
              (cyclicBlockUtility f r₀ x₀ k i) =
              cyclicBlockState f r₀ x₀ ((k + 1) * n) i := by
            rw [hpre.1, hpre.2, htrans.1]
          have hs_le_W : l1Norm (cyclicBlockState f r₀ x₀ ((k + 1) * n) i) ≤
              productMaxL1Bound S r₀ G (L : ℝ) Δ δ := by
            calc l1Norm (cyclicBlockState f r₀ x₀ ((k + 1) * n) i)
                ≤ Real.sqrt (Fintype.card (S i) : ℝ) * R i (k + 1) :=
                  l1Norm_le_sqrt_card_mul_l2Norm _
              _ ≤ Real.sqrt (Fintype.card (S i) : ℝ) * M i :=
                  mul_le_mul_of_nonneg_left (hR_le_M (k + 1) i) (Real.sqrt_nonneg _)
              _ ≤ productMaxL1Bound S r₀ G (L : ℝ) Δ δ :=
                  le_sup' (fun j : Fin n ↦ Real.sqrt (Fintype.card (S j) : ℝ) * M j) (mem_univ i)
          have hD0 := rmPlus_forwardGain_nonneg hcons (cyclicBlockUtility f r₀ x₀ k i)
          rw [hr'_eq] at hstep
          exact hstep.trans (mul_le_mul_of_nonneg_right hs_le_W hD0)
        calc ∑ i : Fin n, ∑ k ∈ range K, l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2
            = (∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ ¬ isHigh i k),
                l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2) +
              ∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
                l2Norm (cyclicBlockIncrement f r₀ x₀ k i) ^ 2 := by
              rw [← sum_add_distrib]
              exact sum_congr rfl fun i _ ↦ hsplit i
          _ ≤ (∑ i : Fin n, H i ^ 2) +
              ∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
                productMaxL1Bound S r₀ G (L : ℝ) Δ δ * cyclicBlockForwardGain f r₀ x₀ k i :=
              add_le_add (sum_le_sum fun i _ ↦ hlow_q K i)
                (sum_le_sum fun i _ ↦ sum_le_sum fun k hk ↦ hhigh_q i k hk)
          _ = (∑ i : Fin n, H i ^ 2) +
              productMaxL1Bound S r₀ G (L : ℝ) Δ δ *
                ∑ i : Fin n, ∑ k ∈ (range K).filter (fun k ↦ isHigh i k),
                  cyclicBlockForwardGain f r₀ x₀ k i := by
              congr 1
              rw [mul_sum]
              exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
          _ ≤ (∑ i : Fin n, H i ^ 2) +
              productMaxL1Bound S r₀ G (L : ℝ) Δ δ *
                (2 * (Δ + productLowLoss S G (L : ℝ) δ)) := by
              gcongr
              exact hhigh_D K
          _ = Q := by
              dsimp only [Q, productPathBudget, H]
              ring
      exact ⟨hR_le_M, hpath_le_Q⟩
  -- Extend `‖r_{k*n, i}‖₂ ≤ M i` to EVERY activation `t` (since `t` lies inside cycle `t / n`).
  have hall_act : ∀ t i, l2Norm (cyclicBlockState f r₀ x₀ t i) ≤ M i := by
    intro t i
    let k := t / n
    let j := t % n
    have ht : t = k * n + j := by
      dsimp only [k, j]
      rw [mul_comm, Nat.div_add_mod]
    have hj_lt : j < n := Nat.mod_lt t (NeZero.pos n)
    rw [ht]
    by_cases hle : j ≤ i.val
    · rw [(cyclicBlock_eq_start_of_le f r₀ x₀ k i hle).1]
      exact hcore.1 k i
    · have h1 := (cyclicBlock_eq_post_of_gt f r₀ x₀ k i (by omega) hj_lt.le).1
      have h2 := (cyclicBlock_eq_post_of_gt f r₀ x₀ k i i.isLt le_rfl).1
      rw [h1, ← h2, ← Nat.succ_mul]
      exact hcore.1 (k + 1) i
  -- Summability and `tsum ≤ Q`.
  have hS_nonneg : ∀ k, 0 ≤ Sseq k := fun k ↦ sum_nonneg fun i _ ↦ sq_nonneg _
  have hSummable : Summable Sseq := summable_of_sum_range_le hS_nonneg hcore.2
  have hTsum : ∑' k, Sseq k ≤ Q := Real.tsum_le_of_sum_range_le hS_nonneg hcore.2
  -- Finite-time minimum KKT gap rate `∃ k < K, Gap_Π(x^{k+1}) ≤ C_Π √(Q / K)`.
  have hrate : ∀ K : ℕ, 1 ≤ K → ∃ k < K,
      productKKTGap f (cyclicEndProfile f r₀ x₀ (k + 1)) ≤ Cprod * Real.sqrt (Q / (K : ℝ)) := by
    intro K hK
    have hKne : (range K).Nonempty := ⟨0, mem_range.2 (by omega)⟩
    obtain ⟨kMin, hkMin_mem, hkMin⟩ := exists_min_image (range K) Sseq hKne
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
    have hSmin : Sseq kMin ≤ Q / (K : ℝ) := by
      rw [le_div_iff₀ hKpos]
      calc Sseq kMin * (K : ℝ)
          = ∑ _k ∈ range K, Sseq kMin := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ range K, Sseq k := sum_le_sum fun k hk ↦ hkMin k hk
        _ ≤ Q := hcore.2 K
    refine ⟨kMin, mem_range.1 hkMin_mem, ?_⟩
    calc productKKTGap f (cyclicEndProfile f r₀ x₀ (kMin + 1))
        ≤ Cprod * Real.sqrt (Sseq kMin) := cyclicBlock_endpoint_transfer hlip h₀ kMin
      _ ≤ Cprod * Real.sqrt (Q / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hSmin) hCprod0
  -- `ε^{-2}` cycle bound.
  have heps : ∀ ε > 0, ∀ K : ℕ, 1 ≤ K → Cprod ^ 2 * Q / ε ^ 2 ≤ (K : ℝ) →
      ∃ k < K, productKKTGap f (cyclicEndProfile f r₀ x₀ (k + 1)) ≤ ε := by
    intro ε hε K hK hKε
    obtain ⟨k, hk, hgap⟩ := hrate K hK
    refine ⟨k, hk, hgap.trans ?_⟩
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
    rw [← sq_le_sq₀ (mul_nonneg hCprod0 (Real.sqrt_nonneg _)) hε.le, mul_pow,
      Real.sq_sqrt (div_nonneg hQ0 hKpos.le)]
    have h1 : Cprod ^ 2 * Q ≤ (K : ℝ) * ε ^ 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos hε)).1 hKε
      linarith
    rw [mul_div_assoc', div_le_iff₀ hKpos]
    linarith
  -- Asymptotic convergence `Gap_Π(x^{k+1}) → 0`.
  have htendsto : Tendsto (fun k ↦ productKKTGap f (cyclicEndProfile f r₀ x₀ (k + 1)))
      atTop (𝓝 0) := by
    have hS_zero : Tendsto Sseq atTop (𝓝 0) :=
      Nat.cofinite_eq_atTop ▸ hSummable.tendsto_cofinite_zero
    have hupper : Tendsto (fun k ↦ Cprod * Real.sqrt (Sseq k)) atTop (𝓝 0) := by
      have h1 := ((Real.continuous_sqrt.tendsto 0).comp hS_zero).const_mul Cprod
      simpa [Real.sqrt_zero] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun k ↦ ?_)
      (fun k ↦ cyclicBlock_endpoint_transfer hlip h₀ k)
    exact productKKTGap_nonneg f (mem_productSimplex_iff.2 fun i ↦
      (isConsistentRegretState_cyclicBlock f h₀ ((k + 1) * n) i).isMixedStrategy)
  exact ⟨hall_act, ⟨hSummable, hTsum⟩, hrate, heps, htendsto⟩

end CyclicBlockRMPlus

end Papers.arxiv_2608_17417
