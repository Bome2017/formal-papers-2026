module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34273.PathAndSDP

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MotzkinStraus
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.5 (`subsec:sdp-triangles`) & Cycles (`def:cycle-family`): Strengthened Conic Comparison

This module formalizes:
- Definition 6.5 (`def:cycle-family`): the cycle graphs `C_m` (`cycleGraph m`);
- Definition 5.10 (`def:sdp-triangle`) and Equation (`eq:sdp-triangle-comparison`): the
  path-strengthened semidefinite bound `U_SDP^Δ(W)` and its comparison with `MaxCut(W)`,
  `U_SDP(W)`, and `U_CP^Δ(W)`;
- Proposition 5.11 (`prop:small-order-path-equality`): equality `U_CP^Δ(W) = U_SDP^Δ(W)` for
  `2 ≤ n ≤ 4` via explicit 7-cut semimetric decomposition, smallest enclosing ball variance bound,
  and unit-sphere orthogonal lifting;
- Proposition 5.12 (`prop:cone-comparison-examples`): exact evaluation of all four conic bounds on
  complete graphs `K_n` (`n ≥ 2`) and on the five-cycle `C_5`.
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix
open scoped RealInnerProductSpace

/-! ### Cycle Family (`def:cycle-family`) -/

/-- **Definition 6.5 (`def:cycle-family`)**: the `m`-vertex cycle graph `C_m` on `Fin m`, joining
distinct vertices `i, j` when `(i + 1) mod m = j` or `(j + 1) mod m = i`. -/
@[expose] def cycleGraph (m : ℕ) : _root_.SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ((i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Constructive decidability of adjacency in `cycleGraph m`. -/
scoped instance instDecidableRelCycleGraphAdj (m : ℕ) : DecidableRel (cycleGraph m).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ ((i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1)))

/-- Ordered upper-triangular edge of `cycleGraph m` indexed by `k : Fin m` (`3 ≤ m`). -/
@[expose] def cycleUpperEdge {m : ℕ} (hm : 3 ≤ m) (k : Fin m) : Fin m × Fin m :=
  if hk : k.1 + 1 < m then (k, ⟨k.1 + 1, hk⟩) else (⟨0, by omega⟩, k)

theorem cycleUpperEdge_of_lt {m : ℕ} (hm : 3 ≤ m) {k : Fin m} (hk : k.1 + 1 < m) :
    cycleUpperEdge hm k = (k, ⟨k.1 + 1, hk⟩) := difPos hk

theorem cycleUpperEdge_of_not_lt {m : ℕ} (hm : 3 ≤ m) {k : Fin m} (hk : ¬ k.1 + 1 < m) :
    cycleUpperEdge hm k = (⟨0, by omega⟩, k) := difNeg hk

theorem cycleUpperEdge_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (cycleUpperEdge hm) := by
  intro k₁ k₂ heq
  dsimp only [cycleUpperEdge] at heq
  split_ifs at heq with h₁ h₂ h₂
  · exact (Prod.mk.inj heq).1
  · exfalso
    have hfst : k₁.1 = 0 := congrArg Fin.val (Prod.mk.inj heq).1
    have hsnd : k₁.1 + 1 = k₂.1 := congrArg Fin.val (Prod.mk.inj heq).2
    have hk₂ : k₂.1 = m - 1 := by have := k₂.2; omega
    omega
  · exfalso
    have hfst : 0 = k₂.1 := congrArg Fin.val (Prod.mk.inj heq).1
    have hsnd : k₁.1 = k₂.1 + 1 := congrArg Fin.val (Prod.mk.inj heq).2
    have hk₁ : k₁.1 = m - 1 := by have := k₁.2; omega
    omega
  · exact (Prod.mk.inj heq).2

theorem upperPairs_filter_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2) =
      Finset.univ.image (cycleUpperEdge hm) := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, mem_upperPairs, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, _, hmod | hmod⟩
    · have hij1 : i.1 + 1 < m := by
        have hle : i.1 + 1 ≤ j.1 := hlt
        exact lt_of_le_of_lt hle j.2
      rw [Nat.mod_eq_of_lt hij1] at hmod
      refine ⟨i, ?_⟩
      dsimp only [cycleUpperEdge]
      rw [difPos hij1]
      exact Prod.ext rfl (Fin.ext hmod)
    · by_cases hj1 : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hj1] at hmod
        omega
      · have hj_eq : j.1 + 1 = m := by have := j.2; omega
        rw [hj_eq, Nat.mod_self] at hmod
        refine ⟨j, ?_⟩
        dsimp only [cycleUpperEdge]
        rw [difNeg hj1]
        exact Prod.ext (Fin.ext hmod) rfl
  · rintro ⟨k, heq⟩
    dsimp only [cycleUpperEdge] at heq
    split_ifs at heq with hk
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨Nat.lt_succ_self k.1, Fin.ne_of_lt (Nat.lt_succ_self k.1),
        .inl (Nat.mod_eq_of_lt hk)⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hk_eq : k.1 = m - 1 := by have := k.2; omega
      have h0lt : (⟨0, by omega⟩ : Fin m) < k := by change 0 < k.1; omega
      refine ⟨h0lt, h0lt.ne, .inr ?_⟩
      have h1 : k.1 + 1 = m := by omega
      rw [h1, Nat.mod_self]

theorem sum_upperPairs_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    ∑ p ∈ upperPairs m, graphWeightMatrix (cycleGraph m) p.1 p.2 = (m : ℝ) := by
  classical
  have hconv : ∑ p ∈ upperPairs m, graphWeightMatrix (cycleGraph m) p.1 p.2 =
      ((upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not (upperPairs m) (fun p ↦ (cycleGraph m).Adj p.1 p.2)]
    have h0 : ∑ p ∈ (upperPairs m).filter (fun p ↦ ¬ (cycleGraph m).Adj p.1 p.2),
        graphWeightMatrix (cycleGraph m) p.1 p.2 = 0 :=
      Finset.sum_eq_zero fun p hp ↦
        graphWeightMatrix_apply_of_not_adj (Finset.mem_filter.mp hp).2
    have h1 : ∑ p ∈ (upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2),
        graphWeightMatrix (cycleGraph m) p.1 p.2 =
        ((upperPairs m).filter (fun p ↦ (cycleGraph m).Adj p.1 p.2)).card := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_congr rfl fun p hp ↦
        (graphWeightMatrix_apply_of_adj (Finset.mem_filter.mp hp).2).trans Nat.cast_one.symm
    rw [h0, add_zero, h1]
  rw [hconv, upperPairs_filter_cycleGraph hm,
    Finset.card_image_of_injective _ (cycleUpperEdge_injective hm), Finset.card_univ,
    Fintype.card_fin]

/-! ### Path-Strengthened Semidefinite Bound (`def:sdp-triangle`, `eq:sdp-triangle-comparison`) -/

/-- Feasible set of `U_SDP^Δ`: symmetric zero-diagonal matrices `P` with `J - 2 P ∈ 𝕊_+^n` and
`SatisfiesPathIneq P`. -/
@[expose] def sdpDeltaDualSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P ∈ sdpDualSet n ∧ SatisfiesPathIneq P}

/-- **Definition 5.10 (`def:sdp-triangle`)**: path-strengthened semidefinite bound `U_SDP^Δ(W)`. -/
@[expose] noncomputable def uSdpDelta {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
    sdpDeltaDualSet n)

/-- **Definition 5.10 (`def:sdp-triangle`)**: unweighted graph path-strengthened SDP bound
`U_SDP^Δ(G) = U_SDP^Δ(A_G)`. -/
@[expose] noncomputable def uSdpDeltaGraph {n : ℕ} (G : _root_.SimpleGraph (Fin n)) : ℝ :=
  uSdpDelta (graphWeightMatrix G)

theorem uSdpDeltaGraph_eq_uSdpDelta {n : ℕ} (G : _root_.SimpleGraph (Fin n)) :
    uSdpDeltaGraph G = uSdpDelta (graphWeightMatrix G) := rfl

theorem zero_mem_sdpDeltaDualSet (n : ℕ) : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ sdpDeltaDualSet n :=
  ⟨zero_mem_sdpDualSet n, fun _ _ _ _ _ _ ↦ by simp⟩

theorem sdpDeltaDualSet_subset_cpDeltaDualSet (n : ℕ) :
    sdpDeltaDualSet n ⊆ cpDeltaDualSet n :=
  fun _ ⟨hsdp, htri⟩ ↦ ⟨sdpDualSet_subset_cpDualSet n hsdp, htri⟩

theorem isCompact_sdpDeltaDualSet (n : ℕ) : IsCompact (sdpDeltaDualSet n) := by
  refine (isCompact_sdpDualSet n).of_isClosed_subset ?_ (fun _ h ↦ h.1)
  have hcont_entry : ∀ i j : Fin n, Continuous (fun P : Matrix (Fin n) (Fin n) ℝ ↦ P i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have heq : sdpDeltaDualSet n = sdpDualSet n ∩
      (⋂ (i : Fin n) (j : Fin n) (k : Fin n) (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k),
        {P | P i j ≤ P i k + P k j}) := by
    ext P; simp [sdpDeltaDualSet, satisfiesPathIneq_iff]
  rw [heq]
  exact (isCompact_sdpDualSet n).isClosed.inter <|
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (hcont_entry i j) ((hcont_entry i k).add (hcont_entry k j))

theorem isGreatest_uSdpDelta {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    IsGreatest
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        sdpDeltaDualSet n)
      (uSdpDelta W) := by
  have hcont : ContinuousOn
      (fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2)
      (sdpDeltaDualSet n) :=
    (continuous_finset_sum _ fun p _ ↦
      continuous_const.mul ((continuous_apply p.2).comp (continuous_apply p.1))).continuousOn
  obtain ⟨P_opt, hP_opt, hmax⟩ :=
    (isCompact_sdpDeltaDualSet n).exists_isMaxOn ⟨0, zero_mem_sdpDeltaDualSet n⟩ hcont
  have hbdd : BddAbove
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        sdpDeltaDualSet n) :=
    ⟨_, by rintro _ ⟨P, hP, rfl⟩; exact hmax hP⟩
  have hval : uSdpDelta W = ∑ p ∈ upperPairs n, W p.1 p.2 * P_opt p.1 p.2 := by
    refine le_antisymm (csSup_le ⟨_, ⟨0, zero_mem_sdpDeltaDualSet n, rfl⟩⟩ ?_)
      (le_csSup hbdd ⟨P_opt, hP_opt, rfl⟩)
    rintro _ ⟨P, hP, rfl⟩
    exact hmax hP
  refine ⟨⟨P_opt, hP_opt, hval.symm⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [hval]
  exact hmax hP

/-- Cut semimetric matrix `P_S` with entries `(1_S(i) - 1_S(j))^2` lies in `sdpDeltaDualSet n`. -/
theorem cutSemimetric_mem_sdpDeltaDualSet {n : ℕ} (S : Finset (Fin n)) :
    (Matrix.of fun i j : Fin n ↦
      ((if i ∈ S then (1 : ℝ) else 0) - (if j ∈ S then 1 else 0)) ^ 2) ∈ sdpDeltaDualSet n := by
  let ind : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else 0
  let sgn : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else -1
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (ind i - ind j) ^ 2
  refine ⟨⟨?_, fun i ↦ by simp, ?_⟩, fun i j k _ _ _ ↦ ?_⟩
  · ext i j; simp only [transpose_apply, of_apply]; ring
  · have hgram : allOnesMatrix n - (2 : ℝ) • P = Matrix.vecMulVec sgn sgn := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul]
      dsimp [P, sgn, ind, vecMulVec_apply]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj] <;> norm_num
    rw [hgram]
    have hsym : (Matrix.vecMulVec sgn sgn).IsSymm := by
      ext i j; simp [vecMulVec_apply, mul_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
    simp only [star_trivial]
    have hq : v ⬝ᵥ (Matrix.vecMulVec sgn sgn *ᵥ v) = (v ⬝ᵥ sgn) ^ 2 := by
      simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq]; exact sq_nonneg _
  · dsimp only [P, of_apply, ind]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
      simp [hi, hj, hk]

/-- **Equation (`eq:sdp-triangle-comparison`)**:
`MaxCut(W) ≤ U_SDP^Δ(W) ≤ min(U_SDP(W), U_CP^Δ(W))`. -/
theorem sdp_triangle_comparison {n : ℕ} [Fact (2 ≤ n)] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsWeightMatrix W) :
    maxCut W ≤ uSdpDelta W ∧ uSdpDelta W ≤ min (uSdp W) (uCpDelta W) := by
  obtain ⟨⟨P_opt, hP_opt, hval_opt⟩, hmax_delta⟩ := isGreatest_uSdpDelta W
  refine ⟨?_, le_min ?_ ?_⟩
  · rw [maxCut_eq_sup']
    refine Finset.sup'_le properCuts_nonempty _ fun S _ ↦ ?_
    let P_S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
      ((if i ∈ S then (1 : ℝ) else 0) - (if j ∈ S then 1 else 0)) ^ 2
    have hmem := cutSemimetric_mem_sdpDeltaDualSet S
    have hobj : ∑ p ∈ upperPairs n, W p.1 p.2 * P_S p.1 p.2 = cutWeight W S := by
      rw [cutWeight_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not (upperPairs n)
        (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))]
      have h0 : ∑ p ∈ (upperPairs n).filter
          (fun p ↦ ¬ ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))),
          W p.1 p.2 * P_S p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have hnot := (Finset.mem_filter.mp hp).2
          dsimp [P_S]
          by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
          · simp [h1, h2]
          · exact absurd (.inl ⟨h1, h2⟩) hnot
          · exact absurd (.inr ⟨h1, h2⟩) hnot
          · simp [h1, h2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [P_S, h1, h2]
    rw [← hobj]
    exact hmax_delta ⟨P_S, hmem, rfl⟩
  · obtain ⟨_, _, hgreat_sdp, _, _⟩ := prop_sdp_gw hW
    rw [← hval_opt]
    exact hgreat_sdp.2 ⟨P_opt, hP_opt.1, rfl⟩
  · obtain ⟨_, hgreat_cp⟩ := isGreatest_uCpDelta W
    rw [← hval_opt]
    exact hgreat_cp ⟨P_opt, sdpDeltaDualSet_subset_cpDeltaDualSet n hP_opt, rfl⟩

/-! ### Small-Order Path Equality (`prop:small-order-path-equality`) -/

/-- Indicator of the 7 canonical cuts (`{0}, {1}, {2}, {3}, {0,1}, {0,2}, {0,3}`) on `Fin 4`. -/
private def sevenCutInd (t : Fin 7) (a : Fin 4) : ℝ :=
  match t.1 with
  | 0 => if a.1 = 0 then 1 else 0
  | 1 => if a.1 = 1 then 1 else 0
  | 2 => if a.1 = 2 then 1 else 0
  | 3 => if a.1 = 3 then 1 else 0
  | 4 => if a.1 = 0 ∨ a.1 = 1 then 1 else 0
  | 5 => if a.1 = 0 ∨ a.1 = 2 then 1 else 0
  | _ => if a.1 = 0 ∨ a.1 = 3 then 1 else 0

/-- Explicit Deza–Laurent 7-cut decomposition of any semimetric `Q` on `Fin 4`. -/
private theorem semimetric_fin4_cut_decomp {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hSymm : Q.IsSymm) (hDiag : ∀ a, Q a a = 0) (_hNonneg : ∀ a b, 0 ≤ Q a b)
    (hTri : ∀ a b c : Fin 4, Q a b ≤ Q a c + Q c b) :
    ∃ w : Fin 7 → ℝ, (∀ t, 0 ≤ w t) ∧
      ∀ a b : Fin 4, Q a b = ∑ t : Fin 7, w t * (sevenCutInd t a - sevenCutInd t b) ^ 2 := by
  let s1 := Q 0 1 + Q 2 3
  let s2 := Q 0 2 + Q 1 3
  let s3 := Q 0 3 + Q 1 2
  let M := max s1 (max s2 s3)
  let w : Fin 7 → ℝ := fun t ↦
    match t.1 with
    | 0 => (1 / 2 : ℝ) * ((Q 0 1 + Q 0 2 + Q 0 3) - M)
    | 1 => (1 / 2 : ℝ) * ((Q 1 0 + Q 1 2 + Q 1 3) - M)
    | 2 => (1 / 2 : ℝ) * ((Q 2 0 + Q 2 1 + Q 2 3) - M)
    | 3 => (1 / 2 : ℝ) * ((Q 3 0 + Q 3 1 + Q 3 2) - M)
    | 4 => (1 / 2 : ℝ) * (M - s1)
    | 5 => (1 / 2 : ℝ) * (M - s2)
    | _ => (1 / 2 : ℝ) * (M - s3)
  have hsym : ∀ a b : Fin 4, Q a b = Q b a := fun a b ↦ Matrix.IsSymm.ext_iff.mp hSymm b a
  have hM1 : s1 ≤ M := le_max_left _ _
  have hM2 : s2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : s3 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨w, fun t ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases t
    · have : M ≤ Q 0 1 + Q 0 2 + Q 0 3 := max_le (by linarith [hTri 2 3 0, hsym 2 0])
        (max_le (by linarith [hTri 1 3 0, hsym 1 0]) (by linarith [hTri 1 2 0, hsym 1 0]))
      change 0 ≤ (1 / 2 : ℝ) * ((Q 0 1 + Q 0 2 + Q 0 3) - M); linarith
    · have : M ≤ Q 1 0 + Q 1 2 + Q 1 3 := max_le (by linarith [hTri 2 3 1, hsym 2 1, hsym 0 1])
        (max_le (by linarith [hTri 0 2 1, hsym 0 1]) (by linarith [hTri 0 3 1, hsym 0 1]))
      change 0 ≤ (1 / 2 : ℝ) * ((Q 1 0 + Q 1 2 + Q 1 3) - M); linarith
    · have : M ≤ Q 2 0 + Q 2 1 + Q 2 3 := max_le (by linarith [hTri 0 1 2, hsym 0 2])
        (max_le (by linarith [hTri 1 3 2, hsym 1 2, hsym 0 2])
          (by linarith [hTri 0 3 2, hsym 0 2, hsym 1 2]))
      change 0 ≤ (1 / 2 : ℝ) * ((Q 2 0 + Q 2 1 + Q 2 3) - M); linarith
    · have : M ≤ Q 3 0 + Q 3 1 + Q 3 2 := max_le (by linarith [hTri 0 1 3, hsym 0 3, hsym 2 3])
        (max_le (by linarith [hTri 0 2 3, hsym 0 3, hsym 1 3])
          (by linarith [hTri 1 2 3, hsym 1 3, hsym 0 3]))
      change 0 ≤ (1 / 2 : ℝ) * ((Q 3 0 + Q 3 1 + Q 3 2) - M); linarith
    · change 0 ≤ (1 / 2 : ℝ) * (M - s1); linarith
    · change 0 ≤ (1 / 2 : ℝ) * (M - s2); linarith
    · change 0 ≤ (1 / 2 : ℝ) * (M - s3); linarith
  · have hsum7 : ∀ f : Fin 7 → ℝ, ∑ t : Fin 7, f t =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f ↦ by
      simp [Fin.sum_univ_succ]; ring
    rw [hsum7]
    have h01 := hsym 0 1; have h02 := hsym 0 2; have h03 := hsym 0 3
    have h12 := hsym 1 2; have h13 := hsym 1 3; have h23 := hsym 2 3
    have hd0 := hDiag 0; have hd1 := hDiag 1; have hd2 := hDiag 2; have hd3 := hDiag 3
    fin_cases a <;> fin_cases b <;>
      (dsimp [w, sevenCutInd, s1, s2, s3]; norm_num; linarith)

/-- Weighted variance identity in an inner product space: for `∑_i a_i = 1` and `c = ∑_i a_i • y_i`,
`∑_i a_i ‖y_i - c‖^2 = ∑_{i < j} a_i a_j ‖y_i - y_j‖^2`. -/
private theorem sum_norm_sub_mean_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (y : Fin n → E) (a : Fin n → ℝ) (ha_sum : ∑ i : Fin n, a i = 1) :
    ∑ i : Fin n, a i * ‖y i - ∑ j : Fin n, a j • y j‖ ^ 2 =
      ∑ p ∈ upperPairs n, a p.1 * a p.2 * ‖y p.1 - y p.2‖ ^ 2 := by
  set c : E := ∑ j : Fin n, a j • y j
  have h1 : ∀ i : Fin n, ‖y i - c‖ ^ 2 = ‖y i‖ ^ 2 - 2 * ⟪y i, c⟫ + ‖c‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real]
  have hsum_yc : ∑ i : Fin n, a i * ⟪y i, c⟫ = ‖c‖ ^ 2 := by
    have : ⟪c, c⟫ = ∑ i : Fin n, a i * ⟪y i, c⟫ := by
      dsimp [c]; rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
    rw [← this, real_inner_self_eq_norm_sq]
  have hlhs : ∑ i : Fin n, a i * ‖y i - c‖ ^ 2 = ∑ i : Fin n, a i * ‖y i‖ ^ 2 - ‖c‖ ^ 2 := by
    simp_rw [h1]
    have hexp : ∑ i : Fin n, a i * (‖y i‖ ^ 2 - 2 * ⟪y i, c⟫ + ‖c‖ ^ 2) =
        ∑ i : Fin n, a i * ‖y i‖ ^ 2 - 2 * ∑ i : Fin n, a i * ⟪y i, c⟫ +
          (∑ i : Fin n, a i) * ‖c‖ ^ 2 := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, hsum_yc, ha_sum]; ring
  have hdouble : ∑ i : Fin n, ∑ j : Fin n, a i * a j * ‖y i - y j‖ ^ 2 =
      2 * (∑ i : Fin n, a i * ‖y i‖ ^ 2 - ‖c‖ ^ 2) := by
    have hdiff : ∀ i j : Fin n, ‖y i - y j‖ ^ 2 = ‖y i‖ ^ 2 + ‖y j‖ ^ 2 - 2 * ⟪y i, y j⟫ :=
      fun i j ↦ by rw [norm_sub_sq_real]; ring
    simp_rw [hdiff]
    have hc_norm : ‖c‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, a i * a j * ⟪y i, y j⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [c]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]; ring
    have hs1 : ∑ i : Fin n, ∑ j : Fin n, a i * a j * ‖y i‖ ^ 2 =
        ∑ i : Fin n, a i * ‖y i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : ∑ j : Fin n, a i * a j * ‖y i‖ ^ 2 = (∑ j : Fin n, a j) * (a i * ‖y i‖ ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, ha_sum, one_mul]
    have hs2 : ∑ i : Fin n, ∑ j : Fin n, a i * a j * ‖y j‖ ^ 2 =
        ∑ j : Fin n, a j * ‖y j‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have : ∑ i : Fin n, a i * a j * ‖y j‖ ^ 2 = (∑ i : Fin n, a i) * (a j * ‖y j‖ ^ 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this, ha_sum, one_mul]
    calc ∑ i : Fin n, ∑ j : Fin n, a i * a j * (‖y i‖ ^ 2 + ‖y j‖ ^ 2 - 2 * ⟪y i, y j⟫)
        = (∑ i, ∑ j, a i * a j * ‖y i‖ ^ 2) + (∑ i, ∑ j, a i * a j * ‖y j‖ ^ 2) -
            2 * ∑ i, ∑ j, a i * a j * ⟪y i, y j⟫ := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 2 * (∑ i : Fin n, a i * ‖y i‖ ^ 2 - ‖c‖ ^ 2) := by rw [hs1, hs2, hc_norm]; ring
  -- Split double sum into upperPairs, swap, and diagonal!
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, a i * a j * ‖y i - y j‖ ^ 2 =
      2 * ∑ p ∈ upperPairs n, a p.1 * a p.2 * ‖y p.1 - y p.2‖ ^ 2 := by
    let Qm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ‖y i - y j‖ ^ 2
    have hQsym : Qm.IsSymm := by ext i j; simp [Qm, norm_sub_rev]
    have hQdiag : ∀ i, Qm i i = 0 := fun i ↦ by simp [Qm]
    have hquad := quadForm_allOnes_sub_two hQsym hQdiag a
    -- Notice a ⬝ᵥ (Qm *ᵥ a) = ∑_i ∑_j a_i a_j ‖y_i - y_j‖^2:
    have haQa : a ⬝ᵥ (Qm *ᵥ a) = ∑ i : Fin n, ∑ j : Fin n, a i * a j * ‖y i - y j‖ ^ 2 := by
      simp only [Qm, dotProduct, mulVec, of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have ha1a : a ⬝ᵥ (allOnesMatrix n *ᵥ a) = (∑ i : Fin n, a i) ^ 2 := by
      simp [dotProduct, mulVec, ← Finset.sum_mul, sq]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      ha1a, haQa] at hquad
    dsimp only [Qm, of_apply] at hquad
    linarith
  linarith

/-- **Smallest enclosing ball variance theorem**: for `2 ≤ n` and any `y : Fin n → E` in a
finite-dimensional real Hilbert space, if `∑_{i < j} a_i a_j ‖y_i - y_j‖^2 ≤ 1` for every
probability vector `a ≥ 0` (`∑_i a_i = 1`), then there exists `c : E` with `‖y_i - c‖ ≤ 1` for all
`i : Fin n`. -/
private theorem exists_enclosing_unit_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} [Fact (2 ≤ n)]
    (y : Fin n → E)
    (hvar : ∀ a : Fin n → ℝ, (∀ i, 0 ≤ a i) → ∑ i : Fin n, a i = 1 →
      ∑ p ∈ upperPairs n, a p.1 * a p.2 * ‖y p.1 - y p.2‖ ^ 2 ≤ 1) :
    ∃ c : E, ∀ i : Fin n, ‖y i - c‖ ^ 2 ≤ 1 := by
  have hn2 : 2 ≤ n := Fact.out
  let i₀ : Fin n := ⟨0, by omega⟩
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let f : E → ℝ := fun c ↦ Finset.univ.sup' huniv_ne fun i ↦ ‖y i - c‖ ^ 2
  have hf_cont : Continuous f := by
    have hsup : Continuous (Finset.univ.sup' huniv_ne fun i : Fin n ↦ fun c : E ↦ ‖y i - c‖ ^ 2) :=
      Continuous.finset_sup' huniv_ne fun i _ ↦ ((continuous_const.sub continuous_id).norm).pow 2
    convert hsup using 1
    ext c
    simp [f, Finset.sup'_apply]
  set M : ℝ := 2 * (∑ i : Fin n, ‖y i‖) + 1
  have hM_pos : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨c₀, hc₀_ball, hc₀_min⟩ :=
    (ProperSpace.isCompact_closedBall (0 : E) M).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hM_pos) hf_cont.continuousOn
  -- Global minimality of c₀ over all c : E!
  have hc₀_global : ∀ c : E, f c₀ ≤ f c := by
    intro c
    by_cases hc : c ∈ Metric.closedBall (0 : E) M
    · exact hc₀_min hc
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hc
      have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) M := Metric.mem_closedBall_self hM_pos
      have hc₀_le_0 : f c₀ ≤ f 0 := hc₀_min h0_mem
      have hf0_le : f 0 ≤ (∑ i : Fin n, ‖y i‖) ^ 2 := by
        refine Finset.sup'_le huniv_ne _ fun i _ ↦ ?_
        rw [sub_zero]
        have hle : ‖y i‖ ≤ ∑ j : Fin n, ‖y j‖ :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (y j)) (Finset.mem_univ i)
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hyi₀_le : ‖y i₀‖ ≤ ∑ j : Fin n, ‖y j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (y j)) (Finset.mem_univ i₀)
      have hnorm_ge : ∑ j : Fin n, ‖y j‖ + 1 ≤ ‖y i₀ - c‖ := by
        have htri := norm_sub_norm_le c (y i₀)
        rw [norm_sub_rev] at htri
        dsimp [M] at hc
        linarith
      have hsq_ge : (∑ j : Fin n, ‖y j‖) ^ 2 ≤ ‖y i₀ - c‖ ^ 2 := by
        have h1 : ∑ j : Fin n, ‖y j‖ ≤ ‖y i₀ - c‖ := by linarith
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h1 2
      have hle_fc : ‖y i₀ - c‖ ^ 2 ≤ f c :=
        Finset.le_sup' (fun i ↦ ‖y i - c‖ ^ 2) (Finset.mem_univ i₀)
      linarith
  -- Active boundary indices Act = {i | ‖y_i - c₀‖^2 = f c₀}.
  classical
  set R_sq : ℝ := f c₀
  let Act : Finset (Fin n) := Finset.univ.filter fun i ↦ ‖y i - c₀‖ ^ 2 = R_sq
  have hAct_ne : Act.Nonempty := by
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' huniv_ne (fun i ↦ ‖y i - c₀‖ ^ 2)
    exact ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max.symm⟩⟩
  -- Show c₀ ∈ convexHull ℝ (y '' Act) by Hahn-Banach separation if c₀ ∉ convexHull!
  have hc₀_mem_hull : c₀ ∈ convexHull ℝ (y '' (Act : Set (Fin n))) := by
    by_contra hnot
    have hfin : (y '' (Act : Set (Fin n))).Finite := (Act.finite_toSet).image y
    have hcomp_hull : IsCompact (convexHull ℝ (y '' (Act : Set (Fin n)))) :=
      hfin.isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨L, u, hLu, hu_lt⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp_hull.isClosed hnot
    let v : E := (InnerProductSpace.toDual ℝ E).symm L
    have hv_pos : ∀ i ∈ Act, 0 < ⟪v, y i - c₀⟫ := fun i hi ↦ by
      have hy_mem : y i ∈ convexHull ℝ (y '' (Act : Set (Fin n))) :=
        subset_convexHull ℝ _ ⟨i, hi, rfl⟩
      have hLyi := hu_lt (y i) hy_mem
      have hinner : ⟪v, y i - c₀⟫ = L (y i) - L c₀ := by
        rw [← map_sub L, InnerProductSpace.toDual_symm_apply]
      linarith
    have hv_ne : v ≠ 0 := by
      obtain ⟨i₁, hi₁⟩ := hAct_ne
      intro hv0
      have := hv_pos i₁ hi₁
      rw [hv0, inner_zero_left] at this
      exact lt_irrefl 0 this
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    -- Step size t > 0 decreasing ‖y_i - (c₀ + t • v)‖^2 below R_sq for ALL i : Fin n!
    let bound_i (i : Fin n) : ℝ :=
      if h : i ∈ Act then ⟪v, y i - c₀⟫ / ‖v‖ ^ 2
      else (R_sq - ‖y i - c₀‖ ^ 2) / (2 * ‖v‖ * ‖y i - c₀‖ + 2 * ‖v‖ ^ 2 + 1)
    have hbound_pos : ∀ i : Fin n, 0 < bound_i i := fun i ↦ by
      dsimp [bound_i]
      split_ifs with hi
      · exact div_pos (hv_pos i hi) hv_sq_pos
      · have hle_R : ‖y i - c₀‖ ^ 2 ≤ R_sq :=
          Finset.le_sup' (fun j ↦ ‖y j - c₀‖ ^ 2) (Finset.mem_univ i)
        have hne_R : ‖y i - c₀‖ ^ 2 ≠ R_sq :=
          fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        have hpos_gap : 0 < R_sq - ‖y i - c₀‖ ^ 2 := sub_pos.mpr (lt_of_le_of_ne hle_R hne_R)
        exact div_pos hpos_gap (by positivity)
    set t : ℝ := min 1 (Finset.univ.inf' huniv_ne bound_i)
    have ht_pos : 0 < t := lt_min zero_lt_one
      ((Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hbound_pos i)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_b : ∀ i : Fin n, t ≤ bound_i i := fun i ↦
      (min_le_right _ _).trans (Finset.inf'_le bound_i (Finset.mem_univ i))
    have hstrict : f (c₀ + t • v) < R_sq := by
      refine (Finset.sup'_lt_iff huniv_ne).mpr fun i _ ↦ ?_
      have heq_norm : ‖y i - (c₀ + t • v)‖ ^ 2 =
          ‖y i - c₀‖ ^ 2 - 2 * t * ⟪v, y i - c₀⟫ + t ^ 2 * ‖v‖ ^ 2 := by
        rw [show y i - (c₀ + t • v) = (y i - c₀) - t • v by abel, norm_sub_sq_real,
          real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
          real_inner_comm]
        ring
      rw [heq_norm]
      by_cases hi : i ∈ Act
      · have hR_eq : ‖y i - c₀‖ ^ 2 = R_sq := (Finset.mem_filter.mp hi).2
        have htb : t ≤ ⟪v, y i - c₀⟫ / ‖v‖ ^ 2 := by simpa [bound_i, hi] using ht_le_b i
        have htv : t * ‖v‖ ^ 2 ≤ ⟪v, y i - c₀⟫ := (le_div_iff₀ hv_sq_pos).mp htb
        have h1 : t ^ 2 * ‖v‖ ^ 2 ≤ t * ⟪v, y i - c₀⟫ := by
          calc t ^ 2 * ‖v‖ ^ 2 = t * (t * ‖v‖ ^ 2) := by ring
            _ ≤ t * ⟪v, y i - c₀⟫ := mul_le_mul_of_nonneg_left htv ht_pos.le
        have h2 : 0 < t * ⟪v, y i - c₀⟫ := mul_pos ht_pos (hv_pos i hi)
        linarith
      · have htb : t ≤ (R_sq - ‖y i - c₀‖ ^ 2) /
            (2 * ‖v‖ * ‖y i - c₀‖ + 2 * ‖v‖ ^ 2 + 1) := by
          simpa [bound_i, hi] using ht_le_b i
        have hden_pos : 0 < 2 * ‖v‖ * ‖y i - c₀‖ + 2 * ‖v‖ ^ 2 + 1 := by positivity
        have hmul := (le_div_iff₀ hden_pos).mp htb
        have hcs : -⟪v, y i - c₀⟫ ≤ ‖v‖ * ‖y i - c₀‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm v (y i - c₀))
        have ht2_le : t ^ 2 * ‖v‖ ^ 2 ≤ t * ‖v‖ ^ 2 := by
          calc t ^ 2 * ‖v‖ ^ 2 = t * (t * ‖v‖ ^ 2) := by ring
            _ ≤ 1 * (t * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_right ht_le1 (by positivity)
            _ = t * ‖v‖ ^ 2 := one_mul _
        have h2t_cs : -2 * t * ⟪v, y i - c₀⟫ ≤ t * (2 * ‖v‖ * ‖y i - c₀‖) := by
          nlinarith [ht_pos, hcs]
        nlinarith [ht_pos]
    exact not_lt_of_ge (hc₀_global (c₀ + t • v)) hstrict
  -- Express c₀ as a convex combination on Act, extend by 0 outside Act, and apply variance bound!
  rw [← Finset.coe_image, Finset.convexHull_eq] at hc₀_mem_hull
  obtain ⟨w_act, hw_nn, hw_sum, hw_cm⟩ := hc₀_mem_hull
  dsimp [Finset.centerMass] at hw_cm
  rw [hw_sum, inv_one, one_smul] at hw_cm
  -- Pull w_act back from Act.image y to Fin n by choosing one preimage in Act per point z ∈
  -- Act.image y!
  let pickAct (z : E) : Fin n :=
    if hz : z ∈ Act.image y then (Finset.mem_image.mp hz).choose else i₀
  have hpick_mem : ∀ z ∈ Act.image y, pickAct z ∈ Act ∧ y (pickAct z) = z := fun z hz ↦ by
    dsimp [pickAct]; rw [difPos hz]; exact (Finset.mem_image.mp hz).choose_spec
  let a : Fin n → ℝ := fun i ↦
    ∑ z ∈ (Act.image y).filter (fun z ↦ pickAct z = i), w_act z
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦
    Finset.sum_nonneg fun z hz ↦ hw_nn z (Finset.mem_filter.mp hz).1
  have ha_sum : ∑ i : Fin n, a i = 1 := by
    dsimp [a]
    rw [Finset.sum_fiberwise_of_maps_to (g := pickAct) (fun _ _ ↦ Finset.mem_univ _), hw_sum]
  have ha_mean : ∑ i : Fin n, a i • y i = c₀ := by
    dsimp [a]
    simp_rw [Finset.sum_smul]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Act.image y) (t := Finset.univ)
      (g := pickAct) (f := fun z ↦ w_act z • y (pickAct z)) (fun _ _ ↦ Finset.mem_univ _)
    have hcongr : ∑ i : Fin n,
        ∑ z ∈ (Act.image y).filter (fun z ↦ pickAct z = i), w_act z • y i =
        ∑ i : Fin n,
        ∑ z ∈ (Act.image y).filter (fun z ↦ pickAct z = i), w_act z • y (pickAct z) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun z hz ↦ by
        rw [(Finset.mem_filter.mp hz).2]
    rw [hcongr, hfib, ← hw_cm]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [(hpick_mem z hz).2]
  have ha_act : ∀ i : Fin n, a i ≠ 0 → ‖y i - c₀‖ ^ 2 = R_sq := by
    intro i hai
    obtain ⟨z, hz, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hai
    obtain ⟨hz_img, hpick_eq⟩ := Finset.mem_filter.mp hz
    have hi_act : i ∈ Act := hpick_eq ▸ (hpick_mem z hz_img).1
    exact (Finset.mem_filter.mp hi_act).2
  have hR_eq_var : R_sq = ∑ i : Fin n, a i * ‖y i - c₀‖ ^ 2 := by
    have hterm : ∀ i : Fin n, a i * ‖y i - c₀‖ ^ 2 = a i * R_sq := fun i ↦ by
      by_cases h0 : a i = 0
      · simp [h0]
      · rw [ha_act i h0]
    simp_rw [hterm, ← Finset.sum_mul, ha_sum, one_mul]
  have hR_le_1 : R_sq ≤ 1 := by
    rw [hR_eq_var, ← ha_mean, sum_norm_sub_mean_sq_eq y a ha_sum]
    exact hvar a ha_nn ha_sum
  exact ⟨c₀, fun i ↦ (Finset.le_sup' (fun j ↦ ‖y j - c₀‖ ^ 2) (Finset.mem_univ i)).trans hR_le_1⟩

/-- **Proposition 5.11 (`prop:small-order-path-equality`)**: for every weight matrix `W` of order
`2 ≤ n ≤ 4`, `U_CP^Δ(W) = U_SDP^Δ(W)`, and hence `log_2 aR_F(WT(Q)) ≤ U_SDP^Δ(W)` over every field
`F`. -/
theorem prop_small_order_path_equality {n : ℕ} [Fact (2 ≤ n)] (hn4 : n ≤ 4) :
    (∀ {W : Matrix (Fin n) (Fin n) ℝ}, IsWeightMatrix W → uCpDelta W = uSdpDelta W) ∧
    (∀ (F : Type*) [Field F] {Q : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q →
      have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
      Real.logb 2 (asymptoticRank (weightedGraphTensor F Q)) ≤ uSdpDelta (logWeightMatrix Q)) := by
  have hn2 : 2 ≤ n := Fact.out
  have hmain : ∀ {W : Matrix (Fin n) (Fin n) ℝ}, IsWeightMatrix W → uCpDelta W = uSdpDelta W := by
    intro W hW
    refine le_antisymm ?_ ((sdp_triangle_comparison hW).2.trans (min_le_right _ _))
    obtain ⟨⟨P, ⟨⟨hPW, hPcop⟩, hPtri⟩, hPval⟩, _⟩ := isGreatest_uCpDelta W
    obtain ⟨_, hmax_sdp⟩ := isGreatest_uSdpDelta W
    -- Step 1: Embed Fin n into Fin 4 by duplicating vertex 0 and decompose into 7 cuts!
    let emb : Fin 4 → Fin n := fun a ↦
      if ha : a.1 < n then ⟨a.1, ha⟩ else ⟨0, by omega⟩
    let Q4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b ↦ P (emb a) (emb b)
    have hQ4_sym : Q4.IsSymm := by
      ext a b; simp [Q4, Matrix.IsSymm.ext_iff.mp hPW.symm (emb b) (emb a)]
    have hQ4_diag : ∀ a, Q4 a a = 0 := fun a ↦ hPW.diag_zero (emb a)
    have hQ4_nn : ∀ a b, 0 ≤ Q4 a b := fun a b ↦ hPW.nonneg (emb a) (emb b)
    have hQ4_tri : ∀ a b c : Fin 4, Q4 a b ≤ Q4 a c + Q4 c b := fun a b c ↦ by
      dsimp only [Q4, of_apply]
      by_cases hab : emb a = emb b
      · rw [hab, hPW.diag_zero]
        exact add_nonneg (hPW.nonneg _ _) (hPW.nonneg _ _)
      · by_cases hac : emb a = emb c
        · rw [← hac, hPW.diag_zero, zero_add]
        · by_cases hbc : emb b = emb c
          · rw [← hbc, hPW.diag_zero, add_zero]
          · exact hPtri (emb a) (emb b) (emb c) hab hac hbc
    obtain ⟨w, hw_nn, hw_eq⟩ := semimetric_fin4_cut_decomp hQ4_sym hQ4_diag hQ4_nn hQ4_tri
    let idx : Fin n → Fin 4 := fun i ↦ ⟨i.1, by omega⟩
    have hemb_idx : ∀ i : Fin n, emb (idx i) = i := fun i ↦ by
      simp [emb, idx, i.2]
    let y : Fin n → EuclideanSpace ℝ (Fin 7) := fun i ↦
      WithLp.toLp 2 fun t : Fin 7 ↦ 2 * Real.sqrt (w t) * sevenCutInd t (idx i)
    have hy_dist : ∀ i j : Fin n, ‖y i - y j‖ ^ 2 = 4 * P i j := fun i j ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ t : Fin 7, ‖(y i - y j) t‖ ^ 2 =
          4 * (w t * (sevenCutInd t (idx i) - sevenCutInd t (idx j)) ^ 2) := fun t ↦ by
        simp only [y, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have h1 : (2 * Real.sqrt (w t) * sevenCutInd t (idx i) -
            2 * Real.sqrt (w t) * sevenCutInd t (idx j)) ^ 2 =
            4 * (Real.sqrt (w t)) ^ 2 * (sevenCutInd t (idx i) - sevenCutInd t (idx j)) ^ 2 := by
          ring
        rw [h1, Real.sq_sqrt (hw_nn t)]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← hw_eq (idx i) (idx j)]
      simp [Q4, hemb_idx]
    -- Step 2: Copositivity bounds variance by 1, yielding smallest enclosing ball radius ≤ 1!
    have hvar : ∀ a : Fin n → ℝ, (∀ i, 0 ≤ a i) → ∑ i : Fin n, a i = 1 →
        ∑ p ∈ upperPairs n, a p.1 * a p.2 * ‖y p.1 - y p.2‖ ^ 2 ≤ 1 := by
      intro a ha_nn ha_sum
      have hcop := hPcop a ha_nn
      rw [quadForm_allOnes_sub_two hPW.symm hPW.diag_zero a, ha_sum, one_pow] at hcop
      have hrew : ∑ p ∈ upperPairs n, a p.1 * a p.2 * ‖y p.1 - y p.2‖ ^ 2 =
          4 * ∑ p ∈ upperPairs n, a p.1 * a p.2 * P p.1 p.2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [hy_dist p.1 p.2]; ring
      linarith
    obtain ⟨c, hc_le1⟩ := exists_enclosing_unit_ball y hvar
    -- Step 3: Lift to unit vectors u_i = (y_i - c, 2 √d_i e_i) in EuclideanSpace ℝ (Fin 7 ⊕ Fin n)!
    let d : Fin n → ℝ := fun i ↦ (1 - ‖y i - c‖ ^ 2) / 4
    have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ div_nonneg (sub_nonneg.mpr (hc_le1 i)) (by norm_num)
    let u : Fin n → EuclideanSpace ℝ (Fin 7 ⊕ Fin n) := fun i ↦
      WithLp.toLp 2 fun s ↦
        match s with
        | .inl t => (y i - c) t
        | .inr k => if k = i then 2 * Real.sqrt (d i) else 0
    have hu_unit : ∀ i : Fin n, ⟪u i, u i⟫ = 1 := fun i ↦ by
      rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      have hL : ∑ t : Fin 7, ‖u i (.inl t)‖ ^ 2 = ‖y i - c‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
      have hR : ∑ k : Fin n, ‖u i (.inr k)‖ ^ 2 = 4 * d i := by
        rw [Finset.sum_eq_single i]
        · simp only [u, ↓reduceIte, Real.norm_eq_abs, sq_abs, mul_pow,
            Real.sq_sqrt (hd_nn i)]
          ring
        · intro k _ hki; simp [u, hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR]; dsimp [d]; ring
    have hu_dist : ∀ {i j : Fin n}, i ≠ j → ‖u i - u j‖ ^ 2 = 4 * (P i j + d i + d j) := by
      intro i j hij
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      have hL : ∑ t : Fin 7, ‖(u i - u j) (.inl t)‖ ^ 2 = ‖y i - y j‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [u, PiLp.sub_apply]
        congr 2; ring
      have hR : ∑ k : Fin n, ‖(u i - u j) (.inr k)‖ ^ 2 = 4 * d i + 4 * d j := by
        have hpair : ∑ k ∈ ({i, j} : Finset (Fin n)), ‖(u i - u j) (.inr k)‖ ^ 2 =
            4 * d i + 4 * d j := by
          rw [Finset.sum_pair hij]
          simp only [u, PiLp.sub_apply, ↓reduceIte, hij, hij.symm, sub_zero,
            zero_sub, norm_neg, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hd_nn i),
            Real.sq_sqrt (hd_nn j)]
          ring
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n))), hpair]
        intro k _ hk
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [u, hk.1, hk.2]
      rw [hL, hR, hy_dist i j]; ring
    let P' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (1 - ⟪u i, u j⟫) / 2
    have hP'_off : ∀ {i j : Fin n}, i ≠ j → P' i j = P i j + d i + d j := by
      intro i j hij
      have hns := norm_sub_sq_real (u i) (u j)
      have h1 : ‖u i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hu_unit i]
      have h2 : ‖u j‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hu_unit j]
      rw [hu_dist hij, h1, h2] at hns
      dsimp [P']; linarith
    have hP'_mem : P' ∈ sdpDeltaDualSet n := by
      refine ⟨⟨?_, fun i ↦ by dsimp [P']; rw [hu_unit i]; norm_num, ?_⟩, fun i j k hij hik hjk ↦ ?_⟩
      · ext i j; simp only [transpose_apply, P', of_apply]; rw [real_inner_comm]
      · have hgram : allOnesMatrix n - (2 : ℝ) • P' = Matrix.of fun i j ↦ ⟪u i, u j⟫ := by
          ext i j; simp [P']; ring
        rw [hgram]
        have hsym : (Matrix.of fun i j ↦ ⟪u i, u j⟫).IsSymm := by
          ext i j; simp only [transpose_apply, of_apply]; rw [real_inner_comm]
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
        simp only [star_trivial]
        have hq : v ⬝ᵥ ((Matrix.of fun i j ↦ ⟪u i, u j⟫) *ᵥ v) = ‖∑ i : Fin n, v i • u i‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          simp only [dotProduct, mulVec, of_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [real_inner_smul_left, real_inner_smul_right]; ring
        rw [hq]; exact sq_nonneg _
      · rw [hP'_off hij, hP'_off hik, hP'_off hjk.symm]
        linarith [hPtri i j k hij hik hjk, hd_nn k]
    dsimp only at hPval
    rw [← hPval]
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans (hmax_sdp ⟨P', hP'_mem, rfl⟩)
    have hne := (mem_upperPairs.mp hp).ne
    refine mul_le_mul_of_nonneg_left ?_ (hW.nonneg p.1 p.2)
    rw [hP'_off hne]
    linarith [hd_nn p.1, hd_nn p.2]
  refine ⟨hmain, fun F _ {Q} hQ ↦ ?_⟩
  have : NeZero n := ⟨by omega⟩
  exact ((thm_weighted_cp F).1 hQ).2.trans_eq (hmain (isWeightMatrix_logWeightMatrix hQ))

/-! ### Complete Graphs and the Five-Cycle (`prop:cone-comparison-examples`) -/

private theorem cycleGraph5_triangle_free :
    ∀ a b c : Fin 5,
      ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj a c ∧ (cycleGraph 5).Adj b c) := by
  decide

/-- Minimal polynomial `4 cos(π/5)^2 - 2 cos(π/5) - 1 = 0` and positivity `0 < cos(π/5)`. -/
private theorem cos_pi_div_five_quad :
    0 < Real.cos (Real.pi / 5) ∧
      4 * (Real.cos (Real.pi / 5)) ^ 2 - 2 * Real.cos (Real.pi / 5) - 1 = 0 := by
  set c := Real.cos (Real.pi / 5)
  have hpi := Real.pi_pos
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h32 : Real.cos (3 * (Real.pi / 5)) = -Real.cos (2 * (Real.pi / 5)) := by
    have : 3 * (Real.pi / 5) = Real.pi - 2 * (Real.pi / 5) := by ring
    rw [this, Real.cos_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at h32
  have hfac : (c + 1) * (4 * c ^ 2 - 2 * c - 1) = 0 := by linarith
  exact ⟨hc_pos, (mul_eq_zero.mp hfac).resolve_left (by linarith)⟩

/-- **Proposition 5.12 (`prop:cone-comparison-examples`)**: exact evaluation of `U_SDP^Δ`, `U_SDP`,
`U_CP^Δ`, and `U_CP` on complete graphs `K_n` (`n ≥ 2`) and on the five-cycle `C_5`. -/
theorem prop_cone_comparison_examples :
    (∀ (n : ℕ) [Fact (2 ≤ n)],
      uSdpDeltaGraph (⊤ : _root_.SimpleGraph (Fin n)) = (n : ℝ) ^ 2 / 4 ∧
      uSdpGraph (⊤ : _root_.SimpleGraph (Fin n)) = (n : ℝ) ^ 2 / 4 ∧
      uCpDeltaGraph (⊤ : _root_.SimpleGraph (Fin n)) = (n : ℝ) ^ 2 / 4 ∧
      uCpGraph (⊤ : _root_.SimpleGraph (Fin n)) = (n : ℝ) ^ 2 / 4) ∧
    (uSdpDeltaGraph (cycleGraph 5) = 25 / 6 ∧
      uCpDeltaGraph (cycleGraph 5) = 25 / 6 ∧
      uSdpGraph (cycleGraph 5) = (5 / 2 : ℝ) * (1 + Real.cos (Real.pi / 5)) ∧
      uCpGraph (cycleGraph 5) = 5) := by
  refine ⟨fun n _ ↦ ?_, ?_⟩
  · -- Part 1: K_n
    have hn2 : 2 ≤ n := Fact.out
    have hWK := isWeightMatrix_graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n))
    have hcp_le : uCpGraph (⊤ : _root_.SimpleGraph (Fin n)) ≤ (n : ℝ) ^ 2 / 4 := by
      rw [uCpGraph_eq_uCp]
      refine (uCp_le_of_rank_one_cover hWK (b := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) ?_).trans_eq
        (by simp)
      intro i j hij
      classical
      rw [graphWeightMatrix_apply]
      simp [hij.ne]
    -- Feasible SDP^Δ matrix P_K with off-diagonal n / (2 (n - 1))!
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    let P_K : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else (n : ℝ) / (2 * ((n : ℝ) - 1))
    have hPK_mem : P_K ∈ sdpDeltaDualSet n := by
      refine ⟨⟨by ext i j; simp [P_K, eq_comm], fun i ↦ by simp [P_K], ?_⟩,
        fun i j k hij hik hjk ↦ ?_⟩
      · have hsym : (allOnesMatrix n - (2 : ℝ) • P_K).IsSymm :=
          (allOnesMatrix_isSymm n).sub ((by ext i j; simp [P_K, eq_comm] : P_K.IsSymm).smul 2)
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
        simp only [star_trivial]
        have hident : v ⬝ᵥ ((allOnesMatrix n - (2 : ℝ) • P_K) *ᵥ v) =
            (1 / (2 * ((n : ℝ) - 1))) * ∑ i : Fin n, ∑ j : Fin n, (v i - v j) ^ 2 := by
          rw [quadForm_allOnes_sub_two (by ext i j; simp [P_K, eq_comm]) (fun i ↦ by simp [P_K]) v]
          have hpair_sum : ∑ p ∈ upperPairs n, v p.1 * v p.2 * P_K p.1 p.2 =
              ((n : ℝ) / (4 * ((n : ℝ) - 1))) *
                ((∑ i : Fin n, v i) ^ 2 - ∑ i : Fin n, (v i) ^ 2) := by
            have hconst : ∑ p ∈ upperPairs n, v p.1 * v p.2 * P_K p.1 p.2 =
                ((n : ℝ) / (2 * ((n : ℝ) - 1))) * ∑ p ∈ upperPairs n, v p.1 * v p.2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p hp ↦ by
                simp [P_K, (mem_upperPairs.mp hp).ne]; ring
            have h2pairs : 2 * ∑ p ∈ upperPairs n, v p.1 * v p.2 =
                (∑ i : Fin n, v i) ^ 2 - ∑ i : Fin n, (v i) ^ 2 := by
              have hI := quadForm_allOnes_sub_two
                ((allOnesMatrix_isSymm n).sub Matrix.isSymm_one)
                (fun i ↦ by simp) v
              have h1 : allOnesMatrix n - (2 : ℝ) • (allOnesMatrix n - 1) =
                  (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - allOnesMatrix n := by
                ext i j
                simp only [Matrix.sub_apply, Matrix.smul_apply, allOnesMatrix_apply,
                  Matrix.one_apply, smul_eq_mul]
                split_ifs <;> ring
              rw [h1, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
                dotProduct_smul, smul_eq_mul] at hI
              have hvv : v ⬝ᵥ v = ∑ i : Fin n, (v i) ^ 2 := by
                simp [dotProduct, sq]
              have hv1v : v ⬝ᵥ (allOnesMatrix n *ᵥ v) = (∑ i : Fin n, v i) ^ 2 := by
                simp [dotProduct, mulVec, ← Finset.sum_mul, sq]
              have hp1 : ∑ p ∈ upperPairs n,
                  v p.1 * v p.2 * (allOnesMatrix n - 1) p.1 p.2 =
                  ∑ p ∈ upperPairs n, v p.1 * v p.2 :=
                Finset.sum_congr rfl fun p hp ↦ by
                  simp [(mem_upperPairs.mp hp).ne]
              rw [hvv, hv1v, hp1] at hI
              linarith
            rw [hconst, ← h2pairs]
            field_simp [hn1_pos.ne']
            ring
          have hsq_sum : ∑ i : Fin n, ∑ j : Fin n, (v i - v j) ^ 2 =
              2 * (n : ℝ) * (∑ i : Fin n, (v i) ^ 2) - 2 * (∑ i : Fin n, v i) ^ 2 := by
            have hsub_sq : ∀ i j : Fin n, (v i - v j) ^ 2 = (v i) ^ 2 + (v j) ^ 2 - 2 * v i * v j :=
              fun i j ↦ by ring
            simp_rw [hsub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hs1 : ∑ i : Fin n, ∑ _ : Fin n, (v i) ^ 2 = (n : ℝ) * ∑ i : Fin n, (v i) ^ 2 := by
              simp [Finset.mul_sum]
            have hs2 : ∑ _ : Fin n, ∑ j : Fin n, (v j) ^ 2 = (n : ℝ) * ∑ j : Fin n, (v j) ^ 2 := by
              simp
            have hs3 : ∑ i : Fin n, ∑ j : Fin n, 2 * v i * v j = 2 * (∑ i : Fin n, v i) ^ 2 := by
              rw [sq, Finset.sum_mul]
              simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hs1, hs2, hs3]; ring
          rw [hpair_sum, hsq_sum]
          field_simp [hn1_pos.ne']
          ring
        rw [hident]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      · simp only [P_K, of_apply, ifNeg hij, ifNeg hik, ifNeg hjk.symm]
        have : 0 ≤ (n : ℝ) / (2 * ((n : ℝ) - 1)) := by positivity
        linarith
    have hPK_obj : ∑ p ∈ upperPairs n, graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n)) p.1 p.2 *
        P_K p.1 p.2 = (n : ℝ) ^ 2 / 4 := by
      classical
      have hcongr : ∑ p ∈ upperPairs n,
          graphWeightMatrix (⊤ : _root_.SimpleGraph (Fin n)) p.1 p.2 * P_K p.1 p.2 =
          ∑ _ ∈ upperPairs n, (n : ℝ) / (2 * ((n : ℝ) - 1)) :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hne := (mem_upperPairs.mp hp).ne
          rw [graphWeightMatrix_apply]
          simp [P_K, hne]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((upperPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have h2 : 2 * (upperPairs n).card = n * (n - 1) := by
          have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)).card = n := by
            have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2) =
                Finset.univ.image (fun i : Fin n ↦ (i, i)) := by
              ext ⟨a, b⟩; simp [eq_comm]
            rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
              Finset.card_univ, Fintype.card_fin]
          have hpart : (Finset.univ : Finset (Fin n × Fin n)).card =
              (upperPairs n).card + ((upperPairs n).image Prod.swap).card +
                (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)).card := by
            have hd1 : Disjoint (upperPairs n) ((upperPairs n).image Prod.swap) := by
              rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
              rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
              exact lt_asymm (mem_upperPairs.mp h1) (mem_upperPairs.mp huv)
            have hd2 : Disjoint (upperPairs n ∪ (upperPairs n).image Prod.swap)
                (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)) := by
              rw [Finset.disjoint_right]; intro ⟨a, b⟩ hd hm
              have hab : a = b := (Finset.mem_filter.mp hd).2; subst hab
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact lt_irrefl a (mem_upperPairs.mp h1)
              · rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
                exact lt_irrefl u (mem_upperPairs.mp huv)
            have huniv : (Finset.univ : Finset (Fin n × Fin n)) =
                (upperPairs n ∪ (upperPairs n).image Prod.swap) ∪
                  Finset.univ.filter (fun p ↦ p.1 = p.2) := by
              ext ⟨a, b⟩
              simp only [Finset.mem_univ, Finset.mem_union, mem_upperPairs, Finset.mem_image,
                Prod.swap, Prod.mk.injEq, Finset.mem_filter, true_and, true_iff]
              rcases lt_trichotomy a b with h | rfl | h
              · exact .inl (.inl h)
              · exact .inr rfl
              · exact .inl (.inr ⟨(b, a), h, rfl, rfl⟩)
            conv_lhs => rw [huniv]
            rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Prod.swap_injective h), hdiag,
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
          rcases n with _ | m
          · omega
          · have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
            rw [Nat.add_sub_cancel]; omega
        have h2R : (2 : ℝ) * ((upperPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          have : ((2 * (upperPairs n).card : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) :=
            congrArg Nat.cast h2
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
            Nat.cast_one] at this
          exact this
        linarith
      rw [hcard]; field_simp [hn1_pos.ne']; ring
    have hsdpD_ge : (n : ℝ) ^ 2 / 4 ≤ uSdpDeltaGraph (⊤ : _root_.SimpleGraph (Fin n)) := by
      dsimp [uSdpDeltaGraph]
      rw [← hPK_obj]
      exact (isGreatest_uSdpDelta _).2 ⟨P_K, hPK_mem, rfl⟩
    have hcmp1 := (sdp_triangle_comparison hWK).2
    have hcmp2 := (prop_sdp_gw hWK).2.2.2.1.2
    have hcmp3 := ((thm_weighted_cp ℚ).2.1 hWK).2.2.1
    simp only [uSdpDeltaGraph_eq_uSdpDelta, uSdpGraph_eq_uSdp, uCpDeltaGraph_eq_uCpDelta,
      uCpGraph_eq_uCp] at *
    have hle_sdp : uSdpDelta (graphWeightMatrix ⊤) ≤ uSdp (graphWeightMatrix ⊤) :=
      hcmp1.trans (min_le_left _ _)
    have hle_cpD : uSdpDelta (graphWeightMatrix ⊤) ≤ uCpDelta (graphWeightMatrix ⊤) :=
      hcmp1.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- Part 2: C_5
    have : Fact (2 ≤ 5) := ⟨by decide⟩
    have hWC5 := isWeightMatrix_graphWeightMatrix (cycleGraph 5)
    -- Helper enumerating upperPairs 5 explicitly!
    have hup5 : ∀ f : Fin 5 × Fin 5 → ℝ, ∑ p ∈ upperPairs 5, f p =
        f (0, 1) + f (0, 2) + f (0, 3) + f (0, 4) + f (1, 2) +
        f (1, 3) + f (1, 4) + f (2, 3) + f (2, 4) + f (3, 4) := by
      intro f
      have heq : upperPairs 5 =
          {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by
        decide
      rw [heq]
      simp
      ring
    have hW_eval : ∀ f : Fin 5 → Fin 5 → ℝ,
        ∑ p ∈ upperPairs 5, graphWeightMatrix (cycleGraph 5) p.1 p.2 * f p.1 p.2 =
          f 0 1 + f 1 2 + f 2 3 + f 3 4 + f 0 4 := fun f ↦ by
      rw [hup5]
      have h01 : (cycleGraph 5).Adj 0 1 := by decide
      have h02 : ¬ (cycleGraph 5).Adj 0 2 := by decide
      have h03 : ¬ (cycleGraph 5).Adj 0 3 := by decide
      have h04 : (cycleGraph 5).Adj 0 4 := by decide
      have h12 : (cycleGraph 5).Adj 1 2 := by decide
      have h13 : ¬ (cycleGraph 5).Adj 1 3 := by decide
      have h14 : ¬ (cycleGraph 5).Adj 1 4 := by decide
      have h23 : (cycleGraph 5).Adj 2 3 := by decide
      have h24 : ¬ (cycleGraph 5).Adj 2 4 := by decide
      have h34 : (cycleGraph 5).Adj 3 4 := by decide
      simp only [graphWeightMatrix_apply, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
        ↓reduceIte, one_mul, zero_mul]
      ring
    -- 2a. uCpDelta(C_5) ≤ 25 / 6 and 25 / 6 ≤ uSdpDelta(C_5)
    have hcpD_le : uCpDeltaGraph (cycleGraph 5) ≤ 25 / 6 := by
      obtain ⟨⟨P, ⟨⟨hPW, hPcop⟩, hPtri⟩, hPval⟩, _⟩ :=
        isGreatest_uCpDelta (graphWeightMatrix (cycleGraph 5))
      dsimp only at hPval
      rw [uCpDeltaGraph_eq_uCpDelta, ← hPval, hW_eval (fun i j ↦ P i j)]
      have h1 := hPcop (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      rw [quadForm_allOnes_sub_two hPW.symm hPW.diag_zero, hup5] at h1
      have hsum1 : ∑ _ : Fin 5, (1 : ℝ) = 5 := by norm_num
      rw [hsum1] at h1
      have ht1 := hPtri 2 3 0 (by decide) (by decide) (by decide)
      have ht2 := hPtri 3 4 1 (by decide) (by decide) (by decide)
      have ht3 := hPtri 0 4 2 (by decide) (by decide) (by decide)
      have ht4 := hPtri 0 1 3 (by decide) (by decide) (by decide)
      have ht5 := hPtri 1 2 4 (by decide) (by decide) (by decide)
      have hs : ∀ a b : Fin 5, P a b = P b a := fun a b ↦ Matrix.IsSymm.ext_iff.mp hPW.symm b a
      linarith [hs 0 2, hs 0 3, hs 1 3, hs 1 4, hs 2 4, hs 0 1, hs 1 2, hs 2 3, hs 3 4, hs 0 4]
    have hsdpD_ge : (25 / 6 : ℝ) ≤ uSdpDeltaGraph (cycleGraph 5) := by
      let P5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
        if i = j then 0
        else if (cycleGraph 5).Adj i j then 5 / 6
        else 5 / 12
      have hP5_sym : P5.IsSymm := by
        ext i j; simp [P5, eq_comm, (cycleGraph 5).adj_comm]
      have hP5_mem : P5 ∈ sdpDeltaDualSet 5 := by
        refine ⟨⟨hP5_sym, fun i ↦ by simp [P5], ?_⟩, fun i j k hij hik hjk ↦ ?_⟩
        · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            ((allOnesMatrix_isSymm 5).sub (hP5_sym.smul 2)) fun v ↦ ?_
          simp only [star_trivial]
          have hexp : v ⬝ᵥ ((allOnesMatrix 5 - (2 : ℝ) • P5) *ᵥ v) =
              (5 / 24 : ℝ) * (
                (v 0 - v 1 + v 2 - v 3 + v 4 - (v 0 + v 1 + v 2 + v 3 + v 4) / 5) ^ 2 +
                (v 1 - v 2 + v 3 - v 4 + v 0 - (v 0 + v 1 + v 2 + v 3 + v 4) / 5) ^ 2 +
                (v 2 - v 3 + v 4 - v 0 + v 1 - (v 0 + v 1 + v 2 + v 3 + v 4) / 5) ^ 2 +
                (v 3 - v 4 + v 0 - v 1 + v 2 - (v 0 + v 1 + v 2 + v 3 + v 4) / 5) ^ 2 +
                (v 4 - v 0 + v 1 - v 2 + v 3 - (v 0 + v 1 + v 2 + v 3 + v 4) / 5) ^ 2) := by
            rw [quadForm_allOnes_sub_two hP5_sym (fun i ↦ by simp [P5]) v, hup5]
            have hvsum : ∑ i : Fin 5, v i = v 0 + v 1 + v 2 + v 3 + v 4 := by
              simp [Fin.sum_univ_succ]; ring
            rw [hvsum]
            have h01 : (cycleGraph 5).Adj 0 1 := by decide
            have h02 : ¬ (cycleGraph 5).Adj 0 2 := by decide
            have h03 : ¬ (cycleGraph 5).Adj 0 3 := by decide
            have h04 : (cycleGraph 5).Adj 0 4 := by decide
            have h12 : (cycleGraph 5).Adj 1 2 := by decide
            have h13 : ¬ (cycleGraph 5).Adj 1 3 := by decide
            have h14 : ¬ (cycleGraph 5).Adj 1 4 := by decide
            have h23 : (cycleGraph 5).Adj 2 3 := by decide
            have h24 : ¬ (cycleGraph 5).Adj 2 4 := by decide
            have h34 : (cycleGraph 5).Adj 3 4 := by decide
            simp only [P5, of_apply, Fin.reduceEq, ↓reduceIte, h01, h02, h03, h04, h12, h13, h14,
              h23, h24, h34]
            ring
          rw [hexp]; positivity
        · dsimp only [P5, of_apply]
          rw [ifNeg hij, ifNeg hik, ifNeg hjk.symm]
          split_ifs <;> norm_num
      have hP5_val : ∑ p ∈ upperPairs 5,
          graphWeightMatrix (cycleGraph 5) p.1 p.2 * P5 p.1 p.2 = 25 / 6 := by
        rw [hW_eval (fun i j ↦ P5 i j)]
        have h01 : (cycleGraph 5).Adj 0 1 := by decide
        have h12 : (cycleGraph 5).Adj 1 2 := by decide
        have h23 : (cycleGraph 5).Adj 2 3 := by decide
        have h34 : (cycleGraph 5).Adj 3 4 := by decide
        have h04 : (cycleGraph 5).Adj 0 4 := by decide
        simp only [P5, of_apply, Fin.reduceEq, ↓reduceIte, h01, h12, h23, h34, h04]
        norm_num
      dsimp [uSdpDeltaGraph]
      rw [← hP5_val]
      exact (isGreatest_uSdpDelta _).2 ⟨P5, hP5_mem, rfl⟩
    have hsdpD_le_cpD : uSdpDeltaGraph (cycleGraph 5) ≤ uCpDeltaGraph (cycleGraph 5) :=
      (sdp_triangle_comparison hWC5).2.trans (min_le_right _ _)
    have hdelta_sdp : uSdpDeltaGraph (cycleGraph 5) = 25 / 6 := by linarith
    have hdelta_cp : uCpDeltaGraph (cycleGraph 5) = 25 / 6 := by linarith
    -- 2b. uSdp(C_5) = (5 / 2) * (1 + cos(π / 5))
    obtain ⟨hc_pos, hc_quad⟩ := cos_pi_div_five_quad
    set c := Real.cos (Real.pi / 5)
    have hsdp_eq : uSdpGraph (cycleGraph 5) = (5 / 2 : ℝ) * (1 + c) := by
      obtain ⟨_, hgw_great, _, _, _⟩ := prop_sdp_gw hWC5
      rw [uSdpGraph_eq_uSdp]
      refine le_antisymm ?_ ?_
      · -- Upper bound via PSD witness M = A_{C_5} + (2 c) • I_5!
        obtain ⟨⟨X_opt, ⟨hXpsd, hXdiag⟩, hXval⟩, _⟩ := hgw_great
        dsimp only at hXval
        rw [← hXval]
        set φ := 2 * c
        have hφ_pos : 0 < φ := by dsimp [φ]; positivity
        have hφ_sq : φ ^ 2 - φ - 1 = 0 := by dsimp [φ]; linear_combination hc_quad
        let M : Matrix (Fin 5) (Fin 5) ℝ :=
          graphWeightMatrix (cycleGraph 5) + φ • (1 : Matrix (Fin 5) (Fin 5) ℝ)
        have hMsym : M.IsSymm := hWC5.symm.add (Matrix.isSymm_one.smul φ)
        have hMpsd : M.PosSemidef := by
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hMsym fun v ↦ ?_
          simp only [star_trivial]
          have hsos : v ⬝ᵥ (M *ᵥ v) = (1 / (5 * φ)) * (
              (v 0 + φ * v 1 - φ * v 3 - v 4) ^ 2 +
              (v 1 + φ * v 2 - φ * v 4 - v 0) ^ 2 +
              (v 2 + φ * v 3 - φ * v 0 - v 1) ^ 2 +
              (v 3 + φ * v 4 - φ * v 1 - v 2) ^ 2 +
              (v 4 + φ * v 0 - φ * v 2 - v 3) ^ 2 +
              (3 * φ + 1) * (v 0 + v 1 + v 2 + v 3 + v 4) ^ 2) := by
            have hA : v ⬝ᵥ (graphWeightMatrix (cycleGraph 5) *ᵥ v) =
                2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 3 + v 3 * v 4 + v 0 * v 4) := by
              have hq := quadForm_allOnes_sub_two hWC5.symm hWC5.diag_zero v
              rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
                smul_eq_mul] at hq
              have hv1 : v ⬝ᵥ (allOnesMatrix 5 *ᵥ v) = (∑ i : Fin 5, v i) ^ 2 := by
                simp [dotProduct, mulVec, ← Finset.sum_mul, sq]
              rw [hv1] at hq
              have hwv := hW_eval (fun i j ↦ v i * v j)
              have hwv' : ∑ p ∈ upperPairs 5,
                  v p.1 * v p.2 * graphWeightMatrix (cycleGraph 5) p.1 p.2 =
                  v 0 * v 1 + v 1 * v 2 + v 2 * v 3 + v 3 * v 4 + v 0 * v 4 := by
                rw [← hwv]; exact Finset.sum_congr rfl fun p _ ↦ by ring
              linarith
            have hI : v ⬝ᵥ ((φ • (1 : Matrix (Fin 5) (Fin 5) ℝ)) *ᵥ v) =
                φ * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2) := by
              rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
              congr 1; simp [dotProduct, Fin.sum_univ_succ, sq]; ring
            dsimp [M]
            rw [Matrix.add_mulVec, dotProduct_add, hA, hI]
            field_simp [hφ_pos.ne']
            linear_combination
              (3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2) +
                2 * (v 0 * v 2 + v 0 * v 3 + v 1 * v 3 + v 1 * v 4 + v 2 * v 4)) * hφ_sq
          rw [hsos]; positivity
        have htr_nn : 0 ≤ (M * X_opt).trace := hMpsd.trace_mul_nonneg hXpsd
        -- Expand (M * X_opt).trace using symmetry of X_opt!
        have hXsym : X_opt.IsSymm := hXpsd.isHermitian
        have hxs : ∀ i j : Fin 5, X_opt j i = X_opt i j :=
          fun i j ↦ Matrix.IsSymm.ext_iff.mp hXsym i j
        have htr_A : (graphWeightMatrix (cycleGraph 5) * X_opt).trace =
            2 * (X_opt 0 1 + X_opt 1 2 + X_opt 2 3 + X_opt 3 4 + X_opt 0 4) := by
          have h01 : (cycleGraph 5).Adj 0 1 := by decide
          have h02 : ¬ (cycleGraph 5).Adj 0 2 := by decide
          have h03 : ¬ (cycleGraph 5).Adj 0 3 := by decide
          have h04 : (cycleGraph 5).Adj 0 4 := by decide
          have h12 : (cycleGraph 5).Adj 1 2 := by decide
          have h13 : ¬ (cycleGraph 5).Adj 1 3 := by decide
          have h14 : ¬ (cycleGraph 5).Adj 1 4 := by decide
          have h23 : (cycleGraph 5).Adj 2 3 := by decide
          have h24 : ¬ (cycleGraph 5).Adj 2 4 := by decide
          have h34 : (cycleGraph 5).Adj 3 4 := by decide
          have h10 : (cycleGraph 5).Adj 1 0 := h01.symm
          have h20 : ¬ (cycleGraph 5).Adj 2 0 := fun h ↦ h02 h.symm
          have h30 : ¬ (cycleGraph 5).Adj 3 0 := fun h ↦ h03 h.symm
          have h40 : (cycleGraph 5).Adj 4 0 := h04.symm
          have h21 : (cycleGraph 5).Adj 2 1 := h12.symm
          have h31 : ¬ (cycleGraph 5).Adj 3 1 := fun h ↦ h13 h.symm
          have h41 : ¬ (cycleGraph 5).Adj 4 1 := fun h ↦ h14 h.symm
          have h32 : (cycleGraph 5).Adj 3 2 := h23.symm
          have h42 : ¬ (cycleGraph 5).Adj 4 2 := fun h ↦ h24 h.symm
          have h43 : (cycleGraph 5).Adj 4 3 := h34.symm
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_five,
            graphWeightMatrix_apply, (cycleGraph 5).loopless.irrefl,
            h01, h02, h03, h04, h10, h12, h13, h14, h20, h21, h23, h24,
            h30, h31, h32, h34, h40, h41, h42, h43, ↓reduceIte]
          linarith [hxs 0 1, hxs 0 4, hxs 1 2, hxs 2 3, hxs 3 4]
        have htr_I : ((φ • (1 : Matrix (Fin 5) (Fin 5) ℝ)) * X_opt).trace = 5 * φ := by
          rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
          have htrX : X_opt.trace = 5 := by
            simp [Matrix.trace, Matrix.diag, hXdiag]
          rw [htrX]; ring
        dsimp [M] at htr_nn
        rw [Matrix.add_mul, Matrix.trace_add, htr_A, htr_I] at htr_nn
        have hobj_X := hW_eval (fun i j ↦ 1 - X_opt i j)
        rw [hobj_X]
        dsimp [φ] at htr_nn
        linarith
      · -- Lower bound via planar Gram matrix u_j = (cos(4πj/5), sin(4πj/5))!
        let ang : Fin 5 → ℝ := fun j ↦ 4 * Real.pi * (j.1 : ℝ) / 5
        let X5 : Matrix (Fin 5) (Fin 5) ℝ :=
          Matrix.of fun i j ↦ Real.cos (ang i) * Real.cos (ang j) +
            Real.sin (ang i) * Real.sin (ang j)
        have hX5_cos : ∀ i j : Fin 5, X5 i j = Real.cos (ang i - ang j) := fun i j ↦ by
          dsimp [X5]; rw [Real.cos_sub]
        have hX5_gw : X5 ∈ gwCorrelationSet 5 := by
          refine ⟨?_, fun i ↦ by rw [hX5_cos, sub_self, Real.cos_zero]⟩
          have hsym : X5.IsSymm := by ext i j; simp [X5, mul_comm]
          refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
          simp only [star_trivial]
          have hq : v ⬝ᵥ (X5 *ᵥ v) =
              (∑ i : Fin 5, v i * Real.cos (ang i)) ^ 2 +
              (∑ i : Fin 5, v i * Real.sin (ang i)) ^ 2 := by
            simp only [X5, dotProduct, mulVec, of_apply, sq, Finset.sum_mul, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hq]; positivity
        have hcos4 : Real.cos (4 * Real.pi / 5) = -c := by
          have : 4 * Real.pi / 5 = Real.pi - Real.pi / 5 := by ring
          rw [this, Real.cos_pi_sub]
        have hcos16 : Real.cos (16 * Real.pi / 5) = -c := by
          have : 16 * Real.pi / 5 = (Real.pi + Real.pi / 5) + (1 : ℕ) * (2 * Real.pi) := by
            push_cast; ring
          rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_add, Real.cos_pi, Real.sin_pi]
          ring
        have hX5_val : (1 / 2 : ℝ) * ∑ p ∈ upperPairs 5,
            graphWeightMatrix (cycleGraph 5) p.1 p.2 * (1 - X5 p.1 p.2) =
            (5 / 2 : ℝ) * (1 + c) := by
          rw [hW_eval (fun i j ↦ 1 - X5 i j)]
          have he : ∀ i j : Fin 5, ((j.1 : ℝ) - (i.1 : ℝ) = 1 → X5 i j = -c) ∧
              ((j.1 : ℝ) - (i.1 : ℝ) = 4 → X5 i j = -c) := fun i j ↦ by
            refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
            · rw [hX5_cos]; dsimp [ang]
              have : 4 * Real.pi * (i.1 : ℝ) / 5 - 4 * Real.pi * (j.1 : ℝ) / 5 =
                  -(4 * Real.pi / 5) := by linear_combination -(4 * Real.pi / 5) * h
              rw [this, Real.cos_neg, hcos4]
            · rw [hX5_cos]; dsimp [ang]
              have : 4 * Real.pi * (i.1 : ℝ) / 5 - 4 * Real.pi * (j.1 : ℝ) / 5 =
                  -(16 * Real.pi / 5) := by linear_combination -(4 * Real.pi / 5) * h
              rw [this, Real.cos_neg, hcos16]
          rw [(he 0 1).1 (by norm_num), (he 1 2).1 (by norm_num), (he 2 3).1 (by norm_num),
            (he 3 4).1 (by norm_num), (he 0 4).2 (by norm_num)]
          ring
        rw [← hX5_val]
        exact hgw_great.2 ⟨X5, hX5_gw, rfl⟩
    -- 2c. uCp(C_5) = 5 via triangle-free Motzkin-Straus!
    have hcp_eq : uCpGraph (cycleGraph 5) = 5 := by
      rw [uCpGraph_eq_uCp]
      refine le_antisymm ?_ ?_
      · have hle := ((thm_weighted_cp ℚ).2.1 hWC5).2.2.2
        rw [sum_upperPairs_cycleGraph (by decide)] at hle
        norm_num at hle
        exact hle
      · obtain ⟨_, hcp_great, _⟩ := prop_cp_duality hWC5
        have htri_free : (cycleGraph 5).cliqueNum ≤ 2 := by
          obtain ⟨S, hS⟩ := (cycleGraph 5).exists_isNClique_cliqueNum
          by_contra hgt
          have h3 : 3 ≤ S.card := by rw [hS.card_eq]; omega
          obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
              ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have h2 : 1 < (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
            obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h2
            exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, c, Finset.mem_of_mem_erase hc,
              (Finset.ne_of_mem_erase hb).symm, (Finset.ne_of_mem_erase hc).symm, hbc⟩
          exact cycleGraph5_triangle_free a b c ⟨hS.1 ha hb hab, hS.1 ha hc hac, hS.1 hb hc hbc⟩
        have hAC5_dual : graphWeightMatrix (cycleGraph 5) ∈ cpDualSet 5 := by
          refine ⟨hWC5, fun v hv ↦ ?_⟩
          by_cases hv0 : ∑ i : Fin 5, v i = 0
          · have hall0 : ∀ i, v i = 0 := fun i ↦
              (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hv j).mp hv0 i (Finset.mem_univ i)
            have hv_zero : v = 0 := funext hall0
            rw [hv_zero]; simp
          · have hsum_pos : 0 < ∑ i : Fin 5, v i :=
              lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hv i) (Ne.symm hv0)
            set s := ∑ i : Fin 5, v i
            let w : Fin 5 → ℝ := fun i ↦ v i / s
            have hw0 : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hv i) hsum_pos.le
            have hw1 : ∑ i : Fin 5, w i = 1 := by
              dsimp [w]; rw [← Finset.sum_div, div_self hsum_pos.ne']
            let wSimp : Convexity.StdSimplex ℝ (Fin 5) :=
              ⟨Finsupp.equivFunOnFinite.symm w, fun i ↦ by simpa using hw0 i,
                by simpa [Finsupp.sum_fintype] using hw1⟩
            have hms := SimpleGraph.quadraticForm_adjMatrix_le_stdSimplex (cycleGraph 5) wSimp
            have hcliq_pos : 1 ≤ (cycleGraph 5).cliqueNum :=
              Nat.one_le_iff_ne_zero.mpr (cycleGraph 5).cliqueNum_ne_zero_of_finite
            have hfrac : 1 - 1 / ((cycleGraph 5).cliqueNum : ℝ) ≤ 1 / 2 := by
              have hc1 : (0 : ℝ) < ((cycleGraph 5).cliqueNum : ℝ) := by exact_mod_cast hcliq_pos
              have hc2 : ((cycleGraph 5).cliqueNum : ℝ) ≤ 2 := by exact_mod_cast htri_free
              linarith [one_div_le_one_div_of_le hc1 hc2]
            have hadj_eq : (wSimp.weights : Fin 5 → ℝ) ⬝ᵥ
                (cycleGraph 5).adjMatrix ℝ *ᵥ (wSimp.weights : Fin 5 → ℝ) =
                (1 / s ^ 2) * (v ⬝ᵥ (graphWeightMatrix (cycleGraph 5) *ᵥ v)) := by
              have hmat : (cycleGraph 5).adjMatrix ℝ = graphWeightMatrix (cycleGraph 5) := by
                ext i j
                by_cases h : (cycleGraph 5).Adj i j <;>
                  simp [SimpleGraph.adjMatrix_apply, graphWeightMatrix_apply, h]
              rw [hmat, Finsupp.coe_equivFunOnFinite_symm]
              simp only [w, dotProduct, mulVec, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              field_simp [hsum_pos.ne']
            rw [hadj_eq] at hms
            have hle_half : v ⬝ᵥ (graphWeightMatrix (cycleGraph 5) *ᵥ v) ≤ (1 / 2 : ℝ) * s ^ 2 := by
              have h1 : (1 / s ^ 2) * (v ⬝ᵥ (graphWeightMatrix (cycleGraph 5) *ᵥ v)) ≤ 1 / 2 :=
                hms.trans hfrac
              have hs2 : 0 < s ^ 2 := sq_pos_of_pos hsum_pos
              have hmul := mul_le_mul_of_nonneg_left h1 hs2.le
              field_simp [hsum_pos.ne'] at hmul
              linarith
            have h1v : v ⬝ᵥ (allOnesMatrix 5 *ᵥ v) = s ^ 2 := by
              simp [dotProduct, mulVec, ← Finset.sum_mul, sq, s]
            rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
              smul_eq_mul, h1v]
            linarith
        have hobj5 : ∑ p ∈ upperPairs 5,
            graphWeightMatrix (cycleGraph 5) p.1 p.2 *
              graphWeightMatrix (cycleGraph 5) p.1 p.2 = 5 := by
          rw [hW_eval (fun i j ↦ graphWeightMatrix (cycleGraph 5) i j)]
          have h01 : (cycleGraph 5).Adj 0 1 := by decide
          have h12 : (cycleGraph 5).Adj 1 2 := by decide
          have h23 : (cycleGraph 5).Adj 2 3 := by decide
          have h34 : (cycleGraph 5).Adj 3 4 := by decide
          have h04 : (cycleGraph 5).Adj 0 4 := by decide
          simp [graphWeightMatrix_apply, h01, h12, h23, h34, h04]
          norm_num
        rw [← hobj5]
        exact hcp_great.2 ⟨graphWeightMatrix (cycleGraph 5), hAC5_dual, rfl⟩
    exact ⟨hdelta_sdp, hdelta_cp, hsdp_eq, hcp_eq⟩

end Papers.arxiv_2610_34273
