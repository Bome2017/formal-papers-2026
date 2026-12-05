module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.PolyTimeShortestPath
public import Papers.arxiv_2602_15015.ProductDemand
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Integer Multiplicative-Weights Concurrent Flow Solver: Definitions and Dual Soundness

This module defines the integer-arithmetic Garg–Könemann multiplicative weights update (MWU)
concurrent-flow solver (`mwuConcurrentFlow`) on an indexed graph `(k, edges)` with rational
congestion target `1 / φ = q / p`, establishes its core algebraic/update invariants, and proves
dual certificate soundness (`mwuConcurrentFlow_some_spec`). Primal routing soundness lives in
`PolyTimeMWU.lean`, and polynomial-time computability lives in `PolyTimeMWUComplexity.lean`.

## Main definitions

- `Papers.arxiv_2602_15015.mwuConcurrentFlow`: 2-approximate integer Garg–Könemann MWU solver
  returning either `none` (certifying `Routable G D_A (q / p)`) or `some L` (an explicit positive
  integer edge-length vector certifying `1 / (2 φ) ≤ ∑ D_A dist_{ℓ_L}`).

## Main results

- `Papers.arxiv_2602_15015.mwuConcurrentFlow_some_spec`: exact dual lower bound
  `1 / (2 (p / q)) ≤ ∑ D_A dist_{ℓ_L}` with `(normEdgeLen k edges L).totalLength = 1`.
-/

public section

namespace Papers.arxiv_2602_15015

open Turing.MultiTapeTM

/-! ### Integer MWU algorithm definitions -/

section MWUAlgo

/-- All ordered vertex pairs `(u, v)` with `0 ≤ u < v < k`. -/
@[expose] def mwuPairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun u =>
    ((List.range k).filter fun v => decide (u < v)).map fun v => (u, v)

/-- Scaled numerator `p * A[u] * A[v]` of the product demand `φ * D_A(u, v) = num / den`. -/
@[expose] def mwuDemandNum (A : List ℕ) (p u v : ℕ) : ℕ :=
  p * A.getD u 0 * A.getD v 0

/-- Common denominator `q * ∑ A` of `φ * D_A(u, v)`. -/
@[expose] def mwuDen (A : List ℕ) (q : ℕ) : ℕ :=
  q * A.sum

/-- Total scaled demand numerator `∑_{u < v} p * A[u] * A[v]`. -/
@[expose] def mwuTotalDemand (k : ℕ) (A : List ℕ) (p : ℕ) : ℕ :=
  ((mwuPairs k).map fun uv => mwuDemandNum A p uv.1 uv.2).sum

/-- Demand chunks `((u, v), c)` with `0 < c ≤ den` partitioning each pair's scaled demand
`mwuDemandNum A p u v` into chunks of size at most `den` (capped by `m` full chunks per pair). -/
@[expose] def mwuChunks (k m : ℕ) (A : List ℕ) (p q : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let den := mwuDen A q
  (mwuPairs k).flatMap fun uv =>
    let num := mwuDemandNum A p uv.1 uv.2
    let full := min m (num / den)
    let rem := num % den
    List.replicate full (uv, den) ++ (if decide (0 < rem) then [(uv, rem)] else [])

/-- Dual objective integer numerator `∑_{u < v} num(u, v) * d_L(u, v)`. -/
@[expose] def mwuDualLHS (k : ℕ) (edges : List (ℕ × ℕ)) (A : List ℕ) (p : ℕ) (L : List ℕ) : ℕ :=
  let D := allPairsDist k edges L
  ((mwuPairs k).map fun uv =>
    mwuDemandNum A p uv.1 uv.2 * ((D.getD uv.1 []).getD uv.2 none).getD 0).sum

/-- Exact integer test for the 2-approximate dual certificate
`∑ D_A dist_{ℓ_L} ≥ 1 / (2 φ)` (`den * L.sum ≤ 2 * mwuDualLHS`). -/
@[expose] def mwuDualPasses (k : ℕ) (edges : List (ℕ × ℕ)) (A : List ℕ) (p q : ℕ)
    (L : List ℕ) : Bool :=
  decide (mwuDen A q * L.sum ≤ 2 * mwuDualLHS k edges A p L)

/-- Multiplicative integer edge-weight update `w ↦ w + ⌈w * c / (2 * den)⌉`, guarded so that
`w ≤ mwuUpdateEdge den c w ≤ 2 * w + 1` unconditionally for all inputs. -/
@[expose] def mwuUpdateEdge (den c w : ℕ) : ℕ :=
  if decide (c ≤ den) && decide (0 < den) then
    w + (w * c + (2 * den - 1)) / (2 * den)
  else w

/-- Route one demand chunk `((u, v), c)` along an integer shortest path in `L` and update the edge
weights along that path. -/
@[expose] def mwuRouteChunk (k : ℕ) (edges : List (ℕ × ℕ)) (den : ℕ) (L : List ℕ)
    (chunk : (ℕ × ℕ) × ℕ) : List ℕ :=
  let dp := bellmanFord k edges L chunk.1.1
  let path := ((dp.getD chunk.1.2 none).map Prod.snd).getD []
  (List.range edges.length).map fun ei =>
    let w := L.getD ei 0
    if path.any (fun j => decide (j = ei)) then mwuUpdateEdge den chunk.2 w else w

/-- One full MWU phase routing all chunks (capped at `edges.length + k * k` chunks). -/
@[expose] def mwuPhase (k : ℕ) (edges : List (ℕ × ℕ)) (A : List ℕ) (p q : ℕ)
    (L : List ℕ) : List ℕ :=
  ((mwuChunks k edges.length A p q).take (edges.length + k * k)).foldl
    (mwuRouteChunk k edges (mwuDen A q)) L

/-- Number of MWU phases `10 * (⌈log₂(m + 1)⌉ + 1)`. -/
@[expose] def mwuPhaseCount (m : ℕ) : ℕ :=
  10 * (Nat.clog 2 (m + 1) + 1)

/-- Initial uniform integer edge weight `M = 32 * (m + k²) * k + 1`. -/
@[expose] def mwuInitM (k m : ℕ) : ℕ :=
  32 * (m + k * k) * k + 1

/-- One outer MWU iteration: if a dual certificate has already been found, keep it; otherwise run
one phase and check whether the resulting weights certify the 2-approximate dual bound. -/
@[expose] def mwuIterStep (k : ℕ) (edges : List (ℕ × ℕ)) (A : List ℕ) (p q : ℕ)
    (st : Option (List ℕ) × List ℕ) : Option (List ℕ) × List ℕ :=
  if st.1.isSome then st
  else
    let L' := mwuPhase k edges A p q st.2
    if mwuDualPasses k edges A p q L' then (some L', L') else (none, L')

/-- **Polynomial-time 2-approximate integer MWU concurrent flow solver**: returns `none` when the
`A`-product demand is routable with congestion `q / p = 1 / φ`, or `some L` providing an explicit
positive integer edge-length vector whose normalized length `ℓ_L = L / L.sum` satisfies
`∑ D_A dist_{ℓ_L} ≥ 1 / (2 φ)`. -/
@[expose] def mwuConcurrentFlow (k : ℕ) (edges : List (ℕ × ℕ)) (A : List ℕ) (p q : ℕ) :
    Option (List ℕ) :=
  let m := edges.length
  let tot := mwuTotalDemand k A p
  let den := mwuDen A q
  if edges.isEmpty || decide (tot = 0) then none
  else if decide (m * den ≤ 2 * tot) then some (List.replicate m 1)
  else
    let L0 := List.replicate m (mwuInitM k m)
    ((mwuIterStep k edges A p q)^[mwuPhaseCount m] (none, L0)).1

theorem mwuPairs_eq_flatMap (k : ℕ) :
    mwuPairs k =
      (List.range k).flatMap fun u =>
        ((List.range k).filter fun v => decide (u < v)).map fun v => (u, v) := rfl

theorem mwuDemandNum_eq_mul (A : List ℕ) (p u v : ℕ) :
    mwuDemandNum A p u v = p * A.getD u 0 * A.getD v 0 := rfl

theorem mwuDen_eq_mul (A : List ℕ) (q : ℕ) :
    mwuDen A q = q * A.sum := rfl

theorem mwuTotalDemand_eq_sum (k : ℕ) (A : List ℕ) (p : ℕ) :
    mwuTotalDemand k A p = ((mwuPairs k).map fun uv => mwuDemandNum A p uv.1 uv.2).sum := rfl

theorem mwuChunks_eq_flatMap (k m : ℕ) (A : List ℕ) (p q : ℕ) :
    mwuChunks k m A p q =
      (mwuPairs k).flatMap fun uv =>
        let den := mwuDen A q
        let num := mwuDemandNum A p uv.1 uv.2
        let full := min m (num / den)
        let rem := num % den
        List.replicate full (uv, den) ++ (if decide (0 < rem) then [(uv, rem)] else []) := rfl

theorem mwuDualPasses_eq_false_iff (k : ℕ) (edges : List (ℕ × ℕ)) (A : List ℕ) (p q : ℕ)
    (L : List ℕ) :
    mwuDualPasses k edges A p q L = false ↔
      2 * mwuDualLHS k edges A p L < mwuDen A q * L.sum := by
  unfold mwuDualPasses
  simp only [decide_eq_false_iff_not, not_le]

theorem mwuRouteChunk_eq_map (k : ℕ) (edges : List (ℕ × ℕ)) (den : ℕ) (L : List ℕ)
    (chunk : (ℕ × ℕ) × ℕ) :
    mwuRouteChunk k edges den L chunk =
      let dp := bellmanFord k edges L chunk.1.1
      let path := ((dp.getD chunk.1.2 none).map Prod.snd).getD []
      (List.range edges.length).map fun ei =>
        let w := L.getD ei 0
        if path.any (fun j => decide (j = ei)) then mwuUpdateEdge den chunk.2 w else w := rfl

theorem mwuPhaseCount_pos (m : ℕ) : 0 < mwuPhaseCount m := by
  unfold mwuPhaseCount; omega

theorem mwuPhaseCount_le_linear (m : ℕ) : mwuPhaseCount m ≤ 10 * (m + 2) := by
  unfold mwuPhaseCount
  have hclog : Nat.clog 2 (m + 1) ≤ m + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  omega

theorem mwuInitM_pos (k m : ℕ) : 0 < mwuInitM k m := by
  unfold mwuInitM; omega

theorem mul_le_mwuInitM (k m : ℕ) : 32 * ((m + k * k) * k) ≤ mwuInitM k m := by
  unfold mwuInitM; rw [← Nat.mul_assoc]; omega

theorem mwuIterStep_eq_ite (k : ℕ) (edges : List (ℕ × ℕ)) (A : List ℕ) (p q : ℕ)
    (st : Option (List ℕ) × List ℕ) :
    mwuIterStep k edges A p q st =
      if st.1.isSome then st
      else
        let L' := mwuPhase k edges A p q st.2
        if mwuDualPasses k edges A p q L' then (some L', L') else (none, L') := rfl

theorem mwuConcurrentFlow_eq_ite (k : ℕ) (edges : List (ℕ × ℕ)) (A : List ℕ) (p q : ℕ) :
    mwuConcurrentFlow k edges A p q =
      let m := edges.length
      let tot := mwuTotalDemand k A p
      let den := mwuDen A q
      if edges.isEmpty || decide (tot = 0) then none
      else if decide (m * den ≤ 2 * tot) then some (List.replicate m 1)
      else
        let L0 := List.replicate m (mwuInitM k m)
        ((mwuIterStep k edges A p q)^[mwuPhaseCount m] (none, L0)).1 := rfl

end MWUAlgo

/-! ### Pair-list and node-weighting helpers -/

section MWUHelpers

/-- Integral node-weighting `Fin k → ℕ` read from `A : List ℕ`. -/
@[expose] def listWeight (k : ℕ) (A : List ℕ) : Fin k → ℕ :=
  fun u => A.getD u.1 0

theorem listWeight_apply (k : ℕ) (A : List ℕ) (u : Fin k) :
    listWeight k A u = A.getD u.1 0 := rfl

theorem totalWeight_listWeight {k : ℕ} {A : List ℕ} (hA : A.length = k) :
    totalWeight (natWeight (listWeight k A)) = (A.sum : ℝ) := by
  rw [totalWeight_eq_sum]
  have hsum : (∑ u : Fin k, A.getD u.1 0) = A.sum := by
    rw [← List.sum_ofFn (f := fun u : Fin k => A.getD u.1 0)]
    congr 1
    apply List.ext_getElem (by simp [hA])
    intro i hi _
    simp only [List.getElem_ofFn]
    exact List.getD_eq_getElem A 0 (by omega)
  simp_rw [natWeight_apply, listWeight]
  exact_mod_cast hsum

theorem mem_mwuPairs_iff {k : ℕ} {uv : ℕ × ℕ} :
    uv ∈ mwuPairs k ↔ uv.1 < uv.2 ∧ uv.2 < k := by
  simp only [mwuPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩
    exact ⟨huv, hv⟩
  · rintro ⟨huv, hv⟩
    exact ⟨uv.1, lt_trans huv hv, uv.2, ⟨hv, huv⟩, Prod.mk.eta⟩

theorem nodup_mwuPairs (k : ℕ) : (mwuPairs k).Nodup := by
  rw [mwuPairs, List.nodup_flatMap]
  refine ⟨fun u _ => ?_, ?_⟩
  · exact ((List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2)
  · exact List.nodup_range.imp fun {u v} huv x hx hy => by
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, hEq⟩ := hy
      exact huv (Prod.mk.inj hEq).1.symm

theorem length_mwuPairs_le (k : ℕ) : (mwuPairs k).length ≤ k * k := by
  have hsub : (mwuPairs k).toFinset ⊆ Finset.range k ×ˢ Finset.range k := by
    intro uv huv
    have ⟨h1, h2⟩ := mem_mwuPairs_iff.mp (List.mem_toFinset.mp huv)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (lt_trans h1 h2), Finset.mem_range.mpr h2⟩
  calc (mwuPairs k).length = (mwuPairs k).toFinset.card :=
        (List.toFinset_card_of_nodup (nodup_mwuPairs k)).symm
    _ ≤ (Finset.range k ×ˢ Finset.range k).card := Finset.card_le_card hsub
    _ = k * k := by simp

/-- Bridge `unorderedPairSum` on `Fin k` directly to a list sum over `mwuPairs k`. -/
theorem unorderedPairSum_fin_eq_mwuPairs {k : ℕ} (f : Fin k → Fin k → ℝ)
    (hsym : ∀ u v, f u v = f v u) (hdiag : ∀ u, f u u = 0) (g : ℕ × ℕ → ℝ)
    (hg : ∀ u v : Fin k, u.1 < v.1 → g (u.1, v.1) = f u v) :
    unorderedPairSum f = ((mwuPairs k).map g).sum := by
  rw [unorderedPairSum_eq_half_sum]
  let P : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1.1 < p.2.1
  let Q : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.2.1 < p.1.1
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun p hp hq => by
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    omega
  have hsum_all :
      (∑ u : Fin k, ∑ v : Fin k, f u v) =
        (∑ p ∈ P, f p.1 p.2) + (∑ p ∈ Q, f p.1 p.2) := by
    rw [← Fintype.sum_prod_type' (f := fun u v => f u v), ← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    simp only [Finset.mem_union, P, Q, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
    have heq : p.1 = p.2 := Fin.ext (by omega)
    rw [heq, hdiag]
  have hQ_eq : ∑ p ∈ Q, f p.1 p.2 = ∑ p ∈ P, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun a _ b _ h => by cases a; cases b; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
      (fun q hq => ⟨(q.2, q.1), by
        simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq, rfl⟩)
      (fun p _ => hsym p.1 p.2)
  have hP_eq : ∑ p ∈ P, f p.1 p.2 = ((mwuPairs k).map g).sum := by
    rw [← List.sum_toFinset _ (nodup_mwuPairs k)]
    refine Finset.sum_bij (fun p _ => (p.1.1, p.2.1))
      (fun p hp => List.mem_toFinset.mpr (mem_mwuPairs_iff.mpr
        ⟨(Finset.mem_filter.mp hp).2, p.2.2⟩))
      (fun a _ b _ h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      (fun uv huv => by
        have ⟨h1, h2⟩ := mem_mwuPairs_iff.mp (List.mem_toFinset.mp huv)
        exact ⟨(⟨uv.1, lt_trans h1 h2⟩, ⟨uv.2, h2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      (fun p hp => (hg p.1 p.2 (Finset.mem_filter.mp hp).2).symm)
  rw [hsum_all, hQ_eq, hP_eq]
  ring

theorem mwuUpdateEdge_ge (den c w : ℕ) : w ≤ mwuUpdateEdge den c w := by
  unfold mwuUpdateEdge
  split_ifs
  · exact Nat.le_add_right _ _
  · exact le_rfl

theorem mwuUpdateEdge_le (den c w : ℕ) : mwuUpdateEdge den c w ≤ 2 * w + 1 := by
  unfold mwuUpdateEdge
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hnum : w * c + (2 * den - 1) ≤ (w + 1) * (2 * den) := by
      have h1 : w * c ≤ w * den := Nat.mul_le_mul_left w h.1
      have h2 : w * den ≤ w * (2 * den) := Nat.mul_le_mul_left w (by omega)
      have h3 : (w + 1) * (2 * den) = w * (2 * den) + 2 * den := by ring
      omega
    have hcomm : (2 * den) * (w + 1) = (w + 1) * (2 * den) := Nat.mul_comm _ _
    have hdiv : (w * c + (2 * den - 1)) / (2 * den) ≤ w + 1 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
    omega
  · omega

theorem mwuUpdateEdge_real_ge {den c w : ℕ} (hden : 0 < den) (hc : c ≤ den) :
    (w : ℝ) * (1 + (c : ℝ) / (2 * (den : ℝ))) ≤ (mwuUpdateEdge den c w : ℝ) := by
  have hcond : (decide (c ≤ den) && decide (0 < den)) = true := by simp [hc, hden]
  rw [mwuUpdateEdge]
  simp only [hcond, ↓reduceIte, Nat.cast_add]
  have h2d : (0 : ℝ) < 2 * (den : ℝ) := by positivity
  have hceil : (w : ℝ) * (c : ℝ) ≤
      (((w * c + (2 * den - 1)) / (2 * den) : ℕ) : ℝ) * (2 * (den : ℝ)) := by
    have hnat : w * c ≤ ((w * c + (2 * den - 1)) / (2 * den)) * (2 * den) := by
      have hdm := Nat.div_add_mod (w * c + (2 * den - 1)) (2 * den)
      rw [Nat.mul_comm (2 * den)] at hdm
      have hmod : (w * c + (2 * den - 1)) % (2 * den) < 2 * den := Nat.mod_lt _ (by omega)
      omega
    exact_mod_cast hnat
  have hdiv : (w : ℝ) * (c : ℝ) / (2 * (den : ℝ)) ≤
      (((w * c + (2 * den - 1)) / (2 * den) : ℕ) : ℝ) :=
    (div_le_iff₀ h2d).mpr hceil
  have hring : (w : ℝ) * (1 + (c : ℝ) / (2 * (den : ℝ))) =
      (w : ℝ) + (w : ℝ) * (c : ℝ) / (2 * (den : ℝ)) := by ring
  linarith

theorem mwuUpdateEdge_real_le {den c w : ℕ} (hden : 0 < den) (hc : c ≤ den) :
    (mwuUpdateEdge den c w : ℝ) ≤ (w : ℝ) + (w : ℝ) * (c : ℝ) / (2 * (den : ℝ)) + 1 := by
  have hcond : (decide (c ≤ den) && decide (0 < den)) = true := by simp [hc, hden]
  rw [mwuUpdateEdge]
  simp only [hcond, ↓reduceIte, Nat.cast_add]
  have h2d : (0 : ℝ) < 2 * (den : ℝ) := by positivity
  have hnat : ((w * c + (2 * den - 1)) / (2 * den)) * (2 * den) ≤ w * c + 2 * den := by
    have h1 := Nat.div_mul_le_self (w * c + (2 * den - 1)) (2 * den)
    omega
  have hreal : (((w * c + (2 * den - 1)) / (2 * den) : ℕ) : ℝ) * (2 * (den : ℝ)) ≤
      (w : ℝ) * (c : ℝ) + 2 * (den : ℝ) := by exact_mod_cast hnat
  have hdiv : (((w * c + (2 * den - 1)) / (2 * den) : ℕ) : ℝ) ≤
      (w : ℝ) * (c : ℝ) / (2 * (den : ℝ)) + 1 := by
    rw [le_iff_lt_or_eq]
    have hq : (((w * c + (2 * den - 1)) / (2 * den) : ℕ) : ℝ) ≤
        ((w : ℝ) * (c : ℝ) + 2 * (den : ℝ)) / (2 * (den : ℝ)) :=
      (le_div_iff₀ h2d).mpr hreal
    have hsplit : ((w : ℝ) * (c : ℝ) + 2 * (den : ℝ)) / (2 * (den : ℝ)) =
        (w : ℝ) * (c : ℝ) / (2 * (den : ℝ)) + 1 := by field_simp
    rw [hsplit] at hq
    exact lt_or_eq_of_le hq
  linarith

theorem three_halves_rpow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((3 : ℝ) / 2) ^ x ≤ 1 + x / 2 := by
  have h1 : ((3 : ℝ) / 2) ^ x = Real.exp ((1 - x) * 0 + x * Real.log ((3 : ℝ) / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    ring_nf
  rw [h1]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log ((3 : ℝ) / 2)))
    (by linarith : (0 : ℝ) ≤ 1 - x) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hconv
  linarith

theorem mwuRouteChunk_length (k : ℕ) (edges : List (ℕ × ℕ)) (den : ℕ) (L : List ℕ)
    (chunk : (ℕ × ℕ) × ℕ) :
    (mwuRouteChunk k edges den L chunk).length = edges.length := by
  simp [mwuRouteChunk]

theorem mwuRouteChunk_getD_ge (k : ℕ) (edges : List (ℕ × ℕ)) (den : ℕ) (L : List ℕ)
    (chunk : (ℕ × ℕ) × ℕ) {ei : ℕ} (hei : ei < edges.length) :
    L.getD ei 0 ≤ (mwuRouteChunk k edges den L chunk).getD ei 0 := by
  have hget : (mwuRouteChunk k edges den L chunk).getD ei 0 =
      let dp := bellmanFord k edges L chunk.1.1
      let path := ((dp.getD chunk.1.2 none).map Prod.snd).getD []
      let w := L.getD ei 0
      if path.any (fun j => decide (j = ei)) then mwuUpdateEdge den chunk.2 w else w := by
    unfold mwuRouteChunk
    rw [List.getD_eq_getElem _ _ (by simp [hei]), List.getElem_map, List.getElem_range]
  rw [hget]
  dsimp only
  split_ifs
  · exact mwuUpdateEdge_ge den chunk.2 (L.getD ei 0)
  · exact le_rfl

theorem mwuPhase_length_ge {k : ℕ} {edges : List (ℕ × ℕ)} {den : ℕ}
    {chunks : List ((ℕ × ℕ) × ℕ)} {L : List ℕ} (hL : L.length = edges.length) :
    (chunks.foldl (mwuRouteChunk k edges den) L).length = edges.length ∧
    ∀ ei < edges.length, L.getD ei 0 ≤ (chunks.foldl (mwuRouteChunk k edges den) L).getD ei 0 := by
  induction chunks generalizing L with
  | nil => exact ⟨hL, fun _ _ => le_rfl⟩
  | cons ch rest ih =>
    rw [List.foldl_cons]
    have ⟨hlen, hge⟩ := ih (mwuRouteChunk_length k edges den L ch)
    exact ⟨hlen, fun ei hei => (mwuRouteChunk_getD_ge k edges den L ch hei).trans (hge ei hei)⟩

theorem mwuIterStep_inv {k : ℕ} {edges : List (ℕ × ℕ)} {A : List ℕ} {p q : ℕ}
    (M t : ℕ) :
    let st := (mwuIterStep k edges A p q)^[t] (none, List.replicate edges.length M)
    st.2.length = edges.length ∧
    (∀ w ∈ st.2, M ≤ w) ∧
    (∀ Lf, st.1 = some Lf →
      Lf.length = edges.length ∧ (∀ w ∈ Lf, M ≤ w) ∧ mwuDualPasses k edges A p q Lf = true) := by
  induction t with
  | zero =>
    refine ⟨by simp, fun w hw => by
        dsimp only [Function.iterate_zero_apply] at hw
        rw [List.mem_replicate] at hw; exact hw.2.ge,
      fun _ h => by cases h⟩
  | succ t ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    obtain ⟨hlen, hge, hfound⟩ := ih
    dsimp only [mwuIterStep]
    split_ifs with hs hpass
    · exact ⟨hlen, hge, hfound⟩
    · have ⟨hlen', hge'⟩ := mwuPhase_length_ge (k := k)
          (chunks := (mwuChunks k edges.length A p q).take (edges.length + k * k))
          (den := mwuDen A q) hlen
      have hgeM : ∀ w ∈ mwuPhase k edges A p q
          (((mwuIterStep k edges A p q)^[t] (none, List.replicate edges.length M)).2), M ≤ w := by
        intro w hw
        unfold mwuPhase at hw
        obtain ⟨ei, hei, rfl⟩ := List.mem_iff_getElem.mp hw
        have hei' : ei < edges.length := by rwa [← hlen']
        have h1 := hge' ei hei'
        rw [List.getD_eq_getElem _ _ hei] at h1
        have h2 : M ≤ ((mwuIterStep k edges A p q)^[t]
            (none, List.replicate edges.length M)).2.getD ei 0 := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact hge _ (List.getElem_mem (by omega))
        exact h2.trans h1
      exact ⟨hlen', hgeM, fun Lf hEq => by
        simp only [Option.some.injEq] at hEq; subst hEq; exact ⟨hlen', hgeM, hpass⟩⟩
    · have ⟨hlen', hge'⟩ := mwuPhase_length_ge (k := k)
          (chunks := (mwuChunks k edges.length A p q).take (edges.length + k * k))
          (den := mwuDen A q) hlen
      have hgeM : ∀ w ∈ mwuPhase k edges A p q
          (((mwuIterStep k edges A p q)^[t] (none, List.replicate edges.length M)).2), M ≤ w := by
        intro w hw
        unfold mwuPhase at hw
        obtain ⟨ei, hei, rfl⟩ := List.mem_iff_getElem.mp hw
        have hei' : ei < edges.length := by rwa [← hlen']
        have h1 := hge' ei hei'
        rw [List.getD_eq_getElem _ _ hei] at h1
        have h2 : M ≤ ((mwuIterStep k edges A p q)^[t]
            (none, List.replicate edges.length M)).2.getD ei 0 := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact hge _ (List.getElem_mem (by omega))
        exact h2.trans h1
      exact ⟨hlen', hgeM, fun _ h => by cases h⟩

theorem mwuDualLHS_real_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {A : List ℕ} (hA : A.length = k) {p : ℕ} (hp : 0 < p) (L : List ℕ)
    (hreach : ∀ u v : Fin k, 0 < A.getD u.1 0 → 0 < A.getD v.1 0 →
      (indexedGraph k edges).Reachable u v) :
    (mwuDualLHS k edges A p L : ℝ) =
      (p : ℝ) * (A.sum : ℝ) *
        unorderedPairSum (fun u v =>
          (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
            weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v) := by
  by_cases hAsum : A.sum = 0
  · have hA0 : ∀ i, A.getD i 0 = 0 := by
      intro i
      by_cases hi : i < A.length
      · rw [List.getD_eq_getElem A 0 hi]
        have := List.le_sum_of_mem (List.getElem_mem hi)
        omega
      · exact List.getD_eq_default A 0 (not_lt.mp hi)
    have hlhs : mwuDualLHS k edges A p L = 0 := by
      unfold mwuDualLHS
      apply List.sum_eq_zero
      intro x hx
      rcases List.mem_map.mp hx with ⟨uv, _, rfl⟩
      rw [mwuDemandNum, hA0 uv.1]; simp
    rw [hlhs, hAsum]; simp
  · have hWpos : (0 : ℝ) < (A.sum : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hAsum
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hden_ne : (p : ℝ) * (A.sum : ℝ) ≠ 0 := (mul_pos hppos hWpos).ne'
    have hWtot : totalWeight (natWeight (listWeight k A)) = (A.sum : ℝ) :=
      totalWeight_listWeight hA
    have hsym : ∀ u v : Fin k,
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
          weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v =
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val v u *
          weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) v u := by
      intro u v
      rw [(productDemand _ _).symm u v, weightedDistReal_comm]
    have hdiag : ∀ u : Fin k,
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u u *
          weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u u = 0 := by
      intro u; rw [(productDemand _ _).diag_zero u, zero_mul]
    rw [unorderedPairSum_fin_eq_mwuPairs _ hsym hdiag (fun uv =>
        ((mwuDemandNum A p uv.1 uv.2 *
          (((allPairsDist k edges L).getD uv.1 []).getD uv.2 none).getD 0 : ℕ) : ℝ) /
          ((p : ℝ) * (A.sum : ℝ)))]
    · unfold mwuDualLHS
      rw [Nat.cast_list_sum, List.map_map]
      have hdiv :
          ((mwuPairs k).map fun uv =>
            ((mwuDemandNum A p uv.1 uv.2 *
              (((allPairsDist k edges L).getD uv.1 []).getD uv.2 none).getD 0 : ℕ) : ℝ) /
              ((p : ℝ) * (A.sum : ℝ))).sum =
          ((mwuPairs k).map fun uv =>
            ((mwuDemandNum A p uv.1 uv.2 *
              (((allPairsDist k edges L).getD uv.1 []).getD uv.2 none).getD 0 : ℕ) : ℝ)).sum /
            ((p : ℝ) * (A.sum : ℝ)) := by
        clear hden_ne hWpos hWtot hppos
        induction mwuPairs k with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
      rw [hdiv, mul_div_cancel₀ _ hden_ne]
      rfl
    · intro u v huv
      have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ huv
      rw [productDemand_val_of_ne _ hne, hWtot, natWeight_apply, natWeight_apply,
        listWeight, listWeight]
      by_cases hAu : A.getD u.1 0 = 0
      · rw [mwuDemandNum, hAu]; simp
      · by_cases hAv : A.getD v.1 0 = 0
        · rw [mwuDemandNum, hAv]; simp
        · have hru : (indexedGraph k edges).Reachable u v :=
            hreach u v (Nat.pos_of_ne_zero hAu) (Nat.pos_of_ne_zero hAv)
          have hsome := (allPairsDist_getD hv L u v).mpr hru
          obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
          have hd_eq := allPairsDist_eq_some hv L hd
          rw [hd, Option.getD_some, mwuDemandNum, ← hd_eq]
          push_cast
          field_simp [hppos.ne', hWpos.ne']

end MWUHelpers

/-! ### Dual certificate soundness (`mwuConcurrentFlow = some L`) -/

section MWUDualSoundness

private lemma dual_bound_of_passes {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {A : List ℕ} (hA : A.length = k) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hAsum : 0 < A.sum)
    {L : List ℕ} (hL_sum : 0 < L.sum)
    (hreach : ∀ u v : Fin k, 0 < A.getD u.1 0 → 0 < A.getD v.1 0 →
      (indexedGraph k edges).Reachable u v)
    (hpass : mwuDen A q * L.sum ≤ 2 * mwuDualLHS k edges A p L) :
    1 / (2 * ((p : ℝ) / (q : ℝ))) ≤
      unorderedPairSum (fun u v =>
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
          weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hWR : (0 : ℝ) < (A.sum : ℝ) := by exact_mod_cast hAsum
  have hSR : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hL_sum
  have hreal : (q : ℝ) * (A.sum : ℝ) * (L.sum : ℝ) ≤ 2 * (mwuDualLHS k edges A p L : ℝ) := by
    have h1 : ((mwuDen A q * L.sum : ℕ) : ℝ) ≤ ((2 * mwuDualLHS k edges A p L : ℕ) : ℝ) := by
      exact_mod_cast hpass
    simpa [mwuDen, Nat.cast_mul] using h1
  rw [mwuDualLHS_real_eq hv hA hp L hreach] at hreal
  have hscale :
      unorderedPairSum (fun u v =>
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
          weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v) =
      unorderedPairSum (fun u v =>
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
          weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v) / (L.sum : ℝ) := by
    have hsym1 : ∀ u v : Fin k,
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
          weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v =
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val v u *
          weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) v u := by
      intro u v; rw [(productDemand _ _).symm u v, weightedDistReal_comm]
    have hsym2 : ∀ u v : Fin k,
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
          weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v =
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val v u *
          weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) v u := by
      intro u v; rw [(productDemand _ _).symm u v, weightedDistReal_comm]
    rw [unorderedPairSum_eq_half_sum, unorderedPairSum_eq_half_sum]
    have hsum :
        (∑ u : Fin k, ∑ v : Fin k,
          (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
            weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v) =
        (∑ u : Fin k, ∑ v : Fin k,
          (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
            weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v) /
          (L.sum : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro v _
      rw [weightedDistReal_normEdgeLen k edges L hL_sum u v, mul_div_assoc]
    rw [hsum]; ring
  rw [hscale]
  have htarget : 1 / (2 * ((p : ℝ) / (q : ℝ))) = (q : ℝ) / (2 * (p : ℝ)) := by field_simp
  rw [htarget, div_le_div_iff₀ (by positivity) hSR]
  have hdivW : (q : ℝ) * (L.sum : ℝ) ≤
      2 * (p : ℝ) * unorderedPairSum (fun u v =>
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
          weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v) := by
    nlinarith
  linarith

private lemma unit_walk_len_ge_one {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {u v : Fin k} (hne : u ≠ v) (w : (indexedGraph k edges).Walk u v) :
    (1 : ℝ) ≤ weightedWalkLen (unnormEdgeLen k edges (List.replicate edges.length 1)) w := by
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ mid _ hadj rest =>
    rw [weightedWalkLen_eq_sum, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    have hmem_e : canonPair u.1 mid.1 ∈ edges := (canonPair_mem_iff hv u mid).mpr hadj
    have hidx : edges.idxOf (canonPair u.1 mid.1) < edges.length :=
      List.idxOf_lt_length_of_mem hmem_e
    have he1 : (unnormEdgeLen k edges (List.replicate edges.length 1)).len s(u, mid) = 1 := by
      rw [unnormEdgeLen_apply, List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_replicate]
      simp
    have hrest_nn : 0 ≤ (rest.edges.map
        (unnormEdgeLen k edges (List.replicate edges.length 1)).len).sum :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
        exact (unnormEdgeLen _ _ _).nonneg e
    linarith

/-- **Dual soundness of `mwuConcurrentFlow`**: whenever `mwuConcurrentFlow k edges A p q = some L`,
`L` has length `edges.length`, strictly positive entries, normalized total length `1`, and certifies
the 2-approximate concurrent-flow LP dual bound `1 / (2 (p / q)) ≤ ∑ D_A dist_{ℓ_L}`. -/
theorem mwuConcurrentFlow_some_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {A : List ℕ} (hA : A.length = k) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hAsum : 0 < A.sum)
    (hreach : ∀ u v : Fin k, 0 < A.getD u.1 0 → 0 < A.getD v.1 0 →
      (indexedGraph k edges).Reachable u v)
    {L : List ℕ} (hsome : mwuConcurrentFlow k edges A p q = some L) :
    L.length = edges.length ∧
    0 < L.sum ∧
    (∀ w ∈ L, 0 < w) ∧
    (normEdgeLen k edges L).totalLength = 1 ∧
    1 / (2 * ((p : ℝ) / (q : ℝ))) ≤
      unorderedPairSum (fun u v =>
        (productDemand (natWeight (listWeight k A)) (natWeight_nonneg _)).val u v *
          weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v) := by
  unfold mwuConcurrentFlow at hsome
  dsimp only at hsome
  split_ifs at hsome with htriv hshort
  · simp only [Option.some.injEq] at hsome
    subst hsome
    have hm_pos : 0 < edges.length := by
      simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_or] at htriv
      exact List.length_pos_iff.mpr htriv.1
    have hshort' : edges.length * mwuDen A q ≤ 2 * mwuTotalDemand k A p :=
      of_decide_eq_true hshort
    have hL_len : (List.replicate edges.length 1).length = edges.length := List.length_replicate
    have hL_sum : (List.replicate edges.length 1).sum = edges.length := by
      simp [List.sum_replicate]
    have hL_pos : ∀ w ∈ List.replicate edges.length 1, 0 < w := by
      intro w hw; rw [List.mem_replicate] at hw; omega
    have hge_tot : mwuTotalDemand k A p ≤
        mwuDualLHS k edges A p (List.replicate edges.length 1) := by
      unfold mwuTotalDemand mwuDualLHS
      apply List.sum_le_sum
      intro uv huv
      have ⟨h1, h2⟩ := mem_mwuPairs_iff.mp huv
      let u : Fin k := ⟨uv.1, lt_trans h1 h2⟩
      let v : Fin k := ⟨uv.2, h2⟩
      by_cases hnum0 : mwuDemandNum A p uv.1 uv.2 = 0
      · rw [hnum0]; simp
      · have hAu : 0 < A.getD u.1 0 := by
          by_contra h0
          have h0' : A.getD uv.1 0 = 0 := by dsimp [u] at h0; omega
          rw [mwuDemandNum, h0'] at hnum0; simp at hnum0
        have hAv : 0 < A.getD v.1 0 := by
          by_contra h0
          have h0' : A.getD uv.2 0 = 0 := by dsimp [v] at h0; omega
          rw [mwuDemandNum, h0'] at hnum0; simp at hnum0
        have hru := hreach u v hAu hAv
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp
          ((allPairsDist_getD hv (List.replicate edges.length 1) u v).mpr hru)
        have hd_eq := allPairsDist_eq_some hv (List.replicate edges.length 1) hd
        have hd_ge1 : 1 ≤ d := by
          obtain ⟨path, hpath⟩ := weightedDist_achieved_by_path (indexedGraph k edges)
            (unnormEdgeLen k edges (List.replicate edges.length 1)) hru
          have hreal : (d : ℝ) = weightedWalkLen
              (unnormEdgeLen k edges (List.replicate edges.length 1)) path.1 := by
            rw [hd_eq, weightedDistReal_eq_toReal, ← hpath,
              ENNReal.toReal_ofReal (weightedWalkLen_nonneg _ _)]
          have hne : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp [u, v] at this; omega
          have h1R : (1 : ℝ) ≤ (d : ℝ) := by
            rw [hreal]; exact unit_walk_len_ge_one hv hne path.1
          exact_mod_cast h1R
        rw [show ((allPairsDist k edges (List.replicate edges.length 1)).getD uv.1 []).getD uv.2
            none = some d from hd, Option.getD_some]
        exact Nat.le_mul_of_pos_right _ hd_ge1
    have hpass : mwuDen A q * (List.replicate edges.length 1).sum ≤
        2 * mwuDualLHS k edges A p (List.replicate edges.length 1) := by
      rw [hL_sum, Nat.mul_comm]; omega
    exact ⟨hL_len, by omega, hL_pos, normEdgeLen_totalLength hv hL_len (by omega),
      dual_bound_of_passes hv hA hp hq hAsum (by omega) hreach hpass⟩
  · have hm_pos : 0 < edges.length := by
      simp only [Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq, not_or] at htriv
      exact List.length_pos_iff.mpr htriv.1
    have hM_pos : 0 < mwuInitM k edges.length := by unfold mwuInitM; omega
    obtain ⟨_, _, hfound⟩ := mwuIterStep_inv (k := k) (edges := edges) (A := A) (p := p) (q := q)
      (mwuInitM k edges.length) (mwuPhaseCount edges.length)
    obtain ⟨hL_len, hL_geM, hpass⟩ := hfound L hsome
    have hL_pos : ∀ w ∈ L, 0 < w := fun w hw => lt_of_lt_of_le hM_pos (hL_geM w hw)
    have hL_sum : 0 < L.sum := by
      rcases List.exists_mem_of_length_pos (by omega : 0 < L.length) with ⟨w, hw⟩
      exact lt_of_lt_of_le (hL_pos w hw) (List.le_sum_of_mem hw)
    exact ⟨hL_len, hL_sum, hL_pos, normEdgeLen_totalLength hv hL_len hL_sum,
      dual_bound_of_passes hv hA hp hq hAsum hL_sum hreach (of_decide_eq_true hpass)⟩

end MWUDualSoundness

/-! ### Primal routing soundness (`mwuConcurrentFlow = none`) -/


end Papers.arxiv_2602_15015
