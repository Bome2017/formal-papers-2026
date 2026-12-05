module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, "Constant-factor approximation
   of maximum distance-2 independent set in graphs of bounded merge-width", arXiv:2606.31369,
   https://arxiv.org/abs/2606.31369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.BitString
public import Papers.arxiv_2606_31369.MDSApproxCore
public import Papers.arxiv_2606_31369.SetCoverGap

import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.BitString
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Polynomial-Time Approximation Guarantees for Minimum Dominating Set

Proves validity, expected-size bounds, and high-probability approximation guarantees for the
strict probabilistic polynomial-time (`Cslib.Probability.IsPPTOn`) algorithm `mdsApproxAlg`
defined in `MDSApproxCore.lean`:

## Main results
- `mdsApproxDet_isDominatingSet`, `mdsApproxDet_nodup`, `mdsApproxDet_subset_vertices`,
  `mdsApproxAlg_support_valid`: every realization outputs a duplicate-free dominating set of
  `G.induced`.
- `mdsApproxDet_expectation_le_of_closed_trace`: expected size
  `≤ 15 · halvingK0 c · fracDomNum G.induced` under any closed-neighborhood linear trace bound `c`.
- **Theorem 2.6** (`thm_approx_mds`, `thm:approx_mds`, `main.tex:397-400`): for any non-decreasing
  `f : ℕ → ℕ` with `\pi_G(m) ≤ m · f(m)` for all `m ≥ 1`, `mdsApproxAlg G` achieves expected size
  `≤ 30720 · (log(f(|V|) + 3) + 2) · \gamma^*(G)` and outputs a valid dominating set of size
  `≤ 61440 · (log(f(|V|) + 3) + 2) · \gamma^*(G) ≤ O(\log f(|V|)) · \gamma(G)` with probability
  at least `1 / 2`.
- **Algorithmic Theorem 2.7** (`thm_mds_approx_mergeWidth_two`, `thm:mds_gap`, `main.tex:405-408`):
  for any graph `G` with `\mw_2(G.induced) ≤ k`, `mdsApproxAlg G` achieves an `O(k)`-approximation
  in strict probabilistic polynomial time.
-/

public section

namespace Papers.arxiv_2606_31369

open SimpleGraph Cslib.Complexity Cslib.Probability

section MDSGuarantees

/-! ### 1. Deterministic Validity of `mdsApproxDet` and `mdsApproxAlg` -/

private theorem list_getD_eq'' {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Every vertex output by `mdsApproxDet G bits` belongs to `G.vertices`. -/
theorem mdsApproxDet_subset_vertices (G : Cslib.Complexity.Graph) (bits : List Bool) :
    ∀ v ∈ mdsApproxDet G bits, v ∈ G.vertices := by
  obtain ⟨_, _, hlt, _, _⟩ := mdsApproxIdx_spec G bits
  intro v hv
  rw [mdsApproxDet_eq] at hv
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
  have hult : u < G.distinctVertices.length := hlt u hu
  rw [list_getD_eq'' _ _ hult]
  exact G.mem_distinctVertices.mp (List.getElem_mem hult)

/-- The vertex list output by `mdsApproxDet G bits` has no duplicate vertices. -/
theorem mdsApproxDet_nodup (G : Cslib.Complexity.Graph) (bits : List Bool) :
    (mdsApproxDet G bits).Nodup := by
  obtain ⟨hnodup, _, hlt, _, _⟩ := mdsApproxIdx_spec G bits
  rw [mdsApproxDet_eq]
  refine List.Nodup.map_on ?_ hnodup
  intro i hi j hj hEq
  have hilt : i < G.distinctVertices.length := hlt i hi
  have hjlt : j < G.distinctVertices.length := hlt j hj
  rw [list_getD_eq'' _ _ hilt, list_getD_eq'' _ _ hjlt] at hEq
  exact (List.Nodup.getElem_inj_iff G.nodup_distinctVertices).mp hEq

/-- For EVERY random seed `bits`, `mdsApproxDet G bits` is a valid dominating set of `G.induced`. -/
theorem mdsApproxDet_isDominatingSet (G : Cslib.Complexity.Graph) (bits : List Bool) :
    G.induced.IsDominatingSet {v : {v // v ∈ G.vertices} | v.1 ∈ mdsApproxDet G bits} := by
  obtain ⟨_, _, hlt, hdom, _⟩ := mdsApproxIdx_spec G bits
  rw [SimpleGraph.isDominatingSet_iff]
  intro x
  set xi := G.vertexEquiv.symm x
  obtain ⟨y, hy_mem, hadj⟩ := hdom xi.val xi.2
  have hylt : y < G.distinctVertices.length := hlt y hy_mem
  have hiff := (closedAdjBool_eq_true_iff G xi ⟨y, hylt⟩).mp hadj
  rw [G.vertexEquiv.apply_symm_apply x, mem_closedNeighborFinset] at hiff
  have hy_in : (G.vertexEquiv ⟨y, hylt⟩).1 ∈ mdsApproxDet G bits := by
    rw [mdsApproxDet_eq, G.vertexEquiv_apply]
    exact List.mem_map.mpr ⟨y, hy_mem, rfl⟩
  rcases hiff with heq | hadj'
  · exact Or.inl (heq ▸ hy_in)
  · exact Or.inr ⟨G.vertexEquiv ⟨y, hylt⟩, hy_in, hadj'⟩

/-- Every element in the support of `mdsApproxAlg G` is a valid duplicate-free dominating set. -/
theorem mdsApproxAlg_support_valid (G : Cslib.Complexity.Graph) (D : List ℕ)
    (hD : D ∈ (Cslib.ProbComp.eval (mdsApproxAlg G)).support) :
    D.Nodup ∧ (∀ v ∈ D, v ∈ G.vertices) ∧
      G.induced.IsDominatingSet {v : {v // v ∈ G.vertices} | v.1 ∈ D} := by
  rw [eval_mdsApproxAlg G, PMF.mem_support_map_iff] at hD
  obtain ⟨bits, _, rfl⟩ := hD
  exact ⟨mdsApproxDet_nodup G bits, mdsApproxDet_subset_vertices G bits,
    mdsApproxDet_isDominatingSet G bits⟩

/-! ### 2. Bitstring Fiber Decomposition and Range-System Helpers -/

/-- Projection from the full coin tape `Fin (Lmax * N₀) → Bool` to the first `L ≤ Lmax` rounds. -/
private def mdsTapeProj {L Lmax N₀ : ℕ} (hL : L ≤ Lmax) (r : Fin (Lmax * N₀) → Bool) :
    Fin L → Fin N₀ → Bool :=
  fun j p ↦ r ⟨j.val * N₀ + p.val, by
    have hj : j.val < Lmax := lt_of_lt_of_le j.2 hL
    have : (j.val + 1) * N₀ ≤ Lmax * N₀ := Nat.mul_le_mul_right N₀ hj
    have : j.val * N₀ + N₀ = (j.val + 1) * N₀ := by ring
    omega⟩

/-- Product decomposition of the full coin tape into its `L`-round prefix and unused tail. -/
private def mdsFiberEquiv {L Lmax N₀ : ℕ} (hL : L ≤ Lmax) :
    (Fin (Lmax * N₀) → Bool) ≃
      (Fin L → Fin N₀ → Bool) × ({k : Fin (Lmax * N₀) // L * N₀ ≤ k.val} → Bool) where
  toFun r := (mdsTapeProj hL r, fun k ↦ r k.1)
  invFun p k :=
    if hlt : k.val < L * N₀ then
      have hN0_pos : 0 < N₀ := by
        by_contra h0
        have hN0 : N₀ = 0 := by omega
        have hmul0 : L * N₀ = 0 := by rw [hN0, mul_zero]
        omega
      p.1 ⟨k.val / N₀, (Nat.div_lt_iff_lt_mul hN0_pos).mpr hlt⟩
        ⟨k.val % N₀, Nat.mod_lt _ hN0_pos⟩
    else p.2 ⟨k, by omega⟩
  left_inv r := by
    funext k
    by_cases hlt : k.val < L * N₀
    · have hN0_pos : 0 < N₀ := by
        by_contra h0
        have hN0 : N₀ = 0 := by omega
        have hmul0 : L * N₀ = 0 := by rw [hN0, mul_zero]
        omega
      simp only [hlt, ↓reduceDIte, mdsTapeProj]
      congr 1
      apply Fin.ext
      have := Nat.div_add_mod k.val N₀
      linarith
    · simp only [hlt, ↓reduceDIte]
  right_inv p := by
    rcases p with ⟨ω, tail⟩
    refine Prod.ext ?_ ?_
    · funext j q
      have hlt : j.val * N₀ + q.val < L * N₀ := by
        have : (j.val + 1) * N₀ ≤ L * N₀ := Nat.mul_le_mul_right N₀ j.2
        have : j.val * N₀ + N₀ = (j.val + 1) * N₀ := by ring
        omega
      have hN0_pos : 0 < N₀ := Nat.zero_lt_of_lt q.2
      simp only [mdsTapeProj, hlt, ↓reduceDIte]
      have hdiv : (j.val * N₀ + q.val) / N₀ = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hN0_pos, Nat.div_eq_of_lt q.2, Nat.add_zero]
      have hmod : (j.val * N₀ + q.val) % N₀ = q.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2]
      congr 1 <;> exact Fin.ext (by assumption)
    · funext k
      have hnot : ¬ k.1.val < L * N₀ := by have := k.2; omega
      simp only [hnot, ↓reduceDIte]

private theorem card_mdsFiberTail {L Lmax N₀ : ℕ} (hL : L ≤ Lmax) :
    Fintype.card ({k : Fin (Lmax * N₀) // L * N₀ ≤ k.val} → Bool) =
      2 ^ (Lmax * N₀ - L * N₀) := by
  classical
  rw [Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hcomp : (Finset.univ.filter fun k : Fin (Lmax * N₀) ↦ k.val < L * N₀).card = L * N₀ := by
    have hle : L * N₀ ≤ Lmax * N₀ := Nat.mul_le_mul_right N₀ hL
    refine (Finset.card_bij (fun k _ ↦ k.val)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)).trans
      (Finset.card_range _)
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Lmax * N₀)))) (p := fun k ↦ k.val < L * N₀)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at htot
  rw [Fintype.card_subtype]
  omega

/-- Vertex copy map from `Fin (gkDualCopies G).length` to `{v // v ∈ G.vertices}`. -/
private def mdsCopyVertex (G : Cslib.Complexity.Graph) :
    Fin (gkDualCopies G).length → {v // v ∈ G.vertices} :=
  fun p ↦ G.vertexEquiv ⟨(gkDualCopies G).getD p.val 0, gkDualCopies_lt G _ (by
    rw [list_getD_eq'' _ _ p.2]; exact List.getElem_mem p.2)⟩

/-- Range system over the explicit Garg–Könemann dual copies. -/
private noncomputable def mdsDualRange (G : Cslib.Complexity.Graph)
    (x : {v // v ∈ G.vertices}) : Finset (Fin (gkDualCopies G).length) := by
  classical
  exact Finset.univ.filter fun p ↦ mdsCopyVertex G p ∈ closedNeighborFinset G.induced x

private theorem mdsDualRange_covers (G : Cslib.Complexity.Graph)
    (x : {v // v ∈ G.vertices}) : gkDualThresh G ≤ (mdsDualRange G x).card := by
  classical
  have hcard_R : (mdsDualRange G x).card =
      ∑ v ∈ closedNeighborFinset G.induced x, gkDualMult G v := by
    have hfiber : ∀ v : {v // v ∈ G.vertices},
        (Finset.univ.filter fun p : Fin (gkDualCopies G).length ↦ mdsCopyVertex G p = v).card =
          gkDualMult G v := by
      intro v
      set ui := (G.vertexEquiv.symm v).val
      have hui : ui < G.distinctVertices.length := (G.vertexEquiv.symm v).2
      have hcount := count_gkDualCopies G hui
      have hcnt_eq : (gkDualCopies G).count ui =
          (Finset.univ.filter fun p : Fin (gkDualCopies G).length ↦
            (gkDualCopies G).getD p.val 0 = ui).card := by
        rw [List.count_eq_countP]
        have haux : ∀ (l : List ℕ) (a : ℕ),
            l.countP (· == a) =
              (Finset.univ.filter fun p : Fin l.length ↦ l.getD p.val 0 = a).card := by
          intro l a
          induction l with
          | nil => simp
          | cons b tl ih =>
            simp only [List.countP_cons, ih]
            have hcard_split :
                (Finset.univ.filter fun p : Fin (b :: tl).length ↦
                  (b :: tl).getD p.val 0 = a).card =
                (if b = a then 1 else 0) +
                (Finset.univ.filter fun p : Fin tl.length ↦ tl.getD p.val 0 = a).card := by
              rw [Finset.card_filter, Finset.card_filter, List.length_cons, Fin.sum_univ_succ]
              simp
            rw [hcard_split]
            by_cases hba : b = a <;> simp [hba, Nat.add_comm]
        exact haux (gkDualCopies G) ui
      have hfilt_eq :
          (Finset.univ.filter fun p : Fin (gkDualCopies G).length ↦ mdsCopyVertex G p = v) =
          Finset.univ.filter fun p : Fin (gkDualCopies G).length ↦
            (gkDualCopies G).getD p.val 0 = ui := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [mdsCopyVertex, ui]
        constructor
        · intro h
          have h1 := congrArg G.vertexEquiv.symm h
          rw [G.vertexEquiv.symm_apply_apply] at h1
          exact congrArg Fin.val h1
        · intro h
          have h1 : (⟨(gkDualCopies G).getD p.val 0, gkDualCopies_lt G _ (by
              rw [list_getD_eq'' _ _ p.2]; exact List.getElem_mem p.2)⟩ :
              Fin G.distinctVertices.length) = G.vertexEquiv.symm v := Fin.ext h
          rw [h1, G.vertexEquiv.apply_symm_apply]
      rw [hfilt_eq, ← hcnt_eq, hcount, gkDualMult_apply]
    have hbiUnion : mdsDualRange G x = (closedNeighborFinset G.induced x).biUnion
        (fun v ↦ Finset.univ.filter fun p : Fin (gkDualCopies G).length ↦
          mdsCopyVertex G p = v) := by
      ext p; simp [mdsDualRange]
    rw [hbiUnion, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun v _ ↦ hfiber v
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  rw [hcard_R]
  exact gkDualMult_covers G x

private theorem mdsDualRange_linear_trace (G : Cslib.Complexity.Graph) {c : ℕ}
    (htrace : ∀ A : Finset {v // v ∈ G.vertices}, A.Nonempty →
      (closedNeighborhoodTrace G.induced A).card ≤ c * A.card)
    (Y : Finset (Fin (gkDualCopies G).length)) (hY : Y.Nonempty) :
    ((Finset.univ : Finset {v // v ∈ G.vertices}).image fun x ↦ mdsDualRange G x ∩ Y).card ≤
      c * Y.card := by
  classical
  let A := Y.image (mdsCopyVertex G)
  have hA : A.Nonempty := hY.image (mdsCopyVertex G)
  have hcard_le :
      ((Finset.univ : Finset {v // v ∈ G.vertices}).image fun x ↦ mdsDualRange G x ∩ Y).card ≤
      (closedNeighborhoodTrace G.induced A).card := by
    let φ : Finset {v // v ∈ G.vertices} → Finset (Fin (gkDualCopies G).length) :=
      fun B ↦ Y.filter fun p ↦ mdsCopyVertex G p ∈ B
    have hsub :
        ((Finset.univ : Finset {v // v ∈ G.vertices}).image fun x ↦ mdsDualRange G x ∩ Y) ⊆
        (closedNeighborhoodTrace G.induced A).image φ := by
      intro T hT
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hT
      refine Finset.mem_image.mpr ⟨A.filter fun a ↦ a ∈ closedNeighborFinset G.induced x,
        mem_closedNeighborhoodTrace.mpr ⟨x, fun a ↦ by simp⟩, ?_⟩
      ext p
      simp only [φ, mdsDualRange, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpY, _, hpx⟩; exact ⟨hpx, hpY⟩
      · rintro ⟨hpx, hpY⟩; exact ⟨hpY, Finset.mem_image.mpr ⟨p, hpY, rfl⟩, hpx⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  calc ((Finset.univ : Finset {v // v ∈ G.vertices}).image fun x ↦ mdsDualRange G x ∩ Y).card
      ≤ (closedNeighborhoodTrace G.induced A).card := hcard_le
    _ ≤ c * A.card := htrace A hA
    _ ≤ c * Y.card := Nat.mul_le_mul_left c Finset.card_image_le

/-! ### 3. Per-Seed Coupling Between Executable Halving and `halvingBadTraces` -/

private theorem mdsDualRange_mem_iff (G : Cslib.Complexity.Graph)
    (p : Fin (gkDualCopies G).length) (v : Fin G.distinctVertices.length) :
    closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p.val 0) v.val = true ↔
      p ∈ mdsDualRange G (G.vertexEquiv v) := by
  classical
  have hcp_lt : (gkDualCopies G).getD p.val 0 < G.distinctVertices.length :=
    gkDualCopies_lt G _ (by rw [list_getD_eq'' _ _ p.2]; exact List.getElem_mem p.2)
  rw [closedAdjBool_comm,
    closedAdjBool_eq_true_iff G v ⟨(gkDualCopies G).getD p.val 0, hcp_lt⟩,
    mdsDualRange, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mdsCopyVertex]

private theorem halvingSurvive_inter_step (G : Cslib.Complexity.Graph) {L : ℕ}
    (ω : Fin L → Fin (gkDualCopies G).length → Bool) (i : Fin L) (x : {v // v ∈ G.vertices}) :
    mdsDualRange G x ∩ halvingSurvive ω (i.val + 1) =
      (mdsDualRange G x ∩ halvingSurvive ω i.val).filter fun p ↦ ω i p = true := by
  ext p
  simp only [Finset.mem_inter, Finset.mem_filter, mem_halvingSurvive]
  constructor
  · rintro ⟨hpR, hall⟩
    exact ⟨⟨hpR, fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)⟩, hall i (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨hpR, hall⟩, hcur⟩
    refine ⟨hpR, fun j hj ↦ ?_⟩
    by_cases hjeq : j.val = i.val
    · exact (Fin.ext hjeq) ▸ hcur
    · exact hall j (by omega)

private theorem mdsSurviving_mem_iff_ofFn (G : Cslib.Complexity.Graph) {L : ℕ}
    (hL_le : L ≤ mdsMaxRounds G) (r : Fin (mdsRandLen G) → Bool)
    {i : ℕ} (hi : i ≤ L) (p : ℕ) :
    p ∈ mdsSurviving (gkDualCopies G).length (List.ofFn r) i ↔
      ∃ hp : p < (gkDualCopies G).length, ⟨p, hp⟩ ∈ halvingSurvive (mdsTapeProj hL_le r) i := by
  simp only [mem_mdsSurviving, mem_halvingSurvive]
  constructor
  · rintro ⟨hp, hall⟩
    refine ⟨hp, fun j hj ↦ ?_⟩
    have h1 := hall j.val hj
    have hidx : j.val * (gkDualCopies G).length + p < mdsRandLen G := by
      have hj' : j.val < mdsMaxRounds G := lt_of_lt_of_le j.2 hL_le
      have : (j.val + 1) * (gkDualCopies G).length ≤ mdsMaxRounds G * (gkDualCopies G).length :=
        Nat.mul_le_mul_right _ hj'
      have : j.val * (gkDualCopies G).length + (gkDualCopies G).length =
          (j.val + 1) * (gkDualCopies G).length := by ring
      rw [mdsRandLen_eq_mul]; omega
    have hget : (List.ofFn r).getD (j.val * (gkDualCopies G).length + p) false =
        r ⟨j.val * (gkDualCopies G).length + p, hidx⟩ := by
      simp [List.getD_eq_getElem?_getD, hidx]
    rw [hget] at h1
    exact h1
  · rintro ⟨hp, hall⟩
    refine ⟨hp, fun j hj ↦ ?_⟩
    have h1 := hall ⟨j, lt_of_lt_of_le hj hi⟩ hj
    have hidx : j * (gkDualCopies G).length + p < mdsRandLen G := by
      have hj' : j < mdsMaxRounds G := lt_of_lt_of_le (lt_of_lt_of_le hj hi) hL_le
      have : (j + 1) * (gkDualCopies G).length ≤ mdsMaxRounds G * (gkDualCopies G).length :=
        Nat.mul_le_mul_right _ hj'
      have : j * (gkDualCopies G).length + (gkDualCopies G).length =
          (j + 1) * (gkDualCopies G).length := by ring
      rw [mdsRandLen_eq_mul]; omega
    have hget : (List.ofFn r).getD (j * (gkDualCopies G).length + p) false =
        r ⟨j * (gkDualCopies G).length + p, hidx⟩ := by
      simp [List.getD_eq_getElem?_getD, hidx]
    rw [hget]
    exact h1

private theorem mdsSurviving_countP_eq (G : Cslib.Complexity.Graph) {L : ℕ}
    (bits : List Bool) (ω : Fin L → Fin (gkDualCopies G).length → Bool)
    {i : ℕ}
    (hsurv : ∀ p, p ∈ mdsSurviving (gkDualCopies G).length bits i ↔
      ∃ hp : p < (gkDualCopies G).length, ⟨p, hp⟩ ∈ halvingSurvive ω i)
    (v : Fin G.distinctVertices.length) :
    ((mdsSurviving (gkDualCopies G).length bits i).countP fun p ↦
        closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v.val) =
      (mdsDualRange G (G.vertexEquiv v) ∩ halvingSurvive ω i).card := by
  classical
  rw [List.countP_eq_length_filter]
  have hnodup : ((mdsSurviving (gkDualCopies G).length bits i).filter fun p ↦
      closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v.val).Nodup :=
    List.Nodup.filter _ (nodup_mdsSurviving _ _ _)
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij
    (fun p hp ↦ ⟨p, ((hsurv p).mp (List.mem_filter.mp (List.mem_toFinset.mp hp)).1).choose⟩)
    (fun p hp ↦ by
      obtain ⟨hpS, hpadj⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
      have hp_lt := ((hsurv p).mp hpS).choose
      have hp_mem := ((hsurv p).mp hpS).choose_spec
      exact Finset.mem_inter.mpr ⟨(mdsDualRange_mem_iff G ⟨p, hp_lt⟩ v).mp hpadj, hp_mem⟩)
    (fun _ _ _ _ h ↦ Fin.mk.inj h)
    (fun p hp ↦ by
      obtain ⟨hpR, hpS⟩ := Finset.mem_inter.mp hp
      refine ⟨p.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(hsurv p.val).mpr ⟨p.2, hpS⟩, (mdsDualRange_mem_iff G p v).mpr hpR⟩), rfl⟩)

private theorem mdsSurviving_trace_eq_iff (G : Cslib.Complexity.Graph) {L : ℕ}
    (bits : List Bool) (ω : Fin L → Fin (gkDualCopies G).length → Bool)
    {i : ℕ}
    (hsurv : ∀ p, p ∈ mdsSurviving (gkDualCopies G).length bits i ↔
      ∃ hp : p < (gkDualCopies G).length, ⟨p, hp⟩ ∈ halvingSurvive ω i)
    (v v' : Fin G.distinctVertices.length) :
    ((mdsSurviving (gkDualCopies G).length bits i).all fun p ↦
      closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v.val ==
        closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v'.val) = true ↔
      mdsDualRange G (G.vertexEquiv v) ∩ halvingSurvive ω i =
        mdsDualRange G (G.vertexEquiv v') ∩ halvingSurvive ω i := by
  rw [List.all_eq_true]
  constructor
  · intro hall
    ext p
    simp only [Finset.mem_inter]
    constructor <;> rintro ⟨hpR, hpS⟩
    · have h1 := hall p.val ((hsurv p.val).mpr ⟨p.2, hpS⟩)
      rw [beq_iff_eq] at h1
      exact ⟨(mdsDualRange_mem_iff G p v').mp (h1 ▸ (mdsDualRange_mem_iff G p v).mpr hpR), hpS⟩
    · have h1 := hall p.val ((hsurv p.val).mpr ⟨p.2, hpS⟩)
      rw [beq_iff_eq] at h1
      exact ⟨(mdsDualRange_mem_iff G p v).mp (h1.symm ▸ (mdsDualRange_mem_iff G p v').mpr hpR),
        hpS⟩
  · intro heq p hp
    obtain ⟨hp_lt, hpS⟩ := (hsurv p).mp hp
    rw [beq_iff_eq]
    have hiff : closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v.val = true ↔
        closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v'.val = true := by
      rw [mdsDualRange_mem_iff G ⟨p, hp_lt⟩ v, mdsDualRange_mem_iff G ⟨p, hp_lt⟩ v']
      have := Finset.ext_iff.mp heq ⟨p, hp_lt⟩
      simp only [Finset.mem_inter, hpS, and_true] at this
      exact this
    cases h1 : closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v.val <;>
      cases h2 : closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v'.val <;>
      simp_all

private theorem mdsRoundPatch_length_le (G : Cslib.Complexity.Graph) {L : ℕ}
    (bits : List Bool) (ω : Fin L → Fin (gkDualCopies G).length → Bool)
    (hsurv : ∀ i ≤ L, ∀ p, p ∈ mdsSurviving (gkDualCopies G).length bits i ↔
      ∃ hp : p < (gkDualCopies G).length, ⟨p, hp⟩ ∈ halvingSurvive ω i)
    (i : Fin L) :
    (mdsRoundPatch G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L bits i.val).length ≤
      (halvingBadTraces (mdsDualRange G) (gkDualThresh G) ω i).card := by
  classical
  rw [length_mdsRoundPatch]
  set badVs := (List.range G.distinctVertices.length).filter fun v ↦
    let si := mdsSurviving (gkDualCopies G).length bits i.val
    let sNext := mdsSurviving (gkDualCopies G).length bits (i.val + 1)
    let degI := si.countP fun p ↦
      closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v
    let degN := sNext.countP fun p ↦
      closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v
    decide (gkDualThresh G * halvingNum L i.val ≤ degI * halvingDen L i.val) &&
      decide (degN * halvingDen L (i.val + 1) < gkDualThresh G * halvingNum L (i.val + 1)) &&
      !(List.range v).any fun v' ↦
        si.all fun p ↦
          closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v ==
            closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v'
  have hnodup : badVs.Nodup := List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_le_card_of_injOn
    (fun v ↦ if hv : v < G.distinctVertices.length then
      mdsDualRange G (G.vertexEquiv ⟨v, hv⟩) ∩ halvingSurvive ω i.val else ∅)
    (fun v hv ↦ by
      obtain ⟨hv_rng, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv)
      have hvn : v < G.distinctVertices.length := List.mem_range.mp hv_rng
      simp only [hvn, ↓reduceDIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hc1, hc2⟩, _⟩ := hcond
      rw [mdsSurviving_countP_eq G bits ω (hsurv i.val i.2.le) ⟨v, hvn⟩] at hc1
      rw [mdsSurviving_countP_eq G bits ω (hsurv (i.val + 1) i.2) ⟨v, hvn⟩,
        halvingSurvive_inter_step G ω i] at hc2
      have hact : mdsDualRange G (G.vertexEquiv ⟨v, hvn⟩) ∩ halvingSurvive ω i.val ∈
          halvingActiveTraces (mdsDualRange G) (gkDualThresh G) ω i :=
        mem_halvingActiveTraces.mpr
          ⟨⟨G.vertexEquiv ⟨v, hvn⟩, rfl⟩,
            (halvingThresh_le_iff L (gkDualThresh G) i.val _).mpr hc1⟩
      exact mem_halvingBadTraces.mpr
        ⟨hact, (lt_halvingThresh_iff L (gkDualThresh G) (i.val + 1) _).mpr hc2⟩)
    (fun v₁ hv₁ v₂ hv₂ hEq ↦ by
      obtain ⟨hv₁_rng, hcond₁⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv₁)
      obtain ⟨hv₂_rng, hcond₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hv₂)
      have hv₁n : v₁ < G.distinctVertices.length := List.mem_range.mp hv₁_rng
      have hv₂n : v₂ < G.distinctVertices.length := List.mem_range.mp hv₂_rng
      simp only [hv₁n, hv₂n, ↓reduceDIte] at hEq
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcond₁ hcond₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hfalse := hcond₂.2 v₁ (List.mem_range.mpr hlt)
        have htrue :=
          (mdsSurviving_trace_eq_iff G bits ω (hsurv i.val i.2.le) ⟨v₂, hv₂n⟩ ⟨v₁, hv₁n⟩).mpr
            hEq.symm
        rw [htrue] at hfalse
        exact absurd rfl hfalse
      · have hfalse := hcond₁.2 v₂ (List.mem_range.mpr hgt)
        have htrue :=
          (mdsSurviving_trace_eq_iff G bits ω (hsurv i.val i.2.le) ⟨v₁, hv₁n⟩ ⟨v₂, hv₂n⟩).mpr hEq
        rw [htrue] at hfalse
        exact absurd rfl hfalse)

/-- Whenever `bits` agrees with `ω` on rounds `0, ..., L - 1`, the deduplicated union of final
survivors and round patches inside `mdsCandIdx` dominates every vertex of `G`. -/
private theorem mdsCandIdx_dedup_dom (G : Cslib.Complexity.Graph) {L : ℕ}
    (bits : List Bool) (ω : Fin L → Fin (gkDualCopies G).length → Bool)
    (hsurv : ∀ i ≤ L, ∀ p, p ∈ mdsSurviving (gkDualCopies G).length bits i ↔
      ∃ hp : p < (gkDualCopies G).length, ⟨p, hp⟩ ∈ halvingSurvive ω i) :
    let raw := (mdsSurviving (gkDualCopies G).length bits L).map
        (fun p ↦ (gkDualCopies G).getD p 0) ++
      (List.range L).flatMap
        (mdsRoundPatch G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L bits)
    let dedup := (List.range G.distinctVertices.length).filter fun u ↦ raw.any fun a ↦ a == u
    ((List.range G.distinctVertices.length).all fun x ↦
      dedup.any fun y ↦ closedAdjBool G G.distinctVertices x y) = true := by
  classical
  have ht₀_pos : 1 ≤ gkDualThresh G := one_le_gkDualThresh G
  dsimp only
  set raw := (mdsSurviving (gkDualCopies G).length bits L).map
      (fun p ↦ (gkDualCopies G).getD p 0) ++
    (List.range L).flatMap
      (mdsRoundPatch G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L bits)
  set dedup := (List.range G.distinctVertices.length).filter fun u ↦ raw.any fun a ↦ a == u
  rw [List.all_eq_true]
  intro v hv
  have hvn : v < G.distinctVertices.length := List.mem_range.mp hv
  rw [List.any_eq_true]
  set x := G.vertexEquiv ⟨v, hvn⟩
  by_cases hlast :
      halvingThresh L (gkDualThresh G) L ≤ ((mdsDualRange G x ∩ halvingSurvive ω L).card : ℝ)
  · have hposT : 0 < (mdsDualRange G x ∩ halvingSurvive ω L).card := by
      have htp : 0 < halvingThresh L (gkDualThresh G) L := by
        rw [halvingThresh_eq_div]
        exact div_pos
          (mul_pos (by exact_mod_cast ht₀_pos) (by exact_mod_cast halvingNum_pos L L))
          (by exact_mod_cast halvingDen_pos L L)
      exact_mod_cast htp.trans_le hlast
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hposT
    obtain ⟨hpR, hpS⟩ := Finset.mem_inter.mp hp
    set u := (gkDualCopies G).getD p.val 0
    have hu_lt : u < G.distinctVertices.length :=
      gkDualCopies_lt G u (by
        dsimp only [u]; rw [list_getD_eq'' _ _ p.2]; exact List.getElem_mem p.2)
    have hu_raw : u ∈ raw := List.mem_append_left _ (List.mem_map.mpr
      ⟨p.val, (hsurv L le_rfl p.val).mpr ⟨p.2, hpS⟩, rfl⟩)
    have hu_dedup : u ∈ dedup := List.mem_filter.mpr
      ⟨List.mem_range.mpr hu_lt, List.any_eq_true.mpr ⟨u, hu_raw, beq_self_eq_true u⟩⟩
    refine ⟨u, hu_dedup, ?_⟩
    rw [closedAdjBool_comm]
    exact (mdsDualRange_mem_iff G p ⟨v, hvn⟩).mpr hpR
  · push Not at hlast
    have hex_drop : ∃ i < L,
        halvingThresh L (gkDualThresh G) i ≤
          ((mdsDualRange G x ∩ halvingSurvive ω i).card : ℝ) ∧
        ((mdsDualRange G x ∩ halvingSurvive ω (i + 1)).card : ℝ) <
          halvingThresh L (gkDualThresh G) (i + 1) := by
      have hex_lt : ∃ m ≤ L,
          ((mdsDualRange G x ∩ halvingSurvive ω m).card : ℝ) <
            halvingThresh L (gkDualThresh G) m := ⟨L, le_rfl, hlast⟩
      set m := Nat.find hex_lt with hm_def
      obtain ⟨hm_le, hm_lt⟩ := Nat.find_spec hex_lt
      rw [← hm_def] at hm_le hm_lt
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, halvingThresh_zero, halvingSurvive_zero, Finset.inter_univ] at hm_lt
        have hge : (gkDualThresh G : ℝ) ≤ ((mdsDualRange G x).card : ℝ) := by
          exact_mod_cast mdsDualRange_covers G x
        linarith
      have hprev : halvingThresh L (gkDualThresh G) (m - 1) ≤
          ((mdsDualRange G x ∩ halvingSurvive ω (m - 1)).card : ℝ) := by
        by_contra hlt_prev
        push Not at hlt_prev
        exact Nat.find_min hex_lt (m := m - 1) (by omega) ⟨by omega, hlt_prev⟩
      exact ⟨m - 1, by omega, hprev, by rwa [Nat.sub_add_cancel hm_pos]⟩
    obtain ⟨i, hiL, hge_i, hlt_next⟩ := hex_drop
    have hex_v0 : ∃ v' : ℕ, ∃ hv' : v' < G.distinctVertices.length,
        mdsDualRange G (G.vertexEquiv ⟨v', hv'⟩) ∩ halvingSurvive ω i =
          mdsDualRange G x ∩ halvingSurvive ω i := ⟨v, hvn, rfl⟩
    set v₀ := Nat.find hex_v0 with hv₀_def
    obtain ⟨hv₀_lt, hv₀_eq⟩ := Nat.find_spec hex_v0
    have hv₀_first : ∀ v' < v₀,
        ((mdsSurviving (gkDualCopies G).length bits i).all fun p ↦
          closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v₀ ==
            closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v') = false := by
      intro v' hv'
      cases hb : ((mdsSurviving (gkDualCopies G).length bits i).all fun p ↦
          closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v₀ ==
            closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v')
      · rfl
      · exfalso
        have heq' := (mdsSurviving_trace_eq_iff G bits ω (hsurv i hiL.le)
          ⟨v₀, hv₀_lt⟩ ⟨v', lt_trans hv' hv₀_lt⟩).mp hb
        exact Nat.find_min hex_v0 hv' ⟨lt_trans hv' hv₀_lt, heq'.symm.trans hv₀_eq⟩
    have hv₀_next_eq :
        mdsDualRange G (G.vertexEquiv ⟨v₀, hv₀_lt⟩) ∩ halvingSurvive ω (i + 1) =
          mdsDualRange G x ∩ halvingSurvive ω (i + 1) := by
      rw [halvingSurvive_inter_step G ω ⟨i, hiL⟩, halvingSurvive_inter_step G ω ⟨i, hiL⟩, hv₀_eq]
    have hpos_i : 0 < (mdsDualRange G (G.vertexEquiv ⟨v₀, hv₀_lt⟩) ∩ halvingSurvive ω i).card := by
      have htp : 0 < halvingThresh L (gkDualThresh G) i := by
        rw [halvingThresh_eq_div]
        exact div_pos
          (mul_pos (by exact_mod_cast ht₀_pos) (by exact_mod_cast halvingNum_pos L i))
          (by exact_mod_cast halvingDen_pos L i)
      rw [hv₀_eq]
      exact_mod_cast htp.trans_le hge_i
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hpos_i
    obtain ⟨hp0R, hp0S⟩ := Finset.mem_inter.mp hp0
    have hfind_isSome : ((mdsSurviving (gkDualCopies G).length bits i).find?
        fun p ↦ closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v₀).isSome =
        true := by
      rw [List.find?_isSome]
      exact ⟨p0.val, (hsurv i hiL.le p0.val).mpr ⟨p0.2, hp0S⟩,
        (mdsDualRange_mem_iff G p0 ⟨v₀, hv₀_lt⟩).mpr hp0R⟩
    obtain ⟨p, hp_find⟩ := Option.isSome_iff_exists.mp hfind_isSome
    have hp_memS : p ∈ mdsSurviving (gkDualCopies G).length bits i :=
      List.mem_of_find?_eq_some hp_find
    have hp_adj0 : closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v₀ = true :=
      List.find?_some
        (p := fun q ↦ closedAdjBool G G.distinctVertices ((gkDualCopies G).getD q 0) v₀) hp_find
    obtain ⟨hp_lt, hp_surv⟩ := (hsurv i hiL.le p).mp hp_memS
    have hp_in_R0 :
        ⟨p, hp_lt⟩ ∈ mdsDualRange G (G.vertexEquiv ⟨v₀, hv₀_lt⟩) ∩ halvingSurvive ω i :=
      Finset.mem_inter.mpr ⟨(mdsDualRange_mem_iff G ⟨p, hp_lt⟩ ⟨v₀, hv₀_lt⟩).mp hp_adj0, hp_surv⟩
    rw [hv₀_eq] at hp_in_R0
    have hp_adj_v : closedAdjBool G G.distinctVertices ((gkDualCopies G).getD p 0) v = true :=
      (mdsDualRange_mem_iff G ⟨p, hp_lt⟩ ⟨v, hvn⟩).mpr (Finset.mem_inter.mp hp_in_R0).1
    set u := (gkDualCopies G).getD p 0
    have hu_lt : u < G.distinctVertices.length :=
      gkDualCopies_lt G u (by
        dsimp only [u]; rw [list_getD_eq'' _ _ hp_lt]; exact List.getElem_mem hp_lt)
    have hu_patch :
        u ∈ mdsRoundPatch G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L bits i := by
      refine mem_mdsRoundPatch_of_find G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L
        bits i v₀ p hv₀_lt ?_ ?_ hv₀_first hp_find
      · rw [mdsSurviving_countP_eq G bits ω (hsurv i hiL.le) ⟨v₀, hv₀_lt⟩, hv₀_eq]
        exact (halvingThresh_le_iff L (gkDualThresh G) i _).mp hge_i
      · rw [mdsSurviving_countP_eq G bits ω (hsurv (i + 1) hiL) ⟨v₀, hv₀_lt⟩, hv₀_next_eq]
        exact (lt_halvingThresh_iff L (gkDualThresh G) (i + 1) _).mp hlt_next
    have hu_raw : u ∈ raw := List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hiL, hu_patch⟩)
    have hu_dedup : u ∈ dedup := List.mem_filter.mpr
      ⟨List.mem_range.mpr hu_lt, List.any_eq_true.mpr ⟨u, hu_raw, beq_self_eq_true u⟩⟩
    refine ⟨u, hu_dedup, ?_⟩
    rw [closedAdjBool_comm]
    exact hp_adj_v

/-- Exact per-seed coupling: for any candidate round count `L ≤ mdsMaxRounds G`, the executable
algorithm's output size on `List.ofFn r` is bounded above by the abstract halving bound on
`mdsTapeProj hL_le r`. -/
private theorem mdsApproxDet_length_le_halving (G : Cslib.Complexity.Graph) {L : ℕ}
    (hL_le : L ≤ mdsMaxRounds G) (r : Fin (mdsRandLen G) → Bool) :
    (mdsApproxDet G (List.ofFn r)).length ≤
      (halvingSurvive (mdsTapeProj hL_le r) L).card +
        ∑ i : Fin L, (halvingBadTraces (mdsDualRange G) (gkDualThresh G)
          (mdsTapeProj hL_le r) i).card := by
  classical
  set bits := List.ofFn r
  set ω := mdsTapeProj hL_le r
  have hsurv : ∀ i ≤ L, ∀ p, p ∈ mdsSurviving (gkDualCopies G).length bits i ↔
      ∃ hp : p < (gkDualCopies G).length, ⟨p, hp⟩ ∈ halvingSurvive ω i :=
    fun _ hi p ↦ mdsSurviving_mem_iff_ofFn G hL_le r hi p
  have hstep1 : (mdsApproxDet G bits).length ≤
      (mdsCandIdx G G.distinctVertices (gkDualCopies G) (gkDualThresh G) bits L).length := by
    simp only [mdsApproxDet_eq, List.length_map]
    exact (mdsApproxIdx_spec G bits).2.2.2.2 L hL_le
  have hsurv_len : (mdsSurviving (gkDualCopies G).length bits L).length =
      (halvingSurvive ω L).card := by
    have hnodup : (mdsSurviving (gkDualCopies G).length bits L).Nodup :=
      nodup_mdsSurviving _ _ _
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_bij
      (fun p hp ↦ ⟨p, ((hsurv L le_rfl p).mp (List.mem_toFinset.mp hp)).choose⟩)
      (fun p hp ↦ ((hsurv L le_rfl p).mp (List.mem_toFinset.mp hp)).choose_spec)
      (fun _ _ _ _ h ↦ Fin.mk.inj h)
      (fun p hp ↦ ⟨p.val, List.mem_toFinset.mpr ((hsurv L le_rfl p.val).mpr ⟨p.2, hp⟩), rfl⟩)
  set raw := (mdsSurviving (gkDualCopies G).length bits L).map
      (fun p ↦ (gkDualCopies G).getD p 0) ++
    (List.range L).flatMap
      (mdsRoundPatch G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L bits)
  set dedup := (List.range G.distinctVertices.length).filter fun u ↦ raw.any fun a ↦ a == u
  have hcand_eq :
      mdsCandIdx G G.distinctVertices (gkDualCopies G) (gkDualThresh G) bits L = dedup :=
    mdsCandIdx_eq_dedup_of_dom G G.distinctVertices (gkDualCopies G) (gkDualThresh G) bits L
      (mdsCandIdx_dedup_dom G bits ω hsurv)
  have hdedup_le_raw : dedup.length ≤ raw.length := by
    have hnodup : dedup.Nodup := List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnodup]
    have hsub : dedup.toFinset ⊆ raw.toFinset := by
      intro u hu
      have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hu)).2
      obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp h1
      rw [beq_iff_eq] at heq
      exact List.mem_toFinset.mpr (heq ▸ ha)
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le raw)
  have hflat_le :
      ((List.range L).flatMap
        (mdsRoundPatch G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L bits)).length ≤
      ∑ i : Fin L, (halvingBadTraces (mdsDualRange G) (gkDualThresh G) ω i).card := by
    have hlen_flat : ∀ m : ℕ,
        ((List.range m).flatMap
          (mdsRoundPatch G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L bits)).length =
          ∑ i : Fin m,
            (mdsRoundPatch G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L bits
              i.val).length := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.length_append, Fin.sum_univ_castSucc, ih]
        rfl
    rw [hlen_flat L]
    exact Finset.sum_le_sum fun i _ ↦ mdsRoundPatch_length_le G bits ω hsurv i
  calc (mdsApproxDet G bits).length
      ≤ (mdsCandIdx G G.distinctVertices (gkDualCopies G) (gkDualThresh G) bits L).length := hstep1
    _ = dedup.length := by rw [hcand_eq]
    _ ≤ raw.length := hdedup_le_raw
    _ = (mdsSurviving (gkDualCopies G).length bits L).length +
          ((List.range L).flatMap
            (mdsRoundPatch G G.distinctVertices (gkDualCopies G) (gkDualThresh G) L bits)).length :=
        by simp [raw]
    _ ≤ (halvingSurvive ω L).card +
          ∑ i : Fin L, (halvingBadTraces (mdsDualRange G) (gkDualThresh G) ω i).card := by
        rw [hsurv_len]
        exact Nat.add_le_add_left hflat_le _

/-! ### 4. Expected-Size Bound, Markov Inequality, and Theorems 2.6 & 2.7 -/

/-- Core expected-size bound for `mdsApproxDet G` under any closed-neighborhood linear trace
bound `c ≥ 1`:
`E_r[|mdsApproxDet G r|] ≤ 15 · halvingK0 c · fracDomNum G.induced`. -/
theorem mdsApproxDet_expectation_le_of_closed_trace (G : Cslib.Complexity.Graph) {c : ℕ}
    (hc : 1 ≤ c)
    (htrace : ∀ A : Finset {v // v ∈ G.vertices}, A.Nonempty →
      (closedNeighborhoodTrace G.induced A).card ≤ c * A.card) :
    (∑ r : Fin (mdsRandLen G) → Bool, ((mdsApproxDet G (List.ofFn r)).length : ℝ)) ≤
      (2 : ℝ) ^ (mdsRandLen G) * (15 * (halvingK0 c : ℝ) * fracDomNum G.induced) := by
  classical
  by_cases hn0 : G.distinctVertices.length = 0
  · have hlen0 : ∀ r : Fin (mdsRandLen G) → Bool, (mdsApproxDet G (List.ofFn r)).length = 0 := by
      intro r
      have hle := (mdsApproxIdx_spec G (List.ofFn r)).2.1
      simp only [mdsApproxDet_eq, List.length_map]
      omega
    have hfd0 : 0 ≤ fracDomNum G.induced := by
      rw [fracDomNum_eq_fracDist2IndepNum]; exact fracDist2IndepNum_nonneg G.induced
    have hK0 : (0 : ℝ) ≤ halvingK0 c := Nat.cast_nonneg _
    simp only [hlen0, Nat.cast_zero, Finset.sum_const_zero]
    positivity
  have ht₀_pos : 1 ≤ gkDualThresh G := one_le_gkDualThresh G
  set L := halvingRounds c (gkDualThresh G)
  have hL_le : L ≤ mdsMaxRounds G := by
    rw [mdsMaxRounds_eq]; exact halvingRounds_le_size c (gkDualThresh G)
  have hsum_push : ∑ r : Fin (mdsMaxRounds G * (gkDualCopies G).length) → Bool,
      (((halvingSurvive (mdsTapeProj hL_le r) L).card +
        ∑ i : Fin L, (halvingBadTraces (mdsDualRange G) (gkDualThresh G)
          (mdsTapeProj hL_le r) i).card : ℕ) : ℝ) =
      (2 : ℝ) ^ (mdsMaxRounds G * (gkDualCopies G).length - L * (gkDualCopies G).length) *
        ∑ ω : Fin L → Fin (gkDualCopies G).length → Bool,
          (((halvingSurvive ω L).card +
            ∑ i : Fin L, (halvingBadTraces (mdsDualRange G) (gkDualThresh G) ω i).card : ℕ) :
              ℝ) := by
    rw [← Equiv.sum_comp (mdsFiberEquiv hL_le).symm, Fintype.sum_prod_type]
    have hproj_symm : ∀ (ω : Fin L → Fin (gkDualCopies G).length → Bool)
        (tail : {k : Fin (mdsMaxRounds G * (gkDualCopies G).length) //
          L * (gkDualCopies G).length ≤ k.val} → Bool),
        mdsTapeProj hL_le ((mdsFiberEquiv hL_le).symm (ω, tail)) = ω := fun ω tail ↦
      congrArg Prod.fst ((mdsFiberEquiv hL_le).apply_symm_apply (ω, tail))
    simp only [hproj_symm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      card_mdsFiberTail hL_le, Nat.cast_pow, Nat.cast_ofNat]
  have hhalving := sum_card_halvingSurvive_add_badTraces_le (mdsDualRange G) hc ht₀_pos
    (mdsDualRange_linear_trace G htrace)
  rw [Fintype.card_fin] at hhalving
  have hpow_combine :
      (2 : ℝ) ^ (mdsMaxRounds G * (gkDualCopies G).length - L * (gkDualCopies G).length) *
        (2 : ℝ) ^ (L * (gkDualCopies G).length) =
      (2 : ℝ) ^ (mdsMaxRounds G * (gkDualCopies G).length) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.mul_le_mul_right _ hL_le)]
  have hratio : (((gkDualCopies G).length : ℝ) / (gkDualThresh G : ℝ)) ≤
      3 * fracDomNum G.induced := by
    have hN0_eq : (gkDualCopies G).length = ∑ v : {v // v ∈ G.vertices}, gkDualMult G v := by
      rw [sum_gkDualMult_eq]; exact length_gkDualCopies G
    rw [hN0_eq]
    exact gkDual_ratio_le_three_mul_fracDomNum G
  calc ∑ r : Fin (mdsRandLen G) → Bool, ((mdsApproxDet G (List.ofFn r)).length : ℝ)
      ≤ ∑ r : Fin (mdsMaxRounds G * (gkDualCopies G).length) → Bool,
          (((halvingSurvive (mdsTapeProj hL_le r) L).card +
            ∑ i : Fin L, (halvingBadTraces (mdsDualRange G) (gkDualThresh G)
              (mdsTapeProj hL_le r) i).card : ℕ) : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ by exact_mod_cast mdsApproxDet_length_le_halving G hL_le r
    _ = (2 : ℝ) ^ (mdsMaxRounds G * (gkDualCopies G).length - L * (gkDualCopies G).length) *
          ∑ ω : Fin L → Fin (gkDualCopies G).length → Bool,
            (((halvingSurvive ω L).card +
              ∑ i : Fin L, (halvingBadTraces (mdsDualRange G) (gkDualThresh G) ω i).card : ℕ) :
                ℝ) := hsum_push
    _ ≤ (2 : ℝ) ^ (mdsMaxRounds G * (gkDualCopies G).length - L * (gkDualCopies G).length) *
          ((2 : ℝ) ^ (L * (gkDualCopies G).length) *
            (5 * (halvingK0 c : ℝ) * (((gkDualCopies G).length : ℝ) / (gkDualThresh G : ℝ)))) :=
        mul_le_mul_of_nonneg_left hhalving (by positivity)
    _ = (2 : ℝ) ^ (mdsMaxRounds G * (gkDualCopies G).length) *
          (5 * (halvingK0 c : ℝ) * (((gkDualCopies G).length : ℝ) / (gkDualThresh G : ℝ))) := by
        rw [← mul_assoc, hpow_combine]
    _ ≤ (2 : ℝ) ^ (mdsMaxRounds G * (gkDualCopies G).length) *
          (5 * (halvingK0 c : ℝ) * (3 * fracDomNum G.induced)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (2 : ℝ) ^ (mdsRandLen G) * (15 * (halvingK0 c : ℝ) * fracDomNum G.induced) := by
        rw [mdsRandLen_eq_mul]; ring

/-- Markov's inequality on `Fin M → Bool`: if `∑ r, g(r) ≤ 2^M · B` with `0 ≤ g(r)`, then at
least half of all bitstrings satisfy `g(r) ≤ 2 · B`. -/
private theorem markov_half_bitstring {M : ℕ} {g : (Fin M → Bool) → ℝ} {B : ℝ}
    (hg : ∀ r, 0 ≤ g r) (hsum : ∑ r : Fin M → Bool, g r ≤ (2 : ℝ) ^ M * B) :
    (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun r : Fin M → Bool ↦ g r ≤ 2 * B).card : ℝ) / (2 : ℝ) ^ M := by
  classical
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rw [div_le_div_iff₀ (by norm_num) h2pos]
  by_contra hlt
  push Not at hlt
  have hcard_tot : (Finset.univ.filter fun r : Fin M → Bool ↦ g r ≤ 2 * B).card +
      (Finset.univ.filter fun r : Fin M → Bool ↦ ¬ g r ≤ 2 * B).card = 2 ^ M := by
    have := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin M → Bool))) (p := fun r ↦ g r ≤ 2 * B)
    simpa [Fintype.card_fun, Fintype.card_bool] using this
  have hbad_gt : (2 : ℝ) ^ M / 2 <
      ((Finset.univ.filter fun r : Fin M → Bool ↦ ¬ g r ≤ 2 * B).card : ℝ) := by
    have htotR : ((Finset.univ.filter fun r : Fin M → Bool ↦ g r ≤ 2 * B).card : ℝ) +
        ((Finset.univ.filter fun r : Fin M → Bool ↦ ¬ g r ≤ 2 * B).card : ℝ) = (2 : ℝ) ^ M := by
      exact_mod_cast hcard_tot
    linarith
  have hB0 : 0 ≤ B := by
    have h0 : 0 ≤ ∑ r : Fin M → Bool, g r := Finset.sum_nonneg fun r _ ↦ hg r
    nlinarith
  have hbad_ne : (Finset.univ.filter fun r : Fin M → Bool ↦ ¬ g r ≤ 2 * B).Nonempty := by
    apply Finset.card_pos.mp
    have : (0 : ℝ) < ((Finset.univ.filter fun r : Fin M → Bool ↦ ¬ g r ≤ 2 * B).card : ℝ) := by
      linarith
    exact_mod_cast this
  have hsum_gt : (2 : ℝ) ^ M * B < ∑ r : Fin M → Bool, g r := by
    calc (2 : ℝ) ^ M * B
        = ((2 : ℝ) ^ M / 2) * (2 * B) := by ring
      _ ≤ ((Finset.univ.filter fun r : Fin M → Bool ↦ ¬ g r ≤ 2 * B).card : ℝ) * (2 * B) := by
          gcongr
      _ = ∑ _r ∈ Finset.univ.filter (fun r : Fin M → Bool ↦ ¬ g r ≤ 2 * B), (2 * B) := by simp
      _ < ∑ r ∈ Finset.univ.filter (fun r : Fin M → Bool ↦ ¬ g r ≤ 2 * B), g r :=
          Finset.sum_lt_sum_of_nonempty hbad_ne fun r hr ↦ lt_of_not_ge (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : Fin M → Bool, g r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ ↦ hg r
  linarith

private theorem half_le_toOuterMeasure_of_markov (G : Cslib.Complexity.Graph) (B : ℝ)
    (S : Set (List ℕ))
    (hsum : ∑ r : Fin (mdsRandLen G) → Bool, ((mdsApproxDet G (List.ofFn r)).length : ℝ) ≤
      (2 : ℝ) ^ (mdsRandLen G) * B)
    (hmem : ∀ r : Fin (mdsRandLen G) → Bool,
      ((mdsApproxDet G (List.ofFn r)).length : ℝ) ≤ 2 * B →
      mdsApproxDet G (List.ofFn r) ∈ S) :
    (1 / 2 : ℝ) ≤ ((Cslib.ProbComp.eval (mdsApproxAlg G)).toOuterMeasure S).toReal := by
  classical
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (mdsRandLen G) := by positivity
  have hmarkov := markov_half_bitstring (g := fun r : Fin (mdsRandLen G) → Bool ↦
    ((mdsApproxDet G (List.ofFn r)).length : ℝ)) (fun _ ↦ Nat.cast_nonneg _) hsum
  rw [eval_mdsApproxAlg G, Cslib.BitString.toOuterMeasure_map_uniformList_toReal]
  refine hmarkov.trans (div_le_div_of_nonneg_right ?_ h2pos.le)
  norm_cast
  refine Finset.card_le_card fun r hr ↦ ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem r (Finset.mem_filter.mp hr).2⟩

/-- **Theorem 2.6** (`thm:approx_mds`, full strict probabilistic polynomial-time form,
`main.tex:397-400`):
`mdsApproxAlg` is a strict probabilistic polynomial-time algorithm (`IsPPTOn`) that always outputs
a valid dominating set of `G.induced`, and for any non-decreasing function `f : ℕ → ℕ` with
`\pi_G(m) ≤ m · f(m)` for all `m ≥ 1`, achieves:
1. expected dominating-set size `≤ 30720 · (log(f(|V|) + 3) + 2) · \gamma^*(G)`, and
2. probability at least `1 / 2` (under `ProbComp.eval (mdsApproxAlg G)`) of outputting a valid
   dominating set `D` with
   `|D| ≤ 61440 · (log(f(|V|) + 3) + 2) · \gamma^*(G) ≤
     61440 · (log(f(|V|) + 3) + 2) · \gamma(G)`. -/
theorem thm_approx_mds (G : Cslib.Complexity.Graph) (f : ℕ → ℕ) (hf_mono : Monotone f)
    (hpi : ∀ m : ℕ, 1 ≤ m → neighborhoodComplexity G.induced m ≤ m * f m) :
    let m := Fintype.card {v // v ∈ G.vertices}
    let B := 30720 * (Real.log ((f m : ℝ) + 3) + 2) * fracDomNum G.induced
    (∑ r : Fin (mdsRandLen G) → Bool, ((mdsApproxDet G (List.ofFn r)).length : ℝ)) /
        (2 : ℝ) ^ (mdsRandLen G) ≤ B ∧
      (1 / 2 : ℝ) ≤
        ((Cslib.ProbComp.eval (mdsApproxAlg G)).toOuterMeasure
          {D : List ℕ | D.Nodup ∧ (∀ v ∈ D, v ∈ G.vertices) ∧
            G.induced.IsDominatingSet {v : {v // v ∈ G.vertices} | v.1 ∈ D} ∧
            (D.length : ℝ) ≤ 2 * B ∧
            (D.length : ℝ) ≤
              61440 * (Real.log ((f m : ℝ) + 3) + 2) * (dominationNum G.induced : ℝ)}).toReal := by
  classical
  set m := Fintype.card {v // v ∈ G.vertices}
  set c := f m + 1
  have hc : 1 ≤ c := Nat.succ_le_succ (Nat.zero_le _)
  have htrace : ∀ A : Finset {v // v ∈ G.vertices}, A.Nonempty →
      (closedNeighborhoodTrace G.induced A).card ≤ c * A.card := by
    intro A hA
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hA_le : A.card ≤ m := Finset.card_le_univ A
    calc (closedNeighborhoodTrace G.induced A).card
        ≤ (openNeighborhoodTrace G.induced A).card + A.card :=
          card_closedNeighborhoodTrace_le G.induced A
      _ ≤ neighborhoodComplexity G.induced A.card + A.card :=
          Nat.add_le_add_right
            (card_openNeighborhoodTrace_le_neighborhoodComplexity G.induced le_rfl) _
      _ ≤ A.card * f A.card + A.card := Nat.add_le_add_right (hpi A.card hA_pos) _
      _ ≤ A.card * f m + A.card := Nat.add_le_add_right (Nat.mul_le_mul_left _ (hf_mono hA_le)) _
      _ = c * A.card := by dsimp only [c]; ring
  have hK0_le : (halvingK0 c : ℝ) ≤ 2048 * (Real.log ((f m : ℝ) + 3) + 2) := halvingK0_le_log (f m)
  have hfd0 : 0 ≤ fracDomNum G.induced := by
    rw [fracDomNum_eq_fracDist2IndepNum]; exact fracDist2IndepNum_nonneg G.induced
  set B := 30720 * (Real.log ((f m : ℝ) + 3) + 2) * fracDomNum G.induced
  have hexp_sum : ∑ r : Fin (mdsRandLen G) → Bool, ((mdsApproxDet G (List.ofFn r)).length : ℝ) ≤
      (2 : ℝ) ^ (mdsRandLen G) * B := by
    have h1 := mdsApproxDet_expectation_le_of_closed_trace G hc htrace
    have h2 : 15 * (halvingK0 c : ℝ) * fracDomNum G.induced ≤ B := by
      have hmul : 15 * (halvingK0 c : ℝ) ≤ 30720 * (Real.log ((f m : ℝ) + 3) + 2) := by linarith
      exact mul_le_mul_of_nonneg_right hmul hfd0
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (mdsRandLen G) := by positivity
  refine ⟨(div_le_iff₀ h2pos).mpr (by linarith), ?_⟩
  have hfd_le_dom : fracDomNum G.induced ≤ (dominationNum G.induced : ℝ) :=
    fracDomNum_le_dominationNum G.induced
  have hlog_nn : 0 ≤ Real.log ((f m : ℝ) + 3) + 2 := by
    have : (1 : ℝ) ≤ (f m : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) (f m)]
    linarith [Real.log_nonneg this]
  refine half_le_toOuterMeasure_of_markov G B _ hexp_sum fun r hle ↦ ?_
  refine ⟨mdsApproxDet_nodup G _, mdsApproxDet_subset_vertices G _,
    mdsApproxDet_isDominatingSet G _, hle, ?_⟩
  have h2B_le : 2 * B ≤ 61440 * (Real.log ((f m : ℝ) + 3) + 2) * (dominationNum G.induced : ℝ) := by
    have hcoeff : 0 ≤ 61440 * (Real.log ((f m : ℝ) + 3) + 2) := by linarith
    calc 2 * B = 61440 * (Real.log ((f m : ℝ) + 3) + 2) * fracDomNum G.induced := by
          dsimp only [B]; ring
      _ ≤ 61440 * (Real.log ((f m : ℝ) + 3) + 2) * (dominationNum G.induced : ℝ) :=
          mul_le_mul_of_nonneg_left hfd_le_dom hcoeff
  exact hle.trans h2B_le

/-- **Algorithmic Theorem 2.7** (`thm:mds_gap`, strict PPT form, `main.tex:405-408`):
on any graph `G` with `\mw_2(G.induced) ≤ k`, the strict PPT algorithm `mdsApproxAlg G` outputs
a dominating set of expected size `≤ 107520 · k · \gamma^*(G)` and achieves size
`≤ 215040 · k · \gamma^*(G) ≤ 215040 · k · \gamma(G)` with probability at least `1 / 2`. -/
theorem thm_mds_approx_mergeWidth_two (G : Cslib.Complexity.Graph) {k : ℕ}
    (hk : mergeWidth G.induced 2 ≤ k) :
    let B := 107520 * (k : ℝ) * fracDomNum G.induced
    (∑ r : Fin (mdsRandLen G) → Bool, ((mdsApproxDet G (List.ofFn r)).length : ℝ)) /
        (2 : ℝ) ^ (mdsRandLen G) ≤ B ∧
      (1 / 2 : ℝ) ≤
        ((Cslib.ProbComp.eval (mdsApproxAlg G)).toOuterMeasure
          {D : List ℕ | D.Nodup ∧ (∀ v ∈ D, v ∈ G.vertices) ∧
            G.induced.IsDominatingSet {v : {v // v ∈ G.vertices} | v.1 ∈ D} ∧
            (D.length : ℝ) ≤ 2 * B}).toReal := by
  classical
  set B := 107520 * (k : ℝ) * fracDomNum G.induced
  have hfd0 : 0 ≤ fracDomNum G.induced := by
    rw [fracDomNum_eq_fracDist2IndepNum]; exact fracDist2IndepNum_nonneg G.induced
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (mdsRandLen G) := by positivity
  have hexp_sum : ∑ r : Fin (mdsRandLen G) → Bool, ((mdsApproxDet G (List.ofFn r)).length : ℝ) ≤
      (2 : ℝ) ^ (mdsRandLen G) * B := by
    by_cases hemp : IsEmpty {v // v ∈ G.vertices}
    · have hn0 : G.distinctVertices.length = 0 := by
        by_contra hne
        exact hemp.false (G.vertexEquiv ⟨0, Nat.pos_of_ne_zero hne⟩)
      have hlen0 : ∀ r : Fin (mdsRandLen G) → Bool,
          (mdsApproxDet G (List.ofFn r)).length = 0 := by
        intro r
        have hle := (mdsApproxIdx_spec G (List.ofFn r)).2.1
        simp only [mdsApproxDet_eq, List.length_map]; omega
      simp only [hlen0, Nat.cast_zero, Finset.sum_const_zero]
      dsimp only [B]; positivity
    · have : Nonempty {v // v ∈ G.vertices} := not_isEmpty_iff.mp hemp
      have hk1 : 1 ≤ k := (one_le_mergeWidth G.induced 2).trans hk
      set c := k * 2 ^ (k + 2) + 1
      have hc : 1 ≤ c := Nat.succ_le_succ (Nat.zero_le _)
      have htrace : ∀ A : Finset {v // v ∈ G.vertices}, A.Nonempty →
          (closedNeighborhoodTrace G.induced A).card ≤ c * A.card := by
        intro A hA
        have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hA
        calc (closedNeighborhoodTrace G.induced A).card
            ≤ (openNeighborhoodTrace G.induced A).card + A.card :=
              card_closedNeighborhoodTrace_le G.induced A
          _ ≤ neighborhoodComplexity G.induced A.card + A.card :=
              Nat.add_le_add_right
                (card_openNeighborhoodTrace_le_neighborhoodComplexity G.induced le_rfl) _
          _ ≤ k * 2 ^ (k + 2) * A.card + A.card :=
              Nat.add_le_add_right (neighborhoodComplexity_le_of_mergeWidth_two hA_pos hk) _
          _ = c * A.card := by dsimp only [c]; ring
      have hK0_le : (halvingK0 c : ℝ) ≤ 7168 * (k : ℝ) := by
        exact_mod_cast halvingK0_le_mergeWidth_two hk1
      have h1 := mdsApproxDet_expectation_le_of_closed_trace G hc htrace
      have h2 : 15 * (halvingK0 c : ℝ) * fracDomNum G.induced ≤ B := by
        have hmul : 15 * (halvingK0 c : ℝ) ≤ 107520 * (k : ℝ) := by linarith
        exact mul_le_mul_of_nonneg_right hmul hfd0
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine ⟨(div_le_iff₀ h2pos).mpr (by linarith), ?_⟩
  exact half_le_toOuterMeasure_of_markov G B _ hexp_sum fun r hle ↦
    ⟨mdsApproxDet_nodup G _, mdsApproxDet_subset_vertices G _,
      mdsApproxDet_isDominatingSet G _, hle⟩

end MDSGuarantees

end Papers.arxiv_2606_31369
