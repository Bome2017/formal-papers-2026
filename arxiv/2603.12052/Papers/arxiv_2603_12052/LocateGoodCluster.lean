module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.CheckClean
public import Mathlib.Data.Multiset.Count
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 (Part 1): Algorithm `AtomFinding` and `lem:good-enough`

This file defines the dynamic good-cluster locator Algorithm 4 (`alg:atom-finding`) from Section
4.2 of Lolck, Thorup, and Yan (`arXiv:2603.12052`):
- Parameters `atomAlpha`, `atomBeta`, `atomGoodness` and **Lemma `lem:good-enough`**
  (`reported_cluster_good_enough`);
- Queue copy counts (`initQueueCopies`, `delQueueCopies`), initial multiset queue (`initQueue`),
  and cluster-deletion queue pushes (`deleteClusterPush`), together with `deleteListPush_count_eq`
  proving order-independence and exact equivalence with Algorithm 4's vertex-by-vertex loop;
- Randomized adaptive adversary interface (`LocateAdversary`), execution distribution
  (`locateRunPMF`), and expected work (`locateTotalExpectedWorkOn`, `locateExpectedWorkOn`).
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph

section AtomFindingParams

/-- Parameter `α = (2ε + 2δ) / ((1 - ε)(1 - 2γ))` in Algorithm 4 (`alg:atom-finding`, L618). -/
@[expose] noncomputable def atomAlpha (ε δ γ : ℝ) : ℝ :=
  (2 * ε + 2 * δ) / ((1 - ε) * (1 - 2 * γ))

/-- Parameter `β = (2ε / (1 - ε) + δ) / ((1 + δ)(1 - 2γ))` in Algorithm 4 (L619). -/
@[expose] noncomputable def atomBeta (ε δ γ : ℝ) : ℝ :=
  (2 * ε / (1 - ε) + δ) / ((1 + δ) * (1 - 2 * γ))

/-- Resulting cluster goodness `(4ε + 3δ + 2δ² + εδ) / (1 - 3ε - 2γ(1 - ε)(1 + δ))` from
Lemma `lem:good-enough` (L653) and Theorem 3 (`thm:locating-good-clusters`, L190). -/
@[expose] noncomputable def atomGoodness (ε δ γ : ℝ) : ℝ :=
  (4 * ε + 3 * δ + 2 * δ ^ 2 + ε * δ) / (1 - 3 * ε - 2 * γ * (1 - ε) * (1 + δ))

/-- Explicit rational formula for `atomAlpha`. -/
theorem atomAlpha_eq (ε δ γ : ℝ) :
    atomAlpha ε δ γ = (2 * ε + 2 * δ) / ((1 - ε) * (1 - 2 * γ)) :=
  rfl

/-- Explicit rational formula for `atomBeta`. -/
theorem atomBeta_eq (ε δ γ : ℝ) :
    atomBeta ε δ γ = (2 * ε / (1 - ε) + δ) / ((1 + δ) * (1 - 2 * γ)) :=
  rfl

/-- Explicit rational formula for `atomGoodness`. -/
theorem atomGoodness_eq (ε δ γ : ℝ) :
    atomGoodness ε δ γ =
      (4 * ε + 3 * δ + 2 * δ ^ 2 + ε * δ) / (1 - 3 * ε - 2 * γ * (1 - ε) * (1 + δ)) :=
  rfl

/-- Exact cancellation `atomAlpha ε δ γ * (1 - 2γ) = (2ε + 2δ) / (1 - ε)`. -/
theorem atomAlpha_mul_one_sub_two_gamma {ε δ γ : ℝ} (hγ : γ < 1 / 2) :
    atomAlpha ε δ γ * (1 - 2 * γ) = (2 * ε + 2 * δ) / (1 - ε) := by
  have h1 : 1 - 2 * γ ≠ 0 := by linarith
  unfold atomAlpha
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ h1]

/-- Exact cancellation `atomBeta ε δ γ * (1 - 2γ) = (2ε / (1 - ε) + δ) / (1 + δ)`. -/
theorem atomBeta_mul_one_sub_two_gamma {ε δ γ : ℝ} (hγ : γ < 1 / 2) :
    atomBeta ε δ γ * (1 - 2 * γ) = (2 * ε / (1 - ε) + δ) / (1 + δ) := by
  have h1 : 1 - 2 * γ ≠ 0 := by linarith
  unfold atomBeta
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ h1]

/-- Positivity of `atomAlpha`. -/
theorem atomAlpha_pos {ε δ γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 < δ) (hγ : γ < 1 / 2) :
    0 < atomAlpha ε δ γ := by
  unfold atomAlpha
  exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- Positivity of `atomBeta`. -/
theorem atomBeta_pos {ε δ γ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hδ : 0 < δ) (hγ : γ < 1 / 2) :
    0 < atomBeta ε δ γ := by
  unfold atomBeta
  have h1 : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) (by linarith)
  exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- Upper bound `atomBeta ε δ γ < 1` under the positivity of the `atomGoodness` denominator. -/
theorem atomBeta_lt_one {ε δ γ : ℝ} (hε1 : ε < 1) (hδ : 0 < δ) (hγ : γ < 1 / 2)
    (hden : 0 < 1 - 3 * ε - 2 * γ * (1 - ε) * (1 + δ)) :
    atomBeta ε δ γ < 1 := by
  unfold atomBeta
  have h1mε : 0 < 1 - ε := by linarith
  have h1pδ : 0 < 1 + δ := by linarith
  have h1m2γ : 0 < 1 - 2 * γ := by linarith
  rw [div_lt_one (mul_pos h1pδ h1m2γ)]
  have hmul : (2 * ε / (1 - ε) + δ) * (1 - ε) < (1 + δ) * (1 - 2 * γ) * (1 - ε) := by
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt h1mε)]
    nlinarith
  exact lt_of_mul_lt_mul_right hmul h1mε.le

/-- Exact algebraic identity `(α + β) / (1 - β) = atomGoodness ε δ γ` used in `lem:good-enough`. -/
theorem atomAlpha_add_beta_div {ε δ γ : ℝ} (hε1 : ε < 1) (hδ : 0 < δ) (hγ : γ < 1 / 2)
    (hden : 0 < 1 - 3 * ε - 2 * γ * (1 - ε) * (1 + δ)) :
    (atomAlpha ε δ γ + atomBeta ε δ γ) / (1 - atomBeta ε δ γ) = atomGoodness ε δ γ := by
  have h1mε : 1 - ε ≠ 0 := by linarith
  have h1pδ : 1 + δ ≠ 0 := by linarith
  have h1m2γ : 1 - 2 * γ ≠ 0 := by linarith
  have hden0 : 1 - 3 * ε - 2 * γ * (1 - ε) * (1 + δ) ≠ 0 := ne_of_gt hden
  have h1mβ : 1 - atomBeta ε δ γ ≠ 0 := ne_of_gt (sub_pos.mpr (atomBeta_lt_one hε1 hδ hγ hden))
  unfold atomBeta at h1mβ
  unfold atomAlpha atomBeta atomGoodness
  field_simp [h1mε, h1pδ, h1m2γ, hden0, h1mβ]
  ring

/-- **Lemma `lem:good-enough` (L651)**: Any nonempty cluster `K = Clean[α, β](N_S(v))` reported on
Line 13 of Algorithm 4 (`alg:atom-finding`) is `atomGoodness ε δ γ`-good. -/
theorem reported_cluster_good_enough {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {ε δ γ : ℝ} (hε1 : ε < 1) (hδ : 0 < δ) (hγ : γ < 1 / 2)
    (hden : 0 < 1 - 3 * ε - 2 * γ * (1 - ε) * (1 + δ))
    {v : V} (hne : (cleanOn G S (atomAlpha ε δ γ) (atomBeta ε δ γ)
      (closedNeighborOn G S v)).Nonempty) :
    IsGoodClusterOn G S (atomGoodness ε δ γ)
      (cleanOn G S (atomAlpha ε δ γ) (atomBeta ε δ γ) (closedNeighborOn G S v)) := by
  rw [← atomAlpha_add_beta_div hε1 hδ hγ hden]
  exact cleanOn_isGood (atomBeta_lt_one hε1 hδ hγ hden) hne

end AtomFindingParams

section QueueOperations

variable {V : Type*} [DecidableEq V]

/-- Number of initial copies `⌈2(1 + δ) ln n / ln(d / (1 + δ))⌉` added to `Q` for a vertex of
initial closed degree `d` (Algorithm 4 Line 6, L622), with `1` copy when `d ≤ 1` or `n ≤ 1`. -/
noncomputable def initQueueCopies (n : ℕ) (δ : ℝ) (d : ℕ) : ℕ :=
  if d ≤ 1 then 1
  else max 1 (Nat.ceil (2 * (1 + δ) * Real.log (n : ℝ) / Real.log ((d : ℝ) / (1 + δ))))

/-- Number of copies `⌈2(1 + δ) ln n / (δ d ln(d / (1 + δ)))⌉` added to `Q` for a neighbor `v`
whose post-deletion closed degree is `d` (Algorithm 4 Line 22, L640), with `1` copy when `d ≤ 1`
or `n ≤ 1`. -/
noncomputable def delQueueCopies (n : ℕ) (δ : ℝ) (d : ℕ) : ℕ :=
  if d ≤ 1 then 1
  else max 1 (Nat.ceil (2 * (1 + δ) * Real.log (n : ℝ) /
    (δ * (d : ℝ) * Real.log ((d : ℝ) / (1 + δ)))))

/-- `initQueueCopies n δ 1 = 1`. -/
theorem initQueueCopies_one (n : ℕ) (δ : ℝ) : initQueueCopies n δ 1 = 1 := by
  simp [initQueueCopies]

/-- `delQueueCopies n δ 1 = 1`. -/
theorem delQueueCopies_one (n : ℕ) (δ : ℝ) : delQueueCopies n δ 1 = 1 := by
  simp [delQueueCopies]

/-- Lower bound on `initQueueCopies` for `d ≥ 2`. -/
theorem initQueueCopies_ge {n : ℕ} {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) :
    2 * (1 + δ) * Real.log (n : ℝ) / Real.log ((d : ℝ) / (1 + δ)) ≤
      (initQueueCopies n δ d : ℝ) := by
  unfold initQueueCopies
  have hnot : ¬ d ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

/-- Upper bound on `initQueueCopies` for `d ≥ 2`, `1 ≤ n`, `0 < δ < 1`. -/
theorem initQueueCopies_le {n : ℕ} {δ : ℝ} {d : ℕ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : 2 ≤ d) :
    (initQueueCopies n δ d : ℝ) ≤
      2 * (1 + δ) * Real.log (n : ℝ) / Real.log ((d : ℝ) / (1 + δ)) + 1 := by
  unfold initQueueCopies
  have hnot : ¬ d ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  have hd_gt : (1 : ℝ) < (d : ℝ) / (1 + δ) := by
    rw [one_lt_div (by linarith)]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlog_d : 0 < Real.log ((d : ℝ) / (1 + δ)) := Real.log_pos hd_gt
  have hlog_n : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hnn : 0 ≤ 2 * (1 + δ) * Real.log (n : ℝ) / Real.log ((d : ℝ) / (1 + δ)) := by positivity
  rw [Nat.cast_max, Nat.cast_one, max_le_iff]
  exact ⟨by linarith, (Nat.ceil_lt_add_one hnn).le⟩

/-- Lower bound on `delQueueCopies` for `d ≥ 2`. -/
theorem delQueueCopies_ge {n : ℕ} {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) :
    2 * (1 + δ) * Real.log (n : ℝ) / (δ * (d : ℝ) * Real.log ((d : ℝ) / (1 + δ))) ≤
      (delQueueCopies n δ d : ℝ) := by
  unfold delQueueCopies
  have hnot : ¬ d ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

/-- Upper bound on `delQueueCopies` for `d ≥ 2`, `1 ≤ n`, `0 < δ < 1`. -/
theorem delQueueCopies_le {n : ℕ} {δ : ℝ} {d : ℕ} (hn : 1 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hd : 2 ≤ d) :
    (delQueueCopies n δ d : ℝ) ≤
      2 * (1 + δ) * Real.log (n : ℝ) / (δ * (d : ℝ) * Real.log ((d : ℝ) / (1 + δ))) + 1 := by
  unfold delQueueCopies
  have hnot : ¬ d ≤ 1 := by omega
  simp only [hnot, ↓reduceIte]
  have hd_gt : (1 : ℝ) < (d : ℝ) / (1 + δ) := by
    rw [one_lt_div (by linarith)]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlog_d : 0 < Real.log ((d : ℝ) / (1 + δ)) := Real.log_pos hd_gt
  have hlog_n : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hnn : 0 ≤ 2 * (1 + δ) * Real.log (n : ℝ) /
      (δ * (d : ℝ) * Real.log ((d : ℝ) / (1 + δ))) := by positivity
  rw [Nat.cast_max, Nat.cast_one, max_le_iff]
  exact ⟨by linarith, (Nat.ceil_lt_add_one hnn).le⟩

/-- Initial multiset queue `Q₀` constructed in Lines 5–7 of Algorithm 4 (L621–623). -/
noncomputable def initQueue (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (δ : ℝ) : Multiset V :=
  Finset.univ.sum fun v ↦
    Multiset.replicate (initQueueCopies (Fintype.card V) δ (closedDegreeOn G Finset.univ v)) v

/-- Multiplicity of `v` in `initQueue G δ`. -/
theorem initQueue_count (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (δ : ℝ) (v : V) :
    Multiset.count v (initQueue G δ) =
      initQueueCopies (Fintype.card V) δ (closedDegreeOn G Finset.univ v) := by
  unfold initQueue
  rw [Multiset.count_sum']
  rw [Finset.sum_eq_single v]
  · simp
  · intro u _ huv
    simp [Multiset.count_replicate, huv]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- Copies pushed to `Q` when a single vertex `u` is deleted from `S` (Algorithm 4 Lines 20–23). -/
noncomputable def deleteOnePush (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (δ : ℝ) (S : Finset V) (u : V) : Multiset V :=
  ((closedNeighborOn G S u).erase u).sum fun v ↦
    Multiset.replicate (delQueueCopies n δ (closedDegreeOn G (S.erase u) v)) v

/-- Copies pushed to `Q` when deleting a list `l` of vertices one by one from `S`. -/
noncomputable def deleteListPush (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (δ : ℝ) : Finset V → List V → Multiset V
  | _, [] => 0
  | S, u :: us => deleteOnePush G n δ S u + deleteListPush G n δ (S.erase u) us

/-- Order-independent closed form for all copies of surviving vertices `v ∈ S \ C` pushed to `Q`
when removing cluster `C ⊆ S` (Algorithm 4 Lines 19–25). -/
noncomputable def deleteClusterPush (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (δ : ℝ) (S C : Finset V) : Multiset V :=
  (S \ C).sum fun v ↦
    Multiset.replicate
      (∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v),
        delQueueCopies n δ i) v

/-- Multiplicity of `v` in `deleteClusterPush G n δ S C`. -/
theorem deleteClusterPush_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (δ : ℝ) (S C : Finset V) (v : V) :
    Multiset.count v (deleteClusterPush G n δ S C) =
      if v ∈ S \ C then
        ∑ i ∈ Finset.Ico (closedDegreeOn G (S \ C) v) (closedDegreeOn G S v),
          delQueueCopies n δ i
      else 0 := by
  unfold deleteClusterPush
  rw [Multiset.count_sum']
  by_cases hv : v ∈ S \ C
  · simp only [hv, ↓reduceIte]
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv
      simp [Multiset.count_replicate, huv]
    · intro h; exact absurd hv h
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
    simp [Multiset.count_replicate, huv]

/-- Removing the empty cluster pushes zero copies to `Q`. -/
theorem deleteClusterPush_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (δ : ℝ) (S : Finset V) :
    deleteClusterPush G n δ S ∅ = 0 := by
  ext v
  rw [deleteClusterPush_count]
  simp

/-- Equivalence between vertex-by-vertex deletions (`deleteListPush`, Algorithm 4 Lines 19–25) in
any order `l` of `C ⊆ S` and the closed-form `deleteClusterPush` on every surviving vertex
`v ∈ S \ C`. -/
theorem deleteListPush_count_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (δ : ℝ) :
    ∀ (l : List V) (S : Finset V), l.Nodup → (∀ u ∈ l, u ∈ S) →
      ∀ v ∈ S \ l.toFinset,
        Multiset.count v (deleteListPush G n δ S l) =
          Multiset.count v (deleteClusterPush G n δ S l.toFinset)
  | [], S, _, _, v, hv => by
    simp only [List.toFinset_nil, deleteListPush, deleteClusterPush_empty, Multiset.count_zero]
  | u :: us, S, hnd, hmem, v, hv => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hu_not_us, hnd_us⟩ := hnd
    have huS : u ∈ S := hmem u (List.mem_cons_self ..)
    have hmem_us : ∀ w ∈ us, w ∈ S.erase u := fun w hw ↦
      Finset.mem_erase.mpr ⟨fun hwu ↦ hu_not_us (hwu ▸ hw), hmem w (List.mem_cons_of_mem _ hw)⟩
    have hv_sdiff : v ∈ S ∧ v ≠ u ∧ v ∉ us := by
      rw [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hv
      tauto
    have hv' : v ∈ S.erase u \ us.toFinset := by
      rw [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset]
      exact ⟨⟨hv_sdiff.2.1, hv_sdiff.1⟩, hv_sdiff.2.2⟩
    have hsdiff_eq : S.erase u \ us.toFinset = S \ (u :: us).toFinset := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
      tauto
    have hih := deleteListPush_count_eq G n δ us (S.erase u) hnd_us hmem_us v hv'
    rw [deleteListPush, Multiset.count_add, hih, deleteClusterPush_count, deleteClusterPush_count]
    simp only [hsdiff_eq, hv, ↓reduceIte]
    have hcnt_one : Multiset.count v (deleteOnePush G n δ S u) =
        if u ∈ closedNeighborOn G S v then
          delQueueCopies n δ (closedDegreeOn G (S.erase u) v)
        else 0 := by
      unfold deleteOnePush
      rw [Multiset.count_sum']
      have hmem_erase : v ∈ (closedNeighborOn G S u).erase u ↔ u ∈ closedNeighborOn G S v := by
        rw [Finset.mem_erase, mem_closedNeighborOn_comm huS hv_sdiff.1]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hv_sdiff.2.1, h⟩⟩
      by_cases hN : u ∈ closedNeighborOn G S v
      · simp only [hN, ↓reduceIte]
        rw [Finset.sum_eq_single v]
        · simp
        · intro w _ hwv; simp [Multiset.count_replicate, hwv]
        · intro h; exact absurd (hmem_erase.mpr hN) h
      · simp only [hN, ↓reduceIte]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hwv : w ≠ v := fun h ↦ hN (hmem_erase.mp (h ▸ hw))
        simp [Multiset.count_replicate, hwv]
    rw [hcnt_one, closedDegreeOn_erase_eq]
    by_cases hN : u ∈ closedNeighborOn G S v
    · simp only [hN, ↓reduceIte]
      have hle1 : closedDegreeOn G (S \ (u :: us).toFinset) v ≤ closedDegreeOn G (S.erase u) v :=
        closedDegreeOn_mono (by rw [← hsdiff_eq]; exact sdiff_subset)
      have hdeg_pos : 1 ≤ closedDegreeOn G S v := closedDegreeOn_pos hv_sdiff.1
      have hdeg_er : closedDegreeOn G (S.erase u) v = closedDegreeOn G S v - 1 := by
        rw [closedDegreeOn_erase_eq]; simp [hN]
      have hle2 : closedDegreeOn G (S \ (u :: us).toFinset) v ≤ closedDegreeOn G S v - 1 :=
        hdeg_er ▸ hle1
      have htop : closedDegreeOn G S v = (closedDegreeOn G S v - 1) + 1 := by omega
      conv_rhs => rw [htop]
      rw [Finset.sum_Ico_succ_top hle2, add_comm]
    · simp only [hN, ↓reduceIte, Nat.sub_zero, zero_add]

end QueueOperations

section ExecutionModel

/-- Randomized adaptive adversary interacting with Algorithm 4 (`alg:atom-finding`):
- `onReport`: given reported nonempty good cluster `K ⊆ S`, samples a removed cluster `C` with
  `K ⊆ C ⊆ S`;
- `onEmptyQueue`: when `Q` is empty on nonempty `S`, samples a nonempty removed cluster `C ⊆ S`;
- `onIdle`: on steps where no cluster is reported, optionally removes a cluster `C ⊆ S` (may be
  `∅`, as in Algorithm 1). -/
structure LocateAdversary (V : Type*) [DecidableEq V] where
  /-- Cluster removed when a nonempty good cluster `K ⊆ S` is reported. -/
  onReport : (S : Finset V) → (Q : Multiset V) → (K : Finset V) →
    K.Nonempty → K ⊆ S → PMF (Finset V)
  /-- Support invariant for `onReport`: `K ⊆ C ⊆ S`. -/
  onReport_valid : ∀ S Q K hKne hKS C,
    C ∈ (onReport S Q K hKne hKS).support → K ⊆ C ∧ C ⊆ S
  /-- Cluster removed when `Q` is empty on nonempty `S`. -/
  onEmptyQueue : (S : Finset V) → S.Nonempty → PMF (Finset V)
  /-- Support invariant for `onEmptyQueue`: `C.Nonempty ∧ C ⊆ S`. -/
  onEmptyQueue_valid : ∀ S hS C,
    C ∈ (onEmptyQueue S hS).support → C.Nonempty ∧ C ⊆ S
  /-- Optional cluster removed on idle queue steps. -/
  onIdle : (S : Finset V) → (Q : Multiset V) → PMF (Finset V)
  /-- Support invariant for `onIdle`: `C ⊆ S`. -/
  onIdle_valid : ∀ S Q C, C ∈ (onIdle S Q).support → C ⊆ S

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deterministic choice of an element `v ∈ Q` to pop when `Q ≠ 0`. -/
noncomputable def popVertex (Q : Multiset V) (hQ : Q ≠ 0) : V :=
  Classical.choose (Multiset.exists_mem_of_ne_zero hQ)

omit [Fintype V] [DecidableEq V] in
/-- `popVertex Q hQ` belongs to `Q`. -/
theorem popVertex_mem (Q : Multiset V) (hQ : Q ≠ 0) : popVertex Q hQ ∈ Q :=
  Classical.choose_spec (Multiset.exists_mem_of_ne_zero hQ)

omit [Fintype V] in
/-- Erasing `popVertex Q hQ` strictly decreases `Q.card`. -/
theorem card_erase_popVertex (Q : Multiset V) (hQ : Q ≠ 0) :
    (Q.erase (popVertex Q hQ)).card < Q.card := by
  have hmem := popVertex_mem Q hQ
  rw [Multiset.card_erase_of_mem hmem]
  exact Nat.pred_lt (ne_of_gt (Multiset.card_pos.mpr hQ))

/-- Predicate expressing that active set `S` currently contains an `ε²`-good-on-average cluster. -/
@[expose] def HasAvgGoodClusterOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε : ℝ) : Prop :=
  ∃ C : Finset V, C ⊆ S ∧ C.Nonempty ∧ IsAvgGoodClusterOn G S (ε ^ 2) C

/-- Joint distribution of `(clustering, missedGood)` produced by running Algorithm 4
(`alg:atom-finding`) from active set `S` and multiset queue `Q` against adversary `Adv`.
Here `missedGood = true` iff the algorithm ever reaches an empty queue (`Q = 0`) while an
`ε²`-good-on-average cluster exists in the current active set. -/
noncomputable def locateRunPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) (S : Finset V) (Q : Multiset V) :
    PMF (Finpartition S × Bool) :=
  if hS : S.Nonempty then
    let α := atomAlpha ε δ γ
    let β := atomBeta ε δ γ
    let n := Fintype.card V
    if hQ : Q ≠ 0 then
      let v := popVertex Q hQ
      let Q₁ := Q.erase v
      let idleStep : PMF (Finpartition S × Bool) :=
        (Adv.onIdle S Q₁).bind fun C ↦
          if hCne : C.Nonempty then
            if hCS : C ⊆ S then
              (locateRunPMF G Adv ε δ γ (S \ C) (Q₁ + deleteClusterPush G n δ S C)).map
                fun r ↦ (extendCluster r.1 hCne hCS, r.2)
            else PMF.pure (⊤, false)
          else
            locateRunPMF G Adv ε δ γ S Q₁
      if hv : v ∈ S then
        (checkPMF G S α β γ v hv).bind fun b ↦
          if b then
            let K := cleanOn G S α β (closedNeighborOn G S v)
            if hKne : K.Nonempty then
              have hKS : K ⊆ S := (cleanOn_subset G S α β _).trans closedNeighborOn_subset
              (Adv.onReport S Q₁ K hKne hKS).bind fun C ↦
                if hC : C.Nonempty ∧ C ⊆ S then
                  (locateRunPMF G Adv ε δ γ (S \ C) (Q₁ + deleteClusterPush G n δ S C)).map
                    fun r ↦ (extendCluster r.1 hC.1 hC.2, r.2)
                else PMF.pure (⊤, false)
            else idleStep
          else idleStep
      else idleStep
    else
      let missedNow : Bool := @decide (HasAvgGoodClusterOn G S ε) (Classical.propDecidable _)
      (Adv.onEmptyQueue S hS).bind fun C ↦
        if hC : C.Nonempty ∧ C ⊆ S then
          (locateRunPMF G Adv ε δ γ (S \ C) (deleteClusterPush G n δ S C)).map
            fun r ↦ (extendCluster r.1 hC.1 hC.2, missedNow || r.2)
        else PMF.pure (⊤, missedNow)
  else
    PMF.pure ((Finpartition.empty (Finset V)).copy
      (Finset.not_nonempty_iff_eq_empty.mp hS).symm, false)
termination_by (#S, Q.card)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset hCS hCne))
    | exact Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset hC.2 hC.1))
    | exact Prod.Lex.right _ (card_erase_popVertex Q hQ)

/-- Marginal distribution of `locateRunPMF` over the final clustering `Finpartition S`. -/
noncomputable def locateClusteringPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) (S : Finset V) (Q : Multiset V) :
    PMF (Finpartition S) :=
  (locateRunPMF G Adv ε δ γ S Q).map Prod.fst

/-- Probability that `locateRunPMF` ever misses an `ε²`-good-on-average cluster starting from
`(S, Q)`. -/
noncomputable def locateMissProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) (S : Finset V) (Q : Multiset V) : ℝ :=
  ∑ r : Finpartition S × Bool,
    (locateRunPMF G Adv ε δ γ S Q r).toReal * (if r.2 then 1 else 0)

/-- Expected clustering cost of `locateRunPMF` starting from `(S, Q)`. -/
noncomputable def locateExpectedCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) (S : Finset V) (Q : Multiset V) : ℝ :=
  ∑ r : Finpartition S × Bool,
    (locateRunPMF G Adv ε δ γ S Q r).toReal * (clusteringCostOn G S r.1 : ℝ)

/-- `locateExpectedCost` equals the expected clustering cost under `locateClusteringPMF`. -/
theorem locateExpectedCost_eq_clustering (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) (S : Finset V) (Q : Multiset V) :
    locateExpectedCost G Adv ε δ γ S Q =
      ∑ P : Finpartition S,
        (locateClusteringPMF G Adv ε δ γ S Q P).toReal * (clusteringCostOn G S P : ℝ) := by
  unfold locateExpectedCost locateClusteringPMF
  rw [Cslib.Probability.PMF.sum_map_mul]

/-- `locateMissProb` lies in `[0, 1]`. -/
theorem locateMissProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) (S : Finset V) (Q : Multiset V) :
    0 ≤ locateMissProb G Adv ε δ γ S Q :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

/-- `locateMissProb` is at most `1`. -/
theorem locateMissProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) (S : Finset V) (Q : Multiset V) :
    locateMissProb G Adv ε δ γ S Q ≤ 1 := by
  unfold locateMissProb
  have htot : ∑ r : Finpartition S × Bool, (locateRunPMF G Adv ε δ γ S Q r).toReal = 1 := by
    have htsum := (locateRunPMF G Adv ε δ γ S Q).tsum_coe
    rw [tsum_fintype] at htsum
    rw [← ENNReal.toReal_sum (fun r _ ↦ PMF.apply_ne_top _ r), htsum, ENNReal.toReal_one]
  calc
    ∑ r : Finpartition S × Bool,
        (locateRunPMF G Adv ε δ γ S Q r).toReal * (if r.2 then 1 else 0)
        ≤ ∑ r : Finpartition S × Bool, (locateRunPMF G Adv ε δ γ S Q r).toReal :=
          Finset.sum_le_sum fun r _ ↦ by
            split_ifs
            · simp
            · simp [ENNReal.toReal_nonneg]
    _ = 1 := htot

/-- Expected total work of Algorithm 4 (`alg:atom-finding`) from state `(S, Q)`, counting:
- `1` per queue pop or empty-queue check,
- `checkWork G S α β γ v` for each `Check` call,
- `d_S(v)^2` for each `Clean` call,
- plus optional adversary step work `stepWork S C` for each removed nonempty cluster `C`. -/
noncomputable def locateTotalExpectedWorkOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (stepWork : Finset V → Finset V → ℕ)
    (ε δ γ : ℝ) (S : Finset V) (Q : Multiset V) : ℝ :=
  if hS : S.Nonempty then
    let α := atomAlpha ε δ γ
    let β := atomBeta ε δ γ
    let n := Fintype.card V
    if hQ : Q ≠ 0 then
      let v := popVertex Q hQ
      let Q₁ := Q.erase v
      let idleWork : ℝ :=
        ∑ C : Finset V, ((Adv.onIdle S Q₁) C).toReal *
          if _hCne : C.Nonempty then
            if _hCS : C ⊆ S then
              (stepWork S C : ℝ) +
                locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                  (Q₁ + deleteClusterPush G n δ S C)
            else 0
          else
            locateTotalExpectedWorkOn G Adv stepWork ε δ γ S Q₁
      if hv : v ∈ S then
        1 + (checkWork G S α β γ v : ℝ) +
          ((checkPMF G S α β γ v hv true).toReal *
            ((closedDegreeOn G S v : ℝ) ^ 2 +
              let K := cleanOn G S α β (closedNeighborOn G S v)
              if hKne : K.Nonempty then
                have hKS : K ⊆ S := (cleanOn_subset G S α β _).trans closedNeighborOn_subset
                ∑ C : Finset V, ((Adv.onReport S Q₁ K hKne hKS) C).toReal *
                  if _hC : C.Nonempty ∧ C ⊆ S then
                    (stepWork S C : ℝ) +
                      locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                        (Q₁ + deleteClusterPush G n δ S C)
                  else 0
              else idleWork)) +
          (checkPMF G S α β γ v hv false).toReal * idleWork
      else
        1 + idleWork
    else
      1 + ∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
        if _hC : C.Nonempty ∧ C ⊆ S then
          (stepWork S C : ℝ) +
            locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
              (deleteClusterPush G n δ S C)
        else 0
  else 0
termination_by (#S, Q.card)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset _hCS _hCne))
    | exact Prod.Lex.left _ _ (Finset.card_lt_card (Finset.sdiff_ssubset _hC.2 _hC.1))
    | exact Prod.Lex.right _ (card_erase_popVertex Q hQ)

/-- Expected internal work of Algorithm 4 (`alg:atom-finding`) alone (`stepWork = 0`), counting
queue pops, `Check`, `Clean`, and empty-queue checks. -/
noncomputable abbrev locateExpectedWorkOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) (S : Finset V) (Q : Multiset V) : ℝ :=
  locateTotalExpectedWorkOn G Adv (fun _ _ ↦ 0) ε δ γ S Q

private theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum := p.tsum_coe
  rw [tsum_fintype] at htsum
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a), htsum, ENNReal.toReal_one]

private theorem pmf_zero_mul_eq {α : Type*} {p : PMF α} {a : α} (h : a ∉ p.support) (x y : ℝ) :
    (p a).toReal * x = (p a).toReal * y := by
  have h0 : p a = 0 := by simpa [PMF.mem_support_iff] using h
  simp [h0]

/-- Step equation for `locateMissProb` when `S = ∅`. -/
theorem locateMissProb_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) {S : Finset V} (hS : ¬ S.Nonempty) (Q : Multiset V) :
    locateMissProb G Adv ε δ γ S Q = 0 := by
  unfold locateMissProb
  rw [locateRunPMF]
  simp only [hS, ↓reduceDIte]
  rw [Finset.sum_eq_zero]
  intro r _
  by_cases hr : r = ((Finpartition.empty (Finset V)).copy
      (Finset.not_nonempty_iff_eq_empty.mp hS).symm, false)
  · subst hr; simp
  · simp [PMF.pure_apply, hr]

/-- Step equation for `locateMissProb` when `S.Nonempty` and `Q = 0` with no `ε²`-good-on-average
cluster in `S`. -/
theorem locateMissProb_queue_empty_of_not_hasGood (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) {S : Finset V} (hS : S.Nonempty)
    (hno : ¬ HasAvgGoodClusterOn G S ε) :
    locateMissProb G Adv ε δ γ S 0 =
      ∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
        locateMissProb G Adv ε δ γ (S \ C) (deleteClusterPush G (Fintype.card V) δ S C) := by
  classical
  unfold locateMissProb
  rw [locateRunPMF]
  simp only [hS, ↓reduceDIte, ne_eq, not_true_eq_false]
  rw [Cslib.Probability.PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hsupp : C ∈ (Adv.onEmptyQueue S hS).support
  · have hC := Adv.onEmptyQueue_valid S hS C hsupp
    simp only [hC.1, hC.2, and_self, ↓reduceDIte]
    rw [Cslib.Probability.PMF.sum_map_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [hno]
  · have h0 : (Adv.onEmptyQueue S hS) C = 0 := by simpa [PMF.mem_support_iff] using hsupp
    simp [h0]

/-- Step equation for `locateMissProb` when `S.Nonempty` and `Q = 0` with an `ε²`-good-on-average
cluster in `S`: `locateMissProb = 1`. -/
theorem locateMissProb_queue_empty_of_hasGood (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) {S : Finset V} (hS : S.Nonempty)
    (hyes : HasAvgGoodClusterOn G S ε) :
    locateMissProb G Adv ε δ γ S 0 = 1 := by
  classical
  unfold locateMissProb
  rw [locateRunPMF]
  simp only [hS, ↓reduceDIte, ne_eq, not_true_eq_false]
  rw [Cslib.Probability.PMF.sum_bind_mul]
  have hterm : ∀ C : Finset V,
      ((Adv.onEmptyQueue S hS) C).toReal *
        ∑ r : Finpartition S × Bool,
          ((if hC : C.Nonempty ∧ C ⊆ S then
              (locateRunPMF G Adv ε δ γ (S \ C)
                (deleteClusterPush G (Fintype.card V) δ S C)).map
                fun r ↦ (extendCluster r.1 hC.1 hC.2, decide (HasAvgGoodClusterOn G S ε) || r.2)
            else PMF.pure (⊤, decide (HasAvgGoodClusterOn G S ε))) r).toReal *
          (if r.2 then 1 else 0) =
      ((Adv.onEmptyQueue S hS) C).toReal := by
    intro C
    by_cases hsupp : C ∈ (Adv.onEmptyQueue S hS).support
    · have hC := Adv.onEmptyQueue_valid S hS C hsupp
      simp only [hC.1, hC.2, and_self, ↓reduceDIte]
      rw [Cslib.Probability.PMF.sum_map_mul]
      simp [hyes, pmf_sum_toReal_eq_one]
    · have h0 : (Adv.onEmptyQueue S hS) C = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [h0]
  simp_rw [hterm]
  exact pmf_sum_toReal_eq_one _

/-- Step equation for `locateMissProb` when `S.Nonempty` and `Q ≠ 0`. -/
theorem locateMissProb_queue_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) {S : Finset V} (hS : S.Nonempty)
    {Q : Multiset V} (hQ : Q ≠ 0) :
    let α := atomAlpha ε δ γ
    let β := atomBeta ε δ γ
    let v := popVertex Q hQ
    let Q₁ := Q.erase v
    let idleMiss : ℝ :=
      ∑ C : Finset V, ((Adv.onIdle S Q₁) C).toReal *
        if C.Nonempty then
          locateMissProb G Adv ε δ γ (S \ C) (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
        else
          locateMissProb G Adv ε δ γ S Q₁
    locateMissProb G Adv ε δ γ S Q =
      if hv : v ∈ S then
        (checkPMF G S α β γ v hv true).toReal *
          (let K := cleanOn G S α β (closedNeighborOn G S v)
           if hKne : K.Nonempty then
             have hKS : K ⊆ S := (cleanOn_subset G S α β _).trans closedNeighborOn_subset
             ∑ C : Finset V, ((Adv.onReport S Q₁ K hKne hKS) C).toReal *
               locateMissProb G Adv ε δ γ (S \ C)
                 (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
           else idleMiss) +
        (checkPMF G S α β γ v hv false).toReal * idleMiss
      else idleMiss := by
  classical
  intro α β v Q₁ idleMiss
  have hidle_eq :
      ∑ r : Finpartition S × Bool,
        (((Adv.onIdle S Q₁).bind fun C ↦
            if hCne : C.Nonempty then
              if hCS : C ⊆ S then
                (locateRunPMF G Adv ε δ γ (S \ C)
                  (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)).map
                  fun r ↦ (extendCluster r.1 hCne hCS, r.2)
              else PMF.pure (⊤, false)
            else locateRunPMF G Adv ε δ γ S Q₁) r).toReal *
        (if r.2 then 1 else 0) = idleMiss := by
    rw [Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hsupp : C ∈ (Adv.onIdle S Q₁).support
    · have hCS := Adv.onIdle_valid S Q₁ C hsupp
      by_cases hCne : C.Nonempty
      · simp only [hCne, hCS, ↓reduceDIte, ↓reduceIte]
        rw [Cslib.Probability.PMF.sum_map_mul]; rfl
      · simp only [hCne, ↓reduceDIte, ↓reduceIte]; rfl
    · have h0 : (Adv.onIdle S Q₁) C = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [h0]
  unfold locateMissProb
  rw [locateRunPMF]
  simp only [hS, ↓reduceDIte]
  rw [dite_eq_left_of_eq_true (eq_true hQ)]
  by_cases hv : v ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hv)]
    rw [Cslib.Probability.PMF.sum_bind_mul, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    congr 1
    · congr 1
      by_cases hKne : (cleanOn G S α β (closedNeighborOn G S v)).Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true hKne), dite_eq_left_of_eq_true (eq_true hKne)]
        have hKS : cleanOn G S α β (closedNeighborOn G S v) ⊆ S :=
          (cleanOn_subset G S α β _).trans closedNeighborOn_subset
        rw [Cslib.Probability.PMF.sum_bind_mul]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        by_cases hsupp : C ∈ (Adv.onReport S Q₁ _ hKne hKS).support
        · have hC := Adv.onReport_valid S Q₁ _ hKne hKS C hsupp
          have hCne : C.Nonempty := hKne.mono hC.1
          simp only [hCne, hC.2, and_self, ↓reduceDIte]
          rw [Cslib.Probability.PMF.sum_map_mul]
        · exact pmf_zero_mul_eq hsupp _ _
      · rw [dite_eq_right_of_eq_false (eq_false hKne), dite_eq_right_of_eq_false (eq_false hKne)]
        exact hidle_eq
    · rw [hidle_eq]
  · rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv)]
    exact hidle_eq

/-- Step equation for `locateExpectedCost` when `S = ∅`. -/
theorem locateExpectedCost_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) {S : Finset V} (hS : ¬ S.Nonempty) (Q : Multiset V) :
    locateExpectedCost G Adv ε δ γ S Q = 0 := by
  have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
  subst hSe
  unfold locateExpectedCost
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [clusteringCostOn_empty]; simp

/-- Step equation for `locateExpectedCost` when `S.Nonempty` and `Q = 0`. -/
theorem locateExpectedCost_queue_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) {S : Finset V} (hS : S.Nonempty) :
    locateExpectedCost G Adv ε δ γ S 0 =
      ∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
        ((stepAlgCostOn G S C : ℝ) +
          locateExpectedCost G Adv ε δ γ (S \ C) (deleteClusterPush G (Fintype.card V) δ S C)) := by
  classical
  unfold locateExpectedCost
  rw [locateRunPMF]
  simp only [hS, ↓reduceDIte, ne_eq, not_true_eq_false]
  rw [Cslib.Probability.PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hsupp : C ∈ (Adv.onEmptyQueue S hS).support
  · have hC := Adv.onEmptyQueue_valid S hS C hsupp
    simp only [hC.1, hC.2, and_self, ↓reduceDIte]
    rw [Cslib.Probability.PMF.sum_map_mul]
    congr 1
    simp_rw [clusteringCostOn_extendCluster G _ hC.1 hC.2, Nat.cast_add, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
  · have h0 : (Adv.onEmptyQueue S hS) C = 0 := by simpa [PMF.mem_support_iff] using hsupp
    simp [h0]

/-- Step equation for `locateExpectedCost` when `S.Nonempty` and `Q ≠ 0`. -/
theorem locateExpectedCost_queue_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (ε δ γ : ℝ) {S : Finset V} (hS : S.Nonempty)
    {Q : Multiset V} (hQ : Q ≠ 0) :
    let α := atomAlpha ε δ γ
    let β := atomBeta ε δ γ
    let v := popVertex Q hQ
    let Q₁ := Q.erase v
    let idleCost : ℝ :=
      ∑ C : Finset V, ((Adv.onIdle S Q₁) C).toReal *
        if C.Nonempty then
          (stepAlgCostOn G S C : ℝ) +
            locateExpectedCost G Adv ε δ γ (S \ C)
              (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
        else
          locateExpectedCost G Adv ε δ γ S Q₁
    locateExpectedCost G Adv ε δ γ S Q =
      if hv : v ∈ S then
        (checkPMF G S α β γ v hv true).toReal *
          (let K := cleanOn G S α β (closedNeighborOn G S v)
           if hKne : K.Nonempty then
             have hKS : K ⊆ S := (cleanOn_subset G S α β _).trans closedNeighborOn_subset
             ∑ C : Finset V, ((Adv.onReport S Q₁ K hKne hKS) C).toReal *
               ((stepAlgCostOn G S C : ℝ) +
                 locateExpectedCost G Adv ε δ γ (S \ C)
                   (Q₁ + deleteClusterPush G (Fintype.card V) δ S C))
           else idleCost) +
        (checkPMF G S α β γ v hv false).toReal * idleCost
      else idleCost := by
  classical
  intro α β v Q₁ idleCost
  have hidle_eq :
      ∑ r : Finpartition S × Bool,
        (((Adv.onIdle S Q₁).bind fun C ↦
            if hCne : C.Nonempty then
              if hCS : C ⊆ S then
                (locateRunPMF G Adv ε δ γ (S \ C)
                  (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)).map
                  fun r ↦ (extendCluster r.1 hCne hCS, r.2)
              else PMF.pure (⊤, false)
            else locateRunPMF G Adv ε δ γ S Q₁) r).toReal *
        (clusteringCostOn G S r.1 : ℝ) = idleCost := by
    rw [Cslib.Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hsupp : C ∈ (Adv.onIdle S Q₁).support
    · have hCS := Adv.onIdle_valid S Q₁ C hsupp
      by_cases hCne : C.Nonempty
      · simp only [hCne, hCS, ↓reduceDIte, ↓reduceIte]
        rw [Cslib.Probability.PMF.sum_map_mul]
        congr 1
        simp_rw [clusteringCostOn_extendCluster G _ hCne hCS, Nat.cast_add, mul_add,
          Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
        rfl
      · simp only [hCne, ↓reduceDIte, ↓reduceIte]; rfl
    · have h0 : (Adv.onIdle S Q₁) C = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [h0]
  unfold locateExpectedCost
  rw [locateRunPMF]
  simp only [hS, ↓reduceDIte]
  rw [dite_eq_left_of_eq_true (eq_true hQ)]
  by_cases hv : v ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hv)]
    rw [Cslib.Probability.PMF.sum_bind_mul, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    congr 1
    · congr 1
      by_cases hKne : (cleanOn G S α β (closedNeighborOn G S v)).Nonempty
      · rw [dite_eq_left_of_eq_true (eq_true hKne), dite_eq_left_of_eq_true (eq_true hKne)]
        have hKS : cleanOn G S α β (closedNeighborOn G S v) ⊆ S :=
          (cleanOn_subset G S α β _).trans closedNeighborOn_subset
        rw [Cslib.Probability.PMF.sum_bind_mul]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        by_cases hsupp : C ∈ (Adv.onReport S Q₁ _ hKne hKS).support
        · have hC := Adv.onReport_valid S Q₁ _ hKne hKS C hsupp
          have hCne : C.Nonempty := hKne.mono hC.1
          simp only [hCne, hC.2, and_self, ↓reduceDIte]
          rw [Cslib.Probability.PMF.sum_map_mul]
          congr 1
          simp_rw [clusteringCostOn_extendCluster G _ hCne hC.2, Nat.cast_add, mul_add,
            Finset.sum_add_distrib, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
          rfl
        · exact pmf_zero_mul_eq hsupp _ _
      · rw [dite_eq_right_of_eq_false (eq_false hKne), dite_eq_right_of_eq_false (eq_false hKne)]
        exact hidle_eq
    · rw [hidle_eq]
  · rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv)]
    exact hidle_eq

/-- Step equation for `locateTotalExpectedWorkOn` when `S = ∅`. -/
theorem locateTotalExpectedWorkOn_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (stepWork : Finset V → Finset V → ℕ)
    (ε δ γ : ℝ) {S : Finset V} (hS : ¬ S.Nonempty) (Q : Multiset V) :
    locateTotalExpectedWorkOn G Adv stepWork ε δ γ S Q = 0 := by
  rw [locateTotalExpectedWorkOn]; simp [hS]

/-- Step equation for `locateTotalExpectedWorkOn` when `S.Nonempty` and `Q = 0`. -/
theorem locateTotalExpectedWorkOn_queue_empty (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (stepWork : Finset V → Finset V → ℕ)
    (ε δ γ : ℝ) {S : Finset V} (hS : S.Nonempty) :
    locateTotalExpectedWorkOn G Adv stepWork ε δ γ S 0 =
      1 + ∑ C : Finset V, ((Adv.onEmptyQueue S hS) C).toReal *
        ((stepWork S C : ℝ) +
          locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
            (deleteClusterPush G (Fintype.card V) δ S C)) := by
  rw [locateTotalExpectedWorkOn]
  simp only [hS, ↓reduceDIte, ne_eq, not_true_eq_false]
  congr 1
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  by_cases hsupp : C ∈ (Adv.onEmptyQueue S hS).support
  · have hC := Adv.onEmptyQueue_valid S hS C hsupp
    simp only [hC.1, hC.2, and_self, ↓reduceDIte]
  · have h0 : (Adv.onEmptyQueue S hS) C = 0 := by simpa [PMF.mem_support_iff] using hsupp
    simp [h0]

/-- Step equation for `locateTotalExpectedWorkOn` when `S.Nonempty` and `Q ≠ 0`. -/
theorem locateTotalExpectedWorkOn_queue_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (Adv : LocateAdversary V) (stepWork : Finset V → Finset V → ℕ)
    (ε δ γ : ℝ) {S : Finset V} (hS : S.Nonempty) {Q : Multiset V} (hQ : Q ≠ 0) :
    let α := atomAlpha ε δ γ
    let β := atomBeta ε δ γ
    let v := popVertex Q hQ
    let Q₁ := Q.erase v
    let idleWork : ℝ :=
      ∑ C : Finset V, ((Adv.onIdle S Q₁) C).toReal *
        if C.Nonempty then
          (stepWork S C : ℝ) +
            locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
              (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
        else
          locateTotalExpectedWorkOn G Adv stepWork ε δ γ S Q₁
    locateTotalExpectedWorkOn G Adv stepWork ε δ γ S Q =
      if hv : v ∈ S then
        1 + (checkWork G S α β γ v : ℝ) +
          ((checkPMF G S α β γ v hv true).toReal *
            ((closedDegreeOn G S v : ℝ) ^ 2 +
              let K := cleanOn G S α β (closedNeighborOn G S v)
              if hKne : K.Nonempty then
                have hKS : K ⊆ S := (cleanOn_subset G S α β _).trans closedNeighborOn_subset
                ∑ C : Finset V, ((Adv.onReport S Q₁ K hKne hKS) C).toReal *
                  ((stepWork S C : ℝ) +
                    locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                      (Q₁ + deleteClusterPush G (Fintype.card V) δ S C))
              else idleWork)) +
          (checkPMF G S α β γ v hv false).toReal * idleWork
      else 1 + idleWork := by
  intro α β v Q₁ idleWork
  have hidle_eq :
      ∑ C : Finset V, ((Adv.onIdle S Q₁) C).toReal *
        (if hCne : C.Nonempty then
          if hCS : C ⊆ S then
            (stepWork S C : ℝ) +
              locateTotalExpectedWorkOn G Adv stepWork ε δ γ (S \ C)
                (Q₁ + deleteClusterPush G (Fintype.card V) δ S C)
          else 0
        else locateTotalExpectedWorkOn G Adv stepWork ε δ γ S Q₁) = idleWork := by
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hsupp : C ∈ (Adv.onIdle S Q₁).support
    · have hCS := Adv.onIdle_valid S Q₁ C hsupp
      by_cases hCne : C.Nonempty
      · simp only [hCne, hCS, ↓reduceDIte, ↓reduceIte]
      · simp only [hCne, ↓reduceDIte, ↓reduceIte]
    · have h0 : (Adv.onIdle S Q₁) C = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [h0]
  rw [locateTotalExpectedWorkOn]
  simp only [hS, ↓reduceDIte]
  rw [dite_eq_left_of_eq_true (eq_true hQ)]
  by_cases hv : v ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hv), hidle_eq]
    congr 2; congr 2; congr 1
    funext hKne
    have hKS : cleanOn G S α β (closedNeighborOn G S v) ⊆ S :=
      (cleanOn_subset G S α β _).trans closedNeighborOn_subset
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hsupp : C ∈ (Adv.onReport S Q₁ _ hKne hKS).support
    · have hC := Adv.onReport_valid S Q₁ _ hKne hKS C hsupp
      have hCne : C.Nonempty := hKne.mono hC.1
      simp only [hCne, hC.2, and_self, ↓reduceDIte]; rfl
    · exact pmf_zero_mul_eq hsupp _ _
  · rw [dite_eq_right_of_eq_false (eq_false hv), dite_eq_right_of_eq_false (eq_false hv), hidle_eq]

end ExecutionModel

end Papers.arxiv_2603_12052

end
