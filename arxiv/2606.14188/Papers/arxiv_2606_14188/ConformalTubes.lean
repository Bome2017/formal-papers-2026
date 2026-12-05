module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chen Li, Jeffrey Fang, Sasanka
   Polisetti, Yuexi Song, Glen Chou, "Robustness without Wrinkles: Parallel Simulation and
   Robust MPC for Certified Deformable Manipulation", arXiv:2606.14188 (v1),
   https://arxiv.org/abs/2606.14188v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2606_14188.Simulator
public import TauCeti.Probability.Exchangeability.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Calibrated Reachability Guarantees via Conformal Prediction

Formalization of Section 3.4 (`method.tex`, Theorem `thm:perceived_to_true_tubes`, lines 225–281)
and Appendix A (`appendix.tex`, Theorem `thm:perceived_to_true_tubes_app`, lines 13–54) of
`arXiv:2606.14188v1`:

1. **Minkowski sum, Pontryagin difference, and scaled Euclidean balls**: `minkowskiAdd`,
   `pontryaginSub`, `minkowskiAdd_subset_of_subset_pontryaginSub`, and
   `scaledUnitBall_eq_image_unitEuclideanBall`.
2. **Split conformal calibration and trajectory union bound**: `cpResidualScore`,
   `cpQuantileIndex`, `orderStat`, `cpQuantile`, `cpPredictionSet`, `cpSurrogateStep`,
   finite-sample split-conformal coverage `split_conformal_coverage_of_exchangeableAt` under
   `TauCeti.Probability.ExchangeableAt`, and finite-horizon union bound
   `prob_forall_ge_one_sub_mul`.
3. **Theorem 1 (`perceived_to_true_tubes`) and tightened safety
   (`true_state_safe_of_tightened_perceived_tube`)**: inflation of perceived-state tubes
   `\bar{\mathcal{T}}_k^q` by `\rho \mathcal{B}^{n_q}` to certify true-state containment
   `q_k \in \bar{\mathcal{T}}_k^q \oplus \rho \mathcal{B}^{n_q}` and true-state safety
   `q_k \in \mathcal{Q}_{\mathrm{safe}}` with probability at least `1 - \delta`, together with the
   concrete witness `exists_conformal_tube_witness`.
-/

namespace Papers.arxiv_2606_14188

@[expose] public section

open MeasureTheory BigOperators

section SetOperations

/-- Minkowski set sum `A ⊕ B := { a + b | a ∈ A, b ∈ B }`. -/
def minkowskiAdd {E : Type*} [Add E] (A B : Set E) : Set E :=
  { z | ∃ a ∈ A, ∃ b ∈ B, z = a + b }

/-- Pontryagin (erosion) set difference `A ⊖ B := { z | ∀ b ∈ B, z + b ∈ A }`. -/
def pontryaginSub {E : Type*} [Add E] (A B : Set E) : Set E :=
  { z | ∀ b ∈ B, z + b ∈ A }

/-- Membership characterization for `minkowskiAdd`. -/
@[simp, grind =] lemma mem_minkowskiAdd_iff {E : Type*} [Add E] {A B : Set E} {z : E} :
    z ∈ minkowskiAdd A B ↔ ∃ a ∈ A, ∃ b ∈ B, z = a + b := Iff.rfl

/-- Membership characterization for `pontryaginSub`. -/
@[simp, grind =] lemma mem_pontryaginSub_iff {E : Type*} [Add E] {A B : Set E} {z : E} :
    z ∈ pontryaginSub A B ↔ ∀ b ∈ B, z + b ∈ A := Iff.rfl

/-- If `A ⊆ C ⊖ B`, then `A ⊕ B ⊆ C`. -/
theorem minkowskiAdd_subset_of_subset_pontryaginSub {E : Type*} [Add E]
    {A B C : Set E} (h : A ⊆ pontryaginSub C B) :
    minkowskiAdd A B ⊆ C := by
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact h ha b hb

/-- The closed Euclidean ball `Metric.closedBall 0 ρ` coincides with the scaled unit ball
`ρ • \mathcal{B}^{n_q}` for every `ρ ≥ 0`. -/
theorem scaledUnitBall_eq_image_unitEuclideanBall {nq : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin nq)) ρ =
      (fun w ↦ ρ • w) '' unitEuclideanBall nq := by
  ext x
  simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_image, unitEuclideanBall_def,
    Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_cases h0 : ρ = 0
    · subst h0
      have hx0 : x = 0 := norm_le_zero_iff.mp hx
      exact ⟨0, by simp, by simp [hx0]⟩
    · refine ⟨ρ⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ)]
        calc ρ⁻¹ * ‖x‖ ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hρ)
          _ = 1 := inv_mul_cancel₀ h0
      · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
  · rintro ⟨w, hw, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hρ]
    calc ρ * ‖w‖ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hw hρ
      _ = ρ := mul_one ρ

end SetOperations

section ConformalCalibration

/-- One-step perceived-state nonconformity score `s_i := ‖q̄⁺ - f(q̄, u)‖₂`
(`method.tex` line 231). -/
noncomputable def cpResidualScore {nq nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (qBar : EuclideanSpace ℝ (Fin nq)) (u : EuclideanSpace ℝ (Fin nu))
    (qBarPlus : EuclideanSpace ℝ (Fin nq)) : ℝ :=
  ‖qBarPlus - f qBar u‖

/-- Definitional equality for `cpResidualScore`. -/
lemma cpResidualScore_def {nq nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (qBar : EuclideanSpace ℝ (Fin nq)) (u : EuclideanSpace ℝ (Fin nu))
    (qBarPlus : EuclideanSpace ℝ (Fin nq)) :
    cpResidualScore f qBar u qBarPlus = ‖qBarPlus - f qBar u‖ := rfl

/-- Conformal quantile order index `⌈(n + 1)(1 - δ̄)⌉₊` (`method.tex` line 233). -/
noncomputable def cpQuantileIndex (n : ℕ) (δBar : ℝ) : ℕ :=
  ⌈(n + 1 : ℝ) * (1 - δBar)⌉₊

/-- Sorted ascending list of scores `s_{(1)} ≤ ⋯ ≤ s_{(m)}`. -/
noncomputable def sortedScores {m : ℕ} (scores : Fin m → ℝ) : List ℝ :=
  ((List.finRange m).map scores).mergeSort (fun a b ↦ decide (a ≤ b))

/-- `k`-th order statistic `s_{(k)}` (`1 ≤ k ≤ m`, 1-indexed). -/
noncomputable def orderStat {m : ℕ} (scores : Fin m → ℝ) (k : ℕ) : ℝ :=
  (sortedScores scores).getD (k - 1) 0

/-- Empirical conformal quantile `q := s_{(⌈(n+1)(1 - δ̄)⌉)}` with `q = ⊤` (`+∞`) if the index
exceeds `n` (`method.tex` lines 233–234). -/
noncomputable def cpQuantile {n : ℕ} (scores : Fin n → ℝ) (δBar : ℝ) : WithTop ℝ :=
  let idx := cpQuantileIndex n δBar
  if idx ≤ n then (orderStat scores idx : ℝ) else ⊤

/-- Conformal prediction set `\mathcal{C}(q̄, u) := { q̄⁺ | ‖q̄⁺ - f(q̄, u)‖₂ ≤ r_CP }`
(`method.tex` lines 235–241). -/
def cpPredictionSet {nq nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (rCP : ℝ) (qBar : EuclideanSpace ℝ (Fin nq)) (u : EuclideanSpace ℝ (Fin nu)) :
    Set (EuclideanSpace ℝ (Fin nq)) :=
  { qBarPlus | cpResidualScore f qBar u qBarPlus ≤ rCP }

/-- Calibrated perceived-state surrogate transition `q̄_{k+1} = f(q̄_k, u_k) + r_CP • w_k`
(`method.tex` line 243). -/
noncomputable def cpSurrogateStep {nq nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    (rCP : ℝ) (qBar : EuclideanSpace ℝ (Fin nq)) (u : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nq)) : EuclideanSpace ℝ (Fin nq) :=
  f qBar u + rCP • w

/-- Every surrogate transition driven by `w ∈ \mathcal{B}^{n_q}` (`r_CP ≥ 0`) lies in the
conformal prediction set `\mathcal{C}(q̄, u)`. -/
theorem cpSurrogateStep_mem_cpPredictionSet {nq nu : ℕ}
    (f : EuclideanSpace ℝ (Fin nq) → EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nq))
    {rCP : ℝ} (hr : 0 ≤ rCP)
    (qBar : EuclideanSpace ℝ (Fin nq)) (u : EuclideanSpace ℝ (Fin nu))
    {w : EuclideanSpace ℝ (Fin nq)} (hw : w ∈ unitEuclideanBall nq) :
    cpSurrogateStep f rCP qBar u w ∈ cpPredictionSet f rCP qBar u := by
  simp only [cpPredictionSet, Set.mem_ofPred_eq, cpResidualScore_def, cpSurrogateStep,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
  calc rCP * ‖w‖ ≤ rCP * 1 := mul_le_mul_of_nonneg_left hw hr
    _ = rCP := mul_one rCP

private lemma sortedScores_length {m : ℕ} (scores : Fin m → ℝ) :
    (sortedScores scores).length = m := by
  simp [sortedScores]

private lemma sortedScores_perm {m : ℕ} (scores : Fin m → ℝ) :
    (sortedScores scores).Perm ((List.finRange m).map scores) :=
  List.mergeSort_perm _ _

private lemma sortedScores_pairwise {m : ℕ} (scores : Fin m → ℝ) :
    (sortedScores scores).Pairwise (· ≤ ·) := by
  have hp := List.pairwise_mergeSort
    (le := fun a b : ℝ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b ↦ by
      rw [Bool.or_eq_true]
      rcases le_total a b with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h))
    ((List.finRange m).map scores)
  exact hp.imp fun h ↦ of_decide_eq_true h

private lemma getD_eq_getElem_of_lt {L : List ℝ} {i : ℕ} (hi : i < L.length) :
    L.getD i 0 = L[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma le_getD_iff_filter_lt_length {L : List ℝ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ L.length) (x : ℝ) :
    x ≤ L.getD (k - 1) 0 ↔ (L.filter (fun z ↦ decide (z < x))).length < k := by
  have hk_lt : k - 1 < L.length := by omega
  rw [getD_eq_getElem_of_lt hk_lt]
  induction L generalizing k with
  | nil => simp at hkl; omega
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hsort with ⟨ha_le, htl_sort⟩
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        simp only [Nat.add_sub_cancel, List.getElem_cons_zero, List.filter_cons,
          decide_eq_true_eq]
        by_cases hax : a < x
        · simp [hax, not_le.mpr hax]
        · have hxa : x ≤ a := not_lt.mp hax
          have htl_nil : tl.filter (fun z ↦ decide (z < x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            simp only [decide_eq_true_eq, not_lt]
            exact le_trans hxa (ha_le z hz)
          simp [hax, hxa, htl_nil]
      | succ k'' =>
        simp only [Nat.add_sub_cancel, List.getElem_cons_succ, List.filter_cons,
          decide_eq_true_eq]
        have hk1' : 1 ≤ k'' + 1 := by omega
        have hkl' : k'' + 1 ≤ tl.length := by simp at hkl; omega
        by_cases hax : a < x
        · simp only [hax, ↓reduceIte, List.length_cons]
          have hih := ih htl_sort hk1' hkl' (by omega)
          simp only [Nat.add_sub_cancel] at hih
          constructor
          · intro hx; have := hih.mp hx; omega
          · intro hlt; exact hih.mpr (by omega)
        · have hxa : x ≤ a := not_lt.mp hax
          have htl_nil : tl.filter (fun z ↦ decide (z < x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            simp only [decide_eq_true_eq, not_lt]
            exact le_trans hxa (ha_le z hz)
          have hle_elem : x ≤ tl[k''] :=
            le_trans hxa (ha_le tl[k''] (List.getElem_mem _))
          simp [hax, hle_elem, htl_nil]

private lemma card_le_orderStat_ge {m : ℕ} (y : Fin m → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    k ≤ (Finset.univ.filter fun j : Fin m ↦ y j ≤ orderStat y k).card := by
  have hlen : (sortedScores y).length = m := sortedScores_length y
  have hperm := sortedScores_perm y
  have hcard : (Finset.univ.filter fun j : Fin m ↦ y j ≤ orderStat y k).card =
      ((sortedScores y).filter (fun z ↦ decide (z ≤ orderStat y k))).length := by
    have h1 : (Finset.univ.filter fun j : Fin m ↦ y j ≤ orderStat y k).card =
        ((List.finRange m).filter (fun j : Fin m ↦ decide (y j ≤ orderStat y k))).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
      congr 1; ext j; simp
    have h2 : ((List.finRange m).filter (fun j : Fin m ↦ decide (y j ≤ orderStat y k))).length =
        (((List.finRange m).map y).filter (fun z ↦ decide (z ≤ orderStat y k))).length := by
      rw [List.filter_map, List.length_map]; rfl
    rw [h1, h2]
    exact hperm.symm.filter _ |>.length_eq
  rw [hcard]
  have htake_sub : ((sortedScores y).take k).Sublist (sortedScores y) := List.take_sublist k _
  have htake_all : ∀ z ∈ (sortedScores y).take k, decide (z ≤ orderStat y k) = true := by
    intro z hz
    suffices hle : z ≤ orderStat y k from decide_eq_true hle
    simp only [orderStat]
    rw [getD_eq_getElem_of_lt (by omega)]
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hz
    rw [List.getElem_take]
    simp only [List.length_take, lt_min_iff] at hidx_lt
    by_cases heq : idx = k - 1
    · subst heq; exact le_rfl
    · have hlt_idx : idx < k - 1 := by omega
      exact List.Pairwise.rel_get_of_lt (sortedScores_pairwise y)
        (a := ⟨idx, by omega⟩) (b := ⟨k - 1, by omega⟩) hlt_idx
  have htake_self : ((sortedScores y).take k).filter (fun z ↦ decide (z ≤ orderStat y k)) =
      (sortedScores y).take k :=
    List.filter_eq_self.mpr htake_all
  have hsub_filter : ((sortedScores y).take k).Sublist
      ((sortedScores y).filter (fun z ↦ decide (z ≤ orderStat y k))) := by
    rw [← htake_self]
    exact htake_sub.filter _
  calc k = ((sortedScores y).take k).length := by simp [List.length_take]; omega
    _ ≤ ((sortedScores y).filter (fun z ↦ decide (z ≤ orderStat y k))).length :=
        hsub_filter.length_le

private lemma le_orderStat_iff_card_lt {m : ℕ} (y : Fin m → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (x : ℝ) :
    x ≤ orderStat y k ↔ (Finset.univ.filter fun r : Fin m ↦ y r < x).card < k := by
  rw [orderStat, le_getD_iff_filter_lt_length (sortedScores_pairwise y) hk1
    (by rw [sortedScores_length]; exact hkm),
    (sortedScores_perm y).filter _ |>.length_eq, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  suffices h : (List.filter ((fun z ↦ decide (z < x)) ∘ y) (List.finRange m)).toFinset =
      Finset.univ.filter fun r : Fin m ↦ y r < x by rw [h]
  ext r; simp

private lemma last_le_orderStat_init_iff {n : ℕ} (y : Fin (n + 1) → ℝ)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    y (Fin.last n) ≤ orderStat (fun i : Fin n ↦ y (Fin.castSucc i)) k ↔
      y (Fin.last n) ≤ orderStat y k := by
  rw [le_orderStat_iff_card_lt _ hk1 hkn, le_orderStat_iff_card_lt _ hk1 (by omega)]
  suffices h : (Finset.univ.filter fun i : Fin n ↦ y (Fin.castSucc i) < y (Fin.last n)).card =
      (Finset.univ.filter fun j : Fin (n + 1) ↦ y j < y (Fin.last n)).card by rw [h]
  refine Finset.card_bij (fun i _ ↦ Fin.castSucc i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h; exact Fin.castSucc_inj.mp h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    revert hj
    refine Fin.lastCases ?_ ?_ j
    · intro hj; exact False.elim (lt_irrefl _ hj)
    · intro i hi; exact ⟨i, by simp [hi], rfl⟩

/-- Finite-sample split-conformal coverage guarantee under finite exchangeability
`TauCeti.Probability.ExchangeableAt P S (n + 1)` (`method.tex` lines 232–243). -/
theorem split_conformal_coverage_of_exchangeableAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℝ} {n : ℕ}
    (hexch : TauCeti.Probability.ExchangeableAt P S (n + 1))
    (hmeas : ∀ j : Fin (n + 1), Measurable (S j.val))
    {δBar : ℝ} (hδ0 : 0 ≤ δBar) (hδ : δBar < 1) :
    1 - δBar ≤
      P.real { ω | (S n ω : WithTop ℝ) ≤ cpQuantile (fun i : Fin n ↦ S i.val ω) δBar } := by
  set k := cpQuantileIndex n δBar
  have hk_pos : 0 < k := by
    dsimp only [k, cpQuantileIndex]
    rw [Nat.ceil_pos]
    exact mul_pos (by positivity) (sub_pos.mpr hδ)
  by_cases hkn : k ≤ n
  · have hev_eq :
        { ω | (S n ω : WithTop ℝ) ≤ cpQuantile (fun i : Fin n ↦ S i.val ω) δBar } =
        { ω | S (Fin.last n).val ω ≤ orderStat (fun j : Fin (n + 1) ↦ S j.val ω) k } := by
      ext ω
      simp only [Set.mem_ofPred_eq, cpQuantile, k, hkn, ↓reduceIte, WithTop.coe_le_coe,
        Fin.val_last]
      exact last_le_orderStat_init_iff (fun j : Fin (n + 1) ↦ S j.val ω) hk_pos (by omega)
    rw [hev_eq]
    let Aset : Set (Fin (n + 1) → ℝ) :=
      { y | (∑ r : Fin (n + 1), if y r < y (Fin.last n) then (1 : ℕ) else 0) < k }
    have hA_char : ∀ y : Fin (n + 1) → ℝ,
        y ∈ Aset ↔ y (Fin.last n) ≤ orderStat y k := by
      intro y
      simp only [Aset, Set.mem_ofPred_eq, Finset.sum_boole, Nat.cast_id]
      exact (le_orderStat_iff_card_lt y hk_pos (by omega) (y (Fin.last n))).symm
    have hA_meas : MeasurableSet Aset := by
      refine measurableSet_lt ?_ measurable_const
      refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
      exact Measurable.ite
        (measurableSet_lt (measurable_pi_apply r) (measurable_pi_apply (Fin.last n)))
        measurable_const measurable_const
    let E : Fin (n + 1) → Set Ω :=
      fun j ↦ { ω | S j.val ω ≤ orderStat (fun r : Fin (n + 1) ↦ S r.val ω) k }
    have hE_meas : ∀ j : Fin (n + 1), MeasurableSet (E j) := by
      intro j
      have hEj : E j = (fun ω (r : Fin (n + 1)) ↦ S r.val ω) ⁻¹'
          { y | (∑ r : Fin (n + 1), if y r < y j then (1 : ℕ) else 0) < k } := by
        ext ω
        simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Finset.sum_boole, Nat.cast_id]
        exact le_orderStat_iff_card_lt (fun r : Fin (n + 1) ↦ S r.val ω) hk_pos (by omega)
          (S j.val ω)
      rw [hEj]
      refine (Measurable.of_eval fun r ↦ hmeas r) ?_
      refine measurableSet_lt ?_ measurable_const
      refine Finset.measurable_sum Finset.univ fun r _ ↦ ?_
      exact Measurable.ite
        (measurableSet_lt (measurable_pi_apply r) (measurable_pi_apply j))
        measurable_const measurable_const
    have hswap : ∀ j : Fin (n + 1), P.real (E j) = P.real (E (Fin.last n)) := by
      intro j
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j (Fin.last n)
      have hpre_last : E (Fin.last n) =
          (fun ω (r : Fin (n + 1)) ↦ S r.val ω) ⁻¹' Aset := by
        ext ω
        simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, hA_char]
      have hpre_j : E j =
          (fun ω (r : Fin (n + 1)) ↦ S (σ r).val ω) ⁻¹' Aset := by
        ext ω
        simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Aset, σ, Equiv.swap_apply_right,
          Finset.sum_boole, Nat.cast_id]
        rw [le_orderStat_iff_card_lt _ hk_pos (by omega) (S j.val ω)]
        suffices h : (Finset.univ.filter fun r : Fin (n + 1) ↦ S r.val ω < S j.val ω).card =
            (Finset.univ.filter fun r : Fin (n + 1) ↦
              S ((Equiv.swap j (Fin.last n)) r).val ω < S j.val ω).card by
          rw [h]
        refine Finset.card_bij (fun r _ ↦ (Equiv.swap j (Fin.last n)) r) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.swap_apply_self] at hr ⊢
          exact hr
        · intro r₁ _ r₂ _ h; exact (Equiv.swap j (Fin.last n)).injective h
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨(Equiv.swap j (Fin.last n)) r, by simp [hr], by simp⟩
      have hlaw := hexch.permute σ
      have hmap_eq : P.real ((fun ω (r : Fin (n + 1)) ↦ S (σ r).val ω) ⁻¹' Aset) =
          P.real ((fun ω (r : Fin (n + 1)) ↦ S r.val ω) ⁻¹' Aset) := by
        simp only [Measure.real]
        rw [← Measure.map_apply (Measurable.of_eval fun r ↦ hmeas (σ r)) hA_meas,
          ← Measure.map_apply (Measurable.of_eval fun r ↦ hmeas r) hA_meas,
          ← TauCeti.Probability.blockLaw_def P S (fun r : Fin (n + 1) ↦ (σ r).val),
          ← TauCeti.Probability.blockLaw_def P S Fin.val,
          ← TauCeti.Probability.prefixLaw_def P S (n + 1), hlaw]
      rw [hpre_j, hpre_last, hmap_eq]
    have hsum_ge : (k : ℝ) ≤ ∑ j : Fin (n + 1), P.real (E j) := by
      have henn : (k : ENNReal) ≤ ∑ j : Fin (n + 1), P (E j) := by
        have hind_eq : ∀ j : Fin (n + 1),
            P (E j) = ∫⁻ ω, Set.indicator (E j) (fun _ ↦ (1 : ENNReal)) ω ∂P := by
          intro j
          rw [lintegral_indicator_const (hE_meas j) (1 : ENNReal), one_mul]
        simp_rw [hind_eq]
        rw [← MeasureTheory.lintegral_finsetSum' Finset.univ (fun j _ ↦
          (Measurable.indicator measurable_const (hE_meas j)).aemeasurable)]
        calc (k : ENNReal)
            = ∫⁻ _ω : Ω, (k : ENNReal) ∂P := by simp
          _ ≤ ∫⁻ ω, (∑ j : Fin (n + 1), Set.indicator (E j) (fun _ ↦ (1 : ENNReal)) ω) ∂P := by
              refine lintegral_mono fun ω ↦ ?_
              have hcard_le := card_le_orderStat_ge
                (fun r : Fin (n + 1) ↦ S r.val ω) hk_pos (by omega)
              have hsum_ind :
                  (∑ j : Fin (n + 1), Set.indicator (E j) (fun _ ↦ (1 : ENNReal)) ω) =
                  ((Finset.univ.filter fun j : Fin (n + 1) ↦
                    S j.val ω ≤ orderStat (fun r : Fin (n + 1) ↦ S r.val ω) k).card : ENNReal) := by
                simp only [E, Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole]
              rw [hsum_ind]
              exact Nat.cast_le.mpr hcard_le
      have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P _) henn
      rw [ENNReal.toReal_natCast, ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P _)] at hreal
      exact hreal
    have hsum_val : (∑ j : Fin (n + 1), P.real (E j)) =
        ((n + 1 : ℕ) : ℝ) * P.real (E (Fin.last n)) := by
      simp [hswap]
    have hceil : (n + 1 : ℝ) * (1 - δBar) ≤ (k : ℝ) := Nat.le_ceil _
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hmul_le : ((n + 1 : ℕ) : ℝ) * (1 - δBar) ≤
        ((n + 1 : ℕ) : ℝ) * P.real (E (Fin.last n)) := by
      push_cast at hceil hsum_val ⊢
      linarith
    exact le_of_mul_le_mul_left hmul_le hn1_pos
  · have htop :
        { ω | (S n ω : WithTop ℝ) ≤ cpQuantile (fun i : Fin n ↦ S i.val ω) δBar } = Set.univ := by
      ext ω
      simp [cpQuantile, show ¬cpQuantileIndex n δBar ≤ n from hkn]
    rw [htop, probReal_univ]
    linarith

/-- Finite-horizon union bound: if `T` measurable events each hold with probability at least
`1 - δBar`, their joint intersection holds with probability at least `1 - T * δBar`
(`δBar = δ / T`). -/
theorem prob_forall_ge_one_sub_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} {E : Fin T → Set Ω} (hE : ∀ k : Fin T, MeasurableSet (E k))
    {δBar : ℝ} (hcov : ∀ k : Fin T, 1 - δBar ≤ P.real (E k)) :
    1 - (T : ℝ) * δBar ≤ P.real { ω | ∀ k : Fin T, ω ∈ E k } := by
  have hunion :
      (⋃ k : Fin T, (E k)ᶜ) = { ω | ∀ k : Fin T, ω ∈ E k }ᶜ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact not_forall.symm
  have hcomp_le : P.real { ω | ∀ k : Fin T, ω ∈ E k }ᶜ ≤ (T : ℝ) * δBar := by
    rw [← hunion]
    calc P.real (⋃ k : Fin T, (E k)ᶜ)
        ≤ ∑ k : Fin T, P.real (E k)ᶜ := by
          simp only [Measure.real]
          rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P _)]
          exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top P _)
            (measure_iUnion_fintype_le P _)
      _ ≤ ∑ _k : Fin T, δBar := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hadd := probReal_add_probReal_compl (hE k) (μ := P)
          linarith [hcov k]
      _ = (T : ℝ) * δBar := by simp
  have hall_meas : MeasurableSet { ω | ∀ k : Fin T, ω ∈ E k } := by
    have heq : { ω | ∀ k : Fin T, ω ∈ E k } = ⋂ k : Fin T, E k := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter hE
  have htot := probReal_add_probReal_compl hall_meas (μ := P)
  linarith

end ConformalCalibration

section MainTheorem

/-- True-state reachable tube `\mathcal{T}_k^q := \bar{\mathcal{T}}_k^q \oplus \rho B^{n_q}`
(`method.tex` lines 270–272). -/
noncomputable def trueStateTube {nq : ℕ} (Tbar : Set (EuclideanSpace ℝ (Fin nq))) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin nq)) :=
  minkowskiAdd Tbar (Metric.closedBall 0 ρ)

/-- **Theorem 1 (`thm:perceived_to_true_tubes`, True-state containment from CP tubes)**:
If `y_{k+1} = q_k + e_k` with `‖e_k‖₂ ≤ ρ`, `q̄_k := y_{k+1}`, and perceived-state and control
tubes `(\bar{\mathcal{T}}_k^q, \mathcal{T}_k^u)` contain `(q̄_k, u_k)` for all `k = 0, …, N`
with probability at least `1 - δ`, then the true state and control trajectories satisfy
`q_k ∈ \bar{\mathcal{T}}_k^q \oplus \rho \mathbb{B}^{n_q}` and `u_k ∈ \mathcal{T}_k^u` for all
`k = 0, …, N` with probability at least `1 - δ`. -/
theorem perceived_to_true_tubes {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    {N nq nu : ℕ} {ρ δ : ℝ}
    (q y e : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin nq))
    (u : Fin (N + 1) → Ω → EuclideanSpace ℝ (Fin nu))
    (hy : ∀ k ω, y k ω = q k ω + e k ω)
    (he : ∀ k ω, ‖e k ω‖ ≤ ρ)
    (Tbar : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin nq)))
    (Tu : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin nu)))
    (hperceived : 1 - δ ≤ P.real { ω | ∀ k : Fin (N + 1), y k ω ∈ Tbar k ∧ u k ω ∈ Tu k }) :
    1 - δ ≤ P.real { ω | ∀ k : Fin (N + 1),
      q k ω ∈ trueStateTube (Tbar k) ρ ∧ u k ω ∈ Tu k } := by
  refine le_trans hperceived
    (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω k ↦ ?_))
  obtain ⟨hyk, huk⟩ := hω k
  refine ⟨⟨y k ω, hyk, -e k ω, ?_, ?_⟩, huk⟩
  · simp only [Metric.mem_closedBall, dist_zero_right, norm_neg]
    exact he k ω
  · rw [hy k ω, add_neg_cancel_right]

/-- Tightened perceived-state safety condition (`method.tex` lines 273–277): if
`\bar{\mathcal{T}}_k^q ⊆ \mathcal{Q}_{\mathrm{safe}} \ominus \rho \mathcal{B}^{n_q}`, then every
true state in `\mathcal{T}_k^q = \bar{\mathcal{T}}_k^q \oplus \rho \mathcal{B}^{n_q}` lies in
`\mathcal{Q}_{\mathrm{safe}}`. -/
theorem true_state_safe_of_tightened_perceived_tube {nq : ℕ} {ρ : ℝ}
    {Tbar Qsafe : Set (EuclideanSpace ℝ (Fin nq))}
    (htight : Tbar ⊆ pontryaginSub Qsafe (Metric.closedBall 0 ρ))
    {q_true : EuclideanSpace ℝ (Fin nq)} (hq : q_true ∈ trueStateTube Tbar ρ) :
    q_true ∈ Qsafe :=
  minkowskiAdd_subset_of_subset_pontryaginSub htight hq

/-- Non-degenerate finite-probability witness instantiating `perceived_to_true_tubes` and
`true_state_safe_of_tightened_perceived_tube` for `N = 1, nq = 2, nu = 1, ρ = 1 / 10, δ = 1 / 2`. -/
theorem exists_conformal_tube_witness :
    ∃ (q y e : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (u : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1))
      (Tbar : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (Tu : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)))
      (Qsafe : Set (EuclideanSpace ℝ (Fin 2))),
      let P : Measure (Fin 2) := (1 / 2 : ENNReal) • Measure.dirac 0 +
        (1 / 2 : ENNReal) • Measure.dirac 1
      IsProbabilityMeasure P ∧
      q 0 0 ≠ 0 ∧ e 0 0 ≠ 0 ∧
      (∀ k ω, y k ω = q k ω + e k ω) ∧
      (∀ k ω, ‖e k ω‖ ≤ (1 / 10 : ℝ)) ∧
      (1 - (1 / 2 : ℝ) ≤ P.real { ω | ∀ k : Fin 2, y k ω ∈ Tbar k ∧ u k ω ∈ Tu k }) ∧
      (1 - (1 / 2 : ℝ) ≤ P.real { ω | ∀ k : Fin 2,
        q k ω ∈ trueStateTube (Tbar k) (1 / 10) ∧ u k ω ∈ Tu k }) ∧
      (∀ k, Tbar k ⊆ pontryaginSub Qsafe (Metric.closedBall 0 (1 / 10))) ∧
      q 0 0 ∈ Qsafe := by
  let q : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ ω ↦ if ω = 0 then !₂[1 / 5, 0] else !₂[0, 1 / 5]
  let e : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ ↦ !₂[1 / 20, 0]
  let y : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ q k ω + e k ω
  let u : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ !₂[1 / 4]
  let Tbar : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ Metric.closedBall 0 (1 / 2)
  let Tu : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun _ ↦ Metric.closedBall 0 (1 / 2)
  let Qsafe : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let P : Measure (Fin 2) :=
    (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac 1
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have he_norm : ∀ k ω, ‖e k ω‖ ≤ (1 / 10 : ℝ) := by
    intro k ω
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp [e, Fin.sum_univ_two]
    norm_num
  have hy_mem : ∀ k ω, y k ω ∈ Tbar k ∧ u k ω ∈ Tu k := by
    intro k ω
    refine ⟨?_, ?_⟩
    · simp only [Tbar, Metric.mem_closedBall, dist_zero_right]
      calc ‖q k ω + e k ω‖ ≤ ‖q k ω‖ + ‖e k ω‖ := norm_add_le _ _
        _ ≤ (1 / 5 : ℝ) + (1 / 10 : ℝ) := by
            refine add_le_add ?_ (he_norm k ω)
            fin_cases ω <;>
              (rw [PiLp.norm_eq_of_L2]; refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩;
                simp [q, Fin.sum_univ_two])
        _ ≤ 1 / 2 := by norm_num
    · simp only [Tu, Metric.mem_closedBall, dist_zero_right]
      rw [PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      simp [u]
      norm_num
  have hperceived : 1 - (1 / 2 : ℝ) ≤
      P.real { ω | ∀ k : Fin 2, y k ω ∈ Tbar k ∧ u k ω ∈ Tu k } := by
    have huniv : { ω | ∀ k : Fin 2, y k ω ∈ Tbar k ∧ u k ω ∈ Tu k } = Set.univ := by
      ext ω; simp [hy_mem]
    rw [huniv, probReal_univ]
    norm_num
  have htrue := perceived_to_true_tubes q y e u (fun _ _ ↦ rfl) he_norm Tbar Tu hperceived
  have htight : ∀ k, Tbar k ⊆ pontryaginSub Qsafe (Metric.closedBall 0 (1 / 10)) := by
    intro k x hx b hb
    simp only [Tbar, Qsafe, Metric.mem_closedBall, dist_zero_right] at hx hb ⊢
    calc ‖x + b‖ ≤ ‖x‖ + ‖b‖ := norm_add_le x b
      _ ≤ 1 / 2 + 1 / 10 := add_le_add hx hb
      _ ≤ 1 := by norm_num
  have h00 : q 0 0 ∈ trueStateTube (Tbar 0) (1 / 10) := by
    refine ⟨y 0 0, (hy_mem 0 0).1, -e 0 0, ?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_neg]; exact he_norm 0 0
    · simp [y]
  refine ⟨q, y, e, u, Tbar, Tu, Qsafe, hP, ?_, ?_, fun _ _ ↦ rfl, he_norm,
    hperceived, htrue, htight, true_state_safe_of_tightened_perceived_tube (htight 0) h00⟩
  · intro h0
    have hc := congrFun (congrArg WithLp.ofLp h0) 0
    simp [q] at hc
  · intro h0
    have hc := congrFun (congrArg WithLp.ofLp h0) 0
    simp [e] at hc

end MainTheorem

end

end Papers.arxiv_2606_14188
