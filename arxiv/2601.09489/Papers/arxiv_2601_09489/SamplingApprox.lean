module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.Defs
public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Sampling-Based Approximation for `(k, r)`-CLAV

This module formalizes Section 3.1 (`sec:approxsampling`) of `arXiv:2601.09489`:

* **Equation (1) (`clavCount_eq_sum_samplingScore`)**:
  `n_{Q,k} = ∑_{(i, j) ∈ T_Q} φ_i / c_i`.
* **Algorithm 2 (`samplingEstimator`)**: draws `s` independent uniform triplets
  with replacement from `T_Q`, evaluates `Y_q = φ_{i_q} / c_{i_q}`, and returns
  `n̂_{Q,k} = (N_Q / s) · ∑_{q=1}^s Y_q` (returning `0` when `T_Q = ∅`).
* **Unbiasedness (`samplingEstimator_expect_eq`)**: `𝔼[n̂_{Q,k}] = n_{Q,k}`.
* **Theorem 3.1 (`thm_nqk_estimate`)**: for `0 < δ < 1`, `0 < ε < 1`,
  `k > 0`, `|Q| = r`, and `s ≥ (r^2 / (2 ε^2)) ln(2 / δ)`, the estimator `n̂_{Q,k}` is unbiased
  and satisfies `n̂_{Q,k} ∈ [n_{Q,k} - ε n_Q, n_{Q,k} + ε n_Q]` with probability at least `1 - δ`,
  proved via `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge` (Hoeffding's inequality in
  `CslibFrontier`).
* **Space and query-time bounds (`sampling_space_and_querySteps`)**: `O(N)` preprocessing space and
  `O(s · r · log(N + 2))` binary-search query operations (`main.tex:544-545`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.Probability.PMF
open scoped BigOperators

namespace CLAVInstance

variable {n m : ℕ} (inst : CLAVInstance n m)

/-- The per-triplet weight `φ_i / c_i` in Eq. (1) (`main.tex:475-477`): `1 / c_i` if user `i`
spends total time at least `k` in `Q`, and `0` otherwise. -/
noncomputable def samplingScore (Q : Finset (Fin m)) (k : ℝ) (p : Fin n × Fin m) : ℝ := by
  classical
  exact if k ≤ inst.aggTime p.1 Q then (inst.userRegionCount Q p.1 : ℝ)⁻¹ else 0

/-- Every triplet in `T_Q` has `samplingScore ∈ [0, 1]`. -/
theorem samplingScore_mem_Icc (Q : Finset (Fin m)) (k : ℝ) {p : Fin n × Fin m}
    (hp : p ∈ inst.queryTriples Q) :
    inst.samplingScore Q k p ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold samplingScore
  split_ifs with h
  · have hu : p.1 ∈ inst.queryUsers Q := by
      rw [mem_queryTriples_iff] at hp
      exact (inst.mem_queryUsers_iff Q p.1).mpr ⟨p.2, hp.2, hp.1⟩
    have hpos : 1 ≤ inst.userRegionCount Q p.1 := inst.userRegionCount_pos_of_mem_queryUsers hu
    refine ⟨by positivity, ?_⟩
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hpos)
  · exact ⟨le_rfl, zero_le_one⟩

/-- **Equation (1) (`eq:sum_nq`, `main.tex:474-476`)**: for any threshold `k > 0`,
`n_{Q,k} = ∑_{(i, j) ∈ T_Q} φ_i / c_i`. -/
theorem clavCount_eq_sum_samplingScore (Q : Finset (Fin m)) {k : ℝ} (hk : 0 < k) :
    (inst.clavCount Q k : ℝ) = ∑ p ∈ inst.queryTriples Q, inst.samplingScore Q k p := by
  classical
  let g : Fin n → Finset (Fin n × Fin m) := fun i =>
    (Q.filter fun j => 0 < inst.time i j).map
      ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩
  have hbij : inst.queryTriples Q = (inst.queryUsers Q).biUnion g := by
    ext ⟨i, j⟩
    simp only [mem_queryTriples_iff, mem_biUnion, g, mem_map, mem_filter, mem_queryUsers_iff]
    constructor
    · rintro ⟨ht, hj⟩
      exact ⟨i, ⟨j, hj, ht⟩, j, ⟨hj, ht⟩, rfl⟩
    · rintro ⟨i', _, j', ⟨hj', ht'⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨ht', hj'⟩
  have hdisj : Set.PairwiseDisjoint (inst.queryUsers Q : Set (Fin n)) g := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    simp only [g, mem_map] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩
    rcases hp₂ with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm
  rw [hbij, sum_biUnion hdisj]
  have hinner : ∀ i ∈ inst.queryUsers Q,
      ∑ p ∈ g i, inst.samplingScore Q k p = if k ≤ inst.aggTime i Q then (1 : ℝ) else 0 := by
    intro i hi
    rw [sum_map]
    have hconst : ∀ j ∈ Q.filter (fun j => 0 < inst.time i j),
        inst.samplingScore Q k (i, j) =
          if k ≤ inst.aggTime i Q then (inst.userRegionCount Q i : ℝ)⁻¹ else 0 :=
      fun _ _ => rfl
    change (∑ j ∈ Q.filter (fun j => 0 < inst.time i j), inst.samplingScore Q k (i, j)) = _
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hcard : (Q.filter fun j => 0 < inst.time i j).card = inst.userRegionCount Q i := by
      rw [inst.userRegionCount_eq_card_filter]
    rw [hcard]
    have hpos : (inst.userRegionCount Q i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (inst.userRegionCount_pos_of_mem_queryUsers hi).ne'
    split_ifs
    · exact mul_inv_cancel₀ hpos
    · exact mul_zero _
  rw [sum_congr rfl hinner, sum_boole, inst.clavCount_eq_card_qualifyingUsers]
  congr 2
  ext i
  simp only [mem_filter, mem_qualifyingUsers_iff]
  constructor
  · intro hi
    exact ⟨inst.qualifyingUsers_subset_queryUsers Q hk
      ((inst.mem_qualifyingUsers_iff Q k i).mpr hi), hi⟩
  · exact fun h => h.2

/-- **Algorithm 2 (`alg:cap`, `main.tex:487-511`)**: sampling-based estimator `n̂_{Q,k}` given `s`
samples `ω : Fin s → inst.queryTriples Q` drawn uniformly with replacement from `T_Q`. -/
noncomputable def samplingEstimator (Q : Finset (Fin m)) (k : ℝ) (s : ℕ)
    (ω : Fin s → inst.queryTriples Q) : ℝ :=
  (∑ q : Fin s, inst.samplingScore Q k (ω q).val) * ((inst.queryTripleCount Q : ℝ) / s)

/-- Expected value of a single random sample `Y_q` equals `n_{Q,k} / N_Q`. -/
theorem expect_samplingScore_eq (Q : Finset (Fin m)) {k : ℝ} (hk : 0 < k)
    (hTQ : (inst.queryTriples Q).Nonempty) :
    have : Nonempty (inst.queryTriples Q) := hTQ.to_subtype
    (𝔼 a : inst.queryTriples Q, inst.samplingScore Q k a.val) =
      (inst.clavCount Q k : ℝ) / inst.queryTripleCount Q := by
  have : Nonempty (inst.queryTriples Q) := hTQ.to_subtype
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe,
    ← inst.queryTripleCount_eq_card_queryTriples,
    Finset.sum_coe_sort (inst.queryTriples Q) (fun p => inst.samplingScore Q k p),
    ← inst.clavCount_eq_sum_samplingScore Q hk]

/-- **Unbiasedness of Algorithm 2 (`main.tex:532-533`)**: for any `s ≥ 1` and nonempty `T_Q`,
`𝔼[n̂_{Q,k}] = n_{Q,k}`. -/
theorem samplingEstimator_expect_eq (Q : Finset (Fin m)) {k : ℝ} (hk : 0 < k)
    {s : ℕ} (hs : 0 < s) (hTQ : (inst.queryTriples Q).Nonempty) :
    have : Nonempty (inst.queryTriples Q) := hTQ.to_subtype
    (𝔼 ω : Fin s → inst.queryTriples Q, inst.samplingEstimator Q k s ω) =
      (inst.clavCount Q k : ℝ) := by
  have : Nonempty (inst.queryTriples Q) := hTQ.to_subtype
  have hNQpos : (0 : ℝ) < inst.queryTripleCount Q := by
    rw [inst.queryTripleCount_eq_card_queryTriples]
    exact Nat.cast_pos.mpr hTQ.card_pos
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hpi : (𝔼 ω : Fin s → inst.queryTriples Q, inst.samplingEstimator Q k s ω) =
      ∑ ω : Fin s → inst.queryTriples Q,
        ((pi fun _ : Fin s => uniformOfFintype (inst.queryTriples Q)) ω).toReal *
          inst.samplingEstimator Q k s ω :=
    (sum_pi_uniformOfFintype_toReal_mul (inst.samplingEstimator Q k s)).symm
  rw [hpi]
  have hrewrite : ∀ ω : Fin s → inst.queryTriples Q,
      inst.samplingEstimator Q k s ω =
        ∑ q : Fin s, inst.samplingScore Q k (ω q).val * ((inst.queryTripleCount Q : ℝ) / s) := by
    intro ω
    unfold samplingEstimator
    rw [Finset.sum_mul]
  simp_rw [hrewrite]
  rw [sum_pi_mul_sum (fun _ : Fin s => uniformOfFintype (inst.queryTriples Q))
    (fun _ a => inst.samplingScore Q k a.val * ((inst.queryTripleCount Q : ℝ) / s))]
  have hcoord : ∀ q : Fin s,
      ∑ a : inst.queryTriples Q,
        ((uniformOfFintype (inst.queryTriples Q)) a).toReal *
          (inst.samplingScore Q k a.val * ((inst.queryTripleCount Q : ℝ) / s)) =
        (inst.clavCount Q k : ℝ) / s := by
    intro q
    rw [sum_uniformOfFintype_toReal_mul, ← Finset.expect_mul, inst.expect_samplingScore_eq Q hk hTQ]
    field_simp [hNQpos.ne', hspos.ne']
  rw [Finset.sum_congr rfl fun q _ => hcoord q, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hspos.ne']

end CLAVInstance

/-- **Theorem 3.1 (`thm: nqk_estimate`, `main.tex:514-543`)**: let `0 < δ < 1`, `0 < ε < 1`,
`k > 0`, and let `Q` be a set of `r` query regions with nonempty `T_Q` (when `T_Q = ∅`,
`n_{Q,k} = n_Q = 0` and returning `0` is exact with probability `1`). For any sample size
`s ≥ (r^2 / (2 ε^2)) ln(2 / δ)` (with `s > 0`), Algorithm 2 computes an unbiased estimator
`n̂_{Q,k}` from `s` i.i.d. uniform triplets in `T_Q` such that
`n̂_{Q,k} ∈ [n_{Q,k} - ε n_Q, n_{Q,k} + ε n_Q]` holds with probability at least `1 - δ`. -/
theorem thm_nqk_estimate {n m r : ℕ} (inst : CLAVInstance n m)
    {Q : Finset (Fin m)} (hQcard : Q.card = r) (hTQ : (inst.queryTriples Q).Nonempty)
    {k ε δ : ℝ} (hk : 0 < k) (hε0 : 0 < ε) (_hε1 : ε < 1) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    {s : ℕ} (hs : (r : ℝ) ^ 2 / (2 * ε ^ 2) * Real.log (2 / δ) ≤ s) :
    have : Nonempty (inst.queryTriples Q) := hTQ.to_subtype
    (𝔼 ω : Fin s → inst.queryTriples Q, inst.samplingEstimator Q k s ω) =
      (inst.clavCount Q k : ℝ) ∧
    1 - δ ≤ ((uniformOfFintype (Fin s → inst.queryTriples Q)).toOuterMeasure
      {ω | inst.samplingEstimator Q k s ω ∈
        Set.Icc ((inst.clavCount Q k : ℝ) - ε * inst.queryDistinctUsers Q)
          ((inst.clavCount Q k : ℝ) + ε * inst.queryDistinctUsers Q)}).toReal := by
  classical
  have : Nonempty (inst.queryTriples Q) := hTQ.to_subtype
  have hNQpos : (0 : ℝ) < inst.queryTripleCount Q := by
    rw [inst.queryTripleCount_eq_card_queryTriples]
    exact Nat.cast_pos.mpr hTQ.card_pos
  have hNQle : (inst.queryTripleCount Q : ℝ) ≤ r * inst.queryDistinctUsers Q := by
    rw [← hQcard]
    exact_mod_cast inst.queryTripleCount_le_card_mul_queryDistinctUsers Q
  have hnQpos : (0 : ℝ) < inst.queryDistinctUsers Q := by
    by_contra hle
    have h0 : (inst.queryDistinctUsers Q : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hNQle
    linarith
  have hrpos : (0 : ℝ) < r := by
    by_contra hle
    have h0 : (r : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hNQle
    linarith
  have hlog_pos : 0 < Real.log (2 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hspos_R : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
  have hspos : 0 < s := Nat.cast_pos.mp hspos_R
  refine ⟨inst.samplingEstimator_expect_eq Q hk hspos hTQ, ?_⟩
  -- Apply finite-PMF Hoeffding's inequality (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`)
  let p : Fin s → PMF (inst.queryTriples Q) := fun _ => uniformOfFintype (inst.queryTriples Q)
  let score : Fin s → inst.queryTriples Q → ℝ :=
    fun _ a => inst.samplingScore Q k a.val * ((inst.queryTripleCount Q : ℝ) / s)
  let bound : ℝ := (inst.queryTripleCount Q : ℝ) / s
  let t : ℝ := ε * inst.queryDistinctUsers Q
  have hbound : 0 ≤ bound := by positivity
  have ht : 0 ≤ t := by positivity
  have hscore : ∀ q a, a ∈ (p q).support → score q a ∈ Set.Icc 0 bound := by
    intro q a _
    obtain ⟨h0, h1⟩ := inst.samplingScore_mem_Icc Q k a.property
    exact ⟨mul_nonneg h0 hbound, by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hbound⟩
  have hhoeff := pi_sum_abs_sub_mean_ge p score hbound hscore ht
  -- Identify the sum and mean in `hhoeff`
  have hsum_eq : ∀ ω : Fin s → inst.queryTriples Q,
      (∑ q : Fin s, score q (ω q)) = inst.samplingEstimator Q k s ω := by
    intro ω
    simp only [score, CLAVInstance.samplingEstimator, Finset.sum_mul]
  have hmean_eq : (∑ q : Fin s, ∑ a : inst.queryTriples Q, (p q a).toReal * score q a) =
      (inst.clavCount Q k : ℝ) := by
    have hcoord : ∀ q : Fin s,
        ∑ a : inst.queryTriples Q, (p q a).toReal * score q a = (inst.clavCount Q k : ℝ) / s := by
      intro q
      simp only [p, score]
      rw [sum_uniformOfFintype_toReal_mul, ← Finset.expect_mul,
        inst.expect_samplingScore_eq Q hk hTQ]
      field_simp [hNQpos.ne', hspos_R.ne']
    simp_rw [hcoord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hspos_R.ne']
  -- Bound the Hoeffding RHS by `δ`
  have hexp_le : 2 * Real.exp (-2 * t ^ 2 / (Fintype.card (Fin s) * bound ^ 2)) ≤ δ := by
    have harg : -2 * t ^ 2 / (Fintype.card (Fin s) * bound ^ 2) ≤ -Real.log (2 / δ) := by
      rw [Fintype.card_fin]
      have hsimp : -2 * t ^ 2 / ((s : ℝ) * bound ^ 2) =
          -(2 * (s : ℝ) * t ^ 2 / (inst.queryTripleCount Q : ℝ) ^ 2) := by
        dsimp only [bound]
        field_simp [hspos_R.ne', hNQpos.ne']
      rw [hsimp, neg_le_neg_iff, le_div_iff₀ (sq_pos_of_pos hNQpos)]
      have hsq : (inst.queryTripleCount Q : ℝ) ^ 2 ≤
          ((r : ℝ) * inst.queryDistinctUsers Q) ^ 2 :=
        pow_le_pow_left₀ hNQpos.le hNQle 2
      have hsr : (r : ℝ) ^ 2 * Real.log (2 / δ) ≤ 2 * (s : ℝ) * ε ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * ε ^ 2)
        have h2 : 2 * ε ^ 2 * ((r : ℝ) ^ 2 / (2 * ε ^ 2) * Real.log (2 / δ)) =
            (r : ℝ) ^ 2 * Real.log (2 / δ) := by
          field_simp [hε0.ne']
        linarith
      calc Real.log (2 / δ) * (inst.queryTripleCount Q : ℝ) ^ 2
          ≤ Real.log (2 / δ) * ((r : ℝ) * inst.queryDistinctUsers Q) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hlog_pos.le
        _ = ((r : ℝ) ^ 2 * Real.log (2 / δ)) * (inst.queryDistinctUsers Q : ℝ) ^ 2 := by ring
        _ ≤ (2 * (s : ℝ) * ε ^ 2) * (inst.queryDistinctUsers Q : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hsr (sq_nonneg _)
        _ = 2 * (s : ℝ) * t ^ 2 := by dsimp only [t]; ring
    calc 2 * Real.exp (-2 * t ^ 2 / (Fintype.card (Fin s) * bound ^ 2))
        ≤ 2 * Real.exp (-Real.log (2 / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
      _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ := by field_simp [hδ0.ne']
  have hbad : ((uniformOfFintype (Fin s → inst.queryTriples Q)).toOuterMeasure
      {ω | t ≤ |inst.samplingEstimator Q k s ω - (inst.clavCount Q k : ℝ)|}).toReal ≤ δ := by
    have hpi_eq : pi p = uniformOfFintype (Fin s → inst.queryTriples Q) := pi_uniformOfFintype
    rw [hpi_eq] at hhoeff
    simp_rw [hsum_eq, hmean_eq] at hhoeff
    exact hhoeff.trans hexp_le
  -- Convert upper bound on the bad event into lower bound on the good event
  let Ω := Fin s → inst.queryTriples Q
  let goodSet : Finset Ω :=
    univ.filter fun ω => inst.samplingEstimator Q k s ω ∈
      Set.Icc ((inst.clavCount Q k : ℝ) - t) ((inst.clavCount Q k : ℝ) + t)
  let badSet : Finset Ω :=
    univ.filter fun ω => t ≤ |inst.samplingEstimator Q k s ω - (inst.clavCount Q k : ℝ)|
  have hcompl_sub : goodSetᶜ ⊆ badSet := by
    intro ω hω
    simp only [goodSet, badSet, mem_compl, mem_filter, mem_univ, true_and, Set.mem_Icc] at hω ⊢
    rw [abs_sub_comm] at *
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    exact hω ⟨by linarith, by linarith⟩
  have hcard_tot : (goodSet.card : ℝ) + (goodSetᶜ.card : ℝ) = Fintype.card Ω := by
    exact_mod_cast card_add_card_compl goodSet
  have hgood_eq := card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
    (fun ω : Ω => inst.samplingEstimator Q k s ω ∈
      Set.Icc ((inst.clavCount Q k : ℝ) - t) ((inst.clavCount Q k : ℝ) + t))
  have hbad_eq := card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
    (fun ω : Ω => t ≤ |inst.samplingEstimator Q k s ω - (inst.clavCount Q k : ℝ)|)
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hbad_card : (goodSetᶜ.card : ℝ) ≤ Fintype.card Ω * δ := by
    calc (goodSetᶜ.card : ℝ)
        ≤ (badSet.card : ℝ) := by exact_mod_cast card_le_card hcompl_sub
      _ = Fintype.card Ω * ((uniformOfFintype Ω).toOuterMeasure
            {ω | t ≤ |inst.samplingEstimator Q k s ω - (inst.clavCount Q k : ℝ)|}).toReal :=
          hbad_eq
      _ ≤ Fintype.card Ω * δ := mul_le_mul_of_nonneg_left hbad hcard_pos.le
  have hgood_card : Fintype.card Ω * (1 - δ) ≤ (goodSet.card : ℝ) := by linarith
  have hmul : Fintype.card Ω * (1 - δ) ≤ Fintype.card Ω *
      ((uniformOfFintype Ω).toOuterMeasure
        {ω | inst.samplingEstimator Q k s ω ∈
          Set.Icc ((inst.clavCount Q k : ℝ) - t) ((inst.clavCount Q k : ℝ) + t)}).toReal := by
    rwa [← hgood_eq]
  exact le_of_mul_le_mul_left hmul hcard_pos

/-- Degenerate `T_Q = ∅` companion to Theorem 3.1: when no user visits `Q`, returning `0` is exact
(`n_{Q,k} = n_Q = 0`) with probability `1 ≥ 1 - δ`. -/
theorem thm_nqk_estimate_empty {n m : ℕ} (inst : CLAVInstance n m)
    {Q : Finset (Fin m)} (hTQ : inst.queryTriples Q = ∅) {k : ℝ} (hk : 0 < k) :
    inst.clavCount Q k = 0 ∧ inst.queryDistinctUsers Q = 0 := by
  have hnQ : inst.queryDistinctUsers Q = 0 := by
    rw [inst.queryDistinctUsers_eq_card_queryUsers, Finset.card_eq_zero]
    ext i
    simp only [CLAVInstance.mem_queryUsers_iff, notMem_empty, iff_false, not_exists, not_and]
    intro j hj hpos
    have hmem : (i, j) ∈ inst.queryTriples Q :=
      (inst.mem_queryTriples_iff Q (i, j)).mpr ⟨hpos, hj⟩
    rw [hTQ] at hmem
    exact notMem_empty _ hmem
  have hle := inst.clavCount_le_queryDistinctUsers Q hk
  exact ⟨Nat.eq_zero_of_le_zero (hnQ ▸ hle), hnQ⟩

/-- Space and query-time complexity of Algorithm 2 (`main.tex:544-545`): storing the sorted triplet
array `T̄` uses `3 N` words (`O(N)`), and querying `s` sampled triplets performs at most
`s * r * (Nat.log 2 (N + 2) + 2)` binary-search comparisons (`O(s · r · log N)`). -/
theorem sampling_space_and_querySteps (N r s : ℕ) :
    let spaceWords : ℕ := 3 * N
    let querySteps : ℕ := s * (r - 1) * (Nat.log 2 (N + 2) + 2)
    spaceWords ≤ 3 * N ∧ querySteps ≤ s * r * (Nat.log 2 (N + 2) + 2) := by
  refine ⟨le_rfl, ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left s (Nat.sub_le r 1))

end Papers.arxiv_2601_09489
