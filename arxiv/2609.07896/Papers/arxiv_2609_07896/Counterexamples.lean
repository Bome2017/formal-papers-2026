module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Koshelev, "Modularity in planted
   partition model", arXiv:2609.07896, https://arxiv.org/abs/2609.07896, DOI:
   https://doi.org/10.1007/s10287-023-00466-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_07896.PlantedModularity
public import Papers.arxiv_2609_07896.RandomGraphConcentration

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Log
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Sub-Logarithmic Counterexample and Joint Intended-Domain Non-Vacuity Witnesses

This module formalizes two foundational validations for Mikhail Koshelev, *Modularity in planted
partition model* (`arXiv:2609.07896`):

1. **Sub-logarithmic counterexample (`counterexample_sublogarithmic_plantedPartition`)**:
   an explicit planted partition sequence `(n_i, k_i, p_i, q_i)` on the canonical independent
   product space `Measure.infinitePi` satisfying all standing and local hypotheses of the
   unrepaired asymptotic modularity theorems (`n_i k_i → ∞`, `k_i → ∞`, `D₁(i) = ω(√(n_i k_i))`,
   `(n_i - 2) p_i > n_i q_i`, and claimed asymptotic `liminf = 1`), yet having
   `G_i = ⊥` infinitely often almost surely by the second Borel–Cantelli lemma, so
   `liminf_{i → ∞} q*(G_i) = 0` almost surely.
2. **Intended-domain joint non-vacuity witnesses (`exists_plantedPartition_seq_joint_hypotheses`,
   `exists_ndLambda_seq_joint_hypotheses`)**: concrete non-degenerate sequences jointly satisfying
   all standing and local hypotheses of the repaired planted partition theorem/corollary and of the
   regular weighted-graph random-graph modularity transfer theorem across all `n : ℕ` (including
   `n = 0, 1`).

## Main declarations

- `errataClusterCount`, `errataClusterSize`, `errataIntraProb`, `errataInterProb`,
  `counterexample_sublogarithmic_plantedPartition`.
- `exists_plantedPartition_seq_joint_hypotheses`.
- `scaledCompleteWeight`, `scaledCompleteDeg`, `scaledCompleteLam`,
  `isNDLambdaGraph_scaledCompleteWeight`, `exists_ndLambda_seq_joint_hypotheses`.

## Source correspondence

`main.tex` (Sections 1 and 3):
- Theorem 1.1 (`\label{main}`, `main.tex:129-142`) and Corollary 1.1 (`main.tex:152-162`):
  `counterexample_sublogarithmic_plantedPartition`, `exists_plantedPartition_seq_joint_hypotheses`.
- Theorem 3.1 (`\label{ProbMain}`, `main.tex:246-255`): `exists_ndLambda_seq_joint_hypotheses`.

See `README.md#formalization-notes` for full details on the sub-logarithmic counterexample to
unrepaired Theorem 1.1 and Corollary 1.1 (`arXiv:2609.07896`) proved in
`counterexample_sublogarithmic_plantedPartition`.
-/

public section

namespace Papers.arxiv_2609_07896

open Asymptotics Filter Finset Matrix MeasureTheory Polynomial ProbabilityTheory SimpleGraph
  unitInterval WeightedGraph
open scoped BigOperators ENNReal Topology

/-! ### 1. Sub-Logarithmic Counterexample to Unrepaired Asymptotic Bounds -/

section SublogarithmicCounterexample

/-- Cluster count `k_i = ⌊log₂ ⌊log₂ ⌊log₂ i⌋⌋⌋ + 2` growing unboundedly yet sub-logarithmically
so that `(n_i k_i)² ≤ log₂ i` eventually. -/
def errataClusterCount (i : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 (Nat.log 2 i)) + 2

/-- Definitional expansion of `errataClusterCount`. -/
theorem errataClusterCount_def (i : ℕ) :
    errataClusterCount i = Nat.log 2 (Nat.log 2 (Nat.log 2 i)) + 2 := by
  rfl

/-- Cluster size `n_i = (k_i + 1) ^ 3` paired with `errataClusterCount`. -/
def errataClusterSize (i : ℕ) : ℕ :=
  (errataClusterCount i + 1) ^ 3

/-- Definitional expansion of `errataClusterSize`. -/
theorem errataClusterSize_def (i : ℕ) :
    errataClusterSize i = (errataClusterCount i + 1) ^ 3 := by
  rfl

/-- Constant intra-cluster edge probability `p_i = 1 / 2` in the counterexample sequence. -/
noncomputable def errataIntraProb (_i : ℕ) : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- Definitional expansion of `errataIntraProb`. -/
theorem errataIntraProb_def (i : ℕ) :
    errataIntraProb i = ⟨1 / 2, by norm_num⟩ := by
  rfl

/-- Constant inter-cluster edge probability `q_i = 0` in the counterexample sequence. -/
def errataInterProb (_i : ℕ) : unitInterval :=
  0

/-- Definitional expansion of `errataInterProb`. -/
theorem errataInterProb_def (i : ℕ) :
    errataInterProb i = 0 := by
  rfl

private lemma tendsto_nat_log_two : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨2 ^ b, fun _ hn ↦ Nat.le_log_of_pow_le (by norm_num) hn⟩

private lemma tendsto_errataClusterCount : Tendsto errataClusterCount atTop atTop := by
  have hlog3 : Tendsto (fun i ↦ Nat.log 2 (Nat.log 2 (Nat.log 2 i))) atTop atTop :=
    tendsto_nat_log_two.comp (tendsto_nat_log_two.comp tendsto_nat_log_two)
  exact tendsto_atTop_atTop.mpr fun b ↦
    (eventually_atTop.mp (hlog3.eventually_ge_atTop b)).elim fun N hN ↦
      ⟨N, fun i hi ↦ by rw [errataClusterCount_def]; exact le_add_right (hN i hi)⟩

private lemma add_three_le_two_pow {v : ℕ} (hv : 3 ≤ v) : v + 3 ≤ 2 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    calc
      m + 1 + 3 = (m + 3) + 1 := by ring
      _ ≤ 2 ^ m + 2 ^ m := add_le_add ih h1
      _ = 2 ^ (m + 1) := by ring

private lemma eight_mul_le_two_pow {v : ℕ} (hv : 6 ≤ v) : 8 * v ≤ 2 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h8 : 8 ≤ 2 ^ m := by
      calc
        8 ≤ 2 ^ 6 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    calc
      8 * (m + 1) = 8 * m + 8 := by ring
      _ ≤ 2 ^ m + 2 ^ m := add_le_add ih h8
      _ = 2 ^ (m + 1) := by ring

private lemma eventually_errata_vertex_sq_le_log :
    ∀ᶠ i : ℕ in atTop, (errataClusterSize i * errataClusterCount i) ^ 2 ≤ Nat.log 2 i := by
  have hlog3 : Tendsto (fun i ↦ Nat.log 2 (Nat.log 2 (Nat.log 2 i))) atTop atTop :=
    tendsto_nat_log_two.comp (tendsto_nat_log_two.comp tendsto_nat_log_two)
  filter_upwards [hlog3.eventually_ge_atTop 6] with i hv6
  set t := Nat.log 2 i
  set u := Nat.log 2 t
  set v := Nat.log 2 u
  have hv3 : 3 ≤ v := by omega
  have hu_pos : u ≠ 0 := by
    by_contra hu0
    rw [show v = Nat.log 2 u from rfl, hu0, Nat.log_zero_right] at hv6
    omega
  have ht_pos : t ≠ 0 := by
    by_contra ht0
    rw [show u = Nat.log 2 t from rfl, ht0, Nat.log_zero_right] at hu_pos
    exact hu_pos rfl
  have hk_eq : errataClusterCount i = v + 2 := by rw [errataClusterCount_def]
  have hn_eq : errataClusterSize i = (v + 3) ^ 3 := by
    rw [errataClusterSize_def, hk_eq]
  have hnk_le : errataClusterSize i * errataClusterCount i ≤ (v + 3) ^ 4 := by
    rw [hn_eq, hk_eq]
    calc
      (v + 3) ^ 3 * (v + 2) ≤ (v + 3) ^ 3 * (v + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (v + 3) ^ 4 := by ring
  have hsq_le : (errataClusterSize i * errataClusterCount i) ^ 2 ≤ (v + 3) ^ 8 := by
    calc
      (errataClusterSize i * errataClusterCount i) ^ 2 ≤ ((v + 3) ^ 4) ^ 2 :=
        Nat.pow_le_pow_left hnk_le 2
      _ = (v + 3) ^ 8 := by ring
  have hpow8 : (v + 3) ^ 8 ≤ 2 ^ (2 ^ v) := by
    calc
      (v + 3) ^ 8 ≤ (2 ^ v) ^ 8 := Nat.pow_le_pow_left (add_three_le_two_pow hv3) 8
      _ = 2 ^ (8 * v) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (2 ^ v) := Nat.pow_le_pow_right (by norm_num) (eight_mul_le_two_pow hv6)
  have h2v_le_u : 2 ^ v ≤ u := Nat.pow_log_le_self 2 hu_pos
  have h2u_le_t : 2 ^ u ≤ t := Nat.pow_log_le_self 2 ht_pos
  exact hsq_le.trans (hpow8.trans ((Nat.pow_le_pow_right (by norm_num) h2v_le_u).trans h2u_le_t))

/-- Counterexample showing why the unrepaired asymptotic modularity lower bounds fail almost surely
when `n_i * k_i → ∞` grows sub-logarithmically in `i`: all standing and local hypotheses of the
unrepaired results hold (including claimed asymptotic `liminf = 1`), yet `G_i = ⊥` infinitely often
almost surely on the canonical independent product space `Measure.infinitePi`, forcing
`liminf_{i → ∞} q*(G_i) = 0` almost surely. -/
theorem counterexample_sublogarithmic_plantedPartition :
    let n := errataClusterSize
    let k := errataClusterCount
    let p := errataIntraProb
    let q := errataInterProb
    let μ : Measure (∀ i : ℕ, SimpleGraph (Fin (n i * k i))) :=
      Measure.infinitePi fun i ↦ plantedPartition (n i) (k i) (p i) (q i)
    (∀ i, 1 ≤ n i) ∧ (∀ i, 1 ≤ k i) ∧
    Tendsto k atTop atTop ∧
    Tendsto (fun i ↦ n i * k i) atTop atTop ∧
    ((fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)) ∧
    (∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ)) ∧
    liminf (fun i ↦ (((n i : ℝ) - 1) * (p i : ℝ)) /
        plantedSectionOneDenom (n i) (k i) (p i) (q i) - 1 / (k i : ℝ)) atTop = 1 ∧
    liminf (fun i ↦ (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
        plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop = 1 ∧
    (∀ᵐ G ∂μ, liminf (fun i ↦ graphModularity (G i)) atTop = 0) ∧
    ¬ (∀ᵐ G ∂μ, 1 ≤ liminf (fun i ↦ graphModularity (G i)) atTop) := by
  intro n k p q μ
  have hk_ge2 : ∀ i, 2 ≤ k i := fun i ↦ by
    dsimp [k]; rw [errataClusterCount_def]; omega
  have hk_pos : ∀ i, 1 ≤ k i := fun i ↦ by have := hk_ge2 i; omega
  have hn_ge27 : ∀ i, 27 ≤ n i := fun i ↦ by
    dsimp [n]; rw [errataClusterSize_def]
    have h1 : 3 ≤ errataClusterCount i + 1 := Nat.succ_le_succ (by simpa [k] using hk_ge2 i)
    calc
      27 = 3 ^ 3 := by norm_num
      _ ≤ (errataClusterCount i + 1) ^ 3 := Nat.pow_le_pow_left h1 3
  have hn_pos : ∀ i, 1 ≤ n i := fun i ↦ by have := hn_ge27 i; omega
  have hk_tendsto : Tendsto k atTop atTop := tendsto_errataClusterCount
  have hnk_tendsto : Tendsto (fun i ↦ n i * k i) atTop atTop := by
    refine tendsto_atTop_mono (fun i ↦ ?_) hk_tendsto
    exact Nat.le_mul_of_pos_left (k i) (hn_pos i)
  have hp_val : ∀ i, (p i : ℝ) = 1 / 2 := fun i ↦ by
    dsimp [p]; rw [errataIntraProb_def]
  have hq_val : ∀ i, (q i : ℝ) = 0 := fun i ↦ by
    dsimp [q]; rw [errataInterProb_def]; rfl
  have hD_eq : ∀ i, plantedSectionOneDenom (n i) (k i) (p i) (q i) =
      ((n i : ℝ) - 1) * (1 / 2) := fun i ↦ by
    rw [plantedSectionOneDenom_def, hp_val i, hq_val i]; ring
  have hD_pos : ∀ i, 0 < plantedSectionOneDenom (n i) (k i) (p i) (q i) := fun i ↦ by
    rw [hD_eq i]
    have : (27 : ℝ) ≤ n i := by exact_mod_cast hn_ge27 i
    linarith
  have hd_omega : (fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
      fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i) := by
    rw [isLittleO_iff]
    intro c hc
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / c)
    filter_upwards [hk_tendsto.eventually_ge_atTop M] with i hi
    have hm1_ge : 4 / c ≤ (k i : ℝ) + 1 := by
      have : (M : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hi
      linarith
    have hc_mul : 4 ≤ c * ((k i : ℝ) + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hm1_ge hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at h1
    have hn_cast : (n i : ℝ) = ((k i : ℝ) + 1) ^ 3 := by
      dsimp [n, k]; rw [errataClusterSize_def]; push_cast; rfl
    have hsqrt_le : Real.sqrt ((n i * k i : ℕ) : ℝ) ≤ ((k i : ℝ) + 1) ^ 2 := by
      have hnk_le : ((n i * k i : ℕ) : ℝ) ≤ (((k i : ℝ) + 1) ^ 2) ^ 2 := by
        rw [Nat.cast_mul, hn_cast]
        have hk_le : (k i : ℝ) ≤ (k i : ℝ) + 1 := by linarith
        calc
          ((k i : ℝ) + 1) ^ 3 * (k i : ℝ) ≤ ((k i : ℝ) + 1) ^ 3 * ((k i : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hk_le (by positivity)
          _ = (((k i : ℝ) + 1) ^ 2) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hnk_le).trans_eq (Real.sqrt_sq (by positivity))
    have hD_ge : ((k i : ℝ) + 1) ^ 3 / 4 ≤ plantedSectionOneDenom (n i) (k i) (p i) (q i) := by
      rw [hD_eq i, hn_cast]
      have hcube : (27 : ℝ) ≤ ((k i : ℝ) + 1) ^ 3 := by
        have hk2r : (2 : ℝ) ≤ k i := by exact_mod_cast hk_ge2 i
        nlinarith
      linarith
    have hbound : Real.sqrt ((n i * k i : ℕ) : ℝ) ≤
        c * plantedSectionOneDenom (n i) (k i) (p i) (q i) := by
      calc
        Real.sqrt ((n i * k i : ℕ) : ℝ) ≤ ((k i : ℝ) + 1) ^ 2 := hsqrt_le
        _ = 4 * ((k i : ℝ) + 1) ^ 2 / 4 := by ring
        _ ≤ (c * ((k i : ℝ) + 1)) * ((k i : ℝ) + 1) ^ 2 / 4 := by
          gcongr
        _ = c * (((k i : ℝ) + 1) ^ 3 / 4) := by ring
        _ ≤ c * plantedSectionOneDenom (n i) (k i) (p i) (q i) :=
          mul_le_mul_of_nonneg_left hD_ge hc.le
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (hD_pos i).le]
    exact hbound
  have hgap : ∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ) := fun i ↦ by
    rw [hp_val i, hq_val i]
    have : (27 : ℝ) ≤ n i := by exact_mod_cast hn_ge27 i
    linarith
  have hratio_eq : ∀ i, (((n i : ℝ) - 1) * (p i : ℝ)) /
      plantedSectionOneDenom (n i) (k i) (p i) (q i) = 1 := fun i ↦ by
    rw [hD_eq i, hp_val i]
    have : (27 : ℝ) ≤ n i := by exact_mod_cast hn_ge27 i
    have hne : ((n i : ℝ) - 1) * (1 / 2) ≠ 0 := by linarith
    exact div_self hne
  have hlim1 : liminf (fun i ↦ (((n i : ℝ) - 1) * (p i : ℝ)) /
      plantedSectionOneDenom (n i) (k i) (p i) (q i) - 1 / (k i : ℝ)) atTop = 1 := by
    simp_rw [hratio_eq]
    have hk_real : Tendsto (fun i ↦ (k i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hk_tendsto
    have hinv : Tendsto (fun i ↦ (1 : ℝ) - 1 / (k i : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hk_real)
    rw [sub_zero] at hinv
    exact hinv.liminf_eq
  have hlim2 : liminf (fun i ↦ (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
      plantedSectionOneDenom (n i) (k i) (p i) (q i)) atTop = 1 := by
    have hconst : (fun i ↦ (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
        plantedSectionOneDenom (n i) (k i) (p i) (q i)) = fun _ ↦ (1 : ℝ) := by
      funext i
      rw [show (((n i : ℝ) - 1) * (p i : ℝ) - (n i : ℝ) * (q i : ℝ)) /
          plantedSectionOneDenom (n i) (k i) (p i) (q i) =
          (((n i : ℝ) - 1) * (p i : ℝ)) / plantedSectionOneDenom (n i) (k i) (p i) (q i) by
        rw [hq_val i, mul_zero, sub_zero], hratio_eq i]
    rw [hconst]
    exact (tendsto_const_nhds (x := (1 : ℝ))).liminf_eq
  -- Second Borel–Cantelli lemma on the independent product measure `μ`
  let E : ℕ → Set (∀ j : ℕ, SimpleGraph (Fin (n j * k j))) := fun i ↦ {G | G i = ⊥}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (MeasurableSet.singleton (⊥ : SimpleGraph (Fin (n i * k i)))).preimage
      (measurable_pi_apply i)
  have hE_indep : iIndepSet E μ := by
    have hindFun : iIndepFun (fun i (G : ∀ j : ℕ, SimpleGraph (Fin (n j * k j))) ↦ G i) μ :=
      iIndepFun_infinitePi
        (P := fun j ↦ plantedPartition (n j) (k j) (p j) (q j))
        (X := fun j H ↦ H) fun _ ↦ measurable_id
    refine hindFun.iIndep.iIndepSets'.iIndepSet_of_mem (fun i ↦ ?_) hE_meas
    exact (MeasurableSet.singleton (⊥ : SimpleGraph (Fin (n i * k i)))).preimage
      (Measurable.of_comap_le le_rfl)
  have hE_div : ∑' i, μ (E i) = ∞ := by
    have hE_lb : ∀ᶠ (i : ℕ) in atTop, (1 : ℝ) / (i : ℝ) ≤ (μ (E i)).toReal := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_errata_vertex_sq_le_log] with
        i hi1 hlog
      have hmap : μ (E i) = plantedPartition (n i) (k i) (p i) (q i) {⊥} := by
        change μ ((fun G ↦ G i) ⁻¹' {⊥}) = _
        rw [← Measure.map_apply (measurable_pi_apply i) (MeasurableSet.singleton _)]
        exact congrArg (fun ν : Measure (SimpleGraph (Fin (n i * k i))) ↦ ν {⊥})
          (Measure.infinitePi_map_eval (fun j ↦ plantedPartition (n j) (k j) (p j) (q j)) i)
      have hwt : μ (E i) = ENNReal.ofReal
          (inhomogeneousWeight (plantedPartitionEdgeProb (n i) (k i) (p i) (q i)) ⊥) := by
        rw [hmap, plantedPartition_def, inhomogeneousRandomMeasure_singleton]
      have hprob_bot : (1 / 2 : ℝ) ^ ((n i * k i) ^ 2) ≤
          inhomogeneousWeight (plantedPartitionEdgeProb (n i) (k i) (p i) (q i)) ⊥ := by
        classical
        rw [inhomogeneousWeight_def]
        have hfac : ∀ e ∈ nonDiagSym2Finset (Fin (n i * k i)),
            (1 / 2 : ℝ) ≤ if e ∈ (⊥ : SimpleGraph (Fin (n i * k i))).edgeSet then
              (plantedPartitionEdgeProb (n i) (k i) (p i) (q i) e : ℝ) else
              1 - (plantedPartitionEdgeProb (n i) (k i) (p i) (q i) e : ℝ) := by
          intro e _
          have hne : e ∉ (⊥ : SimpleGraph (Fin (n i * k i))).edgeSet := by
            induction e using Sym2.ind with | _ u v => simp
          simp only [hne, ↓reduceIte]
          induction e using Sym2.ind with | _ u v =>
          simp only [plantedPartitionEdgeProb_mk]
          split_ifs <;> linarith [hp_val i, hq_val i]
        have hprod : (∏ _e ∈ nonDiagSym2Finset (Fin (n i * k i)), (1 / 2 : ℝ)) ≤
            ∏ e ∈ nonDiagSym2Finset (Fin (n i * k i)),
              if e ∈ (⊥ : SimpleGraph (Fin (n i * k i))).edgeSet then
                (plantedPartitionEdgeProb (n i) (k i) (p i) (q i) e : ℝ) else
                1 - (plantedPartitionEdgeProb (n i) (k i) (p i) (q i) e : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) hfac
        rw [Finset.prod_const, card_nonDiagSym2Finset, Fintype.card_fin] at hprod
        have hchoose_le : (n i * k i).choose 2 ≤ (n i * k i) ^ 2 := by
          rw [Nat.choose_two_right, sq]
          exact Nat.div_le_self _ 2 |>.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
        have hpow_ge : (1 / 2 : ℝ) ^ ((n i * k i) ^ 2) ≤
            (1 / 2 : ℝ) ^ ((n i * k i).choose 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hchoose_le
        exact hpow_ge.trans hprod
      have hpow_log : (1 : ℝ) / (i : ℝ) ≤ (1 / 2 : ℝ) ^ ((n i * k i) ^ 2) := by
        have h1 : (1 / 2 : ℝ) ^ (Nat.log 2 i) ≤ (1 / 2 : ℝ) ^ ((n i * k i) ^ 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hlog
        have h2 : ((2 ^ Nat.log 2 i : ℕ) : ℝ) ≤ (i : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h3 : (1 : ℝ) / (i : ℝ) ≤ (1 / 2 : ℝ) ^ (Nat.log 2 i) := by
          rw [one_div, one_div, inv_pow]
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 i) := by positivity
          have hposi : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
          rw [inv_le_inv₀ hposi hpos2]
          exact_mod_cast h2
        exact h3.trans h1
      rw [hwt, ENNReal.toReal_ofReal (inhomogeneousWeight_nonneg _ _)]
      exact hpow_log.trans hprob_bot
    by_contra hne_top
    have hsum : Summable fun i ↦ (μ (E i)).toReal := ENNReal.summable_toReal hne_top
    obtain ⟨M, hM⟩ := eventually_atTop.mp hE_lb
    have hsum_shift : Summable fun i : ℕ ↦ (1 : ℝ) / ((i + M : ℕ) : ℝ) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ hM (i + M) (by omega)) ?_
      exact hsum.comp_injective fun _ _ h ↦ Nat.add_right_cancel h
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff M (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))).mp hsum_shift)
  have hae_freq : ∀ᵐ G ∂μ, ∃ᶠ i in atTop, G i = ⊥ := by
    have h1 := ProbabilityTheory.measure_limsup_eq_one hE_meas hE_indep hE_div
    have hlim_meas : MeasurableSet (limsup E atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun _ ↦
        MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ hE_meas _
    have hae_mem : ∀ᵐ G ∂μ, G ∈ limsup E atTop := by
      rw [ae_iff]
      change μ (limsup E atTop)ᶜ = 0
      rw [measure_compl hlim_meas (measure_ne_top μ _), measure_univ, h1, tsub_self]
    exact hae_mem.mono fun G hG ↦ Filter.mem_limsup_iff_frequently_mem.mp hG
  have hae_liminf0 : ∀ᵐ G ∂μ, liminf (fun i ↦ graphModularity (G i)) atTop = 0 := by
    refine hae_freq.mono fun G hfreq ↦ le_antisymm ?_ ?_
    · refine liminf_le_of_frequently_le (hfreq.mono fun i hi ↦ ?_) ?_
      · rw [hi, graphModularity_bot]
      · exact isBoundedUnder_of ⟨0, fun i ↦ graphModularity_nonneg (G i)⟩
    · refine le_liminf_of_le ?_ (Filter.Eventually.of_forall fun i ↦ graphModularity_nonneg (G i))
      exact (isBoundedUnder_of ⟨1, fun i ↦ graphModularity_le_one (G i)⟩).isCoboundedUnder_flip
  refine ⟨hn_pos, hk_pos, hk_tendsto, hnk_tendsto, hd_omega, hgap, hlim1, hlim2, hae_liminf0, ?_⟩
  intro hge1
  have hcontra : ∀ᵐ G ∂μ, (1 : ℝ) ≤ 0 :=
    (hge1.and hae_liminf0).mono fun G ⟨h1, h0⟩ ↦ h0 ▸ h1
  obtain ⟨G, hG⟩ := hcontra.exists
  linarith

end SublogarithmicCounterexample

/-! ### 2. Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

section JointNonVacuity

/-- Concrete non-degenerate planted partition sequence `(n_i = i + 3, k_i = i + 2, p_i = 3/4,
q_i = 1/8)` jointly satisfying all standing, exponential-summability, growth, and signal-gap
hypotheses of the repaired planted partition modularity theorems. -/
theorem exists_plantedPartition_seq_joint_hypotheses :
    ∃ (n k : ℕ → ℕ) (p q : ℕ → unitInterval),
      (∀ i, 1 ≤ n i) ∧ (∀ i, 1 ≤ k i) ∧
      StrictMono (fun i ↦ n i * k i) ∧
      Tendsto (fun i ↦ n i * k i) atTop atTop ∧
      (∃ C : ℝ, 0 < C ∧ Summable fun i : ℕ ↦ Real.exp (-C * ((n i * k i : ℕ) : ℝ))) ∧
      Tendsto k atTop atTop ∧
      ((fun i : ℕ ↦ Real.sqrt ((n i * k i : ℕ) : ℝ)) =o[atTop]
        fun i ↦ plantedSectionOneDenom (n i) (k i) (p i) (q i)) ∧
      (∀ i, (n i : ℝ) * (q i : ℝ) < ((n i : ℝ) - 2) * (p i : ℝ)) := by
  let n : ℕ → ℕ := fun i ↦ i + 3
  let k : ℕ → ℕ := fun i ↦ i + 2
  let p : ℕ → unitInterval := fun _ ↦ ⟨3 / 4, by norm_num⟩
  let q : ℕ → unitInterval := fun _ ↦ ⟨1 / 8, by norm_num⟩
  refine ⟨n, k, p, q, fun i ↦ by dsimp [n]; omega, fun i ↦ by dsimp [k]; omega, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [n, k]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.add_le_add_right hij.le 3)
      (Nat.add_lt_add_right hij 2) (Nat.succ_pos _)
  · exact tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_left (i + 2) (Nat.succ_pos _))
      (tendsto_add_atTop_nat 2)
  · refine ⟨1, zero_lt_one, ?_⟩
    have hgeom : Summable fun i : ℕ ↦ (Real.exp (-1)) ^ i :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun i ↦ ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hi_le : (i : ℝ) ≤ ((n i * k i : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : i ≤ (i + 3) * (i + 2))
    linarith
  · exact tendsto_add_atTop_nat 2
  · rw [isLittleO_iff]
    intro c hc
    obtain ⟨M, hM⟩ := exists_nat_gt (16 / c)
    filter_upwards [eventually_ge_atTop M] with i hi
    have hD_ge : ((i : ℝ) + 2) ^ 2 / 8 ≤ plantedSectionOneDenom (n i) (k i) (p i) (q i) := by
      rw [plantedSectionOneDenom_def]
      dsimp [n, k, p, q]
      push_cast
      nlinarith
    have hsqrt_le : Real.sqrt ((n i * k i : ℕ) : ℝ) ≤ 2 * ((i : ℝ) + 2) := by
      have hnk_le : ((n i * k i : ℕ) : ℝ) ≤ (2 * ((i : ℝ) + 2)) ^ 2 := by
        dsimp [n, k]; push_cast; nlinarith
      exact (Real.sqrt_le_sqrt hnk_le).trans_eq (Real.sqrt_sq (by positivity))
    have hc_mul : 16 ≤ c * ((i : ℝ) + 2) := by
      have h1 : 16 / c ≤ (i : ℝ) + 2 := by
        have : (M : ℝ) ≤ i := by exact_mod_cast hi
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at h2
    have hD_pos : 0 < plantedSectionOneDenom (n i) (k i) (p i) (q i) := by
      have : 0 < ((i : ℝ) + 2) ^ 2 / 8 := by positivity
      linarith
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hD_pos.le]
    calc
      Real.sqrt ((n i * k i : ℕ) : ℝ) ≤ 2 * ((i : ℝ) + 2) := hsqrt_le
      _ = 16 * ((i : ℝ) + 2) / 8 := by ring
      _ ≤ (c * ((i : ℝ) + 2)) * ((i : ℝ) + 2) / 8 := by gcongr
      _ = c * (((i : ℝ) + 2) ^ 2 / 8) := by ring
      _ ≤ c * plantedSectionOneDenom (n i) (k i) (p i) (q i) :=
        mul_le_mul_of_nonneg_left hD_ge hc.le
  · intro i
    dsimp [n, p, q]
    push_cast
    linarith

/-- Scaled complete-graph edge weight `w_n(u, v) = 1 / 2` for distinct `u, v : Fin n` and `0` on
the diagonal. -/
noncomputable def scaledCompleteWeight (n : ℕ) (u v : Fin n) : ℝ :=
  if u = v then 0 else 1 / 2

/-- Definitional expansion of `scaledCompleteWeight`. -/
theorem scaledCompleteWeight_def (n : ℕ) (u v : Fin n) :
    scaledCompleteWeight n u v = if u = v then 0 else 1 / 2 := by
  rfl

/-- Regular degree sequence `d_n = 0` for `n ≤ 1` and `(n - 1) / 2` for `n ≥ 2` of
`scaledCompleteWeight n`. -/
noncomputable def scaledCompleteDeg (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else ((n : ℝ) - 1) / 2

/-- Definitional expansion of `scaledCompleteDeg`. -/
theorem scaledCompleteDeg_def (n : ℕ) :
    scaledCompleteDeg n = if n ≤ 1 then 0 else ((n : ℝ) - 1) / 2 := by
  rfl

/-- Second-eigenvalue parameter `λ_n = 0` for `n ≤ 1` and `1 / 2` for `n ≥ 2` of
`scaledCompleteWeight n`. -/
noncomputable def scaledCompleteLam (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else 1 / 2

/-- Definitional expansion of `scaledCompleteLam`. -/
theorem scaledCompleteLam_def (n : ℕ) :
    scaledCompleteLam n = if n ≤ 1 then 0 else 1 / 2 := by
  rfl

/-- For every `n : ℕ` (including `n = 0` and `n = 1`), `scaledCompleteWeight n` is an
`(n, scaledCompleteDeg n, scaledCompleteLam n)`-weighted graph. -/
theorem isNDLambdaGraph_scaledCompleteWeight (n : ℕ) :
    IsNDLambdaGraph (scaledCompleteWeight n) n (scaledCompleteDeg n) (scaledCompleteLam n) := by
  have hgw : IsGraphWeight (scaledCompleteWeight n) :=
    ⟨fun u v ↦ by rw [scaledCompleteWeight_def]; split_ifs <;> norm_num,
      fun u v ↦ by simp [scaledCompleteWeight_def, eq_comm],
      fun u ↦ by simp [scaledCompleteWeight_def],
      fun _ ↦ Summable.of_finite⟩
  rw [isNDLambdaGraph_def]
  refine ⟨hgw, Fintype.card_fin n, ?_, ?_, ?_⟩
  · intro v
    rw [weightedDegree_eq_sum, scaledCompleteDeg_def]
    by_cases hn1 : n ≤ 1
    · simp only [hn1, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have huv : v = u := Fin.ext (by omega)
      simp [scaledCompleteWeight_def, huv]
    · simp only [hn1, ↓reduceIte]
      have hvn : (∑ u : Fin n, scaledCompleteWeight n v u) =
          ∑ u ∈ Finset.univ.erase v, (1 / 2 : ℝ) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), scaledCompleteWeight_def]
        simp only [↓reduceIte, add_zero]
        exact Finset.sum_congr rfl fun u hu ↦ by
          simp [scaledCompleteWeight_def, (Finset.ne_of_mem_erase hu).symm]
      rw [hvn, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      ring
  · rw [scaledCompleteLam_def]; split_ifs <;> norm_num
  · rw [secondEigenvalue_def, scaledCompleteLam_def]
    split_ifs with hcard hn1
    · rw [Fintype.card_fin] at hcard; omega
    · rw [Fintype.card_fin] at hcard
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hn_ge1 : 1 ≤ n := by omega
      let e : Fin n ≃ Fin (1 * n) := finCongr (one_mul n).symm
      have hre : weightMatrix (scaledCompleteWeight n) =
          Matrix.reindex e.symm e.symm
            (weightMatrix (plantedExpectedWeight 1 n 0 (1 / 2))) := by
        ext u v
        simp only [weightMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, scaledCompleteWeight_def, plantedExpectedWeight_def, e]
        by_cases huv : u = v
        · simp [huv]
        · simp [huv, Fin.val_injective.ne huv]
      have hchar : (weightMatrix (scaledCompleteWeight n)).charpoly =
          (X - C (((n : ℝ) - 1) / 2)) * (X - C (-(1 / 2 : ℝ))) ^ (n - 1) := by
        rw [hre, Matrix.charpoly_reindex,
          charpoly_plantedExpectedWeight (le_refl 1) hn_ge1 0 (1 / 2)]
        have hdeg : plantedExpectedDeg 1 n 0 (1 / 2) = ((n : ℝ) - 1) / 2 := by
          rw [plantedExpectedDeg_def]; ring
        have hm1 : 1 * n - n = 0 := by omega
        rw [hdeg, hm1, pow_zero, mul_one]
        norm_num
      let hw := hgw.isSymmWeight
      have hroots := (isHermitian_weightMatrix hw).roots_charpoly_eq_eigenvalues₀
      change (weightMatrix (scaledCompleteWeight n)).charpoly.roots =
          Multiset.map (isHermitian_weightMatrix hw).eigenvalues₀ Finset.univ.val at hroots
      rw [← spectrum_def hw, hchar] at hroots
      have h1 : (X - C (((n : ℝ) - 1) / 2)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
      have h2 : (X - C (-(1 / 2 : ℝ))) ^ (n - 1) ≠ 0 :=
        pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
      rw [Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
        Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton] at hroots
      have hdeg_reg : ∀ v : Fin n, weightedDegree (scaledCompleteWeight n) v =
          ((n : ℝ) - 1) / 2 := fun v ↦ by
        rw [weightedDegree_eq_sum]
        have hvn : (∑ u : Fin n, scaledCompleteWeight n v u) =
            ∑ u ∈ Finset.univ.erase v, (1 / 2 : ℝ) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), scaledCompleteWeight_def]
          simp only [↓reduceIte, add_zero]
          exact Finset.sum_congr rfl fun u hu ↦ by
            simp [scaledCompleteWeight_def, (Finset.ne_of_mem_erase hu).symm]
        rw [hvn, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin,
          nsmul_eq_mul, Nat.cast_sub hn_ge1, Nat.cast_one]
        ring
      have hne_top : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      let j₀ : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos⟩
      have hcons : Finset.univ.val = j₀ ::ₘ (Finset.univ.erase j₀).val :=
        (Multiset.cons_erase (Finset.mem_univ j₀)).symm
      have hspec0 : spectrum hw j₀ = ((n : ℝ) - 1) / 2 :=
        spectrum_zero_eq_of_isRegularWeight (hreg := ⟨hw, hdeg_reg⟩)
      have hnontriv : Multiset.map (spectrum hw) (Finset.univ.erase j₀).val =
          Multiset.replicate (n - 1) (-(1 / 2 : ℝ)) := by
        have hfull := hroots.symm
        rw [hcons, Multiset.map_cons, hspec0, show ({((n : ℝ) - 1) / 2} : Multiset ℝ) +
            Multiset.replicate (n - 1) (-(1 / 2 : ℝ)) =
            (((n : ℝ) - 1) / 2) ::ₘ Multiset.replicate (n - 1) (-(1 / 2 : ℝ)) by simp] at hfull
        exact Multiset.cons_inj_right _ |>.mp hfull
      have hj_ne : j ≠ j₀ := fun h ↦ by
        have hpos := (Finset.mem_filter.mp hj).2
        rw [h] at hpos
        exact lt_irrefl 0 hpos
      have hj_mem : spectrum hw j ∈ Multiset.map (spectrum hw) (Finset.univ.erase j₀).val :=
        Multiset.mem_map_of_mem _ (Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩)
      rw [hnontriv] at hj_mem
      rw [Multiset.eq_of_mem_replicate hj_mem, abs_neg, abs_of_nonneg (by norm_num)]
    · rfl
    · rw [Fintype.card_fin] at hcard; omega

/-- Concrete intended-domain witness jointly satisfying all hypotheses of the weighted-graph to
random-graph modularity transfer theorem across every `n : ℕ` (including `n = 0` and `n = 1`). -/
theorem exists_ndLambda_seq_joint_hypotheses :
    ∃ (w : ∀ n : ℕ, Fin n → Fin n → ℝ) (d lam : ℕ → ℝ),
      (∀ n, IsNDLambdaGraph (w n) n (d n) (lam n)) ∧
      (∀ n u v, w n u v ≤ 1) ∧
      ((fun n : ℕ ↦ Real.sqrt (n : ℝ)) =o[atTop] d) ∧
      Tendsto (fun n ↦ d n / Real.sqrt (n : ℝ)) atTop atTop ∧
      limsup (fun n ↦ ((lam n / d n : ℝ) : EReal)) atTop < 1 := by
  refine ⟨scaledCompleteWeight, scaledCompleteDeg, scaledCompleteLam,
    isNDLambdaGraph_scaledCompleteWeight, fun n u v ↦ ?_, ?_, ?_, ?_⟩
  · rw [scaledCompleteWeight_def]; split_ifs <;> norm_num
  · rw [isLittleO_iff]
    intro c hc
    obtain ⟨M, hM⟩ := exists_nat_gt ((4 / c) ^ 2)
    filter_upwards [eventually_ge_atTop (max M 2)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_right M 2) hn
    have hnM : M ≤ n := le_trans (le_max_left M 2) hn
    have hnot1 : ¬ n ≤ 1 := by omega
    have hdeg_eq : scaledCompleteDeg n = ((n : ℝ) - 1) / 2 := by
      rw [scaledCompleteDeg_def, ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim]
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hdeg_pos : 0 < scaledCompleteDeg n := by rw [hdeg_eq]; linarith
    have hdeg_ge : (n : ℝ) / 4 ≤ scaledCompleteDeg n := by rw [hdeg_eq]; linarith
    have hc_mul : 4 ≤ c * Real.sqrt (n : ℝ) := by
      have hsq : (4 / c) ^ 2 ≤ (n : ℝ) := le_trans hM.le (by exact_mod_cast hnM)
      have h1 : 4 / c ≤ Real.sqrt (n : ℝ) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      have h2 := mul_le_mul_of_nonneg_left h1 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at h2
    have hbound : Real.sqrt (n : ℝ) ≤ c * scaledCompleteDeg n := by
      calc
        Real.sqrt (n : ℝ) = 4 * Real.sqrt (n : ℝ) / 4 := by ring
        _ ≤ (c * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) / 4 := by gcongr
        _ = c * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) / 4) := by ring
        _ = c * ((n : ℝ) / 4) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
        _ ≤ c * scaledCompleteDeg n := mul_le_mul_of_nonneg_left hdeg_ge hc.le
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hdeg_pos.le]
    exact hbound
  · rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨M, hM⟩ := exists_nat_gt ((4 * max b 0) ^ 2)
    refine ⟨max M 2, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right M 2) hn
    have hnM : M ≤ n := le_trans (le_max_left M 2) hn
    have hnot1 : ¬ n ≤ 1 := by omega
    have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hdeg_ge : (n : ℝ) / 4 ≤ scaledCompleteDeg n := by
      rw [scaledCompleteDeg_def, ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim]; linarith
    have hb_le : max b 0 ≤ Real.sqrt (n : ℝ) / 4 := by
      have hsq : (4 * max b 0) ^ 2 ≤ (n : ℝ) := le_trans hM.le (by exact_mod_cast hnM)
      have h1 : 4 * max b 0 ≤ Real.sqrt (n : ℝ) :=
        (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      linarith
    calc
      b ≤ max b 0 := le_max_left b 0
      _ ≤ Real.sqrt (n : ℝ) / 4 := hb_le
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) / 4) / Real.sqrt (n : ℝ) := by
            field_simp [hsqrt_pos.ne']
      _ = ((n : ℝ) / 4) / Real.sqrt (n : ℝ) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
      _ ≤ scaledCompleteDeg n / Real.sqrt (n : ℝ) :=
            div_le_div_of_nonneg_right hdeg_ge hsqrt_pos.le
  · have hev : ∀ᶠ n in atTop,
        ((scaledCompleteLam n / scaledCompleteDeg n : ℝ) : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 3] with n hn3
      have hnot1 : ¬ n ≤ 1 := by omega
      simp only [scaledCompleteLam_def, scaledCompleteDeg_def,
        ite_eq_right_iff.mpr fun h ↦ (hnot1 h).elim]
      have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hrat : (1 / 2 : ℝ) / (((n : ℝ) - 1) / 2) ≤ 1 / 2 := by
        rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [div_le_iff₀ (by linarith)]
        linarith
      exact EReal.coe_le_coe_iff.mpr hrat
    refine (limsup_le_of_le (by isBoundedDefault) hev).trans_lt ?_
    exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)

end JointNonVacuity

end Papers.arxiv_2609_07896
