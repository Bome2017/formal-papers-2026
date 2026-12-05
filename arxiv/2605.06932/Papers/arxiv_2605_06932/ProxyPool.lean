module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tushin Mallick, Ashish Kundu, Ramana
   Kompella, "Aquaman: A Transparent Proxy Architecture for Quantum Resilient Key
   Establishment", arXiv:2605.06932, https://arxiv.org/abs/2605.06932. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2605_06932.CapacityModel

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Formalization of Proxy-Pool Anonymity

This module formalizes the proxy-pool anonymity analysis from Section 5.2
(`\label{sec:pool-formal}`, `main.tex:736-824`) of *Aquaman: A Transparent Proxy Architecture
for Quantum Resilient Key Establishment* (`arXiv:2605.06932`).

## Main definitions

* `Papers.arxiv_2605_06932.truncGeomWeight`, `truncGeomHopPMF`, and `truncGeomExpectation`:
  truncated geometric hop count on `{1, ..., hMax}` with forwarding probability `q ∈ [0, 1]` and
  expected hop count (`main.tex:754-756`).
* `Papers.arxiv_2605_06932.uniformPathPMF`, `poolRoutePMF`, `routeEntry`, `routeExit`, and
  `poolExitPMF`: the uniform entry / uniform forwarding proxy-pool routing process
  (`main.tex:748-754`).
* `Papers.arxiv_2605_06932.distinctStepPMF`, `noSelfLoopPathPMF`, and `noSelfLoopEndpointPMF`:
  the distinct-successor (no-self-loop) proxy-pool Markov chain on a pool of size `P ≥ 2`,
  formalizing the large-`P` approximation remark in Claim 3 (`main.tex:791-796`).
* `Papers.arxiv_2605_06932.recoveryOutcomePMF`, `combinedExperimentPMF`, and
  `capacityCombinedExperimentPMF`: product distributions coupling an independent multi-path
  key-recovery outcome (including the Section 5.4 capacity model) with proxy-pool routing
  (`main.tex:800-810`).

## Main results

* `truncGeomExpectation_eq_geom_sum`, `truncGeomExpectation_eq_div`, and
  `truncGeomExpectation_le_min`: exact truncated geometric expectation and the paper's bound
  `E[h] ≤ min (1 / (1 - q)) hMax` (`main.tex:755-756`).
* `uniformPathPMF_eq_uniformOfFintype`, `poolExitPMF_eq_uniform`,
  `qkms_anonymity_posterior_eq_prior`, and `qkms_anonymity_statisticallyClose`: **Claim 1**
  (anonymity from the QKMS, `main.tex:768-775`), proving the exit node is uniformly distributed
  and independent of client identity (posterior equals prior; zero statistical distance).
* `pathTracingProb_eq` and `tendsto_pathTracingProb_zero`: **Claim 2** (path-tracing bound,
  `main.tex:777-786`), proving `Pr[path ⊆ S] = (a / P) ^ h` and exponential decay as `h → ∞`.
* `entryExitPair_eq_uniform` and `entryExitCorrelation_eq`: **Claim 3** (entry-exit correlation
  bound, `main.tex:788-798`), proving `Pr[e ∈ S ∧ x ∈ S] = (a / P) ^ 2` for `h ≥ 2` under
  independent uniform hops.
* `noSelfLoopPathPMF_exit_eq_uniform`, `noSelfLoop_entryExitCorrelation_eq`, and
  `noSelfLoop_entryExitCorrelation_error`: exact analysis of the distinct-successor walk on
  `P` proxies (`P ≥ 2`), proving uniform exit anonymity and the explicit error bound
  `|Pr[e ∈ S ∧ x ∈ S] - (a / P) ^ 2| ≤ 1 / (4 * (P - 1) ^ t)` vanishing as `P → ∞`.
* `combinedExperiment_fst_eq`, `combinedExperiment_snd_eq`, `combinedExperiment_joint_event`,
  and `combinedExperiment_capacityModel_marginal`: orthogonality of secrecy and metadata
  privacy ("What the pool does not buy", `main.tex:800-810`).
-/

public section

namespace Papers.arxiv_2605_06932

open scoped BigOperators NNReal ENNReal
open Filter Topology

/-! ### Truncated geometric hop count (`main.tex:754-756`) -/

/-- Pointwise `ℝ≥0` probability weight of the truncated geometric hop count on `Fin hMax`, where
`k : Fin hMax` represents `k.val + 1 ∈ {1, ..., hMax}` proxies visited along the request path
(`main.tex:754-756`). -/
def truncGeomWeight (hMax : ℕ) (q : ℝ≥0) (k : Fin hMax) : ℝ≥0 :=
  if k.val + 1 = hMax then q ^ k.val else q ^ k.val * (1 - q)

private lemma sum_truncGeomWeight (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) :
    ∑ k : Fin hMax, truncGeomWeight hMax q k = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hhMax.ne'
  induction m with
  | zero =>
    simp [truncGeomWeight]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : truncGeomWeight (m + 2) q (Fin.last (m + 1)) = q ^ (m + 1) := by
      simp [truncGeomWeight]
    rw [hlast]
    have hih := ih (Nat.succ_pos m)
    rw [Fin.sum_univ_castSucc] at hih
    have hlast_ih : truncGeomWeight (m + 1) q (Fin.last m) = q ^ m := by
      simp [truncGeomWeight]
    rw [hlast_ih] at hih
    have hsplit : ∑ i : Fin (m + 1), truncGeomWeight (m + 2) q i.castSucc =
        (∑ i : Fin m, truncGeomWeight (m + 1) q i.castSucc) + q ^ m * (1 - q) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : i.val ≠ m + 1 := by omega
        have h2 : i.val ≠ m := by omega
        simp [truncGeomWeight, h1, h2]
      · simp [truncGeomWeight]
    rw [hsplit, add_assoc]
    have hmerge : q ^ m * (1 - q) + q ^ (m + 1) = q ^ m := by
      rw [pow_succ, ← mul_add, tsub_add_cancel_of_le hq, mul_one]
    rw [hmerge]
    exact hih

/-- Truncated geometric distribution on `Fin hMax` (hop count `h = k.val + 1 ∈ {1, ..., hMax}`)
for forwarding probability `q ∈ [0, 1]` and hop cap `hMax ≥ 1` (`main.tex:754-756`). -/
noncomputable def truncGeomHopPMF (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) :
    PMF (Fin hMax) :=
  PMF.ofFintype (fun k : Fin hMax ↦ (truncGeomWeight hMax q k : ℝ≥0∞)) <| by
    have hcoe : (∑ a : Fin hMax, (truncGeomWeight hMax q a : ℝ≥0∞)) =
        ((∑ a : Fin hMax, truncGeomWeight hMax q a : ℝ≥0) : ℝ≥0∞) := by
      simp
    rw [hcoe, sum_truncGeomWeight hMax hhMax q hq, ENNReal.coe_one]

/-- Pointwise evaluation of `truncGeomHopPMF`. -/
theorem truncGeomHopPMF_apply (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1)
    (k : Fin hMax) :
    truncGeomHopPMF hMax hhMax q hq k = (truncGeomWeight hMax q k : ℝ≥0∞) :=
  PMF.ofFintype_apply _ k

/-- Expected number of hops `E[h]` under the truncated geometric distribution
`truncGeomHopPMF hMax hhMax q hq` (`main.tex:755-756`). -/
noncomputable def truncGeomExpectation (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) :
    ℝ :=
  ∑ k : Fin hMax, (truncGeomHopPMF hMax hhMax q hq k).toReal * ((k.val + 1 : ℕ) : ℝ)

/-- Exact finite geometric sum formula `E[h] = ∑_{j=0}^{hMax-1} q ^ j` (`main.tex:755-756`). -/
theorem truncGeomExpectation_eq_geom_sum (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) :
    truncGeomExpectation hMax hhMax q hq = ∑ j ∈ Finset.range hMax, (q : ℝ) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hhMax.ne'
  induction m with
  | zero =>
    simp [truncGeomExpectation, truncGeomHopPMF_apply, truncGeomWeight]
  | succ m ih =>
    unfold truncGeomExpectation
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    have hih := ih (Nat.succ_pos m)
    unfold truncGeomExpectation at hih
    rw [Fin.sum_univ_castSucc] at hih
    have hq_sub : ((1 - q : ℝ≥0) : ℝ) = 1 - (q : ℝ) := NNReal.coe_sub hq
    have hlast : (truncGeomHopPMF (m + 2) hhMax q hq (Fin.last (m + 1))).toReal *
        (((Fin.last (m + 1)).val + 1 : ℕ) : ℝ) = (q : ℝ) ^ (m + 1) * ((m + 2 : ℕ) : ℝ) := by
      simp only [truncGeomHopPMF_apply, truncGeomWeight, Fin.val_last, ↓reduceIte,
        ENNReal.coe_toReal, NNReal.coe_pow]
    have hlast_ih : (truncGeomHopPMF (m + 1) (Nat.succ_pos m) q hq (Fin.last m)).toReal *
        (((Fin.last m).val + 1 : ℕ) : ℝ) = (q : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) := by
      simp only [truncGeomHopPMF_apply, truncGeomWeight, Fin.val_last, ↓reduceIte,
        ENNReal.coe_toReal, NNReal.coe_pow]
    rw [hlast]
    rw [hlast_ih] at hih
    have hsplit : ∑ i : Fin (m + 1),
          (truncGeomHopPMF (m + 2) hhMax q hq i.castSucc).toReal *
            ((i.castSucc.val + 1 : ℕ) : ℝ) =
        (∑ i : Fin m,
          (truncGeomHopPMF (m + 1) (Nat.succ_pos m) q hq i.castSucc).toReal *
            ((i.castSucc.val + 1 : ℕ) : ℝ)) +
        ((q : ℝ) ^ m * (1 - (q : ℝ))) * ((m + 1 : ℕ) : ℝ) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 : i.val ≠ m + 1 := by omega
        have h2 : i.val ≠ m := by omega
        simp [truncGeomHopPMF_apply, truncGeomWeight, h1, h2]
      · have hne : m + 1 ≠ m + 2 := by omega
        simp only [truncGeomHopPMF_apply, truncGeomWeight, Fin.val_castSucc, Fin.val_last,
          hne, ↓reduceIte, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_pow, hq_sub]
    rw [hsplit, add_assoc]
    have hmerge : ((q : ℝ) ^ m * (1 - (q : ℝ))) * ((m + 1 : ℕ) : ℝ) +
        (q : ℝ) ^ (m + 1) * ((m + 2 : ℕ) : ℝ) =
        (q : ℝ) ^ m * ((m + 1 : ℕ) : ℝ) + (q : ℝ) ^ (m + 1) := by
      push_cast
      ring
    rw [hmerge, ← add_assoc, hih]

/-- Closed-form expectation `E[h] = (1 - q ^ hMax) / (1 - q)` when `q < 1` (`main.tex:755-756`). -/
theorem truncGeomExpectation_eq_div (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q < 1) :
    truncGeomExpectation hMax hhMax q hq.le = (1 - (q : ℝ) ^ hMax) / (1 - (q : ℝ)) := by
  rw [truncGeomExpectation_eq_geom_sum, geom_sum_eq (ne_of_lt (show (q : ℝ) < 1 from hq))]
  have hne : (1 : ℝ) - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (show (q : ℝ) < 1 from hq))
  have hne' : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt (show (q : ℝ) < 1 from hq))
  field_simp
  ring

/-- **Truncated geometric expectation bound** (`main.tex:755-756`): for forwarding probability
`q < 1` and hop cap `hMax ≥ 1`, `E[h] ≤ min (1 / (1 - q)) hMax`. -/
theorem truncGeomExpectation_le_min (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q < 1) :
    truncGeomExpectation hMax hhMax q hq.le ≤ min (1 / (1 - (q : ℝ))) (hMax : ℝ) := by
  refine le_min ?_ ?_
  · rw [truncGeomExpectation_eq_div hMax hhMax q hq]
    have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg q.coe_nonneg hMax]) h1q.le
  · rw [truncGeomExpectation_eq_geom_sum]
    have hle1 : ∀ j ∈ Finset.range hMax, (q : ℝ) ^ j ≤ 1 :=
      fun j _ ↦ pow_le_one₀ q.coe_nonneg (show (q : ℝ) ≤ 1 from hq.le)
    calc ∑ j ∈ Finset.range hMax, (q : ℝ) ^ j
        ≤ ∑ _j ∈ Finset.range hMax, (1 : ℝ) := Finset.sum_le_sum hle1
      _ = (hMax : ℝ) := by simp

/-! ### Uniform proxy-pool routing model (`main.tex:748-754`) -/

/-- Iterative uniform proxy-pool path distribution on `Fin h → P`: starts from the empty path
and appends each hop independently from `Cslib.Probability.PMF.uniformOfFintype P`
(`main.tex:749-753`). -/
noncomputable def uniformPathPMF (P : Type*) [Fintype P] [Nonempty P] :
    (h : ℕ) → PMF (Fin h → P)
  | 0 => PMF.pure Fin.elim0
  | h + 1 =>
    (uniformPathPMF P h).bind fun p ↦
      (Cslib.Probability.PMF.uniformOfFintype P).map (Fin.snoc p)

/-- The iterative uniform forwarding process `uniformPathPMF P h` equals the uniform product
distribution `Cslib.Probability.PMF.uniformOfFintype (Fin h → P)`. -/
theorem uniformPathPMF_eq_uniformOfFintype (P : Type*) [Fintype P] [Nonempty P] (h : ℕ) :
    uniformPathPMF P h = Cslib.Probability.PMF.uniformOfFintype (Fin h → P) := by
  induction h with
  | zero =>
    ext f
    have hf : f = Fin.elim0 := Subsingleton.elim f Fin.elim0
    subst hf
    simp [uniformPathPMF, Cslib.Probability.PMF.uniformOfFintype_apply]
  | succ h ih =>
    simp only [uniformPathPMF, ih]
    let e : (Fin h → P) × P ≃ (Fin (h + 1) → P) :=
      { toFun := fun x ↦ Fin.snoc x.1 x.2
        invFun := fun q ↦ (Fin.init q, q (Fin.last h))
        left_inv := fun ⟨p, v⟩ ↦ by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun q ↦ Fin.snoc_init_self q }
    have hbind := Cslib.Probability.PMF.uniformOfFintype_bind_map
      (α := Fin h → P) (β := P) (γ := Fin (h + 1) → P) (fun p v ↦ Fin.snoc p v)
    rw [hbind]
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e

/-- Entry proxy `e = r.2 0` of a variable-length proxy-pool route (`main.tex:750`). -/
def routeEntry {P : Type*} {hMax : ℕ} (r : Σ k : Fin hMax, Fin (k.val + 1) → P) : P :=
  r.2 ⟨0, Nat.succ_pos _⟩

/-- Exit proxy `x = r.2 (Fin.last r.1.val)` of a variable-length proxy-pool route
(`main.tex:718-719`). -/
def routeExit {P : Type*} {hMax : ℕ} (r : Σ k : Fin hMax, Fin (k.val + 1) → P) : P :=
  r.2 (Fin.last r.1.val)

/-- Full variable-length proxy-pool route distribution: sample hop count `k` from
`truncGeomHopPMF hMax hhMax q hq`, then sample a path of length `k.val + 1` from
`uniformPathPMF P (k.val + 1)` (`main.tex:748-756`). -/
noncomputable def poolRoutePMF (P : Type*) [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) :
    PMF (Σ k : Fin hMax, Fin (k.val + 1) → P) :=
  (truncGeomHopPMF hMax hhMax q hq).bind fun k ↦
    (uniformPathPMF P (k.val + 1)).map fun p ↦ ⟨k, p⟩

/-- Marginal distribution of the exit proxy observed by the QKMS (`main.tex:768-775`). -/
noncomputable def poolExitPMF (P : Type*) [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) : PMF P :=
  (poolRoutePMF P hMax hhMax q hq).map routeExit

/-! ### Claim 1: Anonymity from the QKMS (`main.tex:768-775`) -/

/-- Every coordinate `i : Fin h` of a uniform proxy path is uniformly distributed on `P`. -/
theorem uniformPathPMF_map_coord (P : Type*) [Fintype P] [Nonempty P] {h : ℕ} (i : Fin h) :
    (uniformPathPMF P h).map (fun p ↦ p i) = Cslib.Probability.PMF.uniformOfFintype P := by
  classical
  rw [uniformPathPMF_eq_uniformOfFintype]
  let emb : Fin 1 ↪ Fin h := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  have h1 := Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := P) emb
  have h2 := Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) P)
  calc (Cslib.Probability.PMF.uniformOfFintype (Fin h → P)).map (fun p ↦ p i)
      = ((Cslib.Probability.PMF.uniformOfFintype (Fin h → P)).map (fun p j ↦ p (emb j))).map
          (Equiv.funUnique (Fin 1) P) := by
            rw [PMF.map_comp]
            rfl
    _ = (Cslib.Probability.PMF.uniformOfFintype (Fin 1 → P)).map (Equiv.funUnique (Fin 1) P) := by
            rw [h1]
    _ = Cslib.Probability.PMF.uniformOfFintype P := h2

/-- **Claim 1 (uniform exit distribution)** (`main.tex:768-775`): under uniform entry and
uniform forwarding with any hop cap `hMax ≥ 1` and forwarding probability `q ∈ [0, 1]`, the
exit proxy `x` observed by the QKMS is uniformly distributed on the pool `P`. -/
theorem poolExitPMF_eq_uniform (P : Type*) [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) :
    poolExitPMF P hMax hhMax q hq = Cslib.Probability.PMF.uniformOfFintype P := by
  unfold poolExitPMF poolRoutePMF
  rw [PMF.map_bind]
  ext x
  refine Cslib.Probability.PMF.bind_apply_of_forall _ fun k ↦ ?_
  rw [PMF.map_comp]
  change ((uniformPathPMF P (k.val + 1)).map (fun p ↦ p (Fin.last k.val))) x = _
  rw [uniformPathPMF_map_coord]

/-- **Claim 1 (Bayesian anonymity from the QKMS)** (`main.tex:768-775`): for any client type
`Client` sharing pool `P` with prior `prior : PMF Client`, observing any exit proxy `x ∈ P`
leaves the QKMS's posterior over clients identical to the prior. -/
theorem qkms_anonymity_posterior_eq_prior {Client P : Type*} [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1)
    (prior : PMF Client) (x : P) :
    ∃ hx : x ∈ (prior.bind (fun _ : Client ↦ poolExitPMF P hMax hhMax q hq)).support,
      Cslib.Probability.PMF.posteriorDist prior
        (fun _ : Client ↦ poolExitPMF P hMax hhMax q hq) x hx = prior := by
  let exitOfClient : Client → PMF P := fun _ ↦ poolExitPMF P hMax hhMax q hq
  have hx : x ∈ (prior.bind exitOfClient).support := by
    rw [PMF.mem_support_iff]
    have hconst : (prior.bind exitOfClient) x =
        Cslib.Probability.PMF.uniformOfFintype P x := by
      refine Cslib.Probability.PMF.bind_apply_of_forall prior fun _ ↦ ?_
      exact congrArg (· x) (poolExitPMF_eq_uniform P hMax hhMax q hq)
    rw [hconst, Cslib.Probability.PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  refine ⟨hx, ?_⟩
  exact Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist prior exitOfClient
    (fun _ _ ↦ rfl) x hx

/-- **Claim 1 (zero statistical distance between clients)** (`main.tex:768-775`): any two clients
sharing pool `P` induce identically distributed exit views (`StatisticallyClose ... 0`). -/
theorem qkms_anonymity_statisticallyClose {Client P : Type*} [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) (c₁ c₂ : Client) :
    Cslib.Probability.PMF.StatisticallyClose
      ((fun _ : Client ↦ poolExitPMF P hMax hhMax q hq) c₁)
      ((fun _ : Client ↦ poolExitPMF P hMax hhMax q hq) c₂) 0 :=
  Cslib.Probability.PMF.StatisticallyClose.refl _

/-! ### Claim 2: Path-tracing bound (`main.tex:777-786`) -/

/-- **Claim 2 (path-tracing bound)** (`main.tex:777-786`): for an adversary surveilling a fixed
subset `S ⊆ P` of cardinality `a = S.card`, the probability that every hop along a length-`h`
uniform proxy path lies in `S` equals `(a / P) ^ h`. -/
theorem pathTracingProb_eq (P : Type*) [Fintype P] [Nonempty P] (S : Finset P) (h : ℕ) :
    ((uniformPathPMF P h).toOuterMeasure {p | ∀ i : Fin h, p i ∈ S}).toReal =
      ((S.card : ℝ) / (Fintype.card P : ℝ)) ^ h := by
  classical
  rw [uniformPathPMF_eq_uniformOfFintype,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilter : (Finset.univ.filter (fun p : Fin h → P ↦ ∀ i : Fin h, p i ∈ S)) =
      Fintype.piFinset (fun _ : Fin h ↦ S) := by
    ext p
    simp [Fintype.mem_piFinset]
  have hcard : (Finset.univ.filter (fun p : Fin h → P ↦ ∀ i : Fin h, p i ∈ S)).card =
      S.card ^ h := by
    rw [hfilter, Fintype.card_piFinset]
    simp
  have htot : Fintype.card (Fin h → P) = (Fintype.card P) ^ h := by
    simp
  change ((Finset.univ.filter (fun p : Fin h → P ↦ ∀ i : Fin h, p i ∈ S)).card : ℝ) /
      (Fintype.card (Fin h → P) : ℝ) = _
  rw [hcard, htot, Nat.cast_pow, Nat.cast_pow, div_pow]

/-- Exponential decay of the path-tracing probability (`main.tex:785-786`): whenever the
surveilled subset `S` is strictly smaller than the pool `P`, `Pr[path ⊆ S] → 0` as `h → ∞`. -/
theorem tendsto_pathTracingProb_zero (P : Type*) [Fintype P] [Nonempty P]
    {S : Finset P} (hS : S.card < Fintype.card P) :
    Tendsto (fun h : ℕ ↦
      ((uniformPathPMF P h).toOuterMeasure {p | ∀ i : Fin h, p i ∈ S}).toReal)
      atTop (𝓝 0) := by
  simp_rw [pathTracingProb_eq]
  refine tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  exact (div_lt_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr (Nat.cast_lt.mpr hS)

/-! ### Claim 3: Entry-exit correlation bound (`main.tex:788-798`) -/

/-- Under uniform independent hops of length `h ≥ 2`, the entry-exit pair `(e, x)` is uniformly
distributed on `P × P` (`main.tex:791-793`). -/
theorem entryExitPair_eq_uniform (P : Type*) [Fintype P] [Nonempty P] {h : ℕ} (hh : 2 ≤ h) :
    (uniformPathPMF P h).map (fun p ↦ (p ⟨0, by omega⟩, p ⟨h - 1, by omega⟩)) =
      Cslib.Probability.PMF.uniformOfFintype (P × P) := by
  classical
  rw [uniformPathPMF_eq_uniformOfFintype]
  let idx : Fin 2 → Fin h := fun j ↦ if j.val = 0 then ⟨0, by omega⟩ else ⟨h - 1, by omega⟩
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      have hv := congrArg Fin.val hab
      dsimp only [idx] at hv
      norm_num at hv
      omega
    · exfalso
      have hv := congrArg Fin.val hab
      dsimp only [idx] at hv
      norm_num at hv
      omega
    · rfl
  let emb : Fin 2 ↪ Fin h := ⟨idx, hidx_inj⟩
  have h1 := Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := P) emb
  have h2 := Cslib.Probability.PMF.uniformOfFintype_map_equiv (finTwoArrowEquiv P)
  calc (Cslib.Probability.PMF.uniformOfFintype (Fin h → P)).map
        (fun p ↦ (p ⟨0, by omega⟩, p ⟨h - 1, by omega⟩))
      = ((Cslib.Probability.PMF.uniformOfFintype (Fin h → P)).map (fun p j ↦ p (emb j))).map
          (finTwoArrowEquiv P) := by
            rw [PMF.map_comp]
            rfl
    _ = (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → P)).map (finTwoArrowEquiv P) := by
            rw [h1]
    _ = Cslib.Probability.PMF.uniformOfFintype (P × P) := h2

/-- **Claim 3 (exact entry-exit correlation under independent uniform hops)**
(`main.tex:788-798`): for path length `h ≥ 2` and surveilled subset `S ⊆ P` of size `a = S.card`,
`Pr[e ∈ S ∧ x ∈ S] = (a / P) ^ 2`. -/
theorem entryExitCorrelation_eq (P : Type*) [Fintype P] [Nonempty P]
    (S : Finset P) {h : ℕ} (hh : 2 ≤ h) :
    ((uniformPathPMF P h).toOuterMeasure
        {p | p ⟨0, by omega⟩ ∈ S ∧ p ⟨h - 1, by omega⟩ ∈ S}).toReal =
      ((S.card : ℝ) / (Fintype.card P : ℝ)) ^ 2 := by
  classical
  let proj : (Fin h → P) → P × P := fun p ↦ (p ⟨0, by omega⟩, p ⟨h - 1, by omega⟩)
  let ev : Set (P × P) := {pair | pair.1 ∈ S ∧ pair.2 ∈ S}
  have hpre : {p : Fin h → P | p ⟨0, by omega⟩ ∈ S ∧ p ⟨h - 1, by omega⟩ ∈ S} = proj ⁻¹' ev :=
    rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, entryExitPair_eq_uniform P hh,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilter : (Finset.univ.filter (fun pair : P × P ↦ pair.1 ∈ S ∧ pair.2 ∈ S)) =
      S ×ˢ S := by
    ext ⟨a, b⟩
    simp
  change ((Finset.univ.filter (fun pair : P × P ↦ pair.1 ∈ S ∧ pair.2 ∈ S)).card : ℝ) /
      (Fintype.card (P × P) : ℝ) = _
  rw [hfilter, Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  ring

/-! ### Distinct-successor (no-self-loop) Markov chain model (`main.tex:791-796`) -/

/-- One forwarding step choosing a uniformly random distinct successor in `P \ {v}`
(defined when `2 ≤ Fintype.card P`). -/
noncomputable def distinctStepPMF (P : Type*) [Fintype P] [DecidableEq P]
    (hP : 2 ≤ Fintype.card P) (v : P) : PMF P :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.univ.erase v) <| by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega

/-- Pointwise mass of `distinctStepPMF`. -/
theorem distinctStepPMF_apply (P : Type*) [Fintype P] [DecidableEq P]
    (hP : 2 ≤ Fintype.card P) (v w : P) :
    distinctStepPMF P hP v w =
      if w = v then 0 else ((Fintype.card P - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold distinctStepPMF
  rw [Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases h : w = v
  · simp [h]
  · simp [h, Finset.card_erase_of_mem, Finset.card_univ]

/-- Non-backtracking / no-self-loop proxy-pool walk of `t` forwarding steps (`t + 1` proxies on
the path): uniform entry in `P`, then each hop forwards uniformly to `P \ {current}`. -/
noncomputable def noSelfLoopPathPMF (P : Type*) [Fintype P] [DecidableEq P]
    (hP : 2 ≤ Fintype.card P) : (t : ℕ) → PMF (Fin (t + 1) → P)
  | 0 =>
    let _ : Nonempty P := Fintype.card_pos_iff.mp (by omega)
    (Cslib.Probability.PMF.uniformOfFintype P).map (fun v _ ↦ v)
  | t + 1 =>
    (noSelfLoopPathPMF P hP t).bind fun p ↦
      (distinctStepPMF P hP (p (Fin.last t))).map (Fin.snoc p)

/-- Joint distribution of `(entry, exit)` after `t` distinct-successor forwarding steps. -/
noncomputable def noSelfLoopEndpointPMF (P : Type*) [Fintype P] [DecidableEq P]
    (hP : 2 ≤ Fintype.card P) (t : ℕ) : PMF (P × P) :=
  (noSelfLoopPathPMF P hP t).map (fun p ↦ (p 0, p (Fin.last t)))

private lemma noSelfLoopEndpointPMF_zero (P : Type*) [Fintype P] [DecidableEq P]
    (hP : 2 ≤ Fintype.card P) (e x : P) :
    ((noSelfLoopEndpointPMF P hP 0) (e, x)).toReal =
      if e = x then (Fintype.card P : ℝ)⁻¹ else 0 := by
  let _ : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  unfold noSelfLoopEndpointPMF noSelfLoopPathPMF
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  have hfun : ((fun p : Fin 1 → P ↦ (p 0, p (Fin.last 0))) ∘ fun v _ ↦ v) = fun v ↦ (v, v) := rfl
  rw [hfun]
  by_cases h : e = x
  · subst h
    rw [Finset.sum_eq_single e]
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro v _ hv
      simp [Ne.symm hv]
    · intro he
      exact absurd (Finset.mem_univ e) he
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro v _
      have hne : (e, x) ≠ (v, v) := fun heq ↦
        h ((Prod.mk.inj heq).1.trans (Prod.mk.inj heq).2.symm)
      simp [hne]

private lemma noSelfLoopEndpointPMF_succ (P : Type*) [Fintype P] [DecidableEq P]
    (hP : 2 ≤ Fintype.card P) (t : ℕ) :
    noSelfLoopEndpointPMF P hP (t + 1) =
      (noSelfLoopEndpointPMF P hP t).bind fun pair ↦
        (distinctStepPMF P hP pair.2).map fun w ↦ (pair.1, w) := by
  unfold noSelfLoopEndpointPMF
  simp only [noSelfLoopPathPMF, PMF.map_bind, PMF.bind_map]
  congr 1
  funext p
  rw [PMF.map_comp]
  dsimp only [Function.comp_apply]
  congr 1
  funext w
  simp only [Function.comp_apply, Fin.snoc_last]
  exact Prod.ext (by rw [← Fin.castSucc_zero, Fin.snoc_castSucc]) rfl

private lemma noSelfLoopEndpointPMF_apply_toReal (P : Type*) [Fintype P] [DecidableEq P]
    (hP : 2 ≤ Fintype.card P) (t : ℕ) (e x : P) :
    let α : ℝ := (Fintype.card P : ℝ)⁻¹
    let ρ : ℝ := -((Fintype.card P : ℝ) - 1)⁻¹
    ((noSelfLoopEndpointPMF P hP t) (e, x)).toReal =
      if e = x then α * (α + (1 - α) * ρ ^ t) else α * (α - α * ρ ^ t) := by
  intro α ρ
  have hPpos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPm1pos : (0 : ℝ) < (Fintype.card P : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card P : ℝ) := Nat.ofNat_le_cast.mpr hP
    linarith
  induction t generalizing e x with
  | zero =>
    rw [noSelfLoopEndpointPMF_zero]
    split_ifs <;> simp [α]
  | succ t ih =>
    rw [noSelfLoopEndpointPMF_succ, PMF.bind_apply, tsum_fintype]
    have hne_top : ∀ pair : P × P,
        noSelfLoopEndpointPMF P hP t pair *
          ((distinctStepPMF P hP pair.2).map fun w ↦ (pair.1, w)) (e, x) ≠ ⊤ := fun pair ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [ENNReal.toReal_sum (fun pair _ ↦ hne_top pair)]
    have hterm : ∀ pair : P × P,
        (noSelfLoopEndpointPMF P hP t pair *
          ((distinctStepPMF P hP pair.2).map fun w ↦ (pair.1, w)) (e, x)).toReal =
        if pair.1 = e ∧ pair.2 ≠ x then
          ((noSelfLoopEndpointPMF P hP t) pair).toReal * ((Fintype.card P : ℝ) - 1)⁻¹
        else 0 := by
      rintro ⟨u, y⟩
      rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
      dsimp only
      by_cases hu : u = e
      · subst hu
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, distinctStepPMF_apply]
          by_cases hyx : y = x
          · subst hyx
            simp
          · have hcast : ((Fintype.card P - 1 : ℕ) : ℝ) = (Fintype.card P : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            simp only [Ne.symm hyx, ne_eq, hyx, ↓reduceIte, true_and, not_false_eq_true,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, hcast]
        · intro w _ hw
          simp [Ne.symm hw]
        · intro hx
          exact absurd (Finset.mem_univ x) hx
      · rw [Finset.sum_eq_zero]
        · simp [hu]
        · intro w _
          have hne : (e, x) ≠ (u, w) := fun heq ↦ hu (Prod.mk.inj heq).1.symm
          simp [hne]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    have hsum_u : ∑ u : P, ∑ y : P,
        (if u = e ∧ y ≠ x then
          ((noSelfLoopEndpointPMF P hP t) (u, y)).toReal * ((Fintype.card P : ℝ) - 1)⁻¹
        else 0) =
        ∑ y : P, if y ≠ x then
          ((noSelfLoopEndpointPMF P hP t) (e, y)).toReal * ((Fintype.card P : ℝ) - 1)⁻¹
        else 0 := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro u _ hue
        simp [hue]
      · intro he
        exact absurd (Finset.mem_univ e) he
    rw [hsum_u]
    have hsplit : (∑ y : P, if y ≠ x then
        ((noSelfLoopEndpointPMF P hP t) (e, y)).toReal * ((Fintype.card P : ℝ) - 1)⁻¹ else 0) =
        ((∑ y : P, ((noSelfLoopEndpointPMF P hP t) (e, y)).toReal) -
          ((noSelfLoopEndpointPMF P hP t) (e, x)).toReal) * ((Fintype.card P : ℝ) - 1)⁻¹ := by
      rw [sub_mul, Finset.sum_mul,
        ← Finset.add_sum_erase Finset.univ
          (fun y ↦ ((noSelfLoopEndpointPMF P hP t) (e, y)).toReal * ((Fintype.card P : ℝ) - 1)⁻¹)
          (Finset.mem_univ x),
        add_sub_cancel_left]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      simp [hyx]
    rw [hsplit]
    have hrow : ∑ y : P, ((noSelfLoopEndpointPMF P hP t) (e, y)).toReal = α := by
      simp_rw [ih]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e)]
      simp only [↓reduceIte]
      have hoff : ∑ y ∈ Finset.univ.erase e,
          (if e = y then α * (α + (1 - α) * ρ ^ t) else α * (α - α * ρ ^ t)) =
          ((Fintype.card P : ℝ) - 1) * (α * (α - α * ρ ^ t)) := by
        have hcongr : ∑ y ∈ Finset.univ.erase e,
            (if e = y then α * (α + (1 - α) * ρ ^ t) else α * (α - α * ρ ^ t)) =
            ∑ _y ∈ Finset.univ.erase e, (α * (α - α * ρ ^ t)) := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hne : e ≠ y := Ne.symm (Finset.mem_erase.mp hy).1
          simp [hne]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hoff]
      dsimp only [α]
      field_simp
      ring
    rw [hrow, ih e x]
    split_ifs with hex
    · rw [pow_succ]
      dsimp only [α, ρ]
      field_simp
      ring
    · rw [pow_succ]
      dsimp only [α, ρ]
      field_simp
      ring

/-- **Claim 1 (no-self-loop variant)** (`main.tex:768-775`): even when proxies never forward to
themselves (`P \ {v}` transitions), the exit proxy after `t` forwarding hops remains exactly
uniform on `P`. -/
theorem noSelfLoopPathPMF_exit_eq_uniform (P : Type*) [Fintype P] [DecidableEq P] [Nonempty P]
    (hP : 2 ≤ Fintype.card P) (t : ℕ) :
    (noSelfLoopPathPMF P hP t).map (fun p ↦ p (Fin.last t)) =
      Cslib.Probability.PMF.uniformOfFintype P := by
  have hPpos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr (by omega)
  ext x
  have hcomp : (noSelfLoopPathPMF P hP t).map (fun p ↦ p (Fin.last t)) =
      (noSelfLoopEndpointPMF P hP t).map Prod.snd := by
    unfold noSelfLoopEndpointPMF
    rw [PMF.map_comp]
    rfl
  rw [hcomp, Cslib.Probability.PMF.uniformOfFintype_apply]
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega)))).mp ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · rw [Fintype.sum_prod_type]
    trans (∑ e : P, ((noSelfLoopEndpointPMF P hP t) (e, x)).toReal)
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [Ne.symm hyx]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    simp_rw [noSelfLoopEndpointPMF_apply_toReal P hP t]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [↓reduceIte]
    let α : ℝ := (Fintype.card P : ℝ)⁻¹
    let ρ : ℝ := -((Fintype.card P : ℝ) - 1)⁻¹
    have hoff : ∑ e ∈ Finset.univ.erase x,
        (if e = x then α * (α + (1 - α) * ρ ^ t) else α * (α - α * ρ ^ t)) =
        ((Fintype.card P : ℝ) - 1) * (α * (α - α * ρ ^ t)) := by
      have hcongr : ∑ e ∈ Finset.univ.erase x,
          (if e = x then α * (α + (1 - α) * ρ ^ t) else α * (α - α * ρ ^ t)) =
          ∑ _e ∈ Finset.univ.erase x, (α * (α - α * ρ ^ t)) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne : e ≠ x := (Finset.mem_erase.mp he).1
        simp [hne]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    change α * (α + (1 - α) * ρ ^ t) + ∑ e ∈ Finset.univ.erase x,
        (if e = x then α * (α + (1 - α) * ρ ^ t) else α * (α - α * ρ ^ t)) = α
    rw [hoff]
    dsimp only [α]
    field_simp
    ring
  · intro pair _
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

/-- **Claim 3 (exact closed-form under distinct-successor hops)** (`main.tex:788-798`):
after `t` distinct-successor forwarding steps (`h = t + 1` proxies),
`Pr[e ∈ S ∧ x ∈ S] = (a / P)^2 + (a (P - a) / P^2) * (-1 / (P - 1)) ^ t`. -/
theorem noSelfLoop_entryExitCorrelation_eq (P : Type*) [Fintype P] [DecidableEq P]
    (hP : 2 ≤ Fintype.card P) (S : Finset P) (t : ℕ) :
    ((noSelfLoopPathPMF P hP t).toOuterMeasure {p | p 0 ∈ S ∧ p (Fin.last t) ∈ S}).toReal =
      ((S.card : ℝ) / (Fintype.card P : ℝ)) ^ 2 +
        ((S.card : ℝ) * ((Fintype.card P : ℝ) - (S.card : ℝ)) / (Fintype.card P : ℝ) ^ 2) *
          (-((Fintype.card P : ℝ) - 1)⁻¹) ^ t := by
  have hPpos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr (by omega)
  let proj : (Fin (t + 1) → P) → P × P := fun p ↦ (p 0, p (Fin.last t))
  let ev : Set (P × P) := {pair | pair.1 ∈ S ∧ pair.2 ∈ S}
  have hpre : {p : Fin (t + 1) → P | p 0 ∈ S ∧ p (Fin.last t) ∈ S} = proj ⁻¹' ev := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply]
  change ((noSelfLoopEndpointPMF P hP t).toOuterMeasure ev).toReal = _
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_fintype]
  have hne_top : ∀ pair : P × P,
      noSelfLoopEndpointPMF P hP t pair * ev.indicator 1 pair ≠ ⊤ := fun pair ↦ by
    by_cases h : pair ∈ ev
    · simp [h, PMF.apply_ne_top]
    · simp [h]
  rw [ENNReal.toReal_sum (fun pair _ ↦ hne_top pair), Fintype.sum_prod_type]
  have hsimp_ind : ∀ e x : P,
      (noSelfLoopEndpointPMF P hP t (e, x) * ev.indicator 1 (e, x)).toReal =
        if e ∈ S ∧ x ∈ S then ((noSelfLoopEndpointPMF P hP t) (e, x)).toReal else 0 := by
    intro e x
    by_cases h : e ∈ S ∧ x ∈ S
    · have hmem : (e, x) ∈ ev := h
      simp [h, Set.indicator_of_mem hmem]
    · have hmem : (e, x) ∉ ev := h
      simp [h, Set.indicator_of_notMem hmem]
  simp_rw [hsimp_ind]
  have hsum_S : ∑ e : P, ∑ x : P,
        (if e ∈ S ∧ x ∈ S then ((noSelfLoopEndpointPMF P hP t) (e, x)).toReal else 0) =
      ∑ e ∈ S, ∑ x ∈ S, ((noSelfLoopEndpointPMF P hP t) (e, x)).toReal := by
    have hfilt_e : Finset.univ.filter (fun e : P ↦ e ∈ S) = S := by ext e; simp
    have hstep : ∑ e : P, ∑ x : P,
          (if e ∈ S ∧ x ∈ S then ((noSelfLoopEndpointPMF P hP t) (e, x)).toReal else 0) =
        ∑ e : P, if e ∈ S then ∑ x ∈ S, ((noSelfLoopEndpointPMF P hP t) (e, x)).toReal else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ S
      · simp only [he, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]
        have : Finset.univ.filter (fun x : P ↦ x ∈ S) = S := by ext x; simp
        rw [this]
      · simp [he]
    rw [hstep, ← Finset.sum_filter, hfilt_e]
  rw [hsum_S]
  let α : ℝ := (Fintype.card P : ℝ)⁻¹
  let ρ : ℝ := -((Fintype.card P : ℝ) - 1)⁻¹
  simp_rw [noSelfLoopEndpointPMF_apply_toReal P hP t]
  have hinner : ∀ e ∈ S,
      ∑ x ∈ S, (if e = x then α * (α + (1 - α) * ρ ^ t) else α * (α - α * ρ ^ t)) =
        α * (α + (1 - α) * ρ ^ t) + ((S.card : ℝ) - 1) * (α * (α - α * ρ ^ t)) := by
    intro e he
    rw [← Finset.add_sum_erase S _ he]
    simp only [↓reduceIte]
    have hoff : ∑ x ∈ S.erase e,
        (if e = x then α * (α + (1 - α) * ρ ^ t) else α * (α - α * ρ ^ t)) =
        ((S.card : ℝ) - 1) * (α * (α - α * ρ ^ t)) := by
      have hcongr : ∑ x ∈ S.erase e,
          (if e = x then α * (α + (1 - α) * ρ ^ t) else α * (α - α * ρ ^ t)) =
          ∑ _x ∈ S.erase e, (α * (α - α * ρ ^ t)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : e ≠ x := Ne.symm (Finset.mem_erase.mp hx).1
        simp [hne]
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨e, he⟩
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem he, nsmul_eq_mul,
        Nat.cast_sub hpos, Nat.cast_one]
    rw [hoff]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  dsimp only [α, ρ]
  field_simp
  ring

/-- **Claim 3 (quantitative large-`P` error bound)** (`main.tex:791-796`): in the no-self-loop
model with `t` forwarding hops (`h = t + 1 ≥ 2` when `t ≥ 1`), the entry-exit correlation
probability differs from `(a / P) ^ 2` by at most `1 / (4 * (P - 1) ^ t)`, which vanishes as
`P → ∞` for every `t ≥ 1`. -/
theorem noSelfLoop_entryExitCorrelation_error (P : Type*) [Fintype P] [DecidableEq P]
    (hP : 2 ≤ Fintype.card P) (S : Finset P) (t : ℕ) :
    |((noSelfLoopPathPMF P hP t).toOuterMeasure {p | p 0 ∈ S ∧ p (Fin.last t) ∈ S}).toReal -
      ((S.card : ℝ) / (Fintype.card P : ℝ)) ^ 2| ≤
      1 / (4 * ((Fintype.card P : ℝ) - 1) ^ t) := by
  rw [noSelfLoop_entryExitCorrelation_eq P hP S t, add_sub_cancel_left]
  have hPpos : (0 : ℝ) < (Fintype.card P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPm1pos : (0 : ℝ) < (Fintype.card P : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card P : ℝ) := Nat.ofNat_le_cast.mpr hP
    linarith
  set u : ℝ := (S.card : ℝ) / (Fintype.card P : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hPpos.le
  have hu1 : u ≤ 1 := (div_le_one hPpos).mpr (Nat.cast_le.mpr (Finset.card_le_univ S))
  have hcoef_eq : (S.card : ℝ) * ((Fintype.card P : ℝ) - (S.card : ℝ)) /
      (Fintype.card P : ℝ) ^ 2 = u * (1 - u) := by
    dsimp only [u]
    field_simp
  have hcoef_nonneg : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.mpr hu1)
  have hcoef_le : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  rw [hcoef_eq, abs_mul, abs_of_nonneg hcoef_nonneg, abs_pow, abs_neg,
    abs_of_pos (inv_pos.mpr hPm1pos), inv_pow]
  calc u * (1 - u) * (((Fintype.card P : ℝ) - 1) ^ t)⁻¹
      ≤ (1 / 4) * (((Fintype.card P : ℝ) - 1) ^ t)⁻¹ :=
        mul_le_mul_of_nonneg_right hcoef_le (inv_nonneg.mpr (pow_nonneg hPm1pos.le t))
    _ = 1 / (4 * ((Fintype.card P : ℝ) - 1) ^ t) := by ring

/-! ### Orthogonality: "What the pool does not buy" (`main.tex:800-810`) -/

/-- Bernoulli key-recovery outcome `PMF Bool` with recovery probability `pRec ∈ [0, 1]`. -/
noncomputable def recoveryOutcomePMF (pRec : ℝ≥0) (hpRec : pRec ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then (pRec : ℝ≥0∞) else ((1 - pRec : ℝ≥0) : ℝ≥0∞)) <| by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hpRec, ENNReal.coe_one]

/-- Pointwise evaluation of `recoveryOutcomePMF`. -/
theorem recoveryOutcomePMF_apply (pRec : ℝ≥0) (hpRec : pRec ≤ 1) (b : Bool) :
    recoveryOutcomePMF pRec hpRec b =
      if b then (pRec : ℝ≥0∞) else ((1 - pRec : ℝ≥0) : ℝ≥0∞) :=
  PMF.ofFintype_apply _ b

/-- Combined secrecy and metadata-privacy experiment coupling an independent key-recovery
outcome (with recovery probability `pRec ∈ [0, 1]`) and a proxy-pool route
(`main.tex:800-810`). -/
noncomputable def combinedExperimentPMF (P : Type*) [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1)
    (pRec : ℝ≥0) (hpRec : pRec ≤ 1) :
    PMF (Bool × (Σ k : Fin hMax, Fin (k.val + 1) → P)) :=
  (recoveryOutcomePMF pRec hpRec).bind fun b ↦
    (poolRoutePMF P hMax hhMax q hq).map fun r ↦ (b, r)

/-- **Orthogonality (secrecy unchanged)** (`main.tex:800-805`): marginalizing out the proxy pool
leaves the key-recovery distribution identically equal to `recoveryOutcomePMF pRec hpRec`. -/
theorem combinedExperiment_fst_eq (P : Type*) [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1)
    (pRec : ℝ≥0) (hpRec : pRec ≤ 1) :
    (combinedExperimentPMF P hMax hhMax q hq pRec hpRec).map Prod.fst =
      recoveryOutcomePMF pRec hpRec := by
  unfold combinedExperimentPMF
  rw [PMF.map_bind]
  have hconst : ∀ b : Bool,
      ((poolRoutePMF P hMax hhMax q hq).map fun r ↦ (b, r)).map Prod.fst = PMF.pure b := by
    intro b
    rw [PMF.map_comp]
    change (poolRoutePMF P hMax hhMax q hq).map (fun _ ↦ b) = PMF.pure b
    exact PMF.map_const _ _
  simp_rw [hconst]
  exact PMF.bind_pure _

/-- **Orthogonality (routing view unchanged)** (`main.tex:806-810`): marginalizing out the
multi-path recovery outcome leaves the proxy-pool routing distribution unchanged. -/
theorem combinedExperiment_snd_eq (P : Type*) [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1)
    (pRec : ℝ≥0) (hpRec : pRec ≤ 1) :
    (combinedExperimentPMF P hMax hhMax q hq pRec hpRec).map Prod.snd =
      poolRoutePMF P hMax hhMax q hq := by
  unfold combinedExperimentPMF
  rw [PMF.map_bind]
  ext r
  refine Cslib.Probability.PMF.bind_apply_of_forall _ fun b ↦ ?_
  rw [PMF.map_comp]
  change ((poolRoutePMF P hMax hhMax q hq).map id) r = _
  rw [PMF.map_id]

/-- **Orthogonality (product defense: secrecy × metadata privacy)** (`main.tex:808-810`):
the joint probability of simultaneous key recovery (`b = true`) and any proxy-pool routing event
`E` factors as the product `pRec * Pr[E]`. -/
theorem combinedExperiment_joint_event (P : Type*) [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1)
    (pRec : ℝ≥0) (hpRec : pRec ≤ 1)
    (E : Set (Σ k : Fin hMax, Fin (k.val + 1) → P)) :
    ((combinedExperimentPMF P hMax hhMax q hq pRec hpRec).toOuterMeasure
        {x | x.1 = true ∧ x.2 ∈ E}).toReal =
      (pRec : ℝ) * ((poolRoutePMF P hMax hhMax q hq).toOuterMeasure E).toReal := by
  classical
  let route := poolRoutePMF P hMax hhMax q hq
  let ev : Set (Bool × (Σ k : Fin hMax, Fin (k.val + 1) → P)) := {x | x.1 = true ∧ x.2 ∈ E}
  have hmass : (combinedExperimentPMF P hMax hhMax q hq pRec hpRec).toOuterMeasure ev =
      (pRec : ℝ≥0∞) * route.toOuterMeasure E := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]
    have hbool : ∀ f : Bool → ℝ≥0∞, ∑ b : Bool, f b = f true + f false := by
      intro f
      simp
    rw [hbool]
    have hfalse : ∑ r : (Σ k : Fin hMax, Fin (k.val + 1) → P),
        combinedExperimentPMF P hMax hhMax q hq pRec hpRec (false, r) *
          ev.indicator 1 (false, r) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnot : (false, r) ∉ ev := by simp [ev]
      simp [Set.indicator_of_notMem hnot]
    rw [hfalse, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have happly : combinedExperimentPMF P hMax hhMax q hq pRec hpRec (true, r) =
        (pRec : ℝ≥0∞) * route r := by
      unfold combinedExperimentPMF
      rw [PMF.bind_apply, tsum_fintype, hbool]
      have h0 : ((route.map fun r' ↦ (false, r')) (true, r)) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        simp
      have h1 : ((route.map fun r' ↦ (true, r')) (true, r)) = route r := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'
          simp [Ne.symm hr']
        · intro hr
          exact absurd (Finset.mem_univ r) hr
      simp [recoveryOutcomePMF_apply, h0, h1, route]
    rw [happly, mul_assoc]
    by_cases hr : r ∈ E
    · have hmem : (true, r) ∈ ev := ⟨rfl, hr⟩
      simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hr]
    · have hnot : (true, r) ∉ ev := by simp [ev, hr]
      simp [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr]
  rw [hmass, ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Combined experiment coupling the Section 5.4 capacity-model recovery probability
`recoveryProb c alloc` with independent proxy-pool routing (`main.tex:800-810`). -/
noncomputable def capacityCombinedExperimentPMF {d : ℕ} {B : ℝ} {c alloc : Fin d → ℝ}
    (hc : c ∈ feasibleCapacities d B) (ha : ∀ i, 0 ≤ alloc i)
    (P : Type*) [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) :
    PMF (Bool × (Σ k : Fin hMax, Fin (k.val + 1) → P)) :=
  combinedExperimentPMF P hMax hhMax q hq (Real.toNNReal (recoveryProb c alloc))
    (Real.toNNReal_le_iff_le_coe.mpr (recoveryProb_le_one (mem_feasibleCapacities_iff.mp hc).1 ha))

/-- **Orthogonality with the Section 5.4 capacity model** (`main.tex:800-810`,
`\ref{sec:heterogeneity}`): for any feasible capacity vector `c ∈ feasibleCapacities d B` and
nonnegative fragment allocation `alloc`, stacking the proxy pool on top of multi-path key
fragmentation preserves the exact key-recovery probability `recoveryProb c alloc` (bounded by
`maxRecoveryProb d B alloc`, and by `(B / d) ^ n` under uniform allocation). -/
theorem combinedExperiment_capacityModel_marginal {d : ℕ} {B : ℝ} {c alloc : Fin d → ℝ}
    (hc : c ∈ feasibleCapacities d B) (ha : ∀ i, 0 ≤ alloc i)
    (P : Type*) [Fintype P] [Nonempty P]
    (hMax : ℕ) (hhMax : 0 < hMax) (q : ℝ≥0) (hq : q ≤ 1) :
    ((capacityCombinedExperimentPMF hc ha P hMax hhMax q hq).toOuterMeasure
        {x | x.1 = true}).toReal = recoveryProb c alloc ∧
      ((capacityCombinedExperimentPMF hc ha P hMax hhMax q hq).toOuterMeasure
        {x | x.1 = true}).toReal ≤ maxRecoveryProb d B alloc := by
  have heq : ((capacityCombinedExperimentPMF hc ha P hMax hhMax q hq).toOuterMeasure
      {x | x.1 = true}).toReal = recoveryProb c alloc := by
    unfold capacityCombinedExperimentPMF
    have hset : {x : Bool × (Σ k : Fin hMax, Fin (k.val + 1) → P) | x.1 = true} =
        {x | x.1 = true ∧ x.2 ∈ (Set.univ : Set (Σ k : Fin hMax, Fin (k.val + 1) → P))} := by
      ext x
      simp
    rw [hset, combinedExperiment_joint_event]
    have huniv : ((poolRoutePMF P hMax hhMax q hq).toOuterMeasure Set.univ).toReal = 1 := by
      rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
    rw [huniv, mul_one,
      Real.coe_toNNReal _ (recoveryProb_nonneg fun i ↦ ((mem_feasibleCapacities_iff.mp hc).1 i).1)]
  exact ⟨heq, heq ▸ recoveryProb_le_maxRecoveryProb hc ha⟩

/-! ### Non-vacuity witness -/

/-- Joint non-vacuity witness for the proxy-pool anonymity model: on a 4-proxy pool `Fin 4`
with 2 surveilled proxies `{0, 1}`, hop cap `hMax = 5`, and forwarding probability `q = 1 / 2`,
all standing hypotheses and Claims 1–3 (both i.i.d. and no-self-loop) hold simultaneously. -/
theorem proxyPool_nonvacuity :
    truncGeomExpectation 5 (by norm_num) ⟨1 / 2, by norm_num⟩
      (by change (1 / 2 : ℝ) ≤ 1; norm_num) = 31 / 16 ∧
    ((uniformPathPMF (Fin 4) 3).toOuterMeasure
      {p | ∀ i : Fin 3, p i ∈ ({0, 1} : Finset (Fin 4))}).toReal = 1 / 8 ∧
    ((uniformPathPMF (Fin 4) 3).toOuterMeasure
      {p | p ⟨0, by norm_num⟩ ∈ ({0, 1} : Finset (Fin 4)) ∧
        p ⟨2, by norm_num⟩ ∈ ({0, 1} : Finset (Fin 4))}).toReal = 1 / 4 ∧
    ((noSelfLoopPathPMF (Fin 4) (by decide) 1).toOuterMeasure
      {p | p 0 ∈ ({0, 1} : Finset (Fin 4)) ∧
        p (Fin.last 1) ∈ ({0, 1} : Finset (Fin 4))}).toReal = 1 / 6 := by
  let S : Finset (Fin 4) := {0, 1}
  let q : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hq : q < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hScard : S.card = 2 := by decide
  have hPcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [truncGeomExpectation_eq_div 5 (by norm_num) q hq]
    change (1 - (1 / 2 : ℝ) ^ 5) / (1 - (1 / 2 : ℝ)) = 31 / 16
    norm_num
  · rw [pathTracingProb_eq (Fin 4) S 3, hScard, hPcard]
    norm_num
  · rw [entryExitCorrelation_eq (Fin 4) S (by norm_num : 2 ≤ 3), hScard, hPcard]
    norm_num
  · rw [noSelfLoop_entryExitCorrelation_eq (Fin 4) (by decide) S 1, hScard, hPcard]
    norm_num

end Papers.arxiv_2605_06932
