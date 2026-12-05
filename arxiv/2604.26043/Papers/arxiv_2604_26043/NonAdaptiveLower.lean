module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Goldar, Zhen Qin, Zhihui Zhu,
   Zhe-Xuan Gong, Michael B. Wakin, "An Exponential Advantage for Adaptive Tomography of
   Structured States under Pauli Basis Measurements", arXiv:2604.26043,
   https://arxiv.org/abs/2604.26043. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26043.Defs
public import Papers.arxiv_2604_26043.NonAdaptiveKL

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_26043.PrefixFamily

/-!
# Non-Adaptive Lower Bound for the Prefix/Tree Family (`arXiv:2604.26043`, Theorem 2)

This module proves Theorem 2 (`thm:nonad_lb_full`) of Goldar, Qin, Zhu, Gong, and Wakin
(`arXiv:2604.26043`), building on the prefix-cylinder, hard-pair, testing, and KL-contraction
lemmas in `NonAdaptiveKL.lean`.

## Main definitions

* `bhattacharyya`: the Bhattacharyya coefficient (Hellinger affinity)
  $F(p, q) = \sum_a \sqrt{p(a) q(a)}$ of two finite PMFs.

## Main results

* `thm_nonad_lb_full` (Theorem 2, `thm:nonad_lb_full`, repaired with explicit linear factor
  $\delta$): unconditional lower bound
  $M \ge c_1 \delta \frac{3^{n-1}}{\mathrm{kl}(\alpha)} \log(1/\eta)$ with explicit universal
  constants $c_0 = 1/4$ and $c_1 = 1/15$, valid for all physical $(\alpha, \beta)$ with
  $\alpha \neq 0$ and $\sum_{k=1}^{n-1} |\beta_k| \le 1 - \delta$ (no small-$|\alpha|$
  restriction, proved via Bhattacharyya affinity contraction).
* `thm_nonad_lb_full_small_alpha`: the paper's KL-route variant for $|\alpha| \le \delta / 2$
  using `lem_kl_contract_nonad` and `lem_testing_KL_lower`, yielding $c_0 = 1/4$, $c_1 = 1/8$,
  and both the $1 / \mathrm{kl}(\alpha)$ and $1 / \alpha^2$ forms.
* `thm_nonad_lb_full_contrapositive`: contrapositive failure-probability form of Theorem 2.
-/

public section

namespace Papers.arxiv_2604_26043

open Matrix Finset Cslib.Quantum MeasureTheory InformationTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal MatrixOrder ComplexOrder

/-! ### Bhattacharyya affinity contraction (unconditional in `|α|`) -/

/-- Bhattacharyya coefficient (Hellinger affinity) $F(p, q) = \sum_a \sqrt{p(a) q(a)}$ of two
finite PMFs. -/
noncomputable def bhattacharyya {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  ∑ a : α, Real.sqrt ((p a).toReal * (q a).toReal)

private theorem bhattacharyya_self {α : Type*} [Fintype α] (p : PMF α) :
    bhattacharyya p p = 1 := by
  unfold bhattacharyya
  simp_rw [Real.sqrt_mul_self ENNReal.toReal_nonneg]
  exact Cslib.Probability.PMF.sum_toReal p

/-- Data processing for Bhattacharyya affinity under an arbitrary randomized binary test
`K : α → PMF Bool`. -/
private theorem bhattacharyya_le_bind_bool {α : Type*} [Fintype α]
    (p q : PMF α) (K : α → PMF Bool) :
    bhattacharyya p q ≤ bhattacharyya (p.bind K) (q.bind K) := by
  have hcoord : ∀ c : Bool,
      ∑ a : α, Real.sqrt ((p a).toReal * (q a).toReal) * (K a c).toReal ≤
        Real.sqrt (((p.bind K) c).toReal * ((q.bind K) c).toReal) := by
    intro c
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun a : α => Real.sqrt ((p a).toReal * (K a c).toReal))
      (g := fun a : α => Real.sqrt ((q a).toReal * (K a c).toReal))
    have hlhs :
        (∑ a : α, Real.sqrt ((p a).toReal * (K a c).toReal) *
          Real.sqrt ((q a).toReal * (K a c).toReal)) =
        ∑ a : α, Real.sqrt ((p a).toReal * (q a).toReal) * (K a c).toReal := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
        Real.sqrt_mul ENNReal.toReal_nonneg]
      have hsq : Real.sqrt (K a c).toReal * Real.sqrt (K a c).toReal = (K a c).toReal :=
        Real.mul_self_sqrt ENNReal.toReal_nonneg
      rw [mul_mul_mul_comm, hsq]
    have hbind_real : ∀ r : PMF α,
        ((r.bind K) c).toReal = ∑ a : α, (r a).toReal * (K a c).toReal := by
      intro r
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top r a) (PMF.apply_ne_top (K a) c))]
      refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
    have hrhs1 :
        (∑ a : α, (Real.sqrt ((p a).toReal * (K a c).toReal)) ^ 2) = ((p.bind K) c).toReal := by
      rw [hbind_real]
      refine Finset.sum_congr rfl fun a _ =>
        Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hrhs2 :
        (∑ a : α, (Real.sqrt ((q a).toReal * (K a c).toReal)) ^ 2) = ((q.bind K) c).toReal := by
      rw [hbind_real]
      refine Finset.sum_congr rfl fun a _ =>
        Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [hlhs, hrhs1, hrhs2] at hcs
    have hnonneg : 0 ≤ ∑ a : α, Real.sqrt ((p a).toReal * (q a).toReal) * (K a c).toReal :=
      Finset.sum_nonneg fun a _ => mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
    have hsqrt := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq hnonneg] at hsqrt
  calc
    bhattacharyya p q
        = ∑ a : α, Real.sqrt ((p a).toReal * (q a).toReal) * ∑ c : Bool, (K a c).toReal := by
          unfold bhattacharyya
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Cslib.Probability.PMF.sum_toReal (K a), mul_one]
    _ = ∑ c : Bool, ∑ a : α, Real.sqrt ((p a).toReal * (q a).toReal) * (K a c).toReal := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
    _ ≤ ∑ c : Bool, Real.sqrt (((p.bind K) c).toReal * ((q.bind K) c).toReal) :=
          Finset.sum_le_sum fun c _ => hcoord c

/-- Multiplicativity of Bhattacharyya affinity across finite product PMFs `PMF.pi`. -/
private theorem bhattacharyya_pi {M : ℕ} {α : Type*} [Fintype α]
    (p q : Fin M → PMF α) :
    bhattacharyya (Cslib.Probability.PMF.pi p) (Cslib.Probability.PMF.pi q) =
      ∏ t : Fin M, bhattacharyya (p t) (q t) := by
  unfold bhattacharyya
  have hterm : ∀ O : Fin M → α,
      Real.sqrt ((Cslib.Probability.PMF.pi p O).toReal * (Cslib.Probability.PMF.pi q O).toReal) =
        ∏ t : Fin M, Real.sqrt ((p t (O t)).toReal * (q t (O t)).toReal) := by
    intro O
    rw [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
      ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
      Real.sqrt_prod _ (fun t _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  simp_rw [hterm]
  exact (Fintype.prod_sum fun t a => Real.sqrt ((p t a).toReal * (q t a).toReal)).symm

/-- Non-adaptive transcript Bhattacharyya affinity equals the schedule-averaged product of
per-round affinities. -/
private theorem bhattacharyya_nonAdaptive_transcript {n M : ℕ} {Result : Type*}
    (P : NonAdaptiveProtocol n M Result)
    (ρ₀ ρ₁ : QubitMatrix n) (hρ₀ : IsDensityMatrix ρ₀) (hρ₁ : IsDensityMatrix ρ₁) :
    bhattacharyya (P.transcriptPMF ρ₀ hρ₀) (P.transcriptPMF ρ₁ hρ₁) =
      ∑ B : Fin M → BasisString n, (P.schedule B).toReal *
        ∏ t : Fin M, bhattacharyya (bornPMF (B t) ρ₀ hρ₀) (bornPMF (B t) ρ₁ hρ₁) := by
  let e : ((Fin M → BasisString n) × (Fin M → Outcome n)) ≃ Transcript n M :=
    { toFun := fun pair t => (pair.1 t, pair.2 t)
      invFun := fun τ => (fun t => (τ t).1, fun t => (τ t).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have happly : ∀ (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
      (B : Fin M → BasisString n) (O : Fin M → Outcome n),
      P.transcriptPMF ρ hρ (e (B, O)) =
        P.schedule B * Cslib.Probability.PMF.pi (fun t : Fin M => bornPMF (B t) ρ hρ) O := by
    intro ρ hρ B O
    rw [NonAdaptiveProtocol.transcriptPMF_eq, PMF.bind_apply, tsum_eq_single B]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single O]
      · simp [e]
      · intro O' hO'
        have hne : e (B, O) ≠ fun t => (B t, O' t) := fun h =>
          hO' (funext fun t => (congrArg Prod.snd (congrFun h t)).symm)
        simp [hne]
    · intro B' hB'
      have hzero :
          ((Cslib.Probability.PMF.pi fun t : Fin M => bornPMF (B' t) ρ hρ).map
            (fun O' t => (B' t, O' t))) (e (B, O)) = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun O' => ?_
        have hne : e (B, O) ≠ fun t => (B' t, O' t) := fun h =>
          hB' (funext fun t => (congrArg Prod.fst (congrFun h t)).symm)
        simp [hne]
      rw [hzero, mul_zero]
  change (∑ τ : Transcript n M,
      Real.sqrt ((P.transcriptPMF ρ₀ hρ₀ τ).toReal * (P.transcriptPMF ρ₁ hρ₁ τ).toReal)) = _
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← bhattacharyya_pi]
  unfold bhattacharyya
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [happly ρ₀ hρ₀ B O, happly ρ₁ hρ₁ B O, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hrew :
      (P.schedule B).toReal *
          (Cslib.Probability.PMF.pi (fun t : Fin M => bornPMF (B t) ρ₀ hρ₀) O).toReal *
        ((P.schedule B).toReal *
          (Cslib.Probability.PMF.pi (fun t : Fin M => bornPMF (B t) ρ₁ hρ₁) O).toReal) =
      ((P.schedule B).toReal * (P.schedule B).toReal) *
        ((Cslib.Probability.PMF.pi (fun t : Fin M => bornPMF (B t) ρ₀ hρ₀) O).toReal *
          (Cslib.Probability.PMF.pi (fun t : Fin M => bornPMF (B t) ρ₁ hρ₁) O).toReal) := by
    ring
  rw [hrew, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self ENNReal.toReal_nonneg]

/-- One-shot Bhattacharyya lower bound at `b ∈ {b^{(0)}, b^{(1)}}` requiring ONLY physicality
and the baseline bound $p(o \mid b, \rho_{\mathrm{pref}}) \ge \delta \cdot 2^{-n}$ (no small-`|α|`
assumption). -/
private theorem oneShot_neg_log_bhattacharyya_le {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} {β : Fin (n - 1) → ℝ} (hphys : IsPhysicalFamily α β)
    (u : PrefixString n) {δ : ℝ} (hδ0 : 0 < δ)
    (b : BasisString n) (hb : b = hardBasis0 u ∨ b = hardBasis1 u)
    (hbase : ∀ o : Outcome n, δ * (2 ^ n : ℝ)⁻¹ ≤ bornProb b (prefixOnlyState β u) o) :
    0 < bhattacharyya
      (bornPMF b (prefixState α β (hardBasis0 u)) (hphys.isDensityMatrix _))
      (bornPMF b (prefixState α β (hardBasis1 u)) (hphys.isDensityMatrix _)) ∧
    -Real.log (bhattacharyya
      (bornPMF b (prefixState α β (hardBasis0 u)) (hphys.isDensityMatrix _))
      (bornPMF b (prefixState α β (hardBasis1 u)) (hphys.isDensityMatrix _))) ≤
      (Real.sqrt 2 / δ) * binaryKL α := by
  have hDpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let ρ₀ := prefixState α β (hardBasis0 u)
  let ρ₁ := prefixState α β (hardBasis1 u)
  have hρ₀ := hphys.isDensityMatrix (hardBasis0 u)
  have hρ₁ := hphys.isDensityMatrix (hardBasis1 u)
  let q : Outcome n → ℝ := fun o => bornProb b (prefixOnlyState β u) o
  have hq_pos : ∀ o, 0 < q o := fun o => lt_of_lt_of_le (by positivity) (hbase o)
  have hne01 : hardBasis0 u ≠ hardBasis1 u := hardBasis0_ne_hardBasis1 hn u
  let flipLast : Outcome n → Outcome n := fun o =>
    Function.update o ⟨n - 1, by omega⟩ (!(o ⟨n - 1, by omega⟩))
  have hflip_invol : Function.Involutive flipLast := by
    intro o
    funext i
    by_cases hi : i = ⟨n - 1, by omega⟩
    · subst hi
      simp [flipLast]
    · simp [flipLast, hi]
  have hflip_stat_lt : ∀ (k : Fin (n - 1)) (o : Outcome n),
      prefixStat (k.1 + 1) (flipLast o) = prefixStat (k.1 + 1) o := by
    intro k o
    rw [prefixStat_eq_prod, prefixStat_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hik
    · have hne : i ≠ ⟨n - 1, by omega⟩ := fun h => by
        have hv : i.1 = n - 1 := congrArg Fin.val h
        omega
      simp [flipLast, hne]
    · rfl
  have hflip_stat_full : ∀ o : Outcome n, prefixStat n (flipLast o) = -prefixStat n o := by
    intro o
    rw [prefixStat_eq_prod, prefixStat_eq_prod]
    have hsplit : ∀ f : Fin n → ℝ,
        (∏ i : Fin n, f i) =
          f ⟨n - 1, by omega⟩ * ∏ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, f i := fun f =>
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ _)).symm
    rw [hsplit, hsplit, ← neg_mul]
    congr 1
    · have hlt : n - 1 < n := by omega
      simp [hlt, flipLast]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
      simp [i.2, flipLast, hne]
  have hflip_q : ∀ o : Outcome n, q (flipLast o) = q o := by
    intro o
    rcases hb with rfl | rfl
    · simp only [q, hardBasis0_eq, bornProb_prefixOnlyState_of_mem_cylinder, hflip_stat_lt]
    · simp only [q, hardBasis1_eq, bornProb_prefixOnlyState_of_mem_cylinder, hflip_stat_lt]
  have hpair_prod : ∀ o : Outcome n,
      Real.sqrt ((bornPMF b ρ₀ hρ₀ o).toReal * (bornPMF b ρ₁ hρ₁ o).toReal) =
        Real.sqrt (q o * (q o + α / (2 ^ n : ℝ) * prefixStat n o)) ∧
      0 ≤ q o + α / (2 ^ n : ℝ) * prefixStat n o := by
    intro o
    rw [bornPMF_toReal, bornPMF_toReal]
    rcases hb with rfl | rfl
    · have h0 : bornProb (hardBasis0 u) ρ₀ o = q o + α / (2 ^ n : ℝ) * prefixStat n o := by
        dsimp only [ρ₀, q]
        rw [hardBasis0_eq, bornProb_prefixState_extendPrefix, ite_eq_left rfl]
      have h1 : bornProb (hardBasis0 u) ρ₁ o = q o := by
        dsimp only [ρ₁, q]
        rw [hardBasis1_eq, bornProb_prefixState_extendPrefix,
          ite_eq_right (by simpa [hardBasis0_eq, hardBasis1_eq] using hne01), add_zero]
      rw [h0, h1, mul_comm]
      exact ⟨rfl, h0 ▸ bornProb_nonneg _ hρ₀.posSemidef o⟩
    · have h0 : bornProb (hardBasis1 u) ρ₀ o = q o := by
        dsimp only [ρ₀, q]
        rw [hardBasis0_eq, bornProb_prefixState_extendPrefix,
          ite_eq_right (by simpa [hardBasis0_eq, hardBasis1_eq] using hne01.symm), add_zero]
      have h1 : bornProb (hardBasis1 u) ρ₁ o = q o + α / (2 ^ n : ℝ) * prefixStat n o := by
        dsimp only [ρ₁, q]
        rw [hardBasis1_eq, bornProb_prefixState_extendPrefix, ite_eq_left rfl]
      rw [h0, h1]
      exact ⟨rfl, h1 ▸ bornProb_nonneg _ hρ₁.posSemidef o⟩
  have hsum_q : ∑ o : Outcome n, q o = 1 := by
    rcases hb with rfl | rfl
    · have h1 : ∀ o, q o = bornProb (hardBasis0 u) ρ₁ o := fun o => by
        dsimp only [ρ₁, q]
        rw [hardBasis1_eq, bornProb_prefixState_extendPrefix,
          ite_eq_right (by simpa [hardBasis0_eq, hardBasis1_eq] using hne01), add_zero]
      simp_rw [h1]
      exact sum_bornProb _ hρ₁
    · have h0 : ∀ o, q o = bornProb (hardBasis1 u) ρ₀ o := fun o => by
        dsimp only [ρ₀, q]
        rw [hardBasis0_eq, bornProb_prefixState_extendPrefix,
          ite_eq_right (by simpa [hardBasis0_eq, hardBasis1_eq] using hne01.symm), add_zero]
      simp_rw [h0]
      exact sum_bornProb _ hρ₀
  let F := bhattacharyya (bornPMF b ρ₀ hρ₀) (bornPMF b ρ₁ hρ₁)
  have h2F :
      2 * F = ∑ o : Outcome n,
        (Real.sqrt (q o * (q o + α / (2 ^ n : ℝ) * prefixStat n o)) +
         Real.sqrt (q o * (q o - α / (2 ^ n : ℝ) * prefixStat n o))) := by
    have hflip_sum :
        ∑ o : Outcome n, Real.sqrt ((bornPMF b ρ₀ hρ₀ (flipLast o)).toReal *
          (bornPMF b ρ₁ hρ₁ (flipLast o)).toReal) = F :=
      Equiv.sum_comp (hflip_invol.toPerm flipLast)
        (fun o => Real.sqrt ((bornPMF b ρ₀ hρ₀ o).toReal * (bornPMF b ρ₁ hρ₁ o).toReal))
    have hadd : 2 * F = F + F := two_mul F
    rw [hadd]
    nth_rw 2 [← hflip_sum]
    dsimp only [F, bhattacharyya]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [(hpair_prod o).1, (hpair_prod (flipLast o)).1, hflip_q o, hflip_stat_full o]
    ring_nf
  have hpair_eq : ∀ o : Outcome n,
      let t := |α| / ((2 ^ n : ℝ) * q o)
      t ∈ Set.Icc (0 : ℝ) 1 ∧
      Real.sqrt (q o * (q o + α / (2 ^ n : ℝ) * prefixStat n o)) +
        Real.sqrt (q o * (q o - α / (2 ^ n : ℝ) * prefixStat n o)) =
        q o * (Real.sqrt (1 + t) + Real.sqrt (1 - t)) := by
    intro o t
    have hp_pos := (hpair_prod o).2
    have hp_neg : 0 ≤ q o - α / (2 ^ n : ℝ) * prefixStat n o := by
      have h := (hpair_prod (flipLast o)).2
      rw [hflip_q o, hflip_stat_full o] at h
      linarith
    have habs_term : |α / (2 ^ n : ℝ) * prefixStat n o| = |α| / (2 ^ n : ℝ) := by
      rw [abs_mul, abs_div, abs_prefixStat, mul_one, abs_of_pos hDpos]
    have hle_q : |α| / (2 ^ n : ℝ) ≤ q o := by
      rw [← habs_term, abs_le]
      exact ⟨by linarith, by linarith⟩
    have ht0 : 0 ≤ t := by
      dsimp only [t]
      exact div_nonneg (abs_nonneg α) (mul_nonneg hDpos.le (hq_pos o).le)
    have ht1 : t ≤ 1 := by
      dsimp only [t]
      rw [div_le_one (mul_pos hDpos (hq_pos o))]
      have hmul := mul_le_mul_of_nonneg_left hle_q hDpos.le
      rw [mul_div_cancel₀ _ hDpos.ne'] at hmul
      exact hmul
    refine ⟨⟨ht0, ht1⟩, ?_⟩
    have hcases : α / (2 ^ n : ℝ) * prefixStat n o = q o * t ∨
        α / (2 ^ n : ℝ) * prefixStat n o = -(q o * t) := by
      have hqt : q o * t = |α| / (2 ^ n : ℝ) := by
        dsimp only [t]
        field_simp [(hq_pos o).ne', hDpos.ne']
      rw [hqt, ← habs_term]
      rcases abs_cases (α / (2 ^ n : ℝ) * prefixStat n o) with ⟨h, _⟩ | ⟨h, _⟩
      · left; exact h.symm
      · right; linarith
    have hfac : ∀ s : ℝ, 0 ≤ 1 + s →
        Real.sqrt (q o * (q o + q o * s)) = q o * Real.sqrt (1 + s) := by
      intro s _
      rw [show q o * (q o + q o * s) = (q o * q o) * (1 + s) by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (hq_pos o).le]
    rcases hcases with hc | hc
    · rw [hc, show q o - q o * t = q o + q o * (-t) by ring,
        hfac t (by linarith), hfac (-t) (by linarith), ← mul_add, ← sub_eq_add_neg]
    · rw [hc, sub_neg_eq_add, show q o + -(q o * t) = q o + q o * (-t) by ring,
        hfac (-t) (by linarith), hfac t (by linarith), add_comm, ← mul_add, ← sub_eq_add_neg]
  have hsqrt_low1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Real.sqrt 2 ≤ Real.sqrt (1 + t) + Real.sqrt (1 - t) := by
    intro t ht0 ht1
    have hsq : (Real.sqrt 2) ^ 2 ≤ (Real.sqrt (1 + t) + Real.sqrt (1 - t)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), add_sq, Real.sq_sqrt (by linarith),
        Real.sq_sqrt (by linarith)]
      have hprod : 0 ≤ Real.sqrt (1 + t) * Real.sqrt (1 - t) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Real.sqrt_nonneg 2),
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hle
  have hsqrt_low2 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      2 - t ^ 2 ≤ Real.sqrt (1 + t) + Real.sqrt (1 - t) := by
    intro t ht0 ht1
    have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
    have h1mt2_nn : 0 ≤ 1 - t ^ 2 := by linarith
    have h1mt2_le1 : 1 - t ^ 2 ≤ 1 := by nlinarith
    have h1mt2_le : 1 - t ^ 2 ≤ Real.sqrt (1 - t ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left h1mt2_le1 h1mt2_nn])
    have ht4_le : t ^ 4 ≤ t ^ 2 := by
      have : t ^ 4 = t ^ 2 * t ^ 2 := by ring
      nlinarith [sq_nonneg t]
    have hsq : (2 - t ^ 2) ^ 2 ≤ (Real.sqrt (1 + t) + Real.sqrt (1 - t)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), mul_assoc 2,
        ← Real.sqrt_mul (by linarith), show (1 + t) * (1 - t) = 1 - t ^ 2 by ring]
      nlinarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith : 0 ≤ 2 - t ^ 2),
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hle
  have hF_ge_inv_sqrt2 : (Real.sqrt 2)⁻¹ ≤ F := by
    have hsum_low : Real.sqrt 2 ≤ 2 * F := by
      rw [h2F]
      calc
        Real.sqrt 2 = ∑ o : Outcome n, q o * Real.sqrt 2 := by
          rw [← Finset.sum_mul, hsum_q, one_mul]
        _ ≤ ∑ o : Outcome n,
              (Real.sqrt (q o * (q o + α / (2 ^ n : ℝ) * prefixStat n o)) +
               Real.sqrt (q o * (q o - α / (2 ^ n : ℝ) * prefixStat n o))) := by
          refine Finset.sum_le_sum fun o _ => ?_
          obtain ⟨⟨ht0, ht1⟩, heq⟩ := hpair_eq o
          rw [heq]
          exact mul_le_mul_of_nonneg_left (hsqrt_low1 _ ht0 ht1) (hq_pos o).le
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [inv_le_iff_one_le_mul₀' hspos]
    nlinarith
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF_ge_inv_sqrt2
  have hF_ge_quad : 1 - α ^ 2 / (2 * δ) ≤ F := by
    have hsum_low : 2 - α ^ 2 / δ ≤ 2 * F := by
      rw [h2F]
      have hterm_bd : ∀ o : Outcome n,
          q o * (2 - (|α| / ((2 ^ n : ℝ) * q o)) ^ 2) ≤
            Real.sqrt (q o * (q o + α / (2 ^ n : ℝ) * prefixStat n o)) +
            Real.sqrt (q o * (q o - α / (2 ^ n : ℝ) * prefixStat n o)) := by
        intro o
        obtain ⟨⟨ht0, ht1⟩, heq⟩ := hpair_eq o
        rw [heq]
        exact mul_le_mul_of_nonneg_left (hsqrt_low2 _ ht0 ht1) (hq_pos o).le
      have hsum_quad :
          ∑ o : Outcome n, q o * (|α| / ((2 ^ n : ℝ) * q o)) ^ 2 ≤ α ^ 2 / δ := by
        have h1 : ∀ o : Outcome n,
            q o * (|α| / ((2 ^ n : ℝ) * q o)) ^ 2 ≤ α ^ 2 / ((2 ^ n : ℝ) * δ) := by
          intro o
          rw [div_pow, sq_abs]
          have heq : q o * (α ^ 2 / ((2 ^ n : ℝ) * q o) ^ 2) =
              α ^ 2 / ((2 ^ n : ℝ) ^ 2 * q o) := by
            field_simp [(hq_pos o).ne', hDpos.ne']
          rw [heq]
          have hden : (2 ^ n : ℝ) * δ ≤ (2 ^ n : ℝ) ^ 2 * q o := by
            have hmul := mul_le_mul_of_nonneg_left (hbase o) (by positivity : 0 ≤ (2 ^ n : ℝ) ^ 2)
            have hsimp : (2 ^ n : ℝ) ^ 2 * (δ * (2 ^ n : ℝ)⁻¹) = (2 ^ n : ℝ) * δ := by
              field_simp [hDpos.ne']
            linarith
          exact div_le_div_of_nonneg_left (sq_nonneg α) (by positivity) hden
        calc
          ∑ o : Outcome n, q o * (|α| / ((2 ^ n : ℝ) * q o)) ^ 2
              ≤ ∑ _o : Outcome n, α ^ 2 / ((2 ^ n : ℝ) * δ) := Finset.sum_le_sum fun o _ => h1 o
          _ = (2 ^ n : ℝ) * (α ^ 2 / ((2 ^ n : ℝ) * δ)) := by simp
          _ = α ^ 2 / δ := by field_simp [hDpos.ne', hδ0.ne']
      calc
        2 - α ^ 2 / δ
            ≤ 2 * (∑ o : Outcome n, q o) -
                ∑ o : Outcome n, q o * (|α| / ((2 ^ n : ℝ) * q o)) ^ 2 := by
              rw [hsum_q, mul_one]
              linarith
        _ = ∑ o : Outcome n, q o * (2 - (|α| / ((2 ^ n : ℝ) * q o)) ^ 2) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun o _ => by ring
        _ ≤ ∑ o : Outcome n,
              (Real.sqrt (q o * (q o + α / (2 ^ n : ℝ) * prefixStat n o)) +
               Real.sqrt (q o * (q o - α / (2 ^ n : ℝ) * prefixStat n o))) :=
              Finset.sum_le_sum fun o _ => hterm_bd o
    have hhalf : α ^ 2 / (2 * δ) = (α ^ 2 / δ) / 2 := by ring
    linarith
  refine ⟨hF_pos, ?_⟩
  have hlog : -Real.log F ≤ Real.sqrt 2 * (1 - F) := by
    rw [← Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hF_pos)
    have hinv_le : F⁻¹ ≤ Real.sqrt 2 := by
      have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [inv_le_comm₀ hF_pos hspos]
      exact hF_ge_inv_sqrt2
    have hF_le_one : F ≤ 1 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun o : Outcome n => Real.sqrt (bornPMF b ρ₀ hρ₀ o).toReal)
        (g := fun o : Outcome n => Real.sqrt (bornPMF b ρ₁ hρ₁ o).toReal)
      have hl : (∑ o : Outcome n, Real.sqrt (bornPMF b ρ₀ hρ₀ o).toReal *
          Real.sqrt (bornPMF b ρ₁ hρ₁ o).toReal) = F := by
        dsimp only [F, bhattacharyya]
        refine Finset.sum_congr rfl fun o _ =>
          (Real.sqrt_mul ENNReal.toReal_nonneg _).symm
      have hr0 : (∑ o : Outcome n, (Real.sqrt (bornPMF b ρ₀ hρ₀ o).toReal) ^ 2) = 1 := by
        simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
        exact Cslib.Probability.PMF.sum_toReal _
      have hr1 : (∑ o : Outcome n, (Real.sqrt (bornPMF b ρ₁ hρ₁ o).toReal) ^ 2) = 1 := by
        simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
        exact Cslib.Probability.PMF.sum_toReal _
      rw [hl, hr0, hr1, mul_one] at hcs
      nlinarith
    have hdiff : F⁻¹ - 1 = F⁻¹ * (1 - F) := by field_simp [hF_pos.ne']
    rw [hdiff] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hinv_le (by linarith))
  have hkl_ge := half_sq_le_binaryKL (abs_alpha_le_one_of_physical hn hphys)
  calc
    -Real.log F ≤ Real.sqrt 2 * (1 - F) := hlog
    _ ≤ Real.sqrt 2 * (α ^ 2 / (2 * δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 2)
    _ = (Real.sqrt 2 / δ) * (α ^ 2 / 2) := by ring
    _ ≤ (Real.sqrt 2 / δ) * binaryKL α :=
          mul_le_mul_of_nonneg_left hkl_ge (by positivity)

/-- Testing upper bound on Bhattacharyya affinity for error probability $\eta \in (0, 1/4]$:
if $\alpha_{\mathrm{I}}, \alpha_{\mathrm{II}} \le \eta$, then
$F(\mathrm{Bern}(\alpha_{\mathrm{I}}), \mathrm{Bern}(1 - \alpha_{\mathrm{II}})) \le
\exp(-\frac{1}{10} \log(1/\eta))$. -/
private theorem bhattacharyya_bool_testing_le {p q : PMF Bool} {η : ℝ}
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hI : (p true).toReal ≤ η) (hII : (q false).toReal ≤ η) :
    bhattacharyya p q ≤ Real.exp (-(1 / 10 : ℝ) * Real.log (1 / η)) := by
  have hp_sum : (p true).toReal + (p false).toReal = 1 := by
    simpa [Fintype.sum_bool] using Cslib.Probability.PMF.sum_toReal p
  have hq_sum : (q true).toReal + (q false).toReal = 1 := by
    simpa [Fintype.sum_bool] using Cslib.Probability.PMF.sum_toReal q
  set a := (p true).toReal
  set b := (q false).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have h1ma : (p false).toReal = 1 - a := by linarith
  have h1mb : (q true).toReal = 1 - b := by linarith
  have h1 : bhattacharyya p q ≤ 2 * Real.sqrt (η * (1 - η)) := by
    unfold bhattacharyya
    rw [Fintype.sum_bool]
    change Real.sqrt (a * (q true).toReal) + Real.sqrt ((p false).toReal * b) ≤
      2 * Real.sqrt (η * (1 - η))
    rw [h1ma, h1mb]
    have hsum_le : a * (1 - b) + (1 - a) * b ≤ 2 * (η * (1 - η)) := by
      have hid : 2 * (η * (1 - η)) - (a * (1 - b) + (1 - a) * b) =
          (η - a) * (1 - 2 * b) + (η - b) * (1 - 2 * η) := by ring
      nlinarith
    have hprod_le : a * (1 - b) * ((1 - a) * b) ≤ (η * (1 - η)) ^ 2 := by
      have ha_bd : a * (1 - a) ≤ η * (1 - η) := by nlinarith
      have hb_bd : b * (1 - b) ≤ η * (1 - η) := by nlinarith
      have hre : a * (1 - b) * ((1 - a) * b) = (a * (1 - a)) * (b * (1 - b)) := by ring
      rw [hre, sq]
      exact mul_le_mul ha_bd hb_bd (by nlinarith) (by nlinarith)
    have hsqrt_prod :
        Real.sqrt (a * (1 - b)) * Real.sqrt ((1 - a) * b) ≤ η * (1 - η) := by
      rw [← Real.sqrt_mul (by nlinarith)]
      calc
        Real.sqrt (a * (1 - b) * ((1 - a) * b))
            ≤ Real.sqrt ((η * (1 - η)) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = η * (1 - η) := Real.sqrt_sq (by nlinarith)
    have hsq :
        (Real.sqrt (a * (1 - b)) + Real.sqrt ((1 - a) * b)) ^ 2 ≤
          (2 * Real.sqrt (η * (1 - η))) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith),
        Real.sq_sqrt (by nlinarith)]
      linarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Real.sqrt_sq (by positivity)] at hle
  refine h1.trans ?_
  have hpoly : 1024 * η ^ 4 * (1 - η) ^ 5 ≤ 1 := by
    let g : ℝ → ℝ := fun x => x ^ 4 * (1 - x) ^ 5
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (x ^ 3 * (1 - x) ^ 4 * (4 - 9 * x)) x := by
      intro x
      have h1 := hasDerivAt_pow 4 x
      have h2 : HasDerivAt (fun s => (1 - s) ^ 5) (5 * (1 - x) ^ 4 * (-1)) x := by
        have h := ((hasDerivAt_id x).const_sub 1).pow 5
        have hfun : (fun s : ℝ => (1 - s) ^ 5) = (fun s : ℝ => 1 - id s) ^ 5 := rfl
        rw [hfun]
        convert h using 1
        simp
      convert h1.fun_mul h2 using 1
      ring
    have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 4 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4 : ℝ)) ?_ ?_ ?_
      · exact fun x _ => (hg_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hg_deriv x).deriv]
        have hx0 : 0 ≤ x := hx'.1
        have h1x : 0 ≤ 1 - x := by linarith [hx'.2]
        have h49 : 0 ≤ 4 - 9 * x := by linarith [hx'.2]
        positivity
    have hle := hg_mono ⟨hη0.le, hη4⟩ ⟨by norm_num, le_rfl⟩ hη4
    dsimp only [g] at hle
    norm_num at hle
    linarith
  have hpow10 :
      (2 * Real.sqrt (η * (1 - η))) ^ 10 ≤
        (Real.exp (-(1 / 10 : ℝ) * Real.log (1 / η))) ^ 10 := by
    have hlhs : (2 * Real.sqrt (η * (1 - η))) ^ 10 = 1024 * η ^ 5 * (1 - η) ^ 5 := by
      have h2 : (2 * Real.sqrt (η * (1 - η))) ^ 10 =
          2 ^ 10 * ((Real.sqrt (η * (1 - η))) ^ 2) ^ 5 := by
        rw [mul_pow, ← pow_mul]
      rw [h2, Real.sq_sqrt (by nlinarith), mul_pow]
      norm_num
      ring
    have hrhs : (Real.exp (-(1 / 10 : ℝ) * Real.log (1 / η))) ^ 10 = η := by
      rw [← Real.exp_nat_mul]
      have harg : (10 : ℕ) * (-(1 / 10 : ℝ) * Real.log (1 / η)) = -Real.log (1 / η) := by
        push_cast
        ring
      rw [harg, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    rw [hlhs, hrhs]
    nlinarith [hpoly]
  by_contra hlt
  push Not at hlt
  have hstrict := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 10 ≠ 0)
  linarith

/-- Binary decision test extracted from a tomography protocol `P` distinguishing `ρ₀` and `ρ₁`:
accepts `H₁` (`true`) iff the output `ρhat` is strictly closer in trace distance to `ρ₁` than
to `ρ₀`. -/
private noncomputable def twoPointTest {n M : ℕ} (P : NonAdaptiveProtocol n M (QubitMatrix n))
    (ρ₀ ρ₁ : QubitMatrix n) : Transcript n M → PMF Bool :=
  fun τ =>
    (P.estimate τ).map fun ρhat =>
      decide (traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀)

/-- If `P` is `(c₀ * |α|, η)`-accurate over $\mathcal{F}_n(\alpha, \beta)$ with
$2 c_0 < 1 / \sqrt{2}$, then `twoPointTest` achieves type-I and type-II error both at most `η`
on the hard pair $(\rho^{(0)}, \rho^{(1)})$. -/
private theorem twoPointTest_errors_le {n M : ℕ} (hn : 1 ≤ n)
    {α : ℝ} {β : Fin (n - 1) → ℝ} (hα : α ≠ 0) (hphys : IsPhysicalFamily α β)
    {c₀ η : ℝ} (hc₀ : 2 * c₀ < 1 / Real.sqrt 2)
    (P : NonAdaptiveProtocol n M (QubitMatrix n))
    (hacc : P.IsAccurate α β hphys (c₀ * |α|) η) (u : PrefixString n) :
    let ρ₀ := prefixState α β (hardBasis0 u)
    let ρ₁ := prefixState α β (hardBasis1 u)
    let K := twoPointTest P ρ₀ ρ₁
    (((P.transcriptPMF ρ₀ (hphys.isDensityMatrix _)).bind K) true).toReal ≤ η ∧
    (((P.transcriptPMF ρ₁ (hphys.isDensityMatrix _)).bind K) false).toReal ≤ η := by
  intro ρ₀ ρ₁ K
  have hdist : traceDistance ρ₀ ρ₁ = |α| / Real.sqrt 2 :=
    (lem_hard_pair_prefix hn α β u).2
  have hαpos : 0 < |α| := abs_pos.mpr hα
  have hsep : 2 * (c₀ * |α|) < traceDistance ρ₀ ρ₁ := by
    rw [hdist]
    have hmul := mul_lt_mul_of_pos_right hc₀ hαpos
    have hrhs : 1 / Real.sqrt 2 * |α| = |α| / Real.sqrt 2 := by ring
    linarith
  have hacc_all := (NonAdaptiveProtocol.isAccurate_iff _ _ _ _ _ _).mp hacc
  have hbind_eq : ∀ (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ),
      (P.transcriptPMF ρ hρ).bind K =
        (P.outputPMF ρ hρ).map fun ρhat =>
          decide (traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀) := by
    intro ρ hρ
    rw [NonAdaptiveProtocol.outputPMF_eq, PMF.map_bind]
    rfl
  constructor
  · rw [hbind_eq ρ₀ (hphys.isDensityMatrix _)]
    have hsing :
        (((P.outputPMF ρ₀ (hphys.isDensityMatrix _)).map fun ρhat =>
            decide (traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀)) true).toReal =
        (((P.outputPMF ρ₀ (hphys.isDensityMatrix _)).toOuterMeasure
          {ρhat | traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀}).toReal) := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 2
      ext ρhat
      simp
    rw [hsing]
    have hsub :
        {ρhat : QubitMatrix n | traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀} ⊆
          {ρhat : QubitMatrix n | c₀ * |α| < traceDistance ρhat ρ₀} := by
      intro ρhat hlt
      simp only [Set.mem_ofPred_eq] at hlt ⊢
      have htri := traceDistance_triangle ρ₀ ρhat ρ₁
      rw [traceDistance_comm ρ₀ ρhat] at htri
      linarith
    have hmono :
        ((P.outputPMF ρ₀ (hphys.isDensityMatrix _)).toOuterMeasure
          {ρhat | traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀}).toReal ≤
        ((P.outputPMF ρ₀ (hphys.isDensityMatrix _)).toOuterMeasure
          {ρhat | c₀ * |α| < traceDistance ρhat ρ₀}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((P.outputPMF ρ₀ (hphys.isDensityMatrix _)).toOuterMeasure.mono hsub)
    exact hmono.trans (hacc_all (hardBasis0 u))
  · rw [hbind_eq ρ₁ (hphys.isDensityMatrix _)]
    have hsing :
        (((P.outputPMF ρ₁ (hphys.isDensityMatrix _)).map fun ρhat =>
            decide (traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀)) false).toReal =
        (((P.outputPMF ρ₁ (hphys.isDensityMatrix _)).toOuterMeasure
          {ρhat | ¬ (traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀)}).toReal) := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 2
      ext ρhat
      simp
    rw [hsing]
    have hsub :
        {ρhat : QubitMatrix n | ¬ (traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀)} ⊆
          {ρhat : QubitMatrix n | c₀ * |α| < traceDistance ρhat ρ₁} := by
      intro ρhat hnot
      simp only [Set.mem_ofPred_eq, not_lt] at hnot ⊢
      have htri := traceDistance_triangle ρ₀ ρhat ρ₁
      rw [traceDistance_comm ρ₀ ρhat] at htri
      linarith
    have hmono :
        ((P.outputPMF ρ₁ (hphys.isDensityMatrix _)).toOuterMeasure
          {ρhat | ¬ (traceDistance ρhat ρ₁ < traceDistance ρhat ρ₀)}).toReal ≤
        ((P.outputPMF ρ₁ (hphys.isDensityMatrix _)).toOuterMeasure
          {ρhat | c₀ * |α| < traceDistance ρhat ρ₁}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((P.outputPMF ρ₁ (hphys.isDensityMatrix _)).toOuterMeasure.mono hsub)
    exact hmono.trans (hacc_all (hardBasis1 u))

/-! ### Theorem 2: Non-adaptive lower bound (`thm:nonad_lb_full`, repaired with explicit `δ`) -/

/-- **Theorem 2 (repaired)** (`thm:nonad_lb_full`, `main.tex:225-253`):
there exist universal constants $c_0, c_1 > 0$ (explicitly $c_0 = 1/4$ and $c_1 = 1/15$) such
that for every $n \ge 1$, $\eta \in (0, 1/4]$, $\delta \in (0, 1)$, $\alpha \neq 0$, and $\beta$
with $\mathcal{F}_n(\alpha, \beta)$ physical and $\sum_{k=1}^{n-1} |\beta_k| \le 1 - \delta$,
every $(c_0 |\alpha|, \eta)$-accurate non-adaptive protocol must use at least
$$M_{\mathrm{nonad}} \ge c_1 \cdot \delta \cdot \frac{3^{n-1}}{\mathrm{kl}(\alpha)}
  \log\!\left(\frac{1}{\eta}\right)$$
copies (and hence at least $c_1 \cdot \delta \cdot \frac{3^{n-1}}{\alpha^2} \log(1/\eta)$ copies).
The linear factor $\delta$ is necessary: `FormalizationNotes.thm_nonad_lb_full_no_delta_indep_const`
proves that no universal constant $c_1 > 0$ independent of $\delta$ exists. -/
theorem thm_nonad_lb_full :
    ∃ (c₀ c₁ : ℝ), 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {n M : ℕ} (_hn : 1 ≤ n) {η δ α : ℝ} {β : Fin (n - 1) → ℝ},
        0 < η → η ≤ 1 / 4 → 0 < δ → δ < 1 → α ≠ 0 →
        (hphys : IsPhysicalFamily α β) →
        (∑ k : Fin (n - 1), |β k| ≤ 1 - δ) →
        ∀ (P : NonAdaptiveProtocol n M (QubitMatrix n)),
          P.IsAccurate α β hphys (c₀ * |α|) η →
          c₁ * δ * ((3 : ℝ) ^ (n - 1) / binaryKL α) * Real.log (1 / η) ≤ (M : ℝ) := by
  refine ⟨1 / 4, 1 / 15, by norm_num, by norm_num, ?_⟩
  intro n M hn η δ α β hη0 hη4 hδ0 _hδ1 hα hphys hsum P hacc
  have hc₀_lt : 2 * (1 / 4 : ℝ) < 1 / Real.sqrt 2 := by
    have hsq : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  have hlog_pos : 0 < Real.log (1 / η) := by
    apply Real.log_pos
    rw [one_lt_div hη0]
    linarith
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · exfalso
    let u0 : PrefixString n := fun _ => .X
    let ρ₀ := prefixState α β (hardBasis0 u0)
    let ρ₁ := prefixState α β (hardBasis1 u0)
    have hρ₀ := hphys.isDensityMatrix (hardBasis0 u0)
    have hρ₁ := hphys.isDensityMatrix (hardBasis1 u0)
    have htr_eq : P.transcriptPMF ρ₀ hρ₀ = P.transcriptPMF ρ₁ hρ₁ := by
      ext τ
      rw [NonAdaptiveProtocol.transcriptPMF_eq, NonAdaptiveProtocol.transcriptPMF_eq]
      congr 1
    have herr := twoPointTest_errors_le hn hα hphys hc₀_lt P hacc u0
    let K := twoPointTest P ρ₀ ρ₁
    have hdp := bhattacharyya_le_bind_bool
      (P.transcriptPMF ρ₀ hρ₀) (P.transcriptPMF ρ₁ hρ₁) K
    have htest : bhattacharyya ((P.transcriptPMF ρ₀ hρ₀).bind K)
        ((P.transcriptPMF ρ₁ hρ₁).bind K) ≤
        Real.exp (-(1 / 10 : ℝ) * Real.log (1 / η)) :=
      bhattacharyya_bool_testing_le hη0 hη4 herr.1 herr.2
    rw [htr_eq, bhattacharyya_self] at hdp
    rw [htr_eq] at htest
    have hlt1 : Real.exp (-(1 / 10 : ℝ) * Real.log (1 / η)) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith
    linarith
  · have hM1 : 1 ≤ M := hMpos
    obtain ⟨ustar, hmu_rare⟩ := lem_rare_cylinder hn hM1 P
    let ρ₀ := prefixState α β (hardBasis0 ustar)
    let ρ₁ := prefixState α β (hardBasis1 ustar)
    have hρ₀ := hphys.isDensityMatrix (hardBasis0 ustar)
    have hρ₁ := hphys.isDensityMatrix (hardBasis1 ustar)
    have herr := twoPointTest_errors_le hn hα hphys hc₀_lt P hacc ustar
    let K := twoPointTest P ρ₀ ρ₁
    have hupper :
        bhattacharyya (P.transcriptPMF ρ₀ hρ₀) (P.transcriptPMF ρ₁ hρ₁) ≤
          Real.exp (-(1 / 10 : ℝ) * Real.log (1 / η)) :=
      (bhattacharyya_le_bind_bool _ _ K).trans
        (bhattacharyya_bool_testing_le hη0 hη4 herr.1 herr.2)
    have hone : ∀ b : BasisString n,
        0 < bhattacharyya (bornPMF b ρ₀ hρ₀) (bornPMF b ρ₁ hρ₁) ∧
        -Real.log (bhattacharyya (bornPMF b ρ₀ hρ₀) (bornPMF b ρ₁ hρ₁)) ≤
          if b ∈ prefixCylinder ustar then (Real.sqrt 2 / δ) * binaryKL α else 0 := by
      intro b
      by_cases hmem : b ∈ prefixCylinder ustar
      · rw [ite_eq_left hmem]
        by_cases h0 : b = hardBasis0 ustar
        · refine oneShot_neg_log_bhattacharyya_le hn hphys ustar hδ0 b (Or.inl h0) ?_
          intro o
          rw [h0, hardBasis0_eq]
          exact baseline_lower_bound_of_sum_abs_beta hsum ustar .X o
        · by_cases h1 : b = hardBasis1 ustar
          · refine oneShot_neg_log_bhattacharyya_le hn hphys ustar hδ0 b (Or.inr h1) ?_
            intro o
            rw [h1, hardBasis1_eq]
            exact baseline_lower_bound_of_sum_abs_beta hsum ustar .Y o
          · have hZ := eq_hardBasisZ_of_mem_prefixCylinder hn ustar hmem h0 h1
            have hEq := (lem_outside_cylinder_coincide hn hphys ustar b (Or.inr hZ)).1
            rw [hEq, bhattacharyya_self, Real.log_one, neg_zero]
            have hkl_nonneg : 0 ≤ binaryKL α :=
              le_trans (by positivity : 0 ≤ α ^ 2 / 2)
                (half_sq_le_binaryKL (abs_alpha_le_one_of_physical hn hphys))
            exact ⟨zero_lt_one, by positivity⟩
      · rw [ite_eq_right hmem]
        have hEq := (lem_outside_cylinder_coincide hn hphys ustar b (Or.inl hmem)).1
        rw [hEq, bhattacharyya_self, Real.log_one, neg_zero]
        exact ⟨zero_lt_one, le_rfl⟩
    let E : (Fin M → BasisString n) → ℝ := fun B =>
      ∑ t : Fin M, Real.log (bhattacharyya (bornPMF (B t) ρ₀ hρ₀) (bornPMF (B t) ρ₁ hρ₁))
    have hprod_eq_exp : ∀ B : Fin M → BasisString n,
        (∏ t : Fin M, bhattacharyya (bornPMF (B t) ρ₀ hρ₀) (bornPMF (B t) ρ₁ hρ₁)) =
          Real.exp (E B) := by
      intro B
      dsimp only [E]
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun t _ => (Real.exp_log (hone (B t)).1).symm
    have hlower_jensen :
        Real.exp (∑ B : Fin M → BasisString n, (P.schedule B).toReal * E B) ≤
          bhattacharyya (P.transcriptPMF ρ₀ hρ₀) (P.transcriptPMF ρ₁ hρ₁) := by
      rw [bhattacharyya_nonAdaptive_transcript]
      simp_rw [hprod_eq_exp]
      have hconv := ConvexOn.map_sum_le (convexOn_exp) (t := Finset.univ)
        (w := fun B => (P.schedule B).toReal) (p := E)
        (fun _ _ => ENNReal.toReal_nonneg)
        (Cslib.Probability.PMF.sum_toReal P.schedule)
        (fun _ _ => Set.mem_univ _)
      simpa only [smul_eq_mul] using hconv
    have hneg_sum :
        -(∑ B : Fin M → BasisString n, (P.schedule B).toReal * E B) ≤
          (Real.sqrt 2 / δ) * (M : ℝ) * (3 : ℝ)⁻¹ ^ (n - 1) * binaryKL α := by
      have hrew :
          -(∑ B : Fin M → BasisString n, (P.schedule B).toReal * E B) =
          ∑ t : Fin M, ∑ b : BasisString n,
            (P.schedule.toOuterMeasure {B | B t = b}).toReal *
              (-Real.log (bhattacharyya (bornPMF b ρ₀ hρ₀) (bornPMF b ρ₁ hρ₁))) := by
        have h1 :
            -(∑ B : Fin M → BasisString n, (P.schedule B).toReal * E B) =
            ∑ B : Fin M → BasisString n, ∑ t : Fin M,
              (P.schedule B).toReal *
                (-Real.log (bhattacharyya (bornPMF (B t) ρ₀ hρ₀) (bornPMF (B t) ρ₁ hρ₁))) := by
          dsimp only [E]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hmeas : ∀ b : BasisString n,
            (P.schedule.toOuterMeasure {B | B t = b}).toReal =
              ∑ B : Fin M → BasisString n, (P.schedule B).toReal * if B t = b then 1 else 0 :=
          fun b => by
            simpa only [Set.mem_ofPred_eq] using
              Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite P.schedule {B | B t = b}
        simp_rw [hmeas, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.sum_eq_single (B t)]
        · simp
        · intro b _ hbne
          simp [hbne.symm]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      rw [hrew]
      have hkl_nonneg : 0 ≤ binaryKL α :=
        le_trans (by positivity : 0 ≤ α ^ 2 / 2)
          (half_sq_le_binaryKL (abs_alpha_le_one_of_physical hn hphys))
      have hbd1 :
          (∑ t : Fin M, ∑ b : BasisString n,
            (P.schedule.toOuterMeasure {B | B t = b}).toReal *
              (-Real.log (bhattacharyya (bornPMF b ρ₀ hρ₀) (bornPMF b ρ₁ hρ₁)))) ≤
          (∑ t : Fin M, ∑ b ∈ prefixCylinder ustar,
            (P.schedule.toOuterMeasure {B | B t = b}).toReal *
              ((Real.sqrt 2 / δ) * binaryKL α)) := by
        refine Finset.sum_le_sum fun t _ => ?_
        calc
          ∑ b : BasisString n,
              (P.schedule.toOuterMeasure {B | B t = b}).toReal *
                (-Real.log (bhattacharyya (bornPMF b ρ₀ hρ₀) (bornPMF b ρ₁ hρ₁)))
              ≤ ∑ b : BasisString n,
                  (P.schedule.toOuterMeasure {B | B t = b}).toReal *
                    (if b ∈ prefixCylinder ustar then (Real.sqrt 2 / δ) * binaryKL α else 0) :=
                Finset.sum_le_sum fun b _ =>
                  mul_le_mul_of_nonneg_left (hone b).2 ENNReal.toReal_nonneg
          _ = ∑ b ∈ prefixCylinder ustar,
                (P.schedule.toOuterMeasure {B | B t = b}).toReal *
                  ((Real.sqrt 2 / δ) * binaryKL α) := by
                simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      refine hbd1.trans ?_
      rw [Finset.sum_comm]
      have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM1)
      have halloc : ∀ b : BasisString n,
          (∑ t : Fin M, (P.schedule.toOuterMeasure {B | B t = b}).toReal) =
            (M : ℝ) * P.allocation b := by
        intro b
        rw [NonAdaptiveProtocol.allocation_eq, ← mul_assoc, mul_inv_cancel₀ hMne, one_mul]
      calc
        ∑ b ∈ prefixCylinder ustar, ∑ t : Fin M,
            (P.schedule.toOuterMeasure {B | B t = b}).toReal *
              ((Real.sqrt 2 / δ) * binaryKL α)
            = (∑ b ∈ prefixCylinder ustar,
                ∑ t : Fin M, (P.schedule.toOuterMeasure {B | B t = b}).toReal) *
                ((Real.sqrt 2 / δ) * binaryKL α) := by
              simp_rw [← Finset.sum_mul]
        _ = ((M : ℝ) * ∑ b ∈ prefixCylinder ustar, P.allocation b) *
              ((Real.sqrt 2 / δ) * binaryKL α) := by
              simp_rw [halloc, ← Finset.mul_sum]
        _ ≤ ((M : ℝ) * (3 : ℝ)⁻¹ ^ (n - 1)) * ((Real.sqrt 2 / δ) * binaryKL α) := by
              gcongr
        _ = (Real.sqrt 2 / δ) * (M : ℝ) * (3 : ℝ)⁻¹ ^ (n - 1) * binaryKL α := by ring
    have hexp_chain :
        Real.exp (∑ B : Fin M → BasisString n, (P.schedule B).toReal * E B) ≤
          Real.exp (-(1 / 10 : ℝ) * Real.log (1 / η)) :=
      hlower_jensen.trans hupper
    have hlog_ineq : (1 / 10 : ℝ) * Real.log (1 / η) ≤
        -(∑ B : Fin M → BasisString n, (P.schedule B).toReal * E B) := by
      have h := Real.exp_le_exp.mp hexp_chain
      linarith
    have hcomb : (1 / 10 : ℝ) * Real.log (1 / η) ≤
        (Real.sqrt 2 / δ) * (M : ℝ) * (3 : ℝ)⁻¹ ^ (n - 1) * binaryKL α :=
      hlog_ineq.trans hneg_sum
    have hkl_pos : 0 < binaryKL α :=
      binaryKL_pos (abs_alpha_le_one_of_physical hn hphys) hα
    have hsqrt2_lt : 10 * Real.sqrt 2 ≤ 15 := by
      have hsq : (10 * Real.sqrt 2) ^ 2 ≤ 15 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n - 1) := by positivity
    have hM_ge : (δ / (10 * Real.sqrt 2)) * ((3 : ℝ) ^ (n - 1) / binaryKL α) *
        Real.log (1 / η) ≤ (M : ℝ) := by
      rw [inv_pow] at hcomb
      have hmul := mul_le_mul_of_nonneg_left hcomb
        (by positivity : 0 ≤ δ * (3 : ℝ) ^ (n - 1) / (Real.sqrt 2 * binaryKL α))
      have hsne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hlhs :
          δ * (3 : ℝ) ^ (n - 1) / (Real.sqrt 2 * binaryKL α) *
            ((1 / 10 : ℝ) * Real.log (1 / η)) =
          (δ / (10 * Real.sqrt 2)) * ((3 : ℝ) ^ (n - 1) / binaryKL α) * Real.log (1 / η) := by
        field_simp [hsne, hkl_pos.ne']
      have hrhs :
          δ * (3 : ℝ) ^ (n - 1) / (Real.sqrt 2 * binaryKL α) *
            (Real.sqrt 2 / δ * (M : ℝ) * ((3 : ℝ) ^ (n - 1))⁻¹ * binaryKL α) = (M : ℝ) := by
        field_simp [hδ0.ne', hsne, hkl_pos.ne', h3pos.ne']
      linarith
    have hconst : (1 / 15 : ℝ) * δ ≤ δ / (10 * Real.sqrt 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hstep := mul_le_mul_of_nonneg_right hconst
      (by positivity : 0 ≤ ((3 : ℝ) ^ (n - 1) / binaryKL α) * Real.log (1 / η))
    linarith

/-- **Theorem 2, KL-route variant for $|\alpha| \le \delta / 2$**:
following the paper's exact KL chain rule (`lem_kl_contract_nonad` + `lem_testing_KL_lower`),
for $|\alpha| \le \delta / 2$ the lower bound holds with explicit constants $c_0 = 1/4$ and
$c_1 = 1/8$ (and yields the explicit $\Omega(3^n \alpha^{-2} \log(1/\eta))$ bound). -/
theorem thm_nonad_lb_full_small_alpha {n M : ℕ} (hn : 1 ≤ n)
    {η δ α : ℝ} {β : Fin (n - 1) → ℝ}
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) (hδ0 : 0 < δ) (hα : α ≠ 0) (hαδ : |α| ≤ δ / 2)
    (hphys : IsPhysicalFamily α β) (hsum : ∑ k : Fin (n - 1), |β k| ≤ 1 - δ)
    (P : NonAdaptiveProtocol n M (QubitMatrix n))
    (hacc : P.IsAccurate α β hphys ((1 / 4 : ℝ) * |α|) η) :
    (1 / 8 : ℝ) * δ * ((3 : ℝ) ^ (n - 1) / binaryKL α) * Real.log (1 / η) ≤ (M : ℝ) ∧
    (1 / 8 : ℝ) * δ * ((3 : ℝ) ^ (n - 1) / α ^ 2) * Real.log (1 / η) ≤ (M : ℝ) := by
  have hc₀_lt : 2 * (1 / 4 : ℝ) < 1 / Real.sqrt 2 := by
    have hsq : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  have hlog_pos : 0 < Real.log (1 / η) := by
    apply Real.log_pos
    rw [one_lt_div hη0]
    linarith
  have hkl_pos : 0 < binaryKL α := binaryKL_pos (abs_alpha_le_one_of_physical hn hphys) hα
  have hkl_le : binaryKL α ≤ α ^ 2 := binaryKL_le_sq (abs_alpha_le_one_of_physical hn hphys)
  have hM1 : 1 ≤ M := by
    by_contra h0
    have hMeq : M = 0 := by omega
    subst hMeq
    let u0 : PrefixString n := fun _ => .X
    let ρ₀ := prefixState α β (hardBasis0 u0)
    let ρ₁ := prefixState α β (hardBasis1 u0)
    have hρ₀ := hphys.isDensityMatrix (hardBasis0 u0)
    have hρ₁ := hphys.isDensityMatrix (hardBasis1 u0)
    have htr_eq : P.transcriptPMF ρ₀ hρ₀ = P.transcriptPMF ρ₁ hρ₁ := by
      ext τ
      rw [NonAdaptiveProtocol.transcriptPMF_eq, NonAdaptiveProtocol.transcriptPMF_eq]
      congr 1
    have herr := twoPointTest_errors_le hn hα hphys hc₀_lt P hacc u0
    let testK : Kernel (Transcript n 0) Bool :=
      Kernel.ofFunOfCountable fun τ => (twoPointTest P ρ₀ ρ₁ τ).toMeasure
    have : IsMarkovKernel testK := ⟨fun τ => by
      change IsProbabilityMeasure (twoPointTest P ρ₀ ρ₁ τ).toMeasure; infer_instance⟩
    have hcomp_eq : ∀ (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ),
        testK ∘ₘ (P.transcriptPMF ρ hρ).toMeasure =
          ((P.transcriptPMF ρ hρ).bind (twoPointTest P ρ₀ ρ₁)).toMeasure := by
      intro ρ hρ
      refine Measure.ext_of_singleton fun c => ?_
      rw [Measure.bind_apply (measurableSet_singleton _) testK.aemeasurable, lintegral_fintype,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bind_apply,
        tsum_fintype]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change (twoPointTest P ρ₀ ρ₁ τ).toMeasure {c} * (P.transcriptPMF ρ hρ).toMeasure {τ} = _
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
    have hI : (testK ∘ₘ (P.transcriptPMF ρ₀ hρ₀).toMeasure).real {true} ≤ η := by
      rw [hcomp_eq, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact herr.1
    have hII : (testK ∘ₘ (P.transcriptPMF ρ₁ hρ₁).toMeasure).real {false} ≤ η := by
      rw [hcomp_eq, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact herr.2
    have hkl := lem_testing_KL_lower
      (P.transcriptPMF ρ₀ hρ₀).toMeasure (P.transcriptPMF ρ₁ hρ₁).toMeasure testK hη0 hη4 hI hII
    rw [htr_eq, klDiv_self] at hkl
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (1 / η)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact not_lt_of_ge hkl hpos
  obtain ⟨ustar, hmu_rare⟩ := lem_rare_cylinder hn hM1 P
  let ρ₀ := prefixState α β (hardBasis0 ustar)
  let ρ₁ := prefixState α β (hardBasis1 ustar)
  have hρ₀ := hphys.isDensityMatrix (hardBasis0 ustar)
  have hρ₁ := hphys.isDensityMatrix (hardBasis1 ustar)
  have herr := twoPointTest_errors_le hn hα hphys hc₀_lt P hacc ustar
  let testK : Kernel (Transcript n M) Bool :=
    Kernel.ofFunOfCountable fun τ => (twoPointTest P ρ₀ ρ₁ τ).toMeasure
  have : IsMarkovKernel testK := ⟨fun τ => by
    change IsProbabilityMeasure (twoPointTest P ρ₀ ρ₁ τ).toMeasure; infer_instance⟩
  have hcomp_eq : ∀ (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ),
      testK ∘ₘ (P.transcriptPMF ρ hρ).toMeasure =
        ((P.transcriptPMF ρ hρ).bind (twoPointTest P ρ₀ ρ₁)).toMeasure := by
    intro ρ hρ
    refine Measure.ext_of_singleton fun c => ?_
    rw [Measure.bind_apply (measurableSet_singleton _) testK.aemeasurable, lintegral_fintype,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.bind_apply,
      tsum_fintype]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change (twoPointTest P ρ₀ ρ₁ τ).toMeasure {c} * (P.transcriptPMF ρ hρ).toMeasure {τ} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
  have hI : (testK ∘ₘ (P.transcriptPMF ρ₀ hρ₀).toMeasure).real {true} ≤ η := by
    rw [hcomp_eq, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact herr.1
  have hII : (testK ∘ₘ (P.transcriptPMF ρ₁ hρ₁).toMeasure).real {false} ≤ η := by
    rw [hcomp_eq, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact herr.2
  have hlow := lem_testing_KL_lower (P.transcriptPMF ρ₀ hρ₀).toMeasure
    (P.transcriptPMF ρ₁ hρ₁).toMeasure testK hη0 hη4 hI hII
  have hhigh := lem_kl_contract_nonad hn hM1 hphys P ustar hδ0 hαδ
    (fun o => by rw [hardBasis0_eq]; exact baseline_lower_bound_of_sum_abs_beta hsum ustar .X o)
    (fun o => by rw [hardBasis1_eq]; exact baseline_lower_bound_of_sum_abs_beta hsum ustar .Y o)
  have hcomb_enn := hlow.trans hhigh
  have hcomb_real :
      (1 / 4 : ℝ) * Real.log (1 / η) ≤
        (2 / δ) * (M : ℝ) * (∑ b ∈ prefixCylinder ustar, P.allocation b) * binaryKL α := by
    have hnn : 0 ≤ (2 / δ) * (M : ℝ) *
        (∑ b ∈ prefixCylinder ustar, P.allocation b) * binaryKL α := by
      have halloc_nn : 0 ≤ ∑ b ∈ prefixCylinder ustar, P.allocation b :=
        Finset.sum_nonneg fun b _ => P.allocation_nonneg b
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hcomb_enn
  have hcomb :
      (1 / 4 : ℝ) * Real.log (1 / η) ≤
        (2 / δ) * (M : ℝ) * ((3 : ℝ) ^ (n - 1))⁻¹ * binaryKL α := by
    refine hcomb_real.trans ?_
    rw [← inv_pow]
    gcongr
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (n - 1) := by positivity
  have hbound1 :
      (1 / 8 : ℝ) * δ * ((3 : ℝ) ^ (n - 1) / binaryKL α) * Real.log (1 / η) ≤ (M : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (by positivity : 0 ≤ δ * (3 : ℝ) ^ (n - 1) / (2 * binaryKL α))
    have hlhs :
        δ * (3 : ℝ) ^ (n - 1) / (2 * binaryKL α) * ((1 / 4 : ℝ) * Real.log (1 / η)) =
        (1 / 8 : ℝ) * δ * ((3 : ℝ) ^ (n - 1) / binaryKL α) * Real.log (1 / η) := by
      field_simp [hkl_pos.ne']
      norm_num
    have hrhs :
        δ * (3 : ℝ) ^ (n - 1) / (2 * binaryKL α) *
          (2 / δ * (M : ℝ) * ((3 : ℝ) ^ (n - 1))⁻¹ * binaryKL α) = (M : ℝ) := by
      field_simp [hδ0.ne', hkl_pos.ne', h3pos.ne']
    linarith
  refine ⟨hbound1, ?_⟩
  have hdiv_le : (3 : ℝ) ^ (n - 1) / α ^ 2 ≤ (3 : ℝ) ^ (n - 1) / binaryKL α :=
    div_le_div_of_nonneg_left h3pos.le hkl_pos hkl_le
  have hstep := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ (1 / 8 : ℝ) * δ)
  have hstep2 := mul_le_mul_of_nonneg_right hstep hlog_pos.le
  linarith

/-- **Theorem 2, contrapositive form** (`main.tex:250-252`):
for every non-adaptive protocol using strictly fewer than the required number of copies, there
exists a state $\rho_{b^\star} \in \mathcal{F}_n(\alpha, \beta)$ whose error probability exceeds
(and hence is at least) $\eta$. -/
theorem thm_nonad_lb_full_contrapositive :
    ∃ (c₀ c₁ : ℝ), 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {n M : ℕ} (_hn : 1 ≤ n) {η δ α : ℝ} {β : Fin (n - 1) → ℝ},
        0 < η → η ≤ 1 / 4 → 0 < δ → δ < 1 → α ≠ 0 →
        (hphys : IsPhysicalFamily α β) →
        (∑ k : Fin (n - 1), |β k| ≤ 1 - δ) →
        ∀ (P : NonAdaptiveProtocol n M (QubitMatrix n)),
          (M : ℝ) < c₁ * δ * ((3 : ℝ) ^ (n - 1) / binaryKL α) * Real.log (1 / η) →
          ∃ bstar : BasisString n,
            η ≤ ((P.outputPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)).toOuterMeasure
              {ρhat | c₀ * |α| < traceDistance ρhat (prefixState α β bstar)}).toReal := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hlb⟩ := thm_nonad_lb_full
  refine ⟨c₀, c₁, hc₀, hc₁, ?_⟩
  intro n M hn η δ α β hη0 hη4 hδ0 hδ1 hα hphys hsum P hM
  by_contra hnot
  push Not at hnot
  have hacc : P.IsAccurate α β hphys (c₀ * |α|) η :=
    (NonAdaptiveProtocol.isAccurate_iff _ _ _ _ _ _).mpr fun b => (hnot b).le
  exact not_le_of_gt hM (hlb hn hη0 hη4 hδ0 hδ1 hα hphys hsum P hacc)

end Papers.arxiv_2604_26043
