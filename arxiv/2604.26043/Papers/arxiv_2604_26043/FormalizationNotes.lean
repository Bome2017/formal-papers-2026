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

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2604_26043.Defs
public import Papers.arxiv_2604_26043.NonAdaptiveKL
public import Papers.arxiv_2604_26043.Separation

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_26043.AdaptiveUpper
import Papers.arxiv_2604_26043.NonAdaptiveLower
import Papers.arxiv_2604_26043.PrefixFamily
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Formalization Notes: Counterexamples and Non-Vacuity Witnesses (`arXiv:2604.26043`)

This module records machine-checked witnesses accompanying the `## Formalization Notes` section of
`Papers/arxiv_2604_26043/README.md`, together with unconditional joint-hypothesis non-vacuity
witnesses for the main theorems.

## Main results

* `lem_kl_contract_nonad_infinite_counterexample`: shows that Lemma 7 (`lem:kl_contract_nonad`,
  `main.tex:1069-1093`) cannot hold as literally stated without a small-signal condition such as
  $|\alpha| < \delta$: at $n = 2$, $\delta = 1/2$, $\beta_1 = 1/2$, $\alpha = 1/2$, $M = 1$,
  measuring $b^{(1)} = (X, Y)$ yields $D_{\mathrm{KL}}(P^{(0)} \| P^{(1)}) = +\infty$.
* `lem_kl_contract_nonad_no_delta_indep_const`: shows that even when $|\alpha| \le \delta / 2$
  and $\mu(\mathcal{B}_{u^\star}) = 3^{-(n-1)}$, no $\delta$-independent constant $C$ can bound
  $D_{\mathrm{KL}}(P^{(0)} \| P^{(1)}) \le C M \mu(\mathcal{B}_{u^\star}) \mathrm{kl}(\alpha)$:
  the ratio diverges as $\Omega(1 / \delta)$ when $\delta \to 0^+$.
* `thm_nonad_lb_full_no_delta_indep_const`: shows that Theorem 2 (`thm:nonad_lb_full`,
  `main.tex:225-253`) cannot hold with a universal constant $c_1 > 0$ independent of $\delta$:
  for any $c_0, c_1 > 0$, taking $n = 2$, $\eta = 1/4$, $\beta_1 = 1 - \delta$, $\alpha = \delta$
  with $\delta$ small enough admits a $(c_0 |\alpha|, \eta)$-accurate non-adaptive protocol using
  $M = O(1 / \delta) < c_1 \frac{3^{n-1}}{\mathrm{kl}(\alpha)} \log(1/\eta)$ copies.
* `nonvacuity_witness_adaptive_and_separation`, `nonvacuity_witness_thm_nonad_lb_full`:
  unconditional joint-hypothesis non-vacuity witnesses on concrete multi-qubit instances
  confirming that all standing and local hypotheses of Theorems 1–2 and Corollaries 1–2 are
  simultaneously satisfiable on non-degenerate states and protocols.
-/

public section

namespace Papers.arxiv_2604_26043

open Finset Cslib.Quantum MeasureTheory InformationTheory
open scoped BigOperators ENNReal NNReal

/-! ### Helper calculations for `n = 2` counterexamples -/

/-- Outcome bit string `o₀ = (1, 0)` (in `{false ↦ 0, true ↦ 1}`) on `n = 2` qubits, which
satisfies $S_1(o_0) = -1$ and $S_2(o_0) = -1$. -/
private def zeroOutcome2 : Outcome 2 :=
  fun i => decide (i.1 = 0)

/-- Outcome bit string `o₁ = (1, 1)` on `n = 2` qubits, which satisfies $S_1(o_1) = -1$ and
$S_2(o_1) = +1$. -/
private def plusOutcome2 : Outcome 2 :=
  ![true, true]

private theorem prefixStat_one_zeroOutcome2 : prefixStat 1 zeroOutcome2 = -1 := by
  rw [prefixStat_eq_prod, Fin.prod_univ_two]
  simp [zeroOutcome2]

private theorem prefixStat_two_zeroOutcome2 : prefixStat 2 zeroOutcome2 = -1 := by
  rw [prefixStat_eq_prod, Fin.prod_univ_two]
  simp [zeroOutcome2]

private theorem prefixStat_one_plusOutcome2 : prefixStat 1 plusOutcome2 = -1 := by
  rw [prefixStat_eq_prod, Fin.prod_univ_two]
  simp [plusOutcome2]

private theorem prefixStat_two_plusOutcome2 : prefixStat 2 plusOutcome2 = 1 := by
  rw [prefixStat_eq_prod, Fin.prod_univ_two]
  simp [plusOutcome2]

/-- Exact Born-rule probability of `zeroOutcome2` on `prefixState δ (fun _ => 1 - δ) bstar`
when measuring basis `b`: equals `0` if `b = bstar`, `δ / 4` if `b 0 = bstar 0` and `b ≠ bstar`,
and `1 / 4` if `b 0 ≠ bstar 0`. -/
private theorem bornProb_zeroOutcome2_boundary (δ : ℝ) (b bstar : BasisString 2) :
    bornProb b (prefixState δ (fun _ => 1 - δ) bstar) zeroOutcome2 =
      if b = bstar then 0 else if b 0 = bstar 0 then δ / 4 else 1 / 4 := by
  rw [bornProb_eq_re_trace, prefixState_eq_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add, Matrix.mul_one,
    Fin.sum_univ_one, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul]
  have hproj : (productProj b zeroOutcome2).trace = 1 := by
    rw [productProj_eq_tensorProd, trace_tensorProd]
    simp
  have hpref1 :
      (productProj b zeroOutcome2 * prefixPauli bstar 1).trace =
        if b 0 = bstar 0 then (-1 : ℂ) else 0 := by
    rw [trace_productProj_mul_prefixPauli, prefixStat_one_zeroOutcome2]
    have hiff : (∀ i : Fin 2, i.1 < 1 → b i = bstar i) ↔ b 0 = bstar 0 := by
      constructor
      · intro h; exact h 0 (by omega)
      · intro h i hi
        have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0
        exact h
    by_cases h0 : b 0 = bstar 0
    · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0]
      norm_num
    · rw [ite_eq_right (fun h => h0 (hiff.mp h)), ite_eq_right h0]
  have hfull :
      (productProj b zeroOutcome2 * prefixPauli bstar 2).trace =
        if b = bstar then (-1 : ℂ) else 0 := by
    rw [trace_productProj_mul_prefixPauli_full, prefixStat_two_zeroOutcome2]
    split_ifs <;> norm_num
  rw [Fin.val_zero, zero_add, hproj, hpref1, hfull]
  by_cases hbb : b = bstar
  · subst hbb
    simp only [↓reduceIte, smul_eq_mul]
    have hzero : ((1 : ℂ) + ((1 - δ : ℝ) : ℂ) * (-1) + (δ : ℂ) * (-1)) = 0 := by
      push_cast
      ring
    rw [hzero, mul_zero, Complex.zero_re]
  · rw [ite_eq_right hbb, ite_eq_right hbb]
    by_cases h0 : b 0 = bstar 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      simp only [smul_eq_mul, mul_zero, add_zero]
      have heq :
          (((2 ^ 2 : ℕ) : ℂ)⁻¹ * (1 + ((1 - δ : ℝ) : ℂ) * (-1))) = ((δ / 4 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq, Complex.ofReal_re]
    · rw [ite_eq_right h0, ite_eq_right h0]
      simp only [smul_eq_mul, mul_zero, add_zero]
      have heq : (((2 ^ 2 : ℕ) : ℂ)⁻¹ * (1 : ℂ)) = ((1 / 4 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq, Complex.ofReal_re]

/-- Cylinder-event probability under a finite product PMF `PMF.pi`: the probability that every
coordinate `t` falls in `S t` equals the product of the per-coordinate probabilities. -/
private theorem toOuterMeasure_pi_cylinder {M : ℕ} {α : Type*} [Finite α]
    (ps : Fin M → PMF α) (S : Fin M → Set α) :
    (Cslib.Probability.PMF.pi ps).toOuterMeasure {O | ∀ t : Fin M, O t ∈ S t} =
      ∏ t : Fin M, (ps t).toOuterMeasure (S t) := by
  classical
  let _ := Fintype.ofFinite α
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hrhs : ∀ t : Fin M,
      (ps t).toOuterMeasure (S t) = ∑ a : α, if a ∈ S t then ps t a else 0 := by
    intro t
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a ∈ S t <;> simp [h]
  simp_rw [hrhs]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun O _ => ?_
  by_cases hO : ∀ t : Fin M, O t ∈ S t
  · have hmem : O ∈ {O' : Fin M → α | ∀ t : Fin M, O' t ∈ S t} := hO
    rw [Set.indicator_of_mem hmem, Cslib.Probability.PMF.pi_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [ite_eq_left (hO t)]
  · have hmem : O ∉ {O' : Fin M → α | ∀ t : Fin M, O' t ∈ S t} := hO
    rw [Set.indicator_of_notMem hmem]
    push Not at hO
    obtain ⟨t, ht⟩ := hO
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm

/-! ### Counterexample 1: Lemma 7 gives `D_KL = +∞` without `|α| < δ` -/

/-- **Counterexample 1 (Lemma 7 without small-signal hypothesis)** (`lem:kl_contract_nonad`,
`main.tex:1069-1093`):
at $n = 2$, $\delta = 1/2$, $\beta_1 = 1/2$, $\alpha = 1/2$, $M = 1$, and deterministic
non-adaptive protocol measuring $b^{(1)} = (X, Y)$, all hypotheses explicitly stated in Lemma 7
hold (the family is physical and $p(o \mid b, \rho_{\mathrm{pref}}) \ge \delta \cdot 2^{-n}$),
yet the transcript KL divergence $D_{\mathrm{KL}}(P^{(0)}_{\mu, 1} \| P^{(1)}_{\mu, 1})$ equals
$+\infty$ because outcome $o_0 = (1, 0)$ has probability $1/8 > 0$ under $\rho^{(0)}$ and $0$
under $\rho^{(1)}$. -/
theorem lem_kl_contract_nonad_infinite_counterexample :
    let n := 2
    let δ : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let β : Fin (n - 1) → ℝ := fun _ => 1 / 2
    let u : PrefixString n := fun _ => .X
    ∃ (hphys : IsPhysicalFamily α β) (P : NonAdaptiveProtocol n 1 Unit),
      (∑ k : Fin (n - 1), |β k| ≤ 1 - δ) ∧
      (∀ o : Outcome n, δ * (2 ^ n : ℝ)⁻¹ ≤ bornProb (hardBasis0 u) (prefixOnlyState β u) o) ∧
      (∀ o : Outcome n, δ * (2 ^ n : ℝ)⁻¹ ≤ bornProb (hardBasis1 u) (prefixOnlyState β u) o) ∧
      klDiv
        (P.transcriptPMF (prefixState α β (hardBasis0 u)) (hphys.isDensityMatrix _)).toMeasure
        (P.transcriptPMF (prefixState α β (hardBasis1 u)) (hphys.isDensityMatrix _)).toMeasure =
          ⊤ := by
  intro n δ α β u
  have hsum_eq : ∑ k : Fin (n - 1), |β k| = 1 / 2 := by
    dsimp only [n, β]
    rw [Fin.sum_univ_one]
    norm_num
  have hsum : ∑ k : Fin (n - 1), |β k| ≤ 1 - δ := by
    rw [hsum_eq]
    norm_num [δ]
  have hphys : IsPhysicalFamily α β := by
    apply lem_prefix_family_physicality (by decide : 1 ≤ n)
    have hα : |α| = 1 / 2 := by norm_num [α]
    rw [hα, hsum_eq]
    norm_num
  let P : NonAdaptiveProtocol n 1 Unit :=
    { schedule := PMF.pure (fun _ => hardBasis1 u)
      estimate := fun _ => PMF.pure () }
  refine ⟨hphys, P, hsum, ?_, ?_, ?_⟩
  · intro o
    rw [hardBasis0_eq]
    exact baseline_lower_bound_of_sum_abs_beta hsum u .X o
  · intro o
    rw [hardBasis1_eq]
    exact baseline_lower_bound_of_sum_abs_beta hsum u .Y o
  · let ρ₀ := prefixState α β (hardBasis0 u)
    let ρ₁ := prefixState α β (hardBasis1 u)
    have hρ₀ := hphys.isDensityMatrix (hardBasis0 u)
    have hρ₁ := hphys.isDensityMatrix (hardBasis1 u)
    rw [klDiv_nonAdaptive_transcript P ρ₀ ρ₁ hρ₀ hρ₁, Fin.sum_univ_one]
    have hsched : ∀ b : BasisString n,
        P.schedule.toOuterMeasure {B | B 0 = b} = if b = hardBasis1 u then 1 else 0 := by
      intro b
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      rw [Finset.sum_eq_single (fun _ => hardBasis1 u)]
      · by_cases hb : b = hardBasis1 u
        · subst hb
          simp [P]
        · have hne : hardBasis1 u ≠ b := fun h => hb h.symm
          simp [P, hne, hb]
      · intro B _ hBne
        have h0 : P.schedule B = 0 := by
          dsimp only [P]
          rw [PMF.pure_apply]
          simp [hBne]
        simp [h0]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hsched]
    rw [Finset.sum_eq_single (hardBasis1 u)]
    · simp only [↓reduceIte, one_mul]
      have hne01 : hardBasis0 u ≠ hardBasis1 u := hardBasis0_ne_hardBasis1 (by decide) u
      have hq_zero : bornProb (hardBasis1 u) (prefixOnlyState β u) zeroOutcome2 = 1 / 8 := by
        rw [hardBasis1_eq, bornProb_prefixOnlyState_of_mem_cylinder]
        dsimp only [n, β]
        rw [Fin.sum_univ_one]
        change (2 ^ 2 : ℝ)⁻¹ * (1 + (1 / 2 : ℝ) * prefixStat 1 zeroOutcome2) = 1 / 8
        rw [prefixStat_one_zeroOutcome2]
        norm_num
      have hp0_pos : 0 < bornProb (hardBasis1 u) ρ₀ zeroOutcome2 := by
        dsimp only [ρ₀]
        rw [hardBasis0_eq, bornProb_prefixState_extendPrefix,
          ite_eq_right (by simpa [hardBasis0_eq, hardBasis1_eq] using hne01.symm), add_zero,
          hq_zero]
        norm_num
      have hp1_zero : bornProb (hardBasis1 u) ρ₁ zeroOutcome2 = 0 := by
        dsimp only [ρ₁]
        rw [hardBasis1_eq, bornProb_prefixState_extendPrefix, ite_eq_left rfl, ← hardBasis1_eq,
          hq_zero, prefixStat_two_zeroOutcome2]
        dsimp only [α]
        norm_num
      have hnotac :
          ¬ (bornPMF (hardBasis1 u) ρ₀ hρ₀).toMeasure ≪
              (bornPMF (hardBasis1 u) ρ₁ hρ₁).toMeasure := by
        intro hac
        have hν0 : (bornPMF (hardBasis1 u) ρ₁ hρ₁).toMeasure {zeroOutcome2} = 0 := by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bornPMF_apply,
            hp1_zero, ENNReal.ofReal_zero]
        have hμ0 : (bornPMF (hardBasis1 u) ρ₀ hρ₀).toMeasure {zeroOutcome2} = 0 := hac hν0
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bornPMF_apply] at hμ0
        exact (ENNReal.ofReal_pos.mpr hp0_pos).ne' hμ0
      exact klDiv_of_not_ac hnotac
    · intro b _ hbne
      simp [hbne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

/-! ### Counterexample 2: Lemma 7 has no `δ`-independent constant even when `|α| ≤ δ / 2` -/

/-- **Counterexample 2 (Lemma 7 requires $\delta$-dependent constant)** (`lem:kl_contract_nonad`,
`main.tex:1069-1093`):
for every candidate constant $C \in \mathbb{R}$, there exist $\delta \in (0, 1)$,
$\alpha = \delta / 2$ (satisfying even $|\alpha| \le \delta / 2$), $\beta_1 = 1 - \delta$,
$u = (X)$, and a non-adaptive protocol $P$ with $M = 3$ and $\mu(\mathcal{B}_u) = 1/3 = 3^{-(n-1)}$
such that all hypotheses of Lemma 7 hold yet
$D_{\mathrm{KL}}(P^{(0)}_{\mu, 3} \| P^{(1)}_{\mu, 3}) >
C \cdot 3 \cdot \mu(\mathcal{B}_u) \cdot \mathrm{kl}(\alpha)$. -/
theorem lem_kl_contract_nonad_no_delta_indep_const (C : ℝ) :
    ∃ (δ α : ℝ) (β : Fin (2 - 1) → ℝ) (hphys : IsPhysicalFamily α β)
      (u : PrefixString 2) (P : NonAdaptiveProtocol 2 3 Unit),
      0 < δ ∧ δ < 1 ∧ α ≠ 0 ∧ |α| ≤ δ / 2 ∧
      (∑ k : Fin (2 - 1), |β k| ≤ 1 - δ) ∧
      (∀ o : Outcome 2, δ * (2 ^ 2 : ℝ)⁻¹ ≤ bornProb (hardBasis0 u) (prefixOnlyState β u) o) ∧
      (∀ o : Outcome 2, δ * (2 ^ 2 : ℝ)⁻¹ ≤ bornProb (hardBasis1 u) (prefixOnlyState β u) o) ∧
      (∑ b ∈ prefixCylinder u, P.allocation b) ≤ (3 : ℝ)⁻¹ ^ (2 - 1) ∧
      ENNReal.ofReal
        (C * (3 : ℝ) * (∑ b ∈ prefixCylinder u, P.allocation b) * binaryKL α) <
        klDiv
          (P.transcriptPMF (prefixState α β (hardBasis0 u)) (hphys.isDensityMatrix _)).toMeasure
          (P.transcriptPMF (prefixState α β (hardBasis1 u))
            (hphys.isDensityMatrix _)).toMeasure := by
  let δ : ℝ := min (1 / 4) (1 / (100 * (|C| + 1)))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδC : δ ≤ 1 / (100 * (|C| + 1)) := min_le_right _ _
  let α : ℝ := δ / 2
  let β : Fin (2 - 1) → ℝ := fun _ => 1 - δ
  let u : PrefixString 2 := fun _ => .X
  have hsum : ∑ k : Fin (2 - 1), |β k| ≤ 1 - δ := by
    rw [Fin.sum_univ_one]
    dsimp only [β]
    rw [abs_of_nonneg (by linarith)]
  have hphys : IsPhysicalFamily α β := by
    apply lem_prefix_family_physicality (by decide : 1 ≤ 2)
    have hα : |α| = δ / 2 := abs_of_pos (by positivity)
    linarith
  let B0 : Fin 3 → BasisString 2 := fun t =>
    match t with
    | ⟨0, _⟩ => extendPrefix (fun _ => .X) .X
    | ⟨1, _⟩ => extendPrefix (fun _ => .Y) .X
    | ⟨2, _⟩ => extendPrefix (fun _ => .Z) .X
  let P : NonAdaptiveProtocol 2 3 Unit :=
    { schedule := PMF.pure B0
      estimate := fun _ => PMF.pure () }
  have hB0_0 : B0 0 = hardBasis0 u := by
    rw [hardBasis0_eq]
  have hB0_1_out : B0 1 ∉ prefixCylinder u := by
    rw [mem_prefixCylinder_iff (by decide : 1 ≤ 2)]
    intro h
    have h0 := congrFun h ⟨0, by decide⟩
    simp [B0, u] at h0
  have hB0_2_out : B0 2 ∉ prefixCylinder u := by
    rw [mem_prefixCylinder_iff (by decide : 1 ≤ 2)]
    intro h
    have h0 := congrFun h ⟨0, by decide⟩
    simp [B0, u] at h0
  have hB0_0_mem : B0 0 ∈ prefixCylinder u := by
    rw [hB0_0, mem_prefixCylinder_iff (by decide : 1 ≤ 2), hardBasis0_eq, prefixOf_extendPrefix]
  have hsched : ∀ (t : Fin 3) (b : BasisString 2),
      P.schedule.toOuterMeasure {B | B t = b} = if B0 t = b then 1 else 0 := by
    intro t b
    rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_eq_single B0]
    · by_cases h : B0 t = b <;> simp [P, h]
    · intro B _ hBne
      have h0 : P.schedule B = 0 := by
        dsimp only [P]
        rw [PMF.pure_apply]
        simp [hBne]
      simp [h0]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have halloc_cyl : ∑ b ∈ prefixCylinder u, P.allocation b = (1 / 3 : ℝ) := by
    simp_rw [NonAdaptiveProtocol.allocation_eq, hsched]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum_t :
        (∑ t : Fin 3, ∑ b ∈ prefixCylinder u,
          (if B0 t = b then (1 : ℝ≥0∞) else 0).toReal) = 1 := by
      have hinner : ∀ t : Fin 3,
          (∑ b ∈ prefixCylinder u, (if B0 t = b then (1 : ℝ≥0∞) else 0).toReal) =
            if B0 t ∈ prefixCylinder u then 1 else 0 := by
        intro t
        have hrew : ∀ b : BasisString 2,
            (if B0 t = b then (1 : ℝ≥0∞) else 0).toReal = if b = B0 t then 1 else 0 := by
          intro b
          by_cases h : B0 t = b
          · subst h; simp
          · have h' : b ≠ B0 t := fun heq => h heq.symm
            simp [h, h']
        simp_rw [hrew]
        simp
      simp_rw [hinner, Fin.sum_univ_three]
      simp [hB0_0_mem, hB0_1_out, hB0_2_out]
    rw [hsum_t]
    norm_num
  refine ⟨δ, α, β, hphys, u, P, hδpos, by linarith, by positivity,
    by rw [abs_of_pos (by positivity)], hsum,
    fun o => by rw [hardBasis0_eq]; exact baseline_lower_bound_of_sum_abs_beta hsum u .X o,
    fun o => by rw [hardBasis1_eq]; exact baseline_lower_bound_of_sum_abs_beta hsum u .Y o,
    by rw [halloc_cyl]; norm_num, ?_⟩
  let ρ₀ := prefixState α β (hardBasis0 u)
  let ρ₁ := prefixState α β (hardBasis1 u)
  have hρ₀ := hphys.isDensityMatrix (hardBasis0 u)
  have hρ₁ := hphys.isDensityMatrix (hardBasis1 u)
  have hkl_eq :
      klDiv (P.transcriptPMF ρ₀ hρ₀).toMeasure (P.transcriptPMF ρ₁ hρ₁).toMeasure =
        klDiv (bornPMF (hardBasis0 u) ρ₀ hρ₀).toMeasure
          (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure := by
    rw [klDiv_nonAdaptive_transcript P ρ₀ ρ₁ hρ₀ hρ₁]
    simp_rw [hsched]
    have hinner : ∀ t : Fin 3,
        (∑ b : BasisString 2, (if B0 t = b then (1 : ℝ≥0∞) else 0) *
          klDiv (bornPMF b ρ₀ hρ₀).toMeasure (bornPMF b ρ₁ hρ₁).toMeasure) =
        klDiv (bornPMF (B0 t) ρ₀ hρ₀).toMeasure (bornPMF (B0 t) ρ₁ hρ₁).toMeasure := by
      intro t
      rw [Finset.sum_eq_single (B0 t)]
      · simp
      · intro b _ hbne
        simp [hbne.symm]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    rw [Fin.sum_univ_three, hB0_0]
    have h1 : klDiv (bornPMF (B0 1) ρ₀ hρ₀).toMeasure (bornPMF (B0 1) ρ₁ hρ₁).toMeasure = 0 :=
      (lem_outside_cylinder_coincide (by decide : 1 ≤ 2) hphys u (B0 1) (Or.inl hB0_1_out)).2
    have h2 : klDiv (bornPMF (B0 2) ρ₀ hρ₀).toMeasure (bornPMF (B0 2) ρ₁ hρ₁).toMeasure = 0 :=
      (lem_outside_cylinder_coincide (by decide : 1 ≤ 2) hphys u (B0 2) (Or.inl hB0_2_out)).2
    rw [h1, h2, add_zero, add_zero]
  rw [hkl_eq]
  have hne01 : hardBasis0 u ≠ hardBasis1 u := hardBasis0_ne_hardBasis1 (by decide) u
  have hν_pos : ∀ o : Outcome 2,
      (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {o} ≠ 0 := by
    intro o
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bornPMF_apply]
    have hq : bornProb (hardBasis0 u) ρ₁ o =
        bornProb (hardBasis0 u) (prefixOnlyState β u) o := by
      dsimp only [ρ₁]
      rw [hardBasis1_eq, bornProb_prefixState_extendPrefix,
        ite_eq_right (by simpa [hardBasis0_eq, hardBasis1_eq] using hne01), add_zero]
    rw [hq]
    have hbase := baseline_lower_bound_of_sum_abs_beta hsum u .X o
    rw [← hardBasis0_eq] at hbase
    exact (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le (by positivity) hbase)).ne'
  rw [TauCeti.klDiv_eq_sum_klFun_singleton hν_pos]
  have hterm_ge :
      ENNReal.ofReal (klFun (((bornPMF (hardBasis0 u) ρ₀ hρ₀).toMeasure {plusOutcome2} /
          (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {plusOutcome2}).toReal)) *
        (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {plusOutcome2} ≤
      ∑ o : Outcome 2,
        ENNReal.ofReal (klFun (((bornPMF (hardBasis0 u) ρ₀ hρ₀).toMeasure {o} /
          (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {o}).toReal)) *
          (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {o} :=
    Finset.single_le_sum
      (f := fun o : Outcome 2 =>
        ENNReal.ofReal (klFun (((bornPMF (hardBasis0 u) ρ₀ hρ₀).toMeasure {o} /
          (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {o}).toReal)) *
          (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {o})
      (fun _ _ => zero_le) (Finset.mem_univ plusOutcome2)
  have hq_plus : bornProb (hardBasis0 u) (prefixOnlyState β u) plusOutcome2 = δ / 4 := by
    rw [hardBasis0_eq, bornProb_prefixOnlyState_of_mem_cylinder, Fin.sum_univ_one]
    dsimp only [β]
    change (2 ^ 2 : ℝ)⁻¹ * (1 + (1 - δ) * prefixStat 1 plusOutcome2) = δ / 4
    rw [prefixStat_one_plusOutcome2]
    ring
  have hp1_plus : bornProb (hardBasis0 u) ρ₁ plusOutcome2 = δ / 4 := by
    dsimp only [ρ₁]
    rw [hardBasis1_eq, bornProb_prefixState_extendPrefix,
      ite_eq_right (by simpa [hardBasis0_eq, hardBasis1_eq] using hne01), add_zero, hq_plus]
  have hp0_plus : bornProb (hardBasis0 u) ρ₀ plusOutcome2 = 3 * δ / 8 := by
    dsimp only [ρ₀]
    rw [hardBasis0_eq, bornProb_prefixState_extendPrefix, ite_eq_left rfl, ← hardBasis0_eq,
      hq_plus, prefixStat_two_plusOutcome2]
    dsimp only [α]
    ring
  have hratio :
      (((bornPMF (hardBasis0 u) ρ₀ hρ₀).toMeasure {plusOutcome2} /
        (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {plusOutcome2}).toReal) = 3 / 2 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ENNReal.toReal_div, bornPMF_toReal, bornPMF_toReal, hp0_plus, hp1_plus]
    field_simp [hδpos.ne']
    norm_num
  have hklFun_ge : (1 / 10 : ℝ) < klFun (3 / 2) := by
    rw [klFun]
    have hlog32 : (2 / 5 : ℝ) < Real.log (3 / 2 : ℝ) := by
      have hexp : Real.exp (2 / 5 : ℝ) < 3 / 2 := by
        have hpow : (Real.exp (2 / 5 : ℝ)) ^ 5 < (3 / 2 : ℝ) ^ 5 := by
          rw [← Real.exp_nat_mul]
          have h2 : (5 : ℕ) * (2 / 5 : ℝ) = (2 : ℕ) * (1 : ℝ) := by norm_num
          rw [h2, Real.exp_nat_mul]
          have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
          have hsq : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          norm_num at hsq ⊢
          linarith
        by_contra hge
        push Not at hge
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hge 5
        linarith
      rw [← Real.log_exp (2 / 5 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp
    linarith
  have hterm_val :
      ENNReal.ofReal (δ / 40) <
        ENNReal.ofReal (klFun (((bornPMF (hardBasis0 u) ρ₀ hρ₀).toMeasure {plusOutcome2} /
          (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {plusOutcome2}).toReal)) *
        (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {plusOutcome2} := by
    rw [hratio, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bornPMF_apply,
      hp1_plus, ← ENNReal.ofReal_mul (by linarith)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr
    nlinarith
  have hlhs_le :
      C * (3 : ℝ) * (∑ b ∈ prefixCylinder u, P.allocation b) * binaryKL α ≤ δ / 40 := by
    rw [halloc_cyl]
    have hα_abs_le : |α| ≤ 1 := by
      dsimp only [α]
      rw [abs_of_pos (by positivity)]
      linarith
    have hkl_le : binaryKL α ≤ α ^ 2 := binaryKL_le_sq hα_abs_le
    have hkl_nn : 0 ≤ binaryKL α :=
      le_trans (by positivity : 0 ≤ α ^ 2 / 2) (half_sq_le_binaryKL hα_abs_le)
    have hC_le : C * binaryKL α ≤ |C| * (δ ^ 2 / 4) := by
      have h1 : C * binaryKL α ≤ |C| * binaryKL α :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hkl_nn
      have h2 : |C| * binaryKL α ≤ |C| * α ^ 2 :=
        mul_le_mul_of_nonneg_left hkl_le (abs_nonneg C)
      have h3 : α ^ 2 = δ ^ 2 / 4 := by dsimp only [α]; ring
      rw [h3] at h2
      linarith
    have hδ_mul : (|C| + 1) * δ ≤ 1 / 100 := by
      have h := mul_le_mul_of_nonneg_left hδC (by positivity : 0 ≤ |C| + 1)
      have hr : (|C| + 1) * (1 / (100 * (|C| + 1))) = 1 / 100 := by
        field_simp [(by positivity : (0 : ℝ) < |C| + 1).ne']
      linarith
    have h4 : |C| * (δ ^ 2 / 4) ≤ δ / 400 := by
      have h5 : |C| * δ ≤ 1 / 100 := by nlinarith
      nlinarith
    linarith
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hlhs_le) (lt_of_lt_of_le hterm_val hterm_ge)

/-! ### Counterexample 3: Theorem 2 has no `δ`-independent constant `c₁` -/

/-- Uniform 9-basis zero-detection non-adaptive protocol on `n = 2` qubits with `m` copies per
basis (`M = 9 * m`), used to refute any $\delta$-independent constant $c_1$ in Theorem 2 and to
witness non-vacuity of `thm_nonad_lb_full`. -/
private noncomputable def uniformZeroDetector2 (δ : ℝ) (m : ℕ) :
    NonAdaptiveProtocol 2 (9 * m) (QubitMatrix 2) :=
  let eB : Fin 9 ≃ BasisString 2 :=
    (Fintype.equivFinOfCardEq (show Fintype.card (BasisString 2) = 9 by simp)).symm
  let B0 : Fin (9 * m) → BasisString 2 := fun t => eB (finProdFinEquiv.symm t).1
  { schedule := PMF.pure B0
    estimate := fun τ =>
      let bhat : BasisString 2 :=
        if h : ∃ j : Fin 9, ∀ r : Fin m, (τ (finProdFinEquiv (j, r))).2 ≠ zeroOutcome2 then
          eB (Classical.choose h)
        else
          fun _ => .X
      PMF.pure (prefixState δ (fun _ => 1 - δ) bhat) }

/-- Accuracy guarantee for `uniformZeroDetector2`: whenever `δ ∈ (0, 1]`, `m ≥ (4 / δ) * log 32`,
and `ε_acc > 0`, `uniformZeroDetector2 δ m` is `(ε_acc, 1 / 4)`-accurate on the boundary family
$\mathcal{F}_2(\delta, 1 - \delta)$. -/
private theorem uniformZeroDetector2_isAccurate {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {m : ℕ} (hm : (4 / δ) * Real.log 32 ≤ (m : ℝ))
    (hphys : IsPhysicalFamily δ (fun _ => 1 - δ)) {ε_acc : ℝ} (hε : 0 < ε_acc) :
    (uniformZeroDetector2 δ m).IsAccurate δ (fun _ => 1 - δ) hphys ε_acc (1 / 4) := by
  rw [NonAdaptiveProtocol.isAccurate_iff]
  intro bstar
  let eB : Fin 9 ≃ BasisString 2 :=
    (Fintype.equivFinOfCardEq (show Fintype.card (BasisString 2) = 9 by simp)).symm
  let B0 : Fin (9 * m) → BasisString 2 := fun t => eB (finProdFinEquiv.symm t).1
  let ρ := prefixState δ (fun _ => 1 - δ) bstar
  have hρ := hphys.isDensityMatrix bstar
  let ps : Fin (9 * m) → PMF (Outcome 2) := fun t => bornPMF (B0 t) ρ hρ
  let est : (Fin (9 * m) → Outcome 2) → QubitMatrix 2 := fun O =>
    let bhat : BasisString 2 :=
      if h : ∃ j : Fin 9, ∀ r : Fin m, O (finProdFinEquiv (j, r)) ≠ zeroOutcome2 then
        eB (Classical.choose h)
      else
        fun _ => .X
    prefixState δ (fun _ => 1 - δ) bhat
  have hout :
      (uniformZeroDetector2 δ m).outputPMF ρ hρ = (Cslib.Probability.PMF.pi ps).map est := by
    rw [NonAdaptiveProtocol.outputPMF_eq, NonAdaptiveProtocol.transcriptPMF_eq]
    change ((PMF.pure B0).bind fun B =>
        (Cslib.Probability.PMF.pi fun t => bornPMF (B t) ρ hρ).map (fun O t => (B t, O t))).bind
      (uniformZeroDetector2 δ m).estimate = _
    rw [PMF.pure_bind, PMF.bind_map]
    have hbind_pure :
        (Cslib.Probability.PMF.pi ps).bind (fun O => PMF.pure (est O)) =
          (Cslib.Probability.PMF.pi ps).map est := by
      rfl
    rw [← hbind_pure]
    congr 1
  rw [hout, PMF.toOuterMeasure_map_apply]
  let jstar : Fin 9 := eB.symm bstar
  let badSelf : Set (Fin (9 * m) → Outcome 2) :=
    {O | ∃ r : Fin m, O (finProdFinEquiv (jstar, r)) = zeroOutcome2}
  let badOther : Fin 9 → Set (Fin (9 * m) → Outcome 2) := fun j =>
    {O | ∀ r : Fin m, O (finProdFinEquiv (j, r)) ≠ zeroOutcome2}
  have hsub :
      est ⁻¹' {ρhat | ε_acc < traceDistance ρhat ρ} ⊆
        badSelf ∪ ⋃ j ∈ Finset.univ.erase jstar, badOther j := by
    intro O hO
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    have hself_ok : ∀ r : Fin m, O (finProdFinEquiv (jstar, r)) ≠ zeroOutcome2 := by
      intro r hr
      exact hnot.1 ⟨r, hr⟩
    have hother_bad : ∀ j : Fin 9, j ≠ jstar →
        ¬ ∀ r : Fin m, O (finProdFinEquiv (j, r)) ≠ zeroOutcome2 := by
      intro j hj hgood
      exact hnot.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hgood
    have hex : ∃ j : Fin 9, ∀ r : Fin m, O (finProdFinEquiv (j, r)) ≠ zeroOutcome2 :=
      ⟨jstar, hself_ok⟩
    have hchoose : Classical.choose hex = jstar := by
      by_contra hne
      exact hother_bad _ hne (Classical.choose_spec hex)
    have hest : est O = ρ := by
      dsimp only [est, ρ]
      rw [dite_eq_left hex, hchoose]
      simp [jstar]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hest, traceDistance_self] at hO
    linarith
  have hbadSelf_zero : (Cslib.Probability.PMF.pi ps).toOuterMeasure badSelf = 0 := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_eq_zero_iff.mpr fun O => ?_
    by_cases hO : O ∈ badSelf
    · rw [Set.indicator_of_mem hO, Cslib.Probability.PMF.pi_apply]
      obtain ⟨r, hr⟩ := hO
      refine Finset.prod_eq_zero (Finset.mem_univ (finProdFinEquiv (jstar, r))) ?_
      dsimp only [ps, B0]
      rw [Equiv.symm_apply_apply, show eB jstar = bstar by simp [jstar], hr, bornPMF_apply,
        bornProb_zeroOutcome2_boundary, ite_eq_left rfl, ENNReal.ofReal_zero]
    · exact Set.indicator_of_notMem hO _
  have hbadOther_le : ∀ j ∈ Finset.univ.erase jstar,
      ((Cslib.Probability.PMF.pi ps).toOuterMeasure (badOther j)).toReal ≤ 1 / 32 := by
    intro j hj
    have hjne : j ≠ jstar := (Finset.mem_erase.mp hj).1
    have hbne : eB j ≠ bstar := fun h => hjne (by rw [← eB.symm_apply_apply j, h])
    let S : Fin (9 * m) → Set (Outcome 2) := fun t =>
      if (finProdFinEquiv.symm t).1 = j then {zeroOutcome2}ᶜ else Set.univ
    have hset : badOther j = {O | ∀ t : Fin (9 * m), O t ∈ S t} := by
      ext O
      simp only [badOther, Set.mem_ofPred_eq, S]
      constructor
      · intro h t
        split_ifs with ht
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          have heq : t = finProdFinEquiv (j, (finProdFinEquiv.symm t).2) := by
            rw [← ht, Prod.mk.eta, Equiv.apply_symm_apply]
          rw [heq]
          exact h (finProdFinEquiv.symm t).2
        · trivial
      · intro h r
        have h' := h (finProdFinEquiv (j, r))
        simp only [Equiv.symm_apply_apply, ↓reduceIte, Set.mem_compl_iff,
          Set.mem_singleton_iff] at h'
        exact h'
    rw [hset, toOuterMeasure_pi_cylinder]
    have hprod_le :
        (∏ t : Fin (9 * m), (ps t).toOuterMeasure (S t)) ≤
          ENNReal.ofReal ((1 - δ / 4) ^ m) := by
      have hcoord : ∀ r : Fin m,
          (ps (finProdFinEquiv (j, r))).toOuterMeasure (S (finProdFinEquiv (j, r))) ≤
            ENNReal.ofReal (1 - δ / 4) := by
        intro r
        dsimp only [S, ps, B0]
        simp only [Equiv.symm_apply_apply, ↓reduceIte]
        have hprob : δ / 4 ≤ bornProb (eB j) ρ zeroOutcome2 := by
          dsimp only [ρ]
          rw [bornProb_zeroOutcome2_boundary, ite_eq_right hbne]
          split_ifs <;> linarith
        have hcompl :
            (bornPMF (eB j) ρ hρ).toOuterMeasure {zeroOutcome2} +
              (bornPMF (eB j) ρ hρ).toOuterMeasure {zeroOutcome2}ᶜ = 1 :=
          Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal _ _
        have hsing : (bornPMF (eB j) ρ hρ).toOuterMeasure {zeroOutcome2} =
            ENNReal.ofReal (bornProb (eB j) ρ zeroOutcome2) := by
          rw [PMF.toOuterMeasure_apply_singleton, bornPMF_apply]
        have hle1 : bornProb (eB j) ρ zeroOutcome2 ≤ 1 := by
          rw [← sum_bornProb (eB j) hρ]
          exact Finset.single_le_sum (fun o _ => bornProb_nonneg _ hρ.posSemidef o)
            (Finset.mem_univ _)
        have hadd : ENNReal.ofReal (bornProb (eB j) ρ zeroOutcome2) +
            ENNReal.ofReal (1 - bornProb (eB j) ρ zeroOutcome2) = 1 := by
          rw [← ENNReal.ofReal_add (bornProb_nonneg _ hρ.posSemidef _) (by linarith),
            add_sub_cancel, ENNReal.ofReal_one]
        rw [hsing] at hcompl
        have hEq : (bornPMF (eB j) ρ hρ).toOuterMeasure {zeroOutcome2}ᶜ =
            ENNReal.ofReal (1 - bornProb (eB j) ρ zeroOutcome2) :=
          (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hcompl.trans hadd.symm)
        rw [hEq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hreidx :
          (∏ t : Fin (9 * m), (ps t).toOuterMeasure (S t)) =
            ∏ p : Fin 9 × Fin m,
              (ps (finProdFinEquiv p)).toOuterMeasure (S (finProdFinEquiv p)) :=
        (Equiv.prod_comp finProdFinEquiv _).symm
      rw [hreidx, Fintype.prod_prod_type]
      have hother1 : ∀ i : Fin 9, i ≠ j →
          (∏ r : Fin m, (ps (finProdFinEquiv (i, r))).toOuterMeasure
            (S (finProdFinEquiv (i, r)))) = 1 := by
        intro i hi
        refine Finset.prod_eq_one fun r _ => ?_
        dsimp only [S]
        rw [Equiv.symm_apply_apply, ite_eq_right hi, PMF.toOuterMeasure_apply]
        simp only [Set.indicator_univ, PMF.tsum_coe]
      rw [Finset.prod_eq_single j (fun i _ hi => hother1 i hi)
        (fun h => absurd (Finset.mem_univ j) h)]
      calc
        ∏ r : Fin m, (ps (finProdFinEquiv (j, r))).toOuterMeasure (S (finProdFinEquiv (j, r)))
            ≤ ∏ _r : Fin m, ENNReal.ofReal (1 - δ / 4) :=
              Finset.prod_le_prod fun r _ => hcoord r
        _ = (ENNReal.ofReal (1 - δ / 4)) ^ m := by simp
        _ = ENNReal.ofReal ((1 - δ / 4) ^ m) := (ENNReal.ofReal_pow (by linarith) m).symm
    have hexp_le : (1 - δ / 4) ^ m ≤ 1 / 32 := by
      have h1 : 1 - δ / 4 ≤ Real.exp (-(δ / 4)) := by
        linarith [Real.add_one_le_exp (-(δ / 4))]
      have h2 : (1 - δ / 4) ^ m ≤ (Real.exp (-(δ / 4))) ^ m :=
        pow_le_pow_left₀ (by linarith) h1 m
      rw [← Real.exp_nat_mul] at h2
      have harg : (m : ℝ) * -(δ / 4) ≤ -Real.log 32 := by
        have hmul := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ δ / 4)
        have hlhs : 4 / δ * Real.log 32 * (δ / 4) = Real.log 32 := by field_simp [hδ0.ne']
        linarith
      have h3 : Real.exp ((m : ℝ) * -(δ / 4)) ≤ Real.exp (-Real.log 32) :=
        Real.exp_le_exp.mpr harg
      rw [Real.exp_neg, Real.exp_log (by norm_num)] at h3
      linarith
    have hcomb := hprod_le.trans (ENNReal.ofReal_le_ofReal hexp_le)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hcomb
  have hmono :
      ((Cslib.Probability.PMF.pi ps).toOuterMeasure
        (est ⁻¹' {ρhat | ε_acc < traceDistance ρhat ρ})).toReal ≤
      ((Cslib.Probability.PMF.pi ps).toOuterMeasure
        (badSelf ∪ ⋃ j ∈ Finset.univ.erase jstar, badOther j)).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.pi ps).toOuterMeasure.mono hsub)
  have hunion :
      ((Cslib.Probability.PMF.pi ps).toOuterMeasure
        (badSelf ∪ ⋃ j ∈ Finset.univ.erase jstar, badOther j)).toReal ≤
      ((Cslib.Probability.PMF.pi ps).toOuterMeasure badSelf).toReal +
        ((Cslib.Probability.PMF.pi ps).toOuterMeasure
          (⋃ j ∈ Finset.univ.erase jstar, badOther j)).toReal := by
    let Bpair : Bool → Set (Fin (9 * m) → Outcome 2) := fun b =>
      if b then badSelf else ⋃ j ∈ Finset.univ.erase jstar, badOther j
    have heq : badSelf ∪ ⋃ j ∈ Finset.univ.erase jstar, badOther j =
        ⋃ b ∈ (Finset.univ : Finset Bool), Bpair b := by
      ext O
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
        Bool.exists_bool, Bpair, ↓reduceIte, Bool.false_eq_true]
      exact or_comm
    rw [heq]
    have hle := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
      (Cslib.Probability.PMF.pi ps) (Finset.univ : Finset Bool) Bpair
    simpa [Fintype.sum_bool, Bpair] using hle
  have hbiu :
      ((Cslib.Probability.PMF.pi ps).toOuterMeasure
        (⋃ j ∈ Finset.univ.erase jstar, badOther j)).toReal ≤
      ∑ j ∈ Finset.univ.erase jstar,
        ((Cslib.Probability.PMF.pi ps).toOuterMeasure (badOther j)).toReal :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _
  have hsum_le :
      (∑ j ∈ Finset.univ.erase jstar,
        ((Cslib.Probability.PMF.pi ps).toOuterMeasure (badOther j)).toReal) ≤ 1 / 4 := by
    calc
      ∑ j ∈ Finset.univ.erase jstar,
          ((Cslib.Probability.PMF.pi ps).toOuterMeasure (badOther j)).toReal
          ≤ ∑ _j ∈ Finset.univ.erase jstar, (1 / 32 : ℝ) :=
            Finset.sum_le_sum fun j hj => hbadOther_le j hj
      _ = 8 * (1 / 32 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ jstar),
              Finset.card_univ, Fintype.card_fin]
            norm_num
      _ = 1 / 4 := by norm_num
  rw [hbadSelf_zero, ENNReal.toReal_zero, zero_add] at hunion
  exact hmono.trans (hunion.trans (hbiu.trans hsum_le))

/-- **Counterexample 3 (Theorem 2 requires $\delta$-dependent lower bound)** (`thm:nonad_lb_full`,
`main.tex:225-253`):
for every pair of positive constants $c_0, c_1 > 0$, there exist $M \in \mathbb{N}$,
$\eta = 1/4 \in (0, 1/4]$, $\delta \in (0, 1)$, $\alpha = \delta \neq 0$, $\beta_1 = 1 - \delta$
with $\mathcal{F}_2(\alpha, \beta)$ physical and $\sum |\beta_k| \le 1 - \delta$, and a
$(c_0 |\alpha|, \eta)$-accurate non-adaptive protocol using strictly fewer than
$c_1 \frac{3^{2-1}}{\mathrm{kl}(\alpha)} \log(1/\eta)$ copies. -/
theorem thm_nonad_lb_full_no_delta_indep_const (c₀ c₁ : ℝ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∃ (M : ℕ) (η δ α : ℝ) (β : Fin (2 - 1) → ℝ) (hphys : IsPhysicalFamily α β)
      (P : NonAdaptiveProtocol 2 M (QubitMatrix 2)),
      0 < η ∧ η ≤ 1 / 4 ∧ 0 < δ ∧ δ < 1 ∧ α ≠ 0 ∧
      (∑ k : Fin (2 - 1), |β k| ≤ 1 - δ) ∧
      P.IsAccurate α β hphys (c₀ * |α|) η ∧
      (M : ℝ) < c₁ * ((3 : ℝ) ^ (2 - 1) / binaryKL α) * Real.log (1 / η) := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let δ : ℝ := min (1 / 4) (c₁ * Real.log 4 / 200)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδc1 : δ ≤ c₁ * Real.log 4 / 200 := min_le_right _ _
  let α : ℝ := δ
  let β : Fin (2 - 1) → ℝ := fun _ => 1 - δ
  have hsum : ∑ k : Fin (2 - 1), |β k| ≤ 1 - δ := by
    rw [Fin.sum_univ_one]
    dsimp only [β]
    rw [abs_of_nonneg (by linarith)]
  have hphys : IsPhysicalFamily α β := by
    apply lem_prefix_family_physicality (by decide : 1 ≤ 2)
    have hα : |α| = δ := abs_of_pos hδ0
    linarith
  let m : ℕ := Nat.ceil ((4 / δ) * Real.log 32) + 1
  let P := uniformZeroDetector2 δ m
  have hm_ge : (4 / δ) * Real.log 32 ≤ (m : ℝ) := by
    have hle := Nat.le_ceil ((4 / δ) * Real.log 32)
    have hm_cast : (m : ℝ) = (Nat.ceil ((4 / δ) * Real.log 32) : ℝ) + 1 := by
      dsimp only [m]
      push_cast
      rfl
    linarith
  have hacc : P.IsAccurate α β hphys (c₀ * |α|) (1 / 4) :=
    uniformZeroDetector2_isAccurate hδ0 (by linarith) hm_ge hphys (by positivity)
  refine ⟨9 * m, 1 / 4, δ, α, β, hphys, P, by norm_num, le_rfl, hδ0, by linarith, hδ0.ne', hsum,
    hacc, ?_⟩
  have hlog32_lt : Real.log 32 < 4 := by
    have hexp : (32 : ℝ) < Real.exp 4 := by
      have h4 : (4 : ℝ) = (4 : ℕ) * (1 : ℝ) := by norm_num
      rw [h4, Real.exp_nat_mul]
      have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      norm_num at hpow ⊢
      linarith
    rw [← Real.log_exp 4]
    exact Real.log_lt_log (by norm_num) hexp
  have hm_lt : (m : ℝ) < 18 / δ := by
    have hceil_lt : (Nat.ceil ((4 / δ) * Real.log 32) : ℝ) < (4 / δ) * Real.log 32 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hm_cast : (m : ℝ) = (Nat.ceil ((4 / δ) * Real.log 32) : ℝ) + 1 := by
      dsimp only [m]
      push_cast
      rfl
    have h1 : (4 / δ) * Real.log 32 < 16 / δ := by
      have hmul := mul_lt_mul_of_pos_left hlog32_lt (by positivity : 0 < 4 / δ)
      have heq : (4 / δ) * 4 = 16 / δ := by ring
      linarith
    have h2 : (2 : ℝ) ≤ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have hsum18 : 16 / δ + 2 / δ = 18 / δ := by ring
    linarith
  have hM_lt : ((9 * m : ℕ) : ℝ) < 162 / δ := by
    push_cast
    have h162 : 9 * (18 / δ) = 162 / δ := by ring
    linarith
  have hkl_pos : 0 < binaryKL δ := binaryKL_pos (by rw [abs_of_pos hδ0]; linarith) hδ0.ne'
  have hkl_le : binaryKL δ ≤ δ ^ 2 := binaryKL_le_sq (by rw [abs_of_pos hδ0]; linarith)
  have hrhs_ge : 600 / δ ≤ c₁ * ((3 : ℝ) ^ (2 - 1) / binaryKL α) * Real.log (1 / (1 / 4 : ℝ)) := by
    have h14 : (1 / (1 / 4 : ℝ)) = 4 := by norm_num
    rw [h14]
    dsimp only [α]
    have hdiv : (3 : ℝ) ^ (2 - 1) / δ ^ 2 ≤ (3 : ℝ) ^ (2 - 1) / binaryKL δ :=
      div_le_div_of_nonneg_left (by norm_num) hkl_pos hkl_le
    have hstep :
        c₁ * ((3 : ℝ) ^ (2 - 1) / δ ^ 2) * Real.log 4 ≤
          c₁ * ((3 : ℝ) ^ (2 - 1) / binaryKL δ) * Real.log 4 := by
      gcongr
    have h600 : 600 / δ ≤ c₁ * ((3 : ℝ) ^ (2 - 1) / δ ^ 2) * Real.log 4 := by
      have hmul : 200 * δ ≤ c₁ * Real.log 4 := by linarith
      have heq : c₁ * ((3 : ℝ) ^ (2 - 1) / δ ^ 2) * Real.log 4 =
          3 * (c₁ * Real.log 4) / δ ^ 2 := by ring
      rw [heq, div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]
      nlinarith
    exact h600.trans hstep
  have hlt : 162 / δ < 600 / δ := div_lt_div_of_pos_right (by norm_num) hδ0
  linarith

/-! ### Unconditional joint-hypothesis non-vacuity witnesses -/

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 1 (`thm_adaptive_prefix`),
Corollary 2 (`cor_adaptive_prefix_tomography`), and Corollary 1
(`cor_adaptive_nonadaptive_separation`) on a concrete non-degenerate 3-qubit instance
(`n = 3`, `ε = 1 / 2`, `η = 1 / 8`). -/
theorem nonvacuity_witness_adaptive_and_separation :
    ∃ (C c : ℝ) (hphys : IsPhysicalFamily (sepAlpha (1 / 2)) (sepBeta 3 (1 / 2)))
      (M_ad : ℕ) (P_ad : AdaptiveProtocol 3 M_ad (QubitMatrix 3)),
      0 < C ∧ 0 < c ∧
      (∀ b : BasisString 3,
        (1 / 16 : ℝ) ≤ traceDistance (prefixState (sepAlpha (1 / 2)) (sepBeta 3 (1 / 2)) b)
          (maxMixedState 3) ∧
        traceDistance (prefixState (sepAlpha (1 / 2)) (sepBeta 3 (1 / 2)) b) (maxMixedState 3) ≤
          (1 / 8 : ℝ)) ∧
      (M_ad : ℝ) ≤ C * (3 : ℝ) ^ 3 * (1 / 2 : ℝ)⁻¹ ^ 2 * Real.log ((3 : ℝ) / (1 / 8 : ℝ)) ∧
      P_ad.IsAccurate (sepAlpha (1 / 2)) (sepBeta 3 (1 / 2)) hphys 0 (1 / 8) := by
  obtain ⟨C, c, hC, hc, hsep⟩ := cor_adaptive_nonadaptive_separation
  obtain ⟨hphys, hscale, ⟨M_ad, P_ad, hM, hacc0, _⟩, _⟩ :=
    hsep (by decide : 1 ≤ 3) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
  refine ⟨C, c, hphys, M_ad, P_ad, hC, hc, ?_, hM, hacc0⟩
  intro b
  have hb := hscale b
  norm_num at hb ⊢
  exact hb

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 2 (`thm_nonad_lb_full`) on a
concrete non-degenerate 2-qubit instance (`n = 2`, `δ = 1 / 2`, `α = 1 / 2`, `β₁ = 1 / 2`,
`η = 1 / 4`), explicitly inhabiting a concrete accurate non-adaptive protocol `P` whose copy
budget `M` therefore satisfies the universal lower bound of `thm_nonad_lb_full`. -/
theorem nonvacuity_witness_thm_nonad_lb_full :
    ∃ (c₀ c₁ : ℝ) (M : ℕ) (hphys : IsPhysicalFamily (1 / 2 : ℝ) (fun _ : Fin (2 - 1) => 1 / 2))
      (P : NonAdaptiveProtocol 2 M (QubitMatrix 2)),
      0 < c₀ ∧ 0 < c₁ ∧
      (∑ _k : Fin (2 - 1), |(1 / 2 : ℝ)| ≤ 1 - (1 / 2 : ℝ)) ∧
      P.IsAccurate (1 / 2 : ℝ) (fun _ : Fin (2 - 1) => 1 / 2) hphys (c₀ * |(1 / 2 : ℝ)|) (1 / 4) ∧
      c₁ * (1 / 2 : ℝ) * ((3 : ℝ) ^ (2 - 1) / binaryKL (1 / 2 : ℝ)) *
        Real.log (1 / (1 / 4 : ℝ)) ≤ (M : ℝ) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hlb⟩ := thm_nonad_lb_full
  have hsum : ∑ k : Fin (2 - 1), |(1 / 2 : ℝ)| ≤ 1 - (1 / 2 : ℝ) := by
    rw [Fin.sum_univ_one]
    norm_num
  have hphys : IsPhysicalFamily (1 / 2 : ℝ) (fun _ : Fin (2 - 1) => 1 / 2) := by
    apply lem_prefix_family_physicality (by decide : 1 ≤ 2)
    rw [Fin.sum_univ_one]
    norm_num
  have hβeq : (fun _ : Fin (2 - 1) => (1 - (1 / 2 : ℝ))) = fun _ => 1 / 2 := by
    funext k
    norm_num
  let m : ℕ := Nat.ceil ((4 / (1 / 2 : ℝ)) * Real.log 32) + 1
  let P : NonAdaptiveProtocol 2 (9 * m) (QubitMatrix 2) := uniformZeroDetector2 (1 / 2) m
  have hm : (4 / (1 / 2 : ℝ)) * Real.log 32 ≤ (m : ℝ) := by
    have hle := Nat.le_ceil ((4 / (1 / 2 : ℝ)) * Real.log 32)
    have hcast : (m : ℝ) = (Nat.ceil ((4 / (1 / 2 : ℝ)) * Real.log 32) : ℝ) + 1 := by
      dsimp only [m]
      push_cast
      rfl
    linarith
  have hacc : P.IsAccurate (1 / 2 : ℝ) (fun _ : Fin (2 - 1) => 1 / 2) hphys
      (c₀ * |(1 / 2 : ℝ)|) (1 / 4) := by
    have hphys' : IsPhysicalFamily (1 / 2 : ℝ) (fun _ : Fin (2 - 1) => 1 - (1 / 2 : ℝ)) := by
      rwa [hβeq]
    have h := uniformZeroDetector2_isAccurate (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hm hphys' (by positivity : 0 < c₀ * |(1 / 2 : ℝ)|)
    simpa only [hβeq] using h
  refine ⟨c₀, c₁, 9 * m, hphys, P, hc₀, hc₁, hsum, hacc, ?_⟩
  exact hlb (by decide : 1 ≤ 2) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    hphys hsum P hacc

end Papers.arxiv_2604_26043
