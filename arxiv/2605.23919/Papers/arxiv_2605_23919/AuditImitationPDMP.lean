module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Mayr, Amira Meddah, Irene Tubikanec,
   "Stochastic compliance/evasion dynamics in tax models: a piecewise deterministic Markov
   process approach", arXiv:2605.23919 (v1), https://arxiv.org/abs/2605.23919. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23919.DeterministicFlow
public import PaperLib.Probability.MarkovProcess.PiecewiseDeterministic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Audit and Behavioural Imitation PDMP Tax Evasion Models

This module formalizes Sections 3 and 4 (`\label{PDMP_intro}` and `\label{PDMP_form}`) of Mayr,
Meddah, and Tubikanec (`arXiv:2605.23919v1`):

- `TaxSimplexState`, `taxSimplexFlow`, `continuous_taxSimplexFlow_uncurry`: restriction of the
  deterministic kinetic flow $\phi(t, x)$ to the invariant simplex $\mathcal{X}$ and its joint
  continuity and measurability.
- **Section 4.1 (`\label{audit_sec}`, Audits)**:
  `auditRate` (`\eqref{audit_rate}`), `auditMap` (`\eqref{audit_map}`), `sum_sector_auditMap`,
  `auditMap_mem_taxSimplex` (Proposition 1 `\label{prop:audit}`), `globalIncome_auditMap`,
  `tendsto_iterate_auditMap_evader`, `tendsto_iterate_auditMap_compliant`,
  `auditKernel`, `auditKernel_singleton_self_eq_zero`,
  `auditPDMPCharacteristic`, `constAuditPDMPCharacteristic`, `exp_neg_mul_le_auditPDMPSurvival`,
  `auditPDMPTrajectory_mem_taxSimplex`, `globalIncome_auditPDMPTrajectory`,
  `isCadlag_auditPDMPTrajectory`, `auditPDMPProcess`, `auditPDMPLaw`,
  `ae_nonExplosion_and_conservation_auditPDMPProcess`, and `EmpiricalAuditStationarity`
  (Remark 2 `\label{Rem_St_aud}`).
- **Section 4.2 (`\label{Sec_behave}`, Behavioural imitation)**:
  `imitationRate` (`\eqref{imitation_rate}`), `imitationMap` (`\eqref{imitation_map}`),
  `sum_sector_imitationMap`, `imitationMap_mem_taxSimplex` (Proposition 2
  `\label{prop:imitation}`), `globalIncome_imitationMap`, `tendsto_iterate_imitationMap_compliant`,
  `tendsto_iterate_imitationMap_nonlast`, `tendsto_iterate_imitationMap_last`,
  `imitationKernel`, `imitationKernel_singleton_self_eq_zero`,
  `imitationPDMPCharacteristic`, `constImitationPDMPCharacteristic`,
  `exp_neg_mul_le_imitationPDMPSurvival`, `imitationPDMPTrajectory_mem_taxSimplex`,
  `globalIncome_imitationPDMPTrajectory`, `isCadlag_imitationPDMPTrajectory`,
  `imitationPDMPProcess`, `imitationPDMPLaw`,
  `ae_nonExplosion_and_conservation_imitationPDMPProcess`, and `EmpiricalImitationStationarity`
  (Remark 4 `\label{rem:imitation_stationary}`).

## Source correspondence

* `main.tex` (`arXiv:2605.23919v1`):
  * Section 3: Davis PDMP characteristic triplet $(\phi, \lambda, Q)$,
    survival function, non-explosion (`main.tex:449-452`), and càdlàg trajectories.
  * Section 4.1: `\eqref{audit_rate}`, constant-rate case (`main.tex:495`),
    `\eqref{audit_map}`, Proposition 1, survival bound & almost-sure
    non-explosion (`main.tex:576-584`), Remark 2.
  * Section 4.2: `\eqref{imitation_rate}`, constant-rate case
    (`main.tex:621`), `\eqref{imitation_map}`, Proposition 2, survival
    bound & almost-sure non-explosion (`main.tex:681`), Remark 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23919

open Finset Filter MeasureTheory Set Topology ProbabilityTheory
open scoped NNReal ENNReal

private lemma continuous_sum_fin {n : ℕ} {α : Type*} [TopologicalSpace α] {f : Fin n → α → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin n, f i x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun i ↦ hf i.succ)

private lemma tendsto_zero_sum_finset {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_nat_index_eval {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : ℕ → Ω → α} {idx : Ω → ℕ} (hf : ∀ i, Measurable (f i)) (hidx : Measurable idx) :
    Measurable (fun ω ↦ f (idx ω) ω) := by
  intro s hs
  have heq : (fun ω ↦ f (idx ω) ω) ⁻¹' s = ⋃ k : ℕ, (idx ⁻¹' {k} ∩ f k ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (hidx (measurableSet_singleton k)).inter (hf k hs)

/-- Simplex state space $\mathcal{X} = \{x \in \mathbb{R}^{n \times m} \mid x_j^\alpha \ge 0,\
\sum_{j,\alpha} x_j^\alpha = 1\}$ equipped with the subspace Borel $\sigma$-algebra. -/
abbrev TaxSimplexState (n m : ℕ) := {x : TaxState n m // x ∈ taxSimplex n m}

/-- Deterministic kinetic ODE flow $\phi(t, x)$ restricted to the forward-invariant simplex
$\mathcal{X}$. -/
noncomputable def taxSimplexFlow {n m : ℕ} (params : TaxEconomy n m) (t : ℝ)
    (x : TaxSimplexState n m) : TaxSimplexState n m :=
  ⟨taxFlow params (max t 0) x.1, taxFlow_mem_taxSimplex params x.2 (le_max_right t 0)⟩

/-- Agreement of `taxSimplexFlow` with `taxFlow` for non-negative elapsed times $t \ge 0$. -/
theorem taxSimplexFlow_of_nonneg {n m : ℕ} (params : TaxEconomy n m) {t : ℝ} (ht : 0 ≤ t)
    (x : TaxSimplexState n m) :
    (taxSimplexFlow params t x).1 = taxFlow params t x.1 := by
  unfold taxSimplexFlow
  simp [max_eq_left ht]

/-- Identity of `taxSimplexFlow` at $t = 0$. -/
theorem taxSimplexFlow_zero {n m : ℕ} (params : TaxEconomy n m) (x : TaxSimplexState n m) :
    taxSimplexFlow params 0 x = x := by
  apply Subtype.ext
  rw [taxSimplexFlow_of_nonneg params le_rfl, taxFlow_zero]

/-- Forward semigroup property of `taxSimplexFlow` for $s, t \ge 0$. -/
theorem taxSimplexFlow_add {n m : ℕ} (params : TaxEconomy n m) (s t : ℝ)
    (x : TaxSimplexState n m) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    taxSimplexFlow params (s + t) x = taxSimplexFlow params t (taxSimplexFlow params s x) := by
  apply Subtype.ext
  rw [taxSimplexFlow_of_nonneg params (add_nonneg hs ht),
    taxSimplexFlow_of_nonneg params ht,
    taxSimplexFlow_of_nonneg params hs]
  exact taxFlow_add params x.2 hs ht

/-- Conservation of global population income along `taxSimplexFlow` for $t \ge 0$. -/
theorem globalIncome_taxSimplexFlow {n m : ℕ} (params : TaxEconomy n m) {t : ℝ} (ht : 0 ≤ t)
    (x : TaxSimplexState n m) :
    globalIncome params.r (taxSimplexFlow params t x).1 = globalIncome params.r x.1 := by
  rw [taxSimplexFlow_of_nonneg params ht]
  exact globalIncome_taxFlow params x.2 ht

/-- Joint continuity of $(t, x) \mapsto \phi(t, x)$ on $\mathbb{R} \times \mathcal{X}$. -/
theorem continuous_taxSimplexFlow_uncurry {n m : ℕ} (params : TaxEconomy n m) :
    Continuous (fun q : ℝ × TaxSimplexState n m ↦ taxSimplexFlow params q.1 q.2) := by
  refine Continuous.subtype_mk ?_ _
  have hmap : Continuous (fun q : ℝ × TaxSimplexState n m ↦ (max q.1 0, q.2.1)) :=
    ((continuous_fst.max continuous_const)).prodMk (continuous_subtype_val.comp continuous_snd)
  exact (continuousOn_taxFlow_uncurry params).comp_continuous hmap
    (fun q ↦ ⟨le_max_right q.1 0, q.2.2⟩)

/-- Joint Borel measurability of $(t, x) \mapsto \phi(t, x)$ on $\mathbb{R} \times \mathcal{X}$. -/
theorem measurable_taxSimplexFlow_uncurry {n m : ℕ} (params : TaxEconomy n m) :
    Measurable (fun q : ℝ × TaxSimplexState n m ↦ taxSimplexFlow params q.1 q.2) :=
  (continuous_taxSimplexFlow_uncurry params).measurable

/-- Continuity of $t \mapsto \phi(t, x)$ for any fixed simplex state $x \in \mathcal{X}$. -/
theorem continuous_taxSimplexFlow_time {n m : ℕ} (params : TaxEconomy n m)
    (x : TaxSimplexState n m) :
    Continuous (fun t : ℝ ↦ taxSimplexFlow params t x) :=
  (continuous_taxSimplexFlow_uncurry params).comp (continuous_id.prodMk continuous_const)

/-! ### Section 4.1: Audit PDMP -/

/-- State-dependent audit jump intensity
$\lambda_{\mathrm{audit}}(x) = \gamma \sum_{j=1}^n \sum_{\alpha=2}^m x_j^\alpha$. -/
def auditRate {n m : ℕ} (γ : ℝ) (x : TaxState n m) : ℝ :=
  γ * ∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0

theorem auditRate_def {n m : ℕ} (γ : ℝ) (x : TaxState n m) :
    auditRate γ x = γ * ∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0 := by
  unfold auditRate
  rfl

/-- Non-negativity of `auditRate γ x` on `taxSimplex n m` when $\gamma \ge 0$. -/
theorem auditRate_nonneg {n m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {x : TaxState n m}
    (hx : x ∈ taxSimplex n m) :
    0 ≤ auditRate γ x := by
  unfold auditRate
  refine mul_nonneg hγ (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun α _ ↦ ?_)
  split_ifs
  · exact nonneg_of_mem_taxSimplex hx j α
  · exact le_rfl

/-- Uniform upper bound $\lambda_{\mathrm{audit}}(x) \le \gamma$ on `taxSimplex n m` when
$\gamma \ge 0$. -/
theorem auditRate_le_gamma {n m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {x : TaxState n m}
    (hx : x ∈ taxSimplex n m) :
    auditRate γ x ≤ γ := by
  unfold auditRate
  have hsum : (∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0) ≤ 1 := by
    calc
      (∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0)
        ≤ ∑ j : Fin n, ∑ α : Fin m, x (j, α) := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun α _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact nonneg_of_mem_taxSimplex hx j α
      _ = 1 := by
          rw [← totalPopulation_def]
          exact totalPopulation_eq_one_of_mem hx
  calc
    γ * (∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0)
      ≤ γ * 1 := mul_le_mul_of_nonneg_left hsum hγ
    _ = γ := mul_one γ

/-- Continuity of the linear intensity functional `auditRate γ`. -/
theorem continuous_auditRate {n m : ℕ} (γ : ℝ) :
    Continuous (auditRate γ : TaxState n m → ℝ) := by
  unfold auditRate
  refine continuous_const.mul (continuous_sum_fin fun j ↦ continuous_sum_fin fun α ↦ ?_)
  by_cases hα : 0 < α.val
  · simp only [hα, ↓reduceIte]
    exact continuous_apply (j, α)
  · simp only [hα, ↓reduceIte]
    exact continuous_const

/-- Borel measurability of `auditRate γ`. -/
theorem measurable_auditRate {n m : ℕ} (γ : ℝ) :
    Measurable (auditRate γ : TaxState n m → ℝ) :=
  (continuous_auditRate γ).measurable

/-- Audit post-jump transition map $\Psi : \mathbb{R}^{n \times m} \to \mathbb{R}^{n \times m}$,
transferring a fraction $\delta \in (0, 1]$ of non-compliant individuals ($\alpha > 1$) into the
compliant sector ($\alpha = 1$) within each income class $j$. -/
def auditMap {n m : ℕ} (δ : ℝ) (x : TaxState n m) : TaxState n m :=
  fun p ↦
    if p.2.val = 0 then
      x (p.1, p.2) + δ * ∑ β : Fin m, if 0 < β.val then x (p.1, β) else 0
    else
      (1 - δ) * x p

theorem auditMap_def {n m : ℕ} (δ : ℝ) (x : TaxState n m) (p : Fin n × Fin m) :
    auditMap δ x p =
      if p.2.val = 0 then
        x (p.1, p.2) + δ * ∑ β : Fin m, if 0 < β.val then x (p.1, β) else 0
      else
        (1 - δ) * x p := by
  unfold auditMap
  rfl

/-- Within every income class $j$, `auditMap` preserves the class population share
$\sum_{\alpha=1}^m \Psi_j^\alpha(x) = \sum_{\alpha=1}^m x_j^\alpha$. -/
theorem sum_sector_auditMap {n m : ℕ} (δ : ℝ) (x : TaxState n m) (j : Fin n) :
    ∑ α : Fin m, auditMap δ x (j, α) = ∑ α : Fin m, x (j, α) := by
  unfold auditMap
  dsimp only
  have hsplit : ∀ α : Fin m,
      (if α.val = 0 then x (j, α) + δ * ∑ β : Fin m, if 0 < β.val then x (j, β) else 0
       else (1 - δ) * x (j, α)) =
      x (j, α) +
        (if α.val = 0 then δ * ∑ β : Fin m, if 0 < β.val then x (j, β) else 0 else 0) -
        (if 0 < α.val then δ * x (j, α) else 0) := by
    intro α
    by_cases h0 : α.val = 0
    · simp only [h0, lt_self_iff_false, ↓reduceIte]
      ring
    · have hpos : 0 < α.val := by omega
      simp only [h0, hpos, ↓reduceIte]
      ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hfactor : (∑ α : Fin m, if 0 < α.val then δ * x (j, α) else 0) =
      δ * ∑ α : Fin m, if 0 < α.val then x (j, α) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hpos : 0 < α.val <;> simp [hpos]
  by_cases hm : 0 < m
  · have hzero_term : (∑ α : Fin m,
        if α.val = 0 then δ * ∑ β : Fin m, if 0 < β.val then x (j, β) else 0 else 0) =
        δ * ∑ β : Fin m, if 0 < β.val then x (j, β) else 0 := by
      have hs : (∑ α : Fin m,
          if α = ⟨0, hm⟩ then δ * ∑ β : Fin m, if 0 < β.val then x (j, β) else 0 else 0) =
          δ * ∑ β : Fin m, if 0 < β.val then x (j, β) else 0 := by simp
      convert hs using 2 with α
      simp [Fin.ext_iff]
    rw [hzero_term, hfactor]
    ring
  · have : IsEmpty (Fin m) := ⟨fun α ↦ hm (Nat.zero_lt_of_lt α.isLt)⟩
    simp

/-- For every $\delta \in (0, 1]$ and $x \in \mathcal{X}$, the audit update $\Psi(x)$ satisfies
$\Psi(x) \in \mathcal{X}$. -/
theorem auditMap_mem_taxSimplex {n m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    auditMap δ x ∈ taxSimplex n m := by
  rw [mem_taxSimplex_iff]
  refine ⟨fun j α ↦ ?_, ?_⟩
  · unfold auditMap
    dsimp only
    by_cases hα : α.val = 0
    · simp only [hα, ↓reduceIte]
      have h1 : 0 ≤ x (j, α) := nonneg_of_mem_taxSimplex hx j α
      have h2 : 0 ≤ δ * ∑ β : Fin m, if 0 < β.val then x (j, β) else 0 := by
        refine mul_nonneg hδ.1.le (Finset.sum_nonneg fun β _ ↦ ?_)
        split_ifs
        · exact nonneg_of_mem_taxSimplex hx j β
        · exact le_rfl
      linarith
    · simp only [hα, ↓reduceIte]
      exact mul_nonneg (sub_nonneg.mpr hδ.2) (nonneg_of_mem_taxSimplex hx j α)
  · simp_rw [sum_sector_auditMap, ← totalPopulation_def]
    exact totalPopulation_eq_one_of_mem hx

/-- Global population income is preserved by the audit transition map $\Psi$. -/
theorem globalIncome_auditMap {n m : ℕ} (r : Fin n → ℝ) (δ : ℝ) (x : TaxState n m) :
    globalIncome r (auditMap δ x) = globalIncome r x := by
  rw [globalIncome_def, globalIncome_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_sector_auditMap]

/-- Closed-form iteration of non-compliant shares under repeated audit updates:
$(\Psi^{[k]}(x))_j^\alpha = (1 - \delta)^k x_j^\alpha$ for every non-compliant sector
$\alpha > 1$. -/
theorem iterate_auditMap_evader {n m : ℕ} (δ : ℝ) (x : TaxState n m) (j : Fin n) (α : Fin m)
    (hα : 0 < α.val) (k : ℕ) :
    ((auditMap δ)^[k] x) (j, α) = (1 - δ) ^ k * x (j, α) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', auditMap_def]
    simp only [Nat.ne_of_gt hα, ↓reduceIte, ih, pow_succ']
    ring

/-- Geometric decay to $0$ of every non-compliant sector share $(\Psi^{[k]}(x))_j^\alpha \to 0$
under repeated audit updates for $\delta \in (0, 1]$. -/
theorem tendsto_iterate_auditMap_evader {n m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (x : TaxState n m) (j : Fin n) (α : Fin m) (hα : 0 < α.val) :
    Tendsto (fun k ↦ ((auditMap δ)^[k] x) (j, α)) atTop (𝓝 0) := by
  simp_rw [iterate_auditMap_evader δ x j α hα]
  have hgeom : Tendsto (fun k : ℕ ↦ (1 - δ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ.2) (by linarith [hδ.1])
  simpa using hgeom.mul_const (x (j, α))

/-- Convergence of the compliant share $(\Psi^{[k]}(x))_j^1 \to \sum_{\beta=1}^m x_j^\beta$ to the
entire class-$j$ population under repeated audit updates for $\delta \in (0, 1]$. -/
theorem tendsto_iterate_auditMap_compliant {n m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (x : TaxState n m) (j : Fin n) :
    Tendsto (fun k ↦ ((auditMap δ)^[k] x) (j, ⟨0, hm⟩)) atTop (𝓝 (∑ β : Fin m, x (j, β))) := by
  have hsum_iter : ∀ k : ℕ, ∑ β : Fin m, ((auditMap δ)^[k] x) (j, β) = ∑ β : Fin m, x (j, β) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', sum_sector_auditMap, ih]
  have heq : (fun k : ℕ ↦ ((auditMap δ)^[k] x) (j, ⟨0, hm⟩)) =
      fun k ↦ (∑ β : Fin m, x (j, β)) -
        ∑ β ∈ Finset.univ.erase ⟨0, hm⟩, ((auditMap δ)^[k] x) (j, β) := by
    ext k
    have h1 := Finset.add_sum_erase Finset.univ (fun β ↦ ((auditMap δ)^[k] x) (j, β))
      (Finset.mem_univ (⟨0, hm⟩ : Fin m))
    linarith [hsum_iter k]
  have hrest : Tendsto
      (fun k : ℕ ↦ ∑ β ∈ Finset.univ.erase ⟨0, hm⟩, ((auditMap δ)^[k] x) (j, β))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_zero_sum_finset (Finset.univ.erase (⟨0, hm⟩ : Fin m)) fun β hβ ↦ by
      have hne : β ≠ ⟨0, hm⟩ := (Finset.mem_erase.mp hβ).1
      have hpos : 0 < β.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
      exact tendsto_iterate_auditMap_evader hδ x j β hpos
  rw [heq]
  simpa using (tendsto_const_nhds (x := ∑ β : Fin m, x (j, β))).sub hrest

/-- Continuity of `auditMap δ`. -/
theorem continuous_auditMap {n m : ℕ} (δ : ℝ) :
    Continuous (auditMap δ : TaxState n m → TaxState n m) := by
  refine continuous_pi fun p ↦ ?_
  unfold auditMap
  by_cases hp : p.2.val = 0
  · simp only [hp, ↓reduceIte]
    refine (continuous_apply (p.1, p.2)).add
      (continuous_const.mul (continuous_sum_fin fun β ↦ ?_))
    by_cases hβ : 0 < β.val
    · simp only [hβ, ↓reduceIte]
      exact continuous_apply (p.1, β)
    · simp only [hβ, ↓reduceIte]
      exact continuous_const
  · simp only [hp, ↓reduceIte]
    exact continuous_const.mul (continuous_apply p)

/-- Audit transition map restricted to $\mathcal{X}$. -/
def auditSimplexMap {n m : ℕ} (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (x : TaxSimplexState n m) : TaxSimplexState n m :=
  ⟨auditMap δ x.1, auditMap_mem_taxSimplex hδ x.2⟩

@[simp]
theorem auditSimplexMap_val {n m : ℕ} (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (x : TaxSimplexState n m) :
    (auditSimplexMap δ hδ x).1 = auditMap δ x.1 := by
  unfold auditSimplexMap
  rfl

/-- Borel measurability of `auditSimplexMap`. -/
theorem measurable_auditSimplexMap {n m : ℕ} (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    Measurable (auditSimplexMap δ hδ : TaxSimplexState n m → TaxSimplexState n m) :=
  ((continuous_auditMap δ).measurable.comp measurable_subtype_coe).subtype_mk

/-- Deterministic audit transition kernel $Q_{\mathrm{audit}}(x, \cdot) = \delta_{\Psi(x)}(\cdot)$
on $\mathcal{X}$. -/
noncomputable def auditKernel {n m : ℕ} (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    Kernel (TaxSimplexState n m) (TaxSimplexState n m) :=
  Kernel.deterministic (auditSimplexMap δ hδ) (measurable_auditSimplexMap δ hδ)

/-- Evaluation of `auditKernel` on a singleton `{y}`. -/
theorem auditKernel_apply_singleton {n m : ℕ} (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (x y : TaxSimplexState n m) :
    auditKernel δ hδ x {y} = Measure.dirac (auditSimplexMap δ hδ x) {y} := by
  unfold auditKernel
  rw [Kernel.deterministic_apply' _ _ (measurableSet_singleton y),
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  rfl

/-- `auditKernel` is a Markov kernel on $\mathcal{X}$. -/
instance isMarkovKernel_auditKernel (n m : ℕ) (δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    IsMarkovKernel (auditKernel (n := n) (m := m) δ hδ) :=
  Kernel.isMarkovKernel_deterministic (measurable_auditSimplexMap δ hδ)

/-- Whenever $\delta \in (0, 1]$ and at least one class contains a positive fraction of
non-compliant individuals ($\alpha > 1$), the audit kernel satisfies
$Q_{\mathrm{audit}}(x, \{x\}) = 0$. -/
theorem auditKernel_singleton_self_eq_zero {n m : ℕ} {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (x : TaxSimplexState n m) (hev : ∃ (j : Fin n) (α : Fin m), 0 < α.val ∧ 0 < x.1 (j, α)) :
    auditKernel δ hδ x {x} = 0 := by
  rcases hev with ⟨j, α, hα_pos, hx_pos⟩
  have hne : auditSimplexMap δ hδ x ≠ x := by
    intro heq
    have hcoord := congrFun (congrArg Subtype.val heq) (j, α)
    simp only [auditSimplexMap, auditMap, Nat.ne_of_gt hα_pos, ↓reduceIte] at hcoord
    nlinarith [hδ.1]
  unfold auditKernel
  rw [Kernel.deterministic_apply' _ _ (measurableSet_singleton x)]
  simp [hne]

/-- Characteristic triplet $(\phi, \lambda_{\mathrm{audit}}, Q_{\mathrm{audit}})$ of the
single-mode state-dependent audit PDMP on $\mathcal{X} \times \{()\}$. -/
noncomputable def auditPDMPCharacteristic {n m : ℕ} (params : TaxEconomy n m)
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    PDMPCharacteristic (TaxSimplexState n m) Unit where
  flow _ t x := taxSimplexFlow params t x
  flow_zero _ x := taxSimplexFlow_zero params x
  flow_add _ s t x hs ht := taxSimplexFlow_add params s t x hs ht
  rate z := auditRate γ z.1.1
  rate_measurable := (measurable_auditRate γ).comp (measurable_subtype_coe.comp measurable_fst)
  rate_nonneg z := auditRate_nonneg hγ z.1.2
  kernel := Kernel.prod
    ((auditKernel (n := n) (m := m) δ hδ).comap Prod.fst measurable_fst)
    (Kernel.deterministic (fun _ ↦ ()) measurable_const)
  isMarkovKernel := inferInstance

/-- Characteristic triplet $(\phi, \gamma_0, Q_{\mathrm{audit}})$ of the surprise-audit PDMP with
constant homogeneous Poisson intensity $\lambda_{\mathrm{audit}}(x) \equiv \gamma_0 \ge 0$. -/
noncomputable def constAuditPDMPCharacteristic {n m : ℕ} (params : TaxEconomy n m)
    {γ₀ δ : ℝ} (hγ₀ : 0 ≤ γ₀) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    PDMPCharacteristic (TaxSimplexState n m) Unit where
  flow _ t x := taxSimplexFlow params t x
  flow_zero _ x := taxSimplexFlow_zero params x
  flow_add _ s t x hs ht := taxSimplexFlow_add params s t x hs ht
  rate _ := γ₀
  rate_measurable := measurable_const
  rate_nonneg _ := hγ₀
  kernel := Kernel.prod
    ((auditKernel (n := n) (m := m) δ hδ).comap Prod.fst measurable_fst)
    (Kernel.deterministic (fun _ ↦ ()) measurable_const)
  isMarkovKernel := inferInstance

/-- Uniform exponential survival lower bound $e^{-\gamma t} \le S_{\mathrm{audit}}((x, ()), t)$
for the audit PDMP. -/
theorem exp_neg_mul_le_auditPDMPSurvival {n m : ℕ} (params : TaxEconomy n m)
    {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (x : TaxSimplexState n m) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-γ * t) ≤
      pdmpSurvival (auditPDMPCharacteristic params hγ hδ).rate
        (auditPDMPCharacteristic params hγ hδ).flow (x, ()) t := by
  have hcont : Continuous (fun s : ℝ ↦
      (auditPDMPCharacteristic params hγ hδ).rate
        ((auditPDMPCharacteristic params hγ hδ).flow () s x, ())) :=
    (continuous_auditRate γ).comp
      (continuous_subtype_val.comp (continuous_taxSimplexFlow_time params x))
  exact exp_neg_mul_le_pdmpSurvival ht (hcont.intervalIntegrable 0 t)
    (fun s _ ↦ auditRate_le_gamma hγ (taxSimplexFlow params s x).2)

/-- Post-jump states $x_i = \Psi(\phi(T_{i+1} - T_i, x_i))$ of the audit PDMP in $\mathcal{X}$. -/
noncomputable def auditPDMPStates {n m : ℕ} (params : TaxEconomy n m)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (T : ℕ → ℝ)
    (x₀ : TaxSimplexState n m) : ℕ → TaxSimplexState n m :=
  pdmpIterateStates (fun t x ↦ taxSimplexFlow params t x) (auditSimplexMap δ hδ) T x₀

/-- Piecewise deterministic sample trajectory $X(t) = \phi(t - T_i, x_i)$ for
$t \in [T_i, T_{i+1})$ of the audit PDMP. -/
noncomputable def auditPDMPTrajectory {n m : ℕ} (params : TaxEconomy n m)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (T : ℕ → ℝ)
    (x₀ : TaxSimplexState n m) (t : ℝ) : TaxState n m :=
  (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x) T
    (fun i ↦ (auditPDMPStates params hδ T x₀ i, ())) t).1.1

/-- The audit PDMP trajectory remains in $\mathcal{X}$ for all $t \in \mathbb{R}$, preserving
non-negativity and total population conservation. -/
theorem auditPDMPTrajectory_mem_taxSimplex {n m : ℕ} (params : TaxEconomy n m)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {T : ℕ → ℝ} (x₀ : TaxSimplexState n m) (t : ℝ) :
    auditPDMPTrajectory params hδ T x₀ t ∈ taxSimplex n m :=
  (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x) T
    (fun i ↦ (auditPDMPStates params hδ T x₀ i, ())) t).1.2

/-- The audit PDMP trajectory is càdlàg on $\mathbb{R}_{\ge 0}$. -/
theorem isCadlag_auditPDMPTrajectory {n m : ℕ} (params : TaxEconomy n m)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_tendsto : Tendsto T atTop atTop) (x₀ : TaxSimplexState n m) :
    IsCadlag (fun t : ℝ≥0 ↦ auditPDMPTrajectory params hδ T x₀ (t : ℝ)) := by
  have hc := isCadlag_pdmpTrajectory (flow := fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
    (fun _ x ↦ (continuous_taxSimplexFlow_time params x).continuousOn)
    hT0 hT_mono hT_tendsto (fun i ↦ (auditPDMPStates params hδ T x₀ i, ()))
  exact hc.continuous_comp (continuous_subtype_val.comp continuous_fst)

/-- The audit PDMP trajectory preserves global population income $\mu(X(t)) = \mu(x_0)$ for
all $t \ge 0$. -/
theorem globalIncome_auditPDMPTrajectory {n m : ℕ} (params : TaxEconomy n m)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_tendsto : Tendsto T atTop atTop) (x₀ : TaxSimplexState n m) {t : ℝ} (ht : 0 ≤ t) :
    globalIncome params.r (auditPDMPTrajectory params hδ T x₀ t) = globalIncome params.r x₀.1 := by
  have hstates_inc : ∀ i : ℕ,
      globalIncome params.r (auditPDMPStates params hδ T x₀ i).1 = globalIncome params.r x₀.1 :=
    pdmpIterateStates_conserved (S := Set.univ) (H := fun x : TaxSimplexState n m ↦
      globalIncome params.r x.1) hT_mono.monotone
      (fun _ _ _ _ ↦ trivial)
      (fun _ _ ↦ trivial)
      (fun x _ s hs ↦ globalIncome_taxSimplexFlow params hs x)
      (fun x _ ↦ globalIncome_auditMap params.r δ x.1)
      trivial
  unfold auditPDMPTrajectory
  rw [pdmpTrajectory_conserved
    (flow := fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
    (S := Set.univ)
    (states := fun i ↦ (auditPDMPStates params hδ T x₀ i, ()))
    (H := fun z : TaxSimplexState n m × Unit ↦ globalIncome params.r z.1.1)
    hT0 hT_mono hT_tendsto
    (fun _ ↦ trivial)
    (fun z _ s hs ↦ globalIncome_taxSimplexFlow params hs z.1)
    (fun i ↦ by unfold auditPDMPStates; simp only [pdmpIterateStates_zero]; exact hstates_inc i) ht]
  unfold auditPDMPStates
  simp only [pdmpIterateStates_zero]

/-- Post-candidate-event simplex states of the stochastic audit PDMP constructed via exact
Lewis–Shedler Poisson thinning at dominating rate $\gamma$: at candidate arrival $T^*_{i+1}$ with
uniform mark $u_i$, the pre-jump state $x^- = \phi(\omega_i, x_i)$ jumps to $\Psi(x^-)$ if
$u_i \le \lambda_{\mathrm{audit}}(x^-) / \gamma$ and continues deterministically at $x^-$
otherwise. -/
noncomputable def auditThinningStates {n m : ℕ} (params : TaxEconomy n m)
    (γ δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m)
    (ξ : PDMPThinningSample) : ℕ → TaxSimplexState n m
  | 0 => x₀
  | i + 1 =>
    let xPrev := auditThinningStates params γ δ hδ x₀ ξ i
    let xMinus := taxSimplexFlow params ((ξ i).1 : ℝ) xPrev
    if (ξ i).2.1 ≤ lewisShedlerAcceptProb (auditRate γ) γ xMinus.1 then
      auditSimplexMap δ hδ xMinus
    else
      xMinus

private lemma measurable_auditThinningStates {n m : ℕ} (params : TaxEconomy n m)
    (γ δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m) (i : ℕ) :
    Measurable (fun ξ : PDMPThinningSample ↦ auditThinningStates params γ δ hδ x₀ ξ i) := by
  induction i with
  | zero => exact measurable_const
  | succ k ih =>
    unfold auditThinningStates
    have hdt : Measurable (fun ξ : PDMPThinningSample ↦ ((ξ k).1 : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_fst.comp (measurable_pi_apply k))
    have hxMinus : Measurable (fun ξ : PDMPThinningSample ↦
        taxSimplexFlow params ((ξ k).1 : ℝ) (auditThinningStates params γ δ hδ x₀ ξ k)) :=
      (measurable_taxSimplexFlow_uncurry params).comp (hdt.prodMk ih)
    have hu : Measurable (fun ξ : PDMPThinningSample ↦ (ξ k).2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply k))
    have hacc : Measurable (fun ξ : PDMPThinningSample ↦
        lewisShedlerAcceptProb (auditRate γ) γ
          (taxSimplexFlow params ((ξ k).1 : ℝ) (auditThinningStates params γ δ hδ x₀ ξ k)).1) := by
      have heq : (fun ξ : PDMPThinningSample ↦ lewisShedlerAcceptProb (auditRate γ) γ
          (taxSimplexFlow params ((ξ k).1 : ℝ) (auditThinningStates params γ δ hδ x₀ ξ k)).1) =
          fun ξ ↦ auditRate γ (taxSimplexFlow params ((ξ k).1 : ℝ)
            (auditThinningStates params γ δ hδ x₀ ξ k)).1 / γ := by
        ext ξ; exact lewisShedlerAcceptProb_def _ _ _
      rw [heq]
      exact ((measurable_auditRate γ).comp (measurable_subtype_coe.comp hxMinus)).div_const γ
    exact Measurable.ite (measurableSet_le hu hacc)
      ((measurable_auditSimplexMap δ hδ).comp hxMinus) hxMinus

/-- Stochastic audit PDMP sample path $X(t, \xi) \in \mathcal{X}$ realized via exact
Lewis–Shedler thinning on `(PDMPThinningSample, pdmpThinningMeasure γ)`. -/
noncomputable def auditPDMPProcess {n m : ℕ} (params : TaxEconomy n m)
    (γ δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m)
    (t : ℝ) (ξ : PDMPThinningSample) : TaxSimplexState n m :=
  (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
    (pdmpCandidateTime ξ) (fun i ↦ (auditThinningStates params γ δ hδ x₀ ξ i, ())) t).1

/-- Measurability of the time-$t$ state $\xi \mapsto X(t, \xi)$ of `auditPDMPProcess`. -/
theorem measurable_auditPDMPProcess {n m : ℕ} (params : TaxEconomy n m)
    (γ δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m) (t : ℝ) :
    Measurable (auditPDMPProcess params γ δ hδ x₀ t) := by
  have heq : auditPDMPProcess params γ δ hδ x₀ t =
      fun ξ ↦ taxSimplexFlow params
        (t - pdmpCandidateTime ξ (pdmpIntervalIndex (pdmpCandidateTime ξ) t))
        (auditThinningStates params γ δ hδ x₀ ξ (pdmpIntervalIndex (pdmpCandidateTime ξ) t)) := by
    funext ξ
    unfold auditPDMPProcess
    rw [pdmpTrajectory_def]
  rw [heq]
  have hidx : Measurable (fun ξ : PDMPThinningSample ↦ pdmpIntervalIndex (pdmpCandidateTime ξ) t) :=
    measurable_pdmpIntervalIndex measurable_pdmpCandidateTime t
  have hT_idx : Measurable (fun ξ : PDMPThinningSample ↦
      pdmpCandidateTime ξ (pdmpIntervalIndex (pdmpCandidateTime ξ) t)) :=
    measurable_nat_index_eval measurable_pdmpCandidateTime hidx
  have hS_idx : Measurable (fun ξ : PDMPThinningSample ↦
      auditThinningStates params γ δ hδ x₀ ξ (pdmpIntervalIndex (pdmpCandidateTime ξ) t)) :=
    measurable_nat_index_eval (measurable_auditThinningStates params γ δ hδ x₀) hidx
  exact (measurable_taxSimplexFlow_uncurry params).comp
    ((measurable_const.sub hT_idx).prodMk hS_idx)

/-- Marginal probability law $\mathrm{Law}(X(t))$ of the stochastic audit PDMP at time $t$
starting from $x_0 \in \mathcal{X}$. -/
noncomputable def auditPDMPLaw {n m : ℕ} (params : TaxEconomy n m)
    (γ δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m) (t : ℝ) :
    ProbabilityMeasure (TaxSimplexState n m) :=
  let P : ProbabilityMeasure PDMPThinningSample :=
    ⟨pdmpThinningMeasure γ, isProbabilityMeasure_pdmpThinningMeasure γ⟩
  P.map (auditPDMPProcess params γ δ hδ x₀ t)

/-- Almost-sure non-explosion, finite jump count on bounded intervals, càdlàg path regularity,
and global income conservation of the stochastic audit PDMP. -/
theorem ae_nonExplosion_and_conservation_auditPDMPProcess {n m : ℕ} (params : TaxEconomy n m)
    (γ δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m) :
    ∀ᵐ ξ ∂pdmpThinningMeasure γ,
      StrictMono (pdmpCandidateTime ξ) ∧
      Tendsto (pdmpCandidateTime ξ) atTop atTop ∧
      (∀ t : ℝ, {i : ℕ | pdmpCandidateTime ξ (i + 1) ≤ t}.Finite) ∧
      IsCadlag (fun t : ℝ≥0 ↦ auditPDMPProcess params γ δ hδ x₀ (t : ℝ) ξ) ∧
      ∀ t : ℝ, 0 ≤ t →
        globalIncome params.r (auditPDMPProcess params γ δ hδ x₀ t ξ).1 =
          globalIncome params.r x₀.1 := by
  filter_upwards [ae_strictMono_and_tendsto_pdmpCandidateTime γ] with ξ ⟨hmono, htend⟩
  have hstates_inc : ∀ i : ℕ,
      globalIncome params.r (auditThinningStates params γ δ hδ x₀ ξ i).1 =
        globalIncome params.r x₀.1 := by
    intro i
    induction i with
    | zero => rfl
    | succ k ih =>
      unfold auditThinningStates
      dsimp only
      split_ifs
      · change globalIncome params.r
          (auditMap δ (taxSimplexFlow params ((ξ k).1 : ℝ)
            (auditThinningStates params γ δ hδ x₀ ξ k)).1) = _
        rw [globalIncome_auditMap, globalIncome_taxSimplexFlow params (NNReal.coe_nonneg _), ih]
      · rw [globalIncome_taxSimplexFlow params (NNReal.coe_nonneg _), ih]
  refine ⟨hmono, htend, finite_jumpTimes_le_of_tendsto htend, ?_, fun t ht ↦ ?_⟩
  · have hc := isCadlag_pdmpTrajectory (flow := fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
      (fun _ x ↦ (continuous_taxSimplexFlow_time params x).continuousOn)
      (pdmpCandidateTime_zero ξ) hmono htend
      (fun i ↦ (auditThinningStates params γ δ hδ x₀ ξ i, ()))
    exact hc.continuous_comp continuous_fst
  · exact pdmpTrajectory_conserved (S := Set.univ)
      (H := fun z : TaxSimplexState n m × Unit ↦ globalIncome params.r z.1.1)
      (pdmpCandidateTime_zero ξ) hmono htend
      (fun _ ↦ trivial)
      (fun z _ s hs ↦ globalIncome_taxSimplexFlow params hs z.1)
      hstates_inc ht

/-- Empirical long-time stationarity predicate for `auditPDMPLaw` under positive audit intensity
$\gamma > 0$: for every initial state $x_0 \in \mathcal{X}$, the marginal law converges weakly to a
Dirac measure $\delta_{x^*}$ concentrated at a fully compliant state $x^* \in \mathcal{X}$ with
preserved income $\mu(x^*) = \mu(x_0)$, and initial states $x_0, y_0 \in \mathcal{X}$ sharing
evasion-sector ratios across income classes and initial average income converge to the same
compliant equilibrium $x^*$. -/
def EmpiricalAuditStationarity {n m : ℕ} (params : TaxEconomy n m)
    (γ δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) : Prop :=
  0 < γ →
    (∀ x₀ : TaxSimplexState n m, ∃ x_star : TaxSimplexState n m,
      (∀ (j : Fin n) (α : Fin m), 0 < α.val → x_star.1 (j, α) = 0) ∧
      globalIncome params.r x_star.1 = globalIncome params.r x₀.1 ∧
      Tendsto (auditPDMPLaw params γ δ hδ x₀) atTop
        (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩)) ∧
    (∀ x₀ y₀ : TaxSimplexState n m, SameSectorRatioAndIncome params.r x₀.1 y₀.1 →
      ∃ x_star : TaxSimplexState n m,
        (∀ (j : Fin n) (α : Fin m), 0 < α.val → x_star.1 (j, α) = 0) ∧
        Tendsto (auditPDMPLaw params γ δ hδ x₀) atTop
          (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩) ∧
        Tendsto (auditPDMPLaw params γ δ hδ y₀) atTop
          (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩))

@[simp, grind =]
theorem empiricalAuditStationarity_iff {n m : ℕ} (params : TaxEconomy n m)
    (γ δ : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    EmpiricalAuditStationarity params γ δ hδ ↔
      0 < γ →
        (∀ x₀ : TaxSimplexState n m, ∃ x_star : TaxSimplexState n m,
          (∀ (j : Fin n) (α : Fin m), 0 < α.val → x_star.1 (j, α) = 0) ∧
          globalIncome params.r x_star.1 = globalIncome params.r x₀.1 ∧
          Tendsto (auditPDMPLaw params γ δ hδ x₀) atTop
            (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩)) ∧
        (∀ x₀ y₀ : TaxSimplexState n m, SameSectorRatioAndIncome params.r x₀.1 y₀.1 →
          ∃ x_star : TaxSimplexState n m,
            (∀ (j : Fin n) (α : Fin m), 0 < α.val → x_star.1 (j, α) = 0) ∧
            Tendsto (auditPDMPLaw params γ δ hδ x₀) atTop
              (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩) ∧
            Tendsto (auditPDMPLaw params γ δ hδ y₀) atTop
              (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩)) :=
  Iff.rfl

/-! ### Section 4.2: Behavioural Imitation PDMP -/

/-- State-dependent imitation jump intensity
$\lambda_{\mathrm{imitation}}(x) = \eta \sum_{j=1}^n x_j^1$. -/
def imitationRate {n m : ℕ} (η : ℝ) (x : TaxState n m) : ℝ :=
  η * ∑ j : Fin n, if hm : 0 < m then x (j, ⟨0, hm⟩) else 0

theorem imitationRate_def {n m : ℕ} (η : ℝ) (x : TaxState n m) :
    imitationRate η x = η * ∑ j : Fin n, if hm : 0 < m then x (j, ⟨0, hm⟩) else 0 := by
  unfold imitationRate
  rfl

/-- Non-negativity of `imitationRate η x` on `taxSimplex n m` when $\eta \ge 0$. -/
theorem imitationRate_nonneg {n m : ℕ} {η : ℝ} (hη : 0 ≤ η) {x : TaxState n m}
    (hx : x ∈ taxSimplex n m) :
    0 ≤ imitationRate η x := by
  unfold imitationRate
  refine mul_nonneg hη (Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs with hm
  · exact nonneg_of_mem_taxSimplex hx j ⟨0, hm⟩
  · exact le_rfl

/-- Uniform upper bound $\lambda_{\mathrm{imitation}}(x) \le \eta$ on `taxSimplex n m` when
$\eta \ge 0$. -/
theorem imitationRate_le_eta {n m : ℕ} {η : ℝ} (hη : 0 ≤ η) {x : TaxState n m}
    (hx : x ∈ taxSimplex n m) :
    imitationRate η x ≤ η := by
  unfold imitationRate
  have hsum : (∑ j : Fin n, if hm : 0 < m then x (j, ⟨0, hm⟩) else 0) ≤ 1 := by
    calc
      (∑ j : Fin n, if hm : 0 < m then x (j, ⟨0, hm⟩) else 0)
        ≤ ∑ j : Fin n, ∑ α : Fin m, x (j, α) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with hm
          · exact Finset.single_le_sum (f := fun α : Fin m ↦ x (j, α))
              (fun α _ ↦ nonneg_of_mem_taxSimplex hx j α) (Finset.mem_univ (⟨0, hm⟩ : Fin m))
          · exact Finset.sum_nonneg fun α _ ↦ nonneg_of_mem_taxSimplex hx j α
      _ = 1 := by
          rw [← totalPopulation_def]
          exact totalPopulation_eq_one_of_mem hx
  calc
    η * (∑ j : Fin n, if hm : 0 < m then x (j, ⟨0, hm⟩) else 0)
      ≤ η * 1 := mul_le_mul_of_nonneg_left hsum hη
    _ = η := mul_one η

/-- Continuity of the linear intensity functional `imitationRate η`. -/
theorem continuous_imitationRate {n m : ℕ} (η : ℝ) :
    Continuous (imitationRate η : TaxState n m → ℝ) := by
  unfold imitationRate
  refine continuous_const.mul (continuous_sum_fin fun j ↦ ?_)
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    exact continuous_apply (j, (⟨0, hm⟩ : Fin m))
  · simp only [hm, ↓reduceDIte]
    exact continuous_const

/-- Borel measurability of `imitationRate η`. -/
theorem measurable_imitationRate {n m : ℕ} (η : ℝ) :
    Measurable (imitationRate η : TaxState n m → ℝ) :=
  (continuous_imitationRate η).measurable

/-- Behavioural imitation post-jump transition map
$\Phi : \mathbb{R}^{n \times m} \to \mathbb{R}^{n \times m}$, shifting a proportion
$\epsilon \in (0, 1]$ of each sector $\alpha < m$ one sector upward toward higher evasion
($\alpha + 1$) within each income class $j$. -/
def imitationMap {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) (x : TaxState n m) : TaxState n m :=
  fun p ↦
    if h0 : p.2.val = 0 then
      (1 - ε) * x p
    else if hlast : p.2.val + 1 = m then
      x p + ε * x (p.1, ⟨p.2.val - 1, by omega⟩)
    else
      (1 - ε) * x p + ε * x (p.1, ⟨p.2.val - 1, by omega⟩)

theorem imitationMap_def {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) (x : TaxState n m) (p : Fin n × Fin m) :
    imitationMap hm ε x p =
      if h0 : p.2.val = 0 then
        (1 - ε) * x p
      else if hlast : p.2.val + 1 = m then
        x p + ε * x (p.1, ⟨p.2.val - 1, by omega⟩)
      else
        (1 - ε) * x p + ε * x (p.1, ⟨p.2.val - 1, by omega⟩) := by
  unfold imitationMap
  rfl

/-- Within every income class $j$, `imitationMap` preserves the class population share
$\sum_{\alpha=1}^m \Phi_j^\alpha(x) = \sum_{\alpha=1}^m x_j^\alpha$. -/
theorem sum_sector_imitationMap {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) (x : TaxState n m) (j : Fin n) :
    ∑ α : Fin m, imitationMap hm ε x (j, α) = ∑ α : Fin m, x (j, α) := by
  unfold imitationMap
  dsimp only
  have hsplit : ∀ α : Fin m,
      (if h0 : α.val = 0 then (1 - ε) * x (j, α)
       else if hlast : α.val + 1 = m then x (j, α) + ε * x (j, ⟨α.val - 1, by omega⟩)
       else (1 - ε) * x (j, α) + ε * x (j, ⟨α.val - 1, by omega⟩)) =
      x (j, α) +
        (if h0 : 0 < α.val then ε * x (j, ⟨α.val - 1, by omega⟩) else 0) -
        (if α.val + 1 < m then ε * x (j, α) else 0) := by
    intro α
    by_cases h0 : α.val = 0
    · rw [dite_eq_left h0, dite_eq_right (by omega), ite_eq_left (by omega)]
      ring
    · by_cases hlast : α.val + 1 = m
      · rw [dite_eq_right h0, dite_eq_left hlast, dite_eq_left (by omega),
          ite_eq_right (by omega)]
        ring
      · rw [dite_eq_right h0, dite_eq_right hlast, dite_eq_left (by omega),
          ite_eq_left (by omega)]
        ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have htele : (∑ α : Fin m,
      if h0 : 0 < α.val then ε * x (j, ⟨α.val - 1, by omega⟩) else 0) =
      ∑ α : Fin m, if α.val + 1 < m then ε * x (j, α) else 0 := by
    cases m with
    | zero => omega
    | succ m' =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add,
        Fin.val_last, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2 : k.castSucc.val + 1 < m' + 1 := Nat.succ_lt_succ k.isLt
      simp only [h2, ↓reduceIte, Fin.val_succ, Nat.add_sub_cancel]
      rfl
  rw [htele, add_sub_cancel_right]

/-- For every $\epsilon \in (0, 1]$ and $x \in \mathcal{X}$, the imitation update $\Phi(x)$
satisfies $\Phi(x) \in \mathcal{X}$. -/
theorem imitationMap_mem_taxSimplex {n m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    imitationMap hm ε x ∈ taxSimplex n m := by
  rw [mem_taxSimplex_iff]
  refine ⟨fun j α ↦ ?_, ?_⟩
  · unfold imitationMap
    dsimp only
    have h1mε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
    split_ifs with h0 hlast
    · exact mul_nonneg h1mε (nonneg_of_mem_taxSimplex hx j α)
    · exact add_nonneg (nonneg_of_mem_taxSimplex hx j α)
        (mul_nonneg hε.1.le (nonneg_of_mem_taxSimplex hx j ⟨α.val - 1, by omega⟩))
    · exact add_nonneg (mul_nonneg h1mε (nonneg_of_mem_taxSimplex hx j α))
        (mul_nonneg hε.1.le (nonneg_of_mem_taxSimplex hx j ⟨α.val - 1, by omega⟩))
  · simp_rw [sum_sector_imitationMap, ← totalPopulation_def]
    exact totalPopulation_eq_one_of_mem hx

/-- Global population income is preserved by the imitation transition map $\Phi$. -/
theorem globalIncome_imitationMap {n m : ℕ} (hm : 2 ≤ m) (r : Fin n → ℝ) (ε : ℝ)
    (x : TaxState n m) :
    globalIncome r (imitationMap hm ε x) = globalIncome r x := by
  rw [globalIncome_def, globalIncome_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_sector_imitationMap]

/-- Closed-form geometric iteration of the compliant share under repeated imitation updates:
$(\Phi^{[k]}(x))_j^1 = (1 - \epsilon)^k x_j^1$. -/
theorem iterate_imitationMap_compliant {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) (x : TaxState n m)
    (j : Fin n) (k : ℕ) :
    ((imitationMap hm ε)^[k] x) (j, ⟨0, by omega⟩) = (1 - ε) ^ k * x (j, ⟨0, by omega⟩) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', imitationMap_def]
    simp only [↓reduceDIte, ih, pow_succ']
    ring

/-- Geometric decay to $0$ of the compliant share $(\Phi^{[k]}(x))_j^1 \to 0$ as $k \to \infty$
under repeated imitation updates for $\epsilon \in (0, 1]$. -/
theorem tendsto_iterate_imitationMap_compliant {n m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (x : TaxState n m) (j : Fin n) :
    Tendsto (fun k ↦ ((imitationMap hm ε)^[k] x) (j, ⟨0, by omega⟩)) atTop (𝓝 0) := by
  simp_rw [iterate_imitationMap_compliant hm ε x j]
  have hgeom : Tendsto (fun k : ℕ ↦ (1 - ε) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε.2) (by linarith [hε.1])
  simpa using hgeom.mul_const (x (j, ⟨0, by omega⟩))

private lemma tendsto_zero_of_linear_rec {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    {a b : ℕ → ℝ} (hrec : ∀ k, a (k + 1) = (1 - ε) * a k + ε * b k)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hb ⊢
  intro η hη
  obtain ⟨N₁, hN₁⟩ := hb (η / 2) (half_pos hη)
  have h1mε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have hbound : ∀ d : ℕ, |a (N₁ + d)| ≤ (1 - ε) ^ d * |a N₁| + η / 2 := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ d ih =>
      rw [Nat.add_succ, hrec]
      have hb_le : |b (N₁ + d)| ≤ η / 2 := by
        have := hN₁ (N₁ + d) (Nat.le_add_right N₁ d)
        rw [Real.dist_eq, sub_zero] at this
        exact this.le
      calc
        |(1 - ε) * a (N₁ + d) + ε * b (N₁ + d)|
          ≤ |(1 - ε) * a (N₁ + d)| + |ε * b (N₁ + d)| := abs_add_le _ _
        _ = (1 - ε) * |a (N₁ + d)| + ε * |b (N₁ + d)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1mε, abs_of_nonneg hε.1.le]
        _ ≤ (1 - ε) * ((1 - ε) ^ d * |a N₁| + η / 2) + ε * (η / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ih h1mε)
              (mul_le_mul_of_nonneg_left hb_le hε.1.le)
        _ = (1 - ε) ^ (d + 1) * |a N₁| + η / 2 := by ring
  have hgeom : Tendsto (fun d : ℕ ↦ (1 - ε) ^ d * |a N₁|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1mε (by linarith [hε.1])).mul_const
      |a N₁|
  rw [Metric.tendsto_atTop] at hgeom
  obtain ⟨N₂, hN₂⟩ := hgeom (η / 2) (half_pos hη)
  refine ⟨N₁ + N₂, fun k hk ↦ ?_⟩
  have hk_eq : k = N₁ + (k - N₁) := (Nat.add_sub_of_le (by omega)).symm
  have hd_lt : (1 - ε) ^ (k - N₁) * |a N₁| < η / 2 := by
    have := hN₂ (k - N₁) (by omega)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg h1mε _) (abs_nonneg _))] at this
    exact this
  rw [Real.dist_eq, sub_zero, hk_eq]
  linarith [hbound (k - N₁)]

/-- Decay to $0$ of every non-maximal sector share $(\Phi^{[k]}(x))_j^\alpha \to 0$ ($\alpha < m$)
under repeated imitation updates for $\epsilon \in (0, 1]$. -/
theorem tendsto_iterate_imitationMap_nonlast {n m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (x : TaxState n m) (j : Fin n) (α : Fin m)
    (hα : α.val + 1 < m) :
    Tendsto (fun k ↦ ((imitationMap hm ε)^[k] x) (j, α)) atTop (𝓝 0) := by
  suffices ∀ v : ℕ, ∀ β : Fin m, β.val = v → β.val + 1 < m →
      Tendsto (fun k ↦ ((imitationMap hm ε)^[k] x) (j, β)) atTop (𝓝 0) from
    this α.val α rfl hα
  intro v
  induction v with
  | zero =>
    intro β hβ0 _
    have hβ_eq : β = ⟨0, Nat.lt_of_lt_of_le (by omega : 0 < 2) hm⟩ := Fin.ext hβ0
    rw [hβ_eq]
    exact tendsto_iterate_imitationMap_compliant hm hε x j
  | succ v ih =>
    intro β hβ_val hβ_lt
    let prev : Fin m := ⟨v, by omega⟩
    have hprev_tend : Tendsto (fun k ↦ ((imitationMap hm ε)^[k] x) (j, prev)) atTop (𝓝 0) :=
      ih prev rfl (by dsimp [prev]; omega)
    refine tendsto_zero_of_linear_rec hε (fun k ↦ ?_) hprev_tend
    rw [Function.iterate_succ_apply', imitationMap_def]
    have h0 : ¬(β.val = 0) := by omega
    have hlast : ¬(β.val + 1 = m) := by omega
    rw [dite_eq_right h0, dite_eq_right hlast]
    have hprev_eq : (⟨β.val - 1, by omega⟩ : Fin m) = prev := by
      ext; dsimp [prev]; omega
    rw [hprev_eq]

/-- Convergence of the highest-evasion sector share
$(\Phi^{[k]}(x))_j^m \to \sum_{\beta=1}^m x_j^\beta$ to the entire class-$j$ population under
repeated imitation updates for $\epsilon \in (0, 1]$. -/
theorem tendsto_iterate_imitationMap_last {n m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (x : TaxState n m) (j : Fin n) :
    Tendsto (fun k ↦ ((imitationMap hm ε)^[k] x) (j, ⟨m - 1, by omega⟩)) atTop
      (𝓝 (∑ β : Fin m, x (j, β))) := by
  let last : Fin m := ⟨m - 1, by omega⟩
  have hsum_iter : ∀ k : ℕ,
      ∑ β : Fin m, ((imitationMap hm ε)^[k] x) (j, β) = ∑ β : Fin m, x (j, β) := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', sum_sector_imitationMap, ih]
  have heq : (fun k : ℕ ↦ ((imitationMap hm ε)^[k] x) (j, last)) =
      fun k ↦ (∑ β : Fin m, x (j, β)) -
        ∑ β ∈ Finset.univ.erase last, ((imitationMap hm ε)^[k] x) (j, β) := by
    ext k
    have h1 := Finset.add_sum_erase Finset.univ (fun β ↦ ((imitationMap hm ε)^[k] x) (j, β))
      (Finset.mem_univ last)
    linarith [hsum_iter k]
  have hrest : Tendsto
      (fun k : ℕ ↦ ∑ β ∈ Finset.univ.erase last, ((imitationMap hm ε)^[k] x) (j, β))
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_zero_sum_finset (Finset.univ.erase last) fun β hβ ↦ by
      have hne : β ≠ last := (Finset.mem_erase.mp hβ).1
      have hlt : β.val + 1 < m := by
        have hne_val : β.val ≠ m - 1 := fun hv ↦ hne (Fin.ext hv)
        have := β.isLt
        omega
      exact tendsto_iterate_imitationMap_nonlast hm hε x j β hlt
  rw [heq]
  simpa using (tendsto_const_nhds (x := ∑ β : Fin m, x (j, β))).sub hrest

/-- Continuity of `imitationMap hm ε`. -/
theorem continuous_imitationMap {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) :
    Continuous (imitationMap hm ε : TaxState n m → TaxState n m) := by
  refine continuous_pi fun p ↦ ?_
  unfold imitationMap
  split_ifs
  · exact continuous_const.mul (continuous_apply p)
  · exact (continuous_apply p).add (continuous_const.mul (continuous_apply _))
  · exact (continuous_const.mul (continuous_apply p)).add
      (continuous_const.mul (continuous_apply _))

/-- Imitation transition map restricted to $\mathcal{X}$. -/
def imitationSimplexMap {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x : TaxSimplexState n m) : TaxSimplexState n m :=
  ⟨imitationMap hm ε x.1, imitationMap_mem_taxSimplex hm hε x.2⟩

@[simp]
theorem imitationSimplexMap_val {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x : TaxSimplexState n m) :
    (imitationSimplexMap hm ε hε x).1 = imitationMap hm ε x.1 := by
  unfold imitationSimplexMap
  rfl

/-- Borel measurability of `imitationSimplexMap`. -/
theorem measurable_imitationSimplexMap {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Measurable (imitationSimplexMap hm ε hε : TaxSimplexState n m → TaxSimplexState n m) :=
  ((continuous_imitationMap hm ε).measurable.comp measurable_subtype_coe).subtype_mk

/-- Deterministic imitation transition kernel
$Q_{\mathrm{imitation}}(x, \cdot) = \delta_{\Phi(x)}(\cdot)$ on $\mathcal{X}$. -/
noncomputable def imitationKernel {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Kernel (TaxSimplexState n m) (TaxSimplexState n m) :=
  Kernel.deterministic (imitationSimplexMap hm ε hε) (measurable_imitationSimplexMap hm ε hε)

/-- Evaluation of `imitationKernel` on a singleton `{y}`. -/
theorem imitationKernel_apply_singleton {n m : ℕ} (hm : 2 ≤ m) (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x y : TaxSimplexState n m) :
    imitationKernel hm ε hε x {y} = Measure.dirac (imitationSimplexMap hm ε hε x) {y} := by
  unfold imitationKernel
  rw [Kernel.deterministic_apply' _ _ (measurableSet_singleton y),
    Measure.dirac_apply' _ (measurableSet_singleton y)]
  rfl

/-- `imitationKernel` is a Markov kernel on $\mathcal{X}$. -/
instance isMarkovKernel_imitationKernel (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    IsMarkovKernel (imitationKernel (n := n) (m := m) hm ε hε) :=
  Kernel.isMarkovKernel_deterministic (measurable_imitationSimplexMap hm ε hε)

/-- Whenever $\epsilon \in (0, 1]$ and some income class contains a positive fraction of compliant
individuals or intermediate evaders ($\alpha < m$), the imitation kernel satisfies
$Q_{\mathrm{imitation}}(x, \{x\}) = 0$. -/
theorem imitationKernel_singleton_self_eq_zero {n m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (x : TaxSimplexState n m)
    (hcomp : ∃ (j : Fin n) (α : Fin m), α.val + 1 < m ∧ 0 < x.1 (j, α)) :
    imitationKernel hm ε hε x {x} = 0 := by
  rcases hcomp with ⟨j, α, hα_lt, hx_pos⟩
  have hne : imitationSimplexMap hm ε hε x ≠ x := by
    intro heq
    by_cases h0 : α.val = 0
    · have hcoord := congrFun (congrArg Subtype.val heq) (j, α)
      simp only [imitationSimplexMap, imitationMap, h0, ↓reduceDIte] at hcoord
      nlinarith [hε.1]
    · have hcoord := congrFun (congrArg Subtype.val heq) (j, ⟨0, by omega⟩)
      simp only [imitationSimplexMap, imitationMap, ↓reduceDIte] at hcoord
      have h0_zero : x.1 (j, ⟨0, by omega⟩) = 0 := by nlinarith [hε.1]
      have hmin : ∃ k : ℕ, ∃ hk : k < m, k + 1 < m ∧ 0 < x.1 (j, ⟨k, hk⟩) ∧
          ∀ r : ℕ, ∀ hr : r < k, x.1 (j, ⟨r, by omega⟩) = 0 := by
        let P : ℕ → Prop := fun k ↦ ∃ hk : k < m, k + 1 < m ∧ 0 < x.1 (j, ⟨k, hk⟩)
        have hex : ∃ k, P k := ⟨α.val, α.isLt, hα_lt, hx_pos⟩
        classical
        refine ⟨Nat.find hex, ?_⟩
        obtain ⟨hk, hk1, hkpos⟩ := Nat.find_spec hex
        refine ⟨hk, hk1, hkpos, fun r hr ↦ ?_⟩
        have hnot := Nat.find_min hex hr
        have hnonneg : 0 ≤ x.1 (j, ⟨r, by omega⟩) := nonneg_of_mem_taxSimplex x.2 j ⟨r, by omega⟩
        by_contra hne0
        exact hnot ⟨by omega, by omega, lt_of_le_of_ne hnonneg (Ne.symm hne0)⟩
      rcases hmin with ⟨k, hk, hk1, hkpos, hprev0⟩
      have hcoord_k := congrFun (congrArg Subtype.val heq) (j, ⟨k, hk⟩)
      simp only [imitationSimplexMap, imitationMap] at hcoord_k
      by_cases hk0 : k = 0
      · subst hk0
        exact absurd h0_zero (ne_of_gt hkpos)
      · have hnotlast : ¬(k + 1 = m) := by omega
        simp only [hk0, hnotlast, ↓reduceDIte] at hcoord_k
        have hprev_eq := hprev0 (k - 1) (by omega)
        rw [hprev_eq, mul_zero, add_zero] at hcoord_k
        nlinarith [hε.1]
  unfold imitationKernel
  rw [Kernel.deterministic_apply' _ _ (measurableSet_singleton x)]
  simp [hne]

/-- Characteristic triplet $(\phi, \lambda_{\mathrm{imitation}}, Q_{\mathrm{imitation}})$ of the
single-mode state-dependent imitation PDMP on $\mathcal{X} \times \{()\}$. -/
noncomputable def imitationPDMPCharacteristic {n m : ℕ} (params : TaxEconomy n m)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    PDMPCharacteristic (TaxSimplexState n m) Unit where
  flow _ t x := taxSimplexFlow params t x
  flow_zero _ x := taxSimplexFlow_zero params x
  flow_add _ s t x hs ht := taxSimplexFlow_add params s t x hs ht
  rate z := imitationRate η z.1.1
  rate_measurable := (measurable_imitationRate η).comp (measurable_subtype_coe.comp measurable_fst)
  rate_nonneg z := imitationRate_nonneg hη z.1.2
  kernel := Kernel.prod
    ((imitationKernel (n := n) (m := m) params.hm ε hε).comap Prod.fst measurable_fst)
    (Kernel.deterministic (fun _ ↦ ()) measurable_const)
  isMarkovKernel := inferInstance

/-- Characteristic triplet $(\phi, \eta_0, Q_{\mathrm{imitation}})$ of the behavioural imitation
PDMP with constant homogeneous Poisson intensity $\lambda_{\mathrm{imitation}}(x) \equiv \eta_0
\ge 0$. -/
noncomputable def constImitationPDMPCharacteristic {n m : ℕ} (params : TaxEconomy n m)
    {η₀ ε : ℝ} (hη₀ : 0 ≤ η₀) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    PDMPCharacteristic (TaxSimplexState n m) Unit where
  flow _ t x := taxSimplexFlow params t x
  flow_zero _ x := taxSimplexFlow_zero params x
  flow_add _ s t x hs ht := taxSimplexFlow_add params s t x hs ht
  rate _ := η₀
  rate_measurable := measurable_const
  rate_nonneg _ := hη₀
  kernel := Kernel.prod
    ((imitationKernel (n := n) (m := m) params.hm ε hε).comap Prod.fst measurable_fst)
    (Kernel.deterministic (fun _ ↦ ()) measurable_const)
  isMarkovKernel := inferInstance

/-- Uniform exponential survival lower bound $e^{-\eta t} \le S_{\mathrm{imitation}}((x, ()), t)$
for the imitation PDMP. -/
theorem exp_neg_mul_le_imitationPDMPSurvival {n m : ℕ} (params : TaxEconomy n m)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x : TaxSimplexState n m) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-η * t) ≤
      pdmpSurvival (imitationPDMPCharacteristic params hη hε).rate
        (imitationPDMPCharacteristic params hη hε).flow (x, ()) t := by
  have hcont : Continuous (fun s : ℝ ↦
      (imitationPDMPCharacteristic params hη hε).rate
        ((imitationPDMPCharacteristic params hη hε).flow () s x, ())) :=
    (continuous_imitationRate η).comp
      (continuous_subtype_val.comp (continuous_taxSimplexFlow_time params x))
  exact exp_neg_mul_le_pdmpSurvival ht (hcont.intervalIntegrable 0 t)
    (fun s _ ↦ imitationRate_le_eta hη (taxSimplexFlow params s x).2)

/-- Post-jump states $x_i = \Phi(\phi(T_{i+1} - T_i, x_i))$ of the imitation PDMP in
$\mathcal{X}$. -/
noncomputable def imitationPDMPStates {n m : ℕ} (params : TaxEconomy n m)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (T : ℕ → ℝ)
    (x₀ : TaxSimplexState n m) : ℕ → TaxSimplexState n m :=
  pdmpIterateStates (fun t x ↦ taxSimplexFlow params t x)
    (imitationSimplexMap params.hm ε hε) T x₀

/-- Piecewise deterministic sample trajectory $X(t) = \phi(t - T_i, x_i)$ for
$t \in [T_i, T_{i+1})$ of the imitation PDMP. -/
noncomputable def imitationPDMPTrajectory {n m : ℕ} (params : TaxEconomy n m)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (T : ℕ → ℝ)
    (x₀ : TaxSimplexState n m) (t : ℝ) : TaxState n m :=
  (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x) T
    (fun i ↦ (imitationPDMPStates params hε T x₀ i, ())) t).1.1

/-- The imitation PDMP trajectory remains in $\mathcal{X}$ for all $t \in \mathbb{R}$, preserving
non-negativity and total population conservation. -/
theorem imitationPDMPTrajectory_mem_taxSimplex {n m : ℕ} (params : TaxEconomy n m)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {T : ℕ → ℝ} (x₀ : TaxSimplexState n m) (t : ℝ) :
    imitationPDMPTrajectory params hε T x₀ t ∈ taxSimplex n m :=
  (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x) T
    (fun i ↦ (imitationPDMPStates params hε T x₀ i, ())) t).1.2

/-- The imitation PDMP trajectory is càdlàg on $\mathbb{R}_{\ge 0}$. -/
theorem isCadlag_imitationPDMPTrajectory {n m : ℕ} (params : TaxEconomy n m)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_tendsto : Tendsto T atTop atTop) (x₀ : TaxSimplexState n m) :
    IsCadlag (fun t : ℝ≥0 ↦ imitationPDMPTrajectory params hε T x₀ (t : ℝ)) := by
  have hc := isCadlag_pdmpTrajectory (flow := fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
    (fun _ x ↦ (continuous_taxSimplexFlow_time params x).continuousOn)
    hT0 hT_mono hT_tendsto (fun i ↦ (imitationPDMPStates params hε T x₀ i, ()))
  exact hc.continuous_comp (continuous_subtype_val.comp continuous_fst)

/-- The imitation PDMP trajectory preserves global population income $\mu(X(t)) = \mu(x_0)$ for
all $t \ge 0$. -/
theorem globalIncome_imitationPDMPTrajectory {n m : ℕ} (params : TaxEconomy n m)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T)
    (hT_tendsto : Tendsto T atTop atTop) (x₀ : TaxSimplexState n m) {t : ℝ} (ht : 0 ≤ t) :
    globalIncome params.r (imitationPDMPTrajectory params hε T x₀ t) =
      globalIncome params.r x₀.1 := by
  have hstates_inc : ∀ i : ℕ,
      globalIncome params.r (imitationPDMPStates params hε T x₀ i).1 =
        globalIncome params.r x₀.1 :=
    pdmpIterateStates_conserved (S := Set.univ) (H := fun x : TaxSimplexState n m ↦
      globalIncome params.r x.1) hT_mono.monotone
      (fun _ _ _ _ ↦ trivial)
      (fun _ _ ↦ trivial)
      (fun x _ s hs ↦ globalIncome_taxSimplexFlow params hs x)
      (fun x _ ↦ globalIncome_imitationMap params.hm params.r ε x.1)
      trivial
  unfold imitationPDMPTrajectory
  rw [pdmpTrajectory_conserved
    (flow := fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
    (S := Set.univ)
    (states := fun i ↦ (imitationPDMPStates params hε T x₀ i, ()))
    (H := fun z : TaxSimplexState n m × Unit ↦ globalIncome params.r z.1.1)
    hT0 hT_mono hT_tendsto
    (fun _ ↦ trivial)
    (fun z _ s hs ↦ globalIncome_taxSimplexFlow params hs z.1)
    (fun i ↦ by unfold imitationPDMPStates; simp only [pdmpIterateStates_zero]; exact hstates_inc i)
    ht]
  unfold imitationPDMPStates
  simp only [pdmpIterateStates_zero]

/-- Post-candidate-event simplex states of the stochastic imitation PDMP constructed via exact
Lewis–Shedler Poisson thinning at dominating rate $\eta$. -/
noncomputable def imitationThinningStates {n m : ℕ} (params : TaxEconomy n m)
    (η ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m)
    (ξ : PDMPThinningSample) : ℕ → TaxSimplexState n m
  | 0 => x₀
  | i + 1 =>
    let xPrev := imitationThinningStates params η ε hε x₀ ξ i
    let xMinus := taxSimplexFlow params ((ξ i).1 : ℝ) xPrev
    if (ξ i).2.1 ≤ lewisShedlerAcceptProb (imitationRate η) η xMinus.1 then
      imitationSimplexMap params.hm ε hε xMinus
    else
      xMinus

private lemma measurable_imitationThinningStates {n m : ℕ} (params : TaxEconomy n m)
    (η ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m) (i : ℕ) :
    Measurable (fun ξ : PDMPThinningSample ↦ imitationThinningStates params η ε hε x₀ ξ i) := by
  induction i with
  | zero => exact measurable_const
  | succ k ih =>
    unfold imitationThinningStates
    have hdt : Measurable (fun ξ : PDMPThinningSample ↦ ((ξ k).1 : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_fst.comp (measurable_pi_apply k))
    have hxMinus : Measurable (fun ξ : PDMPThinningSample ↦
        taxSimplexFlow params ((ξ k).1 : ℝ) (imitationThinningStates params η ε hε x₀ ξ k)) :=
      (measurable_taxSimplexFlow_uncurry params).comp (hdt.prodMk ih)
    have hu : Measurable (fun ξ : PDMPThinningSample ↦ (ξ k).2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply k))
    have hacc : Measurable (fun ξ : PDMPThinningSample ↦
        lewisShedlerAcceptProb (imitationRate η) η
          (taxSimplexFlow params ((ξ k).1 : ℝ)
            (imitationThinningStates params η ε hε x₀ ξ k)).1) := by
      have heq : (fun ξ : PDMPThinningSample ↦ lewisShedlerAcceptProb (imitationRate η) η
          (taxSimplexFlow params ((ξ k).1 : ℝ) (imitationThinningStates params η ε hε x₀ ξ k)).1) =
          fun ξ ↦ imitationRate η (taxSimplexFlow params ((ξ k).1 : ℝ)
            (imitationThinningStates params η ε hε x₀ ξ k)).1 / η := by
        ext ξ; exact lewisShedlerAcceptProb_def _ _ _
      rw [heq]
      exact ((measurable_imitationRate η).comp (measurable_subtype_coe.comp hxMinus)).div_const η
    exact Measurable.ite (measurableSet_le hu hacc)
      ((measurable_imitationSimplexMap params.hm ε hε).comp hxMinus) hxMinus

/-- Stochastic imitation PDMP sample path $X(t, \xi) \in \mathcal{X}$ realized via exact
Lewis–Shedler thinning on `(PDMPThinningSample, pdmpThinningMeasure η)`. -/
noncomputable def imitationPDMPProcess {n m : ℕ} (params : TaxEconomy n m)
    (η ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m)
    (t : ℝ) (ξ : PDMPThinningSample) : TaxSimplexState n m :=
  (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
    (pdmpCandidateTime ξ) (fun i ↦ (imitationThinningStates params η ε hε x₀ ξ i, ())) t).1

/-- Measurability of the time-$t$ state $\xi \mapsto X(t, \xi)$ of `imitationPDMPProcess`. -/
theorem measurable_imitationPDMPProcess {n m : ℕ} (params : TaxEconomy n m)
    (η ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m) (t : ℝ) :
    Measurable (imitationPDMPProcess params η ε hε x₀ t) := by
  have heq : imitationPDMPProcess params η ε hε x₀ t =
      fun ξ ↦ taxSimplexFlow params
        (t - pdmpCandidateTime ξ (pdmpIntervalIndex (pdmpCandidateTime ξ) t))
        (imitationThinningStates params η ε hε x₀ ξ
          (pdmpIntervalIndex (pdmpCandidateTime ξ) t)) := by
    funext ξ
    unfold imitationPDMPProcess
    rw [pdmpTrajectory_def]
  rw [heq]
  have hidx : Measurable (fun ξ : PDMPThinningSample ↦ pdmpIntervalIndex (pdmpCandidateTime ξ) t) :=
    measurable_pdmpIntervalIndex measurable_pdmpCandidateTime t
  have hT_idx : Measurable (fun ξ : PDMPThinningSample ↦
      pdmpCandidateTime ξ (pdmpIntervalIndex (pdmpCandidateTime ξ) t)) :=
    measurable_nat_index_eval measurable_pdmpCandidateTime hidx
  have hS_idx : Measurable (fun ξ : PDMPThinningSample ↦
      imitationThinningStates params η ε hε x₀ ξ (pdmpIntervalIndex (pdmpCandidateTime ξ) t)) :=
    measurable_nat_index_eval (measurable_imitationThinningStates params η ε hε x₀) hidx
  exact (measurable_taxSimplexFlow_uncurry params).comp
    ((measurable_const.sub hT_idx).prodMk hS_idx)

/-- Marginal probability law $\mathrm{Law}(X(t))$ of the stochastic imitation PDMP at time $t$
starting from $x_0 \in \mathcal{X}$. -/
noncomputable def imitationPDMPLaw {n m : ℕ} (params : TaxEconomy n m)
    (η ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m) (t : ℝ) :
    ProbabilityMeasure (TaxSimplexState n m) :=
  let P : ProbabilityMeasure PDMPThinningSample :=
    ⟨pdmpThinningMeasure η, isProbabilityMeasure_pdmpThinningMeasure η⟩
  P.map (imitationPDMPProcess params η ε hε x₀ t)

/-- Almost-sure non-explosion, finite jump count on bounded intervals, càdlàg path regularity,
and global income conservation of the stochastic imitation PDMP. -/
theorem ae_nonExplosion_and_conservation_imitationPDMPProcess {n m : ℕ} (params : TaxEconomy n m)
    (η ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) (x₀ : TaxSimplexState n m) :
    ∀ᵐ ξ ∂pdmpThinningMeasure η,
      StrictMono (pdmpCandidateTime ξ) ∧
      Tendsto (pdmpCandidateTime ξ) atTop atTop ∧
      (∀ t : ℝ, {i : ℕ | pdmpCandidateTime ξ (i + 1) ≤ t}.Finite) ∧
      IsCadlag (fun t : ℝ≥0 ↦ imitationPDMPProcess params η ε hε x₀ (t : ℝ) ξ) ∧
      ∀ t : ℝ, 0 ≤ t →
        globalIncome params.r (imitationPDMPProcess params η ε hε x₀ t ξ).1 =
          globalIncome params.r x₀.1 := by
  filter_upwards [ae_strictMono_and_tendsto_pdmpCandidateTime η] with ξ ⟨hmono, htend⟩
  have hstates_inc : ∀ i : ℕ,
      globalIncome params.r (imitationThinningStates params η ε hε x₀ ξ i).1 =
        globalIncome params.r x₀.1 := by
    intro i
    induction i with
    | zero => rfl
    | succ k ih =>
      unfold imitationThinningStates
      dsimp only
      split_ifs
      · change globalIncome params.r
          (imitationMap params.hm ε (taxSimplexFlow params ((ξ k).1 : ℝ)
            (imitationThinningStates params η ε hε x₀ ξ k)).1) = _
        rw [globalIncome_imitationMap, globalIncome_taxSimplexFlow params (NNReal.coe_nonneg _), ih]
      · rw [globalIncome_taxSimplexFlow params (NNReal.coe_nonneg _), ih]
  refine ⟨hmono, htend, finite_jumpTimes_le_of_tendsto htend, ?_, fun t ht ↦ ?_⟩
  · have hc := isCadlag_pdmpTrajectory (flow := fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
      (fun _ x ↦ (continuous_taxSimplexFlow_time params x).continuousOn)
      (pdmpCandidateTime_zero ξ) hmono htend
      (fun i ↦ (imitationThinningStates params η ε hε x₀ ξ i, ()))
    exact hc.continuous_comp continuous_fst
  · exact pdmpTrajectory_conserved (S := Set.univ)
      (H := fun z : TaxSimplexState n m × Unit ↦ globalIncome params.r z.1.1)
      (pdmpCandidateTime_zero ξ) hmono htend
      (fun _ ↦ trivial)
      (fun z _ s hs ↦ globalIncome_taxSimplexFlow params hs z.1)
      hstates_inc ht

/-- Empirical long-time stationarity predicate for `imitationPDMPLaw` under positive imitation
frequency $\eta > 0$: for every initial state $x_0 \in \mathcal{X}$, the marginal law converges
weakly to a Dirac measure $\delta_{x^*}$ with vanishing compliant population ($x^{*,1}_j = 0$ for
all $j$) and preserved income $\mu(x^*) = \mu(x_0)$; moreover, initial states $x_0, y_0 \in
\mathcal{X}$ sharing evasion-sector ratios across income classes and initial average income
converge to the same equilibrium $x^*$. -/
def EmpiricalImitationStationarity {n m : ℕ} (params : TaxEconomy n m)
    (η ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) : Prop :=
  0 < η →
    (∀ x₀ : TaxSimplexState n m, ∃ x_star : TaxSimplexState n m,
      (∀ j : Fin n, x_star.1 (j, ⟨0, by have := params.hm; omega⟩) = 0) ∧
      globalIncome params.r x_star.1 = globalIncome params.r x₀.1 ∧
      Tendsto (imitationPDMPLaw params η ε hε x₀) atTop
        (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩)) ∧
    (∀ x₀ y₀ : TaxSimplexState n m, SameSectorRatioAndIncome params.r x₀.1 y₀.1 →
      ∃ x_star : TaxSimplexState n m,
        (∀ j : Fin n, x_star.1 (j, ⟨0, by have := params.hm; omega⟩) = 0) ∧
        Tendsto (imitationPDMPLaw params η ε hε x₀) atTop
          (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩) ∧
        Tendsto (imitationPDMPLaw params η ε hε y₀) atTop
          (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩))

@[simp, grind =]
theorem empiricalImitationStationarity_iff {n m : ℕ} (params : TaxEconomy n m)
    (η ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    EmpiricalImitationStationarity params η ε hε ↔
      0 < η →
        (∀ x₀ : TaxSimplexState n m, ∃ x_star : TaxSimplexState n m,
          (∀ j : Fin n, x_star.1 (j, ⟨0, by have := params.hm; omega⟩) = 0) ∧
          globalIncome params.r x_star.1 = globalIncome params.r x₀.1 ∧
          Tendsto (imitationPDMPLaw params η ε hε x₀) atTop
            (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩)) ∧
        (∀ x₀ y₀ : TaxSimplexState n m, SameSectorRatioAndIncome params.r x₀.1 y₀.1 →
          ∃ x_star : TaxSimplexState n m,
            (∀ j : Fin n, x_star.1 (j, ⟨0, by have := params.hm; omega⟩) = 0) ∧
            Tendsto (imitationPDMPLaw params η ε hε x₀) atTop
              (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩) ∧
            Tendsto (imitationPDMPLaw params η ε hε y₀) atTop
              (𝓝 ⟨Measure.dirac x_star, Measure.dirac.isProbabilityMeasure⟩)) :=
  Iff.rfl

end Papers.arxiv_2605_23919

end
