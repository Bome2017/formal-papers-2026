module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyu Zhou, Patrick Vossler, Venkatesh
   Sivaraman, Yifan Mai, Jean Feng, "Adaptive auditing of AI systems with anytime-valid
   guarantees", arXiv:2605.07002 (v2), https://arxiv.org/abs/2605.07002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2605_07002.EProcesses
public import Papers.arxiv_2605_07002.Hypotheses

import Mathlib.Probability.Distributions.Bernoulli

/-!
# Impossible Early Rejection of the Auditor's Null and Dual FWER Control

This module formalizes:

1. **Impossibility of testing the auditor's null prior to budget time $m$ (Theorem 2)**:
   any causal anytime-valid testing procedure whose Type I error under
   $H_0^{\mathrm{aud}, m'}$ is at most $\alpha$ for all $m' \in [m]$ has power at most
   $\alpha$ at all times $t < m'$.
2. **Dual safe anytime-valid testing procedure (Algorithm 1) and FWER control (Theorem 3)**:
   simultaneous monitoring of a model-null e-process $E_t^{\mathrm{mod}}$ (for $t \geq 1$) and
   an auditor-null e-process $E_t^{\mathrm{aud}}$ (for $t \geq m$) stops at an adapted stopping
   time and controls the family-wise error rate at level $\alpha$ without Bonferroni correction.
3. **Intended-domain non-vacuity witness**: an explicit non-degenerate audit scenario verifying
   joint satisfiability of the hypotheses of Theorems 1–3.

## Main declarations

- `Papers.arxiv_2605_07002.IsCausalTestExpectation`: causality of a sequential test's
  rejection probability functional with respect to the subgroup trajectory prefix.
- `Papers.arxiv_2605_07002.auditor_early_power_le_alpha`,
  `Papers.arxiv_2605_07002.auditor_early_power_le_alpha_finite`: upper bound $\leq \alpha$ on
  pre-budget power (Theorem 2).
- `Papers.arxiv_2605_07002.DualOutcome`,
  `Papers.arxiv_2605_07002.dualStoppingTime`,
  `Papers.arxiv_2605_07002.isStoppingTime_dualStoppingTime`,
  `Papers.arxiv_2605_07002.dualDecision`: the dual stopping rule and decision outcomes
  (Algorithm 1).
- `Papers.arxiv_2605_07002.dualFalseRejectionEvent`,
  `Papers.arxiv_2605_07002.dualTesting_fwer_le`,
  `Papers.arxiv_2605_07002.dualTesting_fwer_real_le`: anytime-valid FWER control at level
  $\alpha$ (Theorem 3).
- `Papers.arxiv_2605_07002.exists_nontrivial_dual_audit_witness`: joint intended-domain
  inhabitation theorem.

## Source correspondence

From `neurips_2026.tex` and `appendix.tex` (`arXiv:2605.07002v2`):

- Theorem 2 (Section 3 of `neurips_2026.tex`, proof in Appendix A of `appendix.tex`):
  `IsCausalTestExpectation`, `auditor_early_power_le_alpha`,
  `auditor_early_power_le_alpha_finite`.
- Algorithm 1 (Appendix B of `appendix.tex`): `DualOutcome`,
  `dualStoppingTime`, `isStoppingTime_dualStoppingTime`, `dualDecision`.
- Theorem 3 (Section 3 of `neurips_2026.tex`, proof in Appendix A of `appendix.tex`):
  `dualFalseRejectionEvent`, `dualTesting_fwer_le`, `dualTesting_fwer_real_le`.
-/

@[expose] public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_07002

/-! ### Impossibility of early testing of the auditor's null (Theorem 2) -/

section CausalDef

variable {𝒳 : Type*}

/-- A sequential test expectation functional `phiExp : (ℕ → Set 𝒳) → ℕ → ℝ` (representing
$\mathbb{E}_{S}[\phi(t)]$) is *causal* if at every time $t$ it depends only on the trajectory
prefix $(S_0, S_1, \dots, S_t)$. -/
def IsCausalTestExpectation (phiExp : (ℕ → Set 𝒳) → ℕ → ℝ) : Prop :=
  ∀ (S₁ S₂ : ℕ → Set 𝒳) (t : ℕ), (∀ k ≤ t, S₁ k = S₂ k) → phiExp S₁ t = phiExp S₂ t

/-- Definitional expansion of `IsCausalTestExpectation`. -/
lemma isCausalTestExpectation_def (phiExp : (ℕ → Set 𝒳) → ℕ → ℝ) :
    IsCausalTestExpectation phiExp =
      ∀ (S₁ S₂ : ℕ → Set 𝒳) (t : ℕ), (∀ k ≤ t, S₁ k = S₂ k) → phiExp S₁ t = phiExp S₂ t :=
  rfl

end CausalDef

section EarlyStoppingImpossibility

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- **Impossibility of testing the auditor's null prior to time $m$ (`\label{thm:auditor_start}`,
singleton/simplified null form)**: suppose there exists at least one failure-mode subgroup
$S_{\mathrm{fail}} \in \mathcal{S}_\epsilon$ with $V(S_{\mathrm{fail}}) < q$ (so the null
hypotheses $H_0^{\mathrm{aud}, m'}$ are realizable), and $\phi(t)$ is a causal sequential
testing procedure whose Type I error is controlled at level $\alpha$ under $H_0^{\mathrm{aud}, m'}$
for every $m' \in [m]$ and $t < m'$. Then for every $m' \in [m]$, every
$\mathcal{S}_\epsilon$-valued trajectory $S^{(1)}$ satisfying $H_1^{\mathrm{aud}, m'}$, and
every $t < m'$,
$$\mathbb{E}_{S^{(1)}}[\phi(t)] \leq \alpha.$$ -/
theorem auditor_early_power_le_alpha {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q α : ℝ} {m : ℕ}
    {phiExp : (ℕ → Set 𝒳) → ℕ → ℝ}
    (hcausal : IsCausalTestExpectation phiExp)
    (hrealizable : ModelAlt μ v ε q)
    (htype1 : ∀ m' ∈ Finset.Icc 1 m, ∀ S : ℕ → Set 𝒳,
      (∀ k ≥ 1, S k ∈ subgroupFamily μ ε) →
      AuditorNullSimple μ v q S m' → ∀ t < m', phiExp S t ≤ α) :
    ∀ m' ∈ Finset.Icc 1 m, ∀ S₁ : ℕ → Set 𝒳,
      (∀ k ≥ 1, S₁ k ∈ subgroupFamily μ ε) →
      AuditorAltSimple μ v q S₁ m' → ∀ t < m', phiExp S₁ t ≤ α := by
  classical
  obtain ⟨S_fail, hS_fail_mem, hS_fail_lt⟩ := hrealizable
  intro m' hm' S₁ hS₁_mem _ t ht
  let S₀ : ℕ → Set 𝒳 := fun k ↦ if k < m' then S₁ k else S_fail
  have hS₀_mem : ∀ k ≥ 1, S₀ k ∈ subgroupFamily μ ε := by
    intro k hk
    dsimp only [S₀]
    split_ifs
    · exact hS₁_mem k hk
    · exact hS_fail_mem
  have hS₀_null : AuditorNullSimple μ v q S₀ m' := by
    intro k hk
    have hnot : ¬ k < m' := Nat.not_lt.mpr hk
    simp only [S₀, hnot, ↓reduceIte]
    exact hS_fail_lt
  have hprefix : ∀ k ≤ t, S₁ k = S₀ k := by
    intro k hk
    have hlt : k < m' := Nat.lt_of_le_of_lt hk ht
    simp only [S₀, hlt, ↓reduceIte]
  rw [hcausal S₁ S₀ t hprefix]
  exact htype1 m' hm' S₀ hS₀_mem hS₀_null t ht

/-- **Impossibility of testing the auditor's null prior to time $m$ (`\label{thm:auditor_start}`,
budget-$m'$ null $H_0^{\mathrm{aud}, [m']}$ form)**: the same pre-budget power bound $\leq \alpha$
holds when Type I error is controlled under $H_0^{\mathrm{aud}, [m']}$. -/
theorem auditor_early_power_le_alpha_finite {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q α : ℝ} {m : ℕ}
    {phiExp : (ℕ → Set 𝒳) → ℕ → ℝ}
    (hcausal : IsCausalTestExpectation phiExp)
    (hrealizable : ModelAlt μ v ε q)
    (htype1 : ∀ m' ∈ Finset.Icc 1 m, ∀ S : ℕ → Set 𝒳,
      (∀ k ≥ 1, S k ∈ subgroupFamily μ ε) →
      AuditorNullFinite μ v q S m' → ∀ t < m', phiExp S t ≤ α) :
    ∀ m' ∈ Finset.Icc 1 m, ∀ S₁ : ℕ → Set 𝒳,
      (∀ k ≥ 1, S₁ k ∈ subgroupFamily μ ε) →
      AuditorAltFinite μ v q S₁ m' → ∀ t < m', phiExp S₁ t ≤ α := by
  intro m' hm' S₁ hS₁_mem halt₁ t ht
  have halt_simple : AuditorAltSimple μ v q S₁ m' := by
    rw [auditorAltSimple_iff_not_auditorNullSimple]
    intro hnull_simple
    exact (auditorAltFinite_iff_not_auditorNullFinite.mp halt₁)
      (hnull_simple.to_finite (Finset.mem_Icc.mp hm').1)
  exact auditor_early_power_le_alpha hcausal hrealizable
    (fun k hk S hS hnull s hs ↦
      htype1 k hk S hS (hnull.to_finite (Finset.mem_Icc.mp hk).1) s hs)
    m' hm' S₁ hS₁_mem halt_simple t ht

end EarlyStoppingImpossibility

/-! ### Dual testing procedure (Algorithm 1) and FWER control (Theorem 3) -/

section DualTesting

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Possible terminal decisions of the dual testing procedure (`Algorithm 1`). -/
inductive DualOutcome : Type
  | rejectModel : DualOutcome
  | rejectAuditor : DualOutcome
  | inconclusive : DualOutcome
  deriving DecidableEq, Repr

/-- Stepwise rejection predicate at time `t` for the dual testing procedure at level `α` with
auditor start budget `m`: either $t \geq 1$ and $E_t^{\mathrm{mod}}(\omega) \geq 1 / \alpha$, or
$t \geq m$ and $E_t^{\mathrm{aud}}(\omega) \geq 1 / \alpha$. -/
def dualRejectsAt (EMod EAud : ℕ → Ω → ℝ) (m : ℕ) (α : ℝ) (t : ℕ) (ω : Ω) : Prop :=
  (1 ≤ t ∧ 1 / α ≤ EMod t ω) ∨ (m ≤ t ∧ 1 / α ≤ EAud t ω)

/-- Definitional expansion of `dualRejectsAt`. -/
lemma dualRejectsAt_def (EMod EAud : ℕ → Ω → ℝ) (m : ℕ) (α : ℝ) (t : ℕ) (ω : Ω) :
    dualRejectsAt EMod EAud m α t ω =
      ((1 ≤ t ∧ 1 / α ≤ EMod t ω) ∨ (m ≤ t ∧ 1 / α ≤ EAud t ω)) :=
  rfl

/-- Dual stopping time $\tau_{\mathrm{dual}}(\omega) = \inf \{t \in \mathbb{N} :
\mathrm{dualRejectsAt}\ E^{\mathrm{mod}}\ E^{\mathrm{aud}}\ m\ \alpha\ t\ \omega\}$ in
`WithTop ℕ` (`Algorithm 1`). -/
noncomputable def dualStoppingTime (EMod EAud : ℕ → Ω → ℝ) (m : ℕ) (α : ℝ) (ω : Ω) :
    WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | dualRejectsAt EMod EAud m α t ω})

/-- Definitional expansion of `dualStoppingTime`. -/
lemma dualStoppingTime_def (EMod EAud : ℕ → Ω → ℝ) (m : ℕ) (α : ℝ) (ω : Ω) :
    dualStoppingTime EMod EAud m α ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | dualRejectsAt EMod EAud m α t ω}) :=
  rfl

/-- `dualStoppingTime` agrees with `hittingAfter` for the pair process `(EMod t, EAud t)` at
index `0`. -/
theorem dualStoppingTime_eq_hittingAfter (EMod EAud : ℕ → Ω → ℝ) (m : ℕ) (α : ℝ) :
    dualStoppingTime EMod EAud m α =
      hittingAfter (fun t ω ↦ (t, EMod t ω, EAud t ω))
        {p : ℕ × ℝ × ℝ | (1 ≤ p.1 ∧ 1 / α ≤ p.2.1) ∨ (m ≤ p.1 ∧ 1 / α ≤ p.2.2)} 0 := by
  ext ω
  simp only [dualStoppingTime_def, hittingAfter_def, dualRejectsAt_def]
  split_ifs with hex
  · obtain ⟨j, _, hj⟩ := hex
    have hj' : j ∈ {t : ℕ | (1 ≤ t ∧ 1 / α ≤ EMod t ω) ∨ (m ≤ t ∧ 1 / α ≤ EAud t ω)} := hj
    have heq_set :
        {i : ℕ | 0 ≤ i ∧ (1 ≤ i ∧ 1 / α ≤ EMod i ω ∨ m ≤ i ∧ 1 / α ≤ EAud i ω)} =
          {t : ℕ | (1 ≤ t ∧ 1 / α ≤ EMod t ω) ∨ (m ≤ t ∧ 1 / α ≤ EAud t ω)} := by
      ext i; simp
    exact heq_set ▸ (WithTop.coe_sInf' ⟨j, hj'⟩ (OrderBot.bddBelow _)).symm
  · have hemp :
        {t : ℕ | (1 ≤ t ∧ 1 / α ≤ EMod t ω) ∨ (m ≤ t ∧ 1 / α ≤ EAud t ω)} = ∅ := by
      ext i
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hi ↦ hex ⟨i, Nat.zero_le i, hi⟩
    rw [hemp, Set.image_empty, sInf_empty]

/-- `dualStoppingTime` is an `ℱ`-stopping time whenever `EMod` and `EAud` are strongly
`ℱ`-adapted (`Algorithm 1`). -/
theorem isStoppingTime_dualStoppingTime {ℱ : Filtration ℕ mΩ} {EMod EAud : ℕ → Ω → ℝ}
    (hMod : StronglyAdapted ℱ EMod) (hAud : StronglyAdapted ℱ EAud) (m : ℕ) (α : ℝ) :
    IsStoppingTime ℱ (dualStoppingTime EMod EAud m α) := by
  rw [dualStoppingTime_eq_hittingAfter]
  have hadp : Adapted ℱ (fun t ω ↦ (t, EMod t ω, EAud t ω)) := fun t ↦
    measurable_const.prodMk (((hMod t).measurable).prodMk ((hAud t).measurable))
  have hset : MeasurableSet
      {p : ℕ × ℝ × ℝ | (1 ≤ p.1 ∧ 1 / α ≤ p.2.1) ∨ (m ≤ p.1 ∧ 1 / α ≤ p.2.2)} := by
    have h1 : MeasurableSet {p : ℕ × ℝ × ℝ | 1 ≤ p.1} :=
      (measurableSet_Ici (a := 1)).preimage measurable_fst
    have h2 : MeasurableSet {p : ℕ × ℝ × ℝ | 1 / α ≤ p.2.1} :=
      (measurableSet_Ici (a := 1 / α)).preimage (measurable_fst.comp measurable_snd)
    have h3 : MeasurableSet {p : ℕ × ℝ × ℝ | m ≤ p.1} :=
      (measurableSet_Ici (a := m)).preimage measurable_fst
    have h4 : MeasurableSet {p : ℕ × ℝ × ℝ | 1 / α ≤ p.2.2} :=
      (measurableSet_Ici (a := 1 / α)).preimage (measurable_snd.comp measurable_snd)
    exact (h1.inter h2).union (h3.inter h4)
  exact hadp.isStoppingTime_hittingAfter hset

/-- Terminal decision of the dual testing procedure (`Algorithm 1`): if `dualStoppingTime` is
finite (`τ = t`), reject $H_0^{\mathrm{mod}}$ if $1 / \alpha \leq E_t^{\mathrm{mod}}(\omega)$,
otherwise reject $H_0^{\mathrm{aud}, m}$; if `τ = ⊤`, return `inconclusive`. -/
noncomputable def dualDecision (EMod EAud : ℕ → Ω → ℝ) (m : ℕ) (α : ℝ) (ω : Ω) :
    DualOutcome := by
  classical
  exact if htop : dualStoppingTime EMod EAud m α ω = ⊤ then
    .inconclusive
  else if 1 / α ≤ EMod ((dualStoppingTime EMod EAud m α ω).untop htop) ω then
    .rejectModel
  else
    .rejectAuditor

/-- Helper: when `dualStoppingTime` is finite (`≠ ⊤`), its unboxed value `t` belongs to the
rejection set `{k | dualRejectsAt EMod EAud m α k ω}`. -/
lemma untop_dualStoppingTime_mem {EMod EAud : ℕ → Ω → ℝ} {m : ℕ} {α : ℝ} {ω : Ω}
    (htop : dualStoppingTime EMod EAud m α ω ≠ ⊤) :
    (dualStoppingTime EMod EAud m α ω).untop htop ∈
      {k : ℕ | dualRejectsAt EMod EAud m α k ω} := by
  set t := (dualStoppingTime EMod EAud m α ω).untop htop
  have ht_eq : (t : WithTop ℕ) = dualStoppingTime EMod EAud m α ω := WithTop.coe_untop _ htop
  have hne : {k : ℕ | dualRejectsAt EMod EAud m α k ω}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply htop
    rw [dualStoppingTime_def, hemp, Set.image_empty, sInf_empty]
  have hinf :
      ((sInf {k : ℕ | dualRejectsAt EMod EAud m α k ω} : ℕ) : WithTop ℕ) = (t : WithTop ℕ) := by
    rw [ht_eq, dualStoppingTime_def]
    exact WithTop.coe_sInf' hne (OrderBot.bddBelow _)
  have hts : sInf {k : ℕ | dualRejectsAt EMod EAud m α k ω} = t := WithTop.coe_inj.mp hinf
  exact hts ▸ Nat.sInf_mem hne

/-- If `dualDecision` rejects $H_0^{\mathrm{mod}}$ with `1 ≤ m`, there exists $t \geq 1$ with
$1 / \alpha \leq E_t^{\mathrm{mod}}(\omega)$. -/
theorem dualDecision_eq_rejectModel_imp {EMod EAud : ℕ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    {α : ℝ} {ω : Ω} (hdec : dualDecision EMod EAud m α ω = .rejectModel) :
    ∃ t ≥ 1, 1 / α ≤ EMod t ω := by
  classical
  simp only [dualDecision] at hdec
  split_ifs at hdec with htop hmod
  have hmem := untop_dualStoppingTime_mem htop
  set t := (dualStoppingTime EMod EAud m α ω).untop htop
  rcases hmem with ⟨ht1, _⟩ | ⟨hmt, _⟩
  · exact ⟨t, ht1, hmod⟩
  · exact ⟨t, hm.trans hmt, hmod⟩

/-- If `dualDecision` rejects $H_0^{\mathrm{aud}, m}$, there exists $t \geq m$ with
$1 / \alpha \leq E_t^{\mathrm{aud}}(\omega)$. -/
theorem dualDecision_eq_rejectAuditor_imp {EMod EAud : ℕ → Ω → ℝ} {m : ℕ}
    {α : ℝ} {ω : Ω} (hdec : dualDecision EMod EAud m α ω = .rejectAuditor) :
    ∃ t ≥ m, 1 / α ≤ EAud t ω := by
  classical
  simp only [dualDecision] at hdec
  split_ifs at hdec with htop hmod
  have hmem := untop_dualStoppingTime_mem htop
  set t := (dualStoppingTime EMod EAud m α ω).untop htop
  rcases hmem with ⟨_, hmod'⟩ | ⟨hmt, haud⟩
  · exact absurd hmod' hmod
  · exact ⟨t, hmt, haud⟩

/-- Event that the dual testing procedure commits a family-wise Type I error by rejecting at least
one true null hypothesis among $\{H_0^{\mathrm{mod}}, H_0^{\mathrm{aud}, m}\}$. -/
def dualFalseRejectionEvent (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ)
    (S : ℕ → Ω → Set 𝒳) (EMod EAud : ℕ → Ω → ℝ) (m : ℕ) (α : ℝ) : Set Ω :=
  {ω | (ModelNull μ v ε q ∧ dualDecision EMod EAud m α ω = .rejectModel) ∨
       (AuditorNullSimple μ v q (fun t ↦ S t ω) m ∧
         dualDecision EMod EAud m α ω = .rejectAuditor)}

/-- Definitional expansion of `dualFalseRejectionEvent`. -/
lemma dualFalseRejectionEvent_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ)
    (S : ℕ → Ω → Set 𝒳) (EMod EAud : ℕ → Ω → ℝ) (m : ℕ) (α : ℝ) :
    dualFalseRejectionEvent μ v ε q S EMod EAud m α =
      {ω | (ModelNull μ v ε q ∧ dualDecision EMod EAud m α ω = .rejectModel) ∨
           (AuditorNullSimple μ v q (fun t ↦ S t ω) m ∧
             dualDecision EMod EAud m α ω = .rejectAuditor)} :=
  rfl

/-- **Anytime-valid FWER control for dual testing (`\label{thm:fwer}`, `ℝ≥0∞` form)**:
for any auditing strategy selecting subgroups $S_t^\pi(\omega) \in \mathcal{S}_\epsilon$
($t \geq 1$), any budget $m \geq 1$, any level $\alpha > 0$, any model e-process
$E^{\mathrm{mod}}$ under $H_0^{\mathrm{mod}}$, and any auditor e-process $E^{\mathrm{aud}}$ under
$H_0^{\mathrm{aud}, m}$, the family-wise error rate without Bonferroni correction is at most
$\alpha$:
$$P\big(\text{procedure rejects any true null in }
\{H_0^{\mathrm{mod}}, H_0^{\mathrm{aud}, m}\}\big) \leq \alpha.$$ -/
theorem dualTesting_fwer_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q α : ℝ} {m : ℕ} (hm : 1 ≤ m) (hα : 0 < α)
    {S : ℕ → Ω → Set 𝒳} (hS : ∀ ω, ∀ t ≥ 1, S t ω ∈ subgroupFamily μ ε)
    {EMod EAud : ℕ → Ω → ℝ}
    (hEMod : ModelNull μ v ε q → IsEProcess EMod ℱ P)
    (hEAud : (∃ ω, AuditorNullSimple μ v q (fun t ↦ S t ω) m) → IsEProcess EAud ℱ P) :
    P (dualFalseRejectionEvent μ v ε q S EMod EAud m α) ≤ ENNReal.ofReal α := by
  by_cases hmod : ModelNull μ v ε q
  · have hsub : dualFalseRejectionEvent μ v ε q S EMod EAud m α ⊆
        {ω | ∃ t : ℕ, 1 / α ≤ EMod t ω} := by
      intro ω hω
      rcases hω with ⟨_, hdec⟩ | ⟨haud, _⟩
      · obtain ⟨t, _, ht⟩ := dualDecision_eq_rejectModel_imp hm hdec
        exact ⟨t, ht⟩
      · exact absurd ⟨hmod, haud⟩ (not_modelNull_and_auditorNullSimple hm (hS ω))
    exact (measure_mono hsub).trans ((hEMod hmod).measure_exists_one_div_le hα)
  · by_cases hex_aud : ∃ ω, AuditorNullSimple μ v q (fun t ↦ S t ω) m
    · have hsub : dualFalseRejectionEvent μ v ε q S EMod EAud m α ⊆
          {ω | ∃ t : ℕ, 1 / α ≤ EAud t ω} := by
        intro ω hω
        rcases hω with ⟨hmod', _⟩ | ⟨_, hdec⟩
        · exact absurd hmod' hmod
        · obtain ⟨t, _, ht⟩ := dualDecision_eq_rejectAuditor_imp hdec
          exact ⟨t, ht⟩
      exact (measure_mono hsub).trans ((hEAud hex_aud).measure_exists_one_div_le hα)
    · have hemp : dualFalseRejectionEvent μ v ε q S EMod EAud m α = ∅ := by
        ext ω
        simp only [dualFalseRejectionEvent_def, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro (⟨hmod', _⟩ | ⟨haud, _⟩)
        · exact hmod hmod'
        · exact hex_aud ⟨ω, haud⟩
      rw [hemp, measure_empty]
      exact bot_le

/-- **Anytime-valid FWER control for dual testing (`\label{thm:fwer}`, real-measure form)**:
`P.real (dualFalseRejectionEvent μ v ε q S EMod EAud m α) ≤ α`. -/
theorem dualTesting_fwer_real_le {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q α : ℝ} {m : ℕ} (hm : 1 ≤ m) (hα : 0 < α)
    {S : ℕ → Ω → Set 𝒳} (hS : ∀ ω, ∀ t ≥ 1, S t ω ∈ subgroupFamily μ ε)
    {EMod EAud : ℕ → Ω → ℝ}
    (hEMod : ModelNull μ v ε q → IsEProcess EMod ℱ P)
    (hEAud : (∃ ω, AuditorNullSimple μ v q (fun t ↦ S t ω) m) → IsEProcess EAud ℱ P) :
    P.real (dualFalseRejectionEvent μ v ε q S EMod EAud m α) ≤ α := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hα.le (dualTesting_fwer_le hm hα hS hEMod hEAud)

end DualTesting

/-! ### Concrete intended-domain non-vacuity witness -/

section NonVacuityWitness

/-- **Joint intended-domain non-vacuity witness**: constructs a non-degenerate input space
$\mathcal{X} = \mathrm{Bool}$ with non-uniform subgroup measure $\mu$, subgroup accuracy $v$,
prevalence $\epsilon = 1/4$, threshold $q = 1/2$, budget $m = 2$, level $\alpha = 1/10$, an
asymptotically consistent auditing strategy, and a filtered probability space $(\Omega, P)$ on
which `ModelNull`, asymptotic consistency duality (`duality_model_auditor`), `modelLRProcess`,
`modelSRLRProcess`, `isStoppingTime_dualStoppingTime`, and `dualTesting_fwer_real_le` all hold
jointly and non-vacuously. -/
theorem exists_nontrivial_dual_audit_witness :
    ∃ (𝒳 : Type) (m𝒳 : MeasurableSpace 𝒳) (μ : @Measure 𝒳 m𝒳) (v : 𝒳 → ℝ)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (Y : ℕ → Ω → ℝ) (S : ℕ → Set 𝒳) (w : ℕ → ℝ),
      Nontrivial 𝒳 ∧ Nontrivial Ω ∧
        (∀ t ≥ 1, S t ∈ subgroupFamily μ (1 / 4)) ∧
        ModelNull μ v (1 / 4) (1 / 2) ∧
        ¬ AuditorNullSimple μ v (1 / 2) S 2 ∧
        IsAsymptoticallyConsistent μ v (1 / 4) (1 / 2) S ∧
        IsEProcess (modelLRProcess Y (1 / 2) (1 / 4)) ℱ P ∧
        IsEProcess (modelSRLRProcess Y (1 / 2) (1 / 4) w) ℱ P ∧
        IsStoppingTime ℱ
          (dualStoppingTime (modelLRProcess Y (1 / 2) (1 / 4))
            (auditorLRProcess Y (1 / 2) (1 / 4) 2) 2 (1 / 10)) ∧
        P.real (dualFalseRejectionEvent μ v (1 / 4) (1 / 2)
          (fun t _ ↦ S t) (modelLRProcess Y (1 / 2) (1 / 4))
          (auditorLRProcess Y (1 / 2) (1 / 4) 2) 2 (1 / 10)) ≤ 1 / 10 := by
  let p : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let v : Bool → ℝ := fun b ↦ if b then 4 / 5 else 3 / 4
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t ↦ match t with | 0 => ⊥ | _ + 1 => ⊤
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ _ =>
          cases j with
          | zero => omega
          | succ _ => exact le_rfl
      le' := fun t ↦ by
        cases t with
        | zero => exact bot_le
        | succ _ => exact le_rfl }
  let Y : ℕ → Bool → ℝ
    | 0, _ => 0
    | 1, b => if b then 1 else 0
    | _ + 2, _ => 1
  let S : ℕ → Set Bool := fun _ ↦ {false}
  let w : ℕ → ℝ := fun j ↦ (2 : ℝ)⁻¹ ^ j
  have hμ_false : μ {false} = ENNReal.ofReal (1 / 4) := by
    have h1 : (μ {false}).toReal = 1 / 4 := by
      simp [μ, bernoulliMeasure, p]
      norm_num
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {false}), h1]
  have hμ_true : μ {true} = ENNReal.ofReal (3 / 4) := by
    have h1 : (μ {true}).toReal = 3 / 4 := by
      simp [μ, bernoulliMeasure, p]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {true}), h1]
  have hS_mem : ∀ t ≥ 1, S t ∈ subgroupFamily μ (1 / 4) := by
    intro t _
    refine ⟨MeasurableSet.of_discrete, ?_⟩
    change ENNReal.ofReal (1 / 4) ≤ μ {false}
    rw [hμ_false]
  have hacc_false : subgroupAccuracy μ v {false} = 3 / 4 := by
    rw [subgroupAccuracy_def, integral_singleton, measureReal_def, hμ_false,
      ENNReal.toReal_ofReal (by norm_num)]
    simp only [v, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    norm_num
  have hacc_true : subgroupAccuracy μ v {true} = 4 / 5 := by
    rw [subgroupAccuracy_def, integral_singleton, measureReal_def, hμ_true,
      ENNReal.toReal_ofReal (by norm_num)]
    simp only [v, ↓reduceIte, smul_eq_mul]
    norm_num
  have hacc_univ : subgroupAccuracy μ v Set.univ = 63 / 80 := by
    rw [subgroupAccuracy_univ]
    simp only [μ, integral_bernoulliMeasure, v, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, p]
    norm_num
  have hmod : ModelNull μ v (1 / 4) (1 / 2) := by
    intro U hU
    by_cases ht : true ∈ U
    · by_cases hf : false ∈ U
      · have hU_eq : U = Set.univ := by
          ext b; cases b <;> simp [ht, hf]
        rw [hU_eq, hacc_univ]
        norm_num
      · have hU_eq : U = {true} := by
          ext b; cases b <;> simp [ht, hf]
        rw [hU_eq, hacc_true]
        norm_num
    · by_cases hf : false ∈ U
      · have hU_eq : U = {false} := by
          ext b; cases b <;> simp [ht, hf]
        rw [hU_eq, hacc_false]
        norm_num
      · have hU_eq : U = ∅ := by
          ext b; cases b <;> simp [ht, hf]
        have hpos : 0 < μ U := measure_pos_of_mem_subgroupFamily (by norm_num) hU
        rw [hU_eq, measure_empty] at hpos
        exact absurd hpos (lt_irrefl 0)
  have haud_not : ¬ AuditorNullSimple μ v (1 / 2) S 2 := by
    intro haud
    have hlt := haud 2 le_rfl
    change subgroupAccuracy μ v {false} < 1 / 2 at hlt
    linarith [hacc_false]
  have hcons : IsAsymptoticallyConsistent μ v (1 / 4) (1 / 2) S :=
    fun halt ↦ absurd halt (modelNull_iff_not_modelAlt.mp hmod)
  have hY_sm : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (Y k) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact Measurable.stronglyMeasurable (by intro s _; trivial)
  have hY_bin : ∀ k ≥ 1, ∀ᵐ ω ∂μ, Y k ω = 0 ∨ Y k ω = 1 := by
    refine fun k _ ↦ Eventually.of_forall fun b ↦ ?_
    rcases k with _ | _ | k <;> cases b <;> simp [Y]
  have hnull : ∀ k ≥ 1, ∀ᵐ ω ∂μ, (1 / 2 : ℝ) ≤ μ[Y k | ℱ (k - 1)] ω := by
    intro k hk
    rcases k with _ | _ | k
    · omega
    · have hF0 : ℱ 0 = ⊥ := rfl
      simp only [Nat.add_sub_cancel, hF0, condExp_bot]
      refine Eventually.of_forall fun _ ↦ ?_
      simp only [Y, μ, integral_bernoulliMeasure, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, p]
      norm_num
    · have hY_const : Y (k + 2) = fun _ : Bool ↦ (1 : ℝ) := rfl
      have hsm1 : StronglyMeasurable[ℱ (k + 1)] (fun _ : Bool ↦ (1 : ℝ)) :=
        stronglyMeasurable_const
      have hint1 : Integrable (fun _ : Bool ↦ (1 : ℝ)) μ := integrable_const 1
      have hce : μ[Y (k + 2) | ℱ (k + 1)] = fun _ : Bool ↦ (1 : ℝ) := by
        rw [hY_const]
        exact condExp_of_stronglyMeasurable (ℱ.le (k + 1)) hsm1 hint1
      simp only [Nat.add_sub_cancel, hce]
      refine Eventually.of_forall fun _ ↦ by norm_num
  have hEMod : IsEProcess (modelLRProcess Y (1 / 2) (1 / 4)) ℱ μ :=
    isEProcess_modelLRProcess (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hY_sm hY_bin hnull
  have hw_nn : ∀ j ≥ 1, 0 ≤ w j := fun j _ ↦ pow_nonneg (by norm_num) j
  have hw_sum : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, w j ≤ 1 := by
    intro N
    have hle : ∑ j ∈ Finset.Icc 1 N, w j ≤ 1 - (2 : ℝ)⁻¹ ^ N := by
      induction N with
      | zero => simp
      | succ k ihk =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hpow : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ := pow_succ _ k
        dsimp only [w] at ihk ⊢
        linarith
    have hpos : 0 ≤ (2 : ℝ)⁻¹ ^ N := pow_nonneg (by norm_num) N
    linarith
  have hESRLR : IsEProcess (modelSRLRProcess Y (1 / 2) (1 / 4) w) ℱ μ :=
    isEProcess_modelSRLRProcess (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hw_nn hw_sum hY_sm hY_bin hnull
  have hstop : IsStoppingTime ℱ
      (dualStoppingTime (modelLRProcess Y (1 / 2) (1 / 4))
        (auditorLRProcess Y (1 / 2) (1 / 4) 2) 2 (1 / 10)) :=
    isStoppingTime_dualStoppingTime hEMod.stronglyAdapted
      (stronglyAdapted_lrWindowProcess (1 / 2) (by norm_num) hY_sm
        (fun _ ↦ stronglyMeasurable_const)) 2 (1 / 10)
  have hfwer : μ.real
      (dualFalseRejectionEvent μ v (1 / 4) (1 / 2)
        (fun t _ ↦ S t) (modelLRProcess Y (1 / 2) (1 / 4))
        (auditorLRProcess Y (1 / 2) (1 / 4) 2) 2 (1 / 10)) ≤ 1 / 10 :=
    dualTesting_fwer_real_le (by norm_num) (by norm_num) (fun _ ↦ hS_mem) (fun _ ↦ hEMod)
      (fun ⟨_, haud⟩ ↦ absurd haud haud_not)
  exact ⟨Bool, inferInstance, μ, v, Bool, inferInstance, ℱ, μ, Y, S, w,
    inferInstance, inferInstance, hS_mem, hmod, haud_not, hcons,
    hEMod, hESRLR, hstop, hfwer⟩

end NonVacuityWitness

end Papers.arxiv_2605_07002
