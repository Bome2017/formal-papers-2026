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

public import Papers.arxiv_2605_23919.AuditImitationPDMP
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combined Audit and Imitation PDMP Tax Evasion Model

This module formalizes Section 5 of Mayr, Meddah, and Tubikanec
(`arXiv:2605.23919v1`):

- `combinedRate` (`\eqref{eq:combined-rate}`), `min_le_combinedRate`, `combinedRate_pos`,
  `combinedAuditWeight`, `combinedImitationWeight`, `combinedKernel` (`\eqref{combined_kernel}`),
  `combinedKernel_apply_of_pos`, `isMarkovKernel_combinedKernel`,
  `isProperPDMPKernel_combinedKernel`;
- `combinedPDMPCharacteristic`, `constCombinedKernel`, `constCombinedPDMPCharacteristic`,
  `exp_neg_mul_le_combinedPDMPSurvival`, `IsCombinedPostJumpSeq`, `combinedPDMPStates`,
  `isCombinedPostJumpSeq_combinedPDMPStates`, `combinedPDMPTrajectory_mem_taxSimplex`,
  `isCadlag_combinedPDMPTrajectory`, `globalIncome_combinedPDMPTrajectory` (Remark 5);
- `combinedThinningStates`, `combinedPDMPProcess`, `measurable_combinedPDMPProcess`,
  `combinedPDMPLaw`, `ae_nonExplosion_and_conservation_combinedPDMPProcess`,
  `integral_globalIncome_combinedPDMPLaw`, `integral_globalIncome_of_tendsto_combinedPDMPLaw`;
- `EmpiricalCombinedStationarity` (Remark 6).

## Source correspondence

* `main.tex` (`arXiv:2605.23919v1`):
  * Section 5: `\eqref{combined_flow}`, `\eqref{eq:combined-rate}`,
    constant-rate special case (`main.tex:879`, `main.tex:935`), `\eqref{combined_kernel}`,
    Remark 5 (`main.tex:917`), Remark 6 (`main.tex:921`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23919

open Finset Filter MeasureTheory Set Topology ProbabilityTheory
open scoped NNReal ENNReal

private lemma measurable_nat_index_eval_comb {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {f : ℕ → Ω → α} {idx : Ω → ℕ} (hf : ∀ i, Measurable (f i)) (hidx : Measurable idx) :
    Measurable (fun ω ↦ f (idx ω) ω) := by
  intro s hs
  have heq : (fun ω ↦ f (idx ω) ω) ⁻¹' s = ⋃ k : ℕ, (idx ⁻¹' {k} ∩ f k ⁻¹' s) := by
    ext ω
    simp only [Set.mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (hidx (measurableSet_singleton k)).inter (hf k hs)

private lemma continuous_globalIncome_comb {n m : ℕ} (r : Fin n → ℝ) :
    Continuous (globalIncome r : TaxState n m → ℝ) := by
  let incLin : TaxState n m →L[ℝ] ℝ :=
    ∑ j : Fin n, r j • ∑ α : Fin m,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin m ↦ ℝ) (j, α)
  have heq : (globalIncome r : TaxState n m → ℝ) = incLin := by
    ext x
    dsimp only [incLin]
    rw [globalIncome_def]
    simp
  rw [heq]
  exact incLin.continuous

/-! ### Section 5: Combined Audit and Imitation PDMP -/

/-- Total jump rate $\Lambda(x) = \lambda_{\mathrm{audit}}(x) + \lambda_{\mathrm{imitation}}(x)$
of the combined audit–imitation PDMP. -/
def combinedRate {n m : ℕ} (γ η : ℝ) (x : TaxState n m) : ℝ :=
  auditRate γ x + imitationRate η x

theorem combinedRate_def {n m : ℕ} (γ η : ℝ) (x : TaxState n m) :
    combinedRate γ η x = auditRate γ x + imitationRate η x := by
  unfold combinedRate
  rfl

/-- Non-negativity of `combinedRate γ η x` on `taxSimplex n m` when $\gamma, \eta \ge 0$. -/
theorem combinedRate_nonneg {n m : ℕ} {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    0 ≤ combinedRate γ η x :=
  add_nonneg (auditRate_nonneg hγ hx) (imitationRate_nonneg hη hx)

/-- Uniform upper bound $\Lambda(x) \le \gamma + \eta$ on `taxSimplex n m` when
$\gamma, \eta \ge 0$. -/
theorem combinedRate_le {n m : ℕ} {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    combinedRate γ η x ≤ γ + η :=
  add_le_add (auditRate_le_gamma hγ hx) (imitationRate_le_eta hη hx)

/-- Uniform lower bound $\min(\gamma, \eta) \le \Lambda(x)$ for every $x \in \mathcal{X}$ when
$m \ge 1$, showing that $\Lambda(x) > 0$ everywhere on $\mathcal{X}$ whenever $\gamma > 0$ and
$\eta > 0$. -/
theorem min_le_combinedRate {n m : ℕ} (hm : 0 < m) (γ η : ℝ)
    {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    min γ η ≤ combinedRate γ η x := by
  rw [combinedRate_def, auditRate_def, imitationRate_def]
  have hcomp_nn : 0 ≤ ∑ j : Fin n, x (j, ⟨0, hm⟩) :=
    Finset.sum_nonneg fun j _ ↦ nonneg_of_mem_taxSimplex hx j ⟨0, hm⟩
  have hev_nn : 0 ≤ ∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0 := by
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun α _ ↦ ?_
    split_ifs
    · exact nonneg_of_mem_taxSimplex hx j α
    · exact le_rfl
  have hpart : (∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0) +
      (∑ j : Fin n, x (j, ⟨0, hm⟩)) = 1 := by
    have hrow : ∀ j : Fin n,
        (∑ α : Fin m, if 0 < α.val then x (j, α) else 0) + x (j, ⟨0, hm⟩) =
        ∑ α : Fin m, x (j, α) := by
      intro j
      have hzero : x (j, ⟨0, hm⟩) = ∑ α : Fin m, if α.val = 0 then x (j, α) else 0 := by
        have hs : (∑ α : Fin m, if α = ⟨0, hm⟩ then x (j, α) else 0) = x (j, ⟨0, hm⟩) := by simp
        rw [← hs]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp [Fin.ext_iff]
      rw [hzero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases h0 : α.val = 0
      · simp [h0]
      · have hpos : 0 < α.val := by omega
        simp [h0, hpos]
    rw [← Finset.sum_add_distrib]
    simp_rw [hrow, ← totalPopulation_def]
    exact totalPopulation_eq_one_of_mem hx
  have himit_eq : (∑ j : Fin n, if hm' : 0 < m then x (j, ⟨0, hm'⟩) else 0) =
      ∑ j : Fin n, x (j, ⟨0, hm⟩) := by
    simp [hm]
  rw [himit_eq]
  have h1 : min γ η * (∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0) ≤
      γ * (∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0) :=
    mul_le_mul_of_nonneg_right (min_le_left γ η) hev_nn
  have h2 : min γ η * (∑ j : Fin n, x (j, ⟨0, hm⟩)) ≤ η * (∑ j : Fin n, x (j, ⟨0, hm⟩)) :=
    mul_le_mul_of_nonneg_right (min_le_right γ η) hcomp_nn
  calc
    min γ η = min γ η * 1 := (mul_one _).symm
    _ = min γ η * ((∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0) +
          (∑ j : Fin n, x (j, ⟨0, hm⟩))) := by rw [hpart]
    _ = min γ η * (∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0) +
          min γ η * (∑ j : Fin n, x (j, ⟨0, hm⟩)) := by ring
    _ ≤ γ * (∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x (j, α) else 0) +
          η * (∑ j : Fin n, x (j, ⟨0, hm⟩)) := add_le_add h1 h2

/-- Strict positivity $\Lambda(x) > 0$ on `taxSimplex n m` whenever $m \ge 1$ and
$\gamma, \eta > 0$. -/
theorem combinedRate_pos {n m : ℕ} (hm : 0 < m) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    0 < combinedRate γ η x :=
  lt_of_lt_of_le (lt_min hγ hη) (min_le_combinedRate hm γ η hx)

/-- Continuity of `combinedRate γ η`. -/
theorem continuous_combinedRate {n m : ℕ} (γ η : ℝ) :
    Continuous (combinedRate γ η : TaxState n m → ℝ) :=
  (continuous_auditRate γ).add (continuous_imitationRate η)

/-- Borel measurability of `combinedRate γ η`. -/
theorem measurable_combinedRate {n m : ℕ} (γ η : ℝ) :
    Measurable (combinedRate γ η : TaxState n m → ℝ) :=
  (measurable_auditRate γ).add (measurable_imitationRate η)

/-- Conditional probability $\lambda_{\mathrm{audit}}(x) / \Lambda(x)$ of selecting an audit
event at a jump from state $x$, defaulting to $1/2$ when $\Lambda(x) \le 0$. -/
noncomputable def combinedAuditWeight {n m : ℕ} (γ η : ℝ) (x : TaxSimplexState n m) : ℝ :=
  if 0 < combinedRate γ η x.1 then auditRate γ x.1 / combinedRate γ η x.1 else 1 / 2

/-- Conditional probability $\lambda_{\mathrm{imitation}}(x) / \Lambda(x)$ of selecting an
imitation event at a jump from state $x$, defaulting to $1/2$ when $\Lambda(x) \le 0$. -/
noncomputable def combinedImitationWeight {n m : ℕ} (γ η : ℝ) (x : TaxSimplexState n m) : ℝ :=
  if 0 < combinedRate γ η x.1 then imitationRate η x.1 / combinedRate γ η x.1 else 1 / 2

/-- Non-negativity of `combinedAuditWeight` when $\gamma \ge 0$. -/
theorem combinedAuditWeight_nonneg {n m : ℕ} {γ η : ℝ} (hγ : 0 ≤ γ) (x : TaxSimplexState n m) :
    0 ≤ combinedAuditWeight γ η x := by
  unfold combinedAuditWeight
  split_ifs with hpos
  · exact div_nonneg (auditRate_nonneg hγ x.2) hpos.le
  · norm_num

/-- Non-negativity of `combinedImitationWeight` when $\eta \ge 0$. -/
theorem combinedImitationWeight_nonneg {n m : ℕ} {γ η : ℝ} (hη : 0 ≤ η)
    (x : TaxSimplexState n m) :
    0 ≤ combinedImitationWeight γ η x := by
  unfold combinedImitationWeight
  split_ifs with hpos
  · exact div_nonneg (imitationRate_nonneg hη x.2) hpos.le
  · norm_num

/-- At every simplex state $x \in \mathcal{X}$, the audit and imitation routing probabilities sum
to $1$. -/
theorem combinedWeights_sum_one {n m : ℕ} (γ η : ℝ) (x : TaxSimplexState n m) :
    combinedAuditWeight γ η x + combinedImitationWeight γ η x = 1 := by
  unfold combinedAuditWeight combinedImitationWeight combinedRate
  split_ifs with hpos
  · rw [← add_div, div_self (ne_of_gt hpos)]
  · norm_num

/-- Borel measurability of `combinedAuditWeight`. -/
theorem measurable_combinedAuditWeight {n m : ℕ} (γ η : ℝ) :
    Measurable (combinedAuditWeight γ η : TaxSimplexState n m → ℝ) := by
  unfold combinedAuditWeight
  have hm_comb : Measurable (fun x : TaxSimplexState n m ↦ combinedRate γ η x.1) :=
    (measurable_combinedRate γ η).comp measurable_subtype_coe
  have hm_aud : Measurable (fun x : TaxSimplexState n m ↦ auditRate γ x.1) :=
    (measurable_auditRate γ).comp measurable_subtype_coe
  exact Measurable.ite (measurableSet_lt measurable_const hm_comb) (hm_aud.div hm_comb)
    measurable_const

/-- Borel measurability of `combinedImitationWeight`. -/
theorem measurable_combinedImitationWeight {n m : ℕ} (γ η : ℝ) :
    Measurable (combinedImitationWeight γ η : TaxSimplexState n m → ℝ) := by
  unfold combinedImitationWeight
  have hm_comb : Measurable (fun x : TaxSimplexState n m ↦ combinedRate γ η x.1) :=
    (measurable_combinedRate γ η).comp measurable_subtype_coe
  have hm_imit : Measurable (fun x : TaxSimplexState n m ↦ imitationRate η x.1) :=
    (measurable_imitationRate η).comp measurable_subtype_coe
  exact Measurable.ite (measurableSet_lt measurable_const hm_comb) (hm_imit.div hm_comb)
    measurable_const

/-- Combined audit–imitation Markov transition kernel
$Q(x, \cdot) = \frac{\lambda_{\mathrm{audit}}(x)}{\Lambda(x)} \delta_{\Psi(x)} +
\frac{\lambda_{\mathrm{imitation}}(x)}{\Lambda(x)} \delta_{\Phi(x)}$ on $\mathcal{X}$. -/
noncomputable def combinedKernel {n m : ℕ} (hm : 2 ≤ m) (γ η : ℝ)
    {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Kernel (TaxSimplexState n m) (TaxSimplexState n m) :=
  Kernel.twoMechanismKernel
    (combinedAuditWeight γ η) (combinedImitationWeight γ η)
    (measurable_combinedAuditWeight γ η) (measurable_combinedImitationWeight γ η)
    (auditSimplexMap δ hδ) (imitationSimplexMap hm ε hε)
    (measurable_auditSimplexMap δ hδ) (measurable_imitationSimplexMap hm ε hε)

/-- Explicit Dirac-mixture formula for `combinedKernel` whenever $\Lambda(x) > 0$. -/
theorem combinedKernel_apply_of_pos {n m : ℕ} (hm : 2 ≤ m) (γ η : ℝ)
    {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    {x : TaxSimplexState n m} (hpos : 0 < combinedRate γ η x.1) :
    combinedKernel hm γ η hδ hε x =
      ENNReal.ofReal (auditRate γ x.1 / combinedRate γ η x.1) •
        Measure.dirac (auditSimplexMap δ hδ x) +
      ENNReal.ofReal (imitationRate η x.1 / combinedRate γ η x.1) •
        Measure.dirac (imitationSimplexMap hm ε hε x) := by
  unfold combinedKernel
  rw [Kernel.twoMechanismKernel_apply]
  simp [combinedAuditWeight, combinedImitationWeight, hpos]

/-- `combinedKernel` is a Markov kernel on $\mathcal{X}$ when $\gamma, \eta \ge 0$. -/
theorem isMarkovKernel_combinedKernel {n m : ℕ} (hm : 2 ≤ m) {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    IsMarkovKernel (combinedKernel (n := n) (m := m) hm γ η hδ hε) :=
  Kernel.isMarkovKernel_twoMechanismKernel
    (measurable_combinedAuditWeight γ η) (measurable_combinedImitationWeight γ η)
    (measurable_auditSimplexMap δ hδ) (measurable_imitationSimplexMap hm ε hε)
    (combinedAuditWeight_nonneg hγ) (combinedImitationWeight_nonneg hη)
    (combinedWeights_sum_one γ η)

/-- Whenever $\gamma, \eta > 0$ and $\delta, \epsilon \in (0, 1]$, `combinedKernel` satisfies the
no-self-jump condition $Q(x, \{x\}) = 0$ for every state $x \in \mathcal{X}$. -/
theorem isProperPDMPKernel_combinedKernel {n m : ℕ} (hm : 2 ≤ m) {γ η δ ε : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    IsProperPDMPKernel (combinedKernel (n := n) (m := m) hm γ η hδ hε) := by
  rw [isProperPDMPKernel_iff]
  intro x
  have hpos : 0 < combinedRate γ η x.1 := combinedRate_pos (by omega) hγ hη x.2
  rw [combinedKernel_apply_of_pos hm γ η hδ hε hpos]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ENNReal.ofReal (auditRate γ x.1 / combinedRate γ η x.1) *
      Measure.dirac (auditSimplexMap δ hδ x) {x} = 0 := by
    by_cases hev : ∃ (j : Fin n) (α : Fin m), 0 < α.val ∧ 0 < x.1 (j, α)
    · have ha := auditKernel_singleton_self_eq_zero hδ x hev
      rw [auditKernel_apply_singleton] at ha
      rw [ha, mul_zero]
    · push Not at hev
      have ha0 : auditRate γ x.1 = 0 := by
        rw [auditRate_def]
        have hs0 : (∑ j : Fin n, ∑ α : Fin m, if 0 < α.val then x.1 (j, α) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
          split_ifs with hα
          · exact le_antisymm (hev j α hα) (nonneg_of_mem_taxSimplex x.2 j α)
          · rfl
        rw [hs0, mul_zero]
      rw [ha0, zero_div, ENNReal.ofReal_zero, zero_mul]
  have h2 : ENNReal.ofReal (imitationRate η x.1 / combinedRate γ η x.1) *
      Measure.dirac (imitationSimplexMap hm ε hε x) {x} = 0 := by
    by_cases hcomp : ∃ j : Fin n, 0 < x.1 (j, ⟨0, by omega⟩)
    · rcases hcomp with ⟨j, hj⟩
      have hi := imitationKernel_singleton_self_eq_zero hm hε x
        ⟨j, ⟨0, by omega⟩, by simp; omega, hj⟩
      rw [imitationKernel_apply_singleton] at hi
      rw [hi, mul_zero]
    · push Not at hcomp
      have hi0 : imitationRate η x.1 = 0 := by
        rw [imitationRate_def]
        have hs0 : (∑ j : Fin n, if hm' : 0 < m then x.1 (j, ⟨0, hm'⟩) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hm' : 0 < m := by omega
          rw [dite_eq_left hm']
          exact le_antisymm (hcomp j) (nonneg_of_mem_taxSimplex x.2 j ⟨0, hm'⟩)
        rw [hs0, mul_zero]
      rw [hi0, zero_div, ENNReal.ofReal_zero, zero_mul]
  rw [h1, h2, add_zero]

/-- Characteristic triplet $(\phi, \Lambda, Q)$ of the state-dependent combined audit–imitation
PDMP on $\mathcal{X} \times \{()\}$. -/
noncomputable def combinedPDMPCharacteristic {n m : ℕ} (params : TaxEconomy n m)
    {γ η δ ε : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    PDMPCharacteristic (TaxSimplexState n m) Unit where
  flow _ t x := taxSimplexFlow params t x
  flow_zero _ x := taxSimplexFlow_zero params x
  flow_add _ s t x hs ht := taxSimplexFlow_add params s t x hs ht
  rate z := combinedRate γ η z.1.1
  rate_measurable :=
    (measurable_combinedRate γ η).comp (measurable_subtype_coe.comp measurable_fst)
  rate_nonneg z := combinedRate_nonneg hγ hη z.1.2
  kernel := Kernel.prod
    ((combinedKernel (n := n) (m := m) params.hm γ η hδ hε).comap Prod.fst measurable_fst)
    (Kernel.deterministic (fun _ ↦ ()) measurable_const)
  isMarkovKernel := by
    have : IsMarkovKernel (combinedKernel (n := n) (m := m) params.hm γ η hδ hε) :=
      isMarkovKernel_combinedKernel params.hm hγ hη hδ hε
    exact inferInstance

/-- Homogeneous combined transition kernel mixing $\delta_{\Psi(x)}$ and $\delta_{\Phi(x)}$ with
constant weights $\gamma_0 / (\gamma_0 + \eta_0)$ and $\eta_0 / (\gamma_0 + \eta_0)$ (defaulting
to $1/2$ each when $\gamma_0 + \eta_0 \le 0$). -/
noncomputable def constCombinedKernel {n m : ℕ} (hm : 2 ≤ m) (γ₀ η₀ : ℝ)
    {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    Kernel (TaxSimplexState n m) (TaxSimplexState n m) :=
  let w₁ : TaxSimplexState n m → ℝ :=
    fun _ ↦ if 0 < γ₀ + η₀ then γ₀ / (γ₀ + η₀) else 1 / 2
  let w₂ : TaxSimplexState n m → ℝ :=
    fun _ ↦ if 0 < γ₀ + η₀ then η₀ / (γ₀ + η₀) else 1 / 2
  Kernel.twoMechanismKernel w₁ w₂ measurable_const measurable_const
    (auditSimplexMap δ hδ) (imitationSimplexMap hm ε hε)
    (measurable_auditSimplexMap δ hδ) (measurable_imitationSimplexMap hm ε hε)

/-- Characteristic triplet $(\phi, \gamma_0 + \eta_0, Q_{\mathrm{const}})$ of the constant-rate
combined audit–imitation PDMP on $\mathcal{X} \times \{()\}$. -/
noncomputable def constCombinedPDMPCharacteristic {n m : ℕ} (params : TaxEconomy n m)
    {γ₀ η₀ δ ε : ℝ} (hγ₀ : 0 ≤ γ₀) (hη₀ : 0 ≤ η₀)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    PDMPCharacteristic (TaxSimplexState n m) Unit where
  flow _ t x := taxSimplexFlow params t x
  flow_zero _ x := taxSimplexFlow_zero params x
  flow_add _ s t x hs ht := taxSimplexFlow_add params s t x hs ht
  rate _ := γ₀ + η₀
  rate_measurable := measurable_const
  rate_nonneg _ := add_nonneg hγ₀ hη₀
  kernel := Kernel.prod
    ((constCombinedKernel (n := n) (m := m) params.hm γ₀ η₀ hδ hε).comap Prod.fst measurable_fst)
    (Kernel.deterministic (fun _ ↦ ()) measurable_const)
  isMarkovKernel := by
    have hmark : IsMarkovKernel (constCombinedKernel (n := n) (m := m) params.hm γ₀ η₀ hδ hε) := by
      refine Kernel.isMarkovKernel_twoMechanismKernel measurable_const measurable_const
        (measurable_auditSimplexMap δ hδ) (measurable_imitationSimplexMap params.hm ε hε)
        (fun _ ↦ ?_) (fun _ ↦ ?_) (fun _ ↦ ?_)
      · split_ifs with hpos
        · exact div_nonneg hγ₀ hpos.le
        · norm_num
      · split_ifs with hpos
        · exact div_nonneg hη₀ hpos.le
        · norm_num
      · split_ifs with hpos
        · rw [← add_div, div_self (ne_of_gt hpos)]
        · norm_num
    exact inferInstance

/-- Uniform exponential survival lower bound $e^{-(\gamma + \eta) t} \le S((x, ()), t)$ for the
combined audit–imitation PDMP. -/
theorem exp_neg_mul_le_combinedPDMPSurvival {n m : ℕ} (params : TaxEconomy n m)
    {γ η δ ε : ℝ} (hγ : 0 ≤ γ) (hη : 0 ≤ η)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x : TaxSimplexState n m) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(γ + η) * t) ≤
      pdmpSurvival (combinedPDMPCharacteristic params hγ hη hδ hε).rate
        (combinedPDMPCharacteristic params hγ hη hδ hε).flow (x, ()) t := by
  have hcont : Continuous (fun s : ℝ ↦
      (combinedPDMPCharacteristic params hγ hη hδ hε).rate
        ((combinedPDMPCharacteristic params hγ hη hδ hε).flow () s x, ())) :=
    (continuous_combinedRate γ η).comp
      (continuous_subtype_val.comp (continuous_taxSimplexFlow_time params x))
  exact exp_neg_mul_le_pdmpSurvival ht (hcont.intervalIntegrable 0 t)
    (fun s _ ↦ combinedRate_le hγ hη (taxSimplexFlow params s x).2)

/-- Predicate asserting that each post-jump state $x_{i+1}$ of a combined PDMP realisation is
obtained from the pre-jump state $x_{i+1}^- = \phi(T_{i+1} - T_i, x_i)$ via either the audit
map $\Psi$ or the imitation map $\Phi$. -/
def IsCombinedPostJumpSeq {n m : ℕ} (params : TaxEconomy n m)
    {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (T : ℕ → ℝ) (states : ℕ → TaxSimplexState n m) : Prop :=
  ∀ i : ℕ,
    states (i + 1) = auditSimplexMap δ hδ
      (taxSimplexFlow params (T (i + 1) - T i) (states i)) ∨
    states (i + 1) = imitationSimplexMap params.hm ε hε
      (taxSimplexFlow params (T (i + 1) - T i) (states i))

@[simp, grind =]
theorem isCombinedPostJumpSeq_iff {n m : ℕ} (params : TaxEconomy n m)
    {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (T : ℕ → ℝ) (states : ℕ → TaxSimplexState n m) :
    IsCombinedPostJumpSeq params hδ hε T states ↔
      ∀ i : ℕ,
        states (i + 1) = auditSimplexMap δ hδ
          (taxSimplexFlow params (T (i + 1) - T i) (states i)) ∨
        states (i + 1) = imitationSimplexMap params.hm ε hε
          (taxSimplexFlow params (T (i + 1) - T i) (states i)) :=
  Iff.rfl

/-- Recursive constructor of post-jump states for the combined PDMP driven by a binary jump-type
sequence `isAudit : ℕ → Bool` (`true` for audit $\Psi$, `false` for imitation $\Phi$). -/
noncomputable def combinedPDMPStates {n m : ℕ} (params : TaxEconomy n m)
    {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (T : ℕ → ℝ) (isAudit : ℕ → Bool) (x₀ : TaxSimplexState n m) :
    ℕ → TaxSimplexState n m
  | 0 => x₀
  | i + 1 =>
    let xMinus := taxSimplexFlow params (T (i + 1) - T i)
      (combinedPDMPStates params hδ hε T isAudit x₀ i)
    if isAudit i then auditSimplexMap δ hδ xMinus else imitationSimplexMap params.hm ε hε xMinus

/-- Every sequence produced by `combinedPDMPStates` satisfies `IsCombinedPostJumpSeq`. -/
theorem isCombinedPostJumpSeq_combinedPDMPStates {n m : ℕ} (params : TaxEconomy n m)
    {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (T : ℕ → ℝ) (isAudit : ℕ → Bool) (x₀ : TaxSimplexState n m) :
    IsCombinedPostJumpSeq params hδ hε T (combinedPDMPStates params hδ hε T isAudit x₀) := by
  intro i
  cases h : isAudit i
  · right
    simp [combinedPDMPStates, h]
  · left
    simp [combinedPDMPStates, h]

/-- Every piecewise deterministic trajectory of the combined PDMP remains in `taxSimplex n m` for
all $t \in \mathbb{R}$. -/
theorem combinedPDMPTrajectory_mem_taxSimplex {n m : ℕ} (params : TaxEconomy n m)
    (T : ℕ → ℝ) (states : ℕ → TaxSimplexState n m) (t : ℝ) :
    (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x) T
      (fun i ↦ (states i, ())) t).1.1 ∈ taxSimplex n m :=
  (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x) T
    (fun i ↦ (states i, ())) t).1.2

/-- Every non-explosive sample trajectory of the combined PDMP is càdlàg on $\mathbb{R}_{\ge 0}$. -/
theorem isCadlag_combinedPDMPTrajectory {n m : ℕ} (params : TaxEconomy n m)
    {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T) (hT_tendsto : Tendsto T atTop atTop)
    (states : ℕ → TaxSimplexState n m) :
    IsCadlag (fun t : ℝ≥0 ↦
      (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x) T
        (fun i ↦ (states i, ())) (t : ℝ)).1.1) := by
  have hc := isCadlag_pdmpTrajectory (flow := fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
    (fun _ x ↦ (continuous_taxSimplexFlow_time params x).continuousOn)
    hT0 hT_mono hT_tendsto (fun i ↦ (states i, ()))
  exact hc.continuous_comp (continuous_subtype_val.comp continuous_fst)

/-- Every non-explosive sample trajectory of the combined PDMP preserves global population income
$\mu(X(t)) = \mu(x_0)$ for all $t \ge 0$. -/
theorem globalIncome_combinedPDMPTrajectory {n m : ℕ} (params : TaxEconomy n m)
    {δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    {T : ℕ → ℝ} (hT0 : T 0 = 0) (hT_mono : StrictMono T) (hT_tendsto : Tendsto T atTop atTop)
    {states : ℕ → TaxSimplexState n m} (hseq : IsCombinedPostJumpSeq params hδ hε T states)
    {t : ℝ} (ht : 0 ≤ t) :
    globalIncome params.r
      (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x) T
        (fun i ↦ (states i, ())) t).1.1 =
      globalIncome params.r (states 0).1 := by
  have hstates_inc : ∀ i : ℕ,
      globalIncome params.r (states i).1 = globalIncome params.r (states 0).1 := by
    intro i
    induction i with
    | zero => rfl
    | succ k ih =>
      have hdt : 0 ≤ T (k + 1) - T k := sub_nonneg.mpr (hT_mono.monotone (Nat.le_succ k))
      rcases hseq k with haud | himit
      · rw [haud, auditSimplexMap_val, globalIncome_auditMap,
          globalIncome_taxSimplexFlow params hdt, ih]
      · rw [himit, imitationSimplexMap_val, globalIncome_imitationMap,
          globalIncome_taxSimplexFlow params hdt, ih]
  exact pdmpTrajectory_conserved (S := Set.univ)
    (H := fun z : TaxSimplexState n m × Unit ↦ globalIncome params.r z.1.1)
    hT0 hT_mono hT_tendsto
    (fun _ ↦ trivial)
    (fun z _ s hs ↦ globalIncome_taxSimplexFlow params hs z.1)
    hstates_inc ht

/-- Post-candidate-event simplex states of the stochastic combined audit–imitation PDMP realized
via exact Lewis–Shedler Poisson thinning at dominating rate $\bar{\Lambda} = \gamma + \eta$:
at candidate arrival $T^*_{i+1}$ with marks $(u_i, v_i)$, a jump is accepted when
$u_i \le \Lambda(x^-) / (\gamma + \eta)$ and routed to audit ($\Psi$) when
$v_i \le \lambda_{\mathrm{audit}}(x^-) / \Lambda(x^-)$ and imitation ($\Phi$) otherwise. -/
noncomputable def combinedThinningStates {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x₀ : TaxSimplexState n m) (ξ : PDMPThinningSample) : ℕ → TaxSimplexState n m
  | 0 => x₀
  | i + 1 =>
    let xPrev := combinedThinningStates params γ η δ ε hδ hε x₀ ξ i
    let xMinus := taxSimplexFlow params ((ξ i).1 : ℝ) xPrev
    if (ξ i).2.1 ≤ lewisShedlerAcceptProb (combinedRate γ η) (γ + η) xMinus.1 then
      if (ξ i).2.2 ≤ combinedAuditWeight γ η xMinus then
        auditSimplexMap δ hδ xMinus
      else
        imitationSimplexMap params.hm ε hε xMinus
    else
      xMinus

private lemma measurable_combinedThinningStates {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x₀ : TaxSimplexState n m) (i : ℕ) :
    Measurable (fun ξ : PDMPThinningSample ↦
      combinedThinningStates params γ η δ ε hδ hε x₀ ξ i) := by
  induction i with
  | zero => exact measurable_const
  | succ k ih =>
    unfold combinedThinningStates
    have hdt : Measurable (fun ξ : PDMPThinningSample ↦ ((ξ k).1 : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_fst.comp (measurable_pi_apply k))
    have hxMinus : Measurable (fun ξ : PDMPThinningSample ↦
        taxSimplexFlow params ((ξ k).1 : ℝ)
          (combinedThinningStates params γ η δ ε hδ hε x₀ ξ k)) :=
      (measurable_taxSimplexFlow_uncurry params).comp (hdt.prodMk ih)
    have hu : Measurable (fun ξ : PDMPThinningSample ↦ (ξ k).2.1) :=
      measurable_fst.comp (measurable_snd.comp (measurable_pi_apply k))
    have hv : Measurable (fun ξ : PDMPThinningSample ↦ (ξ k).2.2) :=
      measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k))
    have hacc : Measurable (fun ξ : PDMPThinningSample ↦
        lewisShedlerAcceptProb (combinedRate γ η) (γ + η)
          (taxSimplexFlow params ((ξ k).1 : ℝ)
            (combinedThinningStates params γ η δ ε hδ hε x₀ ξ k)).1) := by
      have heq : (fun ξ : PDMPThinningSample ↦
          lewisShedlerAcceptProb (combinedRate γ η) (γ + η)
            (taxSimplexFlow params ((ξ k).1 : ℝ)
              (combinedThinningStates params γ η δ ε hδ hε x₀ ξ k)).1) =
          fun ξ ↦ combinedRate γ η (taxSimplexFlow params ((ξ k).1 : ℝ)
            (combinedThinningStates params γ η δ ε hδ hε x₀ ξ k)).1 / (γ + η) := by
        ext ξ; exact lewisShedlerAcceptProb_def _ _ _
      rw [heq]
      exact ((measurable_combinedRate γ η).comp
        (measurable_subtype_coe.comp hxMinus)).div_const (γ + η)
    have hw : Measurable (fun ξ : PDMPThinningSample ↦
        combinedAuditWeight γ η
          (taxSimplexFlow params ((ξ k).1 : ℝ)
            (combinedThinningStates params γ η δ ε hδ hε x₀ ξ k))) :=
      (measurable_combinedAuditWeight γ η).comp hxMinus
    exact Measurable.ite (measurableSet_le hu hacc)
      (Measurable.ite (measurableSet_le hv hw)
        ((measurable_auditSimplexMap δ hδ).comp hxMinus)
        ((measurable_imitationSimplexMap params.hm ε hε).comp hxMinus))
      hxMinus

/-- Stochastic combined audit–imitation PDMP sample path $X(t, \xi) \in \mathcal{X}$ realized via
exact Lewis–Shedler thinning on `(PDMPThinningSample, pdmpThinningMeasure (γ + η))`. -/
noncomputable def combinedPDMPProcess {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x₀ : TaxSimplexState n m) (t : ℝ) (ξ : PDMPThinningSample) : TaxSimplexState n m :=
  (pdmpTrajectory (fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
    (pdmpCandidateTime ξ)
    (fun i ↦ (combinedThinningStates params γ η δ ε hδ hε x₀ ξ i, ())) t).1

/-- Measurability of the time-$t$ state $\xi \mapsto X(t, \xi)$ of `combinedPDMPProcess`. -/
theorem measurable_combinedPDMPProcess {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x₀ : TaxSimplexState n m) (t : ℝ) :
    Measurable (combinedPDMPProcess params γ η δ ε hδ hε x₀ t) := by
  have heq : combinedPDMPProcess params γ η δ ε hδ hε x₀ t =
      fun ξ ↦ taxSimplexFlow params
        (t - pdmpCandidateTime ξ (pdmpIntervalIndex (pdmpCandidateTime ξ) t))
        (combinedThinningStates params γ η δ ε hδ hε x₀ ξ
          (pdmpIntervalIndex (pdmpCandidateTime ξ) t)) := by
    funext ξ
    unfold combinedPDMPProcess
    rw [pdmpTrajectory_def]
  rw [heq]
  have hidx : Measurable (fun ξ : PDMPThinningSample ↦ pdmpIntervalIndex (pdmpCandidateTime ξ) t) :=
    measurable_pdmpIntervalIndex measurable_pdmpCandidateTime t
  have hT_idx : Measurable (fun ξ : PDMPThinningSample ↦
      pdmpCandidateTime ξ (pdmpIntervalIndex (pdmpCandidateTime ξ) t)) :=
    measurable_nat_index_eval_comb measurable_pdmpCandidateTime hidx
  have hS_idx : Measurable (fun ξ : PDMPThinningSample ↦
      combinedThinningStates params γ η δ ε hδ hε x₀ ξ
        (pdmpIntervalIndex (pdmpCandidateTime ξ) t)) :=
    measurable_nat_index_eval_comb (measurable_combinedThinningStates params γ η δ ε hδ hε x₀) hidx
  exact (measurable_taxSimplexFlow_uncurry params).comp
    ((measurable_const.sub hT_idx).prodMk hS_idx)

/-- Marginal probability law $\mathrm{Law}(X(t))$ of the stochastic combined PDMP at time $t$
starting from $x_0 \in \mathcal{X}$. -/
noncomputable def combinedPDMPLaw {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x₀ : TaxSimplexState n m) (t : ℝ) :
    ProbabilityMeasure (TaxSimplexState n m) :=
  let P : ProbabilityMeasure PDMPThinningSample :=
    ⟨pdmpThinningMeasure (γ + η), isProbabilityMeasure_pdmpThinningMeasure (γ + η)⟩
  P.map (combinedPDMPProcess params γ η δ ε hδ hε x₀ t)

/-- Almost-sure non-explosion, finite jump count on bounded intervals, càdlàg path regularity,
and global income conservation of the stochastic combined audit–imitation PDMP. -/
theorem ae_nonExplosion_and_conservation_combinedPDMPProcess {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x₀ : TaxSimplexState n m) :
    ∀ᵐ ξ ∂pdmpThinningMeasure (γ + η),
      StrictMono (pdmpCandidateTime ξ) ∧
      Tendsto (pdmpCandidateTime ξ) atTop atTop ∧
      (∀ t : ℝ, {i : ℕ | pdmpCandidateTime ξ (i + 1) ≤ t}.Finite) ∧
      IsCadlag (fun t : ℝ≥0 ↦ combinedPDMPProcess params γ η δ ε hδ hε x₀ (t : ℝ) ξ) ∧
      ∀ t : ℝ, 0 ≤ t →
        globalIncome params.r (combinedPDMPProcess params γ η δ ε hδ hε x₀ t ξ).1 =
          globalIncome params.r x₀.1 := by
  filter_upwards [ae_strictMono_and_tendsto_pdmpCandidateTime (γ + η)] with ξ ⟨hmono, htend⟩
  have hstates_inc : ∀ i : ℕ,
      globalIncome params.r (combinedThinningStates params γ η δ ε hδ hε x₀ ξ i).1 =
        globalIncome params.r x₀.1 := by
    intro i
    induction i with
    | zero => rfl
    | succ k ih =>
      unfold combinedThinningStates
      dsimp only
      split_ifs
      · rw [auditSimplexMap_val, globalIncome_auditMap,
          globalIncome_taxSimplexFlow params (NNReal.coe_nonneg _), ih]
      · rw [imitationSimplexMap_val, globalIncome_imitationMap,
          globalIncome_taxSimplexFlow params (NNReal.coe_nonneg _), ih]
      · rw [globalIncome_taxSimplexFlow params (NNReal.coe_nonneg _), ih]
  refine ⟨hmono, htend, finite_jumpTimes_le_of_tendsto htend, ?_, fun t ht ↦ ?_⟩
  · have hc := isCadlag_pdmpTrajectory (flow := fun (_ : Unit) s x ↦ taxSimplexFlow params s x)
      (fun _ x ↦ (continuous_taxSimplexFlow_time params x).continuousOn)
      (pdmpCandidateTime_zero ξ) hmono htend
      (fun i ↦ (combinedThinningStates params γ η δ ε hδ hε x₀ ξ i, ()))
    exact hc.continuous_comp continuous_fst
  · exact pdmpTrajectory_conserved (S := Set.univ)
      (H := fun z : TaxSimplexState n m × Unit ↦ globalIncome params.r z.1.1)
      (pdmpCandidateTime_zero ξ) hmono htend
      (fun _ ↦ trivial)
      (fun z _ s hs ↦ globalIncome_taxSimplexFlow params hs z.1)
      hstates_inc ht

/-- Conservation of expected global income $\mathbb{E}[\mu(X(t))] = \mu(x_0)$ under the marginal
law `combinedPDMPLaw` for every $t \ge 0$. -/
theorem integral_globalIncome_combinedPDMPLaw {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x₀ : TaxSimplexState n m) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : TaxSimplexState n m, globalIncome params.r x.1
      ∂(combinedPDMPLaw params γ η δ ε hδ hε x₀ t : Measure (TaxSimplexState n m)) =
      globalIncome params.r x₀.1 := by
  have hcont : Continuous (fun x : TaxSimplexState n m ↦ globalIncome params.r x.1) :=
    (continuous_globalIncome_comb params.r).comp continuous_subtype_val
  change ∫ x : TaxSimplexState n m, globalIncome params.r x.1
      ∂((pdmpThinningMeasure (γ + η)).map (combinedPDMPProcess params γ η δ ε hδ hε x₀ t)) = _
  rw [integral_map (measurable_combinedPDMPProcess params γ η δ ε hδ hε x₀ t).aemeasurable
    hcont.aestronglyMeasurable]
  have hae : (fun ξ : PDMPThinningSample ↦
      globalIncome params.r (combinedPDMPProcess params γ η δ ε hδ hε x₀ t ξ).1) =ᵐ[
        pdmpThinningMeasure (γ + η)] fun _ ↦ globalIncome params.r x₀.1 :=
    (ae_nonExplosion_and_conservation_combinedPDMPProcess params γ η δ ε hδ hε x₀).mono
      fun ξ hξ ↦ hξ.2.2.2.2 t ht
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Any weak limit $D$ of `combinedPDMPLaw` as $t \to +\infty$ preserves expected global income
$\int_{\mathcal{X}} \mu(x)\,dD(x) = \mu(x_0)$. -/
theorem integral_globalIncome_of_tendsto_combinedPDMPLaw {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    (x₀ : TaxSimplexState n m) {D : ProbabilityMeasure (TaxSimplexState n m)}
    (hlim : Tendsto (combinedPDMPLaw params γ η δ ε hδ hε x₀) atTop (𝓝 D)) :
    ∫ x : TaxSimplexState n m, globalIncome params.r x.1
      ∂(D : Measure (TaxSimplexState n m)) = globalIncome params.r x₀.1 := by
  have : CompactSpace (TaxSimplexState n m) := isCompact_iff_compactSpace.mp isCompact_taxSimplex
  let f : C(TaxSimplexState n m, ℝ) :=
    ⟨fun x ↦ globalIncome params.r x.1,
      (continuous_globalIncome_comb params.r).comp continuous_subtype_val⟩
  have hcont_int : Continuous (fun ν : ProbabilityMeasure (TaxSimplexState n m) ↦
      ∫ x : TaxSimplexState n m, f x ∂(ν : Measure (TaxSimplexState n m))) :=
    ProbabilityMeasure.continuous_integral_continuousMap f
  have h1 : Tendsto (fun t : ℝ ↦
      ∫ x : TaxSimplexState n m, globalIncome params.r x.1
        ∂(combinedPDMPLaw params γ η δ ε hδ hε x₀ t : Measure (TaxSimplexState n m)))
      atTop (𝓝 (∫ x : TaxSimplexState n m, globalIncome params.r x.1
        ∂(D : Measure (TaxSimplexState n m)))) :=
    hcont_int.continuousAt.tendsto.comp hlim
  have h2 : Tendsto (fun t : ℝ ↦
      ∫ x : TaxSimplexState n m, globalIncome params.r x.1
        ∂(combinedPDMPLaw params γ η δ ε hδ hε x₀ t : Measure (TaxSimplexState n m)))
      atTop (𝓝 (globalIncome params.r x₀.1)) :=
    tendsto_const_nhds.congr' (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦
      (integral_globalIncome_combinedPDMPLaw params γ η δ ε hδ hε x₀ ht).symm)
  exact tendsto_nhds_unique h1 h2

/-- Empirical long-time stationarity predicate for `combinedPDMPLaw` under positive intensities
$\gamma, \eta > 0$: for every initial state $x_0 \in \mathcal{X}$, the marginal law converges weakly
to a stationary probability distribution $\mathcal{D}^{x_0}$ on $\mathcal{X}$, and initial states
$x_0, y_0 \in \mathcal{X}$ sharing evasion-sector ratios across income classes and initial average
income converge to the same stationary distribution $\mathcal{D}^{x_0} = \mathcal{D}^{y_0}$. -/
def EmpiricalCombinedStationarity {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1) : Prop :=
  0 < γ → 0 < η →
    (∀ x₀ : TaxSimplexState n m, ∃ D : ProbabilityMeasure (TaxSimplexState n m),
      Tendsto (combinedPDMPLaw params γ η δ ε hδ hε x₀) atTop (𝓝 D)) ∧
    (∀ x₀ y₀ : TaxSimplexState n m, SameSectorRatioAndIncome params.r x₀.1 y₀.1 →
      ∃ D : ProbabilityMeasure (TaxSimplexState n m),
        Tendsto (combinedPDMPLaw params γ η δ ε hδ hε x₀) atTop (𝓝 D) ∧
        Tendsto (combinedPDMPLaw params γ η δ ε hδ hε y₀) atTop (𝓝 D))

@[simp, grind =]
theorem empiricalCombinedStationarity_iff {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1) :
    EmpiricalCombinedStationarity params γ η δ ε hδ hε ↔
      0 < γ → 0 < η →
        (∀ x₀ : TaxSimplexState n m, ∃ D : ProbabilityMeasure (TaxSimplexState n m),
          Tendsto (combinedPDMPLaw params γ η δ ε hδ hε x₀) atTop (𝓝 D)) ∧
        (∀ x₀ y₀ : TaxSimplexState n m, SameSectorRatioAndIncome params.r x₀.1 y₀.1 →
          ∃ D : ProbabilityMeasure (TaxSimplexState n m),
            Tendsto (combinedPDMPLaw params γ η δ ε hδ hε x₀) atTop (𝓝 D) ∧
            Tendsto (combinedPDMPLaw params γ η δ ε hδ hε y₀) atTop (𝓝 D)) :=
  Iff.rfl

end Papers.arxiv_2605_23919

end
