module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.Case1
public import Papers.arxiv_2607_11626.Case2
public import Papers.arxiv_2607_11626.Potentials

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Algorithmic Specializations, Case 1 & Case 2 Examples, and Non-Vacuity Witnesses

Sections 1.1, 3.1, and 3.2 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent
Methods*, `arXiv:2607.11626v1`): softmax NPG and PQA specializations, explicit Case 1 termination
bounds (Tsallis $q > 1$ and squared Euclidean), failure of $L$-coercivity for Tsallis
($1 < q < 2$), exact PQA termination-time sharpness and non-vacuity on the two-armed bandit MDP,
and explicit local value and policy convergence rates for Case 2 (negative Shannon entropy and
Tsallis $0 < q < 1$).

## Source correspondence

- `\eqref{eq:softmax-NPG}` (L159–161): `pmdStep_shannonPotential_toReal`,
  `pmdNext_shannonPotential_toReal`, `isPMDSeq_shannonPotential_toReal`.
- `\eqref{eq:PQA}` (L165–167): `policyBregmanDiv_sqPotential`, `pmdStep_sqPotential_proj`,
  `pmdStep_sqPotential_proj_unique`, `pmdStep_sqPotential_variational_ineq`.
- Example 3.5 (L621–627): `case1BoundConst_tsallisGt1Potential`,
  `example_tsallisGt1_finite_time_termination`.
- Example 3.6 (L628–638): `case1BoundConst_sqPotential`,
  `example_sqPotential_finite_time_termination`.
- Remark on $L$-coercivity (L640–656): `IsLCoerciveOnSimplex`,
  `not_exists_isLCoerciveOnSimplex_tsallisGt1Potential`.
- Remark on two-armed bandit sharpness (L658–671): `twoArmedP`, `twoArmedR`,
  `twoArmed_suboptGap`, `twoArmed_pmdSeq_sqPotential`, `twoArmed_pqa_exact_termination`.
- `\label{example:Shannon}` (L718–730): `example_shannon_local_value_bounds`,
  `example_shannon_policy_convergence`, `example_shannon_policy_rate`.
- `\label{example:Tsallis-q<1}` (L732–744): `example_tsallisLt1_local_value_bounds`,
  `example_tsallisLt1_policy_convergence`, `example_tsallisLt1_policy_rate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### 1. Softmax NPG Specialization (Negative Shannon Entropy) -/

section SoftmaxNPG

private lemma mem_interior_shannonPotential_iff (x : ℝ) :
    x ∈ interior {z : ℝ | shannonPotential z ≠ ⊤} ↔ 0 < x := by
  rw [interior_dom_shannonPotential, Set.mem_Ioi]

/-- For negative Shannon entropy, `policyBregmanDiv` is the KL divergence
$\sum_a p(a) \ln(p(a)/q(a))$. -/
theorem policyBregmanDiv_shannonPotential {A : Type*} [Fintype A] (p q : PMF A)
    (hq : ∀ a : A, 0 < (q a).toReal) :
    policyBregmanDiv shannonPotential p q =
      ∑ a : A, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  rw [policyBregmanDiv_def]
  have hterm (a : A) : bregman1D shannonPotential (p a).toReal (q a).toReal =
      (p a).toReal * Real.log ((p a).toReal / (q a).toReal) + ((q a).toReal - (p a).toReal) := by
    rw [bregman1D_def, shannonPotential_toReal_of_nonneg ENNReal.toReal_nonneg,
      shannonPotential_toReal_of_nonneg (hq a).le, deriv_shannonPotential_toReal (hq a)]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p a).toReal) with hp0 | hp_pos
    · rw [← hp0]; simp only [zero_div, Real.log_zero, mul_zero, sub_zero, zero_sub, zero_add]
      ring
    · rw [Real.log_div hp_pos.ne' (hq a).ne']; ring
  have hqp : ∑ a : A, ((q a).toReal - (p a).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
  simp_rw [hterm]; rw [Finset.sum_add_distrib, hqp, add_zero]

/-- Closed-form single-step softmax NPG formula for `pmdStep` under `shannonPotential`. -/
theorem pmdStep_shannonPotential_toReal {A : Type*} [Fintype A] [Nonempty A] (η : ℝ)
    (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | shannonPotential x ≠ ⊤}) (a : A) :
    (pmdStep isAdmissiblePotential_shannonPotential η qVal q hq a).toReal =
      (q a).toReal * Real.exp (η * qVal a) / ∑ b : A, (q b).toReal * Real.exp (η * qVal b) := by
  let w : A → ℝ := fun b ↦ (q b).toReal * Real.exp (η * qVal b)
  let Z : ℝ := ∑ b : A, w b
  have hq_pos (b : A) : 0 < (q b).toReal := (mem_interior_shannonPotential_iff _).mp (hq b)
  have hw_pos (b : A) : 0 < w b := mul_pos (hq_pos b) (Real.exp_pos _)
  have hZ_pos : 0 < Z := Finset.sum_pos (fun b _ ↦ hw_pos b) Finset.univ_nonempty
  let pStar : PMF A := PMF.ofFintype (fun b ↦ ENNReal.ofReal (w b / Z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ div_nonneg (hw_pos b).le hZ_pos.le),
      ← Finset.sum_div, div_self hZ_pos.ne', ENNReal.ofReal_one])
  have hpStar_toReal (b : A) : (pStar b).toReal = w b / Z := by
    simp only [pStar, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (div_nonneg (hw_pos b).le hZ_pos.le)
  have hpStar_pos (b : A) : 0 < (pStar b).toReal := by
    rw [hpStar_toReal]; exact div_pos (hw_pos b) hZ_pos
  have hobj (p : PMF A) : pmdObjective shannonPotential η qVal q p =
      Real.log Z - policyBregmanDiv shannonPotential p pStar := by
    have hpt (b : A) : (p b).toReal * Real.log ((p b).toReal / (q b).toReal) -
          (p b).toReal * Real.log ((p b).toReal / (pStar b).toReal) =
            η * ((p b).toReal * qVal b) - (p b).toReal * Real.log Z := by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p b).toReal) with hp0 | hp_pos
      · simp [← hp0]
      · rw [Real.log_div hp_pos.ne' (hq_pos b).ne', Real.log_div hp_pos.ne' (hpStar_pos b).ne',
          hpStar_toReal, Real.log_div (hw_pos b).ne' hZ_pos.ne']
        dsimp only [w]; rw [Real.log_mul (hq_pos b).ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hsum : policyBregmanDiv shannonPotential p q - policyBregmanDiv shannonPotential p pStar =
        η * (∑ b : A, (p b).toReal * qVal b) - Real.log Z := by
      rw [policyBregmanDiv_shannonPotential p q hq_pos,
        policyBregmanDiv_shannonPotential p pStar hpStar_pos, ← Finset.sum_sub_distrib]
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
        one_mul]
    rw [pmdObjective_def]; linarith
  have hmax : ∀ p : PMF A,
      pmdObjective shannonPotential η qVal q p ≤ pmdObjective shannonPotential η qVal q pStar := by
    intro p; rw [hobj p, hobj pStar, policyBregmanDiv_self, sub_zero]
    exact sub_le_self _ (policyBregmanDiv_nonneg isAdmissiblePotential_shannonPotential p pStar
      fun b ↦ (mem_interior_shannonPotential_iff _).mpr (hpStar_pos b))
  rw [← eq_pmdStep_of_le_pmdObjective isAdmissiblePotential_shannonPotential η qVal q hq hmax]
  exact hpStar_toReal a

/-- Closed-form softmax NPG update for `pmdNext` under `shannonPotential`. -/
theorem pmdNext_shannonPotential_toReal {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (η : ℝ)
    (πCurr : S → PMF A)
    (hCurr : ∀ s : S, ∀ a : A, (πCurr s a).toReal ∈ interior {x : ℝ | shannonPotential x ≠ ⊤})
    (s : S) (a : A) :
    (pmdNext P r hγ₀ hγ₁ isAdmissiblePotential_shannonPotential η πCurr hCurr s a).toReal =
      (πCurr s a).toReal * Real.exp (η * policyActionVal P r hγ₀ hγ₁ πCurr s a) /
        ∑ b : A, (πCurr s b).toReal * Real.exp (η * policyActionVal P r hγ₀ hγ₁ πCurr s b) :=
  pmdStep_shannonPotential_toReal η (policyActionVal P r hγ₀ hγ₁ πCurr s) (πCurr s) (hCurr s) a

/-- Any PMD policy sequence under `shannonPotential` satisfies the softmax NPG update formula. -/
theorem isPMDSeq_shannonPotential_toReal {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {η : ℝ}
    {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | shannonPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ shannonPotential η π) (k : ℕ) (s : S) (a : A) :
    (π (k + 1) s a).toReal =
      (π k s a).toReal * Real.exp (η * policyActionVal P r hγ₀ hγ₁ (π k) s a) /
        ∑ b : A, (π k s b).toReal * Real.exp (η * policyActionVal P r hγ₀ hγ₁ (π k) s b) := by
  have hk := hseq.mem_interior isAdmissiblePotential_shannonPotential hπ₀ k
  rw [eq_pmdNext_of_isPMDStep P r hγ₀ hγ₁ isAdmissiblePotential_shannonPotential
    η (π k) (π (k + 1)) hk (hseq k)]
  exact pmdNext_shannonPotential_toReal P r hγ₀ hγ₁ η (π k) hk s a

end SoftmaxNPG

/-! ### 2. Projected Q-Ascent Specialization (Squared Euclidean Potential) -/

section PQAProjection

/-- For `sqPotential`, `policyBregmanDiv` is $\frac{1}{2} \sum_a (p(a) - q(a))^2$. -/
theorem policyBregmanDiv_sqPotential {A : Type*} [Fintype A] (p q : PMF A) :
    policyBregmanDiv sqPotential p q =
      (1 / 2 : ℝ) * ∑ a : A, ((p a).toReal - (q a).toReal) ^ 2 := by
  rw [policyBregmanDiv_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [bregman1D_def, sqPotential_toReal, sqPotential_toReal, deriv_sqPotential_toReal]; ring

private lemma pmdObjective_sqPotential_eq {A : Type*} [Fintype A] (η : ℝ) (qVal : A → ℝ)
    (q p : PMF A) :
    pmdObjective sqPotential η qVal q p =
      (∑ a : A, (η * (q a).toReal * qVal a + (1 / 2 : ℝ) * (η * qVal a) ^ 2)) -
        (1 / 2 : ℝ) * ∑ a : A, ((p a).toReal - ((q a).toReal + η * qVal a)) ^ 2 := by
  rw [pmdObjective_def, policyBregmanDiv_sqPotential]; simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Strong convexity optimality gap for the PQA Euclidean projection step. -/
theorem pmdStep_sqPotential_proj_strong {A : Type*} [Fintype A] [Nonempty A] (η : ℝ)
    (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤}) (p : PMF A) :
    ∑ a : A, ((pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal -
          ((q a).toReal + η * qVal a)) ^ 2 +
        ∑ a : A, ((p a).toReal -
          (pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal) ^ 2 ≤
      ∑ a : A, ((p a).toReal - ((q a).toReal + η * qVal a)) ^ 2 := by
  have hgap := pmdObjective_sub_ge_policyBregmanDiv isAdmissiblePotential_sqPotential η qVal q hq p
  rw [pmdObjective_sqPotential_eq, pmdObjective_sqPotential_eq, policyBregmanDiv_sqPotential]
    at hgap
  linarith

/-- `pmdStep` for `sqPotential` minimizes squared $\ell_2$-distance to $q + \eta q_{\mathrm{val}}$
over $\Delta(\mathcal{A})$. -/
theorem pmdStep_sqPotential_proj {A : Type*} [Fintype A] [Nonempty A] (η : ℝ) (qVal : A → ℝ)
    (q : PMF A) (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤})
    (p : PMF A) :
    ∑ a : A, ((pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal -
        ((q a).toReal + η * qVal a)) ^ 2 ≤
      ∑ a : A, ((p a).toReal - ((q a).toReal + η * qVal a)) ^ 2 := by
  have hstr := pmdStep_sqPotential_proj_strong η qVal q hq p
  have hnn : 0 ≤ ∑ a : A, ((p a).toReal -
      (pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Uniqueness of the Euclidean simplex projection characterizing `pmdStep` for `sqPotential`. -/
theorem pmdStep_sqPotential_proj_unique {A : Type*} [Fintype A] [Nonempty A] (η : ℝ)
    (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤}) {pStar : PMF A}
    (hmin : ∀ p : PMF A,
      ∑ a : A, ((pStar a).toReal - ((q a).toReal + η * qVal a)) ^ 2 ≤
        ∑ a : A, ((p a).toReal - ((q a).toReal + η * qVal a)) ^ 2) :
    pStar = pmdStep isAdmissiblePotential_sqPotential η qVal q hq := by
  refine eq_pmdStep_of_le_pmdObjective isAdmissiblePotential_sqPotential η qVal q hq fun p ↦ ?_
  rw [pmdObjective_sqPotential_eq, pmdObjective_sqPotential_eq]; linarith [hmin p]

/-- First-order variational inequality for the Euclidean simplex projection under `sqPotential`. -/
theorem pmdStep_sqPotential_variational_ineq {A : Type*} [Fintype A] [Nonempty A] (η : ℝ)
    (qVal : A → ℝ) (q : PMF A)
    (hq : ∀ a : A, (q a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤}) (p : PMF A) :
    0 ≤ ∑ a : A, ((pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal -
        ((q a).toReal + η * qVal a)) *
      ((p a).toReal - (pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal) := by
  have hstr := pmdStep_sqPotential_proj_strong η qVal q hq p
  have hid :
      ∑ a : A, ((p a).toReal - ((q a).toReal + η * qVal a)) ^ 2 -
        ∑ a : A, ((pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal -
          ((q a).toReal + η * qVal a)) ^ 2 -
        ∑ a : A, ((p a).toReal -
          (pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal) ^ 2 =
      2 * ∑ a : A, ((pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal -
          ((q a).toReal + η * qVal a)) *
        ((p a).toReal - (pmdStep isAdmissiblePotential_sqPotential η qVal q hq a).toReal) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  linarith

/-- Any PMD policy sequence under `sqPotential` satisfies the PQA Euclidean simplex projection. -/
theorem isPMDSeq_sqPotential_proj {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1} {η : ℝ}
    {π : ℕ → S → PMF A} (hseq : IsPMDSeq P r hγ₀ hγ₁ sqPotential η π)
    (k : ℕ) (s : S) (p : PMF A) :
    ∑ a : A, ((π (k + 1) s a).toReal -
        ((π k s a).toReal + η * policyActionVal P r hγ₀ hγ₁ (π k) s a)) ^ 2 ≤
      ∑ a : A, ((p a).toReal -
        ((π k s a).toReal + η * policyActionVal P r hγ₀ hγ₁ (π k) s a)) ^ 2 := by
  have hπ₀ : ∀ s' : S, ∀ a' : A, (π 0 s' a').toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤} :=
    fun _ _ ↦ by rw [interior_dom_sqPotential]; exact Set.mem_univ _
  have hk := hseq.mem_interior isAdmissiblePotential_sqPotential hπ₀ k
  have hs : π (k + 1) s = pmdStep isAdmissiblePotential_sqPotential η
      (policyActionVal P r hγ₀ hγ₁ (π k) s) (π k s) (hk s) :=
    congr_fun (eq_pmdNext_of_isPMDStep P r hγ₀ hγ₁ isAdmissiblePotential_sqPotential
      η (π k) (π (k + 1)) hk (hseq k)) s
  rw [hs]; exact pmdStep_sqPotential_proj η (policyActionVal P r hγ₀ hγ₁ (π k) s) (π k s) (hk s) p

end PQAProjection

/-! ### 3. Case 1 Examples: Tsallis Entropy ($q > 1$) and Squared Euclidean (PQA) -/

section Case1Examples

private lemma pmf_toReal_mem_Icc' {A : Type*} (p : PMF A) (a : A) :
    (p a).toReal ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p a)

private lemma case1BoundConst_eq_of_bounds {A : Type*} [Fintype A] [Nonempty A]
    {ψ : ℝ → EReal} {M₁ M₂ : ℝ} (hbd1 : ∀ p : PMF A, |∑ a : A, (ψ (p a).toReal).toReal| ≤ M₁)
    (hpure : ∃ a₀ : A, |∑ a : A, (ψ (PMF.pure a₀ a).toReal).toReal| = M₁)
    (hbd2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (fun z ↦ (ψ z).toReal) x| ≤ M₂)
    (hx1 : |deriv (fun z ↦ (ψ z).toReal) 1| = M₂) :
    case1BoundConst A ψ = 2 * M₁ + 2 * M₂ := by
  obtain ⟨a₀, ha₀⟩ := hpure
  have hs1 : sSup (Set.range fun p : PMF A ↦ |∑ a : A, (ψ (p a).toReal).toReal|) = M₁ :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact hbd1 p))
      (le_csSup ⟨M₁, by rintro _ ⟨p, rfl⟩; exact hbd1 p⟩ ⟨PMF.pure a₀, ha₀⟩)
  have hs2 : sSup ((fun x : ℝ ↦ |deriv (fun z ↦ (ψ z).toReal) x|) '' Set.Icc (0 : ℝ) 1) = M₂ :=
    le_antisymm
      (csSup_le ⟨_, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hbd2 x hx))
      (le_csSup ⟨M₂, by rintro _ ⟨x, hx, rfl⟩; exact hbd2 x hx⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, hx1⟩)
  rw [case1BoundConst_def, hs1, hs2]

/-- Exact Case 1 constant $C_\psi = \frac{2(q+1)}{q-1}$ for Tsallis entropy with $q > 1$. -/
theorem case1BoundConst_tsallisGt1Potential (A : Type*) [Fintype A] [Nonempty A] {q : ℝ}
    (hq : 1 < q) :
    case1BoundConst A (tsallisGt1Potential q) = 2 * (q + 1) / (q - 1) := by
  classical
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hqc : 0 < q / (q - 1) := div_pos (zero_lt_one.trans hq) hq1
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hbd1 (p : PMF A) : |∑ a : A, (tsallisGt1Potential q (p a).toReal).toReal| ≤ (q - 1)⁻¹ := by
    have hnn : 0 ≤ ∑ a : A, (tsallisGt1Potential q (p a).toReal).toReal :=
      Finset.sum_nonneg fun a _ ↦ by
        rw [tsallisGt1Potential_toReal_of_nonneg ENNReal.toReal_nonneg]
        exact mul_nonneg (inv_nonneg.mpr hq1.le) (Real.rpow_nonneg ENNReal.toReal_nonneg q)
    rw [abs_of_nonneg hnn]
    calc ∑ a : A, (tsallisGt1Potential q (p a).toReal).toReal
        = (q - 1)⁻¹ * ∑ a : A, (p a).toReal ^ q := by
          simp_rw [tsallisGt1Potential_toReal_of_nonneg ENNReal.toReal_nonneg, ← Finset.mul_sum]
      _ ≤ (q - 1)⁻¹ * ∑ a : A, (p a).toReal := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (inv_nonneg.mpr hq1.le)
          rcases pmf_toReal_mem_Icc' p a with ⟨h0, h1⟩
          rcases eq_or_lt_of_le h0 with h0' | hpos
          · rw [← h0', Real.zero_rpow hq0]
          · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h1 hq.le
      _ = (q - 1)⁻¹ := by rw [PMF.sum_toReal_eq_one, mul_one]
  have hpure : |∑ a : A, (tsallisGt1Potential q (PMF.pure a₀ a).toReal).toReal| = (q - 1)⁻¹ := by
    have ht (a : A) : (tsallisGt1Potential q (PMF.pure a₀ a).toReal).toReal =
        if a = a₀ then (q - 1)⁻¹ else 0 := by
      rw [tsallisGt1Potential_toReal_of_nonneg ENNReal.toReal_nonneg]
      by_cases h : a = a₀ <;> simp [PMF.pure_apply, h, Real.zero_rpow hq0]
    simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ]; simp [abs_of_pos (inv_pos.mpr hq1)]
  have hbd2 (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      |deriv (fun z ↦ (tsallisGt1Potential q z).toReal) x| ≤ q / (q - 1) := by
    rw [deriv_tsallisGt1Potential_toReal_of_nonneg hq hx.1, abs_mul, abs_of_pos hqc,
      abs_of_nonneg (Real.rpow_nonneg hx.1 _)]
    exact mul_le_of_le_one_right hqc.le (Real.rpow_le_one hx.1 hx.2 hq1.le)
  have hx1 : |deriv (fun z ↦ (tsallisGt1Potential q z).toReal) 1| = q / (q - 1) := by
    rw [deriv_tsallisGt1Potential_toReal_one hq, abs_of_pos hqc]
  rw [case1BoundConst_eq_of_bounds hbd1 ⟨a₀, hpure⟩ hbd2 hx1]
  field_simp [hq1.ne']; ring

/-- Explicit finite-time termination bound for Tsallis entropy with $q > 1$. -/
theorem example_tsallisGt1_finite_time_termination {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {q : ℝ} (hq : 1 < q) {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hseq : IsPMDSeq P r hγ₀ hγ₁ (tsallisGt1Potential q) η π) :
    ∃ T_ter : ℕ,
      (∀ t ≥ T_ter, π t = π T_ter ∧ IsOptimalPolicy P r hγ₀ hγ₁ (π T_ter)) ∧
      T_ter ≤ Nat.ceil ((4 / suboptGap P r hγ₀ hγ₁ hS) *
          (2 * (q + 1) / (η * (1 - γ) * (q - 1)) + (1 - γ)⁻¹ ^ 2)) +
        Nat.ceil (4 * q / (η * suboptGap P r hγ₀ hγ₁ hS * (q - 1))) := by
  have hπ₀ : ∀ s : S, ∀ a : A,
      (π 0 s a).toReal ∈ interior {x : ℝ | tsallisGt1Potential q x ≠ ⊤} := fun _ _ ↦ by
    rw [interior_dom_tsallisGt1Potential]; exact Set.mem_univ _
  obtain ⟨T_ter, hterm, _, hbound⟩ := case1_finite_time_termination
    (isAdmissiblePotential_tsallisGt1Potential hq) (isCase1_tsallisGt1Potential q)
    hη hr hS hπ₀ hseq
  rw [case1BoundConst_tsallisGt1Potential A hq, deriv_tsallisGt1Potential_toReal_zero hq,
    deriv_tsallisGt1Potential_toReal_one hq] at hbound
  have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  rw [show (2 * (q + 1) / (q - 1)) / (η * (1 - γ)) = 2 * (q + 1) / (η * (1 - γ) * (q - 1)) by
      field_simp [hq1],
    show 4 * (q / (q - 1) - 0) / (η * suboptGap P r hγ₀ hγ₁ hS) =
      4 * q / (η * suboptGap P r hγ₀ hγ₁ hS * (q - 1)) by field_simp [hq1]; ring] at hbound
  exact ⟨T_ter, hterm, hbound⟩

/-- Exact Case 1 constant $C_\psi = 3$ for the squared Euclidean potential (PQA). -/
theorem case1BoundConst_sqPotential (A : Type*) [Fintype A] [Nonempty A] :
    case1BoundConst A sqPotential = 3 := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hbd1 (p : PMF A) : |∑ a : A, (sqPotential (p a).toReal).toReal| ≤ 1 / 2 := by
    have hnn : 0 ≤ ∑ a : A, (sqPotential (p a).toReal).toReal :=
      Finset.sum_nonneg fun a _ ↦ by rw [sqPotential_toReal]; positivity
    rw [abs_of_nonneg hnn]
    calc ∑ a : A, (sqPotential (p a).toReal).toReal
        = (1 / 2 : ℝ) * ∑ a : A, (p a).toReal ^ 2 := by
          simp_rw [sqPotential_toReal, ← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * ∑ a : A, (p a).toReal := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by norm_num)
          rcases pmf_toReal_mem_Icc' p a with ⟨h0, h1⟩; nlinarith
      _ = 1 / 2 := by rw [PMF.sum_toReal_eq_one, mul_one]
  have hpure : |∑ a : A, (sqPotential (PMF.pure a₀ a).toReal).toReal| = 1 / 2 := by
    have ht (a : A) : (sqPotential (PMF.pure a₀ a).toReal).toReal =
        if a = a₀ then 1 / 2 else 0 := by
      rw [sqPotential_toReal]; by_cases h : a = a₀ <;> simp [PMF.pure_apply, h]
    simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ]; norm_num
  have hbd2 (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      |deriv (fun z ↦ (sqPotential z).toReal) x| ≤ 1 := by
    rw [deriv_sqPotential_toReal, abs_of_nonneg hx.1]; exact hx.2
  have hx1 : |deriv (fun z ↦ (sqPotential z).toReal) 1| = 1 := by
    rw [deriv_sqPotential_toReal, abs_one]
  rw [case1BoundConst_eq_of_bounds hbd1 ⟨a₀, hpure⟩ hbd2 hx1]; norm_num

/-- Explicit finite-time termination bound for projected Q-ascent (PQA, `sqPotential`). -/
theorem example_sqPotential_finite_time_termination {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}
    {η : ℝ} (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hseq : IsPMDSeq P r hγ₀ hγ₁ sqPotential η π) :
    ∃ T_ter : ℕ,
      (∀ t ≥ T_ter, π t = π T_ter ∧ IsOptimalPolicy P r hγ₀ hγ₁ (π T_ter)) ∧
      T_ter ≤ Nat.ceil ((4 / suboptGap P r hγ₀ hγ₁ hS) *
          (3 / (η * (1 - γ)) + (1 - γ)⁻¹ ^ 2)) +
        Nat.ceil (4 / (η * suboptGap P r hγ₀ hγ₁ hS)) := by
  have hπ₀ : ∀ s : S, ∀ a : A,
      (π 0 s a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤} := fun _ _ ↦ by
    rw [interior_dom_sqPotential]; exact Set.mem_univ _
  obtain ⟨T_ter, hterm, _, hbound⟩ := case1_finite_time_termination
    isAdmissiblePotential_sqPotential isCase1_sqPotential hη hr hS hπ₀ hseq
  rw [case1BoundConst_sqPotential A, deriv_sqPotential_toReal 0,
    deriv_sqPotential_toReal 1, sub_zero, mul_one] at hbound
  exact ⟨T_ter, hterm, hbound⟩

end Case1Examples

/-! ### 4. Non-$L$-Coercivity of Tsallis Entropy for $1 < q < 2$ -/

section NonLCoercivity

/-- $L$-coercivity on $\Delta(\mathcal{A})$ for a decomposable mirror map
$h(p) = \sum_a \psi(p(a))$: $\frac{1}{L}\|\nabla h(p) - \nabla h(q)\|_2^2 \le
\langle \nabla h(p) - \nabla h(q), p - q \rangle$ for all $p, q \in \Delta(\mathcal{A})$. -/
def IsLCoerciveOnSimplex (A : Type*) [Fintype A] (ψ : ℝ → EReal) (L : ℝ) : Prop :=
  ∀ p q : PMF A,
    (1 / L) * ∑ a : A,
        (deriv (fun z ↦ (ψ z).toReal) (p a).toReal -
          deriv (fun z ↦ (ψ z).toReal) (q a).toReal) ^ 2 ≤
      ∑ a : A,
        (deriv (fun z ↦ (ψ z).toReal) (p a).toReal -
          deriv (fun z ↦ (ψ z).toReal) (q a).toReal) *
          ((p a).toReal - (q a).toReal)

lemma isLCoerciveOnSimplex_def (A : Type*) [Fintype A] (ψ : ℝ → EReal) (L : ℝ) :
    IsLCoerciveOnSimplex A ψ L =
      ∀ p q : PMF A,
        (1 / L) * ∑ a : A,
            (deriv (fun z ↦ (ψ z).toReal) (p a).toReal -
              deriv (fun z ↦ (ψ z).toReal) (q a).toReal) ^ 2 ≤
          ∑ a : A,
            (deriv (fun z ↦ (ψ z).toReal) (p a).toReal -
              deriv (fun z ↦ (ψ z).toReal) (q a).toReal) *
              ((p a).toReal - (q a).toReal) := rfl

/-- When $|\mathcal{A}| \ge 2$ and $1 < q < 2$, `tsallisGt1Potential q` is not $L$-coercive on
$\Delta(\mathcal{A})$ for any $L > 0$. -/
theorem not_exists_isLCoerciveOnSimplex_tsallisGt1Potential {A : Type*} [Fintype A]
    (hcard : 2 ≤ Fintype.card A) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ¬ ∃ L > 0, IsLCoerciveOnSimplex A (tsallisGt1Potential q) L := by
  classical
  rintro ⟨L, hL, hcoer⟩
  obtain ⟨a₀, a₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card A)
  let c : ℝ := q / (q - 1)
  have hc_pos : 0 < c := div_pos (zero_lt_one.trans hq1) (sub_pos.mpr hq1)
  have h2q_pos : 0 < 2 - q := sub_pos.mpr hq2
  let t : ℝ := min (1 / 2 : ℝ) ((c / (4 * L)) ^ (2 - q)⁻¹)
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have h1mt_pos : 0 < 1 - t := by linarith
  let p : PMF A := PMF.pure a₀
  let w : A → ℝ := fun a ↦ if a = a₀ then 1 - t else if a = a₁ then t else 0
  have hw_nn (a : A) : 0 ≤ w a := by dsimp only [w]; split_ifs <;> linarith
  have hw_sum : ∑ a : A, w a = 1 := by
    have hsplit (a : A) : w a = (if a = a₀ then 1 - t else 0) + (if a = a₁ then t else 0) := by
      dsimp only [w]
      by_cases h0 : a = a₀
      · subst h0; simp [hne]
      · by_cases h1 : a = a₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  let qt : PMF A := PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nn a), hw_sum, ENNReal.ofReal_one])
  have hqt_toReal (a : A) : (qt a).toReal = w a := by
    simp only [qt, PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (hw_nn a)
  have hp_toReal (a : A) : (p a).toReal = if a = a₀ then 1 else 0 := by
    by_cases h0 : a = a₀ <;> simp [p, PMF.pure_apply, h0]
  let g' : ℝ → ℝ := deriv (fun z ↦ (tsallisGt1Potential q z).toReal)
  have hg'_0 : g' 0 = 0 := deriv_tsallisGt1Potential_toReal_zero hq1
  have hg'_1 : g' 1 = c := deriv_tsallisGt1Potential_toReal_one hq1
  have hg'_t : g' t = c * t ^ (q - 1) := deriv_tsallisGt1Potential_toReal_of_nonneg hq1 ht_pos.le
  have hg'_1mt : g' (1 - t) = c * (1 - t) ^ (q - 1) :=
    deriv_tsallisGt1Potential_toReal_of_nonneg hq1 h1mt_pos.le
  have hterm_lhs (a : A) :
      (g' (p a).toReal - g' (qt a).toReal) ^ 2 =
        (if a = a₀ then (c - c * (1 - t) ^ (q - 1)) ^ 2 else 0) +
          (if a = a₁ then (c * t ^ (q - 1)) ^ 2 else 0) := by
    rw [hp_toReal, hqt_toReal]; dsimp only [w]
    by_cases h0 : a = a₀
    · subst h0; simp only [↓reduceIte, hne, hg'_1, hg'_1mt]; ring
    · by_cases h1 : a = a₁
      · subst h1; simp only [↓reduceIte, h0, hg'_0, hg'_t]; ring
      · simp only [↓reduceIte, h0, h1]; ring
  have hterm_rhs (a : A) :
      (g' (p a).toReal - g' (qt a).toReal) * ((p a).toReal - (qt a).toReal) =
        (if a = a₀ then (c - c * (1 - t) ^ (q - 1)) * t else 0) +
          (if a = a₁ then c * t ^ q else 0) := by
    rw [hp_toReal, hqt_toReal]; dsimp only [w]
    by_cases h0 : a = a₀
    · subst h0; simp only [↓reduceIte, hne, hg'_1, hg'_1mt]; ring
    · by_cases h1 : a = a₁
      · subst h1; simp only [↓reduceIte, h0, hg'_0, hg'_t]
        rw [zero_sub, zero_sub, neg_mul_neg, mul_assoc, ← Real.rpow_add_one ht_pos.ne',
          sub_add_cancel, zero_add]
      · simp only [↓reduceIte, h0, h1]; ring
  have hlhs_sum : (1 / L) * (c ^ 2 * (t ^ (q - 1)) ^ 2) ≤
      (1 / L) * ∑ a : A, (g' (p a).toReal - g' (qt a).toReal) ^ 2 := by
    simp_rw [hterm_lhs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [sq_nonneg (c - c * (1 - t) ^ (q - 1)),
      show (c * t ^ (q - 1)) ^ 2 = c ^ 2 * (t ^ (q - 1)) ^ 2 by ring]
  have h1mt_pow : 1 - t ≤ (1 - t) ^ (q - 1) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge h1mt_pos (by linarith) (by linarith : q - 1 ≤ 1)
  have ht_sq_le : t ^ 2 ≤ t ^ q := by
    simpa only [show (t : ℝ) ^ (2 : ℕ) = t ^ (2 : ℝ) by norm_cast] using
      Real.rpow_le_rpow_of_exponent_ge ht_pos (ht_le_half.trans (by norm_num)) hq2.le
  have hrhs_sum :
      ∑ a : A, (g' (p a).toReal - g' (qt a).toReal) * ((p a).toReal - (qt a).toReal) ≤
        2 * c * t ^ q := by
    simp_rw [hterm_rhs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hfirst : (c - c * (1 - t) ^ (q - 1)) * t ≤ c * t ^ 2 := by
      have hsub : c - c * (1 - t) ^ (q - 1) ≤ c * t := by
        rw [show c - c * (1 - t) ^ (q - 1) = c * (1 - (1 - t) ^ (q - 1)) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      nlinarith [ht_pos]
    nlinarith
  have ht_2mq : t ^ (2 - q) ≤ c / (4 * L) := by
    have hbase := Real.rpow_le_rpow ht_pos.le (min_le_right _ _) h2q_pos.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h2q_pos.ne', Real.rpow_one] at hbase
  have hpow_sq : (t ^ (q - 1)) ^ 2 = t ^ (2 * (q - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; push_cast; ring
  have hpow_q : t ^ q = t ^ (2 * (q - 1)) * t ^ (2 - q) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hcoeff : 2 * c * t ^ (2 - q) < c ^ 2 / L := by
    have h1 : 2 * c * t ^ (2 - q) ≤ 2 * c * (c / (4 * L)) :=
      mul_le_mul_of_nonneg_left ht_2mq (by positivity)
    have h2 : c ^ 2 / (2 * L) < c ^ 2 / L := by
      rw [div_lt_div_iff₀ (by positivity) hL]; nlinarith [sq_pos_of_pos hc_pos]
    linarith [show 2 * c * (c / (4 * L)) = c ^ 2 / (2 * L) by ring]
  have hstrict : 2 * c * t ^ q < (1 / L) * (c ^ 2 * (t ^ (q - 1)) ^ 2) := by
    rw [hpow_q, hpow_sq]
    calc 2 * c * (t ^ (2 * (q - 1)) * t ^ (2 - q))
        = (2 * c * t ^ (2 - q)) * t ^ (2 * (q - 1)) := by ring
      _ < (c ^ 2 / L) * t ^ (2 * (q - 1)) :=
          mul_lt_mul_of_pos_right hcoeff (Real.rpow_pos_of_pos ht_pos _)
      _ = (1 / L) * (c ^ 2 * t ^ (2 * (q - 1))) := by ring
  linarith [hcoer p qt]

end NonLCoercivity

/-! ### 5. Two-Armed Bandit MDP Sharpness for PQA & Intended-Domain Non-Vacuity -/

section TwoArmedBandit

/-- Deterministic transition kernel on a single state `Unit` and two actions `Bool`. -/
def twoArmedP : Unit → Bool → PMF Unit := fun _ _ ↦ PMF.pure ()

/-- Reward function on the two-armed bandit assigning reward $c$ to `true` and $0$ to `false`. -/
def twoArmedR (c : ℝ) : Unit → Bool → ℝ := fun _ a ↦ if a then c else 0

lemma twoArmedR_mem_Icc {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (s : Unit) (a : Bool) :
    twoArmedR c s a ∈ Set.Icc (0 : ℝ) 1 := by
  cases a <;> simp [twoArmedR, hc0, hc1]

lemma twoArmed_policyActionVal (c : ℝ) (π : Unit → PMF Bool) (s : Unit) (a : Bool) :
    policyActionVal twoArmedP (twoArmedR c) le_rfl zero_lt_one π s a = twoArmedR c s a := by
  rw [policyActionVal_def, bellmanActionVal_zero_discount]

lemma twoArmed_optActionVal (c : ℝ) (s : Unit) (a : Bool) :
    optActionVal twoArmedP (twoArmedR c) le_rfl zero_lt_one s a = twoArmedR c s a := by
  rw [optActionVal_def, bellmanActionVal_zero_discount]

lemma twoArmed_optValue {c : ℝ} (hc : 0 ≤ c) (s : Unit) :
    optValue twoArmedP (twoArmedR c) le_rfl zero_lt_one s = c := by
  rw [optValue_eq_sup'_optActionVal]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_) ?_
  · rw [twoArmed_optActionVal]; cases a <;> simp [twoArmedR, hc]
  · simp [twoArmed_optActionVal, twoArmedR]

lemma twoArmed_optActionSet {c : ℝ} (hc : 0 < c) (s : Unit) :
    optActionSet twoArmedP (twoArmedR c) le_rfl zero_lt_one s = {true} := by
  ext a; rw [mem_optActionSet_iff, twoArmed_optActionVal, twoArmed_optValue hc.le]
  cases a <;> simp [twoArmedR, hc.ne]

lemma twoArmed_nontrivialStates_nonempty {c : ℝ} (hc : 0 < c) :
    (nontrivialStates twoArmedP (twoArmedR c) le_rfl zero_lt_one).Nonempty := by
  refine ⟨(), (mem_nontrivialStates_iff _ _ _ _).mpr ?_⟩
  rw [twoArmed_optActionSet hc]; intro heq
  have hmem : false ∈ ({true} : Finset Bool) := heq ▸ Finset.mem_univ false
  simp at hmem

/-- The suboptimality gap of the two-armed bandit with reward $c > 0$ on `true` is $\Delta = c$. -/
theorem twoArmed_suboptGap {c : ℝ} (hc : 0 < c) :
    suboptGap twoArmedP (twoArmedR c) le_rfl zero_lt_one (twoArmed_nontrivialStates_nonempty hc) =
      c := by
  have hsub (s : Unit) :
      suboptActionSet twoArmedP (twoArmedR c) le_rfl zero_lt_one s = {false} := by
    ext a; rw [mem_suboptActionSet_iff, twoArmed_optActionSet hc]; cases a <;> simp
  have hgap_at (s : Unit) :
      suboptGapAt twoArmedP (twoArmedR c) le_rfl zero_lt_one s = c := by
    have hne : (suboptActionSet twoArmedP (twoArmedR c) le_rfl zero_lt_one s).Nonempty := by
      rw [hsub]; exact ⟨false, Finset.mem_singleton_self _⟩
    rw [suboptGapAt_def, dite_eq_left_of_eq_true (eq_true hne)]
    obtain ⟨a', ha', hmax⟩ := Finset.exists_mem_eq_sup' hne
      (fun a ↦ optActionVal twoArmedP (twoArmedR c) le_rfl zero_lt_one s a)
    rw [hsub, Finset.mem_singleton] at ha'; subst ha'
    rw [hmax, twoArmed_optValue hc.le, twoArmed_optActionVal]; simp [twoArmedR]
  rw [suboptGap_def]
  obtain ⟨s, _, hmin⟩ := Finset.exists_mem_eq_inf' (twoArmed_nontrivialStates_nonempty hc)
    (suboptGapAt twoArmedP (twoArmedR c) le_rfl zero_lt_one)
  rw [hmin, hgap_at]

lemma twoArmed_isOptimalPolicy_iff {c : ℝ} (hc : 0 < c) (π : Unit → PMF Bool) :
    IsOptimalPolicy twoArmedP (twoArmedR c) le_rfl zero_lt_one π ↔ (π () false).toReal = 0 := by
  rw [isOptimalPolicy_iff_subopt_eq_zero]
  refine ⟨fun h ↦ h () false (by rw [twoArmed_optActionSet hc]; simp), fun h0 s a ha ↦ ?_⟩
  rw [twoArmed_optActionSet hc, Finset.mem_singleton] at ha
  cases s; cases a <;> [exact h0; exact absurd rfl ha]

/-- Closed-form single-step PQA update on the two-armed bandit. -/
theorem twoArmed_pmdStep_sqPotential {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (q : PMF Bool)
    (hq : ∀ a : Bool, (q a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤}) :
    (pmdStep isAdmissiblePotential_sqPotential η (twoArmedR c ()) q hq true).toReal =
        min 1 ((q true).toReal + η * c / 2) ∧
      (pmdStep isAdmissiblePotential_sqPotential η (twoArmedR c ()) q hq false).toReal =
        max 0 ((q false).toReal - η * c / 2) := by
  let x : ℝ := (q true).toReal
  let y : ℝ := (q false).toReal
  have hxy : x + y = 1 := by have hs := PMF.sum_toReal_eq_one q; rwa [Fintype.sum_bool] at hs
  let pt : ℝ := min 1 (x + η * c / 2)
  let pf : ℝ := max 0 (y - η * c / 2)
  have hpt_nn : 0 ≤ pt := le_min zero_le_one (add_nonneg ENNReal.toReal_nonneg (by positivity))
  have hpf_nn : 0 ≤ pf := le_max_left _ _
  have hpt_add_pf : pt + pf = 1 := by
    dsimp only [pt, pf]
    rcases le_total 1 (x + η * c / 2) with h1 | h1
    · rw [min_eq_left h1, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h1, max_eq_right (by linarith)]; linarith
  let pStar : PMF Bool := PMF.ofFintype (fun a ↦ ENNReal.ofReal (if a then pt else pf)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by cases a <;> simp [hpt_nn, hpf_nn]),
      Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, hpt_add_pf, ENNReal.ofReal_one])
  have hpStar_t : (pStar true).toReal = pt := by
    simp only [pStar, PMF.ofFintype_apply, ↓reduceIte]; exact ENNReal.toReal_ofReal hpt_nn
  have hpStar_f : (pStar false).toReal = pf := by
    simp only [pStar, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
    exact ENNReal.toReal_ofReal hpf_nn
  have hproj_eq (p : PMF Bool) :
      ∑ a : Bool, ((p a).toReal - ((q a).toReal + η * twoArmedR c () a)) ^ 2 =
        2 * ((p true).toReal - (x + η * c / 2)) ^ 2 + (η * c) ^ 2 / 2 := by
    have hsum_p : (p true).toReal + (p false).toReal = 1 := by
      have hs := PMF.sum_toReal_eq_one p; rwa [Fintype.sum_bool] at hs
    rw [Fintype.sum_bool]
    change ((p true).toReal - (x + η * c)) ^ 2 + ((p false).toReal - (y + η * 0)) ^ 2 = _
    rw [show (p false).toReal = 1 - (p true).toReal by linarith, show y = 1 - x by linarith]; ring
  have hmin (p : PMF Bool) :
      ∑ a : Bool, ((pStar a).toReal - ((q a).toReal + η * twoArmedR c () a)) ^ 2 ≤
        ∑ a : Bool, ((p a).toReal - ((q a).toReal + η * twoArmedR c () a)) ^ 2 := by
    rw [hproj_eq pStar, hproj_eq p, hpStar_t]
    have hp_le1 : (p true).toReal ≤ 1 := (pmf_toReal_mem_Icc' p true).2
    have hsq : (pt - (x + η * c / 2)) ^ 2 ≤ ((p true).toReal - (x + η * c / 2)) ^ 2 := by
      dsimp only [pt]
      rcases le_total 1 (x + η * c / 2) with h1 | h1
      · rw [min_eq_left h1]; nlinarith
      · rw [min_eq_right h1, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
    linarith
  rw [← pmdStep_sqPotential_proj_unique η (twoArmedR c ()) q hq hmin]
  exact ⟨hpStar_t, hpStar_f⟩

/-- Explicit closed-form PQA trajectory on the two-armed bandit for any `IsPMDSeq`. -/
theorem twoArmed_isPMDSeq_sqPotential {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    {π : ℕ → Unit → PMF Bool} (hseq : IsPMDSeq twoArmedP (twoArmedR c) le_rfl zero_lt_one
      sqPotential η π) (k : ℕ) :
    (π k () true).toReal = min 1 ((π 0 () true).toReal + (k : ℝ) * (η * c / 2)) ∧
      (π k () false).toReal = max 0 ((π 0 () false).toReal - (k : ℝ) * (η * c / 2)) := by
  have hδ : 0 ≤ η * c / 2 := by positivity
  induction k with
  | zero =>
    have ht1 : (π 0 () true).toReal ≤ 1 := (pmf_toReal_mem_Icc' (π 0 ()) true).2
    simp [min_eq_right ht1]
  | succ k ih =>
    have hπ₀ : ∀ s : Unit, ∀ a : Bool,
        (π 0 s a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤} := fun _ _ ↦ by
      rw [interior_dom_sqPotential]; exact Set.mem_univ _
    have hk := hseq.mem_interior isAdmissiblePotential_sqPotential hπ₀ k
    have hnext := eq_pmdNext_of_isPMDStep twoArmedP (twoArmedR c) le_rfl zero_lt_one
      isAdmissiblePotential_sqPotential η (π k) (π (k + 1)) hk (hseq k)
    have hstep_eq : π (k + 1) () =
        pmdStep isAdmissiblePotential_sqPotential η (twoArmedR c ()) (π k ()) (hk ()) := by
      have h1 : π (k + 1) () = pmdStep isAdmissiblePotential_sqPotential η
          (policyActionVal twoArmedP (twoArmedR c) le_rfl zero_lt_one (π k) ())
          (π k ()) (hk ()) := congr_fun hnext ()
      rw [h1]; congr 1; ext a; exact twoArmed_policyActionVal c (π k) () a
    obtain ⟨ht, hf⟩ := twoArmed_pmdStep_sqPotential hc hη (π k ()) (hk ())
    rw [← hstep_eq] at ht hf
    rw [ht, hf, ih.1, ih.2, show ((k + 1 : ℕ) : ℝ) * (η * c / 2) =
      (k : ℝ) * (η * c / 2) + η * c / 2 by push_cast; ring]
    constructor
    · rcases le_total 1 ((π 0 () true).toReal + (k : ℝ) * (η * c / 2)) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by linarith), min_eq_left (by linarith)]
      · rw [min_eq_right h1]; ring_nf
    · rcases le_total 0 ((π 0 () false).toReal - (k : ℝ) * (η * c / 2)) with h0 | h0
      · rw [max_eq_right h0]; ring_nf
      · rw [max_eq_left h0, max_eq_left (by linarith), max_eq_left (by linarith)]

/-- Explicit closed-form `pmdSeq` trajectory for PQA on the two-armed bandit. -/
theorem twoArmed_pmdSeq_sqPotential {c η : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η)
    (π₀ : Unit → PMF Bool)
    (hπ₀ : ∀ s : Unit, ∀ a : Bool, (π₀ s a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤})
    (k : ℕ) :
    (pmdSeq twoArmedP (twoArmedR c) le_rfl zero_lt_one
        isAdmissiblePotential_sqPotential η π₀ hπ₀ k () true).toReal =
        min 1 ((π₀ () true).toReal + (k : ℝ) * (η * c / 2)) ∧
      (pmdSeq twoArmedP (twoArmedR c) le_rfl zero_lt_one
        isAdmissiblePotential_sqPotential η π₀ hπ₀ k () false).toReal =
        max 0 ((π₀ () false).toReal - (k : ℝ) * (η * c / 2)) :=
  twoArmed_isPMDSeq_sqPotential hc hη (isPMDSeq_pmdSeq twoArmedP (twoArmedR c) le_rfl zero_lt_one
    isAdmissiblePotential_sqPotential η π₀ hπ₀) k

/-- Exact termination time sharpness for PQA on the two-armed bandit:
$T_{\mathrm{ter}} = \lceil 2 \pi_0(\mathrm{false}) / (\eta c) \rceil$ is both sufficient and
strictly necessary (the smallest optimal iteration). -/
theorem twoArmed_pqa_exact_termination {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    {π : ℕ → Unit → PMF Bool} (hseq : IsPMDSeq twoArmedP (twoArmedR c) le_rfl zero_lt_one
      sqPotential η π) :
    let T_ter : ℕ := Nat.ceil (2 * (π 0 () false).toReal / (η * c))
    (∀ k : ℕ, IsOptimalPolicy twoArmedP (twoArmedR c) le_rfl zero_lt_one (π k) ↔ T_ter ≤ k) ∧
      (∀ t ≥ T_ter, π t = π T_ter ∧
        IsOptimalPolicy twoArmedP (twoArmedR c) le_rfl zero_lt_one (π T_ter)) ∧
      (∀ k < T_ter, ¬ IsOptimalPolicy twoArmedP (twoArmedR c) le_rfl zero_lt_one (π k)) ∧
      (0 < (π 0 () false).toReal →
        0 < T_ter ∧ ¬ IsOptimalPolicy twoArmedP (twoArmedR c) le_rfl zero_lt_one
          (π (T_ter - 1))) := by
  intro T_ter
  have hopt_iff (k : ℕ) :
      IsOptimalPolicy twoArmedP (twoArmedR c) le_rfl zero_lt_one (π k) ↔ T_ter ≤ k := by
    rw [twoArmed_isOptimalPolicy_iff hc, (twoArmed_isPMDSeq_sqPotential hc.le hη.le hseq k).2,
      max_eq_left_iff]
    have h2 : (π 0 () false).toReal - (k : ℝ) * (η * c / 2) ≤ 0 ↔
        2 * (π 0 () false).toReal / (η * c) ≤ (k : ℝ) := by
      rw [sub_nonpos, div_le_iff₀ (mul_pos hη hc)]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [h2, Nat.ceil_le]
  refine ⟨hopt_iff, fun t ht ↦ ?_, fun k hk ↦ by rw [hopt_iff]; omega, fun hy0 ↦ ?_⟩
  · have hoptT := (hopt_iff T_ter).mpr le_rfl
    have hft := (twoArmed_isOptimalPolicy_iff hc _).mp ((hopt_iff t).mpr ht)
    have hfT := (twoArmed_isOptimalPolicy_iff hc _).mp hoptT
    refine ⟨?_, hoptT⟩
    ext s a; cases s
    have hs1 : (π t () true).toReal + (π t () false).toReal = 1 := by
      have hs := PMF.sum_toReal_eq_one (π t ()); rwa [Fintype.sum_bool] at hs
    have hs2 : (π T_ter () true).toReal + (π T_ter () false).toReal = 1 := by
      have hs := PMF.sum_toReal_eq_one (π T_ter ()); rwa [Fintype.sum_bool] at hs
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      (by cases a <;> linarith)
  · have hpos : 0 < T_ter := Nat.ceil_pos.mpr (div_pos (mul_pos (by norm_num) hy0) (mul_pos hη hc))
    exact ⟨hpos, (hopt_iff (T_ter - 1)).not.mpr (by omega)⟩

/-- Uniform initial distribution $(1/2, 1/2)$ on `Bool`. -/
def uniformBoolPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

lemma uniformBoolPMF_toReal (a : Bool) : (uniformBoolPMF a).toReal = 1 / 2 := by
  simp [uniformBoolPMF, PMF.ofFintype_apply]

/-- Intended-domain non-vacuity witness for Case 1 (`sqPotential`) on the two-armed bandit. -/
theorem case1_nonvacuity_witness_sqPotential :
    ∃ T_ter : ℕ,
      let π := pmdSeq twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one
        isAdmissiblePotential_sqPotential 1 (fun _ ↦ uniformBoolPMF)
        (fun _ _ ↦ by rw [interior_dom_sqPotential]; exact Set.mem_univ _)
      (∀ t ≥ T_ter, π t = π T_ter ∧
        IsOptimalPolicy twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one (π T_ter)) := by
  have hπ₀ : ∀ _ : Unit, ∀ a : Bool,
      (uniformBoolPMF a).toReal ∈ interior {x : ℝ | sqPotential x ≠ ⊤} := fun _ _ ↦ by
    rw [interior_dom_sqPotential]; exact Set.mem_univ _
  obtain ⟨T_ter, hterm, _, _⟩ := case1_finite_time_termination
    isAdmissiblePotential_sqPotential isCase1_sqPotential zero_lt_one
    (twoArmedR_mem_Icc (by norm_num) (by norm_num))
    (twoArmed_nontrivialStates_nonempty (by norm_num : (0 : ℝ) < 1 / 2)) hπ₀
    (isPMDSeq_pmdSeq twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one
      isAdmissiblePotential_sqPotential 1 (fun _ ↦ uniformBoolPMF) hπ₀)
  exact ⟨T_ter, hterm⟩

/-- Intended-domain non-vacuity witness for Case 1 (`tsallisGt1Potential q`) on the two-armed
bandit. -/
theorem case1_nonvacuity_witness_tsallisGt1Potential {q : ℝ} (hq : 1 < q) :
    ∃ T_ter : ℕ,
      let π := pmdSeq twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one
        (isAdmissiblePotential_tsallisGt1Potential hq) 1 (fun _ ↦ uniformBoolPMF)
        (fun _ _ ↦ by rw [interior_dom_tsallisGt1Potential]; exact Set.mem_univ _)
      (∀ t ≥ T_ter, π t = π T_ter ∧
        IsOptimalPolicy twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one (π T_ter)) := by
  have hπ₀ : ∀ _ : Unit, ∀ a : Bool,
      (uniformBoolPMF a).toReal ∈ interior {x : ℝ | tsallisGt1Potential q x ≠ ⊤} :=
    fun _ _ ↦ by rw [interior_dom_tsallisGt1Potential]; exact Set.mem_univ _
  obtain ⟨T_ter, hterm, _, _⟩ := case1_finite_time_termination
    (isAdmissiblePotential_tsallisGt1Potential hq) (isCase1_tsallisGt1Potential q) zero_lt_one
    (twoArmedR_mem_Icc (by norm_num) (by norm_num))
    (twoArmed_nontrivialStates_nonempty (by norm_num : (0 : ℝ) < 1 / 2)) hπ₀
    (isPMDSeq_pmdSeq twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one
      (isAdmissiblePotential_tsallisGt1Potential hq) 1 (fun _ ↦ uniformBoolPMF) hπ₀)
  exact ⟨T_ter, hterm⟩

/-- Intended-domain non-vacuity witness for Case 2 (`shannonPotential`) on the two-armed
bandit with interior initial policy $(1/2, 1/2)$. -/
theorem case2_nonvacuity_witness_shannonPotential :
    ∃ πInf : Unit → PMF Bool,
      let π := pmdSeq twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one
        isAdmissiblePotential_shannonPotential 1 (fun _ ↦ uniformBoolPMF)
        (fun _ a ↦ by
          rw [interior_dom_shannonPotential, Set.mem_Ioi, uniformBoolPMF_toReal]; norm_num)
      IsOptimalPolicy twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one πInf ∧
        (∀ s : Unit, ∀ a : Bool,
          Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal)) := by
  have hπ₀ : ∀ _ : Unit, ∀ a : Bool,
      (uniformBoolPMF a).toReal ∈ interior {x : ℝ | shannonPotential x ≠ ⊤} := fun _ a ↦ by
    rw [interior_dom_shannonPotential, Set.mem_Ioi, uniformBoolPMF_toReal]; norm_num
  obtain ⟨πInf, hopt, hlim, _⟩ := case2_policy_convergence
    isAdmissiblePotential_shannonPotential isCase2_shannonPotential zero_lt_one
    (twoArmedR_mem_Icc (by norm_num) (by norm_num)) hπ₀
    (isPMDSeq_pmdSeq twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one
      isAdmissiblePotential_shannonPotential 1 (fun _ ↦ uniformBoolPMF) hπ₀)
  exact ⟨πInf, hopt, hlim⟩

/-- Intended-domain non-vacuity witness for Case 2 (`tsallisLt1Potential q`) on the two-armed
bandit with interior initial policy $(1/2, 1/2)$. -/
theorem case2_nonvacuity_witness_tsallisLt1Potential {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ πInf : Unit → PMF Bool,
      let π := pmdSeq twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one
        (isAdmissiblePotential_tsallisLt1Potential hq0 hq1) 1 (fun _ ↦ uniformBoolPMF)
        (fun _ a ↦ by
          rw [interior_dom_tsallisLt1Potential, Set.mem_Ioi, uniformBoolPMF_toReal]; norm_num)
      IsOptimalPolicy twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one πInf ∧
        (∀ s : Unit, ∀ a : Bool,
          Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal)) := by
  have hπ₀ : ∀ _ : Unit, ∀ a : Bool,
      (uniformBoolPMF a).toReal ∈ interior {x : ℝ | tsallisLt1Potential q x ≠ ⊤} := fun _ a ↦ by
    rw [interior_dom_tsallisLt1Potential, Set.mem_Ioi, uniformBoolPMF_toReal]; norm_num
  obtain ⟨πInf, hopt, hlim, _⟩ := case2_policy_convergence
    (isAdmissiblePotential_tsallisLt1Potential hq0 hq1) (isCase2_tsallisLt1Potential q) zero_lt_one
    (twoArmedR_mem_Icc (by norm_num) (by norm_num)) hπ₀
    (isPMDSeq_pmdSeq twoArmedP (twoArmedR (1 / 2)) le_rfl zero_lt_one
      (isAdmissiblePotential_tsallisLt1Potential hq0 hq1) 1 (fun _ ↦ uniformBoolPMF) hπ₀)
  exact ⟨πInf, hopt, hlim⟩

end TwoArmedBandit

/-! ### 6. Case 2 Example 3.10: Negative Shannon Entropy (Softmax NPG) -/

section ExampleShannon

private lemma phiInv_shannonPotential_of_mem_image {y : ℝ}
    (hy : y ∈ phiFun shannonPotential '' Set.Ioo (0 : ℝ) 1) :
    phiInv shannonPotential y = Real.exp (-y) := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [phiFun_shannonPotential_eq hx.1]
  exact phiInv_shannonPotential_eq (neg_pos.mpr (Real.log_neg hx.1 hx.2))

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

/-- Local exponential upper and lower value-error bounds for softmax NPG (`shannonPotential`). -/
theorem example_shannon_local_value_bounds {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | shannonPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ shannonPotential η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ T₁ T₂ : ℕ, ∃ C₁ C₂ : ℝ,
      (∀ k ≥ T₁, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
        (Fintype.card A : ℝ) *
          Real.exp (-((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ)) + C₁)) ∧
      (∀ k ≥ T₁, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
          Real.exp (-((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ)) + C₁)) ∧
      (∀ k ≥ T₂, suboptGap P r hγ₀ hγ₁ hS *
          Real.exp (-((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ)) + C₂) ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  obtain ⟨T₁, T₂, C₁, C₂, _, _, himg₁, hprob₁, hval₁, himg₂, hlow₂⟩ :=
    case2_local_value_bounds isAdmissiblePotential_shannonPotential isCase2_shannonPotential
      hη hr hS hπ₀ hseq hσ
  refine ⟨T₁, T₂, C₁, C₂, fun k hk s ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h := hprob₁ k hk s
    rwa [phiInv_shannonPotential_of_mem_image (himg₁ k hk),
      show -((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁) =
        -((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ)) + C₁ by ring] at h
  · have h := hval₁ k hk
    rwa [phiInv_shannonPotential_of_mem_image (himg₁ k hk),
      show -((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁) =
        -((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ)) + C₁ by ring] at h
  · have h := hlow₂ k hk
    rwa [phiInv_shannonPotential_of_mem_image (himg₂ k hk),
      show -((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) - C₂) =
        -((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ)) + C₂ by ring] at h

/-- Value-error summability and asymptotic policy convergence for softmax NPG. -/
theorem example_shannon_policy_convergence {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | shannonPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ shannonPotential η π) :
    Summable (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) ∧
      ∃ πInf : S → PMF A,
        IsOptimalPolicy P r hγ₀ hγ₁ πInf ∧
        (∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal)) ∧
        (∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0) ∧
        (∀ s ∈ statesEq1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
          (πInf s aStar).toReal = 1) ∧
        (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
          0 < (πInf s aStar).toReal) := by
  have hsum := case2_summable_value_error isAdmissiblePotential_shannonPotential
    isCase2_shannonPotential hη hr hπ₀ hseq
  obtain ⟨πInf, hopt, hlim, hsub0, heq1, hgt1⟩ :=
    case2_policy_convergence isAdmissiblePotential_shannonPotential isCase2_shannonPotential
      hη hr hπ₀ hseq
  exact ⟨hsum, πInf, hopt, hlim, hsub0, heq1, fun s hs aStar haStar ↦
    (mem_interior_shannonPotential_iff _).mp (hgt1 s hs aStar haStar)⟩

/-- Unified local exponential policy convergence rate across all states $s \in \mathcal{S}$ for
softmax NPG (`shannonPotential`). -/
theorem example_shannon_policy_rate {η : ℝ} (hη : 0 < η)
    (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | shannonPotential x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ shannonPotential η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ T : ℕ, ∃ C > 0, ∀ k ≥ T, ∀ s : S,
      ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
        C * Real.exp (-((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ))) := by
  classical
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  set rate : ℝ := η * (Δ - 2 * σ)
  have hrate_pos : 0 < rate := mul_pos hη (by linarith [hσ.2])
  obtain ⟨T₁, C₁, _, himg₁, hprob₁, hval₁, heq1, hgt1⟩ :=
    case2_policy_convergence_rate isAdmissiblePotential_shannonPotential
      isCase2_shannonPotential contDiffOn_shannonPotential deriv2_shannonPotential_pos
      hη hr hS hπ₀ hseq hlim hσ
  have hsum := case2_summable_value_error isAdmissiblePotential_shannonPotential
    isCase2_shannonPotential hη hr hπ₀ hseq
  let M : ℝ := (Fintype.card A : ℝ) * Real.exp C₁
  have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Real.exp_pos _)
  let MV : ℝ := ((Fintype.card A : ℝ) / (1 - γ) ^ 2) * Real.exp C₁
  have hprob_exp (k : ℕ) (hk : T₁ ≤ k) (s : S) :
      suboptProb P r hγ₀ hγ₁ (π k) s ≤ M * Real.exp (-((k : ℝ) * rate)) := by
    have h := hprob₁ k hk s
    rw [phiInv_shannonPotential_of_mem_image (himg₁ k hk),
      show -((k : ℝ) * η * (Δ - 2 * σ) - C₁) = -((k : ℝ) * rate) + C₁ by
        dsimp only [rate]; ring,
      Real.exp_add] at h
    exact h.trans_eq (by dsimp only [M]; ring)
  have htail_exp (k : ℕ) (hk : T₁ ≤ k) :
      ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
        (MV / (1 - Real.exp (-rate))) * Real.exp (-((k : ℝ) * rate)) := by
    have hsum_k : Summable
        (fun t : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) :=
      ((summable_nat_add_iff k).mpr hsum).congr fun t ↦ by rw [add_comm k t]
    have hlt1 : Real.exp (-rate) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hrate_pos)
    have hterm_le (t : ℕ) :
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
          (MV * Real.exp (-((k : ℝ) * rate))) * (Real.exp (-rate)) ^ t := by
      have h := hval₁ (k + t) (by omega)
      rw [phiInv_shannonPotential_of_mem_image (himg₁ (k + t) (by omega))] at h
      have hexp : Real.exp (-(((k + t : ℕ) : ℝ) * η * (Δ - 2 * σ) - C₁)) =
          Real.exp C₁ * Real.exp (-((k : ℝ) * rate)) * (Real.exp (-rate)) ^ t := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [rate]; push_cast; ring
      rw [hexp] at h; exact h.trans_eq (by dsimp only [MV]; ring)
    calc ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖
        ≤ ∑' t : ℕ, (MV * Real.exp (-((k : ℝ) * rate))) * (Real.exp (-rate)) ^ t :=
          hsum_k.tsum_le_tsum hterm_le
            ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt1).mul_left _)
      _ = (MV * Real.exp (-((k : ℝ) * rate))) * ∑' t : ℕ, (Real.exp (-rate)) ^ t := tsum_mul_left
      _ = (MV / (1 - Real.exp (-rate))) * Real.exp (-((k : ℝ) * rate)) := by
          rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1, div_eq_mul_inv]; ring
  have hgt_rate : ∀ s : S, ∃ Ts : ℕ, ∃ Cs > 0, T₁ ≤ Ts ∧ ∀ k ≥ Ts,
      s ∈ statesGt1 P r hγ₀ hγ₁ →
        ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤ Cs * Real.exp (-((k : ℝ) * rate)) := by
    intro s
    by_cases hs : s ∈ statesGt1 P r hγ₀ hγ₁
    · obtain ⟨Us, hUs, Ls, hLs, T₃, hT₁₃, hbd⟩ := hgt1 s hs
      let Cs : ℝ := (Us / Ls) * M + (2 * η * Us / Ls ^ 2) * (MV / (1 - Real.exp (-rate)))
      have h1me_pos : 0 < 1 - Real.exp (-rate) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hrate_pos))
      have hMV_nn : 0 ≤ MV := by positivity [sub_pos.mpr hγ₁]
      refine ⟨T₃, Cs, by positivity, hT₁₃, fun k hk _ ↦ ?_⟩
      have hk1 : T₁ ≤ k := hT₁₃.trans hk
      have hb1 : (Us / Ls) * suboptProb P r hγ₀ hγ₁ (π k) s ≤
          (Us / Ls) * (M * Real.exp (-((k : ℝ) * rate))) :=
        mul_le_mul_of_nonneg_left (hprob_exp k hk1 s) (by positivity)
      have hb2 : (2 * η * Us / Ls ^ 2) *
          ∑' t : ℕ, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
          (2 * η * Us / Ls ^ 2) * ((MV / (1 - Real.exp (-rate))) * Real.exp (-((k : ℝ) * rate))) :=
        mul_le_mul_of_nonneg_left (htail_exp k hk1) (by positivity)
      exact (hbd k hk).trans ((add_le_add hb1 hb2).trans_eq (by dsimp only [Cs]; ring))
    · exact ⟨T₁, 1, zero_lt_one, le_rfl, fun _ _ h ↦ absurd h hs⟩
  choose Ts Cs _ _ hgt_bd using hgt_rate
  let T : ℕ := max T₁ (Finset.univ.sup Ts)
  let C : ℝ := max M (Finset.univ.sup' ⟨Classical.choose hS, Finset.mem_univ _⟩ Cs)
  refine ⟨T, C, lt_of_lt_of_le hM_pos (le_max_left _ _), fun k hk s ↦ ?_⟩
  rw [mul_assoc (k : ℝ) η (Δ - 2 * σ)]
  have hk1 : T₁ ≤ k := (le_max_left _ _).trans hk
  have hexp_nn : 0 ≤ Real.exp (-((k : ℝ) * rate)) := (Real.exp_pos _).le
  rcases mem_statesEq1_or_statesGt1 P r hγ₀ hγ₁ s with hs1 | hsgt1
  · exact ((heq1 k hk1 s hs1).1.trans (hprob_exp k hk1 s)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp_nn)
  · exact (hgt_bd s k (((Finset.le_sup (Finset.mem_univ s)).trans (le_max_right _ _)).trans hk)
      hsgt1).trans (mul_le_mul_of_nonneg_right
        ((Finset.le_sup' Cs (Finset.mem_univ s)).trans (le_max_right _ _)) hexp_nn)

end ExampleShannon

/-! ### 7. Case 2 Example 3.11: Tsallis Entropy ($0 < q < 1$) -/

section ExampleTsallisLt1

private lemma mem_interior_tsallisLt1Potential_iff (q x : ℝ) :
    x ∈ interior {z : ℝ | tsallisLt1Potential q z ≠ ⊤} ↔ 0 < x := by
  rw [interior_dom_tsallisLt1Potential, Set.mem_Ioi]

private lemma phiInv_tsallisLt1Potential_of_mem_image {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {y : ℝ}
    (hy : y ∈ phiFun (tsallisLt1Potential q) '' Set.Ioo (0 : ℝ) 1) :
    phiInv (tsallisLt1Potential q) y = (q / ((1 - q) * y)) ^ (1 - q)⁻¹ := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [phiFun_tsallisLt1Potential_eq q hx.1]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hpow : 1 < x ^ (q - 1) := by
    rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg hx.1.le,
      one_lt_inv₀ (Real.rpow_pos_of_pos hx.1 _)]
    exact Real.rpow_lt_one hx.1.le hx.2 h1q
  exact phiInv_tsallisLt1Potential_eq hq0 hq1 (lt_mul_of_one_lt_right (div_pos hq0 h1q) hpow)

private lemma tsallisLt1_inv_tail_upper {q a C b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < b) (hba : b ≤ a - C) :
    (q / ((1 - q) * (a - C))) ^ (1 - q)⁻¹ ≤
      (q / (1 - q)) ^ (1 - q)⁻¹ * b ^ (-(1 - q)⁻¹) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have haC : 0 < a - C := lt_of_lt_of_le hb hba
  have harg : q / ((1 - q) * (a - C)) ≤ (q / (1 - q)) * b⁻¹ := by
    rw [show (q / (1 - q)) * b⁻¹ = q / ((1 - q) * b) by field_simp [h1q.ne', hb.ne']]; gcongr
  calc (q / ((1 - q) * (a - C))) ^ (1 - q)⁻¹
      ≤ ((q / (1 - q)) * b⁻¹) ^ (1 - q)⁻¹ :=
        Real.rpow_le_rpow (by positivity) harg (inv_nonneg.mpr h1q.le)
    _ = (q / (1 - q)) ^ (1 - q)⁻¹ * b ^ (-(1 - q)⁻¹) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hb.le,
          ← Real.rpow_neg hb.le]

private lemma tsallisLt1_shifted_inv_le {q C r : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hr : 0 < r) (hle : 2 * C ≤ r) :
    (q / ((1 - q) * (r - C))) ^ (1 - q)⁻¹ ≤
      (2 * q / (1 - q)) ^ (1 - q)⁻¹ * r ^ (-(1 - q)⁻¹) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hrpow := tsallisLt1_inv_tail_upper hq0 hq1 (by positivity)
    (by linarith : (1 / 2 : ℝ) * r ≤ r - C)
  have htwo : ((1 / 2 : ℝ) * r) ^ (-(1 - q)⁻¹) = (2 : ℝ) ^ (1 - q)⁻¹ * r ^ (-(1 - q)⁻¹) := by
    rw [show (1 / 2 : ℝ) * r = (2 : ℝ)⁻¹ * r by ring,
      Real.mul_rpow (by positivity) hr.le, Real.rpow_neg (by norm_num),
      Real.inv_rpow (by norm_num), inv_inv]
  have hq2 : (q / (1 - q)) ^ (1 - q)⁻¹ * (2 : ℝ) ^ (1 - q)⁻¹ = (2 * q / (1 - q)) ^ (1 - q)⁻¹ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
  calc (q / ((1 - q) * (r - C))) ^ (1 - q)⁻¹
      ≤ (q / (1 - q)) ^ (1 - q)⁻¹ * ((1 / 2 : ℝ) * r) ^ (-(1 - q)⁻¹) := hrpow
    _ = ((q / (1 - q)) ^ (1 - q)⁻¹ * (2 : ℝ) ^ (1 - q)⁻¹) * r ^ (-(1 - q)⁻¹) := by
        rw [htwo, mul_assoc]
    _ = (2 * q / (1 - q)) ^ (1 - q)⁻¹ * r ^ (-(1 - q)⁻¹) := by rw [hq2]

private lemma tsum_rpow_neg_le_integral {b a p : ℝ} (hb : 0 < b) (ha : 0 < a) (hp : 1 < p) :
    Summable (fun t : ℕ ↦ (b + a * ((t : ℝ) + 1)) ^ (-p)) ∧
      ∑' t : ℕ, (b + a * ((t : ℝ) + 1)) ^ (-p) ≤ (a * (p - 1))⁻¹ * b ^ (-(p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hint (lo hi : ℝ) (hlo : 0 ≤ lo) (hle : lo ≤ hi) :
      IntervalIntegrable (fun u : ℝ ↦ (b + a * u) ^ (-p)) MeasureTheory.volume lo hi := by
    refine ((by fun_prop : ContinuousOn (fun u : ℝ ↦ b + a * u) (Set.uIcc lo hi)).rpow_const
      fun u hu ↦ Or.inl (ne_of_gt ?_)).intervalIntegrable
    rw [Set.uIcc_of_le hle] at hu; nlinarith [hu.1]
  have hbd (N : ℕ) :
      ∑ t ∈ Finset.range N, (b + a * ((t : ℝ) + 1)) ^ (-p) ≤
        (a * (p - 1))⁻¹ * b ^ (-(p - 1)) := by
    have hstep (t : ℕ) :
        (b + a * ((t : ℝ) + 1)) ^ (-p) ≤ ∫ u in (t : ℝ)..((t : ℝ) + 1), (b + a * u) ^ (-p) := by
      have hconst : ∫ _u in (t : ℝ)..((t : ℝ) + 1), (b + a * ((t : ℝ) + 1)) ^ (-p) =
          (b + a * ((t : ℝ) + 1)) ^ (-p) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hint _ _ (Nat.cast_nonneg t) (by linarith)) fun u hu ↦ ?_
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      exact Real.rpow_le_rpow_of_nonpos (by nlinarith [hu.1]) (by nlinarith [hu.2]) (by linarith)
    have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le N)
      fun k _ ↦ hint (k : ℝ) ((k + 1 : ℕ) : ℝ) (Nat.cast_nonneg k) (by push_cast; linarith)
    rw [Nat.Ico_zero_eq_range] at hsum_adj
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsum_adj
    have hsum_le : ∑ t ∈ Finset.range N, (b + a * ((t : ℝ) + 1)) ^ (-p) ≤
          ∫ u in (0 : ℝ)..(N : ℝ), (b + a * u) ^ (-p) :=
      (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq hsum_adj
    let F : ℝ → ℝ := fun u ↦ -(a * (p - 1))⁻¹ * (b + a * u) ^ (-(p - 1))
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (N : ℝ), HasDerivAt F ((b + a * u) ^ (-p)) u := by
      intro u hu; rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at hu
      have hlin : HasDerivAt (fun z : ℝ ↦ b + a * z) a u :=
        ((hasDerivAt_const u b).fun_add ((hasDerivAt_const u a).fun_mul
          (hasDerivAt_id' u))).congr_deriv (by ring)
      refine ((hlin.rpow_const (Or.inl (by nlinarith [hu.1] : b + a * u ≠ 0))).const_mul
        (-(a * (p - 1))⁻¹)).congr_deriv ?_
      rw [show -(p - 1) - 1 = -p by ring]; field_simp [ha.ne', hp1.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint 0 N le_rfl (Nat.cast_nonneg N))] at hsum_le
    have hF : F (N : ℝ) - F 0 =
        (a * (p - 1))⁻¹ * b ^ (-(p - 1)) - (a * (p - 1))⁻¹ * (b + a * N) ^ (-(p - 1)) := by
      dsimp only [F]; rw [mul_zero, add_zero]; ring
    have htail_nn : 0 ≤ (a * (p - 1))⁻¹ * (b + a * N) ^ (-(p - 1)) :=
      mul_nonneg (inv_nonneg.mpr (mul_nonneg ha.le hp1.le))
        (Real.rpow_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) _)
    linarith
  have hsum := summable_of_sum_range_le (fun t ↦ Real.rpow_nonneg (by positivity) _) hbd
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbd⟩

private lemma tsallisLt1_tsum_bound {q η Δ2σ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hη : 0 < η) (hΔ2σ : 0 < Δ2σ) {K_v : ℝ} (hKv : 0 ≤ K_v)
    {g : ℕ → ℝ} (hg_sum : Summable g) {k : ℕ} (hk1 : (1 : ℝ) ≤ (k : ℝ))
    (hg_bd : ∀ t : ℕ, g (k + t) ≤
      K_v * ((1 / 2 : ℝ) * ((k : ℝ) * (η * Δ2σ)) + (η * Δ2σ) * t) ^ (-(1 - q)⁻¹)) :
    η * ∑' t : ℕ, g (k + t) ≤
      K_v * ((2 : ℝ) ^ (1 - q)⁻¹ + ((1 - q) / q) * (2 : ℝ) ^ (q / (1 - q))) *
        Δ2σ⁻¹ * ((k : ℝ) * (η * Δ2σ)) ^ (-(q / (1 - q))) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hp_gt1 : 1 < (1 - q)⁻¹ := (one_lt_inv₀ h1q).mpr (by linarith)
  set rate : ℝ := η * Δ2σ
  have hrate : 0 < rate := mul_pos hη hΔ2σ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hka_pos : 0 < (k : ℝ) * rate := mul_pos hk_pos hrate
  let b : ℝ := (1 / 2 : ℝ) * ((k : ℝ) * rate)
  have hb_pos : 0 < b := by positivity
  obtain ⟨hsum_tail, hle_tail⟩ := tsum_rpow_neg_le_integral hb_pos hrate hp_gt1
  have hsum_k : Summable (fun t : ℕ ↦ g (k + t)) :=
    ((summable_nat_add_iff k).mpr hg_sum).congr fun t ↦ by rw [add_comm k t]
  have hsum_shift : Summable (fun t : ℕ ↦ (b + rate * (t : ℝ)) ^ (-(1 - q)⁻¹)) :=
    (summable_nat_add_iff 1).mp (hsum_tail.congr fun t ↦ by push_cast; ring_nf)
  have htsum_bd : ∑' t : ℕ, g (k + t) ≤
      K_v * (b ^ (-(1 - q)⁻¹) + (rate * ((1 - q)⁻¹ - 1))⁻¹ * b ^ (-((1 - q)⁻¹ - 1))) := by
    calc ∑' t : ℕ, g (k + t)
        ≤ ∑' t : ℕ, K_v * (b + rate * (t : ℝ)) ^ (-(1 - q)⁻¹) :=
          hsum_k.tsum_le_tsum hg_bd (hsum_shift.mul_left K_v)
      _ = K_v * ∑' t : ℕ, (b + rate * (t : ℝ)) ^ (-(1 - q)⁻¹) := tsum_mul_left
      _ = K_v * (b ^ (-(1 - q)⁻¹) + ∑' t : ℕ, (b + rate * ((t : ℝ) + 1)) ^ (-(1 - q)⁻¹)) := by
          rw [hsum_shift.tsum_eq_zero_add]; simp [mul_zero, add_zero]
      _ ≤ K_v * (b ^ (-(1 - q)⁻¹) + (rate * ((1 - q)⁻¹ - 1))⁻¹ * b ^ (-((1 - q)⁻¹ - 1))) := by
          gcongr
  have hsplit : b ^ (-(1 - q)⁻¹) = b⁻¹ * b ^ (-(q / (1 - q))) := by
    rw [show -(1 - q)⁻¹ = (-1 : ℝ) + -(q / (1 - q)) by field_simp [h1q.ne']; ring,
      Real.rpow_add hb_pos, Real.rpow_neg_one]
  have hb_pow : b ^ (-(q / (1 - q))) =
      (2 : ℝ) ^ (q / (1 - q)) * ((k : ℝ) * rate) ^ (-(q / (1 - q))) := by
    rw [show b = (2 : ℝ)⁻¹ * ((k : ℝ) * rate) by dsimp only [b]; ring,
      Real.mul_rpow (by positivity) hka_pos.le, Real.rpow_neg (by norm_num),
      Real.inv_rpow (by norm_num), inv_inv]
  have hb_exp1 : η * b ^ (-(1 - q)⁻¹) ≤
      (2 : ℝ) ^ (1 - q)⁻¹ * Δ2σ⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q))) := by
    rw [hsplit, hb_pow]
    have hb_inv : η * b⁻¹ ≤ 2 * Δ2σ⁻¹ := by
      rw [show η * b⁻¹ = (2 * (k : ℝ)⁻¹) * Δ2σ⁻¹ by
        dsimp only [b, rate]; field_simp [hη.ne', hΔ2σ.ne', hk_pos.ne']]
      exact mul_le_mul_of_nonneg_right (by nlinarith [inv_le_one_of_one_le₀ hk1])
        (inv_nonneg.mpr hΔ2σ.le)
    have h2_eq : 2 * (2 : ℝ) ^ (q / (1 - q)) = (2 : ℝ) ^ (1 - q)⁻¹ := by
      rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; field_simp [h1q.ne']; ring
    calc η * (b⁻¹ * ((2 : ℝ) ^ (q / (1 - q)) * ((k : ℝ) * rate) ^ (-(q / (1 - q)))))
        = (η * b⁻¹) * ((2 : ℝ) ^ (q / (1 - q)) * ((k : ℝ) * rate) ^ (-(q / (1 - q)))) := by ring
      _ ≤ (2 * Δ2σ⁻¹) *
            ((2 : ℝ) ^ (q / (1 - q)) * ((k : ℝ) * rate) ^ (-(q / (1 - q)))) := by gcongr
      _ = (2 : ℝ) ^ (1 - q)⁻¹ * Δ2σ⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q))) := by
          rw [← h2_eq]; ring
  have hb_exp2 : η * ((rate * ((1 - q)⁻¹ - 1))⁻¹ * b ^ (-((1 - q)⁻¹ - 1))) =
      ((1 - q) / q) * (2 : ℝ) ^ (q / (1 - q)) * Δ2σ⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q))) := by
    rw [show (1 - q)⁻¹ - 1 = q / (1 - q) by field_simp [h1q.ne']; ring, hb_pow, ← mul_assoc η,
      show η * (rate * (q / (1 - q)))⁻¹ = ((1 - q) / q) * Δ2σ⁻¹ by
        dsimp only [rate]; field_simp [hη.ne', hΔ2σ.ne', hq0.ne', h1q.ne']]
    ring
  have hsum_comb : η * b ^ (-(1 - q)⁻¹) +
      η * ((rate * ((1 - q)⁻¹ - 1))⁻¹ * b ^ (-((1 - q)⁻¹ - 1))) ≤
      ((2 : ℝ) ^ (1 - q)⁻¹ + ((1 - q) / q) * (2 : ℝ) ^ (q / (1 - q))) *
        Δ2σ⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q))) := by
    rw [hb_exp2]
    refine (add_le_add hb_exp1 le_rfl).trans_eq ?_
    ring
  calc η * ∑' t : ℕ, g (k + t)
      ≤ K_v * (η * b ^ (-(1 - q)⁻¹) +
          η * ((rate * ((1 - q)⁻¹ - 1))⁻¹ * b ^ (-((1 - q)⁻¹ - 1)))) := by
        have hmul := mul_le_mul_of_nonneg_left htsum_bd hη.le
        linarith [show η * (K_v * (b ^ (-(1 - q)⁻¹) +
          (rate * ((1 - q)⁻¹ - 1))⁻¹ * b ^ (-((1 - q)⁻¹ - 1)))) =
          K_v * (η * b ^ (-(1 - q)⁻¹) +
            η * ((rate * ((1 - q)⁻¹ - 1))⁻¹ * b ^ (-((1 - q)⁻¹ - 1)))) by ring]
    _ ≤ K_v * (((2 : ℝ) ^ (1 - q)⁻¹ + ((1 - q) / q) * (2 : ℝ) ^ (q / (1 - q))) *
          Δ2σ⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q)))) :=
        mul_le_mul_of_nonneg_left hsum_comb hKv
    _ = K_v * ((2 : ℝ) ^ (1 - q)⁻¹ + ((1 - q) / q) * (2 : ℝ) ^ (q / (1 - q))) *
          Δ2σ⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q))) := by ring

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable {P : S → A → PMF S} {r : S → A → ℝ} {γ : ℝ} {hγ₀ : 0 ≤ γ} {hγ₁ : γ < 1}

/-- Local power-law upper and lower value-error bounds for Tsallis entropy with $0 < q < 1$. -/
theorem example_tsallisLt1_local_value_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {η : ℝ}
    (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | tsallisLt1Potential q x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ (tsallisLt1Potential q) η π) {σ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    ∃ T₁ T₂ : ℕ, ∃ C₁ C₂ : ℝ,
      (∀ k ≥ T₁, 0 < (k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁) ∧
      (∀ k ≥ T₁, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
        (Fintype.card A : ℝ) *
          (q / ((1 - q) * ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁))) ^
            (1 - q)⁻¹) ∧
      (∀ k ≥ T₁, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
        ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
          (q / ((1 - q) * ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ) - C₁))) ^
            (1 - q)⁻¹) ∧
      (∀ k ≥ T₂, 0 < (k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) - C₂) ∧
      (∀ k ≥ T₂, suboptGap P r hγ₀ hγ₁ hS *
          (q / ((1 - q) * ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ) - C₂))) ^
            (1 - q)⁻¹ ≤
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) ∧
      (∃ T₁' : ℕ, 1 ≤ T₁' ∧ ∃ C_hi > 0, ∀ k ≥ T₁',
        ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
          C_hi * ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ)) ^ (-(1 - q)⁻¹)) ∧
      (∃ T₂' : ℕ, 1 ≤ T₂' ∧ ∃ C_lo > 0, ∀ k ≥ T₂',
        C_lo * ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS + 2 * σ)) ^ (-(1 - q)⁻¹) ≤
          ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) := by
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  have hΔ : 0 < Δ := suboptGap_pos P r hγ₀ hγ₁ hS
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨T₁, T₂, C₁, C₂, _, _, himg₁, hprob₁, hval₁, himg₂, hlow₂⟩ :=
    case2_local_value_bounds (isAdmissiblePotential_tsallisLt1Potential hq0 hq1)
      (isCase2_tsallisLt1Potential q) hη hr hS hπ₀ hseq hσ
  have hpos₁ : ∀ k ≥ T₁, 0 < (k : ℝ) * η * (Δ - 2 * σ) - C₁ := fun k hk ↦ by
    obtain ⟨x, hx, hfx⟩ := himg₁ k hk
    rw [phiFun_tsallisLt1Potential_eq q hx.1] at hfx
    linarith [mul_pos (div_pos hq0 h1q) (Real.rpow_pos_of_pos hx.1 (q - 1))]
  have hpos₂ : ∀ k ≥ T₂, 0 < (k : ℝ) * η * (Δ + 2 * σ) - C₂ := fun k hk ↦ by
    obtain ⟨x, hx, hfx⟩ := himg₂ k hk
    rw [phiFun_tsallisLt1Potential_eq q hx.1] at hfx
    linarith [mul_pos (div_pos hq0 h1q) (Real.rpow_pos_of_pos hx.1 (q - 1))]
  have hprob_eq : ∀ k ≥ T₁, ∀ s : S, suboptProb P r hγ₀ hγ₁ (π k) s ≤
      (Fintype.card A : ℝ) * (q / ((1 - q) * ((k : ℝ) * η * (Δ - 2 * σ) - C₁))) ^ (1 - q)⁻¹ :=
    fun k hk s ↦ by
      have h := hprob₁ k hk s
      rwa [phiInv_tsallisLt1Potential_of_mem_image hq0 hq1 (himg₁ k hk)] at h
  have hval_eq : ∀ k ≥ T₁, ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ ≤
      ((Fintype.card A : ℝ) / (1 - γ) ^ 2) *
        (q / ((1 - q) * ((k : ℝ) * η * (Δ - 2 * σ) - C₁))) ^ (1 - q)⁻¹ := fun k hk ↦ by
    have h := hval₁ k hk; rwa [phiInv_tsallisLt1Potential_of_mem_image hq0 hq1 (himg₁ k hk)] at h
  have hlow_eq : ∀ k ≥ T₂, Δ *
      (q / ((1 - q) * ((k : ℝ) * η * (Δ + 2 * σ) - C₂))) ^ (1 - q)⁻¹ ≤
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := fun k hk ↦ by
    have h := hlow₂ k hk; rwa [phiInv_tsallisLt1Potential_of_mem_image hq0 hq1 (himg₂ k hk)] at h
  refine ⟨T₁, T₂, C₁, C₂, hpos₁, hprob_eq, hval_eq, hpos₂, hlow_eq, ?_, ?_⟩
  · set a₁ : ℝ := η * (Δ - 2 * σ)
    have ha₁ : 0 < a₁ := mul_pos hη (by linarith [hσ.2])
    let T₁' : ℕ := max (max T₁ 1) (Nat.ceil (2 * C₁ / a₁))
    let C_hi : ℝ := ((Fintype.card A : ℝ) / (1 - γ) ^ 2) * (2 * q / (1 - q)) ^ (1 - q)⁻¹
    refine ⟨T₁', (le_max_right T₁ 1).trans (le_max_left _ _), C_hi,
      by positivity [sub_pos.mpr hγ₁], fun k hk ↦ ?_⟩
    have hkT : T₁ ≤ k := ((le_max_left T₁ 1).trans (le_max_left _ _)).trans hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast ((le_max_right T₁ 1).trans (le_max_left _ _)).trans hk
    have hkC : 2 * C₁ / a₁ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    have hrpow := tsallisLt1_shifted_inv_le hq0 hq1 (mul_pos (by linarith) ha₁)
      ((div_le_iff₀ ha₁).mp hkC)
    have hv := hval_eq k hkT
    rw [mul_assoc (k : ℝ) η (Δ - 2 * σ)] at hv ⊢
    exact hv.trans ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by
      dsimp only [C_hi]; ring))
  · set a₂ : ℝ := η * (Δ + 2 * σ)
    have ha₂ : 0 < a₂ := mul_pos hη (by linarith [hσ.1])
    let T₂' : ℕ := max (max T₂ 1) (Nat.ceil ((-C₂) / a₂))
    let C_lo : ℝ := Δ * (q / (2 * (1 - q))) ^ (1 - q)⁻¹
    refine ⟨T₂', (le_max_right T₂ 1).trans (le_max_left _ _), C_lo, by positivity, fun k hk ↦ ?_⟩
    have hkT : T₂ ≤ k := ((le_max_left T₂ 1).trans (le_max_left _ _)).trans hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast ((le_max_right T₂ 1).trans (le_max_left _ _)).trans hk
    have hkC : (-C₂) / a₂ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    have hka_pos : 0 < (k : ℝ) * a₂ := mul_pos (by linarith) ha₂
    have hle2 : (k : ℝ) * a₂ - C₂ ≤ 2 * ((k : ℝ) * a₂) := by
      have := (div_le_iff₀ ha₂).mp hkC; linarith
    have hden_pos : 0 < (k : ℝ) * a₂ - C₂ := by
      simpa only [a₂, mul_assoc] using hpos₂ k hkT
    have harg_ge :
        (q / (2 * (1 - q))) * ((k : ℝ) * a₂)⁻¹ ≤ q / ((1 - q) * ((k : ℝ) * a₂ - C₂)) := by
      rw [show (q / (2 * (1 - q))) * ((k : ℝ) * a₂)⁻¹ = q / ((1 - q) * (2 * ((k : ℝ) * a₂))) by
        field_simp [h1q.ne', hka_pos.ne']]
      gcongr
    have hrpow_ge : (q / (2 * (1 - q))) ^ (1 - q)⁻¹ * ((k : ℝ) * a₂) ^ (-(1 - q)⁻¹) ≤
        (q / ((1 - q) * ((k : ℝ) * a₂ - C₂))) ^ (1 - q)⁻¹ := by
      rw [Real.rpow_neg hka_pos.le, ← Real.inv_rpow hka_pos.le,
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) harg_ge (inv_nonneg.mpr h1q.le)
    have hv := hlow_eq k hkT; rw [mul_assoc (k : ℝ) η (Δ + 2 * σ)] at hv ⊢
    calc C_lo * ((k : ℝ) * a₂) ^ (-(1 - q)⁻¹)
        = Δ * ((q / (2 * (1 - q))) ^ (1 - q)⁻¹ * ((k : ℝ) * a₂) ^ (-(1 - q)⁻¹)) := by
          dsimp only [C_lo]; ring
      _ ≤ Δ * (q / ((1 - q) * ((k : ℝ) * a₂ - C₂))) ^ (1 - q)⁻¹ :=
          mul_le_mul_of_nonneg_left hrpow_ge hΔ.le
      _ ≤ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖ := hv

/-- Value-error summability and asymptotic policy convergence for Tsallis entropy with
$0 < q < 1$. -/
theorem example_tsallisLt1_policy_convergence {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {η : ℝ}
    (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | tsallisLt1Potential q x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ (tsallisLt1Potential q) η π) :
    Summable (fun k : ℕ ↦ ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π k)‖) ∧
      ∃ πInf : S → PMF A,
        IsOptimalPolicy P r hγ₀ hγ₁ πInf ∧
        (∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal)) ∧
        (∀ s : S, ∀ a' ∉ optActionSet P r hγ₀ hγ₁ s, (πInf s a').toReal = 0) ∧
        (∀ s ∈ statesEq1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
          (πInf s aStar).toReal = 1) ∧
        (∀ s ∈ statesGt1 P r hγ₀ hγ₁, ∀ aStar ∈ optActionSet P r hγ₀ hγ₁ s,
          0 < (πInf s aStar).toReal) := by
  have hsum := case2_summable_value_error (isAdmissiblePotential_tsallisLt1Potential hq0 hq1)
    (isCase2_tsallisLt1Potential q) hη hr hπ₀ hseq
  obtain ⟨πInf, hopt, hlim, hsub0, heq1, hgt1⟩ :=
    case2_policy_convergence (isAdmissiblePotential_tsallisLt1Potential hq0 hq1)
      (isCase2_tsallisLt1Potential q) hη hr hπ₀ hseq
  exact ⟨hsum, πInf, hopt, hlim, hsub0, heq1, fun s hs aStar haStar ↦
    (mem_interior_tsallisLt1Potential_iff q _).mp (hgt1 s hs aStar haStar)⟩

/-- State-dependent local policy convergence rate dichotomy for Tsallis entropy ($0 < q < 1$):
$O\bigl((k\eta(\Delta - 2\sigma))^{-\frac{1}{1-q}}\bigr)$ on $\mathcal{S}_{=1}$ versus
$O\bigl((\Delta - 2\sigma)^{-1}(k\eta(\Delta - 2\sigma))^{-\frac{q}{1-q}}\bigr)$ on
$\mathcal{S}_{>1}$. -/
theorem example_tsallisLt1_policy_rate {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {η : ℝ}
    (hη : 0 < η) (hr : ∀ s : S, ∀ a : A, r s a ∈ Set.Icc (0 : ℝ) 1)
    (hS : (nontrivialStates P r hγ₀ hγ₁).Nonempty) {π : ℕ → S → PMF A}
    (hπ₀ : ∀ s : S, ∀ a : A, (π 0 s a).toReal ∈ interior {x : ℝ | tsallisLt1Potential q x ≠ ⊤})
    (hseq : IsPMDSeq P r hγ₀ hγ₁ (tsallisLt1Potential q) η π) {πInf : S → PMF A}
    (hlim : ∀ s : S, ∀ a : A, Tendsto (fun k ↦ (π k s a).toReal) atTop (𝓝 (πInf s a).toReal))
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) (suboptGap P r hγ₀ hγ₁ hS / 2)) :
    (∃ T₁ : ℕ, 1 ≤ T₁ ∧ ∃ C₁ > 0, ∀ k ≥ T₁, ∀ s ∈ statesEq1 P r hγ₀ hγ₁,
      ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
        C₁ * ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ)) ^ (-(1 - q)⁻¹)) ∧
    (∃ T₂ : ℕ, 1 ≤ T₂ ∧ ∃ C₂ > 0, ∀ k ≥ T₂, ∀ s ∈ statesGt1 P r hγ₀ hγ₁,
      ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
        C₂ * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ)⁻¹ *
          ((k : ℝ) * η * (suboptGap P r hγ₀ hγ₁ hS - 2 * σ)) ^ (-(q / (1 - q)))) := by
  classical
  set Δ := suboptGap P r hγ₀ hγ₁ hS
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hΔ2σ : 0 < Δ - 2 * σ := by linarith [hσ.2]
  set rate : ℝ := η * (Δ - 2 * σ)
  have hrate : 0 < rate := mul_pos hη hΔ2σ
  obtain ⟨T₁, C₁, _, himg₁, hprob₁, hval₁, heq1, hgt1⟩ :=
    case2_policy_convergence_rate (isAdmissiblePotential_tsallisLt1Potential hq0 hq1)
      (isCase2_tsallisLt1Potential q) (contDiffOn_tsallisLt1Potential q)
      (deriv2_tsallisLt1Potential_pos hq0 hq1) hη hr hS hπ₀ hseq hlim hσ
  have hsum := case2_summable_value_error (isAdmissiblePotential_tsallisLt1Potential hq0 hq1)
    (isCase2_tsallisLt1Potential q) hη hr hπ₀ hseq
  let TBase : ℕ := max (max T₁ (Nat.ceil (2 * C₁ / rate))) (Nat.ceil (1 / η) + 1)
  have hTBase_ge1 : 1 ≤ TBase := (by omega : 1 ≤ Nat.ceil (1 / η) + 1).trans (le_max_right _ _)
  let K_b : ℝ := (Fintype.card A : ℝ) * (2 * q / (1 - q)) ^ (1 - q)⁻¹
  have hKb_pos : 0 < K_b := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
  let K_v : ℝ := ((Fintype.card A : ℝ) / (1 - γ) ^ 2) * (q / (1 - q)) ^ (1 - q)⁻¹
  have hKv_pos : 0 < K_v := by positivity [sub_pos.mpr hγ₁]
  have hprob_pow (k : ℕ) (hk : TBase ≤ k) (s : S) :
      suboptProb P r hγ₀ hγ₁ (π k) s ≤ K_b * ((k : ℝ) * rate) ^ (-(1 - q)⁻¹) := by
    have hkT₁ : T₁ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
    have hkC : 2 * C₁ / rate ≤ (k : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hTBase_ge1.trans hk)
    have hrpow := tsallisLt1_shifted_inv_le hq0 hq1 (mul_pos hk_pos hrate)
      ((div_le_iff₀ hrate).mp hkC)
    have h := hprob₁ k hkT₁ s
    rw [phiInv_tsallisLt1Potential_of_mem_image hq0 hq1 (himg₁ k hkT₁),
      mul_assoc (k : ℝ) η (Δ - 2 * σ)] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by
      dsimp only [K_b]; ring))
  have hval_pow (k : ℕ) (hk : TBase ≤ k) (t : ℕ) :
      ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖ ≤
        K_v * (((1 / 2 : ℝ) * ((k : ℝ) * rate)) + rate * (t : ℝ)) ^ (-(1 - q)⁻¹) := by
    have hkT₁ : T₁ ≤ k + t :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (hk.trans (Nat.le_add_right k t))
    have hkC : 2 * C₁ / rate ≤ (k : ℝ) := (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hTBase_ge1.trans hk)
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hden_ge :
        (1 / 2 : ℝ) * ((k : ℝ) * rate) + rate * (t : ℝ) ≤ ((k + t : ℕ) : ℝ) * rate - C₁ := by
      have := (div_le_iff₀ hrate).mp hkC; push_cast; linarith
    have hrpow := tsallisLt1_inv_tail_upper hq0 hq1 (by positivity) hden_ge
    have h := hval₁ (k + t) hkT₁
    rw [phiInv_tsallisLt1Potential_of_mem_image hq0 hq1 (himg₁ (k + t) hkT₁),
      mul_assoc ((k + t : ℕ) : ℝ) η (Δ - 2 * σ)] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hrpow (by positivity)).trans_eq (by
      dsimp only [K_v]; ring))
  refine ⟨⟨TBase, hTBase_ge1, K_b, hKb_pos, fun k hk s hs ↦ ?_⟩, ?_⟩
  · rw [mul_assoc (k : ℝ) η (Δ - 2 * σ)]
    exact (heq1 k (((le_max_left _ _).trans (le_max_left _ _)).trans hk) s hs).1.trans
      (hprob_pow k hk s)
  · have hsplit_exp (x : ℝ) (hx : 0 < x) : x ^ (-(1 - q)⁻¹) = x⁻¹ * x ^ (-(q / (1 - q))) := by
      rw [show -(1 - q)⁻¹ = (-1 : ℝ) + -(q / (1 - q)) by field_simp [h1q.ne']; ring,
        Real.rpow_add hx, Real.rpow_neg_one]
    have hgt_rate : ∀ s : S, ∃ Ts : ℕ, ∃ Cs > 0, TBase ≤ Ts ∧ ∀ k ≥ Ts,
        s ∈ statesGt1 P r hγ₀ hγ₁ →
          ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
            Cs * (Δ - 2 * σ)⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q))) := by
      intro s
      by_cases hs : s ∈ statesGt1 P r hγ₀ hγ₁
      · obtain ⟨Us, hUs, Ls, hLs, T₃, _, hbd⟩ := hgt1 s hs
        let C_tail : ℝ := (2 : ℝ) ^ (1 - q)⁻¹ + ((1 - q) / q) * (2 : ℝ) ^ (q / (1 - q))
        let Cs : ℝ := (Us / Ls) * K_b + (2 * Us / Ls ^ 2) * K_v * C_tail
        refine ⟨max TBase T₃, Cs, by positivity, le_max_left _ _, fun k hk _ ↦ ?_⟩
        have hkB : TBase ≤ k := (le_max_left _ _).trans hk
        have hk3 : T₃ ≤ k := (le_max_right _ _).trans hk
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hTBase_ge1.trans hkB
        have hkη_ge1 : 1 ≤ (k : ℝ) * η := by
          have hk_ceil : 1 / η ≤ (k : ℝ) := (Nat.le_ceil _).trans (by
            exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hkB))
          exact (div_le_iff₀ hη).mp hk_ceil
        have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
        have hka_pos : 0 < (k : ℝ) * rate := mul_pos hk_pos hrate
        have htail_final := tsallisLt1_tsum_bound hq0 hq1 hη hΔ2σ hKv_pos.le hsum hk_ge1
          (hval_pow k hkB)
        have hk_inv : ((k : ℝ) * rate)⁻¹ ≤ (Δ - 2 * σ)⁻¹ := by
          rw [show ((k : ℝ) * rate)⁻¹ = ((k : ℝ) * η)⁻¹ * (Δ - 2 * σ)⁻¹ by
            dsimp only [rate]; field_simp [hk_pos.ne', hη.ne', hΔ2σ.ne']]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (inv_le_one_of_one_le₀ hkη_ge1) (inv_nonneg.mpr hΔ2σ.le)
        have hprob_final : suboptProb P r hγ₀ hγ₁ (π k) s ≤
            K_b * (Δ - 2 * σ)⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q))) := by
          calc suboptProb P r hγ₀ hγ₁ (π k) s
              ≤ K_b * ((k : ℝ) * rate) ^ (-(1 - q)⁻¹) := hprob_pow k hkB s
            _ = K_b * (((k : ℝ) * rate)⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q)))) := by
                rw [hsplit_exp ((k : ℝ) * rate) hka_pos]
            _ ≤ K_b * ((Δ - 2 * σ)⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q)))) := by gcongr
            _ = K_b * (Δ - 2 * σ)⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q))) := by ring
        have h1 : (Us / Ls) * suboptProb P r hγ₀ hγ₁ (π k) s ≤
            (Us / Ls) * (K_b * (Δ - 2 * σ)⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q)))) :=
          mul_le_mul_of_nonneg_left hprob_final (by positivity)
        have h2 : (2 * Us / Ls ^ 2) * (η * ∑' t : ℕ,
              ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) ≤
            (2 * Us / Ls ^ 2) *
              (K_v * C_tail * (Δ - 2 * σ)⁻¹ * ((k : ℝ) * rate) ^ (-(q / (1 - q)))) :=
          mul_le_mul_of_nonneg_left htail_final (by positivity)
        have hbd' : ‖fun a ↦ (π k s a).toReal - (πInf s a).toReal‖ ≤
            (Us / Ls) * suboptProb P r hγ₀ hγ₁ (π k) s + (2 * Us / Ls ^ 2) * (η * ∑' t : ℕ,
              ‖optValue P r hγ₀ hγ₁ - randPolicyValue P r hγ₀ hγ₁ (π (k + t))‖) :=
          (hbd k hk3).trans_eq (by ring)
        exact hbd'.trans ((add_le_add h1 h2).trans_eq (by dsimp only [Cs]; ring))
      · exact ⟨TBase, 1, zero_lt_one, le_rfl, fun _ _ h ↦ absurd h hs⟩
    choose Ts Cs hCs_pos hTBase_le hgt_bd using hgt_rate
    let s₀ : S := Classical.choose hS
    let T₂ : ℕ := Finset.univ.sup Ts
    let C₂ : ℝ := Finset.univ.sup' ⟨s₀, Finset.mem_univ _⟩ Cs
    refine ⟨T₂, hTBase_ge1.trans ((hTBase_le s₀).trans (Finset.le_sup (Finset.mem_univ s₀))),
      C₂, lt_of_lt_of_le (hCs_pos s₀) (Finset.le_sup' Cs (Finset.mem_univ s₀)),
      fun k hk s hs ↦ ?_⟩
    rw [mul_assoc (k : ℝ) η (Δ - 2 * σ)]
    have hks : Ts s ≤ k := (Finset.le_sup (Finset.mem_univ s)).trans hk
    have hrpow_nn : 0 ≤ ((k : ℝ) * rate) ^ (-(q / (1 - q))) :=
      Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg k) hrate.le) _
    exact (hgt_bd s k hks hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((Finset.le_sup' Cs (Finset.mem_univ s)))
        (inv_nonneg.mpr hΔ2σ.le)) hrpow_nn)

end ExampleTsallisLt1

end Papers.arxiv_2607_11626
