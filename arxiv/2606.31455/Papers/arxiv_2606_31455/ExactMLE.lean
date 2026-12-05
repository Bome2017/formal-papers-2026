module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2606_31455.Convolution
public import Papers.arxiv_2606_31455.LimitTheorems
public import Papers.arxiv_2606_31455.MLE
public import Papers.arxiv_2606_31455.Renewal

import PaperLib.Probability.CentralLimitTheorem.AnscombeRenyi
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Exact Nonparametric MLE and Asymptotic Normality (`arXiv:2606.31455`)

Formalizes the second half of Section 5 (`\label{sec:mle}`, lines 1862--1993) of Leonidas
Kordalis and Samis Trevezas, *"Discrete time-multidimensional renewal theory and applications"*
(`arXiv:2606.31455`, `main.tex`), building on the empirical
likelihood and complete-data CLT in `MLE.lean`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`:
- `exactMLEVal`, `exactMLEPMF`, `npLikelihood_le_exactMLE`, `npLikelihood_eq_exactMLE_iff`,
  `npLogLik_le_exactMLE`, `npLogLik_eq_exactMLE_iff`, `npLikelihood_le_of_censorCount_eq_zero`,
  `npLikelihood_eq_of_censorCount_eq_zero_iff`, `npLogLik_le_of_censorCount_eq_zero`,
  `npLogLik_eq_of_censorCount_eq_zero_iff`, `exists_two_maximizers_of_censorCount_eq_zero`:
  exact nonparametric MLE (`\label{prop:exact-mle}`) in both $N_{A(U_m)}(m) > 0$ and $= 0$
  regimes.
- `exactMLEPMF_eq_empEstimator_mul_of_le`, `exactMLEPMF_eq_empEstimator_mul_of_not_le`,
  `abs_maximizer_sub_empEstimator_le`, `tendstoInDistribution_of_isMLE`,
  `tendstoInDistribution_exactMLE`, `reconstructFromEmbedded`, `reconstructFromEmbeddedPMF`:
  uniform $1/(N(m)+1)$ bound (`\label{rem:fhat-ftilde}`), exact-MLE CLT (`\label{thm:clt-fhat}`),
  and embedded batch-free estimator conversion (L1987--1993).

## Source correspondence

- `\label{prop:exact-mle}`, `\eqref{eq:fhat-exact}`: `exactMLEVal`, `exactMLEVal_of_not_le`,
  `exactMLEPMF`, `exactMLEPMF_apply_of_censorCount_pos`, `exactMLEPMF_apply_of_le`,
  `upperTailProb_exactMLEPMF`, `npLikelihood_le_exactMLE`, `npLikelihood_eq_exactMLE_iff`,
  `npLogLik_le_exactMLE`, `npLogLik_eq_exactMLE_iff`, `npLikelihood_le_of_censorCount_eq_zero`,
  `npLikelihood_eq_of_censorCount_eq_zero_iff`, `npLogLik_le_of_censorCount_eq_zero`,
  `npLogLik_eq_of_censorCount_eq_zero_iff`, `exists_two_maximizers_of_censorCount_eq_zero`.
- `\label{rem:fhat-ftilde}`: `exactMLEPMF_eq_empEstimator_mul_of_le`,
  `exactMLEPMF_eq_empEstimator_mul_of_not_le`, `abs_maximizer_sub_empEstimator_le`,
  `abs_exactMLEPMF_sub_empEstimator_le`.
- `\label{thm:clt-fhat}`: `tendstoInDistribution_of_isMLE`, `tendstoInDistribution_exactMLE`.
- Section 5 closing remark (L1987--1993): `reconstructFromEmbedded`,
  `reconstructFromEmbedded_embeddedPMFSeq`, `reconstructFromEmbeddedPMF`,
  `pmfToMultiSeq_reconstructFromEmbeddedPMF`, `reconstructFromEmbeddedPMF_embeddedPMF`,
  `embeddedPMF_reconstructFromEmbeddedPMF`.
-/

public section

namespace Papers.arxiv_2606_31455

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Private Helpers -/

private lemma hasSum_ite_finset {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    HasSum (fun a ↦ if a ∈ s then f a else 0) (∑ a ∈ s, f a) := by
  simpa [Finset.sum_ite_eq'] using hasSum_sum (s := s) fun b _ ↦ hasSum_ite_eq b (f b)


private lemma eq_zero_of_hasSum_eq_sum_of_nonneg {α : Type*} {f : α → ℝ} {s : Finset α}
    (hnn : ∀ a, 0 ≤ f a) (hsum : HasSum f (∑ a ∈ s, f a)) {a : α} (ha : a ∉ s) : f a = 0 := by
  classical
  have hrem : HasSum (fun x ↦ if x ∈ s then 0 else f x) 0 := by
    simpa only [sub_self] using (hsum.sub (hasSum_ite_finset s f)).congr_fun fun x ↦ by
      split_ifs <;> simp
  have hle := le_hasSum hrem a fun x _ ↦ by split_ifs <;> [exact le_rfl; exact hnn x]
  simp only [ha, ↓reduceIte] at hle; exact le_antisymm hle (hnn a)

private lemma hasSum_ennreal_ofReal_one {α : Type*} {f : α → ℝ} (hnn : ∀ a, 0 ≤ f a)
    (hsum : HasSum f 1) : HasSum (fun a ↦ ENNReal.ofReal (f a)) 1 := by
  have hnn' : HasSum (fun a ↦ (f a).toNNReal) 1 := by
    rw [← NNReal.hasSum_coe]
    simpa only [NNReal.coe_one] using hsum.congr_fun fun a ↦ Real.coe_toNNReal (f a) (hnn a)
  refine (ENNReal.coe_one ▸ ENNReal.hasSum_coe.mpr hnn').congr_fun fun a ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal (f a) (hnn a)]

private lemma pmf_ext_toReal {α : Type*} {g₁ g₂ : PMF α}
    (h : ∀ k, (g₁ k).toReal = (g₂ k).toReal) : g₁ = g₂ := by
  ext k; exact (ENNReal.toReal_eq_toReal_iff' (g₁.apply_ne_top k) (g₂.apply_ne_top k)).mp (h k)

private lemma sum_mul_log_le_and_eq_iff {α : Type*} {s : Finset α} {w q : α → ℝ}
    (hw : ∀ a ∈ s, 0 < w a) (hq : ∀ a ∈ s, 0 < q a) :
    ∑ a ∈ s, w a * Real.log (q a) ≤ ∑ a ∈ s, w a * (q a - 1) ∧
      (∑ a ∈ s, w a * Real.log (q a) = ∑ a ∈ s, w a * (q a - 1) ↔ ∀ a ∈ s, q a = 1) := by
  have hterm : ∀ a ∈ s, w a * Real.log (q a) ≤ w a * (q a - 1) := fun a ha ↦
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hq a ha)) (hw a ha).le
  refine ⟨Finset.sum_le_sum hterm, ⟨fun heq a ha ↦ ?_, fun h1 ↦
    Finset.sum_congr rfl fun a ha ↦ by rw [h1 a ha, Real.log_one, sub_self]⟩⟩
  have hdiff0 : ∑ x ∈ s, (w x * (q x - 1) - w x * Real.log (q x)) = 0 := by
    rw [Finset.sum_sub_distrib, heq, sub_self]
  have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
    sub_nonneg.mpr (hterm x hx)).mp hdiff0 a ha
  by_contra hne
  linarith [mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (hq a ha) hne) (hw a ha)]


/-! ### Exact Nonparametric MLE (Section 5, `\label{prop:exact-mle}`) -/

section ExactMLE

variable {Ω : Type*} {d : ℕ}

/-- Closed-form mass formula for the exact nonparametric MLE when $N_{A(U_m)}(m) > 0$
(`\eqref{eq:fhat-exact}`). -/
noncomputable def exactMLEVal (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (k : Fin d → ℕ) : ℝ :=
  if k ≤ ageVec X m ω then (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)
  else (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1) * (1 + 1 / (censorCount X m ω : ℝ))

/-- Definitional formula for `exactMLEVal`. -/
theorem exactMLEVal_def (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) (k : Fin d → ℕ) :
    exactMLEVal X m ω k =
      if k ≤ ageVec X m ω then (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)
      else (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1) *
        (1 + 1 / (censorCount X m ω : ℝ)) := (rfl)

theorem exactMLEVal_nonneg (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) (k : Fin d → ℕ) :
    0 ≤ exactMLEVal X m ω k := by
  rw [exactMLEVal_def]; split_ifs <;> positivity

/-- Equivalent additive decomposition of `\eqref{eq:fhat-exact}` for $k \not\le_d U_m$
(L1902--1907). -/
theorem exactMLEVal_of_not_le (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω} {k : Fin d → ℕ}
    (hk : ¬ k ≤ ageVec X m ω) :
    exactMLEVal X m ω k =
      (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1) +
        (1 / ((multiCount X m ω : ℝ) + 1)) *
          ((empCount X k m ω : ℝ) / (censorCount X m ω : ℝ)) := by
  rw [exactMLEVal_def, ite_eq_right hk]; ring

private noncomputable def exactMLEFunWith (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (w k : Fin d → ℕ) : ℝ :=
  if 0 < censorCount X m ω then exactMLEVal X m ω k
  else if k ≤ ageVec X m ω then (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)
  else if k = w then 1 / ((multiCount X m ω : ℝ) + 1)
  else 0

private lemma exactMLEFunWith_nonneg (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (w k : Fin d → ℕ) : 0 ≤ exactMLEFunWith X m ω w k := by
  dsimp only [exactMLEFunWith]; split_ifs
  · exact exactMLEVal_nonneg X m ω k
  · positivity
  · positivity
  · exact le_rfl

private lemma hasSum_exactMLEFunWith (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    {w : Fin d → ℕ} (hw : w ∈ censorSet (ageVec X m ω)) : HasSum (exactMLEFunWith X m ω w) 1 := by
  classical
  let n := multiCount X m ω; let u := ageVec X m ω; let nA := censorCount X m ω
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpart : (∑ k ∈ boxIic u, (empCount X k m ω : ℝ)) + (nA : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_empCount_boxIic_add_censorCount X m ω
  have hbox : HasSum (fun k ↦ if k ∈ boxIic u then (empCount X k m ω : ℝ) / ((n : ℝ) + 1) else 0)
      ((∑ k ∈ boxIic u, (empCount X k m ω : ℝ)) / ((n : ℝ) + 1)) := by
    rw [Finset.sum_div]
    exact hasSum_ite_finset (boxIic u) (fun k ↦ (empCount X k m ω : ℝ) / ((n : ℝ) + 1))
  by_cases hc : 0 < nA
  · have hnA_ne : (nA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have htail : HasSum (fun k ↦ if k ∈ censorSet u then
          (empCount X k m ω : ℝ) / ((n : ℝ) + 1) * (1 + 1 / (nA : ℝ)) else 0)
        (((nA : ℝ) + 1) / ((n : ℝ) + 1)) := by
      have hsc := ((hasSum_censorCount_eq X m ω).div_const ((n : ℝ) + 1)).mul_right
        (1 + 1 / (nA : ℝ))
      rw [show (nA : ℝ) / ((n : ℝ) + 1) * (1 + 1 / (nA : ℝ)) =
        ((nA : ℝ) + 1) / ((n : ℝ) + 1) by field_simp [hn1, hnA_ne]] at hsc
      exact hsc.congr_fun fun k ↦ by split_ifs <;> simp
    have htot := hbox.add htail
    rw [show (∑ k ∈ boxIic u, (empCount X k m ω : ℝ)) / ((n : ℝ) + 1) +
        ((nA : ℝ) + 1) / ((n : ℝ) + 1) = 1 by
      rw [← add_div, show (∑ k ∈ boxIic u, (empCount X k m ω : ℝ)) + ((nA : ℝ) + 1) =
        (n : ℝ) + 1 by linarith, div_self hn1]] at htot
    refine htot.congr_fun fun k ↦ ?_
    dsimp only [exactMLEFunWith]; rw [ite_eq_left hc, exactMLEVal_def]
    by_cases hk : k ≤ u <;> simp [mem_boxIic, mem_censorSet, hk, n, u, nA]
  · have hc0 : nA = 0 := Nat.eq_zero_of_not_pos hc
    have htot := hbox.add (hasSum_ite_eq w (1 / ((n : ℝ) + 1)))
    rw [hc0, Nat.cast_zero, add_zero] at hpart
    rw [hpart, ← add_div, div_self hn1] at htot
    refine htot.congr_fun fun k ↦ ?_
    dsimp only [exactMLEFunWith]; rw [ite_eq_right hc]
    by_cases hk : k ≤ u
    · have hne : k ≠ w := fun heq ↦ mem_censorSet.mp hw (heq ▸ hk)
      simp [mem_boxIic, hk, hne, n, u]
    · by_cases heq : k = w
      · subst heq; simp [hk, mem_boxIic, n, u]
      · simp [mem_boxIic, hk, heq, u]

private noncomputable def mkMLEPMF (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (w : Fin d → ℕ) (hw : w ∈ censorSet (ageVec X m ω)) : PMF (Fin d → ℕ) :=
  ⟨fun k ↦ ENNReal.ofReal (exactMLEFunWith X m ω w k),
    hasSum_ennreal_ofReal_one (exactMLEFunWith_nonneg X m ω w) (hasSum_exactMLEFunWith X m ω hw)⟩

/-- Exact nonparametric MLE as a `PMF (Fin d → ℕ)` (`\label{prop:exact-mle}`,
`\eqref{eq:fhat-exact}`). When $N_{A(U_m)}(m) > 0$, it coincides with `exactMLEVal`; when
$N_{A(U_m)}(m) = 0$, it selects the canonical boundary maximizer placing mass $1 / (N(m) + 1)$ on
`censorWitness (ageVec X m ω)`. -/
noncomputable def exactMLEPMF [NeZero d] (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    PMF (Fin d → ℕ) :=
  mkMLEPMF X m ω (censorWitness (ageVec X m ω)) (censorWitness_mem_censorSet (ageVec X m ω))

theorem exactMLEPMF_apply_toReal_eq [NeZero d] (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (k : Fin d → ℕ) :
    (exactMLEPMF X m ω k).toReal =
      if 0 < censorCount X m ω then exactMLEVal X m ω k
      else if k ≤ ageVec X m ω then (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)
      else if k = censorWitness (ageVec X m ω) then 1 / ((multiCount X m ω : ℝ) + 1)
      else 0 :=
  ENNReal.toReal_ofReal (exactMLEFunWith_nonneg X m ω _ k)

/-- Exact formula `\eqref{eq:fhat-exact}` for `exactMLEPMF` when $N_{A(U_m)}(m) > 0$. -/
theorem exactMLEPMF_apply_of_censorCount_pos [NeZero d] (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ}
    {ω : Ω} (hc : 0 < censorCount X m ω) (k : Fin d → ℕ) :
    (exactMLEPMF X m ω k).toReal = exactMLEVal X m ω k := by
  rw [exactMLEPMF_apply_toReal_eq, ite_eq_left hc]

/-- Formula for `exactMLEPMF` on the lower box $k \le_d U_m$ (valid for all $\omega$). -/
theorem exactMLEPMF_apply_of_le [NeZero d] (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω}
    {k : Fin d → ℕ} (hk : k ≤ ageVec X m ω) :
    (exactMLEPMF X m ω k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1) := by
  rw [exactMLEPMF_apply_toReal_eq]; split_ifs with hc
  · rw [exactMLEVal_def, ite_eq_left hk]
  · rfl

/-- Upper-set tail probability of `exactMLEPMF`:
$\overline{F}_{\widehat{f}}(U_m) = (N_{A(U_m)}(m) + 1) / (N(m) + 1)$. -/
theorem upperTailProb_exactMLEPMF [NeZero d] (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    upperTailProb (exactMLEPMF X m ω) (ageVec X m ω) =
      ((censorCount X m ω : ℝ) + 1) / ((multiCount X m ω : ℝ) + 1) := by
  rw [upperTailProb_def]
  have hsum : ∑ k ∈ boxIic (ageVec X m ω), (exactMLEPMF X m ω k).toReal =
      (∑ k ∈ boxIic (ageVec X m ω), (empCount X k m ω : ℝ)) / ((multiCount X m ω : ℝ) + 1) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k hk ↦ exactMLEPMF_apply_of_le X (mem_boxIic.mp hk)
  have hpart : (∑ k ∈ boxIic (ageVec X m ω), (empCount X k m ω : ℝ)) +
      (censorCount X m ω : ℝ) = (multiCount X m ω : ℝ) := by
    exact_mod_cast sum_empCount_boxIic_add_censorCount X m ω
  have hn1 : (multiCount X m ω : ℝ) + 1 ≠ 0 := by positivity
  rw [hsum]; field_simp [hn1]; linarith

private noncomputable def exactMLECoordFn (k : Fin d → ℕ) (p : ℕ × ℕ × ℕ × (Fin d → ℕ)) : ℝ :=
  if 0 < p.2.2.1 then
    if k ≤ p.2.2.2 then (p.2.1 : ℝ) / ((p.1 : ℝ) + 1)
    else (p.2.1 : ℝ) / ((p.1 : ℝ) + 1) * (1 + 1 / (p.2.2.1 : ℝ))
  else if k ≤ p.2.2.2 then (p.2.1 : ℝ) / ((p.1 : ℝ) + 1)
  else if k = censorWitness p.2.2.2 then 1 / ((p.1 : ℝ) + 1)
  else 0

private lemma exactMLEPMF_eq_coordFn [NeZero d] (X : ℕ → Ω → Fin d → ℕ) (m k : Fin d → ℕ) :
    (fun ω ↦ (exactMLEPMF X m ω k).toReal) = fun ω ↦
      exactMLECoordFn k (multiCount X m ω, empCount X k m ω, censorCount X m ω, ageVec X m ω) := by
  ext ω; rw [exactMLEPMF_apply_toReal_eq, exactMLEVal_def, exactMLECoordFn]

@[fun_prop] theorem measurable_exactMLEPMF_apply [MeasurableSpace Ω] [NeZero d]
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, Measurable (X n)) (m k : Fin d → ℕ) :
    Measurable (fun ω ↦ (exactMLEPMF X m ω k).toReal) := by
  rw [exactMLEPMF_eq_coordFn]
  exact (measurable_of_countable (exactMLECoordFn k)).comp <| (measurable_multiCount hX m).prodMk <|
    (measurable_empCount hX k m).prodMk <|
      (measurable_censorCount hX m).prodMk (measurable_ageVec hX m)

@[fun_prop] theorem aemeasurable_exactMLEPMF_apply [MeasurableSpace Ω] {P : Measure Ω} [NeZero d]
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (m k : Fin d → ℕ) :
    AEMeasurable (fun ω ↦ (exactMLEPMF X m ω k).toReal) P := by
  rw [exactMLEPMF_eq_coordFn]
  exact (measurable_of_countable (exactMLECoordFn k)).comp_aemeasurable <|
    (aemeasurable_multiCount hX m).prodMk <| (aemeasurable_empCount hX k m).prodMk <|
      (aemeasurable_censorCount hX m).prodMk (aemeasurable_ageVec hX m)

private lemma npLikelihood_max_spec (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    {g₀ : PMF (Fin d → ℕ)}
    (h0_le : ∀ k ≤ ageVec X m ω,
      (g₀ k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1))
    (h0_nle : ∀ k, ¬ k ≤ ageVec X m ω → 0 < empCount X k m ω →
      (g₀ k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1) *
        (1 + 1 / (censorCount X m ω : ℝ)))
    (h0_tail : upperTailProb g₀ (ageVec X m ω) =
      ((censorCount X m ω : ℝ) + 1) / ((multiCount X m ω : ℝ) + 1)) :
    0 < npLikelihood X m ω g₀ ∧
    (∀ g, npLikelihood X m ω g ≤ npLikelihood X m ω g₀) ∧
    (∀ g, npLikelihood X m ω g = npLikelihood X m ω g₀ ↔
      (∀ k ≤ ageVec X m ω,
        (g k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)) ∧
      upperTailProb g (ageVec X m ω) =
        ((censorCount X m ω : ℝ) + 1) / ((multiCount X m ω : ℝ) + 1) ∧
      (0 < censorCount X m ω → ∀ k, ¬ k ≤ ageVec X m ω →
        (g k).toReal = exactMLEVal X m ω k)) := by
  classical
  let n := multiCount X m ω; let u := ageVec X m ω; let nA := censorCount X m ω
  let N := fun k ↦ empCount X k m ω
  let s : Finset (Fin d → ℕ) := (Finset.range n).image (fun i ↦ X i ω)
  let s₁ := s.filter (fun k ↦ k ≤ u); let s₂ := s.filter (fun k ↦ ¬ k ≤ u)
  have hs : ∀ i < n, X i ω ∈ s := fun i hi ↦ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  have hmem_s : ∀ k, k ∈ s ↔ 0 < N k := fun k ↦ by
    simp only [s, Finset.mem_image, Finset.mem_range, empCount_pos_iff, N, n]
  have hs₁_sub : s₁ ⊆ boxIic u := fun k hk ↦ mem_boxIic.mpr (Finset.mem_filter.mp hk).2
  have hs₂_sub : ∀ k ∈ s₂, k ∈ censorSet u := fun k hk ↦
    mem_censorSet.mpr (Finset.mem_filter.mp hk).2
  have hs₁_sumN : ∑ k ∈ s₁, (N k : ℝ) = (n : ℝ) - (nA : ℝ) := by
    have hbox : ∑ k ∈ boxIic u, (N k : ℝ) = ∑ k ∈ s₁, (N k : ℝ) :=
      (Finset.sum_subset hs₁_sub fun k hk hnot ↦ by
        simp [Nat.eq_zero_of_not_pos fun hp ↦
          hnot (Finset.mem_filter.mpr ⟨(hmem_s k).mpr hp, mem_boxIic.mp hk⟩)]).symm
    have hpart : (∑ k ∈ boxIic u, (N k : ℝ)) + (nA : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_empCount_boxIic_add_censorCount X m ω
    linarith
  have hs₂_sumN : ∑ k ∈ s₂, (N k : ℝ) = (nA : ℝ) := by
    have htot : ∑ k ∈ s, (N k : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_empCount_eq_multiCount X m ω hs
    linarith [Finset.sum_filter_add_sum_filter_not s (fun k ↦ k ≤ u) (fun k ↦ (N k : ℝ))]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnA1_pos : (0 : ℝ) < (nA : ℝ) + 1 := by positivity
  have h0_pos : 0 < npLikelihood X m ω g₀ := by
    rw [npLikelihood_pos_iff]; refine ⟨fun i hi ↦ ?_, by rw [h0_tail]; positivity⟩
    have hNk := empCount_pos_iff.mpr ⟨i, hi, rfl⟩
    by_cases hle : X i ω ≤ u <;> [rw [h0_le _ hle]; rw [h0_nle _ hle hNk]] <;> positivity
  have hgibbs : ∀ g : PMF (Fin d → ℕ),
      (∀ i < n, 0 < (g (X i ω)).toReal) → 0 < upperTailProb g u →
      npLogLik X m ω g ≤ npLogLik X m ω g₀ ∧
        (npLogLik X m ω g = npLogLik X m ω g₀ ↔
          (∀ k ≤ u, (g k).toReal = (N k : ℝ) / ((n : ℝ) + 1)) ∧
          upperTailProb g u = ((nA : ℝ) + 1) / ((n : ℝ) + 1) ∧
          (0 < nA → ∀ k, ¬ k ≤ u → (g k).toReal = exactMLEVal X m ω k)) := fun g hg_obs hg_tail ↦ by
    have hg_pos_s : ∀ k ∈ s, 0 < (g k).toReal := fun k hk ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk; exact hg_obs i (Finset.mem_range.mp hi)
    let q₁ := fun k ↦ (g k).toReal / ((N k : ℝ) / ((n : ℝ) + 1))
    let q₂ := fun k ↦ ((g k).toReal / upperTailProb g u) / ((N k : ℝ) / (nA : ℝ))
    let q₃ := upperTailProb g u / (((nA : ℝ) + 1) / ((n : ℝ) + 1))
    have hw₁ : ∀ k ∈ s₁, (0 : ℝ) < (N k : ℝ) := fun k hk ↦
      Nat.cast_pos.mpr ((hmem_s k).mp (Finset.mem_filter.mp hk).1)
    have hq₁ : ∀ k ∈ s₁, 0 < q₁ k := fun k hk ↦
      div_pos (hg_pos_s k (Finset.mem_filter.mp hk).1) (div_pos (hw₁ k hk) hn1_pos)
    have hw₂ : ∀ k ∈ s₂, (0 : ℝ) < (N k : ℝ) := fun k hk ↦
      Nat.cast_pos.mpr ((hmem_s k).mp (Finset.mem_filter.mp hk).1)
    have hnA_of_s₂ : ∀ k ∈ s₂, (0 : ℝ) < (nA : ℝ) := fun k hk ↦ Nat.cast_pos.mpr
      (lt_of_lt_of_le ((hmem_s k).mp (Finset.mem_filter.mp hk).1)
        (empCount_le_censorCount_of_not_le X (Finset.mem_filter.mp hk).2))
    have hq₂ : ∀ k ∈ s₂, 0 < q₂ k := fun k hk ↦ div_pos
      (div_pos (hg_pos_s k (Finset.mem_filter.mp hk).1) hg_tail)
      (div_pos (hw₂ k hk) (hnA_of_s₂ k hk))
    have hq₃ : 0 < q₃ := div_pos hg_tail (div_pos hnA1_pos hn1_pos)
    let T1 := ∑ k ∈ s₁, (N k : ℝ) * Real.log (q₁ k)
    let T2 := ∑ k ∈ s₂, (N k : ℝ) * Real.log (q₂ k)
    let T3 := ((nA : ℝ) + 1) * Real.log q₃
    have hdiff : npLogLik X m ω g - npLogLik X m ω g₀ = T1 + T2 + T3 := by
      rw [npLogLik_eq_sum_empCount X m ω g hs, npLogLik_eq_sum_empCount X m ω g₀ hs]
      have hsp : (∑ k ∈ s, (N k : ℝ) * Real.log (g k).toReal) -
          (∑ k ∈ s, (N k : ℝ) * Real.log (g₀ k).toReal) =
          (∑ k ∈ s₁, (N k : ℝ) * (Real.log (g k).toReal - Real.log (g₀ k).toReal)) +
          (∑ k ∈ s₂, (N k : ℝ) * (Real.log (g k).toReal - Real.log (g₀ k).toReal)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not s (fun k ↦ k ≤ u)]
        simp only [s₁, s₂, mul_sub]
      have h1 : ∑ k ∈ s₁, (N k : ℝ) * (Real.log (g k).toReal - Real.log (g₀ k).toReal) = T1 :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [h0_le k (Finset.mem_filter.mp hk).2, Real.log_div
            (hg_pos_s k (Finset.mem_filter.mp hk).1).ne' (div_pos (hw₁ k hk) hn1_pos).ne']
      have h2 : ∑ k ∈ s₂, (N k : ℝ) * (Real.log (g k).toReal - Real.log (g₀ k).toReal) =
          T2 + (nA : ℝ) * Real.log q₃ := by
        have hsum2 : ∑ k ∈ s₂, (N k : ℝ) * (Real.log (g k).toReal - Real.log (g₀ k).toReal) =
            ∑ k ∈ s₂, ((N k : ℝ) * Real.log (q₂ k) + (N k : ℝ) * Real.log q₃) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk_s := (Finset.mem_filter.mp hk).1; have hnA_pos := hnA_of_s₂ k hk
            have hg0_eq : (g₀ k).toReal =
                ((N k : ℝ) / (nA : ℝ)) * (((nA : ℝ) + 1) / ((n : ℝ) + 1)) := by
              rw [h0_nle k (Finset.mem_filter.mp hk).2 ((hmem_s k).mp hk_s)]
              change (N k : ℝ) / ((n : ℝ) + 1) * (1 + 1 / (nA : ℝ)) = _
              field_simp [hn1_pos.ne', hnA_pos.ne']
            have hg0_pos : 0 < (g₀ k).toReal := by
              rw [hg0_eq]; exact mul_pos (div_pos (hw₂ k hk) hnA_pos) (div_pos hnA1_pos hn1_pos)
            rw [← mul_add, ← Real.log_mul (hq₂ k hk).ne' hq₃.ne',
              ← Real.log_div (hg_pos_s k hk_s).ne' hg0_pos.ne']
            congr 2; dsimp only [q₂, q₃]; rw [hg0_eq]
            field_simp [hg_tail.ne', (hw₂ k hk).ne', hnA_pos.ne', hnA1_pos.ne', hn1_pos.ne']
        rw [hsum2, Finset.sum_add_distrib, ← Finset.sum_mul, hs₂_sumN]
      have h3 : Real.log (upperTailProb g u) - Real.log (upperTailProb g₀ u) = Real.log q₃ := by
        rw [h0_tail, ← Real.log_div hg_tail.ne' (div_pos hnA1_pos hn1_pos).ne']
      linarith [hsp, h1, h2, h3, show T3 = (nA : ℝ) * Real.log q₃ + Real.log q₃ by
        dsimp only [T3]; ring]
    obtain ⟨hB1_raw, hE1_raw⟩ := sum_mul_log_le_and_eq_iff hw₁ hq₁
    obtain ⟨hB2_raw, hE2_raw⟩ := sum_mul_log_le_and_eq_iff hw₂ hq₂
    have hL1 : ∑ k ∈ s₁, (N k : ℝ) * (q₁ k - 1) =
        ((n : ℝ) + 1) * (∑ k ∈ s₁, (g k).toReal) - ((n : ℝ) - (nA : ℝ)) := by
      rw [Finset.sum_congr rfl fun k hk ↦ show (N k : ℝ) * (q₁ k - 1) =
          ((n : ℝ) + 1) * (g k).toReal - (N k : ℝ) by
            dsimp only [q₁]; field_simp [(hw₁ k hk).ne', hn1_pos.ne'],
        Finset.sum_sub_distrib, ← Finset.mul_sum, hs₁_sumN]
    have hL2 : ∑ k ∈ s₂, (N k : ℝ) * (q₂ k - 1) =
        (nA : ℝ) / upperTailProb g u * (∑ k ∈ s₂, (g k).toReal) - (nA : ℝ) := by
      rw [Finset.sum_congr rfl fun k hk ↦ show (N k : ℝ) * (q₂ k - 1) =
          (nA : ℝ) / upperTailProb g u * (g k).toReal - (N k : ℝ) by
            dsimp only [q₂]; field_simp [(hw₂ k hk).ne', (hnA_of_s₂ k hk).ne', hg_tail.ne'],
        Finset.sum_sub_distrib, ← Finset.mul_sum, hs₂_sumN]
    have hB1 : T1 ≤ ((n : ℝ) + 1) * (∑ k ∈ s₁, (g k).toReal) - ((n : ℝ) - (nA : ℝ)) :=
      hL1 ▸ hB1_raw
    have hs₁_le : ∑ k ∈ s₁, (g k).toReal ≤ 1 - upperTailProb g u := by
      rw [upperTailProb_def, sub_sub_cancel]
      exact Finset.sum_le_sum_of_subset_of_nonneg hs₁_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hB1' := sub_le_sub_right (mul_le_mul_of_nonneg_left hs₁_le hn1_pos.le) ((n : ℝ) - (nA : ℝ))
    have hB2 : T2 ≤ (nA : ℝ) / upperTailProb g u * (∑ k ∈ s₂, (g k).toReal) - (nA : ℝ) :=
      hL2 ▸ hB2_raw
    have hB2' : (nA : ℝ) / upperTailProb g u * (∑ k ∈ s₂, (g k).toReal) - (nA : ℝ) ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left (sum_le_upperTailProb g hs₂_sub)
        (div_nonneg (Nat.cast_nonneg nA) hg_tail.le)
      rw [div_mul_cancel₀ _ hg_tail.ne'] at h1; linarith
    have hL3 : ((nA : ℝ) + 1) * (q₃ - 1) = ((n : ℝ) + 1) * upperTailProb g u - ((nA : ℝ) + 1) := by
      dsimp only [q₃]; field_simp [hnA1_pos.ne', hn1_pos.ne']
    have hB3 : T3 ≤ ((n : ℝ) + 1) * upperTailProb g u - ((nA : ℝ) + 1) :=
      hL3 ▸ mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq₃) hnA1_pos.le
    refine ⟨by linarith [hdiff, hB1, hB1', hB2, hB2', hB3], ⟨fun heq ↦ ?_,
      fun ⟨hg_le, hg_tail_eq, hg_nle⟩ ↦ ?_⟩⟩
    · have hT1_eq : T1 = ∑ k ∈ s₁, (N k : ℝ) * (q₁ k - 1) := by rw [hL1]; linarith
      have hT2_eq : T2 = ∑ k ∈ s₂, (N k : ℝ) * (q₂ k - 1) := by rw [hL2]; linarith
      have hT3_eq : T3 = ((nA : ℝ) + 1) * (q₃ - 1) := by rw [hL3]; linarith
      have hs₁_eq : ∑ k ∈ s₁, (g k).toReal = 1 - upperTailProb g u :=
        mul_left_cancel₀ hn1_pos.ne' (by linarith)
      have hB2'_eq : (nA : ℝ) / upperTailProb g u * (∑ k ∈ s₂, (g k).toReal) = (nA : ℝ) := by
        linarith
      have hq₃_eq : q₃ = 1 := by
        by_contra hne
        linarith [mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hq₃ hne) hnA1_pos, hT3_eq]
      have hTg_eq : upperTailProb g u = ((nA : ℝ) + 1) / ((n : ℝ) + 1) :=
        (div_eq_one_iff_eq (div_pos hnA1_pos hn1_pos).ne').mp hq₃_eq
      refine ⟨fun k hk ↦ ?_, hTg_eq, fun hc k hk ↦ ?_⟩
      · by_cases hks : k ∈ s₁
        · exact (div_eq_one_iff_eq (div_pos (hw₁ k hks) hn1_pos).ne').mp (hE1_raw.mp hT1_eq k hks)
        · have hNk0 : N k = 0 := Nat.eq_zero_of_not_pos fun hp ↦
            hks (Finset.mem_filter.mpr ⟨(hmem_s k).mpr hp, hk⟩)
          have hadd := Finset.sum_sdiff hs₁_sub (f := fun j ↦ (g j).toReal)
          rw [upperTailProb_def, sub_sub_cancel] at hs₁_eq
          have hgk0 : (g k).toReal = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp (by linarith)
              k (Finset.mem_sdiff.mpr ⟨mem_boxIic.mpr hk, hks⟩)
          simp [hgk0, hNk0]
      · have hnA_pos : (0 : ℝ) < (nA : ℝ) := Nat.cast_pos.mpr hc
        have hs₂_eq : ∑ j ∈ s₂, (g j).toReal = upperTailProb g u :=
          mul_left_cancel₀ (div_pos hnA_pos hg_tail).ne'
            (by rw [hB2'_eq, div_mul_cancel₀ _ hg_tail.ne'])
        rw [exactMLEVal_def, ite_eq_right hk]
        by_cases hks : k ∈ s₂
        · have hgk : (g k).toReal = (N k : ℝ) / (nA : ℝ) * upperTailProb g u :=
            (div_eq_iff hg_tail.ne').mp <| (div_eq_one_iff_eq (div_pos (hw₂ k hks) hnA_pos).ne').mp
              (hE2_raw.mp hT2_eq k hks)
          rw [hgk, hTg_eq]; change _ = (N k : ℝ) / ((n : ℝ) + 1) * (1 + 1 / (nA : ℝ))
          field_simp [hn1_pos.ne', hnA_pos.ne']
        · have hNk0 : N k = 0 := Nat.eq_zero_of_not_pos fun hp ↦
            hks (Finset.mem_filter.mpr ⟨(hmem_s k).mpr hp, hk⟩)
          have hsum_tail : HasSum (fun j ↦ if j ∈ censorSet u then (g j).toReal else 0)
              (∑ j ∈ s₂, if j ∈ censorSet u then (g j).toReal else 0) := by
            rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left (hs₂_sub j hj), hs₂_eq]
            exact hasSum_upperTailProb g u
          have hgk0 := eq_zero_of_hasSum_eq_sum_of_nonneg
            (fun _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]) hsum_tail hks
          rw [ite_eq_left (mem_censorSet.mpr hk)] at hgk0
          change (g k).toReal = (N k : ℝ) / ((n : ℝ) + 1) * (1 + 1 / (nA : ℝ))
          rw [hgk0, hNk0, Nat.cast_zero, zero_div, zero_mul]
    · rw [npLogLik_eq_sum_empCount X m ω g hs, npLogLik_eq_sum_empCount X m ω g₀ hs,
        hg_tail_eq, h0_tail]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hkle : k ≤ u
      · rw [hg_le k hkle, h0_le k hkle]
      · have hNk := (hmem_s k).mp hk
        rw [hg_nle (lt_of_lt_of_le hNk (empCount_le_censorCount_of_not_le X hkle)) k hkle,
          exactMLEVal_def, ite_eq_right hkle, h0_nle k hkle hNk]
  refine ⟨h0_pos, fun g ↦ ?_, fun g ↦ ⟨fun heq ↦ ?_, fun ⟨hg_le, hg_tail, hg_nle⟩ ↦ ?_⟩⟩
  · by_cases hpos : 0 < npLikelihood X m ω g
    · obtain ⟨hobs, htail⟩ := npLikelihood_pos_iff.mp hpos
      have hlog := (hgibbs g hobs htail).1
      rw [npLogLik_eq_log_npLikelihood hobs htail,
        npLogLik_eq_log_npLikelihood (npLikelihood_pos_iff.mp h0_pos).1
          (npLikelihood_pos_iff.mp h0_pos).2] at hlog
      exact (Real.log_le_log_iff hpos h0_pos).mp hlog
    · rw [le_antisymm (not_lt.mp hpos) (npLikelihood_nonneg X m ω g)]; exact h0_pos.le
  · obtain ⟨hobs, htail⟩ := npLikelihood_pos_iff.mp (heq ▸ h0_pos)
    exact (hgibbs g hobs htail).2.mp <| by
      rw [npLogLik_eq_log_npLikelihood hobs htail,
        npLogLik_eq_log_npLikelihood (npLikelihood_pos_iff.mp h0_pos).1
          (npLikelihood_pos_iff.mp h0_pos).2, heq]
  · rw [npLikelihood_def, npLikelihood_def, hg_tail, h0_tail]; congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hNk := empCount_pos_iff.mpr ⟨i, Finset.mem_range.mp hi, rfl⟩
    by_cases hkle : X i ω ≤ u
    · rw [hg_le _ hkle, h0_le _ hkle]
    · rw [hg_nle (lt_of_lt_of_le hNk (empCount_le_censorCount_of_not_le X hkle)) _ hkle,
        exactMLEVal_def, ite_eq_right hkle, h0_nle _ hkle hNk]

private lemma npLogLik_le_and_eq_iff (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω}
    {g g₀ : PMF (Fin d → ℕ)} (h0_pos : 0 < npLikelihood X m ω g₀)
    (hobs : ∀ i < multiCount X m ω, 0 < (g (X i ω)).toReal)
    (htail : 0 < upperTailProb g (ageVec X m ω)) :
    (npLogLik X m ω g ≤ npLogLik X m ω g₀ ↔ npLikelihood X m ω g ≤ npLikelihood X m ω g₀) ∧
    (npLogLik X m ω g = npLogLik X m ω g₀ ↔ npLikelihood X m ω g = npLikelihood X m ω g₀) := by
  have hg_pos := npLikelihood_pos_iff.mpr ⟨hobs, htail⟩
  rw [npLogLik_eq_log_npLikelihood hobs htail,
    npLogLik_eq_log_npLikelihood (npLikelihood_pos_iff.mp h0_pos).1
      (npLikelihood_pos_iff.mp h0_pos).2]
  exact ⟨Real.log_le_log_iff hg_pos h0_pos, Real.log_injOn_pos.eq_iff hg_pos h0_pos⟩

private lemma exactMLEPMF_max_spec [NeZero d] (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) :
    0 < npLikelihood X m ω (exactMLEPMF X m ω) ∧
    (∀ g, npLikelihood X m ω g ≤ npLikelihood X m ω (exactMLEPMF X m ω)) ∧
    (∀ g, npLikelihood X m ω g = npLikelihood X m ω (exactMLEPMF X m ω) ↔
      (∀ k ≤ ageVec X m ω,
        (g k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)) ∧
      upperTailProb g (ageVec X m ω) =
        ((censorCount X m ω : ℝ) + 1) / ((multiCount X m ω : ℝ) + 1) ∧
      (0 < censorCount X m ω → ∀ k, ¬ k ≤ ageVec X m ω →
        (g k).toReal = exactMLEVal X m ω k)) :=
  npLikelihood_max_spec X m ω (fun _ hk ↦ exactMLEPMF_apply_of_le X hk)
    (fun k hk hNk ↦ by
      have hc := lt_of_lt_of_le hNk (empCount_le_censorCount_of_not_le X hk)
      rw [exactMLEPMF_apply_of_censorCount_pos X hc, exactMLEVal_def, ite_eq_right hk])
    (upperTailProb_exactMLEPMF X m ω)

/-- Proposition `\label{prop:exact-mle}` (global likelihood maximization):
`exactMLEPMF X m ω` maximizes `npLikelihood X m ω` over all `PMF (Fin d → ℕ)`. -/
theorem npLikelihood_le_exactMLE [NeZero d] (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    (g : PMF (Fin d → ℕ)) : npLikelihood X m ω g ≤ npLikelihood X m ω (exactMLEPMF X m ω) :=
  (exactMLEPMF_max_spec X m ω).2.1 g

/-- Proposition `\label{prop:exact-mle}` (Case 1, unique maximizer of $L_m$ when
$N_{A(U_m)}(m) > 0$). -/
theorem npLikelihood_eq_exactMLE_iff [NeZero d] (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω}
    (hc : 0 < censorCount X m ω) (g : PMF (Fin d → ℕ)) :
    npLikelihood X m ω g = npLikelihood X m ω (exactMLEPMF X m ω) ↔ g = exactMLEPMF X m ω := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨hgle, _, hgnle⟩ := ((exactMLEPMF_max_spec X m ω).2.2 g).mp heq
  refine pmf_ext_toReal fun k ↦ ?_
  by_cases hk : k ≤ ageVec X m ω
  · rw [hgle k hk, exactMLEPMF_apply_of_le X hk]
  · rw [hgnle hc k hk, exactMLEPMF_apply_of_censorCount_pos X hc]

/-- Proposition `\label{prop:exact-mle}` (log-likelihood maximization on the positive-likelihood
domain). -/
theorem npLogLik_le_exactMLE [NeZero d] (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω)
    {g : PMF (Fin d → ℕ)} (hobs : ∀ i < multiCount X m ω, 0 < (g (X i ω)).toReal)
    (htail : 0 < upperTailProb g (ageVec X m ω)) :
    npLogLik X m ω g ≤ npLogLik X m ω (exactMLEPMF X m ω) :=
  (npLogLik_le_and_eq_iff X (exactMLEPMF_max_spec X m ω).1 hobs htail).1.mpr
    (npLikelihood_le_exactMLE X m ω g)

/-- Proposition `\label{prop:exact-mle}` (Case 1, unique maximizer of $\ell_m$ when
$N_{A(U_m)}(m) > 0$). -/
theorem npLogLik_eq_exactMLE_iff [NeZero d] (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω}
    (hc : 0 < censorCount X m ω) {g : PMF (Fin d → ℕ)}
    (hobs : ∀ i < multiCount X m ω, 0 < (g (X i ω)).toReal)
    (htail : 0 < upperTailProb g (ageVec X m ω)) :
    npLogLik X m ω g = npLogLik X m ω (exactMLEPMF X m ω) ↔ g = exactMLEPMF X m ω :=
  (npLogLik_le_and_eq_iff X (exactMLEPMF_max_spec X m ω).1 hobs htail).2.trans
    (npLikelihood_eq_exactMLE_iff X hc g)

private lemma censorCount_eq_zero_max_spec (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω}
    (hc : censorCount X m ω = 0) {g₀ : PMF (Fin d → ℕ)}
    (h0_le : ∀ k ≤ ageVec X m ω,
      (g₀ k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1))
    (h0_tail : upperTailProb g₀ (ageVec X m ω) = 1 / ((multiCount X m ω : ℝ) + 1)) :
    0 < npLikelihood X m ω g₀ ∧
    (∀ g, npLikelihood X m ω g ≤ npLikelihood X m ω g₀) ∧
    (∀ g, npLikelihood X m ω g = npLikelihood X m ω g₀ ↔
      (∀ k ≤ ageVec X m ω,
        (g k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)) ∧
      upperTailProb g (ageVec X m ω) = 1 / ((multiCount X m ω : ℝ) + 1)) := by
  have hspec := npLikelihood_max_spec X m ω h0_le
    (fun _ hk hNk ↦ absurd (empCount_eq_zero_of_censorCount_eq_zero hc hk) hNk.ne')
    (by simpa [hc] using h0_tail)
  exact ⟨hspec.1, hspec.2.1, fun g ↦ by simpa [hc] using hspec.2.2 g⟩

/-- Proposition `\label{prop:exact-mle}` (Case 2, $N_{A(U_m)}(m) = 0$): any pmf `g₀` with
$g_0(k) = N_k(m)/(n+1)$ for $k \le_d U_m$ and $\overline{F}_{g_0}(U_m) = 1/(n+1)$ maximizes
$L_m$ over all pmfs. -/
theorem npLikelihood_le_of_censorCount_eq_zero (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω}
    (hc : censorCount X m ω = 0) {g₀ : PMF (Fin d → ℕ)}
    (h0_le : ∀ k ≤ ageVec X m ω,
      (g₀ k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1))
    (h0_tail : upperTailProb g₀ (ageVec X m ω) = 1 / ((multiCount X m ω : ℝ) + 1))
    (g : PMF (Fin d → ℕ)) : npLikelihood X m ω g ≤ npLikelihood X m ω g₀ :=
  (censorCount_eq_zero_max_spec X hc h0_le h0_tail).2.1 g

/-- Proposition `\label{prop:exact-mle}` (Case 2, $N_{A(U_m)}(m) = 0$, characterization of all
maximizers of $L_m$). -/
theorem npLikelihood_eq_of_censorCount_eq_zero_iff (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω}
    (hc : censorCount X m ω = 0) {g₀ : PMF (Fin d → ℕ)}
    (h0_le : ∀ k ≤ ageVec X m ω,
      (g₀ k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1))
    (h0_tail : upperTailProb g₀ (ageVec X m ω) = 1 / ((multiCount X m ω : ℝ) + 1))
    (g : PMF (Fin d → ℕ)) :
    npLikelihood X m ω g = npLikelihood X m ω g₀ ↔
      (∀ k ≤ ageVec X m ω,
        (g k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)) ∧
      upperTailProb g (ageVec X m ω) = 1 / ((multiCount X m ω : ℝ) + 1) :=
  (censorCount_eq_zero_max_spec X hc h0_le h0_tail).2.2 g

/-- Proposition `\label{prop:exact-mle}` (Case 2, log-likelihood maximization when
$N_{A(U_m)}(m) = 0$). -/
theorem npLogLik_le_of_censorCount_eq_zero (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω}
    (hc : censorCount X m ω = 0) {g₀ : PMF (Fin d → ℕ)}
    (h0_le : ∀ k ≤ ageVec X m ω,
      (g₀ k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1))
    (h0_tail : upperTailProb g₀ (ageVec X m ω) = 1 / ((multiCount X m ω : ℝ) + 1))
    {g : PMF (Fin d → ℕ)} (hobs : ∀ i < multiCount X m ω, 0 < (g (X i ω)).toReal)
    (htail : 0 < upperTailProb g (ageVec X m ω)) :
    npLogLik X m ω g ≤ npLogLik X m ω g₀ :=
  (npLogLik_le_and_eq_iff X (censorCount_eq_zero_max_spec X hc h0_le h0_tail).1 hobs htail).1.mpr
    (npLikelihood_le_of_censorCount_eq_zero X hc h0_le h0_tail g)

/-- Proposition `\label{prop:exact-mle}` (Case 2, log-likelihood maximizer characterization when
$N_{A(U_m)}(m) = 0$). -/
theorem npLogLik_eq_of_censorCount_eq_zero_iff (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω}
    (hc : censorCount X m ω = 0) {g₀ : PMF (Fin d → ℕ)}
    (h0_le : ∀ k ≤ ageVec X m ω,
      (g₀ k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1))
    (h0_tail : upperTailProb g₀ (ageVec X m ω) = 1 / ((multiCount X m ω : ℝ) + 1))
    {g : PMF (Fin d → ℕ)} (hobs : ∀ i < multiCount X m ω, 0 < (g (X i ω)).toReal)
    (htail : 0 < upperTailProb g (ageVec X m ω)) :
    npLogLik X m ω g = npLogLik X m ω g₀ ↔
      (∀ k ≤ ageVec X m ω,
        (g k).toReal = (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)) ∧
      upperTailProb g (ageVec X m ω) = 1 / ((multiCount X m ω : ℝ) + 1) :=
  (npLogLik_le_and_eq_iff X (censorCount_eq_zero_max_spec X hc h0_le h0_tail).1 hobs htail).2.trans
    (npLikelihood_eq_of_censorCount_eq_zero_iff X hc h0_le h0_tail g)

/-- Non-uniqueness in Case 2 of Proposition `\label{prop:exact-mle}` (L1909--1910, L1941--1942):
whenever $d \ge 1$ and $N_{A(U_m)}(m) = 0$, there exist two distinct global maximizers of $L_m$. -/
theorem exists_two_maximizers_of_censorCount_eq_zero [NeZero d] (X : ℕ → Ω → Fin d → ℕ)
    {m : Fin d → ℕ} {ω : Ω} (hc : censorCount X m ω = 0) :
    ∃ g₁ g₂ : PMF (Fin d → ℕ), g₁ ≠ g₂ ∧
      (∀ g, npLikelihood X m ω g ≤ npLikelihood X m ω g₁) ∧
      (∀ g, npLikelihood X m ω g ≤ npLikelihood X m ω g₂) := by
  let u := ageVec X m ω; let w₂ : Fin d → ℕ := fun j ↦ u j + 2
  have hw₂_mem : w₂ ∈ censorSet u := mem_censorSet_iff_exists_lt.mpr ⟨0, by dsimp [w₂]; omega⟩
  have hw_ne : w₂ ≠ censorWitness u := fun heq ↦ by
    have h0 := congr_fun heq 0; simp only [w₂, censorWitness_apply] at h0; omega
  let g₂ := mkMLEPMF X m ω w₂ hw₂_mem
  have hg₂_le : ∀ k ≤ u, (g₂ k).toReal =
      (empCount X k m ω : ℝ) / ((multiCount X m ω : ℝ) + 1) := fun k hk ↦ by
    change (ENNReal.ofReal (exactMLEFunWith X m ω w₂ k)).toReal = _
    rw [ENNReal.toReal_ofReal (exactMLEFunWith_nonneg X m ω w₂ k)]
    simp [exactMLEFunWith, hc, hk, u]
  have hg₂_tail : upperTailProb g₂ u = 1 / ((multiCount X m ω : ℝ) + 1) := by
    have hpart : ∑ k ∈ boxIic u, (empCount X k m ω : ℝ) = (multiCount X m ω : ℝ) := by
      have h := sum_empCount_boxIic_add_censorCount X m ω; rw [hc, add_zero] at h; exact_mod_cast h
    have hn1 : (multiCount X m ω : ℝ) + 1 ≠ 0 := by positivity
    rw [upperTailProb_def, Finset.sum_congr rfl fun k hk ↦ hg₂_le k (mem_boxIic.mp hk),
      ← Finset.sum_div, hpart]
    field_simp [hn1]; ring
  refine ⟨exactMLEPMF X m ω, g₂, fun heq ↦ ?_, npLikelihood_le_exactMLE X m ω,
    npLikelihood_le_of_censorCount_eq_zero X hc hg₂_le hg₂_tail⟩
  have hval := congrArg (fun p : PMF (Fin d → ℕ) ↦ (p w₂).toReal) heq
  rw [exactMLEPMF_apply_toReal_eq, ite_eq_right (by omega),
    ite_eq_right (mem_censorSet.mp hw₂_mem), ite_eq_right hw_ne] at hval
  change 0 = (ENNReal.ofReal (exactMLEFunWith X m ω w₂ w₂)).toReal at hval
  rw [ENNReal.toReal_ofReal (exactMLEFunWith_nonneg X m ω w₂ w₂)] at hval
  dsimp only [exactMLEFunWith] at hval
  rw [ite_eq_right (by omega), ite_eq_right (mem_censorSet.mp hw₂_mem), ite_eq_left rfl] at hval
  linarith [show (0 : ℝ) < 1 / ((multiCount X m ω : ℝ) + 1) by positivity]

end ExactMLE

/-! ### Boundary Comparison, Exact MLE CLT, and Embedded Conversion (Section 5) -/

section ExactMLEAsymptotics

/-- Remark `\label{rem:fhat-ftilde}` (lower box): when $N(m) > 0$ and $k \le_d U_m$,
$\widehat{f}(k; m) = \widetilde{f}(k; m) \frac{n}{n + 1}$. -/
theorem exactMLEPMF_eq_empEstimator_mul_of_le {Ω : Type*} {d : ℕ} [NeZero d]
    (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω} (hn : 0 < multiCount X m ω)
    {k : Fin d → ℕ} (hk : k ≤ ageVec X m ω) :
    (exactMLEPMF X m ω k).toReal =
      empEstimator X k m ω * ((multiCount X m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)) := by
  have hn_ne : (multiCount X m ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [exactMLEPMF_apply_of_le X hk, empEstimator_def]; field_simp [hn_ne]

/-- Remark `\label{rem:fhat-ftilde}` (censoring set): when $N(m) > 0$, $N_{A(U_m)}(m) > 0$, and
$k \not\le_d U_m$,
$\widehat{f}(k; m) = \widetilde{f}(k; m) \frac{n}{n + 1} \bigl(1 + \frac{1}{N_{A(U_m)}(m)}\bigr)$.
-/
theorem exactMLEPMF_eq_empEstimator_mul_of_not_le {Ω : Type*} {d : ℕ} [NeZero d]
    (X : ℕ → Ω → Fin d → ℕ) {m : Fin d → ℕ} {ω : Ω} (hn : 0 < multiCount X m ω)
    (hc : 0 < censorCount X m ω) {k : Fin d → ℕ} (hk : ¬ k ≤ ageVec X m ω) :
    (exactMLEPMF X m ω k).toReal =
      empEstimator X k m ω * ((multiCount X m ω : ℝ) / ((multiCount X m ω : ℝ) + 1)) *
        (1 + 1 / (censorCount X m ω : ℝ)) := by
  have hn_ne : (multiCount X m ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [exactMLEPMF_apply_of_censorCount_pos X hc, exactMLEVal_def, ite_eq_right hk, empEstimator_def]
  field_simp [hn_ne]

/-- Uniform $1 / (N(m) + 1)$ comparison bound (`\label{rem:fhat-ftilde}`): for **any** global
maximizer `fhat` of `npLikelihood X m ω` and every $k \in \mathbb{N}^d$,
$|\widehat{f}(k; m) - \widetilde{f}(k; m)| \le \frac{1}{N(m) + 1}$. -/
theorem abs_maximizer_sub_empEstimator_le {Ω : Type*} {d : ℕ} [NeZero d]
    (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) {fhat : PMF (Fin d → ℕ)}
    (hmax : ∀ g : PMF (Fin d → ℕ), npLikelihood X m ω g ≤ npLikelihood X m ω fhat)
    (k : Fin d → ℕ) :
    |(fhat k).toReal - empEstimator X k m ω| ≤ 1 / ((multiCount X m ω : ℝ) + 1) := by
  let n := multiCount X m ω; let u := ageVec X m ω; let nA := censorCount X m ω
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases eq_or_ne n 0 with hn0 | hnne
  · rw [empEstimator_eq_zero_of_multiCount_zero hn0, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg,
      show (multiCount X m ω : ℝ) = 0 by exact_mod_cast hn0, zero_add, div_one]
    simpa [pmfToMultiSeq_apply] using pmfToMultiSeq_le_one fhat k
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnne)
    obtain ⟨hf_le, hf_tail, hf_nle⟩ := ((exactMLEPMF_max_spec X m ω).2.2 fhat).mp
      (le_antisymm (npLikelihood_le_exactMLE X m ω fhat) (hmax (exactMLEPMF X m ω)))
    by_cases hk : k ≤ u
    · rw [hf_le k hk, empEstimator_def,
        show (empCount X k m ω : ℝ) / ((n : ℝ) + 1) - (empCount X k m ω : ℝ) / (n : ℝ) =
            -((empCount X k m ω : ℝ) / (n : ℝ)) / ((n : ℝ) + 1) by
          field_simp [hn_pos.ne', hn1_pos.ne']; ring,
        abs_div, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn_pos.le),
        abs_of_pos hn1_pos]
      exact div_le_div_of_nonneg_right
        ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (empCount_le_multiCount X k m ω))) hn1_pos.le
    · by_cases hc : 0 < nA
      · have hnA_pos : (0 : ℝ) < (nA : ℝ) := Nat.cast_pos.mpr hc
        rw [hf_nle hc k hk, exactMLEVal_def, ite_eq_right hk, empEstimator_def,
          show (empCount X k m ω : ℝ) / ((n : ℝ) + 1) * (1 + 1 / (nA : ℝ)) -
              (empCount X k m ω : ℝ) / (n : ℝ) =
              ((empCount X k m ω : ℝ) / (nA : ℝ) - (empCount X k m ω : ℝ) / (n : ℝ)) /
                ((n : ℝ) + 1) by field_simp [hn_pos.ne', hn1_pos.ne', hnA_pos.ne']; ring]
        have h1 : (empCount X k m ω : ℝ) / (n : ℝ) ≤ (empCount X k m ω : ℝ) / (nA : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnA_pos
            (Nat.cast_le.mpr (censorCount_le_multiCount X m ω))
        have h2 : (empCount X k m ω : ℝ) / (nA : ℝ) ≤ 1 :=
          (div_le_one hnA_pos).mpr (Nat.cast_le.mpr (empCount_le_censorCount_of_not_le X hk))
        have h3 : 0 ≤ (empCount X k m ω : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
        rw [abs_div, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_pos hn1_pos]
        exact div_le_div_of_nonneg_right (by linarith) hn1_pos.le
      · have hc0 : nA = 0 := Nat.eq_zero_of_not_pos hc
        have htail1 : upperTailProb fhat u = 1 / ((n : ℝ) + 1) := by
          simpa [show (censorCount X m ω : ℝ) = 0 by exact_mod_cast hc0] using hf_tail
        rw [empEstimator_def, empCount_eq_zero_of_censorCount_eq_zero hc0 hk, Nat.cast_zero,
          zero_div, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg, ← htail1]
        exact le_upperTailProb_of_mem_censorSet fhat (mem_censorSet.mpr hk)

/-- Specialization of the uniform $1 / (N(m) + 1)$ bound (`\label{rem:fhat-ftilde}`) to
`exactMLEPMF`. -/
theorem abs_exactMLEPMF_sub_empEstimator_le {Ω : Type*} {d : ℕ} [NeZero d]
    (X : ℕ → Ω → Fin d → ℕ) (m : Fin d → ℕ) (ω : Ω) (k : Fin d → ℕ) :
    |(exactMLEPMF X m ω k).toReal - empEstimator X k m ω| ≤
      1 / ((multiCount X m ω : ℝ) + 1) :=
  abs_maximizer_sub_empEstimator_le X m ω (npLikelihood_le_exactMLE X m ω) k

/-- Theorem `\label{thm:clt-fhat}` (general selection form): **any** a.e.-measurable selection
`fhat` of nonparametric MLE maximizers satisfies the same finite-dimensional CLT as
$\widetilde{f}_r(m)$. -/
theorem tendstoInDistribution_of_isMLE
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d r : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam) {m : ℕ → Fin d → ℕ} (hm : TendstoAlongDir m lam)
    (pts : Fin r → Fin d → ℕ) {fhat : ℕ → Ω → PMF (Fin d → ℕ)}
    (hfhat_aem : ∀ t (i : Fin r), AEMeasurable (fun ω ↦ (fhat t ω (pts i)).toReal) P)
    (hfhat_max : ∀ t ω (g : PMF (Fin d → ℕ)),
      npLikelihood X (m t) ω g ≤ npLikelihood X (m t) ω (fhat t ω))
    {Z : Ω' → EuclideanSpace ℝ (Fin r)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (empCovMatrix (pmfSeq P (X 0)) (dirRenewalRate lam (coordMean P (X 0))) pts)) P') :
    TendstoInDistribution
      (fun t ω ↦ (√(l1Norm (m t) : ℝ)) •
        (WithLp.toLp 2 fun i : Fin r ↦ (fhat t ω (pts i)).toReal - pmfSeq P (X 0) (pts i)))
      atTop Z (fun _ ↦ P) P' := by
  let f := pmfSeq P (X 0); let μ_lam := dirRenewalRate lam (coordMean P (X 0))
  have hμ_pos : 0 < μ_lam := dirRenewalRate_pos hlam hpos
  let Y_tilde : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun t ω ↦ (√(l1Norm (m t) : ℝ)) •
    (WithLp.toLp 2 fun i : Fin r ↦ empEstimator X (pts i) (m t) ω - f (pts i))
  let Y_hat : ℕ → Ω → EuclideanSpace ℝ (Fin r) := fun t ω ↦ (√(l1Norm (m t) : ℝ)) •
    (WithLp.toLp 2 fun i : Fin r ↦ (fhat t ω (pts i)).toReal - f (pts i))
  have hclt_tilde := tendstoInDistribution_empEstimator hindep hid hint hpos hlam hm pts hZ
  have hY_hat_aem : ∀ t, AEMeasurable (Y_hat t) P := fun t ↦
    (measurable_const_smul _).comp_aemeasurable <|
      (PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable.comp_aemeasurable <|
        AEMeasurable.of_eval fun i ↦ (hfhat_aem t i).sub_const _
  have hdist_bound : ∀ t ω, dist (Y_hat t ω) (Y_tilde t ω) ≤
      √(r : ℝ) * √(l1Norm (m t) : ℝ) / ((multiCount X (m t) ω : ℝ) + 1) := fun t ω ↦ by
    rw [dist_eq_norm, show Y_hat t ω - Y_tilde t ω = (√(l1Norm (m t) : ℝ)) • (WithLp.toLp 2 fun i ↦
        (fhat t ω (pts i)).toReal - empEstimator X (pts i) (m t) ω) by
      ext i; simp only [Y_hat, Y_tilde, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), EuclideanSpace.norm_eq]
    have hsum_le : ∑ i : Fin r,
        ‖(fhat t ω (pts i)).toReal - empEstimator X (pts i) (m t) ω‖ ^ 2 ≤
        (r : ℝ) * (1 / ((multiCount X (m t) ω : ℝ) + 1)) ^ 2 := by
      refine (Finset.sum_le_sum (g := fun _ ↦ (1 / ((multiCount X (m t) ω : ℝ) + 1)) ^ 2)
        fun i _ ↦ ?_).trans_eq (by simp)
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_maximizer_sub_empEstimator_le X (m t) ω (hfhat_max t ω) (pts i)) 2
    have hsqrt_le : √(∑ i : Fin r,
        ‖(fhat t ω (pts i)).toReal - empEstimator X (pts i) (m t) ω‖ ^ 2) ≤
        √(r : ℝ) * (1 / ((multiCount X (m t) ω : ℝ) + 1)) :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq (by positivity)])
    calc √(l1Norm (m t) : ℝ) * √(∑ i : Fin r,
          ‖(fhat t ω (pts i)).toReal - empEstimator X (pts i) (m t) ω‖ ^ 2)
        ≤ √(l1Norm (m t) : ℝ) * (√(r : ℝ) * (1 / ((multiCount X (m t) ω : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = √(r : ℝ) * √(l1Norm (m t) : ℝ) / ((multiCount X (m t) ω : ℝ) + 1) := by ring
  have hae_dist : ∀ᵐ ω ∂P, Tendsto (fun t ↦ dist (Y_hat t ω) (Y_tilde t ω)) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_multiCount_div_l1Norm hindep hid hint hpos hlam hm,
      ae_tendsto_multiCount_atTop hindep hid hint hpos
        (fun u ↦ hm.tendsto_coord_atTop hlam u)] with ω hratio hN_top
    have hinv : Tendsto (fun t ↦ (l1Norm (m t) : ℝ) / (multiCount X (m t) ω : ℝ))
        atTop (𝓝 μ_lam⁻¹) := by simpa only [inv_div] using hratio.inv₀ hμ_pos.ne'
    have hinv_sqrt : Tendsto (fun t ↦ (√(l1Norm (m t) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hm.tendsto_l1Norm_real_atTop)
    have hupper : Tendsto (fun t ↦ √(r : ℝ) * ((l1Norm (m t) : ℝ) / (multiCount X (m t) ω : ℝ)) *
          (√(l1Norm (m t) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hinv.const_mul (√(r : ℝ))).mul hinv_sqrt
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hupper
    filter_upwards [hN_top.eventually_gt_atTop 0,
      hm.tendsto_l1Norm_real_atTop.eventually_gt_atTop 0] with t hNt hLt
    have hNt_pos : (0 : ℝ) < (multiCount X (m t) ω : ℝ) := Nat.cast_pos.mpr hNt
    have hsqrt_ne : √(l1Norm (m t) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hLt).ne'
    have hsq : √(l1Norm (m t) : ℝ) ^ 2 = (l1Norm (m t) : ℝ) := Real.sq_sqrt hLt.le
    calc dist (Y_hat t ω) (Y_tilde t ω)
        ≤ √(r : ℝ) * √(l1Norm (m t) : ℝ) / ((multiCount X (m t) ω : ℝ) + 1) := hdist_bound t ω
      _ ≤ √(r : ℝ) * √(l1Norm (m t) : ℝ) / (multiCount X (m t) ω : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hNt_pos (by linarith)
      _ = √(r : ℝ) * ((l1Norm (m t) : ℝ) / (multiCount X (m t) ω : ℝ)) *
            (√(l1Norm (m t) : ℝ))⁻¹ := by field_simp [hNt_pos.ne', hsqrt_ne]; rw [hsq]
  have hdist_inm : TendstoInMeasure P (fun t ω ↦ dist (Y_hat t ω) (Y_tilde t ω)) atTop 0 :=
    MeasureTheory.tendstoInMeasure_of_tendsto_ae_filter (fun t ↦ (continuous_dist.measurable.comp
      ((hY_hat_aem t).measurable_mk.prodMk
        (hclt_tilde.forall_aemeasurable t).measurable_mk)).aestronglyMeasurable.congr <| by
      filter_upwards [(hY_hat_aem t).ae_eq_mk,
        (hclt_tilde.forall_aemeasurable t).ae_eq_mk] with ω h1 h2
      change dist ((hY_hat_aem t).mk (Y_hat t) ω)
          ((hclt_tilde.forall_aemeasurable t).mk (Y_tilde t) ω) =
        dist (Y_hat t ω) (Y_tilde t ω)
      rw [← h1, ← h2]) hae_dist
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt_tilde hY_hat_aem
    fun ε hε ↦ ?_
  simpa only [Real.dist_eq, Pi.zero_apply, sub_zero, abs_of_nonneg dist_nonneg, Y_hat, Y_tilde,
    f] using (tendstoInMeasure_iff_measureReal_dist.mp hdist_inm) ε hε

/-- Theorem `\label{thm:clt-fhat}`: finite-dimensional central limit theorem for the exact
nonparametric MLE $\widehat{f}(\cdot; m)$. -/
theorem tendstoInDistribution_exactMLE
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d r : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hint : ∀ u, Integrable (fun ω ↦ (X 0 ω u : ℝ)) P)
    (hpos : ∀ u, 0 < coordMean P (X 0) u)
    {lam : Fin d → ℝ} (hlam : IsDirection lam) {m : ℕ → Fin d → ℕ} (hm : TendstoAlongDir m lam)
    (pts : Fin r → Fin d → ℕ) {Z : Ω' → EuclideanSpace ℝ (Fin r)}
    (hZ : HasLaw Z
      (multivariateGaussian 0
        (empCovMatrix (pmfSeq P (X 0)) (dirRenewalRate lam (coordMean P (X 0))) pts)) P') :
    TendstoInDistribution
      (fun t ω ↦ (√(l1Norm (m t) : ℝ)) •
        (WithLp.toLp 2 fun i : Fin r ↦
          (exactMLEPMF X (m t) ω (pts i)).toReal - pmfSeq P (X 0) (pts i)))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_of_isMLE hindep hid hint hpos hlam hm pts
    (fun t i ↦ aemeasurable_exactMLEPMF_apply (fun n ↦ (hid n).aemeasurable_fst) (m t) (pts i))
    (fun t ω g ↦ npLikelihood_le_exactMLE X (m t) ω g) hZ

/-- Reconstruction formula $f = p_0 e_0 + (1 - p_0) f^*$ converting an embedded batch-free
estimator back to the full increment distribution (Section 5 closing remark, L1987--1993). -/
noncomputable def reconstructFromEmbedded {d : ℕ} (p₀ : ℝ) (fStar : MultiSeq d) : MultiSeq d :=
  p₀ • 1 + (1 - p₀) • fStar

theorem reconstructFromEmbedded_def {d : ℕ} (p₀ : ℝ) (fStar : MultiSeq d) :
    reconstructFromEmbedded p₀ fStar = p₀ • 1 + (1 - p₀) • fStar := (rfl)

@[simp] theorem reconstructFromEmbedded_apply {d : ℕ} (p₀ : ℝ) (fStar : MultiSeq d)
    (k : Fin d → ℕ) :
    reconstructFromEmbedded p₀ fStar k =
      p₀ * (if k = 0 then (1 : ℝ) else 0) + (1 - p₀) * fStar k := by
  simp [reconstructFromEmbedded_def]

/-- Exact recovery $p_0 e_0 + (1 - p_0) f^* = f$ for $p_0 = f(0_d) \neq 1$ (L1987--1993). -/
theorem reconstructFromEmbedded_embeddedPMFSeq {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) :
    reconstructFromEmbedded (f 0) (embeddedPMFSeq f) = f :=
  (eq_smul_add_embeddedPMFSeq hf).symm

/-- `PMF`-level reconstruction $p_0 \delta_{0_d} + (1 - p_0) f^*$ from $p_0 \in [0, 1]$ and a
batch-free `PMF` $f^*$ (Section 5 closing remark, L1987--1993). -/
noncomputable def reconstructFromEmbeddedPMF {d : ℕ} (p₀ : ℝ) (hp₀_nn : 0 ≤ p₀) (hp₀_le : p₀ ≤ 1)
    (fStar : PMF (Fin d → ℕ)) : PMF (Fin d → ℕ) :=
  ⟨fun k ↦ ENNReal.ofReal p₀ * PMF.pure (0 : Fin d → ℕ) k +
      ENNReal.ofReal (1 - p₀) * fStar k, by
    have hsum : ∑' k : Fin d → ℕ, (ENNReal.ofReal p₀ * PMF.pure (0 : Fin d → ℕ) k +
        ENNReal.ofReal (1 - p₀) * fStar k) = 1 := by
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, PMF.tsum_coe,
        fStar.tsum_coe, mul_one, mul_one, ← ENNReal.ofReal_add hp₀_nn (sub_nonneg.mpr hp₀_le),
        add_sub_cancel, ENNReal.ofReal_one]
    exact hsum ▸ CompleteLattice.summable.hasSum⟩

/-- Compatibility of `reconstructFromEmbeddedPMF` with `reconstructFromEmbedded`. -/
theorem pmfToMultiSeq_reconstructFromEmbeddedPMF {d : ℕ} {p₀ : ℝ}
    (hp₀_nn : 0 ≤ p₀) (hp₀_le : p₀ ≤ 1) (fStar : PMF (Fin d → ℕ)) :
    pmfToMultiSeq (reconstructFromEmbeddedPMF p₀ hp₀_nn hp₀_le fStar) =
      reconstructFromEmbedded p₀ (pmfToMultiSeq fStar) := by
  ext k; rw [pmfToMultiSeq_apply]
  change (ENNReal.ofReal p₀ * PMF.pure (0 : Fin d → ℕ) k +
    ENNReal.ofReal (1 - p₀) * fStar k).toReal = _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fStar.apply_ne_top _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp₀_nn,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp₀_le), reconstructFromEmbedded_apply,
    pmfToMultiSeq_apply]
  congr 2; rw [PMF.pure_apply]; split_ifs <;> simp

/-- Round-trip identity on `PMF (Fin d → ℕ)`: reconstructing from `(f 0).toReal` and
`embeddedPMF f hf` recovers `f` (L1987--1993). -/
theorem reconstructFromEmbeddedPMF_embeddedPMF {d : ℕ} (f : PMF (Fin d → ℕ)) (hf : f 0 < 1) :
    reconstructFromEmbeddedPMF (f 0).toReal ENNReal.toReal_nonneg
      (by simpa [pmfToMultiSeq_apply] using pmfToMultiSeq_le_one f 0)
      (embeddedPMF f hf) = f := by
  refine pmf_ext_toReal fun k ↦ ?_
  have h1 := congrArg (fun a : MultiSeq d ↦ a k)
    (pmfToMultiSeq_reconstructFromEmbeddedPMF ENNReal.toReal_nonneg
      (by simpa [pmfToMultiSeq_apply] using pmfToMultiSeq_le_one f 0) (embeddedPMF f hf))
  have h2 : reconstructFromEmbedded (f 0).toReal (pmfToMultiSeq (embeddedPMF f hf)) k =
      (pmfToMultiSeq f) k := by
    rw [pmfToMultiSeq_embeddedPMF, ← pmfToMultiSeq_apply f 0,
      reconstructFromEmbedded_embeddedPMFSeq ((pmfToMultiSeq_zero_lt_one_iff f).mpr hf).ne]
  simpa only [pmfToMultiSeq_apply] using h1.trans h2

/-- Reverse round-trip on `PMF (Fin d → ℕ)`: passing to the embedded batch-free distribution of
`reconstructFromEmbeddedPMF p₀ _ _ fStar` recovers `fStar` whenever $p_0 \in [0, 1)$ and
$f^*(0_d) = 0$. -/
theorem embeddedPMF_reconstructFromEmbeddedPMF {d : ℕ} {p₀ : ℝ}
    (hp₀_nn : 0 ≤ p₀) (hp₀_lt : p₀ < 1) {fStar : PMF (Fin d → ℕ)} (hfStar0 : fStar 0 = 0) :
    ∃ hlt : reconstructFromEmbeddedPMF p₀ hp₀_nn hp₀_lt.le fStar 0 < 1,
      embeddedPMF (reconstructFromEmbeddedPMF p₀ hp₀_nn hp₀_lt.le fStar) hlt = fStar := by
  have h0 : pmfToMultiSeq (reconstructFromEmbeddedPMF p₀ hp₀_nn hp₀_lt.le fStar) 0 = p₀ := by
    rw [pmfToMultiSeq_reconstructFromEmbeddedPMF, reconstructFromEmbedded_apply, ite_eq_left rfl,
      pmfToMultiSeq_apply, hfStar0, ENNReal.toReal_zero, mul_zero, add_zero, mul_one]
  have hlt : reconstructFromEmbeddedPMF p₀ hp₀_nn hp₀_lt.le fStar 0 < 1 :=
    (pmfToMultiSeq_zero_lt_one_iff _).mp (by rw [h0]; exact hp₀_lt)
  refine ⟨hlt, pmf_ext_toReal fun k ↦ ?_⟩
  have h1 := congrArg (fun a : MultiSeq d ↦ a k) (pmfToMultiSeq_embeddedPMF _ hlt)
  rw [pmfToMultiSeq_apply] at h1; rw [h1, embeddedPMFSeq_apply]
  by_cases hk : k = 0
  · subst hk; simp [hfStar0]
  · rw [ite_eq_right hk, h0, pmfToMultiSeq_reconstructFromEmbeddedPMF,
      reconstructFromEmbedded_apply, ite_eq_right hk, mul_zero, zero_add, pmfToMultiSeq_apply,
      mul_div_cancel_left₀ _ (sub_pos.mpr hp₀_lt).ne']

end ExactMLEAsymptotics

end Papers.arxiv_2606_31455
