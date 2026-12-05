module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Papers.arxiv_2610_10519.InformationBound

/-!
# Discrete Memorization Lower Bounds (Definition 4, Lemma 4.2, Theorem 4.3)

This module formalizes Section 4.1 (`\label{sec:lb-discrete}`), the conditional-support Fano
refinement (`\label{sec:examples-disc}`, lines 11–30), and Appendix C
(`\label{app:memorization-proofs}`, lines 50–244) of Radić, Singhal, and Sanyal,
*Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`):

1. **Definition 4 — Unlearning recovery error (`\label{sec:lb-discrete}`, lines 15–24)**:
   $$\beta_{\mathrm{un}} \coloneqq \sup_{\substack{s, u : u \subseteq s,\, |u| \le m}}
   \mathbb{P}\bigl(\overline{W} \ne W \mid S = s, U = u\bigr)$$
   (`Papers.«arxiv-2610.10519».pairRecoveryError`, `Papers.«arxiv-2610.10519».recoveryError`).
2. **Lemma 4.2 — Upper bound on recovery error (`\label{lem:t-recovery-bound}`)**:
   If $(\mathcal{A}, \bar{\mathcal{A}})$ satisfies $(\alpha, \varepsilon)$-Rényi unlearning up to
   deletion budget $m$ and $\bar{\mathcal{A}}$ has $(d_0, \Gamma)$-utility on empty requests with
   $\eta = \Gamma(0)$, then for $\gamma = (\alpha - 1)/\alpha$:
   $$\beta_{\mathrm{un}} \le \bar{\beta} \coloneqq
   \min\bigl\{1, e^{\gamma\varepsilon}(\eta + \Delta_{\mathcal{A}})^\gamma\bigr\}$$
   (`Papers.«arxiv-2610.10519».learnerSelfDisagreement`,
   `Papers.«arxiv-2610.10519».recoveryErrorUpperBound`,
   `Papers.«arxiv-2610.10519».recoveryError_le_recoveryErrorUpperBound`).
3. **Theorem 4.3 — Discrete memorization lower bound (`\label{thm:information-lb-discrete}`)**:
   For finite $\mathcal{W}$ and $\tilde{\beta} \coloneqq \min\{\bar{\beta}, 1 - 1/|\mathcal{W}|\}$:
   $$I(M; S) \ge \sum_{i=1}^K H\bigl(W_{\pi(i)} \mid W_{\pi(<i)}, U_{\pi(\le i)}\bigr)
   - K\bigl(h(\tilde{\beta}) + \tilde{\beta}\log(|\mathcal{W}| - 1)\bigr)$$
   (`Papers.«arxiv-2610.10519».fanoPenalty`, `Papers.«arxiv-2610.10519».clippedRecoveryError`,
   `Papers.«arxiv-2610.10519».information_lb_discrete`).
4. **Conditional-support Fano refinement (`\label{sec:examples-disc}`, lines 11–30)**:
   When given history $\mathcal{H}_i = (W_{\pi(<i)}, U_{\pi(\le i)})$, the retraining target
   $W_{\pi(i)}$ takes at most $q_i \ge 1$ values almost surely, each step incurs penalty at most
   $h(\beta_{q_i}) + \beta_{q_i}\log(q_i - 1)$ for $q_i \ge 2$ and $0$ for $q_i = 1$
   (`Papers.«arxiv-2610.10519».information_lb_conditional_support`).

## Main declarations

* `Papers.«arxiv-2610.10519».pairRecoveryError`, `Papers.«arxiv-2610.10519».recoveryError`,
  `Papers.«arxiv-2610.10519».learnerSelfDisagreement`,
  `Papers.«arxiv-2610.10519».recoveryErrorUpperBound`,
  `Papers.«arxiv-2610.10519».learnerSelfDisagreement_deterministicLearner`,
  `Papers.«arxiv-2610.10519».recoveryError_le_recoveryErrorUpperBound`: Definition 4 and Lemma 4.2
  (`\label{lem:t-recovery-bound}`).
* `Papers.«arxiv-2610.10519».fanoPenalty`, `Papers.«arxiv-2610.10519».clippedRecoveryError`,
  `Papers.«arxiv-2610.10519».fanoPenalty_le_of_le`,
  `Papers.«arxiv-2610.10519».information_lb_discrete`,
  `Papers.«arxiv-2610.10519».information_lb_conditional_support`: Theorem 4.3
  (`\label{thm:information-lb-discrete}`) and the conditional-support Fano bound.

## Source correspondence

* `section_mem-discrete.tex`:
  - Definition 4 (lines 15–24): `Papers.«arxiv-2610.10519».pairRecoveryError`,
    `Papers.«arxiv-2610.10519».recoveryError`.
  - `\label{lem:t-recovery-bound}` (Lemma 4.2, lines 29–43):
    `Papers.«arxiv-2610.10519».learnerSelfDisagreement`,
    `Papers.«arxiv-2610.10519».recoveryErrorUpperBound`,
    `Papers.«arxiv-2610.10519».recoveryError_le_recoveryErrorUpperBound`.
  - `\label{thm:information-lb-discrete}` (Theorem 4.3, lines 47–56):
    `Papers.«arxiv-2610.10519».information_lb_discrete`.
* `appendix_memorization_proofs.tex`:
  - Proof of Lemma 4.2 (lines 50–121), Proof of Theorem 4.3 (lines 125–243).
* `section_examples-disc.tex`:
  - Lines 11–30 (conditional-support Fano refinement):
    `Papers.«arxiv-2610.10519».information_lb_conditional_support`.

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_10519

/-! ### 1. Definition 4 (`recoveryError` $\beta_{\mathrm{un}}$) and Lemma 4.2
(`\label{lem:t-recovery-bound}`) -/

section RecoveryError

variable {X W : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- Pointwise recovery error $\mathbb{P}(\overline{W} \ne W \mid S = s, U = u)$ for fixed
dataset $s$ and deletion request $u$ under independent runs of `learn`
(`section_mem-discrete.tex` lines 18–23):
$$\sum_{w \in \mathcal{W}} \mathbb{P}(\mathrm{learn}(s \setminus u) = w)\,
\mathbb{P}((\mathrm{unlearn}(u) \circ \mathrm{learn}(s)) \ne w).$$ -/
noncomputable def pairRecoveryError (learn : Multiset X → Measure W)
    (unlearn : Multiset X → Kernel W W) (s u : Multiset X) : ℝ :=
  ∑ w : W, (learn (retainedDataset s u)).real {w} *
    ((unlearn u) ∘ₘ (learn s)).real {w' : W | w' ≠ w}

/-- **Definition 4 (Unlearning recovery error, `section_mem-discrete.tex` lines 15–24)**:
$$\beta_{\mathrm{un}} \coloneqq \sup_{\substack{s, u : |s| = n,\, u \le s,\, |u| \le m}}
\mathbb{P}(\overline{W} \ne W \mid S = s, U = u).$$ -/
noncomputable def recoveryError (n m : ℕ) (learn : Multiset X → Measure W)
    (unlearn : Multiset X → Kernel W W) : ℝ :=
  sSup {r : ℝ | ∃ s u : Multiset X, s.card = n ∧ u ≤ s ∧ u.card ≤ m ∧
    r = pairRecoveryError learn unlearn s u}

/-- Self-disagreement $\Delta_{\mathcal{A}}$ of independent runs of the learner $\mathcal{A}$ on
retained datasets $s \setminus u$ (`section_mem-discrete.tex` lines 39–42):
$$\Delta_{\mathcal{A}} \coloneqq \sup_{\substack{s, u : |s| = n,\, u \le s,\, |u| \le m}}
\mathbb{P}(W_{s, u}^{(1)} \ne W_{s, u}^{(2)}).$$ -/
noncomputable def learnerSelfDisagreement (n m : ℕ) (learn : Multiset X → Measure W) : ℝ :=
  sSup {r : ℝ | ∃ s u : Multiset X, s.card = n ∧ u ≤ s ∧ u.card ≤ m ∧
    r = ∑ w : W, (learn (retainedDataset s u)).real {w} *
      (learn (retainedDataset s u)).real {w' : W | w' ≠ w}}

/-- The recovery error upper bound $\bar{\beta} \coloneqq
\min\{1, e^{\gamma \varepsilon} (\eta + \Delta_{\mathcal{A}})^\gamma\}$ from Lemma 4.2
(`section_mem-discrete.tex` lines 37–38). -/
noncomputable def recoveryErrorUpperBound (n m : ℕ) (α ε η : ℝ)
    (learn : Multiset X → Measure W) : ℝ :=
  let γ := (α - 1) / α
  min 1 (Real.exp (γ * ε) * (η + learnerSelfDisagreement n m learn) ^ γ)

/-- Helper: sum of singleton probabilities on a finite measurable singleton space equals `1`. -/
private lemma sum_measureReal_singleton_eq_one_W (μ : Measure W) [IsProbabilityMeasure μ] :
    ∑ w : W, μ.real {w} = 1 := by
  have huniv : (Set.univ : Set W) = ((Finset.univ : Finset W) : Set W) := by simp
  rw [← probReal_univ (μ := μ), huniv, Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  rfl

/-- Helper: `μ.real {w' | w' ≠ w}` equals `∑ w' : W, if w' ≠ w then μ.real {w'} else 0`. -/
private lemma measureReal_ne_eq_sum (μ : Measure W) [IsFiniteMeasure μ] [DecidableEq W] (w : W) :
    μ.real {w' : W | w' ≠ w} = ∑ w' : W, if w' ≠ w then μ.real {w'} else 0 := by
  have hset : {w' : W | w' ≠ w} = ((Finset.univ.filter (· ≠ w) : Finset W) : Set W) := by
    ext x; simp
  rw [hset, Measure.real, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _, Finset.sum_filter]
  rfl

/-- `pairRecoveryError` lies in `[0, 1]` whenever `learn D` is a probability measure and
`unlearn u` is a Markov kernel. -/
theorem pairRecoveryError_mem_Icc (learn : Multiset X → Measure W)
    [∀ D, IsProbabilityMeasure (learn D)]
    (unlearn : Multiset X → Kernel W W) [∀ U, IsMarkovKernel (unlearn U)]
    (s u : Multiset X) :
    pairRecoveryError learn unlearn s u ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
  calc
    pairRecoveryError learn unlearn s u
      ≤ ∑ w : W, (learn (retainedDataset s u)).real {w} * 1 := by
        refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        have h := measureReal_mono (μ := (unlearn u) ∘ₘ (learn s))
          (Set.subset_univ {w' : W | w' ≠ w})
        rwa [probReal_univ] at h
    _ = 1 := by
        rw [← Finset.sum_mul, sum_measureReal_singleton_eq_one_W, one_mul]

/-- `recoveryError` lies in `[0, 1]`. -/
theorem recoveryError_mem_Icc (n m : ℕ) (learn : Multiset X → Measure W)
    [∀ D, IsProbabilityMeasure (learn D)]
    (unlearn : Multiset X → Kernel W W) [∀ U, IsMarkovKernel (unlearn U)] :
    recoveryError n m learn unlearn ∈ Set.Icc (0 : ℝ) 1 := by
  let S_set := {r : ℝ | ∃ s u : Multiset X, s.card = n ∧ u ≤ s ∧ u.card ≤ m ∧
    r = pairRecoveryError learn unlearn s u}
  by_cases hne : S_set.Nonempty
  · rcases hne with ⟨r₀, ⟨s₀, u₀, h1, h2, h3, rfl⟩⟩
    have hmem : pairRecoveryError learn unlearn s₀ u₀ ∈ S_set := ⟨s₀, u₀, h1, h2, h3, rfl⟩
    refine ⟨(pairRecoveryError_mem_Icc learn unlearn s₀ u₀).1.trans (le_csSup ⟨1, ?_⟩ hmem),
      csSup_le ⟨_, hmem⟩ ?_⟩
    · rintro r ⟨s, u, _, _, _, rfl⟩; exact (pairRecoveryError_mem_Icc learn unlearn s u).2
    · rintro r ⟨s, u, _, _, _, rfl⟩; exact (pairRecoveryError_mem_Icc learn unlearn s u).2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change sSup S_set ∈ Set.Icc (0 : ℝ) 1
    rw [hne, Real.sSup_empty]
    exact ⟨le_rfl, zero_le_one⟩

/-- For a deterministic learner `deterministicLearner f`, self-disagreement $\Delta_{\mathcal{A}}$
vanishes (`appendix_memorization_proofs.tex` lines 118–120). -/
theorem learnerSelfDisagreement_deterministicLearner (n m : ℕ) (f : Multiset X → W) :
    learnerSelfDisagreement n m (deterministicLearner f) = 0 := by
  let S_set := {r : ℝ | ∃ s u : Multiset X, s.card = n ∧ u ≤ s ∧ u.card ≤ m ∧
    r = ∑ w : W, (deterministicLearner f (retainedDataset s u)).real {w} *
      (deterministicLearner f (retainedDataset s u)).real {w' : W | w' ≠ w}}
  have hzero : ∀ r ∈ S_set, r = 0 := by
    rintro r ⟨s, u, _, _, _, rfl⟩
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w = f (retainedDataset s u)
    · subst hw
      have h0 : (deterministicLearner f (retainedDataset s u)).real
          {w' : W | w' ≠ f (retainedDataset s u)} = 0 := by
        rw [deterministicLearner_apply, Measure.real,
          Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
        simp
      rw [h0, mul_zero]
    · have h0 : (deterministicLearner f (retainedDataset s u)).real {w} = 0 := by
        rw [deterministicLearner_apply, Measure.real,
          Measure.dirac_apply' _ (measurableSet_singleton w)]
        simp [Ne.symm hw]
      rw [h0, zero_mul]
  by_cases hne : S_set.Nonempty
  · rcases hne with ⟨r₀, hr₀⟩
    exact le_antisymm (csSup_le ⟨r₀, hr₀⟩ fun r hr ↦ (hzero r hr).le)
      ((hzero r₀ hr₀).ge.trans (le_csSup ⟨0, fun r hr ↦ (hzero r hr).le⟩ hr₀))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    change sSup S_set = 0
    rw [hne, Real.sSup_empty]

/-- **Lemma 4.2 (`\label{lem:t-recovery-bound}`)**:
if $(\mathcal{A}, \bar{\mathcal{A}})$ satisfies $(\alpha, \varepsilon)$-Rényi unlearning at size
$n$ up to deletion budget $m$ ($\alpha > 1$, $\varepsilon \ge 0$) and $\bar{\mathcal{A}}$ satisfies
discrete empty-request utility with budget $\eta \in [0, 1]$, then
$$\beta_{\mathrm{un}} \le \bar{\beta} =
\min\bigl\{1, e^{\gamma \varepsilon}(\eta + \Delta_{\mathcal{A}})^\gamma\bigr\}, \qquad
\gamma = \frac{\alpha - 1}{\alpha}.$$ -/
theorem recoveryError_le_recoveryErrorUpperBound {n m : ℕ} {α ε η : ℝ}
    (hα : 1 < α) (hε : 0 ≤ ε)
    {learn : Multiset X → Measure W} [∀ D, IsProbabilityMeasure (learn D)]
    {unlearn : Multiset X → Kernel W W} [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hutil : HasDiscreteEmptyRequestUtility η unlearn) :
    recoveryError n m learn unlearn ≤ recoveryErrorUpperBound n m α ε η learn := by
  classical
  rw [hasDiscreteEmptyRequestUtility_iff] at hutil
  let S_set := {r : ℝ | ∃ s u : Multiset X, s.card = n ∧ u ≤ s ∧ u.card ≤ m ∧
    r = pairRecoveryError learn unlearn s u}
  by_cases hne : S_set.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨s, u, hscard, hus, hucard, rfl⟩
    refine le_min (pairRecoveryError_mem_Icc learn unlearn s u).2 ?_
    let γ := (α - 1) / α
    have hγ_pos : 0 < γ := div_pos (by linarith) (by linarith)
    have hγ_lt_one : γ < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    let P := (unlearn u) ∘ₘ (learn s)
    let Q := (unlearn 0) ∘ₘ (learn (retainedDataset s u))
    let μ := learn (retainedDataset s u)
    have hdiv : renyiDiv (ENNReal.ofReal α) P Q ≤ ENNReal.ofReal ε :=
      (symMaxRenyiDiv_le_iff.1 (isRenyiUnlearningAtSize_iff.1 hru s hscard u hus hucard)).1
    -- Step 1: Event transfer for each w ∈ W
    have hstep1 : ∀ w : W, P.real {w' : W | w' ≠ w} ≤
        Real.exp (γ * ε) * (Q.real {w' : W | w' ≠ w}) ^ γ := fun w ↦
      measureReal_le_exp_mul_rpow_of_renyiDiv_le hα hε hdiv MeasurableSet.of_discrete
    -- Step 2: Average over w ~ μ and apply Jensen's inequality for x ↦ x^γ
    have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ γ) :=
      Real.concaveOn_rpow hγ_pos.le hγ_lt_one.le
    have hjensen := hconc.le_map_sum (t := Finset.univ)
      (w := fun w : W ↦ μ.real {w}) (p := fun w : W ↦ Q.real {w' : W | w' ≠ w})
      (fun _ _ ↦ measureReal_nonneg) (sum_measureReal_singleton_eq_one_W μ)
      (fun _ _ ↦ measureReal_nonneg)
    simp only [smul_eq_mul] at hjensen
    -- Step 3: Coupling bound ∑_w μ(w) Q(W^∅ ≠ w) ≤ η + Δ_A
    have hQ_expand : ∀ w : W, Q.real {x : W | x ≠ w} =
        ∑ w' : W, μ.real {w'} * (unlearn 0 w').real {x : W | x ≠ w} := by
      intro w
      dsimp [Q, μ]
      rw [Measure.real, Measure.bind_apply MeasurableSet.of_discrete (unlearn 0).aemeasurable,
        lintegral_fintype, ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top
          (measure_ne_top _ _) (measure_ne_top _ _)]
      refine Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [ENNReal.toReal_mul, mul_comm]
      rfl
    have htri : ∀ w : W, (unlearn 0 w).real {x : W | x ≠ w} ≤ η := fun w ↦ hutil.2.2 w
    have hcouple : ∑ w : W, μ.real {w} * Q.real {x : W | x ≠ w} ≤
        η + learnerSelfDisagreement n m learn := by
      simp_rw [hQ_expand, measureReal_ne_eq_sum]
      have hpoint : ∀ w w' x : W,
          (if x ≠ w then (unlearn 0 w').real {x} else 0) ≤
            (if x ≠ w' then (unlearn 0 w').real {x} else 0) +
              (if w' ≠ w then (unlearn 0 w').real {x} else 0) := by
        intro w w' x
        by_cases hxw : x = w <;> by_cases hxw' : x = w' <;> by_cases hww' : w' = w <;>
          subst_vars <;> simp_all [measureReal_nonneg]
      have hsum_bound : ∑ w : W, μ.real {w} * ∑ w' : W, μ.real {w'} *
          ∑ x : W, (if x ≠ w then (unlearn 0 w').real {x} else 0) ≤
          (∑ w' : W, μ.real {w'} * ∑ x : W, (if x ≠ w' then (unlearn 0 w').real {x} else 0)) +
          (∑ w : W, μ.real {w} * ∑ w' : W, if w' ≠ w then μ.real {w'} else 0) := by
        calc
          ∑ w : W, μ.real {w} * ∑ w' : W, μ.real {w'} *
              ∑ x : W, (if x ≠ w then (unlearn 0 w').real {x} else 0)
            ≤ ∑ w : W, μ.real {w} * ∑ w' : W, μ.real {w'} *
                ((∑ x : W, (if x ≠ w' then (unlearn 0 w').real {x} else 0)) +
                  (∑ x : W, (if w' ≠ w then (unlearn 0 w').real {x} else 0))) := by
              refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun w' _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
                measureReal_nonneg
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun x _ ↦ hpoint w w' x
          _ = (∑ w : W, μ.real {w}) *
                (∑ w' : W, μ.real {w'} * ∑ x : W, (if x ≠ w' then (unlearn 0 w').real {x} else 0)) +
              ∑ w : W, μ.real {w} * ∑ w' : W,
                (if w' ≠ w then μ.real {w'} else 0) * (∑ x : W, (unlearn 0 w').real {x}) := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
              congr 1
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w' _ ↦ ?_
                rw [Finset.sum_comm]
              · refine Finset.sum_congr rfl fun w _ ↦
                  Finset.sum_congr rfl fun w' _ ↦ Finset.sum_congr rfl fun x _ ↦ by
                    by_cases hww' : w' = w <;> simp [hww']
          _ = (∑ w' : W, μ.real {w'} * ∑ x : W, (if x ≠ w' then (unlearn 0 w').real {x} else 0)) +
              (∑ w : W, μ.real {w} * ∑ w' : W, if w' ≠ w then μ.real {w'} else 0) := by
              simp_rw [sum_measureReal_singleton_eq_one_W, one_mul, mul_one]
      have hterm1 : ∑ w' : W, μ.real {w'} *
          (∑ x : W, if x ≠ w' then (unlearn 0 w').real {x} else 0) ≤ η := by
        calc
          ∑ w' : W, μ.real {w'} * (∑ x : W, if x ≠ w' then (unlearn 0 w').real {x} else 0)
            ≤ ∑ w' : W, μ.real {w'} * η := by
              refine Finset.sum_le_sum fun w' _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
              rw [← measureReal_ne_eq_sum]
              exact htri w'
          _ = η := by rw [← Finset.sum_mul, sum_measureReal_singleton_eq_one_W, one_mul]
      have hterm2 : ∑ w : W, μ.real {w} * (∑ w' : W, if w' ≠ w then μ.real {w'} else 0) ≤
          learnerSelfDisagreement n m learn := by
        have hrew : ∑ w : W, μ.real {w} * (∑ w' : W, if w' ≠ w then μ.real {w'} else 0) =
            ∑ w : W, (learn (retainedDataset s u)).real {w} *
              (learn (retainedDataset s u)).real {w' : W | w' ≠ w} := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          dsimp [μ]
          rw [measureReal_ne_eq_sum]
        rw [hrew]
        refine le_csSup ⟨1, ?_⟩ ⟨s, u, hscard, hus, hucard, rfl⟩
        rintro r' ⟨s', u', _, _, _, rfl⟩
        calc
          ∑ w : W, (learn (retainedDataset s' u')).real {w} *
              (learn (retainedDataset s' u')).real {w' : W | w' ≠ w}
            ≤ ∑ w : W, (learn (retainedDataset s' u')).real {w} * 1 := by
              refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
              have h := measureReal_mono (μ := learn (retainedDataset s' u'))
                (Set.subset_univ {w' : W | w' ≠ w})
              rwa [probReal_univ] at h
          _ = 1 := by rw [← Finset.sum_mul, sum_measureReal_singleton_eq_one_W, one_mul]
      linarith
    have hrpow : (∑ w : W, μ.real {w} * Q.real {w' : W | w' ≠ w}) ^ γ ≤
        (η + learnerSelfDisagreement n m learn) ^ γ :=
      Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
        hcouple hγ_pos.le
    calc
      pairRecoveryError learn unlearn s u
        ≤ ∑ w : W, μ.real {w} * (Real.exp (γ * ε) * (Q.real {w' : W | w' ≠ w}) ^ γ) :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hstep1 w) measureReal_nonneg
      _ = Real.exp (γ * ε) * ∑ w : W, μ.real {w} * (Q.real {w' : W | w' ≠ w}) ^ γ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
      _ ≤ Real.exp (γ * ε) * (∑ w : W, μ.real {w} * Q.real {w' : W | w' ≠ w}) ^ γ :=
          mul_le_mul_of_nonneg_left hjensen (Real.exp_pos _).le
      _ ≤ Real.exp (γ * ε) * (η + learnerSelfDisagreement n m learn) ^ γ :=
          mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : recoveryError n m learn unlearn = 0 := by
      change sSup S_set = 0
      rw [hne, Real.sSup_empty]
    rw [h0]
    refine le_min zero_le_one (mul_nonneg (Real.exp_pos _).le ?_)
    exact Real.rpow_nonneg (add_nonneg hutil.1 (by
      let D_set := {r : ℝ | ∃ s u : Multiset X, s.card = n ∧ u ≤ s ∧ u.card ≤ m ∧
        r = ∑ w : W, (learn (retainedDataset s u)).real {w} *
          (learn (retainedDataset s u)).real {w' : W | w' ≠ w}}
      have hemp : D_set = ∅ := by
        ext r; simp only [D_set, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨s, u, h1, h2, h3, _⟩
        have : pairRecoveryError learn unlearn s u ∈ S_set := ⟨s, u, h1, h2, h3, rfl⟩
        rw [hne] at this; exact this
      have hd0 : learnerSelfDisagreement n m learn = 0 := by
        change sSup D_set = 0
        rw [hemp, Real.sSup_empty]
      linarith)) _

end RecoveryError

/-! ### 2. Theorem 4.3 (`\label{thm:information-lb-discrete}`) & Conditional-Support Fano -/

section DiscreteMemorizationLB

/-- The Fano penalty function $F_q(\beta) \coloneqq h(\beta) + \beta \log(q - 1)$
(`section_mem-discrete.tex` line 53, `section_examples-disc.tex` lines 17–28). -/
@[expose] noncomputable def fanoPenalty (q : ℕ) (β : ℝ) : ℝ :=
  Real.binEntropy β + β * Real.log ((q : ℝ) - 1)

/-- Unfolding lemma for `fanoPenalty`. -/
@[simp]
theorem fanoPenalty_def (q : ℕ) (β : ℝ) :
    fanoPenalty q β = Real.binEntropy β + β * Real.log ((q : ℝ) - 1) := rfl

/-- The clipped recovery error $\beta_q \coloneqq \min\{\beta, 1 - \frac{1}{q}\}$
(`section_mem-discrete.tex` line 49, `section_examples-disc.tex` line 15). -/
@[expose] noncomputable def clippedRecoveryError (q : ℕ) (β : ℝ) : ℝ :=
  min β (1 - 1 / (q : ℝ))

/-- Unfolding lemma for `clippedRecoveryError`. -/
@[simp]
theorem clippedRecoveryError_def (q : ℕ) (β : ℝ) :
    clippedRecoveryError q β = min β (1 - 1 / (q : ℝ)) := rfl

/-- `fanoPenalty q β` coincides with `Real.qaryEntropy q β`. -/
theorem fanoPenalty_eq_qaryEntropy (q : ℕ) (β : ℝ) :
    fanoPenalty q β = Real.qaryEntropy q β := by
  let g : ℝ → ℝ := fun x ↦ fanoPenalty q x - Real.qaryEntropy q x
  have hg : Continuous g := by dsimp [g, fanoPenalty]; fun_prop
  have hd : ∀ x, x ≠ 0 → x ≠ 1 → HasDerivAt g 0 x := fun x hx0 hx1 ↦ by
    have h3 : HasDerivAt (fun y : ℝ ↦ y * Real.log ((q : ℝ) - 1)) (1 * Real.log ((q : ℝ) - 1)) x :=
      (hasDerivAt_id x).mul_const _
    have hdiff : HasDerivAt (fun x ↦ fanoPenalty q x - Real.qaryEntropy q x)
        ((Real.log (1 - x) - Real.log x) + 1 * Real.log ((q : ℝ) - 1) -
          (Real.log ((q : ℝ) - 1) + Real.log (1 - x) - Real.log x)) x :=
      ((Real.hasDerivAt_binEntropy hx0 hx1).add h3).sub
        (Real.hasDerivAt_qaryEntropy (q := q) hx0 hx1)
    convert hdiff using 1
    ring
  have hc : ∀ {s : Set ℝ}, Convex ℝ s → (∀ x ∈ interior s, x ≠ 0 ∧ x ≠ 1) →
      ∀ {x y}, x ∈ s → y ∈ s → g x = g y := fun {s} hs hi {x y} hx hy ↦ by
    have hdiff : DifferentiableOn ℝ g (interior s) := fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).differentiableAt.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.ge
    have ha := antitoneOn_of_deriv_nonpos hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.le
    rcases le_total x y with h | h <;>
      [exact le_antisymm (hm hx hy h) (ha hx hy h); exact le_antisymm (ha hy hx h) (hm hy hx h)]
  suffices g β = 0 from sub_eq_zero.1 this
  rcases le_or_gt β 0 with hp0 | hp0
  · exact (hc (convex_Iic 0) (fun x hx ↦ by rw [interior_Iic, Set.mem_Iio] at hx; exact ⟨hx.ne,
      (hx.trans zero_lt_one).ne⟩) hp0 le_rfl).trans (by simp [g, fanoPenalty])
  rcases le_or_gt β 1 with hp1 | hp1
  · exact (hc (convex_Icc 0 1) (fun x hx ↦ by rw [interior_Icc, Set.mem_Ioo] at hx; exact ⟨hx.1.ne',
      hx.2.ne⟩) ⟨hp0.le, hp1⟩ ⟨le_rfl, zero_le_one⟩).trans (by simp [g, fanoPenalty])
  · exact (hc (convex_Ici 1) (fun x hx ↦ by rw [interior_Ici, Set.mem_Ioi] at hx; exact
      ⟨(zero_lt_one.trans hx).ne', hx.ne'⟩) hp1.le le_rfl).trans
      (by simp [g, fanoPenalty, Int.cast_sub])

/-- At $p = 1 - 1 / q$ ($q \ge 2$), `fanoPenalty q (1 - 1 / q) = Real.log q`. -/
theorem fanoPenalty_one_sub_inv {q : ℕ} (hq : 2 ≤ q) :
    fanoPenalty q (1 - 1 / (q : ℝ)) = Real.log (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h2 : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp
  have h1 : 1 - ((q : ℝ) - 1) / (q : ℝ) = 1 / (q : ℝ) := by field_simp; ring
  simp only [fanoPenalty_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, h2, h1]
  rw [Real.log_div hq1_pos.ne' hq_pos.ne', Real.log_div one_ne_zero hq_pos.ne', Real.log_one]
  field_simp; ring

/-- Global upper bound `fanoPenalty q p ≤ Real.log q` for $q \ge 2$ and $p \in [0, 1]$
(`appendix_memorization_proofs.tex` lines 208–211). -/
theorem fanoPenalty_le_log {q : ℕ} (hq : 2 ≤ q) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    fanoPenalty q p ≤ Real.log (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_ne : q ≠ 0 := by omega
  let x₀ : Fin q := ⟨0, by omega⟩
  let w : Fin q → ℝ := fun i ↦ if i = x₀ then 1 - p else p / ((q : ℝ) - 1)
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp [w]; split_ifs
    · linarith
    · exact div_nonneg hp0 hq1_pos.le
  have hw_sum : ∑ i : Fin q, w i = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have h0 : w x₀ = 1 - p := by simp [w]
    have hrest : ∑ i ∈ Finset.univ.erase x₀, w i = p := by
      have hcongr : ∑ i ∈ Finset.univ.erase x₀, w i =
          ∑ _i ∈ Finset.univ.erase x₀, (p / ((q : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [w, Finset.ne_of_mem_erase hi]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, mul_div_cancel₀ _ hq1_pos.ne']
    linarith
  have hfp : fanoPenalty q p = ∑ i : Fin q, Real.negMulLog (w i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have h0 : Real.negMulLog (w x₀) = Real.negMulLog (1 - p) := by simp [w]
    have hrest : ∑ i ∈ Finset.univ.erase x₀, Real.negMulLog (w i) =
        Real.negMulLog p + p * Real.log ((q : ℝ) - 1) := by
      have hcongr : ∑ i ∈ Finset.univ.erase x₀, Real.negMulLog (w i) =
          ∑ _i ∈ Finset.univ.erase x₀, Real.negMulLog (p / ((q : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [w, Finset.ne_of_mem_erase hi]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      by_cases hp_zero : p = 0
      · simp [hp_zero]
      · dsimp only [Real.negMulLog]
        rw [Real.log_div hp_zero hq1_pos.ne']
        field_simp; ring
    rw [fanoPenalty_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    linarith
  have hjensen := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin q ↦ (1 : ℝ) / (q : ℝ)) (p := w)
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, Fintype.card_fin]; field_simp)
    (fun i _ ↦ hw_nn i)
  simp only [smul_eq_mul] at hjensen
  have havg : ∑ i : Fin q, (1 : ℝ) / (q : ℝ) * w i = 1 / (q : ℝ) := by
    rw [← Finset.mul_sum, hw_sum, mul_one]
  rw [havg] at hjensen
  have hlog : Real.log (q : ℝ) = (q : ℝ) * Real.negMulLog (1 / (q : ℝ)) := by
    dsimp only [Real.negMulLog]
    rw [Real.log_div one_ne_zero hq_pos.ne', Real.log_one]
    field_simp; ring
  rw [hfp, hlog]
  have hmul := mul_le_mul_of_nonneg_left hjensen hq_pos.le
  rw [Finset.mul_sum] at hmul
  convert hmul using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp

/-- **Monotonicity of Fano penalty up to clipping (`appendix_memorization_proofs.tex` lines
208–214)**:
for $q \ge 2$ and $0 \le p \le \bar{\beta} \le 1$,
$$F_q(p) \le F_q\bigl(\min\{\bar{\beta}, 1 - 1/q\}\bigr).$$ -/
theorem fanoPenalty_le_of_le {q : ℕ} (hq : 2 ≤ q) {p barBeta : ℝ}
    (hp0 : 0 ≤ p) (hp_le : p ≤ barBeta) (hbar1 : barBeta ≤ 1) :
    fanoPenalty q p ≤ fanoPenalty q (clippedRecoveryError q barBeta) := by
  let m : ℝ := 1 - 1 / (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hm0 : 0 < m := by
    dsimp [m]; rw [sub_pos, div_lt_one hq_pos]; exact_mod_cast (by omega : 1 < q)
  have hm1 : m < 1 := by dsimp [m]; linarith [div_pos one_pos hq_pos]
  by_cases hbar_le : barBeta ≤ m
  · have hclip : clippedRecoveryError q barBeta = barBeta := min_eq_left hbar_le
    rw [hclip]
    by_cases hpb : p = barBeta
    · subst hpb; exact le_rfl
    · have hpb_lt : p < barBeta := lt_of_le_of_ne hp_le hpb
      have hbm_pos : 0 < m - p := by linarith
      let t : ℝ := (m - barBeta) / (m - p)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) hbm_pos.le
      have ht1 : t ≤ 1 := (div_le_one hbm_pos).2 (by linarith)
      have h1t : 1 - t = (barBeta - p) / (m - p) := by
        dsimp [t]; field_simp; ring
      have hcomb : t * p + (1 - t) * m = barBeta := by
        rw [h1t]; dsimp [t]; field_simp; ring
      have hconc := (Real.strictConcaveOn_qaryEntropy (q := q)).concaveOn
      have hconc_ineq := hconc.2 ⟨hp0, hp_le.trans (hbar1)⟩ ⟨hm0.le, hm1.le⟩ ht0 (sub_nonneg.2 ht1)
        (add_sub_cancel t 1)
      simp only [smul_eq_mul, hcomb] at hconc_ineq
      rw [fanoPenalty_eq_qaryEntropy, fanoPenalty_eq_qaryEntropy]
      have hmax : Real.qaryEntropy q p ≤ Real.qaryEntropy q m := by
        rw [← fanoPenalty_eq_qaryEntropy, ← fanoPenalty_eq_qaryEntropy, fanoPenalty_one_sub_inv hq]
        exact fanoPenalty_le_log hq hp0 (hp_le.trans hbar1)
      nlinarith
  · push Not at hbar_le
    have hclip : clippedRecoveryError q barBeta = m := min_eq_right hbar_le.le
    rw [hclip, fanoPenalty_one_sub_inv hq]
    exact fanoPenalty_le_log hq hp0 (hp_le.trans hbar1)

/-- **Theorem 4.3 (`\label{thm:information-lb-discrete}`)**:
for a finite discrete model space $\mathcal{W}$ ($|\mathcal{W}| \ge 2$), under the Markov graph
assumptions of Proposition 4.1 and error bound
$\mathbb{P}(\overline{W}_{\pi(i)} \ne W_{\pi(i)}) \le \bar{\beta} \le 1$ for every $i \in [K]$,
with $\tilde{\beta} \coloneqq \min\{\bar{\beta}, 1 - 1/|\mathcal{W}|\}$:
$$I(M; S) \ge \sum_{i=1}^K H\bigl(W_{\pi(i)} \mid W_{\pi(<i)}, U_{\pi(\le i)}\bigr)
- K \bigl(h(\tilde{\beta}) + \tilde{\beta} \log(|\mathcal{W}| - 1)\bigr).$$ -/
theorem information_lb_discrete {Ω D W W_mem U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype W_mem] [MeasurableSpace W_mem] [MeasurableSingletonClass W_mem]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    (hW_card : 2 ≤ Fintype.card W)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {S : Ω → D} {M : Ω → W_mem}
    {W_tgt : Fin K → Ω → W} {U_req : Fin K → Ω → U} {W_bar : Fin K → Ω → W}
    (hS : AEMeasurable S P) (hM : AEMeasurable M P)
    (hW : ∀ k, AEMeasurable (W_tgt k) P) (hU : ∀ k, AEMeasurable (U_req k) P)
    (hWbar : ∀ k, AEMeasurable (W_bar k) P)
    (κ_WU : Kernel D ((Fin K → W) × (Fin K → U))) [IsMarkovKernel κ_WU]
    (hjoint_MS : P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))))
    (hmarg_WU : P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) =
      κ_WU ∘ₘ (P.map S))
    (π : Equiv.Perm (Fin K))
    (hindep_step : ∀ i : Fin K,
      condMutualInfoRVReal (W_bar (π i)) (W_tgt (π i))
        (fun ω ↦ (M ω, (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i))) P = 0)
    {barBeta : ℝ} (hbar1 : barBeta ≤ 1)
    (herr : ∀ i : Fin K, P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω} ≤ barBeta) :
    ENNReal.ofReal ((∑ i : Fin K, condEntropyRVReal (W_tgt (π i))
      (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P) -
      (K : ℝ) * fanoPenalty (Fintype.card W) (clippedRecoveryError (Fintype.card W) barBeta)) ≤
      mutualInfoRV M S P := by
  have hprop41 := mutualInfoRV_le_sum_condMutualInfoRVReal hS hM hW hU hWbar
    κ_WU hjoint_MS hmarg_WU π hindep_step
  have hstep : ∀ i : Fin K,
      condEntropyRVReal (W_tgt (π i))
        (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P -
      fanoPenalty (Fintype.card W) (clippedRecoveryError (Fintype.card W) barBeta) ≤
      condMutualInfoRVReal (W_tgt (π i)) (W_bar (π i))
        (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P := by
    intro i
    let H_i : Ω → (Fin i.val → W) × (Fin (i.val + 1) → U) :=
      fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i)
    have hH_i : AEMeasurable H_i P :=
      (AEMeasurable.of_eval fun j : Fin i.val ↦ hW _).prodMk
        (AEMeasurable.of_eval fun j : Fin (i.val + 1) ↦ hU _)
    rw [condMutualInfoRVReal_eq_cond_sub (hW (π i)) (hWbar (π i)) hH_i]
    have hdrop := condEntropyRVReal_prod_right_le (hW (π i)) hH_i (hWbar (π i))
    have hswap : condEntropyRVReal (W_tgt (π i)) (fun ω ↦ (H_i ω, W_bar (π i) ω)) P =
        condEntropyRVReal (W_tgt (π i)) (fun ω ↦ (W_bar (π i) ω, H_i ω)) P := by
      change condEntropyRVReal (W_tgt (π i))
        (MeasurableEquiv.prodComm ∘ fun ω ↦ (W_bar (π i) ω, H_i ω)) P = _
      exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm (hW (π i))
        ((hWbar (π i)).prodMk hH_i)
    have hfano := condEntropyRVReal_le_binEntropy_add_mul_log hW_card
      (hW (π i)) (hWbar (π i)) (gHat := id) measurable_id
    have hmono := fanoPenalty_le_of_le hW_card
      (p := P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω})
      measureReal_nonneg (herr i) hbar1
    rw [fanoPenalty_def] at hmono
    dsimp [H_i] at hdrop hswap hfano
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hstep i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hsum
  exact (ENNReal.ofReal_le_ofReal hsum).trans hprop41

/-- Helper: if a random variable `U : Ω → W` almost surely agrees with `cand (H ω) (idx ω)`
for a discrete index `idx : Ω → Fin q` ($q \ge 1$), then
`condEntropyRVReal U H P = condEntropyRVReal idx H P`. -/
private lemma condEntropyRVReal_eq_of_ae_cand {Ω W H : Type*} [MeasurableSpace Ω]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {q : ℕ} (hq : 1 ≤ q)
    {U : Ω → W} {H_rv : Ω → H} (hU : AEMeasurable U P) (hH : AEMeasurable H_rv P)
    (cand : H → Fin q → W)
    (hsupp : ∀ᵐ ω ∂P, U ω ∈ Set.range (cand (H_rv ω))) :
    let idx : Ω → Fin q := fun ω ↦ by
      classical
      exact if h : U ω ∈ Set.range (cand (H_rv ω)) then Classical.choose h else ⟨0, hq⟩
    condEntropyRVReal U H_rv P = condEntropyRVReal idx H_rv P := by
  classical
  intro idx
  have hidx_meas : AEMeasurable idx P := by
    have hcomp : idx = (fun p : W × H ↦
        if h : p.1 ∈ Set.range (cand p.2) then Classical.choose h else ⟨0, hq⟩) ∘
        fun ω ↦ (U ω, H_rv ω) := rfl
    rw [hcomp]
    exact Measurable.of_discrete.comp_aemeasurable (hU.prodMk hH)
  have h1 : condEntropyRVReal U H_rv P ≤ condEntropyRVReal idx H_rv P := by
    have hdet : condEntropyRVReal U (fun ω ↦ (idx ω, H_rv ω)) P = 0 := by
      have hae_U : U =ᵐ[P] (fun p : Fin q × H ↦ cand p.2 p.1) ∘ fun ω ↦ (idx ω, H_rv ω) := by
        filter_upwards [hsupp] with ω hω
        simp only [Function.comp_apply, idx, dite_eq_left hω]
        exact (Classical.choose_spec hω).symm
      rw [condEntropyRVReal_def, Measure.map_congr (hae_U.prodMk Filter.EventuallyEq.rfl),
        ← condEntropyRVReal_def]
      exact condEntropyRVReal_comp_self Measurable.of_discrete (hidx_meas.prodMk hH)
    have hchain := condEntropyRVReal_prod_left hU hidx_meas hH
    have hdrop := condEntropyRVReal_prod_right_le hU hidx_meas hH
    have hnn := condEntropyRVReal_nonneg idx (fun ω ↦ (U ω, H_rv ω)) P
    have hchain2 := condEntropyRVReal_prod_left hidx_meas hU hH
    have hswap : condEntropyRVReal (fun ω ↦ (U ω, idx ω)) H_rv P =
        condEntropyRVReal (fun ω ↦ (idx ω, U ω)) H_rv P := by
      change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (idx ω, U ω)) H_rv P = _
      exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
        (hidx_meas.prodMk hU) hH
    linarith
  have h2 : condEntropyRVReal idx H_rv P ≤ condEntropyRVReal U H_rv P := by
    have hdet : condEntropyRVReal idx (fun ω ↦ (U ω, H_rv ω)) P = 0 := by
      have hidx_fn : idx = (fun p : W × H ↦
          if h : p.1 ∈ Set.range (cand p.2) then Classical.choose h else ⟨0, hq⟩) ∘
          fun ω ↦ (U ω, H_rv ω) := rfl
      rw [hidx_fn]
      exact condEntropyRVReal_comp_self Measurable.of_discrete (hU.prodMk hH)
    have hchain := condEntropyRVReal_prod_left hidx_meas hU hH
    have hdrop := condEntropyRVReal_prod_right_le hidx_meas hU hH
    have hnn := condEntropyRVReal_nonneg U (fun ω ↦ (idx ω, H_rv ω)) P
    have hchain2 := condEntropyRVReal_prod_left hU hidx_meas hH
    have hswap : condEntropyRVReal (fun ω ↦ (U ω, idx ω)) H_rv P =
        condEntropyRVReal (fun ω ↦ (idx ω, U ω)) H_rv P := by
      change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (idx ω, U ω)) H_rv P = _
      exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
        (hidx_meas.prodMk hU) hH
    linarith
  exact le_antisymm h1 h2

/-- **Conditional-support Fano refinement (`section_examples-disc.tex` lines 11–30)**:
if at each step $i \in [K]$ ($q_i \ge 1$), the retraining target $W_{\pi(i)}$ takes values almost
surely in a $q_i$-element candidate list $\mathrm{cand}_i(\mathcal{H}_i) \colon \mathrm{Fin}\, q_i
\to W$
determined by the history $\mathcal{H}_i = (W_{\pi(<i)}, U_{\pi(\le i)})$, then each step $i$
incurs Fano penalty at most $h(\beta_{q_i}) + \beta_{q_i}\log(q_i - 1)$ when $q_i \ge 2$ and $0$
when $q_i = 1$:
$$I(M; S) \ge \sum_{i=1}^K \Bigl(H(W_{\pi(i)} \mid \mathcal{H}_i) -
\mathbf{1}\{q_i \ge 2\}\bigl(h(\beta_{q_i}) + \beta_{q_i}\log(q_i - 1)\bigr)\Bigr).$$ -/
theorem information_lb_conditional_support {Ω D W W_mem U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype W_mem] [MeasurableSpace W_mem] [MeasurableSingletonClass W_mem]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {S : Ω → D} {M : Ω → W_mem}
    {W_tgt : Fin K → Ω → W} {U_req : Fin K → Ω → U} {W_bar : Fin K → Ω → W}
    (hS : AEMeasurable S P) (hM : AEMeasurable M P)
    (hW : ∀ k, AEMeasurable (W_tgt k) P) (hU : ∀ k, AEMeasurable (U_req k) P)
    (hWbar : ∀ k, AEMeasurable (W_bar k) P)
    (κ_WU : Kernel D ((Fin K → W) × (Fin K → U))) [IsMarkovKernel κ_WU]
    (hjoint_MS : P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))))
    (hmarg_WU : P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) =
      κ_WU ∘ₘ (P.map S))
    (π : Equiv.Perm (Fin K))
    (hindep_step : ∀ i : Fin K,
      condMutualInfoRVReal (W_bar (π i)) (W_tgt (π i))
        (fun ω ↦ (M ω, (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i))) P = 0)
    {barBeta : ℝ} (hbar1 : barBeta ≤ 1)
    (herr : ∀ i : Fin K, P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω} ≤ barBeta)
    (q : Fin K → ℕ) (hq_pos : ∀ i : Fin K, 1 ≤ q i)
    (cand : ∀ i : Fin K,
      ((Fin i.val → W) × (Fin (i.val + 1) → U)) → Fin (q i) → W)
    (hsupp : ∀ i : Fin K, ∀ᵐ ω ∂P,
      W_tgt (π i) ω ∈ Set.range
        (cand i (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i))) :
    ENNReal.ofReal (∑ i : Fin K,
      (condEntropyRVReal (W_tgt (π i))
        (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P -
        if 2 ≤ q i then fanoPenalty (q i) (clippedRecoveryError (q i) barBeta) else 0)) ≤
      mutualInfoRV M S P := by
  classical
  have hprop41 := mutualInfoRV_le_sum_condMutualInfoRVReal hS hM hW hU hWbar
    κ_WU hjoint_MS hmarg_WU π hindep_step
  have hstep : ∀ i : Fin K,
      (condEntropyRVReal (W_tgt (π i))
        (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P -
        if 2 ≤ q i then fanoPenalty (q i) (clippedRecoveryError (q i) barBeta) else 0) ≤
      condMutualInfoRVReal (W_tgt (π i)) (W_bar (π i))
        (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P := by
    intro i
    let H_i : Ω → (Fin i.val → W) × (Fin (i.val + 1) → U) :=
      fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i)
    have hH_i : AEMeasurable H_i P :=
      (AEMeasurable.of_eval fun j : Fin i.val ↦ hW _).prodMk
        (AEMeasurable.of_eval fun j : Fin (i.val + 1) ↦ hU _)
    let idx : Ω → Fin (q i) := fun ω ↦
      if h : W_tgt (π i) ω ∈ Set.range (cand i (H_i ω)) then Classical.choose h else ⟨0, hq_pos i⟩
    have hidx : AEMeasurable idx P := by
      have hcomp : idx = (fun p : W × ((Fin i.val → W) × (Fin (i.val + 1) → U)) ↦
          if h : p.1 ∈ Set.range (cand i p.2) then Classical.choose h else ⟨0, hq_pos i⟩) ∘
          fun ω ↦ (W_tgt (π i) ω, H_i ω) := rfl
      rw [hcomp]
      exact Measurable.of_discrete.comp_aemeasurable ((hW (π i)).prodMk hH_i)
    by_cases hq2 : 2 ≤ q i
    · rw [ite_eq_left hq2, condMutualInfoRVReal_eq_cond_sub (hW (π i)) (hWbar (π i)) hH_i]
      have hsupp' : ∀ᵐ ω ∂P, W_tgt (π i) ω ∈
          Set.range (fun (k : Fin (q i)) ↦ cand i (W_bar (π i) ω, H_i ω).2 k) := hsupp i
      have heq_cond : condEntropyRVReal (W_tgt (π i)) (fun ω ↦ (W_bar (π i) ω, H_i ω)) P =
          condEntropyRVReal idx (fun ω ↦ (W_bar (π i) ω, H_i ω)) P :=
        condEntropyRVReal_eq_of_ae_cand (hq_pos i) (hW (π i)) ((hWbar (π i)).prodMk hH_i)
          (fun p k ↦ cand i p.2 k) hsupp'
      let gHat : W × ((Fin i.val → W) × (Fin (i.val + 1) → U)) → Fin (q i) :=
        fun p ↦ if h : p.1 ∈ Set.range (cand i p.2) then Classical.choose h else ⟨0, hq_pos i⟩
      have herr_idx : P.real {ω | gHat (W_bar (π i) ω, H_i ω) ≠ idx ω} ≤ barBeta := by
        have hsub : {ω | gHat (W_bar (π i) ω, H_i ω) ≠ idx ω} ⊆
            {ω | W_bar (π i) ω ≠ W_tgt (π i) ω} := by
          intro ω hne hweq
          apply hne
          simp [gHat, idx, hweq]
        exact (measureReal_mono hsub).trans (herr i)
      have hfano := condEntropyRVReal_le_binEntropy_add_mul_log
        (X := Fin (q i)) (by simpa using hq2) hidx ((hWbar (π i)).prodMk hH_i)
        (gHat := gHat) Measurable.of_discrete
      have hmono := fanoPenalty_le_of_le hq2
        (p := P.real {ω | gHat (W_bar (π i) ω, H_i ω) ≠ idx ω})
        measureReal_nonneg herr_idx hbar1
      simp only [Fintype.card_fin] at hfano
      rw [fanoPenalty_def] at hmono
      dsimp [H_i] at heq_cond hfano hmono ⊢
      linarith
    · rw [ite_eq_right hq2]
      have hq1 : q i = 1 := by have := hq_pos i; omega
      have hidx_const : idx = fun _ ↦ ⟨0, hq_pos i⟩ := by
        funext ω; ext; have := (idx ω).isLt; omega
      have heq_H : condEntropyRVReal (W_tgt (π i)) H_i P = condEntropyRVReal idx H_i P :=
        condEntropyRVReal_eq_of_ae_cand (hq_pos i) (hW (π i)) hH_i (cand i) (hsupp i)
      have hzero : condEntropyRVReal idx H_i P = 0 := by
        rw [hidx_const]; exact condEntropyRVReal_const_left _ hH_i
      rw [heq_H, hzero, sub_zero]
      exact condMutualInfoRVReal_nonneg (hW (π i)) (hWbar (π i)) hH_i
  exact (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ hstep i)).trans hprop41

/-- **Direct chaining of Lemma 4.2 into Theorem 4.3**:
under $(\alpha, \varepsilon)$-Rényi unlearning (`IsRenyiUnlearningAtSize n m α ε learn unlearn`),
discrete empty-request utility `HasDiscreteEmptyRequestUtility η unlearn`, and step recovery
errors bounded by `recoveryError n m learn unlearn`, Theorem 4.3 holds directly with
$\bar{\beta} =
  \mathrm{recoveryErrorUpperBound}\; n\; m\; \alpha\; \varepsilon\; \eta\; \mathrm{learn}$. -/
theorem information_lb_discrete_of_recoveryError_le {Ω D W W_mem U X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype W_mem] [MeasurableSpace W_mem] [MeasurableSingletonClass W_mem]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    (hW_card : 2 ≤ Fintype.card W)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K n m : ℕ} {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    {S : Ω → D} {M : Ω → W_mem}
    {W_tgt : Fin K → Ω → W} {U_req : Fin K → Ω → U} {W_bar : Fin K → Ω → W}
    (hS : AEMeasurable S P) (hM : AEMeasurable M P)
    (hW : ∀ k, AEMeasurable (W_tgt k) P) (hU : ∀ k, AEMeasurable (U_req k) P)
    (hWbar : ∀ k, AEMeasurable (W_bar k) P)
    (κ_WU : Kernel D ((Fin K → W) × (Fin K → U))) [IsMarkovKernel κ_WU]
    (hjoint_MS : P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))))
    (hmarg_WU : P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) =
      κ_WU ∘ₘ (P.map S))
    (π : Equiv.Perm (Fin K))
    (hindep_step : ∀ i : Fin K,
      condMutualInfoRVReal (W_bar (π i)) (W_tgt (π i))
        (fun ω ↦ (M ω, (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i))) P = 0)
    {learn : Multiset X → Measure W} [∀ D', IsProbabilityMeasure (learn D')]
    {unlearn : Multiset X → Kernel W W} [∀ U', IsMarkovKernel (unlearn U')]
    (hru : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hutil : HasDiscreteEmptyRequestUtility η unlearn)
    (herr_rec : ∀ i : Fin K, P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω} ≤
      recoveryError n m learn unlearn) :
    ENNReal.ofReal ((∑ i : Fin K, condEntropyRVReal (W_tgt (π i))
      (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P) -
      (K : ℝ) * fanoPenalty (Fintype.card W)
        (clippedRecoveryError (Fintype.card W) (recoveryErrorUpperBound n m α ε η learn))) ≤
      mutualInfoRV M S P := by
  have hrec_le := recoveryError_le_recoveryErrorUpperBound hα hε hru hutil
  have hbar1 : recoveryErrorUpperBound n m α ε η learn ≤ 1 := min_le_left _ _
  exact information_lb_discrete hW_card hS hM hW hU hWbar κ_WU hjoint_MS hmarg_WU π hindep_step
    hbar1 fun i ↦ (herr_rec i).trans hrec_le

private lemma measureReal_eq_sum_inter_ae_dm {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → α} (hX : AEMeasurable X P) (E E' : Set Ω) (hE' : MeasurableSet E')
    (hEE' : E =ᵐ[P] E') : P.real E = ∑ a : α, P.real (E ∩ X ⁻¹' {a}) := by
  rw [measureReal_congr hEE']
  have h := measure_biUnion_finset (μ := P) (s := (Finset.univ : Finset α))
    (fun a _ b _ hab ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ by
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
      exact hab (h1.2.symm.trans h2.2))
    (fun a _ ↦ hE'.inter ((measurableSet_singleton a).preimage hX.measurable_mk))
  have hunion : (⋃ a ∈ (Finset.univ : Finset α), E' ∩ hX.mk X ⁻¹' {a}) = E' := by
    ext ω; simp
  rw [hunion] at h
  rw [Measure.real, h, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (measureReal_congr ((hEE'.and hX.ae_eq_mk).mono fun ω ⟨h1, h2⟩ ↦ by
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, h1, h2])).symm

/-- **Theorem 4.3 directly from Rényi unlearning and empty-request utility
(`\label{lem:t-recovery-bound}` + `\label{thm:information-lb-discrete}`)**:
when each `(S ω, U_req (π i) ω)` encodes a valid size-`n` dataset and budget-`m` deletion request
whose conditional disagreement probability is bounded by `pairRecoveryError learn unlearn`,
Lemma 4.2 chains directly into Theorem 4.3 without an external `barBeta` hypothesis. -/
theorem information_lb_discrete_of_unlearning {Ω D W W_mem U X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace D] [Finite D] [MeasurableSingletonClass D]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype W_mem] [MeasurableSpace W_mem] [MeasurableSingletonClass W_mem]
    [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    (hW_card : 2 ≤ Fintype.card W)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K n m : ℕ} {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    {S : Ω → D} {M : Ω → W_mem}
    {W_tgt : Fin K → Ω → W} {U_req : Fin K → Ω → U} {W_bar : Fin K → Ω → W}
    (hS : AEMeasurable S P) (hM : AEMeasurable M P)
    (hW : ∀ k, AEMeasurable (W_tgt k) P) (hU : ∀ k, AEMeasurable (U_req k) P)
    (hWbar : ∀ k, AEMeasurable (W_bar k) P)
    (κ_WU : Kernel D ((Fin K → W) × (Fin K → U))) [IsMarkovKernel κ_WU]
    (hjoint_MS : P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))))
    (hmarg_WU : P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) =
      κ_WU ∘ₘ (P.map S))
    (π : Equiv.Perm (Fin K))
    (hindep_step : ∀ i : Fin K,
      condMutualInfoRVReal (W_bar (π i)) (W_tgt (π i))
        (fun ω ↦ (M ω, (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple π (fun k ↦ U_req k ω) i))) P = 0)
    {learn : Multiset X → Measure W} [∀ D', IsProbabilityMeasure (learn D')]
    {unlearn : Multiset X → Kernel W W} [∀ U', IsMarkovKernel (unlearn U')]
    (hru : IsRenyiUnlearningAtSize n m α ε learn unlearn)
    (hutil : HasDiscreteEmptyRequestUtility η unlearn)
    (sOf : D → Multiset X) (uOf : U → Multiset X)
    (hcard : ∀ d : D, (sOf d).card = n)
    (hu_le : ∀ (i : Fin K) (ω : Ω), uOf (U_req (π i) ω) ≤ sOf (S ω))
    (hu_card : ∀ u : U, (uOf u).card ≤ m)
    (hcond_err : ∀ (i : Fin K) (d : D) (u : U),
      P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω ∧ S ω = d ∧ U_req (π i) ω = u} ≤
        pairRecoveryError learn unlearn (sOf d) (uOf u) *
          P.real {ω | S ω = d ∧ U_req (π i) ω = u}) :
    ENNReal.ofReal ((∑ i : Fin K, condEntropyRVReal (W_tgt (π i))
      (fun ω ↦ (strictPrefixTuple π (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple π (fun k ↦ U_req k ω) i)) P) -
      (K : ℝ) * fanoPenalty (Fintype.card W)
        (clippedRecoveryError (Fintype.card W) (recoveryErrorUpperBound n m α ε η learn))) ≤
      mutualInfoRV M S P := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  refine information_lb_discrete_of_recoveryError_le hW_card hα hε hS hM hW hU hWbar κ_WU
    hjoint_MS hmarg_WU π hindep_step hru hutil fun i ↦ ?_
  have hpart_err : P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω} =
      ∑ p : D × U, P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω ∧ S ω = p.1 ∧
        U_req (π i) ω = p.2} := by
    have hE' : MeasurableSet (((hWbar (π i)).mk _ ⁻¹' Set.univ) ∩
        {ω | (hWbar (π i)).mk _ ω ≠ (hW (π i)).mk _ ω}) :=
      MeasurableSet.univ.inter
        ((measurableSet_eq_fun (hWbar (π i)).measurable_mk (hW (π i)).measurable_mk).compl)
    have hAE : {ω | W_bar (π i) ω ≠ W_tgt (π i) ω} =ᵐ[P]
        (((hWbar (π i)).mk _ ⁻¹' Set.univ) ∩ {ω | (hWbar (π i)).mk _ ω ≠ (hW (π i)).mk _ ω}) :=
      ((hWbar (π i)).ae_eq_mk.and (hW (π i)).ae_eq_mk).mono fun ω ⟨h1, h2⟩ ↦ by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and, Set.mem_ofPred_eq,
          h1, h2]
    have hsum := measureReal_eq_sum_inter_ae_dm P (hS.prodMk (hU (π i)))
      {ω | W_bar (π i) ω ≠ W_tgt (π i) ω} _ hE' hAE
    rw [hsum]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Prod.ext_iff]
  have hpart_all : ∑ p : D × U, P.real {ω | S ω = p.1 ∧ U_req (π i) ω = p.2} = 1 := by
    have hAE : (Set.univ : Set Ω) =ᵐ[P] Set.univ := Filter.Eventually.of_forall fun _ ↦ by rfl
    have hsum := measureReal_eq_sum_inter_ae_dm P (hS.prodMk (hU (π i))) Set.univ Set.univ
      MeasurableSet.univ hAE
    rw [probReal_univ] at hsum
    rw [hsum]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg P.real (Set.ext fun ω ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Prod.ext_iff]
  have hpair_le : ∀ p : D × U,
      P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω ∧ S ω = p.1 ∧ U_req (π i) ω = p.2} ≤
        recoveryError n m learn unlearn * P.real {ω | S ω = p.1 ∧ U_req (π i) ω = p.2} := by
    intro ⟨d, u⟩
    by_cases hpos : P.real {ω | S ω = d ∧ U_req (π i) ω = u} = 0
    · have hle0 : P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω ∧ S ω = d ∧ U_req (π i) ω = u} ≤ 0 :=
        (hcond_err i d u).trans (by rw [hpos, mul_zero])
      have heq0 : P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω ∧ S ω = d ∧ U_req (π i) ω = u} = 0 :=
        le_antisymm hle0 measureReal_nonneg
      rw [heq0, hpos, mul_zero]
    · have hne : ({ω | S ω = d ∧ U_req (π i) ω = u} : Set Ω).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        apply hpos
        rw [hemp, measureReal_empty]
      rcases hne with ⟨ω₀, hS0, hU0⟩
      have hrec_ge : pairRecoveryError learn unlearn (sOf d) (uOf u) ≤
          recoveryError n m learn unlearn := by
        refine le_csSup ⟨1, ?_⟩ ⟨sOf d, uOf u, hcard d, hS0 ▸ hU0 ▸ hu_le i ω₀, hu_card u, rfl⟩
        rintro r ⟨s, u', _, _, _, rfl⟩
        exact (pairRecoveryError_mem_Icc learn unlearn s u').2
      exact (hcond_err i d u).trans (mul_le_mul_of_nonneg_right hrec_ge measureReal_nonneg)
  calc
    P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω}
      = ∑ p : D × U, P.real {ω | W_bar (π i) ω ≠ W_tgt (π i) ω ∧ S ω = p.1 ∧ U_req (π i) ω = p.2} :=
          hpart_err
    _ ≤ ∑ p : D × U, recoveryError n m learn unlearn * P.real {ω | S ω = p.1 ∧
      U_req (π i) ω = p.2} :=
          Finset.sum_le_sum fun p _ ↦ hpair_le p
    _ = recoveryError n m learn unlearn := by
          rw [← Finset.mul_sum, hpart_all, mul_one]

/-- Unconditional joint non-vacuity witness for Lemma 4.2 + Theorem 4.3
(`Papers.«arxiv-2610.10519».information_lb_discrete_of_unlearning`): exhibits concrete `learn`,
`unlearn`, uniform `P`, `S, M, W_tgt, U_req, W_bar`, and `κ_WU` satisfying every hypothesis and
conclusion simultaneously with `0 < mutualInfoRV M S P`. -/
theorem exists_discreteMemorization_nonvacuous_witness :
    ∃ (P : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure P)
      (S : Fin 2 × Fin 2 → Fin 2) (M : Fin 2 × Fin 2 → Fin 2)
      (W_tgt : Fin 1 → Fin 2 × Fin 2 → Fin 2) (U_req : Fin 1 → Fin 2 × Fin 2 → Unit)
      (W_bar : Fin 1 → Fin 2 × Fin 2 → Fin 2)
      (κ_WU : Kernel (Fin 2) ((Fin 1 → Fin 2) × (Fin 1 → Unit))) (_ : IsMarkovKernel κ_WU)
      (learn : Multiset (Fin 2) → Measure (Fin 2)) (_ : ∀ D', IsProbabilityMeasure (learn D'))
      (unlearn : Multiset (Fin 2) → Kernel (Fin 2) (Fin 2)) (_ : ∀ U', IsMarkovKernel (unlearn U'))
      (sOf : Fin 2 → Multiset (Fin 2)) (uOf : Unit → Multiset (Fin 2)),
      (∀ d : Fin 2, (sOf d).card = 1) ∧
      (∀ (i : Fin 1) (ω : Fin 2 × Fin 2),
        uOf (U_req (Equiv.refl (Fin 1) i) ω) ≤ sOf (S ω)) ∧
      (∀ u : Unit, (uOf u).card ≤ 1) ∧
      (∀ (i : Fin 1) (d : Fin 2) (u : Unit),
        P.real {ω | W_bar (Equiv.refl (Fin 1) i) ω ≠ W_tgt (Equiv.refl (Fin 1) i) ω ∧
          S ω = d ∧ U_req (Equiv.refl (Fin 1) i) ω = u} ≤
          pairRecoveryError learn unlearn (sOf d) (uOf u) *
            P.real {ω | S ω = d ∧ U_req (Equiv.refl (Fin 1) i) ω = u}) ∧
      IsRenyiUnlearningAtSize 1 1 2 2 learn unlearn ∧
      HasDiscreteEmptyRequestUtility (1 / 4) unlearn ∧
      (P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
        (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω)))) ∧
      (P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) = κ_WU ∘ₘ (P.map S)) ∧
      (∀ i : Fin 1, condMutualInfoRVReal (W_bar (Equiv.refl (Fin 1) i))
        (W_tgt (Equiv.refl (Fin 1) i))
        (fun ω ↦ (M ω, (strictPrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ U_req k ω) i))) P = 0) ∧
      (ENNReal.ofReal ((∑ i : Fin 1, condEntropyRVReal (W_tgt (Equiv.refl (Fin 1) i))
        (fun ω ↦ (strictPrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ W_tgt k ω) i,
          inclusivePrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ U_req k ω) i)) P) -
        (1 : ℝ) * fanoPenalty (Fintype.card (Fin 2))
          (clippedRecoveryError (Fintype.card (Fin 2))
            (recoveryErrorUpperBound 1 1 2 2 (1 / 4) learn))) ≤ mutualInfoRV M S P) ∧
      0 < mutualInfoRV M S P := by
  classical
  let f : Multiset (Fin 2) → Fin 2 := fun D' ↦ if (0 : Fin 2) ∈ D' then 0 else 1
  let learn : Multiset (Fin 2) → Measure (Fin 2) := deterministicLearner f
  let μ0 : Measure (Fin 2) := (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
  let μ1 : Measure (Fin 2) := (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (3 / 4 : ℝ≥0∞) • Measure.dirac 1
  have h34_of : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h14_of : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h3414 : (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
    rw [h34_of, h14_of, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hμ0_prob : IsProbabilityMeasure μ0 := ⟨by
    simp only [μ0, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    exact h3414⟩
  have hμ1_prob : IsProbabilityMeasure μ1 := ⟨by
    simp only [μ1, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [add_comm]; exact h3414⟩
  let κ0 : Kernel (Fin 2) (Fin 2) :=
    { toFun := fun w ↦ if w = 0 then μ0 else μ1
      measurable' := Measurable.of_discrete }
  have hκ0_markov : IsMarkovKernel κ0 := ⟨fun w ↦ by
    dsimp [κ0]; split_ifs <;> infer_instance⟩
  let unlearn : Multiset (Fin 2) → Kernel (Fin 2) (Fin 2) := fun _ ↦ κ0
  have hunlearn_markov : ∀ U', IsMarkovKernel (unlearn U') := fun _ ↦ hκ0_markov
  let P : Measure (Fin 2 × Fin 2) := (PMF.uniformFintype (Fin 2)).toMeasure ⊗ₘ κ0
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let S : Fin 2 × Fin 2 → Fin 2 := Prod.fst
  let M : Fin 2 × Fin 2 → Fin 2 := Prod.fst
  let W_tgt : Fin 1 → Fin 2 × Fin 2 → Fin 2 := fun _ ω ↦ ω.1
  let U_req : Fin 1 → Fin 2 × Fin 2 → Unit := fun _ _ ↦ ()
  let W_bar : Fin 1 → Fin 2 × Fin 2 → Fin 2 := fun _ ω ↦ ω.2
  let g_WU : Fin 2 → (Fin 1 → Fin 2) × (Fin 1 → Unit) := fun s ↦ (fun _ ↦ s, fun _ ↦ ())
  let κ_WU : Kernel (Fin 2) ((Fin 1 → Fin 2) × (Fin 1 → Unit)) :=
    Kernel.deterministic g_WU Measurable.of_discrete
  have hκ_WU : IsMarkovKernel κ_WU := inferInstance
  let sOf : Fin 2 → Multiset (Fin 2) := fun d ↦ {d}
  let uOf : Unit → Multiset (Fin 2) := fun _ ↦ 0
  have hf_val : ∀ D' : Multiset (Fin 2), f D' = 0 ∨ f D' = 1 := fun D' ↦ by
    dsimp [f]; split_ifs <;> simp
  have hκ_out : ∀ D' : Multiset (Fin 2), κ0 ∘ₘ learn D' = μ0 ∨ κ0 ∘ₘ learn D' = μ1 := by
    intro D'
    rw [show learn D' = Measure.dirac (f D') from deterministicLearner_apply f D',
      Measure.dirac_bind κ0.measurable]
    rcases hf_val D' with h0 | h1
    · left; simp [κ0, h0]
    · right; simp [κ0, h1]
  have h3_le_exp2 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 2) := by
    have hlt : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    exact (by norm_num : (3 : ℝ≥0∞) = ENNReal.ofReal 3) ▸ ENNReal.ofReal_le_ofReal hlt
  have hμ_le_01 : μ0 ≤ ENNReal.ofReal (Real.exp 2) • μ1 := by
    refine Measure.le_iff.2 fun E _ ↦ ?_
    calc
      μ0 E = (3 / 4 : ℝ≥0∞) * Measure.dirac 0 E + (1 / 4 : ℝ≥0∞) * Measure.dirac 1 E := rfl
      _ ≤ (3 : ℝ≥0∞) * ((1 / 4 : ℝ≥0∞) * Measure.dirac 0 E +
          (3 / 4 : ℝ≥0∞) * Measure.dirac 1 E) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]
          refine add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)
          · rw [show (3 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 3 / 4 by rw [mul_one_div]]
          · rw [show (3 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) = 9 / 4 by rw [mul_div_assoc']; norm_num]
            exact ENNReal.div_le_div_right (by norm_num) _
      _ ≤ ENNReal.ofReal (Real.exp 2) * μ1 E := mul_le_mul_left h3_le_exp2 _
  have hμ_le_10 : μ1 ≤ ENNReal.ofReal (Real.exp 2) • μ0 := by
    refine Measure.le_iff.2 fun E _ ↦ ?_
    calc
      μ1 E = (1 / 4 : ℝ≥0∞) * Measure.dirac 0 E + (3 / 4 : ℝ≥0∞) * Measure.dirac 1 E := rfl
      _ ≤ (3 : ℝ≥0∞) * ((3 / 4 : ℝ≥0∞) * Measure.dirac 0 E +
          (1 / 4 : ℝ≥0∞) * Measure.dirac 1 E) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc]
          refine add_le_add (mul_le_mul_left ?_ _) (mul_le_mul_left ?_ _)
          · rw [show (3 : ℝ≥0∞) * (3 / 4 : ℝ≥0∞) = 9 / 4 by rw [mul_div_assoc']; norm_num]
            exact ENNReal.div_le_div_right (by norm_num) _
          · rw [show (3 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞) = 3 / 4 by rw [mul_one_div]]
      _ ≤ ENNReal.ofReal (Real.exp 2) * μ0 E := mul_le_mul_left h3_le_exp2 _
  have hru : IsRenyiUnlearningAtSize 1 1 2 2 learn unlearn := by
    rw [isRenyiUnlearningAtSize_iff]
    intro D' _ U' _ _
    have hmax01 : maxDiv μ0 μ1 ≤ ENNReal.ofReal 2 :=
      (maxDiv_le_ofReal_iff (by norm_num)).2 hμ_le_01
    have hmax10 : maxDiv μ1 μ0 ≤ ENNReal.ofReal 2 :=
      (maxDiv_le_ofReal_iff (by norm_num)).2 hμ_le_10
    have hdiv_pair : ∀ A B : Measure (Fin 2), (A = μ0 ∨ A = μ1) → (B = μ0 ∨ B = μ1) →
        symMaxRenyiDiv 2 A B ≤ ENNReal.ofReal 2 := by
      intro A B hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · simp [symMaxRenyiDiv_self]
      · rw [symMaxRenyiDiv_le_iff]
        exact ⟨(renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax01),
          (renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax10)⟩
      · rw [symMaxRenyiDiv_le_iff]
        exact ⟨(renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax10),
          (renyiDiv_le_renyiDiv le_top).trans (by rw [renyiDiv_top]; exact hmax01)⟩
      · simp [symMaxRenyiDiv_self]
    exact hdiv_pair _ _ (hκ_out D') (hκ_out (retainedDataset D' U'))
  have hutil : HasDiscreteEmptyRequestUtility (1 / 4) unlearn := by
    rw [hasDiscreteEmptyRequestUtility_iff]
    refine ⟨by norm_num, by norm_num, fun w ↦ ?_⟩
    fin_cases w
    · have hset : {w' : Fin 2 | w' ≠ 0} = ({1} : Set (Fin 2)) := by ext x; fin_cases x <;> simp
      change ((unlearn 0) 0).real {w' : Fin 2 | w' ≠ 0} ≤ 1 / 4
      rw [hset]
      simp [unlearn, κ0, μ0, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
    · have hset : {w' : Fin 2 | w' ≠ 1} = ({0} : Set (Fin 2)) := by ext x; fin_cases x <;> simp
      change ((unlearn 0) 1).real {w' : Fin 2 | w' ≠ 1} ≤ 1 / 4
      rw [hset]
      simp [unlearn, κ0, μ1, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hjoint_MS : P.map (fun ω ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
      (Kernel.parallelComp Kernel.id κ_WU) ∘ₘ (P.map (fun ω ↦ (M ω, S ω))) := by
    ext E hE
    have hcomp_eq : (fun ω : Fin 2 × Fin 2 ↦ (M ω, (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω))) =
        fun ω ↦ (ω.1, g_WU ω.1) := rfl
    have hms_eq : (fun ω : Fin 2 × Fin 2 ↦ (M ω, S ω)) = fun ω ↦ (ω.1, ω.1) := rfl
    rw [hcomp_eq, hms_eq, Measure.map_apply Measurable.of_discrete hE,
      Measure.bind_apply hE (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hE) Measurable.of_discrete,
      ← lintegral_indicator_one (Measurable.of_discrete hE)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Kernel.parallelComp_apply, Kernel.id_apply, Kernel.deterministic_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left hE,
      Measure.dirac_apply' _ (measurable_prodMk_left hE)]
    rfl
  have hmarg_WU : P.map (fun ω ↦ (fun k ↦ W_tgt k ω, fun k ↦ U_req k ω)) = κ_WU ∘ₘ (P.map S) := by
    have hcomp_eq : (fun ω : Fin 2 × Fin 2 ↦ (fun k : Fin 1 ↦ W_tgt k ω,
      fun k : Fin 1 ↦ U_req k ω)) =
        g_WU ∘ S := rfl
    rw [hcomp_eq, ← Measure.map_map Measurable.of_discrete measurable_fst,
      Measure.deterministic_comp_eq_map Measurable.of_discrete]
  have hindep : ∀ i : Fin 1, condMutualInfoRVReal (W_bar (Equiv.refl (Fin 1) i))
      (W_tgt (Equiv.refl (Fin 1) i))
      (fun ω ↦ (M ω, (strictPrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ W_tgt k ω) i,
        inclusivePrefixTuple (Equiv.refl (Fin 1)) (fun k ↦ U_req k ω) i))) P = 0 := by
    intro i
    rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    intro wb wt ⟨m, h_i⟩
    by_cases hmw : m = wt
    · subst hmw
      have hset1 : (fun x : Fin 2 × Fin 2 ↦ (M x, (strictPrefixTuple (Equiv.refl (Fin 1))
          (fun k ↦ W_tgt k x) i, inclusivePrefixTuple (Equiv.refl (Fin 1))
          (fun k ↦ U_req k x) i))) ⁻¹' {(m, h_i)} ⊆ W_tgt (Equiv.refl (Fin 1) i) ⁻¹' {m} := by
        rintro ⟨x1, x2⟩ hx
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, M, W_tgt] at hx ⊢
        exact hx.1
      rw [Set.inter_eq_self_of_subset_right hset1]
    · have hemp : W_tgt (Equiv.refl (Fin 1) i) ⁻¹' {wt} ∩
          (fun x : Fin 2 × Fin 2 ↦ (M x, (strictPrefixTuple (Equiv.refl (Fin 1))
            (fun k ↦ W_tgt k x) i, inclusivePrefixTuple (Equiv.refl (Fin 1))
            (fun k ↦ U_req k x) i))) ⁻¹' {(m, h_i)} = ∅ := by
        ext ⟨x1, x2⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, M,
          W_tgt, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩
        exact hmw (h2.symm.trans h1)
      have hsub : W_bar (Equiv.refl (Fin 1) i) ⁻¹' {wb} ∩ (W_tgt (Equiv.refl (Fin 1) i) ⁻¹' {wt} ∩
          (fun x : Fin 2 × Fin 2 ↦ (M x, (strictPrefixTuple (Equiv.refl (Fin 1))
            (fun k ↦ W_tgt k x) i, inclusivePrefixTuple (Equiv.refl (Fin 1))
            (fun k ↦ U_req k x) i))) ⁻¹' {(m, h_i)}) = ∅ := by
        rw [hemp, Set.inter_empty]
      rw [hsub, hemp, measureReal_empty, zero_mul, mul_zero]
  have hcond_err : ∀ (i : Fin 1) (d : Fin 2) (u : Unit),
      P.real {ω | W_bar (Equiv.refl (Fin 1) i) ω ≠ W_tgt (Equiv.refl (Fin 1) i) ω ∧
        S ω = d ∧ U_req (Equiv.refl (Fin 1) i) ω = u} ≤
        pairRecoveryError learn unlearn (sOf d) (uOf u) *
          P.real {ω | S ω = d ∧ U_req (Equiv.refl (Fin 1) i) ω = u} := by
    intro i d _
    have hP_d : P.real {ω | S ω = d ∧ U_req (Equiv.refl (Fin 1) i) ω = ()} = 1 / 2 := by
      have hset_eq : {ω : Fin 2 × Fin 2 | S ω = d ∧ U_req (Equiv.refl (Fin 1) i) ω = ()} =
          Prod.fst ⁻¹' {d} := by
        ext ω; simp [S, U_req]
      rw [hset_eq, Measure.real, ← Measure.map_apply measurable_fst (measurableSet_singleton d),
        show P.map Prod.fst = P.fst from rfl, Measure.fst_compProd,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d), PMF.uniformFintype_apply,
        Fintype.card_fin]
      norm_num
    have hP_err_d : P.real {ω | W_bar (Equiv.refl (Fin 1) i) ω ≠ W_tgt (Equiv.refl (Fin 1) i) ω ∧
        S ω = d ∧ U_req (Equiv.refl (Fin 1) i) ω = ()} = 1 / 8 := by
      have hset_eq : {ω : Fin 2 × Fin 2 | W_bar (Equiv.refl (Fin 1) i) ω ≠
          W_tgt (Equiv.refl (Fin 1) i) ω ∧ S ω = d ∧ U_req (Equiv.refl (Fin 1) i) ω = ()} =
          {(d, 1 - d)} := by
        ext ⟨x1, x2⟩
        fin_cases d <;> fin_cases x1 <;> fin_cases x2 <;> simp [W_bar, W_tgt, S, U_req]
      rw [hset_eq, Measure.real]
      change (((PMF.uniformFintype (Fin 2)).toMeasure ⊗ₘ κ0) {(d, 1 - d)}).toReal = 1 / 8
      rw [Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype]
      have hsum_d : ∑ a : Fin 2, (κ0 a (Prod.mk a ⁻¹' {(d, 1 - d)}) *
          ((PMF.uniformFintype (Fin 2)).toMeasure) {a}) =
          (κ0 d {1 - d} * (1 / 2 : ℝ≥0∞)) := by
        rw [Finset.sum_eq_single d]
        · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d),
            PMF.uniformFintype_apply, Fintype.card_fin]
          congr 1
          · congr 1; ext x; simp [Prod.ext_iff]
          · norm_num
        · intro a _ had
          have hemp : Prod.mk a ⁻¹' {(d, 1 - d)} = ∅ := by
            ext x
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨rfl, _⟩
            exact had rfl
          simp [hemp]
        · simp
      rw [hsum_d, ENNReal.toReal_mul]
      have hκ_d : (κ0 d {1 - d}).toReal = 1 / 4 := by
        fin_cases d
        · simp [κ0, μ0, Measure.dirac_apply' _ (measurableSet_singleton _)]
        · simp [κ0, μ1, Measure.dirac_apply' _ (measurableSet_singleton _)]
      have h2_eq : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by
        rw [ENNReal.toReal_div, ENNReal.toReal_one]; norm_num
      rw [hκ_d, h2_eq]
      norm_num
    have hpair_d : pairRecoveryError learn unlearn (sOf d) (uOf ()) = 1 / 4 := by
      dsimp [pairRecoveryError, sOf, uOf, learn]
      rw [retainedDataset_zero, Fin.sum_univ_two]
      fin_cases d
      · simp only [Fin.zero_eta, Fin.isValue, f, Multiset.mem_singleton, ↓reduceIte,
          deterministicLearner_apply, Measure.real,
          Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
          Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one, one_mul,
          Set.indicator_of_notMem, zero_ne_one, not_false_eq_true, ENNReal.toReal_zero,
          zero_mul, add_zero]
        have hset : {w' : Fin 2 | w' ≠ 0} = ({1} : Set (Fin 2)) := by ext x; fin_cases x <;> simp
        rw [Measure.dirac_bind κ0.measurable, hset]
        simp [κ0, μ0, Measure.dirac_apply' _ (measurableSet_singleton _)]
      · simp only [Fin.mk_one, Fin.isValue, f, Multiset.mem_singleton,
          deterministicLearner_apply, Measure.real,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        have h01 : ¬((0 : Fin 2) = 1) := by decide
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [ite_eq_right h01, Set.indicator_of_notMem h10,
          Set.indicator_of_mem (Set.mem_singleton 1)]
        have hset : {w' : Fin 2 | w' ≠ 1} = ({0} : Set (Fin 2)) := by ext x; fin_cases x <;> simp
        change (0 : ℝ≥0∞).toReal * _ + (1 : ℝ≥0∞).toReal *
            (((unlearn 0) ∘ₘ Measure.dirac 1) {w' : Fin 2 | w' ≠ 1}).toReal = 1 / 4
        rw [ENNReal.toReal_zero, zero_mul, zero_add, ENNReal.toReal_one, one_mul,
          Measure.dirac_bind κ0.measurable, hset]
        simp [κ0, μ1, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [hP_err_d, hP_d, hpair_d]
    norm_num
  have hlb := information_lb_discrete_of_unlearning (by simp) (by norm_num) (by norm_num)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) κ_WU hjoint_MS hmarg_WU (Equiv.refl (Fin 1))
    hindep hru hutil sOf uOf (fun _ ↦ by simp [sOf]) (fun _ _ ↦ by simp [uOf])
    (fun _ ↦ by simp [uOf]) hcond_err
  have hmi_pos : 0 < mutualInfoRV M S P := by
    rw [mutualInfoRV_def, mutualInfo_def]
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero, klDiv_eq_zero_iff] at h0
    let ρ := P.map (fun ω ↦ (M ω, S ω))
    have h01 : ρ {(0, 1)} = (ρ.fst.prod ρ.snd) {(0, 1)} := congrArg (fun m ↦ m {(0, 1)}) h0
    have hlhs : ρ {(0, 1)} = 0 := by
      dsimp [ρ]
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
      have hemp : (fun ω : Fin 2 × Fin 2 ↦ (M ω, S ω)) ⁻¹' {(0, 1)} = ∅ := by
        ext ⟨x1, x2⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, M, S,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h⟩
        exact absurd h (by decide)
      rw [hemp, measure_empty]
    have hmarg : ρ.fst = (PMF.uniformFintype (Fin 2)).toMeasure ∧
        ρ.snd = (PMF.uniformFintype (Fin 2)).toMeasure := by
      have hmap : P.map Prod.fst = (PMF.uniformFintype (Fin 2)).toMeasure := by
        change P.fst = _; exact Measure.fst_compProd _ _
      constructor
      · dsimp [ρ]; rw [Measure.fst,
        Measure.map_map measurable_fst Measurable.of_discrete]; exact hmap
      · dsimp [ρ]; rw [Measure.snd,
        Measure.map_map measurable_snd Measurable.of_discrete]; exact hmap
    have hset01 : ({((0 : Fin 2), (1 : Fin 2))} : Set (Fin 2 × Fin 2)) = {0} ×ˢ {1} :=
      Set.singleton_prod_singleton.symm
    rw [hmarg.1, hmarg.2, hset01, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin] at h01
    rw [← hset01, hlhs] at h01
    norm_num at h01
  exact ⟨P, hP_prob, S, M, W_tgt, U_req, W_bar, κ_WU, hκ_WU, learn, fun _ ↦ inferInstance,
    unlearn, hunlearn_markov, sOf, uOf, fun _ ↦ by simp [sOf], fun _ _ ↦ by simp [uOf],
    fun _ ↦ by simp [uOf], hcond_err, hru, hutil, hjoint_MS, hmarg_WU, hindep,
    by simpa only [Nat.cast_one] using hlb, hmi_pos⟩

end DiscreteMemorizationLB

end Papers.arxiv_2610_10519
