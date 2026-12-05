module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Richter, Adi Ben-Ari, Tom Talpir, Elad
   Schneidman, "Sample complexity bounds for the Jensen-Shannon divergence", arXiv:2607.06270
   (v1), https://arxiv.org/abs/2607.06270. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06270.HypothesisTesting

/-!
# Distributed Majority-Vote Classification, Binomial Tail Bounds, and Asymmetric Counterexample

This module formalizes Section 3 (*"Sample complexity of distributed binary detection scales as the
squared inverse JSD"*) of `main.tex` (`arXiv:2607.06270v1`) using
canonical `PMF`, `ProbabilityTheory.prodPMF`, and `ProbabilityTheory.bernoulliMeasure.toPMF`
carriers, together with a Case-2 formal refutation of the unconstrained fixed-source version of
Theorem 2 (`thm:sample_complexity_multi`) and sound restricted counterparts.

## Main declarations

- `Papers.arxiv_2607_06270.majorityVoteCount`,
  `Papers.arxiv_2607_06270.majorityVoteClassifier`: per-label vote counts and majority-vote
  aggregation $\mathcal{C}_{\mathrm{multi}}$ of $N$ single-sample votes.
- `Papers.arxiv_2607_06270.bernoulliBoolPMF`,
  `Papers.arxiv_2607_06270.iidBernoulliMajorityError`: canonical Bernoulli `PMF Bool` (from
  `ProbabilityTheory.bernoulliMeasure`) and the i.i.d. $\mathrm{Bernoulli}(p)^{\otimes N}$
  majority error tail probability via `ProbabilityTheory.prodPMF`.
- `Papers.arxiv_2607_06270.typeIError_majorityVoteClassifier_eq`,
  `Papers.arxiv_2607_06270.typeIIError_majorityVoteClassifier_eq`: exact identities equating
  fixed-source majority-vote Type-I and Type-II errors with i.i.d. Bernoulli majority tails.
- `Papers.arxiv_2607_06270.iidBernoulliMajorityError_le`,
  `Papers.arxiv_2607_06270.typeIError_majorityVoteClassifier_le`,
  `Papers.arxiv_2607_06270.typeIIError_majorityVoteClassifier_le`: Hoeffding/Chernoff binomial
  majority-tail bound (`eq:hoeff_bound`) proved unconditionally under standard Lean axioms.
- `Papers.arxiv_2607_06270.singleBayesError_mul_one_sub_le`,
  `Papers.arxiv_2607_06270.iidBernoulliMajorityError_le_one_sub_sq_rpow`,
  `Papers.arxiv_2607_06270.one_sub_sq_jsDiv2_rpow_half_le_iff`,
  `Papers.arxiv_2607_06270.half_sq_jsDiv2_le_neg_log_sqrt`,
  `Papers.arxiv_2607_06270.neg_log_sqrt_one_sub_sq_jsDiv2_bounds`: intermediate error-variance,
  exponential-decay, and asymptotic logarithmic bounds (Eqs. `(30)`–`(35)`,
  `eq:single_err_var_bound`–`eq:final_N_bound`, `main.tex:277-305`).
- `Papers.arxiv_2607_06270.iidBernoulliMajorityError_le_of_sample_complexity`,
  `Papers.arxiv_2607_06270.bayesError_majorityVoteClassifier_le_of_sample_complexity`,
  `Papers.arxiv_2607_06270.bayesError_majorityVoteClassifier_le_of_symmetric_errors`: valid i.i.d.
  $\mathrm{Bernoulli}(p_e)$ proof-model bound and fixed-source restricted counterparts for
  Theorem 2 (`thm:sample_complexity_multi`).
- `Papers.arxiv_2607_06270.exists_counterexample_majorityVote_asymmetric`,
  `Papers.arxiv_2607_06270.not_sample_complexity_multi`,
  `Papers.arxiv_2607_06270.exists_intended_domain_joint_witness_fin2`: explicit $\mathrm{Fin}\,2$
  counterexample and formal refutation of unconstrained Theorem 2 (`thm:sample_complexity_multi`) in
  the fixed-source model, plus a standing-hypothesis non-vacuity witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.06270v1`):

- Equations `(24)`, `(26)`–`(28)` (`\label{eq:maj_vote_err}`, lines 235–268):
  `majorityVoteCount`, `majorityVoteClassifier`,
  `bernoulliBoolPMF`, `iidBernoulliMajorityError`, `typeIError_majorityVoteClassifier_eq`,
  `typeIIError_majorityVoteClassifier_eq`, `iidBernoulliMajorityError_le`.
- Equations `(30)`–`(35)` (`\label{eq:single_err_var_bound}`–`\label{eq:final_N_bound}`, lines
  276–306): `singleBayesError_mul_one_sub_le`, `iidBernoulliMajorityError_le_one_sub_sq_rpow`,
  `one_sub_sq_jsDiv2_rpow_half_le_iff`, `half_sq_jsDiv2_le_neg_log_sqrt`,
  `neg_log_sqrt_one_sub_sq_jsDiv2_bounds`.
- Theorem `\label{thm:sample_complexity_multi}` (`\label{eq:thm_N_bound_multi}`, lines 244–251):
  refuted in the unconstrained fixed-source asymmetric model (`not_sample_complexity_multi`,
  `exists_counterexample_majorityVote_asymmetric`); verified in the i.i.d.
  $\mathrm{Bernoulli}(p_e)$ model (`iidBernoulliMajorityError_le_of_sample_complexity`) and under
  bounded or symmetric conditional error rates
  (`bayesError_majorityVoteClassifier_le_of_sample_complexity`,
  `bayesError_majorityVoteClassifier_le_of_symmetric_errors`).

## Formalization Notes

Theorem 2 (`\label{thm:sample_complexity_multi}`, `main.tex:244`) is false as stated in the
fixed-source hypothesis testing setup (`main.tex:59-77`) when the Bayes-optimal single-sample
classifier has asymmetric conditional error rates $\alpha \ne \beta$; see
`not_sample_complexity_multi`, `exists_counterexample_majorityVote_asymmetric`, and
`README.md#formalization-notes`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_06270

/-! ### Majority-vote aggregation and canonical i.i.d. Bernoulli error tail -/

section MajorityVote

variable {X : Type*} {N : ℕ}

private lemma sum_prod_const_bool (N : ℕ) (g : Bool → ℝ) :
    (∑ e : Fin N → Bool, ∏ i : Fin N, g (e i)) = (∑ b : Bool, g b) ^ N := by
  have hpi : (∏ _ : Fin N, ∑ b : Bool, g b) =
      ∑ e ∈ Fintype.piFinset (fun _ : Fin N ↦ (Finset.univ : Finset Bool)),
        ∏ i : Fin N, g (e i) :=
    Finset.prod_univ_sum (fun _ : Fin N ↦ (Finset.univ : Finset Bool)) (fun _ b ↦ g b)
  rw [Fintype.piFinset_univ] at hpi
  rw [← hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The number of coordinates $i \in \mathrm{Fin}\,N$ of a sample $x : \mathrm{Fin}\,N \to X$ on
which the single-sample classifier $c : X \to \mathrm{Bool}$ outputs label $b \in \mathrm{Bool}$. -/
def majorityVoteCount (c : X → Bool) (b : Bool) (x : Fin N → X) : ℕ :=
  (Finset.univ.filter (fun i : Fin N ↦ c (x i) = b)).card

/-- Unfolding formula for `majorityVoteCount`. -/
theorem majorityVoteCount_def (c : X → Bool) (b : Bool) (x : Fin N → X) :
    majorityVoteCount c b x = (Finset.univ.filter (fun i : Fin N ↦ c (x i) = b)).card := by
  rfl

/-- The vote counts for `true` and `false` across $N$ samples sum to $N$. -/
theorem majorityVoteCount_true_add_false (c : X → Bool) (x : Fin N → X) :
    majorityVoteCount c true x + majorityVoteCount c false x = N := by
  rw [majorityVoteCount_def, majorityVoteCount_def]
  have heq : Finset.univ.filter (fun i : Fin N ↦ c (x i) = false) =
      Finset.univ.filter (fun i : Fin N ↦ ¬ (c (x i) = true)) := by
    ext i; simp
  rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Equivalence between the real majority condition $\frac{N}{2} \le \mathrm{count}_b(x)$ and the
natural-number inequality $N \le 2\,\mathrm{count}_b(x)$. -/
theorem majorityVoteCount_ge_half_iff (c : X → Bool) (b : Bool) (x : Fin N → X) :
    (N : ℝ) / 2 ≤ (majorityVoteCount c b x : ℝ) ↔ N ≤ 2 * majorityVoteCount c b x := by
  rw [div_le_iff₀ zero_lt_two, mul_comm]
  exact_mod_cast Iff.rfl

/-- The majority-vote classifier $\mathcal{C}_{\mathrm{multi}}(x) =
\mathrm{decide}\bigl(N \le 2\,\mathrm{majorityVoteCount}\,c\,\mathrm{true}\,x\bigr)$ built from $N$
copies of a single-sample classifier $c : X \to \mathrm{Bool}$. When $N$ is odd, this coincides
with the unique modal label among $\{c(x_1), \dots, c(x_N)\}$. -/
def majorityVoteClassifier (c : X → Bool) (x : Fin N → X) : Bool :=
  decide (N ≤ 2 * majorityVoteCount c true x)

/-- Unfolding formula for `majorityVoteClassifier`. -/
theorem majorityVoteClassifier_def (c : X → Bool) :
    majorityVoteClassifier (N := N) c =
      fun x ↦ decide (N ≤ 2 * majorityVoteCount c true x) := by
  rfl

/-- `majorityVoteClassifier c x = true` if and only if
$N \le 2\,\mathrm{count}_{\mathrm{true}}(x)$. -/
@[simp, grind =]
theorem majorityVoteClassifier_eq_true_iff {c : X → Bool} {x : Fin N → X} :
    majorityVoteClassifier c x = true ↔ N ≤ 2 * majorityVoteCount c true x := by
  rw [majorityVoteClassifier_def, decide_eq_true_iff]

/-- `majorityVoteClassifier c x = false` if and only if
$2\,\mathrm{count}_{\mathrm{true}}(x) < N$. -/
@[simp, grind =]
theorem majorityVoteClassifier_eq_false_iff {c : X → Bool} {x : Fin N → X} :
    majorityVoteClassifier c x = false ↔ 2 * majorityVoteCount c true x < N := by
  rw [majorityVoteClassifier_def, decide_eq_false_iff_not, not_le]

/-- When $N$ is odd, `majorityVoteClassifier c x = true` if and only if strictly more votes are
`true` than `false`. -/
theorem majorityVoteClassifier_eq_true_iff_gt_of_odd (hodd : Odd N) (c : X → Bool)
    (x : Fin N → X) :
    majorityVoteClassifier c x = true ↔
      majorityVoteCount c false x < majorityVoteCount c true x := by
  rw [majorityVoteClassifier_eq_true_iff]
  have hsum := majorityVoteCount_true_add_false c x
  obtain ⟨k, rfl⟩ := hodd
  omega

/-- When $N$ is odd, `majorityVoteClassifier c x = false` if and only if at least half of the $N$
single-sample votes are `false`: $N \le 2\,\mathrm{count}_{\mathrm{false}}(x)$. -/
theorem majorityVoteClassifier_eq_false_iff_of_odd (hodd : Odd N) (c : X → Bool)
    (x : Fin N → X) :
    majorityVoteClassifier c x = false ↔ N ≤ 2 * majorityVoteCount c false x := by
  rw [majorityVoteClassifier_eq_false_iff]
  have hsum := majorityVoteCount_true_add_false c x
  obtain ⟨k, rfl⟩ := hodd
  omega

/-- Canonical Bernoulli probability mass function on `Bool` with parameter $p \in [0, 1]$,
obtained as `(ProbabilityTheory.bernoulliMeasure true false p).toPMF`. -/
noncomputable def bernoulliBoolPMF (p : unitInterval) : PMF Bool :=
  (ProbabilityTheory.bernoulliMeasure true false p).toPMF

/-- Unfolding formula for `bernoulliBoolPMF`. -/
theorem bernoulliBoolPMF_def (p : unitInterval) :
    bernoulliBoolPMF p = (ProbabilityTheory.bernoulliMeasure true false p).toPMF := by
  rfl

/-- Evaluation of `bernoulliBoolPMF p` at `true`: $\mathrm{Bern}(p)(\mathrm{true}) = p$. -/
@[simp, grind =]
theorem bernoulliBoolPMF_true (p : unitInterval) :
    (bernoulliBoolPMF p true).toReal = (p : ℝ) := by
  rw [bernoulliBoolPMF_def, Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton true)]
  simp [unitInterval.coe_toNNReal]

/-- Evaluation of `bernoulliBoolPMF p` at `false`: $\mathrm{Bern}(p)(\mathrm{false}) = 1 - p$. -/
@[simp, grind =]
theorem bernoulliBoolPMF_false (p : unitInterval) :
    (bernoulliBoolPMF p false).toReal = 1 - (p : ℝ) := by
  rw [bernoulliBoolPMF_def, Measure.toPMF_apply,
    ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton false)]
  simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- The probability $\Pr_{E \sim \mathrm{Bern}(p)^{\otimes N}}\bigl[\sum_{i=1}^N E_i \ge N/2\bigr]$
that at least half of $N$ i.i.d. $\mathrm{Bernoulli}(p)$ error indicators equal `true`, defined on
the canonical product measure `ProbabilityTheory.prodPMF (fun _ ↦ bernoulliBoolPMF p)`. -/
noncomputable def iidBernoulliMajorityError (p : unitInterval) (N : ℕ) : ℝ :=
  ∑ e ∈ Finset.univ.filter
      (fun e : Fin N → Bool ↦ N ≤ 2 * (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card),
    (prodPMF (fun _ : Fin N ↦ bernoulliBoolPMF p) e).toReal

/-- Unfolding formula for `iidBernoulliMajorityError`. -/
theorem iidBernoulliMajorityError_def (p : unitInterval) (N : ℕ) :
    iidBernoulliMajorityError p N =
      ∑ e ∈ Finset.univ.filter
          (fun e : Fin N → Bool ↦
            N ≤ 2 * (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card),
        (prodPMF (fun _ : Fin N ↦ bernoulliBoolPMF p) e).toReal := by
  rfl

/-- Nonnegativity of `iidBernoulliMajorityError`. -/
theorem iidBernoulliMajorityError_nonneg (p : unitInterval) (N : ℕ) :
    0 ≤ iidBernoulliMajorityError p N :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Upper bound `iidBernoulliMajorityError p N ≤ 1`. -/
theorem iidBernoulliMajorityError_le_one (p : unitInterval) (N : ℕ) :
    iidBernoulliMajorityError p N ≤ 1 := by
  rw [iidBernoulliMajorityError_def,
    ← (prodPMF (fun _ : Fin N ↦ bernoulliBoolPMF p)).sum_toReal_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- Explicit product-sum formula for `iidBernoulliMajorityError`:
$\sum_{\mathrm{maj}(e)} \prod_{i=1}^N p^{e_i}(1 - p)^{1 - e_i}$. -/
theorem iidBernoulliMajorityError_eq_sum_prod (p : unitInterval) (N : ℕ) :
    iidBernoulliMajorityError p N =
      ∑ e ∈ Finset.univ.filter
          (fun e : Fin N → Bool ↦
            N ≤ 2 * (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card),
        ∏ i : Fin N, if e i = true then (p : ℝ) else 1 - (p : ℝ) := by
  rw [iidBernoulliMajorityError_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [toReal_prodPMF_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases e i <;> simp

private lemma sum_prodPMF_majorityVoteCount_eq [Fintype X] (P : PMF X) (c : X → Bool) (b : Bool)
    {q : unitInterval}
    (hq : (q : ℝ) = ∑ y ∈ Finset.univ.filter (fun y : X ↦ c y = b), (P y).toReal) :
    (∑ x ∈ Finset.univ.filter (fun x : Fin N → X ↦ N ≤ 2 * majorityVoteCount c b x),
        (prodPMF (fun _ : Fin N ↦ P) x).toReal) =
      iidBernoulliMajorityError q N := by
  classical
  set S : Finset (Fin N → Bool) :=
    Finset.univ.filter
      (fun e : Fin N → Bool ↦ N ≤ 2 * (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card)
  let phi : (Fin N → X) → (Fin N → Bool) := fun x i ↦ decide (c (x i) = b)
  have hcount (x : Fin N → X) :
      majorityVoteCount c b x = (Finset.univ.filter (fun i : Fin N ↦ phi x i = true)).card := by
    simp [majorityVoteCount_def, phi]
  have hfilter : Finset.univ.filter (fun x : Fin N → X ↦ N ≤ 2 * majorityVoteCount c b x) =
      Finset.univ.filter (fun x : Fin N → X ↦ phi x ∈ S) := by
    ext x
    simp [S, hcount]
  rw [hfilter, iidBernoulliMajorityError_eq_sum_prod,
    ← Finset.sum_fiberwise_of_maps_to (g := phi) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hfiber : Finset.filter (fun x : Fin N → X ↦ phi x = e)
        (Finset.univ.filter (fun x : Fin N → X ↦ phi x ∈ S)) =
      Fintype.piFinset (fun i : Fin N ↦
        Finset.univ.filter (fun y : X ↦ decide (c y = b) = e i)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff, phi]
    exact ⟨fun ⟨_, h⟩ i ↦ h i, fun h ↦ ⟨by rwa [show (fun i ↦ decide (c (x i) = b)) = e
      from funext h], h⟩⟩
  rw [hfiber]
  simp_rw [toReal_prodPMF_apply]
  rw [← Finset.prod_univ_sum
    (fun i : Fin N ↦ Finset.univ.filter (fun y : X ↦ decide (c y = b) = e i))
    (fun (_ : Fin N) (y : X) ↦ (P y).toReal)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases hbi : e i with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, hq]
    have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun y : X ↦ c y = b) (f := fun y : X ↦ (P y).toReal)
    rw [P.sum_toReal_eq_one] at hpart
    linarith
  · simp [hq]

/-- Exact reduction for Type-I error of `majorityVoteClassifier c`: under $H_0 : P^{\otimes N}$,
$\alpha(\mathcal{C}_{\mathrm{multi}}) =
\mathrm{iidBernoulliMajorityError}\,\alpha(c)\,N$. -/
theorem typeIError_majorityVoteClassifier_eq [Fintype X] (P : PMF X) (c : X → Bool) :
    typeIError P (majorityVoteClassifier (N := N) c) =
      iidBernoulliMajorityError ⟨singleTypeIError P c, singleTypeIError_mem_Icc P c⟩ N := by
  rw [typeIError_def, rejectRegionQ_def,
    ← sum_prodPMF_majorityVoteCount_eq P c true (singleTypeIError_def P c)]
  rfl

/-- Exact reduction for Type-II error of `majorityVoteClassifier c` (odd $N$): under
$H_1 : Q^{\otimes N}$, $\beta(\mathcal{C}_{\mathrm{multi}}) =
\mathrm{iidBernoulliMajorityError}\,\beta(c)\,N$. -/
theorem typeIIError_majorityVoteClassifier_eq [Fintype X] (Q : PMF X) (hodd : Odd N)
    (c : X → Bool) :
    typeIIError Q (majorityVoteClassifier (N := N) c) =
      iidBernoulliMajorityError ⟨singleTypeIIError Q c, singleTypeIIError_mem_Icc Q c⟩ N := by
  rw [typeIIError_def, rejectRegionP_def,
    ← sum_prodPMF_majorityVoteCount_eq Q c false (singleTypeIIError_def Q c)]
  congr 1
  ext x
  simp [majorityVoteClassifier_eq_false_iff_of_odd hodd]

/-- **Hoeffding/Chernoff binomial majority-tail bound**: for
$p \in [0, \frac{1}{2}]$ and any $N \in \mathbb{N}$,
$\Pr_{E \sim \mathrm{Bern}(p)^{\otimes N}}\bigl[\sum_{i=1}^N E_i \ge N / 2\bigr] \le
\bigl(2\sqrt{p(1 - p)}\bigr)^N$ (matching Hoeffding 1963 Theorem 1 via the exact exponential tilt
$r^2 = (1 - p) / p$). -/
theorem iidBernoulliMajorityError_le {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2) (N : ℕ) :
    iidBernoulliMajorityError p N ≤ (2 * √((p : ℝ) * (1 - (p : ℝ)))) ^ N := by
  rw [iidBernoulliMajorityError_eq_sum_prod]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  rcases hp0.eq_or_lt with hp_zero | hp_pos
  · rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simp
    · rw [Finset.sum_eq_zero]
      · positivity
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        have hcard_pos : 0 < (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card := by omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, ← hp_zero])
  · have h1p : 0 < 1 - (p : ℝ) := by linarith
    set r := √((1 - (p : ℝ)) / (p : ℝ))
    have hr_ge : 1 ≤ r := by
      dsimp [r]
      rw [Real.one_le_sqrt, one_le_div hp_pos]
      linarith
    have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
    have hr2 : r ^ 2 = (1 - (p : ℝ)) / (p : ℝ) := Real.sq_sqrt (div_nonneg h1p.le hp0)
    have hpr2 : (p : ℝ) * r ^ 2 = 1 - (p : ℝ) := by
      rw [hr2, mul_div_cancel₀ _ hp_pos.ne']
    have hprod_r : r * (2 * √((p : ℝ) * (1 - (p : ℝ)))) = 2 * (1 - (p : ℝ)) := by
      dsimp [r]
      calc √((1 - (p : ℝ)) / (p : ℝ)) * (2 * √((p : ℝ) * (1 - (p : ℝ))))
          = 2 * (√((1 - (p : ℝ)) / (p : ℝ)) * √((p : ℝ) * (1 - (p : ℝ)))) := by ring
        _ = 2 * √(((1 - (p : ℝ)) / (p : ℝ)) * ((p : ℝ) * (1 - (p : ℝ)))) := by
            rw [← Real.sqrt_mul (div_nonneg h1p.le hp0)]
        _ = 2 * √((1 - (p : ℝ)) ^ 2) := by
            congr 2
            have := hp_pos.ne'
            field_simp
        _ = 2 * (1 - (p : ℝ)) := by rw [Real.sqrt_sq h1p.le]
    refine le_of_mul_le_mul_left ?_ (pow_pos hr_pos N)
    rw [← mul_pow, hprod_r, Finset.mul_sum]
    have hterm_le (e : Fin N → Bool)
        (he : e ∈ Finset.univ.filter
          (fun e : Fin N → Bool ↦ N ≤ 2 * (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card)) :
        r ^ N * (∏ i : Fin N, if e i = true then (p : ℝ) else 1 - (p : ℝ)) ≤
          ∏ i : Fin N, if e i = true then (p : ℝ) * r ^ 2 else 1 - (p : ℝ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      set k := (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card
      have hrN : r ^ N ≤ (r ^ 2) ^ k := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hr_ge he
      have hr2k : (r ^ 2) ^ k = ∏ i : Fin N, if e i = true then r ^ 2 else 1 := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hw_nonneg : 0 ≤ ∏ i : Fin N, if e i = true then (p : ℝ) else 1 - (p : ℝ) :=
        Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith
      calc r ^ N * (∏ i : Fin N, if e i = true then (p : ℝ) else 1 - (p : ℝ))
          ≤ (∏ i : Fin N, if e i = true then r ^ 2 else 1) *
              (∏ i : Fin N, if e i = true then (p : ℝ) else 1 - (p : ℝ)) := by
            rw [← hr2k]
            exact mul_le_mul_of_nonneg_right hrN hw_nonneg
        _ = ∏ i : Fin N, if e i = true then (p : ℝ) * r ^ 2 else 1 - (p : ℝ) := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            split_ifs <;> ring
    have hsum_all :
        (∑ e : Fin N → Bool, ∏ i : Fin N, if e i = true then (p : ℝ) * r ^ 2 else 1 - (p : ℝ)) =
          (2 * (1 - (p : ℝ))) ^ N := by
      rw [sum_prod_const_bool N (fun b : Bool ↦ if b = true then (p : ℝ) * r ^ 2 else 1 - (p : ℝ)),
        Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, hpr2]
      ring
    rw [← hsum_all]
    refine (Finset.sum_le_sum hterm_le).trans ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun e ↦
      Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith

/-- Upper bound on the Type-I error of `majorityVoteClassifier c` when
$\alpha(c) \le \frac{1}{2}$. -/
theorem typeIError_majorityVoteClassifier_le [Fintype X] (P : PMF X) (c : X → Bool)
    (hα : singleTypeIError P c ≤ 1 / 2) :
    typeIError P (majorityVoteClassifier (N := N) c) ≤
      (2 * √(singleTypeIError P c * (1 - singleTypeIError P c))) ^ N := by
  rw [typeIError_majorityVoteClassifier_eq P c]
  exact iidBernoulliMajorityError_le hα N

/-- Upper bound on the Type-II error of `majorityVoteClassifier c` for odd $N$ when
$\beta(c) \le \frac{1}{2}$. -/
theorem typeIIError_majorityVoteClassifier_le [Fintype X] (Q : PMF X) (hodd : Odd N)
    (c : X → Bool) (hβ : singleTypeIIError Q c ≤ 1 / 2) :
    typeIIError Q (majorityVoteClassifier (N := N) c) ≤
      (2 * √(singleTypeIIError Q c * (1 - singleTypeIIError Q c))) ^ N := by
  rw [typeIIError_majorityVoteClassifier_eq Q hodd c]
  exact iidBernoulliMajorityError_le hβ N

end MajorityVote

/-! ### Error-variance, logarithmic, and $O(1/d^2)$ majority-vote sample complexity bounds -/

section MajorityVoteSampleComplexity

private lemma mul_one_sub_le_quarter_one_sub_sq {p d : ℝ} (hp0 : 0 ≤ p) (hd0 : 0 ≤ d)
    (hpd : p ≤ (1 / 2 : ℝ) * (1 - d)) :
    p * (1 - p) ≤ (1 / 4 : ℝ) * (1 - d ^ 2) := by
  rw [← abs_of_nonneg hp0]
  have habs : |p| ≤ (1 / 2 : ℝ) * (1 - d) := by rwa [abs_of_nonneg hp0]
  have h1 : 0 ≤ (1 / 2 : ℝ) * (1 - d) - |p| := sub_nonneg.mpr habs
  have h2 : 0 ≤ (1 / 2 : ℝ) * (1 + d) - |p| := by linarith
  linarith [mul_nonneg h1 h2]

private lemma two_mul_sqrt_mul_one_sub_pow_le {p d : ℝ} (hp0 : 0 ≤ p) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hpd : p ≤ (1 / 2 : ℝ) * (1 - d)) (N : ℕ) :
    (2 * √(p * (1 - p))) ^ N ≤ (1 - d ^ 2) ^ ((N : ℝ) / 2) := by
  have h1d2 : 0 ≤ 1 - d ^ 2 := by nlinarith
  have hbase : 2 * √(p * (1 - p)) ≤ √(1 - d ^ 2) := by
    calc 2 * √(p * (1 - p))
        ≤ 2 * √((1 / 4 : ℝ) * (1 - d ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (mul_one_sub_le_quarter_one_sub_sq hp0 hd0 hpd)) zero_le_two
      _ = 2 * (√(1 / 4 : ℝ) * √(1 - d ^ 2)) := by rw [Real.sqrt_mul (by norm_num)]
      _ = √(1 - d ^ 2) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
          ring
  have hrpow : √(1 - d ^ 2) ^ N = (1 - d ^ 2) ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1d2]
    congr 1
    ring
  rw [← hrpow]
  exact pow_le_pow_left₀ (by positivity) hbase N

private lemma one_sub_sq_rpow_half_le_iff {d ε : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hε : 0 < ε)
    (N : ℕ) :
    (1 - d ^ 2) ^ ((N : ℝ) / 2) ≤ ε ↔
      Real.log (1 / ε) / (-Real.log (√(1 - d ^ 2))) ≤ (N : ℝ) := by
  have h1d2_pos : 0 < 1 - d ^ 2 := by nlinarith
  have h1d2_lt : 1 - d ^ 2 < 1 := by nlinarith
  have hsqrt_pos : 0 < √(1 - d ^ 2) := Real.sqrt_pos.mpr h1d2_pos
  have hsqrt_lt : √(1 - d ^ 2) < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt h1d2_pos.le h1d2_lt
  have hneg_log_pos : 0 < -Real.log (√(1 - d ^ 2)) :=
    neg_pos.mpr (Real.log_neg hsqrt_pos hsqrt_lt)
  have hrpow_eq : (1 - d ^ 2) ^ ((N : ℝ) / 2) = Real.exp ((N : ℝ) * Real.log (√(1 - d ^ 2))) := by
    rw [Real.log_sqrt h1d2_pos.le, Real.rpow_def_of_pos h1d2_pos]
    congr 1
    ring
  rw [hrpow_eq, ← Real.le_log_iff_exp_le hε, one_div, Real.log_inv, div_le_iff₀ hneg_log_pos]
  constructor <;> intro h <;> linarith

private lemma half_sq_le_neg_log_sqrt_one_sub_sq {d : ℝ} (hd1 : d < 1) (hd0 : 0 ≤ d) :
    (1 / 2 : ℝ) * d ^ 2 ≤ -Real.log (√(1 - d ^ 2)) := by
  have h1d2_pos : 0 < 1 - d ^ 2 := by nlinarith
  rw [Real.log_sqrt h1d2_pos.le]
  linarith [Real.log_le_sub_one_of_pos h1d2_pos]

private lemma neg_log_sqrt_one_sub_sq_le_half_sq_add {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    -Real.log (√(1 - d ^ 2)) ≤ (1 / 2 : ℝ) * d ^ 2 + d ^ 4 / (2 * (1 - d ^ 2)) := by
  have h1d2_pos : 0 < 1 - d ^ 2 := by nlinarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1d2_pos)
  rw [Real.log_inv] at hlog
  have halg : (1 / 2 : ℝ) * ((1 - d ^ 2)⁻¹ - 1) =
      (1 / 2 : ℝ) * d ^ 2 + d ^ 4 / (2 * (1 - d ^ 2)) := by
    have := h1d2_pos.ne'
    field_simp
    ring
  rw [Real.log_sqrt h1d2_pos.le, ← halg]
  linarith

private lemma one_sub_sq_rpow_half_le_of_sample_complexity {d ε : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hε : 0 < ε) {N : ℕ} (hN : 2 * Real.log (1 / ε) / d ^ 2 ≤ (N : ℝ)) :
    (1 - d ^ 2) ^ ((N : ℝ) / 2) ≤ ε := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · have h1d2_pos : 0 < 1 - d ^ 2 := by nlinarith
    have h1d2_le : 1 - d ^ 2 ≤ 1 := by nlinarith
    exact (Real.rpow_le_one h1d2_pos.le h1d2_le (by positivity)).trans hε1
  · rw [one_sub_sq_rpow_half_le_iff hd0 hd1 hε N]
    refine le_trans ?_ hN
    have hlog_pos : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hε).mpr hε1.le)
    have hden_pos : 0 < (1 / 2 : ℝ) * d ^ 2 := by positivity
    have hden_le := half_sq_le_neg_log_sqrt_one_sub_sq hd1 hd0.le
    calc Real.log (1 / ε) / (-Real.log (√(1 - d ^ 2)))
        ≤ Real.log (1 / ε) / ((1 / 2 : ℝ) * d ^ 2) :=
          div_le_div_of_nonneg_left hlog_pos hden_pos hden_le
      _ = 2 * Real.log (1 / ε) / d ^ 2 := by ring

variable {X : Type*} [Fintype X]

/-- **Equation `\label{eq:single_err_var_bound}`**: for any distributions $P, Q : \mathrm{PMF}\,X$
and any Bayes-optimal single-sample classifier $c : X \to \mathrm{Bool}$,
$p_e(c)(1 - p_e(c)) \le \frac{1}{4}\bigl(1 - D_{\mathrm{JS}}(P, Q)^2\bigr)$. -/
theorem singleBayesError_mul_one_sub_le {P Q : PMF X} {c : X → Bool}
    (hc : IsBayesOptimalSingleClassifier P Q c) :
    singleBayesError P Q c * (1 - singleBayesError P Q c) ≤
      (1 / 4 : ℝ) * (1 - jsDiv2 P Q ^ 2) :=
  mul_one_sub_le_quarter_one_sub_sq (singleBayesError_nonneg P Q c) (jsDiv2_nonneg P Q)
    (singleBayesError_le_half_one_sub_jsDiv2 hc)

/-- **Equation `\label{eq:multi_err_djs_bound}`**: for any distributions $P, Q : \mathrm{PMF}\,X$
and any Bayes-optimal single-sample classifier $c : X \to \mathrm{Bool}$, the i.i.d.
$\mathrm{Bernoulli}(p_e(c))$ majority error satisfies
$\Pr\bigl[\sum_{i=1}^N E_i \ge N / 2\bigr] \le \bigl(1 - D_{\mathrm{JS}}(P, Q)^2\bigr)^{N / 2}$. -/
theorem iidBernoulliMajorityError_le_one_sub_sq_rpow {P Q : PMF X} {c : X → Bool}
    (hc : IsBayesOptimalSingleClassifier P Q c) (N : ℕ) :
    iidBernoulliMajorityError ⟨singleBayesError P Q c, singleBayesError_mem_Icc P Q c⟩ N ≤
      (1 - jsDiv2 P Q ^ 2) ^ ((N : ℝ) / 2) := by
  have hp_half := singleBayesError_le_half_of_isBayesOptimalSingleClassifier hc
  have hlin := singleBayesError_le_half_one_sub_jsDiv2 hc
  exact (iidBernoulliMajorityError_le hp_half N).trans
    (two_mul_sqrt_mul_one_sub_pow_le (singleBayesError_nonneg P Q c) (jsDiv2_nonneg P Q)
      (jsDiv2_le_one P Q) hlin N)

omit [Fintype X] in
/-- **Equation `\label{eq:N_bound}`**: when $P \ne Q$ have overlapping support and
$\epsilon > 0$, $(1 - d^2)^{N / 2} \le \epsilon \iff
N \ge \frac{\log(1/\epsilon)}{-\log(\sqrt{1 - d^2})}$ where $d = D_{\mathrm{JS}}(P, Q)$. -/
theorem one_sub_sq_jsDiv2_rpow_half_le_iff {P Q : PMF X}
    (hdisj : ¬ Disjoint P.support Q.support) (hne : P ≠ Q) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    (1 - jsDiv2 P Q ^ 2) ^ ((N : ℝ) / 2) ≤ ε ↔
      Real.log (1 / ε) / (-Real.log (√(1 - jsDiv2 P Q ^ 2))) ≤ (N : ℝ) :=
  one_sub_sq_rpow_half_le_iff ((jsDiv2_pos_iff P Q).mpr hne)
    (jsDiv2_lt_one_of_not_disjoint hdisj) hε N

omit [Fintype X] in
/-- **Equation `\label{eq:log_lower_bound}`**: when $P$ and $Q$ have overlapping support,
$\frac{1}{2} D_{\mathrm{JS}}(P, Q)^2 \le -\log\bigl(\sqrt{1 - D_{\mathrm{JS}}(P, Q)^2}\bigr)$. -/
theorem half_sq_jsDiv2_le_neg_log_sqrt {P Q : PMF X}
    (hdisj : ¬ Disjoint P.support Q.support) :
    (1 / 2 : ℝ) * jsDiv2 P Q ^ 2 ≤ -Real.log (√(1 - jsDiv2 P Q ^ 2)) :=
  half_sq_le_neg_log_sqrt_one_sub_sq (jsDiv2_lt_one_of_not_disjoint hdisj) (jsDiv2_nonneg P Q)

omit [Fintype X] in
/-- **Equation `(35)` (`main.tex:303-305`) leading-order tightness**: when $P$ and $Q$ have
overlapping support, $-\log\bigl(\sqrt{1 - d^2}\bigr) = \frac{1}{2} d^2 + O(d^4)$ is sandwiched
explicitly as $\frac{1}{2} d^2 \le -\log\bigl(\sqrt{1 - d^2}\bigr) \le
\frac{1}{2} d^2 + \frac{d^4}{2(1 - d^2)}$ for $d = D_{\mathrm{JS}}(P, Q)$. -/
theorem neg_log_sqrt_one_sub_sq_jsDiv2_bounds {P Q : PMF X}
    (hdisj : ¬ Disjoint P.support Q.support) :
    (1 / 2 : ℝ) * jsDiv2 P Q ^ 2 ≤ -Real.log (√(1 - jsDiv2 P Q ^ 2)) ∧
      -Real.log (√(1 - jsDiv2 P Q ^ 2)) ≤
        (1 / 2 : ℝ) * jsDiv2 P Q ^ 2 + jsDiv2 P Q ^ 4 / (2 * (1 - jsDiv2 P Q ^ 2)) :=
  ⟨half_sq_jsDiv2_le_neg_log_sqrt hdisj,
    neg_log_sqrt_one_sub_sq_le_half_sq_add (jsDiv2_nonneg P Q)
      (jsDiv2_lt_one_of_not_disjoint hdisj)⟩

private lemma iidBernoulliMajorityError_zero_le {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hN : 2 * Real.log (1 / ε) ≤ (N : ℝ)) :
    iidBernoulliMajorityError ⟨0, le_rfl, zero_le_one⟩ N ≤ ε := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · exact (iidBernoulliMajorityError_le_one ⟨0, le_rfl, zero_le_one⟩ N).trans hε1
  · have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < N := by linarith
      exact_mod_cast this
    have hle := iidBernoulliMajorityError_le (p := ⟨0, le_rfl, zero_le_one⟩) (by norm_num) N
    have hzero : (2 * √(((⟨0, le_rfl, zero_le_one⟩ : unitInterval) : ℝ) *
        (1 - ((⟨0, le_rfl, zero_le_one⟩ : unitInterval) : ℝ)))) ^ N = 0 := by
      simp [zero_pow hN_pos.ne']
    exact hle.trans (hzero.le.trans hε.le)

/-- **Majority-vote sample complexity in the i.i.d. $\mathrm{Bernoulli}(p_e)$ error model**
(`thm:sample_complexity_multi` proof calculation, `eq:thm_N_bound_multi`, `eq:final_N_bound`):
for distinct distributions $P \ne Q$ on a finite alphabet $X$, any Bayes-optimal single-sample
classifier $c : X \to \mathrm{Bool}$, and any $\epsilon > 0$, whenever
$N \ge \frac{2\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)^2}$, the i.i.d. $\mathrm{Bernoulli}(p_e(c))$
majority error rate is at most $\epsilon$. -/
theorem iidBernoulliMajorityError_le_of_sample_complexity {P Q : PMF X} {c : X → Bool} {ε : ℝ}
    (hne : P ≠ Q) (hc : IsBayesOptimalSingleClassifier P Q c) (hε : 0 < ε)
    {N : ℕ} (hN : 2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2 ≤ (N : ℝ)) :
    iidBernoulliMajorityError ⟨singleBayesError P Q c, singleBayesError_mem_Icc P Q c⟩ N ≤ ε := by
  have hd0 : 0 < jsDiv2 P Q := (jsDiv2_pos_iff P Q).mpr hne
  rcases (jsDiv2_le_one P Q).lt_or_eq with hd1 | hd1
  · exact (iidBernoulliMajorityError_le_one_sub_sq_rpow hc N).trans
      (one_sub_sq_rpow_half_le_of_sample_complexity hd0 hd1 hε hN)
  · have hpe0 : singleBayesError P Q c = 0 := by
      have hlin := singleBayesError_le_half_one_sub_jsDiv2 hc
      rw [hd1] at hlin
      linarith [singleBayesError_nonneg P Q c]
    have hN1 : 2 * Real.log (1 / ε) ≤ (N : ℝ) := by simpa [hd1] using hN
    have hsub : (⟨singleBayesError P Q c, singleBayesError_mem_Icc P Q c⟩ : unitInterval) =
        ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hpe0
    rw [hsub]
    exact iidBernoulliMajorityError_zero_le hε hN1

/-- **Fixed-source majority-vote sample complexity under bounded conditional error rates**: for
distinct distributions $P \ne Q$ on a finite alphabet $X$, odd sample size $N$, single-sample
classifier $c : X \to \mathrm{Bool}$ whose conditional error rates satisfy
$\alpha(c), \beta(c) \le \frac{1}{2}(1 - D_{\mathrm{JS}}(P, Q))$, and target error rate
$\epsilon > 0$, whenever $N \ge \frac{2\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)^2}$, the
fixed-source Bayes error rate of `majorityVoteClassifier c` is at most $\epsilon$. -/
theorem bayesError_majorityVoteClassifier_le_of_sample_complexity {P Q : PMF X} {c : X → Bool}
    {ε : ℝ} (hne : P ≠ Q) {N : ℕ} (hodd : Odd N)
    (hα : singleTypeIError P c ≤ (1 / 2 : ℝ) * (1 - jsDiv2 P Q))
    (hβ : singleTypeIIError Q c ≤ (1 / 2 : ℝ) * (1 - jsDiv2 P Q))
    (hε : 0 < ε) (hN : 2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2 ≤ (N : ℝ)) :
    bayesError P Q (majorityVoteClassifier (N := N) c) ≤ ε := by
  have hd0 : 0 < jsDiv2 P Q := (jsDiv2_pos_iff P Q).mpr hne
  have hα0 : 0 ≤ singleTypeIError P c := singleTypeIError_nonneg P c
  have hβ0 : 0 ≤ singleTypeIIError Q c := singleTypeIIError_nonneg Q c
  rcases (jsDiv2_le_one P Q).lt_or_eq with hd1 | hd1
  · have hα_half : singleTypeIError P c ≤ 1 / 2 := by linarith
    have hβ_half : singleTypeIIError Q c ≤ 1 / 2 := by linarith
    have hI : typeIError P (majorityVoteClassifier (N := N) c) ≤ ε :=
      (typeIError_majorityVoteClassifier_le P c hα_half).trans
        ((two_mul_sqrt_mul_one_sub_pow_le hα0 hd0.le hd1.le hα N).trans
          (one_sub_sq_rpow_half_le_of_sample_complexity hd0 hd1 hε hN))
    have hII : typeIIError Q (majorityVoteClassifier (N := N) c) ≤ ε :=
      (typeIIError_majorityVoteClassifier_le Q hodd c hβ_half).trans
        ((two_mul_sqrt_mul_one_sub_pow_le hβ0 hd0.le hd1.le hβ N).trans
          (one_sub_sq_rpow_half_le_of_sample_complexity hd0 hd1 hε hN))
    rw [bayesError_def]
    linarith
  · rw [hd1] at hα hβ hN
    have hα_zero : singleTypeIError P c = 0 := by linarith
    have hβ_zero : singleTypeIIError Q c = 0 := by linarith
    have hN1 : 2 * Real.log (1 / ε) ≤ (N : ℝ) := by simpa using hN
    have hI : typeIError P (majorityVoteClassifier (N := N) c) ≤ ε := by
      rw [typeIError_majorityVoteClassifier_eq P c,
        show (⟨singleTypeIError P c, singleTypeIError_mem_Icc P c⟩ : unitInterval) =
          ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hα_zero]
      exact iidBernoulliMajorityError_zero_le hε hN1
    have hII : typeIIError Q (majorityVoteClassifier (N := N) c) ≤ ε := by
      rw [typeIIError_majorityVoteClassifier_eq Q hodd c,
        show (⟨singleTypeIIError Q c, singleTypeIIError_mem_Icc Q c⟩ : unitInterval) =
          ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hβ_zero]
      exact iidBernoulliMajorityError_zero_le hε hN1
    rw [bayesError_def]
    linarith

/-- **Fixed-source majority-vote sample complexity under symmetric single-sample error rates**:
when a Bayes-optimal single-sample classifier $c : X \to \mathrm{Bool}$ has equal Type-I and
Type-II error rates $\alpha(c) = \beta(c)$, any odd sample size
$N \ge \frac{2\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)^2}$ guarantees
$p_e^{(N)}(\mathcal{C}_{\mathrm{multi}}) \le \epsilon$. -/
theorem bayesError_majorityVoteClassifier_le_of_symmetric_errors {P Q : PMF X} {c : X → Bool}
    {ε : ℝ} (hne : P ≠ Q) {N : ℕ} (hodd : Odd N) (hc : IsBayesOptimalSingleClassifier P Q c)
    (hsym : singleTypeIError P c = singleTypeIIError Q c)
    (hε : 0 < ε) (hN : 2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2 ≤ (N : ℝ)) :
    bayesError P Q (majorityVoteClassifier (N := N) c) ≤ ε := by
  have hlin := singleBayesError_le_half_one_sub_jsDiv2 hc
  have hα_eq : singleTypeIError P c = singleBayesError P Q c := by
    rw [singleBayesError_def, ← hsym]; ring
  have hβ_eq : singleTypeIIError Q c = singleBayesError P Q c := by
    rw [← hsym, hα_eq]
  exact bayesError_majorityVoteClassifier_le_of_sample_complexity hne hodd
    (hα_eq ▸ hlin) (hβ_eq ▸ hlin) hε hN

end MajorityVoteSampleComplexity

/-! ### Formal Case-2 refutation of unconstrained Theorem 2 and non-vacuity witness -/

section CounterexampleAndWitness

private lemma iidBernoulliMajorityError_half_of_odd {N : ℕ} (hodd : Odd N) :
    iidBernoulliMajorityError ⟨1 / 2, by norm_num, by norm_num⟩ N = 1 / 2 := by
  rw [iidBernoulliMajorityError_eq_sum_prod]
  set S : Finset (Fin N → Bool) :=
    Finset.univ.filter
      (fun e : Fin N → Bool ↦ N ≤ 2 * (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card)
  have hprod (e : Fin N → Bool) :
      (∏ i : Fin N, if e i = true then (1 / 2 : ℝ) else 1 - 1 / 2) = (1 / 2 : ℝ) ^ N := by
    have hconst : (fun i : Fin N ↦ if e i = true then (1 / 2 : ℝ) else 1 - 1 / 2) =
        fun _ : Fin N ↦ (1 / 2 : ℝ) := by
      ext i; split_ifs <;> ring
    rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcompl_card : S.card = Sᶜ.card := by
    refine Finset.card_bij (fun e _ ↦ fun i ↦ !e i) ?_ ?_ ?_
    · intro e he
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at he ⊢
      have hpart : (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card +
          (Finset.univ.filter (fun i : Fin N ↦ (!e i) = true)).card = N := by
        have heq : Finset.univ.filter (fun i : Fin N ↦ (!e i) = true) =
            Finset.univ.filter (fun i : Fin N ↦ ¬ (e i = true)) := by
          ext i; simp
        rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      obtain ⟨k, rfl⟩ := hodd
      omega
    · intro e₁ _ e₂ _ h
      ext i
      exact Bool.not_inj (congrFun h i)
    · intro e he
      refine ⟨fun i ↦ !e i, ?_, by ext i; simp⟩
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at he ⊢
      have hpart : (Finset.univ.filter (fun i : Fin N ↦ e i = true)).card +
          (Finset.univ.filter (fun i : Fin N ↦ (!e i) = true)).card = N := by
        have heq : Finset.univ.filter (fun i : Fin N ↦ (!e i) = true) =
            Finset.univ.filter (fun i : Fin N ↦ ¬ (e i = true)) := by
          ext i; simp
        rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      obtain ⟨k, rfl⟩ := hodd
      omega
  have htot : S.card + Sᶜ.card = 2 ^ N := by
    rw [Finset.card_add_card_compl, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
      Finset.card_univ, Fintype.card_fin]
  have h2card : (2 : ℝ) * (S.card : ℝ) = (2 : ℝ) ^ N := by
    have hnat : 2 * S.card = 2 ^ N := by omega
    exact_mod_cast hnat
  calc (S.card : ℝ) * (1 / 2 : ℝ) ^ N
      = (1 / 2 : ℝ) * ((2 : ℝ) * (S.card : ℝ) * (1 / 2 : ℝ) ^ N) := by ring
    _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N) := by rw [h2card]
    _ = (1 / 2 : ℝ) * ((2 * (1 / 2 : ℝ)) ^ N) := by rw [← mul_pow]
    _ = 1 / 2 := by norm_num

private lemma binaryPrior_pmf_support_eq_univ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((isProbDist_binaryPrior hp0.le hp1.le).toPMF).support = Set.univ := by
  ext i
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff, ne_eq]
  intro hi
  have hpos : 0 < ((isProbDist_binaryPrior hp0.le hp1.le).toPMF i).toReal := by
    rw [IsProbDist.toReal_toPMF_apply]
    match i with
    | ⟨0, _⟩ => simpa using hp0
    | ⟨1, _⟩ => simpa using sub_pos.mpr hp1
  rw [hi, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Counterexample to Theorem 2 (`thm:sample_complexity_multi`) in the fixed-source asymmetric
regime**: for $P = (\frac{1}{2}, \frac{1}{2})$ and $Q = (\frac{1}{4}, \frac{3}{4})$ on
$\mathrm{Fin}\,2$ (built canonically via `ProbabilityTheory.IsProbDist.toPMF` and `binaryPrior`),
both distributions have full support with $P \ne Q$, the single-sample LLR classifier $c$ is the
unique Bayes-optimal single-sample classifier, yet $p_e^{(M)}(\mathcal{C}_{\mathrm{multi}}) \ge
\frac{1}{4}$ for **every** odd $M \in \mathbb{N}$. In particular, for $\epsilon = \frac{1}{8}$ and
an odd sample size $N \ge \frac{2\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)^2}$,
$p_e^{(N)}(\mathcal{C}_{\mathrm{multi}}) > \epsilon$. -/
theorem exists_counterexample_majorityVote_asymmetric :
    ∃ (P Q : PMF (Fin 2)) (c : Fin 2 → Bool) (ε : ℝ) (N : ℕ),
      P.support = Set.univ ∧ Q.support = Set.univ ∧ P ≠ Q ∧
        IsBayesOptimalSingleClassifier P Q c ∧
        (∀ c' : Fin 2 → Bool, IsBayesOptimalSingleClassifier P Q c' → c' = c) ∧
        0 < ε ∧ Odd N ∧
        2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2 ≤ (N : ℝ) ∧
        ε < bayesError P Q (majorityVoteClassifier (N := N) c) ∧
        (∀ M : ℕ, Odd M → (1 / 4 : ℝ) ≤ bayesError P Q (majorityVoteClassifier (N := M) c)) := by
  let hpP := isProbDist_binaryPrior (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  let hpQ := isProbDist_binaryPrior (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  let P : PMF (Fin 2) := hpP.toPMF
  let Q : PMF (Fin 2) := hpQ.toPMF
  let c : Fin 2 → Bool := singleLlrClassifier P Q
  have hP0 : (P 0).toReal = 1 / 2 := by
    change (hpP.toPMF 0).toReal = 1 / 2
    rw [IsProbDist.toReal_toPMF_apply, binaryPrior_zero]
  have hP1 : (P 1).toReal = 1 / 2 := by
    change (hpP.toPMF 1).toReal = 1 / 2
    rw [IsProbDist.toReal_toPMF_apply, binaryPrior_one]; norm_num
  have hQ0 : (Q 0).toReal = 1 / 4 := by
    change (hpQ.toPMF 0).toReal = 1 / 4
    rw [IsProbDist.toReal_toPMF_apply, binaryPrior_zero]
  have hQ1 : (Q 1).toReal = 3 / 4 := by
    change (hpQ.toPMF 1).toReal = 3 / 4
    rw [IsProbDist.toReal_toPMF_apply, binaryPrior_one]; norm_num
  have hP : P.support = Set.univ := binaryPrior_pmf_support_eq_univ (by norm_num) (by norm_num)
  have hQ : Q.support = Set.univ := binaryPrior_pmf_support_eq_univ (by norm_num) (by norm_num)
  have hne : P ≠ Q := fun h ↦ by
    have h0 := congrArg (fun μ : PMF (Fin 2) ↦ (μ 0).toReal) h
    rw [hP0, hQ0] at h0
    norm_num at h0
  have hc : IsBayesOptimalSingleClassifier P Q c :=
    isBayesOptimalSingleClassifier_singleLlrClassifier hP hQ
  have hc0 : c 0 = false := by
    dsimp [c]
    rw [singleLlrClassifier_def, decide_eq_false_iff_not, not_lt, hP0, hQ0]
    exact Real.log_nonpos (by norm_num) (by norm_num)
  have hc1 : c 1 = true := by
    dsimp [c]
    rw [singleLlrClassifier_def, decide_eq_true_iff, hP1, hQ1]
    exact Real.log_pos (by norm_num)
  have hval (c' : Fin 2 → Bool) :
      singleBayesError P Q c' =
        (1 / 2 : ℝ) * ((if c' 0 = true then (1 / 2 : ℝ) else 0) +
          (if c' 1 = true then (1 / 2 : ℝ) else 0)) +
        (1 / 2 : ℝ) * ((if c' 0 = false then (1 / 4 : ℝ) else 0) +
          (if c' 1 = false then (3 / 4 : ℝ) else 0)) := by
    rw [singleBayesError_def, singleTypeIError_def, singleTypeIIError_def,
      Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two,
      hP0, hP1, hQ0, hQ1]
  have huniq : ∀ c' : Fin 2 → Bool, IsBayesOptimalSingleClassifier P Q c' → c' = c := by
    intro c' hc'
    have hle := (isBayesOptimalSingleClassifier_iff.mp hc') c
    rw [hval c', hval c, hc0, hc1] at hle
    have hc'0 : c' 0 = false := by
      rcases hb0 : c' 0 <;> rcases hb1 : c' 1
      · rfl
      · rfl
      · rw [hb0, hb1] at hle; norm_num at hle
      · rw [hb0, hb1] at hle; norm_num at hle
    have hc'1 : c' 1 = true := by
      rcases hb0 : c' 0 <;> rcases hb1 : c' 1
      · rw [hb0, hb1] at hle; norm_num at hle
      · rfl
      · rw [hb0, hb1] at hle; norm_num at hle
      · rfl
    ext i
    match i with
    | ⟨0, _⟩ => exact hc'0.trans hc0.symm
    | ⟨1, _⟩ => exact hc'1.trans hc1.symm
  have hα : singleTypeIError P c = 1 / 2 := by
    rw [singleTypeIError_def, Finset.sum_filter, Fin.sum_univ_two, hc0, hc1, hP1]
    norm_num
  have hlower : ∀ M : ℕ, Odd M → (1 / 4 : ℝ) ≤ bayesError P Q (majorityVoteClassifier (N := M) c) :=
    fun M hM ↦ by
      have htypeI : typeIError P (majorityVoteClassifier (N := M) c) = 1 / 2 := by
        rw [typeIError_majorityVoteClassifier_eq P c,
          show (⟨singleTypeIError P c, singleTypeIError_mem_Icc P c⟩ : unitInterval) =
            ⟨1 / 2, by norm_num, by norm_num⟩ from Subtype.ext hα]
        exact iidBernoulliMajorityError_half_of_odd hM
      rw [bayesError_def, htypeI]
      linarith [typeIIError_nonneg Q (majorityVoteClassifier (N := M) c)]
  let ε : ℝ := 1 / 8
  let k : ℕ := Nat.ceil (2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2)
  let N : ℕ := 2 * k + 1
  have hodd : Odd N := ⟨k, rfl⟩
  have hN : 2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2 ≤ (N : ℝ) := by
    calc 2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2
        ≤ (k : ℝ) := Nat.le_ceil _
      _ ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = (N : ℝ) := by dsimp [N]; push_cast; ring
  have herr : ε < bayesError P Q (majorityVoteClassifier (N := N) c) := by
    have hq := hlower N hodd
    dsimp [ε]
    linarith
  exact ⟨P, Q, c, ε, N, hP, hQ, hne, hc, huniq, by norm_num, hodd, hN, herr, hlower⟩

/-- **Formal Case-2 refutation of Theorem 2 (`\label{thm:sample_complexity_multi}`,
`main.tex:244`)**: in the fixed-source hypothesis testing setup (`main.tex:59-77`), the universal
sample-complexity claim of Theorem 2 fails for asymmetric full-support distributions even when
built from the unique Bayes-optimal single-sample classifier; proved strictly under standard Lean
axioms. -/
theorem not_sample_complexity_multi :
    ¬ (∀ {X : Type} [Fintype X] (P Q : PMF X) (c : X → Bool) (ε : ℝ) (N : ℕ),
        P.support = Set.univ → Q.support = Set.univ → P ≠ Q →
        IsBayesOptimalSingleClassifier P Q c → 0 < ε → Odd N →
        2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2 ≤ (N : ℝ) →
        bayesError P Q (majorityVoteClassifier (N := N) c) ≤ ε) := by
  intro hthm
  obtain ⟨P, Q, c, ε, N, hP, hQ, hne, hc, _, hε, hodd, hN, herr, _⟩ :=
    exists_counterexample_majorityVote_asymmetric
  exact not_le_of_gt herr (hthm P Q c ε N hP hQ hne hc hε hodd hN)

/-- **Standing-hypothesis non-vacuity witness on $\mathrm{Fin}\,2$**: the symmetric full-support
pair $P = (\frac{1}{3}, \frac{2}{3})$ and $Q = (\frac{2}{3}, \frac{1}{3})$ on $\mathrm{Fin}\,2$ with
$c = \mathrm{singleLlrClassifier}\,P\,Q$, $\epsilon = \frac{1}{8}$, and an odd sample size
$N \ge \frac{2\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)^2}$ satisfies all standing and local
hypotheses of Theorems 1 and 2 simultaneously, with
$\alpha(c) = \beta(c) = \frac{1}{3} \le \frac{1}{2}(1 - D_{\mathrm{JS}}(P, Q))$ and
$p_e^{(N)}(\mathcal{C}_{\mathrm{multi}}) \le \epsilon$. -/
theorem exists_intended_domain_joint_witness_fin2 :
    ∃ (P Q : PMF (Fin 2)) (c : Fin 2 → Bool) (ε : ℝ) (N : ℕ),
      P.support = Set.univ ∧ Q.support = Set.univ ∧ P ≠ Q ∧ 0 < jsDiv2 P Q ∧
        IsBayesOptimalSingleClassifier P Q c ∧
        singleTypeIError P c = 1 / 3 ∧ singleTypeIIError Q c = 1 / 3 ∧
        singleTypeIError P c ≤ (1 / 2 : ℝ) * (1 - jsDiv2 P Q) ∧
        singleTypeIIError Q c ≤ (1 / 2 : ℝ) * (1 - jsDiv2 P Q) ∧
        0 < ε ∧ Odd N ∧ 2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2 ≤ (N : ℝ) ∧
        bayesError P Q (majorityVoteClassifier (N := N) c) ≤ ε := by
  let hpP := isProbDist_binaryPrior (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
  let hpQ := isProbDist_binaryPrior (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)
  let P : PMF (Fin 2) := hpP.toPMF
  let Q : PMF (Fin 2) := hpQ.toPMF
  let c : Fin 2 → Bool := singleLlrClassifier P Q
  have hP0 : (P 0).toReal = 1 / 3 := by
    change (hpP.toPMF 0).toReal = 1 / 3
    rw [IsProbDist.toReal_toPMF_apply, binaryPrior_zero]
  have hP1 : (P 1).toReal = 2 / 3 := by
    change (hpP.toPMF 1).toReal = 2 / 3
    rw [IsProbDist.toReal_toPMF_apply, binaryPrior_one]; norm_num
  have hQ0 : (Q 0).toReal = 2 / 3 := by
    change (hpQ.toPMF 0).toReal = 2 / 3
    rw [IsProbDist.toReal_toPMF_apply, binaryPrior_zero]
  have hQ1 : (Q 1).toReal = 1 / 3 := by
    change (hpQ.toPMF 1).toReal = 1 / 3
    rw [IsProbDist.toReal_toPMF_apply, binaryPrior_one]; norm_num
  have hP : P.support = Set.univ := binaryPrior_pmf_support_eq_univ (by norm_num) (by norm_num)
  have hQ : Q.support = Set.univ := binaryPrior_pmf_support_eq_univ (by norm_num) (by norm_num)
  have hne : P ≠ Q := fun h ↦ by
    have h0 := congrArg (fun μ : PMF (Fin 2) ↦ (μ 0).toReal) h
    rw [hP0, hQ0] at h0
    norm_num at h0
  have hjs : 0 < jsDiv2 P Q := (jsDiv2_pos_iff P Q).mpr hne
  have hc : IsBayesOptimalSingleClassifier P Q c :=
    isBayesOptimalSingleClassifier_singleLlrClassifier hP hQ
  have hc0 : c 0 = true := by
    dsimp [c]
    rw [singleLlrClassifier_def, decide_eq_true_iff, hP0, hQ0]
    exact Real.log_pos (by norm_num)
  have hc1 : c 1 = false := by
    dsimp [c]
    rw [singleLlrClassifier_def, decide_eq_false_iff_not, not_lt, hP1, hQ1]
    exact Real.log_nonpos (by norm_num) (by norm_num)
  have hα : singleTypeIError P c = 1 / 3 := by
    rw [singleTypeIError_def, Finset.sum_filter, Fin.sum_univ_two, hc0, hc1, hP0]
    norm_num
  have hβ : singleTypeIIError Q c = 1 / 3 := by
    rw [singleTypeIIError_def, Finset.sum_filter, Fin.sum_univ_two, hc0, hc1, hQ1]
    norm_num
  have hlin := singleBayesError_le_half_one_sub_jsDiv2 hc
  have hpe : singleBayesError P Q c = 1 / 3 := by
    rw [singleBayesError_def, hα, hβ]; ring
  have hα_le : singleTypeIError P c ≤ (1 / 2 : ℝ) * (1 - jsDiv2 P Q) := by linarith
  have hβ_le : singleTypeIIError Q c ≤ (1 / 2 : ℝ) * (1 - jsDiv2 P Q) := by linarith
  let ε : ℝ := 1 / 8
  let k : ℕ := Nat.ceil (2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2)
  let N : ℕ := 2 * k + 1
  have hodd : Odd N := ⟨k, rfl⟩
  have hN : 2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2 ≤ (N : ℝ) := by
    calc 2 * Real.log (1 / ε) / jsDiv2 P Q ^ 2
        ≤ (k : ℝ) := Nat.le_ceil _
      _ ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      _ = (N : ℝ) := by dsimp [N]; push_cast; ring
  have hbound : bayesError P Q (majorityVoteClassifier (N := N) c) ≤ ε :=
    bayesError_majorityVoteClassifier_le_of_symmetric_errors hne hodd hc (hα.trans hβ.symm)
      (by norm_num) hN
  exact ⟨P, Q, c, ε, N, hP, hQ, hne, hjs, hc, hα, hβ, hα_le, hβ_le, by norm_num, hodd, hN, hbound⟩

end CounterexampleAndWitness

end Papers.arxiv_2607_06270
