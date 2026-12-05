module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Concentration and
   Mean-Square Bounds for Contractive Stochastic Approximation: A Unified Elementary Approach",
   arXiv:2607.17595 (v1), https://arxiv.org/abs/2607.17595v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2607_17595.Concentration
public import Papers.arxiv_2607_17595.MeanSquare

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Intended-Domain Non-Vacuity Witnesses and Quantifier-Order Counterexamples

Concrete finite-dimensional $\ell_\infty$ stochastic approximation instances verifying that the
hypotheses of `thm_mse` and `thm_conc` are jointly inhabited on a non-degenerate probability space
with a non-zero contractive operator and non-zero martingale-difference noise, together with
compiling Lean counterexamples on genuine carriers for the quantifier-order and strict-positivity
items documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2607_17595.Vec2Inf`: two-dimensional real space equipped with the $\ell_\infty$
  norm (`PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`).
* `Papers.arxiv_2607_17595.witnessOp`, `Papers.arxiv_2607_17595.contractingWith_witnessOp`,
  `Papers.arxiv_2607_17595.fixedPoint_witnessOp`: a non-zero $(1/2)$-contractive affine operator
  on `Vec2Inf` with unique fixed point $x^* = (2, -2) \ne 0$.
* `Papers.arxiv_2607_17595.witnessMeasure`, `Papers.arxiv_2607_17595.witnessFiltration`,
  `Papers.arxiv_2607_17595.witnessNoise`: a fair-coin probability space and non-zero
  Rademacher-type martingale-difference noise sequence in `Vec2Inf`.
* `Papers.arxiv_2607_17595.intended_domain_nonvacuity`: joint satisfaction of all hypotheses of
  `thm_mse` and `thm_conc` on `Vec2Inf` with $x_0 = 0 \ne x^*$ and non-zero noise.
* `Papers.arxiv_2607_17595.erratum_thm_mse_quantifier_order`: counterexample on `Vec2Inf` showing
  that Theorem 1 (`thm-MSE`, Section 2.1, `main_arXiv.tex:259–262`) fails when $\mathfrak{c}_2$ is
  quantified before $h$ and $x_0 \ne x^*$.
* `Papers.arxiv_2607_17595.erratum_thm_conc_quantifier_order`: counterexample on `Vec2Inf`
  showing that Theorem 2 (`thm-conc`, Section 2.2, `main_arXiv.tex:283–286`) fails when
  $\mathfrak{c}_4$ is quantified before $h$ and $x_0 \ne x^*$.
* `Papers.arxiv_2607_17595.erratum_thm_conc_additive_c6_zero`: counterexample on `Vec2Inf`
  showing that the formula $\mathfrak{c}_6 = 2h\|x_0 - x^*\|_c^2$ in Theorem 11
  (`thm:conc-additive`, Appendix C.2, `main_arXiv.tex:664–667, 690`) vanishes when $x_0 = x^*$.
-/

public section

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2607_17595

/-! ### Two-dimensional $\ell_\infty$ contractive operator and fair-coin noise -/

/-- Two-dimensional real vector space equipped with the $\ell_\infty$ norm. -/
abbrev Vec2Inf : Type := PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)

/-- Bias vector $b = (1, -1) \in (\mathbb{R}^2, \|\cdot\|_\infty)$. -/
noncomputable def witnessBias : Vec2Inf :=
  WithLp.toLp ⊤ (![1, -1])

/-- Target fixed point $x^* = (2, -2) \in (\mathbb{R}^2, \|\cdot\|_\infty)$. -/
noncomputable def witnessTarget : Vec2Inf :=
  WithLp.toLp ⊤ (![2, -2])

/-- Contractive operator $f(x) = \frac{1}{2} x + (1, -1)$ on $(\mathbb{R}^2, \|\cdot\|_\infty)$. -/
noncomputable def witnessOp (x : Vec2Inf) : Vec2Inf :=
  (1 / 2 : ℝ) • x + witnessBias

/-- Definitional expansion of `witnessOp`. -/
theorem witnessOp_def (x : Vec2Inf) :
    witnessOp x = (1 / 2 : ℝ) • x + witnessBias := by rfl

/-- Evaluation formula for `witnessOp`. -/
@[simp, grind =] theorem witnessOp_apply (x : Vec2Inf) :
    witnessOp x = (1 / 2 : ℝ) • x + witnessBias := by rfl

/-- The operator `witnessOp` is $(1/2)$-contractive with respect to the $\ell_\infty$ norm. -/
theorem contractingWith_witnessOp :
    ContractingWith (1 / 2 : ℝ≥0) witnessOp := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, witnessOp_def, witnessOp_def, add_sub_add_right_eq_sub,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

/-- The unique fixed point of `witnessOp` is $x^* = (2, -2)$. -/
theorem fixedPoint_witnessOp :
    contractingWith_witnessOp.fixedPoint witnessOp = witnessTarget := by
  symm
  refine contractingWith_witnessOp.fixedPoint_unique ?_
  ext i
  fin_cases i <;> simp [witnessBias, witnessTarget] <;> norm_num

/-- The $\ell_\infty$ norm of the fixed point `witnessTarget` is $2$. -/
@[simp] theorem norm_witnessTarget : ‖witnessTarget‖ = 2 := by
  rw [PiLp.norm_eq_ciSup]
  have h0 : ‖witnessTarget.ofLp 0‖ = 2 := by simp [witnessTarget]
  have h1 : ‖witnessTarget.ofLp 1‖ = 2 := by simp [witnessTarget]
  have hfun : (fun i : Fin 2 ↦ ‖witnessTarget.ofLp i‖) = fun _ ↦ (2 : ℝ) := by
    ext i; fin_cases i <;> assumption
  rw [hfun, ciSup_const]

/-- The unique fixed point of `witnessOp` is non-zero. -/
theorem fixedPoint_witnessOp_ne_zero :
    contractingWith_witnessOp.fixedPoint witnessOp ≠ 0 := by
  rw [fixedPoint_witnessOp]
  intro h
  have hnorm : ‖witnessTarget‖ = 0 := by rw [h, norm_zero]
  linarith [norm_witnessTarget]

/-- Fair-coin probability measure $\mu = \frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ on `Bool`. -/
noncomputable def witnessMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Natural two-stage filtration on `Bool`: $\mathcal{F}_0 = \bot$ and
$\mathcal{F}_{n+1} = \top$. -/
def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [Nat.add_right_comm]
  le' n := by
    cases n with
    | zero => exact bot_le
    | succ _ => exact le_top

/-- `witnessMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure where
  measure_univ := by
    simp only [witnessMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    simpa [one_div] using ENNReal.inv_two_add_inv_two

private lemma integral_witnessMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : Bool → F) :
    ∫ b, g b ∂witnessMeasure = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  rw [witnessMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

/-- Non-zero Rademacher-type martingale-difference noise in $(\mathbb{R}^2, \|\cdot\|_\infty)$:
$M_0(\mathrm{false}) = (-1, 1)$, $M_0(\mathrm{true}) = (1, -1)$, and $M_{k+1} = 0$. -/
noncomputable def witnessNoise : ℕ → Bool → Vec2Inf
  | 0, false => WithLp.toLp ⊤ (![-1, 1])
  | 0, true => WithLp.toLp ⊤ (![1, -1])
  | _ + 1, _ => 0

private lemma stronglyMeasurable_witnessNoise (k : ℕ) :
    StronglyMeasurable[⊤] (witnessNoise k) := by
  cases k with
  | zero =>
    have h_eq : witnessNoise 0 =
        fun ω : Bool ↦ if ω then WithLp.toLp ⊤ (![1, -1]) else WithLp.toLp ⊤ (![-1, 1]) := by
      ext (_ | _) <;> rfl
    rw [h_eq]
    exact StronglyMeasurable.ite trivial stronglyMeasurable_const stronglyMeasurable_const
  | succ k =>
    have h_eq : witnessNoise (k + 1) = fun _ : Bool ↦ (0 : Vec2Inf) := by ext _ i; rfl
    rw [h_eq]
    exact stronglyMeasurable_const

/-- Every noise realization `witnessNoise k ω` has $\ell_\infty$ norm at most $1$. -/
theorem norm_witnessNoise_le_one (k : ℕ) (ω : Bool) :
    ‖witnessNoise k ω‖ ≤ 1 := by
  cases k with
  | zero =>
    cases ω <;>
    · rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      fin_cases i <;> simp [witnessNoise]
  | succ k => simp [witnessNoise]

/-- At step $0$, `witnessNoise 0 ω` has $\ell_\infty$ norm equal to $1$ for every $\omega$. -/
theorem norm_witnessNoise_zero (ω : Bool) :
    ‖witnessNoise 0 ω‖ = 1 := by
  cases ω with
  | false =>
    rw [PiLp.norm_eq_ciSup]
    have hfun : (fun i : Fin 2 ↦ ‖(witnessNoise 0 false).ofLp i‖) = fun _ ↦ (1 : ℝ) := by
      ext i; fin_cases i <;> simp [witnessNoise]
    rw [hfun, ciSup_const]
  | true =>
    rw [PiLp.norm_eq_ciSup]
    have hfun : (fun i : Fin 2 ↦ ‖(witnessNoise 0 true).ofLp i‖) = fun _ ↦ (1 : ℝ) := by
      ext i; fin_cases i <;> simp [witnessNoise]
    rw [hfun, ciSup_const]

/-- `witnessNoise` is a martingale-difference sequence with respect to `witnessFiltration` and
`witnessMeasure`. -/
theorem isMartingaleDifference_witnessNoise :
    IsMartingaleDifference witnessNoise witnessFiltration witnessMeasure := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  rw [isMartingaleDifference_iff]
  refine ⟨fun n ↦ stronglyMeasurable_witnessNoise n, fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
  cases n with
  | zero =>
    change witnessMeasure[witnessNoise 0 | ⊥] =ᵐ[witnessMeasure] 0
    rw [condExp_bot]
    refine ae_of_all _ fun _ ↦ ?_
    rw [integral_witnessMeasure]
    ext i
    fin_cases i <;> simp [witnessNoise]
  | succ k =>
    have hzero : witnessNoise (k + 1) = 0 := by ext ω i; rfl
    rw [hzero, condExp_zero]

/-- Each noise vector `witnessNoise k` belongs to $L^2(\mu)$. -/
theorem memLp_two_witnessNoise (k : ℕ) :
    MemLp (witnessNoise k) 2 witnessMeasure := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  exact MemLp.of_bound (stronglyMeasurable_witnessNoise k).aestronglyMeasurable
    1 (ae_of_all _ (norm_witnessNoise_le_one k))

/-- Pointwise multiplicative noise bound
$\|M_k(\omega)\|_\infty^2 \le 1^2 (1 + \|x_k(\omega)\|_\infty^2)$ holding everywhere on `Bool`. -/
theorem witnessNoise_norm_sq_le (β h : ℝ) (k : ℕ) (ω : Bool) :
    ‖witnessNoise k ω‖ ^ 2 ≤
      (1 : ℝ) ^ 2 * (1 + ‖saIter witnessOp β h (fun i ↦ witnessNoise i ω) 0 k‖ ^ 2) := by
  have h1 : ‖witnessNoise k ω‖ ^ 2 ≤ 1 := by
    nlinarith [norm_witnessNoise_le_one k ω, norm_nonneg (witnessNoise k ω)]
  have h2 : 0 ≤ ‖saIter witnessOp β h (fun i ↦ witnessNoise i ω) 0 k‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Conditional second-moment bound $\mathbb{E}[\|M_k\|_\infty^2 \mid \mathcal{F}_k] \le
1^2 (1 + \|x_k\|_\infty^2)$ almost everywhere on `Bool`. -/
theorem witnessNoise_condExp_norm_sq_le (β h : ℝ) (k : ℕ) :
    witnessMeasure[fun ω ↦ ‖witnessNoise k ω‖ ^ 2 | witnessFiltration k] ≤ᵐ[witnessMeasure]
      fun ω ↦ (1 : ℝ) ^ 2 * (1 + ‖saIter witnessOp β h (fun i ↦ witnessNoise i ω) 0 k‖ ^ 2) := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hle_const :
      witnessMeasure[fun ω ↦ ‖witnessNoise k ω‖ ^ 2 | witnessFiltration k] ≤ᵐ[witnessMeasure]
        fun _ ↦ (1 : ℝ) := by
    have hconst : witnessMeasure[fun _ : Bool ↦ (1 : ℝ) | witnessFiltration k] = fun _ ↦ (1 : ℝ) :=
      condExp_const (witnessFiltration.le k) (1 : ℝ)
    rw [← hconst]
    refine condExp_mono Integrable.of_finite Integrable.of_finite (ae_of_all _ fun ω ↦ ?_)
    nlinarith [norm_witnessNoise_le_one k ω, norm_nonneg (witnessNoise k ω)]
  filter_upwards [hle_const] with ω hω
  have h2 : 0 ≤ ‖saIter witnessOp β h (fun i ↦ witnessNoise i ω) 0 k‖ ^ 2 := sq_nonneg _
  nlinarith

/-! ### Joint intended-domain non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness on $(\mathbb{R}^2, \|\cdot\|_\infty)$:
all hypotheses of both `thm_mse` and `thm_conc` are jointly satisfied by the non-zero
$(1/2)$-contractive operator `witnessOp` (with fixed point $x^* = (2, -2) \ne 0$, initial iterate
$x_0 = 0 \ne x^*$), the fair-coin probability measure `witnessMeasure`, and the non-zero
martingale-difference noise `witnessNoise`. -/
theorem intended_domain_nonvacuity :
    ∃ (f : Vec2Inf → Vec2Inf) (lam : ℝ≥0) (hlam : ContractingWith lam f)
      (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → Vec2Inf) (β σ : ℝ) (x₀ : Vec2Inf) (δ : ℝ),
      IsProbabilityMeasure μ ∧
      IsMartingaleDifference M ℱ μ ∧
      (∀ k, MemLp (M k) 2 μ) ∧
      x₀ ≠ hlam.fixedPoint f ∧
      M 0 true ≠ M 0 false ∧
      0 < σ ∧
      2 / (1 - (lam : ℝ)) ≤ β ∧
      4 / (1 - (lam : ℝ)) ≤ β ∧
      0 < δ ∧ δ < 1 ∧
      (∀ h : ℝ, mseC1 Vec2Inf lam β σ ≤ h →
        ∀ k, μ[fun ω ↦ ‖M k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
          fun ω ↦ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2)) ∧
      (∀ h : ℝ, concC3 Vec2Inf lam β σ δ ≤ h →
        ∀ k, ∀ᵐ ω ∂μ,
          ‖M k ω‖ ^ 2 ≤ σ ^ 2 * (1 + ‖saIter f β h (fun i ↦ M i ω) x₀ k‖ ^ 2)) := by
  refine ⟨witnessOp, 1 / 2, contractingWith_witnessOp, witnessMeasure, witnessFiltration,
    witnessNoise, 8, 1, 0, 1 / 8,
    isProbabilityMeasure_witnessMeasure, isMartingaleDifference_witnessNoise,
    memLp_two_witnessNoise, ?_, ?_, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    fun h _ k ↦ witnessNoise_condExp_norm_sq_le 8 h k,
    fun h _ k ↦ ae_of_all _ (witnessNoise_norm_sq_le 8 h k)⟩
  · exact Ne.symm fixedPoint_witnessOp_ne_zero
  · intro h_eq
    have h0 : (witnessNoise 0 true).ofLp 0 = (witnessNoise 0 false).ofLp 0 := by rw [h_eq]
    simp [witnessNoise] at h0
    norm_num at h0

/-! ### Compiling Lean counterexamples for source discrepancies -/

/-- Counterexample to the literal quantifier order of the multiplicative-noise MSE bound on
$(\mathbb{R}^2, \|\cdot\|_\infty)$: when $\mathfrak{c}_2$ is quantified before $h$ and
$x_0 \ne x^*$, taking $h > \max(\mathfrak{c}_1, \mathfrak{c}_2 / \|x_0 - x^*\|_\infty^2)$
violates the bound at $k = 0$. -/
theorem erratum_thm_mse_quantifier_order :
    ¬ (∃ c₁ > 0, ∃ c₂ > 0, ∀ h : ℝ, c₁ ≤ h →
      ∀ k : ℕ,
        ∫ ω, ‖saIter witnessOp 4 h (fun i ↦ witnessNoise i ω) 0 k -
          contractingWith_witnessOp.fixedPoint witnessOp‖ ^ 2 ∂witnessMeasure ≤
            c₂ / ((k : ℝ) + h)) := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  rintro ⟨c₁, hc₁, c₂, hc₂, hbound⟩
  let h : ℝ := max c₁ (c₂ / 4 + 1)
  have hh_c1 : c₁ ≤ h := le_max_left _ _
  have hh_gt : c₂ / 4 + 1 ≤ h := le_max_right _ _
  have hh_pos : 0 < h := by linarith
  have hk0 := hbound h hh_c1 0
  simp only [saIter_zero, zero_sub, norm_neg, fixedPoint_witnessOp, norm_witnessTarget,
    Nat.cast_zero, zero_add] at hk0
  rw [integral_const, probReal_univ, one_smul] at hk0
  have hmul := (le_div_iff₀ hh_pos).mp hk0
  nlinarith

/-- Counterexample to the literal quantifier order of the multiplicative-noise maximal
concentration bound on $(\mathbb{R}^2, \|\cdot\|_\infty)$: when $\mathfrak{c}_4$ is quantified
before $h$ and $x_0 \ne x^*$, taking $\delta = 1/8$ and $h$ large enough violates the bound at
$k = 0$ with probability $1 > 1 - \frac{\pi^2}{3}\delta$. -/
theorem erratum_thm_conc_quantifier_order :
    ¬ (∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c₃ > 0, ∃ c₄ > 0, ∀ h : ℝ, c₃ ≤ h →
        1 - Real.pi ^ 2 / 3 * δ ≤ witnessMeasure.real {ω | ∀ k : ℕ,
          ‖saIter witnessOp 8 h (fun i ↦ witnessNoise i ω) 0 k -
            contractingWith_witnessOp.fixedPoint witnessOp‖ ^ 2 ≤
              c₄ * Real.log ((Module.finrank ℝ Vec2Inf : ℝ) * ((k : ℝ) + 1) / δ) /
                ((k : ℝ) + h)}) := by
  have : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  intro hclaim
  obtain ⟨c₃, hc₃, c₄, hc₄, hbound⟩ := hclaim (1 / 8) (by norm_num) (by norm_num)
  have hlog_pos :
      0 < Real.log ((Module.finrank ℝ Vec2Inf : ℝ) * ((0 : ℝ) + 1) / (1 / 8 : ℝ)) := by
    have hfin : Module.finrank ℝ Vec2Inf = 2 := by
      change Module.finrank ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) = 2
      rw [(WithLp.linearEquiv ⊤ ℝ (Fin 2 → ℝ)).finrank_eq]
      simp
    rw [hfin]
    norm_num
    exact Real.log_pos (by norm_num)
  let h : ℝ := max c₃
    (c₄ * Real.log ((Module.finrank ℝ Vec2Inf : ℝ) * ((0 : ℝ) + 1) / (1 / 8 : ℝ)) / 4 + 1)
  have hh_c3 : c₃ ≤ h := le_max_left _ _
  have hh_gt :
      c₄ * Real.log ((Module.finrank ℝ Vec2Inf : ℝ) * ((0 : ℝ) + 1) / (1 / 8 : ℝ)) / 4 + 1 ≤ h :=
    le_max_right _ _
  have hh_pos : 0 < h := by linarith
  have hprob := hbound h hh_c3
  have hempty : {ω : Bool | ∀ k : ℕ,
      ‖saIter witnessOp 8 h (fun i ↦ witnessNoise i ω) 0 k -
        contractingWith_witnessOp.fixedPoint witnessOp‖ ^ 2 ≤
          c₄ * Real.log ((Module.finrank ℝ Vec2Inf : ℝ) * ((k : ℝ) + 1) / (1 / 8 : ℝ)) /
            ((k : ℝ) + h)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨0, ?_⟩
    simp only [saIter_zero, zero_sub, norm_neg, fixedPoint_witnessOp, norm_witnessTarget,
      Nat.cast_zero, zero_add, not_le]
    rw [div_lt_iff₀ hh_pos]
    nlinarith
  rw [hempty, measureReal_empty] at hprob
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith [Real.pi_pos]

/-- Counterexample for the explicit constant $\mathfrak{c}_6 = 2h\|x_0 - x^*\|_c^2$ in the
additive-noise concentration proof: when $x_0 = x^*$, the formula $2h\|x_0 - x^*\|_c^2$
equals $0$, whereas `concC6 h x₀ xStar = 2 * h * ‖x₀ - xStar‖ ^ 2 + 1 = 1 > 0`. -/
theorem erratum_thm_conc_additive_c6_zero :
    let x₀ : Vec2Inf := contractingWith_witnessOp.fixedPoint witnessOp
    let xStar : Vec2Inf := contractingWith_witnessOp.fixedPoint witnessOp
    2 * (8 : ℝ) * ‖x₀ - xStar‖ ^ 2 = 0 ∧ 0 < concC6 (8 : ℝ) x₀ xStar := by
  dsimp only
  rw [sub_self, norm_zero, sq, mul_zero, mul_zero, concC6_def, sub_self, norm_zero]
  norm_num

end Papers.arxiv_2607_17595
