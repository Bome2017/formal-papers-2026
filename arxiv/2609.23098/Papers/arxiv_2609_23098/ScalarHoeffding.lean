module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, "A short operator proof
   of Hoeffding inequalities for Markov chains", arXiv:2609.23098 (v1),
   https://arxiv.org/abs/2609.23098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23098.ScalarFeynmanKac
public import Papers.arxiv_2609_23098.ScalarResolvent
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.Moments.SubGaussian

/-!
# Scalar Markov Chain Hoeffding Inequality

Formalization of the scalar Markov Hoeffding theorem (`\label{thm:scalar-hoeffding}`), monotonicity
in the spectral parameter (`\label{rem:monotone-in-lambda}`), the i.i.d. specialization
(`\lambda = 0`), and nonstationary initial-law extensions (`\label{rem:nonstationary}`) from
Section 2 of Oleksii Kachaiev, *"A short operator proof of Hoeffding inequalities for Markov
chains"* (`arXiv:2609.23098v1`).

## Main declarations

* `scalar_markov_mgf_bound`: exponential moment generating function bound (`\label{eq:mgf-target}`).
* `scalar_markov_hoeffding_upper` and `scalar_markov_hoeffding_upper_two_mul`: upper-tail
  Hoeffding inequality for stationary Markov chains (`\label{thm:scalar-hoeffding}`,
  `\label{eq:intro-fan-bound}`).
* `scalar_markov_hoeffding_lower` and `scalar_markov_hoeffding_two_sided`: lower-tail and
  two-sided Hoeffding inequalities for stationary Markov chains.
* `scalar_markov_hoeffding_upper_of_le`: validity under any spectral upper bound
  `lam' ∈ [‖P - Π‖, 1)` (`\label{rem:monotone-in-lambda}`).
* `iid_kernel_norm_sub_constProj_eq_zero` and `iid_markov_hoeffding_upper`: recovery of the
  classical Hoeffding inequality at `lam = 0` for the i.i.d. kernel `Kernel.const 𝒳 π`.
* `nonstationary_markov_hoeffding_L2` and `nonstationary_markov_hoeffding_Linfty`: upper-tail
  Hoeffding bounds under nonstationary initial distributions `ν ≪ π` with `L^2(π)` or `L^∞(π)`
  Radon–Nikodym derivative (`\label{rem:nonstationary}`).

## Source correspondence

* Section 2, scalar Markov Hoeffding (`\label{thm:scalar-hoeffding}`) and remarks
  (`main.tex`, lines 247–302, `\label{rem:monotone-in-lambda}`,
  `\label{rem:nonstationary}`, `\label{eq:mgf-target}`): `scalar_markov_mgf_bound`,
  `scalar_markov_hoeffding_upper`, `scalar_markov_hoeffding_upper_two_mul`,
  `scalar_markov_hoeffding_lower`, `scalar_markov_hoeffding_two_sided`,
  `scalar_markov_hoeffding_upper_of_le`, `iid_kernel_norm_sub_constProj_eq_zero`,
  `iid_markov_hoeffding_upper`, `nonstationary_markov_hoeffding_L2`,
  `nonstationary_markov_hoeffding_Linfty`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_23098

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProduct

section ScalarHoeffding

variable {𝒳 : Type*} [MeasurableSpace 𝒳]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Exponential moment generating function bound (`\label{eq:mgf-target}`,
`\label{thm:scalar-hoeffding}`):
for a stationary Markov chain `(X_t)` with invariant probability measure `π` and spectral bound
`‖P - Π‖ ≤ lam < 1`,
`𝔼_π[exp(θ (∑_{t=1}^n f_t(X_t) - ∑_{t=1}^n π(f_t)))] ≤
exp(((1 + λ)/(1 - λ)) (θ^2 / 2) ∑ (b_t - a_t)^2 / 4)`. -/
theorem scalar_markov_mgf_bound {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) (θ : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (θ * (∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π)) ∂μ ≤ Real.exp ((1 + lam) / (1 - lam) *
        (θ ^ 2 / 2) * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4) := by
  let f' : ℕ → 𝒳 → ℝ := fun t x ↦ if t = 0 then 0 else f t x
  have hf' : ∀ t, Measurable (f' t) := fun t ↦ by
    cases t with
    | zero => simp [f']
    | succ k => simpa [f'] using hf (k + 1)
  have hf'_mem : ∀ t x, f' (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1)) :=
    fun t x ↦ by simpa [f'] using hf_mem t x
  have hb' : ∀ t, ∃ C : ℝ, ∀ x, |f' t x| ≤ C := fun t ↦ by
    cases t with
    | zero => exact ⟨0, fun x ↦ by simp [f']⟩
    | succ k => exact ⟨max |a (k + 1)| |b (k + 1)|,
        fun x ↦ abs_le_max_abs_abs (hf'_mem k x).1 (hf'_mem k x).2⟩
  set m_sum : ℝ := ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π
  have hfactor : ∫ ω, Real.exp (θ * (∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) - m_sum)) ∂μ =
      Real.exp (-θ * m_sum) *
        ∫ ω, Real.exp (θ * ∑ t ∈ Finset.range n, f' (t + 1) (X (t + 1) ω)) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    simp only [f', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, ← Real.exp_add]
    congr 1
    ring
  have hdom := leon_perron_op_domination hMC hπ hlam0 hlam hp0 f' hf' hb' θ n
  have hstep_prod : ∏ t ∈ Finset.range n, ‖realMulOp π (fun x ↦ Real.exp (θ * f' (t + 1) x / 2))
            (hf := Real.measurable_exp.comp ((measurable_const.mul (hf' (t + 1))).div_const 2))
            (hb := bounded_exp_mul_half (hb' (t + 1)) θ) * leonPerronOp π lam *
          realMulOp π (fun x ↦ Real.exp (θ * f' (t + 1) x / 2))
            (hf := Real.measurable_exp.comp ((measurable_const.mul (hf' (t + 1))).div_const 2))
            (hb := bounded_exp_mul_half (hb' (t + 1)) θ)‖ ≤
      ∏ t ∈ Finset.range n, scalarResolventTarget π (a (t + 1)) (b (t + 1)) (f (t + 1)) lam θ := by
    clear m_sum hfactor hdom
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      refine mul_le_mul ih ?_ (norm_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ (scalarResolventTarget_pos _ _ _ _ _ _).le)
      have hres := rankOne_resolvent_bound π (hab k) (hf' (k + 1)) (hf'_mem k) hlam0 hlam1 θ
      have hf_eq : f' (k + 1) = f (k + 1) := by ext x; simp [f']
      simpa only [hf_eq] using hres
  rw [hfactor]
  calc Real.exp (-θ * m_sum) *
        ∫ ω, Real.exp (θ * ∑ t ∈ Finset.range n, f' (t + 1) (X (t + 1) ω)) ∂μ ≤
      Real.exp (-θ * m_sum) *
        ∏ t ∈ Finset.range n, scalarResolventTarget π (a (t + 1)) (b (t + 1)) (f (t + 1)) lam θ :=
      mul_le_mul_of_nonneg_left (hdom.trans hstep_prod) (Real.exp_nonneg _)
    _ = Real.exp ((1 + lam) / (1 - lam) * (θ ^ 2 / 2) *
          ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4) := by
      simp only [scalarResolventTarget_def, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      dsimp [m_sum]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma centered_sum_hasSubgaussianMGF {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) (n : ℕ) :
    let V : ℝ := ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4
    have hV0 : 0 ≤ (1 + lam) / (1 - lam) * V := mul_nonneg
      (div_nonneg (by linarith) (sub_nonneg.mpr hlam1.le)) (Finset.sum_nonneg fun t _ ↦ by
          positivity)
    HasSubgaussianMGF (fun ω ↦ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π) ⟨(1 + lam) / (1 - lam) * V, hV0⟩ μ := by
  intro V hV0
  have hX_meas : ∀ m, Measurable (X m) := fun m ↦ hMC.adapted.measurable
  set S : Ω → ℝ := fun ω ↦
    ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) - ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π
  have hS_meas : Measurable S :=
    (Finset.measurable_sum _ fun t _ ↦ (hf (t + 1)).comp (hX_meas (t + 1))).sub measurable_const
  set B : ℝ := ∑ t ∈ Finset.range n, (max |a (t + 1)| |b (t + 1)| + |∫ x, f (t + 1) x ∂π|)
  have hB : ∀ ω, |S ω| ≤ B := fun ω ↦ by
    calc |S ω| ≤ |∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)| +
          |∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π| := abs_sub _ _
      _ ≤ ∑ t ∈ Finset.range n, |f (t + 1) (X (t + 1) ω)| +
            ∑ t ∈ Finset.range n, |∫ x, f (t + 1) x ∂π| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ t ∈ Finset.range n, (|f (t + 1) (X (t + 1) ω)| + |∫ x, f (t + 1) x ∂π|) :=
          (Finset.sum_add_distrib).symm
      _ ≤ B := by
          dsimp [B]
          gcongr with t _
          exact abs_le_max_abs_abs (hf_mem t _).1 (hf_mem t _).2
  refine ⟨fun θ ↦ (MemLp.of_bound (Real.measurable_exp.comp
      (measurable_const.mul hS_meas)).aestronglyMeasurable (Real.exp (|θ| * B))
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Function.comp_apply, Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg θ))))).integrable le_rfl, fun θ ↦ ?_⟩
  rw [mgf]
  refine (scalar_markov_mgf_bound hMC hπ hlam0 hlam1 hlam hp0 a b hab f hf hf_mem θ n).trans_eq ?_
  change Real.exp ((1 + lam) / (1 - lam) * (θ ^ 2 / 2) *
      ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4) =
    Real.exp (((1 + lam) / (1 - lam) * V) * θ ^ 2 / 2)
  dsimp [V]
  congr 1
  ring

/-- Scalar Markov Hoeffding inequality (`\label{thm:scalar-hoeffding}`, upper tail): for a
stationary Markov chain `(X_t)` with invariant probability measure `π`, `‖P - Π‖ ≤ lam < 1`,
bounded measurable functions `f_t : 𝒳 → [a_t, b_t]` with `a_t < b_t`, and `ε > 0`,
`ℙ_π(∑_{t=1}^n f_t(X_t) - ∑_{t=1}^n π(f_t) ≥ ε) ≤ exp(-((1-λ)/(1+λ)) ε^2 / (2 ∑ (b_t-a_t)^2/4))`. -/
theorem scalar_markov_hoeffding_upper {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π} ≤ Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) := by
  refine ((centered_sum_hasSubgaussianMGF hMC hπ hlam0 hlam1 hlam hp0 a b hab f hf hf_mem n
    ).measure_ge_le hε.le).trans_eq ?_
  congr 1
  set V : ℝ := ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4
  have hV_pos : 0 < V := Finset.sum_pos (fun t _ ↦ by have := sub_pos.mpr (hab t); positivity)
    (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
  have h1m : 1 - lam ≠ 0 := ne_of_gt (sub_pos.mpr hlam1)
  have h1p : 1 + lam ≠ 0 := by linarith
  have hV0 : V ≠ 0 := ne_of_gt hV_pos
  change -ε ^ 2 / (2 * ((1 + lam) / (1 - lam) * V)) = -(1 - lam) / (1 + lam) * (ε ^ 2 / (2 * V))
  field_simp

/-- Equivalent `2 ε^2 / ∑ (b_t - a_t)^2` form of the scalar Markov Hoeffding bound
(`\label{eq:intro-fan-bound}`). -/
theorem scalar_markov_hoeffding_upper_two_mul {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π} ≤ Real.exp (-(1 - lam) / (1 + lam) *
        (2 * ε ^ 2 / ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2)) := by
  refine (scalar_markov_hoeffding_upper hMC hπ hlam0 hlam1 hlam hp0 a b hab f hf hf_mem hn hε
    ).trans_eq ?_
  congr 1
  set W : ℝ := ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2
  rw [show ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4 = W / 4 from
    (Finset.sum_div _ _ _).symm]
  have hW_pos : 0 < W := Finset.sum_pos (fun t _ ↦ sq_pos_of_pos (sub_pos.mpr (hab t)))
    (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn))
  have hW0 : W ≠ 0 := ne_of_gt hW_pos
  have h1p : 1 + lam ≠ 0 := by linarith
  field_simp
  ring

/-- Lower-tail Hoeffding inequality for stationary Markov chains, obtained by applying
`scalar_markov_hoeffding_upper` to `-f_t` on `[-b_t, -a_t]`. -/
theorem scalar_markov_hoeffding_lower {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π -
      ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)} ≤ Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) := by
  convert scalar_markov_hoeffding_upper hMC hπ hlam0 hlam1 hlam hp0
    (fun t ↦ -b t) (fun t ↦ -a t) (fun t ↦ neg_lt_neg (hab t))
    (fun t x ↦ -f t x) (fun t ↦ (hf t).neg)
    (fun t x ↦ ⟨neg_le_neg (hf_mem t x).2, neg_le_neg (hf_mem t x).1⟩) hn hε using 2
  · ext ω
    simp only [Set.mem_ofPred_eq, integral_neg, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  · congr 3
    exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Two-sided Hoeffding inequality for stationary Markov chains via a union bound on the upper
and lower tails. -/
theorem scalar_markov_hoeffding_two_sided {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam) (hp0 : μ.map (X 0) = π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π|} ≤ 2 * Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) := by
  set S : Ω → ℝ := fun ω ↦
    ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) - ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π
  have hunion : {ω | ε ≤ |S ω|} ⊆ {ω | ε ≤ S ω} ∪ {ω | ε ≤ -S ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    exact (le_abs.mp hω).imp id id
  have hup := scalar_markov_hoeffding_upper hMC hπ hlam0 hlam1 hlam hp0 a b hab f hf hf_mem hn hε
  have hlo : μ.real {ω | ε ≤ -S ω} ≤ Real.exp (-(1 - lam) / (1 + lam) *
      (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) := by
    convert scalar_markov_hoeffding_lower hMC hπ hlam0 hlam1 hlam hp0 a b hab f hf hf_mem hn hε
      using 3
    ext ω
    simp only [S]
    constructor <;> intro h <;> linarith
  calc μ.real {ω | ε ≤ |S ω|} ≤ μ.real {ω | ε ≤ S ω} + μ.real {ω | ε ≤ -S ω} :=
      (measureReal_mono hunion).trans (measureReal_union_le _ _)
    _ ≤ 2 * Real.exp (-(1 - lam) / (1 + lam) *
          (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) := by linarith

/-- Remark (`\label{rem:monotone-in-lambda}`): the scalar Markov Hoeffding bound remains valid
with `lam` replaced by any upper bound `lam' ∈ [‖P - Π‖, 1)`. -/
theorem scalar_markov_hoeffding_upper_of_le {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {lam' : ℝ} (hlam' : lam' ∈ Set.Ico ‖markovOp P π hπ - constProj π‖ 1)
    (hp0 : μ.map (X 0) = π) (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ)
    (hf : ∀ t, Measurable (f t)) (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1)))
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π} ≤ Real.exp (-(1 - lam') / (1 + lam') *
        (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) :=
  scalar_markov_hoeffding_upper hMC hπ ((norm_nonneg _).trans hlam'.1) hlam'.2 hlam'.1 hp0
    a b hab f hf hf_mem hn hε

/-- Remark on independent random variables (`P = Kernel.const 𝒳 π`): the Markov operator
equals `constProj π` and `‖P - Π‖ = 0`. -/
theorem iid_kernel_norm_sub_constProj_eq_zero (π : Measure 𝒳) [IsProbabilityMeasure π]
    (hπ : (Kernel.const 𝒳 π).Invariant π) :
    markovOp (Kernel.const 𝒳 π) π hπ = constProj π ∧
      ‖markovOp (Kernel.const 𝒳 π) π hπ - constProj π‖ = 0 := by
  have hop : markovOp (Kernel.const 𝒳 π) π hπ = constProj π := by
    ext h
    change ((markovOp (Kernel.const 𝒳 π) π hπ h : Lp ℂ 2 π) : 𝒳 → ℂ) =ᵐ[π]
      ((constProj π h : Lp ℂ 2 π) : 𝒳 → ℂ)
    rw [constProj_apply_eq_integral]
    filter_upwards [markovOp_ae_eq (Kernel.const 𝒳 π) π hπ h,
      Lp.coeFn_smul (∫ x, h x ∂π) (constOne π), constOne_ae_eq π] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul, mul_one, Kernel.const_apply]
  exact ⟨hop, by rw [hop, sub_self, norm_zero]⟩

/-- Classical Hoeffding inequality recovered at `lam = 0` for the i.i.d. kernel
`P = Kernel.const 𝒳 π`. -/
theorem iid_markov_hoeffding_upper {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X (Kernel.const 𝒳 π) μ)
    (hπ : (Kernel.const 𝒳 π).Invariant π) (hp0 : μ.map (X 0) = π) (a b : ℕ → ℝ)
    (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π} ≤
      Real.exp (-(ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) := by
  simpa using scalar_markov_hoeffding_upper hMC hπ le_rfl zero_lt_one
    (iid_kernel_norm_sub_constProj_eq_zero π hπ).2.le hp0 a b hab f hf hf_mem hn hε

/-! ### Nonstationary initial laws (`rem:nonstationary`) -/

private lemma integrable_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable g μ :=
  (MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)).integrable le_rfl

private def backEventProb (P : Kernel 𝒳 𝒳) (f : ℕ → 𝒳 → ℝ) (c : ℝ) (n : ℕ) : ℕ → ℝ × 𝒳 → ℝ
  | 0, p => if c ≤ p.1 + f n p.2 then 1 else 0
  | m + 1, p => let s' := if m + 1 < n then p.1 + f (n - (m + 1)) p.2 else p.1
    ∫ x', backEventProb P f c n m (s', x') ∂P p.2

private lemma backEventProb_bounds (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    (f : ℕ → 𝒳 → ℝ) (c : ℝ) (n m : ℕ) (p : ℝ × 𝒳) :
    0 ≤ backEventProb P f c n m p ∧ backEventProb P f c n m p ≤ 1 := by
  induction m generalizing p with
  | zero => dsimp [backEventProb]; split_ifs <;> constructor <;> norm_num
  | succ m ih =>
    dsimp [backEventProb]
    exact ⟨integral_nonneg fun x' ↦ (ih _).1,
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ (ih _).1)
        (integrable_const (1 : ℝ)) (Eventually.of_forall fun _ ↦ (ih _).2)).trans_eq (by simp)⟩

private lemma measurable_kernel_prod_integral (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    {H : ℝ × 𝒳 → ℝ} (hH : Measurable H) :
    Measurable (fun q : ℝ × 𝒳 ↦ ∫ x', H (q.1, x') ∂P q.2) := by
  have hm : StronglyMeasurable (fun p : (ℝ × 𝒳) × 𝒳 ↦ H (p.1.1, p.2)) :=
    (hH.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
  simpa only [Kernel.prodMkLeft_apply] using
    (hm.integral_kernel_prod_right' (κ := Kernel.prodMkLeft ℝ P)).measurable

private lemma backEventProb_measurable (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) (c : ℝ) (n m : ℕ) :
    Measurable (backEventProb P f c n m) := by
  induction m with
  | zero => exact Measurable.ite (measurableSet_le measurable_const
      (measurable_fst.add ((hf n).comp measurable_snd))) measurable_const measurable_const
  | succ m ih =>
    have hstep : Measurable (fun p : ℝ × 𝒳 ↦
        (if m + 1 < n then p.1 + f (n - (m + 1)) p.2 else p.1, p.2)) := by
      split_ifs
      · exact (measurable_fst.add ((hf (n - (m + 1))).comp measurable_snd)).prodMk measurable_snd
      · exact measurable_id
    exact (measurable_kernel_prod_integral P ih).comp hstep

private lemma norm_kernel_integral_le (P : Kernel 𝒳 𝒳) [IsMarkovKernel P]
    {G : ℝ × 𝒳 → ℝ} {C : ℝ} (hC : ∀ p, ‖G p‖ ≤ C) (q : ℝ × 𝒳) :
    ‖∫ x', G (q.1, x') ∂P q.2‖ ≤ C := by
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P q.2) (Eventually.of_forall fun x' ↦ hC (q.1, x'))

private lemma measureReal_eq_integral_indicator {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) :
    μ.real s = ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
  rw [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]

private lemma integral_comp_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {K : Kernel α β} {ν : Measure α} {G : β → ℝ}
    (hG : Integrable G (K ∘ₘ ν)) :
    ∫ p, G p ∂(K ∘ₘ ν) = ∫ q, ∫ p, G p ∂K q ∂ν := by
  have hG' : Integrable G ((K ∘ₖ Kernel.const Unit ν) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply, ProbabilityTheory.Kernel.integral_comp hG',
    Kernel.const_apply]

private lemma map_pair_next_eq_comp_kernel {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) (t : ℕ) {S : Ω → ℝ} (hS : Measurable[ℱ t] S)
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    (μ.restrict A).map (fun ω ↦ (S ω, X (t + 1) ω)) =
      (Kernel.deterministic Prod.fst measurable_fst ×ₖ (P.comap Prod.snd measurable_snd)) ∘ₘ
        ((μ.restrict A).map (fun ω ↦ (S ω, X t ω))) := by
  have hX : ∀ m, Measurable (X m) := fun _ ↦ hMC.adapted.measurable
  have hS' : Measurable S := hS.mono (ℱ.le t) le_rfl
  set K : Kernel (ℝ × 𝒳) (ℝ × 𝒳) :=
    Kernel.deterministic Prod.fst measurable_fst ×ₖ (P.comap Prod.snd measurable_snd)
  refine Measure.ext_prod fun {B D} hB hD ↦ ?_
  have hAB : MeasurableSet[ℱ t] (A ∩ S ⁻¹' B) := hA.inter (hS hB)
  have hfin₁ : ((μ.restrict A).map (fun ω ↦ (S ω, X (t + 1) ω))) (B ×ˢ D) ≠ ⊤ :=
    measure_ne_top _ _
  have hfin₂ : (K ∘ₘ ((μ.restrict A).map (fun ω ↦ (S ω, X t ω)))) (B ×ˢ D) ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin₁, ← ENNReal.ofReal_toReal hfin₂]
  congr 1
  have hlhs : (((μ.restrict A).map (fun ω ↦ (S ω, X (t + 1) ω))) (B ×ˢ D)).toReal =
      ∫ ω in A ∩ S ⁻¹' B, (X (t + 1) ⁻¹' D).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    have hpre : MeasurableSet ((fun ω ↦ (S ω, X (t + 1) ω)) ⁻¹' (B ×ˢ D) ∩ A) :=
      ((hS'.prodMk (hX (t + 1))) (hB.prod hD)).inter (ℱ.le t A hA)
    rw [Measure.map_apply (hS'.prodMk (hX (t + 1))) (hB.prod hD),
      Measure.restrict_apply ((hS'.prodMk (hX (t + 1))) (hB.prod hD)), ← measureReal_def,
      measureReal_eq_integral_indicator hpre, ← integral_indicator (ℱ.le t _ hAB)]
    congr 1
    ext ω
    by_cases hωA : ω ∈ A <;> by_cases hωB : S ω ∈ B <;>
      by_cases hωD : X (t + 1) ω ∈ D <;> simp [hωA, hωB, hωD, Set.mem_prod]
  have hrhs : ((K ∘ₘ ((μ.restrict A).map (fun ω ↦ (S ω, X t ω)))) (B ×ˢ D)).toReal =
      ∫ ω in A ∩ S ⁻¹' B, ((P ^ 1) (X t ω)).real D ∂μ := by
    rw [Measure.bind_apply (hB.prod hD) K.aemeasurable,
      ← integral_toReal (K.measurable_coe (hB.prod hD)).aemeasurable
        (Eventually.of_forall fun q ↦ measure_lt_top (K q) _),
      integral_map (hS'.prodMk (hX t)).aemeasurable
        ((K.measurable_coe (hB.prod hD)).ennreal_toReal).aestronglyMeasurable,
      ← integral_indicator (ℱ.le t A hA), ← integral_indicator (ℱ.le t _ hAB)]
    congr 1
    ext ω
    have hKq : K (S ω, X t ω) (B ×ˢ D) = (Measure.dirac (S ω) B) * (P (X t ω) D) := by
      simp [K, Kernel.prod_apply, Measure.prod_prod, Kernel.deterministic_apply, Kernel.comap_apply]
    by_cases hωA : ω ∈ A <;> by_cases hωB : S ω ∈ B
    · simp [hωA, hωB, hKq, Measure.dirac_apply_of_mem, measureReal_def]
    · simp [hωA, hωB, hKq]
    · simp [hωA]
    · simp [hωA]
  rw [hlhs, hrhs, ← setIntegral_condExp (ℱ.le t)
    ((integrable_const (1 : ℝ)).indicator ((hX (t + 1)) hD)) hAB]
  exact setIntegral_congr_ae (ℱ.le t _ hAB) ((hMC.condExp_indicator_add t 1 hD).mono fun _ h _ ↦ h)

private lemma condExp_prod_measurable_eq {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) (t : ℕ) {S : Ω → ℝ} (hS : Measurable[ℱ t] S)
    {G : ℝ × 𝒳 → ℝ} (hG : Measurable G) (hGb : ∃ C : ℝ, ∀ p, |G p| ≤ C) :
    μ[fun ω ↦ G (S ω, X (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω ↦ ∫ x', G (S ω, x') ∂P (X t ω) := by
  have hX : ∀ m, Measurable (X m) := fun _ ↦ hMC.adapted.measurable
  obtain ⟨C, hC⟩ := hGb
  have hC' : ∀ p, ‖G p‖ ≤ max C 0 := fun p ↦
    (Real.norm_eq_abs _).trans_le ((hC p).trans (le_max_left C 0))
  have hS' : Measurable S := hS.mono (ℱ.le t) le_rfl
  have hG_lhs := integrable_of_bound (μ := μ)
    (hG.comp (hS'.prodMk (hX (t + 1)))) (fun _ ↦ hC' _)
  have hG_rhs_m : Measurable[ℱ t] (fun ω ↦ ∫ x', G (S ω, x') ∂P (X t ω)) :=
    (measurable_kernel_prod_integral P hG).comp (hS.prodMk (hMC.adapted t))
  have hG_rhs := integrable_of_bound (μ := μ) (hG_rhs_m.mono (ℱ.le t) le_rfl)
    (fun ω ↦ norm_kernel_integral_le P hC' (S ω, X t ω))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hG_lhs
    (fun _ _ _ ↦ hG_rhs.integrableOn) ?_ hG_rhs_m.aestronglyMeasurable).symm
  intro A hA _
  set K : Kernel (ℝ × 𝒳) (ℝ × 𝒳) :=
    Kernel.deterministic Prod.fst measurable_fst ×ₖ (P.comap Prod.snd measurable_snd)
  have hint_G : Integrable G (K ∘ₘ ((μ.restrict A).map (fun ω ↦ (S ω, X t ω)))) :=
    integrable_of_bound hG hC'
  have hK_int : ∀ q : ℝ × 𝒳, ∫ p, G p ∂K q = ∫ x', G (q.1, x') ∂P q.2 := fun q ↦ by
    have hKq : K q = (Measure.dirac q.1).prod (P q.2) := by
      simp [K, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.comap_apply]
    rw [hKq, integral_prod _ (integrable_of_bound hG hC'), integral_dirac]
  have h1 : ∫ ω in A, G (S ω, X (t + 1) ω) ∂μ =
      ∫ p, G p ∂((μ.restrict A).map (fun ω ↦ (S ω, X (t + 1) ω))) :=
    (integral_map (hS'.prodMk (hX (t + 1))).aemeasurable hG.aestronglyMeasurable).symm
  have h2 : ∫ ω in A, ∫ x', G (S ω, x') ∂P (X t ω) ∂μ =
      ∫ q, ∫ x', G (q.1, x') ∂P q.2 ∂((μ.restrict A).map (fun ω ↦ (S ω, X t ω))) :=
    (integral_map (hS'.prodMk (hX t)).aemeasurable
      (measurable_kernel_prod_integral P hG).aestronglyMeasurable).symm
  dsimp only [Function.comp_apply]
  rw [h2, h1, map_pair_next_eq_comp_kernel hMC t hS hA, integral_comp_measure hint_G]
  simp_rw [hK_int]

private lemma measurable_sum_Ico {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {μ : Measure Ω}
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ ∑ j ∈ Finset.Ico 1 k, f j (X j ω)) :=
  Finset.measurable_sum _ fun j hj ↦
    ((hf j).comp (hMC.adapted j)).mono (ℱ.mono (Finset.mem_Ico.mp hj).2.le) le_rfl

private lemma condExp_backEventProb {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) (c : ℝ) (n : ℕ) :
    ∀ m ≤ n,
      μ[fun ω ↦ backEventProb P f c n 0 (∑ j ∈ Finset.Ico 1 n, f j (X j ω), X n ω) | ℱ (n - m)]
          =ᵐ[μ]
      fun ω ↦ backEventProb P f c n m (∑ j ∈ Finset.Ico 1 (n - m), f j (X j ω), X (n - m) ω) := by
  intro m hm
  induction m with
  | zero =>
    simp only [Nat.sub_zero]
    have hm0 := (backEventProb_measurable P hf c n 0).comp
      ((measurable_sum_Ico hMC hf n).prodMk (hMC.adapted n))
    have hint := integrable_of_bound (μ := μ) (hm0.mono (ℱ.le n) le_rfl) (C := 1) fun ω ↦ by
      dsimp only [Function.comp_apply]
      have hb := backEventProb_bounds P f c n 0 (∑ j ∈ Finset.Ico 1 n, f j (X j ω), X n ω)
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2
    exact (condExp_of_stronglyMeasurable (ℱ.le n) hm0.stronglyMeasurable hint).eventuallyEq
  | succ m ih =>
    have hsucc_eq : n - (m + 1) + 1 = n - m := by omega
    have htower := condExp_condExp_of_le (μ := μ)
      (ℱ.mono (Nat.sub_le_sub_left (Nat.le_succ m) n)) (ℱ.le (n - m))
      (f := fun ω ↦ backEventProb P f c n 0 (∑ j ∈ Finset.Ico 1 n, f j (X j ω), X n ω))
    let S' : Ω → ℝ := fun ω ↦ if m + 1 < n then (∑ j ∈ Finset.Ico 1 (n - (m + 1)), f j (X j ω)) +
          f (n - (m + 1)) (X (n - (m + 1)) ω)
        else ∑ j ∈ Finset.Ico 1 (n - (m + 1)), f j (X j ω)
    have hS_base := measurable_sum_Ico hMC hf (n - (m + 1))
    have hS'_meas : Measurable[ℱ (n - (m + 1))] S' := by
      dsimp [S']
      split_ifs
      · exact hS_base.add ((hf (n - (m + 1))).comp (hMC.adapted (n - (m + 1))))
      · exact hS_base
    have hstep := condExp_prod_measurable_eq hMC (n - (m + 1)) hS'_meas
      (backEventProb_measurable P hf c n m) ⟨1, fun p ↦ by
        have hb := backEventProb_bounds P f c n m p
        rw [abs_of_nonneg hb.1]
        exact hb.2⟩
    have hrew : (fun ω ↦ backEventProb P f c n m
        (∑ j ∈ Finset.Ico 1 (n - m), f j (X j ω), X (n - m) ω)) =
        fun ω ↦ backEventProb P f c n m (S' ω, X (n - (m + 1) + 1) ω) := by
      ext ω
      dsimp [S']
      rw [hsucc_eq]
      by_cases hlt : m + 1 < n
      · simp only [hlt, ↓reduceIte]
        rw [show n - m = n - (m + 1) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : 1 ≤ n - (m + 1))]
      · simp only [hlt, ↓reduceIte]
        rw [show n - (m + 1) = 0 by omega, show n - m = 1 by omega,
          Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.Ico_self]
    refine htower.symm.trans ((condExp_congr_ae (ih (Nat.le_of_succ_le hm))).trans ?_)
    rw [hrew]
    refine hstep.mono fun ω hω ↦ ?_
    simpa only [Nat.sub_succ, S', backEventProb] using hω

private lemma tail_prob_eq_integral_init {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳}
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ)
    {f : ℕ → 𝒳 → ℝ} (hf : ∀ t, Measurable (f t)) (c : ℝ) {n : ℕ} (hn : 0 < n) :
    μ.real {ω | c ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)} =
      ∫ x, backEventProb P f c n (n - 1) (0, x) ∂(μ.map (X 1)) := by
  have hX : ∀ m, Measurable (X m) := fun _ ↦ hMC.adapted.measurable
  have hset : MeasurableSet {ω | c ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun t _ ↦ (hf (t + 1)).comp (hX (t + 1)))
  have hind_eq : {ω | c ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)}.indicator
      (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ backEventProb P f c n 0 (∑ j ∈ Finset.Ico 1 n, f j (X j ω), X n ω) := by
    ext ω
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hsum_eq : ∑ t ∈ Finset.range (k + 1), f (t + 1) (X (t + 1) ω) =
        (∑ j ∈ Finset.Ico 1 (k + 1), f j (X j ω)) + f (k + 1) (X (k + 1) ω) := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico,
        ← Finset.sum_Ico_add (fun j ↦ f j (X j ω)) 0 k 1]
      simp [Nat.add_comm]
    by_cases hmem : c ≤ ∑ t ∈ Finset.range (k + 1), f (t + 1) (X (t + 1) ω)
    · have hm' : c ≤ (∑ j ∈ Finset.Ico 1 (k + 1), f j (X j ω)) + f (k + 1) (X (k + 1) ω) := by
        rwa [← hsum_eq]
      simp [backEventProb, hmem, hm']
    · have hm' : ¬(c ≤ (∑ j ∈ Finset.Ico 1 (k + 1), f j (X j ω)) + f (k + 1) (X (k + 1) ω)) := by
        rwa [← hsum_eq]
      simp [backEventProb, hmem, hm']
  have hsub1 : n - (n - 1) = 1 := by omega
  have hce := condExp_backEventProb hMC hf c n (n - 1) (Nat.sub_le n 1)
  simp only [hsub1, Finset.Ico_self, Finset.sum_empty] at hce
  have hmeas_back : Measurable (fun x : 𝒳 ↦ backEventProb P f c n (n - 1) (0, x)) :=
    (backEventProb_measurable P hf c n (n - 1)).comp (measurable_const.prodMk measurable_id)
  rw [show μ.real {ω | c ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)} =
        ∫ ω, {ω | c ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)}.indicator
          (fun _ ↦ (1 : ℝ)) ω ∂μ by
      rw [integral_indicator_const (1 : ℝ) hset, smul_eq_mul, mul_one],
    hind_eq, ← integral_condExp (ℱ.le 1), integral_congr_ae hce,
    ← integral_map (hX 1).aemeasurable hmeas_back.aestronglyMeasurable]

private lemma nonstationary_tail_integral_eq
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π ν : Measure 𝒳}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam)
    (hp1 : μ.map (X 1) = ν) (hν_ac : ν ≪ π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    let c : ℝ := ε + ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π
    let ψ : 𝒳 → ℝ := fun x ↦ backEventProb P f c n (n - 1) (0, x)
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
        ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π} = ∫ x, (ν.rnDeriv π x).toReal * ψ x ∂π ∧
    (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ Measurable ψ ∧
    ∫ x, ψ x ∂π ≤ Real.exp (-(1 - lam) / (1 + lam) *
      (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) := by
  intro c ψ
  have hev_init : {ω | ε ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π} =
      {ω | c ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω)} := by
    ext ω
    dsimp [c]
    constructor <;> intro h <;> linarith
  have hev_stat : {x : ℕ → 𝒳 | ε ≤ ∑ t ∈ Finset.range n, f (t + 1) (x (t + 1)) -
      ∑ t ∈ Finset.range n, ∫ y, f (t + 1) y ∂π} =
      {x : ℕ → 𝒳 | c ≤ ∑ t ∈ Finset.range n, f (t + 1) (x (t + 1))} := by
    ext x
    dsimp [c]
    constructor <;> intro h <;> linarith
  have hMC_stat := TauCeti.Probability.isMarkovChain_markovChainLaw π P
  have hp0_stat : (TauCeti.Probability.markovChainLaw π P).map (fun (x : ℕ → 𝒳) ↦ x 0) = π :=
    TauCeti.Probability.markovChainLaw_map_eval_zero π P
  have hp1_stat : (TauCeti.Probability.markovChainLaw π P).map (fun (x : ℕ → 𝒳) ↦ x 1) = π :=
    map_X_eq_invariant hMC_stat hπ hp0_stat 1
  have hstat := scalar_markov_hoeffding_upper hMC_stat hπ hlam0 hlam1 hlam hp0_stat
    a b hab f hf hf_mem hn hε
  rw [hev_stat, tail_prob_eq_integral_init hMC_stat hf c hn, hp1_stat] at hstat
  refine ⟨?_, fun x ↦ backEventProb_bounds P f c n (n - 1) (0, x),
    (backEventProb_measurable P hf c n (n - 1)).comp (measurable_const.prodMk measurable_id), hstat⟩
  rw [hev_init, tail_prob_eq_integral_init hMC hf c hn, hp1, ← integral_rnDeriv_smul hν_ac]
  rfl

/-- Remark (`\label{rem:nonstationary}`, `L^2(π)` initial density): if `ν ≪ π` with
`dν/dπ ∈ L^2(π)`, then for a Markov chain `X` with first summed state `X 1 ~ ν`, the upper-tail
probability is bounded by `‖dν/dπ‖_{L^2(π)}` times the square root of the stationary bound. -/
theorem nonstationary_markov_hoeffding_L2
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π ν : Measure 𝒳}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam)
    (hp1 : μ.map (X 1) = ν) (hν_ac : ν ≪ π)
    (hν_L2 : MemLp (fun x ↦ (ν.rnDeriv π x).toReal) 2 π)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π} ≤ ‖hν_L2.toLp (fun x ↦ (ν.rnDeriv π x).toReal)‖ *
        Real.exp (-(1 - lam) / (1 + lam) *
          (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4)) / 2) := by
  obtain ⟨hμ_eq, hψ_bounds, hψ_meas, hstat⟩ := nonstationary_tail_integral_eq hMC hπ
    hlam0 hlam1 hlam hp1 hν_ac a b hab f hf hf_mem hn hε
  set c : ℝ := ε + ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π
  let ψ : 𝒳 → ℝ := fun x ↦ backEventProb P f c n (n - 1) (0, x)
  have hψ_mem : MemLp ψ 2 π :=
    MemLp.of_bound hψ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ_bounds x).1]
      exact (hψ_bounds x).2)
  let ρLp := hν_L2.toLp (fun x ↦ (ν.rnDeriv π x).toReal)
  let ψLp := hψ_mem.toLp ψ
  have hcs : ∫ x, (ν.rnDeriv π x).toReal * ψ x ∂π ≤ ‖ρLp‖ * ‖ψLp‖ := by
    have hinner : ∫ x, (ν.rnDeriv π x).toReal * ψ x ∂π = inner ℝ ρLp ψLp := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hν_L2.coeFn_toLp, hψ_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
    rw [hinner]
    exact (le_abs_self _).trans (abs_real_inner_le_norm ρLp ψLp)
  have hψ_norm_sq : ‖ψLp‖ ^ 2 ≤ ∫ x, ψ x ∂π := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ mul_self_nonneg _)
      (Integrable.of_mem_Icc 0 1 hψ_meas.aemeasurable (Eventually.of_forall hψ_bounds)) ?_
    filter_upwards [hψ_mem.coeFn_toLp] with x hx
    rw [hx]
    nlinarith [(hψ_bounds x).1, (hψ_bounds x).2]
  set E : ℝ := -(1 - lam) / (1 + lam) *
    (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))
  have hψ_norm_le : ‖ψLp‖ ≤ Real.exp (E / 2) := by
    have hsq : ‖ψLp‖ ^ 2 ≤ (Real.exp (E / 2)) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (E / 2) = E by push_cast; ring]
      exact hψ_norm_sq.trans hstat
    nlinarith [norm_nonneg ψLp, Real.exp_nonneg (E / 2)]
  rw [hμ_eq]
  exact hcs.trans (mul_le_mul_of_nonneg_left hψ_norm_le (norm_nonneg ρLp))

/-- Remark (`\label{rem:nonstationary}`, `L^∞(π)` initial density): if `ν ≪ π` with
`dν/dπ ≤ M` `π`-a.e., then for a Markov chain `X` with first summed state `X 1 ~ ν`, the
upper-tail probability is bounded by `M` times the stationary bound with unchanged exponent. -/
theorem nonstationary_markov_hoeffding_Linfty
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hMC : TauCeti.Probability.IsMarkovChain ℱ X P μ) {π ν : Measure 𝒳}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (hπ : P.Invariant π)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hlam : ‖markovOp P π hπ - constProj π‖ ≤ lam)
    (hp1 : μ.map (X 1) = ν) (hν_ac : ν ≪ π)
    {M : ℝ} (hM0 : 0 ≤ M) (hν_Linfty : ∀ᵐ x ∂π, (ν.rnDeriv π x).toReal ≤ M)
    (a b : ℕ → ℝ) (hab : ∀ t, a (t + 1) < b (t + 1)) (f : ℕ → 𝒳 → ℝ) (hf : ∀ t, Measurable (f t))
    (hf_mem : ∀ t x, f (t + 1) x ∈ Set.Icc (a (t + 1)) (b (t + 1))) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, f (t + 1) (X (t + 1) ω) -
      ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π} ≤ M * Real.exp (-(1 - lam) / (1 + lam) *
        (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) := by
  obtain ⟨hμ_eq, hψ_bounds, hψ_meas, hstat⟩ := nonstationary_tail_integral_eq hMC hπ
    hlam0 hlam1 hlam hp1 hν_ac a b hab f hf hf_mem hn hε
  set c : ℝ := ε + ∑ t ∈ Finset.range n, ∫ x, f (t + 1) x ∂π
  let ψ : 𝒳 → ℝ := fun x ↦ backEventProb P f c n (n - 1) (0, x)
  have hψ_int : Integrable ψ π :=
    Integrable.of_mem_Icc 0 1 hψ_meas.aemeasurable (Eventually.of_forall hψ_bounds)
  rw [hμ_eq]
  calc ∫ x, (ν.rnDeriv π x).toReal * ψ x ∂π ≤ ∫ x, M * ψ x ∂π := by
        refine integral_mono_of_nonneg
          (Eventually.of_forall fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hψ_bounds x).1)
          (hψ_int.const_mul M) ?_
        filter_upwards [hν_Linfty] with x hx
        exact mul_le_mul_of_nonneg_right hx (hψ_bounds x).1
    _ = M * ∫ x, ψ x ∂π := integral_const_mul M ψ
    _ ≤ M * Real.exp (-(1 - lam) / (1 + lam) *
          (ε ^ 2 / (2 * ∑ t ∈ Finset.range n, (b (t + 1) - a (t + 1)) ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left hstat hM0

end ScalarHoeffding

end

end Papers.arxiv_2609_23098
