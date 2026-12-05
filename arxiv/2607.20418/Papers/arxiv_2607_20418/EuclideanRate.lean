module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Pure-DP Statistical Query
   Release at the Conjectured Square-Root Rate", arXiv:2607.20418,
   https://arxiv.org/abs/2607.20418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import Papers.arxiv_2607_20418.Envelope
public import Papers.arxiv_2607_20418.MaureyBall
public import Papers.arxiv_2607_20418.PMWTranscript
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_20418.AnalyticTools
import Papers.arxiv_2607_20418.MainLInf

/-!
# Normalized Euclidean rate via the transcript envelope for `arXiv:2607.20418`

This module formalizes Section 9 (`sec:l2`) and Theorem 1.2 (`thm:main-l2`) of Jack Fitzsimons,
*Pure-DP Statistical Query Release at the Conjectured Square-Root Rate* (`arXiv:2607.20418`):

* The uniform-query, privately signed PMW transcript `l2TranscriptMass` / `l2TranscriptPMF`
  (equation (9.1)) and its conditional sign mean `Real.tanh ((a_q - q(μ)) / 4)` (equation (9.2)).
* The exact scalar hyperbolic inequality `sq_div_24_sub_le_mul_tanh` (equation (9.3)),
  robust normalized-`ℓ₂` utility `l2_robust_utility_sq_le` (equations (9.4)–(9.5)),
  integer likelihood-ratio moment `l2_integer_likelihood_moment_le` (equation (9.6)),
  likelihood-level Maurey domination `l2_likelihood_maurey_le` (equation (9.7)),
  and Hamming-ball bounds `l2_ball_mass_le` and `l2_ball_loss_le` (equations (9.8)–(9.9)).
* Envelope utility and explicit parameter selection (equations (9.10)–(9.14)), culminating in
  Theorem 1.2 (`thm:main-l2`): `pureDP_statistical_query_release_l2`, achieving expected
  normalized Euclidean error at most `62 e min {1, √(log(2T) / (ε n))}` with pure `ε`-DP and
  finite output support.
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2607_20418

section TanhInequality

/-! ### Exact scalar hyperbolic inequalities (equations (9.2) and (9.3)) -/

/-- `Real.tanh` is 1-Lipschitz: `|tanh x - tanh y| ≤ |x - y|`. -/
theorem abs_tanh_sub_tanh_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hmono : ∀ a b : ℝ, b ≤ a → 0 ≤ Real.tanh a - Real.tanh b ∧
      Real.tanh a - Real.tanh b ≤ a - b := by
    intro a b hba
    set t : ℝ := a - b
    have ht : 0 ≤ t := sub_nonneg.mpr hba
    have hca : 0 < Real.cosh a := Real.cosh_pos a
    have hcb : 0 < Real.cosh b := Real.cosh_pos b
    have hnum : Real.tanh a - Real.tanh b = Real.sinh t / (Real.cosh a * Real.cosh b) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        div_sub_div _ _ hca.ne' hcb.ne', ← Real.sinh_sub]
    have hsinh_nn : 0 ≤ Real.sinh t := by
      rw [Real.sinh_eq]
      linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]
    refine ⟨by rw [hnum]; positivity, ?_⟩
    have h2cosh : 2 * (Real.cosh a * Real.cosh b) = Real.cosh (a + b) + Real.cosh t := by
      rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp (a + b) = Real.exp a * Real.exp b := Real.exp_add a b
      have h2 : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp t = Real.exp a * Real.exp (-b) := by
        rw [← Real.exp_add, ← sub_eq_add_neg]
      have h4 : Real.exp (-t) = Real.exp (-a) * Real.exp b := by
        rw [← Real.exp_add]; congr 1; dsimp only [t]; ring
      rw [h1, h2, h3, h4]
      ring
    have hcosh_ge : 1 ≤ Real.cosh (a + b) := by
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp (a + b), Real.add_one_le_exp (-(a + b))]
    have hden_ge : 1 + Real.cosh t ≤ 2 * (Real.cosh a * Real.cosh b) := by
      linarith
    have hden_pos : 0 < 1 + Real.cosh t := by linarith [Real.cosh_pos t]
    have hhalf_id : 2 * Real.sinh t / (1 + Real.cosh t) = 2 * Real.tanh (t / 2) := by
      rw [Real.tanh_half_eq_exp_sub_one_div, Real.sinh_eq, Real.cosh_eq]
      have hne : Real.exp t + 1 ≠ 0 := by positivity
      have hne2 : 1 + (Real.exp t + Real.exp (-t)) / 2 ≠ 0 := by positivity
      have hinv : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
      rw [hinv]
      have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
      field_simp
      ring
    calc Real.tanh a - Real.tanh b
        = 2 * Real.sinh t / (2 * (Real.cosh a * Real.cosh b)) := by
          rw [hnum]
          field_simp
      _ ≤ 2 * Real.sinh t / (1 + Real.cosh t) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = 2 * Real.tanh (t / 2) := hhalf_id
      _ ≤ 2 * (t / 2) := mul_le_mul_of_nonneg_left (Real.tanh_le_self (by positivity)) zero_le_two
      _ = a - b := by dsimp only [t]; ring
  rcases le_total y x with hyx | hxy
  · obtain ⟨hnn, hle⟩ := hmono x y hyx
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle
  · obtain ⟨hnn, hle⟩ := hmono y x hxy
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle

/-- **Equation (9.3)**: if `|r| ≤ 2`, then for every `δ ∈ ℝ`,
`r² / 24 - (3 / 8) δ² ≤ r tanh ((r + δ) / 4)`. -/
theorem sq_div_24_sub_le_mul_tanh {r : ℝ} (hr : |r| ≤ 2) (δ : ℝ) :
    r ^ 2 / 24 - 3 / 8 * δ ^ 2 ≤ r * Real.tanh ((r + δ) / 4) := by
  have hbase : r ^ 2 / 12 ≤ r * Real.tanh (r / 4) := by
    have hnonneg : ∀ u : ℝ, 0 ≤ u → u ≤ 2 → u ^ 2 / 12 ≤ u * Real.tanh (u / 4) := by
      intro u hu0 hu2
      have hhalf : Real.tanh (u / 4) = (Real.exp (u / 2) - 1) / (Real.exp (u / 2) + 1) := by
        simpa only [show u / 2 / 2 = u / 4 by ring] using
          Real.tanh_half_eq_exp_sub_one_div (u / 2)
      have hnum : u / 2 ≤ Real.exp (u / 2) - 1 := by linarith [Real.add_one_le_exp (u / 2)]
      have hden : Real.exp (u / 2) + 1 ≤ 6 := by
        have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hmono : Real.exp (u / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hden_pos : 0 < Real.exp (u / 2) + 1 := by positivity
      have htanh_ge : u / 12 ≤ Real.tanh (u / 4) := by
        rw [hhalf]
        calc u / 12 = (u / 2) / 6 := by ring
          _ ≤ (Real.exp (u / 2) - 1) / 6 := div_le_div_of_nonneg_right hnum (by norm_num)
          _ ≤ (Real.exp (u / 2) - 1) / (Real.exp (u / 2) + 1) :=
              div_le_div_of_nonneg_left (by linarith) hden_pos hden
      have hmul := mul_le_mul_of_nonneg_left htanh_ge hu0
      linarith
    rcases le_total 0 r with hr0 | hr0
    · exact hnonneg r hr0 (by rwa [abs_of_nonneg hr0] at hr)
    · have hnr0 : 0 ≤ -r := neg_nonneg.mpr hr0
      have hnr2 : -r ≤ 2 := by rwa [abs_of_nonpos hr0] at hr
      have h1 := hnonneg (-r) hnr0 hnr2
      have hodd : Real.tanh (-r / 4) = -Real.tanh (r / 4) := by
        rw [neg_div, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg,
          Real.cosh_neg, neg_div]
      rw [hodd] at h1
      nlinarith
  have hlip : |Real.tanh ((r + δ) / 4) - Real.tanh (r / 4)| ≤ |δ| / 4 := by
    have h := abs_tanh_sub_tanh_le ((r + δ) / 4) (r / 4)
    have hsub : (r + δ) / 4 - r / 4 = δ / 4 := by ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
    exact h
  have hdiff : |r * (Real.tanh ((r + δ) / 4) - Real.tanh (r / 4))| ≤ |r| * (|δ| / 4) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hlip (abs_nonneg r)
  have hyoung : |r| * (|δ| / 4) ≤ r ^ 2 / 24 + 3 / 8 * δ ^ 2 := by
    have hsq : 0 ≤ (|r| - 3 * |δ|) ^ 2 / 24 := by positivity
    have h1 : |r| ^ 2 = r ^ 2 := sq_abs r
    have h2 : |δ| ^ 2 = δ ^ 2 := sq_abs δ
    nlinarith
  have hlow : -(r ^ 2 / 24 + 3 / 8 * δ ^ 2) ≤
      r * (Real.tanh ((r + δ) / 4) - Real.tanh (r / 4)) := by
    have h1 := (abs_le.mp hdiff).1
    linarith
  linarith

end TanhInequality

section L2Transcript

/-! ### Uniform-query, privately signed PMW transcript (equations (9.1)–(9.7)) -/

variable {D Q : Type*} [Fintype D] [Fintype Q] [Nonempty Q]

/-- Normalized Euclidean norm `‖z‖_{2, k} = ‖z‖_2 / √k` on `Q → ℝ`. -/
noncomputable def normalizedL2Norm (z : Q → ℝ) : ℝ :=
  Real.sqrt (∑ i : Q, z i ^ 2) / Real.sqrt (Fintype.card Q)

/-- Nonnegativity of `normalizedL2Norm`. -/
theorem normalizedL2Norm_nonneg (z : Q → ℝ) : 0 ≤ normalizedL2Norm z := by
  rw [normalizedL2Norm]
  positivity

omit [Nonempty Q] in
/-- Square of `normalizedL2Norm` equals the mean squared coordinate `(1 / k) ∑_q z_q²`. -/
theorem normalizedL2Norm_sq (z : Q → ℝ) :
    normalizedL2Norm z ^ 2 = (∑ i : Q, z i ^ 2) / Fintype.card Q := by
  rw [normalizedL2Norm, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- If every coordinate satisfies `|z i| ≤ 1`, then `normalizedL2Norm z ≤ 1`. -/
theorem normalizedL2Norm_le_one {z : Q → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    normalizedL2Norm z ≤ 1 := by
  have hk_pos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  rw [normalizedL2Norm, div_le_one (Real.sqrt_pos.mpr hk_pos)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Q, z i ^ 2
      ≤ ∑ _i : Q, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have h1 := hz i
        rw [← sq_abs]
        nlinarith [abs_nonneg (z i)]
    _ = Fintype.card Q := by simp

/-- Conditional two-point exponential-tilt sign probability (equation (9.1)):
`Pr_a(σ | q, μ) = exp((σ / 4)(a_q - q(μ))) / (exp((a_q - q(μ))/4) + exp(-(a_q - q(μ))/4))`. -/
noncomputable def l2SignProb (u : ℝ) (b : Bool) : ℝ :=
  softmaxProb (1 / 4) (fun σ : Bool ↦ signVal σ * u) b

/-- Positivity of `l2SignProb`. -/
theorem l2SignProb_pos (u : ℝ) (b : Bool) : 0 < l2SignProb u b :=
  softmaxProb_pos _ _ _

/-- `l2SignProb u` sums to `1` over `Bool`. -/
theorem sum_l2SignProb_eq_one (u : ℝ) : ∑ b : Bool, l2SignProb u b = 1 :=
  sum_softmaxProb_eq_one _ _

/-- Conditional mean of the selected sign equals `tanh (u / 4)` (equation (9.2)). -/
theorem sum_l2SignProb_mul_signVal (u : ℝ) :
    ∑ b : Bool, l2SignProb u b * signVal b = Real.tanh (u / 4) := by
  have hsum : ∑ b : Bool, l2SignProb u b * signVal b =
      l2SignProb u true - l2SignProb u false := by
    simp [sub_eq_add_neg]
  rw [hsum, l2SignProb, l2SignProb]
  have hval : ∀ b : Bool, softmaxProb (1 / 4) (fun σ : Bool ↦ signVal σ * u) b =
      Real.exp ((1 / 4) * (signVal b * u)) /
        (Real.exp (u / 4) + Real.exp (-(u / 4))) := by
    intro b
    have htot : (∑ j : Bool, Real.exp ((1 / 4) * (signVal j * u))) =
        Real.exp (u / 4) + Real.exp (-(u / 4)) := by
      simp only [Fintype.sum_bool, signVal_true, signVal_false, one_mul, neg_one_mul]
      congr 1 <;> congr 1 <;> ring
    have hprob := softmaxProb_ratio_eq (1 / 4) (fun _ : Bool ↦ (0 : ℝ))
      (fun σ : Bool ↦ signVal σ * u) b
    have hbase : ∀ σ : Bool, softmaxProb (1 / 4) (fun _ : Bool ↦ (0 : ℝ)) σ = 1 / 2 := by
      intro σ
      simpa using softmaxProb_const (ι := Bool) (1 / 4) 0 σ
    simp only [zero_add, hbase] at hprob
    have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    rw [← Finset.mul_sum, htot, div_eq_div_iff h12 (by positivity)] at hprob
    have hden_pos : 0 < Real.exp (u / 4) + Real.exp (-(u / 4)) := by positivity
    rw [eq_div_iff hden_pos.ne']
    linarith
  rw [hval true, hval false, ← sub_div, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  simp only [signVal_true, signVal_false, one_mul, neg_one_mul]
  have h1 : (1 / 4 : ℝ) * u = u / 4 := by ring
  have h2 : (1 / 4 : ℝ) * -u = -(u / 4) := by ring
  rw [h1, h2]
  field_simp

/-- Single-round probability for uniform query `q ∈ Q` and privately chosen sign `σ ∈ Bool`
(equation (9.1)). -/
noncomputable def l2StepProb (q : Q → D → ℝ) (a : Q → ℝ) (μ : D → ℝ) (s : SignedQuery Q) : ℝ :=
  (1 / Fintype.card Q) * l2SignProb (a s.1 - distEval μ (q s.1)) s.2

/-- Positivity of `l2StepProb`. -/
theorem l2StepProb_pos (q : Q → D → ℝ) (a : Q → ℝ) (μ : D → ℝ) (s : SignedQuery Q) :
    0 < l2StepProb q a μ s := by
  have hk_pos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  exact mul_pos (by positivity) (l2SignProb_pos _ _)

/-- `l2StepProb` sums to `1` over `SignedQuery Q`. -/
theorem sum_l2StepProb_eq_one (q : Q → D → ℝ) (a : Q → ℝ) (μ : D → ℝ) :
    ∑ s : SignedQuery Q, l2StepProb q a μ s = 1 := by
  have hk_ne : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Q)
  rw [Fintype.sum_prod_type]
  simp only [l2StepProb, ← Finset.mul_sum, sum_l2SignProb_eq_one, mul_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hk_ne]

/-- `J`-round uniform-query transcript mass `p_a^{(2)}(ω)`. -/
noncomputable def l2TranscriptMass (q : Q → D → ℝ) (γ : ℝ) (a : Q → ℝ)
    {J : ℕ} (ω : Fin J → SignedQuery Q) : ℝ :=
  ∏ t : Fin J, l2StepProb q a (pmwIterate q γ ω t) (ω t)

/-- Positivity of `l2TranscriptMass`. -/
theorem l2TranscriptMass_pos (q : Q → D → ℝ) (γ : ℝ) (a : Q → ℝ)
    {J : ℕ} (ω : Fin J → SignedQuery Q) : 0 < l2TranscriptMass q γ a ω :=
  Finset.prod_pos fun _ _ ↦ l2StepProb_pos _ _ _ _

omit [Nonempty Q] in
/-- Base case `J = 0` of `l2TranscriptMass`. -/
theorem l2TranscriptMass_zero (q : Q → D → ℝ) (γ : ℝ) (a : Q → ℝ)
    (ω : Fin 0 → SignedQuery Q) : l2TranscriptMass q γ a ω = 1 := by
  simp [l2TranscriptMass]

omit [Nonempty Q] in
/-- Step factorization of `l2TranscriptMass` under `Fin.snoc`. -/
theorem l2TranscriptMass_snoc (q : Q → D → ℝ) (γ : ℝ) (a : Q → ℝ)
    {k : ℕ} (ω₀ : Fin k → SignedQuery Q) (s : SignedQuery Q) :
    l2TranscriptMass q γ a (Fin.snoc ω₀ s) =
      l2TranscriptMass q γ a ω₀ *
        l2StepProb q a (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s := by
  rw [l2TranscriptMass, Fin.prod_univ_castSucc]
  congr 1
  · rw [l2TranscriptMass]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [pmwIterate_snoc_castSucc, Fin.snoc_castSucc]
  · rw [pmwIterate_snoc_last, Fin.snoc_last]

/-- Total mass of `l2TranscriptMass` is `1`. -/
theorem sum_l2TranscriptMass_eq_one (q : Q → D → ℝ) (γ : ℝ) (a : Q → ℝ) (J : ℕ) :
    ∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω = 1 := by
  induction J with
  | zero => simp [l2TranscriptMass_zero]
  | succ k ih =>
    rw [← Fintype.sum_equiv (finSnocEquiv (SignedQuery Q) k)
      (fun p ↦ l2TranscriptMass q γ a (finSnocEquiv (SignedQuery Q) k p))
      (fun ω ↦ l2TranscriptMass q γ a ω) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [finSnocEquiv_apply, l2TranscriptMass_snoc, ← Finset.mul_sum,
      sum_l2StepProb_eq_one, mul_one]
    exact ih

/-- The `J`-round uniform-query transcript law `P_a^{(2)}` as a `PMF`. -/
noncomputable def l2TranscriptPMF (q : Q → D → ℝ) (γ : ℝ) (a : Q → ℝ) (J : ℕ) :
    PMF (Fin J → SignedQuery Q) :=
  pmfOfReal (l2TranscriptMass q γ a) (fun ω ↦ (l2TranscriptMass_pos q γ a ω).le)
    (sum_l2TranscriptMass_eq_one q γ a J)

/-- Real-valued mass of `l2TranscriptPMF`. -/
theorem l2TranscriptPMF_apply_toReal (q : Q → D → ℝ) (γ : ℝ) (a : Q → ℝ)
    {J : ℕ} (ω : Fin J → SignedQuery Q) :
    (l2TranscriptPMF q γ a J ω).toReal = l2TranscriptMass q γ a ω :=
  pmfOfReal_apply_toReal _ _ _ ω

/-- Normalized Euclidean decoding loss `ℓ_x^{(2)}(ω) = ‖Ans(ω) - F(x)‖_{2, k}`. -/
noncomputable def l2Error (q : Q → D → ℝ) (γ : ℝ) {n J : ℕ}
    (x : Fin n → D) (ω : Fin J → SignedQuery Q) : ℝ :=
  normalizedL2Norm (pmwAnswer q γ ω - queryAnswers q x)

/-- Nonnegativity of `l2Error`. -/
theorem l2Error_nonneg (q : Q → D → ℝ) (γ : ℝ) {n J : ℕ}
    (x : Fin n → D) (ω : Fin J → SignedQuery Q) : 0 ≤ l2Error q γ x ω :=
  normalizedL2Norm_nonneg _

/-- Base center error `α_2(γ, J) = √(24 (log T / (γ J) + γ / 2))` (equation (9.5)). -/
@[expose] noncomputable def l2Alpha (T : ℕ) (γ : ℝ) (J : ℕ) : ℝ :=
  Real.sqrt (24 * (Real.log T / (γ * J) + γ / 2))

/-- Quadratic moment scale `κ_2 = J / (8 n²)` (equation (9.7)). -/
@[expose] noncomputable def l2Kappa (J n : ℕ) : ℝ :=
  (J : ℝ) / (8 * (n : ℝ) ^ 2)

/-- Tower-property expectation at round `t : Fin J` under `l2TranscriptMass`. -/
theorem sum_l2TranscriptMass_round (q : Q → D → ℝ) (γ : ℝ) (a : Q → ℝ)
    {J : ℕ} (t : Fin J) (g : (D → ℝ) → SignedQuery Q → ℝ) :
    ∑ ω : Fin J → SignedQuery Q,
        l2TranscriptMass q γ a ω * g (pmwIterate q γ ω t) (ω t) =
      ∑ ω₀ : Fin t.val → SignedQuery Q, l2TranscriptMass q γ a ω₀ *
        ∑ s : SignedQuery Q,
          l2StepProb q a (pmwStateOfList q γ (prefixList ω₀ t.val le_rfl)) s *
            g (pmwStateOfList q γ (prefixList ω₀ t.val le_rfl)) s := by
  induction J with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    rw [← Fintype.sum_equiv (finSnocEquiv (SignedQuery Q) k)
      (fun p ↦ l2TranscriptMass q γ a (finSnocEquiv (SignedQuery Q) k p) *
        g (pmwIterate q γ (finSnocEquiv (SignedQuery Q) k p) t)
          (finSnocEquiv (SignedQuery Q) k p t))
      (fun ω ↦ l2TranscriptMass q γ a ω * g (pmwIterate q γ ω t) (ω t)) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Fin.lastCases ?_ ?_ t
    · refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [finSnocEquiv_apply, l2TranscriptMass_snoc, pmwIterate_snoc_last, Fin.snoc_last,
        Fin.val_last, mul_assoc]
    · intro t'
      have hbody : ∀ (ω₀ : Fin k → SignedQuery Q) (s : SignedQuery Q),
          l2TranscriptMass q γ a (finSnocEquiv (SignedQuery Q) k (ω₀, s)) *
              g (pmwIterate q γ (finSnocEquiv (SignedQuery Q) k (ω₀, s)) t'.castSucc)
                (finSnocEquiv (SignedQuery Q) k (ω₀, s) t'.castSucc) =
            (l2TranscriptMass q γ a ω₀ * g (pmwIterate q γ ω₀ t') (ω₀ t')) *
              l2StepProb q a (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s := by
        intro ω₀ s
        simp only [finSnocEquiv_apply, l2TranscriptMass_snoc, pmwIterate_snoc_castSucc,
          Fin.snoc_castSucc]
        ring
      simp_rw [hbody, ← Finset.mul_sum, sum_l2StepProb_eq_one, mul_one]
      exact ih t'

/-- **Equation (9.4)**: robust squared normalized-Euclidean utility under any target `a`
satisfying `max_q |a_q - F_q(x)| ≤ B`. -/
theorem l2_robust_utility_sq_le [Nonempty D] {n J : ℕ} (hn : 0 < n) (hJ : 0 < J)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {γ B : ℝ} (hγ : 0 < γ)
    (x : Fin n → D) (a : Q → ℝ) (hB : ∀ i, |a i - queryAnswers q x i| ≤ B) :
    ∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω * l2Error q γ x ω ^ 2 ≤
      24 * (Real.log (Fintype.card D) / (γ * J) + γ / 2) + 9 * B ^ 2 := by
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hk_pos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  have hconv : ∀ ω : Fin J → SignedQuery Q,
      l2Error q γ x ω ^ 2 ≤
        (∑ t : Fin J, normalizedL2Norm (fun i ↦ queryAnswers q x i -
          distEval (pmwIterate q γ ω t) (q i)) ^ 2) / J := by
    intro ω
    rw [l2Error, normalizedL2Norm_sq]
    simp_rw [normalizedL2Norm_sq, ← Finset.sum_div, div_div, mul_comm (Fintype.card Q : ℝ),
      ← div_div, Finset.sum_comm (s := (Finset.univ : Finset (Fin J)))]
    refine div_le_div_of_nonneg_right ?_ hk_pos.le
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : pmwAnswer q γ ω i - queryAnswers q x i =
        -(∑ t : Fin J, (queryAnswers q x i - distEval (pmwIterate q γ ω t) (q i))) / J := by
      rw [pmwAnswer_eq_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
    calc (pmwAnswer q γ ω i - queryAnswers q x i) ^ 2
        = ((∑ t : Fin J, (queryAnswers q x i - distEval (pmwIterate q γ ω t) (q i))) / J) ^ 2 := by
          rw [hcoord, neg_div, neg_sq]
      _ ≤ (∑ t : Fin J, (queryAnswers q x i - distEval (pmwIterate q γ ω t) (q i)) ^ 2) / J := by
          simpa only [Fintype.card_fin] using sq_avg_le_avg_sq (fun t : Fin J ↦
            queryAnswers q x i - distEval (pmwIterate q γ ω t) (q i))
  have hround_progress : ∀ t : Fin J,
      ∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω *
          (normalizedL2Norm (fun i ↦ queryAnswers q x i -
            distEval (pmwIterate q γ ω t) (q i)) ^ 2 / 24 - 3 / 8 * B ^ 2) ≤
        ∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω *
          (datasetTarget q x (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t))) := by
    intro t
    have hlhs := sum_l2TranscriptMass_round q γ a t
      (fun μ _ ↦ normalizedL2Norm (fun i ↦ queryAnswers q x i - distEval μ (q i)) ^ 2 / 24 -
        3 / 8 * B ^ 2)
    have hrhs := sum_l2TranscriptMass_round q γ a t
      (fun μ s ↦ datasetTarget q x s - distEval μ (evalSigned q s))
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun ω₀ _ ↦
      mul_le_mul_of_nonneg_left ?_ (l2TranscriptMass_pos _ _ _ _).le
    set μ := pmwStateOfList q γ (prefixList ω₀ t.val le_rfl)
    have hμ_pos : ∀ d, 0 < μ d := pmwStateOfList_pos q γ _
    have hμ_sum : ∑ d, μ d = 1 := sum_pmwStateOfList_eq_one q γ _
    rw [← Finset.sum_mul, sum_l2StepProb_eq_one, one_mul, Fintype.sum_prod_type]
    have hstep_eq : ∑ i : Q, ∑ b : Bool, l2StepProb q a μ (i, b) *
        (datasetTarget q x (i, b) - distEval μ (evalSigned q (i, b))) =
        (∑ i : Q, (queryAnswers q x i - distEval μ (q i)) *
          Real.tanh ((a i - distEval μ (q i)) / 4)) / Fintype.card Q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord_eq : ∀ b : Bool,
          datasetTarget q x (i, b) - distEval μ (evalSigned q (i, b)) =
            signVal b * (queryAnswers q x i - distEval μ (q i)) := by
        intro b
        cases b
        · rw [datasetTarget_false, distEval_evalSigned_false, signVal_false]
          ring
        · rw [datasetTarget_true, distEval_evalSigned_true, signVal_true, one_mul]
      simp_rw [l2StepProb, hcoord_eq]
      have hfactor : ∑ b : Bool,
          (1 / (Fintype.card Q : ℝ)) * l2SignProb (a i - distEval μ (q i)) b *
            (signVal b * (queryAnswers q x i - distEval μ (q i))) =
          ((queryAnswers q x i - distEval μ (q i)) *
            ∑ b : Bool, l2SignProb (a i - distEval μ (q i)) b * signVal b) / Fintype.card Q := by
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hfactor, sum_l2SignProb_mul_signVal]
    have hB_avg : 3 / 8 * B ^ 2 = (∑ _i : Q, (3 / 8 * B ^ 2)) / Fintype.card Q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hk_pos.ne']
    rw [hstep_eq, normalizedL2Norm_sq, div_div, mul_comm (Fintype.card Q : ℝ), ← div_div,
      hB_avg, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hk_pos.le
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hr_le : |queryAnswers q x i - distEval μ (q i)| ≤ 2 := by
      have h1 := abs_queryAnswers_le_one hn hq x i
      have h2 : |distEval μ (q i)| ≤ 1 := by
        calc |∑ d, μ d * q i d|
            ≤ ∑ d, |μ d * q i d| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ d, μ d * |q i d| := Finset.sum_congr rfl fun d _ ↦ by
              rw [abs_mul, abs_of_pos (hμ_pos d)]
          _ ≤ ∑ d, μ d * 1 := Finset.sum_le_sum fun d _ ↦
              mul_le_mul_of_nonneg_left (abs_le.mpr (hq i d)) (hμ_pos d).le
          _ = 1 := by simp [hμ_sum]
      linarith [abs_sub (queryAnswers q x i) (distEval μ (q i))]
    have htanh := sq_div_24_sub_le_mul_tanh hr_le (a i - queryAnswers q x i)
    have hshift : queryAnswers q x i - distEval μ (q i) + (a i - queryAnswers q x i) =
        a i - distEval μ (q i) := by ring
    rw [hshift] at htanh
    have hδ2 : (a i - queryAnswers q x i) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB i) 2
    have hconst : (3 / 8 * B ^ 2 * Fintype.card Q) / Fintype.card Q = 3 / 8 * B ^ 2 := by
      field_simp
    have hterm_le : (queryAnswers q x i - distEval μ (q i)) ^ 2 / 24 - 3 / 8 * B ^ 2 ≤
        (queryAnswers q x i - distEval μ (q i)) * Real.tanh ((a i - distEval μ (q i)) / 4) := by
      linarith
    have hconst_i : (3 / 8 * B ^ 2) = 3 / 8 * B ^ 2 := rfl
    linarith [show (queryAnswers q x i - distEval μ (q i)) ^ 2 / 24 - 3 / 8 * B ^ 2 =
      (queryAnswers q x i - distEval μ (q i)) ^ 2 / 24 -
        3 / 8 * B ^ 2 by rfl]
  have hhedge_pt : ∀ ω : Fin J → SignedQuery Q,
      ∑ t : Fin J, (datasetTarget q x (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t))) ≤
        Real.log (Fintype.card D) / γ + γ * J / 2 := by
    intro ω
    let sSeq : ℕ → D → ℝ := fun t ↦ if h : t < J then evalSigned q (ω ⟨t, h⟩) else 0
    have hsSeq : ∀ t < J, ∀ d, sSeq t d ∈ Set.Icc (-1 : ℝ) 1 := by
      intro t ht d
      simp only [sSeq, ht, ↓reduceDIte]
      exact evalSigned_mem_Icc hq (ω ⟨t, ht⟩) d
    have hhedge := hedge_regret_le hγ J sSeq hsSeq (empiricalDist x)
      (empiricalDist_nonneg x) (sum_empiricalDist_eq_one hn x)
    have heq : ∑ t ∈ Finset.range J,
        (∑ d, empiricalDist x d * sSeq t d - ∑ d, hedgeIterate γ sSeq t d * sSeq t d) =
        ∑ t : Fin J,
          (datasetTarget q x (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t))) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hst : sSeq t.val = evalSigned q (ω t) := by simp [sSeq, t.isLt]
      have hiter : hedgeIterate γ sSeq t.val = pmwIterate q γ ω t :=
        (pmwIterate_eq_hedgeIterate q γ ω t).symm
      rw [hst, hiter]
      exact sum_empiricalDist_sub_eq_datasetTarget_sub q x (pmwIterate q γ ω t) (ω t)
    linarith
  have hsum_rounds := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J)))
    (fun t _ ↦ hround_progress t)
  have hrhs_bound : ∑ t : Fin J, ∑ ω : Fin J → SignedQuery Q,
      l2TranscriptMass q γ a ω *
        (datasetTarget q x (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t))) ≤
      Real.log (Fintype.card D) / γ + γ * J / 2 := by
    rw [Finset.sum_comm]
    calc ∑ ω : Fin J → SignedQuery Q, ∑ t : Fin J, l2TranscriptMass q γ a ω *
            (datasetTarget q x (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t)))
        = ∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω *
            ∑ t : Fin J,
              (datasetTarget q x (ω t) - distEval (pmwIterate q γ ω t) (evalSigned q (ω t))) :=
          Finset.sum_congr rfl fun ω _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω *
            (Real.log (Fintype.card D) / γ + γ * J / 2) :=
          Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hhedge_pt ω) (l2TranscriptMass_pos _ _ _ _).le
      _ = Real.log (Fintype.card D) / γ + γ * J / 2 := by
          rw [← Finset.sum_mul, sum_l2TranscriptMass_eq_one, one_mul]
  have hlhs_ge : (∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω * l2Error q γ x ω ^ 2) *
        (J : ℝ) / 24 - 3 / 8 * B ^ 2 * (J : ℝ) ≤
      ∑ t : Fin J, ∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω *
        (normalizedL2Norm (fun i ↦ queryAnswers q x i -
          distEval (pmwIterate q γ ω t) (q i)) ^ 2 / 24 - 3 / 8 * B ^ 2) := by
    rw [Finset.sum_comm]
    have hrewrite : ∑ ω : Fin J → SignedQuery Q, ∑ t : Fin J, l2TranscriptMass q γ a ω *
        (normalizedL2Norm (fun i ↦ queryAnswers q x i -
          distEval (pmwIterate q γ ω t) (q i)) ^ 2 / 24 - 3 / 8 * B ^ 2) =
        (∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω *
          (∑ t : Fin J, normalizedL2Norm (fun i ↦ queryAnswers q x i -
            distEval (pmwIterate q γ ω t) (q i)) ^ 2)) / 24 - 3 / 8 * B ^ 2 * (J : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
      · simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : ∀ ω : Fin J → SignedQuery Q,
            (J : ℝ) * (l2TranscriptMass q γ a ω * (3 / 8 * B ^ 2)) =
              l2TranscriptMass q γ a ω * (3 / 8 * B ^ 2 * (J : ℝ)) := fun _ ↦ by ring
        simp_rw [h1, ← Finset.sum_mul, sum_l2TranscriptMass_eq_one, one_mul]
    rw [hrewrite]
    have hconv_sum : (∑ ω : Fin J → SignedQuery Q,
          l2TranscriptMass q γ a ω * l2Error q γ x ω ^ 2) * (J : ℝ) ≤
        ∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω *
          (∑ t : Fin J, normalizedL2Norm (fun i ↦ queryAnswers q x i -
            distEval (pmwIterate q γ ω t) (q i)) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      have hc := (le_div_iff₀ hJ_pos).mp (hconv ω)
      have hmul := mul_le_mul_of_nonneg_left hc (l2TranscriptMass_pos q γ a ω).le
      linarith
    linarith
  have hcomb : (∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω * l2Error q γ x ω ^ 2) *
      (J : ℝ) / 24 - 3 / 8 * B ^ 2 * (J : ℝ) ≤ Real.log (Fintype.card D) / γ + γ * J / 2 :=
    hlhs_ge.trans (hsum_rounds.trans hrhs_bound)
  have hfinal_mul : (∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω * l2Error q γ x ω ^ 2) *
      (J : ℝ) ≤ (24 * (Real.log (Fintype.card D) / (γ * J) + γ / 2) + 9 * B ^ 2) * (J : ℝ) := by
    have hmul24 : (24 * (Real.log (Fintype.card D) / (γ * J) + γ / 2) + 9 * B ^ 2) * (J : ℝ) =
        24 * (Real.log (Fintype.card D) / γ + γ * J / 2 + 3 / 8 * B ^ 2 * (J : ℝ)) := by
      field_simp
      ring
    linarith
  exact le_of_mul_le_mul_right hfinal_mul hJ_pos

/-- **Equation (9.5)**: center `L_2` bound `‖ℓ_x^{(2)}‖_{L_2(P_{F(x)}^{(2)})} ≤ α_2(γ, J)`. -/
theorem l2_center_l2_le [Nonempty D] {n J : ℕ} (hn : 0 < n) (hJ : 0 < J)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) (x : Fin n → D) :
    finiteL2Norm (l2TranscriptPMF q γ (queryAnswers q x) J) (l2Error q γ x) ≤
      l2Alpha (Fintype.card D) γ J := by
  rw [l2Alpha, finiteL2Norm_le_iff _ _ (Real.sqrt_nonneg _)]
  have hT1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have hlog_nn : 0 ≤ Real.log (Fintype.card D) := Real.log_nonneg hT1
  rw [Real.sq_sqrt (by positivity)]
  have h := l2_robust_utility_sq_le hn hJ hq hγ (B := 0) x (queryAnswers q x) (fun i ↦ by simp)
  simpa only [l2TranscriptPMF_apply_toReal, sq, mul_zero, add_zero] using h

/-- Surrogate expected-error bound `𝔼_{P_a^{(2)}}[ℓ_x^{(2)}] ≤ α_2(γ, J) + 3 B`
(from equation (9.4) and `√(u + 9 B²) ≤ √u + 3 B`). -/
theorem l2_surrogate_expect_le [Nonempty D] {n J : ℕ} (hn : 0 < n) (hJ : 0 < J)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {γ B : ℝ} (hγ : 0 < γ) (hB_nn : 0 ≤ B)
    (x : Fin n → D) (a : Q → ℝ) (hB : ∀ i, |a i - queryAnswers q x i| ≤ B) :
    ∑ ω : Fin J → SignedQuery Q, l2TranscriptMass q γ a ω * l2Error q γ x ω ≤
      l2Alpha (Fintype.card D) γ J + 3 * B := by
  have hT1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos (α := D)
  have hlog_nn : 0 ≤ Real.log (Fintype.card D) := Real.log_nonneg hT1
  have h12 := finiteExpect_le_finiteL2Norm (l2TranscriptPMF q γ a J) (l2Error_nonneg q γ x)
  rw [l2TranscriptPMF, finiteExpect_pmfOfReal] at h12
  refine h12.trans ?_
  rw [finiteL2Norm_le_iff _ _ (by rw [l2Alpha]; positivity)]
  simp_rw [pmfOfReal_apply_toReal]
  refine (l2_robust_utility_sq_le hn hJ hq hγ x a hB).trans ?_
  have hsq : l2Alpha (Fintype.card D) γ J ^ 2 =
      24 * (Real.log (Fintype.card D) / (γ * J) + γ / 2) := by
    rw [l2Alpha, Real.sq_sqrt (by positivity)]
  have hα_nn : 0 ≤ l2Alpha (Fintype.card D) γ J := Real.sqrt_nonneg _
  nlinarith

/-- **Equation (9.6)**: integer likelihood-ratio moment for the uniform-query sign transcript:
if `max_q |a_q - b_q| ≤ B`, then
`∑ ω, p_b^{(2)}(ω) (p_a^{(2)}(ω) / p_b^{(2)}(ω))^r ≤ exp((J B² / 2) (r / 4)²)`. -/
theorem l2_integer_likelihood_moment_le {J : ℕ} (q : Q → D → ℝ) (γ : ℝ)
    (a b : Q → ℝ) {B : ℝ} (hB : ∀ i, |a i - b i| ≤ B) (r : ℕ) :
    ∑ ω : Fin J → SignedQuery Q,
        l2TranscriptMass q γ b ω *
          (l2TranscriptMass q γ a ω / l2TranscriptMass q γ b ω) ^ r ≤
      Real.exp ((J : ℝ) * B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) := by
  have hk_pos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  induction J with
  | zero =>
    simp [l2TranscriptMass_zero]
  | succ k ih =>
    rw [← Fintype.sum_equiv (finSnocEquiv (SignedQuery Q) k)
      (fun p ↦ l2TranscriptMass q γ b (finSnocEquiv (SignedQuery Q) k p) *
        (l2TranscriptMass q γ a (finSnocEquiv (SignedQuery Q) k p) /
          l2TranscriptMass q γ b (finSnocEquiv (SignedQuery Q) k p)) ^ r)
      (fun ω ↦ l2TranscriptMass q γ b ω *
        (l2TranscriptMass q γ a ω / l2TranscriptMass q γ b ω) ^ r)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp only [finSnocEquiv_apply]
    have hstep : ∀ μ : D → ℝ,
        ∑ s : SignedQuery Q,
          l2StepProb q b μ s * (l2StepProb q a μ s / l2StepProb q b μ s) ^ r ≤
          Real.exp (B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) := by
      intro μ
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Q,
          ∑ σ : Bool, l2SignProb (b i - distEval μ (q i)) σ *
              (l2SignProb (a i - distEval μ (q i)) σ /
                l2SignProb (b i - distEval μ (q i)) σ) ^ r ≤
            Real.exp (B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) := by
        intro i
        have hshift : (fun σ : Bool ↦ signVal σ * (a i - distEval μ (q i))) =
            (fun σ : Bool ↦ signVal σ * (b i - distEval μ (q i)) +
              signVal σ * (a i - b i)) := by
          funext σ; ring
        have hδ : ∀ σ : Bool, signVal σ * (a i - b i) ∈ Set.Icc (-B) B := by
          intro σ
          rw [Set.mem_Icc, ← abs_le, abs_mul, abs_signVal, one_mul]
          exact hB i
        simp only [l2SignProb]
        rw [hshift]
        refine (softmaxProb_ratio_moment_le (1 / 4)
          (fun σ : Bool ↦ signVal σ * (b i - distEval μ (q i)))
          (fun σ : Bool ↦ signVal σ * (a i - b i)) hδ r).trans_eq ?_
        congr 1
        ring
      calc ∑ i : Q, ∑ σ : Bool,
            l2StepProb q b μ (i, σ) *
              (l2StepProb q a μ (i, σ) / l2StepProb q b μ (i, σ)) ^ r
          = ∑ i : Q, (1 / (Fintype.card Q : ℝ)) *
              ∑ σ : Bool, l2SignProb (b i - distEval μ (q i)) σ *
                (l2SignProb (a i - distEval μ (q i)) σ /
                  l2SignProb (b i - distEval μ (q i)) σ) ^ r := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            simp only [l2StepProb]
            rw [mul_div_mul_left _ _ (by positivity)]
            ring
        _ ≤ ∑ _i : Q, (1 / (Fintype.card Q : ℝ)) * Real.exp (B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hinner i) (by positivity)
        _ = Real.exp (B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div,
              mul_inv_cancel₀ hk_pos.ne', one_mul]
    have hfactor : ∀ (ω₀ : Fin k → SignedQuery Q) (s : SignedQuery Q),
        l2TranscriptMass q γ b (Fin.snoc ω₀ s) *
            (l2TranscriptMass q γ a (Fin.snoc ω₀ s) / l2TranscriptMass q γ b (Fin.snoc ω₀ s)) ^ r =
          (l2TranscriptMass q γ b ω₀ *
            (l2TranscriptMass q γ a ω₀ / l2TranscriptMass q γ b ω₀) ^ r) *
          (l2StepProb q b (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s *
            (l2StepProb q a (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s /
              l2StepProb q b (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s) ^ r) := by
      intro ω₀ s
      rw [l2TranscriptMass_snoc, l2TranscriptMass_snoc, mul_div_mul_comm, mul_pow]
      ring
    calc ∑ ω₀ : Fin k → SignedQuery Q, ∑ s : SignedQuery Q,
            l2TranscriptMass q γ b (Fin.snoc ω₀ s) *
              (l2TranscriptMass q γ a (Fin.snoc ω₀ s) /
                l2TranscriptMass q γ b (Fin.snoc ω₀ s)) ^ r
        = ∑ ω₀ : Fin k → SignedQuery Q,
            (l2TranscriptMass q γ b ω₀ *
              (l2TranscriptMass q γ a ω₀ / l2TranscriptMass q γ b ω₀) ^ r) *
            ∑ s : SignedQuery Q,
              l2StepProb q b (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s *
                (l2StepProb q a (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s /
                  l2StepProb q b (pmwStateOfList q γ (prefixList ω₀ k le_rfl)) s) ^ r := by
          refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ hfactor ω₀ s
      _ ≤ ∑ ω₀ : Fin k → SignedQuery Q,
            (l2TranscriptMass q γ b ω₀ *
              (l2TranscriptMass q γ a ω₀ / l2TranscriptMass q γ b ω₀) ^ r) *
            Real.exp (B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) := by
          refine Finset.sum_le_sum fun ω₀ _ ↦ mul_le_mul_of_nonneg_left (hstep _) ?_
          exact mul_nonneg (l2TranscriptMass_pos _ _ _ _).le
            (pow_nonneg (div_nonneg (l2TranscriptMass_pos _ _ _ _).le
              (l2TranscriptMass_pos _ _ _ _).le) r)
      _ = (∑ ω₀ : Fin k → SignedQuery Q, l2TranscriptMass q γ b ω₀ *
            (l2TranscriptMass q γ a ω₀ / l2TranscriptMass q γ b ω₀) ^ r) *
            Real.exp (B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ Real.exp ((k : ℝ) * B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) *
            Real.exp (B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * B ^ 2 / 2 * ((r : ℝ) / 4) ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- Maurey surrogate target vector `v(code) ∈ ℝ^Q` for the uniform-query mechanism. -/
noncomputable def l2MaureyTarget {n : ℕ} (q : Q → D → ℝ) (x : Fin n → D) (R m : ℕ)
    (code : Fin m → RowMove D) (i : Q) : ℝ :=
  queryAnswers q x i + (R : ℝ) / ((m : ℝ) * n) * ∑ j : Fin m, rowMoveDelta (q i) (code j)

omit [Fintype D] [Fintype Q] [Nonempty Q] in
/-- Every `l2MaureyTarget` lies within coordinatewise distance `2 R / n` of `F(x)`. -/
theorem abs_l2MaureyTarget_sub_le {n R m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    (x : Fin n → D) (code : Fin m → RowMove D) (i : Q) :
    |l2MaureyTarget q x R m code i - queryAnswers q x i| ≤ 2 * (R : ℝ) / n := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [l2MaureyTarget, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
  calc (R : ℝ) / ((m : ℝ) * n) * |∑ j : Fin m, rowMoveDelta (q i) (code j)|
      ≤ (R : ℝ) / ((m : ℝ) * n) * ∑ j : Fin m, |rowMoveDelta (q i) (code j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (R : ℝ) / ((m : ℝ) * n) * ∑ _j : Fin m, (2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ abs_le.mpr (rowMoveDelta_mem_Icc (hq i) (code j)))
          (by positivity)
    _ = 2 * (R : ℝ) / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Likelihood-level Maurey domination for `l2TranscriptMass` with `κ_2 = J / (8 n²)`
(Section 9, line 1623). -/
theorem l2_likelihood_maurey_le [DecidableEq D] {n J R m : ℕ} (hn : 0 < n) (hR : 1 ≤ R)
    (hm : 1 ≤ m) {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    (γ : ℝ) (x y : Fin n → D) (hd : hammingDist x y ≤ R)
    (ω : Fin J → SignedQuery Q) :
    l2TranscriptMass q γ (queryAnswers q y) ω ≤
      Real.exp (l2Kappa J n * (R : ℝ) ^ 2 / m) *
        Finset.univ.sup' Finset.univ_nonempty
          (fun code : Fin m → RowMove D ↦
            l2TranscriptMass q γ (l2MaureyTarget q x R m code) ω) := by
  have hR_pos : 0 < R := hR
  have hm_pos : 0 < m := hm
  have hR_rpos : (0 : ℝ) < R := by exact_mod_cast hR_pos
  have hRm_pos : (0 : ℝ) < (R : ℝ) ^ m := pow_pos hR_rpos m
  have hk_pos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  let codeOf : (Fin m → Fin R) → (Fin m → RowMove D) :=
    fun idx i ↦ hammingMoveList x y R (idx i)
  let V : (Fin m → Fin R) → Q → ℝ :=
    fun idx ↦ l2MaureyTarget q x R m (codeOf idx)
  have hV_mean : ∀ i : Q,
      (∑ idx : Fin m → Fin R, (V idx i - queryAnswers q y i)) / (R : ℝ) ^ m = 0 := by
    intro i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sub_div,
      mul_div_cancel_left₀ _ hRm_pos.ne']
    have hm_eq := maurey_sample_mean hn hR_pos hm_pos x y hd (q i)
    rw [← distEval_empiricalDist x, ← distEval_empiricalDist y,
      distEval_empiricalDist_query, distEval_empiricalDist_query] at hm_eq
    have hveq : (∑ idx : Fin m → Fin R, V idx i) / (R : ℝ) ^ m = queryAnswers q y i := by
      simpa only [V, codeOf, l2MaureyTarget] using hm_eq
    linarith
  have hround : ∀ t : Fin J,
      (∑ idx : Fin m → Fin R,
          (-Real.log (l2StepProb q (V idx) (pmwIterate q γ ω t) (ω t)) -
            (-Real.log (l2StepProb q (queryAnswers q y) (pmwIterate q γ ω t) (ω t))))) /
          (R : ℝ) ^ m ≤
        (R : ℝ) ^ 2 / (8 * (m : ℝ) * (n : ℝ) ^ 2) := by
    intro t
    set μ := pmwIterate q γ ω t
    set qt := (ω t).1
    set σt := (ω t).2
    have hstep_eq : ∀ idx : Fin m → Fin R,
        -Real.log (l2StepProb q (V idx) μ (ω t)) -
            (-Real.log (l2StepProb q (queryAnswers q y) μ (ω t))) =
          Real.log (∑ σ : Bool,
            l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
              Real.exp ((1 / 4) * (signVal σ * (V idx qt - queryAnswers q y qt)))) -
            (1 / 4) * (signVal σt * (V idx qt - queryAnswers q y qt)) := by
      intro idx
      rw [l2StepProb, l2StepProb,
        Real.log_mul (by positivity) (l2SignProb_pos _ _).ne',
        Real.log_mul (by positivity) (l2SignProb_pos _ _).ne']
      have hcancel : -(Real.log (1 / Fintype.card Q) +
          Real.log (l2SignProb (V idx qt - distEval μ (q qt)) σt)) -
          -(Real.log (1 / Fintype.card Q) +
            Real.log (l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σt)) =
          -Real.log (l2SignProb (V idx qt - distEval μ (q qt)) σt) -
            (-Real.log (l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σt)) := by ring
      rw [hcancel]
      have hshift : (fun σ : Bool ↦ signVal σ * (V idx qt - distEval μ (q qt))) =
          (fun σ : Bool ↦ signVal σ * (queryAnswers q y qt - distEval μ (q qt)) +
            signVal σ * (V idx qt - queryAnswers q y qt)) := by
        funext σ; ring
      rw [l2SignProb, l2SignProb, hshift]
      exact neg_log_softmaxProb_sub_eq (1 / 4)
        (fun σ : Bool ↦ signVal σ * (queryAnswers q y qt - distEval μ (q qt)))
        (fun σ : Bool ↦ signVal σ * (V idx qt - queryAnswers q y qt)) σt
    simp_rw [hstep_eq]
    have hlin_zero : (∑ idx : Fin m → Fin R,
        (1 / 4 : ℝ) * (signVal σt * (V idx qt - queryAnswers q y qt))) / (R : ℝ) ^ m = 0 := by
      have hfac : ∀ idx : Fin m → Fin R,
          (1 / 4 : ℝ) * (signVal σt * (V idx qt - queryAnswers q y qt)) =
            ((1 / 4 : ℝ) * signVal σt) * (V idx qt - queryAnswers q y qt) := fun _ ↦ by ring
      simp_rw [hfac, ← Finset.mul_sum, mul_div_assoc, hV_mean qt, mul_zero]
    rw [Finset.sum_sub_distrib, sub_div, hlin_zero, sub_zero]
    have hjensen :
        (∑ idx : Fin m → Fin R, Real.log (∑ σ : Bool,
          l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
            Real.exp ((1 / 4) * (signVal σ * (V idx qt - queryAnswers q y qt))))) / (R : ℝ) ^ m ≤
        Real.log ((∑ idx : Fin m → Fin R, ∑ σ : Bool,
          l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
            Real.exp ((1 / 4) * (signVal σ * (V idx qt - queryAnswers q y qt)))) /
          (R : ℝ) ^ m) := by
      have h := sum_mul_log_le_log_sum_mul (α := Fin m → Fin R)
        (g := fun idx ↦ ∑ σ : Bool,
          l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
            Real.exp ((1 / 4) * (signVal σ * (V idx qt - queryAnswers q y qt))))
        (fun _ ↦ 1 / (R : ℝ) ^ m) (fun _ ↦ by positivity)
        (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, one_div, mul_inv_cancel₀ hRm_pos.ne'])
        (fun idx ↦ Finset.sum_pos
          (fun σ _ ↦ mul_pos (l2SignProb_pos _ _) (Real.exp_pos _)) Finset.univ_nonempty)
      simpa only [← Finset.mul_sum, one_div, inv_mul_eq_div, ← Finset.sum_div] using h
    have hinner_le :
        (∑ idx : Fin m → Fin R, ∑ σ : Bool,
          l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
            Real.exp ((1 / 4) * (signVal σ * (V idx qt - queryAnswers q y qt)))) / (R : ℝ) ^ m ≤
        Real.exp ((R : ℝ) ^ 2 / (8 * (m : ℝ) * (n : ℝ) ^ 2)) := by
      rw [Finset.sum_comm, Finset.sum_div]
      calc ∑ σ : Bool,
            (∑ idx : Fin m → Fin R,
              l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
                Real.exp ((1 / 4) * (signVal σ * (V idx qt - queryAnswers q y qt)))) / (R : ℝ) ^ m
          = ∑ σ : Bool, l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
              ((∑ idx : Fin m → Fin R,
                Real.exp (((1 / 4) * signVal σ) * (V idx qt - queryAnswers q y qt))) /
                (R : ℝ) ^ m) := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [← Finset.mul_sum, mul_div_assoc]
            congr 2
            refine Finset.sum_congr rfl fun idx _ ↦ by congr 1; ring
        _ ≤ ∑ σ : Bool, l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
              Real.exp ((R : ℝ) ^ 2 / (8 * (m : ℝ) * (n : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun σ _ ↦
              mul_le_mul_of_nonneg_left ?_ (l2SignProb_pos _ _).le
            have hmgf := maurey_sample_mgf_le hn hR_pos hm_pos x y hd (hq qt) ((1 / 4) * signVal σ)
            rw [← distEval_empiricalDist x, ← distEval_empiricalDist y,
              distEval_empiricalDist_query, distEval_empiricalDist_query] at hmgf
            have hmgf' : (∑ idx : Fin m → Fin R,
                Real.exp (((1 / 4) * signVal σ) * (V idx qt - queryAnswers q y qt))) /
                (R : ℝ) ^ m ≤
                Real.exp (2 * ((1 / 4) * signVal σ) ^ 2 * (R : ℝ) ^ 2 /
                  ((m : ℝ) * (n : ℝ) ^ 2)) := by
              simpa only [V, codeOf, l2MaureyTarget] using hmgf
            refine hmgf'.trans_eq ?_
            congr 1
            rw [mul_pow, sq_signVal, mul_one]
            ring
        _ = Real.exp ((R : ℝ) ^ 2 / (8 * (m : ℝ) * (n : ℝ) ^ 2)) := by
            rw [← Finset.sum_mul, sum_l2SignProb_eq_one, one_mul]
    have hinner_pos : 0 < (∑ idx : Fin m → Fin R, ∑ σ : Bool,
        l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
          Real.exp ((1 / 4) * (signVal σ * (V idx qt - queryAnswers q y qt)))) / (R : ℝ) ^ m := by
      have : Nonempty (Fin m → Fin R) := ⟨fun _ ↦ ⟨0, hR_pos⟩⟩
      exact div_pos (Finset.sum_pos (fun _ _ ↦ Finset.sum_pos
        (fun σ _ ↦ mul_pos (l2SignProb_pos _ _) (Real.exp_pos _)) Finset.univ_nonempty)
        Finset.univ_nonempty) hRm_pos
    calc (∑ idx : Fin m → Fin R, Real.log (∑ σ : Bool,
            l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
              Real.exp ((1 / 4) * (signVal σ * (V idx qt - queryAnswers q y qt))))) / (R : ℝ) ^ m
        ≤ Real.log ((∑ idx : Fin m → Fin R, ∑ σ : Bool,
            l2SignProb (queryAnswers q y qt - distEval μ (q qt)) σ *
              Real.exp ((1 / 4) * (signVal σ * (V idx qt - queryAnswers q y qt)))) /
              (R : ℝ) ^ m) := hjensen
      _ ≤ Real.log (Real.exp ((R : ℝ) ^ 2 / (8 * (m : ℝ) * (n : ℝ) ^ 2))) :=
          Real.log_le_log hinner_pos hinner_le
      _ = (R : ℝ) ^ 2 / (8 * (m : ℝ) * (n : ℝ) ^ 2) := Real.log_exp _
  have hlog_total :
      Real.log (l2TranscriptMass q γ (queryAnswers q y) ω) ≤
        (∑ idx : Fin m → Fin R, Real.log (l2TranscriptMass q γ (V idx) ω)) / (R : ℝ) ^ m +
          l2Kappa J n * (R : ℝ) ^ 2 / m := by
    have hsum_rounds := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin J)))
      (fun t _ ↦ hround t)
    have hrhs : ∑ _t : Fin J, (R : ℝ) ^ 2 / (8 * (m : ℝ) * (n : ℝ) ^ 2) =
        l2Kappa J n * (R : ℝ) ^ 2 / m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, l2Kappa]
      ring
    have hlog_prod : ∀ a : Q → ℝ,
        Real.log (l2TranscriptMass q γ a ω) =
          ∑ t : Fin J, Real.log (l2StepProb q a (pmwIterate q γ ω t) (ω t)) := by
      intro a
      rw [l2TranscriptMass, Real.log_prod fun t _ ↦ (l2StepProb_pos _ _ _ _).ne']
    have hlhs : ∑ t : Fin J,
        (∑ idx : Fin m → Fin R,
          (-Real.log (l2StepProb q (V idx) (pmwIterate q γ ω t) (ω t)) -
            (-Real.log (l2StepProb q (queryAnswers q y) (pmwIterate q γ ω t) (ω t))))) /
          (R : ℝ) ^ m =
        Real.log (l2TranscriptMass q γ (queryAnswers q y) ω) -
          (∑ idx : Fin m → Fin R, Real.log (l2TranscriptMass q γ (V idx) ω)) / (R : ℝ) ^ m := by
      rw [← Finset.sum_div, Finset.sum_comm]
      have hidx : ∀ idx : Fin m → Fin R,
          ∑ t : Fin J,
            (-Real.log (l2StepProb q (V idx) (pmwIterate q γ ω t) (ω t)) -
              (-Real.log (l2StepProb q (queryAnswers q y) (pmwIterate q γ ω t) (ω t)))) =
          Real.log (l2TranscriptMass q γ (queryAnswers q y) ω) -
            Real.log (l2TranscriptMass q γ (V idx) ω) := by
        intro idx
        rw [hlog_prod (queryAnswers q y), hlog_prod (V idx), ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
      simp_rw [hidx]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sub_div,
        mul_div_cancel_left₀ _ hRm_pos.ne']
    linarith
  set Mmax := Finset.univ.sup' Finset.univ_nonempty
    (fun code : Fin m → RowMove D ↦ l2TranscriptMass q γ (l2MaureyTarget q x R m code) ω)
  have hMmax_pos : 0 < Mmax := by
    let c₀ : Fin m → RowMove D := fun _ ↦ none
    exact lt_of_lt_of_le (l2TranscriptMass_pos q γ (l2MaureyTarget q x R m c₀) ω)
      (Finset.le_sup' (f := fun code : Fin m → RowMove D ↦
        l2TranscriptMass q γ (l2MaureyTarget q x R m code) ω) (Finset.mem_univ c₀))
  have havg_le_log :
      (∑ idx : Fin m → Fin R, Real.log (l2TranscriptMass q γ (V idx) ω)) / (R : ℝ) ^ m ≤
        Real.log Mmax := by
    rw [div_le_iff₀ hRm_pos]
    calc ∑ idx : Fin m → Fin R, Real.log (l2TranscriptMass q γ (V idx) ω)
        ≤ ∑ _idx : Fin m → Fin R, Real.log Mmax :=
          Finset.sum_le_sum fun idx _ ↦ Real.log_le_log (l2TranscriptMass_pos _ _ _ _)
            (Finset.le_sup' (f := fun code : Fin m → RowMove D ↦
              l2TranscriptMass q γ (l2MaureyTarget q x R m code) ω) (Finset.mem_univ (codeOf idx)))
      _ = Real.log Mmax * (R : ℝ) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
  have hlog_final : Real.log (l2TranscriptMass q γ (queryAnswers q y) ω) ≤
      Real.log (Real.exp (l2Kappa J n * (R : ℝ) ^ 2 / m) * Mmax) := by
    rw [Real.log_mul (Real.exp_pos _).ne' hMmax_pos.ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff (l2TranscriptMass_pos _ _ _ _)
    (mul_pos (Real.exp_pos _) hMmax_pos)).mp hlog_final

/-- **Equation (9.8)**: uniform one-ball total-mass bound for `l2TranscriptMass`. -/
theorem l2_ball_mass_le [Nonempty D] [DecidableEq D] {n J R : ℕ} (hn : 0 < n) (hJ : 0 < J)
    (hR : 1 ≤ R) {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    (γ : ℝ) (x : Fin n → D) :
    ∑ ω : Fin J → SignedQuery Q,
        ballMax (fun y ↦ l2TranscriptMass q γ (queryAnswers q y)) x R ω ≤
      Real.exp (5 * (R : ℝ) *
        Real.sqrt (l2Kappa J n * Real.log (Fintype.card D ^ 2 + 1))) := by
  have hK2 : 2 ≤ Fintype.card (RowMove D) := by
    rw [card_rowMove]
    have hD1 : 1 ≤ Fintype.card D := Fintype.card_pos
    nlinarith
  have hA_pos : 0 < l2Kappa J n * (R : ℝ) ^ 2 := by
    rw [l2Kappa]
    have hJ_pos : (0 : ℝ) < J := by exact_mod_cast hJ
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h := ball_weighted_sum_le (Code := RowMove D) hK2
    (l2TranscriptPMF q γ (queryAnswers q x) J)
    (fun ω ↦ by rw [l2TranscriptPMF_apply_toReal]; exact l2TranscriptMass_pos _ _ _ _)
    (ballMax (fun y ↦ l2TranscriptMass q γ (queryAnswers q y)) x R)
    (fun m c ↦ l2TranscriptMass q γ (l2MaureyTarget q x R m c))
    (fun m c ω ↦ (l2TranscriptMass_pos _ _ _ _).le)
    hA_pos (Bnear := 1) (Bfar := 1) zero_le_one le_rfl
    (fun m hm ω ↦ (ballMax_le_iff _ _ _ _).mpr fun y hy ↦
      l2_likelihood_maurey_le hn hR hm hq γ x y hy ω)
    (fun c r ↦ by
      simp_rw [l2TranscriptPMF_apply_toReal]
      refine (l2_integer_likelihood_moment_le q γ _ (queryAnswers q x)
        (abs_l2MaureyTarget_sub_le hn Nat.zero_lt_one hq x c) r).trans_eq ?_
      congr 1
      rw [l2Kappa]
      ring)
    (φ := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (by
      rw [finiteL2Norm_le_iff _ _ zero_le_one]
      simp [Cslib.Probability.PMF.sum_toReal])
    (fun m _ c ↦ by simp [sum_l2TranscriptMass_eq_one])
  simp only [mul_one] at h
  refine h.trans_eq ?_
  congr 1
  rw [card_rowMove]
  push_cast
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hsq : Real.sqrt (l2Kappa J n * (R : ℝ) ^ 2 * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) =
      (R : ℝ) * Real.sqrt (l2Kappa J n * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) := by
    rw [show l2Kappa J n * (R : ℝ) ^ 2 * Real.log ((Fintype.card D : ℝ) ^ 2 + 1) =
        (R : ℝ) ^ 2 * (l2Kappa J n * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR_nn]
  rw [hsq]
  ring

/-- **Equation (9.9)**: uniform one-ball error-weighted bound for `l2TranscriptMass`. -/
theorem l2_ball_loss_le [Nonempty D] [DecidableEq D] {n J R : ℕ} (hn : 0 < n) (hJ : 0 < J)
    (hR : 1 ≤ R) {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {γ : ℝ} (hγ : 0 < γ) (x : Fin n → D) :
    ∑ ω : Fin J → SignedQuery Q,
        ballMax (fun y ↦ l2TranscriptMass q γ (queryAnswers q y)) x R ω * l2Error q γ x ω ≤
      Real.exp (5 * (R : ℝ) *
          Real.sqrt (l2Kappa J n * Real.log (Fintype.card D ^ 2 + 1))) *
        (l2Alpha (Fintype.card D) γ J + 6 * (R : ℝ) / n) := by
  have hK2 : 2 ≤ Fintype.card (RowMove D) := by
    rw [card_rowMove]
    have hD1 : 1 ≤ Fintype.card D := Fintype.card_pos
    nlinarith
  have hA_pos : 0 < l2Kappa J n * (R : ℝ) ^ 2 := by
    rw [l2Kappa]
    have hJ_pos : (0 : ℝ) < J := by exact_mod_cast hJ
    have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h := ball_weighted_sum_le (Code := RowMove D) hK2
    (l2TranscriptPMF q γ (queryAnswers q x) J)
    (fun ω ↦ by rw [l2TranscriptPMF_apply_toReal]; exact l2TranscriptMass_pos _ _ _ _)
    (ballMax (fun y ↦ l2TranscriptMass q γ (queryAnswers q y)) x R)
    (fun m c ↦ l2TranscriptMass q γ (l2MaureyTarget q x R m c))
    (fun m c ω ↦ (l2TranscriptMass_pos _ _ _ _).le)
    hA_pos
    (Bnear := l2Alpha (Fintype.card D) γ J)
    (Bfar := l2Alpha (Fintype.card D) γ J + 6 * (R : ℝ) / n)
    (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity))
    (fun m hm ω ↦ (ballMax_le_iff _ _ _ _).mpr fun y hy ↦
      l2_likelihood_maurey_le hn hR hm hq γ x y hy ω)
    (fun c r ↦ by
      simp_rw [l2TranscriptPMF_apply_toReal]
      refine (l2_integer_likelihood_moment_le q γ _ (queryAnswers q x)
        (abs_l2MaureyTarget_sub_le hn Nat.zero_lt_one hq x c) r).trans_eq ?_
      congr 1
      rw [l2Kappa]
      ring)
    (φ := l2Error q γ x) (l2Error_nonneg q γ x)
    (l2_center_l2_le hn hJ hq hγ x)
    (fun m hm c ↦ by
      have hexp := l2_surrogate_expect_le hn hJ hq hγ (by positivity) x _
        (abs_l2MaureyTarget_sub_le (R := R) hn hm hq x c)
      refine hexp.trans_eq ?_
      ring)
  refine h.trans_eq ?_
  congr 2
  rw [card_rowMove]
  push_cast
  have hR_nn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hsq : Real.sqrt (l2Kappa J n * (R : ℝ) ^ 2 * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) =
      (R : ℝ) * Real.sqrt (l2Kappa J n * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) := by
    rw [show l2Kappa J n * (R : ℝ) ^ 2 * Real.log ((Fintype.card D : ℝ) ^ 2 + 1) =
        (R : ℝ) ^ 2 * (l2Kappa J n * Real.log ((Fintype.card D : ℝ) ^ 2 + 1)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR_nn]
  rw [hsq]
  ring

end L2Transcript

section L2ParametersAndTheorem

/-! ### Explicit parameters and Theorem 1.2 (`thm:main-l2`, equations (9.10)–(9.14)) -/

/-- Explicit round count `J = ⌈20000 log(2 T) / α⁴⌉` for the normalized `ℓ₂` mechanism
(equation (9.13)). -/
noncomputable def l2Rounds (T : ℕ) (α : ℝ) : ℕ :=
  Nat.ceil (20000 * Real.log (2 * T) / α ^ 4)

/-- Explicit Hedge update parameter `γ = α² / 96` for the normalized `ℓ₂` mechanism
(equation (9.13)). -/
noncomputable def l2Gamma (α : ℝ) : ℝ :=
  α ^ 2 / 96

/-- Round bounds `20000 L_D / α⁴ ≤ J ≤ 20002 L_D / α⁴` and `1 ≤ J` (Section 9). -/
theorem l2Rounds_bounds {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    1 ≤ l2Rounds T α ∧
      20000 * Real.log (2 * T) / α ^ 4 ≤ (l2Rounds T α : ℝ) ∧
      (l2Rounds T α : ℝ) ≤ 20002 * Real.log (2 * T) / α ^ 4 := by
  have hLD : (1 / 2 : ℝ) < Real.log (2 * T) := half_lt_log_two_mul hT
  have hα4_pos : 0 < α ^ 4 := pow_pos hα0 4
  have hα4_le : α ^ 4 ≤ 1 := pow_le_one₀ hα0.le hα1
  have hge : 20000 * Real.log (2 * T) / α ^ 4 ≤ (l2Rounds T α : ℝ) := Nat.le_ceil _
  have hpos_val : 1 < 20000 * Real.log (2 * T) / α ^ 4 := by
    rw [one_lt_div hα4_pos]
    linarith
  have hJ1 : 1 ≤ l2Rounds T α := by
    have : (1 : ℝ) < (l2Rounds T α : ℝ) := lt_of_lt_of_le hpos_val hge
    exact_mod_cast this.le
  have hlt : (l2Rounds T α : ℝ) < 20000 * Real.log (2 * T) / α ^ 4 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hone_lt : 1 < 2 * Real.log (2 * T) / α ^ 4 := by
    rw [one_lt_div hα4_pos]
    linarith
  have hle : (l2Rounds T α : ℝ) ≤ 20002 * Real.log (2 * T) / α ^ 4 := by
    have hsplit : 20002 * Real.log (2 * T) / α ^ 4 =
        20000 * Real.log (2 * T) / α ^ 4 + 2 * Real.log (2 * T) / α ^ 4 := by ring
    linarith
  exact ⟨hJ1, hge, hle⟩

/-- Base center error bound `α_2(γ, J) ≤ α / 2` under the explicit parameters (Section 9). -/
theorem l2_alpha2_le {T : ℕ} (hT : 1 ≤ T) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    l2Alpha T (l2Gamma α) (l2Rounds T α) ≤ α / 2 := by
  have hLD : (1 / 2 : ℝ) < Real.log (2 * T) := half_lt_log_two_mul hT
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨_, hJ_ge, _⟩ := l2Rounds_bounds hT hα0 hα1
  have hlogT_le : Real.log T ≤ Real.log (2 * T) := Real.log_le_log hT_pos (by linarith)
  rw [l2Alpha, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hden : (20000 / 96) * Real.log (2 * T) / α ^ 2 ≤
      l2Gamma α * (l2Rounds T α : ℝ) := by
    rw [l2Gamma]
    calc (20000 / 96 : ℝ) * Real.log (2 * T) / α ^ 2
        = (α ^ 2 / 96) * (20000 * Real.log (2 * T) / α ^ 4) := by field_simp
      _ ≤ (α ^ 2 / 96) * (l2Rounds T α : ℝ) :=
          mul_le_mul_of_nonneg_left hJ_ge (by positivity)
  have hterm1 : Real.log T / (l2Gamma α * (l2Rounds T α : ℝ)) ≤ 96 / 20000 * α ^ 2 := by
    calc Real.log T / (l2Gamma α * (l2Rounds T α : ℝ))
        ≤ Real.log (2 * T) / ((20000 / 96 : ℝ) * Real.log (2 * T) / α ^ 2) :=
          div_le_div₀ (by positivity) hlogT_le (by positivity) hden
      _ = 96 / 20000 * α ^ 2 := by field_simp
  have hterm2 : l2Gamma α / 2 = α ^ 2 / 192 := by
    rw [l2Gamma]
    ring
  nlinarith

/-- Envelope-growth check `κ_2 ≤ ε² / (900 log(T² + 1))` under `2162 L_D ≤ ε n α²`
(equation (9.10)). -/
theorem l2_composition_check {T n : ℕ} (hT : 1 ≤ T) (hn : 1 ≤ n)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsample : 2162 * Real.log (2 * T) ≤ ε * (n : ℝ) * α ^ 2) :
    l2Kappa (l2Rounds T α) n ≤ ε ^ 2 / (900 * Real.log ((T : ℝ) ^ 2 + 1)) := by
  have hLD : (1 / 2 : ℝ) < Real.log (2 * T) := half_lt_log_two_mul hT
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL_pos : 0 < Real.log ((T : ℝ) ^ 2 + 1) := by
    refine Real.log_pos ?_
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have hL_le : Real.log ((T : ℝ) ^ 2 + 1) ≤ 2 * Real.log (2 * T) :=
    log_sq_add_one_le_two_mul_log_two_mul hT
  obtain ⟨_, _, hJ_le⟩ := l2Rounds_bounds hT hα0 hα1
  have hκ_le : l2Kappa (l2Rounds T α) n ≤ 20002 * Real.log (2 * T) / (8 * (n : ℝ) ^ 2 * α ^ 4) := by
    rw [l2Kappa]
    calc (l2Rounds T α : ℝ) / (8 * (n : ℝ) ^ 2)
        ≤ (20002 * Real.log (2 * T) / α ^ 4) / (8 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hJ_le (by positivity)
      _ = 20002 * Real.log (2 * T) / (8 * (n : ℝ) ^ 2 * α ^ 4) := by field_simp
  rw [le_div_iff₀ (by positivity)]
  have hsq_sample : (2162 * Real.log (2 * T)) ^ 2 ≤ (ε * (n : ℝ) * α ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsample 2
  have hnum_le : 900 * 20002 * 2 / 8 * Real.log (2 * T) ^ 2 ≤ (2162 * Real.log (2 * T)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (2 * T))]
  calc l2Kappa (l2Rounds T α) n * (900 * Real.log ((T : ℝ) ^ 2 + 1))
      ≤ (20002 * Real.log (2 * T) / (8 * (n : ℝ) ^ 2 * α ^ 4)) * (900 * (2 * Real.log (2 * T))) :=
        mul_le_mul hκ_le (by linarith) (by positivity) (by positivity)
    _ = (900 * 20002 * 2 / 8 * Real.log (2 * T) ^ 2) / ((n : ℝ) ^ 2 * α ^ 4) := by
        field_simp
    _ ≤ (2162 * Real.log (2 * T)) ^ 2 / ((n : ℝ) ^ 2 * α ^ 4) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ (ε * (n : ℝ) * α ^ 2) ^ 2 / ((n : ℝ) ^ 2 * α ^ 4) :=
        div_le_div_of_nonneg_right hsq_sample (by positivity)
    _ = ε ^ 2 := by field_simp

/-- Nontrivial-regime decoded uniform-query envelope mechanism (Section 9). -/
noncomputable def l2EnvelopeMechanism {D Q : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype Q] [Nonempty Q] {n : ℕ} (q : Q → D → ℝ) (ε α : ℝ) :
    (Fin n → D) → PMF (Q → ℝ) :=
  envelopeMechanism
    (fun y ↦ l2TranscriptMass q (l2Gamma α) (queryAnswers q y) (J := l2Rounds (Fintype.card D) α))
    (fun _ _ ↦ (l2TranscriptMass_pos _ _ _ _).le)
    (fun _ ↦ sum_l2TranscriptMass_eq_one _ _ _ _)
    ε
    (pmwAnswer q (l2Gamma α))

/-- Explicit normalized-`ℓ₂` utility in the nontrivial regime `2162 L_D ≤ ε n α²`
(equations (9.11) and (9.14)). -/
theorem l2_nontrivial_utility_le {D Q : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
    [Fintype Q] [Nonempty Q] {n : ℕ} (hn : 1 ≤ n)
    {q : Q → D → ℝ} (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {ε α : ℝ} (hε : 0 < ε) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hsample : 2162 * Real.log (2 * Fintype.card D) ≤ ε * (n : ℝ) * α ^ 2)
    (x : Fin n → D) :
    (∑' y, (l2EnvelopeMechanism q ε α x y).toReal *
        normalizedL2Norm (y - queryAnswers q x)) ≤
      (1 + 2 * Real.exp 1) / 2 * α + 216 * Real.exp 1 / (ε * n) := by
  have hT : 1 ≤ Fintype.card D := Fintype.card_pos
  obtain ⟨hJ1, _, _⟩ := l2Rounds_bounds hT hα0 hα1
  have hγ_pos : 0 < l2Gamma α := by rw [l2Gamma]; positivity
  have hL_pos : 0 < Real.log ((Fintype.card D : ℝ) ^ 2 + 1) := by
    refine Real.log_pos ?_
    have hT1 : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast hT
    nlinarith
  have hcond := l2_composition_check hT hn hε hα0 hα1 hsample
  have hα2_le := l2_alpha2_le hT hα0 hα1
  have hbase : ∑ ω, l2TranscriptMass q (l2Gamma α) (queryAnswers q x)
      (J := l2Rounds (Fintype.card D) α) ω * l2Error q (l2Gamma α) x ω ≤
      l2Alpha (Fintype.card D) (l2Gamma α) (l2Rounds (Fintype.card D) α) := by
    have h := l2_surrogate_expect_le hn hJ1 hq hγ_pos le_rfl x (queryAnswers q x)
      (fun i ↦ by simp)
    simpa only [mul_zero, add_zero] using h
  have hpush : (∑' y, (l2EnvelopeMechanism q ε α x y).toReal *
      normalizedL2Norm (y - queryAnswers q x)) =
      finiteExpect
        (envelopePMF
          (fun y ↦ l2TranscriptMass q (l2Gamma α) (queryAnswers q y)
            (J := l2Rounds (Fintype.card D) α))
          (fun _ _ ↦ (l2TranscriptMass_pos _ _ _ _).le)
          (fun _ ↦ sum_l2TranscriptMass_eq_one _ _ _ _) ε x)
        (l2Error q (l2Gamma α) x) := by
    rw [l2EnvelopeMechanism, tsum_toReal_envelopeMechanism_mul]
    rfl
  rw [hpush]
  have hmain := envelopePMF_expect_le_of_ball_bound hn
    (baseMass := fun y ↦ l2TranscriptMass q (l2Gamma α) (queryAnswers q y)
      (J := l2Rounds (Fintype.card D) α))
    (fun _ _ ↦ (l2TranscriptMass_pos _ _ _ _).le)
    (fun _ ↦ sum_l2TranscriptMass_eq_one _ _ _ _)
    hε hL_pos (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 6) hcond x
    (l2Error_nonneg q (l2Gamma α) x) hbase
    (fun R hR ↦ l2_ball_loss_le hn hJ1 hR hq hγ_pos x)
  have h216 : (36 * (6 : ℝ)) * Real.exp 1 / (ε * n) = 216 * Real.exp 1 / (ε * n) := by ring
  rw [h216] at hmain
  rw [l2Alpha] at hα2_le
  have h1e : 0 < 1 + 2 * Real.exp 1 := by positivity
  nlinarith

/-- **Theorem 1.2 (`thm:main-l2`, all-regimes normalized Euclidean rate)**: under the hypotheses
of Theorem 1.1, there exists a finite-support pure `ε`-differentially private mechanism
`M_2 : (Fin n → D) → PMF (Q → ℝ)` satisfying
`(1 / √|Q|) 𝔼‖M_2(x) - F(x)‖_2 ≤ 62 e min {1, √(log(2 |D|) / (ε n))}` on every database
`x : Fin n → D`. -/
theorem pureDP_statistical_query_release_l2
    (D Q : Type*) [Fintype D] [Nonempty D] [Fintype Q] [Nonempty Q]
    {n : ℕ} (hn : 1 ≤ n)
    (q : Q → D → ℝ) (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₂ : (Fin n → D) → PMF (Q → ℝ),
      Cslib.Privacy.DifferentiallyPrivate Cslib.Privacy.HammingAdjacent M₂ ε 0 ∧
      (∀ x, (M₂ x).support.Finite) ∧
      ∀ x : Fin n → D,
        (1 / Real.sqrt (Fintype.card Q)) *
            (∑' y, (M₂ x y).toReal * Real.sqrt (∑ i : Q, (y i - queryAnswers q x i) ^ 2)) ≤
          62 * Real.exp 1 *
            min 1 (Real.sqrt (Real.log (2 * Fintype.card D) / (ε * n))) := by
  classical
  have hT : 1 ≤ Fintype.card D := Fintype.card_pos
  have hk_pos : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hLD_gt : (69 / 100 : ℝ) < Real.log (2 * Fintype.card D) := by
    have h1 : (2 : ℝ) ≤ 2 * Fintype.card D := by
      have : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast hT
      linarith
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos h1]
  have hLD_pos : 0 < Real.log (2 * Fintype.card D) := by linarith
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  set τ₂ : ℝ := Real.sqrt (Real.log (2 * Fintype.card D) / (ε * n))
  have hτ₂_pos : 0 < τ₂ := Real.sqrt_pos.mpr (by positivity)
  have hpull : ∀ (P : PMF (Q → ℝ)) (x : Fin n → D),
      (1 / Real.sqrt (Fintype.card Q)) *
          (∑' y, (P y).toReal * Real.sqrt (∑ i : Q, (y i - queryAnswers q x i) ^ 2)) =
        ∑' y, (P y).toReal * normalizedL2Norm (y - queryAnswers q x) := by
    intro P x
    rw [← tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    rw [normalizedL2Norm]
    simp only [Pi.sub_apply]
    ring
  by_cases hregime : (93 / 2 : ℝ) * τ₂ ≤ 1
  · -- Nontrivial regime: α = (93 / 2) τ₂
    set α : ℝ := (93 / 2 : ℝ) * τ₂
    have hα0 : 0 < α := by positivity
    have hτ₂2 : τ₂ ^ 2 = Real.log (2 * Fintype.card D) / (ε * n) := Real.sq_sqrt (by positivity)
    have hsample : 2162 * Real.log (2 * Fintype.card D) ≤ ε * (n : ℝ) * α ^ 2 := by
      have hα2 : ε * (n : ℝ) * α ^ 2 = 8649 / 4 * Real.log (2 * Fintype.card D) := by
        dsimp only [α]
        rw [mul_pow, hτ₂2]
        field_simp
        ring
      nlinarith
    refine ⟨l2EnvelopeMechanism q ε α,
      envelopeMechanism_differentiallyPrivate _ _ _ hε.le _,
      fun x ↦ envelopeMechanism_finite_support _ _ _ _ _ x,
      fun x ↦ ?_⟩
    rw [hpull]
    have hτ₂_le : τ₂ ≤ 2 / 93 := by
      dsimp only [α] at hregime
      linarith
    have hmin_eq : min 1 τ₂ = τ₂ := min_eq_right (by linarith)
    rw [hmin_eq]
    have hutil := l2_nontrivial_utility_le hn hq hε hα0 hregime hsample x
    have hlin : 1 / (ε * n) ≤ 1 / 32 * τ₂ := by
      have h1 : 1 / (ε * n) = τ₂ ^ 2 / Real.log (2 * Fintype.card D) := by
        rw [hτ₂2]
        field_simp
      rw [h1]
      have h2 : τ₂ ^ 2 / Real.log (2 * Fintype.card D) ≤ τ₂ ^ 2 / (69 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg τ₂) (by norm_num) hLD_gt.le
      have hsq : τ₂ ^ 2 ≤ 2 / 93 * τ₂ := by nlinarith
      linarith
    have hlin_scaled : 216 * Real.exp 1 / (ε * n) ≤ 27 / 4 * Real.exp 1 * τ₂ := by
      have hmul := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 216 * Real.exp 1 by positivity)
      calc 216 * Real.exp 1 / (ε * n) = 216 * Real.exp 1 * (1 / (ε * n)) := by ring
        _ ≤ 216 * Real.exp 1 * (1 / 32 * τ₂) := hmul
        _ = 27 / 4 * Real.exp 1 * τ₂ := by ring
    have hconst : (1 + 2 * Real.exp 1) / 2 * ((93 / 2 : ℝ) * τ₂) +
        27 / 4 * Real.exp 1 * τ₂ ≤ 62 * Real.exp 1 * τ₂ := by
      nlinarith
    dsimp only [α] at hutil
    linarith
  · -- Degenerate regime: (93 / 2) τ₂ > 1, deterministic zero-output mechanism
    have hτ₂_gt : 1 < (93 / 2 : ℝ) * τ₂ := lt_of_not_ge hregime
    refine ⟨fun _ ↦ PMF.pure (0 : Q → ℝ), ?_, ?_, fun x ↦ ?_⟩
    · refine Cslib.Privacy.DifferentiallyPrivate.of_apply_le fun _ _ _ r ↦ ?_
      exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le))
    · intro _
      rw [PMF.support_pure]
      exact Set.finite_singleton _
    · rw [hpull]
      have hexp_zero : (∑' y : Q → ℝ, ((PMF.pure (0 : Q → ℝ)) y).toReal *
          normalizedL2Norm (y - queryAnswers q x)) = normalizedL2Norm (queryAnswers q x) := by
        rw [tsum_eq_single (0 : Q → ℝ)]
        · simp [normalizedL2Norm]
        · intro y hy
          simp [PMF.pure_apply, hy]
      rw [hexp_zero]
      have hnorm_le1 : normalizedL2Norm (queryAnswers q x) ≤ 1 :=
        normalizedL2Norm_le_one (fun i ↦ abs_queryAnswers_le_one hn hq x i)
      have hone_le : 1 ≤ 62 * Real.exp 1 * min 1 τ₂ := by
        by_cases h1 : 1 ≤ τ₂
        · rw [min_eq_left h1, mul_one]
          nlinarith
        · rw [min_eq_right (le_of_not_ge h1)]
          nlinarith
      linarith

/-- Corollary of Theorem 1.2 stated explicitly with the supremum over `x ∈ D^n`
(equation (1.4)). -/
theorem pureDP_statistical_query_release_l2_sup
    (D Q : Type*) [Fintype D] [Nonempty D] [Fintype Q] [Nonempty Q]
    {n : ℕ} (hn : 1 ≤ n)
    (q : Q → D → ℝ) (hq : ∀ i d, q i d ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₂ : (Fin n → D) → PMF (Q → ℝ),
      Cslib.Privacy.DifferentiallyPrivate Cslib.Privacy.HammingAdjacent M₂ ε 0 ∧
      (∀ x, (M₂ x).support.Finite) ∧
      (Finset.univ.sup' Finset.univ_nonempty fun x : Fin n → D ↦
          (1 / Real.sqrt (Fintype.card Q)) *
            (∑' y, (M₂ x y).toReal * Real.sqrt (∑ i : Q, (y i - queryAnswers q x i) ^ 2))) ≤
        62 * Real.exp 1 *
          min 1 (Real.sqrt (Real.log (2 * Fintype.card D) / (ε * n))) := by
  obtain ⟨M₂, hdp, hfin, hutil⟩ := pureDP_statistical_query_release_l2 D Q hn q hq hε
  exact ⟨M₂, hdp, hfin, Finset.sup'_le _ _ fun x _ ↦ hutil x⟩

/-- Concrete non-degenerate intended-domain witness verifying joint satisfiability of the
hypotheses of Theorem 1.2 on a 2-element universe, 2 distinct nonconstant queries, `n = 2`,
and `ε = 1`. -/
theorem pureDP_statistical_query_release_l2_nonvacuous :
    ∃ M₂ : (Fin 2 → Fin 2) → PMF (Fin 2 → ℝ),
      Cslib.Privacy.DifferentiallyPrivate Cslib.Privacy.HammingAdjacent M₂ 1 0 ∧
      (∀ x, (M₂ x).support.Finite) ∧
      ∀ x : Fin 2 → Fin 2,
        (1 / Real.sqrt (Fintype.card (Fin 2))) *
            (∑' y, (M₂ x y).toReal *
              Real.sqrt (∑ i : Fin 2, (y i - queryAnswers (fun j d : Fin 2 ↦
                if j = 0 then (if d = 0 then 1 else -1)
                else (if d = 0 then 1 / 2 else -1 / 2)) x i) ^ 2)) ≤
          62 * Real.exp 1 *
            min 1 (Real.sqrt (Real.log (2 * Fintype.card (Fin 2)) / (1 * (2 : ℕ)))) := by
  refine pureDP_statistical_query_release_l2 (Fin 2) (Fin 2) (n := 2) (by norm_num)
    (fun j d ↦ if j = 0 then (if d = 0 then 1 else -1)
      else (if d = 0 then 1 / 2 else -1 / 2)) ?_ zero_lt_one
  intro j d
  fin_cases j <;> fin_cases d <;> norm_num

end L2ParametersAndTheorem

end Papers.arxiv_2607_20418

end
