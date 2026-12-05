module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Beretta, Cameron Musco, "A Tight
   Analysis of Khatri-Rao Oblivious Subspace Embeddings", arXiv:2608.28094,
   https://arxiv.org/abs/2608.28094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2608_28094.Defs
public import Papers.arxiv_2608_28094.Isotropy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Independence.Integration

/-!
# Sub-Gaussian Chaos Moment Bounds and Tail Bound for `‖Uᵀ φ‖₂²`

This module formalizes Section 2.2 (`main.tex:827-961`) of Beretta–Musco (`arXiv:2608.28094`):

* **Imported Theorem 2.3 (`thm: subgaussian moment`, `main.tex:858`)**:
  `eLpNorm_dotProduct_le_of_hasSubgaussianPsi2Vec` proves the `L_p` moment bound
  `‖⟨a, h⟩‖_{L_p} ≤ K √p ‖a‖₂` for any sub-Gaussian vector (`HasSubgaussianPsi2Vec`), and
  `eLpNorm_dotProduct_le_of_iIndepFun_hasSubgaussianMGF` proves Vershynin Lemma 3.4.2 and
  Proposition 2.6.1 for independent mean-zero sub-Gaussian entries (`HasSubgaussianMGF`), along
  with `not_subgaussian_moment_without_mean_zero` showing that the mean-zero condition is
  necessary for the independent-entries statement.
* **Lemma 2.4 (`lem: chaos moment`, `main.tex:870`)**: `chaos_moment_bound` bounds the `L_p` norm
  of any order-`d` multilinear chaos form in independent sub-Gaussian vectors by
  `c^d p^(d/2) ‖T‖_F` for all `p ≥ 2`.
* **Proposition 2.5 (`lem: tail`, `main.tex:832`)**: `proj_norm_sq_tail_bound` establishes
  `ℙ[‖Uᵀ φ‖₂² > e² K^(2d) k t] ≤ exp(-t^(1/d))` for all `t ≥ 1` and orthonormal-column `U`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2608_28094

/-! ### 1. Sub-Gaussian `L_p` Moment Bounds (Imported Theorem 2.3) -/

/-- Elementary pointwise bound `u ^ q ≤ (q / e) ^ q * exp u` for `u ≥ 0` and `q > 0`. -/
private lemma rpow_le_div_exp_rpow_mul_exp {u q : ℝ} (hu : 0 ≤ u) (hq : 0 < q) :
    u ^ q ≤ (q / Real.exp 1) ^ q * Real.exp u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [Real.zero_rpow hq.ne']
    positivity
  · have hstep : u / q ≤ Real.exp (u / q - 1) := by
      linarith [Real.add_one_le_exp (u / q - 1)]
    have hrpow : (u / q) ^ q ≤ (Real.exp (u / q - 1)) ^ q :=
      Real.rpow_le_rpow (div_nonneg hu_pos.le hq.le) hstep hq.le
    rw [← Real.exp_mul] at hrpow
    have hexp_eq : (u / q - 1) * q = u - q := by field_simp
    rw [hexp_eq, Real.exp_sub, Real.div_rpow hu_pos.le hq.le] at hrpow
    have hmul : u ^ q ≤ q ^ q * (Real.exp u / Real.exp q) := by
      have hqpos : 0 < q ^ q := Real.rpow_pos_of_pos hq q
      exact (div_le_iff₀ hqpos).mp hrpow |>.trans_eq (mul_comm _ _)
    have heq : (q / Real.exp 1) ^ q * Real.exp u = q ^ q * (Real.exp u / Real.exp q) := by
      rw [Real.div_rpow hq.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul]
      ring
    rwa [heq]

/-- For `p ≥ 1`, `2 * (p / (2 * e)) ^ (p / 2) ≤ p ^ (p / 2)`. -/
private lemma two_mul_div_two_exp_rpow_le {p : ℝ} (hp : 1 ≤ p) :
    2 * (p / (2 * Real.exp 1)) ^ (p / 2) ≤ p ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2e : (4 : ℝ) ≤ 2 * Real.exp 1 := by linarith
  have hpow : (2 : ℝ) ≤ (2 * Real.exp 1) ^ (p / 2) := by
    have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * Real.exp 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h2e (by norm_num)
    have h2 : (2 * Real.exp 1) ^ (1 / 2 : ℝ) ≤ (2 * Real.exp 1) ^ (p / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  rw [Real.div_rpow hp0.le (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
  calc 2 * p ^ (p / 2) ≤ (2 * Real.exp 1) ^ (p / 2) * p ^ (p / 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hp0.le _)
    _ = p ^ (p / 2) * (2 * Real.exp 1) ^ (p / 2) := mul_comm _ _

/-- **Scalar `L_p` moment bound from `HasSubgaussianPsi2`** (Vershynin Prop. 2.5.2):
if `𝔼[exp(X² / K²)] ≤ 2`, then `∫⁻ |X|^p ≤ (K √p)^p` for every `p ≥ 1`. -/
theorem lintegral_enorm_rpow_le_of_hasSubgaussianPsi2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {K p : ℝ}
    (hX : HasSubgaussianPsi2 X K μ) (hp : 1 ≤ p) :
    ∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ ≤ ENNReal.ofReal ((K * Real.sqrt p) ^ p) := by
  rcases hX with ⟨hK, _, hint, hle2⟩
  have hp0 : 0 < p := by linarith
  have hpt (ω : Ω) : ‖X ω‖ₑ ^ p ≤
      ENNReal.ofReal (K ^ p * (p / (2 * Real.exp 1)) ^ (p / 2)) *
        ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hu : 0 ≤ X ω ^ 2 / K ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hkey := rpow_le_div_exp_rpow_mul_exp hu (by positivity : 0 < p / 2)
    have hlhs : |X ω| ^ p = K ^ p * (X ω ^ 2 / K ^ 2) ^ (p / 2) := by
      rw [Real.div_rpow (sq_nonneg _) (sq_nonneg _),
        show (X ω ^ 2) ^ (p / 2) = |X ω| ^ p by
          rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; ring,
        show (K ^ 2) ^ (p / 2) = K ^ p by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK.le]
          congr 1; ring]
      field_simp [(Real.rpow_pos_of_pos hK p).ne']
    rw [hlhs]
    calc K ^ p * (X ω ^ 2 / K ^ 2) ^ (p / 2)
        ≤ K ^ p * ((p / 2 / Real.exp 1) ^ (p / 2) * Real.exp (X ω ^ 2 / K ^ 2)) :=
          mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hK.le _)
      _ = K ^ p * (p / (2 * Real.exp 1)) ^ (p / 2) * Real.exp (X ω ^ 2 / K ^ 2) := by
          rw [div_div]; ring
  calc ∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (K ^ p * (p / (2 * Real.exp 1)) ^ (p / 2)) *
          ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (K ^ p * (p / (2 * Real.exp 1)) ^ (p / 2)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / K ^ 2)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (K ^ p * (p / (2 * Real.exp 1)) ^ (p / 2)) *
          ENNReal.ofReal (∫ ω, Real.exp (X ω ^ 2 / K ^ 2) ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    _ ≤ ENNReal.ofReal (K ^ p * (p / (2 * Real.exp 1)) ^ (p / 2)) * ENNReal.ofReal 2 := by
        gcongr
    _ = ENNReal.ofReal (K ^ p * (2 * (p / (2 * Real.exp 1)) ^ (p / 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
    _ ≤ ENNReal.ofReal (K ^ p * p ^ (p / 2)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left (two_mul_div_two_exp_rpow_le hp)
          (Real.rpow_nonneg hK.le _)
    _ = ENNReal.ofReal ((K * Real.sqrt p) ^ p) := by
        congr 1
        rw [Real.mul_rpow hK.le (Real.sqrt_nonneg p), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hp0.le]
        ring_nf

/-- Scalar `eLpNorm` bound for a `ψ₂`-sub-Gaussian random variable:
`‖X‖_{L_p} ≤ K √p` for every `p ≥ 1`. -/
theorem eLpNorm_le_of_hasSubgaussianPsi2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {K p : ℝ} (hX : HasSubgaussianPsi2 X K μ) (hp : 1 ≤ p) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K * Real.sqrt p) := by
  have hK : 0 < K := hX.pos
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hX.aemeasurable.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have h1 := lintegral_enorm_rpow_le_of_hasSubgaussianPsi2 hX hp
  have h2 := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ 1 / p)
  refine h2.trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **Imported Theorem 2.3 (`thm: subgaussian moment`, `main.tex:858`)** for any sub-Gaussian
random vector `h` (`HasSubgaussianPsi2Vec h K μ`): for all `a ∈ ℝ^α` and `p ≥ 2` (in fact
`p ≥ 1`), `‖⟨a, h⟩‖_{L_p} ≤ K √p ‖a‖₂`. -/
theorem eLpNorm_dotProduct_le_of_hasSubgaussianPsi2Vec {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] {μ : Measure Ω} {h : Ω → α → ℝ} {K p : ℝ}
    (hh : HasSubgaussianPsi2Vec h K μ) (hp : 1 ≤ p) (a : α → ℝ) :
    eLpNorm (fun ω ↦ a ⬝ᵥ h ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (K * Real.sqrt p * ‖WithLp.toLp 2 a‖) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have hproj := hh.proj a ha
    have hbound := eLpNorm_le_of_hasSubgaussianPsi2 hproj hp
    refine hbound.trans_eq (congrArg ENNReal.ofReal ?_)
    ring

/-- **Vershynin Lemma 3.4.2 and Proposition 2.6.1 (`thm: subgaussian moment`, `main.tex:858`)**:
if `h : Ω → α → ℝ` has independent mean-zero sub-Gaussian entries (`HasSubgaussianMGF` with proxy
`c > 0`), then `h` is a sub-Gaussian random vector with `ψ₂`-norm at most `2 √c`, and for all
`a : α → ℝ` and `p ≥ 2`, `‖⟨a, h⟩‖_{L_p} ≤ (2 √c) √p ‖a‖₂`. -/
theorem eLpNorm_dotProduct_le_of_iIndepFun_hasSubgaussianMGF {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] {μ : Measure Ω} {h : Ω → α → ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hmeas : AEMeasurable h μ)
    (hindep : iIndepFun (fun i ω ↦ h ω i) μ)
    (hsub : ∀ i, HasSubgaussianMGF (fun ω ↦ h ω i) c μ)
    (a : α → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm (fun ω ↦ a ⬝ᵥ h ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * Real.sqrt c * Real.sqrt p * ‖WithLp.toLp 2 a‖) := by
  have hvec : IsSubgaussianVec (fun ω ↦ WithLp.toLp 2 (h ω)) c μ := by
    intro u
    have hlin : (fun ω ↦ inner ℝ u (WithLp.toLp 2 (h ω))) =
        fun ω ↦ ∑ i : α, u.ofLp i * h ω i := by
      funext ω
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hlin]
    have hY_indep : iIndepFun (fun i ω ↦ u.ofLp i * h ω i) μ :=
      hindep.comp (fun i x ↦ u.ofLp i * x) (fun _ ↦ measurable_const_mul _)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hY_indep
      (c := fun i ↦ NNReal.mk ((u.ofLp i) ^ 2) (sq_nonneg _) * c) (s := Finset.univ)
      (fun i _ ↦ (hsub i).const_mul (u.ofLp i))
    refine hsum.mono (le_of_eq ?_)
    apply NNReal.coe_injective
    push_cast
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hpsi := hasSubgaussianPsi2Vec_of_isSubgaussianVec hmeas hvec hc
  exact eLpNorm_dotProduct_le_of_hasSubgaussianPsi2Vec hpsi (by linarith) a

/-- Sharpness witness for Vershynin Lemma 3.4.2 (`main.tex:860`): omitting the mean-zero
hypothesis on independent sub-Gaussian coordinates makes the dimension-free moment bound
`‖⟨a, h⟩‖_{L_p} ≤ c √p ‖a‖₂` false (counterexample: constant vector `h = (1, ..., 1)`). -/
theorem not_subgaussian_moment_without_mean_zero :
    ¬ ∃ c ≥ (1 : ℝ), ∀ (n : ℕ) (h : Unit → Fin n → ℝ),
      iIndepFun (fun i ω ↦ h ω i) (Measure.dirac ()) →
      (∀ i, HasSubgaussianPsi2 (fun ω ↦ h ω i) 2 (Measure.dirac ())) →
      ∀ (a : Fin n → ℝ) (p : ℝ), 2 ≤ p →
        eLpNorm (fun ω ↦ a ⬝ᵥ h ω) (ENNReal.ofReal p) (Measure.dirac ()) ≤
          ENNReal.ofReal (c * Real.sqrt p * ‖WithLp.toLp 2 a‖) := by
  rintro ⟨c, hc1, hclaim⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * c ^ 2)
  have hn_pos : (0 : ℝ) < n := by nlinarith
  let h : Unit → Fin n → ℝ := fun _ _ ↦ 1
  let a : Fin n → ℝ := fun _ ↦ 1
  have hind : iIndepFun (fun i ω ↦ h ω i) (Measure.dirac ()) := by
    rw [iIndepFun_iff]
    intro s f hf
    by_cases hmem : ∀ i ∈ s, () ∈ f i
    · have hinter : ⋂ i ∈ s, f i = Set.univ := by
        ext ⟨⟩; simpa using hmem
      have hprod : ∏ i ∈ s, Measure.dirac () (f i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [hmem i hi]
      rw [hinter, hprod, measure_univ]
    · push Not at hmem
      rcases hmem with ⟨i₀, hi₀, hnot⟩
      have hinter : ⋂ i ∈ s, f i = ∅ := by
        ext ⟨⟩
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, hnot⟩
      have hzero : Measure.dirac () (f i₀) = 0 := by simp [hnot]
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀ hzero]
  have hpsi : ∀ i : Fin n, HasSubgaussianPsi2 (fun ω ↦ h ω i) 2 (Measure.dirac ()) := by
    intro i
    have hconst : (fun ω : Unit ↦ Real.exp (h ω i ^ 2 / (2 : ℝ) ^ 2)) =
        fun _ ↦ Real.exp ((1 : ℝ) ^ 2 / (2 : ℝ) ^ 2) := rfl
    refine ⟨by norm_num, measurable_const.aemeasurable,
      by rw [hconst]; exact integrable_const _, ?_⟩
    rw [integral_dirac]
    have h4 : (1 : ℝ) ^ 2 / (2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    dsimp only [h]
    rw [h4]
    have hexp : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have h1 : Real.exp (1 / 4 : ℝ) ≤ (1 - (1 / 4 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(1 / 4 : ℝ))
        rw [Real.exp_neg] at this
        have hpos : (0 : ℝ) < 1 - 1 / 4 := by norm_num
        exact (le_inv_comm₀ hpos (Real.exp_pos (1 / 4))).mp (by linarith)
      have h2 : (1 - (1 / 4 : ℝ))⁻¹ ≤ 2 := by norm_num
      exact h1.trans h2
    exact hexp
  have hbd := hclaim n h hind hpsi a 2 le_rfl
  have hdot : (fun ω : Unit ↦ a ⬝ᵥ h ω) = fun _ ↦ (n : ℝ) := by
    funext _
    simp [a, h, dotProduct]
  rw [hdot, eLpNorm_const' (n : ℝ) (ENNReal.ofReal_pos.mpr zero_lt_two).ne' ENNReal.ofReal_ne_top]
    at hbd
  simp only [measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg hn_pos.le] at hbd
  have hnorm_a : ‖WithLp.toLp 2 a‖ = Real.sqrt n := by
    have hsq : ‖WithLp.toLp 2 a‖ ^ 2 = n := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [a]
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 a)), hsq]
  rw [hnorm_a] at hbd
  have hreal : (n : ℝ) ≤ c * Real.sqrt 2 * Real.sqrt n :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd
  have hsq_le : (n : ℝ) ^ 2 ≤ (c * Real.sqrt 2 * Real.sqrt n) ^ 2 :=
    pow_le_pow_left₀ hn_pos.le hreal 2
  have hrhs_sq : (c * Real.sqrt 2 * Real.sqrt n) ^ 2 = 2 * c ^ 2 * n := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn_pos.le]
    ring
  rw [hrhs_sq] at hsq_le
  nlinarith

/-! ### 2. Moment Bound for Sub-Gaussian Chaoses (Lemma 2.4) -/

/-- Order-`d` multilinear chaos form `∑_{i₁, ..., i_d} T_{i₁⋯i_d} (g₁)_{i₁} ⋯ (g_d)_{i_d}`
(`main.tex:852`, `main.tex:876`). -/
def chaosForm {d : ℕ} {α : Fin d → Type*} [∀ r, Fintype (α r)]
    (T : ((r : Fin d) → α r) → ℝ) (g : (r : Fin d) → α r → ℝ) : ℝ :=
  ∑ idx : (r : Fin d) → α r, T idx * piKroneckerVec g idx

/-- Equivalence splitting a `(d + 1)`-tuple into its last coordinate and its initial `d`-tuple. -/
private def piFinLastEquiv {d : ℕ} (α : Fin (d + 1) → Type*) :
    ((r : Fin (d + 1)) → α r) ≃ α (Fin.last d) × ((r : Fin d) → α r.castSucc) where
  toFun idx := (idx (Fin.last d), fun r ↦ idx r.castSucc)
  invFun p r := Fin.lastCases p.1 (fun j ↦ p.2 j) r
  left_inv idx := by
    funext r
    refine Fin.lastCases ?_ ?_ r <;> simp
  right_inv p := by
    rcases p with ⟨a, f⟩
    ext <;> simp

/-- `L_p` norm of a squared real function equals the square of its `L_{2p}` norm. -/
private lemma eLpNorm_sq_eq_eLpNorm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ (f ω) ^ 2) (ENNReal.ofReal q) μ =
      (eLpNorm f (ENNReal.ofReal (2 * q)) μ) ^ 2 := by
  have h2q : 0 < 2 * q := by positivity
  have hf2 : AEStronglyMeasurable (fun ω ↦ (f ω) ^ 2) μ := hf.pow 2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hf2,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr h2q).ne' ENNReal.ofReal_ne_top
      hf,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal h2q.le]
  have hintegrand : (fun ω ↦ ‖(f ω) ^ 2‖ₑ ^ q) = fun ω ↦ ‖f ω‖ₑ ^ (2 * q) := by
    funext ω
    rw [eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hintegrand, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  field_simp

/-- Decoupling step for Lemma 2.4 (`main.tex:895-899`): if `W : Ω → β → ℝ` and `g : Ω → β → ℝ`
are independent measurable random vectors and `g` satisfies the `L_p` linear-form moment bound
with constant `c √p`, then `‖⟨W, g⟩‖_{L_p} ≤ c √p ‖‖W‖₂‖_{L_p}`. -/
private lemma eLpNorm_dotProduct_indep_le {Ω β : Type*} [MeasurableSpace Ω] [Fintype β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W g : Ω → β → ℝ} {c p : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p)
    (hW : Measurable W) (hg : Measurable g) (hindep : IndepFun W g μ)
    (hmom : ∀ a : β → ℝ,
      eLpNorm (fun ω ↦ a ⬝ᵥ g ω) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (c * Real.sqrt p * ‖WithLp.toLp 2 a‖)) :
    eLpNorm (fun ω ↦ W ω ⬝ᵥ g ω) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (c * Real.sqrt p) *
        eLpNorm (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap_prod : μ.map (fun ω ↦ (W ω, g ω)) = (μ.map W).prod (μ.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hW.aemeasurable hg.aemeasurable).mp hindep
  have hprobW : IsProbabilityMeasure (μ.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have hprobg : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  let F : (β → ℝ) × (β → ℝ) → ℝ≥0∞ := fun z ↦ ‖z.1 ⬝ᵥ z.2‖ₑ ^ p
  have hF_meas : Measurable F := by
    have hdot : Measurable fun z : (β → ℝ) × (β → ℝ) ↦ z.1 ⬝ᵥ z.2 := by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_fst).mul
          ((measurable_pi_apply i).comp measurable_snd)
    exact (hdot.eNorm).pow_const p
  have hwg_meas : Measurable fun ω ↦ W ω ⬝ᵥ g ω := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp hW).mul ((measurable_pi_apply i).comp hg)
  have hWnorm_meas : Measurable fun ω ↦ ‖WithLp.toLp 2 (W ω)‖ :=
    continuous_norm.measurable.comp ((WithLp.measurable_toLp 2 _).comp hW)
  have hinner (w : β → ℝ) :
      ∫⁻ x, F (w, x) ∂(μ.map g) ≤
        ENNReal.ofReal ((c * Real.sqrt p) ^ p) * ‖WithLp.toLp 2 w‖ₑ ^ p := by
    have hFw : Measurable fun x : β → ℝ ↦ F (w, x) :=
      hF_meas.comp (measurable_const.prodMk measurable_id)
    have hchg : ∫⁻ x, F (w, x) ∂(μ.map g) = ∫⁻ ω, ‖w ⬝ᵥ g ω‖ₑ ^ p ∂μ :=
      lintegral_map hFw hg
    rw [hchg]
    have hbd := hmom w
    have hwg_w : Measurable fun ω ↦ w ⬝ᵥ g ω := by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul ((measurable_pi_apply i).comp hg)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hwg_w.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le] at hbd
    have hpow := ENNReal.rpow_le_rpow hbd hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    refine hpow.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      Real.mul_rpow (by positivity) (norm_nonneg _),
      ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← Real.eNorm_eq_ofReal (norm_nonneg _)]
    simp [eNorm_norm]
  have hlint : ∫⁻ ω, ‖W ω ⬝ᵥ g ω‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal ((c * Real.sqrt p) ^ p) * ∫⁻ ω, ‖WithLp.toLp 2 (W ω)‖ₑ ^ p ∂μ := by
    calc ∫⁻ ω, ‖W ω ⬝ᵥ g ω‖ₑ ^ p ∂μ
        = ∫⁻ z, F z ∂(μ.map (fun ω ↦ (W ω, g ω))) :=
          (lintegral_map hF_meas (hW.prodMk hg)).symm
      _ = ∫⁻ z, F z ∂((μ.map W).prod (μ.map g)) := by rw [hmap_prod]
      _ = ∫⁻ w, ∫⁻ x, F (w, x) ∂(μ.map g) ∂(μ.map W) := lintegral_prod F hF_meas.aemeasurable
      _ ≤ ∫⁻ w, ENNReal.ofReal ((c * Real.sqrt p) ^ p) * ‖WithLp.toLp 2 w‖ₑ ^ p ∂(μ.map W) :=
          lintegral_mono hinner
      _ = ENNReal.ofReal ((c * Real.sqrt p) ^ p) * ∫⁻ w, ‖WithLp.toLp 2 w‖ₑ ^ p ∂(μ.map W) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((c * Real.sqrt p) ^ p) * ∫⁻ ω, ‖WithLp.toLp 2 (W ω)‖ₑ ^ p ∂μ := by
          congr 1
          have hnorm_meas : Measurable fun w : β → ℝ ↦ ‖WithLp.toLp 2 w‖ₑ ^ p :=
            (WithLp.measurable_toLp 2 _).eNorm.pow_const p
          exact lintegral_map hnorm_meas hW
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hwg_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hWnorm_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have heq_norm : (fun ω ↦ ‖‖WithLp.toLp 2 (W ω)‖‖ₑ ^ p) = fun ω ↦ ‖WithLp.toLp 2 (W ω)‖ₑ ^ p := by
    funext ω; simp [eNorm_norm]
  rw [heq_norm]
  calc (∫⁻ ω, ‖W ω ⬝ᵥ g ω‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal ((c * Real.sqrt p) ^ p) *
          ∫⁻ ω, ‖WithLp.toLp 2 (W ω)‖ₑ ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = (ENNReal.ofReal ((c * Real.sqrt p) ^ p)) ^ (1 / p) *
          (∫⁻ ω, ‖WithLp.toLp 2 (W ω)‖ₑ ^ p ∂μ) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal (c * Real.sqrt p) *
          (∫⁻ ω, ‖WithLp.toLp 2 (W ω)‖ₑ ^ p ∂μ) ^ (1 / p) := by
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- **Lemma 2.4 (`lem: chaos moment`, `main.tex:870`)**: moment bound for order-`d` sub-Gaussian
chaoses. If `g₁, ..., g_d` are mutually independent random vectors satisfying the linear-form
`L_p` bound with constant `c √p`, then for every order-`d` tensor `T` and every `p ≥ 2`,
`‖∑ T_{i₁⋯i_d} (g₁)_{i₁} ⋯ (g_d)_{i_d}‖_{L_p} ≤ c^d p^(d/2) ‖T‖_F`. -/
theorem chaos_moment_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    ∀ {d : ℕ} {α : Fin d → Type*} [∀ r, Fintype (α r)]
      (T : ((r : Fin d) → α r) → ℝ)
      (g : (r : Fin d) → Ω → α r → ℝ)
      {c p : ℝ}, 1 ≤ c → 2 ≤ p →
      (∀ r, Measurable (g r)) →
      iIndepFun g μ →
      (∀ (r : Fin d) (a : α r → ℝ),
        eLpNorm (fun ω ↦ a ⬝ᵥ g r ω) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (c * Real.sqrt p * ‖WithLp.toLp 2 a‖)) →
      eLpNorm (fun ω ↦ chaosForm T (fun r ↦ g r ω)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (c ^ d * p ^ ((d : ℝ) / 2) * ‖WithLp.toLp 2 T‖)
  | 0, α, _, T, g, c, p, _, hp, _, _, _ => by
    have hp0 : 0 < p := by linarith
    let idx₀ : (r : Fin 0) → α r := fun r ↦ r.elim0
    have huniq : ∀ idx : (r : Fin 0) → α r, idx = idx₀ := fun idx ↦ funext fun r ↦ r.elim0
    have hconst : (fun ω ↦ chaosForm T (fun r ↦ g r ω)) = fun _ ↦ T idx₀ := by
      funext ω
      simp only [chaosForm, piKroneckerVec_apply]
      rw [Finset.sum_eq_single idx₀ (fun b _ hb ↦ absurd (huniq b) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hnorm : ‖WithLp.toLp 2 T‖ = |T idx₀| := by
      have hsq : ‖WithLp.toLp 2 T‖ ^ 2 = (T idx₀) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single idx₀ (fun b _ hb ↦ absurd (huniq b) hb)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    rw [hconst, eLpNorm_const' (T idx₀) (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
    simp only [measure_univ, ENNReal.one_rpow, mul_one, pow_zero, Nat.cast_zero, zero_div,
      Real.rpow_zero, one_mul, hnorm, Real.eNorm_eq_ofReal_abs, le_refl]
  | d + 1, α, _, T, g, c, p, hc, hp, hmeas, hindep, hmom => by
    classical
    have hp0 : 0 < p := by linarith
    have hhalf_ge1 : 1 ≤ p / 2 := by linarith
    have hhalf_pos : 0 < p / 2 := by linarith
    -- Slice `T` along the last index `i_d : α (Fin.last d)`.
    let Tslice : α (Fin.last d) → ((r : Fin d) → α r.castSucc) → ℝ :=
      fun a idx' ↦ T ((piFinLastEquiv α).symm (a, idx'))
    let gInit : (r : Fin d) → Ω → α r.castSucc → ℝ := fun r ↦ g r.castSucc
    let W : Ω → α (Fin.last d) → ℝ :=
      fun ω a ↦ chaosForm (Tslice a) (fun r ↦ gInit r ω)
    have hS_eq : (fun ω ↦ chaosForm T (fun r ↦ g r ω)) =
        fun ω ↦ W ω ⬝ᵥ g (Fin.last d) ω := by
      funext ω
      simp only [chaosForm, dotProduct, W, Tslice, gInit]
      rw [← Equiv.sum_comp (piFinLastEquiv α).symm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx' _ ↦ ?_
      have hprod : piKroneckerVec (fun r ↦ g r ω) ((piFinLastEquiv α).symm (a, idx')) =
          piKroneckerVec (fun r : Fin d ↦ g r.castSucc ω) idx' * g (Fin.last d) ω a := by
        simp only [piKroneckerVec_apply, piFinLastEquiv, Equiv.coe_fn_symm_mk]
        rw [Fin.prod_univ_castSucc]
        simp
      rw [hprod]
      ring
    -- Independence of `W` (depends on `r.castSucc`) and `g (Fin.last d)`.
    let sInit : Finset (Fin (d + 1)) := Finset.univ.image Fin.castSucc
    let sLast : Finset (Fin (d + 1)) := {Fin.last d}
    have hdisj : Disjoint sInit sLast := by
      rw [Finset.disjoint_singleton_right]
      simp [sInit]
    have hind_fs : IndepFun (fun ω (r : sInit) ↦ g r.1 ω) (fun ω (r : sLast) ↦ g r.1 ω) μ :=
      hindep.indepFun_finset sInit sLast hdisj hmeas
    let projW : ((r : sInit) → α r.1 → ℝ) → (α (Fin.last d) → ℝ) :=
      fun f a ↦ chaosForm (Tslice a)
        (fun r ↦ f ⟨r.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)
    let projLast : ((r : sLast) → α r.1 → ℝ) → (α (Fin.last d) → ℝ) :=
      fun f ↦ f ⟨Fin.last d, Finset.mem_singleton_self _⟩
    have hprojW_meas : Measurable projW := by
      refine Measurable.of_eval fun a ↦ ?_
      simp only [projW, chaosForm, piKroneckerVec_apply]
      refine Finset.measurable_sum _ fun idx' _ ↦ ?_
      refine measurable_const.mul (Finset.measurable_prod _ fun r _ ↦ ?_)
      exact (measurable_pi_apply (idx' r)).comp (measurable_pi_apply _)
    have hprojLast_meas : Measurable projLast := measurable_pi_apply _
    have hind_Wg : IndepFun W (g (Fin.last d)) μ := by
      simpa only [projW, projLast, Function.comp_def, W, gInit] using
        hind_fs.comp hprojW_meas hprojLast_meas
    have hW_meas : Measurable W := by
      refine Measurable.of_eval fun a ↦ ?_
      simp only [W, chaosForm, piKroneckerVec_apply]
      refine Finset.measurable_sum _ fun idx' _ ↦ ?_
      refine measurable_const.mul (Finset.measurable_prod _ fun r _ ↦ ?_)
      exact (measurable_pi_apply (idx' r)).comp (hmeas r.castSucc)
    -- Step 1: Condition on `g₁, ..., g_d` via Tonelli (`eLpNorm_dotProduct_indep_le`).
    have hstep1 : eLpNorm (fun ω ↦ chaosForm T (fun r ↦ g r ω)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (c * Real.sqrt p) *
          eLpNorm (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖) (ENNReal.ofReal p) μ := by
      rw [hS_eq]
      exact eLpNorm_dotProduct_indep_le (by linarith) (by linarith) hW_meas (hmeas (Fin.last d))
        hind_Wg (hmom (Fin.last d))
    -- Step 2: Square and apply Minkowski's inequality in `L_{p/2}`.
    have hindepInit : iIndepFun gInit μ := hindep.precomp (Fin.castSucc_injective d)
    have hIH (a : α (Fin.last d)) :
        eLpNorm (fun ω ↦ W ω a) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (c ^ d * p ^ ((d : ℝ) / 2) * ‖WithLp.toLp 2 (Tslice a)‖) :=
      chaos_moment_bound (Tslice a) gInit hc hp (fun r ↦ hmeas r.castSucc) hindepInit
        (fun r ↦ hmom r.castSucc)
    have hWsq_eq : (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖ ^ 2) =
        fun ω ↦ ∑ a : α (Fin.last d), (W ω a) ^ 2 := by
      funext ω
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hmink :
        (eLpNorm (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖) (ENNReal.ofReal p) μ) ^ 2 ≤
          ENNReal.ofReal ((c ^ d * p ^ ((d : ℝ) / 2) * ‖WithLp.toLp 2 T‖) ^ 2) := by
      have hWnorm_meas : AEStronglyMeasurable (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖) μ :=
        (continuous_norm.measurable.comp
          ((WithLp.measurable_toLp 2 _).comp hW_meas)).aestronglyMeasurable
      have h2q : 2 * (p / 2) = p := by ring
      rw [← h2q, ← eLpNorm_sq_eq_eLpNorm_sq hWnorm_meas hhalf_pos, h2q, hWsq_eq]
      have htri : eLpNorm (fun ω ↦ ∑ a : α (Fin.last d), (W ω a) ^ 2) (ENNReal.ofReal (p / 2)) μ ≤
          ∑ a : α (Fin.last d), eLpNorm (fun ω ↦ (W ω a) ^ 2) (ENNReal.ofReal (p / 2)) μ := by
        have hsum_fn : (fun ω ↦ ∑ a : α (Fin.last d), (W ω a) ^ 2) =
            ∑ a : α (Fin.last d), fun ω ↦ (W ω a) ^ 2 := by
          funext ω; simp
        rw [hsum_fn]
        exact eLpNorm_sum_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hhalf_ge1)
      calc eLpNorm (fun ω ↦ ∑ a : α (Fin.last d), (W ω a) ^ 2) (ENNReal.ofReal (p / 2)) μ
          ≤ ∑ a : α (Fin.last d), eLpNorm (fun ω ↦ (W ω a) ^ 2) (ENNReal.ofReal (p / 2)) μ := htri
        _ = ∑ a : α (Fin.last d), (eLpNorm (fun ω ↦ W ω a) (ENNReal.ofReal p) μ) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            have hWa : AEStronglyMeasurable (fun ω ↦ W ω a) μ :=
              ((measurable_pi_apply a).comp hW_meas).aestronglyMeasurable
            rw [eLpNorm_sq_eq_eLpNorm_sq hWa hhalf_pos, h2q]
        _ ≤ ∑ a : α (Fin.last d),
              (ENNReal.ofReal (c ^ d * p ^ ((d : ℝ) / 2) * ‖WithLp.toLp 2 (Tslice a)‖)) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ pow_le_pow_left' (hIH a) 2
        _ = ENNReal.ofReal ((c ^ d * p ^ ((d : ℝ) / 2)) ^ 2 *
              ∑ a : α (Fin.last d), ‖WithLp.toLp 2 (Tslice a)‖ ^ 2) := by
            have hterm (a : α (Fin.last d)) :
                (ENNReal.ofReal (c ^ d * p ^ ((d : ℝ) / 2) * ‖WithLp.toLp 2 (Tslice a)‖)) ^ 2 =
                  ENNReal.ofReal ((c ^ d * p ^ ((d : ℝ) / 2)) ^ 2 *
                    ‖WithLp.toLp 2 (Tslice a)‖ ^ 2) := by
              rw [← ENNReal.ofReal_pow (by positivity), mul_pow]
            simp_rw [hterm]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.mul_sum]
        _ = ENNReal.ofReal ((c ^ d * p ^ ((d : ℝ) / 2) * ‖WithLp.toLp 2 T‖) ^ 2) := by
            have hFrob : ∑ a : α (Fin.last d), ‖WithLp.toLp 2 (Tslice a)‖ ^ 2 =
                ‖WithLp.toLp 2 T‖ ^ 2 := by
              simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Tslice]
              rw [← Fintype.sum_prod_type (f := fun p ↦ T ((piFinLastEquiv α).symm p) ^ 2)]
              exact Equiv.sum_comp (piFinLastEquiv α).symm (fun idx ↦ T idx ^ 2)
            rw [hFrob, ← mul_pow]
    have hW_bound :
        eLpNorm (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (c ^ d * p ^ ((d : ℝ) / 2) * ‖WithLp.toLp 2 T‖) := by
      have hsq : ∀ x y : ℝ≥0∞, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y hxy ↦ by
        have h := ENNReal.rpow_le_rpow hxy (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul] at h
        norm_num at h
        exact h
      refine hsq _ _ ?_
      rw [← ENNReal.ofReal_pow (by positivity)]
      exact hmink
    -- Step 3: Combine Steps 1 and 2.
    refine hstep1.trans ?_
    calc ENNReal.ofReal (c * Real.sqrt p) *
            eLpNorm (fun ω ↦ ‖WithLp.toLp 2 (W ω)‖) (ENNReal.ofReal p) μ
        ≤ ENNReal.ofReal (c * Real.sqrt p) *
            ENNReal.ofReal (c ^ d * p ^ ((d : ℝ) / 2) * ‖WithLp.toLp 2 T‖) := by
          gcongr
      _ = ENNReal.ofReal (c ^ (d + 1) * p ^ (((d + 1 : ℕ) : ℝ) / 2) * ‖WithLp.toLp 2 T‖) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp : (((d + 1 : ℕ) : ℝ) / 2) = (d : ℝ) / 2 + 1 / 2 := by push_cast; ring
          rw [pow_succ, hexp, Real.rpow_add hp0, ← Real.sqrt_eq_rpow]
          ring

/-- Specialization of **Lemma 2.4 (`lem: chaos moment`, `main.tex:870`)** to sub-Gaussian random
vectors (`HasSubgaussianPsi2Vec`). -/
theorem chaos_moment_bound_of_hasSubgaussianPsi2Vec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {α : Fin d → Type*} [∀ r, Fintype (α r)]
    (T : ((r : Fin d) → α r) → ℝ) (g : (r : Fin d) → Ω → α r → ℝ) {K p : ℝ}
    (hK : 1 ≤ K) (hp : 2 ≤ p)
    (hmeas : ∀ r, Measurable (g r))
    (hindep : iIndepFun g μ)
    (hsg : ∀ r, HasSubgaussianPsi2Vec (g r) K μ) :
    eLpNorm (fun ω ↦ chaosForm T (fun r ↦ g r ω)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (K ^ d * p ^ ((d : ℝ) / 2) * ‖WithLp.toLp 2 T‖) :=
  chaos_moment_bound T g hK hp hmeas hindep
    (fun r a ↦ eLpNorm_dotProduct_le_of_hasSubgaussianPsi2Vec (hsg r) (by linarith) a)

/-! ### 3. Upper Tail Bound for `‖Uᵀ φ‖₂²` (Proposition 2.5) -/

/-- **Proposition 2.5 (`lem: tail`, `main.tex:832`)**: for independent, isotropic, sub-Gaussian
random vectors `g₁, ..., g_d` with `ψ₂`-norm at most `K` (`K ≥ 1`), setting `C = e² K^(2d)`,
every `t ≥ 1` and every `U` with orthonormal columns satisfy
`ℙ[‖Uᵀ (g₁ ⊗ ⋯ ⊗ g_d)‖₂² > C k t] ≤ exp(-t^(1/d))`. -/
theorem proj_norm_sq_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d k : ℕ} (hd : 1 ≤ d) {α : Fin d → Type*} [∀ r, Fintype (α r)]
    (g : (r : Fin d) → Ω → α r → ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hmeas : ∀ r, Measurable (g r))
    (hindep : iIndepFun g μ)
    (hiso : ∀ r, IsIsotropicVec (g r) μ)
    (hsg : ∀ r, HasSubgaussianPsi2Vec (g r) K μ)
    (U : Matrix ((r : Fin d) → α r) (Fin k) ℝ) (hU : HasOrthonormalCols U)
    {t : ℝ} (ht : 1 ≤ t) :
    μ.real {ω | Real.exp 2 * K ^ (2 * d) * (k : ℝ) * t <
        ‖WithLp.toLp 2 (Uᵀ *ᵥ piKroneckerVec (fun r ↦ g r ω))‖ ^ 2} ≤
      Real.exp (-(t ^ ((1 : ℝ) / d))) := by
  let C : ℝ := Real.exp 2 * K ^ (2 * d)
  let W : Ω → ℝ := fun ω ↦ ‖WithLp.toLp 2 (Uᵀ *ᵥ piKroneckerVec (fun r ↦ g r ω))‖ ^ 2
  change μ.real {ω | C * (k : ℝ) * t < W ω} ≤ Real.exp (-(t ^ ((1 : ℝ) / d)))
  have hC_ge : Real.exp 2 ≤ C := by
    have hKpow : (1 : ℝ) ≤ K ^ (2 * d) := one_le_pow₀ hK
    dsimp only [C]
    nlinarith [Real.exp_pos 2]
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos 2) hC_ge
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  -- Handle `k = 0` directly: the event is empty.
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hempty : {ω | C * (0 : ℕ) * t < W ω} = ∅ := by
      ext ω
      simp [W]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hφ_meas : Measurable fun ω ↦ piKroneckerVec (fun r ↦ g r ω) := by
    refine Measurable.of_eval fun idx ↦ ?_
    simp only [piKroneckerVec_apply]
    exact Finset.measurable_prod _ fun r _ ↦ (measurable_pi_apply (idx r)).comp (hmeas r)
  have hW_meas : Measurable W := by
    have hproj_meas : Measurable fun ω ↦ Uᵀ *ᵥ piKroneckerVec (fun r ↦ g r ω) := by
      refine Measurable.of_eval fun j ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun idx _ ↦
        measurable_const.mul ((measurable_pi_apply idx).comp hφ_meas)
    exact (continuous_norm.measurable.comp
      ((WithLp.measurable_toLp 2 _).comp hproj_meas)).pow_const 2
  -- Split on whether `q = (1/2) t^(1/d) ≥ 1`, i.e., `t ≥ 2^d`.
  by_cases ht_small : t < (2 : ℝ) ^ d
  · -- For `1 ≤ t < 2^d`, Markov on `𝔼[W] = k` already gives `≤ 1 / C ≤ e⁻² < exp(-t^(1/d))`.
    have hφ_iso : IsIsotropicVec (fun ω ↦ piKroneckerVec (fun r ↦ g r ω)) μ :=
      isIsotropicVec_piKronecker g hmeas hindep hiso
    have hW_int : Integrable W μ := by
      have hz := isIsotropicVec_transpose_mulVec hφ_iso hU
      have hfun : W = fun ω ↦ ∑ j : Fin k, ((Uᵀ *ᵥ piKroneckerVec (fun r ↦ g r ω)) j) ^ 2 := by
        funext ω
        simp only [W, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [hfun]
      exact integrable_finsetSum _ fun j _ ↦ (hz.memLp j).integrable_sq
    have hW_exp : ∫ ω, W ω ∂μ = k := by
      simpa only [W, Fintype.card_fin] using integral_norm_sq_proj_eq_card hφ_iso hU
    have hmarkov : μ.real {ω | C * (k : ℝ) * t ≤ W ω} ≤ (∫ ω, W ω ∂μ) / (C * (k : ℝ) * t) :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hW_int (C * (k : ℝ) * t)
        |> fun h ↦ (le_div_iff₀' (by positivity)).mpr h
    have hmono : μ.real {ω | C * (k : ℝ) * t < W ω} ≤ μ.real {ω | C * (k : ℝ) * t ≤ W ω} :=
      measureReal_mono fun _ (hω : C * (k : ℝ) * t < W _) ↦ le_of_lt hω
    have hpow_lt : t ^ ((1 : ℝ) / d) < 2 := by
      have h2eq : ((2 : ℝ) ^ d) ^ ((1 : ℝ) / d) = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hd_pos.ne',
          Real.rpow_one]
      rw [← h2eq]
      exact Real.rpow_lt_rpow (by linarith) ht_small (by positivity)
    calc μ.real {ω | C * (k : ℝ) * t < W ω}
        ≤ (k : ℝ) / (C * (k : ℝ) * t) := (hmono.trans hmarkov).trans_eq (by rw [hW_exp])
      _ = 1 / (C * t) := by field_simp [hk_real.ne']
      _ ≤ 1 / Real.exp 2 := by
          apply one_div_le_one_div_of_le (Real.exp_pos 2)
          nlinarith [Real.exp_pos 2]
      _ = Real.exp (-2) := by rw [Real.exp_neg, inv_eq_one_div]
      _ ≤ Real.exp (-(t ^ ((1 : ℝ) / d))) := Real.exp_le_exp.mpr (by linarith)
  · -- Main regime `t ≥ 2^d`: set `q = (1/2) t^(1/d) ≥ 1`, apply Lemma 2.4 and `L_q` Minkowski.
    push Not at ht_small
    set q : ℝ := (1 / 2 : ℝ) * t ^ ((1 : ℝ) / d) with hq_def
    have h2q_eq : 2 * q = t ^ ((1 : ℝ) / d) := by rw [hq_def]; ring
    have h2q_pow : (2 * q) ^ (d : ℝ) = t := by
      rw [h2q_eq, ← Real.rpow_mul (by linarith), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hq_ge1 : 1 ≤ q := by
      have h2le : (2 : ℝ) ≤ t ^ ((1 : ℝ) / d) := by
        have h2eq : ((2 : ℝ) ^ d) ^ ((1 : ℝ) / d) = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hd_pos.ne',
            Real.rpow_one]
        rw [← h2eq]
        exact Real.rpow_le_rpow (by positivity) ht_small (by positivity)
      linarith
    have hq_pos : 0 < q := by linarith
    have h2q_ge2 : 2 ≤ 2 * q := by linarith
    -- Each coordinate `y_j = (Uᵀ φ)_j` is an order-`d` chaos with Frobenius norm `1`.
    let y : Fin k → Ω → ℝ := fun j ω ↦ (Uᵀ *ᵥ piKroneckerVec (fun r ↦ g r ω)) j
    have hy_eq (j : Fin k) :
        y j = fun ω ↦ chaosForm (fun idx ↦ U idx j) (fun r ↦ g r ω) := by
      funext ω
      simp [y, chaosForm, Matrix.mulVec, dotProduct]
    have hy_mom (j : Fin k) :
        eLpNorm (y j) (ENNReal.ofReal (2 * q)) μ ≤
          ENNReal.ofReal (K ^ d * (2 * q) ^ ((d : ℝ) / 2)) := by
      rw [hy_eq j]
      have hnorm_col : ‖WithLp.toLp 2 (fun idx ↦ U idx j)‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 (fun idx ↦ U idx j)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa only [Real.norm_eq_abs, sq_abs] using hU.col_norm_sq j
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun idx ↦ U idx j))]
      simpa only [hnorm_col, mul_one] using
        chaos_moment_bound_of_hasSubgaussianPsi2Vec (fun idx ↦ U idx j) g hK h2q_ge2
          hmeas hindep hsg
    have hy_meas (j : Fin k) : Measurable (y j) := by
      simp only [y, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun idx _ ↦
        measurable_const.mul ((measurable_pi_apply idx).comp hφ_meas)
    -- Apply Minkowski's inequality in `L_q` to `W = ∑ j, y_j^2`.
    have hW_sum : W = fun ω ↦ ∑ j : Fin k, (y j ω) ^ 2 := by
      funext ω
      simp [W, y, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hW_Lq :
        eLpNorm W (ENNReal.ofReal q) μ ≤ ENNReal.ofReal ((k : ℝ) * K ^ (2 * d) * t) := by
      rw [hW_sum]
      have htri : eLpNorm (fun ω ↦ ∑ j : Fin k, (y j ω) ^ 2) (ENNReal.ofReal q) μ ≤
          ∑ j : Fin k, eLpNorm (fun ω ↦ (y j ω) ^ 2) (ENNReal.ofReal q) μ := by
        have hsum_fn : (fun ω ↦ ∑ j : Fin k, (y j ω) ^ 2) = ∑ j : Fin k, fun ω ↦ (y j ω) ^ 2 := by
          funext ω; simp
        rw [hsum_fn]
        exact eLpNorm_sum_le
          (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq_ge1)
      calc eLpNorm (fun ω ↦ ∑ j : Fin k, (y j ω) ^ 2) (ENNReal.ofReal q) μ
          ≤ ∑ j : Fin k, eLpNorm (fun ω ↦ (y j ω) ^ 2) (ENNReal.ofReal q) μ := htri
        _ = ∑ j : Fin k, (eLpNorm (y j) (ENNReal.ofReal (2 * q)) μ) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦
              eLpNorm_sq_eq_eLpNorm_sq (hy_meas j).aestronglyMeasurable hq_pos
        _ ≤ ∑ _j : Fin k, (ENNReal.ofReal (K ^ d * (2 * q) ^ ((d : ℝ) / 2))) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left' (hy_mom j) 2
        _ = ENNReal.ofReal ((k : ℝ) * (K ^ d * (2 * q) ^ ((d : ℝ) / 2)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = ENNReal.ofReal ((k : ℝ) * K ^ (2 * d) * t) := by
            congr 1
            rw [mul_pow, ← pow_mul, mul_comm d 2,
              show ((2 * q) ^ ((d : ℝ) / 2)) ^ 2 = (2 * q) ^ (d : ℝ) by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
                ring_nf,
              h2q_pow]
            ring
    -- Extract the `q`-th moment `∫⁻ W^q` and apply Markov's inequality.
    have hW_moment :
        ∫⁻ ω, ‖W ω‖ₑ ^ q ∂μ ≤ ENNReal.ofReal (((k : ℝ) * K ^ (2 * d) * t) ^ q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top hW_meas.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le] at hW_Lq
      have hpow := ENNReal.rpow_le_rpow hW_Lq hq_pos.le
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le] at hpow
      exact hpow
    have hthresh_pos : 0 < (C * (k : ℝ) * t) ^ q := Real.rpow_pos_of_pos (by positivity) q
    have hsub : {ω | C * (k : ℝ) * t < W ω} ⊆
        {ω | ENNReal.ofReal ((C * (k : ℝ) * t) ^ q) ≤ ‖W ω‖ₑ ^ q} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hW_nn : 0 ≤ W ω := sq_nonneg _
      rw [Real.eNorm_eq_ofReal hW_nn, ENNReal.ofReal_rpow_of_nonneg hW_nn hq_pos.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hω.le hq_pos.le)
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
      ((hW_meas.eNorm.pow_const q).aemeasurable (μ := μ))
      (ENNReal.ofReal ((C * (k : ℝ) * t) ^ q))
    have hmeas_le :
        μ {ω | C * (k : ℝ) * t < W ω} ≤ ENNReal.ofReal (Real.exp (-(t ^ ((1 : ℝ) / d)))) := by
      have h1 : ENNReal.ofReal ((C * (k : ℝ) * t) ^ q) * μ {ω | C * (k : ℝ) * t < W ω} ≤
          ENNReal.ofReal (((k : ℝ) * K ^ (2 * d) * t) ^ q) :=
        (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hW_moment)
      have hne0 : ENNReal.ofReal ((C * (k : ℝ) * t) ^ q) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hthresh_pos).ne'
      have h2 : μ {ω | C * (k : ℝ) * t < W ω} ≤
          ENNReal.ofReal (((k : ℝ) * K ^ (2 * d) * t) ^ q) /
            ENNReal.ofReal ((C * (k : ℝ) * t) ^ q) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
          (by rwa [mul_comm])
      refine h2.trans_eq ?_
      rw [← ENNReal.ofReal_div_of_pos hthresh_pos]
      congr 1
      rw [← Real.div_rpow (by positivity) (by positivity)]
      have hratio : ((k : ℝ) * K ^ (2 * d) * t) / (C * (k : ℝ) * t) = Real.exp (-2) := by
        dsimp only [C]
        rw [Real.exp_neg]
        field_simp [hk_real.ne', (Real.exp_pos 2).ne', (pow_pos (by linarith : (0 : ℝ) < K) _).ne',
          (by linarith : t ≠ 0)]
      rw [hratio, ← Real.exp_mul, show (-2 : ℝ) * q = -(2 * q) by ring, h2q_eq]
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_pos _).le)

end Papers.arxiv_2608_28094
