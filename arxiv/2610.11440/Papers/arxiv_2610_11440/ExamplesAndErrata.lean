module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Dixit, Pankaj Gautam, Sorin-Mihai
   Grad, "Inertial parameterized Douglas-Rachford for generalized DC programming problems",
   arXiv:2610.11440, https://arxiv.org/abs/2610.11440. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11440.InertialDRDC
public import Papers.arxiv_2610_11440.ParametrizedDRDC

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Concrete Instances, Non-Vacuity Witnesses, and Section 3 Counterexample

This module instantiates the generalized DC framework and algorithms on the real Hilbert space `ℝ`:
1. **Joint satisfiability (non-vacuity)**: a non-degenerate `1`-strongly convex quadratic GDCP
   instance `φ(x) = g(x) = x^2 / 2`, `h(x) = 0`, `β = 1`, `x₀ = 2`, `x₁ = 1` jointly satisfies all
   hypotheses of `idrdc_convergence` and `pdrdc_convergence`.
2. **Remark 1 non-uniqueness under quadratic shift**: shifting `φ` and `g` to `1`-strongly convex
   quadratics while setting `h(x) = x^2` yields `Ω_GDCP = ℝ`, illustrating Remark 1 (`\label{re1}`).
3. **Section 3 Theorem 1 counterexample**: on the `1`-strongly convex quadratic GDCP
   instance with `L = 1 > 0`, `κ_n = 1 / (4 * (n + 2)^2) ∈ (0, 2)`, `θ_n = 1 / 4 ∈ (0, 1)`,
   `β = 1`, `x₀ = x₁ = 1`, every hypothesis of Algorithm 1 and Theorem 1 holds—including
   `∑_{n=0}^∞ κ_n (2 - κ_n) < ∞` and `∑_{n=0}^∞ ‖x_{n+1} - x_n‖^2 < ∞`—yet
   `Ω_GDCP = Γ_1 = {0}` while `x_n ≥ 1 / 2` and `y_n ≥ 1 / 4` for all `n`, refuting weak
   convergence of `{x_n}` to `Γ_β` and strong convergence of `{y_n}` to `Ω_GDCP`.

## Main declarations

- `Papers.arxiv_2610_11440.quadHalf`: quadratic convex potential `x ↦ (x ^ 2 / 2 : EReal)` on `ℝ`.
- `Papers.arxiv_2610_11440.idrdc_convergence_nonvacuous`: joint satisfiability witness for
  `idrdc_convergence`.
- `Papers.arxiv_2610_11440.pdrdc_convergence_nonvacuous`: joint satisfiability witness for
  `pdrdc_convergence`.
- `Papers.arxiv_2610_11440.remark1_nonunique_omegaGDCP_quad_shift`: non-uniqueness of `Ω_GDCP`
  under the quadratic shift of Remark 1.
- `Papers.arxiv_2610_11440.section3_theorem1_summable_kappa_counterexample`: genuine-carrier
  counterexample to Theorem 1 under `∑ κ_n (2 - κ_n) < ∞`.

## Source correspondence

Read against `sn-article.tex` (`arXiv:2610.11440`):
- Remark 1 (`\label{re1}`, `sn-article.tex:281-285`):
  `remark1_nonunique_omegaGDCP_quad_shift`.
- Section 3 Theorem 1 (`sn-article.tex:376-379`):
  `idrdc_convergence_nonvacuous`, `section3_theorem1_summable_kappa_counterexample`.
- Section 4 Theorem 3 (`sn-article.tex:755-759`):
  `pdrdc_convergence_nonvacuous`.
-/

@[expose] public section

namespace Papers.arxiv_2610_11440

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### Quadratic model potential `x ↦ x^2 / 2` on `ℝ` -/

section QuadraticModel

/-- Convex quadratic potential `x ↦ (x ^ 2 / 2 : EReal)` on `ℝ`. -/
noncomputable def quadHalf (x : ℝ) : EReal :=
  ((x ^ 2 / 2 : ℝ) : EReal)

theorem quadHalf_isProperPotential : VariationalAnalysis.IsProperPotential quadHalf :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, by simp [quadHalf]⟩⟩

theorem quadHalf_lowerSemicontinuous : LowerSemicontinuous quadHalf :=
  EReal.continuous_coe_iff.mpr (by fun_prop) |>.lowerSemicontinuous

theorem quadHalf_isStronglyConvexWith : VariationalAnalysis.IsStronglyConvexWith 1 quadHalf := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, quadHalf, Real.norm_eq_abs, sq_abs] at hx hy ⊢
  have hsub : ∀ z : ℝ,
      ((z ^ 2 / 2 : ℝ) : EReal) - ((1 / 2 * z ^ 2 : ℝ) : EReal) = (0 : EReal) := fun z ↦ by
    rw [← EReal.coe_sub]
    congr 1
    ring
  rw [hsub] at hx hy ⊢
  rw [EReal.coe_nonneg] at hx hy ⊢
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  nlinarith

theorem mem_subdifferential_quadHalf_iff {x v : ℝ} :
    v ∈ TauCeti.subdifferential (innerₗ ℝ) quadHalf x ↔ v = x := by
  have hconv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2 / 2) := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
    have ht_eq : t = 1 - s := by linarith
    subst ht_eq
    simp only [smul_eq_mul]
    have hsq :
        s * (a ^ 2 / 2) + (1 - s) * (b ^ 2 / 2) - (s * a + (1 - s) * b) ^ 2 / 2 =
          s * (1 - s) * (a - b) ^ 2 / 2 := by
      ring
    have hnonneg : 0 ≤ s * (1 - s) * (a - b) ^ 2 / 2 := by
      positivity
    linarith
  have hderiv : HasFDerivAt (fun z : ℝ ↦ z ^ 2 / 2) (innerSL ℝ x) x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    exact hasGradientAt_iff_hasFDerivAt.mp h1.hasGradientAt
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt (g := fun z ↦ z) hconv hderiv

theorem proximalOp_quadHalf_one (u : ℝ) :
    VariationalAnalysis.proximalOp quadHalf (Real.toNNReal 1) u = u / 2 := by
  have hconv : Convex ℝ {q : ℝ × ℝ | quadHalf q.1 ≤ q.2} :=
    quadHalf_isStronglyConvexWith.convex_epigraph zero_le_one
  have hτ : (0 : ℝ≥0) < Real.toNNReal 1 := Real.toNNReal_pos.mpr zero_lt_one
  symm
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    quadHalf_isProperPotential hconv quadHalf_lowerSemicontinuous hτ,
    Real.coe_toNNReal 1 zero_le_one, inv_one, one_smul, mem_subdifferential_quadHalf_iff]
  ring

theorem proximalOp_quadHalf_std (u : ℝ) :
    VariationalAnalysis.proximalOp quadHalf 1 u = u / 2 := by
  simpa using proximalOp_quadHalf_one u

theorem gradient_zero_eq : gradient (0 : ℝ → ℝ) = 0 := by
  ext x
  exact (hasGradientAt_const x (0 : ℝ)).gradient

theorem hasLipschitzGrad_zero :
    TauCeti.HasLipschitzGrad 0 (0 : ℝ → ℝ) (gradient (0 : ℝ → ℝ)) :=
  ⟨le_rfl, fun x ↦ by
      rw [gradient_zero_eq, Pi.zero_apply]
      exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_const x (0 : ℝ)),
    fun x y ↦ by simp [gradient_zero_eq]⟩

theorem hasLipschitzGrad_one_zero :
    TauCeti.HasLipschitzGrad 1 (0 : ℝ → ℝ) (gradient (0 : ℝ → ℝ)) :=
  ⟨zero_le_one, fun x ↦ by
      rw [gradient_zero_eq, Pi.zero_apply]
      exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_const x (0 : ℝ)),
    fun x y ↦ by simp [gradient_zero_eq]⟩

theorem omegaGDCP_quadHalf_eq : omegaGDCP quadHalf quadHalf (0 : ℝ → ℝ) = {0} := by
  ext w
  simp only [mem_omegaGDCP_iff, mem_subdifferential_quadHalf_iff, gradient_zero_eq, Pi.zero_apply,
    sub_zero, exists_eq_left, mem_singleton_iff]
  constructor <;> intro h <;> linarith

theorem gammaSet_quadHalf_one_eq : gammaSet quadHalf quadHalf (0 : ℝ → ℝ) 1 = {0} := by
  ext x
  simp only [mem_gammaSet_iff, omegaGDCP_quadHalf_eq, mem_singleton_iff, exists_eq_left,
    proximalOp_quadHalf_one, gradient_zero_eq, Pi.zero_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, _⟩
    linarith
  · rintro rfl
    norm_num

/-! ### Non-vacuity witnesses for `idrdc_convergence` and `pdrdc_convergence` -/

/-- Joint satisfiability witness showing that all hypotheses of `idrdc_convergence` hold
simultaneously on a non-trivial `1`-strongly convex quadratic GDCP instance on `ℝ`. -/
theorem idrdc_convergence_nonvacuous :
    let φ := quadHalf
    let g := quadHalf
    let h : ℝ → ℝ := 0
    let θ : ℕ → ℝ := fun _ ↦ 0
    let κ : ℕ → ℝ := fun _ ↦ 1
    let x := idrdcX φ g h 1 θ κ 2 1
    let u := idrdcU φ g h 1 θ κ 2 1
    let y := idrdcY φ g h 1 θ κ 2 1
    let z := idrdcZ φ g h 1 θ κ 2 1
    VariationalAnalysis.IsProperPotential φ ∧
    LowerSemicontinuous φ ∧
    VariationalAnalysis.IsStronglyConvexWith 1 φ ∧
    VariationalAnalysis.IsProperPotential g ∧
    LowerSemicontinuous g ∧
    VariationalAnalysis.IsStronglyConvexWith 1 g ∧
    TauCeti.HasLipschitzGrad 0 h (gradient h) ∧
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) / 2 < 1 ∧ (0 : ℝ) < 1 ∧
    (omegaGDCP φ g h).Nonempty ∧
    (0 : ℝ) < 1 ∧ (∀ n, (1 : ℝ) ≤ κ n) ∧ (∀ n, κ n < 2) ∧
    (∀ n, (0 : ℝ) ≤ θ n) ∧ (∃ θ_bar < (1 : ℝ), ∀ n, θ n ≤ θ_bar) ∧
    IsIDRDCSeq φ g h 1 θ κ x u y z ∧
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) := by
  dsimp only
  have hx_formula : ∀ n : ℕ, idrdcX quadHalf quadHalf 0 1 (fun _ ↦ 0) (fun _ ↦ 1) 2 1 (n + 1) =
      (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [idrdcX_succ_succ, idrdcZ_apply, idrdcY_apply, idrdcU_apply, add_zero,
        proximalOp_quadHalf_one, gradient_zero_eq, Pi.zero_apply, smul_eq_mul, one_mul, ih]
      ring
  have hsum : Summable (fun n ↦
      ‖idrdcX quadHalf quadHalf 0 1 (fun _ ↦ 0) (fun _ ↦ 1) 2 1 (n + 1) -
        idrdcX quadHalf quadHalf 0 1 (fun _ ↦ 0) (fun _ ↦ 1) 2 1 n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 4)
    cases n with
    | zero =>
      simp only [zero_add, idrdcX_one, idrdcX_zero, Real.norm_eq_abs, sq_abs]
      norm_num
    | succ k =>
      rw [hx_formula (k + 1), hx_formula k, Real.norm_eq_abs, sq_abs]
      have hpow : (((1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k) ^ 2) =
          (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
        have : (1 / 2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ k = -((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) := by
          ring
        rw [this, neg_sq, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      have hgeom : 4 * (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) ^ k := by
        rw [pow_succ']
        ring
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
  refine ⟨quadHalf_isProperPotential, quadHalf_lowerSemicontinuous, quadHalf_isStronglyConvexWith,
    quadHalf_isProperPotential, quadHalf_lowerSemicontinuous, quadHalf_isStronglyConvexWith,
    hasLipschitzGrad_zero, le_rfl, by norm_num, zero_lt_one,
    ⟨0, by simp [omegaGDCP_quadHalf_eq]⟩, zero_lt_one, fun _ ↦ le_rfl, fun _ ↦ by norm_num,
    fun _ ↦ le_rfl, ⟨0, zero_lt_one, fun _ ↦ le_rfl⟩,
    isIDRDCSeq_idrdcSeq quadHalf quadHalf 0 1 (fun _ ↦ 0) (fun _ ↦ 1) 2 1, hsum⟩

/-- Joint satisfiability witness showing that all hypotheses of `pdrdc_convergence` hold
simultaneously on a non-trivial `1`-strongly convex quadratic GDCP instance on `ℝ` (`α = 3/2`). -/
theorem pdrdc_convergence_nonvacuous :
    let φ := quadHalf
    let g := quadHalf
    let h : ℝ → ℝ := 0
    let θ : ℕ → ℝ := fun _ ↦ 0
    let x := pdrdcX (3 / 2) φ g h θ 2 1
    let u := pdrdcU (3 / 2) φ g h θ 2 1
    let y := pdrdcY (3 / 2) φ g h θ 2 1
    let z := pdrdcZ (3 / 2) φ g h θ 2 1
    VariationalAnalysis.IsProperPotential φ ∧
    LowerSemicontinuous φ ∧
    VariationalAnalysis.IsStronglyConvexWith 1 φ ∧
    VariationalAnalysis.IsProperPotential g ∧
    LowerSemicontinuous g ∧
    VariationalAnalysis.IsStronglyConvexWith 1 g ∧
    TauCeti.HasLipschitzGrad 0 h (gradient h) ∧
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) / 2 < 1 ∧
    (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧
    (omegaPDRDC (3 / 2) φ g h).Nonempty ∧
    (∀ n, (0 : ℝ) ≤ θ n) ∧ (∃ θ_bar < (1 : ℝ), ∀ n, θ n ≤ θ_bar) ∧
    IsPDRDCSeq (3 / 2) φ g h θ x u y z ∧
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) := by
  dsimp only
  have hseq := isPDRDCSeq_pdrdcSeq (3 / 2 : ℝ) quadHalf quadHalf 0 (fun _ ↦ 0) 2 1
  have hx0 : pdrdcX (3 / 2) quadHalf quadHalf 0 (fun _ ↦ 0) 2 1 0 = 2 := rfl
  have hx1 : pdrdcX (3 / 2) quadHalf quadHalf 0 (fun _ ↦ 0) 2 1 1 = 1 := rfl
  have hx_step : ∀ n : ℕ,
      pdrdcX (3 / 2) quadHalf quadHalf 0 (fun _ ↦ 0) 2 1 (n + 2) =
        (3 / 8 : ℝ) * pdrdcX (3 / 2) quadHalf quadHalf 0 (fun _ ↦ 0) 2 1 (n + 1) := by
    intro n
    obtain ⟨hu, hy, hz, hx⟩ := hseq n
    rw [hx, hz, hy, hu]
    simp only [add_zero, gradient_zero_eq, Pi.zero_apply, proximalOp_quadHalf_std, smul_eq_mul]
    ring
  have hx_formula : ∀ n : ℕ,
      pdrdcX (3 / 2) quadHalf quadHalf 0 (fun _ ↦ 0) 2 1 (n + 1) = (3 / 8 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact hx1
    | succ k ih =>
      rw [hx_step k, ih]
      ring
  have hsum : Summable (fun n ↦
      ‖pdrdcX (3 / 2) quadHalf quadHalf 0 (fun _ ↦ 0) 2 1 (n + 1) -
        pdrdcX (3 / 2) quadHalf quadHalf 0 (fun _ ↦ 0) 2 1 n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (9 / 64 : ℝ) < 1)).mul_left 4)
    cases n with
    | zero =>
      rw [hx1, hx0]
      norm_num
    | succ k =>
      rw [hx_formula (k + 1), hx_formula k, Real.norm_eq_abs, sq_abs]
      have hpow : (((3 / 8 : ℝ) ^ (k + 1) - (3 / 8 : ℝ) ^ k) ^ 2) =
          (25 / 64 : ℝ) * (9 / 64 : ℝ) ^ k := by
        have : (3 / 8 : ℝ) ^ (k + 1) - (3 / 8 : ℝ) ^ k =
            -((5 / 8 : ℝ) * (3 / 8 : ℝ) ^ k) := by
          ring
        rw [this, neg_sq, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num
      have hgeom : 4 * (9 / 64 : ℝ) ^ (k + 1) = (9 / 16 : ℝ) * (9 / 64 : ℝ) ^ k := by
        rw [pow_succ']
        ring
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 64) k]
  refine ⟨quadHalf_isProperPotential, quadHalf_lowerSemicontinuous, quadHalf_isStronglyConvexWith,
    quadHalf_isProperPotential, quadHalf_lowerSemicontinuous, quadHalf_isStronglyConvexWith,
    hasLipschitzGrad_zero, le_rfl, by norm_num, by norm_num, by norm_num,
    ⟨0, by simp only [mem_omegaPDRDC_iff, mem_subdifferential_quadHalf_iff, gradient_zero_eq,
      Pi.zero_apply, exists_eq_left]; norm_num⟩,
    fun _ ↦ le_rfl, ⟨0, zero_lt_one, fun _ ↦ le_rfl⟩, hseq, hsum⟩

/-! ### Remark 1 non-uniqueness under the quadratic shift trick -/

/-- **Remark 1 (`\label{re1}`)**: adding `(ρ / 2) ‖x‖^2` to `φ` and `g` and `ρ ‖x‖^2` to `h` makes
`φ` and `g` `ρ`-strongly convex while keeping the objective `φ(x) + g(x) - h(x)` unchanged; hence
`Ω_GDCP` need not be a singleton (`0, 1 ∈ Ω_GDCP` with `0 ≠ 1`). -/
theorem remark1_nonunique_omegaGDCP_quad_shift :
    let h : ℝ → ℝ := fun x ↦ x ^ 2
    VariationalAnalysis.IsStronglyConvexWith 1 quadHalf ∧
    (0 : ℝ) ∈ omegaGDCP quadHalf quadHalf h ∧
    (1 : ℝ) ∈ omegaGDCP quadHalf quadHalf h ∧
    (0 : ℝ) ≠ 1 := by
  dsimp only
  have hgrad : ∀ x : ℝ, gradient (fun z : ℝ ↦ z ^ 2) x = 2 * x := by
    intro x
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact h1.hasGradientAt.gradient
  refine ⟨quadHalf_isStronglyConvexWith, ?_, ?_, zero_ne_one⟩
  · simp only [mem_omegaGDCP_iff, mem_subdifferential_quadHalf_iff, hgrad, exists_eq_left]
    ring
  · simp only [mem_omegaGDCP_iff, mem_subdifferential_quadHalf_iff, hgrad, exists_eq_left]
    ring

/-! ### Genuine-carrier counterexample to the Section 3 Theorem 1 relaxation condition -/

/-- **Counterexample to Section 3 Theorem 1 (`sn-article.tex:376-379`)**:
On `H = ℝ` with `1`-strongly convex `φ(x) = g(x) = x^2 / 2`, `h(x) = 0` (`L = 1 > 0`,
`ρ = 1 > L / 2`), `β = 1`, `θ_n = 1 / 4 ∈ (0, 1)`, `κ_n = 1 / (4 * (n + 2)^2) ∈ (0, 2)`,
and `x₀ = x₁ = 1`, every hypothesis of Algorithm 1 and Theorem 1 holds—including
`∑_{n=0}^∞ κ_n (2 - κ_n) < ∞` and `∑_{n=0}^∞ ‖x_{n+1} - x_n‖^2 < ∞`—yet
`Ω_GDCP = Γ_1 = {0}` while `x_n ≥ 1 / 2` and `y_n ≥ 1 / 4` for every `n : ℕ`. -/
theorem section3_theorem1_summable_kappa_counterexample :
    let φ := quadHalf
    let g := quadHalf
    let h : ℝ → ℝ := 0
    let θ : ℕ → ℝ := fun _ ↦ 1 / 4
    let κ : ℕ → ℝ := fun n ↦ 1 / (4 * (n + 2 : ℝ) ^ 2)
    let x := idrdcX φ g h 1 θ κ 1 1
    let u := idrdcU φ g h 1 θ κ 1 1
    let y := idrdcY φ g h 1 θ κ 1 1
    let z := idrdcZ φ g h 1 θ κ 1 1
    VariationalAnalysis.IsStronglyConvexWith 1 φ ∧
    VariationalAnalysis.IsStronglyConvexWith 1 g ∧
    TauCeti.HasLipschitzGrad 1 h (gradient h) ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) / 2 < 1 ∧ (0 : ℝ) < 1 ∧
    (omegaGDCP φ g h).Nonempty ∧
    (∀ n, 0 < κ n ∧ κ n < 2) ∧
    (∀ n, 0 < θ n ∧ θ n < 1) ∧
    (∃ θ_bar < (1 : ℝ), ∀ n, θ n ≤ θ_bar) ∧
    IsIDRDCSeq φ g h 1 θ κ x u y z ∧
    Summable (fun n ↦ κ n * (2 - κ n)) ∧
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) ∧
    (∀ n, 1 / 2 ≤ x n) ∧
    (∀ n, 1 / 4 ≤ y n) ∧
    (∀ w ∈ gammaSet φ g h 1, ¬Tendsto (fun n ↦ toWeakSpace ℝ ℝ (x n)) atTop
      (𝓝 (toWeakSpace ℝ ℝ w))) ∧
    (∀ w ∈ omegaGDCP φ g h, ¬Tendsto y atTop (𝓝 w)) := by
  dsimp only
  set θ : ℕ → ℝ := fun _ ↦ 1 / 4
  set κ : ℕ → ℝ := fun n ↦ 1 / (4 * (n + 2 : ℝ) ^ 2)
  set x := idrdcX quadHalf quadHalf 0 1 θ κ 1 1
  set u := idrdcU quadHalf quadHalf 0 1 θ κ 1 1
  set y := idrdcY quadHalf quadHalf 0 1 θ κ 1 1
  set z := idrdcZ quadHalf quadHalf 0 1 θ κ 1 1
  have hκ_bounds : ∀ n, 0 < κ n ∧ κ n < 2 := by
    intro n
    have hm : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨by positivity, ?_⟩
    have hm2 : (16 : ℝ) ≤ 4 * (n + 2 : ℝ) ^ 2 := by nlinarith
    have hle : κ n ≤ 1 / 16 := by
      dsimp only [κ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hx_rec : ∀ n : ℕ, x (n + 2) = (1 - κ n / 2) * u n := by
    intro n
    have hy_eq : y n = u n / 2 := by
      simp only [y, idrdcY_apply, proximalOp_quadHalf_one]
      rfl
    have hz_eq : z n = 0 := by
      simp only [z, idrdcZ_apply, gradient_zero_eq, Pi.zero_apply, smul_zero, add_zero,
        proximalOp_quadHalf_one]
      change (2 • y n - u n) / 2 = 0
      rw [hy_eq, smul_eq_mul]
      ring
    have hx_eq : x (n + 2) = u n + κ n • (z n - y n) := idrdcX_succ_succ _ _ _ _ _ _ _ _ n
    rw [hx_eq, hz_eq, hy_eq, smul_eq_mul]
    ring
  let d : ℕ → ℝ := fun n ↦ x n - x (n + 1)
  have hd_zero : d 0 = 0 := by
    dsimp only [d]
    have hx0 : x 0 = 1 := idrdcX_zero _ _ _ _ _ _ _ _
    have hx1 : x 1 = 1 := idrdcX_one _ _ _ _ _ _ _ _
    rw [hx0, hx1, sub_self]
  have hx_telescope : ∀ n : ℕ, x n = 1 - ∑ k ∈ Finset.range n, d k := by
    intro n
    induction n with
    | zero =>
      simp [x, idrdcX_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ← ih]
      dsimp only [d]
      ring
  have hsum_inv_sq_le : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, 1 / ((k + 2 : ℝ) ^ 2) ≤ 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hterm : 1 / ((k + 2 : ℝ) ^ 2) ≤ 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := by
        have hdiff : (1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ)) - 1 / ((k + 2 : ℝ) ^ 2) =
            1 / ((k + 1 : ℝ) * (k + 2 : ℝ) ^ 2) := by
          field_simp
          ring
        have hpos : 0 ≤ 1 / ((k + 1 : ℝ) * (k + 2 : ℝ) ^ 2) := by positivity
        linarith
      push_cast at ih ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      linarith
  have hsum_κ_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, κ k ≤ 1 / 4 := by
    intro N
    have hrew : ∑ k ∈ Finset.range N, κ k =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, 1 / ((k + 2 : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [κ]
      simp only [one_div, mul_inv]
    rw [hrew]
    have hnonneg : (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by positivity
    linarith [hsum_inv_sq_le N]
  have hmain : ∀ n : ℕ,
      (∀ k ≤ n, 0 ≤ d k) ∧
      (∀ k < n, d (k + 1) ≤ κ k / 2 + (1 / 4) * d k) ∧
      x (n + 1) ≤ 1 ∧
      ∑ k ∈ Finset.range (n + 1), d k ≤ 1 / 6 := by
    intro n
    induction n with
    | zero =>
      have hx1 : x 1 = 1 := idrdcX_one _ _ _ _ _ _ _ _
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ absurd hk (Nat.not_lt_zero k), ?_, ?_⟩
      · obtain rfl : k = 0 := Nat.le_zero.mp hk
        exact hd_zero.ge
      · rw [hx1]
      · simp [hd_zero]
    | succ m ih =>
      obtain ⟨hd_nonneg_m, hd_step_m, hx_le_m, hsum_m⟩ := ih
      have hdm_le : d m ≤ 1 / 6 :=
        (Finset.single_le_sum
          (fun k hk ↦ hd_nonneg_m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hsum_m
      have hxm1_ge : 5 / 6 ≤ x (m + 1) := by
        rw [hx_telescope (m + 1)]
        linarith
      have hum_eq : u m = x (m + 1) - (1 / 4 : ℝ) * d m := by
        simp only [u, idrdcU_apply, θ, smul_eq_mul, d]
        ring
      have hum_ge : 0 ≤ u m := by linarith
      have hum_le : u m ≤ 1 := by
        have hdm_nonneg : 0 ≤ d m := hd_nonneg_m m (le_refl m)
        linarith
      have hfac_nonneg : 0 ≤ 1 - κ m / 2 := by linarith [(hκ_bounds m).2]
      have hfac_le : 1 - κ m / 2 ≤ 1 := by linarith [(hκ_bounds m).1]
      have hx_m2_le : x (m + 2) ≤ 1 := by
        rw [hx_rec m]
        calc (1 - κ m / 2) * u m ≤ 1 * 1 := mul_le_mul hfac_le hum_le hum_ge zero_le_one
          _ = 1 := one_mul 1
      have hdm1_eq : d (m + 1) = (κ m / 2) * x (m + 1) + (1 - κ m / 2) * (1 / 4) * d m := by
        dsimp only [d]
        rw [hx_rec m, hum_eq]
        ring
      have hdm1_nonneg : 0 ≤ d (m + 1) := by
        rw [hdm1_eq]
        have h1 : 0 ≤ (κ m / 2) * x (m + 1) :=
          mul_nonneg (div_nonneg (hκ_bounds m).1.le zero_le_two) (by linarith)
        have h2 : 0 ≤ (1 - κ m / 2) * (1 / 4) * d m :=
          mul_nonneg (mul_nonneg hfac_nonneg (by norm_num)) (hd_nonneg_m m (le_refl m))
        linarith
      have hdm1_le : d (m + 1) ≤ κ m / 2 + (1 / 4) * d m := by
        rw [hdm1_eq]
        have h1 : (κ m / 2) * x (m + 1) ≤ κ m / 2 :=
          mul_le_of_le_one_right (div_nonneg (hκ_bounds m).1.le zero_le_two) hx_le_m
        have h2 : (1 - κ m / 2) * (1 / 4) * d m ≤ (1 / 4) * d m := by
          have h2' : (1 - κ m / 2) * ((1 / 4) * d m) ≤ 1 * ((1 / 4) * d m) :=
            mul_le_mul_of_nonneg_right hfac_le
              (mul_nonneg (by norm_num) (hd_nonneg_m m (le_refl m)))
          linarith
        linarith
      have hsum_m1 : ∑ k ∈ Finset.range (m + 2), d k ≤ 1 / 6 := by
        rw [Finset.sum_range_succ', hd_zero, add_zero]
        have hle_sum : ∑ k ∈ Finset.range (m + 1), d (k + 1) ≤
            ∑ k ∈ Finset.range (m + 1), (κ k / 2 + (1 / 4) * d k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with hlt | rfl
          · exact hd_step_m k hlt
          · exact hdm1_le
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hle_sum
        have hκ_half : ∑ k ∈ Finset.range (m + 1), κ k / 2 ≤ 1 / 8 := by
          have hrew : ∑ k ∈ Finset.range (m + 1), κ k / 2 =
              (1 / 2 : ℝ) * ∑ k ∈ Finset.range (m + 1), κ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hrew]
          linarith [hsum_κ_le (m + 1)]
        linarith
      refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, hx_m2_le, hsum_m1⟩
      · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact hd_nonneg_m k (Nat.lt_succ_iff.mp hlt)
        · exact hdm1_nonneg
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact hd_step_m k hlt
        · exact hdm1_le
  have hx_ge_half : ∀ n : ℕ, 1 / 2 ≤ x n := by
    intro n
    cases n with
    | zero =>
      have hx0 : x 0 = 1 := idrdcX_zero _ _ _ _ _ _ _ _
      rw [hx0]
      norm_num
    | succ k =>
      rw [hx_telescope (k + 1)]
      linarith [(hmain k).2.2.2]
  have hy_ge_quarter : ∀ n : ℕ, 1 / 4 ≤ y n := by
    intro n
    have hy_eq : y n = (x (n + 1) - (1 / 4 : ℝ) * d n) / 2 := by
      simp only [y, idrdcY_apply, idrdcU_apply, θ, proximalOp_quadHalf_one, smul_eq_mul, d]
      ring
    have hdn_le : d n ≤ 1 / 6 :=
      (Finset.single_le_sum
        (fun k hk ↦ (hmain n).1 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hmain n).2.2.2
    have hxn1_ge : 5 / 6 ≤ x (n + 1) := by
      rw [hx_telescope (n + 1)]
      linarith [(hmain n).2.2.2]
    rw [hy_eq]
    linarith
  have hinv_sq_sum : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℝ) ^ 2)) := by
    have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr one_lt_two
    have hshift : Summable (fun n : ℕ ↦ (((n + 2 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 2).mpr hbase
    refine hshift.congr fun n ↦ ?_
    simp [one_div]
  have hκ_sum : Summable (fun n ↦ κ n * (2 - κ n)) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hκ_bounds n).1.le (by linarith [(hκ_bounds n).2]))
      (fun n ↦ ?_) hinv_sq_sum
    have hle2 : 2 - κ n ≤ 2 := by linarith [(hκ_bounds n).1]
    have h2κ : 2 * κ n ≤ 1 / ((n + 2 : ℝ) ^ 2) := by
      dsimp only [κ]
      have hpos : (0 : ℝ) < (n + 2 : ℝ) ^ 2 := by positivity
      linarith [show 2 * (1 / (4 * (n + 2 : ℝ) ^ 2)) =
        (1 / 2) * (1 / ((n + 2 : ℝ) ^ 2)) by simp only [one_div, mul_inv]; ring,
        show (1 / ((n + 2 : ℝ) ^ 2)) > 0 by positivity]
    nlinarith [(hκ_bounds n).1.le]
  have hd_nonneg : ∀ n : ℕ, 0 ≤ d n := fun n ↦ (hmain n).1 n (le_refl n)
  have hd_sum : Summable d := by
    refine summable_of_sum_range_le hd_nonneg (c := 1 / 6) fun N ↦ ?_
    cases N with
    | zero => norm_num
    | succ m => exact (hmain m).2.2.2
  have hx_diff_sum : Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hd_sum
    have hdn_le_one : d n ≤ 1 := by
      have hdn_le : d n ≤ 1 / 6 :=
        (Finset.single_le_sum
          (fun k hk ↦ (hmain n).1 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hmain n).2.2.2
      linarith
    rw [Real.norm_eq_abs, sq_abs]
    have hsq : (x (n + 1) - x n) ^ 2 = (d n) ^ 2 := by
      dsimp only [d]
      ring
    rw [hsq]
    nlinarith [hd_nonneg n]
  refine ⟨quadHalf_isStronglyConvexWith, quadHalf_isStronglyConvexWith, hasLipschitzGrad_one_zero,
    zero_lt_one, by norm_num, zero_lt_one, ⟨0, by simp [omegaGDCP_quadHalf_eq]⟩, hκ_bounds,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, fun _ ↦ le_rfl⟩,
    isIDRDCSeq_idrdcSeq quadHalf quadHalf 0 1 θ κ 1 1,
    hκ_sum, hx_diff_sum, hx_ge_half, hy_ge_quarter, ?_, ?_⟩
  · intro w hw hlim
    rw [gammaSet_quadHalf_one_eq, mem_singleton_iff] at hw
    subst hw
    have heval : Tendsto (fun n ↦ (ContinuousLinearMap.id ℝ ℝ) (x n)) atTop
        (𝓝 ((ContinuousLinearMap.id ℝ ℝ) (0 : ℝ))) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (ContinuousLinearMap.id ℝ ℝ)
    simp only [ContinuousLinearMap.id_apply] at heval
    have hge : 1 / 2 ≤ (0 : ℝ) := ge_of_tendsto' heval hx_ge_half
    linarith
  · intro w hw hlim
    rw [omegaGDCP_quadHalf_eq, mem_singleton_iff] at hw
    subst hw
    have hge : 1 / 4 ≤ (0 : ℝ) := ge_of_tendsto' hlim hy_ge_quarter
    linarith

end QuadraticModel

end Papers.arxiv_2610_11440
