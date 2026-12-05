module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25569.DiscreteFieldMaps
public import Papers.arxiv_2610_25569.FullOrderImex

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Benchmark Test Problem, Error Measures, and Operator Diagnostics

Formalization of Section 5 (: ,
, and , lines 628–901) of
Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model for the High-Field
Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`).

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Benchmark discretization parameters and parameter domain**:
  `testDt`, `testDt_def`, `testDt_pos`, `testFinalTime`,
  `testFinalTime_def`, `testFinalTime_pos`, `testNumSteps`,
  `testNumSteps_def`, `testNumSteps_pos`, `testChebyshevDegree`,
  `testChebyshevDegree_def`, `testBeamTemp`, `testBeamTemp_def`,
  `testBeamTemp_pos`, `testParamDomain`, `testParamDomain_def`,
  `mem_testParamDomain_iff`, `testDt_mul_testNumSteps`,
  `testParamPairs_mem_testParamDomain`.
- **Initial density, neutralizing background charge, and initial kinetic data**:
  `testInitialRho`, `testInitialRho_def`, `testInitialRho_apply`,
  `testInitialRho_pos`, `testBackgroundEta`, `testBackgroundEta_def`,
  `testBackgroundEta_apply`, `testBackgroundEta_pos`, `testRhoBumpIntegral`,
  `testRhoBumpIntegral_def`, `testRhoBumpIntegral_pos`, `testEtaBumpIntegral`,
  `testEtaBumpIntegral_def`, `testEtaBumpIntegral_pos`, `testNeutralityConst`,
  `testNeutralityConst_def`, `testNeutralityConst_pos`,
  `integral_testInitialRho_sub_testBackgroundEta_eq`,
  `integral_testInitialRho_sub_testBackgroundEta_eq_zero`,
  `integral_testInitialRho_sub_testBackgroundEta_eq_zero_iff`,
  `existsUnique_testNeutralityConst`, `testInitialDist`, `testInitialDist_def`,
  `testInitialDist_apply`, `testInitialDist_pos`, `integrable_testInitialDist`,
  `velMomentCont_testInitialDist_eq`, `testInitialFluctuation`,
  `testInitialFluctuation_def`, `testInitialFluctuation_apply`,
  `integrable_testInitialFluctuation`,
  `testInitialDist_eq_shiftedMaxwellian_add_fluctuation`,
  `velMomentCont_testInitialFluctuation_eq_zero`.
- **Space-time and final-time relative error measures**:
  `relSpaceTimeErrX`, `relSpaceTimeErrX_def`, `relSpaceTimeErrX_nonneg`,
  `relSpaceTimeErrX_self`, `relSpaceTimeErrX_eq_zero_iff`, `relSpaceTimeErrXV`,
  `relSpaceTimeErrXV_def`, `relSpaceTimeErrXV_nonneg`, `relSpaceTimeErrXV_self`,
  `relSpaceTimeErrXV_eq_zero_iff`, `finalRelErrX`, `finalRelErrX_def`,
  `finalRelErrX_nonneg`, `finalRelErrX_self`, `finalRelErrX_eq_zero_iff`,
  `finalRelErrXV`, `finalRelErrXV_def`, `finalRelErrXV_nonneg`,
  `finalRelErrXV_self`, `finalRelErrXV_eq_zero_iff`.
- **POD projection space-time error and nested subspace monotonicity**:
  `podProjSpaceTimeErr`, `podProjSpaceTimeErr_def`, `podProjSpaceTimeErr_nonneg`,
  `podProjSpaceTimeErr_eq_relSpaceTimeErrXV`, `podProjSpaceTimeErr_eq_zero_iff`,
  `podProjSpaceTimeErr_le_one`, `isDiscreteOrthonormal_of_nested`,
  `xvNorm_sub_podProj_le_nested`, `podProjSpaceTimeErr_antitone_nested`,
  `podProjSpaceTimeErr_antitone_podBasisGrid`.
- **Chebyshev field-map diagnostics**:
  `chebyshevFieldMapErr`, `chebyshevFieldMapErr_def`,
  `chebyshevFieldMapErr_nonneg`, `chebyshevFieldMapErr_self`,
  `chebyshevFieldMapErr_eq_zero_iff`, `chebyshevFieldMapErr_le_norm`,
  `chebyshevFieldMapErr_le_of_pointwise_mul`, `chebyshevFieldMapErr_le_of_pointwise`,
  `chebyshevFieldMapErr_H0PlusApprox_le`, `chebyshevFieldMapErr_H0MinusApprox_le`,
  `chebyshevFieldMapErr_H1GridApprox_le`, `chebyshevFieldMapErr_H2GridApprox_le`,
  `chebyshevFieldMapErr_H2GridApprox_le_of_isDiscreteOrthonormal`,
  `chebyshevFieldMapErr_dEH2GridApprox_le`.
- **Concrete benchmark witness**: `paperTestGrid_benchmark_witness`.

## Source correspondence

Coverage of `main_final.tex` (Section 5, lines 628–901):
-  (lines 633–706):
  - Benchmark discretization constants (`\Delta t = 10^{-4}`, `T = 0.1`, `N_T = 1000`, `K = 6`,
    `T_b = 0.05`, `\Theta_{\mathrm{num}}`), initial density `\rho^0`, background charge `\eta`,
    unique neutrality constant `C_\eta`, two-stream initial distribution `f^0_{v_b}`, and
    microscopic fluctuation `(f^0_{v_b} - M^0) / \varepsilon` (matching
     and ): `testDt`,
    `testChebyshevDegree`, `testBeamTemp`, `testParamDomain`,
    `testDt_mul_testNumSteps`, `testInitialRho`, `testBackgroundEta`,
    `testNeutralityConst`, `existsUnique_testNeutralityConst`, `testInitialDist`,
    `velMomentCont_testInitialDist_eq`, `testInitialFluctuation`, and
    `velMomentCont_testInitialFluctuation_eq_zero`.
  - Space-time relative errors `e_{\mathrm{st}}(u)`, final-time relative errors, and POD projection
    space-time error `e_{\mathrm{proj},\mu}^{(r)}`: `relSpaceTimeErrX`,
    `relSpaceTimeErrXV`, `finalRelErrX`, `finalRelErrXV`, and
    `podProjSpaceTimeErr`.
-  and  (lines 708–820):
  - Test parameter membership in `\Theta_{\mathrm{num}}`: `testParamPairs_mem_testParamDomain`.
  - Monotonicity of `e_{\mathrm{proj},\mu}^{(r)}` along nested leading POD subspaces:
    `podProjSpaceTimeErr_antitone_nested` and `podProjSpaceTimeErr_antitone_podBasisGrid`.
-  (lines 842–870):
  - Chebyshev field-map diagnostic error `e_H^{(K)}(\mathbf{E}^n)` and `O(\rho^{-K})` spectral
    bounds for `H_0^\pm`, `H_{1,i}`, `H_{2,i}`, and `\partial_E H_{2,i}`:
    `chebyshevFieldMapErr`, `chebyshevFieldMapErr_H0PlusApprox_le`,
    `chebyshevFieldMapErr_H0MinusApprox_le`, `chebyshevFieldMapErr_H1GridApprox_le`,
    `chebyshevFieldMapErr_H2GridApprox_le`, and
    `chebyshevFieldMapErr_dEH2GridApprox_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open Filter MeasureTheory PaperLib
open scoped BigOperators Interval Matrix

/-! ### 1. Benchmark Parameters, Initial Data, and Neutrality Constant -/

section BenchmarkParameters

/-- Benchmark time step size $\Delta t = 10^{-4}$. -/
noncomputable def testDt : ℝ := (10 : ℝ)⁻¹ ^ 4

/-- Definitional formula for `testDt`. -/
theorem testDt_def : testDt = (10 : ℝ)⁻¹ ^ 4 := rfl

/-- Strict positivity of `testDt`. -/
theorem testDt_pos : 0 < testDt := by rw [testDt_def]; positivity

/-- Benchmark final time $T = 0.1$. -/
noncomputable def testFinalTime : ℝ := (10 : ℝ)⁻¹

/-- Definitional formula for `testFinalTime`. -/
theorem testFinalTime_def : testFinalTime = (10 : ℝ)⁻¹ := rfl

/-- Strict positivity of `testFinalTime`. -/
theorem testFinalTime_pos : 0 < testFinalTime := by rw [testFinalTime_def]; positivity

/-- Benchmark number of time steps $N_T = T / \Delta t = 1000$. -/
def testNumSteps : ℕ := 1000

/-- Definitional formula for `testNumSteps`. -/
theorem testNumSteps_def : testNumSteps = 1000 := rfl

/-- Strict positivity of `testNumSteps`. -/
theorem testNumSteps_pos : 0 < testNumSteps := by rw [testNumSteps_def]; decide

/-- Benchmark Chebyshev polynomial degree $K = 6$. -/
def testChebyshevDegree : ℕ := 6

/-- Definitional formula for `testChebyshevDegree`. -/
theorem testChebyshevDegree_def : testChebyshevDegree = 6 := rfl

/-- Benchmark beam temperature $T_b = 0.05 = 1 / 20$. -/
noncomputable def testBeamTemp : ℝ := (20 : ℝ)⁻¹

/-- Definitional formula for `testBeamTemp`. -/
theorem testBeamTemp_def : testBeamTemp = (20 : ℝ)⁻¹ := rfl

/-- Strict positivity of `testBeamTemp`. -/
theorem testBeamTemp_pos : 0 < testBeamTemp := by rw [testBeamTemp_def]; positivity

/-- Numerical parameter domain $\Theta_{\mathrm{num}} = [10^{-6}, 1.5] \times [1.1, 1.9]$ for
$(\varepsilon, v_b)$. -/
noncomputable def testParamDomain : Set (ℝ × ℝ) :=
  Set.Icc ((10 : ℝ)⁻¹ ^ 6) (3 / 2) ×ˢ Set.Icc (11 / 10) (19 / 10)

/-- Definitional formula for `testParamDomain`. -/
theorem testParamDomain_def :
    testParamDomain = Set.Icc ((10 : ℝ)⁻¹ ^ 6) (3 / 2) ×ˢ Set.Icc (11 / 10) (19 / 10) := rfl

/-- Membership characterization for `testParamDomain`. -/
@[simp, grind =]
theorem mem_testParamDomain_iff (μ : ℝ × ℝ) :
    μ ∈ testParamDomain ↔
      ((10 : ℝ)⁻¹ ^ 6 ≤ μ.1 ∧ μ.1 ≤ 3 / 2) ∧ (11 / 10 ≤ μ.2 ∧ μ.2 ≤ 19 / 10) := by
  rw [testParamDomain_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

/-- Consistency identity $\Delta t \cdot N_T = T$ for the benchmark time discretization. -/
theorem testDt_mul_testNumSteps : testDt * (testNumSteps : ℝ) = testFinalTime := by
  rw [testDt_def, testNumSteps_def, testFinalTime_def]
  norm_num

/-- All benchmark test stiffnesses $\varepsilon \in \{1, 10^{-2}, 10^{-4}, 10^{-6}\}$ and beam
velocities $v_b \in \{1.2, 1.4, 1.5, 1.6, 1.8\}$ lie in `testParamDomain`. -/
theorem testParamPairs_mem_testParamDomain :
    ∀ ε ∈ ({(1 : ℝ), (10 : ℝ)⁻¹ ^ 2, (10 : ℝ)⁻¹ ^ 4, (10 : ℝ)⁻¹ ^ 6} : Set ℝ),
      ∀ vb ∈ ({12 / 10, 14 / 10, 15 / 10, 16 / 10, 18 / 10} : Set ℝ),
        (ε, vb) ∈ testParamDomain := by
  intro ε hε vb hvb
  rw [mem_testParamDomain_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hε hvb
  rcases hε with rfl | rfl | rfl | rfl <;>
    rcases hvb with rfl | rfl | rfl | rfl | rfl <;> norm_num

end BenchmarkParameters

section InitialDataAndNeutrality

/-- Benchmark initial spatial density $\rho^0(x) = 0.3 + \exp(-(x - 0.3)^2 / 0.01)$. -/
noncomputable def testInitialRho (x : ℝ) : ℝ :=
  3 / 10 + Real.exp (-((x - 3 / 10) ^ 2) / (1 / 100))

/-- Definitional formula for `testInitialRho`. -/
theorem testInitialRho_def :
    testInitialRho = fun x : ℝ ↦ 3 / 10 + Real.exp (-((x - 3 / 10) ^ 2) / (1 / 100)) := rfl

/-- Pointwise evaluation formula for `testInitialRho`. -/
@[simp, grind =]
theorem testInitialRho_apply (x : ℝ) :
    testInitialRho x = 3 / 10 + Real.exp (-((x - 3 / 10) ^ 2) / (1 / 100)) := rfl

/-- Strict positivity of `testInitialRho` everywhere on `ℝ`. -/
theorem testInitialRho_pos (x : ℝ) : 0 < testInitialRho x := by
  rw [testInitialRho_apply]; positivity

/-- Benchmark background ion density $\eta(x) = 0.3 + C \exp(-(x - 0.6)^2 / 0.01)$ parameterized
by the normalizing constant $C$. -/
noncomputable def testBackgroundEta (C x : ℝ) : ℝ :=
  3 / 10 + C * Real.exp (-((x - 3 / 5) ^ 2) / (1 / 100))

/-- Definitional formula for `testBackgroundEta`. -/
theorem testBackgroundEta_def (C : ℝ) :
    testBackgroundEta C =
      fun x : ℝ ↦ 3 / 10 + C * Real.exp (-((x - 3 / 5) ^ 2) / (1 / 100)) := rfl

/-- Pointwise evaluation formula for `testBackgroundEta`. -/
@[simp, grind =]
theorem testBackgroundEta_apply (C x : ℝ) :
    testBackgroundEta C x = 3 / 10 + C * Real.exp (-((x - 3 / 5) ^ 2) / (1 / 100)) := rfl

/-- Strict positivity of `testBackgroundEta C x` whenever `0 ≤ C`. -/
theorem testBackgroundEta_pos {C : ℝ} (hC : 0 ≤ C) (x : ℝ) : 0 < testBackgroundEta C x := by
  rw [testBackgroundEta_apply]
  have hterm : 0 ≤ C * Real.exp (-((x - 3 / 5) ^ 2) / (1 / 100)) :=
    mul_nonneg hC (Real.exp_pos _).le
  linarith

/-- Spatial integral $\int_0^1 \exp(-(x - 0.3)^2 / 0.01)\,dx$ of the Gaussian bump in
`testInitialRho`. -/
noncomputable def testRhoBumpIntegral : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp (-((x - 3 / 10) ^ 2) / (1 / 100))

/-- Definitional formula for `testRhoBumpIntegral`. -/
theorem testRhoBumpIntegral_def :
    testRhoBumpIntegral = ∫ x in (0 : ℝ)..1, Real.exp (-((x - 3 / 10) ^ 2) / (1 / 100)) := rfl

/-- Spatial integral $\int_0^1 \exp(-(x - 0.6)^2 / 0.01)\,dx$ of the Gaussian bump in
`testBackgroundEta`. -/
noncomputable def testEtaBumpIntegral : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp (-((x - 3 / 5) ^ 2) / (1 / 100))

/-- Definitional formula for `testEtaBumpIntegral`. -/
theorem testEtaBumpIntegral_def :
    testEtaBumpIntegral = ∫ x in (0 : ℝ)..1, Real.exp (-((x - 3 / 5) ^ 2) / (1 / 100)) := rfl

private lemma continuous_exp_bump (c : ℝ) :
    Continuous (fun x : ℝ ↦ Real.exp (-((x - c) ^ 2) / (1 / 100))) := by
  fun_prop

private lemma integral_exp_bump_pos (c : ℝ) :
    0 < ∫ x in (0 : ℝ)..1, Real.exp (-((x - c) ^ 2) / (1 / 100)) :=
  intervalIntegral.integral_pos (by norm_num) (continuous_exp_bump c).continuousOn
    (fun x _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩

/-- Strict positivity of `testRhoBumpIntegral`. -/
theorem testRhoBumpIntegral_pos : 0 < testRhoBumpIntegral := by
  rw [testRhoBumpIntegral_def]; exact integral_exp_bump_pos (3 / 10)

/-- Strict positivity of `testEtaBumpIntegral`. -/
theorem testEtaBumpIntegral_pos : 0 < testEtaBumpIntegral := by
  rw [testEtaBumpIntegral_def]; exact integral_exp_bump_pos (3 / 5)

/-- Unique neutrality constant $C_\eta$ enforcing $\int_0^1 (\rho^0(x) - \eta(x))\,dx = 0$. -/
noncomputable def testNeutralityConst : ℝ :=
  testRhoBumpIntegral / testEtaBumpIntegral

/-- Definitional formula for `testNeutralityConst`. -/
theorem testNeutralityConst_def :
    testNeutralityConst = testRhoBumpIntegral / testEtaBumpIntegral := rfl

/-- Strict positivity of `testNeutralityConst`. -/
theorem testNeutralityConst_pos : 0 < testNeutralityConst := by
  rw [testNeutralityConst_def]
  exact div_pos testRhoBumpIntegral_pos testEtaBumpIntegral_pos

/-- Exact closed-form evaluation of the net spatial charge integral
$\int_0^1 (\rho^0(x) - \eta(x))\,dx$ as a function of `C`. -/
theorem integral_testInitialRho_sub_testBackgroundEta_eq (C : ℝ) :
    ∫ x in (0 : ℝ)..1, (testInitialRho x - testBackgroundEta C x) =
      testRhoBumpIntegral - C * testEtaBumpIntegral := by
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-((x - 3 / 10) ^ 2) / (1 / 100)))
      volume 0 1 :=
    (continuous_exp_bump (3 / 10)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-((x - 3 / 5) ^ 2) / (1 / 100)))
      volume 0 1 :=
    (continuous_exp_bump (3 / 5)).intervalIntegrable 0 1
  have hpt : (fun x : ℝ ↦ testInitialRho x - testBackgroundEta C x) =
      fun x : ℝ ↦ Real.exp (-((x - 3 / 10) ^ 2) / (1 / 100)) -
        C * Real.exp (-((x - 3 / 5) ^ 2) / (1 / 100)) := by
    ext x; rw [testInitialRho_apply, testBackgroundEta_apply]; ring
  rw [hpt, intervalIntegral.integral_sub hi1 (hi2.const_mul C),
    intervalIntegral.integral_const_mul, ← testRhoBumpIntegral_def, ← testEtaBumpIntegral_def]

/-- Characterization of charge neutrality: $\int_0^1 (\rho^0(x) - \eta(x))\,dx = 0$ iff
$C = C_\eta$. -/
theorem integral_testInitialRho_sub_testBackgroundEta_eq_zero_iff (C : ℝ) :
    (∫ x in (0 : ℝ)..1, (testInitialRho x - testBackgroundEta C x)) = 0 ↔
      C = testNeutralityConst := by
  rw [integral_testInitialRho_sub_testBackgroundEta_eq, testNeutralityConst_def, sub_eq_zero,
    eq_div_iff testEtaBumpIntegral_pos.ne', eq_comm]

/-- Global charge neutrality at `C = testNeutralityConst`. -/
theorem integral_testInitialRho_sub_testBackgroundEta_eq_zero :
    ∫ x in (0 : ℝ)..1, (testInitialRho x - testBackgroundEta testNeutralityConst x) = 0 :=
  (integral_testInitialRho_sub_testBackgroundEta_eq_zero_iff testNeutralityConst).mpr rfl

/-- Unique existence of the neutrality constant $C_\eta$ satisfying
$\int_0^1 (\rho^0(x) - \eta(x))\,dx = 0$ (with unique witness `testNeutralityConst`). -/
theorem existsUnique_testNeutralityConst :
    ∃! C : ℝ, ∫ x in (0 : ℝ)..1, (testInitialRho x - testBackgroundEta C x) = 0 :=
  ⟨testNeutralityConst, integral_testInitialRho_sub_testBackgroundEta_eq_zero,
    fun C hC ↦ (integral_testInitialRho_sub_testBackgroundEta_eq_zero_iff C).mp hC⟩

/-- Benchmark two-stream initial distribution
$f^0_{v_b}(x, v) = \frac{\rho^0(x)}{(1 + \sqrt{T_b})\sqrt{2\pi}}
(\exp(-v^2 / 2) + \exp(-(v - v_b)^2 / (2 T_b)))$. -/
noncomputable def testInitialDist (vb x v : ℝ) : ℝ :=
  (testInitialRho x / ((1 + Real.sqrt testBeamTemp) * Real.sqrt (2 * Real.pi))) *
    (Real.exp (-(v ^ 2) / 2) + Real.exp (-((v - vb) ^ 2) / (2 * testBeamTemp)))

/-- Definitional formula for `testInitialDist`. -/
theorem testInitialDist_def (vb x : ℝ) :
    testInitialDist vb x = fun v : ℝ ↦
      (testInitialRho x / ((1 + Real.sqrt testBeamTemp) * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-(v ^ 2) / 2) + Real.exp (-((v - vb) ^ 2) / (2 * testBeamTemp))) := rfl

/-- Pointwise evaluation formula for `testInitialDist`. -/
@[simp, grind =]
theorem testInitialDist_apply (vb x v : ℝ) :
    testInitialDist vb x v =
      (testInitialRho x / ((1 + Real.sqrt testBeamTemp) * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-(v ^ 2) / 2) + Real.exp (-((v - vb) ^ 2) / (2 * testBeamTemp))) := rfl

/-- Strict positivity of `testInitialDist` everywhere on phase space. -/
theorem testInitialDist_pos (vb x v : ℝ) : 0 < testInitialDist vb x v := by
  rw [testInitialDist_apply]
  have hrho : 0 < testInitialRho x := testInitialRho_pos x
  have hden : 0 < (1 + Real.sqrt testBeamTemp) * Real.sqrt (2 * Real.pi) := by positivity
  have hsum : 0 < Real.exp (-(v ^ 2) / 2) + Real.exp (-((v - vb) ^ 2) / (2 * testBeamTemp)) := by
    positivity
  exact mul_pos (div_pos hrho hden) hsum

private lemma integrable_std_half_gauss :
    Integrable (fun v : ℝ ↦ Real.exp (-(v ^ 2) / 2)) volume := by
  refine (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).congr
    (ae_of_all volume fun v ↦ ?_)
  dsimp only; ring_nf

private lemma integrable_beam_gauss (vb : ℝ) :
    Integrable (fun v : ℝ ↦ Real.exp (-((v - vb) ^ 2) / (2 * testBeamTemp))) volume := by
  have hb : 0 < 1 / (2 * testBeamTemp) := div_pos zero_lt_one (mul_pos two_pos testBeamTemp_pos)
  refine ((integrable_exp_neg_mul_sq hb).comp_sub_right vb).congr
    (ae_of_all volume fun v ↦ ?_)
  dsimp only; ring_nf

/-- Integrability of `testInitialDist vb x` over velocity `ℝ`. -/
theorem integrable_testInitialDist (vb x : ℝ) : Integrable (testInitialDist vb x) volume := by
  rw [testInitialDist_def]
  exact (integrable_std_half_gauss.add (integrable_beam_gauss vb)).const_mul _

/-- Exact zeroth velocity moment of the benchmark initial distribution:
$\langle f^0_{v_b}(x, \cdot) \rangle_v = \rho^0(x)$. -/
@[simp, grind =]
theorem velMomentCont_testInitialDist_eq (vb x : ℝ) :
    velMomentCont (testInitialDist vb x) = testInitialRho x := by
  have hTb : 0 < testBeamTemp := testBeamTemp_pos
  have hdenom_pos : 0 < (1 + Real.sqrt testBeamTemp) * Real.sqrt (2 * Real.pi) := by
    positivity
  have hint1 : ∫ v : ℝ, Real.exp (-(v ^ 2) / 2) = Real.sqrt (2 * Real.pi) := by
    have h := integral_gaussian (1 / 2 : ℝ)
    rw [show (fun v : ℝ ↦ Real.exp (-(v ^ 2) / 2)) =
        fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v ^ 2) from funext fun v ↦ by ring_nf]
    rw [h, div_div_eq_mul_div, div_one, mul_comm Real.pi 2]
  have hint2 : ∫ v : ℝ, Real.exp (-((v - vb) ^ 2) / (2 * testBeamTemp)) =
      Real.sqrt testBeamTemp * Real.sqrt (2 * Real.pi) := by
    have h := integral_gaussian (1 / (2 * testBeamTemp))
    rw [show (fun v : ℝ ↦ Real.exp (-((v - vb) ^ 2) / (2 * testBeamTemp))) =
        fun v : ℝ ↦ Real.exp (-(1 / (2 * testBeamTemp)) * (v - vb) ^ 2) from
        funext fun v ↦ by ring_nf]
    rw [integral_sub_right_eq_self (fun w : ℝ ↦ Real.exp (-(1 / (2 * testBeamTemp)) * w ^ 2)) vb,
      h, div_div_eq_mul_div, div_one,
      show Real.pi * (2 * testBeamTemp) = testBeamTemp * (2 * Real.pi) by ring,
      Real.sqrt_mul hTb.le]
  rw [velMomentCont_def, testInitialDist_def, integral_const_mul,
    integral_add integrable_std_half_gauss (integrable_beam_gauss vb), hint1, hint2]
  have hsum : Real.sqrt (2 * Real.pi) + Real.sqrt testBeamTemp * Real.sqrt (2 * Real.pi) =
      (1 + Real.sqrt testBeamTemp) * Real.sqrt (2 * Real.pi) := by ring
  rw [hsum, div_mul_cancel₀ _ hdenom_pos.ne']

/-- Benchmark initial microscopic fluctuation
$g^0_{\varepsilon, v_b}(x, v) = (f^0_{v_b}(x, v) - M(\rho^0(x), E^0(x), v)) / \varepsilon$. -/
noncomputable def testInitialFluctuation (ε vb : ℝ) (E0 : ℝ → ℝ) (x v : ℝ) : ℝ :=
  (testInitialDist vb x v - shiftedMaxwellian (testInitialRho x) (E0 x) v) / ε

/-- Definitional formula for `testInitialFluctuation`. -/
theorem testInitialFluctuation_def (ε vb : ℝ) (E0 : ℝ → ℝ) (x : ℝ) :
    testInitialFluctuation ε vb E0 x = fun v : ℝ ↦
      (testInitialDist vb x v - shiftedMaxwellian (testInitialRho x) (E0 x) v) / ε := rfl

/-- Pointwise evaluation formula for `testInitialFluctuation`. -/
@[simp, grind =]
theorem testInitialFluctuation_apply (ε vb : ℝ) (E0 : ℝ → ℝ) (x v : ℝ) :
    testInitialFluctuation ε vb E0 x v =
      (testInitialDist vb x v - shiftedMaxwellian (testInitialRho x) (E0 x) v) / ε := rfl

/-- Integrability of `testInitialFluctuation ε vb E0 x` over velocity `ℝ`. -/
theorem integrable_testInitialFluctuation (ε vb : ℝ) (E0 : ℝ → ℝ) (x : ℝ) :
    Integrable (testInitialFluctuation ε vb E0 x) volume := by
  rw [testInitialFluctuation_def]
  exact ((integrable_testInitialDist vb x).sub
    (integrable_shiftedMaxwellian (testInitialRho x) (E0 x))).div_const ε

/-- Exact micro--macro splitting identity for the benchmark initial data when `ε ≠ 0`:
$f^0_{v_b}(x, v) = M(\rho^0(x), E^0(x), v) + \varepsilon\,g^0_{\varepsilon, v_b}(x, v)$. -/
theorem testInitialDist_eq_shiftedMaxwellian_add_fluctuation {ε : ℝ} (hε : ε ≠ 0) (vb : ℝ)
    (E0 : ℝ → ℝ) (x v : ℝ) :
    testInitialDist vb x v =
      shiftedMaxwellian (testInitialRho x) (E0 x) v +
        ε * testInitialFluctuation ε vb E0 x v := by
  rw [testInitialFluctuation_apply]
  field_simp [hε]
  ring

/-- Exact zero velocity moment of the benchmark initial fluctuation whenever `ε ≠ 0`:
$\langle g^0_{\varepsilon, v_b}(x, \cdot) \rangle_v = 0$. -/
theorem velMomentCont_testInitialFluctuation_eq_zero {ε : ℝ} (hε : ε ≠ 0) (vb : ℝ)
    (E0 : ℝ → ℝ) (x : ℝ) :
    velMomentCont (testInitialFluctuation ε vb E0 x) = 0 := by
  have hfun : testInitialDist vb x = fun v : ℝ ↦
      shiftedMaxwellian (testInitialRho x) (E0 x) v +
        ε * testInitialFluctuation ε vb E0 x v :=
    funext (testInitialDist_eq_shiftedMaxwellian_add_fluctuation hε vb E0 x)
  have hmom := congrArg velMomentCont hfun
  rw [velMomentCont_testInitialDist_eq,
    velMomentCont_add (integrable_shiftedMaxwellian (testInitialRho x) (E0 x))
      ((integrable_testInitialFluctuation ε vb E0 x).const_mul ε),
    velMomentCont_shiftedMaxwellian, velMomentCont_smul] at hmom
  have hmul : ε * velMomentCont (testInitialFluctuation ε vb E0 x) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hε

end InitialDataAndNeutrality

/-! ### 2. Relative Space-Time and Final-Time Error Measures -/

section ErrorMeasures

private lemma xNorm_nonneg (G : PhaseSpaceGrid) (u : Fin G.nx → ℝ) : 0 ≤ xNorm G u := by
  rw [xNorm_apply]; exact Real.sqrt_nonneg _

private lemma xNorm_eq_zero_iff (G : PhaseSpaceGrid) (u : Fin G.nx → ℝ) :
    xNorm G u = 0 ↔ u = 0 := by
  rw [xNorm_eq_qNorm, Matrix.qNorm_eq_zero_iff (xWeightMatrix_posDef G)]

private lemma xvNorm_nonneg (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    0 ≤ xvNorm G z := by
  rw [xvNorm_apply]; exact Real.sqrt_nonneg _

private lemma xvNorm_neg (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNorm G (-z) = xvNorm G z := by
  simp only [xvNorm_apply, dotProduct, Pi.neg_apply, neg_mul_neg]

private lemma xvNorm_eq_zero_iff (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNorm G z = 0 ↔ z = 0 := by
  rw [xvNorm_eq_qNorm, Matrix.qNorm_eq_zero_iff (xvWeightMatrix_posDef G)]

private lemma xvNorm_sq_eq_xvInner (G : PhaseSpaceGrid) (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNorm G z ^ 2 = xvInner G z z := by
  have hdp : 0 ≤ dotProduct z z := by
    rw [dotProduct]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [xvNorm_apply, Real.sq_sqrt (mul_nonneg (mul_pos G.dx_pos G.dv_pos).le hdp), ← xvInner_apply]

private lemma sqrt_sum_div_sum_eq_zero_iff {ι : Type*} (s : Finset ι) {dt : ℝ} (hdt : 0 < dt)
    {num normF : ι → ℝ} (hden : 0 < ∑ n ∈ s, dt * normF n ^ 2) :
    Real.sqrt ((∑ n ∈ s, dt * num n ^ 2) / (∑ n ∈ s, dt * normF n ^ 2)) = 0 ↔
      ∀ n ∈ s, num n = 0 := by
  have hnum_nn : 0 ≤ ∑ n ∈ s, dt * num n ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg hdt.le (sq_nonneg _)
  rw [Real.sqrt_eq_zero (div_nonneg hnum_nn hden.le), div_eq_zero_iff,
    or_iff_left hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ mul_nonneg hdt.le (sq_nonneg _)]
  refine forall₂_congr fun n _ ↦ ?_
  rw [mul_eq_zero, or_iff_right hdt.ne', sq_eq_zero_iff]

/-- Relative space--time discrete $L^2_x$ trajectory error (, lines
679–688):
$\left( \frac{\sum_{n=1}^{N_T} \Delta t \|u^n_{\mathrm{ROM}} - u^n_{\mathrm{FOM}}\|_{\Delta x}^2}
{\sum_{n=1}^{N_T} \Delta t \|u^n_{\mathrm{FOM}}\|_{\Delta x}^2} \right)^{1/2}$. -/
noncomputable def relSpaceTimeErrX (G : PhaseSpaceGrid) (dt : ℝ) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx → ℝ) : ℝ :=
  Real.sqrt
    ((∑ n ∈ Finset.Icc 1 nT, dt * xNorm G (uRom n - uFom n) ^ 2) /
      (∑ n ∈ Finset.Icc 1 nT, dt * xNorm G (uFom n) ^ 2))

/-- Definitional formula for `relSpaceTimeErrX`. -/
theorem relSpaceTimeErrX_def (G : PhaseSpaceGrid) (dt : ℝ) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx → ℝ) :
    relSpaceTimeErrX G dt nT uRom uFom =
      Real.sqrt
        ((∑ n ∈ Finset.Icc 1 nT, dt * xNorm G (uRom n - uFom n) ^ 2) /
          (∑ n ∈ Finset.Icc 1 nT, dt * xNorm G (uFom n) ^ 2)) := rfl

/-- Nonnegativity of `relSpaceTimeErrX`. -/
theorem relSpaceTimeErrX_nonneg (G : PhaseSpaceGrid) (dt : ℝ) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx → ℝ) : 0 ≤ relSpaceTimeErrX G dt nT uRom uFom := by
  rw [relSpaceTimeErrX_def]; exact Real.sqrt_nonneg _

/-- Self-error vanishing `relSpaceTimeErrX G dt nT u u = 0`. -/
@[simp]
theorem relSpaceTimeErrX_self (G : PhaseSpaceGrid) (dt : ℝ) (nT : ℕ) (u : ℕ → Fin G.nx → ℝ) :
    relSpaceTimeErrX G dt nT u u = 0 := by
  rw [relSpaceTimeErrX_def]
  simp [xNorm_apply]

/-- Under `0 < dt` and positive reference space-time norm squared, `relSpaceTimeErrX`
vanishes iff the two trajectories coincide on every time level $n \in \{1, \dots, N_T\}$. -/
theorem relSpaceTimeErrX_eq_zero_iff (G : PhaseSpaceGrid) {dt : ℝ} (hdt : 0 < dt) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx → ℝ)
    (hden : 0 < ∑ n ∈ Finset.Icc 1 nT, dt * xNorm G (uFom n) ^ 2) :
    relSpaceTimeErrX G dt nT uRom uFom = 0 ↔
      ∀ n ∈ Finset.Icc 1 nT, uRom n = uFom n := by
  rw [relSpaceTimeErrX_def, sqrt_sum_div_sum_eq_zero_iff _ hdt hden]
  refine forall₂_congr fun n _ ↦ ?_
  rw [xNorm_eq_zero_iff, sub_eq_zero]

/-- Relative space--time discrete $L^2_{x,v}$ trajectory error (, lines
679–688):
$\left( \frac{\sum_{n=1}^{N_T} \Delta t \|u^n_{\mathrm{ROM}} -
u^n_{\mathrm{FOM}}\|_{\Delta x\Delta v}^2}
{\sum_{n=1}^{N_T} \Delta t \|u^n_{\mathrm{FOM}}\|_{\Delta x\Delta v}^2} \right)^{1/2}$. -/
noncomputable def relSpaceTimeErrXV (G : PhaseSpaceGrid) (dt : ℝ) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx × Fin G.nv → ℝ) : ℝ :=
  Real.sqrt
    ((∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (uRom n - uFom n) ^ 2) /
      (∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (uFom n) ^ 2))

/-- Definitional formula for `relSpaceTimeErrXV`. -/
theorem relSpaceTimeErrXV_def (G : PhaseSpaceGrid) (dt : ℝ) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    relSpaceTimeErrXV G dt nT uRom uFom =
      Real.sqrt
        ((∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (uRom n - uFom n) ^ 2) /
          (∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (uFom n) ^ 2)) := rfl

/-- Nonnegativity of `relSpaceTimeErrXV`. -/
theorem relSpaceTimeErrXV_nonneg (G : PhaseSpaceGrid) (dt : ℝ) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx × Fin G.nv → ℝ) : 0 ≤ relSpaceTimeErrXV G dt nT uRom uFom := by
  rw [relSpaceTimeErrXV_def]; exact Real.sqrt_nonneg _

/-- Self-error vanishing `relSpaceTimeErrXV G dt nT u u = 0`. -/
@[simp]
theorem relSpaceTimeErrXV_self (G : PhaseSpaceGrid) (dt : ℝ) (nT : ℕ)
    (u : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    relSpaceTimeErrXV G dt nT u u = 0 := by
  rw [relSpaceTimeErrXV_def]
  simp [xvNorm_apply]

/-- Under `0 < dt` and positive reference space-time norm squared, `relSpaceTimeErrXV`
vanishes iff the two trajectories coincide on every time level $n \in \{1, \dots, N_T\}$. -/
theorem relSpaceTimeErrXV_eq_zero_iff (G : PhaseSpaceGrid) {dt : ℝ} (hdt : 0 < dt) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx × Fin G.nv → ℝ)
    (hden : 0 < ∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (uFom n) ^ 2) :
    relSpaceTimeErrXV G dt nT uRom uFom = 0 ↔
      ∀ n ∈ Finset.Icc 1 nT, uRom n = uFom n := by
  rw [relSpaceTimeErrXV_def, sqrt_sum_div_sum_eq_zero_iff _ hdt hden]
  refine forall₂_congr fun n _ ↦ ?_
  rw [xvNorm_eq_zero_iff, sub_eq_zero]

/-- Final-time relative discrete $L^2_x$ error
$\|u^{N_T}_{\mathrm{ROM}} - u^{N_T}_{\mathrm{FOM}}\|_{\Delta x} /
\|u^{N_T}_{\mathrm{FOM}}\|_{\Delta x}$. -/
noncomputable def finalRelErrX (G : PhaseSpaceGrid) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx → ℝ) : ℝ :=
  xNorm G (uRom nT - uFom nT) / xNorm G (uFom nT)

/-- Definitional formula for `finalRelErrX`. -/
theorem finalRelErrX_def (G : PhaseSpaceGrid) (nT : ℕ) (uRom uFom : ℕ → Fin G.nx → ℝ) :
    finalRelErrX G nT uRom uFom = xNorm G (uRom nT - uFom nT) / xNorm G (uFom nT) := rfl

/-- Nonnegativity of `finalRelErrX`. -/
theorem finalRelErrX_nonneg (G : PhaseSpaceGrid) (nT : ℕ) (uRom uFom : ℕ → Fin G.nx → ℝ) :
    0 ≤ finalRelErrX G nT uRom uFom := by
  rw [finalRelErrX_def]; exact div_nonneg (xNorm_nonneg G _) (xNorm_nonneg G _)

/-- Self-error vanishing `finalRelErrX G nT u u = 0`. -/
@[simp]
theorem finalRelErrX_self (G : PhaseSpaceGrid) (nT : ℕ) (u : ℕ → Fin G.nx → ℝ) :
    finalRelErrX G nT u u = 0 := by
  rw [finalRelErrX_def, sub_self, (xNorm_eq_zero_iff G 0).mpr rfl, zero_div]

/-- Under nonzero reference state `uFom nT ≠ 0`, `finalRelErrX` vanishes iff
`uRom nT = uFom nT`. -/
theorem finalRelErrX_eq_zero_iff (G : PhaseSpaceGrid) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx → ℝ) (hu : uFom nT ≠ 0) :
    finalRelErrX G nT uRom uFom = 0 ↔ uRom nT = uFom nT := by
  have hden : xNorm G (uFom nT) ≠ 0 := mt (xNorm_eq_zero_iff G (uFom nT)).mp hu
  rw [finalRelErrX_def, div_eq_zero_iff, or_iff_left hden, xNorm_eq_zero_iff, sub_eq_zero]

/-- Final-time relative discrete $L^2_{x,v}$ error
$\|u^{N_T}_{\mathrm{ROM}} - u^{N_T}_{\mathrm{FOM}}\|_{\Delta x\Delta v} /
\|u^{N_T}_{\mathrm{FOM}}\|_{\Delta x\Delta v}$. -/
noncomputable def finalRelErrXV (G : PhaseSpaceGrid) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx × Fin G.nv → ℝ) : ℝ :=
  xvNorm G (uRom nT - uFom nT) / xvNorm G (uFom nT)

/-- Definitional formula for `finalRelErrXV`. -/
theorem finalRelErrXV_def (G : PhaseSpaceGrid) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    finalRelErrXV G nT uRom uFom = xvNorm G (uRom nT - uFom nT) / xvNorm G (uFom nT) := rfl

/-- Nonnegativity of `finalRelErrXV`. -/
theorem finalRelErrXV_nonneg (G : PhaseSpaceGrid) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    0 ≤ finalRelErrXV G nT uRom uFom := by
  rw [finalRelErrXV_def]; exact div_nonneg (xvNorm_nonneg G _) (xvNorm_nonneg G _)

/-- Self-error vanishing `finalRelErrXV G nT u u = 0`. -/
@[simp]
theorem finalRelErrXV_self (G : PhaseSpaceGrid) (nT : ℕ)
    (u : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    finalRelErrXV G nT u u = 0 := by
  rw [finalRelErrXV_def, sub_self, (xvNorm_eq_zero_iff G 0).mpr rfl, zero_div]

/-- Under nonzero reference state `uFom nT ≠ 0`, `finalRelErrXV` vanishes iff
`uRom nT = uFom nT`. -/
theorem finalRelErrXV_eq_zero_iff (G : PhaseSpaceGrid) (nT : ℕ)
    (uRom uFom : ℕ → Fin G.nx × Fin G.nv → ℝ) (hu : uFom nT ≠ 0) :
    finalRelErrXV G nT uRom uFom = 0 ↔ uRom nT = uFom nT := by
  have hden : xvNorm G (uFom nT) ≠ 0 := mt (xvNorm_eq_zero_iff G (uFom nT)).mp hu
  rw [finalRelErrXV_def, div_eq_zero_iff, or_iff_left hden, xvNorm_eq_zero_iff, sub_eq_zero]

end ErrorMeasures

/-! ### 3. POD Projection Space-Time Error and Nested Subspace Monotonicity -/

section PodProjectionError

/-- POD projection space--time error (, lines 699–706):
$e_{\mathrm{proj},\mu}^{(r)} =
\left( \frac{\sum_{n=1}^{N_T} \Delta t \|(I - P_r) g^n_{\mu,\mathrm{FOM}}\|_{\Delta x\Delta v}^2}
{\sum_{n=1}^{N_T} \Delta t \|g^n_{\mu,\mathrm{FOM}}\|_{\Delta x\Delta v}^2} \right)^{1/2}$. -/
noncomputable def podProjSpaceTimeErr (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (nT : ℕ)
    (gFom : ℕ → Fin G.nx × Fin G.nv → ℝ) : ℝ :=
  Real.sqrt
    ((∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (gFom n - podProj G Φ *ᵥ gFom n) ^ 2) /
      (∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (gFom n) ^ 2))

/-- Definitional formula for `podProjSpaceTimeErr`. -/
theorem podProjSpaceTimeErr_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (nT : ℕ)
    (gFom : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    podProjSpaceTimeErr G Φ dt nT gFom =
      Real.sqrt
        ((∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (gFom n - podProj G Φ *ᵥ gFom n) ^ 2) /
          (∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (gFom n) ^ 2)) := rfl

/-- Nonnegativity of `podProjSpaceTimeErr`. -/
theorem podProjSpaceTimeErr_nonneg (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (nT : ℕ)
    (gFom : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    0 ≤ podProjSpaceTimeErr G Φ dt nT gFom := by
  rw [podProjSpaceTimeErr_def]; exact Real.sqrt_nonneg _

/-- Identification of `podProjSpaceTimeErr` with `relSpaceTimeErrXV` applied to the
projected trajectory `n ↦ podProj G Φ *ᵥ gFom n`. -/
theorem podProjSpaceTimeErr_eq_relSpaceTimeErrXV (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt : ℝ) (nT : ℕ)
    (gFom : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    podProjSpaceTimeErr G Φ dt nT gFom =
      relSpaceTimeErrXV G dt nT (fun n ↦ podProj G Φ *ᵥ gFom n) gFom := by
  rw [podProjSpaceTimeErr_def, relSpaceTimeErrXV_def]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← neg_sub (gFom n) (podProj G Φ *ᵥ gFom n), xvNorm_neg]

/-- Under `0 < dt` and positive reference space-time norm squared, `podProjSpaceTimeErr`
vanishes iff every snapshot $g^n_{\mathrm{FOM}}$ ($1 \le n \le N_T$) is fixed by
`podProj G Φ`. -/
theorem podProjSpaceTimeErr_eq_zero_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : 0 < dt) (nT : ℕ)
    (gFom : ℕ → Fin G.nx × Fin G.nv → ℝ)
    (hden : 0 < ∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (gFom n) ^ 2) :
    podProjSpaceTimeErr G Φ dt nT gFom = 0 ↔
      ∀ n ∈ Finset.Icc 1 nT, podProj G Φ *ᵥ gFom n = gFom n := by
  rw [podProjSpaceTimeErr_eq_relSpaceTimeErrXV]
  exact relSpaceTimeErrXV_eq_zero_iff G hdt nT _ gFom hden

/-- When `Φ` is `IsDiscreteOrthonormal` and `0 ≤ dt`, the relative POD projection error
satisfies $e_{\mathrm{proj},\mu}^{(r)} \le 1$. -/
theorem podProjSpaceTimeErr_le_one (G : PhaseSpaceGrid) {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ)
    {dt : ℝ} (hdt : 0 ≤ dt) (nT : ℕ) (gFom : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    podProjSpaceTimeErr G Φ dt nT gFom ≤ 1 := by
  rw [podProjSpaceTimeErr_def]
  refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
  have hnum_le :
      ∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (gFom n - podProj G Φ *ᵥ gFom n) ^ 2 ≤
        ∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (gFom n) ^ 2 := by
    refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ hdt
    have hbest := xvNorm_sub_podProj_le G hΦ (gFom n) 0
    rw [Matrix.mulVec_zero, sub_zero] at hbest
    exact pow_le_pow_left₀ (xvNorm_nonneg G _) hbest 2
  have hden_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (gFom n) ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg hdt (sq_nonneg _)
  rcases eq_or_lt_of_le hden_nn with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hnum_le

/-- Leading `r₁` columns of a `IsDiscreteOrthonormal` basis `Φ₂` form a
`IsDiscreteOrthonormal` basis `Φ₁`. -/
theorem isDiscreteOrthonormal_of_nested (G : PhaseSpaceGrid) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {Φ₁ : Matrix (Fin G.nx × Fin G.nv) (Fin r₁) ℝ}
    {Φ₂ : Matrix (Fin G.nx × Fin G.nv) (Fin r₂) ℝ}
    (hΦ₂ : IsDiscreteOrthonormal G Φ₂)
    (hnested : ∀ pq (i : Fin r₁), Φ₁ pq i = Φ₂ pq (Fin.castLE hr i)) :
    IsDiscreteOrthonormal G Φ₁ := by
  rw [isDiscreteOrthonormal_iff_xvInner] at hΦ₂ ⊢
  intro i j
  have hcol_i : (fun pq ↦ Φ₁ pq i) = fun pq ↦ Φ₂ pq (Fin.castLE hr i) :=
    funext fun pq ↦ hnested pq i
  have hcol_j : (fun pq ↦ Φ₁ pq j) = fun pq ↦ Φ₂ pq (Fin.castLE hr j) :=
    funext fun pq ↦ hnested pq j
  simp only [hcol_i, hcol_j, hΦ₂ (Fin.castLE hr i) (Fin.castLE hr j),
    (Fin.castLE_injective hr).eq_iff]

/-- Pointwise subspace nesting inequality for `podProj`: if `Φ₁` consists of the first
`r₁` columns of a `IsDiscreteOrthonormal` basis `Φ₂` (`r₁ ≤ r₂`), then
$\|(I - P_{r_2}) \mathbf{z}\|_{\Delta x\Delta v} \le
\|(I - P_{r_1}) \mathbf{z}\|_{\Delta x\Delta v}$. -/
theorem xvNorm_sub_podProj_le_nested (G : PhaseSpaceGrid) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {Φ₁ : Matrix (Fin G.nx × Fin G.nv) (Fin r₁) ℝ}
    {Φ₂ : Matrix (Fin G.nx × Fin G.nv) (Fin r₂) ℝ}
    (hΦ₂ : IsDiscreteOrthonormal G Φ₂)
    (hnested : ∀ pq (i : Fin r₁), Φ₁ pq i = Φ₂ pq (Fin.castLE hr i))
    (z : Fin G.nx × Fin G.nv → ℝ) :
    xvNorm G (z - podProj G Φ₂ *ᵥ z) ≤ xvNorm G (z - podProj G Φ₁ *ᵥ z) := by
  let a₁ : Fin r₁ → ℝ := (Φ₁ᵀ * xvWeightMatrix G) *ᵥ z
  let a₂ : Fin r₂ → ℝ := fun j ↦ if hj : j.val < r₁ then a₁ ⟨j.val, hj⟩ else 0
  have hproj₁ : podProj G Φ₁ *ᵥ z = Φ₁ *ᵥ a₁ := by
    rw [podProj_def, Matrix.qOrthProj_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hproj₂ : Φ₂ *ᵥ a₂ = Φ₁ *ᵥ a₁ := by
    ext pq
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    have hsub : Finset.univ.image (Fin.castLE hr) ⊆ (Finset.univ : Finset (Fin r₂)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ Fin.castLE_injective hr h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Fin.castLE hr i).val < r₁ := i.isLt
      have hid : (⟨(Fin.castLE hr i).val, hi⟩ : Fin r₁) = i := Fin.ext rfl
      simp only [a₂, hi, ↓reduceDIte, hid, hnested pq i]
    · intro j _ hj
      have hnot : ¬ j.val < r₁ := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp only [a₂, hnot, ↓reduceDIte, mul_zero]
  rw [hproj₁, ← hproj₂]
  exact xvNorm_sub_podProj_le G hΦ₂ z a₂

/-- **Nested POD subspace monotonicity**: if `Φ₁` consists of the first
`r₁` columns of an orthonormal basis `Φ₂` (`r₁ ≤ r₂`) and `0 ≤ dt`, then the POD projection
space-time error is nonincreasing in the reduced dimension:
$e_{\mathrm{proj},\mu}^{(r_2)} \le e_{\mathrm{proj},\mu}^{(r_1)}$. -/
theorem podProjSpaceTimeErr_antitone_nested (G : PhaseSpaceGrid) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {Φ₁ : Matrix (Fin G.nx × Fin G.nv) (Fin r₁) ℝ}
    {Φ₂ : Matrix (Fin G.nx × Fin G.nv) (Fin r₂) ℝ}
    (hΦ₂ : IsDiscreteOrthonormal G Φ₂)
    (hnested : ∀ pq (i : Fin r₁), Φ₁ pq i = Φ₂ pq (Fin.castLE hr i))
    {dt : ℝ} (hdt : 0 ≤ dt) (nT : ℕ) (gFom : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    podProjSpaceTimeErr G Φ₂ dt nT gFom ≤ podProjSpaceTimeErr G Φ₁ dt nT gFom := by
  rw [podProjSpaceTimeErr_def, podProjSpaceTimeErr_def]
  have hden_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 nT, dt * xvNorm G (gFom n) ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg hdt (sq_nonneg _)
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hden_nn)
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ hdt
  exact pow_le_pow_left₀ (xvNorm_nonneg G _)
    (xvNorm_sub_podProj_le_nested G hr hΦ₂ hnested (gFom n)) 2

/-- Specialization of `podProjSpaceTimeErr_antitone_nested` to leading POD bases
`podBasisGrid` computed from a common snapshot correlation eigensystem. -/
theorem podProjSpaceTimeErr_antitone_podBasisGrid (G : PhaseSpaceGrid) (nTrain nTSnap : ℕ)
    (gSnap : Fin nTrain → Fin (nTSnap + 1) → Fin G.nx × Fin G.nv → ℝ)
    {lam : Fin (nTrain * (nTSnap + 1)) → ℝ}
    {v : Fin (nTrain * (nTSnap + 1)) → Fin (nTrain * (nTSnap + 1)) → ℝ}
    (heig : ReducedOrder.IsWeightedCorrelationEigenSystem (podWeightMatrix G)
      (podSnapshotMatrix G nTrain nTSnap gSnap) lam v)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (hr₂ : r₂ ≤ nTrain * (nTSnap + 1))
    (hpos : ∀ i : Fin r₂, 0 < lam (Fin.castLE hr₂ i))
    {dt : ℝ} (hdt : 0 ≤ dt) (nT : ℕ) (gFom : ℕ → Fin G.nx × Fin G.nv → ℝ) :
    podProjSpaceTimeErr G (podBasisGrid G nTrain nTSnap gSnap lam v r₂ hr₂) dt nT gFom ≤
      podProjSpaceTimeErr G (podBasisGrid G nTrain nTSnap gSnap lam v r₁ (hr.trans hr₂))
        dt nT gFom := by
  refine podProjSpaceTimeErr_antitone_nested G hr
    (podBasisGrid_isOrthonormal G nTrain nTSnap gSnap heig hr₂ hpos) ?_ hdt nT gFom
  intro pq i
  simp only [podBasisGrid_apply, ReducedOrder.weightedPodBasis_apply]
  rfl

end PodProjectionError

/-! ### 4. Chebyshev Field-Map Operator Diagnostics -/

section OperatorDiagnostics

/-- Chebyshev field-map diagnostic error (, lines 849–852):
$e_H^{(K)}(\mathbf{E}^n) := \frac{\|\widetilde H^{(K)}(\mathbf{E}^n) - H(\mathbf{E}^n)\|_2}
{1 + \|H(\mathbf{E}^n)\|_2}$. -/
noncomputable def chebyshevFieldMapErr (G : PhaseSpaceGrid)
    (HApprox HExact : Fin G.nx → ℝ) : ℝ :=
  Real.sqrt (∑ p : Fin G.nx, (HApprox p - HExact p) ^ 2) /
    (1 + Real.sqrt (∑ p : Fin G.nx, HExact p ^ 2))

/-- Definitional formula for `chebyshevFieldMapErr`. -/
theorem chebyshevFieldMapErr_def (G : PhaseSpaceGrid) (HApprox HExact : Fin G.nx → ℝ) :
    chebyshevFieldMapErr G HApprox HExact =
      Real.sqrt (∑ p : Fin G.nx, (HApprox p - HExact p) ^ 2) /
        (1 + Real.sqrt (∑ p : Fin G.nx, HExact p ^ 2)) := rfl

/-- Nonnegativity of `chebyshevFieldMapErr`. -/
theorem chebyshevFieldMapErr_nonneg (G : PhaseSpaceGrid) (HApprox HExact : Fin G.nx → ℝ) :
    0 ≤ chebyshevFieldMapErr G HApprox HExact := by
  rw [chebyshevFieldMapErr_def]
  exact div_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- Self-error vanishing `chebyshevFieldMapErr G H H = 0`. -/
@[simp]
theorem chebyshevFieldMapErr_self (G : PhaseSpaceGrid) (H : Fin G.nx → ℝ) :
    chebyshevFieldMapErr G H H = 0 := by
  rw [chebyshevFieldMapErr_def]
  simp

/-- Zero characterization for `chebyshevFieldMapErr`: since the denominator
$1 + \|H\|_2 \ge 1 > 0$, `chebyshevFieldMapErr G HApprox HExact = 0` iff `HApprox = HExact`. -/
theorem chebyshevFieldMapErr_eq_zero_iff (G : PhaseSpaceGrid) (HApprox HExact : Fin G.nx → ℝ) :
    chebyshevFieldMapErr G HApprox HExact = 0 ↔ HApprox = HExact := by
  have hden : (1 + Real.sqrt (∑ p : Fin G.nx, HExact p ^ 2)) ≠ 0 := by positivity
  have hnn : 0 ≤ ∑ p : Fin G.nx, (HApprox p - HExact p) ^ 2 :=
    Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  rw [chebyshevFieldMapErr_def, div_eq_zero_iff, or_iff_left hden,
    Real.sqrt_eq_zero hnn,
    Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext p
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h p (Finset.mem_univ p)))
  · intro h p _
    rw [h, sub_self, sq, mul_zero]

/-- Upper bound `chebyshevFieldMapErr G HApprox HExact ≤ ‖HApprox - HExact‖₂` from
$1 + \|H\|_2 \ge 1$. -/
theorem chebyshevFieldMapErr_le_norm (G : PhaseSpaceGrid) (HApprox HExact : Fin G.nx → ℝ) :
    chebyshevFieldMapErr G HApprox HExact ≤
      Real.sqrt (∑ p : Fin G.nx, (HApprox p - HExact p) ^ 2) := by
  rw [chebyshevFieldMapErr_def]
  exact div_le_self (Real.sqrt_nonneg _)
    (by linarith [Real.sqrt_nonneg (∑ p : Fin G.nx, HExact p ^ 2)])

/-- Weighted $\ell^2$-norm reduction for `chebyshevFieldMapErr` from a pointwise bound
`|HApprox p - HExact p| ≤ c * w p` with `0 ≤ c`. -/
theorem chebyshevFieldMapErr_le_of_pointwise_mul (G : PhaseSpaceGrid)
    (HApprox HExact : Fin G.nx → ℝ) {c : ℝ} (hc : 0 ≤ c) (w : Fin G.nx → ℝ)
    (hw : ∀ p : Fin G.nx, |HApprox p - HExact p| ≤ c * w p) :
    chebyshevFieldMapErr G HApprox HExact ≤ c * Real.sqrt (∑ p : Fin G.nx, w p ^ 2) := by
  refine (chebyshevFieldMapErr_le_norm G HApprox HExact).trans ?_
  have hsum : ∑ p : Fin G.nx, (HApprox p - HExact p) ^ 2 ≤ c ^ 2 * ∑ p : Fin G.nx, w p ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← sq_abs (HApprox p - HExact p), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hw p) 2
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc])

/-- Uniform pointwise error bound for `chebyshevFieldMapErr`: if
`|HApprox p - HExact p| ≤ C` for all `p` with `0 ≤ C`, then
`chebyshevFieldMapErr G HApprox HExact ≤ Real.sqrt G.nx * C`. -/
theorem chebyshevFieldMapErr_le_of_pointwise (G : PhaseSpaceGrid)
    (HApprox HExact : Fin G.nx → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ p : Fin G.nx, |HApprox p - HExact p| ≤ C) :
    chebyshevFieldMapErr G HApprox HExact ≤ Real.sqrt (G.nx : ℝ) * C := by
  have h := chebyshevFieldMapErr_le_of_pointwise_mul G HApprox HExact hC (fun _ ↦ (1 : ℝ))
    fun p ↦ by simpa only [mul_one] using hpt p
  have hcard : Real.sqrt (∑ _p : Fin G.nx, (1 : ℝ) ^ 2) = Real.sqrt (G.nx : ℝ) := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rwa [hcard, mul_comm] at h

private lemma chebyshevFieldMapErr_approx_le_of_mul (G : PhaseSpaceGrid)
    (HApprox HExact w : Fin G.nx → ℝ) {A ρ : ℝ} (hA : 0 ≤ A) (hρ : 1 < ρ) (K : ℕ)
    (hpt : ∀ p : Fin G.nx,
      |HApprox p - HExact p| ≤ 4 * (A * w p) * ρ ^ (-(K : ℤ)) / (ρ - 1)) :
    chebyshevFieldMapErr G HApprox HExact ≤
      4 * (A * Real.sqrt (∑ p : Fin G.nx, w p ^ 2)) * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  let c : ℝ := 4 * A * ρ ^ (-(K : ℤ)) / (ρ - 1)
  have hc : 0 ≤ c := by
    have hρ_pos : 0 < ρ := by linarith
    have hden : 0 < ρ - 1 := sub_pos.mpr hρ
    positivity
  have hmul : ∀ p : Fin G.nx, |HApprox p - HExact p| ≤ c * w p := fun p ↦
    (hpt p).trans_eq (by dsimp only [c]; ring)
  exact (chebyshevFieldMapErr_le_of_pointwise_mul G HApprox HExact hc w hmul).trans_eq
    (by dsimp only [c]; ring)

/-- Spectral $O(\rho^{-K})$ convergence of `chebyshevFieldMapErr` for the positive
macroscopic half-flux map `H0PlusApprox`. -/
theorem chebyshevFieldMapErr_H0PlusApprox_le (G : PhaseSpaceGrid) {eMin eMax ρ : ℝ}
    (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {E : Fin G.nx → ℝ}
    (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax) :
    let M : ℝ := Real.sqrt (G.nx : ℝ) * (G.dv / Real.sqrt (2 * Real.pi)) *
      (∑ q : Fin G.nv, vPos (G.vNode q)) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    chebyshevFieldMapErr G
      (fun p ↦ (H0PlusApprox G eMin eMax he K).eval (E p))
      (fun p ↦ H0Plus G (E p)) ≤ 4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  let M₀ : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, vPos (G.vNode q)) *
    Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
  have hM₀_nn : 0 ≤ M₀ :=
    mul_nonneg (mul_nonneg (div_nonneg G.dv_pos.le (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun q _ ↦ vPos_nonneg _)) (Real.exp_pos _).le
  have hC_nn : 0 ≤ 4 * M₀ * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
    have hρ_pos : 0 < ρ := by linarith
    have hden : 0 < ρ - 1 := sub_pos.mpr hρ
    positivity
  have hpt : ∀ p : Fin G.nx,
      |(H0PlusApprox G eMin eMax he K).eval (E p) - H0Plus G (E p)| ≤
        4 * M₀ * ρ ^ (-(K : ℤ)) / (ρ - 1) :=
    fun p ↦ abs_eval_H0PlusApprox_sub_le G he hρ K (hE p)
  exact (chebyshevFieldMapErr_le_of_pointwise G _ _ hC_nn hpt).trans_eq (by dsimp only [M₀]; ring)

/-- Spectral $O(\rho^{-K})$ convergence of `chebyshevFieldMapErr` for the negative
macroscopic half-flux map `H0MinusApprox`. -/
theorem chebyshevFieldMapErr_H0MinusApprox_le (G : PhaseSpaceGrid) {eMin eMax ρ : ℝ}
    (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {E : Fin G.nx → ℝ}
    (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax) :
    let M : ℝ := Real.sqrt (G.nx : ℝ) * (G.dv / Real.sqrt (2 * Real.pi)) *
      (∑ q : Fin G.nv, vNeg (G.vNode q)) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    chebyshevFieldMapErr G
      (fun p ↦ (H0MinusApprox G eMin eMax he K).eval (E p))
      (fun p ↦ H0Minus G (E p)) ≤ 4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  let M₀ : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, vNeg (G.vNode q)) *
    Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
  have hM₀_nn : 0 ≤ M₀ :=
    mul_nonneg (mul_nonneg (div_nonneg G.dv_pos.le (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun q _ ↦ vNeg_nonneg _)) (Real.exp_pos _).le
  have hC_nn : 0 ≤ 4 * M₀ * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
    have hρ_pos : 0 < ρ := by linarith
    have hden : 0 < ρ - 1 := sub_pos.mpr hρ
    positivity
  have hpt : ∀ p : Fin G.nx,
      |(H0MinusApprox G eMin eMax he K).eval (E p) - H0Minus G (E p)| ≤
        4 * M₀ * ρ ^ (-(K : ℤ)) / (ρ - 1) :=
    fun p ↦ abs_eval_H0MinusApprox_sub_le G he hρ K (hE p)
  exact (chebyshevFieldMapErr_le_of_pointwise G _ _ hC_nn hpt).trans_eq (by dsimp only [M₀]; ring)

/-- Spectral $O(\rho^{-K})$ convergence of `chebyshevFieldMapErr` for the first projected
field map `H1GridApprox`. -/
theorem chebyshevFieldMapErr_H1GridApprox_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r)
    {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {E : Fin G.nx → ℝ}
    (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax) :
    let w : Fin G.nx → ℝ := fun p ↦ ∑ q : Fin G.nv, |((upwindMatrix G)ᵀ *ᵥ fun pq ↦ Φ pq i) (p, q)|
    let M : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * Real.sqrt (∑ p : Fin G.nx, w p ^ 2) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    chebyshevFieldMapErr G
      (fun p ↦ (H1GridApprox G Φ i p eMin eMax he K).eval (E p))
      (fun p ↦ H1Grid G Φ i p (E p)) ≤ 4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  intro w M
  let A : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) *
    Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
  have hA : 0 ≤ A := mul_nonneg (div_nonneg G.dv_pos.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  exact (chebyshevFieldMapErr_approx_le_of_mul G _ _ w hA hρ K fun p ↦
    (abs_eval_H1GridApprox_sub_le G Φ i p he hρ K (hE p)).trans_eq
      (by dsimp only [A, w]; ring)).trans_eq
    (by dsimp only [A, M]; ring)

/-- Spectral $O(\rho^{-K})$ convergence of `chebyshevFieldMapErr` for the second projected
field map `H2GridApprox`. -/
theorem chebyshevFieldMapErr_H2GridApprox_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r)
    {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {E : Fin G.nx → ℝ}
    (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax) :
    let w : Fin G.nx → ℝ := fun p ↦ ∑ q : Fin G.nv, |Φ (p, q) i|
    let M : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * Real.sqrt (∑ p : Fin G.nx, w p ^ 2) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    chebyshevFieldMapErr G
      (fun p ↦ (H2GridApprox G Φ i p eMin eMax he K).eval (E p))
      (fun p ↦ H2Grid G Φ i p (E p)) ≤ 4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  intro w M
  let A : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) *
    Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
  have hA : 0 ≤ A := mul_nonneg (div_nonneg G.dv_pos.le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  exact (chebyshevFieldMapErr_approx_le_of_mul G _ _ w hA hρ K fun p ↦
    (abs_eval_H2GridApprox_sub_le G Φ i p he hρ K (hE p)).trans_eq
      (by dsimp only [A, w]; ring)).trans_eq
    (by dsimp only [A, M]; ring)

/-- Basis-independent specialization of `chebyshevFieldMapErr_H2GridApprox_le` for any
`IsDiscreteOrthonormal` POD basis `Φ`: using discrete orthonormality
$\Delta x\,\Delta v \sum_{p,q} \Phi_{(p,q),i}^2 = 1$, the mode-dependent factor
$\sqrt{\sum_p (\sum_q |\Phi_{(p,q),i}|)^2}$ is bounded by $\sqrt{N_v / (\Delta x\,\Delta v)}$. -/
theorem chebyshevFieldMapErr_H2GridApprox_le_of_isDiscreteOrthonormal (G : PhaseSpaceGrid) {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} (hΦ : IsDiscreteOrthonormal G Φ) (i : Fin r)
    {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {E : Fin G.nx → ℝ}
    (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax) :
    let M : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * Real.sqrt ((G.nv : ℝ) / (G.dx * G.dv)) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    chebyshevFieldMapErr G
      (fun p ↦ (H2GridApprox G Φ i p eMin eMax he K).eval (E p))
      (fun p ↦ H2Grid G Φ i p (E p)) ≤ 4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  intro M
  have horth := (isDiscreteOrthonormal_iff_xvInner G Φ).mp hΦ i i
  simp only [↓reduceIte, xvInner_apply, dotProduct, Fintype.sum_prod_type] at horth
  have hsum_sq : ∑ p : Fin G.nx, ∑ q : Fin G.nv, Φ (p, q) i ^ 2 = (G.dx * G.dv)⁻¹ := by
    have heq : ∑ p : Fin G.nx, ∑ q : Fin G.nv, Φ (p, q) i ^ 2 =
        ∑ p : Fin G.nx, ∑ q : Fin G.nv, Φ (p, q) i * Φ (p, q) i :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ sq _
    rw [heq]
    exact eq_inv_of_mul_eq_one_right horth
  have hcs : ∀ p : Fin G.nx,
      (∑ q : Fin G.nv, |Φ (p, q) i|) ^ 2 ≤ (G.nv : ℝ) * ∑ q : Fin G.nv, Φ (p, q) i ^ 2 := by
    intro p
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin G.nv))
      (fun _ ↦ (1 : ℝ)) (fun q ↦ |Φ (p, q) i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hsq
    exact hsq
  have hsqrt_le :
      Real.sqrt (∑ p : Fin G.nx, (∑ q : Fin G.nv, |Φ (p, q) i|) ^ 2) ≤
        Real.sqrt ((G.nv : ℝ) / (G.dx * G.dv)) := by
    refine Real.sqrt_le_sqrt ?_
    calc ∑ p : Fin G.nx, (∑ q : Fin G.nv, |Φ (p, q) i|) ^ 2
        ≤ ∑ p : Fin G.nx, (G.nv : ℝ) * ∑ q : Fin G.nv, Φ (p, q) i ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ hcs p
      _ = (G.nv : ℝ) * ∑ p : Fin G.nx, ∑ q : Fin G.nv, Φ (p, q) i ^ 2 := by
          rw [← Finset.mul_sum]
      _ = (G.nv : ℝ) / (G.dx * G.dv) := by rw [hsum_sq, div_eq_mul_inv]
  have hbase := chebyshevFieldMapErr_H2GridApprox_le G Φ i he hρ K hE
  have hpref_nn : 0 ≤ 4 * ((G.dv / Real.sqrt (2 * Real.pi)) *
      Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)) *
      ρ ^ (-(K : ℤ)) / (ρ - 1) := by
    have hρ_pos : 0 < ρ := by linarith
    have hden : 0 < ρ - 1 := sub_pos.mpr hρ
    have hdv : 0 ≤ G.dv := G.dv_pos.le
    positivity
  refine hbase.trans ?_
  calc 4 * ((G.dv / Real.sqrt (2 * Real.pi)) *
        Real.sqrt (∑ p : Fin G.nx, (∑ q : Fin G.nv, |Φ (p, q) i|) ^ 2) *
        Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)) *
        ρ ^ (-(K : ℤ)) / (ρ - 1)
      = (4 * ((G.dv / Real.sqrt (2 * Real.pi)) *
          Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)) *
          ρ ^ (-(K : ℤ)) / (ρ - 1)) *
          Real.sqrt (∑ p : Fin G.nx, (∑ q : Fin G.nv, |Φ (p, q) i|) ^ 2) := by ring
    _ ≤ (4 * ((G.dv / Real.sqrt (2 * Real.pi)) *
          Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)) *
          ρ ^ (-(K : ℤ)) / (ρ - 1)) *
          Real.sqrt ((G.nv : ℝ) / (G.dx * G.dv)) :=
        mul_le_mul_of_nonneg_left hsqrt_le hpref_nn
    _ = 4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by dsimp only [M]; ring

/-- Spectral $O(\rho^{-K})$ convergence of `chebyshevFieldMapErr` for the field-derivative
map `dEH2GridApprox`. -/
theorem chebyshevFieldMapErr_dEH2GridApprox_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (i : Fin r)
    {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) {E : Fin G.nx → ℝ}
    (hE : ∀ p : Fin G.nx, E p ∈ Set.Icc eMin eMax) :
    let w : Fin G.nx → ℝ := fun p ↦ ∑ q : Fin G.nv, |Φ (p, q) i|
    let B : ℝ := ((eMax - eMin) / 2) * Complex.bernsteinSemiMinor ρ
    let M : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * Real.sqrt (∑ p : Fin G.nx, w p ^ 2) *
      (1 + B) * Real.exp (B ^ 2 / 2)
    chebyshevFieldMapErr G
      (fun p ↦ (dEH2GridApprox G Φ i p eMin eMax he K).eval (E p))
      (fun p ↦ dEH2Grid G Φ i p (E p)) ≤ 4 * M * ρ ^ (-(K : ℤ)) / (ρ - 1) := by
  intro w B M
  let A : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * (1 + B) * Real.exp (B ^ 2 / 2)
  have hA : 0 ≤ A := by
    have hB : 0 ≤ B := mul_nonneg (div_nonneg (sub_pos.mpr he).le zero_le_two)
      (Complex.bernsteinSemiMinor_pos hρ).le
    exact mul_nonneg (mul_nonneg (div_nonneg G.dv_pos.le (Real.sqrt_nonneg _)) (by linarith))
      (Real.exp_pos _).le
  exact (chebyshevFieldMapErr_approx_le_of_mul G _ _ w hA hρ K fun p ↦
    (abs_eval_dEH2GridApprox_sub_le G Φ i p he hρ K (hE p)).trans_eq
      (by dsimp only [A, w, B]; ring)).trans_eq (by dsimp only [A, M, B]; ring)

end OperatorDiagnostics

/-! ### 5. Concrete Benchmark Witness on `paperTestGrid` -/

section Witnesses

private lemma twoCellDipole_orthonormal (G : PhaseSpaceGrid) (hnx : 2 ≤ G.nx) (hnv : 2 ≤ G.nv) :
    let Φ₂ : Matrix (Fin G.nx × Fin G.nv) (Fin 2) ℝ :=
      Matrix.of fun pq j ↦
        if j.val = 0 then dipoleMode G pq 0
        else
          let c := (Real.sqrt (2 * G.dx * G.dv))⁻¹
          if pq.1.val = 1 ∧ pq.2.val = 0 then c
          else if pq.1.val = 1 ∧ pq.2.val = 1 then -c else 0
    IsDiscreteOrthonormal G Φ₂ := by
  intro Φ₂
  rw [isDiscreteOrthonormal_iff_xvInner]
  have hpos : 0 < 2 * G.dx * G.dv := by positivity [G.dx_pos, G.dv_pos]
  have hj0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have hj1 : ((1 : Fin 2) : ℕ) ≠ 0 := by decide
  have hnorm0 : xvInner G (fun pq ↦ Φ₂ pq 0) (fun pq ↦ Φ₂ pq 0) = 1 := by
    change xvNormSq G (fun pq ↦ dipoleMode G pq 0) = 1
    exact dipoleMode_normSq G hnv
  have hnorm1 : xvInner G (fun pq ↦ Φ₂ pq 1) (fun pq ↦ Φ₂ pq 1) = 1 := by
    let p1 : Fin G.nx := ⟨1, by omega⟩
    let q0 : Fin G.nv := ⟨0, by omega⟩
    let q1 : Fin G.nv := ⟨1, by omega⟩
    have hq01 : q0 ≠ q1 := fun h ↦ by have hv := congrArg Fin.val h; simp [q0, q1] at hv
    have hq1_mem : q1 ∈ Finset.univ.erase q0 := Finset.mem_erase.mpr ⟨hq01.symm, Finset.mem_univ _⟩
    rw [xvInner_apply, dotProduct, Fintype.sum_prod_type]
    have hrow : ∀ p : Fin G.nx, ∑ q : Fin G.nv, Φ₂ (p, q) 1 * Φ₂ (p, q) 1 =
        if p = p1 then (Real.sqrt (2 * G.dx * G.dv))⁻¹ ^ 2 +
          (-(Real.sqrt (2 * G.dx * G.dv))⁻¹) ^ 2 else 0 := by
      intro p
      by_cases hp : p = p1
      · subst hp
        simp only [↓reduceIte]
        have hzero : ∑ q ∈ (Finset.univ.erase q0).erase q1, Φ₂ (p1, q) 1 * Φ₂ (p1, q) 1 = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq
            have h0v : q.val ≠ 0 := fun h ↦ hq.2 (Fin.ext h)
            have h1v : q.val ≠ 1 := fun h ↦ hq.1 (Fin.ext h)
            simp only [Φ₂, Matrix.of_apply, hj1, ↓reduceIte, h0v, h1v, and_false, mul_zero]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q0),
          ← Finset.add_sum_erase (Finset.univ.erase q0) _ hq1_mem, hzero, add_zero]
        have hp1v : p1.val = 1 := rfl
        have hq0v : q0.val = 0 := rfl
        have hq1v : q1.val = 1 := rfl
        simp only [Φ₂, Matrix.of_apply, hj1, ↓reduceIte, hp1v, hq0v, hq1v, and_self,
          one_ne_zero, and_false, sq]
      · have hp1v : p.val ≠ 1 := fun h ↦ hp (Fin.ext h)
        simp only [hp, ↓reduceIte]
        exact Finset.sum_eq_zero fun q _ ↦ by
          simp only [Φ₂, Matrix.of_apply, hj1, ↓reduceIte, hp1v, false_and, mul_zero]
    have hsum_p : ∑ p : Fin G.nx, ∑ q : Fin G.nv, Φ₂ (p, q) 1 * Φ₂ (p, q) 1 =
        (Real.sqrt (2 * G.dx * G.dv))⁻¹ ^ 2 + (-(Real.sqrt (2 * G.dx * G.dv))⁻¹) ^ 2 := by
      simp_rw [hrow]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_p, show (Real.sqrt (2 * G.dx * G.dv))⁻¹ ^ 2 +
        (-(Real.sqrt (2 * G.dx * G.dv))⁻¹) ^ 2 = 2 / Real.sqrt (2 * G.dx * G.dv) ^ 2 by ring,
      Real.sq_sqrt hpos.le]
    field_simp [G.dx_pos.ne', G.dv_pos.ne']
  have hcross : xvInner G (fun pq ↦ Φ₂ pq 0) (fun pq ↦ Φ₂ pq 1) = 0 := by
    rw [xvInner_apply, dotProduct]
    have hterm : ∀ pq : Fin G.nx × Fin G.nv, Φ₂ pq 0 * Φ₂ pq 1 = 0 := fun pq ↦ by
      by_cases hp0 : pq.1.val = 0
      · have hp1 : pq.1.val ≠ 1 := by omega
        simp only [Φ₂, Matrix.of_apply, hj1, ↓reduceIte, hp1, false_and, mul_zero]
      · simp only [Φ₂, Matrix.of_apply, hj0, ↓reduceIte, dipoleMode_apply, hp0,
          false_and, zero_mul]
    simp_rw [hterm, Finset.sum_const_zero, mul_zero]
  intro i j
  fin_cases i <;> fin_cases j
  · exact hnorm0
  · exact hcross
  · rw [xvInner_apply, dotProduct_comm, ← xvInner_apply]; exact hcross
  · exact hnorm1

/-- Comprehensive benchmark witness on `paperTestGrid` ($[0, 1] \times [-12, 12]$,
$N_x = N_v = 128$, $\Delta t = 10^{-4}$, $N_T = 1000$, $T = 0.1$, $K = 6$, $T_b = 0.05$):
1. Verifies `testDt * testNumSteps = testFinalTime` and test-parameter membership in
   `testParamDomain`.
2. Verifies `0 < testNeutralityConst` and exact global neutrality
   $\int_0^1 (\rho^0(x) - \eta(x))\,dx = 0$.
3. Verifies positivity and exact velocity-moment consistency of `testInitialDist` and
   `testInitialFluctuation` at $(\varepsilon, v_b) = (10^{-2}, 1.5)$.
4. Constructs the unique full-order IMEX trajectory (`IsFomImexTrajectory`) starting from
   the sampled benchmark initial data, proving strict mass positivity and zero self-error via
   `relSpaceTimeErrX_eq_zero_iff` and `finalRelErrX_eq_zero_iff`.
5. Verifies $O(2^{-6})$ Chebyshev diagnostic convergence (`chebyshevFieldMapErr`) at degree
   `testChebyshevDegree = 6` for `H0PlusApprox` and `H2GridApprox`.
6. Verifies strict monotonicity of `podProjSpaceTimeErr` via
   `podProjSpaceTimeErr_antitone_nested` on a genuine 2-mode orthonormal dipole basis
   ($0 < 1 / \sqrt{2}$). -/
theorem paperTestGrid_benchmark_witness :
    let G := paperTestGrid
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 2
    let vb : ℝ := 3 / 2
    let f0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ testInitialDist vb (G.xNode pq.1) (G.vNode pq.2)
    let η : Fin G.nx → ℝ := fun p ↦ testBackgroundEta testNeutralityConst (G.xNode p)
    let ρ0 : Fin G.nx → ℝ := velMoment G f0
    let E0 : Fin G.nx → ℝ := discretePoisson G (ρ0 - η)
    let g0 : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ (f0 pq - sampledMaxwellian G ρ0 E0 pq) / ε
    let ρField : Fin G.nx → ℝ := fun p ↦ if p.val = 0 then 2 else if p.val = 1 then 0 else 1
    let ηField : Fin G.nx → ℝ := fun _ ↦ 1
    let EField : Fin G.nx → ℝ := discretePoisson G (ρField - ηField)
    let Φ₁ : Matrix (Fin G.nx × Fin G.nv) (Fin 1) ℝ := Matrix.of (dipoleMode G)
    let Φ₂ : Matrix (Fin G.nx × Fin G.nv) (Fin 2) ℝ :=
      Matrix.of fun pq j ↦
        if j.val = 0 then dipoleMode G pq 0
        else
          let c := (Real.sqrt (2 * G.dx * G.dv))⁻¹
          if pq.1.val = 1 ∧ pq.2.val = 0 then c
          else if pq.1.val = 1 ∧ pq.2.val = 1 then -c else 0
    let gTest : ℕ → Fin G.nx × Fin G.nv → ℝ := fun _ pq ↦ Φ₂ pq 0 + Φ₂ pq 1
    let he : (-1 : ℝ) < 1 := by norm_num
    testDt * (testNumSteps : ℝ) = testFinalTime ∧
      (ε, vb) ∈ testParamDomain ∧
      0 < testNeutralityConst ∧
      (∫ x in (0 : ℝ)..1, (testInitialRho x - testBackgroundEta testNeutralityConst x)) = 0 ∧
      (∀ x v, 0 < testInitialDist vb x v) ∧
      (∀ x, velMomentCont (testInitialDist vb x) = testInitialRho x) ∧
      (∀ (ECont : ℝ → ℝ) x, velMomentCont (testInitialFluctuation ε vb ECont x) = 0) ∧
      (∃! traj : (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx → ℝ) × (ℕ → Fin G.nx × Fin G.nv → ℝ),
        traj.1 0 = ρ0 ∧ traj.2.2 0 = g0 ∧
        IsFomImexTrajectory G testDt ε η traj.1 traj.2.1 traj.2.2 ∧
        0 < ∑ n ∈ Finset.Icc 1 testNumSteps, testDt * xNorm G (traj.1 n) ^ 2 ∧
        relSpaceTimeErrX G testDt testNumSteps traj.1 traj.1 = 0 ∧
        finalRelErrX G testNumSteps traj.1 traj.1 = 0) ∧
      chebyshevFieldMapErr G
        (fun p ↦ (H0PlusApprox G (-1) 1 he testChebyshevDegree).eval (EField p))
        (fun p ↦ H0Plus G (EField p)) ≤
        4 * (Real.sqrt (G.nx : ℝ) * (G.dv / Real.sqrt (2 * Real.pi)) *
          (∑ q : Fin G.nv, vPos (G.vNode q)) * Real.exp (9 / 32)) * (1 / 64) ∧
      chebyshevFieldMapErr G
        (fun p ↦ (H2GridApprox G Φ₁ 0 p (-1) 1 he testChebyshevDegree).eval (EField p))
        (fun p ↦ H2Grid G Φ₁ 0 p (EField p)) ≤
        4 * ((G.dv / Real.sqrt (2 * Real.pi)) *
          Real.sqrt (∑ p : Fin G.nx, (∑ q : Fin G.nv, |Φ₁ (p, q) 0|) ^ 2) *
          Real.exp (9 / 32)) * (1 / 64) ∧
      IsDiscreteOrthonormal G Φ₂ ∧
      podProjSpaceTimeErr G Φ₂ testDt testNumSteps gTest ≤
        podProjSpaceTimeErr G Φ₁ testDt testNumSteps gTest ∧
      podProjSpaceTimeErr G Φ₂ testDt testNumSteps gTest <
        podProjSpaceTimeErr G Φ₁ testDt testNumSteps gTest := by
  intro G ε vb f0 η ρ0 E0 g0 ρField ηField EField Φ₁ Φ₂ gTest he
  have hε : 0 < ε := by norm_num [ε]
  have hmem : (ε, vb) ∈ testParamDomain := by
    rw [mem_testParamDomain_iff]; norm_num [ε, vb]
  have hfluc : ∀ (ECont : ℝ → ℝ) x, velMomentCont (testInitialFluctuation ε vb ECont x) = 0 :=
    fun ECont x ↦ velMomentCont_testInitialFluctuation_eq_zero hε.ne' vb ECont x
  obtain ⟨traj, ⟨hρ0, hg0, htraj⟩, huniq⟩ :=
    existsUnique_fomImexTrajectory G testDt_pos hε η ρ0 g0
  have hρ0_pos : ∀ p : Fin G.nx, 0 < ρ0 p := fun p ↦ by
    dsimp only [ρ0, f0]
    rw [velMoment_apply]
    exact mul_pos G.dv_pos (Finset.sum_pos
      (fun q _ ↦ testInitialDist_pos vb (G.xNode p) (G.vNode q)) Finset.univ_nonempty)
  have hmass_pos : ∀ n : ℕ, 0 < G.dx * ∑ p : Fin G.nx, traj.1 n p := fun n ↦ by
    rw [fomImexTrajectory_mass_conservation G testDt_pos.ne' ε htraj n, hρ0]
    exact mul_pos G.dx_pos (Finset.sum_pos (fun p _ ↦ hρ0_pos p) Finset.univ_nonempty)
  have htraj_nz : ∀ n : ℕ, traj.1 n ≠ 0 := fun n h0 ↦ by
    have hm := hmass_pos n
    rw [h0] at hm
    simp at hm
  have hden_pos : 0 < ∑ n ∈ Finset.Icc 1 testNumSteps, testDt * xNorm G (traj.1 n) ^ 2 := by
    have h1_mem : 1 ∈ Finset.Icc 1 testNumSteps := by
      rw [Finset.mem_Icc, testNumSteps_def]; omega
    refine Finset.sum_pos' (fun n _ ↦ mul_nonneg testDt_pos.le (sq_nonneg _)) ⟨1, h1_mem, ?_⟩
    have hx_pos : 0 < xNorm G (traj.1 1) :=
      lt_of_le_of_ne (xNorm_nonneg G _) (Ne.symm (mt (xNorm_eq_zero_iff G _).mp (htraj_nz 1)))
    exact mul_pos testDt_pos (sq_pos_of_pos hx_pos)
  have hself_st : relSpaceTimeErrX G testDt testNumSteps traj.1 traj.1 = 0 :=
    (relSpaceTimeErrX_eq_zero_iff G testDt_pos testNumSteps traj.1 traj.1 hden_pos).mpr
      fun _ _ ↦ rfl
  have hself_fin : finalRelErrX G testNumSteps traj.1 traj.1 = 0 :=
    (finalRelErrX_eq_zero_iff G testNumSteps traj.1 traj.1 (htraj_nz testNumSteps)).mpr rfl
  have hEField_mem : ∀ p : Fin G.nx, EField p ∈ Set.Icc (-1 : ℝ) 1 :=
    (paperTestGrid_dipoleMode_fieldMap_witness testChebyshevDegree).2.2.1
  have hsemi : Complex.bernsteinSemiMinor 2 = 3 / 4 := by
    rw [Complex.bernsteinSemiMinor_def]; norm_num
  have hChebyH0 :
      chebyshevFieldMapErr G
        (fun p ↦ (H0PlusApprox G (-1) 1 he testChebyshevDegree).eval (EField p))
        (fun p ↦ H0Plus G (EField p)) ≤
        4 * (Real.sqrt (G.nx : ℝ) * (G.dv / Real.sqrt (2 * Real.pi)) *
          (∑ q : Fin G.nv, vPos (G.vNode q)) * Real.exp (9 / 32)) * (1 / 64) := by
    have h := chebyshevFieldMapErr_H0PlusApprox_le G he (by norm_num : (1 : ℝ) < 2)
      testChebyshevDegree hEField_mem
    dsimp only at h
    have hexp : ((1 - (-1)) * (3 / 4 : ℝ)) ^ 2 / 8 = 9 / 32 := by norm_num
    have hpow : (2 : ℝ) ^ (-(testChebyshevDegree : ℤ)) = 1 / 64 := by
      rw [testChebyshevDegree_def]; norm_num
    rw [hsemi, hexp, hpow] at h
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using h
  have hChebyH2 :
      chebyshevFieldMapErr G
        (fun p ↦ (H2GridApprox G Φ₁ 0 p (-1) 1 he testChebyshevDegree).eval (EField p))
        (fun p ↦ H2Grid G Φ₁ 0 p (EField p)) ≤
        4 * ((G.dv / Real.sqrt (2 * Real.pi)) *
          Real.sqrt (∑ p : Fin G.nx, (∑ q : Fin G.nv, |Φ₁ (p, q) 0|) ^ 2) *
          Real.exp (9 / 32)) * (1 / 64) := by
    have h := chebyshevFieldMapErr_H2GridApprox_le G Φ₁ 0 he (by norm_num : (1 : ℝ) < 2)
      testChebyshevDegree hEField_mem
    dsimp only at h
    have hexp : ((1 - (-1)) * (3 / 4 : ℝ)) ^ 2 / 8 = 9 / 32 := by norm_num
    have hpow : (2 : ℝ) ^ (-(testChebyshevDegree : ℤ)) = 1 / 64 := by
      rw [testChebyshevDegree_def]; norm_num
    rw [hsemi, hexp, hpow] at h
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using h
  have hnx2 : 2 ≤ G.nx := by change 2 ≤ (128 : ℕ); decide
  have hnv2 : 2 ≤ G.nv := by change 2 ≤ (128 : ℕ); decide
  have hΦ₂ : IsDiscreteOrthonormal G Φ₂ := twoCellDipole_orthonormal G hnx2 hnv2
  have hnested : ∀ pq (i : Fin 1), Φ₁ pq i = Φ₂ pq (Fin.castLE (by omega : 1 ≤ 2) i) := by
    intro pq i
    fin_cases i
    simp [Φ₁, Φ₂]
  have hmono : podProjSpaceTimeErr G Φ₂ testDt testNumSteps gTest ≤
      podProjSpaceTimeErr G Φ₁ testDt testNumSteps gTest :=
    podProjSpaceTimeErr_antitone_nested G (by omega : 1 ≤ 2) hΦ₂ hnested testDt_pos.le
      testNumSteps gTest
  have hstrict : podProjSpaceTimeErr G Φ₂ testDt testNumSteps gTest <
      podProjSpaceTimeErr G Φ₁ testDt testNumSteps gTest := by
    have hΦ₂_inner := (isDiscreteOrthonormal_iff_xvInner G Φ₂).mp hΦ₂
    let c₀ : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ Φ₂ pq 0
    let c₁ : Fin G.nx × Fin G.nv → ℝ := fun pq ↦ Φ₂ pq 1
    have hg_eq : ∀ n : ℕ, gTest n = c₀ + c₁ := fun _ ↦ rfl
    have hg_normSq : ∀ n : ℕ, xvNorm G (gTest n) ^ 2 = 2 := fun n ↦ by
      rw [xvNorm_sq_eq_xvInner, hg_eq n, xvInner_eq_qInner, ← Matrix.qNormSq_def,
        Matrix.qNormSq_add (by
          change (xvWeightMatrix G)ᵀ = xvWeightMatrix G
          simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
            (xvWeightMatrix_posDef G).posSemidef.1),
        ← xvNormSq_eq_qNormSq, ← xvNormSq_eq_qNormSq, xvNormSq_def, ← xvInner_eq_qInner]
      have h00 := hΦ₂_inner 0 0
      have h01 := hΦ₂_inner 0 1
      have h11 := hΦ₂_inner 1 1
      simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at h00 h01 h11
      change xvInner G c₀ c₀ + 2 * xvInner G c₀ c₁ + xvInner G c₁ c₁ = 2
      rw [h00, h01, h11]; norm_num
    have hproj₂ : ∀ n : ℕ, podProj G Φ₂ *ᵥ gTest n = gTest n := fun n ↦ by
      have ha : gTest n = Φ₂ *ᵥ ![1, 1] := by
        ext pq
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        simp [gTest]
      have horth_mat : Φ₂ᵀ * xvWeightMatrix G * Φ₂ = 1 :=
        ((isDiscreteOrthonormal_def G Φ₂).trans (Matrix.isQOrthonormal_def _ _)).mp hΦ₂
      rw [ha, podProj_def, Matrix.qOrthProj_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Matrix.mul_assoc Φ₂ᵀ (xvWeightMatrix G) Φ₂, horth_mat, Matrix.mul_one]
    have herr₂ : podProjSpaceTimeErr G Φ₂ testDt testNumSteps gTest = 0 := by
      rw [podProjSpaceTimeErr_def]
      simp_rw [hproj₂, sub_self, (xvNorm_eq_zero_iff G 0).mpr rfl, sq, mul_zero,
        Finset.sum_const_zero, zero_div, Real.sqrt_zero]
    have hproj₁ : ∀ n : ℕ, podProj G Φ₁ *ᵥ gTest n = c₀ := fun n ↦ by
      ext pq
      rw [podProj_def, Matrix.qOrthProj_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one]
      have hcoeff : ((Φ₁ᵀ * xvWeightMatrix G) *ᵥ gTest n) 0 = 1 := by
        rw [← Matrix.mulVec_mulVec]
        change (fun pq' ↦ Φ₁ pq' 0) ⬝ᵥ (xvWeightMatrix G *ᵥ gTest n) = 1
        rw [← Matrix.qInner_def, ← xvInner_eq_qInner, hg_eq n, xvInner_eq_qInner,
          Matrix.qInner_add_right, ← xvInner_eq_qInner, ← xvInner_eq_qInner]
        have hcol0 : (fun pq' ↦ Φ₁ pq' 0) = c₀ := funext fun pq' ↦ hnested pq' 0
        have h00 := hΦ₂_inner 0 0
        have h01 := hΦ₂_inner 0 1
        simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at h00 h01
        rw [hcol0]; change xvInner G c₀ c₀ + xvInner G c₀ c₁ = 1
        rw [h00, h01, add_zero]
      have hcol0pq : Φ₁ pq 0 = c₀ pq := hnested pq 0
      rw [hcoeff, hcol0pq, mul_one]
    have herr₁_pos : 0 < podProjSpaceTimeErr G Φ₁ testDt testNumSteps gTest := by
      rw [podProjSpaceTimeErr_def, Real.sqrt_pos]
      have hres_norm : ∀ n : ℕ, xvNorm G (gTest n - podProj G Φ₁ *ᵥ gTest n) ^ 2 = 1 := fun n ↦ by
        rw [hproj₁ n, hg_eq n, add_sub_cancel_left, xvNorm_sq_eq_xvInner]
        have h11 := hΦ₂_inner 1 1
        simp only [↓reduceIte] at h11
        exact h11
      simp_rw [hres_norm, hg_normSq]
      have hsum_pos : 0 < ∑ n ∈ Finset.Icc 1 testNumSteps, testDt * 1 := by
        have h1_mem : 1 ∈ Finset.Icc 1 testNumSteps := by
          rw [Finset.mem_Icc, testNumSteps_def]; omega
        refine Finset.sum_pos' (fun _ _ ↦ by positivity [testDt_pos])
          ⟨1, h1_mem, by positivity [testDt_pos]⟩
      have hden_g_pos : 0 < ∑ n ∈ Finset.Icc 1 testNumSteps, testDt * 2 :=
        hsum_pos.trans_le (Finset.sum_le_sum fun _ _ ↦ by linarith [testDt_pos])
      exact div_pos hsum_pos hden_g_pos
    rw [herr₂]
    exact herr₁_pos
  exact ⟨testDt_mul_testNumSteps, hmem, testNeutralityConst_pos,
    integral_testInitialRho_sub_testBackgroundEta_eq_zero, testInitialDist_pos vb,
    velMomentCont_testInitialDist_eq vb, hfluc,
    ⟨traj, ⟨hρ0, hg0, htraj, hden_pos, hself_st, hself_fin⟩,
      fun t ⟨htρ, htg, httraj, _⟩ ↦ huniq t ⟨htρ, htg, httraj⟩⟩,
    hChebyH0, hChebyH2, hΦ₂, hmono, hstrict⟩

end Witnesses

end Papers.arxiv_2610_25569
