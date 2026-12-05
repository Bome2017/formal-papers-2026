module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_01305.FastConsistency

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_01305.ConsistencyErrataHelpers

/-!
# Consistency Error Counterexamples for Theorem 2.4 (`arXiv:2605.01305`)

Machine-verified counterexamples on genuine canonical carriers (`NonuniformTimeGrid`,
`MeshStepRatioBound`, `MeshGradedRegularity`, `MeasureTheory.caputoDeriv`,
`soeApproximation_exists`, `fastConsistencyError`, and $C^3$ functions) refuting the two
printed inequalities in Theorem 2.4 (`\label{err_thm}`, lines 544–562) of Himanshu Kumar Dwivedi,
Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for
Nonlinear Fractional PDEs on Nonuniform Meshes* (`arXiv:2605.01305`,
<https://arxiv.org/abs/2605.01305>).

## Main declarations

* `Papers.«arxiv-2605.01305».erratum_theorem24_prefactor_counterexample`: counterexample on
  $T = 10000, K = 1, k = 1$ satisfying **M1** and **M2** where
  $\mathsf{C}^{(0,1)} |\Upsilon^1[v]| = 625$ exceeds both printed bounds of Theorem 2.4 ($202$
  and $400.04$) for every SOE rule.
* `Papers.«arxiv-2605.01305».erratum_theorem24_eps_prefactor_counterexample`: counterexample on
  $T = 10000, K = 100000$ ($\tau = 1/10$) with $v(t) = t$ and $\epsilon = 1/100$ showing that
  $\sum_{i=1}^K \mathsf{C}^{(K-i,K)} |\Upsilon^i[v]| > 1000$, refuting the un-prefactored
  $\epsilon$ term ($< 2$) in the printed graded-mesh bound of Theorem 2.4.

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3:
  - Theorem 2.4 (`\label{err_thm}`, lines 544–562).
-/

namespace Papers.arxiv_2605_01305

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-! ### 1. Counterexample 1: Missing Constant Prefactor in Theorem 2.4 -/

/-- Counterexample to both printed inequalities of Theorem 2.4 (`\label{err_thm}`, lines 554–561)
on the 1-step uniform mesh ($T = 10000, K = 1, k = 1, \alpha = 1/2, \upsilon = 1/2, C_v = 1$,
$\gamma = 1$) satisfying **M1** and **M2**, with $v \in C([0, 10000]) \cap C^3((0, 10000])$
satisfying $|v'(t)| \le 1 + t^{\upsilon - 1}$, $|v'''(t)| \le 1 + t^{\upsilon - 2}$, and
$|v'''(t)| \le 1 + t^{\upsilon - 3}$: at $t_{1-\theta} = 7500$, for every SOE rule $(s, \nu)$,
$\mathsf{C}^{(0,1)} |\Upsilon^1[v]| = 625$, strictly exceeding printed line 556 ($202$) and
printed line 560 ($400.04$) at tolerance $\epsilon = 1/100$. -/
theorem erratum_theorem24_prefactor_counterexample :
    let G := gradedTimeGrid (T := 10000) (by norm_num : (0 : ℝ) < 10000) le_rfl le_rfl
    let α : ℝ := 1 / 2
    let υ : ℝ := 1 / 2
    let Cv : ℝ := 1
    let ε : ℝ := 1 / 100
    let γ : ℝ := 1
    let v : ℝ → ℝ := fun t ↦ if t ≤ 7500 then t else t - (t - 7500) ^ 4 / (4 * 2500 ^ 3)
    let v' : ℝ → ℝ := fun t ↦ if t ≤ 7500 then 1 else 1 - (t - 7500) ^ 3 / 2500 ^ 3
    let v'' : ℝ → ℝ := fun t ↦ if t ≤ 7500 then 0 else -3 * (t - 7500) ^ 2 / 2500 ^ 3
    let v3 : ℝ → ℝ := fun t ↦ if t ≤ 7500 then 0 else -6 * (t - 7500) / 2500 ^ 3
    MeshStepRatioBound G ∧ MeshGradedRegularity G 1 1 2 ∧
      ContinuousOn v (Icc 0 10000) ∧
      (∀ t ∈ Ioc (0 : ℝ) 10000,
        HasDerivAt v (v' t) t ∧ HasDerivAt v' (v'' t) t ∧ HasDerivAt v'' (v3 t) t) ∧
      ContinuousOn v3 (Ioc 0 10000) ∧
      IntervalIntegrable (fun t ↦ t ^ 2 * |v3 t|) volume 0 10000 ∧
      (∀ t ∈ Ioc (0 : ℝ) 10000,
        |v' t| ≤ Cv * (1 + t ^ (υ - 1)) ∧
        |v3 t| ≤ Cv * (1 + t ^ (υ - 2)) ∧
        |v3 t| ≤ Cv * (1 + t ^ (υ - 3))) ∧
      (∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
        1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
        ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep 1 le_rfl le_rfl)
          (G.shiftedTimeLevel (offsetParam α) 1 le_rfl le_rfl),
          |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) ∧
      (∀ (Nq : ℕ) (s ν : Fin Nq → ℝ),
        complementaryKernel G α 1 1 le_rfl le_rfl le_rfl le_rfl *
          |fastConsistencyError G α s ν v 1 le_rfl le_rfl| = 625) ∧
      Cv * ((G.localStep 1 le_rfl le_rfl) ^ υ / υ +
          (ε / υ) * (G.timeLevel 1 le_rfl) ^ α * (max 1 (G.timeLevel 0 (by decide))) ^ 2) =
        202 ∧
      (Cv / (υ * (1 - α))) * (G.maxStep ^ min (γ * υ) 2 + ε) = 10001 / 25 ∧
      (202 : ℝ) < 625 ∧ (10001 / 25 : ℝ) < 625 := by
  intro G α υ Cv ε γ v v' v'' v3
  have hM1 := gradedTimeGrid_satisfies_M1 (by norm_num : (0 : ℝ) < 10000) le_rfl le_rfl
  have hM2 := gradedTimeGrid_one_satisfies_M2 (by norm_num : (0 : ℝ) < 10000) le_rfl
  have ht0 : G.timeLevel 0 (by decide) = 0 := by simp [G]
  have ht1 : G.timeLevel 1 le_rfl = 10000 := by simp [G]
  have hθ : offsetParam α = 1 / 4 := by norm_num [α, offsetParam_def]
  have ht1θ : G.shiftedTimeLevel (offsetParam α) 1 le_rfl le_rfl = 7500 := by
    rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, ht0, ht1]; norm_num
  have hτ1 : G.localStep 1 le_rfl le_rfl = 10000 := by
    rw [gradedTimeGrid_one_localStep (by norm_num) le_rfl 1 le_rfl le_rfl]; norm_num
  have hmax : G.maxStep = 10000 := by
    rw [gradedTimeGrid_one_maxStep (by norm_num) le_rfl]; norm_num
  have hv3_cont : Continuous v3 := continuous_ite_le continuous_const (by fun_prop) (by norm_num)
  have hsq10000 : (10000 : ℝ) ^ (1 / 2 : ℝ) = 100 := by
    rw [← Real.sqrt_eq_rpow, show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hM1, hM2,
    (continuous_ite_le (by fun_prop) (by fun_prop) (by norm_num)).continuousOn,
    ?_, hv3_cont.continuousOn,
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * |v3 t|) 0 10000),
    ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro t _
    have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y - (y - 7500) ^ 4 / (4 * 2500 ^ 3))
        (1 - (x - 7500) ^ 3 / 2500 ^ 3) x := fun x ↦
      ((hasDerivAt_id x).sub (((hasDerivAt_pow 4 (x - 7500)).comp x
        ((hasDerivAt_id x).sub_const 7500)).div_const (4 * 2500 ^ 3))).congr_deriv (by ring)
    have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - (y - 7500) ^ 3 / 2500 ^ 3)
        (-3 * (x - 7500) ^ 2 / 2500 ^ 3) x := fun x ↦
      ((hasDerivAt_const x 1).sub (((hasDerivAt_pow 3 (x - 7500)).comp x
        ((hasDerivAt_id x).sub_const 7500)).div_const (2500 ^ 3))).congr_deriv (by ring)
    have hd3 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -3 * (y - 7500) ^ 2 / 2500 ^ 3)
        (-6 * (x - 7500) / 2500 ^ 3) x := fun x ↦
      ((((hasDerivAt_pow 2 (x - 7500)).comp x
        ((hasDerivAt_id x).sub_const 7500)).const_mul (-3)).div_const (2500 ^ 3)).congr_deriv
        (by ring)
    exact ⟨hasDerivAt_ite_le hasDerivAt_id hd1 (by norm_num) (by norm_num) t,
      hasDerivAt_ite_le (fun x ↦ hasDerivAt_const x 1) hd2 (by norm_num) (by norm_num) t,
      hasDerivAt_ite_le (fun x ↦ hasDerivAt_const x 0) hd3 (by norm_num) (by norm_num) t⟩
  · intro t ht
    have hnn1 : 0 ≤ t ^ (υ - 1) := Real.rpow_nonneg ht.1.le _
    have hnn2 : 0 ≤ t ^ (υ - 2) := Real.rpow_nonneg ht.1.le _
    have hnn3 : 0 ≤ t ^ (υ - 3) := Real.rpow_nonneg ht.1.le _
    by_cases ht7 : t ≤ 7500
    · simp only [v', v3, ht7, ↓reduceIte, abs_one, abs_zero]
      dsimp [Cv]; exact ⟨by linarith, by linarith, by linarith⟩
    · have ht_gt : 7500 < t := not_le.mp ht7
      have hv'_le1 : |v' t| ≤ 1 := by
        simp only [v', ht7, ↓reduceIte]
        have hu0 : 0 ≤ (t - 7500) / 2500 := by linarith
        have hu1 : (t - 7500) / 2500 ≤ 1 := by linarith [ht.2]
        have hp : ((t - 7500) / 2500) ^ 3 ≤ 1 := pow_le_one₀ hu0 hu1
        rw [show 1 - (t - 7500) ^ 3 / 2500 ^ 3 = 1 - ((t - 7500) / 2500) ^ 3 by ring, abs_le]
        constructor <;> nlinarith [pow_nonneg hu0 3]
      have hv3_le1 : |v3 t| ≤ 1 := by
        simp only [v3, ht7, ↓reduceIte, abs_div, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (by norm_num : (0 : ℝ) < 2500 ^ 3),
          abs_of_pos (sub_pos.mpr ht_gt)]
        linarith [ht.2]
      dsimp [Cv]; exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨_, _, hSOE⟩ := soeApproximation_exists
    obtain ⟨Nq, s, ν, hNq, hs, hν, herr, _⟩ :=
      hSOE (1 / 2) (1 / 100) 7500 7500
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    refine ⟨Nq, s, ν, hNq, hs, hν, fun t ht ↦ ?_⟩
    rw [show (1 - offsetParam α) * G.localStep 1 le_rfl le_rfl = 7500 by rw [hθ, hτ1]; norm_num,
      ht1θ] at ht
    exact herr t ht
  · intro Nq s ν
    have ha01 : alikhanovA G α 1 1 le_rfl le_rfl le_rfl le_rfl =
        (2 * Real.sqrt 7500 / 10000) / Real.sqrt Real.pi := by
      rw [alikhanovA_half_self_eq G 1 le_rfl le_rfl ht0 ht1θ hτ1 (by norm_num)
        (by rw [ht1]; norm_num), sub_zero]
    have hC01 : complementaryKernel G α 1 1 le_rfl le_rfl le_rfl le_rfl =
        1 / ((2 * Real.sqrt 7500 / 10000) / Real.sqrt Real.pi) := by
      rw [complementaryKernel_diag, alikhanovKernel_one, ha01]
    have hcap : MeasureTheory.caputoDeriv α 0 v 7500 =
        2 * Real.sqrt 7500 / Real.sqrt Real.pi := by
      rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def]
      have hcongr : (∫ s in Ioo (0 : ℝ) 7500,
          ((7500 - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv v s) =
          ∫ s in Ioo (0 : ℝ) 7500, rlKernel (1 - 1 / 2) (7500 - s) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hev : ∀ᶠ x in 𝓝 s, v x = x :=
          (eventually_lt_nhds hs.2).mono fun x hx ↦ ite_eq_left_iff.mpr (fun hn ↦ (hn hx.le).elim)
        have hdv : deriv v s = 1 := ((hasDerivAt_id s).congr_of_eventuallyEq hev).deriv
        rw [smul_eq_mul, hdv, mul_one, rlKernel_def]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (a := 0) (b := 7500) (by norm_num),
        integral_rlKernel_half_to_endpoint (a := 0) (c := 7500) (by norm_num), sub_zero]
    have hfast : fastAlikhanovCaputo G α s ν
        (fun j ↦ if hj : j ≤ 1 then v (G.timeLevel j hj) else 0) 1 le_rfl le_rfl =
        (9375 / 10000) * (2 * Real.sqrt 7500 / Real.sqrt Real.pi) := by
      rw [fastAlikhanovCaputo_def]
      have hsum0 : ∑ l : Fin Nq, ν l * soeHistoryState G α (s l)
          (fun j ↦ if hj : j ≤ 1 then v (G.timeLevel j hj) else 0) (1 - 1) le_rfl = 0 := by
        simp [soeHistoryState_zero]
      have hbd1 : backwardDiff (fun j ↦ if hj : j ≤ 1 then v (G.timeLevel j hj) else 0) 1 =
          9375 := by
        rw [backwardDiff_def]
        simp only [le_rfl, ↓reduceDIte, Nat.sub_self, zero_le, ht1, ht0]; norm_num [v]
      rw [hsum0, add_zero, hbd1, ha01]; ring
    have hfce : fastConsistencyError G α s ν v 1 le_rfl le_rfl =
        (625 / 10000) * (2 * Real.sqrt 7500 / Real.sqrt Real.pi) := by
      rw [fastConsistencyError_def, ht1θ, hcap, hfast]; ring
    have hfce_pos : 0 < fastConsistencyError G α s ν v 1 le_rfl le_rfl := by
      rw [hfce]; positivity
    rw [hC01, abs_of_pos hfce_pos, hfce]
    have h7500 : Real.sqrt 7500 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  · rw [hτ1, ht1, ht0, show (max 1 (0 : ℝ)) = 1 by norm_num]
    dsimp [Cv, υ, ε, α]; rw [hsq10000]; norm_num
  · rw [hmax, (show min (γ * υ) 2 = 1 / 2 by norm_num [γ, υ])]
    dsimp [Cv, υ, ε, α]; rw [hsq10000]; norm_num

/-! ### 2. Counterexample 2: Missing Horizon-Dependent `ε` Prefactor in Theorem 2.4 -/

/-- Counterexample to the un-prefactored $\epsilon$ term in the graded-mesh bound of Theorem 2.4
(`\label{err_thm}`, line 560) on a fine uniform mesh ($T = 10000, K = 100000, \tau = 1/10$,
$\alpha = 1/2, \upsilon = 1/2, C_v = 1, \gamma = 1, \epsilon = 1/100$) with $v(t) = t$: perturbing
`soeApproximation_exists` by $(1/100000, \frac{9}{10}\epsilon)$ gives
$\sum_{i=1}^K \mathsf{C}^{(K-i,K)} |\Upsilon^i[v]| > 1000$, strictly exceeding the printed RHS
$\frac{C_v}{\upsilon(1 - \alpha)} (\tau^{\min(\gamma\upsilon, 2)} + \epsilon) < 2$. -/
theorem erratum_theorem24_eps_prefactor_counterexample :
    let G := gradedTimeGrid (T := 10000) (by norm_num : (0 : ℝ) < 10000) (by decide : 1 ≤ 100000)
      le_rfl
    let α : ℝ := 1 / 2
    let υ : ℝ := 1 / 2
    let Cv : ℝ := 1
    let ε : ℝ := 1 / 100
    let γ : ℝ := 1
    let v : ℝ → ℝ := fun t ↦ t
    let v' : ℝ → ℝ := fun _ ↦ 1
    let v'' : ℝ → ℝ := fun _ ↦ 0
    let v3 : ℝ → ℝ := fun _ ↦ 0
    ∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
      1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
      (∀ i (hi1 : 1 ≤ i) (hiK : i ≤ 100000),
        ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep i hi1 hiK)
          (G.shiftedTimeLevel (offsetParam α) i hi1 hiK),
        |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) ∧
      MeshStepRatioBound G ∧ MeshGradedRegularity G 1 1 2 ∧ G.maxStep = 1 / 10 ∧
      ContinuousOn v (Icc 0 10000) ∧
      (∀ t ∈ Ioc (0 : ℝ) 10000,
        HasDerivAt v (v' t) t ∧ HasDerivAt v' (v'' t) t ∧ HasDerivAt v'' (v3 t) t) ∧
      (∀ t ∈ Ioc (0 : ℝ) 10000,
        |v' t| ≤ Cv * (1 + t ^ (υ - 1)) ∧
        |v3 t| ≤ Cv * (1 + t ^ (υ - 2)) ∧
        |v3 t| ≤ Cv * (1 + t ^ (υ - 3))) ∧
      (Cv / (υ * (1 - α))) * (G.maxStep ^ min (γ * υ) 2 + ε) < 2 ∧
      (1000 : ℝ) <
        ∑ i ∈ (Finset.Icc 1 100000).attach,
          complementaryKernel G α 100000 i.1 (by decide) le_rfl
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError G α s ν v i.1
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2| ∧
      (Cv / (υ * (1 - α))) * (G.maxStep ^ min (γ * υ) 2 + ε) <
        ∑ i ∈ (Finset.Icc 1 100000).attach,
          complementaryKernel G α 100000 i.1 (by decide) le_rfl
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError G α s ν v i.1
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2| := by
  intro G α υ Cv ε γ v v' v'' v3
  obtain ⟨_, _, hSOE⟩ := soeApproximation_exists
  obtain ⟨Nq₀, s₀, ν₀, _, hs₀, hν₀, herr₀, _⟩ :=
    hSOE (1 / 2) (ε / 20) (3 / 40) 10000
      (by norm_num) (by norm_num) (by norm_num [ε]) (by norm_num [ε]) (by norm_num) (by norm_num)
  obtain ⟨hNq, hs, hν, _, hpert_err⟩ :=
    soeSurrogate_perturb_err s₀ ν₀ (by norm_num : (0 : ℝ) < 1 / 100000)
      (by norm_num [ε]) (by norm_num : (0 : ℝ) ≤ 3 / 40) hs₀ hν₀ herr₀
  let s : Fin (Nq₀ + 1) → ℝ := Fin.cons (1 / 100000) s₀
  let ν : Fin (Nq₀ + 1) → ℝ := Fin.cons ((9 / 10) * ε) ν₀
  have hM1 := gradedTimeGrid_satisfies_M1 (by norm_num : (0 : ℝ) < 10000)
    (by decide : 1 ≤ 100000) le_rfl
  have hM2 := gradedTimeGrid_one_satisfies_M2 (by norm_num : (0 : ℝ) < 10000)
    (by decide : 1 ≤ 100000)
  have hmax : G.maxStep = 1 / 10 := by
    rw [gradedTimeGrid_one_maxStep (by norm_num) (by decide : 1 ≤ 100000)]; norm_num
  have hrhs_lt2 : (Cv / (υ * (1 - α))) * (G.maxStep ^ min (γ * υ) 2 + ε) < 2 := by
    rw [hmax, (show min (γ * υ) 2 = 1 / 2 by norm_num [γ, υ]), ← Real.sqrt_eq_rpow]
    have hsq10 : 3 < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hinv : Real.sqrt (1 / 10 : ℝ) < 1 / 3 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
        one_div_lt_one_div (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
      exact hsq10
    dsimp [Cv, υ, α, ε]; linarith
  have hverr_tail : ∀ i (hi1 : 50001 ≤ i) (hiK : i ≤ 100000),
      (38 : ℝ) ≤ |fastConsistencyError G α s ν v i (by omega) hiK| := by
    intro i hi1 hiK
    have hi1' : 1 ≤ i := by omega
    have hv_eq : v = fun t : ℝ ↦ 1 * t := by ext t; simp [v]
    let a := G.timeLevel (i - 1) ((Nat.sub_le i 1).trans hiK)
    let tS := G.shiftedTimeLevel (offsetParam α) i hi1' hiK
    have ha_ge : (5000 : ℝ) ≤ a := by
      dsimp only [a]; rw [gradedTimeGrid_timeLevel, Real.rpow_one]
      have him1 : (50000 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 50000 ≤ i - 1)
      nlinarith
    have hθ : (1 - offsetParam α) = 3 / 4 := by norm_num [α, offsetParam_def]
    have hτi : G.localStep i hi1' hiK = 1 / 10 := by
      rw [gradedTimeGrid_one_localStep (by norm_num) (by decide : 1 ≤ 100000) i hi1' hiK]; norm_num
    have hts_le : tS ≤ 10000 :=
      (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) i hi1' hiK
        (offsetParam_pos (by norm_num))).le.trans (G.timeLevel_le_T i hiK)
    have hts_sub : tS - a = 3 / 40 := by
      dsimp only [tS, a]; rw [G.shiftedTimeLevel_sub_eq, hθ, hτi]; norm_num
    have hmem : ∀ ξ ∈ Icc (0 : ℝ) a, tS - ξ ∈ Icc (3 / 40 : ℝ) 10000 := fun ξ hξ ↦
      ⟨by linarith [hξ.2, hts_sub], by linarith [hξ.1, hts_le]⟩
    have hlb := fastConsistencyError_linear_perturb_lb G (s₀ := s₀) (ν₀ := ν₀)
      (sApp := 1 / 100000) (ε := ε) (a₀ := 3 / 40) (T₀ := 10000) (c := 9 / 10) (M := 1)
      (by norm_num [ε]) zero_le_one herr₀ i hi1' hiK hmem
      (fun ξ hξ ↦ by
        have h1 : (-1 / 10 : ℝ) ≤ -(1 / 100000) * (tS - ξ) := by nlinarith [(hmem ξ hξ).2]
        have h2 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
          linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
        exact h2.trans (Real.exp_le_exp.mpr h1))
    rw [hv_eq]
    have h38 : (38 : ℝ) ≤ ((9 / 10 : ℝ) * (9 / 10) - 1 / 20) * 1 * a * ε := by
      dsimp [ε]; nlinarith
    exact h38.trans hlb
  have hC_tail_sum : 25 * Real.sqrt Real.pi ≤
      ∑ i ∈ (Finset.Icc 50001 100000).attach,
        complementaryKernel G α 100000 i.1 (by decide) le_rfl
          (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2 := by
    have hlb := uniform_tail_complementary_sum_lb (by norm_num : (0 : ℝ) < 10000)
      (by decide : 1 ≤ 50000) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hval : ((50000 : ℕ) : ℝ) *
        (((10000 : ℝ) / ((2 * 50000 : ℕ) : ℝ)) * Real.Gamma (2 - (1 / 2 : ℝ))) /
        (10000 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 25 * Real.sqrt Real.pi := by
      rw [show (2 - (1 / 2 : ℝ)) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num; ring
    exact hval ▸ hlb
  have hsum_gt : (1000 : ℝ) <
      ∑ i ∈ (Finset.Icc 1 100000).attach,
        complementaryKernel G α 100000 i.1 (by decide) le_rfl
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
        |fastConsistencyError G α s ν v i.1
          (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2| := by
    let g : ℕ → ℝ := fun i ↦
      if hi : 1 ≤ i ∧ i ≤ 100000 then
        complementaryKernel G α 100000 i (by decide) le_rfl hi.1 hi.2 *
          |fastConsistencyError G α s ν v i hi.1 hi.2|
      else 0
    have hsub : ∑ i ∈ Finset.Icc 50001 100000, g i ≤ ∑ i ∈ Finset.Icc 1 100000, g i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by decide) le_rfl)
        fun i _ _ ↦ by
          by_cases hi : 1 ≤ i ∧ i ≤ 100000
          · simp only [g, hi]
            exact mul_nonneg (complementaryKernel_pos G hM1 (by norm_num) (by norm_num)
              100000 i (by decide) le_rfl hi.1 hi.2).le (abs_nonneg _)
          · simp [g, hi]
    have hfull : (∑ i ∈ Finset.Icc 1 100000, g i) =
        ∑ i ∈ (Finset.Icc 1 100000).attach,
          complementaryKernel G α 100000 i.1 (by decide) le_rfl
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError G α s ν v i.1
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2| := by
      rw [← Finset.sum_attach (Finset.Icc 1 100000) g]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := Finset.mem_Icc.mp i.2
      simp only [g, hi.1, hi.2, and_self, ↓reduceDIte]
    have htail : 38 * (25 * Real.sqrt Real.pi) ≤ ∑ i ∈ Finset.Icc 50001 100000, g i := by
      calc 38 * (25 * Real.sqrt Real.pi)
          ≤ 38 * ∑ i ∈ (Finset.Icc 50001 100000).attach,
              complementaryKernel G α 100000 i.1 (by decide) le_rfl
                (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2 :=
            mul_le_mul_of_nonneg_left hC_tail_sum (by norm_num)
        _ = ∑ i ∈ (Finset.Icc 50001 100000).attach,
              38 * complementaryKernel G α 100000 i.1 (by decide) le_rfl
                (by have := (Finset.mem_Icc.mp i.2).1; omega) (Finset.mem_Icc.mp i.2).2 :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ (Finset.Icc 50001 100000).attach, g i.1 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi := Finset.mem_Icc.mp i.2
            have hi1 : 1 ≤ i.1 := by omega
            have hCi_nn : 0 ≤ complementaryKernel G α 100000 i.1 (by decide) le_rfl hi1 hi.2 :=
              (complementaryKernel_pos G hM1 (by norm_num) (by norm_num) 100000 i.1
                (by decide) le_rfl hi1 hi.2).le
            simp only [g, hi1, hi.2, and_self, ↓reduceDIte]
            rw [mul_comm (38 : ℝ)]
            exact mul_le_mul_of_nonneg_left (hverr_tail i.1 hi.1 hi.2) hCi_nn
        _ = ∑ i ∈ Finset.Icc 50001 100000, g i := Finset.sum_attach _ _
    have h950 : (1000 : ℝ) < 38 * (25 * Real.sqrt Real.pi) := by
      have h1 := sqrt_mul_lt_of_sq_lt 950 3 1000 (by norm_num) (by norm_num)
      have hpi3 : Real.sqrt 3 < Real.sqrt Real.pi :=
        Real.sqrt_lt_sqrt (by norm_num) Real.pi_gt_three
      nlinarith only [h1, hpi3]
    linarith [hsub, hfull, htail, h950]
  refine ⟨Nq₀ + 1, s, ν, hNq, hs, hν, ?_, hM1, hM2, hmax,
    (by fun_prop : Continuous v).continuousOn, ?_, ?_, hrhs_lt2, hsum_gt,
    hrhs_lt2.trans (lt_trans (by norm_num) hsum_gt)⟩
  · intro i hi1 hiK t ht
    have hθ : (1 - offsetParam α) = 3 / 4 := by norm_num [α, offsetParam_def]
    have hτi : G.localStep i hi1 hiK = 1 / 10 := by
      rw [gradedTimeGrid_one_localStep (by norm_num) (by decide : 1 ≤ 100000) i hi1 hiK]; norm_num
    have hts : G.shiftedTimeLevel (offsetParam α) i hi1 hiK ≤ 10000 :=
      (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) i hi1 hiK
        (offsetParam_pos (by norm_num))).le.trans (G.timeLevel_le_T i hiK)
    exact hpert_err t ⟨by rw [hθ, hτi] at ht; linarith [ht.1], ht.2.trans hts⟩
  · intro t _; exact ⟨hasDerivAt_id t, hasDerivAt_const t (1 : ℝ), hasDerivAt_const t (0 : ℝ)⟩
  · intro t ht
    have hnn1 : 0 ≤ t ^ (υ - 1) := Real.rpow_nonneg ht.1.le _
    have hnn2 : 0 ≤ t ^ (υ - 2) := Real.rpow_nonneg ht.1.le _
    have hnn3 : 0 ≤ t ^ (υ - 3) := Real.rpow_nonneg ht.1.le _
    dsimp [v', v3, Cv]; simp only [abs_one, abs_zero]
    exact ⟨by linarith, by linarith, by linarith⟩

end

end Papers.arxiv_2605_01305
