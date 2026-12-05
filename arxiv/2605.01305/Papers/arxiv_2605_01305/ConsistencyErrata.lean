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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2605_01305.ConsistencyErrataHelpers

/-!
# Consistency Error Counterexamples for Lemma 2.3 (`arXiv:2605.01305`)

Machine-verified counterexamples on genuine canonical carriers (`NonuniformTimeGrid`,
`MeshStepRatioBound`, `MeshGradedRegularity`, `MeasureTheory.caputoDeriv`,
`soeApproximation_exists`, `fastConsistencyError`, and $C^3$ functions) refuting three printed
claims in Lemma 2.3 (`\label{lemma23}`, lines 511–538) of Himanshu Kumar Dwivedi, Matthias
Ehrhardt, and Rajeev, *Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear
Fractional PDEs on Nonuniform Meshes* (`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>).

## Main declarations

* `Papers.«arxiv-2605.01305».erratum_lemma23_local_upper_limit`: counterexample on $T = 1, K = 1$
  for $v(t) = t^3$ showing that the printed upper limit $t_{k-1}$ in the second integral of
  $\mathcal{G}_{\mathrm{loc}}^k$ produces $-9/4 < 0$ and $\mathcal{G}_{\mathrm{loc}}^1 = -3 < 0$,
  whereas `peanoLocBound` with upper limit $t_1$ equals $3/2 > 0$.
* `Papers.«arxiv-2605.01305».erratum_lemma23_global_index_counterexample`: counterexample on a
  uniform mesh ($T = 3, K = 3$) with $v(t) = (1 - t)^4 \mathbf{1}_{t \le 1}$ at $k = 2$ and
  $\epsilon = 1/1000$, refuting the printed global convolution RHS where index $i$ is replaced by
  $k$ ($\mathcal{G}_{\mathrm{loc}}^2 = \mathcal{G}_{\mathrm{his}}^2 = 0$, printed RHS
  $48\sqrt{2}\epsilon < 3/35$), and recording the out-of-range index $k + 1$ at $k = K$.
* `Papers.«arxiv-2605.01305».erratum_lemma23_first_deriv_and_prefactor_counterexample`:
  counterexample on $T = 1, K = 4, k = 4$ obtained by perturbing `soeApproximation_exists` with
  one slow-decaying exponential, proving both that the printed bounds fail without a $|v'|$
  hypothesis ($v(t) = 10t$) and that the printed unit prefactor fails even when $|v'|$ holds
  ($v(t) = t$, $C_v = 1/2$, $\upsilon = 15/16$).

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.3:
  - Lemma 2.3 (`\label{lemma23}`, lines 511–538).
-/

namespace Papers.arxiv_2605_01305

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

/-! ### 1. Counterexample 1: Local Upper Integration Limit in Lemma 2.3 -/

/-- Counterexample on the uniform 1-step grid ($T = 1, K = 1, k = 1$) with $v(t) = t^3$
($v'''(t) = 6$) showing that the printed upper limit $t_{k-1} = 0$ in the second integral of
$\mathcal{G}_{\mathrm{loc}}^k$ yields $-9/4 < 0$ and $\mathcal{G}_{\mathrm{loc}}^1 = -3 < 0$,
whereas `peanoLocBound` with upper limit $t_1 = 1$ equals $3/2 > 0$. -/
theorem erratum_lemma23_local_upper_limit :
    let G := gradedTimeGrid (T := 1) zero_lt_one le_rfl le_rfl
    let v : ℝ → ℝ := fun t ↦ t ^ 3
    let v3 : ℝ → ℝ := fun _ ↦ 6
    let t₀ := G.timeLevel 0 (by decide)
    let t₁ := G.timeLevel 1 le_rfl
    let tMid := (t₀ + t₁) / 2
    let τ₁ := G.localStep 1 le_rfl le_rfl
    let printedSecond := ∫ s in tMid..t₀, (t₁ - s) * |v3 s|
    let printedLoc := (3 / 2 : ℝ) * ((∫ s in t₀..tMid, (s - t₀) ^ 2 * |v3 s|) + τ₁ * printedSecond)
    MeshStepRatioBound G ∧ MeshGradedRegularity G 1 1 2 ∧
      (∀ t : ℝ, deriv (deriv (deriv v)) t = v3 t) ∧
      printedSecond = -9 / 4 ∧ printedSecond < 0 ∧
      printedLoc = -3 ∧ printedLoc < 0 ∧ ¬ (0 ≤ printedLoc) ∧
      peanoLocBound G v3 1 le_rfl le_rfl = 3 / 2 ∧
      0 < peanoLocBound G v3 1 le_rfl le_rfl := by
  intro G v v3 t₀ t₁ tMid τ₁ printedSecond printedLoc
  have hM1 := gradedTimeGrid_satisfies_M1 zero_lt_one le_rfl le_rfl
  have hM2 := gradedTimeGrid_one_satisfies_M2 zero_lt_one le_rfl
  have hv3 : ∀ t : ℝ, deriv (deriv (deriv v)) t = v3 t := by
    intro t
    have h1 : deriv v = fun x : ℝ ↦ 3 * x ^ 2 := funext fun x ↦ by
      simp [v]
    have h2 : deriv (deriv v) = fun x : ℝ ↦ 6 * x := funext fun x ↦ by
      rw [h1]
      have hd := ((hasDerivAt_pow 2 x).const_mul 3).deriv
      convert hd using 1; ring
    rw [h2]; simp [v3]
  have ht₀ : t₀ = 0 := by simp [t₀, G]
  have ht₁ : t₁ = 1 := by simp [t₁, G]
  have htMid : tMid = 1 / 2 := by dsimp [tMid]; rw [ht₀, ht₁]; norm_num
  have hτ₁ : τ₁ = 1 := by
    dsimp [τ₁]; rw [gradedTimeGrid_one_localStep zero_lt_one le_rfl 1 le_rfl le_rfl]; norm_num
  have hI1 : ∫ s in t₀..tMid, (s - t₀) ^ 2 * |v3 s| = 1 / 4 := by
    rw [ht₀, htMid]
    have hcongr : (fun s : ℝ ↦ (s - 0) ^ 2 * |v3 s|) = fun s ↦ 6 * s ^ 2 := by
      ext s; simp [v3]; ring
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (6 * s ^ 2) s :=
      fun s _ ↦ ((hasDerivAt_pow 3 s).const_mul 2).congr_deriv (by ring)
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    norm_num
  have hderiv2 : ∀ a b : ℝ, ∀ s ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -3 * (1 - x) ^ 2) (6 * (1 - s)) s := fun _ _ s _ ↦ by
    have h := (((hasDerivAt_sub_const_id 1 s).pow 2).const_mul (-3 : ℝ))
    exact h.congr_deriv (by ring)
  have hI2_true : ∫ s in tMid..t₁, (t₁ - s) * |v3 s| = 3 / 4 := by
    rw [htMid, ht₁]
    have hcongr : (fun s : ℝ ↦ (1 - s) * |v3 s|) = fun s ↦ 6 * (1 - s) := by
      ext s; simp [v3]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv2 (1 / 2) 1)
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    norm_num
  have hI2_printed : printedSecond = -9 / 4 := by
    dsimp only [printedSecond]; rw [htMid, ht₀, ht₁]
    have hcongr : (fun s : ℝ ↦ (1 - s) * |v3 s|) = fun s ↦ 6 * (1 - s) := by
      ext s; simp [v3]; ring
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv2 (1 / 2) 0)
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
    norm_num
  have hloc_printed : printedLoc = -3 := by
    dsimp only [printedLoc]; rw [hI1, hτ₁, hI2_printed]; norm_num
  have hloc_true : peanoLocBound G v3 1 le_rfl le_rfl = 3 / 2 := by
    rw [peanoLocBound_def]; change (3 / 2 : ℝ) * ((∫ s in t₀..tMid, _) + τ₁ * _) = 3 / 2
    rw [hI1, hτ₁, hI2_true]; norm_num
  refine ⟨hM1, hM2, hv3, hI2_printed, by linarith, hloc_printed, by linarith, by linarith,
    hloc_true, by linarith⟩

/-! ### 2. Counterexample 2: Index Mismatch and Out-of-Range Bound in Lemma 2.3 -/

private lemma integral_one_sub_cu_mul_rlKernel_half :
    ∫ s in (0 : ℝ)..(3 / 4 : ℝ), rlKernel (1 - 1 / 2) (3 / 4 - s) * (-4 * (1 - s) ^ 3) =
      -(29 * Real.sqrt 3) / (35 * Real.sqrt Real.pi) := by
  let P : ℝ → ℝ := fun s ↦
    1 / 64 + (1 / 16) * (3 / 4 - s) + (3 / 20) * (3 / 4 - s) ^ 2 + (1 / 7) * (3 / 4 - s) ^ 3
  let F : ℝ → ℝ := fun s ↦ (8 / Real.sqrt Real.pi) * Real.sqrt (3 / 4 - s) * P s
  have hcont : ContinuousOn F (Icc (0 : ℝ) (3 / 4)) := by fun_prop
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) (3 / 4),
      HasDerivAt F (rlKernel (1 - 1 / 2) (3 / 4 - s) * (-4 * (1 - s) ^ 3)) s := by
    intro s hs
    have hcs : 0 < 3 / 4 - s := sub_pos.mpr hs.2
    have h1 := hasDerivAt_sub_const_id (3 / 4) s
    have hsq : HasDerivAt (fun x : ℝ ↦ Real.sqrt (3 / 4 - x))
        (-1 / (2 * Real.sqrt (3 / 4 - s))) s := h1.sqrt hcs.ne'
    have hP : HasDerivAt P
        (0 + (1 / 16) * (-1) + (3 / 20) * (2 * (3 / 4 - s) ^ 1 * (-1)) +
          (1 / 7) * (3 * (3 / 4 - s) ^ 2 * (-1))) s := by
      have hp2 : HasDerivAt (fun x : ℝ ↦ (3 / 4 - x) ^ 2) (2 * (3 / 4 - s) ^ 1 * (-1)) s :=
        (hasDerivAt_pow 2 (3 / 4 - s)).comp s h1
      have hp3 : HasDerivAt (fun x : ℝ ↦ (3 / 4 - x) ^ 3) (3 * (3 / 4 - s) ^ 2 * (-1)) s :=
        (hasDerivAt_pow 3 (3 / 4 - s)).comp s h1
      exact (((hasDerivAt_const s (1 / 64)).add (h1.const_mul (1 / 16))).add
        (hp2.const_mul (3 / 20))).add (hp3.const_mul (1 / 7))
    have hF : HasDerivAt F
        ((8 / Real.sqrt Real.pi) * (-1 / (2 * Real.sqrt (3 / 4 - s))) * P s +
          (8 / Real.sqrt Real.pi) * Real.sqrt (3 / 4 - s) *
            (0 + (1 / 16) * (-1) + (3 / 20) * (2 * (3 / 4 - s) ^ 1 * (-1)) +
              (1 / 7) * (3 * (3 / 4 - s) ^ 2 * (-1)))) s :=
      (hsq.const_mul (8 / Real.sqrt Real.pi)).mul hP
    rw [rlKernel_half_eq hcs]
    refine hF.congr_deriv ?_
    set u := Real.sqrt (3 / 4 - s)
    have hsq_ne : u ≠ 0 := (Real.sqrt_pos.mpr hcs).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq2 : 3 / 4 - s = u ^ 2 := (Real.sq_sqrt hcs.le).symm
    have h1ms : 1 - s = 1 / 4 + u ^ 2 := by linarith
    dsimp only [P]; rw [hsq2, h1ms]; field_simp; ring
  have hint : IntervalIntegrable
      (fun s ↦ rlKernel (1 - 1 / 2) (3 / 4 - s) * (-4 * (1 - s) ^ 3)) volume 0 (3 / 4) :=
    (intervalIntegrable_rlKernel_sub (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num) le_rfl)
      |>.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint]
  have hF0 : F 0 = (29 * Real.sqrt 3) / (35 * Real.sqrt Real.pi) := by
    dsimp only [F, P]
    rw [sub_zero, sqrt_div_sq (3 / 4 : ℝ) 3 2 (by norm_num) (by norm_num) (by norm_num)]
    ring
  have hF34 : F (3 / 4) = 0 := by dsimp only [F, P]; simp
  rw [hF34, hF0]; ring

/-- Counterexample to the printed global convolution inequality of Lemma 2.3 (`\label{lemma23}`,
lines 534–537) on the uniform 3-step mesh ($T = 3, K = 3$, $\alpha = 1/2$, $\upsilon = 1/2$) with
$v(t) = (1 - t)^4 \mathbf{1}_{t \le 1} \in C([0, 3]) \cap C^3((0, 3])$: at $k = 2$, $v \equiv 0$ on
$[1, 3]$ forces $\mathcal{G}_{\mathrm{loc}}^2 = \mathcal{G}_{\mathrm{his}}^2 = 0$, leaving only
$48\sqrt{2}\epsilon$ on the printed RHS, whereas at tolerance $\epsilon = 1/1000$ the first term
$\mathsf{C}^{(1,2)} |\Upsilon^1[v]|$ alone equals $3/35 > 48\sqrt{2}\epsilon$ (independent of the
SOE rule since step $1$ has an empty history sum). Moreover, at $k = K = 3$ the printed upper
summation index $i = k$ invokes $\mathcal{G}_{\mathrm{his}}^3$, referencing $t_4$ out of bounds. -/
theorem erratum_lemma23_global_index_counterexample :
    let G := gradedTimeGrid (T := 3) zero_lt_three (by decide : 1 ≤ 3) le_rfl
    let α : ℝ := 1 / 2
    let υ : ℝ := 1 / 2
    let Cv : ℝ := 24
    let ε : ℝ := 1 / 1000
    let v : ℝ → ℝ := fun t ↦ if t ≤ 1 then (1 - t) ^ 4 else 0
    let v' : ℝ → ℝ := fun t ↦ if t ≤ 1 then -4 * (1 - t) ^ 3 else 0
    let v'' : ℝ → ℝ := fun t ↦ if t ≤ 1 then 12 * (1 - t) ^ 2 else 0
    let v3 : ℝ → ℝ := fun t ↦ if t ≤ 1 then -24 * (1 - t) else 0
    ∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
      1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
      (∀ i (hi1 : 1 ≤ i) (hi3 : i ≤ 3),
        ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep i hi1 hi3)
          (G.shiftedTimeLevel (offsetParam α) i hi1 hi3),
        |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) ∧
      MeshStepRatioBound G ∧ MeshGradedRegularity G 1 1 2 ∧
      ContinuousOn v (Icc 0 3) ∧
      (∀ t ∈ Ioc (0 : ℝ) 3,
        HasDerivAt v (v' t) t ∧ HasDerivAt v' (v'' t) t ∧ HasDerivAt v'' (v3 t) t) ∧
      ContinuousOn v3 (Ioc 0 3) ∧
      IntervalIntegrable (fun t ↦ t ^ 2 * |v3 t|) volume 0 3 ∧
      (∀ t ∈ Ioc (0 : ℝ) 3, |v' t| ≤ Cv * (1 + t ^ (υ - 1)) ∧ |v3 t| ≤ Cv * (1 + t ^ (υ - 2))) ∧
      fastConsistencyError G α s ν v 1 le_rfl (by decide) =
        (6 * Real.sqrt 3) / (35 * Real.sqrt Real.pi) ∧
      0 < fastConsistencyError G α s ν v 1 le_rfl (by decide) ∧
      complementaryKernel G α 2 1 (by decide) (by decide) le_rfl (by decide) *
        |fastConsistencyError G α s ν v 1 le_rfl (by decide)| = 3 / 35 ∧
      peanoLocBound G v3 2 (by decide) (by decide) = 0 ∧
      peanoHisBound G v3 2 (by decide) le_rfl = 0 ∧
      (∑ i ∈ (Finset.Icc 1 2).attach,
          complementaryKernel G α 2 i.1 (by decide) (by decide)
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α 2 2 (by decide) (by decide) (by decide) le_rfl *
          peanoLocBound G v3 2 (by decide) (by decide)) +
        (∑ i ∈ (Finset.Icc 1 2).attach,
          complementaryKernel G α 2 i.1 (by decide) (by decide)
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α 2 2 (by decide) (by decide) (by decide) le_rfl *
          peanoHisBound G v3 2 (by decide) le_rfl) +
        (Cv / υ) * (G.timeLevel 2 (by decide)) ^ α *
          (max 1 (G.timeLevel 1 (by decide))) ^ 2 * ε =
        48 * Real.sqrt 2 * ε ∧
      48 * Real.sqrt 2 * ε <
        ∑ i ∈ (Finset.Icc 1 2).attach,
          complementaryKernel G α 2 i.1 (by decide) (by decide)
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError G α s ν v i.1
            (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (by decide))| ∧
      ¬ (3 + 1 ≤ 3) := by
  intro G α υ Cv ε v v' v'' v3
  obtain ⟨_, _, hSOE⟩ := soeApproximation_exists
  obtain ⟨Nq, s, ν, hNq, hs, hν, herr, _⟩ :=
    hSOE (1 / 2) (1 / 1000) (3 / 4) 3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM1 := gradedTimeGrid_satisfies_M1 zero_lt_three (by decide : 1 ≤ 3) le_rfl
  have hM2 := gradedTimeGrid_one_satisfies_M2 zero_lt_three (by decide : 1 ≤ 3)
  have ht0 : G.timeLevel 0 (by decide) = 0 := by simp [G]
  have ht1 : G.timeLevel 1 (by decide) = 1 := by simp [G]
  have ht2 : G.timeLevel 2 (by decide) = 2 := by simp [G]; norm_num
  have ht3 : G.timeLevel 3 le_rfl = 3 := by simp [G]
  have hθ : offsetParam α = 1 / 4 := by norm_num [α, offsetParam_def]
  have ht1θ : G.shiftedTimeLevel (offsetParam α) 1 le_rfl (by decide) = 3 / 4 := by
    rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, ht0, ht1]; norm_num
  have ht2θ : G.shiftedTimeLevel (offsetParam α) 2 (by decide) (by decide) = 7 / 4 := by
    rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ]; rw [ht1, ht2]; norm_num
  have hτ1 : G.localStep 1 le_rfl (by decide) = 1 := by
    rw [gradedTimeGrid_one_localStep zero_lt_three (by decide) 1 le_rfl (by decide)]; norm_num
  have hτ2 : G.localStep 2 (by decide) (by decide) = 1 := by
    rw [gradedTimeGrid_one_localStep zero_lt_three (by decide) 2 (by decide) (by decide)]; norm_num
  have hρ1 : G.stepRatio 1 le_rfl (by decide) = 1 := by
    rw [gradedTimeGrid_one_stepRatio zero_lt_three (by decide)]
  have hsq1 := sqrt_div_sq (7 / 4 - 0) 7 2 (by norm_num) (by norm_num) (by norm_num)
  have hsq2 := sqrt_div_sq (7 / 4 - 1) 3 2 (by norm_num) (by norm_num) (by norm_num)
  have ha01 : alikhanovA G α 1 1 le_rfl (by decide) le_rfl le_rfl =
      Real.sqrt 3 / Real.sqrt Real.pi := by
    rw [alikhanovA_half_self_eq G 1 le_rfl (by decide) ht0 ht1θ hτ1
      (by norm_num) (by rw [ht1]; norm_num), sub_zero,
      sqrt_div_sq (3 / 4 : ℝ) 3 2 (by norm_num) (by norm_num) (by norm_num)]; ring
  have hb12 : alikhanovB G α 2 1 (by decide) (by decide) le_rfl le_rfl =
      ((4 * Real.sqrt 7 - 6 * Real.sqrt 3) / 6) / Real.sqrt Real.pi := by
    rw [alikhanovB_half_eq G 2 1 (by decide) (by decide) le_rfl le_rfl ht0 ht1 ht2θ hτ1 hτ2
      (by norm_num) (by norm_num), hsq1, hsq2]; ring
  have ha02 : alikhanovA G α 2 2 (by decide) (by decide) (by decide) le_rfl =
      Real.sqrt 3 / Real.sqrt Real.pi := by
    rw [alikhanovA_half_self_eq G 2 (by decide) (by decide) ht1 ht2θ hτ2 (by norm_num)
      (by rw [ht2]; norm_num), hsq2]; ring
  have ha12 : alikhanovA G α 2 1 (by decide) (by decide) le_rfl (by decide) =
      (Real.sqrt 7 - Real.sqrt 3) / Real.sqrt Real.pi := by
    rw [alikhanovA_half_lt_eq G 2 1 (by decide) (by decide) le_rfl (by decide) ht0 ht1 ht2θ hτ1
      (by norm_num) (by norm_num), hsq1, hsq2]; ring
  have hD01 : alikhanovKernel G α 1 1 le_rfl (by decide) le_rfl le_rfl =
      Real.sqrt 3 / Real.sqrt Real.pi := by rw [alikhanovKernel_one, ha01]
  have hD02 : alikhanovKernel G α 2 2 (by decide) (by decide) (by decide) le_rfl =
      (2 * Real.sqrt 7 / 3) / Real.sqrt Real.pi := by
    rw [alikhanovKernel_diag G α 2 (by decide) (by decide), ha02, hρ1, hb12]; ring
  have hD12 : alikhanovKernel G α 2 1 (by decide) (by decide) le_rfl (by decide) =
      (Real.sqrt 7 / 3) / Real.sqrt Real.pi := by
    rw [alikhanovKernel_first G α 2 (by decide) (by decide), ha12, hb12]; ring
  have hC12 : complementaryKernel G α 2 1 (by decide) (by decide) le_rfl (by decide) =
      Real.sqrt Real.pi / (2 * Real.sqrt 3) := by
    have hC12' : complementaryKernel G α 2 1 (by decide) (by decide) le_rfl (by decide) =
        complementaryKernel G α 2 (2 - 1) (by decide) (by decide) (by decide) (Nat.sub_le 2 1) :=
      complementaryKernel_congr G α rfl (by decide) _ _ _ _ _ _ _ _
    rw [hC12', complementaryKernel_pred G α (k := 2) (by decide) (by decide)]
    have hD12' :
        alikhanovKernel G α 2 (2 - 1) (by decide) (by decide) (by decide) (Nat.sub_le 2 1) =
        (Real.sqrt 7 / 3) / Real.sqrt Real.pi := by simpa using hD12
    have hD01' : alikhanovKernel G α (2 - 1) (2 - 1) (by decide) (by decide) (by decide) le_rfl =
        Real.sqrt 3 / Real.sqrt Real.pi := by simpa using hD01
    rw [hD02, hD12', hD01']
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hnum : (2 * Real.sqrt 7 / 3) / Real.sqrt Real.pi -
        (Real.sqrt 7 / 3) / Real.sqrt Real.pi =
        (Real.sqrt 7 / 3) / Real.sqrt Real.pi := by ring
    have hx : (Real.sqrt 7 / 3) / Real.sqrt Real.pi ≠ 0 := by positivity
    rw [hnum, show (Real.sqrt 3 / Real.sqrt Real.pi) *
        ((2 * Real.sqrt 7 / 3) / Real.sqrt Real.pi) =
        ((Real.sqrt 7 / 3) / Real.sqrt Real.pi) *
          ((2 * Real.sqrt 3) / Real.sqrt Real.pi) by ring,
      div_mul_cancel_left₀ hx, inv_div]
  have hfce : fastConsistencyError G α s ν v 1 le_rfl (by decide) =
      (6 * Real.sqrt 3) / (35 * Real.sqrt Real.pi) := by
    have hcap : MeasureTheory.caputoDeriv α 0 v (3 / 4) =
        -(29 * Real.sqrt 3) / (35 * Real.sqrt Real.pi) := by
      rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def]
      have hcongr : (∫ s in Ioo (0 : ℝ) (3 / 4),
          ((3 / 4 - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • deriv v s) =
          ∫ s in Ioo (0 : ℝ) (3 / 4), rlKernel (1 - 1 / 2) (3 / 4 - s) * (-4 * (1 - s) ^ 3) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hs1 : s < 1 := hs.2.trans (by norm_num)
        have hev : ∀ᶠ x in 𝓝 s, v x = (1 - x) ^ 4 :=
          (eventually_lt_nhds hs1).mono fun x hx ↦ ite_eq_left_iff.mpr (fun hn ↦ (hn hx.le).elim)
        have hdv : HasDerivAt v (-4 * (1 - s) ^ 3) s :=
          (((hasDerivAt_pow 4 (1 - s)).comp s (hasDerivAt_sub_const_id 1 s)).congr_of_eventuallyEq
            hev).congr_deriv (by ring)
        rw [smul_eq_mul, hdv.deriv, rlKernel_def]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      exact integral_one_sub_cu_mul_rlKernel_half
    have hfast : fastAlikhanovCaputo G α s ν
        (fun j ↦ if hj : j ≤ 3 then v (G.timeLevel j hj) else 0) 1 le_rfl (by decide) =
        -Real.sqrt 3 / Real.sqrt Real.pi := by
      rw [fastAlikhanovCaputo_def]
      have hsum0 : ∑ l : Fin Nq, ν l * soeHistoryState G α (s l)
          (fun j ↦ if hj : j ≤ 3 then v (G.timeLevel j hj) else 0) (1 - 1) (by decide) = 0 := by
        simp [soeHistoryState_zero]
      have hbd1 : backwardDiff (fun j ↦ if hj : j ≤ 3 then v (G.timeLevel j hj) else 0) 1 = -1 := by
        rw [backwardDiff_def]
        simp only [Nat.reduceLeDiff, ↓reduceDIte, Nat.sub_self, zero_le, ht1, ht0]; norm_num [v]
      rw [hsum0, add_zero, hbd1, ha01]; ring
    rw [fastConsistencyError_def, ht1θ, hcap, hfast]; ring
  have hfce_pos : 0 < fastConsistencyError G α s ν v 1 le_rfl (by decide) := by
    rw [hfce]; positivity
  have hprod : complementaryKernel G α 2 1 (by decide) (by decide) le_rfl (by decide) *
      |fastConsistencyError G α s ν v 1 le_rfl (by decide)| = 3 / 35 := by
    rw [hC12, abs_of_pos hfce_pos, hfce]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp; ring
  have hloc2 : peanoLocBound G v3 2 (by decide) (by decide) = 0 := by
    rw [peanoLocBound_def, ht1, ht2]
    have h1 : ∫ s in (1 : ℝ)..((1 + 2) / 2), (s - 1) ^ 2 * |v3 s| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_]
      · simp
      · rw [uIcc_of_le (by norm_num)] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs1
        · simp
        · simp [v3, not_le.mpr hs1]
    have h2 : ∫ s in ((1 + 2 : ℝ) / 2)..2, (2 - s) * |v3 s| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_]
      · simp
      · rw [uIcc_of_le (by norm_num)] at hs
        have hs1 : ¬ s ≤ 1 := by linarith [hs.1]
        simp [v3, hs1]
    rw [h1, h2]; ring
  have hhis2 : peanoHisBound G v3 2 (by decide) le_rfl = 0 := by
    rw [peanoHisBound_def, ht1, ht2, ht3]
    have h1 : ∫ s in (1 : ℝ)..2, (s - 1) ^ 2 * |v3 s| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_]
      · simp
      · rw [uIcc_of_le (by norm_num)] at hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs1
        · simp
        · simp [v3, not_le.mpr hs1]
    have h2 : ∫ s in (2 : ℝ)..3, (3 - s) ^ 2 * |v3 s| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_]
      · simp
      · rw [uIcc_of_le (by norm_num)] at hs
        have hs1 : ¬ s ≤ 1 := by linarith [hs.1]
        simp [v3, hs1]
    rw [h1, h2]; ring
  have hrhs_eq :
      (∑ i ∈ (Finset.Icc 1 2).attach,
          complementaryKernel G α 2 i.1 (by decide) (by decide)
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α 2 2 (by decide) (by decide) (by decide) le_rfl *
          peanoLocBound G v3 2 (by decide) (by decide)) +
        (∑ i ∈ (Finset.Icc 1 2).attach,
          complementaryKernel G α 2 i.1 (by decide) (by decide)
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          alikhanovKernel G α 2 2 (by decide) (by decide) (by decide) le_rfl *
          peanoHisBound G v3 2 (by decide) le_rfl) +
        (Cv / υ) * (G.timeLevel 2 (by decide)) ^ α *
          (max 1 (G.timeLevel 1 (by decide))) ^ 2 * ε =
        48 * Real.sqrt 2 * ε := by
    simp only [hloc2, hhis2, mul_zero, Finset.sum_const_zero, zero_add]
    rw [ht2, ht1, show (max 1 (1 : ℝ)) = 1 by norm_num, Real.sqrt_eq_rpow]
    dsimp [Cv, υ, α]; ring_nf
  have hv3_cont : Continuous v3 := continuous_ite_le (by fun_prop) continuous_const (by norm_num)
  refine ⟨Nq, s, ν, hNq, hs, hν, ?_, hM1, hM2,
    (continuous_ite_le (by fun_prop) continuous_const (by norm_num)).continuousOn,
    ?_, hv3_cont.continuousOn,
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * |v3 t|) 0 3),
    ?_, hfce, hfce_pos, hprod, hloc2, hhis2, hrhs_eq, ?_, by omega⟩
  · intro i hi1 hi3 t ht
    have hθ' : (1 - offsetParam α) = 3 / 4 := by norm_num [α, offsetParam_def]
    have hτi : G.localStep i hi1 hi3 = 1 := by
      rw [gradedTimeGrid_one_localStep zero_lt_three (by decide) i hi1 hi3]; norm_num
    have hts : G.shiftedTimeLevel (offsetParam α) i hi1 hi3 ≤ 3 :=
      (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) i hi1 hi3
        (offsetParam_pos (by norm_num))).le.trans (G.timeLevel_le_T i hi3)
    refine herr t ⟨?_, ht.2.trans hts⟩
    rw [hθ', hτi] at ht; linarith [ht.1]
  · intro t _
    have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 4) (-4 * (1 - x) ^ 3) x := fun x ↦
      ((hasDerivAt_pow 4 (1 - x)).comp x (hasDerivAt_sub_const_id 1 x)).congr_deriv (by ring)
    have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -4 * (1 - y) ^ 3) (12 * (1 - x) ^ 2) x :=
      fun x ↦ (((hasDerivAt_pow 3 (1 - x)).comp x
        (hasDerivAt_sub_const_id 1 x)).const_mul (-4)).congr_deriv (by ring)
    have hd3 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 12 * (1 - y) ^ 2) (-24 * (1 - x)) x :=
      fun x ↦ (((hasDerivAt_pow 2 (1 - x)).comp x
        (hasDerivAt_sub_const_id 1 x)).const_mul 12).congr_deriv (by ring)
    exact ⟨hasDerivAt_ite_le hd1 (fun x ↦ hasDerivAt_const x 0) (by norm_num) (by norm_num) t,
      hasDerivAt_ite_le hd2 (fun x ↦ hasDerivAt_const x 0) (by norm_num) (by norm_num) t,
      hasDerivAt_ite_le hd3 (fun x ↦ hasDerivAt_const x 0) (by norm_num) (by norm_num) t⟩
  · intro t ht
    have hnn1 : 0 ≤ t ^ (υ - 1) := Real.rpow_nonneg ht.1.le _
    have hnn2 : 0 ≤ t ^ (υ - 2) := Real.rpow_nonneg ht.1.le _
    by_cases ht1 : t ≤ 1
    · have h1mt_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      have h1mt_le : 1 - t ≤ 1 := by linarith [ht.1]
      have hp3 : (1 - t) ^ 3 ≤ 1 := pow_le_one₀ h1mt_nn h1mt_le
      simp only [v', v3, ht1, ↓reduceIte, abs_mul, abs_neg, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 24),
        abs_of_nonneg h1mt_nn]
      have hv'4 : 4 * (1 - t) ^ 3 ≤ 4 := by linarith only [hp3]
      have hv3_24 : 24 * (1 - t) ≤ 24 := by linarith only [h1mt_le]
      dsimp [Cv]
      exact ⟨by linarith only [hv'4, hnn1], by linarith only [hv3_24, hnn2]⟩
    · simp only [v', v3, ht1, ↓reduceIte, abs_zero]
      constructor <;> positivity
  · have hlt : 48 * Real.sqrt 2 * ε < 3 / 35 := by
      have hsq2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      dsimp [ε]; linarith
    have hterm_le : complementaryKernel G α 2 1 (by decide) (by decide) le_rfl (by decide) *
        |fastConsistencyError G α s ν v 1 le_rfl (by decide)| ≤
        ∑ i ∈ (Finset.Icc 1 2).attach,
          complementaryKernel G α 2 i.1 (by decide) (by decide)
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError G α s ν v i.1
            (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (by decide))| := by
      refine Finset.single_le_sum (f := fun i : {x // x ∈ Finset.Icc 1 2} ↦
          complementaryKernel G α 2 i.1 (by decide) (by decide)
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError G α s ν v i.1
            (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (by decide))|)
        (fun i _ ↦ ?_)
        (Finset.mem_attach (Finset.Icc 1 2) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩⟩)
      have hi := Finset.mem_Icc.mp i.2
      exact mul_nonneg (complementaryKernel_pos G hM1 (by norm_num) (by norm_num)
        2 i.1 (by decide) (by decide) hi.1 hi.2).le (abs_nonneg _)
    exact lt_of_lt_of_le (hlt.trans_eq hprod.symm) hterm_le

/-! ### 3. Counterexample 3: Missing First-Derivative Bound and Unit Prefactor in Lemma 2.3 -/

/-- Counterexample on the uniform 4-step grid ($T = 1, K = 4, k = 4, \alpha = 1/2$,
$\epsilon = 1/100$) obtained by appending one slow-decaying exponential $(s_{\mathrm{app}},
\nu_{\mathrm{app}}) = (1/100, \frac{9}{10}\epsilon)$ to `soeApproximation_exists`
at tolerance $\epsilon/20$:
1. For $v(t) = 10t$, $v''' \equiv 0$ so $\mathcal{G}_{\mathrm{loc}} = \mathcal{G}_{\mathrm{his}}
   = 0$, yet $|\Upsilon^4[v]| \ge \frac{2523}{400}\epsilon > 2\epsilon$ and
   $\sum_{i=1}^4 \mathsf{C}^{(4-i,4)} |\Upsilon^i[v]| > 2\epsilon$, refuting the printed bounds
   (`arXiv_preprint.tex`, lines 520–524 and 534–537) when $|v'|$ is omitted.
2. For $v(t) = t$ with $C_v = 1/2$ and $\upsilon = 15/16$, **both** $|v'(t)| \le C_v(1 +
   t^{\upsilon - 1})$ and $|v'''(t)| \le C_v(1 + t^{\upsilon - 2})$ hold on $(0, 1]$, yet
   $|\Upsilon^4[v]| \ge \frac{2523}{4000}\epsilon > \frac{8}{15}\epsilon = \frac{C_v}{\upsilon}
   \hat{t}_3^2 \epsilon$, refuting the unit prefactor in the printed local bound. -/
theorem erratum_lemma23_first_deriv_and_prefactor_counterexample :
    let G := gradedTimeGrid (T := 1) zero_lt_one (by decide : 1 ≤ 4) le_rfl
    let α : ℝ := 1 / 2
    let ε : ℝ := 1 / 100
    let v₁ : ℝ → ℝ := fun t ↦ 10 * t
    let v₂ : ℝ → ℝ := fun t ↦ t
    let v3 : ℝ → ℝ := fun _ ↦ 0
    ∃ (Nq : ℕ) (s ν : Fin Nq → ℝ),
      1 ≤ Nq ∧ (∀ l, 0 < s l) ∧ (∀ l, 0 < ν l) ∧
      (∀ i (hi1 : 1 ≤ i) (hi4 : i ≤ 4),
        ∀ t ∈ Icc ((1 - offsetParam α) * G.localStep i hi1 hi4)
          (G.shiftedTimeLevel (offsetParam α) i hi1 hi4),
        |rlKernel (1 - α) t - soeSurrogate s ν t| ≤ ε) ∧
      MeshStepRatioBound G ∧ MeshGradedRegularity G 1 1 2 ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, |v3 t| ≤ (1 : ℝ) * (1 + t ^ ((1 / 2 : ℝ) - 2))) ∧
      (∀ i (hi1 : 1 ≤ i) (hi4 : i ≤ 4), peanoLocBound G v3 i hi1 hi4 = 0) ∧
      (∀ i (hi1 : 1 ≤ i) (hi4 : i + 1 ≤ 4), peanoHisBound G v3 i hi1 hi4 = 0) ∧
      (2523 / 400 : ℝ) * ε ≤ |fastConsistencyError G α s ν v₁ 4 (by decide) le_rfl| ∧
      ((1 : ℝ) / (1 / 2 : ℝ)) * (max 1 (G.timeLevel 3 (by decide))) ^ 2 * ε <
        |fastConsistencyError G α s ν v₁ 4 (by decide) le_rfl| ∧
      ((1 : ℝ) / (1 / 2 : ℝ)) * (G.timeLevel 4 le_rfl) ^ α *
          (max 1 (G.timeLevel 3 (by decide))) ^ 2 * ε <
        ∑ i ∈ (Finset.Icc 1 4).attach,
          complementaryKernel G α 4 i.1 (by decide) le_rfl
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError G α s ν v₁ i.1
            (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans le_rfl)| ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        |(1 : ℝ)| ≤ (1 / 2 : ℝ) * (1 + t ^ ((15 / 16 : ℝ) - 1)) ∧
        |v3 t| ≤ (1 / 2 : ℝ) * (1 + t ^ ((15 / 16 : ℝ) - 2))) ∧
      (2523 / 4000 : ℝ) * ε ≤ |fastConsistencyError G α s ν v₂ 4 (by decide) le_rfl| ∧
      ((1 / 2 : ℝ) / (15 / 16 : ℝ)) * (max 1 (G.timeLevel 3 (by decide))) ^ 2 * ε <
        |fastConsistencyError G α s ν v₂ 4 (by decide) le_rfl| := by
  intro G α ε v₁ v₂ v3
  obtain ⟨_, _, hSOE⟩ := soeApproximation_exists
  obtain ⟨Nq₀, s₀, ν₀, _, hs₀, hν₀, herr₀, _⟩ :=
    hSOE (1 / 2) (ε / 20) (3 / 16) 1
      (by norm_num) (by norm_num) (by norm_num [ε]) (by norm_num [ε]) (by norm_num) (by norm_num)
  obtain ⟨hNq, hs, hν, _, hpert_err⟩ :=
    soeSurrogate_perturb_err s₀ ν₀ (by norm_num : (0 : ℝ) < 1 / 100)
      (by norm_num [ε]) (by norm_num : (0 : ℝ) ≤ 3 / 16) hs₀ hν₀ herr₀
  let s : Fin (Nq₀ + 1) → ℝ := Fin.cons (1 / 100) s₀
  let ν : Fin (Nq₀ + 1) → ℝ := Fin.cons ((9 / 10) * ε) ν₀
  have hM1 := gradedTimeGrid_satisfies_M1 zero_lt_one (by decide : 1 ≤ 4) le_rfl
  have hM2 := gradedTimeGrid_one_satisfies_M2 zero_lt_one (by decide : 1 ≤ 4)
  have ht2 : G.timeLevel 2 (by decide) = 1 / 2 := by simp [G]; norm_num
  have ht3 : G.timeLevel 3 (by decide) = 3 / 4 := by simp [G]
  have ht4 : G.timeLevel 4 le_rfl = 1 := by simp [G]
  have hθ : offsetParam α = 1 / 4 := by norm_num [α, offsetParam_def]
  have ht4θ : G.shiftedTimeLevel (offsetParam α) 4 (by decide) le_rfl = 15 / 16 := by
    rw [NonuniformTimeGrid.shiftedTimeLevel_def, hθ, ht3, ht4]; norm_num
  have hτ3 : G.localStep 3 (by decide) (by decide) = 1 / 4 := by
    rw [gradedTimeGrid_one_localStep zero_lt_one (by decide) 3 (by decide) (by decide)]; norm_num
  have hτ4 : G.localStep 4 (by decide) le_rfl = 1 / 4 := by
    rw [gradedTimeGrid_one_localStep zero_lt_one (by decide) 4 (by decide) le_rfl]; norm_num
  have hρ3 : G.stepRatio 3 (by decide) le_rfl = 1 := by
    rw [gradedTimeGrid_one_stepRatio zero_lt_one (by decide)]
  have hbase : ∀ M : ℝ, 0 ≤ M →
      (2523 / 4000 : ℝ) * M * ε ≤
        |fastConsistencyError G α s ν (fun t ↦ M * t) 4 (by decide) le_rfl| := by
    intro M hM
    have ht3' : G.timeLevel (4 - 1) ((Nat.sub_le 4 1).trans le_rfl) = 3 / 4 := ht3
    have ht4θ' : G.shiftedTimeLevel (offsetParam (1 / 2)) 4 (by decide) le_rfl = 15 / 16 := ht4θ
    have hlb := fastConsistencyError_linear_perturb_lb G (s₀ := s₀) (ν₀ := ν₀)
      (sApp := 1 / 100) (ε := ε) (a₀ := 3 / 16) (T₀ := 1) (c := 99 / 100) (M := M)
      (by norm_num [ε]) hM herr₀ 4 (by decide) le_rfl
      (fun ξ hξ ↦ by
        rw [ht3'] at hξ; rw [ht4θ']
        exact ⟨by linarith [hξ.2], by linarith [hξ.1]⟩)
      (fun ξ hξ ↦ by
        rw [ht3'] at hξ; rw [ht4θ']
        have h1 : (-1 / 100 : ℝ) ≤ -(1 / 100) * (15 / 16 - ξ) := by linarith [hξ.1, hξ.2]
        have h2 : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100) := by
          linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
        exact h2.trans (Real.exp_le_exp.mpr h1))
    rw [ht3'] at hlb
    have heq : ((9 / 10 : ℝ) * (99 / 100) - 1 / 20) * M * (3 / 4) * ε =
        (2523 / 4000 : ℝ) * M * ε := by ring
    exact heq ▸ hlb
  have h1_bound :
      (2523 / 400 : ℝ) * ε ≤ |fastConsistencyError G α s ν v₁ 4 (by decide) le_rfl| := by
    simpa [v₁, show (2523 / 4000 : ℝ) * 10 = 2523 / 400 by norm_num] using hbase 10 (by norm_num)
  have h2_bound :
      (2523 / 4000 : ℝ) * ε ≤ |fastConsistencyError G α s ν v₂ 4 (by decide) le_rfl| := by
    simpa [v₂, mul_one] using hbase 1 zero_le_one
  have hC04 : complementaryKernel G α 4 4 (by decide) le_rfl (by decide) le_rfl =
      (3 * Real.sqrt Real.pi) / (4 * Real.sqrt 7) := by
    rw [complementaryKernel_diag G α 4 (by decide) le_rfl,
      alikhanovKernel_diag G α 4 (by decide) le_rfl]
    have hsq3 := sqrt_div_sq (15 / 16 - 3 / 4) 3 4 (by norm_num) (by norm_num) (by norm_num)
    have hsq7 := sqrt_div_sq (15 / 16 - 1 / 2) 7 4 (by norm_num) (by norm_num) (by norm_num)
    have ha04 : alikhanovA G α 4 4 (by decide) le_rfl (by decide) le_rfl =
        2 * Real.sqrt 3 / Real.sqrt Real.pi := by
      rw [alikhanovA_half_self_eq G 4 (by decide) le_rfl ht3 ht4θ hτ4 (by norm_num)
        (by rw [ht4]; norm_num), hsq3]; ring
    have hb34 : alikhanovB G α 4 3 (by decide) le_rfl (by decide) le_rfl =
        (4 * Real.sqrt 7 / 3 - 2 * Real.sqrt 3) / Real.sqrt Real.pi := by
      rw [alikhanovB_half_eq G 4 3 (by decide) le_rfl (by decide) le_rfl ht2 ht3 ht4θ hτ3 hτ4
        (by norm_num) (by norm_num), hsq3, hsq7]; ring
    rw [ha04, hρ3, hb34]
    have hD04 : 2 * Real.sqrt 3 / Real.sqrt Real.pi +
        1 * ((4 * Real.sqrt 7 / 3 - 2 * Real.sqrt 3) / Real.sqrt Real.pi) =
        (4 * Real.sqrt 7 / 3) / Real.sqrt Real.pi := by ring
    rw [hD04, one_div_div]; ring
  refine ⟨Nq₀ + 1, s, ν, hNq, hs, hν, ?_, hM1, hM2, ?_, ?_, ?_, h1_bound, ?_, ?_, ?_, h2_bound,
    ?_⟩
  · intro i hi1 hi4 t ht
    have hθ' : (1 - offsetParam α) = 3 / 4 := by norm_num [α, offsetParam_def]
    have hτi : G.localStep i hi1 hi4 = 1 / 4 := by
      rw [gradedTimeGrid_one_localStep zero_lt_one (by decide) i hi1 hi4]; norm_num
    have hts : G.shiftedTimeLevel (offsetParam α) i hi1 hi4 ≤ 1 :=
      (G.shiftedTimeLevel_lt_timeLevel (offsetParam α) i hi1 hi4
        (offsetParam_pos (by norm_num))).le.trans (G.timeLevel_le_T i hi4)
    exact hpert_err t ⟨by rw [hθ', hτi] at ht; linarith [ht.1], ht.2.trans hts⟩
  · intro t ht; have hnn : 0 ≤ t ^ ((1 / 2 : ℝ) - 2) := Real.rpow_nonneg ht.1.le _
    simp [v3]; linarith
  · intro i hi1 hi4; rw [peanoLocBound_def]; simp [v3]
  · intro i hi1 hi4; rw [peanoHisBound_def]; simp [v3]
  · rw [ht3, show (max 1 (3 / 4 : ℝ)) = 1 by norm_num]; linarith
  · rw [ht3, ht4, show (max 1 (3 / 4 : ℝ)) = 1 by norm_num, Real.one_rpow]
    have hrhs : ((1 : ℝ) / (1 / 2 : ℝ)) * 1 * 1 ^ 2 * ε = 2 * ε := by ring
    rw [hrhs]
    have hterm_le : complementaryKernel G α 4 4 (by decide) le_rfl (by decide) le_rfl *
        |fastConsistencyError G α s ν v₁ 4 (by decide) le_rfl| ≤
        ∑ i ∈ (Finset.Icc 1 4).attach,
          complementaryKernel G α 4 i.1 (by decide) le_rfl
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError G α s ν v₁ i.1
            (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans le_rfl)| := by
      refine Finset.single_le_sum (f := fun i : {x // x ∈ Finset.Icc 1 4} ↦
          complementaryKernel G α 4 i.1 (by decide) le_rfl
            (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2 *
          |fastConsistencyError G α s ν v₁ i.1
            (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans le_rfl)|)
        (fun i _ ↦ ?_)
        (Finset.mem_attach (Finset.Icc 1 4) ⟨4, Finset.mem_Icc.mpr ⟨by decide, by decide⟩⟩)
      have hi := Finset.mem_Icc.mp i.2
      exact mul_nonneg (complementaryKernel_pos G hM1 (by norm_num) (by norm_num)
        4 i.1 (by decide) le_rfl hi.1 hi.2).le (abs_nonneg _)
    have hC_pos : 0 ≤ complementaryKernel G α 4 4 (by decide) le_rfl (by decide) le_rfl :=
      (complementaryKernel_pos G hM1 (by norm_num) (by norm_num) 4 4
        (by decide) le_rfl (by decide) le_rfl).le
    have hprod_lb : (2 * ε) <
        complementaryKernel G α 4 4 (by decide) le_rfl (by decide) le_rfl *
          |fastConsistencyError G α s ν v₁ 4 (by decide) le_rfl| := by
      have hcmp : 2 < (3 * Real.sqrt Real.pi) / (4 * Real.sqrt 7) * (2523 / 400) := by
        rw [show (3 * Real.sqrt Real.pi) / (4 * Real.sqrt 7) * (2523 / 400) =
          (7569 * Real.sqrt Real.pi) / (1600 * Real.sqrt 7) by ring,
          lt_div_iff₀ (by positivity)]
        have hsq7_pos : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
        have hlt := sqrt_mul_lt_of_sq_lt 7569 3 (3200 * Real.sqrt 7) (by norm_num)
          (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
        have hpi3 : Real.sqrt 3 < Real.sqrt Real.pi :=
          Real.sqrt_lt_sqrt (by norm_num) Real.pi_gt_three
        nlinarith only [hlt, hpi3]
      have hε_pos : 0 < ε := by norm_num [ε]
      calc 2 * ε < ((3 * Real.sqrt Real.pi) / (4 * Real.sqrt 7) * (2523 / 400)) * ε :=
          mul_lt_mul_of_pos_right hcmp hε_pos
        _ = (3 * Real.sqrt Real.pi) / (4 * Real.sqrt 7) * ((2523 / 400) * ε) := by ring
        _ ≤ complementaryKernel G α 4 4 (by decide) le_rfl (by decide) le_rfl *
            |fastConsistencyError G α s ν v₁ 4 (by decide) le_rfl| := by
          rw [hC04]; exact mul_le_mul_of_nonneg_left h1_bound (by positivity)
    exact lt_of_lt_of_le hprod_lb hterm_le
  · intro t ht
    refine ⟨?_, ?_⟩
    · have hrpow : (1 : ℝ) ≤ t ^ ((15 / 16 : ℝ) - 1) := by
        simpa using Real.rpow_le_rpow_of_nonpos ht.1 ht.2
          (by norm_num : ((15 / 16 : ℝ) - 1) ≤ 0)
      rw [abs_one]; linarith
    · have hnn : 0 ≤ t ^ ((15 / 16 : ℝ) - 2) := Real.rpow_nonneg ht.1.le _
      simp [v3]; linarith
  · rw [ht3, show (max 1 (3 / 4 : ℝ)) = 1 by norm_num]; linarith

end

end Papers.arxiv_2605_01305
