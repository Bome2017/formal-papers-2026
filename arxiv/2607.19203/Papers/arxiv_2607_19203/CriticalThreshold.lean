module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, Henrique M.
   Oliveira, "Evolutionary Entropy Shapes Lifespan of the Greenland Shark", arXiv:2607.19203
   (v2), https://arxiv.org/abs/2607.19203. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19203.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Critical Threshold, Variational Optimality, and Lambert W Asymptotics

This module formalizes Section 4 and Subsection 4.1 of *Evolutionary Entropy Shapes Lifespan of
the Greenland Shark* (`arXiv:2607.19203v2`), covering:

- `criticalThreshold`: for maturity age `A > 0`, the unique root `q_c(A) ∈ (0, 1)` of the
  criticality equation `q^A + q - 1 = 0` (`\label{eq:critical}`).
- First derivatives and strict monotonicity on `(0, 1)` of cycle entropy `S(q)` and generation
  time `T(A, q)`, together with the sensitivity formula `dH/dq` for evolutionary entropy
  `H(A, q) = S(q) / T(A, q)`.
- Stationarity equivalence `dH/dq = 0 ↔ q^A + q - 1 = 0 ↔ q = q_c(A)` (`\label{eq:sensitivity}`),
  strict unimodality (`StrictMonoOn` on `(0, q_c(A)]` and `StrictAntiOn` on `[q_c(A), 1)`), and
  unique global variational maximality of `q_c(A)` on `(0, 1)`.
- Second derivative of `H(A, q)` at `q_c(A)`, proving `(d²H/dq²)(q_c(A)) < 0`.
- Implicit differentiation `dq_c/dA = -(q_c^A log q_c) / (A q_c^(A - 1) + 1) > 0`
  (`\label{eq:qc-derivative}`), strict monotonicity of `q_c(A)` on `(0, ∞)`, and `q_c(A) → 1`
  as `A → ∞`.
- Principal Lambert `W_0` function and the large-`A` asymptotic equivalence
  `1 - q_c(A) ~ W_0(A) / A` (`\label{eq:qc-lambert}`).

## Source correspondence

- `greenlandshark_EL.tex`, Section 1 (`\label{eq:critical}`),
  Section 4 (`\label{eq:sensitivity}`), and Subsection 4.1
  (`\label{eq:qc-derivative}`, `\label{eq:qc-lambert}`). Setting `ε_A = 1 - q_c(A)` yields
  `(1 - ε_A)^A = ε_A`, i.e. `1 - q_c(A) = q_c(A)^A` (`one_sub_criticalThreshold_eq_rpow`) and
  `(1 - q_c(A))^(1/A) = q_c(A)` (`one_sub_criticalThreshold_rpow_inv_eq`).
-/

public section

namespace Papers.arxiv_2607_19203

open Filter Topology

/-! ### Critical Threshold `q_c(A)` -/

private lemma strictMonoOn_criticalEq {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (fun q : ℝ ↦ q ^ A + q - 1) (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hpow : x ^ A < y ^ A := Real.rpow_lt_rpow (le_of_lt hx) hxy hA
  linarith

private lemma exists_criticalThreshold {A : ℝ} (hA : 0 < A) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, q ^ A + q - 1 = 0 := by
  let f : ℝ → ℝ := fun q ↦ q ^ A + q - 1
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    ((Real.continuous_rpow_const hA.le).add continuous_id |>.sub continuous_const).continuousOn
  have hf0 : f 0 = -1 := by simp [f, Real.zero_rpow hA.ne']
  have hf1 : f 1 = 1 := by simp [f]
  obtain ⟨q, hq_icc, hq_eq⟩ :=
    intermediate_value_Icc zero_le_one hcont (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) by simp [hf0, hf1])
  refine ⟨q, ⟨lt_of_le_of_ne hq_icc.1 ?_, lt_of_le_of_ne hq_icc.2 ?_⟩, hq_eq⟩
  · rintro rfl; linarith [hf0, hq_eq]
  · rintro rfl; linarith [hf1, hq_eq]

/-- For maturity age `A > 0`, the critical persistence threshold `q_c(A) ∈ (0, 1)` uniquely
solving the criticality equation `q^A + q - 1 = 0`. -/
noncomputable def criticalThreshold (A : ℝ) : ℝ :=
  if hA : 0 < A then Classical.choose (exists_criticalThreshold hA) else 0

/-- Positivity `0 < q_c(A)` for `A > 0`. -/
theorem criticalThreshold_pos {A : ℝ} (hA : 0 < A) : 0 < criticalThreshold A := by
  simp only [criticalThreshold, hA, ↓reduceDIte]
  exact (Classical.choose_spec (exists_criticalThreshold hA)).1.1

/-- Strict upper bound `q_c(A) < 1` for `A > 0`. -/
theorem criticalThreshold_lt_one {A : ℝ} (hA : 0 < A) : criticalThreshold A < 1 := by
  simp only [criticalThreshold, hA, ↓reduceDIte]
  exact (Classical.choose_spec (exists_criticalThreshold hA)).1.2

/-- Defining equation `q_c(A)^A + q_c(A) - 1 = 0` for `A > 0`. -/
theorem criticalThreshold_spec {A : ℝ} (hA : 0 < A) :
    criticalThreshold A ^ A + criticalThreshold A - 1 = 0 := by
  simp only [criticalThreshold, hA, ↓reduceDIte]
  exact (Classical.choose_spec (exists_criticalThreshold hA)).2

/-- Uniqueness of the positive root of `q^A + q - 1 = 0` on `(0, 1)` for `A > 0`. -/
theorem eq_criticalThreshold_of_rpow_add_sub_eq_zero {A q : ℝ} (hA : 0 < A)
    (hq0 : 0 < q) (_hq1 : q < 1) (heq : q ^ A + q - 1 = 0) :
    q = criticalThreshold A :=
  (strictMonoOn_criticalEq hA).injOn hq0 (criticalThreshold_pos hA)
    (heq.trans (criticalThreshold_spec hA).symm)

/-- Logarithmic form `log(1 - q_c(A)) = A log q_c(A)` of the criticality equation. -/
theorem criticalThreshold_log_eq {A : ℝ} (hA : 0 < A) :
    Real.log (1 - criticalThreshold A) = A * Real.log (criticalThreshold A) := by
  have h1 : 1 - criticalThreshold A = criticalThreshold A ^ A := by
    linarith [criticalThreshold_spec hA]
  rw [h1, Real.log_rpow (criticalThreshold_pos hA)]

/-- Criticality relation `1 - q_c(A) = q_c(A)^A` (corresponding to `(1 - ε_A)^A = ε_A` with
`ε_A = 1 - q_c(A)`). -/
theorem one_sub_criticalThreshold_eq_rpow {A : ℝ} (hA : 0 < A) :
    1 - criticalThreshold A = criticalThreshold A ^ A := by
  linarith [criticalThreshold_spec hA]

/-- Equivalent power form `(1 - q_c(A))^(1/A) = q_c(A)` for `A > 0`. -/
theorem one_sub_criticalThreshold_rpow_inv_eq {A : ℝ} (hA : 0 < A) :
    (1 - criticalThreshold A) ^ A⁻¹ = criticalThreshold A := by
  rw [one_sub_criticalThreshold_eq_rpow hA,
    ← Real.rpow_mul (le_of_lt (criticalThreshold_pos hA)), mul_inv_cancel₀ hA.ne',
    Real.rpow_one]

/-! ### Derivatives and Monotonicity of `S(q)`, `T(A, q)`, and `H(A, q)` -/

/-- Derivative `dS/dq = -log q / (1 - q)^2` of cycle entropy on `(0, 1)`. -/
theorem hasDerivAt_cycleEntropy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt cycleEntropy (-Real.log q / (1 - q) ^ 2) q := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 / (1 - q)) q := by
    refine (((hasDerivAt_id q).const_sub (1 : ℝ)).log h1q).neg.congr_deriv ?_
    simp only [id_eq]; field_simp [h1q]
  have hq_div : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) (1 / (1 - q) ^ 2) q := by
    refine ((hasDerivAt_id q).div ((hasDerivAt_id q).const_sub (1 : ℝ)) h1q).congr_deriv ?_
    simp only [id_eq]; field_simp [h1q]; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ (x / (1 - x)) * Real.log x)
      ((1 / (1 - q) ^ 2) * Real.log q + 1 / (1 - q)) q := by
    refine (hq_div.mul (Real.hasDerivAt_log hq0.ne')).congr_deriv ?_
    field_simp [h1q, hq0.ne']
  have hsub := h1.sub h2
  refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp [cycleEntropy_def]
  · field_simp [h1q]; ring

/-- Cycle entropy `S(q)` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_cycleEntropy : StrictMonoOn cycleEntropy (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    (fun _ hq ↦ (hasDerivAt_cycleEntropy hq.1 hq.2).continuousAt.continuousWithinAt) ?_
  intro q hq
  rw [interior_Ioo] at hq
  rw [(hasDerivAt_cycleEntropy hq.1 hq.2).deriv]
  exact div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) (sq_pos_of_pos (sub_pos.mpr hq.2))

/-- Derivative `dT/dq = 1 / (1 - q)^2` of generation time for `q ≠ 1`. -/
theorem hasDerivAt_generationTime (A : ℝ) {q : ℝ} (hq1 : q ≠ 1) :
    HasDerivAt (generationTime A) (1 / (1 - q) ^ 2) q := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hd := ((hasDerivAt_id q).div ((hasDerivAt_id q).const_sub (1 : ℝ)) h1q).const_add A
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp [generationTime_def]
  · simp only [id_eq]; field_simp [h1q]; ring

/-- Generation time `T(A, q)` is strictly increasing on `(-∞, 1)`. -/
theorem strictMonoOn_generationTime (A : ℝ) : StrictMonoOn (generationTime A) (Set.Iio 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio 1)
    (fun _ hq ↦ (hasDerivAt_generationTime A (ne_of_lt hq)).continuousAt.continuousWithinAt) ?_
  intro q hq
  rw [interior_Iio] at hq
  rw [(hasDerivAt_generationTime A (ne_of_lt hq)).deriv]
  exact div_pos zero_lt_one (sq_pos_of_pos (sub_pos.mpr hq))

/-- Derivative `dH/dq = (log(1 - q) - A log q) / (A(1 - q) + q)^2` of evolutionary entropy on
`(0, 1)` for `A > 0`. -/
theorem hasDerivAt_evolutionaryEntropy {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (evolutionaryEntropy A)
      ((Real.log (1 - q) - A * Real.log q) / (A * (1 - q) + q) ^ 2) q := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hT_pos : 0 < generationTime A q := generationTime_pos hA hq0 hq1
  have hden : A * (1 - q) + q ≠ 0 := by
    have := mul_pos hA (sub_pos.mpr hq1); linarith
  have hd := (hasDerivAt_cycleEntropy hq0 hq1).div
    (hasDerivAt_generationTime A hq1.ne) hT_pos.ne'
  have heq : (cycleEntropy / generationTime A) = evolutionaryEntropy A := by
    ext x; rw [evolutionaryEntropy_def]; rfl
  rw [heq] at hd
  refine hd.congr_deriv ?_
  rw [cycleEntropy_def, generationTime_def]
  field_simp [h1q, hden]; ring

/-! ### Stationarity Equivalence and Global Variational Maximality -/

/-- Stationarity equivalence (`\label{eq:sensitivity}`): for `A > 0` and `0 < q < 1`,
`dH/dq = 0 ↔ q^A + q - 1 = 0`. -/
theorem deriv_evolutionaryEntropy_eq_zero_iff {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    deriv (evolutionaryEntropy A) q = 0 ↔ q ^ A + q - 1 = 0 := by
  have hden : A * (1 - q) + q ≠ 0 := by
    have := mul_pos hA (sub_pos.mpr hq1); linarith
  rw [(hasDerivAt_evolutionaryEntropy hA hq0 hq1).deriv, div_eq_zero_iff]
  simp only [pow_eq_zero_iff two_ne_zero, hden, or_false, sub_eq_zero]
  constructor
  · intro hlog
    have hpow : 1 - q = q ^ A := by
      apply Real.log_injOn_pos (sub_pos.mpr hq1) (Real.rpow_pos_of_pos hq0 A)
      rw [hlog, Real.log_rpow hq0]
    linarith
  · intro heq
    have h1 : 1 - q = q ^ A := by linarith
    rw [h1, Real.log_rpow hq0]

/-- Stationarity of `H(A, ·)` on `(0, 1)` characterizes `q = q_c(A)`. -/
theorem deriv_evolutionaryEntropy_eq_zero_iff_eq_criticalThreshold
    {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    deriv (evolutionaryEntropy A) q = 0 ↔ q = criticalThreshold A := by
  rw [deriv_evolutionaryEntropy_eq_zero_iff hA hq0 hq1]
  refine ⟨eq_criticalThreshold_of_rpow_add_sub_eq_zero hA hq0 hq1, ?_⟩
  rintro rfl
  exact criticalThreshold_spec hA

private lemma evolutionaryEntropy_continuousOn_Ioo {A : ℝ} (hA : 0 < A) :
    ContinuousOn (evolutionaryEntropy A) (Set.Ioo 0 1) := fun _ hq ↦
  (hasDerivAt_evolutionaryEntropy hA hq.1 hq.2).continuousAt.continuousWithinAt

/-- Evolutionary entropy `H(A, ·)` is strictly increasing on `(0, q_c(A)]`. -/
theorem strictMonoOn_evolutionaryEntropy_Ioc {A : ℝ} (hA : 0 < A) :
    StrictMonoOn (evolutionaryEntropy A) (Set.Ioc 0 (criticalThreshold A)) := by
  have hsub : Set.Ioc 0 (criticalThreshold A) ⊆ Set.Ioo 0 1 := fun _ hq ↦
    ⟨hq.1, lt_of_le_of_lt hq.2 (criticalThreshold_lt_one hA)⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (criticalThreshold A))
    ((evolutionaryEntropy_continuousOn_Ioo hA).mono hsub) ?_
  intro q hq
  rw [interior_Ioc] at hq
  have hq1 : q < 1 := lt_trans hq.2 (criticalThreshold_lt_one hA)
  have hden : 0 < A * (1 - q) + q := by
    have := mul_pos hA (sub_pos.mpr hq1); linarith [hq.1]
  rw [(hasDerivAt_evolutionaryEntropy hA hq.1 hq1).deriv]
  refine div_pos ?_ (sq_pos_of_pos hden)
  have hlt : q ^ A + q - 1 < criticalThreshold A ^ A + criticalThreshold A - 1 :=
    strictMonoOn_criticalEq hA hq.1 (criticalThreshold_pos hA) hq.2
  rw [criticalThreshold_spec hA] at hlt
  have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hq.1 A) (by linarith : q ^ A < 1 - q)
  rw [Real.log_rpow hq.1] at hlog_lt
  linarith

/-- Evolutionary entropy `H(A, ·)` is strictly decreasing on `[q_c(A), 1)`. -/
theorem strictAntiOn_evolutionaryEntropy_Ici {A : ℝ} (hA : 0 < A) :
    StrictAntiOn (evolutionaryEntropy A) (Set.Ico (criticalThreshold A) 1) := by
  have hsub : Set.Ico (criticalThreshold A) 1 ⊆ Set.Ioo 0 1 := fun _ hq ↦
    ⟨lt_of_lt_of_le (criticalThreshold_pos hA) hq.1, hq.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Ico (criticalThreshold A) 1)
    ((evolutionaryEntropy_continuousOn_Ioo hA).mono hsub) ?_
  intro q hq
  rw [interior_Ico] at hq
  have hq0 : 0 < q := lt_trans (criticalThreshold_pos hA) hq.1
  have hden : 0 < A * (1 - q) + q := by
    have := mul_pos hA (sub_pos.mpr hq.2); linarith
  rw [(hasDerivAt_evolutionaryEntropy hA hq0 hq.2).deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hden)
  have hgt : criticalThreshold A ^ A + criticalThreshold A - 1 < q ^ A + q - 1 :=
    strictMonoOn_criticalEq hA (criticalThreshold_pos hA) hq0 hq.1
  rw [criticalThreshold_spec hA] at hgt
  have hlog_lt := Real.log_lt_log (sub_pos.mpr hq.2) (by linarith : 1 - q < q ^ A)
  rw [Real.log_rpow hq0] at hlog_lt
  linarith

/-- Global variational maximality on `(0, 1)`: `H(A, q) ≤ H(A, q_c(A))` for all `0 < q < 1`. -/
theorem evolutionaryEntropy_le_criticalThreshold
    {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1) :
    evolutionaryEntropy A q ≤ evolutionaryEntropy A (criticalThreshold A) := by
  rcases le_total q (criticalThreshold A) with hle | hge
  · exact (strictMonoOn_evolutionaryEntropy_Ioc hA).monotoneOn
      ⟨hq0, hle⟩ ⟨criticalThreshold_pos hA, le_rfl⟩ hle
  · exact (strictAntiOn_evolutionaryEntropy_Ici hA).antitoneOn
      ⟨le_rfl, criticalThreshold_lt_one hA⟩ ⟨hge, hq1⟩ hge

/-- Uniqueness of the variational maximizer of `H(A, ·)` on `(0, 1)`. -/
theorem eq_criticalThreshold_of_isMaxOn {A q : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (hmax : IsMaxOn (evolutionaryEntropy A) (Set.Ioo 0 1) q) :
    q = criticalThreshold A := by
  have hqc_mem : criticalThreshold A ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨criticalThreshold_pos hA, criticalThreshold_lt_one hA⟩
  rcases lt_trichotomy q (criticalThreshold A) with hlt | rfl | hgt
  · exfalso
    exact not_lt_of_ge (hmax hqc_mem) (strictMonoOn_evolutionaryEntropy_Ioc hA
      ⟨hq0, le_of_lt hlt⟩ ⟨criticalThreshold_pos hA, le_rfl⟩ hlt)
  · rfl
  · exfalso
    exact not_lt_of_ge (hmax hqc_mem) (strictAntiOn_evolutionaryEntropy_Ici hA
      ⟨le_rfl, criticalThreshold_lt_one hA⟩ ⟨le_of_lt hgt, hq1⟩ hgt)

/-! ### Second Derivative of `H(A, q)` at `q_c(A)` -/

/-- Second derivative of evolutionary entropy evaluated at `q_c(A)`:
`(d²H/dq²)(q_c) = -1 / (q_c (1 - q_c) (A(1 - q_c) + q_c))`. -/
theorem hasDerivAt_deriv_evolutionaryEntropy_critical {A : ℝ} (hA : 0 < A) :
    HasDerivAt (deriv (evolutionaryEntropy A))
      (-1 / (criticalThreshold A * (1 - criticalThreshold A) *
        (A * (1 - criticalThreshold A) + criticalThreshold A)))
      (criticalThreshold A) := by
  set qc := criticalThreshold A
  have hqc0 : 0 < qc := criticalThreshold_pos hA
  have hqc1 : qc < 1 := criticalThreshold_lt_one hA
  have h1qc : 1 - qc ≠ 0 := sub_ne_zero.mpr hqc1.ne'
  have hden_qc : A * (1 - qc) + qc ≠ 0 := by
    have := mul_pos hA (sub_pos.mpr hqc1); linarith
  let u : ℝ → ℝ := fun q ↦ Real.log (1 - q) - A * Real.log q
  let v : ℝ → ℝ := fun q ↦ (A * (1 - q) + q) ^ 2
  have hu_qc : u qc = 0 := sub_eq_zero.mpr (criticalThreshold_log_eq hA)
  have hu_deriv : HasDerivAt u (-1 / (1 - qc) - A / qc) qc := by
    have h1 := ((hasDerivAt_id qc).const_sub (1 : ℝ)).log h1qc
    have h2 := (Real.hasDerivAt_log hqc0.ne').const_mul A
    refine (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_) |>.congr_deriv ?_
    · simp [u]
    · simp only [id_eq]; field_simp [h1qc, hqc0.ne']
  have hv_deriv : HasDerivAt v (2 * (A * (1 - qc) + qc) * (1 - A)) qc := by
    have hlin0 := (((hasDerivAt_id qc).const_sub (1 : ℝ)).const_mul A).add (hasDerivAt_id qc)
    have hlin : HasDerivAt (fun q : ℝ ↦ A * (1 - q) + q) (1 - A) qc :=
      hlin0.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp only [Pi.add_apply, id_eq])
        |>.congr_deriv (by ring)
    exact (hlin.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [v])
      |>.congr_deriv (by ring)
  have hquot : HasDerivAt (fun q ↦ u q / v q)
      (((-1 / (1 - qc) - A / qc) * v qc - u qc * (2 * (A * (1 - qc) + qc) * (1 - A))) /
        v qc ^ 2) qc :=
    hu_deriv.div hv_deriv (pow_ne_zero 2 hden_qc)
  have hev : deriv (evolutionaryEntropy A) =ᶠ[nhds qc] fun q ↦ u q / v q := by
    filter_upwards [Ioo_mem_nhds hqc0 hqc1] with q hq
    exact (hasDerivAt_evolutionaryEntropy hA hq.1 hq.2).deriv
  refine hquot.congr_of_eventuallyEq hev |>.congr_deriv ?_
  rw [hu_qc]
  dsimp only [v]
  field_simp [h1qc, hqc0.ne', hden_qc]
  ring

/-- Strict negativity `(d²H/dq²)(q_c(A)) < 0` at the critical threshold. -/
theorem secondDeriv_evolutionaryEntropy_critical_neg {A : ℝ} (hA : 0 < A) :
    deriv (deriv (evolutionaryEntropy A)) (criticalThreshold A) < 0 := by
  rw [(hasDerivAt_deriv_evolutionaryEntropy_critical hA).deriv]
  refine div_neg_of_neg_of_pos (by norm_num) ?_
  have hqc0 := criticalThreshold_pos hA
  have hqc1 := criticalThreshold_lt_one hA
  have := mul_pos hA (sub_pos.mpr hqc1)
  exact mul_pos (mul_pos hqc0 (sub_pos.mpr hqc1)) (by linarith)

/-! ### Implicit Differentiation, Monotonicity, and Asymptotics of `q_c(A)` -/

private noncomputable def ageOfPersistence (q : ℝ) : ℝ :=
  Real.log (1 - q) / Real.log q

private lemma hasDerivAt_ageOfPersistence {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt ageOfPersistence
      ((-1 / (1 - q) * Real.log q - Real.log (1 - q) / q) / Real.log q ^ 2) q := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  have hlogq : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  have hnum0 := ((hasDerivAt_id q).const_sub (1 : ℝ)).log h1q
  have hnum : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - q)) q :=
    hnum0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp) |>.congr_deriv
      (by simp only [id_eq])
  have hd := hnum.div (Real.hasDerivAt_log hq0.ne') hlogq
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [ageOfPersistence])
    |>.congr_deriv ?_
  field_simp [h1q, hq0.ne', hlogq]

/-- Implicit differentiation (`\label{eq:qc-derivative}`):
`dq_c/dA = -(q_c^A log q_c) / (A q_c^(A - 1) + 1)` for `A > 0`. -/
theorem hasDerivAt_criticalThreshold {A : ℝ} (hA : 0 < A) :
    HasDerivAt criticalThreshold
      (-(criticalThreshold A ^ A * Real.log (criticalThreshold A)) /
        (A * criticalThreshold A ^ (A - 1) + 1)) A := by
  set qc := criticalThreshold A
  have hqc0 : 0 < qc := criticalThreshold_pos hA
  have hqc1 : qc < 1 := criticalThreshold_lt_one hA
  have h1qc : 1 - qc ≠ 0 := sub_ne_zero.mpr hqc1.ne'
  have hlogqc : Real.log qc ≠ 0 := (Real.log_neg hqc0 hqc1).ne
  have hα_qc : ageOfPersistence qc = A := by
    unfold ageOfPersistence
    rw [criticalThreshold_log_eq hA, mul_div_cancel_right₀ A hlogqc]
  let α' : ℝ → ℝ := fun q ↦
    (-1 / (1 - q) * Real.log q - Real.log (1 - q) / q) / Real.log q ^ 2
  have hcont_α : ContinuousAt ageOfPersistence qc :=
    ((Real.continuousAt_log h1qc).comp
      (continuous_const.sub continuous_id).continuousAt).div
      (Real.continuousAt_log hqc0.ne') hlogqc
  have hα_strict : HasStrictDerivAt ageOfPersistence (α' qc) qc := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt ?_ ?_
    · filter_upwards [Ioo_mem_nhds hqc0 hqc1] with q hq
      exact hasDerivAt_ageOfPersistence hq.1 hq.2
    · have hc_num : ContinuousAt
          (fun q : ℝ ↦ -1 / (1 - q) * Real.log q - Real.log (1 - q) / q) qc := by
        refine ((continuousAt_const.div (continuous_const.sub continuous_id).continuousAt h1qc).mul
          (Real.continuousAt_log hqc0.ne')).sub ?_
        exact ((Real.continuousAt_log h1qc).comp
          (continuous_const.sub continuous_id).continuousAt).div continuousAt_id hqc0.ne'
      exact hc_num.div ((Real.continuousAt_log hqc0.ne').pow 2) (pow_ne_zero 2 hlogqc)
  have hα'_val : α' qc = -(A * qc ^ (A - 1) + 1) / (qc ^ A * Real.log qc) := by
    dsimp only [α']
    have hlog_eq : Real.log (1 - qc) = A * Real.log qc := criticalThreshold_log_eq hA
    have h1q_pow : 1 - qc = qc ^ A := one_sub_criticalThreshold_eq_rpow hA
    rw [hlog_eq, h1q_pow, Real.rpow_sub_one hqc0.ne' A]
    have hpow_ne : qc ^ A ≠ 0 := (Real.rpow_pos_of_pos hqc0 A).ne'
    field_simp [hqc0.ne', hlogqc, hpow_ne]
    ring
  have hden_pos : 0 < A * qc ^ (A - 1) + 1 := by
    have := mul_pos hA (Real.rpow_pos_of_pos hqc0 (A - 1)); linarith
  have hα'_ne : α' qc ≠ 0 := by
    rw [hα'_val]
    exact div_ne_zero (neg_ne_zero.mpr hden_pos.ne')
      (mul_ne_zero (Real.rpow_pos_of_pos hqc0 A).ne' hlogqc)
  have hleft : ∀ᶠ q in nhds qc, criticalThreshold (ageOfPersistence q) = q := by
    have hpos_nhds : ∀ᶠ q in nhds qc, 0 < ageOfPersistence q :=
      hcont_α.eventually (by rw [hα_qc]; exact lt_mem_nhds hA)
    filter_upwards [Ioo_mem_nhds hqc0 hqc1, hpos_nhds] with q hq hαpos
    have hq_eq : q ^ ageOfPersistence q + q - 1 = 0 := by
      unfold ageOfPersistence
      rw [Real.rpow_def_of_pos hq.1, mul_div_cancel₀ _ (Real.log_neg hq.1 hq.2).ne,
        Real.exp_log (sub_pos.mpr hq.2)]
      ring
    exact (eq_criticalThreshold_of_rpow_add_sub_eq_zero hαpos hq.1 hq.2 hq_eq).symm
  have hinv := (hα_strict.to_local_left_inverse hα'_ne hleft).hasDerivAt
  rw [hα_qc, hα'_val] at hinv
  refine hinv.congr_deriv ?_
  field_simp [hden_pos.ne', (Real.rpow_pos_of_pos hqc0 A).ne', hlogqc]

/-- Positivity `dq_c/dA > 0` for `A > 0`. -/
theorem deriv_criticalThreshold_pos {A : ℝ} (hA : 0 < A) : 0 < deriv criticalThreshold A := by
  rw [(hasDerivAt_criticalThreshold hA).deriv]
  have hqc0 := criticalThreshold_pos hA
  have hqc1 := criticalThreshold_lt_one hA
  refine div_pos ?_ ?_
  · exact neg_pos.mpr (mul_neg_of_pos_of_neg
      (Real.rpow_pos_of_pos hqc0 A) (Real.log_neg hqc0 hqc1))
  · linarith [mul_pos hA (Real.rpow_pos_of_pos hqc0 (A - 1))]

/-- Later age at first reproduction strictly increases the critical threshold:
`q_c` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_criticalThreshold : StrictMonoOn criticalThreshold (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hA ↦ (hasDerivAt_criticalThreshold hA).continuousAt.continuousWithinAt) ?_
  intro A hA
  rw [interior_Ioi] at hA
  exact deriv_criticalThreshold_pos hA

/-- Asymptotic limit `q_c(A) → 1` as `A → ∞`. -/
theorem tendsto_criticalThreshold_atTop :
    Tendsto criticalThreshold atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q₀ : ℝ := max (1 / 2) (1 - ε / 2)
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq₀_lt1 : q₀ < 1 := max_lt (by norm_num) (by linarith)
  have hq₀_ge : 1 - ε / 2 ≤ q₀ := le_max_right _ _
  have hpow_lim : Tendsto (fun A : ℝ ↦ q₀ ^ A) atTop (nhds 0) := by
    have hnat := tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_pos.le hq₀_lt1
    rw [Metric.tendsto_atTop] at hnat ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hnat δ hδ
    refine ⟨max 1 (N : ℝ), fun A hA ↦ ?_⟩
    have hA1 : 1 ≤ A := le_trans (le_max_left _ _) hA
    have hN_le_floor : N ≤ ⌊A⌋₊ := Nat.le_floor (le_trans (le_max_right _ _) hA)
    have hle1 : q₀ ^ A ≤ q₀ ^ (⌊A⌋₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hq₀_pos hq₀_lt1.le (Nat.floor_le (by linarith))
    rw [Real.rpow_natCast] at hle1
    have hle2 : q₀ ^ ⌊A⌋₊ ≤ q₀ ^ N := pow_le_pow_of_le_one hq₀_pos.le hq₀_lt1.le hN_le_floor
    have hN_bound := hN ⌊A⌋₊ hN_le_floor
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq₀_pos.le _)] at hN_bound
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hq₀_pos.le _)]
    linarith
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow_lim) (1 - q₀) (sub_pos.mpr hq₀_lt1)
  refine ⟨max 1 M, fun A hA ↦ ?_⟩
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hA)
  have hpow_small := hM A (le_trans (le_max_right _ _) hA)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hq₀_pos.le _)] at hpow_small
  have hlt_qc : q₀ < criticalThreshold A := by
    by_contra hle
    push Not at hle
    have hmon := (strictMonoOn_criticalEq hA_pos).monotoneOn
      (criticalThreshold_pos hA_pos) hq₀_pos hle
    rw [criticalThreshold_spec hA_pos] at hmon
    linarith
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (criticalThreshold_lt_one hA_pos))]
  linarith

/-! ### Principal Lambert `W_0` Function and Large-`A` Asymptotics -/

private lemma strictMonoOn_mul_exp :
    StrictMonoOn (fun w : ℝ ↦ w * Real.exp w) (Set.Ici 0) := by
  intro w₁ hw₁ w₂ _ hlt
  have hexp_lt : Real.exp w₁ < Real.exp w₂ := Real.exp_lt_exp.mpr hlt
  have hexp_pos : 0 < Real.exp w₂ := Real.exp_pos w₂
  nlinarith [show 0 ≤ w₁ from hw₁]

private lemma exists_lambertW0 {y : ℝ} (hy : 0 ≤ y) :
    ∃ w ∈ Set.Ici (0 : ℝ), w * Real.exp w = y := by
  have hcont : ContinuousOn (fun w : ℝ ↦ w * Real.exp w) (Set.Icc (0 : ℝ) y) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hy_le : y ≤ y * Real.exp y := le_mul_of_one_le_right hy (Real.one_le_exp hy)
  obtain ⟨w, hw_icc, hw_eq⟩ := intermediate_value_Icc hy hcont
    (show y ∈ Set.Icc ((0 : ℝ) * Real.exp 0) (y * Real.exp y) by simp [hy, hy_le])
  exact ⟨w, hw_icc.1, hw_eq⟩

/-- Principal branch `W_0(y)` of the Lambert `W` function on `[0, ∞)`, defined as the unique
`w ≥ 0` satisfying `w exp(w) = y`. -/
noncomputable def lambertW0 (y : ℝ) : ℝ :=
  if hy : 0 ≤ y then Classical.choose (exists_lambertW0 hy) else 0

/-- Nonnegativity `0 ≤ W_0(y)` for `0 ≤ y`. -/
theorem lambertW0_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ lambertW0 y := by
  simp only [lambertW0, hy, ↓reduceDIte]
  exact (Classical.choose_spec (exists_lambertW0 hy)).1

/-- Defining functional identity `W_0(y) exp(W_0(y)) = y` for `0 ≤ y`. -/
theorem lambertW0_spec {y : ℝ} (hy : 0 ≤ y) : lambertW0 y * Real.exp (lambertW0 y) = y := by
  simp only [lambertW0, hy, ↓reduceDIte]
  exact (Classical.choose_spec (exists_lambertW0 hy)).2

/-- Uniqueness characterization of `W_0(y)` for `w ≥ 0` solving `w exp(w) = y`. -/
theorem eq_lambertW0_of_mul_exp_eq {y w : ℝ} (hw : 0 ≤ w) (heq : w * Real.exp w = y) :
    w = lambertW0 y := by
  have hy : 0 ≤ y := by rw [← heq]; exact mul_nonneg hw (Real.exp_nonneg w)
  exact strictMonoOn_mul_exp.injOn hw (lambertW0_nonneg hy)
    (heq.trans (lambertW0_spec hy).symm)

/-- Strict monotonicity of `W_0` on `[0, ∞)`. -/
theorem strictMonoOn_lambertW0 : StrictMonoOn lambertW0 (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have hmon := strictMonoOn_mul_exp.monotoneOn (lambertW0_nonneg hy₂) (lambertW0_nonneg hy₁) hle
  rw [lambertW0_spec hy₂, lambertW0_spec hy₁] at hmon
  linarith

/-- Divergence `W_0(y) → +∞` as `y → +∞`. -/
theorem tendsto_lambertW0_atTop : Tendsto lambertW0 atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  let M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right _ _
  let Y : ℝ := M * Real.exp M
  have hY0 : 0 ≤ Y := mul_nonneg hM0 (Real.exp_nonneg M)
  refine ⟨Y, fun y hy ↦ ?_⟩
  have hM_eq : M = lambertW0 Y := eq_lambertW0_of_mul_exp_eq hM0 rfl
  have hmon := strictMonoOn_lambertW0.monotoneOn hY0 (le_trans hY0 hy) hy
  rw [← hM_eq] at hmon
  exact le_trans (le_max_left B 0) hmon

private lemma abs_lambertW0_mul_sub_le {k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    |lambertW0 (k * y) - lambertW0 y| ≤ |Real.log k| := by
  have hky : 0 < k * y := mul_pos hk hy
  have hw1_pos : 0 < lambertW0 y := by
    by_contra hle
    have h0 : lambertW0 y = 0 := le_antisymm (not_lt.mp hle) (lambertW0_nonneg hy.le)
    have hsp := lambertW0_spec hy.le
    rw [h0, zero_mul] at hsp
    linarith
  have hw2_pos : 0 < lambertW0 (k * y) := by
    by_contra hle
    have h0 : lambertW0 (k * y) = 0 := le_antisymm (not_lt.mp hle) (lambertW0_nonneg hky.le)
    have hsp := lambertW0_spec hky.le
    rw [h0, zero_mul] at hsp
    linarith
  have hratio : (lambertW0 (k * y) / lambertW0 y) *
      Real.exp (lambertW0 (k * y) - lambertW0 y) = k := by
    rw [Real.exp_sub]
    calc (lambertW0 (k * y) / lambertW0 y) *
          (Real.exp (lambertW0 (k * y)) / Real.exp (lambertW0 y))
        = (lambertW0 (k * y) * Real.exp (lambertW0 (k * y))) /
            (lambertW0 y * Real.exp (lambertW0 y)) := by ring
      _ = (k * y) / y := by rw [lambertW0_spec hy.le, lambertW0_spec hky.le]
      _ = k := mul_div_cancel_right₀ k hy.ne'
  have hlog : Real.log (lambertW0 (k * y) / lambertW0 y) +
      (lambertW0 (k * y) - lambertW0 y) = Real.log k := by
    have hl := congr_arg Real.log hratio
    rw [Real.log_mul (div_pos hw2_pos hw1_pos).ne' (Real.exp_ne_zero _), Real.log_exp] at hl
    exact hl
  rcases le_total 1 k with hk1 | hk1
  · have hw_le : lambertW0 y ≤ lambertW0 (k * y) :=
      strictMonoOn_lambertW0.monotoneOn hy.le hky.le (le_mul_of_one_le_left hy.le hk1)
    have hlog_div : 0 ≤ Real.log (lambertW0 (k * y) / lambertW0 y) :=
      Real.log_nonneg ((one_le_div hw1_pos).mpr hw_le)
    rw [abs_of_nonneg (sub_nonneg.mpr hw_le), abs_of_nonneg (Real.log_nonneg hk1)]
    linarith
  · have hw_le : lambertW0 (k * y) ≤ lambertW0 y :=
      strictMonoOn_lambertW0.monotoneOn hky.le hy.le (mul_le_of_le_one_left hy.le hk1)
    have hlog_div : Real.log (lambertW0 (k * y) / lambertW0 y) ≤ 0 :=
      Real.log_nonpos (div_pos hw2_pos hw1_pos).le ((div_le_one hw1_pos).mpr hw_le)
    rw [abs_of_nonpos (sub_nonpos.mpr hw_le), abs_of_nonpos (Real.log_nonpos hk.le hk1)]
    linarith

private lemma tendsto_neg_log_one_sub_div :
    Tendsto (fun x : ℝ ↦ -Real.log (1 - x) / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h0 := (((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).log (by norm_num)).neg
  have heq : (-fun y : ℝ ↦ Real.log (1 - id y)) = fun x : ℝ ↦ -Real.log (1 - x) := by
    ext x; simp
  rw [heq] at h0
  have hd : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) 1 0 := by simpa using h0
  rw [hasDerivAt_iff_tendsto_slope] at hd
  refine (hd.mono_left (nhdsWithin_mono (0 : ℝ) (fun _ (hx : _ ∈ Set.Ioi 0) ↦ hx.ne'))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (_hx : 0 < x)
  simp [slope]; ring

/-- Asymptotic approximation (`\label{eq:qc-lambert}`): as `A → ∞`,
`1 - q_c(A) ~ W_0(A) / A`. -/
theorem isEquivalent_one_sub_criticalThreshold_lambertW0 :
    Asymptotics.IsEquivalent atTop
      (fun A ↦ 1 - criticalThreshold A) (fun A ↦ lambertW0 A / A) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · let ε : ℝ → ℝ := fun A ↦ 1 - criticalThreshold A
    let c : ℝ → ℝ := fun A ↦ -Real.log (1 - ε A) / ε A
    let u : ℝ → ℝ := fun A ↦ -A * Real.log (1 - ε A)
    have hε_pos : ∀ᶠ A in atTop, 0 < ε A := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
      exact sub_pos.mpr (criticalThreshold_lt_one hA)
    have hε_lt1 : ∀ᶠ A in atTop, ε A < 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
      have := criticalThreshold_pos hA
      dsimp only [ε]; linarith
    have hε_lim : Tendsto ε atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, hε_pos⟩
      simpa [ε] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_criticalThreshold_atTop
    have hc_lim : Tendsto c atTop (nhds 1) := tendsto_neg_log_one_sub_div.comp hε_lim
    have hu_eq : ∀ᶠ A in atTop, u A = lambertW0 (c A * A) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hε_pos, hε_lt1] with A hA hε0 hε1
      have h1ε : 1 - ε A = criticalThreshold A := by dsimp only [ε]; ring
      have hu_nonneg : 0 ≤ u A := by
        dsimp only [u]; rw [h1ε]
        have hlog_neg := Real.log_neg (criticalThreshold_pos hA) (criticalThreshold_lt_one hA)
        nlinarith
      have hmul_exp : u A * Real.exp (u A) = c A * A := by
        have hlog_ε : Real.log (ε A) = A * Real.log (1 - ε A) := by
          rw [h1ε]; exact criticalThreshold_log_eq hA
        have hu_log : u A = -Real.log (ε A) := by dsimp only [u]; linarith
        rw [hu_log, Real.exp_neg, Real.exp_log hε0]
        dsimp only [c]; field_simp [hε0.ne']; linarith
      exact eq_lambertW0_of_mul_exp_eq hu_nonneg hmul_exp
    have hu_ratio : Tendsto (fun A ↦ u A / lambertW0 A) atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hc_lim) (1 / 2) (by norm_num)
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp hu_eq
      obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp
        (tendsto_lambertW0_atTop.eventually_gt_atTop (Real.log 2 / δ))
      refine ⟨max (max 1 M₁) (max M₂ M₃), fun A hA ↦ ?_⟩
      have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hA))
      have hc_close := hM₁ A (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hA))
      rw [Real.dist_eq, abs_lt] at hc_close
      have hcA_nonneg : 0 ≤ c A * A := mul_nonneg (by linarith) hA_pos.le
      have huA := hM₂ A (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hA))
      have hW_gt := hM₃ A (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hA))
      have hW_pos : 0 < lambertW0 A := lt_of_le_of_lt
        (div_nonneg (Real.log_nonneg (by norm_num)) hδ.le) hW_gt
      have h_upper : u A - lambertW0 A ≤ Real.log 2 := by
        rw [huA]
        have hmon := strictMonoOn_lambertW0.monotoneOn hcA_nonneg
          (mul_nonneg (by norm_num) hA_pos.le)
          (mul_le_mul_of_nonneg_right (by linarith : c A ≤ 2) hA_pos.le)
        have hbd := abs_lambertW0_mul_sub_le (by norm_num : (0 : ℝ) < 2) hA_pos
        rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)), abs_le] at hbd
        linarith
      have h_lower : -Real.log 2 ≤ u A - lambertW0 A := by
        rw [huA]
        have hmon := strictMonoOn_lambertW0.monotoneOn
          (mul_nonneg (by norm_num) hA_pos.le) hcA_nonneg
          (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ c A) hA_pos.le)
        have hbd := abs_lambertW0_mul_sub_le (by norm_num : (0 : ℝ) < 1 / 2) hA_pos
        have hlog_half : |Real.log (1 / 2 : ℝ)| = Real.log 2 := by
          rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num))]
        rw [hlog_half, abs_le] at hbd
        linarith
      have habs : |u A - lambertW0 A| ≤ Real.log 2 := abs_le.mpr ⟨h_lower, h_upper⟩
      rw [Real.dist_eq]
      calc |u A / lambertW0 A - 1|
          = |u A - lambertW0 A| / lambertW0 A := by
            rw [div_sub_one hW_pos.ne', abs_div, abs_of_pos hW_pos]
        _ ≤ Real.log 2 / lambertW0 A := div_le_div_of_nonneg_right habs hW_pos.le
        _ < δ := (div_lt_iff₀ hW_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hW_gt)
    have hc_inv : Tendsto (fun A ↦ (c A)⁻¹) atTop (nhds 1) := by simpa using hc_lim.inv₀ one_ne_zero
    have hprod := hc_inv.mul hu_ratio
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hε_pos, hε_lt1] with A hA hε0 hε1
    have h1ε : 1 - ε A = criticalThreshold A := by dsimp only [ε]; ring
    have hlog_ne : Real.log (1 - ε A) ≠ 0 := by
      rw [h1ε]; exact (Real.log_neg (criticalThreshold_pos hA) (criticalThreshold_lt_one hA)).ne
    dsimp only [Pi.div_apply, c, u]
    field_simp [hA.ne', hε0.ne', hlog_ne]; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    have hW_pos : 0 < lambertW0 A := by
      by_contra hle
      have h0 : lambertW0 A = 0 := le_antisymm (not_lt.mp hle) (lambertW0_nonneg hA.le)
      have hsp := lambertW0_spec hA.le
      rw [h0, zero_mul] at hsp
      linarith
    exact div_ne_zero hW_pos.ne' hA.ne'

end Papers.arxiv_2607_19203
