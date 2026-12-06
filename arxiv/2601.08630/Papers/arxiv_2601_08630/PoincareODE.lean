module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630v1, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08630.ControlSol

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poincaré Map, Variational Regularity, and Attractivity Criteria for Periodic Solutions

Defines the Poincaré map `P`, shifted Poincaré map `P̄`, and displacement maps `Φ = P - id`,
`Φ̄ = P̄ - id` for the time-periodic bistable ODE, establishes their monotonicity, continuity,
iterate, and periodic-solution correspondence properties, proves `C²` regularity on `[0, 1]` via
first and second variational derivatives, and derives the principal-eigenvalue attractivity
criteria under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_08630.poincareMap`, `shiftedPoincareMap`, `poincareDisp`,
  `shiftedPoincareDisp`: Poincaré maps and displacements.
* `Papers.arxiv_2601_08630.shiftedPoincareMap_eq_poincareMap_shift`,
  `shiftedPoincareDisp_eq_poincareDisp_shift`, `poincareMap_strictMonoOn`,
  `shiftedPoincareMap_strictMonoOn`, `odefFlow_continuousOn_prod`, `poincareMap_continuousOn`,
  `poincareMap_iterate`, `shiftedPoincareMap_iterate`,
  `isPeriodicOdefSol_iff_poincareMap_fixed`, `exists_isPeriodicOdefSol_of_shifted_fixed`.
* `Papers.arxiv_2601_08630.varDeriv1`, `hasDerivWithinAt_odefFlow`,
  `hasDerivWithinAt_poincareMap`, `derivWithin_poincareMap`, `derivWithin_poincareDisp`,
  `derivWithin_poincareMap_periodic`, `derivWithin_poincareDisp_zero_neg`,
  `derivWithin_poincareDisp_one_neg`, `hasDerivWithinAt_shiftedPoincareMap`,
  `derivWithin_shiftedPoincareDisp_zero_neg`, `derivWithin_shiftedPoincareDisp_one_neg`,
  `hasDerivWithinAt_integral_partialP`, `contDiffOn_two_poincareMap`,
  `contDiffOn_two_poincareDisp`.
* `Papers.arxiv_2601_08630.isAttractivePeriodicSol_of_principalEigenvalue_pos`,
  `not_isAttractivePeriodicSol_of_principalEigenvalue_neg`,
  `isAttractivePeriodicSol_zero`, `isAttractivePeriodicSol_one`.

## Source correspondence

* `main_results.tex`: Poincaré map properties, variational
  formula `P'(p^T(0)) = exp(-λ T)`, `C²` regularity of the Poincaré map, and attractivity
  criteria in terms of the principal eigenvalue `λ`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

/-! ### Poincaré maps and displacements -/

/-- Poincaré map `P(p₀) = p(T; 0, p₀)` over one period `T`. -/
noncomputable def poincareMap (f : ℝ → ℝ → ℝ) (T p₀ : ℝ) : ℝ :=
  odefFlow f 0 p₀ T

theorem poincareMap_def (f : ℝ → ℝ → ℝ) (T p₀ : ℝ) :
    poincareMap f T p₀ = odefFlow f 0 p₀ T := by rfl

@[simp, grind =]
theorem poincareMap_apply (f : ℝ → ℝ → ℝ) (T p₀ : ℝ) :
    poincareMap f T p₀ = odefFlow f 0 p₀ T := by rfl

/-- Shifted Poincaré map `P̄(p₀) = p(t̄ + T; t̄, p₀)` starting at time `t̄`. -/
noncomputable def shiftedPoincareMap (f : ℝ → ℝ → ℝ) (tbar T p₀ : ℝ) : ℝ :=
  odefFlow f tbar p₀ (tbar + T)

theorem shiftedPoincareMap_def (f : ℝ → ℝ → ℝ) (tbar T p₀ : ℝ) :
    shiftedPoincareMap f tbar T p₀ = odefFlow f tbar p₀ (tbar + T) := by rfl

@[simp, grind =]
theorem shiftedPoincareMap_apply (f : ℝ → ℝ → ℝ) (tbar T p₀ : ℝ) :
    shiftedPoincareMap f tbar T p₀ = odefFlow f tbar p₀ (tbar + T) := by rfl

/-- Poincaré displacement `Φ(p₀) = P(p₀) - p₀`. -/
noncomputable def poincareDisp (f : ℝ → ℝ → ℝ) (T p₀ : ℝ) : ℝ :=
  poincareMap f T p₀ - p₀

theorem poincareDisp_def (f : ℝ → ℝ → ℝ) (T p₀ : ℝ) :
    poincareDisp f T p₀ = poincareMap f T p₀ - p₀ := by rfl

@[simp, grind =]
theorem poincareDisp_apply (f : ℝ → ℝ → ℝ) (T p₀ : ℝ) :
    poincareDisp f T p₀ = poincareMap f T p₀ - p₀ := by rfl

/-- Shifted Poincaré displacement `Φ̄(p₀) = P̄(p₀) - p₀`. -/
noncomputable def shiftedPoincareDisp (f : ℝ → ℝ → ℝ) (tbar T p₀ : ℝ) : ℝ :=
  shiftedPoincareMap f tbar T p₀ - p₀

theorem shiftedPoincareDisp_def (f : ℝ → ℝ → ℝ) (tbar T p₀ : ℝ) :
    shiftedPoincareDisp f tbar T p₀ = shiftedPoincareMap f tbar T p₀ - p₀ := by rfl

@[simp, grind =]
theorem shiftedPoincareDisp_apply (f : ℝ → ℝ → ℝ) (tbar T p₀ : ℝ) :
    shiftedPoincareDisp f tbar T p₀ = shiftedPoincareMap f tbar T p₀ - p₀ := by rfl

private lemma period_pos {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) : 0 < T :=
  (isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf).2.1).1

private lemma f_add_nat_mul_T {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, f (s + (n : ℝ) * T) p = f s p := by
  obtain ⟨hT, hTper⟩ := isTimePeriodic_iff.mp (hasBistableODEHyps_iff.mp hf).2.1
  intro n
  induction n with
  | zero => intro _ _ _ _; simp
  | succ n ih =>
      intro s hs p hp
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        hTper _ (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)) p hp, ih s hs p hp]

private lemma isOdefSol_add_nat_mul_T {f : ℝ → ℝ → ℝ} {T t₀ : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) (hp : IsOdefSol f t₀ p) :
    ∀ n : ℕ, IsOdefSol f t₀ (fun s ↦ p (s + (n : ℝ) * T)) := fun n ↦ by
  have hper := (hasBistableODEHyps_iff.mp hf).2.1
  induction n with
  | zero => simpa using hp
  | succ n ih =>
      have hstep := isOdefSol_period_shift hper ht₀ ih
      convert hstep using 1
      funext s; congr 1; push_cast; ring

/-- Time-shift identity for `odefFlow`. -/
theorem odefFlow_shift {f : ℝ → ℝ → ℝ} {T tbar p₀ s : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (hs : 0 ≤ s) :
    odefFlow f tbar p₀ (tbar + s) = odefFlow (fun r p ↦ f (tbar + r) p) 0 p₀ s := by
  obtain ⟨hsol, hinit⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf htbar hp₀)
  have hshift_sol : IsOdefSolFrom (fun r p ↦ f (tbar + r) p) 0 p₀
      (fun r ↦ odefFlow f tbar p₀ (tbar + r)) :=
    isOdefSolFrom_iff.mpr ⟨isOdefSol_shift.mp hsol, by simpa only [add_zero] using hinit⟩
  exact isOdefSolFrom_eq_odefFlow (hf.shift htbar) le_rfl hshift_sol s hs

/-- The shifted Poincaré map equals the Poincaré map of the time-shifted nonlinearity. -/
theorem shiftedPoincareMap_eq_poincareMap_shift {f : ℝ → ℝ → ℝ} {T tbar p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) :
    shiftedPoincareMap f tbar T p₀ = poincareMap (fun s p ↦ f (tbar + s) p) T p₀ := by
  rw [shiftedPoincareMap_def, poincareMap_def]
  exact odefFlow_shift hf htbar hp₀ (period_pos hf).le

/-- The shifted Poincaré displacement equals the displacement of the time-shifted nonlinearity. -/
theorem shiftedPoincareDisp_eq_poincareDisp_shift {f : ℝ → ℝ → ℝ} {T tbar p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) :
    shiftedPoincareDisp f tbar T p₀ = poincareDisp (fun s p ↦ f (tbar + s) p) T p₀ := by
  rw [shiftedPoincareDisp_def, poincareDisp_def,
    shiftedPoincareMap_eq_poincareMap_shift hf htbar hp₀]

theorem poincareMap_zero {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    poincareMap f T 0 = 0 := by
  rw [poincareMap_def]
  exact odefFlow_zero hf le_rfl T (period_pos hf).le

theorem poincareMap_one {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    poincareMap f T 1 = 1 := by
  rw [poincareMap_def]
  exact odefFlow_one hf le_rfl T (period_pos hf).le

theorem poincareDisp_zero {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    poincareDisp f T 0 = 0 := by
  rw [poincareDisp_def, poincareMap_zero hf, sub_self]

theorem poincareDisp_one {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    poincareDisp f T 1 = 0 := by
  rw [poincareDisp_def, poincareMap_one hf, sub_self]

theorem poincareMap_mem_Icc {f : ℝ → ℝ → ℝ} {T p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) :
    poincareMap f T p₀ ∈ Icc (0 : ℝ) 1 := by
  rw [poincareMap_def]
  exact (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hp₀)).1).1
    T (period_pos hf).le

theorem poincareMap_mem_Ioo {f : ℝ → ℝ → ℝ} {T p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) :
    poincareMap f T p₀ ∈ Ioo (0 : ℝ) 1 := by
  rw [poincareMap_def]
  obtain ⟨hsol, hinit⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl (Ioo_subset_Icc_self hp₀))
  exact isOdefSol_mem_Ioo hf le_rfl hsol (hinit.symm ▸ hp₀) T (period_pos hf).le

theorem poincareMap_strictMonoOn {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    StrictMonoOn (poincareMap f T) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [poincareMap_def, poincareMap_def]
  obtain ⟨hsa, hia⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl ha)
  obtain ⟨hsb, hib⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hb)
  exact isOdefSol_lt_of_lt hf le_rfl hsa hsb (by rwa [hia, hib]) T (period_pos hf).le

theorem shiftedPoincareMap_strictMonoOn {f : ℝ → ℝ → ℝ} {T tbar : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) :
    StrictMonoOn (shiftedPoincareMap f tbar T) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [shiftedPoincareMap_eq_poincareMap_shift hf htbar ha,
    shiftedPoincareMap_eq_poincareMap_shift hf htbar hb]
  exact poincareMap_strictMonoOn (hf.shift htbar) ha hb hab

/-- Joint continuity of `(t, p₀) ↦ odefFlow f 0 p₀ t` on `[0, b] × [0, 1]`. -/
theorem odefFlow_continuousOn_prod {f : ℝ → ℝ → ℝ} {T b : ℝ}
    (hf : HasBistableODEHyps f T) :
    ContinuousOn (fun q : ℝ × ℝ ↦ odefFlow f 0 q.2 q.1) (Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨Mf, hMf_pos, hMf⟩ := hf.exists_abs_le
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  have htime : ∀ p₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) b, ∀ t₂ ∈ Icc (0 : ℝ) b,
      |odefFlow f 0 p₀ t₁ - odefFlow f 0 p₀ t₂| ≤ Mf * |t₁ - t₂| := by
    intro p₀ hp₀ t₁ ht₁ t₂ ht₂
    obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hp₀)).1
    have hlip : LipschitzOnWith (Real.toNNReal Mf) (odefFlow f 0 p₀) (Icc (0 : ℝ) b) :=
      (convex_Icc (0 : ℝ) b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ (hderiv t ht.1).mono Icc_subset_Ici_self)
        (fun t ht ↦ by
          have h1 : ‖f t (odefFlow f 0 p₀ t)‖ ≤ Mf := by
            rw [Real.norm_eq_abs]; exact hMf t ht.1 _ (hmem t ht.1)
          rw [← coe_nnNorm] at h1
          exact NNReal.coe_le_coe.mp (h1.trans (Real.le_coe_toNNReal Mf)))
    have hd := hlip.dist_le_mul t₁ ht₁ t₂ ht₂
    simpa only [Real.dist_eq, Real.coe_toNNReal Mf hMf_pos.le] using hd
  rw [Metric.continuousOn_iff]
  intro ⟨t₀, p₀⟩ ⟨ht₀, hp₀⟩ ε hε
  set K : ℝ := Mf + Real.exp ((Lf : ℝ) * b)
  have hK_pos : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK_pos, fun ⟨t, p⟩ ⟨ht, hp⟩ hdist ↦ ?_⟩
  have hdt : |t - t₀| < ε / K := by
    have := (le_max_left (dist t t₀) (dist p p₀)).trans_lt hdist
    rwa [Real.dist_eq] at this
  have hdp : |p - p₀| < ε / K := by
    have := (le_max_right (dist t t₀) (dist p p₀)).trans_lt hdist
    rwa [Real.dist_eq] at this
  have hspace : |odefFlow f 0 p t - odefFlow f 0 p₀ t| ≤
      |p - p₀| * Real.exp ((Lf : ℝ) * b) := by
    obtain ⟨hsp, hip⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hp)
    obtain ⟨hs0, hi0⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hp₀)
    have hlip := odefFlow_Lipschitz hf hLf le_rfl hsp hs0 t ht.1
    rw [hip, hi0, sub_zero] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 Lf.coe_nonneg)) (abs_nonneg _))
  rw [Real.dist_eq]
  calc |odefFlow f 0 p t - odefFlow f 0 p₀ t₀|
      = |(odefFlow f 0 p t - odefFlow f 0 p₀ t) +
          (odefFlow f 0 p₀ t - odefFlow f 0 p₀ t₀)| := by ring_nf
    _ ≤ |odefFlow f 0 p t - odefFlow f 0 p₀ t| +
          |odefFlow f 0 p₀ t - odefFlow f 0 p₀ t₀| := abs_add_le _ _
    _ ≤ |p - p₀| * Real.exp ((Lf : ℝ) * b) + Mf * |t - t₀| :=
          add_le_add hspace (htime p₀ hp₀ t ht t₀ ht₀)
    _ < (ε / K) * Real.exp ((Lf : ℝ) * b) + Mf * (ε / K) := by
          gcongr
    _ = ε := by field_simp [K, hK_pos.ne']; ring

/-- Continuity of the Poincaré map on `[0, 1]`. -/
theorem poincareMap_continuousOn {f : ℝ → ℝ → ℝ} {T : ℝ} (hf : HasBistableODEHyps f T) :
    ContinuousOn (poincareMap f T) (Icc (0 : ℝ) 1) := by
  have hprod := odefFlow_continuousOn_prod (b := T) hf
  have hcomp := hprod.comp (continuous_const.prodMk continuous_id).continuousOn
    (s := Icc (0 : ℝ) 1) fun p hp ↦ ⟨⟨(period_pos hf).le, le_rfl⟩, hp⟩
  exact hcomp.congr fun p _ ↦ rfl

private lemma odefFlow_add_nat_mul_T_eq_poincareMap {f : ℝ → ℝ → ℝ} {T p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    odefFlow f ((n : ℝ) * T) p₀ ((n : ℝ) * T + T) = poincareMap f T p₀ := by
  have hT := period_pos hf
  have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg n.cast_nonneg hT.le
  rw [odefFlow_shift hf hnT hp₀ hT.le, poincareMap_def]
  obtain ⟨hsol, hinit⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hp₀)
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hsol
  have hsol_sh : IsOdefSolFrom (fun r p ↦ f ((n : ℝ) * T + r) p) 0 p₀ (odefFlow f 0 p₀) := by
    refine isOdefSolFrom_iff.mpr ⟨isOdefSol_iff.mpr ⟨hmem, fun s hs ↦ ?_⟩, hinit⟩
    have heq : f ((n : ℝ) * T + s) (odefFlow f 0 p₀ s) = f s (odefFlow f 0 p₀ s) := by
      rw [add_comm]
      exact f_add_nat_mul_T hf n s hs _ (hmem s hs)
    rw [heq]
    exact hderiv s hs
  exact (isOdefSolFrom_eq_odefFlow (hf.shift hnT) le_rfl hsol_sh T hT.le).symm

/-- Stroboscopic iterate identity `p(n T; 0, p₀) = P^[n](p₀)`. -/
theorem poincareMap_iterate {f : ℝ → ℝ → ℝ} {T p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    odefFlow f 0 p₀ ((n : ℝ) * T) = (poincareMap f T)^[n] p₀ := by
  have hT := period_pos hf
  induction n with
  | zero =>
      simp only [Nat.cast_zero, zero_mul, iterate_zero, id_eq]
      exact (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hp₀)).2
  | succ n ih =>
      have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg n.cast_nonneg hT.le
      have hmem_n : odefFlow f 0 p₀ ((n : ℝ) * T) ∈ Icc (0 : ℝ) 1 :=
        (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hp₀)).1).1 _ hnT
      rw [Nat.cast_succ, add_mul, one_mul, iterate_succ_apply',
        odefFlow_add hf le_rfl hp₀ hnT (by linarith),
        odefFlow_add_nat_mul_T_eq_poincareMap hf hmem_n n, ih]

/-- Shifted stroboscopic iterate identity `p(t̄ + n T; t̄, p₀) = P̄^[n](p₀)`. -/
theorem shiftedPoincareMap_iterate {f : ℝ → ℝ → ℝ} {T tbar p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    odefFlow f tbar p₀ (tbar + (n : ℝ) * T) = (shiftedPoincareMap f tbar T)^[n] p₀ := by
  have hT := period_pos hf
  rw [odefFlow_shift hf htbar hp₀ (mul_nonneg n.cast_nonneg hT.le),
    poincareMap_iterate (hf.shift htbar) hp₀ n]
  have hmem : ∀ k : ℕ, (poincareMap (fun s p ↦ f (tbar + s) p) T)^[k] p₀ ∈ Icc (0 : ℝ) 1 := by
    intro k
    induction k with
    | zero => simpa using hp₀
    | succ k ih =>
        rw [iterate_succ_apply']
        exact poincareMap_mem_Icc (hf.shift htbar) ih
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih]
      exact (shiftedPoincareMap_eq_poincareMap_shift hf htbar (hmem n)).symm

/-- Fixed points of `P` in `[0, 1]` correspond bijectively to `T`-periodic solutions. -/
theorem isPeriodicOdefSol_iff_poincareMap_fixed {f : ℝ → ℝ → ℝ} {T p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) :
    poincareMap f T p₀ = p₀ ↔ IsPeriodicOdefSol f T (odefFlow f 0 p₀) := by
  obtain ⟨hsol, hinit⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hp₀)
  constructor
  · intro hfix
    refine isPeriodicOdefSol_iff.mpr ⟨hsol, fun t ht ↦ ?_⟩
    have hpsol : IsOdefSolFrom f 0 p₀ (fun s ↦ odefFlow f 0 p₀ (s + T)) :=
      isOdefSolFrom_iff.mpr
        ⟨isOdefSol_period_shift (hasBistableODEHyps_iff.mp hf).2.1 le_rfl hsol,
         by simpa only [zero_add, poincareMap_def] using hfix⟩
    exact isOdefSolFrom_eq_odefFlow hf le_rfl hpsol t ht
  · intro hper
    obtain ⟨_, hTper⟩ := isPeriodicOdefSol_iff.mp hper
    rw [poincareMap_def, ← zero_add T, hTper 0 le_rfl, hinit]

/-- Every `T`-periodic solution yields a fixed point of `poincareMap`. -/
theorem IsPeriodicOdefSol.poincareMap_fixed {f : ℝ → ℝ → ℝ} {T : ℝ} {pT : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hpT : IsPeriodicOdefSol f T pT) :
    poincareMap f T (pT 0) = pT 0 := by
  obtain ⟨hsol, hTper⟩ := isPeriodicOdefSol_iff.mp hpT
  have heq := isOdefSolFrom_eq_odefFlow hf le_rfl (isOdefSolFrom_iff.mpr ⟨hsol, rfl⟩)
    T (period_pos hf).le
  rw [poincareMap_def, ← heq, ← zero_add T, hTper 0 le_rfl]

/-- Every `T`-periodic solution yields a fixed point of `shiftedPoincareMap` at every `t̄ ≥ 0`. -/
theorem IsPeriodicOdefSol.shiftedPoincareMap_fixed {f : ℝ → ℝ → ℝ} {T tbar : ℝ} {pT : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hpT : IsPeriodicOdefSol f T pT) :
    shiftedPoincareMap f tbar T (pT tbar) = pT tbar := by
  obtain ⟨hsol, hTper⟩ := isPeriodicOdefSol_iff.mp hpT
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hsol
  have hsub : Ici tbar ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr htbar
  have hsol_tbar : IsOdefSolFrom f tbar (pT tbar) pT :=
    isOdefSolFrom_iff.mpr
      ⟨isOdefSol_iff.mpr ⟨fun s hs ↦ hmem s (hsub hs),
        fun s hs ↦ (hderiv s (hsub hs)).mono hsub⟩, rfl⟩
  have heq := isOdefSolFrom_eq_odefFlow hf htbar hsol_tbar (tbar + T)
    (mem_Ici.mpr (le_add_of_nonneg_right (period_pos hf).le))
  rw [shiftedPoincareMap_def, ← heq, hTper tbar htbar]

/-- If a `T`-periodic solution lies in `(0, 1)` at some `t̄ ≥ 0`, it lies in `(0, 1)` for all
`t ≥ 0`. -/
theorem IsPeriodicOdefSol.mem_Ioo_of_mem_Ioo {f : ℝ → ℝ → ℝ} {T tbar : ℝ} {pT : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hpT : IsPeriodicOdefSol f T pT)
    (hmem_bar : pT tbar ∈ Ioo (0 : ℝ) 1) :
    ∀ t ∈ Ici (0 : ℝ), pT t ∈ Ioo (0 : ℝ) 1 := by
  have hT := period_pos hf
  obtain ⟨hsol, hTper⟩ := isPeriodicOdefSol_iff.mp hpT
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hsol
  have hper_nat : ∀ n : ℕ, ∀ t ∈ Ici (0 : ℝ), pT (t + (n : ℝ) * T) = pT t := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
        intro t ht
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hTper _ (add_nonneg ht (mul_nonneg n.cast_nonneg hT.le)), ih t ht]
  have hsub : Ici tbar ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr htbar
  have hsol_tbar : IsOdefSol f tbar pT :=
    isOdefSol_iff.mpr ⟨fun s hs ↦ hmem s (hsub hs), fun s hs ↦ (hderiv s (hsub hs)).mono hsub⟩
  have hIoo_ge := isOdefSol_mem_Ioo hf htbar hsol_tbar hmem_bar
  intro t ht
  let k : ℕ := Nat.ceil (tbar / T)
  have hkT : tbar ≤ (k : ℝ) * T := by
    have := (div_le_iff₀ hT).mp (Nat.le_ceil (tbar / T))
    linarith
  rw [← hper_nat k t ht]
  exact hIoo_ge (t + (k : ℝ) * T) (mem_Ici.mpr (by linarith [mem_Ici.mp ht, hkT]))

/-- A fixed point of the shifted Poincaré map at `t̄ ≥ 0` generates a `T`-periodic solution
passing through `(t̄, p₀)`. -/
theorem exists_isPeriodicOdefSol_of_shifted_fixed {f : ℝ → ℝ → ℝ} {T tbar p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1)
    (hfix : shiftedPoincareMap f tbar T p₀ = p₀) :
    ∃ pT, IsPeriodicOdefSol f T pT ∧ pT tbar = p₀ := by
  have hT := period_pos hf
  obtain ⟨hsol, hinit⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf htbar hp₀)
  have hper_p : ∀ s ∈ Ici tbar, odefFlow f tbar p₀ (s + T) = odefFlow f tbar p₀ s := by
    have hpsol : IsOdefSolFrom f tbar p₀ (fun s ↦ odefFlow f tbar p₀ (s + T)) :=
      isOdefSolFrom_iff.mpr
        ⟨isOdefSol_period_shift (hasBistableODEHyps_iff.mp hf).2.1 htbar hsol,
         by simpa only [shiftedPoincareMap_def] using hfix⟩
    exact isOdefSolFrom_eq_odefFlow hf htbar hpsol
  have hper_nat : ∀ n : ℕ, ∀ s ∈ Ici tbar,
      odefFlow f tbar p₀ (s + (n : ℝ) * T) = odefFlow f tbar p₀ s := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
        intro s hs
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hper_p _ (mem_Ici.mpr (by linarith [mem_Ici.mp hs, mul_nonneg n.cast_nonneg hT.le])),
          ih s hs]
  let k : ℕ := Nat.ceil (tbar / T)
  have hkT : tbar ≤ (k : ℝ) * T := by linarith [(div_le_iff₀ hT).mp (Nat.le_ceil (tbar / T))]
  let pT : ℝ → ℝ := fun t ↦ odefFlow f tbar p₀ (t + (k : ℝ) * T)
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hsol
  have hpT_sol : IsOdefSol f 0 pT := by
    refine isOdefSol_iff.mpr
      ⟨fun t ht ↦ hmem _ (mem_Ici.mpr (by linarith [mem_Ici.mp ht, hkT])), fun t ht ↦ ?_⟩
    have htk : t + (k : ℝ) * T ∈ Ici tbar := mem_Ici.mpr (by linarith [mem_Ici.mp ht, hkT])
    have hcomp := (hderiv (t + (k : ℝ) * T) htk).comp t
      (((hasDerivAt_id t).add_const ((k : ℝ) * T)).hasDerivWithinAt (s := Ici (0 : ℝ)))
      fun r hr ↦ mem_Ici.mpr (by dsimp; linarith [mem_Ici.mp hr, hkT])
    rw [mul_one, f_add_nat_mul_T hf k t ht _ (hmem _ htk)] at hcomp
    exact hcomp
  refine ⟨pT, isPeriodicOdefSol_iff.mpr ⟨hpT_sol, fun t ht ↦ ?_⟩, ?_⟩
  · simp only [pT]
    have harg : t + T + (k : ℝ) * T = (t + (k : ℝ) * T) + T := by ring
    rw [harg, hper_p _ (mem_Ici.mpr (by linarith [mem_Ici.mp ht, hkT]))]
  · simp only [pT, hper_nat k tbar le_rfl, hinit]

/-- Interior fixed points of the shifted Poincaré map generate strictly interior `T`-periodic
solutions. -/
theorem exists_isPeriodicOdefSol_Ioo_of_shifted_fixed {f : ℝ → ℝ → ℝ} {T tbar p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hfix : shiftedPoincareMap f tbar T p₀ = p₀) :
    ∃ pT, IsPeriodicOdefSol f T pT ∧ pT tbar = p₀ ∧
      ∀ t ∈ Ici (0 : ℝ), pT t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨pT, hpT, hbar⟩ :=
    exists_isPeriodicOdefSol_of_shifted_fixed hf htbar (Ioo_subset_Icc_self hp₀) hfix
  exact ⟨pT, hpT, hbar, hpT.mem_Ioo_of_mem_Ioo hf htbar (hbar.symm ▸ hp₀)⟩

/-! ### Variational derivatives and `C²` regularity of the Poincaré map -/

/-- First variational derivative `v(α, t) = exp(∫₀ᵗ ∂_p f(s, p(s; 0, α)) ds)`. -/
noncomputable def varDeriv1 (f : ℝ → ℝ → ℝ) (α t : ℝ) : ℝ :=
  Real.exp (∫ s in (0 : ℝ)..t, partialP f s (odefFlow f 0 α s))

theorem varDeriv1_def (f : ℝ → ℝ → ℝ) (α t : ℝ) :
    varDeriv1 f α t = Real.exp (∫ s in (0 : ℝ)..t, partialP f s (odefFlow f 0 α s)) := by rfl

private lemma partialP_lipschitzOn {f : ℝ → ℝ → ℝ} {T M₂ : ℝ}
    (hf : HasBistableODEHyps f T)
    (hM₂ : ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, |partialPP f t p| ≤ M₂)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    LipschitzOnWith (Real.toNNReal M₂) (partialP f t) (Icc (0 : ℝ) 1) := by
  have hslice := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.1 t ht
  have hP_cd : ContDiffOn ℝ 1 (partialP f t) (Icc (0 : ℝ) 1) := by
    have hd : ContDiffOn ℝ 1 (derivWithin (f t) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hslice.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    have hfn : derivWithin (f t) (Icc (0 : ℝ) 1) = partialP f t :=
      funext fun p ↦ (partialP_def f t p).symm
    rwa [hfn] at hd
  refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := partialPP f t) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · simpa only [partialPP_def] using
      ((hP_cd.contDiffWithinAt hp).differentiableWithinAt (by simp)).hasDerivWithinAt
  · have h1 : ‖partialPP f t p‖ ≤ M₂ := by rw [Real.norm_eq_abs]; exact hM₂ t ht p hp
    rw [← coe_nnNorm] at h1
    exact NNReal.coe_le_coe.mp (h1.trans (Real.le_coe_toNNReal M₂))

private lemma f_taylor_rem_le {f : ℝ → ℝ → ℝ} {T M₂ : ℝ}
    (hf : HasBistableODEHyps f T) (hM₂_pos : 0 < M₂)
    (hM₂ : ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, |partialPP f t p| ≤ M₂)
    {t x y : ℝ} (ht : t ∈ Ici (0 : ℝ)) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |f t y - f t x - partialP f t x * (y - x)| ≤ M₂ * (y - x) ^ 2 := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  have hslice := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.1 t ht
  have hlip := partialP_lipschitzOn hf hM₂ ht
  have hmvt : ∃ c ∈ Icc (0 : ℝ) 1,
      f t y - f t x = partialP f t c * (y - x) ∧ |c - x| ≤ |y - x| := by
    have haux : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
        ∃ c ∈ Ioo a b, (f t b - f t a) / (b - a) = partialP f t c := fun a b ha hb hab ↦ by
      have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (f t) hab
        (hslice.continuousOn.mono hsub)
        ((hslice.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hsub))
      have hcIoo : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hc.1, hc.2.trans_le hb.2⟩
      have hder : deriv (f t) c = partialP f t c := by
        rw [partialP_def]
        exact ((((hslice.contDiffWithinAt (Ioo_subset_Icc_self hcIoo)).differentiableWithinAt
          (by simp)).differentiableAt (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt.hasDerivWithinAt
          (s := Icc 0 1)).derivWithin (uniqueDiffOn_Icc_zero_one c (Ioo_subset_Icc_self hcIoo))
          |>.symm
      exact ⟨c, hc, by rw [← hder, hslope]⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := haux x y hx hy hlt
      refine ⟨c, ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩, ?_, ?_⟩
      · have hne' : y - x ≠ 0 := (sub_pos.mpr hlt).ne'
        rw [← hslope, div_mul_cancel₀ _ hne']
      · rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
        linarith [hc.2]
    · obtain ⟨c, hc, hslope⟩ := haux y x hy hx hgt
      refine ⟨c, ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩, ?_, ?_⟩
      · have hne' : x - y ≠ 0 := (sub_pos.mpr hgt).ne'
        have h1 : f t x - f t y = partialP f t c * (x - y) := by
          rw [← hslope, div_mul_cancel₀ _ hne']
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hc.2.le), abs_of_nonpos (sub_nonpos.mpr hgt.le)]
        linarith [hc.1]
  obtain ⟨c, hc, heq, hcx⟩ := hmvt
  rw [heq, show partialP f t c * (y - x) - partialP f t x * (y - x) =
      (partialP f t c - partialP f t x) * (y - x) by ring, abs_mul]
  have hlip_c := hlip.dist_le_mul c hc x hx
  simp only [Real.dist_eq, Real.coe_toNNReal M₂ hM₂_pos.le] at hlip_c
  calc |partialP f t c - partialP f t x| * |y - x|
      ≤ (M₂ * |c - x|) * |y - x| := mul_le_mul_of_nonneg_right hlip_c (abs_nonneg _)
    _ ≤ (M₂ * |y - x|) * |y - x| := by gcongr
    _ = M₂ * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma partialP_mvt {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) {t x y : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ c ∈ Icc (0 : ℝ) 1,
      partialP f t y - partialP f t x = partialPP f t c * (y - x) ∧ |c - x| ≤ |y - x| := by
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨x, hx, by simp, le_rfl⟩
  have hslice := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.1 t ht
  have hP_cd : ContDiffOn ℝ 1 (partialP f t) (Icc (0 : ℝ) 1) := by
    have hd : ContDiffOn ℝ 1 (derivWithin (f t) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hslice.derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)
    have hfn : derivWithin (f t) (Icc (0 : ℝ) 1) = partialP f t :=
      funext fun p ↦ (partialP_def f t p).symm
    rwa [hfn] at hd
  have haux : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      ∃ c ∈ Ioo a b, (partialP f t b - partialP f t a) / (b - a) = partialPP f t c :=
    fun a b ha hb hab ↦ by
      have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (partialP f t) hab
        (hP_cd.continuousOn.mono hsub)
        ((hP_cd.differentiableOn (by norm_num)).mono (Ioo_subset_Icc_self.trans hsub))
      have hcIoo : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans_lt hc.1, hc.2.trans_le hb.2⟩
      have hder : deriv (partialP f t) c = partialPP f t c := by
        rw [partialPP_def]
        exact ((((hP_cd.contDiffWithinAt (Ioo_subset_Icc_self hcIoo)).differentiableWithinAt
          (by simp)).differentiableAt (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt.hasDerivWithinAt
          (s := Icc 0 1)).derivWithin (uniqueDiffOn_Icc_zero_one c (Ioo_subset_Icc_self hcIoo))
          |>.symm
      exact ⟨c, hc, by rw [← hder, hslope]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := haux x y hx hy hlt
    refine ⟨c, ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩, ?_, ?_⟩
    · rw [← hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    · rw [abs_of_nonneg (sub_nonneg.mpr hc.1.le), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      linarith [hc.2]
  · obtain ⟨c, hc, hslope⟩ := haux y x hy hx hgt
    refine ⟨c, ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩, ?_, ?_⟩
    · have h1 : partialP f t x - partialP f t y = partialPP f t c * (x - y) := by
        rw [← hslope, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne']
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hc.2.le), abs_of_nonpos (sub_nonpos.mpr hgt.le)]
      linarith [hc.1]

private lemma odefFlow_eq_add_integral {f : ℝ → ℝ → ℝ} {T α : ℝ}
    (hf : HasBistableODEHyps f T) (hα : α ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (odefFlow f 0 α) (Ici (0 : ℝ)) ∧
    ∀ t ∈ Ici (0 : ℝ), odefFlow f 0 α t = α + ∫ s in (0 : ℝ)..t, f s (odefFlow f 0 α s) := by
  obtain ⟨hsol, hinit⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hα)
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hsol
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hp_cont : ContinuousOn (odefFlow f 0 α) (Ici (0 : ℝ)) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hfp_cont : ContinuousOn (fun s ↦ f s (odefFlow f 0 α s)) (Ici (0 : ℝ)) :=
    hcont_f.comp (continuousOn_id.prodMk hp_cont) fun s hs ↦ ⟨hs, hmem s hs⟩
  refine ⟨hp_cont, fun t ht ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hp_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    ((hfp_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
  linarith [hftc, hinit]

private lemma varDeriv1_eq_one_add_integral {f : ℝ → ℝ → ℝ} {T α : ℝ}
    (hf : HasBistableODEHyps f T) (hα : α ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (varDeriv1 f α) (Ici (0 : ℝ)) ∧
    ∀ t ∈ Ici (0 : ℝ),
      varDeriv1 f α t = 1 + ∫ s in (0 : ℝ)..t, partialP f s (odefFlow f 0 α s) * varDeriv1 f α s :=
  by
  obtain ⟨hsol, _⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hα)
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hsol
  have hcont_P := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.2.1
  have hp_cont : ContinuousOn (odefFlow f 0 α) (Ici (0 : ℝ)) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hP_cont : ContinuousOn (fun s ↦ partialP f s (odefFlow f 0 α s)) (Ici (0 : ℝ)) :=
    hcont_P.comp (continuousOn_id.prodMk hp_cont) fun s hs ↦ ⟨hs, hmem s hs⟩
  have hI_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, partialP f s (odefFlow f 0 α s))
        (partialP f t (odefFlow f 0 α t)) (Ici (0 : ℝ)) t := fun t ht ↦ by
    have hta : 0 ≤ t := mem_Ici.mp ht
    have hint : IntervalIntegrable (fun s ↦ partialP f s (odefFlow f 0 α s)) volume 0 t :=
      (hP_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hta
    have hcb : ContinuousOn (fun s ↦ partialP f s (odefFlow f 0 α s)) (Icc 0 (t + 1)) :=
      hP_cont.mono Icc_subset_Ici_self
    have : Fact (t ∈ Icc (0 : ℝ) (t + 1)) := ⟨⟨hta, by linarith⟩⟩
    have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 (t + 1))
      hint (hcb.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hcb t ⟨hta, by linarith⟩)
    exact hd.mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))]
        with s hs1 hs2
      exact ⟨hs1, hs2.le⟩)
  have hv_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (varDeriv1 f α) (partialP f t (odefFlow f 0 α t) * varDeriv1 f α t)
        (Ici (0 : ℝ)) t := fun t ht ↦ by
    have hexp := (Real.hasDerivAt_exp _).comp_hasDerivWithinAt t (hI_deriv t ht)
    have hfn : (Real.exp ∘ fun u ↦ ∫ s in (0 : ℝ)..u, partialP f s (odefFlow f 0 α s)) =
        varDeriv1 f α := funext fun u ↦ (varDeriv1_def f α u).symm
    rw [hfn, mul_comm] at hexp
    exact hexp
  have hv_cont : ContinuousOn (varDeriv1 f α) (Ici (0 : ℝ)) :=
    fun t ht ↦ (hv_deriv t ht).continuousWithinAt
  refine ⟨hv_cont, fun t ht ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hv_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hv_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (((hP_cont.mul hv_cont).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
  have hv0 : varDeriv1 f α 0 = 1 := by simp [varDeriv1_def]
  linarith [hftc, hv0]

/-- Uniform second-order Grönwall bound for the first variational approximation of `odefFlow`. -/
private lemma exists_odefFlow_varDeriv1_bound {f : ℝ → ℝ → ℝ} {T b : ℝ}
    (hf : HasBistableODEHyps f T) (hb : 0 ≤ b) :
    ∃ C > 0, ∀ α ∈ Icc (0 : ℝ) 1, ∀ β ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) b,
      |odefFlow f 0 β t - odefFlow f 0 α t - (β - α) * varDeriv1 f α t| ≤ C * (β - α) ^ 2 := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hf.exists_partialP_abs_le
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := hf.exists_partialPP_abs_le
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hcont_P := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.2.1
  set K₀ : ℝ := (b + 1) * M₂ * Real.exp (2 * (Lf : ℝ) * b)
  set C : ℝ := K₀ * Real.exp (M₁ * b)
  have hK₀_pos : 0 < K₀ := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun α hα β hβ t ht ↦ ?_⟩
  let pα := odefFlow f 0 α
  let pβ := odefFlow f 0 β
  let vα := varDeriv1 f α
  let y : ℝ → ℝ := fun s ↦ pβ s - pα s - (β - α) * vα s
  obtain ⟨hpα_cont, hpα_int⟩ := odefFlow_eq_add_integral hf hα
  obtain ⟨hpβ_cont, hpβ_int⟩ := odefFlow_eq_add_integral hf hβ
  obtain ⟨hvα_cont, hvα_int⟩ := varDeriv1_eq_one_add_integral hf hα
  have hmem_α : ∀ s ∈ Ici (0 : ℝ), pα s ∈ Icc (0 : ℝ) 1 :=
    (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hα)).1).1
  have hmem_β : ∀ s ∈ Ici (0 : ℝ), pβ s ∈ Icc (0 : ℝ) 1 :=
    (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hβ)).1).1
  have hy_cont : ContinuousOn (fun s ↦ |y s|) (Icc 0 b) :=
    (((hpβ_cont.sub hpα_cont).sub (continuousOn_const.mul hvα_cont)).abs).mono Icc_subset_Ici_self
  have hgr : ∀ r ∈ Icc (0 : ℝ) b,
      |y r| ≤ K₀ * (β - α) ^ 2 + ∫ s in (0 : ℝ)..r, M₁ * |y s| := by
    intro r hr
    have h1_c : ContinuousOn (fun s ↦ f s (pβ s)) (Icc 0 r) :=
      (hcont_f.comp (continuousOn_id.prodMk hpβ_cont) fun s hs ↦ ⟨hs, hmem_β s hs⟩).mono
        Icc_subset_Ici_self
    have h2_c : ContinuousOn (fun s ↦ f s (pα s)) (Icc 0 r) :=
      (hcont_f.comp (continuousOn_id.prodMk hpα_cont) fun s hs ↦ ⟨hs, hmem_α s hs⟩).mono
        Icc_subset_Ici_self
    have h3_c : ContinuousOn (fun s ↦ partialP f s (pα s) * vα s) (Icc 0 r) :=
      ((hcont_P.comp (continuousOn_id.prodMk hpα_cont) fun s hs ↦ ⟨hs, hmem_α s hs⟩).mul
        hvα_cont).mono Icc_subset_Ici_self
    have h1_i : IntervalIntegrable (fun s ↦ f s (pβ s)) volume 0 r :=
      h1_c.intervalIntegrable_of_Icc hr.1
    have h2_i : IntervalIntegrable (fun s ↦ f s (pα s)) volume 0 r :=
      h2_c.intervalIntegrable_of_Icc hr.1
    have h3_i : IntervalIntegrable (fun s ↦ partialP f s (pα s) * vα s) volume 0 r :=
      h3_c.intervalIntegrable_of_Icc hr.1
    have hy_eq : y r = ∫ s in (0 : ℝ)..r,
        (f s (pβ s) - f s (pα s) - (β - α) * (partialP f s (pα s) * vα s)) := by
      have hsub12 := intervalIntegral.integral_sub h1_i h2_i
      have hsub123 := intervalIntegral.integral_sub (h1_i.sub h2_i) (h3_i.const_mul (β - α))
      rw [hsub123, hsub12, intervalIntegral.integral_const_mul]
      have hpa := hpα_int r hr.1
      have hpb := hpβ_int r hr.1
      have hva := hvα_int r hr.1
      dsimp only [y, pα, pβ, vα]
      rw [hpb, hpa, hva]
      ring
    have habs_int : |y r| ≤ ∫ s in (0 : ℝ)..r,
        |f s (pβ s) - f s (pα s) - (β - α) * (partialP f s (pα s) * vα s)| := by
      rw [hy_eq]
      calc |∫ s in (0 : ℝ)..r,
              (f s (pβ s) - f s (pα s) - (β - α) * (partialP f s (pα s) * vα s))|
          = ‖∫ s in (0 : ℝ)..r,
              (f s (pβ s) - f s (pα s) - (β - α) * (partialP f s (pα s) * vα s))‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in (0 : ℝ)..r,
              ‖f s (pβ s) - f s (pα s) - (β - α) * (partialP f s (pα s) * vα s)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hr.1
        _ = ∫ s in (0 : ℝ)..r,
              |f s (pβ s) - f s (pα s) - (β - α) * (partialP f s (pα s) * vα s)| := by
              simp only [Real.norm_eq_abs]
    have hlip_s : ∀ s ∈ Icc (0 : ℝ) r,
        |pβ s - pα s| ≤ |β - α| * Real.exp ((Lf : ℝ) * b) := fun s hs ↦ by
      obtain ⟨hspβ, hipβ⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hβ)
      obtain ⟨hspα, hipα⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hα)
      have h := odefFlow_Lipschitz hf hLf le_rfl hspβ hspα s hs.1
      rw [hipβ, hipα, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hr.2) Lf.coe_nonneg))
        (abs_nonneg _))
    have hmaj_i : IntervalIntegrable
        (fun s ↦ M₁ * |y s| + M₂ * Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2) volume 0 r :=
      (((hy_cont.mono (Icc_subset_Icc_right hr.2)).const_mul M₁).add
        continuousOn_const).intervalIntegrable_of_Icc hr.1
    have hpt : ∀ s ∈ Icc (0 : ℝ) r,
        |f s (pβ s) - f s (pα s) - (β - α) * (partialP f s (pα s) * vα s)| ≤
          M₁ * |y s| + M₂ * Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2 := fun s hs ↦ by
      have hsplit : f s (pβ s) - f s (pα s) - (β - α) * (partialP f s (pα s) * vα s) =
          partialP f s (pα s) * y s +
            (f s (pβ s) - f s (pα s) - partialP f s (pα s) * (pβ s - pα s)) := by
        dsimp only [y]; ring
      rw [hsplit]
      have hrem := f_taylor_rem_le hf hM₂_pos hM₂ hs.1 (hmem_α s hs.1) (hmem_β s hs.1)
      have hsq : (pβ s - pα s) ^ 2 ≤ Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2 := by
        have h1 := hlip_s s hs
        have h2 : |pβ s - pα s| ^ 2 ≤ (|β - α| * Real.exp ((Lf : ℝ) * b)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow, sq_abs, ← Real.exp_nat_mul] at h2
        calc (pβ s - pα s) ^ 2 ≤ (β - α) ^ 2 * Real.exp ((2 : ℕ) * ((Lf : ℝ) * b)) := h2
          _ = Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2 := by push_cast; ring_nf
      calc |partialP f s (pα s) * y s +
              (f s (pβ s) - f s (pα s) - partialP f s (pα s) * (pβ s - pα s))|
          ≤ |partialP f s (pα s) * y s| +
              |f s (pβ s) - f s (pα s) - partialP f s (pα s) * (pβ s - pα s)| := abs_add_le _ _
        _ = |partialP f s (pα s)| * |y s| +
              |f s (pβ s) - f s (pα s) - partialP f s (pα s) * (pβ s - pα s)| := by rw [abs_mul]
        _ ≤ M₁ * |y s| + M₂ * (pβ s - pα s) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_right (hM₁ s hs.1 _ (hmem_α s hs.1)) (abs_nonneg _))
                hrem
        _ ≤ M₁ * |y s| + M₂ * (Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2) := by gcongr
        _ = M₁ * |y s| + M₂ * Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2 := by ring
    have hmono := intervalIntegral.integral_mono_on hr.1
      (((h1_c.sub h2_c).sub (h3_c.const_mul (β - α))).abs.intervalIntegrable_of_Icc hr.1)
      hmaj_i hpt
    have hadd_i := intervalIntegral.integral_add
      (((hy_cont.mono (Icc_subset_Icc_right hr.2)).const_mul M₁).intervalIntegrable_of_Icc
        (μ := volume) hr.1)
      (intervalIntegrable_const (c := M₂ * Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2))
    rw [hadd_i, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hr_le : r * (M₂ * Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2) ≤
        K₀ * (β - α) ^ 2 := by
      have hrb : r ≤ b + 1 := by linarith [hr.2]
      calc r * (M₂ * Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2)
          ≤ (b + 1) * (M₂ * Real.exp (2 * (Lf : ℝ) * b) * (β - α) ^ 2) :=
            mul_le_mul_of_nonneg_right hrb (by positivity)
        _ = K₀ * (β - α) ^ 2 := by simp only [K₀]; ring
    simp only [Pi.sub_apply] at hmono
    linarith [habs_int, hmono, hr_le]
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hy_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Filter.Eventually.of_forall fun _ ↦ hM₁_pos.le) hgr t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hres
  have hexp_le : Real.exp (t * M₁) ≤ Real.exp (M₁ * b) :=
    Real.exp_le_exp.mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 hM₁_pos.le)
  calc |y t| ≤ K₀ * (β - α) ^ 2 * Real.exp (t * M₁) := hres
    _ ≤ K₀ * (β - α) ^ 2 * Real.exp (M₁ * b) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = C * (β - α) ^ 2 := by simp only [C]; ring

/-- First variational derivative of `α ↦ odefFlow f 0 α t` on `[0, 1]`. -/
theorem hasDerivWithinAt_odefFlow {f : ℝ → ℝ → ℝ} {T t α : ℝ}
    (hf : HasBistableODEHyps f T) (ht : 0 ≤ t) (hα : α ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ odefFlow f 0 x t) (varDeriv1 f α t) (Icc (0 : ℝ) 1) α := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_odefFlow_varDeriv1_bound hf ht
  rw [hasDerivWithinAt_iff_tendsto]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε / C, div_pos hε hC_pos, fun β hβ hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  simp only [Real.norm_eq_abs]
  rw [Real.dist_eq] at hdist
  have h1 := hbound α hα β hβ t ⟨ht, le_rfl⟩
  rw [show (β - α) • varDeriv1 f α t = (β - α) * varDeriv1 f α t from rfl]
  rcases eq_or_ne β α with rfl | hne
  · simpa using hε
  have habs_pos : 0 < |β - α| := abs_pos.mpr (sub_ne_zero.mpr hne)
  calc |β - α|⁻¹ * |odefFlow f 0 β t - odefFlow f 0 α t - (β - α) * varDeriv1 f α t|
      ≤ |β - α|⁻¹ * (C * (β - α) ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr habs_pos.le)
    _ = C * |β - α| := by rw [← sq_abs, sq]; field_simp [habs_pos.ne']
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Derivative of the Poincaré map on `[0, 1]`. -/
theorem hasDerivWithinAt_poincareMap {f : ℝ → ℝ → ℝ} {T α : ℝ}
    (hf : HasBistableODEHyps f T) (hα : α ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (poincareMap f T)
      (Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 α s))) (Icc (0 : ℝ) 1) α := by
  have hfn : (fun x ↦ odefFlow f 0 x T) = poincareMap f T :=
    funext fun x ↦ (poincareMap_def f T x).symm
  have hd := hasDerivWithinAt_odefFlow hf (period_pos hf).le hα
  rwa [hfn, varDeriv1_def] at hd

/-- Formula for `derivWithin (poincareMap f T) (Icc 0 1) α`. -/
theorem derivWithin_poincareMap {f : ℝ → ℝ → ℝ} {T α : ℝ}
    (hf : HasBistableODEHyps f T) (hα : α ∈ Icc (0 : ℝ) 1) :
    derivWithin (poincareMap f T) (Icc (0 : ℝ) 1) α =
      Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 α s)) :=
  (hasDerivWithinAt_poincareMap hf hα).derivWithin (uniqueDiffOn_Icc_zero_one α hα)

/-- Formula for `derivWithin (poincareDisp f T) (Icc 0 1) α`. -/
theorem derivWithin_poincareDisp {f : ℝ → ℝ → ℝ} {T α : ℝ}
    (hf : HasBistableODEHyps f T) (hα : α ∈ Icc (0 : ℝ) 1) :
    derivWithin (poincareDisp f T) (Icc (0 : ℝ) 1) α =
      Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 α s)) - 1 := by
  have hd : HasDerivWithinAt (poincareDisp f T)
      (Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 α s)) - 1) (Icc (0 : ℝ) 1) α := by
    have hfn : (fun x ↦ poincareMap f T x - x) = poincareDisp f T :=
      funext fun x ↦ (poincareDisp_def f T x).symm
    rw [← hfn]
    exact (hasDerivWithinAt_poincareMap hf hα).sub (hasDerivWithinAt_id α (Icc (0 : ℝ) 1))
  exact hd.derivWithin (uniqueDiffOn_Icc_zero_one α hα)

/-- Variational identity `P'(p^T(0)) = exp(-λ T)` at a `T`-periodic solution. -/
theorem derivWithin_poincareMap_periodic {f : ℝ → ℝ → ℝ} {T : ℝ} {pT : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hpT : IsPeriodicOdefSol f T pT) :
    derivWithin (poincareMap f T) (Icc (0 : ℝ) 1) (pT 0) =
      Real.exp (-(principalEigenvalue f T pT) * T) := by
  have hT := period_pos hf
  obtain ⟨hsol, _⟩ := isPeriodicOdefSol_iff.mp hpT
  have hp0 : pT 0 ∈ Icc (0 : ℝ) 1 := (isOdefSol_iff.mp hsol).1 0 le_rfl
  rw [derivWithin_poincareMap hf hp0, principalEigenvalue_def]
  congr 1
  have heq : (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 (pT 0) s)) =
      ∫ s in (0 : ℝ)..T, partialP f s (pT s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hT.le] at hs
      rw [isOdefSolFrom_eq_odefFlow hf le_rfl (isOdefSolFrom_iff.mpr ⟨hsol, rfl⟩) s hs.1]
  rw [heq]
  field_simp [hT.ne']

/-- Negative slope of the Poincaré displacement at `0`. -/
theorem derivWithin_poincareDisp_zero_neg {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    derivWithin (poincareDisp f T) (Icc (0 : ℝ) 1) 0 < 0 := by
  have hT := period_pos hf
  rw [derivWithin_poincareDisp hf (left_mem_Icc.mpr zero_le_one)]
  have hcon : (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 0 s)) =
      ∫ s in (0 : ℝ)..T, partialP f s 0 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hT.le] at hs
      rw [odefFlow_zero hf le_rfl s hs.1]
  rw [hcon]
  have hneg := (hasNegBoundaryMeanDeriv_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.2).1
  have hint_neg : (∫ s in (0 : ℝ)..T, partialP f s 0) < 0 := by
    have : (1 / T) * (∫ s in (0 : ℝ)..T, partialP f s 0) < 0 := hneg
    nlinarith [one_div_pos.mpr hT]
  linarith [Real.exp_lt_one_iff.mpr hint_neg]

/-- Negative slope of the Poincaré displacement at `1`. -/
theorem derivWithin_poincareDisp_one_neg {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    derivWithin (poincareDisp f T) (Icc (0 : ℝ) 1) 1 < 0 := by
  have hT := period_pos hf
  rw [derivWithin_poincareDisp hf (right_mem_Icc.mpr zero_le_one)]
  have hcon : (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 1 s)) =
      ∫ s in (0 : ℝ)..T, partialP f s 1 :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hT.le] at hs
      rw [odefFlow_one hf le_rfl s hs.1]
  rw [hcon]
  have hneg := (hasNegBoundaryMeanDeriv_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.2).2
  have hint_neg : (∫ s in (0 : ℝ)..T, partialP f s 1) < 0 := by
    have : (1 / T) * (∫ s in (0 : ℝ)..T, partialP f s 1) < 0 := hneg
    nlinarith [one_div_pos.mpr hT]
  linarith [Real.exp_lt_one_iff.mpr hint_neg]

/-- Derivative of the shifted Poincaré map on `[0, 1]`. -/
theorem hasDerivWithinAt_shiftedPoincareMap {f : ℝ → ℝ → ℝ} {T tbar α : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) (hα : α ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (shiftedPoincareMap f tbar T)
      (Real.exp (∫ s in tbar..(tbar + T), partialP f s (odefFlow f tbar α s)))
      (Icc (0 : ℝ) 1) α := by
  have hT := period_pos hf
  have hd := hasDerivWithinAt_poincareMap (hf.shift htbar) hα
  have hcon : HasDerivWithinAt (shiftedPoincareMap f tbar T)
      (Real.exp (∫ s in (0 : ℝ)..T,
        partialP (fun r p ↦ f (tbar + r) p) s (odefFlow (fun r p ↦ f (tbar + r) p) 0 α s)))
      (Icc (0 : ℝ) 1) α :=
    hd.congr (fun x hx ↦ shiftedPoincareMap_eq_poincareMap_shift hf htbar hx)
      (shiftedPoincareMap_eq_poincareMap_shift hf htbar hα)
  have hint_eq :
      (∫ s in (0 : ℝ)..T,
        partialP (fun r p ↦ f (tbar + r) p) s (odefFlow (fun r p ↦ f (tbar + r) p) 0 α s)) =
      ∫ s in tbar..(tbar + T), partialP f s (odefFlow f tbar α s) := by
    have h1 : (∫ s in (0 : ℝ)..T,
        partialP (fun r p ↦ f (tbar + r) p) s (odefFlow (fun r p ↦ f (tbar + r) p) 0 α s)) =
        ∫ s in (0 : ℝ)..T, partialP f (tbar + s) (odefFlow f tbar α (tbar + s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT.le] at hs
        rw [← odefFlow_shift hf htbar hα hs.1, partialP_def, partialP_def]
    rw [h1]
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (fun s ↦ partialP f s (odefFlow f tbar α s)) tbar
        (a := (0 : ℝ)) (b := T)
  rwa [hint_eq] at hcon

/-- Negative slope of the shifted Poincaré displacement at `0`. -/
theorem derivWithin_shiftedPoincareDisp_zero_neg {f : ℝ → ℝ → ℝ} {T tbar : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) :
    derivWithin (shiftedPoincareDisp f tbar T) (Icc (0 : ℝ) 1) 0 < 0 := by
  have heq : derivWithin (shiftedPoincareDisp f tbar T) (Icc (0 : ℝ) 1) 0 =
      derivWithin (poincareDisp (fun s p ↦ f (tbar + s) p) T) (Icc (0 : ℝ) 1) 0 :=
    derivWithin_congr (fun x hx ↦ shiftedPoincareDisp_eq_poincareDisp_shift hf htbar hx)
      (shiftedPoincareDisp_eq_poincareDisp_shift hf htbar (left_mem_Icc.mpr zero_le_one))
  rw [heq]
  exact derivWithin_poincareDisp_zero_neg (hf.shift htbar)

/-- Negative slope of the shifted Poincaré displacement at `1`. -/
theorem derivWithin_shiftedPoincareDisp_one_neg {f : ℝ → ℝ → ℝ} {T tbar : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) :
    derivWithin (shiftedPoincareDisp f tbar T) (Icc (0 : ℝ) 1) 1 < 0 := by
  have heq : derivWithin (shiftedPoincareDisp f tbar T) (Icc (0 : ℝ) 1) 1 =
      derivWithin (poincareDisp (fun s p ↦ f (tbar + s) p) T) (Icc (0 : ℝ) 1) 1 :=
    derivWithin_congr (fun x hx ↦ shiftedPoincareDisp_eq_poincareDisp_shift hf htbar hx)
      (shiftedPoincareDisp_eq_poincareDisp_shift hf htbar (right_mem_Icc.mpr zero_le_one))
  rw [heq]
  exact derivWithin_poincareDisp_one_neg (hf.shift htbar)

/-- Derivative of the variational exponent `α ↦ ∫₀ᵀ ∂_p f(s, p(s; 0, α)) ds` on `[0, 1]`. -/
theorem hasDerivWithinAt_integral_partialP {f : ℝ → ℝ → ℝ} {T α : ℝ}
    (hf : HasBistableODEHyps f T) (hα : α ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 x s))
      (∫ s in (0 : ℝ)..T, partialPP f s (odefFlow f 0 α s) * varDeriv1 f α s)
      (Icc (0 : ℝ) 1) α := by
  have hT := period_pos hf
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := hf.exists_partialPP_abs_le
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨C, hC_pos, hvar_bd⟩ := exists_odefFlow_varDeriv1_bound hf hT.le
  have hcont_P := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.2.1
  have hcont_PP := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.2.2
  have hunif_PP : UniformContinuousOn (fun q : ℝ × ℝ ↦ partialPP f q.1 q.2)
      (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hcont_PP.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  rw [Metric.uniformContinuousOn_iff] at hunif_PP
  set E : ℝ := Real.exp ((Lf : ℝ) * T)
  have hE_pos : 0 < E := Real.exp_pos _
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := ε / (2 * T * E)
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif_PP η hη_pos
  set δ₂ : ℝ := ε / (2 * T * M₂ * C)
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine ⟨min (δ₁ / E) δ₂, lt_min (div_pos hδ₁_pos hE_pos) hδ₂_pos, fun β hβ hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  simp only [Real.norm_eq_abs]
  rw [Real.dist_eq] at hdist
  rcases eq_or_ne β α with rfl | hne
  · simpa using hε
  have habs_pos : 0 < |β - α| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hβ_lt1 : |β - α| < δ₁ / E := hdist.trans_le (min_le_left _ _)
  have hβ_lt2 : |β - α| < δ₂ := hdist.trans_le (min_le_right _ _)
  have hmem_α : ∀ s ∈ Ici (0 : ℝ), odefFlow f 0 α s ∈ Icc (0 : ℝ) 1 :=
    (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hα)).1).1
  have hmem_β : ∀ s ∈ Ici (0 : ℝ), odefFlow f 0 β s ∈ Icc (0 : ℝ) 1 :=
    (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hβ)).1).1
  obtain ⟨hpα_cont, _⟩ := odefFlow_eq_add_integral hf hα
  obtain ⟨hpβ_cont, _⟩ := odefFlow_eq_add_integral hf hβ
  obtain ⟨hvα_cont, _⟩ := varDeriv1_eq_one_add_integral hf hα
  have hi_β : IntervalIntegrable (fun s ↦ partialP f s (odefFlow f 0 β s)) volume 0 T :=
    ((hcont_P.comp (continuousOn_id.prodMk hpβ_cont) fun s hs ↦ ⟨hs, hmem_β s hs⟩).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hi_α : IntervalIntegrable (fun s ↦ partialP f s (odefFlow f 0 α s)) volume 0 T :=
    ((hcont_P.comp (continuousOn_id.prodMk hpα_cont) fun s hs ↦ ⟨hs, hmem_α s hs⟩).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hi_d : IntervalIntegrable
      (fun s ↦ partialPP f s (odefFlow f 0 α s) * varDeriv1 f α s) volume 0 T :=
    (((hcont_PP.comp (continuousOn_id.prodMk hpα_cont) fun s hs ↦ ⟨hs, hmem_α s hs⟩).mul
      hvα_cont).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hcomb :
      (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 β s)) -
        (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 α s)) -
        (β - α) * (∫ s in (0 : ℝ)..T, partialPP f s (odefFlow f 0 α s) * varDeriv1 f α s) =
      ∫ s in (0 : ℝ)..T, (partialP f s (odefFlow f 0 β s) - partialP f s (odefFlow f 0 α s) -
        (β - α) * (partialPP f s (odefFlow f 0 α s) * varDeriv1 f α s)) := by
    rw [← intervalIntegral.integral_sub hi_β hi_α, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi_β.sub hi_α) (hi_d.const_mul (β - α))]
  rw [show (β - α) • (∫ s in (0 : ℝ)..T, partialPP f s (odefFlow f 0 α s) * varDeriv1 f α s) =
      (β - α) * (∫ s in (0 : ℝ)..T, partialPP f s (odefFlow f 0 α s) * varDeriv1 f α s) from rfl,
    hcomb]
  have hbd_integrand : ∀ s ∈ uIoc (0 : ℝ) T,
      ‖partialP f s (odefFlow f 0 β s) - partialP f s (odefFlow f 0 α s) -
        (β - α) * (partialPP f s (odefFlow f 0 α s) * varDeriv1 f α s)‖ ≤
      (η * E + M₂ * C * |β - α|) * |β - α| := fun s hs ↦ by
    rw [uIoc_of_le hT.le] at hs
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2⟩
    obtain ⟨c, hc, hmvt, hcdist⟩ := partialP_mvt hf hsI.1 (hmem_α s hsI.1) (hmem_β s hsI.1)
    have hlip_s : |odefFlow f 0 β s - odefFlow f 0 α s| ≤ |β - α| * E := by
      obtain ⟨hspβ, hipβ⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hβ)
      obtain ⟨hspα, hipα⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hα)
      have h := odefFlow_Lipschitz hf hLf le_rfl hspβ hspα s hsI.1
      rw [hipβ, hipα, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsI.2 Lf.coe_nonneg)) (abs_nonneg _))
    have hc_close : dist (s, c) (s, odefFlow f 0 α s) < δ₁ := by
      have h1 : |c - odefFlow f 0 α s| < δ₁ :=
        calc |c - odefFlow f 0 α s| ≤ |odefFlow f 0 β s - odefFlow f 0 α s| := hcdist
          _ ≤ |β - α| * E := hlip_s
          _ < (δ₁ / E) * E := mul_lt_mul_of_pos_right hβ_lt1 hE_pos
          _ = δ₁ := div_mul_cancel₀ δ₁ hE_pos.ne'
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ₁_pos h1
    have hPP_diff : |partialPP f s c - partialPP f s (odefFlow f 0 α s)| < η := by
      have := hδ₁ (s, c) ⟨hsI, hc⟩ (s, odefFlow f 0 α s) ⟨hsI, hmem_α s hsI.1⟩ hc_close
      simpa only [Real.dist_eq] using this
    have hsplit : partialP f s (odefFlow f 0 β s) - partialP f s (odefFlow f 0 α s) -
          (β - α) * (partialPP f s (odefFlow f 0 α s) * varDeriv1 f α s) =
        (partialPP f s c - partialPP f s (odefFlow f 0 α s)) *
          (odefFlow f 0 β s - odefFlow f 0 α s) +
        partialPP f s (odefFlow f 0 α s) *
          (odefFlow f 0 β s - odefFlow f 0 α s - (β - α) * varDeriv1 f α s) := by
      rw [hmvt]; ring
    rw [Real.norm_eq_abs, hsplit]
    calc |(partialPP f s c - partialPP f s (odefFlow f 0 α s)) *
            (odefFlow f 0 β s - odefFlow f 0 α s) +
          partialPP f s (odefFlow f 0 α s) *
            (odefFlow f 0 β s - odefFlow f 0 α s - (β - α) * varDeriv1 f α s)|
        ≤ |(partialPP f s c - partialPP f s (odefFlow f 0 α s)) *
            (odefFlow f 0 β s - odefFlow f 0 α s)| +
          |partialPP f s (odefFlow f 0 α s) *
            (odefFlow f 0 β s - odefFlow f 0 α s - (β - α) * varDeriv1 f α s)| := abs_add_le _ _
      _ = |partialPP f s c - partialPP f s (odefFlow f 0 α s)| *
            |odefFlow f 0 β s - odefFlow f 0 α s| +
          |partialPP f s (odefFlow f 0 α s)| *
            |odefFlow f 0 β s - odefFlow f 0 α s - (β - α) * varDeriv1 f α s| := by
              rw [abs_mul, abs_mul]
      _ ≤ η * (|β - α| * E) + M₂ * (C * (β - α) ^ 2) :=
            add_le_add (mul_le_mul hPP_diff.le hlip_s (abs_nonneg _) hη_pos.le)
              (mul_le_mul (hM₂ s hsI.1 _ (hmem_α s hsI.1)) (hvar_bd α hα β hβ s hsI)
                (abs_nonneg _) hM₂_pos.le)
      _ = (η * E + M₂ * C * |β - α|) * |β - α| := by rw [← sq_abs, sq]; ring
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd_integrand
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hint_bd
  calc |β - α|⁻¹ * |∫ s in (0 : ℝ)..T, (partialP f s (odefFlow f 0 β s) -
          partialP f s (odefFlow f 0 α s) -
          (β - α) * (partialPP f s (odefFlow f 0 α s) * varDeriv1 f α s))|
      ≤ |β - α|⁻¹ * ((η * E + M₂ * C * |β - α|) * |β - α| * T) :=
          mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr habs_pos.le)
    _ = (η * E + M₂ * C * |β - α|) * T := by field_simp [habs_pos.ne']
    _ < (η * E + M₂ * C * δ₂) * T := by gcongr
    _ = ε := by simp only [η, δ₂]; field_simp [hT.ne', hE_pos.ne', hM₂_pos.ne', hC_pos.ne']; ring

private lemma continuousOn_intervalIntegral_param {H : ℝ × ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hH : ContinuousOn H (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..T, H (s, x)) (Icc (0 : ℝ) 1) := by
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro α hα ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (T + 1)) (div_pos hε (by linarith))
  refine ⟨δ, hδ_pos, fun β hβ hdist ↦ ?_⟩
  have hi_β : IntervalIntegrable (fun s ↦ H (s, β)) volume 0 T :=
    (hH.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, hβ⟩).intervalIntegrable_of_Icc hT
  have hi_α : IntervalIntegrable (fun s ↦ H (s, α)) volume 0 T :=
    (hH.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hs, hα⟩).intervalIntegrable_of_Icc hT
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_β hi_α, ← Real.norm_eq_abs]
  have hbd : ∀ s ∈ uIoc (0 : ℝ) T, ‖H (s, β) - H (s, α)‖ ≤ ε / (T + 1) := fun s hs ↦ by
    rw [uIoc_of_le hT] at hs
    have hclose : dist (s, β) (s, α) < δ := by
      rw [Prod.dist_eq, dist_self]; exact max_lt hδ_pos hdist
    have hlt := hδ (s, β) ⟨⟨hs.1.le, hs.2⟩, hβ⟩ (s, α) ⟨⟨hs.1.le, hs.2⟩, hα⟩ hclose
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
    exact le_of_lt hlt
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [sub_zero, abs_of_nonneg hT] at hint
  calc ‖∫ s in (0 : ℝ)..T, (H (s, β) - H (s, α))‖ ≤ ε / (T + 1) * T := hint
    _ < ε / (T + 1) * (T + 1) := mul_lt_mul_of_pos_left (lt_add_one T) (div_pos hε (by linarith))
    _ = ε := div_mul_cancel₀ ε (by linarith)

private lemma continuousOn_varDeriv1_prod {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ContinuousOn (fun q : ℝ × ℝ ↦ varDeriv1 f q.2 q.1) (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := by
  have hT := period_pos hf
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := hf.exists_partialP_abs_le
  have hcont_P := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.2.1
  have hflow := odefFlow_continuousOn_prod (b := T) hf
  let G : ℝ × ℝ → ℝ := fun q ↦ partialP f q.1 (odefFlow f 0 q.2 q.1)
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) :=
    hcont_P.comp (continuousOn_fst.prodMk hflow) fun q hq ↦
      ⟨hq.1.1, (isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hq.2)).1).1
        q.1 hq.1.1⟩
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  have hI_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, G (s, q.2))
      (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro ⟨t₀, α⟩ ⟨ht₀, hα⟩ ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (ε / (2 * (T + 1))) (by positivity)
    set δ₂ : ℝ := ε / (2 * M₁)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos (by positivity), fun ⟨t, β⟩ ⟨ht, hβ⟩ hdist ↦ ?_⟩
    have hdt : |t - t₀| < δ₂ := by
      have := (le_max_left (dist t t₀) (dist β α)).trans_lt hdist
      rw [Real.dist_eq] at this; exact this.trans_le (min_le_right _ _)
    have hdα : dist β α < δ₁ :=
      ((le_max_right (dist t t₀) (dist β α)).trans_lt hdist).trans_le (min_le_left _ _)
    have hi_β_t : IntervalIntegrable (fun s ↦ G (s, β)) volume 0 t :=
      (hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn (s := Icc 0 t)
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, hβ⟩).intervalIntegrable_of_Icc ht.1
    have hi_β_t0 : IntervalIntegrable (fun s ↦ G (s, β)) volume 0 t₀ :=
      (hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn (s := Icc 0 t₀)
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht₀.2⟩, hβ⟩).intervalIntegrable_of_Icc ht₀.1
    have hi_β_mid : IntervalIntegrable (fun s ↦ G (s, β)) volume t₀ t := by
      refine ContinuousOn.intervalIntegrable ?_
      exact hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦
        ⟨⟨(le_min ht₀.1 ht.1).trans hs.1, hs.2.trans (max_le ht₀.2 ht.2)⟩, hβ⟩
    have hi_α_t0 : IntervalIntegrable (fun s ↦ G (s, α)) volume 0 t₀ :=
      (hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn (s := Icc 0 t₀)
        fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht₀.2⟩, hα⟩).intervalIntegrable_of_Icc ht₀.1
    have hsplit : (∫ s in (0 : ℝ)..t, G (s, β)) - (∫ s in (0 : ℝ)..t₀, G (s, α)) =
        (∫ s in t₀..t, G (s, β)) + (∫ s in (0 : ℝ)..t₀, (G (s, β) - G (s, α))) := by
      rw [intervalIntegral.integral_sub hi_β_t0 hi_α_t0]
      linarith [intervalIntegral.integral_add_adjacent_intervals hi_β_t0 hi_β_mid]
    have hterm1 : |∫ s in t₀..t, G (s, β)| ≤ M₁ * |t - t₀| := by
      rw [← Real.norm_eq_abs]
      have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := M₁) fun s hs ↦ by
        have hs0 : 0 ≤ s := (le_min ht₀.1 ht.1).trans (Ioc_subset_Icc_self hs).1
        rw [Real.norm_eq_abs]
        exact hM₁ s hs0 _
          ((isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hβ)).1).1 s hs0)
      simpa only [mul_comm] using hb1
    have hterm2 : |∫ s in (0 : ℝ)..t₀, (G (s, β) - G (s, α))| ≤ ε / (2 * (T + 1)) * T := by
      rw [← Real.norm_eq_abs]
      have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := ε / (2 * (T + 1))) fun s hs ↦ by
        rw [uIoc_of_le ht₀.1] at hs
        have hclose : dist (s, β) (s, α) < δ₁ := by
          rw [Prod.dist_eq, dist_self]; exact max_lt hδ₁_pos hdα
        have hlt := hδ₁ (s, β) ⟨⟨hs.1.le, hs.2.trans ht₀.2⟩, hβ⟩
          (s, α) ⟨⟨hs.1.le, hs.2.trans ht₀.2⟩, hα⟩ hclose
        rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
        exact hlt.le
      rw [sub_zero, abs_of_nonneg ht₀.1] at hb2
      exact hb2.trans (mul_le_mul_of_nonneg_left ht₀.2 (by positivity))
    rw [Real.dist_eq, hsplit]
    calc |(∫ s in t₀..t, G (s, β)) + (∫ s in (0 : ℝ)..t₀, (G (s, β) - G (s, α)))|
        ≤ |∫ s in t₀..t, G (s, β)| + |∫ s in (0 : ℝ)..t₀, (G (s, β) - G (s, α))| :=
          abs_add_le _ _
      _ ≤ M₁ * |t - t₀| + ε / (2 * (T + 1)) * T := add_le_add hterm1 hterm2
      _ < M₁ * δ₂ + ε / (2 * (T + 1)) * (T + 1) :=
          add_lt_add (mul_lt_mul_of_pos_left hdt hM₁_pos)
            (mul_lt_mul_of_pos_left (lt_add_one T) (by positivity))
      _ = ε := by simp only [δ₂]; field_simp [hM₁_pos.ne', (show T + 1 ≠ 0 by linarith)]; ring
  exact (Real.continuous_exp.comp_continuousOn hI_cont).congr fun q _ ↦
    (varDeriv1_def f q.2 q.1).symm

/-- `C²` regularity of the Poincaré map on `[0, 1]`. -/
theorem contDiffOn_two_poincareMap {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ContDiffOn ℝ 2 (poincareMap f T) (Icc (0 : ℝ) 1) := by
  have hT := period_pos hf
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc_zero_one
  let I : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 x s)
  let I' : ℝ → ℝ := fun x ↦
    ∫ s in (0 : ℝ)..T, partialPP f s (odefFlow f 0 x s) * varDeriv1 f x s
  let g : ℝ → ℝ := fun x ↦ Real.exp (I x)
  have hg_deriv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt g (g x * I' x) (Icc (0 : ℝ) 1) x := fun x hx ↦
    (Real.hasDerivAt_exp (I x)).comp_hasDerivWithinAt x (hasDerivWithinAt_integral_partialP hf hx)
  have hI_cont : ContinuousOn I (Icc (0 : ℝ) 1) := fun x hx ↦
    (hasDerivWithinAt_integral_partialP hf hx).continuousWithinAt
  have hcont_PP := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.2.2
  have hH_cont : ContinuousOn (fun q : ℝ × ℝ ↦
      partialPP f q.1 (odefFlow f 0 q.2 q.1) * varDeriv1 f q.2 q.1)
      (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) :=
    (hcont_PP.comp (continuousOn_fst.prodMk (odefFlow_continuousOn_prod (b := T) hf))
      fun q hq ↦ ⟨hq.1.1, (isOdefSol_iff.mp (isOdefSolFrom_iff.mp
        (odefFlow_spec hf le_rfl hq.2)).1).1 q.1 hq.1.1⟩).mul (continuousOn_varDeriv1_prod hf)
  have hI'_cont : ContinuousOn I' (Icc (0 : ℝ) 1) :=
    continuousOn_intervalIntegral_param hT.le hH_cont
  have hg_cd1 : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1) := by
    rw [contDiffOn_one_iff_derivWithin huniq]
    refine ⟨fun x hx ↦ (hg_deriv x hx).differentiableWithinAt, ?_⟩
    exact ((Real.continuous_exp.comp_continuousOn hI_cont).mul hI'_cont).congr fun x hx ↦
      (hg_deriv x hx).derivWithin (huniq x hx)
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin huniq]
  refine ⟨fun x hx ↦ (hasDerivWithinAt_poincareMap hf hx).differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  exact hg_cd1.congr fun x hx ↦ derivWithin_poincareMap hf hx

/-- `C²` regularity of the Poincaré displacement on `[0, 1]`. -/
theorem contDiffOn_two_poincareDisp {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ContDiffOn ℝ 2 (poincareDisp f T) (Icc (0 : ℝ) 1) := by
  have hfn : (fun x ↦ poincareMap f T x - x) = poincareDisp f T :=
    funext fun x ↦ (poincareDisp_def f T x).symm
  rw [← hfn]
  exact (contDiffOn_two_poincareMap hf).sub contDiffOn_id

/-- `C²` regularity of the shifted Poincaré map on `[0, 1]`. -/
theorem contDiffOn_two_shiftedPoincareMap {f : ℝ → ℝ → ℝ} {T tbar : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) :
    ContDiffOn ℝ 2 (shiftedPoincareMap f tbar T) (Icc (0 : ℝ) 1) :=
  (contDiffOn_two_poincareMap (hf.shift htbar)).congr fun _ hx ↦
    shiftedPoincareMap_eq_poincareMap_shift hf htbar hx

/-- `C²` regularity of the shifted Poincaré displacement on `[0, 1]`. -/
theorem contDiffOn_two_shiftedPoincareDisp {f : ℝ → ℝ → ℝ} {T tbar : ℝ}
    (hf : HasBistableODEHyps f T) (htbar : 0 ≤ tbar) :
    ContDiffOn ℝ 2 (shiftedPoincareDisp f tbar T) (Icc (0 : ℝ) 1) :=
  (contDiffOn_two_poincareDisp (hf.shift htbar)).congr fun _ hx ↦
    shiftedPoincareDisp_eq_poincareDisp_shift hf htbar hx

/-! ### Attractivity criteria via the principal eigenvalue -/

private lemma periodic_add_nat_mul_T {f : ℝ → ℝ → ℝ} {T : ℝ} {pT : ℝ → ℝ}
    (hT : 0 < T) (hpT : IsPeriodicOdefSol f T pT) :
    ∀ n : ℕ, pT ((n : ℝ) * T) = pT 0 := fun n ↦ by
  obtain ⟨_, hTper⟩ := isPeriodicOdefSol_iff.mp hpT
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hTper _ (mul_nonneg n.cast_nonneg hT.le), ih]

/-- A `T`-periodic solution with strictly positive principal eigenvalue is attractive. -/
theorem isAttractivePeriodicSol_of_principalEigenvalue_pos {f : ℝ → ℝ → ℝ} {T : ℝ} {pT : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hpT : IsPeriodicOdefSol f T pT)
    (hlam : 0 < principalEigenvalue f T pT) :
    IsAttractivePeriodicSol f T pT := by
  have hT := period_pos hf
  obtain ⟨hsol_T, _⟩ := isPeriodicOdefSol_iff.mp hpT
  have hx₀ : pT 0 ∈ Icc (0 : ℝ) 1 := (isOdefSol_iff.mp hsol_T).1 0 le_rfl
  set x₀ : ℝ := pT 0
  set r₀ : ℝ := derivWithin (poincareMap f T) (Icc (0 : ℝ) 1) x₀
  have hr₀_eq : r₀ = Real.exp (-(principalEigenvalue f T pT) * T) :=
    derivWithin_poincareMap_periodic hf hpT
  have hr₀_pos : 0 < r₀ := hr₀_eq ▸ Real.exp_pos _
  have hr₀_lt : r₀ < 1 := by
    rw [hr₀_eq, Real.exp_lt_one_iff]
    nlinarith
  set r : ℝ := (r₀ + 1) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hfix : poincareMap f T x₀ = x₀ := hpT.poincareMap_fixed hf
  have hd : HasDerivWithinAt (poincareMap f T) r₀ (Icc (0 : ℝ) 1) x₀ := by
    rw [show r₀ = Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 x₀ s)) from
      derivWithin_poincareMap hf hx₀]
    exact hasDerivWithinAt_poincareMap hf hx₀
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds] at hd
  obtain ⟨η, hη_pos, hη⟩ := hd (r - r₀) (by dsimp only [r]; linarith)
  have hcontract : ∀ x ∈ Icc (0 : ℝ) 1, |x - x₀| < η →
      |poincareMap f T x - x₀| ≤ r * |x - x₀| := fun x hx hclose ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · rw [hfix, sub_self, abs_zero, mul_zero]
    have hlt := hη hx (by rwa [Real.dist_eq])
    rw [Real.dist_eq, sub_zero] at hlt
    simp only [Real.norm_eq_abs, hfix, smul_eq_mul] at hlt
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _))] at hlt
    have habs_pos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hrem : |poincareMap f T x - x₀ - r₀ * (x - x₀)| ≤ (r - r₀) * |x - x₀| := by
      have hmul := mul_le_mul_of_nonneg_left hlt.le habs_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul] at hmul
      simpa only [mul_comm r₀ (x - x₀), mul_comm |x - x₀| (r - r₀)] using hmul
    calc |poincareMap f T x - x₀|
        = |(poincareMap f T x - x₀ - r₀ * (x - x₀)) + r₀ * (x - x₀)| := by ring_nf
      _ ≤ |poincareMap f T x - x₀ - r₀ * (x - x₀)| + |r₀ * (x - x₀)| := abs_add_le _ _
      _ = |poincareMap f T x - x₀ - r₀ * (x - x₀)| + r₀ * |x - x₀| := by
            rw [abs_mul, abs_of_pos hr₀_pos]
      _ ≤ (r - r₀) * |x - x₀| + r₀ * |x - x₀| := by linarith
      _ = r * |x - x₀| := by ring
  have hiter : ∀ x ∈ Icc (0 : ℝ) 1, |x - x₀| < η → ∀ n : ℕ,
      (poincareMap f T)^[n] x ∈ Icc (0 : ℝ) 1 ∧
        |(poincareMap f T)^[n] x - x₀| ≤ r ^ n * |x - x₀| := fun x hx hclose n ↦ by
    induction n with
    | zero => simp [hx]
    | succ n ih =>
        rw [iterate_succ_apply']
        have hlt_n : |(poincareMap f T)^[n] x - x₀| < η := by
          have hrn : r ^ n ≤ 1 := pow_le_one₀ hr_pos.le hr_lt.le
          calc |(poincareMap f T)^[n] x - x₀| ≤ r ^ n * |x - x₀| := ih.2
            _ ≤ 1 * |x - x₀| := mul_le_mul_of_nonneg_right hrn (abs_nonneg _)
            _ = |x - x₀| := one_mul _
            _ < η := hclose
        refine ⟨poincareMap_mem_Icc hf ih.1, ?_⟩
        calc |poincareMap f T ((poincareMap f T)^[n] x) - x₀|
            ≤ r * |(poincareMap f T)^[n] x - x₀| := hcontract _ ih.1 hlt_n
          _ ≤ r * (r ^ n * |x - x₀|) := mul_le_mul_of_nonneg_left ih.2 hr_pos.le
          _ = r ^ (n + 1) * |x - x₀| := by rw [pow_succ']; ring
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  refine isAttractivePeriodicSol_iff.mpr ⟨hpT, η, hη_pos, fun p hp hclose ↦ ?_⟩
  have hp0 : p 0 ∈ Icc (0 : ℝ) 1 := (isOdefSol_iff.mp hp).1 0 le_rfl
  have hpeq : ∀ t ∈ Ici (0 : ℝ), p t = odefFlow f 0 (p 0) t :=
    isOdefSolFrom_eq_odefFlow hf le_rfl (isOdefSolFrom_iff.mpr ⟨hp, rfl⟩)
  have hfloor_top : Tendsto (fun t : ℝ ↦ Nat.floor (t / T)) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT)
  have hdom : Tendsto (fun t : ℝ ↦
      r ^ (Nat.floor (t / T)) * |p 0 - x₀| * Real.exp ((Lf : ℝ) * T)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ ↦ r ^ (Nat.floor (t / T))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).comp hfloor_top
    simpa only [zero_mul] using (hpow.mul_const |p 0 - x₀|).mul_const (Real.exp ((Lf : ℝ) * T))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hdom
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  let n : ℕ := Nat.floor (t / T)
  have hnT_nn : 0 ≤ (n : ℝ) * T := mul_nonneg n.cast_nonneg hT.le
  have hnT_le : (n : ℝ) * T ≤ t := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))]
  have ht_lt : t < ((n : ℝ) + 1) * T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have hsub : Ici ((n : ℝ) * T) ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hnT_nn
  have hp_n : IsOdefSol f ((n : ℝ) * T) p :=
    isOdefSol_iff.mpr ⟨fun s hs ↦ (isOdefSol_iff.mp hp).1 s (hsub hs),
      fun s hs ↦ ((isOdefSol_iff.mp hp).2 s (hsub hs)).mono hsub⟩
  have hpT_n : IsOdefSol f ((n : ℝ) * T) pT :=
    isOdefSol_iff.mpr ⟨fun s hs ↦ (isOdefSol_iff.mp hsol_T).1 s (hsub hs),
      fun s hs ↦ ((isOdefSol_iff.mp hsol_T).2 s (hsub hs)).mono hsub⟩
  have hlip := odefFlow_Lipschitz hf hLf hnT_nn hp_n hpT_n t hnT_le
  rw [hpeq ((n : ℝ) * T) hnT_nn, poincareMap_iterate hf hp0 n,
    periodic_add_nat_mul_T hT hpT n] at hlip
  calc |p t - pT t|
      ≤ |(poincareMap f T)^[n] (p 0) - x₀| * Real.exp ((Lf : ℝ) * (t - (n : ℝ) * T)) := hlip
    _ ≤ (r ^ n * |p 0 - x₀|) * Real.exp ((Lf : ℝ) * T) :=
        mul_le_mul (hiter (p 0) hp0 hclose n).2
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) Lf.coe_nonneg))
          (Real.exp_pos _).le (by positivity)

/-- A `T`-periodic solution with strictly negative principal eigenvalue is not attractive. -/
theorem not_isAttractivePeriodicSol_of_principalEigenvalue_neg {f : ℝ → ℝ → ℝ} {T : ℝ} {pT : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hpT : IsPeriodicOdefSol f T pT)
    (hlam : principalEigenvalue f T pT < 0) :
    ¬ IsAttractivePeriodicSol f T pT := by
  intro hattr
  have hT := period_pos hf
  obtain ⟨_, η, hη_pos, hη_conv⟩ := isAttractivePeriodicSol_iff.mp hattr
  obtain ⟨hsol_T, _⟩ := isPeriodicOdefSol_iff.mp hpT
  have hx₀ : pT 0 ∈ Icc (0 : ℝ) 1 := (isOdefSol_iff.mp hsol_T).1 0 le_rfl
  set x₀ : ℝ := pT 0
  set r₀ : ℝ := derivWithin (poincareMap f T) (Icc (0 : ℝ) 1) x₀
  have hr₀_eq : r₀ = Real.exp (-(principalEigenvalue f T pT) * T) :=
    derivWithin_poincareMap_periodic hf hpT
  have hr₀_gt : 1 < r₀ := by
    rw [hr₀_eq, Real.one_lt_exp_iff]
    nlinarith
  set r : ℝ := (1 + r₀) / 2
  have hr_gt : 1 < r := by dsimp only [r]; linarith
  have hfix : poincareMap f T x₀ = x₀ := hpT.poincareMap_fixed hf
  have hd : HasDerivWithinAt (poincareMap f T) r₀ (Icc (0 : ℝ) 1) x₀ := by
    rw [show r₀ = Real.exp (∫ s in (0 : ℝ)..T, partialP f s (odefFlow f 0 x₀ s)) from
      derivWithin_poincareMap hf hx₀]
    exact hasDerivWithinAt_poincareMap hf hx₀
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds] at hd
  obtain ⟨δ, hδ_pos, hδ⟩ := hd (r₀ - r) (by dsimp only [r]; linarith)
  have hexpand : ∀ x ∈ Icc (0 : ℝ) 1, |x - x₀| < δ →
      r * |x - x₀| ≤ |poincareMap f T x - x₀| := fun x hx hclose ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · rw [hfix, sub_self, abs_zero, mul_zero]
    have hlt := hδ hx (by rwa [Real.dist_eq])
    rw [Real.dist_eq, sub_zero] at hlt
    simp only [Real.norm_eq_abs, hfix, smul_eq_mul] at hlt
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _))] at hlt
    have habs_pos : 0 < |x - x₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hrem : |poincareMap f T x - x₀ - r₀ * (x - x₀)| ≤ (r₀ - r) * |x - x₀| := by
      have hmul := mul_le_mul_of_nonneg_left hlt.le habs_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul] at hmul
      simpa only [mul_comm r₀ (x - x₀), mul_comm |x - x₀| (r₀ - r)] using hmul
    have htri : |r₀ * (x - x₀)| ≤
        |poincareMap f T x - x₀| + |poincareMap f T x - x₀ - r₀ * (x - x₀)| := by
      calc |r₀ * (x - x₀)|
          = |(poincareMap f T x - x₀) - (poincareMap f T x - x₀ - r₀ * (x - x₀))| := by ring_nf
        _ ≤ |poincareMap f T x - x₀| + |poincareMap f T x - x₀ - r₀ * (x - x₀)| := abs_sub _ _
    rw [abs_mul, abs_of_pos (zero_lt_one.trans hr₀_gt)] at htri
    linarith
  obtain ⟨x, hx_mem, hx_ne, hx_close⟩ :
      ∃ x ∈ Icc (0 : ℝ) 1, x ≠ x₀ ∧ |x - x₀| < η := by
    rcases lt_or_eq_of_le hx₀.2 with hlt | heq
    · set d : ℝ := min (η / 2) ((1 - x₀) / 2)
      have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
      refine ⟨x₀ + d, ⟨by linarith [hx₀.1], by linarith [min_le_right (η / 2) ((1 - x₀) / 2)]⟩,
        by linarith, ?_⟩
      rw [add_sub_cancel_left, abs_of_pos hd_pos]
      linarith [min_le_left (η / 2) ((1 - x₀) / 2)]
    · set d : ℝ := min (η / 2) (1 / 2)
      have hd_pos : 0 < d := lt_min (by linarith) (by norm_num)
      refine ⟨x₀ - d, ⟨by linarith [min_le_right (η / 2) (1 / 2 : ℝ)], by linarith⟩,
        by linarith, ?_⟩
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]
      linarith [min_le_left (η / 2) (1 / 2 : ℝ)]
  obtain ⟨hp_sol, hp_init⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf le_rfl hx_mem)
  have htend := hη_conv (odefFlow f 0 x) hp_sol (by rwa [hp_init])
  have hseq_tend : Tendsto (fun n : ℕ ↦ |(poincareMap f T)^[n] x - x₀|) atTop (𝓝 0) := by
    have hmul_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * T) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hT
    have hcomp := htend.comp hmul_top
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [poincareMap_iterate hf hx_mem n, periodic_add_nat_mul_T hT hpT n]
  have hiter_mem : ∀ n : ℕ, (poincareMap f T)^[n] x ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    induction n with
    | zero => simpa using hx_mem
    | succ n ih => rw [iterate_succ_apply']; exact poincareMap_mem_Icc hf ih
  have hiter_ne : ∀ n : ℕ, (poincareMap f T)^[n] x ≠ x₀ := fun n ↦ by
    induction n with
    | zero => simpa using hx_ne
    | succ n ih =>
        rw [iterate_succ_apply']
        intro heq
        exact ih ((poincareMap_strictMonoOn hf).injOn (hiter_mem n) hx₀ (heq.trans hfix.symm))
  have hev_lt : ∀ᶠ n : ℕ in atTop, |(poincareMap f T)^[n] x - x₀| < δ :=
    hseq_tend.eventually (gt_mem_nhds hδ_pos)
  rw [Filter.eventually_atTop] at hev_lt
  obtain ⟨N, hN⟩ := hev_lt
  have hge_N : ∀ k : ℕ, |(poincareMap f T)^[N] x - x₀| ≤ |(poincareMap f T)^[N + k] x - x₀| :=
    fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [← Nat.add_assoc, iterate_succ_apply']
          have hstep := hexpand _ (hiter_mem (N + k)) (hN (N + k) (Nat.le_add_right N k))
          have h1 : |(poincareMap f T)^[N + k] x - x₀| ≤
              r * |(poincareMap f T)^[N + k] x - x₀| :=
            le_mul_of_one_le_left (abs_nonneg _) hr_gt.le
          exact ih.trans (h1.trans hstep)
  have hpos_N : 0 < |(poincareMap f T)^[N] x - x₀| := abs_pos.mpr (sub_ne_zero.mpr (hiter_ne N))
  have hev_small : ∀ᶠ n : ℕ in atTop, |(poincareMap f T)^[n] x - x₀| <
      |(poincareMap f T)^[N] x - x₀| := hseq_tend.eventually (gt_mem_nhds hpos_N)
  rw [Filter.eventually_atTop] at hev_small
  obtain ⟨M, hM⟩ := hev_small
  have hcontra := hM (N + M) (Nat.le_add_left M N)
  linarith [hge_N M]

/-- Under `(H1')`–`(H4)`, the constant solution `0` is an attractive `T`-periodic solution. -/
theorem isAttractivePeriodicSol_zero {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    IsAttractivePeriodicSol f T (fun _ ↦ (0 : ℝ)) := by
  have hzero := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  have hper : IsPeriodicOdefSol f T (fun _ ↦ (0 : ℝ)) :=
    isPeriodicOdefSol_iff.mpr ⟨isOdefSol_iff.mpr ⟨fun _ _ ↦ left_mem_Icc.mpr zero_le_one,
      fun t ht ↦ by rw [(hzero t ht).1]; exact hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)⟩,
      fun _ _ ↦ rfl⟩
  have hlam : 0 < principalEigenvalue f T (fun _ ↦ (0 : ℝ)) := by
    rw [principalEigenvalue_def]
    have hneg := (hasNegBoundaryMeanDeriv_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.2).1
    linarith
  exact isAttractivePeriodicSol_of_principalEigenvalue_pos hf hper hlam

/-- Under `(H1')`–`(H4)`, the constant solution `1` is an attractive `T`-periodic solution. -/
theorem isAttractivePeriodicSol_one {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    IsAttractivePeriodicSol f T (fun _ ↦ (1 : ℝ)) := by
  have hzero := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  have hper : IsPeriodicOdefSol f T (fun _ ↦ (1 : ℝ)) :=
    isPeriodicOdefSol_iff.mpr ⟨isOdefSol_iff.mpr ⟨fun _ _ ↦ right_mem_Icc.mpr zero_le_one,
      fun t ht ↦ by rw [(hzero t ht).2]; exact hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ)⟩,
      fun _ _ ↦ rfl⟩
  have hlam : 0 < principalEigenvalue f T (fun _ ↦ (1 : ℝ)) := by
    rw [principalEigenvalue_def]
    have hneg := (hasNegBoundaryMeanDeriv_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.2).2
    linarith
  exact isAttractivePeriodicSol_of_principalEigenvalue_pos hf hper hlam

end Papers.arxiv_2601_08630
