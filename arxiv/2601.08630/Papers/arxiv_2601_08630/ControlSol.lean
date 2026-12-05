module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Nadin, David Nahmani, Nicolas
   Vauchelet, "Optimal Dirac controls for time-periodic bistable ODEs, application to population
   replacement", arXiv:2601.08630, https://arxiv.org/abs/2601.08630. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2601_08630.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ODE Flow, Carathéodory Control Well-Posedness, and Asymptotic Jump Problems

Proves uniform spatial bounds and time-shift invariance under `(H1')`–`(H4)`, global
well-posedness, invariance, comparison, cocycle, and Lipschitz stability for the uncontrolled
bistable ODE `\eqref{ODE}`, global Carathéodory well-posedness, `[0, 1]`- and `[0, 1)`-invariance,
and comparison for the controlled ODE `\eqref{controlsyst_g_wo_K}`, and global well-posedness and
comparison for the asymptotic single- and two-impulse Cauchy problems `\eqref{Cauchy_IVP}` and
`\eqref{Cauchy_IVP_2lachers}` from `arXiv:2601.08630` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_08630.HasBistableODEHyps.exists_abs_le`, `exists_partialP_abs_le`,
  `exists_partialPP_abs_le`, `exists_lipschitzOn`, `shift`, `HasCarryingCapacityHyp.shift`.
* `Papers.arxiv_2601_08630.clampedControlVF`, `clampedODEVF`,
  `isCaratheodoryLipschitzOn_clampedControlVF`, `isCaratheodoryLipschitzOn_clampedODEVF`,
  `isCaratheodoryControlSol_le_of_rhs_le`.
* `Papers.arxiv_2601_08630.odefFlow`, `odefFlow_spec`, `exists_isOdefSolFrom`,
  `isOdefSolFrom_unique`, `isOdefSol_le_of_le`, `isOdefSol_lt_of_lt`, `isOdefSol_mem_Ioo`,
  `isOdefSol_mem_Ico`, `isOdefSol_shift`, `isOdefSol_period_shift`, `odefFlow_add`,
  `odefFlow_zero`, `odefFlow_one`, `odefFlow_Lipschitz`.
* `Papers.arxiv_2601_08630.controlSol`, `controlSol_spec`, `exists_isCaratheodoryControlSol`,
  `isCaratheodoryControlSol_unique`, `controlSol_mem_Icc`, `controlSol_mem_Ico`,
  `controlSol_eq_zero_of_u_zero`, `controlSol_isOdefSol_after`, `controlSol_le_controlSol`.
* `Papers.arxiv_2601_08630.asymptoticJumpSol`, `asymptoticJumpSol_spec`,
  `exists_isAsymptoticJumpSol`, `isAsymptoticJumpSol_unique`,
  `isAsymptoticJumpSol_le_of_le`, `isAsymptoticJumpSol_lt_of_lt`.
* `Papers.arxiv_2601_08630.twoJumpSol`, `twoJumpSol_spec`,
  `exists_isTwoJumpSol`, `isTwoJumpSol_unique`, `isTwoJumpSol_le_of_le`.

## Source correspondence

* `main_results.tex`: `\eqref{ODE}`,
  `\eqref{controlsyst_g_wo_K}`, `\eqref{Cauchy_IVP}`, `\eqref{Cauchy_IVP_2lachers}`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2601_08630

/-! ### Uniform bounds, Lipschitz regularity, and time-shift invariance -/

private lemma exists_period_eq_nonneg_f {f : ℝ → ℝ → ℝ} {T t : ℝ}
    (hper : IsTimePeriodic f T) (ht : 0 ≤ t) :
    ∃ r ∈ Ico (0 : ℝ) T, ∀ p ∈ Icc (0 : ℝ) 1, f t p = f r p := by
  obtain ⟨hT, hTper⟩ := isTimePeriodic_iff.mp hper
  let k : ℕ := Nat.floor (t / T)
  have hr_ge : 0 ≤ t - (k : ℝ) * T := by
    linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))]
  have hr_lt : t - (k : ℝ) * T < T := by
    linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))]
  have hshift : ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1,
      f (s + (n : ℝ) * T) p = f s p := fun n ↦ by
    induction n with
    | zero => intro _ _ _ _; simp
    | succ n ih =>
        intro s hs p hp
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hTper _ (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)) p hp, ih s hs p hp]
  exact ⟨t - (k : ℝ) * T, ⟨hr_ge, hr_lt⟩, fun p hp ↦ by
    simpa only [sub_add_cancel] using hshift k (t - (k : ℝ) * T) hr_ge p hp⟩

private lemma partialP_eq_of_eqOn {f : ℝ → ℝ → ℝ} {t r : ℝ}
    (heq : ∀ p ∈ Icc (0 : ℝ) 1, f t p = f r p) :
    ∀ p ∈ Icc (0 : ℝ) 1, partialP f t p = partialP f r p := fun p hp ↦ by
  simp only [partialP_def]; exact derivWithin_congr heq (heq p hp)

private lemma partialPP_eq_of_eqOn {f : ℝ → ℝ → ℝ} {t r : ℝ}
    (heq : ∀ p ∈ Icc (0 : ℝ) 1, f t p = f r p) :
    ∀ p ∈ Icc (0 : ℝ) 1, partialPP f t p = partialPP f r p := fun p hp ↦ by
  have hP := partialP_eq_of_eqOn heq
  simp only [partialPP_def]; exact derivWithin_congr hP (hP p hp)

private lemma exists_abs_le_of_periodic {φ : ℝ → ℝ → ℝ} {T : ℝ}
    (hcont : ContinuousOn (fun q : ℝ × ℝ ↦ φ q.1 q.2) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1))
    (hred : ∀ t ∈ Ici (0 : ℝ), ∃ r ∈ Ico (0 : ℝ) T, ∀ p ∈ Icc (0 : ℝ) 1, φ t p = φ r p) :
    ∃ M > 0, ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, |φ t p| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcont.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  refine ⟨max M 1, by positivity, fun t ht p hp ↦ ?_⟩
  obtain ⟨r, hr, heq⟩ := hred t ht
  rw [heq p hp, ← Real.norm_eq_abs]
  exact (hM (r, p) ⟨Ico_subset_Icc_self hr, hp⟩).trans (le_max_left M 1)

/-- Under `(H1')` and `(H2)`, `f` is uniformly bounded on `ℝ₊ × [0, 1]`. -/
theorem HasBistableODEHyps.exists_abs_le {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∃ Mf > 0, ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, |f t p| ≤ Mf := by
  obtain ⟨hreg, hper, _, _⟩ := hasBistableODEHyps_iff.mp hf
  exact exists_abs_le_of_periodic (hasSpatialC2Regularity_iff.mp hreg).1
    fun t ht ↦ exists_period_eq_nonneg_f hper ht

/-- Under `(H1')` and `(H2)`, `∂_p f` is uniformly bounded on `ℝ₊ × [0, 1]`. -/
theorem HasBistableODEHyps.exists_partialP_abs_le {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∃ M₁ > 0, ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, |partialP f t p| ≤ M₁ := by
  obtain ⟨hreg, hper, _, _⟩ := hasBistableODEHyps_iff.mp hf
  exact exists_abs_le_of_periodic (hasSpatialC2Regularity_iff.mp hreg).2.2.1 fun t ht ↦ by
    obtain ⟨r, hr, heq⟩ := exists_period_eq_nonneg_f hper ht
    exact ⟨r, hr, partialP_eq_of_eqOn heq⟩

/-- Under `(H1')` and `(H2)`, `∂_{pp} f` is uniformly bounded on `ℝ₊ × [0, 1]`. -/
theorem HasBistableODEHyps.exists_partialPP_abs_le {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∃ M₂ > 0, ∀ t ∈ Ici (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1, |partialPP f t p| ≤ M₂ := by
  obtain ⟨hreg, hper, _, _⟩ := hasBistableODEHyps_iff.mp hf
  exact exists_abs_le_of_periodic (hasSpatialC2Regularity_iff.mp hreg).2.2.2 fun t ht ↦ by
    obtain ⟨r, hr, heq⟩ := exists_period_eq_nonneg_f hper ht
    exact ⟨r, hr, partialPP_eq_of_eqOn heq⟩

/-- Under `(H1')` and `(H2)`, `p ↦ f(t, p)` is uniformly Lipschitz on `[0, 1]` for `t ≥ 0`. -/
theorem HasBistableODEHyps.exists_lipschitzOn {f : ℝ → ℝ → ℝ} {T : ℝ}
    (hf : HasBistableODEHyps f T) :
    ∃ Lf : ℝ≥0, ∀ t ∈ Ici (0 : ℝ), LipschitzOnWith Lf (f t) (Icc (0 : ℝ) 1) := by
  have hslice := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).2.1
  obtain ⟨M₁, _, hM₁⟩ := hf.exists_partialP_abs_le
  refine ⟨Real.toNNReal M₁, fun t ht ↦
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := partialP f t)
      (fun p hp ↦ by
        simpa only [partialP_def] using
          (((hslice t ht).contDiffWithinAt hp).differentiableWithinAt (by simp)).hasDerivWithinAt)
      (fun p hp ↦ by
        have hnorm : ‖partialP f t p‖ ≤ M₁ := by rw [Real.norm_eq_abs]; exact hM₁ t ht p hp
        rw [← coe_nnNorm] at hnorm
        exact NNReal.coe_le_coe.mp (hnorm.trans (Real.le_coe_toNNReal M₁)))⟩

private lemma intervalIntegral_shift_of_periodic {φ : ℝ → ℝ} {T t₀ : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn φ (Ici (0 : ℝ)))
    (hper : ∀ t ∈ Ici (0 : ℝ), φ (t + T) = φ t) (ht₀ : 0 ≤ t₀) :
    (∫ s in (0 : ℝ)..T, φ (t₀ + s)) = ∫ s in (0 : ℝ)..T, φ s := by
  have hshift_nat : ∀ n : ℕ, ∀ s ∈ Ici (0 : ℝ), φ (s + (n : ℝ) * T) = φ s := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
        intro s hs
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
          hper _ (add_nonneg hs (mul_nonneg n.cast_nonneg hT.le)), ih s hs]
  let k : ℕ := Nat.floor (t₀ / T)
  set r : ℝ := t₀ - (k : ℝ) * T
  have hr0 : 0 ≤ r := by linarith [(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht₀ hT.le))]
  have hrT : r < T := by linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t₀ / T))]
  have heq : EqOn (fun s ↦ φ (t₀ + s)) (fun s ↦ φ (r + s)) (uIcc (0 : ℝ) T) := fun s hs ↦ by
    rw [uIcc_of_le hT.le] at hs; dsimp only
    have hEqArg : r + s + (k : ℝ) * T = t₀ + s := by simp only [r]; ring
    rw [← hEqArg]; exact hshift_nat k (r + s) (add_nonneg hr0 hs.1)
  rw [intervalIntegral.integral_congr heq]
  have hcomp := intervalIntegral.integral_comp_add_left φ r (a := (0 : ℝ)) (b := T)
  rw [add_zero] at hcomp; rw [hcomp]
  have hi1 : IntervalIntegrable φ volume r T :=
    (hcont.mono (show Icc r T ⊆ Ici 0 from fun _ hs ↦ hr0.trans hs.1)).intervalIntegrable_of_Icc
      hrT.le
  have hi2 : IntervalIntegrable φ volume T (r + T) := by
    refine (hcont.mono (show Icc T (r + T) ⊆ Ici 0 from fun _ hs ↦ hT.le.trans hs.1))
      |>.intervalIntegrable_of_Icc (by linarith)
  have hi3 : IntervalIntegrable φ volume 0 r :=
    (hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr0
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have htail : (∫ s in T..(r + T), φ s) = ∫ u in (0 : ℝ)..r, φ u := by
    have hcomp2 := intervalIntegral.integral_comp_add_right φ T (a := (0 : ℝ)) (b := r)
    rw [zero_add] at hcomp2; rw [← hcomp2]
    exact intervalIntegral.integral_congr fun u hu ↦ hper u ((uIcc_of_le hr0 ▸ hu).1)
  rw [htail, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals hi3 hi1

/-- Time-shift invariance of `HasBistableODEHyps` for `t₀ ≥ 0`. -/
theorem HasBistableODEHyps.shift {f : ℝ → ℝ → ℝ} {T t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) :
    HasBistableODEHyps (fun s p ↦ f (t₀ + s) p) T := by
  obtain ⟨hreg, hper, hzero, hneg⟩ := hasBistableODEHyps_iff.mp hf
  obtain ⟨hcont_f, hslice, hcont_P, hcont_PP⟩ := hasSpatialC2Regularity_iff.mp hreg
  obtain ⟨hT, hTper⟩ := isTimePeriodic_iff.mp hper
  obtain ⟨hneg0, hneg1⟩ := hasNegBoundaryMeanDeriv_iff.mp hneg
  let sh : ℝ × ℝ → ℝ × ℝ := fun q ↦ (t₀ + q.1, q.2)
  have hsh_maps : MapsTo sh (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    fun _ hq ↦ ⟨add_nonneg ht₀ hq.1, hq.2⟩
  have hsh_cont : Continuous sh := (continuous_const.add continuous_fst).prodMk continuous_snd
  have hpartial_eq : ∀ s p, partialP (fun s' p' ↦ f (t₀ + s') p') s p = partialP f (t₀ + s) p :=
    fun s p ↦ by rw [partialP_def, partialP_def]
  have hpartialPP_eq : ∀ s p,
      partialPP (fun s' p' ↦ f (t₀ + s') p') s p = partialPP f (t₀ + s) p := fun s p ↦ by
    rw [partialPP_def, partialPP_def]; congr 1; funext q; exact hpartial_eq s q
  rw [hasBistableODEHyps_iff]
  refine ⟨hasSpatialC2Regularity_iff.mpr ⟨hcont_f.comp hsh_cont.continuousOn hsh_maps,
    fun s hs ↦ hslice (t₀ + s) (add_nonneg ht₀ hs), ?_, ?_⟩,
    isTimePeriodic_iff.mpr ⟨hT, fun s hs p hp ↦ by
      simpa only [add_assoc] using hTper (t₀ + s) (add_nonneg ht₀ hs) p hp⟩,
    hasZeroBoundary_iff.mpr fun s hs ↦ (hasZeroBoundary_iff.mp hzero) (t₀ + s) (add_nonneg ht₀ hs),
    hasNegBoundaryMeanDeriv_iff.mpr ?_⟩
  · simp_rw [hpartial_eq]; exact hcont_P.comp hsh_cont.continuousOn hsh_maps
  · simp_rw [hpartialPP_eq]; exact hcont_PP.comp hsh_cont.continuousOn hsh_maps
  · have hper_p (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
        ∀ t ∈ Ici (0 : ℝ), partialP f (t + T) p = partialP f t p :=
      fun t ht ↦ partialP_eq_of_eqOn (hTper t ht) p hp
    have hcont_p (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
        ContinuousOn (fun t ↦ partialP f t p) (Ici (0 : ℝ)) :=
      hcont_P.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hp⟩
    simp_rw [hpartial_eq]
    exact ⟨by rw [intervalIntegral_shift_of_periodic hT (hcont_p 0 (left_mem_Icc.mpr zero_le_one))
        (hper_p 0 (left_mem_Icc.mpr zero_le_one)) ht₀]; exact hneg0,
      by rw [intervalIntegral_shift_of_periodic hT (hcont_p 1 (right_mem_Icc.mpr zero_le_one))
        (hper_p 1 (right_mem_Icc.mpr zero_le_one)) ht₀]; exact hneg1⟩

/-- Time-shift invariance of `HasCarryingCapacityHyp` for `t₀ ≥ 0`. -/
theorem HasCarryingCapacityHyp.shift {K : ℝ → ℝ} {T t₀ : ℝ}
    (hK : HasCarryingCapacityHyp K T) (ht₀ : 0 ≤ t₀) :
    HasCarryingCapacityHyp (fun s ↦ K (t₀ + s)) T := by
  obtain ⟨hT, hcont, hper, _⟩ := hasCarryingCapacityHyp_iff.mp hK
  exact hasCarryingCapacityHyp_iff.mpr ⟨hT,
    hcont.comp (continuous_const.add continuous_id).continuousOn fun _ hs ↦ add_nonneg ht₀ hs,
    fun s hs ↦ by simpa only [add_assoc] using hper (t₀ + s) (add_nonneg ht₀ hs),
    fun s hs ↦ hK.pos_of_nonneg (add_nonneg ht₀ hs.1)⟩

/-! ### Clamped Carathéodory vector fields and scalar integral comparison -/

/-- Clamped Carathéodory control vector field `f(t, π_{[0,1]}(p)) + (u(t)/K(t)) g(π_{[0,1]}(p))`
agreeing with `\eqref{controlsyst_g_wo_K}` whenever `p ∈ [0, 1]`. -/
noncomputable def clampedControlVF (f : ℝ → ℝ → ℝ) (g K u : ℝ → ℝ) (t p : ℝ) : ℝ :=
  f t (Set.projIcc (0 : ℝ) 1 zero_le_one p) +
    (u t / K t) * g (Set.projIcc (0 : ℝ) 1 zero_le_one p)

theorem clampedControlVF_def (f : ℝ → ℝ → ℝ) (g K u : ℝ → ℝ) (t p : ℝ) :
    clampedControlVF f g K u t p =
      f t (Set.projIcc (0 : ℝ) 1 zero_le_one p) +
        (u t / K t) * g (Set.projIcc (0 : ℝ) 1 zero_le_one p) := by rfl

@[simp, grind =]
theorem clampedControlVF_apply (f : ℝ → ℝ → ℝ) (g K u : ℝ → ℝ) (t p : ℝ) :
    clampedControlVF f g K u t p =
      f t (Set.projIcc (0 : ℝ) 1 zero_le_one p) +
        (u t / K t) * g (Set.projIcc (0 : ℝ) 1 zero_le_one p) := by rfl

/-- Clamped uncontrolled vector field `f(t, π_{[0,1]}(p))`. -/
noncomputable def clampedODEVF (f : ℝ → ℝ → ℝ) (t p : ℝ) : ℝ :=
  f t (Set.projIcc (0 : ℝ) 1 zero_le_one p)

theorem clampedODEVF_def (f : ℝ → ℝ → ℝ) (t p : ℝ) :
    clampedODEVF f t p = f t (Set.projIcc (0 : ℝ) 1 zero_le_one p) := by rfl

@[simp, grind =]
theorem clampedODEVF_apply (f : ℝ → ℝ → ℝ) (t p : ℝ) :
    clampedODEVF f t p = f t (Set.projIcc (0 : ℝ) 1 zero_le_one p) := by rfl

private lemma abs_projIcc_sub_le (x y : ℝ) :
    |(Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) -
      (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)| ≤ |x - y| := by
  simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
    (LipschitzWith.projIcc zero_le_one).dist_le_mul x y

/-- The clamped control vector field is $L^1$-Carathéodory-Lipschitz on `[a, b]`. -/
theorem isCaratheodoryLipschitzOn_clampedControlVF {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ}
    {T a b Kmin : ℝ} {Lf Lg : ℝ≥0}
    (hf : HasBistableODEHyps f T)
    (hLf : ∀ t ∈ Ici (0 : ℝ), LipschitzOnWith Lf (f t) (Icc (0 : ℝ) 1))
    (hLg : LipschitzOnWith Lg g (Icc (0 : ℝ) 1))
    (hK : HasCarryingCapacityHyp K T)
    (hKmin_pos : 0 < Kmin) (hKmin : ∀ t ∈ Ici (0 : ℝ), Kmin ≤ K t)
    (ha : 0 ≤ a) (hab : a ≤ b) (hu : IntegrableOn u (Icc a b)) :
    ODE.IsCaratheodoryLipschitzOn (clampedControlVF f g K u) a b
      (fun s ↦ (Lf : ℝ) + (Lg : ℝ) * (|u s| / Kmin)) := by
  obtain ⟨hreg, _, hzero_b, _⟩ := hasBistableODEHyps_iff.mp hf
  have hcont_f := (hasSpatialC2Regularity_iff.mp hreg).1
  have hzero_f := hasZeroBoundary_iff.mp hzero_b
  have hKinv_cont : ContinuousOn (fun t ↦ (K t)⁻¹) (Icc a b) :=
    ((hasCarryingCapacityHyp_iff.mp hK).2.1.mono
      (show Icc a b ⊆ Ici 0 from fun _ ht ↦ ha.trans ht.1)).inv₀
      fun _ ht ↦ (hK.pos_of_nonneg (ha.trans ht.1)).ne'
  have hmeas : ∀ x, AEStronglyMeasurable
      (fun t ↦ clampedControlVF f g K u t x) (volume.restrict (Icc a b)) := fun x ↦ by
    set px : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
    have hf_cont : ContinuousOn (fun t ↦ f t px) (Icc a b) :=
      hcont_f.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ ht ↦ ⟨ha.trans ht.1, Subtype.coe_prop _⟩
    have huK_meas : AEStronglyMeasurable (fun t ↦ (u t / K t) * g px)
        (volume.restrict (Icc a b)) := by
      simp_rw [div_eq_mul_inv]
      exact (hu.aestronglyMeasurable.mul
        (hKinv_cont.aestronglyMeasurable measurableSet_Icc)).mul_const (g px)
    exact (hf_cont.aestronglyMeasurable measurableSet_Icc).add huK_meas
  have hzero : IntegrableOn (fun t ↦ clampedControlVF f g K u t 0) (Icc a b) := by
    refine ((hu.norm.div_const Kmin).mul_const |g 0|).mono' (hmeas 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hKt : Kmin ≤ K t := hKmin t (ha.trans ht.1)
    simp only [clampedControlVF_apply, Set.projIcc_left, (hzero_f t (ha.trans ht.1)).1,
      zero_add, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hKmin_pos.trans_le hKt)]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (abs_nonneg _) hKmin_pos hKt) (abs_nonneg _)
  refine ⟨hab, (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((hu.norm.div_const Kmin).const_mul (Lg : ℝ)),
    Filter.Eventually.of_forall fun _ ↦ by positivity, hmeas, hzero,
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht x y ↦ ?_⟩
  have ht0 : t ∈ Ici (0 : ℝ) := ha.trans ht.1
  set px : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  set py : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
  have hf_lip := (hLf t ht0).dist_le_mul px (Subtype.coe_prop _) py (Subtype.coe_prop _)
  have hg_lip := hLg.dist_le_mul px (Subtype.coe_prop _) py (Subtype.coe_prop _)
  simp only [Real.dist_eq] at hf_lip hg_lip
  have hpxy : |px - py| ≤ |x - y| := abs_projIcc_sub_le x y
  have hKt : Kmin ≤ K t := hKmin t ht0
  have huK_le : |u t / K t| ≤ |u t| / Kmin := by
    rw [abs_div, abs_of_pos (hKmin_pos.trans_le hKt)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hKmin_pos hKt
  simp only [clampedControlVF_apply, Real.norm_eq_abs]
  calc |f t px + (u t / K t) * g px - (f t py + (u t / K t) * g py)|
      = |(f t px - f t py) + (u t / K t) * (g px - g py)| := by ring_nf
    _ ≤ |f t px - f t py| + |(u t / K t) * (g px - g py)| := abs_add_le _ _
    _ = |f t px - f t py| + |u t / K t| * |g px - g py| := by rw [abs_mul]
    _ ≤ (Lf : ℝ) * |px - py| + (|u t| / Kmin) * ((Lg : ℝ) * |px - py|) := by gcongr
    _ = ((Lf : ℝ) + (Lg : ℝ) * (|u t| / Kmin)) * |px - py| := by ring
    _ ≤ ((Lf : ℝ) + (Lg : ℝ) * (|u t| / Kmin)) * |x - y| := by gcongr

/-- The clamped uncontrolled vector field `clampedODEVF f` is $L^1$-Carathéodory-Lipschitz on
`[a, b]` for `0 ≤ a ≤ b`. -/
theorem isCaratheodoryLipschitzOn_clampedODEVF {f : ℝ → ℝ → ℝ} {T a b : ℝ} {Lf : ℝ≥0}
    (hf : HasBistableODEHyps f T)
    (hLf : ∀ t ∈ Ici (0 : ℝ), LipschitzOnWith Lf (f t) (Icc (0 : ℝ) 1))
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (clampedODEVF f) a b (fun _ ↦ (Lf : ℝ)) := by
  obtain ⟨hreg, _, hzero_b, _⟩ := hasBistableODEHyps_iff.mp hf
  have hcont_f := (hasSpatialC2Regularity_iff.mp hreg).1
  have hzero_f := hasZeroBoundary_iff.mp hzero_b
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Filter.Eventually.of_forall fun _ ↦ Lf.coe_nonneg,
    fun x ↦ (hcont_f.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Icc a b) fun _ ht ↦ ⟨ha.trans ht.1, Subtype.coe_prop _⟩).aestronglyMeasurable
      measurableSet_Icc,
    (integrableOn_zero (μ := volume) (s := Icc a b)).congr_fun
      (fun t ht ↦ by simp [clampedODEVF_apply, (hzero_f t (ha.trans ht.1)).1]) measurableSet_Icc,
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht x y ↦ ?_⟩
  set px : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  set py : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
  have hf_lip := (hLf t (ha.trans ht.1)).dist_le_mul px (Subtype.coe_prop _) py (Subtype.coe_prop _)
  simp only [Real.dist_eq, clampedODEVF_apply, Real.norm_eq_abs] at hf_lip ⊢
  exact hf_lip.trans (mul_le_mul_of_nonneg_left (abs_projIcc_sub_le x y) Lf.coe_nonneg)

/-- General scalar Carathéodory comparison principle on `[a, b]`: if `p₁, p₂` solve integral
equations with `p₁(a) ≤ p₂(a)`, `F₁(s, p₂(s)) ≤ F₂(s, p₂(s))` a.e., and `F₁` is
$L^1$-Carathéodory-Lipschitz on `[a, b]`, then `p₁ ≤ p₂` on `[a, b]`. -/
theorem isCaratheodoryControlSol_le_of_rhs_le {F₁ F₂ : ℝ → ℝ → ℝ} {p₁ p₂ k : ℝ → ℝ} {a b : ℝ}
    (hF₁ : ODE.IsCaratheodoryLipschitzOn F₁ a b k)
    (hp₁ : ContinuousOn p₁ (Icc a b)) (hp₂ : ContinuousOn p₂ (Icc a b))
    (hF₂_int : IntegrableOn (fun s ↦ F₂ s (p₂ s)) (Icc a b))
    (h₁ : ∀ t ∈ Icc a b, p₁ t = p₁ a + ∫ s in a..t, F₁ s (p₁ s))
    (h₂ : ∀ t ∈ Icc a b, p₂ t = p₂ a + ∫ s in a..t, F₂ s (p₂ s))
    (hle_rhs : ∀ᵐ s ∂volume.restrict (Icc a b), F₁ s (p₂ s) ≤ F₂ s (p₂ s))
    (hinit : p₁ a ≤ p₂ a) :
    ∀ t ∈ Icc a b, p₁ t ≤ p₂ t := by
  intro t₁ ht₁
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {s ∈ Icc a t₁ | p₁ s ≤ p₂ s}
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have hdiff_cont : ContinuousOn (fun s ↦ p₁ s - p₂ s) (Icc a t₁) :=
    (hp₁.sub hp₂).mono (Icc_subset_Icc_right ht₁.2)
  have hS_closed : IsClosed S := by
    rw [show S = Icc a t₁ ∩ (fun s ↦ p₁ s - p₂ s) ⁻¹' Iic 0 by ext s; simp [S] ]
    exact hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨a, ⟨le_rfl, ht₁.1⟩, hinit⟩ hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by
    have := ht₀_mem.2; rw [h] at this; linarith
  have hgt_on : ∀ s ∈ Ioc t₀ t₁, p₂ s < p₁ s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩).not_gt hs.1
  have ht₀_eq : p₁ t₀ = p₂ t₀ := le_antisymm ht₀_mem.2 <| by
    have hsub : 𝓝[>] t₀ ≤ 𝓝[Icc a t₁] t₀ := nhdsWithin_le_of_mem (by
      filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
      exact ⟨ht₀_mem.1.1.trans hs.1.le, hs.2.le⟩)
    have hnn : 0 ≤ p₁ t₀ - p₂ t₀ := ge_of_tendsto ((hdiff_cont t₀ ht₀_mem.1).mono_left hsub)
      (by filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with s hs
          exact sub_nonneg.mpr (hgt_on s ⟨hs.1, hs.2.le⟩).le)
    linarith
  have hsub_ab : Icc t₀ t₁ ⊆ Icc a b := Icc_subset_Icc ht₀_mem.1.1 ht₁.2
  have hF₁p₁_int : IntegrableOn (fun s ↦ F₁ s (p₁ s)) (Icc a b) := hF₁.integrableOn_comp hp₁
  have hku_int : IntegrableOn (fun s ↦ k s * (p₁ s - p₂ s)) (Icc t₀ t₁) :=
    (hF₁.integrableOn_bound.mono_set hsub_ab).mul_continuousOn
      (hdiff_cont.mono (Icc_subset_Icc_left ht₀_mem.1.1)) isCompact_Icc
  have hgr : ∀ t ∈ Icc t₀ t₁, p₁ t - p₂ t ≤ 0 + ∫ s in t₀..t, k s * (p₁ s - p₂ s) := by
    intro t ht; rw [zero_add]
    have hsub_t : Icc t₀ t ⊆ Icc a b := (Icc_subset_Icc_right ht.2).trans hsub_ab
    have h1_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hF₁p₁_int.mono_set hsub_t)
    have h2_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hF₂_int.mono_set hsub_t)
    have h1_a := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_mem.1.1).mpr
      (hF₁p₁_int.mono_set (Icc_subset_Icc_right (ht₀_mem.1.2.trans ht₁.2)))
    have h2_a := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_mem.1.1).mpr
      (hF₂_int.mono_set (Icc_subset_Icc_right (ht₀_mem.1.2.trans ht₁.2)))
    have hdiff_eq : p₁ t - p₂ t = ∫ s in t₀..t, (F₁ s (p₁ s) - F₂ s (p₂ s)) := by
      rw [intervalIntegral.integral_sub h1_i h2_i]
      linarith [h₁ t (hsub_ab ht), h₁ t₀ (hsub_ab ⟨le_rfl, ht₀_lt.le⟩),
        h₂ t (hsub_ab ht), h₂ t₀ (hsub_ab ⟨le_rfl, ht₀_lt.le⟩), ht₀_eq,
        intervalIntegral.integral_add_adjacent_intervals h1_a h1_i,
        intervalIntegral.integral_add_adjacent_intervals h2_a h2_i]
    rw [hdiff_eq]
    refine intervalIntegral.integral_mono_ae_restrict ht.1 (h1_i.sub h2_i)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hku_int.mono_set (Icc_subset_Icc_right ht.2))) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t hF₁.ae_lipschitz,
      ae_restrict_of_ae_restrict_of_subset hsub_t hle_rhs,
      ae_restrict_mem measurableSet_Icc] with s hslip hsr hsI
    have hnn : 0 ≤ p₁ s - p₂ s := by
      rcases eq_or_lt_of_le hsI.1 with rfl | hgt
      · rw [ht₀_eq, sub_self]
      · exact sub_nonneg.mpr (hgt_on s ⟨hgt, hsI.2.trans ht.2⟩).le
    have hlip := hslip (p₁ s) (p₂ s)
    simp only [Real.norm_eq_abs, abs_of_nonneg hnn] at hlip
    linarith [(le_abs_self (F₁ s (p₁ s) - F₁ s (p₂ s))).trans hlip]
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (hdiff_cont.mono (Icc_subset_Icc_left ht₀_mem.1.1))
    (hF₁.integrableOn_bound.mono_set hsub_ab)
    (ae_restrict_of_ae_restrict_of_subset hsub_ab hF₁.ae_nonneg)
    hgr t₁ ⟨ht₀_lt.le, le_rfl⟩
  rw [zero_mul] at hres; linarith

/-! ### Global gluing helper and uncontrolled ODE well-posedness -/

private lemma continuousOn_Ici_of_Icc {p : ℝ → ℝ} {a : ℝ}
    (h : ∀ b ≥ a, ContinuousOn p (Icc a b)) : ContinuousOn p (Ici a) := fun t ht ↦ by
  have hta : a ≤ t := mem_Ici.mp ht
  refine ((h (t + 1) (by linarith)) t ⟨hta, by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))]
    with s hs1 hs2
  exact ⟨hs1, hs2.le⟩

private lemma exists_global_caratheodory_sol {F : ℝ → ℝ → ℝ} {k : ℝ → ℝ} {a : ℝ} (p₀ : ℝ)
    (hLip : ∀ n : ℕ, ODE.IsCaratheodoryLipschitzOn F a (a + (n : ℝ)) k) :
    ∃ p : ℝ → ℝ, ContinuousOn p (Ici a) ∧
      (∀ t ≥ a, AbsolutelyContinuousOnInterval p a t) ∧
      (∀ t ∈ Ici a, p t = p₀ + ∫ s in a..t, F s (p s)) := by
  let p : ℝ → ℝ := fun t ↦ (hLip (Nat.ceil (max (t - a) 0) + 1)).forwardSol p₀ t
  have hagree : ∀ m n : ℕ, m ≤ n →
      EqOn ((hLip m).forwardSol p₀) ((hLip n).forwardSol p₀) (Icc a (a + (m : ℝ))) := by
    intro m n hmn
    have hsub : Icc a (a + (m : ℝ)) ⊆ Icc a (a + (n : ℝ)) :=
      Icc_subset_Icc_right (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
    exact ((hLip m).eqOn_forwardSol_of_eq_add_intervalIntegral
      (((hLip n).continuousOn_forwardSol p₀).mono hsub)
      fun t ht ↦ (hLip n).forwardSol_eq_add_intervalIntegral p₀ t (hsub ht)).symm
  have hp_eqOn : ∀ N : ℕ, EqOn p ((hLip N).forwardSol p₀) (Icc a (a + (N : ℝ))) := fun N t ht ↦ by
    set M : ℕ := Nat.ceil (max (t - a) 0) + 1
    have htM : t ≤ a + (M : ℝ) := by
      have h1 : t - a ≤ max (t - a) 0 := le_max_left _ _
      have h2 : max (t - a) 0 ≤ (Nat.ceil (max (t - a) 0) : ℝ) := Nat.le_ceil _
      push_cast [M]; linarith
    rcases le_total M N with hMN | hNM
    · exact hagree M N hMN ⟨ht.1, htM⟩
    · exact (hagree N M hNM ht).symm
  have hle_ceil (b : ℝ) : b ≤ a + ((Nat.ceil (b - a) + 1 : ℕ) : ℝ) := by
    have h1 : b - a ≤ (Nat.ceil (b - a) : ℝ) := Nat.le_ceil _
    push_cast; linarith
  refine ⟨p, continuousOn_Ici_of_Icc fun b _ ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · let N : ℕ := Nat.ceil (b - a) + 1
    exact (((hLip N).continuousOn_forwardSol p₀).mono (Icc_subset_Icc_right (hle_ceil b))).congr
      fun s hs ↦ hp_eqOn N ⟨hs.1, hs.2.trans (hle_ceil b)⟩
  · let N : ℕ := Nat.ceil (t - a) + 1
    refine (((hLip N).absolutelyContinuousOnInterval_forwardSol p₀).mono
      (by rw [uIcc_of_le ht, uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) N])];
          exact Icc_subset_Icc_right (hle_ceil t))).congr fun s hs ↦ ?_
    exact (hp_eqOn N ⟨(uIcc_of_le ht ▸ hs).1, (uIcc_of_le ht ▸ hs).2.trans (hle_ceil t)⟩).symm
  · let N : ℕ := Nat.ceil (t - a) + 1
    rw [hp_eqOn N ⟨ht, hle_ceil t⟩,
      (hLip N).forwardSol_eq_add_intervalIntegral p₀ t ⟨ht, hle_ceil t⟩]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs; rw [hp_eqOn N ⟨hs.1, hs.2.trans (hle_ceil t)⟩]

private lemma hasDerivWithinAt_of_eq_add_intervalIntegral {F : ℝ → ℝ} {p : ℝ → ℝ} {a p₀ : ℝ}
    (hF : ContinuousOn F (Ici a))
    (heq : ∀ t ∈ Ici a, p t = p₀ + ∫ s in a..t, F s) :
    ∀ t ∈ Ici a, HasDerivWithinAt p (F t) (Ici a) t := fun t ht ↦ by
  have hta : a ≤ t := mem_Ici.mp ht
  have hint : IntervalIntegrable F volume a t :=
    (hF.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hta
  have hcont_b : ContinuousOn F (Icc a (t + 1)) := hF.mono Icc_subset_Ici_self
  have : Fact (t ∈ Icc a (t + 1)) := ⟨⟨hta, by linarith⟩⟩
  have hd_int := (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a (t + 1))
    hint (hcont_b.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hcont_b t ⟨hta, by linarith⟩)).const_add p₀
  have hd_ici : HasDerivWithinAt (fun u ↦ p₀ + ∫ s in a..u, F s) (F t) (Ici a) t :=
    hd_int.mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))]
        with s hs1 hs2
      exact ⟨hs1, hs2.le⟩)
  exact hd_ici.congr (fun s hs ↦ heq s hs) (heq t ht)

private lemma eq_add_intervalIntegral_of_isOdefSol {f : ℝ → ℝ → ℝ} {T t₀ : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) (hp : IsOdefSol f t₀ p) :
    ContinuousOn p (Ici t₀) ∧
    ∀ t ∈ Ici t₀, p t = p t₀ + ∫ s in t₀..t, clampedODEVF f s (p s) := by
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hp
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hp_cont : ContinuousOn p (Ici t₀) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hfp_cont : ContinuousOn (fun s ↦ f s (p s)) (Ici t₀) :=
    hcont_f.comp (continuousOn_id.prodMk hp_cont) fun s hs ↦ ⟨ht₀.trans hs, hmem s hs⟩
  refine ⟨hp_cont, fun t ht ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hp_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    ((hfp_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
  have hcongr : (∫ s in t₀..t, clampedODEVF f s (p s)) = ∫ s in t₀..t, f s (p s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [clampedODEVF_apply, Set.projIcc_of_mem _ (hmem s hs.1)]
  rw [hcongr, hftc]; ring

private lemma const_sol_zero_clampedODEVF {f : ℝ → ℝ → ℝ} {T t₀ t : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) :
    ∀ r ∈ Icc t₀ t, (0 : ℝ) = (0 : ℝ) + ∫ s in t₀..r, clampedODEVF f s 0 := fun r hr ↦ by
  have hzero_f := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  have hcon : (∫ s in t₀..r, clampedODEVF f s 0) = ∫ _ in t₀..r, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs; simp [clampedODEVF_apply, (hzero_f s (ht₀.trans hs.1)).1]
  rw [hcon, intervalIntegral.integral_zero, add_zero]

/-- Global existence for the uncontrolled bistable ODE `\eqref{ODE}` starting at `(t₀, p₀)`. -/
theorem exists_isOdefSolFrom {f : ℝ → ℝ → ℝ} {T t₀ p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) :
    ∃ p, IsOdefSolFrom f t₀ p₀ p := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hzero_f := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  obtain ⟨p, hp_cont, _, hp_int⟩ := exists_global_caratheodory_sol p₀ fun n ↦
    isCaratheodoryLipschitzOn_clampedODEVF hf hLf ht₀
      (show t₀ ≤ t₀ + (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hp0 : p t₀ = p₀ := by simpa using hp_int t₀ le_rfl
  have hp_mem : ∀ t ∈ Ici t₀, p t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    have hL := isCaratheodoryLipschitzOn_clampedODEVF hf hLf ht₀ ht
    have hone_sol : ∀ r ∈ Icc t₀ t, (1 : ℝ) = (1 : ℝ) + ∫ s in t₀..r, clampedODEVF f s 1 :=
      fun r hr ↦ by
        have hcon : (∫ s in t₀..r, clampedODEVF f s 1) = ∫ _ in t₀..r, (0 : ℝ) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hr.1] at hs; simp [clampedODEVF_apply, (hzero_f s (ht₀.trans hs.1)).2]
        rw [hcon, intervalIntegral.integral_zero, add_zero]
    exact ⟨isCaratheodoryControlSol_le_of_rhs_le hL continuousOn_const
        (hp_cont.mono Icc_subset_Ici_self) (hL.integrableOn_comp (hp_cont.mono Icc_subset_Ici_self))
        (const_sol_zero_clampedODEVF hf ht₀) (fun r hr ↦ by rw [hp0]; exact hp_int r hr.1)
        (Filter.Eventually.of_forall fun _ ↦ le_rfl) (by rw [hp0]; exact hp₀.1) t ⟨ht, le_rfl⟩,
      isCaratheodoryControlSol_le_of_rhs_le hL (hp_cont.mono Icc_subset_Ici_self) continuousOn_const
        (hL.integrableOn_comp continuousOn_const) (fun r hr ↦ by rw [hp0]; exact hp_int r hr.1)
        hone_sol (Filter.Eventually.of_forall fun _ ↦ le_rfl) (by rw [hp0]; exact hp₀.2)
        t ⟨ht, le_rfl⟩⟩
  have hp_int_f : ∀ t ∈ Ici t₀, p t = p₀ + ∫ s in t₀..t, f s (p s) := fun t ht ↦ by
    rw [hp_int t ht]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; simp [clampedODEVF_apply, Set.projIcc_of_mem _ (hp_mem s hs.1)]
  exact ⟨p, isOdefSolFrom_iff.mpr ⟨isOdefSol_iff.mpr ⟨hp_mem,
    hasDerivWithinAt_of_eq_add_intervalIntegral
      (hcont_f.comp (continuousOn_id.prodMk hp_cont) fun s hs ↦ ⟨ht₀.trans hs, hp_mem s hs⟩)
      hp_int_f⟩, hp0⟩⟩

/-- Global uniqueness of solutions of `\eqref{ODE}` on `[t₀, +∞)` with matching initial value. -/
theorem isOdefSolFrom_unique {f : ℝ → ℝ → ℝ} {T t₀ p₀ : ℝ} {p₁ p₂ : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀)
    (h₁ : IsOdefSolFrom f t₀ p₀ p₁) (h₂ : IsOdefSolFrom f t₀ p₀ p₂) :
    ∀ t ∈ Ici t₀, p₁ t = p₂ t := by
  obtain ⟨h1_sol, h1_0⟩ := isOdefSolFrom_iff.mp h₁
  obtain ⟨h2_sol, h2_0⟩ := isOdefSolFrom_iff.mp h₂
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨h1_cont, h1_int⟩ := eq_add_intervalIntegral_of_isOdefSol hf ht₀ h1_sol
  obtain ⟨h2_cont, h2_int⟩ := eq_add_intervalIntegral_of_isOdefSol hf ht₀ h2_sol
  intro t ht
  have hL := isCaratheodoryLipschitzOn_clampedODEVF hf hLf ht₀ ht
  have heq1 := hL.eqOn_forwardSol_of_eq_add_intervalIntegral (h1_cont.mono Icc_subset_Ici_self)
    fun r hr ↦ by simpa only [h1_0] using h1_int r hr.1
  have heq2 := hL.eqOn_forwardSol_of_eq_add_intervalIntegral (h2_cont.mono Icc_subset_Ici_self)
    fun r hr ↦ by simpa only [h2_0] using h2_int r hr.1
  exact (heq1 ⟨ht, le_rfl⟩).trans (heq2 ⟨ht, le_rfl⟩).symm

/-- Canonical global solution of `p' = f(t, p)` on `[t₀, +∞)` starting at `p(t₀) = p₀`. -/
noncomputable def odefFlow (f : ℝ → ℝ → ℝ) (t₀ p₀ : ℝ) : ℝ → ℝ :=
  @dite (ℝ → ℝ) (∃ p, IsOdefSolFrom f t₀ p₀ p) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ _ ↦ p₀)

theorem odefFlow_spec {f : ℝ → ℝ → ℝ} {T t₀ p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) :
    IsOdefSolFrom f t₀ p₀ (odefFlow f t₀ p₀) := by
  have hex : ∃ p, IsOdefSolFrom f t₀ p₀ p := exists_isOdefSolFrom hf ht₀ hp₀
  rw [odefFlow, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

theorem isOdefSolFrom_eq_odefFlow {f : ℝ → ℝ → ℝ} {T t₀ p₀ : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) (hp : IsOdefSolFrom f t₀ p₀ p) :
    ∀ t ∈ Ici t₀, p t = odefFlow f t₀ p₀ t := by
  have hp₀ : p₀ ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨hsol, h0⟩ := isOdefSolFrom_iff.mp hp
    rw [← h0]; exact (isOdefSol_iff.mp hsol).1 t₀ le_rfl
  exact isOdefSolFrom_unique hf ht₀ hp (odefFlow_spec hf ht₀ hp₀)

/-- Nonstrict comparison principle for `\eqref{ODE}` on `[t₀, +∞)`. -/
theorem isOdefSol_le_of_le {f : ℝ → ℝ → ℝ} {T t₀ : ℝ} {p₁ p₂ : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀)
    (h₁ : IsOdefSol f t₀ p₁) (h₂ : IsOdefSol f t₀ p₂) (hinit : p₁ t₀ ≤ p₂ t₀) :
    ∀ t ∈ Ici t₀, p₁ t ≤ p₂ t := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨h1_cont, h1_int⟩ := eq_add_intervalIntegral_of_isOdefSol hf ht₀ h₁
  obtain ⟨h2_cont, h2_int⟩ := eq_add_intervalIntegral_of_isOdefSol hf ht₀ h₂
  intro t ht
  have hL := isCaratheodoryLipschitzOn_clampedODEVF hf hLf ht₀ ht
  exact isCaratheodoryControlSol_le_of_rhs_le hL (h1_cont.mono Icc_subset_Ici_self)
    (h2_cont.mono Icc_subset_Ici_self) (hL.integrableOn_comp (h2_cont.mono Icc_subset_Ici_self))
    (fun r hr ↦ h1_int r hr.1) (fun r hr ↦ h2_int r hr.1)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) hinit t ⟨ht, le_rfl⟩

/-- Strict comparison principle for `\eqref{ODE}` on `[t₀, +∞)`. -/
theorem isOdefSol_lt_of_lt {f : ℝ → ℝ → ℝ} {T t₀ : ℝ} {p₁ p₂ : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀)
    (h₁ : IsOdefSol f t₀ p₁) (h₂ : IsOdefSol f t₀ p₂) (hinit : p₁ t₀ < p₂ t₀) :
    ∀ t ∈ Ici t₀, p₁ t < p₂ t := by
  have hle := isOdefSol_le_of_le hf ht₀ h₁ h₂ hinit.le
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨h1_cont, h1_int⟩ := eq_add_intervalIntegral_of_isOdefSol hf ht₀ h₁
  obtain ⟨h2_cont, h2_int⟩ := eq_add_intervalIntegral_of_isOdefSol hf ht₀ h₂
  intro t ht
  refine lt_of_le_of_ne (hle t ht) fun heq ↦ ?_
  have hL := isCaratheodoryLipschitzOn_clampedODEVF hf hLf ht₀ ht
  have hback : ∀ {p : ℝ → ℝ}, ContinuousOn p (Icc t₀ t) →
      (∀ r ∈ Icc t₀ t, p r = p t₀ + ∫ s in t₀..r, clampedODEVF f s (p s)) →
      ∀ r ∈ Icc t₀ t, p r = p t - ∫ s in r..t, clampedODEVF f s (p s) := fun hp_c hp_i r hr ↦ by
    have hint := hL.integrableOn_comp hp_c
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hint.mono_set (Icc_subset_Icc_right hr.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
        (hint.mono_set (Icc_subset_Icc_left hr.1)))
    linarith [hp_i t ⟨ht, le_rfl⟩, hp_i r hr, hsplit]
  have h1_eq := hL.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := p₁ t)
    (h1_cont.mono Icc_subset_Ici_self)
    (hback (h1_cont.mono Icc_subset_Ici_self) fun r hr ↦ h1_int r hr.1)
  have h2_eq := hL.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := p₁ t)
    (h2_cont.mono Icc_subset_Ici_self) fun r hr ↦ by
      rw [heq]; exact hback (h2_cont.mono Icc_subset_Ici_self) (fun u hu ↦ h2_int u hu.1) r hr
  exact hinit.ne ((h1_eq (left_mem_Icc.mpr ht)).trans (h2_eq (left_mem_Icc.mpr ht)).symm)

private lemma isOdefSolFrom_const_zero {f : ℝ → ℝ → ℝ} {T t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) :
    IsOdefSolFrom f t₀ 0 (fun _ ↦ (0 : ℝ)) := by
  have hzero_f := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  refine isOdefSolFrom_iff.mpr ⟨isOdefSol_iff.mpr ⟨fun _ _ ↦ left_mem_Icc.mpr zero_le_one,
    fun t ht ↦ ?_⟩, rfl⟩
  rw [(hzero_f t (ht₀.trans ht)).1]; exact hasDerivWithinAt_const t (Ici t₀) (0 : ℝ)

private lemma isOdefSolFrom_const_one {f : ℝ → ℝ → ℝ} {T t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) :
    IsOdefSolFrom f t₀ 1 (fun _ ↦ (1 : ℝ)) := by
  have hzero_f := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  refine isOdefSolFrom_iff.mpr ⟨isOdefSol_iff.mpr ⟨fun _ _ ↦ right_mem_Icc.mpr zero_le_one,
    fun t ht ↦ ?_⟩, rfl⟩
  rw [(hzero_f t (ht₀.trans ht)).2]; exact hasDerivWithinAt_const t (Ici t₀) (1 : ℝ)

/-- `(0, 1)`-invariance for solutions of `\eqref{ODE}`. -/
theorem isOdefSol_mem_Ioo {f : ℝ → ℝ → ℝ} {T t₀ : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀)
    (hp : IsOdefSol f t₀ p) (hp₀ : p t₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ t ∈ Ici t₀, p t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦
  ⟨isOdefSol_lt_of_lt hf ht₀ (isOdefSolFrom_iff.mp (isOdefSolFrom_const_zero hf ht₀)).1
      hp hp₀.1 t ht,
   isOdefSol_lt_of_lt hf ht₀ hp (isOdefSolFrom_iff.mp (isOdefSolFrom_const_one hf ht₀)).1
      hp₀.2 t ht⟩

/-- `[0, 1)`-invariance for solutions of `\eqref{ODE}`. -/
theorem isOdefSol_mem_Ico {f : ℝ → ℝ → ℝ} {T t₀ : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀)
    (hp : IsOdefSol f t₀ p) (hp₀ : p t₀ ∈ Ico (0 : ℝ) 1) :
    ∀ t ∈ Ici t₀, p t ∈ Ico (0 : ℝ) 1 := fun t ht ↦
  ⟨((isOdefSol_iff.mp hp).1 t ht).1,
   isOdefSol_lt_of_lt hf ht₀ hp (isOdefSolFrom_iff.mp (isOdefSolFrom_const_one hf ht₀)).1
      hp₀.2 t ht⟩

/-- Time-shift equivalence for `IsOdefSol`. -/
theorem isOdefSol_shift {f : ℝ → ℝ → ℝ} {t₀ : ℝ} {p : ℝ → ℝ} :
    IsOdefSol f t₀ p ↔ IsOdefSol (fun s q ↦ f (t₀ + s) q) 0 (fun s ↦ p (t₀ + s)) := by
  simp only [isOdefSol_iff]
  constructor
  · rintro ⟨hmem, hderiv⟩
    refine ⟨fun s hs ↦ hmem (t₀ + s) (mem_Ici.mpr (by linarith [mem_Ici.mp hs])), fun s hs ↦ ?_⟩
    have hcomp := (hderiv (t₀ + s) (mem_Ici.mpr (by linarith [mem_Ici.mp hs]))).comp s
      (((hasDerivAt_id s).const_add t₀).hasDerivWithinAt (s := Ici (0 : ℝ)))
      fun r hr ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hr])
    simpa only [Function.comp_def, mul_one] using hcomp
  · rintro ⟨hmem, hderiv⟩
    refine ⟨fun t ht ↦ by
        simpa only [add_sub_cancel] using hmem (t - t₀) (sub_nonneg.mpr ht),
      fun t ht ↦ ?_⟩
    have hcomp := (hderiv (t - t₀) (sub_nonneg.mpr ht)).comp t
      (((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt (s := Ici t₀))
      fun r hr ↦ sub_nonneg.mpr (mem_Ici.mp hr)
    have hfn : (fun s ↦ p (t₀ + s)) ∘ (fun r ↦ id r - t₀) = p := by funext r; simp
    rw [hfn] at hcomp
    simpa only [add_sub_cancel, mul_one] using hcomp

/-- Period-shift invariance for `IsOdefSol` under `(H2)`. -/
theorem isOdefSol_period_shift {f : ℝ → ℝ → ℝ} {T t₀ : ℝ} {p : ℝ → ℝ}
    (hper : IsTimePeriodic f T) (ht₀ : 0 ≤ t₀) (hp : IsOdefSol f t₀ p) :
    IsOdefSol f t₀ (fun s ↦ p (s + T)) := by
  obtain ⟨hT, hTper⟩ := isTimePeriodic_iff.mp hper
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp hp
  refine isOdefSol_iff.mpr ⟨fun s hs ↦ hmem (s + T) (mem_Ici.mpr (by linarith [mem_Ici.mp hs])),
    fun s hs ↦ ?_⟩
  have hsT : s + T ∈ Ici t₀ := mem_Ici.mpr (by linarith [mem_Ici.mp hs])
  have hcomp := (hderiv (s + T) hsT).comp s
    (((hasDerivAt_id s).add_const T).hasDerivWithinAt (s := Ici t₀))
    fun r hr ↦ mem_Ici.mpr (by dsimp; linarith [mem_Ici.mp hr])
  rw [mul_one, hTper s (ht₀.trans hs) (p (s + T)) (hmem (s + T) hsT)] at hcomp
  exact hcomp

/-- The zero equilibrium is fixed by `odefFlow`. -/
theorem odefFlow_zero {f : ℝ → ℝ → ℝ} {T t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) :
    ∀ t ∈ Ici t₀, odefFlow f t₀ 0 t = 0 := fun t ht ↦
  (isOdefSolFrom_eq_odefFlow hf ht₀ (isOdefSolFrom_const_zero hf ht₀) t ht).symm

/-- The unit equilibrium is fixed by `odefFlow`. -/
theorem odefFlow_one {f : ℝ → ℝ → ℝ} {T t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) :
    ∀ t ∈ Ici t₀, odefFlow f t₀ 1 t = 1 := fun t ht ↦
  (isOdefSolFrom_eq_odefFlow hf ht₀ (isOdefSolFrom_const_one hf ht₀) t ht).symm

/-- Cocycle (semigroup) property of `odefFlow`. -/
theorem odefFlow_add {f : ℝ → ℝ → ℝ} {T t₀ t₁ t p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1)
    (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ t) :
    odefFlow f t₀ p₀ t = odefFlow f t₁ (odefFlow f t₀ p₀ t₁) t := by
  obtain ⟨hmem, hderiv⟩ := isOdefSol_iff.mp (isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀ hp₀)).1
  have hsub : Ici t₁ ⊆ Ici t₀ := Ici_subset_Ici.mpr ht₀₁
  exact isOdefSolFrom_eq_odefFlow hf (ht₀.trans ht₀₁)
    (isOdefSolFrom_iff.mpr ⟨isOdefSol_iff.mpr ⟨fun s hs ↦ hmem s (hsub hs),
      fun s hs ↦ (hderiv s (hsub hs)).mono hsub⟩, rfl⟩) t ht₁

/-- Quantitative Grönwall Lipschitz stability of `odefFlow` with respect to initial data. -/
theorem odefFlow_Lipschitz {f : ℝ → ℝ → ℝ} {T t₀ : ℝ} {Lf : ℝ≥0} {p₁ p₂ : ℝ → ℝ}
    (hf : HasBistableODEHyps f T)
    (hLf : ∀ t ∈ Ici (0 : ℝ), LipschitzOnWith Lf (f t) (Icc (0 : ℝ) 1))
    (ht₀ : 0 ≤ t₀) (h₁ : IsOdefSol f t₀ p₁) (h₂ : IsOdefSol f t₀ p₂) :
    ∀ t ∈ Ici t₀, |p₁ t - p₂ t| ≤ |p₁ t₀ - p₂ t₀| * Real.exp ((Lf : ℝ) * (t - t₀)) := by
  obtain ⟨h1_cont, h1_int⟩ := eq_add_intervalIntegral_of_isOdefSol hf ht₀ h₁
  obtain ⟨h2_cont, h2_int⟩ := eq_add_intervalIntegral_of_isOdefSol hf ht₀ h₂
  intro t ht
  have hL := isCaratheodoryLipschitzOn_clampedODEVF hf hLf ht₀ ht
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral hL (h1_cont.mono Icc_subset_Ici_self)
    (h2_cont.mono Icc_subset_Ici_self) (hL.integrableOn_comp (h2_cont.mono Icc_subset_Ici_self))
    (fun r hr ↦ h1_int r hr.1) (fun r hr ↦ h2_int r hr.1) t ⟨ht, le_rfl⟩
  simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hbound
  simpa only [mul_comm (t - t₀) (Lf : ℝ)] using hbound

/-! ### Global Carathéodory controlled ODE well-posedness, invariance, and comparison -/

private lemma eq_add_intervalIntegral_clampedControlVF {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {p₀ : ℝ}
    {p : ℝ → ℝ} (hp : IsCaratheodoryControlSol f g K u p₀ p) :
    ∀ r ≥ (0 : ℝ), p r = p₀ + ∫ s in (0 : ℝ)..r, clampedControlVF f g K u s (p s) := by
  obtain ⟨hmem, _, _, _, hint⟩ := isCaratheodoryControlSol_iff.mp hp
  intro r hr
  rw [hint r hr]; congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hr] at hs; simp [clampedControlVF_apply, Set.projIcc_of_mem _ (hmem s hs.1)]

/-- Global existence of Carathéodory solutions for `\eqref{controlsyst_g_wo_K}` on `ℝ₊`. -/
theorem exists_isCaratheodoryControlSol {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (hu_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ u t) :
    ∃ p, IsCaratheodoryControlSol f g K u p₀ p := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨⟨Lg, hLg⟩, _, _, hg1⟩ := hasControlWeightHyp_iff.mp hg
  obtain ⟨Kmin, hKmin_pos, hKmin⟩ := hK.exists_pos_min
  have hzero_f := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  obtain ⟨p, hp_cont, hp_ac, hp_int⟩ := exists_global_caratheodory_sol (a := (0 : ℝ)) p₀ fun n ↦ by
    simpa only [zero_add] using isCaratheodoryLipschitzOn_clampedControlVF hf hLf hLg hK
      hKmin_pos hKmin le_rfl (Nat.cast_nonneg n) (hu_int n (Nat.cast_nonneg n))
  have hp0 : p 0 = p₀ := by simpa using hp_int 0 le_rfl
  have hp_mem : ∀ t ∈ Ici (0 : ℝ), p t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    have hL_ode := isCaratheodoryLipschitzOn_clampedODEVF hf hLf le_rfl ht
    have hL_ctrl := isCaratheodoryLipschitzOn_clampedControlVF hf hLf hLg hK
      hKmin_pos hKmin le_rfl ht (hu_int t ht)
    have hone_sol : ∀ r ∈ Icc 0 t,
        (1 : ℝ) = (1 : ℝ) + ∫ s in (0 : ℝ)..r, clampedControlVF f g K u s 1 := fun r hr ↦ by
      have hcon : (∫ s in (0 : ℝ)..r, clampedControlVF f g K u s 1) =
          ∫ _ in (0 : ℝ)..r, (0 : ℝ) := intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.1] at hs; simp [clampedControlVF_apply, (hzero_f s hs.1).2, hg1]
      rw [hcon, intervalIntegral.integral_zero, add_zero]
    have hle_rhs : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        clampedODEVF f s (p s) ≤ clampedControlVF f g K u s (p s) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hu_nn,
        ae_restrict_mem measurableSet_Icc] with s hus hsI
      simp only [clampedODEVF_apply, clampedControlVF_apply, le_add_iff_nonneg_right]
      exact mul_nonneg (div_nonneg hus (hK.pos_of_nonneg hsI.1).le)
        (hg.nonneg_of_mem (Subtype.coe_prop _))
    exact ⟨isCaratheodoryControlSol_le_of_rhs_le hL_ode continuousOn_const
        (hp_cont.mono Icc_subset_Ici_self)
        (hL_ctrl.integrableOn_comp (hp_cont.mono Icc_subset_Ici_self))
        (const_sol_zero_clampedODEVF hf le_rfl) (fun r hr ↦ by rw [hp0]; exact hp_int r hr.1)
        hle_rhs (by rw [hp0]; exact hp₀.1) t ⟨ht, le_rfl⟩,
      isCaratheodoryControlSol_le_of_rhs_le hL_ctrl (hp_cont.mono Icc_subset_Ici_self)
        continuousOn_const (hL_ctrl.integrableOn_comp continuousOn_const)
        (fun r hr ↦ by rw [hp0]; exact hp_int r hr.1) hone_sol
        (Filter.Eventually.of_forall fun _ ↦ le_rfl) (by rw [hp0]; exact hp₀.2) t ⟨ht, le_rfl⟩⟩
  refine ⟨p, isCaratheodoryControlSol_iff.mpr ⟨hp_mem, hp_cont, hp0, hp_ac, fun t ht ↦ ?_⟩⟩
  rw [hp_int t ht]; congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht] at hs; simp [clampedControlVF_apply, Set.projIcc_of_mem _ (hp_mem s hs.1)]

private lemma exists_caratheodoryLipschitzOn_clampedControlVF {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ}
    {T t : ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (ht : 0 ≤ t) (hu : IntegrableOn u (Icc 0 t)) :
    ∃ k, ODE.IsCaratheodoryLipschitzOn (clampedControlVF f g K u) 0 t k := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  obtain ⟨⟨Lg, hLg⟩, _, _, _⟩ := hasControlWeightHyp_iff.mp hg
  obtain ⟨Kmin, hKmin_pos, hKmin⟩ := hK.exists_pos_min
  exact ⟨_, isCaratheodoryLipschitzOn_clampedControlVF hf hLf hLg hK hKmin_pos hKmin le_rfl ht hu⟩

/-- Global uniqueness of Carathéodory solutions for `\eqref{controlsyst_g_wo_K}` on `ℝ₊`. -/
theorem isCaratheodoryControlSol_unique {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T p₀ : ℝ}
    {p₁ p₂ : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (h₁ : IsCaratheodoryControlSol f g K u p₀ p₁)
    (h₂ : IsCaratheodoryControlSol f g K u p₀ p₂) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t := fun t ht ↦ by
  obtain ⟨_, hL⟩ := exists_caratheodoryLipschitzOn_clampedControlVF hf hg hK ht (hu_int t ht)
  have heq1 := hL.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((isCaratheodoryControlSol_iff.mp h₁).2.1.mono Icc_subset_Ici_self)
    fun r hr ↦ eq_add_intervalIntegral_clampedControlVF h₁ r hr.1
  have heq2 := hL.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((isCaratheodoryControlSol_iff.mp h₂).2.1.mono Icc_subset_Ici_self)
    fun r hr ↦ eq_add_intervalIntegral_clampedControlVF h₂ r hr.1
  exact (heq1 ⟨ht, le_rfl⟩).trans (heq2 ⟨ht, le_rfl⟩).symm

/-- Canonical global Carathéodory solution of `\eqref{controlsyst_g_wo_K}` on `ℝ₊` with
initial value `p(0) = p₀`. -/
noncomputable def controlSol (f : ℝ → ℝ → ℝ) (g K u : ℝ → ℝ) (p₀ : ℝ) : ℝ → ℝ :=
  @dite (ℝ → ℝ) (∃ p, IsCaratheodoryControlSol f g K u p₀ p) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ _ ↦ p₀)

theorem controlSol_spec {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (hu_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ u t) :
    IsCaratheodoryControlSol f g K u p₀ (controlSol f g K u p₀) := by
  have hex := exists_isCaratheodoryControlSol hf hg hK hp₀ hu_int hu_nn
  rw [controlSol, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

theorem isCaratheodoryControlSol_eq_controlSol {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T p₀ : ℝ}
    {p : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (hp : IsCaratheodoryControlSol f g K u p₀ p) :
    ∀ t ∈ Ici (0 : ℝ), p t = controlSol f g K u p₀ t := by
  have hex : ∃ q, IsCaratheodoryControlSol f g K u p₀ q := ⟨p, hp⟩
  have hspec : IsCaratheodoryControlSol f g K u p₀ (controlSol f g K u p₀) := by
    rw [controlSol, dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
  exact isCaratheodoryControlSol_unique hf hg hK hu_int hp hspec

/-- `[0, 1]`-invariance of `controlSol`. -/
theorem controlSol_mem_Icc {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Icc (0 : ℝ) 1)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (hu_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ u t) :
    ∀ t ∈ Ici (0 : ℝ), controlSol f g K u p₀ t ∈ Icc (0 : ℝ) 1 :=
  (isCaratheodoryControlSol_iff.mp (controlSol_spec hf hg hK hp₀ hu_int hu_nn)).1

/-- `[0, 1)`-invariance of any Carathéodory control solution starting below `1`. -/
theorem isCaratheodoryControlSol_mem_Ico {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T p₀ : ℝ}
    {p : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (hp : IsCaratheodoryControlSol f g K u p₀ p) (hp₀ : p₀ < 1) :
    ∀ t ∈ Ici (0 : ℝ), p t ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨hmem, hcont, hp0, _, _⟩ := isCaratheodoryControlSol_iff.mp hp
  have hg1 := (hasControlWeightHyp_iff.mp hg).2.2.2
  have hzero_f := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  intro t ht
  refine ⟨(hmem t ht).1, lt_of_le_of_ne (hmem t ht).2 fun hpt1 ↦ ?_⟩
  obtain ⟨_, hL⟩ := exists_caratheodoryLipschitzOn_clampedControlVF hf hg hK ht (hu_int t ht)
  have hF_int := hL.integrableOn_comp (hcont.mono Icc_subset_Ici_self)
  have hcl := eq_add_intervalIntegral_clampedControlVF hp
  have hp_back : ∀ r ∈ Icc 0 t,
      p r = (1 : ℝ) - ∫ s in r..t, clampedControlVF f g K u s (p s) := fun r hr ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hF_int.mono_set (Icc_subset_Icc_right hr.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
        (hF_int.mono_set (Icc_subset_Icc_left hr.1)))
    have h1 := hcl t ht; rw [hpt1] at h1; linarith [hcl r hr.1, h1, hsplit]
  have hone_back : ∀ r ∈ Icc 0 t,
      (1 : ℝ) = (1 : ℝ) - ∫ s in r..t, clampedControlVF f g K u s 1 := fun r hr ↦ by
    have hcon : (∫ s in r..t, clampedControlVF f g K u s 1) = ∫ _ in r..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hr.2] at hs
        simp [clampedControlVF_apply, (hzero_f s (hr.1.trans hs.1)).2, hg1]
    rw [hcon, intervalIntegral.integral_zero, sub_zero]
  have heq_p := hL.eqOn_backwardSol_of_eq_sub_intervalIntegral (hcont.mono Icc_subset_Ici_self)
    hp_back
  have heq_1 := hL.eqOn_backwardSol_of_eq_sub_intervalIntegral continuousOn_const hone_back
  have h0 : p 0 = 1 := (heq_p (left_mem_Icc.mpr ht)).trans (heq_1 (left_mem_Icc.mpr ht)).symm
  linarith

/-- `[0, 1)`-invariance of `controlSol` for `p₀ ∈ [0, 1)`. -/
theorem controlSol_mem_Ico {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (hu_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ u t) :
    ∀ t ∈ Ici (0 : ℝ), controlSol f g K u p₀ t ∈ Ico (0 : ℝ) 1 :=
  isCaratheodoryControlSol_mem_Ico hf hg hK hu_int
    (controlSol_spec hf hg hK (Ico_subset_Icc_self hp₀) hu_int hu_nn) hp₀.2

/-- If `p₀ = 0` and `u = 0` a.e. on `[0, a]`, then the control solution vanishes on `[0, a]`. -/
theorem controlSol_eq_zero_of_u_zero {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T a : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (ha : 0 ≤ a) (hu0 : ∀ᵐ s ∂volume.restrict (Icc 0 a), u s = 0)
    (hp : IsCaratheodoryControlSol f g K u 0 p) :
    ∀ t ∈ Icc (0 : ℝ) a, p t = 0 := by
  have hzero_f := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  obtain ⟨_, hL⟩ := exists_caratheodoryLipschitzOn_clampedControlVF hf hg hK ha (hu_int a ha)
  have h0_cl : ∀ r ∈ Icc 0 a, (0 : ℝ) = 0 + ∫ s in (0 : ℝ)..r, clampedControlVF f g K u s 0 :=
    fun r hr ↦ by
      have hcon : (∫ s in (0 : ℝ)..r, clampedControlVF f g K u s 0) =
          ∫ _ in (0 : ℝ)..r, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hu_r := (ae_restrict_iff' measurableSet_Icc).mp
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hr.2) hu0)
        filter_upwards [hu_r] with s hs_u hs_uIoc
        rw [uIoc_of_le hr.1] at hs_uIoc
        simp [clampedControlVF_apply, (hzero_f s hs_uIoc.1.le).1, hs_u ⟨hs_uIoc.1.le, hs_uIoc.2⟩]
      rw [hcon, intervalIntegral.integral_zero, add_zero]
  have heq_p := hL.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((isCaratheodoryControlSol_iff.mp hp).2.1.mono Icc_subset_Ici_self)
    fun r hr ↦ eq_add_intervalIntegral_clampedControlVF hp r hr.1
  have heq_0 := hL.eqOn_forwardSol_of_eq_add_intervalIntegral continuousOn_const h0_cl
  exact fun t ht ↦ (heq_p ht).trans (heq_0 ht).symm

/-- If `u = 0` a.e. on `(a, +∞)`, then a Carathéodory control solution satisfies the uncontrolled
ODE `\eqref{ODE}` on `[a, +∞)`. -/
theorem controlSol_isOdefSol_after {f : ℝ → ℝ → ℝ} {g K u : ℝ → ℝ} {T p₀ a : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hu_int : ∀ b ≥ (0 : ℝ), IntegrableOn u (Icc 0 b))
    (ha : 0 ≤ a) (hu0 : ∀ᵐ s ∂volume.restrict (Ioi a), u s = 0)
    (hp : IsCaratheodoryControlSol f g K u p₀ p) :
    IsOdefSolFrom f a (p a) p := by
  obtain ⟨hmem, hcont, _, _, hint⟩ := isCaratheodoryControlSol_iff.mp hp
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  have hint_after : ∀ t ∈ Ici a, p t = p a + ∫ s in a..t, f s (p s) := fun t ht ↦ by
    have ht0 : 0 ≤ t := ha.trans ht
    obtain ⟨_, hL⟩ := exists_caratheodoryLipschitzOn_clampedControlVF hf hg hK ht0 (hu_int t ht0)
    have hRHS_int : IntegrableOn (fun s ↦ f s (p s) + (u s / K s) * g (p s)) (Icc 0 t) :=
      (hL.integrableOn_comp (hcont.mono Icc_subset_Ici_self)).congr_fun
        (fun s hs ↦ by simp [clampedControlVF_apply, Set.projIcc_of_mem _ (hmem s hs.1)])
        measurableSet_Icc
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
        (hRHS_int.mono_set (Icc_subset_Icc_right ht)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (hRHS_int.mono_set (Icc_subset_Icc_left ha)))
    rw [show p t = p a + ∫ s in a..t, (f s (p s) + (u s / K s) * g (p s)) by
      linarith [hint t ht0, hint a ha, hsplit] ]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hu0] with s hs_u hs_uIoc
    rw [uIoc_of_le ht] at hs_uIoc; simp [hs_u hs_uIoc.1]
  exact isOdefSolFrom_iff.mpr ⟨isOdefSol_iff.mpr ⟨fun t ht ↦ hmem t (ha.trans ht),
    hasDerivWithinAt_of_eq_add_intervalIntegral
      (hcont_f.comp (continuousOn_id.prodMk (hcont.mono (Ici_subset_Ici.mpr ha)))
        fun s hs ↦ ⟨ha.trans hs, hmem s (ha.trans hs)⟩)
      hint_after⟩, rfl⟩

/-- Comparison principle for Carathéodory control solutions with `p₀₁ ≤ p₀₂` and `u₁ ≤ u₂` a.e. -/
theorem isCaratheodoryControlSol_le_of_le {f : ℝ → ℝ → ℝ} {g K u₁ u₂ : ℝ → ℝ} {T p₀₁ p₀₂ : ℝ}
    {p₁ p₂ : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hu₁_int : ∀ b ≥ (0 : ℝ), IntegrableOn u₁ (Icc 0 b))
    (hu₂_int : ∀ b ≥ (0 : ℝ), IntegrableOn u₂ (Icc 0 b))
    (hp₀ : p₀₁ ≤ p₀₂) (hu_le : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u₁ t ≤ u₂ t)
    (h₁ : IsCaratheodoryControlSol f g K u₁ p₀₁ p₁)
    (h₂ : IsCaratheodoryControlSol f g K u₂ p₀₂ p₂) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t ≤ p₂ t := by
  obtain ⟨_, h1_cont, h1_0, _, _⟩ := isCaratheodoryControlSol_iff.mp h₁
  obtain ⟨_, h2_cont, h2_0, _, _⟩ := isCaratheodoryControlSol_iff.mp h₂
  intro t ht
  obtain ⟨_, hL₁⟩ := exists_caratheodoryLipschitzOn_clampedControlVF hf hg hK ht (hu₁_int t ht)
  obtain ⟨_, hL₂⟩ := exists_caratheodoryLipschitzOn_clampedControlVF hf hg hK ht (hu₂_int t ht)
  have hle_rhs : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      clampedControlVF f g K u₁ s (p₂ s) ≤ clampedControlVF f g K u₂ s (p₂ s) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hu_le,
      ae_restrict_mem measurableSet_Icc] with s hus hsI
    simp only [clampedControlVF_apply, add_le_add_iff_left]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hus (hK.pos_of_nonneg hsI.1).le)
      (hg.nonneg_of_mem (Subtype.coe_prop _))
  exact isCaratheodoryControlSol_le_of_rhs_le hL₁ (h1_cont.mono Icc_subset_Ici_self)
    (h2_cont.mono Icc_subset_Ici_self) (hL₂.integrableOn_comp (h2_cont.mono Icc_subset_Ici_self))
    (fun r hr ↦ by rw [h1_0]; exact eq_add_intervalIntegral_clampedControlVF h₁ r hr.1)
    (fun r hr ↦ by rw [h2_0]; exact eq_add_intervalIntegral_clampedControlVF h₂ r hr.1)
    hle_rhs (by rw [h1_0, h2_0]; exact hp₀) t ⟨ht, le_rfl⟩

/-- Monotonicity of `controlSol` in initial data and control input. -/
theorem controlSol_le_controlSol {f : ℝ → ℝ → ℝ} {g K u₁ u₂ : ℝ → ℝ} {T p₀₁ p₀₂ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hp₀₁ : p₀₁ ∈ Icc (0 : ℝ) 1) (hp₀₂ : p₀₂ ∈ Icc (0 : ℝ) 1)
    (hu₁_int : ∀ b ≥ (0 : ℝ), IntegrableOn u₁ (Icc 0 b))
    (hu₂_int : ∀ b ≥ (0 : ℝ), IntegrableOn u₂ (Icc 0 b))
    (hu₁_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ u₁ t)
    (hu₂_nn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 ≤ u₂ t)
    (hp₀ : p₀₁ ≤ p₀₂) (hu_le : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u₁ t ≤ u₂ t) :
    ∀ t ∈ Ici (0 : ℝ), controlSol f g K u₁ p₀₁ t ≤ controlSol f g K u₂ p₀₂ t :=
  isCaratheodoryControlSol_le_of_le hf hg hK hu₁_int hu₂_int hp₀ hu_le
    (controlSol_spec hf hg hK hp₀₁ hu₁_int hu₁_nn)
    (controlSol_spec hf hg hK hp₀₂ hu₂_int hu₂_nn)

/-! ### Asymptotic single-jump and two-jump Cauchy problems -/

private lemma strictMonoOn_controlAntiderivInv {g : ℝ → ℝ} (hg : HasControlWeightHyp g) :
    StrictMonoOn (controlAntiderivInv g) (Ici (0 : ℝ)) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
  have h1 := hg.controlAntiderivInv_spec hy₁
  have h2 := hg.controlAntiderivInv_spec hy₂
  by_contra hge; push Not at hge
  linarith [hg.strictMonoOn_controlAntideriv.monotoneOn h2.1 h1.1 hge, h1.2, h2.2]

private lemma eqOn_odefFlow_of_Ico_tendsto {f : ℝ → ℝ → ℝ} {T a b p_a p_b : ℝ} {p : ℝ → ℝ}
    (hf : HasBistableODEHyps f T) (ha : 0 ≤ a) (hab : a < b)
    (hmem : ∀ t ∈ Ico a b, p t ∈ Icc (0 : ℝ) 1) (hpb_mem : p_b ∈ Icc (0 : ℝ) 1)
    (hpa : p a = p_a) (hcont : ContinuousOn p (Ico a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt p (f t (p t)) t)
    (htend : Tendsto p (𝓝[<] b) (𝓝 p_b)) :
    EqOn p (odefFlow f a p_a) (Ico a b) ∧ p_b = odefFlow f a p_a b := by
  obtain ⟨Lf, hLf⟩ := hf.exists_lipschitzOn
  have hcont_f := (hasSpatialC2Regularity_iff.mp (hasBistableODEHyps_iff.mp hf).1).1
  let q : ℝ → ℝ := fun t ↦ if t < b then p t else p_b
  have hq_lt : ∀ t < b, q t = p t := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hq_b : q b = p_b := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl b)
  have hq_mem : ∀ t ∈ Icc a b, q t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    by_cases htb : t < b
    · rw [hq_lt t htb]; exact hmem t ⟨ht.1, htb⟩
    · rw [show q t = p_b from ite_eq_right_iff.mpr fun h ↦ absurd h htb]; exact hpb_mem
  have hq_cont : ContinuousOn q (Icc a b) := fun t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with htb | htb
    · have hsub : 𝓝[Icc a b] t ≤ 𝓝[Ico a b] t := nhdsWithin_le_of_mem (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htb)]
          with s hs1 hs2
        exact ⟨hs1.1, hs2⟩)
      rw [ContinuousWithinAt, hq_lt t htb]
      refine ((hcont t ⟨ht.1, htb⟩).mono_left hsub).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htb)] with s hs
      exact (hq_lt s hs).symm
    · subst htb; rw [ContinuousWithinAt, hq_b]
      have htend_Iic : Tendsto q (𝓝[≤] t) (𝓝 p_b) := by
        rw [show Iic t = Iio t ∪ {t} from Iio_union_right.symm, nhdsWithin_union, tendsto_sup]
        exact ⟨htend.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs
                                exact (hq_lt s hs).symm),
          by rw [nhdsWithin_singleton, ← hq_b]; exact tendsto_pure_nhds q t⟩
      exact htend_Iic.mono_left (nhdsWithin_mono t fun _ h ↦ h.2)
  have hfq_cont : ContinuousOn (fun s ↦ f s (q s)) (Icc a b) :=
    hcont_f.comp (continuousOn_id.prodMk hq_cont) fun s hs ↦ ⟨ha.trans hs.1, hq_mem s hs⟩
  have hq_int : ∀ t ∈ Icc a b, q t = p_a + ∫ s in a..t, clampedODEVF f s (q s) := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hq_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ by
        have hsb : s < b := hs.2.trans_le ht.2
        have hEq : q =ᶠ[𝓝 s] p := by
          filter_upwards [Iio_mem_nhds hsb] with r hr; exact hq_lt r hr
        rw [hq_lt s hsb]; exact (hderiv s ⟨hs.1, hsb⟩).congr_of_eventuallyEq hEq)
      ((hfq_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hcongr : (∫ s in a..t, clampedODEVF f s (q s)) = ∫ s in a..t, f s (q s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        simp [clampedODEVF_apply, Set.projIcc_of_mem _ (hq_mem s ⟨hs.1, hs.2.trans ht.2⟩)]
    rw [hcongr, hftc, hq_lt a hab, hpa]; ring
  have hpa_mem : p_a ∈ Icc (0 : ℝ) 1 := by rw [← hpa]; exact hmem a ⟨le_rfl, hab⟩
  obtain ⟨hflow_sol, hflow_0⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ha hpa_mem)
  obtain ⟨hflow_cont, hflow_int⟩ := eq_add_intervalIntegral_of_isOdefSol hf ha hflow_sol
  have hL := isCaratheodoryLipschitzOn_clampedODEVF hf hLf ha hab.le
  have heq_q := hL.eqOn_forwardSol_of_eq_add_intervalIntegral hq_cont hq_int
  have heq_flow := hL.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hflow_cont.mono Icc_subset_Ici_self) fun r hr ↦ by simpa only [hflow_0] using hflow_int r hr.1
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [← hq_lt t ht.2]; exact (heq_q ⟨ht.1, ht.2.le⟩).trans (heq_flow ⟨ht.1, ht.2.le⟩).symm
  · rw [← hq_b]; exact (heq_q ⟨hab.le, le_rfl⟩).trans (heq_flow ⟨hab.le, le_rfl⟩).symm

/-- Canonical solution of the single-impulse Cauchy problem `\eqref{Cauchy_IVP}` with jump of
size `C` at `t₀ > 0`. -/
noncomputable def asymptoticJumpSol (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (p₀ C t₀ : ℝ) (t : ℝ) : ℝ :=
  if t < t₀ then odefFlow f 0 p₀ t
  else odefFlow f t₀
    (controlAntiderivInv g (controlAntideriv g (odefFlow f 0 p₀ t₀) + C / K t₀)) t

theorem asymptoticJumpSol_def (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (p₀ C t₀ t : ℝ) :
    asymptoticJumpSol f g K p₀ C t₀ t =
      if t < t₀ then odefFlow f 0 p₀ t
      else odefFlow f t₀
        (controlAntiderivInv g (controlAntideriv g (odefFlow f 0 p₀ t₀) + C / K t₀)) t := by rfl

/-- `asymptoticJumpSol` solves `\eqref{Cauchy_IVP}` under the standing hypotheses. -/
theorem asymptoticJumpSol_spec {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀ C t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) (hC : 0 ≤ C) (ht₀ : 0 < t₀) :
    IsAsymptoticJumpSol f g K p₀ C t₀ (asymptoticJumpSol f g K p₀ C t₀) := by
  obtain ⟨hp₁_sol, hp₁_0⟩ := isOdefSolFrom_iff.mp
    (odefFlow_spec hf le_rfl (Ico_subset_Icc_self hp₀))
  have hp₁_deriv := (isOdefSol_iff.mp hp₁_sol).2
  have hp₁_Ico := isOdefSol_mem_Ico hf le_rfl hp₁_sol (by rw [hp₁_0]; exact hp₀)
  have hp₁_cont : ContinuousOn (odefFlow f 0 p₀) (Ici (0 : ℝ)) :=
    fun t ht ↦ (hp₁_deriv t ht).continuousWithinAt
  have hpM_mem := hp₁_Ico t₀ ht₀.le
  set y : ℝ := controlAntideriv g (odefFlow f 0 p₀ t₀) + C / K t₀
  have hpPlus_spec := hg.controlAntiderivInv_spec (add_nonneg (hg.controlAntideriv_nonneg hpM_mem)
    (div_nonneg hC (hK.pos_of_nonneg ht₀.le).le))
  obtain ⟨hp₂_sol, hp₂_0⟩ := isOdefSolFrom_iff.mp
    (odefFlow_spec hf ht₀.le (Ico_subset_Icc_self hpPlus_spec.1))
  have hp₂_deriv := (isOdefSol_iff.mp hp₂_sol).2
  have hp₂_Ico := isOdefSol_mem_Ico hf ht₀.le hp₂_sol (by rw [hp₂_0]; exact hpPlus_spec.1)
  have hp₂_cont : ContinuousOn (odefFlow f t₀ (controlAntiderivInv g y)) (Ici t₀) :=
    fun t ht ↦ (hp₂_deriv t ht).continuousWithinAt
  set p : ℝ → ℝ := asymptoticJumpSol f g K p₀ C t₀
  have hp_lt : ∀ t < t₀, p t = odefFlow f 0 p₀ t := fun t ht ↦ by
    rw [show p t = _ from asymptoticJumpSol_def f g K p₀ C t₀ t]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hp_ge : ∀ t ≥ t₀, p t = odefFlow f t₀ (controlAntiderivInv g y) t := fun t ht ↦ by
    rw [show p t = _ from asymptoticJumpSol_def f g K p₀ C t₀ t]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht)
  refine isAsymptoticJumpSol_iff.mpr ⟨ht₀, ?_, by rw [hp_lt 0 ht₀, hp₁_0],
    (hp₁_cont.mono Ico_subset_Ici_self).congr fun t ht ↦ hp_lt t ht.2,
    hp₂_cont.congr fun t ht ↦ hp_ge t ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases lt_or_ge t t₀ with hlt | hge
    · rw [hp_lt t hlt]; exact hp₁_Ico t ht
    · rw [hp_ge t hge]; exact hp₂_Ico t hge
  · intro t ht; rw [hp_lt t ht.2]
    exact ((hp₁_deriv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht.2] with s hs; exact hp_lt s hs)
  · intro t ht; rw [hp_ge t (le_of_lt ht)]
    exact ((hp₂_deriv t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact hp_ge s (le_of_lt hs))
  · rw [hp_lt 0 ht₀]
    exact ((hp₁_deriv 0 le_rfl).mono Ico_subset_Ici_self).congr
      (fun t ht ↦ hp_lt t ht.2) (hp_lt 0 ht₀)
  · rw [hp_ge t₀ le_rfl]
    exact (hp₂_deriv t₀ le_rfl).congr (fun t ht ↦ hp_ge t ht) (hp_ge t₀ le_rfl)
  · refine ⟨odefFlow f 0 p₀ t₀, hpM_mem,
      ((hp₁_cont.continuousAt (Ici_mem_nhds ht₀)).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hp_lt s hs).symm), ?_⟩
    rw [hp_ge t₀ le_rfl, hp₂_0, hpPlus_spec.2]; exact add_sub_cancel_left _ _

/-- Global existence for the single-impulse Cauchy problem `\eqref{Cauchy_IVP}`. -/
theorem exists_isAsymptoticJumpSol {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀ C t₀ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) (hC : 0 ≤ C) (ht₀ : 0 < t₀) :
    ∃ p, IsAsymptoticJumpSol f g K p₀ C t₀ p :=
  ⟨asymptoticJumpSol f g K p₀ C t₀, asymptoticJumpSol_spec hf hg hK hp₀ hC ht₀⟩

/-- Any solution of `\eqref{Cauchy_IVP}` agrees with `asymptoticJumpSol` on `ℝ₊`. -/
theorem isAsymptoticJumpSol_eq_asymptoticJumpSol {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀ C t₀ : ℝ}
    {p : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hp : IsAsymptoticJumpSol f g K p₀ C t₀ p) :
    ∀ t ∈ Ici (0 : ℝ), p t = asymptoticJumpSol f g K p₀ C t₀ t := by
  obtain ⟨ht₀, hmem, hp0, hcont₁, _, hderiv₁, hderiv₂, _, hderiv_t₀, pM, hpM_mem, htend, hjump⟩ :=
    isAsymptoticJumpSol_iff.mp hp
  obtain ⟨heq₁, hpM_eq⟩ := eqOn_odefFlow_of_Ico_tendsto hf le_rfl ht₀
    (fun t ht ↦ Ico_subset_Icc_self (hmem t ht.1)) (Ico_subset_Icc_self hpM_mem)
    hp0 hcont₁ hderiv₁ htend
  have hpt₀_eq : p t₀ =
      controlAntiderivInv g (controlAntideriv g (odefFlow f 0 p₀ t₀) + C / K t₀) := by
    have hG : controlAntideriv g (p t₀) = controlAntideriv g (odefFlow f 0 p₀ t₀) + C / K t₀ := by
      rw [← hpM_eq]; linarith
    rw [← hG, hg.controlAntiderivInv_controlAntideriv (hmem t₀ ht₀.le)]
  have heq₂ := isOdefSolFrom_eq_odefFlow hf ht₀.le <|
    isOdefSolFrom_iff.mpr ⟨isOdefSol_iff.mpr ⟨fun t ht ↦
      Ico_subset_Icc_self (hmem t (ht₀.le.trans ht)), fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | hgt
        · exact hderiv_t₀
        · exact (hderiv₂ t hgt).hasDerivWithinAt⟩, rfl⟩
  intro t ht; rw [asymptoticJumpSol_def]
  split_ifs with hlt
  · exact heq₁ ⟨ht, hlt⟩
  · rw [← hpt₀_eq]; exact heq₂ t (not_lt.mp hlt)

/-- Uniqueness for the single-impulse Cauchy problem `\eqref{Cauchy_IVP}` on `ℝ₊`. -/
theorem isAsymptoticJumpSol_unique {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀ C t₀ : ℝ}
    {p₁ p₂ : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (h₁ : IsAsymptoticJumpSol f g K p₀ C t₀ p₁)
    (h₂ : IsAsymptoticJumpSol f g K p₀ C t₀ p₂) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t := fun t ht ↦
  (isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg h₁ t ht).trans
    (isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg h₂ t ht).symm

private lemma odefFlow_mem_Ico_priv {f : ℝ → ℝ → ℝ} {T t₀ p₀ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀) (hp₀ : p₀ ∈ Ico (0 : ℝ) 1) :
    ∀ t ∈ Ici t₀, odefFlow f t₀ p₀ t ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨hs, h0⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀ (Ico_subset_Icc_self hp₀))
  exact isOdefSol_mem_Ico hf ht₀ hs (by rw [h0]; exact hp₀)

private lemma odefFlow_le_priv {f : ℝ → ℝ → ℝ} {T t₀ p₁ p₂ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hle : p₁ ≤ p₂) :
    ∀ t ∈ Ici t₀, odefFlow f t₀ p₁ t ≤ odefFlow f t₀ p₂ t := by
  obtain ⟨hs₁, h0₁⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀ hp₁)
  obtain ⟨hs₂, h0₂⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀ hp₂)
  exact isOdefSol_le_of_le hf ht₀ hs₁ hs₂ (by rwa [h0₁, h0₂])

private lemma odefFlow_lt_priv {f : ℝ → ℝ → ℝ} {T t₀ p₁ p₂ : ℝ}
    (hf : HasBistableODEHyps f T) (ht₀ : 0 ≤ t₀)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) (hlt : p₁ < p₂) :
    ∀ t ∈ Ici t₀, odefFlow f t₀ p₁ t < odefFlow f t₀ p₂ t := by
  obtain ⟨hs₁, h0₁⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀ hp₁)
  obtain ⟨hs₂, h0₂⟩ := isOdefSolFrom_iff.mp (odefFlow_spec hf ht₀ hp₂)
  exact isOdefSol_lt_of_lt hf ht₀ hs₁ hs₂ (by rwa [h0₁, h0₂])

/-- Nonstrict comparison principle for `\eqref{Cauchy_IVP}` with `p₀₁ ≤ p₀₂` and `C₁ ≤ C₂`. -/
theorem isAsymptoticJumpSol_le_of_le {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀₁ p₀₂ C₁ C₂ t₀ : ℝ}
    {p₁ p₂ : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hp₀ : p₀₁ ≤ p₀₂)
    (h₁ : IsAsymptoticJumpSol f g K p₀₁ C₁ t₀ p₁)
    (h₂ : IsAsymptoticJumpSol f g K p₀₂ C₂ t₀ p₂) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t ≤ p₂ t := by
  obtain ⟨ht₀, h1_mem, h1_0, _⟩ := isAsymptoticJumpSol_iff.mp h₁
  obtain ⟨_, h2_mem, h2_0, _⟩ := isAsymptoticJumpSol_iff.mp h₂
  have hp₀₁ : p₀₁ ∈ Ico (0 : ℝ) 1 := by rw [← h1_0]; exact h1_mem 0 le_rfl
  have hp₀₂ : p₀₂ ∈ Ico (0 : ℝ) 1 := by rw [← h2_0]; exact h2_mem 0 le_rfl
  have hpre := odefFlow_le_priv hf le_rfl (Ico_subset_Icc_self hp₀₁) (Ico_subset_Icc_self hp₀₂) hp₀
  have hm1 := odefFlow_mem_Ico_priv hf le_rfl hp₀₁ t₀ ht₀.le
  have hm2 := odefFlow_mem_Ico_priv hf le_rfl hp₀₂ t₀ ht₀.le
  have hy1_nn : 0 ≤ controlAntideriv g (odefFlow f 0 p₀₁ t₀) + C₁ / K t₀ :=
    add_nonneg (hg.controlAntideriv_nonneg hm1) (div_nonneg hC₁ (hK.pos_of_nonneg ht₀.le).le)
  have hy_le : controlAntideriv g (odefFlow f 0 p₀₁ t₀) + C₁ / K t₀ ≤
      controlAntideriv g (odefFlow f 0 p₀₂ t₀) + C₂ / K t₀ :=
    add_le_add (hg.strictMonoOn_controlAntideriv.monotoneOn hm1 hm2 (hpre t₀ ht₀.le))
      (div_le_div_of_nonneg_right hC (hK.pos_of_nonneg ht₀.le).le)
  have hpP_le := (strictMonoOn_controlAntiderivInv hg).monotoneOn hy1_nn (hy1_nn.trans hy_le) hy_le
  intro t ht
  rw [isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg h₁ t ht,
    isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg h₂ t ht,
    asymptoticJumpSol_def, asymptoticJumpSol_def]
  split_ifs with hlt
  · exact hpre t ht
  · exact odefFlow_le_priv hf ht₀.le (Ico_subset_Icc_self (hg.controlAntiderivInv_mem hy1_nn))
      (Ico_subset_Icc_self (hg.controlAntiderivInv_mem (hy1_nn.trans hy_le))) hpP_le t
      (not_lt.mp hlt)

/-- Strict comparison principle for `\eqref{Cauchy_IVP}` with `p₀₁ < p₀₂` and `C₁ ≤ C₂`. -/
theorem isAsymptoticJumpSol_lt_of_lt {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T p₀₁ p₀₂ C₁ C₂ t₀ : ℝ}
    {p₁ p₂ : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (hp₀ : p₀₁ < p₀₂)
    (h₁ : IsAsymptoticJumpSol f g K p₀₁ C₁ t₀ p₁)
    (h₂ : IsAsymptoticJumpSol f g K p₀₂ C₂ t₀ p₂) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t < p₂ t := by
  obtain ⟨ht₀, h1_mem, h1_0, _⟩ := isAsymptoticJumpSol_iff.mp h₁
  obtain ⟨_, h2_mem, h2_0, _⟩ := isAsymptoticJumpSol_iff.mp h₂
  have hp₀₁ : p₀₁ ∈ Ico (0 : ℝ) 1 := by rw [← h1_0]; exact h1_mem 0 le_rfl
  have hp₀₂ : p₀₂ ∈ Ico (0 : ℝ) 1 := by rw [← h2_0]; exact h2_mem 0 le_rfl
  have hpre := odefFlow_lt_priv hf le_rfl (Ico_subset_Icc_self hp₀₁) (Ico_subset_Icc_self hp₀₂) hp₀
  have hm1 := odefFlow_mem_Ico_priv hf le_rfl hp₀₁ t₀ ht₀.le
  have hm2 := odefFlow_mem_Ico_priv hf le_rfl hp₀₂ t₀ ht₀.le
  have hy1_nn : 0 ≤ controlAntideriv g (odefFlow f 0 p₀₁ t₀) + C₁ / K t₀ :=
    add_nonneg (hg.controlAntideriv_nonneg hm1) (div_nonneg hC₁ (hK.pos_of_nonneg ht₀.le).le)
  have hy_lt : controlAntideriv g (odefFlow f 0 p₀₁ t₀) + C₁ / K t₀ <
      controlAntideriv g (odefFlow f 0 p₀₂ t₀) + C₂ / K t₀ :=
    add_lt_add_of_lt_of_le (hg.strictMonoOn_controlAntideriv hm1 hm2 (hpre t₀ ht₀.le))
      (div_le_div_of_nonneg_right hC (hK.pos_of_nonneg ht₀.le).le)
  have hpP_lt := strictMonoOn_controlAntiderivInv hg hy1_nn (hy1_nn.trans hy_lt.le) hy_lt
  intro t ht
  rw [isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg h₁ t ht,
    isAsymptoticJumpSol_eq_asymptoticJumpSol hf hg h₂ t ht,
    asymptoticJumpSol_def, asymptoticJumpSol_def]
  split_ifs with hlt
  · exact hpre t ht
  · exact odefFlow_lt_priv hf ht₀.le (Ico_subset_Icc_self (hg.controlAntiderivInv_mem hy1_nn))
      (Ico_subset_Icc_self (hg.controlAntiderivInv_mem (hy1_nn.trans hy_lt.le))) hpP_lt t
      (not_lt.mp hlt)

/-- Canonical solution of the two-impulse Cauchy problem `\eqref{Cauchy_IVP_2lachers}` with
`p(0) = 0` and jumps of sizes `C₀, C₁` at `0 < t₀ < t₁`. -/
noncomputable def twoJumpSol (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (C₀ C₁ t₀ t₁ : ℝ) (t : ℝ) : ℝ :=
  if t < t₀ then 0
  else if t < t₁ then odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t
  else odefFlow f t₁
    (controlAntiderivInv g
      (controlAntideriv g (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t₁) + C₁ / K t₁)) t

theorem twoJumpSol_def (f : ℝ → ℝ → ℝ) (g K : ℝ → ℝ) (C₀ C₁ t₀ t₁ t : ℝ) :
    twoJumpSol f g K C₀ C₁ t₀ t₁ t =
      if t < t₀ then 0
      else if t < t₁ then odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t
      else odefFlow f t₁
        (controlAntiderivInv g
          (controlAntideriv g
            (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t₁) + C₁ / K t₁)) t := by rfl

/-- `twoJumpSol` solves `\eqref{Cauchy_IVP_2lachers}` under the standing hypotheses. -/
theorem twoJumpSol_spec {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C₀ C₁ t₀ t₁ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁) :
    IsTwoJumpSol f g K C₀ C₁ t₀ t₁ (twoJumpSol f g K C₀ C₁ t₀ t₁) := by
  have hzero_f := hasZeroBoundary_iff.mp (hasBistableODEHyps_iff.mp hf).2.2.1
  have ht₁ : 0 < t₁ := ht₀.trans ht₀₁
  have hpP₀_spec := hg.controlAntiderivInv_spec (div_nonneg hC₀ (hK.pos_of_nonneg ht₀.le).le)
  obtain ⟨hq₁_sol, hq₁_0⟩ := isOdefSolFrom_iff.mp
    (odefFlow_spec hf ht₀.le (Ico_subset_Icc_self hpP₀_spec.1))
  have hq₁_deriv := (isOdefSol_iff.mp hq₁_sol).2
  have hq₁_Ico := isOdefSol_mem_Ico hf ht₀.le hq₁_sol (by rw [hq₁_0]; exact hpP₀_spec.1)
  have hq₁_cont : ContinuousOn (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀))) (Ici t₀) :=
    fun t ht ↦ (hq₁_deriv t ht).continuousWithinAt
  have hpM₁_mem := hq₁_Ico t₁ ht₀₁.le
  set y₁ : ℝ := controlAntideriv g (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t₁) +
    C₁ / K t₁
  have hpP₁_spec := hg.controlAntiderivInv_spec (add_nonneg (hg.controlAntideriv_nonneg hpM₁_mem)
    (div_nonneg hC₁ (hK.pos_of_nonneg ht₁.le).le))
  obtain ⟨hq₂_sol, hq₂_0⟩ := isOdefSolFrom_iff.mp
    (odefFlow_spec hf ht₁.le (Ico_subset_Icc_self hpP₁_spec.1))
  have hq₂_deriv := (isOdefSol_iff.mp hq₂_sol).2
  have hq₂_Ico := isOdefSol_mem_Ico hf ht₁.le hq₂_sol (by rw [hq₂_0]; exact hpP₁_spec.1)
  have hq₂_cont : ContinuousOn (odefFlow f t₁ (controlAntiderivInv g y₁)) (Ici t₁) :=
    fun t ht ↦ (hq₂_deriv t ht).continuousWithinAt
  set p : ℝ → ℝ := twoJumpSol f g K C₀ C₁ t₀ t₁
  have hp_0 : ∀ t < t₀, p t = 0 := fun t ht ↦ by
    rw [show p t = _ from twoJumpSol_def f g K C₀ C₁ t₀ t₁ t]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have hp_1 : ∀ t, t₀ ≤ t → t < t₁ →
      p t = odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t := fun t h1 h2 ↦ by
    rw [show p t = _ from twoJumpSol_def f g K C₀ C₁ t₀ t₁ t,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge h1)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd h2 h
  have hp_2 : ∀ t ≥ t₁, p t = odefFlow f t₁ (controlAntiderivInv g y₁) t := fun t h1 ↦ by
    rw [show p t = _ from twoJumpSol_def f g K C₀ C₁ t₀ t₁ t,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge (ht₀₁.le.trans h1))]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge h1)
  refine isTwoJumpSol_iff.mpr ⟨ht₀, ht₀₁, ?_, hp_0 0 ht₀,
    continuousOn_const.congr fun t ht ↦ hp_0 t ht.2,
    (hq₁_cont.mono Ico_subset_Ici_self).congr fun t ht ↦ hp_1 t ht.1 ht.2,
    hq₂_cont.congr fun t ht ↦ hp_2 t ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    rcases lt_or_ge t t₀ with hlt0 | hge0
    · rw [hp_0 t hlt0]; exact ⟨le_rfl, zero_lt_one⟩
    · rcases lt_or_ge t t₁ with hlt1 | hge1
      · rw [hp_1 t hge0 hlt1]; exact hq₁_Ico t hge0
      · rw [hp_2 t hge1]; exact hq₂_Ico t hge1
  · intro t ht; rw [hp_0 t ht.2, (hzero_f t ht.1.le).1]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht.2] with s hs; exact hp_0 s hs)
  · intro t ht; rw [hp_1 t ht.1.le ht.2]
    exact ((hq₁_deriv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hp_1 s hs.1.le hs.2)
  · intro t ht; rw [hp_2 t ht.le]
    exact ((hq₂_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact hp_2 s hs.le)
  · rw [hp_0 0 ht₀, (hzero_f 0 le_rfl).1]
    exact (hasDerivWithinAt_const (0 : ℝ) (Ico 0 t₀) (0 : ℝ)).congr
      (fun t ht ↦ hp_0 t ht.2) (hp_0 0 ht₀)
  · rw [hp_1 t₀ le_rfl ht₀₁]
    exact ((hq₁_deriv t₀ le_rfl).mono Ico_subset_Ici_self).congr
      (fun t ht ↦ hp_1 t ht.1 ht.2) (hp_1 t₀ le_rfl ht₀₁)
  · rw [hp_2 t₁ le_rfl]
    exact (hq₂_deriv t₁ le_rfl).congr (fun t ht ↦ hp_2 t ht) (hp_2 t₁ le_rfl)
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, tendsto_const_nhds.congr'
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hp_0 s hs).symm), ?_⟩
    rw [hp_1 t₀ le_rfl ht₀₁, hq₁_0, hpP₀_spec.2, controlAntideriv_zero, sub_zero]
  · refine ⟨odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t₁, hpM₁_mem,
      ((hq₁_cont.continuousAt (Ici_mem_nhds ht₀₁)).tendsto.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [Ioo_mem_nhdsLT ht₀₁] with s hs; exact (hp_1 s hs.1.le hs.2).symm), ?_⟩
    rw [hp_2 t₁ le_rfl, hq₂_0, hpP₁_spec.2]; exact add_sub_cancel_left _ _

/-- Global existence for the two-impulse Cauchy problem `\eqref{Cauchy_IVP_2lachers}`. -/
theorem exists_isTwoJumpSol {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C₀ C₁ t₀ t₁ : ℝ}
    (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁) :
    ∃ p, IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p :=
  ⟨twoJumpSol f g K C₀ C₁ t₀ t₁, twoJumpSol_spec hf hg hK hC₀ hC₁ ht₀ ht₀₁⟩

/-- Any solution of `\eqref{Cauchy_IVP_2lachers}` agrees with `twoJumpSol` on `ℝ₊`. -/
theorem isTwoJumpSol_eq_twoJumpSol {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C₀ C₁ t₀ t₁ : ℝ}
    {p : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hp : IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p) :
    ∀ t ∈ Ici (0 : ℝ), p t = twoJumpSol f g K C₀ C₁ t₀ t₁ t := by
  obtain ⟨ht₀, ht₀₁, hmem, hp0, hcont₀, hcont₁, _, hderiv₀, hderiv₁, hderiv₂,
    _, _, hderiv_t₁, ⟨pM₀, hpM₀_mem, htend₀, hjump₀⟩, ⟨pM₁, hpM₁_mem, htend₁, hjump₁⟩⟩ :=
    isTwoJumpSol_iff.mp hp
  obtain ⟨heq₀, hpM₀_eq⟩ := eqOn_odefFlow_of_Ico_tendsto hf le_rfl ht₀
    (fun t ht ↦ Ico_subset_Icc_self (hmem t ht.1)) (Ico_subset_Icc_self hpM₀_mem)
    hp0 hcont₀ hderiv₀ htend₀
  have hpt₀_eq : p t₀ = controlAntiderivInv g (C₀ / K t₀) := by
    rw [hpM₀_eq.trans (odefFlow_zero hf le_rfl t₀ ht₀.le), controlAntideriv_zero, sub_zero]
      at hjump₀
    rw [← hjump₀, hg.controlAntiderivInv_controlAntideriv (hmem t₀ ht₀.le)]
  obtain ⟨heq₁, hpM₁_eq⟩ := eqOn_odefFlow_of_Ico_tendsto hf ht₀.le ht₀₁
    (fun t ht ↦ Ico_subset_Icc_self (hmem t (ht₀.le.trans ht.1))) (Ico_subset_Icc_self hpM₁_mem)
    hpt₀_eq hcont₁ hderiv₁ htend₁
  have hpt₁_eq : p t₁ = controlAntiderivInv g
      (controlAntideriv g (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t₁) + C₁ / K t₁) := by
    have hG : controlAntideriv g (p t₁) =
        controlAntideriv g (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t₁) + C₁ / K t₁ := by
      rw [← hpM₁_eq]; linarith
    rw [← hG, hg.controlAntiderivInv_controlAntideriv (hmem t₁ (ht₀.trans ht₀₁).le)]
  have heq₂ := isOdefSolFrom_eq_odefFlow hf (ht₀.trans ht₀₁).le <|
    isOdefSolFrom_iff.mpr ⟨isOdefSol_iff.mpr ⟨fun t ht ↦
      Ico_subset_Icc_self (hmem t ((ht₀.trans ht₀₁).le.trans ht)), fun t ht ↦ by
        rcases eq_or_lt_of_le ht with rfl | hgt
        · exact hderiv_t₁
        · exact (hderiv₂ t hgt).hasDerivWithinAt⟩, rfl⟩
  intro t ht; rw [twoJumpSol_def]
  split_ifs with hlt0 hlt1
  · rw [heq₀ ⟨ht, hlt0⟩, odefFlow_zero hf le_rfl t ht]
  · exact heq₁ ⟨not_lt.mp hlt0, hlt1⟩
  · rw [← hpt₁_eq]; exact heq₂ t (not_lt.mp hlt1)

/-- Uniqueness for the two-impulse Cauchy problem `\eqref{Cauchy_IVP_2lachers}` on `ℝ₊`. -/
theorem isTwoJumpSol_unique {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C₀ C₁ t₀ t₁ : ℝ}
    {p₁ p₂ : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (h₁ : IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p₁)
    (h₂ : IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p₂) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t := fun t ht ↦
  (isTwoJumpSol_eq_twoJumpSol hf hg h₁ t ht).trans
    (isTwoJumpSol_eq_twoJumpSol hf hg h₂ t ht).symm

/-- Comparison principle for `\eqref{Cauchy_IVP_2lachers}` with `C₀ ≤ C₀'` and `C₁ ≤ C₁'`. -/
theorem isTwoJumpSol_le_of_le {f : ℝ → ℝ → ℝ} {g K : ℝ → ℝ} {T C₀ C₀' C₁ C₁' t₀ t₁ : ℝ}
    {p₁ p₂ : ℝ → ℝ} (hf : HasBistableODEHyps f T) (hg : HasControlWeightHyp g)
    (hK : HasCarryingCapacityHyp K T)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₀_le : C₀ ≤ C₀') (hC₁_le : C₁ ≤ C₁')
    (h₁ : IsTwoJumpSol f g K C₀ C₁ t₀ t₁ p₁)
    (h₂ : IsTwoJumpSol f g K C₀' C₁' t₀ t₁ p₂) :
    ∀ t ∈ Ici (0 : ℝ), p₁ t ≤ p₂ t := by
  obtain ⟨ht₀, ht₀₁, _⟩ := isTwoJumpSol_iff.mp h₁
  have ht₁ : 0 < t₁ := ht₀.trans ht₀₁
  have hy₀_nn : 0 ≤ C₀ / K t₀ := div_nonneg hC₀ (hK.pos_of_nonneg ht₀.le).le
  have hy₀_le : C₀ / K t₀ ≤ C₀' / K t₀ :=
    div_le_div_of_nonneg_right hC₀_le (hK.pos_of_nonneg ht₀.le).le
  have hpP₀_le := (strictMonoOn_controlAntiderivInv hg).monotoneOn hy₀_nn (hy₀_nn.trans hy₀_le)
    hy₀_le
  have hmid := odefFlow_le_priv hf ht₀.le (Ico_subset_Icc_self (hg.controlAntiderivInv_mem hy₀_nn))
    (Ico_subset_Icc_self (hg.controlAntiderivInv_mem (hy₀_nn.trans hy₀_le))) hpP₀_le
  have hm1 := odefFlow_mem_Ico_priv hf ht₀.le (hg.controlAntiderivInv_mem hy₀_nn) t₁ ht₀₁.le
  have hm2 := odefFlow_mem_Ico_priv hf ht₀.le (hg.controlAntiderivInv_mem (hy₀_nn.trans hy₀_le))
    t₁ ht₀₁.le
  have hy₁_nn : 0 ≤ controlAntideriv g
      (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t₁) + C₁ / K t₁ :=
    add_nonneg (hg.controlAntideriv_nonneg hm1) (div_nonneg hC₁ (hK.pos_of_nonneg ht₁.le).le)
  have hy₁_le :
      controlAntideriv g (odefFlow f t₀ (controlAntiderivInv g (C₀ / K t₀)) t₁) + C₁ / K t₁ ≤
      controlAntideriv g (odefFlow f t₀ (controlAntiderivInv g (C₀' / K t₀)) t₁) + C₁' / K t₁ :=
    add_le_add (hg.strictMonoOn_controlAntideriv.monotoneOn hm1 hm2 (hmid t₁ ht₀₁.le))
      (div_le_div_of_nonneg_right hC₁_le (hK.pos_of_nonneg ht₁.le).le)
  have hpP₁_le := (strictMonoOn_controlAntiderivInv hg).monotoneOn hy₁_nn (hy₁_nn.trans hy₁_le)
    hy₁_le
  intro t ht
  rw [isTwoJumpSol_eq_twoJumpSol hf hg h₁ t ht, isTwoJumpSol_eq_twoJumpSol hf hg h₂ t ht,
    twoJumpSol_def, twoJumpSol_def]
  split_ifs with hlt0 hlt1
  · exact le_rfl
  · exact hmid t (not_lt.mp hlt0)
  · exact odefFlow_le_priv hf ht₁.le (Ico_subset_Icc_self (hg.controlAntiderivInv_mem hy₁_nn))
      (Ico_subset_Icc_self (hg.controlAntiderivInv_mem (hy₁_nn.trans hy₁_le))) hpP₁_le t
      (not_lt.mp hlt1)

end Papers.arxiv_2601_08630
