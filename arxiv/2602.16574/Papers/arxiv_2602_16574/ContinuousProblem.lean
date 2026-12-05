module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier de Frutos, Julia Novo, "Optimal
   bounds for numerical approximations of finite horizon problems based on dynamic programming
   approach", arXiv:2602.16574, https://arxiv.org/abs/2602.16574. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16574.Defs
public import PaperLib.Analysis.ODE.Caratheodory

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Convex.Integral

/-!
# Continuous Finite-Horizon Optimal Control Problem

Well-posedness, Lipschitz regularity, forward viability on `closure Ω`, and cost/value-function
properties for the continuous Carathéodory ODE and finite-horizon optimal control formulation
`\eqref{sys}`–`\eqref{value}` from de Frutos and Novo (*Optimal bounds for numerical
approximations of finite horizon problems based on dynamic programming approach*,
`arXiv:2602.16574v1`), proved under standard Lean axioms.

## Main declarations

1. **Carathéodory well-posedness and uniqueness**: `isCaratheodoryLipschitzOn_dyn`,
   `existsUnique_isStateTrajectory`, `continuousTrajectory_isStateTrajectory`,
   `continuousTrajectory_continuousOn`, `continuousTrajectory_eq_add_intervalIntegral`,
   `continuousTrajectory_initial`, `continuousTrajectory_eq_of_isStateTrajectory`.
2. **Time Lipschitz bound and forward viability**: `continuousTrajectory_norm_sub_le`,
   `continuousTrajectory_mem_closure`.
3. **Cost integrability, uniform bounds, and value-function API**:
   `integrableOn_continuousCost_integrand`, `continuousCost_eq_of_isStateTrajectory`,
   `abs_continuousCost_le`, `bddBelow_continuousCost_image`, `nonempty_continuousCost_image`,
   `continuousValue_le_continuousCost`, `exists_eps_optimal_continuousCtrl`.

## Source correspondence

* `finite_horizon_rev.tex`:
  * Section 2 (`\eqref{sys}`, `\eqref{cost}`, `\eqref{value}`, `\eqref{conti_f}`–`\eqref{lip_g}`)
  * Section 3 (`\eqref{invariance}` forward viability)
  * Section 4 (`\eqref{obvi}`, `\eqref{tan}` trajectory regularity and value infimum).

## Formalization Notes

None for the continuous formulation in this module; see `README.md#formalization-notes` for
errata in the discrete formulation.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16574

open MeasureTheory Metric Set
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Carathéodory ODE Well-Posedness and Uniqueness -/

section CaratheodoryWellPosedness

variable {d m : ℕ}

/-- Under the standing boundedness, compactness, and state-Lipschitz assumptions, the controlled
vector field `s, y ↦ f y (u s) s` satisfies `ODE.IsCaratheodoryLipschitzOn` on `[s₀, T]` with
constant Lipschitz weight `Lf`. -/
theorem isCaratheodoryLipschitzOn_dyn [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {U : Set Euc[m]} {t₀ T Mf Lf s₀ : ℝ} {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T)
    (hu : IsAdmissibleCtrl U s₀ T u) :
    ODE.IsCaratheodoryLipschitzOn (fun s y ↦ f y (u s) s) s₀ T (fun _ ↦ Lf) := by
  classical
  have hLf0 : 0 ≤ Lf := hf_lip.nonneg hU_ne (hs₀.trans hs₀T)
  let S : Set (Euc[d] × Euc[m] × ℝ) := Set.univ ×ˢ U ×ˢ Set.Icc t₀ T
  have hS_closed : IsClosed S := isClosed_univ.prod (hU_comp.isClosed.prod isClosed_Icc)
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  let Φ : Euc[d] × Euc[m] × ℝ → Euc[d] := fun p ↦ f p.1 p.2.1 p.2.2
  have hΦ_meas : Measurable (S.piecewise Φ (fun _ ↦ 0)) :=
    ContinuousOn.measurable_piecewise hf_bdd.continuousOn continuousOn_const hS_meas
  have h_aesm : ∀ y : Euc[d],
      AEStronglyMeasurable (fun s ↦ f y (u s) s) (volume.restrict (Set.Icc s₀ T)) := by
    intro y
    have hcomp_meas : Measurable (fun s ↦ S.piecewise Φ (fun _ ↦ 0) (y, u s, s)) :=
      hΦ_meas.comp (measurable_const.prodMk (hu.measurable.prodMk measurable_id))
    refine hcomp_meas.aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsS : (y, u s, s) ∈ S :=
      ⟨Set.mem_univ y, hu.mem hs, Set.Icc_subset_Icc_left hs₀ hs⟩
    exact Set.piecewise_eq_of_mem S Φ (fun _ ↦ 0) hsS
  have h0_int : IntegrableOn (fun s ↦ f 0 (u s) s) (Set.Icc s₀ T) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ Real.sqrt d * Mf) (Set.Icc s₀ T) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine hconst.mono' (h_aesm 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hbd := hf_bdd.norm_le 0 (hu.mem hs) (Set.Icc_subset_Icc_left hs₀ hs)
    simpa only [Real.norm_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (hf_bdd.Mf_nonneg hU_ne (hs₀.trans hs₀T)))] using hbd
  refine (ODE.isCaratheodoryLipschitzOn_iff _ _ _ _).mpr ⟨hs₀T,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    Filter.Eventually.of_forall (fun _ ↦ hLf0), h_aesm, h0_int, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun s hs x y ↦ ?_
  exact (isDynStateLip_iff.mp hf_lip) x y (u s) (hu.mem hs) s (Set.Icc_subset_Icc_left hs₀ hs)

/-- Existence and uniqueness on `[s₀, T]` of a Carathéodory state trajectory for `\eqref{sys}`. -/
theorem existsUnique_isStateTrajectory [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {U : Set Euc[m]} {t₀ T Mf Lf s₀ : ℝ} {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T) (x : Euc[d])
    (hu : IsAdmissibleCtrl U s₀ T u) :
    (∃ y, IsStateTrajectory f s₀ T x u y) ∧
      ∀ y₁ y₂, IsStateTrajectory f s₀ T x u y₁ → IsStateTrajectory f s₀ T x u y₂ →
        Set.EqOn y₁ y₂ (Set.Icc s₀ T) := by
  have hf_car := isCaratheodoryLipschitzOn_dyn hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T hu
  refine ⟨⟨hf_car.forwardSol x, (isStateTrajectory_iff.mpr
    ⟨hf_car.continuousOn_forwardSol x, hf_car.forwardSol_eq_add_intervalIntegral x⟩)⟩, ?_⟩
  intro y₁ y₂ hy₁ hy₂
  have h1 := hf_car.eqOn_forwardSol_of_eq_add_intervalIntegral hy₁.continuousOn
    (fun s hs ↦ hy₁.eq_add_intervalIntegral hs)
  have h2 := hf_car.eqOn_forwardSol_of_eq_add_intervalIntegral hy₂.continuousOn
    (fun s hs ↦ hy₂.eq_add_intervalIntegral hs)
  exact h1.trans h2.symm

/-- The `Classical.epsilon`-selected `continuousTrajectory` satisfies `IsStateTrajectory`. -/
theorem continuousTrajectory_isStateTrajectory [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {U : Set Euc[m]} {t₀ T Mf Lf s₀ : ℝ} {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T) (x : Euc[d])
    (hu : IsAdmissibleCtrl U s₀ T u) :
    IsStateTrajectory f s₀ T x u (continuousTrajectory f s₀ T x u) := by
  rw [continuousTrajectory_def]
  exact Classical.epsilon_spec
    (existsUnique_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T x hu).1

/-- `continuousTrajectory` is continuous on `[s₀, T]`. -/
theorem continuousTrajectory_continuousOn [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {U : Set Euc[m]} {t₀ T Mf Lf s₀ : ℝ} {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T) (x : Euc[d])
    (hu : IsAdmissibleCtrl U s₀ T u) :
    ContinuousOn (continuousTrajectory f s₀ T x u) (Set.Icc s₀ T) :=
  (continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T x hu).continuousOn

/-- Integral equation satisfied by `continuousTrajectory` on `[s₀, T]`. -/
theorem continuousTrajectory_eq_add_intervalIntegral [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]} {t₀ T Mf Lf s₀ : ℝ} {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T) (x : Euc[d])
    (hu : IsAdmissibleCtrl U s₀ T u) {s : ℝ} (hs : s ∈ Set.Icc s₀ T) :
    continuousTrajectory f s₀ T x u s =
      x + ∫ τ in s₀..s, f (continuousTrajectory f s₀ T x u τ) (u τ) τ :=
  (continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T x
    hu).eq_add_intervalIntegral hs

/-- Initial condition `y(s₀) = x` for `continuousTrajectory`. -/
theorem continuousTrajectory_initial [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {U : Set Euc[m]} {t₀ T Mf Lf s₀ : ℝ} {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T) (x : Euc[d])
    (hu : IsAdmissibleCtrl U s₀ T u) :
    continuousTrajectory f s₀ T x u s₀ = x :=
  (continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T x
    hu).initial hs₀T

/-- Any `IsStateTrajectory` agrees with `continuousTrajectory` everywhere on `[s₀, T]`. -/
theorem continuousTrajectory_eq_of_isStateTrajectory [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {U : Set Euc[m]} {t₀ T Mf Lf s₀ : ℝ}
    {x : Euc[d]} {u : ℝ → Euc[m]} {y : ℝ → Euc[d]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T)
    (hu : IsAdmissibleCtrl U s₀ T u) (hy : IsStateTrajectory f s₀ T x u y) :
    Set.EqOn (continuousTrajectory f s₀ T x u) y (Set.Icc s₀ T) :=
  (existsUnique_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T x hu).2 _ _
    (continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T x hu) hy

end CaratheodoryWellPosedness

/-! ### 2. Trajectory Lipschitz Bound and Forward Viability -/

section RegularityAndViability

variable {d m : ℕ}

/-- Time Lipschitz bound `‖y(s₁) - y(s₂)‖₂ ≤ √d * Mf * |s₁ - s₂|` on `[s₀, T]` (`\eqref{obvi}`).
-/
theorem continuousTrajectory_norm_sub_le [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {U : Set Euc[m]} {t₀ T Mf Lf s₀ : ℝ} {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T) (x : Euc[d])
    (hu : IsAdmissibleCtrl U s₀ T u) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc s₀ T)
    (hs₂ : s₂ ∈ Set.Icc s₀ T) :
    ‖continuousTrajectory f s₀ T x u s₁ - continuousTrajectory f s₀ T x u s₂‖ ≤
      Real.sqrt d * Mf * |s₁ - s₂| := by
  let y := continuousTrajectory f s₀ T x u
  have hf_car := isCaratheodoryLipschitzOn_dyn hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T hu
  have hy := continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T x hu
  have hint : IntegrableOn (fun τ ↦ f (y τ) (u τ) τ) (Set.Icc s₀ T) :=
    hf_car.integrableOn_comp hy.continuousOn
  have hi1 : IntervalIntegrable (fun τ ↦ f (y τ) (u τ) τ) volume s₀ s₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₁.1).mpr
      (hint.mono_set (Set.Icc_subset_Icc_right hs₁.2))
  have hi2 : IntervalIntegrable (fun τ ↦ f (y τ) (u τ) τ) volume s₀ s₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs₂.1).mpr
      (hint.mono_set (Set.Icc_subset_Icc_right hs₂.2))
  have hdiff : y s₁ - y s₂ = ∫ τ in s₂..s₁, f (y τ) (u τ) τ := by
    dsimp only [y]
    rw [hy.eq_add_intervalIntegral hs₁, hy.eq_add_intervalIntegral hs₂,
      add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hi1 hi2]
  rw [hdiff]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
  have hτ_Icc : τ ∈ Set.Icc s₀ T :=
    (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hs₂ hs₁)) hτ
  exact hf_bdd.norm_le (y τ) (hu.mem hτ_Icc) (Set.Icc_subset_Icc_left hs₀ hτ_Icc)

/-- Forward viability on `closure Ω`: under `Convex ℝ (closure Ω)` and `IsInwardDyn f Ω U t₀ T h`
with `h > 0`, every admissible trajectory starting in `closure Ω` stays in `closure Ω` on
`[s₀, T]`. -/
theorem continuousTrajectory_mem_closure [NeZero d] {f : Euc[d] → Euc[m] → ℝ → Euc[d]}
    {Ω : Set Euc[d]} {U : Set Euc[m]} {t₀ T h Mf Lf s₀ : ℝ} {x : Euc[d]} {u : ℝ → Euc[m]}
    (hconv : Convex ℝ (closure Ω)) (hinw : IsInwardDyn f Ω U t₀ T h) (hh : 0 < h)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T)
    (hx : x ∈ closure Ω) (hu : IsAdmissibleCtrl U s₀ T u) :
    ∀ s ∈ Set.Icc s₀ T, continuousTrajectory f s₀ T x u s ∈ closure Ω := by
  let y := continuousTrajectory f s₀ T x u
  intro s hs
  rcases hs₀T.eq_or_lt with rfl | hs₀_lt
  · have hss : s = s₀ := le_antisymm hs.2 hs.1
    rw [hss, continuousTrajectory_initial hU_comp hU_ne hf_bdd hf_lip hs₀ le_rfl x hu]
    exact hx
  have hf_car := isCaratheodoryLipschitzOn_dyn hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀_lt.le hu
  have hy := continuousTrajectory_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀_lt.le x hu
  have hy_int : IntegrableOn (fun τ ↦ f (y τ) (u τ) τ) (Set.Icc s₀ T) :=
    hf_car.integrableOn_comp hy.continuousOn
  have hLf0 : 0 ≤ Lf := hf_lip.nonneg hU_ne (hs₀.trans hs₀_lt.le)
  have hMf0 : 0 ≤ Mf := hf_bdd.Mf_nonneg hU_ne (hs₀.trans hs₀_lt.le)
  let C : ℝ := Real.sqrt d * Mf +
    Real.exp (Lf * (T - s₀)) * ((T - s₀) * Lf * Real.sqrt d * Mf)
  rw [← closure_closure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (max ((T - s₀) / h) (C * (T - s₀) / ε)))
  have hK_gt1 : (1 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hK_pos : 0 < K := by exact_mod_cast (zero_lt_one.trans hK_gt1)
  have hK_rpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let δ : ℝ := (T - s₀) / K
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hs₀_lt) hK_rpos
  have hδ_le_h : δ ≤ h := by
    have h1 : (T - s₀) / h < K :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hK
    exact (div_le_iff₀ hK_rpos).mpr (by
      have h2 := (div_lt_iff₀ hh).mp h1
      linarith)
  have hCδ_lt : C * δ < ε := by
    have h1 : C * (T - s₀) / ε < K :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hK
    have h2 : C * (T - s₀) < K * ε := (div_lt_iff₀ hε).mp h1
    calc C * δ = (C * (T - s₀)) / K := by simp only [δ]; ring
      _ < (K * ε) / K := div_lt_div_of_pos_right h2 hK_rpos
      _ = ε := mul_div_cancel_left₀ ε hK_rpos.ne'
  let t : ℕ → ℝ := fun j ↦ s₀ + (j : ℝ) * δ
  have ht_mem : ∀ j ≤ K, t j ∈ Set.Icc s₀ T := by
    intro j hj
    refine ⟨by dsimp [t]; nlinarith [Nat.cast_nonneg (α := ℝ) j, hδ_pos.le], ?_⟩
    have hjK : (j : ℝ) ≤ K := Nat.cast_le.mpr hj
    calc s₀ + (j : ℝ) * δ ≤ s₀ + (K : ℝ) * δ := by
          gcongr
      _ = T := by simp only [δ]; field_simp [hK_rpos.ne']; ring
  let z : ℕ → Euc[d] := Nat.rec x fun j zj ↦
    zj + ∫ τ in (t j)..(t (j + 1)), f zj (u τ) τ
  have hinw_δ : IsInwardDyn f Ω U t₀ T δ :=
    IsInwardDyn.mono_step hconv hinw hh hδ_pos.le hδ_le_h
  have hz_mem : ∀ j ≤ K, z j ∈ closure Ω := by
    intro j hj
    induction j with
    | zero => simpa [z] using hx
    | succ j ih =>
      have hjK : j ≤ K := Nat.le_of_succ_le hj
      have hj1 : j + 1 ≤ K := hj
      have htj_lt : t j < t (j + 1) := by
        dsimp [t]; push_cast; linarith
      have hIoc_sub : Set.Ioc (t j) (t (j + 1)) ⊆ Set.Icc s₀ T :=
        Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc (ht_mem j hjK).1 (ht_mem (j + 1) hj1).2)
      have hf_int : IntegrableOn (fun τ ↦ f (z j) (u τ) τ) (Set.Ioc (t j) (t (j + 1))) :=
        (hf_car.integrableOn_comp continuousOn_const).mono_set hIoc_sub
      let φ : ℝ → Euc[d] := fun τ ↦ z j + δ • f (z j) (u τ) τ
      have hφ_int : IntegrableOn φ (Set.Ioc (t j) (t (j + 1))) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add (hf_int.smul δ)
      have hvol_real : volume.real (Set.Ioc (t j) (t (j + 1))) = δ := by
        rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        dsimp [t]; push_cast; ring
      have hvol_ne0 : volume (Set.Ioc (t j) (t (j + 1))) ≠ 0 := by
        rw [Real.volume_Ioc]
        exact (ENNReal.ofReal_pos.mpr (by dsimp [t]; push_cast; linarith)).ne'
      have havg_eq : ⨍ τ in Set.Ioc (t j) (t (j + 1)), φ τ ∂volume = z (j + 1) := by
        rw [setAverage_eq, hvol_real]
        have hsum_int : ∫ τ in Set.Ioc (t j) (t (j + 1)), φ τ ∂volume =
            δ • z j + δ • ∫ τ in Set.Ioc (t j) (t (j + 1)), f (z j) (u τ) τ := by
          have h_c : IntegrableOn (fun _ : ℝ ↦ z j) (Set.Ioc (t j) (t (j + 1))) :=
            integrableOn_const (hs := measure_Ioc_lt_top.ne)
          have h_smul : IntegrableOn (fun τ ↦ δ • f (z j) (u τ) τ)
              (Set.Ioc (t j) (t (j + 1))) := hf_int.smul δ
          dsimp [φ]
          rw [integral_add h_c h_smul, setIntegral_const, hvol_real, integral_smul]
        rw [hsum_int, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul,
          one_smul, ← intervalIntegral.integral_of_le htj_lt.le]
      have hφ_mem : ∀ᵐ τ ∂volume.restrict (Set.Ioc (t j) (t (j + 1))), φ τ ∈ closure Ω := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_s : τ ∈ Set.Icc s₀ T := hIoc_sub hτ
        exact (isInwardDyn_iff.mp hinw_δ) (z j) (ih hjK) (u τ) (hu.mem hτ_s) τ
          (Set.Icc_subset_Icc_left hs₀ hτ_s)
      rw [← havg_eq]
      exact hconv.set_average_mem isClosed_closure hvol_ne0 measure_Ioc_lt_top.ne hφ_mem hφ_int
  let E : ℕ → ℝ := fun j ↦ ‖y (t j) - z j‖
  have hE0 : E 0 = 0 := by
    have hz0 : z 0 = x := rfl
    dsimp only [E, t, y]
    rw [hz0, Nat.cast_zero, zero_mul, add_zero,
      continuousTrajectory_initial hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀_lt.le x hu, sub_self,
      norm_zero]
  have hE_step : ∀ j < K, E (j + 1) ≤
      (1 + Lf * δ) * E j + Lf * Real.sqrt d * Mf * δ ^ 2 := by
    intro j hj
    have hjK : j ≤ K := hj.le
    have hj1 : j + 1 ≤ K := hj
    have htj_lt : t j < t (j + 1) := by dsimp [t]; push_cast; linarith
    have hi_y1 : IntervalIntegrable (fun τ ↦ f (y τ) (u τ) τ) volume s₀ (t (j + 1)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (ht_mem (j + 1) hj1).1).mpr
        (hy_int.mono_set (Set.Icc_subset_Icc_right (ht_mem (j + 1) hj1).2))
    have hi_y0 : IntervalIntegrable (fun τ ↦ f (y τ) (u τ) τ) volume s₀ (t j) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (ht_mem j hjK).1).mpr
        (hy_int.mono_set (Set.Icc_subset_Icc_right (ht_mem j hjK).2))
    have hy_step : y (t (j + 1)) - y (t j) = ∫ τ in (t j)..(t (j + 1)), f (y τ) (u τ) τ := by
      dsimp only [y]
      rw [hy.eq_add_intervalIntegral (ht_mem (j + 1) hj1),
        hy.eq_add_intervalIntegral (ht_mem j hjK),
        add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left hi_y1 hi_y0]
    have hi_yj : IntervalIntegrable (fun τ ↦ f (y τ) (u τ) τ) volume (t j) (t (j + 1)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htj_lt.le).mpr
        (hy_int.mono_set (Set.Icc_subset_Icc (ht_mem j hjK).1 (ht_mem (j + 1) hj1).2))
    have hi_zj : IntervalIntegrable (fun τ ↦ f (z j) (u τ) τ) volume (t j) (t (j + 1)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htj_lt.le).mpr
        ((hf_car.integrableOn_comp continuousOn_const).mono_set
          (Set.Icc_subset_Icc (ht_mem j hjK).1 (ht_mem (j + 1) hj1).2))
    have hdiff_eq : y (t (j + 1)) - z (j + 1) =
        (y (t j) - z j) + ∫ τ in (t j)..(t (j + 1)), (f (y τ) (u τ) τ - f (z j) (u τ) τ) := by
      have hz_succ : z (j + 1) = z j + ∫ τ in (t j)..(t (j + 1)), f (z j) (u τ) τ := rfl
      rw [hz_succ, intervalIntegral.integral_sub hi_yj hi_zj]
      have hy_eq : y (t (j + 1)) = y (t j) + ∫ τ in (t j)..(t (j + 1)), f (y τ) (u τ) τ :=
        eq_add_of_sub_eq' hy_step
      rw [hy_eq]
      abel
    have hint_bd :
        ‖∫ τ in (t j)..(t (j + 1)), (f (y τ) (u τ) τ - f (z j) (u τ) τ)‖ ≤
          (Lf * (Real.sqrt d * Mf * δ + E j)) * |t (j + 1) - t j| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le htj_lt.le] at hτ
      have hτ_s : τ ∈ Set.Icc s₀ T :=
        Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc (ht_mem j hjK).1 (ht_mem (j + 1) hj1).2) hτ
      have hτ_tj : |τ - t j| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
        have hlen : t (j + 1) - t j = δ := by dsimp [t]; push_cast; ring
        linarith [hτ.2]
      have hlip_τ : ‖f (y τ) (u τ) τ - f (z j) (u τ) τ‖ ≤ Lf * ‖y τ - z j‖ :=
        (isDynStateLip_iff.mp hf_lip) (y τ) (z j) (u τ) (hu.mem hτ_s) τ
          (Set.Icc_subset_Icc_left hs₀ hτ_s)
      have hy_osc : ‖y τ - y (t j)‖ ≤ Real.sqrt d * Mf * δ := by
        have h1 := continuousTrajectory_norm_sub_le hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀_lt.le x hu
          hτ_s (ht_mem j hjK)
        have h2 : Real.sqrt d * Mf * |τ - t j| ≤ Real.sqrt d * Mf * δ :=
          mul_le_mul_of_nonneg_left hτ_tj (mul_nonneg (Real.sqrt_nonneg _) hMf0)
        exact h1.trans h2
      have htri : ‖y τ - z j‖ ≤ Real.sqrt d * Mf * δ + E j := by
        calc ‖y τ - z j‖ = ‖(y τ - y (t j)) + (y (t j) - z j)‖ := by abel_nf
          _ ≤ ‖y τ - y (t j)‖ + ‖y (t j) - z j‖ := norm_add_le _ _
          _ ≤ Real.sqrt d * Mf * δ + E j := add_le_add hy_osc le_rfl
      exact hlip_τ.trans (mul_le_mul_of_nonneg_left htri hLf0)
    have hlen : |t (j + 1) - t j| = δ := by
      have h1 : t (j + 1) - t j = δ := by dsimp [t]; push_cast; ring
      rw [h1, abs_of_pos hδ_pos]
    rw [hlen] at hint_bd
    calc E (j + 1)
        = ‖(y (t j) - z j) + ∫ τ in (t j)..(t (j + 1)), (f (y τ) (u τ) τ - f (z j) (u τ) τ)‖ := by
          dsimp [E]; rw [hdiff_eq]
      _ ≤ E j + ‖∫ τ in (t j)..(t (j + 1)), (f (y τ) (u τ) τ - f (z j) (u τ) τ)‖ :=
          norm_add_le _ _
      _ ≤ E j + Lf * (Real.sqrt d * Mf * δ + E j) * δ := add_le_add le_rfl hint_bd
      _ = (1 + Lf * δ) * E j + Lf * Real.sqrt d * Mf * δ ^ 2 := by ring
  let j : ℕ := Nat.floor ((s - s₀) / δ)
  have hj_le_K : j ≤ K := by
    have hdiv_le : (s - s₀) / δ ≤ (K : ℝ) := by
      rw [div_le_iff₀ hδ_pos]
      have hKδ : (K : ℝ) * δ = T - s₀ := by simp only [δ]; field_simp [hK_rpos.ne']
      linarith [hs.2]
    exact (Nat.floor_mono hdiv_le).trans_eq (Nat.floor_natCast K)
  have hj_nonneg : 0 ≤ (s - s₀) / δ := div_nonneg (sub_nonneg.mpr hs.1) hδ_pos.le
  have hs_tj : |s - t j| ≤ δ := by
    have hfl1 : (j : ℝ) ≤ (s - s₀) / δ := Nat.floor_le hj_nonneg
    have hfl2 : (s - s₀) / δ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hs1 : t j ≤ s := by
      have h1 := (le_div_iff₀ hδ_pos).mp hfl1
      dsimp [t]; linarith
    have hs2 : s - t j ≤ δ := by
      have h2 := (div_lt_iff₀ hδ_pos).mp hfl2
      dsimp [t]; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hs1)]
    exact hs2
  have hgron : E j ≤ Real.exp ((j : ℝ) * (Lf * δ)) *
      (E 0 + (j : ℝ) * (Lf * Real.sqrt d * Mf * δ ^ 2)) :=
    discrete_gronwall_step_affine_exp (by simp [hE0]) (mul_nonneg hLf0 hδ_pos.le) (by positivity)
      hE_step j hj_le_K
  have hjδ_le : (j : ℝ) * δ ≤ T - s₀ := by
    have hjK : (j : ℝ) ≤ K := Nat.cast_le.mpr hj_le_K
    calc (j : ℝ) * δ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_right hjK hδ_pos.le
      _ = T - s₀ := by simp only [δ]; field_simp [hK_rpos.ne']
  have hEj_le : E j ≤ Real.exp (Lf * (T - s₀)) * ((T - s₀) * Lf * Real.sqrt d * Mf) * δ := by
    rw [hE0, zero_add] at hgron
    have hexp_le : Real.exp ((j : ℝ) * (Lf * δ)) ≤ Real.exp (Lf * (T - s₀)) := by
      refine Real.exp_le_exp.mpr ?_
      calc (j : ℝ) * (Lf * δ) = Lf * ((j : ℝ) * δ) := by ring
        _ ≤ Lf * (T - s₀) := mul_le_mul_of_nonneg_left hjδ_le hLf0
    have hterm_le : (j : ℝ) * (Lf * Real.sqrt d * Mf * δ ^ 2) ≤
        ((T - s₀) * Lf * Real.sqrt d * Mf) * δ := by
      calc (j : ℝ) * (Lf * Real.sqrt d * Mf * δ ^ 2)
          = ((j : ℝ) * δ) * (Lf * Real.sqrt d * Mf * δ) := by ring
        _ ≤ (T - s₀) * (Lf * Real.sqrt d * Mf * δ) :=
            mul_le_mul_of_nonneg_right hjδ_le (by positivity)
        _ = ((T - s₀) * Lf * Real.sqrt d * Mf) * δ := by ring
    exact hgron.trans ((mul_le_mul hexp_le hterm_le (by positivity) (Real.exp_nonneg _)).trans_eq
      (by ring))
  have hy_diff : ‖y s - y (t j)‖ ≤ Real.sqrt d * Mf * δ :=
    (continuousTrajectory_norm_sub_le hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀_lt.le x hu hs
      (ht_mem j hj_le_K)).trans
      (mul_le_mul_of_nonneg_left hs_tj (mul_nonneg (Real.sqrt_nonneg _) hMf0))
  refine ⟨z j, hz_mem j hj_le_K, ?_⟩
  rw [dist_eq_norm]
  calc ‖y s - z j‖ = ‖(y s - y (t j)) + (y (t j) - z j)‖ := by abel_nf
    _ ≤ ‖y s - y (t j)‖ + E j := norm_add_le _ _
    _ ≤ Real.sqrt d * Mf * δ +
          Real.exp (Lf * (T - s₀)) * ((T - s₀) * Lf * Real.sqrt d * Mf) * δ :=
        add_le_add hy_diff hEj_le
    _ = C * δ := by dsimp [C]; ring
    _ < ε := hCδ_lt

end RegularityAndViability

/-! ### 3. Cost Integrability, Uniform Bounds, and Value-Function API -/

section CostAndValue

variable {d m : ℕ}

/-- The discounted running-cost integrand of `continuousCost` is integrable on `[s₀, T]`. -/
theorem integrableOn_continuousCost_integrand [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T Mf Lf ML Mg s₀ : ℝ} {u : ℝ → Euc[m]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hcost : IsCostBounded L g U t₀ T ML Mg)
    (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T) (lam : ℝ) (x : Euc[d])
    (hu : IsAdmissibleCtrl U s₀ T u) :
    IntegrableOn (fun s ↦ L (continuousTrajectory f s₀ T x u s) (u s) s *
      Real.exp (-lam * (s - s₀))) (Set.Icc s₀ T) := by
  classical
  let y := continuousTrajectory f s₀ T x u
  have hy_cont : ContinuousOn y (Set.Icc s₀ T) :=
    continuousTrajectory_continuousOn hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T x hu
  let S : Set (Euc[d] × Euc[m] × ℝ) := Set.univ ×ˢ U ×ˢ Set.Icc t₀ T
  have hS_closed : IsClosed S := isClosed_univ.prod (hU_comp.isClosed.prod isClosed_Icc)
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  let Ψ : Euc[d] × Euc[m] × ℝ → ℝ := fun p ↦ L p.1 p.2.1 p.2.2
  have hΨ_meas : Measurable (S.piecewise Ψ (fun _ ↦ 0)) :=
    ContinuousOn.measurable_piecewise hcost.continuousOn_L continuousOn_const hS_meas
  have hy_aemeas : AEMeasurable y (volume.restrict (Set.Icc s₀ T)) :=
    (hy_cont.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hcomp_aem : AEMeasurable (fun s ↦ S.piecewise Ψ (fun _ ↦ 0) (y s, u s, s))
      (volume.restrict (Set.Icc s₀ T)) :=
    hΨ_meas.comp_aemeasurable
      (hy_aemeas.prodMk (hu.measurable.aemeasurable.prodMk measurable_id.aemeasurable))
  have hL_aesm : AEStronglyMeasurable (fun s ↦ L (y s) (u s) s)
      (volume.restrict (Set.Icc s₀ T)) := by
    refine hcomp_aem.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hsS : (y s, u s, s) ∈ S :=
      ⟨Set.mem_univ _, hu.mem hs, Set.Icc_subset_Icc_left hs₀ hs⟩
    exact Set.piecewise_eq_of_mem S Ψ (fun _ ↦ 0) hsS
  have hexp_meas : Measurable (fun s : ℝ ↦ Real.exp (-lam * (s - s₀))) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).measurable
  have hfull_aesm : AEStronglyMeasurable
      (fun s ↦ L (y s) (u s) s * Real.exp (-lam * (s - s₀)))
      (volume.restrict (Set.Icc s₀ T)) :=
    hL_aesm.mul hexp_meas.aestronglyMeasurable
  have hML0 : 0 ≤ ML := hcost.ML_nonneg hU_ne (hs₀.trans hs₀T)
  let B : ℝ := ML * Real.exp (|lam| * (T - s₀))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ B) (Set.Icc s₀ T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  refine hconst_int.mono' hfull_aesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hL_le : |L (y s) (u s) s| ≤ ML :=
    hcost.abs_L_le (y s) (hu.mem hs) (Set.Icc_subset_Icc_left hs₀ hs)
  have hexp_le : Real.exp (-lam * (s - s₀)) ≤ Real.exp (|lam| * (T - s₀)) := by
    refine Real.exp_le_exp.mpr ?_
    calc -lam * (s - s₀) ≤ |-lam * (s - s₀)| := le_abs_self _
      _ = |lam| * |s - s₀| := by rw [abs_mul, abs_neg]
      _ = |lam| * (s - s₀) := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      _ ≤ |lam| * (T - s₀) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul hL_le hexp_le (Real.exp_nonneg _) hML0

/-- `continuousCost` agrees with `continuousCostOf` evaluated on any `IsStateTrajectory`. -/
theorem continuousCost_eq_of_isStateTrajectory [NeZero d]
    {f : Euc[d] → Euc[m] → ℝ → Euc[d]} {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T Mf Lf s₀ lam : ℝ} {x : Euc[d]} {u : ℝ → Euc[m]} {y : ℝ → Euc[d]}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) (hf_bdd : IsDynBounded f U t₀ T Mf)
    (hf_lip : IsDynStateLip f U t₀ T Lf) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T)
    (hu : IsAdmissibleCtrl U s₀ T u) (hy : IsStateTrajectory f s₀ T x u y) :
    continuousCost f L g lam s₀ T x u = continuousCostOf L g lam s₀ T y u := by
  have heq : Set.EqOn (continuousTrajectory f s₀ T x u) y (Set.Icc s₀ T) :=
    continuousTrajectory_eq_of_isStateTrajectory hU_comp hU_ne hf_bdd hf_lip hs₀ hs₀T hu hy
  rw [continuousCost_def, continuousCostOf_def, continuousCostOf_def,
    heq (Set.right_mem_Icc.mpr hs₀T)]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le hs₀T] at hs
  rw [heq hs]

private lemma abs_continuousCost_le_of_exp_bound
    {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ} {U : Set Euc[m]}
    {t₀ T ML Mg s₀ lam C : ℝ} {u : ℝ → Euc[m]}
    (hcost : IsCostBounded L g U t₀ T ML Mg) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T)
    (hC : ∀ s ∈ Set.Icc s₀ T, Real.exp (-lam * (s - s₀)) ≤ C)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (x : Euc[d]) (hu : IsAdmissibleCtrl U s₀ T u) :
    |continuousCost f L g lam s₀ T x u| ≤ ((T - s₀) * ML + Mg) * C := by
  let y := continuousTrajectory f s₀ T x u
  have hML0 : 0 ≤ ML :=
    (abs_nonneg _).trans (hcost.abs_L_le 0 (hu.mem (Set.left_mem_Icc.mpr hs₀T))
      (Set.Icc_subset_Icc_left hs₀ (Set.left_mem_Icc.mpr hs₀T)))
  have hint_bd :
      |∫ s in s₀..T, L (y s) (u s) s * Real.exp (-lam * (s - s₀))| ≤
        (ML * C) * |T - s₀| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [Set.uIoc_of_le hs₀T] at hs
    have hs_Icc : s ∈ Set.Icc s₀ T := Set.Ioc_subset_Icc_self hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hcost.abs_L_le (y s) (hu.mem hs_Icc) (Set.Icc_subset_Icc_left hs₀ hs_Icc))
      (hC s hs_Icc) (Real.exp_nonneg _) hML0
  have hterm_bd : |g (y T) * Real.exp (-lam * (T - s₀))| ≤ Mg * C := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hcost.abs_g_le (y T)) (hC T (Set.right_mem_Icc.mpr hs₀T))
      (Real.exp_nonneg _) hcost.Mg_nonneg
  rw [continuousCost_def, continuousCostOf_def]
  calc |(∫ s in s₀..T, L (y s) (u s) s * Real.exp (-lam * (s - s₀))) +
          g (y T) * Real.exp (-lam * (T - s₀))|
      ≤ |∫ s in s₀..T, L (y s) (u s) s * Real.exp (-lam * (s - s₀))| +
          |g (y T) * Real.exp (-lam * (T - s₀))| := abs_add_le _ _
    _ ≤ (ML * C) * |T - s₀| + Mg * C := add_le_add hint_bd hterm_bd
    _ = ((T - s₀) * ML + Mg) * C := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs₀T)]
        ring

/-- Uniform bound `|J_{x, s₀}(u)| ≤ (T - s₀) * ML + Mg` for `0 ≤ lam`. -/
theorem abs_continuousCost_le {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg s₀ lam : ℝ} {u : ℝ → Euc[m]}
    (hcost : IsCostBounded L g U t₀ T ML Mg) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T)
    (hlam : 0 ≤ lam) (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (x : Euc[d])
    (hu : IsAdmissibleCtrl U s₀ T u) :
    |continuousCost f L g lam s₀ T x u| ≤ (T - s₀) * ML + Mg := by
  have h := abs_continuousCost_le_of_exp_bound hcost hs₀ hs₀T
    (fun s hs ↦ Real.exp_le_one_iff.mpr (by nlinarith [hs.1])) f x hu
  simpa only [mul_one] using h

/-- The image of admissible costs is bounded below. -/
theorem bddBelow_continuousCost_image {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg s₀ : ℝ}
    (hcost : IsCostBounded L g U t₀ T ML Mg) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (lam : ℝ) (x : Euc[d]) :
    BddBelow (continuousCost f L g lam s₀ T x '' {u | IsAdmissibleCtrl U s₀ T u}) := by
  refine ⟨-(((T - s₀) * ML + Mg) * Real.exp (|lam| * (T - s₀))), ?_⟩
  rintro r ⟨u, hu, rfl⟩
  have hexp : ∀ s ∈ Set.Icc s₀ T, Real.exp (-lam * (s - s₀)) ≤ Real.exp (|lam| * (T - s₀)) := by
    intro s hs
    refine Real.exp_le_exp.mpr ?_
    calc -lam * (s - s₀) ≤ |-lam * (s - s₀)| := le_abs_self _
      _ = |lam| * |s - s₀| := by rw [abs_mul, abs_neg]
      _ = |lam| * (s - s₀) := by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      _ ≤ |lam| * (T - s₀) := mul_le_mul_of_nonneg_left (by linarith [hs.2]) (abs_nonneg _)
  exact (abs_le.mp (abs_continuousCost_le_of_exp_bound hcost hs₀ hs₀T hexp f x hu)).1

/-- The image of admissible costs is nonempty whenever `U.Nonempty`. -/
theorem nonempty_continuousCost_image {U : Set Euc[m]} (hU_ne : U.Nonempty)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (L : Euc[d] → Euc[m] → ℝ → ℝ) (g : Euc[d] → ℝ)
    (lam s₀ T : ℝ) (x : Euc[d]) :
    (continuousCost f L g lam s₀ T x '' {u | IsAdmissibleCtrl U s₀ T u}).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hU_ne
  exact ⟨continuousCost f L g lam s₀ T x (fun _ ↦ u₀),
    ⟨fun _ ↦ u₀, isAdmissibleCtrl_const hu₀ s₀ T, rfl⟩⟩

/-- The value function `v(x, s₀)` is bounded above by the cost of any admissible control. -/
theorem continuousValue_le_continuousCost {L : Euc[d] → Euc[m] → ℝ → ℝ} {g : Euc[d] → ℝ}
    {U : Set Euc[m]} {t₀ T ML Mg s₀ : ℝ} {u : ℝ → Euc[m]}
    (hcost : IsCostBounded L g U t₀ T ML Mg) (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T)
    (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (lam : ℝ) (x : Euc[d])
    (hu : IsAdmissibleCtrl U s₀ T u) :
    continuousValue f L g U lam s₀ T x ≤ continuousCost f L g lam s₀ T x u := by
  rw [continuousValue_def]
  exact csInf_le (bddBelow_continuousCost_image hcost hs₀ hs₀T f lam x) ⟨u, hu, rfl⟩

/-- Existence of an `ε`-optimal admissible control for the continuous value function. -/
theorem exists_eps_optimal_continuousCtrl {U : Set Euc[m]} {L : Euc[d] → Euc[m] → ℝ → ℝ}
    {g : Euc[d] → ℝ} {t₀ T ML Mg s₀ : ℝ}
    (hU_ne : U.Nonempty) (hcost : IsCostBounded L g U t₀ T ML Mg)
    (hs₀ : t₀ ≤ s₀) (hs₀T : s₀ ≤ T) (f : Euc[d] → Euc[m] → ℝ → Euc[d]) (lam : ℝ)
    (x : Euc[d]) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, IsAdmissibleCtrl U s₀ T u ∧
      continuousCost f L g lam s₀ T x u < continuousValue f L g U lam s₀ T x + ε := by
  rw [continuousValue_def]
  have hlt := (csInf_lt_iff (bddBelow_continuousCost_image hcost hs₀ hs₀T f lam x)
    (nonempty_continuousCost_image hU_ne f L g lam s₀ T x)).mp
    (lt_add_of_pos_right _ hε)
  obtain ⟨r, ⟨u, hu, rfl⟩, hr⟩ := hlt
  exact ⟨u, hu, hr⟩

end CostAndValue

end Papers.arxiv_2602_16574

end
