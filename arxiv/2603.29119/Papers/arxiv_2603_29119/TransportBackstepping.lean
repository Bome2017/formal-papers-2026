module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Peter Quawas, Miroslav Krstic,
   Yuanyuan Shi, "Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
   Delayed Inputs", arXiv:2603.29119 (v1), https://arxiv.org/abs/2603.29119. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29119.ISSComparison
public import Papers.arxiv_2603_29119.ClosedLoop

/-!
# Backstepping Transport PDE Estimate and Input-State Gain Equivalences

Formalization of Appendix A.2 Parts (a) and (b) of
`arXiv:2603.29119v1` (*"Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
Delayed Inputs"*, Luke Bhan, Peter Quawas, Miroslav Krstic, Yuanyuan Shi, 2026):

- **Backstepping transport state** (`Eq. (23)`):
  `transportState κ D X U x t = U (t + x - D) - κ (X (t + x))`.
- **Characteristic transport PDE estimate** (`Eqs. (24)–(25)`):
  `transportState_slice_norm_le`, `transportState_supNormOn_le`, and
  `transportState_practical_estimate` relating `‖w(x, t)‖` to `‖w[0]‖_{L^∞[0, D]}` and the
  boundary error `w(D, τ) = κ (Z_hat τ) - κ (X (τ + D))` for `τ ∈ [0, t]`.
- **Backstepping invertibility gains** (`Eqs. (29)–(30)`):
  `exists_backstepping_forward_gain` (`eq:w-u`, class-$\mathcal{K}_\infty$ bound `α₆` via
  strong forward completeness) and `exists_backstepping_inverse_gain` (`eq:u-w`,
  class-$\mathcal{K}_\infty$ bound `α₇` via closed-loop ISS).
- **Combined transport–ISS estimate** (`Eqs. (26)–(28)`, `(31)–(33)`):
  `exists_transport_iss_gains`, producing `βStar ∈ \mathcal{KL}` (with `r ≤ βStar r 0`) and
  `αStar ∈ \mathcal{K}_\infty` (with `s ≤ αStar s`) from the transport estimate, ISS comparison,
  and backstepping gain equivalences.

## Source correspondence

- `main.tex`, Appendix A.2,
  Part (a) and Part (b).

## Formalization Notes

- Assumption 3 in `main.tex` omits the standing equilibrium condition
  `κ 0 = 0`, which is explicitly required here in `exists_backstepping_forward_gain`,
  `exists_backstepping_inverse_gain`, and `exists_transport_iss_gains` so that `α₆(0) = α₇(0) = 0`
  in Eqs. `(29)`–`(30)` and Eq. `(31)`. See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2603_29119

local notation "State" n:max => EuclideanSpace ℝ (Fin n)
local notation "Input" m:max => EuclideanSpace ℝ (Fin m)

/-! ### 1. Backstepping Transport State and Boundedness Helpers -/

section TransportState

variable {n m : ℕ}

/-- Backstepping transport state `w(x, t) = U(t + x - D) - κ(X(t + x))` (Eq. (23)). -/
@[expose] def transportState (κ : State n → Input m) (D : ℝ)
    (X : ℝ → State n) (U : ℝ → Input m) (x t : ℝ) : Input m :=
  U (t + x - D) - κ (X (t + x))

/-- Defining formula for `transportState`. -/
theorem transportState_def (κ : State n → Input m) (D : ℝ)
    (X : ℝ → State n) (U : ℝ → Input m) (x t : ℝ) :
    transportState κ D X U x t = U (t + x - D) - κ (X (t + x)) := rfl

/-- Pointwise evaluation of `transportState`. -/
@[simp]
theorem transportState_apply (κ : State n → Input m) (D : ℝ)
    (X : ℝ → State n) (U : ℝ → Input m) (x t : ℝ) :
    transportState κ D X U x t = U (t + x - D) - κ (X (t + x)) := rfl

/-- Exact characteristic relation linking `w(x, t)` to the initial profile `w(t + x, 0)`. -/
theorem transportState_eq_zero_slice (κ : State n → Input m) (D : ℝ)
    (X : ℝ → State n) (U : ℝ → Input m) (x t : ℝ) :
    transportState κ D X U x t = transportState κ D X U (t + x) 0 := by
  simp only [transportState_apply, zero_add]

/-- Exact characteristic relation linking `w(x, t)` to the boundary trace `w(D, t + x - D)`. -/
theorem transportState_eq_boundary_slice (κ : State n → Input m) (D : ℝ)
    (X : ℝ → State n) (U : ℝ → Input m) (x t : ℝ) :
    transportState κ D X U x t = transportState κ D X U D (t + x - D) := by
  simp only [transportState_apply]
  congr 2 <;> ring_nf

/-- Shift-invariance of `supNormOn`:
`sup_{x ∈ [0, D]} ‖u(t + x - D)‖ = sup_{θ ∈ [t - D, t]} ‖u θ‖`. -/
theorem supNormOn_shift_sub_eq {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (t D : ℝ) :
    supNormOn (fun x ↦ u (t + x - D)) 0 D = supNormOn u (t - D) t := by
  simp only [supNormOn_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx0, hxD⟩, rfl⟩
    exact ⟨t + x - D, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
    refine ⟨θ - t + D, ⟨by linarith, by linarith⟩, ?_⟩
    congr 2
    ring

/-- Upper boundedness of the spatial slice `x ↦ ‖transportState κ D X U x t‖` on `[0, D]`. -/
theorem bddAbove_transportState_slice {κ : State n → Input m} (hκ : Continuous κ)
    {D t : ℝ} {X : ℝ → State n} {U : ℝ → Input m}
    (hX : ContinuousOn X (Set.Icc t (t + D)))
    (hU_bnd : ∃ M : ℝ, ∀ θ ∈ Set.Icc (t - D) t, ‖U θ‖ ≤ M) :
    BddAbove ((fun x ↦ ‖transportState κ D X U x t‖) '' Set.Icc 0 D) := by
  obtain ⟨M, hM⟩ := hU_bnd
  have hκX : ContinuousOn (fun x ↦ κ (X (t + x))) (Set.Icc 0 D) :=
    hκ.comp_continuousOn (hX.comp (continuous_const.add continuous_id).continuousOn
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  obtain ⟨Rκ, hRκ⟩ := isCompact_Icc.exists_bound_of_continuousOn hκX
  refine ⟨M + Rκ, Set.forall_mem_image.mpr fun x hx ↦ ?_⟩
  rw [transportState_apply]
  exact (norm_sub_le _ _).trans
    (add_le_add (hM (t + x - D) ⟨by linarith [hx.1], by linarith [hx.2]⟩) (hRκ x hx))

/-- Upper boundedness of the boundary trace `τ ↦ ‖transportState κ D X U D τ‖` on `[0, t]`. -/
theorem bddAbove_transportState_boundary {κ : State n → Input m} (hκ : Continuous κ)
    {D t : ℝ} {X : ℝ → State n} {U : ℝ → Input m}
    (hX : ContinuousOn X (Set.Icc D (t + D)))
    (hU_bnd : ∃ M : ℝ, ∀ τ ∈ Set.Icc 0 t, ‖U τ‖ ≤ M) :
    BddAbove ((fun τ ↦ ‖transportState κ D X U D τ‖) '' Set.Icc 0 t) := by
  obtain ⟨M, hM⟩ := hU_bnd
  have hκX : ContinuousOn (fun τ ↦ κ (X (τ + D))) (Set.Icc 0 t) :=
    hκ.comp_continuousOn (hX.comp (continuous_id.add continuous_const).continuousOn
      fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  obtain ⟨Rκ, hRκ⟩ := isCompact_Icc.exists_bound_of_continuousOn hκX
  refine ⟨M + Rκ, Set.forall_mem_image.mpr fun τ hτ ↦ ?_⟩
  rw [transportState_apply, add_sub_cancel_right]
  exact (norm_sub_le _ _).trans (add_le_add (hM τ hτ) (hRκ τ hτ))

private lemma aestronglyMeasurable_shift_sub {E : Type*} [TopologicalSpace E]
    {u : ℝ → E} {a b c : ℝ}
    (hu : MeasureTheory.AEStronglyMeasurable u
      (MeasureTheory.volume.restrict (Set.Icc (a - c) (b - c)))) :
    MeasureTheory.AEStronglyMeasurable (fun q ↦ u (q - c))
      (MeasureTheory.volume.restrict (Set.Icc a b)) := by
  have hsub : Set.Icc (-c + a) (-c + b) ⊆ Set.Icc (a - c) (b - c) := by
    intro q hq; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  exact (aestronglyMeasurable_comp_add_left
    (hu.mono_measure (MeasureTheory.Measure.restrict_mono hsub le_rfl))).congr
    (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [neg_add_eq_sub])

end TransportState

/-! ### 2. Part (a): Characteristic Transport PDE Estimate -/

section TransportEstimate

variable {n m : ℕ}

/-- Pointwise characteristic transport estimate (`Eq. (24)`):
`‖w(x, t)‖ ≤ ‖w[0]‖_{L^∞[0, D]} * exp(c * (D - t)) + exp(c * D) * ‖w(D, ·)‖_{L^∞[0, t]}`. -/
theorem transportState_slice_norm_le {κ : State n → Input m} (hκ : Continuous κ)
    {D c t : ℝ} (hD : 0 < D) (hc : 0 < c) (ht : 0 ≤ t)
    {X : ℝ → State n} {U : ℝ → Input m}
    (hX : ContinuousOn X (Set.Icc 0 (t + D)))
    (hU_bnd : ∃ M : ℝ, ∀ s ∈ Set.Icc (-D) t, ‖U s‖ ≤ M) :
    ∀ x ∈ Set.Icc 0 D,
      ‖transportState κ D X U x t‖ ≤
        supNormOn (fun y ↦ transportState κ D X U y 0) 0 D * Real.exp (c * (D - t)) +
          Real.exp (c * D) * supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t := by
  obtain ⟨M, hM⟩ := hU_bnd
  have hbdd0 : BddAbove ((fun y ↦ ‖transportState κ D X U y 0‖) '' Set.Icc 0 D) :=
    bddAbove_transportState_slice hκ
      (hX.mono (Set.Icc_subset_Icc_right (by linarith)))
      ⟨M, fun θ hθ ↦ hM θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
  have hbddD : BddAbove ((fun τ ↦ ‖transportState κ D X U D τ‖) '' Set.Icc 0 t) :=
    bddAbove_transportState_boundary hκ
      (hX.mono (Set.Icc_subset_Icc_left hD.le))
      ⟨M, fun τ hτ ↦ hM τ ⟨by linarith [hτ.1, hD], hτ.2⟩⟩
  have hterm1_nn : 0 ≤ supNormOn (fun y ↦ transportState κ D X U y 0) 0 D *
      Real.exp (c * (D - t)) :=
    mul_nonneg (supNormOn_nonneg _ 0 D) (Real.exp_pos _).le
  have hterm2_nn : 0 ≤ Real.exp (c * D) * supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t :=
    mul_nonneg (Real.exp_pos _).le (supNormOn_nonneg _ 0 t)
  intro x hx
  rcases lt_or_ge (t + x) D with hlt | hge
  · have hmem : t + x ∈ Set.Icc 0 D := ⟨by linarith [hx.1], hlt.le⟩
    have hexp : 1 ≤ Real.exp (c * (D - t)) :=
      Real.one_le_exp (mul_nonneg hc.le (by linarith [hx.1]))
    have hnorm0 : ‖transportState κ D X U x t‖ ≤
        supNormOn (fun y ↦ transportState κ D X U y 0) 0 D := by
      rw [transportState_eq_zero_slice]
      exact norm_le_supNormOn hbdd0 hmem
    calc ‖transportState κ D X U x t‖
      _ ≤ supNormOn (fun y ↦ transportState κ D X U y 0) 0 D * 1 := by linarith
      _ ≤ supNormOn (fun y ↦ transportState κ D X U y 0) 0 D * Real.exp (c * (D - t)) :=
          mul_le_mul_of_nonneg_left hexp (supNormOn_nonneg _ 0 D)
      _ ≤ _ := le_add_of_nonneg_right hterm2_nn
  · have hmem : t + x - D ∈ Set.Icc 0 t := ⟨by linarith, by linarith [hx.2]⟩
    have hexp : 1 ≤ Real.exp (c * D) := Real.one_le_exp (mul_nonneg hc.le hD.le)
    have hnormD : ‖transportState κ D X U x t‖ ≤
        supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t := by
      rw [transportState_eq_boundary_slice]
      exact norm_le_supNormOn hbddD hmem
    calc ‖transportState κ D X U x t‖
      _ ≤ 1 * supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t := by linarith
      _ ≤ Real.exp (c * D) * supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t :=
          mul_le_mul_of_nonneg_right hexp (supNormOn_nonneg _ 0 t)
      _ ≤ _ := le_add_of_nonneg_left hterm1_nn

/-- Supremum-norm characteristic transport estimate (`Eq. (24)`) on `Set.Icc 0 D`. -/
theorem transportState_supNormOn_le {κ : State n → Input m} (hκ : Continuous κ)
    {D c t : ℝ} (hD : 0 < D) (hc : 0 < c) (ht : 0 ≤ t)
    {X : ℝ → State n} {U : ℝ → Input m}
    (hX : ContinuousOn X (Set.Icc 0 (t + D)))
    (hU_bnd : ∃ M : ℝ, ∀ s ∈ Set.Icc (-D) t, ‖U s‖ ≤ M) :
    supNormOn (fun x ↦ transportState κ D X U x t) 0 D ≤
      supNormOn (fun y ↦ transportState κ D X U y 0) 0 D * Real.exp (c * (D - t)) +
        Real.exp (c * D) * supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t :=
  supNormOn_le hD.le (transportState_slice_norm_le hκ hD hc ht hX hU_bnd)

/-- Practical transport estimate (`\label{eq:w-practical-estimate}`, Eq. (25)) when
`w(D, τ) = κ(Z_hat τ) - κ(X(τ + D))` is bounded via the Lipschitz constant `Cκ` of `κ`. -/
theorem transportState_practical_estimate {κ : State n → Input m} (hκ : Continuous κ)
    {D c t Cκ E_Z : ℝ} (hD : 0 < D) (hc : 0 < c) (ht : 0 ≤ t) (hCκ : 0 ≤ Cκ)
    {X Z_hat : ℝ → State n} {U : ℝ → Input m}
    (hX : ContinuousOn X (Set.Icc 0 (t + D)))
    (hU_bnd : ∃ M : ℝ, ∀ s ∈ Set.Icc (-D) t, ‖U s‖ ≤ M)
    (hU_ctrl : ∀ τ ∈ Set.Icc 0 t, U τ = κ (Z_hat τ))
    (hκ_lip : ∀ τ ∈ Set.Icc 0 t, ‖κ (Z_hat τ) - κ (X (τ + D))‖ ≤ Cκ * ‖Z_hat τ - X (τ + D)‖)
    (hZ_err : ∀ τ ∈ Set.Icc 0 t, ‖Z_hat τ - X (τ + D)‖ ≤ E_Z) :
    ∀ x ∈ Set.Icc 0 D,
      ‖transportState κ D X U x t‖ ≤
        supNormOn (fun y ↦ transportState κ D X U y 0) 0 D * Real.exp (c * (D - t)) +
          Real.exp (c * D) * Cκ * E_Z := by
  have hsupD : supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t ≤ Cκ * E_Z := by
    refine supNormOn_le ht fun τ hτ ↦ ?_
    rw [transportState_apply, add_sub_cancel_right, hU_ctrl τ hτ]
    exact (hκ_lip τ hτ).trans (mul_le_mul_of_nonneg_left (hZ_err τ hτ) hCκ)
  intro x hx
  have hpt := transportState_slice_norm_le hκ hD hc ht hX hU_bnd x hx
  have hmul : Real.exp (c * D) * supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t ≤
      Real.exp (c * D) * (Cκ * E_Z) :=
    mul_le_mul_of_nonneg_left hsupD (Real.exp_pos _).le
  linarith

end TransportEstimate

/-! ### 3. Part (b): Backstepping Invertibility and Combined ISS Estimate -/

section BacksteppingAndISS

variable {n m : ℕ}

/-- Forward backstepping gain equivalence (`\label{eq:w-u}`, Eq. (29)):
`‖X t‖ + ‖w[t]‖_{L^∞[0, D]} ≤ α₆ (‖X t‖ + ‖u[t]‖_{L^∞[0, D]})` for a class-$\mathcal{K}_\infty$
function `α₆` satisfying `r ≤ α₆ r` (using strong forward completeness and `κ 0 = 0`). -/
theorem exists_backstepping_forward_gain {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hκ : ContDiff ℝ 1 κ) (hκ0 : κ 0 = 0) {D : ℝ} (hD : 0 < D) :
    ∃ α₆ : ℝ → ℝ, ODE.IsClassKInf α₆ ∧ (∀ r ≥ 0, r ≤ α₆ r) ∧
      ∀ (X : ℝ → State n) (U : ℝ → Input m) (t M : ℝ),
        0 ≤ M → ContinuousOn X (Set.Icc t (t + D)) →
        MeasureTheory.AEStronglyMeasurable U
          (MeasureTheory.volume.restrict (Set.Icc (t - D) t)) →
        (∀ θ ∈ Set.Icc (t - D) t, ‖U θ‖ ≤ M) →
        (∀ s ∈ Set.Icc t (t + D), X s = X t + ∫ q in t..s, f (X q) (U (q - D))) →
        ‖X t‖ + supNormOn (fun x ↦ transportState κ D X U x t) 0 D ≤
          α₆ (‖X t‖ + supNormOn U (t - D) t) := by
  obtain ⟨ακ, hακ, hκ_bnd⟩ := exists_norm_le_classKInf_of_contDiff hκ hκ0
  let α₁ := hfc.choose_spec.choose
  let α₂ := hfc.choose_spec.choose_spec.choose
  let α₃ := hfc.choose_spec.choose_spec.choose_spec.choose
  let c : ℝ := hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨_, hα₁, hα₂, hα₃, hc, _, _⟩ :=
    hfc.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let α₁_inv := classKInfInv α₁ hα₁
  have hα₁_inv : ODE.IsClassKInf α₁_inv := isClassKInf_classKInfInv hα₁
  let fb : ℝ → ℝ := fun r ↦ forwardBound hfc r r D
  have hfb_eq : ∀ r ≥ 0, fb r = α₁_inv (Real.exp (c * D) * (α₂ r + D * α₃ r)) := by
    intro r hr
    dsimp only [fb]
    rw [forwardBound_def, max_eq_left hD.le, max_eq_left hr]
  let g_in : ℝ → ℝ := fun r ↦ Real.exp (c * D) * (α₂ r + D * α₃ r)
  have hg_in_kinf : ODE.IsClassKInf g_in := by
    refine ⟨(hα₂.isClassK.add (hα₃.isClassK.const_mul hD)).const_mul (Real.exp_pos _),
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
    obtain ⟨B, hB⟩ := Filter.tendsto_atTop_atTop.mp hα₂.tendsto_atTop (b / Real.exp (c * D))
    refine ⟨max B 0, fun r hr ↦ ?_⟩
    have h1 := hB r ((le_max_left B 0).trans hr)
    have h3 : 0 ≤ D * α₃ r := mul_nonneg hD.le (hα₃.isClassK.nonneg ((le_max_right B 0).trans hr))
    have hdiv : b / Real.exp (c * D) ≤ α₂ r + D * α₃ r := by linarith
    exact (div_le_iff₀ (Real.exp_pos (c * D))).mp hdiv |>.trans_eq (mul_comm _ _)
  have hfb_kinf : ODE.IsClassKInf fb := by
    have hcomp := hα₁_inv.comp hg_in_kinf
    refine ⟨⟨hcomp.isClassK.continuousOn.congr (fun r hr ↦ hfb_eq r hr),
      by rw [hfb_eq 0 le_rfl]; exact hcomp.isClassK.map_zero,
      fun r₁ hr₁ r₂ hr₂ hlt ↦ by
        rw [hfb_eq r₁ hr₁, hfb_eq r₂ hr₂]; exact hcomp.isClassK.strictMonoOn hr₁ hr₂ hlt⟩,
      Filter.tendsto_atTop_mono' atTop (f₁ := α₁_inv ∘ g_in)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; exact (hfb_eq r hr).ge)
        hcomp.tendsto_atTop⟩
  let α₆ : ℝ → ℝ := fun r ↦ r + ακ (fb r)
  have hα₆ : ODE.IsClassKInf α₆ := by
    refine ⟨⟨continuousOn_id.add (hακ.comp hfb_kinf).isClassK.continuousOn,
      by dsimp only [α₆]; rw [hfb_kinf.isClassK.map_zero, hακ.isClassK.map_zero, add_zero],
      fun r₁ hr₁ r₂ hr₂ hlt ↦ add_lt_add hlt
        ((hακ.comp hfb_kinf).isClassK.strictMonoOn hr₁ hr₂ hlt)⟩,
      Filter.tendsto_atTop_mono' atTop (f₁ := fun r ↦ r)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
            have hnn : 0 ≤ ακ (fb r) := (hακ.comp hfb_kinf).isClassK.nonneg hr
            dsimp only [α₆]; linarith)
        tendsto_id⟩
  refine ⟨α₆, hα₆, fun r hr ↦ ?_, fun X U t M _ hX hU_meas hU_bnd hsol ↦ ?_⟩
  · have hnn : 0 ≤ ακ (fb r) := (hακ.comp hfb_kinf).isClassK.nonneg hr
    dsimp only [α₆]; linarith
  · let r : ℝ := ‖X t‖ + supNormOn U (t - D) t
    have hU_sub_meas : MeasureTheory.AEStronglyMeasurable (fun q ↦ U (q - D))
        (MeasureTheory.volume.restrict (Set.Icc t (t + D))) :=
      aestronglyMeasurable_shift_sub (by simpa only [add_sub_cancel_right] using hU_meas)
    have hU_sub_bnd : ∀ q ∈ Set.Icc t (t + D), ‖U (q - D)‖ ≤ supNormOn U (t - D) t := by
      intro q hq
      exact norm_le_supNormOn (bddAbove_norm_image_Icc_of_le hU_bnd)
        ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hX_fb := norm_le_forwardBound_of_eq_add_intervalIntegral hf hfc (τ := D)
      (by linarith : t ≤ t + D) (by linarith) le_rfl hX hU_sub_meas hU_sub_bnd hsol
    have hbdd_U : BddAbove ((fun θ ↦ ‖U θ‖) '' Set.Icc (t - D) t) :=
      bddAbove_norm_image_Icc_of_le hU_bnd
    have hsup_w : supNormOn (fun x ↦ transportState κ D X U x t) 0 D ≤
        supNormOn U (t - D) t + ακ (fb r) := by
      refine supNormOn_le hD.le fun x hx ↦ ?_
      rw [transportState_apply]
      have hUx : ‖U (t + x - D)‖ ≤ supNormOn U (t - D) t :=
        norm_le_supNormOn hbdd_U ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hX_mem : t + x ∈ Set.Icc t (t + D) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hX_le : ‖X (t + x)‖ ≤ fb r :=
        (hX_fb (t + x) hX_mem).trans (forwardBound_mono hfc
          (le_add_of_nonneg_right (supNormOn_nonneg U (t - D) t))
          (le_add_of_nonneg_left (norm_nonneg (X t))) le_rfl)
      have hκ_le : ‖κ (X (t + x))‖ ≤ ακ (fb r) :=
        (hκ_bnd (X (t + x))).trans (hακ.isClassK.monotoneOn (norm_nonneg _)
          (forwardBound_nonneg hfc r r D) hX_le)
      exact (norm_sub_le _ _).trans (add_le_add hUx hκ_le)
    calc ‖X t‖ + supNormOn (fun x ↦ transportState κ D X U x t) 0 D
      _ ≤ ‖X t‖ + (supNormOn U (t - D) t + ακ (fb r)) := add_le_add le_rfl hsup_w
      _ = α₆ r := by dsimp only [α₆, r]; ring

/-- Inverse backstepping gain equivalence (`\label{eq:u-w}`, Eq. (30)):
`‖X t‖ + ‖u[t]‖_{L^∞[0, D]} ≤ α₇ (‖X t‖ + ‖w[t]‖_{L^∞[0, D]})` for a class-$\mathcal{K}_\infty$
function `α₇` satisfying `s ≤ α₇ s` (using closed-loop ISS and `κ 0 = 0`). -/
theorem exists_backstepping_inverse_gain {f : State n → Input m → State n}
    {κ : State n → Input m} (hκ : ContDiff ℝ 1 κ) (hκ0 : κ 0 = 0)
    (hiss : IsISSClosedLoop f κ) {D : ℝ} (hD : 0 < D) :
    ∃ α₇ : ℝ → ℝ, ODE.IsClassKInf α₇ ∧ (∀ s ≥ 0, s ≤ α₇ s) ∧
      ∀ (X : ℝ → State n) (U : ℝ → Input m) (t M : ℝ),
        ContinuousOn X (Set.Icc t (t + D)) →
        MeasureTheory.AEStronglyMeasurable U
          (MeasureTheory.volume.restrict (Set.Icc (t - D) t)) →
        (∀ θ ∈ Set.Icc (t - D) t, ‖U θ‖ ≤ M) →
        (∀ s ∈ Set.Icc t (t + D), X s = X t + ∫ q in t..s, f (X q) (U (q - D))) →
        ‖X t‖ + supNormOn U (t - D) t ≤
          α₇ (‖X t‖ + supNormOn (fun x ↦ transportState κ D X U x t) 0 D) := by
  obtain ⟨ακ, hακ, hκ_bnd⟩ := exists_norm_le_classKInf_of_contDiff hκ hκ0
  obtain ⟨β_iss, γ_iss, hβ_iss, hγ_iss, hbound⟩ := hiss
  let η : ℝ → ℝ := fun s ↦ β_iss s 0 + γ_iss s
  have hη : ODE.IsClassKInf η :=
    isClassKInf_of_isClassK_add_isClassKInf (hβ_iss.isClassK_left le_rfl) hγ_iss
  let α₇ : ℝ → ℝ := fun s ↦ 2 * s + ακ (η s)
  have hα₇ : ODE.IsClassKInf α₇ := by
    refine ⟨⟨(continuousOn_const.mul continuousOn_id).add (hακ.comp hη).isClassK.continuousOn,
      by simp [α₇, hη.isClassK.map_zero, hακ.isClassK.map_zero],
      fun s₁ hs₁ s₂ hs₂ hlt ↦ add_lt_add (mul_lt_mul_of_pos_left hlt two_pos)
        ((hακ.comp hη).isClassK.strictMonoOn hs₁ hs₂ hlt)⟩,
      Filter.tendsto_atTop_mono' atTop (f₁ := fun s ↦ 2 * s)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
            have hnn : 0 ≤ ακ (η s) := (hακ.comp hη).isClassK.nonneg hs
            dsimp only [α₇]; linarith)
        (Filter.Tendsto.const_mul_atTop two_pos tendsto_id)⟩
  refine ⟨α₇, hα₇, fun s hs ↦ ?_, fun X U t M hX hU_meas hU_bnd hsol ↦ ?_⟩
  · have hnn : 0 ≤ ακ (η s) := (hακ.comp hη).isClassK.nonneg hs
    dsimp only [α₇]; linarith
  · let Y : ℝ → State n := fun y ↦ X (t + y)
    let ω : ℝ → Input m := fun y ↦ transportState κ D X U y t
    have hY_cont : ContinuousOn Y (Set.Icc 0 D) :=
      hX.comp (continuous_const.add continuous_id).continuousOn
        fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hU_y_meas : MeasureTheory.AEStronglyMeasurable (fun y ↦ U (t + y - D))
        (MeasureTheory.volume.restrict (Set.Icc 0 D)) := by
      have hsub : Set.Icc ((t - D) + 0) ((t - D) + D) ⊆ Set.Icc (t - D) t := by
        intro q hq; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
      have h1 := aestronglyMeasurable_comp_add_left
        (hU_meas.mono_measure (MeasureTheory.Measure.restrict_mono hsub le_rfl))
      exact h1.congr (Filter.Eventually.of_forall fun y ↦ by dsimp only; congr 1; ring)
    have hω_meas : MeasureTheory.AEStronglyMeasurable ω
        (MeasureTheory.volume.restrict (Set.Icc 0 D)) :=
      hU_y_meas.sub
        ((hκ.continuous.comp_continuousOn hY_cont).aestronglyMeasurable measurableSet_Icc)
    have hω_bnd_norm : ∀ y ∈ Set.Icc 0 D, ‖ω y‖ ≤ supNormOn ω 0 D := fun y hy ↦
      norm_le_supNormOn (bddAbove_transportState_slice hκ.continuous hX ⟨M, hU_bnd⟩) hy
    have hY_sol : ∀ y ∈ Set.Icc 0 D,
        Y y = Y 0 + ∫ q in (0 : ℝ)..y, f (Y q) (κ (Y q) + ω q) := by
      intro y hy
      dsimp only [Y]
      rw [add_zero, hsol (t + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      congr 1
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun q ↦ f (X q) (U (q - D))) t (a := 0) (b := y)
      rw [zero_add, add_comm y t] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun q _ ↦ ?_
      rw [add_comm q t]
      have hcancel : κ (X (t + q)) + ω q = U (t + q - D) := by
        dsimp only [ω]; rw [transportState_apply]; abel
      rw [hcancel]
    let s : ℝ := ‖X t‖ + supNormOn ω 0 D
    have hs0 : 0 ≤ s := add_nonneg (norm_nonneg _) (supNormOn_nonneg ω 0 D)
    have hX_est : ∀ y ∈ Set.Icc 0 D, ‖X (t + y)‖ ≤ η s := by
      intro y hy
      have hres := hbound Y ω D (supNormOn ω 0 D) hD.le (supNormOn_nonneg ω 0 D)
        hY_cont hω_meas hω_bnd_norm hY_sol y hy
      have hY0 : Y 0 = X t := by simp [Y]
      rw [hY0] at hres
      have hβ_le : β_iss ‖X t‖ y ≤ β_iss s 0 :=
        ((hβ_iss.isClassK_left hy.1).monotoneOn (norm_nonneg _) hs0
          (le_add_of_nonneg_right (supNormOn_nonneg ω 0 D))).trans
          (hβ_iss.antitoneOn_right hs0 le_rfl hy.1 hy.1)
      have hγ_le : γ_iss (supNormOn ω 0 y) ≤ γ_iss s :=
        hγ_iss.isClassK.monotoneOn (supNormOn_nonneg ω 0 y) hs0
          ((supNormOn_mono_interval hy.1 le_rfl hy.2
            (bddAbove_transportState_slice hκ.continuous hX ⟨M, hU_bnd⟩)).trans
            (le_add_of_nonneg_left (norm_nonneg (X t))))
      exact hres.trans (add_le_add hβ_le hγ_le)
    have hsup_U : supNormOn U (t - D) t ≤ supNormOn ω 0 D + ακ (η s) := by
      rw [← supNormOn_shift_sub_eq U t D]
      refine supNormOn_le hD.le fun x hx ↦ ?_
      have hsplit : U (t + x - D) = ω x + κ (X (t + x)) := by
        dsimp only [ω]; rw [transportState_apply]; abel
      have hκ_le : ‖κ (X (t + x))‖ ≤ ακ (η s) :=
        (hκ_bnd (X (t + x))).trans
          (hακ.isClassK.monotoneOn (norm_nonneg _) (hη.isClassK.nonneg hs0) (hX_est x hx))
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (hω_bnd_norm x hx) hκ_le)
    calc ‖X t‖ + supNormOn U (t - D) t
      _ ≤ ‖X t‖ + (supNormOn ω 0 D + ακ (η s)) := add_le_add le_rfl hsup_U
      _ ≤ α₇ s := by
          dsimp only [α₇, s]; linarith [norm_nonneg (X t), supNormOn_nonneg ω 0 D]

/-- Combined transport–ISS stability gain theorem (`Eqs. (26)–(28)`, `(31)–(33)`):
under Assumptions 1–4 (`κ 0 = 0`), for any Lipschitz constant `Cκ > 0` and error amplification
factor `G ≥ 1`, there exist `βStar ∈ \mathcal{KL}` (with `r ≤ βStar r 0`) and
`αStar ∈ \mathcal{K}_\infty` (with `s ≤ αStar s`) converting any boundary trace bound
`‖w(D, τ)‖ ≤ Cκ * (G * E_err)` on `[0, t]` into the closed-loop state-input estimate
`‖X t‖ + ‖u[t]‖_{L^∞[0, D]} ≤ βStar (‖X 0‖ + ‖u[0]‖_{L^∞[0, D]}) t + αStar E_err`. -/
theorem exists_transport_iss_gains {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hκ : ContDiff ℝ 1 κ) (hκ0 : κ 0 = 0) (hiss : IsISSClosedLoop f κ)
    {D Cκ G : ℝ} (hD : 0 < D) (hCκ : 0 < Cκ) (hG : 1 ≤ G) :
    ∃ (βStar : ℝ → ℝ → ℝ) (αStar : ℝ → ℝ),
      ODE.IsClassKL βStar ∧ ODE.IsClassKInf αStar ∧
      (∀ r ≥ 0, r ≤ βStar r 0) ∧ (∀ s ≥ 0, s ≤ αStar s) ∧
      ∀ (X : ℝ → State n) (U : ℝ → Input m) (t M E_err : ℝ),
        0 ≤ t → 0 ≤ M → 0 ≤ E_err →
        ContinuousOn X (Set.Icc 0 (t + D)) →
        MeasureTheory.AEStronglyMeasurable U
          (MeasureTheory.volume.restrict (Set.Icc (-D) t)) →
        (∀ θ ∈ Set.Icc (-D) t, ‖U θ‖ ≤ M) →
        (∀ s ∈ Set.Icc 0 (t + D), X s = X 0 + ∫ q in (0 : ℝ)..s, f (X q) (U (q - D))) →
        (∀ τ ∈ Set.Icc 0 t, ‖transportState κ D X U D τ‖ ≤ Cκ * (G * E_err)) →
        ‖X t‖ + supNormOn U (t - D) t ≤
          βStar (‖X 0‖ + supNormOn U (-D) 0) t + αStar E_err := by
  obtain ⟨β_X, α_X, hβ_X, hα_X, h_decay⟩ := exists_iss_exp_decay_bound hf hκ hiss zero_lt_one
  obtain ⟨α₆, hα₆, hα₆_ge, h_wu⟩ := exists_backstepping_forward_gain hf hfc hκ hκ0 hD
  obtain ⟨α₇, hα₇, hα₇_ge, h_uw⟩ := exists_backstepping_inverse_gain hκ hκ0 hiss hD
  let K : ℝ := Real.exp D
  have hK_ge : 1 ≤ K := Real.one_le_exp hD.le
  have hK_pos : 0 < K := Real.exp_pos D
  let β_u : ℝ → ℝ → ℝ := fun r t ↦ β_X r t + K * r * Real.exp (-t)
  have hβ_u : ODE.IsClassKL β_u := by
    have hexp : ODE.IsClassKL (fun r t ↦ K * r * Real.exp (-(1 : ℝ) * t)) :=
      ODE.isClassKL_mul_exp hK_pos zero_lt_one
    simpa only [neg_one_mul] using isClassKL_add hβ_X hexp
  let βStar : ℝ → ℝ → ℝ := fun r t ↦ α₇ (2 * β_u (α₆ r) t)
  have hβStar : ODE.IsClassKL βStar :=
    ODE.IsClassKL.comp_outer hα₇.isClassK
      ((hβ_u.const_mul two_pos).comp_left hα₆.isClassK)
  let cE : ℝ := K * Cκ * G
  have hcE : 0 < cE := mul_pos (mul_pos hK_pos hCκ) (by linarith)
  let α_inner : ℝ → ℝ := fun s ↦ α_X (cE * s) + cE * s
  have hα_inner : ODE.IsClassKInf α_inner :=
    isClassKInf_of_isClassK_add_isClassKInf (hα_X.comp (ODE.isClassKInf_mul_left hcE)).isClassK
      (ODE.isClassKInf_mul_left hcE)
  let αStar : ℝ → ℝ := fun s ↦ α₇ (2 * α_inner s) + s
  have hαStar : ODE.IsClassKInf αStar :=
    isClassKInf_of_isClassK_add_isClassKInf
      (hα₇.comp ((ODE.isClassKInf_mul_left two_pos).comp hα_inner)).isClassK ODE.isClassKInf_id
  have hβ_ge : ∀ r ≥ 0, r ≤ βStar r 0 := by
    intro r hr
    have h1 : r ≤ α₆ r := hα₆_ge r hr
    have h2 : α₆ r ≤ β_u (α₆ r) 0 := by
      dsimp only [β_u]
      rw [neg_zero, Real.exp_zero, mul_one]
      have hβX_nn : 0 ≤ β_X (α₆ r) 0 := hβ_X.nonneg (hα₆.isClassK.nonneg hr) le_rfl
      nlinarith [hα₆.isClassK.nonneg hr]
    have h3 : β_u (α₆ r) 0 ≤ 2 * β_u (α₆ r) 0 := by
      linarith [hβ_u.nonneg (hα₆.isClassK.nonneg hr) le_rfl]
    exact h1.trans (h2.trans (h3.trans (hα₇_ge _ (by linarith [h3, hr]))))
  have hα_ge : ∀ s ≥ 0, s ≤ αStar s := by
    intro s hs
    have hinner_nn : 0 ≤ 2 * α_inner s := mul_nonneg two_pos.le (hα_inner.isClassK.nonneg hs)
    dsimp only [αStar]
    linarith [hα₇.isClassK.nonneg hinner_nn]
  refine ⟨βStar, αStar, hβStar, hαStar, hβ_ge, hα_ge, ?_⟩
  intro X U t M E_err ht hM hE hX hU_meas hU_bnd hsol hbdry
  have hX_slice : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t + D →
      ∀ s ∈ Set.Icc a b, X s = X a + ∫ q in a..s, f (X q) (U (q - D)) := by
    intro a b ha0 hab hb s hs
    have hU_int_meas : MeasureTheory.AEStronglyMeasurable (fun q ↦ U (q - D))
        (MeasureTheory.volume.restrict (Set.Icc 0 (t + D))) :=
      aestronglyMeasurable_shift_sub (by simpa only [zero_sub, add_sub_cancel_right] using hU_meas)
    have hU_int_bnd : ∀ q ∈ Set.Icc 0 (t + D), ‖U (q - D)‖ ≤ M := fun q hq ↦
      hU_bnd (q - D) ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hg_int := integrableOn_comp_of_locallyLipschitzProd' hf hM hX hU_int_meas hU_int_bnd
    have h1 : IntervalIntegrable (fun q ↦ f (X q) (U (q - D))) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha0).mpr
        (hg_int.mono_set (Set.Icc_subset_Icc_right (hab.trans hb)))
    have h2 : IntervalIntegrable (fun q ↦ f (X q) (U (q - D))) volume a s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hg_int.mono_set (Set.Icc_subset_Icc ha0 (hs.2.trans hb)))
    have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hsa := hsol a ⟨ha0, hab.trans hb⟩
    have hss := hsol s ⟨ha0.trans hs.1, hs.2.trans hb⟩
    rw [hss, hsa, ← hadj]
    abel
  have hwu0 : ‖X 0‖ + supNormOn (fun y ↦ transportState κ D X U y 0) 0 D ≤
      α₆ (‖X 0‖ + supNormOn U (-D) 0) := by
    have hU0_sub : Set.Icc ((0 : ℝ) - D) 0 ⊆ Set.Icc (-D) t := by
      intro θ hθ; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h := h_wu X U 0 M hM (hX.mono (Set.Icc_subset_Icc_right (by linarith)))
      (hU_meas.mono_measure (MeasureTheory.Measure.restrict_mono hU0_sub le_rfl))
      (fun θ hθ ↦ hU_bnd θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      (fun s hs ↦ hX_slice 0 (0 + D) le_rfl (by linarith) (by linarith) s hs)
    simpa only [zero_add, zero_sub] using h
  have huwt : ‖X t‖ + supNormOn U (t - D) t ≤
      α₇ (‖X t‖ + supNormOn (fun x ↦ transportState κ D X U x t) 0 D) :=
    h_uw X U t M (hX.mono (Set.Icc_subset_Icc_left ht))
      (hU_meas.mono_measure (MeasureTheory.Measure.restrict_mono
        (Set.Icc_subset_Icc_left (by linarith)) le_rfl))
      (fun θ hθ ↦ hU_bnd θ ⟨by linarith [hθ.1], hθ.2⟩)
      (fun s hs ↦ hX_slice t (t + D) ht (by linarith) le_rfl s hs)
  let ω : ℝ → Input m := fun τ ↦ transportState κ D X U 0 τ
  have hX_t : ContinuousOn X (Set.Icc 0 t) :=
    hX.mono (Set.Icc_subset_Icc_right (by linarith [hD.le]))
  have hU_t_meas : MeasureTheory.AEStronglyMeasurable (fun τ ↦ U (τ - D))
      (MeasureTheory.volume.restrict (Set.Icc 0 t)) :=
    aestronglyMeasurable_shift_sub (hU_meas.mono_measure (MeasureTheory.Measure.restrict_mono
      (Set.Icc_subset_Icc (by linarith) (by linarith [hD.le])) le_rfl))
  have hω_meas : MeasureTheory.AEStronglyMeasurable ω
      (MeasureTheory.volume.restrict (Set.Icc 0 t)) :=
    (hU_t_meas.sub
      ((hκ.continuous.comp_continuousOn hX_t).aestronglyMeasurable measurableSet_Icc)).congr
      (Filter.Eventually.of_forall fun τ ↦ by
        dsimp only [ω]; rw [transportState_apply, add_zero]; rfl)
  obtain ⟨Rκ, hRκ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hκ.continuous.comp_continuousOn hX_t)
  have hω_bnd : ∀ τ ∈ Set.Icc 0 t, ‖ω τ‖ ≤ M + max Rκ 0 := by
    intro τ hτ
    dsimp only [ω]; rw [transportState_apply, add_zero]
    exact (norm_sub_le _ _).trans (add_le_add
      (hU_bnd (τ - D) ⟨by linarith [hτ.1], by linarith [hτ.2, hD.le]⟩)
      ((hRκ τ hτ).trans (le_max_left Rκ 0)))
  have hω_sol : ∀ s ∈ Set.Icc 0 t,
      X s = X 0 + ∫ τ in (0 : ℝ)..s, f (X τ) (κ (X τ) + ω τ) := by
    intro s hs
    rw [hsol s ⟨hs.1, by linarith [hs.2, hD.le]⟩]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hcancel : κ (X τ) + ω τ = U (τ - D) := by
      dsimp only [ω]; rw [transportState_apply, add_zero]; abel
    rw [hcancel]
  let d₀ : ℝ := supNormOn (fun y ↦ transportState κ D X U y 0) 0 D
  have hd₀ : 0 ≤ d₀ := supNormOn_nonneg _ 0 D
  have hU_bnd_all : ∃ M' : ℝ, ∀ s ∈ Set.Icc (-D) t, ‖U s‖ ≤ M' := ⟨M, hU_bnd⟩
  have hsupD_le : supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t ≤ Cκ * (G * E_err) :=
    supNormOn_le ht hbdry
  have hω_exp : ∀ τ ∈ Set.Icc 0 t,
      ‖ω τ‖ ≤ d₀ * Real.exp (1 * (D - τ)) + cE * E_err := by
    intro τ hτ
    have hpt := transportState_slice_norm_le hκ.continuous hD zero_lt_one hτ.1
      (hX.mono (Set.Icc_subset_Icc_right (by linarith [hτ.2])))
      ⟨M, fun s hs ↦ hU_bnd s ⟨hs.1, hs.2.trans hτ.2⟩⟩ 0 ⟨le_rfl, hD.le⟩
    have hsub_sup : supNormOn (fun q ↦ transportState κ D X U D q) 0 τ ≤ Cκ * (G * E_err) :=
      supNormOn_le hτ.1 fun q hq ↦ hbdry q ⟨hq.1, hq.2.trans hτ.2⟩
    have hmul : Real.exp (1 * D) * supNormOn (fun q ↦ transportState κ D X U D q) 0 τ ≤
        cE * E_err := by
      rw [one_mul]
      have h1 : K * supNormOn (fun q ↦ transportState κ D X U D q) 0 τ ≤ K * (Cκ * (G * E_err)) :=
        mul_le_mul_of_nonneg_left hsub_sup hK_pos.le
      calc K * supNormOn (fun q ↦ transportState κ D X U D q) 0 τ
        _ ≤ K * (Cκ * (G * E_err)) := h1
        _ = cE * E_err := by dsimp only [cE]; ring
    simpa only [ω, one_mul] using hpt.trans (add_le_add le_rfl hmul)
  have hXt_le : ‖X t‖ ≤ β_X (‖X 0‖ + d₀) t + α_X (cE * E_err) :=
    h_decay X ω t d₀ (cE * E_err) (M + max Rκ 0) ht hd₀ (mul_nonneg hcE.le hE)
      (add_nonneg hM (le_max_right Rκ 0)) hX_t hω_meas hω_bnd hω_sol hω_exp t
      (right_mem_Icc.mpr ht)
  have hwt_le : supNormOn (fun x ↦ transportState κ D X U x t) 0 D ≤
      K * (‖X 0‖ + d₀) * Real.exp (-t) + cE * E_err := by
    have hsup := transportState_supNormOn_le hκ.continuous hD zero_lt_one ht hX hU_bnd_all
    have hexp_eq : Real.exp (1 * (D - t)) = K * Real.exp (-t) := by
      rw [one_mul, sub_eq_add_neg, Real.exp_add]
    have hterm1 : d₀ * Real.exp (1 * (D - t)) ≤ K * (‖X 0‖ + d₀) * Real.exp (-t) := by
      rw [hexp_eq]
      calc d₀ * (K * Real.exp (-t))
        _ = K * d₀ * Real.exp (-t) := by ring
        _ ≤ K * (‖X 0‖ + d₀) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hK_pos.le)
              (Real.exp_pos _).le
    have hterm2 : Real.exp (1 * D) * supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t ≤
        cE * E_err := by
      rw [one_mul]
      calc K * supNormOn (fun τ ↦ transportState κ D X U D τ) 0 t
        _ ≤ K * (Cκ * (G * E_err)) := mul_le_mul_of_nonneg_left hsupD_le hK_pos.le
        _ = cE * E_err := by dsimp only [cE]; ring
    exact hsup.trans (add_le_add hterm1 hterm2)
  let r₀ : ℝ := ‖X 0‖ + supNormOn U (-D) 0
  have hr₀ : 0 ≤ r₀ := add_nonneg (norm_nonneg _) (supNormOn_nonneg _ (-D) 0)
  have hsum_w : ‖X t‖ + supNormOn (fun x ↦ transportState κ D X U x t) 0 D ≤
      β_u (α₆ r₀) t + α_inner E_err := by
    have hβu_mono : β_u (‖X 0‖ + d₀) t ≤ β_u (α₆ r₀) t :=
      (hβ_u.isClassK_left ht).monotoneOn (add_nonneg (norm_nonneg _) hd₀)
        (hα₆.isClassK.nonneg hr₀) hwu0
    have hadd := add_le_add hXt_le hwt_le
    calc ‖X t‖ + supNormOn (fun x ↦ transportState κ D X U x t) 0 D
      _ ≤ β_u (‖X 0‖ + d₀) t + α_inner E_err := by
          dsimp only [β_u, α_inner]; linarith
      _ ≤ β_u (α₆ r₀) t + α_inner E_err := add_le_add hβu_mono le_rfl
  have hβu_nn : 0 ≤ β_u (α₆ r₀) t := hβ_u.nonneg (hα₆.isClassK.nonneg hr₀) ht
  have hαin_nn : 0 ≤ α_inner E_err := hα_inner.isClassK.nonneg hE
  calc ‖X t‖ + supNormOn U (t - D) t
    _ ≤ α₇ (‖X t‖ + supNormOn (fun x ↦ transportState κ D X U x t) 0 D) := huwt
    _ ≤ α₇ (β_u (α₆ r₀) t + α_inner E_err) :=
        hα₇.isClassK.monotoneOn (add_nonneg (norm_nonneg _) (supNormOn_nonneg _ 0 D))
          (add_nonneg hβu_nn hαin_nn) hsum_w
    _ ≤ α₇ (2 * β_u (α₆ r₀) t) + α₇ (2 * α_inner E_err) :=
        isClassKInf_le_add_two_mul hα₇ hβu_nn hαin_nn
    _ ≤ βStar r₀ t + αStar E_err := by dsimp only [βStar, αStar]; linarith

end BacksteppingAndISS

end Papers.arxiv_2603_29119
