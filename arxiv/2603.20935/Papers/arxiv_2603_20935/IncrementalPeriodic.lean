module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.ControlBarrier
public import Papers.arxiv_2603_20935.ContractionPeriodic
public import Papers.arxiv_2603_20935.Defs
public import Papers.arxiv_2603_20935.FinslerDefs
public import Papers.arxiv_2603_20935.FlowEquivalence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2603_20935.JetPullback
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Incremental Asymptotic Stability, Corollary 2, and Repaired Theorem 2

Section 3 (`\label{sec_results}`, Corollary 2 `\label{cor2}`, incremental asymptotic stability
`\eqref{IAS}`–`\eqref{IAS_conv}`, and repaired Theorem 2 `\label{thm2}`) of `arXiv:2603.20935v3`
(`BCHD_periodic_preprint_revised.tex`), proved under standard Lean axioms.
-/

public section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace
open scoped Topology
namespace Papers.arxiv_2603_20935
noncomputable section

private abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Bridge Between `IsCaratheodoryControlSolutionFrom` and `IsCaratheodoryControlSolution` -/

/-- At `t₀ = 0`, `IsCaratheodoryControlSolutionFrom` coincides with
`IsCaratheodoryControlSolution`. -/
theorem isCaratheodoryControlSolutionFrom_zero_iff {n m : ℕ}
    (D₀ : Set (EuclideanSpace ℝ (Fin n))) (U : Set (Fin m → ℝ))
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → Fin m → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsCaratheodoryControlSolutionFrom D₀ U f₀ g u 0 x ↔
      IsCaratheodoryControlSolution D₀ U f₀ g u x := by
  rw [isCaratheodoryControlSolutionFrom_iff, isCaratheodoryControlSolution_iff]

private lemma isCaratheodoryControlSolutionFrom_mono_set {n m : ℕ} {D₀ D : Set (En n)}
    {U : Set (Fin m → ℝ)} {f₀ : En n → En n} {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ}
    {t₀ : ℝ} {x : ℝ → En n} (hD₀D : D₀ ⊆ D)
    (hx : IsCaratheodoryControlSolutionFrom D₀ U f₀ g u t₀ x) :
    IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x := by
  rw [isCaratheodoryControlSolutionFrom_iff] at hx ⊢
  exact ⟨fun t ht ↦ hD₀D (hx.1 t ht), hx.2.1, hx.2.2.1, hx.2.2.2⟩

private lemma isCaratheodoryControlSolutionFrom_continuousOn {n m : ℕ} {D : Set (En n)}
    {U : Set (Fin m → ℝ)} {f₀ : En n → En n} {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ}
    {t₀ b : ℝ} {x : ℝ → En n} (hx : IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x)
    (hb : t₀ ≤ b) : ContinuousOn x (Icc t₀ b) := by
  rw [isCaratheodoryControlSolutionFrom_iff] at hx
  simpa [uIcc_of_le hb] using (hx.2.2.1 b hb).continuousOn

/-! ### 2. Combined Theorem 1 + Corollary 2 and Concrete 3D Witness -/

section Corollary2Combined
open scoped Matrix.Norms.L2Operator

/-- **Combined Theorem 1 + Corollary 2 (`\label{cor2}`, `L307–314`)**: for real-analytic vector
fields `f_k` on open `D` and `x₀ ∈ D₀ ⊆ D`, the Theorem 1 corrected vector field
`F(y) = bchSwitchedVF M α τ f y + c τ` satisfies the Finsler–Lyapunov periodic-orbit equilibrium
equivalence whenever `D₀` is forward invariant for `F` and admits a `C¹` Finsler–Lyapunov pair
`(V, θ)` satisfying `\eqref{Vfun}`–`\eqref{V-decay}`. -/
theorem cor2_bch_switched_fixed_iff {n M N : ℕ} {D D₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) (hD₀D : D₀ ⊆ D) {α : Fin N → ℝ} (hα : ∀ k, 0 < α k) (hsum : ∑ k, α k = 1)
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ D₀) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin n),
      AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧ (c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ (M + 1)) ∧
      ∃ Tstar > 0, ∀ τ ∈ Ioo 0 Tstar,
        let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
          fun y ↦ bchSwitchedVF M α τ f y + c τ
        IsForwardInvariantAutonomous D D₀ F →
          (∃ (V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ → ℝ)
            (b₁ b₂ p : ℝ), ContDiffOn ℝ 1 V (D ×ˢ univ) ∧
            IsFinslerLyapunov D V b₁ b₂ p ∧ IsFinslerLyapunovDecay D₀ V F θ) →
          ((∃ x, IsSwitchedSolution D α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hsum
  obtain ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, hflow⟩ :=
    thm1_bch_flow_equivalence hD hα hsum hf (hD₀D hx₀)
  refine ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, fun τ hτ hinv ⟨V, θ, b₁, b₂, p, hV_cd, hV_fl,
      hV_dec⟩ ↦ ?_⟩
  obtain ⟨hF_an, _, heq⟩ := hflow τ hτ
  exact cor2_of_flowEquiv_iff hN hα hsum hτ.1 hD hD₀D hinv
    ((hF_an.contDiffOn hD.uniqueDiffOn).of_le (le_top : (1 : ℕ∞ω) ≤ ω))
    hV_cd hV_fl hV_dec hx₀ heq

/-- **Concrete 3D non-commuting witness** instantiating `cor2_bch_switched_fixed_iff` on `ℝ³`
(`M = 2`, `α = ![1/2, 1/2]`, `D = D₀ = univ`, `V = quadFinslerLyapunov 1`). -/
theorem cor2_witness (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let f₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![-x 0, -2 * x 1, -3 * x 2]
    let f₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![-x 0 + 1, -2 * x 1, -3 * x 2]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := ![f₁, f₂]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
    let V := quadFinslerLyapunov Q
    (∀ k, AnalyticOnNhd ℝ (f k) univ) ∧ VectorField.lieBracket ℝ f₁ f₂ 0 ≠ 0 ∧
    IsFinslerLyapunov univ V (Matrix.minEig Q) ‖Q‖ 2 ∧
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 3), AnalyticAt ℝ c 0 ∧ c 0 = 0 ∧
      (c =O[𝓝 (0 : ℝ)] fun τ ↦ τ ^ 3) ∧
      ∃ Tstar > 0, ∀ τ ∈ Ioo 0 Tstar,
        let F := fun y ↦ bchSwitchedVF 2 α τ f y + c τ
        IsFinslerLyapunovDecay univ V F (fun r ↦ ((2 * τ) / ‖Q‖) * r) ∧
        ((∃ x, IsSwitchedSolution univ α τ f x ∧ x 0 = x₀ ∧ x τ = x₀) ↔ F x₀ = 0) := by
  let L₀ : En 3 →L[ℝ] En 3 :=
    ({ toFun := fun x ↦ WithLp.toLp 2 ![-x 0, -2 * x 1, -3 * x 2]
       map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> dsimp <;> ring
       map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> dsimp <;> ring } :
      En 3 →ₗ[ℝ] En 3).toContinuousLinearMap
  let e₀ : En 3 := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  let f₁ : En 3 → En 3 := L₀; let f₂ : En 3 → En 3 := fun x ↦ L₀ x + e₀
  let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let f : Fin 2 → En 3 → En 3 := ![f₁, f₂]
  have hf₂_eq : (fun x : En 3 ↦ WithLp.toLp 2 ![-x 0 + 1, -2 * x 1, -3 * x 2]) = f₂ :=
    funext fun x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [f₂, L₀, e₀]
  have hf_an (k : Fin 2) : AnalyticOnNhd ℝ (f k) univ := by
    fin_cases k; exacts [L₀.analyticOnNhd univ, (L₀.analyticOnNhd univ).add analyticOnNhd_const]
  have hL0e : L₀ e₀ = -e₀ := PiLp.ext fun i ↦ by fin_cases i <;> simp [L₀, e₀]
  have hbr_ne : VectorField.lieBracket ℝ f₁ f₂ 0 ≠ 0 := fun h ↦ one_ne_zero
    ((rfl : e₀ 0 = 1) ▸ congrArg (fun z : En 3 ↦ z 0) ((by
      rw [vectorFieldBracket_apply, L₀.fderiv, (L₀.hasFDerivAt.add_const e₀).fderiv]
      dsimp only [f₁, f₂]; rw [map_add, sub_add_cancel_left, hL0e, neg_neg] :
      VectorField.lieBracket ℝ f₁ f₂ 0 = e₀) ▸ h))
  have hbch_formula (τ x) : bchSwitchedVF 2 α τ f x = τ • L₀ x + (τ / 2 + τ ^ 2 / 8) • e₀ := by
    let g₁ (y : En 3) := (τ / 2) • L₀ y; let g₂ (y : En 3) := (τ / 2) • L₀ y + (τ / 2) • e₀
    have hg1 : (fun y ↦ (α 0 * τ) • f 0 y) = g₁ :=
      funext fun y ↦ congrArg (· • L₀ y) (by dsimp only [α]; norm_num; ring)
    have hg2 : (fun y ↦ (α (Fin.succ 0) * τ) • f (Fin.succ 0) y) = g₂ := funext fun y ↦ by
      rw [Fin.succ_zero_eq_one]; change (1 / 2 * τ) • (L₀ y + e₀) = _
      rw [smul_add, show (1 / 2 * τ : ℝ) = τ / 2 by ring]
    have hg1_an : AnalyticOnNhd ℝ g₁ univ := analyticOnNhd_const.smul (L₀.analyticOnNhd univ)
    have hg2_an : AnalyticOnNhd ℝ g₂ univ := hg1_an.add analyticOnNhd_const
    rw [bchSwitchedVF_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, hg1, hg2,
      bchMultiStepVF_cons_cons, bchMultiStepVF_singleton, bchStepVF_apply,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
      vfBchDynkinHomog_one isOpen_univ hg1_an hg2_an (mem_univ x),
      vfBchDynkinHomog_two isOpen_univ hg1_an hg2_an (mem_univ x), (by
        rw [vectorFieldBracket_apply, show fderiv ℝ g₁ x = (τ / 2) • L₀ from ((τ / 2) • L₀).fderiv,
          show fderiv ℝ g₂ x = (τ / 2) • L₀ from (fderiv_add_const _).trans ((τ / 2) • L₀).fderiv]
        dsimp only [g₁, g₂]; simp [hL0e, smul_smul] :
        VectorField.lieBracket ℝ g₁ g₂ x = ((τ / 2) * (τ / 2)) • e₀)]
    change (g₁ x + g₂ x) + _ = _; dsimp only [g₁, g₂]
    rw [← add_assoc, ← add_smul, add_assoc, smul_smul, ← add_smul]; congr 1 <;> congr 1 <;> ring
  let Q : Matrix (Fin 3) (Fin 3) ℝ := 1; let V := quadFinslerLyapunov Q
  have hV_fl := quadFinslerLyapunov_isFinslerLyapunov (by norm_num) Matrix.PosDef.one univ (Q := Q)
  obtain ⟨c, hc_an, hc₀, hc_O, Tstar, hTstar, hcor2⟩ := cor2_bch_switched_fixed_iff (M := 2)
    isOpen_univ subset_rfl (α := α) (fun k ↦ by fin_cases k <;> norm_num [α])
    (by norm_num [Fin.sum_univ_two, α]) hf_an (mem_univ x₀)
  rw [hf₂_eq]; refine ⟨hf_an, hbr_ne, hV_fl, c, hc_an, hc₀, hc_O, Tstar, hTstar, fun τ hτ ↦ ?_⟩
  let F y := bchSwitchedVF 2 α τ f y + c τ; let J₀ := Matrix.diagonal ![-τ, -2 * τ, -3 * τ]
  have hV_dec := quadFinslerLyapunov_decay_of_isLyapunovLMI (by norm_num)
    ((isLyapunovLMI_iff Q (2 * τ) univ F).mpr ⟨Matrix.PosDef.one, mul_pos zero_lt_two hτ.1,
      fun y _ ↦ by
        have hfd : fderiv ℝ F y = τ • L₀ := (show F = fun z ↦ (τ • L₀) z +
          ((τ / 2 + τ ^ 2 / 8) • e₀ + c τ) from funext fun z ↦ by
            change bchSwitchedVF 2 α τ f z + c τ = (τ • L₀) z + _
            rw [hbch_formula τ z, smul_apply]; abel) ▸ (fderiv_add_const _).trans (τ • L₀).fderiv
        have hJ : jacobianMatrix F y = J₀ := by
          ext i j; rw [jacobianMatrix_apply, hfd]
          fin_cases i <;> fin_cases j <;> simp [J₀, L₀, EuclideanSpace.single] <;> ring
        rw [Matrix.le_iff, hJ, show -((2 * τ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) -
            (Q * J₀ + J₀ᵀ * Q) = Matrix.diagonal ![0, 2 * τ, 4 * τ] from by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Q, J₀] <;> ring]
        exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> dsimp <;> linarith [hτ.1]⟩)
  exact ⟨hV_dec, hcor2 τ hτ (isForwardInvariantAutonomous_self univ F)
    ⟨V, fun r ↦ ((2 * τ) / ‖Q‖) * r, Matrix.minEig Q, ‖Q‖, 2,
      (quadFinslerLyapunov_contDiff Q).contDiffOn.of_le (by simp), hV_fl, hV_dec⟩⟩

end Corollary2Combined

/-! ### 3. Universal Exponential Self-Improvement of Variational Finsler–Lyapunov Decay -/

section VariationalExpDecay

/-- **Universal exponential self-improvement of variational Finsler–Lyapunov decay**:
if `(V, θ)` satisfies `\eqref{Vfun}` and control-affine decay `\eqref{Vdot}` on open `D`, then
every solution `w` of the linear variational equation along `x : [t₀, T₁] → D` satisfies
`‖w t‖ ≤ K * exp (-c * (t - t₀)) * ‖w t₀‖` with universal constants
`K = 2 * (b₂ / b₁) ^ (1 / p)` and `c = log 2 / (b₂ / θ (b₁ / 2 ^ p))`. -/
theorem variational_exp_decay_of_finslerLyapunov {n m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {θ : ℝ → ℝ} {b₁ b₂ p : ℝ}
    (hD : IsOpen D) (_hf₀ : ContDiffOn ℝ 1 f₀ D) (_hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hV_cd : ContDiffOn ℝ 1 V (D ×ˢ univ)) (hV_fl : IsFinslerLyapunov D V b₁ b₂ p)
    (hV_dec : IsFinslerLyapunovControlDecay D V f₀ g u θ) :
    let K : ℝ := 2 * (b₂ / b₁) ^ (1 / p)
    let c : ℝ := Real.log 2 / (b₂ / θ (b₁ / 2 ^ p))
    0 < K ∧ 0 < c ∧
      ∀ {t₀ T₁ : ℝ} {x w : ℝ → EuclideanSpace ℝ (Fin n)},
        0 ≤ t₀ → t₀ ≤ T₁ → (∀ t ∈ Icc t₀ T₁, x t ∈ D) →
        AbsolutelyContinuousOnInterval x t₀ T₁ → AbsolutelyContinuousOnInterval w t₀ T₁ →
        (∀ᵐ t ∂volume.restrict (Icc t₀ T₁),
          HasDerivAt x (ODE.controlAffineField f₀ g (u t) (x t)) t) →
        (∀ᵐ t ∂volume.restrict (Icc t₀ T₁),
          HasDerivAt w (fderiv ℝ (ODE.controlAffineField f₀ g (u t)) (x t) (w t)) t) →
        ∀ t ∈ Icc t₀ T₁, ‖w t‖ ≤ K * Real.exp (-c * (t - t₀)) * ‖w t₀‖ := by
  obtain ⟨hb₁, hb₂, hp, hbounds⟩ := (isFinslerLyapunov_iff D V b₁ b₂ p).mp hV_fl
  obtain ⟨hθK, hdec⟩ := (isFinslerLyapunovControlDecay_iff D V f₀ g u θ).mp hV_dec
  let Tstar := b₂ / θ (b₁ / 2 ^ p); let K := 2 * (b₂ / b₁) ^ (1 / p); let c := Real.log 2 / Tstar
  have hTstar : 0 < Tstar := div_pos hb₂ (hθK.pos (div_pos hb₁ (by positivity)))
  have hp_pos : 0 < p := by linarith
  refine ⟨mul_pos zero_lt_two (Real.rpow_pos_of_pos (div_pos hb₂ hb₁) _),
    div_pos (Real.log_pos one_lt_two) hTstar, fun {t₀ T₁ x w} ht₀ _ hxD hx_ac hw_ac hxd hwd t ht ↦
    ?_⟩
  have hdrop {y : ℝ → En n} (hy_ac : AbsolutelyContinuousOnInterval y t₀ T₁)
      (hyd : ∀ᵐ r ∂volume.restrict (Icc t₀ T₁),
        HasDerivAt y (fderiv ℝ (ODE.controlAffineField f₀ g (u r)) (x r) (y r)) r) :
      AntitoneOn (fun r ↦ V (x r, y r)) (Icc t₀ T₁) ∧ ∀ a b, t₀ ≤ a → a ≤ b → b ≤ T₁ →
        V (x a, y a) ≤ b₂ → Tstar ≤ b - a → V (x b, y b) ≤ b₁ / 2 ^ p := by
    let v r := V (x r, y r)
    have hdv : ∀ᵐ r ∂volume.restrict (Icc t₀ T₁),
        HasDerivAt v (finslerLyapunovDeriv V (ODE.controlAffineField f₀ g (u r)) (x r) (y r)) r ∧
          finslerLyapunovDeriv V (ODE.controlAffineField f₀ g (u r)) (x r) (y r) ≤ -θ (v r) :=
      (ae_restrict_mem measurableSet_Icc).mp ((hxd.and hyd).mono fun r ⟨hxr, hyr⟩ hr ↦
        ⟨hasDerivAt_comp_finslerLyapunov ((hV_cd.contDiffAt ((hD.prod isOpen_univ).mem_nhds
          (mem_prod.mpr ⟨hxD r hr, mem_univ _⟩))).differentiableAt one_ne_zero) hxr hyr,
          hdec r (ht₀.trans hr.1) (x r) (hxD r hr) (y r)⟩)
    have hle {a b} (C : ℝ) (ha : t₀ ≤ a) (hab : a ≤ b) (hb : b ≤ T₁)
        (hc : ∀ᵐ r ∂volume.restrict (Icc a b), deriv v r ≤ C) : v b - v a ≤ (b - a) * C := by
      have hsub : uIcc a b ⊆ uIcc t₀ T₁ := by
        rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]; exact Icc_subset_Icc ha hb
      have hv_ac : AbsolutelyContinuousOnInterval v a b :=
        ((hx_ac.mono hsub).prodMk (hy_ac.mono hsub)).comp_of_contDiffAt fun _ ⟨r, hr, hz⟩ ↦
          hz ▸ hV_cd.contDiffAt ((hD.prod isOpen_univ).mem_nhds (mem_prod.mpr ⟨hxD r
            ⟨ha.trans (uIcc_of_le hab ▸ hr).1, (uIcc_of_le hab ▸ hr).2.trans hb⟩, mem_univ _⟩))
      rw [← hv_ac.integral_deriv_eq_sub]
      simpa [smul_eq_mul] using intervalIntegral.integral_mono_ae_restrict hab
        hv_ac.intervalIntegrable_deriv intervalIntegrable_const hc
    have hanti : AntitoneOn v (Icc t₀ T₁) := fun a ha b hb hab ↦ by
      have hs := Icc_subset_Icc ha.1 hb.2
      linarith [hle 0 ha.1 hab hb.2 ((ae_restrict_mem measurableSet_Icc).mp
        ((ae_restrict_of_ae_restrict_of_subset hs hdv).mono fun r ⟨hd, hdt⟩ hr ↦
          hd.deriv.symm ▸ hdt.trans (neg_nonpos.mpr
            (hθK.nonneg (hV_fl.nonneg (hxD r (hs hr)) (y r))))))]
    refine ⟨hanti, fun a b ha hab hb hva hdur ↦ by_contra fun hgt ↦ ?_⟩
    push Not at hgt; have hbp : 0 < b₁ / 2 ^ p := div_pos hb₁ (by positivity)
    have hth : 0 < θ (b₁ / 2 ^ p) := hθK.pos hbp; have hs := Icc_subset_Icc ha hb
    have h1 := mul_le_mul_of_nonneg_right hdur hth.le; rw [div_mul_cancel₀ _ hth.ne'] at h1
    linarith [hle (-θ (b₁ / 2 ^ p)) ha hab hb ((ae_restrict_mem measurableSet_Icc).mp
      ((ae_restrict_of_ae_restrict_of_subset hs hdv).mono fun r ⟨hd, hdt⟩ hr ↦ by
        have := hθK.monotoneOn hbp.le (hV_fl.nonneg (hxD r (hs hr)) (y r))
          (hgt.le.trans (hanti (hs hr) ⟨ha.trans hab, hb⟩ hr.2))
        rw [hd.deriv]; linarith))]
  have hrescale s₀ (hs₀ : s₀ ∈ Icc t₀ T₁) : (∀ t₁ ∈ Icc s₀ T₁, ‖w t₁‖ ≤ (b₂ / b₁) ^ (1 / p) *
      ‖w s₀‖) ∧ (∀ t₁ ∈ Icc s₀ T₁, Tstar ≤ t₁ - s₀ → ‖w t₁‖ ≤ (1 / 2 : ℝ) * ‖w s₀‖) := by
    by_cases hw0 : w s₀ = 0
    · have hz t₁ (ht₁ : t₁ ∈ Icc s₀ T₁) : w t₁ = 0 := (hV_fl.eq_zero_iff (hxD t₁
        ⟨hs₀.1.trans ht₁.1, ht₁.2⟩) (w t₁)).mp (le_antisymm (((hV_fl.eq_zero_iff (hxD s₀ hs₀)
        (w s₀)).mpr hw0) ▸ (hdrop hw_ac hwd).1 hs₀ ⟨hs₀.1.trans ht₁.1, ht₁.2⟩ ht₁.1)
        (hV_fl.nonneg (hxD t₁ ⟨hs₀.1.trans ht₁.1, ht₁.2⟩) (w t₁)))
      exact ⟨fun t₁ ht₁ ↦ by simp [hz t₁ ht₁, hw0], fun t₁ ht₁ _ ↦ by simp [hz t₁ ht₁, hw0]⟩
    · let α₀ := ‖w s₀‖⁻¹; let wSc r := α₀ • w r
      obtain ⟨hanti, hdp⟩ := hdrop ((α₀ • ContinuousLinearMap.id ℝ (En n)).lipschitzWith
        |>.comp_absolutelyContinuousOnInterval hw_ac)
        (hwd.mono fun _ hr ↦ (hr.const_smul α₀).congr_deriv (map_smul ..).symm)
      have hva : V (x s₀, wSc s₀) ≤ b₂ := by
        simpa [wSc, α₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)] using
          (hbounds (x s₀) (hxD s₀ hs₀) (wSc s₀)).2
      have hnorm {t₁ C : ℝ} (ht₁ : t₁ ∈ Icc s₀ T₁) (hC : 0 ≤ C)
          (hVle : V (x t₁, wSc t₁) ≤ b₁ * C ^ p) : ‖w t₁‖ ≤ C * ‖w s₀‖ := by
        have hwSc_le : ‖wSc t₁‖ ≤ C := by
          have := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p)
            ((mul_le_mul_iff_right₀ hb₁).mp ((hbounds (x t₁) (hxD t₁ ⟨hs₀.1.trans ht₁.1,
              ht₁.2⟩) (wSc t₁)).1.trans hVle)) (one_div_pos.mpr hp_pos).le
          rwa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hC,
            mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at this
        have hα_pos : 0 < α₀ := inv_pos.mpr (norm_pos_iff.mpr hw0)
        rw [← mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hw0) ‖w t₁‖, mul_comm C]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa [wSc, α₀, norm_smul, abs_of_pos hα_pos] using hwSc_le
      exact ⟨fun t₁ ht₁ ↦ hnorm ht₁ (by positivity) (by
          rw [← Real.rpow_mul (div_pos hb₂ hb₁).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
            mul_div_cancel₀ _ hb₁.ne']
          exact (hanti hs₀ ⟨hs₀.1.trans ht₁.1, ht₁.2⟩ ht₁.1).trans hva),
        fun t₁ ht₁ hdur ↦ hnorm ht₁ (by norm_num) (by
          rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow, mul_one_div]
          exact hdp s₀ t₁ hs₀.1 ht₁.1 ht₁.2 hva hdur)⟩
  have hsteps (k : ℕ) (hk : t₀ + (k : ℝ) * Tstar ≤ T₁) :
      ‖w (t₀ + (k : ℝ) * Tstar)‖ ≤ (1 / 2 : ℝ) ^ k * ‖w t₀‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : t₀ + (k : ℝ) * Tstar ≤ T₁ := by push_cast at hk; nlinarith [hTstar]
      calc ‖w (t₀ + ((k + 1 : ℕ) : ℝ) * Tstar)‖ ≤ (1 / 2 : ℝ) * ‖w (t₀ + (k : ℝ) * Tstar)‖ :=
            (hrescale _ ⟨by nlinarith [hTstar], hk_le⟩).2 _
              ⟨by push_cast; nlinarith [hTstar], hk⟩ (by push_cast; linarith)
        _ ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖w t₀‖ := by rw [pow_succ']; nlinarith [ih hk_le]
  let k : ℕ := ⌊(t - t₀) / Tstar⌋₊; let a := t₀ + (k : ℝ) * Tstar
  have ha_le_t : a ≤ t := by
    linarith [(le_div_iff₀ hTstar).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hTstar.le))]
  have hexp : (1 / 2 : ℝ) ^ k ≤ 2 * Real.exp (-c * (t - t₀)) := by
    have h1 : (1 / 2 : ℝ) ^ k = 2 * Real.exp (-(((k : ℝ) + 1) * Real.log 2)) := by
      rw [show (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) by rw [pow_succ']; ring,
        show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div], ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have h2 : c * (t - t₀) ≤ ((k : ℝ) + 1) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hTstar).mp
        (Nat.lt_floor_add_one ((t - t₀) / Tstar)).le)
        (div_pos (Real.log_pos one_lt_two) hTstar).le
      linarith [(by rw [mul_comm ((k : ℝ) + 1) Tstar, ← mul_assoc, div_mul_cancel₀ _ hTstar.ne',
        mul_comm] : c * (((k : ℝ) + 1) * Tstar) = ((k : ℝ) + 1) * Real.log 2)]
    rw [h1]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
  calc ‖w t‖ ≤ (b₂ / b₁) ^ (1 / p) * ‖w a‖ :=
        (hrescale a ⟨by dsimp [a]; nlinarith [hTstar], ha_le_t.trans ht.2⟩).1 t ⟨ha_le_t, ht.2⟩
    _ ≤ (b₂ / b₁) ^ (1 / p) * ((1 / 2 : ℝ) ^ k * ‖w t₀‖) :=
        mul_le_mul_of_nonneg_left (hsteps k (ha_le_t.trans ht.2)) (by positivity)
    _ ≤ (b₂ / b₁) ^ (1 / p) * ((2 * Real.exp (-c * (t - t₀))) * ‖w t₀‖) := by gcongr
    _ = K * Real.exp (-c * (t - t₀)) * ‖w t₀‖ := by dsimp [K]; ring

end VariationalExpDecay

/-! ### 4. Carathéodory Uniqueness, Differentiable Dependence, and Exponential IAS -/

section IncrementalAsymptoticStability

private lemma memLp_top_ae_bound {m : ℕ} {u : ℝ → Fin m → ℝ}
    (hu : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ‖u t‖ ≤ C :=
  let ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
    (by simpa [eLpNorm_exponent_top hu.aestronglyMeasurable] using hu.eLpNorm_lt_top)
  ⟨C, C.coe_nonneg, hC⟩

private lemma linearComb_compact_bound {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D K : Set (En n)} {φ₀ : En n → F} {φ : Fin m → En n → F}
    {u : ℝ → Fin m → ℝ} (hK : IsCompact K) (hKD : K ⊆ D) (hφ₀ : ContinuousOn φ₀ D)
    (hφ : ∀ j, ContinuousOn (φ j) D) (hu : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    ∃ B ≥ (0 : ℝ), ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ∀ y ∈ K, ‖φ₀ y + ∑ j : Fin m, u t j • φ j y‖ ≤ B := by
  obtain ⟨Cu, hCu, hCu_ae⟩ := memLp_top_ae_bound hu
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hφ₀.mono hKD)
  choose B hB using fun j ↦ hK.exists_bound_of_continuousOn ((hφ j).mono hKD)
  refine ⟨max B₀ 0 + ∑ j : Fin m, Cu * max (B j) 0, by positivity, ?_⟩
  filter_upwards [hCu_ae] with t htu y hy
  refine (norm_add_le _ _).trans (add_le_add ((hB₀ y hy).trans (le_max_left _ _))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (u t) j)).trans htu)
    ((hB j y hy).trans (le_max_left _ _)) (norm_nonneg _) hCu

private lemma linearComb_compact_lip {n m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {D K : Set (En n)} {φ₀ : En n → F} {φ : Fin m → En n → F}
    {u : ℝ → Fin m → ℝ} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hφ₀ : ContDiffOn ℝ 1 φ₀ D) (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) D)
    (hu : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    ∃ L ≥ (0 : ℝ), ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ x ∈ K, ∀ y ∈ K,
      ‖(φ₀ x + ∑ j : Fin m, u t j • φ j x) - (φ₀ y + ∑ j : Fin m, u t j • φ j y)‖ ≤
        L * ‖x - y‖ := by
  have hlip {ψ : En n → F} (hψ : ContDiffOn ℝ 1 ψ D) : ∃ L : ℝ≥0, LipschitzOnWith L ψ K :=
    (LocallyLipschitzOn.mono (fun x hx ↦ let ⟨L, U, hU, h⟩ :=
      (hψ.contDiffAt (hD.mem_nhds hx)).exists_lipschitzOnWith;
      ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, h⟩) hKD).exists_lipschitzOnWith_of_compact hK
  obtain ⟨Cu, hCu, hCu_ae⟩ := memLp_top_ae_bound hu
  obtain ⟨L₀, hL₀⟩ := hlip hφ₀; choose L hL using fun j ↦ hlip (hφ j)
  refine ⟨(L₀ : ℝ) + ∑ j : Fin m, Cu * (L j : ℝ), by positivity, ?_⟩
  filter_upwards [hCu_ae] with t htu x hx y hy
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add (by simpa [dist_eq_norm] using hL₀.norm_sub_le hx hy)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)))
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (u t) j)).trans htu)
    (by simpa [dist_eq_norm] using (hL j).norm_sub_le hx hy) (norm_nonneg _) hCu

private lemma sol_mem_D {n m : ℕ} {D : Set (En n)} {U : Set (Fin m → ℝ)} {f₀ : En n → En n}
    {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ} {t₀ t : ℝ} {x : ℝ → En n}
    (hx : IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x) (ht : t₀ ≤ t) : x t ∈ D :=
  ((isCaratheodoryControlSolutionFrom_iff ..).mp hx).1 t ht

private lemma fderiv_caf_eq {n m : ℕ} {D : Set (En n)} {f₀ : En n → En n}
    {g : Fin m → En n → En n} (hD : IsOpen D) (hf₀ : ContDiffOn ℝ 1 f₀ D)
    (hg : ∀ j, ContDiffOn ℝ 1 (g j) D) (u₀ : Fin m → ℝ) {y : En n} (hy : y ∈ D) :
    fderiv ℝ (ODE.controlAffineField f₀ g u₀) y =
      fderiv ℝ f₀ y + ∑ j : Fin m, u₀ j • fderiv ℝ (g j) y :=
  fderiv_controlAffineField ((hf₀.contDiffAt (hD.mem_nhds hy)).differentiableAt one_ne_zero)
    (fun j ↦ ((hg j).contDiffAt (hD.mem_nhds hy)).differentiableAt one_ne_zero) u₀

private lemma controlAffineField_compact_bounds {n m : ℕ} {D K : Set (En n)} {f₀ : En n → En n}
    {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ} (hD : IsOpen D) (hK : IsCompact K)
    (hKD : K ⊆ D) (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ)))) :
    (∃ B₀ ≥ (0 : ℝ), ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ∀ y ∈ K, ‖ODE.controlAffineField f₀ g (u t) y‖ ≤ B₀) ∧
    (∃ L₁ ≥ (0 : ℝ), ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∀ x ∈ K, ∀ y ∈ K,
      ‖ODE.controlAffineField f₀ g (u t) x - ODE.controlAffineField f₀ g (u t) y‖ ≤ L₁ * ‖x - y‖) ∧
    (∃ M₂ ≥ (0 : ℝ), ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ∀ y ∈ K, ‖fderiv ℝ (ODE.controlAffineField f₀ g (u t)) y‖ ≤ M₂) :=
  let ⟨B₀, hB₀_nn, hB₀⟩ :=
    linearComb_compact_bound hK hKD hf₀.continuousOn (fun j ↦ (hg j).continuousOn) hu
  let ⟨L₁, hL₁_nn, hL₁⟩ := linearComb_compact_lip hD hK hKD hf₀ hg hu
  let ⟨M₂, hM₂_nn, hM₂⟩ := linearComb_compact_bound hK hKD
    (hf₀.continuousOn_fderiv_of_isOpen hD le_rfl)
    (fun j ↦ (hg j).continuousOn_fderiv_of_isOpen hD le_rfl) hu
  ⟨⟨B₀, hB₀_nn, hB₀⟩, ⟨L₁, hL₁_nn, hL₁⟩, ⟨M₂, hM₂_nn, hM₂.mono fun t ht y hy ↦ by
    rw [fderiv_caf_eq hD hf₀ hg (u t) (hKD hy)]; exact ht y hy⟩⟩

private lemma integrableOn_controlAffineField_Icc {n m : ℕ} {D : Set (En n)} {f₀ : En n → En n}
    {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ} {y : ℝ → En n} {a b : ℝ} (hD : IsOpen D)
    (ha : 0 ≤ a) (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hyc : ContinuousOn y (Icc a b)) (hyD : ∀ t ∈ Icc a b, y t ∈ D) :
    IntegrableOn (fun t ↦ ODE.controlAffineField f₀ g (u t) (y t)) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun _ h ↦ ha.trans h.1
  have hmeas : AEStronglyMeasurable (fun t ↦ ODE.controlAffineField f₀ g (u t) (y t))
      (volume.restrict (Icc a b)) := by
    simp_rw [ODE.controlAffineField_apply]
    exact ((hf₀.continuousOn.comp hyc hyD).aestronglyMeasurable measurableSet_Icc).add
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((continuous_apply j).comp_aestronglyMeasurable (hu.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsub le_rfl))).smul
          (((hg j).continuousOn.comp hyc hyD).aestronglyMeasurable measurableSet_Icc))
  obtain ⟨⟨B₀, _, hB₀⟩, _, _⟩ := controlAffineField_compact_bounds hD
    (isCompact_Icc.image_of_continuousOn hyc) (image_subset_iff.mpr hyD) hf₀ hg hu
  refine (integrableOn_const (C := B₀) (hs := isCompact_Icc.measure_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae_restrict_of_subset hsub hB₀]
    with t ht hbt; exact hbt (y t) (mem_image_of_mem y ht)

private lemma caratheodory_eq_add_intervalIntegral_Icc {n m : ℕ} {D : Set (En n)}
    {U : Set (Fin m → ℝ)} {f₀ : En n → En n} {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ}
    {y : ℝ → En n} {t₀ b : ℝ} (hD : IsOpen D) (ht₀ : 0 ≤ t₀) (hb : t₀ ≤ b)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hy : IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ y) :
    ∀ t ∈ Icc t₀ b, y t = y t₀ + ∫ s in t₀..t, ODE.controlAffineField f₀ g (u s) (y s) :=
  have hyc := isCaratheodoryControlSolutionFrom_continuousOn hy hb
  have h := (isCaratheodoryControlSolutionFrom_iff ..).mp hy
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hb
    (integrableOn_controlAffineField_Icc hD ht₀ hf₀ hg hu hyc fun t ht ↦ h.1 t ht.1)).mp
    ⟨h.2.2.1 b hb, ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h.2.2.2⟩

private lemma gronwall_sol_diff_of_mem_compact {n m : ℕ} {D K : Set (En n)} {U : Set (Fin m → ℝ)}
    {f₀ : En n → En n} {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ} {t₀ T₁ b L₁ : ℝ}
    {φ₁ φ₂ : ℝ → En n} (hD : IsOpen D) (ht₀ : 0 ≤ t₀) (hb : b ∈ Icc t₀ T₁) (hL₁_nn : 0 ≤ L₁)
    (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hφ₁ : IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ φ₁)
    (hφ₂ : IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ φ₂)
    (hmem₁ : ∀ s ∈ Icc t₀ b, φ₁ s ∈ K) (hmem₂ : ∀ s ∈ Icc t₀ b, φ₂ s ∈ K)
    (hL₁ : ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), ∀ x ∈ K, ∀ y ∈ K,
      ‖ODE.controlAffineField f₀ g (u τ) x - ODE.controlAffineField f₀ g (u τ) y‖ ≤ L₁ * ‖x - y‖) :
    ∀ τ ∈ Icc t₀ b, ‖φ₁ τ - φ₂ τ‖ ≤ Real.exp (L₁ * (τ - t₀)) * ‖φ₁ t₀ - φ₂ t₀‖ := by
  have hc₁ := isCaratheodoryControlSolutionFrom_continuousOn hφ₁ hb.1
  have hc₂ := isCaratheodoryControlSolutionFrom_continuousOn hφ₂ hb.1
  have hi₁ := integrableOn_controlAffineField_Icc hD ht₀ hf₀ hg hu hc₁ fun _ h ↦ sol_mem_D hφ₁ h.1
  have hi₂ := integrableOn_controlAffineField_Icc hD ht₀ hf₀ hg hu hc₂ fun _ h ↦ sol_mem_D hφ₂ h.1
  refine fun τ hτ ↦ (ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := ‖φ₁ t₀ - φ₂ t₀‖)
    (hc₁.sub hc₂).norm (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hL₁_nn) (fun s hs ↦ ?_) τ hτ).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (τ - t₀), mul_comm])
  have hsub : Icc t₀ s ⊆ Icc t₀ b := Icc_subset_Icc_right hs.2
  dsimp only [Pi.sub_apply]
  rw [caratheodory_eq_add_intervalIntegral_Icc hD ht₀ hb.1 hf₀ hg hu hφ₁ s hs,
    caratheodory_eq_add_intervalIntegral_Icc hD ht₀ hb.1 hf₀ hg hu hφ₂ s hs, add_sub_add_comm,
    ← intervalIntegral.integral_sub ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      (hi₁.mono_set hsub)) ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hi₂.mono_set hsub))]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (intervalIntegral.norm_integral_le_of_norm_le
    hs.1 ?_ ((((continuousOn_const (c := L₁)).mul (hc₁.sub hc₂).norm).mono
      hsub).intervalIntegrable_of_Icc hs.1)))
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
    (ae_restrict_of_ae_restrict_of_subset (fun _ h ↦ ht₀.trans h.1) hL₁)] with ξ hξ hξs
  exact hξ ⟨hξs.1.le, (hξs.2.trans hs.2).trans hb.2⟩ _ (hmem₁ ξ ⟨hξs.1.le, hξs.2.trans hs.2⟩)
    _ (hmem₂ ξ ⟨hξs.1.le, hξs.2.trans hs.2⟩)

private lemma variational_caratheodoryLipschitzOn {n m : ℕ} {D : Set (En n)} {f₀ : En n → En n}
    {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ} {y q : ℝ → En n} {t₀ T₁ : ℝ} (hD : IsOpen D)
    (ht₀ : 0 ≤ t₀) (ht₀T₁ : t₀ ≤ T₁) (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ)))) (hyc : ContinuousOn y (Icc t₀ T₁))
    (hyD : ∀ τ ∈ Icc t₀ T₁, y τ ∈ D) (hq : IntegrableOn q (Icc t₀ T₁)) :
    ODE.IsCaratheodoryLipschitzOn
      (fun τ v ↦ fderiv ℝ (ODE.controlAffineField f₀ g (u τ)) (y τ) v + q τ) t₀ T₁
      (fun τ ↦ ‖fderiv ℝ (ODE.controlAffineField f₀ g (u τ)) (y τ)‖) := by
  let A τ := fderiv ℝ (ODE.controlAffineField f₀ g (u τ)) (y τ)
  have hsub : Icc t₀ T₁ ⊆ Ici (0 : ℝ) := fun _ h ↦ ht₀.trans h.1
  have hAm : AEStronglyMeasurable A (volume.restrict (Icc t₀ T₁)) :=
    ((((hf₀.continuousOn_fderiv_of_isOpen hD le_rfl).comp hyc hyD).aestronglyMeasurable
      measurableSet_Icc).add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((continuous_apply j).comp_aestronglyMeasurable (hu.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsub le_rfl))).smul ((((hg j).continuousOn_fderiv_of_isOpen hD
            le_rfl).comp hyc hyD).aestronglyMeasurable measurableSet_Icc))).congr
      ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦
        (fderiv_caf_eq hD hf₀ hg (u τ) (hyD τ hτ)).symm)
  obtain ⟨_, _, ⟨M₂, _, hM₂⟩⟩ := controlAffineField_compact_bounds hD
    (isCompact_Icc.image_of_continuousOn hyc) (image_subset_iff.mpr hyD) hf₀ hg hu
  refine ODE.isCaratheodoryLipschitzOn_linear ht₀T₁ hAm ((integrableOn_const (C := M₂)
    (hs := isCompact_Icc.measure_lt_top.ne)).mono' hAm.norm ?_) hq
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae_restrict_of_subset hsub hM₂]
    with τ hτ hbd; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd (y τ) (mem_image_of_mem y hτ)

private lemma variational_caratheodoryLipschitzOn_zero {n m : ℕ} {D : Set (En n)} {f₀ : En n → En n}
    {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ} {y : ℝ → En n} {t₀ T₁ : ℝ} (hD : IsOpen D)
    (ht₀ : 0 ≤ t₀) (ht₀T₁ : t₀ ≤ T₁) (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ)))) (hyc : ContinuousOn y (Icc t₀ T₁))
    (hyD : ∀ τ ∈ Icc t₀ T₁, y τ ∈ D) :
    ODE.IsCaratheodoryLipschitzOn (fun τ v ↦ fderiv ℝ (ODE.controlAffineField f₀ g (u τ)) (y τ) v)
      t₀ T₁ (fun τ ↦ ‖fderiv ℝ (ODE.controlAffineField f₀ g (u τ)) (y τ)‖) := by
  have h := variational_caratheodoryLipschitzOn hD ht₀ ht₀T₁ hf₀ hg hu hyc hyD
    (integrableOn_zero (μ := volume))
  rw [ODE.isCaratheodoryLipschitzOn_iff] at h ⊢; simpa only [add_zero] using h

private lemma ias_var_deriv_and_cont {n m : ℕ} {D : Set (En n)} {U : Set (Fin m → ℝ)}
    {f₀ : En n → En n} {g : Fin m → En n → En n} {u : ℝ → Fin m → ℝ} {t₀ T₁ s₀ : ℝ}
    {γ : ℝ → En n} {φ w : ℝ → ℝ → En n} (hD : IsOpen D) (ht₀ : 0 ≤ t₀) (ht₀T₁ : t₀ ≤ T₁)
    (hf₀ : ContDiffOn ℝ 2 f₀ D) (hg : ∀ j, ContDiffOn ℝ 2 (g j) D)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ)))) (hγ : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) 1))
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hφ_sol : ∀ s ∈ Icc (0 : ℝ) 1, IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ (φ s))
    (hφ_init : ∀ s ∈ Icc (0 : ℝ) 1, φ s t₀ = γ s)
    (hw_cont : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousOn (w s) (Icc t₀ T₁))
    (hw_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc t₀ T₁, w s τ = derivWithin γ (Icc 0 1) s +
      ∫ ξ in t₀..τ, fderiv ℝ (ODE.controlAffineField f₀ g (u ξ)) (φ s ξ) (w s ξ)) :
    HasDerivWithinAt (fun s ↦ φ s T₁) (w s₀ T₁) (Icc 0 1) s₀ ∧
      ContinuousWithinAt (fun s ↦ w s T₁) (Icc 0 1) s₀ := by
  have hf₀_1 := hf₀.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hg_1 j := (hg j).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  let F ξ := ODE.controlAffineField f₀ g (u ξ); let DF ξ y := fderiv ℝ (F ξ) y
  let φ₀ := φ s₀; have hφ₀ := hφ_sol s₀ hs₀
  have hφ₀c := isCaratheodoryControlSolutionFrom_continuousOn hφ₀ ht₀T₁
  have hS₀ : IsCompact (φ₀ '' Icc t₀ T₁) := isCompact_Icc.image_of_continuousOn hφ₀c
  obtain ⟨r, hr, hK_sub⟩ := hS₀.exists_cthickening_subset_open hD
    (image_subset_iff.mpr fun _ hτ ↦ sol_mem_D hφ₀ hτ.1)
  let K := Metric.cthickening r (φ₀ '' Icc t₀ T₁)
  obtain ⟨_, ⟨L₁, hL₁_nn, hL₁⟩, ⟨M₂, _, hM₂⟩⟩ :=
    controlAffineField_compact_bounds hD hS₀.cthickening hK_sub hf₀_1 hg_1 hu_lp
  obtain ⟨L₂, hL₂_nn, hL₂_raw⟩ := linearComb_compact_lip hD hS₀.cthickening hK_sub
    (hf₀.fderiv_of_isOpen hD (by norm_num)) (fun j ↦ (hg j).fderiv_of_isOpen hD (by norm_num)) hu_lp
  have hsub_Ici : Icc t₀ T₁ ⊆ Ici (0 : ℝ) := fun _ h ↦ ht₀.trans h.1
  have hL₂ : ∀ᵐ ξ ∂volume.restrict (Icc t₀ T₁), ∀ x ∈ K, ∀ y ∈ K,
      ‖DF ξ x - DF ξ y‖ ≤ L₂ * ‖x - y‖ :=
    (ae_restrict_of_ae_restrict_of_subset hsub_Ici hL₂_raw).mono fun ξ h x hx y hy ↦ by
      dsimp only [DF, F]; rw [fderiv_caf_eq hD hf₀_1 hg_1 _ (hK_sub hx),
        fderiv_caf_eq hD hf₀_1 hg_1 _ (hK_sub hy)]; exact h x hx y hy
  have hball τ (hτ : τ ∈ Icc t₀ T₁) : Metric.closedBall (φ₀ τ) r ⊆ K := fun _ hy ↦
    Metric.mem_cthickening_of_dist_le _ (φ₀ τ) r _ ⟨τ, hτ, rfl⟩ (Metric.mem_closedBall.mp hy)
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw_cont s₀ hs₀)
  let Cexp := Real.exp (L₁ * (T₁ - t₀)); let Mex := Real.exp (M₂ * (T₁ - t₀)); let Wb := max W₀ 0
  have hlin_op := variational_caratheodoryLipschitzOn_zero hD ht₀ ht₀T₁ hf₀_1 hg_1 hu_lp hφ₀c
    fun _ h ↦ sol_mem_D hφ₀ h.1
  have hint₀ := integrableOn_controlAffineField_Icc hD ht₀ hf₀_1 hg_1 hu_lp hφ₀c
    fun _ h ↦ sol_mem_D hφ₀ h.1
  have heq₀ := caratheodory_eq_add_intervalIntegral_Icc hD ht₀ ht₀T₁ hf₀_1 hg_1 hu_lp hφ₀
  let q₀ ξ := F ξ (φ₀ ξ) - DF ξ (φ₀ ξ) (φ₀ ξ)
  have hlin_aff := variational_caratheodoryLipschitzOn hD ht₀ ht₀T₁ hf₀_1 hg_1 hu_lp hφ₀c
    (fun _ h ↦ sol_mem_D hφ₀ h.1) (hint₀.sub (hlin_op.integrableOn_comp hφ₀c))
  have hw0_eq {s} (hs : s ∈ Icc (0 : ℝ) 1) : w s t₀ = derivWithin γ (Icc 0 1) s := by
    simpa using hw_eq s hs t₀ ⟨le_rfl, ht₀T₁⟩
  have hw_eq' {s} (hs : s ∈ Icc (0 : ℝ) 1) τ (hτ : τ ∈ Icc t₀ T₁) :
      w s τ = w s t₀ + ∫ ξ in t₀..τ, DF ξ (φ s ξ) (w s ξ) := by rw [hw0_eq hs, hw_eq s hs τ hτ]
  have hexp_le {y : ℝ → En n} (hy_int : IntegrableOn (fun ξ ↦ ‖DF ξ (y ξ)‖) (Icc t₀ T₁))
      (hyK : ∀ ξ ∈ Icc t₀ T₁, y ξ ∈ K) : Real.exp (∫ ξ in t₀..T₁, ‖DF ξ (y ξ)‖) ≤ Mex :=
    Real.exp_le_exp.mpr ((intervalIntegral.integral_mono_ae_restrict ht₀T₁
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T₁).mpr hy_int) intervalIntegrable_const
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae_restrict_of_subset hsub_Ici hM₂] with ξ hξ hM
        exact hM (y ξ) (hyK ξ hξ))).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]))
  have htube {s} (hs : s ∈ Icc (0 : ℝ) 1) (hsmall : Cexp * ‖γ s - γ s₀‖ < r) :
      ∀ τ ∈ Icc t₀ T₁, ‖φ s τ - φ₀ τ‖ ≤ Cexp * ‖γ s - γ s₀‖ ∧
        dist (φ s τ) (φ₀ τ) ≤ r ∧ φ s τ ∈ K := by
    have hgr b (hb : b ∈ Icc t₀ T₁) (hsb : ∀ ξ ∈ Icc t₀ b, ‖φ s ξ - φ₀ ξ‖ ≤ r) :=
      gronwall_sol_diff_of_mem_compact hD ht₀ hb hL₁_nn hf₀_1 hg_1 hu_lp (hφ_sol s hs) hφ₀
        (fun ξ h ↦ hball ξ ⟨h.1, h.2.trans hb.2⟩ (Metric.mem_closedBall.mpr
          (by rw [dist_eq_norm]; exact hsb ξ h)))
        (fun ξ h ↦ hball ξ ⟨h.1, h.2.trans hb.2⟩ (Metric.mem_closedBall_self hr.le)) hL₁
    have hstay τ (hτ : τ ∈ Icc t₀ T₁) : ‖φ s τ - φ₀ τ‖ < r := by_contra fun hnot ↦ by
      push Not at hnot
      let Φ ξ := ‖φ s ξ - φ₀ ξ‖; let A := {ξ ∈ Icc t₀ τ | r ≤ Φ ξ}; let ts := sInf A
      have hΦc : ContinuousOn Φ (Icc t₀ τ) := (((isCaratheodoryControlSolutionFrom_continuousOn
        (hφ_sol s hs) ht₀T₁).sub hφ₀c).norm).mono (Icc_subset_Icc_right hτ.2)
      have hm : ts ∈ A := (hΦc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨τ, ⟨hτ.1, le_rfl⟩, hnot⟩ ⟨t₀, fun _ h ↦ h.1.1⟩
      have hpos : t₀ < ts := lt_of_le_of_ne hm.1.1 fun h ↦ by
        have := Real.one_le_exp (mul_nonneg hL₁_nn (sub_nonneg.mpr ht₀T₁))
        have h0 : Φ t₀ < r := by
          dsimp [Φ, φ₀]; rw [hφ_init s hs, hφ_init s₀ hs₀]; nlinarith [norm_nonneg (γ s - γ s₀)]
        linarith [h ▸ hm.2]
      have hbef ξ (hξ : ξ ∈ Ico t₀ ts) : Φ ξ < r := by_contra fun hn ↦ not_le_of_gt hξ.2
        (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ ⟨⟨hξ.1, hξ.2.le.trans hm.1.2⟩, not_lt.mp hn⟩)
      have : (𝓝[Ico t₀ ts] ts).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
      have hteq : Φ ts = r := le_antisymm (le_of_tendsto ((hΦc ts hm.1).mono fun ξ
        (hξ : ξ ∈ Ico t₀ ts) ↦ ⟨hξ.1, hξ.2.le.trans hm.1.2⟩) (eventually_nhdsWithin_of_forall
          fun ξ hξ ↦ (hbef ξ hξ).le)) hm.2
      have hlt := hgr ts ⟨hm.1.1, hm.1.2.trans hτ.2⟩ (fun ξ hξ ↦ (eq_or_lt_of_le hξ.2).elim
        (fun h ↦ h ▸ hteq.le) fun h ↦ (hbef ξ ⟨hξ.1, h⟩).le) ts ⟨hm.1.1, le_rfl⟩
      rw [hφ_init s hs, hφ_init s₀ hs₀] at hlt
      linarith [(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hm.1.2.trans hτ.2) t₀) hL₁_nn)) (norm_nonneg _)).trans_lt
        (by simpa [φ₀, hφ_init s hs, hφ_init s₀ hs₀] using hsmall)]
    exact fun τ hτ ↦ ⟨(hgr T₁ ⟨ht₀T₁, le_rfl⟩ (fun ξ hξ ↦ (hstay ξ hξ).le) τ hτ).trans (by
      rw [hφ_init s hs, hφ_init s₀ hs₀]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 t₀) hL₁_nn)) (norm_nonneg _)),
      by rw [dist_eq_norm]; exact (hstay τ hτ).le,
      hball τ hτ (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hstay τ hτ).le))⟩
  have hdiff_bound s (hs : s ∈ Icc (0 : ℝ) 1) (hsmall : Cexp * ‖γ s - γ s₀‖ < r) :
      ‖φ s T₁ - φ₀ T₁ - (s - s₀) • w s₀ T₁‖ ≤
        (‖γ s - γ s₀ - (s - s₀) • derivWithin γ (Icc 0 1) s₀‖ +
          (T₁ - t₀) * (L₂ * (Cexp * ‖γ s - γ s₀‖) ^ 2)) * Mex ∧
      ‖w s T₁ - w s₀ T₁‖ ≤ (‖derivWithin γ (Icc 0 1) s - derivWithin γ (Icc 0 1) s₀‖ +
          (T₁ - t₀) * (L₂ * (Cexp * ‖γ s - γ s₀‖) * Wb)) * Mex := by
    have ht := htube hs hsmall; have hφc := isCaratheodoryControlSolutionFrom_continuousOn
      (hφ_sol s hs) ht₀T₁
    have hint := integrableOn_controlAffineField_Icc hD ht₀ hf₀_1 hg_1 hu_lp hφc
      fun _ h ↦ sol_mem_D (hφ_sol s hs) h.1
    have heq := caratheodory_eq_add_intervalIntegral_Icc hD ht₀ ht₀T₁ hf₀_1 hg_1 hu_lp (hφ_sol s hs)
    have hlin_s := variational_caratheodoryLipschitzOn_zero hD ht₀ ht₀T₁ hf₀_1 hg_1 hu_lp hφc
      fun _ h ↦ sol_mem_D (hφ_sol s hs) h.1
    let x₁ τ := φ₀ τ + (s - s₀) • w s₀ τ
    have hx₁c : ContinuousOn x₁ (Icc t₀ T₁) :=
      hφ₀c.add ((continuousOn_const (c := s - s₀)).smul (hw_cont s₀ hs₀))
    have hx₁_eq τ (hτ : τ ∈ Icc t₀ T₁) :
        x₁ τ = x₁ t₀ + ∫ ξ in t₀..τ, (DF ξ (φ₀ ξ) (x₁ ξ) + q₀ ξ) := by
      have hsub : Icc t₀ τ ⊆ Icc t₀ T₁ := Icc_subset_Icc_right hτ.2
      have hi₀ : IntervalIntegrable (fun ξ ↦ F ξ (φ₀ ξ)) volume t₀ τ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr (hint₀.mono_set hsub)
      have hiw : IntervalIntegrable (fun ξ ↦ (s - s₀) • DF ξ (φ₀ ξ) (w s₀ ξ)) volume t₀ τ :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
          ((hlin_op.integrableOn_comp (hw_cont s₀ hs₀)).mono_set hsub)).smul (s - s₀)
      rw [show (fun ξ ↦ DF ξ (φ₀ ξ) (x₁ ξ) + q₀ ξ) = fun ξ ↦ F ξ (φ₀ ξ) +
          (s - s₀) • DF ξ (φ₀ ξ) (w s₀ ξ) from funext fun ξ ↦ by
            dsimp [x₁, q₀, F, DF]; rw [map_add, map_smul]; abel,
        intervalIntegral.integral_add hi₀ hiw, intervalIntegral.integral_smul]
      dsimp only [x₁, φ₀]; rw [heq₀ τ hτ, hw_eq' hs₀ τ hτ, smul_add]; abel
    refine ⟨?_, ?_⟩
    · have hR_int : ∫ ξ in t₀..T₁, ‖(DF ξ (φ₀ ξ) (φ s ξ) + q₀ ξ) - F ξ (φ s ξ)‖ ≤
          (T₁ - t₀) * (L₂ * (Cexp * ‖γ s - γ s₀‖) ^ 2) := by
        refine (intervalIntegral.integral_mono_ae_restrict ht₀T₁
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T₁).mpr
            ((hlin_aff.integrableOn_comp hφc).sub hint).norm) intervalIntegrable_const ?_).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul])
        filter_upwards [ae_restrict_mem measurableSet_Icc, hL₂] with ξ hξ hL
        have hBK : Metric.closedBall (φ₀ ξ) ‖φ s ξ - φ₀ ξ‖ ⊆ K :=
          (Metric.closedBall_subset_closedBall (by simpa [dist_eq_norm] using (ht ξ hξ).2.1)).trans
            (hball ξ hξ)
        have htay := (convex_closedBall (φ₀ ξ) ‖φ s ξ - φ₀ ξ‖).norm_image_sub_le_of_norm_fderiv_le'
          (fun x hx ↦ differentiableAt_controlAffineField
            ((hf₀_1.contDiffAt (hD.mem_nhds (hK_sub (hBK hx)))).differentiableAt one_ne_zero)
            (fun j ↦ ((hg_1 j).contDiffAt (hD.mem_nhds (hK_sub (hBK hx)))).differentiableAt
              one_ne_zero) (u ξ))
          (fun x hx ↦ (hL x (hBK hx) (φ₀ ξ) (hBK (Metric.mem_closedBall_self
            (norm_nonneg _)))).trans (mul_le_mul_of_nonneg_left
            (by simpa [dist_eq_norm] using hx) hL₂_nn))
          (Metric.mem_closedBall_self (norm_nonneg _))
          (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
        dsimp only [Pi.sub_apply]
        rw [show (DF ξ (φ₀ ξ) (φ s ξ) + q₀ ξ) - F ξ (φ s ξ) = -(F ξ (φ s ξ) - F ξ (φ₀ ξ) -
            DF ξ (φ₀ ξ) (φ s ξ - φ₀ ξ)) from by dsimp [q₀]; rw [map_sub]; abel, norm_neg]
        rw [mul_assoc, ← sq] at htay
        exact htay.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (ht ξ hξ).1 2) hL₂_nn)
      have h1 : ‖φ s T₁ - φ₀ T₁ - (s - s₀) • w s₀ T₁‖ = ‖x₁ T₁ - φ s T₁‖ := by
        rw [norm_sub_rev]; congr 1; dsimp [x₁]; abel
      have h2 : ‖x₁ t₀ - φ s t₀‖ = ‖γ s - γ s₀ - (s - s₀) • derivWithin γ (Icc 0 1) s₀‖ := by
        rw [norm_sub_rev]; congr 1; dsimp [x₁, φ₀]; rw [hφ_init s hs, hφ_init s₀ hs₀, hw0_eq hs₀]
        abel
      exact h1 ▸ (ODE.norm_sub_le_of_eq_add_intervalIntegral hlin_aff hx₁c hφc hint hx₁_eq heq T₁
        ⟨ht₀T₁, le_rfl⟩).trans (mul_le_mul (h2 ▸ add_le_add le_rfl hR_int)
          (hexp_le hlin_aff.integrableOn_bound fun ξ hξ ↦
            hball ξ hξ (Metric.mem_closedBall_self hr.le)) (Real.exp_pos _).le (by positivity))
    · have hw_int : ∫ ξ in t₀..T₁, ‖DF ξ (φ s ξ) (w s₀ ξ) - DF ξ (φ₀ ξ) (w s₀ ξ)‖ ≤
          (T₁ - t₀) * (L₂ * (Cexp * ‖γ s - γ s₀‖) * Wb) := by
        refine (intervalIntegral.integral_mono_ae_restrict ht₀T₁
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T₁).mpr
            ((hlin_s.integrableOn_comp (hw_cont s₀ hs₀)).sub
              (hlin_op.integrableOn_comp (hw_cont s₀ hs₀))).norm) intervalIntegrable_const
          ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
        filter_upwards [ae_restrict_mem measurableSet_Icc, hL₂] with ξ hξ hL
        dsimp only [Pi.sub_apply]; rw [← sub_apply]
        exact ((DF ξ (φ s ξ) - DF ξ (φ₀ ξ)).le_opNorm (w s₀ ξ) |>.trans (mul_le_mul
          (hL (φ s ξ) (ht ξ hξ).2.2 (φ₀ ξ) (hball ξ hξ (Metric.mem_closedBall_self hr.le)))
          ((hW₀ ξ hξ).trans (le_max_left W₀ 0)) (norm_nonneg _)
          (mul_nonneg hL₂_nn (norm_nonneg _)))).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ht ξ hξ).1 hL₂_nn) (by positivity))
      exact (ODE.norm_sub_le_of_eq_add_intervalIntegral hlin_s (hw_cont s hs) (hw_cont s₀ hs₀)
        (hlin_op.integrableOn_comp (hw_cont s₀ hs₀)) (hw_eq' hs) (hw_eq' hs₀) T₁
        ⟨ht₀T₁, le_rfl⟩).trans (mul_le_mul (by
          rw [hw0_eq hs, hw0_eq hs₀]; exact add_le_add le_rfl hw_int)
          (hexp_le hlin_s.integrableOn_bound fun ξ hξ ↦ (ht ξ hξ).2.2)
          (Real.exp_pos _).le (by positivity))
  have hγd := hγ.differentiableOn one_ne_zero s₀ hs₀
  have hsmall_ev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] s₀, Cexp * ‖γ s - γ s₀‖ < r :=
    (continuousWithinAt_const.mul ((hγ.continuousOn s₀ hs₀).sub
      continuousWithinAt_const).norm).tendsto.eventually
      (Iio_mem_nhds (by simpa [sub_self] using hr))
  refine ⟨?_, ?_⟩
  · rw [hasDerivWithinAt_iff_isLittleO]
    have h1 := Asymptotics.isLittleO_norm_left.mpr
      (hasDerivWithinAt_iff_isLittleO.mp hγd.hasDerivWithinAt)
    have h2 := ((((Asymptotics.isBigO_norm_left.mpr hγd.isBigO_sub).const_mul_left Cexp).pow
      2).trans_isLittleO ((Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto
        (sub_self s₀ ▸ (continuousWithinAt_id.sub continuousWithinAt_const)))).const_mul_left
      L₂ |>.const_mul_left (T₁ - t₀)
    refine (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩).trans_isLittleO
      (by simpa only [mul_comm Mex] using (h1.add h2).const_mul_left Mex)
    filter_upwards [self_mem_nhdsWithin, hsmall_ev] with s hs hsm
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _)
      (mul_nonneg (sub_nonneg.mpr ht₀T₁) (mul_nonneg hL₂_nn (sq_nonneg _)))) (Real.exp_pos _).le)]
    exact (hdiff_bound s hs hsm).1
  · rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hγ_dcont := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp hγ).2
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (by
      filter_upwards [self_mem_nhdsWithin, hsmall_ev] with s hs hsm; exact (hdiff_bound s hs hsm).2)
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hγ_dcont s₀ hs₀)).add
        ((((tendsto_iff_norm_sub_tendsto_zero.mp (hγ.continuousOn s₀ hs₀)).const_mul
          Cexp).const_mul L₂).mul_const Wb |>.const_mul (T₁ - t₀))).mul_const Mex)

/-- **Uniqueness of Carathéodory control-affine solutions on open domains**:
if `f₀, g_j ∈ C¹(D)` (`D` open) and `u ∈ L^∞([0, ∞))`, then two Carathéodory solutions in `D`
agreeing at `t₀ ≥ 0` coincide on `[t₀, ∞)`. -/
theorem caratheodory_sol_unique_on_open {n m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {t₀ : ℝ} {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hD : IsOpen D) (hf₀ : ContDiffOn ℝ 1 f₀ D) (hg : ∀ j, ContDiffOn ℝ 1 (g j) D)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ)))) (ht₀ : 0 ≤ t₀)
    (hx₁ : IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x₁)
    (hx₂ : IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x₂) (hinit : x₁ t₀ = x₂ t₀) :
    ∀ t ≥ t₀, x₁ t = x₂ t := fun T hT ↦ by
  have hc₁ := isCaratheodoryControlSolutionFrom_continuousOn hx₁ hT
  have hc₂ := isCaratheodoryControlSolutionFrom_continuousOn hx₂ hT
  obtain ⟨_, ⟨L₁, hL₁_nn, hL₁⟩, _⟩ := controlAffineField_compact_bounds hD
    ((isCompact_Icc.image_of_continuousOn hc₁).union (isCompact_Icc.image_of_continuousOn hc₂))
    (union_subset (image_subset_iff.mpr fun _ h ↦ sol_mem_D hx₁ h.1)
      (image_subset_iff.mpr fun _ h ↦ sol_mem_D hx₂ h.1)) hf₀ hg hu_lp
  have hbd := gronwall_sol_diff_of_mem_compact hD ht₀ (right_mem_Icc.mpr hT) hL₁_nn hf₀ hg hu_lp
    hx₁ hx₂ (fun _ h ↦ Or.inl ⟨_, h, rfl⟩) (fun _ h ↦ Or.inr ⟨_, h, rfl⟩)
    hL₁ T (right_mem_Icc.mpr hT)
  rw [hinit, sub_self, norm_zero, mul_zero] at hbd; exact sub_eq_zero.mp (norm_le_zero_iff.mp hbd)

/-- **Theorem 2 exponential incremental contraction (`\eqref{IAS}`–`\eqref{IAS_conv}`)**:
on a connected open set `D` that is forward invariant for `\eqref{sys_discontinuous}` with
`f₀, g_j ∈ C²(D)`, `u ∈ L^∞([0, ∞))`, and a `C¹` Finsler–Lyapunov pair `(V, θ)` satisfying
`\eqref{Vfun}` and `\eqref{Vdot}`, the flow is exponentially incrementally contracting in
`pathMetric D`. -/
theorem thm2_ias_exp_contraction {n m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : ℝ → ℝ} {b₁ b₂ p : ℝ}
    (hD : IsOpen D) (hD_conn : IsConnected D) (hinv : IsForwardInvariantControl D U f₀ g u)
    (hf₀ : ContDiffOn ℝ 2 f₀ D) (hg : ∀ j, ContDiffOn ℝ 2 (g j) D)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hV_cd : ContDiffOn ℝ 1 V (D ×ˢ univ)) (hV_fl : IsFinslerLyapunov D V b₁ b₂ p)
    (hV_dec : IsFinslerLyapunovControlDecay D V f₀ g u θ) :
    ∃ K > 0, ∃ c > 0, ∀ t₀ ≥ 0, ∀ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n),
      IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x₁ →
      IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ x₂ →
      ∀ t ≥ t₀,
        ‖x₁ t - x₂ t‖ ≤ pathMetric D (x₁ t) (x₂ t) ∧
          pathMetric D (x₁ t) (x₂ t) ≤
            K * Real.exp (-c * (t - t₀)) * pathMetric D (x₁ t₀) (x₂ t₀) := by
  have hf₀_1 := hf₀.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hg_1 j := (hg j).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  obtain ⟨hK_pos, hc_pos, hvar_exp⟩ :=
    variational_exp_decay_of_finslerLyapunov hD hf₀_1 hg_1 hV_cd hV_fl hV_dec
  let K := 2 * (b₂ / b₁) ^ (1 / p); let c := Real.log 2 / (b₂ / θ (b₁ / 2 ^ p))
  refine ⟨K, hK_pos, c, hc_pos, fun t₀ ht₀ x₁ x₂ hx₁ hx₂ T₁ hT₁ ↦ ?_⟩
  obtain ⟨η₀, hη₀⟩ := exists_admissibleCurve_of_isOpen_isConnected hD hD_conn
    (sol_mem_D hx₁ hT₁) (sol_mem_D hx₂ hT₁)
  refine ⟨norm_sub_le_pathMetric ⟨η₀, hη₀⟩, ?_⟩
  have hM_pos : 0 < K * Real.exp (-c * (T₁ - t₀)) := mul_pos hK_pos (Real.exp_pos _)
  have hcurve (γ : ℝ → En n) (hγ : AdmissibleCurve D (x₁ t₀) (x₂ t₀) γ) :
      pathMetric D (x₁ T₁) (x₂ T₁) ≤ K * Real.exp (-c * (T₁ - t₀)) * curveLength γ := by
    obtain ⟨hγ_cd, hγ_D, hγ0, hγ1⟩ := (admissibleCurve_iff ..).mp hγ; classical
    let φ s := if hs : s ∈ Icc (0 : ℝ) 1 then
      Classical.choose ((isForwardInvariantControl_iff ..).mp hinv t₀ ht₀ (γ s) (hγ_D hs)) else x₁
    have hφ_spec {s} (hs : s ∈ Icc (0 : ℝ) 1) :
        φ s t₀ = γ s ∧ IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ (φ s) := by
      dsimp only [φ]; split_ifs
      exact Classical.choose_spec
        ((isForwardInvariantControl_iff ..).mp hinv t₀ ht₀ (γ s) (hγ_D hs))
    have hφ_end {s} (hs : s ∈ Icc (0 : ℝ) 1) {z}
        (hz : IsCaratheodoryControlSolutionFrom D U f₀ g u t₀ z) (h0 : γ s = z t₀) :
        φ s T₁ = z T₁ := caratheodory_sol_unique_on_open hD hf₀_1 hg_1 hu_lp ht₀
      (hφ_spec hs).2 hz ((hφ_spec hs).1.trans h0) T₁ hT₁
    let hA {s} (hs : s ∈ Icc (0 : ℝ) 1) := variational_caratheodoryLipschitzOn_zero hD ht₀ hT₁
      hf₀_1 hg_1 hu_lp (isCaratheodoryControlSolutionFrom_continuousOn (hφ_spec hs).2 hT₁)
      fun _ hτ ↦ sol_mem_D (hφ_spec hs).2 hτ.1
    let w s := if hs : s ∈ Icc (0 : ℝ) 1 then
      (hA hs).forwardSol (derivWithin γ (Icc 0 1) s) else 0
    have hw_d {s} (hs : s ∈ Icc (0 : ℝ) 1) :
        w s = (hA hs).forwardSol (derivWithin γ (Icc 0 1) s) := by dsimp only [w]; split_ifs; rfl
    have hη_dc s (hs : s ∈ Icc (0 : ℝ) 1) := ias_var_deriv_and_cont hD ht₀ hT₁ hf₀ hg hu_lp hγ_cd
      hs (fun _ hr ↦ (hφ_spec hr).2) (fun _ hr ↦ (hφ_spec hr).1)
      (fun _ hr ↦ hw_d hr ▸ (hA hr).continuousOn_forwardSol _)
      fun _ hr τ hτ ↦ hw_d hr ▸ (hA hr).forwardSol_eq_add_intervalIntegral _ τ hτ
    have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hη_adm : AdmissibleCurve D (x₁ T₁) (x₂ T₁) (fun s ↦ φ s T₁) :=
      (admissibleCurve_iff ..).mpr ⟨(contDiffOn_one_iff_derivWithin hU).mpr
        ⟨fun s hs ↦ (hη_dc s hs).1.differentiableWithinAt, fun s hs ↦ (hη_dc s hs).2.congr
          (fun r hr ↦ (hη_dc r hr).1.derivWithin (hU r hr)) ((hη_dc s hs).1.derivWithin
          (hU s hs))⟩, fun _ hs ↦ sol_mem_D (hφ_spec hs).2 hT₁,
        hφ_end (left_mem_Icc.mpr zero_le_one) hx₁ hγ0,
        hφ_end (right_mem_Icc.mpr zero_le_one) hx₂ hγ1⟩
    calc pathMetric D (x₁ T₁) (x₂ T₁) ≤ curveLength (fun s ↦ φ s T₁) :=
          pathMetric_le_curveLength hη_adm
      _ = ∫ s in (0 : ℝ)..1, ‖derivWithin (fun r ↦ φ r T₁) (Icc 0 1) s‖ := curveLength_def _
      _ ≤ ∫ s in (0 : ℝ)..1, K * Real.exp (-c * (T₁ - t₀)) * ‖derivWithin γ (Icc 0 1) s‖ :=
          intervalIntegral.integral_mono_on zero_le_one (((contDiffOn_one_iff_derivWithin hU).mp
            ((admissibleCurve_iff ..).mp hη_adm).1).2.norm.intervalIntegrable_of_Icc zero_le_one)
            ((continuousOn_const.mul ((contDiffOn_one_iff_derivWithin hU).mp
              hγ_cd).2.norm).intervalIntegrable_of_Icc zero_le_one) fun s hs ↦ by
            rw [(hη_dc s hs).1.derivWithin (hU s hs), hw_d hs]
            conv_rhs => rw [← (hA hs).forwardSol_initial (derivWithin γ (Icc 0 1) s)]
            have hφs := (isCaratheodoryControlSolutionFrom_iff ..).mp (hφ_spec hs).2
            exact hvar_exp ht₀ hT₁ (fun _ h ↦ hφs.1 _ h.1) (hφs.2.2.1 T₁ hT₁)
              ((hA hs).absolutelyContinuousOnInterval_forwardSol _)
              (ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hφs.2.2.2)
              ((hA hs).ae_hasDerivAt_forwardSol _) T₁ ⟨hT₁, le_rfl⟩
      _ = K * Real.exp (-c * (T₁ - t₀)) * curveLength γ := by
          rw [intervalIntegral.integral_const_mul, curveLength_def]
  obtain ⟨γ₀, hγ₀⟩ := exists_admissibleCurve_of_isOpen_isConnected hD hD_conn
    (sol_mem_D hx₁ le_rfl) (sol_mem_D hx₂ le_rfl)
  suffices pathMetric D (x₁ T₁) (x₂ T₁) / (K * Real.exp (-c * (T₁ - t₀))) ≤
      pathMetric D (x₁ t₀) (x₂ t₀) from
    ((div_le_iff₀ hM_pos).mp this).trans_eq (mul_comm _ _)
  rw [pathMetric_def D (x₁ t₀) (x₂ t₀)]
  exact le_csInf ⟨_, γ₀, hγ₀, rfl⟩ fun _ ⟨γ, hγ, h⟩ ↦
    h ▸ (div_le_iff₀ hM_pos).mpr ((hcurve γ hγ).trans_eq (mul_comm _ _))

/-- **Theorem 2 incremental asymptotic stability (`\eqref{IAS}`–`\eqref{IAS_conv}`)**:
under the hypotheses of `thm2_ias_exp_contraction`, `\eqref{sys_discontinuous}` is
incrementally asymptotically stable on `D`. -/
theorem thm2_ias {n m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : ℝ → ℝ} {b₁ b₂ p : ℝ}
    (hD : IsOpen D) (hD_conn : IsConnected D) (hinv : IsForwardInvariantControl D U f₀ g u)
    (hf₀ : ContDiffOn ℝ 2 f₀ D) (hg : ∀ j, ContDiffOn ℝ 2 (g j) D)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hV_cd : ContDiffOn ℝ 1 V (D ×ˢ univ)) (hV_fl : IsFinslerLyapunov D V b₁ b₂ p)
    (hV_dec : IsFinslerLyapunovControlDecay D V f₀ g u θ) :
    IsIncrementallyAsymptoticallyStable D D U f₀ g u := by
  obtain ⟨K, hK, c, hc, hcontr⟩ :=
    thm2_ias_exp_contraction hD hD_conn hinv hf₀ hg hu_lp hV_cd hV_fl hV_dec
  refine (isIncrementallyAsymptoticallyStable_iff ..).mpr ⟨fun r ↦ K * r,
    ODE.isClassK_mul_left hK, fun t₀ ht₀ x₁ x₂ hx₁ hx₂ ↦ ⟨fun t ht ↦
      (hcontr t₀ ht₀ x₁ x₂ hx₁ hx₂ t ht).2.trans (by
        simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith)) hK.le) (pathMetric_nonneg D (x₁ t₀) (x₂ t₀))),
      squeeze_zero' (Eventually.of_forall fun _ ↦ pathMetric_nonneg D _ _)
        ((eventually_ge_atTop t₀).mono fun t ht ↦ (hcontr t₀ ht₀ x₁ x₂ hx₁ hx₂ t ht).2) (by
          simpa [Function.comp_def, sub_eq_add_neg, mul_zero, zero_mul] using
            ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
              (tendsto_id.atTop_add tendsto_const_nhds))).const_mul K).mul_const
                (pathMetric D (x₁ t₀) (x₂ t₀)))⟩⟩

end IncrementalAsymptoticStability

/-! ### 5. Repaired Theorem 2 (`\label{thm2}`, `L342–358`) and Witness -/

section RepairedTheorem2

private lemma periodic_add_nat_mul_pos {α : Type*} {τ : ℝ} (hτ : 0 ≤ τ) {z : ℝ → α}
    (hz : ∀ t ≥ 0, z (t + τ) = z t) : ∀ (k : ℕ) {s : ℝ}, 0 ≤ s → z (s + (k : ℝ) * τ) = z s
  | 0, _, _ => by simp
  | k + 1, s, hs => by
    rw [show s + ((k + 1 : ℕ) : ℝ) * τ = (s + (k : ℝ) * τ) + τ by push_cast; ring,
      hz _ (by positivity), periodic_add_nat_mul_pos hτ hz k hs]

/-- **Repaired Theorem 2 (`\label{thm2}`, `L342–358`)**: on an open connected forward-invariant
domain `D` with closed subset `D₀ ⊆ D`, `f₀, g_j ∈ C²(D)`, `u ∈ L^∞([0, ∞); U)` `τ`-periodic a.e.
(`0 < τ`), and a `C¹` Finsler–Lyapunov pair `(V, θ)` satisfying `\eqref{Vfun}` and `\eqref{Vdot}`,
any Carathéodory solution `x` in `D₀` converges along `t + k τ` to the unique `τ`-periodic
Carathéodory solution `xStar` in `D₀`, and every solution in `D₀` converges to `xStar` both in
Euclidean norm and in `pathMetric D`. -/
theorem thm2_finsler_existsUnique_periodic_attractive {n m : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ → ℝ}
    {b₁ b₂ p τ : ℝ}
    (hD : IsOpen D) (hD_conn : IsConnected D) (hinv : IsForwardInvariantControl D U f₀ g u)
    (hD₀D : D₀ ⊆ D) (hD₀_closed : IsClosed D₀)
    (hf₀ : ContDiffOn ℝ 2 f₀ D) (hg : ∀ j, ContDiffOn ℝ 2 (g j) D)
    (hV_cd : ContDiffOn ℝ 1 V (D ×ˢ univ)) (hV_fl : IsFinslerLyapunov D V b₁ b₂ p)
    (hV_dec : IsFinslerLyapunovControlDecay D V f₀ g u θ) (hτ : 0 < τ)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ U)
    (hu_per : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u (t + τ) = u t)
    (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x) :
    ∃ xStar : ℝ → EuclideanSpace ℝ (Fin n),
      IsCaratheodoryControlSolution D₀ U f₀ g u xStar ∧ Function.Periodic xStar τ ∧
      (∀ t ≥ 0, Tendsto (fun k : ℕ ↦ x (t + (k : ℝ) * τ)) atTop (𝓝 (xStar t))) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodoryControlSolution D₀ U f₀ g u y →
        Tendsto (fun t ↦ ‖y t - xStar t‖) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ pathMetric D (y t) (xStar t)) atTop (𝓝 0)) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodoryControlSolution D₀ U f₀ g u y →
        (∀ t ≥ 0, y (t + τ) = y t) → ∀ t ≥ 0, y t = xStar t) := by
  have hf₀_1 := hf₀.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hg_1 j := (hg j).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  obtain ⟨K, hK, c, hc, hcontr⟩ :=
    thm2_ias_exp_contraction hD hD_conn hinv hf₀ hg hu_lp hV_cd hV_fl hV_dec
  have hcontr0 {z₁ z₂} (hz₁ : IsCaratheodoryControlSolution D₀ U f₀ g u z₁)
      (hz₂ : IsCaratheodoryControlSolution D₀ U f₀ g u z₂) {t : ℝ} (ht : 0 ≤ t) := by
    simpa [sub_zero] using hcontr 0 le_rfl z₁ z₂ (isCaratheodoryControlSolutionFrom_mono_set hD₀D
      ((isCaratheodoryControlSolutionFrom_zero_iff ..).mpr hz₁))
      (isCaratheodoryControlSolutionFrom_mono_set hD₀D
        ((isCaratheodoryControlSolutionFrom_zero_iff ..).mpr hz₂)) t ht
  let xShift (k : ℕ) (t : ℝ) := x (t + (k : ℝ) * τ)
  have hxShift := isCaratheodoryControlSolution_shift_nat hx hτ.le hu_per
  have hxSm k {s : ℝ} (hs : 0 ≤ s) : xShift k s ∈ D₀ :=
    ((isCaratheodoryControlSolution_iff ..).mp (hxShift k)).1 s hs
  let r := Real.exp (-c * τ); let A := K * pathMetric D (x τ) (x 0)
  have hr : 0 < r ∧ r < 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
  have hA : 0 ≤ A := mul_nonneg hK.le (pathMetric_nonneg D (x τ) (x 0))
  have hstep {t} (ht : 0 ≤ t) (k : ℕ) : dist (xShift k t) (xShift (k + 1) t) ≤ A * r ^ k := by
    have hb := hcontr0 (hxShift 1) hx (by positivity : 0 ≤ t + (k : ℝ) * τ)
    rw [dist_comm, dist_eq_norm, show xShift (k + 1) t = xShift 1 (t + (k : ℝ) * τ) from
      congrArg x (by push_cast; ring)]
    refine (hb.1.trans hb.2).trans ?_
    rw [show (0 : ℝ) + (1 : ℕ) * τ = τ by simp, mul_right_comm K]
    dsimp only [A, r]; rw [← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hA
  let L t := limUnder atTop (fun k ↦ xShift k t)
  have hL {t} (ht : 0 ≤ t) : Tendsto (fun k ↦ xShift k t) atTop (𝓝 (L t)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r A hr.2
      (hstep ht)))
  have hLr {t} (ht : 0 ≤ t) (k : ℕ) : ‖xShift k t - L t‖ ≤ A * r ^ k / (1 - r) := by
    simpa [dist_eq_norm] using dist_le_of_le_geometric_of_tendsto r A hr.2 (hstep ht) (hL ht) k
  have hLc : ContinuousOn L (Ici (0 : ℝ)) := (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
    filter_upwards [((((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul A).div_const
      (1 - r)).eventually (gt_mem_nhds (by simpa using hε)))] with k hk t ht
    rw [dist_comm, dist_eq_norm]; exact (hLr ht k).trans_lt hk).continuousOn
    (Eventually.frequently (Eventually.of_forall fun k ↦ (hxShift k).continuousOn_Ici))
  let xStar := periodicExtension τ L
  have hxStar_per : Function.Periodic xStar τ := periodicExtension_periodic hτ.ne' L
  have hxStar_eq {t} (ht : 0 ≤ t) : xStar t = L t := by
    have hk : ((Int.toNat ⌊t / τ⌋ : ℕ) : ℝ) = ⌊t / τ⌋ := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg ht hτ.le))
    have hL_per {s} (hs : 0 ≤ s) : L (s + τ) = L s := tendsto_nhds_unique
      (hL (add_nonneg hs hτ.le)) ((funext fun k ↦ congrArg x (by push_cast; ring) :
        (fun k : ℕ ↦ xShift k (s + τ)) = fun k ↦ xShift (k + 1) s) ▸
        (tendsto_add_atTop_iff_nat 1).mpr (hL hs))
    dsimp only [xStar]; rw [periodicExtension_def]
    conv_rhs => rw [show t = (t - ⌊t / τ⌋ * τ) + (Int.toNat ⌊t / τ⌋ : ℕ) * τ by rw [hk]; ring,
      periodic_add_nat_mul_pos hτ.le (fun _ h ↦ hL_per h) _ (sub_nonneg.mpr
        ((le_div_iff₀ hτ).mp (Int.floor_le _)))]
  have hxStar_mem t (ht : 0 ≤ t) : xStar t ∈ D₀ :=
    hxStar_eq ht ▸ hD₀_closed.mem_of_tendsto (hL ht) (Eventually.of_forall fun k ↦ hxSm k ht)
  have hxStar_intEq b (_ : 0 ≤ b) t (ht : t ∈ Icc (0 : ℝ) b) :
      xStar t = xStar 0 + ∫ s in (0 : ℝ)..t, ODE.controlAffineField f₀ g (u s) (xStar s) := by
    have ht0 := ht.1; let Ktot := D₀ ∩ Metric.cthickening (A / (1 - r)) (L '' Icc 0 t)
    obtain ⟨⟨Btot, _, hBtot⟩, _, _⟩ := controlAffineField_compact_bounds hD
      (((isCompact_Icc.image_of_continuousOn (hLc.mono
        Icc_subset_Ici_self)).cthickening).inter_left hD₀_closed : IsCompact Ktot)
      (inter_subset_left.trans hD₀D) hf₀_1 hg_1 hu_lp
    refine tendsto_nhds_unique ((hxStar_eq ht0 ▸ hL ht0).congr fun k ↦
      caratheodory_eq_add_intervalIntegral_Icc hD le_rfl ht0 hf₀_1 hg_1 hu_lp
        (isCaratheodoryControlSolutionFrom_mono_set hD₀D
          ((isCaratheodoryControlSolutionFrom_zero_iff ..).mpr (hxShift k))) t
        (right_mem_Icc.mpr ht0)) ((hxStar_eq le_rfl ▸ hL le_rfl).add ?_)
    simp_rw [intervalIntegral.integral_of_le ht0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Btot) (fun k ↦
      ((integrableOn_controlAffineField_Icc hD le_rfl hf₀_1 hg_1 hu_lp ((hxShift k).continuousOn
        ht0) fun s hs ↦ hD₀D (hxSm k hs.1)).mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae_restrict_of_subset
        (fun _ h ↦ h.1.le) hBtot] with s hs hsb
      have hbd : dist (xShift k s) (L s) ≤ A / (1 - r) := by
        rw [dist_eq_norm]
        exact (hLr hs.1.le k).trans (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hA (pow_le_one₀ hr.1.le hr.2.le)) (sub_pos.mpr hr.2).le)
      exact hsb _ ⟨hxSm k hs.1.le,
        Metric.mem_cthickening_of_dist_le _ (L s) _ _ ⟨s, Ioc_subset_Icc_self hs, rfl⟩ hbd⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hxs := (hxStar_eq hs.1.le).symm ▸ hL hs.1.le
      have hxD := hD.mem_nhds (hD₀D (hxStar_mem s hs.1.le))
      simpa only [ODE.controlAffineField_apply, Function.comp_apply] using
        ((hf₀_1.continuousOn.continuousAt hxD).tendsto.comp hxs).add
          (tendsto_finsetSum Finset.univ fun j _ ↦
            (((hg_1 j).continuousOn.continuousAt hxD).tendsto.comp hxs).const_smul (u s j))
  have hac {b} (hb : 0 ≤ b) :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hb
      (integrableOn_controlAffineField_Icc hD le_rfl hf₀_1 hg_1 hu_lp
        ((hLc.congr fun t ht ↦ hxStar_eq ht).mono Icc_subset_Ici_self)
        fun t ht ↦ hD₀D (hxStar_mem t ht.1))).mpr (hxStar_intEq b hb)
  have hxStar_sol : IsCaratheodoryControlSolution D₀ U f₀ g u xStar :=
    (isCaratheodoryControlSolution_iff ..).mpr ⟨hxStar_mem, hu_mem, fun _ hb ↦ (hac hb).1, by
      rw [show Ici (0 : ℝ) = ⋃ n : ℕ, Icc 0 (n : ℝ) by ext s; simp [exists_nat_ge],
        ae_restrict_iUnion_iff]; exact fun n ↦ (hac (Nat.cast_nonneg n)).2⟩
  have hlim_zero y (hy : IsCaratheodoryControlSolution D₀ U f₀ g u y) :
      Tendsto (fun t ↦ ‖y t - xStar t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ pathMetric D (y t) (xStar t)) atTop (𝓝 0) :=
    have hd : Tendsto (fun t ↦ pathMetric D (y t) (xStar t)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ pathMetric_nonneg D _ _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hcontr0 hy hxStar_sol ht).2) (by
          simpa [mul_zero, zero_mul] using ((Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul K).mul_const
              (pathMetric D (y 0) (xStar 0)))
    ⟨squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ (hcontr0 hy hxStar_sol ht).1) hd, hd⟩
  refine ⟨xStar, hxStar_sol, hxStar_per, fun t ht ↦ hxStar_eq ht ▸ hL ht, hlim_zero,
    fun y hy hy_per t ht ↦ sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
      (((hlim_zero y hy).1.comp (tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const hτ))).congr fun k ↦ by
          dsimp only [Function.comp_def]; rw [periodic_add_nat_mul_pos hτ.le hy_per k ht,
            periodic_add_nat_mul_pos hτ.le (fun s _ ↦ hxStar_per s) k ht])))⟩

/-- Convenience specialization of `thm2_finsler_existsUnique_periodic_attractive` when `u`
satisfies `Function.Periodic u τ` everywhere on `ℝ`. -/
theorem thm2_finsler_existsUnique_periodic_attractive_of_periodic {n m : ℕ}
    {D D₀ : Set (EuclideanSpace ℝ (Fin n))} {U : Set (Fin m → ℝ)}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → Fin m → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ → ℝ}
    {b₁ b₂ p τ : ℝ}
    (hD : IsOpen D) (hD_conn : IsConnected D) (hinv : IsForwardInvariantControl D U f₀ g u)
    (hD₀D : D₀ ⊆ D) (hD₀_closed : IsClosed D₀)
    (hf₀ : ContDiffOn ℝ 2 f₀ D) (hg : ∀ j, ContDiffOn ℝ 2 (g j) D)
    (hV_cd : ContDiffOn ℝ 1 V (D ×ˢ univ)) (hV_fl : IsFinslerLyapunov D V b₁ b₂ p)
    (hV_dec : IsFinslerLyapunovControlDecay D V f₀ g u θ) (hτ : 0 < τ)
    (hu_lp : MemLp u ⊤ (volume.restrict (Ici (0 : ℝ))))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), u t ∈ U)
    (hu_per : Function.Periodic u τ) (hx : IsCaratheodoryControlSolution D₀ U f₀ g u x) :
    ∃ xStar : ℝ → EuclideanSpace ℝ (Fin n),
      IsCaratheodoryControlSolution D₀ U f₀ g u xStar ∧ Function.Periodic xStar τ ∧
      (∀ t ≥ 0, Tendsto (fun k : ℕ ↦ x (t + (k : ℝ) * τ)) atTop (𝓝 (xStar t))) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodoryControlSolution D₀ U f₀ g u y →
        Tendsto (fun t ↦ ‖y t - xStar t‖) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ pathMetric D (y t) (xStar t)) atTop (𝓝 0)) ∧
      (∀ y : ℝ → EuclideanSpace ℝ (Fin n), IsCaratheodoryControlSolution D₀ U f₀ g u y →
        (∀ t ≥ 0, y (t + τ) = y t) → ∀ t ≥ 0, y t = xStar t) :=
  thm2_finsler_existsUnique_periodic_attractive hD hD_conn hinv hD₀D hD₀_closed hf₀ hg hV_cd
    hV_fl hV_dec hτ hu_lp hu_mem (Eventually.of_forall fun t ↦ hu_per t) hx

/-- **Concrete witness** instantiating `thm2_finsler_existsUnique_periodic_attractive` on `ℝ²`
(`D = D₀ = univ`, `f₀(x) = -x`, `g = ![fun _ ↦ EuclideanSpace.single 0 1]`, `u ≡ 0`,
`V = quadFinslerLyapunov 1`, `θ(r) = 2 * r`, `τ = 1`, `x(t) = (exp(-t), 0)`). -/
theorem thm2_finsler_witness :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let f₀ : E₂ → E₂ := fun x ↦ -x
    let g : Fin 1 → E₂ → E₂ := ![fun _ ↦ EuclideanSpace.single 0 1]
    let u : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let V := quadFinslerLyapunov (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let x : ℝ → E₂ := fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 1
    IsForwardInvariantControl univ (univ : Set (Fin 1 → ℝ)) f₀ g u ∧
    IsFinslerLyapunov univ V 1 1 2 ∧
    IsFinslerLyapunovControlDecay univ V f₀ g u (fun r ↦ 2 * r) ∧
    IsCaratheodoryControlSolution univ (univ : Set (Fin 1 → ℝ)) f₀ g u x ∧
    ∃ xStar : ℝ → E₂,
      IsCaratheodoryControlSolution univ (univ : Set (Fin 1 → ℝ)) f₀ g u xStar ∧
      Function.Periodic xStar 1 ∧ (∀ t ≥ 0, xStar t = 0) ∧
      (∀ t ≥ 0, Tendsto (fun k : ℕ ↦ x (t + (k : ℝ) * 1)) atTop (𝓝 (xStar t))) := by
  let E₂ := En 2; let f₀ : E₂ → E₂ := fun x ↦ -x
  let g : Fin 1 → E₂ → E₂ := ![fun _ ↦ EuclideanSpace.single 0 1]
  let u : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0; let V := quadFinslerLyapunov (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let x : ℝ → E₂ := fun t ↦ Real.exp (-t) • EuclideanSpace.single 0 1
  have hf_val t (y : E₂) : ODE.controlAffineField f₀ g (u t) y = -y := by
    simp [ODE.controlAffineField_apply, f₀, u]
  have hsol_exp t₀ (x₀ : E₂) : IsCaratheodoryControlSolutionFrom univ (univ : Set (Fin 1 → ℝ))
      f₀ g u t₀ (fun t ↦ Real.exp (-(t - t₀)) • x₀) :=
    (isCaratheodoryControlSolutionFrom_iff ..).mpr ⟨fun _ _ ↦ mem_univ _,
      Eventually.of_forall fun _ ↦ mem_univ _, fun _ _ ↦
        ((Real.contDiff_exp.comp (contDiff_id.sub contDiff_const).neg).smul
          contDiff_const).contDiffOn.absolutelyContinuousOnInterval,
      Eventually.of_forall fun t ↦ hf_val t _ ▸
        ((((hasDerivAt_id t).sub_const t₀).neg.exp).smul_const x₀).congr_deriv
          (by dsimp; rw [mul_neg_one, neg_smul])⟩
  have hinv : IsForwardInvariantControl univ (univ : Set (Fin 1 → ℝ)) f₀ g u :=
    (isForwardInvariantControl_iff ..).mpr fun t₀ _ x₀ _ ↦ ⟨_, by simp, hsol_exp t₀ x₀⟩
  have hV_val (p : E₂ × E₂) : V p = ‖p.2‖ ^ 2 := by
    simp [V, quadFinslerLyapunov_def, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hV_fl : IsFinslerLyapunov univ V 1 1 2 := (isFinslerLyapunov_iff ..).mpr
    ⟨zero_lt_one, zero_lt_one, by norm_num, fun _ _ δx ↦ by
      rw [hV_val, Real.rpow_two, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩
  have hV_dec : IsFinslerLyapunovControlDecay univ V f₀ g u (fun r ↦ 2 * r) :=
    (isFinslerLyapunovControlDecay_iff ..).mpr ⟨ODE.isClassK_mul_left zero_lt_two,
      fun t _ y _ δx ↦ by
      have hfd : fderiv ℝ (ODE.controlAffineField f₀ g (u t)) y = -ContinuousLinearMap.id ℝ E₂ :=
        (show ODE.controlAffineField f₀ g (u t) = fun z ↦ -z from funext (hf_val t)) ▸
          (-ContinuousLinearMap.id ℝ E₂).fderiv
      rw [finslerLyapunovDeriv_def,
        (hasFDerivAt_quadFinslerLyapunov Matrix.isHermitian_one y δx).fderiv]
      simp only [hfd, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        innerSL_apply_apply, neg_apply, smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply, inner_neg_right, hV_val]
      change 2 * -⟪δx, δx⟫ ≤ -(2 * ‖δx‖ ^ 2); rw [real_inner_self_eq_norm_sq]; linarith⟩
  have hx_sol : IsCaratheodoryControlSolution univ (univ : Set (Fin 1 → ℝ)) f₀ g u x :=
    (isCaratheodoryControlSolutionFrom_zero_iff ..).mp (by simpa [x] using hsol_exp 0 _)
  have hzero_sol : IsCaratheodoryControlSolution univ (univ : Set (Fin 1 → ℝ)) f₀ g u 0 :=
    (isCaratheodoryControlSolutionFrom_zero_iff ..).mp ((funext fun _ ↦ smul_zero _ :
      (fun t : ℝ ↦ Real.exp (-(t - 0)) • (0 : E₂)) = 0) ▸ hsol_exp 0 0)
  obtain ⟨xStar, hxStar_sol, hxStar_per, hx_tend, -, huniq⟩ :=
    thm2_finsler_existsUnique_periodic_attractive isOpen_univ isConnected_univ hinv subset_rfl
      isClosed_univ contDiffOn_id.neg (fun j ↦ by fin_cases j; exact contDiffOn_const)
      ((quadFinslerLyapunov_contDiff 1).contDiffOn.of_le (by simp)) hV_fl hV_dec zero_lt_one
      (memLp_top_of_bound aestronglyMeasurable_const 0 (Eventually.of_forall fun _ ↦ by simp [u]))
      (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ rfl) hx_sol
  exact ⟨hinv, hV_fl, hV_dec, hx_sol, xStar, hxStar_sol, hxStar_per,
    fun t ht ↦ (huniq 0 hzero_sol (fun _ _ ↦ rfl) t ht).symm, hx_tend⟩

end RepairedTheorem2

end
end Papers.arxiv_2603_20935
