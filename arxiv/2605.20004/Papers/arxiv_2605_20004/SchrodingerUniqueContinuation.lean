module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2605_20004.CoefficientClasses
public import Papers.arxiv_2605_20004.DirichletToNeumann
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
/-!
# Maximum Principle and Connected Unique Continuation for Schrödinger Weak Solutions

Nonnegativity of Schrödinger harmonic lifts with unit boundary trace and connected strong
maximum-principle unique continuation on balls for weak solutions with nonnegative smooth
potentials in Lean with standard axioms for Cătălin I. Cârstea, *"A note on several inverse
problems with generally random coefficients"* (`arXiv:2605.20004`).

## Main declarations
* `value_nonneg_of_boundaryTrace_const_one`
* `ae_value_eq_zero_of_smooth_ball_eq_zero`

## Source correspondence
* `\label{prop:DN-Jensen-potential}`: `value_nonneg_of_boundaryTrace_const_one`,
  `ae_value_eq_zero_of_smooth_ball_eq_zero`.

## Formalization Notes
None.
-/
public section
noncomputable section
namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory Metric
open Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace Matrix NNReal Topology
local notation:max "Euc " n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Bd " Ω:max => IsBounded (SetLike.coe Ω)
local notation:max "cl " Ω:max => closure (SetLike.coe Ω)

private lemma eval_le_of_eLpNorm_top_le' {n : ℕ} {Ω : Opens (Euc n)} (hΩ : Bd Ω)
    {p : SmoothNonnegPotential Ω} {C : ℝ}
    (hC : (eLpNorm p.eval ⊤ (volume.restrict ↑Ω)).toReal ≤ C) (x : Euc n) : p.eval x ≤ C := by
  have hasm := (p.memLp_top_eval_of_isBounded hΩ volume).aestronglyMeasurable
  have hlt : eLpNormEssSup p.eval (volume.restrict ↑Ω) < ⊤ := by
    rw [← eLpNorm_exponent_top hasm]; exact (p.memLp_top_eval_of_isBounded hΩ volume).eLpNorm_lt_top
  have hae : ∀ᵐ z ∂volume.restrict ↑Ω, p.eval z ≤ C :=
    (ae_le_eLpNormEssSup (f := p.eval) (μ := volume.restrict ↑Ω)).mono fun z hz ↦ by
      have h1 := ENNReal.toReal_mono hlt.ne hz
      rw [toReal_eNorm, Real.norm_eq_abs, ← eLpNorm_exponent_top hasm] at h1
      exact ((le_abs_self _).trans h1).trans hC
  have hopen_le (y : Euc n) (hy : y ∈ Ω) : p ⟨y, subset_closure hy⟩ ≤ C := by
    by_contra! hgt
    have hgt' : C < p.eval y := by
      rwa [SmoothNonnegPotential.eval_eq_toSmooth_eval, p.toSmooth.eval_of_mem hy]
    let V : Set (Euc n) := (Ω : Set (Euc n)) ∩ {z | C < p.eval z}
    have hV : IsOpen V := (SmoothNonnegPotential.eval_eq_toSmooth_eval p ▸
      p.toSmooth.contDiffOn_eval.continuousOn).isOpen_inter_preimage Ω.isOpen isOpen_Ioi
    have hres : (volume.restrict ↑Ω) V = 0 :=
      measure_mono_null (fun _ hz ↦ not_le.mpr hz.2) (ae_iff.mp hae)
    rw [Measure.restrict_apply hV.measurableSet, inter_eq_left.mpr inter_subset_left] at hres
    exact (hV.measure_pos volume ⟨y, hy, hgt'⟩).ne' hres
  by_cases hx : x ∈ cl Ω
  · rw [SmoothNonnegPotential.eval_eq_toSmooth_eval, p.toSmooth.eval_of_mem_closure hx]
    refine closure_minimal (range_subset_iff.mpr fun y : Ω ↦ hopen_le y.1 y.2)
      (isClosed_le p.toSmooth.toContinuousMap.continuous continuous_const)
      (mem_closure_iff.mpr fun W hW hxW ↦ ?_)
    rcases isOpen_induced_iff.mp hW with ⟨U, hU, rfl⟩
    rcases mem_closure_iff.mp hx U hU hxW with ⟨z, hzU, hzΩ⟩
    exact ⟨⟨z, subset_closure hzΩ⟩, hzU, ⟨⟨z, hzΩ⟩, rfl⟩⟩
  · rw [SmoothNonnegPotential.eval_eq_toSmooth_eval, p.toSmooth.eval_of_notMem_closure hx]
    exact ENNReal.toReal_nonneg.trans hC

private lemma energyFormH1_eq_schrodingerEnergyFormL {n : ℕ} {Ω : Opens (Euc n)} {r : Euc n → ℝ}
    (hr : MemLp r ⊤ (volume.restrict ↑Ω)) (u v : W1p volume Ω 2) :
    energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 r u v =
      schrodingerEnergyFormL (Ω := Ω) hr u v := by
  rw [energyFormH1_def, schrodingerEnergyFormL_apply]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    simp [energyIntegrand_apply, matrixBilinearForm_apply, Matrix.one_mulVec, jetField_apply])
private lemma integrable_grad_dot {n : ℕ} {Ω : Opens (Euc n)} (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ W1p.gradient v x ⬝ᵥ W1p.gradient u x) (volume.restrict ↑Ω) :=
  ((Lp.memLp (W1p.gradient v)).norm.integrable_mul (Lp.memLp (W1p.gradient u)).norm).mono'
    (((Lp.aestronglyMeasurable (W1p.gradient v)).inner
      (Lp.aestronglyMeasurable (W1p.gradient u))).congr (Eventually.of_forall fun _ ↦ by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]))
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        abs_real_inner_le_norm (W1p.gradient v x) (W1p.gradient u x))
private lemma integrable_mul_val₂ {n : ℕ} {Ω : Opens (Euc n)} {r : Euc n → ℝ}
    (hr : MemLp r ⊤ (volume.restrict ↑Ω)) (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ r x * W1p.value u x * W1p.value v x) (volume.restrict ↑Ω) :=
  ((Lp.memLp (mulL2 hr (W1p.value u))).integrable_mul (Lp.memLp (W1p.value v))).congr
    ((coeFn_mulL2 hr (W1p.value u)).mono fun _ hx ↦ by rw [Pi.mul_apply, hx])

/-- Weak maximum principle: any Schrödinger weak solution with boundary trace $1$ satisfies
$u \ge 0$ a.e. on $\Omega$. -/
theorem value_nonneg_of_boundaryTrace_const_one {n : ℕ} [NeZero n] {Ω : Opens (Euc n)}
    (hΩ : Bd Ω) [Fact ((volume : Measure (Euc n)) Ω < ⊤)] {q₀ : Euc n → ℝ}
    (hq₀ : MemLp q₀ ⊤ (volume.restrict ↑Ω)) (hq₀_nn : ∀ x : Euc n, 0 ≤ q₀ x)
    {u : W1p volume Ω 2} (htr : boundaryTraceL Ω u = boundaryTraceL Ω (W1p.const 1))
    (hweak : ∀ v : W1p0 volume Ω 2,
      schrodingerEnergyFormL (Ω := Ω) hq₀ u (v : W1p volume Ω 2) = 0) :
    ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value u x := by
  have h1_mem : (W1p.const 1 : W1p volume Ω 2) - u ∈ w1p0Submodule volume Ω 2 :=
    (boundaryTraceL_eq_iff _ _).mp htr.symm
  have hpos_eq : W1p.posPart (by norm_num) (-u) =
      W1p.posPartAbove (by norm_num) zero_le_one ((W1p.const 1 : W1p volume Ω 2) - u) := by
    apply W1p.ext_value; apply Lp.ext
    have hsub_val : W1p.value ((W1p.const 1 : W1p volume Ω 2) - u) =
        Lp.const 2 (volume.restrict (Ω : Set (Euc n))) 1 - W1p.value u := by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.value_const]
    filter_upwards [W1p.value_posPart (by norm_num) (-u) ▸ Lp.coeFn_posPart (W1p.value (-u)),
      W1p.value_neg_ae u,
      W1p.value_posPartAbove_ae (by norm_num) zero_le_one ((W1p.const 1 : W1p volume Ω 2) - u),
      hsub_val ▸ Lp.coeFn_sub (Lp.const 2 (volume.restrict (Ω : Set (Euc n))) (1 : ℝ))
        (W1p.value u),
      Lp.coeFn_const 2 (volume.restrict (Ω : Set (Euc n))) (1 : ℝ)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.neg_apply, h3, h4, Pi.sub_apply, h5, Function.const_apply, sub_right_comm,
      sub_self, zero_sub]
  obtain ⟨c, hc, hcoer⟩ := exists_schrodingerCoerciveConst hΩ
  have hnonpos := value_nonpos_of_energyFormH1_nonpos
    (hpos_eq ▸ W1p.posPartAbove_mem_w1p0Submodule (by norm_num) zero_le_one h1_mem) hc
    (fun w ↦ (hcoer hq₀ (Eventually.of_forall hq₀_nn) w).trans_eq
      (energyFormH1_eq_schrodingerEnergyFormL hq₀ _ _).symm)
    (fun v _ ↦ by rw [energyFormH1_eq_schrodingerEnergyFormL hq₀, map_neg, neg_apply, hweak v,
      neg_zero])
  filter_upwards [hnonpos, W1p.value_neg_ae u] with x hx hneg
  rw [hneg, Pi.neg_apply] at hx; linarith

/-- Unique continuation from an interior ball for nonnegative Schrödinger weak solutions on a
preconnected bounded open set $\Omega \subseteq \mathbb{R}^n$. -/
theorem ae_value_eq_zero_of_smooth_ball_eq_zero {n : ℕ} {Ω : Opens (Euc n)}
    (hΩ : Bd Ω) (hconn : IsPreconnected (Ω : Set (Euc n))) (p : SmoothNonnegPotential Ω)
    {u : W1p volume Ω 2} (hu_nn : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value u x)
    (hu_weak : ∀ v : W1p0 volume Ω 2, schrodingerEnergyFormL (Ω := Ω)
      (p.memLp_top_eval_of_isBounded hΩ volume) u (v : W1p volume Ω 2) = 0)
    {x₀ : Euc n} (hx₀ : x₀ ∈ Ω) {r : ℝ} (hr : 0 < r) (hrΩ : ball x₀ r ⊆ Ω)
    (hball0 : ∀ᵐ x ∂volume.restrict (ball x₀ r), W1p.value u x = 0) :
    ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value u x = 0 := by
  have hp_sm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ -p.eval x) (Ω : Set (Euc n)) :=
    (SmoothNonnegPotential.eval_eq_toSmooth_eval p ▸ p.toSmooth.contDiffOn_eval).neg
  have hu_rhs (v : W1p0 volume Ω 2) :
      energyFormH1 (fun _ : Euc n ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u (v : W1p volume Ω 2) =
        ∫ x in Ω, (-p.eval x * W1p.value u x) * W1p.value (v : W1p volume Ω 2) x := by
    have hw := hu_weak v; rw [schrodingerEnergyFormL_apply, integral_add
      (integrable_grad_dot u _) (integrable_mul_val₂ (p.memLp_top_eval_of_isBounded hΩ volume)
        u _)] at hw
    have he0 : energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u (v : W1p volume Ω 2) =
        ∫ x in Ω, W1p.gradient (v : W1p volume Ω 2) x ⬝ᵥ W1p.gradient u x :=
      (energyFormH1_eq_schrodingerEnergyFormL (memLp_top_const (0 : ℝ)) u _).trans
        ((schrodingerEnergyFormL_apply _ _ _).trans
          (integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)))
    have hneg : (∫ x in Ω, (-p.eval x * W1p.value u x) * W1p.value (v : W1p volume Ω 2) x) =
        -∫ x in Ω, p.eval x * W1p.value u x * W1p.value (v : W1p volume Ω 2) x := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    linarith
  have hwkp : ∀ (k : ℕ) {V : Opens (Euc n)}, IsCompact (closure (V : Set (Euc n))) →
      closure (V : Set (Euc n)) ⊆ Ω → ∃ w : Wkp volume V 2 k,
        (Wkp.value k w : Euc n → ℝ) =ᵐ[volume.restrict (V : Set (Euc n))] W1p.value u := by
    intro k; induction k using Nat.strongRecOn with | ind k ih =>
    intro V hVc hVΩ; have hVle : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
    match k with
    | 0 => exact ⟨W1p.value (W1p.restrictL hVle u), by
        rw [Wkp.value_zero]; exact W1p.value_restrictL_ae hVle u⟩
    | 1 =>
      let w₁ : Wkp volume V 2 1 := W1p.restrictL hVle u
      exact ⟨w₁, by rw [Wkp.value_one w₁]; exact W1p.value_restrictL_ae hVle u⟩
    | m + 2 =>
      obtain ⟨W₀, hW₀, hVW₀, hWΩ₀, hWc⟩ :=
        exists_open_between_and_isCompact_closure hVc Ω.isOpen hVΩ
      let W : Opens (Euc n) := ⟨W₀, hW₀⟩
      have hWle : W ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ₀)
      obtain ⟨wm, hwm⟩ := ih m (by omega) (V := W) hWc hWΩ₀
      obtain ⟨F, hF⟩ :=
        Wkp.exists_value_ae_eq_mul_of_contDiffOn Ω.isOpen.uniqueDiffOn hWc hWΩ₀ m hp_sm wm
      have hFW : (Wkp.value m F : Euc n → ℝ) =ᵐ[volume.restrict (W : Set (Euc n))]
          fun x ↦ -p.eval x * W1p.value u x :=
        hF.trans (hwm.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
      have huW (v : W1p0 volume W 2) :
          energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 (W1p.restrictL hWle u)
            (v : W1p volume W 2) =
          ∫ x in W, Wkp.value m F x * W1p.value (v : W1p volume W 2) x :=
        (energyFormH1_restrictL_eq_setIntegral hWle hu_rhs v).trans
          (integral_congr_ae (hFW.symm.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]))
      obtain ⟨U, hU⟩ := UniformlyEllipticOn.exists_value_eq_value_restrictL (mu := volume)
        (A := (1 : Matrix (Fin n) (Fin n) ℝ)) one_pos (fun ξ ↦ by
          rw [one_mul, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
            EuclideanSpace.inner_eq_star_dotProduct, star_trivial])
        contDiffOn_const contDiffOn_const m huW hVc hVW₀
      have hVW : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW₀)
      exact ⟨U, hU ▸ (W1p.value_restrictL_ae hVW (W1p.restrictL hWle u)).trans
        (ae_restrict_of_ae_restrict_of_subset hVW (W1p.value_restrictL_ae hWle u))⟩
  obtain ⟨g, hg, hug⟩ := (uniformlyEllipticOn_const_one_one (n := Fin n)
    (Ω : Set (Euc n))).exists_contDiffOn_ae_eq_of_contDiffOn (fun _ _ ↦ contDiffOn_const)
    contDiffOn_const contDiffOn_const
    (fun x hx ↦ by
      obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
      let B : Opens (Euc n) := ⟨ball x R, isOpen_ball⟩
      have hBc := (isCompact_closedBall x R).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
      have hBΩ : closure (B : Set (Euc n)) ⊆ Ω := closure_ball_subset_closedBall.trans hRΩ
      refine ⟨B, mem_ball_self hR, fun k ↦ ?_⟩
      obtain ⟨wk, hwk⟩ := hwkp k hBc hBΩ
      obtain ⟨Fk, hFk⟩ :=
        Wkp.exists_value_ae_eq_mul_of_contDiffOn Ω.isOpen.uniqueDiffOn hBc hBΩ k hp_sm wk
      exact ⟨Fk, hFk.trans (hwk.mono fun _ hy ↦ by dsimp only at hy ⊢; rw [hy])⟩) hu_rhs
  have hg_cont : ContinuousOn g Ω := hg.continuousOn
  have hg_nn (x : Euc n) (hx : x ∈ Ω) : 0 ≤ g x := by
    have hm := Measure.eqOn_open_of_ae_eq
      ((hug.symm.and hu_nn).mono fun _ ⟨h1, h2⟩ ↦ min_eq_right (h1 ▸ h2)) Ω.isOpen
      (continuous_min.comp_continuousOn (hg_cont.prodMk continuousOn_const)) continuousOn_const hx
    dsimp only at hm; linarith [min_le_left (g x) 0]
  have hg_ball0 : g =ᵐ[volume.restrict (ball x₀ r)] fun _ ↦ (0 : ℝ) :=
    ((ae_restrict_of_ae_restrict_of_subset hrΩ hug).and hball0).mono fun _ ⟨h1, h2⟩ ↦
      h1.symm.trans h2
  have hg_x0 : g x₀ = 0 := Measure.eqOn_open_of_ae_eq hg_ball0 isOpen_ball
    (hg_cont.mono hrΩ) continuousOn_const (mem_ball_self hr)
  have hmem_ball {h : Euc n → ℝ} (hh : ContinuousOn h Ω) {y : Euc n} {R : ℝ}
      (hRΩ : closedBall y R ⊆ Ω) : MemLp h 2 (volume.restrict (ball y R)) :=
    let _ : IsFiniteMeasure (volume.restrict (ball y R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    ((hh.mono (closure_ball_subset_closedBall.trans hRΩ)).memLp_top_restrict_of_subset_isCompact
      ((isCompact_closedBall y R).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall) isOpen_ball.measurableSet subset_closure).mono_exponent
      le_top
  have hΔg (y : Euc n) (hy : y ∈ Ω) : Δ g y = p.eval y * g y := by
    obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hy)
    let B : Opens (Euc n) := ⟨ball y R, isOpen_ball⟩
    have hBle : B ≤ Ω := fun _ hz ↦ hRΩ (ball_subset_closedBall hz)
    have hΔ_cont : ContinuousOn (Δ g) Ω := (hg.of_le (by simp)).continuousOn_laplacian Ω.isOpen
    have hpg_cont : ContinuousOn (fun z ↦ p.eval z * g z) Ω :=
      ((SmoothNonnegPotential.eval_eq_toSmooth_eval p ▸
        p.toSmooth.contDiffOn_eval).continuousOn).mul hg_cont
    have hfg_cont : ContinuousOn (fun z ↦ -Δ g z + p.eval z * g z) Ω := hΔ_cont.neg.add hpg_cont
    have hΔ_lp : MemLp (Δ g) 2 (volume.restrict (B : Set (Euc n))) := hmem_ball hΔ_cont hRΩ
    have hpg_lp : MemLp (fun z ↦ p.eval z * g z) 2 (volume.restrict (B : Set (Euc n))) :=
      hmem_ball hpg_cont hRΩ
    have hfg_lp : MemLp (fun z ↦ -Δ g z + p.eval z * g z) 2 (volume.restrict (B : Set (Euc n))) :=
      hmem_ball hfg_cont hRΩ
    have horth (v : W1p0 volume B 2) : ⟪hfg_lp.toLp _, W1p0.valueL v⟫_ℝ = 0 := by
      have hgreen := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul (mu := volume)
        (Omega := B) ((hg.of_le (by simp)).mono hBle)
        ((W1p.value_restrictL_ae hBle u).trans (ae_restrict_of_ae_restrict_of_subset hBle hug))
        hΔ_lp v
      have hrhs : energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
          (W1p.restrictL hBle u) (v : W1p volume B 2) =
          ∫ x in B, (-p.eval x * g x) * W1p.value (v : W1p volume B 2) x :=
        (energyFormH1_restrictL_eq_setIntegral hBle hu_rhs v).trans <|
          integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hBle hug).mono fun _ hx ↦ by
            dsimp only at hx ⊢; rw [hx])
      have hneg_pg : (∫ x in B, (-p.eval x * g x) * W1p.value (v : W1p volume B 2) x) =
          -∫ x in B, (p.eval x * g x) * W1p.value (v : W1p volume B 2) x := by
        rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      have hadd := integral_add
        (hΔ_lp.neg.integrable_mul (Lp.memLp (W1p.value (v : W1p volume B 2))))
        (hpg_lp.integrable_mul (Lp.memLp (W1p.value (v : W1p volume B 2))))
      rw [W1p0.valueL_apply, MeasureTheory.L2.inner_def]
      refine (integral_congr_ae (g := fun x ↦ -Δ g x * W1p.value (v : W1p volume B 2) x +
          (p.eval x * g x) * W1p.value (v : W1p volume B 2) x) (hfg_lp.coeFn_toLp.mono fun _ hx ↦ by
        rw [RCLike.inner_apply, conj_trivial, hx]
        dsimp only; ring)).trans ?_
      dsimp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply] at hadd
      linarith [hadd, hgreen, hrhs, hneg_pg]
    have h0_lp : hfg_lp.toLp _ = 0 := inner_self_eq_zero.mp <| congrFun
      (W1p0.denseRange_valueL_two.equalizer (innerSL ℝ (hfg_lp.toLp _)).continuous
        continuous_const (funext horth)) (hfg_lp.toLp _)
    have hae_fg : (fun z ↦ -Δ g z + p.eval z * g z) =ᵐ[volume.restrict (ball y R)]
        (0 : Euc n → ℝ) := hfg_lp.coeFn_toLp.symm.trans (h0_lp ▸ Lp.coeFn_zero ℝ 2 _)
    have hy0 := Measure.eqOn_open_of_ae_eq hae_fg isOpen_ball (hfg_cont.mono hBle)
      continuousOn_const (mem_ball_self hR)
    dsimp only [Pi.zero_apply] at hy0; linarith
  have h1_ell := uniformlyEllipticOn_const_one_one (n := Fin n) (Set.univ : Set (Euc n))
  have hconst := eqOn_const_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv_of_isMaxOn
    (u := -g) (a := fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) (b := fun _ ↦ 0) (c := p.eval)
    Ω.isOpen hx₀ hconn (fun x hx ↦ (hg.neg.contDiffAt (Ω.isOpen.mem_nhds hx)).of_le (by simp))
    (fun _ _ ↦ ⟨1, one_pos, Eventually.of_forall fun x ξ ↦ h1_ell.lower_bound (mem_univ x) ξ⟩)
    (fun _ _ ↦ isBoundedUnder_const) (fun _ _ ↦ isBoundedUnder_const) (fun x _ ↦ p.eval_nonneg x)
    (fun _ _ ↦ isBoundedUnder_of ⟨(eLpNorm p.eval ⊤ (volume.restrict ↑Ω)).toReal,
      fun z ↦ eval_le_of_eLpNorm_top_le' hΩ le_rfl z⟩)
    (fun x hx ↦ by
      have hfd2 : fderiv ℝ (fderiv ℝ (-g)) x = -fderiv ℝ (fderiv ℝ g) x := by
        rw [show fderiv ℝ (-g) = -fderiv ℝ g from funext fun _ ↦ fderiv_neg, fderiv_neg]
      have hlap : Δ g x = ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
        rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g
          (EuclideanSpace.basisFun (Fin n) ℝ)) x]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
      have hsum : (∑ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
          fderiv ℝ (fderiv ℝ (-g)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          -Δ g x := by
        rw [hlap, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Matrix.one_apply_ne' hji, zero_mul])
          (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.one_apply_eq, one_mul, hfd2, neg_apply,
          neg_apply]
      rw [hsum, map_zero, add_zero, Pi.neg_apply, hΔg x hx]; linarith)
    (by simp [hg_x0]) (fun x hx ↦ by simp [hg_x0, hg_nn x hx])
  exact (hug.and (ae_restrict_mem Ω.isOpen.measurableSet)).mono fun x ⟨hux, hx⟩ ↦
    hux.trans (neg_eq_zero.mp ((hconst hx).trans (by simp [hg_x0])))

end Papers.arxiv_2605_20004
