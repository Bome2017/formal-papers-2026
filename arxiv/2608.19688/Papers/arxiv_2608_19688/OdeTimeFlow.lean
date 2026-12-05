module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2608_19688.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Autonomous ODE Flows and Smooth Cutoff Localization

Time-dependent non-autonomous ODE flows `odeTimeFlow` on `[0, T]` built on `ODE.nonautFlow`,
smooth compactly supported cutoff localization around trajectory tubes, global trajectory
uniqueness, groupoid identities, $C^{r+1}$ spatial diffeomorphism structure, joint continuity,
and uniform compact-set $C^{r+1}(K)$ derivative bounds.

## Main declarations

- **ODE flow and uniqueness**: `odeTimeFlow`, `IsRegularGlobalOde`,
  `eqOn_Icc_of_hasDerivWithinAt_ode`, `odeTimeFlow_eq_of_traj`, `hasDerivWithinAt_odeTimeFlow`,
  `continuousOn_odeTimeFlow`, `odeTimeFlow_comp`, `odeTimeFlow_inv`.
- **Smooth cutoff localization and regularity**: `exists_bumped_flow_on_open`,
  `exists_bumped_odeTimeFlow_on_compact`, `exists_nonautFlow_deriv_bounds_on_compact`,
  `contDiff_odeTimeFlow`, `isCrDiffeomorph_odeTimeFlow`, `continuousOn_odeTimeFlow_joint`,
  `exists_crNormOn_odeTimeFlow_le`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- `\label{ass:standing}` and `\label{thm:Convergence of first-order one-step methods}` (global
  non-autonomous ODE flow existence, uniqueness, $C^{r+1}$ spatial regularity, compact flow tubes,
  and uniform derivative bounds): `odeTimeFlow`, `IsRegularGlobalOde`, `contDiff_odeTimeFlow`,
  `isCrDiffeomorph_odeTimeFlow`, `continuousOn_odeTimeFlow_joint`,
  `exists_crNormOn_odeTimeFlow_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2608_19688

section NonautonomousOdeFlow

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) (l : ℕ) : iteratedFDeriv ℝ l f₁ x = iteratedFDeriv ℝ l f₂ x := by
  rw [← iteratedFDerivWithin_univ,
    (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds l,
    iteratedFDerivWithin_univ]

/-- Time-evolution flow `odeTimeFlow T g t t₀ x` on `[0, T]` solving `ẋ = g(x, t)`
with initial condition `x(t₀) = x`. -/
@[expose] def odeTimeFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (g : E × ℝ → E) (t t₀ : ℝ) (x : E) : E :=
  ODE.nonautFlow (fun τ y ↦ g (y, τ)) 0 T t₀ x t

theorem odeTimeFlow_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (g : E × ℝ → E) (t t₀ : ℝ) (x : E) :
    odeTimeFlow T g t t₀ x = ODE.nonautFlow (fun τ y ↦ g (y, τ)) 0 T t₀ x t := rfl

@[simp, grind =] theorem odeTimeFlow_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (g : E × ℝ → E) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (x : E) :
    odeTimeFlow T g t₀ t₀ x = x :=
  ODE.nonautFlow_init (fun τ y ↦ g (y, τ)) ht₀ x

/-- Standing $C^{r+1}$ regularity and global trajectory existence on `[0, T]` for `ẋ = g(x, t)`. -/
@[expose] def IsRegularGlobalOde {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (T : ℝ) (g : E × ℝ → E) : Prop :=
  0 < T ∧ ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g (Set.univ ×ˢ Set.Icc 0 T) ∧
    ∀ x₀ : E, ∀ t₀ ∈ Set.Icc 0 T, ∃ γ : ℝ → E,
      ContinuousOn γ (Set.Icc 0 T) ∧ γ t₀ = x₀ ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (g (γ t, t)) (Set.Icc 0 T) t

@[simp, grind =] theorem isRegularGlobalOde_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} :
    IsRegularGlobalOde r T g ↔
      0 < T ∧ ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g (Set.univ ×ˢ Set.Icc 0 T) ∧
        ∀ x₀ : E, ∀ t₀ ∈ Set.Icc 0 T, ∃ γ : ℝ → E,
          ContinuousOn γ (Set.Icc 0 T) ∧ γ t₀ = x₀ ∧
          ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (g (γ t, t)) (Set.Icc 0 T) t := Iff.rfl

private lemma exists_compact_cutoff_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ (δ : ℝ) (ψ : E → ℝ) (K_out : Set E),
      0 < δ ∧ Metric.thickening δ S ⊆ Ω ∧ IsCompact K_out ∧ K_out ⊆ Ω ∧
      ContDiff ℝ ∞ ψ ∧ (∀ z ∈ Metric.thickening (δ / 3) S, ψ z = 1) ∧
      (∀ z ∉ K_out, ψ z = 0) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨δ, hδ, hthick⟩ := hS.exists_thickening_subset_open hΩ hSΩ
  let K_in : Set E := Metric.cthickening (δ / 3) S
  obtain ⟨t_fin, hcov⟩ := hS.cthickening.elim_finite_subcover
    (fun y : K_in ↦ Metric.ball (y : E) (δ / 6)) (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (by positivity)⟩)
  let b : K_in → ContDiffBump (0 : E) := fun _ ↦ ⟨δ / 6, δ / 3, by positivity, by linarith⟩
  let ψ : E → ℝ := fun z ↦ 1 - ∏ y ∈ t_fin, (1 - b y (z - (y : E)))
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    classical
    have hprod : ∀ s : Finset K_in,
        ContDiff ℝ ∞ (fun z : E ↦ ∏ y ∈ s, (1 - b y (z - (y : E)))) := by
      intro s; induction s using Finset.induction_on with
      | empty => simpa using contDiff_const
      | @insert a s ha ih =>
        simpa [Finset.prod_insert ha] using
          (contDiff_const.sub ((b a).contDiff.comp (contDiff_id.sub contDiff_const))).mul ih
    exact contDiff_const.sub (hprod t_fin)
  let K_out : Set E := ⋃ y ∈ t_fin, Metric.closedBall (y : E) (δ / 3)
  refine ⟨δ, ψ, K_out, hδ, hthick, t_fin.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _,
    fun z hz ↦ ?_, hψ_smooth, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨y, _, hy_ball⟩ := Set.mem_iUnion₂.mp hz
    refine hthick (Metric.mem_thickening_iff_infEDist_lt.mpr ?_)
    have hed : edist z (y : E) ≤ ENNReal.ofReal (δ / 3) := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hy_ball)
    calc Metric.infEDist z S ≤ edist z (y : E) + Metric.infEDist (y : E) S :=
          Metric.infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) :=
          add_le_add hed (Metric.mem_cthickening_iff.mp y.2)
      _ < ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
  · obtain ⟨y, hy_mem, hy_ball⟩ := Set.mem_iUnion₂.mp
      (hcov (Metric.thickening_subset_cthickening (δ / 3) S hz))
    have hby : b y (z - (y : E)) = 1 := (b y).one_of_mem_closedBall
      (by rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
          exact (Metric.mem_ball.mp hy_ball).le)
    have hzero : (∏ w ∈ t_fin, (1 - b w (z - (w : E)))) = 0 :=
      Finset.prod_eq_zero hy_mem (by rw [hby, sub_self])
    dsimp only [ψ]; rw [hzero, sub_zero]
  · have hprod1 : (∏ y ∈ t_fin, (1 - b y (z - (y : E)))) = 1 := Finset.prod_eq_one fun y hy ↦ by
      have hnot : z ∉ Metric.closedBall (y : E) (δ / 3) :=
        fun hmem ↦ hz (Set.mem_iUnion₂.mpr ⟨y, hy, hmem⟩)
      have hgt : δ / 3 < dist z (y : E) := lt_of_not_ge (mt Metric.mem_closedBall.mpr hnot)
      have hby0 : b y (z - (y : E)) = 0 := (b y).zero_of_le_dist (by
        rw [dist_zero_right, ← dist_eq_norm]; exact hgt.le)
      rw [hby0, sub_zero]
    dsimp only [ψ]; rw [hprod1, sub_self]

private lemma exists_cutoff_vecField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : E × ℝ → E} (hg : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g (Ω ×ˢ Set.Icc 0 T))
    {S : Set E} (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ (δ : ℝ) (F_bump : ℝ → E → E) (K_lip : ℝ) (M_der : ℕ → ℝ),
      0 < δ ∧ Metric.thickening δ S ⊆ Ω ∧
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ τ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (F_bump τ)) ∧
      (∀ j ≤ r + 1,
        ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F_bump p.1) p.2)
          (Set.Icc 0 T ×ˢ Set.univ)) ∧
      (∀ τ ∈ Set.Icc 0 T, ∀ y ∈ Metric.thickening (δ / 3) S, F_bump τ y = g (y, τ)) ∧
      0 ≤ K_lip ∧ (∀ τ ∈ Set.Icc 0 T, ∀ y z, ‖F_bump τ y - F_bump τ z‖ ≤ K_lip * ‖y - z‖) ∧
      (∀ j ≤ r + 1, 0 ≤ M_der j ∧
        ∀ τ ∈ Set.Icc 0 T, ∀ y, ‖iteratedFDeriv ℝ j (F_bump τ) y‖ ≤ M_der j) := by
  obtain ⟨δ, ψ, K_out, hδ, hthick, hK_out, hK_out_Ω, hψ_smooth, hψ_one, hψ_zero⟩ :=
    exists_compact_cutoff_on_open hΩ hS hSΩ
  let F_bump : ℝ → E → E := fun τ z ↦ ψ z • g (z, τ)
  have hF_open : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump) (Set.Icc 0 T ×ˢ Ω) :=
    (((hψ_smooth.of_le (by simp)).comp contDiff_snd).contDiffOn).smul
      (hg.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩)
  have hF_ext : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump)
      (Set.Icc 0 T ×ˢ K_outᶜ) :=
    (contDiffOn_const (c := (0 : E))).congr fun p hp ↦ by
      simp [F_bump, Function.uncurry, hψ_zero p.2 hp.2]
  have hF_univ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump)
      (Set.Icc 0 T ×ˢ Set.univ) := by
    intro p hp
    by_cases hpΩ : p.2 ∈ Ω
    · refine (hF_open p ⟨hp.1, hpΩ⟩).mono_of_mem_nhdsWithin ?_
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod self_mem_nhdsWithin (hΩ.mem_nhds hpΩ)
    · have hpOut : p.2 ∈ K_outᶜ := fun hmem ↦ hpΩ (hK_out_Ω hmem)
      refine (hF_ext p ⟨hp.1, hpOut⟩).mono_of_mem_nhdsWithin ?_
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod self_mem_nhdsWithin (hK_out.isClosed.isOpen_compl.mem_nhds hpOut)
  have hF_slice : ∀ τ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (F_bump τ) := fun τ hτ ↦ by
    rw [← contDiffOn_univ]
    exact hF_univ.comp
      (((contDiff_const (c := τ)).prodMk (contDiff_id (E := E))).of_le le_top).contDiffOn
      fun _ _ ↦ ⟨hτ, trivial⟩
  have hF_iter : ∀ j ≤ r + 1,
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F_bump p.1) p.2)
        (Set.Icc 0 T ×ˢ Set.univ) := by
    intro j hj
    let ι₂ : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
    let pull : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ℝ × E) E →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ E) E :=
      ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₂
    refine (pull.continuous.comp_continuousOn (hF_univ.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast hj) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ))).congr fun p hp ↦ ?_
    let S_box : Set (ℝ × E) := Set.Icc 0 T ×ˢ Set.univ
    let a : ℝ × E := (p.1, 0)
    have hpre_univ : (⇑ι₂) ⁻¹' ((-a) +ᵥ S_box) = Set.univ := by
      ext y; simp [ι₂, a, S_box, Set.mem_vadd_set_iff_neg_vadd_mem, hp.1]
    have hvadd_eq : (-a) +ᵥ S_box = Set.Icc (-p.1) (T - p.1) ×ˢ Set.univ := by
      ext q; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, S_box, a,
        Prod.fst_add, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hap : a + ι₂ p.2 = p := by ext <;> simp [a, ι₂]
    have hshift_cont : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞)
        (fun q : ℝ × E ↦ Function.uncurry F_bump (a + q)) ((-a) +ᵥ S_box) :=
      hF_univ.comp (contDiff_const.add contDiff_id).contDiffOn fun q hq ↦ by
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hq; exact hq
    have hclm := ContinuousLinearMap.iteratedFDerivWithin_comp_right ι₂ hshift_cont
      (hvadd_eq ▸ (uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ)
      (by rw [hpre_univ]; exact uniqueDiffOn_univ)
      (x := p.2) (by rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, hap]; exact hp)
      (i := j) (by exact_mod_cast hj)
    have hcomp_eq : ((fun q : ℝ × E ↦ Function.uncurry F_bump (a + q)) ∘ ⇑ι₂) = F_bump p.1 := by
      ext y; simp [ι₂, a, Function.uncurry]
    have hshift_eq : iteratedFDerivWithin ℝ j (fun q : ℝ × E ↦ Function.uncurry F_bump (a + q))
        ((-a) +ᵥ S_box) (ι₂ p.2) = iteratedFDerivWithin ℝ j (Function.uncurry F_bump) S_box p := by
      rw [iteratedFDerivWithin_comp_add_left j a (ι₂ p.2), vadd_neg_vadd, hap]
    ext v
    conv_lhs => rw [← iteratedFDerivWithin_univ, ← hpre_univ, ← hcomp_eq, hclm, hshift_eq]
    dsimp only [S_box]; simp [pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
  have hM_exists : ∀ j ≤ r + 1, ∃ M : ℝ, 0 ≤ M ∧
      ∀ τ ∈ Set.Icc 0 T, ∀ y, ‖iteratedFDeriv ℝ j (F_bump τ) y‖ ≤ M := by
    intro j hj
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK_out).exists_bound_of_continuousOn
      ((continuous_norm.comp_continuousOn (hF_iter j hj)).mono
        (Set.prod_mono_right (Set.subset_univ K_out)))
    refine ⟨max C 0, le_max_right C 0, fun τ hτ y ↦ ?_⟩
    by_cases hy : y ∈ K_out
    · exact (by simpa [Function.comp_apply] using hC (τ, y) ⟨hτ, hy⟩ :
        ‖iteratedFDeriv ℝ j (F_bump τ) y‖ ≤ C).trans (le_max_left C 0)
    · have hzero : F_bump τ =ᶠ[𝓝 y] 0 := by
        filter_upwards [hK_out.isClosed.isOpen_compl.mem_nhds hy] with z hz
        simp [F_bump, hψ_zero z hz]
      rw [iteratedFDeriv_eq_of_eventuallyEq hzero j]
      simp [le_max_right C 0]
  choose M_der hM_der using hM_exists
  let M_tot : ℕ → ℝ := fun j ↦ if hj : j ≤ r + 1 then M_der j hj else 0
  have hM_tot : ∀ j ≤ r + 1, 0 ≤ M_tot j ∧
      ∀ τ ∈ Set.Icc 0 T, ∀ y, ‖iteratedFDeriv ℝ j (F_bump τ) y‖ ≤ M_tot j :=
    fun j hj ↦ by simpa [M_tot, hj] using hM_der j hj
  refine ⟨δ, F_bump, M_tot 1, M_tot, hδ, hthick, hF_univ, hF_slice, hF_iter,
    fun τ _ y hy ↦ by simp [F_bump, hψ_one y hy], (hM_tot 1 (Nat.le_add_left 1 r)).1,
    fun τ hτ y z ↦ convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hF_slice τ hτ).differentiable (by simp) w)
      (fun w _ ↦ by rw [← norm_iteratedFDeriv_one]; exact (hM_tot 1 (Nat.le_add_left 1 r)).2 τ hτ w)
      (Set.mem_univ z) (Set.mem_univ y), hM_tot⟩

private lemma nonautFlow_mem_cthickening_of_dist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F_bump : ℝ → E → E} {T K_lip δ η : ℝ} {S : Set E}
    {γ : ℝ → E} {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    (hF_cont : ContinuousOn (Function.uncurry F_bump) (Set.Icc 0 T ×ˢ Set.univ))
    (hLip : ∀ τ ∈ Set.Icc 0 T, ∀ y z, ‖F_bump τ y - F_bump τ z‖ ≤ K_lip * ‖y - z‖)
    (hK_nn : 0 ≤ K_lip) (hη_nn : 0 ≤ η) (hη_bound : η * Real.exp (K_lip * T) ≤ δ / 6)
    (hγ_mem : ∀ τ ∈ Set.Icc 0 T, γ τ ∈ S)
    (hγ_flow : ∀ τ ∈ Set.Icc 0 T, ODE.nonautFlow F_bump 0 T s (γ s) τ = γ τ)
    {y : E} (hyw : dist y (γ s) ≤ η) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    ODE.nonautFlow F_bump 0 T s y τ ∈ Metric.cthickening (δ / 6) S := by
  have hdist : dist (ODE.nonautFlow F_bump 0 T s y τ) (γ τ) ≤ δ / 6 := by
    rw [← hγ_flow τ hτ]
    calc dist (ODE.nonautFlow F_bump 0 T s y τ) (ODE.nonautFlow F_bump 0 T s (γ s) τ)
      _ ≤ dist y (γ s) * Real.exp (K_lip * |τ - s|) :=
          ODE.dist_nonautFlow_self_le hs hτ hF_cont hLip y (γ s)
      _ ≤ η * Real.exp (K_lip * T) := mul_le_mul hyw (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hτ.1, hτ.2, hs.1, hs.2],
            by linarith [hτ.1, hτ.2, hs.1, hs.2]⟩) hK_nn)) (Real.exp_pos _).le hη_nn
      _ ≤ δ / 6 := hη_bound
  refine Metric.mem_cthickening_iff.mpr
    ((Metric.infEDist_le_edist_of_mem (hγ_mem τ hτ)).trans ?_)
  simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist

/-- Uniqueness of $C^1$ trajectories on `[0, T]` under `IsRegularGlobalOde r T g`. -/
theorem eqOn_Icc_of_hasDerivWithinAt_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {γ₁ γ₂ : ℝ → E}
    (hγ₁_cont : ContinuousOn γ₁ (Set.Icc 0 T)) (hγ₂_cont : ContinuousOn γ₂ (Set.Icc 0 T))
    (hγ₁_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ₁ (g (γ₁ t, t)) (Set.Icc 0 T) t)
    (hγ₂_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ₂ (g (γ₂ t, t)) (Set.Icc 0 T) t)
    (hinit : γ₁ t₀ = γ₂ t₀) : Set.EqOn γ₁ γ₂ (Set.Icc 0 T) := by
  let S : Set E := (γ₁ '' Set.Icc 0 T) ∪ (γ₂ '' Set.Icc 0 T)
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hγ₁_cont).union
      (isCompact_Icc.image_of_continuousOn hγ₂_cont)
  obtain ⟨δ, F_bump, K_lip, _, hδ, _, hF_univ, _, _, hagree, _, hLip, _⟩ :=
    exists_cutoff_vecField hg.1 isOpen_univ hg.2.1 hS (Set.subset_univ S)
  have hsub : S ⊆ Metric.thickening (δ / 3) S := Metric.self_subset_thickening (by positivity) S
  have h1 := ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀
    (a := 0) (b := T) (K := K_lip) hF_univ.continuousOn hLip hγ₁_cont rfl fun t ht ↦ by
      rw [hagree t ht (γ₁ t) (hsub (Or.inl (Set.mem_image_of_mem _ ht)))]; exact hγ₁_deriv t ht
  have h2 := ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀
    (a := 0) (b := T) (K := K_lip) hF_univ.continuousOn hLip hγ₂_cont hinit.symm fun t ht ↦ by
      rw [hagree t ht (γ₂ t) (hsub (Or.inr (Set.mem_image_of_mem _ ht)))]; exact hγ₂_deriv t ht
  exact fun t ht ↦ (h1 ht).trans (h2 ht).symm

/-- Any continuous trajectory `γ` on `[0, T]` solving `ẋ = g(x, t)` with `γ(t₀) = x` agrees
with `odeTimeFlow T g t t₀ x` for all `t ∈ [0, T]`. -/
theorem odeTimeFlow_eq_of_traj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) {x : E} {γ : ℝ → E}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 T)) (hγ_init : γ t₀ = x)
    (hγ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt γ (g (γ t, t)) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, odeTimeFlow T g t t₀ x = γ t := by
  have hint : ∀ t ∈ Set.Icc 0 T, γ t = x + ∫ τ in t₀..t, g (γ τ, τ) := fun t ht ↦ by
    have hcont : ContinuousOn (fun τ ↦ g (γ τ, τ)) (Set.Icc 0 T) :=
      hg.2.1.continuousOn.comp (hγ_cont.prodMk continuousOn_id) fun _ hτ ↦ ⟨trivial, hτ⟩
    rcases le_total t₀ t with ht₀t | htt₀
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀t
        (hγ_cont.mono (Set.Icc_subset_Icc ht₀.1 ht.2))
        (fun τ hτ ↦ (hγ_deriv τ ⟨ht₀.1.trans hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt ht₀.1 hτ.1) (lt_of_lt_of_le hτ.2 ht.2)))
        ((hcont.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable)
      rw [hftc, hγ_init, add_sub_cancel]
    · rw [intervalIntegral.integral_symm]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htt₀
        (hγ_cont.mono (Set.Icc_subset_Icc ht.1 ht₀.2))
        (fun τ hτ ↦ (hγ_deriv τ ⟨ht.1.trans hτ.1.le, hτ.2.le.trans ht₀.2⟩).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt ht.1 hτ.1) (lt_of_lt_of_le hτ.2 ht₀.2)))
        ((hcont.mono (Set.uIcc_subset_Icc ht ht₀)).intervalIntegrable)
      rw [hftc, hγ_init]; abel
  have hex : ∃ γ' : ℝ → E, ContinuousOn γ' (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, γ' t = x + ∫ τ in t₀..t, g (γ' τ, τ) := ⟨γ, hγ_cont, hint⟩
  have hflow_eq : (fun t ↦ odeTimeFlow T g t t₀ x) = Classical.choose hex := by
    ext t; rw [odeTimeFlow_def, ODE.nonautFlow_def]; split_ifs; rfl
  obtain ⟨hγ'_cont, hγ'_int⟩ := Classical.choose_spec hex
  have hγ'_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (Classical.choose hex) (g (Classical.choose hex t, t)) (Set.Icc 0 T) t := by
    intro t ht
    have hT0 : (0 : ℝ) ≤ T := hg.1.le
    have hcont : ContinuousOn (fun τ ↦ g (Classical.choose hex τ, τ)) (Set.Icc 0 T) :=
      hg.2.1.continuousOn.comp (hγ'_cont.prodMk continuousOn_id) fun _ hτ ↦ ⟨trivial, hτ⟩
    let q : ℝ → E := fun τ ↦
      g (Classical.choose hex (Set.projIcc 0 T hT0 τ), (Set.projIcc 0 T hT0 τ : ℝ))
    have hq_cont : Continuous q :=
      hcont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT0)))
        fun τ ↦ (Set.projIcc 0 T hT0 τ).2
    have hprim : HasDerivAt (fun r ↦ x + ∫ τ in t₀..r, q τ)
        (g (Classical.choose hex t, t)) t := by
      simpa only [q, Set.projIcc_of_mem hT0 ht] using
        (hq_cont.integral_hasStrictDerivAt t₀ t).hasDerivAt.const_add x
    have hEq : ∀ r ∈ Set.Icc 0 T, Classical.choose hex r = x + ∫ τ in t₀..r, q τ := fun r hr ↦ by
      rw [hγ'_int r hr]
      exact congrArg (x + ·) (intervalIntegral.integral_congr fun τ hτ ↦ by
        simp only [q, Set.projIcc_of_mem hT0 (Set.uIcc_subset_Icc ht₀ hr hτ)])
    exact hprim.hasDerivWithinAt.congr hEq (hEq t ht)
  intro t ht
  rw [congrFun hflow_eq t]
  exact eqOn_Icc_of_hasDerivWithinAt_ode hg ht₀ hγ'_cont hγ_cont hγ'_deriv hγ_deriv
    (by simp [hγ'_int t₀ ht₀, hγ_init]) ht

/-- Along `[0, T]`, `t ↦ odeTimeFlow T g t t₀ x` solves `ẋ = g(x, t)`. -/
theorem hasDerivWithinAt_odeTimeFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (x : E) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ odeTimeFlow T g τ t₀ x)
      (g (odeTimeFlow T g t t₀ x, t)) (Set.Icc 0 T) t := by
  obtain ⟨γ, hγ_cont, hγ_init, hγ_deriv⟩ := hg.2.2 x t₀ ht₀
  have heq := odeTimeFlow_eq_of_traj hg ht₀ hγ_cont hγ_init hγ_deriv
  rw [heq t ht]
  exact (hγ_deriv t ht).congr (fun τ hτ ↦ heq τ hτ) (heq t ht)

/-- Continuity of `t ↦ odeTimeFlow T g t t₀ x` on `[0, T]`. -/
theorem continuousOn_odeTimeFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (x : E) :
    ContinuousOn (fun τ ↦ odeTimeFlow T g τ t₀ x) (Set.Icc 0 T) :=
  fun _ ht ↦ (hasDerivWithinAt_odeTimeFlow hg ht₀ x ht).continuousWithinAt

/-- Flow groupoid property
`odeTimeFlow T g t₂ t₁ (odeTimeFlow T g t₁ t₀ x) = odeTimeFlow T g t₂ t₀ x`. -/
theorem odeTimeFlow_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T)
    (x : E) :
    odeTimeFlow T g t₂ t₁ (odeTimeFlow T g t₁ t₀ x) = odeTimeFlow T g t₂ t₀ x :=
  odeTimeFlow_eq_of_traj hg ht₁ (continuousOn_odeTimeFlow hg ht₀ x) rfl
    (fun _ ht ↦ hasDerivWithinAt_odeTimeFlow hg ht₀ x ht) t₂ ht₂

/-- Inverse flow identity `odeTimeFlow T g t₀ t (odeTimeFlow T g t t₀ x) = x`. -/
theorem odeTimeFlow_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) (x : E) :
    odeTimeFlow T g t₀ t (odeTimeFlow T g t t₀ x) = x := by
  rw [odeTimeFlow_comp hg ht₀ ht ht₀ x, odeTimeFlow_self T g ht₀ x]

/-- Smooth cutoff localization of a flow family `Φ` defined on an open invariant domain `Ω`:
given compact `K ⊆ Ω`, constructs an open neighborhood `W` (`K ⊆ W ⊆ Ω`) and a globally
Lipschitz, uniformly $C^{r+1}$-bounded bumped vector field `F_bump` agreeing with `g` along `W`
whose global flow `ODE.nonautFlow F_bump 0 T` coincides with `Φ` on `W` over `[0, T]`. -/
theorem exists_bumped_flow_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} (hT : 0 < T) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : E × ℝ → E} (hg : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) g (Ω ×ˢ Set.Icc 0 T))
    (Φ : ℝ → ℝ → E → E)
    (hΦ_cont : ∀ x ∈ Ω, ∀ s ∈ Set.Icc 0 T, ContinuousOn (fun τ ↦ Φ τ s x) (Set.Icc 0 T))
    (hΦ_init : ∀ x ∈ Ω, ∀ s ∈ Set.Icc 0 T, Φ s s x = x)
    (hΦ_mem : ∀ x ∈ Ω, ∀ s ∈ Set.Icc 0 T, ∀ τ ∈ Set.Icc 0 T, Φ τ s x ∈ Ω)
    (hΦ_deriv : ∀ x ∈ Ω, ∀ s ∈ Set.Icc 0 T, ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun u ↦ Φ u s x) (g (Φ τ s x, τ)) (Set.Icc 0 T) τ)
    (hΦ_uniq : ∀ y ∈ Ω, ∀ s ∈ Set.Icc 0 T, ∀ γ : ℝ → E,
      ContinuousOn γ (Set.Icc 0 T) → γ s = y → (∀ τ ∈ Set.Icc 0 T, γ τ ∈ Ω) →
      (∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt γ (g (γ τ, τ)) (Set.Icc 0 T) τ) →
      ∀ t ∈ Set.Icc 0 T, Φ t s y = γ t)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ (W : Set E) (F_bump : ℝ → E → E) (K_lip : ℝ) (M_der : ℕ → ℝ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ Ω ∧
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ τ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (F_bump τ)) ∧
      (∀ j ≤ r + 1, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F_bump p.1) p.2)
        (Set.Icc 0 T ×ˢ Set.univ)) ∧
      0 ≤ K_lip ∧ (∀ τ ∈ Set.Icc 0 T, ∀ y z, ‖F_bump τ y - F_bump τ z‖ ≤ K_lip * ‖y - z‖) ∧
      (∀ j ≤ r + 1, 0 ≤ M_der j ∧ ∀ τ ∈ Set.Icc 0 T, ∀ y,
        ‖iteratedFDeriv ℝ j (F_bump τ) y‖ ≤ M_der j) ∧
      (∀ τ ∈ Set.Icc 0 T, ∀ z ∈ W, F_bump τ z = g (z, τ)) ∧
      (∀ z ∈ W, ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        Φ t t₀ z = ODE.nonautFlow F_bump 0 T t₀ z t) := by
  let K_prod : Set (E × ℝ) := K ×ˢ Set.Icc 0 T
  have htube : ∀ p : K_prod, ∃ (η ρ : ℝ) (C : Set E), 0 < η ∧ 0 < ρ ∧ IsCompact C ∧ C ⊆ Ω ∧
      ∀ y ∈ Metric.ball p.1.1 η, ∀ s ∈ Set.Icc 0 T ∩ Metric.ball p.1.2 ρ,
        ∀ t ∈ Set.Icc 0 T, Φ t s y ∈ C := by
    rintro ⟨⟨x₀, t₀⟩, ⟨hx₀K, ht₀⟩⟩
    have hx₀Ω : x₀ ∈ Ω := hKΩ hx₀K
    let γ : ℝ → E := fun τ ↦ Φ τ t₀ x₀
    let S : Set E := γ '' Set.Icc 0 T
    have hS : IsCompact S := isCompact_Icc.image_of_continuousOn (hΦ_cont x₀ hx₀Ω t₀ ht₀)
    have hSΩ : S ⊆ Ω := by rintro _ ⟨τ, hτ, rfl⟩; exact hΦ_mem x₀ hx₀Ω t₀ ht₀ τ hτ
    obtain ⟨δ, F_bump, K_lip, _, hδ, hthick, hF_univ, _, _, hagree, hK_nn, hLip, _⟩ :=
      exists_cutoff_vecField hT hΩ hg hS hSΩ
    let η : ℝ := (δ / 3) / (4 * Real.exp (K_lip * T))
    have hη : 0 < η := by positivity
    obtain ⟨ρ, hρ, hρ_cont⟩ :=
      Metric.continuousWithinAt_iff.mp (hΦ_cont x₀ hx₀Ω t₀ ht₀ t₀ ht₀) η hη
    refine ⟨η, ρ, Metric.cthickening (δ / 6) S, hη, hρ, hS.cthickening,
      (Metric.cthickening_subset_thickening (δ₁ := ⟨δ / 6, by positivity⟩)
        (by change δ / 6 < δ; linarith) S).trans hthick, fun y hy s hs t ht ↦ ?_⟩
    have hys : dist y (γ s) ≤ 2 * η := by
      calc dist y (γ s) ≤ dist y x₀ + dist (γ s) x₀ :=
            (dist_triangle y x₀ (γ s)).trans_eq (by rw [dist_comm x₀ (γ s)])
        _ ≤ η + η := add_le_add (Metric.mem_ball.mp hy).le
            ((hΦ_init x₀ hx₀Ω t₀ ht₀) ▸ (hρ_cont hs.1 hs.2).le)
        _ = 2 * η := by ring
    have hγ_flow : ∀ τ ∈ Set.Icc 0 T, ODE.nonautFlow F_bump 0 T s (γ s) τ = γ τ := fun τ hτ ↦
      (ODE.eq_nonautFlow_of_hasDerivWithinAt hs.1 hF_univ.continuousOn hLip
        (hΦ_cont x₀ hx₀Ω t₀ ht₀) rfl (fun u hu ↦ by
          rw [hagree u hu (γ u) (Metric.self_subset_thickening (by positivity) S
            (Set.mem_image_of_mem _ hu))]
          exact hΦ_deriv x₀ hx₀Ω t₀ ht₀ u hu) hτ).symm
    have h2η : (2 * η) * Real.exp (K_lip * T) ≤ δ / 6 := by
      dsimp only [η]; have hexp : Real.exp (K_lip * T) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp]; linarith
    have hcthick : ∀ τ ∈ Set.Icc 0 T,
        ODE.nonautFlow F_bump 0 T s y τ ∈ Metric.cthickening (δ / 6) S := fun τ hτ ↦
      nonautFlow_mem_cthickening_of_dist hs.1 hF_univ.continuousOn hLip hK_nn (by positivity)
        h2η (fun u hu ↦ Set.mem_image_of_mem _ hu) hγ_flow hys hτ
    have hthick3 : ∀ τ ∈ Set.Icc 0 T,
        ODE.nonautFlow F_bump 0 T s y τ ∈ Metric.thickening (δ / 3) S :=
      fun τ hτ ↦ Metric.cthickening_subset_thickening (δ₁ := ⟨δ / 6, by positivity⟩)
        (by change δ / 6 < δ / 3; linarith) S (hcthick τ hτ)
    have hmemΩ : ∀ τ ∈ Set.Icc 0 T, ODE.nonautFlow F_bump 0 T s y τ ∈ Ω := fun τ hτ ↦
      hthick (Metric.thickening_mono (by linarith : δ / 3 ≤ δ) S (hthick3 τ hτ))
    have hflow_eq : Φ t s y = ODE.nonautFlow F_bump 0 T s y t := by
      refine hΦ_uniq y (by simpa [ODE.nonautFlow_init F_bump hs.1 y] using hmemΩ s hs.1) s hs.1 _
        (ODE.continuousOn_nonautFlow hs.1 hF_univ.continuousOn hLip y)
        (ODE.nonautFlow_init F_bump hs.1 y) hmemΩ (fun τ hτ ↦ ?_) t ht
      rw [← hagree τ hτ _ (hthick3 τ hτ)]
      exact ODE.hasDerivWithinAt_nonautFlow hs.1 hF_univ.continuousOn hLip y hτ
    rw [hflow_eq]; exact hcthick t ht
  choose η ρ C hη hρ hC hCΩ hC_mem using htube
  obtain ⟨t_cov, hcov⟩ := (hK.prod isCompact_Icc).elim_finite_subcover
    (fun p : K_prod ↦ Metric.ball p.1.1 (η p) ×ˢ Metric.ball p.1.2 (ρ p))
    (fun _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball)
    (fun p hp ↦ Set.mem_iUnion.mpr ⟨⟨p, hp⟩,
      ⟨Metric.mem_ball_self (hη ⟨p, hp⟩), Metric.mem_ball_self (hρ ⟨p, hp⟩)⟩⟩)
  let S_all : Set E := ⋃ p ∈ t_cov, C p
  have hS_all : IsCompact S_all := t_cov.isCompact_biUnion fun p _ ↦ hC p
  obtain ⟨δ_all, F_all, K_all, M_all, hδ_all, hthick_all, hF_all_univ, hF_all_slice, hF_all_iter,
      hagree_all, hK_all_nn, hLip_all, hM_all⟩ :=
    exists_cutoff_vecField hT hΩ hg hS_all (Set.iUnion₂_subset fun p _ ↦ hCΩ p)
  let η_all : ℝ := (δ_all / 3) / (2 * Real.exp (K_all * T))
  have hη_all : 0 < η_all := by positivity
  have hw_thick : ∀ z ∈ Metric.thickening η_all K ∩ Ω,
      ∀ t₀ ∈ Set.Icc 0 T, ∀ τ ∈ Set.Icc 0 T,
        ODE.nonautFlow F_all 0 T t₀ z τ ∈ Metric.thickening (δ_all / 3) S_all := by
    intro z hz t₀ ht₀ τ hτ
    obtain ⟨y, hyK, hyz⟩ := Metric.mem_thickening_iff.mp hz.1
    have hy_in_S : ∀ u ∈ Set.Icc 0 T, Φ u t₀ y ∈ S_all := fun u hu ↦ by
      obtain ⟨p, hp_mem, hp_ball⟩ := Set.mem_iUnion₂.mp (hcov (Set.mk_mem_prod hyK ht₀))
      exact Set.mem_iUnion₂.mpr ⟨p, hp_mem, hC_mem p y hp_ball.1 t₀ ⟨ht₀, hp_ball.2⟩ u hu⟩
    have hy_flow : ∀ u ∈ Set.Icc 0 T, ODE.nonautFlow F_all 0 T t₀ (Φ t₀ t₀ y) u = Φ u t₀ y := by
      rw [hΦ_init y (hKΩ hyK) t₀ ht₀]
      refine fun u hu ↦ (ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀ hF_all_univ.continuousOn hLip_all
        (hΦ_cont y (hKΩ hyK) t₀ ht₀) (hΦ_init y (hKΩ hyK) t₀ ht₀) (fun v hv ↦ ?_) hu).symm
      rw [hagree_all v hv _ (Metric.self_subset_thickening (by positivity) S_all (hy_in_S v hv))]
      exact hΦ_deriv y (hKΩ hyK) t₀ ht₀ v hv
    have hη_bound : η_all * Real.exp (K_all * T) ≤ δ_all / 6 := by
      dsimp only [η_all]; have hexp : Real.exp (K_all * T) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp]; linarith
    have hz_cthick := nonautFlow_mem_cthickening_of_dist ht₀ hF_all_univ.continuousOn hLip_all
      hK_all_nn hη_all.le hη_bound hy_in_S hy_flow
      (by simpa [hΦ_init y (hKΩ hyK) t₀ ht₀] using hyz.le) hτ
    exact Metric.cthickening_subset_thickening (δ₁ := ⟨δ_all / 6, by positivity⟩)
      (by change δ_all / 6 < δ_all / 3; linarith) S_all hz_cthick
  refine ⟨Metric.thickening η_all K ∩ Ω, F_all, K_all, M_all, Metric.isOpen_thickening.inter hΩ,
    fun z hz ↦ ⟨Metric.self_subset_thickening hη_all K hz, hKΩ hz⟩, Set.inter_subset_right,
    hF_all_univ, hF_all_slice, hF_all_iter, hK_all_nn, hLip_all, hM_all,
    fun τ hτ z hz ↦ ?_, fun z hz t₀ ht₀ t ht ↦ ?_⟩
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
    have hz_mem := hw_thick z hz 0 h0 0 h0
    rw [ODE.nonautFlow_init F_all h0 z] at hz_mem
    exact hagree_all τ hτ z hz_mem
  · refine hΦ_uniq z hz.2 t₀ ht₀ _
      (ODE.continuousOn_nonautFlow ht₀ hF_all_univ.continuousOn hLip_all z)
      (ODE.nonautFlow_init F_all ht₀ z)
      (fun τ hτ ↦ hthick_all (Metric.thickening_mono (by linarith : δ_all / 3 ≤ δ_all) S_all
        (hw_thick z hz t₀ ht₀ τ hτ)))
      (fun τ hτ ↦ ?_) t ht
    rw [← hagree_all τ hτ _ (hw_thick z hz t₀ ht₀ τ hτ)]
    exact ODE.hasDerivWithinAt_nonautFlow ht₀ hF_all_univ.continuousOn hLip_all z hτ

/-- Smooth cutoff localization of `odeTimeFlow T g` around a compact set `K ⊆ E`. -/
theorem exists_bumped_odeTimeFlow_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {K : Set E} (hK : IsCompact K) :
    ∃ (W : Set E) (F_bump : ℝ → E → E) (K_lip : ℝ) (M_der : ℕ → ℝ),
      IsOpen W ∧ K ⊆ W ∧
      ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ τ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (F_bump τ)) ∧
      (∀ j ≤ r + 1, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F_bump p.1) p.2)
        (Set.Icc 0 T ×ˢ Set.univ)) ∧
      0 ≤ K_lip ∧ (∀ τ ∈ Set.Icc 0 T, ∀ y z, ‖F_bump τ y - F_bump τ z‖ ≤ K_lip * ‖y - z‖) ∧
      (∀ j ≤ r + 1, 0 ≤ M_der j ∧ ∀ τ ∈ Set.Icc 0 T, ∀ y,
        ‖iteratedFDeriv ℝ j (F_bump τ) y‖ ≤ M_der j) ∧
      (∀ τ ∈ Set.Icc 0 T, ∀ z ∈ W, F_bump τ z = g (z, τ)) ∧
      (∀ z ∈ W, ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
        odeTimeFlow T g t t₀ z = ODE.nonautFlow F_bump 0 T t₀ z t) := by
  obtain ⟨W, F_bump, K_lip, M_der, hW, hKW, _, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_bumped_flow_on_open hg.1 isOpen_univ hg.2.1 (odeTimeFlow T g)
      (fun x _ _ hs ↦ continuousOn_odeTimeFlow hg hs x)
      (fun x _ _ hs ↦ odeTimeFlow_self T g hs x) (fun _ _ _ _ _ _ ↦ trivial)
      (fun x _ _ hs _ hτ ↦ hasDerivWithinAt_odeTimeFlow hg hs x hτ)
      (fun _ _ _ hs _ hc hi _ hd ↦ odeTimeFlow_eq_of_traj hg hs hc hi hd)
      hK (Set.subset_univ K)
  exact ⟨W, F_bump, K_lip, M_der, hW, hKW, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Smooth $C^{r+1}$ dependence of `odeTimeFlow T g t t₀` on the initial state `x`. -/
theorem contDiff_odeTimeFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (odeTimeFlow T g t t₀) := by
  rw [← contDiffOn_univ]
  intro x _
  obtain ⟨W, F_bump, _, _, hW, hxW, _, hF_slice, hF_iter, _, hLip, _, _, hagree⟩ :=
    exists_bumped_odeTimeFlow_on_compact hg isCompact_singleton
  have hflow_cont : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun z : E ↦ ODE.nonautFlow F_bump 0 T t₀ z t) :=
    ODE.contDiff_nonautFlow (n := (r : ℕ∞)) ht₀ ht (by exact_mod_cast hF_slice)
      (fun k hk ↦ hF_iter k (by exact_mod_cast hk)) hLip
  refine (hflow_cont.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_
    (hagree x (hxW rfl) t₀ ht₀ t ht)).mono (Set.subset_univ _)
  filter_upwards [nhdsWithin_le_nhds (hW.mem_nhds (hxW rfl))] with z hz
  exact hagree z hz t₀ ht₀ t ht

/-- For every `t₀, t ∈ [0, T]`, `odeTimeFlow T g t t₀` is a global $C^{r+1}$ diffeomorphism. -/
theorem isCrDiffeomorph_odeTimeFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    IsCrDiffeomorph (r + 1) (odeTimeFlow T g t t₀) :=
  ⟨contDiff_odeTimeFlow hg ht₀ ht, odeTimeFlow T g t₀ t, contDiff_odeTimeFlow hg ht ht₀,
    fun x ↦ odeTimeFlow_inv hg ht₀ ht x, fun x ↦ odeTimeFlow_inv hg ht ht₀ x⟩

/-- Joint continuity of `(t, t₀, x) ↦ odeTimeFlow T g t t₀ x` on `[0, T] × [0, T] × E`. -/
theorem continuousOn_odeTimeFlow_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g) :
    ContinuousOn (fun p : ℝ × ℝ × E ↦ odeTimeFlow T g p.1 p.2.1 p.2.2)
      (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) := by
  rintro ⟨t, t₀, x⟩ ⟨ht, ht₀, _⟩
  obtain ⟨W, F_bump, K_lip, M_der, hW, hxW, hF_univ, _, _, hK_nn, hLip, hM, _, hagree⟩ :=
    exists_bumped_odeTimeFlow_on_compact hg (isCompact_singleton (x := x))
  have hjoint_bump : ContinuousOn
      (fun q : ℝ × ℝ × E ↦ ODE.nonautFlow F_bump 0 T q.2.1 q.2.2 q.1)
      (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) := by
    rw [Metric.continuousOn_iff]
    rintro ⟨s₁, s₀, z⟩ ⟨hs₁, hs₀, _⟩ ε hε
    let L : ℝ := M_der 0 + Real.exp (K_lip * T) + M_der 0 * Real.exp (K_lip * T) + 1
    have hM0 := (hM 0 (Nat.zero_le _)).1
    have hL : 0 < L := by dsimp only [L]; positivity
    refine ⟨ε / L, div_pos hε hL, ?_⟩
    rintro ⟨u₁, u₀, y⟩ ⟨hu₁, hu₀, _⟩ hdist
    have hd1 : dist u₁ s₁ < ε / L := (le_max_left _ _).trans_lt hdist
    have hd0 : dist u₀ s₀ < ε / L := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hdist
    have hdy : dist y z < ε / L := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hdist
    have h_u1_s1 : dist (ODE.nonautFlow F_bump 0 T u₀ y u₁)
        (ODE.nonautFlow F_bump 0 T u₀ y s₁) ≤ M_der 0 * dist u₁ s₁ := by
      have hF_traj : ContinuousOn
          (fun τ ↦ F_bump τ (ODE.nonautFlow F_bump 0 T u₀ y τ)) (Set.Icc 0 T) :=
        hF_univ.continuousOn.comp
          (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow hu₀ hF_univ.continuousOn hLip y))
          fun _ hτ ↦ ⟨hτ, trivial⟩
      have hint_sub : (∫ τ in u₀..u₁, F_bump τ (ODE.nonautFlow F_bump 0 T u₀ y τ)) -
          (∫ τ in u₀..s₁, F_bump τ (ODE.nonautFlow F_bump 0 T u₀ y τ)) =
          ∫ τ in s₁..u₁, F_bump τ (ODE.nonautFlow F_bump 0 T u₀ y τ) :=
        intervalIntegral.integral_interval_sub_left
          ((hF_traj.mono (Set.uIcc_subset_Icc hu₀ hu₁)).intervalIntegrable)
          ((hF_traj.mono (Set.uIcc_subset_Icc hu₀ hs₁)).intervalIntegrable)
      rw [dist_eq_norm, ODE.nonautFlow_eq_integral hu₀ hF_univ.continuousOn hLip y hu₁,
        ODE.nonautFlow_eq_integral hu₀ hF_univ.continuousOn hLip y hs₁,
        add_sub_add_left_eq_sub, hint_sub, Real.dist_eq]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (E := E) (F := E)]
      exact (hM 0 (Nat.zero_le _)).2 τ (Set.uIcc_subset_Icc hs₁ hu₁ (Set.uIoc_subset_uIcc hτ)) _
    have h_y_z : dist (ODE.nonautFlow F_bump 0 T u₀ y s₁)
        (ODE.nonautFlow F_bump 0 T u₀ z s₁) ≤ dist y z * Real.exp (K_lip * T) :=
      (ODE.dist_nonautFlow_self_le hu₀ hs₁ hF_univ.continuousOn hLip y z).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hs₁.1, hs₁.2, hu₀.1, hu₀.2],
            by linarith [hs₁.1, hs₁.2, hu₀.1, hu₀.2]⟩) hK_nn)) dist_nonneg)
    have h_u0_s0 : dist (ODE.nonautFlow F_bump 0 T u₀ z s₁)
        (ODE.nonautFlow F_bump 0 T s₀ z s₁) ≤ M_der 0 * dist u₀ s₀ * Real.exp (K_lip * T) := by
      rw [← ODE.nonautFlow_comp hu₀ hs₀ hs₁ hF_univ.continuousOn hLip z]
      refine (ODE.dist_nonautFlow_self_le hs₀ hs₁ hF_univ.continuousOn hLip _ z).trans ?_
      have hstep : dist (ODE.nonautFlow F_bump 0 T u₀ z s₀) z ≤ M_der 0 * dist u₀ s₀ := by
        rw [dist_eq_norm, ODE.nonautFlow_eq_integral hu₀ hF_univ.continuousOn hLip z hs₀,
          add_sub_cancel_left, Real.dist_eq, abs_sub_comm]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
        rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (E := E) (F := E)]
        exact (hM 0 (Nat.zero_le _)).2 τ
          (Set.uIcc_subset_Icc hu₀ hs₀ (Set.uIoc_subset_uIcc hτ)) _
      exact mul_le_mul hstep (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hs₁.1, hs₁.2, hs₀.1, hs₀.2],
          by linarith [hs₁.1, hs₁.2, hs₀.1, hs₀.2]⟩) hK_nn))
        (Real.exp_pos _).le (mul_nonneg hM0 dist_nonneg)
    calc dist (ODE.nonautFlow F_bump 0 T u₀ y u₁) (ODE.nonautFlow F_bump 0 T s₀ z s₁)
      _ ≤ dist (ODE.nonautFlow F_bump 0 T u₀ y u₁) (ODE.nonautFlow F_bump 0 T u₀ y s₁) +
          dist (ODE.nonautFlow F_bump 0 T u₀ y s₁) (ODE.nonautFlow F_bump 0 T s₀ z s₁) :=
          dist_triangle _ _ _
      _ ≤ dist (ODE.nonautFlow F_bump 0 T u₀ y u₁) (ODE.nonautFlow F_bump 0 T u₀ y s₁) +
          (dist (ODE.nonautFlow F_bump 0 T u₀ y s₁) (ODE.nonautFlow F_bump 0 T u₀ z s₁) +
           dist (ODE.nonautFlow F_bump 0 T u₀ z s₁) (ODE.nonautFlow F_bump 0 T s₀ z s₁)) :=
          add_le_add_right (dist_triangle _ _ _) _
      _ ≤ M_der 0 * (ε / L) +
          ((ε / L) * Real.exp (K_lip * T) + M_der 0 * (ε / L) * Real.exp (K_lip * T)) :=
          add_le_add (h_u1_s1.trans (mul_le_mul_of_nonneg_left hd1.le hM0))
            (add_le_add (h_y_z.trans (mul_le_mul_of_nonneg_right hdy.le (Real.exp_pos _).le))
              (h_u0_s0.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd0.le hM0) (Real.exp_pos _).le)))
      _ < L * (ε / L) := by dsimp only [L]; have : 0 < ε / L := div_pos hε hL; linarith
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hnhds : (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ W)) ∈
      nhdsWithin (t, t₀, x) (Set.Icc 0 T ×ˢ (Set.Icc 0 T ×ˢ Set.univ)) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_mem_prod self_mem_nhdsWithin
      (Filter.prod_mem_prod self_mem_nhdsWithin (hW.mem_nhds (hxW rfl)))
  refine (((hjoint_bump.mono
      (Set.prod_mono_right (Set.prod_mono_right (Set.subset_univ W))))
      (t, t₀, x) ⟨ht, ht₀, hxW rfl⟩).congr
    (fun q hq ↦ hagree q.2.2 hq.2.2 q.2.1 hq.2.1 q.1 hq.1)
    (hagree x (hxW rfl) t₀ ht₀ t ht)).mono_of_mem_nhdsWithin hnhds

/-- Uniform spatial derivative bounds up to order `r + 1` on `[0, T] × [0, T] × K` for a
globally Lipschitz, bounded $C^{r+1}$ time-dependent vector field `F_bump`. -/
theorem exists_nonautFlow_deriv_bounds_on_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {r : ℕ} {T K_lip : ℝ} (hT : 0 < T) (hK_nn : 0 ≤ K_lip)
    {F_bump : ℝ → E → E}
    (hF_univ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hF_slice : ∀ τ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (F_bump τ))
    (hF_iter : ∀ j ≤ r + 1, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F_bump p.1) p.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hLip : ∀ τ ∈ Set.Icc 0 T, ∀ y z, ‖F_bump τ y - F_bump τ z‖ ≤ K_lip * ‖y - z‖)
    {M0 : ℝ} (hM0_nn : 0 ≤ M0) (hM0 : ∀ τ ∈ Set.Icc 0 T, ∀ y, ‖F_bump τ y‖ ≤ M0)
    {K : Set E} (hK : IsCompact K) :
    ∃ B_der : ℝ, 0 < B_der ∧ ∀ l ≤ r + 1, ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      ∀ x ∈ K, ‖iteratedFDeriv ℝ l (fun z : E ↦ ODE.nonautFlow F_bump 0 T t₀ z t) x‖ ≤ B_der := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R : ℝ := max R₀ 0 + M0 * T
  let K_back : Set E := Metric.closedBall 0 R
  have hback_mem : ∀ t₀ ∈ Set.Icc 0 T, ∀ x ∈ K, ODE.nonautFlow F_bump 0 T t₀ x 0 ∈ K_back := by
    intro t₀ ht₀ x hx; rw [Metric.mem_closedBall, dist_zero_right,
      ODE.nonautFlow_eq_integral ht₀ hF_univ.continuousOn hLip x h0]
    have hx_le : ‖x‖ ≤ max R₀ 0 := (by simpa using hR₀ x hx : ‖x‖ ≤ R₀).trans (le_max_left R₀ 0)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ ↦ F_bump τ (ODE.nonautFlow F_bump 0 T t₀ x τ)) fun τ hτ ↦
      hM0 τ (Set.uIcc_subset_Icc ht₀ h0 (Set.uIoc_subset_uIcc hτ)) _
    have habs : |0 - t₀| ≤ T := by rw [zero_sub, abs_neg, abs_of_nonneg ht₀.1]; exact ht₀.2
    exact (norm_add_le _ _).trans
      (add_le_add hx_le (hint.trans (mul_le_mul_of_nonneg_left habs hM0_nn)))
  let Φ₀ : E → C(Set.Icc 0 T, E) := fun z ↦
    ⟨fun s : Set.Icc 0 T ↦ ODE.nonautFlow F_bump 0 T 0 z s,
      (ODE.continuousOn_nonautFlow h0 hF_univ.continuousOn hLip z).comp_continuous
        continuous_subtype_val fun s ↦ s.2⟩
  have hΦ₀ : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) Φ₀ :=
    ODE.contDiff_nonautFlow_path (n := (r : ℕ∞)) h0 hF_univ.continuousOn
      (by exact_mod_cast hF_slice) (fun k hk ↦ hF_iter k (by exact_mod_cast hk)) hLip
  let M_f : ℝ := crNormOn (r + 1) K_back Φ₀
  have hMf_nn : 0 ≤ M_f := crNormOn_nonneg (r + 1) K_back Φ₀
  have hMf : ∀ j ≤ r + 1, ∀ s ∈ Set.Icc 0 T, ∀ y ∈ K_back,
      ‖iteratedFDeriv ℝ j (fun z : E ↦ ODE.nonautFlow F_bump 0 T 0 z s) y‖ ≤ M_f := by
    intro j hj s hs y hy
    let ev : C(Set.Icc 0 T, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Set.Icc 0 T)
    have hev_norm : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
      (ContinuousMap.norm_coe_le_norm u _).trans (by rw [one_mul])
    have hcomp : (fun z : E ↦ ODE.nonautFlow F_bump 0 T 0 z s) = ⇑ev ∘ Φ₀ := rfl
    rw [hcomp, ev.iteratedFDeriv_comp_left hΦ₀.contDiffAt (by exact_mod_cast hj)]
    exact (ev.norm_compContinuousMultilinearMap_le _).trans ((mul_le_mul hev_norm
      (norm_iteratedFDeriv_le_crNormOn_of_contDiff (isCompact_closedBall 0 R) hΦ₀ hj hy)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hinv : ∀ m ≤ r, ∃ D_m : ℝ, 1 ≤ D_m ∧ ∀ i ≤ m, ∀ t₀ ∈ Set.Icc 0 T, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ (i + 1) (fun z : E ↦ ODE.nonautFlow F_bump 0 T t₀ z 0) x‖ ≤ D_m := by
    let B_c : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.compL ℝ E E E
    have hBc : ‖B_c‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun L₂ ↦
        (L₁.opNorm_comp_le L₂).trans (by rw [one_mul])
    intro m hm; induction m with
    | zero =>
      refine ⟨Real.exp (K_lip * T), Real.one_le_exp (mul_nonneg hK_nn hT.le),
        fun i hi t₀ ht₀ x _ ↦ ?_⟩
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; rw [norm_iteratedFDeriv_one]
      exact (ODE.norm_fderiv_nonautFlow_le ht₀ h0 hF_univ.continuousOn hLip x).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [ht₀.1, ht₀.2], by linarith [ht₀.1, ht₀.2]⟩) hK_nn))
    | succ m ih =>
      obtain ⟨D_m, hDm1, hDm⟩ := ih (Nat.le_of_succ_le hm)
      let C_s : ℝ := Real.exp (K_lip * T) * ∑ i ∈ Finset.Icc 1 (m + 1),
        ((m + 1).choose i : ℝ) * (i.factorial : ℝ) * M_f * D_m ^ (i + 1)
      refine ⟨max D_m C_s, hDm1.trans (le_max_left _ _), fun i hi t₀ ht₀ x hx ↦ ?_⟩
      by_cases him : i ≤ m
      · exact (hDm i him t₀ ht₀ x hx).trans (le_max_left _ _)
      · obtain rfl : i = m + 1 := by omega
        let f : E → E := fun z ↦ ODE.nonautFlow F_bump 0 T 0 z t₀
        let g : E → E := fun z ↦ ODE.nonautFlow F_bump 0 T t₀ z 0
        have hf : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f := ODE.contDiff_nonautFlow (n := (r : ℕ∞)) h0 ht₀
          (by exact_mod_cast hF_slice) (fun k hk ↦ hF_iter k (by exact_mod_cast hk)) hLip
        have hg : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) g := ODE.contDiff_nonautFlow (n := (r : ℕ∞)) ht₀ h0
          (by exact_mod_cast hF_slice) (fun k hk ↦ hF_iter k (by exact_mod_cast hk)) hLip
        let P : E → E →L[ℝ] E := fun y ↦ fderiv ℝ f (g y)
        let Q : E → E →L[ℝ] E := fun y ↦ fderiv ℝ g y
        have hPQ : ∀ y : E, (P y).comp (Q y) = ContinuousLinearMap.id ℝ E := fun y ↦
          ((((hf.differentiable (by simp) (g y)).hasFDerivAt).comp y
            ((hg.differentiable (by simp) y).hasFDerivAt)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun z ↦
              (ODE.nonautFlow_inv ht₀ h0 hF_univ.continuousOn hLip z).symm)).fderiv.symm.trans
            (hasFDerivAt_id y).fderiv
        have hQP : (Q x).comp (P x) = ContinuousLinearMap.id ℝ E :=
          (congrArg (fun y ↦ (fderiv ℝ g y).comp (fderiv ℝ f (g x)))
            (ODE.nonautFlow_inv ht₀ h0 hF_univ.continuousOn hLip x).symm).trans
            (((((hg.differentiable (by simp) (f (g x))).hasFDerivAt).comp (g x)
              ((hf.differentiable (by simp) (g x)).hasFDerivAt)).congr_of_eventuallyEq
              (Filter.Eventually.of_forall fun z ↦
                (ODE.nonautFlow_inv h0 ht₀ hF_univ.continuousOn hLip z).symm)).fderiv.symm.trans
              (hasFDerivAt_id (g x)).fderiv)
        have hP_c : ContDiff ℝ (r : ℕ∞) P :=
          (hf.fderiv_right (by norm_cast)).comp (hg.of_le (Nat.cast_le.mpr (Nat.le_succ r)))
        have hQ_c : ContDiff ℝ (r : ℕ∞) Q := hg.fderiv_right (by norm_cast)
        have hsub_d : iteratedFDeriv ℝ (m + 1) (fun y : E ↦ B_c (P y - P x) (Q y)) x =
            -(B_c (P x)).compContinuousMultilinearMap (iteratedFDeriv ℝ (m + 1) Q x) := by
          rw [show (fun y : E ↦ B_c (P y - P x) (Q y)) =
              (fun _ : E ↦ ContinuousLinearMap.id ℝ E) - ⇑(B_c (P x)) ∘ Q by
                ext y; simp [B_c, hPQ y],
            iteratedFDeriv_sub_apply (i := m + 1)
              (contDiff_const (c := ContinuousLinearMap.id ℝ E)).contDiffAt
              (((B_c (P x)).contDiff.contDiffAt.comp x hQ_c.contDiffAt).of_le
                (Nat.cast_le.mpr hm)),
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply,
            (B_c (P x)).iteratedFDeriv_comp_left hQ_c.contDiffAt (Nat.cast_le.mpr hm), zero_sub]
        have hleib := B_c.norm_iteratedFDeriv_le_of_bilinear_of_le_one
          (hP_c.sub (contDiff_const (c := P x))) hQ_c x (n := m + 1) (Nat.cast_le.mpr hm) hBc
        rw [hsub_d, norm_neg, Finset.sum_range_succ'] at hleib
        simp only [Nat.sub_zero, norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero,
          zero_mul, add_zero] at hleib
        have hlead : ‖(B_c (P x)).compContinuousMultilinearMap (iteratedFDeriv ℝ (m + 1) Q x)‖ ≤
            ∑ j ∈ Finset.Icc 1 (m + 1),
              ((m + 1).choose j : ℝ) * (j.factorial : ℝ) * M_f * D_m ^ (j + 1) := by
          refine hleib.trans ?_
          rw [show Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image Nat.succ by
              ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
              exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩,
                fun ⟨a, _, _⟩ ↦ ⟨by omega, by omega⟩⟩,
            Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h]
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hPa : ‖iteratedFDeriv ℝ (a + 1) (fun y ↦ P y - P x) x‖ ≤
              ((a + 1).factorial : ℝ) * M_f * D_m ^ (a + 1) := by
            change ‖iteratedFDeriv ℝ (a + 1) (P - fun _ ↦ P x) x‖ ≤ _
            rw [iteratedFDeriv_sub_apply (i := a + 1)
              ((hP_c.of_le (Nat.cast_le.mpr (by omega))).contDiffAt)
              (contDiff_const (c := P x)).contDiffAt,
              iteratedFDeriv_const_of_ne (Nat.succ_ne_zero a), Pi.zero_apply, sub_zero]
            exact norm_iteratedFDeriv_comp_le (hf.fderiv_right (by norm_cast))
              (hg.of_le (Nat.cast_le.mpr (Nat.le_succ r))) (Nat.cast_le.mpr (by omega)) x
              (fun q hq ↦ by rw [norm_iteratedFDeriv_fderiv]
                             exact hMf (q + 1) (by omega) t₀ ht₀ (g x) (hback_mem t₀ ht₀ x hx))
              (fun p hp1 _ ↦ by
                have hbp := hDm (p - 1) (by omega) t₀ ht₀ x hx
                rw [Nat.sub_add_cancel hp1] at hbp
                exact hbp.trans (le_self_pow₀ hDm1 (Nat.one_le_iff_ne_zero.mp hp1)))
          have hQa : ‖iteratedFDeriv ℝ (m + 1 - (a + 1)) Q x‖ ≤ D_m := by
            rw [norm_iteratedFDeriv_fderiv]; exact hDm (m + 1 - (a + 1)) (by omega) t₀ ht₀ x hx
          calc ((m + 1).choose (a + 1) : ℝ) * ‖iteratedFDeriv ℝ (a + 1) (fun y ↦ P y - P x) x‖ *
                ‖iteratedFDeriv ℝ (m + 1 - (a + 1)) Q x‖
            _ ≤ ((m + 1).choose (a + 1) : ℝ) *
                (((a + 1).factorial : ℝ) * M_f * D_m ^ (a + 1)) * D_m := by gcongr
            _ = ((m + 1).choose (a + 1) : ℝ) *
                ((a + 1).factorial : ℝ) * M_f * D_m ^ (a + 1 + 1) := by rw [pow_succ]; ring
        have hQx : ‖Q x‖ ≤ Real.exp (K_lip * T) :=
          (ODE.norm_fderiv_nonautFlow_le ht₀ h0 hF_univ.continuousOn hLip x).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [ht₀.1, ht₀.2], by linarith [ht₀.1, ht₀.2]⟩) hK_nn))
        rw [← norm_iteratedFDeriv_fderiv]
        refine (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_).trans
          (le_max_right D_m C_s)
        have hv : iteratedFDeriv ℝ (m + 1) Q x v =
            (Q x).comp (((B_c (P x)).compContinuousMultilinearMap
              (iteratedFDeriv ℝ (m + 1) Q x)) v) := by
          ext w; simpa [B_c] using (congrArg (fun L : E →L[ℝ] E ↦
            L (iteratedFDeriv ℝ (m + 1) Q x v w)) hQP).symm
        rw [hv]
        exact ((Q x).opNorm_comp_le _).trans ((mul_le_mul hQx
          (ContinuousMultilinearMap.le_opNorm _ v) (norm_nonneg _) (Real.exp_pos _).le).trans
          (by dsimp only [C_s]; rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlead (Real.exp_pos _).le)
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
  obtain ⟨D_b, hDb1, hDb⟩ := hinv r le_rfl
  let B1 : ℝ := ((r + 1).factorial : ℝ) * M_f * D_b ^ (r + 1)
  refine ⟨max R B1 + 1, by positivity, fun l hlr t₀ ht₀ t ht x hx ↦ ?_⟩
  cases l with
  | zero =>
    rw [norm_iteratedFDeriv_zero, ODE.nonautFlow_eq_integral ht₀ hF_univ.continuousOn hLip x ht]
    have hx_le : ‖x‖ ≤ max R₀ 0 := (by simpa using hR₀ x hx : ‖x‖ ≤ R₀).trans (le_max_left R₀ 0)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun τ ↦ F_bump τ (ODE.nonautFlow F_bump 0 T t₀ x τ)) fun τ hτ ↦
      hM0 τ (Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hτ)) _
    have habs : |t - t₀| ≤ T := abs_le.mpr ⟨by linarith [ht.1, ht.2, ht₀.1, ht₀.2],
      by linarith [ht.1, ht.2, ht₀.1, ht₀.2]⟩
    exact ((norm_add_le _ _).trans (add_le_add hx_le
      (hint.trans (mul_le_mul_of_nonneg_left habs hM0_nn)))).trans
      ((le_max_left R B1).trans (by linarith))
  | succ k =>
    rw [show (fun z : E ↦ ODE.nonautFlow F_bump 0 T t₀ z t) =
      (fun w : E ↦ ODE.nonautFlow F_bump 0 T 0 w t) ∘
        (fun z : E ↦ ODE.nonautFlow F_bump 0 T t₀ z 0)
      from funext fun z ↦ (ODE.nonautFlow_comp ht₀ h0 ht hF_univ.continuousOn hLip z).symm]
    have hcb := norm_iteratedFDeriv_comp_le
      (ODE.contDiff_nonautFlow (n := (r : ℕ∞)) h0 ht (by exact_mod_cast hF_slice)
        (fun j hj ↦ hF_iter j (by exact_mod_cast hj)) hLip)
      (ODE.contDiff_nonautFlow (n := (r : ℕ∞)) ht₀ h0 (by exact_mod_cast hF_slice)
        (fun j hj ↦ hF_iter j (by exact_mod_cast hj)) hLip)
      (by exact_mod_cast hlr) x
      (fun i hi ↦ hMf i (hi.trans hlr) t ht _ (hback_mem t₀ ht₀ x hx))
      (fun i hi1 _ ↦ by
        have hbi := hDb (i - 1) (by omega) t₀ ht₀ x hx; rw [Nat.sub_add_cancel hi1] at hbi
        exact hbi.trans (le_self_pow₀ hDb1 (Nat.one_le_iff_ne_zero.mp hi1)))
    have hfac : ((k + 1).factorial : ℝ) ≤ ((r + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hlr)
    have hpow : D_b ^ (k + 1) ≤ D_b ^ (r + 1) := pow_le_pow_right₀ hDb1 hlr
    exact (hcb.trans (by dsimp only [B1]; gcongr)).trans
      ((le_max_right R B1).trans (by linarith))

/-- Uniform $C^{r+1}(K)$ bound on the flow maps `odeTimeFlow T g t t₀` for `t₀, t ∈ [0, T]`. -/
theorem exists_crNormOn_odeTimeFlow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E} (hg : IsRegularGlobalOde r T g)
    {K : Set E} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ t₀ ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      crNormOn (r + 1) K (odeTimeFlow T g t t₀) ≤ B := by
  obtain ⟨W, F_bump, K_lip, M_der, hW, hKW, hF_univ, hF_slice, hF_iter,
      hK_nn, hLip, hM, _, hagree⟩ := exists_bumped_odeTimeFlow_on_compact hg hK
  obtain ⟨B, hB, hBder⟩ := exists_nonautFlow_deriv_bounds_on_compact hg.1 hK_nn hF_univ hF_slice
    hF_iter hLip (hM 0 (Nat.zero_le _)).1 (fun τ hτ y ↦ by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (E := E) (F := E)]
      exact (hM 0 (Nat.zero_le _)).2 τ hτ y) hK
  refine ⟨B, hB, fun t₀ ht₀ t ht ↦ ?_⟩
  rw [crNormOn_le_iff hK (fun l hl ↦ contOn_norm_iteratedFDeriv_open isOpen_univ (Set.subset_univ K)
    (contDiff_odeTimeFlow hg ht₀ ht).contDiffOn hl) hB.le]
  intro l hl x hx
  have hev : odeTimeFlow T g t t₀ =ᶠ[𝓝 x] fun z : E ↦ ODE.nonautFlow F_bump 0 T t₀ z t := by
    filter_upwards [hW.mem_nhds (hKW hx)] with z hz; exact hagree z hz t₀ ht₀ t ht
  rw [iteratedFDeriv_eq_of_eventuallyEq hev l]
  exact hBder l hl t₀ ht₀ t ht x hx

end NonautonomousOdeFlow

end Papers.arxiv_2608_19688
end
end
