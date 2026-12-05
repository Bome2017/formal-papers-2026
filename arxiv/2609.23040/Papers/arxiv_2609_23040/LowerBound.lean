module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanzhou Chen, Ashwin Pananjady, "Signal
   recovery in the polychromatic computed tomography model: Injectivity and complexity",
   arXiv:2609.23040 (v1), https://arxiv.org/abs/2609.23040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_23040.Model

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Sample-Size Lower Bound for Polychromatic Computed Tomography

This module formalizes the information-theoretic sample-size lower bound (`n ≥ W * d`) for
identifiability in the noiseless polychromatic CT forward model `\eqref{eq:model}` from
Xuanzhou Chen and Ashwin Pananjady, *"Signal recovery in the polychromatic computed tomography
model: Injectivity and complexity"* (`arXiv:2609.23040v1`, Abstract, Section 1, and Section 2.1).

## Main results

- `Papers.arxiv_2609_23040.polychromaticForward_contDiff`: the polychromatic CT forward map
  `polychromaticForward s a` is smooth (`ContDiff ℝ ⊤`).
- `Papers.arxiv_2609_23040.not_injective_polychromaticForward_on_distinct_of_lt`: whenever
  `n < W * d`, for any spectral weights `s : Fin W → ℝ` and any measurement ensemble
  `a : Fin n → EuclideanSpace ℝ (Fin d)`, there exist two tuples `x, x'` of pairwise-distinct
  signals with `Set.range x' ≠ Set.range x` (hence distinct even modulo arbitrary wavelength
  permutations) that produce identical noiseless observations.
- `Papers.arxiv_2609_23040.not_injective_polychromaticForward_of_lt`: whenever `n < W * d`,
  `polychromaticForward s a` is not injective.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_23040

open scoped Topology RealInnerProductSpace BigOperators

/-- The polychromatic CT forward operator is infinitely differentiable (in fact analytic)
with respect to the signal tuple `x : Fin W → EuclideanSpace ℝ (Fin d)`. -/
theorem polychromaticForward_contDiff {W d n : ℕ} (s : Fin W → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (polychromaticForward s a) := by
  rw [contDiff_pi]
  intro i
  change ContDiff ℝ ⊤ (fun x : Fin W → EuclideanSpace ℝ (Fin d) ↦
    ∑ j : Fin W, s j * Real.exp (- ⟪a i, x j⟫))
  refine ContDiff.sum fun j _ ↦ ?_
  refine contDiff_const.mul ?_
  refine Real.contDiff_exp.comp ?_
  refine ContDiff.neg ?_
  have hinner : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, v⟫) :=
    (innerSL ℝ (a i)).contDiff
  exact hinner.comp (contDiff_apply ℝ (fun _ : Fin W ↦ EuclideanSpace ℝ (Fin d)) j)

/-- A smooth map `F : E → Y` between finite-dimensional real normed spaces with
`finrank Y < finrank E` admits, inside any nonempty open set `U ⊆ E`, a point `x₀ ∈ U` and
a continuous curve `γ : ℝ → E` with `γ 0 = x₀` that stays inside `U`, satisfies `F (γ t) = F x₀`
on a neighborhood of `0`, and takes values distinct from `x₀` for all sufficiently small
`t ≠ 0`. -/
private lemma exists_nontrivial_fiber_curve_of_finrank_lt
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : E → Y} (hF : ContDiff ℝ 1 F) {U : Set E} (hU : IsOpen U) (hUne : U.Nonempty)
    (hdim : Module.finrank ℝ Y < Module.finrank ℝ E) :
    ∃ (x₀ : E) (γ : ℝ → E) (ε : ℝ),
      x₀ ∈ U ∧ 0 < ε ∧ ContinuousAt γ 0 ∧ γ 0 = x₀ ∧
        ∀ t ∈ Metric.ball (0 : ℝ) ε,
          γ t ∈ U ∧ F (γ t) = F x₀ ∧ (t ≠ 0 → γ t ≠ x₀) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace Y := FiniteDimensional.completeSpace ℝ Y
  -- Step 1: Maximize the rank of `fderiv ℝ F x` over `x ∈ U`.
  let rankAt : E → ℕ := fun x ↦ Module.finrank ℝ (fderiv ℝ F x).range
  have hrank_le : ∀ x : E, rankAt x ≤ Module.finrank ℝ Y := fun x ↦
    Submodule.finrank_le (fderiv ℝ F x).range
  let P : ℕ → Prop := fun k ↦ ∃ x ∈ U, rankAt x = k
  let rmax : ℕ := Nat.findGreatest P (Module.finrank ℝ Y)
  have hrmax_spec : P rmax := by
    rcases hUne with ⟨u₀, hu₀⟩
    exact Nat.findGreatest_spec (hrank_le u₀) ⟨u₀, hu₀, rfl⟩
  have hrmax_max : ∀ x ∈ U, rankAt x ≤ rmax := fun x hx ↦
    Nat.le_findGreatest (hrank_le x) ⟨x, hx, rfl⟩
  have hrmax_le : rmax ≤ Module.finrank ℝ Y := Nat.findGreatest_le (Module.finrank ℝ Y)
  rcases hrmax_spec with ⟨x₀, hx₀U, hx₀rank⟩
  -- Step 2: Project onto `B = range (fderiv ℝ F x₀)`.
  let B : Submodule ℝ Y := (fderiv ℝ F x₀).range
  have : CompleteSpace B := FiniteDimensional.completeSpace ℝ B
  obtain ⟨B', hBB'⟩ := Submodule.exists_isCompl B
  let proj : Y →L[ℝ] B := (Submodule.projectionOnto B B' hBB').toContinuousLinearMap
  have hproj_left : ∀ b : B, proj (b : Y) = b := fun b ↦
    Submodule.projectionOnto_apply_left hBB' b
  let g : E → B := fun x ↦ proj (F x)
  have hg_c1 : ContDiff ℝ 1 g := proj.contDiff.comp hF
  have hF_diff : Differentiable ℝ F := hF.differentiable (by simp)
  have hg_fderiv : ∀ x : E, fderiv ℝ g x = proj.comp (fderiv ℝ F x) := fun x ↦
    (proj.hasFDerivAt.comp x (hF_diff x).hasFDerivAt).fderiv
  have hsurj₀ : (fderiv ℝ g x₀).range = ⊤ := by
    rw [eq_top_iff]
    rintro b -
    rcases b.2 with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    change fderiv ℝ g x₀ v = b
    have hv' : fderiv ℝ F x₀ v = (b : Y) := hv
    rw [hg_fderiv, ContinuousLinearMap.comp_apply, hv']
    exact hproj_left b
  -- Step 3: Open neighborhood `V ⊆ U` of `x₀` where `fderiv ℝ g x` remains surjective.
  obtain ⟨R₀, hR₀⟩ :=
    LinearMap.exists_rightInverse_of_surjective (fderiv ℝ g x₀).toLinearMap hsurj₀
  let R : B →L[ℝ] E := R₀.toContinuousLinearMap
  have hR_comp : (fderiv ℝ g x₀).comp R = ContinuousLinearMap.id ℝ B :=
    ContinuousLinearMap.ext fun b ↦ LinearMap.congr_fun hR₀ b
  let T : E → (B →L[ℝ] B) := fun x ↦ (fderiv ℝ g x).comp R
  have hT_cont : Continuous T := by
    have hfg_cont : Continuous (fderiv ℝ g) := hg_c1.continuous_fderiv (by simp)
    exact ((ContinuousLinearMap.compL ℝ B E B).flip R).continuous.comp hfg_cont
  let V : Set E := U ∩ T ⁻¹' {u : B →L[ℝ] B | IsUnit u}
  have hV_open : IsOpen V := hU.inter (Units.isOpen.preimage hT_cont)
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀U, ?_⟩
    change IsUnit ((fderiv ℝ g x₀).comp R)
    rw [hR_comp]
    exact isUnit_one
  have hsurj_V : ∀ x ∈ V, Function.Surjective (fderiv ℝ g x) := by
    intro x hxV b
    rcases hxV.2 with ⟨u, hu⟩
    let uinv : B →L[ℝ] B := (u⁻¹ : (B →L[ℝ] B)ˣ).val
    refine ⟨R (uinv b), ?_⟩
    have hmul : (u : B →L[ℝ] B) * uinv = 1 := u.mul_inv
    have h2 := congrArg (fun L : B →L[ℝ] B ↦ L b) hmul
    simpa [uinv, hu, T, ContinuousLinearMap.mul_def] using h2
  -- Step 4: On `V`, `ker (fderiv ℝ g x) = ker (fderiv ℝ F x)`.
  have hker_eq : ∀ x ∈ V, ∀ w : E, fderiv ℝ g x w = 0 → fderiv ℝ F x w = 0 := by
    intro x hxV w hgw
    let Wx : Submodule ℝ Y := (fderiv ℝ F x).range
    let Q : Wx →ₗ[ℝ] B := proj.toLinearMap.domRestrict Wx
    have hQ_surj : Function.Surjective Q := by
      intro b
      obtain ⟨u, hu⟩ := hsurj_V x hxV b
      refine ⟨⟨fderiv ℝ F x u, ⟨u, rfl⟩⟩, ?_⟩
      simpa [Q, hg_fderiv] using hu
    have hfin_ge : Module.finrank ℝ B ≤ Module.finrank ℝ Wx :=
      LinearMap.finrank_le_finrank_of_surjective hQ_surj
    have hfin_le : Module.finrank ℝ Wx ≤ Module.finrank ℝ B := by
      have h1 : Module.finrank ℝ Wx ≤ rmax := hrmax_max x hxV.1
      have h2 : Module.finrank ℝ B = rmax := hx₀rank
      omega
    have hfin_eq : Module.finrank ℝ Wx = Module.finrank ℝ B := le_antisymm hfin_le hfin_ge
    have hQ_inj : Function.Injective Q :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hQ_surj
    have hQ_zero : Q ⟨fderiv ℝ F x w, ⟨w, rfl⟩⟩ = Q 0 := by
      simp only [Q, LinearMap.domRestrict_apply, map_zero]
      simpa [hg_fderiv] using hgw
    exact congrArg Subtype.val (hQ_inj hQ_zero)
  -- Step 5: Apply the `C¹` implicit function theorem to `g` at `x₀`.
  have hg_strict : HasStrictFDerivAt g (fderiv ℝ g x₀) x₀ :=
    hg_c1.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have hker_compl : (fderiv ℝ g x₀).ker.ClosedComplemented :=
    (fderiv ℝ g x₀).ker_closedComplemented_of_finiteDimensional_range
  obtain ⟨π, hπ⟩ := hker_compl
  let φ : ImplicitFunctionData ℝ E B (fderiv ℝ g x₀).ker := {
    leftFun := g
    leftDeriv := fderiv ℝ g x₀
    rightFun := fun x ↦ π (x - x₀)
    rightDeriv := π
    pt := x₀
    hasStrictFDerivAt_leftFun := hg_strict
    hasStrictFDerivAt_rightFun :=
      π.hasStrictFDerivAt.comp x₀ ((hasStrictFDerivAt_id x₀).sub_const x₀)
    range_leftDeriv := hsurj₀
    range_rightDeriv := LinearMap.range_eq_of_proj hπ
    isCompl_ker := LinearMap.isCompl_of_proj hπ
  }
  have hker_pos : 0 < Module.finrank ℝ (fderiv ℝ g x₀).ker := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ g x₀).toLinearMap
    have hrange_fin : Module.finrank ℝ (fderiv ℝ g x₀).range = rmax := by
      rw [hsurj₀, finrank_top]
      exact hx₀rank
    omega
  obtain ⟨v, hv_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  let γ : ℝ → E := fun t ↦ φ.implicitFunction (g x₀) (t • v)
  have hγ0 : γ 0 = x₀ := by
    have h0 := φ.implicitFunction_apply_image.self_of_nhds
    simpa [γ, φ] using h0
  have hφ_c1 : ContDiffAt ℝ 1 φ.implicitFunction.uncurry (φ.prodFun φ.pt) := by
    refine φ.contDiffAt_implicitFunction ?_ ?_ (by simp)
    · exact hg_c1.contDiffAt
    · exact π.contDiff.contDiffAt.comp x₀ (contDiffAt_id.sub contDiffAt_const)
  have hprod_pt : φ.prodFun φ.pt = (g x₀, 0) := by
    rw [ImplicitFunctionData.prodFun_apply]
    simp [φ]
  have hφ_c1' : ContDiffAt ℝ 1 φ.implicitFunction.uncurry (g x₀, (0 : ℝ) • v) := by
    rw [zero_smul, ← hprod_pt]
    exact hφ_c1
  have hline_c1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ (g x₀, t • v)) 0 :=
    contDiffAt_const.prodMk (contDiffAt_id.smul contDiffAt_const)
  have hγ_c1 : ContDiffAt ℝ 1 γ 0 := by
    change ContDiffAt ℝ 1 (φ.implicitFunction.uncurry ∘ fun t : ℝ ↦ (g x₀, t • v)) 0
    exact hφ_c1'.comp (0 : ℝ) hline_c1
  have hγ_cont0 : ContinuousAt γ 0 := hγ_c1.continuousAt
  have hγ_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ t := by
    filter_upwards [hγ_c1.eventually (by simp)] with t ht
    exact ht.differentiableAt (by simp)
  have hγ_V_ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ V :=
    hγ_cont0.eventually (hV_open.mem_nhds (hγ0 ▸ hx₀V))
  have hline_tendsto :
      Filter.Tendsto (fun t : ℝ ↦ (g x₀, t • v)) (𝓝 (0 : ℝ)) (𝓝 (φ.prodFun φ.pt)) := by
    rw [hprod_pt]
    simpa [zero_smul] using hline_c1.continuousAt.tendsto
  have hgγ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), g (γ t) = g x₀ := by
    have h1 := hline_tendsto.eventually φ.leftFun_implicitFunction
    simpa [γ, φ] using h1
  have hrightγ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), φ.rightFun (γ t) = t • v := by
    have h1 := hline_tendsto.eventually φ.rightFun_implicitFunction
    simpa [γ, φ] using h1
  have hall_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ γ t ∧ γ t ∈ V ∧ g (γ t) = g x₀ ∧ φ.rightFun (γ t) = t • v :=
    hγ_diff_ev.and (hγ_V_ev.and (hgγ_ev.and hrightγ_ev))
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.eventually_nhds_iff.mp hall_ev
  refine ⟨x₀, γ, ε, hx₀U, hε_pos, hγ_cont0, hγ0, ?_⟩
  -- Step 6: Show `deriv (F ∘ γ) = 0` on `ball 0 ε`, hence `F (γ t) = F x₀`.
  have hball_open : IsOpen (Metric.ball (0 : ℝ) ε) := Metric.isOpen_ball
  have hFγ_diff : DifferentiableOn ℝ (F ∘ γ) (Metric.ball (0 : ℝ) ε) := fun t ht ↦
    ((hF_diff (γ t)).comp t (hε_ball ht).1).differentiableWithinAt
  have hFγ_deriv : Set.EqOn (deriv (F ∘ γ)) 0 (Metric.ball (0 : ℝ) ε) := by
    intro t ht
    have hball_nhds : Metric.ball (0 : ℝ) ε ∈ 𝓝 t := hball_open.mem_nhds ht
    have hgγ_const : g ∘ γ =ᶠ[𝓝 t] fun _ ↦ g x₀ :=
      Filter.eventually_of_mem hball_nhds fun s hs ↦ (hε_ball hs).2.2.1
    have hderiv_gγ : deriv (g ∘ γ) t = 0 := by
      rw [hgγ_const.deriv_eq, deriv_const]
    have hchain_g : HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (deriv γ t)) t :=
      ((hg_c1.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t
        (hε_ball ht).1.hasDerivAt
    have hgw_zero : fderiv ℝ g (γ t) (deriv γ t) = 0 := by
      rw [← hchain_g.deriv, hderiv_gγ]
    have hFw_zero : fderiv ℝ F (γ t) (deriv γ t) = 0 :=
      hker_eq (γ t) (hε_ball ht).2.1 (deriv γ t) hgw_zero
    have hchain_F : HasDerivAt (F ∘ γ) (fderiv ℝ F (γ t) (deriv γ t)) t :=
      ((hF_diff (γ t)).hasFDerivAt).comp_hasDerivAt t (hε_ball ht).1.hasDerivAt
    rw [hchain_F.deriv, hFw_zero]
    rfl
  have hFγ_const : ∀ t ∈ Metric.ball (0 : ℝ) ε, F (γ t) = F x₀ := fun t ht ↦ by
    have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε_pos
    have hEq := hball_open.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) ε).isPreconnected
      hFγ_diff hFγ_deriv ht h0
    simpa [Function.comp_apply, hγ0] using hEq
  intro t ht
  refine ⟨(hε_ball ht).2.1.1, hFγ_const t ht, ?_⟩
  intro ht_ne hEq
  have hright_t : φ.rightFun (γ t) = t • v := (hε_ball ht).2.2.2
  have hright_0 : φ.rightFun x₀ = 0 := by
    simp [φ]
  rw [hEq, hright_0] at hright_t
  exact smul_ne_zero ht_ne hv_ne hright_t.symm

/-- Whenever `n < W * d`, the polychromatic CT forward map fails to be injective even when
restricted to tuples of pairwise-distinct signals and considered modulo arbitrary wavelength
permutations: there exist two injective signal tuples `x, x'` with `Set.range x' ≠ Set.range x`
yielding identical noiseless measurements. -/
theorem not_injective_polychromaticForward_on_distinct_of_lt {W d n : ℕ} (hn : n < W * d)
    (s : Fin W → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ x x' : Fin W → EuclideanSpace ℝ (Fin d),
      Function.Injective x ∧ Function.Injective x' ∧
        Set.range x' ≠ Set.range x ∧
        polychromaticForward s a x' = polychromaticForward s a x := by
  have hWd_pos : 0 < W * d := lt_of_le_of_lt (Nat.zero_le n) hn
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left hWd_pos
  let E := Fin W → EuclideanSpace ℝ (Fin d)
  let U : Set E := {x : E | Function.Injective x}
  have hU_open : IsOpen U := by
    have hEq : U = ⋂ p : {p : Fin W × Fin W // p.1 ≠ p.2},
        (fun x : E ↦ (x p.1.1, x p.1.2)) ⁻¹' (Set.diagonal (EuclideanSpace ℝ (Fin d)))ᶜ := by
      ext x
      simp only [U, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_diagonal_iff, Subtype.forall, Prod.forall]
      constructor
      · intro hx i j hij hEq
        exact hij (hx hEq)
      · intro h i j hEq
        by_contra hij
        exact h i j hij hEq
    rw [hEq]
    refine isOpen_iInter_of_finite fun p ↦ ?_
    exact isClosed_diagonal.isOpen_compl.preimage
      ((continuous_apply p.1.1).prodMk (continuous_apply p.1.2))
  have hU_ne : U.Nonempty := by
    let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    refine ⟨fun j : Fin W ↦ (j.1 : ℝ) • e₀, ?_⟩
    intro j₁ j₂ hEq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd_pos⟩) hEq
    simp only [PiLp.smul_apply, smul_eq_mul, e₀, mul_one, Nat.cast_inj] at hcoord
    exact Fin.ext hcoord
  have hdim : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ E := by
    have hE : Module.finrank ℝ E = W * d := by
      simp [E, Module.finrank_pi_fintype]
    have hY : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    omega
  have hF_c1 : ContDiff ℝ 1 (polychromaticForward s a) :=
    (polychromaticForward_contDiff s a).of_le le_top
  obtain ⟨x₀, γ, ε, hx₀U, hε_pos, hγ_cont0, hγ0, hγ_spec⟩ :=
    exists_nontrivial_fiber_curve_of_finrank_lt hF_c1 hU_open hU_ne hdim
  -- Avoid all nontrivial wavelength permutations of `x₀`.
  let Sother : Set E := {y : E | (∃ σ : Equiv.Perm (Fin W), y = x₀ ∘ σ) ∧ y ≠ x₀}
  have hSother_fin : Sother.Finite :=
    (Set.finite_range (fun σ : Equiv.Perm (Fin W) ↦ x₀ ∘ σ)).subset fun y hy ↦ by
      rcases hy.1 with ⟨σ, rfl⟩
      exact ⟨σ, rfl⟩
  have hSother_open : IsOpen Sotherᶜ := hSother_fin.isClosed.isOpen_compl
  have hx₀_not_mem : x₀ ∈ Sotherᶜ := fun hx ↦ hx.2 rfl
  have hγ_avoid : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Sotherᶜ :=
    hγ_cont0.eventually (hSother_open.mem_nhds (hγ0 ▸ hx₀_not_mem))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hγ_avoid
  let t : ℝ := min ε δ / 2
  have ht_pos : 0 < t := by positivity
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht_lt_ε : t < ε := lt_of_lt_of_le (half_lt_self (lt_min hε_pos hδ_pos)) (min_le_left ε δ)
  have ht_lt_δ : t < δ := lt_of_lt_of_le (half_lt_self (lt_min hε_pos hδ_pos)) (min_le_right ε δ)
  have ht_ball_ε : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_ε
  have ht_ball_δ : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_δ
  obtain ⟨hγt_U, hF_eq, hγt_ne⟩ := hγ_spec t ht_ball_ε
  have hγt_ne_x₀ : γ t ≠ x₀ := hγt_ne ht_ne
  have hγt_not_Sother : γ t ∉ Sother := hδ_ball ht_ball_δ
  refine ⟨x₀, γ t, hx₀U, hγt_U, ?_, hF_eq⟩
  intro hrange
  have hmap : ∀ j : Fin W, ∃ k : Fin W, x₀ k = γ t j := fun j ↦ by
    have hj : γ t j ∈ Set.range x₀ := hrange ▸ Set.mem_range_self j
    exact hj
  choose σ hσ using hmap
  have hσ_inj : Function.Injective σ := by
    intro j₁ j₂ hEq
    apply hγt_U
    rw [← hσ j₁, ← hσ j₂, hEq]
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  let e : Equiv.Perm (Fin W) := Equiv.ofBijective σ hσ_bij
  have hγt_perm : γ t = x₀ ∘ e := by
    funext j
    exact (hσ j).symm
  exact hγt_not_Sother ⟨⟨e, hγt_perm⟩, hγt_ne_x₀⟩

/-- Whenever `n < W * d`, the polychromatic CT forward map `polychromaticForward s a` is not
injective for any spectral weights `s` and any measurement ensemble `a`. -/
theorem not_injective_polychromaticForward_of_lt {W d n : ℕ} (hn : n < W * d)
    (s : Fin W → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin d)) :
    ¬ Function.Injective (polychromaticForward s a) := by
  intro hinj
  obtain ⟨x, x', _, _, hrange, hEq⟩ :=
    not_injective_polychromaticForward_on_distinct_of_lt hn s a
  exact hrange (congrArg Set.range (hinj hEq))

end Papers.arxiv_2609_23040
