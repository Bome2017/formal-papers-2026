module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Suboptimal and Reduced-Order MPC via Timescale Separation",
   arXiv:2606.24641, https://arxiv.org/abs/2606.24641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2606_24641.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Statement Discrepancies

This module provides self-contained, compiling counterexamples on genuine real-valued carriers
(`ℝ`) verifying three statement-level discrepancies in the compiled source of `arXiv:2606.24641`
under standard Lean axioms:

1. **Quantifier order in `th:main`**: fixing `δ_bar > 0` before `κ ≥ κ_bar` fails because the
   composite Lyapunov function `V(x, ξ, z) = W(x) + G(ξ - ξ^{eq}(x, Π(z))) + κ L(z - z⋆(x))`
   amplifies the one-step target-state drift `z⁺ - z⋆(x⁺) = O(δ)` by `κ`, violating forward
   invariance of `Ω_V(γ)` whenever `κ δ²` is large.
2. **Coupled vs. frozen fast map in `lemma:bl`**: defining `\tilde{g}^ε` via the coupled sampled
   fast map `g^ε` (where `x^c` evolves over `[0, δ]`) rather than the frozen-`x` boundary-layer
   map makes `ξ̃⁺ ≠ 0` when `ξ̃ = 0, z̃ = 0` and `x ≠ x⋆`, yielding `U(ξ̃⁺, z̃⁺) - U(0, 0) > 0` and
   refuting the quadratic decrease bound for every `b₃ > 0`.
3. **Un-hoisted `δ`-dependent fast decrease rate in `th:theorem_generic`**: allowing `b₃` to
   depend on `δ` permits `b₃(δ) = O(δ²)`, which cannot dominate the `O(δ)` slow-fast
   interconnection cross-term for any `δ > 0`.

## Main declarations

- `Papers.arxiv_2606_24641.erratum1Plant`, `Papers.arxiv_2606_24641.erratum1_isPlantFlow`,
  `Papers.arxiv_2606_24641.erratum1Slowness`, `Papers.arxiv_2606_24641.erratum1Fast`,
  `Papers.arxiv_2606_24641.erratum1MPC`, `Papers.arxiv_2606_24641.erratum1_feasSet`,
  `Papers.arxiv_2606_24641.erratum1MPCAssump`, `Papers.arxiv_2606_24641.erratum1Reduced`,
  `Papers.arxiv_2606_24641.erratum1_one_lt_gammaMax`,
  `Papers.arxiv_2606_24641.erratum_thMain_quantifier_order_false`
- `Papers.arxiv_2606_24641.erratum2Plant`, `Papers.arxiv_2606_24641.erratum2_isPlantFlow`,
  `Papers.arxiv_2606_24641.erratum2Slowness`, `Papers.arxiv_2606_24641.erratum2Fast`,
  `Papers.arxiv_2606_24641.erratum2MPC`, `Papers.arxiv_2606_24641.erratum2_feasSet`,
  `Papers.arxiv_2606_24641.erratum2MPCAssump`, `Papers.arxiv_2606_24641.erratum2Reduced`,
  `Papers.arxiv_2606_24641.erratum2_coupled_fast_lt_one`,
  `Papers.arxiv_2606_24641.erratum2_coupled_tfast_deltaU_pos`,
  `Papers.arxiv_2606_24641.erratum_lemmaBl_coupled_tfast_false`
- `Papers.arxiv_2606_24641.erratum3Slow`, `Papers.arxiv_2606_24641.erratum3Fast`,
  `Papers.arxiv_2606_24641.erratum3Eq`, `Papers.arxiv_2606_24641.erratum3W`,
  `Papers.arxiv_2606_24641.erratum3U`,
  `Papers.arxiv_2606_24641.erratum3_satisfies_unhoisted_hypotheses`,
  `Papers.arxiv_2606_24641.erratum3_deltaV_at_one_one`,
  `Papers.arxiv_2606_24641.erratum_theoremGeneric_unhoisted_b3_false`

## Source correspondence

- `1st_sbm_arxiv_subopt_mpc.tex` `th:main`, `eq:tfast`–`lemma:bl`, and `th:theorem_generic`.
-/

public section

open PaperLib Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2606_24641

/-! ### Shared Analytic Helpers -/

private theorem hasFDerivAt_sq_div_two (x : ℝ) :
    HasFDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (innerSL ℝ x) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
    ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
  have hf := hd.hasFDerivAt
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ x = innerSL ℝ x := by
    ext
    simp
  rwa [hclm] at hf

private theorem contDiff_sq_div_two : ContDiff ℝ 1 (fun y : ℝ ↦ y ^ 2 / 2) :=
  (contDiff_id.pow 2).div_const 2

private theorem norm_sq_eq_sq (x : ℝ) : ‖x‖ ^ 2 = x ^ 2 := by
  simp

private theorem real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = b * a := by
  simp

private theorem norm_tri_le_three_toLp (a b c : ℝ) :
    ‖a‖ + ‖b‖ + ‖c‖ ≤ 3 * ‖WithLp.toLp 2 (a, WithLp.toLp 2 (b, c))‖ := by
  have ha := norm_fst_le_toLp_two a (WithLp.toLp 2 (b, c))
  have hbc := norm_snd_le_toLp_two a (WithLp.toLp 2 (b, c))
  have hb := (norm_fst_le_toLp_two b c).trans hbc
  have hc := (norm_snd_le_toLp_two b c).trans hbc
  linarith

private theorem hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
  simpa using (hasDerivAt_id' s).neg.exp

private theorem hasDerivAt_exp_neg_div (ε s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t / ε)) (-(1 / ε) * Real.exp (-s / ε)) s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -t / ε) (-(1 / ε)) s :=
    (((hasDerivAt_id' s).neg).div_const ε).congr_deriv (by ring)
  exact hlin.exp.congr_deriv (by ring)

private noncomputable def scalarMPC (alg : ℝ → ℝ → ℝ) : MPCOptimizerSystem ℝ ℝ ℝ where
  stateSet := Set.Icc (-10 : ℝ) 10
  inputSet := Set.Icc (-10 : ℝ) 10
  terminalSet := Set.Icc (-10 : ℝ) 10
  domZ := Set.univ
  horizon := 1
  redModel x u := x + u
  stageCost x u := x ^ 2 + u ^ 2
  termCost x := x ^ 2
  alg := alg
  proj z := z

private theorem feasSet_scalarMPC (alg : ℝ → ℝ → ℝ) :
    feasSet (scalarMPC alg) = Set.Icc (-10 : ℝ) 10 := by
  ext x
  simp only [mem_feasSet_iff, scalarMPC]
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun _ ↦ (0 : ℝ), ⟨fun k hk ↦ ?_, ?_⟩⟩⟩
  · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    rw [Dynamics.stateRollout_zero]
    exact ⟨⟨by norm_num, by norm_num⟩, hx⟩
  · rw [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero]
    simpa using hx

private noncomputable def scalarReducedHalfSq {P : PlantDynamics ℝ ℝ ℝ}
    {M : MPCOptimizerSystem ℝ ℝ ℝ} {hFast : FastSubsystemAssumption P}
    {hMPC : MPCOptimizerAssumption P M} (hfeas : feasSet M = Set.Icc (-10 : ℝ) 10)
    (hred : ∀ x : ℝ, reducedField P hFast.xiEq x (M.proj (hMPC.zStar x)) = -x) :
    ReducedStabilityAssumption P M hFast hMPC where
  xStar := 0
  xStar_mem := by rw [hfeas]; exact ⟨by norm_num, by norm_num⟩
  xStar_eq := by rw [hred 0]; ring
  W x := x ^ 2 / 2
  W_grad x := x
  c₁ := 1 / 2
  c₂ := 1 / 2
  c₃ := 1
  c₄ := 1
  c₁_pos := by norm_num
  c₂_pos := by norm_num
  c₃_pos := by norm_num
  c₄_pos := by norm_num
  W_nonneg := fun _ ↦ by positivity
  W_hasDeriv := hasFDerivAt_sq_div_two
  W_grad_lip := fun _ _ ↦ by rw [one_mul]
  W_bounds := fun _ _ ↦ by rw [sub_zero, norm_sq_eq_sq]; constructor <;> linarith
  W_descent := fun x _ ↦ by
    rw [hred x, real_inner_eq_mul, sub_zero, norm_sq_eq_sq]
    nlinarith

private noncomputable def scalarFastHalfSq {P : PlantDynamics ℝ ℝ ℝ} (hdomXi : P.domXi = Set.univ)
    (xiEq : ℝ → ℝ → ℝ) (L_xi : ℝ) (hL_pos : 0 < L_xi)
    (hlip : ∀ x x' u u' : ℝ, ‖xiEq x u - xiEq x' u'‖ ≤ L_xi * ‖WithLp.toLp 2 (x - x', u - u')‖)
    (hgc : ∀ x ξ u : ℝ, P.gc x ξ u = -(ξ - xiEq x u)) :
    FastSubsystemAssumption P where
  xiEq := xiEq
  L_xi := L_xi
  L_xi_pos := hL_pos
  xiEq_mem := fun _ _ _ _ ↦ hdomXi ▸ Set.mem_univ _
  xiEq_lipschitz := fun x x' _ _ u u' _ _ ↦ hlip x x' u u'
  xiEq_root := fun x _ u _ ↦ by rw [hgc]; ring
  G η := η ^ 2 / 2
  G_grad η := η
  a₁ := 1 / 2
  a₂ := 1 / 2
  a₃ := 1
  a₄ := 1
  a₁_pos := by norm_num
  a₂_pos := by norm_num
  a₃_pos := by norm_num
  a₄_pos := by norm_num
  G_nonneg := fun _ ↦ by positivity
  G_hasDeriv := hasFDerivAt_sq_div_two
  G_grad_lip := fun _ _ ↦ by rw [one_mul]
  G_bounds := fun _ _ _ _ _ _ ↦ by rw [norm_sq_eq_sq]; constructor <;> linarith
  G_descent := fun x _ ξ _ u _ ↦ by rw [hgc, real_inner_eq_mul, norm_sq_eq_sq]; nlinarith

/-! ### 1. Erratum 1: Quantifier Order in the Main Theorem -/

section Erratum1

/-- Explicit continuous-time flow for the scalar plant `(ẋ^c, ε ξ̇^c) = (ξ^c, -ξ^c + u)`. -/
noncomputable def erratum1Flow (ε x ξ u s : ℝ) : ℝ × ℝ :=
  (x + u * s + ε * (ξ - u) * (1 - Real.exp (-s / ε)),
    u + (ξ - u) * Real.exp (-s / ε))

/-- Definitional equality for `erratum1Flow`. -/
theorem erratum1Flow_def :
    erratum1Flow = fun ε x ξ u s ↦
      (x + u * s + ε * (ξ - u) * (1 - Real.exp (-s / ε)),
        u + (ξ - u) * Real.exp (-s / ε)) := by
  rfl

/-- Evaluation lemma for `erratum1Flow`. -/
@[simp]
theorem erratum1Flow_apply (ε x ξ u s : ℝ) :
    erratum1Flow ε x ξ u s =
      (x + u * s + ε * (ξ - u) * (1 - Real.exp (-s / ε)),
        u + (ξ - u) * Real.exp (-s / ε)) := by
  rfl

/-- Scalar plant `(ẋ^c, ε ξ̇^c) = (ξ^c, -ξ^c + u)` on `ℝ × ℝ × ℝ` with explicit flow. -/
noncomputable def erratum1Plant : PlantDynamics ℝ ℝ ℝ where
  domX := Set.univ
  domXi := Set.univ
  domU := Set.univ
  fc _ ξ _ := ξ
  gc _ ξ u := -ξ + u
  flow := erratum1Flow

/-- Verification that `erratum1Plant.flow` solves the continuous-time plant ODE on `[0, ∞)`. -/
theorem erratum1_isPlantFlow : IsPlantFlow erratum1Plant where
  flow_zero := fun _ _ _ _ _ _ _ _ ↦ by simp [erratum1Plant]
  flow_mem := fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩
  flow_continuousOn := fun _ _ _ _ _ _ _ _ ↦
    (Continuous.prodMk (by fun_prop) (by fun_prop)).continuousOn
  flow_hasDerivWithinAt := by
    intro ε hε x _ ξ _ u _ s _
    have hexp := hasDerivAt_exp_neg_div ε s
    have hεne : ε ≠ 0 := hε.ne'
    have h1 : HasDerivAt
        (fun t : ℝ ↦ x + u * t + ε * (ξ - u) * (1 - Real.exp (-t / ε)))
        (u + (ξ - u) * Real.exp (-s / ε)) s := by
      have ha : HasDerivAt (fun t : ℝ ↦ x + u * t) u s := by
        simpa using ((hasDerivAt_id s).const_mul u).const_add x
      have hb := ((hasDerivAt_const s (1 : ℝ)).sub hexp).const_mul (ε * (ξ - u))
      refine (ha.add hb).congr_deriv ?_
      field_simp [hεne]
      ring
    have h2 : HasDerivAt
        (fun t : ℝ ↦ u + (ξ - u) * Real.exp (-t / ε))
        (ε⁻¹ * (-(u + (ξ - u) * Real.exp (-s / ε)) + u)) s := by
      refine ((hexp.const_mul (ξ - u)).const_add u).congr_deriv ?_
      field_simp [hεne]
      ring
    exact (HasDerivAt.prodMk h1 h2).hasDerivWithinAt

/-- Verification of global Lipschitz slowness for `erratum1Plant`. -/
noncomputable def erratum1Slowness : PlantSlowness erratum1Plant where
  L_fc := 1
  L_gc := 2
  L_fc_pos := by norm_num
  L_gc_pos := by norm_num
  fc_lipschitz := by
    intro x x' _ _ ξ ξ' _ _ u u' _ _
    dsimp only [erratum1Plant]
    rw [one_mul]
    exact (norm_fst_le_toLp_two (ξ - ξ') (u - u')).trans
      (norm_snd_le_toLp_two (x - x') (WithLp.toLp 2 (ξ - ξ', u - u')))
  gc_lipschitz := by
    intro x x' _ _ ξ ξ' _ _ u u' _ _
    dsimp only [erratum1Plant]
    have hrew : -ξ + u - (-ξ' + u') = -(ξ - ξ') + (u - u') := by ring
    rw [hrew]
    have hξ := (norm_fst_le_toLp_two (ξ - ξ') (u - u')).trans
      (norm_snd_le_toLp_two (x - x') (WithLp.toLp 2 (ξ - ξ', u - u')))
    have hu := (norm_snd_le_toLp_two (ξ - ξ') (u - u')).trans
      (norm_snd_le_toLp_two (x - x') (WithLp.toLp 2 (ξ - ξ', u - u')))
    have htri := norm_add_le (-(ξ - ξ')) (u - u')
    rw [norm_neg] at htri
    linarith

/-- Verification of uniform fast-subsystem exponential stability for `erratum1Plant`. -/
noncomputable def erratum1Fast : FastSubsystemAssumption erratum1Plant :=
  scalarFastHalfSq rfl (fun _ u ↦ u) 1 (by norm_num)
    (fun x x' u u' ↦ by rw [one_mul]; exact norm_snd_le_toLp_two (x - x') (u - u'))
    (fun _ _ _ ↦ by dsimp only [erratum1Plant]; ring)

/-- Reduced-order MPC optimizer system for the quantifier-order counterexample. -/
noncomputable def erratum1MPC : MPCOptimizerSystem ℝ ℝ ℝ :=
  scalarMPC (fun z x ↦ (z - x) / 2)

/-- The horizon-one feasible set of `erratum1MPC` equals `[-10, 10]`. -/
theorem erratum1_feasSet : feasSet erratum1MPC = Set.Icc (-10 : ℝ) 10 :=
  feasSet_scalarMPC (fun z x ↦ (z - x) / 2)

/-- Verification of MPC optimizer exponential stability for `erratum1MPC`. -/
noncomputable def erratum1MPCAssump : MPCOptimizerAssumption erratum1Plant erratum1MPC where
  stateSet_subset := Set.subset_univ _
  proj_mem := fun _ _ ↦ Set.mem_univ _
  alg_mem := fun _ _ _ _ ↦ Set.mem_univ _
  zStar x := -x
  zStar_mem := fun _ _ ↦ Set.mem_univ _
  zStar_fixed := fun _ _ ↦ by dsimp only [erratum1MPC, scalarMPC]; ring
  L ζ := ζ ^ 2 / 2
  L_grad ζ := ζ
  d₁ := 1 / 2
  d₂ := 1 / 2
  d₃ := 3 / 8
  d₄ := 1
  L_zStar := 1
  L_alg := 1
  L_proj := 1
  d₁_pos := by norm_num
  d₂_pos := by norm_num
  d₃_pos := by norm_num
  d₄_pos := by norm_num
  L_zStar_pos := by norm_num
  L_alg_pos := by norm_num
  L_proj_pos := by norm_num
  L_nonneg := fun _ ↦ by positivity
  L_hasDeriv := hasFDerivAt_sq_div_two
  L_grad_lip := fun _ _ ↦ by rw [one_mul]
  L_bounds := fun _ _ _ _ ↦ by rw [norm_sq_eq_sq]; constructor <;> linarith
  L_descent := fun _ _ _ _ ↦ by
    rw [norm_sq_eq_sq]; dsimp only [erratum1MPC, scalarMPC]; nlinarith
  zStar_lipschitz := fun x x' _ _ ↦ by
    have hrew : -x - -x' = -(x - x') := by ring
    rw [hrew, norm_neg, one_mul]
  alg_lipschitz := fun z z' _ _ x x' _ _ ↦ by
    dsimp only [erratum1MPC, scalarMPC]
    have hrew : (z - x) / 2 - (z' - x') / 2 = (1 / 2 : ℝ) * ((z - z') - (x - x')) := by ring
    rw [hrew, norm_mul, Real.norm_of_nonneg (by norm_num), one_mul]
    have hz := norm_fst_le_toLp_two (z - z') (x - x')
    have hx := norm_snd_le_toLp_two (z - z') (x - x')
    have hsub := norm_sub_le (z - z') (x - x')
    linarith
  proj_lipschitz := fun _ _ _ _ ↦ by dsimp only [erratum1MPC, scalarMPC]; rw [one_mul]

/-- Verification of reduced closed-loop stability for `erratum1Plant` and `erratum1MPC`. -/
noncomputable def erratum1Reduced :
    ReducedStabilityAssumption erratum1Plant erratum1MPC erratum1Fast erratum1MPCAssump :=
  scalarReducedHalfSq erratum1_feasSet fun _ ↦ rfl

/-- The level `γ = 1` lies strictly below `gammaMax` for `erratum1Reduced` and `erratum1MPC`. -/
theorem erratum1_one_lt_gammaMax :
    ENNReal.ofReal 1 < gammaMax erratum1Reduced.W (feasSet erratum1MPC) := by
  refine lt_gammaMax_of_exists_gt (γ' := 50) (by norm_num) (by norm_num) ?_
  intro x hx
  rw [erratum1_feasSet]
  have hle : x ^ 2 / 2 ≤ 50 := hx.2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Disproof of the literal quantifier order in the main theorem: choosing `δ_bar > 0` before
quantifying over all `κ ≥ κ_bar` fails forward invariance of `Ω_V(1)` at `(x, ξ, z) = (1, -1, -1)`
when `κ ≥ 4 / δ²`. -/
theorem erratum_thMain_quantifier_order_false :
    ¬ (∃ δ_bar > (0 : ℝ), ∃ κ_bar > (0 : ℝ),
      ∀ δ : ℝ, 0 < δ → δ < δ_bar →
        ∀ κ : ℝ, κ_bar ≤ κ →
          ∀ s ∈ sublevelSet (feasSet erratum1MPC ×ˢ erratum1Plant.domXi ×ˢ erratum1MPC.domZ)
            (compositeLyap erratum1Reduced κ) 1,
            interconnectedStep erratum1Plant erratum1MPC (1 * δ) δ s ∈
              sublevelSet (feasSet erratum1MPC ×ˢ erratum1Plant.domXi ×ˢ erratum1MPC.domZ)
                (compositeLyap erratum1Reduced κ) 1) := by
  rintro ⟨δ_bar, hδ_bar, κ_bar, _, hInv⟩
  let δ : ℝ := min (δ_bar / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ_bar) (by norm_num)
  have hδ_lt : δ < δ_bar := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_bar)
  let κ : ℝ := max κ_bar (4 / δ ^ 2)
  have hs_mem : ((1 : ℝ), (-1 : ℝ), (-1 : ℝ)) ∈
      sublevelSet (feasSet erratum1MPC ×ˢ erratum1Plant.domXi ×ˢ erratum1MPC.domZ)
        (compositeLyap erratum1Reduced κ) 1 := by
    refine ⟨⟨by rw [erratum1_feasSet]; exact ⟨by norm_num, by norm_num⟩,
      Set.mem_univ _, Set.mem_univ _⟩, ?_⟩
    simp only [compositeLyap_apply, erratum1Reduced, scalarReducedHalfSq, erratum1Fast,
      scalarFastHalfSq, erratum1MPC, scalarMPC, erratum1MPCAssump]
    norm_num
  have hV_le : compositeLyap erratum1Reduced κ
      (interconnectedStep erratum1Plant erratum1MPC (1 * δ) δ (1, -1, -1)) ≤ 1 :=
    (hInv δ hδ_pos hδ_lt κ (le_max_left _ _) (1, -1, -1) hs_mem).2
  have hx_next : sampledSlow erratum1Plant (1 * δ) 1 (-1) (erratum1MPC.proj (-1)) δ = 1 - δ := by
    rw [sampledSlow_eq_flow_fst erratum1_isPlantFlow erratum1Slowness (by linarith)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hδ_pos.le]
    dsimp only [erratum1Plant, erratum1MPC, scalarMPC]
    simp only [erratum1Flow_apply]
    ring
  have hξ_next : sampledFast erratum1Plant (1 * δ) 1 (-1) (erratum1MPC.proj (-1)) δ = -1 := by
    rw [sampledFast_eq_flow_snd erratum1_isPlantFlow erratum1Slowness (by linarith)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hδ_pos.le]
    dsimp only [erratum1Plant, erratum1MPC, scalarMPC]
    simp only [erratum1Flow_apply]
    ring
  have hz_next : erratum1MPC.alg (-1) 1 = -1 := by dsimp only [erratum1MPC, scalarMPC]; ring
  rw [interconnectedStep_apply, hx_next, hξ_next, hz_next, compositeLyap_apply] at hV_le
  have hV_eval :
      erratum1Reduced.W (1 - δ) +
        erratum1Fast.G (-1 - erratum1Fast.xiEq (1 - δ) (erratum1MPC.proj (-1))) +
        κ * erratum1MPCAssump.L (-1 - erratum1MPCAssump.zStar (1 - δ)) =
      (1 - δ) ^ 2 / 2 + κ * δ ^ 2 / 2 := by
    dsimp only [erratum1Reduced, scalarReducedHalfSq, erratum1Fast, scalarFastHalfSq,
      erratum1MPC, scalarMPC, erratum1MPCAssump]
    ring
  rw [hV_eval] at hV_le
  have hκδ : 4 ≤ κ * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp (le_max_right _ _)
  have hnonneg : 0 ≤ (1 - δ) ^ 2 / 2 := by positivity
  linarith

end Erratum1

/-! ### 2. Erratum 2: Coupled vs. Frozen Fast Map in the Boundary-Layer Lemma -/

section Erratum2

/-- Explicit continuous-time flow for `(ẋ^c, ε ξ̇^c) = (-x^c, -ξ^c + x^c + u)` on `ℝ × ℝ`. -/
noncomputable def erratum2Flow (ε x ξ u s : ℝ) : ℝ × ℝ := by
  classical
  exact (x * Real.exp (-s),
    if ε = 1 then
      (ξ + x * s) * Real.exp (-s) + u * (1 - Real.exp (-s))
    else
      ξ * Real.exp (-s / ε) +
        x / (1 - ε) * (Real.exp (-s) - Real.exp (-s / ε)) +
        u * (1 - Real.exp (-s / ε)))

/-- First component of `erratum2Flow`. -/
@[simp]
theorem erratum2Flow_fst (ε x ξ u s : ℝ) :
    (erratum2Flow ε x ξ u s).1 = x * Real.exp (-s) := by
  classical
  rfl

/-- Second component of `erratum2Flow` at the resonant value `ε = 1`. -/
@[simp]
theorem erratum2Flow_snd_one (x ξ u s : ℝ) :
    (erratum2Flow 1 x ξ u s).2 = (ξ + x * s) * Real.exp (-s) + u * (1 - Real.exp (-s)) := by
  classical
  simp [erratum2Flow]

/-- Second component of `erratum2Flow` for `ε ≠ 1`. -/
theorem erratum2Flow_snd_ne_one {ε : ℝ} (hε : ε ≠ 1) (x ξ u s : ℝ) :
    (erratum2Flow ε x ξ u s).2 =
      ξ * Real.exp (-s / ε) +
        x / (1 - ε) * (Real.exp (-s) - Real.exp (-s / ε)) +
        u * (1 - Real.exp (-s / ε)) := by
  classical
  simp [erratum2Flow, hε]

/-- Scalar plant `(ẋ^c, ε ξ̇^c) = (-x^c, -ξ^c + x^c + u)` whose fast equilibrium depends on `x`. -/
noncomputable def erratum2Plant : PlantDynamics ℝ ℝ ℝ where
  domX := Set.univ
  domXi := Set.univ
  domU := Set.univ
  fc x _ _ := -x
  gc x ξ u := -ξ + x + u
  flow := erratum2Flow

private theorem hasDerivAt_erratum2Flow_snd {ε : ℝ} (hε : 0 < ε) (x ξ u s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (erratum2Flow ε x ξ u t).2)
      (ε⁻¹ * (-(erratum2Flow ε x ξ u s).2 + x * Real.exp (-s) + u)) s := by
  have hexp1 := hasDerivAt_exp_neg s
  by_cases hε1 : ε = 1
  · subst hε1
    have hfun : (fun t : ℝ ↦ (erratum2Flow 1 x ξ u t).2) =
        fun t : ℝ ↦ (ξ + x * t) * Real.exp (-t) + u * (1 - Real.exp (-t)) := by
      ext t; exact erratum2Flow_snd_one x ξ u t
    rw [hfun, erratum2Flow_snd_one]
    have hlin : HasDerivAt (fun t : ℝ ↦ ξ + x * t) x s := by
      simpa using ((hasDerivAt_id' s).const_mul x).const_add ξ
    have hterm := (hlin.mul hexp1).add (((hasDerivAt_const s (1 : ℝ)).sub hexp1).const_mul u)
    refine hterm.congr_deriv ?_
    simp only [inv_one, one_mul]
    ring
  · have hfun : (fun t : ℝ ↦ (erratum2Flow ε x ξ u t).2) =
        fun t : ℝ ↦ ξ * Real.exp (-t / ε) +
          x / (1 - ε) * (Real.exp (-t) - Real.exp (-t / ε)) +
          u * (1 - Real.exp (-t / ε)) := by
      ext t; exact erratum2Flow_snd_ne_one hε1 x ξ u t
    rw [hfun, erratum2Flow_snd_ne_one hε1]
    have hexpε := hasDerivAt_exp_neg_div ε s
    have hterm := ((hexpε.const_mul ξ).add ((hexp1.sub hexpε).const_mul (x / (1 - ε)))).add
      (((hasDerivAt_const s (1 : ℝ)).sub hexpε).const_mul u)
    refine hterm.congr_deriv ?_
    have hεne : ε ≠ 0 := hε.ne'
    have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε1)
    field_simp [hεne, h1ε]
    ring

/-- Verification that `erratum2Plant.flow` solves the continuous-time plant ODE on `[0, ∞)`. -/
theorem erratum2_isPlantFlow : IsPlantFlow erratum2Plant where
  flow_zero := by
    intro ε _ x _ ξ _ u _
    dsimp only [erratum2Plant]
    ext
    · simp
    · by_cases hε1 : ε = 1
      · subst hε1; simp
      · simp [erratum2Flow_snd_ne_one hε1]
  flow_mem := fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩
  flow_continuousOn := by
    intro ε hε x _ ξ _ u _
    have h1 : Continuous (fun t : ℝ ↦ (erratum2Flow ε x ξ u t).1) := by
      simp only [erratum2Flow_fst]; fun_prop
    have h2 : Continuous (fun t : ℝ ↦ (erratum2Flow ε x ξ u t).2) :=
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_erratum2Flow_snd hε x ξ u s).continuousAt
    exact (h1.prodMk h2).continuousOn
  flow_hasDerivWithinAt := by
    intro ε hε x _ ξ _ u _ s _
    have h1 : HasDerivAt (fun t : ℝ ↦ (erratum2Flow ε x ξ u t).1) (-(x * Real.exp (-s))) s := by
      have hfun : (fun t : ℝ ↦ (erratum2Flow ε x ξ u t).1) = fun t : ℝ ↦ x * Real.exp (-t) := by
        ext t; exact erratum2Flow_fst ε x ξ u t
      rw [hfun]
      exact ((hasDerivAt_exp_neg s).const_mul x).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (erratum2Flow ε x ξ u t).2)
        (ε⁻¹ * (-(erratum2Flow ε x ξ u s).2 + (erratum2Flow ε x ξ u s).1 + u)) s := by
      rw [erratum2Flow_fst]
      exact hasDerivAt_erratum2Flow_snd hε x ξ u s
    exact (HasDerivAt.prodMk h1 h2).hasDerivWithinAt

/-- Verification of global Lipschitz slowness for `erratum2Plant`. -/
noncomputable def erratum2Slowness : PlantSlowness erratum2Plant where
  L_fc := 1
  L_gc := 3
  L_fc_pos := by norm_num
  L_gc_pos := by norm_num
  fc_lipschitz := by
    intro x x' _ _ ξ ξ' _ _ u u' _ _
    dsimp only [erratum2Plant]
    have hrew : -x - -x' = -(x - x') := by ring
    rw [hrew, norm_neg, one_mul]
    exact norm_fst_le_toLp_two (x - x') (WithLp.toLp 2 (ξ - ξ', u - u'))
  gc_lipschitz := by
    intro x x' _ _ ξ ξ' _ _ u u' _ _
    dsimp only [erratum2Plant]
    have hrew : -ξ + x + u - (-ξ' + x' + u') = (x - x') + (-(ξ - ξ') + (u - u')) := by ring
    rw [hrew]
    have h1 := norm_add_le (x - x') (-(ξ - ξ') + (u - u'))
    have h2 := norm_add_le (-(ξ - ξ')) (u - u')
    rw [norm_neg] at h2
    have h3 := norm_tri_le_three_toLp (x - x') (ξ - ξ') (u - u')
    linarith

/-- Verification of uniform fast-subsystem exponential stability for `erratum2Plant`. -/
noncomputable def erratum2Fast : FastSubsystemAssumption erratum2Plant :=
  scalarFastHalfSq rfl (fun x u ↦ x + u) 2 (by norm_num)
    (fun x x' u u' ↦ by
      have hrew : x + u - (x' + u') = (x - x') + (u - u') := by ring
      rw [hrew]
      have hx := norm_fst_le_toLp_two (x - x') (u - u')
      have hu := norm_snd_le_toLp_two (x - x') (u - u')
      have htri := norm_add_le (x - x') (u - u')
      linarith)
    (fun _ _ _ ↦ by dsimp only [erratum2Plant]; ring)

/-- Reduced-order MPC optimizer system for the coupled boundary-layer counterexample. -/
noncomputable def erratum2MPC : MPCOptimizerSystem ℝ ℝ ℝ :=
  scalarMPC (fun z _ ↦ z / 2)

/-- The horizon-one feasible set of `erratum2MPC` equals `[-10, 10]`. -/
theorem erratum2_feasSet : feasSet erratum2MPC = Set.Icc (-10 : ℝ) 10 :=
  feasSet_scalarMPC (fun z _ ↦ z / 2)

/-- Verification of MPC optimizer exponential stability for `erratum2MPC`. -/
noncomputable def erratum2MPCAssump : MPCOptimizerAssumption erratum2Plant erratum2MPC where
  stateSet_subset := Set.subset_univ _
  proj_mem := fun _ _ ↦ Set.mem_univ _
  alg_mem := fun _ _ _ _ ↦ Set.mem_univ _
  zStar _ := 0
  zStar_mem := fun _ _ ↦ Set.mem_univ _
  zStar_fixed := fun _ _ ↦ by dsimp only [erratum2MPC, scalarMPC]; ring
  L ζ := ζ ^ 2 / 2
  L_grad ζ := ζ
  d₁ := 1 / 2
  d₂ := 1 / 2
  d₃ := 3 / 8
  d₄ := 1
  L_zStar := 1
  L_alg := 1
  L_proj := 1
  d₁_pos := by norm_num
  d₂_pos := by norm_num
  d₃_pos := by norm_num
  d₄_pos := by norm_num
  L_zStar_pos := by norm_num
  L_alg_pos := by norm_num
  L_proj_pos := by norm_num
  L_nonneg := fun _ ↦ by positivity
  L_hasDeriv := hasFDerivAt_sq_div_two
  L_grad_lip := fun _ _ ↦ by rw [one_mul]
  L_bounds := fun _ _ _ _ ↦ by rw [sub_zero, norm_sq_eq_sq]; constructor <;> linarith
  L_descent := fun _ _ _ _ ↦ by
    rw [sub_zero, sub_zero, norm_sq_eq_sq]; dsimp only [erratum2MPC, scalarMPC]; nlinarith
  zStar_lipschitz := fun _ _ _ _ ↦ by simp only [sub_self, norm_zero, one_mul]; exact norm_nonneg _
  alg_lipschitz := fun z z' _ _ x x' _ _ ↦ by
    dsimp only [erratum2MPC, scalarMPC]
    have hrew : z / 2 - z' / 2 = (1 / 2 : ℝ) * (z - z') := by ring
    rw [hrew, norm_mul, Real.norm_of_nonneg (by norm_num), one_mul]
    have hz := norm_fst_le_toLp_two (z - z') (x - x')
    have hnn := norm_nonneg (z - z')
    linarith
  proj_lipschitz := fun _ _ _ _ ↦ by dsimp only [erratum2MPC, scalarMPC]; rw [one_mul]

/-- Verification of reduced closed-loop stability for `erratum2Plant` and `erratum2MPC`. -/
noncomputable def erratum2Reduced :
    ReducedStabilityAssumption erratum2Plant erratum2MPC erratum2Fast erratum2MPCAssump :=
  scalarReducedHalfSq erratum2_feasSet fun _ ↦ rfl

/-- Along the coupled flow of `erratum2Plant` starting from `(x, ξ) = (1, 1)` with `u = 0`,
`x^c(s) = e^{-s} < 1` pulls `ξ^c(s)` strictly below `1` for every `ε > 0` and `δ > 0`. -/
theorem erratum2_coupled_fast_lt_one {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (erratum2Plant.flow ε 1 1 0 δ).2 < 1 := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (s / ε) * ((erratum2Flow ε 1 1 0 s).2 - 1)
  have hderiv : ∀ s : ℝ, HasDerivAt φ (ε⁻¹ * Real.exp (s / ε) * (Real.exp (-s) - 1)) s := by
    intro s
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.exp (t / ε)) (ε⁻¹ * Real.exp (s / ε)) s :=
      (((hasDerivAt_id' s).div_const ε).exp).congr_deriv (by rw [one_div]; ring)
    have hξ := (hasDerivAt_erratum2Flow_snd hε 1 1 0 s).sub_const 1
    exact (hmul.mul hξ).congr_deriv (by ring)
  have hanti : StrictAntiOn φ (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hderiv s).deriv]
    have hlt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
    have hpos : 0 < ε⁻¹ * Real.exp (s / ε) := mul_pos (inv_pos.mpr hε) (Real.exp_pos _)
    nlinarith
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    have h0 : (erratum2Flow ε 1 1 0 0).2 = 1 :=
      congrArg Prod.snd (erratum2_isPlantFlow.flow_zero hε (Set.mem_univ 1) (Set.mem_univ 1)
        (Set.mem_univ 0))
    rw [h0]
    ring
  have hφδ : φ δ < 0 := by
    rw [← hφ0]
    exact hanti Set.self_mem_Ici hδ.le hδ
  have hexp_pos : 0 < Real.exp (δ / ε) := Real.exp_pos _
  have hsub_neg : (erratum2Flow ε 1 1 0 δ).2 - 1 < 0 := by
    by_contra hge
    have hnn : 0 ≤ φ δ := mul_nonneg hexp_pos.le (not_lt.mp hge)
    linarith
  exact sub_neg.mp hsub_neg

/-- At `(x, ξtilde, ztilde) = (1, 0, 0)`, the coupled fast update in the boundary-layer lemma gives
strictly positive Lyapunov increment `U(ξtilde⁺, ztilde⁺) - U(0, 0) = G(ξ^c(δ) - 1) > 0` for
every `δ > 0`, `η > 0`, and `κ : ℝ`. -/
theorem erratum2_coupled_tfast_deltaU_pos {κ δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let U : ℝ → ℝ → ℝ := fun a b ↦ erratum2Fast.G a + κ * erratum2MPCAssump.L b
    let x : ℝ := 1
    let ξtilde : ℝ := 0
    let ztilde : ℝ := 0
    let ztilde' : ℝ := erratum2MPC.alg (ztilde + erratum2MPCAssump.zStar x) x -
      erratum2MPCAssump.zStar x
    let tfast : ℝ := -erratum2Fast.xiEq x
      (erratum2MPC.proj (ztilde + erratum2MPCAssump.zStar x)) +
      sampledFast erratum2Plant (η * δ) x
        (ξtilde + erratum2Fast.xiEq x (erratum2MPC.proj (ztilde + erratum2MPCAssump.zStar x)))
        (erratum2MPC.proj (ztilde + erratum2MPCAssump.zStar x)) δ
    let dxiEq : ℝ := erratum2Fast.xiEq x
      (erratum2MPC.proj (ztilde + erratum2MPCAssump.zStar x)) -
      erratum2Fast.xiEq x (erratum2MPC.proj (ztilde' + erratum2MPCAssump.zStar x))
    let ξtilde' : ℝ := tfast + dxiEq
    U ξtilde' ztilde' - U ξtilde ztilde =
      erratum2Fast.G ((erratum2Plant.flow (η * δ) 1 1 0 δ).2 - 1) ∧
    0 < U ξtilde' ztilde' - U ξtilde ztilde := by
  intro U x ξtilde ztilde ztilde' tfast dxiEq ξtilde'
  have hε : 0 < η * δ := mul_pos hη hδ
  have hsf : sampledFast erratum2Plant (η * δ) 1 1 0 δ =
      (erratum2Plant.flow (η * δ) 1 1 0 δ).2 :=
    sampledFast_eq_flow_snd erratum2_isPlantFlow erratum2Slowness hε
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hδ.le
  have hξ_eq : ξtilde' = (erratum2Plant.flow (η * δ) 1 1 0 δ).2 - 1 := by
    dsimp only [ξtilde', tfast, dxiEq, ztilde', x, ξtilde, ztilde,
      erratum2Fast, scalarFastHalfSq, erratum2MPC, scalarMPC, erratum2MPCAssump]
    simp only [add_zero, zero_add]
    rw [hsf]
    ring
  have hz_eq : ztilde' = 0 := by
    dsimp only [ztilde', x, ztilde, erratum2MPC, scalarMPC, erratum2MPCAssump]
    ring
  have hdiff : U ξtilde' ztilde' - U ξtilde ztilde =
      erratum2Fast.G ((erratum2Plant.flow (η * δ) 1 1 0 δ).2 - 1) := by
    rw [hξ_eq, hz_eq]
    dsimp only [U, ξtilde, ztilde, erratum2Fast, scalarFastHalfSq, erratum2MPCAssump]
    ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  dsimp only [erratum2Fast, scalarFastHalfSq]
  have hsq := sq_pos_of_neg (sub_neg.mpr (erratum2_coupled_fast_lt_one hε hδ))
  linarith

/-- Disproof of the boundary-layer Lyapunov decrease bound under the coupled sampled fast map: for
`δ̄₂ = 1` and `η = 1`, no `κ_bar > 0` admits `b₁, b₂, b₃ > 0` satisfying the decrease inequality on
all feasible states, because at `(x, ξtilde, ztilde) = (1, 0, 0)` the increment is strictly
positive while the required upper bound is `0`. -/
theorem erratum_lemmaBl_coupled_tfast_false :
    ¬ (∃ κ_bar > (0 : ℝ), ∀ κ : ℝ, κ_bar < κ → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ b₃ > (0 : ℝ),
        ∀ x ∈ feasSet erratum2MPC, ∀ ξtilde ztilde : ℝ,
          ξtilde + erratum2Fast.xiEq x
            (erratum2MPC.proj (ztilde + erratum2MPCAssump.zStar x)) ∈ erratum2Plant.domXi →
          ztilde + erratum2MPCAssump.zStar x ∈ erratum2MPC.domZ →
          let U : ℝ → ℝ → ℝ := fun a b ↦ erratum2Fast.G a + κ * erratum2MPCAssump.L b
          let ztilde' : ℝ := erratum2MPC.alg (ztilde + erratum2MPCAssump.zStar x) x -
            erratum2MPCAssump.zStar x
          let tfast : ℝ := -erratum2Fast.xiEq x
            (erratum2MPC.proj (ztilde + erratum2MPCAssump.zStar x)) +
            sampledFast erratum2Plant (1 * δ) x
              (ξtilde + erratum2Fast.xiEq x
                (erratum2MPC.proj (ztilde + erratum2MPCAssump.zStar x)))
              (erratum2MPC.proj (ztilde + erratum2MPCAssump.zStar x)) δ
          let dxiEq : ℝ := erratum2Fast.xiEq x
            (erratum2MPC.proj (ztilde + erratum2MPCAssump.zStar x)) -
            erratum2Fast.xiEq x (erratum2MPC.proj (ztilde' + erratum2MPCAssump.zStar x))
          let ξtilde' : ℝ := tfast + dxiEq
          b₁ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ≤ U ξtilde ztilde ∧
          U ξtilde ztilde ≤ b₂ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ∧
          U ξtilde' ztilde' - U ξtilde ztilde ≤ -b₃ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2)) := by
  rintro ⟨κ_bar, _, hBL⟩
  obtain ⟨_, _, _, _, _, _, hbound⟩ :=
    hBL (κ_bar + 1) (by linarith) (1 / 2) (by norm_num) (by norm_num)
  have hx1 : (1 : ℝ) ∈ feasSet erratum2MPC := by
    rw [erratum2_feasSet]; exact ⟨by norm_num, by norm_num⟩
  have hdec := (hbound 1 hx1 0 0 (Set.mem_univ _) (Set.mem_univ _)).2.2
  have hpos := (erratum2_coupled_tfast_deltaU_pos (κ := κ_bar + 1) (δ := 1 / 2) (η := 1)
    (by norm_num) (by norm_num)).2
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_zero] at hdec
  linarith

end Erratum2

/-! ### 3. Erratum 3: Un-Hoisted `δ`-Dependent `b₃` in the Generic Two-Timescale Theorem -/

section Erratum3

/-- Slow discrete-time map `f(x, y, δ) = (1 - δ) x + 10 δ y` for the generic-theorem
counterexample. -/
def erratum3Slow (x y δ : ℝ) : ℝ := (1 - δ) * x + 10 * δ * y

/-- Definitional equality for `erratum3Slow`. -/
theorem erratum3Slow_def :
    erratum3Slow = fun x y δ ↦ (1 - δ) * x + 10 * δ * y := by rfl

/-- Evaluation lemma for `erratum3Slow`. -/
@[simp]
theorem erratum3Slow_apply (x y δ : ℝ) :
    erratum3Slow x y δ = (1 - δ) * x + 10 * δ * y := by rfl

/-- Fast discrete-time map `G(x, y, δ) = (1 - δ²) y` whose contraction rate is `O(δ²)`. -/
def erratum3Fast (_ y δ : ℝ) : ℝ := (1 - δ ^ 2) * y

/-- Definitional equality for `erratum3Fast`. -/
theorem erratum3Fast_def :
    erratum3Fast = fun _ y δ ↦ (1 - δ ^ 2) * y := by rfl

/-- Evaluation lemma for `erratum3Fast`. -/
@[simp]
theorem erratum3Fast_apply (x y δ : ℝ) :
    erratum3Fast x y δ = (1 - δ ^ 2) * y := by rfl

/-- Zero equilibrium manifold `h(x) = 0` for the generic-theorem counterexample. -/
def erratum3Eq (_ : ℝ) : ℝ := 0

/-- Definitional equality for `erratum3Eq`. -/
theorem erratum3Eq_def : erratum3Eq = fun _ ↦ (0 : ℝ) := by rfl

/-- Evaluation lemma for `erratum3Eq`. -/
@[simp]
theorem erratum3Eq_apply (x : ℝ) : erratum3Eq x = 0 := by rfl

/-- Slow Lyapunov function `W(x) = x² / 2` for the generic-theorem counterexample. -/
noncomputable def erratum3W (x : ℝ) : ℝ := x ^ 2 / 2

/-- Definitional equality for `erratum3W`. -/
theorem erratum3W_def : erratum3W = fun x ↦ x ^ 2 / 2 := by rfl

/-- Evaluation lemma for `erratum3W`. -/
@[simp]
theorem erratum3W_apply (x : ℝ) : erratum3W x = x ^ 2 / 2 := by rfl

/-- Fast Lyapunov function `U(ψ) = ψ² / 2` for the generic-theorem counterexample. -/
noncomputable def erratum3U (ψ : ℝ) : ℝ := ψ ^ 2 / 2

/-- Definitional equality for `erratum3U`. -/
theorem erratum3U_def : erratum3U = fun ψ ↦ ψ ^ 2 / 2 := by rfl

/-- Evaluation lemma for `erratum3U`. -/
@[simp]
theorem erratum3U_apply (ψ : ℝ) : erratum3U ψ = ψ ^ 2 / 2 := by rfl

/-- Verification that `(erratum3Slow, erratum3Fast, erratum3Eq, erratum3W, erratum3U)` satisfies
every hypothesis of the generic two-timescale theorem with `δ̄₁ = δ̄₂ = δ̄₃ = δ̄₄ = 1` under the
un-hoisted quantifier `∀ δ ∈ (0, 1), ∃ b₁ b₂ b₃ > 0`. -/
theorem erratum3_satisfies_unhoisted_hypotheses :
    (∀ x : ℝ, ∀ δ : ℝ, 0 < δ → erratum3Eq x = erratum3Fast x (erratum3Eq x) δ) ∧
    (∃ L_eq > (0 : ℝ), ∀ x x' : ℝ, ‖erratum3Eq x - erratum3Eq x'‖ ≤ L_eq * ‖x - x'‖) ∧
    (∀ δ : ℝ, 0 < δ → (0 : ℝ) = erratum3Slow 0 (erratum3Eq 0) δ) ∧
    (∃ L_f > (0 : ℝ), ∃ L_G > (0 : ℝ), ∃ L_f_tilde > (0 : ℝ),
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x y y' : ℝ,
        ‖erratum3Slow x y δ - erratum3Slow x y' δ‖ ≤ δ * L_f * ‖y - y'‖ ∧
        ‖erratum3Fast x y δ - erratum3Fast x y' δ‖ ≤ L_G * ‖y - y'‖ ∧
        ‖erratum3Slow x (erratum3Eq x) δ - x‖ ≤ δ * L_f_tilde * ‖x - (0 : ℝ)‖) ∧
    (ContDiff ℝ 1 erratum3U ∧
      (∀ ψ : ℝ, HasFDerivAt erratum3U (innerSL ℝ ψ) ψ) ∧
      (∃ b₄ > (0 : ℝ), ∀ ψ ψ' : ℝ, ‖ψ - ψ'‖ ≤ b₄ * ‖ψ - ψ'‖) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ b₃ > (0 : ℝ),
          ∀ x ψ : ℝ,
            b₁ * ‖ψ‖ ^ 2 ≤ erratum3U ψ ∧
            erratum3U ψ ≤ b₂ * ‖ψ‖ ^ 2 ∧
            erratum3U (erratum3Fast x (ψ + erratum3Eq x) δ - erratum3Eq x) - erratum3U ψ ≤
              -b₃ * ‖ψ‖ ^ 2)) ∧
    (ContDiff ℝ 1 erratum3W ∧
      (∀ x : ℝ, HasFDerivAt erratum3W (innerSL ℝ x) x) ∧
      (∃ c₄ > (0 : ℝ), ∀ x x' : ℝ, ‖x - x'‖ ≤ c₄ * ‖x - x'‖) ∧
      (∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
        ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x : ℝ,
          c₁ * ‖x - (0 : ℝ)‖ ^ 2 ≤ erratum3W x ∧
          erratum3W x ≤ c₂ * ‖x - (0 : ℝ)‖ ^ 2 ∧
          erratum3W (erratum3Slow x (erratum3Eq x) δ) - erratum3W x ≤
            -δ * c₃ * ‖x - (0 : ℝ)‖ ^ 2)) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x y : ℝ, erratum3Slow x y δ ∈ (Set.univ : Set ℝ)) := by
  refine ⟨fun _ _ _ ↦ by simp, ⟨1, by norm_num, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp,
    ?_, ?_, ?_, fun _ _ _ _ _ ↦ Set.mem_univ _⟩
  · refine ⟨10, by norm_num, 1, by norm_num, 1, by norm_num, fun δ hδ0 hδ1 x y y' ↦ ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · have hrew : erratum3Slow x y δ - erratum3Slow x y' δ = (δ * 10) * (y - y') := by
        simp only [erratum3Slow_apply]; ring
      rw [hrew, norm_mul, Real.norm_of_nonneg (by positivity)]
    · have hrew : erratum3Fast x y δ - erratum3Fast x y' δ = (1 - δ ^ 2) * (y - y') := by
        simp only [erratum3Fast_apply]; ring
      have h1δ : 0 ≤ 1 - δ ^ 2 := by nlinarith
      have hle1 : 1 - δ ^ 2 ≤ 1 := by nlinarith
      rw [hrew, norm_mul, Real.norm_of_nonneg h1δ, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
    · have hrew : erratum3Slow x (erratum3Eq x) δ - x = (-δ) * x := by
        simp only [erratum3Slow_apply, erratum3Eq_apply]; ring
      rw [hrew, sub_zero, norm_mul, norm_neg, Real.norm_of_nonneg hδ0.le, mul_one]
  · refine ⟨contDiff_sq_div_two, hasFDerivAt_sq_div_two,
      ⟨1, by norm_num, fun _ _ ↦ by rw [one_mul]⟩, fun δ hδ0 hδ1 ↦ ?_⟩
    refine ⟨1 / 2, by norm_num, 1 / 2, by norm_num, δ ^ 2 / 2, by positivity, fun x ψ ↦ ?_⟩
    simp only [erratum3U_apply, erratum3Fast_apply, erratum3Eq_apply, add_zero, sub_zero,
      norm_sq_eq_sq]
    refine ⟨by linarith, by linarith, ?_⟩
    have hdiff : ((1 - δ ^ 2) * ψ) ^ 2 / 2 - ψ ^ 2 / 2 + δ ^ 2 / 2 * ψ ^ 2 =
        -(δ ^ 2 * (1 - δ ^ 2) * ψ ^ 2 / 2) := by ring
    have h1δ : 0 ≤ 1 - δ ^ 2 := by nlinarith
    have hnn : 0 ≤ δ ^ 2 * (1 - δ ^ 2) * ψ ^ 2 / 2 := by positivity
    linarith
  · refine ⟨contDiff_sq_div_two, hasFDerivAt_sq_div_two,
      ⟨1, by norm_num, fun _ _ ↦ by rw [one_mul]⟩,
      ⟨1 / 2, by norm_num, 1 / 2, by norm_num, 1 / 2, by norm_num, fun δ hδ0 hδ1 x ↦ ?_⟩⟩
    simp only [erratum3W_apply, erratum3Slow_apply, erratum3Eq_apply, mul_zero, add_zero,
      sub_zero, norm_sq_eq_sq]
    refine ⟨by linarith, by linarith, ?_⟩
    have hdiff : ((1 - δ) * x) ^ 2 / 2 - x ^ 2 / 2 + δ * (1 / 2) * x ^ 2 =
        -(δ * (1 - δ) * x ^ 2 / 2) := by ring
    have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
    have hnn : 0 ≤ δ * (1 - δ) * x ^ 2 / 2 := by positivity
    linarith

/-- Exact composite Lyapunov increment at `(x, y) = (1, 1)` for the generic-theorem
counterexample. -/
theorem erratum3_deltaV_at_one_one (δ : ℝ) :
    erratum3W (erratum3Slow 1 1 δ) +
      erratum3U (erratum3Fast 1 1 δ - erratum3Eq (erratum3Slow 1 1 δ)) -
      erratum3W 1 - erratum3U (1 - erratum3Eq 1) =
    9 * δ + 79 / 2 * δ ^ 2 + δ ^ 4 / 2 := by
  simp only [erratum3W_apply, erratum3U_apply, erratum3Slow_apply, erratum3Fast_apply,
    erratum3Eq_apply]
  ring

/-- Disproof of the generic two-timescale theorem without hoisting `b₃` above `∀ δ`: at
`(x, y) = (1, 1)`, the composite Lyapunov increment equals `9 δ + (79/2) δ² + δ⁴/2 > 0` for
every `δ > 0`, refuting quadratic Lyapunov decrease on any `(0, δ_bar)`. -/
theorem erratum_theoremGeneric_unhoisted_b3_false :
    ¬ (∃ δ_bar : ℝ, 0 < δ_bar ∧ δ_bar < 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ_bar →
        ∃ lam > (0 : ℝ),
          ∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ (Set.univ : Set ℝ),
            erratum3W (erratum3Slow x y δ) +
              erratum3U (erratum3Fast x y δ - erratum3Eq (erratum3Slow x y δ)) -
              erratum3W x - erratum3U (y - erratum3Eq x) ≤
              -lam * (‖x - (0 : ℝ)‖ ^ 2 + ‖y - erratum3Eq x‖ ^ 2)) := by
  rintro ⟨δ_bar, hδ_bar0, _, hDec⟩
  let δ : ℝ := δ_bar / 2
  have hδ0 : 0 < δ := half_pos hδ_bar0
  obtain ⟨lam, hlam, hbound⟩ := hDec δ hδ0 (half_lt_self hδ_bar0)
  have h11 := hbound 1 (Set.mem_univ _) 1 (Set.mem_univ _)
  rw [erratum3_deltaV_at_one_one δ] at h11
  simp only [erratum3Eq_apply, sub_zero, norm_one, one_pow] at h11
  have hpos : 0 < 9 * δ + 79 / 2 * δ ^ 2 + δ ^ 4 / 2 := by positivity
  linarith

end Erratum3

end Papers.arxiv_2606_24641
