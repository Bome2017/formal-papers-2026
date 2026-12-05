module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarStripFourier

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.Renewal.Exponential.Independence

/-!
# Planar Strip Lower-Boundary Exit Measure, Characteristic Functions, and Theorem 5

Constructs the sub-probability exit measure `planarStripLowerExitMeasure` and characteristic
functions `planarStripLowerCharFun{At}` directly from `planarStripExitPos` under `planarWalkProb`,
transfers them across all `IsPlanarOrthogonalProcess` realizations, proves the first-jump renewal
algebraic identities (`\label{algebrain}`, `\label{sonno}`–`\label{natale}`), boundary conditions
(`\label{stripboundarycon}`), and coupled ODE systems (`\label{bivFouriersys}`,
`\label{bivFouriersys2}`), and derives Theorem 5 (`\label{tildeuthm}`) on `[0, L]` for all `α : ℝ`
by uniqueness in `eqOn_Icc_of_complex_symm_coupled_bvp`.

## Main declarations

* `planarStripLowerExitMeasure`, `planarStripLowerExitMeasure_apply`,
  `planarStripLowerExitMeasure_univ`, `planarStripLowerExitMeasure_shift`,
  `IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq`.
* `planarStripLowerCharFunAt`, `planarStripLowerCharFun`, `planarStripLowerCharFunAt_eq`,
  `planarStripLowerCharFun_eq_integral_exitMeasure`, `norm_planarStripLowerCharFun_le`,
  `planarStripLowerCharFun_zero`, `continuous_planarStripLowerCharFun`,
  `measurable_planarStripLowerCharFun_y`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq`.
* `planarStripLowerCharFun_zero_eq`, `planarStripLowerCharFun_two_eq`,
  `planarStripLowerCharFun_one_upper`, `planarStripLowerCharFun_three_lower`,
  `hasDerivAt_planarStripLowerCharFun_one_unreduced`,
  `hasDerivAt_planarStripLowerCharFun_three_unreduced`,
  `hasDerivAt_planarStripLowerCharFun_one`, `hasDerivAt_planarStripLowerCharFun_three`.
* `planarStripLowerCharFun_one_eq`, `planarStripLowerCharFun_three_eq`,
  `planarStripLowerCharFun_zero_eq_formula`, `planarStripLowerCharFun_two_eq_formula`,
  `planarStripLowerCharFunAt_one_eq`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_one`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_three`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_zero`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_two`,
  `continuous_stripFourierU1_alpha`, `continuous_stripFourierU3_alpha`,
  `continuous_stripFourierU0_alpha`, `continuous_stripFourierU2_alpha`.

## Source correspondence

Formalizes Section 4 (`L474–550`) of `arXiv:2605.05430`:
* `\label{bivuj2}`, `\label{algebrain}`, `\label{sonno}`–`\label{natale}`:
  `planarStripLowerExitMeasure`, `planarStripLowerCharFun`,
  `planarStripLowerCharFun_zero_eq`, `planarStripLowerCharFun_two_eq`.
* `\label{bivFouriersys}`, `\label{bivFouriersys2}`, `\label{stripboundarycon}`:
  `hasDerivAt_planarStripLowerCharFun_one_unreduced`,
  `hasDerivAt_planarStripLowerCharFun_three_unreduced`,
  `hasDerivAt_planarStripLowerCharFun_one`, `hasDerivAt_planarStripLowerCharFun_three`,
  `planarStripLowerCharFun_one_upper`, `planarStripLowerCharFun_three_lower`.
* `\label{tildeuthm}`, `\label{uhat1solu}`, `\label{uhat3solu}`:
  `planarStripLowerCharFun_one_eq`, `planarStripLowerCharFun_three_eq`,
  `planarStripLowerCharFun_zero_eq_formula`, `planarStripLowerCharFun_two_eq_formula`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_one`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_three`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_zero`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_two`.

-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section StripExitCharFunAndTheorem5

/-- Sub-probability exit measure `B ↦ ℙ(X(τ) ∈ B, Y(τ) = 0)` on the lower boundary `ℝ × {0}`
for the canonical planar orthogonal process starting at `(x, y)` in direction `d_{j₀}`
(`\label{bivuj2}`). -/
@[expose] noncomputable def planarStripLowerExitMeasure (L c lam x y : ℝ) (j₀ : Fin 4) :
    Measure ℝ :=
  (planarWalkProb.restrict {z | (planarStripExitPos L c lam x y j₀ z).2 = 0}).map
    fun z ↦ (planarStripExitPos L c lam x y j₀ z).1

theorem planarStripLowerExitMeasure_def (L c lam x y : ℝ) (j₀ : Fin 4) :
    planarStripLowerExitMeasure L c lam x y j₀ =
      (planarWalkProb.restrict {z | (planarStripExitPos L c lam x y j₀ z).2 = 0}).map
        fun z ↦ (planarStripExitPos L c lam x y j₀ z).1 := rfl

instance instIsFiniteMeasurePlanarStripLowerExitMeasure (L c lam x y : ℝ) (j₀ : Fin 4) :
    IsFiniteMeasure (planarStripLowerExitMeasure L c lam x y j₀) := by
  rw [planarStripLowerExitMeasure_def]
  infer_instance

theorem planarStripLowerExitMeasure_apply {L c lam x y : ℝ} {j₀ : Fin 4} {A : Set ℝ}
    (hA : MeasurableSet A) :
    (planarStripLowerExitMeasure L c lam x y j₀).real A =
      planarWalkProb.real
        {z | (planarStripExitPos L c lam x y j₀ z).1 ∈ A ∧
          (planarStripExitPos L c lam x y j₀ z).2 = 0} := by
  have hm1 : Measurable fun z : PlanarWalkSpace ↦ (planarStripExitPos L c lam x y j₀ z).1 :=
    measurable_fst.comp (measurable_planarStripExitPos L c lam x y j₀)
  rw [planarStripLowerExitMeasure_def, map_measureReal_apply hm1 hA,
    measureReal_restrict_apply (hm1 hA)]
  congr 1

theorem planarStripLowerExitMeasure_univ (L c lam x y : ℝ) (j₀ : Fin 4) :
    (planarStripLowerExitMeasure L c lam x y j₀).real Set.univ =
      planarStripLowerProb L c lam j₀ x y := by
  rw [planarStripLowerExitMeasure_apply MeasurableSet.univ, planarStripLowerProb_apply]
  congr 1; ext z; simp

private lemma planarStripExitPos_add_x (L c lam x y : ℝ) (j₀ : Fin 4) (z : PlanarWalkSpace) :
    planarStripExitPos L c lam x y j₀ z =
      (x + (planarStripExitPos L c lam 0 y j₀ z).1,
        (planarStripExitPos L c lam 0 y j₀ z).2) := by
  have hpos := planarPosOfSeq_add_x 0 y x c j₀ (planarInterarrivals lam z.1) z.2
    ((canonicalPlanarStripExitTime L c lam 0 y j₀ z).untopD 0)
  rw [zero_add] at hpos
  simp only [planarStripExitPos_apply, planarOrthoPos_apply,
    canonicalPlanarStripExitTime_independent_x L c lam x 0 y j₀]
  exact hpos

theorem planarStripLowerExitMeasure_shift (L c lam x y : ℝ) (j₀ : Fin 4) :
    planarStripLowerExitMeasure L c lam x y j₀ =
      (planarStripLowerExitMeasure L c lam 0 y j₀).map (· + x) := by
  have hS : {z : PlanarWalkSpace | (planarStripExitPos L c lam x y j₀ z).2 = 0} =
      {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y j₀ z).2 = 0} := by
    ext z; simp only [Set.mem_ofPred_eq]; rw [planarStripExitPos_add_x]
  have hm0 : Measurable fun z : PlanarWalkSpace ↦ (planarStripExitPos L c lam 0 y j₀ z).1 :=
    measurable_fst.comp (measurable_planarStripExitPos L c lam 0 y j₀)
  have hfun : (fun z : PlanarWalkSpace ↦ (planarStripExitPos L c lam x y j₀ z).1) =
      (· + x) ∘ fun z : PlanarWalkSpace ↦ (planarStripExitPos L c lam 0 y j₀ z).1 := by
    ext z; simp only [Function.comp_apply]; rw [planarStripExitPos_add_x]; dsimp only; ring
  rw [planarStripLowerExitMeasure_def, planarStripLowerExitMeasure_def, hS, hfun,
    Measure.map_map (by fun_prop : Measurable (· + x)) hm0]

/-- Law invariance of the lower-boundary exit-point distribution across all
`IsPlanarOrthogonalProcess` realizations. -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_exit_mem_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (L : ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    P.real {ω |
      X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω ∈ A ∧
      Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω = 0} =
      (planarStripLowerExitMeasure L c lam x y j₀).real A := by
  rw [planarStripLowerExitMeasure_apply hA]
  exact h.probReal_strip_exitPos_mem_eq L (hA.prod (measurableSet_singleton 0))

/-- Lower-boundary exit-point characteristic function
`𝔼[exp(-i α X(τ)) 1_{Y(τ)=0} | X(0)=x, Y(0)=y, D(0)=d_{j₀}]`. -/
@[expose] noncomputable def planarStripLowerCharFunAt (L c lam α x y : ℝ) (j₀ : Fin 4) : ℂ :=
  ∫ z, (if (planarStripExitPos L c lam x y j₀ z).2 = 0
    then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam x y j₀ z).1)
    else 0) ∂planarWalkProb

theorem planarStripLowerCharFunAt_def (L c lam α x y : ℝ) (j₀ : Fin 4) :
    planarStripLowerCharFunAt L c lam α x y j₀ =
      ∫ z, (if (planarStripExitPos L c lam x y j₀ z).2 = 0
        then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam x y j₀ z).1)
        else 0) ∂planarWalkProb := rfl

/-- Centered lower-boundary exit-point characteristic function starting at `(0, y)`. -/
@[expose] noncomputable def planarStripLowerCharFun (L c lam α y : ℝ) (j₀ : Fin 4) : ℂ :=
  planarStripLowerCharFunAt L c lam α 0 y j₀

theorem planarStripLowerCharFun_def (L c lam α y : ℝ) (j₀ : Fin 4) :
    planarStripLowerCharFun L c lam α y j₀ = planarStripLowerCharFunAt L c lam α 0 y j₀ := rfl

private lemma measurable_charFun_integrand (L c lam α x y : ℝ) (j₀ : Fin 4) :
    Measurable (fun z : PlanarWalkSpace ↦
      if (planarStripExitPos L c lam x y j₀ z).2 = 0
      then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam x y j₀ z).1)
      else 0) :=
  Measurable.ite
    ((measurable_snd.comp (measurable_planarStripExitPos L c lam x y j₀))
      (measurableSet_singleton 0))
    (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_fst.comp (measurable_planarStripExitPos L c lam x y j₀)))))
    measurable_const

private lemma norm_charFun_integrand_le (L c lam α x y : ℝ) (j₀ : Fin 4) (z : PlanarWalkSpace) :
    ‖if (planarStripExitPos L c lam x y j₀ z).2 = 0
      then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam x y j₀ z).1)
      else 0‖ ≤ 1 := by
  split_ifs with h
  · have hre : (-Complex.I * (α : ℂ) * ((planarStripExitPos L c lam x y j₀ z).1 : ℂ)).re = 0 := by
      simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  · simp

theorem planarStripLowerCharFunAt_eq (L c lam α x y : ℝ) (j₀ : Fin 4) :
    planarStripLowerCharFunAt L c lam α x y j₀ =
      Complex.exp (-Complex.I * α * x) * planarStripLowerCharFun L c lam α y j₀ := by
  rw [planarStripLowerCharFunAt_def, planarStripLowerCharFun_def, planarStripLowerCharFunAt_def,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [planarStripExitPos_add_x L c lam x y j₀ z]
  split_ifs
  · rw [← Complex.exp_add]; congr 1; push_cast; ring
  · simp

theorem planarStripLowerCharFun_eq_integral_exitMeasure (L c lam α y : ℝ) (j₀ : Fin 4) :
    planarStripLowerCharFun L c lam α y j₀ =
      ∫ w : ℝ, Complex.exp (-Complex.I * α * w) ∂(planarStripLowerExitMeasure L c lam 0 y j₀) := by
  have hm1 : Measurable fun z : PlanarWalkSpace ↦ (planarStripExitPos L c lam 0 y j₀ z).1 :=
    measurable_fst.comp (measurable_planarStripExitPos L c lam 0 y j₀)
  have hS : MeasurableSet {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y j₀ z).2 = 0} :=
    (measurable_snd.comp (measurable_planarStripExitPos L c lam 0 y j₀)) (measurableSet_singleton 0)
  have hcont : Continuous fun w : ℝ ↦ Complex.exp (-Complex.I * α * w) := by fun_prop
  rw [planarStripLowerExitMeasure_def, integral_map hm1.aemeasurable hcont.aestronglyMeasurable,
    ← integral_indicator hS, planarStripLowerCharFun_def, planarStripLowerCharFunAt_def]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp [Set.indicator]

theorem norm_planarStripLowerCharFun_le (L c lam α y : ℝ) (j₀ : Fin 4) :
    ‖planarStripLowerCharFun L c lam α y j₀‖ ≤ 1 := by
  rw [planarStripLowerCharFun_def, planarStripLowerCharFunAt_def]
  calc ‖∫ z, _ ∂planarWalkProb‖
      ≤ ∫ z, (1 : ℝ) ∂planarWalkProb := norm_integral_le_of_norm_le (integrable_const 1)
          (Eventually.of_forall (norm_charFun_integrand_le L c lam α 0 y j₀))
    _ = 1 := by simp

theorem planarStripLowerCharFun_zero (L c lam y : ℝ) (j₀ : Fin 4) :
    planarStripLowerCharFun L c lam 0 y j₀ = (planarStripLowerProb L c lam j₀ 0 y : ℂ) := by
  have hS : MeasurableSet {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y j₀ z).2 = 0} :=
    (measurable_snd.comp (measurable_planarStripExitPos L c lam 0 y j₀)) (measurableSet_singleton 0)
  rw [planarStripLowerCharFun_def, planarStripLowerCharFunAt_def]
  have heq : (fun z : PlanarWalkSpace ↦
      if (planarStripExitPos L c lam 0 y j₀ z).2 = 0
      then Complex.exp (-Complex.I * (0 : ℝ) * (planarStripExitPos L c lam 0 y j₀ z).1)
      else 0) =
      {z : PlanarWalkSpace | (planarStripExitPos L c lam 0 y j₀ z).2 = 0}.indicator
        (fun _ ↦ (1 : ℂ)) := by
    ext z; simp [Set.indicator]
  rw [heq, integral_indicator_const (1 : ℂ) hS, planarStripLowerProb_apply]
  simp [Complex.real_smul, measureReal_def]

theorem continuous_planarStripLowerCharFun (L c lam y : ℝ) (j₀ : Fin 4) :
    Continuous fun α : ℝ ↦ planarStripLowerCharFun L c lam α y j₀ := by
  refine continuous_of_dominated
    (fun α ↦ (measurable_charFun_integrand L c lam α 0 y j₀).aestronglyMeasurable)
    (fun α ↦ Eventually.of_forall (norm_charFun_integrand_le L c lam α 0 y j₀))
    (integrable_const 1) (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : (planarStripExitPos L c lam 0 y j₀ z).2 = 0
  · simp only [hz, ↓reduceIte]; fun_prop
  · simp only [hz, ↓reduceIte]; exact continuous_const

theorem measurable_planarStripLowerCharFun_y (L c lam α : ℝ) (j₀ : Fin 4) :
    Measurable fun y : ℝ ↦ planarStripLowerCharFun L c lam α y j₀ := by
  let F : ℝ × PlanarWalkSpace → ℂ := fun q ↦
    if (planarStripExitPos L c lam 0 q.1 j₀ q.2).2 = 0
    then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam 0 q.1 j₀ q.2).1)
    else 0
  have hpos_m : Measurable fun q : ℝ × PlanarWalkSpace ↦ planarStripExitPos L c lam 0 q.1 j₀ q.2 :=
    (measurable_planarStripExitPos_uncurry L c lam j₀).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hFm : Measurable F :=
    Measurable.ite ((measurable_snd.comp hpos_m) (measurableSet_singleton 0))
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp hpos_m))))
      measurable_const
  exact (hFm.stronglyMeasurable.integral_prod_right' (ν := planarWalkProb)).measurable

/-- Invariance of the lower-boundary exit characteristic function across all
`IsPlanarOrthogonalProcess` realizations. -/
theorem IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (L α : ℝ) :
    ∫ ω,
        (if Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
            (horizontalStrip L) ω).untopD 0) ω = 0
          then Complex.exp (-Complex.I * α *
            X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
              (horizontalStrip L) ω).untopD 0) ω)
          else 0) ∂P =
      planarStripLowerCharFunAt L c lam α x y j₀ :=
  h.integral_strip_lower_comp_eq L
    (by fun_prop : Measurable fun w : ℝ ↦ Complex.exp (-Complex.I * α * w))

private lemma integral_planarWalkProb_split_complex {G : ℝ≥0 → Bool → PlanarWalkSpace → ℂ}
    (hG : Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb)) :
    ∫ z, G (z.1 0) (z.2 0) (planarWalkShift z) ∂planarWalkProb =
      ∫ u : ℝ≥0, ((∫ z', G u true z' ∂planarWalkProb +
        ∫ z', G u false z' ∂planarWalkProb) / 2)
          ∂TauCeti.Probability.nnrealExpMeasure 1 := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have : IsProbabilityMeasure equiprobBoolProb := isProbabilityMeasure_equiprobBoolProb
  have h1 : ∫ z, G (z.1 0) (z.2 0) (planarWalkShift z) ∂planarWalkProb =
      ∫ q : (ℝ≥0 × Bool) × PlanarWalkSpace, G q.1.1 q.1.2 q.2
        ∂(((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
          planarWalkProb) := by
    rw [← map_planarWalkSplit,
      integral_map measurable_planarWalkSplit.aemeasurable
        (map_planarWalkSplit ▸ hG.aestronglyMeasurable)]; rfl
  rw [h1, integral_prod _ hG, integral_prod _ hG.integral_prod_left]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [equiprobBoolProb_def, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, Complex.real_smul]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  push_cast; ring

private lemma integral_nnrealExp_div_Iic_eq_complex {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (g : ℝ → ℂ) :
    ∫ u : ℝ≥0, (Set.Iic T).indicator g ((u : ℝ) / lam)
        ∂TauCeti.Probability.nnrealExpMeasure 1 =
      ∫ s in (0 : ℝ)..T, ((lam * Real.exp (-(lam * s)) : ℝ) : ℂ) * g s := by
  rw [integral_nnrealExp_div_eq hlam]
  have hind : (fun s : ℝ ↦ (lam * Real.exp (-(lam * s))) • (Set.Iic T).indicator g s) =
      (Set.Iic T).indicator (fun s : ℝ ↦ ((lam * Real.exp (-(lam * s)) : ℝ) : ℂ) * g s) := by
    funext s; simp only [Set.indicator_apply, Complex.real_smul]; split_ifs <;> ring
  rw [hind, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hT]

private lemma integral_exp_shift_up_complex {L c lam y : ℝ} (hc : 0 < c) (F : ℝ → ℂ) :
    ∫ s in (0 : ℝ)..((L - y) / c), ((lam * Real.exp (-(lam * s)) : ℝ) : ℂ) * F (y + c * s) =
      ∫ v in y..L, ((lam / c * Real.exp (-(lam / c) * (v - y)) : ℝ) : ℂ) * F v := by
  have hcov := intervalIntegral.integral_comp_mul_add
    (fun v : ℝ ↦ ((lam / c * Real.exp (-(lam / c) * (v - y)) : ℝ) : ℂ) * F v) hc.ne' y
    (a := 0) (b := (L - y) / c)
  have hend : c * ((L - y) / c) + y = L := by field_simp [hc.ne']; ring
  rw [mul_zero, zero_add, hend, Complex.real_smul] at hcov
  have hmul : ∫ s in (0 : ℝ)..((L - y) / c),
      ((lam * Real.exp (-(lam * s)) : ℝ) : ℂ) * F (y + c * s) =
      (c : ℂ) * ∫ s in (0 : ℝ)..((L - y) / c),
        ((lam / c * Real.exp (-(lam / c) * (c * s + y - y)) : ℝ) : ℂ) * F (c * s + y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (-(lam * s)) = Real.exp (-(lam / c) * (c * s + y - y)) := by
      congr 1; field_simp [hc.ne']; ring
    rw [hexp, add_comm y (c * s)]
    push_cast
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp [hc']
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [hmul, hcov, ← mul_assoc]; push_cast; rw [mul_inv_cancel₀ hc', one_mul]

private lemma integral_exp_shift_down_complex {c lam y : ℝ} (hc : 0 < c) (F : ℝ → ℂ) :
    ∫ s in (0 : ℝ)..(y / c), ((lam * Real.exp (-(lam * s)) : ℝ) : ℂ) * F (y - c * s) =
      ∫ v in (0 : ℝ)..y, ((lam / c * Real.exp (-(lam / c) * (y - v)) : ℝ) : ℂ) * F v := by
  have hcov := intervalIntegral.integral_comp_mul_add
    (fun v : ℝ ↦ ((lam / c * Real.exp (-(lam / c) * (y - v)) : ℝ) : ℂ) * F v)
    (neg_ne_zero.mpr hc.ne') y (a := 0) (b := y / c)
  have hstart : -c * (y / c) + y = 0 := by field_simp [hc.ne']; ring
  rw [mul_zero, zero_add, hstart, intervalIntegral.integral_symm 0 y, Complex.real_smul] at hcov
  have hcov' : ∫ x in (0 : ℝ)..(y / c),
      ((lam / c * Real.exp (-(lam / c) * (y - (-c * x + y))) : ℝ) : ℂ) * F (-c * x + y) =
      ((c⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..y,
        ((lam / c * Real.exp (-(lam / c) * (y - x)) : ℝ) : ℂ) * F x := by
    simpa [neg_mul, neg_neg, smul_neg, Complex.ofReal_neg, Complex.ofReal_inv] using hcov
  have hmul : ∫ s in (0 : ℝ)..(y / c),
      ((lam * Real.exp (-(lam * s)) : ℝ) : ℂ) * F (y - c * s) =
      (c : ℂ) * ∫ s in (0 : ℝ)..(y / c),
        ((lam / c * Real.exp (-(lam / c) * (y - (-c * s + y))) : ℝ) : ℂ) * F (-c * s + y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (-(lam * s)) = Real.exp (-(lam / c) * (y - (-c * s + y))) := by
      congr 1; field_simp [hc.ne']; ring
    rw [hexp, sub_eq_add_neg y (c * s), add_comm y (-(c * s)), neg_mul]
    push_cast
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp [hc']
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [hmul, hcov', ← mul_assoc]; push_cast; rw [mul_inv_cancel₀ hc', one_mul]

private lemma ae_shift_stripExitTime_lt_top_of_cond_aux {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (j₀ : Fin 4) {fx fy : ℝ≥0 → ℝ} (hfx : Measurable fx) (hfy : Measurable fy)
    {P : ℝ≥0 → Prop} (hPm : MeasurableSet {u : ℝ≥0 | P u})
    (hfy_mem : ∀ u : ℝ≥0, P u → fy u ∈ Set.Icc 0 L) :
    ∀ᵐ z ∂planarWalkProb, P (z.1 0) →
      canonicalPlanarStripExitTime L c lam
        (fx (z.1 0)) (fy (z.1 0)) (j₀ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
  have hae_fin : ∀ᵐ q ∂(((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod
      planarWalkProb),
      P q.1.1 →
      canonicalPlanarStripExitTime L c lam
        (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤ := by
    have hms_fin : MeasurableSet {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
        P q.1.1 →
        canonicalPlanarStripExitTime L c lam
          (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} := by
      have heq : {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
          P q.1.1 →
          canonicalPlanarStripExitTime L c lam
            (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} =
          {q : (ℝ≥0 × Bool) × PlanarWalkSpace | P q.1.1}ᶜ ∪
          {q : (ℝ≥0 × Bool) × PlanarWalkSpace |
            canonicalPlanarStripExitTime L c lam
              (fx q.1.1) (fy q.1.1) (j₀ + if q.1.2 then 1 else 3) q.2 < ⊤} := by
        ext q; simp [imp_iff_not_or]
      rw [heq]
      exact (hPm.preimage (measurable_fst.comp measurable_fst)).compl.union
        (measurableSet_lt (measurable_canonicalPlanarStripExitTime_cond j₀
          (hfx.comp (measurable_fst.comp measurable_fst))
          (hfy.comp (measurable_fst.comp measurable_fst))) measurable_const)
    rw [Measure.ae_prod_iff_ae_ae hms_fin]
    refine Eventually.of_forall fun ⟨u, b⟩ ↦ ?_
    dsimp only
    by_cases hu : P u
    · filter_upwards [ae_canonicalPlanarStripExitTime_lt_top hL hc hlam
        (j₀ + if b then 1 else 3) (fx u) (hfy_mem u hu)] with z' hz' _
      exact hz'
    · exact Eventually.of_forall fun _ h ↦ absurd h hu
  have hpre := measurePreserving_planarWalkSplit.quasiMeasurePreserving.ae hae_fin
  filter_upwards [hpre] with z hz hp
  have hs1 : (planarWalkSplit z).1.1 = z.1 0 := rfl
  have hs2 : (planarWalkSplit z).1.2 = z.2 0 := rfl
  have hs3 : (planarWalkSplit z).2 = planarWalkShift z := rfl
  rw [hs1, hs2, hs3] at hz
  exact hz hp

private lemma integrable_complex_kernel (G : ℝ≥0 → Bool → PlanarWalkSpace → ℂ)
    (hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
    (hb : ∀ q : (ℝ≥0 × Bool) × PlanarWalkSpace, ‖G q.1.1 q.1.2 q.2‖ ≤ 1) :
    Integrable (fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2)
      (((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb) := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have : IsProbabilityMeasure equiprobBoolProb := isProbabilityMeasure_equiprobBoolProb
  exact Integrable.of_bound hGm.aestronglyMeasurable 1 (Eventually.of_forall hb)

private lemma planarStripLowerCharFun_horiz_eq {L c lam α : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {j₀ : Fin 4} (hj : j₀ = 0 ∨ j₀ = 2) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerCharFun L c lam α y j₀ =
      (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * (planarOrthoDir j₀).1 * c * α)) *
        (planarStripLowerCharFun L c lam α y 1 + planarStripLowerCharFun L c lam α y 3) := by
  let fx : ℝ≥0 → ℝ := fun u ↦ c * (planarOrthoDir j₀).1 * ((u : ℝ) / lam)
  let fy : ℝ≥0 → ℝ := fun _ ↦ y
  have hfxm : Measurable fx := by fun_prop
  let G : ℝ≥0 → Bool → PlanarWalkSpace → ℂ := fun u b z' ↦
    if (planarStripExitPos L c lam (fx u) (fy u) (j₀ + if b then 1 else 3) z').2 = 0
    then Complex.exp
      (-Complex.I * α * (planarStripExitPos L c lam (fx u) (fy u) (j₀ + if b then 1 else 3) z').1)
    else 0
  have hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2 := by
    have hm_pos := measurable_planarStripExitPos_cond (L := L) (c := c) (lam := lam) j₀
      (hfxm.comp (measurable_fst.comp measurable_fst)) (measurable_const (a := y))
    exact Measurable.ite ((measurable_snd.comp hm_pos) (measurableSet_singleton 0))
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp hm_pos))))
      measurable_const
  have hGint := integrable_complex_kernel G hGm fun q ↦ by
    dsimp only [G]; split_ifs <;> simp [Complex.norm_exp]
  have hshift_fin := ae_shift_stripExitTime_lt_top_of_cond_aux hL hc hlam j₀ hfxm measurable_const
    MeasurableSet.univ fun _ _ ↦ hy
  have hae : (fun z ↦ if (planarStripExitPos L c lam 0 y j₀ z).2 = 0
      then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam 0 y j₀ z).1) else 0) =ᵐ[
      planarWalkProb] fun z ↦ G (z.1 0) (z.2 0) (planarWalkShift z) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam, hshift_fin] with z ⟨_, htend⟩ hfin
    have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
        planarOrthoPos 0 y c lam j₀ t z ∈ horizontalStrip L := by
      intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht]
      rcases hj with rfl | rfl <;> simpa using hy
    have hs₀_eq : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
      simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
    have hy_eq : y + c * (planarOrthoDir j₀).2 * (planarInterarrivals lam z.1 0 : ℝ) = y := by
      rcases hj with rfl | rfl <;> simp
    have hx_eq : 0 + c * (planarOrthoDir j₀).1 * (planarInterarrivals lam z.1 0 : ℝ) =
        fx (z.1 0) := by
      rw [zero_add, hs₀_eq]
    have hfin' : canonicalPlanarStripExitTime L c lam
        (0 + c * (planarOrthoDir j₀).1 * (planarInterarrivals lam z.1 0 : ℝ))
        (y + c * (planarOrthoDir j₀).2 * (planarInterarrivals lam z.1 0 : ℝ))
        (j₀ + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
      rw [hx_eq, hy_eq]; exact hfin trivial
    have hpos := (stripExit_untop_and_pos_of_stay htend hstay hfin').2
    simp only [G, fy, hpos, hx_eq, hy_eq]
  rw [planarStripLowerCharFun_def, planarStripLowerCharFunAt_def, integral_congr_ae hae,
    integral_planarWalkProb_split_complex hGint]
  have hinner (u : ℝ≥0) :
      ((∫ z', G u true z' ∂planarWalkProb + ∫ z', G u false z' ∂planarWalkProb) / 2) =
        Complex.exp (-Complex.I * α * (c * (planarOrthoDir j₀).1) * ((u : ℝ) / lam)) *
          ((planarStripLowerCharFun L c lam α y 1 +
            planarStripLowerCharFun L c lam α y 3) / 2) := by
    have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb =
        Complex.exp (-Complex.I * α * (fx u)) *
          planarStripLowerCharFun L c lam α y (j₀ + if b then 1 else 3) := by
      change planarStripLowerCharFunAt L c lam α (fx u) y (j₀ + if b then 1 else 3) = _
      exact planarStripLowerCharFunAt_eq L c lam α (fx u) y (j₀ + if b then 1 else 3)
    rw [hev true, hev false]
    have hfx_eq : (-Complex.I * (α : ℂ) * (fx u : ℂ)) =
        -Complex.I * α * (c * (planarOrthoDir j₀).1) * (((u : ℝ) / lam : ℝ) : ℂ) := by
      dsimp only [fx]; push_cast; ring
    rw [hfx_eq]
    rcases hj with rfl | rfl
    · have h0t : (0 : Fin 4) + (if true then 1 else 3) = 1 := by decide
      have h0f : (0 : Fin 4) + (if false then 1 else 3) = 3 := by decide
      rw [h0t, h0f]; simp only [Complex.ofReal_div]; ring
    · have h2t : (2 : Fin 4) + (if true then 1 else 3) = 3 := by decide
      have h2f : (2 : Fin 4) + (if false then 1 else 3) = 1 := by decide
      rw [h2t, h2f]; simp only [Complex.ofReal_div]; ring
  simp_rw [hinner]
  rw [integral_mul_const]
  have hconv : ∫ a : ℝ≥0,
      Complex.exp (-Complex.I * α * (c * (planarOrthoDir j₀).1) * ((a : ℝ) / lam))
        ∂TauCeti.Probability.nnrealExpMeasure 1 =
      ∫ s in Set.Ioi (0 : ℝ),
        (lam * Real.exp (-(lam * s))) •
          Complex.exp (-Complex.I * α * (c * (planarOrthoDir j₀).1) * s) := by
    simp_rw [← Complex.ofReal_div]
    exact integral_nnrealExp_div_eq hlam
      (f := fun s : ℝ ↦ Complex.exp (-Complex.I * α * (c * (planarOrthoDir j₀).1) * s))
  rw [hconv]
  let a : ℂ := -(lam : ℂ) - Complex.I * α * c * (planarOrthoDir j₀).1
  have ha_re : a.re < 0 := by simp [a, hlam]
  have hint_eq : ∫ s in Set.Ioi (0 : ℝ),
      (lam * Real.exp (-(lam * s))) •
        Complex.exp (-Complex.I * α * (c * (planarOrthoDir j₀).1) * s) =
      (lam : ℂ) * ∫ s in Set.Ioi (0 : ℝ), Complex.exp (a * (s : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; dsimp only [a]; push_cast; ring
  rw [hint_eq, integral_exp_mul_complex_Ioi ha_re 0]
  have ha_ne : a ≠ 0 := fun h ↦ by have := ha_re; rw [h] at this; simp at this
  have hd_ne : ((lam : ℂ) + Complex.I * (planarOrthoDir j₀).1 * c * α) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd2_ne : 2 * ((lam : ℂ) + Complex.I * (planarOrthoDir j₀).1 * c * α) ≠ 0 :=
    mul_ne_zero two_ne_zero hd_ne
  have hnorm : (lam : ℂ) * (-Complex.exp (a * ((0 : ℝ) : ℂ)) / a) =
      (lam : ℂ) / ((lam : ℂ) + Complex.I * (planarOrthoDir j₀).1 * c * α) := by
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [← mul_div_assoc, mul_neg_one, div_eq_div_iff ha_ne hd_ne]; dsimp only [a]; ring
  rw [hnorm]; field_simp [hd_ne, hd2_ne]

/-- Algebraic Fourier identity for initial rightward motion (`\label{algebrain}`, `\label{natale}`):
`φ₀(α, y) = (λ / (2 (λ + i c α))) (φ₁(α, y) + φ₃(α, y))`. -/
theorem planarStripLowerCharFun_zero_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (α : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerCharFun L c lam α y 0 =
      (lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α)) *
        (planarStripLowerCharFun L c lam α y 1 + planarStripLowerCharFun L c lam α y 3) := by
  simpa using planarStripLowerCharFun_horiz_eq (α := α) hL hc hlam (Or.inl rfl) hy

/-- Algebraic Fourier identity for initial leftward motion (`\label{algebrain}`):
`φ₂(α, y) = (λ / (2 (λ - i c α))) (φ₁(α, y) + φ₃(α, y))`. -/
theorem planarStripLowerCharFun_two_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (α : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerCharFun L c lam α y 2 =
      (lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α)) *
        (planarStripLowerCharFun L c lam α y 1 + planarStripLowerCharFun L c lam α y 3) := by
  simpa [sub_eq_add_neg, mul_neg] using
    planarStripLowerCharFun_horiz_eq (α := α) hL hc hlam (Or.inr rfl) hy

private lemma planarStripLowerCharFun_zero_add_two {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerCharFun L c lam α y 0 + planarStripLowerCharFun L c lam α y 2 =
      ((lam ^ 2 / (lam ^ 2 + c ^ 2 * α ^ 2) : ℝ) : ℂ) *
        (planarStripLowerCharFun L c lam α y 1 + planarStripLowerCharFun L c lam α y 3) := by
  rw [planarStripLowerCharFun_zero_eq hL hc hlam α hy,
    planarStripLowerCharFun_two_eq hL hc hlam α hy, ← add_mul]
  have h1 : ((lam : ℂ) + Complex.I * c * α) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have h2 : ((lam : ℂ) - Complex.I * c * α) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hden : ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : lam ^ 2 + c ^ 2 * α ^ 2 ≠ 0)
  congr 1; push_cast; field_simp [h1, h2, hden]
  linear_combination 2 * (lam : ℂ) ^ 2 * (c : ℂ) ^ 2 * (α : ℂ) ^ 2 * Complex.I_sq

/-- Upper boundary condition `φ₁(α, L) = 0` (`\label{stripboundarycon}`). -/
theorem planarStripLowerCharFun_one_upper {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α : ℝ) :
    planarStripLowerCharFun L c lam α L 1 = 0 := by
  rw [planarStripLowerCharFun_def, planarStripLowerCharFunAt_def]
  have hae : (fun z : PlanarWalkSpace ↦
      if (planarStripExitPos L c lam 0 L 1 z).2 = 0
      then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam 0 L 1 z).1) else 0) =ᵐ[
      planarWalkProb] fun _ ↦ (0 : ℂ) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam] with z ⟨hpos, _⟩
    have hhead : Real.toNNReal ((L - L) / c) < planarInterarrivals lam z.1 0 := by
      simpa using hpos 0
    have hpos_eq := (stripExitPos_eq_of_direct_up (x := 0) hc hL.le le_rfl hhead).2
    simp [hpos_eq, hL.ne']
  rw [integral_congr_ae hae, integral_zero]

/-- Lower boundary condition `φ₃(α, 0) = 1` (`\label{stripboundarycon}`). -/
theorem planarStripLowerCharFun_three_lower {L c lam : ℝ} (hc : 0 < c)
    (hlam : 0 < lam) (α : ℝ) :
    planarStripLowerCharFun L c lam α 0 3 = 1 := by
  rw [planarStripLowerCharFun_def, planarStripLowerCharFunAt_def]
  have hae : (fun z : PlanarWalkSpace ↦
      if (planarStripExitPos L c lam 0 0 3 z).2 = 0
      then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam 0 0 3 z).1) else 0) =ᵐ[
      planarWalkProb] fun _ ↦ (1 : ℂ) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam] with z ⟨hpos, _⟩
    have hpos_eq := (stripExitPos_eq_of_direct_down_zero (L := L) (x := 0) hc (hpos 0)).2
    simp [hpos_eq]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

private lemma planarStripLowerCharFun_one_eq_integral {L c lam α : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerCharFun L c lam α y 1 =
      ∫ w in y..L, ((lam / c * Real.exp (-(lam / c) * (w - y)) : ℝ) : ℂ) *
        ((planarStripLowerCharFun L c lam α w 0 + planarStripLowerCharFun L c lam α w 2) / 2) := by
  let T : ℝ := (L - y) / c
  have hT : 0 ≤ T := div_nonneg (sub_nonneg.mpr hy.2) hc.le
  let fy : ℝ≥0 → ℝ := fun u ↦ y + c * ((u : ℝ) / lam)
  have hfym : Measurable fy := by fun_prop
  let G : ℝ≥0 → Bool → PlanarWalkSpace → ℂ := fun u b z' ↦
    if (u : ℝ) / lam ≤ T then
      if (planarStripExitPos L c lam 0 (fy u) (1 + if b then 1 else 3) z').2 = 0
      then Complex.exp (-Complex.I * α *
        (planarStripExitPos L c lam 0 (fy u) (1 + if b then 1 else 3) z').1) else 0
    else 0
  have hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2 := by
    have hm_pos := measurable_planarStripExitPos_cond (L := L) (c := c) (lam := lam) 1
      (measurable_const (a := (0 : ℝ))) (hfym.comp (measurable_fst.comp measurable_fst))
    have hAm : MeasurableSet {q : (ℝ≥0 × Bool) × PlanarWalkSpace | (q.1.1 : ℝ) / lam ≤ T} :=
      measurableSet_le (by fun_prop) measurable_const
    exact Measurable.ite hAm (Measurable.ite
      ((measurable_snd.comp hm_pos) (measurableSet_singleton 0))
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp hm_pos))))
      measurable_const) measurable_const
  have hGint := integrable_complex_kernel G hGm fun q ↦ by
    dsimp only [G]; split_ifs <;> simp [Complex.norm_exp]
  have hshift_fin := ae_shift_stripExitTime_lt_top_of_cond_aux hL hc hlam 1
    (fx := fun _ ↦ (0 : ℝ)) measurable_const hfym
    (P := fun u : ℝ≥0 ↦ (u : ℝ) / lam ≤ T)
    (measurableSet_le (by fun_prop) measurable_const) fun u hu ↦ by
      dsimp only [fy]
      exact ⟨by have := hy.1; positivity, by linarith [(le_div_iff₀' hc).mp hu]⟩
  have hae : (fun z ↦ if (planarStripExitPos L c lam 0 y 1 z).2 = 0
      then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam 0 y 1 z).1) else 0) =ᵐ[
      planarWalkProb] fun z ↦ G (z.1 0) (z.2 0) (planarWalkShift z) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam, hshift_fin] with z ⟨_, htend⟩ hfin
    by_cases hu : ((z.1 0 : ℝ≥0) : ℝ) / lam ≤ T
    · have hs₀_eq : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
        simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
      have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
          planarOrthoPos 0 y c lam 1 t z ∈ horizontalStrip L := by
        intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht,
          planarOrthoDir_one]
        have ht_le : (t : ℝ) ≤ T := (NNReal.coe_le_coe.mpr ht).trans (hs₀_eq ▸ hu)
        dsimp only; simp only [mul_one]
        exact ⟨by have := hy.1; positivity, by linarith [(le_div_iff₀' hc).mp ht_le]⟩
      have hx_eq : 0 + c * (planarOrthoDir 1).1 * (planarInterarrivals lam z.1 0 : ℝ) = 0 := by
        simp [planarOrthoDir_one]
      have hy_eq : y + c * (planarOrthoDir 1).2 * (planarInterarrivals lam z.1 0 : ℝ) =
          fy (z.1 0) := by
        rw [hs₀_eq]; simp [fy, planarOrthoDir_one]
      have hfin' : canonicalPlanarStripExitTime L c lam
          (0 + c * (planarOrthoDir 1).1 * (planarInterarrivals lam z.1 0 : ℝ))
          (y + c * (planarOrthoDir 1).2 * (planarInterarrivals lam z.1 0 : ℝ))
          (1 + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
        rw [hx_eq, hy_eq]; exact hfin hu
      have hpos := (stripExit_untop_and_pos_of_stay htend hstay hfin').2
      simp only [G, hu, ↓reduceIte, hpos, hx_eq, hy_eq]
    · push Not at hu
      have hhead : Real.toNNReal T < planarInterarrivals lam z.1 0 := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT, planarInterarrivals_apply,
          NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
        exact hu
      have hpos := (stripExitPos_eq_of_direct_up (x := 0) hc hy.1 hy.2 hhead).2
      simp [G, not_le.mpr hu, hpos, hL.ne']
  rw [planarStripLowerCharFun_def, planarStripLowerCharFunAt_def, integral_congr_ae hae,
    integral_planarWalkProb_split_complex hGint]
  have hinner (u : ℝ≥0) :
      ((∫ z', G u true z' ∂planarWalkProb + ∫ z', G u false z' ∂planarWalkProb) / 2) =
        (Set.Iic T).indicator (fun s ↦
          (planarStripLowerCharFun L c lam α (y + c * s) 0 +
            planarStripLowerCharFun L c lam α (y + c * s) 2) / 2) ((u : ℝ) / lam) := by
    by_cases hu : (u : ℝ) / lam ≤ T
    · have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb =
          planarStripLowerCharFun L c lam α (y + c * ((u : ℝ) / lam)) (1 + if b then 1 else 3) := by
        simp only [G, hu, ↓reduceIte, fy]; rfl
      rw [hev true, hev false, Set.indicator_of_mem hu]
      have h13 : (1 : Fin 4) + (if true then 1 else 3) = 2 := by decide
      have h10 : (1 : Fin 4) + (if false then 1 else 3) = 0 := by decide
      rw [h13, h10, add_comm]
    · simp [G, hu]
  simp_rw [hinner]
  rw [integral_nnrealExp_div_Iic_eq_complex hlam hT]
  dsimp only [T]
  exact integral_exp_shift_up_complex hc (fun w ↦
    (planarStripLowerCharFun L c lam α w 0 + planarStripLowerCharFun L c lam α w 2) / 2)

private lemma planarStripLowerCharFun_three_eq_integral {L c lam α : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerCharFun L c lam α y 3 =
      ((Real.exp (-(lam / c) * y) : ℝ) : ℂ) +
        ∫ w in (0 : ℝ)..y, ((lam / c * Real.exp (-(lam / c) * (y - w)) : ℝ) : ℂ) *
          ((planarStripLowerCharFun L c lam α w 0 +
            planarStripLowerCharFun L c lam α w 2) / 2) := by
  let T : ℝ := y / c
  have hT : 0 ≤ T := div_nonneg hy.1 hc.le
  let fy : ℝ≥0 → ℝ := fun u ↦ y - c * ((u : ℝ) / lam)
  have hfym : Measurable fy := by fun_prop
  let G : ℝ≥0 → Bool → PlanarWalkSpace → ℂ := fun u b z' ↦
    if (u : ℝ) / lam ≤ T then
      if (planarStripExitPos L c lam 0 (fy u) (3 + if b then 1 else 3) z').2 = 0
      then Complex.exp (-Complex.I * α *
        (planarStripExitPos L c lam 0 (fy u) (3 + if b then 1 else 3) z').1) else 0
    else 1
  have hGm : Measurable fun q : (ℝ≥0 × Bool) × PlanarWalkSpace ↦ G q.1.1 q.1.2 q.2 := by
    have hm_pos := measurable_planarStripExitPos_cond (L := L) (c := c) (lam := lam) 3
      (measurable_const (a := (0 : ℝ))) (hfym.comp (measurable_fst.comp measurable_fst))
    have hAm : MeasurableSet {q : (ℝ≥0 × Bool) × PlanarWalkSpace | (q.1.1 : ℝ) / lam ≤ T} :=
      measurableSet_le (by fun_prop) measurable_const
    exact Measurable.ite hAm (Measurable.ite
      ((measurable_snd.comp hm_pos) (measurableSet_singleton 0))
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp (measurable_fst.comp hm_pos))))
      measurable_const) measurable_const
  have hGint := integrable_complex_kernel G hGm fun q ↦ by
    dsimp only [G]; split_ifs <;> simp [Complex.norm_exp]
  have hshift_fin := ae_shift_stripExitTime_lt_top_of_cond_aux hL hc hlam 3
    (fx := fun _ ↦ (0 : ℝ)) measurable_const hfym
    (P := fun u : ℝ≥0 ↦ (u : ℝ) / lam ≤ T)
    (measurableSet_le (by fun_prop) measurable_const) fun u hu ↦ by
      dsimp only [fy]
      have : 0 ≤ c * ((u : ℝ) / lam) := by positivity
      exact ⟨by linarith [(le_div_iff₀' hc).mp hu], by linarith [hy.2]⟩
  have hae : (fun z ↦ if (planarStripExitPos L c lam 0 y 3 z).2 = 0
      then Complex.exp (-Complex.I * α * (planarStripExitPos L c lam 0 y 3 z).1) else 0) =ᵐ[
      planarWalkProb] fun z ↦ G (z.1 0) (z.2 0) (planarWalkShift z) := by
    filter_upwards [ae_walk_interarrivals_pos_and_tendsto hlam, hshift_fin] with
      z ⟨hpos, htend⟩ hfin
    by_cases hu : ((z.1 0 : ℝ≥0) : ℝ) / lam ≤ T
    · have hs₀_eq : (planarInterarrivals lam z.1 0 : ℝ) = ((z.1 0 : ℝ≥0) : ℝ) / lam := by
        simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
      have hstay : ∀ t : ℝ≥0, t ≤ planarInterarrivals lam z.1 0 →
          planarOrthoPos 0 y c lam 3 t z ∈ horizontalStrip L := by
        intro t ht; rw [mem_horizontalStrip, planarOrthoPos_apply, planarPosOfSeq_of_le_head ht,
          planarOrthoDir_three]
        have ht_le : (t : ℝ) ≤ T := (NNReal.coe_le_coe.mpr ht).trans (hs₀_eq ▸ hu)
        dsimp only; simp only [mul_neg, mul_one]
        exact ⟨by linarith [(le_div_iff₀' hc).mp ht_le],
          by have := hy.2; linarith [mul_nonneg hc.le (NNReal.coe_nonneg t)]⟩
      have hx_eq : 0 + c * (planarOrthoDir 3).1 * (planarInterarrivals lam z.1 0 : ℝ) = 0 := by
        simp [planarOrthoDir_three]
      have hy_eq : y + c * (planarOrthoDir 3).2 * (planarInterarrivals lam z.1 0 : ℝ) =
          fy (z.1 0) := by
        rw [hs₀_eq]; simp [fy, planarOrthoDir_three]; ring
      have hfin' : canonicalPlanarStripExitTime L c lam
          (0 + c * (planarOrthoDir 3).1 * (planarInterarrivals lam z.1 0 : ℝ))
          (y + c * (planarOrthoDir 3).2 * (planarInterarrivals lam z.1 0 : ℝ))
          (3 + if z.2 0 then 1 else 3) (planarWalkShift z) < ⊤ := by
        rw [hx_eq, hy_eq]; exact hfin hu
      have hpos' := (stripExit_untop_and_pos_of_stay htend hstay hfin').2
      simp only [G, hu, ↓reduceIte, hpos', hx_eq, hy_eq]
    · push Not at hu
      rcases hy.1.eq_or_lt with rfl | hy0_pos
      · have hpos' := (stripExitPos_eq_of_direct_down_zero (L := L) (x := 0) hc (hpos 0)).2
        simp [G, not_le.mpr hu, hpos']
      · have hhead : Real.toNNReal T < planarInterarrivals lam z.1 0 := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hT, planarInterarrivals_apply,
            NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
          exact hu
        have hpos' := (stripExitPos_eq_of_direct_down (x := 0) hc hy0_pos hy.2 hhead).2
        simp [G, not_le.mpr hu, hpos']
  rw [planarStripLowerCharFun_def, planarStripLowerCharFunAt_def, integral_congr_ae hae,
    integral_planarWalkProb_split_complex hGint]
  have hsplit_fn (u : ℝ≥0) :
      ((∫ z', G u true z' ∂planarWalkProb + ∫ z', G u false z' ∂planarWalkProb) / 2) =
        (if T < (u : ℝ) / lam then (1 : ℂ) else 0) +
          (Set.Iic T).indicator (fun s ↦
            (planarStripLowerCharFun L c lam α (y - c * s) 0 +
              planarStripLowerCharFun L c lam α (y - c * s) 2) / 2) ((u : ℝ) / lam) := by
    have : IsProbabilityMeasure planarWalkProb := inferInstance
    by_cases hu : (u : ℝ) / lam ≤ T
    · have hev (b : Bool) : ∫ z', G u b z' ∂planarWalkProb =
          planarStripLowerCharFun L c lam α (y - c * ((u : ℝ) / lam)) (3 + if b then 1 else 3) := by
        simp only [G, hu, ↓reduceIte, fy]; rfl
      rw [hev true, hev false, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hu)), zero_add,
        Set.indicator_of_mem hu]
      have h30 : (3 : Fin 4) + (if true then 1 else 3) = 0 := by decide
      have h32 : (3 : Fin 4) + (if false then 1 else 3) = 2 := by decide
      rw [h30, h32]
    · push Not at hu
      simp [G, not_le.mpr hu, hu]
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hint_tail : Integrable (fun u : ℝ≥0 ↦ if T < (u : ℝ) / lam then (1 : ℂ) else 0)
      (TauCeti.Probability.nnrealExpMeasure 1) := by
    refine Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
      measurable_const measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ ?_)
    split_ifs <;> simp
  have hint_main : Integrable (fun u : ℝ≥0 ↦ (Set.Iic T).indicator (fun s ↦
      (planarStripLowerCharFun L c lam α (y - c * s) 0 +
        planarStripLowerCharFun L c lam α (y - c * s) 2) / 2) ((u : ℝ) / lam))
      (TauCeti.Probability.nnrealExpMeasure 1) := by
    have hm_s : Measurable fun s : ℝ ↦
        (planarStripLowerCharFun L c lam α (y - c * s) 0 +
          planarStripLowerCharFun L c lam α (y - c * s) 2) / 2 :=
      (((measurable_planarStripLowerCharFun_y L c lam α 0).comp (by fun_prop)).add
        ((measurable_planarStripLowerCharFun_y L c lam α 2).comp (by fun_prop))).div_const 2
    refine Integrable.of_bound ((hm_s.indicator measurableSet_Iic).comp
      (by fun_prop)).aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ ?_)
    by_cases hm : (u : ℝ) / lam ∈ Set.Iic T
    · rw [Set.indicator_of_mem hm]
      calc ‖(planarStripLowerCharFun L c lam α (y - c * ((u : ℝ) / lam)) 0 +
              planarStripLowerCharFun L c lam α (y - c * ((u : ℝ) / lam)) 2) / 2‖
          ≤ (‖planarStripLowerCharFun L c lam α (y - c * ((u : ℝ) / lam)) 0‖ +
              ‖planarStripLowerCharFun L c lam α (y - c * ((u : ℝ) / lam)) 2‖) / 2 := by
            rw [norm_div, Complex.norm_ofNat]
            exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _ ≤ (1 + 1) / 2 := by
            gcongr <;> exact norm_planarStripLowerCharFun_le _ _ _ _ _ _
        _ = 1 := by norm_num
    · simp [Set.indicator_of_notMem hm]
  rw [integral_congr_ae (Eventually.of_forall hsplit_fn), integral_add hint_tail hint_main]
  have htail_eq : ∫ u : ℝ≥0, (if T < (u : ℝ) / lam then (1 : ℂ) else 0)
      ∂TauCeti.Probability.nnrealExpMeasure 1 = ((Real.exp (-(lam / c) * y) : ℝ) : ℂ) := by
    have hms : MeasurableSet {u : ℝ≥0 | T < (u : ℝ) / lam} :=
      measurableSet_Ioi.preimage (by fun_prop : Measurable fun u : ℝ≥0 ↦ (u : ℝ) / lam)
    have hind_t : (fun u : ℝ≥0 ↦ if T < (u : ℝ) / lam then (1 : ℂ) else 0) =
        {u : ℝ≥0 | T < (u : ℝ) / lam}.indicator (fun _ ↦ (1 : ℂ)) := by
      ext u; simp [Set.indicator]
    rw [hind_t, integral_indicator_const (1 : ℂ) hms, Complex.real_smul, mul_one]
    change (((TauCeti.Probability.nnrealExpMeasure 1).real
      {u : ℝ≥0 | T < (u : ℝ) / lam} : ℝ) : ℂ) = _
    rw [probReal_nnrealExp_div_gt hlam hT]
    dsimp only [T]; congr 2; ring
  rw [htail_eq, integral_nnrealExp_div_Iic_eq_complex hlam hT]
  dsimp only [T]; congr 1
  exact integral_exp_shift_down_complex hc (fun w ↦
    (planarStripLowerCharFun L c lam α w 0 + planarStripLowerCharFun L c lam α w 2) / 2)

private lemma integrableOn_charFun_horiz_avg {L c lam α : ℝ} :
    IntegrableOn (fun w : ℝ ↦
      (planarStripLowerCharFun L c lam α w 0 + planarStripLowerCharFun L c lam α w 2) / 2)
      (Set.Icc 0 L) := by
  have hm : Measurable fun w : ℝ ↦
      (planarStripLowerCharFun L c lam α w 0 + planarStripLowerCharFun L c lam α w 2) / 2 :=
    ((measurable_planarStripLowerCharFun_y L c lam α 0).add
      (measurable_planarStripLowerCharFun_y L c lam α 2)).div_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable.restrict 1
    (Eventually.of_forall fun w ↦ ?_)
  calc ‖(planarStripLowerCharFun L c lam α w 0 +
          planarStripLowerCharFun L c lam α w 2) / 2‖
      ≤ (‖planarStripLowerCharFun L c lam α w 0‖ +
          ‖planarStripLowerCharFun L c lam α w 2‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]
        exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (1 + 1) / 2 := by gcongr <;> exact norm_planarStripLowerCharFun_le _ _ _ _ _ _
    _ = 1 := by norm_num

theorem continuousOn_planarStripLowerCharFun_y {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α : ℝ) :
    ContinuousOn (fun y ↦ planarStripLowerCharFun L c lam α y 1) (Set.Icc 0 L) ∧
      ContinuousOn (fun y ↦ planarStripLowerCharFun L c lam α y 3) (Set.Icc 0 L) ∧
      ContinuousOn (fun y ↦ planarStripLowerCharFun L c lam α y 0) (Set.Icc 0 L) ∧
      ContinuousOn (fun y ↦ planarStripLowerCharFun L c lam α y 2) (Set.Icc 0 L) := by
  let g : ℝ → ℂ := fun w ↦
    (planarStripLowerCharFun L c lam α w 0 + planarStripLowerCharFun L c lam α w 2) / 2
  have hg_int : IntegrableOn g (Set.Icc 0 L) := integrableOn_charFun_horiz_avg
  have hc₁ : ContinuousOn (fun y ↦ planarStripLowerCharFun L c lam α y 1) (Set.Icc 0 L) :=
    (continuousOn_expKernelRight (E := ℂ) (k := lam / c) hg_int).congr fun v hv ↦ by
      simpa [g, Complex.real_smul] using planarStripLowerCharFun_one_eq_integral hL hc hlam hv
  have hc₃ : ContinuousOn (fun y ↦ planarStripLowerCharFun L c lam α y 3) (Set.Icc 0 L) :=
    ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun v : ℝ ↦
      Real.exp (-(lam / c) * v))).continuousOn.add
      (continuousOn_expKernelLeft (E := ℂ) (k := lam / c) hg_int)).congr fun v hv ↦ by
      simpa [g, Complex.real_smul] using planarStripLowerCharFun_three_eq_integral hL hc hlam hv
  have hc₀ : ContinuousOn (fun y ↦ planarStripLowerCharFun L c lam α y 0) (Set.Icc 0 L) :=
    (continuousOn_const.mul (hc₁.add hc₃)).congr fun v hv ↦
      planarStripLowerCharFun_zero_eq hL hc hlam α hv
  have hc₂ : ContinuousOn (fun y ↦ planarStripLowerCharFun L c lam α y 2) (Set.Icc 0 L) :=
    (continuousOn_const.mul (hc₁.add hc₃)).congr fun v hv ↦
      planarStripLowerCharFun_two_eq hL hc hlam α hv
  exact ⟨hc₁, hc₃, hc₀, hc₂⟩

/-- First equation of the unreduced Fourier ODE system (`\label{bivFouriersys}`, L503) for the
canonical exit characteristic function: `∂_y φ₁ = -(λ / (2 c)) * (φ₀ + φ₂ - 2 φ₁)`. -/
theorem hasDerivAt_planarStripLowerCharFun_one_unreduced {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripLowerCharFun L c lam α y' 1)
      (-((lam / (2 * c) : ℝ) : ℂ) *
        (planarStripLowerCharFun L c lam α y 0 + planarStripLowerCharFun L c lam α y 2 -
          2 * planarStripLowerCharFun L c lam α y 1)) y := by
  let g : ℝ → ℂ := fun w ↦
    (planarStripLowerCharFun L c lam α w 0 + planarStripLowerCharFun L c lam α w 2) / 2
  obtain ⟨_, _, hc₀, hc₂⟩ := continuousOn_planarStripLowerCharFun_y hL hc hlam α
  have hg_cont : ContinuousOn g (Set.Icc 0 L) := (hc₀.add hc₂).div_const 2
  have hd := hasDerivAt_expKernelRight (E := ℂ) (k := lam / c) hg_cont hy
  have hev : (fun t ↦ ∫ w in t..L, ((lam / c) * Real.exp (-(lam / c) * (w - t))) • g w) =ᶠ[𝓝 y]
      fun t ↦ planarStripLowerCharFun L c lam α t 1 := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    simpa [g, Complex.real_smul] using
      (planarStripLowerCharFun_one_eq_integral (α := α) hL hc hlam
        (Set.Ioo_subset_Icc_self hv)).symm
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hy1 :=
    planarStripLowerCharFun_one_eq_integral (α := α) hL hc hlam (Set.Ioo_subset_Icc_self hy)
  simp only [g] at hy1 ⊢
  have hy1' : (∫ w in y..L, ((lam / c) * Real.exp (-(lam / c) * (w - y))) •
      ((planarStripLowerCharFun L c lam α w 0 + planarStripLowerCharFun L c lam α w 2) / 2)) =
      planarStripLowerCharFun L c lam α y 1 := by
    simpa [Complex.real_smul] using hy1.symm
  rw [hy1', Complex.real_smul]; push_cast; ring

/-- Second equation of the unreduced Fourier ODE system (`\label{bivFouriersys}`, L504) for the
canonical exit characteristic function: `∂_y φ₃ = (λ / (2 c)) * (φ₀ + φ₂ - 2 φ₃)`. -/
theorem hasDerivAt_planarStripLowerCharFun_three_unreduced {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripLowerCharFun L c lam α y' 3)
      (((lam / (2 * c) : ℝ) : ℂ) *
        (planarStripLowerCharFun L c lam α y 0 + planarStripLowerCharFun L c lam α y 2 -
          2 * planarStripLowerCharFun L c lam α y 3)) y := by
  let g : ℝ → ℂ := fun w ↦
    (planarStripLowerCharFun L c lam α w 0 + planarStripLowerCharFun L c lam α w 2) / 2
  obtain ⟨_, _, hc₀, hc₂⟩ := continuousOn_planarStripLowerCharFun_y hL hc hlam α
  have hg_cont : ContinuousOn g (Set.Icc 0 L) := (hc₀.add hc₂).div_const 2
  have hbase : HasDerivAt (fun t : ℝ ↦ ((Real.exp (-(lam / c) * t) : ℝ) : ℂ))
      (((-(lam / c) * Real.exp (-(lam / c) * y) : ℝ) : ℂ)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(lam / c) * t) (-(lam / c)) y := by
      simpa using ((hasDerivAt_id y).const_mul (-(lam / c)))
    exact (hlin.exp.ofReal_comp).congr_deriv (by push_cast; ring)
  have hk_der := hasDerivAt_expKernelLeft (E := ℂ) (k := lam / c) hg_cont hy
  have hev : (fun t ↦ ((Real.exp (-(lam / c) * t) : ℝ) : ℂ) +
      ∫ w in (0 : ℝ)..t, ((lam / c) * Real.exp (-(lam / c) * (t - w))) • g w) =ᶠ[𝓝 y]
      fun t ↦ planarStripLowerCharFun L c lam α t 3 := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    simpa [g, Complex.real_smul] using
      (planarStripLowerCharFun_three_eq_integral (α := α) hL hc hlam
        (Set.Ioo_subset_Icc_self hv)).symm
  refine ((hbase.add hk_der).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hy3 := planarStripLowerCharFun_three_eq_integral (α := α) hL hc hlam
    (Set.Ioo_subset_Icc_self hy)
  have hint_eq : ∫ w in (0 : ℝ)..y, ((lam / c) * Real.exp (-(lam / c) * (y - w))) • g w =
      planarStripLowerCharFun L c lam α y 3 - ((Real.exp (-(lam / c) * y) : ℝ) : ℂ) := by
    simp only [Complex.real_smul, g]
    exact eq_sub_of_add_eq' (by simpa [Complex.real_smul] using hy3.symm)
  rw [hint_eq, neg_smul, Complex.real_smul]; dsimp only [g]; push_cast; ring

/-- First equation of the reduced Fourier ODE system (`\label{bivFouriersys2}`) for `φ₁(α, y)`. -/
theorem hasDerivAt_planarStripLowerCharFun_one {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripLowerCharFun L c lam α y' 1)
      (((lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) *
          planarStripLowerCharFun L c lam α y 1 -
        ((lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
          planarStripLowerCharFun L c lam α y 3) y := by
  have hd := hasDerivAt_planarStripLowerCharFun_one_unreduced hL hc hlam α hy
  have hsum := planarStripLowerCharFun_zero_add_two hL hc hlam α (Set.Ioo_subset_Icc_self hy)
  have hden : ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : lam ^ 2 + c ^ 2 * α ^ 2 ≠ 0)
  have hden2 : (2 : ℂ) * (c : ℂ) * ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : 2 * c * (lam ^ 2 + c ^ 2 * α ^ 2) ≠ 0)
  refine hd.congr_deriv ?_
  rw [hsum]; push_cast; field_simp [hden, hden2]; ring

/-- Second equation of the reduced Fourier ODE system (`\label{bivFouriersys2}`) for `φ₃(α, y)`. -/
theorem hasDerivAt_planarStripLowerCharFun_three {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α : ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 L) :
    HasDerivAt (fun y' : ℝ ↦ planarStripLowerCharFun L c lam α y' 3)
      (((lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
          planarStripLowerCharFun L c lam α y 1 -
        (((lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2)) : ℝ) : ℂ) *
          planarStripLowerCharFun L c lam α y 3) y := by
  have hd := hasDerivAt_planarStripLowerCharFun_three_unreduced hL hc hlam α hy
  have hsum := planarStripLowerCharFun_zero_add_two hL hc hlam α (Set.Ioo_subset_Icc_self hy)
  have hden : ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : lam ^ 2 + c ^ 2 * α ^ 2 ≠ 0)
  have hden2 : (2 : ℂ) * (c : ℂ) * ((lam : ℂ) ^ 2 + (c : ℂ) ^ 2 * (α : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by positivity : 2 * c * (lam ^ 2 + c ^ 2 * α ^ 2) ≠ 0)
  refine hd.congr_deriv ?_
  rw [hsum]; push_cast; field_simp [hden, hden2]; ring

private lemma planarStripLowerCharFun_one_and_three_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α z : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 1 =
        stripFourierU1 L c lam α y z ∧
      Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 3 =
        stripFourierU3 L c lam α y z := by
  let A : ℝ := (lam ^ 3 + 2 * lam * c ^ 2 * α ^ 2) / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2))
  let B : ℝ := lam ^ 3 / (2 * c * (lam ^ 2 + c ^ 2 * α ^ 2))
  have hB : 0 < B := by dsimp only [B]; positivity
  have hAB : B ≤ A := by
    have hnn : 0 ≤ 2 * lam * c ^ 2 * α ^ 2 := by positivity
    dsimp only [A, B]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  let e : ℂ := Complex.exp (Complex.I * α * z)
  let f₁ : ℝ → ℂ := fun y' ↦ e * planarStripLowerCharFun L c lam α y' 1
  let f₃ : ℝ → ℂ := fun y' ↦ e * planarStripLowerCharFun L c lam α y' 3
  let g₁ : ℝ → ℂ := fun y' ↦ stripFourierU1 L c lam α y' z
  let g₃ : ℝ → ℂ := fun y' ↦ stripFourierU3 L c lam α y' z
  obtain ⟨hc₁, hc₃, _, _⟩ := continuousOn_planarStripLowerCharFun_y hL hc hlam α
  have hg₁c : ContinuousOn g₁ (Set.Icc 0 L) := by
    by_cases hα : α = 0
    · subst hα
      exact (by fun_prop : ContinuousOn (fun y' : ℝ ↦
        ((lam * (L - y') / (lam * L + 2 * c) : ℝ) : ℂ)) (Set.Icc 0 L)).congr fun y' _ ↦
        stripFourierU1_zero L c lam y' z
    · exact ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun y' : ℝ ↦
        2 * lam ^ 2 * Real.sinh (stripFourierRate c lam α * (L - y')) /
          stripFourierDenom L c lam α)).mul continuous_const).continuousOn.congr fun y' _ ↦
        stripFourierU1_of_ne_zero hα
  have hg₃c : ContinuousOn g₃ (Set.Icc 0 L) := by
    by_cases hα : α = 0
    · subst hα
      exact (by fun_prop : ContinuousOn (fun y' : ℝ ↦
        (((2 * c + lam * (L - y')) / (lam * L + 2 * c) : ℝ) : ℂ)) (Set.Icc 0 L)).congr fun y' _ ↦
        stripFourierU3_zero L c lam y' z
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop : Continuous
        fun y' : ℝ ↦ (stripFourierCoeffPlus c lam α *
          Real.exp (stripFourierRate c lam α * (L - y')) -
          stripFourierCoeffMinus c lam α *
            Real.exp (-stripFourierRate c lam α * (L - y'))) /
          stripFourierDenom L c lam α))).continuousOn.congr fun y' _ ↦
        stripFourierU3_of_ne_zero hα
  have hf₁c : ContinuousOn f₁ (Set.Icc 0 L) :=
    (continuousOn_const.mul hc₁).congr fun _ _ ↦ rfl
  have hf₃c : ContinuousOn f₃ (Set.Icc 0 L) :=
    (continuousOn_const.mul hc₃).congr fun _ _ ↦ rfl
  exact eqOn_Icc_of_complex_symm_coupled_bvp hL hB hAB
    hf₁c hf₃c hg₁c hg₃c
    (by dsimp only [f₁, g₁]; rw [planarStripLowerCharFun_one_upper hL hc hlam α,
          stripFourierU1_upper_bc]; simp)
    (by dsimp only [f₃, g₃]; rw [planarStripLowerCharFun_three_lower hc hlam α,
          stripFourierU3_lower_bc hL hc hlam α z, mul_one])
    (fun u hu ↦ by
      have hd := (hasDerivAt_planarStripLowerCharFun_one hL hc hlam α hu).const_mul e
      refine hd.congr_deriv ?_; dsimp only [f₁, f₃, A, B]; ring)
    (fun u _ ↦ hasDerivAt_stripFourierU1 hL hc hlam α z u)
    (fun u hu ↦ by
      have hd := (hasDerivAt_planarStripLowerCharFun_three hL hc hlam α hu).const_mul e
      refine hd.congr_deriv ?_; dsimp only [f₁, f₃, A, B]; ring)
    (fun u _ ↦ hasDerivAt_stripFourierU3 hL hc hlam α z u) y hy

/-- Theorem 5 (`\label{tildeuthm}`, `\label{uhat1solu}`) for `j = 1`: for all `α, z : ℝ` and
`y ∈ [0, L]`, `exp(i α z) φ₁(α, y) = ũ₁(α, y; z)`. -/
theorem planarStripLowerCharFun_one_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (α z : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 1 =
      stripFourierU1 L c lam α y z :=
  (planarStripLowerCharFun_one_and_three_eq hL hc hlam α z hy).1

/-- Theorem 5 (`\label{tildeuthm}`, `\label{uhat3solu}`) for `j = 3`: for all `α, z : ℝ` and
`y ∈ [0, L]`, `exp(i α z) φ₃(α, y) = ũ₃(α, y; z)`. -/
theorem planarStripLowerCharFun_three_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (α z : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 3 =
      stripFourierU3 L c lam α y z :=
  (planarStripLowerCharFun_one_and_three_eq hL hc hlam α z hy).2

/-- Theorem 5 (`\label{tildeuthm}`, `\label{algebrain}`) for `j = 0`: for all `α, z : ℝ` and
`y ∈ [0, L]`, `exp(i α z) φ₀(α, y) = ũ₀(α, y; z)`. -/
theorem planarStripLowerCharFun_zero_eq_formula {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α z : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 0 =
      stripFourierU0 L c lam α y z := by
  rw [planarStripLowerCharFun_zero_eq hL hc hlam α hy, stripFourierU0_def]
  linear_combination ((lam : ℂ) / (2 * ((lam : ℂ) + Complex.I * c * α))) *
    (planarStripLowerCharFun_one_eq hL hc hlam α z hy +
      planarStripLowerCharFun_three_eq hL hc hlam α z hy)

/-- Theorem 5 (`\label{tildeuthm}`, `\label{algebrain}`) for `j = 2`: for all `α, z : ℝ` and
`y ∈ [0, L]`, `exp(i α z) φ₂(α, y) = ũ₂(α, y; z)`. -/
theorem planarStripLowerCharFun_two_eq_formula {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (α z : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 2 =
      stripFourierU2 L c lam α y z := by
  rw [planarStripLowerCharFun_two_eq hL hc hlam α hy, stripFourierU2_def]
  linear_combination ((lam : ℂ) / (2 * ((lam : ℂ) - Complex.I * c * α))) *
    (planarStripLowerCharFun_one_eq hL hc hlam α z hy +
      planarStripLowerCharFun_three_eq hL hc hlam α z hy)

/-- Shifted characteristic function identity for initial state `(x, y)` and `j₀ = 1`. -/
theorem planarStripLowerCharFunAt_one_eq {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (α x z : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    planarStripLowerCharFunAt L c lam α x y 1 =
      Complex.exp (-Complex.I * α * (x + z)) * stripFourierU1 L c lam α y z := by
  rw [planarStripLowerCharFunAt_eq, ← planarStripLowerCharFun_one_eq hL hc hlam α z hy,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma integral_strip_lower_charFun_eq_shift {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y c lam : ℝ} {j₀ : Fin 4}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (L α z : ℝ) :
    Complex.exp (Complex.I * α * (x + z)) *
      ∫ ω, (if Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω = 0
        then Complex.exp (-Complex.I * α * X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω)
        else 0) ∂P =
      Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y j₀ := by
  rw [h.integral_strip_lower_charFun_eq L α, planarStripLowerCharFunAt_eq, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; ring

/-- Theorem 5 (`\label{tildeuthm}`) transferred to any `IsPlanarOrthogonalProcess` starting at
`(x, y)` in direction `d₁`: `exp(i α (x + z)) 𝔼[e^{-i α X(τ)} 1_{Y(τ)=0}] = ũ₁(α, y; z)`. -/
theorem IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4}
    {N : ℝ≥0 → Ω → ℕ} {x y c lam L : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y 1 c lam) (hL : 0 < L)
    (hy : y ∈ Set.Icc 0 L) (α z : ℝ) :
    Complex.exp (Complex.I * α * (x + z)) *
      ∫ ω, (if Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω = 0
        then Complex.exp (-Complex.I * α * X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω)
        else 0) ∂P =
      stripFourierU1 L c lam α y z :=
  (integral_strip_lower_charFun_eq_shift h L α z).trans
    (planarStripLowerCharFun_one_eq hL h.2.1 h.2.2.1 α z hy)

/-- Theorem 5 (`\label{tildeuthm}`) transferred to any `IsPlanarOrthogonalProcess` starting in
direction `d₃`. -/
theorem IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_three {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4}
    {N : ℝ≥0 → Ω → ℕ} {x y c lam L : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y 3 c lam) (hL : 0 < L)
    (hy : y ∈ Set.Icc 0 L) (α z : ℝ) :
    Complex.exp (Complex.I * α * (x + z)) *
      ∫ ω, (if Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω = 0
        then Complex.exp (-Complex.I * α * X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω)
        else 0) ∂P =
      stripFourierU3 L c lam α y z :=
  (integral_strip_lower_charFun_eq_shift h L α z).trans
    (planarStripLowerCharFun_three_eq hL h.2.1 h.2.2.1 α z hy)

/-- Theorem 5 (`\label{tildeuthm}`) transferred to any `IsPlanarOrthogonalProcess` starting in
direction `d₀`. -/
theorem IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4}
    {N : ℝ≥0 → Ω → ℕ} {x y c lam L : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y 0 c lam) (hL : 0 < L)
    (hy : y ∈ Set.Icc 0 L) (α z : ℝ) :
    Complex.exp (Complex.I * α * (x + z)) *
      ∫ ω, (if Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω = 0
        then Complex.exp (-Complex.I * α * X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω)
        else 0) ∂P =
      stripFourierU0 L c lam α y z :=
  (integral_strip_lower_charFun_eq_shift h L α z).trans
    (planarStripLowerCharFun_zero_eq_formula hL h.2.1 h.2.2.1 α z hy)

/-- Theorem 5 (`\label{tildeuthm}`) transferred to any `IsPlanarOrthogonalProcess` starting in
direction `d₂`. -/
theorem IsPlanarOrthogonalProcess.integral_strip_lower_charFun_eq_two {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4}
    {N : ℝ≥0 → Ω → ℕ} {x y c lam L : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y 2 c lam) (hL : 0 < L)
    (hy : y ∈ Set.Icc 0 L) (α z : ℝ) :
    Complex.exp (Complex.I * α * (x + z)) *
      ∫ ω, (if Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω = 0
        then Complex.exp (-Complex.I * α * X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
          (horizontalStrip L) ω).untopD 0) ω)
        else 0) ∂P =
      stripFourierU2 L c lam α y z :=
  (integral_strip_lower_charFun_eq_shift h L α z).trans
    (planarStripLowerCharFun_two_eq_formula hL h.2.1 h.2.2.1 α z hy)

theorem continuous_stripFourierU1_alpha {L c lam y : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Continuous fun α : ℝ ↦ stripFourierU1 L c lam α y z := by
  have heq : (fun α : ℝ ↦ stripFourierU1 L c lam α y z) =
      fun α : ℝ ↦ Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 1 :=
    funext fun α ↦ (planarStripLowerCharFun_one_eq hL hc hlam α z hy).symm
  rw [heq]
  exact (by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (Complex.I * α * z)).mul
    (continuous_planarStripLowerCharFun L c lam y 1)

theorem continuous_stripFourierU3_alpha {L c lam y : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Continuous fun α : ℝ ↦ stripFourierU3 L c lam α y z := by
  have heq : (fun α : ℝ ↦ stripFourierU3 L c lam α y z) =
      fun α : ℝ ↦ Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 3 :=
    funext fun α ↦ (planarStripLowerCharFun_three_eq hL hc hlam α z hy).symm
  rw [heq]
  exact (by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (Complex.I * α * z)).mul
    (continuous_planarStripLowerCharFun L c lam y 3)

theorem continuous_stripFourierU0_alpha {L c lam y : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Continuous fun α : ℝ ↦ stripFourierU0 L c lam α y z := by
  have heq : (fun α : ℝ ↦ stripFourierU0 L c lam α y z) =
      fun α : ℝ ↦ Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 0 :=
    funext fun α ↦ (planarStripLowerCharFun_zero_eq_formula hL hc hlam α z hy).symm
  rw [heq]
  exact (by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (Complex.I * α * z)).mul
    (continuous_planarStripLowerCharFun L c lam y 0)

theorem continuous_stripFourierU2_alpha {L c lam y : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam)
    (hy : y ∈ Set.Icc 0 L) (z : ℝ) :
    Continuous fun α : ℝ ↦ stripFourierU2 L c lam α y z := by
  have heq : (fun α : ℝ ↦ stripFourierU2 L c lam α y z) =
      fun α : ℝ ↦ Complex.exp (Complex.I * α * z) * planarStripLowerCharFun L c lam α y 2 :=
    funext fun α ↦ (planarStripLowerCharFun_two_eq_formula hL hc hlam α z hy).symm
  rw [heq]
  exact (by fun_prop : Continuous fun α : ℝ ↦ Complex.exp (Complex.I * α * z)).mul
    (continuous_planarStripLowerCharFun L c lam y 2)

end StripExitCharFunAndTheorem5

end Papers.arxiv_2605_05430

end
