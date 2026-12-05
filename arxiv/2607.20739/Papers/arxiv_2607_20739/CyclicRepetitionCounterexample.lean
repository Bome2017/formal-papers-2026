module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Su, Jun Li, "Pipelined Gradient
   Coding", arXiv:2607.20739 (v1), https://arxiv.org/abs/2607.20739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2607_20739.CyclicRepetitionConvergence
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding: Genuine `(Z, J)` Counterexample for Lemma 3 and Appendices D & F

Constructs a genuine `Measure.infinitePi` joint `(Z, J)` witness (`n = 2, s = 1, c = 2, ξ = 1 / 2`)
on `EuclideanSpace ℝ (Fin 1)` with symmetric Rademacher gradient noise and uniform `powersetCard`
straggler selection, refuting both the literal Lemma 3 / Appendix D identity (`1 / 8 ≠ 1 / 16`)
and the Appendix F equality `𝔼[‖ˆg‖^2] = 𝔼[‖¯g‖^2]` (`9 / 8 ≠ 17 / 16`) via the strict
straggler-sampling variance `𝔼[‖ˆg - ¯g‖^2] = 1 / 16 > 0`.

## Main declarations

* `Papers.arxiv_2607_20739.lemma_cr1_counterexample`: genuine `Measure.infinitePi` joint `(Z, J)`
  PGC-CR witness at `t = 0` satisfying all standing hypotheses and all three orthogonality
  hypotheses of `lemma_cr1_with_straggler_variance`, yet violating literal Lemma 3
  (`1 / 8 ≠ 1 / 16`) and Appendix F (`9 / 8 ≠ 17 / 16`).

## Source correspondence

From `preprint.tex` (`arXiv:2607.20739v1`):

* Section V-C, Appendix D, and Appendix F.
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

section StragglerCounterexampleHelpers

private lemma isProbabilityMeasure_infinitePi_cr {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (Measure.infinitePi μ) :=
  inferInstance

private lemma half_mul_norm_sq_strongConvexOn_cr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrongConvexOn univ (1 : ℝ) (fun β : E ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2) := by
  simpa using strongConvexOn_half_mul_norm_sq (E := E) (1 : ℝ)

private lemma half_mul_norm_sq_isMinOn_cr {E : Type*} [NormedAddCommGroup E] :
    IsMinOn (fun β : E ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2) univ (0 : E) := by
  intro β _
  simp only [Set.mem_ofPred_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero]
  positivity

private noncomputable def clampSubset_cr (n k : ℕ) (K : Finset ℕ) : Finset ℕ :=
  if K ∈ (range n).powersetCard k then K else range k

private lemma clampSubset_mem_cr {n k : ℕ} (hk : k ≤ n) (K : Finset ℕ) :
    clampSubset_cr n k K ∈ (range n).powersetCard k := by
  dsimp only [clampSubset_cr]
  split_ifs with h
  · exact h
  · rw [mem_powersetCard]
    exact ⟨range_mono hk, card_range k⟩

private lemma map_clampSubset_uniformPowerset_cr (n k : ℕ) :
    (uniformPowersetMeasure n k).map (clampSubset_cr n k) = uniformPowersetMeasure n k := by
  have h_ae_mem : ∀ᵐ K ∂(uniformPowersetMeasure n k), K ∈ (range n).powersetCard k :=
    ae_mem_powersetCard_of_map measurable_id (Measure.map_id :
      (uniformPowersetMeasure n k).map id = uniformPowersetMeasure n k)
  have h_ae : clampSubset_cr n k =ᵐ[uniformPowersetMeasure n k] id := by
    filter_upwards [h_ae_mem] with K hK
    simp [clampSubset_cr, hK]
  rw [Measure.map_congr h_ae, Measure.map_id]

private lemma prod_joint_marginal_fst_cr (n k : ℕ) (hk : k ≤ n) :
    (TauCeti.Probability.rademacherMeasure.prod (uniformPowersetMeasure n k)).map Prod.fst =
      TauCeti.Probability.rademacherMeasure := by
  have : IsProbabilityMeasure (uniformPowersetMeasure n k) :=
    isProbabilityMeasure_uniformPowersetMeasure hk
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma prod_joint_marginal_snd_cr (n k : ℕ) :
    (TauCeti.Probability.rademacherMeasure.prod (uniformPowersetMeasure n k)).map Prod.snd =
      uniformPowersetMeasure n k := by
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma stronglyMeasurable_rademacherScaled_cr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (c_noise : ℝ) :
    StronglyMeasurable (fun p : E × ℝ ↦ (1 + c_noise * p.2) • p.1) :=
  ((continuous_const.add (continuous_const.mul continuous_snd)).smul
    continuous_fst).stronglyMeasurable

private lemma memLp_rademacherOracle_cr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c_noise : ℝ) (y : E) :
    MemLp (fun z : ℝ ↦ (1 + c_noise * z) • y) 2 TauCeti.Probability.rademacherMeasure := by
  have hc : Continuous (fun z : ℝ ↦ (1 + c_noise * z) • y) :=
    (continuous_const.add (continuous_const.mul continuous_id)).smul continuous_const
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    (TauCeti.Probability.integrable_rademacherMeasure _)

private lemma integral_rademacherOracle_mean_cr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c_noise : ℝ) (y : E) :
    ∫ z : ℝ, (1 + c_noise * z) • y ∂TauCeti.Probability.rademacherMeasure = y := by
  rw [TauCeti.Probability.integral_rademacherMeasure, smul_smul, smul_smul, ← add_smul]
  rw [show (1 / 2 : ℝ) * (1 + c_noise * -1) + (1 / 2 : ℝ) * (1 + c_noise * 1) = 1 by ring,
    one_smul]

private lemma integral_rademacherOracle_var_cr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c_noise : ℝ) (y : E) :
    ∫ z : ℝ, ‖(1 + c_noise * z) • y - y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure =
      c_noise ^ 2 * ‖y‖ ^ 2 := by
  rw [TauCeti.Probability.integral_rademacherMeasure]
  have h1 : (1 + c_noise * (-1 : ℝ)) • y - y = (-c_noise) • y := by module
  have h2 : (1 + c_noise * (1 : ℝ)) • y - y = c_noise • y := by module
  rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul,
    mul_pow, mul_pow, sq_abs, sq_abs, neg_sq]
  ring

private lemma integral_sq_sum_four_of_orth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 4 → Ω → ℝ}
    (hX_mem : ∀ k, MemLp (X k) 2 P)
    (hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hX_sq : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 1 / 4)
    (hX_orth : ∀ k l : Fin 4, k ≠ l → ∫ ω, X k ω * X l ω ∂P = 0)
    (c₀ : ℝ) (w : Fin 4 → ℝ) :
    Integrable (fun ω ↦ (c₀ + ∑ k : Fin 4, w k * X k ω) ^ 2) P ∧
      ∫ ω, (c₀ + ∑ k : Fin 4, w k * X k ω) ^ 2 ∂P = c₀ ^ 2 + (∑ k : Fin 4, w k ^ 2) / 4 := by
  let S : Ω → ℝ := fun ω ↦ ∑ k : Fin 4, w k * X k ω
  have hterm_mem : ∀ k : Fin 4, MemLp (fun ω ↦ w k * X k ω) 2 P := fun k ↦
    (hX_mem k).const_smul (w k)
  have hS_mem : MemLp S 2 P := by
    have hrew : S = fun ω ↦ ((w 0 * X 0 ω + w 1 * X 1 ω) + w 2 * X 2 ω) + w 3 * X 3 ω := by
      ext ω
      dsimp only [S]
      rw [Fin.sum_univ_four]
    rw [hrew]
    exact (((hterm_mem 0).add (hterm_mem 1)).add (hterm_mem 2)).add (hterm_mem 3)
  have hfull_mem : MemLp (fun ω ↦ c₀ + S ω) 2 P := (memLp_const c₀).add hS_mem
  have hfull_sq_int : Integrable (fun ω ↦ (c₀ + S ω) ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hfull_mem.integrable_norm_pow (by norm_num)
  have hS_int : Integrable S P := hS_mem.integrable one_le_two
  have hS_sq_int : Integrable (fun ω ↦ S ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hS_mem.integrable_norm_pow (by norm_num)
  have hS_mean : ∫ ω, S ω ∂P = 0 := by
    have hrew : S = fun ω ↦ ∑ k ∈ univ, w k * X k ω := rfl
    rw [hrew, integral_finsetSum univ fun k _ ↦ (hterm_mem k).integrable one_le_two]
    refine sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, hX_mean k, mul_zero]
  have hprod_int : ∀ k l : Fin 4, Integrable (fun ω ↦ w k * w l * (X k ω * X l ω)) P := by
    intro k l
    have hkl : Integrable (fun ω ↦ X k ω * X l ω) P := by
      simpa [RCLike.inner_apply, mul_comm] using integrable_inner_of_memLp (hX_mem k) (hX_mem l)
    exact hkl.const_mul (w k * w l)
  have hS_sq_exp :
      (fun ω ↦ S ω ^ 2) = fun ω ↦ ∑ k : Fin 4, ∑ l : Fin 4, w k * w l * (X k ω * X l ω) := by
    ext ω
    dsimp only [S]
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
  have hS_sq_eq : ∫ ω, S ω ^ 2 ∂P = (∑ k : Fin 4, w k ^ 2) / 4 := by
    rw [hS_sq_exp, integral_finsetSum univ fun k _ ↦
      integrable_finsetSum univ fun l _ ↦ hprod_int k l]
    have hrow : ∀ k : Fin 4,
        ∫ ω, (∑ l : Fin 4, w k * w l * (X k ω * X l ω)) ∂P = w k ^ 2 / 4 := by
      intro k
      rw [integral_finsetSum univ fun l _ ↦ hprod_int k l,
        sum_eq_single k (fun l _ hne ↦ by
          rw [integral_const_mul, hX_orth k l hne.symm, mul_zero])
          (fun hk ↦ (hk (mem_univ k)).elim),
        integral_const_mul]
      have hsq_eq : (fun ω ↦ X k ω * X k ω) = fun ω ↦ X k ω ^ 2 := funext fun ω ↦ (sq _).symm
      rw [hsq_eq, hX_sq k]
      ring
    rw [sum_congr rfl fun k _ ↦ hrow k, sum_div]
  have hexp : (fun ω ↦ (c₀ + S ω) ^ 2) = fun ω ↦ (c₀ ^ 2 + (2 * c₀) * S ω) + S ω ^ 2 := by
    ext ω
    ring
  have hlin_int : Integrable (fun ω ↦ c₀ ^ 2 + (2 * c₀) * S ω) P :=
    (integrable_const _).add (hS_int.const_mul _)
  refine ⟨hfull_sq_int, ?_⟩
  rw [hexp, integral_add hlin_int hS_sq_int,
    integral_add (integrable_const _) (hS_int.const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, hS_mean, mul_zero, add_zero, hS_sq_eq]

end StragglerCounterexampleHelpers

/-- **Lemma 3 / Appendix D & F
straggler-variance counterexample:** on `EuclideanSpace ℝ (Fin 1)` with `n = 2`, `s = 1`, `c = 2`,
`F(β) = (1 / 2) * ‖β‖ ^ 2` (`lam = L = 1`), `ξ = 1 / 2`, `β₀ = e₀`, and symmetric Rademacher
gradient noise `G _ y z = (1 + (1 / 2) * z) • y` on the genuine `Measure.infinitePi` joint
`(Z, J)` space: at `t = 0`, all orthogonality hypotheses of `lemma_cr1_with_straggler_variance`
hold, yet `𝔼[‖gHat - gBar‖^2] = 1 / 16 > 0`, refuting both the literal Lemma 3 / Appendix D
identity (`1 / 8 ≠ 1 / 16`) and the Appendix F equality `𝔼[‖gHat‖^2] = 𝔼[‖gBar‖^2]`
(`9 / 8 ≠ 17 / 16`). -/
theorem lemma_cr1_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let F : E1 → ℝ := fun β ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF : E1 → E1 := id
    let e₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let μIdx : (ℕ × ℕ × ℕ) ⊕ ℕ → Measure (ℝ × Finset ℕ) :=
      fun _ ↦ TauCeti.Probability.rademacherMeasure.prod (uniformPowersetMeasure 2 1)
    let Ω := ((ℕ × ℕ × ℕ) ⊕ ℕ) → ℝ × Finset ℕ
    let P : Measure Ω := Measure.infinitePi μIdx
    let G : ℕ → E1 → ℝ → E1 := fun _ y z ↦ (1 + (1 / 2 : ℝ) * z) • y
    let Z : ℕ → ℕ → ℕ → Ω → ℝ := fun step i r ω ↦ (ω (Sum.inl (step, i, r))).1
    let J : ℕ → Ω → Finset ℕ := fun t ω ↦
      if (ω (Sum.inr t)).2 ∈ (range 2).powersetCard 1 then (ω (Sum.inr t)).2 else range 1
    let η : ℝ := 1 / 5
    let ξ : ℝ := 1 / 2
    let β := pgcCrTraj 2 1 2 η e₀ G Z J
    let gEval : Ω → ℕ → ℕ → ℕ → E1 := fun ω step i r ↦ G i (β step ω) (Z step i r ω)
    let gHat : Ω → E1 := fun ω ↦ pgcCrDecodedGradByHolder 2 1 2 0 (J 0 ω) (gEval ω)
    let gBar : Ω → E1 := fun ω ↦ pgcCrAvgGradByHolder 2 2 (pgcCrEvalStep 2 0) (gEval ω)
    let gradBar : Ω → E1 := fun ω ↦
      pgcCrAvgTrueGrad 2 2 gradF (pgcCrEvalStep 2 0) (fun k ↦ β k ω)
    StrongConvexOn univ (1 : ℝ) F ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) F gradF ∧
      IsMinOn F univ (0 : E1) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (G i))) ∧
      (∀ i y, MemLp (G i y) 2 TauCeti.Probability.rademacherMeasure) ∧
      (∀ i y, ∫ z, G i y z ∂TauCeti.Probability.rademacherMeasure = gradF y) ∧
      (∀ i y, ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        ξ * ‖gradF y‖ ^ 2) ∧
      (∀ step i r, Measurable (Z step i r)) ∧
      (∀ step i r, P.map (Z step i r) = TauCeti.Probability.rademacherMeasure) ∧
      (∀ t, Measurable (J t)) ∧
      (∀ t, P.map (J t) = uniformPowersetMeasure 2 1) ∧
      iIndepFun (pgcCrJointSource Z J) P ∧
      (∫ ω, ⟪gradF (β 0 ω) - gradBar ω, gHat ω - gradBar ω⟫ ∂P = 0) ∧
      (∫ ω, ⟪gradBar ω, gHat ω - gradBar ω⟫ ∂P = 0) ∧
      (∫ ω, ⟪gBar ω, gHat ω - gBar ω⟫ ∂P = 0) ∧
      ∫ ω, ‖gradF (β 0 ω) - gradBar ω‖ ^ 2 ∂P = 0 ∧
      ∫ ω, ‖gradBar ω‖ ^ 2 ∂P = 1 ∧
      ∫ ω, ‖gBar ω‖ ^ 2 ∂P = 17 / 16 ∧
      ∫ ω, ‖gHat ω - gBar ω‖ ^ 2 ∂P = 1 / 16 ∧
      ∫ ω, ‖gHat ω‖ ^ 2 ∂P = 9 / 8 ∧
      ∫ ω, ‖gradF (β 0 ω) - gHat ω‖ ^ 2 ∂P = 1 / 8 ∧
      (∫ ω, ‖gradF (β 0 ω) - gradBar ω‖ ^ 2 ∂P) -
        (∫ ω, ‖gradBar ω‖ ^ 2 ∂P) + ∫ ω, ‖gBar ω‖ ^ 2 ∂P = 1 / 16 ∧
      ∫ ω, ‖gradF (β 0 ω) - gHat ω‖ ^ 2 ∂P ≠
        (∫ ω, ‖gradF (β 0 ω) - gradBar ω‖ ^ 2 ∂P) -
          (∫ ω, ‖gradBar ω‖ ^ 2 ∂P) + ∫ ω, ‖gBar ω‖ ^ 2 ∂P ∧
      ∫ ω, ‖gHat ω‖ ^ 2 ∂P ≠ ∫ ω, ‖gBar ω‖ ^ 2 ∂P ∧
      ∫ ω, ‖gradF (β 0 ω) - gHat ω‖ ^ 2 ∂P =
        (∫ ω, ‖gradF (β 0 ω) - gradBar ω‖ ^ 2 ∂P) -
          (∫ ω, ‖gradBar ω‖ ^ 2 ∂P) + (∫ ω, ‖gBar ω‖ ^ 2 ∂P) +
          ∫ ω, ‖gHat ω - gBar ω‖ ^ 2 ∂P := by
  intro E1 F gradF e₀ μIdx Ω P G Z J η ξ β gEval gHat gBar gradBar
  have hμIdx : ∀ idx, IsProbabilityMeasure (μIdx idx) := fun _ ↦
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ TauCeti.Probability.rademacherMeasure
      (uniformPowersetMeasure 2 1) _ (isProbabilityMeasure_uniformPowersetMeasure (by norm_num))
  have : IsProbabilityMeasure P := @isProbabilityMeasure_infinitePi_cr _ _ _ μIdx hμIdx
  have hconv : StrongConvexOn univ (1 : ℝ) F := half_mul_norm_sq_strongConvexOn_cr
  have hsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) F gradF :=
    hasLipschitzGrad_half_mul_norm_sq_one
  have hmin : IsMinOn F univ (0 : E1) := half_mul_norm_sq_isMinOn_cr
  have hG_sm : ∀ i, StronglyMeasurable (Function.uncurry (G i)) := fun _ ↦
    stronglyMeasurable_rademacherScaled_cr (1 / 2 : ℝ)
  have hG_memLp : ∀ i y, MemLp (G i y) 2 TauCeti.Probability.rademacherMeasure := fun _ y ↦
    memLp_rademacherOracle_cr (1 / 2 : ℝ) y
  have hG_mean : ∀ i y, ∫ z, G i y z ∂TauCeti.Probability.rademacherMeasure = gradF y :=
    fun _ y ↦ integral_rademacherOracle_mean_cr (1 / 2 : ℝ) y
  have hG_var : ∀ i y,
      ∫ z, ‖G i y z - gradF y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        ξ * ‖gradF y‖ ^ 2 := by
    intro _ y
    simp only [G, gradF, id_eq]
    have h := integral_rademacherOracle_var_cr (E := E1) (1 / 2 : ℝ) y
    norm_num at h
    rw [h]
    exact mul_le_mul_of_nonneg_right (by norm_num [ξ]) (sq_nonneg _)
  have hZ_meas : ∀ step i r, Measurable (Z step i r) := fun _ _ _ ↦
    measurable_fst.comp (measurable_pi_apply _)
  have hZ_map : ∀ step i r, P.map (Z step i r) = TauCeti.Probability.rademacherMeasure := by
    intro step i r
    have hcomp : Z step i r = Prod.fst ∘ (fun ω : Ω ↦ ω (Sum.inl (step, i, r))) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply (Sum.inl (step, i, r))),
      Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (Sum.inl (step, i, r))]
    exact prod_joint_marginal_fst_cr 2 1 (by norm_num)
  have hJ_meas : ∀ t, Measurable (J t) := fun t ↦ by
    have hcomp : J t = clampSubset_cr 2 1 ∘ (Prod.snd ∘ fun ω : Ω ↦ ω (Sum.inr t)) := rfl
    rw [hcomp]
    exact (Measurable.of_discrete : Measurable (clampSubset_cr 2 1)).comp
      (measurable_snd.comp (measurable_pi_apply (Sum.inr t)))
  have hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure 2 1 := by
    intro t
    have hcomp : J t = clampSubset_cr 2 1 ∘ (Prod.snd ∘ fun ω : Ω ↦ ω (Sum.inr t)) := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete : Measurable (clampSubset_cr 2 1))
        (measurable_snd.comp (measurable_pi_apply (Sum.inr t))),
      ← Measure.map_map measurable_snd (measurable_pi_apply (Sum.inr t)),
      Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (Sum.inr t), prod_joint_marginal_snd_cr]
    exact map_clampSubset_uniformPowerset_cr 2 1
  have hJoint_indep : iIndepFun (pgcCrJointSource Z J) P := by
    let f : ((ℕ × ℕ × ℕ) ⊕ ℕ) → (ℝ × Finset ℕ) → ℝ ⊕ Finset ℕ
      | Sum.inl _, p => Sum.inl p.1
      | Sum.inr _, p => Sum.inr (clampSubset_cr 2 1 p.2)
    have hf : ∀ idx, Measurable (f idx)
      | Sum.inl _ => measurable_inl.comp measurable_fst
      | Sum.inr _ => measurable_inr.comp
          ((Measurable.of_discrete : Measurable (clampSubset_cr 2 1)).comp measurable_snd)
    have hind := @iIndepFun_infinitePi _ _ _ _ _ μIdx hμIdx _ hf
    have heq : (fun idx (ω : Ω) ↦ f idx (ω idx)) = pgcCrJointSource Z J := by
      ext (⟨step, i, r⟩ | t) ω <;>
        simp [f, pgcCrJointSource_inl, pgcCrJointSource_inr, Z, J, clampSubset_cr]
    rwa [← heq]
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [e₀]
  have hβ0 : ∀ ω, β 0 ω = e₀ := fun ω ↦ pgcCrTraj_zero 2 1 2 η e₀ G Z J ω
  have hgrad0 : ∀ ω, gradF (β 0 ω) = e₀ := fun ω ↦ by simp [gradF, hβ0 ω]
  have hgradBar : ∀ ω, gradBar ω = e₀ := fun ω ↦ by
    have hterm : ∀ i ∈ range 2, ∀ r ∈ range 2, gradF (β (pgcCrEvalStep 2 0 i r) ω) = e₀ := by
      intro i _ r _
      simp [pgcCrEvalStep_def, gradF, hβ0 ω]
    dsimp only [gradBar]
    rw [pgcCrAvgTrueGrad_def]
    calc (((2 * 2 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range 2, ∑ r ∈ range 2,
          gradF (β (pgcCrEvalStep 2 0 i r) ω))
        = ((4 : ℝ)⁻¹ • ∑ i ∈ range 2, ∑ r ∈ range 2, e₀) := by
          norm_num [sum_congr rfl fun i hi ↦ sum_congr rfl (hterm i hi)]
          simp [hgrad0]
      _ = e₀ := by
          simp only [sum_const, card_range]
          module
  let s₀ : ℕ → ℕ → Ω → ℝ := fun i r ω ↦ (1 / 2 : ℝ) * Z 0 i r ω
  let X : Fin 4 → Ω → ℝ
    | 0 => s₀ 0 0
    | 1 => s₀ 0 1
    | 2 => s₀ 1 0
    | 3 => s₀ 1 1
  let coord : Fin 4 → ((ℕ × ℕ × ℕ) ⊕ ℕ)
    | 0 => Sum.inl (0, 0, 0)
    | 1 => Sum.inl (0, 0, 1)
    | 2 => Sum.inl (0, 1, 0)
    | 3 => Sum.inl (0, 1, 1)
  have hcoord_inj : Function.Injective coord := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [coord]
  have hSblk_indep : ∀ {Y : Ω → ℝ},
      Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J)
        {idx | idx ≠ Sum.inr 0}] Y →
      IndepFun (J 0) Y P := by
    intro Y hY
    have hW_meas : ∀ idx, Measurable (pgcCrJointSource Z J idx) := by
      rintro (⟨step, i, r⟩ | u)
      · rw [show pgcCrJointSource Z J (Sum.inl (step, i, r)) = Sum.inl ∘ Z step i r from
          funext (pgcCrJointSource_inl Z J step i r)]
        exact measurable_inl.comp (hZ_meas step i r)
      · rw [show pgcCrJointSource Z J (Sum.inr u) = Sum.inr ∘ J u from
          funext (pgcCrJointSource_inr Z J u)]
        exact measurable_inr.comp (hJ_meas u)
    have hind := indepFun_blockSigma_singleton hJoint_indep hW_meas
      (show Sum.inr 0 ∉ ({idx | idx ≠ Sum.inr 0} : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)) by simp) hY
    have hretJ :
        Measurable (Sum.elim (fun _ : ℝ ↦ (∅ : Finset ℕ)) (id : Finset ℕ → Finset ℕ)) :=
      measurable_const.sumElim measurable_id
    have heqJ :
        (Sum.elim (fun _ : ℝ ↦ (∅ : Finset ℕ)) (id : Finset ℕ → Finset ℕ)) ∘
          pgcCrJointSource Z J (Sum.inr 0) = J 0 :=
      funext fun ω ↦ by simp [pgcCrJointSource_inr]
    simpa [heqJ] using (hind.comp measurable_id hretJ).symm
  have hs₀_sm : ∀ i r, StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J)
      {idx | idx ≠ Sum.inr 0}] (s₀ i r) := by
    intro i r
    have hZ_blk : Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J)
        {idx | idx ≠ Sum.inr 0}] (Z 0 i r) := by
      let retZ : ℝ ⊕ Finset ℕ → ℝ := Sum.elim id (fun _ ↦ 0)
      have hretZ : Measurable retZ := measurable_id.sumElim measurable_const
      have heqZ : retZ ∘ pgcCrJointSource Z J (Sum.inl (0, i, r)) = Z 0 i r :=
        funext fun ω ↦ by simp [retZ, pgcCrJointSource_inl]
      have hmem : Sum.inl (0, i, r) ∈ ({idx | idx ≠ Sum.inr 0} : Set ((ℕ × ℕ × ℕ) ⊕ ℕ)) := by
        intro h; cases h
      have hcomp := hretZ.comp (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := pgcCrJointSource Z J) hmem)
      rwa [← heqZ]
    exact ((continuous_const.mul continuous_id).measurable.comp hZ_blk).stronglyMeasurable
  have hX_sm : ∀ k : Fin 4, StronglyMeasurable[TauCeti.Probability.blockSigma
      (pgcCrJointSource Z J) {idx | idx ≠ Sum.inr 0}] (X k) := fun k ↦ by
    fin_cases k <;> exact hs₀_sm _ _
  have hX_mem : ∀ k : Fin 4, MemLp (X k) 2 P := fun k ↦ by
    have hcont : Continuous (fun z : ℝ ↦ (1 / 2 : ℝ) * z) := continuous_const.mul continuous_id
    have hmem_s₀ : ∀ i r, MemLp (s₀ i r) 2 P := fun i r ↦ by
      have hmeas : Measurable (s₀ i r) := hcont.measurable.comp (hZ_meas 0 i r)
      refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
      have hcont_sq : Continuous (fun z : ℝ ↦ ‖(1 / 2 : ℝ) * z‖ ^ 2) :=
        (hcont.norm).pow 2
      have hint_map : Integrable (fun z : ℝ ↦ ‖(1 / 2 : ℝ) * z‖ ^ 2) (P.map (Z 0 i r)) := by
        rw [hZ_map 0 i r]
        exact TauCeti.Probability.integrable_rademacherMeasure _
      exact (integrable_map_measure hcont_sq.aestronglyMeasurable
        (hZ_meas 0 i r).aemeasurable).1 hint_map
    fin_cases k <;> exact hmem_s₀ _ _
  have hX_mean : ∀ k : Fin 4, ∫ ω, X k ω ∂P = 0 := fun k ↦ by
    have hmap : ∀ i r, ∫ ω, s₀ i r ω ∂P = 0 := fun i r ↦ by
      dsimp only [s₀]
      have hcont : Continuous (fun z : ℝ ↦ (1 / 2 : ℝ) * z) := continuous_const.mul continuous_id
      rw [← integral_map (hZ_meas 0 i r).aemeasurable hcont.aestronglyMeasurable,
        hZ_map 0 i r, integral_const_mul, TauCeti.Probability.integral_id_rademacherMeasure,
        mul_zero]
    fin_cases k <;> exact hmap _ _
  have hX_sq : ∀ k : Fin 4, ∫ ω, X k ω ^ 2 ∂P = 1 / 4 := fun k ↦ by
    have hmap : ∀ i r, ∫ ω, s₀ i r ω ^ 2 ∂P = 1 / 4 := fun i r ↦ by
      have hpt : (fun ω ↦ s₀ i r ω ^ 2) = fun ω ↦ (1 / 4 : ℝ) * (Z 0 i r ω) ^ 2 := by
        ext ω; dsimp only [s₀]; ring
      have hcont : Continuous (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2) :=
        continuous_const.mul (continuous_pow 2)
      rw [hpt, ← integral_map (hZ_meas 0 i r).aemeasurable hcont.aestronglyMeasurable,
        hZ_map 0 i r, integral_const_mul, TauCeti.Probability.integral_pow_rademacherMeasure 2]
      norm_num
    fin_cases k <;> exact hmap _ _
  have hX_orth : ∀ k l : Fin 4, k ≠ l → ∫ ω, X k ω * X l ω ∂P = 0 := by
    intro k l hkl
    have hind_all : iIndepFun (fun idx (ω : Ω) ↦ (ω idx).1) P :=
      @iIndepFun_infinitePi _ _ _ _ _ μIdx hμIdx _ (fun _ ↦ measurable_fst)
    have hind_coord : IndepFun (fun ω : Ω ↦ (ω (coord k)).1) (fun ω : Ω ↦ (ω (coord l)).1) P :=
      hind_all.indepFun (hcoord_inj.ne hkl)
    have hX_comp : ∀ m : Fin 4,
        X m = (fun z : ℝ ↦ (1 / 2 : ℝ) * z) ∘ (fun ω : Ω ↦ (ω (coord m)).1) := by
      intro m; fin_cases m <;> rfl
    have hind_X : IndepFun (X k) (X l) P := by
      rw [hX_comp k, hX_comp l]
      have hm : Measurable (fun z : ℝ ↦ (1 / 2 : ℝ) * z) :=
        (continuous_const.mul continuous_id).measurable
      exact hind_coord.comp hm hm
    change ∫ ω, (X k * X l) ω ∂P = 0
    rw [hind_X.integral_mul_eq_mul_integral (hX_mem k).aestronglyMeasurable
      (hX_mem l).aestronglyMeasurable, hX_mean k, hX_mean l, mul_zero]
  let fK : Finset ℕ → Ω → E1 := fun K ω ↦ pgcCrDecodedGradByHolder 2 1 2 0 K (gEval ω)
  have hslot0 : pgcSlot 2 0 0 = 1 := by simp [pgcSlot_def]
  have hslot1 : pgcSlot 2 0 1 = 0 := by simp [pgcSlot_def]
  have hmu : pgcCrMu 2 1 2 = 1 := by norm_num [pgcCrMu_def]
  have hfK0 : ∀ ω, fK {0} ω = (1 + (1 / 2 : ℝ) * X 0 ω + (1 / 2 : ℝ) * X 3 ω) • e₀ := by
    intro ω
    dsimp only [fK, gEval, X, s₀, G]
    rw [pgcCrDecodedGradByHolder_def, hmu, sum_singleton, pgcCrWorkerGradByHolder_def,
      sum_range_succ, sum_range_one, hslot0, hslot1, hβ0]
    simp only [Nat.zero_sub, zero_add, Nat.one_mod, Nat.zero_mod]
    rw [← add_smul, smul_smul]
    congr 1
    norm_num
    ring
  have hfK1 : ∀ ω, fK {1} ω = (1 + (1 / 2 : ℝ) * X 1 ω + (1 / 2 : ℝ) * X 2 ω) • e₀ := by
    intro ω
    dsimp only [fK, gEval, X, s₀, G]
    rw [pgcCrDecodedGradByHolder_def, hmu, sum_singleton, pgcCrWorkerGradByHolder_def,
      sum_range_succ, sum_range_one, hslot0, hslot1, hβ0]
    simp only [Nat.zero_sub]
    rw [show (1 + 1) % 2 = 0 from rfl, show (1 + 0) % 2 = 1 from rfl, ← add_smul, smul_smul]
    congr 1
    norm_num
    ring
  have hgBar_eq : ∀ ω, gBar ω =
      (1 + (1 / 4 : ℝ) * X 0 ω + (1 / 4 : ℝ) * X 1 ω +
        (1 / 4 : ℝ) * X 2 ω + (1 / 4 : ℝ) * X 3 ω) • e₀ := by
    intro ω
    dsimp only [gBar, gEval, X, s₀, G]
    rw [pgcCrAvgGradByHolder_def]
    simp only [pgcCrEvalStep_def, Nat.zero_sub, sum_range_succ, sum_range_zero, zero_add, hβ0]
    simp_rw [← add_smul]
    rw [smul_smul]
    congr 1
    norm_num
    ring
  have hS_pow : (range 2).powersetCard 1 = {{0}, {1}} := by decide
  have hfK_avg : ∀ ω, fK {0} ω + fK {1} ω = (2 : ℝ) • gBar ω := fun ω ↦ by
    rw [hfK0, hfK1, hgBar_eq, ← add_smul, smul_smul]
    congr 1
    ring
  have hfK_L2 : ∀ K, MemLp (fK K) 2 P := fun K ↦
    pgcCrDecoded_memLp (n := 2) (s := 1) (c := 2) hsmooth hG_sm hG_memLp hG_var
      hZ_meas hZ_map hJ_meas hJ_map hJoint_indep η e₀ 0 K
  have hgBar_L2 : MemLp gBar 2 P := by
    have hrew : gBar = (2 : ℝ)⁻¹ • (fK {0} + fK {1}) := by
      funext ω
      rw [Pi.smul_apply, Pi.add_apply, hfK_avg, smul_smul]
      norm_num
    rw [hrew]
    exact ((hfK_L2 {0}).add (hfK_L2 {1})).const_smul _
  have hnorm_smul_e₀ : ∀ r : ℝ, ‖r • e₀‖ ^ 2 = r ^ 2 := fun r ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_e₀, mul_one]
  have hfK0_sq := integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth 1 ![1 / 2, 0, 0, 1 / 2]
  have hfK1_sq := integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth 1 ![0, 1 / 2, 1 / 2, 0]
  have hgBar_sq := integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth
    1 ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
  have hdiff0_sq := integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth
    0 ![-1 / 2, 0, 0, -1 / 2]
  have hdiff1_sq := integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth
    0 ![0, -1 / 2, -1 / 2, 0]
  have hvar0_sq := integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth
    0 ![1 / 4, -1 / 4, -1 / 4, 1 / 4]
  have hvar1_sq := integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth
    0 ![-1 / 4, 1 / 4, 1 / 4, -1 / 4]
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hfK0_sq hfK1_sq hgBar_sq hdiff0_sq hdiff1_sq hvar0_sq hvar1_sq
  have hgBar_int_sq : ∫ ω, ‖gBar ω‖ ^ 2 ∂P = 17 / 16 := by
    have hpt : (fun ω ↦ ‖gBar ω‖ ^ 2) = fun ω ↦
        (1 + ((1 / 4 : ℝ) * X 0 ω + (1 / 4 : ℝ) * X 1 ω +
          (1 / 4 : ℝ) * X 2 ω + (1 / 4 : ℝ) * X 3 ω)) ^ 2 := by
      ext ω; rw [hgBar_eq, hnorm_smul_e₀]; ring
    rw [hpt, hgBar_sq.2]
    norm_num
  have hint_gBar_sm :
      StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J)
        {idx | idx ≠ Sum.inr 0}] gBar := by
    have hgBar_fun : gBar = fun ω ↦
        (1 + (1 / 4 : ℝ) * X 0 ω + (1 / 4 : ℝ) * X 1 ω +
          (1 / 4 : ℝ) * X 2 ω + (1 / 4 : ℝ) * X 3 ω) • e₀ := funext hgBar_eq
    rw [hgBar_fun]
    have hsc : StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J)
        {idx | idx ≠ Sum.inr 0}] (fun ω ↦
          1 + (1 / 4 : ℝ) * X 0 ω + (1 / 4 : ℝ) * X 1 ω +
            (1 / 4 : ℝ) * X 2 ω + (1 / 4 : ℝ) * X 3 ω) :=
      ((((stronglyMeasurable_const.add ((hX_sm 0).const_mul _)).add
        ((hX_sm 1).const_mul _)).add ((hX_sm 2).const_mul _)).add
        ((hX_sm 3).const_mul _))
    exact hsc.smul stronglyMeasurable_const
  have hint_fK_sm : ∀ K ∈ ((range 2).powersetCard 1 : Finset (Finset ℕ)),
      StronglyMeasurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J)
        {idx | idx ≠ Sum.inr 0}] (fK K) := by
    intro K hK
    rw [hS_pow] at hK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl
    · rw [show fK {0} = fun ω ↦ (1 + (1 / 2 : ℝ) * X 0 ω + (1 / 2 : ℝ) * X 3 ω) • e₀ from
        funext hfK0]
      exact ((stronglyMeasurable_const.add ((hX_sm 0).const_mul _)).add
        ((hX_sm 3).const_mul _)).smul stronglyMeasurable_const
    · rw [show fK {1} = fun ω ↦ (1 + (1 / 2 : ℝ) * X 1 ω + (1 / 2 : ℝ) * X 2 ω) • e₀ from
        funext hfK1]
      exact ((stronglyMeasurable_const.add ((hX_sm 1).const_mul _)).add
        ((hX_sm 2).const_mul _)).smul stronglyMeasurable_const
  have horth1 : ∫ ω, ⟪gradF (β 0 ω) - gradBar ω, gHat ω - gradBar ω⟫ ∂P = 0 := by
    simp [hgrad0, hgradBar]
  have horth2 : ∫ ω, ⟪gradBar ω, gHat ω - gradBar ω⟫ ∂P = 0 := by
    let Y : Finset ℕ → Ω → ℝ := fun K ω ↦ ⟪gradBar ω, fK K ω - gradBar ω⟫
    have hY_eq : ∀ K, Y K = fun ω ↦ ⟪e₀, fK K ω - e₀⟫ := fun K ↦
      funext fun ω ↦ by simp [Y, hgradBar]
    have hY_int : ∀ K ∈ (range 2).powersetCard 1, Integrable (Y K) P := fun K _ ↦
      integrable_inner_of_memLp (memLp_const e₀) ((hfK_L2 K).sub (memLp_const e₀)) |>.congr
        (Filter.Eventually.of_forall fun ω ↦ by simp [Y, hgradBar])
    have hY_ind : ∀ K ∈ (range 2).powersetCard 1, IndepFun (J 0) (Y K) P := fun K hK ↦ by
      rw [hY_eq K]
      exact hSblk_indep (stronglyMeasurable_const.inner ((hint_fK_sm K hK).sub
        stronglyMeasurable_const)).measurable
    have hpow := integral_uniformPowerset_finset_mul (by norm_num : 1 ≤ 2) (hJ_meas 0) (hJ_map 0)
      hY_int hY_ind
    have hY0 : ∫ ω, Y {0} ω ∂P = 0 := by
      have hpt : Y {0} = fun ω ↦ (1 / 2 : ℝ) * X 0 ω + (1 / 2 : ℝ) * X 3 ω := by
        ext ω
        dsimp only [Y]
        have hsub : (1 + (1 / 2 : ℝ) * X 0 ω + (1 / 2 : ℝ) * X 3 ω) • e₀ - e₀ =
            ((1 / 2 : ℝ) * X 0 ω + (1 / 2 : ℝ) * X 3 ω) • e₀ := by module
        rw [hgradBar, hfK0, hsub, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm_e₀]
        ring
      have h0 : ∫ ω, (1 / 2 : ℝ) * X 0 ω ∂P = 0 := by rw [integral_const_mul, hX_mean 0, mul_zero]
      have h3 : ∫ ω, (1 / 2 : ℝ) * X 3 ω ∂P = 0 := by rw [integral_const_mul, hX_mean 3, mul_zero]
      rw [hpt, integral_add (((hX_mem 0).integrable one_le_two).const_mul _)
        (((hX_mem 3).integrable one_le_two).const_mul _), h0, h3, add_zero]
    have hY1 : ∫ ω, Y {1} ω ∂P = 0 := by
      have hpt : Y {1} = fun ω ↦ (1 / 2 : ℝ) * X 1 ω + (1 / 2 : ℝ) * X 2 ω := by
        ext ω
        dsimp only [Y]
        have hsub : (1 + (1 / 2 : ℝ) * X 1 ω + (1 / 2 : ℝ) * X 2 ω) • e₀ - e₀ =
            ((1 / 2 : ℝ) * X 1 ω + (1 / 2 : ℝ) * X 2 ω) • e₀ := by module
        rw [hgradBar, hfK1, hsub, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm_e₀]
        ring
      have h1 : ∫ ω, (1 / 2 : ℝ) * X 1 ω ∂P = 0 := by rw [integral_const_mul, hX_mean 1, mul_zero]
      have h2 : ∫ ω, (1 / 2 : ℝ) * X 2 ω ∂P = 0 := by rw [integral_const_mul, hX_mean 2, mul_zero]
      rw [hpt, integral_add (((hX_mem 1).integrable one_le_two).const_mul _)
        (((hX_mem 2).integrable one_le_two).const_mul _), h1, h2, add_zero]
    have havg := hpow.2
    change ∫ ω, ⟪gradBar ω, gHat ω - gradBar ω⟫ ∂P = _ at havg
    rw [havg, hS_pow, sum_pair (by decide), card_pair (by decide), hY0, hY1]
    norm_num
  have horth3 : ∫ ω, ⟪gBar ω, gHat ω - gBar ω⟫ ∂P = 0 := by
    let Y : Finset ℕ → Ω → ℝ := fun K ω ↦ ⟪gBar ω, fK K ω - gBar ω⟫
    have hY_int : ∀ K ∈ (range 2).powersetCard 1, Integrable (Y K) P := fun K _ ↦
      integrable_inner_of_memLp hgBar_L2 ((hfK_L2 K).sub hgBar_L2)
    have hY_ind : ∀ K ∈ (range 2).powersetCard 1, IndepFun (J 0) (Y K) P := fun K hK ↦
      hSblk_indep (hint_gBar_sm.inner ((hint_fK_sm K hK).sub hint_gBar_sm)).measurable
    have hpow := integral_uniformPowerset_finset_mul (by norm_num : 1 ≤ 2) (hJ_meas 0) (hJ_map 0)
      hY_int hY_ind
    have hsum0 : ∫ ω, Y {0} ω ∂P + ∫ ω, Y {1} ω ∂P = 0 := by
      rw [← integral_add (hY_int {0} (by decide)) (hY_int {1} (by decide))]
      have hpt : (fun ω ↦ Y {0} ω + Y {1} ω) = fun _ ↦ (0 : ℝ) := by
        ext ω
        dsimp only [Y]
        rw [← inner_add_right, show (fK {0} ω - gBar ω) + (fK {1} ω - gBar ω) =
          (fK {0} ω + fK {1} ω) - (2 : ℝ) • gBar ω by module, hfK_avg, sub_self, inner_zero_right]
      rw [hpt, integral_zero]
    have havg := hpow.2
    change ∫ ω, ⟪gBar ω, gHat ω - gBar ω⟫ ∂P = _ at havg
    rw [havg, hS_pow, sum_pair (by decide), hsum0, mul_zero]
  have hvar_eq : ∫ ω, ‖gHat ω - gBar ω‖ ^ 2 ∂P = 1 / 16 := by
    let Y : Finset ℕ → Ω → ℝ := fun K ω ↦ ‖fK K ω - gBar ω‖ ^ 2
    have hY_int : ∀ K ∈ (range 2).powersetCard 1, Integrable (Y K) P := fun K _ ↦
      ((hfK_L2 K).sub hgBar_L2).integrable_norm_pow (by norm_num)
    have hY_ind : ∀ K ∈ (range 2).powersetCard 1, IndepFun (J 0) (Y K) P := fun K hK ↦
      hSblk_indep (((hint_fK_sm K hK).sub hint_gBar_sm).norm.pow 2).measurable
    have hpow := integral_uniformPowerset_finset_mul (by norm_num : 1 ≤ 2) (hJ_meas 0) (hJ_map 0)
      hY_int hY_ind
    have hY0 : ∫ ω, Y {0} ω ∂P = 1 / 16 := by
      have hpt : Y {0} = fun ω ↦ (0 + ((1 / 4 : ℝ) * X 0 ω + (-1 / 4 : ℝ) * X 1 ω +
          (-1 / 4 : ℝ) * X 2 ω + (1 / 4 : ℝ) * X 3 ω)) ^ 2 := by
        ext ω; dsimp only [Y]; rw [hfK0, hgBar_eq, ← sub_smul, hnorm_smul_e₀]; ring
      rw [hpt, hvar0_sq.2]; norm_num
    have hY1 : ∫ ω, Y {1} ω ∂P = 1 / 16 := by
      have hpt : Y {1} = fun ω ↦ (0 + ((-1 / 4 : ℝ) * X 0 ω + (1 / 4 : ℝ) * X 1 ω +
          (1 / 4 : ℝ) * X 2 ω + (-1 / 4 : ℝ) * X 3 ω)) ^ 2 := by
        ext ω; dsimp only [Y]; rw [hfK1, hgBar_eq, ← sub_smul, hnorm_smul_e₀]; ring
      rw [hpt, hvar1_sq.2]; norm_num
    have havg := hpow.2
    change ∫ ω, ‖gHat ω - gBar ω‖ ^ 2 ∂P = _ at havg
    rw [havg, hS_pow, sum_pair (by decide), card_pair (by decide), hY0, hY1]; norm_num
  have hgHat_sq_eq : ∫ ω, ‖gHat ω‖ ^ 2 ∂P = 9 / 8 := by
    let Y : Finset ℕ → Ω → ℝ := fun K ω ↦ ‖fK K ω‖ ^ 2
    have hY_int : ∀ K ∈ (range 2).powersetCard 1, Integrable (Y K) P := fun K _ ↦
      (hfK_L2 K).integrable_norm_pow (by norm_num)
    have hY_ind : ∀ K ∈ (range 2).powersetCard 1, IndepFun (J 0) (Y K) P := fun K hK ↦
      hSblk_indep ((hint_fK_sm K hK).norm.pow 2).measurable
    have hpow := integral_uniformPowerset_finset_mul (by norm_num : 1 ≤ 2) (hJ_meas 0) (hJ_map 0)
      hY_int hY_ind
    have hY0 : ∫ ω, Y {0} ω ∂P = 9 / 8 := by
      have hpt : Y {0} = fun ω ↦ (1 + ((1 / 2 : ℝ) * X 0 ω + (0 : ℝ) * X 1 ω +
          (0 : ℝ) * X 2 ω + (1 / 2 : ℝ) * X 3 ω)) ^ 2 := by
        ext ω; dsimp only [Y]; rw [hfK0, hnorm_smul_e₀]; ring
      rw [hpt, hfK0_sq.2]; norm_num
    have hY1 : ∫ ω, Y {1} ω ∂P = 9 / 8 := by
      have hpt : Y {1} = fun ω ↦ (1 + ((0 : ℝ) * X 0 ω + (1 / 2 : ℝ) * X 1 ω +
          (1 / 2 : ℝ) * X 2 ω + (0 : ℝ) * X 3 ω)) ^ 2 := by
        ext ω; dsimp only [Y]; rw [hfK1, hnorm_smul_e₀]; ring
      rw [hpt, hfK1_sq.2]; norm_num
    have havg := hpow.2
    change ∫ ω, ‖gHat ω‖ ^ 2 ∂P = _ at havg
    rw [havg, hS_pow, sum_pair (by decide), card_pair (by decide), hY0, hY1]; norm_num
  have hlhs_eq : ∫ ω, ‖gradF (β 0 ω) - gHat ω‖ ^ 2 ∂P = 1 / 8 := by
    let Y : Finset ℕ → Ω → ℝ := fun K ω ↦ ‖gradF (β 0 ω) - fK K ω‖ ^ 2
    have hY_eq : ∀ K, Y K = fun ω ↦ ‖e₀ - fK K ω‖ ^ 2 := fun K ↦
      funext fun ω ↦ by simp [Y, hgrad0]
    have hY_int : ∀ K ∈ (range 2).powersetCard 1, Integrable (Y K) P := fun K _ ↦
      ((memLp_const e₀).sub (hfK_L2 K)).integrable_norm_pow (by norm_num) |>.congr
        (Filter.Eventually.of_forall fun ω ↦ by simp [Y, hgrad0])
    have hY_ind : ∀ K ∈ (range 2).powersetCard 1, IndepFun (J 0) (Y K) P := fun K hK ↦ by
      rw [hY_eq K]
      exact hSblk_indep (((stronglyMeasurable_const.sub (hint_fK_sm K hK)).norm).pow 2).measurable
    have hpow := integral_uniformPowerset_finset_mul (by norm_num : 1 ≤ 2) (hJ_meas 0) (hJ_map 0)
      hY_int hY_ind
    have hY0 : ∫ ω, Y {0} ω ∂P = 1 / 8 := by
      have hpt : Y {0} = fun ω ↦ (0 + ((-1 / 2 : ℝ) * X 0 ω + (0 : ℝ) * X 1 ω +
          (0 : ℝ) * X 2 ω + (-1 / 2 : ℝ) * X 3 ω)) ^ 2 := by
        ext ω; dsimp only [Y]
        have hsub : e₀ - (1 + (1 / 2 : ℝ) * X 0 ω + (1 / 2 : ℝ) * X 3 ω) • e₀ =
            ((-1 / 2 : ℝ) * X 0 ω + (-1 / 2 : ℝ) * X 3 ω) • e₀ := by module
        rw [hgrad0, hfK0, hsub, hnorm_smul_e₀]; ring
      rw [hpt, hdiff0_sq.2]; norm_num
    have hY1 : ∫ ω, Y {1} ω ∂P = 1 / 8 := by
      have hpt : Y {1} = fun ω ↦ (0 + ((0 : ℝ) * X 0 ω + (-1 / 2 : ℝ) * X 1 ω +
          (-1 / 2 : ℝ) * X 2 ω + (0 : ℝ) * X 3 ω)) ^ 2 := by
        ext ω; dsimp only [Y]
        have hsub : e₀ - (1 + (1 / 2 : ℝ) * X 1 ω + (1 / 2 : ℝ) * X 2 ω) • e₀ =
            ((-1 / 2 : ℝ) * X 1 ω + (-1 / 2 : ℝ) * X 2 ω) • e₀ := by module
        rw [hgrad0, hfK1, hsub, hnorm_smul_e₀]; ring
      rw [hpt, hdiff1_sq.2]; norm_num
    have havg := hpow.2
    change ∫ ω, ‖gradF (β 0 ω) - gHat ω‖ ^ 2 ∂P = _ at havg
    rw [havg, hS_pow, sum_pair (by decide), card_pair (by decide), hY0, hY1]; norm_num
  have hdiff_bar_sq : ∫ ω, ‖gradF (β 0 ω) - gradBar ω‖ ^ 2 ∂P = 0 := by
    simp [hgrad0, hgradBar]
  have hgradBar_sq : ∫ ω, ‖gradBar ω‖ ^ 2 ∂P = 1 := by
    simp [hgradBar, hnorm_e₀]
  refine ⟨hconv, hsmooth, hmin, hG_sm, hG_memLp, hG_mean, hG_var, hZ_meas, hZ_map, hJ_meas,
    hJ_map, hJoint_indep, horth1, horth2, horth3, hdiff_bar_sq, hgradBar_sq, hgBar_int_sq,
    hvar_eq, hgHat_sq_eq, hlhs_eq, ?_, ?_, ?_, ?_⟩ <;>
    linarith [hdiff_bar_sq, hgradBar_sq, hgBar_int_sq, hvar_eq, hgHat_sq_eq, hlhs_eq]

section LemmaCR2CounterexampleHelpers

private lemma hasLipschitzGrad_inner_sub_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e₀ : E) :
    TauCeti.HasLipschitzGrad (1 : ℝ) (fun β : E ↦ ⟪e₀, β⟫ - (1 / 2 : ℝ) * ‖β‖ ^ 2)
      (fun β : E ↦ e₀ - β) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 : HasFDerivAt (fun β : E ↦ ⟪e₀, β⟫) (innerSL ℝ e₀) x :=
      (innerSL ℝ e₀).hasFDerivAt
    have h2 : HasFDerivAt (fun β : E ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2) (innerSL ℝ x) x :=
      hasLipschitzGrad_half_mul_norm_sq_one.hasFDerivAt x
    refine (h1.sub h2).congr_fderiv ?_
    ext v
    simp
  · have hsub : (e₀ - x) - (e₀ - y) = y - x := by abel
    rw [hsub, norm_sub_rev, one_mul]

private lemma memLp_affine_four_cr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Fin 4 → Ω → ℝ} (hX_mem : ∀ k, MemLp (X k) 2 P)
    (c₀ : ℝ) (w : Fin 4 → ℝ) :
    MemLp (fun ω ↦ c₀ + ∑ k : Fin 4, w k * X k ω) 2 P := by
  have hrew : (fun ω ↦ c₀ + ∑ k : Fin 4, w k * X k ω) = fun ω ↦
      (((c₀ + w 0 * X 0 ω) + w 1 * X 1 ω) + w 2 * X 2 ω) + w 3 * X 3 ω := by
    ext ω
    rw [Fin.sum_univ_four]
    ring
  rw [hrew]
  exact ((((memLp_const c₀).add ((hX_mem 0).const_smul (w 0))).add
    ((hX_mem 1).const_smul (w 1))).add ((hX_mem 2).const_smul (w 2))).add
    ((hX_mem 3).const_smul (w 3))

private lemma measurable_affine_four_cr {Ω : Type*} {m : MeasurableSpace Ω}
    {X : Fin 4 → Ω → ℝ} (hX_m : ∀ k, Measurable[m] (X k)) (c₀ : ℝ) (w : Fin 4 → ℝ) :
    Measurable[m] (fun ω ↦ c₀ + ∑ k : Fin 4, w k * X k ω) := by
  have hrew : (fun ω ↦ c₀ + ∑ k : Fin 4, w k * X k ω) = fun ω ↦
      (((c₀ + w 0 * X 0 ω) + w 1 * X 1 ω) + w 2 * X 2 ω) + w 3 * X 3 ω := by
    ext ω
    rw [Fin.sum_univ_four]
    ring
  rw [hrew]
  exact ((((measurable_const.add (measurable_const.mul (hX_m 0))).add
    (measurable_const.mul (hX_m 1))).add (measurable_const.mul (hX_m 2))).add
    (measurable_const.mul (hX_m 3)))

private lemma integral_sq_add_mul_two_indep_cr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B Y₀ Y₁ : Ω → ℝ}
    (hA_mem : MemLp A 2 P) (hB_mem : MemLp B 2 P)
    (hY₀_mem : MemLp Y₀ 2 P) (hY₁_mem : MemLp Y₁ 2 P)
    (hY₀_mean : ∫ ω, Y₀ ω ∂P = 0) (hY₁_mean : ∫ ω, Y₁ ω ∂P = 0)
    (hY₀_sq : ∫ ω, Y₀ ω ^ 2 ∂P = 1 / 4) (hY₁_sq : ∫ ω, Y₁ ω ^ 2 ∂P = 1 / 4)
    (hY_orth : ∫ ω, Y₀ ω * Y₁ ω ∂P = 0)
    (hind : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (Y₀ ω, Y₁ ω)) P) :
    ∫ ω, (A ω + B ω * Y₀ ω + B ω * Y₁ ω) ^ 2 ∂P =
      (∫ ω, A ω ^ 2 ∂P) + (1 / 2 : ℝ) * ∫ ω, B ω ^ 2 ∂P := by
  have hA_sq : Integrable (fun ω ↦ A ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hA_mem.integrable_norm_pow (by norm_num)
  have hB_sq : Integrable (fun ω ↦ B ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hB_mem.integrable_norm_pow (by norm_num)
  have hAB_int : Integrable (fun ω ↦ 2 * (A ω * B ω)) P := by
    have hAB : Integrable (fun ω ↦ A ω * B ω) P := by
      simpa [RCLike.inner_apply, mul_comm] using integrable_inner_of_memLp hA_mem hB_mem
    exact hAB.const_mul 2
  have hW₁_mem : MemLp (fun ω ↦ Y₀ ω + Y₁ ω) 2 P := hY₀_mem.add hY₁_mem
  have hW₁_int : Integrable (fun ω ↦ Y₀ ω + Y₁ ω) P := hW₁_mem.integrable one_le_two
  have hW₂_int : Integrable (fun ω ↦ (Y₀ ω + Y₁ ω) ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hW₁_mem.integrable_norm_pow (by norm_num)
  have hW₁_mean : ∫ ω, (Y₀ ω + Y₁ ω) ∂P = 0 := by
    rw [integral_add (hY₀_mem.integrable one_le_two) (hY₁_mem.integrable one_le_two),
      hY₀_mean, hY₁_mean, add_zero]
  have hW₂_mean : ∫ ω, (Y₀ ω + Y₁ ω) ^ 2 ∂P = 1 / 2 := by
    have hY₀_sq_int : Integrable (fun ω ↦ Y₀ ω ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using hY₀_mem.integrable_norm_pow (by norm_num)
    have hY₁_sq_int : Integrable (fun ω ↦ Y₁ ω ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using hY₁_mem.integrable_norm_pow (by norm_num)
    have hY₀Y₁_int : Integrable (fun ω ↦ 2 * (Y₀ ω * Y₁ ω)) P := by
      have h := integrable_inner_of_memLp hY₀_mem hY₁_mem
      simpa [RCLike.inner_apply, mul_comm] using h.const_mul 2
    have hY₀₁ : Integrable (fun ω ↦ Y₀ ω ^ 2 + 2 * (Y₀ ω * Y₁ ω)) P :=
      hY₀_sq_int.add hY₀Y₁_int
    have hexp : (fun ω ↦ (Y₀ ω + Y₁ ω) ^ 2) =
        fun ω ↦ (Y₀ ω ^ 2 + 2 * (Y₀ ω * Y₁ ω)) + Y₁ ω ^ 2 := by
      ext ω; ring
    rw [hexp, integral_add hY₀₁ hY₁_sq_int, integral_add hY₀_sq_int hY₀Y₁_int,
      integral_const_mul, hY₀_sq, hY_orth, hY₁_sq]
    ring
  have hind₁ : IndepFun (fun ω ↦ 2 * (A ω * B ω)) (fun ω ↦ Y₀ ω + Y₁ ω) P :=
    hind.comp (continuous_const.mul (continuous_fst.mul continuous_snd)).measurable
      (continuous_fst.add continuous_snd).measurable
  have hind₂ : IndepFun (fun ω ↦ B ω ^ 2) (fun ω ↦ (Y₀ ω + Y₁ ω) ^ 2) P :=
    hind.comp (continuous_snd.pow 2).measurable
      ((continuous_fst.add continuous_snd).pow 2).measurable
  have hint₁ : Integrable (fun ω ↦ (2 * (A ω * B ω)) * (Y₀ ω + Y₁ ω)) P :=
    hind₁.integrable_mul hAB_int hW₁_int
  have hint₂ : Integrable (fun ω ↦ B ω ^ 2 * (Y₀ ω + Y₁ ω) ^ 2) P :=
    hind₂.integrable_mul hB_sq hW₂_int
  have hval₁ : ∫ ω, (2 * (A ω * B ω)) * (Y₀ ω + Y₁ ω) ∂P = 0 := by
    change ∫ ω, ((fun ω ↦ 2 * (A ω * B ω)) * (fun ω ↦ Y₀ ω + Y₁ ω)) ω ∂P = 0
    rw [hind₁.integral_mul_eq_mul_integral hAB_int.aestronglyMeasurable
      hW₁_int.aestronglyMeasurable, hW₁_mean, mul_zero]
  have hval₂ : ∫ ω, B ω ^ 2 * (Y₀ ω + Y₁ ω) ^ 2 ∂P = (1 / 2 : ℝ) * ∫ ω, B ω ^ 2 ∂P := by
    change ∫ ω, ((fun ω ↦ B ω ^ 2) * (fun ω ↦ (Y₀ ω + Y₁ ω) ^ 2)) ω ∂P = _
    rw [hind₂.integral_mul_eq_mul_integral hB_sq.aestronglyMeasurable
      hW₂_int.aestronglyMeasurable, hW₂_mean, mul_comm]
  have hA_AB : Integrable (fun ω ↦ A ω ^ 2 + (2 * (A ω * B ω)) * (Y₀ ω + Y₁ ω)) P :=
    hA_sq.add hint₁
  have hexp : (fun ω ↦ (A ω + B ω * Y₀ ω + B ω * Y₁ ω) ^ 2) =
      fun ω ↦ (A ω ^ 2 + (2 * (A ω * B ω)) * (Y₀ ω + Y₁ ω)) + B ω ^ 2 * (Y₀ ω + Y₁ ω) ^ 2 := by
    ext ω; ring
  rw [hexp, integral_add hA_AB hint₂, integral_add hA_sq hint₁, hval₁, hval₂, add_zero]

private lemma pgcCrTraj_two_zero_two_one_eq_cr {Ω E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (η : ℝ) (β₀ : E) (gradF : E → E)
    (Z : ℕ → ℕ → ℕ → Ω → ℝ) (J : ℕ → Ω → Finset ℕ)
    (hJ0 : ∀ ω, J 0 ω = range 2) (ω : Ω) :
    let G : ℕ → E → ℝ → E := fun _ y z ↦ (1 + (1 / 2 : ℝ) * z) • gradF y
    pgcCrTraj 2 0 2 η β₀ G Z J 1 ω =
      β₀ - (η * (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * Z 0 0 0 ω + (1 / 2 : ℝ) * Z 0 0 1 ω +
        (1 / 2 : ℝ) * Z 0 1 0 ω + (1 / 2 : ℝ) * Z 0 1 1 ω))) • gradF β₀ := by
  intro G
  have hmu : pgcCrMu 2 0 2 = 2 := by norm_num [pgcCrMu_def]
  have hslot0 : pgcSlot 2 0 0 = 1 := by simp [pgcSlot_def]
  have hslot1 : pgcSlot 2 0 1 = 0 := by simp [pgcSlot_def]
  rw [pgcCrTraj_succ, pgcCrTraj_zero, pgcCrDecodedGradByHolder_def, hJ0 ω, hmu, sum_range_succ,
    sum_range_one]
  simp only [pgcCrWorkerGradByHolder_def, Nat.zero_sub, pgcCrTraj_zero, G]
  rw [sum_range_succ, sum_range_one, sum_range_succ, sum_range_one, hslot0, hslot1]
  simp_rw [← add_smul]
  rw [smul_smul, smul_smul]
  congr 2
  ring

end LemmaCR2CounterexampleHelpers

/-- **Lemma 4 & Appendix E counterexamples:** on
`EuclideanSpace ℝ (Fin 1)` over the genuine `Measure.infinitePi` joint `(Z, J)` probability space
with `n = 2`, `s = 0`, `c = 2`, `ξ = 1 / 4`, `t = 1`, and symmetric Rademacher gradient noise:

* **Part A (Appendix E, `preprint.tex:420`):** even for `1`-strongly convex, `1`-smooth
  `F₁(β) = (1 / 2) * ‖β‖^2` with `β₀ = e₀` and `η₁ = 1 / 2`, all oracle and independence
  hypotheses hold, yet `𝔼[‖∑ (g - m)‖^2] = 81 / 128 ≠ 49 / 128 = 𝔼[‖∑ g‖^2] - 𝔼[‖∑ m‖^2]`.
* **Part B (literal Lemma 4, `preprint.tex:248-250`):** on `1`-smooth non-convex
  `F₂(β) = ⟪e₀, β⟫ - (1 / 2) * ‖β‖^2` with `β₀₂ = 0` and `η₂ = 1 / 10`, all oracle hypotheses
  hold, yet `(4 + 1 / 4) * ∑ 𝔼[‖∇F₂‖^2] = 60129 / 3200 < 60153 / 3200 = 𝔼[‖∑ g‖^2]`. -/
theorem lemma_cr2_app_e_counterexample :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let e₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let μIdx : (ℕ × ℕ × ℕ) ⊕ ℕ → Measure (ℝ × Finset ℕ) :=
      fun _ ↦ TauCeti.Probability.rademacherMeasure.prod (uniformPowersetMeasure 2 2)
    let Ω := ((ℕ × ℕ × ℕ) ⊕ ℕ) → ℝ × Finset ℕ
    let P : Measure Ω := Measure.infinitePi μIdx
    let Z : ℕ → ℕ → ℕ → Ω → ℝ := fun step i r ω ↦ (ω (Sum.inl (step, i, r))).1
    let J : ℕ → Ω → Finset ℕ := fun t ω ↦
      if (ω (Sum.inr t)).2 ∈ (range 2).powersetCard 2 then (ω (Sum.inr t)).2 else range 2
    let st : ℕ → ℕ → ℕ := pgcCrEvalStep 2 1
    let F₁ : E1 → ℝ := fun β ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF₁ : E1 → E1 := id
    let G₁ : ℕ → E1 → ℝ → E1 := fun _ y z ↦ (1 + (1 / 2 : ℝ) * z) • gradF₁ y
    let β₁ := pgcCrTraj 2 0 2 (1 / 2 : ℝ) e₀ G₁ Z J
    let g₁ : ℕ → ℕ → Ω → E1 := fun i r ω ↦ G₁ i (β₁ (st i r) ω) (Z (st i r) i r ω)
    let m₁ : ℕ → ℕ → Ω → E1 := fun i r ω ↦ gradF₁ (β₁ (st i r) ω)
    let F₂ : E1 → ℝ := fun β ↦ ⟪e₀, β⟫ - (1 / 2 : ℝ) * ‖β‖ ^ 2
    let gradF₂ : E1 → E1 := fun β ↦ e₀ - β
    let G₂ : ℕ → E1 → ℝ → E1 := fun _ y z ↦ (1 + (1 / 2 : ℝ) * z) • gradF₂ y
    let β₂ := pgcCrTraj 2 0 2 (1 / 10 : ℝ) 0 G₂ Z J
    StrongConvexOn univ (1 : ℝ) F₁ ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) F₁ gradF₁ ∧
      IsMinOn F₁ univ (0 : E1) ∧
      (∀ i, StronglyMeasurable (Function.uncurry (G₁ i))) ∧
      (∀ i y, MemLp (G₁ i y) 2 TauCeti.Probability.rademacherMeasure) ∧
      (∀ i y, ∫ z, G₁ i y z ∂TauCeti.Probability.rademacherMeasure = gradF₁ y) ∧
      (∀ i y, ∫ z, ‖G₁ i y z - gradF₁ y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        (1 / 4 : ℝ) * ‖gradF₁ y‖ ^ 2) ∧
      (∀ step i r, Measurable (Z step i r)) ∧
      (∀ step i r, P.map (Z step i r) = TauCeti.Probability.rademacherMeasure) ∧
      (∀ t, Measurable (J t)) ∧
      (∀ t, P.map (J t) = uniformPowersetMeasure 2 2) ∧
      iIndepFun (pgcCrJointSource Z J) P ∧
      ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, (g₁ i r ω - m₁ i r ω)‖ ^ 2 ∂P = 81 / 128 ∧
      (∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, g₁ i r ω‖ ^ 2 ∂P) -
        ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, m₁ i r ω‖ ^ 2 ∂P = 49 / 128 ∧
      ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, (g₁ i r ω - m₁ i r ω)‖ ^ 2 ∂P ≠
        (∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, g₁ i r ω‖ ^ 2 ∂P) -
          ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, m₁ i r ω‖ ^ 2 ∂P ∧
      TauCeti.HasLipschitzGrad (1 : ℝ) F₂ gradF₂ ∧
      (∀ i, StronglyMeasurable (Function.uncurry (G₂ i))) ∧
      (∀ i y, MemLp (G₂ i y) 2 TauCeti.Probability.rademacherMeasure) ∧
      (∀ i y, ∫ z, G₂ i y z ∂TauCeti.Probability.rademacherMeasure = gradF₂ y) ∧
      (∀ i y, ∫ z, ‖G₂ i y z - gradF₂ y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        (1 / 4 : ℝ) * ‖gradF₂ y‖ ^ 2) ∧
      ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, G₂ i (β₂ (st i r) ω) (Z (st i r) i r ω)‖ ^ 2 ∂P =
        60153 / 3200 ∧
      ((2 * 2 : ℕ) + (1 / 4 : ℝ)) * ∑ i ∈ range 2, ∑ r ∈ range 2,
        ∫ ω, ‖gradF₂ (β₂ (st i r) ω)‖ ^ 2 ∂P = 60129 / 3200 ∧
      ((2 * 2 : ℕ) + (1 / 4 : ℝ)) * ∑ i ∈ range 2, ∑ r ∈ range 2,
        ∫ ω, ‖gradF₂ (β₂ (st i r) ω)‖ ^ 2 ∂P <
        ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, G₂ i (β₂ (st i r) ω) (Z (st i r) i r ω)‖ ^ 2 ∂P := by
  intro E1 e₀ μIdx Ω P Z J st F₁ gradF₁ G₁ β₁ g₁ m₁ F₂ gradF₂ G₂ β₂
  have hμIdx : ∀ idx, IsProbabilityMeasure (μIdx idx) := fun _ ↦
    @Measure.prod.instIsProbabilityMeasure _ _ _ _ TauCeti.Probability.rademacherMeasure
      (uniformPowersetMeasure 2 2) _ (isProbabilityMeasure_uniformPowersetMeasure (by norm_num))
  have : IsProbabilityMeasure P := @isProbabilityMeasure_infinitePi_cr _ _ _ μIdx hμIdx
  have hconv₁ : StrongConvexOn univ (1 : ℝ) F₁ := half_mul_norm_sq_strongConvexOn_cr
  have hsmooth₁ : TauCeti.HasLipschitzGrad (1 : ℝ) F₁ gradF₁ :=
    hasLipschitzGrad_half_mul_norm_sq_one
  have hmin₁ : IsMinOn F₁ univ (0 : E1) := half_mul_norm_sq_isMinOn_cr
  have hG₁_sm : ∀ i, StronglyMeasurable (Function.uncurry (G₁ i)) := fun _ ↦
    stronglyMeasurable_rademacherScaled_cr (1 / 2 : ℝ)
  have hG₁_memLp : ∀ i y, MemLp (G₁ i y) 2 TauCeti.Probability.rademacherMeasure := fun _ y ↦
    memLp_rademacherOracle_cr (1 / 2 : ℝ) y
  have hG₁_mean : ∀ i y, ∫ z, G₁ i y z ∂TauCeti.Probability.rademacherMeasure = gradF₁ y :=
    fun _ y ↦ integral_rademacherOracle_mean_cr (1 / 2 : ℝ) y
  have hG₁_var : ∀ i y,
      ∫ z, ‖G₁ i y z - gradF₁ y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        (1 / 4 : ℝ) * ‖gradF₁ y‖ ^ 2 := by
    intro _ y
    have h := integral_rademacherOracle_var_cr (E := E1) (1 / 2 : ℝ) (gradF₁ y)
    norm_num at h
    exact h.le
  have hsmooth₂ : TauCeti.HasLipschitzGrad (1 : ℝ) F₂ gradF₂ :=
    hasLipschitzGrad_inner_sub_half_norm_sq e₀
  have hG₂_sm : ∀ i, StronglyMeasurable (Function.uncurry (G₂ i)) := fun _ ↦
    ((continuous_const.add (continuous_const.mul continuous_snd)).smul
      (continuous_const.sub continuous_fst)).stronglyMeasurable
  have hG₂_memLp : ∀ i y, MemLp (G₂ i y) 2 TauCeti.Probability.rademacherMeasure := fun _ y ↦
    memLp_rademacherOracle_cr (1 / 2 : ℝ) (gradF₂ y)
  have hG₂_mean : ∀ i y, ∫ z, G₂ i y z ∂TauCeti.Probability.rademacherMeasure = gradF₂ y :=
    fun _ y ↦ integral_rademacherOracle_mean_cr (1 / 2 : ℝ) (gradF₂ y)
  have hG₂_var : ∀ i y,
      ∫ z, ‖G₂ i y z - gradF₂ y‖ ^ 2 ∂TauCeti.Probability.rademacherMeasure ≤
        (1 / 4 : ℝ) * ‖gradF₂ y‖ ^ 2 := by
    intro _ y
    have h := integral_rademacherOracle_var_cr (E := E1) (1 / 2 : ℝ) (gradF₂ y)
    norm_num at h
    exact h.le
  have hZ_meas : ∀ step i r, Measurable (Z step i r) := fun _ _ _ ↦
    measurable_fst.comp (measurable_pi_apply _)
  have hZ_map : ∀ step i r, P.map (Z step i r) = TauCeti.Probability.rademacherMeasure := by
    intro step i r
    have hcomp : Z step i r = Prod.fst ∘ (fun ω : Ω ↦ ω (Sum.inl (step, i, r))) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply (Sum.inl (step, i, r))),
      Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (Sum.inl (step, i, r))]
    exact prod_joint_marginal_fst_cr 2 2 (by norm_num)
  have hJ_meas : ∀ t, Measurable (J t) := fun t ↦ by
    have hcomp : J t = clampSubset_cr 2 2 ∘ (Prod.snd ∘ fun ω : Ω ↦ ω (Sum.inr t)) := rfl
    rw [hcomp]
    exact (Measurable.of_discrete : Measurable (clampSubset_cr 2 2)).comp
      (measurable_snd.comp (measurable_pi_apply (Sum.inr t)))
  have hJ_map : ∀ t, P.map (J t) = uniformPowersetMeasure 2 2 := by
    intro t
    have hcomp : J t = clampSubset_cr 2 2 ∘ (Prod.snd ∘ fun ω : Ω ↦ ω (Sum.inr t)) := rfl
    rw [hcomp, ← Measure.map_map (Measurable.of_discrete : Measurable (clampSubset_cr 2 2))
        (measurable_snd.comp (measurable_pi_apply (Sum.inr t))),
      ← Measure.map_map measurable_snd (measurable_pi_apply (Sum.inr t)),
      Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (Sum.inr t), prod_joint_marginal_snd_cr]
    exact map_clampSubset_uniformPowerset_cr 2 2
  have hJoint_indep : iIndepFun (pgcCrJointSource Z J) P := by
    let f : ((ℕ × ℕ × ℕ) ⊕ ℕ) → (ℝ × Finset ℕ) → ℝ ⊕ Finset ℕ
      | Sum.inl _, p => Sum.inl p.1
      | Sum.inr _, p => Sum.inr (clampSubset_cr 2 2 p.2)
    have hf : ∀ idx, Measurable (f idx)
      | Sum.inl _ => measurable_inl.comp measurable_fst
      | Sum.inr _ => measurable_inr.comp
          ((Measurable.of_discrete : Measurable (clampSubset_cr 2 2)).comp measurable_snd)
    have hind := @iIndepFun_infinitePi _ _ _ _ _ μIdx hμIdx _ hf
    have heq : (fun idx (ω : Ω) ↦ f idx (ω idx)) = pgcCrJointSource Z J := by
      ext (⟨step, i, r⟩ | t) ω <;>
        simp [f, pgcCrJointSource_inl, pgcCrJointSource_inr, Z, J, clampSubset_cr]
    rwa [← heq]
  have hW_meas : ∀ idx, Measurable (pgcCrJointSource Z J idx) := by
    rintro (⟨step, i, r⟩ | u)
    · rw [show pgcCrJointSource Z J (Sum.inl (step, i, r)) = Sum.inl ∘ Z step i r from
        funext (pgcCrJointSource_inl Z J step i r)]
      exact measurable_inl.comp (hZ_meas step i r)
    · rw [show pgcCrJointSource Z J (Sum.inr u) = Sum.inr ∘ J u from
        funext (pgcCrJointSource_inr Z J u)]
      exact measurable_inr.comp (hJ_meas u)
  have hpow22 : (range 2).powersetCard 2 = {range 2} := by decide
  have hJ_eq_range : ∀ t ω, J t ω = range 2 := fun t ω ↦ by
    dsimp only [J]
    split_ifs with h
    · rw [hpow22, Finset.mem_singleton] at h
      exact h
    · rfl
  have hnorm_e₀ : ‖e₀‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [e₀]
  have hnorm_smul_e₀ : ∀ r : ℝ, ‖r • e₀‖ ^ 2 = r ^ 2 := fun r ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_e₀, mul_one]
  let coord : Fin 6 → ((ℕ × ℕ × ℕ) ⊕ ℕ)
    | 0 => Sum.inl (0, 0, 0)
    | 1 => Sum.inl (0, 0, 1)
    | 2 => Sum.inl (0, 1, 0)
    | 3 => Sum.inl (0, 1, 1)
    | 4 => Sum.inl (1, 0, 0)
    | 5 => Sum.inl (1, 1, 0)
  have hcoord_inj : Function.Injective coord := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [coord]
  let V : Fin 6 → Ω → ℝ := fun k ω ↦ (1 / 2 : ℝ) * (ω (coord k)).1
  have hV_mem : ∀ k : Fin 6, MemLp (V k) 2 P := fun k ↦ by
    have hcont : Continuous (fun z : ℝ ↦ (1 / 2 : ℝ) * z) := continuous_const.mul continuous_id
    have hmeas : Measurable (V k) :=
      hcont.measurable.comp (measurable_fst.comp (measurable_pi_apply (coord k)))
    refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 ?_
    have hcont_sq : Continuous (fun z : ℝ ↦ ‖(1 / 2 : ℝ) * z‖ ^ 2) := (hcont.norm).pow 2
    have hmap_k : P.map (fun ω : Ω ↦ (ω (coord k)).1) = TauCeti.Probability.rademacherMeasure := by
      have heq : (fun ω : Ω ↦ (ω (coord k)).1) = Prod.fst ∘ (fun ω : Ω ↦ ω (coord k)) := rfl
      rw [heq, ← Measure.map_map measurable_fst (measurable_pi_apply (coord k)),
        Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (coord k)]
      exact prod_joint_marginal_fst_cr 2 2 (by norm_num)
    have hint_map : Integrable (fun z : ℝ ↦ ‖(1 / 2 : ℝ) * z‖ ^ 2)
        (P.map (fun ω : Ω ↦ (ω (coord k)).1)) := by
      rw [hmap_k]
      exact TauCeti.Probability.integrable_rademacherMeasure _
    exact (integrable_map_measure hcont_sq.aestronglyMeasurable
      (measurable_fst.comp (measurable_pi_apply (coord k))).aemeasurable).1 hint_map
  have hV_mean : ∀ k : Fin 6, ∫ ω, V k ω ∂P = 0 := fun k ↦ by
    have hcont : Continuous (fun z : ℝ ↦ (1 / 2 : ℝ) * z) := continuous_const.mul continuous_id
    have hm_k : Measurable (fun ω : Ω ↦ (ω (coord k)).1) :=
      measurable_fst.comp (measurable_pi_apply (coord k))
    have hmap_k : P.map (fun ω : Ω ↦ (ω (coord k)).1) = TauCeti.Probability.rademacherMeasure := by
      have heq : (fun ω : Ω ↦ (ω (coord k)).1) = Prod.fst ∘ (fun ω : Ω ↦ ω (coord k)) := rfl
      rw [heq, ← Measure.map_map measurable_fst (measurable_pi_apply (coord k)),
        Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (coord k)]
      exact prod_joint_marginal_fst_cr 2 2 (by norm_num)
    change ∫ ω, (fun z : ℝ ↦ (1 / 2 : ℝ) * z) ((ω (coord k)).1) ∂P = 0
    rw [← integral_map hm_k.aemeasurable hcont.aestronglyMeasurable, hmap_k,
      integral_const_mul, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]
  have hV_sq : ∀ k : Fin 6, ∫ ω, V k ω ^ 2 ∂P = 1 / 4 := fun k ↦ by
    have hcont : Continuous (fun z : ℝ ↦ (1 / 4 : ℝ) * z ^ 2) :=
      continuous_const.mul (continuous_pow 2)
    have hm_k : Measurable (fun ω : Ω ↦ (ω (coord k)).1) :=
      measurable_fst.comp (measurable_pi_apply (coord k))
    have hmap_k : P.map (fun ω : Ω ↦ (ω (coord k)).1) = TauCeti.Probability.rademacherMeasure := by
      have heq : (fun ω : Ω ↦ (ω (coord k)).1) = Prod.fst ∘ (fun ω : Ω ↦ ω (coord k)) := rfl
      rw [heq, ← Measure.map_map measurable_fst (measurable_pi_apply (coord k)),
        Measure.infinitePi_map_eval (hμ := hμIdx) μIdx (coord k)]
      exact prod_joint_marginal_fst_cr 2 2 (by norm_num)
    have hpt : (fun ω ↦ V k ω ^ 2) = fun ω ↦ (1 / 4 : ℝ) * (ω (coord k)).1 ^ 2 := by
      ext ω; dsimp only [V]; ring
    rw [hpt, ← integral_map hm_k.aemeasurable hcont.aestronglyMeasurable, hmap_k,
      integral_const_mul, TauCeti.Probability.integral_pow_rademacherMeasure 2]
    norm_num
  have hV_orth : ∀ k l : Fin 6, k ≠ l → ∫ ω, V k ω * V l ω ∂P = 0 := by
    intro k l hkl
    have hind_all : iIndepFun (fun idx (ω : Ω) ↦ (ω idx).1) P :=
      @iIndepFun_infinitePi _ _ _ _ _ μIdx hμIdx _ (fun _ ↦ measurable_fst)
    have hind_coord : IndepFun (fun ω : Ω ↦ (ω (coord k)).1)
        (fun ω : Ω ↦ (ω (coord l)).1) P :=
      hind_all.indepFun (hcoord_inj.ne hkl)
    have hV_comp : ∀ m : Fin 6,
        V m = (fun z : ℝ ↦ (1 / 2 : ℝ) * z) ∘ (fun ω : Ω ↦ (ω (coord m)).1) := fun _ ↦ rfl
    have hind_V : IndepFun (V k) (V l) P := by
      rw [hV_comp k, hV_comp l]
      have hm : Measurable (fun z : ℝ ↦ (1 / 2 : ℝ) * z) :=
        (continuous_const.mul continuous_id).measurable
      exact hind_coord.comp hm hm
    change ∫ ω, (V k * V l) ω ∂P = 0
    rw [hind_V.integral_mul_eq_mul_integral (hV_mem k).aestronglyMeasurable
      (hV_mem l).aestronglyMeasurable, hV_mean k, hV_mean l, mul_zero]
  let idx₄ : Fin 4 → Fin 6
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 3
  have hidx_inj : Function.Injective idx₄ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> cases hab <;> rfl
  let X : Fin 4 → Ω → ℝ := fun k ↦ V (idx₄ k)
  let Y₀ : Ω → ℝ := V 4
  let Y₁ : Ω → ℝ := V 5
  have hX_mem : ∀ k : Fin 4, MemLp (X k) 2 P := fun k ↦ hV_mem _
  have hX_mean : ∀ k : Fin 4, ∫ ω, X k ω ∂P = 0 := fun k ↦ hV_mean _
  have hX_sq : ∀ k : Fin 4, ∫ ω, X k ω ^ 2 ∂P = 1 / 4 := fun k ↦ hV_sq _
  have hX_orth : ∀ k l : Fin 4, k ≠ l → ∫ ω, X k ω * X l ω ∂P = 0 := fun k l hkl ↦
    hV_orth (idx₄ k) (idx₄ l) (hidx_inj.ne hkl)
  let S₀ : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) :=
    {Sum.inl (0, 0, 0), Sum.inl (0, 0, 1), Sum.inl (0, 1, 0), Sum.inl (0, 1, 1)}
  let S₁ : Set ((ℕ × ℕ × ℕ) ⊕ ℕ) := {Sum.inl (1, 0, 0), Sum.inl (1, 1, 0)}
  have hS_disj : Disjoint S₀ S₁ := by
    rw [Set.disjoint_iff]
    intro x ⟨hx0, hx1⟩
    simp only [S₀, S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 hx1
    rcases hx0 with rfl | rfl | rfl | rfl <;> rcases hx1 with h | h <;> cases h
  have hX_m : ∀ k : Fin 4, Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S₀]
      (X k) := by
    intro k
    let retZ : ℝ ⊕ Finset ℕ → ℝ := Sum.elim (fun z ↦ (1 / 2 : ℝ) * z) (fun _ ↦ 0)
    have hretZ : Measurable retZ :=
      (continuous_const.mul continuous_id).measurable.sumElim measurable_const
    have hmem : coord (idx₄ k) ∈ S₀ := by fin_cases k <;> simp [idx₄, coord, S₀]
    have hcomp : X k = retZ ∘ pgcCrJointSource Z J (coord (idx₄ k)) := by
      ext ω
      fin_cases k <;> simp [X, idx₄, V, retZ, coord, Z]
    rw [hcomp]
    exact hretZ.comp (TauCeti.Probability.measurable_blockSigma_of_mem hmem)
  have hY₀_m : Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S₁] Y₀ := by
    let retZ : ℝ ⊕ Finset ℕ → ℝ := Sum.elim (fun z ↦ (1 / 2 : ℝ) * z) (fun _ ↦ 0)
    have hretZ : Measurable retZ :=
      (continuous_const.mul continuous_id).measurable.sumElim measurable_const
    have hcomp : Y₀ = retZ ∘ pgcCrJointSource Z J (Sum.inl (1, 0, 0)) := by
      ext ω; simp [Y₀, V, coord, retZ, Z]
    rw [hcomp]
    exact hretZ.comp (TauCeti.Probability.measurable_blockSigma_of_mem (by simp [S₁]))
  have hY₁_m : Measurable[TauCeti.Probability.blockSigma (pgcCrJointSource Z J) S₁] Y₁ := by
    let retZ : ℝ ⊕ Finset ℕ → ℝ := Sum.elim (fun z ↦ (1 / 2 : ℝ) * z) (fun _ ↦ 0)
    have hretZ : Measurable retZ :=
      (continuous_const.mul continuous_id).measurable.sumElim measurable_const
    have hcomp : Y₁ = retZ ∘ pgcCrJointSource Z J (Sum.inl (1, 1, 0)) := by
      ext ω; simp [Y₁, V, coord, retZ, Z]
    rw [hcomp]
    exact hretZ.comp (TauCeti.Probability.measurable_blockSigma_of_mem (by simp [S₁]))
  have hst00 : st 0 0 = 1 := by simp [st, pgcCrEvalStep_def, pgcSlot_def]
  have hst01 : st 0 1 = 0 := by simp [st, pgcCrEvalStep_def, pgcSlot_def]
  have hst10 : st 1 0 = 1 := by simp [st, pgcCrEvalStep_def, pgcSlot_def]
  have hst11 : st 1 1 = 0 := by simp [st, pgcCrEvalStep_def, pgcSlot_def]
  let U : Ω → ℝ := fun ω ↦ (1 / 4 : ℝ) * (X 0 ω + X 1 ω + X 2 ω + X 3 ω)
  have hβ₁0 : ∀ ω, β₁ 0 ω = e₀ := fun ω ↦ pgcCrTraj_zero 2 0 2 (1 / 2 : ℝ) e₀ G₁ Z J ω
  have hβ₁1 : ∀ ω, β₁ 1 ω = (1 / 2 - (1 / 2 : ℝ) * U ω) • e₀ := fun ω ↦ by
    have h := pgcCrTraj_two_zero_two_one_eq_cr (1 / 2 : ℝ) e₀ gradF₁ Z J (hJ_eq_range 0) ω
    dsimp only at h
    dsimp only [β₁, G₁]
    rw [h, show e₀ - (1 / 2 * (1 + 1 / 4 * (1 / 2 * Z 0 0 0 ω + 1 / 2 * Z 0 0 1 ω +
        1 / 2 * Z 0 1 0 ω + 1 / 2 * Z 0 1 1 ω))) • gradF₁ e₀ =
      (1 - 1 / 2 * (1 + 1 / 4 * (1 / 2 * Z 0 0 0 ω + 1 / 2 * Z 0 0 1 ω +
        1 / 2 * Z 0 1 0 ω + 1 / 2 * Z 0 1 1 ω))) • e₀ by simp only [gradF₁, id_eq]; module]
    simp only [X, idx₄, V, coord, U, Z]
    congr 1
    ring
  have hβ₂0 : ∀ ω, β₂ 0 ω = 0 := fun ω ↦ pgcCrTraj_zero 2 0 2 (1 / 10 : ℝ) 0 G₂ Z J ω
  have hβ₂1 : ∀ ω, β₂ 1 ω = (-(1 / 10 : ℝ) - (1 / 10 : ℝ) * U ω) • e₀ := fun ω ↦ by
    have h := pgcCrTraj_two_zero_two_one_eq_cr (1 / 10 : ℝ) 0 gradF₂ Z J (hJ_eq_range 0) ω
    dsimp only at h
    dsimp only [β₂, G₂]
    rw [h]
    have hg0 : gradF₂ 0 = e₀ := by simp [gradF₂]
    rw [hg0, zero_sub, ← neg_smul]
    simp only [X, idx₄, V, coord, U]
    congr 1
    ring
  have hgrad₂1 : ∀ ω, gradF₂ (β₂ 1 ω) = (11 / 10 + (1 / 10 : ℝ) * U ω) • e₀ := fun ω ↦ by
    dsimp only [gradF₂]
    rw [hβ₂1 ω]
    module
  have haffine_eval :
      ∀ (cA : ℝ) (wA : Fin 4 → ℝ) (cB : ℝ) (wB : Fin 4 → ℝ),
        ∫ ω, ((cA + ∑ k : Fin 4, wA k * X k ω) +
          (cB + ∑ k : Fin 4, wB k * X k ω) * Y₀ ω +
          (cB + ∑ k : Fin 4, wB k * X k ω) * Y₁ ω) ^ 2 ∂P =
          (cA ^ 2 + (∑ k : Fin 4, wA k ^ 2) / 4) +
            (1 / 2 : ℝ) * (cB ^ 2 + (∑ k : Fin 4, wB k ^ 2) / 4) := by
    intro cA wA cB wB
    let A : Ω → ℝ := fun ω ↦ cA + ∑ k : Fin 4, wA k * X k ω
    let B : Ω → ℝ := fun ω ↦ cB + ∑ k : Fin 4, wB k * X k ω
    have hA_mem := memLp_affine_four_cr hX_mem cA wA
    have hB_mem := memLp_affine_four_cr hX_mem cB wB
    have hA_m := measurable_affine_four_cr hX_m cA wA
    have hB_m := measurable_affine_four_cr hX_m cB wB
    have hind : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (Y₀ ω, Y₁ ω)) P :=
      indepFun_of_disjoint_blockSigma hJoint_indep hW_meas hS_disj (hA_m.prodMk hB_m)
        (hY₀_m.prodMk hY₁_m)
    have hmain := integral_sq_add_mul_two_indep_cr hA_mem hB_mem (hV_mem 4) (hV_mem 5)
      (hV_mean 4) (hV_mean 5) (hV_sq 4) (hV_sq 5) (hV_orth 4 5 (by decide)) hind
    have hA_sq := (integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth cA wA).2
    have hB_sq := (integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth cB wB).2
    rw [hmain, hA_sq, hB_sq]
  have hpartA_gm : ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, (g₁ i r ω - m₁ i r ω)‖ ^ 2 ∂P =
    81 / 128 := by
    have hpt :
        (fun ω ↦ ‖∑ i ∈ range 2, ∑ r ∈ range 2, (g₁ i r ω - m₁ i r ω)‖ ^ 2) =
          fun ω ↦ ((0 + ∑ k : Fin 4, (![0, 1, 0, 1] : Fin 4 → ℝ) k * X k ω) +
            (1 / 2 + ∑ k : Fin 4, (![-1 / 8, -1 / 8, -1 / 8, -1 / 8] : Fin 4 → ℝ) k * X k ω) *
              Y₀ ω +
            (1 / 2 + ∑ k : Fin 4, (![-1 / 8, -1 / 8, -1 / 8, -1 / 8] : Fin 4 → ℝ) k * X k ω) *
              Y₁ ω) ^ 2 := by
      ext ω
      simp only [sum_range_succ, sum_range_zero, zero_add, g₁, m₁, hst00, hst01, hst10, hst11,
        G₁, gradF₁, id_eq, hβ₁0, hβ₁1, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hvec :
          ((1 + (1 / 2 : ℝ) * Z 1 0 0 ω) • ((1 / 2 - (1 / 2 : ℝ) * U ω) • e₀) -
              (1 / 2 - (1 / 2 : ℝ) * U ω) • e₀ +
            ((1 + (1 / 2 : ℝ) * Z 0 0 1 ω) • e₀ - e₀)) +
            ((1 + (1 / 2 : ℝ) * Z 1 1 0 ω) • ((1 / 2 - (1 / 2 : ℝ) * U ω) • e₀) -
              (1 / 2 - (1 / 2 : ℝ) * U ω) • e₀ +
            ((1 + (1 / 2 : ℝ) * Z 0 1 1 ω) • e₀ - e₀)) =
          ((X 1 ω + X 3 ω) + (1 / 2 - (1 / 2 : ℝ) * U ω) * Y₀ ω +
            (1 / 2 - (1 / 2 : ℝ) * U ω) * Y₁ ω) • e₀ := by
        rw [show (1 + (1 / 2 : ℝ) * Z 0 0 1 ω) • e₀ - e₀ = ((1 / 2 : ℝ) * Z 0 0 1 ω) • e₀ by
            module,
          show (1 + (1 / 2 : ℝ) * Z 0 1 1 ω) • e₀ - e₀ = ((1 / 2 : ℝ) * Z 0 1 1 ω) • e₀ by
            module]
        simp only [X, Y₀, Y₁, idx₄, V, coord, Z, smul_smul, ← sub_smul, ← add_smul]
        congr 1
        ring
      rw [hvec, hnorm_smul_e₀]
      simp only [U]
      ring
    rw [hpt, haffine_eval]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hpartA_g : ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, g₁ i r ω‖ ^ 2 ∂P = 1209 / 128 := by
    have hpt :
        (fun ω ↦ ‖∑ i ∈ range 2, ∑ r ∈ range 2, g₁ i r ω‖ ^ 2) =
          fun ω ↦ ((3 + ∑ k : Fin 4, (![-1 / 4, 3 / 4, -1 / 4, 3 / 4] : Fin 4 → ℝ) k * X k ω) +
            (1 / 2 + ∑ k : Fin 4, (![-1 / 8, -1 / 8, -1 / 8, -1 / 8] : Fin 4 → ℝ) k * X k ω) *
              Y₀ ω +
            (1 / 2 + ∑ k : Fin 4, (![-1 / 8, -1 / 8, -1 / 8, -1 / 8] : Fin 4 → ℝ) k * X k ω) *
              Y₁ ω) ^ 2 := by
      ext ω
      simp only [sum_range_succ, sum_range_zero, zero_add, g₁, hst00, hst01, hst10, hst11,
        G₁, gradF₁, id_eq, hβ₁0, hβ₁1, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hvec :
          ((1 + (1 / 2 : ℝ) * Z 1 0 0 ω) • ((1 / 2 - (1 / 2 : ℝ) * U ω) • e₀) +
            (1 + (1 / 2 : ℝ) * Z 0 0 1 ω) • e₀) +
            ((1 + (1 / 2 : ℝ) * Z 1 1 0 ω) • ((1 / 2 - (1 / 2 : ℝ) * U ω) • e₀) +
            (1 + (1 / 2 : ℝ) * Z 0 1 1 ω) • e₀) =
          ((3 - U ω + X 1 ω + X 3 ω) + (1 / 2 - (1 / 2 : ℝ) * U ω) * Y₀ ω +
            (1 / 2 - (1 / 2 : ℝ) * U ω) * Y₁ ω) • e₀ := by
        simp only [X, Y₀, Y₁, idx₄, V, coord, Z, smul_smul, ← add_smul]
        congr 1
        ring
      rw [hvec, hnorm_smul_e₀]
      simp only [U]
      ring
    rw [hpt, haffine_eval]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hpartA_m : ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, m₁ i r ω‖ ^ 2 ∂P = 145 / 16 := by
    have hpt :
        (fun ω ↦ ‖∑ i ∈ range 2, ∑ r ∈ range 2, m₁ i r ω‖ ^ 2) =
          fun ω ↦ (3 + ∑ k : Fin 4, (![-1 / 4, -1 / 4, -1 / 4, -1 / 4] : Fin 4 → ℝ) k * X k ω) ^
            2 := by
      ext ω
      simp only [sum_range_succ, sum_range_zero, zero_add, m₁, hst00, hst01, hst10, hst11,
        gradF₁, id_eq, hβ₁0, hβ₁1, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have hvec :
          ((1 / 2 - (1 / 2 : ℝ) * U ω) • e₀ + e₀) +
            ((1 / 2 - (1 / 2 : ℝ) * U ω) • e₀ + e₀) = (3 - U ω) • e₀ := by
        module
      rw [hvec, hnorm_smul_e₀]
      simp only [U]
      ring
    rw [hpt, (integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth
      3 ![-1 / 4, -1 / 4, -1 / 4, -1 / 4]).2]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hpartA_diff :
      (∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, g₁ i r ω‖ ^ 2 ∂P) -
        ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, m₁ i r ω‖ ^ 2 ∂P = 49 / 128 := by
    rw [hpartA_g, hpartA_m]
    norm_num
  have hpartB_g :
      ∫ ω, ‖∑ i ∈ range 2, ∑ r ∈ range 2, G₂ i (β₂ (st i r) ω) (Z (st i r) i r ω)‖ ^ 2 ∂P =
        60153 / 3200 := by
    have hpt :
        (fun ω ↦ ‖∑ i ∈ range 2, ∑ r ∈ range 2, G₂ i (β₂ (st i r) ω) (Z (st i r) i r ω)‖ ^ 2) =
          fun ω ↦ ((21 / 5 + ∑ k : Fin 4, (![1 / 20, 21 / 20, 1 / 20, 21 / 20] : Fin 4 → ℝ) k *
              X k ω) +
            (11 / 10 + ∑ k : Fin 4, (![1 / 40, 1 / 40, 1 / 40, 1 / 40] : Fin 4 → ℝ) k * X k ω) *
              Y₀ ω +
            (11 / 10 + ∑ k : Fin 4, (![1 / 40, 1 / 40, 1 / 40, 1 / 40] : Fin 4 → ℝ) k * X k ω) *
              Y₁ ω) ^ 2 := by
      ext ω
      simp only [sum_range_succ, sum_range_zero, zero_add, hst00, hst01, hst10, hst11,
        G₂, hβ₂0, hgrad₂1, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hg0 : gradF₂ 0 = e₀ := by simp [gradF₂]
      rw [hg0]
      have hvec :
          ((1 + (1 / 2 : ℝ) * Z 1 0 0 ω) • ((11 / 10 + (1 / 10 : ℝ) * U ω) • e₀) +
            (1 + (1 / 2 : ℝ) * Z 0 0 1 ω) • e₀) +
            ((1 + (1 / 2 : ℝ) * Z 1 1 0 ω) • ((11 / 10 + (1 / 10 : ℝ) * U ω) • e₀) +
            (1 + (1 / 2 : ℝ) * Z 0 1 1 ω) • e₀) =
          ((21 / 5 + (1 / 5 : ℝ) * U ω + X 1 ω + X 3 ω) +
            (11 / 10 + (1 / 10 : ℝ) * U ω) * Y₀ ω +
            (11 / 10 + (1 / 10 : ℝ) * U ω) * Y₁ ω) • e₀ := by
        simp only [X, Y₀, Y₁, idx₄, V, coord, Z, smul_smul, ← add_smul]
        congr 1
        ring
      rw [hvec, hnorm_smul_e₀]
      simp only [U]
      ring
    rw [hpt, haffine_eval]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hpartB_m1 : ∫ ω, ‖gradF₂ (β₂ 1 ω)‖ ^ 2 ∂P = 1937 / 1600 := by
    have hpt : (fun ω ↦ ‖gradF₂ (β₂ 1 ω)‖ ^ 2) = fun ω ↦
        (11 / 10 + ∑ k : Fin 4, (![1 / 40, 1 / 40, 1 / 40, 1 / 40] : Fin 4 → ℝ) k * X k ω) ^ 2 := by
      ext ω
      rw [hgrad₂1 ω, hnorm_smul_e₀]
      simp only [U, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hpt, (integral_sq_sum_four_of_orth hX_mem hX_mean hX_sq hX_orth
      (11 / 10) ![1 / 40, 1 / 40, 1 / 40, 1 / 40]).2]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hpartB_m0 : ∫ ω, ‖gradF₂ (β₂ 0 ω)‖ ^ 2 ∂P = 1 := by
    have hpt : (fun ω ↦ ‖gradF₂ (β₂ 0 ω)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω
      simp [gradF₂, hβ₂0, hnorm_e₀]
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hpartB_rhs :
      ((2 * 2 : ℕ) + (1 / 4 : ℝ)) * ∑ i ∈ range 2, ∑ r ∈ range 2,
        ∫ ω, ‖gradF₂ (β₂ (st i r) ω)‖ ^ 2 ∂P = 60129 / 3200 := by
    simp only [sum_range_succ, sum_range_zero, zero_add, hst00, hst01, hst10, hst11, hpartB_m1,
      hpartB_m0]
    norm_num
  refine ⟨hconv₁, hsmooth₁, hmin₁, hG₁_sm, hG₁_memLp, hG₁_mean, hG₁_var, hZ_meas, hZ_map,
    hJ_meas, hJ_map, hJoint_indep, hpartA_gm, hpartA_diff, ?_, hsmooth₂, hG₂_sm, hG₂_memLp,
    hG₂_mean, hG₂_var, hpartB_g, hpartB_rhs, ?_⟩
  · rw [hpartA_gm, hpartA_diff]
    norm_num
  · rw [hpartB_g, hpartB_rhs]
    norm_num

end Papers.arxiv_2607_20739
