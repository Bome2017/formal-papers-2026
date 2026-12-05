module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00151.POMDPBeliefMDP

import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Coding

/-!
# Finite-Horizon Bayesian Filtering Shift Recursion (Section 4.5 Helper)

Formalizes finite-tuple shift lemmas (`fin_tail_snoc`, `fin_init_cons`, `fin_snoc_apply_zero`),
one-step head conditioning for open-loop state-observation and filter kernels
(`openLoopStateObsKernel_cons`, `openLoopLastKernel_cons`, `filterKernel_cons_ae`), and the
iterated Bayesian predictor prior `fwdPriorFin` with the almost-sure filter shift identity
`filterKernel_shift_ae` supporting Section 4.5 of `arXiv:2601.00151v1`, under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2601.00151».openLoopStateObsKernel_succ_eval`,
  `Papers.«arxiv-2601.00151».openLoopStateObsKernel_cons`,
  `Papers.«arxiv-2601.00151».openLoopLastKernel_cons`,
  `Papers.«arxiv-2601.00151».filterKernel_cons_ae`: first-step Bayesian conditioning identities.
- `Papers.«arxiv-2601.00151».fwdPriorFin`,
  `Papers.«arxiv-2601.00151».filterKernel_shift_ae`: iterated forward prior and shifted filter
  posterior identity.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.5.

## Formalization notes

None in this module; see `Papers/arxiv-2601.00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

section FilterShift

/-- Tail commutes with `Fin.snoc` on nonempty `Fin (n + 1)` tuples. -/
theorem fin_tail_snoc {α : Type*} {n : ℕ} (p : Fin (n + 1) → α) (x : α) :
    Fin.tail (Fin.snoc (α := fun _ ↦ α) p x) = Fin.snoc (α := fun _ ↦ α) (Fin.tail p) x := by
  ext i
  cases i using Fin.lastCases with
  | last => simp [Fin.tail, Fin.succ_last]
  | cast j => simp only [Fin.tail, Fin.snoc_castSucc, ← Fin.castSucc_succ]

/-- `Fin.init` commutes with `Fin.cons` on nonempty `Fin (n + 1)` tuples. -/
theorem fin_init_cons {α : Type*} {n : ℕ} (x₀ : α) (p : Fin (n + 1) → α) :
    Fin.init (Fin.cons (α := fun _ ↦ α) x₀ p) = Fin.cons (α := fun _ ↦ α) x₀ (Fin.init p) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [Fin.init]
  | succ j => simp [Fin.init, Fin.cons_succ]

/-- Zero-th coordinate of `Fin.snoc p x` agrees with `p 0`. -/
theorem fin_snoc_apply_zero {α : Type*} {n : ℕ} (p : Fin (n + 1) → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) p x 0 = p 0 := by
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

/-- Measurability of `Fin.tail` composed with a measurable family. -/
theorem measurable_fin_tail {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    {f : α → Fin (n + 1) → β} (hf : Measurable f) : Measurable (fun a ↦ Fin.tail (f a)) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp hf

/-- Measurability of `Fin.cons` composed with measurable head and tail maps. -/
theorem measurable_fin_cons {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    {g : α → β} (hg : Measurable g) {f : α → Fin n → β} (hf : Measurable f) :
    Measurable (fun a ↦ Fin.cons (α := fun _ ↦ β) (g a) (f a)) :=
  measurable_pi_iff.mpr fun i ↦ Fin.cases hg (fun j ↦ (measurable_pi_apply j).comp hf) i

/-- Pointwise recursive expansion of `openLoopStateObsKernel P (k + 1) (μ, u)`. -/
theorem openLoopStateObsKernel_succ_eval {X Y U : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (P : POMDP X Y U) (k : ℕ)
    (μ : ProbabilityMeasure X) (u : Fin (k + 1) → U) :
    openLoopStateObsKernel P (k + 1) (μ, u) =
      (openLoopStateObsKernel P k (μ, Fin.init u) ⊗ₘ
        ((stateObsStepKernel P).comap
          (fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) ↦
            (p.1 (Fin.last k), u (Fin.last k))) (by fun_prop))).map
        fun q ↦
          (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1, Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2.2) := by
  have hm_snoc : Measurable fun q : ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) × (X × Y) ↦
      (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1, Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2.2) :=
    (measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
      (measurable_fin_snoc (by fun_prop) (by fun_prop))
  let hm_prev : Measurable (fun p : ProbabilityMeasure X × (Fin (k + 1) → U) ↦
      (p.1, Fin.init p.2)) :=
    measurable_fst.prodMk
      ((measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply i.castSucc).comp measurable_snd)
  let prev := (openLoopStateObsKernel P k).comap
    (fun p : ProbabilityMeasure X × (Fin (k + 1) → U) ↦ (p.1, Fin.init p.2)) hm_prev
  have : IsMarkovKernel prev := Kernel.IsMarkovKernel.comap _ hm_prev
  let step := (stateObsStepKernel P).comap
    (fun q : (ProbabilityMeasure X × (Fin (k + 1) → U)) ×
      ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) ↦ (q.2.1 (Fin.last k), q.1.2 (Fin.last k)))
    (by fun_prop)
  have hcomp_eval : (prev ⊗ₖ step) (μ, u) =
      openLoopStateObsKernel P k (μ, Fin.init u) ⊗ₘ
        ((stateObsStepKernel P).comap
          (fun p : (Fin (k + 1) → X) × (Fin (k + 1) → Y) ↦
            (p.1 (Fin.last k), u (Fin.last k))) (by fun_prop)) := by
    ext B hB
    rw [Kernel.compProd_apply hB, Measure.compProd_apply hB]
    dsimp only [prev, step]
    rw [Kernel.comap_apply]
    refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [Kernel.comap_apply, Kernel.comap_apply]
  have heq : openLoopStateObsKernel P (k + 1) = (prev ⊗ₖ step).map
      fun q ↦ (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1, Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2.2) :=
    openLoopStateObsKernel_succ P k
  rw [heq, Kernel.map_apply _ hm_snoc, hcomp_eval]

/-- Disintegration of `openLoopStateObsKernel P (k + 1)` across the initial observation `y₀` and
Bayesian predictor update `predictorUpdateMap P μ y₀ u₀`. -/
theorem openLoopStateObsKernel_cons {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (k : ℕ) (μ : ProbabilityMeasure X)
    (u₀ : U) (u_tail : Fin k → U) :
    (openLoopStateObsKernel P (k + 1) (μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail)).map
        (fun q ↦ (q.2 0, (Fin.tail q.1, Fin.tail q.2))) =
      (P.O ∘ₘ (μ : Measure X)) ⊗ₘ
        ((openLoopStateObsKernel P k).comap
          (fun y₀ ↦ (predictorUpdateMap P μ y₀ u₀, u_tail))
          (((measurable_predictorUpdateMap P).comp
            (measurable_const.prodMk (measurable_id.prodMk measurable_const))).prodMk
            measurable_const)) := by
  induction k with
  | zero =>
    let u : Fin 1 → U := Fin.cons (α := fun _ ↦ U) u₀ u_tail
    let mapFn : (Fin 2 → X) × (Fin 2 → Y) → Y × ((Fin 1 → X) × (Fin 1 → Y)) :=
      fun q ↦ (q.2 0, (Fin.tail q.1, Fin.tail q.2))
    let snocFn : ((Fin 1 → X) × (Fin 1 → Y)) × (X × Y) → (Fin 2 → X) × (Fin 2 → Y) :=
      fun q ↦ (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1, Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2.2)
    let constFn : X × Y → (Fin 1 → X) × (Fin 1 → Y) :=
      fun p ↦ (fun _ : Fin 1 ↦ p.1, fun _ : Fin 1 ↦ p.2)
    have hm_map : Measurable mapFn :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk
        ((measurable_fin_tail measurable_fst).prodMk (measurable_fin_tail measurable_snd))
    have hm_snoc : Measurable snocFn :=
      (measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
        (measurable_fin_snoc (by fun_prop) (by fun_prop))
    have hm_0 : Measurable constFn := by fun_prop
    let initXU : Kernel (ProbabilityMeasure X × U) (X × U) :=
      (TauCeti.Probability.samplingKernel X).comap Prod.fst measurable_fst ×ₖ
        Kernel.deterministic Prod.snd measurable_snd
    let κ_pred : Kernel (ProbabilityMeasure X × U) (Y × X) :=
      (P.O.comap Prod.fst measurable_fst ×ₖ P.T) ∘ₖ initXU
    have hκ_pred_fst : (κ_pred (μ, u₀)).fst = P.O ∘ₘ (μ : Measure X) := by
      ext A hA
      rw [Measure.fst_apply hA]
      dsimp only [κ_pred]
      rw [Kernel.comp_apply' _ _ _ (measurable_fst hA)]
      have hinit : initXU (μ, u₀) = (μ : Measure X).prod (Measure.dirac u₀) := by
        ext S hS
        simp [initXU, Kernel.prod_apply, Kernel.comap_apply,
          TauCeti.Probability.samplingKernel_apply, Kernel.deterministic_apply]
      rw [hinit, lintegral_prod _ (Kernel.measurable_coe _ (measurable_fst hA)).aemeasurable]
      have hrow : ∀ x : X, ∫⁻ v : U,
          ((P.O.comap Prod.fst measurable_fst ×ₖ P.T) (x, v)) (Prod.fst ⁻¹' A) ∂Measure.dirac u₀ =
          P.O x A := fun x ↦ by
        have hm_dir : Measurable fun v : U ↦
            ((P.O.comap Prod.fst measurable_fst ×ₖ P.T) (x, v)) (Prod.fst ⁻¹' A) :=
          (Kernel.measurable_coe _ (measurable_fst hA)).comp measurable_prodMk_left
        rw [lintegral_dirac' (f := fun v ↦
            ((P.O.comap Prod.fst measurable_fst ×ₖ P.T) (x, v)) (Prod.fst ⁻¹' A)) u₀ hm_dir,
          Kernel.prod_apply, Kernel.comap_apply, ← Set.prod_univ,
          Measure.prod_prod, measure_univ, mul_one]
      simp_rw [hrow, Measure.bind_apply hA P.O.aemeasurable]
    have hae1 := Kernel.condKernel_apply_eq_condKernel κ_pred (μ, u₀)
    change (fun y₀ ↦ κ_pred.condKernel ((μ, u₀), y₀)) =ᵐ[(κ_pred (μ, u₀)).fst]
      ⇑(κ_pred (μ, u₀)).condKernel at hae1
    rw [hκ_pred_fst] at hae1
    have hdis := Measure.disintegrate (ρ := κ_pred (μ, u₀)) ((κ_pred (μ, u₀)).condKernel)
    rw [hκ_pred_fst] at hdis
    ext B hB
    rw [Measure.map_apply hm_map hB, openLoopStateObsKernel_succ_eval,
      Measure.map_apply hm_snoc (hm_map hB), Measure.compProd_apply (hm_snoc (hm_map hB))]
    have hprev : openLoopStateObsKernel P 0 (μ, Fin.init u) =
        ((μ : Measure X) ⊗ₘ P.O).map constFn := by
      rw [openLoopStateObsKernel_zero, Kernel.map_apply _ hm_0]
      congr 1
      ext S hS
      rw [Kernel.comp_apply' _ _ _ hS, Kernel.comap_apply,
        TauCeti.Probability.samplingKernel_apply, Measure.compProd_apply hS]
      refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [Kernel.id_prod_apply' P.O x hS]
    let step₀ := (stateObsStepKernel P).comap
      (fun p : (Fin 1 → X) × (Fin 1 → Y) ↦ (p.1 (Fin.last 0), u (Fin.last 0))) (by fun_prop)
    have hmeas_int0 : Measurable fun a : X × Y ↦
        step₀ (constFn a) (Prod.mk (constFn a) ⁻¹' (snocFn ⁻¹' (mapFn ⁻¹' B))) :=
      (Kernel.measurable_kernel_prodMk_left (hm_snoc (hm_map hB))).comp hm_0
    change ∫⁻ p, step₀ p (Prod.mk p ⁻¹' (snocFn ⁻¹' (mapFn ⁻¹' B)))
        ∂(openLoopStateObsKernel P 0 (μ, Fin.init u)) = _
    rw [hprev, lintegral_map (Kernel.measurable_kernel_prodMk_left (hm_snoc (hm_map hB))) hm_0,
      Measure.lintegral_compProd hmeas_int0]
    have hLHS_eq : ∀ x₀ y₀, step₀ (constFn (x₀, y₀))
        (Prod.mk (constFn (x₀, y₀)) ⁻¹' (snocFn ⁻¹' (mapFn ⁻¹' B))) =
        ∫⁻ x₁, P.O x₁ {y₁ | (y₀, constFn (x₁, y₁)) ∈ B} ∂(P.T (x₀, u₀)) := fun x₀ y₀ ↦ by
      dsimp only [step₀]
      rw [Kernel.comap_apply]
      have hu_last : u (Fin.last 0) = u₀ := rfl
      dsimp only [constFn]
      rw [hu_last, stateObsStepKernel_def, Kernel.comp_apply]
      have hset : Prod.mk (constFn (x₀, y₀)) ⁻¹' (snocFn ⁻¹' (mapFn ⁻¹' B)) =
          {xy : X × Y | (y₀, constFn xy) ∈ B} := by
        ext ⟨x₁, y₁⟩
        simp only [Set.mem_preimage, snocFn, mapFn, constFn]
        have hsn_x : Fin.tail (Fin.snoc (α := fun _ ↦ X) (fun _ : Fin 1 ↦ x₀) x₁) =
            fun _ : Fin 1 ↦ x₁ := by
          ext i; fin_cases i
          change Fin.snoc (α := fun _ ↦ X) (fun _ : Fin 1 ↦ x₀) x₁ (Fin.last 1) = x₁
          exact Fin.snoc_last (α := fun _ ↦ X) x₁ (fun _ ↦ x₀)
        have hsn_y : Fin.tail (Fin.snoc (α := fun _ ↦ Y) (fun _ : Fin 1 ↦ y₀) y₁) =
            fun _ : Fin 1 ↦ y₁ := by
          ext i; fin_cases i
          change Fin.snoc (α := fun _ ↦ Y) (fun _ : Fin 1 ↦ y₀) y₁ (Fin.last 1) = y₁
          exact Fin.snoc_last (α := fun _ ↦ Y) y₁ (fun _ ↦ y₀)
        have hsn_0 : Fin.snoc (α := fun _ ↦ Y) (fun _ : Fin 1 ↦ y₀) y₁ 0 = y₀ :=
          fin_snoc_apply_zero _ _
        simp [hsn_x, hsn_y, hsn_0]
      rw [hset]
      change (⇑(Kernel.id ×ₖ P.O) ∘ₘ P.T (x₀, u₀)) ((fun a ↦ (y₀, constFn a)) ⁻¹' B) = _
      rw [Measure.bind_apply ((measurable_const.prodMk hm_0) hB)
        (Kernel.id ×ₖ P.O).aemeasurable]
      refine lintegral_congr_ae (.of_forall fun x₁ ↦ ?_)
      dsimp only
      rw [Kernel.id_prod_apply' P.O x₁ ((measurable_const.prodMk hm_0) hB)]
      rfl
    simp_rw [hLHS_eq]
    have hg_val (y₀ : Y) (x₁ : X) :
        P.O x₁ {y₁ | (y₀, constFn (x₁, y₁)) ∈ B} =
          ∫⁻ y₁, B.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (y₀, constFn (x₁, y₁)) ∂(P.O x₁) := by
      have hm_s : MeasurableSet {y₁ : Y | (y₀, constFn (x₁, y₁)) ∈ B} :=
        hB.preimage (measurable_const.prodMk (hm_0.comp measurable_prodMk_left))
      rw [← lintegral_indicator_one hm_s]
      rfl
    let F : Y × X → ℝ≥0∞ := fun q ↦
      ∫⁻ y₁, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1, constFn (q.2, y₁)) ∂(P.O q.2)
    have hF_m : Measurable F := by
      have hm_ind : Measurable (fun p : (Y × X) × Y ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (p.1.1, constFn (p.1.2, p.2))) :=
        (measurable_const.indicator hB).comp
          ((measurable_fst.comp measurable_fst).prodMk (hm_0.comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      exact hm_ind.lintegral_kernel_prod_right' (κ := P.O.comap Prod.snd measurable_snd)
    have hinner_eq (x₀ : X) :
        (∫⁻ y₀, ∫⁻ x₁, P.O x₁ {y₁ | (y₀, constFn (x₁, y₁)) ∈ B}
          ∂(P.T (x₀, u₀)) ∂(P.O x₀)) =
        ∫⁻ q : Y × X, F q ∂((P.O.comap Prod.fst measurable_fst ×ₖ P.T) (x₀, u₀)) := by
      rw [Kernel.prod_apply, Kernel.comap_apply, lintegral_prod _ hF_m.aemeasurable]
      refine lintegral_congr_ae (.of_forall fun y₀ ↦ lintegral_congr_ae (.of_forall fun x₁ ↦ ?_))
      exact hg_val y₀ x₁
    simp_rw [hinner_eq]
    have hκ_eq : ∫⁻ x₀, ∫⁻ q : Y × X, F q ∂((P.O.comap Prod.fst measurable_fst ×ₖ P.T) (x₀, u₀))
        ∂(μ : Measure X) = ∫⁻ q : Y × X, F q ∂(κ_pred (μ, u₀)) := by
      dsimp only [κ_pred]
      rw [Kernel.comp_apply, Measure.lintegral_bind (Kernel.aemeasurable _) hF_m.aemeasurable]
      have hinit : initXU (μ, u₀) = (μ : Measure X).prod (Measure.dirac u₀) := by
        ext S hS
        simp [initXU, Kernel.prod_apply, Kernel.comap_apply,
          TauCeti.Probability.samplingKernel_apply, Kernel.deterministic_apply]
      have hm_kint : Measurable fun a : X × U ↦
          ∫⁻ q : Y × X, F q ∂((P.O.comap Prod.fst measurable_fst ×ₖ P.T) a) :=
        (hF_m.comp measurable_snd).lintegral_kernel_prod_right'
      rw [hinit, lintegral_prod _ hm_kint.aemeasurable]
      refine lintegral_congr_ae (.of_forall fun x₀ ↦ ?_)
      dsimp only
      rw [lintegral_dirac' (f := fun v ↦
          ∫⁻ q : Y × X, F q ∂((P.O.comap Prod.fst measurable_fst ×ₖ P.T) (x₀, v))) u₀
        (hm_kint.comp measurable_prodMk_left)]
    rw [hκ_eq, ← hdis, Measure.lintegral_compProd hF_m]
    rw [Measure.compProd_apply hB]
    refine lintegral_congr_ae (hae1.mono fun y₀ hy₀ ↦ ?_)
    dsimp only
    rw [Kernel.comap_apply, openLoopStateObsKernel_zero, Kernel.map_apply _ hm_0,
      Measure.map_apply hm_0 (measurable_prodMk_left hB)]
    have hκp_eq : κ_pred.condKernel ((μ, u₀), y₀) = (predictorUpdateMap P μ y₀ u₀ : Measure X) := by
      rw [predictorUpdateMap_toMeasure, predictorUpdateKernel_def]
    have hm_cp : ((predictorUpdateMap P μ y₀ u₀ : Measure X) ⊗ₘ P.O) =
        (((Kernel.id ×ₖ P.O) ∘ₖ (TauCeti.Probability.samplingKernel X).comap
          (Prod.fst : ProbabilityMeasure X × (Fin 0 → U) → ProbabilityMeasure X)
          (measurable_fst : Measurable
            (Prod.fst : ProbabilityMeasure X × (Fin 0 → U) → ProbabilityMeasure X))) :
          Kernel (ProbabilityMeasure X × (Fin 0 → U)) (X × Y))
          (predictorUpdateMap P μ y₀ u₀, u_tail) := by
      ext S hS
      rw [Measure.compProd_apply hS, Kernel.comp_apply' _ _ _ hS, Kernel.comap_apply,
        TauCeti.Probability.samplingKernel_apply]
      refine lintegral_congr_ae (.of_forall fun x₁ ↦ ?_)
      dsimp only; rw [Kernel.id_prod_apply' P.O x₁ hS]
    dsimp only at hy₀
    rw [← hm_cp, ← hκp_eq, hy₀]
    rw [Measure.compProd_apply (hm_0 (measurable_prodMk_left hB))]
    refine lintegral_congr_ae (.of_forall fun x₁ ↦ ?_)
    dsimp only [F]
    rw [← hg_val y₀ x₁]
    rfl
  | succ k ih =>
    let u : Fin (k + 2) → U := Fin.cons (α := fun _ ↦ U) u₀ u_tail
    have hu_init : Fin.init u = Fin.cons (α := fun _ ↦ U) u₀ (Fin.init u_tail) :=
      fin_init_cons u₀ u_tail
    have hu_last : u (Fin.last (k + 1)) = u_tail (Fin.last k) := by
      dsimp only [u]; exact Fin.cons_last (α := fun _ ↦ U) u₀ u_tail
    have hm_map {m : ℕ} : Measurable fun q : (Fin (m + 2) → X) × (Fin (m + 2) → Y) ↦
        (q.2 0, (Fin.tail q.1, Fin.tail q.2)) :=
      ((measurable_pi_apply 0).comp measurable_snd).prodMk
        ((measurable_fin_tail measurable_fst).prodMk (measurable_fin_tail measurable_snd))
    have hm_snoc {m : ℕ} : Measurable fun q : ((Fin (m + 1) → X) × (Fin (m + 1) → Y)) ×
        (X × Y) ↦ (Fin.snoc (α := fun _ ↦ X) q.1.1 q.2.1,
          Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2.2) :=
      (measurable_fin_snoc (by fun_prop) (by fun_prop)).prodMk
        (measurable_fin_snoc (by fun_prop) (by fun_prop))
    have hm_step_out : Measurable fun q : (Y × ((Fin (k + 1) → X) × (Fin (k + 1) → Y))) ×
        (X × Y) ↦ (q.1.1, (Fin.snoc (α := fun _ ↦ X) q.1.2.1 q.2.1,
          Fin.snoc (α := fun _ ↦ Y) q.1.2.2 q.2.2)) :=
      (measurable_fst.comp measurable_fst).prodMk (hm_snoc.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    let prevKernel : Kernel (Y × ((Fin (k + 1) → X) × (Fin (k + 1) → Y))) (X × Y) :=
      (stateObsStepKernel P).comap
        (fun q : Y × ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) ↦
          (q.2.1 (Fin.last k), u_tail (Fin.last k))) (by fun_prop)
    have hLHS : (openLoopStateObsKernel P (k + 2) (μ, u)).map
        (fun q ↦ (q.2 0, (Fin.tail q.1, Fin.tail q.2))) =
        ((((openLoopStateObsKernel P (k + 1)
          (μ, Fin.cons (α := fun _ ↦ U) u₀ (Fin.init u_tail))).map
          (fun q ↦ (q.2 0, (Fin.tail q.1, Fin.tail q.2)))) ⊗ₘ prevKernel).map
          fun q ↦ (q.1.1, (Fin.snoc (α := fun _ ↦ X) q.1.2.1 q.2.1,
            Fin.snoc (α := fun _ ↦ Y) q.1.2.2 q.2.2))) := by
      ext B hB
      rw [Measure.map_apply hm_map hB, openLoopStateObsKernel_succ_eval,
        Measure.map_apply hm_snoc (hm_map hB), Measure.compProd_apply (hm_snoc (hm_map hB)),
        hu_init]
      rw [Measure.map_apply hm_step_out hB, Measure.compProd_apply (hm_step_out hB),
        lintegral_map (Kernel.measurable_kernel_prodMk_left (hm_step_out hB)) hm_map]
      refine lintegral_congr_ae (.of_forall fun q ↦ ?_)
      dsimp only [prevKernel]
      rw [Kernel.comap_apply, Kernel.comap_apply, hu_last]
      have hlast : q.1 (Fin.last (k + 1)) = (Fin.tail q.1) (Fin.last k) := rfl
      rw [hlast]
      congr 1
      ext ⟨x', y'⟩
      simp only [Set.mem_preimage, fin_snoc_apply_zero, fin_tail_snoc]
    rw [hLHS, ih (Fin.init u_tail)]
    ext B hB
    rw [Measure.map_apply hm_step_out hB, Measure.compProd_apply (hm_step_out hB),
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hm_step_out hB)),
      Measure.compProd_apply hB]
    refine lintegral_congr_ae (.of_forall fun y₀ ↦ ?_)
    dsimp only
    rw [Kernel.comap_apply, Kernel.comap_apply, openLoopStateObsKernel_succ_eval,
      Measure.map_apply hm_snoc (measurable_prodMk_left hB),
      Measure.compProd_apply (hm_snoc (measurable_prodMk_left hB))]
    refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [prevKernel]
    rw [Kernel.comap_apply, Kernel.comap_apply]
    rfl

/-- Disintegration of `openLoopLastKernel P (k + 1)` across the initial observation `y₀`. -/
theorem openLoopLastKernel_cons {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (k : ℕ) (μ : ProbabilityMeasure X)
    (u₀ : U) (u_tail : Fin k → U) :
    (openLoopLastKernel P (k + 1) (μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail)).map
        (fun p ↦ (p.1 0, (Fin.tail p.1, p.2))) =
      (P.O ∘ₘ (μ : Measure X)) ⊗ₘ
        ((openLoopLastKernel P k).comap
          (fun y₀ ↦ (predictorUpdateMap P μ y₀ u₀, u_tail))
          (((measurable_predictorUpdateMap P).comp
            (measurable_const.prodMk (measurable_id.prodMk measurable_const))).prodMk
            measurable_const)) := by
  have hm1 : Measurable fun p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) ↦
      (p.2, p.1 (Fin.last (k + 1))) := by fun_prop
  have hm2 : Measurable fun p : (Fin (k + 2) → Y) × X ↦ (p.1 0, (Fin.tail p.1, p.2)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_fin_tail measurable_fst).prodMk measurable_snd)
  have hm3 : Measurable fun q : (Fin (k + 2) → X) × (Fin (k + 2) → Y) ↦
      (q.2 0, (Fin.tail q.1, Fin.tail q.2)) :=
    ((measurable_pi_apply 0).comp measurable_snd).prodMk
      ((measurable_fin_tail measurable_fst).prodMk (measurable_fin_tail measurable_snd))
  have hm4 : Measurable fun r : Y × ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) ↦
      (r.1, (r.2.2, r.2.1 (Fin.last k))) := by fun_prop
  rw [openLoopLastKernel_def, Kernel.map_apply _ hm1, Measure.map_map hm2 hm1]
  have hcomp : (fun p : (Fin (k + 2) → Y) × X ↦ (p.1 0, (Fin.tail p.1, p.2))) ∘
      (fun p : (Fin (k + 2) → X) × (Fin (k + 2) → Y) ↦ (p.2, p.1 (Fin.last (k + 1)))) =
      (fun r : Y × ((Fin (k + 1) → X) × (Fin (k + 1) → Y)) ↦
        (r.1, (r.2.2, r.2.1 (Fin.last k)))) ∘
      (fun q : (Fin (k + 2) → X) × (Fin (k + 2) → Y) ↦
        (q.2 0, (Fin.tail q.1, Fin.tail q.2))) := rfl
  rw [hcomp, ← Measure.map_map hm4 hm3, openLoopStateObsKernel_cons]
  ext B hB
  rw [Measure.map_apply hm4 hB, Measure.compProd_apply (hm4 hB), Measure.compProd_apply hB]
  refine lintegral_congr_ae (.of_forall fun y₀ ↦ ?_)
  dsimp only
  rw [Kernel.comap_apply, Kernel.comap_apply, openLoopLastKernel_def,
    Kernel.map_apply _ (by fun_prop),
    Measure.map_apply (by fun_prop) (measurable_prodMk_left hB)]
  rfl

/-- Almost-sure one-step Markovian update of `filterKernel`: conditioning on `(y₀ :: y_tail,
u₀ :: u_tail)` shifts the prior to `predictorUpdateMap P μ y₀ u₀`. -/
theorem filterKernel_cons_ae {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (k : ℕ) (μ : ProbabilityMeasure X)
    (u₀ : U) (u_tail : Fin k → U) :
    ∀ᵐ y ∂(openLoopLastKernel P (k + 1) (μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail)).fst,
      filterKernel P (k + 1) ((μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail), y) =
        filterKernel P k ((predictorUpdateMap P μ (y 0) u₀, u_tail), Fin.tail y) := by
  let L := openLoopLastKernel P (k + 1) (μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail)
  have hm_pred : Measurable fun y₀ : Y ↦ (predictorUpdateMap P μ y₀ u₀, u_tail) :=
    ((measurable_predictorUpdateMap P).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))).prodMk measurable_const
  have hm_κ : Measurable fun y : Fin (k + 2) → Y ↦
      ((predictorUpdateMap P μ (y 0) u₀, u_tail), Fin.tail y) :=
    (hm_pred.comp (measurable_pi_apply 0)).prodMk (measurable_fin_tail measurable_id)
  let κ : Kernel (Fin (k + 2) → Y) X :=
    (filterKernel P k).comap (fun y : Fin (k + 2) → Y ↦
      ((predictorUpdateMap P μ (y 0) u₀, u_tail), Fin.tail y)) hm_κ
  have hL_eq : L = L.fst ⊗ₘ κ := by
    let e : (Fin (k + 2) → Y) × X ≃ᵐ Y × ((Fin (k + 1) → Y) × X) :=
      { toFun := fun p ↦ (p.1 0, (Fin.tail p.1, p.2))
        invFun := fun r ↦ (Fin.cons (α := fun _ ↦ Y) r.1 r.2.1, r.2.2)
        left_inv := fun p ↦ Prod.ext (Fin.cons_self_tail p.1) rfl
        right_inv := fun r ↦ by simp [Fin.tail_cons]
        measurable_toFun := ((measurable_pi_apply 0).comp measurable_fst).prodMk
          ((measurable_fin_tail measurable_fst).prodMk measurable_snd)
        measurable_invFun := (measurable_fin_cons measurable_fst (measurable_fst.comp
          measurable_snd)).prodMk (measurable_snd.comp measurable_snd) }
    have hmap := openLoopLastKernel_cons P k μ u₀ u_tail
    change L.map e = (P.O ∘ₘ (μ : Measure X)) ⊗ₘ ((openLoopLastKernel P k).comap
      (fun y₀ ↦ (predictorUpdateMap P μ y₀ u₀, u_tail)) hm_pred) at hmap
    have he_symm : L = ((P.O ∘ₘ (μ : Measure X)) ⊗ₘ ((openLoopLastKernel P k).comap
        (fun y₀ ↦ (predictorUpdateMap P μ y₀ u₀, u_tail)) hm_pred)).map e.symm := by
      rw [← hmap, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    have hfst : L.fst = ((P.O ∘ₘ (μ : Measure X)) ⊗ₘ
        (((openLoopLastKernel P k).comap
          (fun y₀ ↦ (predictorUpdateMap P μ y₀ u₀, u_tail)) hm_pred).fst)).map
          (fun p : Y × (Fin (k + 1) → Y) ↦ Fin.cons (α := fun _ ↦ Y) p.1 p.2) := by
      ext A hA
      rw [Measure.fst_apply hA, he_symm,
        Measure.map_apply e.symm.measurable (measurable_fst hA),
        Measure.compProd_apply (e.symm.measurable (measurable_fst hA)),
        Measure.map_apply (measurable_fin_cons measurable_fst measurable_snd) hA,
        Measure.compProd_apply ((measurable_fin_cons measurable_fst measurable_snd) hA)]
      refine lintegral_congr_ae (.of_forall fun y₀ ↦ ?_)
      dsimp only
      rw [Kernel.fst_apply, Kernel.comap_apply, Measure.map_apply measurable_fst
        (measurable_prodMk_left ((measurable_fin_cons measurable_fst measurable_snd) hA))]
      rfl
    ext B hB
    have hmeas_int : Measurable fun p : Y × (Fin (k + 1) → Y) ↦
        κ (Fin.cons (α := fun _ ↦ Y) p.1 p.2)
          (Prod.mk (Fin.cons (α := fun _ ↦ Y) p.1 p.2) ⁻¹' B) :=
      (Kernel.measurable_kernel_prodMk_left hB).comp
        (measurable_fin_cons measurable_fst measurable_snd)
    rw [Measure.compProd_apply hB, hfst,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hB)
        (measurable_fin_cons measurable_fst measurable_snd),
      Measure.lintegral_compProd hmeas_int]
    rw [he_symm, Measure.map_apply e.symm.measurable hB,
      Measure.compProd_apply (e.symm.measurable hB)]
    refine lintegral_congr_ae (.of_forall fun y₀ ↦ ?_)
    dsimp only
    rw [Kernel.fst_apply, Kernel.comap_apply]
    have hdis := (Measure.disintegrate
      (ρ := openLoopLastKernel P k (predictorUpdateMap P μ y₀ u₀, u_tail))
      ((openLoopLastKernel P k (predictorUpdateMap P μ y₀ u₀, u_tail)).condKernel)).symm
    have hae_k := Kernel.condKernel_apply_eq_condKernel (openLoopLastKernel P k)
      (predictorUpdateMap P μ y₀ u₀, u_tail)
    change (fun y_t ↦ (openLoopLastKernel P k).condKernel
        ((predictorUpdateMap P μ y₀ u₀, u_tail), y_t)) =ᵐ[_]
      ⇑((openLoopLastKernel P k (predictorUpdateMap P μ y₀ u₀, u_tail)).condKernel) at hae_k
    have hprod_k : openLoopLastKernel P k (predictorUpdateMap P μ y₀ u₀, u_tail) =
        (openLoopLastKernel P k (predictorUpdateMap P μ y₀ u₀, u_tail)).fst ⊗ₘ
          ((filterKernel P k).comap (fun y_t ↦ ((predictorUpdateMap P μ y₀ u₀, u_tail), y_t))
            (measurable_const.prodMk measurable_id)) := by
      ext S hS
      nth_rw 1 [hdis]
      rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
      refine lintegral_congr_ae (hae_k.mono fun y_t hy_t ↦ ?_)
      dsimp only
      dsimp only at hy_t
      rw [Kernel.comap_apply, filterKernel_def, hy_t]
    have hsec := congrArg (fun ν : Measure ((Fin (k + 1) → Y) × X) ↦
        ν (Prod.mk y₀ ⁻¹' (e.symm ⁻¹' B))) hprod_k
    rw [Measure.compProd_apply (measurable_prodMk_left (e.symm.measurable hB))] at hsec
    rw [hsec]
    refine lintegral_congr_ae (.of_forall fun y_t ↦ ?_)
    dsimp only [κ]
    rw [Kernel.comap_apply, Kernel.comap_apply, Fin.cons_zero, Fin.tail_cons]
    rfl
  have hae1 := Kernel.condKernel_apply_eq_condKernel (openLoopLastKernel P (k + 1))
    (μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail)
  have hae2 := ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ hL_eq
  change (fun y ↦ (openLoopLastKernel P (k + 1)).condKernel
    ((μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail), y)) =ᵐ[L.fst] ⇑L.condKernel at hae1
  filter_upwards [hae1, hae2] with y hy1 hy2
  rw [filterKernel_def, hy1, ← hy2]
  dsimp only [κ]
  rw [Kernel.comap_apply]

/-- Iterated forward Bayesian predictor prior at step `t ≤ n` along finite history `(y, u)`. -/
noncomputable def fwdPriorFin {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) :
    ∀ (t : ℕ) {n : ℕ}, t ≤ n → (Fin (n + 1) → Y) → (Fin n → U) → ProbabilityMeasure X
  | 0, _, _, _, _ => μ₀
  | t + 1, _, htn, y, u => predictorUpdateMap P
      (fwdPriorFin P μ₀ t (Nat.le_of_succ_le htn) y u)
      (y ⟨t, by omega⟩) (u ⟨t, by omega⟩)

@[simp]
theorem fwdPriorFin_zero {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) {n : ℕ} (h0 : 0 ≤ n)
    (y : Fin (n + 1) → Y) (u : Fin n → U) :
    fwdPriorFin P μ₀ 0 h0 y u = μ₀ := by rfl

@[simp]
theorem fwdPriorFin_succ {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (t : ℕ) {n : ℕ} (htn : t + 1 ≤ n)
    (y : Fin (n + 1) → Y) (u : Fin n → U) :
    fwdPriorFin P μ₀ (t + 1) htn y u =
      predictorUpdateMap P (fwdPriorFin P μ₀ t (Nat.le_of_succ_le htn) y u)
        (y ⟨t, by omega⟩) (u ⟨t, by omega⟩) := by rfl

/-- Measurability of `fwdPriorFin P μ₀ t htn` on `FinMemHistory Y U n`. -/
theorem measurable_fwdPriorFin {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (t n : ℕ) (htn : t ≤ n) :
    Measurable (fun h : FinMemHistory Y U n ↦ fwdPriorFin P μ₀ t htn h.1 h.2) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have ih' := ih (Nat.le_of_succ_le htn)
    simp only [fwdPriorFin_succ]
    exact (measurable_predictorUpdateMap P).comp
      (ih'.prodMk (((measurable_pi_apply _).comp measurable_fst).prodMk
        ((measurable_pi_apply _).comp measurable_snd)))

/-- Shift identity for `fwdPriorFin` when prepending `(y₀, u₀)` via `Fin.cons`. -/
theorem fwdPriorFin_cons {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (t m : ℕ) (htm : t ≤ m)
    (y₀ : Y) (y_tail : Fin (m + 1) → Y) (u₀ : U) (u_tail : Fin m → U) :
    fwdPriorFin P μ₀ (t + 1) (Nat.succ_le_succ htm)
        (Fin.cons (α := fun _ ↦ Y) y₀ y_tail) (Fin.cons (α := fun _ ↦ U) u₀ u_tail) =
      fwdPriorFin P (predictorUpdateMap P μ₀ y₀ u₀) t htm y_tail u_tail := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htl := Nat.le_of_succ_le htm
    rw [fwdPriorFin_succ (t := t + 1),
      fwdPriorFin_succ (μ₀ := predictorUpdateMap P μ₀ y₀ u₀) (t := t), ih htl]
    have hy : (Fin.cons (α := fun _ ↦ Y) y₀ y_tail) ⟨t + 1, by omega⟩ = y_tail ⟨t, by omega⟩ :=
      Fin.cons_succ (α := fun _ ↦ Y) y₀ y_tail (⟨t, by omega⟩ : Fin (m + 1))
    have hu : (Fin.cons (α := fun _ ↦ U) u₀ u_tail) ⟨t + 1, by omega⟩ = u_tail ⟨t, by omega⟩ :=
      Fin.cons_succ (α := fun _ ↦ U) u₀ u_tail (⟨t, by omega⟩ : Fin m)
    rw [hy, hu]

/-- Prefix invariance of `fwdPriorFin` depending only on coordinates strictly before `t`. -/
theorem fwdPriorFin_prefix {X Y U : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace U]
    (P : POMDP X Y U) (μ₀ : ProbabilityMeasure X) (t n₁ n₂ : ℕ) (ht₁ : t ≤ n₁) (ht₂ : t ≤ n₂)
    (y₁ : Fin (n₁ + 1) → Y) (y₂ : Fin (n₂ + 1) → Y)
    (u₁ : Fin n₁ → U) (u₂ : Fin n₂ → U)
    (hy : ∀ (k : ℕ) (hk₁ : k < n₁ + 1) (hk₂ : k < n₂ + 1), k < t → y₁ ⟨k, hk₁⟩ = y₂ ⟨k, hk₂⟩)
    (hu : ∀ (k : ℕ) (hk₁ : k < n₁) (hk₂ : k < n₂), k < t → u₁ ⟨k, hk₁⟩ = u₂ ⟨k, hk₂⟩) :
    fwdPriorFin P μ₀ t ht₁ y₁ u₁ = fwdPriorFin P μ₀ t ht₂ y₂ u₂ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hih := ih (Nat.le_of_succ_le ht₁) (Nat.le_of_succ_le ht₂)
      (fun k hk₁ hk₂ hk ↦ hy k hk₁ hk₂ (Nat.lt_succ_of_lt hk))
      (fun k hk₁ hk₂ hk ↦ hu k hk₁ hk₂ (Nat.lt_succ_of_lt hk))
    rw [fwdPriorFin_succ, fwdPriorFin_succ, hih,
      hy t _ _ (Nat.lt_succ_self t), hu t _ _ (Nat.lt_succ_self t)]

/-- Almost-sure Markovian window shift property of `filterKernel` from length `N + t` to
length `N` using the forward Bayesian predictor prior `fwdPriorFin`. -/
theorem filterKernel_shift_ae {X Y U : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) (N t : ℕ) (μ : ProbabilityMeasure X)
    (u : Fin (N + t) → U) :
    ∀ᵐ y ∂(openLoopLastKernel P (N + t) (μ, u)).fst,
      filterKernel P (N + t) ((μ, u), y) =
        filterKernel P N ((fwdPriorFin P μ t (Nat.le_add_left t N) y u,
          fun j : Fin N ↦ u ⟨t + j.1, by omega⟩),
          fun i : Fin (N + 1) ↦ y ⟨t + i.1, by omega⟩) := by
  induction t generalizing μ with
  | zero =>
    refine ae_of_all _ fun y ↦ ?_
    have hy : (fun i : Fin (N + 1) ↦ y ⟨0 + i.1, by omega⟩) = y :=
      funext fun i ↦ congrArg y (Fin.ext (Nat.zero_add i.1))
    have hu : (fun j : Fin N ↦ u ⟨0 + j.1, by omega⟩) = u :=
      funext fun j ↦ congrArg u (Fin.ext (Nat.zero_add j.1))
    rw [hy, hu, fwdPriorFin_zero]
    rfl
  | succ t ih =>
    let u₀ : U := u 0
    let u_tail : Fin (N + t) → U := Fin.tail u
    have hu_eq : u = Fin.cons (α := fun _ ↦ U) u₀ u_tail := (Fin.cons_self_tail u).symm
    have hcons := filterKernel_cons_ae P (N + t) μ u₀ u_tail
    have hmap := openLoopLastKernel_cons P (N + t) μ u₀ u_tail
    have hm_pred : Measurable fun y₀ : Y ↦ (predictorUpdateMap P μ y₀ u₀, u_tail) :=
      ((measurable_predictorUpdateMap P).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))).prodMk measurable_const
    have hfst : ((openLoopLastKernel P (N + t + 1)
        (μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail)).fst).map
        (fun y : Fin (N + t + 2) → Y ↦ (y 0, Fin.tail y)) =
        (P.O ∘ₘ (μ : Measure X)) ⊗ₘ
          (((openLoopLastKernel P (N + t)).comap
            (fun y₀ ↦ (predictorUpdateMap P μ y₀ u₀, u_tail)) hm_pred).fst) := by
      have hm_proj : Measurable fun q : Y × ((Fin (N + t + 1) → Y) × X) ↦ (q.1, q.2.1) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have hm_p : Measurable fun p : (Fin (N + t + 2) → Y) × X ↦
          (p.1 0, (Fin.tail p.1, p.2)) :=
        ((measurable_pi_apply 0).comp measurable_fst).prodMk
          ((measurable_fin_tail measurable_fst).prodMk measurable_snd)
      have hm_ft : Measurable fun y : Fin (N + t + 2) → Y ↦ (y 0, Fin.tail y) :=
        (measurable_pi_apply 0).prodMk (measurable_fin_tail measurable_id)
      have hproj := congrArg (Measure.map (fun q : Y × ((Fin (N + t + 1) → Y) × X) ↦
          (q.1, q.2.1))) hmap
      rw [Measure.map_map hm_proj hm_p] at hproj
      rw [Measure.fst, Measure.map_map hm_ft measurable_fst]
      have hLHS_fn : (fun q : Y × ((Fin (N + t + 1) → Y) × X) ↦ (q.1, q.2.1)) ∘
          (fun p : (Fin (N + t + 2) → Y) × X ↦ (p.1 0, (Fin.tail p.1, p.2))) =
          (fun y : Fin (N + t + 2) → Y ↦ (y 0, Fin.tail y)) ∘ Prod.fst := rfl
      rw [← hLHS_fn, hproj]
      ext S hS
      rw [Measure.map_apply hm_proj hS, Measure.compProd_apply (hm_proj hS),
        Measure.compProd_apply hS]
      refine lintegral_congr_ae (.of_forall fun y₀ ↦ ?_)
      dsimp only
      rw [Kernel.fst_apply, Kernel.comap_apply,
        Measure.map_apply measurable_fst (measurable_prodMk_left hS)]
      rfl
    have hae_ih : ∀ᵐ y ∂(openLoopLastKernel P (N + t + 1)
        (μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail)).fst,
        filterKernel P (N + t) ((predictorUpdateMap P μ (y 0) u₀, u_tail), Fin.tail y) =
          filterKernel P N ((fwdPriorFin P (predictorUpdateMap P μ (y 0) u₀) t
            (Nat.le_add_left t N) (Fin.tail y) u_tail,
            fun j : Fin N ↦ u_tail ⟨t + j.1, by omega⟩),
            fun i : Fin (N + 1) ↦ Fin.tail y ⟨t + i.1, by omega⟩) := by
      let S : Set (Y × (Fin (N + t + 1) → Y)) :=
        {p | filterKernel P (N + t) ((predictorUpdateMap P μ p.1 u₀, u_tail), p.2) =
          filterKernel P N ((fwdPriorFin P (predictorUpdateMap P μ p.1 u₀) t
            (Nat.le_add_left t N) p.2 u_tail,
            fun j : Fin N ↦ u_tail ⟨t + j.1, by omega⟩),
            fun i : Fin (N + 1) ↦ p.2 ⟨t + i.1, by omega⟩)}
      have hS_m : MeasurableSet S := by
        have hm_pr : Measurable (fun p : Y × (Fin (N + t + 1) → Y) ↦
            fwdPriorFin P (predictorUpdateMap P μ p.1 u₀) t (Nat.le_add_left t N)
              p.2 u_tail) := by
          have hm_cur : Measurable (fun p : Y × (Fin (N + t + 1) → Y) ↦
              fwdPriorFin P μ (t + 1) (Nat.succ_le_succ (Nat.le_add_left t N))
                (Fin.cons (α := fun _ ↦ Y) p.1 p.2)
                (Fin.cons (α := fun _ ↦ U) u₀ u_tail)) :=
            (measurable_fwdPriorFin P μ (t + 1) (N + t + 1)
              (Nat.succ_le_succ (Nat.le_add_left t N))).comp
              ((measurable_fin_cons measurable_fst measurable_snd).prodMk measurable_const)
          have heq : (fun p : Y × (Fin (N + t + 1) → Y) ↦
              fwdPriorFin P μ (t + 1) (Nat.succ_le_succ (Nat.le_add_left t N))
                (Fin.cons (α := fun _ ↦ Y) p.1 p.2)
                (Fin.cons (α := fun _ ↦ U) u₀ u_tail)) =
              fun p : Y × (Fin (N + t + 1) → Y) ↦
                fwdPriorFin P (predictorUpdateMap P μ p.1 u₀) t (Nat.le_add_left t N)
                  p.2 u_tail := funext fun p ↦
            fwdPriorFin_cons P μ t (N + t) (Nat.le_add_left t N) p.1 p.2 u₀ u_tail
          rw [← heq]
          exact hm_cur
        have hm_2arg : Measurable (fun p : Y × (Fin (N + t + 1) → Y) ↦
            ((fwdPriorFin P (predictorUpdateMap P μ p.1 u₀) t (Nat.le_add_left t N)
              p.2 u_tail, fun j : Fin N ↦ u_tail ⟨t + j.1, by omega⟩),
              fun i : Fin (N + 1) ↦ p.2 ⟨t + i.1, by omega⟩)) :=
          (hm_pr.prodMk measurable_const).prodMk
            (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp measurable_snd)
        have hS_eq : S = ⋂ s : _root_.TauCeti.MeasureTheory.ProbabilityMeasureCodeIndex X,
            {p | filterKernel P (N + t) ((predictorUpdateMap P μ p.1 u₀, u_tail), p.2) s.1 =
              filterKernel P N ((fwdPriorFin P (predictorUpdateMap P μ p.1 u₀) t
                (Nat.le_add_left t N) p.2 u_tail,
                fun j : Fin N ↦ u_tail ⟨t + j.1, by omega⟩),
                fun i : Fin (N + 1) ↦ p.2 ⟨t + i.1, by omega⟩) s.1} := by
          ext p
          simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
          constructor
          · intro h s; rw [h]
          · intro h
            have hpm : (filterKernel P (N + t)).probabilityMeasure
                  ((predictorUpdateMap P μ p.1 u₀, u_tail), p.2) =
                (filterKernel P N).probabilityMeasure
                  ((fwdPriorFin P (predictorUpdateMap P μ p.1 u₀) t
                    (Nat.le_add_left t N) p.2 u_tail,
                    fun j : Fin N ↦ u_tail ⟨t + j.1, by omega⟩),
                    fun i : Fin (N + 1) ↦ p.2 ⟨t + i.1, by omega⟩) := by
              refine _root_.TauCeti.MeasureTheory.probabilityMeasureCode_injective
                (funext fun s ↦ ?_)
              rw [_root_.TauCeti.MeasureTheory.probabilityMeasureCode_apply,
                _root_.TauCeti.MeasureTheory.probabilityMeasureCode_apply,
                Kernel.probabilityMeasure_toMeasure, Kernel.probabilityMeasure_toMeasure]
              exact h s
            have h' := congrArg (fun m : ProbabilityMeasure X ↦ (m : Measure X)) hpm
            simpa only [Kernel.probabilityMeasure_toMeasure] using h'
        rw [hS_eq]
        refine MeasurableSet.iInter fun s ↦ measurableSet_eq_fun ?_ ?_
        · exact ((filterKernel P (N + t)).measurable_coe
            (_root_.TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)).comp
            ((hm_pred.comp measurable_fst).prodMk measurable_snd)
        · exact ((filterKernel P N).measurable_coe
            (_root_.TauCeti.MeasureTheory.measurableSet_probabilityMeasureCodeIndex s)).comp
            hm_2arg
      have hae_cp : ∀ᵐ p ∂((P.O ∘ₘ (μ : Measure X)) ⊗ₘ (((openLoopLastKernel P (N + t)).comap
          (fun y₀ ↦ (predictorUpdateMap P μ y₀ u₀, u_tail)) hm_pred).fst)), p ∈ S := by
        refine (Measure.ae_compProd_iff hS_m).mpr (ae_of_all _ fun y₀ ↦ ?_)
        rw [Kernel.fst_apply, Kernel.comap_apply]
        exact ih (predictorUpdateMap P μ y₀ u₀) u_tail
      rw [← hfst] at hae_cp
      exact (ae_map_iff ((measurable_pi_apply 0).prodMk
        (measurable_fin_tail measurable_id)).aemeasurable hS_m).mp hae_cp
    rw [hu_eq]
    filter_upwards [hcons, hae_ih] with y hy1 hy2
    change filterKernel P (N + t + 1) ((μ, Fin.cons (α := fun _ ↦ U) u₀ u_tail), y) =
      filterKernel P N ((fwdPriorFin P μ (t + 1) (Nat.le_add_left (t + 1) N) y
        (Fin.cons (α := fun _ ↦ U) u₀ u_tail),
        fun j : Fin N ↦ (Fin.cons (α := fun _ ↦ U) u₀ u_tail) ⟨t + 1 + j.1, by omega⟩),
        fun i : Fin (N + 1) ↦ y ⟨t + 1 + i.1, by omega⟩)
    rw [hy1, hy2]
    have hpr : fwdPriorFin P (predictorUpdateMap P μ (y 0) u₀) t (Nat.le_add_left t N)
        (Fin.tail y) u_tail =
        fwdPriorFin P μ (t + 1) (Nat.le_add_left (t + 1) N) y
          (Fin.cons (α := fun _ ↦ U) u₀ u_tail) := by
      have hc := fwdPriorFin_cons P μ t (N + t) (Nat.le_add_left t N) (y 0) (Fin.tail y)
        u₀ u_tail
      rw [Fin.cons_self_tail] at hc
      exact hc.symm
    have hy_eq : (fun i : Fin (N + 1) ↦ Fin.tail y ⟨t + i.1, by omega⟩) =
        fun i : Fin (N + 1) ↦ y ⟨(t + 1) + i.1, by omega⟩ :=
      funext fun i ↦ congrArg y (Fin.ext (by simp; omega))
    have hu_eq' : (fun j : Fin N ↦ u_tail ⟨t + j.1, by omega⟩) =
        fun j : Fin N ↦ (Fin.cons (α := fun _ ↦ U) u₀ u_tail) ⟨(t + 1) + j.1, by omega⟩ :=
      funext fun j ↦ by
        dsimp only [u_tail, Fin.tail]
        have hidx : (⟨t + j.1, by omega⟩ : Fin (N + t)).succ =
            ⟨(t + 1) + j.1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hidx, Fin.cons_self_tail]
    rw [hpr, hy_eq, hu_eq']

end FilterShift

end Papers.arxiv_2601_00151
