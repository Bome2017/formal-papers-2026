module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Asness, Brendan Keith, Boyan Lazarov,
   Anton Malandii, Stan Uryasev, "Exponential Adaptive Smoothing and Importance Sampling for
   Optimization of the Conditional Value-at-Risk", arXiv:2606.11515,
   https://arxiv.org/abs/2606.11515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11515.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Subproblem Convergence and CVaR Subgradient Constructions

This module formalizes Section 3.2 (`th:convergencesubprob`, projected stochastic subgradient
convergence for the block Bregman CVaR subproblem) and Appendix B (`eq:CVaR_subgrad`,
`eq:CVaR_sub_stoch`, deterministic and mini-batch CVaR subgradient constructions) of
`arXiv:2606.11515`, under standard Lean axioms:

- Joint convexity of `blockSubproblemObj`, lower boundedness in `t`, convexity of the reduced
  objective `blockBregmanCVaR`, and the envelope subgradient property;
- Conditional-expectation orthogonality for adapted iterates and stochastic subgradients;
- The repaired subproblem convergence theorem (`subproblem_convergence`, requiring positive
  nonincreasing step sizes `Antitone β`);
- A concrete counterexample (`convergencesubprob_false_without_antitone`) showing that the ergodic
  bound of `th:convergencesubprob` strictly fails when `Antitone β` is omitted;
- Weak/strong duality for `cvarPrimal` and validity of the deterministic (`cvar_subgradient_mem`)
  and mini-batch (`cvar_minibatch_subgradient_mem`) CVaR subgradient constructions.
-/

public section

namespace Papers.arxiv_2606_11515

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Joint Convexity, Reduced Objective Convexity, and Envelope Subgradients -/

private theorem softplus_mono : Monotone (fun u : ℝ ↦ Real.log (1 + Real.exp u)) := by
  intro a b hab
  exact Real.log_le_log (add_pos zero_lt_one (Real.exp_pos a))
    (by linarith [Real.exp_le_exp.mpr hab])

private theorem hasDerivAt_softplus (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + Real.exp x))
      (Real.exp u / (1 + Real.exp u)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_add 1
  simpa [div_eq_mul_inv] using h1.log (add_pos zero_lt_one (Real.exp_pos u)).ne'

private theorem convexOn_softplus :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ Real.log (1 + Real.exp u)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    (f' := fun u : ℝ ↦ Real.exp u / (1 + Real.exp u))
    (f'' := fun u : ℝ ↦ Real.exp u / (1 + Real.exp u) ^ 2) ?_ ?_ ?_ ?_
  · exact ((continuous_const.add Real.continuous_exp).log
      (fun x ↦ (add_pos zero_lt_one (Real.exp_pos x)).ne')).continuousOn
  · exact fun u _ ↦ (hasDerivAt_softplus u).hasDerivWithinAt
  · intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp x) (Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_add 1
    have hq := (Real.hasDerivAt_exp u).div h1 (add_pos zero_lt_one (Real.exp_pos u)).ne'
    have hsimp : (Real.exp u * (1 + Real.exp u) - Real.exp u * Real.exp u) /
        (1 + Real.exp u) ^ 2 = Real.exp u / (1 + Real.exp u) ^ 2 := by ring
    rw [hsimp] at hq
    exact hq.hasDerivWithinAt
  · intro u _; positivity

private theorem convexOn_comp_mono {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {g : ℝ → ℝ} {h : E → ℝ}
    (hg_conv : ConvexOn ℝ Set.univ g) (hg_mono : Monotone g) (hh_conv : ConvexOn ℝ s h) :
    ConvexOn ℝ s (fun z ↦ g (h z)) := by
  refine ⟨hh_conv.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  calc g (h (a • x + b • y))
      ≤ g (a * h x + b * h y) := hg_mono (hh_conv.2 hx hy ha hb hab)
    _ ≤ a * g (h x) + b * g (h y) := hg_conv.2 (mem_univ _) (mem_univ _) ha hb hab

private theorem convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun z ↦ ∑ i ∈ t, f i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert a t ha ih =>
    have h1 : (fun z ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    have htail : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [h1, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s)) htail,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Joint convexity of `blockSubproblemObj p α γ q B F` in `(x, t) ∈ X_set × ℝ`. -/
theorem convexOn_blockSubproblemObj {n d : ℕ}
    {p : Fin n → ℝ} {α γ : ℝ} {q : EuclideanSpace ℝ (Fin n)} (B : Finset (Fin n))
    {X_set : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    (hq : q ∈ cvarEnvelopeInt p α) (hX : Convex ℝ X_set)
    (hF : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i)) :
    ConvexOn ℝ (X_set ×ˢ Set.univ)
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ blockSubproblemObj p α γ q B F z.1 z.2) := by
  have hq_pos : ∀ i, 0 < q i := fun i ↦ ((mem_cvarEnvelopeInt_iff.mp hq).1 i).1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hprod : Convex ℝ (X_set ×ˢ (Set.univ : Set ℝ)) := hX.prod convex_univ
  have hcoord : ∀ i, ConvexOn ℝ (X_set ×ˢ Set.univ)
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ F z.1 i - z.2) := fun i ↦ by
    refine ⟨hprod, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    have hFi := (hF i).2 hz₁.1 hz₂.1 ha hb hab
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hFi ⊢
    nlinarith
  have h_eq : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ blockSubproblemObj p α γ q B F z.1 z.2) =
      fun z ↦ z.2 + (∑ i ∈ Bᶜ, q i * (F z.1 i - z.2)) +
        (1 / (γ * (1 - α))) * ∑ i ∈ B, p i * logexpComp p α γ q F z.1 z.2 i := by
    ext z; exact blockSubproblemObj_eq_sum (fun i ↦ (hq_pos i).ne') B F z.1 z.2
  rw [h_eq]
  have ht_conv : ConvexOn ℝ (X_set ×ˢ Set.univ)
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2) :=
    ⟨hprod, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, le_refl]⟩
  have hBc_conv : ConvexOn ℝ (X_set ×ˢ Set.univ)
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ∑ i ∈ Bᶜ, q i * (F z.1 i - z.2)) :=
    convexOn_finset_sum hprod Bᶜ fun i _ ↦ (hcoord i).smul (hq_pos i).le
  have hB_conv : ConvexOn ℝ (X_set ×ˢ Set.univ)
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (1 / (γ * (1 - α))) * ∑ i ∈ B, p i * logexpComp p α γ q F z.1 z.2 i) := by
    refine (convexOn_finset_sum hprod B fun i _ ↦ ?_).smul (by positivity)
    have harg : ConvexOn ℝ (X_set ×ˢ Set.univ)
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          fermiDiracGrad p α q i + γ * (F z.1 i - z.2)) :=
      (convexOn_const (fermiDiracGrad p α q i) hprod).add ((hcoord i).smul hγ.le)
    have hlog : ConvexOn ℝ (X_set ×ˢ Set.univ)
        (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ logexpComp p α γ q F z.1 z.2 i) := by
      have heq : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ logexpComp p α γ q F z.1 z.2 i) =
          fun z ↦ Real.log (1 + Real.exp (fermiDiracGrad p α q i + γ * (F z.1 i - z.2))) := by
        ext z; exact logexpComp_def p α γ q F z.1 z.2 i
      rw [heq]
      exact convexOn_comp_mono (g := fun u ↦ Real.log (1 + Real.exp u))
        convexOn_softplus softplus_mono harg
    exact hlog.smul ((isPositiveProbVec_iff.mp hp).1 i).le
  exact (ht_conv.add hBc_conv).add hB_conv

/-- For fixed `x`, `t ↦ blockSubproblemObj p α γ q B F x t` is bounded below on `ℝ`. -/
theorem bddBelow_range_blockSubproblemObj {n d : ℕ}
    {p : Fin n → ℝ} {α γ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {B : Finset (Fin n)}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    (hq : q ∈ cvarEnvelopeInt p α) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow (Set.range (blockSubproblemObj p α γ q B F x)) := by
  have hq_int := mem_cvarEnvelopeInt_iff.mp hq
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let C₁ : ℝ := ∑ i ∈ Bᶜ, q i * F x i
  let C₂ : ℝ := C₁ + (1 / (γ * (1 - α))) * ∑ i ∈ B, p i * (fermiDiracGrad p α q i + γ * F x i)
  refine ⟨min C₁ C₂, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [blockSubproblemObj_eq_sum (fun i ↦ (hq_int.1 i).1.ne') B F x t]
  have hsum_q : (∑ i ∈ B, q i) + (∑ i ∈ Bᶜ, q i) = 1 := by
    rw [Finset.sum_add_sum_compl, hq_int.2]
  have hlin : t + ∑ i ∈ Bᶜ, q i * (F x i - t) = (∑ i ∈ B, q i) * t + C₁ := by
    have h1 : ∑ i ∈ Bᶜ, q i * (F x i - t) = C₁ - (∑ i ∈ Bᶜ, q i) * t := by
      simp only [C₁, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    calc t + ∑ i ∈ Bᶜ, q i * (F x i - t)
        = (1 - ∑ i ∈ Bᶜ, q i) * t + C₁ := by rw [h1]; ring
      _ = (∑ i ∈ B, q i) * t + C₁ := by rw [← hsum_q]; ring
  by_cases ht : 0 ≤ t
  · refine le_trans (min_le_left C₁ C₂) ?_
    have hlog_nn : 0 ≤ (1 / (γ * (1 - α))) * ∑ i ∈ B, p i * logexpComp p α γ q F x t i := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      refine mul_nonneg ((isPositiveProbVec_iff.mp hp).1 i).le ?_
      rw [logexpComp_def]
      exact Real.log_nonneg (by linarith [Real.exp_pos (fermiDiracGrad p α q i + γ * (F x i - t))])
    have hBq : 0 ≤ ∑ i ∈ B, q i := Finset.sum_nonneg fun i _ ↦ (hq_int.1 i).1.le
    nlinarith
  · push Not at ht
    refine le_trans (min_le_right C₁ C₂) ?_
    have hlog_ge : (1 / (γ * (1 - α))) *
        ∑ i ∈ B, p i * (fermiDiracGrad p α q i + γ * (F x i - t)) ≤
        (1 / (γ * (1 - α))) * ∑ i ∈ B, p i * logexpComp p α γ q F x t i := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ ((isPositiveProbVec_iff.mp hp).1 i).le
      rw [logexpComp_def]
      have hexp : 0 < Real.exp (fermiDiracGrad p α q i + γ * (F x i - t)) := Real.exp_pos _
      calc fermiDiracGrad p α q i + γ * (F x i - t)
          = Real.log (Real.exp (fermiDiracGrad p α q i + γ * (F x i - t))) := (Real.log_exp _).symm
        _ ≤ Real.log (1 + Real.exp (fermiDiracGrad p α q i + γ * (F x i - t))) :=
            Real.log_le_log hexp (by linarith)
    have hexpand : (1 / (γ * (1 - α))) *
        ∑ i ∈ B, p i * (fermiDiracGrad p α q i + γ * (F x i - t)) =
        (1 / (γ * (1 - α))) * ∑ i ∈ B, p i * (fermiDiracGrad p α q i + γ * F x i) -
          (∑ i ∈ B, p i / (1 - α)) * t := by
      have h1 : ∑ i ∈ B, p i * (fermiDiracGrad p α q i + γ * (F x i - t)) =
          (∑ i ∈ B, p i * (fermiDiracGrad p α q i + γ * F x i)) - γ * (∑ i ∈ B, p i) * t := by
        have hpt : ∀ i, p i * (fermiDiracGrad p α q i + γ * (F x i - t)) =
            p i * (fermiDiracGrad p α q i + γ * F x i) - γ * p i * t := fun i ↦ by ring
        simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [h1, mul_sub]
      have h2 : (1 / (γ * (1 - α))) * (γ * (∑ i ∈ B, p i) * t) =
          (∑ i ∈ B, p i / (1 - α)) * t := by
        rw [← Finset.sum_div]; field_simp [hγ.ne', h1α.ne']
      rw [h2]
    have hdiff_nn : 0 ≤ ∑ i ∈ B, (p i / (1 - α) - q i) :=
      Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hq_int.1 i).2.le
    rw [Finset.sum_sub_distrib] at hdiff_nn
    have hC2 : C₂ = C₁ + (1 / (γ * (1 - α))) *
        ∑ i ∈ B, p i * (fermiDiracGrad p α q i + γ * F x i) := rfl
    nlinarith

/-- Convexity of the reduced block Bregman CVaR objective `blockBregmanCVaR p α γ q B F` on
`X_set`. -/
theorem convexOn_blockBregmanCVaR {n d : ℕ}
    {p : Fin n → ℝ} {α γ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {B : Finset (Fin n)}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    (hq : q ∈ cvarEnvelopeInt p α) (hX : Convex ℝ X_set)
    (hF : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i)) :
    ConvexOn ℝ X_set (blockBregmanCVaR p α γ q B F) := by
  have hjoint := convexOn_blockSubproblemObj B hp hα hγ hq hX hF
  refine ⟨hX, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  have hbdd₁₂ := bddBelow_range_blockSubproblemObj (B := B) hp hα hγ hq F (a • x₁ + b • x₂)
  obtain ⟨_, ⟨t₁, rfl⟩, ht₁⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (sInf (Set.range (blockSubproblemObj p α γ q B F x₁))) hε)
  obtain ⟨_, ⟨t₂, rfl⟩, ht₂⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
    (lt_add_of_pos_right (sInf (Set.range (blockSubproblemObj p α γ q B F x₂))) hε)
  have hstep1 : blockBregmanCVaR p α γ q B F (a • x₁ + b • x₂) ≤
      blockSubproblemObj p α γ q B F (a • x₁ + b • x₂) (a * t₁ + b * t₂) := by
    rw [blockBregmanCVaR_def]
    exact csInf_le hbdd₁₂ ⟨a * t₁ + b * t₂, rfl⟩
  have hstep2 := hjoint.2 (x := (x₁, t₁)) ⟨hx₁, mem_univ _⟩ (y := (x₂, t₂)) ⟨hx₂, mem_univ _⟩
    ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hstep2
  simp only [smul_eq_mul, blockBregmanCVaR_def] at hstep1 ⊢
  nlinarith

private theorem differentiableAt_blockSubproblemObj_t {n d : ℕ}
    {p : Fin n → ℝ} {α γ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {B : Finset (Fin n)}
    (hq : q ∈ cvarEnvelopeInt p α) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    DifferentiableAt ℝ (blockSubproblemObj p α γ q B F x) t := by
  have heq : blockSubproblemObj p α γ q B F x = fun s ↦
      s + (∑ i ∈ Bᶜ, q i * (F x i - s)) +
        (1 / (γ * (1 - α))) * ∑ i ∈ B, p i *
          Real.log (1 + Real.exp (fermiDiracGrad p α q i + γ * (F x i - s))) := by
    ext s
    rw [blockSubproblemObj_eq_sum (fun i ↦ ((mem_cvarEnvelopeInt_iff.mp hq).1 i).1.ne') B F x s]
    simp only [logexpComp_def]
  rw [heq]
  refine (differentiableAt_id.add (DifferentiableAt.fun_sum fun i _ ↦
    ((differentiableAt_const (F x i)).sub differentiableAt_id).const_mul (q i))).add ?_
  refine (DifferentiableAt.fun_sum fun i _ ↦ ?_).const_mul (1 / (γ * (1 - α)))
  have hlin : DifferentiableAt ℝ (fun s ↦ fermiDiracGrad p α q i + γ * (F x i - s)) t :=
    (differentiableAt_const _).add
      (((differentiableAt_const _).sub differentiableAt_id).const_mul γ)
  exact ((hasDerivAt_softplus _).differentiableAt.comp t hlin).const_mul (p i)

/-- Envelope subgradient property (Section 3.2 of `arXiv:2606.11515`): if `t_j` minimizes
`t ↦ blockSubproblemObj p α γ q B F x_j t` over `ℝ` and `g_j` is an `x`-subgradient of
`x ↦ blockSubproblemObj p α γ q B F x t_j` at `x_j` on `X_set`, then `g_j` is a subgradient of
the reduced objective `blockBregmanCVaR p α γ q B F` at `x_j` on `X_set`. -/
theorem blockSubproblemObj_envelope_subgradient {n d : ℕ}
    {p : Fin n → ℝ} {α γ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {B : Finset (Fin n)}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    (hq : q ∈ cvarEnvelopeInt p α) (hX : Convex ℝ X_set)
    (hF : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i))
    {x_j xStar g_j : EuclideanSpace ℝ (Fin d)} {t_j : ℝ}
    (hxj : x_j ∈ X_set) (hxStar : xStar ∈ X_set)
    (htj : IsMinOn (blockSubproblemObj p α γ q B F x_j) Set.univ t_j)
    (hgj : ∀ x ∈ X_set, blockSubproblemObj p α γ q B F x_j t_j + ⟪g_j, x - x_j⟫_ℝ ≤
      blockSubproblemObj p α γ q B F x t_j) :
    blockSubproblemObj p α γ q B F x_j t_j - blockBregmanCVaR p α γ q B F xStar ≤
      ⟪g_j, x_j - xStar⟫_ℝ := by
  have hjoint := convexOn_blockSubproblemObj B hp hα hγ hq hX hF
  have hderiv0 : HasDerivAt (blockSubproblemObj p α γ q B F x_j) 0 t_j := by
    have h0 := (htj.isLocalMin Filter.univ_mem).deriv_eq_zero
    rw [← h0]
    exact (differentiableAt_blockSubproblemObj_t hq F x_j t_j).hasDerivAt
  have hkey : ∀ t : ℝ, blockSubproblemObj p α γ q B F x_j t_j + ⟪g_j, xStar - x_j⟫_ℝ ≤
      blockSubproblemObj p α γ q B F xStar t := by
    intro t
    by_cases ht : t = t_j
    · subst ht; exact hgj xStar hxStar
    · let f := blockSubproblemObj p α γ q B F
      let u : ℝ := -(t - t_j)
      have hu : u ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr ht)
      have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ * (f x_j (t_j + s) - f x_j t_j))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa [slope_def_field, div_eq_inv_mul] using
          (hasDerivAt_iff_tendsto_slope_zero.mp hderiv0)
      let φ : ℝ → ℝ := fun ε ↦ (ε / (1 - ε)) * u
      have hφ_tendsto : Tendsto φ (𝓝[>] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun ε : ℝ ↦ (ε / (1 - ε)) * u) (𝓝 0) (𝓝 ((0 / (1 - 0)) * u)) :=
            ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)).mul
              continuousAt_const).tendsto
          exact (by simpa [φ] using h0 : Tendsto φ (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, φ]
          exact mul_ne_zero (div_ne_zero hε.1.ne' (sub_pos.mpr hε.2).ne') hu
      have hlim : Tendsto
          (fun ε : ℝ ↦ ((1 - ε) / ε) * (f x_j (t_j + φ ε) - f x_j t_j) + (f xStar t - f x_j t_j))
          (𝓝[>] 0) (𝓝 (0 + (f xStar t - f x_j t_j))) := by
        have hcomp := (hslope.comp hφ_tendsto).const_mul u
        have hcongr : (fun ε : ℝ ↦ u * ((φ ε)⁻¹ * (f x_j (t_j + φ ε) - f x_j t_j))) =ᶠ[𝓝[>] 0]
            fun ε : ℝ ↦ ((1 - ε) / ε) * (f x_j (t_j + φ ε) - f x_j t_j) := by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
          simp only [φ]
          field_simp [hu, (sub_pos.mpr hε.2).ne', hε.1.ne']
        have hlim0 : Tendsto
            (fun ε : ℝ ↦ ((1 - ε) / ε) * (f x_j (t_j + φ ε) - f x_j t_j))
            (𝓝[>] 0) (𝓝 0) := by
          simpa [mul_zero] using hcomp.congr' hcongr
        exact hlim0.add tendsto_const_nhds
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ⟪g_j, xStar - x_j⟫_ℝ ≤
            ((1 - ε) / ε) * (f x_j (t_j + φ ε) - f x_j t_j) + (f xStar t - f x_j t_j) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        have h1ε : 0 < 1 - ε := sub_pos.mpr hε.2
        have hsub := hgj ((1 - ε) • x_j + ε • xStar) (hX hxj hxStar h1ε.le hε.1.le (by ring))
        have hdiff_x : (1 - ε) • x_j + ε • xStar - x_j = ε • (xStar - x_j) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [hdiff_x, inner_smul_right] at hsub
        have ht_comb : (1 - ε) * (t_j + φ ε) + ε * t = t_j := by
          simp only [φ, u]; field_simp [h1ε.ne']; ring
        have hconv := hjoint.2 (x := (x_j, t_j + φ ε)) ⟨hxj, mem_univ _⟩
          (y := (xStar, t)) ⟨hxStar, mem_univ _⟩ h1ε.le hε.1.le (by ring)
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ht_comb] at hconv
        have hdiv := (le_div_iff₀' hε.1).mpr (show ε * ⟪g_j, xStar - x_j⟫_ℝ ≤
          (1 - ε) * (f x_j (t_j + φ ε) - f x_j t_j) + ε * (f xStar t - f x_j t_j) by linarith)
        have hrhs : ((1 - ε) * (f x_j (t_j + φ ε) - f x_j t_j) +
            ε * (f xStar t - f x_j t_j)) / ε =
            ((1 - ε) / ε) * (f x_j (t_j + φ ε) - f x_j t_j) + (f xStar t - f x_j t_j) := by
          field_simp [hε.1.ne']
        linarith
      linarith [ge_of_tendsto hlim hev]
  have hinf : blockSubproblemObj p α γ q B F x_j t_j + ⟪g_j, xStar - x_j⟫_ℝ ≤
      blockBregmanCVaR p α γ q B F xStar := by
    rw [blockBregmanCVaR_def]
    exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hkey t)
  have hneg : ⟪g_j, xStar - x_j⟫_ℝ = -⟪g_j, x_j - xStar⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

/-- If `xStar` minimizes `blockBregmanCVaR p α γ q B F` on `X_set`, then its value equals the
joint infimum of `blockSubproblemObj p α γ q B F` over `X_set × ℝ`. -/
theorem blockBregmanCVaR_min_eq_sInf {n d : ℕ}
    {p : Fin n → ℝ} {α γ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {B : Finset (Fin n)}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    (hq : q ∈ cvarEnvelopeInt p α) {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar_mem : xStar ∈ X_set)
    (hxStar_min : IsMinOn (blockBregmanCVaR p α γ q B F) X_set xStar) :
    blockBregmanCVaR p α γ q B F xStar =
      sInf {v : ℝ | ∃ x ∈ X_set, ∃ t : ℝ, blockSubproblemObj p α γ q B F x t = v} := by
  let S : Set ℝ := {v : ℝ | ∃ x ∈ X_set, ∃ t : ℝ, blockSubproblemObj p α γ q B F x t = v}
  have hS_ne : S.Nonempty := ⟨blockSubproblemObj p α γ q B F xStar 0, xStar, hxStar_mem, 0, rfl⟩
  have hlb : ∀ v ∈ S, blockBregmanCVaR p α γ q B F xStar ≤ v := by
    rintro v ⟨x, hx, t, rfl⟩
    calc blockBregmanCVaR p α γ q B F xStar
        ≤ blockBregmanCVaR p α γ q B F x := hxStar_min hx
      _ ≤ blockSubproblemObj p α γ q B F x t := by
          rw [blockBregmanCVaR_def]
          exact csInf_le (bddBelow_range_blockSubproblemObj hp hα hγ hq F x) ⟨t, rfl⟩
  refine le_antisymm (le_csInf hS_ne hlb) ?_
  rw [blockBregmanCVaR_def]
  exact le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨t, rfl⟩
    exact csInf_le ⟨blockBregmanCVaR p α γ q B F xStar, hlb⟩ ⟨xStar, hxStar_mem, t, rfl⟩)

/-! ### Conditional Expectation Orthogonality and Subproblem Convergence -/

/-- Zero-mean noise orthogonality: if `x` is `m`-strongly measurable and `g = μ[G | m]` on a
probability space, then `∫ ω, ⟪x ω - xStar, G ω - μ[G | m] ω⟫_ℝ ∂μ = 0`. -/
theorem integral_inner_sub_condExp_eq_zero {Ω : Type*} {d : ℕ}
    {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x G : Ω → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    (hx_meas : StronglyMeasurable[m] x) (hG_int : Integrable G μ)
    (hprodG : ∀ i : Fin d, Integrable (fun ω ↦ (x ω - xStar) i * G ω i) μ)
    (hprodg : ∀ i : Fin d, Integrable (fun ω ↦ (x ω - xStar) i * (μ[G | m]) ω i) μ) :
    ∫ ω, ⟪x ω - xStar, G ω - (μ[G | m]) ω⟫_ℝ ∂μ = 0 := by
  have : IsFiniteMeasure (μ.trim hm) := isFiniteMeasure_trim hm
  have hcoord : ∀ i : Fin d,
      ∫ ω, (x ω - xStar) i * G ω i ∂μ = ∫ ω, (x ω - xStar) i * (μ[G | m]) ω i ∂μ := by
    intro i
    let proj_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    let f_i : Ω → ℝ := fun ω ↦ (x ω - xStar) i
    let h_i : Ω → ℝ := fun ω ↦ G ω i
    have hf_meas : StronglyMeasurable[m] f_i :=
      proj_i.continuous.comp_stronglyMeasurable (hx_meas.sub stronglyMeasurable_const)
    have hGi_int : Integrable h_i μ := proj_i.integrable_comp hG_int
    have hcomm : (fun ω ↦ (μ[G | m]) ω i) =ᵐ[μ] μ[h_i | m] := proj_i.comp_condExp_comm hG_int
    have hpull : μ[f_i * h_i | m] =ᵐ[μ] f_i * μ[h_i | m] :=
      MeasureTheory.condExp_mul_of_stronglyMeasurable_left hf_meas (hprodG i) hGi_int
    have hae : μ[f_i * h_i | m] =ᵐ[μ] fun ω ↦ f_i ω * (μ[G | m]) ω i := by
      filter_upwards [hpull, hcomm] with ω h1 h2
      rw [h1, Pi.mul_apply, h2]
    calc ∫ ω, f_i ω * h_i ω ∂μ
        = ∫ ω, (f_i * h_i) ω ∂μ := rfl
      _ = ∫ ω, (μ[f_i * h_i | m]) ω ∂μ := (MeasureTheory.integral_condExp hm).symm
      _ = ∫ ω, f_i ω * (μ[G | m]) ω i ∂μ := integral_congr_ae hae
  have hinner_eq : (fun ω ↦ ⟪x ω - xStar, G ω - (μ[G | m]) ω⟫_ℝ) =
      fun ω ↦ ∑ i : Fin d, ((x ω - xStar) i * G ω i - (x ω - xStar) i * (μ[G | m]) ω i) := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; ring
  have hdiff_i : ∀ i : Fin d,
      Integrable (fun ω ↦ (x ω - xStar) i * G ω i - (x ω - xStar) i * (μ[G | m]) ω i) μ :=
    fun i ↦ (hprodG i).sub (hprodg i)
  rw [hinner_eq, integral_finset_sum_fun Finset.univ fun i _ ↦ hdiff_i i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_sub (hprodG i) (hprodg i), hcoord i, sub_self]

/-- Convenience form of `integral_inner_sub_condExp_eq_zero` when `‖x ω - xStar‖` is uniformly
bounded (e.g., by domain diameter `R`). -/
theorem integral_inner_sub_condExp_eq_zero_of_bdd {Ω : Type*} {d : ℕ}
    {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x G : Ω → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hx_meas : StronglyMeasurable[m] x) (hG_int : Integrable G μ)
    (hx_bdd : ∀ ω, ‖x ω - xStar‖ ≤ R) :
    ∫ ω, ⟪x ω - xStar, G ω - (μ[G | m]) ω⟫_ℝ ∂μ = 0 := by
  have hprod : ∀ {H : Ω → EuclideanSpace ℝ (Fin d)}, Integrable H μ →
      ∀ i : Fin d, Integrable (fun ω ↦ (x ω - xStar) i * H ω i) μ := by
    intro H hH i
    let proj_i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hxi_meas : AEStronglyMeasurable (fun ω ↦ (x ω - xStar) i) μ :=
      (proj_i.continuous.comp_stronglyMeasurable
        ((hx_meas.mono hm).sub stronglyMeasurable_const)).aestronglyMeasurable
    have hxi_bdd : ∀ᵐ ω ∂μ, ‖(x ω - xStar) i‖ ≤ R := Filter.Eventually.of_forall fun ω ↦
      le_trans (PiLp.norm_apply_le (x ω - xStar) i) (hx_bdd ω)
    exact (proj_i.integrable_comp hH).bdd_mul hxi_meas hxi_bdd
  exact integral_inner_sub_condExp_eq_zero hm μ hx_meas hG_int
    (hprod hG_int) (hprod integrable_condExp)

private theorem sum_telescoping_antitone_le {D β : ℕ → ℝ} {M : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD_nn : ∀ j ≤ T, 0 ≤ D j) (hD_le : ∀ j < T, D j ≤ M)
    (hβ_pos : ∀ j, 0 < β j) (hβ_anti : Antitone β) :
    ∑ j ∈ Finset.range T, (D j - D (j + 1)) / (2 * β j) ≤ M / (2 * β (T - 1)) := by
  have hstrong : ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ∑ j ∈ Finset.range k, (D j - D (j + 1)) / (2 * β j) ≤
        M / (2 * β (k - 1)) - D k / (2 * β (k - 1)) := by
    intro k hk hkT
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self]
        rw [sub_div]
        have hpos : 0 < 2 * β 0 := by linarith [hβ_pos 0]
        linarith [div_le_div_of_nonneg_right (hD_le 0 (by omega)) hpos.le]
      · have hih := ih (Nat.one_le_iff_ne_zero.mpr hm) (by omega)
        rw [Finset.sum_range_succ]
        have hinv_le : 1 / (2 * β (m - 1)) ≤ 1 / (2 * β m) :=
          one_div_le_one_div_of_le (by linarith [hβ_pos m]) (by linarith [hβ_anti (Nat.sub_le m 1)])
        have hmul := mul_le_mul_of_nonneg_left (hD_le m (by omega)) (sub_nonneg.mpr hinv_le)
        have halg1 : (D m - D (m + 1)) / (2 * β m) =
            (1 / (2 * β m)) * D m - D (m + 1) / (2 * β m) := by ring
        have halg2 : M / (2 * β (m - 1)) - D m / (2 * β (m - 1)) =
            (1 / (2 * β (m - 1))) * M - (1 / (2 * β (m - 1))) * D m := by ring
        have halg3 : M / (2 * β m) - D (m + 1) / (2 * β m) =
            (1 / (2 * β m)) * M - D (m + 1) / (2 * β m) := by ring
        simp only [Nat.add_sub_cancel]
        linarith
  have hDT_nn : 0 ≤ D T / (2 * β (T - 1)) :=
    div_nonneg (hD_nn T le_rfl) (by linarith [hβ_pos (T - 1)])
  linarith [hstrong T hT le_rfl]

/-- Repaired Theorem `th:convergencesubprob` (Section 3.2 of `arXiv:2606.11515`): ergodic-average
convergence bound for the projected stochastic subgradient method under positive **nonincreasing**
step sizes `β` (`Antitone β`). -/
theorem subproblem_convergence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n d : ℕ}
    {p : Fin n → ℝ} {α γ : ℝ} {q : EuclideanSpace ℝ (Fin n)} {B : Finset (Fin n)}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {R B_bound : ℝ} {T : ℕ}
    {β : ℕ → ℝ} {x G g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ → Ω → ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    (hq : q ∈ cvarEnvelopeInt p α)
    (hX_cl : IsClosed X_set) (hX_ne : X_set.Nonempty) (hX_conv : Convex ℝ X_set)
    (hF_conv : ∀ i, ConvexOn ℝ X_set (fun y ↦ F y i))
    (hxStar_mem : xStar ∈ X_set)
    (hT : 1 ≤ T) (hβ_pos : ∀ j, 0 < β j) (hβ_anti : Antitone β)
    (hx0 : ∀ ω, x 0 ω ∈ X_set)
    (hx_upd : ∀ j ω, x (j + 1) ω = Optimization.metricProj X_set (x j ω - β j • G j ω))
    (ht_min : ∀ j ω, IsMinOn (blockSubproblemObj p α γ q B F (x j ω)) Set.univ (t j ω))
    (hg_sub : ∀ j ω, ∀ y ∈ X_set,
      blockSubproblemObj p α γ q B F (x j ω) (t j ω) + ⟪g j ω, y - x j ω⟫_ℝ ≤
        blockSubproblemObj p α γ q B F y (t j ω))
    (hnoise : ∀ j < T, ∫ ω, ⟪x j ω - xStar, G j ω - g j ω⟫_ℝ ∂μ = 0)
    (hG_bnd : ∀ j < T, ∫ ω, ‖G j ω‖ ^ 2 ∂μ ≤ B_bound ^ 2)
    (hdom : ∀ y ∈ X_set, ‖y - xStar‖ ^ 2 ≤ R ^ 2)
    (hnorm_int : ∀ j ≤ T, Integrable (fun ω ↦ ‖x j ω - xStar‖ ^ 2) μ)
    (hGnorm_int : ∀ j < T, Integrable (fun ω ↦ ‖G j ω‖ ^ 2) μ)
    (hinnerG_int : ∀ j < T, Integrable (fun ω ↦ ⟪x j ω - xStar, G j ω⟫_ℝ) μ)
    (hinnerg_int : ∀ j < T, Integrable (fun ω ↦ ⟪x j ω - xStar, g j ω⟫_ℝ) μ)
    (hobj_int : ∀ j < T, Integrable (fun ω ↦ blockSubproblemObj p α γ q B F (x j ω) (t j ω)) μ)
    (havg_int : Integrable (fun ω ↦
      blockSubproblemObj p α γ q B F
        ((T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, x j ω)
        ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, t j ω)) μ) :
    ∫ ω, (blockSubproblemObj p α γ q B F
            ((T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, x j ω)
            ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, t j ω) -
          blockBregmanCVaR p α γ q B F xStar) ∂μ ≤
      R ^ 2 / (2 * (T : ℝ) * β (T - 1)) +
        (1 / (2 * (T : ℝ))) * ∑ j ∈ Finset.range T, β j * B_bound ^ 2 := by
  have hx_mem : ∀ j ω, x j ω ∈ X_set := by
    intro j
    induction j with
    | zero => exact hx0
    | succ k _ =>
      intro ω; rw [hx_upd k ω]; exact Optimization.metricProj_mem hX_ne hX_cl hX_conv _
  let D : ℕ → ℝ := fun j ↦ ∫ ω, ‖x j ω - xStar‖ ^ 2 ∂μ
  let fStar : ℝ := blockBregmanCVaR p α γ q B F xStar
  have hD_nn : ∀ j ≤ T, 0 ≤ D j := fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hD_le : ∀ j < T, D j ≤ R ^ 2 := fun j _ ↦ by
    calc D j ≤ ∫ _ : Ω, R ^ 2 ∂μ :=
          integral_mono (hnorm_int j (by omega)) (integrable_const _) fun ω ↦
            hdom (x j ω) (hx_mem j ω)
      _ = R ^ 2 := by simp
  have hstep : ∀ j < T,
      ∫ ω, (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) ∂μ ≤
        (D j - D (j + 1)) / (2 * β j) + (β j / 2) * B_bound ^ 2 := by
    intro j hj
    have hproj_pt : ∀ ω, ‖x (j + 1) ω - xStar‖ ^ 2 ≤
        ‖x j ω - xStar‖ ^ 2 - 2 * β j * ⟪x j ω - xStar, G j ω⟫_ℝ +
          β j ^ 2 * ‖G j ω‖ ^ 2 := by
      intro ω
      have hlip : ‖x (j + 1) ω - xStar‖ ≤ ‖(x j ω - β j • G j ω) - xStar‖ := by
        rw [hx_upd j ω]
        have h1 := (Optimization.lipschitzWith_one_metricProj X_set).dist_le_mul
          (x j ω - β j • G j ω) xStar
        rw [Optimization.metricProj_eq_self hxStar_mem] at h1
        simpa [dist_eq_norm] using h1
      have hsq : ‖x (j + 1) ω - xStar‖ ^ 2 ≤ ‖(x j ω - xStar) - β j • G j ω‖ ^ 2 := by
        have hsub_eq : (x j ω - β j • G j ω) - xStar = (x j ω - xStar) - β j • G j ω := by abel
        rw [← hsub_eq]; exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have hexp : ‖(x j ω - xStar) - β j • G j ω‖ ^ 2 =
          ‖x j ω - xStar‖ ^ 2 - 2 * β j * ⟪x j ω - xStar, G j ω⟫_ℝ +
            β j ^ 2 * ‖G j ω‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (hβ_pos j).le,
          mul_pow]; ring
      linarith
    have hsub_int : Integrable (fun ω ↦
        ‖x j ω - xStar‖ ^ 2 - 2 * β j * ⟪x j ω - xStar, G j ω⟫_ℝ) μ :=
      (hnorm_int j (by omega)).sub ((hinnerG_int j hj).const_mul (2 * β j))
    have hG2_int : Integrable (fun ω ↦ β j ^ 2 * ‖G j ω‖ ^ 2) μ :=
      (hGnorm_int j hj).const_mul (β j ^ 2)
    have hproj_int : D (j + 1) ≤
        D j - 2 * β j * (∫ ω, ⟪x j ω - xStar, G j ω⟫_ℝ ∂μ) +
          β j ^ 2 * (∫ ω, ‖G j ω‖ ^ 2 ∂μ) := by
      have hrhs_int : Integrable (fun ω ↦
          ‖x j ω - xStar‖ ^ 2 - 2 * β j * ⟪x j ω - xStar, G j ω⟫_ℝ +
            β j ^ 2 * ‖G j ω‖ ^ 2) μ := hsub_int.add hG2_int
      have hmono := integral_mono (hnorm_int (j + 1) (by omega)) hrhs_int hproj_pt
      have hrhs : ∫ ω, (‖x j ω - xStar‖ ^ 2 - 2 * β j * ⟪x j ω - xStar, G j ω⟫_ℝ +
            β j ^ 2 * ‖G j ω‖ ^ 2) ∂μ =
          D j - 2 * β j * (∫ ω, ⟪x j ω - xStar, G j ω⟫_ℝ ∂μ) +
            β j ^ 2 * (∫ ω, ‖G j ω‖ ^ 2 ∂μ) := by
        rw [integral_add hsub_int hG2_int,
          integral_sub (hnorm_int j (by omega)) ((hinnerG_int j hj).const_mul (2 * β j)),
          integral_const_mul, integral_const_mul]
      linarith
    have hinner_eq : ∫ ω, ⟪x j ω - xStar, G j ω⟫_ℝ ∂μ = ∫ ω, ⟪x j ω - xStar, g j ω⟫_ℝ ∂μ := by
      have hsub : ∫ ω, (⟪x j ω - xStar, G j ω⟫_ℝ - ⟪x j ω - xStar, g j ω⟫_ℝ) ∂μ = 0 := by
        simpa only [← inner_sub_right] using hnoise j hj
      rw [integral_sub (hinnerG_int j hj) (hinnerg_int j hj)] at hsub; linarith
    have henv_int : ∫ ω, (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) ∂μ ≤
        ∫ ω, ⟪x j ω - xStar, g j ω⟫_ℝ ∂μ :=
      integral_mono ((hobj_int j hj).sub (integrable_const _)) (hinnerg_int j hj) fun ω ↦ by
        rw [real_inner_comm]
        exact blockSubproblemObj_envelope_subgradient hp hα hγ hq hX_conv hF_conv
          (hx_mem j ω) hxStar_mem (ht_min j ω) (hg_sub j ω)
    have hβj : 0 < β j := hβ_pos j
    have hG2 := mul_le_mul_of_nonneg_left (hG_bnd j hj) (sq_nonneg (β j))
    have hdiv := (le_div_iff₀' (by linarith : 0 < 2 * β j)).mpr
      (show 2 * β j * ∫ ω, (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) ∂μ ≤
        (D j - D (j + 1)) + β j ^ 2 * B_bound ^ 2 by nlinarith)
    have hsimp : ((D j - D (j + 1)) + β j ^ 2 * B_bound ^ 2) / (2 * β j) =
        (D j - D (j + 1)) / (2 * β j) + (β j / 2) * B_bound ^ 2 := by field_simp [hβj.ne']
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjoint := convexOn_blockSubproblemObj B hp hα hγ hq hX_conv hF_conv
  have hjensen_pt : ∀ ω,
      blockSubproblemObj p α γ q B F
          ((T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, x j ω)
          ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, t j ω) - fStar ≤
        (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T,
          (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) := by
    intro ω
    have hj := hjoint.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹)
      (p := fun j ↦ (x j ω, t j ω)) (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hT_pos.ne'])
      (fun j _ ↦ ⟨hx_mem j ω, mem_univ _⟩)
    have hprod_sum : ∑ j ∈ Finset.range T, (T : ℝ)⁻¹ • (x j ω, t j ω) =
        ((T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, x j ω, (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, t j ω) :=
      Prod.ext (by rw [Prod.fst_sum, Finset.smul_sum]; simp)
        (by rw [Prod.snd_sum, Finset.mul_sum]; simp [smul_eq_mul])
    rw [hprod_sum] at hj
    have hrhs : ∑ j ∈ Finset.range T,
        (T : ℝ)⁻¹ • blockSubproblemObj p α γ q B F (x j ω) (t j ω) =
        (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, blockSubproblemObj p α γ q B F (x j ω) (t j ω) := by
      simp [Finset.mul_sum, smul_eq_mul]
    rw [hrhs] at hj
    have hconst : (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T,
        (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) =
        (T : ℝ)⁻¹ * (∑ j ∈ Finset.range T, blockSubproblemObj p α γ q B F (x j ω) (t j ω)) -
          fStar := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
      have h1 : (T : ℝ)⁻¹ * ((T : ℝ) * fStar) = fStar := by field_simp [hT_pos.ne']
      rw [h1]
    linarith
  have hjensen_int :
      ∫ ω, (blockSubproblemObj p α γ q B F
              ((T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, x j ω)
              ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, t j ω) - fStar) ∂μ ≤
        (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T,
          ∫ ω, (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) ∂μ := by
    have hdiff_int : ∀ j ∈ Finset.range T,
        Integrable (fun ω ↦ blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) μ :=
      fun j hj ↦ (hobj_int j (Finset.mem_range.mp hj)).sub (integrable_const _)
    have hint_sum : Integrable (fun ω ↦ (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T,
        (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar)) μ :=
      (integrable_finset_sum_fun (Finset.range T) hdiff_int).const_mul _
    calc ∫ ω, (blockSubproblemObj p α γ q B F
              ((T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, x j ω)
              ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, t j ω) - fStar) ∂μ
        ≤ ∫ ω, ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T,
              (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar)) ∂μ :=
          integral_mono (havg_int.sub (integrable_const _)) hint_sum hjensen_pt
      _ = (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T,
            ∫ ω, (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) ∂μ := by
          rw [integral_const_mul, integral_finset_sum_fun (Finset.range T) hdiff_int]
  have hsum_le : ∑ j ∈ Finset.range T,
      ∫ ω, (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) ∂μ ≤
      R ^ 2 / (2 * β (T - 1)) + ∑ j ∈ Finset.range T, (β j / 2) * B_bound ^ 2 := by
    calc ∑ j ∈ Finset.range T, ∫ ω, (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) ∂μ
        ≤ ∑ j ∈ Finset.range T, ((D j - D (j + 1)) / (2 * β j) + (β j / 2) * B_bound ^ 2) :=
          Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_range.mp hj)
      _ = (∑ j ∈ Finset.range T, (D j - D (j + 1)) / (2 * β j)) +
            ∑ j ∈ Finset.range T, (β j / 2) * B_bound ^ 2 := Finset.sum_add_distrib
      _ ≤ R ^ 2 / (2 * β (T - 1)) + ∑ j ∈ Finset.range T, (β j / 2) * B_bound ^ 2 := by
          linarith [sum_telescoping_antitone_le hT hD_nn hD_le hβ_pos hβ_anti]
  have hfinal_mul :
      (T : ℝ)⁻¹ * (R ^ 2 / (2 * β (T - 1)) + ∑ j ∈ Finset.range T, (β j / 2) * B_bound ^ 2) =
        R ^ 2 / (2 * (T : ℝ) * β (T - 1)) +
          (1 / (2 * (T : ℝ))) * ∑ j ∈ Finset.range T, β j * B_bound ^ 2 := by
    have hsum_half : ∑ j ∈ Finset.range T, (β j / 2) * B_bound ^ 2 =
        (1 / 2) * ∑ j ∈ Finset.range T, β j * B_bound ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_half]
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    have hβne : β (T - 1) ≠ 0 := (hβ_pos (T - 1)).ne'
    field_simp [hTne, hβne]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  calc ∫ ω, (blockSubproblemObj p α γ q B F
              ((T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, x j ω)
              ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, t j ω) - fStar) ∂μ
      ≤ (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T,
          ∫ ω, (blockSubproblemObj p α γ q B F (x j ω) (t j ω) - fStar) ∂μ := hjensen_int
    _ ≤ (T : ℝ)⁻¹ * (R ^ 2 / (2 * β (T - 1)) + ∑ j ∈ Finset.range T, (β j / 2) * B_bound ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = R ^ 2 / (2 * (T : ℝ) * β (T - 1)) +
          (1 / (2 * (T : ℝ))) * ∑ j ∈ Finset.range T, β j * B_bound ^ 2 := hfinal_mul

/-! ### Case 1 Counterexample Without Nonincreasing Step Sizes -/

private theorem two_log_two_add_le_two_log_one_add_exp (u : ℝ) :
    u + 2 * Real.log 2 ≤ 2 * Real.log (1 + Real.exp u) := by
  have he : 0 < Real.exp (u / 2) := Real.exp_pos (u / 2)
  have hsq : 0 ≤ (Real.exp (u / 2) - 1) ^ 2 := sq_nonneg _
  have hpow : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; ring_nf
  have hlog := Real.log_le_log (by positivity : 0 < 2 * Real.exp (u / 2))
    (show 2 * Real.exp (u / 2) ≤ 1 + Real.exp u by nlinarith)
  rw [Real.log_mul (by norm_num) he.ne', Real.log_exp] at hlog
  linarith

/-- Case 1 counterexample to `th:convergencesubprob` when `Antitone β` is omitted: on the genuine
`blockSubproblemObj` with `n = 2`, `d = 1`, `p = q = (1/2, 1/2)`, `α = 1/2`, `γ = 1`,
`X_set = [0, 1]`, `F x _ = x 0`, `R = B_bound = 1`, `T = 2`, `β 0 = 1/10`, `β 1 = 1/2`, every
stated hypothesis of `th:convergencesubprob` holds while the claimed ergodic bound strictly fails
(`19 / 20 > 13 / 20`). -/
theorem convergencesubprob_false_without_antitone :
    ∃ (p : Fin 2 → ℝ) (α γ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (B : Finset (Fin 2))
      (X_set : Set (EuclideanSpace ℝ (Fin 1))) (F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)) (R B_bound : ℝ) (T : ℕ) (β : ℕ → ℝ)
      (x G g : ℕ → Unit → EuclideanSpace ℝ (Fin 1)) (t : ℕ → Unit → ℝ),
      IsPositiveProbVec p ∧ α ∈ Set.Ioo 0 1 ∧ 0 < γ ∧ q ∈ cvarEnvelopeInt p α ∧
      IsClosed X_set ∧ X_set.Nonempty ∧ Convex ℝ X_set ∧
      (∀ i, ConvexOn ℝ X_set (fun y ↦ F y i)) ∧
      xStar ∈ X_set ∧ IsMinOn (blockBregmanCVaR p α γ q B F) X_set xStar ∧
      (∀ y ∈ X_set, ‖y - xStar‖ ^ 2 ≤ R ^ 2) ∧
      1 ≤ T ∧ (∀ j, 0 < β j) ∧
      (∀ ω, x 0 ω ∈ X_set) ∧
      (∀ j ω, x (j + 1) ω = Optimization.metricProj X_set (x j ω - β j • G j ω)) ∧
      (∀ j ω, IsMinOn (blockSubproblemObj p α γ q B F (x j ω)) Set.univ (t j ω)) ∧
      (∀ j ω, ∀ y ∈ X_set,
        blockSubproblemObj p α γ q B F (x j ω) (t j ω) + ⟪g j ω, y - x j ω⟫_ℝ ≤
          blockSubproblemObj p α γ q B F y (t j ω)) ∧
      (∀ j < T, ∫ ω, ⟪x j ω - xStar, G j ω - g j ω⟫_ℝ ∂(Measure.dirac ()) = 0) ∧
      (∀ j < T, ∫ ω, ‖G j ω‖ ^ 2 ∂(Measure.dirac ()) ≤ B_bound ^ 2) ∧
      R ^ 2 / (2 * (T : ℝ) * β (T - 1)) +
          (1 / (2 * (T : ℝ))) * ∑ j ∈ Finset.range T, β j * B_bound ^ 2 <
        ∫ ω, (blockSubproblemObj p α γ q B F
                ((T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, x j ω)
                ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, t j ω) -
              blockBregmanCVaR p α γ q B F xStar) ∂(Measure.dirac ()) := by
  let p : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  let α : ℝ := 1 / 2
  let γ : ℝ := 1
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 p
  let B : Finset (Fin 2) := Finset.univ
  let X_set : Set (EuclideanSpace ℝ (Fin 1)) := {y | 0 ≤ y 0 ∧ y 0 ≤ 1}
  let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun y _ ↦ y 0
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let R : ℝ := 1
  let B_bound : ℝ := 1
  let T : ℕ := 2
  let β : ℕ → ℝ := fun j ↦ if j = 0 then 1 / 10 else 1 / 2
  let G : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e1
  let g : ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ e1
  let x : ℕ → Unit → EuclideanSpace ℝ (Fin 1) :=
    Nat.rec (fun _ ↦ e1) (fun j prev ω ↦ Optimization.metricProj X_set (prev ω - β j • G j ω))
  let t : ℕ → Unit → ℝ := fun j ω ↦ x j ω 0
  have hp : IsPositiveProbVec p := by
    rw [isPositiveProbVec_iff]; exact ⟨fun _ ↦ by norm_num [p], by simp [p]⟩
  have hα : α ∈ Set.Ioo 0 1 := by norm_num [α]
  have hγ : 0 < γ := by norm_num [γ]
  have hq : q ∈ cvarEnvelopeInt p α := probVec_mem_cvarEnvelopeInt hp hα
  have hX_cl : IsClosed X_set := by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hX_conv : Convex ℝ X_set := by
    intro u hu v hv a b ha hb hab
    simp only [X_set, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    constructor <;> nlinarith
  have hobj_eval : ∀ y s, blockSubproblemObj p α γ q B F y s =
      s + 2 * Real.log (1 + Real.exp (y 0 - s)) := by
    intro y s
    rw [blockSubproblemObj_eq_sum (fun i ↦ by norm_num [q, p]) B F y s]
    simp only [B, Finset.compl_univ, Finset.sum_empty, add_zero, logexpComp_def,
      fermiDiracGrad_apply, p, q, α, γ, F]
    norm_num [Fin.sum_univ_two]; ring
  have hmin_t : ∀ y, IsMinOn (blockSubproblemObj p α γ q B F y) Set.univ (y 0) := by
    intro y s _
    change blockSubproblemObj p α γ q B F y (y 0) ≤ blockSubproblemObj p α γ q B F y s
    rw [hobj_eval, hobj_eval, sub_self, Real.exp_zero]
    have h1 := two_log_two_add_le_two_log_one_add_exp (y 0 - s)
    norm_num at h1 ⊢; linarith
  have hred_eval : ∀ y, blockBregmanCVaR p α γ q B F y = y 0 + 2 * Real.log 2 := by
    intro y
    rw [blockBregmanCVaR_def]
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
    · have hle := csInf_le (bddBelow_range_blockSubproblemObj (B := B) hp hα hγ hq F y) ⟨y 0, rfl⟩
      rw [hobj_eval, sub_self, Real.exp_zero] at hle; norm_num at hle ⊢; exact hle
    · rintro _ ⟨s, rfl⟩
      have hm := hmin_t y (mem_univ s)
      rw [hobj_eval, sub_self, Real.exp_zero] at hm; norm_num at hm ⊢; exact hm
  have hxStar_mem : xStar ∈ X_set := by simp [X_set, xStar]
  have hxStar_min : IsMinOn (blockBregmanCVaR p α γ q B F) X_set xStar := by
    intro y hy
    change blockBregmanCVaR p α γ q B F xStar ≤ blockBregmanCVaR p α γ q B F y
    rw [hred_eval, hred_eval]; simp only [xStar, PiLp.zero_apply]; linarith [hy.1]
  have hdom : ∀ y ∈ X_set, ‖y - xStar‖ ^ 2 ≤ R ^ 2 := by
    intro y hy
    have hns : ‖y - xStar‖ ^ 2 = (y 0) ^ 2 := by simp [xStar, EuclideanSpace.norm_sq_eq]
    rw [hns]; simp only [R]; nlinarith [hy.1, hy.2]
  have hsubg : ∀ j ω, ∀ y ∈ X_set,
      blockSubproblemObj p α γ q B F (x j ω) (t j ω) + ⟪g j ω, y - x j ω⟫_ℝ ≤
        blockSubproblemObj p α γ q B F y (t j ω) := by
    intro j ω y _
    rw [hobj_eval, hobj_eval]
    simp only [t, g, e1, PiLp.inner_apply, Fin.sum_univ_one, PiLp.sub_apply,
      RCLike.inner_apply, conj_trivial]
    have h1 := two_log_two_add_le_two_log_one_add_exp (y 0 - x j ω 0)
    rw [sub_self, Real.exp_zero]; norm_num at h1 ⊢; linarith
  have hx1_eq : x 1 () = x 0 () - β 0 • G 0 () := by
    change Optimization.metricProj X_set (x 0 () - β 0 • G 0 ()) = _
    refine Optimization.metricProj_eq_self ?_
    simp only [X_set, Set.mem_ofPred_eq, x, β, G, e1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num
  have hx0_val : x 0 () 0 = 1 := rfl
  have hx1_val : x 1 () 0 = 9 / 10 := by
    rw [hx1_eq]
    simp only [x, β, G, e1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; norm_num
  refine ⟨p, α, γ, q, B, X_set, F, xStar, R, B_bound, T, β, x, G, g, t,
    hp, hα, hγ, hq, hX_cl, ⟨xStar, hxStar_mem⟩, hX_conv,
    fun _ ↦ ⟨hX_conv, fun _ _ _ _ _ _ _ _ _ ↦ by simp [F, smul_eq_mul]⟩,
    hxStar_mem, hxStar_min, hdom,
    by norm_num [T], fun j ↦ by simp only [β]; split_ifs <;> norm_num,
    fun _ ↦ by simp [X_set, x, e1], fun _ _ ↦ rfl, fun j ω ↦ hmin_t (x j ω), hsubg,
    fun _ _ ↦ by simp [G, g],
    fun _ _ ↦ by simp [G, e1, B_bound, EuclideanSpace.norm_sq_eq], ?_⟩
  rw [integral_dirac, hobj_eval, hred_eval]
  have hxbar : ((T : ℝ)⁻¹ • ∑ j ∈ Finset.range T, x j ()) 0 = 19 / 20 := by
    simp only [T, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hx0_val, hx1_val]; norm_num
  have htbar : (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, t j () = 19 / 20 := by
    simp only [T, t, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hx0_val, hx1_val]; norm_num
  rw [hxbar, htbar, sub_self, Real.exp_zero]
  simp only [T, R, B_bound, β, xStar, PiLp.zero_apply, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  norm_num

/-! ### Appendix B: Deterministic and Mini-Batch CVaR Subgradient Constructions -/

/-- Weak duality for CVaR: for every `q ∈ cvarEnvelope p α` and every threshold `t ∈ ℝ`,
`discreteExpectation q X ≤ cvarPrimalObj p α X t`. -/
theorem discreteExpectation_le_cvarPrimalObj {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α) (X : Fin n → ℝ) (t : ℝ) :
    discreteExpectation q X ≤ cvarPrimalObj p α X t := by
  have hq' := mem_cvarEnvelope_iff.mp hq
  rw [discreteExpectation_apply, cvarPrimalObj_apply]
  have hdecomp : ∑ i : Fin n, q i * X i = t + ∑ i : Fin n, q i * (X i - t) := by
    have h1 : ∑ i : Fin n, q i * (X i - t) = (∑ i : Fin n, q i * X i) - (∑ i : Fin n, q i) * t := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hq'.2, one_mul] at h1; linarith
  rw [hdecomp, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
  have hqi := hq'.1 i
  calc q i * (X i - t)
      ≤ q i * max (X i - t) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hqi.1
    _ ≤ (p i / (1 - α)) * max (X i - t) 0 := mul_le_mul_of_nonneg_right hqi.2 (le_max_right _ _)
    _ = (1 - α)⁻¹ * (p i * max (X i - t) 0) := by ring

/-- `t ↦ cvarPrimalObj p α X t` is bounded below on `ℝ` whenever `IsPositiveProbVec p` and
`α ∈ Set.Ioo 0 1`. -/
theorem bddBelow_range_cvarPrimalObj {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (X : Fin n → ℝ) :
    BddBelow (Set.range (cvarPrimalObj p α X)) :=
  ⟨discreteExpectation (WithLp.toLp 2 p) X, by
    rintro _ ⟨t, rfl⟩
    exact discreteExpectation_le_cvarPrimalObj
      (cvarEnvelopeInt_subset_cvarEnvelope p α (probVec_mem_cvarEnvelopeInt hp hα)) X t⟩

/-- Weak duality for primal CVaR: `discreteExpectation q X ≤ cvarPrimal p α X` for every
`q ∈ cvarEnvelope p α`. -/
theorem discreteExpectation_le_cvarPrimal {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α) (X : Fin n → ℝ) :
    discreteExpectation q X ≤ cvarPrimal p α X := by
  rw [cvarPrimal_def]
  exact le_csInf (Set.range_nonempty _)
    (by rintro _ ⟨t, rfl⟩; exact discreteExpectation_le_cvarPrimalObj hq X t)

/-- Strong duality and quantile optimality from complementary slackness: if `q ∈ cvarEnvelope p α`
satisfies `q i = p i / (1 - α)` when `X i > tStar` and `q i = 0` when `X i < tStar`, then
`cvarPrimal p α X = discreteExpectation q X` and `tStar` minimizes `cvarPrimalObj p α X`. -/
theorem cvarPrimal_eq_discreteExpectation_of_complementary {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1)
    (hq : q ∈ cvarEnvelope p α) (X : Fin n → ℝ) (tStar : ℝ)
    (hq_gt : ∀ i, tStar < X i → q i = p i / (1 - α))
    (hq_lt : ∀ i, X i < tStar → q i = 0) :
    cvarPrimal p α X = discreteExpectation q X ∧
      IsMinOn (cvarPrimalObj p α X) Set.univ tStar := by
  have hq' := mem_cvarEnvelope_iff.mp hq
  have heq : discreteExpectation q X = cvarPrimalObj p α X tStar := by
    rw [discreteExpectation_apply, cvarPrimalObj_apply]
    have hdecomp : ∑ i : Fin n, q i * X i = tStar + ∑ i : Fin n, q i * (X i - tStar) := by
      have h1 : ∑ i : Fin n, q i * (X i - tStar) =
          (∑ i : Fin n, q i * X i) - (∑ i : Fin n, q i) * tStar := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hq'.2, one_mul] at h1; linarith
    rw [hdecomp, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (X i) tStar with hlt | heq_i | hgt
    · rw [hq_lt i hlt, zero_mul, max_eq_right (by linarith), mul_zero, mul_zero]
    · rw [heq_i, sub_self, mul_zero, max_self, mul_zero, mul_zero]
    · rw [hq_gt i hgt, max_eq_left (by linarith)]; ring
  have hle₁ := discreteExpectation_le_cvarPrimal hq X
  have hle₂ : cvarPrimal p α X ≤ cvarPrimalObj p α X tStar := by
    rw [cvarPrimal_def]
    exact csInf_le (bddBelow_range_cvarPrimalObj hp hα X) ⟨tStar, rfl⟩
  refine ⟨le_antisymm (by linarith) hle₁, fun t _ ↦ ?_⟩
  change cvarPrimalObj p α X tStar ≤ cvarPrimalObj p α X t
  rw [← heq]
  exact discreteExpectation_le_cvarPrimalObj hq X t

/-- Deterministic CVaR subgradient construction (Appendix B, eq. `eq:CVaR_subgrad` of
`arXiv:2606.11515`): if `q ∈ cvarEnvelope p α` satisfies complementary slackness with respect to
`tStar` and `g i` is a subgradient of `F · i` at `x`, then `∑ i, q i • g i` is a subgradient of
`y ↦ cvarPrimal p α (F y)` at `x`. -/
theorem cvar_subgradient_mem {n d : ℕ} {p : Fin n → ℝ} {α : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {tStar : ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α)
    (hq_gt : ∀ i, tStar < F x i → q i = p i / (1 - α))
    (hq_lt : ∀ i, F x i < tStar → q i = 0)
    {g : Fin n → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i y, F x i + ⟪g i, y - x⟫_ℝ ≤ F y i) :
    ∀ y : EuclideanSpace ℝ (Fin d),
      cvarPrimal p α (F x) + ⟪∑ i : Fin n, q i • g i, y - x⟫_ℝ ≤ cvarPrimal p α (F y) := by
  have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ ((mem_cvarEnvelope_iff.mp hq).1 i).1
  have hstrong := (cvarPrimal_eq_discreteExpectation_of_complementary hp hα hq (F x) tStar
    hq_gt hq_lt).1
  intro y
  calc cvarPrimal p α (F x) + ⟪∑ i : Fin n, q i • g i, y - x⟫_ℝ
      = (∑ i : Fin n, q i * F x i) + ∑ i : Fin n, q i * ⟪g i, y - x⟫_ℝ := by
        rw [hstrong, discreteExpectation_apply, sum_inner]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ inner_smul_left _ _ _
    _ = ∑ i : Fin n, q i * (F x i + ⟪g i, y - x⟫_ℝ) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin n, q i * F y i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg i y) (hq_nn i)
    _ = discreteExpectation q (F y) := (discreteExpectation_apply q (F y)).symm
    _ ≤ cvarPrimal p α (F y) := discreteExpectation_le_cvarPrimal hq (F y)

/-- Mini-batch stochastic CVaR subgradient construction (Appendix B, eq. `eq:CVaR_sub_stoch` of
`arXiv:2606.11515`): for any mini-batch `ξ : Fin m → Fin n` (`m ≥ 1`), uniform empirical weights
`1 / m`, and `qHat` in the empirical CVaR envelope satisfying complementary slackness at `tStar`,
`∑ j, qHat j • g j` is a subgradient of the empirical CVaR
`y ↦ cvarPrimal (fun _ : Fin m ↦ (m : ℝ)⁻¹) α (fun j ↦ F y (ξ j))` at `x`. -/
theorem cvar_minibatch_subgradient_mem {n m d : ℕ} (hm : 0 < m)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ} (ξ : Fin m → Fin n)
    {x : EuclideanSpace ℝ (Fin d)} {tStar : ℝ}
    {qHat : EuclideanSpace ℝ (Fin m)}
    (hqHat : qHat ∈ cvarEnvelope (fun _ : Fin m ↦ (m : ℝ)⁻¹) α)
    (hqHat_gt : ∀ j, tStar < F x (ξ j) → qHat j = ((1 - α) * (m : ℝ))⁻¹)
    (hqHat_lt : ∀ j, F x (ξ j) < tStar → qHat j = 0)
    {g : Fin m → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ j y, F x (ξ j) + ⟪g j, y - x⟫_ℝ ≤ F y (ξ j)) :
    ∀ y : EuclideanSpace ℝ (Fin d),
      cvarPrimal (fun _ : Fin m ↦ (m : ℝ)⁻¹) α (fun j ↦ F x (ξ j)) +
          ⟪∑ j : Fin m, qHat j • g j, y - x⟫_ℝ ≤
        cvarPrimal (fun _ : Fin m ↦ (m : ℝ)⁻¹) α (fun j ↦ F y (ξ j)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpHat : IsPositiveProbVec (fun _ : Fin m ↦ (m : ℝ)⁻¹) := by
    rw [isPositiveProbVec_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
  have hgt' : ∀ j, tStar < F x (ξ j) → qHat j = (m : ℝ)⁻¹ / (1 - α) := by
    intro j hj; rw [hqHat_gt j hj]
    field_simp [(sub_pos.mpr hα.2).ne', hm_pos.ne']
  exact cvar_subgradient_mem hpHat hα (F := fun y j ↦ F y (ξ j)) hqHat hgt' hqHat_lt hg

end Papers.arxiv_2606_11515

end
