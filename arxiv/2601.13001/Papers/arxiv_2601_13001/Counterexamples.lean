module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Jaron Skovsted Gundersen,
   Richard Heusdens, Qiongxiu Li, "When Is Distributed Nonlinear Aggregation Private? Optimality
   and Information-Theoretical Bounds", arXiv:2601.13001 (v1), https://arxiv.org/abs/2601.13001.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.KernelMutualInformation
public import Papers.arxiv_2601_13001.Protocol
public import Papers.arxiv_2601_13001.PDMMDynamics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Counterexamples to Unqualified Leakage Claims in `arXiv:2601.13001v1`

This module formalizes four explicit counterexamples showing that the unqualified statements of
Proposition 1, Proposition 2, Theorem 1 (equations (13) and (14)), and Theorem 2 in Yu, Gundersen,
Heusdens, and Li (`arXiv:2601.13001v1`) require additional non-degeneracy or
conditional-independence hypotheses.

## Main declarations

* `Papers.«arxiv-2601.13001».k3TieMaxProtocol`,
  `Papers.«arxiv-2601.13001».finalOutput_k3TieMaxProtocol`,
  `Papers.«arxiv-2601.13001».prop1_counterexample_with_ties`: exact maximum-consensus protocol on
  $K_3$ with $\mathcal{V}_c = \{2\}$ and tied Bernoulli$(1/2)$ inputs showing that when ties occur
  with positive probability, the adversary's mutual information leakage is $\frac{1}{2} \log 2 <
  \log 2$ and no function of the adversary's observation recovers the maximizer indicator vector.
* `Papers.«arxiv-2601.13001».k3TieMedProtocol`,
  `Papers.«arxiv-2601.13001».finalOutput_k3TieMedProtocol`,
  `Papers.«arxiv-2601.13001».prop2_counterexample_with_ties`: exact median-consensus protocol on
  $K_3$ with $\mathcal{V}_c = \{2\}$ and tied Bernoulli$(1/2)$ inputs showing that without pairwise
  distinctness, the adversary's leakage is $\frac{1}{2} \log 2 < \log 2$ and no function of the
  adversary's observation recovers the median order-comparison indicators.
* `Papers.«arxiv-2601.13001».thm1_eq12_counterexample_boundary_hit`: two-node PDMM maximum-consensus
  instance with independent deterministic initialization $Z^{(0)} \perp S$ where a boundary tie
  $u_0^{(0)} = S_0$ makes the adversary's observation deterministic ($I(S_0; \mathcal{O}) = 0$)
  while $I(S_0; Y_0) = \log 2 > 0$, refuting equation (13).
* `Papers.«arxiv-2601.13001».thm1_eq13_and_thm2_collider_counterexample`: two-node PDMM instance
  with genuinely independent random $Z^{(0)} \perp S$ and zero boundary hits anywhere where
  conditioning on the collider event $\{Y_0 = 1\}$ (respectively $\{Y_0 = 1, Y'_0 = 0\}$) induces
  positive conditional leakage $\log 3 - \frac{4}{3} \log 2 > 0$ despite a constant reduced
  variable vector, refuting equation (14) of Theorem 1 and the corresponding bound of Theorem 2.

## Source correspondence

From `main_with_app.tex` (`arXiv:2601.13001v1`):

* `\label{prop:max_leak}`, eq. (7), and `\label{app:proofs_max}` (Section III-C & Appendix A):
  `k3TieMaxProtocol`, `finalOutput_k3TieMaxProtocol`, `prop1_counterexample_with_ties`.
* `\label{prop:med_leak}`, eq. (8), and `\label{app:proofs_med}` (Section III-D & Appendix B):
  `k3TieMedProtocol`, `finalOutput_k3TieMedProtocol`, `prop2_counterexample_with_ties`.
* `\label{thm.max_prime}`, eqs. (12)–(14), and `\label{app:max_prime}` (Section IV-A & Appendix C):
  `thm1_eq12_counterexample_boundary_hit`, `thm1_eq13_and_thm2_collider_counterexample`.
* `\label{thm.med_l1}` (Section V-A): `thm1_eq13_and_thm2_collider_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_13001

section FiniteProbabilityHelpers
private lemma classical_decide_eq_true {p : Prop} (hp : p) :
    @decide p (Classical.propDecidable p) = true := by by_cases h : p <;> simp_all
private lemma classical_decide_eq_false {p : Prop} (hp : ¬ p) :
    @decide p (Classical.propDecidable p) = false := by by_cases h : p <;> simp_all
private lemma classical_decide_congr {p q : Prop} (h : p ↔ q) :
    @decide p (Classical.propDecidable p) = @decide q (Classical.propDecidable q) := by
  by_cases hp : p
  · rw [classical_decide_eq_true hp, classical_decide_eq_true (h.mp hp)]
  · rw [classical_decide_eq_false hp, classical_decide_eq_false (mt h.mpr hp)]

@[elab_as_elim]
private lemma fin2_cases {motive : Fin 2 → Prop} (h0 : motive 0) (h1 : motive 1) (i : Fin 2) :
    motive i := by
  rcases i with ⟨_ | _ | n, hn⟩
  · exact h0
  · exact h1
  · omega

@[elab_as_elim]
private lemma fin3_cases {motive : Fin 3 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (i : Fin 3) : motive i := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega
private lemma fin2_eq_iff {f g : Fin 2 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  ext i; induction i using fin2_cases
  · exact h0
  · exact h1

private noncomputable def boolProdUniform : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

private instance instIsProbabilityMeasureBoolProdUniform :
    IsProbabilityMeasure boolProdUniform := by
  dsimp only [boolProdUniform]; infer_instance
private lemma boolProdUniform_eq : uniformBoolMeasure.prod uniformBoolMeasure = boolProdUniform :=
  rfl
private lemma boolProdUniform_singleton (p : Bool × Bool) :
    boolProdUniform {p} = (4 : ℝ≥0∞)⁻¹ := by
  rcases p with ⟨b₁, b₂⟩
  rw [boolProdUniform, ← Set.singleton_prod_singleton, Measure.prod_prod,
    uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
    ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num
private lemma indepFun_fst_snd_boolProdUniform :
    IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd boolProdUniform := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hinter : (Prod.fst ⁻¹' s : Set (Bool × Bool)) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t := by
    ext ⟨a, b⟩; simp
  have h1 : (uniformBoolMeasure.prod uniformBoolMeasure) (Prod.fst ⁻¹' s) =
      uniformBoolMeasure s := by
    refine (Measure.fst_apply hs).symm.trans ?_; rw [Measure.fst_prod]
  have h2 : (uniformBoolMeasure.prod uniformBoolMeasure) (Prod.snd ⁻¹' t) =
      uniformBoolMeasure t := by
    refine (Measure.snd_apply ht).symm.trans ?_; rw [Measure.snd_prod]
  rw [hinter, boolProdUniform, Measure.prod_prod, h1, h2]
private lemma four_inv_add_four_inv : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
private lemma three_mul_four_inv_inv_mul_four_inv :
    (3 * (4 : ℝ≥0∞)⁻¹)⁻¹ * (4 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_inv, mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
private lemma one_sub_four_inv : (1 : ℝ≥0∞) - (4 : ℝ≥0∞)⁻¹ = 3 * (4 : ℝ≥0∞)⁻¹ := by
  rw [show (1 : ℝ≥0∞) = 3 * (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ by
    rw [← add_one_mul]; norm_num; exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm]
  exact ENNReal.add_sub_cancel_right (by simp)
private lemma boolProdUniform_map_fst : boolProdUniform.map Prod.fst = uniformBoolMeasure := by
  rw [boolProdUniform, Measure.map_fst_prod, measure_univ, one_smul]
private lemma boolProdUniform_map_snd : boolProdUniform.map Prod.snd = uniformBoolMeasure := by
  rw [boolProdUniform, Measure.map_snd_prod, measure_univ, one_smul]
private lemma mutualInfoRV_const_right {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} (hX : Measurable X)
    (y₀ : β) (P : Measure Ω) [IsProbabilityMeasure P] :
    mutualInfoRV X (fun _ ↦ y₀) P = 0 := by
  have hprod : P.map (fun ω ↦ (X ω, y₀)) = (P.map X).prod (Measure.dirac y₀) := by
    refine (Measure.prod_eq fun {A} {B} hA hB ↦ ?_).symm
    rw [Measure.map_apply (hX.prodMk measurable_const) (hA.prod hB),
      Measure.dirac_apply' y₀ hB, Measure.map_apply hX hA]
    by_cases hy : y₀ ∈ B
    · rw [show (fun ω ↦ (X ω, y₀)) ⁻¹' (A ×ˢ B) = X ⁻¹' A by ext ω; simp [hy],
        indicator_of_mem hy, Pi.one_apply, mul_one]
    · rw [show (fun ω ↦ (X ω, y₀)) ⁻¹' (A ×ˢ B) = ∅ by ext ω; simp [hy],
        indicator_of_notMem hy, mul_zero, measure_empty]
  rw [mutualInfoRV_def, hprod, mutualInfo_prod]
private lemma mutualInfoRV_const_ae {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} (hX : Measurable X)
    {Y : Ω → β} (y₀ : β) {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ᵐ ω ∂P, Y ω = y₀) : mutualInfoRV X Y P = 0 := by
  rw [kernelMutualInfoRV_congr_ae Filter.EventuallyEq.rfl hY]
  exact mutualInfoRV_const_right hX y₀ P
private lemma mutualInfoRV_cond_const_on {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} (hX : Measurable X)
    {Y : Ω → β} {y₀ : β} {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) (hPE : P E ≠ 0) (hY : ∀ ω ∈ E, Y ω = y₀) :
    mutualInfoRV X Y (P[|E]) = 0 := by
  have _ : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure hPE
  refine mutualInfoRV_const_ae hX y₀ ?_
  rw [ae_iff, cond_apply hE P, show E ∩ {ω | ¬ Y ω = y₀} = ∅ by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
    exact hY ω, measure_empty, mul_zero]
private lemma mutualInfoRV_eq_log2_of_comp_bool {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {Y : Ω → β}
    (hY : Measurable Y) {g : β → ℝ} (hg : Measurable g) (hcomp : ∀ ω, g (Y ω) = X ω)
    {b : Ω → Bool} (hb_meas : Measurable b) (hb_law : P.map b = uniformBoolMeasure)
    {c₀ c₁ : ℝ} (hc : c₀ ≠ c₁) (hX : ∀ ω, X ω = if b ω then c₁ else c₀) :
    mutualInfoRV X Y P = ENNReal.ofReal (Real.log 2) := by
  have hX_meas : Measurable X := by
    have heq : X = g ∘ Y := (funext hcomp).symm; rw [heq]; exact hg.comp hY
  have hself : mutualInfoRV X Y P = mutualInfoRV X X P :=
    kernelMutualInfoRV_eq_self_of_comp hY.aemeasurable hg (ae_of_all P hcomp)
  let f : ℝ → Bool := fun r ↦ if r = c₁ then true else false
  have hf : Measurable f :=
    Measurable.ite (measurableSet_singleton c₁) measurable_const measurable_const
  let f' : Bool → ℝ := fun x ↦ if x then c₁ else c₀
  have hfX : ∀ ω, f (X ω) = b ω := fun ω ↦ by rw [hX ω]; cases b ω <;> simp [f, hc]
  have hXX : mutualInfoRV b b P = mutualInfoRV X X P :=
    kernelMutualInfoRV_eq_of_comp_ae (f' := f') (g' := f') hX_meas.aemeasurable hX_meas.aemeasurable
      hf hf Measurable.of_discrete Measurable.of_discrete
      (ae_of_all P hfX) (ae_of_all P hfX)
      (ae_of_all P fun ω ↦ (hX ω).symm) (ae_of_all P fun ω ↦ (hX ω).symm)
  have hdiag : P.map (fun ω ↦ (b ω, b ω)) = diagonalBoolMeasure := by
    rw [show (fun ω ↦ (b ω, b ω)) = (fun x : Bool ↦ (x, x)) ∘ b from rfl,
      ← Measure.map_map (by fun_prop) hb_meas, hb_law, diagonalBoolMeasure_def]
  rw [hself, ← hXX, mutualInfoRV_def, hdiag, mutualInfo_diagonalBoolMeasure]
private lemma boolFin3_fst_eq {μ : Measure (Bool × Fin 3)} (b : Bool) :
    μ.fst {b} = μ {(b, 0)} + μ {(b, 1)} + μ {(b, 2)} := by
  rw [Measure.fst_apply (measurableSet_singleton b)]
  have hpre : (Prod.fst ⁻¹' {b} : Set (Bool × Fin 3)) = {(b, 0)} ∪ ({(b, 1)} ∪ {(b, 2)}) := by
    ext ⟨x, k⟩; simp only [mem_preimage, mem_singleton_iff, mem_union, Prod.mk.injEq]
    induction k using fin3_cases <;> simp
  have hdisj : Disjoint ({(b, 0)} : Set (Bool × Fin 3)) ({(b, 1)} ∪ {(b, 2)}) := by
    rw [Set.disjoint_left]; intro p hp1 hp2
    simp only [mem_singleton_iff, mem_union] at hp1 hp2; rcases hp2 with rfl | rfl <;> simp at hp1
  rw [hpre, measure_union hdisj (by measurability),
    measure_union (by simp : Disjoint ({(b, 1)} : Set (Bool × Fin 3)) {(b, 2)})
      (measurableSet_singleton _), add_assoc]
private lemma boolFin3_snd_eq {μ : Measure (Bool × Fin 3)} (k : Fin 3) :
    μ.snd {k} = μ {(false, k)} + μ {(true, k)} := by
  rw [Measure.snd_apply (measurableSet_singleton k),
    show (Prod.snd ⁻¹' {k} : Set (Bool × Fin 3)) = {(false, k)} ∪ {(true, k)} by
      ext ⟨x, y⟩; cases x <;> simp, measure_union (by simp) (measurableSet_singleton _)]
private lemma mutualInfo_boolFin3_halfLog2 {μ : Measure (Bool × Fin 3)} [IsProbabilityMeasure μ]
    (h00 : μ {(false, 0)} = (4 : ℝ≥0∞)⁻¹) (h10 : μ {(true, 0)} = 0)
    (h01 : μ {(false, 1)} = 0) (h11 : μ {(true, 1)} = (4 : ℝ≥0∞)⁻¹)
    (h02 : μ {(false, 2)} = (4 : ℝ≥0∞)⁻¹) (h12 : μ {(true, 2)} = (4 : ℝ≥0∞)⁻¹) :
    mutualInfo μ = ENNReal.ofReal ((1 / 2) * Real.log 2) := by
  have hfst_f : μ.fst {false} = (2 : ℝ≥0∞)⁻¹ := by
    rw [boolFin3_fst_eq, h00, h01, h02, add_zero, four_inv_add_four_inv]
  have hfst_t : μ.fst {true} = (2 : ℝ≥0∞)⁻¹ := by
    rw [boolFin3_fst_eq, h10, h11, h12, zero_add, four_inv_add_four_inv]
  have hsnd_0 : μ.snd {0} = (4 : ℝ≥0∞)⁻¹ := by rw [boolFin3_snd_eq, h00, h10, add_zero]
  have hsnd_1 : μ.snd {1} = (4 : ℝ≥0∞)⁻¹ := by rw [boolFin3_snd_eq, h01, h11, zero_add]
  have hsnd_2 : μ.snd {2} = (2 : ℝ≥0∞)⁻¹ := by
    rw [boolFin3_snd_eq, h02, h12, four_inv_add_four_inv]
  have hprod_val : ∀ (b : Bool) (k : Fin 3),
      (μ.fst.prod μ.snd) {(b, k)} = μ.fst {b} * μ.snd {k} := fun b k ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hprod_ne : ∀ p : Bool × Fin 3, (μ.fst.prod μ.snd) {p} ≠ 0 := by
    rintro ⟨b, k⟩; rw [hprod_val]
    cases b <;> induction k using fin3_cases <;> simp [hfst_f, hfst_t, hsnd_0, hsnd_1, hsnd_2]
  rw [mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hprod_ne]
  have h2 : (2 : ℝ≥0∞)⁻¹.toReal = 1 / 2 := by norm_num
  have h4 : (4 : ℝ≥0∞)⁻¹.toReal = 1 / 4 := by norm_num
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    Measure.real, hprod_val, ENNReal.toReal_mul, h00, h10, h01, h11, h02, h12,
    hfst_f, hfst_t, hsnd_0, hsnd_1, hsnd_2, h2, h4,
    measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  congr 1; norm_num; ring
private lemma boolProd_fst_eq {μ : Measure (Bool × Bool)} (b : Bool) :
    μ.fst {b} = μ {(b, false)} + μ {(b, true)} := by
  rw [Measure.fst_apply (measurableSet_singleton b),
    show (Prod.fst ⁻¹' {b} : Set (Bool × Bool)) = {(b, false)} ∪ {(b, true)} by
      ext ⟨x, y⟩; cases y <;> simp, measure_union (by simp) (measurableSet_singleton _)]
private lemma boolProd_snd_eq {μ : Measure (Bool × Bool)} (b : Bool) :
    μ.snd {b} = μ {(false, b)} + μ {(true, b)} := by
  rw [Measure.snd_apply (measurableSet_singleton b),
    show (Prod.snd ⁻¹' {b} : Set (Bool × Bool)) = {(false, b)} ∪ {(true, b)} by
      ext ⟨x, y⟩; cases x <;> simp, measure_union (by simp) (measurableSet_singleton _)]
private lemma mutualInfo_boolProd_collider {μ : Measure (Bool × Bool)} [IsProbabilityMeasure μ]
    (hff : μ {(false, false)} = (3 : ℝ≥0∞)⁻¹) (hft : μ {(false, true)} = (3 : ℝ≥0∞)⁻¹)
    (htf : μ {(true, false)} = 0) (htt : μ {(true, true)} = (3 : ℝ≥0∞)⁻¹) :
    mutualInfo μ = ENNReal.ofReal (Real.log 3 - (4 / 3) * Real.log 2) := by
  have hfst_f : μ.fst {false} = 2 * (3 : ℝ≥0∞)⁻¹ := by rw [boolProd_fst_eq, hff, hft, two_mul]
  have hfst_t : μ.fst {true} = (3 : ℝ≥0∞)⁻¹ := by rw [boolProd_fst_eq, htf, htt, zero_add]
  have hsnd_f : μ.snd {false} = (3 : ℝ≥0∞)⁻¹ := by rw [boolProd_snd_eq, hff, htf, add_zero]
  have hsnd_t : μ.snd {true} = 2 * (3 : ℝ≥0∞)⁻¹ := by rw [boolProd_snd_eq, hft, htt, two_mul]
  have hprod_val : ∀ b₁ b₂ : Bool,
      (μ.fst.prod μ.snd) {(b₁, b₂)} = μ.fst {b₁} * μ.snd {b₂} := fun b₁ b₂ ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hprod_ne : ∀ p : Bool × Bool, (μ.fst.prod μ.snd) {p} ≠ 0 := by
    rintro ⟨b₁, b₂⟩; rw [hprod_val]; cases b₁ <;> cases b₂ <;> simp [hfst_f, hfst_t, hsnd_f, hsnd_t]
  rw [mutualInfo_def, TauCeti.klDiv_eq_ofReal_sum_log_singleton hprod_ne]
  have h3 : (3 : ℝ≥0∞)⁻¹.toReal = 3⁻¹ := by simp
  have h23 : (2 * (3 : ℝ≥0∞)⁻¹).toReal = 2 * 3⁻¹ := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, h3]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool,
    Measure.real, hprod_val, ENNReal.toReal_mul, ENNReal.toReal_zero, hff, hft, htf, htt,
    hfst_f, hfst_t, hsnd_f, hsnd_t, h3, h23,
    zero_mul, add_zero, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  congr 1
  have hr1 : (3 : ℝ)⁻¹ / (2 * 3⁻¹ * 3⁻¹) = 3 / 2 := by norm_num
  have hr2 : (3 : ℝ)⁻¹ / (2 * 3⁻¹ * (2 * 3⁻¹)) = 3 / 4 := by norm_num
  have hr3 : (3 : ℝ)⁻¹ / (3⁻¹ * (2 * 3⁻¹)) = 3 / 2 := by norm_num
  have hlog32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog34 : Real.log (3 / 4) = Real.log 3 - Real.log 4 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hr1, hr2, hr3, hlog32, hlog34, hlog4]; ring
private lemma log_three_sub_four_thirds_log_two_pos :
    0 < Real.log 3 - (4 / 3 : ℝ) * Real.log 2 := by
  have hlt : Real.log (2 ^ 4) < Real.log (3 ^ 3) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlt; push_cast at hlt; linarith
private lemma boolProdUniform_preimage_boolFin3
    {X : Bool × Bool → Bool} {Y : Bool × Bool → Fin 3} (flip : Bool)
    (hff : (X (if flip then (false, true) else (false, false)),
      Y (if flip then (false, true) else (false, false))) = (false, 0))
    (hft : (X (if flip then (true, true) else (false, true)),
      Y (if flip then (true, true) else (false, true))) = (true, 1))
    (htf : (X (if flip then (false, false) else (true, false)),
      Y (if flip then (false, false) else (true, false))) = (false, 2))
    (htt : (X (if flip then (true, false) else (true, true)),
      Y (if flip then (true, false) else (true, true))) = (true, 2)) :
    mutualInfo (boolProdUniform.map fun ω ↦ (X ω, Y ω)) =
      ENNReal.ofReal ((1 / 2) * Real.log 2) := by
  have hprob : IsProbabilityMeasure (boolProdUniform.map fun ω ↦ (X ω, Y ω)) :=
    ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp⟩
  let φ : Bool × Bool → Bool × Bool := fun ω ↦ if flip then (ω.2, !ω.1) else ω
  let ψ : Bool × Bool → Bool × Bool := fun ω ↦ if flip then (!ω.2, ω.1) else ω
  have hφψ : ∀ ω, φ (ψ ω) = ω := fun ω ↦ by
    cases flip <;> rcases ω with ⟨b₁, b₂⟩ <;> cases b₁ <;> cases b₂ <;> rfl
  have hff' : (X (φ (false, false)), Y (φ (false, false))) = (false, 0) := by
    cases flip <;> (dsimp only [φ]; exact hff)
  have hft' : (X (φ (false, true)), Y (φ (false, true))) = (true, 1) := by
    cases flip <;> (dsimp only [φ]; exact hft)
  have htf' : (X (φ (true, false)), Y (φ (true, false))) = (false, 2) := by
    cases flip <;> (dsimp only [φ]; exact htf)
  have htt' : (X (φ (true, true)), Y (φ (true, true))) = (true, 2) := by
    cases flip <;> (dsimp only [φ]; exact htt)
  let val : Bool × Bool → Bool × Fin 3 :=
    fun u ↦ if u.1 then (u.2, 2) else if u.2 then (true, 1) else (false, 0)
  have hval : ∀ u, (X (φ u), Y (φ u)) = val u := by
    rintro ⟨_ | _, _ | _⟩
    · exact hff'
    · exact hft'
    · exact htf'
    · exact htt'
  have h_inj : ∀ u v, (X (φ u), Y (φ u)) = (X (φ v), Y (φ v)) → u = v := by
    intro u v huv; rw [hval u, hval v] at huv
    rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;> simp [val] at huv <;> rfl
  have hpre_eq : ∀ (b₁ b₂ : Bool) (p : Bool × Fin 3),
      (X (φ (b₁, b₂)), Y (φ (b₁, b₂))) = p → (fun ω ↦ (X ω, Y ω)) ⁻¹' {p} = {φ (b₁, b₂)} := by
    intro b₁ b₂ p hp; ext ω
    rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, ← hp]
    refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
    have hψ : ψ ω = (b₁, b₂) := h_inj (ψ ω) (b₁, b₂) (by rwa [hφψ ω])
    rw [← hφψ ω, hψ]
  have hsurj : ∀ ω, (X ω, Y ω) = val (ψ ω) := fun ω ↦ by rw [← hval (ψ ω), hφψ ω]
  have hsing : ∀ p : Bool × Fin 3, (boolProdUniform.map fun ω ↦ (X ω, Y ω)) {p} =
      if p = (false, 0) ∨ p = (true, 1) ∨ p = (false, 2) ∨ p = (true, 2) then
        (4 : ℝ≥0∞)⁻¹ else 0 := by
    intro p; rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton p)]
    by_cases hp : p = (false, 0) ∨ p = (true, 1) ∨ p = (false, 2) ∨ p = (true, 2)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      rcases hp with rfl | rfl | rfl | rfl
      · rw [hpre_eq false false _ hff', boolProdUniform_singleton]
      · rw [hpre_eq false true _ hft', boolProdUniform_singleton]
      · rw [hpre_eq true false _ htf', boolProdUniform_singleton]
      · rw [hpre_eq true true _ htt', boolProdUniform_singleton]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' {p} = ∅ := by
        ext ω; rw [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false, hsurj ω]
        rcases ψ ω with ⟨_ | _, _ | _⟩ <;> simp only [val] <;> intro h <;> apply hp <;>
          subst h <;> simp
      rw [hpre, measure_empty]
  refine mutualInfo_boolFin3_halfLog2 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [hsing] <;> simp
private lemma mutualInfoRV_bool_obs_fin3 {Obs : Type*} [MeasurableSpace Obs]
    {X : Bool × Bool → ℝ} {Y : Bool × Bool → Obs}
    (X' : Bool × Bool → Bool) (Y' : Bool × Bool → Fin 3) (flip : Bool)
    (hX : ∀ ω, X ω = if X' ω then 1 else 0)
    (g : Obs → Fin 3) (hg : Measurable g) (hgY : ∀ ω, g (Y ω) = Y' ω)
    (g' : Fin 3 → Obs) (hg'Y : ∀ ω, g' (Y' ω) = Y ω)
    (hff : (X' (if flip then (false, true) else (false, false)),
      Y' (if flip then (false, true) else (false, false))) = (false, 0))
    (hft : (X' (if flip then (true, true) else (false, true)),
      Y' (if flip then (true, true) else (false, true))) = (true, 1))
    (htf : (X' (if flip then (false, false) else (true, false)),
      Y' (if flip then (false, false) else (true, false))) = (false, 2))
    (htt : (X' (if flip then (true, false) else (true, true)),
      Y' (if flip then (true, false) else (true, true))) = (true, 2)) :
    mutualInfoRV X Y boolProdUniform = ENNReal.ofReal ((1 / 2) * Real.log 2) := by
  let f : ℝ → Bool := fun r ↦ if r = 1 then true else false
  have hf : Measurable f :=
    Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
  let f' : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hfX : ∀ ω, f (X ω) = X' ω := fun ω ↦ by rw [hX ω]; cases X' ω <;> simp [f]
  have heq := kernelMutualInfoRV_eq_of_comp_ae (X := X) (Y := Y) (X' := X') (Y' := Y') (f' := f')
    (P := boolProdUniform) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    hf hg Measurable.of_discrete Measurable.of_discrete
    (ae_of_all boolProdUniform hfX) (ae_of_all boolProdUniform hgY)
    (ae_of_all boolProdUniform fun ω ↦ (hX ω).symm) (ae_of_all boolProdUniform hg'Y)
  rw [← heq, mutualInfoRV_def]
  exact boolProdUniform_preimage_boolFin3 flip hff hft htf htt
end FiniteProbabilityHelpers

section TieCounterexamples
private lemma measurable_hist_entry {i : Fin 3} (t : Fin 2)
    (nb : (completeGraph (Fin 3)).neighborFinset i) :
    Measurable (fun p : ℝ × Unit ×
      (∀ _ : Fin 2, (completeGraph (Fin 3)).neighborFinset i → ℝ) ↦ p.2.2 t nb) :=
  (measurable_pi_apply nb).comp ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
private lemma measurable_hist_prefix_entry {i : Fin 3} {t : Fin 2} (t₀ : Fin t)
    (nb : (completeGraph (Fin 3)).neighborFinset i) :
    Measurable (fun p : ℝ × Unit ×
      (∀ _ : Fin t, (completeGraph (Fin 3)).neighborFinset i → ℝ) ↦ p.2.2 t₀ nb) :=
  (measurable_pi_apply nb).comp ((measurable_pi_apply t₀).comp (measurable_snd.comp measurable_snd))

private noncomputable def k3TieMaxSendMsg (t : Fin 2) (i : Fin 3) (s_i : ℝ) (_ : Unit)
    (hist : ∀ _ : Fin t, (completeGraph (Fin 3)).neighborFinset i → ℝ) :
    (completeGraph (Fin 3)).neighborFinset i → ℝ :=
  if ht : t.1 = 0 then
    fun _ ↦ if i = 1 then 0 else s_i
  else
    if hi : i = 1 then
      fun _ ↦ max (hist ⟨0, by omega⟩ ⟨0, by rw [hi]; decide⟩) s_i
    else
      fun _ ↦ 0

private noncomputable def k3TieMaxOutput (i : Fin 3) (s_i : ℝ) (_ : Unit)
    (fullHist : ∀ _ : Fin 2, (completeGraph (Fin 3)).neighborFinset i → ℝ) : ℝ :=
  if hi0 : i = 0 then
    max (max s_i (fullHist 1 ⟨1, by rw [hi0]; decide⟩)) (fullHist 0 ⟨2, by rw [hi0]; decide⟩)
  else if hi1 : i = 1 then
    max (max (fullHist 0 ⟨0, by rw [hi1]; decide⟩) s_i) (fullHist 0 ⟨2, by rw [hi1]; decide⟩)
  else
    have hi2 : i = 2 := by fin_cases i <;> simp_all
    max (max (fullHist 0 ⟨0, by rw [hi2]; decide⟩) (fullHist 1 ⟨1, by rw [hi2]; decide⟩)) s_i

/-- Two-round exact maximum-consensus protocol on $K_3$ in which node `1` suppresses its input in
round `0` and broadcasts $\max(s_0, s_1)$ in round `1`, allowing tied maxima between nodes `0` and
`1` to remain indistinguishable to an adversary corrupting node `2`. -/
noncomputable def k3TieMaxProtocol :
    DistributedProtocol (Fin 3) (completeGraph (Fin 3)) ℝ (fun _ ↦ Unit) 1 where
  sendMsg := k3TieMaxSendMsg
  output := k3TieMaxOutput
  measurable_sendMsg t i := by
    by_cases ht : t.1 = 0
    · simp only [k3TieMaxSendMsg, ht, ↓reduceDIte]
      by_cases hi : i = 1
      · simp only [hi, ↓reduceIte]; exact measurable_const
      · simp only [hi, ↓reduceIte]; exact measurable_pi_iff.mpr fun _ ↦ measurable_fst
    · simp only [k3TieMaxSendMsg, ht, ↓reduceDIte]
      by_cases hi : i = 1
      · simp only [hi, ↓reduceDIte]
        exact measurable_pi_iff.mpr fun _ ↦
          (measurable_hist_prefix_entry ⟨0, by omega⟩ ⟨0, by rw [hi]; decide⟩).max measurable_fst
      · simp only [hi, ↓reduceDIte]; exact measurable_const
  measurable_output i := by
    induction i using fin3_cases
    · rw [show k3TieMaxOutput 0 = fun s_i _ fullHist ↦
          max (max s_i (fullHist 1 ⟨1, by decide⟩)) (fullHist 0 ⟨2, by decide⟩) by
        funext s_i r fullHist; simp [k3TieMaxOutput]]
      exact (measurable_fst.max (measurable_hist_entry 1 ⟨1, by decide⟩)).max
        (measurable_hist_entry 0 ⟨2, by decide⟩)
    · rw [show k3TieMaxOutput 1 = fun s_i _ fullHist ↦
          max (max (fullHist 0 ⟨0, by decide⟩) s_i) (fullHist 0 ⟨2, by decide⟩) by
        funext s_i r fullHist; simp [k3TieMaxOutput]]
      exact ((measurable_hist_entry 0 ⟨0, by decide⟩).max measurable_fst).max
        (measurable_hist_entry 0 ⟨2, by decide⟩)
    · rw [show k3TieMaxOutput 2 = fun s_i _ fullHist ↦
          max (max (fullHist 0 ⟨0, by decide⟩) (fullHist 1 ⟨1, by decide⟩)) s_i by
        funext s_i r fullHist; simp [k3TieMaxOutput]]
      exact ((measurable_hist_entry 0 ⟨0, by decide⟩).max
        (measurable_hist_entry 1 ⟨1, by decide⟩)).max measurable_fst
private lemma nodeMax_fin3_eq (s : Fin 3 → ℝ) : nodeMax s = max (max (s 0) (s 1)) (s 2) := by
  rw [nodeMax_def]; refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    induction k using fin3_cases
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  · exact max_le (max_le (Finset.le_sup' (f := s) (Finset.mem_univ (0 : Fin 3)))
      (Finset.le_sup' (f := s) (Finset.mem_univ (1 : Fin 3))))
      (Finset.le_sup' (f := s) (Finset.mem_univ (2 : Fin 3)))
private lemma transcript_k3TieMaxProtocol_zero (s : Fin 3 → ℝ) (r : ∀ _ : Fin 3, Unit)
    (i : Fin 3) (j : (completeGraph (Fin 3)).neighborFinset i) :
    transcript k3TieMaxProtocol s r 0 i j = if i = 1 then 0 else s i := by
  rw [transcript_apply]
  change k3TieMaxSendMsg 0 i (s i) (r i) (incoming (transcript k3TieMaxProtocol s r) i 0) j = _
  simp [k3TieMaxSendMsg]
private lemma transcript_k3TieMaxProtocol_one (s : Fin 3 → ℝ) (r : ∀ _ : Fin 3, Unit)
    (i : Fin 3) (j : (completeGraph (Fin 3)).neighborFinset i) :
    transcript k3TieMaxProtocol s r 1 i j = if i = 1 then max (s 0) (s 1) else 0 := by
  rw [transcript_apply]
  change k3TieMaxSendMsg 1 i (s i) (r i) (incoming (transcript k3TieMaxProtocol s r) i 1) j = _
  by_cases hi : i = 1
  · subst hi; simp only [k3TieMaxSendMsg, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte,
      incoming_apply, incomingRound_apply]
    have h0 : (⟨(⟨0, by omega⟩ : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
    rw [h0, transcript_k3TieMaxProtocol_zero]; simp
  · simp [k3TieMaxSendMsg, hi]

/-- `k3TieMaxProtocol` computes the exact global maximum `nodeMax s` at every node for all input
vectors `s : Fin 3 → ℝ`. -/
theorem finalOutput_k3TieMaxProtocol (s : Fin 3 → ℝ) (r : ∀ _ : Fin 3, Unit) (j : Fin 3) :
    finalOutput k3TieMaxProtocol s r j = nodeMax s := by
  rw [finalOutput_def, nodeMax_fin3_eq]
  change k3TieMaxOutput j (s j) (r j) (incomingRound (transcript k3TieMaxProtocol s r) j) = _
  have hmax_idem : max (max (s 0) (max (s 0) (s 1))) (s 2) = max (max (s 0) (s 1)) (s 2) := by
    rcases le_total (s 0) (s 1) with h | h
    · rw [max_eq_right h, max_eq_right h]
    · rw [max_eq_left h, max_self]
  induction j using fin3_cases
  · dsimp only [k3TieMaxOutput]; split_ifs with h0 h1
    · simp only [incomingRound_apply, transcript_k3TieMaxProtocol_one,
        transcript_k3TieMaxProtocol_zero, ↓reduceIte, Fin.reduceEq]; exact hmax_idem
    · exact absurd rfl h0
    · exact absurd rfl h0
  · dsimp only [k3TieMaxOutput]; split_ifs with h0 h1
    · exact absurd h0 (by decide)
    · simp only [incomingRound_apply, transcript_k3TieMaxProtocol_zero, Fin.reduceEq, ↓reduceIte]
    · exact absurd rfl h1
  · dsimp only [k3TieMaxOutput]; split_ifs with h0 h1
    · exact absurd h0 (by decide)
    · exact absurd h1 (by decide)
    · simp only [incomingRound_apply, transcript_k3TieMaxProtocol_zero,
        transcript_k3TieMaxProtocol_one, zero_ne_one, ↓reduceIte]; exact hmax_idem

/-- Counterexample showing that without a unique-maximizer (no-ties) hypothesis, exact maximum
consensus on $K_3$ with $\mathcal{V}_c = \{2\}$ and i.i.d. Bernoulli$(1/2)$ inputs at nodes `0`
and `1` leaks strictly less than the ideal-world benchmark ($\frac{1}{2} \log 2 < \log 2$), and
no function of the adversary's observation can recover the maximizer indicator vector. -/
theorem prop1_counterexample_with_ties :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let S : Bool × Bool → Fin 3 → ℝ := fun ω ↦ ![if ω.1 then 1 else 0, if ω.2 then 1 else 0, 0]
    let R : Bool × Bool → ∀ _ : Fin 3, Unit := fun _ _ ↦ ()
    (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) ∧
    ({2} : Finset (Fin 3)).Nonempty ∧
    (∀ s r j, finalOutput k3TieMaxProtocol s r j = nodeMax s) ∧
    mutualInfoRV (fun ω ↦ S ω 1)
      (fun ω ↦ adversaryObs k3TieMaxProtocol {2} (S ω) (R ω)) P =
      ENNReal.ofReal ((1 / 2) * Real.log 2) ∧
    mutualInfoRV (fun ω ↦ S ω 1)
      (fun ω ↦ (nodeMax (S ω), (fun j : ({2} : Finset (Fin 3)) ↦ S ω j.1),
        (fun j : Fin 3 ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _)))) P =
      ENNReal.ofReal (Real.log 2) ∧
    mutualInfoRV (fun ω ↦ S ω 1)
      (fun ω ↦ adversaryObs k3TieMaxProtocol {2} (S ω) (R ω)) P <
      mutualInfoRV (fun ω ↦ S ω 1)
        (fun ω ↦ (nodeMax (S ω), (fun j : ({2} : Finset (Fin 3)) ↦ S ω j.1),
          (fun j : Fin 3 ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _)))) P ∧
    ¬ ∃ f : (({2} : Finset (Fin 3)) → ℝ) × (∀ _ : ({2} : Finset (Fin 3)), Unit) ×
        (Fin 2 → ∀ i : Fin 3, (completeGraph (Fin 3)).neighborFinset i → ℝ) → (Fin 3 → Bool),
      ∀ ω, f (adversaryObs k3TieMaxProtocol {2} (S ω) (R ω)) =
        fun j : Fin 3 ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _) := by
  dsimp only; rw [boolProdUniform_eq]
  let S : Bool × Bool → Fin 3 → ℝ := fun ω ↦ ![if ω.1 then 1 else 0, if ω.2 then 1 else 0, 0]
  let R : Bool × Bool → ∀ _ : Fin 3, Unit := fun _ _ ↦ ()
  let Obs := (({2} : Finset (Fin 3)) → ℝ) × (∀ _ : ({2} : Finset (Fin 3)), Unit) ×
    (Fin 2 → ∀ i : Fin 3, (completeGraph (Fin 3)).neighborFinset i → ℝ)
  have hobs_eq_true :
      adversaryObs k3TieMaxProtocol {2} (S (true, false)) (R (true, false)) =
        adversaryObs k3TieMaxProtocol {2} (S (true, true)) (R (true, true)) := by
    rw [adversaryObs_def, adversaryObs_def]
    refine Prod.ext (funext fun j ↦ ?_)
      (Prod.ext rfl (funext fun t ↦ funext fun i ↦ funext fun nb ↦ ?_))
    · have hj : j.1 = 2 := Finset.mem_singleton.mp j.2; simp [S, hj]
    · induction t using fin2_cases
      · dsimp only; rw [transcript_k3TieMaxProtocol_zero, transcript_k3TieMaxProtocol_zero]
        induction i using fin3_cases <;> simp [S]
      · dsimp only; rw [transcript_k3TieMaxProtocol_one, transcript_k3TieMaxProtocol_one]
        induction i using fin3_cases <;> simp [S]
  have hmi_lhs :
      mutualInfoRV (fun ω ↦ S ω 1)
        (fun ω ↦ adversaryObs k3TieMaxProtocol {2} (S ω) (R ω)) boolProdUniform =
        ENNReal.ofReal ((1 / 2) * Real.log 2) := by
    let p0 : Obs → ℝ := fun obs ↦ obs.2.2 0 0 ⟨1, by decide⟩
    let p1 : Obs → ℝ := fun obs ↦ obs.2.2 1 1 ⟨0, by decide⟩
    have hp0 : Measurable p0 := (measurable_pi_apply _).comp ((measurable_pi_apply 0).comp
      ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))
    have hp1 : Measurable p1 := (measurable_pi_apply _).comp ((measurable_pi_apply 1).comp
      ((measurable_pi_apply 1).comp (measurable_snd.comp measurable_snd)))
    let g : Obs → Fin 3 := fun obs ↦ if p0 obs = 1 then 2 else if p1 obs = 1 then 1 else 0
    have hg : Measurable g :=
      Measurable.ite (measurableSet_eq_fun hp0 measurable_const) measurable_const
        (Measurable.ite (measurableSet_eq_fun hp1 measurable_const) measurable_const
          measurable_const)
    let g' : Fin 3 → Obs :=
      ![adversaryObs k3TieMaxProtocol {2} (S (false, false)) (R (false, false)),
        adversaryObs k3TieMaxProtocol {2} (S (false, true)) (R (false, true)),
        adversaryObs k3TieMaxProtocol {2} (S (true, true)) (R (true, true))]
    have hp0_val : ∀ ω, p0 (adversaryObs k3TieMaxProtocol {2} (S ω) (R ω)) = S ω 0 := fun ω ↦ by
      dsimp only [p0]; rw [adversaryObs_def]; dsimp only
      rw [transcript_k3TieMaxProtocol_zero]; simp
    have hp1_val : ∀ ω, p1 (adversaryObs k3TieMaxProtocol {2} (S ω) (R ω)) =
        max (S ω 0) (S ω 1) := fun ω ↦ by
      dsimp only [p1]; rw [adversaryObs_def]; dsimp only; rw [transcript_k3TieMaxProtocol_one]; simp
    refine mutualInfoRV_bool_obs_fin3 Prod.snd
      (fun ω : Bool × Bool ↦ if ω.1 then (2 : Fin 3) else if ω.2 then 1 else 0) false
      (by rintro ⟨b₁, b₂⟩; cases b₂ <;> simp [S]) g hg
      (fun ω ↦ by
        rcases ω with ⟨b₁, b₂⟩
        have h0 := hp0_val (b₁, b₂); have h1 := hp1_val (b₁, b₂)
        dsimp only [g]; cases b₁ <;> cases b₂ <;> split_ifs at * <;> simp_all [S])
      g' (by rintro ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [g', hobs_eq_true]) rfl rfl rfl rfl
  have hmi_rhs :
      mutualInfoRV (fun ω ↦ S ω 1)
        (fun ω ↦ (nodeMax (S ω), (fun j : ({2} : Finset (Fin 3)) ↦ S ω j.1),
          (fun j : Fin 3 ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _))))
        boolProdUniform = ENNReal.ofReal (Real.log 2) := by
    let g : ℝ × (({2} : Finset (Fin 3)) → ℝ) × (Fin 3 → Bool) → ℝ :=
      fun z ↦ if z.1 = 1 ∧ z.2.2 1 = true then 1 else 0
    have hset : MeasurableSet
        {z : ℝ × (({2} : Finset (Fin 3)) → ℝ) × (Fin 3 → Bool) | z.1 = 1 ∧ z.2.2 1 = true} :=
      (measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_eq_fun ((measurable_pi_apply 1).comp (measurable_snd.comp measurable_snd))
          measurable_const)
    have hcomp : ∀ ω : Bool × Bool, g (nodeMax (S ω), (fun j : ({2} : Finset (Fin 3)) ↦ S ω j.1),
        (fun j : Fin 3 ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _))) = S ω 1 := by
      rintro ⟨_ | _, _ | _⟩ <;> dsimp only [g]
      · have hmax : nodeMax (S (false, false)) = 0 := by rw [nodeMax_fin3_eq]; simp [S]
        rw [ite_eq_right_iff.mpr fun h ↦ by have h1 := h.1; rw [hmax] at h1; norm_num at h1]
        simp [S]
      · have hmax : nodeMax (S (false, true)) = 1 := by rw [nodeMax_fin3_eq]; simp [S]
        rw [ite_eq_left_iff.mpr fun h ↦
          False.elim (h ⟨hmax, classical_decide_eq_true (by rw [hmax]; simp [S])⟩)]; simp [S]
      · have hmax : nodeMax (S (true, false)) = 1 := by rw [nodeMax_fin3_eq]; simp [S]
        rw [ite_eq_right_iff.mpr fun h ↦ by
          have hc := h.2; rw [classical_decide_eq_false (by rw [hmax]; simp [S])] at hc
          exact False.elim (Bool.false_ne_true hc)]; simp [S]
      · have hmax : nodeMax (S (true, true)) = 1 := by rw [nodeMax_fin3_eq]; simp [S]
        rw [ite_eq_left_iff.mpr fun h ↦
          False.elim (h ⟨hmax, classical_decide_eq_true (by rw [hmax]; simp [S])⟩)]; simp [S]
    exact mutualInfoRV_eq_log2_of_comp_bool Measurable.of_discrete
      (Measurable.ite hset measurable_const measurable_const) hcomp
      measurable_snd boolProdUniform_map_snd (by norm_num : (0 : ℝ) ≠ 1)
      (by rintro ⟨b₁, b₂⟩; cases b₂ <;> simp [S])
  have hlt : ENNReal.ofReal ((1 / 2) * Real.log 2) < ENNReal.ofReal (Real.log 2) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)]; linarith [Real.log_pos one_lt_two]
  have hno_est : ¬ ∃ f : Obs → (Fin 3 → Bool),
      ∀ ω, f (adversaryObs k3TieMaxProtocol {2} (S ω) (R ω)) =
        fun j : Fin 3 ↦ @decide (S ω j = nodeMax (S ω)) (Classical.propDecidable _) := by
    rintro ⟨f, hf⟩
    have h1 := congrFun (hf (true, false)) 1; have h2 := congrFun (hf (true, true)) 1
    rw [hobs_eq_true] at h1; have heq := h1.symm.trans h2
    have hmax_tf : nodeMax (S (true, false)) = 1 := by rw [nodeMax_fin3_eq]; simp [S]
    have hmax_tt : nodeMax (S (true, true)) = 1 := by rw [nodeMax_fin3_eq]; simp [S]
    rw [classical_decide_eq_false (by rw [hmax_tf]; simp [S]),
      classical_decide_eq_true (by rw [hmax_tt]; simp [S])] at heq
    exact Bool.false_ne_true heq
  exact ⟨by decide, ⟨2, by simp⟩, finalOutput_k3TieMaxProtocol, hmi_lhs, hmi_rhs,
    by rw [hmi_lhs, hmi_rhs]; exact hlt, hno_est⟩
private lemma measurable_nodeMedian_fin3 :
    Measurable (nodeMedian : (Fin 3 → ℝ) → ℝ) := by
  have heq : (nodeMedian : (Fin 3 → ℝ) → ℝ) = fun s ↦
      @ProbabilityTheory.centralSampleMedian (Fintype.card (Fin 3)) ⟨Fintype.card_ne_zero⟩
        (s ∘ finCongr (Fintype.card_fin 3)) := by
    funext s; exact (nodeMedian_comp_equiv (finCongr (Fintype.card_fin 3)) s).symm
  rw [heq]
  let _ : NeZero (Fintype.card (Fin 3)) := ⟨Fintype.card_ne_zero⟩
  exact ProbabilityTheory.measurable_centralSampleMedian.comp
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _)
private lemma measurable_vec3 {α : Type*} [MeasurableSpace α] {f₀ f₁ f₂ : α → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun p : α ↦ (![f₀ p, f₁ p, f₂ p] : Fin 3 → ℝ)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  induction k using fin3_cases
  · exact hf₀
  · exact hf₁
  · exact hf₂

private noncomputable def k3TieMedSendMsg (t : Fin 2) (i : Fin 3) (s_i : ℝ) (_ : Unit)
    (hist : ∀ _ : Fin t, (completeGraph (Fin 3)).neighborFinset i → ℝ) :
    (completeGraph (Fin 3)).neighborFinset i → ℝ :=
  if ht : t.1 = 0 then
    fun _ ↦ if i = 0 then 0 else s_i
  else
    if hi : i = 0 then
      fun _ ↦ nodeMedian ![s_i,
        hist ⟨0, by omega⟩ ⟨1, by rw [hi]; decide⟩,
        hist ⟨0, by omega⟩ ⟨2, by rw [hi]; decide⟩]
    else
      fun _ ↦ 0

private noncomputable def k3TieMedOutput (i : Fin 3) (s_i : ℝ) (_ : Unit)
    (fullHist : ∀ _ : Fin 2, (completeGraph (Fin 3)).neighborFinset i → ℝ) : ℝ :=
  if hi : i = 0 then
    nodeMedian ![s_i, fullHist 0 ⟨1, by rw [hi]; decide⟩, fullHist 0 ⟨2, by rw [hi]; decide⟩]
  else
    fullHist 1 ⟨0, by fin_cases i <;> simp_all⟩

/-- Two-round exact median-consensus protocol on $K_3$ in which nodes `1` and `2` send their
inputs to node `0` in round `0` and node `0` broadcasts the sample median in round `1`, leaving
tied inputs between nodes `0` and `2` indistinguishable when node `1` holds `0`. -/
noncomputable def k3TieMedProtocol :
    DistributedProtocol (Fin 3) (completeGraph (Fin 3)) ℝ (fun _ ↦ Unit) 1 where
  sendMsg := k3TieMedSendMsg
  output := k3TieMedOutput
  measurable_sendMsg t i := by
    by_cases ht : t.1 = 0
    · simp only [k3TieMedSendMsg, ht, ↓reduceDIte]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]; exact measurable_const
      · simp only [hi, ↓reduceIte]; exact measurable_pi_iff.mpr fun _ ↦ measurable_fst
    · simp only [k3TieMedSendMsg, ht, ↓reduceDIte]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceDIte]
        exact measurable_pi_iff.mpr fun _ ↦ measurable_nodeMedian_fin3.comp (measurable_vec3
          measurable_fst (measurable_hist_prefix_entry ⟨0, by omega⟩ ⟨1, by rw [hi]; decide⟩)
          (measurable_hist_prefix_entry ⟨0, by omega⟩ ⟨2, by rw [hi]; decide⟩))
      · simp only [hi, ↓reduceDIte]; exact measurable_const
  measurable_output i := by
    induction i using fin3_cases
    · rw [show k3TieMedOutput 0 = fun s_i _ fullHist ↦
          nodeMedian ![s_i, fullHist 0 ⟨1, by decide⟩, fullHist 0 ⟨2, by decide⟩] by
        funext s_i r fullHist; simp [k3TieMedOutput]]
      exact measurable_nodeMedian_fin3.comp (measurable_vec3 measurable_fst
        (measurable_hist_entry 0 ⟨1, by decide⟩) (measurable_hist_entry 0 ⟨2, by decide⟩))
    · rw [show k3TieMedOutput 1 = fun _ _ fullHist ↦ fullHist 1 ⟨0, by decide⟩ by
        funext s_i r fullHist; simp [k3TieMedOutput]]
      exact measurable_hist_entry 1 ⟨0, by decide⟩
    · rw [show k3TieMedOutput 2 = fun _ _ fullHist ↦ fullHist 1 ⟨0, by decide⟩ by
        funext s_i r fullHist; simp [k3TieMedOutput]]
      exact measurable_hist_entry 1 ⟨0, by decide⟩
private lemma vec3_eq_self (s : Fin 3 → ℝ) : ![s 0, s 1, s 2] = s := by
  ext k; induction k using fin3_cases <;> rfl
private lemma transcript_k3TieMedProtocol_zero (s : Fin 3 → ℝ) (r : ∀ _ : Fin 3, Unit)
    (i : Fin 3) (j : (completeGraph (Fin 3)).neighborFinset i) :
    transcript k3TieMedProtocol s r 0 i j = if i = 0 then 0 else s i := by
  rw [transcript_apply]
  change k3TieMedSendMsg 0 i (s i) (r i) (incoming (transcript k3TieMedProtocol s r) i 0) j = _
  simp [k3TieMedSendMsg]
private lemma transcript_k3TieMedProtocol_one (s : Fin 3 → ℝ) (r : ∀ _ : Fin 3, Unit)
    (i : Fin 3) (j : (completeGraph (Fin 3)).neighborFinset i) :
    transcript k3TieMedProtocol s r 1 i j = if i = 0 then nodeMedian s else 0 := by
  rw [transcript_apply]
  change k3TieMedSendMsg 1 i (s i) (r i) (incoming (transcript k3TieMedProtocol s r) i 1) j = _
  by_cases hi : i = 0
  · subst hi; simp only [k3TieMedSendMsg, Fin.val_one, one_ne_zero, ↓reduceDIte, ↓reduceIte,
      incoming_apply, incomingRound_apply]
    have h0 : (⟨(⟨0, by omega⟩ : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
    rw [h0, transcript_k3TieMedProtocol_zero, transcript_k3TieMedProtocol_zero]
    simp only [Fin.reduceEq, ↓reduceIte, vec3_eq_self]
  · simp [k3TieMedSendMsg, hi]

/-- `k3TieMedProtocol` computes the exact sample median `nodeMedian s` at every node for all input
vectors `s : Fin 3 → ℝ`. -/
theorem finalOutput_k3TieMedProtocol (s : Fin 3 → ℝ) (r : ∀ _ : Fin 3, Unit) (j : Fin 3) :
    finalOutput k3TieMedProtocol s r j = nodeMedian s := by
  rw [finalOutput_def]
  change k3TieMedOutput j (s j) (r j) (incomingRound (transcript k3TieMedProtocol s r) j) = _
  induction j using fin3_cases
  · dsimp only [k3TieMedOutput]; split_ifs with h0
    · simp only [incomingRound_apply, transcript_k3TieMedProtocol_zero, Fin.reduceEq, ↓reduceIte,
        vec3_eq_self]
    · exact absurd rfl h0
  · dsimp only [k3TieMedOutput]; split_ifs with h0
    · exact absurd h0 (by decide)
    · simp only [incomingRound_apply, transcript_k3TieMedProtocol_one, ↓reduceIte]
  · dsimp only [k3TieMedOutput]; split_ifs with h0
    · exact absurd h0 (by decide)
    · simp only [incomingRound_apply, transcript_k3TieMedProtocol_one, ↓reduceIte]
private lemma nodeMedian_fin3_eq {s : Fin 3 → ℝ} {v : ℝ} {i j : Fin 3} (hij : i ≠ j)
    (hi : s i ≤ v) (hj : s j ≤ v) {p q : Fin 3} (hpq : p ≠ q) (hp : v ≤ s p) (hq : v ≤ s q) :
    nodeMedian s = v := by
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
  have h2 : ProbabilityTheory.centralSampleMedian (s ∘ e) =
      TauCeti.orderStatistic ⟨1, by simp⟩ (s ∘ e) :=
    ProbabilityTheory.centralSampleMedian_two_mul_add_one 1 (s ∘ e)
  rw [(nodeMedian_comp_equiv e s).symm, h2]
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : ({e.symm i, e.symm j} : Finset (Fin (Fintype.card (Fin 3)))) ⊆
        Finset.univ.filter fun l ↦ (s ∘ e) l ≤ v := by
      intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [hi, hj]
    exact lt_of_lt_of_le (by decide : (1 : ℕ) < 2)
      (by simpa [Finset.card_pair (e.symm.injective.ne hij)] using Finset.card_le_card hsub)
  · refine not_lt.mp fun h ↦ ?_
    rw [TauCeti.orderStatistic_lt_iff] at h
    have hsub : (Finset.univ.filter fun l ↦ (s ∘ e) l < v) ⊆
        Finset.univ \ {e.symm p, e.symm q} := by
      intro l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and]
      rintro (rfl | rfl)
      · exact not_lt_of_ge hp (by simpa using hl)
      · exact not_lt_of_ge hq (by simpa using hl)
    have hsdiff :
        (Finset.univ \ ({e.symm p, e.symm q} : Finset (Fin (Fintype.card (Fin 3))))).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair (e.symm.injective.ne hpq)]
      norm_num
    exact not_lt_of_ge (by simpa [hsdiff] using Finset.card_le_card hsub) h

/-- Counterexample showing that without pairwise distinctness, exact median consensus on $K_3$
with $\mathcal{V}_c = \{2\}$ and i.i.d. Bernoulli$(1/2)$ inputs at nodes `0` and `1` leaks
strictly less than the ideal-world benchmark ($\frac{1}{2} \log 2 < \log 2$), and no function
of the adversary's observation can recover the median order-comparison indicators. -/
theorem prop2_counterexample_with_ties :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let S : Bool × Bool → Fin 3 → ℝ := fun ω ↦ ![if ω.1 then 1 else 0, if ω.2 then 1 else 0, 0]
    let R : Bool × Bool → ∀ _ : Fin 3, Unit := fun _ _ ↦ ()
    (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) ∧
    ({2} : Finset (Fin 3)).Nonempty ∧
    (∀ s r j, finalOutput k3TieMedProtocol s r j = nodeMedian s) ∧
    mutualInfoRV (fun ω ↦ S ω 0)
      (fun ω ↦ adversaryObs k3TieMedProtocol {2} (S ω) (R ω)) P =
      ENNReal.ofReal ((1 / 2) * Real.log 2) ∧
    mutualInfoRV (fun ω ↦ S ω 0)
      (fun ω ↦ (nodeMedian (S ω), (fun j : ({2} : Finset (Fin 3)) ↦ S ω j.1),
        (fun j : Fin 3 ↦
          (@decide (S ω j ≤ nodeMedian (S ω)) (Classical.propDecidable _),
           @decide (nodeMedian (S ω) ≤ S ω j) (Classical.propDecidable _))))) P =
      ENNReal.ofReal (Real.log 2) ∧
    mutualInfoRV (fun ω ↦ S ω 0)
      (fun ω ↦ adversaryObs k3TieMedProtocol {2} (S ω) (R ω)) P <
      mutualInfoRV (fun ω ↦ S ω 0)
        (fun ω ↦ (nodeMedian (S ω), (fun j : ({2} : Finset (Fin 3)) ↦ S ω j.1),
          (fun j : Fin 3 ↦
            (@decide (S ω j ≤ nodeMedian (S ω)) (Classical.propDecidable _),
             @decide (nodeMedian (S ω) ≤ S ω j) (Classical.propDecidable _))))) P ∧
    ¬ ∃ f : (({2} : Finset (Fin 3)) → ℝ) × (∀ _ : ({2} : Finset (Fin 3)), Unit) ×
        (Fin 2 → ∀ i : Fin 3, (completeGraph (Fin 3)).neighborFinset i → ℝ) →
        (Fin 3 → Bool × Bool),
      ∀ ω, f (adversaryObs k3TieMedProtocol {2} (S ω) (R ω)) =
        fun j : Fin 3 ↦
          (@decide (S ω j ≤ nodeMedian (S ω)) (Classical.propDecidable _),
           @decide (nodeMedian (S ω) ≤ S ω j) (Classical.propDecidable _)) := by
  dsimp only; rw [boolProdUniform_eq]
  let S : Bool × Bool → Fin 3 → ℝ := fun ω ↦ ![if ω.1 then 1 else 0, if ω.2 then 1 else 0, 0]
  let R : Bool × Bool → ∀ _ : Fin 3, Unit := fun _ _ ↦ ()
  let Obs := (({2} : Finset (Fin 3)) → ℝ) × (∀ _ : ({2} : Finset (Fin 3)), Unit) ×
    (Fin 2 → ∀ i : Fin 3, (completeGraph (Fin 3)).neighborFinset i → ℝ)
  have hmed_ff : nodeMedian (S (false, false)) = 0 :=
    nodeMedian_fin3_eq (i := 0) (j := 1) (by decide) (by simp [S]) (by simp [S])
      (p := 0) (q := 1) (by decide) (by simp [S]) (by simp [S])
  have hmed_ft : nodeMedian (S (false, true)) = 0 :=
    nodeMedian_fin3_eq (i := 0) (j := 2) (by decide) (by simp [S]) (by simp [S])
      (p := 0) (q := 1) (by decide) (by simp [S]) (by simp [S])
  have hmed_tf : nodeMedian (S (true, false)) = 0 :=
    nodeMedian_fin3_eq (i := 1) (j := 2) (by decide) (by simp [S]) (by simp [S])
      (p := 0) (q := 1) (by decide) (by simp [S]) (by simp [S])
  have hmed_tt : nodeMedian (S (true, true)) = 1 :=
    nodeMedian_fin3_eq (i := 0) (j := 2) (by decide) (by simp [S]) (by simp [S])
      (p := 0) (q := 1) (by decide) (by simp [S]) (by simp [S])
  have hobs_eq_false :
      adversaryObs k3TieMedProtocol {2} (S (false, false)) (R (false, false)) =
        adversaryObs k3TieMedProtocol {2} (S (true, false)) (R (true, false)) := by
    rw [adversaryObs_def, adversaryObs_def]
    refine Prod.ext (funext fun j ↦ ?_)
      (Prod.ext rfl (funext fun t ↦ funext fun i ↦ funext fun nb ↦ ?_))
    · have hj : j.1 = 2 := Finset.mem_singleton.mp j.2; simp [S, hj]
    · induction t using fin2_cases
      · dsimp only; rw [transcript_k3TieMedProtocol_zero, transcript_k3TieMedProtocol_zero]
        induction i using fin3_cases <;> simp [S]
      · dsimp only; rw [transcript_k3TieMedProtocol_one, transcript_k3TieMedProtocol_one]
        induction i using fin3_cases <;> simp [hmed_ff, hmed_tf]
  have hmi_lhs :
      mutualInfoRV (fun ω ↦ S ω 0)
        (fun ω ↦ adversaryObs k3TieMedProtocol {2} (S ω) (R ω)) boolProdUniform =
        ENNReal.ofReal ((1 / 2) * Real.log 2) := by
    let p0 : Obs → ℝ := fun obs ↦ obs.2.2 0 1 ⟨0, by decide⟩
    let p1 : Obs → ℝ := fun obs ↦ obs.2.2 1 0 ⟨1, by decide⟩
    have hp0 : Measurable p0 := (measurable_pi_apply _).comp ((measurable_pi_apply 1).comp
      ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))
    have hp1 : Measurable p1 := (measurable_pi_apply _).comp ((measurable_pi_apply 0).comp
      ((measurable_pi_apply 1).comp (measurable_snd.comp measurable_snd)))
    let g : Obs → Fin 3 := fun obs ↦ if p0 obs = 0 then 2 else if p1 obs = 1 then 1 else 0
    have hg : Measurable g :=
      Measurable.ite (measurableSet_eq_fun hp0 measurable_const) measurable_const
        (Measurable.ite (measurableSet_eq_fun hp1 measurable_const) measurable_const
          measurable_const)
    let g' : Fin 3 → Obs :=
      ![adversaryObs k3TieMedProtocol {2} (S (false, true)) (R (false, true)),
        adversaryObs k3TieMedProtocol {2} (S (true, true)) (R (true, true)),
        adversaryObs k3TieMedProtocol {2} (S (true, false)) (R (true, false))]
    have hp0_val : ∀ ω, p0 (adversaryObs k3TieMedProtocol {2} (S ω) (R ω)) = S ω 1 := fun ω ↦ by
      dsimp only [p0]; rw [adversaryObs_def]; dsimp only
      rw [transcript_k3TieMedProtocol_zero]; simp
    have hp1_val : ∀ ω, p1 (adversaryObs k3TieMedProtocol {2} (S ω) (R ω)) =
        nodeMedian (S ω) := fun ω ↦ by
      dsimp only [p1]; rw [adversaryObs_def]; dsimp only; rw [transcript_k3TieMedProtocol_one]; simp
    refine mutualInfoRV_bool_obs_fin3 Prod.fst
      (fun ω : Bool × Bool ↦ if !ω.2 then (2 : Fin 3) else if ω.1 then 1 else 0) true
      (by rintro ⟨b₁, b₂⟩; cases b₁ <;> simp [S]) g hg
      (fun ω ↦ by
        rcases ω with ⟨b₁, b₂⟩
        have h0 := hp0_val (b₁, b₂); have h1 := hp1_val (b₁, b₂); dsimp only [g]
        cases b₁ <;> cases b₂
        · rw [hmed_ff] at h1; split_ifs at * <;> simp_all [S]
        · rw [hmed_ft] at h1; split_ifs at * <;> simp_all [S]
        · rw [hmed_tf] at h1; split_ifs at * <;> simp_all [S]
        · rw [hmed_tt] at h1; split_ifs at * <;> simp_all [S])
      g' (by rintro ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [g', hobs_eq_false]) rfl rfl rfl rfl
  have hmi_rhs :
      mutualInfoRV (fun ω ↦ S ω 0)
        (fun ω ↦ (nodeMedian (S ω), (fun j : ({2} : Finset (Fin 3)) ↦ S ω j.1),
          (fun j : Fin 3 ↦
            (@decide (S ω j ≤ nodeMedian (S ω)) (Classical.propDecidable _),
             @decide (nodeMedian (S ω) ≤ S ω j) (Classical.propDecidable _)))))
        boolProdUniform = ENNReal.ofReal (Real.log 2) := by
    let g : ℝ × (({2} : Finset (Fin 3)) → ℝ) × (Fin 3 → Bool × Bool) → ℝ :=
      fun z ↦ if z.1 = 0 ∧ (z.2.2 0).1 = true then 0 else 1
    have hset : MeasurableSet
        {z : ℝ × (({2} : Finset (Fin 3)) → ℝ) × (Fin 3 → Bool × Bool) |
          z.1 = 0 ∧ (z.2.2 0).1 = true} :=
      (measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_eq_fun (measurable_fst.comp
          ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))
          measurable_const)
    have hcomp : ∀ ω : Bool × Bool, g (nodeMedian (S ω), (fun j : ({2} : Finset (Fin 3)) ↦ S ω j.1),
        (fun j : Fin 3 ↦
          (@decide (S ω j ≤ nodeMedian (S ω)) (Classical.propDecidable _),
           @decide (nodeMedian (S ω) ≤ S ω j) (Classical.propDecidable _)))) = S ω 0 := by
      rintro ⟨_ | _, _ | _⟩ <;> dsimp only [g]
      · rw [ite_eq_left_iff.mpr fun h ↦
          False.elim (h ⟨hmed_ff, classical_decide_eq_true (by rw [hmed_ff]; simp [S])⟩)]; simp [S]
      · rw [ite_eq_left_iff.mpr fun h ↦
          False.elim (h ⟨hmed_ft, classical_decide_eq_true (by rw [hmed_ft]; simp [S])⟩)]; simp [S]
      · rw [ite_eq_right_iff.mpr fun h ↦ by
          have hc := h.2; rw [classical_decide_eq_false (by rw [hmed_tf]; simp [S])] at hc
          exact False.elim (Bool.false_ne_true hc)]; simp [S]
      · rw [ite_eq_right_iff.mpr fun h ↦ by
          have h0 := h.1; rw [hmed_tt] at h0; exact False.elim (one_ne_zero h0)]; simp [S]
    exact mutualInfoRV_eq_log2_of_comp_bool Measurable.of_discrete
      (Measurable.ite hset measurable_const measurable_const) hcomp
      measurable_fst boolProdUniform_map_fst (by norm_num : (0 : ℝ) ≠ 1)
      (by rintro ⟨b₁, b₂⟩; cases b₁ <;> simp [S])
  have hlt : ENNReal.ofReal ((1 / 2) * Real.log 2) < ENNReal.ofReal (Real.log 2) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)]; linarith [Real.log_pos one_lt_two]
  have hno_est : ¬ ∃ f : Obs → (Fin 3 → Bool × Bool),
      ∀ ω, f (adversaryObs k3TieMedProtocol {2} (S ω) (R ω)) =
        fun j : Fin 3 ↦
          (@decide (S ω j ≤ nodeMedian (S ω)) (Classical.propDecidable _),
           @decide (nodeMedian (S ω) ≤ S ω j) (Classical.propDecidable _)) := by
    rintro ⟨f, hf⟩
    have h1 := congrArg Prod.fst (congrFun (hf (false, false)) 0)
    have h2 := congrArg Prod.fst (congrFun (hf (true, false)) 0)
    rw [hobs_eq_false] at h1; have heq := h1.symm.trans h2
    have hd1 : @decide (S (false, false) 0 ≤ nodeMedian (S (false, false)))
        (Classical.propDecidable _) = true :=
      classical_decide_eq_true (by rw [hmed_ff]; simp [S])
    have hd2 : @decide (S (true, false) 0 ≤ nodeMedian (S (true, false)))
        (Classical.propDecidable _) = false :=
      classical_decide_eq_false (by rw [hmed_tf]; simp [S])
    rw [hd1, hd2] at heq; exact Bool.false_ne_true heq.symm
  exact ⟨by decide, ⟨2, by simp⟩, finalOutput_k3TieMedProtocol, hmi_lhs, hmi_rhs,
    by rw [hmi_lhs, hmi_rhs]; exact hlt, hno_est⟩
end TieCounterexamples

section PDMMCounterexamples
private lemma k2_neighbor_zero (j : (completeGraph (Fin 2)).neighborFinset 0) :
    j = ⟨1, by decide⟩ := by
  rcases j with ⟨j, hj⟩; ext; fin_cases j
  · simp at hj
  · rfl
private lemma k2_neighbor_one (j : (completeGraph (Fin 2)).neighborFinset 1) :
    j = ⟨0, by decide⟩ := by
  rcases j with ⟨j, hj⟩; ext; fin_cases j
  · rfl
  · simp at hj
private lemma k2_degree_zero : (completeGraph (Fin 2)).degree 0 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    show (completeGraph (Fin 2)).neighborFinset 0 = {1} by ext j; fin_cases j <;> simp,
    Finset.card_singleton]
private lemma k2_degree_one : (completeGraph (Fin 2)).degree 1 = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    show (completeGraph (Fin 2)).neighborFinset 1 = {0} by ext j; fin_cases j <;> simp,
    Finset.card_singleton]
private lemma k2_sum_zero (f : (completeGraph (Fin 2)).neighborFinset 0 → ℝ) :
    ∑ j : (completeGraph (Fin 2)).neighborFinset 0,
      linearOrderIncidence (completeGraph (Fin 2)) 0 j.1 * f j = f ⟨1, by decide⟩ := by
  rw [show (Finset.univ : Finset ((completeGraph (Fin 2)).neighborFinset 0)) = {⟨1, by decide⟩} by
      ext j; simp [k2_neighbor_zero j],
    Finset.sum_singleton,
    linearOrderIncidence_of_adj_of_lt (completeGraph (Fin 2)) (by decide) (by decide), one_mul]
private lemma k2_sum_one (f : (completeGraph (Fin 2)).neighborFinset 1 → ℝ) :
    ∑ j : (completeGraph (Fin 2)).neighborFinset 1,
      linearOrderIncidence (completeGraph (Fin 2)) 1 j.1 * f j = -f ⟨0, by decide⟩ := by
  rw [show (Finset.univ : Finset ((completeGraph (Fin 2)).neighborFinset 1)) = {⟨0, by decide⟩} by
      ext j; simp [k2_neighbor_one j],
    Finset.sum_singleton,
    linearOrderIncidence_of_adj_of_gt (completeGraph (Fin 2)) (by decide) (by decide), neg_one_mul]
private lemma k2_maxThreshold_zero (z_in : (completeGraph (Fin 2)).neighborFinset 0 → ℝ) :
    pdmmMaxThreshold (completeGraph (Fin 2))
      (linearOrderIncidence (completeGraph (Fin 2))) 1 0 z_in = -1 - z_in ⟨1, by decide⟩ := by
  change (-1 - _) / (1 * ((completeGraph (Fin 2)).degree 0 : ℝ)) = _
  rw [k2_sum_zero, k2_degree_zero]; norm_num
private lemma k2_maxThreshold_one (z_in : (completeGraph (Fin 2)).neighborFinset 1 → ℝ) :
    pdmmMaxThreshold (completeGraph (Fin 2))
      (linearOrderIncidence (completeGraph (Fin 2))) 1 1 z_in = -1 + z_in ⟨0, by decide⟩ := by
  change (-1 - _) / (1 * ((completeGraph (Fin 2)).degree 1 : ℝ)) = _
  rw [k2_sum_one, k2_degree_one]; norm_num
private lemma k2_medUpperThreshold_zero (z_in : (completeGraph (Fin 2)).neighborFinset 0 → ℝ) :
    pdmmMedUpperThreshold (completeGraph (Fin 2))
      (linearOrderIncidence (completeGraph (Fin 2))) 1 0 z_in = 1 - z_in ⟨1, by decide⟩ := by
  change (1 - _) / (1 * ((completeGraph (Fin 2)).degree 0 : ℝ)) = _
  rw [k2_sum_zero, k2_degree_zero]; norm_num
private lemma k2_medUpperThreshold_one (z_in : (completeGraph (Fin 2)).neighborFinset 1 → ℝ) :
    pdmmMedUpperThreshold (completeGraph (Fin 2))
      (linearOrderIncidence (completeGraph (Fin 2))) 1 1 z_in = 1 + z_in ⟨0, by decide⟩ := by
  change (1 - _) / (1 * ((completeGraph (Fin 2)).degree 1 : ℝ)) = _
  rw [k2_sum_one, k2_degree_one]; norm_num
private lemma k2_medXUpdate_eq (i : Fin 2) (s_i : ℝ)
    (z_in : (completeGraph (Fin 2)).neighborFinset i → ℝ) :
    pdmmMedXUpdate (completeGraph (Fin 2)) (linearOrderIncidence (completeGraph (Fin 2)))
      1 i s_i z_in =
      if pdmmMaxThreshold (completeGraph (Fin 2))
          (linearOrderIncidence (completeGraph (Fin 2))) 1 i z_in > s_i then
        pdmmMaxThreshold (completeGraph (Fin 2))
          (linearOrderIncidence (completeGraph (Fin 2))) 1 i z_in
      else if pdmmMedUpperThreshold (completeGraph (Fin 2))
          (linearOrderIncidence (completeGraph (Fin 2))) 1 i z_in < s_i then
        pdmmMedUpperThreshold (completeGraph (Fin 2))
          (linearOrderIncidence (completeGraph (Fin 2))) 1 i z_in
      else s_i :=
  pdmmMedXUpdate_def _ _ _ _ _ _

/-- Counterexample showing that without ruling out boundary equalities $u_i^{(t)} = S_i$,
the mutual-information decomposition of maximum-consensus PDMM fails: on $K_2$ with
$c = 1$, $T = 0$, $\mathcal{V}_c = \{1\}$, deterministic initial duals $Z^{(0)} \perp S$,
and $S_0 \sim \mathrm{Bernoulli}(1/2)$, the boundary hit $u_0^{(0)} = 1 = S_0$ occurs with
probability $1/2$, making the adversary's observation $\mathcal{O}$ deterministic
($I(S_0; \mathcal{O}) = 0$) while $I(S_0; Y_0) = \log 2 > 0$. -/
theorem thm1_eq12_counterexample_boundary_hit :
    let G := completeGraph (Fin 2)
    let a := linearOrderIncidence G
    let P : Measure Bool := uniformBoolMeasure
    let S : Bool → Fin 2 → ℝ := fun ω ↦ ![if ω then 1 else 0, 0]
    let Z₀ : Bool → ∀ u : Fin 2, G.neighborFinset u → ℝ :=
      fun _ u _ ↦ if u = 0 then (-2 : ℝ) else 0
    let O : Bool → (({1} : Finset (Fin 2)) → ℝ) × (Fin 1 → Fin 2 → ℝ) ×
        (∀ u : Fin 2, G.neighborFinset u → ℝ) :=
      fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
        (fun t : Fin 1 ↦ (pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) t.1).1), Z₀ ω)
    let Y₀ : Bool → Bool :=
      fun ω ↦ @decide (∀ t : Fin 1,
        pdmmMaxThreshold G a 1 0 ((pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) t.1).2 0) > S ω 0)
        (Classical.propDecidable _)
    EdgeIncidence G a ∧
    (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) ∧
    ({1} : Finset (Fin 2)).Nonempty ∧
    (∀ ω : Bool, Z₀ ω 0 ⟨1, by decide⟩ = -2 ∧ Z₀ ω 1 ⟨0, by decide⟩ = 0) ∧
    IndepFun Z₀ S P ∧
    pdmmMaxThreshold G a 1 0 (Z₀ true 0) = S true 0 ∧
    (∀ ω : Bool, O ω = O false) ∧
    mutualInfoRV (fun ω ↦ S ω 0) O P = 0 ∧
    mutualInfoRV (fun ω ↦ S ω 0) Y₀ P = ENNReal.ofReal (Real.log 2) ∧
    0 < mutualInfoRV (fun ω ↦ S ω 0) Y₀ P ∧
    mutualInfoRV (fun ω ↦ S ω 0) O P <
      mutualInfoRV (fun ω ↦ S ω 0) Y₀ P +
        P (Y₀ ⁻¹' {false}) * mutualInfoRV (fun ω ↦ S ω 0) O (P[|Y₀ ⁻¹' {false}]) +
        P (Y₀ ⁻¹' {true}) * mutualInfoRV (fun ω ↦ S ω 0) O (P[|Y₀ ⁻¹' {true}]) := by
  dsimp only
  let G := completeGraph (Fin 2); let a := linearOrderIncidence G
  let P : Measure Bool := uniformBoolMeasure
  let S : Bool → Fin 2 → ℝ := fun ω ↦ ![if ω then 1 else 0, 0]
  let Z₀ : Bool → ∀ u : Fin 2, G.neighborFinset u → ℝ :=
    fun _ u _ ↦ if u = 0 then (-2 : ℝ) else 0
  let O := fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
    (fun t : Fin 1 ↦ (pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) t.1).1), Z₀ ω)
  let Y₀ : Bool → Bool := fun ω ↦ @decide (∀ t : Fin 1,
    pdmmMaxThreshold G a 1 0 ((pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) t.1).2 0) > S ω 0)
    (Classical.propDecidable _)
  have hthresh0 : ∀ ω : Bool, pdmmMaxThreshold G a 1 0 (Z₀ ω 0) = 1 := fun ω ↦ by
    rw [k2_maxThreshold_zero]; dsimp only [Z₀]; simp; norm_num
  have hthresh1 : ∀ ω : Bool, pdmmMaxThreshold G a 1 1 (Z₀ ω 1) = -1 := fun ω ↦ by
    rw [k2_maxThreshold_one]; simp [Z₀]
  have hx0 : ∀ ω : Bool, (pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) 0).1 = ![1, 0] := fun ω ↦ by
    refine fin2_eq_iff ?_ ?_
    · change max (pdmmMaxThreshold G a 1 0 (Z₀ ω 0)) (S ω 0) = ![1, 0] 0
      rw [hthresh0 ω]; cases ω <;> simp [S]
    · change max (pdmmMaxThreshold G a 1 1 (Z₀ ω 1)) (S ω 1) = ![1, 0] 1
      rw [hthresh1 ω]; simp [S]
  have hO_const : ∀ ω : Bool, O ω = O false := fun ω ↦ by
    dsimp only [O]; refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun t ↦ ?_) rfl)
    · have hj : j.1 = 1 := Finset.mem_singleton.mp j.2; simp [S, hj]
    · fin_cases t; simp [hx0 ω, hx0 false]
  have hp_false : ∀ t : Fin 1,
      pdmmMaxThreshold G a 1 0 ((pdmmMaxTrajectory G a 1 (S false) (Z₀ false) t.1).2 0) >
        S false 0 := by
    intro t; fin_cases t; change pdmmMaxThreshold G a 1 0 (Z₀ false 0) > S false 0
    rw [hthresh0 false]; dsimp only [S]; simp
  have hp_true : ¬ ∀ t : Fin 1,
      pdmmMaxThreshold G a 1 0 ((pdmmMaxTrajectory G a 1 (S true) (Z₀ true) t.1).2 0) >
        S true 0 := by
    intro h; have h0 := h 0; change pdmmMaxThreshold G a 1 0 (Z₀ true 0) > S true 0 at h0
    rw [hthresh0 true] at h0; dsimp only [S] at h0; simp at h0
  have hY₀_eq : ∀ ω : Bool, Y₀ ω = !ω := by
    intro ω; cases ω
    · exact classical_decide_eq_true hp_false
    · exact classical_decide_eq_false hp_true
  have hS_meas : Measurable (fun ω : Bool ↦ S ω 0) := Measurable.of_discrete
  have hO_mi : mutualInfoRV (fun ω ↦ S ω 0) O P = 0 :=
    mutualInfoRV_const_ae hS_meas (O false) (ae_of_all P hO_const)
  have hY₀_mi : mutualInfoRV (fun ω ↦ S ω 0) Y₀ P = ENNReal.ofReal (Real.log 2) :=
    mutualInfoRV_eq_log2_of_comp_bool Measurable.of_discrete
      (g := fun b : Bool ↦ if b then (0 : ℝ) else 1) Measurable.of_discrete
      (fun ω ↦ by rw [hY₀_eq ω]; cases ω <;> simp [S])
      measurable_id Measure.map_id (by norm_num : (0 : ℝ) ≠ 1) (fun ω ↦ by cases ω <;> simp [S])
  have hY₀_pos : 0 < mutualInfoRV (fun ω ↦ S ω 0) Y₀ P := by
    rw [hY₀_mi, ENNReal.ofReal_pos]; exact Real.log_pos one_lt_two
  have hpre_f : Y₀ ⁻¹' {false} = {true} := by ext ω; cases ω <;> simp [hY₀_eq]
  have hpre_t : Y₀ ⁻¹' {true} = {false} := by ext ω; cases ω <;> simp [hY₀_eq]
  have hcond_f : mutualInfoRV (fun ω ↦ S ω 0) O (P[|Y₀ ⁻¹' {false}]) = 0 :=
    mutualInfoRV_cond_const_on hS_meas (Measurable.of_discrete (measurableSet_singleton _))
      (by rw [hpre_f]; dsimp only [P]; rw [uniformBoolMeasure_singleton]; simp)
      (fun ω _ ↦ hO_const ω)
  have hcond_t : mutualInfoRV (fun ω ↦ S ω 0) O (P[|Y₀ ⁻¹' {true}]) = 0 :=
    mutualInfoRV_cond_const_on hS_meas (Measurable.of_discrete (measurableSet_singleton _))
      (by rw [hpre_t]; dsimp only [P]; rw [uniformBoolMeasure_singleton]; simp)
      (fun ω _ ↦ hO_const ω)
  refine ⟨edgeIncidence_linearOrderIncidence G, by decide, ⟨1, by simp⟩, fun _ ↦ ⟨rfl, by simp⟩,
    indepFun_const_left (fun u _ ↦ if u = 0 then (-2 : ℝ) else 0) S,
    by rw [hthresh0 true]; rfl, hO_const, hO_mi, hY₀_mi, hY₀_pos,
    by rw [hO_mi, hcond_f, hcond_t, mul_zero, mul_zero, add_zero, add_zero]; exact hY₀_pos⟩
private lemma collider_obs_mi_eq
    {E : Set (Bool × Bool)} (hE : MeasurableSet E) (hE_eq : E = {(true, false)}ᶜ)
    (hPE : boolProdUniform E ≠ 0)
    (hQ_mi : mutualInfo (boolProdUniform[|E]) = ENNReal.ofReal (Real.log 3 - (4 / 3) * Real.log 2))
    (S : Bool × Bool → Fin 2 → ℝ) (hS0 : ∀ ω, S ω 0 = if ω.1 then (3 / 2 : ℝ) else 0)
    (hS1 : ∀ ω, S ω 1 = 0)
    (Z₀ : Bool × Bool → ∀ u : Fin 2, (completeGraph (Fin 2)).neighborFinset u → ℝ)
    (hZ0 : ∀ ω, Z₀ ω 0 ⟨1, by decide⟩ = if ω.2 then (-3 : ℝ) else -2)
    (hZ_tt_ft : Z₀ (true, true) = Z₀ (false, true))
    (traj : Bool × Bool → ℕ → Fin 2 → ℝ)
    (hx_tt_ft : traj (true, true) 0 = traj (false, true) 0) :
    mutualInfoRV (fun ω ↦ S ω 0)
      (fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
        (fun t : Fin 1 ↦ traj ω t.1), Z₀ ω)) (boolProdUniform[|E]) =
      ENNReal.ofReal (Real.log 3 - (4 / 3) * Real.log 2) := by
  let Q := boolProdUniform[|E]
  have hprob : IsProbabilityMeasure Q := cond_isProbabilityMeasure hPE
  let Obs := (({1} : Finset (Fin 2)) → ℝ) × (Fin 1 → Fin 2 → ℝ) ×
    (∀ u : Fin 2, (completeGraph (Fin 2)).neighborFinset u → ℝ)
  let O_fn : Bool × Bool → Obs := fun ω ↦
    ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1), (fun t : Fin 1 ↦ traj ω t.1), Z₀ ω)
  let f : ℝ → Bool := fun r ↦ if r = (3 / 2 : ℝ) then true else false
  have hf : Measurable f :=
    Measurable.ite (measurableSet_singleton (3 / 2 : ℝ)) measurable_const measurable_const
  let proj : Obs → ℝ := fun obs ↦ obs.2.2 0 ⟨1, by decide⟩
  have hproj : Measurable proj :=
    (measurable_pi_apply _).comp ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
  let g : Obs → Bool := fun obs ↦ if proj obs = (-3 : ℝ) then true else false
  have hg : Measurable g :=
    Measurable.ite (measurableSet_eq_fun hproj measurable_const) measurable_const measurable_const
  let g' : Bool → Obs := fun b ↦ if b then O_fn (true, true) else O_fn (false, false)
  have hfX : ∀ ω, f (S ω 0) = ω.1 := fun ω ↦ by
    rw [hS0 ω]; cases ω.1
    · simp [f]; norm_num
    · simp [f]
  have hgY : ∀ ω, g (O_fn ω) = ω.2 := fun ω ↦ by
    have hz : proj (O_fn ω) = if ω.2 then (-3 : ℝ) else -2 := hZ0 ω
    change (if proj (O_fn ω) = (-3 : ℝ) then true else false) = ω.2; rw [hz]; cases ω.2 <;> simp
  have hg'Y : g' ∘ Prod.snd =ᵐ[Q] O_fn := by
    rw [Filter.EventuallyEq, ae_iff, cond_apply hE boolProdUniform, hE_eq]
    have hemp : ({(true, false)}ᶜ : Set (Bool × Bool)) ∩
        {ω | ¬ (g' ∘ Prod.snd) ω = O_fn ω} = ∅ := by
      ext ⟨b₁, b₂⟩
      simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, Prod.mk.injEq,
        mem_ofPred_eq, Function.comp_apply, mem_empty_iff_false, iff_false, not_and, not_not]
      intro hne; cases b₁ <;> cases b₂
      · rfl
      · dsimp only [g', O_fn]
        refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun t ↦ ?_) hZ_tt_ft)
        · have hj : j.1 = 1 := Finset.mem_singleton.mp j.2; simp [hj, hS1]
        · fin_cases t; exact hx_tt_ft
      · simp at hne
      · rfl
    rw [hemp, measure_empty, mul_zero]
  have heq := kernelMutualInfoRV_eq_of_comp_ae (X := fun ω ↦ S ω 0) (Y := O_fn)
    (X' := Prod.fst) (Y' := Prod.snd) (f' := fun b ↦ if b then (3 / 2 : ℝ) else 0) (P := Q)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    hf hg Measurable.of_discrete Measurable.of_discrete
    (ae_of_all Q hfX) (ae_of_all Q hgY) (ae_of_all Q fun ω ↦ (hS0 ω).symm) hg'Y
  rw [← heq, mutualInfoRV_def,
    show (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id]
  exact hQ_mi

private noncomputable def colliderS : Bool × Bool → Fin 2 → ℝ :=
  fun ω ↦ ![if ω.1 then (3 / 2 : ℝ) else 0, 0]

private noncomputable def colliderZ₀ :
    Bool × Bool → ∀ u : Fin 2, (completeGraph (Fin 2)).neighborFinset u → ℝ :=
  fun ω u _ ↦ if u = 0 then (if ω.2 then (-3 : ℝ) else -2) else -2

/-- Counterexample showing that even when private inputs $S$ and random initial duals $Z^{(0)}$
are genuinely independent ($Z^{(0)} \perp S$) and no boundary equality occurs anywhere,
conditioning on the collider event $\{Y_0 = 1\}$ (for maximum consensus) or
$\{Y_0 = 1, Y'_0 = 0\}$ (for median consensus) induces dependence between $S_0$ and $Z^{(0)}$,
yielding conditional leakage $\log 3 - \frac{4}{3} \log 2 > 0$ even when the reduced variable
vector is constant on the conditioning event. -/
theorem thm1_eq13_and_thm2_collider_counterexample :
    let G := completeGraph (Fin 2)
    let a := linearOrderIncidence G
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let S : Bool × Bool → Fin 2 → ℝ := fun ω ↦ ![if ω.1 then (3 / 2 : ℝ) else 0, 0]
    let Z₀ : Bool × Bool → ∀ u : Fin 2, G.neighborFinset u → ℝ :=
      fun ω u _ ↦ if u = 0 then (if ω.2 then (-3 : ℝ) else -2) else -2
    let Y_max : Fin 2 → Bool × Bool → Bool :=
      fun j ω ↦ @decide (∀ t : Fin 1,
        pdmmMaxThreshold G a 1 j ((pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) t.1).2 j) > S ω j)
        (Classical.propDecidable _)
    let O_max : Bool × Bool → (({1} : Finset (Fin 2)) → ℝ) × (Fin 1 → Fin 2 → ℝ) ×
        (∀ u : Fin 2, G.neighborFinset u → ℝ) :=
      fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
        (fun t : Fin 1 ↦ (pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) t.1).1), Z₀ ω)
    let W_max : Bool × Bool → (({1} : Finset (Fin 2)) → ℝ) × (Fin 2 → ℝ) × (Fin 2 → Bool) :=
      fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
        (fun j : Fin 2 ↦ if Y_max j ω then (0 : ℝ) else S ω j),
        (fun j : Fin 2 ↦ Y_max j ω))
    let Y_med : Fin 2 → Bool × Bool → Bool :=
      fun j ω ↦ @decide (∀ t : Fin 1,
        pdmmMedLowerThreshold G a 1 j ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) t.1).2 j) > S ω j)
        (Classical.propDecidable _)
    let Y'_med : Fin 2 → Bool × Bool → Bool :=
      fun j ω ↦ @decide (∀ t : Fin 1,
        pdmmMedUpperThreshold G a 1 j ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) t.1).2 j) < S ω j)
        (Classical.propDecidable _)
    let E_med : Set (Bool × Bool) := {ω | Y_med 0 ω = true ∧ Y'_med 0 ω = false}
    let O_med : Bool × Bool → (({1} : Finset (Fin 2)) → ℝ) × (Fin 1 → Fin 2 → ℝ) ×
        (∀ u : Fin 2, G.neighborFinset u → ℝ) :=
      fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
        (fun t : Fin 1 ↦ (pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) t.1).1), Z₀ ω)
    let W_med : Bool × Bool →
        (({1} : Finset (Fin 2)) → ℝ) × (Fin 2 → ℝ) × (Fin 2 → Bool × Bool) :=
      fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
        (fun j : Fin 2 ↦ if (Y_med j ω || Y'_med j ω) then (0 : ℝ) else S ω j),
        (fun j : Fin 2 ↦ (Y_med j ω, Y'_med j ω)))
    EdgeIncidence G a ∧
    (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) ∧
    ({1} : Finset (Fin 2)).Nonempty ∧
    IndepFun Z₀ S P ∧
    (∀ ω : Bool × Bool,
      pdmmMaxThreshold G a 1 0 ((pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) 0).2 0) ≠ S ω 0 ∧
      pdmmMaxThreshold G a 1 1 ((pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) 0).2 1) ≠ S ω 1 ∧
      pdmmMedLowerThreshold G a 1 0 ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) 0).2 0) ≠ S ω 0 ∧
      pdmmMedLowerThreshold G a 1 1 ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) 0).2 1) ≠ S ω 1 ∧
      pdmmMedUpperThreshold G a 1 0 ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) 0).2 0) ≠ S ω 0 ∧
      pdmmMedUpperThreshold G a 1 1 ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) 0).2 1) ≠ S ω 1) ∧
    P {ω | Y_max 0 ω = true} = 3 / 4 ∧
    0 < P {ω | Y_max 0 ω = true} ∧
    (∀ ω ∈ ({ω | Y_max 0 ω = true} : Set (Bool × Bool)), W_max ω = W_max (false, false)) ∧
    mutualInfoRV (fun ω ↦ S ω 0) W_max (P[|{ω | Y_max 0 ω = true}]) = 0 ∧
    mutualInfoRV (fun ω ↦ S ω 0) O_max (P[|{ω | Y_max 0 ω = true}]) =
      ENNReal.ofReal (Real.log 3 - (4 / 3) * Real.log 2) ∧
    0 < mutualInfoRV (fun ω ↦ S ω 0) O_max (P[|{ω | Y_max 0 ω = true}]) ∧
    mutualInfoRV (fun ω ↦ S ω 0) W_max (P[|{ω | Y_max 0 ω = true}]) <
      mutualInfoRV (fun ω ↦ S ω 0) O_max (P[|{ω | Y_max 0 ω = true}]) ∧
    P E_med = 3 / 4 ∧
    0 < P E_med ∧
    (∀ ω ∈ E_med, W_med ω = W_med (false, false)) ∧
    mutualInfoRV (fun ω ↦ S ω 0) W_med (P[|E_med]) = 0 ∧
    mutualInfoRV (fun ω ↦ S ω 0) O_med (P[|E_med]) =
      ENNReal.ofReal (Real.log 3 - (4 / 3) * Real.log 2) ∧
    0 < mutualInfoRV (fun ω ↦ S ω 0) O_med (P[|E_med]) ∧
    mutualInfoRV (fun ω ↦ S ω 0) W_med (P[|E_med]) <
      mutualInfoRV (fun ω ↦ S ω 0) O_med (P[|E_med]) := by
  dsimp only; rw [boolProdUniform_eq]
  let G := completeGraph (Fin 2); let a := linearOrderIncidence G
  let S := colliderS; let Z₀ := colliderZ₀
  let Y_max : Fin 2 → Bool × Bool → Bool := fun j ω ↦ @decide (∀ t : Fin 1,
    pdmmMaxThreshold G a 1 j ((pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) t.1).2 j) > S ω j)
    (Classical.propDecidable _)
  let O_max := fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
    (fun t : Fin 1 ↦ (pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) t.1).1), Z₀ ω)
  let W_max := fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
    (fun j : Fin 2 ↦ if Y_max j ω then (0 : ℝ) else S ω j), (fun j : Fin 2 ↦ Y_max j ω))
  let Y_med : Fin 2 → Bool × Bool → Bool := fun j ω ↦ @decide (∀ t : Fin 1,
    pdmmMedLowerThreshold G a 1 j ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) t.1).2 j) > S ω j)
    (Classical.propDecidable _)
  let Y'_med : Fin 2 → Bool × Bool → Bool := fun j ω ↦ @decide (∀ t : Fin 1,
    pdmmMedUpperThreshold G a 1 j ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) t.1).2 j) < S ω j)
    (Classical.propDecidable _)
  let O_med := fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
    (fun t : Fin 1 ↦ (pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) t.1).1), Z₀ ω)
  let W_med := fun ω ↦ ((fun j : ({1} : Finset (Fin 2)) ↦ S ω j.1),
    (fun j : Fin 2 ↦ if (Y_med j ω || Y'_med j ω) then (0 : ℝ) else S ω j),
    (fun j : Fin 2 ↦ (Y_med j ω, Y'_med j ω)))
  have hmax0 : ∀ ω : Bool × Bool, pdmmMaxThreshold G a 1 0 (Z₀ ω 0) = if ω.2 then 2 else 1 := by
    rintro ⟨b₁, b₂⟩; rw [k2_maxThreshold_zero]; cases b₂ <;> simp [Z₀, colliderZ₀] <;> norm_num
  have hmax1 : ∀ ω : Bool × Bool, pdmmMaxThreshold G a 1 1 (Z₀ ω 1) = -3 := fun ω ↦ by
    rw [k2_maxThreshold_one]; simp [Z₀, colliderZ₀]; norm_num
  have hup0 : ∀ ω : Bool × Bool,
      pdmmMedUpperThreshold G a 1 0 (Z₀ ω 0) = if ω.2 then 4 else 3 := by
    rintro ⟨b₁, b₂⟩; rw [k2_medUpperThreshold_zero]; cases b₂ <;> simp [Z₀, colliderZ₀] <;> norm_num
  have hup1 : ∀ ω : Bool × Bool, pdmmMedUpperThreshold G a 1 1 (Z₀ ω 1) = -1 := fun ω ↦ by
    rw [k2_medUpperThreshold_one]; simp [Z₀, colliderZ₀]; norm_num
  have hindep : IndepFun Z₀ S boolProdUniform :=
    indepFun_fst_snd_boolProdUniform.symm.comp
      (Measurable.of_discrete : Measurable fun b : Bool ↦ fun u : Fin 2 ↦
        fun _ : G.neighborFinset u ↦ if u = 0 then (if b then (-3 : ℝ) else -2) else -2)
      (Measurable.of_discrete : Measurable fun b : Bool ↦ ![if b then (3 / 2 : ℝ) else 0, 0])
  have hno_hit : ∀ ω : Bool × Bool,
      pdmmMaxThreshold G a 1 0 ((pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) 0).2 0) ≠ S ω 0 ∧
      pdmmMaxThreshold G a 1 1 ((pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) 0).2 1) ≠ S ω 1 ∧
      pdmmMedLowerThreshold G a 1 0 ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) 0).2 0) ≠ S ω 0 ∧
      pdmmMedLowerThreshold G a 1 1 ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) 0).2 1) ≠ S ω 1 ∧
      pdmmMedUpperThreshold G a 1 0 ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) 0).2 0) ≠ S ω 0 ∧
      pdmmMedUpperThreshold G a 1 1 ((pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) 0).2 1) ≠ S ω 1 := by
    rintro ⟨b₁, b₂⟩
    have h0 : pdmmMaxThreshold G a 1 0 (Z₀ (b₁, b₂) 0) ≠ S (b₁, b₂) 0 := by
      rw [hmax0]; cases b₁ <;> cases b₂ <;> simp [S, colliderS] <;> norm_num
    have h1 : pdmmMaxThreshold G a 1 1 (Z₀ (b₁, b₂) 1) ≠ S (b₁, b₂) 1 := by
      rw [hmax1]; cases b₁ <;> simp [S, colliderS]
    have hu : pdmmMedUpperThreshold G a 1 0 (Z₀ (b₁, b₂) 0) ≠ S (b₁, b₂) 0 := by
      rw [hup0]; cases b₁ <;> cases b₂ <;> simp [S, colliderS] <;> norm_num
    have hu1 : pdmmMedUpperThreshold G a 1 1 (Z₀ (b₁, b₂) 1) ≠ S (b₁, b₂) 1 := by
      rw [hup1]; cases b₁ <;> simp [S, colliderS]
    exact ⟨h0, h1, h0, h1, hu, hu1⟩
  have hYmax0 : ∀ ω : Bool × Bool, Y_max 0 ω = !(ω.1 && !ω.2) := by
    rintro ⟨_ | _, _ | _⟩ <;> dsimp only [Y_max]
    · exact classical_decide_eq_true fun t ↦ by
        fin_cases t; change pdmmMaxThreshold G a 1 0 (Z₀ (false, false) 0) > S (false, false) 0
        rw [hmax0]; simp [S, colliderS]
    · exact classical_decide_eq_true fun t ↦ by
        fin_cases t; change pdmmMaxThreshold G a 1 0 (Z₀ (false, true) 0) > S (false, true) 0
        rw [hmax0]; simp [S, colliderS]
    · exact classical_decide_eq_false fun h ↦ by
        have ht := h 0
        change pdmmMaxThreshold G a 1 0 (Z₀ (true, false) 0) > S (true, false) 0 at ht
        rw [hmax0] at ht; simp [S, colliderS] at ht; linarith
    · exact classical_decide_eq_true fun t ↦ by
        fin_cases t; change pdmmMaxThreshold G a 1 0 (Z₀ (true, true) 0) > S (true, true) 0
        rw [hmax0]; simp [S, colliderS]; norm_num
  have hYmax1 : ∀ ω : Bool × Bool, Y_max 1 ω = false := fun ω ↦ by
    dsimp only [Y_max]; exact classical_decide_eq_false fun h ↦ by
      have h0 := h 0; change pdmmMaxThreshold G a 1 1 (Z₀ ω 1) > S ω 1 at h0
      rw [hmax1 ω] at h0; simp [S, colliderS] at h0; linarith
  have hYmed0 : ∀ ω : Bool × Bool, Y_med 0 ω = Y_max 0 ω := fun ω ↦ by
    dsimp only [Y_med, Y_max]
    refine classical_decide_congr ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩ <;> (fin_cases t; exact h 0)
  have hYmed1 : ∀ ω : Bool × Bool, Y_med 1 ω = false := fun ω ↦ by
    rw [show Y_med 1 ω = Y_max 1 ω from classical_decide_congr
      ⟨fun h t ↦ by fin_cases t; exact h 0, fun h t ↦ by fin_cases t; exact h 0⟩, hYmax1]
  have hY'med0 : ∀ ω : Bool × Bool, Y'_med 0 ω = false := fun ω ↦ by
    dsimp only [Y'_med]; exact classical_decide_eq_false fun h ↦ by
      have h0 := h 0; change pdmmMedUpperThreshold G a 1 0 (Z₀ ω 0) < S ω 0 at h0
      rw [hup0 ω] at h0; rcases ω with ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> simp [S, colliderS] at h0 <;> linarith
  have hY'med1 : ∀ ω : Bool × Bool, Y'_med 1 ω = true := fun ω ↦ by
    dsimp only [Y'_med]; exact classical_decide_eq_true fun t ↦ by
      fin_cases t; change pdmmMedUpperThreshold G a 1 1 (Z₀ ω 1) < S ω 1
      rw [hup1 ω]; simp [S, colliderS]
  have hEmax_eq : ({ω | Y_max 0 ω = true} : Set (Bool × Bool)) = {(true, false)}ᶜ := by
    ext ⟨b₁, b₂⟩; simp only [mem_ofPred_eq, hYmax0, mem_compl_iff, mem_singleton_iff, Prod.mk.injEq]
    cases b₁ <;> cases b₂ <;> simp
  have hEmed_eq : ({ω | Y_med 0 ω = true ∧ Y'_med 0 ω = false} : Set (Bool × Bool)) =
      {(true, false)}ᶜ := by
    ext ω; simp only [mem_ofPred_eq, hYmed0, hY'med0, and_true]
    rw [← mem_ofPred_eq (p := fun ω ↦ Y_max 0 ω = true), hEmax_eq]
  have hP_compl : boolProdUniform {(true, false)}ᶜ = 3 / 4 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _), boolProdUniform_singleton,
      one_sub_four_inv, div_eq_mul_inv]
  have hP_compl_pos : 0 < boolProdUniform {(true, false)}ᶜ := by rw [hP_compl]; norm_num
  have hQ_singleton : ∀ p : Bool × Bool,
      (boolProdUniform[|{(true, false)}ᶜ]) {p} = if p = (true, false) then 0 else (3 : ℝ≥0∞)⁻¹ := by
    intro p; rw [cond_apply (measurableSet_singleton _).compl boolProdUniform {p},
      show boolProdUniform {(true, false)}ᶜ = 3 * (4 : ℝ≥0∞)⁻¹ by
        rw [prob_compl_eq_one_sub (measurableSet_singleton _), boolProdUniform_singleton,
          one_sub_four_inv]]
    by_cases hp : p = (true, false)
    · subst hp; simp
    · rw [show ({(true, false)}ᶜ : Set (Bool × Bool)) ∩ {p} = {p} by
          ext q; simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff, and_iff_right_iff_imp]
          rintro rfl; exact hp,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp), boolProdUniform_singleton]
      exact three_mul_four_inv_inv_mul_four_inv
  have hQ_mi : mutualInfo (boolProdUniform[|{(true, false)}ᶜ]) =
      ENNReal.ofReal (Real.log 3 - (4 / 3) * Real.log 2) := by
    have _ : IsProbabilityMeasure (boolProdUniform[|{(true, false)}ᶜ]) :=
      cond_isProbabilityMeasure (ne_of_gt hP_compl_pos)
    refine mutualInfo_boolProd_collider ?_ ?_ ?_ ?_ <;> rw [hQ_singleton] <;> simp
  have hWmax_const : ∀ ω ∈ ({(true, false)}ᶜ : Set (Bool × Bool)),
      W_max ω = W_max (false, false) := by
    rintro ⟨b₁, b₂⟩ hω
    have htrue : Y_max 0 (b₁, b₂) = true := by
      change (b₁, b₂) ∈ ({ω | Y_max 0 ω = true} : Set (Bool × Bool)); rwa [hEmax_eq]
    dsimp only [W_max]
    refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · have hj : j.1 = 1 := Finset.mem_singleton.mp j.2; simp [S, colliderS, hj]
    · induction i using fin2_cases <;> simp [htrue, hYmax0, hYmax1, S, colliderS]
    · induction i using fin2_cases <;> simp [htrue, hYmax0, hYmax1]
  have hWmed_const : ∀ ω ∈ ({(true, false)}ᶜ : Set (Bool × Bool)),
      W_med ω = W_med (false, false) := by
    rintro ⟨b₁, b₂⟩ hω
    have htrue : Y_med 0 (b₁, b₂) = true := by
      rw [hYmed0]; change (b₁, b₂) ∈ ({ω | Y_max 0 ω = true} : Set (Bool × Bool)); rwa [hEmax_eq]
    dsimp only [W_med]
    refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · have hj : j.1 = 1 := Finset.mem_singleton.mp j.2; simp [S, colliderS, hj]
    · induction i using fin2_cases <;> simp [htrue, hYmed0, hYmax0, hYmed1, hY'med1, S]
    · induction i using fin2_cases <;> simp [htrue, hYmed0, hYmax0, hYmed1, hY'med0, hY'med1]
  have hxMax_tt_ft : (pdmmMaxTrajectory G a 1 (S (true, true)) (Z₀ (true, true)) 0).1 =
      (pdmmMaxTrajectory G a 1 (S (false, true)) (Z₀ (false, true)) 0).1 := by
    refine fin2_eq_iff ?_ ?_
    · change max (pdmmMaxThreshold G a 1 0 (Z₀ (true, true) 0)) (S (true, true) 0) =
        max (pdmmMaxThreshold G a 1 0 (Z₀ (false, true) 0)) (S (false, true) 0)
      rw [hmax0, hmax0]; simp [S, colliderS]; norm_num
    · change max (pdmmMaxThreshold G a 1 1 (Z₀ (true, true) 1)) (S (true, true) 1) =
        max (pdmmMaxThreshold G a 1 1 (Z₀ (false, true) 1)) (S (false, true) 1)
      rw [hmax1 (true, true), hmax1 (false, true)]; simp [S, colliderS]
  have hxMed_tt_ft : (pdmmMedTrajectory G a 1 (S (true, true)) (Z₀ (true, true)) 0).1 =
      (pdmmMedTrajectory G a 1 (S (false, true)) (Z₀ (false, true)) 0).1 := by
    refine fin2_eq_iff ?_ ?_
    · change pdmmMedXUpdate G a 1 0 (S (true, true) 0) (Z₀ (true, true) 0) =
        pdmmMedXUpdate G a 1 0 (S (false, true) 0) (Z₀ (false, true) 0)
      rw [k2_medXUpdate_eq, k2_medXUpdate_eq, hmax0, hmax0, hup0, hup0]
      simp [S, colliderS]; norm_num
    · change pdmmMedXUpdate G a 1 1 (S (true, true) 1) (Z₀ (true, true) 1) =
        pdmmMedXUpdate G a 1 1 (S (false, true) 1) (Z₀ (false, true) 1)
      rw [k2_medXUpdate_eq, k2_medXUpdate_eq, hmax1 (true, true), hmax1 (false, true),
        hup1 (true, true), hup1 (false, true)]; simp [S, colliderS]
  have hOmax_mi : mutualInfoRV (fun ω ↦ S ω 0) O_max (boolProdUniform[|{(true, false)}ᶜ]) =
      ENNReal.ofReal (Real.log 3 - (4 / 3) * Real.log 2) :=
    collider_obs_mi_eq (measurableSet_singleton _).compl rfl (ne_of_gt hP_compl_pos) hQ_mi S
      (fun _ ↦ rfl) (fun _ ↦ rfl) Z₀ (fun _ ↦ rfl) rfl
      (fun ω t ↦ (pdmmMaxTrajectory G a 1 (S ω) (Z₀ ω) t).1) hxMax_tt_ft
  have hOmed_mi : mutualInfoRV (fun ω ↦ S ω 0) O_med (boolProdUniform[|{(true, false)}ᶜ]) =
      ENNReal.ofReal (Real.log 3 - (4 / 3) * Real.log 2) :=
    collider_obs_mi_eq (measurableSet_singleton _).compl rfl (ne_of_gt hP_compl_pos) hQ_mi S
      (fun _ ↦ rfl) (fun _ ↦ rfl) Z₀ (fun _ ↦ rfl) rfl
      (fun ω t ↦ (pdmmMedTrajectory G a 1 (S ω) (Z₀ ω) t).1) hxMed_tt_ft
  have hO_pos : 0 < ENNReal.ofReal (Real.log 3 - (4 / 3) * Real.log 2) :=
    ENNReal.ofReal_pos.mpr log_three_sub_four_thirds_log_two_pos
  have hWmax_mi : mutualInfoRV (fun ω ↦ S ω 0) W_max (boolProdUniform[|{(true, false)}ᶜ]) = 0 :=
    mutualInfoRV_cond_const_on Measurable.of_discrete (measurableSet_singleton _).compl
      (ne_of_gt hP_compl_pos) hWmax_const
  have hWmed_mi : mutualInfoRV (fun ω ↦ S ω 0) W_med (boolProdUniform[|{(true, false)}ᶜ]) = 0 :=
    mutualInfoRV_cond_const_on Measurable.of_discrete (measurableSet_singleton _).compl
      (ne_of_gt hP_compl_pos) hWmed_const
  have hEmax_eq' : {ω | @decide (∀ t : Fin 1, pdmmMaxThreshold G a 1 0
      ((pdmmMaxTrajectory G a 1 ![if ω.1 = true then (3 / 2 : ℝ) else 0, 0]
        (fun u _ ↦ if u = 0 then (if ω.2 = true then (-3 : ℝ) else -2) else -2) t.1).2 0) >
      (![if ω.1 = true then (3 / 2 : ℝ) else 0, 0] : Fin 2 → ℝ) 0)
      (Classical.propDecidable _) = true} = {(true, false)}ᶜ := hEmax_eq
  have hEmed_eq' : {ω | @decide (∀ t : Fin 1, pdmmMedLowerThreshold G a 1 0
      ((pdmmMedTrajectory G a 1 ![if ω.1 = true then (3 / 2 : ℝ) else 0, 0]
        (fun u _ ↦ if u = 0 then (if ω.2 = true then (-3 : ℝ) else -2) else -2) t.1).2 0) >
      (![if ω.1 = true then (3 / 2 : ℝ) else 0, 0] : Fin 2 → ℝ) 0)
      (Classical.propDecidable _) = true ∧
    @decide (∀ t : Fin 1, pdmmMedUpperThreshold G a 1 0
      ((pdmmMedTrajectory G a 1 ![if ω.1 = true then (3 / 2 : ℝ) else 0, 0]
        (fun u _ ↦ if u = 0 then (if ω.2 = true then (-3 : ℝ) else -2) else -2) t.1).2 0) <
      (![if ω.1 = true then (3 / 2 : ℝ) else 0, 0] : Fin 2 → ℝ) 0)
      (Classical.propDecidable _) = false} = {(true, false)}ᶜ := hEmed_eq
  rw [hEmax_eq', hEmed_eq']
  refine ⟨edgeIncidence_linearOrderIncidence G, by decide, ⟨1, by simp⟩, hindep, hno_hit,
    hP_compl, hP_compl_pos, hWmax_const, hWmax_mi, hOmax_mi, lt_of_lt_of_eq hO_pos hOmax_mi.symm,
    lt_of_eq_of_lt hWmax_mi (lt_of_lt_of_eq hO_pos hOmax_mi.symm), hP_compl, hP_compl_pos,
    hWmed_const, hWmed_mi, hOmed_mi, lt_of_lt_of_eq hO_pos hOmed_mi.symm,
    lt_of_eq_of_lt hWmed_mi (lt_of_lt_of_eq hO_pos hOmed_mi.symm)⟩
end PDMMCounterexamples
end Papers.arxiv_2601_13001
