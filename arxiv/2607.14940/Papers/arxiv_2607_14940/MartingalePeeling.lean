module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phevos Paschalidis, Constantinos
   Daskalakis, Devavrat Shah, "Causal Inference for Sequential Settings under Interference and
   Latent Confounding", arXiv:2607.14940 (v1), https://arxiv.org/abs/2607.14940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Martingale Tail-to-MGF, Chernoff, and Dyadic Peeling Lemmas

Finite-space concentration lemmas from Appendix C.3 of Paschalidis, Daskalakis, and Shah
(`arXiv:2607.14940v1`): finite event probability `finProb`, Bernstein and sub-Gaussian
tail-to-MGF conversions, sequential Markov exponential supermartingale and Chernoff bounds, and
dyadic variance peeling with explicit variance floor `v₀ ∈ (0, J]`.

## Source correspondence (`arXiv:2607.14940v1`, Appendix C.3, `main_revised.tex`)

- Finite probability helpers: `finProb`, `finProb_eq_sum_filter`, `finProb_union_le`,
  `finProb_biUnion_le`, `finProb_compl`, `finProb_le_one`.
- `\label{lem:tail_to_mgf}`: `bernsteinMgfConst`, `subgaussianMgfConst`, `tail_to_mgf_bernstein`,
  `tail_to_mgf_bernstein_exists`, `tail_to_mgf_subgaussian`, `tail_to_mgf_subgaussian_of_nonneg`,
  `tail_to_mgf_subgaussian_exists`.
- `\label{lem:martingale_mgf}`: `prevState`, `markovTrajProb`, `markovTrajProb_sum`,
  `markov_exp_supermartingale_le_one`, `martingale_mgf_upper_bound`, `martingale_mgf_bound`,
  `martingale_bernstein_bound`, `martingale_bernstein_pre_peeling`, `martingale_subgaussian_bound`.
- `\label{lem:martingale_mgf_peeling}`: `martingale_mgf_peeling_floor`, `martingale_mgf_peeling`,
  `martingale_mgf_peeling_log`, `martingale_mgf_peeling_linear`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2607_14940

universe u

/-! ### 1. Finite-space event probabilities -/

section FiniteProb

variable {Ω : Type*} [Fintype Ω]

/-- Probability mass of an event `E : Set Ω` under finite weights `p : Ω → ℝ`. -/
noncomputable def finProb (p : Ω → ℝ) (E : Set Ω) : ℝ := ∑ ω, E.indicator p ω

/-- Definitional unfolding of `finProb`. -/
lemma finProb_def (p : Ω → ℝ) (E : Set Ω) : finProb p E = ∑ ω, E.indicator p ω := rfl

/-- Expression of `finProb` as a filtered finite sum when membership in `E` is decidable. -/
lemma finProb_eq_sum_filter (p : Ω → ℝ) (E : Set Ω) [DecidablePred (· ∈ E)] :
    finProb p E = ∑ ω with ω ∈ E, p ω := by
  classical rw [finProb_def]; simp only [Set.indicator_apply]; rw [← Finset.sum_filter]

/-- `finProb` of the empty event is `0`. -/
@[simp] lemma finProb_empty (p : Ω → ℝ) : finProb p ∅ = 0 := by simp [finProb_def]

/-- `finProb` of the universal event is the total weight `∑ ω, p ω`. -/
@[simp] lemma finProb_univ (p : Ω → ℝ) : finProb p Set.univ = ∑ ω, p ω := by simp [finProb_def]

/-- Nonnegativity of `finProb` for nonnegative weights. -/
lemma finProb_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (E : Set Ω) : 0 ≤ finProb p E :=
  Finset.sum_nonneg fun ω _ ↦ Set.indicator_nonneg (fun _ _ ↦ hp ω) ω

/-- Monotonicity of `finProb` under event inclusion for nonnegative weights. -/
lemma finProb_mono {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {E F : Set Ω} (hEF : E ⊆ F) :
    finProb p E ≤ finProb p F :=
  Finset.sum_le_sum fun ω _ ↦ Set.indicator_le_indicator_of_subset hEF (fun _ ↦ hp ω) ω

/-- Binary union bound for `finProb` under nonnegative weights. -/
lemma finProb_union_le {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (E F : Set Ω) :
    finProb p (E ∪ F) ≤ finProb p E + finProb p F := by
  rw [finProb_def, finProb_def, finProb_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ ↦ by
    by_cases hE : ω ∈ E <;> by_cases hF : ω ∈ F <;> simp [Set.indicator, hE, hF, hp ω]

/-- Finite union bound for `finProb` over a `Finset` of indices. -/
lemma finProb_biUnion_le {ι : Type*} {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (s : Finset ι) (E : ι → Set Ω) : finProb p (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, finProb p (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, show (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i by ext ω; simp]
    exact (finProb_union_le hp _ _).trans (add_le_add le_rfl ih)

/-- Complement identity `finProb p Eᶜ = 1 - finProb p E` for normalized weights. -/
lemma finProb_compl {p : Ω → ℝ} (hp_sum : ∑ ω, p ω = 1) (E : Set Ω) :
    finProb p Eᶜ = 1 - finProb p E := by
  have : finProb p E + finProb p Eᶜ = ∑ ω, p ω := by
    rw [finProb_def, finProb_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ ↦ by by_cases hE : ω ∈ E <;> simp [Set.indicator, hE]
  linarith

/-- Upper bound `finProb p E ≤ 1` for normalized nonnegative weights. -/
lemma finProb_le_one {p : Ω → ℝ} (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1) (E : Set Ω) :
    finProb p E ≤ 1 := by simpa [finProb_univ, hp_sum] using finProb_mono hp_nn (Set.subset_univ E)

end FiniteProb

/-! ### 2. Tail-to-MGF conversion -/

section TailToMGF

/-- Explicit MGF variance-proxy constant `C * (1 / c + 4 / c ^ 2) + 1 / (2 * c)` for the
Bernstein (sub-exponential) tail-to-MGF bound. -/
noncomputable def bernsteinMgfConst (C c : ℝ) : ℝ := C * (1 / c + 4 / c ^ 2) + 1 / (2 * c)

/-- Definitional unfolding of `bernsteinMgfConst`. -/
lemma bernsteinMgfConst_def (C c : ℝ) :
    bernsteinMgfConst C c = C * (1 / c + 4 / c ^ 2) + 1 / (2 * c) := rfl

/-- Positivity of `bernsteinMgfConst C c` when `0 < C` and `0 < c`. -/
lemma bernsteinMgfConst_pos {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : 0 < bernsteinMgfConst C c := by
  rw [bernsteinMgfConst_def]; positivity

/-- Explicit MGF variance-proxy constant `C / c + 1 / (2 * c)` for the sub-Gaussian tail-to-MGF
bound. -/
noncomputable def subgaussianMgfConst (C c : ℝ) : ℝ := C / c + 1 / (2 * c)

/-- Definitional unfolding of `subgaussianMgfConst`. -/
lemma subgaussianMgfConst_def (C c : ℝ) : subgaussianMgfConst C c = C / c + 1 / (2 * c) := rfl

/-- Positivity of `subgaussianMgfConst C c` when `0 < C` and `0 < c`. -/
lemma subgaussianMgfConst_pos {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    0 < subgaussianMgfConst C c := by rw [subgaussianMgfConst_def]; positivity

private lemma integral_exp_sub_one (a b : ℝ) :
    ∫ s in (0 : ℝ)..b, a * (Real.exp (a * s) - 1) = Real.exp (a * b) - 1 - a * b := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) b, HasDerivAt (fun t ↦ Real.exp (a * t) - 1 - a * t)
      (a * (Real.exp (a * s) - 1)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t ↦ a * t) a s := by simpa using (hasDerivAt_id s).const_mul a
    convert ((h1.exp.sub_const 1).sub h1) using 1; ring
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 b)

private lemma exp_sub_one_sub_le_integral {lam y : ℝ} (hlam : 0 ≤ lam) :
    Real.exp (lam * y) - 1 - lam * y ≤ lam ^ 2 * ∫ s in (0 : ℝ)..|y|, s * Real.exp (lam * s) := by
  have hint : ∀ a : ℝ, IntervalIntegrable (fun s : ℝ ↦ lam ^ 2 * (s * Real.exp (lam * s)))
      volume 0 a := fun a ↦ Continuous.intervalIntegrable (by fun_prop) 0 a
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy, ← integral_exp_sub_one lam y, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hy
      (Continuous.intervalIntegrable (by fun_prop) 0 y) (hint y) fun s _ ↦ ?_
    have h1 : (1 - lam * s) * Real.exp (lam * s) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(lam * s))] :
        1 - lam * s ≤ Real.exp (-(lam * s))) (Real.exp_pos _).le).trans
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    nlinarith
  · push Not at hy; set z : ℝ := -y
    rw [abs_of_neg hy, show Real.exp (lam * y) - 1 - lam * y = Real.exp (-lam * z) - 1 - -lam * z
      by rw [show y = -z by linarith]; ring_nf, ← integral_exp_sub_one (-lam) z,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith : 0 ≤ z)
      (Continuous.intervalIntegrable (by fun_prop) 0 z) (hint z) fun s hs ↦ ?_
    have hls : 0 ≤ lam * s := mul_nonneg hlam hs.1
    have h1 : 1 - Real.exp (-lam * s) ≤ lam * s * Real.exp (lam * s) :=
      (by linarith [Real.add_one_le_exp (-lam * s)] : 1 - Real.exp (-lam * s) ≤ lam * s).trans
        (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp hls) hls)
    nlinarith

private lemma mgf_of_tail_majorant {Ω : Type*} [Fintype Ω] (p D : Ω → ℝ) {lam A K₁ K₂ : ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1) (hmean : ∑ ω, p ω * D ω = 0)
    (hlam : 0 ≤ lam) (hA : 0 ≤ A) (hK₂ : 0 ≤ K₂) (G : ℝ → ℝ) (hG_int : IntegrableOn G (Set.Ioi 0))
    (hpt : ∀ s ∈ Set.Ioi (0 : ℝ), s * Real.exp (lam * s) * finProb p {ω | s ≤ |D ω|} ≤ G s)
    (hG_le : ∫ s in Set.Ioi (0 : ℝ), G s ≤ K₁ * A * Real.exp (K₂ * (lam ^ 2 * A))) :
    ∑ ω, p ω * Real.exp (lam * D ω) ≤ Real.exp ((K₁ + K₂) * lam ^ 2 * A) := by
  let g : Ω → ℝ → ℝ := fun ω s ↦
    p ω * (Set.Iic |D ω|).indicator (fun t ↦ t * Real.exp (lam * t)) s
  have hg_int : ∀ ω : Ω, IntegrableOn (g ω) (Set.Ioi 0) := fun ω ↦
    ((integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet).mpr (by
      rw [Set.Iic_inter_Ioi]
      exact (by fun_prop : Continuous fun t : ℝ ↦ t * Real.exp (lam * t)).integrableOn_Ioc))
      |>.const_mul (p ω)
  have hsum_eq : ∀ s : ℝ, s * Real.exp (lam * s) * finProb p {ω | s ≤ |D ω|} = ∑ ω, g ω s :=
    fun s ↦ by
      rw [finProb_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases hs : s ≤ |D ω| <;> simp [g, Set.indicator, hs]; ring
  have hF_int := IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun ω _ ↦ hg_int ω)
    (fun s _ ↦ (hsum_eq s).symm) measurableSet_Ioi
  have hswap : ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (lam * s) * finProb p {ω | s ≤ |D ω|} =
      ∑ ω, p ω * ∫ s in (0 : ℝ)..|D ω|, s * Real.exp (lam * s) := by
    simp_rw [hsum_eq]; rw [integral_finsetSum Finset.univ fun ω _ ↦ hg_int ω]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      simp only [g, integral_const_mul]
      rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
        intervalIntegral.integral_of_le (abs_nonneg (D ω))]
  have hmgf_int : ∑ ω, p ω * Real.exp (lam * D ω) ≤
      1 + lam ^ 2 * ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (lam * s) * finProb p {ω | s ≤ |D ω|} := by
    have hsplit : ∑ ω, p ω * (Real.exp (lam * D ω) - 1 - lam * D ω) =
        (∑ ω, p ω * Real.exp (lam * D ω)) - (∑ ω, p ω) - lam * ∑ ω, p ω * D ω := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [show ∑ ω, p ω * Real.exp (lam * D ω) =
        1 + ∑ ω, p ω * (Real.exp (lam * D ω) - 1 - lam * D ω) by rw [hsplit, hp_sum, hmean]; ring,
      hswap, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun ω _ ↦ ?_)
    have := mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_integral (y := D ω) hlam) (hp_nn ω)
    linarith [show p ω * (lam ^ 2 * ∫ s in (0 : ℝ)..|D ω|, s * Real.exp (lam * s)) =
      lam ^ 2 * (p ω * ∫ s in (0 : ℝ)..|D ω|, s * Real.exp (lam * s)) by ring]
  have hint_le := (setIntegral_mono_on hF_int hG_int measurableSet_Ioi hpt).trans hG_le
  set r : ℝ := lam ^ 2 * A
  have h1 : 1 ≤ Real.exp (K₂ * r) :=
    Real.one_le_exp (mul_nonneg hK₂ (mul_nonneg (sq_nonneg lam) hA))
  have hstep1 : ∑ ω, p ω * Real.exp (lam * D ω) ≤ (1 + K₁ * r) * Real.exp (K₂ * r) := by
    have := mul_le_mul_of_nonneg_left hint_le (sq_nonneg lam)
    nlinarith [show lam ^ 2 * (K₁ * A * Real.exp (K₂ * r)) = K₁ * r * Real.exp (K₂ * r) by
      dsimp only [r]; ring]
  exact hstep1.trans ((mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp (K₁ * r)] : 1 + K₁ * r ≤ Real.exp (K₁ * r))
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; dsimp only [r]; ring))

private lemma integrableOn_and_integral_Ioi_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun s : ℝ ↦ s * Real.exp (-α * s ^ 2)) (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-α * s ^ 2) = 1 / (2 * α) := by
  let g : ℝ → ℝ := fun s ↦ -(1 / (2 * α)) * Real.exp (-α * s ^ 2)
  have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (s * Real.exp (-α * s ^ 2)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -α * t ^ 2) (-α * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (-α)
    convert (h1.exp.const_mul (-(1 / (2 * α)))) using 1; field_simp
  have hnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s * Real.exp (-α * s ^ 2) := fun s hs ↦
    mul_nonneg (le_of_lt hs) (Real.exp_pos _).le
  have ht : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hα) (tendsto_pow_atTop (by norm_num)))).const_mul (-(1 / (2 * α)))
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn ht, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn ht]; simp [g]⟩

private lemma integrableOn_and_integral_Ioi_mul_exp_neg_mul {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun s : ℝ ↦ s * Real.exp (-β * s)) (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-β * s) = 1 / β ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ -(1 / β) * (s + 1 / β) * Real.exp (-β * s)
  have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt g (s * Real.exp (-β * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / β) * (t + 1 / β)) (-(1 / β)) s := by
      simpa using ((hasDerivAt_id s).add_const (1 / β)).const_mul (-(1 / β))
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (Real.exp (-β * s) * (-β)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-β)).exp
    convert h1.mul h2 using 1; field_simp; ring
  have hnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s * Real.exp (-β * s) := fun s hs ↦
    mul_nonneg (le_of_lt hs) (Real.exp_pos _).le
  have ht : Tendsto g atTop (𝓝 0) := by
    have ht1 : Tendsto (fun s : ℝ ↦ s * Real.exp (-β * s)) atTop (𝓝 0) :=
      (by simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Filter.Tendsto.const_mul_atTop hβ tendsto_id)).const_mul (1 / β) : Tendsto
        (fun s : ℝ ↦ (1 / β) * ((β * s) ^ 1 * Real.exp (-(β * s)))) atTop (𝓝 0)).congr fun s ↦ by
          rw [show -(β * s) = -β * s by ring, pow_one]; field_simp
    have ht2 : Tendsto (fun s : ℝ ↦ Real.exp (-β * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) tendsto_id)
    exact ((by convert (ht1.const_mul (-(1 / β))).add (ht2.const_mul (-(1 / β ^ 2))) using 1; simp :
      Tendsto (fun s : ℝ ↦ -(1 / β) * (s * Real.exp (-β * s)) +
        -(1 / β ^ 2) * Real.exp (-β * s)) atTop (𝓝 0))).congr fun s ↦ by simp only [g]; ring
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn ht, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn ht]
    simp only [g, zero_add, mul_zero, Real.exp_zero, mul_one]; ring⟩

private lemma exp_quad_complete_square {lam c A s : ℝ} (hc : 0 < c) (hA : 0 < A) :
    Real.exp (lam * s) * Real.exp (-c * (s ^ 2 / A)) ≤
      Real.exp (1 / (2 * c) * (lam ^ 2 * A)) * Real.exp (-(c / (2 * A)) * s ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ c / (2 * A) * (s - lam * A / c) ^ 2 := by positivity
  linarith [show 1 / (2 * c) * (lam ^ 2 * A) + -(c / (2 * A)) * s ^ 2 -
    (lam * s + -c * (s ^ 2 / A)) = c / (2 * A) * (s - lam * A / c) ^ 2 by field_simp; ring]

/-- Sub-exponential (Bernstein) tail-to-MGF conversion with explicit universal constants: for
every `|lam| ≤ c / (2 * b)`,
`∑ ω, p ω * exp (lam * D ω) ≤ exp (bernsteinMgfConst C c * lam ^ 2 * A)`. -/
theorem tail_to_mgf_bernstein {Ω : Type*} [Fintype Ω] (p D : Ω → ℝ) {C c A b lam : ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1) (hmean : ∑ ω, p ω * D ω = 0)
    (hC : 0 < C) (hc : 0 < c) (hA : 0 < A) (hb : 0 < b) (hAb : b ^ 2 ≤ A)
    (htail : ∀ u ≥ 0,
      finProb p {ω | u ≤ |D ω|} ≤ C * Real.exp (-c * min (u ^ 2 / A) (u / b)))
    (hlam : |lam| ≤ c / (2 * b)) :
    ∑ ω, p ω * Real.exp (lam * D ω) ≤ Real.exp (bernsteinMgfConst C c * lam ^ 2 * A) := by
  wlog hlam_nn : 0 ≤ lam generalizing D lam
  · simpa only [neg_mul_neg, neg_sq] using this (fun ω ↦ -D ω) (lam := -lam)
      (by simp only [mul_neg, Finset.sum_neg_distrib, hmean, neg_zero])
      (fun u hu ↦ by simpa only [abs_neg] using htail u hu) (by rwa [abs_neg]) (by linarith)
  have hlam_le : lam ≤ c / (2 * b) := (le_abs_self lam).trans hlam
  obtain ⟨hI1_int, hI1_val⟩ := integrableOn_and_integral_Ioi_mul_exp_neg_mul_sq
    (by positivity : 0 < c / (2 * A))
  obtain ⟨hI2_int, hI2_val⟩ := integrableOn_and_integral_Ioi_mul_exp_neg_mul
    (by positivity : 0 < c / (2 * b))
  set E_lam : ℝ := Real.exp (1 / (2 * c) * (lam ^ 2 * A))
  let G : ℝ → ℝ := fun s ↦
    C * (E_lam * (s * Real.exp (-(c / (2 * A)) * s ^ 2)) + s * Real.exp (-(c / (2 * b)) * s))
  rw [bernsteinMgfConst_def]
  refine mgf_of_tail_majorant p D hp_nn hp_sum hmean hlam_nn hA.le (by positivity) G
    (((hI1_int.const_mul E_lam).add hI2_int).const_mul C) ?_ ?_
  · intro s hs; have hs_pos : 0 < s := hs
    have hsplit : Real.exp (-c * min (s ^ 2 / A) (s / b)) ≤
        Real.exp (-c * (s ^ 2 / A)) + Real.exp (-c * (s / b)) := by
      rcases le_total (s ^ 2 / A) (s / b) with hle | hle
      · rw [min_eq_left hle]; linarith [Real.exp_pos (-c * (s / b))]
      · rw [min_eq_right hle]; linarith [Real.exp_pos (-c * (s ^ 2 / A))]
    have h1 := exp_quad_complete_square (lam := lam) (s := s) hc hA
    have h2 : Real.exp (lam * s) * Real.exp (-c * (s / b)) ≤ Real.exp (-(c / (2 * b)) * s) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hlam_le hs_pos.le
      linarith [show c / (2 * b) * s + -c * (s / b) = -(c / (2 * b)) * s by field_simp; ring]
    have hstep := mul_le_mul_of_nonneg_left ((htail s hs_pos.le).trans
      (mul_le_mul_of_nonneg_left hsplit hC.le)) (mul_nonneg hs_pos.le (Real.exp_pos (lam * s)).le)
    have hstep2 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hs_pos.le)
      (mul_le_mul_of_nonneg_left h2 hs_pos.le)) hC.le
    dsimp only [G, E_lam] at hstep2 ⊢; linarith
  · have hG_eval : ∫ s in Set.Ioi (0 : ℝ), G s = C * (E_lam * (A / c) + 4 * b ^ 2 / c ^ 2) := by
      simp only [G]; rw [integral_const_mul, integral_add (hI1_int.const_mul E_lam) hI2_int,
        integral_const_mul, hI1_val, hI2_val]; field_simp; ring
    have hE : 1 ≤ E_lam := Real.one_le_exp (by positivity)
    have h4 : (0 : ℝ) ≤ 4 * A / c ^ 2 := by positivity
    have hterm2 : 4 * b ^ 2 / c ^ 2 ≤ E_lam * (4 * A / c ^ 2) :=
      (by gcongr : 4 * b ^ 2 / c ^ 2 ≤ 4 * A / c ^ 2).trans (by nlinarith)
    rw [hG_eval]
    exact (by gcongr : C * (E_lam * (A / c) + 4 * b ^ 2 / c ^ 2) ≤
      C * (E_lam * (A / c) + E_lam * (4 * A / c ^ 2))).trans_eq (by ring)

/-- Existential form of the Bernstein tail-to-MGF conversion with constants `c', C' > 0`
depending only on `(C, c)`, uniformly over all finite probability spaces and scales. -/
theorem tail_to_mgf_bernstein_exists {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ c' > 0, ∃ C' > 0,
      ∀ {Ω : Type u} [Fintype Ω] (p D : Ω → ℝ) {A b lam : ℝ},
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) → (∑ ω, p ω * D ω = 0) → 0 < A → 0 < b → b ^ 2 ≤ A →
        (∀ u ≥ 0, finProb p {ω | u ≤ |D ω|} ≤ C * Real.exp (-c * min (u ^ 2 / A) (u / b))) →
        |lam| ≤ c' / b → ∑ ω, p ω * Real.exp (lam * D ω) ≤ Real.exp (C' * lam ^ 2 * A) :=
  ⟨c / 2, by positivity, bernsteinMgfConst C c, bernsteinMgfConst_pos hC hc,
    fun p D _ b _ hp_nn hp_sum hmean hA hb hAb htail hlam ↦
      tail_to_mgf_bernstein p D hp_nn hp_sum hmean hC hc hA hb hAb htail
        (by rwa [show c / 2 / b = c / (2 * b) by ring] at hlam)⟩

/-- Sub-Gaussian tail-to-MGF conversion with explicit universal constants: for every real `lam`,
`∑ ω, p ω * exp (lam * D ω) ≤ exp (subgaussianMgfConst C c * lam ^ 2 * A)`. -/
theorem tail_to_mgf_subgaussian {Ω : Type*} [Fintype Ω] (p D : Ω → ℝ) {C c A : ℝ} (lam : ℝ)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1) (hmean : ∑ ω, p ω * D ω = 0)
    (hC : 0 < C) (hc : 0 < c) (hA : 0 < A)
    (htail : ∀ u ≥ 0, finProb p {ω | u ≤ |D ω|} ≤ C * Real.exp (-c * (u ^ 2 / A))) :
    ∑ ω, p ω * Real.exp (lam * D ω) ≤ Real.exp (subgaussianMgfConst C c * lam ^ 2 * A) := by
  wlog hlam_nn : 0 ≤ lam generalizing D lam
  · simpa only [neg_mul_neg, neg_sq] using this (fun ω ↦ -D ω) (-lam)
      (by simp only [mul_neg, Finset.sum_neg_distrib, hmean, neg_zero])
      (fun u hu ↦ by simpa only [abs_neg] using htail u hu) (by linarith)
  obtain ⟨hI1_int, hI1_val⟩ := integrableOn_and_integral_Ioi_mul_exp_neg_mul_sq
    (by positivity : 0 < c / (2 * A))
  set E_lam : ℝ := Real.exp (1 / (2 * c) * (lam ^ 2 * A))
  let G : ℝ → ℝ := fun s ↦ C * E_lam * (s * Real.exp (-(c / (2 * A)) * s ^ 2))
  rw [subgaussianMgfConst_def]
  refine mgf_of_tail_majorant p D hp_nn hp_sum hmean hlam_nn hA.le (by positivity) G
    (hI1_int.const_mul (C * E_lam)) ?_ ?_
  · intro s hs; have hs_pos : 0 < s := hs
    have hstep := mul_le_mul_of_nonneg_left (htail s hs_pos.le)
      (mul_nonneg hs_pos.le (Real.exp_pos (lam * s)).le)
    have hstep2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_quad_complete_square (lam := lam) (s := s) hc hA) hs_pos.le)
      hC.le
    dsimp only [G, E_lam] at hstep2 ⊢; linarith
  · simp only [G, integral_const_mul, hI1_val]
    exact le_of_eq (by dsimp only [E_lam]; field_simp)

/-- Sub-Gaussian tail-to-MGF conversion allowing the degenerate variance case `A = 0`
(where `D` vanishes on the support of `p`). -/
theorem tail_to_mgf_subgaussian_of_nonneg {Ω : Type*} [Fintype Ω]
    (p D : Ω → ℝ) {C c A : ℝ} (lam : ℝ)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : ∑ ω, p ω = 1) (hmean : ∑ ω, p ω * D ω = 0)
    (hC : 0 < C) (hc : 0 < c) (hA : 0 ≤ A)
    (hzero : A = 0 → ∀ ω, 0 < p ω → D ω = 0)
    (htail : 0 < A → ∀ u ≥ 0, finProb p {ω | u ≤ |D ω|} ≤ C * Real.exp (-c * (u ^ 2 / A))) :
    ∑ ω, p ω * Real.exp (lam * D ω) ≤ Real.exp (subgaussianMgfConst C c * lam ^ 2 * A) := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hsum : ∑ ω, p ω * Real.exp (lam * D ω) = ∑ ω, p ω := Finset.sum_congr rfl fun ω _ ↦ by
      rcases (hp_nn ω).eq_or_lt with hp0 | hp_pos
      · simp [← hp0]
      · simp [hzero rfl ω hp_pos]
    simp [hsum, hp_sum]
  · exact tail_to_mgf_subgaussian p D lam hp_nn hp_sum hmean hC hc hA_pos (htail hA_pos)

/-- Existential form of the sub-Gaussian tail-to-MGF conversion with constant `C' > 0`
depending only on `(C, c)`, uniformly over all finite probability spaces and variance proxies. -/
theorem tail_to_mgf_subgaussian_exists {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ C' > 0,
      ∀ {Ω : Type u} [Fintype Ω] (p D : Ω → ℝ) {A : ℝ} (lam : ℝ),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) → (∑ ω, p ω * D ω = 0) → 0 < A →
        (∀ u ≥ 0, finProb p {ω | u ≤ |D ω|} ≤ C * Real.exp (-c * (u ^ 2 / A))) →
        ∑ ω, p ω * Real.exp (lam * D ω) ≤ Real.exp (C' * lam ^ 2 * A) :=
  ⟨subgaussianMgfConst C c, subgaussianMgfConst_pos hC hc,
    fun p D _ lam hp_nn hp_sum hmean hA htail ↦
      tail_to_mgf_subgaussian p D lam hp_nn hp_sum hmean hC hc hA htail⟩

end TailToMGF

/-! ### 3. Sequential Markov exponential supermartingale and Chernoff bounds -/

section MartingaleMGF

section Traj

variable {T : ℕ} {S : Type*}

/-- Previous state along a discrete trajectory `x : Fin T → S` starting from `x0 : S`:
equals `x0` at step `0` and `x ⟨t.val - 1, _⟩` for `t.val > 0`. -/
def prevState (x0 : S) (x : Fin T → S) (t : Fin T) : S :=
  if t.val = 0 then x0 else x ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩

/-- Definitional unfolding of `prevState`. -/
lemma prevState_def (x0 : S) (x : Fin T → S) (t : Fin T) :
    prevState x0 x t =
      if t.val = 0 then x0 else x ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := rfl

/-- At `t = 0`, `prevState` returns the initial state `x0`. -/
@[simp] lemma prevState_zero (x0 : S) (x : Fin (T + 1) → S) : prevState x0 x 0 = x0 := by
  simp [prevState_def]

/-- At `t.succ`, `prevState` returns `x t.castSucc`. -/
@[simp] lemma prevState_succ (x0 : S) (x : Fin (T + 1) → S) (t : Fin T) :
    prevState x0 x t.succ = x t.castSucc := by
  simp only [prevState_def, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rfl

private lemma prevState_snoc_castSucc (x0 : S) (y : Fin T → S) (s : S) (t : Fin T) :
    prevState x0 (Fin.snoc (α := fun _ ↦ S) y s) t.castSucc = prevState x0 y t := by
  simp only [prevState_def, Fin.val_castSucc]; split_ifs
  · rfl
  · exact Fin.snoc_castSucc (α := fun _ ↦ S) s y ⟨t.val - 1, by omega⟩

private lemma prevState_snoc_last (x0 : S) (y : Fin T → S) (s : S) :
    prevState x0 (Fin.snoc (α := fun _ ↦ S) y s) (Fin.last T) =
      if h : T = 0 then x0 else y ⟨T - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩ := by
  simp only [prevState_def, Fin.val_last]; split_ifs with h
  · rfl
  · exact Fin.snoc_castSucc (α := fun _ ↦ S) s y ⟨T - 1, by omega⟩

/-- Joint probability of a discrete trajectory `x : Fin T → S` under initial state `x0 : S` and
time-inhomogeneous Markov transition probabilities `step : Fin T → S → S → ℝ`. -/
def markovTrajProb (x0 : S) (step : Fin T → S → S → ℝ) (x : Fin T → S) : ℝ :=
  ∏ t : Fin T, step t (prevState x0 x t) (x t)

/-- Definitional unfolding of `markovTrajProb`. -/
lemma markovTrajProb_def (x0 : S) (step : Fin T → S → S → ℝ) (x : Fin T → S) :
    markovTrajProb x0 step x = ∏ t : Fin T, step t (prevState x0 x t) (x t) := rfl

/-- Nonnegativity of `markovTrajProb` under nonnegative transition weights. -/
lemma markovTrajProb_nonneg (x0 : S) {step : Fin T → S → S → ℝ}
    (hstep_nn : ∀ t s₁ s₂, 0 ≤ step t s₁ s₂) (x : Fin T → S) : 0 ≤ markovTrajProb x0 step x :=
  Finset.prod_nonneg fun t _ ↦ hstep_nn t _ _

private lemma markovTrajProb_snoc (x0 : S) (step : Fin (T + 1) → S → S → ℝ) (y : Fin T → S)
    (s : S) : markovTrajProb x0 step (Fin.snoc (α := fun _ ↦ S) y s) =
      markovTrajProb x0 (fun t ↦ step t.castSucc) y * step (Fin.last T)
        (if h : T = 0 then x0 else y ⟨T - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩) s := by
  rw [markovTrajProb_def, markovTrajProb_def, Fin.prod_univ_castSucc,
    prevState_snoc_last, Fin.snoc_last]
  exact congrArg (· * _) (Finset.prod_congr rfl fun t _ ↦ by
    rw [prevState_snoc_castSucc, Fin.snoc_castSucc])

end Traj

/-- Normalization `∑ x, markovTrajProb x0 step x = 1` when each transition kernel sums to `1`. -/
theorem markovTrajProb_sum {T : ℕ} {S : Type*} [Fintype S] (x0 : S) (step : Fin T → S → S → ℝ)
    (hstep_sum : ∀ t s₁, ∑ s₂, step t s₁ s₂ = 1) :
    ∑ x : Fin T → S, markovTrajProb x0 step x = 1 := by
  induction T with
  | zero => simp [markovTrajProb_def]
  | succ T ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T + 1) ↦ S))]
    simp only [Fin.snocEquiv_apply, Fintype.sum_prod_type_right]
    simp_rw [markovTrajProb_snoc, ← Finset.mul_sum, hstep_sum, mul_one]
    exact ih (fun t ↦ step t.castSucc) (fun t ↦ hstep_sum t.castSucc)

/-- Exponential supermartingale bound for a discrete-time Markov trajectory: if every one-step
conditional MGF satisfies `∑ s, step t prev s * exp (lam * D t prev s) ≤ exp (C * lam ^ 2 * A)`,
then the trajectory-level exponential martingale has expectation at most `1`. -/
theorem markov_exp_supermartingale_le_one {T : ℕ} {S : Type*} [Fintype S]
    (x0 : S) (step : Fin T → S → S → ℝ) (D : Fin T → S → S → ℝ) (A : Fin T → S → ℝ) {C lam : ℝ}
    (hstep_nn : ∀ t s₁ s₂, 0 ≤ step t s₁ s₂)
    (hmgf : ∀ t prev,
      ∑ s, step t prev s * Real.exp (lam * D t prev s) ≤ Real.exp (C * lam ^ 2 * A t prev)) :
    ∑ x : Fin T → S, markovTrajProb x0 step x *
        Real.exp (lam * ∑ t, D t (prevState x0 x t) (x t) -
          C * lam ^ 2 * ∑ t, A t (prevState x0 x t)) ≤ 1 := by
  induction T with
  | zero => simp [markovTrajProb_def]
  | succ T ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (T + 1) ↦ S))]
    simp only [Fin.snocEquiv_apply, Fintype.sum_prod_type_right]
    refine (Finset.sum_le_sum fun y _ ↦ ?_).trans
      (ih (fun t ↦ step t.castSucc) (fun t ↦ D t.castSucc) (fun t ↦ A t.castSucc)
        (fun t ↦ hstep_nn t.castSucc) (fun t ↦ hmgf t.castSucc))
    set prevLast : S :=
      if h : T = 0 then x0 else y ⟨T - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩
    set w_pref : ℝ := markovTrajProb x0 (fun t ↦ step t.castSucc) y *
      Real.exp (lam * ∑ t : Fin T, D t.castSucc (prevState x0 y t) (y t) -
        C * lam ^ 2 * ∑ t : Fin T, A t.castSucc (prevState x0 y t))
    have hterm : ∀ s : S,
        let x' : Fin (T + 1) → S := Fin.snoc (α := fun _ ↦ S) y s
        markovTrajProb x0 step x' * Real.exp (lam * ∑ t, D t (prevState x0 x' t) (x' t) -
            C * lam ^ 2 * ∑ t, A t (prevState x0 x' t)) =
          (w_pref * Real.exp (-(C * lam ^ 2 * A (Fin.last T) prevLast))) *
            (step (Fin.last T) prevLast s * Real.exp (lam * D (Fin.last T) prevLast s)) := by
      intro s; dsimp only
      rw [markovTrajProb_snoc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        prevState_snoc_last, Fin.snoc_last]
      simp_rw [prevState_snoc_castSucc, Fin.snoc_castSucc]
      dsimp only [w_pref]
      rw [show Real.exp (lam * ((∑ t : Fin T, D t.castSucc (prevState x0 y t) (y t)) +
          D (Fin.last T) prevLast s) - C * lam ^ 2 * ((∑ t : Fin T, A t.castSucc
          (prevState x0 y t)) + A (Fin.last T) prevLast)) =
        Real.exp (lam * ∑ t : Fin T, D t.castSucc (prevState x0 y t) (y t) -
            C * lam ^ 2 * ∑ t : Fin T, A t.castSucc (prevState x0 y t)) *
          Real.exp (-(C * lam ^ 2 * A (Fin.last T) prevLast)) *
          Real.exp (lam * D (Fin.last T) prevLast s) by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hfac_nn : 0 ≤ w_pref * Real.exp (-(C * lam ^ 2 * A (Fin.last T) prevLast)) := by
      have := markovTrajProb_nonneg x0 (fun t ↦ hstep_nn t.castSucc) y; positivity
    exact (mul_le_mul_of_nonneg_left (hmgf (Fin.last T) prevLast) hfac_nn).trans_eq
      (by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])

section Chernoff

variable {T : ℕ} {S : Type*} [Fintype S] (x0 : S) (step : Fin T → S → S → ℝ)
  (D : Fin T → S → S → ℝ) (A : Fin T → S → ℝ)

/-- One-sided Chernoff bound for a discrete-time Markov martingale given a one-step conditional
MGF bound at `lam ≥ 0`. -/
theorem martingale_mgf_upper_bound {C lam u v : ℝ}
    (hstep_nn : ∀ t s₁ s₂, 0 ≤ step t s₁ s₂) (hC : 0 ≤ C) (hlam : 0 ≤ lam)
    (hmgf : ∀ t prev,
      ∑ s, step t prev s * Real.exp (lam * D t prev s) ≤ Real.exp (C * lam ^ 2 * A t prev)) :
    finProb (markovTrajProb x0 step)
      {x | u ≤ ∑ t, D t (prevState x0 x t) (x t) ∧ ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ≤
      Real.exp (-lam * u + C * lam ^ 2 * v ^ 2) := by
  let E : Set (Fin T → S) :=
    {x | u ≤ ∑ t, D t (prevState x0 x t) (x t) ∧ ∑ t, A t (prevState x0 x t) ≤ v ^ 2}
  have hpt : ∀ x : Fin T → S, E.indicator (markovTrajProb x0 step) x ≤
      Real.exp (-lam * u + C * lam ^ 2 * v ^ 2) * (markovTrajProb x0 step x *
        Real.exp (lam * ∑ t, D t (prevState x0 x t) (x t) -
          C * lam ^ 2 * ∑ t, A t (prevState x0 x t))) := fun x ↦ by
    have hprob := markovTrajProb_nonneg x0 hstep_nn x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      have h1 := mul_le_mul_of_nonneg_left hx.1 hlam
      have h2 := mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hC (sq_nonneg lam))
      have h3 : 1 ≤ Real.exp (-lam * u + C * lam ^ 2 * v ^ 2) *
          Real.exp (lam * ∑ t, D t (prevState x0 x t) (x t) -
            C * lam ^ 2 * ∑ t, A t (prevState x0 x t)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      linarith [mul_le_mul_of_nonneg_left h3 hprob]
    · rw [Set.indicator_of_notMem hx]; positivity
  have hsup := markov_exp_supermartingale_le_one x0 step D A hstep_nn hmgf
  refine ((Finset.sum_le_sum fun x _ ↦ hpt x).trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hsup (Real.exp_pos _).le

/-- Two-sided martingale Chernoff bound given a symmetric one-step conditional MGF bound
for `|μ| ≤ lam_max`. -/
theorem martingale_mgf_bound {C lam_max lam u v : ℝ}
    (hstep_nn : ∀ t s₁ s₂, 0 ≤ step t s₁ s₂)
    (hC : 0 ≤ C) (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ lam_max)
    (hmgf : ∀ μ, |μ| ≤ lam_max → ∀ t prev,
      ∑ s, step t prev s * Real.exp (μ * D t prev s) ≤ Real.exp (C * μ ^ 2 * A t prev)) :
    finProb (markovTrajProb x0 step)
      {x | u ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧ ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ≤
      2 * Real.exp (-lam * u + C * lam ^ 2 * v ^ 2) := by
  have hp_nn := markovTrajProb_nonneg x0 hstep_nn
  have hsub : {x : Fin T → S | u ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
        ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ⊆
      {x | u ≤ ∑ t, D t (prevState x0 x t) (x t) ∧ ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ∪
      {x | u ≤ ∑ t, (-D t (prevState x0 x t) (x t)) ∧ ∑ t, A t (prevState x0 x t) ≤ v ^ 2} :=
    fun x ⟨hu, hv⟩ ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib]
      exact (le_abs.mp hu).imp (fun h ↦ ⟨h, hv⟩) (fun h ↦ ⟨h, hv⟩)
  have hpos := martingale_mgf_upper_bound x0 step D A (u := u) (v := v) hstep_nn hC hlam_nn
    (hmgf lam (by rwa [abs_of_nonneg hlam_nn]))
  have hneg := martingale_mgf_upper_bound x0 step (fun t a b ↦ -D t a b) A (u := u) (v := v)
    hstep_nn hC hlam_nn (fun t prev ↦ by
      simpa only [mul_neg, neg_mul, neg_sq] using
        hmgf (-lam) (by rwa [abs_neg, abs_of_nonneg hlam_nn]) t prev)
  linarith [(finProb_mono hp_nn hsub).trans ((finProb_union_le hp_nn _ _).trans
    (add_le_add hpos hneg))]

/-- Optimized Bernstein martingale concentration bound on `{∑ A_t ≤ v ^ 2}`, obtained by
choosing `lam = min (u / (2 * C * v ^ 2)) lam_max` in `martingale_mgf_bound`. -/
theorem martingale_bernstein_bound {C lam_max u v : ℝ}
    (hstep_nn : ∀ t s₁ s₂, 0 ≤ step t s₁ s₂)
    (hC : 0 < C) (hlam_max : 0 < lam_max) (hu : 0 ≤ u) (hv : 0 < v)
    (hmgf : ∀ μ, |μ| ≤ lam_max → ∀ t prev,
      ∑ s, step t prev s * Real.exp (μ * D t prev s) ≤ Real.exp (C * μ ^ 2 * A t prev)) :
    finProb (markovTrajProb x0 step)
      {x | u ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧ ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ≤
      2 * Real.exp (-min (u ^ 2 / (4 * C * v ^ 2)) (lam_max * u / 2)) := by
  set lam : ℝ := min (u / (2 * C * v ^ 2)) lam_max
  have hlam_nn : 0 ≤ lam := le_min (by positivity) hlam_max.le
  refine (martingale_mgf_bound x0 step D A (u := u) (v := v)
    hstep_nn hC.le hlam_nn (min_le_right _ _) hmgf).trans ?_
  have hquad : C * lam ^ 2 * v ^ 2 ≤ lam * u / 2 := by
    have h1 : lam * (2 * C * v ^ 2) ≤ u := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    nlinarith
  have hmin : lam * u / 2 = min (u ^ 2 / (4 * C * v ^ 2)) (lam_max * u / 2) := by
    rw [show lam * u / 2 = lam * (u / 2) by ring, show u ^ 2 / (4 * C * v ^ 2) =
      u / (2 * C * v ^ 2) * (u / 2) by ring, show lam_max * u / 2 = lam_max * (u / 2) by ring]
    exact min_mul_of_nonneg _ _ (by linarith)
  gcongr; linarith

/-- Pre-peeling form of `martingale_bernstein_bound` at threshold `max (u * v) (b * u ^ 2)`. -/
theorem martingale_bernstein_pre_peeling {C lam_max b u v : ℝ}
    (hstep_nn : ∀ t s₁ s₂, 0 ≤ step t s₁ s₂)
    (hC : 0 < C) (hlam_max : 0 < lam_max) (hb : 0 < b) (hu : 0 ≤ u) (hv : 0 < v)
    (hmgf : ∀ μ, |μ| ≤ lam_max → ∀ t prev,
      ∑ s, step t prev s * Real.exp (μ * D t prev s) ≤ Real.exp (C * μ ^ 2 * A t prev)) :
    finProb (markovTrajProb x0 step)
      {x | max (u * v) (b * u ^ 2) ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧
        ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ≤
      2 * Real.exp (-min (1 / (4 * C)) (lam_max * b / 2) * u ^ 2) := by
  set w : ℝ := max (u * v) (b * u ^ 2)
  have hw_nn : 0 ≤ w := le_trans (by positivity : 0 ≤ b * u ^ 2) (le_max_right _ _)
  refine (martingale_bernstein_bound x0 step D A (u := w) (v := v)
    hstep_nn hC hlam_max hw_nn hv hmgf).trans ?_
  have h1 : 1 / (4 * C) * u ^ 2 ≤ w ^ 2 / (4 * C * v ^ 2) := by
    have hsq : (u * v) ^ 2 ≤ w ^ 2 := by
      nlinarith [mul_nonneg hu hv.le, le_max_left (u * v) (b * u ^ 2)]
    rw [show 1 / (4 * C) * u ^ 2 = (u * v) ^ 2 / (4 * C * v ^ 2) by field_simp]; gcongr
  have h2 : lam_max * b / 2 * u ^ 2 ≤ lam_max * w / 2 := by
    linarith [mul_le_mul_of_nonneg_left (le_max_right (u * v) (b * u ^ 2)) hlam_max.le]
  have hmin : min (1 / (4 * C)) (lam_max * b / 2) * u ^ 2 ≤
      min (w ^ 2 / (4 * C * v ^ 2)) (lam_max * w / 2) := by
    rw [min_mul_of_nonneg _ _ (sq_nonneg u)]; exact min_le_min h1 h2
  gcongr; linarith

/-- Optimized sub-Gaussian martingale concentration bound on `{∑ A_t ≤ v ^ 2}` when the
one-step conditional MGF bound holds for every real tilt `μ`. -/
theorem martingale_subgaussian_bound {C u v : ℝ}
    (hstep_nn : ∀ t s₁ s₂, 0 ≤ step t s₁ s₂) (hC : 0 < C) (hu : 0 ≤ u) (hv : 0 < v)
    (hmgf : ∀ μ : ℝ, ∀ t prev,
      ∑ s, step t prev s * Real.exp (μ * D t prev s) ≤ Real.exp (C * μ ^ 2 * A t prev)) :
    finProb (markovTrajProb x0 step)
      {x | u ≤ |∑ t, D t (prevState x0 x t) (x t)| ∧ ∑ t, A t (prevState x0 x t) ≤ v ^ 2} ≤
      2 * Real.exp (-(u ^ 2 / (4 * C * v ^ 2))) := by
  set lam : ℝ := u / (2 * C * v ^ 2)
  have hbound := martingale_mgf_bound x0 step D A (lam_max := lam) (lam := lam) (u := u) (v := v)
    hstep_nn hC.le (by positivity) le_rfl (fun μ _ ↦ hmgf μ)
  rwa [show -lam * u + C * lam ^ 2 * v ^ 2 = -(u ^ 2 / (4 * C * v ^ 2)) by
    simp only [lam]; field_simp; ring] at hbound

end Chernoff

end MartingaleMGF

/-! ### 4. Dyadic variance peeling -/

section Peeling

private lemma two_pow_ceil_log_ge {v₀ J : ℝ} (hv₀ : 0 < v₀) (hJ : v₀ ≤ J) :
    J ≤ (2 : ℝ) ^ (Nat.ceil (Real.log (J / v₀) / Real.log 2)) * v₀ := by
  set N₀ : ℕ := Nat.ceil (Real.log (J / v₀) / Real.log 2)
  have hle : Real.log (J / v₀) ≤ (N₀ : ℝ) * Real.log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num))).mp (Nat.le_ceil _)
  refine (div_le_iff₀ hv₀).mp ?_
  rw [← Real.exp_log (div_pos (lt_of_lt_of_le hv₀ hJ) hv₀),
    ← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ N₀), Real.log_pow]
  exact Real.exp_le_exp.mpr hle

variable {Ω : Type*} [Fintype Ω] (p S_val V_val : Ω → ℝ)

/-- General dyadic peeling inequality with an explicit variance floor `v₀ ∈ (0, J]`.
Converts fixed-variance slice bounds at threshold `max (u' * v) (b * u' ^ 2)` into a
self-normalized random-variance bound at threshold `max (u * √V) (max (u * v₀) (b * u ^ 2))`. -/
theorem martingale_mgf_peeling_floor {v₀ J b K c u : ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hV_nn : ∀ ω, 0 ≤ V_val ω) (hV_le : ∀ ω, Real.sqrt (V_val ω) ≤ J)
    (hv₀ : 0 < v₀) (hJ : v₀ ≤ J) (hb : 0 ≤ b) (hK : 0 ≤ K) (hc : 0 ≤ c) (hu : 0 < u)
    (hslice : ∀ u' > 0, ∀ v > 0,
      finProb p {ω | max (u' * v) (b * u' ^ 2) ≤ |S_val ω| ∧ V_val ω ≤ v ^ 2} ≤
        K * Real.exp (-c * u' ^ 2)) :
    finProb p {ω | max (u * Real.sqrt (V_val ω)) (max (u * v₀) (b * u ^ 2)) ≤ |S_val ω|} ≤
      ((Nat.ceil (Real.log (J / v₀) / Real.log 2) + 1 : ℕ) : ℝ) *
        K * Real.exp (-(c / 4) * u ^ 2) := by
  classical
  set N₀ : ℕ := Nat.ceil (Real.log (J / v₀) / Real.log 2)
  set q : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (j + 1) * v₀
  let E_all : Set Ω :=
    {ω | max (u * Real.sqrt (V_val ω)) (max (u * v₀) (b * u ^ 2)) ≤ |S_val ω|}
  let E_low : Set Ω := {ω | max (u * v₀) (b * u ^ 2) ≤ |S_val ω| ∧ V_val ω ≤ v₀ ^ 2}
  let E_shell : ℕ → Set Ω := fun j ↦
    {ω | max ((u / 2) * q j) (b * (u / 2) ^ 2) ≤ |S_val ω| ∧ V_val ω ≤ (q j) ^ 2}
  have hsub : E_all ⊆ E_low ∪ ⋃ j ∈ Finset.range N₀, E_shell j := fun ω hω ↦ by
    by_cases hle0 : Real.sqrt (V_val ω) ≤ v₀
    · exact Or.inl ⟨le_trans (le_max_right _ _) hω,
        by nlinarith [Real.sq_sqrt (hV_nn ω), Real.sqrt_nonneg (V_val ω)]⟩
    · push Not at hle0
      have hV_top : Real.sqrt (V_val ω) ≤ (2 : ℝ) ^ N₀ * v₀ :=
        (hV_le ω).trans (two_pow_ceil_log_ge hv₀ hJ)
      have hN₀_pos : 0 < N₀ := by
        by_contra h0; push Not at h0
        rw [Nat.eq_zero_of_le_zero h0, pow_zero, one_mul] at hV_top; linarith
      have htop_q : Real.sqrt (V_val ω) ≤ q (N₀ - 1) := by
        simpa only [q, Nat.sub_add_cancel hN₀_pos] using hV_top
      have hex : ∃ j : ℕ, Real.sqrt (V_val ω) ≤ q j := ⟨N₀ - 1, htop_q⟩
      set j : ℕ := Nat.find hex with hj_def
      have hj_le : Real.sqrt (V_val ω) ≤ q j := Nat.find_spec hex
      have hj_lt : j < N₀ := by have := Nat.find_min' hex htop_q; omega
      have hj_gt : (2 : ℝ) ^ j * v₀ < Real.sqrt (V_val ω) := by
        cases hcase : j with
        | zero => simpa using hle0
        | succ m => exact lt_of_not_ge (Nat.find_min hex (by omega : m < Nat.find hex))
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_,
        by nlinarith [Real.sq_sqrt (hV_nn ω), Real.sqrt_nonneg (V_val ω)]⟩)
      have h1 : (u / 2) * q j ≤ u * Real.sqrt (V_val ω) := by
        rw [show (u / 2) * q j = u * ((2 : ℝ) ^ j * v₀) by simp only [q, pow_succ]; ring]
        exact mul_le_mul_of_nonneg_left hj_gt.le hu.le
      have h2 : b * (u / 2) ^ 2 ≤ b * u ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hb
      exact le_trans (max_le_max h1 (h2.trans (le_max_right _ _))) hω
  have hlow : finProb p E_low ≤ K * Real.exp (-(c / 4) * u ^ 2) :=
    (hslice u hu v₀ hv₀).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])) hK)
  have hshells : ∀ j ∈ Finset.range N₀,
      finProb p (E_shell j) ≤ K * Real.exp (-(c / 4) * u ^ 2) := fun j _ ↦ by
    have h1 := hslice (u / 2) (half_pos hu) (q j) (by positivity)
    rwa [show -c * (u / 2) ^ 2 = -(c / 4) * u ^ 2 by ring] at h1
  refine ((finProb_mono hp_nn hsub).trans ((finProb_union_le hp_nn _ _).trans
    (add_le_add le_rfl (finProb_biUnion_le hp_nn _ _)))).trans
    ((add_le_add hlow (Finset.sum_le_sum hshells)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Dyadic variance peeling for `f(u, v) = max (u * v) (b * u ^ 2)` when the variance floor
satisfies `v₀ ≤ b * u` (absorbing the low-variance slice `√V ≤ v₀` into `b * u ^ 2`). -/
theorem martingale_mgf_peeling {v₀ J b K c u : ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hV_nn : ∀ ω, 0 ≤ V_val ω) (hV_le : ∀ ω, Real.sqrt (V_val ω) ≤ J)
    (hv₀ : 0 < v₀) (hJ : v₀ ≤ J) (hb : 0 ≤ b) (hK : 0 ≤ K) (hc : 0 ≤ c) (hu : 0 < u)
    (hfloor : v₀ ≤ b * u)
    (hslice : ∀ u' > 0, ∀ v > 0,
      finProb p {ω | max (u' * v) (b * u' ^ 2) ≤ |S_val ω| ∧ V_val ω ≤ v ^ 2} ≤
        K * Real.exp (-c * u' ^ 2)) :
    finProb p {ω | max (u * Real.sqrt (V_val ω)) (b * u ^ 2) ≤ |S_val ω|} ≤
      ((Nat.ceil (Real.log (J / v₀) / Real.log 2) + 1 : ℕ) : ℝ) *
        K * Real.exp (-(c / 4) * u ^ 2) := by
  have hmax : max (u * v₀) (b * u ^ 2) = b * u ^ 2 :=
    max_eq_right (by simpa [sq, mul_left_comm] using mul_le_mul_of_nonneg_left hfloor hu.le)
  simpa only [hmax] using
    martingale_mgf_peeling_floor p S_val V_val hp_nn hV_nn hV_le hv₀ hJ hb hK hc hu hslice

/-- Logarithmic-prefactor form of `martingale_mgf_peeling`, bounding the dyadic slice count
`⌈log (J / v₀) / log 2⌉₊ + 1` above by `log (J / v₀) / log 2 + 2`. -/
theorem martingale_mgf_peeling_log {v₀ J b K c u : ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hV_nn : ∀ ω, 0 ≤ V_val ω) (hV_le : ∀ ω, Real.sqrt (V_val ω) ≤ J)
    (hv₀ : 0 < v₀) (hJ : v₀ ≤ J) (hb : 0 ≤ b) (hK : 0 ≤ K) (hc : 0 ≤ c) (hu : 0 < u)
    (hfloor : v₀ ≤ b * u)
    (hslice : ∀ u' > 0, ∀ v > 0,
      finProb p {ω | max (u' * v) (b * u' ^ 2) ≤ |S_val ω| ∧ V_val ω ≤ v ^ 2} ≤
        K * Real.exp (-c * u' ^ 2)) :
    finProb p {ω | max (u * Real.sqrt (V_val ω)) (b * u ^ 2) ≤ |S_val ω|} ≤
      (Real.log (J / v₀) / Real.log 2 + 2) * K * Real.exp (-(c / 4) * u ^ 2) := by
  have hlog_nn : 0 ≤ Real.log (J / v₀) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hv₀).mpr hJ)) (Real.log_pos (by norm_num)).le
  have hceil : ((Nat.ceil (Real.log (J / v₀) / Real.log 2) + 1 : ℕ) : ℝ) ≤
      Real.log (J / v₀) / Real.log 2 + 2 := by push_cast; linarith [Nat.ceil_lt_add_one hlog_nn]
  refine (martingale_mgf_peeling p S_val V_val hp_nn hV_nn hV_le hv₀ hJ hb hK hc hu hfloor
    hslice).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hceil (mul_nonneg hK (Real.exp_pos _).le)

/-- Dyadic variance peeling for the linear threshold `f(u, v) = u * v` when `√V` is bounded
both below by `v₀ > 0` and above by `J`. -/
theorem martingale_mgf_peeling_linear {v₀ J K c u : ℝ}
    (hp_nn : ∀ ω, 0 ≤ p ω) (hV_nn : ∀ ω, 0 ≤ V_val ω)
    (hV_ge : ∀ ω, v₀ ≤ Real.sqrt (V_val ω)) (hV_le : ∀ ω, Real.sqrt (V_val ω) ≤ J)
    (hv₀ : 0 < v₀) (hJ : v₀ ≤ J) (hK : 0 ≤ K) (hc : 0 ≤ c) (hu : 0 < u)
    (hslice : ∀ u' > 0, ∀ v > 0,
      finProb p {ω | u' * v ≤ |S_val ω| ∧ V_val ω ≤ v ^ 2} ≤ K * Real.exp (-c * u' ^ 2)) :
    finProb p {ω | u * Real.sqrt (V_val ω) ≤ |S_val ω|} ≤
      ((Nat.ceil (Real.log (J / v₀) / Real.log 2) + 1 : ℕ) : ℝ) *
        K * Real.exp (-(c / 4) * u ^ 2) := by
  have h := martingale_mgf_peeling_floor p S_val V_val (b := 0) hp_nn hV_nn hV_le hv₀ hJ le_rfl
    hK hc hu (fun u' hu' v hv ↦ by
      simpa only [zero_mul, max_eq_left (mul_pos hu' hv).le] using hslice u' hu' v hv)
  rwa [show {ω | max (u * Real.sqrt (V_val ω)) (max (u * v₀) (0 * u ^ 2)) ≤ |S_val ω|} =
    {ω | u * Real.sqrt (V_val ω) ≤ |S_val ω|} by
    ext ω; simp only [Set.mem_ofPred_eq, zero_mul, max_eq_left (mul_pos hu hv₀).le,
      max_eq_left (mul_le_mul_of_nonneg_left (hV_ge ω) hu.le)]] at h

end Peeling

end Papers.arxiv_2607_14940
