module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.BridgeSharpBound
public import Papers.arxiv_2609_16566.MomentStaircase
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.InfinitePi

/-!
# Coupon Collector with Reset: Model, PGF Data, Harmonic Staircase, and Moments

This module formalizes §§6.1–6.3 of `arXiv:2609.16566` under standard Lean axioms:
1. **Model & classical base law**: defines `ccpBaseLaw n` as the convolution of independent
   waiting times `geom1Law (((n - k : ℕ) : ℝ) / n)` (`k < n`), connects step-by-step
   uniform i.i.d. draws on `Fin (n + m)` to reset rate `ccpResetRate n m = m / (n + m)`,
   proves `ccpBaseLaw n (Set.Iio n) = 0`, and derives the closed-form PGF.
2. **PGF data & harmonic staircase (`Lemma 6.1` `\label{lem:ccp-p}`, `Lemma 6.2`
   `\label{lem:ccp-derivs}`)**: proves `p = 1 / C(n + m, n)`, exact formulas for `D₁` and
   `D₂`, and the polynomial representation of `iteratedDeriv r (Real.log ∘ pgf ...) s`
   in `ccpHarmonic n m 1, ..., ccpHarmonic n m r`.
3. **Closed-form moments**: derives
   `E[T] = (n + m) / m * (C - 1)`, `E[T] = n * (n + 1)` at `m = 1`,
   `E[T] ~ n ^ (m + 1) / (m * m!)`, and the closed-form variance.

## Main declarations

* `Papers.arxiv_2609_16566.ccpResetRate`, `ccpSurvivalProb`, `ccpBinom`, `ccpHarmonic`,
  `ccpBaseLaw`, `ccpCompletionLaw` — CCP parameters, harmonic sums, base and completion laws.
* `Papers.arxiv_2609_16566.pgf_ccpBaseLaw`, `ccpBaseLaw_Iio_self` — PGF and `T₀ ≥ n` a.s.
* `Papers.arxiv_2609_16566.memSuccessProb_ccpBaseLaw`, `memJet_ccpBaseLaw_one`,
  `memJet_ccpBaseLaw_two`, `exists_poly_iteratedDeriv_log_pgf_ccpBaseLaw` — Lemmas 6.1–6.2.
* `Papers.arxiv_2609_16566.integral_ccpCompletionLaw`,
  `tendsto_integral_ccpCompletionLaw_div`, `variance_ccpCompletionLaw` — §6.3 moments.

## Source correspondence

* `arXiv:2609.16566`, §§6.1–6.3.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### §6.1 Model, Combinatorial Parameters, and Step-by-Step Uniform Draws -/

/-- Catastrophe reset probability `q = m / (n + m)`. -/
def ccpResetRate (n m : ℕ) : ℝ := (m : ℝ) / ((n : ℝ) + (m : ℝ))

/-- Unapplied defining equation for `ccpResetRate`. -/
theorem ccpResetRate_def : ccpResetRate = fun n m : ℕ ↦ (m : ℝ) / ((n : ℝ) + (m : ℝ)) := by rfl

/-- Evaluation equation for `ccpResetRate`. -/
@[simp] theorem ccpResetRate_apply (n m : ℕ) :
    ccpResetRate n m = (m : ℝ) / ((n : ℝ) + (m : ℝ)) := by rfl

/-- Per-step survival probability `s = 1 - q = n / (n + m)`. -/
def ccpSurvivalProb (n m : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + (m : ℝ))

/-- Unapplied defining equation for `ccpSurvivalProb`. -/
theorem ccpSurvivalProb_def :
    ccpSurvivalProb = fun n m : ℕ ↦ (n : ℝ) / ((n : ℝ) + (m : ℝ)) := by rfl

/-- Evaluation equation for `ccpSurvivalProb`. -/
@[simp] theorem ccpSurvivalProb_apply (n m : ℕ) :
    ccpSurvivalProb n m = (n : ℝ) / ((n : ℝ) + (m : ℝ)) := by rfl

/-- Complementary identity `1 - ccpResetRate n m = ccpSurvivalProb n m` when `n + m ≠ 0`. -/
theorem one_sub_ccpResetRate {n m : ℕ} (hnm : n + m ≠ 0) :
    1 - ccpResetRate n m = ccpSurvivalProb n m := by
  have hden : (n : ℝ) + (m : ℝ) ≠ 0 := by exact_mod_cast hnm
  rw [ccpResetRate_apply, ccpSurvivalProb_apply]; field_simp; ring

/-- `ccpResetRate n m ∈ (0, 1)` whenever `1 ≤ n` and `1 ≤ m`. -/
theorem ccpResetRate_mem_Ioo {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ccpResetRate n m ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < (n : ℝ) + (m : ℝ) := add_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)
  exact ⟨div_pos (Nat.cast_pos.mpr hm) hden, (div_lt_one hden).mpr
    (by linarith [show (0 : ℝ) < (n : ℝ) from Nat.cast_pos.mpr hn])⟩

/-- `ccpSurvivalProb n m ∈ (0, 1)` whenever `1 ≤ n` and `1 ≤ m`. -/
theorem ccpSurvivalProb_mem_Ioo {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ccpSurvivalProb n m ∈ Set.Ioo (0 : ℝ) 1 := by
  have hq := ccpResetRate_mem_Ioo hn hm
  rw [← one_sub_ccpResetRate (by omega)]; exact ⟨sub_pos.mpr hq.2, by linarith [hq.1]⟩

/-- Binomial coefficient `C = (n + m).choose n`. -/
def ccpBinom (n m : ℕ) : ℕ := Nat.choose (n + m) n

/-- Unapplied defining equation for `ccpBinom`. -/
theorem ccpBinom_def : ccpBinom = fun n m : ℕ ↦ Nat.choose (n + m) n := by rfl

/-- Evaluation equation for `ccpBinom`. -/
@[simp] theorem ccpBinom_apply (n m : ℕ) : ccpBinom n m = Nat.choose (n + m) n := by rfl

/-- Positivity `1 ≤ ccpBinom n m` for all `n, m`. -/
theorem one_le_ccpBinom (n m : ℕ) : 1 ≤ ccpBinom n m := Nat.choose_pos (Nat.le_add_right n m)

/-- Strict inequality `1 < ccpBinom n m` whenever `1 ≤ n` and `1 ≤ m`. -/
theorem one_lt_ccpBinom {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : 1 < ccpBinom n m := by
  have h2 : n + 1 = (n + 1).choose n := (Nat.choose_succ_self_right n).symm
  have h3 : (n + 1).choose n ≤ (n + m).choose n := Nat.choose_le_choose n (by omega)
  rw [ccpBinom_apply]; omega

/-- Shifted finite harmonic sum `H^{(r)} = ∑_{j = m + 1}^{n + m} 1 / j ^ r`. -/
def ccpHarmonic (n m r : ℕ) : ℝ := ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / (j : ℝ) ^ r

/-- Unapplied defining equation for `ccpHarmonic`. -/
theorem ccpHarmonic_def : ccpHarmonic =
    fun n m r : ℕ ↦ ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / (j : ℝ) ^ r := by rfl

/-- Evaluation equation for `ccpHarmonic`. -/
@[simp] theorem ccpHarmonic_apply (n m r : ℕ) :
    ccpHarmonic n m r = ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / (j : ℝ) ^ r := by rfl

/-- Identity `ccpHarmonic n m 1 = harmonic (n + m) - harmonic m`. -/
theorem ccpHarmonic_one_eq_sub (n m : ℕ) :
    ccpHarmonic n m 1 = (harmonic (n + m) : ℝ) - (harmonic m : ℝ) := by
  rw [ccpHarmonic_apply, harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]; push_cast
  have hsplit : Finset.Icc 1 (n + m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (n + m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Finset.mem_Icc] at h1 h2; omega),
    show ∑ i ∈ Finset.Icc (m + 1) (n + m), (i : ℝ)⁻¹ =
      ∑ j ∈ Finset.Icc (m + 1) (n + m), (1 : ℝ) / (j : ℝ) ^ 1 from
      Finset.sum_congr rfl fun j _ ↦ by simp [one_div]]; ring

/-- Nonnegativity `0 ≤ ccpHarmonic n m r`. -/
theorem ccpHarmonic_nonneg (n m r : ℕ) : 0 ≤ ccpHarmonic n m r :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Canonical i.i.d. step-draw product measure on `ℕ → Fin (n + m)`. -/
def ccpDrawMeasure (n m : ℕ) : Measure (ℕ → Fin (n + m)) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin (n + m)))

/-- Unapplied defining equation for `ccpDrawMeasure`. -/
theorem ccpDrawMeasure_def : ccpDrawMeasure = fun n m : ℕ ↦
    Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin (n + m))) := by rfl

/-- `ccpDrawMeasure n m` is a probability measure whenever `n + m ≠ 0`. -/
theorem isProbabilityMeasure_ccpDrawMeasure {n m : ℕ} (hnm : n + m ≠ 0) :
    IsProbabilityMeasure (ccpDrawMeasure n m) := by
  have : Nonempty (Fin (n + m)) := ⟨⟨0, Nat.pos_of_ne_zero hnm⟩⟩
  rw [ccpDrawMeasure_def]; infer_instance

/-- Step-by-step uniform draws on `Fin (n + m)`: draws are mutually independent, each draw hits a
reset coupon `{n, ..., n+m-1}` with probability `ccpResetRate n m`, and conditioned on a non-reset
draw the drawn coupon is uniform on `Fin n`. -/
theorem ccpDraw_step_reset_and_cond_standard {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let P := ccpDrawMeasure n m
    iIndepFun (fun t (ω : ℕ → Fin (n + m)) ↦ ω t) P ∧
      (∀ t : ℕ, P.real {ω : ℕ → Fin (n + m) | n ≤ (ω t).1} = ccpResetRate n m) ∧
      (∀ t : ℕ, (ProbabilityTheory.cond P {ω : ℕ → Fin (n + m) | (ω t).1 < n}).map
          (fun ω : ℕ → Fin (n + m) ↦ (ω t).1) =
        (uniformOn (Set.univ : Set (Fin n))).map (fun y : Fin n ↦ y.1)) := by
  have hnm : n + m ≠ 0 := by omega
  have : Nonempty (Fin (n + m)) := ⟨⟨0, Nat.pos_of_ne_zero hnm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := isProbabilityMeasure_ccpDrawMeasure hnm
  let μu : Measure (Fin (n + m)) := uniformOn (Set.univ : Set (Fin (n + m)))
  have heval_all : ∀ t : ℕ, (ccpDrawMeasure n m).map (fun ω : ℕ → Fin (n + m) ↦ ω t) = μu :=
    fun t ↦ by rw [ccpDrawMeasure_def]; exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μu) t
  refine ⟨by rw [ccpDrawMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · have heval := heval_all t
    change (ccpDrawMeasure n m).real
      ((fun ω : ℕ → Fin (n + m) ↦ ω t) ⁻¹' {x : Fin (n + m) | n ≤ x.1}) = _
    rw [← map_measureReal_apply (measurable_pi_apply t) .of_discrete, heval]
    let S : Finset (Fin (n + m)) := Finset.univ.filter fun x ↦ n ≤ x.1
    have hS_eq : S = (Finset.univ : Finset (Fin m)).image fun j ↦ ⟨n + j.1, by omega⟩ := by
      ext x; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff]; exact ⟨fun hx ↦ ⟨⟨x.1 - n, by have := x.2; omega⟩, by simp; omega⟩,
        fun ⟨j, hj⟩ ↦ by rw [← hj]; simp⟩
    rw [show {x : Fin (n + m) | n ≤ x.1} = (S : Set (Fin (n + m))) by ext x; simp [S],
      Finset.uniformOn_univ_real_finset, hS_eq, Finset.card_image_of_injective _
        (fun a b h ↦ by ext; simpa using congrArg Fin.val h), Finset.card_fin, Fintype.card_fin,
      ccpResetRate_apply]; push_cast; rfl
  · have heval := heval_all t
    have hm_t : Measurable fun ω : ℕ → Fin (n + m) ↦ ω t := measurable_pi_apply t
    have hm_val : Measurable fun ω : ℕ → Fin (n + m) ↦ (ω t).1 :=
      (measurable_of_countable _).comp hm_t
    have hS_pre : {ω : ℕ → Fin (n + m) | (ω t).1 < n} =
        (fun ω : ℕ → Fin (n + m) ↦ ω t) ⁻¹' {x : Fin (n + m) | x.1 < n} := rfl
    have hcond_eq : (ProbabilityTheory.cond (ccpDrawMeasure n m)
          {ω : ℕ → Fin (n + m) | (ω t).1 < n}).map (fun ω : ℕ → Fin (n + m) ↦ (ω t).1) =
        (ProbabilityTheory.cond μu {x : Fin (n + m) | x.1 < n}).map
          (fun x : Fin (n + m) ↦ x.1) := by
      refine Measure.ext_of_singleton fun k ↦ ?_
      rw [Measure.map_apply hm_val (measurableSet_singleton k),
        Measure.map_apply .of_discrete (measurableSet_singleton k), hS_pre,
        ProbabilityTheory.cond_apply (hm_t .of_discrete),
        ProbabilityTheory.cond_apply .of_discrete,
        show ((fun ω : ℕ → Fin (n + m) ↦ ω t) ⁻¹' {x : Fin (n + m) | x.1 < n} ∩
            (fun ω : ℕ → Fin (n + m) ↦ (ω t).1) ⁻¹' {k}) =
          (fun ω : ℕ → Fin (n + m) ↦ ω t) ⁻¹'
            ({x : Fin (n + m) | x.1 < n} ∩ (fun x : Fin (n + m) ↦ x.1) ⁻¹' {k}) by rfl,
        ← Measure.map_apply hm_t .of_discrete, ← Measure.map_apply hm_t .of_discrete, heval]
    rw [hcond_eq]
    let A : Finset (Fin (n + m)) := Finset.univ.filter fun x ↦ x.1 < n
    have hA_eq : A = (Finset.univ : Finset (Fin n)).image (Fin.castAdd m) := by
      ext x; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, Fin.val_castAdd]; exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩,
        fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2⟩
    have hμA : μu {x : Fin (n + m) | x.1 < n} =
        ENNReal.ofReal ((n : ℝ) / ((n : ℝ) + (m : ℝ))) := by
      have hreal : μu.real {x : Fin (n + m) | x.1 < n} = (n : ℝ) / ((n : ℝ) + (m : ℝ)) := by
        rw [show {x : Fin (n + m) | x.1 < n} = (A : Set (Fin (n + m))) by ext x; simp [A],
          Finset.uniformOn_univ_real_finset, hA_eq,
          Finset.card_image_of_injective _ (Fin.castAdd_injective n m), Finset.card_fin,
          Fintype.card_fin]; push_cast; rfl
      rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hnm_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply .of_discrete (measurableSet_singleton k),
      Measure.map_apply .of_discrete (measurableSet_singleton k),
      ProbabilityTheory.cond_apply .of_discrete, hμA]
    by_cases hkn : k < n
    · have hpre_nm : ({x : Fin (n + m) | x.1 < n} ∩ (fun x : Fin (n + m) ↦ x.1) ⁻¹' {k}) =
          {⟨k, by omega⟩} := by ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
            Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]; exact ⟨(·.2), (⟨by omega, ·⟩)⟩
      dsimp only [μu]
      rw [hpre_nm, show ((fun y : Fin n ↦ y.1) ⁻¹' {k}) = {⟨k, hkn⟩} by ext y; simp [Fin.ext_iff],
        ← Finset.coe_univ (α := Fin (n + m)), ← Finset.coe_univ (α := Fin n),
        Finset.uniformOn_coe_finset_apply_singleton, Finset.uniformOn_coe_finset_apply_singleton]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_natCast (n + m), show ((n + m : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) by
        push_cast; rfl, ← ENNReal.ofReal_inv_of_pos hnm_pos, ← ENNReal.ofReal_natCast n,
        ← ENNReal.ofReal_inv_of_pos hn_pos, ← ENNReal.ofReal_inv_of_pos (div_pos hn_pos hnm_pos),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    · rw [show ({x : Fin (n + m) | x.1 < n} ∩ (fun x : Fin (n + m) ↦ x.1) ⁻¹' {k}) = ∅ by
          ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]; omega,
        show ((fun y : Fin n ↦ y.1) ⁻¹' {k}) = ∅ by ext y; simp; have := y.2; omega,
        measure_empty, measure_empty, mul_zero]

/-! ### §6.2 Classical CCP Base Law, Closed-Form PGF, and Harmonic Logarithmic Derivatives -/

/-- Partial convolution of `k ↦ geom1Law (((n - k : ℕ) : ℝ) / n)` over `k < i`. -/
def ccpBaseLawAux (n : ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 0
  | i + 1 => ccpBaseLawAux n i ∗ geom1Law (((n - i : ℕ) : ℝ) / (n : ℝ))

/-- Base step `ccpBaseLawAux n 0 = Measure.dirac 0`. -/
@[simp] theorem ccpBaseLawAux_zero (n : ℕ) : ccpBaseLawAux n 0 = Measure.dirac 0 := by rfl

/-- Recursive convolution step for `ccpBaseLawAux`. -/
theorem ccpBaseLawAux_succ (n i : ℕ) :
    ccpBaseLawAux n (i + 1) = ccpBaseLawAux n i ∗ geom1Law (((n - i : ℕ) : ℝ) / (n : ℝ)) := by
  rfl

/-- Classical `n`-type coupon collector base completion time law `T₀ = X_1 + ⋯ + X_n`, defined
as the convolution of `geom1Law (((n - k : ℕ) : ℝ) / n)` for `k ∈ Finset.range n`. -/
def ccpBaseLaw (n : ℕ) : Measure ℕ := ccpBaseLawAux n n

/-- Unapplied defining equation for `ccpBaseLaw`. -/
theorem ccpBaseLaw_def : ccpBaseLaw = fun n : ℕ ↦ ccpBaseLawAux n n := by rfl

/-- Reset coupon collector completion-time law `memorylessCompletionLaw (ccpBaseLaw n)
(ccpResetRate n m)`. -/
def ccpCompletionLaw (n m : ℕ) : Measure ℕ :=
  memorylessCompletionLaw (ccpBaseLaw n) (ccpResetRate n m)

/-- Unapplied defining equation for `ccpCompletionLaw`. -/
theorem ccpCompletionLaw_def : ccpCompletionLaw =
    fun n m : ℕ ↦ memorylessCompletionLaw (ccpBaseLaw n) (ccpResetRate n m) := by rfl

/-- Evaluation equation for `ccpCompletionLaw`. -/
@[simp] theorem ccpCompletionLaw_apply (n m : ℕ) :
    ccpCompletionLaw n m = memorylessCompletionLaw (ccpBaseLaw n) (ccpResetRate n m) := by rfl

/-- Probability measure instance for `ccpBaseLawAux n i`. -/
theorem isProbabilityMeasure_ccpBaseLawAux (n i : ℕ) :
    IsProbabilityMeasure (ccpBaseLawAux n i) := by
  induction i with
  | zero => rw [ccpBaseLawAux]; infer_instance
  | succ i ih =>
    let _ := ih; let _ := isProbabilityMeasure_geom1Law (((n - i : ℕ) : ℝ) / (n : ℝ))
    rw [ccpBaseLawAux, Measure.conv]
    exact (Measure.isProbabilityMeasure_map_iff
      (.of_discrete : Measurable fun p : ℕ × ℕ ↦ p.1 + p.2).aemeasurable).mpr inferInstance

/-- `ccpBaseLaw n` is a probability measure for every `n`. -/
theorem isProbabilityMeasure_ccpBaseLaw (n : ℕ) :
    IsProbabilityMeasure (ccpBaseLaw n) := isProbabilityMeasure_ccpBaseLawAux n n

/-- `ccpBaseLawAux n i` is supported on `[i, ∞)` (`ccpBaseLawAux n i (Set.Iio i) = 0`). -/
theorem ccpBaseLawAux_Iio (n i : ℕ) : ccpBaseLawAux n i (Set.Iio i) = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    let _ := isProbabilityMeasure_ccpBaseLawAux n i
    let _ := isProbabilityMeasure_geom1Law (((n - i : ℕ) : ℝ) / (n : ℝ))
    rw [ccpBaseLawAux, Measure.conv, Measure.map_apply .of_discrete measurableSet_Iio]
    refine measure_mono_null (t := (Set.Iio i ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set ℕ)))
      (fun ⟨a, b⟩ hab ↦ by
        simp only [Set.mem_preimage, Set.mem_Iio] at hab
        rcases Nat.lt_or_ge a i with ha | ha
        · exact Or.inl ⟨ha, trivial⟩
        · exact Or.inr ⟨trivial, by simp only [Set.mem_singleton_iff]; omega⟩)
      (measure_union_null (by rw [Measure.prod_prod, ih, zero_mul])
        (by rw [Measure.prod_prod, geom1Law_singleton_zero, mul_zero]))

/-- Classical coupon collector base time satisfies `T₀ ≥ n` almost surely
(`ccpBaseLaw n (Set.Iio n) = 0`). -/
theorem ccpBaseLaw_Iio_self (n : ℕ) : ccpBaseLaw n (Set.Iio n) = 0 := ccpBaseLawAux_Iio n n

/-- For `n ≥ 1`, `ccpBaseLaw n {0} = 0` (`T₀ ≥ 1` almost surely). -/
@[simp] theorem ccpBaseLaw_singleton_zero {n : ℕ} (hn : 1 ≤ n) : ccpBaseLaw n {0} = 0 :=
  measure_mono_null (fun k hk ↦ by simp only [Set.mem_singleton_iff] at hk; subst hk; exact hn)
    (ccpBaseLaw_Iio_self n)

private lemma integrable_and_pgf_geom1Law_ccp {n k : ℕ} (hk : k < n) {z : ℝ}
    (hz : |(k : ℝ) * z / (n : ℝ)| < 1) :
    Integrable (fun t : ℕ ↦ z ^ t) (geom1Law (((n - k : ℕ) : ℝ) / (n : ℝ))) ∧
      pgf id (geom1Law (((n - k : ℕ) : ℝ) / (n : ℝ))) z =
        (((n - k : ℕ) : ℝ) * z / (n : ℝ)) / (1 - (k : ℝ) * z / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let q := ((n - k : ℕ) : ℝ) / (n : ℝ)
  let p_ui : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one q
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)) hn_pos
  have hp_coe : (p_ui : ℝ) = q := by
    dsimp [p_ui]; rw [Set.coe_projIcc, min_eq_right ((div_le_one hn_pos).mpr
      (by exact_mod_cast Nat.sub_le n k)), max_eq_right hq_pos.le]
  have hp_ne : p_ui ≠ 0 := fun h0 ↦ hq_pos.ne' (by rw [← hp_coe, h0]; rfl)
  have hadd : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hk.le
  have h1q : 1 - (p_ui : ℝ) = (k : ℝ) / (n : ℝ) := by rw [hp_coe]; dsimp [q]; field_simp; linarith
  have hz' : |(1 - (p_ui : ℝ)) * z| < 1 := by
    rw [h1q]; simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hz
  refine ⟨?_, ?_⟩
  · rw [geom1Law_apply_eq, integrable_map_measure .of_discrete .of_discrete]
    exact (((integrable_pow_geometricMeasure_iff hp_ne z).mpr hz').const_mul z).congr
      (Filter.Eventually.of_forall fun m ↦ by dsimp; rw [pow_succ'])
  · rw [geom1Law_apply_eq, pgf_def, integral_map .of_discrete .of_discrete,
      show (fun a : ℕ ↦ z ^ id (a + 1)) = fun a : ℕ ↦ z ^ id a * z from
        funext fun a ↦ by simp [pow_succ],
      integral_mul_const, ← pgf_def, pgf_geometricMeasure hp_ne hz', h1q, hp_coe]
    dsimp [q]; ring

private lemma integrable_pow_ccpBaseLawAux {n i : ℕ} (hi : i ≤ n) {z : ℝ}
    (hz : ∀ k < i, |(k : ℝ) * z / (n : ℝ)| < 1) :
    Integrable (fun t : ℕ ↦ z ^ t) (ccpBaseLawAux n i) := by
  induction i with
  | zero => rw [ccpBaseLawAux]; exact integrable_dirac (by simp)
  | succ i ih =>
    let _ := isProbabilityMeasure_ccpBaseLawAux n i
    let _ := isProbabilityMeasure_geom1Law (((n - i : ℕ) : ℝ) / (n : ℝ))
    rw [ccpBaseLawAux, Measure.conv, integrable_map_measure .of_discrete .of_discrete]
    exact ((ih (Nat.le_of_succ_le hi) fun k hk ↦ hz k (Nat.lt_succ_of_lt hk)).mul_prod
      (integrable_and_pgf_geom1Law_ccp (n := n) (k := i) (by omega)
        (hz i (Nat.lt_succ_self i))).1).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [pow_add])

/-- Integrability of `t ↦ z ^ t` under `ccpBaseLaw n` when `∀ k < n, |k * z / n| < 1`. -/
theorem integrable_pow_ccpBaseLaw {n : ℕ} {z : ℝ}
    (hz : ∀ k ∈ Finset.range n, |(k : ℝ) * z / (n : ℝ)| < 1) :
    Integrable (fun t : ℕ ↦ z ^ t) (ccpBaseLaw n) :=
  integrable_pow_ccpBaseLawAux le_rfl fun k hk ↦ hz k (Finset.mem_range.mpr hk)

/-- Closed-form PGF of `ccpBaseLaw n`: for any `z` with
`∀ k < n, |(k : ℝ) * z / n| < 1`, `pgf id (ccpBaseLaw n) z = ∏ k ∈ Finset.range n,
(((n - k : ℕ) : ℝ) * z / n) / (1 - (k : ℝ) * z / n)`. -/
theorem pgf_ccpBaseLaw {n : ℕ} {z : ℝ}
    (hz : ∀ k ∈ Finset.range n, |(k : ℝ) * z / (n : ℝ)| < 1) :
    pgf id (ccpBaseLaw n) z =
      ∏ k ∈ Finset.range n, (((n - k : ℕ) : ℝ) * z / (n : ℝ)) /
        (1 - (k : ℝ) * z / (n : ℝ)) := by
  have haux : ∀ i ≤ n, pgf id (ccpBaseLawAux n i) z =
      ∏ k ∈ Finset.range i, (((n - k : ℕ) : ℝ) * z / (n : ℝ)) /
        (1 - (k : ℝ) * z / (n : ℝ)) := fun i hi ↦ by
    induction i with
    | zero => rw [ccpBaseLawAux, Finset.range_zero, Finset.prod_empty, pgf_def]; simp
    | succ i ih =>
      have hi_le : i ≤ n := Nat.le_of_succ_le hi
      have hfac := integrable_and_pgf_geom1Law_ccp (by omega : i < n)
        (hz i (Finset.mem_range.mpr (by omega)))
      have hint_l := integrable_pow_ccpBaseLawAux hi_le
        fun k hk ↦ hz k (Finset.mem_range.mpr (by omega))
      rw [ccpBaseLawAux, Measure.pgf_conv _ _ z hint_l hfac.1, ih hi_le,
        Finset.prod_range_succ, hfac.2]
  exact haux n le_rfl

/-- Specialization of `pgf_ccpBaseLaw` to `|z| ≤ 1`. -/
theorem pgf_ccpBaseLaw_of_abs_le_one {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (ccpBaseLaw n) z =
      ∏ k ∈ Finset.range n, (((n - k : ℕ) : ℝ) * z / (n : ℝ)) /
        (1 - (k : ℝ) * z / (n : ℝ)) := by
  refine pgf_ccpBaseLaw fun k hk ↦ ?_
  have hk_lt : (k : ℝ) < (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hn_pos]
  calc (k : ℝ) * |z| / (n : ℝ) ≤ (k : ℝ) * 1 / (n : ℝ) := by gcongr
    _ < (n : ℝ) * 1 / (n : ℝ) := by gcongr
    _ = 1 := by rw [mul_one, div_self hn_pos.ne']

/-- **Lemma 6.1**: for `1 ≤ n` and `1 ≤ m`,
`memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) = 1 / ccpBinom n m`. -/
theorem memSuccessProb_ccpBaseLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) = 1 / (ccpBinom n m : ℝ) := by
  have hs := ccpSurvivalProb_mem_Ioo hn hm
  rw [memSuccessProb_apply, one_sub_ccpResetRate (by omega),
    pgf_ccpBaseLaw_of_abs_le_one hn (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnm_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
  have hfac : ∀ k ∈ Finset.range n,
      (((n - k : ℕ) : ℝ) * ccpSurvivalProb n m / (n : ℝ)) /
        (1 - (k : ℝ) * ccpSurvivalProb n m / (n : ℝ)) =
      ((n - k : ℕ) : ℝ) / ((n + m - k : ℕ) : ℝ) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hden_pos : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hadd : (k : ℝ) + ((n + m - k : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n + m)
    rw [ccpSurvivalProb_apply, show 1 - (k : ℝ) * ((n : ℝ) / ((n : ℝ) + (m : ℝ))) / (n : ℝ) =
      ((n + m - k : ℕ) : ℝ) / ((n : ℝ) + (m : ℝ)) by field_simp [hn_pos.ne']; linarith]
    field_simp
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib,
    show (∏ k ∈ Finset.range n, ((n - k : ℕ) : ℝ)) = (n.factorial : ℝ) by
      norm_cast; rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self],
    show (∏ k ∈ Finset.range n, ((n + m - k : ℕ) : ℝ)) =
      ((Nat.descFactorial (n + m) n : ℕ) : ℝ) by
      norm_cast; exact (Nat.descFactorial_eq_prod_range (n + m) n).symm,
    Nat.descFactorial_eq_factorial_mul_choose (n + m) n, ccpBinom_apply]; push_cast
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch_ne : ((Nat.choose (n + m) n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right n m)).ne'
  field_simp

private lemma log_pgf_ccpBaseLaw_eventuallyEq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (fun z : ℝ ↦ Real.log (pgf id (ccpBaseLaw n) z)) =ᶠ[𝓝 (ccpSurvivalProb n m)]
      fun z : ℝ ↦ ∑ k ∈ Finset.range n,
        (Real.log (((n - k : ℕ) : ℝ) / (n : ℝ)) + Real.log z -
          Real.log (1 - (k : ℝ) * z / (n : ℝ))) := by
  have hs := ccpSurvivalProb_mem_Ioo hn hm; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let U : Set ℝ := {z : ℝ | 0 < z} ∩ ⋂ k ∈ Finset.range n, {z : ℝ | |(k : ℝ) * z / (n : ℝ)| < 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_id).inter (isOpen_biInter_finset
    fun k _ ↦ isOpen_lt (((continuous_const.mul continuous_id).div_const _).abs) continuous_const)
  have hs_mem : ccpSurvivalProb n m ∈ U := by
    refine ⟨hs.1, Set.mem_iInter₂.mpr fun k hk ↦ ?_⟩
    have hk_lt : (k : ℝ) < (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    rw [Set.mem_ofPred_eq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_pos hs.1, abs_of_pos hn_pos]
    calc (k : ℝ) * ccpSurvivalProb n m / (n : ℝ) ≤ (k : ℝ) * 1 / (n : ℝ) := by gcongr; exact hs.2.le
      _ < (n : ℝ) * 1 / (n : ℝ) := by gcongr
      _ = 1 := by rw [mul_one, div_self hn_pos.ne']
  filter_upwards [hU_open.mem_nhds hs_mem] with z ⟨hz_pos, hz_mem⟩
  have hz_bnd : ∀ k ∈ Finset.range n, |(k : ℝ) * z / (n : ℝ)| < 1 :=
    fun k hk ↦ Set.mem_iInter₂.mp hz_mem k hk
  rw [pgf_ccpBaseLaw hz_bnd, Real.log_prod fun k hk ↦ (div_pos (div_pos (mul_pos
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))) hz_pos) hn_pos)
    (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (hz_bnd k hk)))).ne']
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))
  have hden_pos : 0 < 1 - (k : ℝ) * z / (n : ℝ) :=
    sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (hz_bnd k hk))
  rw [show (((n - k : ℕ) : ℝ) * z / (n : ℝ)) = (((n - k : ℕ) : ℝ) / (n : ℝ)) * z by ring,
    Real.log_div (mul_pos (div_pos hnk_pos hn_pos) hz_pos).ne' hden_pos.ne',
    Real.log_mul (div_pos hnk_pos hn_pos).ne' hz_pos.ne']

private lemma iteratedDeriv_log_at :
    ∀ r : ℕ, 1 ≤ r → ∀ z : ℝ, z ≠ 0 →
      iteratedDeriv r Real.log z = (-1 : ℝ) ^ (r - 1) * (r - 1).factorial / z ^ r := fun r hr ↦ by
  induction r with
  | zero => omega
  | succ r ih =>
    intro z hz; rcases eq_or_ne r 0 with rfl | hr0
    · simp [iteratedDeriv_one, Real.deriv_log z]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hev : iteratedDeriv (m + 1) Real.log =ᶠ[𝓝 z]
          fun u : ℝ ↦ (-1 : ℝ) ^ m * m.factorial / u ^ (m + 1) := by
        filter_upwards [isOpen_ne.mem_nhds hz] with u hu; simpa using ih (Nat.succ_pos m) u hu
      have hd_inv : HasDerivAt (fun u : ℝ ↦ (u ^ (m + 1))⁻¹)
          (-(((m + 1 : ℕ) : ℝ) * z ^ m) / (z ^ (m + 1)) ^ 2) z := by
        convert (hasDerivAt_pow (m + 1) z).inv (pow_ne_zero (m + 1) hz) using 1; simp
      have hd : HasDerivAt (fun u : ℝ ↦ (-1 : ℝ) ^ m * m.factorial / u ^ (m + 1))
          ((-1 : ℝ) ^ m * m.factorial * (-(((m + 1 : ℕ) : ℝ) * z ^ m) / (z ^ (m + 1)) ^ 2)) z := by
        simpa only [div_eq_mul_inv] using hd_inv.const_mul ((-1 : ℝ) ^ m * m.factorial)
      rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]
      have hfac : ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) = ((m + 1).factorial : ℝ) := by norm_cast
      simp only [Nat.add_sub_cancel, pow_succ (-1 : ℝ) m, Nat.succ_eq_add_one]
      field_simp [hz]; rw [← hfac]; ring

private lemma iteratedDeriv_neg_log_one_sub_at (a : ℝ) {r : ℕ} (hr : 1 ≤ r) {z : ℝ}
    (hz : 1 - a * z ≠ 0) :
    iteratedDeriv r (fun u : ℝ ↦ -Real.log (1 - a * u)) z =
      (r - 1).factorial * a ^ r / (1 - a * z) ^ r := by
  have hfun : (fun u : ℝ ↦ -Real.log (1 - a * u)) =
      -fun u : ℝ ↦ Real.log (1 + (-a) * (u - 0)) := by ext u; simp [sub_eq_add_neg]
  rw [hfun, iteratedDeriv_neg, iteratedDeriv_comp_affineLinearShift Real.log 1 (-a) 0 r z,
    sub_zero, show 1 + -a * z = 1 - a * z by ring, iteratedDeriv_log_at r hr (1 - a * z) hz,
    show (-a) ^ r = (-1 : ℝ) ^ r * a ^ r by rw [neg_eq_neg_one_mul, mul_pow]]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul]; norm_num
  simp only [Nat.add_sub_cancel]
  calc -((-1 : ℝ) ^ (m + 1) * a ^ (m + 1) *
        ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (1 - a * z) ^ (m + 1)))
      = -(((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) *
          ((m.factorial : ℝ) * a ^ (m + 1) / (1 - a * z) ^ (m + 1))) := by ring
    _ = (m.factorial : ℝ) * a ^ (m + 1) / (1 - a * z) ^ (m + 1) := by rw [hsign]; ring

/-- Exact `r`-th logarithmic derivative of `pgf id (ccpBaseLaw n)` at `ccpSurvivalProb n m`
for `1 ≤ n`, `1 ≤ m`, and `1 ≤ r`. -/
theorem iteratedDeriv_log_pgf_ccpBaseLaw {n m r : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    iteratedDeriv r (fun z ↦ Real.log (pgf id (ccpBaseLaw n) z)) (ccpSurvivalProb n m) =
      ((r - 1).factorial : ℝ) * (((n + m : ℝ) / (n : ℝ)) ^ r *
        ((-1 : ℝ) ^ (r - 1) * (n : ℝ) +
          ∑ j ∈ Finset.Icc (m + 1) (n + m), (((n + m : ℝ) - (j : ℝ)) / (j : ℝ)) ^ r)) := by
  have hs := ccpSurvivalProb_mem_Ioo hn hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnm_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
  rw [(log_pgf_ccpBaseLaw_eventuallyEq hn hm).iteratedDeriv_eq]
  have hden_ne : ∀ k ∈ Finset.range n, 1 - ((k : ℝ) / (n : ℝ)) * ccpSurvivalProb n m ≠ 0 :=
    fun k hk ↦ by
      have hkn : (k : ℝ) / (n : ℝ) < 1 :=
        (div_lt_one hn_pos).mpr (by exact_mod_cast Finset.mem_range.mp hk)
      nlinarith [hs.1, hs.2]
  have hterm_cd : ∀ k ∈ Finset.range n,
      ContDiffAt ℝ r (fun z ↦ Real.log (((n - k : ℕ) : ℝ) / (n : ℝ)) + Real.log z -
        Real.log (1 - (k : ℝ) * z / (n : ℝ))) (ccpSurvivalProb n m) := fun k hk ↦ by
    have hden' : 1 - (k : ℝ) * ccpSurvivalProb n m / (n : ℝ) ≠ 0 := by
      rw [show (k : ℝ) * ccpSurvivalProb n m / (n : ℝ) = ((k : ℝ) / (n : ℝ)) * ccpSurvivalProb n m
        by ring]; exact hden_ne k hk
    exact (contDiffAt_const.add (Real.contDiffAt_log.mpr hs.1.ne')).sub
      ((contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).div_const _)).log hden')
  rw [iteratedDeriv_fun_sum hterm_cd]
  have hterm_val : ∀ k ∈ Finset.range n,
      iteratedDeriv r (fun z ↦ Real.log (((n - k : ℕ) : ℝ) / (n : ℝ)) + Real.log z -
        Real.log (1 - (k : ℝ) * z / (n : ℝ))) (ccpSurvivalProb n m) =
      ((r - 1).factorial : ℝ) * (((n + m : ℝ) / (n : ℝ)) ^ r * ((-1 : ℝ) ^ (r - 1) +
        (((n + m : ℝ) - ((n + m - k : ℕ) : ℝ)) / ((n + m - k : ℕ) : ℝ)) ^ r)) := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hcd1 : ContDiffAt ℝ r (fun _ : ℝ ↦ Real.log (((n - k : ℕ) : ℝ) / (n : ℝ)))
        (ccpSurvivalProb n m) := contDiffAt_const
    have hcd2 : ContDiffAt ℝ r Real.log (ccpSurvivalProb n m) := Real.contDiffAt_log.mpr hs.1.ne'
    have hcd3 : ContDiffAt ℝ r (fun z : ℝ ↦ -Real.log (1 - ((k : ℝ) / (n : ℝ)) * z))
        (ccpSurvivalProb n m) :=
      ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).log (hden_ne k hk)).neg
    rw [show (fun z : ℝ ↦ Real.log (((n - k : ℕ) : ℝ) / (n : ℝ)) + Real.log z -
        Real.log (1 - (k : ℝ) * z / (n : ℝ))) = fun z : ℝ ↦ (Real.log (((n - k : ℕ) : ℝ) /
          (n : ℝ)) + Real.log z) + (-Real.log (1 - ((k : ℝ) / (n : ℝ)) * z)) by ext z; ring,
      iteratedDeriv_fun_add (hcd1.add hcd2) hcd3, iteratedDeriv_fun_add hcd1 hcd2,
      iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_add,
      iteratedDeriv_log_at r hr (ccpSurvivalProb n m) hs.1.ne',
      iteratedDeriv_neg_log_one_sub_at ((k : ℝ) / (n : ℝ)) hr (hden_ne k hk)]
    have hratio : ((k : ℝ) / (n : ℝ)) / (1 - ((k : ℝ) / (n : ℝ)) * ccpSurvivalProb n m) =
        (((n : ℝ) + (m : ℝ)) / (n : ℝ)) *
          (((n + m : ℝ) - ((n + m - k : ℕ) : ℝ)) / ((n + m - k : ℕ) : ℝ)) := by
      have hden_pos' : (0 : ℝ) < ((n + m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hadd : (k : ℝ) + ((n + m - k : ℕ) : ℝ) = (n : ℝ) + (m : ℝ) := by
        exact_mod_cast Nat.add_sub_of_le (by omega : k ≤ n + m)
      rw [ccpSurvivalProb_apply]; field_simp [hn_pos.ne', hnm_pos.ne', hden_pos'.ne']
      rw [show (n : ℝ) + (m : ℝ) - ((n + m - k : ℕ) : ℝ) = (k : ℝ) by linarith,
        show (n : ℝ) + (m : ℝ) - (k : ℝ) = ((n + m - k : ℕ) : ℝ) by linarith]
      field_simp [hden_pos'.ne']
    rw [div_eq_mul_inv, ← inv_pow, show (ccpSurvivalProb n m)⁻¹ = ((n : ℝ) + (m : ℝ)) / (n : ℝ) by
      rw [ccpSurvivalProb_apply]; field_simp, mul_div_assoc,
      show ((k : ℝ) / (n : ℝ)) ^ r / (1 - ((k : ℝ) / (n : ℝ)) * ccpSurvivalProb n m) ^ r =
        (((n : ℝ) + (m : ℝ)) / (n : ℝ)) ^ r *
          (((n + m : ℝ) - ((n + m - k : ℕ) : ℝ)) / ((n + m - k : ℕ) : ℝ)) ^ r by
        rw [← div_pow, hratio, mul_pow]]; ring
  rw [Finset.sum_congr rfl hterm_val, ← Finset.mul_sum, ← Finset.mul_sum]; congr 2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (n : ℝ)]
  congr 1
  exact Finset.sum_bij (fun k _ ↦ n + m - k)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
    (fun k₁ hk₁ k₂ hk₂ _ ↦ by
      have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
    (fun j hj ↦ by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; exact ⟨n + m - j,
      Finset.mem_range.mpr (by omega), by omega⟩) (fun _ _ ↦ rfl)

/-- Explicit rational linear-combination representation (`Lemma 6.2`) of
the `r`-th logarithmic derivative of `pgf id (ccpBaseLaw n)` at `ccpSurvivalProb n m` in terms of
`ccpHarmonic n m 1, ..., ccpHarmonic n m r` with nonzero leading coefficient. -/
theorem exists_poly_iteratedDeriv_log_pgf_ccpBaseLaw {n m r : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ c : ℕ → ℚ,
      c r = ((r - 1).factorial : ℚ) * (((n + m : ℚ) ^ 2 / (n : ℚ)) ^ r) ∧
        iteratedDeriv r (fun z ↦ Real.log (pgf id (ccpBaseLaw n) z)) (ccpSurvivalProb n m) =
          ∑ i ∈ Finset.Icc 1 r, (c i : ℝ) * ccpHarmonic n m i := by
  let s_q : ℚ := ((r - 1).factorial : ℚ) * (((n + m : ℚ) / (n : ℚ)) ^ r)
  have hexp : ∀ j ∈ Finset.Icc (m + 1) (n + m), (((n + m : ℝ) - (j : ℝ)) / (j : ℝ)) ^ r =
      (-1 : ℝ) ^ r + ∑ i ∈ Finset.Icc 1 r,
        ((r.choose i : ℝ) * ((n + m : ℝ) ^ i) * (-1 : ℝ) ^ (r - i)) * ((1 : ℝ) / (j : ℝ) ^ i) :=
    fun j hj ↦ by
      have hj_pos : (0 : ℝ) < (j : ℝ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [show (((n + m : ℝ) - (j : ℝ)) / (j : ℝ)) = (n + m : ℝ) * (j : ℝ)⁻¹ + (-1 : ℝ) by
        field_simp; ring, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rw [add_comm]; congr 1
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr
          (by have := Finset.mem_Icc.mp hi; omega), by have := Finset.mem_Icc.mp hi; omega⟩)
        fun k _ ↦ by rw [mul_pow, inv_pow, one_div]; ring
  have hsum_j : ∑ j ∈ Finset.Icc (m + 1) (n + m), (((n + m : ℝ) - (j : ℝ)) / (j : ℝ)) ^ r =
      (n : ℝ) * (-1 : ℝ) ^ r + ∑ i ∈ Finset.Icc 1 r,
        ((r.choose i : ℝ) * ((n + m : ℝ) ^ i) * (-1 : ℝ) ^ (r - i)) * ccpHarmonic n m i := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show n + m + 1 - (m + 1) = n by omega, nsmul_eq_mul, Finset.sum_comm]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, ccpHarmonic_apply]
  have hcancel : (-1 : ℝ) ^ (r - 1) * (n : ℝ) + (n : ℝ) * (-1 : ℝ) ^ r = 0 := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr; simp only [Nat.add_sub_cancel, pow_succ]; ring
  refine ⟨fun i ↦ s_q * ((r.choose i : ℚ) * ((n + m : ℚ) ^ i) * (-1 : ℚ) ^ (r - i)), ?_, ?_⟩
  · dsimp [s_q]; simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    rw [mul_assoc, ← mul_pow]; congr 2; ring
  · rw [iteratedDeriv_log_pgf_ccpBaseLaw hn hm hr, hsum_j, ← add_assoc, hcancel, zero_add,
      ← mul_assoc, show ((r - 1).factorial : ℝ) * ((n + m : ℝ) / (n : ℝ)) ^ r = (s_q : ℝ) by
        dsimp [s_q]; push_cast; rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

/-- Explicit formula for `memJet (ccpBaseLaw n) (ccpResetRate n m) 1` (`Lemma 6.2`). -/
theorem memJet_ccpBaseLaw_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    memJet (ccpBaseLaw n) (ccpResetRate n m) 1 =
      ((n + m : ℝ) ^ 2 * ccpHarmonic n m 1) / ((n : ℝ) * (ccpBinom n m : ℝ)) := by
  let _ := isProbabilityMeasure_ccpBaseLaw n
  have hnm : n + m ≠ 0 := by omega
  have hs := ccpSurvivalProb_mem_Ioo hn hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog1 := iteratedDeriv_log_pgf_ccpBaseLaw hn hm (r := 1) le_rfl
  rw [iteratedDeriv_one] at hlog1
  have hpgf_pos : 0 < pgf id (ccpBaseLaw n) (ccpSurvivalProb n m) := by
    rw [← one_sub_ccpResetRate hnm, ← memSuccessProb_apply]
    exact memSuccessProb_pos (ccpBaseLaw_singleton_zero hn) (ccpResetRate_mem_Ioo hn hm)
  have hpgf_diff : DifferentiableAt ℝ (pgf id (ccpBaseLaw n)) (ccpSurvivalProb n m) :=
    (analyticOnNhd_pgf (ccpBaseLaw n) _ ⟨by linarith [hs.1], hs.2⟩).differentiableAt
  have hlog_deriv : deriv (fun z ↦ Real.log (pgf id (ccpBaseLaw n) z)) (ccpSurvivalProb n m) =
      deriv (pgf id (ccpBaseLaw n)) (ccpSurvivalProb n m) /
        pgf id (ccpBaseLaw n) (ccpSurvivalProb n m) := by
    simpa [div_eq_mul_inv, mul_comm] using (hpgf_diff.hasDerivAt.log hpgf_pos.ne').deriv
  have hsum_simp : (-1 : ℝ) ^ (1 - 1) * (n : ℝ) +
      ∑ j ∈ Finset.Icc (m + 1) (n + m), (((n + m : ℝ) - (j : ℝ)) / (j : ℝ)) ^ 1 =
      (n + m : ℝ) * ccpHarmonic n m 1 := by
    have hfac_eq : ∀ j ∈ Finset.Icc (m + 1) (n + m), (((n + m : ℝ) - (j : ℝ)) / (j : ℝ)) ^ 1 =
        (n + m : ℝ) * (1 / (j : ℝ) ^ 1) - 1 := fun j hj ↦ by
      have hj_pos : (0 : ℝ) < (j : ℝ) :=
        Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      rw [pow_one, pow_one]; field_simp
    rw [Finset.sum_congr rfl hfac_eq, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show n + m + 1 - (m + 1) = n by omega, nsmul_eq_mul, ← Finset.mul_sum, ← ccpHarmonic_apply]
    norm_num
  rw [hlog_deriv, hsum_simp] at hlog1
  rw [memJet_apply, iteratedDeriv_one, one_sub_ccpResetRate hnm,
    (div_eq_iff hpgf_pos.ne').mp hlog1 |>.trans (mul_comm _ _), ← one_sub_ccpResetRate hnm,
    ← memSuccessProb_apply, memSuccessProb_ccpBaseLaw hn hm]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, pow_one]
  field_simp [hn_pos.ne']

/-- Explicit formula for `memJet (ccpBaseLaw n) (ccpResetRate n m) 2` (`Lemma 6.2`). -/
theorem memJet_ccpBaseLaw_two {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    memJet (ccpBaseLaw n) (ccpResetRate n m) 2 =
      ((n + m : ℝ) ^ 3 / ((n : ℝ) ^ 2 * (ccpBinom n m : ℝ))) *
        ((n + m : ℝ) * (ccpHarmonic n m 1 ^ 2 + ccpHarmonic n m 2) - 2 * ccpHarmonic n m 1) := by
  let _ := isProbabilityMeasure_ccpBaseLaw n
  have hnm : n + m ≠ 0 := by omega
  have hs := ccpSurvivalProb_mem_Ioo hn hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let s := ccpSurvivalProb n m; let g := pgf id (ccpBaseLaw n)
  have hg_an : AnalyticAt ℝ g s := analyticOnNhd_pgf (ccpBaseLaw n) s ⟨by linarith [hs.1], hs.2⟩
  have hg_s : g s = 1 / (ccpBinom n m : ℝ) := by
    rw [show g s = memSuccessProb (ccpBaseLaw n) (ccpResetRate n m) by
      rw [memSuccessProb_apply, one_sub_ccpResetRate hnm], memSuccessProb_ccpBaseLaw hn hm]
  have hc_ne : (ccpBinom n m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := one_le_ccpBinom n m; omega)
  have hg_pos : 0 < g s := by rw [hg_s]; positivity
  have hlog2 := iteratedDeriv_log_pgf_ccpBaseLaw hn hm (r := 2) (by norm_num)
  have hev_log_deriv : deriv (fun z ↦ Real.log (g z)) =ᶠ[𝓝 s] fun z ↦ deriv g z / g z := by
    filter_upwards [hg_an.continuousAt.eventually_ne hg_pos.ne',
      hg_an.eventually_analyticAt.mono fun _ hz ↦ hz.differentiableAt] with z hgz hgdiff
    simpa [div_eq_mul_inv, mul_comm] using (hgdiff.hasDerivAt.log hgz).deriv
  have hlog2_eq : iteratedDeriv 2 (fun z ↦ Real.log (g z)) s =
      (iteratedDeriv 2 g s * g s - (deriv g s) ^ 2) / (g s) ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_log_deriv.deriv_eq]
    have hdiv := (hg_an.deriv.differentiableAt.hasDerivAt.div
      hg_an.differentiableAt.hasDerivAt hg_pos.ne').deriv
    change deriv (fun z ↦ deriv g z / g z) s = (deriv (deriv g) s * g s - deriv g s * deriv g s) /
      g s ^ 2 at hdiv
    rw [hdiv, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hsum2 : (-1 : ℝ) ^ (2 - 1) * (n : ℝ) +
      ∑ j ∈ Finset.Icc (m + 1) (n + m), (((n + m : ℝ) - (j : ℝ)) / (j : ℝ)) ^ 2 =
      (n + m : ℝ) ^ 2 * ccpHarmonic n m 2 - 2 * (n + m : ℝ) * ccpHarmonic n m 1 := by
    have hfac_eq : ∀ j ∈ Finset.Icc (m + 1) (n + m), (((n + m : ℝ) - (j : ℝ)) / (j : ℝ)) ^ 2 =
        (n + m : ℝ) ^ 2 * (1 / (j : ℝ) ^ 2) - 2 * (n + m : ℝ) * (1 / (j : ℝ) ^ 1) + 1 :=
      fun j hj ↦ by
        have hj_pos : (0 : ℝ) < (j : ℝ) :=
          Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
        field_simp; ring
    rw [Finset.sum_congr rfl hfac_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Nat.card_Icc, show n + m + 1 - (m + 1) = n by omega, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← ccpHarmonic_apply, ← ccpHarmonic_apply]; norm_num
  rw [hlog2_eq, hsum2] at hlog2
  have hdg_s : deriv g s =
      ((n + m : ℝ) ^ 2 * ccpHarmonic n m 1) / ((n : ℝ) * (ccpBinom n m : ℝ)) := by
    rw [show deriv g s = memJet (ccpBaseLaw n) (ccpResetRate n m) 1 by
      rw [memJet_apply, iteratedDeriv_one, one_sub_ccpResetRate hnm], memJet_ccpBaseLaw_one hn hm]
  rw [memJet_apply, one_sub_ccpResetRate hnm,
    show iteratedDeriv 2 g s = g s * ((iteratedDeriv 2 g s * g s - (deriv g s) ^ 2) / (g s) ^ 2) +
      (deriv g s) ^ 2 / g s by field_simp [hg_pos.ne']; ring, hlog2, hg_s, hdg_s]
  simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul]
  field_simp [hn_pos.ne', hc_ne]; ring

/-! ### §6.3 Closed-Form Moments and Expected Completion-Time Asymptotics -/

/-- Closed-form expected completion time:
`E[T] = ((n + m) / m) * (ccpBinom n m - 1)`. -/
theorem integral_ccpCompletionLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∫ t : ℕ, (t : ℝ) ∂(ccpCompletionLaw n m) =
      ((n + m : ℝ) / (m : ℝ)) * ((ccpBinom n m : ℝ) - 1) := by
  let _ := isProbabilityMeasure_ccpBaseLaw n
  rw [ccpCompletionLaw_apply, integral_memorylessCompletionLaw_eq_memMean
      (ccpBaseLaw_singleton_zero hn) (ccpResetRate_mem_Ioo hn hm), memMean_apply,
    memSuccessProb_ccpBaseLaw hn hm, ccpResetRate_apply]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hc_ne : (ccpBinom n m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := one_le_ccpBinom n m; omega)
  field_simp

/-- `memMean` specialization for `ccpBaseLaw n` and `ccpResetRate n m`. -/
theorem memMean_ccpBaseLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    memMean (ccpBaseLaw n) (ccpResetRate n m) =
      ((n + m : ℝ) / (m : ℝ)) * ((ccpBinom n m : ℝ) - 1) := by
  let _ := isProbabilityMeasure_ccpBaseLaw n
  rw [← integral_memorylessCompletionLaw_eq_memMean (ccpBaseLaw_singleton_zero hn)
    (ccpResetRate_mem_Ioo hn hm), ← ccpCompletionLaw_apply, integral_ccpCompletionLaw hn hm]

/-- Exact `m = 1` specialization: `E[T] = n * (n + 1)`. -/
theorem integral_ccpCompletionLaw_one {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℕ, (t : ℝ) ∂(ccpCompletionLaw n 1) = (n : ℝ) * ((n : ℝ) + 1) := by
  rw [integral_ccpCompletionLaw hn le_rfl, ccpBinom_apply, Nat.choose_succ_self_right]
  push_cast; ring

/-- Asymptotic growth of binomial coefficient `ccpBinom n m / (n ^ m / m!) → 1` for fixed `m`. -/
theorem tendsto_ccpBinom_div (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (ccpBinom n m : ℝ) / ((n : ℝ) ^ m / (m.factorial : ℝ))) atTop (𝓝 1) := by
  have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hprod : ∀ r : ℕ, Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range r, ((1 : ℝ) + ((m - k : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    intro r; induction r with
    | zero => simp
    | succ r ihr =>
      simp_rw [Finset.prod_range_succ]
      simpa using ihr.mul (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
  refine (hprod m).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdesc_eq : (Nat.descFactorial (n + m) m : ℝ) =
      ∏ k ∈ Finset.range m, ((n : ℝ) + ((m - k : ℕ) : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range]; push_cast
    exact Finset.prod_congr rfl fun k hk ↦ by
      exact_mod_cast (by have := Finset.mem_range.mp hk; omega : n + m - k = n + (m - k))
  have hchoose_eq : ((Nat.choose (n + m) m : ℕ) : ℝ) =
      (∏ k ∈ Finset.range m, ((n : ℝ) + ((m - k : ℕ) : ℝ))) / (m.factorial : ℝ) := by
    have hmul : (m.factorial : ℝ) * (Nat.choose (n + m) m : ℝ) =
        (Nat.descFactorial (n + m) m : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n + m) m).symm
    rw [← hdesc_eq, ← hmul]; field_simp
  have hprod_div : (∏ k ∈ Finset.range m, ((n : ℝ) + ((m - k : ℕ) : ℝ))) / (n : ℝ) ^ m =
      ∏ k ∈ Finset.range m, ((1 : ℝ) + ((m - k : ℕ) : ℝ) / (n : ℝ)) := by
    rw [show (n : ℝ) ^ m = ∏ _k ∈ Finset.range m, (n : ℝ) by simp, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by field_simp [hn_pos.ne']
  rw [ccpBinom_apply, Nat.choose_symm_add, hchoose_eq, ← hprod_div]; field_simp [hm_fac, hn_pos.ne']

/-- Asymptotic equivalence `E[T] ~ n ^ (m + 1) / (m * m!)` for fixed `m ≥ 1` as `n → ∞`. -/
theorem tendsto_integral_ccpCompletionLaw_div {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (∫ t : ℕ, (t : ℝ) ∂(ccpCompletionLaw n m)) /
        ((n : ℝ) ^ (m + 1) / ((m : ℝ) * (m.factorial : ℝ)))) atTop (𝓝 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (m : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop))
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ m / (m.factorial : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (((tendsto_pow_atTop (by omega : m ≠ 0)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)).atTop_div_const
      hfac_pos)
  refine ((by simpa using h1.mul (by simpa using (tendsto_ccpBinom_div m).sub hinv) :
      Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (m : ℝ) / (n : ℝ)) *
        ((ccpBinom n m : ℝ) / ((n : ℝ) ^ m / (m.factorial : ℝ)) -
          ((n : ℝ) ^ m / (m.factorial : ℝ))⁻¹)) atTop (𝓝 1))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [integral_ccpCompletionLaw hn hm, pow_succ]
  field_simp [hn_pos.ne', hm_pos.ne', hfac_pos.ne']

/-- Closed-form variance of the reset coupon collector completion time (`Lemma 6.2`):
`Var(T) = ((n + m) / m ^ 2) * ((C - 1) * ((n + m) * C + n) - 2 * m * (n + m) * C * H)`. -/
theorem variance_ccpCompletionLaw {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    variance (fun t : ℕ ↦ (t : ℝ)) (ccpCompletionLaw n m) =
      ((n + m : ℝ) / (m : ℝ) ^ 2) *
        (((ccpBinom n m : ℝ) - 1) * ((n + m : ℝ) * (ccpBinom n m : ℝ) + (n : ℝ)) -
          2 * (m : ℝ) * (n + m : ℝ) * (ccpBinom n m : ℝ) * ccpHarmonic n m 1) := by
  let _ := isProbabilityMeasure_ccpBaseLaw n
  rw [ccpCompletionLaw_apply,
    variance_memorylessCompletionLaw (ccpBaseLaw_singleton_zero hn) (ccpResetRate_mem_Ioo hn hm),
    memSuccessProb_ccpBaseLaw hn hm, memJet_ccpBaseLaw_one hn hm, ccpResetRate_apply]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm_ne : (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
  have hc_ne : (ccpBinom n m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := one_le_ccpBinom n m; omega)
  field_simp; ring

end Papers.arxiv_2609_16566
