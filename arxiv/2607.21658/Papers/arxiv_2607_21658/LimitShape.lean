module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.Spectrum
public import Papers.arxiv_2607_21658.PhaseTransition
public import Papers.arxiv_2607_21658.ExactCount
public import TauCeti.Probability.LargeDeviations.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.UniformOn

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Limit Shape, Large Deviation Principle, and Gaussian Concentration

Establishes the uniform-ball limit shape and exponential convergence in probability
(`exists_ballProb_shape_tail_le` and `tendsto_ballProb_*`), the full large deviation principle
(`hasLDP_cursorLaw`) for the empirical cursor law `cursorLaw F n` on `L_F = F ≀ ℤ`, and the
quadratic Gaussian concentration bound (`concentration_cursor_betaBar` and `r = 1` constant
`deriv2_rateFunction_betaBar_one`).

## Source correspondence

Section 1 (`\label{thm:shape}` lines 94–104, `\label{cor:concentration}` lines 106–112) and
Section 5 (lines 365–395) of `arXiv:2607.21658v1`. In `\label{cor:concentration}`,
`concentration_cursor_betaBar` assumes `1 ≤ n` to guard division by `n` in `|cursor x| / n`,
and `concentration_cursor_betaBar_add_one` uses `(n + 1)^3` for all `n : ℕ`.

## Formalization Notes

In `\label{thm:shape}`, `J_r` is piecewise affine on `[-β*, 0]` and `[0, β*]` rather than affine
across `0` (`not_affine_rateFunction_Icc_neg_betaStar`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2607_21658

/-! ### 1. Canonical Ball Probability, Uniform Measures, and Empirical Cursor Law -/

section BallProbabilityAndLaw

private lemma natCard_symmUnit_pow_and_eq {F : Type*} [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] (n : ℕ) (P : Lamplighter F → Prop) [DecidablePred P] :
    Nat.card {x : Lamplighter F //
        x ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) ^ n ∧ P x} =
      ((Group.wordBall (stdGenFinset F) n).filter P).card := by
  change Nat.card {x : Lamplighter F | _} = _
  rw [show {x : Lamplighter F |
      x ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) ^ n ∧ P x} =
      (((Group.wordBall (stdGenFinset F) n).filter P : Finset _) : Set _) from by
    ext x; simp [← Finset.mem_coe, Group.coe_wordBall], Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The uniform probability of a predicate `P` on `B(n)` in `L_F = F ≀ ℤ`. -/
noncomputable def ballProb (F : Type*) [Group F] [Fintype F] (n : ℕ)
    (P : Lamplighter F → Prop) : ℝ :=
  (Nat.card {x : Lamplighter F //
      x ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) ^ n ∧ P x} : ℝ) /
    (Group.wordGrowth (stdGenFinset F) n : ℝ)

/-- Definitional unfolding of `ballProb`. -/
theorem ballProb_def (F : Type*) [Group F] [Fintype F] (n : ℕ) (P : Lamplighter F → Prop) :
    ballProb F n P = (Nat.card {x : Lamplighter F //
      x ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) ^ n ∧ P x} : ℝ) /
      (Group.wordGrowth (stdGenFinset F) n : ℝ) := by rfl

/-- Evaluation of `ballProb` via filtered `Finset.card` on `Group.wordBall`. -/
theorem ballProb_eq_card_div (F : Type*) [Group F] [Fintype F] [DecidableEq (Lamplighter F)]
    (n : ℕ) (P : Lamplighter F → Prop) [DecidablePred P] :
    ballProb F n P = (((Group.wordBall (stdGenFinset F) n).filter P).card : ℝ) /
      (Group.wordGrowth (stdGenFinset F) n : ℝ) := by
  rw [ballProb_def, natCard_symmUnit_pow_and_eq]

/-- `ballProb F n P` is nonnegative. -/
theorem ballProb_nonneg (F : Type*) [Group F] [Fintype F] (n : ℕ) (P : Lamplighter F → Prop) :
    0 ≤ ballProb F n P := by rw [ballProb_def]; positivity

/-- `ballProb F n P` is at most `1`. -/
theorem ballProb_le_one (F : Type*) [Group F] [Fintype F] (n : ℕ) (P : Lamplighter F → Prop) :
    ballProb F n P ≤ 1 := by classical
  rw [ballProb_eq_card_div]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr
    ((Finset.card_filter_le _ P).trans_eq (Group.card_wordBall _ n))) (Nat.cast_nonneg _)

/-- Monotonicity of `ballProb` under pointwise implication on `B(n)`. -/
theorem ballProb_mono {F : Type*} [Group F] [Fintype F] {n : ℕ} {P Q : Lamplighter F → Prop}
    (hPQ : ∀ x : Lamplighter F,
      Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x ≤ n → P x → Q x) :
    ballProb F n P ≤ ballProb F n Q := by classical
  rw [ballProb_eq_card_div, ballProb_eq_card_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ by
    rw [Finset.mem_filter, Group.mem_wordBall_iff] at hx ⊢; exact ⟨hx.1, hPQ x hx.1.2 hx.2⟩))
    (Nat.cast_nonneg _)

/-- Evaluation of `Measure.uniformOfFinset` on the word ball `B(n)`. -/
theorem uniformOfFinset_wordBall_apply (F : Type*) [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] [MeasurableSpace (Lamplighter F)]
    [MeasurableSingletonClass (Lamplighter F)] (n : ℕ) (t : Set (Lamplighter F)) :
    let _ : DecidablePred (fun x : Lamplighter F ↦ x ∈ t) := Classical.decPred _
    Measure.uniformOfFinset (Group.wordBall (stdGenFinset F) n) t =
      (((Group.wordBall (stdGenFinset F) n).filter (fun x ↦ x ∈ t)).card : ℝ≥0∞) /
        (Group.wordGrowth (stdGenFinset F) n : ℝ≥0∞) := by classical
  rw [Measure.uniformOfFinset_apply, Group.card_wordBall]

/-- Real-valued mass of `Measure.uniformOfFinset` on `B(n)` agrees with `ballProb`. -/
theorem uniformOfFinset_wordBall_real_eq_ballProb (F : Type*) [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] [MeasurableSpace (Lamplighter F)]
    [MeasurableSingletonClass (Lamplighter F)] (n : ℕ) (t : Set (Lamplighter F)) :
    (Measure.uniformOfFinset (Group.wordBall (stdGenFinset F) n)).real t =
      ballProb F n (fun x ↦ x ∈ t) := by classical
  rw [measureReal_def, uniformOfFinset_wordBall_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ballProb_eq_card_div]

/-- Evaluation of `ProbabilityTheory.uniformOn` on the word ball `B(n)`. -/
theorem uniformOn_wordBall_apply (F : Type*) [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] [MeasurableSpace (Lamplighter F)]
    [MeasurableSingletonClass (Lamplighter F)] (n : ℕ) (t : Set (Lamplighter F)) :
    let _ : DecidablePred (fun x : Lamplighter F ↦ x ∈ t) := Classical.decPred _
    uniformOn (Group.wordBall (stdGenFinset F) n : Set (Lamplighter F)) t =
      (((Group.wordBall (stdGenFinset F) n).filter (fun x ↦ x ∈ t)).card : ℝ≥0∞) /
        (Group.wordGrowth (stdGenFinset F) n : ℝ≥0∞) := by
  rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset, uniformOfFinset_wordBall_apply]

/-- Real-valued mass of `ProbabilityTheory.uniformOn` on `B(n)` agrees with `ballProb`. -/
theorem uniformOn_wordBall_real_eq_ballProb (F : Type*) [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] [MeasurableSpace (Lamplighter F)]
    [MeasurableSingletonClass (Lamplighter F)] (n : ℕ) (t : Set (Lamplighter F)) :
    (uniformOn (Group.wordBall (stdGenFinset F) n : Set (Lamplighter F))).real t =
      ballProb F n (fun x ↦ x ∈ t) := by
  rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset, uniformOfFinset_wordBall_real_eq_ballProb]

/-- The empirical law of `π(Z_n) / n` on `ℝ` for uniform `Z_n` on `B(n)`. -/
noncomputable def cursorLaw (F : Type*) [Group F] [Fintype F] (n : ℕ) : Measure ℝ :=
  let _instDec : DecidableEq (Lamplighter F) := Classical.typeDecidableEq _
  let _instMeas : MeasurableSpace (Lamplighter F) := ⊤
  (Measure.uniformOfFinset (Group.wordBall (stdGenFinset F) n)).map
    fun x ↦ (cursor x : ℝ) / (n : ℝ)

/-- Definitional unfolding of `cursorLaw`. -/
theorem cursorLaw_def (F : Type*) [Group F] [Fintype F] (n : ℕ) :
    cursorLaw F n =
      let _instDec : DecidableEq (Lamplighter F) := Classical.typeDecidableEq _
      let _instMeas : MeasurableSpace (Lamplighter F) := ⊤
      (Measure.uniformOfFinset (Group.wordBall (stdGenFinset F) n)).map
        fun x ↦ (cursor x : ℝ) / (n : ℝ) := by rfl

/-- Evaluation of `cursorLaw F n` on any measurable set `A ⊆ ℝ` via `Nat.card`. -/
theorem cursorLaw_apply (F : Type*) [Group F] [Fintype F] (n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    cursorLaw F n A =
      (Nat.card {x : Lamplighter F //
          x ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) ^ n ∧
            (cursor x : ℝ) / (n : ℝ) ∈ A} : ℝ≥0∞) /
        (Group.wordGrowth (stdGenFinset F) n : ℝ≥0∞) := by classical
  rw [cursorLaw_def]; dsimp only
  let _instDec : DecidableEq (Lamplighter F) := Classical.typeDecidableEq _
  let _instMeas : MeasurableSpace (Lamplighter F) := ⊤
  let _instSing : MeasurableSingletonClass (Lamplighter F) := ⟨fun _ ↦ trivial⟩
  rw [Measure.map_apply measurable_from_top hA, Measure.uniformOfFinset_apply,
    Group.card_wordBall]
  congr 2; exact (natCard_symmUnit_pow_and_eq n _).symm

/-- Evaluation of `cursorLaw F n` on any measurable set `A ⊆ ℝ` via filtered `Finset.card`. -/
theorem cursorLaw_apply_card (F : Type*) [Group F] [Fintype F] [DecidableEq (Lamplighter F)]
    (n : ℕ) {A : Set ℝ} (hA : MeasurableSet A)
    [DecidablePred fun x : Lamplighter F ↦ (cursor x : ℝ) / (n : ℝ) ∈ A] :
    cursorLaw F n A =
      (((Group.wordBall (stdGenFinset F) n).filter
          (fun x ↦ (cursor x : ℝ) / (n : ℝ) ∈ A)).card : ℝ≥0∞) /
        (Group.wordGrowth (stdGenFinset F) n : ℝ≥0∞) := by
  rw [cursorLaw_apply F n hA, natCard_symmUnit_pow_and_eq]

/-- Real-valued probability under `cursorLaw F n` equals `ballProb`. -/
theorem cursorLaw_real_apply (F : Type*) [Group F] [Fintype F] (n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (cursorLaw F n).real A = ballProb F n (fun x ↦ (cursor x : ℝ) / (n : ℝ) ∈ A) := by
  rw [measureReal_def, cursorLaw_apply F n hA, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ballProb_def]

/-- `cursorLaw F n` is a probability measure for every `n : ℕ`. -/
theorem isProbabilityMeasure_cursorLaw (F : Type*) [Group F] [Fintype F] (n : ℕ) :
    IsProbabilityMeasure (cursorLaw F n) := ⟨by
  rw [cursorLaw_apply F n MeasurableSet.univ, show Nat.card {x : Lamplighter F //
      x ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) ^ n ∧
        (cursor x : ℝ) / (n : ℝ) ∈ Set.univ} = Group.wordGrowth (stdGenFinset F) n from
    (Group.wordGrowth_def (stdGenFinset F) n).symm ▸ Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2.1⟩,
      fun x ↦ ⟨x.1, x.2, mem_univ _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩]
  exact ENNReal.div_self (by exact_mod_cast (Group.wordGrowth_pos (stdGenFinset F) n).ne')
    (ENNReal.natCast_ne_top _)⟩

/-- The large-deviation speed `n⁻¹ : ℝ≥0` matching `TauCeti.Probability.HasLDP`. -/
noncomputable def ldpSpeed (n : ℕ) : ℝ≥0 := (n : ℝ≥0)⁻¹

/-- Definitional unfolding of `ldpSpeed`. -/
theorem ldpSpeed_def (n : ℕ) : ldpSpeed n = (n : ℝ≥0)⁻¹ := by rfl

end BallProbabilityAndLaw

/-! ### 2. Private Combinatorial, Asymptotic, and Linear-Penalty Helpers -/

section PrivateHelpers

private lemma int_div_mem_Icc {j : ℤ} {n : ℕ} {m : ℝ} (hj : -(n : ℤ) ≤ j ∧ j ≤ (n : ℤ))
    (hm : (n : ℝ) ≤ m) (hm_pos : 0 < m) : (j : ℝ) / m ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨(le_div_iff₀ hm_pos).mpr (by linarith [(by exact_mod_cast hj.1 : -(n : ℝ) ≤ j)]),
   (div_le_iff₀ hm_pos).mpr (by linarith [(by exact_mod_cast hj.2 : (j : ℝ) ≤ n)])⟩

private lemma sum_filter_Icc_le_of_le {n : ℕ} (P : ℤ → Prop) [DecidablePred P] {f : ℤ → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ j ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter P, f j ≤ B) :
    ∑ j ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter P, f j ≤ (2 * (n : ℝ) + 1) * B :=
  (Finset.sum_le_sum hf).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Int.card_Icc]; omega)) hB

private lemma div_wordGrowth_le_of_le_mul_omega {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {n : ℕ} {a B : ℝ} (ha : 0 ≤ a) (h : a ≤ B * omega ((Fintype.card F - 1 : ℕ) : ℝ) ^ n) :
    a / (Group.wordGrowth (stdGenFinset F) n : ℝ) ≤ B := by
  have hω := omega_pos (Nat.cast_pos.mpr (one_le_card_sub_one (F := F)))
  refine (div_le_div₀ (ha.trans h) h (pow_pos hω n) ?_).trans_eq
    (mul_div_cancel_right₀ B (pow_pos hω n).ne')
  rcases eq_or_ne n 0 with rfl | hn; · simp [Group.wordGrowth_zero]
  have hp := pow_le_pow_left₀ hω.le (by
    simpa [growthRate_stdGenFinset] using Group.growthRate_le_rpow (stdGenFinset F) hn) n
  rwa [← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) n, ← Real.rpow_mul (Nat.cast_nonneg _),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one] at hp

private lemma ballProb_le_mul_pow_exp {F : Type*} [Group F] [Fintype F] {n d : ℕ} (hn1 : 1 ≤ n)
    {C a : ℝ} (hC : Real.exp a ≤ C) (P : Lamplighter F → Prop) :
    ballProb F n P ≤ C * (n : ℝ) ^ d * Real.exp (-a) :=
  (ballProb_le_one F n P).trans (by
    nlinarith [(by simpa [← Real.exp_add] using
        mul_le_mul_of_nonneg_right hC (Real.exp_pos (-a)).le : 1 ≤ C * Real.exp (-a)),
      one_le_pow₀ (n := d) (by exact_mod_cast hn1 : (1 : ℝ) ≤ n), Real.exp_pos (-a)])

private lemma exp_add_two_log_sub {ω a : ℝ} (hω : 0 < ω) (n : ℕ) :
    Real.exp (((n : ℝ) + 2) * (Real.log ω - a)) =
      ω ^ 2 * Real.exp (-2 * a) * Real.exp (-a * (n : ℝ)) * ω ^ n := by
  rw [show ((n : ℝ) + 2) * (Real.log ω - a) = ((2 : ℕ) : ℝ) * Real.log ω + -2 * a +
    -a * (n : ℝ) + (n : ℝ) * Real.log ω by push_cast; ring]
  simp only [Real.exp_add, Real.exp_nat_mul, Real.exp_log hω]

private lemma abs_int_cast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma abs_cursor_le_of_mem_wordBall {F : Type*} [Group F] [Fintype F]
    [DecidableEq (Lamplighter F)] {x : Lamplighter F} {n : ℕ}
    (hx : x ∈ Group.wordBall (stdGenFinset F) n) : -(n : ℤ) ≤ cursor x ∧ cursor x ≤ (n : ℤ) := by
  obtain ⟨hx1, hx2⟩ := Group.mem_wordBall_iff.mp hx
  simpa only [toAdd_cursorHom] using abs_le.mp ((abs_toAdd_le_wordLength (π := cursorHom (F := F))
    (S := (stdGenFinset F : Set (Lamplighter F))) (fun _ hs ↦ by
      rw [toAdd_cursorHom]; exact abs_cursor_le_one_of_mem_stdGenFinset hs) hx1).trans
    (Int.ofNat_le.mpr hx2))

private lemma fiberCount_eq_natAbs_local {F : Type*} [Group F] [Fintype F] (j : ℤ) (n : ℕ) :
    fiberCount (stdGenFinset F) cursorHom j n =
      fiberCount (stdGenFinset F) cursorHom (j.natAbs : ℤ) n :=
  (le_total 0 j).elim (fun h ↦ by rw [Int.natAbs_of_nonneg h])
    fun h ↦ by rw [Int.ofNat_natAbs_of_nonpos h, fiberCount_neg_lamplighter]

private lemma spectrum_abs_local (r β : ℝ) : spectrum r |β| = spectrum r β :=
  (le_total 0 β).elim (fun h ↦ by rw [abs_of_nonneg h])
    fun h ↦ by rw [abs_of_nonpos h, spectrum_neg]

private lemma sum_fiberCount_filter_le_of_spectrum_le {F : Type*} [Group F] [Fintype F]
    [Nontrivial F] {n : ℕ} {P : ℤ → Prop} [DecidablePred P] {g : ℝ}
    (hg : ∀ j ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter P,
      spectrum ((Fintype.card F - 1 : ℕ) : ℝ) ((j : ℝ) / ((n : ℝ) + 2)) ≤
        Real.log (omega ((Fintype.card F - 1 : ℕ) : ℝ)) - g) :
    ∑ j ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter P,
        (fiberCount (stdGenFinset F) cursorHom j n : ℝ) ≤
      (2 * (n : ℝ) + 1) * ((n + 1 : ℝ) ^ 3 * ((Fintype.card F - 1 : ℕ) : ℝ) ^ 2 *
        (omega ((Fintype.card F - 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * g) *
          Real.exp (-g * (n : ℝ)) * omega ((Fintype.card F - 1 : ℕ) : ℝ) ^ n)) := by
  rw [← exp_add_two_log_sub (omega_pos (Nat.cast_pos.mpr (one_le_card_sub_one (F := F)))) n]
  refine sum_filter_Icc_le_of_le (n := n) P (by positivity) fun j hj ↦ ?_
  rw [fiberCount_eq_natAbs_local]
  refine (fiberCount_cast_le_exp_spectrum (F := F) j.natAbs n).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity))
  exact (by rw [show (j.natAbs : ℝ) / ((n : ℝ) + 2) = |(j : ℝ) / ((n : ℝ) + 2)| by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2), abs_int_cast_eq_natAbs],
    spectrum_abs_local]; exact hg j hj)

private lemma tendsto_poly_mul_exp_neg_zero {C δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ d * Real.exp (-δ * (n : ℝ))) atTop (𝓝 0) := by
  have hcomp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop)).const_mul (C / δ ^ d)
  rw [mul_zero] at hcomp; exact hcomp.congr fun n ↦ by
    simp only [Function.comp_apply, mul_pow]; field_simp [pow_ne_zero d hδ.ne']

private lemma exists_poly_mul_exp_neg_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ K > 0, ∀ n : ℕ, (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 3 * Real.exp (-δ * (n : ℝ)) ≤ K := by
  have ht : Tendsto (fun n : ℕ ↦
      (2 * Real.exp δ) * ((n : ℝ) + 1) ^ 4 * Real.exp (-δ * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_poly_mul_exp_neg_zero (C := 2 * Real.exp δ) hδ 4).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds zero_lt_one))
  let f : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 3 * Real.exp (-δ * (n : ℝ))
  refine ⟨max ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ f) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ (le_or_gt n N).elim
      (fun hnN ↦ (Finset.le_sup' f (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _))
      fun hNlt ↦ ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith :
        2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1)) (by positivity)) (by positivity)).trans_eq
        (by rw [show -δ * (n : ℝ) = δ + -δ * ((n : ℝ) + 1) by ring, Real.exp_add]; ring)).trans
        ((hN n hNlt.le).le.trans (le_max_right _ _))⟩

private lemma exists_spectral_gap_band {r : ℝ} (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ gap > 0, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      η ≤ |x - betaBar r| → spectrum r x ≤ Real.log (omega r) - gap := by
  by_cases hne : (Set.Icc (0 : ℝ) 1 \ Metric.ball (betaBar r) η).Nonempty
  · obtain ⟨x₀, hx₀K, hx₀_max⟩ := (isCompact_Icc.diff Metric.isOpen_ball).exists_isMaxOn
      hne (continuous_spectrum hr).continuousOn
    have hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx₀K.1.1], hx₀K.1.2⟩
    refine ⟨Real.log (omega r) - spectrum r x₀, sub_pos.mpr ((spectrum_le_log_omega hr
      hx₀).lt_of_ne fun h ↦ ((spectrum_eq_log_omega_iff hr hx₀).mp h).elim
        (fun heq ↦ hx₀K.2 (heq ▸ Metric.mem_ball_self hη))
        fun _ ↦ by linarith [betaBar_pos hr, hx₀K.1.1]), fun x hx hd ↦ by
      linarith [isMaxOn_iff.mp hx₀_max x
        ⟨hx, by simpa [Metric.mem_ball, Real.dist_eq] using hd⟩]⟩
  · exact ⟨1, zero_lt_one, fun x hx hd ↦
      False.elim (hne ⟨x, hx, by simpa [Metric.mem_ball, Real.dist_eq] using hd⟩)⟩

private lemma ballProb_le_sum_fiberCount {F : Type*} [Group F] [Fintype F] (n : ℕ)
    (S : ℤ → Prop) [DecidablePred S] :
    ballProb F n (fun x ↦ S (cursor x)) ≤
      (∑ j ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter S,
          (fiberCount (stdGenFinset F) cursorHom j n : ℝ)) /
        (Group.wordGrowth (stdGenFinset F) n : ℝ) := by
  classical
  rw [ballProb_eq_card_div]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum, Nat.cast_le, Finset.card_eq_sum_card_fiberwise
      (t := Finset.Icc (-(n : ℤ)) (n : ℤ)) (f := cursor) fun x hx ↦ Finset.mem_coe.mpr
        (Finset.mem_Icc.mpr (abs_cursor_le_of_mem_wordBall
          (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)), Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ ↦ ?_; split_ifs with hj
  · rw [← card_fiberFinset]; refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_filter, Group.mem_wordBall_iff, mem_fiberFinset_iff,
      toAdd_cursorHom] at hx ⊢; exact ⟨hx.1.1.1, hx.1.1.2, hx.2⟩
  · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x hx hc ↦ hj (hc ▸ (Finset.mem_filter.mp hx).2)

private lemma abs_div_add_two_sub_div_le {a b n : ℕ} (hb : b ≤ n) (hn1 : 1 ≤ n) :
    |(a : ℝ) / ((n : ℝ) + 2) - (b : ℝ) / (n : ℝ)| ≤
      (|((a : ℝ) - (b : ℝ))| + 2) / ((n : ℝ) + 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [show (a : ℝ) / ((n : ℝ) + 2) - (b : ℝ) / (n : ℝ) = ((a : ℝ) - (b : ℝ)) / ((n : ℝ) + 2) -
    ((b : ℝ) / (n : ℝ)) * (2 / ((n : ℝ) + 2)) by field_simp [hn_pos.ne', hm_pos.ne']; ring]
  refine (abs_sub _ _).trans ((add_le_add (by rw [abs_div, abs_of_pos hm_pos]) ?_).trans
    (by rw [← add_div]))
  rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hn_pos).mpr (by exact_mod_cast hb))

private lemma exists_variational_linear_penalty {r βLo βHi : ℝ} (hr : 0 < r)
    (hLo : betaStar r < βLo) (hLoHi : βLo ≤ βHi) (hHi : βHi < 1) :
    ∃ c > 0, ∀ β ∈ Set.Icc βLo βHi, ∀ p ∈ variationalPolytope β,
      variationalFunctional r p ≤ spectrum r β - c * (p.1 - β) := by
  let u₀ : ℝ := (1 - βLo) / βLo; have hβLo : 0 < βLo := (betaStar_pos hr).trans hLo
  have hu₀c : u₀ < uCrit r := by
    rw [← one_sub_betaStar_div_betaStar hr, div_lt_div_iff₀ hβLo (betaStar_pos hr)]; linarith
  have hu₀1 : u₀ < 1 := hu₀c.trans (uCrit_lt_one hr)
  have hu₀ : u₀ ∈ Set.Ioo 0 1 := ⟨div_pos (sub_pos.mpr (hLoHi.trans_lt hHi)) hβLo, hu₀1⟩
  have hg0 : 0 < psiDerivNum r u₀ := by
    linarith [psiDerivNum_strictAntiOn r hu₀ ⟨uCrit_pos hr, uCrit_lt_one hr⟩ hu₀c,
      psiDerivNum_uCrit hr]
  let c₁ : ℝ := psiDerivNum r u₀ / 9
  have hder : ∀ t ∈ Set.Ioo 0 u₀,
      HasDerivAt (fun x ↦ psi r x - c₁ * x) (psiDerivNum r t / (2 + t) ^ 2 - c₁) t :=
    fun t ht ↦ (hasDerivAt_psi ht.1 (ht.2.trans hu₀1)).sub
      (by simpa using (hasDerivAt_id t).const_mul c₁)
  have hmono : MonotoneOn (fun x ↦ psi r x - c₁ * x) (Set.Icc 0 u₀) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u₀) (((continuousOn_psi r).mono
      (Set.Icc_subset_Icc_right hu₀1.le)).sub (continuous_const.mul continuous_id).continuousOn)
      (fun t ht ↦ (hder t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hder t ht).deriv, sub_nonneg]
        exact (div_le_div_of_nonneg_left hg0.le (by nlinarith [ht.1] : (0 : ℝ) < (2 + t) ^ 2)
          (by nlinarith [ht.1, ht.2.trans hu₀1])).trans (div_le_div_of_nonneg_right
          (psiDerivNum_strictAntiOn r ⟨ht.1, ht.2.trans hu₀1⟩ hu₀ ht.2).le (by positivity))
  obtain ⟨βMin, hβMin, hβMin_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨βLo, le_rfl, hLoHi⟩ (continuous_spectrum hr).continuousOn
  have hsMin : 0 < spectrum r βMin := spectrum_pos_of_mem_Ico hr
    ⟨((betaStar_pos hr).trans (hLo.trans_le hβMin.1)).le, hβMin.2.trans_lt hHi⟩
  let c : ℝ := min c₁ (spectrum r βMin)
  refine ⟨c, lt_min (by positivity) hsMin, fun β hβ p hp ↦ ?_⟩
  have hp_box := variationalPolytope_subset_Icc_prod_Icc β hp
  rw [mem_variationalPolytope_iff] at hp
  have hβ_pos : 0 < β := (betaStar_pos hr).trans (hLo.trans_le hβ.1)
  rcases eq_or_lt_of_le hp.2.1 with hμ0 | hμ_pos
  · rw [variationalFunctional_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
      ← hμ0, zero_div, lampEntropy_zero, mul_zero]
    nlinarith [lt_min (by positivity : 0 < c₁) hsMin, hp_box.1.2, hβ_pos,
      (min_le_right c₁ (spectrum r βMin)).trans (isMinOn_iff.mp hβMin_min β hβ)]
  · let ℓ' : ℝ := (1 + β - p.2) / 2; have hℓ_le : p.1 ≤ ℓ' := by dsimp only [ℓ']; linarith
    have hℓ'_pos : 0 < ℓ' := hμ_pos.trans_le (hp.2.2.1.trans hℓ_le)
    let u' : ℝ := p.2 / ℓ'; let uMax : ℝ := (1 - β) / β
    have hval' : variationalFunctional r (ℓ', p.2) = (1 + β) * psi r u' := by
      rw [variationalFunctional_of_ne_zero hℓ'_pos.ne', show p.2 / ℓ' = u' from rfl,
        show ℓ' = (1 + β) / (2 + u') from eq_div_of_mul_eq (by positivity) (by
          dsimp only [u', ℓ']; rw [mul_add, mul_div_cancel₀ _ hℓ'_pos.ne']; ring), psi_def]
      ring
    have hgap_u : p.1 - β ≤ uMax - u' := le_of_mul_le_mul_right (by
      have hid : (uMax - u') * (β * ℓ') = (1 + β) * (ℓ' - β) := by
        dsimp only [uMax, u']; field_simp [hβ_pos.ne', hℓ'_pos.ne']; dsimp only [ℓ']; ring
      have hβℓ' : β * ℓ' ≤ 1 + β := by dsimp only [ℓ']; nlinarith [hp.2.1]
      nlinarith [hid, hp.1, hℓ_le, hβℓ', hβ_pos, hℓ'_pos]) (mul_pos hβ_pos hℓ'_pos)
    have huMax : uMax ≤ u₀ := (div_le_div_iff₀ hβ_pos hβLo).mpr (by nlinarith [hβ.1])
    have hpsi_gap : c₁ * (uMax - u') ≤ psi r uMax - psi r u' := by
      linarith [hmono ⟨(div_pos hμ_pos hℓ'_pos).le, (by linarith [hp.1] : u' ≤ uMax).trans huMax⟩
        ⟨(div_pos hμ_pos hℓ'_pos).le.trans (by linarith [hp.1]), huMax⟩
        (by linarith [hp.1] : u' ≤ uMax)]
    have hspec_eq : spectrum r β = (1 + β) * psi r uMax := by
      rw [spectrum_of_betaStar_le_abs hr (by linarith [abs_of_pos hβ_pos, hLo, hβ.1]),
        abs_of_pos hβ_pos, psi_def, show 2 + uMax = (1 + β) / β by
          dsimp only [uMax]; field_simp [hβ_pos.ne']; ring]
      dsimp only [uMax]; field_simp [hβ_pos.ne', (by linarith : 1 + β ≠ 0)]
    have h1 : c * (p.1 - β) ≤ psi r uMax - psi r u' :=
      (mul_le_mul (min_le_left _ _) hgap_u (sub_nonneg.mpr hp.1) (by positivity)).trans hpsi_gap
    have h2 : c * (p.1 - β) ≤ (1 + β) * (psi r uMax - psi r u') :=
      h1.trans (le_mul_of_one_le_left (h1.trans'
        (mul_nonneg (lt_min (by positivity) hsMin).le (sub_nonneg.mpr hp.1))) (by linarith))
    linarith [hℓ_le.eq_or_lt.elim (fun h ↦ (congrArg (variationalFunctional r)
        (show p = (ℓ', p.2) from Prod.ext h rfl)).le)
      fun h ↦ (variationalFunctional_strictMono_fst hμ_pos hp.2.2.1
        (hp.2.2.1.trans hℓ_le) h).le]

private lemma fiberCount_le_linear_exp_spectrum {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {βLo βHi : ℝ} (hLo : betaStar ((Fintype.card F - 1 : ℕ) : ℝ) < βLo) (hLoHi : βLo ≤ βHi)
    (hHi : βHi < 1) :
    ∃ C > 0, ∀ j n : ℕ, (j : ℝ) / ((n : ℝ) + 2) ∈ Set.Icc βLo βHi →
      (fiberCount (stdGenFinset F) cursorHom (j : ℤ) n : ℝ) ≤
        C * ((n : ℝ) + 1) * Real.exp (((n : ℝ) + 2) *
          spectrum ((Fintype.card F - 1 : ℕ) : ℝ) ((j : ℝ) / ((n : ℝ) + 2))) := by
  let r : ℕ := Fintype.card F - 1; have hr_nat : 1 ≤ r := one_le_card_sub_one (F := F)
  obtain ⟨c, hc_pos, hpen⟩ :=
    exists_variational_linear_penalty (by exact_mod_cast hr_nat : (0 : ℝ) < r) hLo hLoHi hHi
  let q : ℝ := Real.exp (-c); have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨(r : ℝ) ^ 2 * Real.exp c * ((1 - q)⁻¹) ^ 2, by positivity, fun j n hβ ↦ ?_⟩
  rw [fiberCount_lamplighter_eq]; push_cast
  let m : ℝ := (n : ℝ) + 2; let βj : ℝ := (j : ℝ) / m; have hm_pos : 0 < m := by positivity
  let S_exp : ℝ := Real.exp (m * spectrum (r : ℝ) βj)
  let B : ℝ := (r : ℝ) ^ 2 * Real.exp c * ((n : ℝ) + 1) * S_exp
  have hgeom : ∑ i ∈ Finset.range (n + 1), q ^ i ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (Real.exp_pos (-c)).le (n + 1)])
      (sub_pos.mpr hq1).le
  refine ((Finset.sum_le_sum fun em _ ↦ Finset.sum_le_sum fun ep _ ↦
      (?_ : (fiberTermCount r j em ep n : ℝ) ≤ B * (q ^ em * q ^ ep))).trans
    ((by simp only [← Finset.mul_sum, ← Finset.sum_mul, sq] :
        _ = B * (∑ i ∈ Finset.range (n + 1), q ^ i) ^ 2).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        hgeom 2) (by dsimp only [B, S_exp]; positivity)))).trans_eq
    (by dsimp only [B, S_exp]; ring)
  rw [fiberTermCount_apply]
  set L : ℕ := j + em + ep; set f : ℕ := forcedEndCount em ep; set M : ℕ := L + 1 - f
  split_ifs with hcond
  · push_cast; rw [Finset.mul_sum]
    have := forcedEndCount_le_two em ep; have := forcedEndCount_le_add em ep
    have hM_ge : (em : ℝ) + (ep : ℝ) - 1 ≤ (M : ℝ) - (j : ℝ) := by
      exact_mod_cast (by omega : (em : ℤ) + ep - 1 ≤ (M : ℤ) - j)
    let T : ℝ := (r : ℝ) ^ 2 * Real.exp c * S_exp * (q ^ em * q ^ ep)
    refine (Finset.sum_le_sum (g := fun _ ↦ T) fun k hk ↦ ?_).trans ?_
    · rw [Finset.mem_range] at hk
      have hexp : m * variationalFunctional (r : ℝ) ((M : ℝ) / m, (k : ℝ) / m) ≤
          c + m * spectrum (r : ℝ) βj + ((em : ℝ) * -c + (ep : ℝ) * -c) := by
        have h1 := mul_le_mul_of_nonneg_left (hpen βj hβ ((M : ℝ) / m, (k : ℝ) / m)
          (mem_variationalPolytope_of_fiberTerm (by omega) (by omega))) hm_pos.le
        rw [mul_sub, show m * (c * ((M : ℝ) / m - βj)) = c * ((M : ℝ) - (j : ℝ)) by
          dsimp only [βj]; field_simp [hm_pos.ne']] at h1
        dsimp only [m] at h1 ⊢; linarith [mul_le_mul_of_nonneg_left hM_ge hc_pos.le]
      exact ((variationalFunctional_of_fiberTerm_le hr_nat (j := j) (eMinus := em)
        (ePlus := ep) (k := k) (n := n) (by omega)).trans' (le_of_eq (by ring))).trans
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)).trans_eq (by
          dsimp only [T, S_exp, q]; simp only [Real.exp_add, ← Real.exp_nat_mul]; ring))
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast
          (by omega : min M (n + j - 2 * L - f) + 1 ≤ n + 1) :
          (_ : ℝ) ≤ (n : ℝ) + 1) (by dsimp only [T, S_exp]; positivity)).trans_eq
        (by dsimp only [B, T]; ring)
  · simp only [Nat.cast_zero]; dsimp only [B, S_exp]; positivity

end PrivateHelpers

/-! ### 3. Limit Shape and Exponential Convergence in Probability -/

section LimitShape

/-- Exponential tail bound for `(|π(Z_n)| / n, L_n / n, m_n / n)` around `(β̄, β̄, 1 - β̄)` for
`n ≥ 1`. -/
theorem exists_ballProb_shape_tail_le (F : Type*) [Group F] [Fintype F] [Nontrivial F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ballProb F n (fun x ↦ ε ≤
          max |(|(cursor x : ℝ)| / (n : ℝ)) - betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|
            (max |(hullLength x : ℝ) / (n : ℝ) - betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|
              |(lampCount x : ℝ) / (n : ℝ) - (1 - betaBar ((Fintype.card F - 1 : ℕ) : ℝ))|)) ≤
        C * (n : ℝ) ^ 4 * Real.exp (-δ * (n : ℝ)) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (one_le_card_sub_one (F := F))
  have hω : 0 < omega (r : ℝ) := omega_pos hr
  obtain ⟨δ, hδ_pos, hgap⟩ := exists_global_variational_gap hr (half_pos hε)
  let N : ℕ := Nat.ceil (12 / ε) + 1
  let C₀ : ℝ := 32 * (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2 * Real.exp (-2 * δ)
  let C : ℝ := max C₀ (Real.exp (δ * (N : ℝ)))
  refine ⟨δ, hδ_pos, C, lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _), fun n hn1 ↦ ?_⟩
  rcases lt_or_ge n N with hnN | _
  · simpa only [neg_mul] using ballProb_le_mul_pow_exp (d := 4) hn1
      ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hnN.le)
        hδ_pos.le)).trans (le_max_right _ _)) _
  · classical
    let bbar : ℝ := betaBar (r : ℝ); let m : ℝ := (n : ℝ) + 2
    let Q : ℕ × ℕ × ℕ → Prop := fun q ↦ ε ≤ max |((q.1 : ℝ) / (n : ℝ)) - bbar|
      (max |((q.2.1 : ℝ) / (n : ℝ)) - bbar| |((q.2.2 : ℝ) / (n : ℝ)) - (1 - bbar)|)
    rw [ballProb_eq_card_div, Finset.filter_congr
      (q := fun x ↦ Q ((cursor x).natAbs, hullLength x, lampCount x))
      fun x _ ↦ by simp only [Q, bbar, r, abs_int_cast_eq_natAbs]]
    have h4_le : 4 / m ≤ ε / 2 := by
      have h12 : 12 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp
        ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (12 / ε) ≤ n)))
      dsimp only [m]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hsub : ∀ {a b : ℕ}, b ≤ n → |((a : ℝ) - (b : ℝ))| ≤ 2 →
        |(a : ℝ) / m - (b : ℝ) / (n : ℝ)| ≤ ε / 2 := fun hb hab ↦
      (abs_div_add_two_sub_div_le hb hn1).trans
        ((div_le_div_of_nonneg_right (by linarith) (by positivity)).trans h4_le)
    have hterm_j : ∀ j ∈ Finset.range (n + 1),
        ((∑ eMinus ∈ Finset.range (n + 1), ∑ ePlus ∈ Finset.range (n + 1),
          fiberTermFilterCount r j eMinus ePlus n (fun p ↦ Q (j, p.1, p.2)) : ℕ) : ℝ) ≤
        ((n : ℝ) + 1) ^ 3 * (r : ℝ) ^ 2 *
          Real.exp (m * (Real.log (omega (r : ℝ)) - δ)) := by
      intro j _; refine fiberTermFilterCount_cast_le_of_forall (one_le_card_sub_one (F := F))
        (fun p ↦ Q (j, p.1, p.2)) fun eMinus ePlus k hbud hk hQ ↦ ?_
      set L := j + eMinus + ePlus; set f := forcedEndCount eMinus ePlus; set M := L + 1 - f
      have := forcedEndCount_le_add eMinus ePlus; have hf2 := forcedEndCount_le_two eMinus ePlus
      let qT : ℝ × ℝ × ℝ := ((j : ℝ) / m, (M : ℝ) / m, (k : ℝ) / m)
      let qE : ℝ × ℝ × ℝ := ((j : ℝ) / (n : ℝ), (L : ℝ) / (n : ℝ), ((k + f : ℕ) : ℝ) / (n : ℝ))
      have hdist_le : dist qT qE ≤ ε / 2 := by
        rw [Prod.dist_eq, Prod.dist_eq]; exact max_le (hsub (by omega) (by simp)) (max_le
          (hsub (by omega) (abs_le.mpr (by exact_mod_cast
            (by omega : -(2 : ℤ) ≤ (M : ℤ) - L ∧ (M : ℤ) - L ≤ 2))))
          (hsub (by omega) (abs_le.mpr (by exact_mod_cast
            (by omega : -(2 : ℤ) ≤ (k : ℤ) - (k + f) ∧ (k : ℤ) - (k + f) ≤ 2)))))
      refine hgap qT (by rw [globalPolytope_def]; dsimp only [qT, m]; exact ⟨⟨by positivity,
        (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : j ≤ n + 2))⟩,
        mem_variationalPolytope_of_fiberTerm hk hbud⟩) (by
          linarith [dist_triangle qE qT (optGlobal (r : ℝ)), dist_comm qE qT,
            (by simpa only [Q, qE, optGlobal_def, Prod.dist_eq, Real.dist_eq] using hQ :
              ε ≤ dist qE (optGlobal (r : ℝ)))])
    have hcard := ((Nat.cast_le (α := ℝ).mpr (card_wordBall_filter_lamplighter_le (F := F) n
        Q)).trans_eq (by push_cast [r]; rfl)).trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum hterm_j).trans_eq (by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add_one])) zero_le_two)
    dsimp only [m] at hcard; rw [exp_add_two_log_sub hω n] at hcard
    have h2 : 2 * ((n : ℝ) + 1) ^ 4 ≤ 32 * (n : ℝ) ^ 4 := (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ n)] :
        (n : ℝ) + 1 ≤ 2 * (n : ℝ)) 4) zero_le_two).trans_eq (by ring)
    have hC₀ : C₀ ≤ C := le_max_left _ _
    refine div_wordGrowth_le_of_le_mul_omega (Nat.cast_nonneg _) ?_
    calc _ ≤ (2 * ((n : ℝ) + 1) ^ 4) * ((r : ℝ) ^ 2 * omega (r : ℝ) ^ 2 *
          Real.exp (-2 * δ) * Real.exp (-δ * (n : ℝ)) * omega (r : ℝ) ^ n) :=
        hcard.trans_eq (by ring)
      _ ≤ (C₀ * (n : ℝ) ^ 4 * Real.exp (-δ * (n : ℝ))) * omega (r : ℝ) ^ n :=
        (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by dsimp only [C₀]; ring)
      _ ≤ (C * (n : ℝ) ^ 4 * Real.exp (-δ * (n : ℝ))) * omega (r : ℝ) ^ n := by gcongr

/-- Exponential tail bound for the joint limit-shape profile valid for every `n : ℕ`. -/
theorem exists_ballProb_shape_tail_le_add_one (F : Type*) [Group F] [Fintype F] [Nontrivial F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ n : ℕ,
      ballProb F n (fun x ↦ ε ≤
          max |(|(cursor x : ℝ)| / (n : ℝ)) - betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|
            (max |(hullLength x : ℝ) / (n : ℝ) - betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|
              |(lampCount x : ℝ) / (n : ℝ) - (1 - betaBar ((Fintype.card F - 1 : ℕ) : ℝ))|)) ≤
        C * ((n : ℝ) + 1) ^ 4 * Real.exp (-δ * (n : ℝ)) := by
  obtain ⟨δ, hδ, C₀, _, hbound⟩ := exists_ballProb_shape_tail_le F hε
  refine ⟨δ, hδ, max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using (ballProb_le_one F 0 _).trans (le_max_right _ _)
  · exact (hbound n (Nat.pos_of_ne_zero hn0)).trans
      (by gcongr <;> linarith [le_max_left C₀ 1])

private lemma tendsto_ballProb_of_shape_le {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {P : ℕ → Lamplighter F → Prop}
    (hP : ∀ n : ℕ, 1 ≤ n → ∀ x : Lamplighter F,
      Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x ≤ n → P n x →
      ε₀ ≤ max |(|(cursor x : ℝ)| / (n : ℝ)) - betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|
        (max |(hullLength x : ℝ) / (n : ℝ) - betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|
          |(lampCount x : ℝ) / (n : ℝ) - (1 - betaBar ((Fintype.card F - 1 : ℕ) : ℝ))|)) :
    Tendsto (fun n : ℕ ↦ ballProb F n (P n)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, C, _, hbound⟩ := exists_ballProb_shape_tail_le F hε₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_poly_mul_exp_neg_zero (C := C) hδ 4)
    (Filter.Eventually.of_forall fun n ↦ ballProb_nonneg F n _)
    (Filter.Eventually.mono (eventually_ge_atTop 1) fun n hn1 ↦
      (ballProb_mono (hP n hn1)).trans (hbound n hn1))

/-- Convergence in probability of `|π(Z_n)| / n → β̄`. -/
theorem tendsto_ballProb_cursor_abs_betaBar (F : Type*) [Group F] [Fintype F] [Nontrivial F]
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        ballProb F n (fun x ↦ ε ≤ |(|(cursor x : ℝ)| / (n : ℝ)) -
          betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|)) atTop (𝓝 0) :=
  tendsto_ballProb_of_shape_le hε fun _ _ _ _ hx ↦ hx.trans (le_max_left _ _)

/-- Convergence in probability of `L_n / n → β̄`. -/
theorem tendsto_ballProb_hullLength_betaBar (F : Type*) [Group F] [Fintype F] [Nontrivial F]
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        ballProb F n (fun x ↦ ε ≤ |(hullLength x : ℝ) / (n : ℝ) -
          betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|)) atTop (𝓝 0) :=
  tendsto_ballProb_of_shape_le hε fun _ _ _ _ hx ↦
    hx.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Convergence in probability of `m_n / n → 1 - β̄`. -/
theorem tendsto_ballProb_lampCount_one_sub_betaBar (F : Type*) [Group F] [Fintype F]
    [Nontrivial F] {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        ballProb F n (fun x ↦ ε ≤ |(lampCount x : ℝ) / (n : ℝ) -
          (1 - betaBar ((Fintype.card F - 1 : ℕ) : ℝ))|)) atTop (𝓝 0) :=
  tendsto_ballProb_of_shape_le hε fun _ _ _ _ hx ↦
    hx.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Convergence in probability of normalized backtracking `(L_n - |π(Z_n)|) / n → 0`. -/
theorem tendsto_ballProb_backtracking_zero (F : Type*) [Group F] [Fintype F] [Nontrivial F]
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        ballProb F n (fun x ↦ ε ≤ ((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ)))
      atTop (𝓝 0) := by
  refine tendsto_ballProb_of_shape_le (half_pos hε) fun n _ x _ hx ↦ ?_
  set bbar : ℝ := betaBar ((Fintype.card F - 1 : ℕ) : ℝ)
  let m1 := |(|(cursor x : ℝ)| / (n : ℝ)) - bbar|; let m2 := |(hullLength x : ℝ) / (n : ℝ) - bbar|
  have htri : ((hullLength x : ℝ) - ((cursor x).natAbs : ℝ)) / (n : ℝ) ≤ m2 + m1 := by
    rw [← abs_int_cast_eq_natAbs, show ((hullLength x : ℝ) - |(cursor x : ℝ)|) / (n : ℝ) =
      ((hullLength x : ℝ) / (n : ℝ) - bbar) - (|(cursor x : ℝ)| / (n : ℝ) - bbar) by ring]
    exact (le_abs_self _).trans (abs_sub _ _)
  linarith [le_max_left m1 (max m2 |(lampCount x : ℝ) / (n : ℝ) - (1 - bbar)|),
    (le_max_left m2 |(lampCount x : ℝ) / (n : ℝ) - (1 - bbar)|).trans (le_max_right m1 _)]

end LimitShape

/-! ### 4. Full Large Deviation Principle -/

section LargeDeviationPrinciple

/-- `rateFunctionENN r β = 0` if and only if `β = betaBar r` or `β = -betaBar r`. -/
theorem rateFunctionENN_eq_zero_iff {r β : ℝ} (hr : 0 < r) :
    rateFunctionENN r β = 0 ↔ β = betaBar r ∨ β = -betaBar r := by
  by_cases hβ : β ∈ Set.Icc (-1 : ℝ) 1
  · rw [rateFunctionENN_of_mem hβ, ENNReal.ofReal_eq_zero, ← rateFunction_eq_zero_iff hr hβ]
    exact ⟨fun h ↦ le_antisymm h (rateFunction_nonneg hr hβ), le_of_eq⟩
  · rw [rateFunctionENN_of_notMem hβ]
    exact ⟨fun h ↦ absurd h ENNReal.top_ne_zero, fun h ↦ False.elim (hβ (by
      rcases h with rfl | rfl <;> constructor <;> linarith [betaBar_pos hr, betaBar_lt_one hr]))⟩

/-- On `[0, betaStar r]`, `rateFunction r` is affine: `J_r(β) = log ω_r - (1 + β) log ρ_r`. -/
theorem rateFunction_affine_subballistic_pos {r β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (betaStar r)) :
    rateFunction r β = Real.log (omega r) - (1 + β) * Real.log (rho r) := by
  rw [rateFunction_def, spectrum_affine_subballistic_pos hβ]

/-- On `[-betaStar r, 0]`, `rateFunction r` is affine: `J_r(β) = log ω_r - (1 - β) log ρ_r`. -/
theorem rateFunction_affine_subballistic_neg {r β : ℝ} (hβ : β ∈ Set.Icc (-betaStar r) (0 : ℝ)) :
    rateFunction r β = Real.log (omega r) - (1 - β) * Real.log (rho r) := by
  rw [rateFunction_def, spectrum_affine_subballistic_neg hβ]

/-- `rateFunctionENN r` is a good rate function on `ℝ` for every `r > 0`. -/
theorem isGoodRateFunction_rateFunctionENN {r : ℝ} (hr : 0 < r) :
    TauCeti.Probability.IsGoodRateFunction (rateFunctionENN r) := by
  have hcomp : ∀ α : ℝ≥0∞, α ≠ ∞ → IsCompact {β : ℝ | rateFunctionENN r β ≤ α} := fun α hα ↦ by
    rw [show {β : ℝ | rateFunctionENN r β ≤ α} =
        Set.Icc (-1 : ℝ) 1 ∩ {β : ℝ | ENNReal.ofReal (rateFunction r β) ≤ α} by
      ext β; by_cases hm : β ∈ Set.Icc (-1 : ℝ) 1 <;>
        simp [hm, rateFunctionENN_of_notMem, top_le_iff, hα]]
    exact isCompact_Icc.inter_right
      (isClosed_le (ENNReal.continuous_ofReal.comp (continuous_rateFunction hr)) continuous_const)
  exact ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦
    (eq_or_ne α ∞).elim (fun h ↦ by simp [h]) fun h ↦ (hcomp α h).isClosed, hcomp⟩

private lemma cursorLaw_eq_ofReal_ballProb (F : Type*) [Group F] [Fintype F] (n : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    cursorLaw F n A =
      ENNReal.ofReal (ballProb F n (fun x ↦ (cursor x : ℝ) / (n : ℝ) ∈ A)) := by
  let _ := isProbabilityMeasure_cursorLaw F n
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    cursorLaw_real_apply F n hA]

private lemma ereal_coe_le_of_forall_sub {a : ℝ} {L : EReal}
    (h : ∀ δ > 0, ((a - δ : ℝ) : EReal) ≤ L) : (a : EReal) ≤ L := by
  by_cases htop : L = ⊤; · simp [htop]
  have hbot : L ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (hb ▸ h 1 zero_lt_one))
  rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
  linarith [EReal.coe_le_coe_iff.mp ((h ((a - L.toReal) / 2)
    (half_pos (sub_pos.mpr hlt))).trans_eq (EReal.coe_toReal htop hbot).symm)]

private lemma iInf_rateFunctionENN_eq_top {r : ℝ} {S : Set ℝ}
    (hS : ¬ (S ∩ Set.Icc (-1 : ℝ) 1).Nonempty) : (⨅ x ∈ S, rateFunctionENN r x) = ⊤ :=
  le_antisymm le_top
    (le_iInf₂ fun x hx ↦ by rw [rateFunctionENN_of_notMem fun hm ↦ hS ⟨x, hx, hm⟩])

private lemma cursorLaw_open_lower_of_Ioo {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {G : Set ℝ} (hG : IsOpen G) {β : ℝ} (hβG : β ∈ G) (hβ_oo : β ∈ Set.Ioo (-1 : ℝ) 1) :
    ((-rateFunction ((Fintype.card F - 1 : ℕ) : ℝ) β : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ ((ldpSpeed n : ℝ) : EReal) * ENNReal.log (cursorLaw F n G)) atTop := by
  let r : ℕ := Fintype.card F - 1; let j : ℕ → ℤ := fun n ↦ ⌊β * (n : ℝ)⌋
  have hβ_icc := Set.Ioo_subset_Icc_self hβ_oo
  have htend := (tendsto_log_fiberCount_floor_div (F := F) hβ_icc).sub
    (((Real.continuousAt_log (omega_pos (Nat.cast_pos.mpr
      (one_le_card_sub_one (F := F)))).ne').tendsto.comp
      (tendsto_wordGrowth_rpow_inv_lamplighter (F := F))).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n _
        rw [Function.comp_apply, Real.log_rpow (Nat.cast_pos.mpr (Group.wordGrowth_pos _ n)),
          inv_mul_eq_div]))
  rw [← neg_sub, ← rateFunction_def] at htend
  refine ereal_coe_le_of_forall_sub fun ε hε ↦ Filter.le_liminf_of_le (h := ?_)
  filter_upwards [(tendsto_floor_mul_div β).eventually (hG.mem_nhds hβG),
    htend.eventually (Ioi_mem_nhds (sub_lt_self (-rateFunction (r : ℝ) β) hε)),
    eventually_ge_atTop 1] with n hnG hn_gt _
  let fc := fiberCount (stdGenFinset F) cursorHom (j n) n
  let wg := Group.wordGrowth (stdGenFinset F) n
  have hfc : (0 : ℝ) < fc :=
    Nat.cast_pos.mpr (one_le_fiberCount_lamplighter (abs_floor_mul_le hβ_icc n))
  have hwg_pos : (0 : ℝ) < wg := Nat.cast_pos.mpr (Group.one_le_wordGrowth _ n)
  have hprob_ge : (fc : ℝ) / (wg : ℝ) ≤
      ballProb F n (fun x ↦ (cursor x : ℝ) / (n : ℝ) ∈ G) := by
    classical
    rw [ballProb_eq_card_div]; dsimp only [fc]; rw [← card_fiberFinset]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_))
      hwg_pos.le
    rw [mem_fiberFinset_iff, toAdd_cursorHom] at hx
    exact Finset.mem_filter.mpr ⟨Group.mem_wordBall_iff.mpr ⟨hx.1, hx.2.1⟩, hx.2.2 ▸ hnG⟩
  have hlog := ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hprob_ge)
  rw [← cursorLaw_eq_ofReal_ballProb F n hG.measurableSet,
    ENNReal.log_ofReal_of_pos (div_pos hfc hwg_pos)] at hlog
  refine ((EReal.coe_le_coe_iff.mpr hn_gt.le).trans_eq ?_).trans
    (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (ldpSpeed n).coe_nonneg))
  rw [← EReal.coe_mul, ldpSpeed_def, NNReal.coe_inv, NNReal.coe_natCast,
    Real.log_div hfc.ne' hwg_pos.ne', EReal.coe_eq_coe_iff]; ring

private lemma cursorLaw_open_lower {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {G : Set ℝ} (hG : IsOpen G) :
    -((⨅ x ∈ G, rateFunctionENN ((Fintype.card F - 1 : ℕ) : ℝ) x : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ ((ldpSpeed n : ℝ) : EReal) * ENNReal.log (cursorLaw F n G)) atTop := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (one_le_card_sub_one (F := F))
  by_cases hne : (G ∩ Set.Icc (-1 : ℝ) 1).Nonempty
  · let L : EReal :=
      liminf (fun n : ℕ ↦ ((ldpSpeed n : ℝ) : EReal) * ENNReal.log (cursorLaw F n G)) atTop
    have h_icc : ∀ β ∈ G ∩ Set.Icc (-1 : ℝ) 1, ((-rateFunction (r : ℝ) β : ℝ) : EReal) ≤ L := by
      intro β ⟨hβG, hβ_icc⟩; refine ereal_coe_le_of_forall_sub fun δ hδ ↦ ?_
      obtain ⟨η₁, hη₁, hballG⟩ := Metric.isOpen_iff.mp hG β hβG
      obtain ⟨η₂, hη₂, hballJ⟩ := Metric.continuous_iff.mp (continuous_rateFunction hr) β δ hδ
      let t : ℝ := min (1 / 2) (min η₁ η₂ / 2); let β' : ℝ := (1 - t) * β
      have ht_pos : 0 < t := lt_min (by norm_num) (half_pos (lt_min hη₁ hη₂))
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hdist : dist β' β < min η₁ η₂ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> nlinarith [hβ_icc.1, hβ_icc.2, ht_pos,
          min_le_right (1 / 2 : ℝ) (min η₁ η₂ / 2), lt_min hη₁ hη₂]
      exact (EReal.coe_le_coe_iff.mpr (by linarith [(abs_lt.mp ((Real.dist_eq _ _).symm.trans_lt
        (hballJ β' (lt_of_lt_of_le hdist (min_le_right _ _))))).2])).trans
        (cursorLaw_open_lower_of_Ioo hG (hballG (lt_of_lt_of_le hdist (min_le_left _ _)))
          ⟨by nlinarith [hβ_icc.1, ht_pos, ht_lt1], by nlinarith [hβ_icc.2, ht_pos, ht_lt1]⟩)
    by_cases htop : L = ⊤; · change _ ≤ L; rw [htop]; exact le_top
    obtain ⟨β₀, hβ₀⟩ := hne
    have hbot : L ≠ ⊥ := fun hb ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (hb ▸ h_icc β₀ hβ₀))
    change _ ≤ L; rw [← EReal.coe_toReal htop hbot, EReal.neg_le, ← EReal.coe_neg]
    refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iInf₂ fun x hxG ↦ ?_)).trans'
      (by rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff]; exact le_max_left _ _)
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [rateFunctionENN_of_mem hx]; exact ENNReal.ofReal_le_ofReal (by
        linarith [EReal.coe_le_coe_iff.mp
          ((h_icc x ⟨hxG, hx⟩).trans_eq (EReal.coe_toReal htop hbot).symm)])
    · rw [rateFunctionENN_of_notMem hx]; exact le_top
  · rw [iInf_rateFunctionENN_eq_top hne, EReal.coe_ennreal_top]; exact bot_le

private lemma cursorLaw_closed_upper {F : Type*} [Group F] [Fintype F] [Nontrivial F]
    {F_set : Set ℝ} (hF : IsClosed F_set) :
    limsup (fun n : ℕ ↦ ((ldpSpeed n : ℝ) : EReal) * ENNReal.log (cursorLaw F n F_set)) atTop ≤
      -((⨅ x ∈ F_set, rateFunctionENN ((Fintype.card F - 1 : ℕ) : ℝ) x : ℝ≥0∞) : EReal) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (one_le_card_sub_one (F := F))
  have hω : 0 < omega (r : ℝ) := omega_pos hr
  by_cases hK_ne : (F_set ∩ Set.Icc (-1 : ℝ) 1).Nonempty
  · classical
    obtain ⟨β₀, hβ₀K, hβ₀_min⟩ :=
      (isCompact_Icc.inter_left hF).exists_isMinOn hK_ne (continuous_rateFunction hr).continuousOn
    let m : ℝ := rateFunction (r : ℝ) β₀; have hm_nn : 0 ≤ m := rateFunction_nonneg hr hβ₀K.2
    have h_inf : (⨅ x ∈ F_set, rateFunctionENN (r : ℝ) x) = ENNReal.ofReal m := le_antisymm
      ((iInf₂_le β₀ hβ₀K.1).trans (by rw [rateFunctionENN_of_mem hβ₀K.2])) (le_iInf₂ fun x hxF ↦
        if hx : x ∈ Set.Icc (-1 : ℝ) 1 then by
          rw [rateFunctionENN_of_mem hx]; exact ENNReal.ofReal_le_ofReal (hβ₀_min ⟨hxF, hx⟩)
        else by rw [rateFunctionENN_of_notMem hx]; exact le_top)
    rw [h_inf, EReal.coe_ennreal_ofReal, max_eq_left hm_nn, ← EReal.coe_neg,
      ← EReal.le_of_forall_lt_iff_le]
    intro z hz; rw [EReal.coe_lt_coe_iff] at hz
    let ε : ℝ := z - (-m); have hε : 0 < ε := sub_pos.mpr hz
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
        (continuous_spectrum hr).continuousOn) (ε / 2) (half_pos hε)
    let C_poly : ℝ := 2 * (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2 * Real.exp (-2 * m + ε)
    have htend : Tendsto (fun n : ℕ ↦ Real.log (C_poly * ((n : ℝ) + 1) ^ 4) / (n : ℝ))
        atTop (𝓝 0) := by
      have hlog1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) :=
        ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr'
          (by filter_upwards [eventually_ge_atTop 1] with n _; simp [pow_one])
      simpa [mul_zero, add_zero] using (((tendsto_const_nhds (x := Real.log C_poly)).mul
        tendsto_inv_atTop_nhds_zero_nat).add (hlog1.const_mul 4)).congr' (by
          filter_upwards [eventually_ge_atTop 1] with n _
          rw [Real.log_mul (by positivity : 0 < C_poly).ne' (by positivity), Real.log_pow,
            add_div, div_eq_mul_inv]; push_cast; ring)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Iio_mem_nhds (half_pos hε)))
    refine Filter.limsup_le_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop (max N 1), eventually_ge_atTop (Nat.ceil (2 / η) + 1)]
      with n hnN hn_η
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hnN
    have h2_lt_η : 2 / ((n : ℝ) + 2) < η := (div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)).mpr
      (by nlinarith [(div_lt_iff₀ hη_pos).mp ((Nat.le_ceil (2 / η)).trans_lt
        (Nat.cast_lt.mpr (by omega : Nat.ceil (2 / η) < n)))])
    have hball : ballProb F n (fun x ↦ (cursor x : ℝ) / (n : ℝ) ∈ F_set) ≤
        C_poly * ((n : ℝ) + 1) ^ 4 * Real.exp ((n : ℝ) * (-m + ε / 2)) := by
      refine (ballProb_le_sum_fiberCount (F := F) n
          (fun j : ℤ ↦ (j : ℝ) / (n : ℝ) ∈ F_set)).trans
        (div_wordGrowth_le_of_le_mul_omega (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          ((sum_fiberCount_filter_le_of_spectrum_le (F := F) fun j hj ↦ ?_).trans
            ((mul_le_mul_of_nonneg_right (by linarith : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1))
              (by positivity)).trans_eq (by
                rw [show -2 * (m - ε / 2) = -2 * m + ε by ring,
                  show -(m - ε / 2) * (n : ℝ) = (n : ℝ) * (-m + ε / 2) by ring]
                dsimp only [C_poly]; ring))))
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hβ_icc := int_div_mem_Icc hj.1 le_rfl hn_pos
      have hmin := isMinOn_iff.mp hβ₀_min _ ⟨hj.2, hβ_icc⟩
      dsimp only [m] at hmin ⊢; simp only [rateFunction_def] at hmin ⊢
      have hsub2 : |(j : ℝ) / ((n : ℝ) + 2) - (j : ℝ) / (n : ℝ)| ≤ 2 / ((n : ℝ) + 2) :=
        (mul_le_of_le_one_left (by positivity) (abs_le.mpr hβ_icc)).trans_eq' (by
          rw [← abs_neg ((j : ℝ) / (n : ℝ)),
            ← abs_of_pos (by positivity : 0 < 2 / ((n : ℝ) + 2)), ← abs_mul]
          congr 1; field_simp [hn_pos.ne']; ring)
      linarith [(abs_lt.mp ((Real.dist_eq _ _).symm.trans_lt (hη _
        (int_div_mem_Icc hj.1 (by linarith) (by positivity)) _ hβ_icc
        ((Real.dist_eq _ _).trans_lt (hsub2.trans_lt h2_lt_η))))).2]
    have hlog := ENNReal.log_le_log (ENNReal.ofReal_le_ofReal hball)
    rw [← cursorLaw_eq_ofReal_ballProb F n hF.measurableSet,
      ENNReal.log_ofReal_of_pos (by positivity)] at hlog
    refine (mul_le_mul_of_nonneg_left hlog
      (EReal.coe_nonneg.mpr (ldpSpeed n).coe_nonneg)).trans ?_
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, ldpSpeed_def, NNReal.coe_inv, NNReal.coe_natCast,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, inv_mul_eq_div, add_div,
      mul_div_cancel_left₀ _ hn_pos.ne']
    linarith [hN n (le_trans (le_max_left _ _) hnN), show -m + ε = z by dsimp only [ε]; ring]
  · rw [iInf_rateFunctionENN_eq_top hK_ne, EReal.coe_ennreal_top]
    refine ((limsup_congr (show (fun n : ℕ ↦ ((ldpSpeed n : ℝ) : EReal) *
        ENNReal.log (cursorLaw F n F_set)) =ᶠ[atTop] fun _ ↦ (⊥ : EReal) from ?_)).trans
      (by rw [limsup_const, EReal.neg_top])).le
    filter_upwards [eventually_ge_atTop 1] with n hn1
    classical
    rw [cursorLaw_apply_card F n hF.measurableSet, Finset.card_eq_zero.mpr
      (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hK_ne ⟨_, (Finset.mem_filter.mp hx).2,
        int_div_mem_Icc (abs_cursor_le_of_mem_wordBall (Finset.mem_filter.mp hx).1) le_rfl
          (by exact_mod_cast hn1)⟩), Nat.cast_zero, ENNReal.zero_div, ENNReal.log_zero,
      EReal.coe_mul_bot_of_pos (by
        rw [ldpSpeed_def, NNReal.coe_inv, NNReal.coe_natCast]; positivity)]

/-- Full large deviation principle for the empirical cursor law `cursorLaw F n` with speed `n`
(`ldpSpeed n = n⁻¹`) and good rate function `rateFunctionENN r`. -/
theorem hasLDP_cursorLaw (F : Type*) [Group F] [Fintype F] [Nontrivial F] :
    TauCeti.Probability.HasLDP atTop ldpSpeed (cursorLaw F)
      (rateFunctionENN ((Fintype.card F - 1 : ℕ) : ℝ)) :=
  ⟨(isGoodRateFunction_rateFunctionENN
      (Nat.cast_pos.mpr (one_le_card_sub_one (F := F)))).lowerSemicontinuous,
    fun _ hG ↦ cursorLaw_open_lower hG, fun _ hF ↦ cursorLaw_closed_upper hF⟩

end LargeDeviationPrinciple

/-! ### 5. Gaussian Concentration Bound -/

section GaussianConcentration

/-- Concrete `r = 1` Gaussian concentration constant `J''(β̄) / 2 = 5 * √5 / 2`. -/
theorem deriv2_rateFunction_betaBar_one :
    deriv^[2] (rateFunction 1) (betaBar 1) / 2 = 5 * Real.sqrt 5 / 2 := by
  rw [deriv2_rateFunction_betaBar zero_lt_one, show (1 + 4 * (1 : ℝ)) = 5 by norm_num,
    show (5 : ℝ) ^ ((3 : ℝ) / 2) = 5 ^ (1 : ℝ) * 5 ^ ((1 : ℝ) / 2) by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5)]; norm_num,
    Real.rpow_one, Real.sqrt_eq_rpow, div_one]

/-- Exponential Gaussian concentration bound around `±betaBar r`
for `n ≥ 1`. -/
theorem concentration_cursor_betaBar (F : Type*) [Group F] [Fintype F] [Nontrivial F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ s ∈ Set.Ioc 0 δ, ∀ n : ℕ, 1 ≤ n →
      ballProb F n (fun x ↦ s ≤ |(|(cursor x : ℝ)| / (n : ℝ)) -
          betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|) ≤
        C * (n : ℝ) ^ 3 *
          Real.exp (-(n : ℝ) * s ^ 2 *
            ((1 + 4 * ((Fintype.card F - 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) /
              (2 * ((Fintype.card F - 1 : ℕ) : ℝ)) - ε)) := by
  let r : ℕ := Fintype.card F - 1
  have hr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (one_le_card_sub_one (F := F))
  have hω : 0 < omega (r : ℝ) := omega_pos hr
  let K_J : ℝ := (1 + 4 * (r : ℝ)) ^ ((3 : ℝ) / 2) / (2 * (r : ℝ))
  have hK_J : 0 < K_J := by positivity
  let ε' : ℝ := min ε (K_J / 2); have hε' : 0 < ε' := lt_min hε (half_pos hK_J)
  have hK_J_sub : 0 < K_J - ε' := by dsimp only [ε']; linarith [min_le_right ε (K_J / 2)]
  let βLo : ℝ := (betaStar (r : ℝ) + betaBar (r : ℝ)) / 2
  let βHi : ℝ := (betaBar (r : ℝ) + 1) / 2
  have hβ_ord : betaStar (r : ℝ) < βLo ∧ βLo < betaBar (r : ℝ) ∧
      betaBar (r : ℝ) < βHi ∧ βHi < 1 := by
    dsimp only [βLo, βHi]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [betaStar_lt_betaBar hr, betaBar_lt_one hr]
  obtain ⟨gap, hgap_pos, hgap⟩ :=
    exists_spectral_gap_band hr (lt_min (sub_pos.mpr hβ_ord.2.1) (sub_pos.mpr hβ_ord.2.2.1))
  obtain ⟨K_far, hK_far_pos, hK_far⟩ := exists_poly_mul_exp_neg_bound (half_pos hgap_pos)
  obtain ⟨C_lin, _, h_lin⟩ := fiberCount_le_linear_exp_spectrum (F := F)
    hβ_ord.1 (hβ_ord.2.1.trans hβ_ord.2.2.1).le hβ_ord.2.2.2
  obtain ⟨δ₁, hδ₁_pos, hquad⟩ := rateFunction_ge_quad_near_betaBar hr (half_pos hε')
  let A : ℝ := 8 * K_J / ε' + 4; have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hα : 1 - 2 / A ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr ((div_lt_one hA_pos).mpr
    (by dsimp only [A]; linarith [show 0 ≤ 8 * K_J / ε' by positivity])),
    by linarith [div_pos zero_lt_two hA_pos]⟩
  have hK_α : K_J - ε' ≤ (K_J - ε' / 2) * (1 - 2 / A) ^ 2 := by
    have h4A : (K_J - ε' / 2) * (4 / A) ≤ ε' / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hA_pos]; dsimp only [A]; field_simp [hε'.ne']; nlinarith
    nlinarith [sq_nonneg (2 / A), show (1 - 2 / A) ^ 2 = 1 - 4 / A + (2 / A) ^ 2 by ring]
  let δ : ℝ := min δ₁ (Real.sqrt (gap / (2 * K_J)))
  let C_triv : ℝ := Real.exp (A ^ 2 * K_J); let C_near : ℝ := 8 * C_lin * omega (r : ℝ) ^ 2
  let C_far : ℝ := (r : ℝ) ^ 2 * omega (r : ℝ) ^ 2 * Real.exp (-2 * gap) * K_far
  let C : ℝ := max C_triv (C_near + C_far)
  refine ⟨δ, lt_min hδ₁_pos (Real.sqrt_pos.mpr (div_pos hgap_pos (by positivity))), C,
    lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _), fun s hs n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show -(n : ℝ) * s ^ 2 * (K_J - ε') ≤ -(n : ℝ) * s ^ 2 * (K_J - ε) by
      nlinarith [min_le_left ε (K_J / 2), mul_nonneg hn_pos.le (sq_nonneg s)])) (by positivity))
  by_cases hsmall : s ≤ A / ((n : ℝ) + 2)
  · have hns : (n : ℝ) * s ≤ A := by rw [le_div_iff₀ (by positivity)] at hsmall; nlinarith [hs.1]
    have hsA : s ≤ A := by nlinarith [hs.1, (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)]
    have h1 : (n : ℝ) * s ^ 2 ≤ A ^ 2 := by nlinarith [hns, hsA, hs.1]
    simpa only [neg_mul] using ballProb_le_mul_pow_exp (d := 3) hn1
      ((Real.exp_le_exp.mpr (mul_le_mul h1 (by linarith) hK_J_sub.le (sq_nonneg A))).trans
        (le_max_left _ _)) _
  · push Not at hsmall
    classical
    let S : ℤ → Prop := fun z ↦ s ≤ |(|(z : ℝ)| / (n : ℝ)) - betaBar (r : ℝ)|
    let nearP : ℤ → Prop := fun z ↦ (z.natAbs : ℝ) / ((n : ℝ) + 2) ∈ Set.Icc βLo βHi
    let m : ℝ := (n : ℝ) + 2; have hm_pos : 0 < m := by positivity
    let E : ℝ := Real.exp (-(n : ℝ) * s ^ 2 * (K_J - ε'))
    have hnear : ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z ↦ S z ∧ nearP z),
          (fiberCount (stdGenFinset F) cursorHom z n : ℝ) ≤
        (C_near * (n : ℝ) ^ 3 * E) * omega (r : ℝ) ^ n := by
      refine (sum_filter_Icc_le_of_le (n := n) (fun z ↦ S z ∧ nearP z)
          (B := C_lin * ((n : ℝ) + 1) * omega (r : ℝ) ^ 2 * E * omega (r : ℝ) ^ n)
          (by dsimp only [E]; positivity) fun z hz ↦ ?_).trans ?_
      · rw [Finset.mem_filter, Finset.mem_Icc] at hz
        let j : ℕ := z.natAbs; let βj : ℝ := (j : ℝ) / m
        have h_lin_j := h_lin j n hz.2.2; rw [← fiberCount_eq_natAbs_local z n] at h_lin_j
        have h_dist_j : (1 - 2 / A) * s ≤ |βj - betaBar (r : ℝ)| := by
          linarith [abs_sub_le ((j : ℝ) / (n : ℝ)) βj (betaBar (r : ℝ)),
            (abs_sub_comm ((j : ℝ) / (n : ℝ)) βj).trans_le
              (by simpa [βj, m] using
                abs_div_add_two_sub_div_le (a := j) (b := j) (by omega) hn1),
            (lt_of_eq_of_lt (show (2 : ℝ) / m = 2 / A * (A / ((n : ℝ) + 2)) by
              dsimp only [m]; field_simp [hA_pos.ne'])
              (mul_lt_mul_of_pos_left hsmall (div_pos zero_lt_two hA_pos))),
            (by simpa only [S, abs_int_cast_eq_natAbs z] using hz.2.1 :
              s ≤ |(j : ℝ) / (n : ℝ) - betaBar (r : ℝ)|)]
        let a : ℝ := s ^ 2 * (K_J - ε')
        have hsp : spectrum (r : ℝ) βj ≤ Real.log (omega (r : ℝ)) - a := by
          have hJ_s := ((mul_le_mul_of_nonneg_left hK_α (sq_nonneg s)).trans_eq
            (by ring)).trans <|
            hquad βj ⟨by linarith [hz.2.2.1, betaStar_pos hr, hβ_ord.1],
              hz.2.2.2.trans hβ_ord.2.2.2.le⟩ ((1 - 2 / A) * s)
              ⟨mul_pos hα.1 hs.1, (mul_lt_of_lt_one_left hs.1 hα.2).trans_le
                (hs.2.trans (min_le_left _ _))⟩
              (by rwa [show |βj| = βj from abs_of_nonneg (by dsimp only [βj]; positivity)])
          rw [rateFunction_def] at hJ_s; linarith
        have hexp_le : Real.exp (m * spectrum (r : ℝ) βj) ≤
            omega (r : ℝ) ^ 2 * E * omega (r : ℝ) ^ n := by
          have h2a : Real.exp (-2 * a) ≤ 1 := Real.exp_le_one_iff.mpr (by
            dsimp only [a]; linarith [mul_nonneg (sq_nonneg s) hK_J_sub.le])
          have hEn : Real.exp (-a * (n : ℝ)) = E := by dsimp only [E, a]; congr 1; ring
          calc Real.exp (m * spectrum (r : ℝ) βj)
              ≤ Real.exp (((n : ℝ) + 2) * (Real.log (omega (r : ℝ)) - a)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsp hm_pos.le)
            _ = omega (r : ℝ) ^ 2 * Real.exp (-2 * a) * E * omega (r : ℝ) ^ n := by
                rw [exp_add_two_log_sub hω n, hEn]
            _ ≤ omega (r : ℝ) ^ 2 * 1 * E * omega (r : ℝ) ^ n := by
                have hE0 : 0 ≤ E := (Real.exp_pos _).le
                gcongr
            _ = omega (r : ℝ) ^ 2 * E * omega (r : ℝ) ^ n := by ring
        exact h_lin_j.trans
          ((mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring))
      · have hpoly : (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ≤ 8 * (n : ℝ) ^ 3 := by
          nlinarith [(by exact_mod_cast hn1 : (1 : ℝ) ≤ n), sq_nonneg (n : ℝ)]
        exact ((mul_le_mul_of_nonneg_right hpoly (by dsimp only [E]; positivity :
            0 ≤ C_lin * omega (r : ℝ) ^ 2 * E * omega (r : ℝ) ^ n)).trans_eq'
          (by ring)).trans_eq (by dsimp only [C_near]; ring)
    have hfar : ∑ z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun z ↦ S z ∧ ¬ nearP z),
          (fiberCount (stdGenFinset F) cursorHom z n : ℝ) ≤
        (C_far * (n : ℝ) ^ 3 * E) * omega (r : ℝ) ^ n := by
      refine (sum_fiberCount_filter_le_of_spectrum_le (F := F) (g := gap) fun z hz ↦ ?_).trans ?_
      · rw [Finset.mem_filter, Finset.mem_Icc] at hz; rw [← spectrum_abs_local (r : ℝ)
          ((z : ℝ) / m), abs_div, abs_of_pos hm_pos, abs_int_cast_eq_natAbs z]
        refine hgap _ ⟨by positivity, (div_le_one hm_pos).mpr
          (by dsimp only [m]; exact_mod_cast (by omega : z.natAbs ≤ n + 2))⟩
          (by_contra fun hlt ↦ by
            rw [not_le, abs_lt] at hlt; exact hz.2.2
              ⟨by linarith [min_le_left (betaBar (r : ℝ) - βLo) (βHi - betaBar (r : ℝ))],
               by linarith [min_le_right (betaBar (r : ℝ) - βLo) (βHi - betaBar (r : ℝ))]⟩)
      · have hs_le_gap : s ^ 2 * (K_J - ε') ≤ gap / 2 := (mul_le_mul_of_nonneg_left (by linarith)
          (sq_nonneg s)).trans ((le_div_iff₀ hK_J).mp (((pow_le_pow_left₀ hs.1.le
            (hs.2.trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt (by positivity))).trans_eq
            (div_div _ _ _).symm))
        have hE_le : Real.exp (-(gap / 2) * (n : ℝ)) ≤ (n : ℝ) ^ 3 * E := by
          dsimp only [E]
          exact (Real.exp_le_exp.mpr (by nlinarith [hn_pos, hs_le_gap])).trans
            (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by exact_mod_cast hn1)))
        have hsplit : Real.exp (-gap * (n : ℝ)) =
            Real.exp (-(gap / 2) * (n : ℝ)) * Real.exp (-(gap / 2) * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (2 * (n : ℝ) + 1) * (((n : ℝ) + 1) ^ 3 * (r : ℝ) ^ 2 *
              (omega (r : ℝ) ^ 2 * Real.exp (-2 * gap) * Real.exp (-gap * (n : ℝ)) *
                omega (r : ℝ) ^ n))
            = ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1) ^ 3 * Real.exp (-(gap / 2) * (n : ℝ))) *
                Real.exp (-(gap / 2) * (n : ℝ)) *
                ((r : ℝ) ^ 2 * omega (r : ℝ) ^ 2 * Real.exp (-2 * gap)) *
                omega (r : ℝ) ^ n := by rw [hsplit]; ring
          _ ≤ K_far * ((n : ℝ) ^ 3 * E) *
                ((r : ℝ) ^ 2 * omega (r : ℝ) ^ 2 * Real.exp (-2 * gap)) *
                omega (r : ℝ) ^ n := by
              have hE0 : 0 ≤ E := (Real.exp_pos _).le
              have hKf := hK_far n
              gcongr
          _ = C_far * (n : ℝ) ^ 3 * E * omega (r : ℝ) ^ n := by dsimp only [C_far]; ring
    refine (ballProb_le_sum_fiberCount (F := F) n S).trans
      (div_wordGrowth_le_of_le_mul_omega (Finset.sum_nonneg fun _ _ ↦ by positivity) ?_)
    rw [← Finset.sum_filter_add_sum_filter_not _ nearP]; simp only [Finset.filter_filter]
    exact ((add_le_add hnear hfar).trans_eq
      (show _ = (C_near + C_far) * (n : ℝ) ^ 3 * E * omega (r : ℝ) ^ n by ring)).trans
      (by have := le_max_right C_triv (C_near + C_far); gcongr)

/-- Exponential Gaussian concentration bound around `±betaBar r`
valid for every `n : ℕ` with polynomial prefactor `(n + 1)^3`. -/
theorem concentration_cursor_betaBar_add_one (F : Type*) [Group F] [Fintype F] [Nontrivial F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ s ∈ Set.Ioc 0 δ, ∀ n : ℕ,
      ballProb F n (fun x ↦ s ≤ |(|(cursor x : ℝ)| / (n : ℝ)) -
          betaBar ((Fintype.card F - 1 : ℕ) : ℝ)|) ≤
        C * ((n : ℝ) + 1) ^ 3 *
          Real.exp (-(n : ℝ) * s ^ 2 *
            ((1 + 4 * ((Fintype.card F - 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) /
              (2 * ((Fintype.card F - 1 : ℕ) : ℝ)) - ε)) := by
  obtain ⟨δ, hδ, C₀, _, hbound⟩ := concentration_cursor_betaBar F hε
  refine ⟨δ, hδ, max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s hs n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using (ballProb_le_one F 0 _).trans (le_max_right _ _)
  · exact (hbound s hs n (Nat.pos_of_ne_zero hn0)).trans
      (by gcongr <;> linarith [le_max_left C₀ 1])

end GaussianConcentration

end Papers.arxiv_2607_21658
