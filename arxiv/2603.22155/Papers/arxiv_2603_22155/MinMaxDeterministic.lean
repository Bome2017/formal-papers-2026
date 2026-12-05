module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2603_22155.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Deterministic Smooth Convex-Concave Min-Max Games

Formalization of Section 3.3.1 (`sec:games`, lines 372–398), Appendix E.3.1 (`thm:ergodic_esrmp`,
lines 713–721), Appendix F.6 (`sec:ergodic_esramp`, lines 1039–1090), and Appendix G.6
(`sec:ergodic_esrmp`, lines 1439–1490) of `arXiv:2603.22155v2` on `WithLp 2 (E₁ × E₂)` with
`Optimization.saddleGradOp`.

## Main declarations

- `ergodic_esrmp`: `O(1/k)` expected saddle-gap rate for RAMPAGE.
- `ergodic_esramp`: deterministic `O(1/k)` saddle-gap rate for RAMPAGE+, with probability-space
  `HasLaw`/almost-sure/expectation specialization `ergodic_esramp_hasLaw`.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Theorem 5 (`thm:ergodic_esramp`, Section 3.3.1, lines 388–397; Appendix F.6,
  `sec:ergodic_esramp`, lines 1039–1090): `ergodic_esramp`, `ergodic_esramp_hasLaw`.
- Theorem 11 (`thm:ergodic_esrmp`, Appendix E.3.1, lines 715–720; Appendix G.6,
  `sec:ergodic_esrmp`, lines 1439–1490): `ergodic_esrmp`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace Papers.arxiv_2603_22155

section SharedDetSaddleHelpers

private lemma continuous_saddle_gap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    (w : WithLp 2 (E₁ × E₂)) :
    Continuous (fun q : WithLp 2 (E₁ × E₂) ↦ f q.fst w.snd - f w.fst q.snd) := by
  have hc1 : Continuous (fun x : E₁ ↦ f x w.snd) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hdx x w.snd).continuousAt
  have hc2 : Continuous (fun y : E₂ ↦ f w.fst y) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hdy w.fst y).continuousAt
  have hof := WithLp.prod_continuous_ofLp 2 E₁ E₂
  exact (hc1.comp (continuous_fst.comp hof)).sub (hc2.comp (continuous_snd.comp hof))

private lemma saddle_gap_ergodicAvg_mid_le {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    (y yTilde : ℕ → WithLp 2 (E₁ × E₂)) (w : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    let θHat := Optimization.ergodicAvg (fun t ↦ (1 / 2 : ℝ) • (y t + yTilde t)) (k + 1)
    f θHat.fst w.snd - f w.fst θHat.snd ≤
      (2 * ((k : ℝ) + 1))⁻¹ * ∑ t ∈ Finset.range (k + 1),
        (⟪y t - w, Optimization.saddleGradOp gx gy (y t)⟫_ℝ +
          ⟪yTilde t - w, Optimization.saddleGradOp gx gy (yTilde t)⟫_ℝ) := by
  intro θHat
  have hw_sum : ∑ _t ∈ Finset.range (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ = 1 := by
    simp [Nat.cast_add_one_ne_zero]
  have hjen1 : f θHat.fst w.snd ≤ ∑ t ∈ Finset.range (k + 1),
      ((k + 1 : ℕ) : ℝ)⁻¹ * f ((1 / 2 : ℝ) • (y t + yTilde t)).fst w.snd := by
    rw [Optimization.ergodicAvg_prod_fst, Optimization.ergodicAvg_def, Finset.smul_sum]
    exact (hconv w.snd).map_sum_le (fun _ _ ↦ by positivity) hw_sum fun _ _ ↦ mem_univ _
  have hjen2 : ∑ t ∈ Finset.range (k + 1),
      ((k + 1 : ℕ) : ℝ)⁻¹ * f w.fst ((1 / 2 : ℝ) • (y t + yTilde t)).snd ≤ f w.fst θHat.snd := by
    rw [Optimization.ergodicAvg_prod_snd, Optimization.ergodicAvg_def, Finset.smul_sum]
    exact (hconc w.fst).le_map_sum (fun _ _ ↦ by positivity) hw_sum fun _ _ ↦ mem_univ _
  have hmid : ∀ t : ℕ, f ((1 / 2 : ℝ) • (y t + yTilde t)).fst w.snd -
      f w.fst ((1 / 2 : ℝ) • (y t + yTilde t)).snd ≤ (1 / 2 : ℝ) *
      (⟪y t - w, Optimization.saddleGradOp gx gy (y t)⟫_ℝ +
        ⟪yTilde t - w, Optimization.saddleGradOp gx gy (yTilde t)⟫_ℝ) := fun t ↦ by
    have sg : ∀ z : WithLp 2 (E₁ × E₂), f z.fst w.snd - f w.fst z.snd ≤
        ⟪z - w, Optimization.saddleGradOp gx gy z⟫_ℝ := fun z ↦
      Optimization.saddle_gap_le_inner_saddleGradOp (X := Set.univ) (Y := Set.univ)
        ⟨mem_univ _, mem_univ _⟩ ⟨mem_univ _, mem_univ _⟩ (hconv z.snd) (hconc z.fst)
        (hdx z.fst z.snd) (hdy z.fst z.snd) (w := w)
    have hc1 := (hconv w.snd).2 (mem_univ (y t).fst) (mem_univ (yTilde t).fst)
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hc2 := (hconc w.fst).2 (mem_univ (y t).snd) (mem_univ (yTilde t).snd)
      (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hg1 := sg (y t); have hg2 := sg (yTilde t)
    simp only [WithLp.smul_fst, WithLp.add_fst, WithLp.smul_snd, WithLp.add_snd, smul_add,
      smul_eq_mul] at *; linarith
  have hsum : ∑ t ∈ Finset.range (k + 1), ((k + 1 : ℕ) : ℝ)⁻¹ *
      (f ((1 / 2 : ℝ) • (y t + yTilde t)).fst w.snd -
        f w.fst ((1 / 2 : ℝ) • (y t + yTilde t)).snd) ≤ (2 * ((k : ℝ) + 1))⁻¹ *
      ∑ t ∈ Finset.range (k + 1), (⟪y t - w, Optimization.saddleGradOp gx gy (y t)⟫_ℝ +
        ⟪yTilde t - w, Optimization.saddleGradOp gx gy (yTilde t)⟫_ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ (mul_le_mul_of_nonneg_left
      (hmid t) (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹)).trans_eq ?_
    push_cast; rw [← mul_assoc, one_div, ← mul_inv, mul_comm ((k : ℝ) + 1) 2]
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum; linarith

private lemma intervalIntegral_poly4_zero_one (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    ∫ s in (0 : ℝ)..1, (a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4) =
      a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 := by
  let G : ℝ → ℝ := fun s ↦
    a₀ * s + a₁ / 2 * s ^ 2 + a₂ / 3 * s ^ 3 + a₃ / 4 * s ^ 4 + a₄ / 5 * s ^ 5
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4) s := fun s _ ↦ by
    convert ((((hasDerivAt_id s).const_mul a₀).add ((hasDerivAt_pow 2 s).const_mul (a₁ / 2))).add
      ((hasDerivAt_pow 3 s).const_mul (a₂ / 3))).add (((hasDerivAt_pow 4 s).const_mul
      (a₃ / 4)).add ((hasDerivAt_pow 5 s).const_mul (a₄ / 5))) using 1
    · ext y; simp only [Pi.add_apply, id_eq, G]; ring
    · ring
  have hcont : Continuous fun s : ℝ ↦
      a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3 + a₄ * s ^ 4 :=
    (((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_pow 3))).add (continuous_const.mul (continuous_pow 4))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [G]; ring

private def pickFin (n : ℕ) (p : (Fin n → ℝ) × ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then p.1 ⟨j, hj⟩ else if j = n then p.2 else 0

private lemma pickFin_continuous {n : ℕ} (j : ℕ) :
    Continuous (fun p : (Fin n → ℝ) × ℝ ↦ pickFin n p j) := by
  by_cases hj : j < n
  · simp only [pickFin, hj, ↓reduceDIte]; exact (continuous_apply _).comp continuous_fst
  · simp only [pickFin, hj, ↓reduceDIte]
    by_cases heq : j = n <;> simp only [heq, ↓reduceIte]
    · exact continuous_snd
    · exact continuous_const

private def seqFin (n : ℕ) (c : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then c ⟨j, hj⟩ else 0

private lemma seqFin_continuous {n : ℕ} (j : ℕ) : Continuous (fun c ↦ seqFin n c j) := by
  by_cases hj : j < n <;> simp [seqFin, hj, continuous_apply, continuous_const]

private lemma telescope_expectation_rate {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E]
    {θ : ℕ → Ω → E} {θ₀ w : E} (hθ0 : ∀ ω, θ 0 ω = θ₀)
    {g : ℕ → ℝ} {η err : ℝ} (hη : 0 < η) (k : ℕ)
    (hstep : ∀ t,
      2 * η * g t ≤ ∫ ω, ‖θ t ω - w‖ ^ 2 ∂P - ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P + err) :
    ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k + 1), g t ≤
      ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) + err / (2 * η) := by
  have hsum : 2 * η * ∑ t ∈ Finset.range (k + 1), g t ≤ ‖θ₀ - w‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * err := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (k + 1)) ↦ hstep t
    have htel := Finset.sum_range_sub' (fun t ↦ ∫ ω, ‖θ t ω - w‖ ^ 2 ∂P) (k + 1)
    have h0 : ∫ ω, ‖θ 0 ω - w‖ ^ 2 ∂P = ‖θ₀ - w‖ ^ 2 := by simp [hθ0, integral_const]
    have hnn : 0 ≤ ∫ ω, ‖θ (k + 1) ω - w‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Finset.mul_sum]; simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h1; linarith
  have hdiv : ∑ t ∈ Finset.range (k + 1), g t ≤ (‖θ₀ - w‖ ^ 2 + ((k : ℝ) + 1) * err) / (2 * η) :=
    (le_div_iff₀ (mul_pos two_pos hη)).mpr (by push_cast at hsum; linarith)
  refine (mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹)).trans_eq
    (by push_cast; field_simp)

end SharedDetSaddleHelpers

section DeterministicGames

private lemma rampageSeq_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (η : ℝ) {u₁ u₂ : ℕ → ℝ} (θ₀ : E) (t : ℕ) (h : ∀ j < t, u₁ j = u₂ j) :
    rampageSeq F (fun _ ↦ η) u₁ θ₀ t = rampageSeq F (fun _ ↦ η) u₂ θ₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [rampageSeq_succ]
    rw [ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h t (Nat.lt_succ_self t)]

private lemma rampageSeq_continuous_of_continuous {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace α]
    {F : E → E} (hF : Continuous F) (η : ℝ) {u : α → ℕ → ℝ}
    (hu : ∀ j, Continuous (fun a ↦ u a j)) (θ₀ : E) (t : ℕ) :
    Continuous (fun a ↦ rampageSeq F (fun _ ↦ η) (u a) θ₀ t) := by
  induction t with
  | zero => simp only [rampageSeq_zero]; exact continuous_const
  | succ t ih =>
    simp only [rampageSeq_succ, rampageStep_apply]
    exact ih.sub ((hF.comp (ih.sub (((hu t).const_mul (2 * η)).smul (hF.comp ih)))).const_smul η)

private lemma rampage_one_step_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {L : ℝ} (hF : IsLipschitzOp L F) (η s : ℝ) (θ w : E) :
    ‖rampageStep F η s θ - w‖ ^ 2 +
        2 * η * ⟪rampageMid F η s θ - w, F (rampageMid F η s θ)⟫_ℝ - ‖θ - w‖ ^ 2 ≤
      η ^ 2 * (8 * η ^ 2 * L ^ 2 * s ^ 2 + 2 * (1 - 2 * s) ^ 2 - 4 * s ^ 2) * ‖F θ‖ ^ 2 := by
  let y := rampageMid F η s θ
  have hnorm_sq : ‖rampageStep F η s θ - w‖ ^ 2 =
      ‖θ - w‖ ^ 2 - 2 * η * ⟪F y, θ - w⟫_ℝ + η ^ 2 * ‖F y‖ ^ 2 := by
    rw [show rampageStep F η s θ - w = (θ - w) - η • F y by
        simp only [rampageStep_apply, y, rampageMid_apply]; abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm (θ - w) (F y)]; ring
  have hsplit : ⟪F y, θ - w⟫_ℝ = ⟪y - w, F y⟫_ℝ + 2 * η * s * ⟪F y, F θ⟫_ℝ := by
    rw [show θ - w = (y - w) + (2 * η * s) • F θ by simp only [y, rampageMid_apply]; abel,
      inner_add_right, inner_smul_right, real_inner_comm (F y) (y - w)]
  have hEt : ‖rampageStep F η s θ - w‖ ^ 2 + 2 * η * ⟪y - w, F y⟫_ℝ - ‖θ - w‖ ^ 2 =
      η ^ 2 * ‖F y - (2 * s) • F θ‖ ^ 2 - 4 * η ^ 2 * s ^ 2 * ‖F θ‖ ^ 2 := by
    rw [hnorm_sq, hsplit, norm_sub_sq_real (F y), real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have h2ab : ‖F y - (2 * s) • F θ‖ ^ 2 ≤
      2 * ‖F y - F θ‖ ^ 2 + 2 * (1 - 2 * s) ^ 2 * ‖F θ‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F y - F θ) ((1 - 2 * s) • F θ)) 2
    rw [show (F y - F θ) + (1 - 2 * s) • F θ = F y - (2 * s) • F θ by rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs] at hsq
    nlinarith [sq_nonneg (‖F y - F θ‖ - |1 - 2 * s| * ‖F θ‖), sq_abs (1 - 2 * s)]
  have hlip : ‖F y - F θ‖ ^ 2 ≤ 4 * η ^ 2 * L ^ 2 * s ^ 2 * ‖F θ‖ ^ 2 := by
    have hL := pow_le_pow_left₀ (norm_nonneg _) (hF.norm_sub_le y θ) 2
    rw [show y - θ = -(2 * η * s) • F θ by simp only [y, rampageMid_apply]; module, norm_smul,
      Real.norm_eq_abs, abs_neg, mul_pow, mul_pow, sq_abs] at hL; linarith
  rw [hEt]; nlinarith [sq_nonneg η]

/-- `O(1 / k)` expected ergodic saddle-gap convergence for RAMPAGE on smooth convex-concave
games with `L`-Lipschitz saddle gradient operator and constant step size `0 < η ≤ 1 / (2 * L)`. -/
theorem ergodic_esrmp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    {L η : ℝ} (hF : IsLipschitzOp L (Optimization.saddleGradOp gx gy))
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / (2 * L))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (θ₀ w : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    let F := Optimization.saddleGradOp gx gy
    let θ := fun t ω ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    let y := fun t ω ↦ rampageMid F η (u t ω) (θ t ω)
    let yBar := fun ω ↦ Optimization.ergodicAvg (fun t ↦ y t ω) (k + 1)
    Integrable (fun ω ↦ f (yBar ω).fst w.snd - f w.fst (yBar ω).snd) P ∧
      ∫ ω, (f (yBar ω).fst w.snd - f w.fst (yBar ω).snd) ∂P ≤
        ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) := by
  intro F θ y yBar
  have hF_cont := hF.continuous
  have hseq_cont : ∀ t m, Continuous (fun p : (Fin t → ℝ) × ℝ ↦
      rampageSeq F (fun _ ↦ η) (pickFin t p) θ₀ m) := fun t m ↦
    rampageSeq_continuous_of_continuous hF_cont η pickFin_continuous θ₀ m
  have hgap_int : Integrable (fun ω ↦ f (yBar ω).fst w.snd - f w.fst (yBar ω).snd) P := by
    let Φ : (Fin k → ℝ) × ℝ → WithLp 2 (E₁ × E₂) := fun p ↦ Optimization.ergodicAvg
      (fun t ↦ rampageMid F η (pickFin k p t) (rampageSeq F (fun _ ↦ η) (pickFin k p) θ₀ t))
      (k + 1)
    have hΦ_cont : Continuous Φ := by
      simp only [Φ, Optimization.ergodicAvg_def]
      refine (continuous_finsetSum _ fun t _ ↦ ?_).const_smul ((k + 1 : ℕ) : ℝ)⁻¹
      exact (hseq_cont k t).sub (((pickFin_continuous t).const_mul (2 * η)).smul
        (hF_cont.comp (hseq_cont k t)))
    refine (integral_comp_finPrefix_step hindep hlaw k
      ((continuous_saddle_gap hdx hdy w).comp hΦ_cont)).1.congr (ae_of_all P fun ω ↦ ?_)
    have heq : Φ (fun i : Fin k ↦ u i.1 ω, u k ω) = yBar ω := by
      simp only [Φ, yBar, Optimization.ergodicAvg_def]; congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hpick : ∀ j ≤ k, pickFin k (fun i : Fin k ↦ u i.1 ω, u k ω) j = u j ω := fun j hj ↦ by
        by_cases hjk : j < k <;>
          [simp [pickFin, hjk]; simp [pickFin, le_antisymm hj (not_lt.mp hjk)]]
      rw [hpick t htk, rampageSeq_congr F η θ₀ t fun j hj ↦ hpick j (hj.le.trans htk)]
    dsimp only [Function.comp_def]; rw [heq]
  have hstep_int : ∀ t : ℕ, Integrable (fun ω ↦ ‖θ t ω - w‖ ^ 2) P ∧
      Integrable (fun ω ↦ ⟪y t ω - w, F (y t ω)⟫_ℝ) P ∧
      2 * η * ∫ ω, ⟪y t ω - w, F (y t ω)⟫_ℝ ∂P ≤
        ∫ ω, ‖θ t ω - w‖ ^ 2 ∂P - ∫ ω, ‖θ (t + 1) ω - w‖ ^ 2 ∂P := fun t ↦ by
    let θ_d : (Fin t → ℝ) × ℝ → WithLp 2 (E₁ × E₂) :=
      fun p ↦ rampageSeq F (fun _ ↦ η) (pickFin t p) θ₀ t
    let y_d : (Fin t → ℝ) × ℝ → WithLp 2 (E₁ × E₂) := fun p ↦ rampageMid F η p.2 (θ_d p)
    let θ1_d : (Fin t → ℝ) × ℝ → WithLp 2 (E₁ × E₂) := fun p ↦ rampageStep F η p.2 (θ_d p)
    have hθ_c : Continuous θ_d := hseq_cont t t
    have hy_c : Continuous y_d :=
      hθ_c.sub ((continuous_snd.const_mul (2 * η)).smul (hF_cont.comp hθ_c))
    have hθ1_c : Continuous θ1_d := hθ_c.sub ((hF_cont.comp hy_c).const_smul η)
    have hΦp : Continuous (fun p ↦ ‖θ_d p - w‖ ^ 2) := (hθ_c.sub continuous_const).norm.pow 2
    have hΦn : Continuous (fun p ↦ ‖θ1_d p - w‖ ^ 2) := (hθ1_c.sub continuous_const).norm.pow 2
    have hΦi : Continuous (fun p ↦ ⟪y_d p - w, F (y_d p)⟫_ℝ) :=
      (hy_c.sub continuous_const).inner (hF_cont.comp hy_c)
    have hagree : ∀ ω, θ_d (fun i : Fin t ↦ u i.1 ω, u t ω) = θ t ω := fun ω ↦
      rampageSeq_congr F η θ₀ t fun j hj ↦ by simp [pickFin, hj]
    have hp : Integrable (fun ω ↦ ‖θ t ω - w‖ ^ 2) P :=
      (integral_comp_finPrefix_step hindep hlaw t hΦp).1.congr
        (ae_of_all P fun ω ↦ by dsimp only; rw [hagree ω])
    have hn : Integrable (fun ω ↦ ‖θ (t + 1) ω - w‖ ^ 2) P :=
      (integral_comp_finPrefix_step hindep hlaw t hΦn).1.congr
        (ae_of_all P fun ω ↦ by dsimp only [θ1_d]; rw [hagree ω]; rfl)
    have hi : Integrable (fun ω ↦ ⟪y t ω - w, F (y t ω)⟫_ℝ) P :=
      (integral_comp_finPrefix_step hindep hlaw t hΦi).1.congr
        (ae_of_all P fun ω ↦ by dsimp only [y_d]; rw [hagree ω])
    have hconst : ∀ (v : Fin t → ℝ) (s : ℝ), θ_d (v, s) = θ_d (v, 0) :=
      fun v s ↦ rampageSeq_congr F η θ₀ t fun j hj ↦ by simp [pickFin, hj]
    have hΦd : Continuous (fun p ↦
        ‖θ1_d p - w‖ ^ 2 + 2 * η * ⟪y_d p - w, F (y_d p)⟫_ℝ - ‖θ_d p - w‖ ^ 2) :=
      (hΦn.add (hΦi.const_mul (2 * η))).sub hΦp
    have h_inner_np : ∀ v : Fin t → ℝ, ∫ s in (0 : ℝ)..1, (‖θ1_d (v, s) - w‖ ^ 2 +
        2 * η * ⟪y_d (v, s) - w, F (y_d (v, s))⟫_ℝ - ‖θ_d (v, s) - w‖ ^ 2) ≤ 0 := fun v ↦ by
      let θv := θ_d (v, 0)
      have hc1 : Continuous (fun s : ℝ ↦ ‖θ1_d (v, s) - w‖ ^ 2 +
          2 * η * ⟪y_d (v, s) - w, F (y_d (v, s))⟫_ℝ - ‖θ_d (v, s) - w‖ ^ 2) :=
        hΦd.comp ((continuous_const : Continuous fun _ : ℝ ↦ v).prodMk continuous_id)
      have hc2 : Continuous (fun s : ℝ ↦ η ^ 2 *
          (8 * η ^ 2 * L ^ 2 * s ^ 2 + 2 * (1 - 2 * s) ^ 2 - 4 * s ^ 2) * ‖F θv‖ ^ 2) :=
        (continuous_const.mul (((continuous_const.mul (continuous_pow 2)).add
          (continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).pow
            2))).sub (continuous_const.mul (continuous_pow 2)))).mul continuous_const
      have hmono := intervalIntegral.integral_mono_on zero_le_one
        (hc1.intervalIntegrable (μ := volume) 0 1) (hc2.intervalIntegrable (μ := volume) 0 1)
        fun s _ ↦ by simpa only [θ1_d, y_d, hconst v s] using rampage_one_step_bound hF η s θv w
      have hint_rhs : ∫ s in (0 : ℝ)..1, η ^ 2 * (8 * η ^ 2 * L ^ 2 * s ^ 2 + 2 * (1 - 2 * s) ^ 2 -
          4 * s ^ 2) * ‖F θv‖ ^ 2 = 2 / 3 * η ^ 2 * (4 * η ^ 2 * L ^ 2 - 1) * ‖F θv‖ ^ 2 := by
        simp_rw [show ∀ s : ℝ, η ^ 2 * (8 * η ^ 2 * L ^ 2 * s ^ 2 + 2 * (1 - 2 * s) ^ 2 -
            4 * s ^ 2) * ‖F θv‖ ^ 2 = (2 * η ^ 2 * ‖F θv‖ ^ 2) + (-8 * η ^ 2 * ‖F θv‖ ^ 2) * s +
            ((8 * η ^ 4 * L ^ 2 + 4 * η ^ 2) * ‖F θv‖ ^ 2) * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4
          from fun s ↦ by ring]
        rw [intervalIntegral_poly4_zero_one]; ring
      have hc_np : 4 * η ^ 2 * L ^ 2 - 1 ≤ 0 := by
        have h1 : η * (2 * L) ≤ 1 := (le_div_iff₀ (mul_pos two_pos hF.pos)).mp hη_le
        nlinarith [mul_nonneg hη_pos.le hF.pos.le]
      exact hmono.trans (hint_rhs.le.trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc_np) (sq_nonneg _)))
    have hdiff_np : ∫ ω, (‖θ (t + 1) ω - w‖ ^ 2 + 2 * η * ⟪y t ω - w, F (y t ω)⟫_ℝ -
        ‖θ t ω - w‖ ^ 2) ∂P ≤ 0 := by
      have heq_all : (fun ω ↦ ‖θ (t + 1) ω - w‖ ^ 2 + 2 * η * ⟪y t ω - w, F (y t ω)⟫_ℝ -
          ‖θ t ω - w‖ ^ 2) = fun ω ↦ ‖θ1_d (fun i : Fin t ↦ u i.1 ω, u t ω) - w‖ ^ 2 +
          2 * η * ⟪y_d (fun i : Fin t ↦ u i.1 ω, u t ω) - w,
            F (y_d (fun i : Fin t ↦ u i.1 ω, u t ω))⟫_ℝ -
          ‖θ_d (fun i : Fin t ↦ u i.1 ω, u t ω) - w‖ ^ 2 :=
        funext fun ω ↦ by dsimp only [θ1_d, y_d]; rw [hagree ω]; rfl
      rw [heq_all, (integral_comp_finPrefix_step hindep hlaw t hΦd).2.2]
      exact integral_nonpos fun ω ↦ h_inner_np (fun i : Fin t ↦ u i.1 ω)
    have hadd : Integrable (fun ω ↦ ‖θ (t + 1) ω - w‖ ^ 2 + 2 * η * ⟪y t ω - w, F (y t ω)⟫_ℝ) P :=
      hn.add (hi.const_mul (2 * η))
    rw [integral_sub hadd hp, integral_add hn (hi.const_mul (2 * η)), integral_const_mul]
      at hdiff_np
    exact ⟨hp, hi, by linarith⟩
  have hpoint : ∀ ω, f (yBar ω).fst w.snd - f w.fst (yBar ω).snd ≤
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ⟪y t ω - w, F (y t ω)⟫_ℝ := fun ω ↦
    Optimization.saddle_gap_ergodicAvg_le (X := Set.univ) (Y := Set.univ)
      (fun y _ ↦ hconv y) (fun x _ ↦ hconc x) (fun x _ y _ ↦ hdx x y) (fun x _ y _ ↦ hdy x y)
      (Nat.succ_pos k) (fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩) ⟨mem_univ _, mem_univ _⟩
  have hint_sum := (integrable_finsetSum (Finset.range (k + 1)) fun t _ ↦
    (hstep_int t).2.1).const_mul ((k + 1 : ℕ) : ℝ)⁻¹
  have hint_mono : ∫ ω, (f (yBar ω).fst w.snd - f w.fst (yBar ω).snd) ∂P ≤
      ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range (k + 1), ∫ ω, ⟪y t ω - w, F (y t ω)⟫_ℝ ∂P := by
    refine (integral_mono hgap_int hint_sum hpoint).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum (Finset.range (k + 1)) fun t _ ↦ (hstep_int t).2.1]
  have htel := telescope_expectation_rate (θ := θ) (θ₀ := θ₀) (w := w)
    (g := fun t ↦ ∫ ω, ⟪y t ω - w, F (y t ω)⟫_ℝ ∂P) (err := 0) (fun _ ↦ rfl) hη_pos k
    (fun t ↦ by simpa only [add_zero] using (hstep_int t).2.2)
  exact ⟨hgap_int, hint_mono.trans (by simpa only [zero_div, add_zero] using htel)⟩

private lemma rampagePlus_one_step_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {L η : ℝ} (hF : IsLipschitzOp L F) (hη_pos : 0 < η)
    (hη_le : η ≤ (Real.sqrt 3 - 1) / (2 * L)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (θ w : E) :
    let y := rampageMid F η u θ
    let yTilde := rampagePlusAntiMid F η u θ
    ‖rampagePlusStep F η u θ - w‖ ^ 2 + η * (⟪y - w, F y⟫_ℝ + ⟪yTilde - w, F yTilde⟫_ℝ) ≤
      ‖θ - w‖ ^ 2 := by
  intro y yTilde; let Fbar := rampagePlusField F η u θ; let yBar : E := (1 / 2 : ℝ) • (y + yTilde)
  have hnorm_sq : ‖rampagePlusStep F η u θ - w‖ ^ 2 =
      ‖θ - w‖ ^ 2 - 2 * η * ⟪Fbar, θ - w⟫_ℝ + η ^ 2 * ‖Fbar‖ ^ 2 := by
    rw [show rampagePlusStep F η u θ - w = (θ - w) - η • Fbar by
        simp only [rampagePlusStep_apply, Fbar]; abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_comm (θ - w) Fbar]; ring
  have hinner_split : -2 * η * ⟪Fbar, θ - w⟫_ℝ =
      -2 * η * ⟪Fbar, yBar - w⟫_ℝ - 2 * η ^ 2 * ⟪Fbar, F θ⟫_ℝ := by
    have hyBar : yBar = θ - η • F θ := by
      simp only [yBar, y, yTilde, rampagePlusAntiMid_apply, rampageMid_apply]; module
    rw [show θ - w = (yBar - w) + η • F θ by rw [hyBar]; abel, inner_add_right,
      inner_smul_right]; ring
  have hinner_id : -2 * η * ⟪Fbar, yBar - w⟫_ℝ =
      -η * ⟪y - w, F y⟫_ℝ - η * ⟪yTilde - w, F yTilde⟫_ℝ +
        (η / 2) * ⟪F y - F yTilde, y - yTilde⟫_ℝ := by
    have hyBw : yBar - w = (1 / 2 : ℝ) • ((y - w) + (yTilde - w)) := by simp only [yBar]; module
    rw [show Fbar = (1 / 2 : ℝ) • (F y + F yTilde) from rfl, hyBw, real_inner_smul_left,
      real_inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (y - w) (F y), real_inner_comm (yTilde - w) (F yTilde)]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm y (F y), real_inner_comm w (F y), real_inner_comm yTilde (F yTilde),
      real_inner_comm w (F yTilde)]; ring
  have hrem : -2 * η ^ 2 * ⟪Fbar, F θ⟫_ℝ + η ^ 2 * ‖Fbar‖ ^ 2 =
      η ^ 2 * ‖Fbar - F θ‖ ^ 2 - η ^ 2 * ‖F θ‖ ^ 2 := by rw [norm_sub_sq_real]; ring
  have hFbar_bd : η ^ 2 * ‖Fbar - F θ‖ ^ 2 ≤
      2 * η ^ 4 * L ^ 2 * (u ^ 2 + (1 - u) ^ 2) * ‖F θ‖ ^ 2 := by
    have htri : ‖Fbar - F θ‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖F y - F θ‖ ^ 2 + (1 / 2 : ℝ) * ‖F yTilde - F θ‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F y - F θ) (F yTilde - F θ)) 2
      rw [show (F y - F θ) + (F yTilde - F θ) = (2 : ℝ) • (Fbar - F θ) by
        simp only [Fbar, rampagePlusField_apply]; module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg zero_le_two] at hsq
      nlinarith [sq_nonneg (‖F y - F θ‖ - ‖F yTilde - F θ‖)]
    have hlip : ∀ c : ℝ, ‖F (θ - (2 * η * c) • F θ) - F θ‖ ^ 2 ≤
        4 * η ^ 2 * L ^ 2 * c ^ 2 * ‖F θ‖ ^ 2 := fun c ↦ by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hF.norm_sub_le (θ - (2 * η * c) • F θ) θ) 2
      rw [show (θ - (2 * η * c) • F θ) - θ = -(2 * η * c) • F θ by module, norm_smul,
        Real.norm_eq_abs, abs_neg, mul_pow, mul_pow, sq_abs] at h1; linarith
    have hy_lip : ‖F y - F θ‖ ^ 2 ≤ 4 * η ^ 2 * L ^ 2 * u ^ 2 * ‖F θ‖ ^ 2 := by
      simpa only [y, rampageMid_apply] using hlip u
    have hyT_lip : ‖F yTilde - F θ‖ ^ 2 ≤ 4 * η ^ 2 * L ^ 2 * (1 - u) ^ 2 * ‖F θ‖ ^ 2 := by
      simpa only [yTilde, rampagePlusAntiMid_apply, rampageMid_apply] using hlip (1 - u)
    refine (mul_le_mul_of_nonneg_left (htri.trans (add_le_add
      (mul_le_mul_of_nonneg_left hy_lip (by positivity))
      (mul_le_mul_of_nonneg_left hyT_lip (by positivity)))) (sq_nonneg η)).trans_eq (by ring)
  have hcross : (η / 2) * ⟪F y - F yTilde, y - yTilde⟫_ℝ ≤
      2 * η ^ 3 * L * (2 * u - 1) ^ 2 * ‖F θ‖ ^ 2 := by
    have hnorm : ‖y - yTilde‖ ^ 2 = 4 * η ^ 2 * (2 * u - 1) ^ 2 * ‖F θ‖ ^ 2 := by
      rw [show y - yTilde = (2 * η * (1 - 2 * u)) • F θ by
          simp only [y, yTilde, rampagePlusAntiMid_apply, rampageMid_apply]; module,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hcs := (real_inner_le_norm (F y - F yTilde) (y - yTilde)).trans
      (mul_le_mul_of_nonneg_right (hF.norm_sub_le y yTilde) (norm_nonneg _))
    rw [show L * ‖y - yTilde‖ * ‖y - yTilde‖ = L * ‖y - yTilde‖ ^ 2 by ring, hnorm] at hcs
    nlinarith [hη_pos]
  have hcoeff :
      -1 + 2 * η ^ 2 * L ^ 2 * (u ^ 2 + (1 - u) ^ 2) + 2 * η * L * (2 * u - 1) ^ 2 ≤ 0 := by
    have h1 : η * (2 * L) ≤ Real.sqrt 3 - 1 := (le_div_iff₀ (mul_pos two_pos hF.pos)).mp hη_le
    have hsq := pow_le_pow_left₀ (by linarith [mul_nonneg hη_pos.le hF.pos.le])
      (by linarith : 2 * (η * L) + 1 ≤ Real.sqrt 3) 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    nlinarith [sq_nonneg η, sq_nonneg L, mul_nonneg hη_pos.le hF.pos.le,
      show u ^ 2 + (1 - u) ^ 2 ≤ 1 by nlinarith [hu.1, hu.2],
      show (2 * u - 1) ^ 2 ≤ 1 by nlinarith [hu.1, hu.2]]
  have hrhs := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg η) hcoeff)
    (sq_nonneg ‖F θ‖)
  linarith [hnorm_sq, hinner_split, hinner_id, hrem, hFbar_bd, hcross]

/-- Purely deterministic `O(1 / k)` ergodic saddle-gap convergence for RAMPAGE+ on smooth
convex-concave games with `L`-Lipschitz saddle gradient operator, `u t ∈ [0, 1]`, and constant
step size `0 < η ≤ (√3 - 1) / (2 * L)`. -/
theorem ergodic_esramp {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    {L η : ℝ} (hF : IsLipschitzOp L (Optimization.saddleGradOp gx gy))
    (hη_pos : 0 < η) (hη_le : η ≤ (Real.sqrt 3 - 1) / (2 * L))
    {u : ℕ → ℝ} (hu : ∀ t, u t ∈ Set.Icc (0 : ℝ) 1)
    (θ₀ w : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    let F := Optimization.saddleGradOp gx gy
    let θ := rampagePlusSeq F (fun _ ↦ η) u θ₀
    let y := fun t ↦ rampageMid F η (u t) (θ t)
    let yTilde := fun t ↦ rampagePlusAntiMid F η (u t) (θ t)
    let θHat := Optimization.ergodicAvg (fun t ↦ (1 / 2 : ℝ) • (y t + yTilde t)) (k + 1)
    f θHat.fst w.snd - f w.fst θHat.snd ≤ ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) := by
  intro F θ y yTilde _
  have h1 : η * ∑ t ∈ Finset.range (k + 1),
      (⟪y t - w, F (y t)⟫_ℝ + ⟪yTilde t - w, F (yTilde t)⟫_ℝ) ≤
      ∑ t ∈ Finset.range (k + 1), (‖θ t - w‖ ^ 2 - ‖θ (t + 1) - w‖ ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    have hb := rampagePlus_one_step_bound hF hη_pos hη_le (hu t) (θ t) w
    dsimp only at hb
    change ‖rampagePlusStep F η (u t) (θ t) - w‖ ^ 2 +
        η * (⟪y t - w, F (y t)⟫_ℝ + ⟪yTilde t - w, F (yTilde t)⟫_ℝ) ≤ ‖θ t - w‖ ^ 2 at hb
    rw [show θ (t + 1) = rampagePlusStep F η (u t) (θ t) from rfl]; linarith
  have htel := Finset.sum_range_sub' (fun t ↦ ‖θ t - w‖ ^ 2) (k + 1)
  have hdiv : ∑ t ∈ Finset.range (k + 1),
      (⟪y t - w, F (y t)⟫_ℝ + ⟪yTilde t - w, F (yTilde t)⟫_ℝ) ≤ ‖θ₀ - w‖ ^ 2 / η :=
    (le_div_iff₀ hη_pos).mpr (by
      rw [show θ 0 = θ₀ from rfl] at htel; linarith [sq_nonneg ‖θ (k + 1) - w‖])
  refine (saddle_gap_ergodicAvg_mid_le hconv hconc hdx hdy y yTilde w k).trans
    ((mul_le_mul_of_nonneg_left hdiv
      (by positivity : (0 : ℝ) ≤ (2 * ((k : ℝ) + 1))⁻¹)).trans_eq (by field_simp))

private lemma rampagePlusSeq_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (η : ℝ) {u₁ u₂ : ℕ → ℝ} (θ₀ : E) (t : ℕ) (h : ∀ j < t, u₁ j = u₂ j) :
    rampagePlusSeq F (fun _ ↦ η) u₁ θ₀ t = rampagePlusSeq F (fun _ ↦ η) u₂ θ₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [rampagePlusSeq_succ]
    rw [ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h t (Nat.lt_succ_self t)]

private lemma rampagePlusSeq_continuous_of_continuous {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace α]
    {F : E → E} (hF : Continuous F) (η : ℝ) {u : α → ℕ → ℝ}
    (hu : ∀ j, Continuous (fun a ↦ u a j)) (θ₀ : E) (t : ℕ) :
    Continuous (fun a ↦ rampagePlusSeq F (fun _ ↦ η) (u a) θ₀ t) := by
  induction t with
  | zero => simp only [rampagePlusSeq_zero]; exact continuous_const
  | succ t ih =>
    simp only [rampagePlusSeq_succ, rampagePlusStep_apply, rampagePlusField_apply,
      rampagePlusAntiMid_apply, rampageMid_apply]
    have h1 := ih.sub (((hu t).const_mul (2 * η)).smul (hF.comp ih))
    have h2 := ih.sub ((((continuous_const : Continuous fun _ : α ↦ (1 : ℝ)).sub (hu t)).const_mul
      (2 * η)).smul (hF.comp ih))
    exact ih.sub ((((hF.comp h1).add (hF.comp h2)).const_smul (1 / 2 : ℝ)).const_smul η)

/-- Probability-space specialization of `ergodic_esramp`: when each `u i` has law
`TauCeti.Probability.uniformMeasure 0 1`, the deterministic ergodic saddle-gap bound holds
almost surely and in expectation without requiring independence. -/
theorem ergodic_esramp_hasLaw {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    (hdx : ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x y, HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    {L η : ℝ} (hF : IsLipschitzOp L (Optimization.saddleGradOp gx gy))
    (hη_pos : 0 < η) (hη_le : η ≤ (Real.sqrt 3 - 1) / (2 * L))
    {u : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (θ₀ w : WithLp 2 (E₁ × E₂)) (k : ℕ) :
    let F := Optimization.saddleGradOp gx gy
    let θ := fun t ω ↦ rampagePlusSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    let y := fun t ω ↦ rampageMid F η (u t ω) (θ t ω)
    let yTilde := fun t ω ↦ rampagePlusAntiMid F η (u t ω) (θ t ω)
    let θHat := fun ω ↦ Optimization.ergodicAvg (fun t ↦ (1 / 2 : ℝ) • (y t ω + yTilde t ω)) (k + 1)
    (∀ᵐ ω ∂P, f (θHat ω).fst w.snd - f w.fst (θHat ω).snd ≤
        ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1))) ∧
      Integrable (fun ω ↦ f (θHat ω).fst w.snd - f w.fst (θHat ω).snd) P ∧
      ∫ ω, (f (θHat ω).fst w.snd - f w.fst (θHat ω).snd) ∂P ≤
        ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) := by
  intro F θ y yTilde θHat
  have hae_bd : ∀ᵐ ω ∂P,
      f (θHat ω).fst w.snd - f w.fst (θHat ω).snd ≤ ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) :=
    (ae_all_iff.mpr fun t ↦ ae_mem_Icc_of_hasLaw_uniformMeasure (hlaw t)).mono fun _ hω ↦
      ergodic_esramp hconv hconc hdx hdy hF hη_pos hη_le hω θ₀ w k
  let v : ℕ → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (u i)
  have hae_eq : ∀ i, u i =ᵐ[P] v i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  let mid : (Fin (k + 1) → ℝ) → ℕ → WithLp 2 (E₁ × E₂) := fun c t ↦
    let θc := rampagePlusSeq F (fun _ ↦ η) (seqFin (k + 1) c) θ₀ t
    (1 / 2 : ℝ) • (rampageMid F η (seqFin (k + 1) c t) θc +
      rampagePlusAntiMid F η (seqFin (k + 1) c t) θc)
  let Φ : (Fin (k + 1) → ℝ) → ℝ := fun c ↦
    let θHc := Optimization.ergodicAvg (mid c) (k + 1)
    f θHc.fst w.snd - f w.fst θHc.snd
  have hΦ_cont : Continuous Φ := by
    have hθ_c := fun t ↦ rampagePlusSeq_continuous_of_continuous hF.continuous η
      (fun j ↦ seqFin_continuous (n := k + 1) j) θ₀ t
    refine (continuous_saddle_gap hdx hdy w).comp ?_
    simp only [Optimization.ergodicAvg_def, mid]
    refine (continuous_finsetSum _ fun t _ ↦ ?_).const_smul ((k + 1 : ℕ) : ℝ)⁻¹
    have ht_u := seqFin_continuous (n := k + 1) t
    exact (((hθ_c t).sub ((ht_u.const_mul (2 * η)).smul (hF.continuous.comp (hθ_c t)))).add
      ((hθ_c t).sub ((((continuous_const : Continuous fun _ : Fin (k + 1) → ℝ ↦ (1 : ℝ)).sub
        ht_u).const_mul (2 * η)).smul (hF.continuous.comp (hθ_c t))))).const_smul (1 / 2 : ℝ)
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ : Fin (k + 1) ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hΦ_cont.norm.continuousOn
  let X : Ω → (Fin (k + 1) → ℝ) := fun ω i ↦ v i.1 ω
  have hX_meas : Measurable X := measurable_pi_iff.mpr fun i ↦ (hlaw i.1).aemeasurable.measurable_mk
  have hX_mem : ∀ᵐ ω ∂P, X ω ∈ Set.pi Set.univ fun _ : Fin (k + 1) ↦ Set.Icc (0 : ℝ) 1 :=
    (ae_all_iff.mpr fun i : Fin (k + 1) ↦
      (ae_mem_Icc_of_hasLaw_uniformMeasure (hlaw i.1)).mp
        ((hae_eq i.1).mono fun _ h2 h1 ↦ by dsimp only [X]; rwa [← h2])).mono fun _ hω i _ ↦ hω i
  have hint_Φ : Integrable (fun ω ↦ Φ (X ω)) P :=
    Integrable.of_bound (hΦ_cont.measurable.comp hX_meas).aestronglyMeasurable (max M 0)
      (hX_mem.mono fun ω hω ↦ (hM ⟨X ω, hω, rfl⟩).trans (le_max_left M 0))
  have hae_Φ : (fun ω ↦ Φ (X ω)) =ᵐ[P] (fun ω ↦ f (θHat ω).fst w.snd - f w.fst (θHat ω).snd) := by
    filter_upwards [ae_all_iff.mpr fun i : Fin (k + 1) ↦ hae_eq i.1] with ω hω
    have hs : ∀ j < k + 1, seqFin (k + 1) (X ω) j = u j ω := fun j hj ↦ by
      simp only [seqFin, hj, ↓reduceDIte]; exact (hω ⟨j, hj⟩).symm
    have heq : Optimization.ergodicAvg (mid (X ω)) (k + 1) = θHat ω := by
      simp only [θHat, Optimization.ergodicAvg_def, mid]; congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htk := Finset.mem_range.mp ht
      rw [hs t htk, rampagePlusSeq_congr F η θ₀ t fun j hj ↦ hs j (hj.trans htk)]
    dsimp only [Φ]; rw [heq]
  have hint := hint_Φ.congr hae_Φ
  refine ⟨hae_bd, hint, ?_⟩
  simpa [integral_const] using integral_mono_ae hint
    (integrable_const (‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)))) hae_bd

end DeterministicGames

end Papers.arxiv_2603_22155
