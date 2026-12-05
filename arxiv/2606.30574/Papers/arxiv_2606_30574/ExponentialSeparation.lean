module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.Defs
public import Papers.arxiv_2606_30574.IsolatedBlob

import Papers.arxiv_2606_30574.Assouad
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

/-!
# Exponential Separation Between Optimal and Valid Transport Map Estimation

Formalization of the exponential-separation construction
(`\label{fig:exp-separation-construction}`), Lemma 11 (`\label{lem:lower-bound-analysis}`),
and Theorem 2 (`\label{thm:exponential-separation}`) from Balakrishnan (`arXiv:2606.30574v1`).

## Main declarations
* `Papers.«arxiv-2606.30574».expSourceMeasure`, `expTargetMeasure`, `expOTMap`, `expTargetClass`,
  `expBlockSet`
* `Papers.«arxiv-2606.30574».isQuadraticOTMap_expOTMap`, `otLoss_expTargetMeasure_eq_lot`
* `Papers.«arxiv-2606.30574».exp_separation_ot_gap`, `hellingerAffinity_expTargetMeasure_flip`,
  `exp_separation_hellinger_lower`, `exponential_separation`
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2606_30574

section ExponentialConstruction

private lemma norm_sub_le_three {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ :=
  (le_of_eq (congrArg norm (by abel))).trans
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))

private lemma sum_ball_indicator_eq_of_mem {α E : Type*} [AddCommMonoid α] [PseudoMetricSpace E]
    {ι : Type*} {y : ι → E} {r : ℝ}
    (hdisj : Pairwise fun p₁ p₂ ↦ Disjoint (Metric.ball (y p₁) r) (Metric.ball (y p₂) r))
    {S : Finset ι} {p : ι} (hpS : p ∈ S) {z : E} (hpz : z ∈ Metric.ball (y p) r) (c : α) :
    ∑ q ∈ S, (Metric.ball (y q) r).indicator (fun _ ↦ c) z = c := by
  classical
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ Set.indicator_of_notMem
    ((Set.disjoint_left.mp (hdisj hqp.symm)) hpz) _) (fun h ↦ absurd hpS h),
    Set.indicator_of_mem hpz]

/-- Horizontal separation parameter `ε = 1 / n`. -/
def expEps (n : ℕ) : ℝ := (n : ℝ)⁻¹

/-- Definitional unfolding of `expEps`. -/
theorem expEps_def (n : ℕ) : expEps n = (n : ℝ)⁻¹ := by rfl

/-- Exponentially small horizontal shift `θ_n = exp(-n)`. -/
def expTheta (n : ℕ) : ℝ := Real.exp (-(n : ℝ))

/-- Definitional unfolding of `expTheta`. -/
theorem expTheta_def (n : ℕ) : expTheta n = Real.exp (-(n : ℝ)) := by rfl

/-- Block horizontal center `u_j = 4 ε (j + 1)` for `j : Fin n`. -/
def expBlockCenter (n : ℕ) (j : Fin n) : ℝ := 4 * expEps n * ((j : ℕ) + 1 : ℝ)

/-- Definitional unfolding of `expBlockCenter`. -/
theorem expBlockCenter_def (n : ℕ) (j : Fin n) :
    expBlockCenter n j = 4 * expEps n * ((j : ℕ) + 1 : ℝ) := by rfl

/-- Sign encoding `true ↦ 1`, `false ↦ -1`. -/
def expSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `expSign`. -/
theorem expSign_def (b : Bool) : expSign b = if b then 1 else -1 := by rfl

/-- Radius proportionality constant `c_a = min ((2a + 4)⁻¹) a`. -/
def expRadiusBound (a : ℝ) : ℝ := min ((2 * a + 4)⁻¹) a

/-- Definitional unfolding of `expRadiusBound`. -/
theorem expRadiusBound_def (a : ℝ) : expRadiusBound a = min ((2 * a + 4)⁻¹) a := by rfl

/-- Source ball centers `x_{j, L} = (u_j - ε, 0)` and `x_{j, R} = (u_j + ε, 0)` in `ℝ²`. -/
def expSourceCenter (n : ℕ) (p : Fin n × Bool) : EuclideanSpace ℝ (Fin 2) :=
  !₂[expBlockCenter n p.1 + expSign p.2 * expEps n, 0]

/-- Definitional unfolding of `expSourceCenter`. -/
theorem expSourceCenter_def (n : ℕ) (p : Fin n × Bool) :
    expSourceCenter n p = !₂[expBlockCenter n p.1 + expSign p.2 * expEps n, 0] := by rfl

/-- Target ball centers `y_{j, L}^σ = (u_j - θ_n, -σ_j a)` and
`y_{j, R}^σ = (u_j + θ_n, σ_j a)`. -/
def expTargetCenter (a : ℝ) (n : ℕ) (σ : Fin n → Bool) (p : Fin n × Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[expBlockCenter n p.1 + expSign p.2 * expTheta n, expSign p.2 * expSign (σ p.1) * a]

/-- Definitional unfolding of `expTargetCenter`. -/
theorem expTargetCenter_def (a : ℝ) (n : ℕ) (σ : Fin n → Bool) (p : Fin n × Bool) :
    expTargetCenter a n σ p = !₂[expBlockCenter n p.1 + expSign p.2 * expTheta n,
      expSign p.2 * expSign (σ p.1) * a] := by rfl

/-- Uniform mass weight `ε / 2` assigned to each of the `2n` balls. -/
def expWeights (n : ℕ) (_ : Fin n × Bool) : ℝ≥0∞ := ENNReal.ofReal (expEps n / 2)

/-- Definitional unfolding of `expWeights`. -/
theorem expWeights_def (n : ℕ) (p : Fin n × Bool) :
    expWeights n p = ENNReal.ofReal (expEps n / 2) := by rfl

/-- Source distribution `μ` (`\label{fig:exp-separation-construction}`). -/
def expSourceMeasure (n : ℕ) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  blobMeasure (expSourceCenter n) r (expWeights n)

/-- Definitional unfolding of `expSourceMeasure`. -/
theorem expSourceMeasure_def (n : ℕ) (r : ℝ) :
    expSourceMeasure n r = blobMeasure (expSourceCenter n) r (expWeights n) := by rfl

/-- Target distribution `ν_σ` (`\label{fig:exp-separation-construction}`). -/
def expTargetMeasure (a : ℝ) (n : ℕ) (σ : Fin n → Bool) (r : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  blobMeasure (expTargetCenter a n σ) r (expWeights n)

/-- Definitional unfolding of `expTargetMeasure`. -/
theorem expTargetMeasure_def (a : ℝ) (n : ℕ) (σ : Fin n → Bool) (r : ℝ) :
    expTargetMeasure a n σ r = blobMeasure (expTargetCenter a n σ) r (expWeights n) := by rfl

/-- Prescribed translation map `T_σ` matching `expSourceMeasure` to `expTargetMeasure`. -/
def expOTMap (a : ℝ) (n : ℕ) (r : ℝ) (σ : Fin n → Bool) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  blobMatchingMap (expSourceCenter n) (expTargetCenter a n σ) r

/-- Definitional unfolding of `expOTMap`. -/
theorem expOTMap_def (a : ℝ) (n : ℕ) (r : ℝ) (σ : Fin n → Bool) :
    expOTMap a n r σ = blobMatchingMap (expSourceCenter n) (expTargetCenter a n σ) r := by rfl

/-- Parametric target class `𝔑_n = {ν_σ : σ ∈ {±1}^n}`. -/
def expTargetClass (a : ℝ) (n : ℕ) (r : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  Set.range fun σ : Fin n → Bool ↦ expTargetMeasure a n σ r

/-- Definitional unfolding of `expTargetClass`. -/
theorem expTargetClass_def (a : ℝ) (n : ℕ) (r : ℝ) :
    expTargetClass a n r = Set.range fun σ : Fin n → Bool ↦ expTargetMeasure a n σ r := by rfl

/-- Disjoint measurable region `G_j = B_{j, L} ∪ B_{j, R}` supporting block `j`. -/
def expBlockSet (n : ℕ) (r : ℝ) (j : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (expSourceCenter n (j, false)) r ∪ Metric.ball (expSourceCenter n (j, true)) r

/-- Definitional unfolding of `expBlockSet`. -/
theorem expBlockSet_def (n : ℕ) (r : ℝ) (j : Fin n) : expBlockSet n r j =
    Metric.ball (expSourceCenter n (j, false)) r ∪
      Metric.ball (expSourceCenter n (j, true)) r := by rfl

private lemma expSign_sq (b : Bool) : expSign b ^ 2 = 1 := by cases b <;> simp [expSign]
private lemma expSign_abs (b : Bool) : |expSign b| = 1 := by cases b <;> simp [expSign]
private lemma expSign_not (b : Bool) : expSign (!b) = -expSign b := by cases b <;> simp [expSign]
private lemma expSign_sub_of_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) : |expSign b₁ - expSign b₂| = 2 := by
  cases b₁ <;> cases b₂ <;> simp_all [expSign] <;> norm_num
private lemma expSign_pair_sub_sq {b₁ b₂ s₁ s₂ : Bool} (h : b₁ = b₂ ↔ s₁ ≠ s₂) :
    (expSign b₁ * expSign s₁ - expSign b₂ * expSign s₂) ^ 2 = 4 := by
  cases b₁ <;> cases b₂ <;> cases s₁ <;> cases s₂ <;> simp_all [expSign] <;> norm_num
private lemma expEps_pos {n : ℕ} (hn : 2 ≤ n) : 0 < expEps n := by rw [expEps_def]; positivity
private lemma expEps_le_half {n : ℕ} (hn : 2 ≤ n) : expEps n ≤ 1 / 2 :=
  (expEps_def n).symm ▸ (one_div (2 : ℝ)).symm ▸ inv_anti₀ (by norm_num) (by exact_mod_cast hn)
private lemma expTheta_pos (n : ℕ) : 0 < expTheta n := Real.exp_pos _
private lemma expTheta_lt_expEps {n : ℕ} (hn : 2 ≤ n) : expTheta n < expEps n := by
  rw [expTheta_def, expEps_def, Real.exp_neg]
  exact (inv_anti₀ (by positivity) (Real.add_one_le_exp (n : ℝ))).trans_lt
    (inv_strictAnti₀ (by positivity) (lt_add_one _))
private lemma expRadiusBound_pos {a : ℝ} (ha : 0 < a) : 0 < expRadiusBound a :=
  lt_min (inv_pos.mpr (by linarith)) ha
private lemma expRadius_lt_expTheta {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : r ≤ expRadiusBound a * expEps n * expTheta n) : r < expTheta n := by
  have h1 : expRadiusBound a < 1 :=
    (min_le_left _ _).trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have h2 : expRadiusBound a * expEps n < 1 := by
    nlinarith [expRadiusBound_pos ha, expEps_pos hn, expEps_le_half hn]
  nlinarith [expTheta_pos n]
private lemma expWeights_sum {n : ℕ} (hn : 2 ≤ n) : ∑ p : Fin n × Bool, expWeights n p = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [expWeights_def, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [show ((n * 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (n : ℝ)) by
      simp [ENNReal.ofReal_mul, mul_comm], ← ENNReal.ofReal_mul (by positivity),
    show 2 * (n : ℝ) * (expEps n / 2) = 1 by rw [expEps_def]; field_simp, ENNReal.ofReal_one]
private lemma norm_sq_vec2 (x0 x1 y0 y1 : ℝ) :
    ‖!₂[x0, x1] - !₂[y0, y1]‖ ^ 2 = (x0 - y0) ^ 2 + (x1 - y1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
private lemma norm_vec2_sq (x0 x1 : ℝ) : ‖!₂[x0, x1]‖ ^ 2 = x0 ^ 2 + x1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
private lemma disjoint_ball_of_sq {E : Type*} [NormedAddCommGroup E] {x y : E} {r : ℝ}
    (hr : 0 ≤ r) (hsq : (2 * r) ^ 2 < ‖x - y‖ ^ 2) :
    Disjoint (Metric.ball x r) (Metric.ball y r) := by
  rw [Set.disjoint_left]; intro z hx hy; rw [Metric.mem_ball, dist_eq_norm] at hx hy
  have hnorm : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by simpa using norm_add_le (x - z) (z - y)
  rw [norm_sub_rev x z] at hnorm; nlinarith [norm_nonneg (x - y)]
private lemma abs_expBlockCenter_sub {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    4 * expEps n ≤ |expBlockCenter n j₁ - expBlockCenter n j₂| := by
  have h1z : (1 : ℤ) ≤ |(j₁ : ℤ) - (j₂ : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hj))
  have h1 : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by exact_mod_cast h1z
  rw [show expBlockCenter n j₁ - expBlockCenter n j₂ = 4 * expEps n * ((j₁ : ℝ) - j₂) by
      simp only [expBlockCenter_def]; ring,
    abs_mul, abs_of_pos (mul_pos (by norm_num) (expEps_pos hn))]
  nlinarith [expEps_pos hn]
private lemma exp_interblock_x_gap {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂)
    {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₁e : δ₁ ≤ expEps n) (h₂ : 0 ≤ δ₂) (h₂e : δ₂ ≤ expEps n)
    (s₁ s₂ : Bool) : 2 * expEps n ≤
      |(expBlockCenter n j₁ + expSign s₁ * δ₁) - (expBlockCenter n j₂ + expSign s₂ * δ₂)| := by
  have hsgn : |expSign s₂ * δ₂ - expSign s₁ * δ₁| ≤ 2 * expEps n := (abs_sub _ _).trans
    (by simp only [abs_mul, expSign_abs, one_mul, abs_of_nonneg h₂, abs_of_nonneg h₁]; linarith)
  have htri := abs_sub_abs_le_abs_sub (expBlockCenter n j₁ - expBlockCenter n j₂)
    (expSign s₂ * δ₂ - expSign s₁ * δ₁)
  rw [show (expBlockCenter n j₁ - expBlockCenter n j₂) - (expSign s₂ * δ₂ - expSign s₁ * δ₁) =
    (expBlockCenter n j₁ + expSign s₁ * δ₁) - (expBlockCenter n j₂ + expSign s₂ * δ₂) by ring]
    at htri
  linarith [abs_expBlockCenter_sub hn hj]

private lemma expSource_pairwise_disjoint {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    Pairwise fun p₁ p₂ : Fin n × Bool ↦
      Disjoint (Metric.ball (expSourceCenter n p₁) r) (Metric.ball (expSourceCenter n p₂) r) := by
  intro p₁ p₂ hp; refine disjoint_ball_of_sq hr0 ?_
  have hr_eps : r < expEps n := (expRadius_lt_expTheta ha hn hr).trans (expTheta_lt_expEps hn)
  rw [expSourceCenter_def, expSourceCenter_def, norm_sq_vec2, sub_self, zero_pow two_ne_zero,
    add_zero, ← sq_abs ((expBlockCenter n p₁.1 + _) - _)]
  have hgap : 2 * expEps n ≤ |(expBlockCenter n p₁.1 + expSign p₁.2 * expEps n) -
      (expBlockCenter n p₂.1 + expSign p₂.2 * expEps n)| := by
    by_cases hj : p₁.1 = p₂.1
    · rw [hj, show (expBlockCenter n p₂.1 + expSign p₁.2 * expEps n) -
          (expBlockCenter n p₂.1 + expSign p₂.2 * expEps n) =
          (expSign p₁.2 - expSign p₂.2) * expEps n by ring, abs_mul,
        expSign_sub_of_ne (fun h ↦ hp (Prod.ext hj h)), abs_of_pos (expEps_pos hn)]
    · exact exp_interblock_x_gap hn hj (expEps_pos hn).le le_rfl (expEps_pos hn).le le_rfl _ _
  nlinarith [expEps_pos hn]

private lemma expTarget_ball_disjoint_of {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n)
    (σ₁ σ₂ : Fin n → Bool) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ expRadiusBound a * expEps n * expTheta n) {p₁ p₂ : Fin n × Bool}
    (h : p₁.1 ≠ p₂.1 ∨ p₁.2 ≠ p₂.2 ∨ σ₁ p₁.1 ≠ σ₂ p₂.1) :
    Disjoint (Metric.ball (expTargetCenter a n σ₁ p₁) r)
      (Metric.ball (expTargetCenter a n σ₂ p₂) r) := by
  refine disjoint_ball_of_sq hr0 ?_
  have hr_th := expRadius_lt_expTheta ha hn hr
  have hth_eps := expTheta_lt_expEps hn
  have hr_a : r < a := by
    have : expEps n * expTheta n < 1 := by
      nlinarith [expEps_pos hn, expTheta_pos n, expEps_le_half hn]
    nlinarith [expRadiusBound_pos ha, show expRadiusBound a ≤ a from min_le_right _ _]
  rw [expTargetCenter_def, expTargetCenter_def, norm_sq_vec2]
  by_cases hj : p₁.1 = p₂.1
  · rw [hj]; by_cases hpar : p₁.2 = p₂.2 ↔ σ₁ p₂.1 ≠ σ₂ p₂.1
    · have hy : (expSign p₁.2 * expSign (σ₁ p₂.1) * a -
          expSign p₂.2 * expSign (σ₂ p₂.1) * a) ^ 2 = 4 * a ^ 2 := by
        rw [← sub_mul, mul_pow, expSign_pair_sub_sq hpar]
      nlinarith [sq_nonneg ((expBlockCenter n p₂.1 + expSign p₁.2 * expTheta n) -
        (expBlockCenter n p₂.1 + expSign p₂.2 * expTheta n))]
    · have hb : p₁.2 ≠ p₂.2 := fun hbe ↦
        hpar ⟨fun _ ↦ h.elim (absurd hj) (·.elim (absurd hbe) (by simp [hj])), fun _ ↦ hbe⟩
      have hx : ((expBlockCenter n p₂.1 + expSign p₁.2 * expTheta n) -
          (expBlockCenter n p₂.1 + expSign p₂.2 * expTheta n)) ^ 2 = 4 * expTheta n ^ 2 := by
        rw [show (expBlockCenter n p₂.1 + expSign p₁.2 * expTheta n) - (expBlockCenter n p₂.1 +
            expSign p₂.2 * expTheta n) = (expSign p₁.2 - expSign p₂.2) * expTheta n by ring,
          mul_pow, ← sq_abs (expSign p₁.2 - expSign p₂.2), expSign_sub_of_ne hb]; ring
      nlinarith [sq_nonneg (expSign p₁.2 * expSign (σ₁ p₂.1) * a -
        expSign p₂.2 * expSign (σ₂ p₂.1) * a)]
  · have hgap := exp_interblock_x_gap hn hj (expTheta_pos n).le hth_eps.le
      (expTheta_pos n).le hth_eps.le p₁.2 p₂.2
    have hr_eps : r < expEps n := hr_th.trans hth_eps
    have hsq : (2 * r) ^ 2 < ((expBlockCenter n p₁.1 + expSign p₁.2 * expTheta n) -
        (expBlockCenter n p₂.1 + expSign p₂.2 * expTheta n)) ^ 2 := by
      rw [← sq_abs ((expBlockCenter n p₁.1 + _) - _)]; nlinarith
    linarith [sq_nonneg (expSign p₁.2 * expSign (σ₁ p₁.1) * a -
      expSign p₂.2 * expSign (σ₂ p₂.1) * a)]

private lemma expTarget_pairwise_disjoint {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin n → Bool) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    Pairwise fun p₁ p₂ : Fin n × Bool ↦ Disjoint (Metric.ball (expTargetCenter a n σ p₁) r)
      (Metric.ball (expTargetCenter a n σ p₂) r) :=
  fun p₁ p₂ hp ↦ expTarget_ball_disjoint_of ha hn σ σ hr0 hr
    (if hj : p₁.1 = p₂.1 then Or.inr (Or.inl fun hb ↦ hp (Prod.ext hj hb)) else Or.inl hj)

private lemma expTarget_flip_disjoint {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin n → Bool) (j : Fin n) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ expRadiusBound a * expEps n * expTheta n) {p₁ p₂ : Fin n × Bool} (hp₁ : p₁.1 = j) :
    Disjoint (Metric.ball (expTargetCenter a n σ p₁) r)
      (Metric.ball (expTargetCenter a n (Function.update σ j (!σ j)) p₂) r) :=
  expTarget_ball_disjoint_of ha hn σ _ hr0 hr (if hj : p₂.1 = j then
    Or.inr (Or.inr (by rw [hp₁, hj, Function.update_self]; simp))
    else Or.inl (by rw [hp₁]; exact Ne.symm hj))

private lemma exp_margin_condition {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin n → Bool) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    ∃ M_in M_out : ℝ, M_in < M_out ∧
      (∀ p, ∀ u ∈ Metric.ball (expSourceCenter n p) r,
        ∀ v ∈ Metric.ball (expTargetCenter a n σ p) r, ‖u - v‖ ≤ M_in) ∧
      (∀ p q, p ≠ q → ∀ u ∈ Metric.ball (expSourceCenter n p) r,
        ∀ v ∈ Metric.ball (expTargetCenter a n σ q) r, M_out ≤ ‖u - v‖) := by
  let ε := expEps n; let θ := expTheta n
  have hep := expEps_pos hn; have hth := expTheta_pos n
  have hth_lt := expTheta_lt_expEps hn; have hep_half := expEps_le_half hn
  let d_in := √((ε - θ) ^ 2 + a ^ 2); let d_out := √((ε + θ) ^ 2 + a ^ 2)
  refine ⟨d_in + 2 * r, d_out - 2 * r, ?_, ?_, ?_⟩
  · have hsq : d_out ^ 2 - d_in ^ 2 = 4 * ε * θ := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hd_lt : d_out + d_in < 2 * a + 4 := by
      have h1 : (ε - θ) ^ 2 + a ^ 2 < (a + 1) ^ 2 := by nlinarith
      have h2 : (ε + θ) ^ 2 + a ^ 2 < (a + 1) ^ 2 := by nlinarith
      linarith [(Real.sqrt_lt' (by linarith)).mpr h1, (Real.sqrt_lt' (by linarith)).mpr h2]
    have hr1 : r ≤ (2 * a + 4)⁻¹ * ε * θ := hr.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (expRadiusBound_def a ▸ min_le_left _ _) hep.le) hth.le)
    have h2a : (2 * a + 4)⁻¹ * (2 * a + 4) = 1 := inv_mul_cancel₀ (by linarith)
    nlinarith [add_pos (Real.sqrt_pos.mpr (by positivity : 0 < (ε + θ) ^ 2 + a ^ 2))
      (Real.sqrt_pos.mpr (by positivity : 0 < (ε - θ) ^ 2 + a ^ 2))]
  · intro p u hu v hv; rw [Metric.mem_ball, dist_eq_norm] at hu hv
    have hc : ‖expSourceCenter n p - expTargetCenter a n σ p‖ = d_in := by
      rw [← Real.sqrt_sq (norm_nonneg _), expSourceCenter_def, expTargetCenter_def, norm_sq_vec2,
        show (expBlockCenter n p.1 + expSign p.2 * ε) - (expBlockCenter n p.1 + expSign p.2 * θ) =
          expSign p.2 * (ε - θ) by ring, zero_sub, neg_sq, mul_pow, mul_pow, mul_pow,
        expSign_sq, expSign_sq]; congr 1; ring
    have htri := norm_sub_le_three u (expSourceCenter n p) (expTargetCenter a n σ p) v
    rw [norm_sub_rev (expTargetCenter a n σ p) v] at htri; linarith
  · intro p q hpq u hu v hv; rw [Metric.mem_ball, dist_eq_norm] at hu hv
    have hc : d_out ≤ ‖expSourceCenter n p - expTargetCenter a n σ q‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
      rw [expSourceCenter_def, expTargetCenter_def, norm_sq_vec2, zero_sub, neg_sq, mul_pow,
        mul_pow, expSign_sq, expSign_sq, one_mul, one_mul]
      suffices (ε + θ) ^ 2 ≤ ((expBlockCenter n p.1 + expSign p.2 * ε) -
          (expBlockCenter n q.1 + expSign q.2 * θ)) ^ 2 by linarith
      by_cases hj : p.1 = q.1
      · have hs : expSign q.2 = -expSign p.2 := by
          have hb : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hj h)
          revert hb; cases p.2 <;> cases q.2 <;> simp [expSign]
        rw [hj, hs, show (expBlockCenter n q.1 + expSign p.2 * ε) -
            (expBlockCenter n q.1 + -expSign p.2 * θ) = expSign p.2 * (ε + θ) by ring,
          mul_pow, expSign_sq, one_mul]
      · have hgap := exp_interblock_x_gap hn hj hep.le le_rfl hth.le hth_lt.le p.2 q.2
        rw [← sq_abs ((expBlockCenter n p.1 + _) - _)]; nlinarith [abs_nonneg
          ((expBlockCenter n p.1 + expSign p.2 * ε) - (expBlockCenter n q.1 + expSign q.2 * θ))]
    have htri := norm_sub_le_three (expSourceCenter n p) u v (expTargetCenter a n σ q)
    rw [norm_sub_rev (expSourceCenter n p) u] at htri; linarith

/-- `expOTMap a n r σ` is the quadratic OT map from `expSourceMeasure n r` to
`expTargetMeasure a n σ r`. -/
theorem isQuadraticOTMap_expOTMap {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → Bool)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    IsQuadraticOTMap (expSourceMeasure n r) (expTargetMeasure a n σ r) (expOTMap a n r σ) :=
  isQuadraticOTMap_blobMatchingMap (expSourceCenter n) (expTargetCenter a n σ) hr0
    (expWeights n) (expWeights_sum hn) (expSource_pairwise_disjoint ha hn hr0.le hr)
    (expTarget_pairwise_disjoint ha hn σ hr0.le hr) (exp_margin_condition ha hn σ hr0 hr)

/-- Under the exponential construction hypotheses, `otLoss` equals `lot` against `expOTMap`. -/
theorem otLoss_expTargetMeasure_eq_lot {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → Bool)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ expRadiusBound a * expEps n * expTheta n)
    (T_hat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    otLoss (expSourceMeasure n r) (expTargetMeasure a n σ r) T_hat =
      lot (expSourceMeasure n r) (expOTMap a n r σ) T_hat :=
  otLoss_blobMeasure_eq_lot (expSourceCenter n) (expTargetCenter a n σ) hr0
    (expWeights n) (expWeights_sum hn) (expSource_pairwise_disjoint ha hn hr0.le hr)
    (expTarget_pairwise_disjoint ha hn σ hr0.le hr) (exp_margin_condition ha hn σ hr0 hr) T_hat

/-- **Local OT-map separation on block `j`** (`\label{lem:lower-bound-analysis}`, part 1):
flipping the `j`-th bit separates `expOTMap` by `4 a² ε` in squared `L²(expBlockSet n r j, μ)`. -/
theorem exp_separation_ot_gap {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → Bool)
    (j : Fin n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    ∫⁻ x in expBlockSet n r j,
      edist (expOTMap a n r σ x) (expOTMap a n r (Function.update σ j (!σ j)) x) ^ (2 : ℝ)
        ∂(expSourceMeasure n r) = ENNReal.ofReal (4 * a ^ 2 * expEps n) := by
  let μ := expSourceMeasure n r; let σ' := Function.update σ j (!σ j)
  have hSdisj := expSource_pairwise_disjoint ha hn hr0.le hr
  rw [expBlockSet_def, Measure.restrict_union (hSdisj (by simp)) measurableSet_ball,
    lintegral_add_measure]
  have hball (b : Bool) : ∫⁻ x in Metric.ball (expSourceCenter n (j, b)) r,
      edist (expOTMap a n r σ x) (expOTMap a n r σ' x) ^ (2 : ℝ) ∂μ =
      ENNReal.ofReal (4 * a ^ 2) * ENNReal.ofReal (expEps n / 2) := by
    have hcongr : (fun x ↦ edist (expOTMap a n r σ x) (expOTMap a n r σ' x) ^ (2 : ℝ)) =ᵐ[
        μ.restrict (Metric.ball (expSourceCenter n (j, b)) r)] fun _ ↦
          ENNReal.ofReal (4 * a ^ 2) :=
      (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        dsimp only; rw [expOTMap_def, expOTMap_def, blobMatchingMap_apply_of_mem hSdisj hx,
          blobMatchingMap_apply_of_mem hSdisj hx, edist_dist, dist_eq_norm,
          show (x + (expTargetCenter a n σ (j, b) - expSourceCenter n (j, b))) - (x +
            (expTargetCenter a n σ' (j, b) - expSourceCenter n (j, b))) = expTargetCenter a n σ
            (j, b) - expTargetCenter a n σ' (j, b) by abel,
          ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
        congr 1; rw [expTargetCenter_def, expTargetCenter_def, norm_sq_vec2, sub_self,
          zero_pow two_ne_zero, zero_add, show σ' j = !σ j from Function.update_self _ _ _,
          expSign_not, show expSign b * expSign (σ j) * a - expSign b * (-expSign (σ j)) * a =
            2 * expSign b * expSign (σ j) * a by ring,
          mul_pow, mul_pow, mul_pow, expSign_sq, expSign_sq]; ring
    rw [lintegral_congr_ae hcongr, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter]; dsimp only [μ]
    rw [expSourceMeasure_def, blobMeasure_ball_eq _ hr0 _ hSdisj (j, b), expWeights_def]
  have h2 : 0 ≤ expEps n / 2 := div_nonneg (expEps_pos hn).le two_pos.le
  rw [hball false, hball true, ← mul_add, ← ENNReal.ofReal_add h2 h2, add_halves,
    ← ENNReal.ofReal_mul (by positivity)]

/-- **One-sample Hellinger affinity under single-bit flip** (`\label{lem:lower-bound-analysis}`,
part 2a): `hellingerAffinity` of `expTargetMeasure a n σ r` and its `j`-flip equals
`1 - expEps n`. -/
theorem hellingerAffinity_expTargetMeasure_flip {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin n → Bool) (j : Fin n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    hellingerAffinity (expTargetMeasure a n σ r)
        (expTargetMeasure a n (Function.update σ j (!σ j)) r) = 1 - expEps n := by
  classical
  let E2 := EuclideanSpace ℝ (Fin 2); let σ' := Function.update σ j (!σ j)
  let V : ℝ≥0∞ := volume (Metric.ball (0 : E2) r)
  obtain ⟨hV0, hVtop⟩ := ball_volume_pos_ne_top (0 : E2) hr0
  let w : ℝ≥0∞ := ENNReal.ofReal (expEps n / 2) / V
  have hwV : V.toReal * w.toReal = expEps n / 2 := by
    rw [mul_comm, ← ENNReal.toReal_mul, show w * V = ENNReal.ofReal (expEps n / 2) from
      ENNReal.div_mul_cancel hV0 hVtop, ENNReal.toReal_ofReal (by linarith [expEps_pos hn])]
  let ν₁ := expTargetMeasure a n σ r; let ν₂ := expTargetMeasure a n σ' r
  have : IsProbabilityMeasure ν₁ := isProbabilityMeasure_blobMeasure _ hr0 _ (expWeights_sum hn)
  have : IsProbabilityMeasure ν₂ := isProbabilityMeasure_blobMeasure _ hr0 _ (expWeights_sum hn)
  let d : (Fin n → Bool) → E2 → ℝ≥0∞ := fun τ z ↦
    ∑ p : Fin n × Bool, (Metric.ball (expTargetCenter a n τ p) r).indicator (fun _ ↦ w) z
  have hrn (τ : Fin n → Bool) : (expTargetMeasure a n τ r).rnDeriv volume =ᵐ[volume] d τ :=
    (show expTargetMeasure a n τ r = volume.withDensity (d τ) by
      rw [expTargetMeasure_def, show expWeights n = fun _ ↦ ENNReal.ofReal (expEps n / 2) from
        funext (expWeights_def n)]; exact blobMeasure_eq_withDensity _ r _) ▸
    Measure.rnDeriv_withDensity volume (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.indicator measurableSet_ball)
  have hdisj₁ := expTarget_pairwise_disjoint ha hn σ hr0.le hr
  have hdisj₂ := expTarget_pairwise_disjoint ha hn σ' hr0.le hr
  let S := Finset.univ.filter fun p : Fin n × Bool ↦ p.1 ≠ j
  have hae : (fun z : E2 ↦ √((ν₁.rnDeriv volume z).toReal * (ν₂.rnDeriv volume z).toReal)) =ᵐ[
      volume] fun z : E2 ↦ ∑ p ∈ S, (Metric.ball (expTargetCenter a n σ p) r).indicator
        (fun _ ↦ w.toReal) z := by
    filter_upwards [hrn σ, hrn σ'] with z hz₁ hz₂; rw [hz₁, hz₂]
    by_cases hmem : ∃ p ∈ S, z ∈ Metric.ball (expTargetCenter a n σ p) r
    · obtain ⟨p, hpS, hpz⟩ := hmem
      have hce : expTargetCenter a n σ' p = expTargetCenter a n σ p := by
        simp [expTargetCenter_def, σ', Function.update_of_ne (Finset.mem_filter.mp hpS).2]
      rw [show d σ z = w from sum_ball_indicator_eq_of_mem hdisj₁ (Finset.mem_univ p) hpz w,
        show d σ' z = w from sum_ball_indicator_eq_of_mem hdisj₂ (Finset.mem_univ p) (hce ▸ hpz) w,
        Real.sqrt_mul_self ENNReal.toReal_nonneg,
        sum_ball_indicator_eq_of_mem hdisj₁ hpS hpz w.toReal]
    · rw [Finset.sum_eq_zero fun q hqS ↦ Set.indicator_of_notMem (fun hqz ↦ hmem ⟨q, hqS, hqz⟩) _]
      by_cases hex : ∃ p, z ∈ Metric.ball (expTargetCenter a n σ p) r
      · obtain ⟨p, hpz⟩ := hex
        have hpj : p.1 = j :=
          by_contra fun hne ↦ hmem ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hpz⟩
        have hd₂_eq : d σ' z = 0 := Finset.sum_eq_zero fun q _ ↦ Set.indicator_of_notMem
          ((Set.disjoint_left.mp (expTarget_flip_disjoint ha hn σ j hr0.le hr hpj)) hpz) _
        simp [hd₂_eq]
      · push Not at hex
        have hd₁_eq : d σ z = 0 := Finset.sum_eq_zero fun q _ ↦ Set.indicator_of_notMem (hex q) _
        simp [hd₁_eq]
  have hν₁_ac : ν₁ ≪ volume := blobMeasure_absolutelyContinuous_volume _ _ _
  have hν₂_ac : ν₂ ≪ volume := blobMeasure_absolutelyContinuous_volume _ _ _
  change hellingerAffinity ν₁ ν₂ = 1 - expEps n
  rw [hellingerAffinity_eq_integral_of_ac hν₁_ac hν₂_ac, integral_congr_ae hae,
    MeasureTheory.integral_finsetSum S fun p _ ↦ (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (by rw [volume_ball_eq_volume_ball (expTargetCenter a n σ p) 0 r]
                              exact hVtop))]
  have hterm (p : Fin n × Bool) : ∫ z, (Metric.ball (expTargetCenter a n σ p) r).indicator
      (fun _ ↦ w.toReal) z ∂volume = expEps n / 2 := by
    rw [MeasureTheory.integral_indicator measurableSet_ball, MeasureTheory.setIntegral_const,
      smul_eq_mul, Measure.real_def, volume_ball_eq_volume_ball (expTargetCenter a n σ p) 0 r]
    exact hwV
  have hSreal : (S.card : ℝ) = 2 * (n : ℝ) - 2 := by
    rw [show S = (Finset.univ.erase j) ×ˢ (Finset.univ : Finset Bool) by ext ⟨_, _⟩; simp [S],
      Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
    push_cast [show 1 ≤ n by omega]; ring
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_const, nsmul_eq_mul, hSreal, expEps_def]
  field_simp

private lemma one_fourth_le_one_sub_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    (1 / 4 : ℝ) ≤ (1 - (n : ℝ)⁻¹) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hden : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
    have hkm1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have hk2 : (k : ℝ) ^ 2 - 1 ≠ 0 := hden.ne'
    have h1k : 0 < 1 - (k : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    have h1k1 : 0 < 1 - ((k + 1 : ℕ) : ℝ)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (by push_cast; linarith))
    have hratio : (1 - ((k + 1 : ℕ) : ℝ)⁻¹) / (1 - (k : ℝ)⁻¹) = 1 + ((k : ℝ) ^ 2 - 1)⁻¹ := by
      push_cast; field_simp; ring
    have hstep : (1 - (k : ℝ)⁻¹) ^ k * (1 + (k : ℝ) * ((k : ℝ) ^ 2 - 1)⁻¹) ≤
        (1 - ((k + 1 : ℕ) : ℝ)⁻¹) ^ k :=
      (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith [inv_nonneg.mpr hden.le]) k)
        (pow_nonneg h1k.le k)).trans_eq (by rw [← mul_pow, ← hratio, mul_div_cancel₀ _ h1k.ne'])
    have hprod : 1 ≤ (1 + (k : ℝ) * ((k : ℝ) ^ 2 - 1)⁻¹) * (1 - ((k + 1 : ℕ) : ℝ)⁻¹) := by
      have hdiff : (1 + (k : ℝ) * ((k : ℝ) ^ 2 - 1)⁻¹) * (1 - ((k + 1 : ℕ) : ℝ)⁻¹) - 1 =
          (((k : ℝ) ^ 2 - 1) * ((k : ℝ) + 1))⁻¹ := by push_cast; field_simp; ring
      linarith [inv_nonneg.mpr (mul_nonneg hden.le (by positivity : 0 ≤ (k : ℝ) + 1))]
    exact (ih.trans (le_mul_of_one_le_right (pow_nonneg h1k.le k) hprod)).trans (by
      rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hstep h1k1.le)

/-- **Multi-sample Hellinger affinity under single-bit flip** (`\label{lem:lower-bound-analysis}`,
part 2b): the `n`-fold i.i.d. product Hellinger affinity equals `(1 - expEps n) ^ n ≥ 1 / 4`. -/
theorem exp_separation_hellinger_lower {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n)
    (σ : Fin n → Bool) (j : Fin n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    hellingerAffinity (iidSampleMeasure n (expTargetMeasure a n σ r))
        (iidSampleMeasure n (expTargetMeasure a n (Function.update σ j (!σ j)) r)) =
      (1 - expEps n) ^ n ∧
    (1 / 4 : ℝ) ≤ hellingerAffinity (iidSampleMeasure n (expTargetMeasure a n σ r))
        (iidSampleMeasure n (expTargetMeasure a n (Function.update σ j (!σ j)) r)) := by
  have : IsProbabilityMeasure (expTargetMeasure a n σ r) :=
    isProbabilityMeasure_blobMeasure _ hr0 _ (expWeights_sum hn)
  have : IsProbabilityMeasure (expTargetMeasure a n (Function.update σ j (!σ j)) r) :=
    isProbabilityMeasure_blobMeasure _ hr0 _ (expWeights_sum hn)
  rw [hellingerAffinity_iidSampleMeasure, hellingerAffinity_expTargetMeasure_flip ha hn σ j hr0 hr]
  exact ⟨rfl, expEps_def n ▸ one_fourth_le_one_sub_inv_pow hn⟩

end ExponentialConstruction

section ExponentialSeparationTheorem

private lemma isProb_expSource {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) :
    IsProbabilityMeasure (expSourceMeasure n r) :=
  isProbabilityMeasure_blobMeasure _ hr0 _ (expWeights_sum hn)

private lemma isProb_expTarget {a : ℝ} {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → Bool) {r : ℝ}
    (hr0 : 0 < r) : IsProbabilityMeasure (expTargetMeasure a n σ r) :=
  isProbabilityMeasure_blobMeasure _ hr0 _ (expWeights_sum hn)

private lemma exp_otminimaxrisk_lower {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    ENNReal.ofReal (((1 - √(15 / 16)) / 2) * a ^ 2) ≤
      otminimaxrisk n (expSourceMeasure n r) (expTargetClass a n r) := by
  let μ := expSourceMeasure n r
  have : IsProbabilityMeasure μ := isProb_expSource hn hr0
  have hν (σ : Fin n → Bool) := isProb_expTarget (a := a) hn σ hr0
  have hSdisj := expSource_pairwise_disjoint ha hn hr0.le hr
  refine le_otminimaxrisk fun T_hat hT_hat ↦ ?_
  have hGdisj : Pairwise fun j₁ j₂ ↦ Disjoint (expBlockSet n r j₁) (expBlockSet n r j₂) :=
    fun _ _ hj ↦ by
      simp only [expBlockSet_def, disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hSdisj (by simp [hj]), hSdisj (by simp [hj])⟩,
        ⟨hSdisj (by simp [hj]), hSdisj (by simp [hj])⟩⟩
  have hass := (assouad_map_hellinger n n (fun σ ↦ expTargetMeasure a n σ r) (expOTMap a n r)
      (fun _ ↦ measurable_blobMatchingMap _ _ _) μ (expBlockSet n r)
      (fun _ ↦ measurableSet_ball.union measurableSet_ball) hGdisj
      (fun _ ↦ ENNReal.ofReal (4 * a ^ 2 * expEps n)) (1 / 4) (by norm_num)
      (fun σ j ↦ (exp_separation_ot_gap ha hn σ j hr0 hr).ge)
      (fun σ j ↦ (exp_separation_hellinger_lower ha hn σ j hr0 hr).2)).trans
    (iInf₂_le T_hat hT_hat)
  have hsup : ⨆ σ, ∫⁻ y, lot μ (expOTMap a n r σ) (T_hat y)
        ∂(iidSampleMeasure n (expTargetMeasure a n σ r)) ≤
      ⨆ (ν : Measure (EuclideanSpace ℝ (Fin 2))) (_ : ν ∈ expTargetClass a n r),
        otRisk n μ ν T_hat := iSup_le fun σ ↦ le_iSup₂_of_le (expTargetMeasure a n σ r) ⟨σ, rfl⟩
    (by
      rw [otRisk_def]
      exact lintegral_mono fun y ↦ (otLoss_expTargetMeasure_eq_lot ha hn σ hr0 hr _).ge)
  have hsum : ∑ _ : Fin n, ENNReal.ofReal (4 * a ^ 2 * expEps n) = ENNReal.ofReal (4 * a ^ 2) := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), expEps_def]; congr 1; field_simp
  have hsqrt_lt : √(15 / 16 : ℝ) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  refine le_trans (le_of_eq ?_) (hass.trans hsup)
  rw [show (1 - (1 / 4 : ℝ) ^ 2) = 15 / 16 by norm_num, hsum, ← ENNReal.ofReal_mul (by linarith)]
  exact congrArg ENNReal.ofReal (by ring)

private lemma exp_otminimaxrisk_lt_top {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    otminimaxrisk n (expSourceMeasure n r) (expTargetClass a n r) < ⊤ := by
  let E2 := EuclideanSpace ℝ (Fin 2); let μ := expSourceMeasure n r
  have : IsProbabilityMeasure μ := isProb_expSource hn hr0
  have hSdisj := expSource_pairwise_disjoint ha hn hr0.le hr
  have hr1 : r < 1 := (expRadius_lt_expTheta ha hn hr).trans
    ((expTheta_lt_expEps hn).trans_le ((expEps_le_half hn).trans (by norm_num)))
  have hae : ∀ᵐ x ∂μ, x ∈ ⋃ p, Metric.ball (expSourceCenter n p) r := ae_iff.mpr
    (by simpa [μ, expSourceMeasure_def, Set.compl_def] using
      blobMeasure_compl_iUnion_ball_eq_zero (expSourceCenter n) r (expWeights n))
  have hlot (σ : Fin n → Bool) :
      lot μ (expOTMap a n r σ) (0 : E2 → E2) ≤ ENNReal.ofReal ((a + 6) ^ 2) := by
    have hle : ∀ᵐ x ∂μ, edist (expOTMap a n r σ x) 0 ^ (2 : ℝ) ≤
        ENNReal.ofReal ((a + 6) ^ 2) := by
      filter_upwards [hae] with x hx; obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hblk0 : 0 ≤ expBlockCenter n p.1 := by rw [expBlockCenter_def, expEps_def]; positivity
      have hblk4 : expBlockCenter n p.1 ≤ 4 := by
        have : (p.1 : ℝ) + 1 ≤ n := by exact_mod_cast p.1.isLt
        rw [expBlockCenter_def, expEps_def]; nlinarith [inv_mul_cancel₀ hn0]
      have hx_abs : |expBlockCenter n p.1 + expSign p.2 * expTheta n| ≤ 5 := (abs_add_le _ _).trans
        (by rw [abs_of_nonneg hblk0, abs_mul, expSign_abs, one_mul, abs_of_pos (expTheta_pos n)]
            linarith [expTheta_lt_expEps hn, expEps_le_half hn])
      have hsq : ‖expTargetCenter a n σ p‖ ^ 2 ≤ (a + 5) ^ 2 := by
        rw [expTargetCenter_def, norm_vec2_sq, mul_pow, mul_pow, expSign_sq, expSign_sq]
        nlinarith [sq_abs (expBlockCenter n p.1 + expSign p.2 * expTheta n),
          abs_nonneg (expBlockCenter n p.1 + expSign p.2 * expTheta n)]
      have hc : ‖expTargetCenter a n σ p‖ ≤ a + 5 := by
        nlinarith [norm_nonneg (expTargetCenter a n σ p)]
      have hmem : ‖x - expSourceCenter n p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      have hnorm : ‖expOTMap a n r σ x‖ ≤ a + 6 := by
        rw [expOTMap_def, blobMatchingMap_apply_of_mem hSdisj hp,
          show x + (expTargetCenter a n σ p - expSourceCenter n p) =
            (x - expSourceCenter n p) + expTargetCenter a n σ p by abel]
        exact (norm_add_le _ _).trans (by linarith)
      rw [edist_dist, dist_eq_norm, sub_zero, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    rw [lot_def]
    refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
    filter_upwards [hle] with x hx
    simpa only [Pi.zero_apply, edist_comm] using hx
  refine lt_of_le_of_lt (b := ENNReal.ofReal ((a + 6) ^ 2)) ((otminimaxrisk_le n μ
    (expTargetClass a n r) (T_hat := fun _ _ ↦ 0) measurable_const).trans (iSup₂_le ?_))
    ENNReal.ofReal_lt_top
  rintro _ ⟨σ, rfl⟩; dsimp only [μ]; have := isProb_expTarget (a := a) hn σ hr0
  rw [otRisk_def]; simp_rw [otLoss_expTargetMeasure_eq_lot ha hn σ hr0 hr]
  exact (lintegral_mono fun _ ↦ hlot σ).trans_eq (by simp)

private lemma exp_validminimaxrisk_upper {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    validminimaxrisk n (expSourceMeasure n r) (expTargetClass a n r) ≤
      ENNReal.ofReal (4 * Real.exp (-2 * (n : ℝ))) := by
  let E2 := EuclideanSpace ℝ (Fin 2); let μ := expSourceMeasure n r
  have : IsProbabilityMeasure μ := isProb_expSource hn hr0
  have hSdisj := expSource_pairwise_disjoint ha hn hr0.le hr
  let σ₀ : Fin n → Bool := fun _ ↦ true
  let T_const : (Fin n → E2) → E2 → E2 := fun _ ↦ expOTMap a n r σ₀
  have hTc : Measurable (Function.uncurry T_const) :=
    (measurable_blobMatchingMap _ _ _).comp measurable_snd
  refine (validminimaxrisk_le n μ (expTargetClass a n r) hTc).trans (iSup₂_le ?_)
  rintro _ ⟨σ, rfl⟩
  let swap : Fin n × Bool → Fin n × Bool := fun p ↦ (p.1, if σ p.1 then p.2 else !p.2)
  have hswap_inv : Function.Involutive swap :=
    fun p ↦ Prod.ext rfl (by cases h : σ p.1 <;> simp [swap, h])
  let S_σ := blobMatchingMap (expSourceCenter n) (expTargetCenter a n σ ∘ swap) r
  have hS_valid : IsValidTransportMap μ (expTargetMeasure a n σ r) S_σ := by
    refine isValidTransportMap_iff.mpr ⟨measurable_blobMatchingMap _ _ _, ?_⟩
    dsimp only [μ]; rw [expSourceMeasure_def, map_blobMatchingMap_blobMeasure hSdisj (expWeights n),
      expTargetMeasure_def]; ext s hs; rw [blobMeasure_apply _ r _ hs, blobMeasure_apply _ r _ hs]
    exact Equiv.sum_comp (hswap_inv.toPerm swap) fun p ↦
      (expWeights n p / volume (Metric.ball (expTargetCenter a n σ p) r)) *
        volume (s ∩ Metric.ball (expTargetCenter a n σ p) r)
  have hpt (x : E2) : edist (expOTMap a n r σ₀ x) (S_σ x) ^ (2 : ℝ) ≤
      ENNReal.ofReal (4 * Real.exp (-2 * (n : ℝ))) := by
    rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
      show 4 * Real.exp (-2 * (n : ℝ)) = (2 * expTheta n) ^ 2 by
        rw [expTheta_def, mul_pow, ← Real.exp_nat_mul]; norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : ∃ p, x ∈ Metric.ball (expSourceCenter n p) r
    · obtain ⟨p, hp⟩ := hx; dsimp only [S_σ]
      rw [expOTMap_def, blobMatchingMap_apply_of_mem hSdisj hp,
        blobMatchingMap_apply_of_mem hSdisj hp, show (x + (expTargetCenter a n σ₀ p -
          expSourceCenter n p)) - (x + ((expTargetCenter a n σ ∘ swap) p - expSourceCenter n p)) =
          expTargetCenter a n σ₀ p - expTargetCenter a n σ (swap p) by abel,
        expTargetCenter_def, expTargetCenter_def, norm_sq_vec2]
      dsimp [swap, σ₀]; cases σ p.1 <;> cases p.2 <;> simp [expSign] <;>
        nlinarith [sq_nonneg (expTheta n)]
    · push Not at hx; dsimp only [S_σ]
      rw [expOTMap_def, blobMatchingMap_apply_of_notMem _ _ _ hx,
        blobMatchingMap_apply_of_notMem _ _ _ hx, sub_self, norm_zero, zero_pow two_ne_zero]
      positivity
  have := isProb_expTarget (a := a) hn σ hr0; rw [rvalid_def]
  calc ∫⁻ y, lvalid μ (expTargetMeasure a n σ r) (T_const y)
          ∂(iidSampleMeasure n (expTargetMeasure a n σ r))
      ≤ ∫⁻ _, ∫⁻ x, edist (expOTMap a n r σ₀ x) (S_σ x) ^ (2 : ℝ) ∂μ
          ∂(iidSampleMeasure n (expTargetMeasure a n σ r)) :=
        lintegral_mono fun _ ↦ lvalid_le_lintegral hS_valid
    _ ≤ ∫⁻ _, ENNReal.ofReal (4 * Real.exp (-2 * (n : ℝ)))
          ∂(iidSampleMeasure n (expTargetMeasure a n σ r)) :=
        lintegral_mono fun _ ↦ (lintegral_mono hpt).trans (by simp)
    _ = ENNReal.ofReal (4 * Real.exp (-2 * (n : ℝ))) := by simp

private lemma exp_validminimaxrisk_pos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ expRadiusBound a * expEps n * expTheta n) :
    0 < validminimaxrisk n (expSourceMeasure n r) (expTargetClass a n r) := by
  let E2 := EuclideanSpace ℝ (Fin 2); let μ := expSourceMeasure n r
  have : IsProbabilityMeasure μ := isProb_expSource hn hr0
  let j₀ : Fin n := ⟨0, by omega⟩; let σ₀ : Fin n → Bool := fun _ ↦ true
  let σ₁ := Function.update σ₀ j₀ (!σ₀ j₀)
  let ν₀ := expTargetMeasure a n σ₀ r; let ν₁ := expTargetMeasure a n σ₁ r
  have : IsProbabilityMeasure ν₀ := isProb_expTarget (a := a) hn σ₀ hr0
  have : IsProbabilityMeasure ν₁ := isProb_expTarget (a := a) hn σ₁ hr0
  let z₀ := expTargetCenter a n σ₀ (j₀, false); let φ : E2 → ℝ := fun z ↦ max 0 (r - dist z z₀)
  have hφ_le (z : E2) : φ z ≤ r := max_le hr0.le (sub_le_self r dist_nonneg)
  let m₀_enn := ∫⁻ z, ENNReal.ofReal (φ z) ∂ν₀
  have hm₀_top : m₀_enn ≠ ∞ := ne_top_of_le_ne_top (b := ENNReal.ofReal r) ENNReal.ofReal_ne_top
    ((lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hφ_le z)).trans (by simp))
  have hm₀_pos : 0 < m₀_enn := by
    have hball : 0 < ν₀ (Metric.ball z₀ (r / 2)) := by
      dsimp only [ν₀]; rw [expTargetMeasure_def, blobMeasure_apply _ r _ measurableSet_ball]
      refine lt_of_lt_of_le ?_
        (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ (j₀, false)))
      rw [Set.inter_eq_left.mpr (Metric.ball_subset_ball (by linarith)), expWeights_def]
      exact ENNReal.mul_pos (ENNReal.div_ne_zero.mpr ⟨(ENNReal.ofReal_pos.mpr
        (div_pos (expEps_pos hn) two_pos)).ne', (ball_volume_pos_ne_top z₀ hr0).2⟩)
        (Metric.measure_ball_pos volume z₀ (half_pos hr0)).ne'
    refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hr0)).ne' hball.ne').trans_le ?_
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal
      (le_trans (by rw [Metric.mem_ball] at hz; linarith) (le_max_right _ _))).trans
      (setLIntegral_le_lintegral _ _)
  let m₀ := m₀_enn.toReal; have hm₀_real_pos : 0 < m₀ := ENNReal.toReal_pos hm₀_pos.ne' hm₀_top
  have hm₀_eq : ∫⁻ z, ENNReal.ofReal (φ z) ∂ν₀ = ENNReal.ofReal m₀ :=
    (ENNReal.ofReal_toReal hm₀_top).symm
  have hν₁_zero : ∫⁻ z, ENNReal.ofReal (φ z) ∂ν₁ = 0 := by
    have hball0 : ν₁ (Metric.ball z₀ r) = 0 := by
      dsimp only [ν₁]; rw [expTargetMeasure_def, blobMeasure_apply _ r _ measurableSet_ball]
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [(expTarget_flip_disjoint ha hn σ₀ j₀ hr0.le hr (p₁ := (j₀, false))
          (p₂ := q) rfl).inter_eq, measure_empty, mul_zero]
    exact (lintegral_eq_zero_iff (by fun_prop)).mpr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨(Metric.ball z₀ r)ᶜ, mem_ae_iff.mpr (by simpa using hball0), fun z hz ↦ by
        rw [Set.mem_compl_iff, Metric.mem_ball, not_lt] at hz
        simp [show φ z = 0 from max_eq_left (by linarith)]⟩)
  have hsqrt_lt : √(15 / 16 : ℝ) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  let δ := ENNReal.ofReal (((1 - √(15 / 16)) / 2) * (m₀ / 2) ^ 2)
  refine lt_of_lt_of_le (b := δ)
    (ENNReal.ofReal_pos.mpr (by have := sub_pos.mpr hsqrt_lt; positivity)) ?_
  refine le_validminimaxrisk fun T_hat hT_hat ↦ ?_
  have hTy (y : Fin n → E2) : Measurable (T_hat y) :=
    hT_hat.comp (measurable_const.prodMk measurable_id)
  let g_enn := fun y : Fin n → E2 ↦ ∫⁻ x, ENNReal.ofReal (φ (T_hat y x)) ∂μ
  let g := fun y ↦ (g_enn y).toReal
  have hg_real_m : Measurable g := ENNReal.measurable_toReal.comp ((show Measurable
    (Function.uncurry fun y x ↦ ENNReal.ofReal (φ (T_hat y x))) by fun_prop).lintegral_prod_right)
  have hg_eq (y : Fin n → E2) : ENNReal.ofReal (g y) = g_enn y := ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top (b := ENNReal.ofReal r) ENNReal.ofReal_ne_top
      ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hφ_le (T_hat y x))).trans (by simp)))
  have hlip_int {f₁ f₂ : E2 → E2} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
      ∫⁻ x, ENNReal.ofReal (φ (f₁ x)) ∂μ ≤
        ∫⁻ x, ENNReal.ofReal (φ (f₂ x)) ∂μ + ∫⁻ x, edist (f₁ x) (f₂ x) ∂μ := by
    rw [← lintegral_add_left (by fun_prop)]; refine lintegral_mono fun x ↦ ?_
    rw [edist_dist, ← ENNReal.ofReal_add (le_max_left _ _) dist_nonneg]
    have hdt := dist_triangle (f₂ x) (f₁ x) z₀; rw [dist_comm (f₂ x) (f₁ x)] at hdt
    exact ENNReal.ofReal_le_ofReal (max_le (add_nonneg (le_max_left _ _) dist_nonneg)
      (by linarith [le_max_right (0 : ℝ) (r - dist (f₂ x) z₀), dist_comm (f₁ x) (f₂ x)]))
  have hside (ν : Measure E2) (S : Set (Fin n → E2)) (hSm : MeasurableSet S)
      (hgap : ∀ T : E2 → E2, IsValidTransportMap μ ν T → ∀ y ∈ S,
        ENNReal.ofReal (m₀ / 2) ≤ ∫⁻ x, edist (T_hat y x) (T x) ∂μ) :
      ENNReal.ofReal ((m₀ / 2) ^ 2) * (iidSampleMeasure n ν) S ≤ rvalid n μ ν T_hat := by
    rw [rvalid_def, ← setLIntegral_const, ← lintegral_indicator hSm]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]; refine le_lvalid fun T hT ↦ ?_
      have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
        (⟨by norm_num, by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2) (measurable_edist.comp
          ((hTy y).prodMk (isValidTransportMap_iff.mp hT).1)).aemeasurable
        (aemeasurable_const : AEMeasurable (fun _ : E2 ↦ (1 : ℝ≥0∞)) μ)
      simp only [Pi.mul_def, mul_one, one_div, ENNReal.one_rpow, lintegral_one, measure_univ]
        at hholder
      have hpow := ENNReal.rpow_le_rpow ((hgap T hT y hy).trans hholder) (by norm_num : (0 : ℝ) ≤ 2)
      rwa [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_mul,
        show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
    · rw [Set.indicator_of_notMem hy]; exact zero_le
  let s : Set (Fin n → E2) := {y | m₀ / 2 < g y}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hg_real_m
  have hpush {ν : Measure E2} {T : E2 → E2} (hT : IsValidTransportMap μ ν T) :
      ∫⁻ x, ENNReal.ofReal (φ (T x)) ∂μ = ∫⁻ z, ENNReal.ofReal (φ z) ∂ν := by
    rw [← (isValidTransportMap_iff.mp hT).2,
      lintegral_map (by fun_prop) (isValidTransportMap_iff.mp hT).1]
  have h0_bound :
      ENNReal.ofReal ((m₀ / 2) ^ 2) * (iidSampleMeasure n ν₀) sᶜ ≤ rvalid n μ ν₀ T_hat :=
    hside ν₀ sᶜ hs.compl fun T hT y hy ↦ by
      have h1 := hlip_int (isValidTransportMap_iff.mp hT).1 (hTy y)
      rw [hpush hT, hm₀_eq, show ∫⁻ x, ENNReal.ofReal (φ (T_hat y x)) ∂μ =
        ENNReal.ofReal (g y) from (hg_eq y).symm] at h1
      have hle : ENNReal.ofReal (m₀ / 2) + ENNReal.ofReal (g y) ≤
          ENNReal.ofReal (g y) + ∫⁻ x, edist (T x) (T_hat y x) ∂μ := by
        calc ENNReal.ofReal (m₀ / 2) + ENNReal.ofReal (g y)
            ≤ ENNReal.ofReal (m₀ / 2) + ENNReal.ofReal (m₀ / 2) :=
              add_le_add le_rfl (ENNReal.ofReal_le_ofReal (not_lt.mp hy))
          _ = ENNReal.ofReal m₀ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
          _ ≤ ENNReal.ofReal (g y) + ∫⁻ x, edist (T x) (T_hat y x) ∂μ := h1
      rw [add_comm (ENNReal.ofReal (g y))] at hle
      simpa only [edist_comm] using (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle
  have h1_bound : ENNReal.ofReal ((m₀ / 2) ^ 2) * (iidSampleMeasure n ν₁) s ≤ rvalid n μ ν₁ T_hat :=
    hside ν₁ s hs fun T hT y hy ↦ by
      have h1 := hlip_int (hTy y) (isValidTransportMap_iff.mp hT).1
      rw [hpush hT, hν₁_zero, zero_add] at h1
      exact (ENNReal.ofReal_le_ofReal hy.le).trans ((hg_eq y).symm ▸ h1)
  have hlecam := leCam_compl_add_le (iidSampleMeasure n ν₀) (iidSampleMeasure n ν₁) hs
    (by norm_num) (exp_separation_hellinger_lower ha hn σ₀ j₀ hr0 hr).2
  rw [show (1 - (1 / 4 : ℝ) ^ 2) = 15 / 16 by norm_num] at hlecam
  have h2δ : 2 * δ ≤ rvalid n μ ν₀ T_hat + rvalid n μ ν₁ T_hat :=
    (show 2 * δ = ENNReal.ofReal ((m₀ / 2) ^ 2) * ENNReal.ofReal (1 - √(15 / 16)) by
      dsimp [δ]; rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring).trans_le
      (((mul_le_mul_right hlecam _).trans_eq (mul_add _ _ _)).trans (add_le_add h0_bound h1_bound))
  have hsup (σ : Fin n → Bool) : rvalid n μ (expTargetMeasure a n σ r) T_hat ≤
      ⨆ (ν : Measure E2) (_ : ν ∈ expTargetClass a n r), rvalid n μ ν T_hat :=
    le_iSup₂ (f := fun ν _ ↦ rvalid n μ ν T_hat) _ ⟨σ, rfl⟩
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp
    (h2δ.trans ((add_le_add (hsup σ₀) (hsup σ₁)).trans_eq (two_mul _).symm))

/-- **Exponential separation between OT-map and valid-map minimax risks**
(`\label{thm:exponential-separation}`): for any `a > 0`, there exist constants `c_ot, c_ratio > 0`
and `N₀ = 2` such that for all `n ≥ N₀` and `0 < r ≤ expRadiusBound a * expEps n * expTheta n`:
1. `ENNReal.ofReal c_ot ≤ otminimaxrisk n μ 𝔑` and `otminimaxrisk n μ 𝔑 < ⊤`;
2. `0 < validminimaxrisk n μ 𝔑 ≤ ENNReal.ofReal (4 * Real.exp (-2 * (n : ℝ)))`;
3. `c_ratio * Real.exp (2 * (n : ℝ)) ≤
     (otminimaxrisk n μ 𝔑).toReal / (validminimaxrisk n μ 𝔑).toReal`. -/
theorem exponential_separation {a : ℝ} (ha : 0 < a) :
    ∃ (c_ot c_ratio : ℝ) (N₀ : ℕ), 0 < c_ot ∧ 0 < c_ratio ∧
      ∀ (n : ℕ), N₀ ≤ n → ∀ (r : ℝ), 0 < r → r ≤ expRadiusBound a * expEps n * expTheta n →
        let μ := expSourceMeasure n r
        let 𝔑 := expTargetClass a n r
        ENNReal.ofReal c_ot ≤ otminimaxrisk n μ 𝔑 ∧ otminimaxrisk n μ 𝔑 < ⊤ ∧
          0 < validminimaxrisk n μ 𝔑 ∧
          validminimaxrisk n μ 𝔑 ≤ ENNReal.ofReal (4 * Real.exp (-2 * (n : ℝ))) ∧
          c_ratio * Real.exp (2 * (n : ℝ)) ≤
            (otminimaxrisk n μ 𝔑).toReal / (validminimaxrisk n μ 𝔑).toReal := by
  let c_ot : ℝ := ((1 - √(15 / 16)) / 2) * a ^ 2
  have hsqrt_lt : √(15 / 16 : ℝ) < 1 := (Real.sqrt_lt' one_pos).mpr (by norm_num)
  have hc_ot_pos : 0 < c_ot := by dsimp [c_ot]; positivity
  refine ⟨c_ot, c_ot / 4, 2, hc_ot_pos, by positivity, fun n hn r hr0 hr ↦ ?_⟩
  have hot_lb := exp_otminimaxrisk_lower ha hn hr0 hr
  have hot_top := exp_otminimaxrisk_lt_top ha hn hr0 hr
  have hvalid_pos := exp_validminimaxrisk_pos ha hn hr0 hr
  have hvalid_ub := exp_validminimaxrisk_upper ha hn hr0 hr
  refine ⟨hot_lb, hot_top, hvalid_pos, hvalid_ub, ?_⟩
  rw [show c_ot / 4 * Real.exp (2 * (n : ℝ)) = c_ot / (4 * Real.exp (-2 * (n : ℝ))) by
    rw [show (-2 * (n : ℝ)) = -(2 * (n : ℝ)) by ring, Real.exp_neg]; field_simp]
  exact div_le_div₀ ENNReal.toReal_nonneg
    ((ENNReal.toReal_ofReal hc_ot_pos.le).symm.trans_le (ENNReal.toReal_mono hot_top.ne hot_lb))
    (ENNReal.toReal_pos hvalid_pos.ne' (lt_of_le_of_lt hvalid_ub ENNReal.ofReal_lt_top).ne)
    (ENNReal.toReal_le_of_le_ofReal (by positivity) hvalid_ub)

end ExponentialSeparationTheorem

end Papers.arxiv_2606_30574

end
