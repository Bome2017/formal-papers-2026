module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.RadialLpImproving

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Radial `L^p → L^∞` Improving Estimates for `R_α`

Formalizes Section 5 Question 3, Theorem 5.5, Theorem 5.6, Example 5.7, and Remark 5.8
of Datta, Deshmukh, and Kumar (`arXiv:2610.39502v1`), under standard Lean axioms. Theorem 5.6
assumes `0 < ν₁` when `p = (μ₁ + n) / α` (lines 868 & 948, where line 820 truncates the clause).
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal Interval Manifold Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Radial `L^p → L^∞` Boundedness Predicate and Condition `(5.10)` -/

/-- Radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness inequality
for `E`-valued functions. -/
def RadialLInfinityBound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ ν₁ ν₂ p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {f : HypSpace m → E}, IsRadialHyp f →
    MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
    eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
      (xiKMeasure m k hk) ≤ ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f

theorem radialLInfinityBound_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ ν₁ ν₂ p : ℝ) :
    RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p ↔ ∃ C : ℝ, 0 < C ∧
      ∀ {f : HypSpace m → E}, IsRadialHyp f → MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤ ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f :=
  Iff.rfl

/-- Necessary and sufficient exponent condition for radial
`L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness, with `n = m + 1`. -/
def RadialLInfinityCond (m : ℕ) (α μ₁ μ₂ ν₁ ν₂ p : ℝ) : Prop :=
  0 ≤ ν₁ ∧ (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - α ≤ ν₁ ∧
    ν₁ + ν₂ ≤ (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p

theorem radialLInfinityCond_def (m : ℕ) (α μ₁ μ₂ ν₁ ν₂ p : ℝ) :
    RadialLInfinityCond m α μ₁ μ₂ ν₁ ν₂ p ↔ 0 ≤ ν₁ ∧ (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - α ≤ ν₁ ∧
      ν₁ + ν₂ ≤ (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p := Iff.rfl

theorem radialLInfinityCond_iff_max (m : ℕ) (α μ₁ μ₂ ν₁ ν₂ p : ℝ) :
    RadialLInfinityCond m α μ₁ μ₂ ν₁ ν₂ p ↔ max 0 ((μ₁ + ((m + 1 : ℕ) : ℝ)) / p - α) ≤ ν₁ ∧
      ν₁ + ν₂ ≤ (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p := by
  simp only [RadialLInfinityCond, max_le_iff, and_assoc]

/-! ### 2. Elementary Comparison, Shell, and Exponent Helpers -/

private lemma rpow_le_max_rpow_mul (a b x y s : ℝ) (ha : 0 < a) (hy : 0 < y)
    (hlo : a * y ≤ x) (hhi : x ≤ b * y) : x ^ s ≤ max (a ^ s) (b ^ s) * y ^ s := by
  have hx : 0 < x := lt_of_lt_of_le (mul_pos ha hy) hlo
  by_cases hs : 0 ≤ s
  · exact ((Real.rpow_le_rpow hx.le hhi hs).trans_eq (Real.mul_rpow (by nlinarith) hy.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _))
  · exact ((Real.rpow_le_rpow_of_nonpos (mul_pos ha hy) hlo (le_of_not_ge hs)).trans_eq
      (Real.mul_rpow ha.le hy.le)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))

private lemma min_rpow_mul_le (a b x y s : ℝ) (ha : 0 < a) (hy : 0 < y)
    (hlo : a * y ≤ x) (hhi : x ≤ b * y) : min (a ^ s) (b ^ s) * y ^ s ≤ x ^ s := by
  have hx : 0 < x := lt_of_lt_of_le (mul_pos ha hy) hlo
  by_cases hs : 0 ≤ s
  · exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hy.le _)).trans_eq
      (Real.mul_rpow ha.le hy.le).symm).trans (Real.rpow_le_rpow (mul_pos ha hy).le hlo hs)
  · exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hy.le _)).trans_eq
      (Real.mul_rpow (by nlinarith) hy.le).symm).trans
      (Real.rpow_le_rpow_of_nonpos hx hhi (le_of_not_ge hs))

private lemma rpow_le_max_of_mem (a b x s : ℝ) (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    x ^ s ≤ max (a ^ s) (b ^ s) := by
  simpa [Real.one_rpow] using rpow_le_max_rpow_mul a b x 1 s ha one_pos (by simpa) (by simpa)

private lemma min_le_rpow_of_mem (a b x s : ℝ) (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    min (a ^ s) (b ^ s) ≤ x ^ s := by
  simpa [Real.one_rpow] using min_rpow_mul_le a b x 1 s ha one_pos (by simpa) (by simpa)

private lemma rpow_le_rpow_max_zero {s b : ℝ} (e : ℝ) (hs1 : 1 ≤ s) (hsb : s ≤ b) :
    s ^ e ≤ b ^ max 0 e :=
  (Real.rpow_le_rpow_of_exponent_le hs1 (le_max_right _ _)).trans
    (Real.rpow_le_rpow (by linarith) hsb (le_max_left _ _))

private lemma shell_rpow_mul_le (a₁ b₁ a₂ b₂ x₁ x₂ y₁ y₂ e₁ e₂ : ℝ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (h1 : a₁ * y₁ ≤ x₁ ∧ x₁ ≤ b₁ * y₁)
    (h2 : a₂ * y₂ ≤ x₂ ∧ x₂ ≤ b₂ * y₂) :
    x₁ ^ e₁ * x₂ ^ e₂ ≤
      max (a₁ ^ e₁) (b₁ ^ e₁) * max (a₂ ^ e₂) (b₂ ^ e₂) * (y₁ ^ e₁ * y₂ ^ e₂) := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le (mul_pos ha₂ hy₂) h2.1
  exact (mul_le_mul (rpow_le_max_rpow_mul a₁ b₁ x₁ y₁ e₁ ha₁ hy₁ h1.1 h1.2)
    (rpow_le_max_rpow_mul a₂ b₂ x₂ y₂ e₂ ha₂ hy₂ h2.1 h2.2)
    (Real.rpow_nonneg hx₂.le _) (by positivity)).trans_eq (by ring)

private lemma shell_min_rpow_mul_le (a₁ b₁ a₂ b₂ x₁ x₂ y₁ y₂ e₁ e₂ : ℝ) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (h1 : a₁ * y₁ ≤ x₁ ∧ x₁ ≤ b₁ * y₁)
    (h2 : a₂ * y₂ ≤ x₂ ∧ x₂ ≤ b₂ * y₂) :
    min (a₁ ^ e₁) (b₁ ^ e₁) * min (a₂ ^ e₂) (b₂ ^ e₂) * (y₁ ^ e₁ * y₂ ^ e₂) ≤
      x₁ ^ e₁ * x₂ ^ e₂ := by
  have hx₁ : 0 < x₁ := lt_of_lt_of_le (mul_pos ha₁ hy₁) h1.1
  have hb₂ : 0 ≤ b₂ := by nlinarith [mul_pos ha₂ hy₂, h2.1, h2.2]
  exact (mul_le_mul (min_rpow_mul_le a₁ b₁ x₁ y₁ e₁ ha₁ hy₁ h1.1 h1.2)
    (min_rpow_mul_le a₂ b₂ x₂ y₂ e₂ ha₂ hy₂ h2.1 h2.2)
    (mul_nonneg (le_min (Real.rpow_nonneg ha₂.le _) (Real.rpow_nonneg hb₂ _))
      (Real.rpow_nonneg hy₂.le _)) (Real.rpow_nonneg hx₁.le _)).trans_eq' (by ring)

private lemma exponent_le_of_forall_Ioo_small {c C e₁ e₂ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), c * δ ^ e₁ ≤ C * δ ^ e₂) : e₂ ≤ e₁ := by
  by_contra! hlt
  have hd : 0 < e₂ - e₁ := sub_pos.mpr hlt
  let δ := min (1 / 8) ((c / (2 * C)) ^ (1 / (e₂ - e₁)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hdiv : c / C ≤ δ ^ (e₂ - e₁) := by
    have hbd := h δ ⟨hδ0, (min_le_left _ _).trans_lt (by norm_num)⟩
    rw [Real.rpow_sub hδ0, le_div_iff₀ (Real.rpow_pos_of_pos hδ0 _), div_mul_eq_mul_div,
      div_le_iff₀ hC]; linarith
  have hpow : δ ^ (e₂ - e₁) ≤ c / (2 * C) :=
    (Real.rpow_le_rpow hδ0.le (min_le_right _ _) hd.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one])
  have hbad := hdiv.trans hpow
  rw [div_le_div_iff₀ hC (by positivity)] at hbad; nlinarith

private lemma exponent_le_of_forall_Ici_large {c C e₁ e₂ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ R : ℝ, 4 ≤ R → c * R ^ e₁ ≤ C * R ^ e₂) : e₁ ≤ e₂ := by
  have hle := exponent_le_of_forall_Ioo_small hc hC (e₁ := -e₁) (e₂ := -e₂) fun δ hδ ↦ by
    have hR := h δ⁻¹ (by rw [← one_div, le_div_iff₀ hδ.1]; linarith [hδ.2])
    rwa [Real.inv_rpow hδ.1.le, Real.inv_rpow hδ.1.le, ← Real.rpow_neg hδ.1.le,
      ← Real.rpow_neg hδ.1.le] at hR
  linarith

private lemma rpow_sq_mul {x a : ℝ} (hx : 0 < x) : (x ^ 2) ^ a = x ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Nat.cast_ofNat]

private lemma exists_unit_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ e₀ : E, ‖e₀‖ = 1 := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  exact ⟨‖e‖⁻¹ • e, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]⟩

private lemma setLIntegral_split (S A B : Set ℝ) (c : ℝ) (f : ℝ → ℝ≥0∞)
    (hS : S ⊆ (A ∪ {c}) ∪ B) : ∫⁻ t in S, f t ≤ (∫⁻ t in A, f t) + ∫⁻ t in B, f t :=
  (lintegral_mono_set hS).trans ((lintegral_union_le f _ _).trans (add_le_add
    ((lintegral_union_le f _ _).trans_eq
      (by rw [setLIntegral_measure_zero _ _ (measure_singleton c), add_zero])) le_rfl))

private lemma setLIntegral_Ioi_split {b : ℝ} (s : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi s, f t ≤ (∫⁻ t in Ioo s b, f t) + ∫⁻ t in Ioi b, f t :=
  setLIntegral_split _ _ _ b f fun t (ht : s < t) ↦ by
    rcases lt_trichotomy t b with h | rfl | h <;> simp_all

private lemma setLIntegral_Ioo_split {a c b : ℝ} (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioo a b, f t ≤ (∫⁻ t in Ioo a c, f t) + ∫⁻ t in Ioo c b, f t :=
  setLIntegral_split _ _ _ c f fun t ⟨h1, h2⟩ ↦ by
    rcases lt_trichotomy t c with h | rfl | h <;> simp_all

private lemma lintegral_shift_sub (a : ℝ) (S T : Set ℝ) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hST : ∀ t, t ∈ S ↔ t - a ∈ T) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in S, g (t - a) = ∫⁻ u in T, g u := by
  have heq : S.indicator (fun t ↦ g (t - a)) = fun t ↦ T.indicator g (t + (-a)) :=
    funext fun t ↦ by
      rw [← sub_eq_add_neg]; by_cases ht : t ∈ S
      · rw [indicator_of_mem ht, indicator_of_mem ((hST t).mp ht)]
      · rw [indicator_of_notMem ht, indicator_of_notMem (mt (hST t).mpr ht)]
  rw [← lintegral_indicator hS, heq, lintegral_add_right_eq_self _ (-a), lintegral_indicator hT]

private lemma lintegral_Ioo_sub_rpow {a b s : ℝ} (hab : a ≤ b) (hs : -1 < s) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal ((t - a) ^ s) =
      ENNReal.ofReal ((b - a) ^ (s + 1) / (s + 1)) := by
  rw [lintegral_shift_sub a (Ioo a b) (Ioo 0 (b - a)) measurableSet_Ioo measurableSet_Ioo
    (fun _ ↦ ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩) (fun u ↦ ENNReal.ofReal (u ^ s))]
  exact TauCeti.lintegral_ofReal_rpow_Ioo hs (sub_nonneg.mpr hab)

private lemma lintegral_Ioo_sub_rpow_mul_le {a b s C : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hs : -1 < s)
    (hC : 0 ≤ C) (hf : ∀ t ∈ Ioo a b, f t ≤ C * (t - a) ^ s) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (f t) ≤
      ENNReal.ofReal (C * ((b - a) ^ (s + 1) / (s + 1))) := by
  refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal (hf t ht)).trans
    ?_
  rw [setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ENNReal.ofReal_mul hC,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_sub_rpow hab hs,
    ← ENNReal.ofReal_mul hC]

private lemma lintegral_Ioi_sub_rpow_of_lt {a c s : ℝ} (hac : a < c) (hs : s < -1) :
    ∫⁻ t in Ioi c, ENNReal.ofReal ((t - a) ^ s) =
      ENNReal.ofReal (-(c - a) ^ (s + 1) / (s + 1)) := by
  rw [lintegral_shift_sub a (Ioi c) (Ioi (c - a)) measurableSet_Ioi measurableSet_Ioi
    (fun _ ↦ ⟨fun h ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp h]),
      fun h ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp h])⟩) (fun u ↦ ENNReal.ofReal (u ^ s))]
  exact TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hs (sub_pos.mpr hac)

private abbrev radialShell {E : Type*} [SMul ℝ E] (m : ℕ) (a b : ℝ) (e₀ : E) : HypSpace m → E :=
  radialHypOf m (fun t ↦ (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t • e₀)

private lemma sinh_rpow_eq_cosh_sq_sub_one {d ν₁ : ℝ} (hd : 0 ≤ d) :
    Real.sinh d ^ ν₁ = (Real.cosh d ^ 2 - 1) ^ (ν₁ / 2) := by
  rw [show Real.cosh d ^ 2 - 1 = Real.sinh d ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq d],
    ← Real.rpow_natCast (Real.sinh d) 2, ← Real.rpow_mul (Real.sinh_nonneg_iff.mpr hd),
    Nat.cast_ofNat, mul_div_assoc', mul_div_cancel_left₀ _ two_ne_zero]

private lemma cosh_mem_Ioo_of_arcosh {s₁ s₂ d : ℝ} (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (h1 : Real.arcosh s₁ < d) (h2 : d < Real.arcosh s₂) : Real.cosh d ∈ Ioo s₁ s₂ :=
  ⟨(Real.cosh_arcosh hs₁).symm.trans_lt (Real.cosh_strictMonoOn (Real.arcosh_nonneg hs₁)
      ((Real.arcosh_nonneg hs₁).trans h1.le) h1),
    (Real.cosh_strictMonoOn ((Real.arcosh_nonneg hs₁).trans h1.le)
      (Real.arcosh_nonneg (hs₁.trans hs₁₂)) h2).trans_eq (Real.cosh_arcosh (hs₁.trans hs₁₂))⟩

private lemma mul_rpow_add_one_div (C A x e p : ℝ) (hA : 0 ≤ A) (hx : 0 < x) :
    C * (A * x ^ e * x) ^ (1 / p) = (C * A ^ (1 / p)) * x ^ ((e + 1) / p) := by
  rw [mul_assoc A, show x ^ e * x = x ^ (e + 1) by rw [Real.rpow_add hx, Real.rpow_one],
    Real.mul_rpow hA (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le, mul_assoc C, mul_one_div]

private abbrev RadialLInfWitness (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ ν₁ ν₂ p C : ℝ) : Prop :=
  ∀ {f : HypSpace m → E}, IsRadialHyp f → MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂ f →
    eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤ ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ f

private lemma lt_max_rpow_left {a b e : ℝ} (ha : 0 < a) : 0 < max (a ^ e) (b ^ e) :=
  lt_max_of_lt_left (Real.rpow_pos_of_pos ha _)

private lemma radialShell_LInfinity_test_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p C : ℝ}
    (hC_pos : 0 < C) (hp : 0 < p) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (hC : RadialLInfWitness E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p C) (a b s₁ s₂ M_p S_hi L₀ W_lo : ℝ)
    (ha : 1 < a) (hab : a < b) (hs₁ : 1 ≤ s₁) (hs₁₂ : s₁ < s₂) (hs₂a : s₂ ≤ a)
    (hM_p : 0 ≤ M_p) (hS_hi : 0 < S_hi) (hL₀ : 0 ≤ L₀)
    (hp_bd : ∀ t ∈ Ioo a b, (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂ ≤ M_p)
    (hS_bd : ∀ s ∈ Ioo s₁ s₂, s ^ (α - 1) ≤ S_hi)
    (hL_bd : ∀ s ∈ Ioo s₁ s₂, ∀ t ∈ Ioo a b, L₀ ≤ (t ^ 2 - s ^ 2) ^ (α / 2 - 1))
    (hW_bd : ∀ s ∈ Ioo s₁ s₂, W_lo ≤ (s ^ 2 - 1) ^ (ν₁ / 2) * s ^ ν₂) :
    W_lo * ((sphereArea k / S_hi) * L₀ * (b - a)) ≤
      C * (sphereArea (m + 1) * M_p * (b - a)) ^ (1 / p) := by
  have hsp_k := (sphereArea_pos hk1).le; have hsp_m1 := (sphereArea_pos (Nat.le_add_left 1 m)).le
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsm : StronglyMeasurable (fun t : ℝ ↦ (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t • e₀) :=
    (measurable_one.indicator measurableSet_Ioo).stronglyMeasurable.smul stronglyMeasurable_const
  have hf_norm : weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialShell m a b e₀) ≤
      ENNReal.ofReal ((sphereArea (m + 1) * M_p * (b - a)) ^ (1 / p)) := by
    rw [weightedELpNormHyp_radialHypOf hp μ₁ μ₂ hsm]
    have hint_le : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (‖(Ioo a b).indicator
        (fun _ ↦ (1 : ℝ)) t • e₀‖ ^ p) * ENNReal.ofReal ((t ^ 2 - 1) ^
          ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) ≤ ENNReal.ofReal (M_p * (b - a)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine (lintegral_mono (g := (Ioo a b).indicator fun _ ↦ ENNReal.ofReal M_p) fun t ↦
        ?_).trans_eq (by rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const,
          Real.volume_Ioo, mul_comm, ← ENNReal.ofReal_mul hba.le, mul_comm (b - a)])
      by_cases ht : t ∈ Ioo a b
      · simpa [ht, ha.trans ht.1, he₀] using ENNReal.ofReal_le_ofReal (hp_bd t ht)
      · by_cases ht1 : (1 : ℝ) < t <;> simp [ht, ht1, hp.ne']
    refine (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hint_le bot_le)
      (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hsp_m1, ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have hlow := le_eLpNorm_top_xiKMeasure_of_pos_measure hk
    (measurableSet_Ioo.preimage (measurable_distOriginXiK m k))
    (xiKMeasure_distOriginXiK_Ioo_pos hk (Real.arcosh_nonneg hs₁)
      ((Real.arcosh_lt_arcosh (by linarith) (by linarith)).mpr hs₁₂))
    (φ := fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α (radialShell m a b e₀) ξ)
    (L := W_lo * ((sphereArea k / S_hi) * L₀ * (b - a))) fun ξ hξU ↦ by
      set s := Real.cosh (distOriginXiK ξ)
      have hs_mem : s ∈ Ioo s₁ s₂ := cosh_mem_Ioo_of_arcosh hs₁ hs₁₂.le hξU.1 hξU.2
      have hsa : s < a := lt_of_lt_of_le hs_mem.2 hs₂a; have hsq1 : 1 ≤ s := Real.one_le_cosh _
      have hint_real : IntegrableOn (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1)) (Ioo a b) :=
        (((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t ht ↦ Or.inl
          (by dsimp; rw [mem_Icc] at ht; nlinarith [ht.1, hsa, hsq1])).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hmono : L₀ * (b - a) ≤ ∫ t in Ioo a b, (t ^ 2 - s ^ 2) ^ (α / 2 - 1) := by
        simpa [Real.volume_real_Ioo_of_le hab.le, mul_comm] using setIntegral_mono_on
          (integrableOn_const measure_Ioo_lt_top.ne) hint_real measurableSet_Ioo (hL_bd s hs_mem)
      have hpref_pos : 0 ≤ sphereArea k / s ^ (α - 1) :=
        div_nonneg hsp_k (Real.rpow_nonneg (by linarith) _)
      have hK_le : (sphereArea k / S_hi) * L₀ * (b - a) ≤
          ‖weightedKPlaneTransform hk1 α (radialShell m a b e₀) ξ‖ := by
        rw [weightedKPlaneTransform_radialHypOf hk1 α hsm ξ,
          show (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1) •
            ((Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t • e₀)) = fun t ↦
            ((Ioo a b).indicator (fun t ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1)) t) • e₀ from
            funext fun t ↦ by by_cases ht : t ∈ Ioo a b <;> simp [ht],
          integral_smul_const, setIntegral_indicator measurableSet_Ioo,
          show Ioi s ∩ Ioo a b = Ioo a b from inter_eq_right.mpr fun t ht ↦ lt_trans hsa ht.1,
          smul_smul, norm_smul, he₀, mul_one, Real.norm_of_nonneg (mul_nonneg hpref_pos
            ((mul_nonneg hL₀ hba.le).trans hmono)), mul_assoc (sphereArea k / S_hi)]
        exact mul_le_mul (div_le_div_of_nonneg_left hsp_k
          (Real.rpow_pos_of_pos (Real.cosh_pos _) _) (hS_bd s hs_mem))
          hmono (mul_nonneg hL₀ hba.le) hpref_pos
      rw [norm_smul, Real.norm_of_nonneg (xiKWeight_nonneg _ _ _), xiKWeight_def,
        sinh_rpow_eq_cosh_sq_sub_one (distOriginXiK_nonneg ξ)]
      exact mul_le_mul (hW_bd s hs_mem) hK_le (by positivity)
        (mul_nonneg (Real.rpow_nonneg (by nlinarith [hsq1]) _) (by positivity))
  have htot := hlow.trans ((hC (isRadialHyp_radialHypOf m _)
    (hf_norm.trans_lt ENNReal.ofReal_lt_top)).trans (mul_le_mul_of_nonneg_left hf_norm bot_le))
  rw [← ENNReal.ofReal_mul hC_pos.le] at htot
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

/-! ### 3. Theorem 5.5 (Necessity) and Example 5.7 -/

private lemma lpLInfinityNecessary_nu1_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p C : ℝ}
    (hC_pos : 0 < C) (hp : 0 < p) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (hC : RadialLInfWitness E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p C) : 0 ≤ ν₁ := by
  by_contra! hν₁
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  let e_m := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  let M_p := max ((3 : ℝ) ^ e_m) ((8 : ℝ) ^ e_m) * max ((2 : ℝ) ^ μ₂) ((3 : ℝ) ^ μ₂)
  let c_0 := min ((1 : ℝ) ^ ν₂) ((3 / 2 : ℝ) ^ ν₂) * ((sphereArea k /
    (3 / 2 : ℝ) ^ max 0 (α - 1)) * min ((7 / 4 : ℝ) ^ (α / 2 - 1)) ((8 : ℝ) ^ (α / 2 - 1)))
  have hc0_pos : 0 < c_0 := by positivity
  let target := (C * (sphereArea (m + 1) * M_p) ^ (1 / p) + 1) / c_0
  let δ := min (1 / 8) ((target ^ (2 / ν₁)) / 3)
  have hδ0 : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hbd := radialShell_LInfinity_test_ineq hk1 hk hC_pos hp e₀ he₀ hC 2 3 1 (1 + δ) M_p
    ((3 / 2 : ℝ) ^ max 0 (α - 1)) (min ((7 / 4 : ℝ) ^ (α / 2 - 1)) ((8 : ℝ) ^ (α / 2 - 1)))
    ((3 * δ) ^ (ν₁ / 2) * min ((1 : ℝ) ^ ν₂) ((3 / 2 : ℝ) ^ ν₂))
    (by norm_num) (by norm_num) le_rfl (by linarith) (by linarith) (by positivity) (by positivity)
    (by positivity)
    (fun t ht ↦ by
      simpa only [Real.one_rpow, mul_one, e_m, M_p] using shell_rpow_mul_le 3 8 2 3
        (t ^ 2 - 1) t 1 1 e_m μ₂ zero_lt_three zero_lt_two one_pos one_pos
        ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun s hs ↦ rpow_le_rpow_max_zero (α - 1) hs.1.le (by linarith [hs.2, hδ_lt]))
    (fun s hs t ht ↦ min_le_rpow_of_mem (7 / 4) 8 (t ^ 2 - s ^ 2) (α / 2 - 1) (by norm_num)
      (by nlinarith [hs.1, hs.2, ht.1, hδ_lt]) (by nlinarith [hs.1, hs.2, ht.1, ht.2]))
    (fun s hs ↦ mul_le_mul (Real.rpow_le_rpow_of_nonpos (by nlinarith [hs.1])
        (by nlinarith [hs.1, hs.2, hδ_lt]) (by linarith))
      (min_le_rpow_of_mem 1 (3 / 2) s ν₂ zero_lt_one hs.1.le (by linarith [hs.2, hδ_lt]))
      (by positivity) (Real.rpow_nonneg (by nlinarith [hs.1]) _))
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity)
    (show 3 * δ ≤ target ^ (2 / ν₁) by linarith [min_le_right (1 / 8) ((target ^ (2 / ν₁)) / 3)])
    (by linarith : ν₁ / 2 ≤ 0)
  rw [← Real.rpow_mul (by positivity), show (2 / ν₁) * (ν₁ / 2) = 1 by field_simp [hν₁.ne],
    Real.rpow_one] at h2
  have hmul := mul_le_mul_of_nonneg_right h2 hc0_pos.le
  dsimp [target] at hmul; rw [div_mul_cancel₀ _ hc0_pos.ne'] at hmul
  rw [show (3 : ℝ) - 2 = 1 by norm_num] at hbd; simp only [mul_one] at hbd
  rw [mul_assoc] at hbd; dsimp [c_0] at hmul; linarith

private lemma lpLInfinityNecessary_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p C : ℝ}
    (hC_pos : 0 < C) (hp : 0 < p) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (hC : RadialLInfWitness E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p C) :
    (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - α ≤ ν₁ := by
  let nR : ℝ := ((m + 1 : ℕ) : ℝ); let e_m := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  let M_p := max ((2 : ℝ) ^ e_m) ((6 : ℝ) ^ e_m) * max ((1 : ℝ) ^ μ₂) ((2 : ℝ) ^ μ₂)
  let C_p := (sphereArea (m + 1) * M_p) ^ (1 / p); let S_0 := (2 : ℝ) ^ max 0 (α - 1)
  let L_0 := min ((1 : ℝ) ^ (α / 2 - 1)) ((6 : ℝ) ^ (α / 2 - 1))
  let w_0 := min ((1 / 2 : ℝ) ^ (ν₁ / 2)) ((2 : ℝ) ^ (ν₁ / 2)) * min ((1 : ℝ) ^ ν₂) ((2 : ℝ) ^ ν₂)
  let K_0 := w_0 * (sphereArea k / S_0 * L_0)
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  have h1 := exponent_le_of_forall_Ioo_small (c := K_0) (C := C * C_p) (e₁ := ν₁ / 2 + α / 2)
    (e₂ := (μ₁ + nR) / (2 * p)) (by positivity) (by positivity) fun δ ⟨hδ0, hδ_lt⟩ ↦ by
      have hbd := radialShell_LInfinity_test_ineq hk1 hk hC_pos hp e₀ he₀ hC
        (1 + δ) (1 + 2 * δ) (1 + δ / 4) (1 + δ / 2) (M_p * δ ^ e_m) S_0 (L_0 * δ ^ (α / 2 - 1))
        (w_0 * δ ^ (ν₁ / 2)) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by positivity) (by positivity) (by positivity)
        (fun t ht ↦ by
          simpa only [Real.one_rpow, mul_one, e_m, M_p] using shell_rpow_mul_le 2 6 1 2
            (t ^ 2 - 1) t δ 1 e_m μ₂ zero_lt_two zero_lt_one hδ0 one_pos
            ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2, hδ_lt]⟩
            ⟨by linarith [ht.1], by linarith [ht.2, hδ_lt]⟩)
        (fun s hs ↦ rpow_le_rpow_max_zero (α - 1) (by linarith [hs.1]) (by linarith [hs.2, hδ_lt]))
        (fun s hs t ht ↦ min_rpow_mul_le 1 6 (t ^ 2 - s ^ 2) δ (α / 2 - 1) zero_lt_one hδ0
          (by nlinarith [hs.1, hs.2, ht.1, hδ_lt]) (by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ_lt]))
        (fun s hs ↦ by
          simpa only [Real.one_rpow, mul_one, w_0] using shell_min_rpow_mul_le (1 / 2) 2 1 2
            (s ^ 2 - 1) s δ 1 (ν₁ / 2) ν₂ (by norm_num) zero_lt_one hδ0 one_pos
            ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2, hδ_lt]⟩
            ⟨by linarith [hs.1], by linarith [hs.2, hδ_lt]⟩)
      have hL_eq : w_0 * δ ^ (ν₁ / 2) * (sphereArea k / S_0 * (L_0 * δ ^ (α / 2 - 1)) * δ) =
          K_0 * δ ^ (ν₁ / 2 + α / 2) := by
        rw [show ν₁ / 2 + α / 2 = ν₁ / 2 + (α / 2 - 1) + 1 by ring, Real.rpow_add hδ0,
          Real.rpow_add hδ0, Real.rpow_one]; dsimp [K_0]; ring
      have hR_eq := mul_rpow_add_one_div C (sphereArea (m + 1) * M_p) δ e_m p (by positivity) hδ0
      rw [show (e_m + 1) / p = (μ₁ + nR) / (2 * p) by dsimp [e_m, nR]; push_cast; ring,
        mul_assoc (sphereArea (m + 1))] at hR_eq
      rw [show 1 + 2 * δ - (1 + δ) = δ by ring] at hbd; linarith [hbd, hL_eq, hR_eq]
  linarith [show (μ₁ + nR) / (2 * p) = (μ₁ + ((m + 1 : ℕ) : ℝ)) / p / 2 by dsimp [nR]; ring]

private lemma lpLInfinityNecessary_large {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p C : ℝ}
    (hC_pos : 0 < C) (hp : 0 < p) (e₀ : E) (he₀ : ‖e₀‖ = 1)
    (hC : RadialLInfWitness E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p C) :
    ν₁ + ν₂ ≤ (μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1) / p := by
  let nR : ℝ := ((m + 1 : ℕ) : ℝ); let e_m := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  let M_p := max ((3 : ℝ) ^ e_m) ((9 : ℝ) ^ e_m) * max ((2 : ℝ) ^ μ₂) ((3 : ℝ) ^ μ₂)
  let C_p := (sphereArea (m + 1) * M_p) ^ (1 / p)
  let S_0 := max ((1 : ℝ) ^ (α - 1)) ((3 / 2 : ℝ) ^ (α - 1))
  let L_0 := min ((7 / 4 : ℝ) ^ (α / 2 - 1)) ((9 : ℝ) ^ (α / 2 - 1))
  let w_0 := min ((1 / 2 : ℝ) ^ (ν₁ / 2)) ((9 / 4 : ℝ) ^ (ν₁ / 2)) *
    min ((1 : ℝ) ^ ν₂) ((3 / 2 : ℝ) ^ ν₂)
  let K_0 := w_0 * (sphereArea k / S_0 * L_0)
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  refine exponent_le_of_forall_Ici_large (c := K_0) (C := C * C_p) (e₁ := ν₁ + ν₂)
    (e₂ := (μ₁ + μ₂ + nR - 1) / p) (by positivity) (by positivity) fun R hR ↦ ?_
  have hR0 : 0 < R := by linarith
  have hbd := radialShell_LInfinity_test_ineq hk1 hk hC_pos hp e₀ he₀ hC (2 * R) (3 * R) R
    (3 * R / 2) (M_p * R ^ (2 * e_m + μ₂)) (S_0 * R ^ (α - 1)) (L_0 * R ^ (α - 2))
    (w_0 * R ^ (ν₁ + ν₂)) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by positivity) (by positivity) (by positivity)
    (fun t ht ↦ by
      have h := shell_rpow_mul_le 3 9 2 3 (t ^ 2 - 1) t (R ^ 2) R e_m μ₂ zero_lt_three
        zero_lt_two (sq_pos_of_pos hR0) hR0 ⟨by nlinarith [ht.1, hR],
          by nlinarith [ht.1, ht.2, hR]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rwa [rpow_sq_mul hR0, ← Real.rpow_add hR0] at h)
    (fun s hs ↦ rpow_le_max_rpow_mul 1 (3 / 2) s R (α - 1) zero_lt_one hR0
      (by linarith [hs.1]) (by linarith [hs.2]))
    (fun s hs t ht ↦ (min_rpow_mul_le (7 / 4) 9 (t ^ 2 - s ^ 2) (R ^ 2) (α / 2 - 1) (by norm_num)
      (sq_pos_of_pos hR0) (by nlinarith [hs.1, hs.2, ht.1, ht.2])
      (by nlinarith [hs.1, hs.2, ht.1, ht.2])).trans_eq' (by rw [rpow_sq_mul hR0]; congr 2; ring))
    (fun s hs ↦ by
      have h := shell_min_rpow_mul_le (1 / 2) (9 / 4) 1 (3 / 2) (s ^ 2 - 1) s (R ^ 2) R (ν₁ / 2) ν₂
        (by norm_num) zero_lt_one (sq_pos_of_pos hR0) hR0 ⟨by nlinarith [hs.1, hR],
          by nlinarith [hs.1, hs.2, hR]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rwa [rpow_sq_mul hR0, show 2 * (ν₁ / 2) = ν₁ by ring, ← Real.rpow_add hR0] at h)
  have hL_eq : w_0 * R ^ (ν₁ + ν₂) * ((sphereArea k / (S_0 * R ^ (α - 1))) *
      (L_0 * R ^ (α - 2)) * R) = K_0 * R ^ (ν₁ + ν₂) := by
    have hS0 : S_0 ≠ 0 := ne_of_gt (by positivity)
    rw [show R ^ (α - 1) = R ^ (α - 2) * R by
        rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add hR0, Real.rpow_one],
      div_mul_eq_div_mul_one_div, mul_assoc (sphereArea k / _)]
    dsimp [K_0]; field_simp [hR0.ne', hS0]
  have hR_eq := mul_rpow_add_one_div C (sphereArea (m + 1) * M_p) R (2 * e_m + μ₂) p
    (by positivity) hR0
  rw [show (2 * e_m + μ₂ + 1) / p = (μ₁ + μ₂ + nR - 1) / p by dsimp [e_m, nR]; push_cast; ring,
    mul_assoc (sphereArea (m + 1))] at hR_eq
  rw [show 3 * R - 2 * R = R by ring] at hbd; linarith [hbd, hL_eq, hR_eq]

/-- Necessary exponent conditions for radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))`
boundedness of `R_α`. -/
theorem lpLInfinityNecessary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p : ℝ} (hp1 : 1 ≤ p)
    (hbd : RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p) :
    RadialLInfinityCond m α μ₁ μ₂ ν₁ ν₂ p := by
  obtain ⟨C, hC_pos, hC⟩ := hbd; obtain ⟨e₀, he₀⟩ := exists_unit_vec (E := E)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  exact ⟨lpLInfinityNecessary_nu1_nonneg hk1 hk hC_pos hp_pos e₀ he₀ @hC,
    lpLInfinityNecessary_small hk1 hk hC_pos hp_pos e₀ he₀ @hC,
    lpLInfinityNecessary_large hk1 hk hC_pos hp_pos e₀ he₀ @hC⟩

/-- Radial annulus lower bound: for `1 ≤ α` and `0 < p`, radial
`L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness requires `2 / α ≤ p`. -/
theorem example5_7_p_ge_two_div_alpha {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p : ℝ} (hα1 : 1 ≤ α) (hp : 0 < p)
    (hbd : RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p) : 2 / α ≤ p := by
  obtain ⟨C, hC_pos, hC⟩ := hbd; obtain ⟨e₀, he₀⟩ := exists_unit_vec (E := E)
  let e_m := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  let M_p := max ((3 : ℝ) ^ e_m) ((6 : ℝ) ^ e_m) * max ((2 : ℝ) ^ μ₂) ((3 : ℝ) ^ μ₂)
  let C_p := (sphereArea (m + 1) * M_p) ^ (1 / p); let S_0 := (2 : ℝ) ^ max 0 (α - 1)
  let L_0 := min ((3 : ℝ) ^ (α / 2 - 1)) ((15 : ℝ) ^ (α / 2 - 1))
  let w_0 := min ((5 / 4 : ℝ) ^ (ν₁ / 2)) ((3 : ℝ) ^ (ν₁ / 2)) *
    min ((3 / 2 : ℝ) ^ ν₂) ((2 : ℝ) ^ ν₂)
  let K_0 := w_0 * (sphereArea k / S_0 * L_0)
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  have hw0_pos : 0 < w_0 := by positivity
  have h1 := exponent_le_of_forall_Ioo_small (c := K_0) (C := C * C_p) (e₁ := α / 2)
    (e₂ := 1 / p) (by positivity) (by positivity) fun δ ⟨hδ0, hδ_lt⟩ ↦ by
      have hbd := radialShell_LInfinity_test_ineq hk1 hk hC_pos hp e₀ he₀ hC 2 (2 + δ)
        (2 - 2 * δ) (2 - δ) M_p S_0 (L_0 * δ ^ (α / 2 - 1)) w_0 (by norm_num) (by linarith)
        (by linarith) (by linarith) (by linarith) (by positivity) (by positivity) (by positivity)
        (fun t ht ↦ by
          simpa only [Real.one_rpow, mul_one, e_m, M_p] using shell_rpow_mul_le 3 6 2 3
            (t ^ 2 - 1) t 1 1 e_m μ₂ zero_lt_three zero_lt_two one_pos one_pos
            ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2, hδ_lt]⟩
            ⟨by linarith [ht.1], by linarith [ht.2, hδ_lt]⟩)
        (fun s hs ↦ rpow_le_rpow_max_zero (α - 1) (by linarith [hs.1, hδ_lt]) (by linarith [hs.2]))
        (fun s hs t ht ↦ min_rpow_mul_le 3 15 (t ^ 2 - s ^ 2) δ (α / 2 - 1) zero_lt_three hδ0
          (by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ_lt])
          (by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ_lt]))
        (fun s hs ↦ by
          simpa only [Real.one_rpow, mul_one, w_0] using shell_min_rpow_mul_le (5 / 4) 3 (3 / 2) 2
            (s ^ 2 - 1) s 1 1 (ν₁ / 2) ν₂ (by norm_num) (by norm_num) one_pos one_pos
            ⟨by nlinarith [hs.1, hδ_lt], by nlinarith [hs.1, hs.2, hδ_lt]⟩
            ⟨by linarith [hs.1, hδ_lt], by linarith [hs.2]⟩)
      have hδp : δ ^ (α / 2) = δ ^ (α / 2 - 1) * δ := by
        conv_lhs => rw [show α / 2 = (α / 2 - 1) + 1 by ring, Real.rpow_add hδ0, Real.rpow_one]
      have hL_eq : w_0 * (sphereArea k / S_0 * (L_0 * δ ^ (α / 2 - 1)) * δ) =
          K_0 * δ ^ (α / 2) := by rw [hδp]; dsimp [K_0]; ring
      have hR_eq : C * (sphereArea (m + 1) * M_p * δ) ^ (1 / p) = (C * C_p) * δ ^ (1 / p) := by
        rw [Real.mul_rpow (by positivity) hδ0.le]; dsimp [C_p]; ring
      rw [show 2 + δ - 2 = δ by ring] at hbd; linarith [hbd, hL_eq, hR_eq]
  rw [div_le_iff₀ (by linarith)]; linarith [(div_le_div_iff₀ hp zero_lt_two).mp h1]

/-! ### 4. Remark 5.8: Failure at `p = 2 / α` for `1 ≤ α < 2` -/

private lemma lintegral_Ioo_rpow_of_pos {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : -1 < s) :
    ∫⁻ u in Ioo a b, ENNReal.ofReal (u ^ s) =
      ENNReal.ofReal ((b ^ (s + 1) - a ^ (s + 1)) / (s + 1)) := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ s) (uIcc a b) := continuousOn_id.rpow_const fun x hx ↦
    Or.inl (by rw [uIcc_of_le hab] at hx; exact (ha.trans_le hx.1).ne')
  rw [← ofReal_integral_eq_lintegral_ofReal (((intervalIntegrable_iff_integrableOn_Ioc_of_le
      hab).mp hcont.intervalIntegrable).mono_set Ioo_subset_Ioc_self)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ Real.rpow_nonneg (ha.trans hu.1).le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inl hs)]

private lemma lintegral_log_sub_two_eq {S : Set ℝ} (hS : MeasurableSet S) (q : ℝ) :
    ∫⁻ t in (fun v : ℝ ↦ 2 + 4 * Real.exp v) '' S,
        ENNReal.ofReal ((t - 2)⁻¹ * (Real.log (4 / (t - 2))) ^ q) =
      ∫⁻ u in Neg.neg '' S, ENNReal.ofReal (u ^ q) := by
  have hSneg : MeasurableSet (Neg.neg '' S) := (show Neg.neg '' S = Neg.neg ⁻¹' S from Set.ext
    fun x ↦ ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩) ▸
      hS.preimage measurable_neg
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hS
    (fun v _ ↦ ((Real.hasDerivAt_exp v).const_mul 4).const_add 2 |>.hasDerivWithinAt)
    (fun _ _ _ _ hxy ↦ by linarith [Real.exp_le_exp.mpr hxy]),
    setLIntegral_congr_fun hS fun v _ ↦ by
      have h4 : 0 < 4 * Real.exp v := by positivity
      rw [show 2 + 4 * Real.exp v - 2 = 4 * Real.exp v by ring, show 4 / (4 * Real.exp v) =
          Real.exp (-v) by rw [div_mul_cancel_left₀ (by norm_num), Real.exp_neg],
        Real.log_exp, ← ENNReal.ofReal_mul h4.le, mul_inv_cancel_left₀ h4.ne'],
    ← lintegral_indicator hS, ← lintegral_neg_eq_self,
    show (fun x ↦ S.indicator (fun x ↦ ENNReal.ofReal ((-x) ^ q)) (-x)) =
      (Neg.neg '' S).indicator (fun u ↦ ENNReal.ofReal (u ^ q)) from funext fun u ↦ by
        by_cases hu : -u ∈ S
        · have hu' : u ∈ Neg.neg '' S := ⟨-u, hu, neg_neg u⟩
          rw [indicator_of_mem hu, indicator_of_mem hu', neg_neg]
        · have hu' : u ∉ Neg.neg '' S := by rintro ⟨v, hv, rfl⟩; exact hu (by simpa using hv)
          rw [indicator_of_notMem hu, indicator_of_notMem hu'], lintegral_indicator hSneg]

private lemma image_two_add_four_exp_Ioo {b : ℝ} :
    (fun v : ℝ ↦ 2 + 4 * Real.exp v) '' Ioo b (-Real.log 8) =
      Ioo (2 + 4 * Real.exp b) (5 / 2) := by
  ext t; simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨v, hv1, hv2⟩ ↦ ⟨by rw [← hv2]; linarith [Real.exp_lt_exp.mpr hv1.1], ?_⟩,
    fun ⟨_, _⟩ ↦ ⟨Real.log ((t - 2) / 4), ⟨?_, ?_⟩,
      by rw [Real.exp_log (by linarith [Real.exp_pos b])]; ring⟩⟩
  · have := (Real.exp_lt_exp.mpr hv1.2).trans_eq (by rw [Real.exp_neg, Real.exp_log (by norm_num)])
    rw [← hv2]; linarith
  · rw [← Real.exp_lt_exp, Real.exp_log (by linarith [Real.exp_pos b])]; linarith
  · rw [← Real.exp_lt_exp, Real.exp_log (by linarith [Real.exp_pos b]), Real.exp_neg,
      Real.exp_log (by norm_num)]; linarith

private lemma image_two_add_four_exp_Iio :
    (fun v : ℝ ↦ 2 + 4 * Real.exp v) '' Iio (-Real.log 8) = Ioo (2 : ℝ) (5 / 2) := by
  ext t; simp only [mem_image, mem_Iio, mem_Ioo]
  refine ⟨fun ⟨v, hv, ht⟩ ↦ ⟨by linarith [Real.exp_pos v], ?_⟩,
    fun ⟨_, _⟩ ↦ ⟨Real.log ((t - 2) / 4), ?_, by rw [Real.exp_log (by linarith)]; ring⟩⟩
  · have := (Real.exp_lt_exp.mpr hv).trans_eq (by rw [Real.exp_neg, Real.exp_log (by norm_num)])
    linarith
  · rw [← Real.exp_lt_exp, Real.exp_log (by linarith), Real.exp_neg, Real.exp_log (by norm_num)]
    linarith

private noncomputable def criticalProfile (α γ : ℝ) (t : ℝ) : ℝ :=
  (Ioo (2 : ℝ) (5 / 2)).indicator
    (fun s ↦ (s - 2) ^ (-(α / 2)) * (Real.log (4 / (s - 2))) ^ (-γ)) t

private lemma measurable_criticalProfile (α γ : ℝ) : Measurable (criticalProfile α γ) :=
  (((measurable_id.sub measurable_const).pow_const _).mul ((Real.measurable_log.comp
    (measurable_const.div (measurable_id.sub measurable_const))).pow_const _)).indicator
    measurableSet_Ioo

private lemma criticalProfile_mem_and_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {α μ₁ μ₂ : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    let p := 2 / α; let γ := (1 + α / 2) / 2
    ∃ C_p > 0, MemWeightedLpHyp m (ENNReal.ofReal p) μ₁ μ₂
        (radialHypOf m (fun t ↦ criticalProfile α γ t • e₀)) ∧
      weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂
          (radialHypOf m (fun t ↦ criticalProfile α γ t • e₀)) ≤ ENNReal.ofReal C_p := by
  intro p γ; let e_m := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  let M_p := max ((3 : ℝ) ^ e_m) ((21 / 4 : ℝ) ^ e_m) * max ((2 : ℝ) ^ μ₂) ((5 / 2 : ℝ) ^ μ₂)
  let I_p := -(Real.log 8) ^ (-(p * γ) + 1) / (-(p * γ) + 1)
  let C_p := (sphereArea (m + 1) * M_p * I_p) ^ (1 / p)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hpγ_gt1 : 1 < p * γ := by
    have : p * γ = 1 / α + 1 / 2 := by dsimp [p, γ]; field_simp [(by linarith : α ≠ 0)]
    linarith [one_div_lt_one_div_of_lt (by linarith : 0 < α) hα2]
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  have hsub_lp : ∫⁻ t in Ioo (2 : ℝ) (5 / 2),
      ENNReal.ofReal (‖criticalProfile α γ t • e₀‖ ^ p) = ENNReal.ofReal I_p := by
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
      have ht2 : 0 < t - 2 := by linarith [ht.1]
      have hlg : 0 < Real.log (4 / (t - 2)) :=
        Real.log_pos (by rw [one_lt_div ht2]; linarith [ht.2])
      have hexp1 : -(α / 2) * p = -1 := by dsimp [p]; field_simp [(by linarith : α ≠ 0)]
      rw [norm_smul, he₀, mul_one, criticalProfile, indicator_of_mem ht, Real.norm_of_nonneg
          (by positivity), Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht2.le,
        ← Real.rpow_mul hlg.le, hexp1, Real.rpow_neg_one, show -γ * p = -(p * γ) by ring]),
      ← image_two_add_four_exp_Iio, lintegral_log_sub_two_eq measurableSet_Iio,
      Set.image_neg_Iio, neg_neg]
    exact TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hlog8_pos
  have hIp_pos : 0 < I_p :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.rpow_pos_of_pos hlog8_pos _)) (by linarith)
  have hf_sm : StronglyMeasurable (fun t ↦ criticalProfile α γ t • e₀) :=
    (measurable_criticalProfile α γ).stronglyMeasurable.smul stronglyMeasurable_const
  have hint_le : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (‖criticalProfile α γ t • e₀‖ ^ p) *
      ENNReal.ofReal ((t ^ 2 - 1) ^ e_m * t ^ μ₂) ≤ ENNReal.ofReal (M_p * I_p) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine (lintegral_mono (g := (Ioo (2 : ℝ) (5 / 2)).indicator fun t ↦
        ENNReal.ofReal (‖criticalProfile α γ t • e₀‖ ^ p) * ENNReal.ofReal M_p) fun t ↦
      ?_).trans_eq (by rw [lintegral_indicator measurableSet_Ioo,
        lintegral_mul_const _ (hf_sm.norm.measurable.pow_const p).ennreal_ofReal, hsub_lp,
        ← ENNReal.ofReal_mul hIp_pos.le, mul_comm])
    by_cases ht : t ∈ Ioo (2 : ℝ) (5 / 2)
    · rw [indicator_of_mem (show (1 : ℝ) < t by linarith [ht.1]), indicator_of_mem ht]
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le
      simpa only [Real.one_rpow, mul_one, e_m, M_p] using shell_rpow_mul_le 3 (21 / 4) 2 (5 / 2)
        (t ^ 2 - 1) t 1 1 e_m μ₂ zero_lt_three zero_lt_two one_pos one_pos
        ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [indicator_of_notMem ht]; by_cases ht1 : t ∈ Ioi (1 : ℝ) <;>
        simp [ht1, criticalProfile, ht, hp_pos.ne']
  have hf_norm : weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂
      (radialHypOf m (fun t ↦ criticalProfile α γ t • e₀)) ≤ ENNReal.ofReal C_p := by
    rw [weightedELpNormHyp_radialHypOf hp_pos μ₁ μ₂ hf_sm]
    refine (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hint_le bot_le)
      (by positivity)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hsp_m1.le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← mul_assoc]
  exact ⟨C_p, by positivity, hf_norm.trans_lt ENNReal.ofReal_lt_top, hf_norm⟩

private lemma criticalProfile_kPlane_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m k : ℕ} (hk1 : 1 ≤ k) {α ν₁ ν₂ : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    {e₀ : E} (he₀ : ‖e₀‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < 1 / 4)
    {ξ : XiK m k} (hs_mem : Real.cosh (distOriginXiK ξ) ∈ Ioo (2 - δ) 2) :
    let γ := (1 + α / 2) / 2
    let w_0 := min ((1 : ℝ) ^ (ν₁ / 2)) ((3 : ℝ) ^ (ν₁ / 2)) *
      min ((3 / 2 : ℝ) ^ ν₂) ((2 : ℝ) ^ ν₂)
    let c_low := w_0 * (sphereArea k / (2 : ℝ) ^ max 0 (α - 1)) * (10 : ℝ) ^ (α / 2 - 1)
    let K_int := ((Real.log (4 / δ)) ^ (1 - γ) - (Real.log 8) ^ (1 - γ)) / (1 - γ)
    c_low * K_int ≤ ‖xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α
      (radialHypOf m (fun t ↦ criticalProfile α γ t • e₀)) ξ‖ := by
  intro γ w_0 c_low K_int; set s := Real.cosh (distOriginXiK ξ)
  have hs1 : 1 < s := by linarith [hs_mem.1, hδ_lt]
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith
  have hf_sm : StronglyMeasurable (fun t ↦ criticalProfile α γ t • e₀) :=
    (measurable_criticalProfile α γ).stronglyMeasurable.smul stronglyMeasurable_const
  have hK_eq := weightedKPlaneTransform_radialHypOf hk1 α hf_sm ξ
  rw [show (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1) • (criticalProfile α γ t • e₀)) =
      fun t ↦ ((t ^ 2 - s ^ 2) ^ (α / 2 - 1) * criticalProfile α γ t) • e₀ from
        funext fun t ↦ smul_smul _ _ _, integral_smul_const] at hK_eq
  have hnn : ∀ t, 0 ≤ (t ^ 2 - s ^ 2) ^ (α / 2 - 1) * criticalProfile α γ t := fun t ↦ by
    by_cases hm : t ∈ Ioo (2 : ℝ) (5 / 2)
    · have h1 : 0 < t - 2 := by linarith [hm.1]
      have h2 : 0 < Real.log (4 / (t - 2)) := Real.log_pos (by rw [one_lt_div h1]; linarith [hm.2])
      rw [criticalProfile, indicator_of_mem hm]
      exact mul_nonneg (Real.rpow_nonneg (by nlinarith [hm.1, hs_mem.2, hs1]) _) (by positivity)
    · simp [criticalProfile, hm]
  have hint_real : IntegrableOn
      (fun t : ℝ ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1) * criticalProfile α γ t) (Ioi s) := by
    refine (lintegral_ofReal_ne_top_iff_integrable ((((continuous_id.pow 2).sub
      continuous_const).measurable.pow_const _).mul (measurable_criticalProfile α
      γ)).aestronglyMeasurable (Filter.Eventually.of_forall hnn)).mp (lt_top_iff_ne_top.mp ?_)
    have h4s : 0 < 4 - s ^ 2 := by nlinarith [hs_mem.2, hs1]
    have hsub := lintegral_Ioo_sub_rpow_mul_le (a := 2) (b := 5 / 2) (s := -(α / 2))
      (C := (4 - s ^ 2) ^ (α / 2 - 1) * (Real.log 8) ^ (-γ))
      (f := fun t ↦ (t ^ 2 - s ^ 2) ^ (α / 2 - 1) * criticalProfile α γ t)
      (by norm_num) (by linarith [hα2]) (by positivity) fun t ht ↦ by
        have ht2 : 0 < t - 2 := by linarith [ht.1]
        have hlg : 0 < Real.log (4 / (t - 2)) :=
          Real.log_pos (by rw [one_lt_div ht2]; linarith [ht.2])
        rw [criticalProfile, indicator_of_mem ht, mul_left_comm]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.rpow_le_rpow_of_nonpos h4s (by nlinarith [ht.1, hs_mem.2]) (by linarith))
          (Real.rpow_le_rpow_of_nonpos hlog8_pos (Real.log_le_log (by norm_num)
            (by rw [le_div_iff₀ ht2]; linarith [ht.2])) (by dsimp [γ]; linarith [hα1]))
          (Real.rpow_nonneg hlg.le _) (Real.rpow_nonneg h4s.le _))
          (Real.rpow_nonneg ht2.le _)).trans_eq (by ring)
    rw [← lintegral_indicator measurableSet_Ioi]
    refine (lintegral_mono (g := (Ioo (2 : ℝ) (5 / 2)).indicator fun t ↦ ENNReal.ofReal
      ((t ^ 2 - s ^ 2) ^ (α / 2 - 1) * criticalProfile α γ t)) fun t ↦ ?_).trans_lt
      (by rw [lintegral_indicator measurableSet_Ioo]; exact hsub.trans_lt ENNReal.ofReal_lt_top)
    by_cases ht : t ∈ Ioo (2 : ℝ) (5 / 2)
    · rw [indicator_of_mem (show s < t by linarith [ht.1, hs_mem.2]), indicator_of_mem ht]; rfl
    · rw [indicator_of_notMem ht]; by_cases hts : t ∈ Ioi s <;> simp [hts, criticalProfile, ht]
  have hlog_ge : Real.log 8 ≤ Real.log (4 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith [hδ_lt])
  have hlow_int : (10 : ℝ) ^ (α / 2 - 1) * K_int ≤
      ∫ t in Ioi s, (t ^ 2 - s ^ 2) ^ (α / 2 - 1) * criticalProfile α γ t := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnn),
      ofReal_integral_eq_lintegral_ofReal hint_real (Filter.Eventually.of_forall hnn)]
    have hsub_K : ∫⁻ t in Ioo (2 + δ) (5 / 2),
        ENNReal.ofReal ((t - 2)⁻¹ * (Real.log (4 / (t - 2))) ^ (-γ)) = ENNReal.ofReal K_int := by
      rw [← (by rw [image_two_add_four_exp_Ioo, Real.exp_neg,
          Real.exp_log (div_pos (by norm_num) hδ0), inv_div, mul_div_cancel₀ _ (by norm_num)] :
          (fun v : ℝ ↦ 2 + 4 * Real.exp v) '' Ioo (-Real.log (4 / δ)) (-Real.log 8) =
            Ioo (2 + δ) (5 / 2)), lintegral_log_sub_two_eq measurableSet_Ioo,
        Set.image_neg_Ioo, neg_neg, neg_neg, lintegral_Ioo_rpow_of_pos hlog8_pos hlog_ge
          (by linarith)]
      congr 1; simp only [K_int, neg_add_eq_sub]
    rw [ENNReal.ofReal_mul (by positivity), ← hsub_K,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_).trans (lintegral_mono_set
      (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (by linarith [hs_mem.2, hδ0]))))
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    have ht_mem : t ∈ Ioo (2 : ℝ) (5 / 2) := ⟨by linarith [ht.1, hδ0], ht.2⟩
    have ht2_pos : 0 < t - 2 := by linarith [ht_mem.1]
    have hlg : 0 < Real.log (4 / (t - 2)) :=
      Real.log_pos (by rw [one_lt_div ht2_pos]; linarith [ht_mem.2])
    have hpow_ge : (10 : ℝ) ^ (α / 2 - 1) * (t - 2) ^ (α / 2 - 1) ≤
        (t ^ 2 - s ^ 2) ^ (α / 2 - 1) := by
      rw [← Real.mul_rpow (by norm_num) ht2_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by nlinarith [ht_mem.1, hs_mem.2])
        (by nlinarith [ht.1, ht.2, hs_mem.1, hs_mem.2]) (by linarith)
    rw [criticalProfile, indicator_of_mem ht_mem,
      show (10 : ℝ) ^ (α / 2 - 1) * ((t - 2)⁻¹ * (Real.log (4 / (t - 2))) ^ (-γ)) =
        ((10 : ℝ) ^ (α / 2 - 1) * (t - 2) ^ (α / 2 - 1)) *
          ((t - 2) ^ (-(α / 2)) * (Real.log (4 / (t - 2))) ^ (-γ)) from (by
        rw [mul_assoc ((10 : ℝ) ^ (α / 2 - 1)), ← mul_assoc ((t - 2) ^ (α / 2 - 1)),
          ← Real.rpow_add ht2_pos, show α / 2 - 1 + -(α / 2) = -1 by ring, Real.rpow_neg_one])]
    exact mul_le_mul_of_nonneg_right hpow_ge
      (mul_nonneg (Real.rpow_nonneg ht2_pos.le _) (Real.rpow_nonneg hlg.le _))
  rw [norm_smul, Real.norm_of_nonneg (xiKWeight_nonneg _ _ _), hK_eq, norm_smul, norm_smul,
    he₀, mul_one, Real.norm_of_nonneg (div_nonneg (sphereArea_nonneg _) (by positivity)),
    Real.norm_of_nonneg (integral_nonneg hnn)]
  have hsp_k := sphereArea_pos hk1
  have hKint_nn : 0 ≤ K_int := div_nonneg (sub_nonneg.mpr
    (Real.rpow_le_rpow hlog8_pos.le hlog_ge (by linarith))) (by linarith)
  refine (show c_low * K_int = w_0 * (sphereArea k / (2 : ℝ) ^ max 0 (α - 1)) *
    ((10 : ℝ) ^ (α / 2 - 1) * K_int) by dsimp [c_low]; ring).trans_le
      ((mul_le_mul (mul_le_mul ?_ (div_le_div_of_nonneg_left hsp_k.le (by positivity)
          (rpow_le_rpow_max_zero (α - 1) hs1.le hs_mem.2.le))
        (by positivity) (xiKWeight_nonneg _ _ _)) hlow_int (mul_nonneg (by positivity) hKint_nn)
        (mul_nonneg (xiKWeight_nonneg _ _ _) (by positivity))).trans_eq (mul_assoc _ _ _))
  rw [xiKWeight_def, sinh_rpow_eq_cosh_sq_sub_one (distOriginXiK_nonneg ξ)]
  simpa only [Real.one_rpow, mul_one, w_0] using shell_min_rpow_mul_le 1 3 (3 / 2) 2
    (s ^ 2 - 1) s 1 1 (ν₁ / 2) ν₂ zero_lt_one (by norm_num) one_pos one_pos
    ⟨by nlinarith [hs_mem.1, hδ_lt], by nlinarith [hs_mem.2]⟩
    ⟨by linarith [hs_mem.1, hδ_lt], by linarith [hs_mem.2]⟩

/-- Unconditional failure at the critical exponent `p = 2 / α`: for `1 ≤ α < 2`, radial
`L^{2/α}_{μ₁, μ₂}(ℍ^{m+1}) → L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness fails for every choice of
weights `μ₁, μ₂, ν₁, ν₂`. -/
theorem remark5_8_p_eq_two_div_alpha_fail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2) :
    ¬ RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ (2 / α) := by
  intro ⟨C, hC_pos, hC⟩; obtain ⟨e₀, he₀⟩ := exists_unit_vec (E := E)
  let γ : ℝ := (1 + α / 2) / 2; have hγ_lt1 : γ < 1 := by dsimp [γ]; linarith
  obtain ⟨C_p, hCp_pos, hf_mem, hf_norm⟩ := criticalProfile_mem_and_norm m hα1 hα2 he₀
    (μ₁ := μ₁) (μ₂ := μ₂)
  let w_0 := min ((1 : ℝ) ^ (ν₁ / 2)) ((3 : ℝ) ^ (ν₁ / 2)) *
    min ((3 / 2 : ℝ) ^ ν₂) ((2 : ℝ) ^ ν₂)
  let c_low := w_0 * (sphereArea k / (2 : ℝ) ^ max 0 (α - 1)) * (10 : ℝ) ^ (α / 2 - 1)
  have hsp_k := sphereArea_pos hk1; have hclow_pos : 0 < c_low := by positivity
  let target := (1 - γ) * (C * C_p + 1) / c_low + (Real.log 8) ^ (1 - γ)
  have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
  let δ := min (1 / 8) (4 * Real.exp (-(target ^ (1 / (1 - γ)))))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  let K_int := ((Real.log (4 / δ)) ^ (1 - γ) - (Real.log 8) ^ (1 - γ)) / (1 - γ)
  have hdiv : Real.exp (target ^ (1 / (1 - γ))) ≤ 4 / δ := by
    rw [le_div_iff₀ hδ0]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
  have hlog_le : target ^ (1 / (1 - γ)) ≤ Real.log (4 / δ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hdiv
  have hpow := Real.rpow_le_rpow (by positivity) hlog_le (by linarith : 0 ≤ 1 - γ)
  rw [← Real.rpow_mul (by positivity : 0 ≤ target),
    one_div_mul_cancel (by linarith : 1 - γ ≠ 0), Real.rpow_one] at hpow
  have hK_ge : (C * C_p + 1) / c_low ≤ K_int := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - γ), mul_comm, mul_div_assoc']
    dsimp only [target] at hpow; linarith
  have hlow := le_eLpNorm_top_xiKMeasure_of_pos_measure hk
    (measurableSet_Ioo.preimage (measurable_distOriginXiK m k))
    (xiKMeasure_distOriginXiK_Ioo_pos hk (Real.arcosh_nonneg (by linarith))
      ((Real.arcosh_lt_arcosh (by linarith) (by norm_num)).mpr (by linarith)))
    (φ := fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α
      (radialHypOf m (fun t ↦ criticalProfile α γ t • e₀)) ξ)
    (L := c_low * K_int) fun ξ hξU ↦
      criticalProfile_kPlane_lower hk1 hα1 hα2 he₀ hδ0 hδ_lt
        (cosh_mem_Ioo_of_arcosh (by linarith) (by linarith) hξU.1 hξU.2)
  have htot := hlow.trans ((hC (isRadialHyp_radialHypOf m _) hf_mem).trans
    (mul_le_mul_of_nonneg_left hf_norm bot_le))
  rw [← ENNReal.ofReal_mul hC_pos.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le hCp_pos.le)] at htot
  have hbad := mul_le_mul_of_nonneg_left hK_ge hclow_pos.le
  rw [mul_div_cancel₀ _ hclow_pos.ne'] at hbad; linarith

/-! ### 5. Theorem 5.6 (Sufficiency) and Sharp `Iff` Characterizations -/

private lemma radialLInfinityBound_of_ae_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p C : ℝ} (hC : 0 < C)
    (hpt : ∀ (g₀ : ℝ → E), StronglyMeasurable g₀ → ∀ s : ℝ, 1 < s →
      ENNReal.ofReal (sphereArea k * ((s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1))) *
          ∫⁻ t in Ioi s, ENNReal.ofReal ((t ^ 2 - s ^ 2) ^ (α / 2 - 1)) * ‖g₀ t‖ₑ ≤
        ENNReal.ofReal C * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialHypOf m g₀)) :
    RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p := by
  refine ⟨C, hC, fun {f} hradf hf ↦ ?_⟩
  obtain ⟨f₀, rfl⟩ := (isRadialHyp_def f).mp hradf
  obtain ⟨g₀, hg₀_sm, hae_eq, hK_eq⟩ :=
    exists_stronglyMeasurable_radialHyp_profile μ₁ μ₂ hf.aestronglyMeasurable
  have hsm_out : AEStronglyMeasurable
      (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α (radialHypOf m g₀) ξ)
      (xiKMeasure m k hk) :=
    ((measurable_xiKWeight m k ν₁ ν₂).stronglyMeasurable.smul
      (StronglyMeasurable.weightedKPlaneTransform hk1 α
        (stronglyMeasurable_radialHypOf hg₀_sm))).aestronglyMeasurable
  rw [show (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α (radialHypOf m f₀) ξ) =
      fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α (radialHypOf m g₀) ξ from
      funext fun ξ ↦ by rw [hK_eq k hk1 α ξ],
    show weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialHypOf m f₀) =
      weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialHypOf m g₀) from
      eLpNorm_congr_ae hae_eq,
    eLpNorm_exponent_top hsm_out]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_distOriginXiK_pos hk).mono fun ξ hd0 ↦ ?_)
  set s : ℝ := Real.cosh (distOriginXiK ξ)
  have hs1 : 1 < s := Real.one_lt_cosh.mpr hd0.ne'; have hs_pos : 0 < s := by linarith
  have hw_eq : xiKWeight ν₁ ν₂ ξ * (sphereArea k / s ^ (α - 1)) =
      sphereArea k * ((s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1)) := by
    rw [xiKWeight_def, sinh_rpow_eq_cosh_sq_sub_one hd0.le,
      show Real.cosh (distOriginXiK ξ) = s from rfl, div_eq_mul_inv (sphereArea k),
      ← Real.rpow_neg hs_pos.le, show (s ^ 2 - 1) ^ (ν₁ / 2) * s ^ ν₂ *
        (sphereArea k * s ^ (-(α - 1))) = sphereArea k * ((s ^ 2 - 1) ^ (ν₁ / 2) *
          (s ^ ν₂ * s ^ (-(α - 1)))) by ring, ← Real.rpow_add hs_pos]; congr 3; ring
  refine le_trans ?_ (hpt g₀ hg₀_sm s hs1)
  rw [weightedKPlaneTransform_radialHypOf hk1 α hg₀_sm ξ, smul_smul, eNorm_smul,
    Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (xiKWeight_nonneg _ _ _)
      (div_nonneg (sphereArea_nonneg _) (Real.rpow_nonneg hs_pos.le _))), hw_eq]
  exact mul_le_mul_of_nonneg_left ((eNorm_integral_le_lintegral_eNorm _).trans_eq
    (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : s < t) ↦ by
      rw [eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (by nlinarith [ht, hs1]) _)])) bot_le

private lemma lpLInfinitySufficient_p_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ : ℝ}
    (hα : 2 ≤ α) (hp_lt : α - 1 < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (hcond : RadialLInfinityCond m α μ₁ μ₂ ν₁ ν₂ 1) :
    RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ 1 := by
  obtain ⟨hν1_nn, hν1_lo, hν_hi⟩ := hcond; rw [div_one] at hν1_lo hν_hi
  set nR : ℝ := ((m + 1 : ℕ) : ℝ); set e_m := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  set q := μ₁ + μ₂ + nR - 1
  have h2em : 2 * e_m + μ₂ = q - 1 := by dsimp [e_m, q, nR]; push_cast; ring
  let c_low := min ((3 / 4 : ℝ) ^ e_m) ((1 : ℝ) ^ e_m); have hclow_pos : 0 < c_low := by positivity
  let C_0 := (3 : ℝ) ^ ((ν₁ + α - μ₁ - nR) / 2) * max 1 ((2 : ℝ) ^ (ν₂ - α + 1)) *
    max 1 ((2 : ℝ) ^ (-μ₂))
  let C_1 := max C_0 c_low⁻¹; have hC1_pos : 0 < C_1 := lt_max_of_lt_left (by positivity)
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  refine radialLInfinityBound_of_ae_bound hk1 hk (mul_pos (div_pos hsp_k hsp_m1) hC1_pos)
    fun g₀ hg₀_sm s hs1 ↦ ?_
  have hs_pos : 0 < s := zero_lt_one.trans hs1; have hs21_pos : 0 < s ^ 2 - 1 := by nlinarith
  have hker : ∀ t : ℝ, s < t → (s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1) *
      (t ^ 2 - s ^ 2) ^ (α / 2 - 1) ≤ C_1 * ((t ^ 2 - 1) ^ e_m * t ^ μ₂) := fun t ht ↦ by
    have ht1 : 1 < t := hs1.trans ht; have ht_pos : 0 < t := zero_lt_one.trans ht1
    have ht21_pos : 0 < t ^ 2 - 1 := by nlinarith
    have hts2_pos : 0 < t ^ 2 - s ^ 2 := by nlinarith
    have hα2 : 0 ≤ α / 2 - 1 := by linarith
    by_cases ht2 : t < 2
    · have h3 : (t ^ 2 - 1) ^ (ν₁ / 2) * (t ^ 2 - 1) ^ (α / 2 - 1) ≤
          (3 : ℝ) ^ ((ν₁ + α - μ₁ - nR) / 2) * (t ^ 2 - 1) ^ e_m := by
        rw [← Real.rpow_add ht21_pos, show ν₁ / 2 + (α / 2 - 1) = (ν₁ + α - μ₁ - nR) / 2 + e_m by
            dsimp [e_m, nR]; push_cast; ring, Real.rpow_add ht21_pos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow ht21_pos.le (by nlinarith) (by linarith)) (by positivity)
      have hs_bd : s ^ (ν₂ - α + 1) ≤ max 1 ((2 : ℝ) ^ (ν₂ - α + 1)) := by
        simpa [Real.one_rpow] using
          rpow_le_max_of_mem 1 2 s (ν₂ - α + 1) zero_lt_one hs1.le (ht.le.trans ht2.le)
      have ht_bd : (1 : ℝ) ≤ max 1 ((2 : ℝ) ^ (-μ₂)) * t ^ μ₂ := by
        have hmu := rpow_le_max_of_mem 1 2 t (-μ₂) zero_lt_one ht1.le ht2.le
        rw [Real.one_rpow] at hmu
        exact (show (1 : ℝ) = t ^ (-μ₂) * t ^ μ₂ by
          rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]).trans_le
          (mul_le_mul_of_nonneg_right hmu (by positivity))
      exact (le_of_eq (by ring)).trans (((mul_le_mul (mul_le_mul ((mul_le_mul
        (Real.rpow_le_rpow hs21_pos.le (by nlinarith : s ^ 2 - 1 ≤ t ^ 2 - 1) (by positivity))
        (Real.rpow_le_rpow hts2_pos.le (by nlinarith : t ^ 2 - s ^ 2 ≤ t ^ 2 - 1) hα2)
        (by positivity) (Real.rpow_nonneg ht21_pos.le _)).trans h3) hs_bd
        (by positivity) (by positivity)) ht_bd zero_le_one (by positivity)).trans_eq
          (by dsimp [C_0]; ring)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by positivity)))
    · push Not at ht2
      have h1 : (s ^ 2 - 1) ^ (ν₁ / 2) ≤ s ^ ν₁ :=
        (Real.rpow_le_rpow hs21_pos.le (by nlinarith : s ^ 2 - 1 ≤ s ^ 2) (by positivity)).trans_eq
          (by rw [rpow_sq_mul hs_pos]; congr 2; ring)
      have h2 : (t ^ 2 - s ^ 2) ^ (α / 2 - 1) ≤ t ^ (α - 1 - q) * t ^ (q - 1) := by
        refine (Real.rpow_le_rpow hts2_pos.le (by nlinarith : t ^ 2 - s ^ 2 ≤ t ^ 2)
          hα2).trans_eq ?_
        rw [rpow_sq_mul ht_pos, ← Real.rpow_add ht_pos]; congr 2; ring
      have h5 : s ^ ν₁ * s ^ (ν₂ - α + 1) * s ^ (α - 1 - q) ≤ 1 := by
        rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hs1.le (by dsimp [q, nR]; linarith)
      have h6 : t ^ (q - 1) ≤ c_low⁻¹ * ((t ^ 2 - 1) ^ e_m * t ^ μ₂) := by
        have hsq := min_rpow_mul_le (3 / 4) 1 (t ^ 2 - 1) (t ^ 2) e_m
          (by norm_num) (sq_pos_of_pos ht_pos) (by nlinarith) (by nlinarith)
        rw [rpow_sq_mul ht_pos] at hsq
        have hmul := mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg ht_pos.le μ₂)
        rw [mul_assoc c_low, ← Real.rpow_add ht_pos, h2em] at hmul
        have hle := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hclow_pos).le
        rwa [← mul_assoc c_low⁻¹, inv_mul_cancel₀ hclow_pos.ne', one_mul] at hle
      refine ((mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs_pos.le _)) h2
          (Real.rpow_nonneg hts2_pos.le _) (by positivity)).trans ?_).trans
        (mul_le_mul_of_nonneg_right (le_max_right C_0 c_low⁻¹) (by positivity))
      rw [← mul_assoc (s ^ ν₁ * s ^ (ν₂ - α + 1))]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hs_pos ht.le (by dsimp [q, nR]; linarith)) (by positivity))
        (Real.rpow_nonneg ht_pos.le _)).trans ?_
      simpa only [one_mul] using mul_le_mul h5 h6 (Real.rpow_nonneg ht_pos.le _) zero_le_one
  rw [weightedELpNormHyp_radialHypOf one_pos μ₁ μ₂ hg₀_sm, div_one, ENNReal.rpow_one]
  have hpre_nn : 0 ≤ (s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1) := by positivity
  have hsub : ∫⁻ t in Ioi s, ENNReal.ofReal ((s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1) *
        (t ^ 2 - s ^ 2) ^ (α / 2 - 1)) * ‖g₀ t‖ₑ ≤
      ENNReal.ofReal C_1 * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (‖g₀ t‖ ^ (1 : ℝ)) *
        ENNReal.ofReal ((t ^ 2 - 1) ^ e_m * t ^ μ₂) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_).trans
      (lintegral_mono_set (Ioi_subset_Ioi hs1.le))
    rw [Real.rpow_one, ofReal_norm, mul_comm ‖g₀ t‖ₑ, ← mul_assoc (ENNReal.ofReal C_1),
      ← ENNReal.ofReal_mul hC1_pos.le]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hker t ht)) bot_le
  refine (le_of_eq (by
    rw [ENNReal.ofReal_mul hsp_k.le, mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hpre_nn])).trans
    ((mul_le_mul_of_nonneg_left hsub bot_le).trans_eq ?_)
  rw [ENNReal.ofReal_mul (div_pos hsp_k hsp_m1).le, ENNReal.ofReal_div_of_pos hsp_m1,
    mul_right_comm (ENNReal.ofReal (sphereArea k) / _),
    ← mul_assoc (ENNReal.ofReal (sphereArea k) / _),
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hsp_m1).ne' ENNReal.ofReal_ne_top,
    mul_assoc, mul_comm _ (ENNReal.ofReal C_1)]

private lemma lintegral_ofReal_mul_le_of_mono {A B : Set ℝ} (hA : MeasurableSet A) (hAB : A ⊆ B)
    {c : ℝ} (hc : 0 ≤ c) {f g : ℝ → ℝ} (hfg : ∀ t ∈ A, f t ≤ c * g t) :
    ∫⁻ t in A, ENNReal.ofReal (f t) ≤ ENNReal.ofReal c * ∫⁻ t in B, ENNReal.ofReal (g t) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' hA fun t ht ↦ ?_).trans (lintegral_mono_set hAB)
  rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (hfg t ht)

private noncomputable abbrev holderKern (p' ν₁ ν₂ α e_m μ₂ p s t : ℝ) : ℝ :=
  (s ^ 2 - 1) ^ (p' * (ν₁ / 2)) * s ^ (p' * (ν₂ - α + 1)) * (t ^ 2 - s ^ 2) ^ (p' * (α / 2 - 1)) *
    ((t ^ 2 - 1) ^ (-(e_m * (p' / p))) * t ^ (-(μ₂ * (p' / p))))

private lemma kern_tail_integral_bound {e_m μ₂ q α p' p b : ℝ}
    (hq_exp : p' * (α - 2 - (q - 1) / p) < -1) (h2em : 2 * e_m + μ₂ = q - 1)
    {s : ℝ} (hs1 : 1 ≤ s) (hb : 2 ≤ b) (hsb : 2 * s ≤ b) :
    ∫⁻ t in Ioi b, ENNReal.ofReal ((t ^ 2 - s ^ 2) ^ (p' * (α / 2 - 1)) *
        ((t ^ 2 - 1) ^ (-(e_m * (p' / p))) * t ^ (-(μ₂ * (p' / p))))) ≤
      ENNReal.ofReal (max ((3 / 4 : ℝ) ^ (p' * (α / 2 - 1))) ((1 : ℝ) ^ (p' * (α / 2 - 1))) *
        max ((3 / 4 : ℝ) ^ (-(e_m * (p' / p)))) ((1 : ℝ) ^ (-(e_m * (p' / p)))) *
        (-b ^ (p' * (α - 2 - (q - 1) / p) + 1) / (p' * (α - 2 - (q - 1) / p) + 1))) := by
  let C_ts := max ((3 / 4 : ℝ) ^ (p' * (α / 2 - 1))) ((1 : ℝ) ^ (p' * (α / 2 - 1)))
  let C_w := max ((3 / 4 : ℝ) ^ (-(e_m * (p' / p)))) ((1 : ℝ) ^ (-(e_m * (p' / p))))
  have hC_nn : 0 ≤ C_ts * C_w := by positivity
  rw [ENNReal.ofReal_mul hC_nn,
    ← TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hq_exp (by linarith : 0 < b),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun t (htb : b < t) ↦ ?_
  have ht_pos : 0 < t := by linarith
  have hts : (t ^ 2 - s ^ 2) ^ (p' * (α / 2 - 1)) ≤ C_ts * t ^ (p' * (α - 2)) := by
    have h1 := rpow_le_max_rpow_mul (3 / 4) 1 (t ^ 2 - s ^ 2) (t ^ 2) (p' * (α / 2 - 1))
      (by norm_num) (sq_pos_of_pos ht_pos) (by nlinarith) (by nlinarith)
    rwa [rpow_sq_mul ht_pos, show 2 * (p' * (α / 2 - 1)) = p' * (α - 2) by ring] at h1
  have hw2 : (t ^ 2 - 1) ^ (-(e_m * (p' / p))) * t ^ (-(μ₂ * (p' / p))) ≤
      C_w * t ^ (-((2 * e_m + μ₂) * (p' / p))) := by
    have hw := rpow_le_max_rpow_mul (3 / 4) 1 (t ^ 2 - 1) (t ^ 2) (-(e_m * (p' / p)))
      (by norm_num) (sq_pos_of_pos ht_pos) (by nlinarith) (by nlinarith)
    rw [rpow_sq_mul ht_pos] at hw
    exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.rpow_add ht_pos]; congr 2; ring)
  rw [← ENNReal.ofReal_mul hC_nn]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul hts hw2
    (mul_nonneg (Real.rpow_nonneg (by nlinarith) _) (by positivity)) (by positivity)).trans_eq
      (by rw [mul_mul_mul_comm, ← Real.rpow_add ht_pos, h2em]; congr 2; ring))

private lemma holder_Ioi_s_ge_two {μ₂ ν₁ ν₂ α p p' q e_m : ℝ}
    (hp'_pos : 0 < p') (hp'_cancel : 1 - p' + p' / p = 0)
    (hk_pow : -1 < p' * (α / 2 - 1)) (hq_exp : p' * (α - 2 - (q - 1) / p) < -1)
    (h2em : 2 * e_m + μ₂ = q - 1) (hν1_nn : 0 ≤ ν₁) (hν_hi : ν₁ + ν₂ ≤ q / p) :
    ∃ K > 0, ∀ {s : ℝ}, 2 ≤ s →
      ∫⁻ t in Ioi s, ENNReal.ofReal (holderKern p' ν₁ ν₂ α e_m μ₂ p s t) ≤ ENNReal.ofReal K := by
  let C_1a := max ((2 : ℝ) ^ (p' * (α / 2 - 1))) ((3 : ℝ) ^ (p' * (α / 2 - 1))) *
    (max ((3 / 4 : ℝ) ^ (-(e_m * (p' / p)))) ((4 : ℝ) ^ (-(e_m * (p' / p)))) *
      max ((1 : ℝ) ^ (-(μ₂ * (p' / p)))) ((2 : ℝ) ^ (-(μ₂ * (p' / p)))))
  let K_1 := C_1a / (p' * (α / 2 - 1) + 1)
  let C_ts := max ((3 / 4 : ℝ) ^ (p' * (α / 2 - 1))) ((1 : ℝ) ^ (p' * (α / 2 - 1)))
  let C_w := max ((3 / 4 : ℝ) ^ (-(e_m * (p' / p)))) ((1 : ℝ) ^ (-(e_m * (p' / p))))
  let K_2 := C_ts * C_w * (-(1 / (p' * (α - 2 - (q - 1) / p) + 1)))
  have hK1_pos : 0 < K_1 := div_pos (by positivity) (by linarith)
  have hK2_nn : 0 ≤ K_2 := mul_nonneg (by positivity)
    (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)))
  refine ⟨K_1 + K_2, add_pos_of_pos_of_nonneg hK1_pos hK2_nn, fun {s} hs2 ↦ ?_⟩
  have hs1 : 1 ≤ s := one_le_two.trans hs2; have hs_pos : 0 < s := zero_lt_two.trans_le hs2
  have hs21_pos : 0 < s ^ 2 - 1 := by nlinarith
  have hs1_le : (s ^ 2 - 1) ^ (p' * (ν₁ / 2)) ≤ s ^ (p' * ν₁) :=
    (Real.rpow_le_rpow hs21_pos.le (by nlinarith : s ^ 2 - 1 ≤ s ^ 2) (by positivity)).trans_eq
      (by rw [rpow_sq_mul hs_pos, show 2 * (p' * (ν₁ / 2)) = p' * ν₁ by ring])
  have hexp_s : p' * ν₁ + p' * (ν₂ - α + 1) + (p' * (α - 2 - (q - 1) / p) + 1) =
      p' * (ν₁ + ν₂ - q / p) := by linear_combination hp'_cancel
  have hle_s1 : s ^ (p' * (ν₁ + ν₂ - q / p)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1
    (mul_nonpos_of_nonneg_of_nonpos hp'_pos.le (by linarith))
  have hIoo : ∫⁻ t in Ioo s (2 * s),
      ENNReal.ofReal (holderKern p' ν₁ ν₂ α e_m μ₂ p s t) ≤ ENNReal.ofReal K_1 := by
    let B₁ := C_1a * s ^ (p' * ν₁ + p' * (ν₂ - α + 1) + p' * (α / 2 - 1) -
      (2 * e_m + μ₂) * (p' / p))
    refine (lintegral_Ioo_sub_rpow_mul_le (C := B₁) (by linarith : s ≤ 2 * s) hk_pow
      (by positivity) fun t ht ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · have hts_pos : 0 < t - s := sub_pos.mpr ht.1
      have hprod_ts : (t ^ 2 - s ^ 2) ^ (p' * (α / 2 - 1)) ≤
          max ((2 : ℝ) ^ (p' * (α / 2 - 1))) ((3 : ℝ) ^ (p' * (α / 2 - 1))) *
            s ^ (p' * (α / 2 - 1)) * (t - s) ^ (p' * (α / 2 - 1)) := by
        rw [show t ^ 2 - s ^ 2 = (t + s) * (t - s) by ring, Real.mul_rpow (by linarith [ht.1])
          hts_pos.le]
        exact (mul_le_mul_of_nonneg_right (rpow_le_max_rpow_mul 2 3 (t + s) s (p' * (α / 2 - 1))
          zero_lt_two hs_pos (by linarith [ht.1]) (by linarith [ht.2])) (by positivity)).trans_eq
          (by ring)
      have hw := shell_rpow_mul_le (3 / 4) 4 1 2 (t ^ 2 - 1) t (s ^ 2) s
        (-(e_m * (p' / p))) (-(μ₂ * (p' / p))) (by norm_num) zero_lt_one (sq_pos_of_pos hs_pos)
        hs_pos ⟨by nlinarith [ht.1, hs2], by nlinarith [ht.1, ht.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [rpow_sq_mul hs_pos] at hw
      refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hs1_le (by positivity)) hprod_ts
          (Real.rpow_nonneg (by nlinarith [ht.1, hs2]) _) (by positivity)) hw
        (mul_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, hs2] : 0 ≤ t ^ 2 - 1) _)
          (Real.rpow_nonneg (by linarith [ht.1]) _)) (by positivity)).trans_eq ?_
      have hs_pow : s ^ (p' * ν₁) * s ^ (p' * (ν₂ - α + 1)) * s ^ (p' * (α / 2 - 1)) *
          (s ^ (2 * -(e_m * (p' / p))) * s ^ (-(μ₂ * (p' / p)))) =
          s ^ (p' * ν₁ + p' * (ν₂ - α + 1) + p' * (α / 2 - 1) - (2 * e_m + μ₂) * (p' / p)) := by
        rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos,
          ← Real.rpow_add hs_pos]; congr 1; ring
      dsimp [B₁, C_1a]; rw [← hs_pow]; ring
    · rw [show 2 * s - s = s by ring,
        show B₁ * (s ^ (p' * (α / 2 - 1) + 1) / (p' * (α / 2 - 1) + 1)) =
          K_1 * (s ^ (p' * ν₁ + p' * (ν₂ - α + 1) + p' * (α / 2 - 1) -
            (2 * e_m + μ₂) * (p' / p)) * s ^ (p' * (α / 2 - 1) + 1)) by dsimp [B₁, K_1]; ring,
        ← Real.rpow_add hs_pos, show p' * ν₁ + p' * (ν₂ - α + 1) + p' * (α / 2 - 1) -
          (2 * e_m + μ₂) * (p' / p) + (p' * (α / 2 - 1) + 1) = p' * (ν₁ + ν₂ - q / p) by
          rw [h2em]; linear_combination hp'_cancel]
      exact mul_le_of_le_one_right hK1_pos.le hle_s1
  have hIoi : ∫⁻ t in Ioi (2 * s),
      ENNReal.ofReal (holderKern p' ν₁ ν₂ α e_m μ₂ p s t) ≤ ENNReal.ofReal K_2 := by
    have hpre_nn : 0 ≤ s ^ (p' * ν₁ + p' * (ν₂ - α + 1)) := by positivity
    refine ((lintegral_ofReal_mul_le_of_mono measurableSet_Ioi le_rfl hpre_nn
      (f := holderKern p' ν₁ ν₂ α e_m μ₂ p s) (g := fun t ↦ (t ^ 2 - s ^ 2) ^ (p' * (α / 2 - 1)) *
        ((t ^ 2 - 1) ^ (-(e_m * (p' / p))) * t ^ (-(μ₂ * (p' / p)))))
      fun t (ht : 2 * s < t) ↦ by
        rw [holderKern, Real.rpow_add hs_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs1_le (by positivity))
          (mul_nonneg (Real.rpow_nonneg (by nlinarith [ht, hs2]) _) (mul_nonneg
            (Real.rpow_nonneg (by nlinarith [ht]) _) (Real.rpow_nonneg (by linarith) _)))).trans
      (mul_le_mul_of_nonneg_left (kern_tail_integral_bound hq_exp h2em hs1 (by linarith) le_rfl)
        bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul hpre_nn]; refine ENNReal.ofReal_le_ofReal ?_
    rw [show -(2 * s) ^ (p' * (α - 2 - (q - 1) / p) + 1) / (p' * (α - 2 - (q - 1) / p) + 1) =
        (2 * s) ^ (p' * (α - 2 - (q - 1) / p) + 1) *
          (-(1 / (p' * (α - 2 - (q - 1) / p) + 1))) by rw [div_eq_mul_inv]; ring]
    refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hs_pos (by linarith : s ≤ 2 * s) (by linarith))
      (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))))
      (by positivity)) hpre_nn).trans_eq ?_).trans (mul_le_of_le_one_right hK2_nn hle_s1)
    rw [show s ^ (p' * ν₁ + p' * (ν₂ - α + 1)) * (C_ts * C_w *
        (s ^ (p' * (α - 2 - (q - 1) / p) + 1) * (-(1 / (p' * (α - 2 - (q - 1) / p) + 1))))) =
      K_2 * (s ^ (p' * ν₁ + p' * (ν₂ - α + 1)) * s ^ (p' * (α - 2 - (q - 1) / p) + 1)) by
        dsimp [K_2]; ring, ← Real.rpow_add hs_pos, hexp_s]
  rw [ENNReal.ofReal_add hK1_pos.le hK2_nn]
  exact (setLIntegral_Ioi_split (b := 2 * s) s _).trans (add_le_add hIoo hIoi)

private lemma holder_Ioo_mid_tail {p' ν₁ ε : ℝ} (hε : ε < 0) (hν1 : -ε ≤ p' * (ν₁ / 2))
    (hν1_nn : 0 ≤ ν₁) (hp'_pos : 0 < p') {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    (s - 1) ^ (p' * (ν₁ / 2)) * (-(2 * (s - 1)) ^ ε / ε) ≤
      (-ε)⁻¹ * (3 : ℝ) ^ (p' * (ν₁ / 2)) * (2 : ℝ) ^ ε := by
  have hs1_pos : 0 < s - 1 := sub_pos.mpr hs1
  rw [Real.mul_rpow zero_le_two hs1_pos.le, show -(2 ^ ε * (s - 1) ^ ε) / ε =
      (-ε)⁻¹ * (s - 1) ^ ε * 2 ^ ε by rw [div_eq_mul_inv, ← neg_inv, neg_mul_eq_mul_neg]; ring,
    show (s - 1) ^ (p' * (ν₁ / 2)) * ((-ε)⁻¹ * (s - 1) ^ ε * 2 ^ ε) =
      (-ε)⁻¹ * ((s - 1) ^ (p' * (ν₁ / 2)) * (s - 1) ^ ε) * 2 ^ ε by ring, ← Real.rpow_add hs1_pos]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_one hs1_pos.le (by linarith) (by linarith)).trans
      (Real.one_le_rpow (by norm_num) (by positivity)))
    (inv_nonneg.mpr (by linarith))) (by positivity)

private lemma holder_Ioo_mid_bound {e_mid p' ν₁ : ℝ}
    (hcrit_mid : e_mid = -1 → 0 < ν₁) (hν1_lo : -(e_mid + 1) ≤ p' * (ν₁ / 2))
    (hp'_pos : 0 < p') (hν1_nn : 0 ≤ ν₁) :
    ∃ J > 0, ∀ {s : ℝ}, 1 < s → s < 2 → ∫⁻ t in Ioo (2 * s - 1) 4,
      ENNReal.ofReal ((s - 1) ^ (p' * (ν₁ / 2)) * (t - 1) ^ e_mid) ≤ ENNReal.ofReal J := by
  by_cases h1 : -1 < e_mid
  · refine ⟨(3 : ℝ) ^ (e_mid + 1) / (e_mid + 1) * (3 : ℝ) ^ (p' * (ν₁ / 2)),
      mul_pos (div_pos (by positivity) (by linarith)) (by positivity), fun {s} hs1 hs2 ↦ ?_⟩
    have hcoeff_nn : 0 ≤ (s - 1) ^ (p' * (ν₁ / 2)) := by positivity
    refine (lintegral_ofReal_mul_le_of_mono measurableSet_Ioo (B := Ioo 1 4)
      (Ioo_subset_Ioo (by linarith) le_rfl) hcoeff_nn fun _ _ ↦ le_rfl).trans ?_
    rw [lintegral_Ioo_sub_rpow (by norm_num : (1 : ℝ) ≤ 4) h1, show (4 : ℝ) - 1 = 3 by norm_num,
      ← ENNReal.ofReal_mul hcoeff_nn, mul_comm ((s - 1) ^ (p' * (ν₁ / 2)))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sub_pos.mpr hs1).le (by linarith) (by positivity))
      (div_nonneg (by positivity) (by linarith)))
  · by_cases h2 : e_mid < -1
    · refine ⟨(-(e_mid + 1))⁻¹ * (3 : ℝ) ^ (p' * (ν₁ / 2)) * (2 : ℝ) ^ (e_mid + 1),
        mul_pos (mul_pos (inv_pos.mpr (by linarith)) (by positivity)) (by positivity),
        fun {s} hs1 hs2 ↦ ?_⟩
      have hcoeff_nn : 0 ≤ (s - 1) ^ (p' * (ν₁ / 2)) := by positivity
      refine (lintegral_ofReal_mul_le_of_mono measurableSet_Ioo Ioo_subset_Ioi_self hcoeff_nn
        fun _ _ ↦ le_rfl).trans ?_
      rw [lintegral_Ioi_sub_rpow_of_lt (a := 1) (by linarith) h2,
        show 2 * s - 1 - 1 = 2 * (s - 1) by ring, ← ENNReal.ofReal_mul hcoeff_nn]
      exact ENNReal.ofReal_le_ofReal
        (holder_Ioo_mid_tail (by linarith) hν1_lo hν1_nn hp'_pos hs1 hs2)
    · have heq : e_mid = -1 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
      let ε := min (1 / 2) (p' * (hcrit_mid heq |> fun _ ↦ ν₁) / 4)
      have hν1_pos : 0 < ν₁ := hcrit_mid heq
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      refine ⟨(3 : ℝ) ^ ε / ε * (3 : ℝ) ^ (p' * (ν₁ / 2)) * (2 : ℝ) ^ (-ε),
        by positivity, fun {s} hs1 hs2 ↦ ?_⟩
      have hcoeff_nn : 0 ≤ (s - 1) ^ (p' * (ν₁ / 2)) * (3 : ℝ) ^ ε := by positivity
      refine (lintegral_ofReal_mul_le_of_mono measurableSet_Ioo Ioo_subset_Ioi_self hcoeff_nn
        (g := fun t ↦ (t - 1) ^ (-1 - ε)) fun t ht ↦ ?_).trans ?_
      · have ht1_pos : 0 < t - 1 := by linarith [ht.1, hs1]
        rw [show (t - 1) ^ e_mid = (t - 1) ^ ε * (t - 1) ^ (-1 - ε) by
          rw [← Real.rpow_add ht1_pos, heq]; congr 1; ring]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht1_pos.le
          (show t - 1 ≤ 3 by linarith [ht.2]) hε_pos.le) (by positivity)) (by positivity)).trans_eq
          (by ring)
      rw [lintegral_Ioi_sub_rpow_of_lt (a := 1) (by linarith) (by linarith : -1 - ε < -1),
        show 2 * s - 1 - 1 = 2 * (s - 1) by ring, show -1 - ε + 1 = -ε by ring,
        ← ENNReal.ofReal_mul hcoeff_nn, show (s - 1) ^ (p' * (ν₁ / 2)) * (3 : ℝ) ^ ε *
          (-(2 * (s - 1)) ^ (-ε) / -ε) = (3 : ℝ) ^ ε * ((s - 1) ^ (p' * (ν₁ / 2)) *
            (-(2 * (s - 1)) ^ (-ε) / -ε)) by ring]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (holder_Ioo_mid_tail
        (neg_lt_zero.mpr hε_pos) (by rw [neg_neg]; nlinarith [min_le_right (1 / 2) (p' * ν₁ / 4)])
        hν1_nn hp'_pos hs1 hs2) (by positivity)).trans_eq (by rw [neg_neg, div_eq_mul_inv]; ring))

private lemma holder_Ioi_s_lt_two_part1 {μ₁ μ₂ ν₁ ν₂ α p p' e_m nR : ℝ}
    (hp'_pos : 0 < p') (hp'_cancel : 1 - p' + p' / p = 0)
    (hk_pow : -1 < p' * (α / 2 - 1)) (he_m_eq : e_m = (μ₁ + nR) / 2 - 1)
    (hν1_lo : (μ₁ + nR) / p - α ≤ ν₁) :
    let a_1 := (3 : ℝ) ^ (p' * (ν₁ / 2)); let a_2 := (2 : ℝ) ^ (p' * max 0 (ν₂ - α + 1))
    ∃ C_12 > 0, ∀ {s : ℝ}, 1 < s → s < 2 →
      (s ^ 2 - 1) ^ (p' * (ν₁ / 2)) ≤ a_1 * (s - 1) ^ (p' * (ν₁ / 2)) →
      s ^ (p' * (ν₂ - α + 1)) ≤ a_2 → ∫⁻ t in Ioo s (2 * s - 1),
        ENNReal.ofReal (holderKern p' ν₁ ν₂ α e_m μ₂ p s t) ≤ ENNReal.ofReal C_12 := by
  intro a_1 a_2
  let K_1 := a_1 * a_2 * max ((2 : ℝ) ^ (-(e_m * (p' / p)))) ((15 : ℝ) ^ (-(e_m * (p' / p)))) *
    max ((1 : ℝ) ^ (-(μ₂ * (p' / p)))) ((4 : ℝ) ^ (-(μ₂ * (p' / p)))) *
    max ((2 : ℝ) ^ (p' * (α / 2 - 1))) ((5 : ℝ) ^ (p' * (α / 2 - 1)))
  let C_12 := K_1 / (p' * (α / 2 - 1) + 1)
  have hC12_pos : 0 < C_12 := by
    have : 0 < a_1 := by dsimp [a_1]; positivity
    have : 0 < a_2 := by dsimp [a_2]; positivity
    have := lt_max_rpow_left zero_lt_one (b := (4 : ℝ)) (e := -(μ₂ * (p' / p)))
    have := lt_max_rpow_left zero_lt_two (b := (5 : ℝ)) (e := p' * (α / 2 - 1))
    have := lt_max_rpow_left zero_lt_two (b := (15 : ℝ)) (e := -(e_m * (p' / p)))
    exact div_pos (by positivity) (by linarith)
  refine ⟨C_12, hC12_pos, fun {s} hs1 hs2 hs1_bd hs_bd2 ↦ ?_⟩
  have hs1_pos : 0 < s - 1 := sub_pos.mpr hs1
  let B := K_1 * (s - 1) ^ (p' * (ν₁ / 2) + -(e_m * (p' / p)))
  refine (lintegral_Ioo_sub_rpow_mul_le (C := B) (by linarith : s ≤ 2 * s - 1) hk_pow
    (by positivity) fun t ht ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have ht1 : 1 < t := hs1.trans ht.1; have hts_pos : 0 < t - s := sub_pos.mpr ht.1
    have hprod_ts : (t ^ 2 - s ^ 2) ^ (p' * (α / 2 - 1)) ≤
        max ((2 : ℝ) ^ (p' * (α / 2 - 1))) ((5 : ℝ) ^ (p' * (α / 2 - 1))) *
          (t - s) ^ (p' * (α / 2 - 1)) := by
      rw [show t ^ 2 - s ^ 2 = (t + s) * (t - s) by ring, Real.mul_rpow (by linarith) hts_pos.le]
      exact mul_le_mul_of_nonneg_right (rpow_le_max_of_mem 2 5 (t + s) (p' * (α / 2 - 1))
        zero_lt_two (by linarith) (by linarith [ht.2, hs2])) (by positivity)
    have hw1 := rpow_le_max_rpow_mul 2 15 (t ^ 2 - 1) (s - 1) (-(e_m * (p' / p)))
      zero_lt_two hs1_pos (by nlinarith [ht.1, hs1]) (by nlinarith [ht.2, hs1, hs2])
    have hw2 := rpow_le_max_of_mem 1 4 t (-(μ₂ * (p' / p))) zero_lt_one ht1.le
      (by linarith [ht.2, hs2])
    refine (mul_le_mul (mul_le_mul (mul_le_mul hs1_bd hs_bd2 (by positivity) (by positivity))
        hprod_ts (Real.rpow_nonneg (by nlinarith [ht.1, hs1]) _) (by positivity))
      (mul_le_mul hw1 hw2 (Real.rpow_nonneg (by linarith) _) (by positivity))
      (mul_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, hs1] : 0 ≤ t ^ 2 - 1) _)
        (Real.rpow_nonneg (by linarith) _)) (by positivity)).trans_eq ?_
    dsimp [B, K_1]; rw [Real.rpow_add hs1_pos]; ring
  · rw [show 2 * s - 1 - s = s - 1 by ring, show B * ((s - 1) ^ (p' * (α / 2 - 1) + 1) /
        (p' * (α / 2 - 1) + 1)) = C_12 * ((s - 1) ^ (p' * (ν₁ / 2) + -(e_m * (p' / p))) *
          (s - 1) ^ (p' * (α / 2 - 1) + 1)) by dsimp [B, C_12]; ring, ← Real.rpow_add hs1_pos,
      show p' * (ν₁ / 2) + -(e_m * (p' / p)) + (p' * (α / 2 - 1) + 1) =
        p' * (ν₁ + α - (μ₁ + nR) / p) / 2 by
        rw [he_m_eq]; linear_combination hp'_cancel]
    exact mul_le_of_le_one_right hC12_pos.le (Real.rpow_le_one hs1_pos.le (by linarith)
      (div_nonneg (mul_nonneg hp'_pos.le (by linarith)) zero_le_two))

private lemma holder_Ioi_s_lt_two_part2 {μ₁ μ₂ ν₁ ν₂ α p p' e_m nR : ℝ}
    (hp'_pos : 0 < p') (hp'_cancel : 1 - p' + p' / p = 0)
    (he_m_eq : e_m = (μ₁ + nR) / 2 - 1) (hν1_nn : 0 ≤ ν₁) (hν1_lo : (μ₁ + nR) / p - α ≤ ν₁)
    (hcrit_mid : p' * (α - (μ₁ + nR) / p) / 2 - 1 = -1 → 0 < ν₁) :
    let a_1 := (3 : ℝ) ^ (p' * (ν₁ / 2)); let a_2 := (2 : ℝ) ^ (p' * max 0 (ν₂ - α + 1))
    ∃ K_mid ≥ 0, ∀ {s : ℝ}, 1 < s → s < 2 →
      (s ^ 2 - 1) ^ (p' * (ν₁ / 2)) ≤ a_1 * (s - 1) ^ (p' * (ν₁ / 2)) →
      s ^ (p' * (ν₂ - α + 1)) ≤ a_2 → ∫⁻ t in Ioo (2 * s - 1) 4,
        ENNReal.ofReal (holderKern p' ν₁ ν₂ α e_m μ₂ p s t) ≤ ENNReal.ofReal K_mid := by
  intro a_1 a_2
  let e_mid := p' * (α - (μ₁ + nR) / p) / 2 - 1
  obtain ⟨J_mid, hJmid_pos, hmid_bd⟩ := holder_Ioo_mid_bound (e_mid := e_mid) (p' := p')
    (ν₁ := ν₁) hcrit_mid (by dsimp [e_mid]; nlinarith) hp'_pos hν1_nn
  let C_mid := a_1 * a_2 * max ((1 : ℝ) ^ (p' * (α / 2 - 1))) ((6 : ℝ) ^ (p' * (α / 2 - 1))) *
    max ((2 : ℝ) ^ (-(e_m * (p' / p)))) ((5 : ℝ) ^ (-(e_m * (p' / p)))) *
    max ((1 : ℝ) ^ (-(μ₂ * (p' / p)))) ((4 : ℝ) ^ (-(μ₂ * (p' / p))))
  have hCmid_nn : 0 ≤ C_mid := by
    have : 0 < a_1 := by dsimp [a_1]; positivity
    have : 0 < a_2 := by dsimp [a_2]; positivity
    have := lt_max_rpow_left zero_lt_one (b := (4 : ℝ)) (e := -(μ₂ * (p' / p)))
    have := lt_max_rpow_left zero_lt_one (b := (6 : ℝ)) (e := p' * (α / 2 - 1))
    have := lt_max_rpow_left zero_lt_two (b := (5 : ℝ)) (e := -(e_m * (p' / p)))
    positivity
  refine ⟨C_mid * J_mid, mul_nonneg hCmid_nn hJmid_pos.le, fun {s} hs1 hs2 hs1_bd hs_bd2 ↦ ?_⟩
  have hsub1 := lintegral_ofReal_mul_le_of_mono measurableSet_Ioo (B := Ioo (2 * s - 1) 4)
    le_rfl hCmid_nn (f := holderKern p' ν₁ ν₂ α e_m μ₂ p s)
    (g := fun t ↦ (s - 1) ^ (p' * (ν₁ / 2)) * (t - 1) ^ e_mid) fun t ht ↦ by
      have ht1 : 1 < t := by linarith [ht.1, hs1]
      have ht1_pos : 0 < t - 1 := sub_pos.mpr ht1
      have hts := rpow_le_max_rpow_mul 1 6 (t ^ 2 - s ^ 2) (t - 1) (p' * (α / 2 - 1))
        zero_lt_one ht1_pos (by nlinarith [ht.1, ht.2, hs1, hs2])
        (by nlinarith [ht.1, ht.2, hs1, hs2])
      have hw1 := rpow_le_max_rpow_mul 2 5 (t ^ 2 - 1) (t - 1) (-(e_m * (p' / p)))
        zero_lt_two ht1_pos (by nlinarith [ht.1, hs1]) (by nlinarith [ht.2])
      have hw2 := rpow_le_max_of_mem 1 4 t (-(μ₂ * (p' / p))) zero_lt_one ht1.le ht.2.le
      refine (mul_le_mul (mul_le_mul (mul_le_mul hs1_bd hs_bd2 (by positivity) (by positivity)) hts
          (Real.rpow_nonneg (by nlinarith [ht.1, hs1]) _) (by positivity))
        (mul_le_mul hw1 hw2 (Real.rpow_nonneg (by linarith) _) (by positivity))
        (mul_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, hs1] : 0 ≤ t ^ 2 - 1) _)
          (Real.rpow_nonneg (by linarith) _)) (by positivity)).trans_eq ?_
      have hexp_mid : p' * (α / 2 - 1) + -(e_m * (p' / p)) = e_mid := by
        dsimp [e_mid]; rw [he_m_eq]; linear_combination hp'_cancel
      rw [← hexp_mid, Real.rpow_add ht1_pos]; dsimp [C_mid]; ring
  rw [ENNReal.ofReal_mul hCmid_nn] at *
  exact hsub1.trans (mul_le_mul_of_nonneg_left (hmid_bd hs1 hs2) bot_le)

private lemma holder_Ioi_s_lt_two {μ₁ μ₂ ν₁ ν₂ α p p' q e_m nR : ℝ}
    (hp'_pos : 0 < p') (hp'_cancel : 1 - p' + p' / p = 0)
    (hk_pow : -1 < p' * (α / 2 - 1)) (hq_exp : p' * (α - 2 - (q - 1) / p) < -1)
    (h2em : 2 * e_m + μ₂ = q - 1) (he_m_eq : e_m = (μ₁ + nR) / 2 - 1)
    (hν1_nn : 0 ≤ ν₁) (hν1_lo : (μ₁ + nR) / p - α ≤ ν₁)
    (hcrit_mid : p' * (α - (μ₁ + nR) / p) / 2 - 1 = -1 → 0 < ν₁) :
    ∃ K > 0, ∀ {s : ℝ}, 1 < s → s < 2 →
      ∫⁻ t in Ioi s, ENNReal.ofReal (holderKern p' ν₁ ν₂ α e_m μ₂ p s t) ≤ ENNReal.ofReal K := by
  let a_1 := (3 : ℝ) ^ (p' * (ν₁ / 2)); let a_2 := (2 : ℝ) ^ (p' * max 0 (ν₂ - α + 1))
  let C_w := max ((3 / 4 : ℝ) ^ (-(e_m * (p' / p)))) ((1 : ℝ) ^ (-(e_m * (p' / p))))
  let C_ts := max ((3 / 4 : ℝ) ^ (p' * (α / 2 - 1))) ((1 : ℝ) ^ (p' * (α / 2 - 1)))
  let K_4 := C_ts * C_w *
    (-(4 : ℝ) ^ (p' * (α - 2 - (q - 1) / p) + 1) / (p' * (α - 2 - (q - 1) / p) + 1))
  have ha1_pos : 0 < a_1 := Real.rpow_pos_of_pos zero_lt_three _
  have ha2_pos : 0 < a_2 := Real.rpow_pos_of_pos zero_lt_two _
  have hK4_nn : 0 ≤ K_4 := mul_nonneg (mul_pos (lt_max_of_lt_right (by positivity))
    (lt_max_of_lt_right (by positivity))).le (by
      rw [neg_div]; exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (by norm_num) _) (by linarith)))
  obtain ⟨C_12, hC12_pos, hpart1⟩ := holder_Ioi_s_lt_two_part1 (μ₂ := μ₂) (ν₂ := ν₂) hp'_pos
    hp'_cancel hk_pow he_m_eq hν1_lo
  obtain ⟨K_mid, hKmid_nn, hpart2⟩ := holder_Ioi_s_lt_two_part2 (μ₂ := μ₂) (ν₂ := ν₂) hp'_pos
    hp'_cancel he_m_eq hν1_nn hν1_lo hcrit_mid
  refine ⟨C_12 + K_mid + a_1 * a_2 * K_4, by positivity, fun {s} hs1 hs2 ↦ ?_⟩
  have hs21_pos : 0 < s ^ 2 - 1 := by nlinarith
  have hs_bd2 : s ^ (p' * (ν₂ - α + 1)) ≤ a_2 :=
    (Real.rpow_le_rpow_of_exponent_le hs1.le (mul_le_mul_of_nonneg_left (le_max_right _ _)
      hp'_pos.le)).trans (Real.rpow_le_rpow (by linarith) hs2.le
      (mul_nonneg hp'_pos.le (le_max_left _ _)))
  have hs1_bd : (s ^ 2 - 1) ^ (p' * (ν₁ / 2)) ≤ a_1 * (s - 1) ^ (p' * (ν₁ / 2)) :=
    (Real.rpow_le_rpow hs21_pos.le (by nlinarith) (by positivity)).trans_eq
      (Real.mul_rpow zero_le_three (sub_pos.mpr hs1).le)
  have hs1_c : (s ^ 2 - 1) ^ (p' * (ν₁ / 2)) ≤ a_1 :=
    Real.rpow_le_rpow hs21_pos.le (by nlinarith) (by positivity)
  have hpart4 : ∫⁻ t in Ioi (4 : ℝ),
      ENNReal.ofReal (holderKern p' ν₁ ν₂ α e_m μ₂ p s t) ≤ ENNReal.ofReal (a_1 * a_2 * K_4) := by
    have hpre_nn : 0 ≤ a_1 * a_2 := mul_nonneg ha1_pos.le ha2_pos.le
    refine (lintegral_ofReal_mul_le_of_mono measurableSet_Ioi le_rfl hpre_nn
      (f := holderKern p' ν₁ ν₂ α e_m μ₂ p s) (g := fun t ↦ (t ^ 2 - s ^ 2) ^ (p' * (α / 2 - 1)) *
        ((t ^ 2 - 1) ^ (-(e_m * (p' / p))) * t ^ (-(μ₂ * (p' / p)))))
      fun t (ht : 4 < t) ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left (kern_tail_integral_bound (b := 4) hq_exp h2em hs1.le
        (by norm_num) (by linarith)) bot_le).trans_eq (ENNReal.ofReal_mul hpre_nn).symm)
    rw [holderKern, mul_assoc ((s ^ 2 - 1) ^ (p' * (ν₁ / 2)) * s ^ (p' * (ν₂ - α + 1)))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hs1_c hs_bd2 (Real.rpow_nonneg (by linarith) _) ha1_pos.le)
      (mul_nonneg (Real.rpow_nonneg (by nlinarith [ht, hs2]) _) (mul_nonneg
        (Real.rpow_nonneg (by nlinarith [ht]) _) (Real.rpow_nonneg (by linarith) _)))
  refine ((setLIntegral_Ioi_split (b := 4) s _).trans (add_le_add
    ((setLIntegral_Ioo_split (a := s) (c := 2 * s - 1) (b := 4) _).trans
      (add_le_add (hpart1 hs1 hs2 hs1_bd hs_bd2) (hpart2 hs1 hs2 hs1_bd hs_bd2)))
    hpart4)).trans_eq ?_
  rw [← ENNReal.ofReal_add hC12_pos.le hKmid_nn,
    ← ENNReal.ofReal_add (add_nonneg hC12_pos.le hKmid_nn) (by positivity)]

private lemma lpLInfinitySufficient_p_gt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p : ℝ}
    (hp1 : 1 < p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (h_kern : -1 < p / (p - 1) * (α / 2 - 1)) (hcond : RadialLInfinityCond m α μ₁ μ₂ ν₁ ν₂ p)
    (hcrit : p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α → 0 < ν₁) :
    RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p := by
  obtain ⟨hν1_nn, hν1_lo, hν_hi⟩ := hcond; have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hpc := Real.HolderConjugate.conjExponent hp1; set p' := p.conjExponent
  have hp'_eq : p' = p / (p - 1) := hpc.conjugate_eq; have hp'_pos : 0 < p' := hpc.symm.pos
  have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp1
  have hp'_cancel : 1 - p' + p' / p = 0 := by
    rw [hp'_eq]; field_simp [hp_pos.ne', hpm1_pos.ne']; ring
  have hk_pow : -1 < p' * (α / 2 - 1) := by rwa [hp'_eq]
  set nR : ℝ := ((m + 1 : ℕ) : ℝ); set e_m := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  set q := μ₁ + μ₂ + nR - 1
  have he_m_eq : e_m = (μ₁ + nR) / 2 - 1 := by dsimp [e_m, nR]; push_cast; ring
  have h2em : 2 * e_m + μ₂ = q - 1 := by dsimp [e_m, q, nR]; push_cast; ring
  have hq_exp : p' * (α - 2 - (q - 1) / p) < -1 := by
    have h2 : α - 2 - (q - 1) / p < -1 + 1 / p := by
      rw [sub_div]; linarith [(lt_div_iff₀ hp_pos).mpr hp_lt]
    have h4 : p' * (-1 + 1 / p) = -1 := by linear_combination hp'_cancel
    linarith [mul_lt_mul_of_pos_left h2 hp'_pos]
  have he_crit : p' * (α - (μ₁ + nR) / p) / 2 - 1 = -1 → 0 < ν₁ := fun heq ↦ hcrit (by
    have hα0 : 0 < α := by
      by_contra! hα0; have hpi : 1 ≤ p' := by rw [hp'_eq, one_le_div hpm1_pos]; linarith
      nlinarith
    have h1' : α - (μ₁ + nR) / p = 0 := by nlinarith
    field_simp [hα0.ne', hp_pos.ne'] at h1' ⊢; linarith)
  obtain ⟨J_s1, hJs1_pos, hbd_s1⟩ := holder_Ioi_s_lt_two (ν₂ := ν₂) hp'_pos hp'_cancel hk_pow
    hq_exp h2em he_m_eq hν1_nn hν1_lo he_crit
  obtain ⟨J_lg, hJlg_pos, hbd_lg⟩ :=
    holder_Ioi_s_ge_two hp'_pos hp'_cancel hk_pow hq_exp h2em hν1_nn hν_hi
  set J_bound := max J_s1 J_lg; have hJb_pos : 0 < J_bound := lt_max_of_lt_right hJlg_pos
  have hsp_k := sphereArea_pos hk1; have hsp_m1 := sphereArea_pos (Nat.le_add_left 1 m)
  refine radialLInfinityBound_of_ae_bound hk1 hk (mul_pos (div_pos hsp_k
    (Real.rpow_pos_of_pos hsp_m1 (1 / p))) (Real.rpow_pos_of_pos hJb_pos (1 / p')))
    fun g₀ hg₀_sm s hs1 ↦ ?_
  have hs_pos : 0 < s := zero_lt_one.trans hs1; have hs21_pos : 0 < s ^ 2 - 1 := by nlinarith
  let F : ℝ → ℝ≥0∞ := fun t ↦ ‖g₀ t‖ₑ * ENNReal.ofReal (((t ^ 2 - 1) ^ e_m * t ^ μ₂) ^ (1 / p))
  let G : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal
    ((t ^ 2 - s ^ 2) ^ (α / 2 - 1) * ((t ^ 2 - 1) ^ e_m * t ^ μ₂) ^ (-(1 / p)))
  have hholder : ∫⁻ t in Ioi s, ENNReal.ofReal ((t ^ 2 - s ^ 2) ^ (α / 2 - 1)) * ‖g₀ t‖ₑ ≤
      (∫⁻ t in Ioi s, F t ^ p) ^ (1 / p) * (∫⁻ t in Ioi s, G t ^ p') ^ (1 / p') := by
    refine (setLIntegral_congr_fun measurableSet_Ioi fun t (ht : s < t) ↦ by
      have ht1 : 1 < t := hs1.trans ht; have ht_pos : 0 < t := zero_lt_one.trans ht1
      have ht21 : 0 < t ^ 2 - 1 := by nlinarith
      have hwt : 0 < (t ^ 2 - 1) ^ e_m * t ^ μ₂ := by positivity
      change _ = F t * G t
      rw [show F t * G t = ‖g₀ t‖ₑ * (ENNReal.ofReal (((t ^ 2 - 1) ^ e_m * t ^ μ₂) ^ (1 / p)) *
            ENNReal.ofReal ((t ^ 2 - s ^ 2) ^ (α / 2 - 1) *
              ((t ^ 2 - 1) ^ e_m * t ^ μ₂) ^ (-(1 / p)))) by simp only [F, G]; ring,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hwt.le _), mul_left_comm, ← Real.rpow_add hwt,
        add_neg_cancel, Real.rpow_zero, mul_one, mul_comm]).trans_le
      (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi s)) hpc
        ((hg₀_sm.eNorm.aemeasurable).mul ((((measurable_id.pow_const 2).sub
          measurable_const).pow_const e_m |>.mul (measurable_id.pow_const μ₂)).pow_const
          (1 / p)).ennreal_ofReal.aemeasurable)
        (((((measurable_id.pow_const 2).sub measurable_const).pow_const (α / 2 - 1)).mul
          ((((measurable_id.pow_const 2).sub measurable_const).pow_const e_m |>.mul
          (measurable_id.pow_const μ₂)).pow_const (-(1 / p)))).ennreal_ofReal.aemeasurable))
  have hF_lp : (∫⁻ t in Ioi s, F t ^ p) ^ (1 / p) ≤ (ENNReal.ofReal (sphereArea (m + 1)))⁻¹ ^
      (1 / p) * weightedELpNormHyp m (ENNReal.ofReal p) μ₁ μ₂ (radialHypOf m g₀) := by
    rw [weightedELpNormHyp_radialHypOf hp_pos μ₁ μ₂ hg₀_sm, ENNReal.mul_rpow_of_nonneg _ _
      (by positivity), ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hsp_m1).ne' ENNReal.ofReal_ne_top,
      ENNReal.one_rpow, one_mul]
    refine ENNReal.rpow_le_rpow ((setLIntegral_mono' measurableSet_Ioi fun t (ht : s < t) ↦
        ?_).trans (lintegral_mono_set (Ioi_subset_Ioi hs1.le))) (by positivity)
    have ht1 : 1 < t := hs1.trans ht; have ht_pos : 0 < t := zero_lt_one.trans ht1
    have ht21 : 0 < t ^ 2 - 1 := by nlinarith
    have hwt : 0 ≤ (t ^ 2 - 1) ^ e_m * t ^ μ₂ := by positivity
    change (‖g₀ t‖ₑ * ENNReal.ofReal (((t ^ 2 - 1) ^ e_m * t ^ μ₂) ^ (1 / p))) ^ p ≤ _
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg hwt _) hp_pos.le, ← Real.rpow_mul hwt, one_div_mul_cancel hp_pos.ne',
      Real.rpow_one, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hJ_int : (∫⁻ t in Ioi s, ENNReal.ofReal (((s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1)) ^ p') *
      G t ^ p') ≤ ENNReal.ofReal J_bound := by
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t (ht : s < t) ↦ by
      have ht1 : 1 < t := hs1.trans ht; have ht_pos : 0 < t := zero_lt_one.trans ht1
      have ht21_pos : 0 < t ^ 2 - 1 := by nlinarith
      have hts2_pos : 0 < t ^ 2 - s ^ 2 := by nlinarith
      have hwt_pos : 0 < (t ^ 2 - 1) ^ e_m * t ^ μ₂ := by positivity
      have hs_pre_nn : 0 ≤ (s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1) := by positivity
      change ENNReal.ofReal (((s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1)) ^ p') *
          (ENNReal.ofReal ((t ^ 2 - s ^ 2) ^ (α / 2 - 1) *
            ((t ^ 2 - 1) ^ e_m * t ^ μ₂) ^ (-(1 / p)))) ^ p' =
        ENNReal.ofReal (holderKern p' ν₁ ν₂ α e_m μ₂ p s t)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp'_pos.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hs_pre_nn _)]
      congr 1
      rw [holderKern, Real.mul_rpow (Real.rpow_nonneg hs21_pos.le _)
          (Real.rpow_nonneg hs_pos.le _), Real.mul_rpow (Real.rpow_nonneg hts2_pos.le _)
          (Real.rpow_nonneg hwt_pos.le _), ← Real.rpow_mul hwt_pos.le, Real.mul_rpow
          (Real.rpow_nonneg ht21_pos.le _) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul hs21_pos.le, ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hts2_pos.le,
        ← Real.rpow_mul ht21_pos.le, ← Real.rpow_mul ht_pos.le, mul_comm (ν₁ / 2) p',
        mul_comm (ν₂ - α + 1) p', mul_comm (α / 2 - 1) p', show -(1 / p) * p' = -(p' / p) by ring,
        show e_m * -(p' / p) = -(e_m * (p' / p)) by ring,
        show μ₂ * -(p' / p) = -(μ₂ * (p' / p)) by ring,
        ← mul_assoc ((s ^ 2 - 1) ^ (p' * (ν₁ / 2)) * s ^ (p' * (ν₂ - α + 1)))])]
    by_cases hs2 : s < 2
    · exact (hbd_s1 hs1 hs2).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact (hbd_lg (le_of_not_gt hs2)).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hpref : ENNReal.ofReal (sphereArea k * ((s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1))) *
      (∫⁻ t in Ioi s, G t ^ p') ^ (1 / p') ≤
      ENNReal.ofReal (sphereArea k * J_bound ^ (1 / p')) := by
    have hs_pre_nn : 0 ≤ (s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1) := by positivity
    rw [ENNReal.ofReal_mul hsp_k.le, mul_assoc, ENNReal.ofReal_mul hsp_k.le]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    rw [show (s ^ 2 - 1) ^ (ν₁ / 2) * s ^ (ν₂ - α + 1) = (((s ^ 2 - 1) ^ (ν₁ / 2) *
          s ^ (ν₂ - α + 1)) ^ p') ^ (1 / p') by
          rw [← Real.rpow_mul hs_pre_nn, mul_one_div_cancel hp'_pos.ne', Real.rpow_one],
      ← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs_pre_nn _) (by positivity),
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top]
    exact (ENNReal.rpow_le_rpow hJ_int (by positivity)).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg hJb_pos.le (by positivity))
  refine (mul_le_mul_of_nonneg_left hholder bot_le).trans ?_; rw [← mul_assoc, mul_right_comm]
  refine (mul_le_mul hpref hF_lp bot_le bot_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (div_pos hsp_k (Real.rpow_pos_of_pos hsp_m1 (1 / p))).le,
    ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hsp_m1 (1 / p)),
    ← ENNReal.ofReal_rpow_of_nonneg hsp_m1.le (one_div_pos.mpr hp_pos).le,
    div_eq_mul_inv (ENNReal.ofReal (sphereArea k)), ENNReal.inv_rpow, ENNReal.ofReal_mul hsp_k.le,
    mul_assoc (ENNReal.ofReal (sphereArea k)), ← mul_assoc (ENNReal.ofReal (J_bound ^ (1 / p'))),
    mul_comm (ENNReal.ofReal (J_bound ^ (1 / p'))), ← mul_assoc (ENNReal.ofReal (sphereArea k)),
    ← mul_assoc (ENNReal.ofReal (sphereArea k))]

/-- Sufficiency for radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness
when `2 ≤ α`. -/
theorem lpLInfinitySufficient_alpha_ge_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p : ℝ} (hα : 2 ≤ α)
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (hcond : RadialLInfinityCond m α μ₁ μ₂ ν₁ ν₂ p)
    (hcrit_nu : p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α → 0 < ν₁) :
    RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
  · exact lpLInfinitySufficient_p_eq_one hk1 hk hα (by simpa using hp_lt) hcond
  · exact lpLInfinitySufficient_p_gt_one hk1 hk hp_gt1 hp_lt (by
      have : 0 ≤ p / (p - 1) * (α / 2 - 1) :=
        mul_nonneg (div_pos (zero_lt_one.trans hp_gt1) (sub_pos.mpr hp_gt1)).le (by linarith)
      linarith) hcond hcrit_nu

/-- Sufficiency for radial `L^p_{μ₁, μ₂}(ℍ^{m+1}) → L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}))` boundedness
when `1 ≤ α < 2` and `2 / α < p`. -/
theorem lpLInfinitySufficient_alpha_lt_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) {α μ₁ μ₂ ν₁ ν₂ p : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    (hp_gt : 2 / α < p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (hcond : RadialLInfinityCond m α μ₁ μ₂ ν₁ ν₂ p)
    (hcrit_nu : p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α → 0 < ν₁) :
    RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p := by
  have hp1 : 1 < p := lt_trans (by rw [one_lt_div (by linarith)]; exact hα2) hp_gt
  refine lpLInfinitySufficient_p_gt_one hk1 hk hp1 hp_lt ?_ hcond hcrit_nu
  have h2 : 2 < p * α := (div_lt_iff₀ (by linarith : 0 < α)).mp hp_gt
  rw [neg_lt_iff_pos_add, div_mul_eq_mul_div, ← div_add_same (sub_pos.mpr hp1).ne']
  exact div_pos (by linarith) (sub_pos.mpr hp1)

/-- Sharp `L^p → L^∞` characterization for `2 ≤ α`: `RadialLInfinityBound` holds iff
`RadialLInfinityCond` holds. -/
theorem lpLInfinityIff_alpha_ge_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p : ℝ} (hα : 2 ≤ α)
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (hcrit_nu : p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α → 0 < ν₁) :
    RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p ↔ RadialLInfinityCond m α μ₁ μ₂ ν₁ ν₂ p :=
  ⟨lpLInfinityNecessary hk1 hk hp1,
   fun h ↦ lpLInfinitySufficient_alpha_ge_two hk1 hk hα hp1 hp_lt h hcrit_nu⟩

/-- Sharp `L^p → L^∞` characterization for `1 ≤ α < 2`: `RadialLInfinityBound` holds iff
`RadialLInfinityCond` holds and `2 / α < p`. -/
theorem lpLInfinityIff_alpha_lt_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ ν₁ ν₂ p : ℝ} (hα1 : 1 ≤ α) (hα2 : α < 2)
    (hp1 : 1 ≤ p) (hp_lt : (α - 1) * p < μ₁ + μ₂ + ((m + 1 : ℕ) : ℝ) - 1)
    (hcrit_nu : p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α → 0 < ν₁) :
    RadialLInfinityBound E m k hk1 hk α μ₁ μ₂ ν₁ ν₂ p ↔
      RadialLInfinityCond m α μ₁ μ₂ ν₁ ν₂ p ∧ 2 / α < p := by
  refine ⟨fun h ↦ ⟨lpLInfinityNecessary hk1 hk hp1 h, ?_⟩,
    fun ⟨hcond, hp_gt⟩ ↦
      lpLInfinitySufficient_alpha_lt_two hk1 hk hα1 hα2 hp_gt hp_lt hcond hcrit_nu⟩
  rcases eq_or_lt_of_le (example5_7_p_ge_two_div_alpha hk1 hk hα1
      (zero_lt_one.trans_le hp1) h) with hpeq | hpgt
  · exact absurd (hpeq ▸ h) (remark5_8_p_eq_two_div_alpha_fail hk1 hk hα1 hα2)
  · exact hpgt

end Papers.arxiv_2610_39502

end
