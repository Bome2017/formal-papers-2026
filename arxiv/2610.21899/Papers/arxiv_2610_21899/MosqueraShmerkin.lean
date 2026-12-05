module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Stephan, "Isaac's Condition (TU) is
   false", arXiv:2610.21899 (v1), https://arxiv.org/abs/2610.21899v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_21899/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_21899.SelfSimilarMeasure
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Polynomial Fourier Decay of Smooth Images of Homogeneous Self-Similar Measures

This module proves the Mosquera–Shmerkin polynomial Fourier decay theorem for pushforwards of
non-atomic homogeneous self-similar probability measures under strictly convex `C²` maps
`F : ℝ → ℝ`, unconditionally under standard Lean axioms via multiscale linearization and block
conditioning, for Ralf Stephan, *"Isaac's Condition (TU) is false"* (`arXiv:2610.21899v1`).

## Main declarations

* `Papers.arxiv_2610_21899.fourierDecay_smoothImage`: power Fourier decay for
  `(ssMeasure p t a).map F` whenever `0 < a < 1`, all digit weights `p i` are nonzero,
  `ssMeasure p t a` has no atoms, `F ∈ C²(ℝ)`, and `0 < deriv (deriv F) x` for all `x`.

## Source correspondence

* `paper-Isaac-TU.tex`:
  * `\label{thm:ms}` (Mosquera–Shmerkin) — `fourierDecay_smoothImage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21899

open Filter Finset MeasureTheory
open scoped ENNReal Topology

private lemma sum_pmf_toReal {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∑ i : ι, (p i).toReal = 1 := by
  have hsum : ∑ i : ι, p i = 1 := (tsum_fintype (L := .unconditional _) p).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), hsum, ENNReal.toReal_one]

private lemma integral_pi_fin_pmf {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : PMF ι) (k : ℕ) (g : (Fin k → ι) → ℝ) :
    ∫ w : Fin k → ι, g w ∂(Measure.pi fun _ : Fin k ↦ p.toMeasure) =
      ∑ w : Fin k → ι, (∏ j : Fin k, (p (w j)).toReal) * g w := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [smul_eq_mul]; congr 1
  have hsing : ({w} : Set (Fin k → ι)) = Set.univ.pi (fun j : Fin k ↦ {w j}) :=
    (Set.univ_pi_singleton w).symm
  rw [Measure.real, hsing, Measure.pi_pi]
  simp_rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  exact ENNReal.toReal_prod Finset.univ fun j ↦ p (w j)


/-! ### Step D: `C²` calculus bounds and multiscale linearization -/

private lemma mvt_on_Icc {g : ℝ → ℝ} (hg : Differentiable ℝ g) {a b : ℝ} {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ∃ ζ ∈ Set.Icc a b, (min x y ≤ ζ ∧ ζ ≤ max x y) ∧ deriv g ζ * (y - x) = g y - g x := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨ζ, hζ, hslope⟩ :=
      exists_deriv_eq_slope g hxy hg.continuous.continuousOn hg.differentiableOn
    refine ⟨ζ, ⟨hx.1.trans hζ.1.le, hζ.2.le.trans hy.2⟩,
      ⟨(min_eq_left hxy.le).trans_le hζ.1.le, hζ.2.le.trans (max_eq_right hxy.le).ge⟩, ?_⟩
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
  · exact ⟨x, hx, ⟨by simp, by simp⟩, by simp⟩
  · obtain ⟨ζ, hζ, hslope⟩ :=
      exists_deriv_eq_slope g hyx hg.continuous.continuousOn hg.differentiableOn
    refine ⟨ζ, ⟨hy.1.trans hζ.1.le, hζ.2.le.trans hx.2⟩,
      ⟨(min_eq_right hyx.le).trans_le hζ.1.le, hζ.2.le.trans (max_eq_left hyx.le).ge⟩, ?_⟩
    have hmul : deriv g ζ * (x - y) = g x - g y := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')]
    linarith

private lemma deriv_lipschitz_on_Icc {F : ℝ → ℝ} (hDiffF' : Differentiable ℝ (deriv F))
    {M C₂ : ℝ} (hF''_le : ∀ z ∈ Set.Icc (-2 * M) (2 * M), |deriv (deriv F) z| ≤ C₂)
    {x y : ℝ} (hx : x ∈ Set.Icc (-2 * M) (2 * M)) (hy : y ∈ Set.Icc (-2 * M) (2 * M)) :
    |deriv F y - deriv F x| ≤ C₂ * |y - x| := by
  obtain ⟨ζ, hζ_mem, -, heq⟩ := mvt_on_Icc hDiffF' hx hy
  rw [← heq, abs_mul]
  exact mul_le_mul_of_nonneg_right (hF''_le ζ hζ_mem) (abs_nonneg _)

/-! ### Step E: Block decomposition of `Fin k → ι` and multiscale conditioning -/

private def glueBlock {ι : Type*} {k : ℕ} (e m : ℕ)
    (u_rest : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m)} → ι) (b : Fin m → ι) (j : Fin k) : ι :=
  if h : e ≤ j.1 ∧ j.1 < e + m then b ⟨j.1 - e, by omega⟩ else u_rest ⟨j, h⟩

private def glueBlockEquiv {ι : Type*} {k e m : ℕ} (hem : e + m ≤ k) :
    (({j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m)} → ι) × (Fin m → ι)) ≃ (Fin k → ι) where
  toFun q := glueBlock e m q.1 q.2
  invFun w := (fun j ↦ w j.1, fun l ↦ w ⟨e + l.1, by omega⟩)
  left_inv := by
    rintro ⟨u_rest, b⟩
    ext j
    · simp [glueBlock, j.2]
    · have hmem : e ≤ e + j.1 ∧ e + j.1 < e + m := ⟨by omega, by omega⟩
      simp only [glueBlock, dite_eq_left hmem]
      congr 1; ext; dsimp; omega
  right_inv := by
    intro w; ext j
    by_cases h : e ≤ j.1 ∧ j.1 < e + m
    · simp only [glueBlock, dite_eq_left h]; congr 1; ext; dsimp; omega
    · simp only [glueBlock, dite_eq_right h]

private lemma prod_glueBlock {ι : Type*} {k e m : ℕ} (hem : e + m ≤ k) (g : ι → ℝ)
    (u_rest : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m)} → ι) (b : Fin m → ι) :
    (∏ j : Fin k, g (glueBlock e m u_rest b j)) =
      (∏ j : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m)}, g (u_rest j)) *
      (∏ l : Fin m, g (b l)) := by
  classical
  let P : Fin k → Prop := fun j ↦ e ≤ j.1 ∧ j.1 < e + m
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P (fun j ↦ g (glueBlock e m u_rest b j)),
    mul_comm]
  congr 1
  · symm
    refine Finset.prod_bij (fun (j : {j : Fin k // ¬ P j}) _ ↦ j.1) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
    · intro j₁ _ j₂ _ heq; exact Subtype.ext heq
    · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
    · intro j _; simp [glueBlock, show ¬ (e ≤ j.1.1 ∧ j.1.1 < e + m) from j.2]
  · symm
    refine Finset.prod_bij (fun (l : Fin m) _ ↦ (⟨e + l.1, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]; omega
    · intro l₁ _ l₂ _ heq; ext; have hval := congr_arg Fin.val heq; dsimp at hval; omega
    · intro j hj
      have hjP : e ≤ j.1 ∧ j.1 < e + m := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1 - e, by omega⟩, Finset.mem_univ _, ?_⟩; ext; dsimp; omega
    · intro l _
      have hlP : e ≤ e + l.1 ∧ e + l.1 < e + m := ⟨by omega, by omega⟩
      simp only [glueBlock, dite_eq_left hlP]
      congr 2; ext; dsimp; omega

private lemma sum_block_weights_eq_one {ι : Type*} [Fintype ι] (p : PMF ι) (m : ℕ) :
    ∑ b : Fin m → ι, ∏ l : Fin m, (p (b l)).toReal = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : ι) ↦ (p i).toReal)]
  simp [sum_pmf_toReal p]

private lemma ssFinTrunc_glueBlock_of_le {ι : Type*} {k e m d : ℕ} (t : ι → ℝ) (a : ℝ)
    (hde : d ≤ e) (u_rest : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m)} → ι)
    (b₁ b₂ : Fin m → ι) :
    ssFinTrunc t a d (glueBlock e m u_rest b₁) =
      ssFinTrunc t a d (glueBlock e m u_rest b₂) := by
  rw [ssFinTrunc_def, ssFinTrunc_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hjd
  · have hnot : ¬ (e ≤ j.1 ∧ j.1 < e + m) := by omega
    simp [glueBlock, hnot]
  · rfl

private def blockVal {ι : Type*} {m : ℕ} (t : ι → ℝ) (a : ℝ) (b : Fin m → ι) : ℝ :=
  ∑ l : Fin m, t (b l) * a ^ ((l : ℕ) + 1)

private lemma abs_blockVal_le {ι : Type*} [Fintype ι] (i₀ : ι) {m : ℕ} (t : ι → ℝ) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (b : Fin m → ι) :
    |blockVal t a b| ≤ 1 + (∑ i : ι, |t i|) * a / (1 - a) := by
  have hEq : blockVal t a b = ssFinPrefix t a m b := by
    rw [ssFinPrefix_def]; rfl
  rw [hEq, ssFinPrefix_eq_ssFinTrunc]
  exact abs_ssFinTrunc_le i₀ t ha₀ ha₁ le_rfl b

private lemma ssFinTrunc_glueBlock_add {ι : Type*} {k e m : ℕ} (hem : e + m ≤ k)
    (t : ι → ℝ) (a : ℝ) (u_rest : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m)} → ι)
    (b b₀ : Fin m → ι) :
    ssFinTrunc t a (e + m) (glueBlock e m u_rest b) =
      ssFinTrunc t a e (glueBlock e m u_rest b₀) + a ^ e * blockVal t a b := by
  classical
  rw [ssFinTrunc_def, ssFinTrunc_def]
  unfold blockVal
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ (j : ℕ) < e)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ (j : ℕ) < e)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ (j : ℕ) < e),
        (if (j : ℕ) < e then t (glueBlock e m u_rest b₀ j) * a ^ ((j : ℕ) + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : ¬ (j : ℕ) < e := (Finset.mem_filter.mp hj).2
      simp [hne]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hje : (j : ℕ) < e := (Finset.mem_filter.mp hj).2
    have hjem : (j : ℕ) < e + m := by omega
    have hnot : ¬ (e ≤ j.1 ∧ j.1 < e + m) := by omega
    simp only [ite_eq_left hje, ite_eq_left hjem, glueBlock, dite_eq_right hnot]
  · rw [Finset.mul_sum]
    have hsplit2 : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ (j : ℕ) < e),
        (if (j : ℕ) < e + m then t (glueBlock e m u_rest b j) * a ^ ((j : ℕ) + 1) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ e ≤ j.1 ∧ j.1 < e + m),
          t (glueBlock e m u_rest b j) * a ^ ((j : ℕ) + 1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hsplit2]; symm
    refine Finset.sum_bij (fun (l : Fin m) _ ↦ (⟨e + l.1, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro l₁ _ l₂ _ heq; ext; have hval := congr_arg Fin.val heq; dsimp at hval; omega
    · intro j hj
      have hjP : e ≤ j.1 ∧ j.1 < e + m := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.1 - e, by omega⟩, Finset.mem_univ _, ?_⟩; ext; dsimp; omega
    · intro l _
      have hlP : e ≤ e + l.1 ∧ e + l.1 < e + m := ⟨by omega, by omega⟩
      simp only [glueBlock, dite_eq_left hlP]
      have hidx : (⟨e + l.1 - e, by omega⟩ : Fin m) = l := by ext; dsimp; omega
      rw [hidx, show e + l.1 + 1 = e + (l.1 + 1) by omega, pow_add]; ring

private lemma multiscale_inner_step {ι : Type*} [Fintype ι] (p : PMF ι) (t : ι → ℝ)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) {F : ℝ → ℝ} (hDiffF' : Differentiable ℝ (deriv F))
    {i₁ i₂ : ι} (hi₁₂ : i₁ ≠ i₂) {M c₂ C₂ δ_F p₀ δ₀ s₀ η₀ B₀ γ : ℝ} (hc₂_pos : 0 < c₂)
    (hη₀_pos : 0 < η₀) (hp₀_pos : 0 < p₀) (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 8)
    (hδ₀_def : δ₀ = a / 8)
    (hp₀_def : p₀ = min (p i₁).toReal (p i₂).toReal)
    (hs₀_def : s₀ = Real.sin (Real.pi * δ₀)) (hη₀_def : η₀ = p₀ ^ 2 * s₀ ^ 2)
    (hB₀_def : B₀ = 1 / (2 * a * (t i₂ - t i₁) ^ 2 * c₂))
    {K₀ m₀ k e N_tot n_r : ℕ} (hm₀_1 : (C₂ / (2 * a ^ 2 * c₂)) * a ^ m₀ ≤ 3 / 8)
    (hK₀ : 2 * a ^ K₀ * M ≤ δ_F) (hM_def : M = 1 + (∑ i : ι, |t i|) * a / (1 - a))
    (hγ_def : γ = 1 - p₀ ^ m₀ * η₀)
    (hF''_ge : ∀ z ∈ Set.Icc (-2 * M) (2 * M), c₂ ≤ deriv (deriv F) z)
    (hF''_le : ∀ z ∈ Set.Icc (-2 * M) (2 * M), deriv (deriv F) z ≤ C₂)
    (hF''_osc : ∀ x ∈ Set.Icc (-2 * M) (2 * M), ∀ y ∈ Set.Icc (-2 * M) (2 * M),
      |x - y| ≤ δ_F → |deriv (deriv F) x - deriv (deriv F) y| ≤ (1 / 5) * c₂)
    (hem : e + m₀ ≤ k) (hKe : K₀ ≤ e) (hΔ_pos : 0 < t i₂ - t i₁) (hδ_F_pos : 0 < δ_F)
    (hexp : k + (n_r + 1) + e = N_tot) {u : ℝ} (hN_lo : B₀ ≤ |u| * a ^ N_tot)
    (hN_hi : |u| * a ^ N_tot ≤ a⁻¹ * B₀)
    (u_rest : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m₀)} → ι) :
    ∑ b : Fin m₀ → ι, (∏ l : Fin m₀, (p (b l)).toReal) *
      min 1 (‖digitChar p t (a ^ (n_r + 1) * (u * a ^ k *
        deriv F (ssFinTrunc t a (e + m₀) (glueBlock e m₀ u_rest b))))‖ + η₀) ≤ γ := by
  classical
  let Δ : ℝ := t i₂ - t i₁
  let K : Set ℝ := Set.Icc (-2 * M) (2 * M)
  let b₀ : Fin m₀ → ι := fun _ ↦ i₁
  let y₀ : ℝ := ssFinTrunc t a e (glueBlock e m₀ u_rest b₀)
  have hy₀_abs : |y₀| ≤ M := by
    rw [hM_def]; exact abs_ssFinTrunc_le i₁ t ha₀ ha₁ (by omega : e ≤ k) _
  have hy₀_K : y₀ ∈ K := by rw [abs_le] at hy₀_abs; exact ⟨by linarith, by linarith⟩
  have hF''_y₀_lo : c₂ ≤ deriv (deriv F) y₀ := hF''_ge y₀ hy₀_K
  have hF''_y₀_hi : deriv (deriv F) y₀ ≤ C₂ := hF''_le y₀ hy₀_K
  let Γ : ℝ := |u| * a ^ N_tot * Δ ^ 2 * deriv (deriv F) y₀
  have hΓ_lo : 1 / (2 * a) ≤ Γ := by
    have hmul : B₀ * (Δ ^ 2 * c₂) ≤ (|u| * a ^ N_tot) * (Δ ^ 2 * deriv (deriv F) y₀) :=
      mul_le_mul hN_lo (mul_le_mul_of_nonneg_left hF''_y₀_lo (by positivity))
        (by positivity) (by positivity)
    have hB : B₀ * (Δ ^ 2 * c₂) = 1 / (2 * a) := by
      rw [hB₀_def]; dsimp [Δ]; field_simp [ha₀.ne', hΔ_pos.ne', hc₂_pos.ne']
    dsimp [Γ]; linarith
  have hΓ_hi : Γ ≤ C₂ / (2 * a ^ 2 * c₂) := by
    have hB₀_nonneg : 0 ≤ B₀ := by rw [hB₀_def]; positivity
    have hmul : (|u| * a ^ N_tot) * (Δ ^ 2 * deriv (deriv F) y₀) ≤ (a⁻¹ * B₀) * (Δ ^ 2 * C₂) :=
      mul_le_mul hN_hi (mul_le_mul_of_nonneg_left hF''_y₀_hi (by positivity))
        (mul_nonneg (sq_nonneg Δ) (le_trans hc₂_pos.le hF''_y₀_lo))
        (mul_nonneg (inv_nonneg.mpr ha₀.le) hB₀_nonneg)
    have hB : (a⁻¹ * B₀) * (Δ ^ 2 * C₂) = C₂ / (2 * a ^ 2 * c₂) := by
      rw [hB₀_def]; dsimp [Δ]; field_simp [ha₀.ne', hΔ_pos.ne', hc₂_pos.ne']
    dsimp [Γ]; linarith
  have hΓ_m₀ : Γ * a ^ m₀ ≤ 3 / 8 :=
    (mul_le_mul_of_nonneg_right hΓ_hi (by positivity)).trans hm₀_1
  have hExJ : ∃ j : ℕ, j ≤ m₀ ∧ Γ * a ^ j ≤ 3 / 8 := ⟨m₀, le_rfl, hΓ_m₀⟩
  let j_star : ℕ := Nat.find hExJ
  obtain ⟨hj_le_m₀, hj_hi⟩ := Nat.find_spec hExJ
  have hj_ge_two : 2 ≤ j_star := by
    by_contra! hj_lt
    change j_star < 2 at hj_lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hj0 | hj1
    · have hjs : j_star = 0 := Nat.lt_one_iff.mp hj0
      change Γ * a ^ j_star ≤ 3 / 8 at hj_hi
      rw [hjs, pow_zero, mul_one] at hj_hi
      have : 1 / 2 < 1 / (2 * a) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      linarith
    · change Γ * a ^ j_star ≤ 3 / 8 at hj_hi
      rw [hj1, pow_one] at hj_hi
      have h12 : 1 / 2 ≤ Γ * a := by
        have := mul_le_mul_of_nonneg_right hΓ_lo ha₀.le
        have hsimp : (1 / (2 * a)) * a = 1 / 2 := by field_simp [ha₀.ne']
        linarith
      linarith
  have hj_lo : (3 / 8) * a < Γ * a ^ j_star := by
    have hprev_lt : j_star - 1 < j_star := by omega
    have hnot := Nat.find_min hExJ hprev_lt
    push Not at hnot
    have hprev_gt : 3 / 8 < Γ * a ^ (j_star - 1) := hnot (by omega)
    have hmul := mul_lt_mul_of_pos_right hprev_gt ha₀
    have hpow : Γ * a ^ (j_star - 1) * a = Γ * a ^ j_star := by
      rw [mul_assoc, ← pow_succ, show j_star - 1 + 1 = j_star by omega]
    linarith
  let idx : Fin m₀ := ⟨j_star - 1, by omega⟩
  let b₁ : Fin m₀ → ι := b₀
  let b₂ : Fin m₀ → ι := Function.update b₁ idx i₂
  have hb_wt : ∀ b ∈ ({b₁, b₂} : Set (Fin m₀ → ι)),
      p₀ ^ m₀ ≤ ∏ l : Fin m₀, (p (b l)).toReal := by
    intro b hb
    rw [show p₀ ^ m₀ = ∏ _ : Fin m₀, p₀ by simp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ hp₀_pos.le) fun l _ ↦ ?_
    rcases hb with rfl | rfl
    · rw [hp₀_def]; exact min_le_left _ _
    · dsimp [b₂]
      by_cases hl : l = idx
      · rw [hl, Function.update_self, hp₀_def]; exact min_le_right _ _
      · rw [Function.update_of_ne hl, hp₀_def]; exact min_le_left _ _
  have hblock_diff : blockVal t a b₂ - blockVal t a b₁ = Δ * a ^ j_star := by
    unfold blockVal
    rw [← Finset.sum_sub_distrib]
    have hsingle : ∑ l : Fin m₀,
        (t (b₂ l) * a ^ ((l : ℕ) + 1) - t (b₁ l) * a ^ ((l : ℕ) + 1)) =
        t (b₂ idx) * a ^ ((idx : ℕ) + 1) - t (b₁ idx) * a ^ ((idx : ℕ) + 1) := by
      refine Finset.sum_eq_single idx ?_ (fun h ↦ absurd (Finset.mem_univ idx) h)
      intro l _ hl; dsimp [b₂]; rw [Function.update_of_ne hl, sub_self]
    rw [hsingle]; dsimp [b₂, b₁, b₀, Δ]
    rw [Function.update_self, show (idx : ℕ) + 1 = j_star by dsimp [idx]; omega]
    ring
  let y₁ : ℝ := ssFinTrunc t a (e + m₀) (glueBlock e m₀ u_rest b₁)
  let y₂ : ℝ := ssFinTrunc t a (e + m₀) (glueBlock e m₀ u_rest b₂)
  have hy₁_eq : y₁ = y₀ + a ^ e * blockVal t a b₁ :=
    ssFinTrunc_glueBlock_add hem t a u_rest b₁ b₀
  have hy₂_eq : y₂ = y₀ + a ^ e * blockVal t a b₂ :=
    ssFinTrunc_glueBlock_add hem t a u_rest b₂ b₀
  have hy₁_K : y₁ ∈ K := by
    have habs : |y₁| ≤ M := by
      rw [hM_def]; exact abs_ssFinTrunc_le i₁ t ha₀ ha₁ hem (glueBlock e m₀ u_rest b₁)
    rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
  have hy₂_K : y₂ ∈ K := by
    have habs : |y₂| ≤ M := by
      rw [hM_def]; exact abs_ssFinTrunc_le i₁ t ha₀ ha₁ hem (glueBlock e m₀ u_rest b₂)
    rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
  have hy_diff : y₂ - y₁ = a ^ e * Δ * a ^ j_star := by
    rw [hy₁_eq, hy₂_eq]
    calc
      y₀ + a ^ e * blockVal t a b₂ - (y₀ + a ^ e * blockVal t a b₁)
        = a ^ e * (blockVal t a b₂ - blockVal t a b₁) := by ring
      _ = a ^ e * (Δ * a ^ j_star) := by rw [hblock_diff]
      _ = a ^ e * Δ * a ^ j_star := by ring
  have hae_le_K₀ : a ^ e ≤ a ^ K₀ := pow_le_pow_of_le_one ha₀.le ha₁.le hKe
  have hy₁_dist : |y₁ - y₀| ≤ δ_F := by
    rw [hy₁_eq, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos ha₀ e)]
    have hb_le : |blockVal t a b₁| ≤ M := by
      rw [hM_def]; exact abs_blockVal_le i₁ t ha₀ ha₁ b₁
    have hprod : a ^ e * |blockVal t a b₁| ≤ a ^ K₀ * M :=
      mul_le_mul hae_le_K₀ hb_le (abs_nonneg _) (by positivity)
    linarith [hK₀, hδ_F_pos]
  have hy₂_dist : |y₂ - y₀| ≤ δ_F := by
    rw [hy₂_eq, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos ha₀ e)]
    have hb_le : |blockVal t a b₂| ≤ M := by
      rw [hM_def]; exact abs_blockVal_le i₁ t ha₀ ha₁ b₂
    have hprod : a ^ e * |blockVal t a b₂| ≤ a ^ K₀ * M :=
      mul_le_mul hae_le_K₀ hb_le (abs_nonneg _) (by positivity)
    linarith [hK₀, hδ_F_pos]
  obtain ⟨ζ, hζ_K, hζ_betw, hF'_mvt⟩ := mvt_on_Icc hDiffF' hy₁_K hy₂_K
  have hy₁_lt_y₂ : y₁ < y₂ := by
    have hpos : 0 < a ^ e * Δ * a ^ j_star := by positivity
    linarith [hy_diff]
  have hζ_dist : |ζ - y₀| ≤ δ_F := by
    rw [min_eq_left hy₁_lt_y₂.le, max_eq_right hy₁_lt_y₂.le] at hζ_betw
    rw [abs_le] at hy₁_dist hy₂_dist ⊢
    exact ⟨by linarith [hy₁_dist.1, hζ_betw.1], by linarith [hy₂_dist.2, hζ_betw.2]⟩
  have hF''_ζ_bounds : (4 / 5) * deriv (deriv F) y₀ ≤ deriv (deriv F) ζ ∧
      deriv (deriv F) ζ ≤ (6 / 5) * deriv (deriv F) y₀ := by
    have hosc := hF''_osc ζ hζ_K y₀ hy₀_K hζ_dist
    rw [abs_le] at hosc
    exact ⟨by linarith [hosc.1, hF''_y₀_lo], by linarith [hosc.2, hF''_y₀_lo]⟩
  let v₁ : ℝ := (a ^ (n_r + 1) * (u * a ^ k * deriv F y₁)) * Δ
  let v₂ : ℝ := (a ^ (n_r + 1) * (u * a ^ k * deriv F y₂)) * Δ
  have hv_diff_abs : |v₂ - v₁| =
      (|u| * a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ) * a ^ j_star := by
    have hv_eq : v₂ - v₁ = u * a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ * a ^ j_star := by
      have hpow_r : a ^ (n_r + 1) * a ^ k * a ^ e = a ^ N_tot := by
        rw [← pow_add, ← pow_add, show n_r + 1 + k + e = N_tot by omega]
      have hdF : deriv F y₂ - deriv F y₁ = deriv (deriv F) ζ * (a ^ e * Δ * a ^ j_star) := by
        rw [← hF'_mvt, hy_diff]
      calc
        v₂ - v₁ = u * (a ^ (n_r + 1) * a ^ k) * (deriv F y₂ - deriv F y₁) * Δ := by
          dsimp [v₁, v₂]; ring
        _ = u * (a ^ (n_r + 1) * a ^ k * a ^ e) * Δ ^ 2 *
              deriv (deriv F) ζ * a ^ j_star := by rw [hdF]; ring
        _ = u * a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ * a ^ j_star := by rw [hpow_r]
    rw [hv_eq]
    have hpos_rest : 0 < a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ * a ^ j_star := by
      have hposζ : 0 < deriv (deriv F) ζ := by linarith [hF''_ζ_bounds.1]
      positivity
    calc
      |u * a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ * a ^ j_star|
        = |u * (a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ * a ^ j_star)| := by ring_nf
      _ = |u| * (a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ * a ^ j_star) := by
        rw [abs_mul, abs_of_pos hpos_rest]
      _ = (|u| * a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ) * a ^ j_star := by ring
  have hv_lo : 2 * δ₀ ≤ |v₂ - v₁| := by
    rw [hv_diff_abs]
    have h1 : (4 / 5) * (Γ * a ^ j_star) ≤
        (|u| * a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ) * a ^ j_star := by
      dsimp [Γ]
      have hmul := mul_le_mul_of_nonneg_right hF''_ζ_bounds.1
        (by positivity : 0 ≤ |u| * a ^ N_tot * Δ ^ 2 * a ^ j_star)
      linarith
    rw [hδ₀_def]; linarith [hj_lo]
  have hv_hi : |v₂ - v₁| ≤ 1 - 2 * δ₀ := by
    rw [hv_diff_abs]
    have h1 : (|u| * a ^ N_tot * Δ ^ 2 * deriv (deriv F) ζ) * a ^ j_star ≤
        (6 / 5) * (Γ * a ^ j_star) := by
      dsimp [Γ]
      have hmul := mul_le_mul_of_nonneg_right hF''_ζ_bounds.2
        (by positivity : 0 ≤ |u| * a ^ N_tot * Δ ^ 2 * a ^ j_star)
      linarith
    linarith [hj_hi, hδ₀_lt]
  obtain ⟨b_good, hb_good_wt, hb_good_dist⟩ :
      ∃ b_good : Fin m₀ → ι,
        p₀ ^ m₀ ≤ ∏ l : Fin m₀, (p (b_good l)).toReal ∧
        δ₀ ≤ Real.distInt (a ^ (n_r + 1) * (u * a ^ k *
          deriv F (ssFinTrunc t a (e + m₀) (glueBlock e m₀ u_rest b_good))) * Δ) := by
    rcases distInt_either_ge hv_lo hv_hi with h1 | h2
    · exact ⟨b₁, hb_wt b₁ (Or.inl rfl), h1⟩
    · exact ⟨b₂, hb_wt b₂ (Or.inr rfl), h2⟩
  let Ψb : (Fin m₀ → ι) → ℝ := fun b ↦
    min 1 (‖digitChar p t (a ^ (n_r + 1) * (u * a ^ k *
      deriv F (ssFinTrunc t a (e + m₀) (glueBlock e m₀ u_rest b))))‖ + η₀)
  have hΨ_le_one : ∀ b, Ψb b ≤ 1 := fun b ↦ min_le_left _ _
  have hΨ_good : Ψb b_good ≤ 1 - η₀ := by
    refine (min_le_right _ _).trans ?_
    have hchar := norm_digitChar_le_of_distInt p t hi₁₂ hδ₀_pos hb_good_dist
    rw [← hp₀_def, ← hs₀_def] at hchar
    linarith [hη₀_def]
  let wtB : (Fin m₀ → ι) → ℝ := fun b ↦ ∏ l : Fin m₀, (p (b l)).toReal
  have hwtB_nonneg : ∀ b, 0 ≤ wtB b :=
    fun b ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  change ∑ b : Fin m₀ → ι, wtB b * Ψb b ≤ γ
  rw [← Finset.add_sum_erase Finset.univ (fun b ↦ wtB b * Ψb b) (Finset.mem_univ b_good)]
  have herase_le : ∑ b ∈ Finset.univ.erase b_good, wtB b * Ψb b ≤
      ∑ b ∈ Finset.univ.erase b_good, wtB b :=
    Finset.sum_le_sum fun b _ ↦ mul_le_of_le_one_right (hwtB_nonneg b) (hΨ_le_one b)
  have hgood_le : wtB b_good * Ψb b_good ≤ wtB b_good * (1 - η₀) :=
    mul_le_mul_of_nonneg_left hΨ_good (hwtB_nonneg b_good)
  have htot_wt : wtB b_good + ∑ b ∈ Finset.univ.erase b_good, wtB b = 1 := by
    rw [Finset.add_sum_erase Finset.univ wtB (Finset.mem_univ b_good)]
    exact sum_block_weights_eq_one p m₀
  have hsub_wt : p₀ ^ m₀ * η₀ ≤ wtB b_good * η₀ :=
    mul_le_mul_of_nonneg_right hb_good_wt hη₀_pos.le
  rw [hγ_def]; linarith

/-- Polynomial Fourier decay for the pushforward of a non-atomic homogeneous self-similar measure
`ssMeasure p t a` (with `0 < a < 1` and strictly positive digit weights) under any strictly convex
`C²` function `F : ℝ → ℝ`. -/
theorem fourierDecay_smoothImage {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {p : PMF ι} {t : ι → ℝ} {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (hp : ∀ i : ι, p i ≠ 0)
    (hno : NullSingletonClass (ssMeasure p t a))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hF'' : ∀ x : ℝ, 0 < deriv (deriv F) x) :
    ∃ σ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : ℝ, 1 ≤ |u| →
      ‖fourierStieltjes ((ssMeasure p t a).map F) u‖ ≤ C * |u| ^ (-σ) := by
  classical
  have ha : |a| < 1 := by rwa [abs_of_pos ha₀]
  obtain ⟨i₁, i₂, ht₁₂⟩ := exists_lt_translations hno
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ ht₁₂.ne (congr_arg t h)
  let Δ : ℝ := t i₂ - t i₁
  have hΔ_pos : 0 < Δ := sub_pos.mpr ht₁₂
  have hp_pos : ∀ i : ι, 0 < (p i).toReal :=
    fun i ↦ ENNReal.toReal_pos (hp i) (p.apply_ne_top i)
  let p₀ : ℝ := min (p i₁).toReal (p i₂).toReal
  have hp₀_pos : 0 < p₀ := lt_min (hp_pos i₁) (hp_pos i₂)
  have hp₀_half : p₀ ≤ 1 / 2 := by
    have hpair_le : (p i₁).toReal + (p i₂).toReal ≤ ∑ i : ι, (p i).toReal := by
      rw [← Finset.sum_pair (f := fun i ↦ (p i).toReal) hi₁₂]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ ENNReal.toReal_nonneg
    have hsum1 := sum_pmf_toReal p
    have hmin1 : p₀ ≤ (p i₁).toReal := min_le_left _ _
    have hmin2 : p₀ ≤ (p i₂).toReal := min_le_right _ _
    linarith
  let Tmax : ℝ := ∑ i : ι, |t i|
  have hTmax_nonneg : 0 ≤ Tmax := Finset.sum_nonneg fun i _ ↦ abs_nonneg (t i)
  let M : ℝ := 1 + Tmax * a / (1 - a)
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha₁
  have hM_ge_one : 1 ≤ M := by
    dsimp [M]; have hnonneg : 0 ≤ Tmax * a / (1 - a) := by positivity
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hDiffF : Differentiable ℝ F :=
    (contDiff_one_iff_deriv.mp (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).1
  have hDiffF' : Differentiable ℝ (deriv F) := hF.differentiable_deriv_two
  have hContF'' : Continuous (deriv (deriv F)) :=
    (hF.deriv' : ContDiff ℝ 1 (deriv F)).continuous_deriv_one
  let K : Set ℝ := Set.Icc (-2 * M) (2 * M)
  have hK_ne : K.Nonempty := ⟨0, by dsimp [K]; constructor <;> linarith⟩
  obtain ⟨x_min, -, hx_min⟩ := isCompact_Icc.exists_isMinOn hK_ne hContF''.continuousOn
  obtain ⟨x_max, -, hx_max⟩ := isCompact_Icc.exists_isMaxOn hK_ne hContF''.continuousOn
  let c₂ : ℝ := deriv (deriv F) x_min
  let C₂ : ℝ := deriv (deriv F) x_max
  have hc₂_pos : 0 < c₂ := hF'' x_min
  have hC₂_pos : 0 < C₂ := hF'' x_max
  have hF''_ge : ∀ z ∈ K, c₂ ≤ deriv (deriv F) z := fun z hz ↦ hx_min hz
  have hF''_le : ∀ z ∈ K, deriv (deriv F) z ≤ C₂ := fun z hz ↦ hx_max hz
  have hF''_abs_le : ∀ z ∈ K, |deriv (deriv F) z| ≤ C₂ := fun z hz ↦ by
    rw [abs_of_pos (hF'' z)]; exact hF''_le z hz
  obtain ⟨δ_F', hδ_F'_pos, hδ_F'_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hContF''.continuousOn)
      ((1 / 5) * c₂) (by positivity)
  let δ_F : ℝ := δ_F' / 2
  have hδ_F_pos : 0 < δ_F := half_pos hδ_F'_pos
  have hF''_osc : ∀ x ∈ K, ∀ y ∈ K, |x - y| ≤ δ_F →
      |deriv (deriv F) x - deriv (deriv F) y| ≤ (1 / 5) * c₂ := by
    intro x hx y hy hxy
    have hlt : dist x y < δ_F' := by rw [Real.dist_eq]; dsimp [δ_F] at hxy; linarith
    have hdist := hδ_F'_uc x hx y hy hlt
    rw [Real.dist_eq] at hdist
    exact hdist.le
  let δ₀ : ℝ := a / 8
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < 1 / 8 := by dsimp [δ₀]; linarith
  let s₀ : ℝ := Real.sin (Real.pi * δ₀)
  have hs₀_pos : 0 < s₀ :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  let η₀ : ℝ := p₀ ^ 2 * s₀ ^ 2
  have hη₀_pos : 0 < η₀ := by positivity
  have htend_a : Tendsto (fun n : ℕ ↦ a ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha₀.le ha₁
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, 2 * a ^ K₀ * M ≤ δ_F := by
    have hlim : Tendsto (fun n : ℕ ↦ 2 * a ^ n * M) atTop (𝓝 0) := by
      simpa using (htend_a.const_mul 2).mul_const M
    obtain ⟨K₀, hlt⟩ := (hlim.eventually (gt_mem_nhds hδ_F_pos)).exists
    exact ⟨K₀, hlt.le⟩
  let B₀ : ℝ := 1 / (2 * a * Δ ^ 2 * c₂)
  have hB₀_pos : 0 < B₀ := by positivity
  obtain ⟨m₀, hm₀_ge, hm₀_1, hm₀_2⟩ : ∃ m₀ : ℕ, 2 ≤ m₀ ∧
      (C₂ / (2 * a ^ 2 * c₂)) * a ^ m₀ ≤ 3 / 8 ∧
      2 * Real.pi * Tmax * (a⁻¹ * B₀) * C₂ * M * a ^ m₀ ≤ η₀ := by
    have hev0 : ∀ᶠ m : ℕ in atTop, 2 ≤ m := eventually_ge_atTop 2
    have hev1 : ∀ᶠ m : ℕ in atTop, (C₂ / (2 * a ^ 2 * c₂)) * a ^ m < 3 / 8 := by
      have hlim := htend_a.const_mul (C₂ / (2 * a ^ 2 * c₂))
      rw [mul_zero] at hlim; exact hlim.eventually (gt_mem_nhds (by norm_num))
    have hev2 : ∀ᶠ m : ℕ in atTop,
        2 * Real.pi * Tmax * (a⁻¹ * B₀) * C₂ * M * a ^ m < η₀ := by
      have hlim := htend_a.const_mul (2 * Real.pi * Tmax * (a⁻¹ * B₀) * C₂ * M)
      rw [mul_zero] at hlim; exact hlim.eventually (gt_mem_nhds hη₀_pos)
    obtain ⟨m₀, h0, h1, h2⟩ := (hev0.and (hev1.and hev2)).exists
    exact ⟨m₀, h0, h1.le, h2.le⟩
  let γ : ℝ := 1 - p₀ ^ m₀ * η₀
  have hγ_pos : 0 < γ := by
    have hp₀_pow_le : p₀ ^ m₀ ≤ 1 := pow_le_one₀ hp₀_pos.le (by linarith)
    have hs₀_le : s₀ ≤ 1 := Real.sin_le_one _
    have hη₀_le : η₀ ≤ 1 / 4 := by
      dsimp [η₀]; have hp2 : p₀ ^ 2 ≤ 1 / 4 := by nlinarith
      have hs2 : s₀ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    dsimp [γ]; nlinarith
  have hγ_lt_one : γ < 1 := by
    dsimp [γ]
    have hprod_pos : 0 < p₀ ^ m₀ * η₀ := by positivity
    linarith
  let ρ : ℝ := max γ a
  have hρ_pos : 0 < ρ := lt_max_of_lt_left hγ_pos
  have hρ_lt_one : ρ < 1 := max_lt hγ_lt_one ha₁
  let N₀ : ℕ := 2 * K₀ + 6 * m₀
  let u₀ : ℝ := max 1 ((a⁻¹ * B₀ + 1) / a ^ N₀)
  have hu₀_ge_one : 1 ≤ u₀ := le_max_left _ _
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le zero_lt_one hu₀_ge_one
  let D_err : ℝ := 2 * Real.pi * (a⁻¹ * B₀) * C₂ * M ^ 2
  have hD_err_pos : 0 < D_err := by positivity
  let A₁ : ℝ := (a⁻¹) ^ (N₀ + 1) * B₀
  have hA₁_pos : 0 < A₁ := by positivity
  let R : ℝ := (a⁻¹) ^ (6 * m₀)
  have ha_inv_gt_one : 1 < a⁻¹ := (one_lt_inv₀ ha₀).mpr ha₁
  have hR_gt_one : 1 < R := one_lt_pow₀ ha_inv_gt_one (by omega)
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt_one
  have h_inv_ρ_gt_one : 1 < 1 / ρ := (one_lt_div hρ_pos).mpr hρ_lt_one
  let σ : ℝ := Real.log (1 / ρ) / Real.log R
  have hσ_pos : 0 < σ := div_pos (Real.log_pos h_inv_ρ_gt_one) (Real.log_pos hR_gt_one)
  let C_const : ℝ := max (u₀ ^ σ) ((1 + D_err) * A₁ ^ σ)
  have hC_pos : 0 < C_const := lt_max_of_lt_left (Real.rpow_pos_of_pos hu₀_pos σ)
  refine ⟨σ, hσ_pos, C_const, hC_pos, fun u hu_ge_one ↦ ?_⟩
  have hu_abs_pos : 0 < |u| := lt_of_lt_of_le zero_lt_one hu_ge_one
  by_cases hu_large : u₀ ≤ |u|
  · have hExN : ∃ N : ℕ, |u| * a ^ N ≤ a⁻¹ * B₀ := by
      have hlim := htend_a.const_mul |u|
      rw [mul_zero] at hlim
      obtain ⟨N, hlt⟩ := (hlim.eventually (gt_mem_nhds (by positivity : 0 < a⁻¹ * B₀))).exists
      exact ⟨N, hlt.le⟩
    let N_tot : ℕ := Nat.find hExN
    have hN_hi : |u| * a ^ N_tot ≤ a⁻¹ * B₀ := Nat.find_spec hExN
    have hu_N₀ : a⁻¹ * B₀ + 1 ≤ |u| * a ^ N₀ := by
      have hdiv : (a⁻¹ * B₀ + 1) / a ^ N₀ ≤ |u| := (le_max_right _ _).trans hu_large
      rwa [div_le_iff₀ (pow_pos ha₀ N₀)] at hdiv
    have hN_gt_N₀ : N₀ < N_tot := by
      by_contra! hle
      have hpow_ge : a ^ N₀ ≤ a ^ N_tot := pow_le_pow_of_le_one ha₀.le ha₁.le hle
      have hmul_ge : |u| * a ^ N₀ ≤ |u| * a ^ N_tot :=
        mul_le_mul_of_nonneg_left hpow_ge (abs_nonneg u)
      linarith
    have hN_pos : 1 ≤ N_tot := by omega
    have hN_lo : B₀ ≤ |u| * a ^ N_tot := by
      have hprev_lt : N_tot - 1 < N_tot := by omega
      have hnot := Nat.find_min hExN hprev_lt
      push Not at hnot
      have hmul := mul_lt_mul_of_pos_left hnot ha₀
      have h1 : a * (a⁻¹ * B₀) = B₀ := by field_simp [ha₀.ne']
      have h2 : a * (|u| * a ^ (N_tot - 1)) = |u| * a ^ N_tot := by
        have hpow : a * a ^ (N_tot - 1) = a ^ N_tot := by
          have heq_pow : N_tot = (N_tot - 1) + 1 := by omega
          conv_rhs => rw [heq_pow, pow_succ']
        calc
          a * (|u| * a ^ (N_tot - 1)) = |u| * (a * a ^ (N_tot - 1)) := by ring
          _ = |u| * a ^ N_tot := by rw [hpow]
      linarith
    let L : ℕ := (N_tot - 2 * K₀) / (6 * m₀)
    have h6m_pos : 0 < 6 * m₀ := by omega
    have hL_ge_one : 1 ≤ L := by
      dsimp [L]; exact Nat.div_pos (by dsimp [N₀] at hN_gt_N₀; omega) h6m_pos
    let Lm : ℕ := L * m₀
    have hm₀_le_Lm : m₀ ≤ Lm := Nat.le_mul_of_pos_left m₀ (by omega)
    have h6Lm_le : 2 * K₀ + 6 * Lm ≤ N_tot := by
      have hdiv_le : 6 * m₀ * L ≤ N_tot - 2 * K₀ := Nat.mul_div_le (N_tot - 2 * K₀) (6 * m₀)
      have heq : 6 * m₀ * L = 6 * Lm := by dsimp [Lm]; ring
      omega
    have hN_lt_succ : N_tot < N₀ + 6 * m₀ * L := by
      have hlt : N_tot - 2 * K₀ < 6 * m₀ * (L + 1) := Nat.lt_mul_div_succ _ h6m_pos
      have hmul_eq : 6 * m₀ * (L + 1) = 6 * m₀ + 6 * m₀ * L := by ring
      dsimp [N₀]; omega
    let k₂ : ℕ := N_tot - (2 * K₀ + 4 * Lm - 2 * m₀ + 1)
    let k : ℕ := K₀ + 2 * Lm + k₂
    have hN_eq : 2 * K₀ + 4 * Lm - 2 * m₀ + 1 + k₂ = N_tot := by omega
    have h2k_ge_N : N_tot ≤ 2 * k := by omega
    have hL_le_rem : L ≤ 2 * k - N_tot := by
      have hL_le_Lm : L ≤ Lm := Nat.le_mul_of_pos_right L (by omega)
      omega
    let nCoord : ℕ → ℕ := fun q ↦ 2 * (L - 1 - q) * m₀
    let eCoord : ℕ → ℕ := fun q ↦ K₀ + 2 * q * m₀
    let dCoord : ℕ → ℕ := fun q ↦ eCoord q + m₀
    have hexp_inv : ∀ q < L, k + (nCoord q + 1) + eCoord q = N_tot := by
      intro q hq
      have h1 : (L - 1 - q) + q = L - 1 := by omega
      have h2 : 2 * (L - 1 - q) * m₀ + 2 * q * m₀ = 2 * (L - 1) * m₀ := by
        calc
          2 * (L - 1 - q) * m₀ + 2 * q * m₀ = 2 * ((L - 1 - q) + q) * m₀ := by ring
          _ = 2 * (L - 1) * m₀ := by rw [h1]
      have h3 : 2 * (L - 1) * m₀ = 2 * Lm - 2 * m₀ := by
        dsimp [Lm]
        calc
          2 * (L - 1) * m₀ = 2 * ((L - 1) * m₀) := by ring
          _ = 2 * (L * m₀ - 1 * m₀) := by rw [Nat.sub_mul]
          _ = 2 * (L * m₀) - 2 * m₀ := by rw [one_mul, Nat.mul_sub]
      have hsum_q : nCoord q + 2 * q * m₀ = 2 * Lm - 2 * m₀ := by
        dsimp [nCoord]; rw [h2, h3]
      dsimp [k, eCoord]; omega
    have hd_le_k : ∀ q < L, dCoord q ≤ k := by
      intro q hq
      have hqm : (2 * q + 1) * m₀ ≤ 2 * Lm := by
        dsimp [Lm]
        have hlt2 : 2 * q + 1 ≤ 2 * L := by omega
        have hmul := Nat.mul_le_mul_right m₀ hlt2
        linarith
      dsimp [dCoord, eCoord, k]
      have h2m : 2 * q * m₀ + m₀ = (2 * q + 1) * m₀ := by ring
      omega
    have hd_le_e : ∀ q r : ℕ, q < r → dCoord q ≤ eCoord r := by
      intro q r hqr
      have hle2 : 2 * q + 1 ≤ 2 * r := by omega
      have hmul := Nat.mul_le_mul_right m₀ hle2
      dsimp [dCoord, eCoord]; linarith
    let ξTrunc : ℕ → (Fin k → ι) → ℝ := fun q w ↦
      a ^ (nCoord q + 1) * (u * a ^ k * deriv F (ssFinTrunc t a (dCoord q) w))
    let Ψ : ℕ → (Fin k → ι) → ℝ := fun q w ↦ min 1 (‖digitChar p t (ξTrunc q w)‖ + η₀)
    have hΨ_nonneg : ∀ q w, 0 ≤ Ψ q w := fun q w ↦ le_min zero_le_one (by positivity)
    let sCoords : Finset ℕ := (Finset.range L).image nCoord
    have hnCoord_inj : Set.InjOn nCoord (Finset.range L) := by
      intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.coe_range, Set.mem_Iio] at hq₁ hq₂
      dsimp [nCoord] at heq
      have h2m_pos : 0 < 2 * m₀ := by omega
      have heq' : (L - 1 - q₁) * (2 * m₀) = (L - 1 - q₂) * (2 * m₀) := by linarith
      have hsub := Nat.eq_of_mul_eq_mul_right h2m_pos heq'
      omega
    have hchar_le_Ψ : ∀ w : Fin k → ι,
        ‖fourierStieltjes (ssMeasure p t a) (u * a ^ k * deriv F (ssFinPrefix t a k w))‖ ≤
          ∏ q ∈ Finset.range L, Ψ q w := by
      intro w
      refine (norm_fourierStieltjes_ssMeasure_le_prod p t ha sCoords _).trans ?_
      rw [Finset.prod_image hnCoord_inj]
      refine Finset.prod_le_prod₀ (fun q _ ↦ norm_nonneg _) fun q hq ↦ ?_
      have hqL : q < L := Finset.mem_range.mp hq
      refine le_min (norm_digitChar_le_one p t _) ?_
      let η_full : ℝ := a ^ (nCoord q + 1) * (u * a ^ k * deriv F (ssFinPrefix t a k w))
      have htri : ‖digitChar p t η_full‖ ≤
          ‖digitChar p t (ξTrunc q w)‖ + ‖digitChar p t η_full - digitChar p t (ξTrunc q w)‖ := by
        simpa [sub_eq_add_neg] using norm_add_le (digitChar p t (ξTrunc q w))
          (digitChar p t η_full - digitChar p t (ξTrunc q w))
      refine htri.trans (add_le_add_right ?_ _)
      refine (norm_digitChar_sub_le p t η_full (ξTrunc q w)).trans ?_
      have hy_k_mem : ssFinPrefix t a k w ∈ K := by
        have habs : |ssFinPrefix t a k w| ≤ M := by
          rw [ssFinPrefix_eq_ssFinTrunc]; exact abs_ssFinTrunc_le i₁ t ha₀ ha₁ le_rfl w
        rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
      have hy_d_mem : ssFinTrunc t a (dCoord q) w ∈ K := by
        have habs : |ssFinTrunc t a (dCoord q) w| ≤ M :=
          abs_ssFinTrunc_le i₁ t ha₀ ha₁ (hd_le_k q hqL) w
        rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
      have hderiv_diff :
          |deriv F (ssFinPrefix t a k w) - deriv F (ssFinTrunc t a (dCoord q) w)| ≤
            C₂ * (a ^ dCoord q * M) := by
        refine (deriv_lipschitz_on_Icc hDiffF' hF''_abs_le hy_d_mem hy_k_mem).trans ?_
        exact mul_le_mul_of_nonneg_left
          (abs_ssFinPrefix_sub_ssFinTrunc_le i₁ t ha₀ ha₁ (hd_le_k q hqL) w) hC₂_pos.le
      have hη_diff : |η_full - ξTrunc q w| ≤ (a⁻¹ * B₀) * C₂ * M * a ^ m₀ := by
        have hfac : η_full - ξTrunc q w =
            u * a ^ (k + (nCoord q + 1)) *
              (deriv F (ssFinPrefix t a k w) - deriv F (ssFinTrunc t a (dCoord q) w)) := by
          dsimp [η_full, ξTrunc]; rw [pow_add]; ring
        rw [hfac, abs_mul, abs_mul, abs_of_pos (pow_pos ha₀ _)]
        calc
          |u| * a ^ (k + (nCoord q + 1)) *
              |deriv F (ssFinPrefix t a k w) - deriv F (ssFinTrunc t a (dCoord q) w)|
            ≤ |u| * a ^ (k + (nCoord q + 1)) * (C₂ * (a ^ dCoord q * M)) :=
            mul_le_mul_of_nonneg_left hderiv_diff (by positivity)
          _ = (|u| * a ^ N_tot) * C₂ * M * a ^ m₀ := by
            have hd_eq : k + (nCoord q + 1) + dCoord q = N_tot + m₀ := by
              dsimp [dCoord]; linarith [hexp_inv q hqL]
            have hpow : a ^ (k + (nCoord q + 1)) * a ^ dCoord q = a ^ N_tot * a ^ m₀ := by
              rw [← pow_add, hd_eq, pow_add]
            calc
              |u| * a ^ (k + (nCoord q + 1)) * (C₂ * (a ^ dCoord q * M))
                = |u| * (a ^ (k + (nCoord q + 1)) * a ^ dCoord q) * C₂ * M := by ring
              _ = (|u| * a ^ N_tot) * C₂ * M * a ^ m₀ := by rw [hpow]; ring
          _ ≤ (a⁻¹ * B₀) * C₂ * M * a ^ m₀ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
            exact mul_le_mul_of_nonneg_right hN_hi hC₂_pos.le
      calc
        2 * Real.pi * Tmax * |η_full - ξTrunc q w|
          ≤ 2 * Real.pi * Tmax * ((a⁻¹ * B₀) * C₂ * M * a ^ m₀) :=
          mul_le_mul_of_nonneg_left hη_diff (by positivity)
        _ = 2 * Real.pi * Tmax * (a⁻¹ * B₀) * C₂ * M * a ^ m₀ := by ring
        _ ≤ η₀ := hm₀_2
    have hblock_ind : ∀ r : ℕ, r ≤ L →
        ∑ w : Fin k → ι,
          (∏ j : Fin k, (p (w j)).toReal) * (∏ q ∈ Finset.range r, Ψ q w) ≤ γ ^ r := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.prod_empty, mul_one, pow_zero]
        exact (sum_block_weights_eq_one p k).le
      | succ r ih =>
        intro hrL
        have hr_lt : r < L := Nat.lt_of_succ_le hrL
        let e : ℕ := eCoord r
        have hem : e + m₀ ≤ k := hd_le_k r hr_lt
        let b₀ : Fin m₀ → ι := fun _ ↦ i₁
        have hinner : ∀ u_rest : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m₀)} → ι,
            ∑ b : Fin m₀ → ι,
              (∏ l : Fin m₀, (p (b l)).toReal) * Ψ r (glueBlock e m₀ u_rest b) ≤ γ :=
          fun u_rest ↦ multiscale_inner_step p t ha₀ ha₁ hDiffF' hi₁₂ hc₂_pos hη₀_pos hp₀_pos
            hδ₀_pos hδ₀_lt rfl rfl rfl rfl rfl hm₀_1 hK₀ rfl rfl
            hF''_ge hF''_le hF''_osc hem (by dsimp [e, eCoord]; omega) hΔ_pos hδ_F_pos
            (hexp_inv r hr_lt) hN_lo hN_hi u_rest
        have hprev_inv : ∀ u_rest b,
            (∏ q ∈ Finset.range r, Ψ q (glueBlock e m₀ u_rest b)) =
            (∏ q ∈ Finset.range r, Ψ q (glueBlock e m₀ u_rest b₀)) := by
          intro u_rest b
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have hqr : q < r := Finset.mem_range.mp hq
          dsimp [Ψ, ξTrunc]
          rw [ssFinTrunc_glueBlock_of_le t a (hd_le_e q r hqr) u_rest b b₀]
        calc
          ∑ w : Fin k → ι,
              (∏ j : Fin k, (p (w j)).toReal) * (∏ q ∈ Finset.range (r + 1), Ψ q w)
            = ∑ pair : ({j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m₀)} → ι) × (Fin m₀ → ι),
                (∏ j : Fin k, (p (glueBlock e m₀ pair.1 pair.2 j)).toReal) *
                (∏ q ∈ Finset.range (r + 1), Ψ q (glueBlock e m₀ pair.1 pair.2)) := by
            rw [← (glueBlockEquiv hem).sum_comp]; rfl
          _ = ∑ u_rest : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m₀)} → ι,
                ((∏ j, (p (u_rest j)).toReal) *
                  (∏ q ∈ Finset.range r, Ψ q (glueBlock e m₀ u_rest b₀))) *
                (∑ b : Fin m₀ → ι,
                  (∏ l : Fin m₀, (p (b l)).toReal) * Ψ r (glueBlock e m₀ u_rest b)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun u_rest _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [prod_glueBlock hem (fun i ↦ (p i).toReal) u_rest b, Finset.prod_range_succ,
              hprev_inv u_rest b]
            ring
          _ ≤ ∑ u_rest : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m₀)} → ι,
                ((∏ j, (p (u_rest j)).toReal) *
                  (∏ q ∈ Finset.range r, Ψ q (glueBlock e m₀ u_rest b₀))) * γ := by
            refine Finset.sum_le_sum fun u_rest _ ↦ ?_
            refine mul_le_mul_of_nonneg_left (hinner u_rest) ?_
            exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
              (Finset.prod_nonneg fun q _ ↦ hΨ_nonneg q _)
          _ = (∑ w : Fin k → ι,
                (∏ j : Fin k, (p (w j)).toReal) * (∏ q ∈ Finset.range r, Ψ q w)) * γ := by
            rw [← Finset.sum_mul]
            congr 1; symm
            calc
              ∑ w : Fin k → ι,
                  (∏ j : Fin k, (p (w j)).toReal) * (∏ q ∈ Finset.range r, Ψ q w)
                = ∑ pair : ({j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m₀)} → ι) × (Fin m₀ → ι),
                    (∏ j : Fin k, (p (glueBlock e m₀ pair.1 pair.2 j)).toReal) *
                    (∏ q ∈ Finset.range r, Ψ q (glueBlock e m₀ pair.1 pair.2)) := by
                rw [← (glueBlockEquiv hem).sum_comp]; rfl
              _ = ∑ u_rest : {j : Fin k // ¬ (e ≤ j.1 ∧ j.1 < e + m₀)} → ι,
                    ((∏ j, (p (u_rest j)).toReal) *
                      (∏ q ∈ Finset.range r, Ψ q (glueBlock e m₀ u_rest b₀))) := by
                rw [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun u_rest _ ↦ ?_
                have hfactor : ∀ b : Fin m₀ → ι,
                    (∏ j : Fin k, (p (glueBlock e m₀ u_rest b j)).toReal) *
                      (∏ q ∈ Finset.range r, Ψ q (glueBlock e m₀ u_rest b)) =
                    ((∏ j, (p (u_rest j)).toReal) *
                      (∏ q ∈ Finset.range r, Ψ q (glueBlock e m₀ u_rest b₀))) *
                      (∏ l : Fin m₀, (p (b l)).toReal) := by
                  intro b; rw [prod_glueBlock hem (fun i ↦ (p i).toReal) u_rest b,
                    hprev_inv u_rest b]; ring
                simp_rw [hfactor, ← Finset.mul_sum, sum_block_weights_eq_one p m₀, mul_one]
          _ ≤ γ ^ r * γ := mul_le_mul_of_nonneg_right (ih hr_lt.le) hγ_pos.le
          _ = γ ^ (r + 1) := (pow_succ γ r).symm
    have hlin := fourierStieltjes_map_linearization p t ha₀ ha₁ hDiffF hDiffF' rfl
      hC₂_pos.le hF''_abs_le u k
    have hmain_le : (∫ w : Fin k → ι,
        ‖fourierStieltjes (ssMeasure p t a) (u * a ^ k * deriv F (ssFinPrefix t a k w))‖
        ∂Measure.pi (fun _ : Fin k ↦ p.toMeasure)) ≤ ρ ^ L := by
      rw [integral_pi_fin_pmf]
      calc
        ∑ w : Fin k → ι, (∏ j : Fin k, (p (w j)).toReal) *
            ‖fourierStieltjes (ssMeasure p t a) (u * a ^ k * deriv F (ssFinPrefix t a k w))‖
          ≤ ∑ w : Fin k → ι,
              (∏ j : Fin k, (p (w j)).toReal) * (∏ q ∈ Finset.range L, Ψ q w) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hchar_le_Ψ w)
            (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        _ ≤ γ ^ L := hblock_ind L le_rfl
        _ ≤ ρ ^ L := pow_le_pow_left₀ hγ_pos.le (le_max_left _ _) L
    have herr_le : 2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k) ≤ D_err * ρ ^ L := by
      have hpow_split : a ^ (2 * k) = a ^ N_tot * a ^ (2 * k - N_tot) := by
        rw [← pow_add, show N_tot + (2 * k - N_tot) = 2 * k by omega]
      have ha_rem_le : a ^ (2 * k - N_tot) ≤ ρ ^ L := by
        calc
          a ^ (2 * k - N_tot) ≤ a ^ L := pow_le_pow_of_le_one ha₀.le ha₁.le hL_le_rem
          _ ≤ ρ ^ L := pow_le_pow_left₀ ha₀.le (le_max_right _ _) L
      calc
        2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k)
          = 2 * Real.pi * (|u| * a ^ N_tot) * C₂ * M ^ 2 * a ^ (2 * k - N_tot) := by
          rw [hpow_split]; ring
        _ ≤ 2 * Real.pi * (a⁻¹ * B₀) * C₂ * M ^ 2 * ρ ^ L := by
          refine mul_le_mul ?_ ha_rem_le (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ hC₂_pos.le
          exact mul_le_mul_of_nonneg_left hN_hi (by positivity)
        _ = D_err * ρ ^ L := rfl
    have hu_le_AR : |u| ≤ A₁ * R ^ L := by
      have hu_le_N : |u| ≤ (a⁻¹ * B₀) * (a⁻¹) ^ N_tot := by
        have hmul := mul_le_mul_of_nonneg_right hN_hi (by positivity : 0 ≤ (a⁻¹) ^ N_tot)
        have hcancel : |u| * a ^ N_tot * (a⁻¹) ^ N_tot = |u| := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ha₀.ne', one_pow, mul_one]
        rwa [hcancel] at hmul
      have hpow_N : (a⁻¹) ^ N_tot ≤ (a⁻¹) ^ (N₀ + 6 * m₀ * L) :=
        pow_le_pow_right₀ ha_inv_gt_one.le hN_lt_succ.le
      calc
        |u| ≤ (a⁻¹ * B₀) * (a⁻¹) ^ (N₀ + 6 * m₀ * L) :=
          hu_le_N.trans (mul_le_mul_of_nonneg_left hpow_N (by positivity))
        _ = A₁ * R ^ L := by dsimp [A₁, R]; rw [pow_add, pow_succ, pow_mul]; ring
    have hR_sigma : (R ^ L) ^ σ = (ρ ^ L)⁻¹ := by
      have hR1 : R ^ σ = 1 / ρ := by
        rw [Real.rpow_def_of_pos hR_pos]
        have hlog : Real.log R * σ = Real.log (1 / ρ) := by
          dsimp [σ]; exact mul_div_cancel₀ _ (Real.log_pos hR_gt_one).ne'
        rw [hlog, Real.exp_log (lt_trans zero_lt_one h_inv_ρ_gt_one)]
      rw [← Real.rpow_natCast R L, ← Real.rpow_mul hR_pos.le, mul_comm,
        Real.rpow_mul hR_pos.le, Real.rpow_natCast, hR1, one_div, inv_pow]
    have hρL_le : ρ ^ L ≤ A₁ ^ σ * |u| ^ (-σ) := by
      have hrpow_le : |u| ^ σ ≤ A₁ ^ σ * (R ^ L) ^ σ := by
        calc
          |u| ^ σ ≤ (A₁ * R ^ L) ^ σ := Real.rpow_le_rpow (abs_nonneg u) hu_le_AR hσ_pos.le
          _ = A₁ ^ σ * (R ^ L) ^ σ := Real.mul_rpow hA₁_pos.le (by positivity)
      rw [hR_sigma] at hrpow_le
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow_le (pow_pos hρ_pos L).le)
        (Real.rpow_pos_of_pos hu_abs_pos (-σ)).le
      have hleft : ρ ^ L * |u| ^ σ * |u| ^ (-σ) = ρ ^ L := by
        rw [mul_assoc, Real.rpow_neg (abs_nonneg u),
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hu_abs_pos σ).ne', mul_one]
      have hright : ρ ^ L * (A₁ ^ σ * (ρ ^ L)⁻¹) * |u| ^ (-σ) = A₁ ^ σ * |u| ^ (-σ) := by
        have h1 : ρ ^ L * (A₁ ^ σ * (ρ ^ L)⁻¹) = A₁ ^ σ * (ρ ^ L * (ρ ^ L)⁻¹) := by ring
        rw [h1, mul_inv_cancel₀ (pow_pos hρ_pos L).ne', mul_one]
      linarith
    calc
      ‖fourierStieltjes ((ssMeasure p t a).map F) u‖
        ≤ ρ ^ L + D_err * ρ ^ L := hlin.trans (add_le_add hmain_le herr_le)
      _ = (1 + D_err) * ρ ^ L := by ring
      _ ≤ (1 + D_err) * (A₁ ^ σ * |u| ^ (-σ)) :=
        mul_le_mul_of_nonneg_left hρL_le (by positivity)
      _ = ((1 + D_err) * A₁ ^ σ) * |u| ^ (-σ) := by ring
      _ ≤ C_const * |u| ^ (-σ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · push Not at hu_large
    have hnorm_le_one : ‖fourierStieltjes ((ssMeasure p t a).map F) u‖ ≤ 1 :=
      norm_fourierStieltjes_le_one _ u
    have h1_le : 1 ≤ u₀ ^ σ * |u| ^ (-σ) := by
      have hrpow : |u| ^ σ ≤ u₀ ^ σ := Real.rpow_le_rpow (abs_nonneg u) hu_large.le hσ_pos.le
      rw [Real.rpow_neg (abs_nonneg u), ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hu_abs_pos σ)]
      exact hrpow
    calc
      ‖fourierStieltjes ((ssMeasure p t a).map F) u‖
        ≤ 1 := hnorm_le_one
      _ ≤ u₀ ^ σ * |u| ^ (-σ) := h1_le
      _ ≤ C_const * |u| ^ (-σ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end Papers.arxiv_2610_21899
