module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01420.LocalBalancing

/-!
# Pointwise Third-Order Divergence Expansion and Residual Coefficients

Provides the quadratic derivative `Φ_2'(t)`, cubic residual coefficient `Φ_3(t)`, and the
pointwise third-order Taylor remainder bound for `p_t^ε f(r^ε / p_t^ε)` used in Section 4 and
Appendix A.1 (lines 740–857) of Ratan Bahadur Thapa, "Local Second-Order Bounds for
Aggregation-Order Variation in Density Fusion" (`arXiv:2608.01420`).

## Main declarations

- `quadBalancePhi2Deriv`: derivative `Φ_2'(t) = 2 A_2 J (a t + b (1 - t))`.
- `cubicBalancePhi3`: third-order coefficient `Φ_3(t)` of the balancing residual `Φ_ε(t)`.
- `pointwise_fDiv_ratio_bound`: pointwise third-order Taylor bound for
  `(p_t^ε / p) f(r^ε / p_t^ε)`.

## Source correspondence

- Appendix A.1 (lines 742–837): `pointwise_fDiv_ratio_bound`.
- Section 4 & Appendix A.2 (lines 296–337, 865–1001): `quadBalancePhi2Deriv`, `cubicBalancePhi3`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics

public section

/-- Derivative `Φ_2'(t) = 2 A_2 J (a t + b (1 - t))` of the leading quadratic residual. -/
noncomputable def quadBalancePhi2Deriv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p hA hB : Ω → ℝ) (a b t : ℝ) : ℝ :=
  2 * coeffA2 f * quadraticMoment μ p hA hB * (a * t + b * (1 - t))

theorem quadBalancePhi2Deriv_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p hA hB : Ω → ℝ) (a b t : ℝ) :
    quadBalancePhi2Deriv μ f p hA hB a b t =
      2 * coeffA2 f * quadraticMoment μ p hA hB * (a * t + b * (1 - t)) := by
  unfold quadBalancePhi2Deriv; rfl

/-- Third-order coefficient `Φ_3(t)` of the balancing residual
`Φ_ε(t) = ε^2 Φ_2(t) + ε^3 Φ_3(t) + o(ε^3)`. -/
noncomputable def cubicBalancePhi3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p hA hB BA BB : Ω → ℝ) (a b t : ℝ) : ℝ :=
  let M := ∫ ω, contrastRatio p hA hB ω * (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω ∂μ
  let K := ∫ ω, (contrastRatio p hA hB ω) ^ 2 *
    (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ
  coeffA2 f * (2 * M - K) * (a * t ^ 2 - b * (1 - t) ^ 2) -
    coeffA3 f * cubicMoment μ p hA hB * (a * t ^ 3 + b * (1 - t) ^ 3)

theorem cubicBalancePhi3_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p hA hB BA BB : Ω → ℝ) (a b t : ℝ) :
    cubicBalancePhi3 μ f p hA hB BA BB a b t =
      let M := ∫ ω, contrastRatio p hA hB ω * (ratioPerturb p BB ω - ratioPerturb p BA ω) * p ω ∂μ
      let K := ∫ ω, (contrastRatio p hA hB ω) ^ 2 *
        (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ
      coeffA2 f * (2 * M - K) * (a * t ^ 2 - b * (1 - t) ^ 2) -
        coeffA3 f * cubicMoment μ p hA hB * (a * t ^ 3 + b * (1 - t) ^ 3) := by
  unfold cubicBalancePhi3; rfl

/-- At `t_0 = √b / (√a + √b)`, the `A_2` terms in `Φ_3(t_0)` cancel (`a t_0^2 = b (1 - t_0)^2`),
leaving `Φ_3(t_0) = -A_3 L_3 (a t_0^3 + b (1 - t_0)^3)`. -/
lemma cubicBalancePhi3_leadingRoot {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (p hA hB BA BB : Ω → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cubicBalancePhi3 μ f p hA hB BA BB a b (leadingRoot a b) =
      -(coeffA3 f * cubicMoment μ p hA hB *
        (a * (leadingRoot a b) ^ 3 + b * (1 - leadingRoot a b) ^ 3)) := by
  unfold cubicBalancePhi3
  dsimp only
  rw [leadingRoot_sq_eq ha hb]
  ring

/-- `Φ_3(t)` is continuous in `t` when `hA / p` and `hB / p` are bounded. -/
lemma continuous_cubicBalancePhi3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℝ → ℝ) {p hA hB : Ω → ℝ} (BA BB : Ω → ℝ) (a b : ℝ)
    (hp : ProbDensity μ p) (hhA : PInfBounded μ p hA) (hhB : PInfBounded μ p hB) :
    Continuous (cubicBalancePhi3 μ f p hA hB BA BB a b) := by
  unfold cubicBalancePhi3
  dsimp only
  set MA := pInfNorm μ p hA
  set MB := pInfNorm μ p hB
  have hp_prob := hp
  have hhA_b := hhA
  have hhB_b := hhB
  rw [probDensity_iff] at hp
  rw [pInfBounded_iff] at hhA hhB
  have hint1 : Integrable (fun ω ↦ (contrastRatio p hA hB ω) ^ 2 *
      ratioPerturb p hA ω * p ω) μ := by
    have hm : Measurable (fun ω ↦ (contrastRatio p hA hB ω) ^ 2 * ratioPerturb p hA ω * p ω) := by
      simp only [contrastRatio_apply, ratioPerturb_apply]
      exact ((((hhB.1.div hp.1).sub (hhA.1.div hp.1)).pow_const 2).mul (hhA.1.div hp.1)).mul hp.1
    refine (hp.2.2.1.const_mul ((MB + MA) ^ 2 * MA)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hhA_b.ae_le hp_prob, hhB_b.ae_le hp_prob] with ω hωA hωB
    have hpω : 0 < p ω := hp.2.1 ω
    have huA : |ratioPerturb p hA ω| ≤ MA := by
      rw [ratioPerturb_apply, abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωA
    have hΔ : |contrastRatio p hA hB ω| ≤ MB + MA := by
      rw [contrastRatio_apply, ratioPerturb_apply, ratioPerturb_apply]
      calc |hB ω / p ω - hA ω / p ω|
          ≤ |hB ω / p ω| + |hA ω / p ω| := abs_sub _ _
        _ ≤ MB + MA := by
            rw [abs_div, abs_div, abs_of_pos hpω]
            exact add_le_add ((div_le_iff₀ hpω).mpr hωB) ((div_le_iff₀ hpω).mpr hωA)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hpω]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hΔ 2) huA (abs_nonneg _)
        (sq_nonneg _)) (le_of_lt hpω)
  have hint2 : Integrable (fun ω ↦ (contrastRatio p hA hB ω) ^ 3 * p ω) μ :=
    PInfBounded.integrable_contrast_cube hp_prob hhA_b hhB_b
  have hK : Continuous (fun t : ℝ ↦ ∫ ω, (contrastRatio p hA hB ω) ^ 2 *
      (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ) := by
    have heq : (fun t : ℝ ↦ ∫ ω, (contrastRatio p hA hB ω) ^ 2 *
        (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω ∂μ) =
        fun t : ℝ ↦ (∫ ω, (contrastRatio p hA hB ω) ^ 2 * ratioPerturb p hA ω * p ω ∂μ) +
          t * (∫ ω, (contrastRatio p hA hB ω) ^ 3 * p ω ∂μ) := by
      ext t
      have hsplit : (fun ω ↦ (contrastRatio p hA hB ω) ^ 2 *
          (ratioPerturb p hA ω + t * contrastRatio p hA hB ω) * p ω) =
          fun ω ↦ (contrastRatio p hA hB ω) ^ 2 * ratioPerturb p hA ω * p ω +
            t * ((contrastRatio p hA hB ω) ^ 3 * p ω) := by
        ext ω; ring
      rw [hsplit, integral_add hint1 (hint2.const_mul t), integral_const_mul]
    rw [heq]
    fun_prop
  fun_prop

/-- Pure polynomial identity for `(zr - zhat) * (p_t^ε / p)`. -/
lemma ratio_zhat_residual_identity (ε t uA uB bA bB ρA ρB r_rat pt_rat : ℝ)
    (hpt_ne : pt_rat ≠ 0)
    (hr_ratio : r_rat = 1 + ε * uA + ε ^ 2 * bA + ρA)
    (hpt_ratio : pt_rat = 1 + ε * (uA + t * (uB - uA)) + ε ^ 2 * (bA + t * (bB - bA)) +
      ((1 - t) * ρA + t * ρB)) :
    ((r_rat / pt_rat - 1) -
      (-ε * t * (uB - uA) + ε ^ 2 * t * ((uB - uA) * (uA + t * (uB - uA)) - (bB - bA)))) *
      pt_rat =
    (ρA - ((1 - t) * ρA + t * ρB)) -
      (-ε * t * (uB - uA) + ε ^ 2 * t * ((uB - uA) * (uA + t * (uB - uA)) - (bB - bA))) *
        ((1 - t) * ρA + t * ρB) +
      ε ^ 3 * t * (uB - uA) * (bA + t * (bB - bA)) -
      ε ^ 3 * t * ((uB - uA) * (uA + t * (uB - uA)) - (bB - bA)) *
        ((uA + t * (uB - uA)) + ε * (bA + t * (bB - bA))) := by
  have h1 : (r_rat / pt_rat - 1) * pt_rat = r_rat - pt_rat := by field_simp [hpt_ne]
  calc ((r_rat / pt_rat - 1) -
          (-ε * t * (uB - uA) + ε ^ 2 * t * ((uB - uA) * (uA + t * (uB - uA)) - (bB - bA)))) *
        pt_rat
      = (r_rat / pt_rat - 1) * pt_rat -
          (-ε * t * (uB - uA) + ε ^ 2 * t * ((uB - uA) * (uA + t * (uB - uA)) - (bB - bA))) *
            pt_rat := by ring
    _ = (r_rat - pt_rat) -
          (-ε * t * (uB - uA) + ε ^ 2 * t * ((uB - uA) * (uA + t * (uB - uA)) - (bB - bA))) *
            pt_rat := by rw [h1]
    _ = _ := by rw [hr_ratio, hpt_ratio]; ring

private lemma pointwise_contrast_bounds {M t uA uB bA bB : ℝ}
    (huA : |uA| ≤ M) (huB : |uB| ≤ M) (hbA : |bA| ≤ M) (hbB : |bB| ≤ M)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    |uB - uA| ≤ 2 * M ∧ |bB - bA| ≤ 2 * M ∧ |uA + t * (uB - uA)| ≤ 3 * M ∧
      |(uB - uA) * (uA + t * (uB - uA)) - (bB - bA)| ≤ 6 * M ^ 2 + 2 * M := by
  have hΔ : |uB - uA| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
  have hbd : |bB - bA| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
  have hνt : |uA + t * (uB - uA)| ≤ 3 * M := by
    calc |uA + t * (uB - uA)| ≤ |uA| + |t * (uB - uA)| := abs_add_le _ _
      _ = |uA| + |t| * |uB - uA| := by rw [abs_mul]
      _ ≤ M + 1 * (2 * M) := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
      _ = 3 * M := by ring
  have hquad_term : |(uB - uA) * (uA + t * (uB - uA)) - (bB - bA)| ≤ 6 * M ^ 2 + 2 * M := by
    calc _ ≤ |(uB - uA) * (uA + t * (uB - uA))| + |bB - bA| := abs_sub _ _
      _ = |uB - uA| * |uA + t * (uB - uA)| + |bB - bA| := by rw [abs_mul]
      _ ≤ (2 * M) * (3 * M) + 2 * M :=
          add_le_add (mul_le_mul hΔ hνt (abs_nonneg _) (le_trans (abs_nonneg _) hΔ)) hbd
      _ = 6 * M ^ 2 + 2 * M := by ring
  exact ⟨hΔ, hbd, hνt, hquad_term⟩

/-- Scalar pointwise bounds on `zr = r_rat / pt_rat - 1` and `zr - zhat`. -/
private lemma pointwise_zr_zhat_bound
    {M η_rem t ε uA uB bA bB ρA ρB r_rat pt_rat : ℝ}
    (hM : 0 < M) (hη_rem : 0 < η_rem) (hη_rem1 : η_rem ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ 1) (hε1 : |ε| ≤ 1)
    (huA : |uA| ≤ M) (huB : |uB| ≤ M) (hbA : |bA| ≤ M) (hbB : |bB| ≤ M)
    (hρA : |ρA| ≤ η_rem * |ε| ^ 2) (hρB : |ρB| ≤ η_rem * |ε| ^ 2)
    (hpt_lo : 1 / 2 ≤ pt_rat)
    (hr_ratio : r_rat = 1 + ε * uA + ε ^ 2 * bA + ρA)
    (hpt_ratio : pt_rat = 1 + ε * (uA + t * (uB - uA)) + ε ^ 2 * (bA + t * (bB - bA)) +
      ((1 - t) * ρA + t * ρB)) :
    let Δ := uB - uA
    let νt := uA + t * Δ
    let zhat := -ε * t * Δ + ε ^ 2 * t * (Δ * νt - (bB - bA))
    let zr := r_rat / pt_rat - 1
    |zhat| ≤ 8 * (M + 1) ^ 2 * |ε| ∧
      |zr - zhat| ≤ 200 * (M + 1) ^ 3 * (η_rem * |ε| ^ 2 + |ε| ^ 3) ∧
      |zr| ≤ 410 * (M + 1) ^ 3 * |ε| := by
  have hpt_pos : 0 < pt_rat := by linarith
  have hpt_ne : pt_rat ≠ 0 := ne_of_gt hpt_pos
  obtain ⟨hΔ, hbd, hνt, hquad_term⟩ := pointwise_contrast_bounds huA huB hbA hbB ht
  have hct : |bA + t * (bB - bA)| ≤ 3 * M := by
    calc |bA + t * (bB - bA)| ≤ |bA| + |t * (bB - bA)| := abs_add_le _ _
      _ = |bA| + |t| * |bB - bA| := by rw [abs_mul]
      _ ≤ M + 1 * (2 * M) := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
      _ = 3 * M := by ring
  have hρt : |(1 - t) * ρA + t * ρB| ≤ η_rem * |ε| ^ 2 := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc |(1 - t) * ρA + t * ρB| ≤ |(1 - t) * ρA| + |t * ρB| := abs_add_le _ _
      _ = (1 - t) * |ρA| + t * |ρB| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
      _ ≤ (1 - t) * (η_rem * |ε| ^ 2) + t * (η_rem * |ε| ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hρA h1t) (mul_le_mul_of_nonneg_left hρB ht.1)
      _ = η_rem * |ε| ^ 2 := by ring
  set Δ := uB - uA
  set νt := uA + t * Δ
  set ct := bA + t * (bB - bA)
  set ρt := (1 - t) * ρA + t * ρB
  set zr := r_rat / pt_rat - 1
  set zhat := -ε * t * Δ + ε ^ 2 * t * (Δ * νt - (bB - bA))
  have hzhat_abs : |zhat| ≤ 8 * (M + 1) ^ 2 * |ε| := by
    have hε2 : |ε| ^ 2 ≤ |ε| := by
      calc |ε| ^ 2 = |ε| * |ε| := sq _
        _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)
        _ = |ε| := mul_one _
    have ht1_1 : |ε| * t * |Δ| ≤ |ε| * 1 * (2 * M) :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)) hΔ
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
    have ht1_2 : |ε| ^ 2 * t * |Δ * νt - (bB - bA)| ≤ |ε| * 1 * (6 * M ^ 2 + 2 * M) :=
      mul_le_mul (mul_le_mul hε2 ht.2 ht.1 (abs_nonneg _)) hquad_term
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
    calc |zhat| ≤ |-ε * t * Δ| + |ε ^ 2 * t * (Δ * νt - (bB - bA))| := abs_add_le _ _
      _ = |ε| * t * |Δ| + |ε| ^ 2 * t * |Δ * νt - (bB - bA)| := by
          rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul, abs_pow, abs_of_nonneg ht.1]
      _ ≤ |ε| * 1 * (2 * M) + |ε| * 1 * (6 * M ^ 2 + 2 * M) := add_le_add ht1_1 ht1_2
      _ = (6 * M ^ 2 + 4 * M) * |ε| := by ring
      _ ≤ 8 * (M + 1) ^ 2 * |ε| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hsq : 8 * (M + 1) ^ 2 = 8 * M ^ 2 + 16 * M + 8 := by ring
          linarith [sq_nonneg M, hM]
  have hzr_zhat : |zr - zhat| ≤ 200 * (M + 1) ^ 3 * (η_rem * |ε| ^ 2 + |ε| ^ 3) := by
    have hnum_eq : (zr - zhat) * pt_rat =
        (ρA - ρt) - zhat * ρt +
        ε ^ 3 * t * Δ * ct -
        ε ^ 3 * t * (Δ * νt - (bB - bA)) * (νt + ε * ct) :=
      ratio_zhat_residual_identity ε t uA uB bA bB ρA ρB r_rat pt_rat hpt_ne hr_ratio hpt_ratio
    have hvc : |νt + ε * ct| ≤ 6 * M := by
      calc _ ≤ |νt| + |ε * ct| := abs_add_le _ _
        _ = |νt| + |ε| * |ct| := by rw [abs_mul]
        _ ≤ 3 * M + 1 * (3 * M) := by gcongr
        _ = 6 * M := by ring
    have ha1 : |ρA - ρt| ≤ 2 * η_rem * |ε| ^ 2 := (abs_sub _ _).trans (by linarith)
    have ha2 : |zhat * ρt| ≤ 8 * (M + 1) ^ 2 * (η_rem * |ε| ^ 2) := by
      rw [abs_mul]
      calc |zhat| * |ρt| ≤ (8 * (M + 1) ^ 2 * |ε|) * (η_rem * |ε| ^ 2) := by gcongr
        _ ≤ (8 * (M + 1) ^ 2 * 1) * (η_rem * |ε| ^ 2) := by gcongr
        _ = 8 * (M + 1) ^ 2 * (η_rem * |ε| ^ 2) := by ring
    have ha3 : |ε ^ 3 * t * Δ * ct| ≤ 6 * M ^ 2 * |ε| ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg ht.1]
      have h12 : |ε| ^ 3 * t * |Δ| ≤ |ε| ^ 3 * 1 * (2 * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (pow_nonneg (abs_nonneg _) 3)) hΔ
          (abs_nonneg _) (mul_nonneg (pow_nonneg (abs_nonneg _) 3) zero_le_one)
      calc |ε| ^ 3 * t * |Δ| * |ct|
          ≤ (|ε| ^ 3 * 1 * (2 * M)) * (3 * M) :=
            mul_le_mul h12 hct (abs_nonneg _) (by positivity)
        _ = 6 * M ^ 2 * |ε| ^ 3 := by ring
    have ha4 : |ε ^ 3 * t * (Δ * νt - (bB - bA)) * (νt + ε * ct)| ≤
        48 * (M + 1) ^ 3 * |ε| ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg ht.1]
      have h12 : |ε| ^ 3 * t * |Δ * νt - (bB - bA)| ≤ |ε| ^ 3 * 1 * (6 * M ^ 2 + 2 * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (pow_nonneg (abs_nonneg _) 3)) hquad_term
          (abs_nonneg _) (mul_nonneg (pow_nonneg (abs_nonneg _) 3) zero_le_one)
      have hcube_M : (6 * M ^ 2 + 2 * M) * (6 * M) ≤ 48 * (M + 1) ^ 3 := by
        have hM_le : M ≤ M + 1 := by linarith
        have hM2_le : M ^ 2 ≤ (M + 1) ^ 2 := by gcongr
        have hM3_le : M ^ 3 ≤ (M + 1) ^ 3 := by gcongr
        have h1_le : (1 : ℝ) ≤ (M + 1) ^ 3 := one_le_pow₀ (by linarith)
        have hexp : (6 * M ^ 2 + 2 * M) * (6 * M) = 36 * M ^ 3 + 12 * M ^ 2 := by ring
        linarith
      calc |ε| ^ 3 * t * |Δ * νt - (bB - bA)| * |νt + ε * ct|
          ≤ (|ε| ^ 3 * 1 * (6 * M ^ 2 + 2 * M)) * (6 * M) :=
            mul_le_mul h12 hvc (abs_nonneg _) (by positivity)
        _ = ((6 * M ^ 2 + 2 * M) * (6 * M)) * |ε| ^ 3 := by ring
        _ ≤ 48 * (M + 1) ^ 3 * |ε| ^ 3 :=
            mul_le_mul_of_nonneg_right hcube_M (pow_nonneg (abs_nonneg _) 3)
    have hnum_abs : |(zr - zhat) * pt_rat| ≤
        100 * (M + 1) ^ 3 * (η_rem * |ε| ^ 2 + |ε| ^ 3) := by
      have hM2_le : (M + 1) ^ 2 ≤ (M + 1) ^ 3 :=
        pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3)
      have hM2_le' : M ^ 2 ≤ (M + 1) ^ 3 :=
        (pow_le_pow_left₀ (le_of_lt hM) (by linarith : M ≤ M + 1) 2).trans hM2_le
      have h1_le : (1 : ℝ) ≤ (M + 1) ^ 3 := one_le_pow₀ (by linarith)
      have hq1 : (2 + 8 * (M + 1) ^ 2) * (η_rem * |ε| ^ 2) ≤
          100 * (M + 1) ^ 3 * (η_rem * |ε| ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (le_of_lt hη_rem) (sq_nonneg |ε|))
      have hq2 : (6 * M ^ 2 + 48 * (M + 1) ^ 3) * |ε| ^ 3 ≤
          100 * (M + 1) ^ 3 * |ε| ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg _) 3)
      rw [hnum_eq]
      calc _ ≤ |(ρA - ρt) - zhat * ρt + ε ^ 3 * t * Δ * ct| +
            |ε ^ 3 * t * (Δ * νt - (bB - bA)) * (νt + ε * ct)| := abs_sub _ _
        _ ≤ |(ρA - ρt) - zhat * ρt| + |ε ^ 3 * t * Δ * ct| +
            |ε ^ 3 * t * (Δ * νt - (bB - bA)) * (νt + ε * ct)| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |ρA - ρt| + |zhat * ρt| + |ε ^ 3 * t * Δ * ct| +
            |ε ^ 3 * t * (Δ * νt - (bB - bA)) * (νt + ε * ct)| := by
            gcongr; exact abs_sub _ _
        _ ≤ 2 * η_rem * |ε| ^ 2 + 8 * (M + 1) ^ 2 * (η_rem * |ε| ^ 2) +
            6 * M ^ 2 * |ε| ^ 3 + 48 * (M + 1) ^ 3 * |ε| ^ 3 := by linarith
        _ = (2 + 8 * (M + 1) ^ 2) * (η_rem * |ε| ^ 2) +
              (6 * M ^ 2 + 48 * (M + 1) ^ 3) * |ε| ^ 3 := by ring
        _ ≤ 100 * (M + 1) ^ 3 * (η_rem * |ε| ^ 2 + |ε| ^ 3) := by linarith
    rw [abs_mul, abs_of_pos hpt_pos] at hnum_abs
    have hhalf : |zr - zhat| * (1 / 2) ≤ |zr - zhat| * pt_rat :=
      mul_le_mul_of_nonneg_left hpt_lo (abs_nonneg _)
    linarith
  have hε2_le1 : |ε| ^ 2 ≤ |ε| := by
    calc |ε| ^ 2 = |ε| * |ε| := sq _
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)
      _ = |ε| := mul_one _
  have hε3_le2 : |ε| ^ 3 ≤ |ε| ^ 2 := by
    calc |ε| ^ 3 = |ε| ^ 2 * |ε| := by ring
      _ ≤ |ε| ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (sq_nonneg _)
      _ = |ε| ^ 2 := mul_one _
  have hε4_le3 : |ε| ^ 4 ≤ |ε| ^ 3 := by
    calc |ε| ^ 4 = |ε| ^ 3 * |ε| := by ring
      _ ≤ |ε| ^ 3 * 1 := mul_le_mul_of_nonneg_left hε1 (pow_nonneg (abs_nonneg _) 3)
      _ = |ε| ^ 3 := mul_one _
  have hM2_le_M3 : (M + 1) ^ 2 ≤ (M + 1) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3)
  have hzr_abs : |zr| ≤ 410 * (M + 1) ^ 3 * |ε| := by
    have h1 : η_rem * |ε| ^ 2 + |ε| ^ 3 ≤ 2 * |ε| := by
      have : η_rem * |ε| ^ 2 ≤ 1 * |ε| := by
        calc η_rem * |ε| ^ 2 ≤ 1 * |ε| ^ 2 := by gcongr
          _ ≤ 1 * |ε| := by linarith
      linarith
    have hzr_zhat2 : |zr - zhat| ≤ 200 * (M + 1) ^ 3 * (2 * |ε|) :=
      hzr_zhat.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    calc |zr| = |zhat + (zr - zhat)| := by ring_nf
      _ ≤ |zhat| + |zr - zhat| := abs_add_le _ _
      _ ≤ 8 * (M + 1) ^ 2 * |ε| + 200 * (M + 1) ^ 3 * (2 * |ε|) := add_le_add hzhat_abs hzr_zhat2
      _ = (8 * (M + 1) ^ 2 + 400 * (M + 1) ^ 3) * |ε| := by ring
      _ ≤ 410 * (M + 1) ^ 3 * |ε| :=
          mul_le_mul_of_nonneg_right
            (by linarith [pow_nonneg (by linarith : 0 ≤ M + 1) 3]) (abs_nonneg _)
  exact ⟨hzhat_abs, hzr_zhat, hzr_abs⟩

/-- Scalar pointwise polynomial difference bound between `poly_zr` and `poly_zhat`. -/
private lemma pointwise_poly_diff_bound
    {a2 a3 M η_rem t ε uA uB bA bB zr : ℝ}
    (hM : 0 < M) (hη_rem : 0 < η_rem) (hη_rem1 : η_rem ≤ 1)
    (ht : 0 ≤ t ∧ t ≤ 1) (hε1 : |ε| ≤ 1)
    (huA : |uA| ≤ M) (huB : |uB| ≤ M) (hbA : |bA| ≤ M) (hbB : |bB| ≤ M)
    (hzhat_abs : |-ε * t * (uB - uA) +
        ε ^ 2 * t * ((uB - uA) * (uA + t * (uB - uA)) - (bB - bA))| ≤
      8 * (M + 1) ^ 2 * |ε|)
    (hzr_zhat : |zr - (-ε * t * (uB - uA) +
        ε ^ 2 * t * ((uB - uA) * (uA + t * (uB - uA)) - (bB - bA)))| ≤
      200 * (M + 1) ^ 3 * (η_rem * |ε| ^ 2 + |ε| ^ 3))
    (hzr_abs : |zr| ≤ 410 * (M + 1) ^ 3 * |ε|) :
    let Δ := uB - uA
    let νt := uA + t * Δ
    let poly_zr := a2 * zr ^ 2 + a3 * zr ^ 3
    let poly_zhat :=
      a2 * (ε ^ 2 * t ^ 2 * Δ ^ 2 - 2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA))) +
      a3 * (-ε ^ 3 * t ^ 3 * Δ ^ 3)
    |poly_zr - poly_zhat| ≤
      4 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := by
  obtain ⟨hΔ, hbd, hνt, hquad_term⟩ := pointwise_contrast_bounds huA huB hbA hbB ht
  have hε2_le1 : |ε| ^ 2 ≤ |ε| := by
    calc |ε| ^ 2 = |ε| * |ε| := sq _
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)
      _ = |ε| := mul_one _
  have hM2_le_M3 : (M + 1) ^ 2 ≤ (M + 1) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3)
  set Δ := uB - uA
  set νt := uA + t * Δ
  set zhat := -ε * t * Δ + ε ^ 2 * t * (Δ * νt - (bB - bA))
  set poly_zr := a2 * zr ^ 2 + a3 * zr ^ 3
  set poly_zhat :=
    a2 * (ε ^ 2 * t ^ 2 * Δ ^ 2 - 2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA))) +
    a3 * (-ε ^ 3 * t ^ 3 * Δ ^ 3)
  have hzr_p_zhat : |zr + zhat| ≤ 420 * (M + 1) ^ 3 * |ε| := by
    calc |zr + zhat| ≤ |zr| + |zhat| := abs_add_le _ _
      _ ≤ 410 * (M + 1) ^ 3 * |ε| + 8 * (M + 1) ^ 2 * |ε| := add_le_add hzr_abs hzhat_abs
      _ = (410 * (M + 1) ^ 3 + 8 * (M + 1) ^ 2) * |ε| := by ring
      _ ≤ 420 * (M + 1) ^ 3 * |ε| :=
          mul_le_mul_of_nonneg_right
            (by linarith [pow_nonneg (by linarith : 0 ≤ M + 1) 3]) (abs_nonneg _)
  have hsq_1 : |zr ^ 2 - zhat ^ 2| ≤ 84000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := by
    have heq : zr ^ 2 - zhat ^ 2 = (zr - zhat) * (zr + zhat) := by ring
    rw [heq, abs_mul]
    calc |zr - zhat| * |zr + zhat|
        ≤ (200 * (M + 1) ^ 3 * (η_rem * |ε| ^ 2 + |ε| ^ 3)) *
            (420 * (M + 1) ^ 3 * |ε|) := by gcongr
      _ = 84000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := by ring
  have hsq_2 : |zhat ^ 2 - (ε ^ 2 * t ^ 2 * Δ ^ 2 -
      2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA)))| ≤ 64 * (M + 1) ^ 4 * |ε| ^ 4 := by
    have heq : zhat ^ 2 - (ε ^ 2 * t ^ 2 * Δ ^ 2 -
        2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA))) =
        ε ^ 4 * t ^ 2 * (Δ * νt - (bB - bA)) ^ 2 := by unfold zhat; ring
    rw [heq, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_of_nonneg ht.1]
    have ht2 : t ^ 2 ≤ 1 := by
      calc t ^ 2 = t * t := sq _
        _ ≤ 1 * 1 := mul_le_mul ht.2 ht.2 ht.1 zero_le_one
        _ = 1 := mul_one _
    have hq_sq : (6 * M ^ 2 + 2 * M) ^ 2 ≤ 64 * (M + 1) ^ 4 := by
      have h1 : 6 * M ^ 2 + 2 * M ≤ 8 * (M + 1) ^ 2 := by
        have : 8 * (M + 1) ^ 2 = 8 * M ^ 2 + 16 * M + 8 := by ring
        linarith [sq_nonneg M, hM]
      calc (6 * M ^ 2 + 2 * M) ^ 2 ≤ (8 * (M + 1) ^ 2) ^ 2 := by gcongr
        _ = 64 * (M + 1) ^ 4 := by ring
    calc |ε| ^ 4 * t ^ 2 * |Δ * νt - (bB - bA)| ^ 2
        ≤ |ε| ^ 4 * 1 * (6 * M ^ 2 + 2 * M) ^ 2 := by gcongr
      _ = (6 * M ^ 2 + 2 * M) ^ 2 * |ε| ^ 4 := by ring
      _ ≤ 64 * (M + 1) ^ 4 * |ε| ^ 4 :=
          mul_le_mul_of_nonneg_right hq_sq (pow_nonneg (abs_nonneg _) 4)
  have hsq_tot : |zr ^ 2 - (ε ^ 2 * t ^ 2 * Δ ^ 2 -
      2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA)))| ≤
      85000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := by
    have hM4_6 : (M + 1) ^ 4 ≤ (M + 1) ^ 6 :=
      pow_le_pow_right₀ (by linarith) (by decide : 4 ≤ 6)
    have h1 : |zhat ^ 2 - (ε ^ 2 * t ^ 2 * Δ ^ 2 -
        2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA)))| ≤
        1000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := by
      calc _ ≤ 64 * (M + 1) ^ 4 * |ε| ^ 4 := hsq_2
        _ ≤ 1000 * (M + 1) ^ 6 * |ε| ^ 4 := by gcongr; linarith
        _ ≤ 1000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4) :=
            mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left (mul_nonneg (le_of_lt hη_rem) (pow_nonneg (abs_nonneg _) 3)))
              (by positivity)
    calc _ ≤ |zr ^ 2 - zhat ^ 2| + |zhat ^ 2 - (ε ^ 2 * t ^ 2 * Δ ^ 2 -
          2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA)))| := abs_sub_le _ _ _
      _ ≤ 84000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4) +
          1000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := add_le_add hsq_1 h1
      _ = 85000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := by ring
  have hcube_tot : |zr ^ 3 - (-ε ^ 3 * t ^ 3 * Δ ^ 3)| ≤
      3 * (10 : ℝ) ^ 8 * (M + 1) ^ 9 * |ε| ^ 4 := by
    have h3_2 : |zr ^ 3 - zhat ^ 3| ≤
        110000000 * (M + 1) ^ 9 * (η_rem * |ε| ^ 4 + |ε| ^ 5) := by
      have heq : zr ^ 3 - zhat ^ 3 = (zr - zhat) * (zr ^ 2 + zr * zhat + zhat ^ 2) := by ring
      have hM4_6 : (M + 1) ^ 4 ≤ (M + 1) ^ 6 :=
        pow_le_pow_right₀ (by linarith) (by decide : 4 ≤ 6)
      have hM5_6 : (M + 1) ^ 5 ≤ (M + 1) ^ 6 :=
        pow_le_pow_right₀ (by linarith) (by decide : 5 ≤ 6)
      have hmid3 : |zr ^ 2 + zr * zhat + zhat ^ 2| ≤ 550000 * (M + 1) ^ 6 * |ε| ^ 2 := by
        calc _ ≤ |zr ^ 2 + zr * zhat| + |zhat ^ 2| := abs_add_le _ _
          _ ≤ |zr| ^ 2 + |zr| * |zhat| + |zhat| ^ 2 := by
              have h1 := abs_add_le (zr ^ 2) (zr * zhat)
              rw [abs_pow, abs_mul] at h1
              rw [abs_pow]
              linarith
          _ ≤ (410 * (M + 1) ^ 3 * |ε|) ^ 2 +
              (410 * (M + 1) ^ 3 * |ε|) * (8 * (M + 1) ^ 2 * |ε|) +
              (8 * (M + 1) ^ 2 * |ε|) ^ 2 := by gcongr
          _ = (168100 * (M + 1) ^ 6 + 3280 * (M + 1) ^ 5 + 64 * (M + 1) ^ 4) * |ε| ^ 2 := by ring
          _ ≤ 550000 * (M + 1) ^ 6 * |ε| ^ 2 :=
              mul_le_mul_of_nonneg_right
                (by linarith [pow_nonneg (by linarith : 0 ≤ M + 1) 6]) (sq_nonneg _)
      rw [heq, abs_mul]
      calc |zr - zhat| * |zr ^ 2 + zr * zhat + zhat ^ 2|
          ≤ (200 * (M + 1) ^ 3 * (η_rem * |ε| ^ 2 + |ε| ^ 3)) *
              (550000 * (M + 1) ^ 6 * |ε| ^ 2) := by gcongr
        _ = 110000000 * (M + 1) ^ 9 * (η_rem * |ε| ^ 4 + |ε| ^ 5) := by ring
    have h3_3 : |zhat ^ 3 - (-ε ^ 3 * t ^ 3 * Δ ^ 3)| ≤ 4000 * (M + 1) ^ 6 * |ε| ^ 4 := by
      have heq : zhat ^ 3 - (-ε ^ 3 * t ^ 3 * Δ ^ 3) =
          ε ^ 4 * t ^ 3 * (Δ * νt - (bB - bA)) *
            (3 * Δ ^ 2 - 3 * ε * Δ * (Δ * νt - (bB - bA)) +
              ε ^ 2 * (Δ * νt - (bB - bA)) ^ 2) := by unfold zhat; ring
      have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1 ht.2
      have hM_le : M ≤ M + 1 := by linarith
      have hM2_le4 : M ^ 2 ≤ (M + 1) ^ 4 :=
        (pow_le_pow_left₀ (le_of_lt hM) hM_le 2).trans
          (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 4))
      have hq_sq4 : (6 * M ^ 2 + 2 * M) ^ 2 ≤ 64 * (M + 1) ^ 4 := by
        have h1 : 6 * M ^ 2 + 2 * M ≤ 8 * (M + 1) ^ 2 := by
          have : 8 * (M + 1) ^ 2 = 8 * M ^ 2 + 16 * M + 8 := by ring
          linarith [sq_nonneg M, hM]
        calc (6 * M ^ 2 + 2 * M) ^ 2 ≤ (8 * (M + 1) ^ 2) ^ 2 := by gcongr
          _ = 64 * (M + 1) ^ 4 := by ring
      have hfac : |3 * Δ ^ 2 - 3 * ε * Δ * (Δ * νt - (bB - bA)) +
          ε ^ 2 * (Δ * νt - (bB - bA)) ^ 2| ≤ 150 * (M + 1) ^ 4 := by
        have hε2_1 : |ε| ^ 2 ≤ 1 := hε2_le1.trans hε1
        have ht2 : 3 * |ε| * |Δ| * |Δ * νt - (bB - bA)| ≤
            3 * 1 * (2 * M) * (6 * M ^ 2 + 2 * M) := by
          have h12 : 3 * |ε| * |Δ| ≤ 3 * 1 * (2 * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hε1 (by norm_num)) hΔ
              (abs_nonneg _) (by norm_num)
          exact mul_le_mul h12 hquad_term (abs_nonneg _) (by positivity)
        have hmid_M : 3 * (2 * M) ^ 2 + 3 * 1 * (2 * M) * (6 * M ^ 2 + 2 * M) ≤
            80 * (M + 1) ^ 4 := by
          have hM3_le4 : M ^ 3 ≤ (M + 1) ^ 4 :=
            (pow_le_pow_left₀ (le_of_lt hM) hM_le 3).trans
              (pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 4))
          have hexp : 3 * (2 * M) ^ 2 + 3 * 1 * (2 * M) * (6 * M ^ 2 + 2 * M) =
              36 * M ^ 3 + 24 * M ^ 2 := by ring
          linarith [pow_nonneg (by linarith : 0 ≤ M + 1) 4]
        have hsq_term : |ε ^ 2 * (Δ * νt - (bB - bA)) ^ 2| ≤ 1 * (6 * M ^ 2 + 2 * M) ^ 2 := by
          rw [abs_mul, abs_pow, abs_pow]; gcongr
        calc _ ≤ |3 * Δ ^ 2 - 3 * ε * Δ * (Δ * νt - (bB - bA))| +
              |ε ^ 2 * (Δ * νt - (bB - bA)) ^ 2| := abs_add_le _ _
          _ ≤ 3 * |Δ| ^ 2 + 3 * |ε| * |Δ| * |Δ * νt - (bB - bA)| +
              |ε ^ 2 * (Δ * νt - (bB - bA)) ^ 2| := by
              have h1 := abs_sub (3 * Δ ^ 2) (3 * ε * Δ * (Δ * νt - (bB - bA)))
              rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
              linarith
          _ ≤ 3 * (2 * M) ^ 2 + 3 * 1 * (2 * M) * (6 * M ^ 2 + 2 * M) +
              1 * (6 * M ^ 2 + 2 * M) ^ 2 := add_le_add (by gcongr) hsq_term
          _ ≤ 80 * (M + 1) ^ 4 + 64 * (M + 1) ^ 4 := by linarith
          _ ≤ 150 * (M + 1) ^ 4 := by linarith [pow_nonneg (by linarith : 0 ≤ M + 1) 4]
      rw [heq, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg ht.1]
      have h12 : |ε| ^ 4 * t ^ 3 * |Δ * νt - (bB - bA)| ≤
          |ε| ^ 4 * 1 * (6 * M ^ 2 + 2 * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht3 (pow_nonneg (abs_nonneg _) 4)) hquad_term
          (abs_nonneg _) (mul_nonneg (pow_nonneg (abs_nonneg _) 4) zero_le_one)
      have hprod_M : (6 * M ^ 2 + 2 * M) * (150 * (M + 1) ^ 4) ≤ 4000 * (M + 1) ^ 6 := by
        have h1 : 6 * M ^ 2 + 2 * M ≤ 8 * (M + 1) ^ 2 := by
          have : 8 * (M + 1) ^ 2 = 8 * M ^ 2 + 16 * M + 8 := by ring
          linarith [sq_nonneg M, hM]
        calc (6 * M ^ 2 + 2 * M) * (150 * (M + 1) ^ 4)
            ≤ (8 * (M + 1) ^ 2) * (150 * (M + 1) ^ 4) := by gcongr
          _ = 1200 * (M + 1) ^ 6 := by ring
          _ ≤ 4000 * (M + 1) ^ 6 := by gcongr; norm_num
      calc |ε| ^ 4 * t ^ 3 * |Δ * νt - (bB - bA)| *
            |3 * Δ ^ 2 - 3 * ε * Δ * (Δ * νt - (bB - bA)) +
              ε ^ 2 * (Δ * νt - (bB - bA)) ^ 2|
          ≤ (|ε| ^ 4 * 1 * (6 * M ^ 2 + 2 * M)) * (150 * (M + 1) ^ 4) :=
            mul_le_mul h12 hfac (abs_nonneg _) (by positivity)
        _ = ((6 * M ^ 2 + 2 * M) * (150 * (M + 1) ^ 4)) * |ε| ^ 4 := by ring
        _ ≤ 4000 * (M + 1) ^ 6 * |ε| ^ 4 :=
            mul_le_mul_of_nonneg_right hprod_M (pow_nonneg (abs_nonneg _) 4)
    have hε5 : |ε| ^ 5 ≤ |ε| ^ 4 := by
      calc |ε| ^ 5 = |ε| ^ 4 * |ε| := by ring
        _ ≤ |ε| ^ 4 * 1 := mul_le_mul_of_nonneg_left hε1 (pow_nonneg (abs_nonneg _) 4)
        _ = |ε| ^ 4 := mul_one _
    have hη_ε4 : η_rem * |ε| ^ 4 + |ε| ^ 5 ≤ 2 * |ε| ^ 4 := by
      have : η_rem * |ε| ^ 4 ≤ 1 * |ε| ^ 4 := by gcongr
      linarith
    have hM6_9 : (M + 1) ^ 6 ≤ (M + 1) ^ 9 :=
      pow_le_pow_right₀ (by linarith) (by decide : 6 ≤ 9)
    calc _ ≤ |zr ^ 3 - zhat ^ 3| + |zhat ^ 3 - (-ε ^ 3 * t ^ 3 * Δ ^ 3)| :=
          abs_sub_le _ _ _
      _ ≤ 110000000 * (M + 1) ^ 9 * (η_rem * |ε| ^ 4 + |ε| ^ 5) +
          4000 * (M + 1) ^ 6 * |ε| ^ 4 := add_le_add h3_2 h3_3
      _ ≤ 110000000 * (M + 1) ^ 9 * (2 * |ε| ^ 4) +
          4000 * (M + 1) ^ 9 * |ε| ^ 4 := by gcongr
      _ = 220004000 * (M + 1) ^ 9 * |ε| ^ 4 := by ring
      _ ≤ 3 * (10 : ℝ) ^ 8 * (M + 1) ^ 9 * |ε| ^ 4 := by gcongr; norm_num
  have hM6_9 : (M + 1) ^ 6 ≤ (M + 1) ^ 9 :=
    pow_le_pow_right₀ (by linarith) (by decide : 6 ≤ 9)
  have hε4_le_sum : |ε| ^ 4 ≤ η_rem * |ε| ^ 3 + |ε| ^ 4 :=
    le_add_of_nonneg_left (mul_nonneg (le_of_lt hη_rem) (pow_nonneg (abs_nonneg _) 3))
  calc |poly_zr - poly_zhat|
      ≤ |a2 * (zr ^ 2 - (ε ^ 2 * t ^ 2 * Δ ^ 2 -
          2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA))))| +
        |a3 * (zr ^ 3 - (-ε ^ 3 * t ^ 3 * Δ ^ 3))| := by
          have hsplit : poly_zr - poly_zhat =
              a2 * (zr ^ 2 - (ε ^ 2 * t ^ 2 * Δ ^ 2 -
                2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA)))) +
              a3 * (zr ^ 3 - (-ε ^ 3 * t ^ 3 * Δ ^ 3)) := by
            unfold poly_zr poly_zhat; ring
          rw [hsplit]; exact abs_add_le _ _
    _ = |a2| * |zr ^ 2 - (ε ^ 2 * t ^ 2 * Δ ^ 2 -
          2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA)))| +
        |a3| * |zr ^ 3 - (-ε ^ 3 * t ^ 3 * Δ ^ 3)| := by rw [abs_mul, abs_mul]
    _ ≤ |a2| * (85000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4)) +
        |a3| * (3 * (10 : ℝ) ^ 8 * (M + 1) ^ 9 * |ε| ^ 4) := by gcongr
    _ ≤ (|a2| + |a3|) * (4 * (10 : ℝ) ^ 8 * (M + 1) ^ 9 * (η_rem * |ε| ^ 3 + |ε| ^ 4)) := by
        have hb1 : 85000 * (M + 1) ^ 6 * (η_rem * |ε| ^ 3 + |ε| ^ 4) ≤
            4 * (10 : ℝ) ^ 8 * (M + 1) ^ 9 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := by gcongr; norm_num
        have hb2 : 3 * (10 : ℝ) ^ 8 * (M + 1) ^ 9 * |ε| ^ 4 ≤
            4 * (10 : ℝ) ^ 8 * (M + 1) ^ 9 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := by gcongr; norm_num
        have h1 := mul_le_mul_of_nonneg_left hb1 (abs_nonneg a2)
        have h2 := mul_le_mul_of_nonneg_left hb2 (abs_nonneg a3)
        linarith
    _ = 4 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 *
          (η_rem * |ε| ^ 3 + |ε| ^ 4) := by ring

/-- Scalar pointwise bound for `(p_t^ε / p) f(r^ε / p_t^ε)` through order `ε^3`. -/
lemma pointwise_fDiv_ratio_bound
    {a2 a3 f_val M C_big η_f η_rem η t ε uA uB bA bB ρA ρB r_rat pt_rat : ℝ}
    (hM : 0 < M) (hC_big : C_big = (10 : ℝ) ^ 9 * (|a2| + |a3| + 1) * (M + 1) ^ 12 + 1)
    (hη_f : 0 < η_f) (hη_f_eq : η_f = η / (2 * C_big))
    (hη_rem : 0 < η_rem) (hη_rem1 : η_rem ≤ 1) (hη_rem_le : η_rem ≤ η / (4 * C_big))
    (ht : t ∈ Icc (0 : ℝ) 1) (hε1 : |ε| ≤ 1) (hε_le : |ε| ≤ η_rem)
    (huA : |uA| ≤ M) (huB : |uB| ≤ M) (hbA : |bA| ≤ M) (hbB : |bB| ≤ M)
    (hρA : |ρA| ≤ η_rem * |ε| ^ 2) (hρB : |ρB| ≤ η_rem * |ε| ^ 2)
    (hpt_lo : 1 / 2 ≤ pt_rat) (hpt_hi : pt_rat ≤ 3 / 2)
    (hr_ratio : r_rat = 1 + ε * uA + ε ^ 2 * bA + ρA)
    (hpt_ratio : pt_rat = 1 + ε * (uA + t * (uB - uA)) + ε ^ 2 * (bA + t * (bB - bA)) +
      ((1 - t) * ρA + t * ρB))
    (htf : |f_val - (a2 * (r_rat / pt_rat - 1) ^ 2 + a3 * (r_rat / pt_rat - 1) ^ 3)| ≤
      η_f * |r_rat / pt_rat - 1| ^ 3) :
    |pt_rat * f_val -
      (ε ^ 2 * (a2 * t ^ 2 * (uB - uA) ^ 2) +
        ε ^ 3 * (a2 * t ^ 2 *
          (2 * ((uB - uA) * (bB - bA)) - (uB - uA) ^ 2 * (uA + t * (uB - uA))) -
          a3 * t ^ 3 * (uB - uA) ^ 3))| ≤ η * |ε| ^ 3 := by
  rw [mem_Icc] at ht
  have hC_pos : 0 < C_big := by rw [hC_big]; positivity
  have hpt_pos : 0 < pt_rat := by linarith
  obtain ⟨hzhat_abs, hzr_zhat, hzr_abs⟩ :=
    pointwise_zr_zhat_bound hM hη_rem hη_rem1 ht hε1 huA huB hbA hbB hρA hρB
      hpt_lo hr_ratio hpt_ratio
  have hpoly_diff :=
    pointwise_poly_diff_bound (a2 := a2) (a3 := a3) hM hη_rem hη_rem1 ht hε1
      huA huB hbA hbB hzhat_abs hzr_zhat hzr_abs
  obtain ⟨hΔ, hbd, hνt, hquad_term⟩ := pointwise_contrast_bounds huA huB hbA hbB ht
  have hε2_le1 : |ε| ^ 2 ≤ |ε| := by
    calc |ε| ^ 2 = |ε| * |ε| := sq _
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)
      _ = |ε| := mul_one _
  have hε3_le2 : |ε| ^ 3 ≤ |ε| ^ 2 := by
    calc |ε| ^ 3 = |ε| ^ 2 * |ε| := by ring
      _ ≤ |ε| ^ 2 * 1 := mul_le_mul_of_nonneg_left hε1 (sq_nonneg _)
      _ = |ε| ^ 2 := mul_one _
  have hε4_le3 : |ε| ^ 4 ≤ |ε| ^ 3 := by
    calc |ε| ^ 4 = |ε| ^ 3 * |ε| := by ring
      _ ≤ |ε| ^ 3 * 1 := mul_le_mul_of_nonneg_left hε1 (pow_nonneg (abs_nonneg _) 3)
      _ = |ε| ^ 3 := mul_one _
  have hM2_le_M3 : (M + 1) ^ 2 ≤ (M + 1) ^ 3 :=
    pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3)
  set Δ := uB - uA
  set νt := uA + t * Δ
  set zr := r_rat / pt_rat - 1
  set zhat := -ε * t * Δ + ε ^ 2 * t * (Δ * νt - (bB - bA))
  set poly_zr := a2 * zr ^ 2 + a3 * zr ^ 3
  set poly_zhat :=
    a2 * (ε ^ 2 * t ^ 2 * Δ ^ 2 - 2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA))) +
    a3 * (-ε ^ 3 * t ^ 3 * Δ ^ 3)
  set main_ratio :=
    ε ^ 2 * (a2 * t ^ 2 * Δ ^ 2) +
    ε ^ 3 * (a2 * t ^ 2 * (2 * (Δ * (bB - bA)) - Δ ^ 2 * νt) - a3 * t ^ 3 * Δ ^ 3)
  have hstep1 : |pt_rat * (f_val - poly_zr)| ≤
      (3 / 2) * (410 ^ 3) * (M + 1) ^ 9 * (η_f * |ε| ^ 3) := by
    rw [abs_mul, abs_of_pos hpt_pos]
    calc pt_rat * |f_val - poly_zr| ≤ (3 / 2) * (η_f * |zr| ^ 3) := by gcongr
      _ ≤ (3 / 2) * (η_f * (410 * (M + 1) ^ 3 * |ε|) ^ 3) := by gcongr
      _ = (3 / 2) * (410 ^ 3) * (M + 1) ^ 9 * (η_f * |ε| ^ 3) := by ring
  have hstep2 : |pt_rat * (poly_zr - poly_zhat)| ≤
      6 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 * (η_rem * |ε| ^ 3 + |ε| ^ 4) := by
    rw [abs_mul, abs_of_pos hpt_pos]
    calc pt_rat * |poly_zr - poly_zhat|
        ≤ (3 / 2) * (4 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 *
            (η_rem * |ε| ^ 3 + |ε| ^ 4)) := by gcongr
      _ = 6 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 *
            (η_rem * |ε| ^ 3 + |ε| ^ 4) := by ring
  have hpoly_zhat_abs : |poly_zhat| ≤ 40 * (|a2| + |a3|) * (M + 1) ^ 3 * |ε| ^ 2 := by
    have ht2 : |t ^ 2| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg ht.1]; exact pow_le_one₀ ht.1 ht.2
    have ht3 : |t ^ 3| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg ht.1]; exact pow_le_one₀ ht.1 ht.2
    have hq_M3 : 4 * M ^ 2 + 2 * (2 * M) * (6 * M ^ 2 + 2 * M) ≤ 40 * (M + 1) ^ 3 := by
      have hM_le : M ≤ M + 1 := by linarith
      have hM2_le : M ^ 2 ≤ (M + 1) ^ 3 :=
        (pow_le_pow_left₀ (le_of_lt hM) hM_le 2).trans
          (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3))
      have hM3_le : M ^ 3 ≤ (M + 1) ^ 3 := pow_le_pow_left₀ (le_of_lt hM) hM_le 3
      have hexp : 4 * M ^ 2 + 2 * (2 * M) * (6 * M ^ 2 + 2 * M) = 24 * M ^ 3 + 12 * M ^ 2 := by ring
      linarith
    have h1 : |ε ^ 2 * t ^ 2 * Δ ^ 2 - 2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA))| ≤
        40 * (M + 1) ^ 3 * |ε| ^ 2 := by
      have ht2' : |t| ^ 2 ≤ 1 := by simpa [abs_pow] using ht2
      have ht1_1 : |ε| ^ 2 * |t| ^ 2 * |Δ| ^ 2 ≤ |ε| ^ 2 * 1 * (2 * M) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ht2' (sq_nonneg _))
          (pow_le_pow_left₀ (abs_nonneg _) hΔ 2) (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) zero_le_one)
      have ht1_2 : 2 * |ε| ^ 3 * |t ^ 2| * |Δ| * |Δ * νt - (bB - bA)| ≤
          2 * |ε| ^ 2 * 1 * (2 * M) * (6 * M ^ 2 + 2 * M) := by
        have h123 : 2 * |ε| ^ 3 * |t ^ 2| * |Δ| ≤ 2 * |ε| ^ 2 * 1 * (2 * M) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hε3_le2 (by norm_num)) ht2
            (abs_nonneg _) (by positivity)) hΔ (abs_nonneg _) (by positivity)
        exact mul_le_mul h123 hquad_term (abs_nonneg _) (by positivity)
      have ha1 : |ε ^ 2 * t ^ 2 * Δ ^ 2| = |ε| ^ 2 * |t| ^ 2 * |Δ| ^ 2 := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
      have ha2 : |2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA))| =
          2 * |ε| ^ 3 * |t ^ 2| * |Δ| * |Δ * νt - (bB - bA)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc _ ≤ |ε ^ 2 * t ^ 2 * Δ ^ 2| + |2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA))| :=
            abs_sub _ _
        _ = |ε| ^ 2 * |t| ^ 2 * |Δ| ^ 2 +
            2 * |ε| ^ 3 * |t ^ 2| * |Δ| * |Δ * νt - (bB - bA)| := by rw [ha1, ha2]
        _ ≤ |ε| ^ 2 * 1 * (2 * M) ^ 2 +
            2 * |ε| ^ 2 * 1 * (2 * M) * (6 * M ^ 2 + 2 * M) := add_le_add ht1_1 ht1_2
        _ = (4 * M ^ 2 + 2 * (2 * M) * (6 * M ^ 2 + 2 * M)) * |ε| ^ 2 := by ring
        _ ≤ 40 * (M + 1) ^ 3 * |ε| ^ 2 := mul_le_mul_of_nonneg_right hq_M3 (sq_nonneg _)
    have h2 : |-ε ^ 3 * t ^ 3 * Δ ^ 3| ≤ 8 * (M + 1) ^ 3 * |ε| ^ 2 := by
      have hM3_le : M ^ 3 ≤ (M + 1) ^ 3 := pow_le_pow_left₀ (le_of_lt hM) (by linarith) 3
      rw [abs_mul, abs_mul, abs_neg]
      have hε3p : |ε ^ 3| = |ε| ^ 3 := abs_pow _ 3
      have hΔ3p : |Δ ^ 3| = |Δ| ^ 3 := abs_pow _ 3
      rw [hε3p, hΔ3p]
      calc |ε| ^ 3 * |t ^ 3| * |Δ| ^ 3 ≤ |ε| ^ 2 * 1 * (2 * M) ^ 3 := by gcongr
        _ = (8 * M ^ 3) * |ε| ^ 2 := by ring
        _ ≤ 8 * (M + 1) ^ 3 * |ε| ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    calc |poly_zhat| ≤ |a2| * |ε ^ 2 * t ^ 2 * Δ ^ 2 -
            2 * ε ^ 3 * t ^ 2 * Δ * (Δ * νt - (bB - bA))| +
          |a3| * |-ε ^ 3 * t ^ 3 * Δ ^ 3| := by
            unfold poly_zhat
            calc _ ≤ |a2 * _| + |a3 * _| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul]
      _ ≤ |a2| * (40 * (M + 1) ^ 3 * |ε| ^ 2) +
          |a3| * (8 * (M + 1) ^ 3 * |ε| ^ 2) := by gcongr
      _ ≤ 40 * (|a2| + |a3|) * (M + 1) ^ 3 * |ε| ^ 2 := by
          have h8_40 : 8 * (M + 1) ^ 3 * |ε| ^ 2 ≤ 40 * (M + 1) ^ 3 * |ε| ^ 2 := by
            calc 8 * (M + 1) ^ 3 * |ε| ^ 2 = 8 * ((M + 1) ^ 3 * |ε| ^ 2) := by ring
              _ ≤ 40 * ((M + 1) ^ 3 * |ε| ^ 2) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = 40 * (M + 1) ^ 3 * |ε| ^ 2 := by ring
          have h1 := mul_le_mul_of_nonneg_left h8_40 (abs_nonneg a3)
          linarith
  have hstep3 : |(pt_rat - (1 + ε * νt)) * poly_zhat| ≤
      160 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 := by
    have hct : |bA + t * (bB - bA)| ≤ 3 * M := by
      calc |bA + t * (bB - bA)| ≤ |bA| + |t * (bB - bA)| := abs_add_le _ _
        _ = |bA| + |t| * |bB - bA| := by rw [abs_mul]
        _ ≤ M + 1 * (2 * M) := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
        _ = 3 * M := by ring
    have hρt : |(1 - t) * ρA + t * ρB| ≤ 1 * |ε| ^ 2 := by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      calc |(1 - t) * ρA + t * ρB| ≤ |(1 - t) * ρA| + |t * ρB| := abs_add_le _ _
        _ = (1 - t) * |ρA| + t * |ρB| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
        _ ≤ (1 - t) * (η_rem * |ε| ^ 2) + t * (η_rem * |ε| ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hρA h1t) (mul_le_mul_of_nonneg_left hρB ht.1)
        _ = η_rem * |ε| ^ 2 := by ring
        _ ≤ 1 * |ε| ^ 2 := by gcongr
    set ct := bA + t * (bB - bA)
    set ρt := (1 - t) * ρA + t * ρB
    have hrem_pt : |pt_rat - (1 + ε * νt)| ≤ (3 * M + 1) * |ε| ^ 2 := by
      have heq : pt_rat - (1 + ε * νt) = ε ^ 2 * ct + ρt := by
        rw [hpt_ratio]; simp only [ct, ρt]; ring
      rw [heq]
      calc |ε ^ 2 * ct + ρt| ≤ |ε ^ 2 * ct| + |ρt| := abs_add_le _ _
        _ = |ε| ^ 2 * |ct| + |ρt| := by rw [abs_mul, abs_pow]
        _ ≤ |ε| ^ 2 * (3 * M) + 1 * |ε| ^ 2 := add_le_add
            (mul_le_mul_of_nonneg_left hct (sq_nonneg _)) hρt
        _ = (3 * M + 1) * |ε| ^ 2 := by ring
    have hM_31 : 3 * M + 1 ≤ 4 * (M + 1) := by linarith
    rw [abs_mul]
    calc |pt_rat - (1 + ε * νt)| * |poly_zhat|
        ≤ ((3 * M + 1) * |ε| ^ 2) * (40 * (|a2| + |a3|) * (M + 1) ^ 3 * |ε| ^ 2) := by gcongr
      _ ≤ ((4 * (M + 1)) * |ε| ^ 2) * (40 * (|a2| + |a3|) * (M + 1) ^ 3 * |ε| ^ 2) := by gcongr
      _ = 160 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 := by ring
  have hstep4 : |(1 + ε * νt) * poly_zhat - main_ratio| ≤
      100 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 := by
    have heq : (1 + ε * νt) * poly_zhat - main_ratio =
        ε ^ 4 * νt * (-2 * a2 * t ^ 2 * Δ * (Δ * νt - (bB - bA)) - a3 * t ^ 3 * Δ ^ 3) := by
      unfold poly_zhat main_ratio; ring
    have ht2 : |t ^ 2| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg ht.1]; exact pow_le_one₀ ht.1 ht.2
    have ht3 : |t ^ 3| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg ht.1]; exact pow_le_one₀ ht.1 ht.2
    have hM_le : M ≤ M + 1 := by linarith
    have hM2_le : M ^ 2 ≤ (M + 1) ^ 3 :=
      (pow_le_pow_left₀ (le_of_lt hM) hM_le 2).trans
        (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3))
    have hM3_le : M ^ 3 ≤ (M + 1) ^ 3 := pow_le_pow_left₀ (le_of_lt hM) hM_le 3
    have hfac1 : 2 * (2 * M) * (6 * M ^ 2 + 2 * M) ≤ 32 * (M + 1) ^ 3 := by
      have hexp : 2 * (2 * M) * (6 * M ^ 2 + 2 * M) = 24 * M ^ 3 + 8 * M ^ 2 := by ring
      linarith
    have hfac2 : (2 * M) ^ 3 ≤ 32 * (M + 1) ^ 3 := by
      have hexp : (2 * M) ^ 3 = 8 * M ^ 3 := by ring
      linarith
    rw [heq, abs_mul, abs_mul, abs_pow]
    have hfac : |-2 * a2 * t ^ 2 * Δ * (Δ * νt - (bB - bA)) - a3 * t ^ 3 * Δ ^ 3| ≤
        32 * (|a2| + |a3|) * (M + 1) ^ 3 := by
      have ht1_1 : 2 * |a2| * |t ^ 2| * |Δ| * |Δ * νt - (bB - bA)| ≤
          2 * |a2| * 1 * (2 * M) * (6 * M ^ 2 + 2 * M) := by
        have h123 : 2 * |a2| * |t ^ 2| * |Δ| ≤ 2 * |a2| * 1 * (2 * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht2 (by positivity)) hΔ
            (abs_nonneg _) (by positivity)
        exact mul_le_mul h123 hquad_term (abs_nonneg _) (by positivity)
      have ha1 : |-2 * a2 * t ^ 2 * Δ * (Δ * νt - (bB - bA))| =
          2 * |a2| * |t ^ 2| * |Δ| * |Δ * νt - (bB - bA)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have ha2 : |a3 * t ^ 3 * Δ ^ 3| = |a3| * |t ^ 3| * |Δ| ^ 3 := by
        rw [abs_mul, abs_mul]; congr 1; exact abs_pow Δ 3
      calc _ ≤ |-2 * a2 * t ^ 2 * Δ * (Δ * νt - (bB - bA))| +
            |a3 * t ^ 3 * Δ ^ 3| := abs_sub _ _
        _ = 2 * |a2| * |t ^ 2| * |Δ| * |Δ * νt - (bB - bA)| +
            |a3| * |t ^ 3| * |Δ| ^ 3 := by rw [ha1, ha2]
        _ ≤ 2 * |a2| * 1 * (2 * M) * (6 * M ^ 2 + 2 * M) +
            |a3| * 1 * (2 * M) ^ 3 := add_le_add ht1_1 (by gcongr)
        _ = |a2| * (2 * (2 * M) * (6 * M ^ 2 + 2 * M)) + |a3| * ((2 * M) ^ 3) := by ring
        _ ≤ |a2| * (32 * (M + 1) ^ 3) + |a3| * (32 * (M + 1) ^ 3) := by gcongr
        _ = 32 * (|a2| + |a3|) * (M + 1) ^ 3 := by ring
    have h3M : 3 * M ≤ 3 * (M + 1) := by linarith
    calc |ε| ^ 4 * |νt| * |-2 * a2 * t ^ 2 * Δ * (Δ * νt - (bB - bA)) - a3 * t ^ 3 * Δ ^ 3|
        ≤ |ε| ^ 4 * (3 * M) * (32 * (|a2| + |a3|) * (M + 1) ^ 3) := by gcongr
      _ ≤ |ε| ^ 4 * (3 * (M + 1)) * (32 * (|a2| + |a3|) * (M + 1) ^ 3) := by gcongr
      _ = 96 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 := by ring
      _ ≤ 100 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 := by gcongr; norm_num
  have hdecomp : pt_rat * f_val - main_ratio =
      pt_rat * (f_val - poly_zr) +
      pt_rat * (poly_zr - poly_zhat) +
      (pt_rat - (1 + ε * νt)) * poly_zhat +
      ((1 + ε * νt) * poly_zhat - main_ratio) := by ring
  have hε4_η : |ε| ^ 4 ≤ η_rem * |ε| ^ 3 := by
    have : |ε| ^ 4 = |ε| * |ε| ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hε_le (pow_nonneg (abs_nonneg _) 3)
  have hM9_12 : (M + 1) ^ 9 ≤ (M + 1) ^ 12 :=
    pow_le_pow_right₀ (by linarith) (by decide : 9 ≤ 12)
  have hM4_9 : (M + 1) ^ 4 ≤ (M + 1) ^ 9 :=
    pow_le_pow_right₀ (by linarith) (by decide : 4 ≤ 9)
  have h1_le_a : (1 : ℝ) ≤ |a2| + |a3| + 1 := by linarith [abs_nonneg a2, abs_nonneg a3]
  have ha_le_a1 : |a2| + |a3| ≤ |a2| + |a3| + 1 := by linarith
  have hC_ge1 : (3 / 2 : ℝ) * (410 ^ 3) * (M + 1) ^ 9 ≤ C_big := by
    have h1 : (3 / 2 : ℝ) * (410 ^ 3) * (M + 1) ^ 9 ≤
        (10 : ℝ) ^ 9 * (|a2| + |a3| + 1) * (M + 1) ^ 12 := by
      calc (3 / 2 : ℝ) * (410 ^ 3) * (M + 1) ^ 9
          ≤ ((10 : ℝ) ^ 9 * 1) * (M + 1) ^ 12 :=
            mul_le_mul (by norm_num) hM9_12 (pow_nonneg (by linarith) 9) (by norm_num)
        _ ≤ ((10 : ℝ) ^ 9 * (|a2| + |a3| + 1)) * (M + 1) ^ 12 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le_a (by norm_num))
              (pow_nonneg (by linarith) 12)
    rw [hC_big]; linarith
  have hC_ge2 : (12 * (10 : ℝ) ^ 8 + 260) * (|a2| + |a3|) * (M + 1) ^ 9 ≤ 2 * C_big := by
    have h1 : (12 * (10 : ℝ) ^ 8 + 260) * (|a2| + |a3|) * (M + 1) ^ 9 ≤
        (2 * (10 : ℝ) ^ 9) * (|a2| + |a3| + 1) * (M + 1) ^ 12 :=
      mul_le_mul
        (mul_le_mul (by norm_num) ha_le_a1 (add_nonneg (abs_nonneg a2) (abs_nonneg a3))
          (by norm_num))
        hM9_12 (pow_nonneg (by linarith) 9)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 9) (le_trans zero_le_one h1_le_a))
    rw [hC_big]
    linarith [mul_nonneg (le_trans zero_le_one h1_le_a)
      (pow_nonneg (by linarith : 0 ≤ M + 1) 12)]
  rw [hdecomp]
  calc _ ≤ |pt_rat * (f_val - poly_zr) + pt_rat * (poly_zr - poly_zhat) +
            (pt_rat - (1 + ε * νt)) * poly_zhat| +
          |(1 + ε * νt) * poly_zhat - main_ratio| := abs_add_le _ _
    _ ≤ |pt_rat * (f_val - poly_zr) + pt_rat * (poly_zr - poly_zhat)| +
          |(pt_rat - (1 + ε * νt)) * poly_zhat| +
          |(1 + ε * νt) * poly_zhat - main_ratio| := by gcongr; exact abs_add_le _ _
    _ ≤ |pt_rat * (f_val - poly_zr)| + |pt_rat * (poly_zr - poly_zhat)| +
          |(pt_rat - (1 + ε * νt)) * poly_zhat| +
          |(1 + ε * νt) * poly_zhat - main_ratio| := by gcongr; exact abs_add_le _ _
    _ ≤ (3 / 2) * (410 ^ 3) * (M + 1) ^ 9 * (η_f * |ε| ^ 3) +
        6 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 * (η_rem * |ε| ^ 3 + |ε| ^ 4) +
        160 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 +
        100 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 := by
        linarith [hstep1, hstep2, hstep3, hstep4]
    _ ≤ C_big * (η_f * |ε| ^ 3) + (2 * C_big) * (η_rem * |ε| ^ 3) := by
        have hc1 : (3 / 2) * (410 ^ 3) * (M + 1) ^ 9 * (η_f * |ε| ^ 3) ≤
            C_big * (η_f * |ε| ^ 3) :=
          mul_le_mul_of_nonneg_right hC_ge1
            (mul_nonneg (le_of_lt hη_f) (pow_nonneg (abs_nonneg _) 3))
        have hc2 : 6 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 *
            (η_rem * |ε| ^ 3 + |ε| ^ 4) +
            160 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 +
            100 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 ≤
            (2 * C_big) * (η_rem * |ε| ^ 3) := by
          have hb : 6 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 *
              (η_rem * |ε| ^ 3 + |ε| ^ 4) +
              160 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 +
              100 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 ≤
              (12 * (10 : ℝ) ^ 8 + 260) * (|a2| + |a3|) * (M + 1) ^ 9 *
                (η_rem * |ε| ^ 3) := by
            have h260 : 160 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 +
                100 * (|a2| + |a3|) * (M + 1) ^ 4 * |ε| ^ 4 ≤
                260 * (|a2| + |a3|) * (M + 1) ^ 9 * (η_rem * |ε| ^ 3) := by
              calc _ = (260 * (|a2| + |a3|) * (M + 1) ^ 4) * |ε| ^ 4 := by ring
                _ ≤ (260 * (|a2| + |a3|) * (M + 1) ^ 4) * (η_rem * |ε| ^ 3) := by gcongr
                _ ≤ (260 * (|a2| + |a3|) * (M + 1) ^ 9) * (η_rem * |ε| ^ 3) := by gcongr
            have hsum_η : η_rem * |ε| ^ 3 + |ε| ^ 4 ≤ 2 * (η_rem * |ε| ^ 3) := by linarith
            have h12 : 6 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 *
                (η_rem * |ε| ^ 3 + |ε| ^ 4) ≤
                12 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9 *
                  (η_rem * |ε| ^ 3) := by
              calc _ ≤ (6 * (10 : ℝ) ^ 8 * (|a2| + |a3|) * (M + 1) ^ 9) *
                    (2 * (η_rem * |ε| ^ 3)) :=
                    mul_le_mul_of_nonneg_left hsum_η (by positivity)
                _ = _ := by ring
            linarith
          exact hb.trans (mul_le_mul_of_nonneg_right hC_ge2
            (mul_nonneg (le_of_lt hη_rem) (pow_nonneg (abs_nonneg _) 3)))
        linarith
    _ ≤ η * |ε| ^ 3 := by
        have h1 : C_big * η_f = η / 2 := by
          rw [hη_f_eq]; field_simp [ne_of_gt hC_pos]
        have h2 : (2 * C_big) * η_rem ≤ η / 2 := by
          calc (2 * C_big) * η_rem ≤ (2 * C_big) * (η / (4 * C_big)) :=
                mul_le_mul_of_nonneg_left hη_rem_le (by positivity)
            _ = η / 2 := by field_simp [ne_of_gt hC_pos]; ring
        calc C_big * (η_f * |ε| ^ 3) + (2 * C_big) * (η_rem * |ε| ^ 3)
            = (C_big * η_f + (2 * C_big) * η_rem) * |ε| ^ 3 := by ring
          _ ≤ (η / 2 + η / 2) * |ε| ^ 3 :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (abs_nonneg _) 3)
          _ = η * |ε| ^ 3 := by ring

end

end Papers.arxiv_2608_01420
