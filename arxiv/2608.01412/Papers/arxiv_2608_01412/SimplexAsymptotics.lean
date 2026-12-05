module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxi Ji, "Bridging Differential Privacy
   and Random Triangles", arXiv:2608.01412 (v1), https://arxiv.org/abs/2608.01412. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01412.NoiseConcentration

/-!
# High-Dimensional Simplex Collapse (Proposition 1, Part 2)

This module formalizes the deterministic asymptotic rate bounds and in-probability high-dimensional
collapse theorems for the simplex coordinates $(x_M, y_M, z_M)$ of random triangles induced by the
$M$-dimensional Gaussian differential privacy mechanism as $M \to \infty$:
$M x_M \xrightarrow{p} \Delta^2 / (2\sigma^2)$, $x_M = \Theta_p(1/M)$,
$y_M = \frac{1}{2} + O_p(1/M)$, $z_M = \frac{1}{2} + O_p(1/M)$, and
$(x_M, y_M, z_M) \xrightarrow{p} (0, \frac{1}{2}, \frac{1}{2})$.

## Main declarations

- `simplexCoords_asymptotic_bounds`: deterministic asymptotic rate bounds on $(x, y, z)$.
- `simplexCoords_high_dim_collapse`: in-probability collapse of $(x_M, y_M, z_M)$ to
  $(0, \frac{1}{2}, \frac{1}{2})$ with $x_M = \Theta_p(1/M)$ and $M x_M \xrightarrow{p}
  \Delta^2 / (2\sigma^2)$.

## Source correspondence

From `arXiv:2608.01412v1`:

- Proposition `\label{prop:phase_transition}` Part 2 (`sections/3_tasks_t1.tex`) and Appendix
  `\label{app:proof-phase_transition}` (`sections/appendix.tex`): `simplexCoords_asymptotic_bounds`,
  `simplexCoords_high_dim_collapse`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_01412

section SimplexCollapse

private lemma measure_le_of_subset_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E G : Set Ω} (hGm : MeasurableSet G) {η : ℝ} (hη : 0 < η)
    (hG : ENNReal.ofReal (1 - η) ≤ μ G) (hsub : G ⊆ Eᶜ) :
    μ E ≤ ENNReal.ofReal η := by
  have hcompl : μ Gᶜ ≤ ENNReal.ofReal η := by
    have h1 : μ G + μ Gᶜ = 1 := (measure_add_measure_compl hGm).trans measure_univ
    have hadd : ENNReal.ofReal (1 - η) + μ Gᶜ ≤ ENNReal.ofReal (1 - η) + ENNReal.ofReal η := by
      by_cases hη1 : 1 ≤ η
      · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_add, zero_add]
        exact ((measure_mono (Set.subset_univ _)).trans measure_univ.le).trans
          (ENNReal.one_le_ofReal.mpr hη1)
      · push Not at hη1
        rw [← ENNReal.ofReal_add (by linarith) hη.le, sub_add_cancel, ENNReal.ofReal_one, ← h1]
        exact add_le_add_left hG (μ Gᶜ)
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hadd
  have hE : E ⊆ Gᶜ := fun x hx hGx ↦ hsub hGx hx
  exact (measure_mono hE).trans hcompl

private lemma tendsto_zero_of_eventually_le_ofReal {p : ℕ → ℝ≥0∞}
    (h : ∀ {η : ℝ}, 0 < η → ∀ᶠ M in Filter.atTop, p M ≤ ENNReal.ofReal η) :
    Filter.Tendsto p Filter.atTop (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases htop : δ = ⊤
  · subst htop
    exact Filter.Eventually.of_forall fun _ ↦ le_top
  · have hη : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
    filter_upwards [h hη] with M hM
    rwa [ENNReal.ofReal_toReal htop] at hM

private lemma div_sqrt_mul_self {x : ℝ} (hx : 0 < x) (C : ℝ) :
    C / Real.sqrt x * x = C * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  calc
    C / Real.sqrt x * x = C / Real.sqrt x * (Real.sqrt x * Real.sqrt x) := by
      rw [Real.mul_self_sqrt hx.le]
    _ = C * Real.sqrt x := by rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']

private lemma eventually_noise_dom_bound {σ Δ B C : ℝ} (hσ : 0 < σ) :
    ∀ᶠ M : ℕ in Filter.atTop,
      2 ≤ M ∧ (σ ^ 2 / 2) * (M : ℝ) ≤ σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ σ ^ 2 - σ ^ 2 / (M : ℝ) - C / Real.sqrt M - Δ * B / (M : ℝ))
      Filter.atTop (nhds (σ ^ 2 - 0 - 0 - 0)) :=
    (((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).sub
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero, sub_zero, sub_zero] at hlim
  filter_upwards [Filter.eventually_ge_atTop 2, hlim.eventually (Ioi_mem_nhds (half_lt_self hσ2))]
    with M hM2 hgt
  refine ⟨hM2, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
    linarith
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hgt.le hM_pos.le
  calc
    (σ ^ 2 / 2) * (M : ℝ)
        ≤ (σ ^ 2 - σ ^ 2 / (M : ℝ) - C / Real.sqrt M - Δ * B / (M : ℝ)) * (M : ℝ) := hmul
    _ = σ ^ 2 * (M : ℝ) - σ ^ 2 / (M : ℝ) * (M : ℝ) -
          C / Real.sqrt M * (M : ℝ) - Δ * B / (M : ℝ) * (M : ℝ) := by ring
    _ = σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B := by
          rw [div_mul_cancel₀ _ hM_ne, div_sqrt_mul_self hM_pos C, div_mul_cancel₀ _ hM_ne]
          ring

/-- Deterministic rate bounds for the simplex coordinates $(x, y, z)$ when $|n_\parallel| \le B$,
$c_1 M \le \|\mathbf{n}_\perp\|_2^2 \le c_2 M$, and $2\Delta B < c_1 M$. -/
theorem simplexCoords_asymptotic_bounds {M : ℕ} {v n : EuclideanSpace ℝ (Fin M)}
    {Δ B c₁ c₂ : ℝ} (hΔ : 0 < Δ) (hB : 0 ≤ B) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hv_norm : ‖v‖ = Δ) (ha : |noiseParallel v n| ≤ B)
    (hr₁ : c₁ * (M : ℝ) ≤ noiseOrthNormSq v n) (hr₂ : noiseOrthNormSq v n ≤ c₂ * (M : ℝ))
    (hdom : 2 * Δ * B < c₁ * (M : ℝ)) :
    Δ ^ 2 / (2 * (B ^ 2 + Δ * B + Δ ^ 2 + c₂ * (M : ℝ))) ≤ (simplexCoords v n).1 ∧
    (simplexCoords v n).1 ≤ Δ ^ 2 / (2 * (c₁ * (M : ℝ) - Δ * B)) ∧
    |(simplexCoords v n).2.1 - 1 / 2| ≤ Δ * (Δ + B) / (2 * (c₁ * (M : ℝ) - Δ * B)) ∧
    |(simplexCoords v n).2.2 - 1 / 2| ≤ Δ * B / (2 * (c₁ * (M : ℝ) - Δ * B)) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ hΔ.ne')
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hc₂M_nonneg : 0 ≤ c₂ * (M : ℝ) := mul_nonneg hc₂.le hM_nonneg
  set a := noiseParallel v n
  set r2 := noiseOrthNormSq v n
  set S := triangleFrobSq v n
  have ha_bounds : -B ≤ a ∧ a ≤ B := abs_le.mp ha
  have ha2 : a ^ 2 ≤ B ^ 2 := by nlinarith [ha_bounds.1, ha_bounds.2, hB]
  have hS_eq : S = 2 * (a ^ 2 + Δ * a + Δ ^ 2 + r2) := by
    simpa [S, a, r2, hv_norm] using triangleFrobSq_eq_decomp hv n
  have hS_low_pos : 0 < 2 * (c₁ * (M : ℝ) - Δ * B) := by nlinarith [mul_nonneg hΔ.le hB]
  have hS_low : 2 * (c₁ * (M : ℝ) - Δ * B) ≤ S := by
    rw [hS_eq]
    nlinarith [sq_nonneg a, ha_bounds.1, hr₁]
  have hS_high : S ≤ 2 * (B ^ 2 + Δ * B + Δ ^ 2 + c₂ * (M : ℝ)) := by
    rw [hS_eq]
    nlinarith [ha2, ha_bounds.2, hr₂, hc₂M_nonneg]
  have hS_pos : 0 < S := lt_of_lt_of_le hS_low_pos hS_low
  have hcoords : simplexCoords v n =
      (Δ ^ 2 / S, (a ^ 2 + r2) / S, ((a + Δ) ^ 2 + r2) / S) := by
    simpa [S, a, r2, hv_norm] using simplexCoords_eq_decomp hv n
  rw [hcoords]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_left (sq_nonneg Δ) hS_pos hS_high
  · exact div_le_div_of_nonneg_left (sq_nonneg Δ) hS_low_pos hS_low
  · have hy_sub : (a ^ 2 + r2) / S - 1 / 2 = -(Δ * (Δ + a)) / S := by
      have hS_ne : S ≠ 0 := hS_pos.ne'
      field_simp [hS_ne]
      rw [hS_eq]
      ring
    rw [hy_sub, abs_div, abs_neg, abs_of_pos hS_pos, abs_mul, abs_of_pos hΔ]
    have habs_add : |Δ + a| ≤ Δ + B := by
      calc
        |Δ + a| ≤ |Δ| + |a| := abs_add_le Δ a
        _ ≤ Δ + B := by rw [abs_of_pos hΔ]; linarith
    calc
      Δ * |Δ + a| / S ≤ Δ * (Δ + B) / S := by gcongr
      _ ≤ Δ * (Δ + B) / (2 * (c₁ * (M : ℝ) - Δ * B)) :=
        div_le_div_of_nonneg_left (by positivity) hS_low_pos hS_low
  · have hz_sub : ((a + Δ) ^ 2 + r2) / S - 1 / 2 = Δ * a / S := by
      have hS_ne : S ≠ 0 := hS_pos.ne'
      field_simp [hS_ne]
      rw [hS_eq]
      ring
    rw [hz_sub, abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos hΔ]
    calc
      Δ * |a| / S ≤ Δ * B / S := by gcongr
      _ ≤ Δ * B / (2 * (c₁ * (M : ℝ) - Δ * B)) :=
        div_le_div_of_nonneg_left (mul_nonneg hΔ.le hB) hS_low_pos hS_low

/-- **Proposition 1, Part 2 (High-dimensional simplex collapse)**: for fixed sensitivity
$\Delta > 0$, noise scale $\sigma > 0$, and sensitivity vectors $\bm{v}_M \in \mathbb{R}^M$ with
$\|\bm{v}_M\|_2 = \Delta$, as $M \to \infty$:
1. $M x_M \xrightarrow{p} \Delta^2 / (2\sigma^2)$ and $x_M = \Theta_p(1/M)$;
2. $y_M = \frac{1}{2} + O_p(1/M)$ and $y_M \xrightarrow{p} \frac{1}{2}$;
3. $z_M = \frac{1}{2} + O_p(1/M)$ and $z_M \xrightarrow{p} \frac{1}{2}$;
4. $(x_M, y_M, z_M) \xrightarrow{p} (0, \frac{1}{2}, \frac{1}{2})$. -/
theorem simplexCoords_high_dim_collapse {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < σ)
    (v : (M : ℕ) → EuclideanSpace ℝ (Fin M)) (hv : ∀ M : ℕ, 2 ≤ M → ‖v M‖ = Δ) :
    let P := fun M : ℕ ↦
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin M)) ((σ ^ 2) • (1 : Matrix (Fin M) (Fin M) ℝ))
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |(M : ℝ) * (simplexCoords (v M) n).1 - Δ ^ 2 / (2 * σ ^ 2)|})
        Filter.atTop (nhds 0)) ∧
    (∀ {η : ℝ}, 0 < η → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤
        P M {n | c₁ / (M : ℝ) ≤ (simplexCoords (v M) n).1 ∧
          (simplexCoords (v M) n).1 ≤ c₂ / (M : ℝ)}) ∧
    (∀ {η : ℝ}, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤
        P M {n | |(simplexCoords (v M) n).2.1 - 1 / 2| ≤ C / (M : ℝ)}) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |(simplexCoords (v M) n).2.1 - 1 / 2|})
        Filter.atTop (nhds 0)) ∧
    (∀ {η : ℝ}, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤
        P M {n | |(simplexCoords (v M) n).2.2 - 1 / 2| ≤ C / (M : ℝ)}) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |(simplexCoords (v M) n).2.2 - 1 / 2|})
        Filter.atTop (nhds 0)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |(simplexCoords (v M) n).1| ∨
          ε ≤ |(simplexCoords (v M) n).2.1 - 1 / 2| ∨
          ε ≤ |(simplexCoords (v M) n).2.2 - 1 / 2|})
        Filter.atTop (nhds 0)) := by
  intro P
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h_env : ∀ {η : ℝ}, 0 < η → ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      ∀ᶠ M in Filter.atTop,
        ENNReal.ofReal (1 - η) ≤ P M {n |
          Δ ^ 2 / (2 * (B ^ 2 + Δ * B + Δ ^ 2 + σ ^ 2 * (M : ℝ) + C * Real.sqrt M)) ≤
            (simplexCoords (v M) n).1 ∧
          (simplexCoords (v M) n).1 ≤
            Δ ^ 2 / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B)) ∧
          |(simplexCoords (v M) n).2.1 - 1 / 2| ≤
            Δ * (Δ + B) / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B)) ∧
          |(simplexCoords (v M) n).2.2 - 1 / 2| ≤
            Δ * B / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B))} := by
    intro η hη
    obtain ⟨B, C, hB, hC, hgood⟩ := exists_highProb_noise_bounds hσ hη
    refine ⟨B, C, hB, hC, ?_⟩
    filter_upwards [eventually_noise_dom_bound (C := C) (Δ := Δ) (B := B) hσ]
      with M ⟨hM2, hdomM⟩
    have hv_norm : ‖v M‖ = Δ := hv M hM2
    have hv_ne : v M ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ hΔ.ne')
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
      linarith
    refine (hgood hM2 hv_ne).trans (measure_mono ?_)
    intro n ⟨ha, hr⟩
    have hr_bounds := abs_le.mp hr
    let c₁ := (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M) / (M : ℝ)
    let c₂ := (σ ^ 2 * ((M : ℝ) - 1) + C * Real.sqrt M) / (M : ℝ)
    have hc₁_pos : 0 < c₁ := by
      dsimp only [c₁]
      exact div_pos (by nlinarith [mul_nonneg hΔ.le hB.le]) hM_pos
    have hc₁₂ : c₁ ≤ c₂ := by
      dsimp only [c₁, c₂]
      exact div_le_div_of_nonneg_right (by linarith [mul_nonneg hC.le (Real.sqrt_nonneg M)])
        hM_pos.le
    have hc₁M : c₁ * (M : ℝ) = σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M :=
      div_mul_cancel₀ _ hM_pos.ne'
    have hc₂M : c₂ * (M : ℝ) = σ ^ 2 * ((M : ℝ) - 1) + C * Real.sqrt M :=
      div_mul_cancel₀ _ hM_pos.ne'
    have hdet := simplexCoords_asymptotic_bounds hΔ hB.le hc₁_pos hc₁₂ hv_norm ha
      (by linarith [hr_bounds.1]) (by linarith [hr_bounds.2])
      (by rw [hc₁M]; nlinarith [mul_nonneg hΔ.le hB.le])
    rw [hc₁M, hc₂M] at hdet
    refine ⟨?_, hdet.2.1, hdet.2.2.1, hdet.2.2.2⟩
    have hden_pos :
        0 < 2 * (B ^ 2 + Δ * B + Δ ^ 2 + (σ ^ 2 * ((M : ℝ) - 1) + C * Real.sqrt M)) := by
      nlinarith [mul_nonneg hΔ.le hB.le, mul_nonneg hC.le (Real.sqrt_nonneg M)]
    exact (div_le_div_of_nonneg_left (sq_nonneg Δ) hden_pos (by linarith)).trans hdet.1
  have hmeas_x :
      ∀ M : ℕ, Measurable fun n : EuclideanSpace ℝ (Fin M) ↦ (simplexCoords (v M) n).1 :=
    fun M ↦ by simp only [simplexCoords_def, triangleFrobSq_def]; fun_prop
  have hmeas_y :
      ∀ M : ℕ, Measurable fun n : EuclideanSpace ℝ (Fin M) ↦ (simplexCoords (v M) n).2.1 :=
    fun M ↦ by simp only [simplexCoords_def, triangleFrobSq_def]; fun_prop
  have hmeas_z :
      ∀ M : ℕ, Measurable fun n : EuclideanSpace ℝ (Fin M) ↦ (simplexCoords (v M) n).2.2 :=
    fun M ↦ by simp only [simplexCoords_def, triangleFrobSq_def]; fun_prop
  have h_mx : ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |(M : ℝ) * (simplexCoords (v M) n).1 - Δ ^ 2 / (2 * σ ^ 2)|})
        Filter.atTop (nhds 0) := by
    intro ε hε
    refine tendsto_zero_of_eventually_le_ofReal fun {η} hη ↦ ?_
    obtain ⟨B, C, hB, hC, hev⟩ := h_env hη
    have hlow_lim : Filter.Tendsto
        (fun M : ℕ ↦ (M : ℝ) *
          (Δ ^ 2 / (2 * (B ^ 2 + Δ * B + Δ ^ 2 + σ ^ 2 * (M : ℝ) + C * Real.sqrt M))))
        Filter.atTop (nhds (Δ ^ 2 / (2 * σ ^ 2))) := by
      have hden_lim : Filter.Tendsto
          (fun M : ℕ ↦ 2 * ((B ^ 2 + Δ * B + Δ ^ 2) / (M : ℝ) + σ ^ 2 + C / Real.sqrt M))
          Filter.atTop (nhds (2 * (0 + σ ^ 2 + 0))) :=
        tendsto_const_nhds.mul
          (((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds).add
            (tendsto_const_nhds.div_atTop
              (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
      rw [zero_add, add_zero] at hden_lim
      have hquot := (tendsto_const_nhds (x := Δ ^ 2)).div hden_lim (by positivity : 2 * σ ^ 2 ≠ 0)
      refine hquot.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      calc
        Δ ^ 2 / (2 * ((B ^ 2 + Δ * B + Δ ^ 2) / (M : ℝ) + σ ^ 2 + C / Real.sqrt M))
            = (Δ ^ 2 * (M : ℝ)) /
                (2 * ((B ^ 2 + Δ * B + Δ ^ 2) / (M : ℝ) * (M : ℝ) + σ ^ 2 * (M : ℝ) +
                  C / Real.sqrt M * (M : ℝ))) := by
              field_simp [hM_ne]
        _ = (M : ℝ) *
              (Δ ^ 2 / (2 * (B ^ 2 + Δ * B + Δ ^ 2 + σ ^ 2 * (M : ℝ) + C * Real.sqrt M))) := by
              rw [div_mul_cancel₀ _ hM_ne, div_sqrt_mul_self hM_pos C]
              ring
    have hhigh_lim : Filter.Tendsto
        (fun M : ℕ ↦ (M : ℝ) *
          (Δ ^ 2 / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B))))
        Filter.atTop (nhds (Δ ^ 2 / (2 * σ ^ 2))) := by
      have hden_lim : Filter.Tendsto
          (fun M : ℕ ↦ 2 * (σ ^ 2 - σ ^ 2 / (M : ℝ) - C / Real.sqrt M - Δ * B / (M : ℝ)))
          Filter.atTop (nhds (2 * (σ ^ 2 - 0 - 0 - 0))) :=
        tendsto_const_nhds.mul
          ((((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).sub
            (tendsto_const_nhds.div_atTop
              (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))).sub
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      rw [sub_zero, sub_zero, sub_zero] at hden_lim
      have hquot := (tendsto_const_nhds (x := Δ ^ 2)).div hden_lim (by positivity : 2 * σ ^ 2 ≠ 0)
      refine hquot.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      calc
        Δ ^ 2 / (2 * (σ ^ 2 - σ ^ 2 / (M : ℝ) - C / Real.sqrt M - Δ * B / (M : ℝ)))
            = (Δ ^ 2 * (M : ℝ)) /
                (2 * (σ ^ 2 * (M : ℝ) - σ ^ 2 / (M : ℝ) * (M : ℝ) -
                  C / Real.sqrt M * (M : ℝ) - Δ * B / (M : ℝ) * (M : ℝ))) := by
              field_simp [hM_ne]
        _ = (M : ℝ) *
              (Δ ^ 2 / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B))) := by
              rw [div_mul_cancel₀ _ hM_ne, div_sqrt_mul_self hM_pos C, div_mul_cancel₀ _ hM_ne]
              ring
    filter_upwards [hev,
      hlow_lim.eventually (Ioo_mem_nhds (a := Δ ^ 2 / (2 * σ ^ 2) - ε)
        (b := Δ ^ 2 / (2 * σ ^ 2) + ε) (by linarith) (by linarith)),
      hhigh_lim.eventually (Ioo_mem_nhds (a := Δ ^ 2 / (2 * σ ^ 2) - ε)
        (b := Δ ^ 2 / (2 * σ ^ 2) + ε) (by linarith) (by linarith))]
      with M hprob hlow hhigh
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hGm : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
        Δ ^ 2 / (2 * (B ^ 2 + Δ * B + Δ ^ 2 + σ ^ 2 * (M : ℝ) + C * Real.sqrt M)) ≤
          (simplexCoords (v M) n).1 ∧
        (simplexCoords (v M) n).1 ≤
          Δ ^ 2 / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B)) ∧
        |(simplexCoords (v M) n).2.1 - 1 / 2| ≤
          Δ * (Δ + B) / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B)) ∧
        |(simplexCoords (v M) n).2.2 - 1 / 2| ≤
          Δ * B / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B))} := by
      have hm1 : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
          Δ ^ 2 / (2 * (B ^ 2 + Δ * B + Δ ^ 2 + σ ^ 2 * (M : ℝ) + C * Real.sqrt M)) ≤
            (simplexCoords (v M) n).1} :=
        measurableSet_le measurable_const (hmeas_x M)
      have hm2 : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
          (simplexCoords (v M) n).1 ≤
            Δ ^ 2 / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B))} :=
        measurableSet_le (hmeas_x M) measurable_const
      have hm3 : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
          |(simplexCoords (v M) n).2.1 - 1 / 2| ≤
            Δ * (Δ + B) / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B))} :=
        measurableSet_le
          (continuous_abs.measurable.comp ((hmeas_y M).sub measurable_const)) measurable_const
      have hm4 : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
          |(simplexCoords (v M) n).2.2 - 1 / 2| ≤
            Δ * B / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B))} :=
        measurableSet_le
          (continuous_abs.measurable.comp ((hmeas_z M).sub measurable_const)) measurable_const
      exact hm1.inter (hm2.inter (hm3.inter hm4))
    refine measure_le_of_subset_compl hGm hη hprob ?_
    intro n ⟨hx1, hx2, _, _⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [abs_lt]
    constructor
    · linarith [hlow.1, mul_le_mul_of_nonneg_left hx1 hM_nonneg]
    · linarith [hhigh.2, mul_le_mul_of_nonneg_left hx2 hM_nonneg]
  have h_x_theta : ∀ {η : ℝ}, 0 < η → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤
        P M {n | c₁ / (M : ℝ) ≤ (simplexCoords (v M) n).1 ∧
          (simplexCoords (v M) n).1 ≤ c₂ / (M : ℝ)} := by
    intro η hη
    obtain ⟨B, C, _, hC, hev⟩ := h_env hη
    refine ⟨Δ ^ 2 / (4 * σ ^ 2), Δ ^ 2 / σ ^ 2, by positivity, by positivity, ?_⟩
    have hlim1 : Filter.Tendsto
        (fun M : ℕ ↦ (B ^ 2 + Δ * B + Δ ^ 2) / (M : ℝ) + σ ^ 2 + C / Real.sqrt M)
        Filter.atTop (nhds (0 + σ ^ 2 + 0)) :=
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds).add
        (tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    rw [zero_add, add_zero] at hlim1
    filter_upwards [hev, eventually_noise_dom_bound (C := C) (Δ := Δ) (B := B) hσ,
      hlim1.eventually (Iio_mem_nhds (by linarith : σ ^ 2 < 2 * σ ^ 2))]
      with M hprob ⟨hM2, hb2⟩ hlt1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
      linarith
    have hb1 : B ^ 2 + Δ * B + Δ ^ 2 + σ ^ 2 * (M : ℝ) + C * Real.sqrt M ≤
        2 * σ ^ 2 * (M : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hlt1.le hM_pos.le
      calc
        B ^ 2 + Δ * B + Δ ^ 2 + σ ^ 2 * (M : ℝ) + C * Real.sqrt M
            = (B ^ 2 + Δ * B + Δ ^ 2) / (M : ℝ) * (M : ℝ) + σ ^ 2 * (M : ℝ) +
                C / Real.sqrt M * (M : ℝ) := by
              rw [div_mul_cancel₀ _ hM_pos.ne', div_sqrt_mul_self hM_pos C]
        _ = ((B ^ 2 + Δ * B + Δ ^ 2) / (M : ℝ) + σ ^ 2 + C / Real.sqrt M) * (M : ℝ) := by ring
        _ ≤ 2 * σ ^ 2 * (M : ℝ) := hmul
    have hden_pos : 0 < 2 * (B ^ 2 + Δ * B + Δ ^ 2 + σ ^ 2 * (M : ℝ) + C * Real.sqrt M) := by
      nlinarith [mul_nonneg hC.le (Real.sqrt_nonneg M)]
    refine hprob.trans (measure_mono ?_)
    intro n ⟨hx1, hx2, _, _⟩
    refine ⟨?_, ?_⟩
    · calc
        (Δ ^ 2 / (4 * σ ^ 2)) / (M : ℝ) = Δ ^ 2 / (2 * (2 * σ ^ 2 * (M : ℝ))) := by ring
        _ ≤ Δ ^ 2 / (2 * (B ^ 2 + Δ * B + Δ ^ 2 + σ ^ 2 * (M : ℝ) + C * Real.sqrt M)) :=
          div_le_div_of_nonneg_left (sq_nonneg Δ) hden_pos (by linarith)
        _ ≤ (simplexCoords (v M) n).1 := hx1
    · calc
        (simplexCoords (v M) n).1
            ≤ Δ ^ 2 / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C * Real.sqrt M - Δ * B)) := hx2
        _ ≤ Δ ^ 2 / (2 * ((σ ^ 2 / 2) * (M : ℝ))) :=
          div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity) (by linarith)
        _ = (Δ ^ 2 / σ ^ 2) / (M : ℝ) := by ring
  have h_yz_Op : ∀ {η : ℝ}, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤
        P M {n | |(simplexCoords (v M) n).2.1 - 1 / 2| ≤ C / (M : ℝ) ∧
          |(simplexCoords (v M) n).2.2 - 1 / 2| ≤ C / (M : ℝ)} := by
    intro η hη
    obtain ⟨B, C₀, hB, _, hev⟩ := h_env hη
    refine ⟨Δ * (Δ + B) / σ ^ 2, by positivity, ?_⟩
    filter_upwards [hev, eventually_noise_dom_bound (C := C₀) (Δ := Δ) (B := B) hσ]
      with M hprob ⟨hM2, hdomM⟩
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM2
      linarith
    have hden_nonneg : 0 ≤ 2 * (σ ^ 2 * ((M : ℝ) - 1) - C₀ * Real.sqrt M - Δ * B) := by
      linarith [mul_pos (half_pos hσ2) hM_pos]
    refine hprob.trans (measure_mono ?_)
    intro n ⟨_, _, hy, hz⟩
    refine ⟨?_, ?_⟩
    · calc
        |(simplexCoords (v M) n).2.1 - 1 / 2|
            ≤ Δ * (Δ + B) / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C₀ * Real.sqrt M - Δ * B)) := hy
        _ ≤ Δ * (Δ + B) / (2 * ((σ ^ 2 / 2) * (M : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = (Δ * (Δ + B) / σ ^ 2) / (M : ℝ) := by ring
    · calc
        |(simplexCoords (v M) n).2.2 - 1 / 2|
            ≤ Δ * B / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C₀ * Real.sqrt M - Δ * B)) := hz
        _ ≤ Δ * (Δ + B) / (2 * (σ ^ 2 * ((M : ℝ) - 1) - C₀ * Real.sqrt M - Δ * B)) :=
          div_le_div_of_nonneg_right (by nlinarith) hden_nonneg
        _ ≤ Δ * (Δ + B) / (2 * ((σ ^ 2 / 2) * (M : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = (Δ * (Δ + B) / σ ^ 2) / (M : ℝ) := by ring
  have h_y_Op : ∀ {η : ℝ}, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤
        P M {n | |(simplexCoords (v M) n).2.1 - 1 / 2| ≤ C / (M : ℝ)} := by
    intro η hη
    obtain ⟨C, hC, hev⟩ := h_yz_Op hη
    exact ⟨C, hC, hev.mono fun M hM ↦ hM.trans (measure_mono fun _ hn ↦ hn.1)⟩
  have h_z_Op : ∀ {η : ℝ}, 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ M in Filter.atTop, ENNReal.ofReal (1 - η) ≤
        P M {n | |(simplexCoords (v M) n).2.2 - 1 / 2| ≤ C / (M : ℝ)} := by
    intro η hη
    obtain ⟨C, hC, hev⟩ := h_yz_Op hη
    exact ⟨C, hC, hev.mono fun M hM ↦ hM.trans (measure_mono fun _ hn ↦ hn.2)⟩
  have h_y_lim : ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |(simplexCoords (v M) n).2.1 - 1 / 2|})
        Filter.atTop (nhds 0) := by
    intro ε hε
    refine tendsto_zero_of_eventually_le_ofReal fun {η} hη ↦ ?_
    obtain ⟨C, hC, hev⟩ := h_y_Op hη
    have hC_lim : Filter.Tendsto (fun M : ℕ ↦ C / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hev, hC_lim.eventually (Iio_mem_nhds hε)] with M hprob hlt
    have hGm : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
        |(simplexCoords (v M) n).2.1 - 1 / 2| ≤ C / (M : ℝ)} :=
      measurableSet_le (continuous_abs.measurable.comp ((hmeas_y M).sub measurable_const))
        measurable_const
    refine measure_le_of_subset_compl hGm hη hprob fun _ hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn ⊢
    linarith
  have h_z_lim : ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |(simplexCoords (v M) n).2.2 - 1 / 2|})
        Filter.atTop (nhds 0) := by
    intro ε hε
    refine tendsto_zero_of_eventually_le_ofReal fun {η} hη ↦ ?_
    obtain ⟨C, hC, hev⟩ := h_z_Op hη
    have hC_lim : Filter.Tendsto (fun M : ℕ ↦ C / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hev, hC_lim.eventually (Iio_mem_nhds hε)] with M hprob hlt
    have hGm : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
        |(simplexCoords (v M) n).2.2 - 1 / 2| ≤ C / (M : ℝ)} :=
      measurableSet_le (continuous_abs.measurable.comp ((hmeas_z M).sub measurable_const))
        measurable_const
    refine measure_le_of_subset_compl hGm hη hprob fun _ hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn ⊢
    linarith
  have h_x_lim : ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun M ↦ P M {n | ε ≤ |(simplexCoords (v M) n).1|})
        Filter.atTop (nhds 0) := by
    intro ε hε
    refine tendsto_zero_of_eventually_le_ofReal fun {η} hη ↦ ?_
    obtain ⟨c₁, c₂, _, hc₂, hev⟩ := h_x_theta hη
    have hc₂_lim : Filter.Tendsto (fun M : ℕ ↦ c₂ / (M : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hev, Filter.eventually_ge_atTop 2, hc₂_lim.eventually (Iio_mem_nhds hε)]
      with M hprob hM2 hlt
    have hv_norm : ‖v M‖ = Δ := hv M hM2
    have hv_ne : v M ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ hΔ.ne')
    have hGm : MeasurableSet {n : EuclideanSpace ℝ (Fin M) |
        c₁ / (M : ℝ) ≤ (simplexCoords (v M) n).1 ∧
          (simplexCoords (v M) n).1 ≤ c₂ / (M : ℝ)} :=
      (measurableSet_le measurable_const (hmeas_x M)).inter
        (measurableSet_le (hmeas_x M) measurable_const)
    refine measure_le_of_subset_compl hGm hη hprob fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn ⊢
    have hx_nonneg : 0 ≤ (simplexCoords (v M) n).1 := by
      rw [simplexCoords_def]
      exact div_nonneg (sq_nonneg _) (triangleFrobSq_pos_of_ne_zero hv_ne n).le
    rw [abs_of_nonneg hx_nonneg]
    linarith [hn.2]
  refine ⟨h_mx, h_x_theta, h_y_Op, h_y_lim, h_z_Op, h_z_lim, ?_⟩
  intro ε hε
  have hsum : Filter.Tendsto
      (fun M ↦ P M {n | ε ≤ |(simplexCoords (v M) n).1|} +
        P M {n | ε ≤ |(simplexCoords (v M) n).2.1 - 1 / 2|} +
        P M {n | ε ≤ |(simplexCoords (v M) n).2.2 - 1 / 2|})
      Filter.atTop (nhds (0 + 0 + 0)) :=
    ((h_x_lim hε).add (h_y_lim hε)).add (h_z_lim hε)
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le) ?_
  intro M
  calc
    P M {n | ε ≤ |(simplexCoords (v M) n).1| ∨
        ε ≤ |(simplexCoords (v M) n).2.1 - 1 / 2| ∨
        ε ≤ |(simplexCoords (v M) n).2.2 - 1 / 2|}
        = P M ({n | ε ≤ |(simplexCoords (v M) n).1|} ∪
            ({n | ε ≤ |(simplexCoords (v M) n).2.1 - 1 / 2|} ∪
              {n | ε ≤ |(simplexCoords (v M) n).2.2 - 1 / 2|})) := by
          congr 1
    _ ≤ P M {n | ε ≤ |(simplexCoords (v M) n).1|} +
          P M ({n | ε ≤ |(simplexCoords (v M) n).2.1 - 1 / 2|} ∪
            {n | ε ≤ |(simplexCoords (v M) n).2.2 - 1 / 2|}) := measure_union_le _ _
    _ ≤ P M {n | ε ≤ |(simplexCoords (v M) n).1|} +
          (P M {n | ε ≤ |(simplexCoords (v M) n).2.1 - 1 / 2|} +
            P M {n | ε ≤ |(simplexCoords (v M) n).2.2 - 1 / 2|}) := by
          gcongr
          exact measure_union_le _ _
    _ = P M {n | ε ≤ |(simplexCoords (v M) n).1|} +
          P M {n | ε ≤ |(simplexCoords (v M) n).2.1 - 1 / 2|} +
          P M {n | ε ≤ |(simplexCoords (v M) n).2.2 - 1 / 2|} := (add_assoc _ _ _).symm

end SimplexCollapse

end Papers.arxiv_2608_01412
