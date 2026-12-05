module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyin Wang, "Primitive inhomogeneous
   approximation for fixed non-singular frequencies", arXiv:2606.04371,
   https://arxiv.org/abs/2606.04371. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04371.Basic

import PaperLib.Probability.Independence.BorelCantelli

/-!
# Separation, Cube Packing, and Second-Moment Borel–Cantelli Lemma

This module formalizes the preliminary separation, cube-packing, and second-moment
Borel–Cantelli estimates for Xueyin Wang's paper *"Primitive inhomogeneous approximation for fixed
non-singular frequencies"* (`arXiv:2606.04371`, `arXiv math.DS (2026)`).

## Main declarations

- **Good-scale separation**: `isSeparated_torusMk_of_isGoodScaleSequence`,
  `isSeparated_fractVec_torusInfNorm`, `isSeparated_fractVec_of_isGoodScaleSequence`.
- **Cube-packing bounds**: `packingConst`, `packingConst_def`, `one_le_packingConst`,
  `packingConst_pos`, `card_le_packingConst_of_torusMk_mem_image_pi_Icc`,
  `card_le_packingConst_of_fractVec_mem_pi_Icc`, `card_filter_torusMk_mem_image_pi_Icc_le`,
  `card_filter_torusMk_mem_image_pi_Ico_le`, `card_filter_torusMk_mem_closedBall_le`,
  `card_filter_fractVec_mem_pi_Icc_le`, `card_filter_fractVec_mem_pi_Ico_le`,
  `card_filter_fractVec_mem_pi_Ico_le_of_le`, `card_filter_fractVec_mem_pi_Ioo_le`,
  `card_filter_fractVec_mem_closedBall_le`, `card_filter_fractVec_mem_ball_le`,
  `exists_packingConst_bound`.
- **Second-moment Borel–Cantelli**: `tendsto_tailSum_div_of_tendsto_atTop`,
  `tailPairSum_sub_le`, `tendsto_tailPairSum_div_sq_of_secondMoment`,
  `measure_iUnion_ge_eq_one_of_secondMoment`, `measure_limsup_eq_one_of_secondMoment`,
  `measureReal_limsup_eq_one_of_secondMoment`, `measure_limsup_eq_one_of_secondMoment_range`,
  `measureReal_limsup_eq_one_of_secondMoment_range`,
  `measure_limsup_eq_one_of_secondMoment_limsup_le`.

## Source correspondence

- Section 2 (Preliminaries): separation along good scale sequences and cube-packing upper bounds;
  statement of the second-moment Borel–Cantelli lemma on probability spaces.
- Appendix B: direct Cauchy–Schwarz proof of the second-moment Borel–Cantelli lemma via tail
  truncations on index intervals `[K, L]`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_04371

open Filter MeasureTheory

/-! ### Good-scale separation and axis-parallel cube packing -/

section Packing

/-- Along any good scale sequence, the torus orbit points `torusMk (n • α)` for `1 ≤ n ≤ N j`
are `c₀ * (N j) ^ (-1 / d)`-separated in `UnitAddTorus (Fin d)`. -/
theorem isSeparated_torusMk_of_isGoodScaleSequence {d : ℕ} {α : Fin d → ℝ} {c₀ : ℝ}
    {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ) :
    IsSeparated (c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) (Set.Icc 1 (N j))
      fun n : ℕ ↦ UnitAddTorus.torusMk ((n : ℝ) • α) := by
  intro n₁ hn₁ n₂ hn₂ hne
  obtain ⟨h1_one, h1_N⟩ := hn₁
  obtain ⟨h2_one, h2_N⟩ := hn₂
  rw [← torusInfNorm_sub_eq_dist_torusMk]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : (n₂ : ℝ) • α - (n₁ : ℝ) • α = ((n₂ - n₁ : ℕ) : ℝ) • α := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sub hlt.le]
      ring
    rw [torusInfNorm_sub_comm, hdiff]
    exact hG.le_torusInfNorm (by omega) (by omega)
  · have hdiff : (n₁ : ℝ) • α - (n₂ : ℝ) • α = ((n₁ - n₂ : ℕ) : ℝ) • α := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sub hgt.le]
      ring
    rw [hdiff]
    exact hG.le_torusInfNorm (by omega) (by omega)

/-- Torus-norm separation of fractional-part vectors `fractVec (n • α)` for distinct
`1 ≤ n₁, n₂ ≤ N j` along a good scale sequence. -/
theorem isSeparated_fractVec_torusInfNorm {d : ℕ} {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ}
    (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ) {n₁ n₂ : ℕ}
    (hn₁1 : 1 ≤ n₁) (hn₁N : n₁ ≤ N j) (hn₂1 : 1 ≤ n₂) (hn₂N : n₂ ≤ N j) (hne : n₁ ≠ n₂) :
    c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤
      torusInfNorm (fractVec ((n₁ : ℝ) • α) - fractVec ((n₂ : ℝ) • α)) := by
  rw [torusInfNorm_fractVec_sub_fractVec, torusInfNorm_sub_eq_dist_torusMk]
  exact isSeparated_torusMk_of_isGoodScaleSequence hG j ⟨hn₁1, hn₁N⟩ ⟨hn₂1, hn₂N⟩ hne

/-- In `Fin d → ℝ` with the `L∞` metric, the fractional-part orbit points `fractVec (n • α)` for
`1 ≤ n ≤ N j` are `c₀ * (N j) ^ (-1 / d)`-separated along any good scale sequence. -/
theorem isSeparated_fractVec_of_isGoodScaleSequence {d : ℕ} {α : Fin d → ℝ} {c₀ : ℝ}
    {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ) :
    IsSeparated (c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) (Set.Icc 1 (N j))
      fun n : ℕ ↦ fractVec ((n : ℝ) • α) := by
  intro n₁ hn₁ n₂ hn₂ hne
  calc
    c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
      ≤ torusInfNorm (fractVec ((n₁ : ℝ) • α) - fractVec ((n₂ : ℝ) • α)) :=
        isSeparated_fractVec_torusInfNorm hG j hn₁.1 hn₁.2 hn₂.1 hn₂.2 hne
    _ ≤ ‖fractVec ((n₁ : ℝ) • α) - fractVec ((n₂ : ℝ) • α)‖ := torusInfNorm_le_norm _
    _ = dist (fractVec ((n₁ : ℝ) • α)) (fractVec ((n₂ : ℝ) • α)) := (dist_eq_norm _ _).symm

/-- Explicit cube-packing constant `2 ^ d * max 1 (c₀ ^ d)⁻¹` depending only on `d` and `c₀`. -/
def packingConst (d : ℕ) (c₀ : ℝ) : ℝ :=
  (2 : ℝ) ^ d * max 1 ((c₀ ^ d)⁻¹)

/-- Unfolding lemma for `packingConst`. -/
lemma packingConst_def (d : ℕ) (c₀ : ℝ) :
    packingConst d c₀ = (2 : ℝ) ^ d * max 1 ((c₀ ^ d)⁻¹) :=
  rfl

/-- `packingConst d c₀` is always at least `1`. -/
lemma one_le_packingConst (d : ℕ) (c₀ : ℝ) : 1 ≤ packingConst d c₀ := by
  rw [packingConst_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left _ _)

/-- `packingConst d c₀` is strictly positive. -/
lemma packingConst_pos (d : ℕ) (c₀ : ℝ) : 0 < packingConst d c₀ :=
  zero_lt_one.trans_le (one_le_packingConst d c₀)

private lemma one_add_pow_le_two_pow_mul {d : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ d ≤ (2 : ℝ) ^ d * (1 + t ^ d) := by
  rcases le_total t 1 with ht1 | ht1
  · calc
      (1 + t) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = (2 : ℝ) ^ d * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ d * (1 + t ^ d) :=
        mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ht d]) (by positivity)
  · calc
      (1 + t) ^ d ≤ (2 * t) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
      _ = (2 : ℝ) ^ d * t ^ d := mul_pow 2 t d
      _ ≤ (2 : ℝ) ^ d * (1 + t ^ d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Packing bound for any finite set `s` of indices `1 ≤ n ≤ N j` whose torus projections
`torusMk (n • α)` lie in the torus image of a closed axis-parallel cube of side length `ρ`. -/
theorem card_le_packingConst_of_torusMk_mem_image_pi_Icc {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {s : Finset ℕ}
    (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N j ∧
      UnitAddTorus.torusMk ((n : ℝ) • α) ∈
        UnitAddTorus.torusMk '' (Set.univ.pi fun i ↦ Set.Icc (x i) (x i + ρ))) :
    (s.card : ℝ) ≤ packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  classical
  let Δ : ℝ := targetRadius d c₀ (N j)
  have hΔ_pos : 0 < Δ := targetRadius_pos hG.pos (hG.one_le j)
  let y : ℕ → Fin d → ℝ := fun n ↦
    if hn : n ∈ s then Classical.choose (hs n hn).2.2 else x
  have hy_mem : ∀ {n}, n ∈ s → y n ∈ Set.univ.pi fun i ↦ Set.Icc (x i) (x i + ρ) := by
    intro n hn
    dsimp [y]
    split_ifs
    exact (Classical.choose_spec (hs n hn).2.2).1
  have hy_mk : ∀ {n}, n ∈ s → UnitAddTorus.torusMk (y n) = UnitAddTorus.torusMk ((n : ℝ) • α) := by
    intro n hn
    dsimp [y]
    split_ifs
    exact (Classical.choose_spec (hs n hn).2.2).2
  let M : ℕ := ⌊ρ / Δ⌋₊ + 1
  let bucket : ℕ → (Fin d → ℕ) := fun n i ↦ ⌊(y n i - x i) / Δ⌋₊
  let box : Finset (Fin d → ℕ) := Fintype.piFinset fun _ ↦ Finset.range M
  have hmaps : ∀ n ∈ s, bucket n ∈ box := by
    intro n hn
    refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
    obtain ⟨hlo, hhi⟩ := hy_mem hn i (Set.mem_univ i)
    have hdiv_le : (y n i - x i) / Δ ≤ ρ / Δ :=
      div_le_div_of_nonneg_right (by linarith) hΔ_pos.le
    exact Nat.lt_succ_of_le (Nat.floor_mono hdiv_le)
  have hinj : Set.InjOn bucket (s : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hbeq
    rw [Finset.mem_coe] at hn₁ hn₂
    by_contra hne
    have hsep : Δ ≤ ‖y n₁ - y n₂‖ := by
      calc
        Δ = c₀ * (N j : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := rfl
        _ ≤ dist (UnitAddTorus.torusMk ((n₁ : ℝ) • α))
              (UnitAddTorus.torusMk ((n₂ : ℝ) • α)) :=
            isSeparated_torusMk_of_isGoodScaleSequence hG j
              ⟨(hs n₁ hn₁).1, (hs n₁ hn₁).2.1⟩ ⟨(hs n₂ hn₂).1, (hs n₂ hn₂).2.1⟩ hne
        _ = dist (UnitAddTorus.torusMk (y n₁)) (UnitAddTorus.torusMk (y n₂)) := by
            rw [hy_mk hn₁, hy_mk hn₂]
        _ = torusInfNorm (y n₁ - y n₂) := (torusInfNorm_sub_eq_dist_torusMk _ _).symm
        _ ≤ ‖y n₁ - y n₂‖ := torusInfNorm_le_norm _
    have hlt_norm : ‖y n₁ - y n₂‖ < Δ := by
      rw [← dist_eq_norm, dist_pi_lt_iff hΔ_pos]
      intro i
      obtain ⟨hlo₁, _⟩ := hy_mem hn₁ i (Set.mem_univ i)
      obtain ⟨hlo₂, _⟩ := hy_mem hn₂ i (Set.mem_univ i)
      have hdiv₁ : 0 ≤ (y n₁ i - x i) / Δ := div_nonneg (by linarith) hΔ_pos.le
      have hdiv₂ : 0 ≤ (y n₂ i - x i) / Δ := div_nonneg (by linarith) hΔ_pos.le
      have hk_eq : bucket n₁ i = bucket n₂ i := congr_fun hbeq i
      have hb₁_lo : (bucket n₁ i : ℝ) * Δ ≤ y n₁ i - x i :=
        (le_div_iff₀ hΔ_pos).mp (Nat.floor_le hdiv₁)
      have hb₁_hi : y n₁ i - x i < ((bucket n₁ i : ℝ) + 1) * Δ :=
        (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one _)
      have hb₂_lo : (bucket n₂ i : ℝ) * Δ ≤ y n₂ i - x i :=
        (le_div_iff₀ hΔ_pos).mp (Nat.floor_le hdiv₂)
      have hb₂_hi : y n₂ i - x i < ((bucket n₂ i : ℝ) + 1) * Δ :=
        (div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one _)
      rw [← hk_eq] at hb₂_lo hb₂_hi
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    linarith
  have hcard_nat : s.card ≤ M ^ d := by
    calc
      s.card ≤ box.card := Finset.card_le_card_of_injOn bucket hmaps hinj
      _ = M ^ d := by simp [box]
  have hcard_real : (s.card : ℝ) ≤ (1 + ρ / Δ) ^ d := by
    have hM_le : (M : ℝ) ≤ 1 + ρ / Δ := by
      dsimp [M]
      push_cast
      linarith [Nat.floor_le (div_nonneg hρ hΔ_pos.le)]
    calc
      (s.card : ℝ) ≤ ((M ^ d : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
      _ = (M : ℝ) ^ d := by push_cast; rfl
      _ ≤ (1 + ρ / Δ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le d
  have hpow_eq : (ρ / Δ) ^ d = (c₀ ^ d)⁻¹ * (ρ ^ d * (N j : ℝ)) := by
    have hNΔ : (N j : ℝ) * Δ ^ d = c₀ ^ d :=
      natCast_mul_targetRadius_pow hd c₀ (hG.one_le j)
    have hΔ_ne : Δ ≠ 0 := hΔ_pos.ne'
    have hc₀_ne : c₀ ≠ 0 := hG.pos.ne'
    rw [div_pow]
    field_simp [hΔ_ne, hc₀_ne]
    rw [← hNΔ]
    ring
  have hinner : 1 + (c₀ ^ d)⁻¹ * (ρ ^ d * (N j : ℝ)) ≤
      max 1 ((c₀ ^ d)⁻¹) * (1 + ρ ^ d * (N j : ℝ)) := by
    have hnonneg : 0 ≤ ρ ^ d * (N j : ℝ) := mul_nonneg (pow_nonneg hρ d) (Nat.cast_nonneg _)
    calc
      1 + (c₀ ^ d)⁻¹ * (ρ ^ d * (N j : ℝ))
        ≤ max 1 ((c₀ ^ d)⁻¹) * 1 + max 1 ((c₀ ^ d)⁻¹) * (ρ ^ d * (N j : ℝ)) :=
          add_le_add (by linarith [le_max_left (1 : ℝ) ((c₀ ^ d)⁻¹)])
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)
      _ = max 1 ((c₀ ^ d)⁻¹) * (1 + ρ ^ d * (N j : ℝ)) := by ring
  calc
    (s.card : ℝ) ≤ (1 + ρ / Δ) ^ d := hcard_real
    _ ≤ (2 : ℝ) ^ d * (1 + (ρ / Δ) ^ d) :=
      one_add_pow_le_two_pow_mul (div_nonneg hρ hΔ_pos.le)
    _ = (2 : ℝ) ^ d * (1 + (c₀ ^ d)⁻¹ * (ρ ^ d * (N j : ℝ))) := by rw [hpow_eq]
    _ ≤ (2 : ℝ) ^ d * (max 1 ((c₀ ^ d)⁻¹) * (1 + ρ ^ d * (N j : ℝ))) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
      rw [packingConst_def, mul_assoc]

/-- Packing bound for any finite set `s` of indices `1 ≤ n ≤ N j` whose fractional parts
`fractVec (n • α)` lie in a closed axis-parallel cube `∏ i, [x i, x i + ρ]` in `ℝ^d`. -/
theorem card_le_packingConst_of_fractVec_mem_pi_Icc {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {s : Finset ℕ}
    (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N j ∧
      fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun i ↦ Set.Icc (x i) (x i + ρ)) :
    (s.card : ℝ) ≤ packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  refine card_le_packingConst_of_torusMk_mem_image_pi_Icc hd hG j x hρ fun n hn ↦ ?_
  obtain ⟨hn1, hnN, hmem⟩ := hs n hn
  exact ⟨hn1, hnN, fractVec ((n : ℝ) • α), hmem, torusMk_fractVec _⟩

/-- Cube-packing bound on `UnitAddTorus (Fin d)` for the torus image of a closed axis-parallel
cube of side length `ρ`. -/
theorem card_filter_torusMk_mem_image_pi_Icc_le {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [DecidablePred fun n : ℕ ↦
      UnitAddTorus.torusMk ((n : ℝ) • α) ∈
        UnitAddTorus.torusMk '' (Set.univ.pi fun i ↦ Set.Icc (x i) (x i + ρ))] :
    (((Finset.Icc (1 : ℕ) (N j)).filter fun n : ℕ ↦
        UnitAddTorus.torusMk ((n : ℝ) • α) ∈
          UnitAddTorus.torusMk ''
            (Set.univ.pi fun i ↦ Set.Icc (x i) (x i + ρ))).card : ℝ) ≤
      packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  refine card_le_packingConst_of_torusMk_mem_image_pi_Icc hd hG j x hρ fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  exact ⟨hn.1.1, hn.1.2, hn.2⟩

/-- Cube-packing bound on `UnitAddTorus (Fin d)` for the torus image of a half-open
axis-parallel cube of side length `ρ`. -/
theorem card_filter_torusMk_mem_image_pi_Ico_le {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [DecidablePred fun n : ℕ ↦
      UnitAddTorus.torusMk ((n : ℝ) • α) ∈
        UnitAddTorus.torusMk '' (Set.univ.pi fun i ↦ Set.Ico (x i) (x i + ρ))] :
    (((Finset.Icc (1 : ℕ) (N j)).filter fun n : ℕ ↦
        UnitAddTorus.torusMk ((n : ℝ) • α) ∈
          UnitAddTorus.torusMk ''
            (Set.univ.pi fun i ↦ Set.Ico (x i) (x i + ρ))).card : ℝ) ≤
      packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  refine card_le_packingConst_of_torusMk_mem_image_pi_Icc hd hG j x hρ fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  obtain ⟨y, hy, hy_eq⟩ := hn.2
  exact ⟨hn.1.1, hn.1.2, y, fun i hi ↦ Set.Ico_subset_Icc_self (hy i hi), hy_eq⟩

/-- Cube-packing bound on `UnitAddTorus (Fin d)` for any closed `L∞`-ball
`Metric.closedBall z (ρ / 2)` of side length `ρ`. -/
theorem card_filter_torusMk_mem_closedBall_le {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (z : UnitAddTorus (Fin d)) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [DecidablePred fun n : ℕ ↦
      UnitAddTorus.torusMk ((n : ℝ) • α) ∈ Metric.closedBall z (ρ / 2)] :
    (((Finset.Icc (1 : ℕ) (N j)).filter fun n : ℕ ↦
        UnitAddTorus.torusMk ((n : ℝ) • α) ∈ Metric.closedBall z (ρ / 2)).card : ℝ) ≤
      packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_torusMk z
  refine card_le_packingConst_of_torusMk_mem_image_pi_Icc hd hG j (fun i ↦ x i - ρ / 2) hρ
    fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc, Metric.mem_closedBall,
    ← torusInfNorm_sub_eq_dist_torusMk] at hn
  obtain ⟨k, hk⟩ := exists_torusInfNorm_eq (((n : ℝ) • α) - x)
  have hnorm : ‖((n : ℝ) • α) - x - fun i ↦ (k i : ℝ)‖ ≤ ρ / 2 := hk ▸ hn.2
  refine ⟨hn.1.1, hn.1.2, ((n : ℝ) • α) - fun i ↦ (k i : ℝ), fun i _ ↦ ?_, ?_⟩
  · have hi := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ρ / 2)).mp hnorm i
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, abs_le] at hi
    dsimp only [Pi.sub_apply]
    exact ⟨by linarith, by linarith⟩
  · have hsub : ((n : ℝ) • α) - (fun i ↦ (k i : ℝ)) = ((n : ℝ) • α) + fun i ↦ ((-k) i : ℝ) := by
      ext i
      simp [sub_eq_add_neg]
    rw [hsub, UnitAddTorus.torusMk_add_intCast]

/-- Cube-packing bound in `ℝ^d` for fractional-part orbit points `{nα}` in a closed axis-parallel
cube `∏ i, [x i, x i + ρ]`. -/
theorem card_filter_fractVec_mem_pi_Icc_le {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [DecidablePred fun n : ℕ ↦
      fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun i ↦ Set.Icc (x i) (x i + ρ)] :
    (((Finset.Icc (1 : ℕ) (N j)).filter fun n : ℕ ↦
        fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun i ↦ Set.Icc (x i) (x i + ρ)).card : ℝ) ≤
      packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  refine card_le_packingConst_of_fractVec_mem_pi_Icc hd hG j x hρ fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  exact ⟨hn.1.1, hn.1.2, hn.2⟩

/-- Cube-packing bound in `ℝ^d` for fractional-part orbit points `{nα}` in a half-open
axis-parallel cube `∏ i, [x i, x i + ρ)`. -/
theorem card_filter_fractVec_mem_pi_Ico_le {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [DecidablePred fun n : ℕ ↦
      fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + ρ)] :
    (((Finset.Icc (1 : ℕ) (N j)).filter fun n : ℕ ↦
        fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + ρ)).card : ℝ) ≤
      packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  refine card_le_packingConst_of_fractVec_mem_pi_Icc hd hG j x hρ fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  exact ⟨hn.1.1, hn.1.2, fun i hi ↦ Set.Ico_subset_Icc_self (hn.2 i hi)⟩

/-- Cube-packing bound in `ℝ^d` over any sub-interval `1 ≤ n ≤ M ≤ N j` for fractional-part orbit
points `{nα}` in a half-open axis-parallel cube `∏ i, [x i, x i + ρ)`. -/
theorem card_filter_fractVec_mem_pi_Ico_le_of_le {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    {M : ℕ} (hMN : M ≤ N j) (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [DecidablePred fun n : ℕ ↦
      fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + ρ)] :
    (((Finset.Icc (1 : ℕ) M).filter fun n : ℕ ↦
        fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun i ↦ Set.Ico (x i) (x i + ρ)).card : ℝ) ≤
      packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  refine card_le_packingConst_of_fractVec_mem_pi_Icc hd hG j x hρ fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  exact ⟨hn.1.1, hn.1.2.trans hMN, fun i hi ↦ Set.Ico_subset_Icc_self (hn.2 i hi)⟩

/-- Cube-packing bound in `ℝ^d` for fractional-part orbit points `{nα}` in an open axis-parallel
cube `∏ i, (x i, x i + ρ)`. -/
theorem card_filter_fractVec_mem_pi_Ioo_le {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [DecidablePred fun n : ℕ ↦
      fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun i ↦ Set.Ioo (x i) (x i + ρ)] :
    (((Finset.Icc (1 : ℕ) (N j)).filter fun n : ℕ ↦
        fractVec ((n : ℝ) • α) ∈ Set.univ.pi fun i ↦ Set.Ioo (x i) (x i + ρ)).card : ℝ) ≤
      packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  refine card_le_packingConst_of_fractVec_mem_pi_Icc hd hG j x hρ fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hn
  exact ⟨hn.1.1, hn.1.2, fun i hi ↦ Set.Ioo_subset_Icc_self (hn.2 i hi)⟩

/-- Cube-packing bound in `ℝ^d` for fractional-part orbit points `{nα}` in a closed `L∞`-ball
`Metric.closedBall x (ρ / 2)` of side length `ρ`. -/
theorem card_filter_fractVec_mem_closedBall_le {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [DecidablePred fun n : ℕ ↦ fractVec ((n : ℝ) • α) ∈ Metric.closedBall x (ρ / 2)] :
    (((Finset.Icc (1 : ℕ) (N j)).filter fun n : ℕ ↦
        fractVec ((n : ℝ) • α) ∈ Metric.closedBall x (ρ / 2)).card : ℝ) ≤
      packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  refine card_le_packingConst_of_fractVec_mem_pi_Icc hd hG j (fun i ↦ x i - ρ / 2) hρ
    fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc, Metric.mem_closedBall,
    dist_pi_le_iff (by positivity : 0 ≤ ρ / 2)] at hn
  refine ⟨hn.1.1, hn.1.2, fun i _ ↦ ?_⟩
  have hi := hn.2 i
  rw [Real.dist_eq, abs_le] at hi
  exact ⟨by linarith, by linarith⟩

/-- Cube-packing bound in `ℝ^d` for fractional-part orbit points `{nα}` in an open `L∞`-ball
`Metric.ball x (ρ / 2)` of side length `ρ`. -/
theorem card_filter_fractVec_mem_ball_le {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → ℝ} {c₀ : ℝ} {N : ℕ → ℕ} (hG : IsGoodScaleSequence d α c₀ N) (j : ℕ)
    (x : Fin d → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    [DecidablePred fun n : ℕ ↦ fractVec ((n : ℝ) • α) ∈ Metric.ball x (ρ / 2)] :
    (((Finset.Icc (1 : ℕ) (N j)).filter fun n : ℕ ↦
        fractVec ((n : ℝ) • α) ∈ Metric.ball x (ρ / 2)).card : ℝ) ≤
      packingConst d c₀ * (1 + ρ ^ d * (N j : ℝ)) := by
  refine card_le_packingConst_of_fractVec_mem_pi_Icc hd hG j (fun i ↦ x i - ρ / 2) hρ
    fun n hn ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc, Metric.mem_ball] at hn
  have hle : dist (fractVec ((n : ℝ) • α)) x ≤ ρ / 2 := hn.2.le
  rw [dist_pi_le_iff (by positivity : 0 ≤ ρ / 2)] at hle
  refine ⟨hn.1.1, hn.1.2, fun i _ ↦ ?_⟩
  have hi := hle i
  rw [Real.dist_eq, abs_le] at hi
  exact ⟨by linarith, by linarith⟩

/-- Existential cube-packing bound along a good scale sequence: there exists `C > 0` (depending
only on `d` and `c₀`) bounding the number of `1 ≤ n ≤ N j` landing in any torus cube of side `ρ`. -/
theorem exists_packingConst_bound (d : ℕ) (hd : 1 ≤ d) (c₀ : ℝ) :
    ∃ C > 0, ∀ (α : Fin d → ℝ) (N : ℕ → ℕ), IsGoodScaleSequence d α c₀ N →
      ∀ (j : ℕ) (x : Fin d → ℝ) (ρ : ℝ), 0 ≤ ρ →
        ∀ [DecidablePred fun n : ℕ ↦
            UnitAddTorus.torusMk ((n : ℝ) • α) ∈
              UnitAddTorus.torusMk '' (Set.univ.pi fun i ↦ Set.Icc (x i) (x i + ρ))],
        (((Finset.Icc (1 : ℕ) (N j)).filter fun n : ℕ ↦
            UnitAddTorus.torusMk ((n : ℝ) • α) ∈
              UnitAddTorus.torusMk ''
                (Set.univ.pi fun i ↦ Set.Icc (x i) (x i + ρ))).card : ℝ) ≤
          C * (1 + ρ ^ d * (N j : ℝ)) :=
  ⟨packingConst d c₀, packingConst_pos d c₀, fun _ _ hG j x _ hρ _ ↦
    card_filter_torusMk_mem_image_pi_Icc_le hd hG j x hρ⟩

end Packing

/-! ### Second-moment Borel–Cantelli lemma -/

section SecondMomentBorelCantelli

private lemma set_limsup_eq_iInter_ge_add_one {Ω : Type*} (F : ℕ → Set Ω) :
    Filter.limsup F Filter.atTop = ⋂ K : ℕ, ⋃ (ℓ : ℕ) (_ : K + 1 ≤ ℓ), F ℓ := by
  ext ω
  simp only [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop, Set.mem_iInter,
    Set.mem_iUnion, exists_prop]
  exact ⟨fun h K ↦ h (K + 1), fun h K ↦ let ⟨ℓ, hℓ, hmem⟩ := h K; ⟨ℓ, by omega, hmem⟩⟩

private lemma ico_succ_right (a b : ℕ) : Finset.Ico a (b + 1) = Finset.Icc a b := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

private lemma ico_zero_eq_range (b : ℕ) : Finset.Ico 0 b = Finset.range b := by
  ext x
  simp

private lemma sum_Icc_one_eq_sum_Ico_add_sum_Icc {f : ℕ → ℝ} {K L : ℕ}
    (hK : 1 ≤ K) (hKL : K ≤ L) :
    ∑ ℓ ∈ Finset.Ico 1 K, f ℓ + ∑ ℓ ∈ Finset.Icc K L, f ℓ =
      ∑ ℓ ∈ Finset.Icc 1 L, f ℓ := by
  simpa only [ico_succ_right] using
    Finset.sum_Ico_consecutive f hK (by omega : K ≤ L + 1)

/-- Tail-sum asymptotic equivalence `S_{K,L} / S_L → 1` when `S_L → ∞`. -/
theorem tendsto_tailSum_div_of_tendsto_atTop {f : ℕ → ℝ}
    (hS : Filter.Tendsto (fun L : ℕ ↦ ∑ ℓ ∈ Finset.Icc 1 L, f ℓ) Filter.atTop Filter.atTop)
    {K : ℕ} (hK : 1 ≤ K) :
    Filter.Tendsto
      (fun L : ℕ ↦ (∑ ℓ ∈ Finset.Icc K L, f ℓ) / (∑ ℓ ∈ Finset.Icc 1 L, f ℓ))
      Filter.atTop (nhds 1) := by
  let C : ℝ := ∑ ℓ ∈ Finset.Ico 1 K, f ℓ
  have hdiv : Filter.Tendsto (fun L : ℕ ↦ 1 - C / ∑ ℓ ∈ Finset.Icc 1 L, f ℓ)
      Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hS)
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop K, hS.eventually_gt_atTop 0] with L hKL hSL
  have hsplit := sum_Icc_one_eq_sum_Ico_add_sum_Icc (f := f) hK hKL
  have hSL_ne : ∑ ℓ ∈ Finset.Icc 1 L, f ℓ ≠ 0 := hSL.ne'
  rw [one_sub_div hSL_ne]
  congr 1
  dsimp [C]
  linarith

/-- Nonnegativity and upper bound `0 ≤ I_L - I_{K,L} ≤ 2 * K * S_L` on tail truncations of the
pair-correlation sum. -/
theorem tailPairSum_sub_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (F : ℕ → Set Ω) {K L : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) :
    0 ≤ (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)) -
        (∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Icc K L, μ.real (F a ∩ F ℓ)) ∧
      (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)) -
          (∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Icc K L, μ.real (F a ∩ F ℓ)) ≤
        2 * (K : ℝ) * ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ) := by
  have hsub : Finset.Icc K L ⊆ Finset.Icc 1 L := Finset.Icc_subset_Icc_left hK
  have hle_total :
      ∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Icc K L, μ.real (F a ∩ F ℓ) ≤
        ∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) :=
    (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ measureReal_nonneg).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have hsplit_outer :
      ∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) =
        ∑ a ∈ Finset.Ico 1 K, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) +
          ∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) :=
    (sum_Icc_one_eq_sum_Ico_add_sum_Icc hK hKL).symm
  have hsplit_inner :
      ∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) =
        ∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Ico 1 K, μ.real (F a ∩ F ℓ) +
          ∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Icc K L, μ.real (F a ∩ F ℓ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ (sum_Icc_one_eq_sum_Ico_add_sum_Icc hK hKL).symm
  have hrow_le : ∀ a,
      ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) ≤ ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ) :=
    fun a ↦ Finset.sum_le_sum fun ℓ _ ↦
      measureReal_mono Set.inter_subset_right (measure_ne_top μ _)
  have hcol_le : ∀ ℓ,
      ∑ a ∈ Finset.Icc K L, μ.real (F a ∩ F ℓ) ≤ ∑ a ∈ Finset.Icc 1 L, μ.real (F a) := by
    intro ℓ
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ measureReal_nonneg).trans ?_
    exact Finset.sum_le_sum fun a _ ↦
      measureReal_mono Set.inter_subset_left (measure_ne_top μ _)
  have h1 :
      ∑ a ∈ Finset.Ico 1 K, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) ≤
        (K : ℝ) * ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ) := by
    calc
      ∑ a ∈ Finset.Ico 1 K, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)
        ≤ ∑ _a ∈ Finset.Ico 1 K, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ) :=
          Finset.sum_le_sum fun a _ ↦ hrow_le a
      _ = ((Finset.Ico 1 K).card : ℝ) * ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ) := by
          have hcard : ((Finset.Ico 1 K).card : ℝ) ≤ (K : ℝ) := by
            rw [Nat.card_Ico]
            exact_mod_cast Nat.sub_le K 1
          exact mul_le_mul_of_nonneg_right hcard
            (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  have h2 :
      ∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Ico 1 K, μ.real (F a ∩ F ℓ) ≤
        (K : ℝ) * ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ) := by
    calc
      ∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Ico 1 K, μ.real (F a ∩ F ℓ)
        = ∑ ℓ ∈ Finset.Ico 1 K, ∑ a ∈ Finset.Icc K L, μ.real (F a ∩ F ℓ) := Finset.sum_comm
      _ ≤ ∑ _ℓ ∈ Finset.Ico 1 K, ∑ a ∈ Finset.Icc 1 L, μ.real (F a) :=
          Finset.sum_le_sum fun ℓ _ ↦ hcol_le ℓ
      _ = ((Finset.Ico 1 K).card : ℝ) * ∑ a ∈ Finset.Icc 1 L, μ.real (F a) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ) := by
          have hcard : ((Finset.Ico 1 K).card : ℝ) ≤ (K : ℝ) := by
            rw [Nat.card_Ico]
            exact_mod_cast Nat.sub_le K 1
          exact mul_le_mul_of_nonneg_right hcard
            (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  refine ⟨sub_nonneg.mpr hle_total, ?_⟩
  linarith

/-- Tail second-moment ratio convergence `I_{K,L} / S_{K,L} ^ 2 → 1` under the second-moment
Borel–Cantelli hypotheses. -/
theorem tendsto_tailPairSum_div_sq_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : ℕ → Set Ω}
    (hS : Filter.Tendsto (fun L : ℕ ↦ ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ))
      Filter.atTop Filter.atTop)
    (hI : Filter.Tendsto
      (fun L : ℕ ↦
        (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)) /
          (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)) ^ 2)
      Filter.atTop (nhds 1))
    {K : ℕ} (hK : 1 ≤ K) :
    Filter.Tendsto
      (fun L : ℕ ↦
        (∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Icc K L, μ.real (F a ∩ F ℓ)) /
          (∑ ℓ ∈ Finset.Icc K L, μ.real (F ℓ)) ^ 2)
      Filter.atTop (nhds 1) := by
  let S : ℕ → ℝ := fun L ↦ ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)
  let I : ℕ → ℝ := fun L ↦ ∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)
  let SK : ℕ → ℝ := fun L ↦ ∑ ℓ ∈ Finset.Icc K L, μ.real (F ℓ)
  let IK : ℕ → ℝ := fun L ↦ ∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Icc K L, μ.real (F a ∩ F ℓ)
  have hdiff_zero : Filter.Tendsto (fun L : ℕ ↦ (I L - IK L) / S L ^ 2)
      Filter.atTop (nhds 0) := by
    have htop : Filter.Tendsto (fun L : ℕ ↦ 2 * (K : ℝ) / S L) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hS
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop K] with L hKL
      exact div_nonneg (tailPairSum_sub_le μ F hK hKL).1 (sq_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop K, hS.eventually_gt_atTop 0] with L hKL hSL
      have hle := (tailPairSum_sub_le μ F hK hKL).2
      calc
        (I L - IK L) / S L ^ 2
          ≤ (2 * (K : ℝ) * S L) / S L ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg _)
        _ = 2 * (K : ℝ) / S L := by
          have hSL_ne : S L ≠ 0 := hSL.ne'
          field_simp [hSL_ne]
  have hIK_S : Filter.Tendsto (fun L : ℕ ↦ IK L / S L ^ 2) Filter.atTop (nhds 1) := by
    have hsub := hI.sub hdiff_zero
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards with L
    ring
  have hSK_S : Filter.Tendsto (fun L : ℕ ↦ SK L / S L) Filter.atTop (nhds 1) :=
    tendsto_tailSum_div_of_tendsto_atTop hS hK
  have hratio_raw : Filter.Tendsto (fun L : ℕ ↦ (IK L / S L ^ 2) / (SK L / S L) ^ 2)
      Filter.atTop (nhds (1 / 1 ^ 2)) :=
    hIK_S.div (hSK_S.pow 2) (by norm_num)
  have hratio : Filter.Tendsto (fun L : ℕ ↦ (IK L / S L ^ 2) / (SK L / S L) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa only [one_pow, div_one] using hratio_raw
  refine hratio.congr' ?_
  filter_upwards [hS.eventually_gt_atTop 0,
    hSK_S.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with L hSL hSKL
  have hSL_ne : S L ≠ 0 := hSL.ne'
  have hSKL_ne : SK L ≠ 0 := by
    intro h0
    have hlt : (1 / 2 : ℝ) < SK L / S L := hSKL
    rw [h0, zero_div] at hlt
    norm_num at hlt
  dsimp only [SK, IK, S] at hSL_ne hSKL_ne ⊢
  field_simp [hSL_ne, hSKL_ne]

/-- Every tail union `⋃ ℓ ≥ K, F ℓ` (`1 ≤ K`) has probability `1` under the second-moment
Borel–Cantelli hypotheses. -/
theorem measure_iUnion_ge_eq_one_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → Set Ω}
    (hF : ∀ ℓ, 1 ≤ ℓ → MeasurableSet (F ℓ))
    (hS : Filter.Tendsto (fun L : ℕ ↦ ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ))
      Filter.atTop Filter.atTop)
    (hI : Filter.Tendsto
      (fun L : ℕ ↦
        (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)) /
          (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)) ^ 2)
      Filter.atTop (nhds 1))
    {K : ℕ} (hK : 1 ≤ K) :
    μ (⋃ (ℓ : ℕ) (_ : K ≤ ℓ), F ℓ) = 1 := by
  let S : ℕ → ℝ := fun L ↦ ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)
  let SK : ℕ → ℝ := fun L ↦ ∑ ℓ ∈ Finset.Icc K L, μ.real (F ℓ)
  let IK : ℕ → ℝ := fun L ↦ ∑ a ∈ Finset.Icc K L, ∑ ℓ ∈ Finset.Icc K L, μ.real (F a ∩ F ℓ)
  have hSK_top : Filter.Tendsto SK Filter.atTop Filter.atTop := by
    have hSK_eq : ∀ᶠ L in Filter.atTop,
        SK L = S L - ∑ ℓ ∈ Finset.Ico 1 K, μ.real (F ℓ) := by
      filter_upwards [Filter.eventually_ge_atTop K] with L hKL
      linarith [sum_Icc_one_eq_sum_Ico_add_sum_Icc (f := fun ℓ ↦ μ.real (F ℓ)) hK hKL]
    exact (hS.atTop_add
      (tendsto_const_nhds (x := -∑ ℓ ∈ Finset.Ico 1 K, μ.real (F ℓ)))).congr'
      (hSK_eq.mono fun L hL ↦ by dsimp [SK, S] at hL ⊢; linarith)
  have hIK_ratio := tendsto_tailPairSum_div_sq_of_secondMoment hS hI hK
  have hinv_ratio : Filter.Tendsto (fun L : ℕ ↦ SK L ^ 2 / IK L) Filter.atTop (nhds 1) := by
    have hinv := hIK_ratio.inv₀ (by norm_num)
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards with L
    rw [inv_div]
  have hle_real : 1 ≤ μ.real (⋃ (ℓ : ℕ) (_ : K ≤ ℓ), F ℓ) := by
    refine le_of_tendsto hinv_ratio ?_
    filter_upwards [hSK_top.eventually_gt_atTop 0] with L hSK_pos
    have hCE := ProbabilityTheory.div_le_measureReal_biUnion_of_sum_pos μ (Finset.Icc K L) F
      (fun ℓ hℓ ↦ hF ℓ (hK.trans (Finset.mem_Icc.mp hℓ).1)) hSK_pos
    have hmono : μ.real (⋃ ℓ ∈ Finset.Icc K L, F ℓ) ≤
        μ.real (⋃ (ℓ : ℕ) (_ : K ≤ ℓ), F ℓ) :=
      measureReal_mono (Set.iUnion₂_subset fun ℓ hℓ ↦
        Set.subset_iUnion₂ (s := fun n (_ : K ≤ n) ↦ F n) ℓ (Finset.mem_Icc.mp hℓ).1)
        (measure_ne_top μ _)
    exact hCE.trans hmono
  have hreal_eq : μ.real (⋃ (ℓ : ℕ) (_ : K ≤ ℓ), F ℓ) = 1 :=
    le_antisymm measureReal_le_one hle_real
  rw [← ofReal_measureReal (h := measure_ne_top μ _), hreal_eq, ENNReal.ofReal_one]

/-- **Second-moment Borel–Cantelli lemma** (`ℝ≥0∞`-measure form): on a probability space
`(Ω, μ)`, if `F 1, F 2, ...` are measurable events such that `S_L = ∑_{ℓ=1}^L μ(F_ℓ) → ∞` and
`∑_{a,ℓ=1}^L μ(F_a ∩ F_ℓ) = (1 + o(1)) S_L ^ 2`, then `μ (limsup F atTop) = 1`. -/
theorem measure_limsup_eq_one_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → Set Ω}
    (hF : ∀ ℓ, 1 ≤ ℓ → MeasurableSet (F ℓ))
    (hS : Filter.Tendsto (fun L : ℕ ↦ ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ))
      Filter.atTop Filter.atTop)
    (hI : Filter.Tendsto
      (fun L : ℕ ↦
        (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)) /
          (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)) ^ 2)
      Filter.atTop (nhds 1)) :
    μ (Filter.limsup F Filter.atTop) = 1 := by
  let G : ℕ → Set Ω := fun K ↦ ⋃ (ℓ : ℕ) (_ : K + 1 ≤ ℓ), F ℓ
  have hG_meas : ∀ K : ℕ, MeasurableSet (G K) := fun K ↦
    MeasurableSet.iUnion fun ℓ ↦ MeasurableSet.iUnion fun hℓ ↦ hF ℓ (by omega)
  have hG_one : ∀ K : ℕ, μ (G K) = 1 := fun K ↦
    measure_iUnion_ge_eq_one_of_secondMoment hF hS hI (Nat.succ_pos K)
  have hG_compl_null : ∀ K : ℕ, μ (G K)ᶜ = 0 := fun K ↦
    (prob_compl_eq_zero_iff (hG_meas K)).mpr (hG_one K)
  have hcompl_eq : (Filter.limsup F Filter.atTop)ᶜ = ⋃ K : ℕ, (G K)ᶜ := by
    rw [set_limsup_eq_iInter_ge_add_one, Set.compl_iInter]
  have hlimsup_meas : MeasurableSet (Filter.limsup F Filter.atTop) := by
    rw [set_limsup_eq_iInter_ge_add_one]
    exact MeasurableSet.iInter hG_meas
  refine (prob_compl_eq_zero_iff hlimsup_meas).mp ?_
  rw [hcompl_eq]
  exact measure_iUnion_null hG_compl_null

/-- **Second-moment Borel–Cantelli lemma** (`ℝ`-measure form): under the second-moment
Borel–Cantelli hypotheses on a probability space, `μ.real (limsup F atTop) = 1`. -/
theorem measureReal_limsup_eq_one_of_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → Set Ω}
    (hF : ∀ ℓ, 1 ≤ ℓ → MeasurableSet (F ℓ))
    (hS : Filter.Tendsto (fun L : ℕ ↦ ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ))
      Filter.atTop Filter.atTop)
    (hI : Filter.Tendsto
      (fun L : ℕ ↦
        (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)) /
          (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)) ^ 2)
      Filter.atTop (nhds 1)) :
    μ.real (Filter.limsup F Filter.atTop) = 1 := by
  rw [Measure.real, measure_limsup_eq_one_of_secondMoment hF hS hI, ENNReal.toReal_one]

/-- Zero-indexed (`Finset.range L`) form of the second-moment Borel–Cantelli lemma in `ℝ≥0∞`. -/
theorem measure_limsup_eq_one_of_secondMoment_range {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → Set Ω}
    (hF : ∀ ℓ, MeasurableSet (F ℓ))
    (hS : Filter.Tendsto (fun L : ℕ ↦ ∑ ℓ ∈ Finset.range L, μ.real (F ℓ))
      Filter.atTop Filter.atTop)
    (hI : Filter.Tendsto
      (fun L : ℕ ↦
        (∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L, μ.real (F a ∩ F ℓ)) /
          (∑ ℓ ∈ Finset.range L, μ.real (F ℓ)) ^ 2)
      Filter.atTop (nhds 1)) :
    μ (Filter.limsup F Filter.atTop) = 1 := by
  let F' : ℕ → Set Ω := fun ℓ ↦ F (ℓ - 1)
  have hF' : ∀ ℓ, 1 ≤ ℓ → MeasurableSet (F' ℓ) := fun ℓ _ ↦ hF (ℓ - 1)
  have hS_eq : ∀ L : ℕ, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F' ℓ) =
      ∑ ℓ ∈ Finset.range L, μ.real (F ℓ) := fun L ↦ by
    rw [← ico_succ_right, ← ico_zero_eq_range]
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ℓ hℓ
      rw [Finset.mem_Ico] at hℓ ⊢
      omega
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h
      rw [Finset.mem_Ico] at hℓ₁ hℓ₂
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hI_eq : ∀ L : ℕ,
      ∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F' a ∩ F' ℓ) =
        ∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L, μ.real (F a ∩ F ℓ) := fun L ↦ by
    rw [← ico_succ_right, ← ico_zero_eq_range]
    refine Finset.sum_bij (fun a _ ↦ a - 1)
      (fun a ha ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at ha; omega))
      (fun a₁ ha₁ a₂ ha₂ h ↦ by rw [Finset.mem_Ico] at ha₁ ha₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega), by omega⟩)
      fun a ha ↦ ?_
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1)
      (fun ℓ hℓ ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hℓ; omega))
      (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h ↦ by rw [Finset.mem_Ico] at hℓ₁ hℓ₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hk; omega), by omega⟩)
      fun _ _ ↦ rfl
  have hS' : Filter.Tendsto (fun L : ℕ ↦ ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F' ℓ))
      Filter.atTop Filter.atTop := by
    simpa only [hS_eq] using hS
  have hI' : Filter.Tendsto
      (fun L : ℕ ↦
        (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F' a ∩ F' ℓ)) /
          (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F' ℓ)) ^ 2)
      Filter.atTop (nhds 1) := by
    simpa only [hS_eq, hI_eq] using hI
  have hlim_eq : Filter.limsup F' Filter.atTop = Filter.limsup F Filter.atTop := by
    ext ω
    simp only [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop, F']
    constructor
    · intro h K
      obtain ⟨ℓ, hℓ, hmem⟩ := h (K + 1)
      exact ⟨ℓ - 1, by omega, hmem⟩
    · intro h K
      obtain ⟨ℓ, hℓ, hmem⟩ := h K
      exact ⟨ℓ + 1, by omega, by simpa using hmem⟩
  rw [← hlim_eq]
  exact measure_limsup_eq_one_of_secondMoment hF' hS' hI'

/-- Zero-indexed (`Finset.range L`) form of the second-moment Borel–Cantelli lemma in `ℝ`. -/
theorem measureReal_limsup_eq_one_of_secondMoment_range {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → Set Ω}
    (hF : ∀ ℓ, MeasurableSet (F ℓ))
    (hS : Filter.Tendsto (fun L : ℕ ↦ ∑ ℓ ∈ Finset.range L, μ.real (F ℓ))
      Filter.atTop Filter.atTop)
    (hI : Filter.Tendsto
      (fun L : ℕ ↦
        (∑ a ∈ Finset.range L, ∑ ℓ ∈ Finset.range L, μ.real (F a ∩ F ℓ)) /
          (∑ ℓ ∈ Finset.range L, μ.real (F ℓ)) ^ 2)
      Filter.atTop (nhds 1)) :
    μ.real (Filter.limsup F Filter.atTop) = 1 := by
  rw [Measure.real, measure_limsup_eq_one_of_secondMoment_range hF hS hI, ENNReal.toReal_one]

/-- Second-moment Borel–Cantelli lemma requiring only an eventual upper bound (`IsBoundedUnder`)
and `limsup (I_L / S_L ^ 2) ≤ 1` (since `1 ≤ I_L / S_L ^ 2` holds automatically on a probability
space once `0 < S_L`). -/
theorem measure_limsup_eq_one_of_secondMoment_limsup_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : ℕ → Set Ω}
    (hF : ∀ ℓ, 1 ≤ ℓ → MeasurableSet (F ℓ))
    (hS : Filter.Tendsto (fun L : ℕ ↦ ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ))
      Filter.atTop Filter.atTop)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun L : ℕ ↦
        (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)) /
          (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)) ^ 2))
    (hI : Filter.limsup
      (fun L : ℕ ↦
        (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)) /
          (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)) ^ 2)
      Filter.atTop ≤ 1) :
    μ (Filter.limsup F Filter.atTop) = 1 := by
  let R : ℕ → ℝ := fun L ↦
    (∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ)) /
      (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)) ^ 2
  have hge_one : ∀ᶠ L in Filter.atTop, 1 ≤ R L := by
    filter_upwards [Filter.eventually_ge_atTop 1, hS.eventually_gt_atTop 0] with L _ hSL
    have hCE := ProbabilityTheory.sq_sum_measureReal_le_measureReal_biUnion_mul μ
      (Finset.Icc 1 L) F fun ℓ hℓ ↦ hF ℓ (Finset.mem_Icc.mp hℓ).1
    have hle_sum : (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)) ^ 2 ≤
        ∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) := by
      calc
        (∑ ℓ ∈ Finset.Icc 1 L, μ.real (F ℓ)) ^ 2
          ≤ μ.real (⋃ ℓ ∈ Finset.Icc 1 L, F ℓ) *
              ∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) := hCE
        _ ≤ 1 * ∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) :=
          mul_le_mul_of_nonneg_right measureReal_le_one
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
        _ = ∑ a ∈ Finset.Icc 1 L, ∑ ℓ ∈ Finset.Icc 1 L, μ.real (F a ∩ F ℓ) := one_mul _
    exact (one_le_div (sq_pos_of_pos hSL)).mpr hle_sum
  have hbdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop R :=
    ⟨1, Filter.eventually_map.mpr hge_one⟩
  have hliminf : 1 ≤ Filter.liminf R Filter.atTop :=
    Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge hge_one
  have htendsto : Filter.Tendsto R Filter.atTop (nhds 1) := by
    have h_eq : Filter.liminf R Filter.atTop = 1 :=
      le_antisymm ((Filter.liminf_le_limsup hbdd hbdd_below).trans hI) hliminf
    have h_eq2 : Filter.limsup R Filter.atTop = 1 :=
      le_antisymm hI (hliminf.trans (Filter.liminf_le_limsup hbdd hbdd_below))
    exact tendsto_of_liminf_eq_limsup h_eq h_eq2
  exact measure_limsup_eq_one_of_secondMoment hF hS htendsto

end SecondMomentBorelCantelli

end Papers.arxiv_2606_04371
