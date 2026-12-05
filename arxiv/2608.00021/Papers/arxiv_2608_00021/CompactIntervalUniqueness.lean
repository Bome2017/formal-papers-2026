module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ceren Özden, Arran Fernandez,
   "Unique axiomatisation of fractional integral operators on the real line",
   arXiv:2608.00021 (v1), https://arxiv.org/abs/2608.00021. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2608_00021.CompactIntervalRoots

import Mathlib.Topology.UniformSpace.Compact

/-!
# Classification Without Positivity on $[0, 1]$ (`Thm:CMnopos`)

This module proves the classification theorem without positivity (`\label{Thm:CMnopos}`) on
$[0, 1]$ from *Unique axiomatisation of fractional integral operators on the real line* by
Ceren Özden and Arran Fernandez (`arXiv:2608.00021v1`, Section 4) inside
`Papers.«arxiv-2608.00021»` under standard Lean axioms:

- `classification_rlIntegralZeroOpCont_without_positivity` and
  `classification_rlIntegralZeroOpLp_without_positivity`: without any positivity hypothesis, if a
  family $\{J_\alpha\}_{\alpha > 0}$ on $C([0, 1], \mathbb{C})$ or $L^p([0, 1])$
  ($1 \le p \le \infty$) satisfies `(i)` ($J_1 = I_0^1$), `(ii)` ($J_\alpha J_\beta =
  J_{\alpha + \beta}$), and continuity under a metric weaker than the operator norm metric, then
  there exists a unique $n \in \mathbb{Z}$ such that $J_\alpha = e^{2 n \pi i \alpha} I_0^\alpha$
  for all $\alpha > 0$.
- `scaled_rlIntegralZeroOpCont_satisfies_axioms` and `scaled_rlIntegralZeroOpLp_satisfies_axioms`:
  non-vacuity verification that $J_\alpha = e^{2 n \pi i \alpha} I_0^\alpha$ satisfies `(i)`,
  `(ii)`, and metric continuity for every $n \in \mathbb{Z}$.

## Main declarations

- `Papers.«arxiv-2608.00021».classification_rlIntegralZeroOpCont_without_positivity`,
  `Papers.«arxiv-2608.00021».classification_rlIntegralZeroOpLp_without_positivity`
- `Papers.«arxiv-2608.00021».scaled_rlIntegralZeroOpCont_satisfies_axioms`,
  `Papers.«arxiv-2608.00021».scaled_rlIntegralZeroOpLp_satisfies_axioms`

## Source correspondence

- `arXiv:2608.00021v1`, Section 4 (`\label{Sec:nopos}`, `\label{Thm:CMnopos}`):
  `classification_rlIntegralZeroOpCont_without_positivity`,
  `classification_rlIntegralZeroOpLp_without_positivity`,
  `scaled_rlIntegralZeroOpCont_satisfies_axioms`,
  `scaled_rlIntegralZeroOpLp_satisfies_axioms`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open ContinuousLinearMap Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ComplexOrder ENNReal NNReal Topology

private lemma circle_dist_mul_inv_one (a b : Circle) : dist (a * b⁻¹) 1 = dist a b := by
  change dist (a.1 * b.1⁻¹) (1 : ℂ) = dist a.1 b.1; rw [dist_eq_norm, dist_eq_norm]
  have hnorm : ‖b.1‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
  have hb : b.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  calc ‖a.1 * b.1⁻¹ - 1‖ = ‖b.1‖ * ‖a.1 * b.1⁻¹ - 1‖ := by rw [hnorm, one_mul]
    _ = ‖b.1 * (a.1 * b.1⁻¹ - 1)‖ := (norm_mul _ _).symm
    _ = ‖a.1 - b.1‖ := by congr 1; field_simp [hb]

private def dyadicRat (x : ℝ) (n : ℕ) : ℚ := (⌊x * (2 : ℝ) ^ n⌋ : ℚ) / (2 : ℚ) ^ n

private lemma abs_dyadicRat_sub_le (x : ℝ) (n : ℕ) :
    |(dyadicRat x n : ℝ) - x| ≤ (1 / 2 : ℝ) ^ n := by
  dsimp only [dyadicRat]; have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfl1 : (⌊x * (2 : ℝ) ^ n⌋ : ℝ) ≤ x * (2 : ℝ) ^ n := Int.floor_le _
  have hfl2 : x * (2 : ℝ) ^ n < (⌊x * (2 : ℝ) ^ n⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [show (((⌊x * (2 : ℝ) ^ n⌋ : ℚ) / (2 : ℚ) ^ n : ℚ) : ℝ) =
    (⌊x * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n by push_cast; rfl, abs_le]
  exact ⟨by
      rw [neg_le_sub_iff_le_add, div_add' _ _ _ hpow_pos.ne', le_div_iff₀ hpow_pos]; nlinarith,
    by rw [sub_le_iff_le_add, div_le_iff₀ hpow_pos]; nlinarith⟩

private lemma extendRatToReal_cauchy {ℓQ : ℚ → Circle}
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ q₁ q₂ : ℚ, |(q₁ : ℝ) - (q₂ : ℝ)| < δ → dist (ℓQ q₁) (ℓQ q₂) < ε)
    (x : ℝ) : CauchySeq fun n : ℕ ↦ (ℓQ (dyadicRat x n) : ℂ) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := huc ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun m hm n hn ↦ hball _ _ ?_⟩
  have hm_le := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm
  have hn_le := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hn
  calc |(dyadicRat x m : ℝ) - (dyadicRat x n : ℝ)|
      ≤ |(dyadicRat x m : ℝ) - x| + |x - (dyadicRat x n : ℝ)| :=
        abs_sub_le (dyadicRat x m : ℝ) x (dyadicRat x n : ℝ)
    _ = |(dyadicRat x m : ℝ) - x| + |(dyadicRat x n : ℝ) - x| := by
        rw [abs_sub_comm x (dyadicRat x n : ℝ)]
    _ ≤ (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ n :=
        add_le_add (abs_dyadicRat_sub_le x _) (abs_dyadicRat_sub_le x _)
    _ < δ / 2 + δ / 2 := add_lt_add (lt_of_le_of_lt hm_le hN) (lt_of_le_of_lt hn_le hN)
    _ = δ := add_halves δ

private def extendRatToReal (ℓQ : ℚ → Circle) (x : ℝ) : Circle := by
  classical
  exact if h : ∃ z : Circle, Tendsto (fun n : ℕ ↦ (ℓQ (dyadicRat x n) : ℂ)) atTop (𝓝 (z : ℂ)) then
    Classical.choose h
  else 1

private lemma extendRatToReal_tendsto {ℓQ : ℚ → Circle}
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ q₁ q₂ : ℚ, |(q₁ : ℝ) - (q₂ : ℝ)| < δ → dist (ℓQ q₁) (ℓQ q₂) < ε)
    (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (ℓQ (dyadicRat x n) : ℂ)) atTop (𝓝 (extendRatToReal ℓQ x : ℂ)) := by
  have hex : ∃ z : Circle,
      Tendsto (fun n : ℕ ↦ (ℓQ (dyadicRat x n) : ℂ)) atTop (𝓝 (z : ℂ)) :=
    ⟨⟨limUnder atTop fun n : ℕ ↦ (ℓQ (dyadicRat x n) : ℂ),
        Metric.isClosed_sphere.mem_of_tendsto (extendRatToReal_cauchy huc x).tendsto_limUnder
          (Eventually.of_forall fun n ↦ (ℓQ (dyadicRat x n)).2)⟩,
      (extendRatToReal_cauchy huc x).tendsto_limUnder⟩
  dsimp only [extendRatToReal]; rw [dite_eq_left hex]; exact Classical.choose_spec hex

private lemma extendRatToReal_approx {ℓQ : ℚ → Circle}
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ q₁ q₂ : ℚ, |(q₁ : ℝ) - (q₂ : ℝ)| < δ → dist (ℓQ q₁) (ℓQ q₂) < ε)
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : ℚ, |(q : ℝ) - x| < δ → dist (ℓQ q) (extendRatToReal ℓQ x) < ε := by
  obtain ⟨δ, hδ, hball⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (extendRatToReal_tendsto huc x) (ε / 2) (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun q hq ↦ ?_⟩
  have hK_le := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (le_max_left N M)
  have hq_dy : |(q : ℝ) - (dyadicRat x (max N M) : ℝ)| < δ :=
    calc |(q : ℝ) - (dyadicRat x (max N M) : ℝ)|
        ≤ |(q : ℝ) - x| + |x - (dyadicRat x (max N M) : ℝ)| := abs_sub_le _ _ _
      _ = |(q : ℝ) - x| + |(dyadicRat x (max N M) : ℝ) - x| := by rw [abs_sub_comm x]
      _ < δ / 2 + δ / 2 := add_lt_add hq (lt_of_le_of_lt (abs_dyadicRat_sub_le x _)
          (lt_of_le_of_lt hK_le hN))
      _ = δ := add_halves δ
  calc dist (ℓQ q : ℂ) (extendRatToReal ℓQ x : ℂ)
      ≤ dist (ℓQ q : ℂ) (ℓQ (dyadicRat x (max N M)) : ℂ) +
          dist (ℓQ (dyadicRat x (max N M)) : ℂ) (extendRatToReal ℓQ x : ℂ) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hball q _ hq_dy) (hM (max N M) (le_max_right N M))
    _ = ε := add_halves ε

private lemma extendRatToReal_rat {ℓQ : ℚ → Circle}
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ q₁ q₂ : ℚ, |(q₁ : ℝ) - (q₂ : ℝ)| < δ → dist (ℓQ q₁) (ℓQ q₂) < ε)
    (q : ℚ) : extendRatToReal ℓQ (q : ℝ) = ℓQ q := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨_, hδ, hball⟩ := extendRatToReal_approx huc (q : ℝ) hε
  rw [dist_comm]; exact (hball q (by simp [hδ])).le

private lemma continuous_extendRatToReal {ℓQ : ℚ → Circle}
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ q₁ q₂ : ℚ, |(q₁ : ℝ) - (q₂ : ℝ)| < δ → dist (ℓQ q₁) (ℓQ q₂) < ε) :
    Continuous (extendRatToReal ℓQ) := by
  rw [Metric.continuous_iff]; intro x ε hε
  obtain ⟨δx, hδx, hbx⟩ := extendRatToReal_approx huc x (half_pos hε)
  refine ⟨δx / 2, half_pos hδx, fun y hy ↦ ?_⟩
  obtain ⟨δy, hδy, hby⟩ := extendRatToReal_approx huc y (half_pos hε)
  obtain ⟨q, _, hq2⟩ := exists_rat_btwn (sub_lt_self y (lt_min (half_pos hδx) hδy))
  have hqy : |(q : ℝ) - y| < δy := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq2)]; linarith [min_le_right (δx / 2) δy]
  have hqx : |(q : ℝ) - x| < δx := by
    calc |(q : ℝ) - x| ≤ |(q : ℝ) - y| + |y - x| := abs_sub_le _ _ _
      _ < δx / 2 + δx / 2 := add_lt_add
          (by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq2)]; linarith [min_le_left (δx / 2) δy])
          hy
      _ = δx := add_halves δx
  calc dist (extendRatToReal ℓQ y) (extendRatToReal ℓQ x)
      ≤ dist (ℓQ q) (extendRatToReal ℓQ y) + dist (ℓQ q) (extendRatToReal ℓQ x) := by
        rw [dist_comm (ℓQ q)]; exact dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hby q hqy) (hbx q hqx)
    _ = ε := add_halves ε

private lemma extendRatToReal_add {ℓQ : ℚ → Circle}
    (hℓQ_add : ∀ q₁ q₂ : ℚ, ℓQ (q₁ + q₂) = ℓQ q₁ * ℓQ q₂)
    (huc : ∀ ε > 0, ∃ δ > 0, ∀ q₁ q₂ : ℚ, |(q₁ : ℝ) - (q₂ : ℝ)| < δ → dist (ℓQ q₁) (ℓQ q₂) < ε)
    (x y : ℝ) : extendRatToReal ℓQ (x + y) = extendRatToReal ℓQ x * extendRatToReal ℓQ y := by
  have hcont : Continuous fun t : ℝ ↦ (extendRatToReal ℓQ t).1 :=
    continuous_subtype_val.comp (continuous_extendRatToReal huc)
  have hrat_left : ∀ (q₁ : ℚ) (z : ℝ), (extendRatToReal ℓQ ((q₁ : ℝ) + z)).1 =
      (extendRatToReal ℓQ (q₁ : ℝ)).1 * (extendRatToReal ℓQ z).1 := fun q₁ z ↦
    Rat.denseRange_cast.induction_on z
      (isClosed_eq (hcont.comp (continuous_const.add continuous_id)) (continuous_const.mul hcont))
      fun q₂ ↦ by
        change (extendRatToReal ℓQ ((q₁ : ℝ) + (q₂ : ℝ))).1 =
          (extendRatToReal ℓQ (q₁ : ℝ)).1 * (extendRatToReal ℓQ (q₂ : ℝ)).1
        rw [← Rat.cast_add, extendRatToReal_rat huc, extendRatToReal_rat huc,
          extendRatToReal_rat huc, hℓQ_add]; rfl
  refine Subtype.ext (Rat.denseRange_cast.induction_on x
    (isClosed_eq (hcont.comp (continuous_id.add continuous_const)) (hcont.mul continuous_const))
    fun q₁ ↦ ?_)
  change (extendRatToReal ℓQ ((q₁ : ℝ) + y)).1 =
    (extendRatToReal ℓQ (q₁ : ℝ)).1 * (extendRatToReal ℓQ y).1
  rw [hrat_left]

private lemma metricSpace_t2Space {Y : Type*} [MetricSpace Y] : T2Space Y := inferInstance

private lemma compact_injective_inv_uniformContinuous_ball {X Y : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {mY : MetricSpace Y} {f : X → Y}
    (hf_inj : Function.Injective f)
    (hf_cont : @Continuous X Y _ mY.toUniformSpace.toTopologicalSpace f) :
    ∀ ε > 0, ∃ η₀ > 0, ∀ a b : X,
      @dist Y mY.toPseudoMetricSpace.toDist (f a) (f b) < η₀ → dist a b < ε := by
  let _ : MetricSpace Y := mY
  let e : X ≃ range f := Equiv.ofInjective f hf_inj
  have he_cont : Continuous e := hf_cont.subtype_mk Set.mem_range_self
  let h : X ≃ₜ range f := he_cont.homeoOfEquivCompactToT2
  have : CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range hf_cont)
  have huc := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous h.symm.continuous)
  intro ε hε
  obtain ⟨η₀, hη₀, hball⟩ := huc ε hε
  refine ⟨η₀, hη₀, fun a b hab ↦ ?_⟩
  have ha : h.symm ⟨f a, mem_range_self a⟩ = a := h.symm_apply_apply a
  have hb : h.symm ⟨f b, mem_range_self b⟩ = b := h.symm_apply_apply b
  rw [← ha, ← hb]
  exact hball hab

private lemma compact_Icc_uniformContinuousOn_ball {Y : Type*} {mY : MetricSpace Y}
    {J : ℝ → Y} (hJ : @ContinuousOn ℝ Y _ mY.toUniformSpace.toTopologicalSpace J (Ioi 0)) :
    ∀ η₀ > 0, ∃ δ₀ > 0, ∀ x ∈ Icc (1 : ℝ) 2, ∀ y ∈ Icc (1 : ℝ) 2,
      dist x y < δ₀ → @dist Y mY.toPseudoMetricSpace.toDist (J x) (J y) < η₀ := by
  let _ : MetricSpace Y := mY
  intro η₀ hη₀
  exact (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hJ.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1))) η₀ hη₀

private lemma existsUnique_int_coe_eq_cexp_of_scale_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : ∀ {α : ℝ}, 0 < α → (E →L[ℂ] E)} {J : ℝ → (E →L[ℂ] E)}
    (hI_semi : ∀ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β), I hα ∘L I hβ = I (add_pos hα hβ))
    (hJ_semi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hJ_one : J 1 = I zero_lt_one)
    (hI_cont : ContinuousOn (fun α : ℝ ↦ if hα : 0 < α then I hα else 0) (Ioi 0))
    (hI_inj_smul : ∀ {α : ℝ} (hα : 0 < α) {z : ℂ}, z • I hα = 0 → z = 0)
    (hΦ_inj : Function.Injective (fun p : Circle × Icc (1 : ℝ) 2 ↦
      (p.1 : ℂ) • I (lt_of_lt_of_le zero_lt_one p.2.2.1)))
    (hroot : ∀ {m : ℕ} (hm : 1 ≤ m),
      ∃ η : ℂ, η ^ m = 1 ∧ J (1 / (m : ℝ)) = η • I (one_div_pos.mpr (Nat.cast_pos.mpr hm)))
    (hms : ∃ ms : MetricSpace (E →L[ℂ] E),
      (inferInstance : TopologicalSpace _) ≤ ms.toUniformSpace.toTopologicalSpace ∧
        @ContinuousOn _ _ _ ms.toUniformSpace.toTopologicalSpace J (Ioi 0)) :
    ∃! n : ℤ, ∀ {α : ℝ} (hα : 0 < α),
      J α = Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * α) • I hα := by
  let I₀ : ℝ → (E →L[ℂ] E) := fun α ↦ if hα : 0 < α then I hα else 0
  have hI₀ : ∀ {α : ℝ} (hα : 0 < α), I₀ α = I hα := fun hα ↦ dite_eq_left hα
  have hI₀_semi : ∀ {α β : ℝ}, 0 < α → 0 < β → I₀ α ∘L I₀ β = I₀ (α + β) := fun ha hb ↦ by
    rw [hI₀ ha, hI₀ hb, hI₀ (add_pos ha hb), hI_semi]
  have hex_pos : ∀ (q : ℚ), 0 < q → ∃ c : Circle, J (q : ℝ) = (c : ℂ) • I₀ (q : ℝ) := by
    intro q hq
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    have hk : 1 ≤ q.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
    have hq_eq : (q : ℝ) = (q.num.natAbs : ℝ) * (1 / (q.den : ℝ)) := by
      rw [Rat.cast_def, div_eq_mul_one_div]; congr 1
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
    obtain ⟨η, hηm, hJ1m⟩ := hroot q.pos
    refine ⟨⟨η ^ q.num.natAbs, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_pow, norm_eq_one_of_pow_eq_one q.pos hηm, one_pow])⟩, ?_⟩
    rw [hq_eq, ← j_pow_nat_of_semigroup hJ_semi (one_div_pos.mpr (Nat.cast_pos.mpr q.pos)) hk,
      ← j_pow_nat_of_semigroup hI₀_semi (one_div_pos.mpr (Nat.cast_pos.mpr q.pos)) hk,
      hI₀ _, hJ1m, smul_pow]
  let ℓQ : ℚ → Circle := fun q ↦
    if hq : 0 < q then Classical.choose (hex_pos q hq)
    else if hq0 : q = 0 then 1
    else (Classical.choose (hex_pos (-q) (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hq) hq0))))⁻¹
  have hℓQ_pos : ∀ {q : ℚ} (hq : 0 < q), J (q : ℝ) = (ℓQ q : ℂ) • I₀ (q : ℝ) := fun hq ↦ by
    dsimp only [ℓQ]; rw [dite_eq_left hq]; exact Classical.choose_spec (hex_pos _ hq)
  have hℓQ_zero : ℓQ 0 = 1 := by
    dsimp only [ℓQ]; rw [dite_eq_right (lt_irrefl (0 : ℚ)), dite_eq_left rfl]
  have hℓQ_one : ℓQ 1 = 1 := by
    have h1 := hℓQ_pos (zero_lt_one : (0 : ℚ) < 1)
    rw [Rat.cast_one, hI₀ zero_lt_one, hJ_one] at h1
    have hz0 : (1 - (ℓQ 1 : ℂ)) • I zero_lt_one = 0 := by
      rw [sub_smul, one_smul, ← h1, sub_self]
    exact Subtype.ext (eq_of_sub_eq_zero (hI_inj_smul zero_lt_one hz0)).symm
  have hℓQ_add_pos : ∀ {q₁ q₂ : ℚ}, 0 < q₁ → 0 < q₂ → ℓQ (q₁ + q₂) = ℓQ q₁ * ℓQ q₂ := by
    intro q₁ q₂ hq₁ hq₂
    have h12 : J ((q₁ + q₂ : ℚ) : ℝ) = ((ℓQ q₁ * ℓQ q₂ : Circle) : ℂ) • I₀ ((q₁ + q₂ : ℚ) : ℝ) := by
      rw [Rat.cast_add, ← hJ_semi (Rat.cast_pos.mpr hq₁) (Rat.cast_pos.mpr hq₂),
        hℓQ_pos hq₁, hℓQ_pos hq₂, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        smul_smul, hI₀_semi (Rat.cast_pos.mpr hq₁) (Rat.cast_pos.mpr hq₂)]; rfl
    rw [hℓQ_pos (add_pos hq₁ hq₂), hI₀ (Rat.cast_pos.mpr (add_pos hq₁ hq₂))] at h12
    exact Subtype.ext (sub_eq_zero.mp (hI_inj_smul (Rat.cast_pos.mpr (add_pos hq₁ hq₂))
      (by rw [sub_smul, ← h12, sub_self])))
  have hℓQ_neg : ∀ q : ℚ, ℓQ (-q) = (ℓQ q)⁻¹ := by
    intro q; rcases lt_trichotomy q 0 with hneg | rfl | hpos
    · have h1 : ℓQ q = (ℓQ (-q))⁻¹ := by
        dsimp only [ℓQ]
        rw [dite_eq_right (not_lt_of_gt hneg), dite_eq_right hneg.ne,
          dite_eq_left (neg_pos.mpr hneg)]
      rw [h1, inv_inv]
    · simp [hℓQ_zero]
    · dsimp only [ℓQ]
      rw [dite_eq_right (not_lt_of_gt (neg_lt_zero.mpr hpos)),
        dite_eq_right (neg_lt_zero.mpr hpos).ne, dite_eq_left hpos]; simp
  have hℓQ_add_pos_any : ∀ {a b : ℚ}, 0 < a → ℓQ (a + b) = ℓQ a * ℓQ b := by
    intro a b ha; rcases lt_trichotomy b 0 with hbneg | rfl | hbpos
    · rcases lt_trichotomy (a + b) 0 with habneg | hab0 | habpos
      · have h1 : (ℓQ b)⁻¹ = ℓQ a * (ℓQ (a + b))⁻¹ := by
          rw [← hℓQ_neg, ← hℓQ_neg, ← hℓQ_add_pos ha (neg_pos.mpr habneg),
            show a + -(a + b) = -b by ring]
        calc ℓQ (a + b) = ((ℓQ b)⁻¹ * ℓQ b) * ℓQ (a + b) := by rw [inv_mul_cancel, one_mul]
          _ = ℓQ a * ((ℓQ (a + b))⁻¹ * (ℓQ b * ℓQ (a + b))) := by rw [h1, mul_assoc, mul_assoc]
          _ = ℓQ a * (ℓQ b * ((ℓQ (a + b))⁻¹ * ℓQ (a + b))) := by
              rw [mul_left_comm (ℓQ (a + b))⁻¹]
          _ = ℓQ a * ℓQ b := by rw [inv_mul_cancel, mul_one]
      · rw [hab0, hℓQ_zero, eq_neg_of_add_eq_zero_left hab0, hℓQ_neg, inv_mul_cancel]
      · have h1 : ℓQ a = ℓQ (a + b) * (ℓQ b)⁻¹ := by
          rw [← hℓQ_neg, ← hℓQ_add_pos habpos (neg_pos.mpr hbneg), show a + b + -b = a by ring]
        rw [h1, mul_assoc, inv_mul_cancel, mul_one]
    · simp [hℓQ_zero]
    · exact hℓQ_add_pos ha hbpos
  have hℓQ_add : ∀ q₁ q₂ : ℚ, ℓQ (q₁ + q₂) = ℓQ q₁ * ℓQ q₂ := by
    intro q₁ q₂; rcases lt_trichotomy q₁ 0 with h1neg | rfl | h1pos
    · calc ℓQ (q₁ + q₂) = (ℓQ (-q₁ + -q₂))⁻¹ := by
            rw [show -q₁ + -q₂ = -(q₁ + q₂) by ring, hℓQ_neg, inv_inv]
        _ = (ℓQ (-q₁) * ℓQ (-q₂))⁻¹ := by rw [hℓQ_add_pos_any (neg_pos.mpr h1neg)]
        _ = ℓQ q₁ * ℓQ q₂ := by rw [mul_inv, hℓQ_neg, hℓQ_neg, inv_inv, inv_inv]
    · simp [hℓQ_zero]
    · exact hℓQ_add_pos_any h1pos
  have huc_rat : ∀ ε > 0, ∃ δ > 0, ∀ q₁ q₂ : ℚ,
      |(q₁ : ℝ) - (q₂ : ℝ)| < δ → dist (ℓQ q₁) (ℓQ q₂) < ε := by
    intro ε hε; obtain ⟨ms, hms_le, hJ_ms⟩ := hms
    let Φ : Circle × Icc (1 : ℝ) 2 → (E →L[ℂ] E) := fun p ↦ (p.1 : ℂ) • I₀ p.2.1
    have hΦ_inj' : Function.Injective Φ := fun ⟨z₁, x₁⟩ ⟨z₂, x₂⟩ h ↦
      hΦ_inj (by dsimp only [Φ] at h; rwa [hI₀ _, hI₀ _] at h)
    have hΦ_norm : Continuous Φ :=
      (continuous_subtype_val.comp continuous_fst).smul
        (hI_cont.comp_continuous (continuous_subtype_val.comp continuous_snd)
          fun p ↦ lt_of_lt_of_le zero_lt_one p.2.2.1)
    have hΦ_cont : @Continuous _ _ _ ms.toUniformSpace.toTopologicalSpace Φ :=
      continuous_def.mpr fun s hs ↦ hΦ_norm.isOpen_preimage s (hms_le s hs)
    obtain ⟨η₀, hη₀, hη₀_ball⟩ :=
      compact_injective_inv_uniformContinuous_ball (mY := ms) hΦ_inj' hΦ_cont ε hε
    obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := compact_Icc_uniformContinuousOn_ball (mY := ms) hJ_ms η₀ hη₀
    refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), fun q₁ q₂ hq_dist ↦ ?_⟩
    set r : ℚ := q₁ - q₂
    have hr_cast : (r : ℝ) = (q₁ : ℝ) - (q₂ : ℝ) := Rat.cast_sub q₁ q₂
    have hr_abs : |(r : ℝ)| < 1 / 2 := hr_cast ▸ lt_of_lt_of_le hq_dist (min_le_right _ _)
    have hr_delta : |(r : ℝ)| < δ₀ := hr_cast ▸ lt_of_lt_of_le hq_dist (min_le_left _ _)
    have h1r_mem : ((3 / 2 + r : ℚ) : ℝ) ∈ Icc (1 : ℝ) 2 := by
      rw [Rat.cast_add]
      have h1 := abs_lt.mp hr_abs
      have h32 : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
      rw [h32]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have h1_mem : ((3 / 2 : ℚ) : ℝ) ∈ Icc (1 : ℝ) 2 := by
      have h32 : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
      rw [h32]; constructor <;> norm_num
    have h1r_pos : (0 : ℚ) < 3 / 2 + r := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one h1r_mem.1 : (0 : ℝ) < ((3 / 2 + r : ℚ) : ℝ))
    have h32_pos : (0 : ℚ) < 3 / 2 := by norm_num
    have hJ_dist : @dist _ ms.toPseudoMetricSpace.toDist
        (J ((3 / 2 + r : ℚ) : ℝ)) (J ((3 / 2 : ℚ) : ℝ)) < η₀ := by
      refine hδ₀_ball _ h1r_mem _ h1_mem ?_
      rw [Real.dist_eq, Rat.cast_add, add_sub_cancel_left]; exact hr_delta
    have hJ1r_eq : J ((3 / 2 + r : ℚ) : ℝ) = Φ (ℓQ (3 / 2 + r), ⟨((3 / 2 + r : ℚ) : ℝ), h1r_mem⟩) :=
      hℓQ_pos h1r_pos
    have hJ1_eq : J ((3 / 2 : ℚ) : ℝ) = Φ (ℓQ (3 / 2), ⟨((3 / 2 : ℚ) : ℝ), h1_mem⟩) :=
      hℓQ_pos h32_pos
    rw [hJ1r_eq, hJ1_eq] at hJ_dist
    have hprod_dist := hη₀_ball (ℓQ (3 / 2 + r), ⟨((3 / 2 + r : ℚ) : ℝ), h1r_mem⟩)
      (ℓQ (3 / 2), ⟨((3 / 2 : ℚ) : ℝ), h1_mem⟩) hJ_dist
    rw [Prod.dist_eq] at hprod_dist
    have hcircle_dist : dist (ℓQ (3 / 2 + r)) (ℓQ (3 / 2)) < ε :=
      lt_of_le_of_lt (le_max_left _ _) hprod_dist
    rw [hℓQ_add] at hcircle_dist
    have h1r_eq : dist (ℓQ q₁) (ℓQ q₂) = dist (ℓQ (3 / 2) * ℓQ r) (ℓQ (3 / 2)) := by
      rw [← circle_dist_mul_inv_one (ℓQ (3 / 2) * ℓQ r) (ℓQ (3 / 2)),
        ← circle_dist_mul_inv_one (ℓQ q₁) (ℓQ q₂)]
      congr 1
      dsimp only [r]
      rw [mul_assoc, mul_comm (ℓQ (q₁ - q₂)), ← mul_assoc, mul_inv_cancel, one_mul,
        sub_eq_add_neg, hℓQ_add, hℓQ_neg]
    rwa [h1r_eq]
  have hℓ_0 : extendRatToReal ℓQ 0 = 1 := by
    rw [← Rat.cast_zero, extendRatToReal_rat huc_rat, hℓQ_zero]
  have hℓ_1 : extendRatToReal ℓQ 1 = 1 := by
    rw [← Rat.cast_one, extendRatToReal_rat huc_rat, hℓQ_one]
  obtain ⟨n, hn_eq, hn_uniq⟩ := existsUnique_int_coe_eq_cexp_of_continuous_add_hom_of_map_one
    hℓ_0 (extendRatToReal_add hℓQ_add huc_rat) (continuous_extendRatToReal huc_rat) hℓ_1
  let F : ℝ → (E →L[ℂ] E) := fun α ↦ if hα : 0 < α then (extendRatToReal ℓQ α).1 • I hα else 0
  have hF_apply : ∀ {α : ℝ} (hα : 0 < α), F α = (extendRatToReal ℓQ α).1 • I hα :=
    fun hα ↦ dite_eq_left hα
  have hF_norm : ContinuousOn F (Ioi 0) :=
    ((continuous_subtype_val.comp (continuous_extendRatToReal huc_rat)).continuousOn.smul
      hI_cont).congr fun α hα ↦ by
        change F α = (extendRatToReal ℓQ α).1 • I₀ α; rw [hF_apply hα, hI₀ hα]
  obtain ⟨ms, hms_le, hJ_ms⟩ := hms
  have hF_ms : @ContinuousOn ℝ (E →L[ℂ] E) _ ms.toUniformSpace.toTopologicalSpace F (Ioi 0) :=
    (@continuousOn_iff _ _ _ ms.toUniformSpace.toTopologicalSpace).mpr fun x hx U hU hxU ↦
      (@continuousOn_iff ℝ (E →L[ℂ] E) _ _).mp hF_norm x hx U (hms_le U hU) hxU
  have hJ_eq_F : ∀ {α : ℝ} (hα : 0 < α), J α = F α := fun hα ↦
    eq_on_Ioi_of_eq_on_pos_rat (@metricSpace_t2Space (E →L[ℂ] E) ms) hJ_ms hF_ms
      (fun {q} hq ↦ by
        rw [hF_apply (Rat.cast_pos.mpr hq), extendRatToReal_rat huc_rat, hℓQ_pos hq, hI₀]) hα
  refine ⟨n, fun {α} hα ↦ by rw [hJ_eq_F hα, hF_apply hα]; exact congr_arg (· • I hα) (hn_eq α),
    fun n' hn' ↦ hn_uniq n' fun α ↦ ?_⟩
  suffices hpos : ∀ {β : ℝ} (hβ : 0 < β),
      Complex.exp (2 * (n' : ℂ) * Real.pi * Complex.I * β) =
        Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * β) by
    rcases lt_trichotomy α 0 with hneg | rfl | hpos_a
    · have h1 := hpos (neg_pos.mpr hneg)
      rw [show 2 * (n' : ℂ) * Real.pi * Complex.I * ((-α : ℝ) : ℂ) =
            -(2 * (n' : ℂ) * Real.pi * Complex.I * (α : ℂ)) by push_cast; ring,
          show 2 * (n : ℂ) * Real.pi * Complex.I * ((-α : ℝ) : ℂ) =
            -(2 * (n : ℂ) * Real.pi * Complex.I * (α : ℂ)) by push_cast; ring,
          Complex.exp_neg, Complex.exp_neg] at h1
      rw [inv_inj.mp h1, hn_eq α]
    · simp [hn_eq 0]
    · rw [hpos hpos_a, hn_eq α]
  intro β hβ
  have h1 : Complex.exp (2 * (n' : ℂ) * Real.pi * Complex.I * β) • I hβ =
      Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * β) • I hβ :=
    (hn' hβ).symm.trans ((by rw [hJ_eq_F hβ, hF_apply hβ] :
      J β = (extendRatToReal ℓQ β).1 • I hβ).trans (congr_arg (· • I hβ) (hn_eq β)))
  exact sub_eq_zero.mp (hI_inj_smul hβ (by rw [sub_smul, h1, sub_self]))

private lemma circle_smul_scale_family_injective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : ∀ {α : ℝ}, 0 < α → (E →L[ℂ] E)}
    (hI_semi : ∀ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β), I hα ∘L I hβ = I (add_pos hα hβ))
    (hI_inj : ∀ {α : ℝ} (hα : 0 < α), Function.Injective (I hα))
    (hI_inj_smul : ∀ {α : ℝ} (hα : 0 < α) {z : ℂ}, z • I hα = 0 → z = 0)
    (hI_ne_smul_id : ∀ {β : ℝ} (hβ : 0 < β) {z₁ z₂ : Circle},
      z₁.1 • ContinuousLinearMap.id ℂ E ≠ z₂.1 • I hβ) :
    Function.Injective (fun p : Circle × Icc (1 : ℝ) 2 ↦
      (p.1 : ℂ) • I (lt_of_lt_of_le zero_lt_one p.2.2.1)) := by
  rintro ⟨z₁, α₁, hα₁⟩ ⟨z₂, α₂, hα₂⟩ h_eq; dsimp only at h_eq
  wlog hle : α₁ ≤ α₂ generalizing z₁ α₁ hα₁ z₂ α₂ hα₂
  · exact (this z₂ α₂ hα₂ z₁ α₁ hα₁ h_eq.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hz_eq : z₁ = z₂ := Subtype.ext (sub_eq_zero.mp (hI_inj_smul _
      (by rw [sub_smul, h_eq, sub_self])))
    subst hz_eq; rfl
  · exfalso; have hα₁_pos : 0 < α₁ := lt_of_lt_of_le zero_lt_one hα₁.1
    have hβ : 0 < α₂ - α₁ := sub_pos.mpr hlt
    have hsplit : I (lt_of_lt_of_le zero_lt_one hα₂.1) = I hα₁_pos ∘L I hβ := by
      have h1 := hI_semi hα₁_pos hβ
      have hcongr : I (add_pos hα₁_pos hβ) = I (lt_of_lt_of_le zero_lt_one hα₂.1) := by
        congr 1; ring
      rw [hcongr] at h1; exact h1.symm
    rw [hsplit, ← ContinuousLinearMap.comp_smul] at h_eq
    have hleft : z₁.1 • I hα₁_pos = I hα₁_pos ∘L (z₁.1 • ContinuousLinearMap.id ℂ E) := by
      ext f : 1; simp [smul_apply]
    rw [hleft] at h_eq; refine hI_ne_smul_id hβ (z₁ := z₁) (z₂ := z₂) ?_
    ext f : 1; exact hI_inj hα₁_pos (congr_arg (fun L ↦ L f) h_eq)

/-- **Cartwright–McMullen classification without positivity (`\label{Thm:CMnopos}`) on
$C([0, 1], \mathbb{C})$**: without any positivity assumption, if $\{J_\alpha\}_{\alpha > 0}$
satisfies `(i)`, `(ii)`, and continuity under some metric weaker than the operator norm metric,
then there exists a unique $n \in \mathbb{Z}$ such that
$J_\alpha = e^{2 n \pi i \alpha} I_0^\alpha$ for all $\alpha > 0$. -/
theorem classification_rlIntegralZeroOpCont_without_positivity
    {J : ℝ → (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ))}
    (hone : J 1 = rlIntegralZeroOpCont 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hms : ∃ ms : MetricSpace (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)),
      (inferInstance : TopologicalSpace _) ≤ ms.toUniformSpace.toTopologicalSpace ∧
        @ContinuousOn _ _ _ ms.toUniformSpace.toTopologicalSpace J (Ioi 0)) :
    ∃! n : ℤ, ∀ {α : ℝ} (hα : 0 < α),
      J α = Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * α) • rlIntegralZeroOpCont α hα := by
  have hI_inj_smul : ∀ {α : ℝ} (hα : 0 < α) {z : ℂ}, z • rlIntegralZeroOpCont α hα = 0 → z = 0 := by
    intro α hα z hz
    have h1 := congr_arg (fun L : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ) ↦
      L constOneCont ⟨1 / 2, by norm_num⟩) hz
    rw [zero_apply, ContinuousMap.zero_apply, smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      rlIntegralZeroOpCont_apply, rlIntegralZero_eq_intervalIntegral α _ (by norm_num)] at h1
    have hpos_int : ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
        (((1 / 2 - t) ^ (α - 1) : ℝ) : ℂ) * extendZeroCont constOneCont t ≠ 0 := by
      have hrp := rlIntegralZero_rpow hα
        (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [rlIntegralZero_eq_intervalIntegral α _ (by norm_num)] at hrp; simp only [zero_add] at hrp
      have hcongr_i : (∫ t in (0 : ℝ)..(1 / 2 : ℝ),
            (((1 / 2 - t) ^ (α - 1) : ℝ) : ℂ) * extendZeroCont constOneCont t) =
          ∫ t in (0 : ℝ)..(1 / 2 : ℝ),
            (((1 / 2 - t) ^ (α - 1) : ℝ) : ℂ) * ((t ^ (0 : ℝ) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        simp [extendZeroCont_apply_mem constOneCont ⟨ht.1, ht.2.trans (by norm_num)⟩]
      rw [hcongr_i]; intro h0; rw [h0, mul_zero] at hrp
      exact Complex.ofReal_ne_zero.mpr (by positivity) hrp.symm
    rw [mul_eq_zero] at h1
    exact h1.resolve_right (mul_ne_zero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne')) hpos_int)
  refine existsUnique_int_coe_eq_cexp_of_scale_family
    (fun ha hb ↦ rlIntegralZeroOpCont_comp ha hb) hsemi hone
    (continuousOn_dite_Ioi_of_continuousOn_univ continuousOn_rlIntegralZeroOpCont) hI_inj_smul
    (circle_smul_scale_family_injective (fun ha hb ↦ rlIntegralZeroOpCont_comp ha hb)
      (fun ha ↦ injective_rlIntegralZeroOpCont ha) hI_inj_smul fun {β} hβ {z₁ z₂} hid_eq ↦ ?_)
    (fun hm ↦ mth_root_of_semigroup_one_cont hone hsemi hm) hms
  have h0 := congr_arg (fun L : C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ) ↦
    L constOneCont ⟨0, ⟨le_rfl, zero_le_one⟩⟩) hid_eq
  rw [smul_apply, ContinuousMap.smul_apply, smul_apply, ContinuousMap.smul_apply,
    ContinuousLinearMap.id_apply, constOneCont_apply,
    rlIntegralZeroOpCont_apply, rlIntegralZero_eq_intervalIntegral _ _ le_rfl] at h0
  simp only [smul_eq_mul, mul_one, intervalIntegral.integral_same, mul_zero] at h0
  have hz₁_norm : ‖z₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp z₁.2
  rw [h0, norm_zero] at hz₁_norm; norm_num at hz₁_norm

/-- **Cartwright–McMullen classification without positivity (`\label{Thm:CMnopos}`) on
$L^p([0, 1])$ ($1 \le p \le \infty$)**: without any positivity assumption, if
$\{J_\alpha\}_{\alpha > 0}$ satisfies `(i)`, `(ii)`, and continuity under some metric weaker than
the operator norm metric, then there exists a unique $n \in \mathbb{Z}$ such that
$J_\alpha = e^{2 n \pi i \alpha} I_0^\alpha$ for all $\alpha > 0$. -/
theorem classification_rlIntegralZeroOpLp_without_positivity (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {J : ℝ → (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)))}
    (hone : J 1 = rlIntegralZeroOpLp p 1 zero_lt_one)
    (hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β))
    (hms : ∃ ms : MetricSpace (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))),
      (inferInstance : TopologicalSpace _) ≤ ms.toUniformSpace.toTopologicalSpace ∧
        @ContinuousOn _ _ _ ms.toUniformSpace.toTopologicalSpace J (Ioi 0)) :
    ∃! n : ℤ, ∀ {α : ℝ} (hα : 0 < α),
      J α = Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * α) • rlIntegralZeroOpLp p α hα := by
  have hI_inj_smul : ∀ {α : ℝ} (hα : 0 < α) {z : ℂ}, z • rlIntegralZeroOpLp p α hα = 0 → z = 0 := by
    intro α hα z hz
    have h1 := congr_arg (fun L : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) ↦ L (constOneLp p)) hz
    rw [zero_apply, smul_apply] at h1
    have h1_coe : ((z • rlIntegralZeroOpLp p α hα (constOneLp p) :
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) =
        ((0 : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) :=
      congr_arg (fun g : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) ↦ (g : ℝ → ℂ)) h1
    have hae_zero : (z • rlIntegralZeroOpLp p α hα (constOneLp p) : ℝ → ℂ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
          (Lp.coeFn_smul z (rlIntegralZeroOpLp p α hα (constOneLp p))),
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
          (Lp.coeFn_zero ℂ p (volume.restrict (Icc (0 : ℝ) 1)))] with t hsm hz0
      rw [← hsm, h1_coe, hz0]
    have : NeBot (ae (volume.restrict (Ioo (0 : ℝ) 1))) := ae_neBot.mpr (by simp)
    obtain ⟨t, htrl, hzt⟩ := ((rlIntegralZeroOpLp_constOneLp_ae_pos p hα).and hae_zero).exists
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hzt
    exact hzt.resolve_right (ne_of_gt htrl)
  refine existsUnique_int_coe_eq_cexp_of_scale_family
    (fun ha hb ↦ rlIntegralZeroOpLp_comp p ha hb) hsemi hone
    (continuousOn_dite_Ioi_of_continuousOn_univ (continuousOn_rlIntegralZeroOpLp p)) hI_inj_smul
    (circle_smul_scale_family_injective (fun ha hb ↦ rlIntegralZeroOpLp_comp p ha hb)
      (fun ha ↦ injective_rlIntegralZeroOpLp p ha) hI_inj_smul fun {β} hβ {z₁ z₂} hid_eq ↦ ?_)
    (fun hm ↦ mth_root_of_semigroup_one_lp p hone hsemi hm) hms
  obtain ⟨c₁, hc₁⟩ := z₁; obtain ⟨c₂, hc₂⟩ := z₂
  have h0 := congr_arg (fun L : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) ↦ L (constOneLp p)) hid_eq
  rw [smul_apply, smul_apply, ContinuousLinearMap.id_apply] at h0
  have h0_coe : ((c₁ • constOneLp p : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) =
      ((c₂ • rlIntegralZeroOpLp p β hβ (constOneLp p) :
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) :=
    congr_arg (fun g : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) ↦ (g : ℝ → ℂ)) h0
  have h_ae_eq : ((c₁ • constOneLp p : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
      ((c₂ • rlIntegralZeroOpLp p β hβ (constOneLp p) :
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) := by rw [h0_coe]
  have h_lhs : ((c₁ • constOneLp p : Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c₁ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (Lp.coeFn_smul c₁ (constOneLp p)),
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (constOneLp_ae_eq p)] with t hsm h1
    rw [hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one]
  have h_rhs : ((c₂ • rlIntegralZeroOpLp p β hβ (constOneLp p) :
      Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ c₂ * (((t ^ β / Real.Gamma (β + 1) : ℝ) : ℂ)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (Lp.coeFn_smul c₂ (rlIntegralZeroOpLp p β hβ (constOneLp p))),
      rlIntegralZeroOpLp_constOneLp_ae_eq p hβ] with t hsm hrl
    rw [hsm, Pi.smul_apply, hrl, smul_eq_mul]
  set G : ℝ := Real.Gamma (β + 1); have hG_pos : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  set δ : ℝ := min (1 / 2) ((G / 2) ^ (1 / β))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (half_pos hG_pos) _)
  have hδ_le : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have : NeBot (ae (volume.restrict (Ioo 0 δ))) := ae_neBot.mpr (by simp [hδ_pos])
  obtain ⟨t, ht_mem, ht_eq, ht_l, ht_r⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and
      ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hδ_le) h_ae_eq).and
        ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hδ_le) h_lhs).and
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hδ_le) h_rhs)))).exists
  rw [ht_l, ht_r] at ht_eq
  have hnorm_eq := congr_arg norm ht_eq
  rw [mem_sphere_zero_iff_norm.mp hc₁, norm_mul, mem_sphere_zero_iff_norm.mp hc₂,
    one_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg ht_mem.1.le _) hG_pos.le)] at hnorm_eq
  have ht_pow_le : t ^ β ≤ G / 2 := by
    calc t ^ β ≤ ((G / 2) ^ (1 / β)) ^ β :=
          Real.rpow_le_rpow ht_mem.1.le (ht_mem.2.le.trans (min_le_right _ _)) hβ.le
      _ = G / 2 := by rw [one_div]; exact Real.rpow_inv_rpow (half_pos hG_pos).le hβ.ne'
  have hdiv_le : t ^ β / G ≤ 1 / 2 := by rw [div_le_div_iff₀ hG_pos (by norm_num)]; linarith
  linarith

private lemma scaled_family_satisfies_axioms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : ∀ {α : ℝ}, 0 < α → (E →L[ℂ] E)}
    (hI_semi : ∀ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β), I hα ∘L I hβ = I (add_pos hα hβ))
    (hI_cont : ContinuousOn (fun α : ℝ ↦ if hα : 0 < α then I hα else 0) (Ioi 0))
    (n : ℤ) :
    let J : ℝ → (E →L[ℂ] E) := fun α ↦ if hα : 0 < α then
      Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * α) • I hα else 0
    J 1 = I zero_lt_one ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) ∧
      (∃ ms : MetricSpace (E →L[ℂ] E),
        (inferInstance : TopologicalSpace (E →L[ℂ] E)) ≤ ms.toUniformSpace.toTopologicalSpace ∧
          @ContinuousOn _ _ _ ms.toUniformSpace.toTopologicalSpace J (Ioi 0)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩
  · rw [dite_eq_left zero_lt_one,
      show 2 * (n : ℂ) * Real.pi * Complex.I * ((1 : ℝ) : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_smul]
  · intro α β hα hβ
    rw [dite_eq_left hα, dite_eq_left hβ, dite_eq_left (add_pos hα hβ),
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      hI_semi, ← Complex.exp_add]
    congr 2; push_cast; ring
  · have hcont : ContinuousOn (fun α : ℝ ↦
        Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * α) •
          (if hα : 0 < α then I hα else 0)) (Ioi 0) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn.smul hI_cont
    refine ⟨inferInstance, le_rfl, hcont.congr fun α (hα : α ∈ Ioi 0) ↦ ?_⟩
    dsimp only; rw [dite_eq_left (mem_Ioi.mp hα), dite_eq_left (mem_Ioi.mp hα)]

/-- **Non-vacuity for `Thm:CMnopos` on $C([0, 1], \mathbb{C})$**: for every $n \in \mathbb{Z}$, the
scaled family $J_\alpha = e^{2 n \pi i \alpha} I_0^\alpha$ satisfies `(i)`, `(ii)`, and metric
continuity. -/
theorem scaled_rlIntegralZeroOpCont_satisfies_axioms (n : ℤ) :
    let J : ℝ → (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)) :=
      fun α ↦ if hα : 0 < α then
        Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * α) • rlIntegralZeroOpCont α hα
      else 0
    J 1 = rlIntegralZeroOpCont 1 zero_lt_one ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) ∧
      (∃ ms : MetricSpace (C(Icc (0 : ℝ) 1, ℂ) →L[ℂ] C(Icc (0 : ℝ) 1, ℂ)),
        (inferInstance : TopologicalSpace _) ≤ ms.toUniformSpace.toTopologicalSpace ∧
          @ContinuousOn _ _ _ ms.toUniformSpace.toTopologicalSpace J (Ioi 0)) :=
  scaled_family_satisfies_axioms (fun ha hb ↦ rlIntegralZeroOpCont_comp ha hb)
    (continuousOn_dite_Ioi_of_continuousOn_univ continuousOn_rlIntegralZeroOpCont) n

/-- **Non-vacuity for `Thm:CMnopos` on $L^p([0, 1])$ ($1 \le p \le \infty$)**: for every
$n \in \mathbb{Z}$, the scaled family $J_\alpha = e^{2 n \pi i \alpha} I_0^\alpha$ satisfies
`(i)`, `(ii)`, and metric continuity. -/
theorem scaled_rlIntegralZeroOpLp_satisfies_axioms (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    let J : ℝ → (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
        Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))) :=
      fun α ↦ if hα : 0 < α then
        Complex.exp (2 * (n : ℂ) * Real.pi * Complex.I * α) • rlIntegralZeroOpLp p α hα
      else 0
    J 1 = rlIntegralZeroOpLp p 1 zero_lt_one ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) ∧
      (∃ ms : MetricSpace (Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1)) →L[ℂ]
          Lp ℂ p (volume.restrict (Icc (0 : ℝ) 1))),
        (inferInstance : TopologicalSpace _) ≤ ms.toUniformSpace.toTopologicalSpace ∧
          @ContinuousOn _ _ _ ms.toUniformSpace.toTopologicalSpace J (Ioi 0)) :=
  scaled_family_satisfies_axioms (fun ha hb ↦ rlIntegralZeroOpLp_comp p ha hb)
    (continuousOn_dite_Ioi_of_continuousOn_univ (continuousOn_rlIntegralZeroOpLp p)) n

end Papers.arxiv_2608_00021

end
