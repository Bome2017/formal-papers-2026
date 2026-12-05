module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.BMTWeightFunction

/-!
# BMT Weight Function Growth Relations and Addition Semigroup

This module formalizes 1D and anisotropic weight-function growth relations (`WeightFunLe`,
`WeightFunEquiv`, `WeightFunLittleO`, `WeightFunLittleOComp`, `AnisoFunLe`, `AnisoFunEquiv`,
`AnisoFunLittleO`), invariance of `(ω₁)`, `(ω₃)`, `(ω₆)`, `(ω_nq)`, equivalence of `◁` and `◁_c`,
and closure of `𝒲₀`, `(ω₁)`, `(ω₃)`, `(ω₄)`, and `(ω_nq)` under pointwise addition.

## Main declarations

* `Papers.arxiv_2607_28112.WeightFunLe`, `WeightFunEquiv`, `WeightFunLittleO`,
  `WeightFunLittleOComp`: 1D weight function growth relations `⪯`, `∼`, `◁`, `◁_c`.
* `Papers.arxiv_2607_28112.weightFunEquiv_normGevreyBMT_gevrey`,
  `weightFunLittleOComp_of_weightFunLittleO`, `weightFunLittleO_of_weightFunLittleOComp`:
  Gevrey equivalence and `(ω₁)`/`(ω₆)` bridges between `◁` and `◁_c`.
* `Papers.arxiv_2607_28112.AnisoFunLe`, `AnisoFunEquiv`, `AnisoFunLittleO`: anisotropic growth
  relations along `Filter.cocompact`.
* `Papers.arxiv_2607_28112.HasOmega0.add`, `HasOmega1.add`, `HasOmega3.add`, `HasOmega4.add`,
  `HasOmegaNQ.add`, `IsBMTWeight.add`: abelian semigroup structure on `𝒲₀` and preservation of
  `(ω₁)` and `(ω_nq)`.

## Source correspondence

- `Convolvedweights.tex`:
  - Section 2.5: `WeightFunLe`,
    `WeightFunEquiv`, `WeightFunLittleO`, `AnisoFunLe`, `AnisoFunEquiv`, `AnisoFunLittleO`.
  - Section 2.4, Section 3.2:
    `WeightFunLittleOComp`, `weightFunLittleOComp_of_weightFunLittleO`,
    `weightFunLittleO_of_weightFunLittleOComp`, `HasOmega0.add`, `HasOmega1.add`,
    `HasOmega3.add`, `HasOmega4.add`, `HasOmegaNQ.add`, `IsBMTWeight.add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28112

open Filter MeasureTheory Set
open scoped Topology

/-! ### One-Dimensional Growth Relations -/

/-- The big-O growth relation `σ ⪯ τ`, meaning `τ(t) = O(σ(t))` as `t → +∞`. -/
def WeightFunLe (σ τ : ℝ → ℝ) : Prop := ∃ C ≥ (1 : ℝ), ∀ᶠ t in atTop, τ t ≤ C * σ t
theorem weightFunLe_def (σ τ : ℝ → ℝ) :
    WeightFunLe σ τ = (∃ C ≥ (1 : ℝ), ∀ᶠ t in atTop, τ t ≤ C * σ t) := by rfl
@[simp, grind =] theorem weightFunLe_iff {σ τ : ℝ → ℝ} :
    WeightFunLe σ τ ↔ ∃ C ≥ (1 : ℝ), ∀ᶠ t in atTop, τ t ≤ C * σ t := Iff.rfl
theorem weightFunLe_refl (σ : ℝ → ℝ) : WeightFunLe σ σ :=
  ⟨1, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩

/-- Transitivity of `WeightFunLe`. -/
theorem WeightFunLe.trans {σ τ ρ : ℝ → ℝ} (h1 : WeightFunLe σ τ) (h2 : WeightFunLe τ ρ) :
    WeightFunLe σ ρ := by
  rw [weightFunLe_iff] at h1 h2 ⊢
  rcases h1 with ⟨C₁, hC₁, hev₁⟩; rcases h2 with ⟨C₂, hC₂, hev₂⟩
  refine ⟨C₂ * C₁, by nlinarith, (hev₁.and hev₂).mono fun _ ⟨hτ, hρ⟩ ↦ ?_⟩
  exact le_trans hρ (by nlinarith [mul_le_mul_of_nonneg_left hτ (by linarith : 0 ≤ C₂)])

/-- Global `[0, ∞)` characterization of `WeightFunLe` for nonnegative functions with `σ → +∞`
and `τ` monotone on `[0, ∞)`. -/
theorem weightFunLe_iff_forall_nonneg {σ τ : ℝ → ℝ} (hσ_nonneg : ∀ t ≥ 0, 0 ≤ σ t)
    (hσ_top : Tendsto σ atTop atTop) (hτ_mono : MonotoneOn τ (Ici 0)) :
    WeightFunLe σ τ ↔ ∃ C ≥ (1 : ℝ), ∀ t ≥ 0, τ t ≤ C * σ t + C :=
  eventually_le_iff_global_bound hσ_nonneg hσ_top hτ_mono

/-- Equivalence of weight functions `σ ∼ τ`, defined as `σ ⪯ τ ∧ τ ⪯ σ`. -/
def WeightFunEquiv (σ τ : ℝ → ℝ) : Prop := WeightFunLe σ τ ∧ WeightFunLe τ σ
theorem weightFunEquiv_def (σ τ : ℝ → ℝ) :
    WeightFunEquiv σ τ = (WeightFunLe σ τ ∧ WeightFunLe τ σ) := by rfl
@[simp, grind =] theorem weightFunEquiv_iff {σ τ : ℝ → ℝ} :
    WeightFunEquiv σ τ ↔ WeightFunLe σ τ ∧ WeightFunLe τ σ := Iff.rfl
theorem weightFunEquiv_refl (σ : ℝ → ℝ) : WeightFunEquiv σ σ :=
  ⟨weightFunLe_refl σ, weightFunLe_refl σ⟩
theorem WeightFunEquiv.symm {σ τ : ℝ → ℝ} (h : WeightFunEquiv σ τ) : WeightFunEquiv τ σ :=
  ⟨(weightFunEquiv_iff.mp h).2, (weightFunEquiv_iff.mp h).1⟩
theorem WeightFunEquiv.trans {σ τ ρ : ℝ → ℝ} (h1 : WeightFunEquiv σ τ)
    (h2 : WeightFunEquiv τ ρ) : WeightFunEquiv σ ρ :=
  ⟨(weightFunEquiv_iff.mp h1).1.trans (weightFunEquiv_iff.mp h2).1,
    (weightFunEquiv_iff.mp h2).2.trans (weightFunEquiv_iff.mp h1).2⟩

/-- For every `s > 0`, `normGevreyBMT s` is equivalent to `gevreyWeightFun s`. -/
theorem weightFunEquiv_normGevreyBMT_gevrey {s : ℝ} (hs : 0 < s) :
    WeightFunEquiv (normGevreyBMT s) (gevreyWeightFun s) := by
  refine ⟨⟨2, by norm_num, ?_⟩, ⟨1, le_rfl, ?_⟩⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop (one_div_pos.mpr hs)).eventually_ge_atTop 2] with t ht h2
    rw [gevreyWeightFun_of_pos (lt_trans zero_lt_one ht), normGevreyBMT_of_one_lt ht]; linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [gevreyWeightFun_of_pos (lt_trans zero_lt_one ht), normGevreyBMT_of_one_lt ht]; linarith

/-- Preservation of `(ω₁)` under `WeightFunEquiv`. -/
theorem WeightFunEquiv.hasOmega1 {σ τ : ℝ → ℝ} (h : WeightFunEquiv σ τ)
    (hτ_nonneg : ∀ t ≥ 0, 0 ≤ τ t) (hτ_mono : MonotoneOn τ (Ici 0))
    (hσ_top : Tendsto σ atTop atTop) (h1 : HasOmega1 σ) : HasOmega1 τ := by
  rcases h with ⟨⟨C₁, hC₁, hev₁⟩, ⟨C₂, hC₂, hev₂⟩⟩
  rcases hasOmega1_iff.mp h1 with ⟨L, hL, hbound⟩
  have h2top : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop := tendsto_id.const_mul_atTop zero_lt_two
  have hev_comb : ∀ᶠ t in atTop, τ (2 * t) ≤ (2 * C₁ * L * C₂) * τ t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hσ_top.eventually_ge_atTop 1,
      h2top.eventually hev₁, hev₂] with t ht hσ1 hτ2 hστ
    have hb1 : σ (2 * t) ≤ 2 * L * σ t := by nlinarith [hbound t ht]
    have hb2 : τ (2 * t) ≤ C₁ * (2 * L * σ t) :=
      le_trans hτ2 (mul_le_mul_of_nonneg_left hb1 (by linarith))
    have hb3 : C₁ * (2 * L * σ t) ≤ C₁ * (2 * L * (C₂ * τ t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hστ (by linarith)) (by linarith)
    linarith
  have hτ_top : Tendsto τ atTop atTop := by
    have hC2p : (0 : ℝ) < C₂ := by linarith
    refine tendsto_atTop_mono' atTop (hev₂.mono fun _ ht ↦ ?_)
      (hσ_top.const_mul_atTop (inv_pos.mpr hC2p))
    simpa [inv_mul_eq_div] using (div_le_iff₀ hC2p).mpr (by linarith)
  exact hasOmega1_iff.mpr ((eventually_le_iff_global_bound hτ_nonneg hτ_top
    (fun _ hx _ hy hxy ↦ hτ_mono (mul_nonneg zero_le_two hx)
      (mul_nonneg zero_le_two hy) (by linarith))).mp
    ⟨2 * C₁ * L * C₂, by nlinarith [show 1 ≤ C₁ * L by nlinarith], hev_comb⟩)

/-- Preservation of `(ω₃)` under `WeightFunLe τ σ` (when `σ → +∞`). -/
theorem WeightFunLe.hasOmega3 {σ τ : ℝ → ℝ} (h : WeightFunLe τ σ)
    (hσ_top : Tendsto σ atTop atTop) (h3 : HasOmega3 σ) : HasOmega3 τ := by
  rcases h with ⟨C, hC, hev⟩
  rw [hasOmega3_iff]
  refine ⟨?_, squeeze_zero' ?_ ?_ (by simpa using h3.tendsto_div_nhds_zero.const_mul C)⟩
  · filter_upwards [h3.eventually_pos, hev] with t hσ hστ
    nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hσ_top.eventually_gt_atTop 0, hev]
      with t ht _ _
    exact div_nonneg (Real.log_nonneg ht) (by nlinarith : 0 ≤ τ t)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hσ_top.eventually_gt_atTop 0, hev]
      with t ht hσ _
    rw [mul_div_assoc', div_le_div_iff₀ (by nlinarith : 0 < τ t) hσ]
    nlinarith [Real.log_nonneg ht]

/-- Preservation of `(ω₃)` under `WeightFunEquiv`. -/
theorem WeightFunEquiv.hasOmega3 {σ τ : ℝ → ℝ} (h : WeightFunEquiv σ τ)
    (hσ_top : Tendsto σ atTop atTop) (h3 : HasOmega3 σ) : HasOmega3 τ :=
  (weightFunEquiv_iff.mp h).2.hasOmega3 hσ_top h3

private lemma hasOmega6_iter {σ : ℝ → ℝ} {H : ℝ} (hH : 1 ≤ H)
    (hbound : ∀ t ≥ 0, 2 * σ t ≤ σ (H * t) + H) :
    ∀ k : ℕ, ∀ t ≥ 0, (2 : ℝ) ^ k * σ t ≤ σ (H ^ k * t) + ((2 : ℝ) ^ k - 1) * H := by
  intro k; induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro t ht
    have h2 := ih (H * t) (mul_nonneg (by linarith) ht)
    have hmul := mul_le_mul_of_nonneg_left (hbound t ht) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    rw [show H ^ k * (H * t) = H ^ (k + 1) * t by rw [pow_succ, mul_assoc]] at h2
    rw [pow_succ']; linarith

/-- Preservation of `(ω₆)` under `WeightFunEquiv`. -/
theorem WeightFunEquiv.hasOmega6 {σ τ : ℝ → ℝ} (h : WeightFunEquiv σ τ)
    (hσ_nonneg : ∀ t ≥ 0, 0 ≤ σ t) (hτ_nonneg : ∀ t ≥ 0, 0 ≤ τ t)
    (hτ_mono : MonotoneOn τ (Ici 0)) (h6 : HasOmega6 σ) : HasOmega6 τ := by
  rcases h with ⟨⟨C₁, hC₁, hev₁⟩, ⟨C₂, hC₂, hev₂⟩⟩
  rcases hasOmega6_iff.mp h6 with ⟨H, hH, hbound⟩
  rcases eventually_atTop.mp (hev₁.and hev₂) with ⟨T, hT⟩
  let T₀ := max T 0
  rcases exists_nat_gt (2 * C₁ * C₂) with ⟨k, hk0⟩
  have hk : 2 * C₁ * C₂ ≤ (2 : ℝ) ^ k :=
    le_trans hk0.le (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  let H' := max (H ^ k) (max ((2 : ℝ) ^ k * H) (2 * τ T₀))
  have hHk_pos : (0 : ℝ) ≤ H ^ k := pow_nonneg (by linarith) k
  have hH'_ge : H ^ k ≤ H' := le_max_left _ _
  have hH'_nonneg : 0 ≤ H' := le_trans hHk_pos hH'_ge
  refine hasOmega6_iff.mpr ⟨H', le_trans (one_le_pow₀ hH) hH'_ge, fun t ht ↦ ?_⟩
  by_cases htT : T₀ ≤ t
  · have hC₂_pos : 0 < C₂ := by linarith
    have hτ1 : τ t ≤ C₁ * σ t := (hT t (le_trans (le_max_left T 0) htT)).1
    have hσ2 : σ (H ^ k * t) ≤ C₂ * τ (H ^ k * t) :=
      (hT (H ^ k * t) (by nlinarith [one_le_pow₀ hH (n := k), le_max_left T 0])).2
    have hiter := hasOmega6_iter hH hbound k t ht
    have hmul : 2 * τ t ≤ ((2 : ℝ) ^ k / C₂) * σ t := le_trans (by linarith)
      (mul_le_mul_of_nonneg_right ((le_div_iff₀ hC₂_pos).mpr hk) (hσ_nonneg t ht))
    have hstep1 : ((2 : ℝ) ^ k / C₂) * σ t ≤ (σ (H ^ k * t) + (2 : ℝ) ^ k * H) / C₂ := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hC₂_pos.le
    have hdiv_tau : σ (H ^ k * t) / C₂ ≤ τ (H ^ k * t) :=
      (div_le_iff₀ hC₂_pos).mpr (hσ2.trans_eq (mul_comm _ _))
    have hdiv_H : ((2 : ℝ) ^ k * H) / C₂ ≤ (2 : ℝ) ^ k * H :=
      div_le_self (by positivity) hC₂
    have hstep2 : (σ (H ^ k * t) + (2 : ℝ) ^ k * H) / C₂ ≤ τ (H ^ k * t) + (2 : ℝ) ^ k * H := by
      rw [add_div]; exact add_le_add hdiv_tau hdiv_H
    have hmono : τ (H ^ k * t) ≤ τ (H' * t) := hτ_mono (mul_nonneg hHk_pos ht)
      (mul_nonneg hH'_nonneg ht) (mul_le_mul_of_nonneg_right hH'_ge ht)
    have hH'H : (2 : ℝ) ^ k * H ≤ H' :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  · push Not at htT
    have hmono : τ t ≤ τ T₀ := hτ_mono ht (le_max_right T 0) htT.le
    have hH'ge : 2 * τ T₀ ≤ H' := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith [hτ_nonneg (H' * t) (mul_nonneg hH'_nonneg ht)]

/-- Preservation of `(ω_nq)` under `WeightFunLe σ τ` for nonnegative monotone `τ` on `[0, ∞)`. -/
theorem WeightFunLe.hasOmegaNQ {σ τ : ℝ → ℝ} (h : WeightFunLe σ τ)
    (hτ_nonneg : ∀ t ≥ 0, 0 ≤ τ t) (hτ_mono : MonotoneOn τ (Ici 0))
    (hnq : HasOmegaNQ σ) : HasOmegaNQ τ := by
  rcases h with ⟨C, hC, hev⟩; rcases eventually_atTop.mp hev with ⟨T, hT⟩
  let T₀ := max T 1
  have hT₀ : 1 ≤ T₀ := le_max_right T 1
  have hg_mono : Monotone (fun t : ℝ ↦ if t ≤ 0 then τ 0 else τ t) := fun a b hab ↦ by
    dsimp only; split_ifs with ha hb hb
    · exact le_rfl
    · exact hτ_mono (mem_Ici.mpr le_rfl) (le_of_not_ge hb) (le_of_not_ge hb)
    · linarith
    · exact hτ_mono (le_of_not_ge ha) (le_of_not_ge hb) hab
  have hmeas_div : ∀ s : Set ℝ, s ⊆ Ioi 0 → MeasurableSet s →
      AEStronglyMeasurable (fun t : ℝ ↦ τ t / t ^ 2) (volume.restrict s) := fun s hs hsm ↦
    (hg_mono.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable.congr
      ((ae_restrict_mem hsm).mono fun t ht ↦ by simp [not_le.mpr (hs ht)])
  have hIoc : IntegrableOn (fun t : ℝ ↦ τ t / t ^ 2) (Ioc 1 T₀) := by
    refine (integrableOn_const (C := τ T₀) (by simp [Real.volume_Ioc])).mono'
      (hmeas_div _ (fun _ ht ↦ lt_trans zero_lt_one ht.1) measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 ≤ t := le_trans zero_le_one ht.1.le
    rw [Real.norm_of_nonneg (div_nonneg (hτ_nonneg t ht0) (sq_nonneg t))]
    exact le_trans (div_le_self (hτ_nonneg t ht0) (by nlinarith [ht.1]))
      (hτ_mono ht0 (le_trans zero_le_one hT₀) ht.2)
  have hIoi : IntegrableOn (fun t : ℝ ↦ τ t / t ^ 2) (Ioi T₀) := by
    refine (((hasOmegaNQ_iff.mp hnq).mono_set (Ioi_subset_Ioi hT₀)).const_mul C).mono'
      (hmeas_div _ (fun _ ht ↦ lt_trans zero_lt_one (lt_of_le_of_lt hT₀ ht)) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_trans zero_le_one (hT₀.trans ht.le)
    rw [Real.norm_of_nonneg (div_nonneg (hτ_nonneg t ht0) (sq_nonneg t)), mul_div_assoc']
    exact div_le_div_of_nonneg_right (hT t (le_trans (le_max_left T 1) ht.le)) (sq_nonneg t)
  rw [hasOmegaNQ_iff, (Ioc_union_Ioi_eq_Ioi hT₀).symm]; exact hIoc.union hIoi

/-- Preservation of `(ω_nq)` under `WeightFunEquiv` for nonnegative monotone `τ` on `[0, ∞)`. -/
theorem WeightFunEquiv.hasOmegaNQ {σ τ : ℝ → ℝ} (h : WeightFunEquiv σ τ)
    (hτ_nonneg : ∀ t ≥ 0, 0 ≤ τ t) (hτ_mono : MonotoneOn τ (Ici 0))
    (hnq : HasOmegaNQ σ) : HasOmegaNQ τ :=
  (weightFunEquiv_iff.mp h).1.hasOmegaNQ hτ_nonneg hτ_mono hnq

/-- The little-o growth relation `σ ◁ τ`, meaning `τ(t) = o(σ(t))` as `t → +∞`. -/
def WeightFunLittleO (σ τ : ℝ → ℝ) : Prop := Tendsto (fun t : ℝ ↦ τ t / σ t) atTop (𝓝 0)
theorem weightFunLittleO_def (σ τ : ℝ → ℝ) :
    WeightFunLittleO σ τ = Tendsto (fun t : ℝ ↦ τ t / σ t) atTop (𝓝 0) := by rfl
@[simp, grind =] theorem weightFunLittleO_iff {σ τ : ℝ → ℝ} :
    WeightFunLittleO σ τ ↔ Tendsto (fun t : ℝ ↦ τ t / σ t) atTop (𝓝 0) := Iff.rfl

/-- From `σ ◁ τ`, deduce for every `c > 0` a global bound `τ t ≤ c * σ t + C` on `[0, ∞)`. -/
theorem WeightFunLittleO.exists_le_mul_add {σ τ : ℝ → ℝ} (h : WeightFunLittleO σ τ)
    (hσ_nonneg : ∀ t ≥ 0, 0 ≤ σ t) (hσ_top : Tendsto σ atTop atTop)
    (hτ_mono : MonotoneOn τ (Ici 0)) {c : ℝ} (hc : 0 < c) :
    ∃ C ≥ (1 : ℝ), ∀ t ≥ 0, τ t ≤ c * σ t + C := by
  rcases (Metric.tendsto_atTop.mp (weightFunLittleO_iff.mp h)) c hc with ⟨T₁, hT₁⟩
  rcases eventually_atTop.mp (hσ_top.eventually_gt_atTop 0) with ⟨T₂, hT₂⟩
  let T := max (max T₁ T₂) 0
  refine ⟨max 1 (τ T), le_max_left _ _, fun t ht ↦ ?_⟩
  by_cases htT : T ≤ t
  · have hdist : |τ t / σ t| < c := by
      simpa [Real.dist_eq, abs_div] using
        hT₁ t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) htT)
    have hσpos := hT₂ t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) htT)
    have hle := (div_le_iff₀ hσpos).mp ((le_abs_self _).trans hdist.le)
    linarith [le_trans zero_le_one (le_max_left 1 (τ T))]
  · push Not at htT
    linarith [hτ_mono ht (le_max_right _ _) htT.le, le_max_right 1 (τ T),
      mul_nonneg hc.le (hσ_nonneg t ht)]

private lemma tendsto_div_of_forall_pos_bound {σ τ : ℝ → ℝ} (hσ_top : Tendsto σ atTop atTop)
    (hτ_nonneg : ∀ t ≥ 0, 0 ≤ τ t)
    (hbound : ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ t ≥ 0, τ t ≤ (ε / 2) * σ t + C) :
    Tendsto (fun t : ℝ ↦ τ t / σ t) atTop (𝓝 0) := by
  refine tendsto_div_pos_of_forall_bound hσ_top
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hτ_nonneg _ ht) fun ε hε ↦ ?_
  rcases hbound (ε / 2) (half_pos hε) with ⟨C, hC⟩
  rcases eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
    (hσ_top.eventually_gt_atTop (4 * C / ε))) with ⟨T, hT⟩
  refine ⟨T, fun t ht ↦ ?_⟩
  rcases hT t ht with ⟨ht0, hσbig⟩
  have h1 : C ≤ (ε / 4) * σ t := by linarith [(div_lt_iff₀ hε).mp hσbig]
  linarith [hC t ht0]

/-- Global `[0, ∞)` characterization of `WeightFunLittleO` for nonnegative weights with `σ → +∞`
and `τ` monotone on `[0, ∞)`. -/
theorem weightFunLittleO_iff_forall_pos {σ τ : ℝ → ℝ} (hσ_nonneg : ∀ t ≥ 0, 0 ≤ σ t)
    (hσ_top : Tendsto σ atTop atTop) (hτ_nonneg : ∀ t ≥ 0, 0 ≤ τ t)
    (hτ_mono : MonotoneOn τ (Ici 0)) :
    WeightFunLittleO σ τ ↔ ∀ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ 0, τ t ≤ c * σ t + C :=
  ⟨fun h _ hc ↦ h.exists_le_mul_add hσ_nonneg hσ_top hτ_mono hc, fun h ↦
    tendsto_div_of_forall_pos_bound hσ_top hτ_nonneg fun ε hε ↦
      let ⟨C, _, hbound⟩ := h (ε / 2) (half_pos hε); ⟨C, hbound⟩⟩

/-- Irreflexivity of `WeightFunLittleO` when `σ → +∞`. -/
theorem WeightFunLittleO.not_refl {σ : ℝ → ℝ} (hσ : Tendsto σ atTop atTop) :
    ¬ WeightFunLittleO σ σ := fun h ↦ by
  have h1 : Tendsto (fun t : ℝ ↦ σ t / σ t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((hσ.eventually_gt_atTop 0).mono fun _ ht ↦ (div_self ht.ne').symm)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (weightFunLittleO_iff.mp h) h1
  norm_num at h01

/-- Composition little-o relation `σ ◁_c τ`: `∀ h > 0, ∃ C ≥ 1, ∀ t ≥ 0, τ t ≤ σ (h * t) + C`. -/
def WeightFunLittleOComp (σ τ : ℝ → ℝ) : Prop :=
  ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ 0, τ t ≤ σ (h * t) + C
theorem weightFunLittleOComp_def (σ τ : ℝ → ℝ) :
    WeightFunLittleOComp σ τ = (∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ 0, τ t ≤ σ (h * t) + C) := by
  rfl
@[simp, grind =] theorem weightFunLittleOComp_iff {σ τ : ℝ → ℝ} :
    WeightFunLittleOComp σ τ ↔ ∀ h > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ t ≥ 0, τ t ≤ σ (h * t) + C :=
  Iff.rfl

private lemma hasOmega1_iter {τ : ℝ → ℝ} {L : ℝ} (hL : 1 ≤ L)
    (hbound : ∀ t ≥ 0, τ (2 * t) ≤ L * τ t + L) :
    ∀ k : ℕ, ∃ M ≥ (1 : ℝ), ∀ t ≥ 0, τ ((2 : ℝ) ^ k * t) ≤ L ^ k * τ t + M := by
  intro k; induction k with
  | zero => exact ⟨1, le_rfl, fun _ _ ↦ by simp⟩
  | succ k ih =>
    rcases ih with ⟨M, hM, hstep⟩
    refine ⟨L * M + L, by nlinarith, fun t ht ↦ ?_⟩
    rw [show (2 : ℝ) ^ (k + 1) * t = 2 * ((2 : ℝ) ^ k * t) by rw [pow_succ', mul_assoc], pow_succ']
    nlinarith [hbound ((2 : ℝ) ^ k * t) (mul_nonneg (by positivity) ht), hstep t ht]

/-- If `τ` satisfies `(ω₁)` and `σ ◁ τ`, then `σ ◁_c τ`. -/
theorem weightFunLittleOComp_of_weightFunLittleO {σ τ : ℝ → ℝ} (hσ_nonneg : ∀ t ≥ 0, 0 ≤ σ t)
    (hσ_top : Tendsto σ atTop atTop) (hτ_mono : MonotoneOn τ (Ici 0)) (hτ1 : HasOmega1 τ)
    (hlo : WeightFunLittleO σ τ) : WeightFunLittleOComp σ τ := by
  rcases hasOmega1_iff.mp hτ1 with ⟨L, hL, hbound⟩; intro h hh
  rcases exists_nat_gt h⁻¹ with ⟨k, hk0⟩
  have hk : h⁻¹ ≤ (2 : ℝ) ^ k :=
    le_trans hk0.le (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  rcases hasOmega1_iter hL hbound k with ⟨M, hM, hiter⟩
  have hLk_pos : 0 < L ^ k := pow_pos (by linarith) k
  rcases hlo.exists_le_mul_add hσ_nonneg hσ_top hτ_mono (inv_pos.mpr hLk_pos) with ⟨C₀, hC₀, hle⟩
  refine ⟨L ^ k * C₀ + M, by nlinarith [one_le_pow₀ hL (n := k)], fun t ht ↦ ?_⟩
  have hht : 0 ≤ h * t := mul_nonneg hh.le ht
  have h1m : 1 ≤ (2 : ℝ) ^ k * h := by
    have hm := mul_le_mul_of_nonneg_right hk hh.le; rwa [inv_mul_cancel₀ hh.ne'] at hm
  have ht_le : t ≤ (2 : ℝ) ^ k * (h * t) := by
    calc t = 1 * t := (one_mul t).symm
      _ ≤ ((2 : ℝ) ^ k * h) * t := mul_le_mul_of_nonneg_right h1m ht
      _ = (2 : ℝ) ^ k * (h * t) := by ring
  have h1 : τ t ≤ τ ((2 : ℝ) ^ k * (h * t)) :=
    hτ_mono ht (mul_nonneg (by positivity) hht) ht_le
  have h2 := hiter (h * t) hht
  have h4 : L ^ k * τ (h * t) ≤ σ (h * t) + L ^ k * C₀ := by
    have hm := mul_le_mul_of_nonneg_left (hle (h * t) hht) hLk_pos.le
    rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hLk_pos.ne', one_mul] at hm
  linarith

/-- If `τ` satisfies `(ω₆)` and `σ ◁_c τ`, then `σ ◁ τ`. -/
theorem weightFunLittleO_of_weightFunLittleOComp {σ τ : ℝ → ℝ} (hσ_nonneg : ∀ t ≥ 0, 0 ≤ σ t)
    (hσ_top : Tendsto σ atTop atTop) (hτ_nonneg : ∀ t ≥ 0, 0 ≤ τ t) (hτ6 : HasOmega6 τ)
    (hcomp : WeightFunLittleOComp σ τ) : WeightFunLittleO σ τ := by
  rcases hasOmega6_iff.mp hτ6 with ⟨H, hH, hbound⟩
  refine tendsto_div_of_forall_pos_bound hσ_top hτ_nonneg fun ε hε ↦ ?_
  rcases exists_nat_gt (ε / 2)⁻¹ with ⟨k, hk0⟩
  have hk : (ε / 2)⁻¹ ≤ (2 : ℝ) ^ k :=
    le_trans hk0.le (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hHk_pos : (0 : ℝ) < H ^ k := pow_pos (by linarith) k
  rcases hcomp ((H ^ k)⁻¹) (inv_pos.mpr hHk_pos) with ⟨C₀, hC₀, hle⟩
  refine ⟨C₀ + H, fun t ht ↦ ?_⟩
  have hsub := hle (H ^ k * t) (mul_nonneg hHk_pos.le ht)
  rw [← mul_assoc, inv_mul_cancel₀ hHk_pos.ne', one_mul] at hsub
  have hcomb : (2 : ℝ) ^ k * τ t ≤ σ t + C₀ + (2 : ℝ) ^ k * H := by
    linarith [hasOmega6_iter hH hbound k t ht]
  have hdiv : τ t ≤ ((2 : ℝ) ^ k)⁻¹ * σ t + (C₀ + (2 : ℝ) ^ k * H) / (2 : ℝ) ^ k := by
    have hd := div_le_div_of_nonneg_right hcomb h2k_pos.le
    rwa [mul_div_cancel_left₀ _ h2k_pos.ne', add_assoc, add_div, div_eq_inv_mul] at hd
  have hinv_le : ((2 : ℝ) ^ k)⁻¹ ≤ ε / 2 := by
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr (half_pos hε)) hk
  have hconst : (C₀ + (2 : ℝ) ^ k * H) / (2 : ℝ) ^ k ≤ C₀ + H := by
    rw [add_div, mul_div_cancel_left₀ _ h2k_pos.ne']
    linarith [div_le_self (by linarith : 0 ≤ C₀) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k))]
  linarith [mul_le_mul_of_nonneg_right hinv_le (hσ_nonneg t ht)]

/-! ### Anisotropic Growth Relations on `Fin d → ℝ` -/

/-- Anisotropic big-O growth relation `σ ⪯ τ` along `Filter.cocompact (Fin d → ℝ)`. -/
def AnisoFunLe {d : ℕ} (σ τ : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ᶠ t in cocompact (Fin d → ℝ), τ t ≤ C * σ t
theorem anisoFunLe_def {d : ℕ} (σ τ : (Fin d → ℝ) → ℝ) :
    AnisoFunLe σ τ = (∃ C ≥ (1 : ℝ), ∀ᶠ t in cocompact (Fin d → ℝ), τ t ≤ C * σ t) := by rfl
@[simp, grind =] theorem anisoFunLe_iff {d : ℕ} {σ τ : (Fin d → ℝ) → ℝ} :
    AnisoFunLe σ τ ↔ ∃ C ≥ (1 : ℝ), ∀ᶠ t in cocompact (Fin d → ℝ), τ t ≤ C * σ t := Iff.rfl
theorem anisoFunLe_refl {d : ℕ} (σ : (Fin d → ℝ) → ℝ) : AnisoFunLe σ σ :=
  ⟨1, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩

/-- Transitivity of `AnisoFunLe`. -/
theorem AnisoFunLe.trans {d : ℕ} {σ τ ρ : (Fin d → ℝ) → ℝ}
    (h1 : AnisoFunLe σ τ) (h2 : AnisoFunLe τ ρ) : AnisoFunLe σ ρ := by
  rcases h1 with ⟨C₁, hC₁, hev₁⟩; rcases h2 with ⟨C₂, hC₂, hev₂⟩
  refine ⟨C₂ * C₁, by nlinarith, (hev₁.and hev₂).mono fun _ ⟨hτ, hρ⟩ ↦ ?_⟩
  exact le_trans hρ (by nlinarith [mul_le_mul_of_nonneg_left hτ (by linarith : 0 ≤ C₂)])

/-- Anisotropic equivalence `σ ∼ τ` along `Filter.cocompact (Fin d → ℝ)`. -/
def AnisoFunEquiv {d : ℕ} (σ τ : (Fin d → ℝ) → ℝ) : Prop := AnisoFunLe σ τ ∧ AnisoFunLe τ σ
theorem anisoFunEquiv_def {d : ℕ} (σ τ : (Fin d → ℝ) → ℝ) :
    AnisoFunEquiv σ τ = (AnisoFunLe σ τ ∧ AnisoFunLe τ σ) := by rfl
@[simp, grind =] theorem anisoFunEquiv_iff {d : ℕ} {σ τ : (Fin d → ℝ) → ℝ} :
    AnisoFunEquiv σ τ ↔ AnisoFunLe σ τ ∧ AnisoFunLe τ σ := Iff.rfl
theorem anisoFunEquiv_refl {d : ℕ} (σ : (Fin d → ℝ) → ℝ) : AnisoFunEquiv σ σ :=
  ⟨anisoFunLe_refl σ, anisoFunLe_refl σ⟩
theorem AnisoFunEquiv.symm {d : ℕ} {σ τ : (Fin d → ℝ) → ℝ} (h : AnisoFunEquiv σ τ) :
    AnisoFunEquiv τ σ := ⟨(anisoFunEquiv_iff.mp h).2, (anisoFunEquiv_iff.mp h).1⟩
theorem AnisoFunEquiv.trans {d : ℕ} {σ τ ρ : (Fin d → ℝ) → ℝ}
    (h1 : AnisoFunEquiv σ τ) (h2 : AnisoFunEquiv τ ρ) : AnisoFunEquiv σ ρ :=
  ⟨(anisoFunEquiv_iff.mp h1).1.trans (anisoFunEquiv_iff.mp h2).1,
    (anisoFunEquiv_iff.mp h2).2.trans (anisoFunEquiv_iff.mp h1).2⟩

/-- Anisotropic little-o relation `σ ◁ τ` along `Filter.cocompact (Fin d → ℝ)`. -/
def AnisoFunLittleO {d : ℕ} (σ τ : (Fin d → ℝ) → ℝ) : Prop :=
  Tendsto (fun t : Fin d → ℝ ↦ τ t / σ t) (cocompact (Fin d → ℝ)) (𝓝 0)
theorem anisoFunLittleO_def {d : ℕ} (σ τ : (Fin d → ℝ) → ℝ) : AnisoFunLittleO σ τ =
    Tendsto (fun t : Fin d → ℝ ↦ τ t / σ t) (cocompact (Fin d → ℝ)) (𝓝 0) := by rfl
@[simp, grind =] theorem anisoFunLittleO_iff {d : ℕ} {σ τ : (Fin d → ℝ) → ℝ} :
    AnisoFunLittleO σ τ ↔
      Tendsto (fun t : Fin d → ℝ ↦ τ t / σ t) (cocompact (Fin d → ℝ)) (𝓝 0) := Iff.rfl

/-- Irreflexivity of `AnisoFunLittleO` when `0 < d` and `σ → +∞` along `cocompact`. -/
theorem AnisoFunLittleO.not_refl {d : ℕ} (hd : 0 < d) {σ : (Fin d → ℝ) → ℝ}
    (hσ : Tendsto σ (cocompact (Fin d → ℝ)) atTop) : ¬ AnisoFunLittleO σ σ := by
  have : NeBot (cocompact (Fin d → ℝ)) := cocompact_neBot_iff.mpr ⟨fun hcomp ↦ by
    let i0 : Fin d := ⟨0, hd⟩
    have huniv : (fun v : Fin d → ℝ ↦ v i0) '' univ = univ := by
      ext r; exact ⟨fun _ ↦ mem_univ r, fun _ ↦ ⟨fun _ ↦ r, mem_univ _, rfl⟩⟩
    exact noncompact_univ ℝ (huniv ▸ hcomp.image (continuous_apply i0))⟩
  intro h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (anisoFunLittleO_iff.mp h)
    (tendsto_const_nhds.congr' ((hσ.eventually_gt_atTop 0).mono fun _ ht ↦ (div_self ht.ne').symm))
  norm_num at h01

/-! ### Semigroup Closure Under Pointwise Addition -/

/-- Pointwise addition preserves `(ω₀)`. -/
theorem HasOmega0.add {σ τ : ℝ → ℝ} (hσ : HasOmega0 σ) (hτ : HasOmega0 τ) : HasOmega0 (σ + τ) :=
  hasOmega0_iff.mpr ⟨fun t ht ↦ add_nonneg (hσ.nonneg ht) (hτ.nonneg ht),
    hσ.continuousOn.add hτ.continuousOn, hσ.monotoneOn.add hτ.monotoneOn,
    fun t ht ↦ by simp [hσ.eq_zero_of_mem_Icc ht, hτ.eq_zero_of_mem_Icc ht],
    hσ.tendsto_atTop.atTop_add_atTop hτ.tendsto_atTop⟩

/-- Pointwise addition preserves `(ω₁)` for nonnegative functions on `[0, ∞)`. -/
theorem HasOmega1.add {σ τ : ℝ → ℝ} (hσ : HasOmega1 σ) (hτ : HasOmega1 τ)
    (hσ_nonneg : ∀ t ≥ 0, 0 ≤ σ t) (hτ_nonneg : ∀ t ≥ 0, 0 ≤ τ t) : HasOmega1 (σ + τ) := by
  rcases hasOmega1_iff.mp hσ with ⟨L₁, hL₁, hb₁⟩
  rcases hasOmega1_iff.mp hτ with ⟨L₂, hL₂, hb₂⟩
  refine hasOmega1_iff.mpr ⟨L₁ + L₂, by linarith, fun t ht ↦ ?_⟩
  simp only [Pi.add_apply]; nlinarith [hb₁ t ht, hb₂ t ht, hσ_nonneg t ht, hτ_nonneg t ht]

/-- Pointwise addition preserves `(ω₃)` when `σ → +∞` and `τ` is eventually nonnegative. -/
theorem HasOmega3.add {σ τ : ℝ → ℝ} (hσ : HasOmega3 σ) (hσ_top : Tendsto σ atTop atTop)
    (hτ_nonneg : ∀ᶠ t in atTop, 0 ≤ τ t) : HasOmega3 (σ + τ) := by
  rw [hasOmega3_iff]
  refine ⟨?_, squeeze_zero' ?_ ?_ hσ.tendsto_div_nhds_zero⟩
  · filter_upwards [hσ.eventually_pos, hτ_nonneg] with t _ _
    simp only [Pi.add_apply]; linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hσ_top.eventually_gt_atTop 0, hτ_nonneg]
      with t ht _ _
    exact div_nonneg (Real.log_nonneg ht) (by simp only [Pi.add_apply]; linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hσ_top.eventually_gt_atTop 0, hτ_nonneg]
      with t ht hσp _
    simp only [Pi.add_apply]
    exact div_le_div_of_nonneg_left (Real.log_nonneg ht) hσp (by linarith)

/-- Pointwise addition preserves `(ω₄)`. -/
theorem HasOmega4.add {σ τ : ℝ → ℝ} (hσ : HasOmega4 σ) (hτ : HasOmega4 τ) : HasOmega4 (σ + τ) :=
  hasOmega4_iff.mpr (ConvexOn.add (hasOmega4_iff.mp hσ) (hasOmega4_iff.mp hτ))

/-- Pointwise addition preserves `(ω_nq)`. -/
theorem HasOmegaNQ.add {σ τ : ℝ → ℝ} (hσ : HasOmegaNQ σ) (hτ : HasOmegaNQ τ) :
    HasOmegaNQ (σ + τ) :=
  hasOmegaNQ_iff.mpr ((IntegrableOn.add (hasOmegaNQ_iff.mp hσ) (hasOmegaNQ_iff.mp hτ)).congr_fun
    (fun _ _ ↦ by simp [Pi.add_apply, add_div]) measurableSet_Ioi)

/-- The class `𝒲₀` of normalized BMT weight functions is closed under pointwise addition. -/
theorem IsBMTWeight.add {σ τ : ℝ → ℝ} (hσ : IsBMTWeight σ) (hτ : IsBMTWeight τ) :
    IsBMTWeight (σ + τ) :=
  isBMTWeight_iff.mpr ⟨hσ.hasOmega0.add hτ.hasOmega0,
    hσ.hasOmega3.add hσ.hasOmega0.tendsto_atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hτ.hasOmega0.nonneg ht),
    hσ.hasOmega4.add hτ.hasOmega4⟩

end Papers.arxiv_2607_28112

end
