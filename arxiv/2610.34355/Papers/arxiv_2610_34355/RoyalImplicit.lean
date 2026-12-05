module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, "Lempert left inverses of the
   Royal and Flat geodesics of the symmetrized bidisc", arXiv:2610.34355,
   https://arxiv.org/abs/2610.34355. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2610_34355.RoyalSchur

import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Implicit Royal Left Inverses via Rouché's Theorem

Existence, uniqueness, simplicity, and holomorphicity of the root $\lambda = H_\varphi(s, p) \in
\mathbb{D}$ of the equation $2\lambda - s + (2p - s\lambda)\varphi(\lambda) = 0$ for every
Schur-class function $\varphi \in \mathcal{S}$ and $(s, p) \in \mathbb{G}_2$. Formalizes
Proposition 2.3 of Naveen Gupta, *Lempert left inverses of the Royal and Flat geodesics of the
symmetrized bidisc* (`arXiv:2610.34355v1`).

## Main declarations

* `Papers.arxiv_2610_34355.royalImplicitEq`: the implicit equation
  $2\lambda - s + (2p - s\lambda)\varphi(\lambda)$.
* `Papers.arxiv_2610_34355.existsUnique_royalImplicitEq_eq_zero`,
  `Papers.arxiv_2610_34355.analyticOrderNatAt_royalImplicitEq_ext_eq_one`,
  `Papers.arxiv_2610_34355.cderiv_royalImplicitEq_ne_zero_of_eq_zero`: Rouché uniqueness and
  simplicity of the root in $\mathbb{D}$.
* `Papers.arxiv_2610_34355.royalLeftInverse`,
  `Papers.arxiv_2610_34355.royalLeftInverse_spec`,
  `Papers.arxiv_2610_34355.eq_royalLeftInverse_iff`,
  `Papers.arxiv_2610_34355.cderiv_royalImplicitEq_royalLeftInverse_ne_zero`,
  `Papers.arxiv_2610_34355.isHolomorphicToDisc_royalLeftInverse`: definition, specification,
  and holomorphicity of $H_\varphi : \mathbb{G}_2 \to \mathbb{D}$.

## Source correspondence

* Proposition 2.3 (`\label{prop}`, `arXiv:2610.34355v1`, lines 187–230):
  `royalImplicitEq`, `existsUnique_royalImplicitEq_eq_zero`,
  `analyticOrderNatAt_royalImplicitEq_ext_eq_one`, `cderiv_royalImplicitEq_ne_zero_of_eq_zero`,
  `royalLeftInverse`, `royalLeftInverse_spec`, `eq_royalLeftInverse_iff`,
  `cderiv_royalImplicitEq_royalLeftInverse_ne_zero`, `isHolomorphicToDisc_royalLeftInverse`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_34355

open Complex Filter Function Metric Set Topology
open scoped Complex.UnitDisc

section RoyalLeftInverseExistence

/-- The defining equation $2z - s + (2p - sz)\varphi(z) = 0$ for the royal Lempert left inverse
$H_\varphi(s, p)$. -/
def royalImplicitEq (φ : 𝔻 → ℂ) (s p : ℂ) (z : 𝔻) : ℂ :=
  2 * (z : ℂ) - s + (2 * p - s * (z : ℂ)) * φ z

/-- Definitional unfolding of `royalImplicitEq`. -/
theorem royalImplicitEq_def (φ : 𝔻 → ℂ) (s p : ℂ) (z : 𝔻) :
    royalImplicitEq φ s p z = 2 * (z : ℂ) - s + (2 * p - s * (z : ℂ)) * φ z := by rfl

@[simp, grind =] theorem royalImplicitEq_apply (φ : 𝔻 → ℂ) (s p : ℂ) (z : 𝔻) :
    royalImplicitEq φ s p z = 2 * (z : ℂ) - s + (2 * p - s * (z : ℂ)) * φ z := by rfl

private lemma exists_radius_gap_of_mem_symmetrizedBidisc {q : ℂ × ℂ} (hq : q ∈ symmetrizedBidisc) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧
      ∀ ζ : ℂ, δ₀ < ‖ζ‖ → ‖ζ‖ < 1 → ‖2 * q.2 - q.1 * ζ‖ < ‖2 * ζ - q.1‖ := by
  let ψ : ℂ → ℝ := fun ζ ↦ ‖2 * ζ - q.1‖ - ‖2 * q.2 - q.1 * ζ‖
  have hψ_cont : Continuous ψ := by fun_prop
  obtain ⟨ζ₀, hζ₀_sph, hζ₀_min⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩ hψ_cont.continuousOn
  have hm_pos : 0 < ψ ζ₀ := sub_pos.mpr
    (norm_two_mul_snd_sub_fst_mul_lt hq (mem_sphere_zero_iff_norm.mp hζ₀_sph))
  let δ₀ : ℝ := max (1 / 2) (1 - ψ ζ₀ / (2 * (2 + ‖q.1‖)))
  have h2s_pos : 0 < 2 + ‖q.1‖ := by positivity
  refine ⟨δ₀, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_, fun ζ hζ_gt hζ_lt ↦ ?_⟩
  · exact max_lt (by norm_num) (sub_lt_self 1 (div_pos hm_pos (by positivity)))
  · have hζ_pos : 0 < ‖ζ‖ :=
      lt_trans (by norm_num : (0 : ℝ) < 1 / 2) ((le_max_left _ _).trans_lt hζ_gt)
    let u : ℂ := ((‖ζ‖⁻¹ : ℝ) : ℂ) * ζ
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hζ_pos.le),
        inv_mul_cancel₀ hζ_pos.ne']
    have hdiff_norm : ‖ζ - u‖ = 1 - ‖ζ‖ := by
      have hsub : ζ - u = (((1 - ‖ζ‖⁻¹ : ℝ) : ℂ) * ζ) := by
        dsimp only [u]; push_cast; ring
      have hnonpos : 1 - ‖ζ‖⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hζ_pos).mpr hζ_lt.le)
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hnonpos]
      field_simp [hζ_pos.ne']
      ring
    have h1 : ‖2 * u - q.1‖ - 2 * (1 - ‖ζ‖) ≤ ‖2 * ζ - q.1‖ := by
      have htr := norm_sub_norm_le (2 * u - q.1) (2 * (u - ζ))
      rw [show (2 * u - q.1) - 2 * (u - ζ) = 2 * ζ - q.1 by ring, norm_mul, Complex.norm_ofNat,
        norm_sub_rev u ζ, hdiff_norm] at htr
      linarith
    have h2 : ‖2 * q.2 - q.1 * ζ‖ ≤ ‖2 * q.2 - q.1 * u‖ + ‖q.1‖ * (1 - ‖ζ‖) := by
      have htr := norm_add_le (2 * q.2 - q.1 * u) (-q.1 * (ζ - u))
      rw [show 2 * q.2 - q.1 * u + -q.1 * (ζ - u) = 2 * q.2 - q.1 * ζ by ring, norm_mul,
        norm_neg, hdiff_norm] at htr
      exact htr
    have hψu : ψ ζ₀ ≤ ψ u := hζ₀_min (mem_sphere_zero_iff_norm.mpr hu_norm)
    have hδ_sub : 1 - ψ ζ₀ / (2 * (2 + ‖q.1‖)) < ‖ζ‖ := (le_max_right _ _).trans_lt hζ_gt
    have hbound : (2 + ‖q.1‖) * (1 - ‖ζ‖) < ψ ζ₀ / 2 := by
      have hmul : 1 - ‖ζ‖ < ψ ζ₀ / (2 * (2 + ‖q.1‖)) := by linarith
      calc
        (2 + ‖q.1‖) * (1 - ‖ζ‖) < (2 + ‖q.1‖) * (ψ ζ₀ / (2 * (2 + ‖q.1‖))) :=
          mul_lt_mul_of_pos_left hmul h2s_pos
        _ = ψ ζ₀ / 2 := by field_simp [h2s_pos.ne']
    have hψζ : 0 < ψ ζ := by dsimp only [ψ] at hψu ⊢; linarith
    exact sub_pos.mp hψζ

private lemma rouche_count_royalImplicitEq {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass)
    {Φ : ℂ → ℂ} (hΦd : DifferentiableOn ℂ Φ (Metric.ball 0 1))
    (hΦ : ∀ w : 𝔻, Φ (w : ℂ) = φ w) (q : symmetrizedBidisc)
    {δ₀ ρ : ℝ}
    (hgap : ∀ ζ : ℂ, δ₀ < ‖ζ‖ → ‖ζ‖ < 1 → ‖2 * q.1.2 - q.1.1 * ζ‖ < ‖2 * ζ - q.1.1‖)
    (hρ_low : max δ₀ (‖q.1.1‖ / 2) < ρ) (hρ_lt : ρ < 1) (hρ_pos : 0 < ρ) :
    (∑ᶠ w ∈ Metric.ball (0 : ℂ) ρ,
        analyticOrderNatAt (fun w : ℂ ↦ 2 * w - q.1.1 + (2 * q.1.2 - q.1.1 * w) * Φ w) w) = 1 ∧
      ∃ w₀ ∈ Metric.ball (0 : ℂ) ρ,
        (2 * w₀ - q.1.1 + (2 * q.1.2 - q.1.1 * w₀) * Φ w₀ = 0) ∧
        analyticOrderNatAt (fun w : ℂ ↦ 2 * w - q.1.1 + (2 * q.1.2 - q.1.1 * w) * Φ w) w₀ = 1 ∧
        ∀ w ∈ Metric.ball (0 : ℂ) ρ,
          2 * w - q.1.1 + (2 * q.1.2 - q.1.1 * w) * Φ w = 0 → w = w₀ := by
  let f : ℂ → ℂ := fun w ↦ 2 * w - q.1.1
  let g : ℂ → ℂ := fun w ↦ (2 * q.1.2 - q.1.1 * w) * Φ w
  let F : ℂ → ℂ := fun w ↦ f w + g w
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hρ_lt)
  have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.closedBall 0 ρ) := fun w hw ↦
    hΦd.analyticAt_of_finiteDimensional (Metric.isOpen_ball.mem_nhds (hsub hw))
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall 0 ρ) := fun w _ ↦ by
    dsimp only [f]; fun_prop
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall 0 ρ) := fun w hw ↦
    AnalyticAt.mul (by fun_prop) (hΦ_an w hw)
  have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall 0 ρ) := hf_an.add hg_an
  have hs : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, ‖g ζ‖ < ‖f ζ‖ := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = ρ := mem_sphere_zero_iff_norm.mp hζ
    have hζ_lt : ‖ζ‖ < 1 := hζ_norm ▸ hρ_lt
    have hζ_gt : δ₀ < ‖ζ‖ := hζ_norm ▸ (lt_of_le_of_lt (le_max_left _ _) hρ_low)
    have hΦ_coe := hΦ (UnitDisc.mk ζ hζ_lt)
    rw [UnitDisc.coe_mk] at hΦ_coe
    have hΦ_bd : ‖Φ ζ‖ ≤ 1 := by
      rw [hΦ_coe]; exact (mem_schurClass.mp hφ).2 (UnitDisc.mk ζ hζ_lt)
    dsimp only [f, g]
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hΦ_bd).trans_lt (hgap ζ hζ_gt hζ_lt)
  have hrouche := TauCeti.rouche_add hf_an hg_an hs
  have hf_count : (∑ᶠ w ∈ Metric.ball (0 : ℂ) ρ, analyticOrderNatAt f w) = 1 := by
    classical
    let c₀ : ℂ := q.1.1 / 2
    have hc₀_ball : c₀ ∈ Metric.ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]
      simp only [c₀, norm_div, Complex.norm_ofNat]
      exact lt_of_le_of_lt (le_max_right _ _) hρ_low
    have hc₀_eq : f c₀ = 0 := by dsimp only [f, c₀]; ring
    have hsub1 : (({c₀} : Finset ℂ) : Set ℂ) ⊆ Metric.ball (0 : ℂ) ρ := by simpa using hc₀_ball
    have hsub2 : Metric.ball (0 : ℂ) ρ ∩ Function.support (fun w ↦ analyticOrderNatAt f w) ⊆
        (({c₀} : Finset ℂ) : Set ℂ) := by
      rintro w ⟨hwb, hws⟩
      simp only [Function.mem_support, ne_eq] at hws
      by_contra hne
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hne
      have hfw : f w ≠ 0 := fun h0 ↦ hne (by dsimp only [f, c₀] at h0 ⊢; linear_combination h0 / 2)
      exact hws (by
        simp [analyticOrderNatAt,
          (hf_an w (ball_subset_closedBall hwb)).analyticOrderAt_eq_zero.2 hfw])
    rw [finsum_mem_eq_sum_of_subset _ hsub2 hsub1, Finset.sum_singleton]
    have hd : deriv f c₀ ≠ 0 := by
      have hfd : HasDerivAt f 2 c₀ := by
        simpa [f] using ((hasDerivAt_id c₀).const_mul (2 : ℂ)).sub_const q.1.1
      rw [hfd.deriv]; norm_num
    have hord :=
      (hf_an c₀ (ball_subset_closedBall hc₀_ball)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd
    have hsub_eq : (fun w ↦ f w - f c₀) = f := by ext w; simp [hc₀_eq]
    rw [hsub_eq] at hord
    simp [analyticOrderNatAt, hord]
  have hF_count : (∑ᶠ w ∈ Metric.ball (0 : ℂ) ρ, analyticOrderNatAt F w) = 1 :=
    hrouche.symm.trans hf_count
  have hF_sph : ∀ ζ ∈ Metric.sphere (0 : ℂ) ρ, F ζ ≠ 0 := fun ζ hζ h0 ↦ by
    have hfg : ‖g ζ‖ = ‖f ζ‖ := by
      rw [show g ζ = -f ζ by linear_combination h0, norm_neg]
    exact (hs ζ hζ).ne hfg
  obtain ⟨a, ha_cb, hFa⟩ := TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero
    hρ_pos.le hF_sph
  obtain ⟨S, hS_iff, hS_sum⟩ := hF_an.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_cb hFa
  rw [hF_count] at hS_sum
  have hord_pos : ∀ w ∈ S, 1 ≤ analyticOrderNatAt F w := by
    intro w hwS
    obtain ⟨hw_ball, hFw0⟩ := (hS_iff w).mp hwS
    have hntop : analyticOrderAt F w ≠ ⊤ :=
      hF_an.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 ρ).isPreconnected
        ha_cb (ball_subset_closedBall hw_ball)
        (by simp [(hF_an a ha_cb).analyticOrderAt_eq_zero.2 hFa])
    have hn0 : analyticOrderAt F w ≠ 0 := by
      simp only [ne_eq, (hF_an w (ball_subset_closedBall hw_ball)).analyticOrderAt_eq_zero,
        not_not]
      exact hFw0
    cases hcase : analyticOrderAt F w with
    | top => exact absurd hcase hntop
    | coe n =>
      rcases n with _ | n
      · exact absurd hcase hn0
      · rw [analyticOrderNatAt, hcase, ENat.toNat_natCast]; omega
  have hcard_le : S.card ≤ 1 := by
    calc
      S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ w ∈ S, analyticOrderNatAt F w := Finset.sum_le_sum hord_pos
      _ = 1 := hS_sum.symm
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty] at hS_sum
    exact one_ne_zero hS_sum
  obtain ⟨w₀, hS_sing⟩ := Finset.card_eq_one.mp (le_antisymm hcard_le hS_ne.card_pos)
  have hw₀_mem : w₀ ∈ S := hS_sing ▸ Finset.mem_singleton_self w₀
  obtain ⟨hw₀_ball, hFw₀⟩ := (hS_iff w₀).mp hw₀_mem
  have hord_w₀ : analyticOrderNatAt F w₀ = 1 := by
    rw [hS_sing, Finset.sum_singleton] at hS_sum
    exact hS_sum.symm
  refine ⟨hF_count, w₀, hw₀_ball, hFw₀, hord_w₀, fun w hw_ball hFw ↦ ?_⟩
  have hw_mem : w ∈ S := (hS_iff w).mpr ⟨hw_ball, hFw⟩
  rw [hS_sing, Finset.mem_singleton] at hw_mem
  exact hw_mem

/-- For every `φ ∈ schurClass` and `q : symmetrizedBidisc`, the equation
`royalImplicitEq φ q.1.1 q.1.2 z = 0` has a unique solution `z : 𝔻`. -/
theorem existsUnique_royalImplicitEq_eq_zero {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass)
    (q : symmetrizedBidisc) : ∃! z : 𝔻, royalImplicitEq φ q.1.1 q.1.2 z = 0 := by
  obtain ⟨Φ, hΦd, hΦ⟩ := Disc.isHolomorphic_iff.mp (mem_schurClass.mp hφ).1
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hgap⟩ := exists_radius_gap_of_mem_symmetrizedBidisc q.2
  have hs_half : ‖q.1.1‖ / 2 < 1 := by
    linarith [norm_fst_lt_two_of_mem_symmetrizedBidisc q.2]
  have hm_lt : max δ₀ (‖q.1.1‖ / 2) < 1 := max_lt hδ₀_lt hs_half
  let ρ₁ : ℝ := (max δ₀ (‖q.1.1‖ / 2) + 1) / 2
  have hρ₁_low : max δ₀ (‖q.1.1‖ / 2) < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁_lt : ρ₁ < 1 := by dsimp only [ρ₁]; linarith
  have hρ₁_pos : 0 < ρ₁ := hδ₀_pos.trans ((le_max_left _ _).trans_lt hρ₁_low)
  obtain ⟨-, w₀, hw₀_ball, hFw₀, -, -⟩ :=
    rouche_count_royalImplicitEq hφ hΦd hΦ q hgap hρ₁_low hρ₁_lt hρ₁_pos
  have hw₀_lt : ‖w₀‖ < 1 := (mem_ball_zero_iff.mp hw₀_ball).trans hρ₁_lt
  let z₀ : 𝔻 := UnitDisc.mk w₀ hw₀_lt
  refine ⟨z₀, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [royalImplicitEq_apply, ← hΦ z₀]
    exact hFw₀
  · let ρ₂ : ℝ := (max (max δ₀ (‖q.1.1‖ / 2)) (max ‖w₀‖ ‖(z : ℂ)‖) + 1) / 2
    have hmax_lt : max (max δ₀ (‖q.1.1‖ / 2)) (max ‖w₀‖ ‖(z : ℂ)‖) < 1 :=
      max_lt hm_lt (max_lt hw₀_lt z.norm_lt_one)
    have hρ₂_low : max δ₀ (‖q.1.1‖ / 2) < ρ₂ := by
      dsimp only [ρ₂]; linarith [le_max_left (max δ₀ (‖q.1.1‖ / 2)) (max ‖w₀‖ ‖(z : ℂ)‖)]
    have hρ₂_lt : ρ₂ < 1 := by dsimp only [ρ₂]; linarith
    have hρ₂_pos : 0 < ρ₂ := hδ₀_pos.trans ((le_max_left _ _).trans_lt hρ₂_low)
    have hw₀_b2 : w₀ ∈ Metric.ball (0 : ℂ) ρ₂ := by
      rw [mem_ball_zero_iff]
      dsimp only [ρ₂]
      linarith [le_max_left ‖w₀‖ ‖(z : ℂ)‖,
        le_max_right (max δ₀ (‖q.1.1‖ / 2)) (max ‖w₀‖ ‖(z : ℂ)‖)]
    have hz_b2 : (z : ℂ) ∈ Metric.ball (0 : ℂ) ρ₂ := by
      rw [mem_ball_zero_iff]
      dsimp only [ρ₂]
      linarith [le_max_right ‖w₀‖ ‖(z : ℂ)‖,
        le_max_right (max δ₀ (‖q.1.1‖ / 2)) (max ‖w₀‖ ‖(z : ℂ)‖)]
    have hFz : 2 * (z : ℂ) - q.1.1 + (2 * q.1.2 - q.1.1 * (z : ℂ)) * Φ (z : ℂ) = 0 := by
      rw [hΦ z, ← royalImplicitEq_apply]; exact hz
    obtain ⟨-, u, -, -, -, hu_uniq⟩ :=
      rouche_count_royalImplicitEq hφ hΦd hΦ q hgap hρ₂_low hρ₂_lt hρ₂_pos
    exact UnitDisc.coe_inj.mp ((hu_uniq (z : ℂ) hz_b2 hFz).trans (hu_uniq w₀ hw₀_b2 hFw₀).symm)

/-- For any `φ ∈ schurClass`, `q : symmetrizedBidisc`, and any ambient extension `Φ : ℂ → ℂ`
agreeing with `φ` on `𝔻`, every solution `z : 𝔻` of `royalImplicitEq φ q.1.1 q.1.2 z = 0` has
vanishing order `1` at `(z : ℂ)`. -/
theorem analyticOrderNatAt_royalImplicitEq_ext_eq_one {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass)
    {Φ : ℂ → ℂ} (hΦ : ∀ w : 𝔻, Φ (w : ℂ) = φ w) (q : symmetrizedBidisc) {z : 𝔻}
    (hz : royalImplicitEq φ q.1.1 q.1.2 z = 0) :
    analyticOrderNatAt (fun w : ℂ ↦ 2 * w - q.1.1 + (2 * q.1.2 - q.1.1 * w) * Φ w) (z : ℂ) = 1 := by
  obtain ⟨Φ₀, hΦ₀d, hΦ₀⟩ := Disc.isHolomorphic_iff.mp (mem_schurClass.mp hφ).1
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hgap⟩ := exists_radius_gap_of_mem_symmetrizedBidisc q.2
  have hs_half : ‖q.1.1‖ / 2 < 1 := by
    linarith [norm_fst_lt_two_of_mem_symmetrizedBidisc q.2]
  let m : ℝ := max (max δ₀ (‖q.1.1‖ / 2)) ‖(z : ℂ)‖
  have hm_lt : m < 1 := max_lt (max_lt hδ₀_lt hs_half) z.norm_lt_one
  let ρ : ℝ := (m + 1) / 2
  have hm_lt_ρ : m < ρ := by dsimp only [ρ]; linarith
  have hρ_low : max δ₀ (‖q.1.1‖ / 2) < ρ := (le_max_left _ _).trans_lt hm_lt_ρ
  have hρ_lt : ρ < 1 := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := hδ₀_pos.trans ((le_max_left _ _).trans_lt hρ_low)
  have hz_ball : (z : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff]
    exact (le_max_right _ _).trans_lt hm_lt_ρ
  have hFz : 2 * (z : ℂ) - q.1.1 + (2 * q.1.2 - q.1.1 * (z : ℂ)) * Φ₀ (z : ℂ) = 0 := by
    rw [hΦ₀ z, ← royalImplicitEq_apply]; exact hz
  obtain ⟨-, w₀, -, -, hord₀, hw₀_uniq⟩ :=
    rouche_count_royalImplicitEq hφ hΦ₀d hΦ₀ q hgap hρ_low hρ_lt hρ_pos
  have hzw₀ : (z : ℂ) = w₀ := hw₀_uniq (z : ℂ) hz_ball hFz
  have hev : (fun w : ℂ ↦ 2 * w - q.1.1 + (2 * q.1.2 - q.1.1 * w) * Φ w) =ᶠ[𝓝 (z : ℂ)]
      fun w : ℂ ↦ 2 * w - q.1.1 + (2 * q.1.2 - q.1.1 * w) * Φ₀ w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr z.norm_lt_one)] with w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1 := hΦ (UnitDisc.mk w hw')
    have h2 := hΦ₀ (UnitDisc.mk w hw')
    rw [UnitDisc.coe_mk] at h1 h2
    rw [h1, h2]
  rw [TauCeti.analyticOrderNatAt_congr hev, hzw₀]
  exact hord₀

/-- Simplicity of solutions: if `φ ∈ schurClass`, `q : symmetrizedBidisc`, and
`royalImplicitEq φ q.1.1 q.1.2 z = 0`, then `Disc.cderiv (royalImplicitEq φ q.1.1 q.1.2) z ≠ 0`.
-/
theorem cderiv_royalImplicitEq_ne_zero_of_eq_zero {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass)
    (q : symmetrizedBidisc) {z : 𝔻} (hz : royalImplicitEq φ q.1.1 q.1.2 z = 0) :
    Disc.cderiv (royalImplicitEq φ q.1.1 q.1.2) z ≠ 0 := by
  obtain ⟨Φ, hΦd, hΦ⟩ := Disc.isHolomorphic_iff.mp (mem_schurClass.mp hφ).1
  let F : ℂ → ℂ := fun w ↦ 2 * w - q.1.1 + (2 * q.1.2 - q.1.1 * w) * Φ w
  have hF_ext : ∀ w : 𝔻, F (w : ℂ) = royalImplicitEq φ q.1.1 q.1.2 w := fun w ↦ by
    simp [F, hΦ w]
  have hord := analyticOrderNatAt_royalImplicitEq_ext_eq_one hφ hΦ q hz
  have hntop : analyticOrderAt F (z : ℂ) ≠ ⊤ := by
    intro htop
    change analyticOrderAt (fun w : ℂ ↦ 2 * w - q.1.1 + (2 * q.1.2 - q.1.1 * w) * Φ w) (z : ℂ) =
      ⊤ at htop
    simp [analyticOrderNatAt, htop] at hord
  have hord1 : analyticOrderAt F (z : ℂ) = 1 := by
    have hnat := Nat.cast_analyticOrderNatAt hntop
    rw [hord] at hnat
    exact_mod_cast hnat.symm
  have hFz : F (z : ℂ) = 0 := by rw [hF_ext z]; exact hz
  have hsub_eq : (fun w : ℂ ↦ F w - F (z : ℂ)) = F := by ext w; simp [hFz]
  have hF_an : AnalyticAt ℂ F (z : ℂ) :=
    AnalyticAt.add (by fun_prop)
      (AnalyticAt.mul (by fun_prop)
        (hΦd.analyticAt_of_finiteDimensional
          (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr z.norm_lt_one))))
  rw [Disc.cderiv_eq_deriv hF_ext z]
  rw [← hF_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero, hsub_eq]
  exact hord1

/-- The unique solution $H_\varphi(s, p) \in \mathbb{D}$ of
$2\lambda - s + (2p - s\lambda)\varphi(\lambda) = 0$ for $\varphi \in \mathcal{S}$ and
$(s, p) \in \mathbb{G}_2$. -/
noncomputable def royalLeftInverse (φ : 𝔻 → ℂ) (q : symmetrizedBidisc) : 𝔻 :=
  @dite 𝔻 (∃ z : 𝔻, royalImplicitEq φ q.1.1 q.1.2 z = 0) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `royalLeftInverse`. -/
theorem royalLeftInverse_def (φ : 𝔻 → ℂ) (q : symmetrizedBidisc) :
    royalLeftInverse φ q =
      @dite 𝔻 (∃ z : 𝔻, royalImplicitEq φ q.1.1 q.1.2 z = 0) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- Specification of `royalLeftInverse`: for `φ ∈ schurClass` and `q : symmetrizedBidisc`,
`royalImplicitEq φ q.1.1 q.1.2 (royalLeftInverse φ q) = 0`. -/
theorem royalLeftInverse_spec {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass) (q : symmetrizedBidisc) :
    royalImplicitEq φ q.1.1 q.1.2 (royalLeftInverse φ q) = 0 := by
  have hex : ∃ z : 𝔻, royalImplicitEq φ q.1.1 q.1.2 z = 0 :=
    (existsUnique_royalImplicitEq_eq_zero hφ q).exists
  rw [royalLeftInverse_def]
  split
  · next h => exact Classical.choose_spec h
  · next h => exact absurd hex h

/-- Characterization of `royalLeftInverse φ q`: `z = royalLeftInverse φ q` if and only if
`royalImplicitEq φ q.1.1 q.1.2 z = 0`. -/
theorem eq_royalLeftInverse_iff {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass) (q : symmetrizedBidisc)
    (z : 𝔻) : z = royalLeftInverse φ q ↔ royalImplicitEq φ q.1.1 q.1.2 z = 0 := by
  refine ⟨fun h ↦ h ▸ royalLeftInverse_spec hφ q, fun hz ↦ ?_⟩
  exact (existsUnique_royalImplicitEq_eq_zero hφ q).unique hz (royalLeftInverse_spec hφ q)

/-- Nonvanishing of the derivative of `royalImplicitEq φ q.1.1 q.1.2` at `royalLeftInverse φ q`.
-/
theorem cderiv_royalImplicitEq_royalLeftInverse_ne_zero {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass)
    (q : symmetrizedBidisc) :
    Disc.cderiv (royalImplicitEq φ q.1.1 q.1.2) (royalLeftInverse φ q) ≠ 0 :=
  cderiv_royalImplicitEq_ne_zero_of_eq_zero hφ q (royalLeftInverse_spec hφ q)

/-- For every `φ ∈ schurClass`, `royalLeftInverse φ : symmetrizedBidisc → 𝔻` is holomorphic. -/
theorem isHolomorphicToDisc_royalLeftInverse {φ : 𝔻 → ℂ} (hφ : φ ∈ schurClass) :
    IsHolomorphicToDisc (royalLeftInverse φ) := by
  classical
  rw [isHolomorphicToDisc_iff, isHolomorphicOnDomain_iff]
  obtain ⟨Φ, hΦd, hΦ⟩ := Disc.isHolomorphic_iff.mp (mem_schurClass.mp hφ).1
  let G : ℂ × ℂ → ℂ := fun q ↦
    if hq : q ∈ symmetrizedBidisc then (royalLeftInverse φ ⟨q, hq⟩ : ℂ) else 0
  refine ⟨G, fun q₀ hq₀ ↦ ?_, fun q ↦ by simp [G, q.2]⟩
  let q₀' : symmetrizedBidisc := ⟨q₀, hq₀⟩
  let w₀ : ℂ := (royalLeftInverse φ q₀' : ℂ)
  let F : (ℂ × ℂ) × ℂ → ℂ := fun x ↦ 2 * x.2 - x.1.1 + (2 * x.1.2 - x.1.1 * x.2) * Φ x.2
  have hΦ_an : AnalyticAt ℂ Φ w₀ :=
    hΦd.analyticAt_of_finiteDimensional
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (royalLeftInverse φ q₀').norm_lt_one))
  have hF_an : AnalyticAt ℂ F (q₀, w₀) := by
    have h1 : AnalyticAt ℂ (fun x : (ℂ × ℂ) × ℂ ↦ x.1.1) (q₀, w₀) :=
      analyticAt_fst.comp analyticAt_fst
    have h2 : AnalyticAt ℂ (fun x : (ℂ × ℂ) × ℂ ↦ x.1.2) (q₀, w₀) :=
      analyticAt_snd.comp analyticAt_fst
    have h3 : AnalyticAt ℂ (fun x : (ℂ × ℂ) × ℂ ↦ x.2) (q₀, w₀) := analyticAt_snd
    exact ((analyticAt_const.mul h3).sub h1).add
      (((analyticAt_const.mul h2).sub (h1.mul h3)).mul (hΦ_an.comp h3))
  have hF0 : F (q₀, w₀) = 0 := by
    dsimp only [F, w₀]
    rw [hΦ (royalLeftInverse φ q₀'), ← royalImplicitEq_apply]
    exact royalLeftInverse_spec hφ q₀'
  have hFd : deriv (fun w : ℂ ↦ F (q₀, w)) w₀ ≠ 0 := by
    rw [← Disc.cderiv_eq_deriv (φ := royalImplicitEq φ q₀.1 q₀.2) (fun w ↦ by simp [F, hΦ w])]
    exact cderiv_royalImplicitEq_royalLeftInverse_ne_zero hφ q₀'
  obtain ⟨g, hg_an, hgw₀, hgF, _⟩ := hF_an.exists_analyticAt_eventually_eq_zero_iff hF0 hFd
  have hg_lt : ∀ᶠ q in 𝓝 q₀, ‖g q‖ < 1 :=
    (hg_an.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds
      (by rw [mem_ball_zero_iff, hgw₀]; exact (royalLeftInverse φ q₀').norm_lt_one))).mono
      fun q hq ↦ mem_ball_zero_iff.mp hq
  have hev : G =ᶠ[𝓝 q₀] g := by
    filter_upwards [isOpen_symmetrizedBidisc.mem_nhds hq₀, hgF, hg_lt] with q hq hFq hglt
    simp only [G, hq, ↓reduceDIte]
    let z : 𝔻 := UnitDisc.mk (g q) hglt
    have hz : royalImplicitEq φ q.1 q.2 z = 0 := by
      rw [royalImplicitEq_apply, ← hΦ z, UnitDisc.coe_mk]
      exact hFq
    exact congrArg UnitDisc.coe ((eq_royalLeftInverse_iff hφ ⟨q, hq⟩ z).mpr hz).symm
  exact (hg_an.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt

end RoyalLeftInverseExistence

end Papers.arxiv_2610_34355
