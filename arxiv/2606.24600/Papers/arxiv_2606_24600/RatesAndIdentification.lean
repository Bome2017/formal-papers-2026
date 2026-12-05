module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Xia, Min Tao, "Bridging
   Identification and Second-Order Acceleration: A Fast Alternating Minimization Framework for
   Composite Optimization", arXiv:2606.24600 (v1), https://arxiv.org/abs/2606.24600v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24600.Defs
public import Papers.arxiv_2606_24600.DescentAndGlobal

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Kurdyka–Łojasiewicz Convergence Rates and Finite Support Identification

This module establishes the local convergence rates of SCN-PG under the Kurdyka–Łojasiewicz
exponent property, the active-subspace inclusion and cardinality bounds for vanishing thresholds,
and finite-time identification of the active support manifold for `arXiv:2606.24600v1`.

## Main declarations

* `Papers.arxiv_2606_24600.scnPg_kl_convergence_rates`: tail error bound, linear convergence
  for KL exponents `θ ∈ (0, 1 / 2]`, and polynomial convergence `O(k^{-(1 - θ) / (2θ - 1)})` for
  `θ ∈ (1 / 2, 1)`.
* `Papers.arxiv_2606_24600.activeSubspace_superset_and_card_bound`: eventual inclusion
  `supp(xBar) ⊆ S^k` and cardinality sandwich bound.
* `Papers.arxiv_2606_24600.scnPg_finite_support_identification`: finite-time support
  identification `S^k = supp(xBar)` under step-length power thresholds.

## Source correspondence

Read against `cubic20260620updater.tex` (`arXiv:2606.24600v1`,
Sections 4–5, lines 1095–1274):

* `\label{thm:KL_rate}`, `\label{keyin}`: `scnPg_kl_convergence_rates`.
* `\label{lem:identify_general}`: `activeSubspace_superset_and_card_bound`.
* `\label{thm:Finite_identify_KL_general}`: `scnPg_finite_support_identification`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2606_24600

/-! ### Real Power Inequalities and Tail-Sum Helpers -/

section RealPowerHelpers

private lemma rpow_sub_rpow_ge_of_one_sub_theta {θ t s : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 ≤ t) (hts : t ≤ s) (hs : 0 < s) :
    (1 - θ) * s ^ (-θ) * (s - t) ≤ s ^ (1 - θ) - t ^ (1 - θ) := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · simp
  · have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
    let f : ℝ → ℝ := fun x ↦ x ^ (1 - θ)
    have hcont : ContinuousOn f (Set.Icc t s) :=
      (Real.continuous_rpow_const h1θ.le).continuousOn
    have hderiv : ∀ x ∈ Set.Ioo t s, HasDerivAt f ((1 - θ) * x ^ (-θ)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_of_le_of_lt ht hx.1
      have hd := Real.hasDerivAt_rpow_const (p := 1 - θ) (Or.inl hx_pos.ne')
      have hexp : (1 - θ) - 1 = -θ := by ring
      rwa [hexp] at hd
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
    have hc_pos : 0 < c := lt_of_le_of_lt ht hc.1
    have hpow_le : s ^ (-θ) ≤ c ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith [hθ.1])
    have heq : f s - f t = (1 - θ) * c ^ (-θ) * (s - t) :=
      ((eq_div_iff (sub_ne_zero.2 hlt.ne')).1 hslope).symm
    rw [show s ^ (1 - θ) - t ^ (1 - θ) = f s - f t from rfl, heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le h1θ.le) (sub_nonneg.2 hts)

private lemma rpow_le_rpow_min_of_le_one {t p q : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp : 0 < p) (hq : 0 < q) :
    t ^ p ≤ t ^ min p q ∧ t ^ q ≤ t ^ min p q := by
  have hmin : 0 < min p q := lt_min hp hq
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow hq.ne', Real.zero_rpow hmin.ne']
  · exact ⟨Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (min_le_left p q),
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (min_le_right p q)⟩

private lemma neg_rpow_sub_ge_of_gt_half {θ t s : ℝ}
    (hθ : θ ∈ Set.Ioo (1 / 2 : ℝ) 1) (ht : 0 < t) (hts : t ≤ s) :
    ((2 * θ - 1) / (1 - θ)) * s ^ (-θ / (1 - θ)) * (s - t) ≤
      t ^ ((1 - 2 * θ) / (1 - θ)) - s ^ ((1 - 2 * θ) / (1 - θ)) := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · simp
  · have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
    have h2θ : 0 < 2 * θ - 1 := by linarith [hθ.1]
    let α : ℝ := (1 - 2 * θ) / (1 - θ)
    let f : ℝ → ℝ := fun x ↦ x ^ α
    have hcont : ContinuousOn f (Set.Icc t s) := by
      intro x hx
      exact (Real.continuousAt_rpow_const x α
        (Or.inl (lt_of_lt_of_le ht hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo t s,
        HasDerivAt f (-((2 * θ - 1) / (1 - θ)) * x ^ (-θ / (1 - θ))) x := by
      intro x hx
      have hx_pos : 0 < x := ht.trans hx.1
      have hd := Real.hasDerivAt_rpow_const (p := α) (Or.inl hx_pos.ne')
      have hcoeff : α = -((2 * θ - 1) / (1 - θ)) := by dsimp [α]; ring
      have hexp : α - 1 = -θ / (1 - θ) := by
        dsimp [α]; field_simp [h1θ.ne']; ring
      have hd' : HasDerivAt f (α * x ^ (-θ / (1 - θ))) x := by
        dsimp only [f]; rwa [hexp] at hd
      rwa [hcoeff] at hd'
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt hcont hderiv
    have hc_pos : 0 < c := ht.trans hc.1
    have hexp_nonpos : -θ / (1 - θ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.1]) h1θ.le
    have hpow_le : s ^ (-θ / (1 - θ)) ≤ c ^ (-θ / (1 - θ)) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le hexp_nonpos
    have heq : f t - f s = ((2 * θ - 1) / (1 - θ)) * c ^ (-θ / (1 - θ)) * (s - t) := by
      have hmul := (eq_div_iff (sub_ne_zero.2 hlt.ne')).1 hslope
      linarith
    rw [show t ^ α - s ^ α = f t - f s from rfl, heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (div_nonneg h2θ.le h1θ.le)) (sub_nonneg.2 hts)

private lemma summable_add_nat_left {a : ℕ → ℝ} (hsum : Summable a) (k : ℕ) :
    Summable (fun p : ℕ ↦ a (k + p)) :=
  ((summable_nat_add_iff k).2 hsum).congr fun p ↦ by rw [Nat.add_comm]

private lemma tail_sum_properties {a : ℕ → ℝ}
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k) (hsum : Summable a) :
    (∀ k : ℕ, 0 ≤ ∑' p : ℕ, a (k + p)) ∧
      Antitone (fun k : ℕ ↦ ∑' p : ℕ, a (k + p)) ∧
      (∀ k ≥ 1, (∑' p : ℕ, a (k - 1 + p)) - (∑' p : ℕ, a (k + p)) = a (k - 1)) := by
  have hsum_shift := summable_add_nat_left hsum
  have hnonneg : ∀ k : ℕ, 0 ≤ ∑' p : ℕ, a (k + p) := fun k ↦
    tsum_nonneg fun p ↦ ha_nonneg (k + p)
  have hstep : ∀ k ≥ 1, (∑' p : ℕ, a (k - 1 + p)) - (∑' p : ℕ, a (k + p)) = a (k - 1) := by
    intro k hk
    have hhs : HasSum (fun p : ℕ ↦ a (k + p)) ((∑' p : ℕ, a (k - 1 + p)) - a (k - 1)) := by
      have h0 : HasSum (fun p : ℕ ↦ a (k - 1 + p))
          (((∑' p : ℕ, a (k - 1 + p)) - a (k - 1)) +
            ∑ i ∈ Finset.range 1, a (k - 1 + i)) := by
        simpa [Finset.sum_range_one, sub_add_cancel] using (hsum_shift (k - 1)).hasSum
      have h1 := (hasSum_nat_add_iff (f := fun p : ℕ ↦ a (k - 1 + p)) 1).2 h0
      have hidx : (fun p : ℕ ↦ a (k - 1 + (p + 1))) = fun p : ℕ ↦ a (k + p) := by
        ext p; congr 1; omega
      rwa [hidx] at h1
    rw [hhs.tsum_eq]
    ring
  have hant : Antitone (fun k : ℕ ↦ ∑' p : ℕ, a (k + p)) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hs := hstep (k + 1) (Nat.le_add_left 1 k)
      rw [Nat.add_sub_cancel] at hs
      linarith [ha_nonneg k]
  exact ⟨hnonneg, hant, hstep⟩

private lemma norm_sub_limit_le_tail_sum {n : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : Tendsto x atTop (𝓝 xBar))
    {a : ℕ → ℝ} (ha_nonneg : ∀ k : ℕ, 0 ≤ a k) (hsum : Summable a)
    (hstep : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ a k) (k : ℕ) :
    ‖x k - xBar‖ ≤ ∑' p : ℕ, a (k + p) := by
  have hsum_shift : Summable (fun p : ℕ ↦ a (k + p)) := summable_add_nat_left hsum k
  have hfinite : ∀ N : ℕ, ‖x k - x (k + N)‖ ≤ ∑' p : ℕ, a (k + p) := by
    intro N
    have htel : x (k + N) - x k = ∑ p ∈ Finset.range N, (x (k + p + 1) - x (k + p)) := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc, add_comm (x (k + m) - x k),
          sub_add_sub_cancel]
    calc ‖x k - x (k + N)‖
        = ‖x (k + N) - x k‖ := norm_sub_rev _ _
      _ ≤ ∑ p ∈ Finset.range N, ‖x (k + p + 1) - x (k + p)‖ := by
          rw [htel]; exact norm_sum_le _ _
      _ ≤ ∑ p ∈ Finset.range N, a (k + p) :=
          Finset.sum_le_sum fun p _ ↦ hstep (k + p)
      _ ≤ ∑' p : ℕ, a (k + p) :=
          hsum_shift.sum_le_tsum (Finset.range N) fun p _ ↦ ha_nonneg (k + p)
  have htend : Tendsto (fun N : ℕ ↦ ‖x k - x (k + N)‖) atTop (𝓝 ‖x k - xBar‖) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_dist_tendsto_zero.1 (hxBar.comp (tendsto_add_atTop_nat k)))
      (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Nat.add_comm N k, Real.norm_eq_abs, dist_eq_norm, ← norm_sub_rev xBar (x (k + N)),
      ← sub_sub_sub_cancel_left (x (k + N)) xBar (x k)]
    exact abs_norm_sub_norm_le _ _
  exact le_of_tendsto htend (Eventually.of_forall hfinite)

end RealPowerHelpers

/-! ### Attouch–Bolte Rate Recurrences -/

section RateRecurrences

private lemma linear_rate_of_tail_recurrence
    {Δ : ℕ → ℝ} {CHat : ℝ} (hCHat : 0 < CHat)
    (hΔ_nonneg : ∀ k : ℕ, 0 ≤ Δ k) {K : ℕ}
    (hrec : ∀ k ≥ max K 1, Δ k ≤ CHat * (Δ (k - 1) - Δ k)) :
    ∃ CHat₁ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ k ≥ max K 1, Δ k ≤ CHat₁ * ρ ^ k := by
  let K₀ := max K 1
  let ρ : ℝ := CHat / (1 + CHat)
  have hden_pos : 0 < 1 + CHat := by linarith
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hCHat hden_pos, (div_lt_one hden_pos).2 (by linarith)⟩
  have hstep : ∀ m : ℕ, Δ (K₀ + m) ≤ ρ ^ m * Δ K₀ := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hk : K₀ ≤ K₀ + (j + 1) := Nat.le_add_right K₀ (j + 1)
      have h1 := hrec (K₀ + (j + 1)) hk
      have hsub : K₀ + (j + 1) - 1 = K₀ + j := by omega
      rw [hsub] at h1
      have hmul : (1 + CHat) * Δ (K₀ + (j + 1)) ≤ CHat * Δ (K₀ + j) := by linarith
      have hdiv : Δ (K₀ + (j + 1)) ≤ ρ * Δ (K₀ + j) := by
        dsimp only [ρ]
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        linarith
      calc Δ (K₀ + (j + 1))
          ≤ ρ * Δ (K₀ + j) := hdiv
        _ ≤ ρ * (ρ ^ j * Δ K₀) := mul_le_mul_of_nonneg_left ih hρ_mem.1.le
        _ = ρ ^ (j + 1) * Δ K₀ := by rw [pow_succ']; ring
  let CHat₁ : ℝ := (Δ K₀ + 1) * (ρ ^ K₀)⁻¹
  have hCHat₁_pos : 0 < CHat₁ :=
    mul_pos (by linarith [hΔ_nonneg K₀]) (inv_pos.2 (pow_pos hρ_mem.1 K₀))
  refine ⟨CHat₁, hCHat₁_pos, ρ, hρ_mem, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : ρ ^ m = (ρ ^ K₀)⁻¹ * ρ ^ (K₀ + m) := by
    rw [pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_pos hρ_mem.1 K₀).ne', one_mul]
  calc Δ (K₀ + m)
      ≤ ρ ^ m * Δ K₀ := hstep m
    _ ≤ ρ ^ m * (Δ K₀ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hρ_mem.1.le m)
    _ = CHat₁ * ρ ^ (K₀ + m) := by
        dsimp only [CHat₁]; rw [hpow]; ring

private lemma sublinear_rate_of_tail_recurrence
    {Δ : ℕ → ℝ} {CHat θ : ℝ} (hCHat : 0 < CHat) (hθ : θ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hΔ_pos : ∀ k : ℕ, 0 < Δ k) (hΔ_ant : Antitone Δ) {K : ℕ}
    (hrec : ∀ k ≥ max K 1,
      Δ k ^ (θ / (1 - θ)) ≤ CHat ^ (θ / (1 - θ)) * (Δ (k - 1) - Δ k)) :
    ∃ CHat₂ > 0, ∃ K' : ℕ, ∀ k ≥ K', Δ k ≤ CHat₂ * (k : ℝ) ^ (-(1 - θ) / (2 * θ - 1)) := by
  let K₀ := max K 1
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have h2θ : 0 < 2 * θ - 1 := by linarith [hθ.1]
  have hθ_pos : 0 < θ := by linarith [hθ.1]
  let α : ℝ := (1 - 2 * θ) / (1 - θ)
  have hα_neg : α < 0 := div_neg_of_neg_of_pos (by linarith [hθ.1]) h1θ
  let c₁ : ℝ := ((2 * θ - 1) / (2 * (1 - θ))) * CHat ^ (-θ / (1 - θ))
  have hc₁_pos : 0 < c₁ :=
    mul_pos (div_pos h2θ (by linarith)) (Real.rpow_pos_of_pos hCHat _)
  let q : ℝ := (2 * θ - 1) / θ
  have hq_pos : 0 < q := div_pos h2θ hθ_pos
  have h2q_gt : 1 < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq_pos
  let c₂ : ℝ := ((2 : ℝ) ^ q - 1) * Δ 0 ^ α
  have hc₂_pos : 0 < c₂ := mul_pos (by linarith) (Real.rpow_pos_of_pos (hΔ_pos 0) _)
  let c₀ : ℝ := min c₁ c₂
  have hc₀_pos : 0 < c₀ := lt_min hc₁_pos hc₂_pos
  have hstep : ∀ k ≥ K₀, c₀ ≤ Δ k ^ α - Δ (k - 1) ^ α := by
    intro k hk
    have hmvt := neg_rpow_sub_ge_of_gt_half hθ (hΔ_pos k) (hΔ_ant (Nat.sub_le k 1))
    by_cases hcase : Δ k ^ (-θ / (1 - θ)) ≤ 2 * Δ (k - 1) ^ (-θ / (1 - θ))
    · have hhalf : (1 / 2 : ℝ) * Δ k ^ (-θ / (1 - θ)) ≤ Δ (k - 1) ^ (-θ / (1 - θ)) := by linarith
      have hdiff_nonneg : 0 ≤ Δ (k - 1) - Δ k := sub_nonneg.2 (hΔ_ant (Nat.sub_le k 1))
      have h1 : ((2 * θ - 1) / (2 * (1 - θ))) * Δ k ^ (-θ / (1 - θ)) * (Δ (k - 1) - Δ k) ≤
          Δ k ^ α - Δ (k - 1) ^ α := by
        have hmul := mul_le_mul_of_nonneg_left hhalf (div_nonneg h2θ.le h1θ.le)
        have hmul2 := mul_le_mul_of_nonneg_right hmul hdiff_nonneg
        have hrewrite : ((2 * θ - 1) / (1 - θ)) * ((1 / 2) * Δ k ^ (-θ / (1 - θ))) *
            (Δ (k - 1) - Δ k) =
            ((2 * θ - 1) / (2 * (1 - θ))) * Δ k ^ (-θ / (1 - θ)) * (Δ (k - 1) - Δ k) := by
          field_simp [h1θ.ne']
        linarith
      have hrec_k := hrec k hk
      have hneg_pos : 0 < Δ k ^ (-θ / (1 - θ)) := Real.rpow_pos_of_pos (hΔ_pos k) _
      have hprod1 : Δ k ^ (-θ / (1 - θ)) * Δ k ^ (θ / (1 - θ)) = 1 := by
        rw [← Real.rpow_add (hΔ_pos k)]
        have hexp0 : -θ / (1 - θ) + θ / (1 - θ) = 0 := by ring
        rw [hexp0, Real.rpow_zero]
      have hprod2 : Δ k ^ (-θ / (1 - θ)) * CHat ^ (θ / (1 - θ)) * (Δ (k - 1) - Δ k) ≥ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hrec_k hneg_pos.le
        linarith [show Δ k ^ (-θ / (1 - θ)) * (CHat ^ (θ / (1 - θ)) * (Δ (k - 1) - Δ k)) =
          Δ k ^ (-θ / (1 - θ)) * CHat ^ (θ / (1 - θ)) * (Δ (k - 1) - Δ k) by ring]
      have hCHat_inv : CHat ^ (-θ / (1 - θ)) * CHat ^ (θ / (1 - θ)) = 1 := by
        rw [← Real.rpow_add hCHat]
        have hexp0 : -θ / (1 - θ) + θ / (1 - θ) = 0 := by ring
        rw [hexp0, Real.rpow_zero]
      have hlow : CHat ^ (-θ / (1 - θ)) ≤
          Δ k ^ (-θ / (1 - θ)) * (Δ (k - 1) - Δ k) := by
        have hCHat_pos : 0 < CHat ^ (θ / (1 - θ)) := Real.rpow_pos_of_pos hCHat _
        nlinarith [hCHat_inv]
      have h2 : c₁ ≤ ((2 * θ - 1) / (2 * (1 - θ))) *
          Δ k ^ (-θ / (1 - θ)) * (Δ (k - 1) - Δ k) := by
        dsimp only [c₁]
        have hpos_c : 0 ≤ (2 * θ - 1) / (2 * (1 - θ)) := div_nonneg h2θ.le (by linarith)
        nlinarith
      exact (min_le_left c₁ c₂).trans (h2.trans h1)
    · push Not at hcase
      have hnonneg_lhs : 0 ≤ 2 * Δ (k - 1) ^ (-θ / (1 - θ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (hΔ_pos (k - 1)).le _)
      have hpow_gt : (2 * Δ (k - 1) ^ (-θ / (1 - θ))) ^ q ≤ (Δ k ^ (-θ / (1 - θ))) ^ q :=
        Real.rpow_le_rpow hnonneg_lhs hcase.le hq_pos.le
      rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos (hΔ_pos (k - 1)) _).le,
        ← Real.rpow_mul (hΔ_pos (k - 1)).le, ← Real.rpow_mul (hΔ_pos k).le] at hpow_gt
      have hexp_q : (-θ / (1 - θ)) * q = α := by
        dsimp only [q, α]
        field_simp [h1θ.ne', hθ_pos.ne']
        ring
      rw [hexp_q] at hpow_gt
      have hΔ0_le : Δ 0 ^ α ≤ Δ (k - 1) ^ α :=
        Real.rpow_le_rpow_of_nonpos (hΔ_pos (k - 1)) (hΔ_ant (Nat.zero_le (k - 1))) hα_neg.le
      have h2 : c₂ ≤ Δ k ^ α - Δ (k - 1) ^ α := by
        dsimp only [c₂]
        nlinarith [h2q_gt, hΔ0_le]
      exact (min_le_right c₁ c₂).trans h2
  have htel : ∀ m : ℕ, Δ K₀ ^ α + (m : ℝ) * c₀ ≤ Δ (K₀ + m) ^ α := by
    intro m
    induction m with
    | zero => simp
    | succ j ih =>
      have hk : K₀ ≤ K₀ + (j + 1) := Nat.le_add_right K₀ (j + 1)
      have hs := hstep (K₀ + (j + 1)) hk
      have hsub : K₀ + (j + 1) - 1 = K₀ + j := by omega
      rw [hsub] at hs
      push_cast
      linarith
  let K' : ℕ := max (2 * K₀) 1
  let CHat₂ : ℝ := (c₀ / 2) ^ (-(1 - θ) / (2 * θ - 1))
  refine ⟨CHat₂, Real.rpow_pos_of_pos (half_pos hc₀_pos) _, K', fun k hk ↦ ?_⟩
  have hk_ge_K0 : K₀ ≤ k := by dsimp only [K', K₀] at hk ⊢; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk_ge_K0
  have hm_ge : (K₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (by dsimp only [K', K₀] at hk ⊢; omega)
  have hΔK0_pos : 0 < Δ K₀ ^ α := Real.rpow_pos_of_pos (hΔ_pos K₀) _
  have hlin : (c₀ / 2) * ((K₀ + m : ℕ) : ℝ) ≤ Δ (K₀ + m) ^ α := by
    have h1 := htel m
    push_cast
    nlinarith [hc₀_pos, hm_ge, hΔK0_pos]
  have hk_pos_nat : 0 < K₀ + m := by
    have h1 : 1 ≤ K₀ := le_max_right K 1
    omega
  have hk_pos : (0 : ℝ) < ((K₀ + m : ℕ) : ℝ) := Nat.cast_pos.2 hk_pos_nat
  have hlin_pos : 0 < (c₀ / 2) * ((K₀ + m : ℕ) : ℝ) := by
    have hhalf_pos : 0 < c₀ / 2 := half_pos hc₀_pos
    exact mul_pos hhalf_pos hk_pos
  have hinv_exp : α * (-(1 - θ) / (2 * θ - 1)) = 1 := by
    dsimp only [α]
    field_simp [h1θ.ne', h2θ.ne']
    ring
  have hpow_back : (Δ (K₀ + m) ^ α) ^ (-(1 - θ) / (2 * θ - 1)) = Δ (K₀ + m) := by
    rw [← Real.rpow_mul (hΔ_pos (K₀ + m)).le, hinv_exp, Real.rpow_one]
  have hexp_neg : -(1 - θ) / (2 * θ - 1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h2θ.le
  calc Δ (K₀ + m)
      = (Δ (K₀ + m) ^ α) ^ (-(1 - θ) / (2 * θ - 1)) := hpow_back.symm
    _ ≤ ((c₀ / 2) * ((K₀ + m : ℕ) : ℝ)) ^ (-(1 - θ) / (2 * θ - 1)) :=
        Real.rpow_le_rpow_of_nonpos hlin_pos hlin hexp_neg
    _ = CHat₂ * ((K₀ + m : ℕ) : ℝ) ^ (-(1 - θ) / (2 * θ - 1)) :=
        Real.mul_rpow (half_pos hc₀_pos).le hk_pos.le

end RateRecurrences

/-! ### Theorem 4: Kurdyka–Łojasiewicz Convergence Rates -/

section KLConvergenceRates

variable {n : ℕ}

private lemma strict_descent_tail_rate
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L)
    (run : ScnPgRun g h) (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto run.x atTop (𝓝 xBar))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hsum_a : Summable fun k ↦ ‖run.x (k + 1) - run.y k‖ + ‖run.x k - run.y k‖)
    {r : ℕ → ℝ} (hr_pos : ∀ k : ℕ, 0 < r k) (hr_ant : Antitone r)
    (hr_tend : Tendsto r atTop (𝓝 0))
    (hr_desc : ∀ k : ℕ,
      min ((1 / run.α - L) / 2) (run.η / 4) *
          (‖run.x (k + 1) - run.y k‖ ^ 2 + ‖run.x k - run.y k‖ ^ 2) ≤
        r k - r (k + 1))
    {η ε μ : ℝ} (hη : 0 < η) (hε : 0 < ε) (hμ : 0 < μ)
    (hr_kl : ∀ k ≥ 1, ‖run.x k - xBar‖ < ε → r k < η →
      ∀ ξ ∈ VariationalAnalysis.limitingSubdiff (TauCeti.erealCompositeObj h g) (run.x k),
        μ * (r k) ^ θ ≤ ‖ξ‖) :
    ∃ CHat > 0, ∃ K₀ : ℕ, ∀ k ≥ K₀,
      (∑' p : ℕ, (‖run.x (k + p + 1) - run.y (k + p)‖ + ‖run.x (k + p) - run.y (k + p)‖)) ≤
        CHat * (‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖) ^
          min (1 : ℝ) ((1 - θ) / θ) := by
  let CTilde := min ((1 / run.α - L) / 2) (run.η / 4)
  obtain ⟨hCT_pos, _⟩ := scnPg_sufficient_descent hass1 run hαL hx0
  obtain ⟨_, _, htend_adj1, htend_adj2, _⟩ := scnPg_tendsto_adjacent hass1 run hαL hx0
  have hr_nonneg : ∀ k : ℕ, 0 ≤ r k := fun k ↦ (hr_pos k).le
  let a : ℕ → ℝ := fun k ↦ ‖run.x (k + 1) - run.y k‖ + ‖run.x k - run.y k‖
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  let Δ : ℕ → ℝ := fun k ↦ ∑' p : ℕ, a (k + p)
  obtain ⟨_, _, hΔ_step⟩ := tail_sum_properties ha_nonneg hsum_a
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  have hexp_pos : 0 < (1 - θ) / θ := div_pos h1θ hθ.1
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hxBar ε hε
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hr_tend η hη
  have ha_tend : Tendsto (fun k : ℕ ↦ a (k - 1)) atTop (𝓝 0) := by
    dsimp only [a]
    refine Tendsto.congr' ?_ (by simpa using htend_adj1.add htend_adj2)
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [Nat.sub_add_cancel hk]
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.1 ha_tend 1 zero_lt_one
  let K₀ : ℕ := max 1 (max K₁ (max K₂ K₃))
  have hcoeff_nonneg : 0 ≤ 1 / run.α + L :=
    add_nonneg (one_div_nonneg.2 run.hα_pos.le) hass1.2.2.1.1
  let C_grad : ℝ := (1 / run.α + L) / μ
  have hr_rpow_bound : ∀ k ≥ K₀, (r k) ^ θ ≤ C_grad * a (k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
    have hdist_k : ‖run.x k - xBar‖ < ε := by
      have h0 := hK₁ k ((le_max_left K₁ _).trans ((le_max_right 1 _).trans hk))
      rwa [dist_eq_norm] at h0
    have hrk_lt : r k < η := by
      have h0 := hK₂ k ((le_max_left K₂ K₃).trans ((le_max_right K₁ _).trans
        ((le_max_right 1 _).trans hk)))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nonneg k)] at h0
    obtain ⟨⟨ξ, hξ_mem, hξ_norm⟩, _⟩ := scnPg_subgradient_bound hass1 run hx0 hk1
    have hkl_k : μ * (r k) ^ θ ≤ ‖ξ‖ := hr_kl k hk1 hdist_k hrk_lt ξ hξ_mem
    have hξ_a : ‖ξ‖ ≤ (1 / run.α + L) * a (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact hξ_norm.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (norm_nonneg _)) hcoeff_nonneg)
    dsimp only [C_grad]
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ, mul_comm _ μ]
    exact hkl_k.trans hξ_a
  let M₁ : ℝ := (2 * (1 / run.α + L)) / (μ * (1 - θ) * CTilde)
  have hM₁_nonneg : 0 ≤ M₁ := div_nonneg (mul_nonneg (by norm_num) hcoeff_nonneg)
    (mul_nonneg (mul_nonneg hμ.le h1θ.le) hCT_pos.le)
  have ha_rec : ∀ j ≥ K₀,
      2 * a j ≤ M₁ * ((r j) ^ (1 - θ) - (r (j + 1)) ^ (1 - θ)) + a (j - 1) := by
    intro j hj
    have hdesc_j : CTilde * (‖run.x (j + 1) - run.y j‖ ^ 2 + ‖run.x j - run.y j‖ ^ 2) ≤
        r j - r (j + 1) := hr_desc j
    have hamgm : a j ^ 2 ≤ 2 * (‖run.x (j + 1) - run.y j‖ ^ 2 + ‖run.x j - run.y j‖ ^ 2) := by
      dsimp only [a]; nlinarith [sq_nonneg (‖run.x (j + 1) - run.y j‖ - ‖run.x j - run.y j‖)]
    have hconc := rpow_sub_rpow_ge_of_one_sub_theta hθ (hr_nonneg (j + 1))
      (hr_ant (Nat.le_succ j)) (hr_pos j)
    have hkl_j := hr_rpow_bound j hj
    have hneg_pos : 0 < (r j) ^ (-θ) := Real.rpow_pos_of_pos (hr_pos j) (-θ)
    have h1_le : 1 ≤ C_grad * a (j - 1) * (r j) ^ (-θ) := by
      have hmul := mul_le_mul_of_nonneg_right hkl_j hneg_pos.le
      have hcancel : (r j) ^ θ * (r j) ^ (-θ) = 1 := by
        rw [← Real.rpow_add (hr_pos j), add_neg_cancel, Real.rpow_zero]
      linarith
    have hdiff_nonneg : 0 ≤ (1 - θ) * (r j - r (j + 1)) :=
      mul_nonneg h1θ.le (sub_nonneg.2 (hr_ant (Nat.le_succ j)))
    have hstep1 : (1 - θ) * CTilde * a j ^ 2 ≤ 2 * ((1 - θ) * (r j - r (j + 1))) := by
      calc (1 - θ) * CTilde * a j ^ 2
          ≤ (1 - θ) * CTilde * (2 * (‖run.x (j + 1) - run.y j‖ ^ 2 + ‖run.x j - run.y j‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hamgm (mul_nonneg h1θ.le hCT_pos.le)
        _ = 2 * ((1 - θ) *
              (CTilde * (‖run.x (j + 1) - run.y j‖ ^ 2 + ‖run.x j - run.y j‖ ^ 2))) := by
            ring
        _ ≤ 2 * ((1 - θ) * (r j - r (j + 1))) := by
            linarith [mul_le_mul_of_nonneg_left hdesc_j h1θ.le]
    have hstep2 : 2 * ((1 - θ) * (r j - r (j + 1))) ≤
        2 * (C_grad * a (j - 1)) * ((1 - θ) * (r j) ^ (-θ) * (r j - r (j + 1))) := by
      have hmul := mul_le_mul_of_nonneg_right h1_le hdiff_nonneg
      linarith [show C_grad * a (j - 1) * (r j) ^ (-θ) * ((1 - θ) * (r j - r (j + 1))) =
        C_grad * a (j - 1) * ((1 - θ) * (r j) ^ (-θ) * (r j - r (j + 1))) by ring]
    have hstep3 : 2 * (C_grad * a (j - 1)) * ((1 - θ) * (r j) ^ (-θ) * (r j - r (j + 1))) ≤
        2 * (C_grad * a (j - 1)) * ((r j) ^ (1 - θ) - (r (j + 1)) ^ (1 - θ)) :=
      mul_le_mul_of_nonneg_left hconc
        (mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hcoeff_nonneg hμ.le) (ha_nonneg (j - 1))))
    have hden_pos : 0 < μ * (1 - θ) * CTilde := mul_pos (mul_pos hμ h1θ) hCT_pos
    have hsq_bound : a j ^ 2 ≤ (M₁ * ((r j) ^ (1 - θ) - (r (j + 1)) ^ (1 - θ))) * a (j - 1) := by
      have hcomb := hstep1.trans (hstep2.trans hstep3)
      have hmul_μ := mul_le_mul_of_nonneg_left hcomb hμ.le
      have hrhs_eq : μ * (2 * (C_grad * a (j - 1)) * ((r j) ^ (1 - θ) - (r (j + 1)) ^ (1 - θ))) =
          (2 * (1 / run.α + L) * ((r j) ^ (1 - θ) - (r (j + 1)) ^ (1 - θ))) * a (j - 1) := by
        dsimp only [C_grad]; field_simp [hμ.ne']
      rw [hrhs_eq] at hmul_μ
      have hdiv := (le_div_iff₀ hden_pos).2 (by
        calc a j ^ 2 * (μ * (1 - θ) * CTilde)
            = μ * ((1 - θ) * CTilde * a j ^ 2) := by ring
          _ ≤ _ := hmul_μ)
      exact hdiv.trans_eq (by dsimp only [M₁]; ring)
    set B := M₁ * ((r j) ^ (1 - θ) - (r (j + 1)) ^ (1 - θ))
    have hB_nonneg : 0 ≤ B := mul_nonneg hM₁_nonneg (sub_nonneg.2
      (Real.rpow_le_rpow (hr_nonneg (j + 1)) (hr_ant (Nat.le_succ j)) h1θ.le))
    have hsq4 : (2 * a j) ^ 2 ≤ (B + a (j - 1)) ^ 2 := by
      nlinarith [sq_nonneg (B - a (j - 1))]
    nlinarith [hsq4, ha_nonneg j, ha_nonneg (j - 1), hB_nonneg]
  have hΔ_r_bound : ∀ k ≥ K₀, Δ k ≤ 2 * M₁ * (r k) ^ (1 - θ) + a (k - 1) := by
    intro k hk
    have htel : ∀ N : ℕ, (∑ p ∈ Finset.range N, a (k + 1 + p)) ≤ M₁ * (r k) ^ (1 - θ) + a k := by
      intro N
      have hsum_rec : ∀ M : ℕ,
          (∑ p ∈ Finset.range M, a (k + 1 + p)) + a (k + M) ≤
            M₁ * ((r (k + 1)) ^ (1 - θ) - (r (k + 1 + M)) ^ (1 - θ)) + a k := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hstep := ha_rec (k + 1 + m) (by omega)
          have hidx1 : k + 1 + (m + 1) = k + 1 + m + 1 := by omega
          have hidx2 : k + 1 + m - 1 = k + m := by omega
          have hidx3 : k + (m + 1) = k + m + 1 := by omega
          have hidx4 : k + 1 + m = k + m + 1 := by omega
          rw [hidx2] at hstep
          rw [hidx1, hidx3]
          rw [hidx4] at ih hstep ⊢
          change (∑ p ∈ Finset.range m, a (k + 1 + p)) + a (k + m + 1) + a (k + m + 1) ≤ _
          linarith [show M₁ * ((r (k + 1)) ^ (1 - θ) - (r (k + m + 1)) ^ (1 - θ)) +
            M₁ * ((r (k + m + 1)) ^ (1 - θ) - (r (k + m + 1 + 1)) ^ (1 - θ)) =
            M₁ * ((r (k + 1)) ^ (1 - θ) - (r (k + m + 1 + 1)) ^ (1 - θ)) by ring]
      have hr_pow_mono : (r (k + 1)) ^ (1 - θ) ≤ (r k) ^ (1 - θ) :=
        Real.rpow_le_rpow (hr_nonneg (k + 1)) (hr_ant (Nat.le_succ k)) h1θ.le
      have hr_pow_nonneg : 0 ≤ (r (k + 1 + N)) ^ (1 - θ) :=
        Real.rpow_nonneg (hr_nonneg (k + 1 + N)) _
      nlinarith [hsum_rec N, ha_nonneg (k + N), hM₁_nonneg]
    have hΔ_succ : Δ (k + 1) ≤ M₁ * (r k) ^ (1 - θ) + a k := by
      have hsum_k1 := summable_add_nat_left hsum_a (k + 1)
      exact le_of_tendsto hsum_k1.hasSum.tendsto_sum_nat (Eventually.of_forall htel)
    have hΔ_eq : Δ k = a k + Δ (k + 1) := by
      have hs := hΔ_step (k + 1) (Nat.le_add_left 1 k)
      rw [Nat.add_sub_cancel] at hs; linarith
    have hak := ha_rec k hk
    have hrk1_nonneg : 0 ≤ (r (k + 1)) ^ (1 - θ) := Real.rpow_nonneg (hr_nonneg (k + 1)) _
    nlinarith [hM₁_nonneg]
  let CHat : ℝ := 2 * M₁ * C_grad ^ ((1 - θ) / θ) + 1
  have hCHat_pos : 0 < CHat := by
    have : 0 ≤ C_grad ^ ((1 - θ) / θ) := Real.rpow_nonneg (div_nonneg hcoeff_nonneg hμ.le) _
    nlinarith [hM₁_nonneg]
  refine ⟨CHat, hCHat_pos, K₀, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  have ha_le1 : a (k - 1) ≤ 1 := by
    have h0 := hK₃ k ((le_max_right K₂ K₃).trans ((le_max_right K₁ _).trans
      ((le_max_right 1 _).trans hk)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg (k - 1))] at h0
    exact h0.le
  have hrpow_k : (r k) ^ (1 - θ) ≤ C_grad ^ ((1 - θ) / θ) * (a (k - 1)) ^ ((1 - θ) / θ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hr_nonneg k) θ)
      (hr_rpow_bound k hk) hexp_pos.le
    rw [← Real.rpow_mul (hr_nonneg k), mul_div_cancel₀ _ hθ.1.ne',
      Real.mul_rpow (div_nonneg hcoeff_nonneg hμ.le) (ha_nonneg (k - 1))] at h1
    exact h1
  obtain ⟨hmin1, hmin2⟩ := rpow_le_rpow_min_of_le_one (ha_nonneg (k - 1)) ha_le1
    zero_lt_one hexp_pos
  rw [Real.rpow_one] at hmin1
  have h1 := hΔ_r_bound k hk
  have hC_nonneg : 0 ≤ 2 * M₁ * C_grad ^ ((1 - θ) / θ) :=
    mul_nonneg (mul_nonneg (by norm_num) hM₁_nonneg)
      (Real.rpow_nonneg (div_nonneg hcoeff_nonneg hμ.le) ((1 - θ) / θ))
  dsimp only [Δ, a] at h1 hrpow_k hmin1 hmin2
  rw [Nat.sub_add_cancel hk1] at h1 hrpow_k hmin1 hmin2
  calc ∑' (p : ℕ), (‖run.x (k + p + 1) - run.y (k + p)‖ + ‖run.x (k + p) - run.y (k + p)‖)
      ≤ 2 * M₁ * (r k) ^ (1 - θ) +
          (‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖) := h1
    _ ≤ 2 * M₁ * (C_grad ^ ((1 - θ) / θ) *
          (‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖) ^
            min (1 : ℝ) ((1 - θ) / θ)) +
        1 * (‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖) ^
          min (1 : ℝ) ((1 - θ) / θ) := by
        have hr1 : (r k) ^ (1 - θ) ≤ C_grad ^ ((1 - θ) / θ) *
            (‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖) ^
              min (1 : ℝ) ((1 - θ) / θ) :=
          hrpow_k.trans (mul_le_mul_of_nonneg_left hmin2
            (Real.rpow_nonneg (div_nonneg hcoeff_nonneg hμ.le) ((1 - θ) / θ)))
        have hmul := mul_le_mul_of_nonneg_left hr1 (mul_nonneg zero_le_two hM₁_nonneg)
        linarith
    _ = CHat * (‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖) ^
          min (1 : ℝ) ((1 - θ) / θ) := by
        dsimp only [CHat]; ring

/-- **Theorem 4**: under Assumptions 1 and 2, the KL property on
`dom(∂F)`, and the KL exponent condition `HasPaperKLExponentAt F xBar θ` with `θ ∈ (0, 1)`:
- **(i)** `‖x^k - xBar‖ ≤ CHat * (‖x^k - y^{k-1}‖ + ‖x^{k-1} - y^{k-1}‖)^{min(1, (1 - θ)/θ)}`
  for all sufficiently large `k`;
- **(ii)** if `θ ∈ (0, 1 / 2]`, `‖x^k - xBar‖ ≤ CHat₁ * ρ^k` for some `ρ ∈ (0, 1)` and large `k`;
- **(iii)** if `θ ∈ (1 / 2, 1)`, `‖x^k - xBar‖ ≤ CHat₂ * k^{-(1 - θ) / (2θ - 1)}` for large `k`. -/
theorem scnPg_kl_convergence_rates
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L)
    (hass2 : SatisfiesAssump2 (TauCeti.erealCompositeObj h g))
    (hkl : IsPaperKLFun (TauCeti.erealCompositeObj h g))
    (run : ScnPgRun g h) (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto run.x atTop (𝓝 xBar))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hklExp : HasPaperKLExponentAt (TauCeti.erealCompositeObj h g) xBar θ) :
    (∃ CHat > 0, ∃ K : ℕ, ∀ k ≥ K,
      ‖run.x k - xBar‖ ≤
        CHat * (‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖) ^
          min (1 : ℝ) ((1 - θ) / θ)) ∧
    (θ ∈ Set.Ioc (0 : ℝ) (1 / 2) →
      ∃ CHat₁ > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖run.x k - xBar‖ ≤ CHat₁ * ρ ^ k) ∧
    (θ ∈ Set.Ioo (1 / 2 : ℝ) 1 →
      ∃ CHat₂ > 0, ∃ K : ℕ, ∀ k ≥ K,
        ‖run.x k - xBar‖ ≤ CHat₂ * (k : ℝ) ^ (-(1 - θ) / (2 * θ - 1))) := by
  let F := TauCeti.erealCompositeObj h g
  let CTilde := min ((1 / run.α - L) / 2) (run.η / 4)
  obtain ⟨hCT_pos, hdesc⟩ := scnPg_sufficient_descent hass1 run hαL hx0
  obtain ⟨_, _, _, _, FHat, hant, htend_F⟩ :=
    scnPg_tendsto_adjacent hass1 run hαL hx0
  obtain ⟨_, _, _, _, _, FHat', htend_F', hΩ_crit⟩ :=
    scnPg_cluster_points_critical hass1 hass2 run hαL hx0
  obtain ⟨hsum_a, _, _, _, _, _⟩ := scnPg_global_convergence hass1 hass2 hkl run hαL hx0
  have hFHat_eq : FHat' = FHat := tendsto_nhds_unique htend_F' htend_F
  have hxBar_F : F xBar = (FHat : EReal) := by
    rw [← hFHat_eq]; exact (hΩ_crit xBar hxBar.mapClusterPt).1
  have hxBar_toReal : (F xBar).toReal = FHat := by rw [hxBar_F, EReal.toReal_coe]
  let u : ℕ → ℝ := fun k ↦ (F (run.x k)).toReal
  let r : ℕ → ℝ := fun k ↦ u k - FHat
  have hr_nonneg : ∀ k : ℕ, 0 ≤ r k := fun k ↦ sub_nonneg.2 (hant.le_of_tendsto htend_F k)
  have hr_ant : Antitone r := fun i j hij ↦ sub_le_sub_right (hant hij) FHat
  let a : ℕ → ℝ := fun k ↦ ‖run.x (k + 1) - run.y k‖ + ‖run.x k - run.y k‖
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  let Δ : ℕ → ℝ := fun k ↦ ∑' p : ℕ, a (k + p)
  obtain ⟨hΔ_nonneg, hΔ_ant, hΔ_step⟩ := tail_sum_properties ha_nonneg hsum_a
  have hx_le_Δ : ∀ k : ℕ, ‖run.x k - xBar‖ ≤ Δ k :=
    norm_sub_limit_le_tail_sum hxBar ha_nonneg hsum_a fun k ↦ by
      simpa [a, sub_add_sub_cancel, norm_sub_rev (run.y k)] using
        norm_add_le (run.x (k + 1) - run.y k) (run.y k - run.x k)
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  by_cases hfin_term : ∃ k₀ : ℕ, r k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hfin_term
    have ha_zero : ∀ k ≥ k₀, a k = 0 := by
      intro k hk
      have hrk : r k = 0 := le_antisymm (hk₀ ▸ hr_ant hk) (hr_nonneg k)
      have hrk1 : r (k + 1) = 0 := le_antisymm (hk₀ ▸ hr_ant (by omega)) (hr_nonneg (k + 1))
      have hstep := hdesc (k + 1) (Nat.le_add_left 1 k)
      rw [Nat.add_sub_cancel] at hstep
      have hdiff0 : u k - u (k + 1) = 0 := by dsimp only [r] at hrk hrk1; linarith
      have h1_sq : CTilde * ‖run.x (k + 1) - run.y k‖ ^ 2 ≤ 0 := by
        have h2_nonneg : 0 ≤ CTilde * ‖run.x k - run.y k‖ ^ 2 :=
          mul_nonneg hCT_pos.le (sq_nonneg _)
        dsimp only [CTilde, u] at hstep hdiff0 h2_nonneg ⊢
        linarith
      have h1 : ‖run.x (k + 1) - run.y k‖ = 0 := by
        by_contra hne
        have hpos : 0 < CTilde * ‖run.x (k + 1) - run.y k‖ ^ 2 :=
          mul_pos hCT_pos (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))
        linarith
      have h2_sq : CTilde * ‖run.x k - run.y k‖ ^ 2 ≤ 0 := by
        dsimp only [CTilde, u] at hstep hdiff0 ⊢
        rw [h1] at hstep
        linarith
      have h2 : ‖run.x k - run.y k‖ = 0 := by
        by_contra hne
        have hpos : 0 < CTilde * ‖run.x k - run.y k‖ ^ 2 :=
          mul_pos hCT_pos (sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)))
        linarith
      dsimp only [a]; linarith
    have hx_eq : ∀ k ≥ k₀, ‖run.x k - xBar‖ = 0 := by
      intro k hk
      have hΔ0 : Δ k = 0 :=
        (tsum_congr fun p ↦ ha_zero (k + p) (by omega)).trans tsum_zero
      linarith [norm_nonneg (run.x k - xBar), hx_le_Δ k]
    refine ⟨⟨1, zero_lt_one, k₀ + 1, fun k hk ↦ ?_⟩,
      fun _ ↦ ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, k₀, fun k hk ↦ ?_⟩,
      fun _ ↦ ⟨1, zero_lt_one, k₀, fun k hk ↦ ?_⟩⟩
    · rw [hx_eq k (by omega), one_mul]
      exact Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _
    · rw [hx_eq k hk]; positivity
    · rw [hx_eq k hk, one_mul]
      exact Real.rpow_nonneg (Nat.cast_nonneg k) _
  · push Not at hfin_term
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ lt_of_le_of_ne (hr_nonneg k) (Ne.symm (hfin_term k))
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      simpa [r, sub_self] using htend_F.sub (tendsto_const_nhds (x := FHat))
    obtain ⟨_, _, η, ε, μ, hη, hε, hμ, hkl_bound⟩ := hklExp
    obtain ⟨CHat, hCHat_pos, K₀, hΔ_rate⟩ :=
      strict_descent_tail_rate hass1 run hαL hx0 hxBar hθ hsum_a hr_pos hr_ant hr_tend
        (fun k ↦ by
          have hk' := hdesc (k + 1) (Nat.le_add_left 1 k)
          rw [Nat.add_sub_cancel] at hk'; dsimp only [r, u]; linarith)
        hη hε hμ
        (fun k _ hdist_k hrk_lt ξ hξ_mem ↦ by
          have hval : (F (run.x k)).toReal ∈ Set.Ioo (F xBar).toReal ((F xBar).toReal + η) := by
            rw [hxBar_toReal]
            exact ⟨sub_pos.1 (hr_pos k), by dsimp only [r, u] at hrk_lt; linarith⟩
          simpa [F, r, u, hxBar_toReal] using
            hkl_bound (run.x k) hdist_k (TauCeti.erealCompositeObj_ne_bot hass1.1.ne_bot _)
              ((scnPg_proxGrad_descent hass1 run hx0).1 k).1 hval ξ hξ_mem)
    refine ⟨⟨CHat, hCHat_pos, K₀, fun k hk ↦ (hx_le_Δ k).trans (hΔ_rate k hk)⟩, ?_, ?_⟩
    · intro hθ_le
      have hmin_eq : min (1 : ℝ) ((1 - θ) / θ) = 1 :=
        min_eq_left ((one_le_div hθ.1).2 (by linarith [hθ_le.2]))
      obtain ⟨CHat₁, hCHat₁_pos, ρ, hρ_mem, hlin⟩ :=
        linear_rate_of_tail_recurrence hCHat_pos hΔ_nonneg (K := K₀) fun k hk ↦ by
          have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
          have hr1 := hΔ_rate k ((le_max_left K₀ 1).trans hk)
          have ha_eq :
              a (k - 1) = ‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖ := by
            dsimp only [a]; rw [Nat.sub_add_cancel hk1]
          rw [← ha_eq, hmin_eq, Real.rpow_one, ← hΔ_step k hk1] at hr1
          exact hr1
      exact ⟨CHat₁, hCHat₁_pos, ρ, hρ_mem, max K₀ 1, fun k hk ↦ (hx_le_Δ k).trans (hlin k hk)⟩
    · intro hθ_gt
      have hmin_eq : min (1 : ℝ) ((1 - θ) / θ) = (1 - θ) / θ :=
        min_eq_right ((div_le_one hθ.1).2 (by linarith [hθ_gt.1]))
      have hΔ_pos : ∀ k : ℕ, 0 < Δ k := by
        intro k
        by_contra hnot
        have hΔ0 : Δ k = 0 := le_antisymm (not_lt.1 hnot) (hΔ_nonneg k)
        have ha_zero : ∀ p : ℕ, a (k + p) = 0 := fun p ↦
          le_antisymm (((summable_add_nat_left hsum_a k).le_tsum p
            fun q _ ↦ ha_nonneg (k + q)).trans_eq hΔ0) (ha_nonneg (k + p))
        have hx_const : ∀ m : ℕ, run.x (k + m) = run.x k := by
          intro m
          induction m with
          | zero => simp
          | succ j ih =>
            have haj := ha_zero j
            have hnorm0 : ‖run.x (k + j + 1) - run.x (k + j)‖ = 0 := by
              have htri := norm_add_le (run.x (k + j + 1) - run.y (k + j))
                (run.y (k + j) - run.x (k + j))
              rw [sub_add_sub_cancel, norm_sub_rev (run.y (k + j))] at htri
              dsimp only [a] at haj
              linarith [norm_nonneg (run.x (k + j + 1) - run.x (k + j))]
            rw [← Nat.add_assoc, sub_eq_zero.1 (norm_eq_zero.1 hnorm0), ih]
        have hxBar_eq : xBar = run.x k :=
          tendsto_nhds_unique (hxBar.comp (tendsto_add_atTop_nat k))
            (tendsto_const_nhds.congr fun m ↦ by
              dsimp only [Function.comp_apply]; rw [Nat.add_comm m k, hx_const m])
        have hrk0 : r k = 0 := by
          dsimp only [r, u]; rw [← hxBar_eq, hxBar_toReal, sub_self]
        exact hfin_term k hrk0
      obtain ⟨CHat₂, hCHat₂_pos, K', hsublin⟩ :=
        sublinear_rate_of_tail_recurrence hCHat_pos hθ_gt hΔ_pos hΔ_ant (K := K₀) fun k hk ↦ by
          have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
          have hr1 := hΔ_rate k ((le_max_left K₀ 1).trans hk)
          have ha_eq :
              a (k - 1) = ‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖ := by
            dsimp only [a]; rw [Nat.sub_add_cancel hk1]
          rw [← ha_eq, hmin_eq, ← hΔ_step k hk1] at hr1
          have hpow := Real.rpow_le_rpow (hΔ_nonneg k) hr1 (div_pos hθ.1 h1θ).le
          have hsub_nonneg : 0 ≤ Δ (k - 1) - Δ k := sub_nonneg.2 (hΔ_ant (Nat.sub_le k 1))
          rw [Real.mul_rpow hCHat_pos.le (Real.rpow_nonneg hsub_nonneg _),
            ← Real.rpow_mul hsub_nonneg,
            div_mul_div_cancel₀ hθ.1.ne', div_self h1θ.ne', Real.rpow_one] at hpow
          exact hpow
      exact ⟨CHat₂, hCHat₂_pos, K', fun k hk ↦ (hx_le_Δ k).trans (hsublin k hk)⟩

end KLConvergenceRates

/-! ### Lemma 4 and Theorem 5: Finite Support Identification -/

section FiniteIdentification

variable {n : ℕ}

/-- **Lemma 4**: whenever `ε_k → 0` and `x^k → xBar`, there
exists `K₀` such that for all `k ≥ K₀`, `supp(xBar) ⊆ S^k` and
`‖xBar‖₀ ≤ #(S^k) ≤ min(⌊‖x^k - xBar‖² / ε_k²⌋ + ‖xBar‖₀, ‖x^k‖₀)`. -/
theorem activeSubspace_superset_and_card_bound
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (run : ScnPgRun g h)
    (hε_tend : Tendsto run.ε atTop (𝓝 0))
    {xBar : EuclideanSpace ℝ (Fin n)}
    (hx_tend : Tendsto run.x atTop (𝓝 xBar)) :
    let SBar := supportSet xBar
    let nBar := supportCard xBar
    ∃ K₀ : ℕ,
      (∀ k ≥ K₀, SBar ⊆ activeSubspace (run.x k) (run.ε k)) ∧
      (∀ k ≥ K₀,
        nBar ≤ (activeSubspace (run.x k) (run.ε k)).card ∧
        (activeSubspace (run.x k) (run.ε k)).card ≤
          min (Nat.floor (‖run.x k - xBar‖ ^ 2 / (run.ε k) ^ 2) + nBar)
            (supportCard (run.x k))) := by
  dsimp only
  set SBar := supportSet xBar
  set nBar := supportCard xBar
  have hsuper : ∃ K₀ : ℕ, ∀ k ≥ K₀, SBar ⊆ activeSubspace (run.x k) (run.ε k) := by
    by_cases hSBar : SBar = ∅
    · exact ⟨0, fun k _ ↦ by simp [hSBar]⟩
    · have hSBar_ne : SBar.Nonempty := Finset.nonempty_iff_ne_empty.2 hSBar
      set ρMin : ℝ := SBar.inf' hSBar_ne fun i ↦ |xBar.ofLp i|
      have hρMin_pos : 0 < ρMin :=
        (Finset.lt_inf'_iff hSBar_ne).2 fun i hi ↦ abs_pos.2 (mem_supportSet_iff.1 hi)
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hε_tend (ρMin / 2) (half_pos hρMin_pos)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hx_tend (ρMin / 2) (half_pos hρMin_pos)
      refine ⟨max K₁ K₂, fun k hk i hi ↦ ?_⟩
      rw [mem_activeSubspace_iff]
      have hε_le : run.ε k ≤ ρMin / 2 := by
        have h0 := hK₁ k ((le_max_left K₁ K₂).trans hk)
        rw [Real.dist_eq, sub_zero, abs_of_pos (run.hε k)] at h0
        exact h0.le
      have hx_le : ‖run.x k - xBar‖ ≤ ρMin / 2 := by
        have h0 := hK₂ k ((le_max_right K₁ K₂).trans hk)
        rw [dist_eq_norm] at h0
        exact h0.le
      have hcoord : |xBar.ofLp i - (run.x k).ofLp i| ≤ ρMin / 2 := by
        have h1 : |(run.x k - xBar).ofLp i| ≤ ‖run.x k - xBar‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (run.x k - xBar) i
        rw [PiLp.sub_apply, abs_sub_comm] at h1
        exact h1.trans hx_le
      have hmin_le : ρMin ≤ |xBar.ofLp i| := Finset.inf'_le (f := fun j ↦ |xBar.ofLp j|) hi
      have hrev : |xBar.ofLp i| - |(run.x k).ofLp i| ≤ |xBar.ofLp i - (run.x k).ofLp i| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
  obtain ⟨K₀, hK₀⟩ := hsuper
  refine ⟨K₀, hK₀, fun k hk ↦ ⟨Finset.card_le_card (hK₀ k hk), le_min ?_ ?_⟩⟩
  · set Tk := activeSubspace (run.x k) (run.ε k) \ SBar
    have hcard_split : Tk.card + nBar = (activeSubspace (run.x k) (run.ε k)).card := by
      dsimp only [Tk, nBar]
      rw [supportCard_def]
      exact Finset.card_sdiff_add_card_eq_card (hK₀ k hk)
    have hsum_sq : (Tk.card : ℝ) * (run.ε k) ^ 2 ≤ ‖run.x k - xBar‖ ^ 2 := by
      have hterm : ∀ i ∈ Tk, (run.ε k) ^ 2 ≤ ((run.x k - xBar).ofLp i) ^ 2 := by
        intro i hi
        rw [Finset.mem_sdiff, mem_activeSubspace_iff, mem_supportSet_iff, not_not] at hi
        rw [PiLp.sub_apply, hi.2, sub_zero]
        refine (sq_le_sq (a := run.ε k) (b := (run.x k).ofLp i)).2 ?_
        rw [abs_of_pos (run.hε k)]
        exact hi.1
      calc (Tk.card : ℝ) * (run.ε k) ^ 2
          = ∑ _i ∈ Tk, (run.ε k) ^ 2 := by simp
        _ ≤ ∑ i ∈ Tk, ((run.x k - xBar).ofLp i) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ Finset.univ, ((run.x k - xBar).ofLp i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Tk) fun _ _ _ ↦ sq_nonneg _
        _ = ‖run.x k - xBar‖ ^ 2 := by
            simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hfloor : Tk.card ≤ Nat.floor (‖run.x k - xBar‖ ^ 2 / (run.ε k) ^ 2) := by
      rw [Nat.le_floor_iff (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact (le_div_iff₀ (sq_pos_of_pos (run.hε k))).2 hsum_sq
    omega
  · exact Finset.card_le_card (activeSubspace_subset_supportSet (run.hε k))

/-- **Theorem 5**: under the hypotheses of Theorem 4,
if `ε_k = CHat₃ * (‖x^k - y^{k-1}‖ + ‖x^{k-1} - y^{k-1}‖)^γ` for all `k ≥ 1` with `CHat₃ > 0`
and `γ ∈ (0, min(1, (1 - θ)/θ))`, then `ε_k → 0` and `S^k = supp(xBar)` for all sufficiently
large `k`. -/
theorem scnPg_finite_support_identification
    {g : EuclideanSpace ℝ (Fin n) → EReal} {h : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hass1 : SatisfiesAssump1 g h L)
    (hass2 : SatisfiesAssump2 (TauCeti.erealCompositeObj h g))
    (hkl : IsPaperKLFun (TauCeti.erealCompositeObj h g))
    (run : ScnPgRun g h) (hαL : run.α * L < 1)
    (hx0 : TauCeti.erealCompositeObj h g (run.x 0) ≠ ⊤)
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : Tendsto run.x atTop (𝓝 xBar))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hklExp : HasPaperKLExponentAt (TauCeti.erealCompositeObj h g) xBar θ)
    {CHat₃ γ : ℝ} (hCHat₃ : 0 < CHat₃)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (min (1 : ℝ) ((1 - θ) / θ)))
    (hε_eq : ∀ k ≥ 1, run.ε k =
      CHat₃ * (‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖) ^ γ) :
    Tendsto run.ε atTop (𝓝 0) ∧
      ∃ K₁ : ℕ, ∀ k ≥ K₁, activeSubspace (run.x k) (run.ε k) = supportSet xBar := by
  obtain ⟨_, _, htend_adj1, htend_adj2, _⟩ := scnPg_tendsto_adjacent hass1 run hαL hx0
  let s : ℕ → ℝ := fun k ↦ ‖run.x k - run.y (k - 1)‖ + ‖run.x (k - 1) - run.y (k - 1)‖
  have hs_nonneg : ∀ k : ℕ, 0 ≤ s k := fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    simpa [s] using htend_adj1.add htend_adj2
  have hε_tend : Tendsto run.ε atTop (𝓝 0) := by
    have hpow_tend : Tendsto (fun k : ℕ ↦ CHat₃ * (s k) ^ γ) atTop (𝓝 0) := by
      have h0 : CHat₃ * (0 : ℝ) ^ γ = 0 := by rw [Real.zero_rpow hγ.1.ne', mul_zero]
      rw [← h0]
      exact tendsto_const_nhds.mul ((Real.continuous_rpow_const hγ.1.le).continuousAt.tendsto.comp
        hs_tend)
    refine hpow_tend.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (hε_eq k hk).symm
  obtain ⟨K₀, hsuper, hcard⟩ := activeSubspace_superset_and_card_bound run hε_tend hxBar
  obtain ⟨⟨CHat, hCHat_pos, K_rate, hrate⟩, _, _⟩ :=
    scnPg_kl_convergence_rates hass1 hass2 hkl run hαL hx0 hxBar hθ hklExp
  let p : ℝ := min (1 : ℝ) ((1 - θ) / θ)
  have hdiff_pos : 0 < 2 * (p - γ) := by linarith [hγ.2]
  have hratio_tend : Tendsto (fun k : ℕ ↦ (CHat ^ 2 / CHat₃ ^ 2) * (s k) ^ (2 * (p - γ)))
      atTop (𝓝 0) := by
    have h0 : (CHat ^ 2 / CHat₃ ^ 2) * (0 : ℝ) ^ (2 * (p - γ)) = 0 := by
      rw [Real.zero_rpow hdiff_pos.ne', mul_zero]
    rw [← h0]
    exact tendsto_const_nhds.mul
      ((Real.continuous_rpow_const hdiff_pos.le).continuousAt.tendsto.comp hs_tend)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hratio_tend 1 zero_lt_one
  refine ⟨hε_tend, max 1 (max K₀ (max K_rate K₂)), fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  have hk0 : K₀ ≤ k := (le_max_left K₀ _).trans ((le_max_right 1 _).trans hk)
  have hkr : K_rate ≤ k := (le_max_left K_rate K₂).trans
    ((le_max_right K₀ _).trans ((le_max_right 1 _).trans hk))
  have hk2 : K₂ ≤ k := (le_max_right K_rate K₂).trans
    ((le_max_right K₀ _).trans ((le_max_right 1 _).trans hk))
  have hs_pos : 0 < s k := by
    by_contra hnot
    have hs0 : s k = 0 := le_antisymm (not_lt.1 hnot) (hs_nonneg k)
    have hεk := hε_eq k hk1
    change run.ε k = CHat₃ * (s k) ^ γ at hεk
    rw [hs0, Real.zero_rpow hγ.1.ne', mul_zero] at hεk
    linarith [run.hε k]
  have hquot_lt : ‖run.x k - xBar‖ ^ 2 / (run.ε k) ^ 2 < 1 := by
    have hnum : ‖run.x k - xBar‖ ^ 2 ≤ CHat ^ 2 * (s k) ^ (2 * p) := by
      have h1 := (sq_le_sq (a := ‖run.x k - xBar‖) (b := CHat * (s k) ^ p)).2 (by
        rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg hCHat_pos.le (Real.rpow_nonneg (hs_nonneg k) _))]
        exact hrate k hkr)
      rw [mul_pow, ← Real.rpow_natCast ((s k) ^ p) 2, ← Real.rpow_mul (hs_nonneg k)] at h1
      simpa [mul_comm p 2] using h1
    have hden : (run.ε k) ^ 2 = CHat₃ ^ 2 * (s k) ^ (2 * γ) := by
      have hεk : run.ε k = CHat₃ * (s k) ^ γ := hε_eq k hk1
      rw [hεk, mul_pow, ← Real.rpow_natCast ((s k) ^ γ) 2, ← Real.rpow_mul (hs_nonneg k)]
      ring_nf
    have hbound : ‖run.x k - xBar‖ ^ 2 / (run.ε k) ^ 2 ≤
        (CHat ^ 2 / CHat₃ ^ 2) * (s k) ^ (2 * (p - γ)) := by
      rw [hden, div_le_iff₀ (mul_pos (sq_pos_of_pos hCHat₃) (Real.rpow_pos_of_pos hs_pos _))]
      have halg : (CHat ^ 2 / CHat₃ ^ 2) * (s k) ^ (2 * (p - γ)) *
          (CHat₃ ^ 2 * (s k) ^ (2 * γ)) =
          CHat ^ 2 * (s k) ^ (2 * p) := by
        have hadd : (s k) ^ (2 * (p - γ)) * (s k) ^ (2 * γ) = (s k) ^ (2 * p) := by
          rw [← Real.rpow_add hs_pos]; congr 1; ring
        calc (CHat ^ 2 / CHat₃ ^ 2) * (s k) ^ (2 * (p - γ)) * (CHat₃ ^ 2 * (s k) ^ (2 * γ))
            = (CHat ^ 2 / CHat₃ ^ 2 * CHat₃ ^ 2) *
                ((s k) ^ (2 * (p - γ)) * (s k) ^ (2 * γ)) := by ring
          _ = CHat ^ 2 * (s k) ^ (2 * p) := by
              rw [div_mul_cancel₀ _ (sq_pos_of_pos hCHat₃).ne', hadd]
      rw [halg]
      exact hnum
    have hlt1 := hK₂ k hk2
    have hnonneg_rhs : 0 ≤ (CHat ^ 2 / CHat₃ ^ 2) * (s k) ^ (2 * (p - γ)) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg (hs_nonneg k) _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg_rhs] at hlt1
    exact hbound.trans_lt hlt1
  have hfloor0 : Nat.floor (‖run.x k - xBar‖ ^ 2 / (run.ε k) ^ 2) = 0 :=
    Nat.floor_eq_zero.2 hquot_lt
  have hcard_le : (activeSubspace (run.x k) (run.ε k)).card ≤ (supportSet xBar).card := by
    have h2 := (hcard k hk0).2
    rw [hfloor0, zero_add] at h2
    exact h2.trans (min_le_left _ _)
  exact (Finset.eq_of_subset_of_card_le (hsuper k hk0) hcard_le).symm

end FiniteIdentification

end Papers.arxiv_2606_24600
