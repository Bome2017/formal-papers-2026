module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Solodky, Y. A. Volynets, "Numerical
   differentiation of functions on the half-line in a weighted uniform metric",
   arXiv:2609.23833, https://arxiv.org/abs/2609.23833. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23833/README.md.
-/

public import Papers.arxiv_2609_23833.BlockEstimate
public import Papers.arxiv_2609_23833.OptimalRecovery

/-!
# Sharp Orders of Optimal Recovery and Information Complexity

Formalizes the sharp lower and two-sided asymptotic bounds for optimal recovery error
`\mathcal{E}^r_\delta(W_s^\mu, \Psi, C, \ell_p)`, minimal radius of Galerkin information
`R^r_{N,\delta}(W_s^\mu, \Psi_N, C, \ell_p)`, and information complexity `N_{\min}(\delta)` from
Sections 3–4 of Solodky and Volynets, *Numerical differentiation of functions on the half-line in
a weighted uniform metric* (`arXiv:2609.23833`).

## Main declarations

* **Lower bound and sharp order for optimal recovery**: `lowRecoveryConst`, `Th_low`, and
  `Cor_opt`.
* **Sharp order for minimal radius of Galerkin information**: `Th_low_R`, `Th_R_order`,
  `Cor_Nrange_i`, `Cor_Nrange_i_tendsto`, and `Cor_Nrange_ii`.
* **Information complexity `N_{\min}(\delta)`**: `infoComplexity`, `infoComplexity_def`, and
  `Th_Nmin`.

## Source correspondence

* Section 3 (, lines 673–684), `DifLag_20260920_en.tex`:
  - `(\ref{Nmin})`: `infoComplexity`.
* Section 4 (, lines 813–1153), `DifLag_20260920_en.tex`:
  - Theorem 4.2: `lowRecoveryConst`, `Th_low`.
  - Corollary 4.3: `Cor_opt`.
  - Theorem 4.4 (, `(\ref{low_est_R})`): `Th_low_R`.
  - Theorem 4.5: `Th_R_order`.
  - Corollary 4.6: `Cor_Nrange_i`, `Cor_Nrange_i_tendsto`,
    `Cor_Nrange_ii`.
  - Theorem 4.7 (, `(\ref{optNp})`): `Th_Nmin`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal lp Nat Real Topology

namespace Papers.arxiv_2609_23833

/-! ### 1. Indistinguishability Principle and Block Test-Function Estimates -/

/-- Two-point indistinguishability lower bound: if `f ∈ W_s^μ`, `‖ξ‖_{ℓ_p} ≤ δ`, and
`ψ (G f - ξ) = ψ (G(-f) + ξ)`, then `‖f^{(r)} √w‖_C ≤ e_δ(W_s^μ, ψ G, C, ℓ_p)`. -/
private lemma indistinguishable_lower_bound {α : ℝ} {hα : -1 < α} {r : ℕ} {s p : ℝ≥0∞}
    {μ δ : ℝ} (ψ : lp (fun _ : ℕ ↦ ℝ) (max p 2) → C(Set.Ioi (0 : ℝ), ℝ))
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α)}
    (hf : f ∈ wienerBall α hα s μ) {ξ : lp (fun _ : ℕ ↦ ℝ) p} (hξ : ‖ξ‖ ≤ δ)
    (hmatch : ψ (perturbedData p (galerkinInfo α hα f) (-ξ)) =
      ψ (perturbedData p (galerkinInfo α hα (-f)) ξ)) :
    weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1) ≤
      recoveryError α hα r s p μ δ ψ := by
  have hnf : -f ∈ wienerBall α hα s μ := neg_mem_wienerBall hf
  have hnξ : ‖-ξ‖ ≤ δ := by simpa using hξ
  let u : C(Set.Ioi (0 : ℝ), ℝ) := ψ (perturbedData p (galerkinInfo α hα f) (-ξ))
  have h1 : weightedSupNorm α
      (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 - u t) ≤
      recoveryError α hα r s p μ δ ψ :=
    le_recoveryError ψ hf hnξ
  have h2 : weightedSupNorm α
      (fun t ↦ -iteratedDeriv r (wienerSmoothRep α hα f) t.1 - u t) ≤
      recoveryError α hα r s p μ δ ψ := by
    have heq : (fun t : Set.Ioi (0 : ℝ) ↦
        -iteratedDeriv r (wienerSmoothRep α hα f) t.1 - u t) =
        fun t : Set.Ioi (0 : ℝ) ↦
          iteratedDeriv r (wienerSmoothRep α hα (-f)) t.1 -
            ψ (perturbedData p (galerkinInfo α hα (-f)) ξ) t := by
      have hid_neg : ∀ (m : ℕ) (g : ℝ → ℝ) (x : ℝ), iteratedDeriv m (-g) x = -iteratedDeriv m g x :=
        fun m ↦ Nat.rec (fun _ _ ↦ rfl)
          (fun m ih g x ↦ by
            rw [iteratedDeriv_succ, iteratedDeriv_succ,
              show iteratedDeriv m (-g) = fun y ↦ -iteratedDeriv m g y from funext (ih g)]
            exact deriv.neg (f := iteratedDeriv m g) (x := x)) m
      ext t
      dsimp only [u]
      rw [wienerSmoothRep_neg, hid_neg, hmatch]
    rw [heq]
    exact le_recoveryError ψ hnf hξ
  have h2f : (fun t : Set.Ioi (0 : ℝ) ↦ (2 : ℝ) * iteratedDeriv r (wienerSmoothRep α hα f) t.1) =
      (fun t : Set.Ioi (0 : ℝ) ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 - u t) -
        (fun t : Set.Ioi (0 : ℝ) ↦ -iteratedDeriv r (wienerSmoothRep α hα f) t.1 - u t) := by
    ext t
    change (2 : ℝ) * iteratedDeriv r (wienerSmoothRep α hα f) t.1 =
      (iteratedDeriv r (wienerSmoothRep α hα f) t.1 - u t) -
        (-iteratedDeriv r (wienerSmoothRep α hα f) t.1 - u t)
    ring
  have h2_smul : weightedSupNorm α
      (fun t ↦ (2 : ℝ) * iteratedDeriv r (wienerSmoothRep α hα f) t.1) =
      ENNReal.ofReal 2 *
        weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1) := by
    have hsmul := weightedSupNorm_smul α (2 : ℝ)
      (fun t : Set.Ioi (0 : ℝ) ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsmul
    exact hsmul
  have h2_eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hmul_le : ENNReal.ofReal 2 *
      weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1) ≤
      ENNReal.ofReal 2 * recoveryError α hα r s p μ δ ψ := by
    calc ENNReal.ofReal 2 *
          weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1)
        = weightedSupNorm α
            (fun t ↦ (2 : ℝ) * iteratedDeriv r (wienerSmoothRep α hα f) t.1) := h2_smul.symm
      _ ≤ weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1 - u t) +
            weightedSupNorm α (fun t ↦ -iteratedDeriv r (wienerSmoothRep α hα f) t.1 - u t) := by
          rw [h2f]; exact weightedSupNorm_sub_le α _ _
      _ ≤ recoveryError α hα r s p μ δ ψ + recoveryError α hα r s p μ δ ψ :=
          add_le_add h1 h2
      _ = ENNReal.ofReal 2 * recoveryError α hα r s p μ δ ψ := by
          rw [← two_mul, h2_eq]
  rw [h2_eq] at hmul_le
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hmul_le

/-- Exact Fourier–Laguerre coefficients of a uniform block function
`a • ∑_{k ∈ Ω} ℓ_k^{(α)}`. -/
private lemma laguerreCoeff_smul_finsetSum_basis (α : ℝ) (hα : -1 < α) (Ω : Finset ℕ)
    (a : ℝ) (k : ℕ) :
    laguerreCoeff α hα (a • ∑ j ∈ Ω, Polynomial.unitLaguerreHilbertBasis α hα j) k =
      if k ∈ Ω then a else 0 := by
  classical
  rw [laguerreCoeff_smul, laguerreCoeff_finsetSum]
  simp only [laguerreCoeff_basis, Finset.sum_ite_eq', mul_ite, mul_one, mul_zero]

/-- Weighted derivative lower bound `‖(a ∑_{k ∈ Ω} ℓ_k^{(α)})^{(r)} √w‖_C ≥ a \bar{c} N^{r + 1}`
for an `N`-element block `Ω ⊆ [N + r, 3 N + r]` and `a > 0`. -/
private lemma block_function_weightedSupNorm_ge {α : ℝ} (hα0 : 0 ≤ α) {N r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hrN : r ≤ N) (Ω : Finset ℕ)
    (hΩsub : Ω ⊆ Finset.Icc (N + r) (3 * N + r)) (hΩcard : Ω.card = N)
    {a : ℝ} (ha : 0 < a) :
    let hα : -1 < α := by linarith
    let f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) :=
      a • ∑ k ∈ Ω, Polynomial.unitLaguerreHilbertBasis α hα k
    ENNReal.ofReal (a * (blockConst α r * (N : ℝ) ^ (r + 1))) ≤
      weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1) := by
  intro hα f
  let g : ℝ → ℝ := fun t ↦ ∑ k ∈ Ω, (Polynomial.unitLaguerrePoly α k).eval t
  have hrep : wienerSmoothRep α hα f = fun t : ℝ ↦ a * g t := by
    ext t
    rw [wienerSmoothRep_def]
    have hterm : (fun k : ℕ ↦ laguerreCoeff α hα f k *
        (Polynomial.unitLaguerrePoly α k).eval t) =
        fun k : ℕ ↦ if k ∈ Ω then a * (Polynomial.unitLaguerrePoly α k).eval t else 0 := by
      ext k
      dsimp [f]
      rw [laguerreCoeff_smul_finsetSum_basis]
      split_ifs <;> ring
    change ∑' k : ℕ, laguerreCoeff α hα f k * (Polynomial.unitLaguerrePoly α k).eval t = a * g t
    rw [hterm, tsum_eq_sum (s := Ω) fun k hk ↦ by simp [hk],
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk, ← Finset.mul_sum]
  have hderiv : (fun t : Set.Ioi (0 : ℝ) ↦ iteratedDeriv r (wienerSmoothRep α hα f) t.1) =
      a • fun t : Set.Ioi (0 : ℝ) ↦ iteratedDeriv r g t.1 := by
    ext t
    rw [hrep, iteratedDeriv_const_mul_field, Pi.smul_apply, smul_eq_mul]
  rw [hderiv, weightedSupNorm_smul, abs_of_pos ha, ENNReal.ofReal_mul ha.le]
  exact mul_le_mul_of_nonneg_left (lemma_BE hα0 hN hr hrN Ω hΩsub hΩcard) bot_le

/-- `ℓ^p` norm of the Fourier–Laguerre coefficient sequence of a uniform block function
`f = a • ∑_{k ∈ Ω} ℓ_k^{(α)}` with `a > 0` and `Ω.Nonempty`. -/
private lemma exists_galerkinInfo_lp_block {α : ℝ} (hα : -1 < α) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Finset ℕ} (hΩ : Ω.Nonempty) {a : ℝ} (ha : 0 < a) :
    let f : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) :=
      a • ∑ k ∈ Ω, Polynomial.unitLaguerreHilbertBasis α hα k
    ∃ ξ : lp (fun _ : ℕ ↦ ℝ) p,
      (∀ k : ℕ, ξ k = laguerreCoeff α hα f k) ∧
        ‖ξ‖ = (Ω.card : ℝ) ^ invExp p * a := by
  intro f
  have hcoeff : laguerreCoeff α hα f = fun k : ℕ ↦ if k ∈ Ω then a else 0 := by
    ext k
    dsimp [f]
    exact laguerreCoeff_smul_finsetSum_basis α hα Ω a k
  have hmem : Memℓp (fun k : ℕ ↦ if k ∈ Ω then a else 0) p := by
    refine (memℓp_zero ?_).of_exponent_ge bot_le
    refine Ω.finite_toSet.subset fun k hk ↦ ?_
    by_contra hkΩ
    exact hk (ite_eq_right hkΩ)
  let ξ : lp (fun _ : ℕ ↦ ℝ) p := ⟨fun k ↦ if k ∈ Ω then a else 0, hmem⟩
  refine ⟨ξ, fun k ↦ by rw [hcoeff], ?_⟩
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [lp.norm_eq_ciSup, invExp_top, Real.rpow_zero, one_mul]
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · change ‖if k ∈ Ω then a else 0‖ ≤ a
      split_ifs
      · exact (abs_of_pos ha).le
      · rw [norm_zero]; exact ha.le
    · obtain ⟨k₀, hk₀⟩ := hΩ
      have hle : ‖ξ k₀‖ ≤ ⨆ k, ‖ξ k‖ :=
        le_ciSup (f := fun k ↦ ‖ξ k‖) (memℓp_infty_iff.mp hmem) k₀
      simpa [ξ, hk₀, Real.norm_of_nonneg ha.le] using hle
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    have instFact : Fact (1 ≤ p) := ⟨hp⟩
    have hcard_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ)
    have hpow : ‖ξ‖ ^ p.toReal = ((Ω.card : ℝ) ^ invExp p * a) ^ p.toReal := by
      rw [lp.norm_rpow_eq_tsum hp0]
      have hterm : (fun k : ℕ ↦ ‖ξ k‖ ^ p.toReal) =
          fun k : ℕ ↦ if k ∈ Ω then a ^ p.toReal else 0 := by
        ext k
        change ‖if k ∈ Ω then a else 0‖ ^ p.toReal = _
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_pos ha]
        · simp [Real.zero_rpow hp0.ne']
      rw [hterm, tsum_eq_sum (s := Ω) fun k hk ↦ by simp [hk],
        Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk, Finset.sum_const, nsmul_eq_mul,
        Real.mul_rpow (Real.rpow_nonneg hcard_pos.le _) ha.le,
        ← Real.rpow_mul hcard_pos.le, invExp_eq_inv_toReal, inv_mul_cancel₀ hp0.ne',
        Real.rpow_one]
    have hrhs_nn : 0 ≤ (Ω.card : ℝ) ^ invExp p * a :=
      mul_nonneg (Real.rpow_nonneg hcard_pos.le _) ha.le
    exact Real.rpow_left_injOn hp0.ne' (norm_nonneg _) hrhs_nn hpow

/-- Membership of a scaled block function `a • ∑_{k ∈ Ω} ℓ_k^{(α)}` in `wienerBall α hα s μ`
when `Ω ⊆ [1, K]` and `a ≤ K^{-μ} (Ω.card)^{-1 / s}`. -/
private lemma block_function_mem_wienerBall {α : ℝ} (hα : -1 < α) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {μ : ℝ} (hμ_nn : 0 ≤ μ) {Ω : Finset ℕ} {K : ℕ}
    (hΩ_pos : ∀ k ∈ Ω, 1 ≤ k) (hΩ_le : ∀ k ∈ Ω, k ≤ K)
    {a : ℝ} (ha : 0 ≤ a) (ha_le : a ≤ (K : ℝ) ^ (-μ) * (Ω.card : ℝ) ^ (-invExp s)) :
    a • ∑ k ∈ Ω, Polynomial.unitLaguerreHilbertBasis α hα k ∈ wienerBall α hα s μ := by
  refine ⟨inWienerSpace_smul a
    (inWienerSpace_finsetSum Ω _ fun k _ ↦ inWienerSpace_basis α hα s μ k), ?_⟩
  have hsum_eq : a • ∑ k ∈ Ω, Polynomial.unitLaguerreHilbertBasis α hα k =
      ∑ k ∈ Ω, (fun _ : ℕ ↦ a) k • Polynomial.unitLaguerreHilbertBasis α hα k := by
    rw [Finset.smul_sum]
  rw [hsum_eq]
  rcases eq_or_ne Ω ∅ with rfl | hΩne
  · simp
  obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hΩne
  have hK1 : 1 ≤ K := (hΩ_pos k₀ hk₀).trans (hΩ_le k₀ hk₀)
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hcard_pos : (0 : ℝ) < Ω.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hΩne))
  let B : ℝ := (Ω.card : ℝ) ^ (-invExp s)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hcard_pos.le _
  have hc : ∀ k ∈ Ω, wienerWeight μ k * |(fun _ : ℕ ↦ a) k| ≤ B := by
    intro k hk
    have hk1 : 1 ≤ k := hΩ_pos k hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk_le_K : (k : ℝ) ≤ K := by exact_mod_cast (hΩ_le k hk)
    rw [wienerWeight_eq_nat hk1, abs_of_nonneg ha]
    calc (k : ℝ) ^ μ * a ≤ (K : ℝ) ^ μ * ((K : ℝ) ^ (-μ) * (Ω.card : ℝ) ^ (-invExp s)) :=
          mul_le_mul (Real.rpow_le_rpow hk_pos.le hk_le_K hμ_nn) ha_le ha (by positivity)
      _ = ((K : ℝ) ^ μ * (K : ℝ) ^ (-μ)) * (Ω.card : ℝ) ^ (-invExp s) := by ring
      _ = B := by
          rw [← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  calc wienerNorm α hα s μ (∑ k ∈ Ω, (fun _ : ℕ ↦ a) k •
          Polynomial.unitLaguerreHilbertBasis α hα k)
      ≤ (Ω.card : ℝ) ^ invExp s * B :=
        wienerNorm_finsetSum_basis_le_card_rpow hs μ Ω (fun _ ↦ a) hB_nn hc
    _ = 1 := by
        dsimp [B]
        rw [← Real.rpow_add hcard_pos, add_neg_cancel, Real.rpow_zero]

/-! ### 2. Lower Bound and Sharp Order for Optimal Recovery (`Th_low`, `Cor_opt`) -/

/-- The explicit lower-bound constant
`c_1 = \bar{c} 2^{-(\mu + 1/s - 1 - r)} 3^{-\mu} r^{-(\mu + 1/s - 1 - r)}` from Theorem 4.2. -/
@[expose] def lowRecoveryConst (α : ℝ) (r : ℕ) (s : ℝ≥0∞) (μ : ℝ) : ℝ :=
  blockConst α r * (2 : ℝ) ^ (-accExp r s μ) * (3 : ℝ) ^ (-μ) * (r : ℝ) ^ (-accExp r s μ)

/-- Definitional unfolding of `lowRecoveryConst`. -/
theorem lowRecoveryConst_def (α : ℝ) (r : ℕ) (s : ℝ≥0∞) (μ : ℝ) :
    lowRecoveryConst α r s μ =
      blockConst α r * (2 : ℝ) ^ (-accExp r s μ) * (3 : ℝ) ^ (-μ) *
        (r : ℝ) ^ (-accExp r s μ) := rfl

/-- Strict positivity of `lowRecoveryConst α r s μ` for `0 ≤ α` and `1 ≤ r`. -/
theorem lowRecoveryConst_pos {α : ℝ} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r) (s : ℝ≥0∞) (μ : ℝ) :
    0 < lowRecoveryConst α r s μ := by
  have hc : 0 < blockConst α r := blockConst_pos hα0 r
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  rw [lowRecoveryConst_def]
  positivity

/-- **Theorem 4.2**: for `0 ≤ α`, `1 ≤ r`, `1 ≤ s`, `1 ≤ p`,
`μ > r + 1 - 1 / s`, and every `0 < δ < 1`,
`\mathcal{E}^r_\delta(W_s^\mu, \Psi, C, \ell_p) \ge`
`c_1 \delta^{(\mu + 1/s - 1 - r)/(\mu + 1/s - 1/p)}`. -/
theorem Th_low {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ENNReal.ofReal (lowRecoveryConst α r s μ * δ ^ optRate r s p μ) ≤
      optRecoveryError α hα r s p μ δ := by
  have ha_pos : 0 < accExp r s μ := (accExp_pos_iff r s μ).mpr hμ
  have hb_pos : 0 < balDenom s p μ := balDenom_pos hr s hp hμ
  have hop_pos : 0 < optRate r s p μ := optRate_pos hr s hp hμ
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ_pos : 0 < μ := by linarith [invExp_le_one hs]
  let c₀ : ℝ := blockConst α r * (2 : ℝ) ^ (-accExp r s μ) *
    (3 : ℝ) ^ (-μ * (1 - optRate r s p μ))
  let delta_star : ℝ := (3 : ℝ) ^ (-μ) * (r : ℝ) ^ (-balDenom s p μ)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; have := blockConst_pos hα0 r; positivity
  have hds_pos : 0 < delta_star := by dsimp [delta_star]; positivity
  have hc₀_at_ds : c₀ * delta_star ^ optRate r s p μ = lowRecoveryConst α r s μ := by
    rw [lowRecoveryConst_def]
    dsimp [c₀, delta_star]
    have h1 : ((3 : ℝ) ^ (-μ) * (r : ℝ) ^ (-balDenom s p μ)) ^ optRate r s p μ =
        (3 : ℝ) ^ (-μ * optRate r s p μ) * (r : ℝ) ^ (-accExp r s μ) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hr_pos.le, optRate_def]
      congr 2
      field_simp [hb_pos.ne']
    rw [h1]
    calc blockConst α r * (2 : ℝ) ^ (-accExp r s μ) * (3 : ℝ) ^ (-μ * (1 - optRate r s p μ)) *
          ((3 : ℝ) ^ (-μ * optRate r s p μ) * (r : ℝ) ^ (-accExp r s μ))
        = blockConst α r * (2 : ℝ) ^ (-accExp r s μ) *
            ((3 : ℝ) ^ (-μ * (1 - optRate r s p μ)) * (3 : ℝ) ^ (-μ * optRate r s p μ)) *
            (r : ℝ) ^ (-accExp r s μ) := by ring
      _ = blockConst α r * (2 : ℝ) ^ (-accExp r s μ) * (3 : ℝ) ^ (-μ) *
            (r : ℝ) ^ (-accExp r s μ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
            show -μ * (1 - optRate r s p μ) + -μ * optRate r s p μ = -μ by ring]
  have hc₁_le_c₀ : lowRecoveryConst α r s μ ≤ c₀ := by
    have h_ds_le_one : delta_star ^ optRate r s p μ ≤ 1 := by
      have h3_le : (3 : ℝ) ^ (-μ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have hr_le : (r : ℝ) ^ (-balDenom s p μ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
      have hprod_le : delta_star ≤ 1 :=
        (mul_le_mul h3_le hr_le (by positivity) zero_le_one).trans_eq (mul_one _)
      exact Real.rpow_le_one (by positivity) hprod_le hop_pos.le
    calc lowRecoveryConst α r s μ = c₀ * delta_star ^ optRate r s p μ := hc₀_at_ds.symm
      _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left h_ds_le_one hc₀_pos.le
      _ = c₀ := mul_one _
  have hsmall : ∀ d : ℝ, 0 < d → d ≤ delta_star →
      ENNReal.ofReal (c₀ * d ^ optRate r s p μ) ≤ optRecoveryError α hα r s p μ d := by
    intro d hd0 hdds
    let x : ℝ := ((3 : ℝ) ^ (-μ) * d⁻¹) ^ (1 / balDenom s p μ)
    have hx_ge_r : (r : ℝ) ≤ x := by
      have h1 : (r : ℝ) ^ balDenom s p μ ≤ (3 : ℝ) ^ (-μ) * d⁻¹ := by
        have hmul : d * (r : ℝ) ^ balDenom s p μ ≤ (3 : ℝ) ^ (-μ) := by
          calc d * (r : ℝ) ^ balDenom s p μ
              ≤ ((3 : ℝ) ^ (-μ) * (r : ℝ) ^ (-balDenom s p μ)) * (r : ℝ) ^ balDenom s p μ :=
                mul_le_mul_of_nonneg_right hdds (Real.rpow_nonneg hr_pos.le _)
            _ = (3 : ℝ) ^ (-μ) * ((r : ℝ) ^ (-balDenom s p μ) * (r : ℝ) ^ balDenom s p μ) := by
                ring
            _ = (3 : ℝ) ^ (-μ) := by
                rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        exact (le_mul_inv_iff₀ hd0).mpr (by linarith)
      calc (r : ℝ) = ((r : ℝ) ^ balDenom s p μ) ^ (1 / balDenom s p μ) := by
            rw [← Real.rpow_mul hr_pos.le, mul_one_div_cancel hb_pos.ne', Real.rpow_one]
        _ ≤ ((3 : ℝ) ^ (-μ) * d⁻¹) ^ (1 / balDenom s p μ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hr_pos.le _) h1 (by positivity)
    have hx_ge_one : 1 ≤ x := hr1.trans hx_ge_r
    have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge_one
    let N₁ : ℕ := Nat.ceil x
    have hx_le_N₁ : x ≤ (N₁ : ℝ) := Nat.le_ceil x
    have hrN₁ : r ≤ N₁ := Nat.cast_le.mp (hx_ge_r.trans hx_le_N₁)
    have hN₁ : 1 ≤ N₁ := hr.trans hrN₁
    have hN₁_pos : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hN₁_le_2x : (N₁ : ℝ) ≤ 2 * x := by
      have hceil := Nat.ceil_lt_add_one hx_pos.le
      linarith
    let a : ℝ := (3 : ℝ) ^ (-μ) * (N₁ : ℝ) ^ (-μ - invExp s)
    have ha_pos' : 0 < a := by dsimp [a]; positivity
    let Ω₁ : Finset ℕ := Finset.Ico (N₁ + r) (2 * N₁ + r)
    have hΩ₁card : Ω₁.card = N₁ := by dsimp [Ω₁]; rw [Nat.card_Ico]; omega
    have hΩ₁ne : Ω₁.Nonempty := Finset.card_pos.mp (hΩ₁card ▸ hN₁)
    have hΩ₁sub : Ω₁ ⊆ Finset.Icc (N₁ + r) (3 * N₁ + r) := by
      intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
    let f₁ : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) :=
      a • ∑ k ∈ Ω₁, Polynomial.unitLaguerreHilbertBasis α hα k
    have hf₁_ball : f₁ ∈ wienerBall α hα s μ := by
      refine block_function_mem_wienerBall hα hs hμ_pos.le (K := 3 * N₁)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega) ha_pos'.le ?_
      dsimp [a]
      rw [hΩ₁card, Nat.cast_mul, Nat.cast_ofNat,
        Real.mul_rpow (by norm_num) hN₁_pos.le, mul_assoc, ← Real.rpow_add hN₁_pos,
        sub_eq_add_neg]
    obtain ⟨ξ₁, hξ₁_coord, hξ₁_norm⟩ := exists_galerkinInfo_lp_block hα hp hΩ₁ne ha_pos'
    have hξ₁_le_d : ‖ξ₁‖ ≤ d := by
      rw [hξ₁_norm, hΩ₁card]
      calc (N₁ : ℝ) ^ invExp p * a
          = (3 : ℝ) ^ (-μ) * ((N₁ : ℝ) ^ invExp p * (N₁ : ℝ) ^ (-μ - invExp s)) := by
            dsimp [a]; ring
        _ = (3 : ℝ) ^ (-μ) * (N₁ : ℝ) ^ (-balDenom s p μ) := by
            rw [← Real.rpow_add hN₁_pos, balDenom_def]
            congr 2; ring
        _ ≤ (3 : ℝ) ^ (-μ) * x ^ (-balDenom s p μ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hx_pos hx_le_N₁ (by linarith)) (by positivity)
        _ = d := by
            dsimp [x]
            rw [← Real.rpow_mul (by positivity),
              show 1 / balDenom s p μ * -balDenom s p μ = -1 by field_simp [hb_pos.ne'],
              Real.rpow_neg_one, mul_inv, inv_inv, ← mul_assoc,
              mul_inv_cancel₀ (by positivity), one_mul]
    have hBE_f₁ : ENNReal.ofReal (c₀ * d ^ optRate r s p μ) ≤
        weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f₁) t.1) := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        (block_function_weightedSupNorm_ge hα0 hN₁ hr hrN₁ Ω₁ hΩ₁sub hΩ₁card ha_pos')
      have h_eq1 : a * (blockConst α r * (N₁ : ℝ) ^ (r + 1)) =
          (3 : ℝ) ^ (-μ) * blockConst α r * (N₁ : ℝ) ^ (-accExp r s μ) := by
        rw [← Real.rpow_natCast (N₁ : ℝ) (r + 1), Nat.cast_add, Nat.cast_one]
        dsimp [a]
        calc (3 : ℝ) ^ (-μ) * (N₁ : ℝ) ^ (-μ - invExp s) *
              (blockConst α r * (N₁ : ℝ) ^ ((r : ℝ) + 1))
            = (3 : ℝ) ^ (-μ) * blockConst α r *
                ((N₁ : ℝ) ^ (-μ - invExp s) * (N₁ : ℝ) ^ ((r : ℝ) + 1)) := by ring
          _ = (3 : ℝ) ^ (-μ) * blockConst α r * (N₁ : ℝ) ^ (-accExp r s μ) := by
              rw [← Real.rpow_add hN₁_pos, accExp_def]
              congr 2; ring
      have hN₁_pow : (2 * x) ^ (-accExp r s μ) ≤ (N₁ : ℝ) ^ (-accExp r s μ) :=
        Real.rpow_le_rpow_of_nonpos hN₁_pos hN₁_le_2x (by linarith)
      have h2x_eq : (2 * x) ^ (-accExp r s μ) =
          (2 : ℝ) ^ (-accExp r s μ) * (3 : ℝ) ^ (μ * optRate r s p μ) * d ^ optRate r s p μ := by
        dsimp [x]
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul (by positivity),
          show 1 / balDenom s p μ * -accExp r s μ = -optRate r s p μ by
            rw [optRate_def]; ring,
          Real.mul_rpow (by positivity) (inv_nonneg.mpr hd0.le),
          ← Real.rpow_mul (by norm_num), Real.inv_rpow hd0.le,
          ← Real.rpow_neg hd0.le, neg_neg,
          show -μ * -optRate r s p μ = μ * optRate r s p μ by ring]
        ring
      have hconst_nn : 0 ≤ (3 : ℝ) ^ (-μ) * blockConst α r := by
        have := (blockConst_pos hα0 r).le; positivity
      rw [h_eq1]
      calc c₀ * d ^ optRate r s p μ
          = (3 : ℝ) ^ (-μ) * blockConst α r *
              ((2 : ℝ) ^ (-accExp r s μ) * (3 : ℝ) ^ (μ * optRate r s p μ) *
                d ^ optRate r s p μ) := by
            dsimp [c₀]
            have h3 : (3 : ℝ) ^ (-μ * (1 - optRate r s p μ)) =
                (3 : ℝ) ^ (-μ) * (3 : ℝ) ^ (μ * optRate r s p μ) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
              congr 1; ring
            rw [h3]; ring
        _ = (3 : ℝ) ^ (-μ) * blockConst α r * (2 * x) ^ (-accExp r s μ) := by rw [h2x_eq]
        _ ≤ (3 : ℝ) ^ (-μ) * blockConst α r * (N₁ : ℝ) ^ (-accExp r s μ) :=
            mul_le_mul_of_nonneg_left hN₁_pow hconst_nn
    rw [optRecoveryError_def]
    refine le_iInf fun ψ ↦ ?_
    refine hBE_f₁.trans (indistinguishable_lower_bound ψ hf₁_ball hξ₁_le_d ?_)
    congr 1
    ext k
    dsimp [f₁]
    simp [laguerreCoeff_neg, hξ₁_coord k]
  rcases le_or_gt δ delta_star with hδ_le | hδ_gt
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (hsmall δ hδ0 hδ_le)
    exact mul_le_mul_of_nonneg_right hc₁_le_c₀ (Real.rpow_nonneg hδ0.le _)
  · have hpow_le : δ ^ optRate r s p μ ≤ 1 := Real.rpow_le_one hδ0.le hδ1.le hop_pos.le
    calc ENNReal.ofReal (lowRecoveryConst α r s μ * δ ^ optRate r s p μ)
        ≤ ENNReal.ofReal (lowRecoveryConst α r s μ * 1) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hpow_le (lowRecoveryConst_pos hα0 hr s μ).le)
      _ = ENNReal.ofReal (c₀ * delta_star ^ optRate r s p μ) := by rw [mul_one, hc₀_at_ds]
      _ ≤ optRecoveryError α hα r s p μ delta_star := hsmall delta_star hds_pos le_rfl
      _ ≤ optRecoveryError α hα r s p μ δ :=
          optRecoveryError_monotone_delta α hα r s p μ hδ_gt.le

/-- **Corollary 4.3**: for `0 ≤ α`, `1 ≤ r`, `1 ≤ s`, `1 ≤ p`,
`μ > r + 1 - 1 / s`, `θ > accExp r s μ`, `0 < Cν`, and `0 < a₁ ≤ a₂`, we have
`\mathcal{E}^r_\delta(W_s^\mu, \Psi, C, \ell_p) \asymp`
`\delta^{(\mu + 1/s - 1 - r)/(\mu + 1/s - 1/p)}` for all `0 < δ < 1`, attained on every summation
method `(\ref{ModVer})` in `\mathcal{S}^\theta` at any integer level `N ≥ r` with
`N \asymp \delta^{-1 / (\mu + 1/s - 1/p)}`, and such a level
`N(δ) = \max\{r, \lceil \delta^{-1 / (\mu + 1/s - 1/p)} \rceil\}` exists for every `0 < δ < 1`. -/
theorem Cor_opt {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ θ Cν a₁ a₂ : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) (hθ : accExp r s μ < θ) (hCν : 0 < Cν)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    ∃ c_lo > 0, ∃ c_hi > 0,
      (∀ δ : ℝ, 0 < δ → δ < 1 →
        ENNReal.ofReal (c_lo * δ ^ optRate r s p μ) ≤ optRecoveryError α hα r s p μ δ) ∧
      (∀ ν : ℕ → ℕ → ℝ, IsSummationClass θ Cν ν →
        ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ N : ℕ, r ≤ N →
        a₁ * δ ^ (-1 / balDenom s p μ) ≤ (N : ℝ) →
        (N : ℝ) ≤ a₂ * δ ^ (-1 / balDenom s p μ) →
        optRecoveryError α hα r s p μ δ ≤
            recoveryError α hα r s p μ δ (summationRecoveryOp α r ν N p) ∧
          recoveryError α hα r s p μ δ (summationRecoveryOp α r ν N p) ≤
            ENNReal.ofReal (c_hi * δ ^ optRate r s p μ)) ∧
      (∀ δ : ℝ, 0 < δ → δ < 1 →
        ∃ N : ℕ, r ≤ N ∧
          1 * δ ^ (-1 / balDenom s p μ) ≤ (N : ℝ) ∧
          (N : ℝ) ≤ max (r : ℝ) 2 * δ ^ (-1 / balDenom s p μ)) := by
  obtain ⟨c_hi, hc_hi, hup⟩ := Th_up (hα := hα) hα0 hr hs hp hμ hθ hCν ha₁ ha₁₂
  refine ⟨lowRecoveryConst α r s μ, lowRecoveryConst_pos hα0 hr s μ, c_hi, hc_hi,
    fun δ hδ0 hδ1 ↦ Th_low hα0 hr hs hp hμ hδ0 hδ1,
    fun ν hν δ hδ0 hδ1 N hrN hN_lo hN_hi ↦ ?_,
    fun δ hδ0 hδ1 ↦ ?_⟩
  · refine ⟨optRecoveryError_le_recoveryError α hα r s p μ δ _, ?_⟩
    rw [recoveryError_le_iff]
    intro f hf ξ hξ
    exact hup ν hν f hf ξ δ hδ0 hδ1 hξ N hrN hN_lo hN_hi
  · have hb_pos : 0 < balDenom s p μ := balDenom_pos hr s hp hμ
    have hexp_neg : -1 / balDenom s p μ < 0 := div_neg_of_neg_of_pos (by norm_num) hb_pos
    let x : ℝ := δ ^ (-1 / balDenom s p μ)
    have hx_gt_one : 1 < x := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hδ0 hδ1 hexp_neg
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt_one
    let N : ℕ := max r (Nat.ceil x)
    refine ⟨N, le_max_left r _, ?_, ?_⟩
    · rw [one_mul]
      exact (Nat.le_ceil x).trans (by exact_mod_cast le_max_right r (Nat.ceil x))
    · have hceil_le : (Nat.ceil x : ℝ) ≤ 2 * x := by
        have hlt := Nat.ceil_lt_add_one hx_pos.le
        linarith
      have hr_le : (r : ℝ) ≤ max (r : ℝ) 2 * x := by
        calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
          _ ≤ max (r : ℝ) 2 * x :=
              mul_le_mul (le_max_left _ _) hx_gt_one.le zero_le_one (by positivity)
      have hceil_le' : (Nat.ceil x : ℝ) ≤ max (r : ℝ) 2 * x := by
        calc (Nat.ceil x : ℝ) ≤ 2 * x := hceil_le
          _ ≤ max (r : ℝ) 2 * x :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le
      have hN_cast : (N : ℝ) = max (r : ℝ) (Nat.ceil x : ℝ) := by
        dsimp [N]; push_cast; rfl
      rw [hN_cast]
      exact max_le hr_le hceil_le'

/-! ### 3. Sharp Orders for Minimal Radius of Galerkin Information (`Th_low_R`, `Th_R_order`,
`Cor_Nrange`) -/

/-- **Theorem 4.4 (, `(\ref{low_est_R})`)**: for `0 ≤ α`, `1 ≤ r`, `1 ≤ s`,
`1 ≤ p`, and `μ > r + 1 - 1 / s`, there exists `c > 0` such that for every `0 < δ < 1` and
every integer `N ≥ 1`,
`R^r_{N,\delta}(W_s^\mu, \Psi_N, C, \ell_p) \ge`
`c \max\{\delta^{(\mu+1/s-1-r)/(\mu+1/s-1/p)}, N^{-(\mu+1/s-1-r)}\}`. -/
theorem Th_low_R {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ) :
    ∃ c > 0, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ N : ℕ, 1 ≤ N →
      ENNReal.ofReal
          (c * max (δ ^ optRate r s p μ) ((N : ℝ) ^ (-accExp r s μ))) ≤
        galerkinRadius α hα r s p μ N δ := by
  have ha_pos : 0 < accExp r s μ := (accExp_pos_iff r s μ).mpr hμ
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ_pos : 0 < μ := by linarith [invExp_le_one hs]
  let c₁ : ℝ := lowRecoveryConst α r s μ
  have hc₁ : 0 < c₁ := lowRecoveryConst_pos hα0 hr s μ
  let c₂ : ℝ := (4 : ℝ) ^ (-μ) * blockConst α r * (r : ℝ) ^ (-accExp r s μ)
  have hc₂ : 0 < c₂ := by dsimp [c₂]; have := blockConst_pos hα0 r; positivity
  have h_ge_r : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, r ≤ N →
      ENNReal.ofReal ((4 : ℝ) ^ (-μ) * blockConst α r * (N : ℝ) ^ (-accExp r s μ)) ≤
        galerkinRadius α hα r s p μ N δ := by
    intro δ hδ0 N hrN
    have hN : 1 ≤ N := hr.trans hrN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [galerkinRadius_def]
    refine le_iInf fun ⟨Ω, hΩcard⟩ ↦ le_iInf fun ψ ↦ ?_
    let I : Finset ℕ := Finset.Icc (N + r) (3 * N + r)
    have hIcard : I.card = 2 * N + 1 := by dsimp [I]; rw [Nat.card_Icc]; omega
    have hsdiff_card : N ≤ (I \ Ω).card := by
      have h1 := Finset.le_card_sdiff Ω I
      omega
    obtain ⟨Λ, hΛsub, hΛcard⟩ := Finset.exists_subset_card_eq hsdiff_card
    have hΛsubI : Λ ⊆ I := hΛsub.trans Finset.sdiff_subset
    have hΛdisj : Disjoint Λ Ω := Finset.disjoint_left.mpr fun k hk ↦
      (Finset.mem_sdiff.mp (hΛsub hk)).2
    let a : ℝ := (4 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ - invExp s)
    have ha_pos' : 0 < a := by dsimp [a]; positivity
    let f₂ : MeasureTheory.Lp ℝ 2 (MeasureTheory.laguerreMeasure α) :=
      a • ∑ k ∈ Λ, Polynomial.unitLaguerreHilbertBasis α hα k
    have hf₂_ball : f₂ ∈ wienerBall α hα s μ := by
      refine block_function_mem_wienerBall hα hs hμ_pos.le (K := 4 * N)
        (fun k hk ↦ by have := Finset.mem_Icc.mp (hΛsubI hk); omega)
        (fun k hk ↦ by have := Finset.mem_Icc.mp (hΛsubI hk); omega) ha_pos'.le ?_
      dsimp [a]
      rw [hΛcard, Nat.cast_mul, Nat.cast_ofNat,
        Real.mul_rpow (by norm_num) hN_pos.le, mul_assoc, ← Real.rpow_add hN_pos,
        sub_eq_add_neg]
    have hBE_f₂ : ENNReal.ofReal ((4 : ℝ) ^ (-μ) * blockConst α r * (N : ℝ) ^ (-accExp r s μ)) ≤
        weightedSupNorm α (fun t ↦ iteratedDeriv r (wienerSmoothRep α hα f₂) t.1) := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        (block_function_weightedSupNorm_ge hα0 hN hr hrN Λ hΛsubI hΛcard ha_pos')
      dsimp [a]
      rw [← Real.rpow_natCast (N : ℝ) (r + 1), Nat.cast_add, Nat.cast_one]
      calc (4 : ℝ) ^ (-μ) * blockConst α r * (N : ℝ) ^ (-accExp r s μ)
          = (4 : ℝ) ^ (-μ) * blockConst α r *
              ((N : ℝ) ^ (-μ - invExp s) * (N : ℝ) ^ ((r : ℝ) + 1)) := by
            rw [← Real.rpow_add hN_pos, accExp_def]
            congr 2; ring
        _ ≤ (4 : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ - invExp s) *
              (blockConst α r * (N : ℝ) ^ ((r : ℝ) + 1)) := by ring_nf; exact le_rfl
    refine hBE_f₂.trans (indistinguishable_lower_bound
      (fun y ↦ ψ (coordProj (max p 2) Ω y)) hf₂_ball (ξ := 0) (by simp [hδ0.le]) ?_)
    congr 1
    ext k
    simp only [coordProj_apply, perturbedData_apply, neg_zero, lp.coeFn_zero, Pi.zero_apply,
      add_zero, galerkinInfo_apply]
    split_ifs with hkΩ
    · have hkΛ : k ∉ Λ := Finset.disjoint_right.mp hΛdisj hkΩ
      dsimp [f₂]
      rw [laguerreCoeff_neg, laguerreCoeff_smul_finsetSum_basis, ite_eq_right hkΛ, neg_zero]
    · rfl
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun δ hδ0 hδ1 N hN ↦ ?_⟩
  have h1 : ENNReal.ofReal (min c₁ c₂ * δ ^ optRate r s p μ) ≤
      galerkinRadius α hα r s p μ N δ := by
    calc ENNReal.ofReal (min c₁ c₂ * δ ^ optRate r s p μ)
        ≤ ENNReal.ofReal (c₁ * δ ^ optRate r s p μ) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hδ0.le _))
      _ ≤ optRecoveryError α hα r s p μ δ := Th_low hα0 hr hs hp hμ hδ0 hδ1
      _ ≤ galerkinRadius α hα r s p μ N δ := optRecoveryError_le_galerkinRadius α hα r s p μ N δ
  have h2 : ENNReal.ofReal (min c₁ c₂ * (N : ℝ) ^ (-accExp r s μ)) ≤
      galerkinRadius α hα r s p μ N δ := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    refine (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))).trans ?_
    by_cases hrN : r ≤ N
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (h_ge_r δ hδ0 N hrN)
      have hr_le_one : (r : ℝ) ^ (-accExp r s μ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith)
      have h4b_nn : 0 ≤ (4 : ℝ) ^ (-μ) * blockConst α r := by
        have := (blockConst_pos hα0 r).le; positivity
      dsimp [c₂]
      calc (4 : ℝ) ^ (-μ) * blockConst α r * (r : ℝ) ^ (-accExp r s μ) *
            (N : ℝ) ^ (-accExp r s μ)
          ≤ (4 : ℝ) ^ (-μ) * blockConst α r * 1 * (N : ℝ) ^ (-accExp r s μ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr_le_one h4b_nn) (by positivity)
        _ = (4 : ℝ) ^ (-μ) * blockConst α r * (N : ℝ) ^ (-accExp r s μ) := by ring
    · have hNr : N ≤ r := Nat.le_of_not_ge hrN
      have hN_pow_le : (N : ℝ) ^ (-accExp r s μ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
      calc ENNReal.ofReal (c₂ * (N : ℝ) ^ (-accExp r s μ))
          ≤ ENNReal.ofReal (c₂ * 1) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hN_pow_le hc₂.le)
        _ = ENNReal.ofReal ((4 : ℝ) ^ (-μ) * blockConst α r * (r : ℝ) ^ (-accExp r s μ)) := by
            dsimp [c₂]; ring_nf
        _ ≤ galerkinRadius α hα r s p μ r δ := h_ge_r δ hδ0 r le_rfl
        _ ≤ galerkinRadius α hα r s p μ N δ :=
            galerkinRadius_antitone_N α hα r s p μ hNr δ
  rcases le_total (δ ^ optRate r s p μ) ((N : ℝ) ^ (-accExp r s μ)) with hle | hge
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hge]

/-- **Theorem 4.5**: for `0 ≤ α`, `1 ≤ r`, `1 ≤ s`, `1 ≤ p`,
`μ > r + 1 - 1 / s`, `θ > accExp r s μ`, `0 < Cν`, and `0 < a₁ ≤ a₂`, for every `0 < δ < 1` and
every integer `N ≥ 1` with `N \asymp \delta^{-1 / (\mu + 1/s - 1/p)}`, we have
`R^r_{N,\delta}(W_s^\mu, \Psi_N, C, \ell_p) \asymp \delta^{(\mu+1/s-1-r)/(\mu+1/s-1/p)}`
and `\asymp N^{-(\mu+1/s-1-r)}`, with upper bound attained in `\mathcal{S}^\theta`. -/
theorem Th_R_order {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ θ Cν a₁ a₂ : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) (hθ : accExp r s μ < θ) (hCν : 0 < Cν)
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    ∃ c_lo > 0, ∃ c_hi > 0,
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ N : ℕ, 1 ≤ N →
      a₁ * δ ^ (-1 / balDenom s p μ) ≤ (N : ℝ) →
      (N : ℝ) ≤ a₂ * δ ^ (-1 / balDenom s p μ) →
      ENNReal.ofReal (c_lo * δ ^ optRate r s p μ) ≤ galerkinRadius α hα r s p μ N δ ∧
        galerkinRadius α hα r s p μ N δ ≤ ENNReal.ofReal (c_hi * δ ^ optRate r s p μ) ∧
        a₂ ^ (-accExp r s μ) * δ ^ optRate r s p μ ≤ (N : ℝ) ^ (-accExp r s μ) ∧
        (N : ℝ) ^ (-accExp r s μ) ≤ a₁ ^ (-accExp r s μ) * δ ^ optRate r s p μ ∧
        (∀ ν : ℕ → ℕ → ℝ, IsSummationClass θ Cν ν → r ≤ N →
          galerkinRadius α hα r s p μ N δ ≤
              recoveryError α hα r s p μ δ
                (fun y ↦ summationRecoveryOp α r ν N p
                  (coordProj (max p 2) (Finset.Icc r N) y)) ∧
            recoveryError α hα r s p μ δ
                (fun y ↦ summationRecoveryOp α r ν N p
                  (coordProj (max p 2) (Finset.Icc r N) y)) ≤
              ENNReal.ofReal (c_hi * δ ^ optRate r s p μ)) := by
  have ha_pos : 0 < accExp r s μ := (accExp_pos_iff r s μ).mpr hμ
  have hb_pos : 0 < balDenom s p μ := balDenom_pos hr s hp hμ
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have ha₂ : 0 < a₂ := ha₁.trans_le ha₁₂
  obtain ⟨c_lo, hc_lo, hlow⟩ := Th_low_R (hα := hα) hα0 hr hs hp hμ
  obtain ⟨c_up, hc_up, hup⟩ := Th_up (hα := hα) hα0 hr hs hp hμ hθ hCν ha₁ ha₁₂
  obtain ⟨c_f, hc_f, hup_f⟩ := Th_up (hα := hα) hα0 hr hs hp hμ hθ zero_lt_one ha₁ ha₁₂
  obtain ⟨B₀, hB₀, hB_sup⟩ := wienerBallDerivSup_le_ofReal (hα := hα) hα0 hr hs hμ
  let c_hi : ℝ := max (max c_up c_f) (B₀ * ((r : ℝ) / a₁) ^ accExp r s μ)
  have hc_up_le : c_up ≤ c_hi := (le_max_left c_up c_f).trans (le_max_left _ _)
  have hc_f_le : c_f ≤ c_hi := (le_max_right c_up c_f).trans (le_max_left _ _)
  refine ⟨c_lo, hc_lo, c_hi, lt_of_lt_of_le hc_up hc_up_le,
    fun δ hδ0 hδ1 N hN hN_lo hN_hi ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_, fun ν hν hrN ↦ ?_⟩
  · exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc_lo.le)).trans (hlow δ hδ0 hδ1 N hN)
  · by_cases hrN : r ≤ N
    · have h_att : recoveryError α hα r s p μ δ
          (fun y ↦ summationRecoveryOp α r fourierArray N p
            (coordProj (max p 2) (Finset.Icc r N) y)) ≤
          ENNReal.ofReal (c_hi * δ ^ optRate r s p μ) := by
        rw [recoveryError_le_iff]
        intro f hf ξ hξ
        rw [summationRecoveryOp_comp_coordProj_Icc]
        exact (hup_f fourierArray (fourierArray_mem_isSummationClass (ha_pos.trans hθ))
          f hf ξ δ hδ0 hδ1 hξ N hrN hN_lo hN_hi).trans
          (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hc_f_le (Real.rpow_nonneg hδ0.le _)))
      have hcard : (Finset.Icc r N).card ≤ N := by rw [Nat.card_Icc]; omega
      exact (galerkinRadius_le_recoveryError hcard _).trans h_att
    · have hN_lt_r : (N : ℝ) < r := by exact_mod_cast Nat.lt_of_not_ge hrN
      have hδ_pow_lt : δ ^ (-1 / balDenom s p μ) < (r : ℝ) / a₁ := by
        rw [lt_div_iff₀ ha₁, mul_comm]
        exact hN_lo.trans_lt hN_lt_r
      have h1_le : 1 ≤ ((r : ℝ) / a₁) ^ accExp r s μ * δ ^ optRate r s p μ := by
        have hpow : δ ^ (-optRate r s p μ) ≤ ((r : ℝ) / a₁) ^ accExp r s μ := by
          calc δ ^ (-optRate r s p μ)
              = (δ ^ (-1 / balDenom s p μ)) ^ accExp r s μ := by
                rw [← Real.rpow_mul hδ0.le, optRate_def]; congr 1; ring
            _ ≤ ((r : ℝ) / a₁) ^ accExp r s μ :=
                Real.rpow_le_rpow (by positivity) hδ_pow_lt.le ha_pos.le
        calc (1 : ℝ) = δ ^ optRate r s p μ * δ ^ (-optRate r s p μ) := by
              rw [← Real.rpow_add hδ0, add_neg_cancel, Real.rpow_zero]
          _ ≤ δ ^ optRate r s p μ * ((r : ℝ) / a₁) ^ accExp r s μ :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hδ0.le _)
          _ = ((r : ℝ) / a₁) ^ accExp r s μ * δ ^ optRate r s p μ := mul_comm _ _
      refine (galerkinRadius_le_wienerBallDerivSup α hα r s p μ N δ).trans
        (hB_sup.trans (ENNReal.ofReal_le_ofReal ?_))
      calc B₀ = B₀ * 1 := (mul_one _).symm
        _ ≤ B₀ * (((r : ℝ) / a₁) ^ accExp r s μ * δ ^ optRate r s p μ) :=
            mul_le_mul_of_nonneg_left h1_le hB₀.le
        _ = (B₀ * ((r : ℝ) / a₁) ^ accExp r s μ) * δ ^ optRate r s p μ := by ring
        _ ≤ c_hi * δ ^ optRate r s p μ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ0.le _)
  · calc a₂ ^ (-accExp r s μ) * δ ^ optRate r s p μ
        = (a₂ * δ ^ (-1 / balDenom s p μ)) ^ (-accExp r s μ) := by
          rw [Real.mul_rpow ha₂.le (by positivity), ← Real.rpow_mul hδ0.le, optRate_def]
          congr 2; ring
      _ ≤ (N : ℝ) ^ (-accExp r s μ) :=
          Real.rpow_le_rpow_of_nonpos hN_pos hN_hi (by linarith)
  · calc (N : ℝ) ^ (-accExp r s μ)
        ≤ (a₁ * δ ^ (-1 / balDenom s p μ)) ^ (-accExp r s μ) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos ha₁ (by positivity)) hN_lo (by linarith)
      _ = a₁ ^ (-accExp r s μ) * δ ^ optRate r s p μ := by
          rw [Real.mul_rpow ha₁.le (by positivity), ← Real.rpow_mul hδ0.le, optRate_def]
          congr 2; ring
  · have hcard : (Finset.Icc r N).card ≤ N := by rw [Nat.card_Icc]; omega
    refine ⟨galerkinRadius_le_recoveryError hcard _, ?_⟩
    rw [recoveryError_le_iff]
    intro f hf ξ hξ
    rw [summationRecoveryOp_comp_coordProj_Icc]
    exact (hup ν hν f hf ξ δ hδ0 hδ1 hξ N hrN hN_lo hN_hi).trans
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hc_up_le (Real.rpow_nonneg hδ0.le _)))

/-- **Corollary 4.6 (i)**: for every `A > 0`, there exists `ε > 0`
depending only on `A, α, r, μ, s, p` such that for all `0 < δ < 1` and all integers
`1 ≤ N ≤ ε δ^{-1 / (\mu + 1/s - 1/p)}`,
`R^r_{N,\delta}(W_s^\mu, \Psi_N, C, \ell_p) \ge A \delta^{(\mu+1/s-1-r)/(\mu+1/s-1/p)}`. -/
theorem Cor_Nrange_i {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ A : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) (hA : 0 < A) :
    ∃ eps > 0, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ eps * δ ^ (-1 / balDenom s p μ) →
      ENNReal.ofReal (A * δ ^ optRate r s p μ) ≤ galerkinRadius α hα r s p μ N δ := by
  have ha_pos : 0 < accExp r s μ := (accExp_pos_iff r s μ).mpr hμ
  have hb_pos : 0 < balDenom s p μ := balDenom_pos hr s hp hμ
  obtain ⟨c, hc, hlow⟩ := Th_low_R (hα := hα) hα0 hr hs hp hμ
  let eps : ℝ := (c / A) ^ (1 / accExp r s μ)
  have heps : 0 < eps := by dsimp [eps]; positivity
  refine ⟨eps, heps, fun δ hδ0 hδ1 N hN hN_le ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have heps_pow : c * eps ^ (-accExp r s μ) = A := by
    dsimp [eps]
    rw [← Real.rpow_mul (by positivity),
      show 1 / accExp r s μ * -accExp r s μ = -1 by field_simp [ha_pos.ne'],
      Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hc.ne']
  have hbound : A * δ ^ optRate r s p μ ≤
      c * max (δ ^ optRate r s p μ) ((N : ℝ) ^ (-accExp r s μ)) := by
    calc A * δ ^ optRate r s p μ
        = c * (eps ^ (-accExp r s μ) * δ ^ optRate r s p μ) := by rw [← heps_pow]; ring
      _ = c * (eps * δ ^ (-1 / balDenom s p μ)) ^ (-accExp r s μ) := by
          rw [Real.mul_rpow heps.le (by positivity), ← Real.rpow_mul hδ0.le, optRate_def]
          congr 3; ring
      _ ≤ c * (N : ℝ) ^ (-accExp r s μ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hN_pos hN_le (by linarith)) hc.le
      _ ≤ c * max (δ ^ optRate r s p μ) ((N : ℝ) ^ (-accExp r s μ)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le
  exact (ENNReal.ofReal_le_ofReal hbound).trans (hlow δ hδ0 hδ1 N hN)

/-- **Corollary 4.6 (i) asymptotic divergence**: if integer truncation
levels `N(δ) ≥ 1` satisfy `N(δ) = o(\delta^{-1 / (\mu + 1/s - 1/p)})` as `δ → 0⁺`, then the
normalized Galerkin radius ratio diverges to `\infty` as `δ → 0⁺`. -/
theorem Cor_Nrange_i_tendsto {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ)
    (N : ℝ → ℕ) (hN1 : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, 1 ≤ N δ)
    (hNo : Tendsto (fun δ : ℝ ↦ (N δ : ℝ) * δ ^ (1 / balDenom s p μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    Tendsto
      (fun δ : ℝ ↦
        galerkinRadius α hα r s p μ (N δ) δ / ENNReal.ofReal (δ ^ optRate r s p μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ⊤) := by
  have hb_pos : 0 < balDenom s p μ := balDenom_pos hr s hp hμ
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  let A : ℝ := (M : ℝ) + 1
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨eps, heps, h_eps⟩ := Cor_Nrange_i (hα := hα) hα0 hr hs hp hμ hA
  have hev_ioo : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), δ ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with δ h0 h1
    exact ⟨h0, h1⟩
  have hev_small : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (N δ : ℝ) * δ ^ (1 / balDenom s p μ) < eps :=
    (tendsto_order.mp hNo).2 eps heps
  filter_upwards [hev_ioo, hev_small] with δ ⟨hδ0, hδ1⟩ hN_small
  have hN_le : (N δ : ℝ) ≤ eps * δ ^ (-1 / balDenom s p μ) := by
    have hmul : (N δ : ℝ) * δ ^ (1 / balDenom s p μ) ≤ eps := hN_small.le
    calc (N δ : ℝ) = ((N δ : ℝ) * δ ^ (1 / balDenom s p μ)) * δ ^ (-1 / balDenom s p μ) := by
          rw [mul_assoc, ← Real.rpow_add hδ0, ← add_div, add_neg_cancel, zero_div,
            Real.rpow_zero, mul_one]
      _ ≤ eps * δ ^ (-1 / balDenom s p μ) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
  have hrad := h_eps δ hδ0 hδ1 (N δ) (hN1 δ ⟨hδ0, hδ1⟩) hN_le
  have hden_pos : 0 < δ ^ optRate r s p μ := Real.rpow_pos_of_pos hδ0 _
  have hden_ne_zero : ENNReal.ofReal (δ ^ optRate r s p μ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hden_pos).ne'
  have hden_ne_top : ENNReal.ofReal (δ ^ optRate r s p μ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv_ge : ENNReal.ofReal A ≤
      galerkinRadius α hα r s p μ (N δ) δ / ENNReal.ofReal (δ ^ optRate r s p μ) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hden_ne_zero) (Or.inl hden_ne_top),
      ← ENNReal.ofReal_mul hA.le]
    exact hrad
  have hM_lt : (M : ℝ≥0∞) < ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hA).mpr (by dsimp [A]; linarith)
  exact lt_of_lt_of_le hM_lt hdiv_ge

/-- **Corollary 4.6 (ii)**: for every `c₀ > 0`, there exists `C₀ > 0`
depending only on `c₀, α, r, μ, s, p` such that for all `0 < δ < 1` and all integers
`N ≥ c₀ δ^{-1 / (\mu + 1/s - 1/p)}`,
`R^r_{N,\delta}(W_s^\mu, \Psi_N, C, \ell_p) \le C_0 \delta^{(\mu+1/s-1-r)/(\mu+1/s-1/p)}`. -/
theorem Cor_Nrange_ii {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ c₀ : ℝ}
    (hμ : (r : ℝ) + 1 - invExp s < μ) (hc₀ : 0 < c₀) :
    ∃ C₀ > 0, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ N : ℕ,
      c₀ * δ ^ (-1 / balDenom s p μ) ≤ (N : ℝ) →
      galerkinRadius α hα r s p μ N δ ≤ ENNReal.ofReal (C₀ * δ ^ optRate r s p μ) := by
  have ha_pos : 0 < accExp r s μ := (accExp_pos_iff r s μ).mpr hμ
  have hb_pos : 0 < balDenom s p μ := balDenom_pos hr s hp hμ
  have hexp_neg : -1 / balDenom s p μ < 0 := div_neg_of_neg_of_pos (by norm_num) hb_pos
  let a₁ : ℝ := min c₀ 1
  have ha₁ : 0 < a₁ := lt_min hc₀ zero_lt_one
  have ha₁_le_two : a₁ ≤ 2 := (min_le_right c₀ 1).trans (by norm_num)
  obtain ⟨_, _, c_ord, hc_ord, hord⟩ := Th_R_order (hα := hα) hα0 hr hs hp hμ
    (lt_add_of_pos_right _ zero_lt_one) zero_lt_one ha₁ ha₁_le_two
  obtain ⟨B₀, hB₀, hB_sup⟩ := wienerBallDerivSup_le_ofReal (hα := hα) hα0 hr hs hμ
  let delta_zero : ℝ := (a₁ / (r : ℝ)) ^ balDenom s p μ
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hdz_pos : 0 < delta_zero := by dsimp [delta_zero]; positivity
  let C₀ : ℝ := max c_ord (B₀ * delta_zero ^ (-optRate r s p μ))
  refine ⟨C₀, lt_of_lt_of_le hc_ord (le_max_left _ _), fun δ hδ0 hδ1 N hN_lo ↦ ?_⟩
  let x : ℝ := δ ^ (-1 / balDenom s p μ)
  have hx_gt_one : 1 < x := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hδ0 hδ1 hexp_neg
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt_one
  let n : ℕ := min N (Nat.ceil x)
  have hn_le_N : n ≤ N := min_le_left N (Nat.ceil x)
  have hn_lo : a₁ * x ≤ (n : ℝ) := by
    have h1 : a₁ * x ≤ (N : ℝ) :=
      (mul_le_mul_of_nonneg_right (min_le_left c₀ 1) hx_pos.le).trans hN_lo
    have h2 : a₁ * x ≤ (Nat.ceil x : ℝ) := by
      calc a₁ * x ≤ 1 * x := mul_le_mul_of_nonneg_right (min_le_right c₀ 1) hx_pos.le
        _ = x := one_mul x
        _ ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have hn_cast : (n : ℝ) = min (N : ℝ) (Nat.ceil x : ℝ) := by dsimp [n]; push_cast; rfl
    rw [hn_cast]
    exact le_min h1 h2
  have hn_hi : (n : ℝ) ≤ 2 * x := by
    have hceil_le : (Nat.ceil x : ℝ) ≤ 2 * x := by
      have hlt := Nat.ceil_lt_add_one hx_pos.le
      linarith
    exact (by exact_mod_cast min_le_right N (Nat.ceil x) : (n : ℝ) ≤ (Nat.ceil x : ℝ)).trans
      hceil_le
  by_cases hn_ge_r : r ≤ n
  · have hn1 : 1 ≤ n := hr.trans hn_ge_r
    have h_ord_n := (hord δ hδ0 hδ1 n hn1 hn_lo hn_hi).2.1
    exact (galerkinRadius_antitone_N α hα r s p μ hn_le_N δ).trans
      (h_ord_n.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ0.le _))))
  · have hn_lt_r : (n : ℝ) < r := by exact_mod_cast Nat.lt_of_not_ge hn_ge_r
    have hx_lt : x < (r : ℝ) / a₁ := by
      rw [lt_div_iff₀ ha₁, mul_comm]
      exact hn_lo.trans_lt hn_lt_r
    have hdz_le_δ : delta_zero ≤ δ := by
      have h1 : ((r : ℝ) / a₁) ^ (-balDenom s p μ) ≤ x ^ (-balDenom s p μ) :=
        Real.rpow_le_rpow_of_nonpos hx_pos hx_lt.le (by linarith)
      have hx_pow : x ^ (-balDenom s p μ) = δ := by
        dsimp [x]
        rw [← Real.rpow_mul hδ0.le,
          show -1 / balDenom s p μ * -balDenom s p μ = 1 by field_simp [hb_pos.ne'],
          Real.rpow_one]
      have hdz_eq : ((r : ℝ) / a₁) ^ (-balDenom s p μ) = delta_zero := by
        dsimp [delta_zero]
        rw [← inv_div a₁ (r : ℝ), Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          neg_neg]
      rwa [hdz_eq, hx_pow] at h1
    have h1_le : 1 ≤ delta_zero ^ (-optRate r s p μ) * δ ^ optRate r s p μ := by
      have hop_pos : 0 < optRate r s p μ := optRate_pos hr s hp hμ
      have hpow : delta_zero ^ optRate r s p μ ≤ δ ^ optRate r s p μ :=
        Real.rpow_le_rpow hdz_pos.le hdz_le_δ hop_pos.le
      calc (1 : ℝ) = delta_zero ^ (-optRate r s p μ) * delta_zero ^ optRate r s p μ := by
            rw [← Real.rpow_add hdz_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ delta_zero ^ (-optRate r s p μ) * δ ^ optRate r s p μ :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    refine (galerkinRadius_le_wienerBallDerivSup α hα r s p μ N δ).trans
      (hB_sup.trans (ENNReal.ofReal_le_ofReal ?_))
    calc B₀ = B₀ * 1 := (mul_one _).symm
      _ ≤ B₀ * (delta_zero ^ (-optRate r s p μ) * δ ^ optRate r s p μ) :=
          mul_le_mul_of_nonneg_left h1_le hB₀.le
      _ = (B₀ * delta_zero ^ (-optRate r s p μ)) * δ ^ optRate r s p μ := by ring
      _ ≤ C₀ * δ ^ optRate r s p μ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ0.le _)

/-! ### 4. Information Complexity `N_{\min}(\delta)` (`(\ref{Nmin})`, `Th_Nmin`) -/

/-- Information complexity `N_{\min}(\delta)` from `(\ref{Nmin})`: the smallest positive integer
`N ≥ 1` at which `R^r_{N,\delta}(W_s^\mu, \Psi_N, C, \ell_p) \le K \delta^{\mathrm{optRate}}`.
-/
@[expose] def infoComplexity (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ K δ : ℝ) : ℕ :=
  sInf {N : ℕ | 1 ≤ N ∧
    galerkinRadius α hα r s p μ N δ ≤ ENNReal.ofReal (K * δ ^ optRate r s p μ)}

/-- Definitional unfolding of `infoComplexity`. -/
theorem infoComplexity_def (α : ℝ) (hα : -1 < α) (r : ℕ) (s p : ℝ≥0∞) (μ K δ : ℝ) :
    infoComplexity α hα r s p μ K δ =
      sInf {N : ℕ | 1 ≤ N ∧
        galerkinRadius α hα r s p μ N δ ≤ ENNReal.ofReal (K * δ ^ optRate r s p μ)} := rfl

/-- **Theorem 4.7 (, `(\ref{optNp})`)**: for `0 ≤ α`, `1 ≤ r`, `1 ≤ s`, `1 ≤ p`,
and `μ > r + 1 - 1 / s`, let `C₀ > 0` be the constant of Corollary 4.6 (ii) with `c₀ = 1`, and
suppose `K ≥ C₀`. Then for every `0 < δ < 1`, the threshold set defining `N_{\min}(\delta)` is
nonempty, `N_{\min}(\delta)` attains the target accuracy
`K \delta^{(\mu+1/s-1-r)/(\mu+1/s-1/p)}`,
`N_{\min}(\delta) \asymp \delta^{-1 / (\mu + 1/s - 1/p)}`, and
`R^r_{N_{\min},\delta}(W_s^\mu, \Psi_{N_{\min}}, C, \ell_p)`
`\asymp \delta^{(\mu+1/s-1-r)/(\mu+1/s-1/p)}`. -/
theorem Th_Nmin {α : ℝ} {hα : -1 < α} (hα0 : 0 ≤ α) {r : ℕ} (hr : 1 ≤ r)
    {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ} (hμ : (r : ℝ) + 1 - invExp s < μ) :
    ∃ C₀ > 0, ∀ K : ℝ, C₀ ≤ K →
      ∃ c_lo > 0, ∃ c_hi > 0, ∃ c_err > 0,
        ∀ δ : ℝ, 0 < δ → δ < 1 →
          let S : Set ℕ := {N : ℕ | 1 ≤ N ∧
            galerkinRadius α hα r s p μ N δ ≤ ENNReal.ofReal (K * δ ^ optRate r s p μ)}
          S.Nonempty ∧
            1 ≤ infoComplexity α hα r s p μ K δ ∧
            galerkinRadius α hα r s p μ (infoComplexity α hα r s p μ K δ) δ ≤
              ENNReal.ofReal (K * δ ^ optRate r s p μ) ∧
            c_lo * δ ^ (-1 / balDenom s p μ) ≤ (infoComplexity α hα r s p μ K δ : ℝ) ∧
            (infoComplexity α hα r s p μ K δ : ℝ) ≤ c_hi * δ ^ (-1 / balDenom s p μ) ∧
            ENNReal.ofReal (c_err * δ ^ optRate r s p μ) ≤
              galerkinRadius α hα r s p μ (infoComplexity α hα r s p μ K δ) δ := by
  have hb_pos : 0 < balDenom s p μ := balDenom_pos hr s hp hμ
  have hexp_neg : -1 / balDenom s p μ < 0 := div_neg_of_neg_of_pos (by norm_num) hb_pos
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := Cor_Nrange_ii (hα := hα) hα0 hr hs hp hμ zero_lt_one
  obtain ⟨c_err, hc_err, hlow_R⟩ := Th_low_R (hα := hα) hα0 hr hs hp hμ
  refine ⟨C₀, hC₀, fun K hCK ↦ ?_⟩
  have hK : 0 < K := hC₀.trans_le hCK
  obtain ⟨eps, heps, h_eps⟩ := Cor_Nrange_i (hα := hα) hα0 hr hs hp hμ
    (A := 2 * K) (by positivity)
  refine ⟨eps, heps, 2, by norm_num, c_err, hc_err, fun δ hδ0 hδ1 ↦ ?_⟩
  dsimp only
  let S : Set ℕ := {N : ℕ | 1 ≤ N ∧
    galerkinRadius α hα r s p μ N δ ≤ ENNReal.ofReal (K * δ ^ optRate r s p μ)}
  let x : ℝ := δ ^ (-1 / balDenom s p μ)
  have hx_gt_one : 1 < x := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hδ0 hδ1 hexp_neg
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt_one
  let N_hi : ℕ := Nat.ceil x
  have hN_hi_ge1 : 1 ≤ N_hi := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
  have hN_hi_mem : N_hi ∈ S := by
    refine ⟨hN_hi_ge1, ?_⟩
    have h1 : 1 * δ ^ (-1 / balDenom s p μ) ≤ (N_hi : ℝ) := by
      rw [one_mul]; exact Nat.le_ceil x
    refine (hC₀_bd δ hδ0 hδ1 N_hi h1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right hCK (Real.rpow_nonneg hδ0.le _)
  have hS_ne : S.Nonempty := ⟨N_hi, hN_hi_mem⟩
  have hNmin_mem : infoComplexity α hα r s p μ K δ ∈ S := by
    rw [infoComplexity_def]
    exact Nat.sInf_mem hS_ne
  have hNmin_le_N_hi : infoComplexity α hα r s p μ K δ ≤ N_hi := by
    rw [infoComplexity_def]
    exact Nat.sInf_le hN_hi_mem
  have hNmin_gt_eps : eps * x < (infoComplexity α hα r s p μ K δ : ℝ) := by
    by_contra hle
    push Not at hle
    have hrad_ge := h_eps δ hδ0 hδ1 (infoComplexity α hα r s p μ K δ) hNmin_mem.1 hle
    have hrad_le := hNmin_mem.2
    have h2K_le_K : ENNReal.ofReal ((2 * K) * δ ^ optRate r s p μ) ≤
        ENNReal.ofReal (K * δ ^ optRate r s p μ) := hrad_ge.trans hrad_le
    have hden_pos : 0 < δ ^ optRate r s p μ := Real.rpow_pos_of_pos hδ0 _
    have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le hden_pos.le)).mp h2K_le_K
    nlinarith
  refine ⟨hS_ne, hNmin_mem.1, hNmin_mem.2, hNmin_gt_eps.le, ?_, ?_⟩
  · have hceil_le : (N_hi : ℝ) ≤ 2 * x := by
      have hlt := Nat.ceil_lt_add_one hx_pos.le
      linarith
    exact (by exact_mod_cast hNmin_le_N_hi :
      (infoComplexity α hα r s p μ K δ : ℝ) ≤ (N_hi : ℝ)).trans hceil_le
  · exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc_err.le)).trans
      (hlow_R δ hδ0 hδ1 (infoComplexity α hα r s p μ K δ) hNmin_mem.1)

end Papers.arxiv_2609_23833
