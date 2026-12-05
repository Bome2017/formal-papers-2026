module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Depen Morwani, Alexandru Meterez, Pranav
   Nair, Sham Kakade, "Compute Efficiency and Serial Runtime Tradeoffs for Stochastic Momentum
   Methods", arXiv:2606.19179 (v1), https://arxiv.org/abs/2606.19179. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19179.HeavyBallOperators
public import Papers.arxiv_2606_19179.SpectralSetup

/-!
# Heavy Ball Compute Efficiency Lower Bounds and Power-Law Regimes

This module proves the stochastic Heavy Ball (HB) stability step-size cap, the per-parameter
spectral-gap upper bound, the compute-efficiency lower bound on the optimal covariance spectral
radius, the critical batch size crossover characterization, strict contractivity at small step
sizes, and the power-law spectral specialization from `arXiv:2606.19179v1`, under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2606.19179».lem_step_cap`, `Papers.«arxiv-2606.19179».lem_step_cap_exact`:
  stability step-size cap for `hbStochOp` and `hbStochOpExact`.
- `Papers.«arxiv-2606.19179».lem_gap_etabeta`, `Papers.«arxiv-2606.19179».lem_gap_etabeta_exact`:
  spectral-gap bound `1 - s(H, η, β, B) ≤ min (4 η λ_min) (1 - β)`.
- `Papers.«arxiv-2606.19179».hbCritBatch`, `Papers.«arxiv-2606.19179».hbCritBatch_le_iff`,
  `Papers.«arxiv-2606.19179».hbCritBatch_crossover`: critical batch size `H.trace * √κ / λ_max`
  and regime transition equivalence.
- `Papers.«arxiv-2606.19179».thm_ce`, `Papers.«arxiv-2606.19179».thm_hb_lower_bound`,
  `Papers.«arxiv-2606.19179».thm_hb_lower_bound_exact`: compute-efficiency lower bounds on
  `hbOptimalSpectralRadius` and `hbOptimalSpectralRadiusExact`.
- `Papers.«arxiv-2606.19179».hbCritBatch_powerLaw_bounds`,
  `Papers.«arxiv-2606.19179».cor_hb_power_law`,
  `Papers.«arxiv-2606.19179».cor_hb_power_law_exact`: power-law spectrum lower bounds and
  critical batch scaling `B_HB^crit ≍ d^{a/2}`.
- `Papers.«arxiv-2606.19179».hbSpectralRadiusExact_lt_one_of_small_eta`,
  `Papers.«arxiv-2606.19179».hbOptimalSpectralRadius_lt_one`: strict stability witness confirming
  non-vacuity of the stability hypotheses for every positive-definite `H` and `B > 0`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2606.19179v1`):
- Section 4.1 (`\label{thm:hb_lower_bound}`, lines 484–499; `\label{cor:hb_power_law}`,
  lines 502–517).
- Appendix A.4 & A.6 (`\label{thm:ce}`, lines 909–922 & 1334–1398; `\label{lem:step-cap}`,
  lines 1136–1215; `\label{lem:gap-etabeta}`, lines 1217–1330; power-law corollary proof,
  lines 1400–1457).

## Formalization notes

All lower bounds hold identically for both `hbStochOp` and `hbStochOpExact`, as documented in
`HeavyBallOperators.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_19179

open scoped Matrix MatrixOrder BigOperators

variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}

/-! ### Stability step-size cap -/

/-- Stability step-size cap for stochastic Heavy Ball: if `hbSpectralRadius H hH.1 η β B ≤ 1`
with `0 < B`, `0 ≤ β < 1`, and `0 < η`, then
`η ≤ min (2 * B / H.trace) (2 * (1 + β) / ((1 - β) * eigMax hH.1))`. -/
theorem lem_step_cap [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B)
    {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hstab : hbSpectralRadius H hH.1 η β B ≤ 1) :
    η ≤ min (2 * (B : ℝ) / H.trace) (2 * (1 + β) / ((1 - β) * eigMax hH.1)) := by
  have hstab' : gelfandRadius (hbStochOp hH.1 η β B) ≤ 1 := by rwa [← hbSpectralRadius_def]
  have hη_det := hb_det_strict_of_stoch_stable hH hB hβ0 hβ1 hη hstab'
  refine le_min ?_ hη_det.le
  set lam := sortedEigenvalues hH.1
  have hF1 := hb_secular_le_one_of_stable hH hB hβ0 hβ1 hη hstab'
  rw [hbSecularFn_one_eq B hη.ne' hβ1.ne (fun i ↦ (pos_sortedEigenvalues hH i).ne')] at hF1
  have hmul_max : η * ((1 - β) * eigMax hH.1) < 2 * (1 + β) :=
    (lt_div_iff₀ (mul_pos (by linarith) (eigMax_pos hH))).mp hη_det
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have h1β_pos : 0 < 1 + β := by linarith
  have hsum_ge : ∑ i : Fin d, lam i / (2 * (1 + β)) ≤
      ∑ i : Fin d, lam i / (2 * (1 + β) - η * (1 - β) * lam i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hli_pos : 0 < lam i := pos_sortedEigenvalues hH i
    have hli_le : η * (1 - β) * lam i ≤ η * (1 - β) * eigMax hH.1 :=
      mul_le_mul_of_nonneg_left (sortedEigenvalues_le_eigMax hH.1 i)
        (mul_pos hη (by linarith)).le
    have hsub_pos : 0 < η * (1 - β) * lam i := mul_pos (mul_pos hη (by linarith)) hli_pos
    exact div_le_div_of_nonneg_left hli_pos.le (by linarith) (by linarith)
  have htrace_bound : η * H.trace / (2 * (B : ℝ)) ≤ 1 := calc
    η * H.trace / (2 * (B : ℝ))
        = (η * (1 + β) / (B : ℝ)) * (H.trace / (2 * (1 + β))) := by
          field_simp [hB_pos.ne', h1β_pos.ne']
    _ = (η * (1 + β) / (B : ℝ)) * ∑ i : Fin d, lam i / (2 * (1 + β)) := by
          rw [← Finset.sum_div, sum_sortedEigenvalues_eq_trace hH.1]
    _ ≤ (η * (1 + β) / (B : ℝ)) * ∑ i : Fin d, lam i / (2 * (1 + β) - η * (1 - β) * lam i) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    _ ≤ 1 := hF1
  exact (le_div_iff₀ (trace_pos_of_posDef hH)).mpr
    ((div_le_one (by positivity : 0 < 2 * (B : ℝ))).mp htrace_bound)

/-- Stability step-size cap for the exact fourth-moment Heavy Ball covariance operator
`hbStochOpExact`. -/
theorem lem_step_cap_exact [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B)
    {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hstab : gelfandRadius (hbStochOpExact hH.1 η β B) ≤ 1) :
    η ≤ min (2 * (B : ℝ) / H.trace) (2 * (1 + β) / ((1 - β) * eigMax hH.1)) :=
  lem_step_cap hH hB hβ0 hβ1 hη
    (hbSpectralRadius_def H hH.1 η β B ▸
      (hb_stochOp_le_exact_radius hH.posSemidef η β B).trans hstab)

/-! ### Spectral-gap bound in terms of step size and momentum -/

private lemma norm_le_gelfandRadius_of_charpoly_isRoot {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (A : Matrix n n ℝ) {z : ℂ} (hz : (A.map Complex.ofReal).charpoly.IsRoot z) :
    ‖z‖ ≤ gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) :=
  le_of_forall_pos_lt_add fun ε hε ↦
    have hrε : 0 < gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) A) + ε :=
      add_pos_of_nonneg_of_pos (gelfandRadius_nonneg _) hε
    (gelfandRadius_toEuclideanCLM_lt_iff_charpoly A hrε).mp (lt_add_of_pos_right _ hε) z hz

private lemma hbBlock_root_norm_le (lam η β : ℝ) {z : ℂ}
    (hz : z ^ 2 - ((1 + β - η * (1 - β) * lam : ℝ) : ℂ) * z + (β : ℂ) = 0) :
    ‖z‖ ≤ gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbBlock lam η β)) :=
  norm_le_gelfandRadius_of_charpoly_isRoot (hbBlock lam η β)
    ((hbBlock_charpoly_isRoot_iff lam η β z).mpr (by push_cast at hz ⊢; linear_combination hz))

private lemma beta_le_gelfandRadius_hbBlock_sq (lam η : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) :
    β ≤ gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbBlock lam η β)) ^ 2 := by
  set a := 1 + β - η * (1 - β) * lam with ha_def
  set r := gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbBlock lam η β))
  have hr_nn : 0 ≤ r := gelfandRadius_nonneg _
  by_cases hdisc : a ^ 2 ≤ 4 * β
  · let w : ℝ := Real.sqrt (4 * β - a ^ 2)
    have hw_sq : w ^ 2 = 4 * β - a ^ 2 := Real.sq_sqrt (by linarith)
    let z : ℂ := ((a / 2 : ℝ) : ℂ) + ((w / 2 : ℝ) : ℂ) * Complex.I
    have hz_root : z ^ 2 - (a : ℂ) * z + (β : ℂ) = 0 := by
      apply Complex.ext <;> simp [z, pow_two] <;> ring_nf; rw [hw_sq]; ring
    have hz_le : ‖z‖ ≤ r := hbBlock_root_norm_le lam η β (ha_def ▸ hz_root)
    have hz_sq : ‖z‖ ^ 2 = β := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring_nf; rw [hw_sq]; ring
    nlinarith [norm_nonneg z]
  · push Not at hdisc
    let w : ℝ := Real.sqrt (a ^ 2 - 4 * β)
    have hw_sq : w ^ 2 = a ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
    let z₁ : ℝ := (a + w) / 2; let z₂ : ℝ := (a - w) / 2
    have hz₁_le : |z₁| ≤ r := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        hbBlock_root_norm_le lam η β (z := (z₁ : ℂ))
          (by rw [← ha_def]; norm_cast; dsimp [z₁]; ring_nf; rw [hw_sq]; ring)
    have hz₂_le : |z₂| ≤ r := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        hbBlock_root_norm_le lam η β (z := (z₂ : ℂ))
          (by rw [← ha_def]; norm_cast; dsimp [z₂]; ring_nf; rw [hw_sq]; ring)
    have hprod : z₁ * z₂ = β := by dsimp [z₁, z₂]; ring_nf; rw [hw_sq]; ring
    rw [show β = |z₁| * |z₂| by rw [← abs_mul, hprod, abs_of_nonneg hβ0]]
    nlinarith [abs_nonneg z₁, abs_nonneg z₂]

/-- Per-parameter spectral-gap upper bound for stochastic Heavy Ball: whenever
`hbSpectralRadius H hH.1 η β B ≤ 1` with `0 < B`, `0 ≤ β < 1`, and `0 < η`,
`1 - hbSpectralRadius H hH.1 η β B ≤ min (4 * η * eigMin hH.1) (1 - β)`. -/
theorem lem_gap_etabeta [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B)
    {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hstab : hbSpectralRadius H hH.1 η β B ≤ 1) :
    1 - hbSpectralRadius H hH.1 η β B ≤ min (4 * η * eigMin hH.1) (1 - β) := by
  have hstab' : gelfandRadius (hbStochOp hH.1 η β B) ≤ 1 := by rwa [← hbSpectralRadius_def]
  have hall_lt := (lem_HB_det_band hH hβ0 hη).mpr
    ⟨hβ1, hb_det_strict_of_stoch_stable hH hB hβ0 hβ1 hη hstab'⟩
  let iMin : Fin d := ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne d)) one_pos⟩
  have hiMin : sortedEigenvalues hH.1 iMin = eigMin hH.1 := (eigMin_def hH.1).symm
  set μ := eigMin hH.1 with hμ_def
  have hμ_pos : 0 < μ := eigMin_pos hH
  set r := gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbBlock μ η β))
  have hr_nn : 0 ≤ r := gelfandRadius_nonneg _
  have hr_sq_le : r ^ 2 ≤ hbSpectralRadius H hH.1 η β B := by
    let f : Fin d → ℝ := fun i ↦
      gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbBlock (sortedEigenvalues hH.1 i) η β))
    have hfi : f iMin = r :=
      congrArg (fun x ↦ gelfandRadius (Matrix.toEuclideanCLM (𝕜 := ℝ) (hbBlock x η β))) hiMin
    have hr_le_sup : r ≤ Finset.univ.sup' Finset.univ_nonempty f :=
      hfi ▸ Finset.le_sup' f (Finset.mem_univ iMin)
    have hsq_det : r ^ 2 ≤ gelfandRadius (hbDetSymmOp H η β) := by
      rw [(gelfandRadius_hbDetSymmOp_eq hH.1 η β).2]; exact pow_le_pow_left₀ hr_nn hr_le_sup 2
    rw [hbSpectralRadius_def]; exact hsq_det.trans (hb_det_upper_bound hH.posSemidef η β B)
  have hβ_le_r2 : β ≤ r ^ 2 := beta_le_gelfandRadius_hbBlock_sq μ η hβ0
  refine le_min ?_ (by linarith)
  set a := 1 + β - η * (1 - β) * μ with ha_def
  set sb := Real.sqrt β
  have hsb_nn : 0 ≤ sb := Real.sqrt_nonneg β
  have hsb_sq : sb ^ 2 = β := Real.sq_sqrt hβ0
  have hsb_lt1 : sb < 1 := by nlinarith
  have h1sb_pos : 0 < 1 - sb := by linarith
  have h1β_fac : 1 - β = (1 - sb) * (1 + sb) := by rw [← hsb_sq]; ring
  by_cases ha0 : a ≤ 0
  · have h1_le : 1 + β ≤ η * (1 - β) * μ := by linarith [ha_def]
    have hημ : 1 ≤ η * μ := by nlinarith
    linarith [sq_nonneg r]
  · push Not at ha0
    by_cases hdisc : a ^ 2 < 4 * β
    · have ha_lt : a < 2 * sb := by nlinarith
      have hsq_lt : (1 - sb) ^ 2 < η * (1 - β) * μ := by
        have hid : (1 - sb) ^ 2 = 1 + β - 2 * sb := by rw [← hsb_sq]; ring
        linarith [ha_def]
      rw [h1β_fac] at hsq_lt
      have hsub_lt : 1 - sb < η * (1 + sb) * μ := by nlinarith
      have h1β_le : 1 - β ≤ 4 * η * μ := calc
        1 - β = (1 - sb) * (1 + sb) := h1β_fac
        _ ≤ (η * (1 + sb) * μ) * (1 + sb) := mul_le_mul_of_nonneg_right hsub_lt.le (by linarith)
        _ = (1 + sb) ^ 2 * (η * μ) := by ring
        _ ≤ 4 * η * μ := by nlinarith [mul_pos hη hμ_pos]
      linarith
    · push Not at hdisc
      let w : ℝ := Real.sqrt (a ^ 2 - 4 * β)
      have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
      have hw_sq : w ^ 2 = a ^ 2 - 4 * β := Real.sq_sqrt (by linarith)
      let zPlus : ℝ := (a + w) / 2; let zMinus : ℝ := (a - w) / 2
      have hzPlus_nn : 0 ≤ zPlus := by dsimp [zPlus]; linarith
      have hzPlus_le_r : zPlus ≤ r := by
        simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hzPlus_nn] using
          hbBlock_root_norm_le μ η β (z := (zPlus : ℂ))
            (by rw [← ha_def]; norm_cast; dsimp [zPlus]; ring_nf; rw [hw_sq]; ring)
      have hzPlus_lt1 : zPlus < 1 := by
        have hlt := hall_lt iMin (zPlus : ℂ) (by
          rw [hiMin, hbBlock_charpoly_isRoot_iff, ← ha_def]
          norm_cast; dsimp [zPlus]; ring_nf; rw [hw_sq]; ring)
        rw [Complex.norm_real, Real.norm_eq_abs] at hlt; exact (abs_lt.mp hlt).2
      have hzMinus_lt1 : zMinus < 1 := by
        have hlt := hall_lt iMin (zMinus : ℂ) (by
          rw [hiMin, hbBlock_charpoly_isRoot_iff, ← ha_def]
          norm_cast; dsimp [zMinus]; ring_nf; rw [hw_sq]; ring)
        rw [Complex.norm_real, Real.norm_eq_abs] at hlt; exact (abs_lt.mp hlt).2
      have hprod : zPlus * zMinus = β := by dsimp [zPlus, zMinus]; ring_nf; rw [hw_sq]; ring
      have hsum : zPlus + zMinus = a := by dsimp [zPlus, zMinus]; ring
      have hz_ord : zMinus ≤ zPlus := by dsimp [zPlus, zMinus]; linarith
      have hzMinus_le_sb : zMinus ≤ sb := by by_contra hgt; push Not at hgt; nlinarith
      have hfac : (1 - zPlus) * (1 - zMinus) = η * (1 - β) * μ := by
        calc (1 - zPlus) * (1 - zMinus) = 1 - (zPlus + zMinus) + zPlus * zMinus := by ring
          _ = η * (1 - β) * μ := by rw [hsum, hprod, ha_def]; ring
      have h1zMinus_pos : 0 < 1 - zMinus := by linarith
      have h1zPlus_le : 1 - zPlus ≤ 2 * η * μ := calc
        1 - zPlus = η * (1 - β) * μ / (1 - zMinus) := by
            rw [eq_div_iff h1zMinus_pos.ne']; exact hfac
        _ ≤ η * (1 - β) * μ / (1 - sb) :=
            div_le_div_of_nonneg_left (by positivity) h1sb_pos (by linarith)
        _ = η * (1 + sb) * μ := by rw [h1β_fac]; field_simp [h1sb_pos.ne']
        _ ≤ 2 * η * μ := by nlinarith [mul_pos hη hμ_pos]
      have hz_sq_le : zPlus ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hzPlus_nn hzPlus_le_r 2
      nlinarith

/-- Per-parameter spectral-gap upper bound for the exact fourth-moment Heavy Ball covariance
operator `hbStochOpExact`. -/
theorem lem_gap_etabeta_exact [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B)
    {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη : 0 < η)
    (hstab : gelfandRadius (hbStochOpExact hH.1 η β B) ≤ 1) :
    1 - gelfandRadius (hbStochOpExact hH.1 η β B) ≤ min (4 * η * eigMin hH.1) (1 - β) := by
  have hle : hbSpectralRadius H hH.1 η β B ≤ gelfandRadius (hbStochOpExact hH.1 η β B) := by
    rw [hbSpectralRadius_def]; exact hb_stochOp_le_exact_radius hH.posSemidef η β B
  exact (sub_le_sub_left hle 1).trans (lem_gap_etabeta hH hB hβ0 hβ1 hη (hle.trans hstab))

/-! ### Critical batch size and compute-efficiency lower bound -/

/-- Critical batch size `B_HB^crit = H.trace * √κ / λ_max` at which the stochastic Heavy Ball
compute-efficiency lower bound transitions from the linear-scaling SGD regime to the
accelerated momentum saturation regime. -/
noncomputable def hbCritBatch [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ)
    (hH : H.IsHermitian) : ℝ :=
  H.trace * Real.sqrt (condNum hH) / eigMax hH

theorem hbCritBatch_def [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) :
    hbCritBatch H hH = H.trace * Real.sqrt (condNum hH) / eigMax hH := by
  rfl

/-- For positive-definite `H`, `hbCritBatch H hH.1` is strictly positive. -/
theorem hbCritBatch_pos [NeZero d] (hH : H.PosDef) : 0 < hbCritBatch H hH.1 := by
  rw [hbCritBatch_def, condNum_def]
  exact div_pos (mul_pos (trace_pos_of_posDef hH)
    (Real.sqrt_pos_of_pos (div_pos (eigMax_pos hH) (eigMin_pos hH)))) (eigMax_pos hH)

/-- Algebraic identity rewriting `hbCritBatch` as `H.trace * √(λ_min / λ_max) / λ_min`. -/
theorem hbCritBatch_eq_trace_mul_sqrt_div_eigMin [NeZero d] (hH : H.PosDef) :
    hbCritBatch H hH.1 = H.trace * Real.sqrt (eigMin hH.1 / eigMax hH.1) / eigMin hH.1 := by
  rw [hbCritBatch_def, condNum_def]
  set L := eigMax hH.1; set μ := eigMin hH.1
  have hL : 0 < L := eigMax_pos hH; have hμ : 0 < μ := eigMin_pos hH
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos_of_pos hL
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos_of_pos hμ
  rw [Real.sqrt_div hL.le, Real.sqrt_div hμ.le, div_eq_div_iff hL.ne' hμ.ne']
  calc H.trace * (Real.sqrt L / Real.sqrt μ) * μ
      = H.trace * (Real.sqrt L / Real.sqrt μ) * (Real.sqrt μ * Real.sqrt μ) := by
          rw [Real.mul_self_sqrt hμ.le]
    _ = H.trace * Real.sqrt L * Real.sqrt μ := by field_simp [hsμ.ne']
    _ = H.trace * (Real.sqrt μ / Real.sqrt L) * (Real.sqrt L * Real.sqrt L) := by
          field_simp [hsL.ne']
    _ = H.trace * (Real.sqrt μ / Real.sqrt L) * L := by rw [Real.mul_self_sqrt hL.le]

/-- Regime inequality characterization of `hbCritBatch`: the minibatch SGD term is at most the
accelerated momentum term if and only if `(B : ℝ) ≤ hbCritBatch H hH.1`. -/
theorem hbCritBatch_le_iff [NeZero d] (hH : H.PosDef) (B : ℕ) :
    (B : ℝ) * eigMin hH.1 / H.trace ≤ Real.sqrt (eigMin hH.1 / eigMax hH.1) ↔
      (B : ℝ) ≤ hbCritBatch H hH.1 := by
  rw [hbCritBatch_eq_trace_mul_sqrt_div_eigMin hH, div_le_iff₀ (trace_pos_of_posDef hH),
    le_div_iff₀ (eigMin_pos hH), mul_comm H.trace _]

/-- Crossover batch-size characterization: the two terms inside the Heavy Ball spectral-gap
bound coincide if and only if `(B : ℝ) = hbCritBatch H hH.1`. -/
theorem hbCritBatch_crossover [NeZero d] (hH : H.PosDef) (B : ℕ) :
    (B : ℝ) * eigMin hH.1 / H.trace = Real.sqrt (eigMin hH.1 / eigMax hH.1) ↔
      (B : ℝ) = hbCritBatch H hH.1 := by
  rw [hbCritBatch_eq_trace_mul_sqrt_div_eigMin hH, div_eq_iff (trace_pos_of_posDef hH).ne',
    eq_div_iff (eigMin_pos hH).ne', mul_comm H.trace _]

/-- Sharp optimal spectral-gap upper bound for stochastic Heavy Ball over all `η > 0` and
`β ∈ [0, 1)`:
`1 - hbOptimalSpectralRadius H hH.1 B ≤ min (8 * B * λ_min / H.trace) (4 * √(λ_min / λ_max))`. -/
theorem thm_ce [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B) :
    1 - hbOptimalSpectralRadius H hH.1 B ≤
      min (8 * (B : ℝ) * eigMin hH.1 / H.trace)
        (4 * Real.sqrt (eigMin hH.1 / eigMax hH.1)) := by
  set M := min (8 * (B : ℝ) * eigMin hH.1 / H.trace) (4 * Real.sqrt (eigMin hH.1 / eigMax hH.1))
  have hL : 0 < eigMax hH.1 := eigMax_pos hH
  have hμ : 0 < eigMin hH.1 := eigMin_pos hH
  have htr : 0 < H.trace := trace_pos_of_posDef hH
  have hM_nn : 0 ≤ M := le_min (by positivity) (by positivity)
  suffices h : 1 - M ≤ hbOptimalSpectralRadius H hH.1 B by linarith
  refine le_hbOptimalSpectralRadius H hH.1 B fun η hη β hβ ↦ ?_
  rcases le_or_gt (hbSpectralRadius H hH.1 η β B) 1 with hstab | hunstab
  · have hcap := lem_step_cap hH hB hβ.1 hβ.2 hη hstab
    have hgap := lem_gap_etabeta hH hB hβ.1 hβ.2 hη hstab
    have hη_tr : 4 * η * eigMin hH.1 ≤ 8 * (B : ℝ) * eigMin hH.1 / H.trace := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcap.trans (min_le_left _ _))
          (by norm_num : (0 : ℝ) ≤ 4)) hμ.le
      linarith [show 4 * (2 * (B : ℝ) / H.trace) * eigMin hH.1 =
        8 * (B : ℝ) * eigMin hH.1 / H.trace by ring]
    have hη_det : 4 * η * eigMin hH.1 ≤ 8 * (1 + β) * eigMin hH.1 / ((1 - β) * eigMax hH.1) := by
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hcap.trans (min_le_right _ _)) (by norm_num : (0 : ℝ) ≤ 4))
        hμ.le
      linarith [show 4 * (2 * (1 + β) / ((1 - β) * eigMax hH.1)) * eigMin hH.1 =
        8 * (1 + β) * eigMin hH.1 / ((1 - β) * eigMax hH.1) by ring]
    have hgap_tr := hgap.trans ((min_le_left _ _).trans hη_tr)
    have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
    have h1β_ne : 1 - β ≠ 0 := h1β_pos.ne'
    set u := 8 * (1 + β) * eigMin hH.1 / ((1 - β) * eigMax hH.1); set v := 1 - β
    have hu_nn : 0 ≤ u := by have := hβ.1; dsimp [u]; positivity
    have hv_nn : 0 ≤ v := h1β_pos.le
    have huv : u * v ≤ (4 * Real.sqrt (eigMin hH.1 / eigMax hH.1)) ^ 2 := by
      have hprod : u * v = 8 * (1 + β) * (eigMin hH.1 / eigMax hH.1) := by
        dsimp [u, v] at h1β_ne ⊢; field_simp [h1β_ne, hL.ne']
      rw [hprod, mul_pow, Real.sq_sqrt (div_nonneg hμ.le hL.le)]
      nlinarith [hβ.2, div_nonneg hμ.le hL.le]
    have hmin_uv : min u v ≤ 4 * Real.sqrt (eigMin hH.1 / eigMax hH.1) := by
      refine (sq_le_sq₀ (le_min hu_nn hv_nn) (by positivity)).mp ?_
      exact (show (min u v) ^ 2 ≤ u * v by
        rw [sq]; exact mul_le_mul (min_le_left u v) (min_le_right u v)
          (le_min hu_nn hv_nn) hu_nn).trans huv
    have hgap_acc := (hgap.trans (min_le_min_right (1 - β) hη_det)).trans hmin_uv
    linarith [le_min hgap_tr hgap_acc]
  · linarith

/-- Compute-efficiency lower bound on the optimal Heavy Ball covariance spectral radius:
`1 - 8 * min (B * λ_min / H.trace) (√(λ_min / λ_max)) ≤ hbOptimalSpectralRadius H hH.1 B`. -/
theorem thm_hb_lower_bound [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B) :
    1 - 8 * min ((B : ℝ) * eigMin hH.1 / H.trace) (Real.sqrt (eigMin hH.1 / eigMax hH.1)) ≤
      hbOptimalSpectralRadius H hH.1 B := by
  have hce := thm_ce hH hB
  have hsqrt_nn : 0 ≤ Real.sqrt (eigMin hH.1 / eigMax hH.1) := Real.sqrt_nonneg _
  have hle : min (8 * (B : ℝ) * eigMin hH.1 / H.trace)
      (4 * Real.sqrt (eigMin hH.1 / eigMax hH.1)) ≤
      8 * min ((B : ℝ) * eigMin hH.1 / H.trace) (Real.sqrt (eigMin hH.1 / eigMax hH.1)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 8)]
    exact min_le_min (by ring_nf; exact le_rfl) (by linarith)
  linarith

/-- Compute-efficiency lower bound on the optimal exact fourth-moment Heavy Ball covariance
spectral radius `hbOptimalSpectralRadiusExact`. -/
theorem thm_hb_lower_bound_exact [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B) :
    1 - 8 * min ((B : ℝ) * eigMin hH.1 / H.trace) (Real.sqrt (eigMin hH.1 / eigMax hH.1)) ≤
      hbOptimalSpectralRadiusExact H hH.1 B :=
  (thm_hb_lower_bound hH hB).trans (hbOptimalSpectralRadius_le_exact hH.posSemidef B)

/-! ### Power-law spectrum specialization -/

/-- Two-sided critical batch-size scaling `B_HB^crit ≍ d^{a/2}` under a power-law spectrum
`IsPowerLawSpectrum H a c₁ c₂`. -/
theorem hbCritBatch_powerLaw_bounds [NeZero d] {a c₁ c₂ : ℝ}
    (hpow : IsPowerLawSpectrum H a c₁ c₂) :
    (c₁ / c₂) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (a / 2) ≤ hbCritBatch H hpow.posDef.1 ∧
      hbCritBatch H hpow.posDef.1 ≤
        (c₂ / c₁) ^ (3 / 2 : ℝ) * (a / (a - 1)) * (d : ℝ) ^ (a / 2) := by
  obtain ⟨⟨hmax_lo, hmax_hi⟩, ⟨hmin_lo, hmin_hi⟩, ⟨htr_lo, htr_hi⟩⟩ :=
    powerLaw_spectrum_bounds hpow
  have hc₁ : 0 < c₁ := hpow.c₁_pos; have hc₂ : 0 < c₂ := hc₁.trans_le hpow.c₁_le_c₂
  have ha0 : 0 < a := zero_lt_one.trans hpow.one_lt_a
  have ha1 : 0 < a - 1 := sub_pos.mpr hpow.one_lt_a
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_neg : (d : ℝ) ^ (-a) = ((d : ℝ) ^ a)⁻¹ := Real.rpow_neg hd_pos.le a
  have hda_pos : 0 < (d : ℝ) ^ a := Real.rpow_pos_of_pos hd_pos a
  have hdna_pos : 0 < (d : ℝ) ^ (-a) := Real.rpow_pos_of_pos hd_pos (-a)
  have hL_pos : 0 < eigMax hpow.posDef.1 := eigMax_pos hpow.posDef
  have hμ_pos : 0 < eigMin hpow.posDef.1 := eigMin_pos hpow.posDef
  have htr_pos : 0 < H.trace := trace_pos_of_posDef hpow.posDef
  have hsqrt_d : Real.sqrt ((d : ℝ) ^ a) = (d : ℝ) ^ (a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]; congr 1; ring
  rw [hbCritBatch_def, condNum_def]; constructor
  · have hcond_lo : (c₁ / c₂) * (d : ℝ) ^ a ≤ eigMax hpow.posDef.1 / eigMin hpow.posDef.1 := by
      rw [show (c₁ / c₂) * (d : ℝ) ^ a = c₁ / (c₂ * (d : ℝ) ^ (-a)) by
        rw [hd_neg]; field_simp [hc₂.ne', hda_pos.ne']]
      exact div_le_div₀ hL_pos.le hmax_lo hμ_pos hmin_hi
    have hsqrt_lo : (c₁ / c₂) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (a / 2) ≤
        Real.sqrt (eigMax hpow.posDef.1 / eigMin hpow.posDef.1) := by
      rw [← hsqrt_d, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (div_nonneg hc₁.le hc₂.le)]
      exact Real.sqrt_le_sqrt hcond_lo
    have h12 : (c₁ / c₂) * (c₁ / c₂) ^ (1 / 2 : ℝ) = (c₁ / c₂) ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (c₁ / c₂)]
      rw [← Real.rpow_add (div_pos hc₁ hc₂)]; norm_num
    calc (c₁ / c₂) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (a / 2)
        = c₁ * ((c₁ / c₂) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (a / 2)) / c₂ := by rw [← h12]; ring
      _ ≤ H.trace * Real.sqrt (eigMax hpow.posDef.1 / eigMin hpow.posDef.1) /
            eigMax hpow.posDef.1 :=
          div_le_div₀ (mul_nonneg htr_pos.le (Real.sqrt_nonneg _))
            (mul_le_mul htr_lo hsqrt_lo (by positivity) htr_pos.le) hL_pos hmax_hi
  · have hcond_hi : eigMax hpow.posDef.1 / eigMin hpow.posDef.1 ≤ (c₂ / c₁) * (d : ℝ) ^ a := by
      rw [show (c₂ / c₁) * (d : ℝ) ^ a = c₂ / (c₁ * (d : ℝ) ^ (-a)) by
        rw [hd_neg]; field_simp [hc₁.ne', hda_pos.ne']]
      exact div_le_div₀ hc₂.le hmax_hi (mul_pos hc₁ hdna_pos) hmin_lo
    have hsqrt_hi : Real.sqrt (eigMax hpow.posDef.1 / eigMin hpow.posDef.1) ≤
        (c₂ / c₁) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (a / 2) := by
      rw [← hsqrt_d, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (div_nonneg hc₂.le hc₁.le)]
      exact Real.sqrt_le_sqrt hcond_hi
    have h21 : (c₂ / c₁) * (c₂ / c₁) ^ (1 / 2 : ℝ) = (c₂ / c₁) ^ (3 / 2 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (c₂ / c₁)]
      rw [← Real.rpow_add (div_pos hc₂ hc₁)]; norm_num
    have hnum_nn : 0 ≤ (c₂ * (a / (a - 1))) *
        ((c₂ / c₁) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (a / 2)) := by positivity
    calc H.trace * Real.sqrt (eigMax hpow.posDef.1 / eigMin hpow.posDef.1) / eigMax hpow.posDef.1
        ≤ (c₂ * (a / (a - 1))) * ((c₂ / c₁) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (a / 2)) / c₁ :=
          div_le_div₀ hnum_nn (mul_le_mul htr_hi hsqrt_hi (Real.sqrt_nonneg _) (by positivity))
            hc₁ hmax_lo
      _ = ((c₂ / c₁) * (c₂ / c₁) ^ (1 / 2 : ℝ)) * (a / (a - 1)) * (d : ℝ) ^ (a / 2) := by
          field_simp [hc₁.ne']
      _ = (c₂ / c₁) ^ (3 / 2 : ℝ) * (a / (a - 1)) * (d : ℝ) ^ (a / 2) := by rw [h21]

/-- Stochastic Heavy Ball compute-efficiency lower bound and critical batch-size scaling under
a power-law spectrum `IsPowerLawSpectrum H a c₁ c₂`:
`1 - 8 * (c₂ / c₁) * min (B * d^{-a}) (d^{-a/2}) ≤ hbOptimalSpectralRadius H hpow.posDef.1 B`
and `(c₁ / c₂)^{3/2} d^{a/2} ≤ hbCritBatch H hpow.posDef.1 ≤
(c₂ / c₁)^{3/2} (a / (a - 1)) d^{a/2}`. -/
theorem cor_hb_power_law [NeZero d] {B : ℕ} (hB : 0 < B) {a c₁ c₂ : ℝ}
    (hpow : IsPowerLawSpectrum H a c₁ c₂) :
    1 - 8 * (c₂ / c₁) * min ((B : ℝ) * (d : ℝ) ^ (-a)) ((d : ℝ) ^ (-a / 2)) ≤
        hbOptimalSpectralRadius H hpow.posDef.1 B ∧
      (c₁ / c₂) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (a / 2) ≤ hbCritBatch H hpow.posDef.1 ∧
      hbCritBatch H hpow.posDef.1 ≤
        (c₂ / c₁) ^ (3 / 2 : ℝ) * (a / (a - 1)) * (d : ℝ) ^ (a / 2) := by
  refine ⟨?_, hbCritBatch_powerLaw_bounds hpow⟩
  obtain ⟨⟨hmax_lo, _⟩, ⟨_, hmin_hi⟩, ⟨htr_lo, _⟩⟩ := powerLaw_spectrum_bounds hpow
  have hc₁ : 0 < c₁ := hpow.c₁_pos; have hc₂ : 0 < c₂ := hc₁.trans_le hpow.c₁_le_c₂
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hratio_ge1 : 1 ≤ c₂ / c₁ := (one_le_div hc₁).mpr hpow.c₁_le_c₂
  have hterm1 : (B : ℝ) * eigMin hpow.posDef.1 / H.trace ≤
      (c₂ / c₁) * ((B : ℝ) * (d : ℝ) ^ (-a)) := calc
    (B : ℝ) * eigMin hpow.posDef.1 / H.trace ≤ (B : ℝ) * (c₂ * (d : ℝ) ^ (-a)) / c₁ :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmin_hi (Nat.cast_nonneg B))
          hc₁ htr_lo
    _ = (c₂ / c₁) * ((B : ℝ) * (d : ℝ) ^ (-a)) := by ring
  have hterm2 : Real.sqrt (eigMin hpow.posDef.1 / eigMax hpow.posDef.1) ≤
      (c₂ / c₁) * (d : ℝ) ^ (-a / 2) := by
    have hdiv : eigMin hpow.posDef.1 / eigMax hpow.posDef.1 ≤ (c₂ / c₁) * (d : ℝ) ^ (-a) := by
      rw [show (c₂ / c₁) * (d : ℝ) ^ (-a) = c₂ * (d : ℝ) ^ (-a) / c₁ by ring]
      exact div_le_div₀ (by positivity) hmin_hi hc₁ hmax_lo
    have hsqrt_c : Real.sqrt (c₂ / c₁) ≤ c₂ / c₁ :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        (by rw [Real.sq_sqrt (by positivity)]; nlinarith)
    have hsqrt_d : Real.sqrt ((d : ℝ) ^ (-a)) = (d : ℝ) ^ (-a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le]; congr 1; ring
    calc Real.sqrt (eigMin hpow.posDef.1 / eigMax hpow.posDef.1)
        ≤ Real.sqrt ((c₂ / c₁) * (d : ℝ) ^ (-a)) := Real.sqrt_le_sqrt hdiv
      _ = Real.sqrt (c₂ / c₁) * (d : ℝ) ^ (-a / 2) := by
          rw [Real.sqrt_mul (by positivity), hsqrt_d]
      _ ≤ (c₂ / c₁) * (d : ℝ) ^ (-a / 2) :=
          mul_le_mul_of_nonneg_right hsqrt_c (Real.rpow_nonneg hd_pos.le _)
  have hmin_le : min ((B : ℝ) * eigMin hpow.posDef.1 / H.trace)
      (Real.sqrt (eigMin hpow.posDef.1 / eigMax hpow.posDef.1)) ≤
      (c₂ / c₁) * min ((B : ℝ) * (d : ℝ) ^ (-a)) ((d : ℝ) ^ (-a / 2)) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]; exact min_le_min hterm1 hterm2
  linarith [thm_hb_lower_bound hpow.posDef hB]

/-- Power-law compute-efficiency lower bound for the exact fourth-moment Heavy Ball covariance
operator `hbOptimalSpectralRadiusExact`. -/
theorem cor_hb_power_law_exact [NeZero d] {B : ℕ} (hB : 0 < B) {a c₁ c₂ : ℝ}
    (hpow : IsPowerLawSpectrum H a c₁ c₂) :
    1 - 8 * (c₂ / c₁) * min ((B : ℝ) * (d : ℝ) ^ (-a)) ((d : ℝ) ^ (-a / 2)) ≤
        hbOptimalSpectralRadiusExact H hpow.posDef.1 B ∧
      (c₁ / c₂) ^ (3 / 2 : ℝ) * (d : ℝ) ^ (a / 2) ≤ hbCritBatch H hpow.posDef.1 ∧
      hbCritBatch H hpow.posDef.1 ≤
        (c₂ / c₁) ^ (3 / 2 : ℝ) * (a / (a - 1)) * (d : ℝ) ^ (a / 2) := by
  obtain ⟨hrate, hcrit⟩ := cor_hb_power_law hB hpow
  exact ⟨hrate.trans (hbOptimalSpectralRadius_le_exact hpow.posDef.posSemidef B), hcrit⟩

/-! ### Non-vacuity and strict stability at small step sizes -/

/-- For any positive-definite covariance `H`, batch size `B > 0`, and sufficiently small step
size `η > 0` at `β = 0`, both `hbSpectralRadius H hH.1 η 0 B < 1` and
`hbSpectralRadiusExact H hH.1 η 0 B < 1`, confirming that the stability hypotheses of
`lem_step_cap` and `lem_gap_etabeta` are jointly satisfiable for every `H.PosDef` and `B > 0`. -/
theorem hbSpectralRadiusExact_lt_one_of_small_eta [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B)
    {η : ℝ} (hη : 0 < η) (hη_max : η * eigMax hH.1 ≤ 1 / 2)
    (hη_tr : 2 * η * H.trace ≤ (B : ℝ)) :
    hbSpectralRadius H hH.1 η 0 B < 1 ∧ hbSpectralRadiusExact H hH.1 η 0 B < 1 := by
  suffices htwo : gelfandRadius (hbStochOpTwoB hH.1 η 0 B) < 1 by
    have h2 : hbSpectralRadiusExact H hH.1 η 0 B < 1 := by
      rw [hbSpectralRadiusExact_def]
      exact (hb_exact_le_twoB_radius hH.posSemidef η 0 B).trans_lt htwo
    have h1 : hbSpectralRadius H hH.1 η 0 B < 1 := by
      rw [hbSpectralRadius_def]
      exact (hb_stochOp_le_exact_radius hH.posSemidef η 0 B).trans_lt
        (hbSpectralRadiusExact_def H hH.1 η 0 B ▸ h2)
    exact ⟨h1, h2⟩
  set T := hbStochOpTwoB hH.1 η 0 B; set ρ := gelfandRadius T
  obtain ⟨Sstar, hS_mem, hS_ne, hTS⟩ :=
    kreinRutman_psdCone T (hbStochOpTwoB_mapsTo_psdCone hH.posSemidef η 0 B)
  by_contra hge; push Not at hge
  set M := Sstar.toMatrix; set M₀₀ := hbTopLeft M
  have hM₀₀_psd : M₀₀.PosSemidef := hbTopLeft_posSemidef hS_mem
  have hM₀₀_ne : M₀₀ ≠ 0 := fun h0 ↦ by
    have hdet0 : hbDetMat H η 0 * M * (hbDetMat H η 0)ᵀ = 0 := by
      ext ⟨r₁, i⟩ ⟨r₂, j⟩; fin_cases r₁ <;> fin_cases r₂ <;>
        simp [hbDetMat_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          show ∀ x y, M (0, x) (0, y) = 0 from fun x y ↦ congrFun (congrFun h0 x) y]
    have hTM : (T Sstar).toMatrix = 0 := by
      rw [hbStochOpTwoB_apply, hdet0, show hbTopLeft Sstar.toMatrix = M₀₀ from rfl, h0,
        Matrix.mul_zero, Matrix.trace_zero, mul_zero, zero_smul, zero_add]
    have hρS : ρ • Sstar = 0 :=
      Matrix.SymmFrobenius.toMatrix_injective (by rw [← hTS, hTM, map_zero])
    rcases smul_eq_zero.mp hρS with hρ0 | hS0
    · linarith
    · exact hS_ne hS0
  let Q := sortedEigenUnitary hH.1; let lam := sortedEigenvalues hH.1; let D := Qᵀ * M₀₀ * Q
  have hQtQ : Qᵀ * Q = 1 := sortedEigenUnitary_transpose_mul hH.1
  have hQQt : Q * Qᵀ = 1 := sortedEigenUnitary_mul_transpose hH.1
  have hQHQ : Qᵀ * H * Q = Matrix.diagonal lam := sortedEigenUnitary_conj_eq_diagonal hH.1
  have hD_psd : D.PosSemidef := by
    simpa [D, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM₀₀_psd.mul_mul_conjTranspose_same Qᵀ
  have hD_diag_nn : ∀ i : Fin d, 0 ≤ D i i := fun i ↦ by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      hD_psd.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  have hD_ne : D ≠ 0 := fun hD0 ↦ hM₀₀_ne <| by
    calc M₀₀ = (Q * Qᵀ) * M₀₀ * (Q * Qᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
      _ = Q * D * Qᵀ := by simp only [D, Matrix.mul_assoc]
      _ = 0 := by rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  have hD_tr_pos : 0 < ∑ i : Fin d, D i i := by
    rcases (Finset.sum_nonneg fun i _ ↦ hD_diag_nn i).lt_or_eq with hpos | hzero
    · exact hpos
    · exfalso
      have hle0 := posSemidef_mul_mul_le_trace_mul Matrix.PosSemidef.one hD_psd
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.trace, Matrix.diag_apply,
        ← hzero, zero_smul] at hle0
      exact hD_ne (le_antisymm hle0 hD_psd.nonneg)
  have h00_eq : ρ • M₀₀ = ((1 : Matrix (Fin d) (Fin d) ℝ) - η • H) * M₀₀ *
      ((1 : Matrix (Fin d) (Fin d) ℝ) - η • H) +
      ((2 * η ^ 2 / (B : ℝ)) * (H * M₀₀).trace) • H := by
    ext i j
    have hentry := congrFun (congrFun (congrArg Matrix.SymmFrobenius.toMatrix hTS) (0, i)) (0, j)
    rw [hbStochOpTwoB_apply, map_smul] at hentry
    have hdet00 : (hbDetMat H η 0 * M * (hbDetMat H η 0)ᵀ) (0, i) (0, j) =
        (((1 : Matrix (Fin d) (Fin d) ℝ) - η • H) * M₀₀ *
          ((1 : Matrix (Fin d) (Fin d) ℝ) - η • H)) i j := by
      have hsym : ((1 : Matrix (Fin d) (Fin d) ℝ) - η • H)ᵀ = 1 - η • H := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hH.1.isSymm.eq]
      have hM_eq : M = hbTwoBlockMat M₀₀ (Matrix.of fun x y ↦ M (0, x) (1, y))
          (Matrix.of fun x y ↦ M (1, x) (0, y)) (Matrix.of fun x y ↦ M (1, x) (1, y)) := by
        ext ⟨r₁, x⟩ ⟨r₂, y⟩; fin_cases r₁ <;> fin_cases r₂ <;> rfl
      have hdet_simp : hbDetMat H η 0 =
          hbTwoBlockMat ((1 : Matrix (Fin d) (Fin d) ℝ) - η • H) 0 1 0 := by
        ext ⟨r₁, x⟩ ⟨r₂, y⟩; fin_cases r₁ <;> fin_cases r₂ <;> simp [hbDetMat_apply]
      rw [hdet_simp, hbTwoBlockMat_transpose, hsym, Matrix.transpose_zero, Matrix.transpose_one]
      conv_lhs => arg 1; arg 2; rw [hM_eq]
      rw [hbTwoBlockMat_mul, hbTwoBlockMat_mul]; simp [Matrix.mul_assoc]
    simpa [M, M₀₀, hdet00] using hentry.symm
  have hQ_conj : Qᵀ * (((1 : Matrix (Fin d) (Fin d) ℝ) - η • H) * M₀₀ *
      ((1 : Matrix (Fin d) (Fin d) ℝ) - η • H)) * Q =
      (1 - η • Matrix.diagonal lam) * D * (1 - η • Matrix.diagonal lam) := by
    have h1 : Qᵀ * ((1 : Matrix (Fin d) (Fin d) ℝ) - η • H) * Q =
        1 - η • Matrix.diagonal lam := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQtQ, Matrix.mul_smul,
        Matrix.smul_mul, hQHQ]
    calc Qᵀ * (((1 : Matrix (Fin d) (Fin d) ℝ) - η • H) * M₀₀ *
          ((1 : Matrix (Fin d) (Fin d) ℝ) - η • H)) * Q
        = (Qᵀ * (1 - η • H) * (Q * Qᵀ)) * M₀₀ * ((Q * Qᵀ) * (1 - η • H) * Q) := by
          rw [hQQt, Matrix.mul_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = (Qᵀ * (1 - η • H) * Q) * D * (Qᵀ * (1 - η • H) * Q) := by
          simp only [D, Matrix.mul_assoc]
      _ = (1 - η • Matrix.diagonal lam) * D * (1 - η • Matrix.diagonal lam) := by rw [h1]
  have htr_HM : (H * M₀₀).trace = ∑ j : Fin d, lam j * D j j := by
    have h1 : H * M₀₀ = Q * (Matrix.diagonal lam * D) * Qᵀ := by
      conv_lhs => rw [eq_sortedEigenUnitary_mul_diagonal hH.1]
      calc (Q * Matrix.diagonal lam * Qᵀ) * M₀₀
          = (Q * Matrix.diagonal lam * Qᵀ) * M₀₀ * (Q * Qᵀ) := by rw [hQQt, Matrix.mul_one]
        _ = Q * (Matrix.diagonal lam * D) * Qᵀ := by simp only [Q, lam, D, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag_apply]
  have hdiag_eq : ∀ i : Fin d, ρ * D i i = (1 - η * lam i) ^ 2 * D i i +
      (2 * η ^ 2 / (B : ℝ)) * (∑ j : Fin d, lam j * D j j) * lam i := fun i ↦ by
    have hdiag_sub : (1 : Matrix (Fin d) (Fin d) ℝ) - η • Matrix.diagonal lam =
        Matrix.diagonal fun k ↦ 1 - η * lam k := by
      ext x y; by_cases hxy : x = y <;> simp [hxy]
    have hmat : ρ • D = Matrix.diagonal (fun k ↦ 1 - η * lam k) * D *
        Matrix.diagonal (fun k ↦ 1 - η * lam k) +
        ((2 * η ^ 2 / (B : ℝ)) * ∑ j : Fin d, lam j * D j j) • Matrix.diagonal lam := by
      have hraw := congrArg (fun X ↦ Qᵀ * X * Q) h00_eq
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hQ_conj,
        hdiag_sub, Matrix.mul_smul, Matrix.smul_mul, hQHQ, htr_HM] at hraw
      exact hraw
    have hconj := congrFun (congrFun hmat i) i
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply, ↓reduceIte] at hconj
    linear_combination hconj
  have hsum_eq : ρ * ∑ i : Fin d, D i i =
      ∑ i : Fin d, ((1 - η * lam i) ^ 2 + (2 * η ^ 2 * H.trace / (B : ℝ)) * lam i) * D i i := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hdiag_eq i, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin d, (2 * η ^ 2 / (B : ℝ)) * (∑ j : Fin d, lam j * D j j) * lam i) =
        ∑ i : Fin d, (2 * η ^ 2 * H.trace / (B : ℝ)) * lam i * D i i := calc
      (∑ i : Fin d, (2 * η ^ 2 / (B : ℝ)) * (∑ j : Fin d, lam j * D j j) * lam i)
          = ((2 * η ^ 2 / (B : ℝ)) * ∑ j : Fin d, lam j * D j j) * ∑ i : Fin d, lam i := by
            rw [← Finset.mul_sum]
      _ = (2 * η ^ 2 * H.trace / (B : ℝ)) * ∑ i : Fin d, lam i * D i i := by
            rw [sum_sortedEigenvalues_eq_trace hH.1]; ring
      _ = ∑ i : Fin d, (2 * η ^ 2 * H.trace / (B : ℝ)) * lam i * D i i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hswap, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hcoeff_le : ∀ i : Fin d, (1 - η * lam i) ^ 2 + (2 * η ^ 2 * H.trace / (B : ℝ)) * lam i ≤
      1 - (1 / 2) * η * eigMin hH.1 := fun i ↦ by
    have hli_pos : 0 < lam i := pos_sortedEigenvalues hH i
    have hli_max : η * lam i ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (sortedEigenvalues_le_eigMax hH.1 i) hη.le).trans hη_max
    have hli_min : η * eigMin hH.1 ≤ η * lam i :=
      mul_le_mul_of_nonneg_left (eigMin_le_sortedEigenvalues hH.1 i) hη.le
    have hnoise_le : (2 * η ^ 2 * H.trace / (B : ℝ)) * lam i ≤ η * lam i := by
      have hdiv_le : 2 * η * H.trace / (B : ℝ) ≤ 1 := (div_le_one hB_pos).mpr hη_tr
      calc (2 * η ^ 2 * H.trace / (B : ℝ)) * lam i
          = (2 * η * H.trace / (B : ℝ)) * (η * lam i) := by ring
        _ ≤ 1 * (η * lam i) := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = η * lam i := one_mul _
    have hquad : (1 / 2) * (η * lam i) ≤ (1 - η * lam i) * (η * lam i) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show (1 - η * lam i) ^ 2 + η * lam i = 1 - (1 - η * lam i) * (η * lam i) by ring]
  have hsum_le : ρ * ∑ i : Fin d, D i i ≤
      (1 - (1 / 2) * η * eigMin hH.1) * ∑ i : Fin d, D i i := by
    rw [hsum_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoeff_le i) (hD_diag_nn i)
  have hstrict : (1 - (1 / 2) * η * eigMin hH.1) * ∑ i : Fin d, D i i < 1 * ∑ i : Fin d, D i i :=
    mul_lt_mul_of_pos_right (by nlinarith [eigMin_pos hH]) hD_tr_pos
  linarith [mul_le_mul_of_nonneg_right hge hD_tr_pos.le]

/-- For every positive-definite covariance `H` and batch size `B > 0`, both optimal covariance
spectral radii `hbOptimalSpectralRadius H hH.1 B` and `hbOptimalSpectralRadiusExact H hH.1 B`
are strictly less than `1`. -/
theorem hbOptimalSpectralRadius_lt_one [NeZero d] (hH : H.PosDef) {B : ℕ} (hB : 0 < B) :
    hbOptimalSpectralRadius H hH.1 B < 1 ∧ hbOptimalSpectralRadiusExact H hH.1 B < 1 := by
  have hL : 0 < eigMax hH.1 := eigMax_pos hH; have htr : 0 < H.trace := trace_pos_of_posDef hH
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  let η : ℝ := min (1 / (2 * eigMax hH.1)) ((B : ℝ) / (2 * H.trace))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_max : η * eigMax hH.1 ≤ 1 / 2 := calc
    η * eigMax hH.1 ≤ (1 / (2 * eigMax hH.1)) * eigMax hH.1 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le
    _ = 1 / 2 := by field_simp [hL.ne']
  have hη_tr : 2 * η * H.trace ≤ (B : ℝ) := calc
    2 * η * H.trace ≤ 2 * ((B : ℝ) / (2 * H.trace)) * H.trace :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) htr.le
    _ = (B : ℝ) := by field_simp [htr.ne']
  obtain ⟨h1, h2⟩ := hbSpectralRadiusExact_lt_one_of_small_eta hH hB hη hη_max hη_tr
  have hβ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  exact ⟨(hbOptimalSpectralRadius_le_of_mem H hH.1 B hη hβ).trans_lt h1,
    (hbOptimalSpectralRadiusExact_le_of_mem H hH.1 B hη hβ).trans_lt h2⟩

end Papers.arxiv_2606_19179
