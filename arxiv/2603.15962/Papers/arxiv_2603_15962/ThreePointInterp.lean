module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Papers.arxiv_2603_15962.ThreePointRearrangement

/-!
# Three-Point Bilinear Lorentz Interpolation

Section 5.2 ("Interior of the Fractional Index Plane") of Ana Čolović and Xinyu Gao,
*Notes on Bilinear Bessel Potentials* (`arXiv:2603.15962v1`):

1. **Core dyadic-piece estimate** (`eLorentzNorm_le_of_dyadic_pieces`):
   combines the simplex cone separation, dyadic rearrangement subadditivity, and discrete Schur
   kernel bounds from `ThreePointRearrangement` to bound `eLorentzNorm H r α ν` whenever `‖H‖ₑ` is
   a.e. dominated by weighted restricted weak-type indicator pieces.
2. **Three-point bilinear Lorentz interpolation for nonnegative subadditive-dominated operators**
   (`\label{lem:convex-hull-surface}`, Grafakos *Modern Fourier Analysis* 7.2.2):
   when all three 2D reciprocal coordinate projections `(1 / p_k, 1 / q_k)`, `(1 / p_k, 1 / r_k)`,
   `(1 / q_k, 1 / r_k)` are non-collinear and `(1 / p, 1 / q, 1 / r)` lies in the open simplex
   spanned by the three endpoints, restricted weak-type `(p_k, q_k, r_k)` bounds imply strong
   Lorentz boundedness `L^{p, α₁} × L^{q, α₂} → L^{r, α}` (`1 / α = 1 / α₁ + 1 / α₂`) with constant
   `C * C_0^{θ_0} * C_1^{θ_1} * C_2^{θ_2}` on all a.e.-strongly measurable inputs
   (`exists_eLorentzNorm_bilinear_of_nonneg_subadditive`), specialized directly to
   `bilinearBesselPotential` (`bilinearBesselPotential_three_point_lorentz`).
3. **Three-point bilinear Lorentz interpolation for arbitrary `ℝ`-bilinear operators**
   (`exists_eLorentzNorm_bilinear_simpleFunc_le`):
   proves the same strong Lorentz bound for every `ℝ`-bilinear map
   `T : (X₁ → ℝ) →ₗ[ℝ] (X₂ → ℝ) →ₗ[ℝ] (Y → ℝ)` evaluated on finite-measure-supported simple
   functions via binary bit expansion on rearrangement slices and Fatou lower semicontinuity.

## Main declarations

* `Papers.arxiv_2603_15962.eLorentzNorm_le_of_dyadic_pieces`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinear_of_nonneg_subadditive`,
  `Papers.arxiv_2603_15962.bilinearBesselPotential_three_point_lorentz`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinear_simpleFunc_le`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 5.2, `\label{lem:convex-hull-surface}`:
    `exists_eLorentzNorm_bilinear_of_nonneg_subadditive`,
    `bilinearBesselPotential_three_point_lorentz`,
    `exists_eLorentzNorm_bilinear_simpleFunc_le`.

## Formalization Notes

* Section 5.2, `\label{lem:convex-hull-surface}` (`arXiv:2603.15962v1`, lines 553–591) states only
  that the three endpoint triples `(p_k, q_k, r_k)` are non-collinear in `ℝ³`, omitting the
  hypothesis from Grafakos (*Modern Fourier Analysis*, 7.2.2) that all three 2D reciprocal
  coordinate-pair projections `(1 / p_k, 1 / q_k)`, `(1 / p_k, 1 / r_k)`, `(1 / q_k, 1 / r_k)` are
  non-collinear. When one input exponent is constant across the three endpoints, `L^{p, α₁}` need
  not interpolate past weak `L^p`; see `README.md#formalization-notes` and
  `ThreePointCounterexample.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

section ThreePointInterpolation

/-- **Core dyadic-piece Lorentz interpolation estimate:**
bounds `eLorentzNorm H r α ν` whenever `‖H‖ₑ` is a.e. dominated by weighted restricted weak-type
indicator pieces at dyadic rearrangement scales. -/
theorem eLorentzNorm_le_of_dyadic_pieces.{u₁, u₂, u₃}
    {p_k q_k r_k : Fin 3 → ℝ≥0∞} {p q r : ℝ≥0∞} {θ : Fin 3 → ℝ} {α₁ α₂ α : ℝ≥0∞}
    (hp_k : ∀ k, 1 ≤ p_k k) (hq_k : ∀ k, 1 ≤ q_k k)
    (hr_k0 : ∀ k, r_k k ≠ 0) (hr_ktop : ∀ k, r_k k ≠ ∞)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0)
    (hθ_pos : ∀ k, 0 < θ k) (hθ_sum : θ 0 + θ 1 + θ 2 = 1)
    (hp_bary : (p⁻¹).toReal = ∑ k, θ k * ((p_k k)⁻¹).toReal)
    (hq_bary : (q⁻¹).toReal = ∑ k, θ k * ((q_k k)⁻¹).toReal)
    (hr_bary : (r⁻¹).toReal = ∑ k, θ k * ((r_k k)⁻¹).toReal)
    (hnc_pq : AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((q_k 0)⁻¹).toReal)
      (((p_k 1)⁻¹).toReal, ((q_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((q_k 2)⁻¹).toReal))
    (hnc_pr : AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
      (((p_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal))
    (hnc_qr : AreThreePointsNoncollinear2D (((q_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
      (((q_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((q_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal))
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα0 : α ≠ 0) (hα : α⁻¹ = α₁⁻¹ + α₂⁻¹) :
    ((p ≠ 0 ∧ p ≠ ∞ ∧ q ≠ 0 ∧ q ≠ ∞) ∧
      (∃ k₀ : Fin 3, 0 < ((p_k k₀)⁻¹).toReal) ∧
      (∃ k₁ : Fin 3, 0 < ((q_k k₁)⁻¹).toReal)) ∧
    ∃ C : ℝ, 0 < C ∧
      ∀ {X₁ : Type u₁} {X₂ : Type u₂} {Y : Type u₃}
        [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y]
        (μ₁ : Measure X₁) (μ₂ : Measure X₂) (ν : Measure Y)
        (T : (X₁ → ℝ) → (X₂ → ℝ) → Y → ℝ) (C_k : Fin 3 → ℝ),
        (∀ k, IsBilinearRestrictedWeakType μ₁ μ₂ ν T (p_k k) (q_k k) (r_k k) (C_k k)) →
        ∀ (f : X₁ → ℝ) (g : X₂ → ℝ) (H : Y → ℝ)
          (σ : ℕ → ℝ≥0∞) (A : ℤ → ℕ → Set X₁) (B : ℤ → ℕ → Set X₂),
          (∀ n, σ n ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ)))) →
          (∀ j n, MeasurableSet (A j n) ∧
            μ₁ (A j n) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) + 1))) →
          (∀ m n, MeasurableSet (B m n) ∧
            μ₂ (B m n) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) + 1))) →
          ((fun y ↦ ‖H y‖ₑ) ≤ᵐ[ν] fun y ↦ ∑' x : (ℤ × ℤ) × (ℕ × ℕ),
            σ x.2.1 * σ x.2.2 *
              μ₁.decreasingRearrangement (‖f ·‖ₑ) ((2 : ℝ) ^ (x.1.1 : ℝ)) *
              μ₂.decreasingRearrangement (‖g ·‖ₑ) ((2 : ℝ) ^ (x.1.2 : ℝ)) *
              ‖T ((A x.1.1 x.2.1).indicator 1) ((B x.1.2 x.2.2).indicator 1) y‖ₑ) →
          eLorentzNorm H r α ν ≤
            ENNReal.ofReal (C * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) *
              eLorentzNorm f p α₁ μ₁ * eLorentzNorm g q α₂ μ₂ := by
  set a_k : Fin 3 → ℝ := fun k ↦ ((p_k k)⁻¹).toReal
  set b_k : Fin 3 → ℝ := fun k ↦ ((q_k k)⁻¹).toReal
  set c_k : Fin 3 → ℝ := fun k ↦ ((r_k k)⁻¹).toReal
  set a : ℝ := (p⁻¹).toReal; set b : ℝ := (q⁻¹).toReal; set c : ℝ := (r⁻¹).toReal
  have ha_k : ∀ k, 0 ≤ a_k k ∧ a_k k ≤ 1 := fun k ↦
    ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.one_ne_top
        ((ENNReal.inv_le_inv.mpr (hp_k k)).trans_eq inv_one)).trans_eq ENNReal.toReal_one⟩
  have hb_k : ∀ k, 0 ≤ b_k k ∧ b_k k ≤ 1 := fun k ↦
    ⟨ENNReal.toReal_nonneg,
      (ENNReal.toReal_mono ENNReal.one_ne_top
        ((ENNReal.inv_le_inv.mpr (hq_k k)).trans_eq inv_one)).trans_eq ENNReal.toReal_one⟩
  obtain ⟨⟨ha0, ha1, hb0, hb1⟩, δ, ξ₁, ξ₂, hδ, hξ₁, hξ₂, hc_rel, hcone, hlog_bary⟩ :=
    three_point_cone_algebra ha_k hb_k hθ_pos hθ_sum hp_bary hq_bary hr_bary hnc_pq hnc_pr hnc_qr
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hptop : p ≠ ∞ := fun h ↦ by simp [a, h] at ha0
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hqtop : q ≠ ∞ := fun h ↦ by simp [b, h] at hb0
  have hex_p : ∃ k₀ : Fin 3, 0 < a_k k₀ := by
    by_contra! hle
    exact ha0.not_ge (hp_bary.trans_le (Finset.sum_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hθ_pos k).le (hle k)))
  have hex_q : ∃ k₁ : Fin 3, 0 < b_k k₁ := by
    by_contra! hle
    exact hb0.not_ge (hq_bary.trans_le (Finset.sum_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hθ_pos k).le (hle k)))
  have hc_k_pos : ∀ k, 0 < c_k k := fun k ↦
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (hr_ktop k)) (ENNReal.inv_ne_top.mpr (hr_k0 k))
  set c_max : ℝ := max (c_k 0) (max (c_k 1) (c_k 2))
  have hc_max_pos : 0 < c_max := (hc_k_pos 0).trans_le (le_max_left _ _)
  have hc_le_max : ∀ k, c_k k ≤ c_max := fin3_forall (P := fun k ↦ c_k k ≤ c_max)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  set ε : ℝ := δ / (2 * c_max)
  set τ : ℝ := 1 / (2 * c_max)
  set η : ℝ := δ / 2
  have hε : 0 < ε := by positivity
  have hτ : 0 < τ := by positivity
  have hη : 0 < η := by positivity
  set B_ε : ℝ≥0∞ :=
    ENNReal.ofReal ((2 : ℝ) ^ ε) * (2 * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-ε)))⁻¹)
  have hBε_top : B_ε ≠ ∞ := (tsum_two_rpow_neg_abs_sub_le hε 0).2.1
  have hBε_ge1 : (1 : ℝ≥0∞) ≤ B_ε := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 : ℝ) ^ ε) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two hε.le)
    have h2 : (1 : ℝ≥0∞) ≤ (1 - ENNReal.ofReal ((2 : ℝ) ^ (-ε)))⁻¹ :=
      ENNReal.one_le_inv.mpr tsub_le_self
    calc (1 : ℝ≥0∞) ≤ 1 * (1 * 1) := by simp
      _ ≤ B_ε := mul_le_mul' h1 (mul_le_mul' one_le_two h2)
  set r_τ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-τ))
  have hrτ_lt : r_τ < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hτ)
  set B_τ : ℝ≥0∞ := (1 - r_τ)⁻¹
  have hBτ_top : B_τ ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hrτ_lt).ne'
  have hBτ_ge1 : (1 : ℝ≥0∞) ≤ B_τ := ENNReal.one_le_inv.mpr tsub_le_self
  have htsum_τ : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-τ * (n : ℝ)))) = B_τ := by
    have heq : (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-τ * (n : ℝ)))) = fun n ↦ r_τ ^ n := by
      ext n; rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
    rw [heq, ENNReal.tsum_geometric]
  set M_enn : ℝ≥0∞ := B_ε * B_ε * B_τ * B_τ
  have hM_top : M_enn ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hBε_top hBε_top) hBτ_top) hBτ_top
  have hM_ge1 : (1 : ℝ≥0∞) ≤ M_enn := by
    calc (1 : ℝ≥0∞) = 1 * 1 * 1 * 1 := by simp
      _ ≤ M_enn := mul_le_mul' (mul_le_mul' (mul_le_mul' hBε_ge1 hBε_ge1) hBτ_ge1) hBτ_ge1
  set M_real : ℝ := M_enn.toReal
  have hM_real_ge1 : 1 ≤ M_real := by simpa using ENNReal.toReal_mono hM_top hM_ge1
  have hM_real_pos : 0 < M_real := zero_lt_one.trans_le hM_real_ge1
  set r_half : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ)))
  have hrhalf_lt : r_half < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set S_N : ℝ≥0∞ := (1 - r_half)⁻¹
  have hSN_top : S_N ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hrhalf_lt).ne'
  have hSN_pos : 0 < S_N.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top
      tsub_le_self)) hSN_top
  have htsum_half : (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (n : ℝ)))) = S_N := by
    have heq : (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (n : ℝ)))) =
        fun n ↦ r_half ^ n := by
      ext n; rw [Real.rpow_mul two_pos.le, Real.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
    rw [heq, ENNReal.tsum_geometric]
  obtain ⟨C_K1, hCK1_pos, hCK1⟩ := dyadicSeqNorm_kernel_le hη hξ₁ hα₁0
  obtain ⟨C_K2, hCK2_pos, hCK2⟩ := dyadicSeqNorm_kernel_le hη hξ₂ hα₂0
  set C_piece : ℝ := 4 * M_real ^ c_max * (S_N.toReal * S_N.toReal)
  have hCpiece_pos : 0 < C_piece := by positivity
  set C : ℝ := (2 : ℝ) ^ c * C_piece * C_K1 * C_K2 *
    (2 : ℝ) ^ (a + (α₁⁻¹).toReal) * (2 : ℝ) ^ (b + (α₂⁻¹).toReal)
  have hc_nonneg : 0 ≤ c := ENNReal.toReal_nonneg
  have haα_nonneg : 0 ≤ a + (α₁⁻¹).toReal := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hbα_nonneg : 0 ≤ b + (α₂⁻¹).toReal := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hC_pos : 0 < C := by
    have h1 : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos two_pos c
    have h2 : 0 < (2 : ℝ) ^ (a + (α₁⁻¹).toReal) := Real.rpow_pos_of_pos two_pos _
    have h3 : 0 < (2 : ℝ) ^ (b + (α₂⁻¹).toReal) := Real.rpow_pos_of_pos two_pos _
    positivity
  refine ⟨⟨⟨hp0, hptop, hq0, hqtop⟩, hex_p, hex_q⟩, C, hC_pos,
    fun {X₁ X₂ Y} _ _ _ μ₁ μ₂ ν T C_k hT_rwk f g H σ A B hσ hA hB hH ↦ ?_⟩
  have hCk_pos : ∀ k, 0 < C_k k := fun k ↦ (isBilinearRestrictedWeakType_iff _ _ _ _ _ _ _ _).mp
    (hT_rwk k) |>.1
  set γ_k : Fin 3 → ℝ := fun k ↦ Real.log (C_k k) / Real.log 2
  obtain ⟨ζ₁, ζ₂, hζ⟩ := hlog_bary γ_k
  set C_prod : ℝ := C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2
  have hCprod_pos : 0 < C_prod :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (hCk_pos 0) _) (Real.rpow_pos_of_pos (hCk_pos 1) _))
      (Real.rpow_pos_of_pos (hCk_pos 2) _)
  have hCk_eq : ∀ k : Fin 3,
      C_k k = C_prod * (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) := fun k ↦ by
    have hbar : (2 : ℝ) ^ (∑ i : Fin 3, θ i * γ_k i) = C_prod := by
      rw [Fin.sum_univ_three, Real.rpow_add two_pos, Real.rpow_add two_pos]
      have hi : ∀ i : Fin 3, (2 : ℝ) ^ (θ i * γ_k i) = C_k i ^ θ i := fun i ↦ by
        rw [mul_comm (θ i), Real.rpow_mul two_pos.le, two_rpow_log_div_log_two (hCk_pos i)]
      rw [hi 0, hi 1, hi 2]
    calc C_k k = (2 : ℝ) ^ (γ_k k) := (two_rpow_log_div_log_two (hCk_pos k)).symm
      _ = (2 : ℝ) ^ ((∑ i : Fin 3, θ i * γ_k i) + ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂)) := by
          congr 1; linarith [hζ k]
      _ = C_prod * (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) := by
          rw [Real.rpow_add two_pos, hbar]
  set R₁ : ℝ → ℝ≥0∞ := μ₁.decreasingRearrangement (‖f ·‖ₑ)
  set R₂ : ℝ → ℝ≥0∞ := μ₂.decreasingRearrangement (‖g ·‖ₑ)
  set U : ℤ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * a)) * R₁ ((2 : ℝ) ^ (j : ℝ))
  set V : ℤ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * b)) * R₂ ((2 : ℝ) ^ (m : ℝ))
  set U_tilde : ℤ → ℝ≥0∞ := fun ℓ ↦
    ∑' j : ℤ, U j * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁|))
  set V_tilde : ℤ → ℝ≥0∞ := fun ℓ ↦
    ∑' m : ℤ, V m * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(m : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|))
  have hpt_ℓ : ∀ ℓ : ℤ,
      ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c)) *
        ν.decreasingRearrangement (‖H ·‖ₑ) ((2 : ℝ) ^ (ℓ : ℝ)) ≤
      ENNReal.ofReal (C_piece * C_prod) * (U_tilde ℓ * V_tilde ℓ) := fun ℓ ↦ by
    set w_real : (ℤ × ℤ) × (ℕ × ℕ) → ℝ := fun x ↦
      M_real⁻¹ * (2 : ℝ) ^ (-ε * (|(x.1.1 : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁| +
        |(x.1.2 : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|) - τ * ((x.2.1 : ℝ) + (x.2.2 : ℝ)))
    set w : (ℤ × ℤ) × (ℕ × ℕ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (w_real x)
    have hw_sum : (∑' x : (ℤ × ℤ) × (ℕ × ℕ), w x) ≤ 1 := by
      have hw_fac : ∀ x : (ℤ × ℤ) × (ℕ × ℕ), w x =
          (ENNReal.ofReal M_real⁻¹ *
            ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(x.1.1 : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁|))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(x.1.2 : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-τ * (x.2.1 : ℝ))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-τ * (x.2.2 : ℝ))) := fun x ↦ by
        dsimp [w, w_real]
        rw [show -ε * (|(x.1.1 : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁| + |(x.1.2 : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|) -
              τ * ((x.2.1 : ℝ) + (x.2.2 : ℝ)) =
            (-ε * |(x.1.1 : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁|) +
              (-ε * |(x.1.2 : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|) +
              (-τ * (x.2.1 : ℝ)) + (-τ * (x.2.2 : ℝ)) by ring,
          Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
      simp_rw [hw_fac]
      rw [tsum_prod4_mul
        (fun j : ℤ ↦ ENNReal.ofReal M_real⁻¹ *
          ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(j : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁|)))
        (fun m : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(m : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|)))
        (fun n₁ : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-τ * (n₁ : ℝ))))
        (fun n₂ : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-τ * (n₂ : ℝ)))),
        ENNReal.tsum_mul_left, htsum_τ]
      have hj_le : (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(j : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁|))) ≤
          B_ε := by
        have heq : (fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(j : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁|))) =
            fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(j : ℝ) - ((ℓ : ℝ) * ξ₁ - ζ₁)|)) := by
          ext j; congr 2
          rw [show (j : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁ = (j : ℝ) - ((ℓ : ℝ) * ξ₁ - ζ₁) by ring]
        rw [heq]; exact (tsum_two_rpow_neg_abs_sub_le hε ((ℓ : ℝ) * ξ₁ - ζ₁)).2.2
      have hm_le : (∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(m : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|))) ≤
          B_ε := by
        have heq : (fun m : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(m : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|))) =
            fun m : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(m : ℝ) - ((ℓ : ℝ) * ξ₂ - ζ₂)|)) := by
          ext m; congr 2
          rw [show (m : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂ = (m : ℝ) - ((ℓ : ℝ) * ξ₂ - ζ₂) by ring]
        rw [heq]; exact (tsum_two_rpow_neg_abs_sub_le hε ((ℓ : ℝ) * ξ₂ - ζ₂)).2.2
      calc ENNReal.ofReal M_real⁻¹ *
              (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(j : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁|))) *
              (∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (-ε * |(m : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|))) *
              B_τ * B_τ
          ≤ ENNReal.ofReal M_real⁻¹ * B_ε * B_ε * B_τ * B_τ :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hj_le) hm_le) le_rfl) le_rfl
        _ = ENNReal.ofReal M_real⁻¹ * M_enn := by dsimp [M_enn]; ring
        _ = 1 := by
            rw [ENNReal.ofReal_inv_of_pos hM_real_pos, ENNReal.ofReal_toReal hM_top,
              ENNReal.inv_mul_cancel (zero_lt_one.trans_le hM_ge1).ne' hM_top]
    have hdec := decreasingRearrangement_tsum_le ν hH hw_sum ((2 : ℝ) ^ (ℓ : ℝ))
    refine (mul_le_mul' le_rfl hdec).trans ?_
    rw [← ENNReal.tsum_mul_left]
    have hterm : ∀ x : (ℤ × ℤ) × (ℕ × ℕ),
        ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c)) *
          ν.decreasingRearrangement (fun y ↦
            σ x.2.1 * σ x.2.2 * R₁ ((2 : ℝ) ^ (x.1.1 : ℝ)) * R₂ ((2 : ℝ) ^ (x.1.2 : ℝ)) *
              ‖T ((A x.1.1 x.2.1).indicator 1) ((B x.1.2 x.2.2).indicator 1) y‖ₑ)
            ((w x).toReal * (2 : ℝ) ^ (ℓ : ℝ)) ≤
        (ENNReal.ofReal (4 * M_real ^ c_max * C_prod) *
          (U x.1.1 * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(x.1.1 : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁|)))) *
          (V x.1.2 * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(x.1.2 : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (x.2.1 : ℝ))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (x.2.2 : ℝ))) := fun x ↦ by
      set j := x.1.1; set m := x.1.2; set n₁ := x.2.1; set n₂ := x.2.2
      set W₁ : ℝ := (j : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁
      set W₂ : ℝ := (m : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂
      obtain ⟨k, hk_cone⟩ := hcone W₁ W₂
      have hw_pos : 0 < w_real x := by dsimp [w_real]; positivity
      have hw_toReal : (w x).toReal = w_real x := ENNReal.toReal_ofReal hw_pos.le
      set t : ℝ := w_real x * (2 : ℝ) ^ (ℓ : ℝ)
      have ht_pos : 0 < t := mul_pos hw_pos (Real.rpow_pos_of_pos two_pos _)
      rw [ν.decreasingRearrangement_const_mul, hw_toReal]
      have hA_fin : μ₁ (A j n₁) < ∞ := (hA j n₁).2.trans_lt ENNReal.ofReal_lt_top
      have hB_fin : μ₂ (B m n₂) < ∞ := (hB m n₂).2.trans_lt ENNReal.ofReal_lt_top
      have hrwk_k := ((isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right μ₁ μ₂ ν T
        (hr_k0 k) (hr_ktop k) (C_k k)).mp (hT_rwk k)).2 (A j n₁) (B m n₂)
        (hA j n₁).1 hA_fin (hB m n₂).1 hB_fin
      rw [eLorentzNorm_top_right _ (hr_k0 k) ν] at hrwk_k
      have ht_sup := (le_biSup (fun s ↦ ENNReal.ofReal s ^ c_k k *
        ν.decreasingRearrangement
          (‖T ((A j n₁).indicator 1) ((B m n₂).indicator 1) ·‖ₑ) s) ht_pos).trans hrwk_k
      have hT_dec : ν.decreasingRearrangement
          (‖T ((A j n₁).indicator 1) ((B m n₂).indicator 1) ·‖ₑ) t ≤
          ENNReal.ofReal (t ^ (-c_k k)) *
            (ENNReal.ofReal (C_k k) * μ₁ (A j n₁) ^ a_k k * μ₂ (B m n₂) ^ b_k k) := by
        have hcancel : ENNReal.ofReal (t ^ (-c_k k)) * ENNReal.ofReal t ^ c_k k = 1 := by
          rw [ENNReal.ofReal_rpow_of_pos ht_pos, ← ENNReal.ofReal_mul (by positivity),
            ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
        calc ν.decreasingRearrangement
                (‖T ((A j n₁).indicator 1) ((B m n₂).indicator 1) ·‖ₑ) t
            = (ENNReal.ofReal (t ^ (-c_k k)) * ENNReal.ofReal t ^ c_k k) *
                ν.decreasingRearrangement
                  (‖T ((A j n₁).indicator 1) ((B m n₂).indicator 1) ·‖ₑ) t := by
              rw [hcancel, one_mul]
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl ht_sup
      have hμA : μ₁ (A j n₁) ^ a_k k ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ ((j : ℝ) * a_k k)) := by
        refine (ENNReal.rpow_le_rpow (hA j n₁).2 (ha_k k).1).trans ?_
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _), ← Real.rpow_mul two_pos.le]
        exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith [(ha_k k).2] : ((j : ℝ) + 1) * a_k k ≤ 1 + (j : ℝ) * a_k k))).trans_eq
          (by rw [Real.rpow_add two_pos, Real.rpow_one])
      have hμB : μ₂ (B m n₂) ^ b_k k ≤ ENNReal.ofReal (2 * (2 : ℝ) ^ ((m : ℝ) * b_k k)) := by
        refine (ENNReal.rpow_le_rpow (hB m n₂).2 (hb_k k).1).trans ?_
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _), ← Real.rpow_mul two_pos.le]
        exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith [(hb_k k).2] : ((m : ℝ) + 1) * b_k k ≤ 1 + (m : ℝ) * b_k k))).trans_eq
          (by rw [Real.rpow_add two_pos, Real.rpow_one])
      set E_w : ℝ := (ℓ : ℝ) - ε * (|W₁| + |W₂|) - τ * ((n₁ : ℝ) + (n₂ : ℝ))
      have ht_pow : t ^ (-c_k k) ≤ M_real ^ c_max * (2 : ℝ) ^ (-c_k k * E_w) := by
        have ht_eq : t = M_real⁻¹ * (2 : ℝ) ^ E_w := by
          dsimp [t, w_real, W₁, W₂, E_w, j, m, n₁, n₂]
          rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
        rw [ht_eq, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hM_real_pos.le,
          ← Real.rpow_neg hM_real_pos.le, neg_neg, ← Real.rpow_mul two_pos.le,
          mul_comm E_w (-c_k k)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hM_real_ge1 (hc_le_max k)) (by positivity)
      have hexp_le : -(n₁ : ℝ) + -(n₂ : ℝ) + (ℓ : ℝ) * c + (-c_k k * E_w) +
          ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) + (j : ℝ) * a_k k + (m : ℝ) * b_k k ≤
          (j : ℝ) * a + (-η * |W₁|) + (m : ℝ) * b + (-η * |W₂|) +
            (-(1 / 2 : ℝ) * (n₁ : ℝ)) + (-(1 / 2 : ℝ) * (n₂ : ℝ)) := by
        have h1 : (ℓ : ℝ) * c - c_k k * (ℓ : ℝ) + ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) +
            (j : ℝ) * a_k k + (m : ℝ) * b_k k - (j : ℝ) * a - (m : ℝ) * b =
            (a_k k - a) * W₁ + (b_k k - b) * W₂ := by
          have hck := hc_rel k
          dsimp [W₁, W₂]
          calc (ℓ : ℝ) * c - c_k k * (ℓ : ℝ) + ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) +
                (j : ℝ) * a_k k + (m : ℝ) * b_k k - (j : ℝ) * a - (m : ℝ) * b
              = -(ℓ : ℝ) * (c_k k - c) + ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) +
                  (j : ℝ) * (a_k k - a) + (m : ℝ) * (b_k k - b) := by ring
            _ = (a_k k - a) * ((j : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁) +
                  (b_k k - b) * ((m : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂) := by rw [hck]; ring
        have h2 : c_k k * (ε * (|W₁| + |W₂|)) ≤ η * (|W₁| + |W₂|) := by
          have hck_ε : c_k k * ε ≤ η := by
            calc c_k k * ε ≤ c_max * (δ / (2 * c_max)) :=
                  mul_le_mul_of_nonneg_right (hc_le_max k) hε.le
              _ = η := by dsimp [η]; field_simp [hc_max_pos.ne']
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hck_ε (by positivity)
        have h3 : c_k k * (τ * ((n₁ : ℝ) + (n₂ : ℝ))) ≤ (1 / 2 : ℝ) * ((n₁ : ℝ) + (n₂ : ℝ)) := by
          have hck_τ : c_k k * τ ≤ 1 / 2 := by
            calc c_k k * τ ≤ c_max * (1 / (2 * c_max)) :=
                  mul_le_mul_of_nonneg_right (hc_le_max k) hτ.le
              _ = 1 / 2 := by field_simp [hc_max_pos.ne']
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hck_τ (by positivity)
        have hδ_mul : -δ * (|W₁| + |W₂|) + η * (|W₁| + |W₂|) = -η * |W₁| + -η * |W₂| := by
          dsimp [η]; ring
        have hexpand : -c_k k * E_w = -c_k k * (ℓ : ℝ) + c_k k * (ε * (|W₁| + |W₂|)) +
            c_k k * (τ * ((n₁ : ℝ) + (n₂ : ℝ))) := by dsimp [E_w]; ring
        rw [hexpand]
        linarith [hk_cone, h1, h2, h3, hδ_mul]
      have hreal_le : (2 : ℝ) ^ (-(n₁ : ℝ)) * (2 : ℝ) ^ (-(n₂ : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) * c) *
          (M_real ^ c_max * (2 : ℝ) ^ (-c_k k * E_w)) *
          (C_prod * (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂)) *
          (2 * (2 : ℝ) ^ ((j : ℝ) * a_k k)) * (2 * (2 : ℝ) ^ ((m : ℝ) * b_k k)) ≤
          (4 * M_real ^ c_max * C_prod) *
            ((2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-η * |W₁|) *
              (2 : ℝ) ^ ((m : ℝ) * b) * (2 : ℝ) ^ (-η * |W₂|) *
              (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₁ : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₂ : ℝ))) := by
        have hpow_le := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
        have hL_pow : (2 : ℝ) ^ (-(n₁ : ℝ) + -(n₂ : ℝ) + (ℓ : ℝ) * c + -c_k k * E_w +
            ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) + (j : ℝ) * a_k k + (m : ℝ) * b_k k) =
            (2 : ℝ) ^ (-(n₁ : ℝ)) * (2 : ℝ) ^ (-(n₂ : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) * c) *
              (2 : ℝ) ^ (-c_k k * E_w) *
              (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) *
              (2 : ℝ) ^ ((j : ℝ) * a_k k) * (2 : ℝ) ^ ((m : ℝ) * b_k k) := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
            Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos]
        have hR_pow : (2 : ℝ) ^ ((j : ℝ) * a + -η * |W₁| + (m : ℝ) * b + -η * |W₂| +
            -(1 / 2 : ℝ) * (n₁ : ℝ) + -(1 / 2 : ℝ) * (n₂ : ℝ)) =
            (2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-η * |W₁|) *
              (2 : ℝ) ^ ((m : ℝ) * b) * (2 : ℝ) ^ (-η * |W₂|) *
              (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₁ : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₂ : ℝ)) := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
            Real.rpow_add two_pos, Real.rpow_add two_pos]
        rw [hL_pow, hR_pow] at hpow_le
        calc (2 : ℝ) ^ (-(n₁ : ℝ)) * (2 : ℝ) ^ (-(n₂ : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) * c) *
              (M_real ^ c_max * (2 : ℝ) ^ (-c_k k * E_w)) *
              (C_prod * (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂)) *
              (2 * (2 : ℝ) ^ ((j : ℝ) * a_k k)) * (2 * (2 : ℝ) ^ ((m : ℝ) * b_k k))
            = (4 * M_real ^ c_max * C_prod) *
                ((2 : ℝ) ^ (-(n₁ : ℝ)) * (2 : ℝ) ^ (-(n₂ : ℝ)) * (2 : ℝ) ^ ((ℓ : ℝ) * c) *
                  (2 : ℝ) ^ (-c_k k * E_w) *
                  (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) *
                  (2 : ℝ) ^ ((j : ℝ) * a_k k) * (2 : ℝ) ^ ((m : ℝ) * b_k k)) := by ring
          _ ≤ (4 * M_real ^ c_max * C_prod) *
                ((2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-η * |W₁|) *
                  (2 : ℝ) ^ ((m : ℝ) * b) * (2 : ℝ) ^ (-η * |W₂|) *
                  (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₁ : ℝ)) *
                  (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₂ : ℝ))) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      calc ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c)) *
              (σ n₁ * σ n₂ * R₁ ((2 : ℝ) ^ (j : ℝ)) * R₂ ((2 : ℝ) ^ (m : ℝ)) *
                ν.decreasingRearrangement
                  (‖T ((A j n₁).indicator 1) ((B m n₂).indicator 1) ·‖ₑ) t)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-(n₁ : ℝ))) * ENNReal.ofReal ((2 : ℝ) ^ (-(n₂ : ℝ))) *
                R₁ ((2 : ℝ) ^ (j : ℝ)) * R₂ ((2 : ℝ) ^ (m : ℝ)) *
                (ENNReal.ofReal (M_real ^ c_max * (2 : ℝ) ^ (-c_k k * E_w)) *
                  (ENNReal.ofReal (C_k k) * ENNReal.ofReal (2 * (2 : ℝ) ^ ((j : ℝ) * a_k k)) *
                    ENNReal.ofReal (2 * (2 : ℝ) ^ ((m : ℝ) * b_k k))))) :=
            mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul'
              (mul_le_mul' (hσ n₁) (hσ n₂)) le_rfl) le_rfl)
              (hT_dec.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ht_pow)
                (mul_le_mul' (mul_le_mul' le_rfl hμA) hμB))))
        _ = R₁ ((2 : ℝ) ^ (j : ℝ)) * R₂ ((2 : ℝ) ^ (m : ℝ)) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(n₁ : ℝ)) * (2 : ℝ) ^ (-(n₂ : ℝ)) *
                (2 : ℝ) ^ ((ℓ : ℝ) * c) * (M_real ^ c_max * (2 : ℝ) ^ (-c_k k * E_w)) *
                (C_prod * (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂)) *
                (2 * (2 : ℝ) ^ ((j : ℝ) * a_k k)) * (2 * (2 : ℝ) ^ ((m : ℝ) * b_k k))) := by
            have hn_nonneg : 0 ≤ (2 : ℝ) ^ (-(n₁ : ℝ)) * (2 : ℝ) ^ (-(n₂ : ℝ)) := by positivity
            have hM_nonneg : 0 ≤ M_real ^ c_max * (2 : ℝ) ^ (-c_k k * E_w) := by positivity
            have hC_nonneg : 0 ≤ C_prod * (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂) := by
              positivity
            have hJA_nonneg : 0 ≤ 2 * (2 : ℝ) ^ ((j : ℝ) * a_k k) := by positivity
            have hMB_nonneg : 0 ≤ 2 * (2 : ℝ) ^ ((m : ℝ) * b_k k) := by positivity
            have hL_nonneg : 0 ≤ (2 : ℝ) ^ ((ℓ : ℝ) * c) := by positivity
            rw [hCk_eq k]
            calc ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c)) *
                  (ENNReal.ofReal ((2 : ℝ) ^ (-(n₁ : ℝ))) * ENNReal.ofReal ((2 : ℝ) ^ (-(n₂ : ℝ))) *
                    R₁ ((2 : ℝ) ^ (j : ℝ)) * R₂ ((2 : ℝ) ^ (m : ℝ)) *
                    (ENNReal.ofReal (M_real ^ c_max * (2 : ℝ) ^ (-c_k k * E_w)) *
                      (ENNReal.ofReal (C_prod * (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂)) *
                        ENNReal.ofReal (2 * (2 : ℝ) ^ ((j : ℝ) * a_k k)) *
                        ENNReal.ofReal (2 * (2 : ℝ) ^ ((m : ℝ) * b_k k)))))
                = R₁ ((2 : ℝ) ^ (j : ℝ)) * R₂ ((2 : ℝ) ^ (m : ℝ)) *
                    (ENNReal.ofReal ((2 : ℝ) ^ (-(n₁ : ℝ))) *
                      ENNReal.ofReal ((2 : ℝ) ^ (-(n₂ : ℝ))) *
                      ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c)) *
                      ENNReal.ofReal (M_real ^ c_max * (2 : ℝ) ^ (-c_k k * E_w)) *
                      ENNReal.ofReal (C_prod * (2 : ℝ) ^ ((a_k k - a) * ζ₁ + (b_k k - b) * ζ₂)) *
                      ENNReal.ofReal (2 * (2 : ℝ) ^ ((j : ℝ) * a_k k)) *
                      ENNReal.ofReal (2 * (2 : ℝ) ^ ((m : ℝ) * b_k k))) := by ring
              _ = _ := by
                  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
                    ← ENNReal.ofReal_mul hn_nonneg,
                    ← ENNReal.ofReal_mul (mul_nonneg hn_nonneg hL_nonneg),
                    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hn_nonneg hL_nonneg) hM_nonneg),
                    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hn_nonneg hL_nonneg)
                      hM_nonneg) hC_nonneg),
                    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn_nonneg
                      hL_nonneg) hM_nonneg) hC_nonneg) hJA_nonneg)]
        _ ≤ R₁ ((2 : ℝ) ^ (j : ℝ)) * R₂ ((2 : ℝ) ^ (m : ℝ)) *
              ENNReal.ofReal ((4 * M_real ^ c_max * C_prod) *
                ((2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-η * |W₁|) *
                  (2 : ℝ) ^ ((m : ℝ) * b) * (2 : ℝ) ^ (-η * |W₂|) *
                  (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₁ : ℝ)) *
                  (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₂ : ℝ)))) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hreal_le)
        _ = (ENNReal.ofReal (4 * M_real ^ c_max * C_prod) *
              (U j * ENNReal.ofReal ((2 : ℝ) ^ (-η * |W₁|)))) *
              (V m * ENNReal.ofReal ((2 : ℝ) ^ (-η * |W₂|))) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₁ : ℝ))) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₂ : ℝ))) := by
            have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-η * |W₁|) *
                (2 : ℝ) ^ ((m : ℝ) * b) * (2 : ℝ) ^ (-η * |W₂|) *
                (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₁ : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₂ : ℝ)) := by
              positivity
            have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-η * |W₁|) *
                (2 : ℝ) ^ ((m : ℝ) * b) * (2 : ℝ) ^ (-η * |W₂|) *
                (2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₁ : ℝ)) := by positivity
            have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-η * |W₁|) *
                (2 : ℝ) ^ ((m : ℝ) * b) * (2 : ℝ) ^ (-η * |W₂|) := by positivity
            have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-η * |W₁|) *
                (2 : ℝ) ^ ((m : ℝ) * b) := by positivity
            have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) * a) * (2 : ℝ) ^ (-η * |W₁|) := by positivity
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2,
              ENNReal.ofReal_mul h3, ENNReal.ofReal_mul h4,
              ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
            dsimp [U, V]; ring
    refine (tsum_le_tsum hterm).trans_eq ?_
    rw [tsum_prod4_mul
      (fun j : ℤ ↦ ENNReal.ofReal (4 * M_real ^ c_max * C_prod) *
        (U j * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(j : ℝ) - (ℓ : ℝ) * ξ₁ + ζ₁|))))
      (fun m : ℤ ↦ V m * ENNReal.ofReal ((2 : ℝ) ^ (-η * |(m : ℝ) - (ℓ : ℝ) * ξ₂ + ζ₂|)))
      (fun n₁ : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₁ : ℝ))))
      (fun n₂ : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(1 / 2 : ℝ) * (n₂ : ℝ)))),
      ENNReal.tsum_mul_left, htsum_half]
    have hS2 : S_N * S_N = ENNReal.ofReal (S_N.toReal * S_N.toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hSN_top]
      rw [← ENNReal.ofReal_mul hSN_pos.le]
    calc (ENNReal.ofReal (4 * M_real ^ c_max * C_prod) * U_tilde ℓ) * V_tilde ℓ * S_N * S_N
        = (ENNReal.ofReal (4 * M_real ^ c_max * C_prod) * (S_N * S_N)) *
            (U_tilde ℓ * V_tilde ℓ) := by ring
      _ = ENNReal.ofReal (C_piece * C_prod) * (U_tilde ℓ * V_tilde ℓ) := by
          rw [hS2, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; dsimp [C_piece]; ring
  calc eLorentzNorm H r α ν
      ≤ ENNReal.ofReal ((2 : ℝ) ^ c) *
          dyadicSeqNorm (fun ℓ : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((ℓ : ℝ) * c)) *
            ν.decreasingRearrangement (‖H ·‖ₑ) ((2 : ℝ) ^ (ℓ : ℝ))) α :=
        eLorentzNorm_le_dyadicSeqNorm H hr0 hα0 ν
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ c) *
          (ENNReal.ofReal (C_piece * C_prod) *
            dyadicSeqNorm (fun ℓ ↦ U_tilde ℓ * V_tilde ℓ) α) :=
        mul_le_mul' le_rfl
          ((dyadicSeqNorm_mono hpt_ℓ α).trans_eq (dyadicSeqNorm_const_mul _ _ hα0))
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ c) *
          (ENNReal.ofReal (C_piece * C_prod) *
            (dyadicSeqNorm U_tilde α₁ * dyadicSeqNorm V_tilde α₂)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (dyadicSeqNorm_mul_le U_tilde V_tilde hα₁0 hα₂0 hα0 hα))
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ c) *
          (ENNReal.ofReal (C_piece * C_prod) *
            ((ENNReal.ofReal C_K1 *
                (ENNReal.ofReal ((2 : ℝ) ^ (a + (α₁⁻¹).toReal)) * eLorentzNorm f p α₁ μ₁)) *
              (ENNReal.ofReal C_K2 *
                (ENNReal.ofReal ((2 : ℝ) ^ (b + (α₂⁻¹).toReal)) * eLorentzNorm g q α₂ μ₂)))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul'
          ((hCK1 ζ₁ U).trans (mul_le_mul' le_rfl
            (dyadicSeqNorm_le_eLorentzNorm f hp0 hα₁0 μ₁)))
          ((hCK2 ζ₂ V).trans (mul_le_mul' le_rfl
            (dyadicSeqNorm_le_eLorentzNorm g hq0 hα₂0 μ₂)))))
    _ = ENNReal.ofReal (C * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) *
          eLorentzNorm f p α₁ μ₁ * eLorentzNorm g q α₂ μ₂ := by
        have hC_eq : ENNReal.ofReal ((2 : ℝ) ^ c) * ENNReal.ofReal (C_piece * C_prod) *
            ENNReal.ofReal C_K1 * ENNReal.ofReal ((2 : ℝ) ^ (a + (α₁⁻¹).toReal)) *
            ENNReal.ofReal C_K2 * ENNReal.ofReal ((2 : ℝ) ^ (b + (α₂⁻¹).toReal)) =
            ENNReal.ofReal (C * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [C, C_prod]; ring
        rw [← hC_eq]; ring


/-- **Three-point bilinear Lorentz interpolation for nonnegative subadditive-dominated operators
(`\label{lem:convex-hull-surface}`, Grafakos *Modern Fourier Analysis* 7.2.2):**
if all three 2D reciprocal coordinate projections `(1/p_k, 1/q_k)`, `(1/p_k, 1/r_k)`,
`(1/q_k, 1/r_k)` are non-collinear and `(1/p, 1/q, 1/r)` lies in the open simplex with barycentric
weights `θ_k > 0`, then any operator `T` dominated by a countably subadditive nonnegative
extension `eT` and satisfying restricted weak-type `(p_k, q_k, r_k)` bounds maps
`L^{p, α₁}(μ₁) × L^{q, α₂}(μ₂)` into `L^{r, α}(ν)` (`α⁻¹ = α₁⁻¹ + α₂⁻¹`) with norm constant
`C * C_0^{θ_0} * C_1^{θ_1} * C_2^{θ_2}`, where `C > 0` depends only on the exponents and `θ`. -/
theorem exists_eLorentzNorm_bilinear_of_nonneg_subadditive.{u₁, u₂, u₃}
    {p_k q_k r_k : Fin 3 → ℝ≥0∞} {p q r : ℝ≥0∞} {θ : Fin 3 → ℝ} {α₁ α₂ α : ℝ≥0∞}
    (hp_k : ∀ k, 1 ≤ p_k k) (hq_k : ∀ k, 1 ≤ q_k k)
    (hr_k0 : ∀ k, r_k k ≠ 0) (hr_ktop : ∀ k, r_k k ≠ ∞)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0)
    (hθ_pos : ∀ k, 0 < θ k) (hθ_sum : θ 0 + θ 1 + θ 2 = 1)
    (hp_bary : (p⁻¹).toReal = ∑ k, θ k * ((p_k k)⁻¹).toReal)
    (hq_bary : (q⁻¹).toReal = ∑ k, θ k * ((q_k k)⁻¹).toReal)
    (hr_bary : (r⁻¹).toReal = ∑ k, θ k * ((r_k k)⁻¹).toReal)
    (hnc_pq : AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((q_k 0)⁻¹).toReal)
      (((p_k 1)⁻¹).toReal, ((q_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((q_k 2)⁻¹).toReal))
    (hnc_pr : AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
      (((p_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal))
    (hnc_qr : AreThreePointsNoncollinear2D (((q_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
      (((q_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((q_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal))
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα0 : α ≠ 0) (hα : α⁻¹ = α₁⁻¹ + α₂⁻¹) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X₁ : Type u₁} {X₂ : Type u₂} {Y : Type u₃}
        [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y]
        (μ₁ : Measure X₁) (μ₂ : Measure X₂) (ν : Measure Y)
        (T : (X₁ → ℝ) → (X₂ → ℝ) → Y → ℝ)
        (eT : (X₁ → ℝ≥0∞) → (X₂ → ℝ≥0∞) → Y → ℝ≥0∞) (C_k : Fin 3 → ℝ),
        (∀ f g y, ‖T f g y‖ₑ ≤ eT (fun x ↦ ‖f x‖ₑ) (fun z ↦ ‖g z‖ₑ) y) →
        (∀ {u₁ u₂ : X₁ → ℝ≥0∞} {v₁ v₂ : X₂ → ℝ≥0∞},
          u₁ =ᵐ[μ₁] u₂ → v₁ =ᵐ[μ₂] v₂ → eT u₁ v₁ =ᵐ[ν] eT u₂ v₂) →
        (∀ {u₁ u₂ : X₁ → ℝ≥0∞} {v₁ v₂ : X₂ → ℝ≥0∞},
          (∀ x, u₁ x ≤ u₂ x) → (∀ z, v₁ z ≤ v₂ z) → ∀ y, eT u₁ v₁ y ≤ eT u₂ v₂ y) →
        (∀ v, eT 0 v =ᵐ[ν] 0) → (∀ u, eT u 0 =ᵐ[ν] 0) →
        (∀ {a b : ℝ≥0∞}, a ≠ ∞ → b ≠ ∞ → ∀ (A : Set X₁) (B : Set X₂),
          MeasurableSet A → μ₁ A < ∞ → MeasurableSet B → μ₂ B < ∞ →
          eT (fun x ↦ a * A.indicator 1 x) (fun z ↦ b * B.indicator 1 z) ≤ᵐ[ν]
            fun y ↦ a * b * ‖T (A.indicator 1) (B.indicator 1) y‖ₑ) →
        (∀ (u : ℤ → X₁ → ℝ≥0∞) (v : ℤ → X₂ → ℝ≥0∞),
          (∀ j, Measurable (u j)) → (∀ m, Measurable (v m)) →
          eT (fun x ↦ ∑' j, u j x) (fun z ↦ ∑' m, v m z) ≤ᵐ[ν]
            fun y ↦ ∑' j, ∑' m, eT (u j) (v m) y) →
        (∀ k, IsBilinearRestrictedWeakType μ₁ μ₂ ν T (p_k k) (q_k k) (r_k k) (C_k k)) →
        ∀ (f : X₁ → ℝ) (g : X₂ → ℝ),
          AEStronglyMeasurable f μ₁ → AEStronglyMeasurable g μ₂ →
          eLorentzNorm (T f g) r α ν ≤
            ENNReal.ofReal (C * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) *
              eLorentzNorm f p α₁ μ₁ * eLorentzNorm g q α₂ μ₂ := by
  obtain ⟨⟨⟨hp0, hptop, hq0, hqtop⟩, _, _⟩, C, hC_pos, hcore⟩ :=
    eLorentzNorm_le_of_dyadic_pieces.{u₁, u₂, u₃} hp_k hq_k hr_k0 hr_ktop hp hq hr0
      hθ_pos hθ_sum hp_bary hq_bary hr_bary hnc_pq hnc_pr hnc_qr hα₁0 hα₂0 hα0 hα
  refine ⟨C, hC_pos, fun {X₁ X₂ Y} _ _ _ μ₁ μ₂ ν T eT C_k hdom hcongr hmono hzero_l hzero_r hind
    htsum hT_rwk f g hf hg ↦ ?_⟩
  have hae_mono : ∀ {u₁ u₂ : X₁ → ℝ≥0∞} {v₁ v₂ : X₂ → ℝ≥0∞},
      u₁ ≤ᵐ[μ₁] u₂ → v₁ ≤ᵐ[μ₂] v₂ → eT u₁ v₁ ≤ᵐ[ν] eT u₂ v₂ := fun {u₁ u₂ v₁ v₂} hu hv ↦ by
    have h1 : ∀ y, eT u₁ v₁ y ≤ eT (fun x ↦ u₁ x ⊔ u₂ x) (fun z ↦ v₁ z ⊔ v₂ z) y :=
      hmono (fun _ ↦ le_sup_left) (fun _ ↦ le_sup_left)
    have h2 : eT (fun x ↦ u₁ x ⊔ u₂ x) (fun z ↦ v₁ z ⊔ v₂ z) =ᵐ[ν] eT u₂ v₂ :=
      hcongr (hu.mono fun _ hx ↦ sup_eq_right.mpr hx) (hv.mono fun _ hz ↦ sup_eq_right.mpr hz)
    filter_upwards [h2] with y hy using (h1 y).trans_eq hy
  rcases eq_or_ne (eLorentzNorm f p α₁ μ₁) 0 with hf0 | hf0
  · have hf_ae : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ₁] 0 :=
      (ae_zero_of_eLorentzNorm_eq_zero hp0 hα₁0 hf0).mono fun x hx ↦ by simp [hx]
    have hT0 : T f g =ᵐ[ν] 0 := by
      filter_upwards [hcongr hf_ae Filter.EventuallyEq.rfl, hzero_l (fun z ↦ ‖g z‖ₑ)] with y hy1 hy2
      exact eNorm_eq_zero.mp (le_antisymm ((hdom f g y).trans_eq (hy1.trans hy2)) bot_le)
    simp [hf0, eLorentzNorm_congr_ae hT0]
  rcases eq_or_ne (eLorentzNorm g q α₂ μ₂) 0 with hg0 | hg0
  · have hg_ae : (fun z ↦ ‖g z‖ₑ) =ᵐ[μ₂] 0 :=
      (ae_zero_of_eLorentzNorm_eq_zero hq0 hα₂0 hg0).mono fun z hz ↦ by simp [hz]
    have hT0 : T f g =ᵐ[ν] 0 := by
      filter_upwards [hcongr Filter.EventuallyEq.rfl hg_ae, hzero_r (fun x ↦ ‖f x‖ₑ)] with y hy1 hy2
      exact eNorm_eq_zero.mp (le_antisymm ((hdom f g y).trans_eq (hy1.trans hy2)) bot_le)
    simp [hg0, eLorentzNorm_congr_ae hT0]
  have hC_pos' : 0 < ENNReal.ofReal (C * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) := by
    have h0 := ((isBilinearRestrictedWeakType_iff _ _ _ _ _ _ _ _).mp (hT_rwk 0)).1
    have h1 := ((isBilinearRestrictedWeakType_iff _ _ _ _ _ _ _ _).mp (hT_rwk 1)).1
    have h2 := ((isBilinearRestrictedWeakType_iff _ _ _ _ _ _ _ _).mp (hT_rwk 2)).1
    exact ENNReal.ofReal_pos.mpr (by positivity)
  rcases eq_or_ne (eLorentzNorm f p α₁ μ₁) ∞ with hftop | hftop
  · rw [hftop, ENNReal.mul_top hC_pos'.ne', ENNReal.top_mul hg0]; exact le_top
  rcases eq_or_ne (eLorentzNorm g q α₂ μ₂) ∞ with hgtop | hgtop
  · rw [hgtop, ENNReal.mul_top (mul_ne_zero hC_pos'.ne' hf0)]; exact le_top
  set f₀ : X₁ → ℝ := hf.mk f
  set g₀ : X₂ → ℝ := hg.mk g
  have hf₀_norm : eLorentzNorm f₀ p α₁ μ₁ < ∞ := by
    rw [← eLorentzNorm_congr_ae hf.ae_eq_mk]; exact hftop.lt_top
  have hg₀_norm : eLorentzNorm g₀ q α₂ μ₂ < ∞ := by
    rw [← eLorentzNorm_congr_ae hg.ae_eq_mk]; exact hgtop.lt_top
  obtain ⟨hE, hf₀_le⟩ := ae_le_tsum_rearrangement_slices μ₁ hf.stronglyMeasurable_mk.measurable
    hp0 hptop hα₁0 hf₀_norm
  obtain ⟨hF, hg₀_le⟩ := ae_le_tsum_rearrangement_slices μ₂ hg.stronglyMeasurable_mk.measurable
    hq0 hqtop hα₂0 hg₀_norm
  set R₁ := μ₁.decreasingRearrangement (‖f₀ ·‖ₑ)
  set R₂ := μ₂.decreasingRearrangement (‖g₀ ·‖ₑ)
  have hR₁_eq : R₁ = μ₁.decreasingRearrangement (‖f ·‖ₑ) :=
    μ₁.decreasingRearrangement_congr_ae
      (hf.ae_eq_mk.symm.mono fun _ hx ↦ congrArg eNorm hx)
  have hR₂_eq : R₂ = μ₂.decreasingRearrangement (‖g ·‖ₑ) :=
    μ₂.decreasingRearrangement_congr_ae
      (hg.ae_eq_mk.symm.mono fun _ hz ↦ congrArg eNorm hz)
  set E : ℤ → Set X₁ := fun j ↦
    {x | R₁ ((2 : ℝ) ^ ((j : ℝ) + 1)) < ‖f₀ x‖ₑ ∧ ‖f₀ x‖ₑ ≤ R₁ ((2 : ℝ) ^ (j : ℝ))}
  set F : ℤ → Set X₂ := fun m ↦
    {z | R₂ ((2 : ℝ) ^ ((m : ℝ) + 1)) < ‖g₀ z‖ₑ ∧ ‖g₀ z‖ₑ ≤ R₂ ((2 : ℝ) ^ (m : ℝ))}
  have hu_meas : ∀ j : ℤ, Measurable (fun x ↦ R₁ ((2 : ℝ) ^ (j : ℝ)) * (E j).indicator 1 x) :=
    fun j ↦ measurable_const.mul (measurable_const.indicator (hE j).2.1)
  have hv_meas : ∀ m : ℤ, Measurable (fun z ↦ R₂ ((2 : ℝ) ^ (m : ℝ)) * (F m).indicator 1 z) :=
    fun m ↦ measurable_const.mul (measurable_const.indicator (hF m).2.1)
  have hpiece_ae : ∀ p : ℤ × ℤ,
      eT (fun x ↦ R₁ ((2 : ℝ) ^ (p.1 : ℝ)) * (E p.1).indicator 1 x)
        (fun z ↦ R₂ ((2 : ℝ) ^ (p.2 : ℝ)) * (F p.2).indicator 1 z) ≤ᵐ[ν]
      fun y ↦ R₁ ((2 : ℝ) ^ (p.1 : ℝ)) * R₂ ((2 : ℝ) ^ (p.2 : ℝ)) *
        ‖T ((E p.1).indicator 1) ((F p.2).indicator 1) y‖ₑ := fun ⟨j, m⟩ ↦
    hind (hE j).1 (hF m).1 (E j) (F m) (hE j).2.1 ((hE j).2.2.trans_lt ENNReal.ofReal_lt_top)
      (hF m).2.1 ((hF m).2.2.trans_lt ENNReal.ofReal_lt_top)
  have hall_ae : ∀ᵐ y ∂ν, ∀ j m : ℤ,
      eT (fun x ↦ R₁ ((2 : ℝ) ^ (j : ℝ)) * (E j).indicator 1 x)
        (fun z ↦ R₂ ((2 : ℝ) ^ (m : ℝ)) * (F m).indicator 1 z) y ≤
      R₁ ((2 : ℝ) ^ (j : ℝ)) * R₂ ((2 : ℝ) ^ (m : ℝ)) *
        ‖T ((E j).indicator 1) ((F m).indicator 1) y‖ₑ := by
    have hall : ∀ᵐ y ∂ν, ∀ p : ℤ × ℤ,
        eT (fun x ↦ R₁ ((2 : ℝ) ^ (p.1 : ℝ)) * (E p.1).indicator 1 x)
          (fun z ↦ R₂ ((2 : ℝ) ^ (p.2 : ℝ)) * (F p.2).indicator 1 z) y ≤
        R₁ ((2 : ℝ) ^ (p.1 : ℝ)) * R₂ ((2 : ℝ) ^ (p.2 : ℝ)) *
          ‖T ((E p.1).indicator 1) ((F p.2).indicator 1) y‖ₑ := ae_all_iff.mpr hpiece_ae
    exact hall.mono fun y hy j m ↦ hy (j, m)
  set σ : ℕ → ℝ≥0∞ := fun n ↦ if n = 0 then 1 else 0
  have hσ : ∀ n, σ n ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) := fun n ↦ by
    rcases n with _ | n <;> simp [σ]
  have hdom_core : (fun y ↦ ‖T f g y‖ₑ) ≤ᵐ[ν] fun y ↦ ∑' x : (ℤ × ℤ) × (ℕ × ℕ),
      σ x.2.1 * σ x.2.2 *
        μ₁.decreasingRearrangement (‖f ·‖ₑ) ((2 : ℝ) ^ (x.1.1 : ℝ)) *
        μ₂.decreasingRearrangement (‖g ·‖ₑ) ((2 : ℝ) ^ (x.1.2 : ℝ)) *
        ‖T ((E x.1.1).indicator 1) ((F x.1.2).indicator 1) y‖ₑ := by
    have hf_le : (fun x ↦ ‖f x‖ₑ) ≤ᵐ[μ₁]
        fun x ↦ ∑' j : ℤ, R₁ ((2 : ℝ) ^ (j : ℝ)) * (E j).indicator 1 x := by
      filter_upwards [hf.ae_eq_mk, hf₀_le] with x hx1 hx2
      exact (congrArg eNorm hx1).trans_le hx2
    have hg_le : (fun z ↦ ‖g z‖ₑ) ≤ᵐ[μ₂]
        fun z ↦ ∑' m : ℤ, R₂ ((2 : ℝ) ^ (m : ℝ)) * (F m).indicator 1 z := by
      filter_upwards [hg.ae_eq_mk, hg₀_le] with z hz1 hz2
      exact (congrArg eNorm hz1).trans_le hz2
    filter_upwards [hae_mono hf_le hg_le, htsum _ _ hu_meas hv_meas, hall_ae] with y hy1 hy2 hy3
    refine ((hdom f g y).trans (hy1.trans hy2)).trans ?_
    calc (∑' j : ℤ, ∑' m : ℤ,
            eT (fun x ↦ R₁ ((2 : ℝ) ^ (j : ℝ)) * (E j).indicator 1 x)
              (fun z ↦ R₂ ((2 : ℝ) ^ (m : ℝ)) * (F m).indicator 1 z) y)
        ≤ ∑' j : ℤ, ∑' m : ℤ, R₁ ((2 : ℝ) ^ (j : ℝ)) * R₂ ((2 : ℝ) ^ (m : ℝ)) *
            ‖T ((E j).indicator 1) ((F m).indicator 1) y‖ₑ :=
          tsum_le_tsum fun j ↦ tsum_le_tsum fun m ↦ hy3 j m
      _ = ∑' q : ℤ × ℤ, R₁ ((2 : ℝ) ^ (q.1 : ℝ)) * R₂ ((2 : ℝ) ^ (q.2 : ℝ)) *
            ‖T ((E q.1).indicator 1) ((F q.2).indicator 1) y‖ₑ :=
          (tsum_prod (f := fun j m : ℤ ↦ R₁ ((2 : ℝ) ^ (j : ℝ)) *
            R₂ ((2 : ℝ) ^ (m : ℝ)) * ‖T ((E j).indicator 1) ((F m).indicator 1) y‖ₑ)).symm
      _ ≤ ∑' x : (ℤ × ℤ) × (ℕ × ℕ), σ x.2.1 * σ x.2.2 *
            μ₁.decreasingRearrangement (‖f ·‖ₑ) ((2 : ℝ) ^ (x.1.1 : ℝ)) *
            μ₂.decreasingRearrangement (‖g ·‖ₑ) ((2 : ℝ) ^ (x.1.2 : ℝ)) *
            ‖T ((E x.1.1).indicator 1) ((F x.1.2).indicator 1) y‖ₑ := by
          rw [tsum_prod (f := fun (q : ℤ × ℤ) (r : ℕ × ℕ) ↦ σ r.1 * σ r.2 *
            μ₁.decreasingRearrangement (‖f ·‖ₑ) ((2 : ℝ) ^ (q.1 : ℝ)) *
            μ₂.decreasingRearrangement (‖g ·‖ₑ) ((2 : ℝ) ^ (q.2 : ℝ)) *
            ‖T ((E q.1).indicator 1) ((F q.2).indicator 1) y‖ₑ)]
          refine tsum_le_tsum fun q ↦ ?_
          have h00 := le_tsum (fun r : ℕ × ℕ ↦ σ r.1 * σ r.2 *
            μ₁.decreasingRearrangement (‖f ·‖ₑ) ((2 : ℝ) ^ (q.1 : ℝ)) *
            μ₂.decreasingRearrangement (‖g ·‖ₑ) ((2 : ℝ) ^ (q.2 : ℝ)) *
            ‖T ((E q.1).indicator 1) ((F q.2).indicator 1) y‖ₑ) (0, 0)
          simpa [σ, hR₁_eq, hR₂_eq] using h00
  exact hcore μ₁ μ₂ ν T C_k hT_rwk f g (T f g) σ (fun j _ ↦ E j) (fun m _ ↦ F m)
    hσ (fun j _ ↦ ⟨(hE j).2.1, (hE j).2.2⟩) (fun m _ ↦ ⟨(hF m).2.1, (hF m).2.2⟩) hdom_core

/-- **Three-point bilinear Lorentz interpolation for `bilinearBesselPotential`
(`\label{lem:convex-hull-surface}` specialized to `𝒥_s`):**
under the repaired 2D non-collinearity of all three reciprocal coordinate projections and open
simplex barycentric conditions, restricted weak-type `(p_k, q_k, r_k)` bounds on
`bilinearBesselPotential s` (`s > 0`) imply strong Lorentz boundedness
`L^{p, α₁}(E) × L^{q, α₂}(E) → L^{r, α}(E)` (`α⁻¹ = α₁⁻¹ + α₂⁻¹`) on all a.e.-strongly
measurable inputs `f, g : E → ℝ`. -/
theorem bilinearBesselPotential_three_point_lorentz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs : 0 < s)
    {p_k q_k r_k : Fin 3 → ℝ≥0∞} {p q r : ℝ≥0∞} {θ : Fin 3 → ℝ} {α₁ α₂ α : ℝ≥0∞}
    (hp_k : ∀ k, 1 ≤ p_k k) (hq_k : ∀ k, 1 ≤ q_k k)
    (hr_k0 : ∀ k, r_k k ≠ 0) (hr_ktop : ∀ k, r_k k ≠ ∞)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0)
    (hθ_pos : ∀ k, 0 < θ k) (hθ_sum : θ 0 + θ 1 + θ 2 = 1)
    (hp_bary : (p⁻¹).toReal = ∑ k, θ k * ((p_k k)⁻¹).toReal)
    (hq_bary : (q⁻¹).toReal = ∑ k, θ k * ((q_k k)⁻¹).toReal)
    (hr_bary : (r⁻¹).toReal = ∑ k, θ k * ((r_k k)⁻¹).toReal)
    (hnc_pq : AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((q_k 0)⁻¹).toReal)
      (((p_k 1)⁻¹).toReal, ((q_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((q_k 2)⁻¹).toReal))
    (hnc_pr : AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
      (((p_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal))
    (hnc_qr : AreThreePointsNoncollinear2D (((q_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
      (((q_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((q_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal))
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα0 : α ≠ 0) (hα : α⁻¹ = α₁⁻¹ + α₂⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (C_k : Fin 3 → ℝ),
      (∀ k, IsBilinearRestrictedWeakType (volume : Measure E) volume volume
        (bilinearBesselPotential s) (p_k k) (q_k k) (r_k k) (C_k k)) →
      ∀ (f g : E → ℝ), AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
        eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
          ENNReal.ofReal (C * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) *
            eLorentzNorm f p α₁ volume * eLorentzNorm g q α₂ volume := by
  obtain ⟨C, hC_pos, hinterp⟩ := exists_eLorentzNorm_bilinear_of_nonneg_subadditive
    hp_k hq_k hr_k0 hr_ktop hp hq hr0 hθ_pos hθ_sum hp_bary hq_bary hr_bary
    hnc_pq hnc_pr hnc_qr hα₁0 hα₂0 hα0 hα
  refine ⟨C, hC_pos, fun C_k hT_rwk f g hf hg ↦ hinterp volume volume volume
    (bilinearBesselPotential s) (eBilinearBesselPotential s) C_k
    (enorm_bilinearBesselPotential_le_eBilinearBesselPotential hs)
    (fun hu hv ↦ eBilinearBesselPotential_congr_ae s hu hv)
    (fun hu hv x ↦ by
      rw [eBilinearBesselPotential_def, eBilinearBesselPotential_def]
      exact lintegral_mono fun y ↦ mul_le_mul' (mul_le_mul' le_rfl (hu _)) (hv _))
    (fun v ↦ Filter.Eventually.of_forall fun x ↦ by simp [eBilinearBesselPotential_def])
    (fun u ↦ Filter.Eventually.of_forall fun x ↦ by simp [eBilinearBesselPotential_def])
    (fun {a b} ha hb A B hA _ hB _ ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    (fun u v hu hv ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    hT_rwk f g hf hg⟩
  · have hint : Integrable (fun y : E ↦ besselKernel s y *
        (A.indicator (1 : E → ℝ)) (x - y) * (B.indicator (1 : E → ℝ)) (x + y)) volume := by
      refine (integrable_besselKernel (E := E) hs).mono' ?_ ?_
      · exact (((integrable_besselKernel (E := E) hs).aestronglyMeasurable.mul
          ((stronglyMeasurable_const.indicator hA).comp_measurable
            (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
          ((stronglyMeasurable_const.indicator hB).comp_measurable
            (measurable_const.add measurable_id)).aestronglyMeasurable)
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        have h1 : |(A.indicator (1 : E → ℝ)) (x - y)| ≤ 1 := by
          by_cases h : x - y ∈ A <;> simp [h]
        have h2 : |(B.indicator (1 : E → ℝ)) (x + y)| ≤ 1 := by
          by_cases h : x + y ∈ B <;> simp [h]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (besselKernel_nonneg hs y)]
        calc besselKernel s y * |(A.indicator (1 : E → ℝ)) (x - y)| *
              |(B.indicator (1 : E → ℝ)) (x + y)|
            ≤ besselKernel s y * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (besselKernel_nonneg hs y)) h2
                (abs_nonneg _) (mul_nonneg (besselKernel_nonneg hs y) zero_le_one)
          _ = besselKernel s y := by ring
    have hnonnegA : ∀ z, 0 ≤ (A.indicator (1 : E → ℝ)) z := fun z ↦ by
      by_cases h : z ∈ A <;> simp [h]
    have hnonnegB : ∀ z, 0 ≤ (B.indicator (1 : E → ℝ)) z := fun z ↦ by
      by_cases h : z ∈ B <;> simp [h]
    have hofReal := ofReal_bilinearBesselPotential_eq_eBilinearBesselPotential hs hnonnegA hnonnegB
      x hint
    have hA_eq : (fun z : E ↦ ENNReal.ofReal ((A.indicator (1 : E → ℝ)) z)) =
        A.indicator (1 : E → ℝ≥0∞) := by ext z; by_cases h : z ∈ A <;> simp [h]
    have hB_eq : (fun z : E ↦ ENNReal.ofReal ((B.indicator (1 : E → ℝ)) z)) =
        B.indicator (1 : E → ℝ≥0∞) := by ext z; by_cases h : z ∈ B <;> simp [h]
    rw [hA_eq, hB_eq] at hofReal
    rw [eBilinearBesselPotential_def]
    have hpull : (∫⁻ y : E, ENNReal.ofReal (besselKernel s y) *
        (a * (A.indicator (1 : E → ℝ≥0∞)) (x - y)) *
        (b * (B.indicator (1 : E → ℝ≥0∞)) (x + y))) =
        a * b * eBilinearBesselPotential s (A.indicator 1) (B.indicator 1) x := by
      rw [eBilinearBesselPotential_def, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ha hb)]
      exact lintegral_congr fun y ↦ by ring
    dsimp only
    rw [hpull, ← hofReal,
      Real.eNorm_eq_ofReal (bilinearBesselPotential_nonneg hs hnonnegA hnonnegB x)]
  · have hk := (integrable_besselKernel (E := E) hs).aemeasurable.ennreal_ofReal
    set K : E → ℝ≥0∞ := hk.mk (fun y : E ↦ ENNReal.ofReal (besselKernel s y))
    have hK_meas : Measurable K := hk.measurable_mk
    have hlhs : eBilinearBesselPotential s (fun z ↦ ∑' j, u j z) (fun z ↦ ∑' m, v m z) x =
        ∫⁻ y : E, ∑' j : ℤ, ∑' m : ℤ, K y * u j (x - y) * v m (x + y) := by
      rw [eBilinearBesselPotential_def]
      refine lintegral_congr_ae (hk.ae_eq_mk.mono fun y hy ↦ ?_)
      change ENNReal.ofReal (besselKernel s y) * (∑' j, u j (x - y)) * (∑' m, v m (x + y)) = _
      have hy' : ENNReal.ofReal (besselKernel s y) = K y := hy
      calc ENNReal.ofReal (besselKernel s y) * (∑' j, u j (x - y)) * (∑' m, v m (x + y))
          = (K y * ∑' j : ℤ, u j (x - y)) * ∑' m : ℤ, v m (x + y) := by rw [hy']
        _ = (∑' j : ℤ, K y * u j (x - y)) * ∑' m : ℤ, v m (x + y) := by
            rw [ENNReal.tsum_mul_left]
        _ = ∑' j : ℤ, (K y * u j (x - y)) * ∑' m : ℤ, v m (x + y) := by
            rw [ENNReal.tsum_mul_right]
        _ = ∑' j : ℤ, ∑' m : ℤ, K y * u j (x - y) * v m (x + y) :=
            tsum_congr fun j ↦ ENNReal.tsum_mul_left.symm
    have hrhs : ∀ j m : ℤ, eBilinearBesselPotential s (u j) (v m) x =
        ∫⁻ y : E, K y * u j (x - y) * v m (x + y) := fun j m ↦ by
      rw [eBilinearBesselPotential_def]
      exact lintegral_congr_ae (hk.ae_eq_mk.mono fun y hy ↦ by
        change ENNReal.ofReal (besselKernel s y) * u j (x - y) * v m (x + y) = _
        have hy' : ENNReal.ofReal (besselKernel s y) = K y := hy
        rw [hy'])
    have hm_jm : ∀ j m : ℤ, Measurable (fun y : E ↦ K y * u j (x - y) * v m (x + y)) :=
      fun j m ↦ (hK_meas.mul ((hu j).comp (measurable_const.sub measurable_id))).mul
        ((hv m).comp (measurable_const.add measurable_id))
    dsimp only
    rw [hlhs, lintegral_tsum fun j ↦ (Measurable.tsum fun m ↦ hm_jm j m).aemeasurable]
    exact le_of_eq (tsum_congr fun j ↦
      (lintegral_tsum fun m ↦ (hm_jm j m).aemeasurable).trans
        (tsum_congr fun m ↦ (hrhs j m).symm))

private lemma exists_nonneg_simpleFunc_dyadic_bits {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u : SimpleFunc X ℝ} (hu_nn : ∀ x, 0 ≤ u x) {p α : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞) (hα0 : α ≠ 0) (hutop : eLorentzNorm u p α μ < ∞) :
    ∃ (Ju : Finset ℤ) (A_bit : ℤ → ℕ → Set X) (c_u : SimpleFunc X ℝ → ℝ → ℕ → ℝ),
      (∀ j n, MeasurableSet (A_bit j n) ∧
        μ (A_bit j n) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) + 1))) ∧
      (∀ j : ℤ, μ.decreasingRearrangement (‖(u : X → ℝ) ·‖ₑ) ((2 : ℝ) ^ (j : ℝ)) ≠ ∞) ∧
      (let S := u.range.filter (fun c ↦ c ≠ 0 ∧ μ ((u : X → ℝ) ⁻¹' {c}) ≠ 0)
       let r_u : ℤ → ℝ := fun j ↦
         (μ.decreasingRearrangement (‖(u : X → ℝ) ·‖ₑ) ((2 : ℝ) ^ (j : ℝ))).toReal
       (∀ N : ℕ, (∑ j ∈ Ju, ∑ n ∈ Finset.range N,
          (r_u j * (2 : ℝ) ^ (-(n : ℝ) - 1)) • (A_bit j n).indicator (1 : X → ℝ)) =
          ∑ c ∈ S, c_u u c N • (((u : X → ℝ) ⁻¹' {c}).indicator (1 : X → ℝ))) ∧
       (∀ c ∈ S, Tendsto (c_u u c) atTop (𝓝 c))) := by
  classical
  set S : Finset ℝ := u.range.filter (fun c ↦ c ≠ 0 ∧ μ ((u : X → ℝ) ⁻¹' {c}) ≠ 0)
  set R := μ.decreasingRearrangement (‖(u : X → ℝ) ·‖ₑ)
  obtain ⟨hE_prop, hu_slice⟩ := ae_le_tsum_rearrangement_slices μ u.measurable hp0 hptop hα0 hutop
  set E : ℤ → Set X := fun j ↦
    {x | R ((2 : ℝ) ^ ((j : ℝ) + 1)) < ‖u x‖ₑ ∧ ‖u x‖ₑ ≤ R ((2 : ℝ) ^ (j : ℝ))}
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    have hlt : ∀ {i j : ℤ}, i < j → Disjoint (E i) (E j) := fun {i j} hij ↦
      Set.disjoint_left.mpr fun x hxi hxj ↦ hxi.1.not_ge <| hxj.2.trans <|
        μ.antitone_decreasingRearrangement _ <| Real.rpow_le_rpow_of_exponent_le one_le_two
          (by exact_mod_cast Int.add_one_le_iff.mpr hij)
    intro i j hij; rcases hij.lt_or_gt with h | h; exacts [hlt h, (hlt h).symm]
  have hc_ex : ∀ c ∈ S, ∃ j : ℤ,
      R ((2 : ℝ) ^ ((j : ℝ) + 1)) < ‖c‖ₑ ∧ ‖c‖ₑ ≤ R ((2 : ℝ) ^ (j : ℝ)) := fun c hc ↦ by
    obtain ⟨_, hc0, hμc⟩ := Finset.mem_filter.mp hc
    have hpos_inter : ¬ ((u : X → ℝ) ⁻¹' {c} ⊆
        {x | ¬ (‖u x‖ₑ ≤ ∑' j : ℤ, R ((2 : ℝ) ^ (j : ℝ)) * (E j).indicator 1 x)}) :=
      fun hsub ↦ hμc (measure_mono_null hsub (ae_iff.mp hu_slice))
    obtain ⟨x, hxc, hx_le⟩ := Set.not_subset.mp hpos_inter
    rw [mem_preimage, mem_singleton_iff] at hxc
    rw [mem_ofPred_eq, not_not] at hx_le
    by_contra hno; push Not at hno
    have htsum0 : (∑' j : ℤ, R ((2 : ℝ) ^ (j : ℝ)) * (E j).indicator 1 x) = 0 := by
      refine tsum_eq_zero_iff.mpr fun j ↦ ?_
      have hnot : x ∉ E j := fun hj ↦ by
        have hlt := hno j (by simpa [hxc] using hj.1)
        exact hj.2.not_gt (by simpa [hxc] using hlt)
      simp [Set.indicator_of_notMem hnot]
    rw [htsum0, hxc] at hx_le
    exact (eNorm_pos.mpr hc0).not_ge hx_le
  set Ju : Finset ℤ := S.attach.image fun c ↦ Classical.choose (hc_ex c.1 c.2)
  have hc_Ju : ∀ c ∈ S, ∃ j ∈ Ju,
      R ((2 : ℝ) ^ ((j : ℝ) + 1)) < ‖c‖ₑ ∧ ‖c‖ₑ ≤ R ((2 : ℝ) ^ (j : ℝ)) := fun c hc ↦
    ⟨Classical.choose (hc_ex c hc),
      Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩,
      Classical.choose_spec (hc_ex c hc)⟩
  set U_pos : Set X := ⋃ c ∈ S, (u : X → ℝ) ⁻¹' {c}
  have hU_meas : MeasurableSet U_pos :=
    Finset.measurableSet_biUnion _ fun c _ ↦ u.measurableSet_fiber c
  set r_u : ℤ → ℝ := fun j ↦ (R ((2 : ℝ) ^ (j : ℝ))).toReal
  set A_bit : ℤ → ℕ → Set X := fun j n ↦
    if j ∈ Ju then (E j ∩ U_pos) ∩ {x | dyadicBitPred n (u x / r_u j)} else ∅
  set c_fn : SimpleFunc X ℝ → ℝ → ℕ → ℝ := fun _ c N ↦
    ∑ j ∈ Ju, if ‖c‖ₑ ∈ Ioc (R ((2 : ℝ) ^ ((j : ℝ) + 1))) (R ((2 : ℝ) ^ (j : ℝ)))
      then r_u j * dyadicBitSum (c / r_u j) N else 0
  refine ⟨Ju, A_bit, c_fn, fun j n ↦ ?_, fun j ↦ (hE_prop j).1, ⟨fun N ↦ ?_, fun c hc ↦ ?_⟩⟩
  · dsimp only [A_bit]; split_ifs with hj
    · refine ⟨((hE_prop j).2.1.inter hU_meas).inter
        ((measurableSet_dyadicBitPred n).preimage (u.measurable.div_const _)),
        (measure_mono fun x hx ↦ ?_).trans (hE_prop j).2.2⟩
      exact hx.1.1
    · exact ⟨MeasurableSet.empty, by simp⟩
  · ext x
    by_cases hxU : x ∈ U_pos
    · have hc_mem : u x ∈ S := by
        simp only [U_pos, mem_iUnion, mem_preimage, mem_singleton_iff] at hxU
        obtain ⟨c, hc, hxc⟩ := hxU; rwa [hxc]
      obtain ⟨j₀, hj₀_Ju, hj₀_Ioc⟩ := hc_Ju (u x) hc_mem
      have hxE₀ : x ∈ E j₀ := hj₀_Ioc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c_fn]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single (u x)]
        · have hself : x ∈ (u : X → ℝ) ⁻¹' {u x} := rfl
          rw [Set.indicator_of_mem hself, Pi.one_apply, mul_one, Finset.sum_eq_single j₀]
          · rw [show (if ‖u x‖ₑ ∈ Ioc (R ((2 : ℝ) ^ ((j₀ : ℝ) + 1))) (R ((2 : ℝ) ^ (j₀ : ℝ)))
                  then r_u j₀ * dyadicBitSum (u x / r_u j₀) N else 0) =
                r_u j₀ * dyadicBitSum (u x / r_u j₀) N by
                split_ifs with hcond
                · rfl
                · exact absurd hj₀_Ioc hcond,
              dyadicBitSum_eq_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hiff : x ∈ A_bit j₀ n ↔ dyadicBitPred n (u x / r_u j₀) := by
              simp [A_bit, hj₀_Ju, hxE₀, hxU]
            by_cases hp_n : dyadicBitPred n (u x / r_u j₀)
            · have hm1 : x ∈ A_bit j₀ n := hiff.mpr hp_n
              have hm2 : u x / r_u j₀ ∈ {s | dyadicBitPred n s} := hp_n
              rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
              simp
            · have hm1 : x ∉ A_bit j₀ n := mt hiff.mp hp_n
              have hm2 : u x / r_u j₀ ∉ {s | dyadicBitPred n s} := hp_n
              rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
              simp
          · intro j _ hj_ne
            split_ifs with hmem
            · exact absurd hxE₀ (Set.disjoint_left.mp (hE_disj hj_ne) hmem)
            · rfl
          · exact fun h ↦ absurd hj₀_Ju h
        · intro c _ hc_ne
          have hnot : x ∉ (u : X → ℝ) ⁻¹' {c} := fun h ↦ hc_ne h.symm
          simp [Set.indicator_of_notMem hnot]
        · exact fun h ↦ absurd hc_mem h
      · intro j hj hj_ne
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hnotE : x ∉ E j := Set.disjoint_left.mp (hE_disj hj_ne.symm) hxE₀
        have hnotA : x ∉ A_bit j n := fun h ↦ by
          simp only [A_bit, hj, ↓reduceIte, mem_inter_iff] at h
          exact hnotE h.1.1
        simp [Set.indicator_of_notMem hnotA]
      · exact fun h ↦ absurd hj₀_Ju h
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c_fn]
      have hL0 : ∑ j ∈ Ju, ∑ n ∈ Finset.range N,
          r_u j * (2 : ℝ) ^ (-(n : ℝ) - 1) * (A_bit j n).indicator 1 x = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun n _ ↦ ?_
        have hnot : x ∉ A_bit j n := fun hmem ↦ by
          simp only [A_bit, hj, ↓reduceIte, mem_inter_iff] at hmem
          exact hxU hmem.1.2
        simp [Set.indicator_of_notMem hnot]
      have hR0 : ∑ c ∈ S,
          (∑ j ∈ Ju, if ‖c‖ₑ ∈ Ioc (R ((2 : ℝ) ^ ((j : ℝ) + 1))) (R ((2 : ℝ) ^ (j : ℝ)))
            then r_u j * dyadicBitSum (c / r_u j) N else 0) *
            ((u : X → ℝ) ⁻¹' {c}).indicator 1 x = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hnot : x ∉ (u : X → ℝ) ⁻¹' {c} := fun h ↦ hxU (mem_iUnion₂.mpr ⟨c, hc, h⟩)
        simp [Set.indicator_of_notMem hnot]
      exact hL0.trans hR0.symm
  · obtain ⟨hc_ran, hc0, _⟩ := Finset.mem_filter.mp hc
    obtain ⟨x, hx_eq⟩ := SimpleFunc.mem_range.mp hc_ran
    obtain ⟨j₀, hj₀_Ju, hc_Ioc⟩ := hc_Ju c hc
    have hc_nn : 0 ≤ c := hx_eq ▸ hu_nn x
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
    have hsum_eq : ∀ N, c_fn u c N = r_u j₀ * dyadicBitSum (c / r_u j₀) N := fun N ↦ by
      dsimp only [c_fn]; rw [Finset.sum_eq_single j₀]
      · split_ifs with hcond
        · rfl
        · exact absurd hc_Ioc hcond
      · intro j _ hj_ne
        split_ifs with hmem
        · have hx_j : x ∈ E j := by
            change R ((2 : ℝ) ^ ((j : ℝ) + 1)) < ‖u x‖ₑ ∧ ‖u x‖ₑ ≤ R ((2 : ℝ) ^ (j : ℝ))
            rwa [hx_eq]
          have hx_j₀ : x ∈ E j₀ := by
            change R ((2 : ℝ) ^ ((j₀ : ℝ) + 1)) < ‖u x‖ₑ ∧ ‖u x‖ₑ ≤ R ((2 : ℝ) ^ (j₀ : ℝ))
            rwa [hx_eq]
          exact absurd hx_j₀ (Set.disjoint_left.mp (hE_disj hj_ne) hx_j)
        · rfl
      · exact fun h ↦ absurd hj₀_Ju h
    have hfn_eq : c_fn u c = fun N ↦ r_u j₀ * dyadicBitSum (c / r_u j₀) N := funext hsum_eq
    rw [hfn_eq]
    have hru_le : c ≤ r_u j₀ := by
      have := ENNReal.toReal_mono (hE_prop j₀).1 hc_Ioc.2
      rwa [Real.eNorm_eq_ofReal hc_nn, ENNReal.toReal_ofReal hc_nn] at this
    have hru_pos : 0 < r_u j₀ := hc_pos.trans_le hru_le
    have ht0 : 0 ≤ c / r_u j₀ := div_nonneg hc_nn hru_pos.le
    have ht1 : c / r_u j₀ ≤ 1 := (div_le_one hru_pos).mpr hru_le
    have hlim_diff : Tendsto (fun N ↦ dyadicBitSum (c / r_u j₀) N - c / r_u j₀) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℝ)))
        (Filter.Eventually.of_forall fun N ↦ ?_) ?_
      · obtain ⟨_, hle, hgap⟩ := dyadicBitSum_bounds ht0 ht1 N
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact hgap
      · have heq : (fun N : ℕ ↦ (2 : ℝ) ^ (-(N : ℝ))) = fun N : ℕ ↦ ((2 : ℝ)⁻¹) ^ N := by
          ext N; rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
        rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim_bit : Tendsto (fun N ↦ dyadicBitSum (c / r_u j₀) N) atTop (𝓝 (c / r_u j₀)) := by
      simpa using hlim_diff.add_const (c / r_u j₀)
    simpa [mul_div_cancel₀ c hru_pos.ne'] using hlim_bit.const_mul (r_u j₀)

/-- **Three-point bilinear Lorentz interpolation for arbitrary `ℝ`-bilinear operators on
finite-measure-supported simple functions (`\label{lem:convex-hull-surface}`, Grafakos
*Modern Fourier Analysis* 7.2.2):**
if all three 2D reciprocal coordinate projections `(1/p_k, 1/q_k)`, `(1/p_k, 1/r_k)`,
`(1/q_k, 1/r_k)` are non-collinear and `(1/p, 1/q, 1/r)` lies in the open simplex with barycentric
weights `θ_k > 0`, then any `ℝ`-bilinear map `T : (X₁ → ℝ) →ₗ[ℝ] (X₂ → ℝ) →ₗ[ℝ] (Y → ℝ)`
satisfying restricted weak-type `(p_k, q_k, r_k)` bounds satisfies the strong Lorentz estimate on
all simple functions `f : SimpleFunc X₁ ℝ`, `g : SimpleFunc X₂ ℝ` with `μ₁ (support f) < ∞` and
`μ₂ (support g) < ∞`, with constant `C * C_0^{θ_0} * C_1^{θ_1} * C_2^{θ_2}` where `C > 0` depends
only on the exponents and `θ`. -/
theorem exists_eLorentzNorm_bilinear_simpleFunc_le.{u₁, u₂, u₃}
    {p_k q_k r_k : Fin 3 → ℝ≥0∞} {p q r : ℝ≥0∞} {θ : Fin 3 → ℝ} {α₁ α₂ α : ℝ≥0∞}
    (hp_k : ∀ k, 1 ≤ p_k k) (hq_k : ∀ k, 1 ≤ q_k k)
    (hr_k0 : ∀ k, r_k k ≠ 0) (hr_ktop : ∀ k, r_k k ≠ ∞)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr0 : r ≠ 0)
    (hθ_pos : ∀ k, 0 < θ k) (hθ_sum : θ 0 + θ 1 + θ 2 = 1)
    (hp_bary : (p⁻¹).toReal = ∑ k, θ k * ((p_k k)⁻¹).toReal)
    (hq_bary : (q⁻¹).toReal = ∑ k, θ k * ((q_k k)⁻¹).toReal)
    (hr_bary : (r⁻¹).toReal = ∑ k, θ k * ((r_k k)⁻¹).toReal)
    (hnc_pq : AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((q_k 0)⁻¹).toReal)
      (((p_k 1)⁻¹).toReal, ((q_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((q_k 2)⁻¹).toReal))
    (hnc_pr : AreThreePointsNoncollinear2D (((p_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
      (((p_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((p_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal))
    (hnc_qr : AreThreePointsNoncollinear2D (((q_k 0)⁻¹).toReal, ((r_k 0)⁻¹).toReal)
      (((q_k 1)⁻¹).toReal, ((r_k 1)⁻¹).toReal) (((q_k 2)⁻¹).toReal, ((r_k 2)⁻¹).toReal))
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα0 : α ≠ 0) (hα : α⁻¹ = α₁⁻¹ + α₂⁻¹) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X₁ : Type u₁} {X₂ : Type u₂} {Y : Type u₃}
        [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y]
        (μ₁ : Measure X₁) (μ₂ : Measure X₂) (ν : Measure Y)
        (T : (X₁ → ℝ) →ₗ[ℝ] (X₂ → ℝ) →ₗ[ℝ] (Y → ℝ)) (C_k : Fin 3 → ℝ),
        (∀ k, IsBilinearRestrictedWeakType μ₁ μ₂ ν (fun u v ↦ T u v) (p_k k) (q_k k) (r_k k)
          (C_k k)) →
        ∀ (f : SimpleFunc X₁ ℝ) (g : SimpleFunc X₂ ℝ),
          μ₁ (Function.support f) < ∞ → μ₂ (Function.support g) < ∞ →
          eLorentzNorm (T f g) r α ν ≤
            ENNReal.ofReal (C * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) *
              eLorentzNorm f p α₁ μ₁ * eLorentzNorm g q α₂ μ₂ := by
  obtain ⟨⟨⟨hp0, hptop, hq0, hqtop⟩, ⟨k₀, hk₀_pos⟩, ⟨k₁, hk₁_pos⟩⟩, C₀, hC₀_pos, hcore⟩ :=
    eLorentzNorm_le_of_dyadic_pieces.{u₁, u₂, u₃} hp_k hq_k hr_k0 hr_ktop hp hq hr0
      hθ_pos hθ_sum hp_bary hq_bary hr_bary hnc_pq hnc_pr hnc_qr hα₁0 hα₂0 hα0 hα
  set K_add : ℝ := (2 : ℝ) ^ ((r⁻¹).toReal + max ((α⁻¹).toReal - 1) 0)
  have hK_add_pos : 0 < K_add := Real.rpow_pos_of_pos two_pos _
  refine ⟨4 * K_add ^ 2 * C₀, by positivity,
    fun {X₁ X₂ Y} _ _ _ μ₁ μ₂ ν T C_k hT_rwk f g hf_supp hg_supp ↦ ?_⟩
  have hCk_pos : ∀ k, 0 < C_k k := fun k ↦
    ((isBilinearRestrictedWeakType_iff _ _ _ _ _ _ _ _).mp (hT_rwk k)).1
  have hnonneg_case : ∀ (u : SimpleFunc X₁ ℝ) (v : SimpleFunc X₂ ℝ),
      (∀ x, 0 ≤ u x) → (∀ z, 0 ≤ v z) →
      μ₁ (Function.support u) < ∞ → μ₂ (Function.support v) < ∞ →
      eLorentzNorm (T u v) r α ν ≤
        ENNReal.ofReal (C₀ * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) *
          eLorentzNorm u p α₁ μ₁ * eLorentzNorm v q α₂ μ₂ :=
    fun u v hu_nn hv_nn hu_supp hv_supp ↦ by
      classical
      have hind_null_l : ∀ {A : Set X₁} {B : Set X₂},
          MeasurableSet A → μ₁ A = 0 → MeasurableSet B → μ₂ B < ∞ →
          T (A.indicator 1) (B.indicator 1) =ᵐ[ν] 0 := fun {A B} hAm hA0 hBm hBf ↦ by
        have hrwk := ((isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right μ₁ μ₂ ν
          (fun u v ↦ T u v) (hr_k0 k₀) (hr_ktop k₀) (C_k k₀)).mp (hT_rwk k₀)).2 A B hAm
          (by simp [hA0]) hBm hBf
        rw [hA0, ENNReal.zero_rpow_of_pos hk₀_pos, mul_zero, zero_mul, nonpos_iff_eq_zero] at hrwk
        exact ae_zero_of_eLorentzNorm_eq_zero (hr_k0 k₀) ENNReal.top_ne_zero hrwk
      have hind_null_r : ∀ {A : Set X₁} {B : Set X₂},
          MeasurableSet A → μ₁ A < ∞ → MeasurableSet B → μ₂ B = 0 →
          T (A.indicator 1) (B.indicator 1) =ᵐ[ν] 0 := fun {A B} hAm hAf hBm hB0 ↦ by
        have hrwk := ((isBilinearRestrictedWeakType_iff_eLorentzNorm_top_right μ₁ μ₂ ν
          (fun u v ↦ T u v) (hr_k0 k₁) (hr_ktop k₁) (C_k k₁)).mp (hT_rwk k₁)).2 A B hAm
          hAf hBm (by simp [hB0])
        rw [hB0, ENNReal.zero_rpow_of_pos hk₁_pos, mul_zero, nonpos_iff_eq_zero] at hrwk
        exact ae_zero_of_eLorentzNorm_eq_zero (hr_k0 k₁) ENNReal.top_ne_zero hrwk
      set Fu : Finset ℝ := u.range.filter (· ≠ 0)
      set Fv : Finset ℝ := v.range.filter (· ≠ 0)
      have hfib_u_fin : ∀ a ∈ Fu, μ₁ ((u : X₁ → ℝ) ⁻¹' {a}) < ∞ :=
        fun a ha ↦ SimpleFunc.finMeasSupp_iff.mp (SimpleFunc.finMeasSupp_iff_support.mpr hu_supp)
          a (Finset.mem_filter.mp ha).2
      have hfib_v_fin : ∀ b ∈ Fv, μ₂ ((v : X₂ → ℝ) ⁻¹' {b}) < ∞ :=
        fun b hb ↦ SimpleFunc.finMeasSupp_iff.mp (SimpleFunc.finMeasSupp_iff_support.mpr hv_supp)
          b (Finset.mem_filter.mp hb).2
      set Su : Finset ℝ := u.range.filter (fun c ↦ c ≠ 0 ∧ μ₁ ((u : X₁ → ℝ) ⁻¹' {c}) ≠ 0)
      set Sv : Finset ℝ := v.range.filter (fun d ↦ d ≠ 0 ∧ μ₂ ((v : X₂ → ℝ) ⁻¹' {d}) ≠ 0)
      set u_clean : X₁ → ℝ := ∑ c ∈ Su, c • (((u : X₁ → ℝ) ⁻¹' {c}).indicator (1 : X₁ → ℝ))
      set v_clean : X₂ → ℝ := ∑ d ∈ Sv, d • (((v : X₂ → ℝ) ⁻¹' {d}).indicator (1 : X₂ → ℝ))
      have hT_clean : T u v =ᵐ[ν] T u_clean v_clean := by
        have hpair : ∀ p ∈ Fu ×ˢ Fv, ∀ᵐ y ∂ν,
            (if μ₁ ((u : X₁ → ℝ) ⁻¹' {p.1}) ≠ 0 ∧ μ₂ ((v : X₂ → ℝ) ⁻¹' {p.2}) ≠ 0 then
              (p.1 * p.2) * T (((u : X₁ → ℝ) ⁻¹' {p.1}).indicator 1)
                (((v : X₂ → ℝ) ⁻¹' {p.2}).indicator 1) y
            else 0) =
              (p.1 * p.2) * T (((u : X₁ → ℝ) ⁻¹' {p.1}).indicator 1)
                (((v : X₂ → ℝ) ⁻¹' {p.2}).indicator 1) y := fun ⟨a, b⟩ hp ↦ by
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
          by_cases hpos : μ₁ ((u : X₁ → ℝ) ⁻¹' {a}) ≠ 0 ∧ μ₂ ((v : X₂ → ℝ) ⁻¹' {b}) ≠ 0
          · exact Filter.Eventually.of_forall fun y ↦ by dsimp only; simp [hpos]
          · push Not at hpos
            rcases eq_or_ne (μ₁ ((u : X₁ → ℝ) ⁻¹' {a})) 0 with hμa | hμa
            · refine (hind_null_l (u.measurableSet_fiber a) hμa (v.measurableSet_fiber b)
                (hfib_v_fin b hb)).mono fun y hy ↦ ?_
              dsimp only
              change T _ _ y = 0 at hy
              simp [hμa, hy]
            · refine (hind_null_r (u.measurableSet_fiber a) (hfib_u_fin a ha)
                (v.measurableSet_fiber b) (hpos hμa)).mono fun y hy ↦ ?_
              dsimp only
              change T _ _ y = 0 at hy
              simp [hpos hμa, hy]
        have hae_prod : ∀ᵐ y ∂ν, ∀ p : (Fu ×ˢ Fv),
            (if μ₁ ((u : X₁ → ℝ) ⁻¹' {p.1.1}) ≠ 0 ∧ μ₂ ((v : X₂ → ℝ) ⁻¹' {p.1.2}) ≠ 0 then
              (p.1.1 * p.1.2) * T (((u : X₁ → ℝ) ⁻¹' {p.1.1}).indicator 1)
                (((v : X₂ → ℝ) ⁻¹' {p.1.2}).indicator 1) y
            else 0) =
              (p.1.1 * p.1.2) * T (((u : X₁ → ℝ) ⁻¹' {p.1.1}).indicator 1)
                (((v : X₂ → ℝ) ⁻¹' {p.1.2}).indicator 1) y :=
          ae_all_iff.mpr fun ⟨p, hp⟩ ↦ hpair p hp
        filter_upwards [hae_prod] with y hy
        have h1 : T u v y = ∑ a ∈ Fu, ∑ b ∈ Fv,
            (a * b) * T (((u : X₁ → ℝ) ⁻¹' {a}).indicator 1)
              (((v : X₂ → ℝ) ⁻¹' {b}).indicator 1) y := by
          conv_lhs => rw [simpleFunc_sum_fibers u, simpleFunc_sum_fibers v]
          exact bilinear_finset_sum_apply T _ _ id id _ _ y
        have h2 : T u_clean v_clean y = ∑ a ∈ Su, ∑ b ∈ Sv,
            (a * b) * T (((u : X₁ → ℝ) ⁻¹' {a}).indicator 1)
              (((v : X₂ → ℝ) ⁻¹' {b}).indicator 1) y :=
          bilinear_finset_sum_apply T _ _ id id _ _ y
        rw [h1, h2]
        have hSu_eq : Su = Fu.filter (fun a ↦ μ₁ ((u : X₁ → ℝ) ⁻¹' {a}) ≠ 0) := by
          ext a; simp [Su, Fu, and_assoc]
        have hSv_eq : Sv = Fv.filter (fun b ↦ μ₂ ((v : X₂ → ℝ) ⁻¹' {b}) ≠ 0) := by
          ext b; simp [Sv, Fv, and_assoc]
        rw [hSu_eq, hSv_eq]
        refine (Finset.sum_congr rfl fun a ha ↦ ?_).trans
          (Finset.sum_filter (fun a ↦ μ₁ ((u : X₁ → ℝ) ⁻¹' {a}) ≠ 0) _).symm
        by_cases hμa : μ₁ ((u : X₁ → ℝ) ⁻¹' {a}) ≠ 0
        · rw [show (if μ₁ ((u : X₁ → ℝ) ⁻¹' {a}) ≠ 0 then
                ∑ b ∈ Fv with μ₂ ((v : X₂ → ℝ) ⁻¹' {b}) ≠ 0,
                  a * b * T (((u : X₁ → ℝ) ⁻¹' {a}).indicator 1)
                    (((v : X₂ → ℝ) ⁻¹' {b}).indicator 1) y
              else 0) =
              ∑ b ∈ Fv with μ₂ ((v : X₂ → ℝ) ⁻¹' {b}) ≠ 0,
                a * b * T (((u : X₁ → ℝ) ⁻¹' {a}).indicator 1)
                  (((v : X₂ → ℝ) ⁻¹' {b}).indicator 1) y by simp [hμa]]
          refine (Finset.sum_congr rfl fun b hb ↦ ?_).trans
            (Finset.sum_filter (fun b ↦ μ₂ ((v : X₂ → ℝ) ⁻¹' {b}) ≠ 0) _).symm
          have h := hy ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩
          dsimp only at h
          by_cases hμb : μ₂ ((v : X₂ → ℝ) ⁻¹' {b}) ≠ 0
          · simp [hμb]
          · rw [← h]; simp [hμb]
        · rw [show (if μ₁ ((u : X₁ → ℝ) ⁻¹' {a}) ≠ 0 then
                ∑ b ∈ Fv with μ₂ ((v : X₂ → ℝ) ⁻¹' {b}) ≠ 0,
                  a * b * T (((u : X₁ → ℝ) ⁻¹' {a}).indicator 1)
                    (((v : X₂ → ℝ) ⁻¹' {b}).indicator 1) y
              else 0) = 0 by simp [hμa]]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have h := hy ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩
          dsimp only at h
          rw [← h]; simp [hμa]
      rw [eLorentzNorm_congr_ae hT_clean]
      rcases eq_or_ne (eLorentzNorm u p α₁ μ₁) 0 with hu0 | hu0
      · have hu_ae := ae_zero_of_eLorentzNorm_eq_zero hp0 hα₁0 hu0
        have hSu_empty : Su = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
          (Finset.mem_filter.mp hc).2.2 (measure_mono_null (fun x hx ↦ by
            rw [mem_preimage, mem_singleton_iff] at hx
            simpa [hx] using (Finset.mem_filter.mp hc).2.1) (ae_iff.mp hu_ae))
        simp [hu0, u_clean, hSu_empty]
      rcases eq_or_ne (eLorentzNorm v q α₂ μ₂) 0 with hv0 | hv0
      · have hv_ae := ae_zero_of_eLorentzNorm_eq_zero hq0 hα₂0 hv0
        have hSv_empty : Sv = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun d hd ↦
          (Finset.mem_filter.mp hd).2.2 (measure_mono_null (fun z hz ↦ by
            rw [mem_preimage, mem_singleton_iff] at hz
            simpa [hz] using (Finset.mem_filter.mp hd).2.1) (ae_iff.mp hv_ae))
        simp [hv0, v_clean, hSv_empty]
      have hC_pos' : 0 < ENNReal.ofReal (C₀ * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) := by
        have h0 := hCk_pos 0; have h1 := hCk_pos 1; have h2 := hCk_pos 2
        have hprod : 0 < C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2 :=
          mul_pos (mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos h1 _))
            (Real.rpow_pos_of_pos h2 _)
        exact ENNReal.ofReal_pos.mpr (by positivity)
      rcases eq_or_ne (eLorentzNorm u p α₁ μ₁) ∞ with hutop | hutop
      · rw [hutop, ENNReal.mul_top hC_pos'.ne', ENNReal.top_mul hv0]; exact le_top
      rcases eq_or_ne (eLorentzNorm v q α₂ μ₂) ∞ with hvtop | hvtop
      · rw [hvtop, ENNReal.mul_top (mul_ne_zero hC_pos'.ne' hu0)]; exact le_top
      obtain ⟨Ju, A_bit, c_u, hA_bit, hR₁_fin, hu_exp, hcoeff_u⟩ :=
        exists_nonneg_simpleFunc_dyadic_bits μ₁ hu_nn hp0 hptop hα₁0 hutop.lt_top
      obtain ⟨Jv, B_bit, c_v, hB_bit, hR₂_fin, hv_exp, hcoeff_v⟩ :=
        exists_nonneg_simpleFunc_dyadic_bits μ₂ hv_nn hq0 hqtop hα₂0 hvtop.lt_top
      set R₁ := μ₁.decreasingRearrangement (‖(u : X₁ → ℝ) ·‖ₑ)
      set R₂ := μ₂.decreasingRearrangement (‖(v : X₂ → ℝ) ·‖ₑ)
      set r_u : ℤ → ℝ := fun j ↦ (R₁ ((2 : ℝ) ^ (j : ℝ))).toReal
      set r_v : ℤ → ℝ := fun m ↦ (R₂ ((2 : ℝ) ^ (m : ℝ))).toReal
      set u_approx : ℕ → X₁ → ℝ := fun N ↦
        ∑ j ∈ Ju, ∑ n ∈ Finset.range N,
          (r_u j * (2 : ℝ) ^ (-(n : ℝ) - 1)) • (A_bit j n).indicator (1 : X₁ → ℝ)
      set v_approx : ℕ → X₂ → ℝ := fun N ↦
        ∑ m ∈ Jv, ∑ n ∈ Finset.range N,
          (r_v m * (2 : ℝ) ^ (-(n : ℝ) - 1)) • (B_bit m n).indicator (1 : X₂ → ℝ)
      set σ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) - 1))
      have hσ : ∀ n, σ n ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) := fun n ↦
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
      have hN_bound : ∀ N : ℕ, eLorentzNorm (T (u_approx N) (v_approx N)) r α ν ≤
          ENNReal.ofReal (C₀ * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) *
            eLorentzNorm u p α₁ μ₁ * eLorentzNorm v q α₂ μ₂ := fun N ↦ by
        refine hcore μ₁ μ₂ ν (fun a b ↦ T a b) C_k hT_rwk u v (T (u_approx N) (v_approx N))
          σ A_bit B_bit hσ hA_bit hB_bit (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        have hu_prod : u_approx N = ∑ p ∈ Ju ×ˢ Finset.range N,
            (r_u p.1 * (2 : ℝ) ^ (-(p.2 : ℝ) - 1)) • (A_bit p.1 p.2).indicator (1 : X₁ → ℝ) := by
          dsimp [u_approx]; rw [Finset.sum_product]
        have hv_prod : v_approx N = ∑ q ∈ Jv ×ˢ Finset.range N,
            (r_v q.1 * (2 : ℝ) ^ (-(q.2 : ℝ) - 1)) • (B_bit q.1 q.2).indicator (1 : X₂ → ℝ) := by
          dsimp [v_approx]; rw [Finset.sum_product]
        rw [hu_prod, hv_prod, bilinear_finset_sum_apply T]
        refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ eNorm_sum_le _ _).trans ?_)
        rw [← Finset.sum_product']
        set g_term : (ℤ × ℤ) × (ℕ × ℕ) → ℝ≥0∞ := fun x ↦
          σ x.2.1 * σ x.2.2 * R₁ ((2 : ℝ) ^ (x.1.1 : ℝ)) * R₂ ((2 : ℝ) ^ (x.1.2 : ℝ)) *
            ‖T ((A_bit x.1.1 x.2.1).indicator 1) ((B_bit x.1.2 x.2.2).indicator 1) y‖ₑ
        let S_fun : (ℤ × ℕ) × (ℤ × ℕ) → (ℤ × ℤ) × (ℕ × ℕ) :=
          fun pq ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))
        have hS_inj : Set.InjOn S_fun ↑((Ju ×ˢ Finset.range N) ×ˢ (Jv ×ˢ Finset.range N)) := by
          rintro ⟨⟨j₁, n₁⟩, ⟨m₁, k₁⟩⟩ _ ⟨⟨j₂, n₂⟩, ⟨m₂, k₂⟩⟩ _ h
          simp only [S_fun, Prod.mk.injEq] at h
          rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
        have hle_terms : ∀ pq ∈ (Ju ×ˢ Finset.range N) ×ˢ (Jv ×ˢ Finset.range N),
            ‖(r_u pq.1.1 * (2 : ℝ) ^ (-(pq.1.2 : ℝ) - 1) *
                (r_v pq.2.1 * (2 : ℝ) ^ (-(pq.2.2 : ℝ) - 1))) *
              T ((A_bit pq.1.1 pq.1.2).indicator 1) ((B_bit pq.2.1 pq.2.2).indicator 1) y‖ₑ ≤
            g_term (S_fun pq) := by
          rintro ⟨⟨j, n₁⟩, ⟨m, n₂⟩⟩ _
          dsimp only [g_term, S_fun]
          rw [eNorm_mul, eNorm_mul,
            Real.eNorm_eq_ofReal (mul_nonneg ENNReal.toReal_nonneg (by positivity)),
            Real.eNorm_eq_ofReal (mul_nonneg ENNReal.toReal_nonneg (by positivity)),
            ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (hR₁_fin j), ENNReal.ofReal_toReal (hR₂_fin m)]
          exact le_of_eq (by dsimp only [σ]; ring)
        refine (Finset.sum_le_sum hle_terms).trans ?_
        rw [← Finset.sum_image hS_inj]
        exact sum_le_tsum _
      refine eLorentzNorm_le_of_tendsto_ae ν hr0 hα0 (Filter.Eventually.of_forall fun y ↦ ?_)
        hN_bound
      have hT_target : T u_clean v_clean y =
          ∑ c ∈ Su, ∑ d ∈ Sv,
            (c * d) * T (((u : X₁ → ℝ) ⁻¹' {c}).indicator 1)
              (((v : X₂ → ℝ) ⁻¹' {d}).indicator 1) y :=
        bilinear_finset_sum_apply T _ _ id id _ _ y
      have hT_N_eq : ∀ N, T (u_approx N) (v_approx N) y =
          ∑ c ∈ Su, ∑ d ∈ Sv,
            (c_u u c N * c_v v d N) *
            T (((u : X₁ → ℝ) ⁻¹' {c}).indicator 1)
              (((v : X₂ → ℝ) ⁻¹' {d}).indicator 1) y := fun N ↦ by
        dsimp [u_approx, v_approx]
        rw [hu_exp N, hv_exp N]
        exact bilinear_finset_sum_apply T _ _ _ _ _ _ y
      rw [hT_target]; simp_rw [hT_N_eq]
      exact tendsto_finset_sum_real _ fun c hc ↦ tendsto_finset_sum_real _ fun d hd ↦
        ((hcoeff_u c hc).mul (hcoeff_v d hd)).mul_const _
  set f_pos : SimpleFunc X₁ ℝ := f.map (max · 0)
  set f_neg : SimpleFunc X₁ ℝ := f.map (max (-·) 0)
  set g_pos : SimpleFunc X₂ ℝ := g.map (max · 0)
  set g_neg : SimpleFunc X₂ ℝ := g.map (max (-·) 0)
  have hf_split : (f : X₁ → ℝ) = (f_pos : X₁ → ℝ) - (f_neg : X₁ → ℝ) := by
    ext x; dsimp [f_pos, f_neg]
    rcases le_or_gt 0 (f x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le), zero_sub, neg_neg]
  have hg_split : (g : X₂ → ℝ) = (g_pos : X₂ → ℝ) - (g_neg : X₂ → ℝ) := by
    ext z; dsimp [g_pos, g_neg]
    rcases le_or_gt 0 (g z) with hz | hz
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), sub_zero]
    · rw [max_eq_right hz.le, max_eq_left (neg_nonneg.mpr hz.le), zero_sub, neg_neg]
  have hf_pos_supp : μ₁ (Function.support f_pos) < ∞ :=
    SimpleFunc.FinMeasSupp.map hf_supp (max_self 0)
  have hf_neg_supp : μ₁ (Function.support f_neg) < ∞ :=
    SimpleFunc.FinMeasSupp.map hf_supp (by simp)
  have hg_pos_supp : μ₂ (Function.support g_pos) < ∞ :=
    SimpleFunc.FinMeasSupp.map hg_supp (max_self 0)
  have hg_neg_supp : μ₂ (Function.support g_neg) < ∞ :=
    SimpleFunc.FinMeasSupp.map hg_supp (by simp)
  have hf_pos_le : eLorentzNorm f_pos p α₁ μ₁ ≤ eLorentzNorm f p α₁ μ₁ :=
    eLorentzNorm_mono_enorm μ₁ (fun x ↦ by
      dsimp [f_pos]; rcases le_or_gt 0 (f x) with hx | hx
      · rw [max_eq_left hx]
      · simp [max_eq_right hx.le]) p α₁
  have hf_neg_le : eLorentzNorm f_neg p α₁ μ₁ ≤ eLorentzNorm f p α₁ μ₁ :=
    eLorentzNorm_mono_enorm μ₁ (fun x ↦ by
      dsimp [f_neg]; rcases le_or_gt 0 (f x) with hx | hx
      · simp [max_eq_right (neg_nonpos.mpr hx)]
      · rw [max_eq_left (neg_nonneg.mpr hx.le), eNorm_neg]) p α₁
  have hg_pos_le : eLorentzNorm g_pos q α₂ μ₂ ≤ eLorentzNorm g q α₂ μ₂ :=
    eLorentzNorm_mono_enorm μ₂ (fun z ↦ by
      dsimp [g_pos]; rcases le_or_gt 0 (g z) with hz | hz
      · rw [max_eq_left hz]
      · simp [max_eq_right hz.le]) q α₂
  have hg_neg_le : eLorentzNorm g_neg q α₂ μ₂ ≤ eLorentzNorm g q α₂ μ₂ :=
    eLorentzNorm_mono_enorm μ₂ (fun z ↦ by
      dsimp [g_neg]; rcases le_or_gt 0 (g z) with hz | hz
      · simp [max_eq_right (neg_nonpos.mpr hz)]
      · rw [max_eq_left (neg_nonneg.mpr hz.le), eNorm_neg]) q α₂
  set B_target : ℝ≥0∞ := ENNReal.ofReal (C₀ * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) *
    eLorentzNorm f p α₁ μ₁ * eLorentzNorm g q α₂ μ₂
  have hb_pp : eLorentzNorm (T f_pos g_pos) r α ν ≤ B_target :=
    (hnonneg_case f_pos g_pos (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      hf_pos_supp hg_pos_supp).trans (mul_le_mul' (mul_le_mul' le_rfl hf_pos_le) hg_pos_le)
  have hb_pn : eLorentzNorm (-(T f_pos g_neg)) r α ν ≤ B_target := by
    rw [eLorentzNorm_neg]
    exact (hnonneg_case f_pos g_neg (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      hf_pos_supp hg_neg_supp).trans (mul_le_mul' (mul_le_mul' le_rfl hf_pos_le) hg_neg_le)
  have hb_np : eLorentzNorm (-(T f_neg g_pos)) r α ν ≤ B_target := by
    rw [eLorentzNorm_neg]
    exact (hnonneg_case f_neg g_pos (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      hf_neg_supp hg_pos_supp).trans (mul_le_mul' (mul_le_mul' le_rfl hf_neg_le) hg_pos_le)
  have hb_nn : eLorentzNorm (T f_neg g_neg) r α ν ≤ B_target :=
    (hnonneg_case f_neg g_neg (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
      hf_neg_supp hg_neg_supp).trans (mul_le_mul' (mul_le_mul' le_rfl hf_neg_le) hg_neg_le)
  have hT_four :
      T f g = (T f_pos g_pos + -(T f_pos g_neg)) + (-(T f_neg g_pos) + T f_neg g_neg) := by
    rw [hf_split, hg_split, map_sub T, LinearMap.sub_apply, map_sub, map_sub]
    ext y; simp; ring
  rw [hT_four]
  have hadd1 := eLorentzNorm_add_le (T f_pos g_pos + -(T f_pos g_neg))
    (-(T f_neg g_pos) + T f_neg g_neg) hr0 hα0 ν
  have hadd2 := eLorentzNorm_add_le (T f_pos g_pos) (-(T f_pos g_neg)) hr0 hα0 ν
  have hadd3 := eLorentzNorm_add_le (-(T f_neg g_pos)) (T f_neg g_neg) hr0 hα0 ν
  change eLorentzNorm _ r α ν ≤ ENNReal.ofReal K_add * _ at hadd1
  change eLorentzNorm _ r α ν ≤ ENNReal.ofReal K_add * _ at hadd2
  change eLorentzNorm _ r α ν ≤ ENNReal.ofReal K_add * _ at hadd3
  calc eLorentzNorm ((T f_pos g_pos + -T f_pos g_neg) + (-T f_neg g_pos + T f_neg g_neg)) r α ν
      ≤ ENNReal.ofReal K_add *
          (ENNReal.ofReal K_add * (B_target + B_target) +
            ENNReal.ofReal K_add * (B_target + B_target)) :=
        hadd1.trans (mul_le_mul' le_rfl (add_le_add
          (hadd2.trans (mul_le_mul' le_rfl (add_le_add hb_pp hb_pn)))
          (hadd3.trans (mul_le_mul' le_rfl (add_le_add hb_np hb_nn)))))
    _ = (ENNReal.ofReal K_add * ENNReal.ofReal K_add * 4) * B_target := by ring
    _ = ENNReal.ofReal (4 * K_add ^ 2 * C₀ * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2) *
          eLorentzNorm f p α₁ μ₁ * eLorentzNorm g q α₂ μ₂ := by
        have h0 := hCk_pos 0; have h1 := hCk_pos 1; have h2 := hCk_pos 2
        have hCprod_nn : 0 ≤ C₀ * C_k 0 ^ θ 0 * C_k 1 ^ θ 1 * C_k 2 ^ θ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg hC₀_pos.le (Real.rpow_nonneg h0.le _))
            (Real.rpow_nonneg h1.le _)) (Real.rpow_nonneg h2.le _)
        have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
        dsimp [B_target]
        rw [h4, ← ENNReal.ofReal_mul hK_add_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 3; ring

end ThreePointInterpolation

end Papers.arxiv_2603_15962
