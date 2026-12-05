module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_10612.PartitionConvexity

import PaperLib.Analysis.Convex.ConvexConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Density Derivatives of Partition Integrals and Convex Convergence (Lemma 6.3)

Formalization of the density-parameterized root configuration integral `C_{Nkl}(ρ, b)`, the
`ρ`-derivative identity `(6.21)`, the uniform `ρ`-derivative estimate `(6.17c)`, and Lemma 6.3
(`\label{lemmaconvex}`) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A
Modern Exposition* (`arXiv:2608.10612`, Section 6.1, lines 1988–2150) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».C_Nkl_rho`, `Papers.«arxiv-2608.10612».convexOn_C_Nkl_rho`,
  `Papers.«arxiv-2608.10612».C_Nkl_rho_le`: density-parameterized factor `C_{Nkl}(ρ, b)`, its
  convexity in `b`, and uniform upper bound.
* `Papers.«arxiv-2608.10612».hasDerivAt_eps_C_Nkl_pow`,
  `Papers.«arxiv-2608.10612».continuousOn_C_Nkl_rho_left`,
  `Papers.«arxiv-2608.10612».hasDerivAt_C_Nkl_rho_left`,
  `Papers.«arxiv-2608.10612».rho_deriv_C_Nkl_pow_eq`: `ε`- and `ρ`-differentiability and
  repaired identity `(6.21)`.
* `Papers.«arxiv-2608.10612».abs_rho_deriv_C_Nkl_le`,
  `Papers.«arxiv-2608.10612».abs_rho_mul_deriv_C_Nkl_rho_le`: uniform `ρ`-derivative estimate
  `(6.17c)`.
* `Papers.«arxiv-2608.10612».convexOn_tendstoUniformlyOn_slope`,
  `Papers.«arxiv-2608.10612».convexOn_tendsto_slope_of_tendstoUniformlyOn`,
  `Papers.«arxiv-2608.10612».convexOn_tendsto_deriv_of_tendstoUniformlyOn`: Lemma 6.3 secant-slope
  and derivative convergence for convex sequences.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 6.1, lines 1988–2150):
  - `(6.17c)` and `(6.21)` (lines 1998–2082): `rho_deriv_C_Nkl_pow_eq`,
    `abs_rho_deriv_C_Nkl_le`, `abs_rho_mul_deriv_C_Nkl_rho_le`.
  - Lemma 6.3 (`\label{lemmaconvex}`, lines 2085–2150): `convexOn_tendstoUniformlyOn_slope`,
    `convexOn_tendsto_slope_of_tendstoUniformlyOn`,
    `convexOn_tendsto_deriv_of_tendstoUniformlyOn`.

## Formalization notes

* Equation `(6.21)` (line 2068) omits the coupling `K` on the pair-potential force sum and writes
  `y_j - y_k` without dividing by `ε`; `rho_deriv_C_Nkl_pow_eq` formalizes the exact chain-rule
  identity. See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Real Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 3. Density Parameterization `C_Nkl_rho`, Identity `(6.21)`, and Bound `(6.17c)` -/

/-- Density-parameterized root configuration factor `C_{N,k,l}(ρ, b)` defined via the Morrey
scaling relation `N D ε³ = ρ r` (`ε = (ρ * volume.real R / (N * D)) ^ (1 / 3)`). -/
def C_Nkl_rho (N : ℕ) (k : ℝ) (l : ℕ) (K D : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (ρ b : ℝ) : ℝ :=
  C_Nkl N k l K ((ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R b

theorem C_Nkl_rho_def (N : ℕ) (k : ℝ) (l : ℕ) (K D : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (ρ b : ℝ) :
    C_Nkl_rho N k l K D Φ R ρ b =
      C_Nkl N k l K ((ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)) Φ R b := by
  unfold C_Nkl_rho; rfl

/-- Nonnegativity of `C_Nkl_rho`. -/
theorem C_Nkl_rho_nonneg (N : ℕ) (k : ℝ) (l : ℕ) (K D : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (ρ b : ℝ) : 0 ≤ C_Nkl_rho N k l K D Φ R ρ b := by
  rw [C_Nkl_rho_def]; exact C_Nkl_nonneg ..

/-- At `b = 0`, `C_Nkl_rho` equals `1`. -/
theorem C_Nkl_rho_zero_right (N : ℕ) (k : ℝ) (l : ℕ) (K D : ℝ) (Φ : ℝ → ℝ) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (ρ : ℝ) : C_Nkl_rho N k l K D Φ R ρ 0 = 1 := by
  rw [C_Nkl_rho_def]; exact C_Nkl_zero_right _ _ _ _ _ _ hR_pos

/-- Convexity of `b ↦ C_Nkl_rho N k l K D Φ R ρ b` on `[0, ∞)`. -/
theorem convexOn_C_Nkl_rho {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ)
    {N l : ℕ} (hN : 1 ≤ N) {k K D ρ : ℝ} (hp : 1 ≤ 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hD : 0 < D) (hρ : 0 < ρ) {R : Set Space3} (hR_pos : 0 < volume.real R) :
    ConvexOn ℝ (Ici 0) (C_Nkl_rho N k l K D Φ R ρ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hε : 0 < (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos) (mul_pos hN_pos hD)) _
  exact convexOn_C_Nkl hΦ hp hK hε hR_pos

/-- Root-factor upper bound `C_Nkl_rho ≤ 1 + (2 / 3) * b * K * L` from `(6.7)`. -/
theorem C_Nkl_rho_le {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L ≥ 0, ∀ {N l : ℕ} {k K D ρ b : ℝ} {R : Set Space3},
      1 ≤ N → k < 3 * (N : ℝ) / 2 → 0 ≤ K → 0 < D → 0 < ρ → 0 ≤ b → 0 < volume.real R →
      C_Nkl_rho N k l K D Φ R ρ b ≤ 1 + (2 / 3) * b * K * L := by
  obtain ⟨L, hL_nn, hL⟩ := C_Nkl_pow_le hΦ
  refine ⟨L, hL_nn, fun {N l k K D ρ b R} hN hkn hK hD hρ hb hR_pos ↦ ?_⟩
  have hN0 : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hε : 0 < (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos) (mul_pos hN_pos hD)) _
  have hpow := hL (l := l) hN0 hkn.le hK hε hb hR_pos
  have hp_pos : 0 < 3 * (N : ℝ) / 2 - k := sub_pos.mpr hkn
  rw [C_Nkl_rho_def, C_Nkl_def]
  exact (Real.rpow_le_rpow (C_Nkl_pow_nonneg ..) hpow (inv_pos.mpr hp_pos).le).trans_eq
    (by rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one])

private lemma weighted_force_sum_le_any {Φ Φ' : ℝ → ℝ} {δ L₁ : ℝ}
    (hL₁_nn : 0 ≤ L₁)
    (hL₁ : ∀ {ε : ℝ}, 0 < ε → ∀ (M : ℕ) [NeZero M] (x : Fin M → Space3),
      Function.Injective x →
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        (‖x i - x j‖ / ε) * |Φ' (‖x i - x j‖ / ε)| ≤
        (δ + 1) * (M : ℝ)⁻¹ *
          ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, Φ (‖x i - x j‖ / ε) + L₁)
    {ε : ℝ} (hε : 0 < ε) {m N : ℕ} (hmN : m ≤ N) {y : Config3 m} (hy : Function.Injective y) :
    ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (‖y i - y j‖ / ε) * |Φ' (‖y i - y j‖ / ε)| ≤
      (δ + 1) * (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε)) +
        (N : ℝ) * L₁ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg N) hL₁_nn
  · have : NeZero m := ⟨hm_pos.ne'⟩
    have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have h1 := mul_le_mul_of_nonneg_left (hL₁ hε m y hy) hm_rpos.le
    have hcancel1 : (m : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        (‖y i - y j‖ / ε) * |Φ' (‖y i - y j‖ / ε)|) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (‖y i - y j‖ / ε) * |Φ' (‖y i - y j‖ / ε)| := by field_simp [hm_rpos.ne']
    have hcancel2 : (m : ℝ) * ((δ + 1) * (m : ℝ)⁻¹ *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε) + L₁) =
        (δ + 1) * (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε)) +
          (m : ℝ) * L₁ := by field_simp [hm_rpos.ne']
    rw [hcancel1, hcancel2] at h1
    have hmN_r : (m : ℝ) * L₁ ≤ (N : ℝ) * L₁ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmN) hL₁_nn
    linarith

private lemma aestronglyMeasurable_wForce {m : ℕ} (c ε : ℝ) {Φ' : ℝ → ℝ}
    (hΦ' : ContinuousOn Φ' (Ioi 0)) (hε : 0 < ε) (S : Set (Config3 m)) :
    AEStronglyMeasurable (fun y : Config3 m ↦
      c * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        (‖y i - y j‖ / ε) * Φ' (‖y i - y j‖ / ε)) (volume.restrict S) := by
  let ψ : ℝ → ℝ := fun r ↦ if 0 < r then r * Φ' r else 0
  have hψ_meas : Measurable ψ :=
    (continuousOn_id.mul hΦ').measurable_piecewise continuousOn_const measurableSet_Ioi
  have hW₀ : Measurable fun y : Config3 m ↦ c * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      ψ (‖y i - y j‖ / ε) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      hψ_meas.comp (((continuous_pi_iff.mp continuous_id i).sub
        (continuous_pi_iff.mp continuous_id j)).norm.div_const ε).measurable)
  refine hW₀.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hpos : 0 < ‖y i - y j‖ / ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
    (Finset.mem_erase.mp hj).1 (hy h).symm)) hε
  simp [ψ, hpos]

/-- Parametric `ε`-derivative of `C_{Nkl}^{n-k}` for `ε > 0` and `1 < 3 N / 2 - k`. -/
theorem hasDerivAt_eps_C_Nkl_pow {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K ε b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 ≤ b) {R : Set Space3} (hR_pos : 0 < volume.real R) :
    let n := 3 * (N : ℝ) / 2
    HasDerivAt (fun ε' ↦ C_Nkl_pow N k l K ε' Φ R b)
      ((n - k) * ε⁻¹ * volume.real R ^ (-((N - l : ℕ) : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
          posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k - 1) *
            ((b / n) * K * ∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i,
              (‖y i - y j‖ / ε) * Φ' (‖y i - y j‖ / ε))) ε := by
  intro n
  have hnk : 1 < n - k := hp
  let m : ℕ := N - l
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  let μ : Measure (Config3 m) := volume.restrict S
  have h_fin_S := fact_volume_pi_lt_top m hR_pos
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [n]; linarith
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨_, hδ_pos, hΦ_deriv, hΦ'_cont, _, _, _, _, _⟩ :=
    (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  have hΦ_cont := hasMorreyPairPotential_continuousOn hΦ
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  obtain ⟨L₁, hL₁_nn, hL₁⟩ := weightedForce_sum_le_potential_rescaled hΦ
  let F : ℝ → Config3 m → ℝ := fun x y ↦ posPart (1 - (b / n) * W_Nl_free K x Φ y) ^ (n - k)
  let G_force : ℝ → Config3 m → ℝ := fun x y ↦
    (b / n) * K * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      (‖y i - y j‖ / x) * Φ' (‖y i - y j‖ / x)
  let F' : ℝ → Config3 m → ℝ := fun x y ↦
    (n - k) * x⁻¹ * posPart (1 - (b / n) * W_Nl_free K x Φ y) ^ (n - k - 1) * G_force x y
  let B_dom : ℝ := (n - k) * (2 / ε) * (1 + (2 / 3) * b * K * L) ^ (n - k - 1) *
    ((δ + 1) + (2 / 3) * K * L₁ * b)
  have hs_nhds : Metric.ball ε (ε / 2) ∈ 𝓝 ε := Metric.ball_mem_nhds ε (half_pos hε)
  have hF_meas : ∀ᶠ x in 𝓝 ε, AEStronglyMeasurable (F x) μ := by
    filter_upwards [hs_nhds] with x hx
    have hx_abs : |x - ε| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hx_pos : 0 < x := by linarith [(abs_lt.mp hx_abs).1]
    exact (continuous_posPart_rpow (by linarith)).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub
        ((aestronglyMeasurable_wFree K x hΦ_cont hx_pos S).const_mul (b / n)))
  have hW_lb_ε : ∀ᵐ y ∂μ, -((N : ℝ) * K * L) ≤ W_Nl_free K ε Φ y :=
    wFree_bddBelow_ae_of_bound hL_nn
      (fun {ε'} hε' m y hy ↦ by simpa only [neg_mul] using hL hε' m y hy) N l hK hε R
  have hF_int : Integrable (F ε) μ :=
    integrableOn_posPart_energy (aestronglyMeasurable_wFree K ε hΦ_cont hε S) hW_lb_ε
      (by positivity) (div_nonneg hb hn_pos.le) (by linarith) hR_pos
  have hF'_meas : AEStronglyMeasurable (F' ε) μ :=
    (((continuous_posPart_rpow (by linarith)).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub
        ((aestronglyMeasurable_wFree K ε hΦ_cont hε S).const_mul (b / n)))).const_mul
      ((n - k) * ε⁻¹)).mul (aestronglyMeasurable_wForce ((b / n) * K) ε hΦ'_cont hε S)
  have h_bound : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball ε (ε / 2), ‖F' x y‖ ≤ B_dom := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy x hx
    have hx_abs : |x - ε| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hx_ge : ε / 2 ≤ x := by linarith [(abs_lt.mp hx_abs).1]
    have hx_pos : 0 < x := by linarith
    have hx_inv : x⁻¹ ≤ 2 / ε :=
      (inv_le_inv₀ hx_pos (half_pos hε)).mpr hx_ge |>.trans_eq (by field_simp [hε.ne'])
    let u : ℝ := (b / n) * W_Nl_free K x Φ y
    dsimp only [F', B_dom]
    rcases le_or_gt 1 u with hu1 | hu1
    · rw [show (b / n) * W_Nl_free K x Φ y = u from rfl, posPart_of_nonpos (by linarith),
        Real.zero_rpow (by linarith), mul_zero, zero_mul, norm_zero]
      positivity
    · have hu_lb : -((2 / 3) * b * K * L) ≤ u := by
        dsimp only [u]; rw [W_Nl_free_def]
        have h1 := mul_le_mul_of_nonneg_left (hL hx_pos m y hy)
          (mul_nonneg (div_nonneg hb hn_pos.le) hK)
        have hmN : (m : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N l
        have hcalc : (b / n) * K * (-(m : ℝ) * L) ≥ -((2 / 3) * b * K * L) := by
          have : (b / n) * K * ((m : ℝ) * L) ≤ (b / n) * K * ((N : ℝ) * L) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmN hL_nn) (by positivity)
          have heq : (b / n) * K * ((N : ℝ) * L) = (2 / 3) * b * K * L := by
            dsimp only [n]; field_simp [hN_ne]
          linarith
        linarith
      have hpos_le : posPart (1 - u) ^ (n - k - 1) ≤ (1 + (2 / 3) * b * K * L) ^ (n - k - 1) :=
        Real.rpow_le_rpow (posPart_nonneg _)
          (by rw [posPart_def]; exact max_le (by linarith) (by positivity)) (by linarith)
      have hG_le : ‖G_force x y‖ ≤ (δ + 1) + (2 / 3) * K * L₁ * b := by
        dsimp only [G_force]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have hsum_abs : |∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
              (‖y i - y j‖ / x) * Φ' (‖y i - y j‖ / x)| ≤
            ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
              (‖y i - y j‖ / x) * |Φ' (‖y i - y j‖ / x)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) hx_pos.le)]))
        have hwf := weighted_force_sum_le_any hL₁_nn hL₁ hx_pos (Nat.sub_le N l) hy
        have hmul := mul_le_mul_of_nonneg_left (hsum_abs.trans hwf)
          (by positivity : 0 ≤ (b / n) * K)
        have hrew : (b / n) * K * ((δ + 1) *
            (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / x)) + (N : ℝ) * L₁) =
            (δ + 1) * u + (2 / 3) * K * L₁ * b := by
          dsimp only [u, n]; rw [W_Nl_free_def]; field_simp [hN_ne]
        rw [hrew] at hmul
        have hdu : (δ + 1) * u ≤ δ + 1 := by nlinarith
        linarith
      have hnk_nn : 0 ≤ n - k := by linarith
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hnk_nn,
        Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        Real.norm_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _)]
      exact mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hx_inv hnk_nn) hpos_le
          (Real.rpow_nonneg (posPart_nonneg _) _) (mul_nonneg hnk_nn (by positivity)))
        hG_le (norm_nonneg _)
        (mul_nonneg (mul_nonneg hnk_nn (by positivity)) (Real.rpow_nonneg (by positivity) _))
  have h_diff : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball ε (ε / 2), HasDerivAt (F · y) (F' x y) x := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy x hx
    have hx_abs : |x - ε| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hx_pos : 0 < x := by linarith [(abs_lt.mp hx_abs).1]
    have hpair : ∀ i : Fin m, ∀ j ∈ Finset.univ.erase i,
        HasDerivAt (fun x' : ℝ ↦ Φ (‖y i - y j‖ / x'))
          (-x⁻¹ * ((‖y i - y j‖ / x) * Φ' (‖y i - y j‖ / x))) x := fun i j hj ↦ by
      have hd_pos : 0 < ‖y i - y j‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hy h).symm)
      have hdiv : HasDerivAt (fun x' : ℝ ↦ ‖y i - y j‖ / x')
          (‖y i - y j‖ * (-(x ^ 2)⁻¹)) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv hx_pos.ne').const_mul ‖y i - y j‖
      have hcomp := (hΦ_deriv _ (div_pos hd_pos hx_pos)).comp x hdiv
      exact hcomp.congr_deriv (by field_simp [hx_pos.ne'])
    have hW_deriv : HasDerivAt (fun x' : ℝ ↦ W_Nl_free K x' Φ y)
        (-x⁻¹ * (K * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (‖y i - y j‖ / x) * Φ' (‖y i - y j‖ / x))) x := by
      have hs1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j hj ↦ hpair i j hj).const_mul K
      refine (hs1.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦
        (W_Nl_free_def ..).symm)).congr_deriv ?_
      simp_rw [← Finset.mul_sum]; ring
    have hinner : HasDerivAt (fun x' : ℝ ↦ 1 - (b / n) * W_Nl_free K x' Φ y)
        (x⁻¹ * G_force x y) x := by
      have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hW_deriv.const_mul (b / n))
      exact h1.congr_deriv (by dsimp only [G_force]; ring)
    exact ((hasDerivAt_posPart_rpow hp _).comp x hinner).congr_deriv (by dsimp only [F']; ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int hF'_meas
    h_bound (integrable_const B_dom) h_diff).2.const_mul (volume.real R ^ (-(m : ℝ)))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
    (C_Nkl_pow_def ..).symm)).congr_deriv ?_
  have hpull : (∫ y, F' ε y ∂μ) = (n - k) * ε⁻¹ *
      ∫ y, posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k - 1) * G_force ε y ∂μ := by
    simp_rw [F', mul_assoc]; rw [integral_const_mul, integral_const_mul]
  rw [hpull]; ring

/-- Continuity of `ρ ↦ C_Nkl_rho N k l K D Φ R ρ b` on `(0, ∞)` when `1 < 3 N / 2 - k`. -/
theorem continuousOn_C_Nkl_rho_left {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K D b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hD : 0 < D) (hb : 0 ≤ b) {R : Set Space3} (hR_pos : 0 < volume.real R) :
    ContinuousOn (fun ρ ↦ C_Nkl_rho N k l K D Φ R ρ b) (Ioi 0) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hε_cont : ContinuousOn (fun ρ : ℝ ↦ (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ))
      (Ioi 0) :=
    ((continuousOn_id.mul continuousOn_const).div_const _).rpow_const fun _ _ ↦
      Or.inr (by norm_num)
  have hpow_cont : ContinuousOn (fun ε' : ℝ ↦ C_Nkl_pow N k l K ε' Φ R b) (Ioi 0) :=
    fun ε' hε' ↦
      (hasDerivAt_eps_C_Nkl_pow hΦ hN hp hK hε' hb hR_pos).continuousAt.continuousWithinAt
  have hmaps : MapsTo (fun ρ : ℝ ↦ (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ))
      (Ioi 0) (Ioi 0) :=
    fun ρ hρ ↦ Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos) (mul_pos hN_pos hD)) _
  have hcomp := (hpow_cont.comp hε_cont hmaps).rpow_const (p := (3 * (N : ℝ) / 2 - k)⁻¹)
    fun _ _ ↦ Or.inr (inv_nonneg.mpr (by linarith))
  exact hcomp.congr fun ρ _ ↦ by rw [C_Nkl_rho_def, C_Nkl_def]; rfl

/-- Differentiability of `ρ ↦ C_Nkl_rho N k l K D Φ R ρ b` at `ρ > 0` when `0 < C_Nkl_rho`. -/
theorem hasDerivAt_C_Nkl_rho_left {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K D ρ b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hD : 0 < D) (hρ : 0 < ρ) (hb : 0 ≤ b) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (hC_pos : 0 < C_Nkl_rho N k l K D Φ R ρ b) :
    let n := 3 * (N : ℝ) / 2
    let ε := (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
    HasDerivAt (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b)
      ((1 / 3) * ρ⁻¹ * (C_Nkl_rho N k l K D Φ R ρ b) ^ (1 - (n - k)) *
        volume.real R ^ (-((N - l : ℕ) : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
          posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k - 1) *
            ((b / n) * K * ∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i,
              (‖y i - y j‖ / ε) * Φ' (‖y i - y j‖ / ε))) ρ := by
  intro n ε
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let c : ℝ := volume.real R / ((N : ℝ) * D)
  have hc_pos : 0 < c := div_pos hR_pos (mul_pos hN_pos hD)
  have hε_pos : 0 < ε :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos) (mul_pos hN_pos hD)) _
  have hε_deriv : HasDerivAt (fun ρ' : ℝ ↦ (ρ' * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ))
      ((1 / 3) * ρ⁻¹ * ε) ρ := by
    have hlin : HasDerivAt (fun ρ' : ℝ ↦ ρ' * c) c ρ := by
      simpa using (hasDerivAt_id ρ).mul_const c
    have hd := hlin.rpow_const (p := (1 / 3 : ℝ)) (Or.inl (mul_pos hρ hc_pos).ne')
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun ρ' ↦ by
      dsimp only [c]; rw [mul_div_assoc])).congr_deriv ?_
    have hrpow : (ρ * c) ^ ((1 / 3 : ℝ) - 1) * c = ρ⁻¹ * ε := by
      calc (ρ * c) ^ ((1 / 3 : ℝ) - 1) * c
          = ((ρ * c) ^ (1 / 3 : ℝ) * (ρ * c) ^ (-1 : ℝ)) * c := by
            rw [← Real.rpow_add (mul_pos hρ hc_pos)]; ring_nf
        _ = ε * (ρ * c)⁻¹ * c := by
            rw [Real.rpow_neg_one]; dsimp only [ε, c]; rw [mul_div_assoc]
        _ = ρ⁻¹ * ε := by field_simp [hρ.ne', hc_pos.ne']
    rw [mul_assoc (1 / 3), ← hrpow]; ring
  have hp0 : 0 < n - k := by dsimp only [n]; linarith
  have hpow_pos : 0 < C_Nkl_pow N k l K ε Φ R b := by
    rw [C_Nkl_rho_def] at hC_pos
    exact (c_nkl_pos_iff_pow_pos hp0).mp hC_pos
  have hd_pow :=
    (hasDerivAt_eps_C_Nkl_pow (l := l) hΦ hN hp hK hε_pos hb hR_pos).comp ρ hε_deriv
  have hd_root := hd_pow.rpow_const (p := (n - k)⁻¹) (Or.inl hpow_pos.ne')
  refine (hd_root.congr_of_eventuallyEq (Eventually.of_forall fun ρ' ↦ by
    dsimp only [Function.comp_def]; rw [C_Nkl_rho_def, C_Nkl_def])).congr_deriv ?_
  have hrpow_eq : (C_Nkl_pow N k l K ε Φ R b) ^ ((n - k)⁻¹ - 1) =
      (C_Nkl_rho N k l K D Φ R ρ b) ^ (1 - (n - k)) := by
    rw [C_Nkl_rho_def, C_Nkl_def, ← Real.rpow_mul hpow_pos.le]
    congr 1; dsimp only [n]
    rw [mul_sub, mul_one, inv_mul_cancel₀ (by linarith)]
  dsimp only [Function.comp_def, n] at hrpow_eq ⊢
  rw [hrpow_eq]
  set I := ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
    posPart (1 - (b / (3 * (N : ℝ) / 2)) * W_Nl_free K ε Φ y) ^ (3 * (N : ℝ) / 2 - k - 1) *
      ((b / (3 * (N : ℝ) / 2)) * K * ∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i,
        (‖y i - y j‖ / ε) * Φ' (‖y i - y j‖ / ε))
  calc (((3 * (N : ℝ) / 2 - k) * ε⁻¹ * volume.real R ^ (-((N - l : ℕ) : ℝ)) * I) *
          ((1 / 3) * ρ⁻¹ * ε)) * (3 * (N : ℝ) / 2 - k)⁻¹ *
        (C_Nkl_rho N k l K D Φ R ρ b) ^ (1 - (3 * (N : ℝ) / 2 - k))
      = ((3 * (N : ℝ) / 2 - k) * (3 * (N : ℝ) / 2 - k)⁻¹) * (ε⁻¹ * ε) *
          ((1 / 3) * ρ⁻¹ * (C_Nkl_rho N k l K D Φ R ρ b) ^ (1 - (3 * (N : ℝ) / 2 - k)) *
            volume.real R ^ (-((N - l : ℕ) : ℝ)) * I) := by ring
    _ = (1 / 3) * ρ⁻¹ * (C_Nkl_rho N k l K D Φ R ρ b) ^ (1 - (3 * (N : ℝ) / 2 - k)) *
          volume.real R ^ (-((N - l : ℕ) : ℝ)) * I := by
        rw [mul_inv_cancel₀ (by linarith), inv_mul_cancel₀ hε_pos.ne', one_mul, one_mul]

/-- Repaired free-pair `ρ`-derivative identity `(6.21)` of Lemma 6.2b for `C_Nkl_rho`. -/
theorem rho_deriv_C_Nkl_pow_eq {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) {N l : ℕ} (hN : 1 ≤ N)
    {k K D ρ b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hD : 0 < D) (hρ : 0 < ρ) (hb : 0 ≤ b) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (hC_pos : 0 < C_Nkl_rho N k l K D Φ R ρ b) :
    let n := 3 * (N : ℝ) / 2
    let ε := (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
    ρ * (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
        deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ =
      (1 / 3) * volume.real R ^ (-((N - l : ℕ) : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
          posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k - 1) *
            ((b / n) * K * ∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i,
              (‖y i - y j‖ / ε) * Φ' (‖y i - y j‖ / ε)) := by
  intro n ε
  rw [(hasDerivAt_C_Nkl_rho_left hΦ hN hp hK hD hρ hb hR_pos hC_pos).deriv]
  have hcancel : (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
      (C_Nkl_rho N k l K D Φ R ρ b) ^ (1 - (n - k)) = 1 := by
    rw [← Real.rpow_add hC_pos, show n - k - 1 + (1 - (n - k)) = 0 by ring, Real.rpow_zero]
  set I := ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
    posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k - 1) *
      ((b / n) * K * ∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i,
        (‖y i - y j‖ / ε) * Φ' (‖y i - y j‖ / ε))
  calc ρ * (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
        ((1 / 3) * ρ⁻¹ * (C_Nkl_rho N k l K D Φ R ρ b) ^ (1 - (n - k)) *
          volume.real R ^ (-((N - l : ℕ) : ℝ)) * I)
      = (ρ * ρ⁻¹) * ((C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
          (C_Nkl_rho N k l K D Φ R ρ b) ^ (1 - (n - k))) *
          ((1 / 3) * volume.real R ^ (-((N - l : ℕ) : ℝ)) * I) := by ring
    _ = (1 / 3) * volume.real R ^ (-((N - l : ℕ) : ℝ)) * I := by
        rw [mul_inv_cancel₀ hρ.ne', hcancel, one_mul, one_mul]

/-- Parameterized `(6.17c)` bound for any weighted-force constant `L₁ ≥ 0`. -/
theorem abs_rho_deriv_C_Nkl_le_of_force_bound {Φ Φ' : ℝ → ℝ} {s δ L₁ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) (hL₁_nn : 0 ≤ L₁)
    (hL₁ : ∀ {ε : ℝ}, 0 < ε → ∀ (M : ℕ) [NeZero M] (x : Fin M → Space3),
      Function.Injective x →
      (M : ℝ)⁻¹ * ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i,
        (‖x i - x j‖ / ε) * |Φ' (‖x i - x j‖ / ε)| ≤
        (δ + 1) * (M : ℝ)⁻¹ *
          ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, Φ (‖x i - x j‖ / ε) + L₁)
    {N l : ℕ} (hN : 1 ≤ N) {k K D ρ b : ℝ} (hp : 1 < 3 * (N : ℝ) / 2 - k)
    (hK : 0 ≤ K) (hD : 0 < D) (hρ : 0 < ρ) (hb : 0 < b) {R : Set Space3}
    (hR_pos : 0 < volume.real R) (hC_pos : 0 < C_Nkl_rho N k l K D Φ R ρ b) :
    |ρ * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ * deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| ≤
      (2 / 9) * K * L₁ * b -
        ((2 / 9) * K * L₁ * b + (δ + 1) / 3) *
          (b * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ * deriv (C_Nkl_rho N k l K D Φ R ρ) b) := by
  let n : ℝ := 3 * (N : ℝ) / 2
  have hnk : 1 < n - k := hp
  let m : ℕ := N - l
  let S : Set (Config3 m) := Set.pi Set.univ (fun _ : Fin m ↦ R)
  let ε : ℝ := (ρ * volume.real R / ((N : ℝ) * D)) ^ (1 / 3 : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn_pos : 0 < n := by dsimp only [n]; linarith
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos (mul_pos hρ hR_pos) (mul_pos hN_pos hD)) _
  have hC_eps_pos : 0 < C_Nkl N k l K ε Φ R b := by rwa [← C_Nkl_rho_def]
  have h621 := rho_deriv_C_Nkl_pow_eq hΦ hN hp hK hD hρ hb.le hR_pos hC_pos
  obtain ⟨L, hL_nn, hL⟩ := morrey_pair_sum_lower_bound_rescaled hΦ
  obtain ⟨_, _, _, hΦ'_cont, _, _, _, _, _⟩ := (hasMorreyPairPotential_iff Φ Φ' s δ).mp hΦ
  have hΦ_cont := hasMorreyPairPotential_continuousOn hΦ
  have hW_meas := aestronglyMeasurable_wFree K ε hΦ_cont hε_pos S
  have hW_lb : ∀ᵐ y ∂(volume.restrict S), -((N : ℝ) * K * L) ≤ W_Nl_free K ε Φ y :=
    wFree_bddBelow_ae_of_bound hL_nn
      (fun {ε'} hε' m y hy ↦ by simpa only [neg_mul] using hL hε' m y hy) N l hK hε_pos R
  let P : Config3 m → ℝ := fun y ↦ posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k - 1)
  let G : Config3 m → ℝ := fun y ↦
    (b / n) * K * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      (‖y i - y j‖ / ε) * Φ' (‖y i - y j‖ / ε)
  have hP_int : IntegrableOn P S :=
    integrableOn_posPart_energy hW_meas hW_lb (by positivity) (div_nonneg hb.le hn_pos.le)
      (by linarith) hR_pos
  have hPW_int : IntegrableOn (fun y ↦ P y * (-(1 / n) * W_Nl_free K ε Φ y)) S := by
    have h_fin_S := fact_volume_pi_lt_top m hR_pos
    let B_w : ℝ := max ((1 + (b / n) * ((N : ℝ) * K * L)) ^ (n - k - 1) *
      (((N : ℝ) * K * L) / n)) (1 / b)
    refine Integrable.of_bound (((continuous_posPart_rpow (by linarith)).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (hW_meas.const_mul (b / n)))).mul
      (hW_meas.const_mul (-(1 / n)))) B_w ?_
    filter_upwards [hW_lb] with y hy
    dsimp only [P, B_w]
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (posPart_nonneg _) _)]
    rcases le_or_gt (W_Nl_free K ε Φ y) 0 with hW0 | hW0
    · have h1 : posPart (1 - (b / n) * W_Nl_free K ε Φ y) ≤ 1 + (b / n) * ((N : ℝ) * K * L) := by
        rw [posPart_def]
        exact max_le (by nlinarith [mul_le_mul_of_nonneg_left hy (div_nonneg hb.le hn_pos.le)])
          (by positivity)
      have h2 : ‖-(1 / n) * W_Nl_free K ε Φ y‖ ≤ ((N : ℝ) * K * L) / n := by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hn_pos),
          abs_of_nonpos hW0]
        exact (mul_le_mul_of_nonneg_left (by linarith : -W_Nl_free K ε Φ y ≤ (N : ℝ) * K * L)
          (by positivity)).trans_eq (by ring)
      exact (mul_le_mul (Real.rpow_le_rpow (posPart_nonneg _) h1 (by linarith)) h2
        (norm_nonneg _) (by positivity)).trans (le_max_left _ _)
    · rcases le_or_gt 1 ((b / n) * W_Nl_free K ε Φ y) with h1 | h1
      · rw [posPart_of_nonpos (by linarith), Real.zero_rpow (by linarith), zero_mul]
        exact le_trans (by positivity : (0 : ℝ) ≤ 1 / b) (le_max_right _ _)
      · have hw_lt : (1 / n) * W_Nl_free K ε Φ y < 1 / b := by
          have : b * ((1 / n) * W_Nl_free K ε Φ y) < 1 := by
            rw [← mul_assoc, mul_one_div]; exact h1
          exact (lt_div_iff₀' hb).mpr this
        have h2 : ‖-(1 / n) * W_Nl_free K ε Φ y‖ ≤ 1 / b := by
          rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_of_pos (by positivity)]
          exact hw_lt.le
        have hbnW : 0 ≤ (b / n) * W_Nl_free K ε Φ y := by positivity
        have hp1_le : posPart (1 - (b / n) * W_Nl_free K ε Φ y) ^ (n - k - 1) ≤ 1 :=
          Real.rpow_le_one (posPart_nonneg _)
            (by rw [posPart_def]; exact max_le (by linarith) zero_le_one) (by linarith)
        exact ((mul_le_mul hp1_le h2 (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)).trans (le_max_right _ _)
  have hPG_bound_ae : ∀ᵐ y ∂(volume.restrict S),
      ‖P y * G y‖ ≤ (δ + 1) * (P y * ((b / n) * W_Nl_free K ε Φ y)) +
        (2 / 3) * K * L₁ * b * P y := by
    filter_upwards [ae_restrict_of_ae (ae_injective_config3 m)] with y hy
    have hP_nn : 0 ≤ P y := Real.rpow_nonneg (posPart_nonneg _) _
    rw [norm_mul, Real.norm_of_nonneg hP_nn]
    have hG_le : ‖G y‖ ≤ (δ + 1) * ((b / n) * W_Nl_free K ε Φ y) + (2 / 3) * K * L₁ * b := by
      dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hsum_abs : |∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            (‖y i - y j‖ / ε) * Φ' (‖y i - y j‖ / ε)| ≤
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            (‖y i - y j‖ / ε) * |Φ' (‖y i - y j‖ / ε)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg _) hε_pos.le)]))
      have hwf := weighted_force_sum_le_any hL₁_nn hL₁ hε_pos (Nat.sub_le N l) hy
      have hmul := mul_le_mul_of_nonneg_left (hsum_abs.trans hwf)
        (by positivity : 0 ≤ (b / n) * K)
      have hrew : (b / n) * K * ((δ + 1) *
          (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε)) + (N : ℝ) * L₁) =
          (δ + 1) * ((b / n) * W_Nl_free K ε Φ y) + (2 / 3) * K * L₁ * b := by
        dsimp only [n]; rw [W_Nl_free_def]; field_simp [hN_pos.ne']
      rwa [hrew] at hmul
    exact (mul_le_mul_of_nonneg_left hG_le hP_nn).trans_eq (by ring)
  have hrhs_dom_int : IntegrableOn
      (fun y ↦ (δ + 1) * (P y * ((b / n) * W_Nl_free K ε Φ y)) +
        (2 / 3) * K * L₁ * b * P y) S := by
    have hPW_b : IntegrableOn (fun y ↦ P y * ((b / n) * W_Nl_free K ε Φ y)) S :=
      (hPW_int.const_mul (-b)).congr (Eventually.of_forall fun y ↦ by dsimp only; ring)
    exact (hPW_b.const_mul (δ + 1)).add (hP_int.const_mul ((2 / 3) * K * L₁ * b))
  have hPG_norm_int : IntegrableOn (fun y ↦ ‖P y * G y‖) S :=
    hrhs_dom_int.mono' (((continuous_posPart_rpow (by linarith)).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (hW_meas.const_mul (b / n)))).mul
      (aestronglyMeasurable_wForce ((b / n) * K) ε hΦ'_cont hε_pos S)).norm
      (hPG_bound_ae.mono fun y hy ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hy)
  have hint_abs_le : |∫ y in S, P y * G y| ≤
      (δ + 1) * (∫ y in S, P y * ((b / n) * W_Nl_free K ε Φ y)) +
        (2 / 3) * K * L₁ * b * ∫ y in S, P y := by
    have h1 : |∫ y in S, P y * G y| ≤ ∫ y in S, ‖P y * G y‖ := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun y ↦ P y * G y)
    have h2 := integral_mono_ae hPG_norm_int hrhs_dom_int hPG_bound_ae
    have hPW_b : IntegrableOn (fun y ↦ P y * ((b / n) * W_Nl_free K ε Φ y)) S :=
      (hPW_int.const_mul (-b)).congr (Eventually.of_forall fun y ↦ by dsimp only; ring)
    rw [integral_add (hPW_b.const_mul _) (hP_int.const_mul _), integral_const_mul,
      integral_const_mul] at h2
    exact h1.trans h2
  have h618 := C_Nkl_pow_sub_one_mul_deriv_eq hΦ hN hp hK hε_pos hb hR_pos hC_eps_pos
  have h617b := b_mul_inv_C_Nkl_deriv_eq hΦ hN hp hK hε_pos hb hR_pos hC_eps_pos
  have hInt_PW_eq : volume.real R ^ (-(m : ℝ)) *
      (∫ y in S, P y * ((b / n) * W_Nl_free K ε Φ y)) =
      -b * (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
        deriv (C_Nkl_rho N k l K D Φ R ρ) b := by
    have hrew : (∫ y in S, P y * ((b / n) * W_Nl_free K ε Φ y)) =
        -b * ∫ y in S, P y * (-(1 / n) * W_Nl_free K ε Φ y) := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [hrew, show C_Nkl_rho N k l K D Φ R ρ = C_Nkl N k l K ε Φ R from
      funext fun b' ↦ C_Nkl_rho_def ..]
    dsimp only [P, m, n] at h618 ⊢
    rw [mul_left_comm, ← h618, mul_assoc]
  have hInt_P_eq : volume.real R ^ (-(m : ℝ)) * (∫ y in S, P y) =
      C_Nkl_pow N (k + 1) l K ε Φ R b := by
    rw [C_Nkl_pow_def]; dsimp only [P, m, n]
    congr 2; ext y; congr 1; ring
  have habs_pow : |ρ * (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
      deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| ≤
      ((δ + 1) / 3) * (-b * (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
        deriv (C_Nkl_rho N k l K D Φ R ρ) b) +
        (2 / 9) * K * L₁ * b * C_Nkl_pow N (k + 1) l K ε Φ R b := by
    rw [h621, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (1 / 3) * volume.real R ^ (-(m : ℝ)))]
    have hmul := mul_le_mul_of_nonneg_left hint_abs_le
      (by positivity : 0 ≤ (1 / 3) * volume.real R ^ (-(m : ℝ)))
    calc (1 / 3) * volume.real R ^ (-(m : ℝ)) * |∫ y in S, P y * G y|
        ≤ (1 / 3) * volume.real R ^ (-(m : ℝ)) *
            ((δ + 1) * (∫ y in S, P y * ((b / n) * W_Nl_free K ε Φ y)) +
              (2 / 3) * K * L₁ * b * ∫ y in S, P y) := hmul
      _ = ((δ + 1) / 3) *
            (volume.real R ^ (-(m : ℝ)) * ∫ y in S, P y * ((b / n) * W_Nl_free K ε Φ y)) +
            (2 / 9) * K * L₁ * b * (volume.real R ^ (-(m : ℝ)) * ∫ y in S, P y) := by ring
      _ = _ := by rw [hInt_PW_eq, hInt_P_eq]
  have hmul_inv := mul_le_mul_of_nonneg_left habs_pow
    (Real.rpow_nonneg hC_pos.le (-(n - k)))
  have hlhs_eq : (C_Nkl_rho N k l K D Φ R ρ b) ^ (-(n - k)) *
      |ρ * (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
        deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| =
      |ρ * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ *
        deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| := by
    rw [← abs_of_pos (Real.rpow_pos_of_pos hC_pos (-(n - k))), ← abs_mul]
    congr 1
    calc (C_Nkl_rho N k l K D Φ R ρ b) ^ (-(n - k)) *
          (ρ * (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
            deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ)
        = ρ * ((C_Nkl_rho N k l K D Φ R ρ b) ^ (-(n - k)) *
            (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1)) *
            deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ := by ring
      _ = _ := by
          rw [← Real.rpow_add hC_pos, show -(n - k) + (n - k - 1) = -1 by ring,
            Real.rpow_neg_one]
  have hrhs_eq : (C_Nkl_rho N k l K D Φ R ρ b) ^ (-(n - k)) *
      (((δ + 1) / 3) * (-b * (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
        deriv (C_Nkl_rho N k l K D Φ R ρ) b) +
        (2 / 9) * K * L₁ * b * C_Nkl_pow N (k + 1) l K ε Φ R b) =
      (2 / 9) * K * L₁ * b -
        ((2 / 9) * K * L₁ * b + (δ + 1) / 3) *
          (b * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ * deriv (C_Nkl_rho N k l K D Φ R ρ) b) := by
    have hpow1 : (C_Nkl_rho N k l K D Φ R ρ b) ^ (-(n - k)) *
        (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) =
        (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ := by
      rw [← Real.rpow_add hC_pos, show -(n - k) + (n - k - 1) = -1 by ring, Real.rpow_neg_one]
    have hpow2 : (C_Nkl_rho N k l K D Φ R ρ b) ^ (-(n - k)) *
        C_Nkl_pow N (k + 1) l K ε Φ R b =
        1 - b * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ * deriv (C_Nkl_rho N k l K D Φ R ρ) b := by
      rw [show C_Nkl_rho N k l K D Φ R ρ = C_Nkl N k l K ε Φ R from
        funext fun b' ↦ C_Nkl_rho_def ..]
      dsimp only [n]; linarith [h617b]
    calc (C_Nkl_rho N k l K D Φ R ρ b) ^ (-(n - k)) *
          (((δ + 1) / 3) * (-b * (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1) *
            deriv (C_Nkl_rho N k l K D Φ R ρ) b) +
            (2 / 9) * K * L₁ * b * C_Nkl_pow N (k + 1) l K ε Φ R b)
        = -((δ + 1) / 3) * b * ((C_Nkl_rho N k l K D Φ R ρ b) ^ (-(n - k)) *
            (C_Nkl_rho N k l K D Φ R ρ b) ^ (n - k - 1)) *
            deriv (C_Nkl_rho N k l K D Φ R ρ) b +
            (2 / 9) * K * L₁ * b *
              ((C_Nkl_rho N k l K D Φ R ρ b) ^ (-(n - k)) *
                C_Nkl_pow N (k + 1) l K ε Φ R b) := by ring
      _ = _ := by rw [hpow1, hpow2]; ring
  rwa [hlhs_eq, hrhs_eq] at hmul_inv

/-- Uniform `ρ`-derivative estimate `(6.17c)` of Lemma 6.2b for `C_Nkl_rho`, retaining the explicit
potential coupling factor `K * L₁` with an `N`-independent constant `L₁ ≥ 0`. -/
theorem abs_rho_deriv_C_Nkl_le {Φ Φ' : ℝ → ℝ} {s δ : ℝ} (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L₁ ≥ 0, ∀ {N l : ℕ} {k K D ρ b : ℝ} {R : Set Space3},
      1 ≤ N → 1 < 3 * (N : ℝ) / 2 - k → 0 ≤ K → 0 < D → 0 < ρ → 0 < b → 0 < volume.real R →
      0 < C_Nkl_rho N k l K D Φ R ρ b →
      |ρ * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ *
          deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| ≤
        (2 / 9) * K * L₁ * b -
          ((2 / 9) * K * L₁ * b + (δ + 1) / 3) *
            (b * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ * deriv (C_Nkl_rho N k l K D Φ R ρ) b) := by
  obtain ⟨L₁, hL₁_nn, hL₁⟩ := weightedForce_sum_le_potential_rescaled hΦ
  exact ⟨L₁, hL₁_nn, fun hN hp hK hD hρ hb hR_pos hC_pos ↦
    abs_rho_deriv_C_Nkl_le_of_force_bound hΦ hL₁_nn hL₁ hN hp hK hD hρ hb hR_pos hC_pos⟩

/-- Multiplied form of `(6.17c)` bounding `|ρ * ∂_ρ C_Nkl_rho|` without `C_Nkl_rho⁻¹`. -/
theorem abs_rho_mul_deriv_C_Nkl_rho_le {Φ Φ' : ℝ → ℝ} {s δ : ℝ}
    (hΦ : HasMorreyPairPotential Φ Φ' s δ) :
    ∃ L₁ ≥ 0, ∀ {N l : ℕ} {k K D ρ b : ℝ} {R : Set Space3},
      1 ≤ N → 1 < 3 * (N : ℝ) / 2 - k → 0 ≤ K → 0 < D → 0 < ρ → 0 < b → 0 < volume.real R →
      0 < C_Nkl_rho N k l K D Φ R ρ b →
      |ρ * deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| ≤
        (2 / 9) * K * L₁ * b * C_Nkl_rho N k l K D Φ R ρ b -
          ((2 / 9) * K * L₁ * b + (δ + 1) / 3) * b * deriv (C_Nkl_rho N k l K D Φ R ρ) b := by
  obtain ⟨L₁, hL₁_nn, hL₁⟩ := abs_rho_deriv_C_Nkl_le hΦ
  refine ⟨L₁, hL₁_nn, fun {N l k K D ρ b R} hN hp hK hD hρ hb hR_pos hC_pos ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hL₁ hN hp hK hD hρ hb hR_pos hC_pos) hC_pos.le
  have hlhs : C_Nkl_rho N k l K D Φ R ρ b *
      |ρ * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ *
        deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| =
      |ρ * deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| := by
    calc C_Nkl_rho N k l K D Φ R ρ b *
          |ρ * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ *
            deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ|
        = |C_Nkl_rho N k l K D Φ R ρ b| *
            |ρ * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ *
              deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| := by
          rw [abs_of_pos hC_pos]
      _ = |C_Nkl_rho N k l K D Φ R ρ b *
            (ρ * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ *
              deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ)| :=
          (abs_mul _ _).symm
      _ = |ρ * deriv (fun ρ' ↦ C_Nkl_rho N k l K D Φ R ρ' b) ρ| := by
          congr 1; field_simp [hC_pos.ne']
  have hrhs : C_Nkl_rho N k l K D Φ R ρ b *
      ((2 / 9) * K * L₁ * b - ((2 / 9) * K * L₁ * b + (δ + 1) / 3) *
        (b * (C_Nkl_rho N k l K D Φ R ρ b)⁻¹ * deriv (C_Nkl_rho N k l K D Φ R ρ) b)) =
      (2 / 9) * K * L₁ * b * C_Nkl_rho N k l K D Φ R ρ b -
        ((2 / 9) * K * L₁ * b + (δ + 1) / 3) * b * deriv (C_Nkl_rho N k l K D Φ R ρ) b := by
    field_simp [hC_pos.ne']
  rwa [hlhs, hrhs] at h1

/-! ### 4. Lemma 6.3 (`\label{lemmaconvex}`): Secant-Slope and Derivative Convergence -/

/-- Parameter-uniform secant-slope convergence for eventually convex functions on `[a, b]`
converging pointwise (or uniformly) to a function `g` differentiable at `x₀ ∈ (a, b)`: if
`h p z → 0` uniformly on `z ∈ Z` with `h p z ≠ 0`, then `(f p (x₀ + h p z) - f p x₀) / h p z → g'`
uniformly on `Z`. -/
theorem convexOn_tendstoUniformlyOn_slope {ι α : Type*} {l : Filter ι} {a b x₀ g' : ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {Z : Set α} {h : ι → α → ℝ}
    (hf : ∀ᶠ p in l, ConvexOn ℝ (Icc a b) (f p))
    (hfg : ∀ x ∈ Icc a b, Tendsto (fun p ↦ f p x) l (𝓝 (g x)))
    (hx₀ : x₀ ∈ Ioo a b) (hg' : HasDerivAt g g' x₀)
    (hh_ne : ∀ᶠ p in l, ∀ z ∈ Z, h p z ≠ 0)
    (hh_tend : TendstoUniformlyOn h 0 l Z) :
    TendstoUniformlyOn (fun p z ↦ (f p (x₀ + h p z) - f p x₀) / h p z) (fun _ ↦ g') l Z := by
  rcases l.eq_or_neBot with rfl | _
  · simp [TendstoUniformlyOn]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hslope_lim : Tendsto (slope g x₀) (𝓝[≠] x₀) (𝓝 g') :=
    hasDerivAt_iff_tendsto_slope.mp hg'
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hslope_lim (ε / 2) (half_pos hε)))
  let δ : ℝ := min (min (x₀ - a) (b - x₀)) (r₁ / 2)
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)) (half_pos hr₁)
  have hδ_lt_r1 : δ < r₁ :=
    (min_le_right _ _).trans_lt (by linarith : r₁ / 2 < r₁)
  have hδ_le_l : δ ≤ x₀ - a := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_r : δ ≤ b - x₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hxl_mem : x₀ - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hxr_mem : x₀ + δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hgR_lt : (g (x₀ + δ) - g x₀) / δ < g' + ε / 2 := by
    have hd : dist (x₀ + δ) x₀ < r₁ := by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    have h1 := hr₁_bd hd (fun h : x₀ + δ = x₀ ↦ hδ.ne' (by linarith))
    rw [Real.dist_eq, slope_def_field, add_sub_cancel_left] at h1
    linarith [(abs_lt.mp h1).2]
  have hgL_gt : g' - ε / 2 < (g x₀ - g (x₀ - δ)) / δ := by
    have hd : dist (x₀ - δ) x₀ < r₁ := by
      rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    have h1 := hr₁_bd hd (fun h : x₀ - δ = x₀ ↦ hδ.ne' (by linarith))
    rw [Real.dist_eq, slope_comm, slope_def_field, sub_sub_cancel] at h1
    linarith [(abs_lt.mp h1).1]
  have htendR : Tendsto (fun p ↦ (f p (x₀ + δ) - f p x₀) / δ) l
      (𝓝 ((g (x₀ + δ) - g x₀) / δ)) :=
    ((hfg (x₀ + δ) hxr_mem).sub (hfg x₀ (Ioo_subset_Icc_self hx₀))).div_const δ
  have htendL : Tendsto (fun p ↦ (f p x₀ - f p (x₀ - δ)) / δ) l
      (𝓝 ((g x₀ - g (x₀ - δ)) / δ)) :=
    ((hfg x₀ (Ioo_subset_Icc_self hx₀)).sub (hfg (x₀ - δ) hxl_mem)).div_const δ
  have hevR : ∀ᶠ p in l, (f p (x₀ + δ) - f p x₀) / δ < g' + ε :=
    htendR.eventually (gt_mem_nhds (by linarith))
  have hevL : ∀ᶠ p in l, g' - ε < (f p x₀ - f p (x₀ - δ)) / δ :=
    htendL.eventually (lt_mem_nhds (by linarith))
  have hev_h : ∀ᶠ p in l, ∀ z ∈ Z, |h p z| < δ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh_tend δ hδ] with p hp z hz
    simpa [Real.dist_eq] using hp z hz
  filter_upwards [hf, hh_ne, hev_h, hevL, hevR] with p hconv hne hsmall hL hR z hz
  let t : ℝ := h p z
  have ht_ne : t ≠ 0 := hne z hz
  have ht_abs : |t| < δ := hsmall z hz
  have hxt_mem : x₀ + t ∈ Icc a b :=
    ⟨by linarith [(abs_lt.mp ht_abs).1, hxl_mem.1],
     by linarith [(abs_lt.mp ht_abs).2, hxr_mem.2]⟩
  have hx0_mem : x₀ ∈ Icc a b := Ioo_subset_Icc_self hx₀
  have hbounds : (f p x₀ - f p (x₀ - δ)) / δ ≤ (f p (x₀ + t) - f p x₀) / t ∧
      (f p (x₀ + t) - f p x₀) / t ≤ (f p (x₀ + δ) - f p x₀) / δ := by
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have h1 := hconv.secant_mono hx0_mem hxl_mem hxt_mem (by linarith) (by linarith)
        (by linarith [(abs_lt.mp ht_abs).1])
      have h2 := hconv.slope_mono_adjacent hxt_mem hxr_mem (by linarith : x₀ + t < x₀)
        (by linarith)
      have h1' : (f p x₀ - f p (x₀ - δ)) / δ ≤ (f p (x₀ + t) - f p x₀) / t := by
        rw [show x₀ - δ - x₀ = -δ by ring, add_sub_cancel_left, ← neg_sub (f p x₀),
          neg_div_neg_eq] at h1
        exact h1
      have h2' : (f p (x₀ + t) - f p x₀) / t ≤ (f p (x₀ + δ) - f p x₀) / δ := by
        rw [show x₀ - (x₀ + t) = -t by ring, ← neg_sub (f p (x₀ + t)), neg_div_neg_eq,
          add_sub_cancel_left] at h2
        exact h2
      exact ⟨h1', h2'⟩
    · have h1 := hconv.slope_mono_adjacent hxl_mem hxt_mem (by linarith)
        (by linarith : x₀ < x₀ + t)
      have h2 := hconv.secant_mono hx0_mem hxt_mem hxr_mem (by linarith) (by linarith)
        (by linarith [(abs_lt.mp ht_abs).2])
      exact ⟨by simpa [sub_sub_cancel, add_sub_cancel_left] using h1,
        by simpa [add_sub_cancel_left] using h2⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩

/-- **Lemma 6.3 (`\label{lemmaconvex}`, secant-slope limit).** If convex functions `f p` on `[a, b]`
converge uniformly on `[a, b]` to `f`, `f'(x₀) = f'` exists at `x₀ ∈ (a, b)`, and `h p → 0` with
`h p ≠ 0`, then `(f p (x₀ + h p) - f p x₀) / h p → f'`. -/
theorem convexOn_tendsto_slope_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {a b x₀ f' : ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {h : ι → ℝ}
    (hf : ∀ᶠ p in l, ConvexOn ℝ (Icc a b) (f p))
    (hfg : TendstoUniformlyOn f g l (Icc a b))
    (hx₀ : x₀ ∈ Ioo a b) (hg' : HasDerivAt g f' x₀)
    (hh_ne : ∀ᶠ p in l, h p ≠ 0) (hh : Tendsto h l (𝓝 0)) :
    Tendsto (fun p ↦ (f p (x₀ + h p) - f p x₀) / h p) l (𝓝 f') := by
  have hunif : TendstoUniformlyOn (fun p (_ : Unit) ↦ h p) 0 l Set.univ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hh ε hε] with p hp _ _
    simpa [dist_comm] using hp
  have hres := convexOn_tendstoUniformlyOn_slope hf (fun x hx ↦ hfg.tendsto_at hx) hx₀ hg'
    (hh_ne.mono fun _ hp _ _ ↦ hp) hunif
  exact hres.tendsto_at (Set.mem_univ ())

/-- **Lemma 6.3 (`\label{lemmaconvex}`, derivative limit).** If convex functions `f p` on `[a, b]`
converge uniformly on `[a, b]` to `g`, `g'(x₀) = f'` exists at `x₀ ∈ (a, b)`, and `(f p)'(x₀) =
f'p p` exists, then `f'p p → f'`. -/
theorem convexOn_tendsto_deriv_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} {a b x₀ f' : ℝ}
    {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {f'p : ι → ℝ}
    (hf : ∀ᶠ p in l, ConvexOn ℝ (Icc a b) (f p))
    (hfg : TendstoUniformlyOn f g l (Icc a b))
    (hx₀ : x₀ ∈ Ioo a b) (hg' : HasDerivAt g f' x₀)
    (hf'p : ∀ᶠ p in l, HasDerivAt (f p) (f'p p) x₀) :
    Tendsto f'p l (𝓝 f') := by
  have hconv_open : ∀ᶠ p in l, ConvexOn ℝ (Ioo a b) (f p) :=
    hf.mono fun _ hp ↦ hp.subset Ioo_subset_Icc_self (convex_Ioo a b)
  have htend := Convex.tendsto_deriv_of_convexOn isOpen_Ioo hx₀ hconv_open
    (fun y hy ↦ hfg.tendsto_at (Ioo_subset_Icc_self hy))
    (hf'p.mono fun _ hp ↦ hp.differentiableAt) hg'.differentiableAt
  rw [hg'.deriv] at htend
  exact htend.congr' (hf'p.mono fun _ hp ↦ hp.deriv)

end Papers.arxiv_2608_10612

