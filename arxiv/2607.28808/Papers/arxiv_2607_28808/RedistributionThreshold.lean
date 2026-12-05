module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justo E. Karell, "Spectral Analysis and
   Redistribution Thresholds for Cut-Cell Finite-Volume Methods", arXiv:2607.28808,
   https://arxiv.org/abs/2607.28808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28808.RedistributionCrossing

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.Analysis.Polynomial.Order

/-!
# Local Redistribution Threshold for Cut-Cell Upwind Methods (`arXiv:2607.28808`, Section 3.2)

This module completes Section 3.2 (`sec:criterion`, Theorem 3.2 `thm:criterion`, and Corollary 3.3
`cor:s0practical`) of Justo E. Karell, *"Spectral Analysis and Redistribution Thresholds for
Cut-Cell Finite-Volume Methods"* (`arXiv:2607.28808`), building on `RedistributionCharPoly` and
`RedistributionCrossing`, in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_28808.local_redistribution_threshold`: Theorem 3.2 (`thm:criterion`,
  `\eqref{eq:local-equivalence}`), tracking the `(N - 1)` regular root branches near the
  `(N - 1)`-st roots of unity together with the localized branch from `RedistributionCrossing`.
* `Papers.arxiv_2607_28808.leadingThreshold_practical_corollary`: Corollary 3.3
  (`cor:s0practical`, `\eqref{eq:smodel}`), showing `s_0(L)` lies `O(alpha ^ 2)` strictly above
  `exactRedistributionThreshold` and stabilizes `blendedCellMergingMatrix` for small `alpha > 0`.
* `Papers.arxiv_2607_28808.unstabilized_stable_below_two`: spectral stability of the unstabilized
  scheme `s = 0` when `0 < L < 2`.
* `Papers.arxiv_2607_28808.concrete_four_cell_redistribution_threshold`: concrete `N = 4, L = 4`
  non-vacuity witness with exact rational threshold `726 / 1091` at `alpha = 1 / 10`.

## Source correspondence

* Section 3.2 (`thm:criterion`, `\eqref{eq:local-equivalence}`, `cor:s0practical`,
  `\eqref{eq:smodel}`): `local_redistribution_threshold`, `leadingThreshold_practical_corollary`,
  `unstabilized_stable_below_two`, `concrete_four_cell_redistribution_threshold`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix Metric Polynomial Topology
open scoped Asymptotics

namespace Papers.arxiv_2607_28808

/-! ### Auxiliary perturbation estimates for the `(N - 1)` regular roots -/

private lemma sub_pow_eq_merged {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a - b) * ∑ j ∈ Finset.range n, a ^ j * b ^ (n - 1 - j) = a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add]
    have hterm : ∀ j ∈ Finset.range n,
        a ^ j * b ^ (n - j) = b * (a ^ j * b ^ (n - 1 - j)) := fun j hj ↦ by
      have := Finset.mem_range.mp hj; rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_left_comm, ih, pow_succ]; ring

private lemma norm_five_real_monomials_le (c₀ c₁ c₂ c₃ c₄ : ℝ) (w : ℂ) (m n : ℕ) :
    ‖(c₀ : ℂ) + (c₁ : ℂ) * w + (c₂ : ℂ) * w ^ 2 + (c₃ : ℂ) * w ^ m + (c₄ : ℂ) * w ^ n‖ ≤
      |c₀| + |c₁| * ‖w‖ + |c₂| * ‖w‖ ^ 2 + |c₃| * ‖w‖ ^ m + |c₄| * ‖w‖ ^ n := by
  have h1 := norm_add_le (c₀ : ℂ) ((c₁ : ℂ) * w)
  have h2 := norm_add_le ((c₀ : ℂ) + (c₁ : ℂ) * w) ((c₂ : ℂ) * w ^ 2)
  have h3 := norm_add_le ((c₀ : ℂ) + (c₁ : ℂ) * w + (c₂ : ℂ) * w ^ 2) ((c₃ : ℂ) * w ^ m)
  have h4 := norm_add_le
    ((c₀ : ℂ) + (c₁ : ℂ) * w + (c₂ : ℂ) * w ^ 2 + (c₃ : ℂ) * w ^ m) ((c₄ : ℂ) * w ^ n)
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h1 h2 h3 h4; linarith

private lemma finsum_poly_eval_ball_eq_single {P : Polynomial ℂ} (hP : P ≠ 0)
    {c z₀ : ℂ} {r : ℝ} (hz₀ : z₀ ∈ ball c r)
    (honly : ∀ z ∈ ball c r, z ≠ z₀ → P.eval z ≠ 0) :
    (∑ᶠ z ∈ ball c r, analyticOrderNatAt (fun w ↦ P.eval w) z) = P.rootMultiplicity z₀ := by
  have hord : ∀ z : ℂ, analyticOrderNatAt (fun w ↦ P.eval w) z = P.rootMultiplicity z :=
    fun z ↦ by
      simpa [analyticOrderNatAt] using congrArg ENat.toNat (Polynomial.analyticOrderAt_eval hP z)
  simp_rw [hord, finsum_mem_def]
  refine (finsum_eq_single _ z₀ fun z hz ↦ ?_).trans (Set.indicator_of_mem hz₀ _)
  by_cases hzb : z ∈ ball c r
  · rw [Set.indicator_of_mem hzb, Polynomial.rootMultiplicity_eq_zero (honly z hzb hz)]
  · exact Set.indicator_of_notMem hzb _

private lemma exists_unity_roots_finset {N : ℕ} (hN : 4 ≤ N) :
    ∃ U : Finset ℂ,
      (∀ ζ : ℂ, ζ ∈ U ↔ ζ ^ (N - 1) = 1) ∧
      (∀ ζ ∈ U, (Polynomial.X ^ (N - 1) - 1 : Polynomial ℂ).rootMultiplicity ζ = 1) ∧
      U.card = N - 1 ∧
      (∀ w : ℂ, w ^ (N - 1) - 1 = ∏ ζ ∈ U, (w - ζ)) := by
  classical
  set P_u : Polynomial ℂ := Polynomial.X ^ (N - 1) - 1
  let U : Finset ℂ := P_u.roots.toFinset
  have hN1 : N - 1 ≠ 0 := by omega
  have hmon : P_u.Monic := by simpa [P_u] using Polynomial.monic_X_pow_sub_C (1 : ℂ) hN1
  have hdeg : P_u.natDegree = N - 1 := by
    simpa [P_u] using Polynomial.natDegree_X_pow_sub_C (n := N - 1) (1 : ℂ)
  have hmem : ∀ ζ : ℂ, ζ ∈ U ↔ ζ ^ (N - 1) = 1 := fun ζ ↦ by
    simp only [U, P_u, Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero,
      Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero]
  have hmult : ∀ ζ ∈ U, P_u.rootMultiplicity ζ = 1 := fun ζ hζ ↦ by
    have hpow : ζ ^ (N - 1) = 1 := (hmem ζ).mp hζ
    have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hN1] at hpow; exact zero_ne_one hpow
    let S_poly : Polynomial ℂ :=
      ∑ j ∈ Finset.range (N - 1), Polynomial.X ^ j * Polynomial.C (ζ ^ (N - 2 - j))
    have hfac : P_u = (Polynomial.X - Polynomial.C ζ) * S_poly := by
      have hgeom := sub_pow_eq_merged Polynomial.X (Polynomial.C ζ) (N - 1)
      have hCpow : Polynomial.C ζ ^ (N - 1) = 1 := by rw [← map_pow, hpow, map_one]
      have hS_rew : (∑ j ∈ Finset.range (N - 1),
          Polynomial.X ^ j * Polynomial.C ζ ^ (N - 1 - 1 - j)) = S_poly :=
        Finset.sum_congr rfl fun j _ ↦ by rw [show N - 1 - 1 - j = N - 2 - j by omega, map_pow]
      rw [hCpow, hS_rew] at hgeom; simpa [P_u] using hgeom.symm
    have hS_ev : S_poly.eval ζ ≠ 0 := by
      have hsum : (∑ j ∈ Finset.range (N - 1), ζ ^ j * ζ ^ (N - 2 - j)) =
          ((N - 1 : ℕ) : ℂ) * ζ ^ (N - 2) := by
        rw [Finset.sum_congr rfl fun j hj ↦ by
          have := Finset.mem_range.mp hj
          rw [← pow_add, show j + (N - 2 - j) = N - 2 by omega],
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hev : S_poly.eval ζ = ((N - 1 : ℕ) : ℂ) * ζ ^ (N - 2) := by
        rw [← Polynomial.coe_evalRingHom]; simpa [S_poly] using hsum
      rw [hev]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hN1) (pow_ne_zero _ hζ0)
    rw [hfac, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero ζ) fun h ↦ hS_ev (by simp [h])),
      Polynomial.rootMultiplicity_eq_zero hS_ev, add_zero, Polynomial.rootMultiplicity_X_sub_C]
    simp
  have hnodup : P_u.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun ζ ↦ by
    by_cases hζ : ζ ∈ P_u.roots
    · rw [Polynomial.count_roots, hmult ζ (Multiset.mem_toFinset.mpr hζ)]
    · rw [Multiset.count_eq_zero_of_notMem hζ]; omega
  have hval : U.val = P_u.roots := Multiset.dedup_eq_self.mpr hnodup
  refine ⟨U, hmem, hmult, by
    rw [Finset.card_def, hval, ← hdeg]
    exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P_u), fun w ↦ ?_⟩
  have hev := congrArg (Polynomial.eval w) ((IsAlgClosed.splits P_u).eq_prod_roots_of_monic hmon)
  simpa [P_u, Polynomial.eval_multiset_prod, Finset.prod_eq_multiset_prod, hval] using hev

private lemma norm_sq_one_add_mul_lt_one_merged {β : ℝ} (hβ : 0 < β) {z : ℂ}
    (hre : 2 * z.re + β * ‖z‖ ^ 2 < 0) : ‖(1 : ℂ) + (β : ℂ) * z‖ ^ 2 < 1 := by
  have hsq : ‖(1 : ℂ) + (β : ℂ) * z‖ ^ 2 = 1 + β * (2 * z.re + β * ‖z‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add]; ring
  rw [hsq]; nlinarith

private lemma regular_unit_root_local_disc {N : ℕ} (hN : 4 ≤ N) {L : ℝ} (hL : 0 < L)
    {ζ : ℂ} (hζ : ζ ^ (N - 1) = 1) (hζ1 : ζ ≠ 1) :
    ∃ r > 0, r ≤ 1 / 4 ∧ ∃ α_ζ > 0, ∀ alpha : ℝ, 0 < alpha → alpha < α_ζ →
      ∀ q ∈ ball ζ r, ‖eigenvalueOfRoot alpha (alpha * L) q‖ ^ 2 < 1 := by
  have hN1 : N - 1 ≠ 0 := by omega
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hN1] at hζ; exact zero_ne_one hζ
  have hnorm : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hN1).mp (by rw [← norm_pow, hζ, norm_one])
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h := Complex.sq_norm ζ; rw [hnorm, one_pow, Complex.normSq_apply] at h; nlinarith
  have hre_lt : ζ.re < 1 := by
    by_contra! hge
    have hre1 : ζ.re = 1 := le_antisymm (by nlinarith [sq_nonneg ζ.im]) hge
    exact hζ1 (Complex.ext hre1 (by simp; nlinarith [hre1]))
  have hinv_re : ζ⁻¹.re = ζ.re := by
    rw [show ζ⁻¹ = starRingEnd ℂ ζ by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp]
    simp
  let g : ℂ → ℂ := fun q ↦ q⁻¹ - 1
  have hg_cont : ContinuousAt g ζ := (continuousAt_id.inv₀ hζ0).sub continuousAt_const
  have hg_re_ev : ∀ᶠ q in 𝓝 ζ, 2 * (g q).re ≤ ζ.re - 1 :=
    ((continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hg_cont)).eventually_lt
      continuousAt_const (by simp [g, hinv_re]; linarith)).mono fun _ h ↦ h.le
  have hg_norm_ev : ∀ᶠ q in 𝓝 ζ, ‖g q‖ ≤ ‖g ζ‖ + 1 :=
    (hg_cont.norm.eventually_lt continuousAt_const (by linarith)).mono fun _ h ↦ h.le
  obtain ⟨r₁, hr₁pos, hr₁ball⟩ := Metric.eventually_nhds_iff.mp (hg_re_ev.and hg_norm_ev)
  let M_g : ℝ := ‖g ζ‖ + 1
  refine ⟨min r₁ (1 / 4), lt_min hr₁pos (by norm_num), min_le_right _ _,
    (1 - ζ.re) / (2 * L * M_g ^ 2), by have : 0 < 1 - ζ.re := sub_pos.mpr hre_lt; positivity, ?_⟩
  intro alpha hα0 hαlt q hq
  obtain ⟨hgre, hgnorm⟩ := hr₁ball (Metric.mem_ball.mp (ball_subset_ball (min_le_left _ _) hq))
  rw [show eigenvalueOfRoot alpha (alpha * L) q = (1 : ℂ) + ((alpha * L : ℝ) : ℂ) * g q by
    simp only [eigenvalueOfRoot_def, g]; push_cast; ring]
  refine norm_sq_one_add_mul_lt_one_merged (mul_pos hα0 hL) ?_
  have hprod : (alpha * L) * ‖g q‖ ^ 2 ≤ (alpha * L) * M_g ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgnorm 2) (by positivity)
  linarith [(lt_div_iff₀ (by positivity : 0 < 2 * L * M_g ^ 2)).mp hαlt]

private lemma exists_finset_half_min_dist_merged (S : Finset ℂ) :
    ∃ r > 0, ∀ z ∈ S, ∀ w ∈ S, z ≠ w → 2 * r ≤ ‖z - w‖ := by
  classical
  let D : Finset ℝ := S.offDiag.image fun p ↦ ‖p.1 - p.2‖
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD / 2, ?_, fun z hz w hw hzw ↦ ?_⟩
    · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
      rw [← hpeq]; exact half_pos (norm_sub_pos_iff.mpr (Finset.mem_offDiag.mp hp).2.2)
    · linarith [Finset.min'_le D _ (Finset.mem_image.mpr
        ⟨(z, w), Finset.mem_offDiag.mpr ⟨hz, hw, hzw⟩, rfl⟩)]
  · exact ⟨1, by norm_num, fun z hz w hw hzw ↦ False.elim (hD ⟨‖z - w‖, Finset.mem_image.mpr
      ⟨(z, w), Finset.mem_offDiag.mpr ⟨hz, hw, hzw⟩, rfl⟩⟩)⟩

private lemma regular_branch_exists_root {N : ℕ} (hN : 4 ≤ N) {U : Finset ℂ}
    (hU_mem : ∀ ζ : ℂ, ζ ∈ U ↔ ζ ^ (N - 1) = 1)
    (hU_mult : ∀ ζ ∈ U, (Polynomial.X ^ (N - 1) - 1 : Polynomial ℂ).rootMultiplicity ζ = 1)
    (hU_card : U.card = N - 1) (hU_prod : ∀ w : ℂ, w ^ (N - 1) - 1 = ∏ ζ ∈ U, (w - ζ))
    {L s alpha r₀ : ℝ} (hL : 2 < L) {ζ : ℂ} (hζ : ζ ∈ U)
    (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4)
    (hsep : ∀ z ∈ U, ∀ w ∈ U, z ≠ w → 2 * r₀ ≤ ‖z - w‖)
    (hs : 0 < s ∧ s < 1) (hB : 7 / 4 ≤ L - (L - 1) * s)
    (hα0 : 0 < alpha) (hα_ball : 2 * L * alpha ≤ 1 / 4)
    (hα_reg : (16 * L + 8 + 3 * L * (2 : ℝ) ^ N) * alpha < (21 / 16 : ℝ) * r₀ ^ (N - 1)) :
    ∃ q ∈ ball ζ r₀, (upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)).IsRoot q := by
  have hN1 : N - 1 ≠ 0 := by omega
  have hζ_norm : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hN1).mp
    (by rw [← norm_pow, (hU_mem ζ).mp hζ, norm_one])
  let B : ℝ := L - (L - 1) * s
  have hB_pos : 0 < B := by dsimp [B]; linarith
  set G₀ : Polynomial ℂ := upwindMergedCharPoly N 0 (L : ℂ) (s : ℂ)
  set G : Polynomial ℂ := upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)
  let f₀ : ℂ → ℂ := fun w ↦ G₀.eval w; let g_diff : ℂ → ℂ := fun w ↦ G.eval w - G₀.eval w
  have hf₀_an : AnalyticOnNhd ℂ f₀ (closedBall ζ r₀) :=
    (AnalyticOnNhd.eval_polynomial G₀).mono (Set.subset_univ _)
  have hg_an : AnalyticOnNhd ℂ g_diff (closedBall ζ r₀) :=
    ((AnalyticOnNhd.eval_polynomial G).mono (Set.subset_univ _)).sub hf₀_an
  have hsphere : ∀ w ∈ sphere ζ r₀, ‖g_diff w‖ < ‖f₀ w‖ := fun w hw ↦ by
    have hw_dist : ‖w - ζ‖ = r₀ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
    have hw_ge : 3 / 4 ≤ ‖w‖ := by
      linarith [(congrArg norm (by ring : ζ = w - (w - ζ))).trans_le (norm_sub_le _ _)]
    have hw_le2 : ‖w‖ ≤ 2 :=
      ((congrArg norm (by ring : w = ζ + (w - ζ))).trans_le (norm_add_le _ _)).trans (by linarith)
    have hprod_ge : r₀ ^ (N - 1) ≤ ‖w ^ (N - 1) - 1‖ := by
      rw [hU_prod w, norm_prod]
      have hfac : ∀ ω ∈ U, r₀ ≤ ‖w - ω‖ := fun ω hω ↦ by
        by_cases hωζ : ω = ζ; · subst hωζ; linarith
        · linarith [hsep ζ hζ ω hω (Ne.symm hωζ),
            (congrArg norm (by ring : ζ - ω = (w - ω) - (w - ζ))).trans_le (norm_sub_le _ _)]
      exact (by rw [Finset.prod_const, hU_card] : r₀ ^ (N - 1) = ∏ _ω ∈ U, r₀).trans_le
        (Finset.prod_le_prod₀ (fun _ _ ↦ hr₀_pos.le) hfac)
    have hf₀_ge : (21 / 16 : ℝ) * r₀ ^ (N - 1) ≤ ‖f₀ w‖ := by
      dsimp [f₀, G₀]
      rw [upwindMergedCharPoly_zero_alpha (by omega : 1 ≤ N), norm_mul, norm_mul,
        norm_sub_rev, show (L : ℂ) - ((L : ℂ) - 1) * (s : ℂ) = (B : ℂ) by push_cast [B]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB_pos]
      have h1 : (21 / 16 : ℝ) ≤ ‖w‖ * B := by dsimp [B]; nlinarith
      exact (by ring : (21 / 16 : ℝ) * r₀ ^ (N - 1) = r₀ ^ (N - 1) * (21 / 16)).trans_le
        ((mul_le_mul hprod_ge h1 (by positivity) (norm_nonneg _)).trans_eq (by ring))
    have hLa_pos : 0 < L * alpha := mul_pos (by linarith) hα0
    have hα1 : alpha ≤ 1 := by nlinarith
    have hg_rew : g_diff w = ((L * alpha * (1 + alpha) : ℝ) : ℂ) +
        ((alpha * (s * (1 - L) - L * alpha * (1 + s)) : ℝ) : ℂ) * w +
        ((s * alpha * (L * alpha - 1) : ℝ) : ℂ) * w ^ 2 + ((-s * L * alpha : ℝ) : ℂ) * w ^ (N - 1) +
        (((2 * s - 1) * L * alpha : ℝ) : ℂ) * w ^ N := by
      dsimp [g_diff, G, G₀]
      rw [upwindMergedCharPoly_eq_monomial_sum (by omega : 2 ≤ N),
        upwindMergedCharPoly_eq_monomial_sum (by omega : 2 ≤ N)]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]; push_cast; ring
    have d1 : |L * alpha * (1 + alpha)| ≤ 2 * L * alpha := by
      rw [abs_of_pos (by positivity)]; nlinarith
    have d2 : |alpha * (s * (1 - L) - L * alpha * (1 + s))| * ‖w‖ ≤ 6 * L * alpha := by
      rw [abs_mul, abs_of_pos hα0]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith [hs.1, hs.2, hα_ball],
        by nlinarith [hs.1, hs.2, hLa_pos]⟩ : |s * (1 - L) - L * alpha * (1 + s)| ≤ 3 * L)
        hα0.le) hw_le2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have d3 : |s * alpha * (L * alpha - 1)| * ‖w‖ ^ 2 ≤ (8 * L + 8) * alpha := by
      rw [abs_mul, abs_mul, abs_of_pos hs.1, abs_of_pos hα0]
      have hsL := mul_le_mul (by nlinarith [hs.2] : s * alpha ≤ alpha)
        (abs_le.mpr ⟨by linarith, by linarith⟩ : |L * alpha - 1| ≤ L + 1) (abs_nonneg _) hα0.le
      exact (mul_le_mul hsL (by nlinarith [norm_nonneg w] : ‖w‖ ^ 2 ≤ 4)
        (by positivity) (by positivity)).trans (by nlinarith)
    have d4 : |-s * L * alpha| * ‖w‖ ^ (N - 1) ≤ L * (2 : ℝ) ^ N * alpha := by
      have hc : |-s * L * alpha| ≤ L * alpha :=
        abs_le.mpr ⟨by nlinarith [hs.2, hLa_pos], by nlinarith [hs.1, hLa_pos]⟩
      have hwN1 : ‖w‖ ^ (N - 1) ≤ (2 : ℝ) ^ N := (pow_le_pow_left₀ (norm_nonneg _) hw_le2 (N - 1))
        |>.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact (mul_le_mul hc hwN1 (by positivity) (by positivity)).trans_eq (by ring)
    have d5 : |(2 * s - 1) * L * alpha| * ‖w‖ ^ N ≤ 2 * L * (2 : ℝ) ^ N * alpha := by
      have hc : |(2 * s - 1) * L * alpha| ≤ 2 * L * alpha :=
        abs_le.mpr ⟨by nlinarith [hs.1, hLa_pos], by nlinarith [hs.2, hLa_pos]⟩
      exact (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hw_le2 N)
        (by positivity) (by positivity)).trans_eq (by ring)
    have hg_le : ‖g_diff w‖ ≤ (16 * L + 8 + 3 * L * (2 : ℝ) ^ N) * alpha := by
      rw [hg_rew]; linarith [norm_five_real_monomials_le (L * alpha * (1 + alpha))
        (alpha * (s * (1 - L) - L * alpha * (1 + s))) (s * alpha * (L * alpha - 1))
        (-s * L * alpha) ((2 * s - 1) * L * alpha) w (N - 1) N]
    exact hg_le.trans_lt (hα_reg.trans_le hf₀_ge)
  have hrouche := TauCeti.rouche_add hf₀_an hg_an hsphere
  rw [show (fun w ↦ f₀ w + g_diff w) = fun w ↦ G.eval w by ext w; simp [f₀, g_diff]] at hrouche
  have hG₀_fac : G₀ = Polynomial.C (-(B : ℂ)) * Polynomial.X * (Polynomial.X ^ (N - 1) - 1) := by
    apply Polynomial.funext; intro w; dsimp [G₀]
    rw [upwindMergedCharPoly_zero_alpha (by omega : 1 ≤ N)]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]; push_cast [B]; ring
  have hG₀_ne : G₀ ≠ 0 := by
    rw [hG₀_fac]; exact mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr
        (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hB_pos.ne'))) Polynomial.X_ne_zero)
      (Polynomial.monic_X_pow_sub_C (1 : ℂ) hN1).ne_zero
  have hsum_G₀ : (∑ᶠ z ∈ ball ζ r₀, analyticOrderNatAt f₀ z) = 1 := by
    rw [finsum_poly_eval_ball_eq_single hG₀_ne (mem_ball_self hr₀_pos) fun z hzb hz ↦ by
      have hz_dist : ‖z - ζ‖ < r₀ := mem_ball_iff_norm.mp hzb
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by
        linarith [(congrArg norm (by ring : ζ = z - (z - ζ))).trans_le (norm_sub_le _ _)])
      have hz_pow : z ^ (N - 1) - 1 ≠ 0 := fun hpow0 ↦ by
        linarith [hsep z ((hU_mem z).mpr (sub_eq_zero.mp hpow0)) ζ hζ hz]
      simp only [hG₀_fac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]
      exact mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hB_pos.ne')) hz0) hz_pow]
    have hpre_ne : (Polynomial.C (-(B : ℂ)) * Polynomial.X).eval ζ ≠ 0 := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hB_pos.ne'))
        (norm_pos_iff.mp (by linarith))
    rw [hG₀_fac, Polynomial.rootMultiplicity_mul (by rwa [← hG₀_fac]),
      Polynomial.rootMultiplicity_eq_zero hpre_ne, zero_add]; exact hU_mult ζ hζ
  rw [hsum_G₀] at hrouche
  by_contra! hno
  have hGne : G ≠ 0 := fun h ↦ (by nlinarith [hB, hs.1, hs.2, hα_ball] :
      s * (2 * L * alpha + L - 1) - L * (1 + alpha) < 0).ne <| by
    have hc0 : G.coeff N = 0 := by simp [h]
    rw [upwindMergedCharPoly_coeff_top hN] at hc0; exact_mod_cast hc0
  have hzero : (∑ᶠ z ∈ ball ζ r₀, analyticOrderNatAt (fun w ↦ G.eval w) z) = 0 := by
    rw [finsum_mem_def]; refine finsum_eq_zero_of_forall_eq_zero fun z ↦ ?_
    by_cases hzb : z ∈ ball ζ r₀
    · have hord : analyticOrderNatAt (fun w ↦ G.eval w) z = G.rootMultiplicity z := by
        simpa [analyticOrderNatAt] using
          congrArg ENat.toNat (Polynomial.analyticOrderAt_eval hGne z)
      rw [Set.indicator_of_mem hzb, hord, Polynomial.rootMultiplicity_eq_zero (hno z hzb)]
    · exact Set.indicator_of_notMem hzb _
  omega

/-! ### Local redistribution threshold theorem and practical sufficiency -/

/-- Local redistribution threshold: for `4 ≤ N`, `c : Fin N`, and `2 < L`, there exist `α₀ > 0`
and `δ > 0` with `(s_0(L) - δ, s_0(L) + δ) ⊆ (0, 1)` such that for all `alpha ∈ (0, α₀)`:
1. `exactRedistributionThreshold N alpha L ∈ (s_0(L) - δ, s_0(L) + δ)`;
2. for `s ∈ (s_0(L) - δ, s_0(L) + δ)`, `-1` belongs to the spectrum of
   `blendedCellMergingMatrix N c alpha (alpha * L) s` iff
   `s = exactRedistributionThreshold N alpha L`;
3. for `s ∈ (s_0(L) - δ, s_0(L) + δ)`, every eigenvalue in the spectrum has modulus at most `1`
   iff `exactRedistributionThreshold N alpha L ≤ s`. -/
theorem local_redistribution_threshold {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin N)
    {L : ℝ} (hL : 2 < L) :
    ∃ α₀ > 0, ∃ δ > 0,
      Set.Ioo (leadingThreshold L - δ) (leadingThreshold L + δ) ⊆ Set.Ioo 0 1 ∧
      ∀ alpha ∈ Set.Ioo 0 α₀,
        exactRedistributionThreshold N alpha L ∈
          Set.Ioo (leadingThreshold L - δ) (leadingThreshold L + δ) ∧
        (∀ s ∈ Set.Ioo (leadingThreshold L - δ) (leadingThreshold L + δ),
          ((-1 : ℂ) ∈ spectrum ℂ
              ((blendedCellMergingMatrix N c alpha (alpha * L) s).map Complex.ofReal) ↔
            s = exactRedistributionThreshold N alpha L) ∧
          ((∀ μ ∈ spectrum ℂ
              ((blendedCellMergingMatrix N c alpha (alpha * L) s).map Complex.ofReal),
              ‖μ‖ ≤ 1) ↔
            exactRedistributionThreshold N alpha L ≤ s)) := by
  classical
  have hLpos : 0 < L := by linarith
  have hL1 : 0 < L - 1 := by linarith
  obtain ⟨hs₀_pos, hs₀_lt1⟩ := leadingThreshold_mem_Ioo hL
  let δ : ℝ := min (leadingThreshold L / 2)
    (min ((1 - leadingThreshold L) / 2) (1 / (4 * (L - 1))))
  have hδ_pos : 0 < δ := lt_min (half_pos hs₀_pos)
    (lt_min (half_pos (sub_pos.mpr hs₀_lt1)) (div_pos one_pos (by positivity)))
  have hIoo_sub : Set.Ioo (leadingThreshold L - δ) (leadingThreshold L + δ) ⊆ Set.Ioo 0 1 := by
    intro s hs
    have hd1 : δ ≤ leadingThreshold L / 2 := min_le_left _ _
    have hd2 : δ ≤ (1 - leadingThreshold L) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨U, hU_mem, hU_mult, hU_card, hU_prod⟩ := exists_unity_roots_finset hN
  have h1_memU : (1 : ℂ) ∈ U := (hU_mem 1).mpr (one_pow _)
  have hU_ne : U.Nonempty := ⟨1, h1_memU⟩
  have hspec_reg : ∀ ζ : ℂ, ∃ r > 0, r ≤ 1 / 4 ∧ ∃ α_ζ > 0,
      (ζ ∈ U → ζ ≠ 1 → ∀ alpha : ℝ, 0 < alpha → alpha < α_ζ →
        ∀ q ∈ ball ζ r, ‖eigenvalueOfRoot alpha (alpha * L) q‖ ^ 2 < 1) := fun ζ ↦ by
    by_cases hζU : ζ ∈ U
    · by_cases hζ1 : ζ = 1
      · exact ⟨1 / 4, by norm_num, le_rfl, 1, one_pos, fun _ h ↦ absurd hζ1 h⟩
      · obtain ⟨r, hr_pos, hr_le, α_ζ, hα_pos, hb⟩ :=
          regular_unit_root_local_disc hN hLpos ((hU_mem ζ).mp hζU) hζ1
        exact ⟨r, hr_pos, hr_le, α_ζ, hα_pos, fun _ _ ↦ hb⟩
    · exact ⟨1 / 4, by norm_num, le_rfl, 1, one_pos, fun h ↦ absurd h hζU⟩
  let r_fn : ℂ → ℝ := fun ζ ↦ Classical.choose (hspec_reg ζ)
  let α_fn : ℂ → ℝ := fun ζ ↦ Classical.choose (Classical.choose_spec (hspec_reg ζ)).2.2
  obtain ⟨r_sep, hr_sep_pos, hsep⟩ := exists_finset_half_min_dist_merged U
  let r₀ : ℝ := min r_sep (U.inf' hU_ne r_fn)
  have hr₀_pos : 0 < r₀ := lt_min hr_sep_pos ((Finset.lt_inf'_iff hU_ne).mpr fun ζ _ ↦
    (Classical.choose_spec (hspec_reg ζ)).1)
  have hr₀_le : r₀ ≤ 1 / 4 := (min_le_right _ _).trans
    ((Finset.inf'_le _ h1_memU).trans (Classical.choose_spec (hspec_reg 1)).2.1)
  have hsep_r₀ : ∀ z ∈ U, ∀ w ∈ U, z ≠ w → 2 * r₀ ≤ ‖z - w‖ := fun z hz w hw hzw ↦ by
    linarith [hsep z hz w hw hzw, min_le_left r_sep (U.inf' hU_ne r_fn)]
  have htend_s : Tendsto (fun alpha : ℝ ↦ exactRedistributionThreshold N alpha L)
      (𝓝[>] 0) (𝓝 (leadingThreshold L)) := by
    have hpow : ∀ k : ℕ, 1 ≤ k → Tendsto (fun alpha : ℝ ↦ alpha ^ k) (𝓝[>] 0) (𝓝 0) :=
      fun k hk ↦ by simpa [zero_pow (by omega : k ≠ 0)] using
        ((continuous_pow k).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hbase : Tendsto (fun alpha : ℝ ↦ leadingThreshold L -
        L * (L - 2) / (2 * (L - 1) ^ 2) * alpha ^ 2) (𝓝[>] 0) (𝓝 (leadingThreshold L)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (hpow 2 (by omega)))
    simpa using ((exactRedistributionThreshold_sub_isBigO hN hL).trans_tendsto
      (hpow 3 (by omega))).add hbase
  have htend_den : Tendsto (fun alpha : ℝ ↦ exactRedistributionThresholdDen N alpha L)
      (𝓝[>] 0) (𝓝 (2 * (L - 1))) := by
    have hcont : ContinuousAt (fun alpha : ℝ ↦ exactRedistributionThresholdDen N alpha L) 0 := by
      simp only [exactRedistributionThresholdDen_def, crossingRoot_def]
      fun_prop (disch := norm_num)
    have hval0 : exactRedistributionThresholdDen N 0 L = 2 * (L - 1) := by
      rw [exactRedistributionThresholdDen_def, crossingRoot_def]
      simp [zero_pow (by omega : N - 2 ≠ 0)]; ring
    rw [← hval0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  let α_loc : ℝ := min (1 / (8 * L)) ((L / 2) / (L + 12 * L ^ 2 + 12 * L ^ 3))
  let α_reg : ℝ := min ((21 / 16 : ℝ) * r₀ ^ (N - 1) / (16 * L + 8 + 3 * L * (2 : ℝ) ^ N))
    (U.inf' hU_ne α_fn)
  have hα_reg_pos : 0 < α_reg := lt_min (by positivity) ((Finset.lt_inf'_iff hU_ne).mpr fun ζ _ ↦
    (Classical.choose_spec (Classical.choose_spec (hspec_reg ζ)).2.2).1)
  have hev_Ioo : ∀ᶠ alpha : ℝ in 𝓝[>] 0, exactRedistributionThreshold N alpha L ∈
      Set.Ioo (leadingThreshold L - δ) (leadingThreshold L + δ) :=
    htend_s.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hev_all := hev_Ioo.and ((htend_den.eventually (lt_mem_nhds (by positivity))).and
    (Ioo_mem_nhdsGT (lt_min (lt_min (by positivity) (by positivity) : 0 < α_loc) hα_reg_pos)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨ε_nhd, hε_pos, hε_ball⟩ := hev_all
  refine ⟨ε_nhd, hε_pos, δ, hδ_pos, hIoo_sub, fun alpha hα_mem ↦ ?_⟩
  obtain ⟨hs_star_mem, hden_pos, _, hα_small⟩ := hε_ball
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hα_mem.1]; exact hα_mem.2) hα_mem.1
  have hα0 : 0 < alpha := hα_mem.1
  have hα_lt_loc : alpha < α_loc := hα_small.trans_le (min_le_left _ _)
  have hα_lt_reg : alpha < α_reg := hα_small.trans_le (min_le_right _ _)
  have h2La_le : 2 * L * alpha ≤ 1 / 4 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 8 * L)).mp (hα_lt_loc.trans_le (min_le_left _ _))]
  have hloc_ineq : (L + 12 * L ^ 2 + 12 * L ^ 3) * alpha < L / 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < L + 12 * L ^ 2 + 12 * L ^ 3)).mp
      (hα_lt_loc.trans_le (min_le_right _ _))]
  have hreg_ineq : (16 * L + 8 + 3 * L * (2 : ℝ) ^ N) * alpha < (21 / 16 : ℝ) * r₀ ^ (N - 1) := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 16 * L + 8 + 3 * L * (2 : ℝ) ^ N)).mp
      (hα_lt_reg.trans_le (min_le_left _ _))]
  refine ⟨hs_star_mem, fun s hs_mem ↦ ?_⟩
  have hs01 : 0 < s ∧ s < 1 := hIoo_sub hs_mem
  have hB_bounds : 7 / 4 ≤ L - (L - 1) * s ∧ L - (L - 1) * s ≤ 9 / 4 := by
    have hd3 : δ ≤ 1 / (4 * (L - 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hLs₀ : (L - 1) * leadingThreshold L = L - 2 := by
      rw [leadingThreshold_def, mul_div_cancel₀ _ hL1.ne']
    have h3 : (L - 1) * δ ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hd3 hL1.le).trans_eq (by field_simp)
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hs_mem.2.le hL1.le],
      by linarith [mul_le_mul_of_nonneg_left hs_mem.1.le hL1.le]⟩
  refine ⟨neg_one_mem_spectrum_blendedCellMergingMatrix_iff hN c hα0 hLpos
    (by linarith : alpha * L < 2) hden_pos.ne' s, ?_⟩
  obtain ⟨q_u, hqu_Ioo, hqu_root, _, hqu_le1, hqu_gt1⟩ :=
    localized_eigenvalue_branch hN hL hs01 hB_bounds hα0 h2La_le hloc_ineq hden_pos
  set A_s : Matrix (Fin N) (Fin N) ℂ :=
    (blendedCellMergingMatrix N c alpha (alpha * L) s).map Complex.ofReal
  set G : Polynomial ℂ := upwindMergedCharPoly N (alpha : ℂ) (L : ℂ) (s : ℂ)
  have hcN_ne : G.coeff N ≠ 0 := by
    rw [upwindMergedCharPoly_coeff_top hN]
    exact_mod_cast (by nlinarith [hB_bounds.1, hs01.1, hs01.2, h2La_le] :
      s * (2 * L * alpha + L - 1) - L * (1 + alpha) < 0).ne
  obtain ⟨hGdeg, _⟩ := upwindMergedCharPoly_natDegree_and_leadingCoeff hN
    (by rwa [← upwindMergedCharPoly_coeff_top hN])
  have hGne : G ≠ 0 := fun h ↦ hcN_ne (by simp [h])
  have hchar := charpoly_roots_blendedCellMergingMatrix hN c hα0.ne' (by linarith) hLpos.ne' hcN_ne
  have hex_reg : ∀ ζ : ℂ, ∃ q : ℂ,
      (ζ ∈ U → q ∈ ball ζ r₀ ∧ G.IsRoot q ∧ (ζ = 1 → q = 1)) := fun ζ ↦ by
    by_cases hζU : ζ ∈ U
    · by_cases hζ1 : ζ = 1
      · subst hζ1; exact ⟨1, fun _ ↦ ⟨mem_ball_self hr₀_pos,
          isRoot_upwindMergedCharPoly_one N _ _ _, fun _ ↦ rfl⟩⟩
      · obtain ⟨q, hqb, hqr⟩ := regular_branch_exists_root hN hU_mem hU_mult hU_card hU_prod
          hL hζU hr₀_pos hr₀_le hsep_r₀ hs01 hB_bounds.1 hα0 h2La_le hreg_ineq
        exact ⟨q, fun _ ↦ ⟨hqb, hqr, fun h ↦ absurd h hζ1⟩⟩
    · exact ⟨0, fun h ↦ absurd h hζU⟩
  let q_of : ℂ → ℂ := fun ζ ↦ Classical.choose (hex_reg ζ)
  have hq_of_spec : ∀ ζ ∈ U, q_of ζ ∈ ball ζ r₀ ∧ G.IsRoot (q_of ζ) ∧ (ζ = 1 → q_of ζ = 1) :=
    fun ζ hζ ↦ Classical.choose_spec (hex_reg ζ) hζ
  have hq_of_inj : Set.InjOn q_of U := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦ by
    by_contra hne
    have h1 := mem_ball_iff_norm.mp (hq_of_spec ζ₁ hζ₁).1
    have h2 := mem_ball_iff_norm.mp (hq_of_spec ζ₂ hζ₂).1; rw [heq] at h1
    have htri : ‖ζ₁ - ζ₂‖ ≤ ‖q_of ζ₂ - ζ₁‖ + ‖q_of ζ₂ - ζ₂‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using dist_triangle ζ₁ (q_of ζ₂) ζ₂
    linarith [hsep_r₀ ζ₁ hζ₁ ζ₂ hζ₂ hne]
  let F : Finset ℂ := insert (q_u : ℂ) (U.image q_of)
  have hqu_notMem : (q_u : ℂ) ∉ U.image q_of := fun hmem ↦ by
    obtain ⟨ζ, hζU, hζeq⟩ := Finset.mem_image.mp hmem
    have hqb := mem_ball_iff_norm.mp (hq_of_spec ζ hζU).1
    have hζ_norm : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ζ)
      (by omega : N - 1 ≠ 0)).mp (by rw [← norm_pow, (hU_mem ζ).mp hζU, norm_one])
    have htri : ‖ζ‖ ≤ ‖q_of ζ‖ + ‖q_of ζ - ζ‖ :=
      (congrArg norm (by ring : ζ = q_of ζ - (q_of ζ - ζ))).trans_le (norm_sub_le _ _)
    have hqu_norm : ‖(q_u : ℂ)‖ < 1 / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hqu_Ioo.2]; linarith [hqu_Ioo.1]
    rw [hζeq] at hqb htri; linarith
  have hF_card : F.card = N := by
    rw [Finset.card_insert_of_notMem hqu_notMem, Finset.card_image_of_injOn hq_of_inj, hU_card]
    omega
  have hroots_eq : G.roots = F.val := (Multiset.eq_of_le_of_card_le
    (Multiset.le_iff_count.mpr fun x ↦ by
      by_cases hx : x ∈ F
      · have hx_root : G.IsRoot x := by
          rcases Finset.mem_insert.mp hx with rfl | hxU
          · exact hqu_root
          · obtain ⟨ζ, hζU, rfl⟩ := Finset.mem_image.mp hxU; exact (hq_of_spec ζ hζU).2.1
        exact (Multiset.nodup_iff_count_le_one.mp F.nodup x).trans
          (by rw [Polynomial.count_roots]; exact (Polynomial.rootMultiplicity_pos hGne).mpr hx_root)
      · simp [Multiset.count_eq_zero_of_notMem hx])
    ((Polynomial.card_roots' G).trans (by rw [hGdeg, ← hF_card]; rfl))).symm
  constructor
  · intro hstab; by_contra! hs_lt
    have hqu_in : eigenvalueOfRoot alpha (alpha * L) (q_u : ℂ) ∈ A_s.charpoly.roots := by
      rw [hchar]; exact Multiset.mem_map_of_mem _ ((Polynomial.mem_roots hGne).mpr hqu_root)
    have hmu_spec : eigenvalueOfRoot alpha (alpha * L) (q_u : ℂ) ∈ spectrum ℂ A_s :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic A_s).ne_zero).mp hqu_in)
    linarith [hstab _ hmu_spec, hqu_gt1 hs_lt]
  · intro hs_ge μ hμ
    have hμ_roots : μ ∈ A_s.charpoly.roots :=
      (Polynomial.mem_roots (Matrix.charpoly_monic A_s).ne_zero).mpr
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
    rw [hchar, hroots_eq, Multiset.mem_map] at hμ_roots
    obtain ⟨q, hqF, rfl⟩ := hμ_roots
    rcases Finset.mem_insert.mp hqF with rfl | hqU
    · exact hqu_le1 hs_ge
    · obtain ⟨ζ, hζU, rfl⟩ := Finset.mem_image.mp hqU
      by_cases hζ1 : ζ = 1
      · rw [(hq_of_spec ζ hζU).2.2 hζ1, eigenvalueOfRoot_one, norm_one]
      · have hsq : ‖eigenvalueOfRoot alpha (alpha * L) (q_of ζ)‖ ^ 2 < 1 :=
          (Classical.choose_spec (Classical.choose_spec (hspec_reg ζ)).2.2).2 hζU hζ1 alpha hα0
            (hα_lt_reg.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ hζU))) (q_of ζ)
            (ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le _ hζU))
              (hq_of_spec ζ hζU).1)
        nlinarith [norm_nonneg (eigenvalueOfRoot alpha (alpha * L) (q_of ζ))]

/-- Practical sufficiency of the leading-order redistribution threshold `s_0(L) = (L - 2)/(L - 1)`:
for fixed `4 ≤ N`, `c : Fin N`, and `2 < L`, `s_0(L)` exceeds `exactRedistributionThreshold` by
`L * (L - 2) / (2 * (L - 1) ^ 2) * alpha ^ 2 + O(alpha ^ 3)` and renders `blendedCellMergingMatrix`
at `s = s_0(L)` spectrally stable for all sufficiently small `alpha > 0`. -/
theorem leadingThreshold_practical_corollary {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin N)
    {L : ℝ} (hL : 2 < L) :
    ((fun alpha : ℝ ↦ (leadingThreshold L - exactRedistributionThreshold N alpha L) -
          L * (L - 2) / (2 * (L - 1) ^ 2) * alpha ^ 2) =O[𝓝[>] 0] (fun alpha ↦ alpha ^ 3)) ∧
    (∀ᶠ alpha : ℝ in 𝓝[>] 0, exactRedistributionThreshold N alpha L < leadingThreshold L) ∧
    (∀ᶠ alpha : ℝ in 𝓝[>] 0, ∀ μ ∈ spectrum ℂ
        ((blendedCellMergingMatrix N c alpha (alpha * L) (leadingThreshold L)).map Complex.ofReal),
      ‖μ‖ ≤ 1) := by
  have hbigO : (fun alpha : ℝ ↦ (leadingThreshold L - exactRedistributionThreshold N alpha L) -
        L * (L - 2) / (2 * (L - 1) ^ 2) * alpha ^ 2) =O[𝓝[>] 0] (fun alpha ↦ alpha ^ 3) :=
    (exactRedistributionThreshold_sub_isBigO hN hL).neg_left.congr_left fun _ ↦ by ring
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hbigO
  let C' : ℝ := max C 1; let K : ℝ := L * (L - 2) / (2 * (L - 1) ^ 2)
  have hK_pos : 0 < K := div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos two_pos (sq_pos_of_pos (by linarith)))
  have hstrict : ∀ᶠ alpha : ℝ in 𝓝[>] 0,
      exactRedistributionThreshold N alpha L < leadingThreshold L := by
    filter_upwards [hC_ev, Ioo_mem_nhdsGT
        (div_pos hK_pos (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right C 1))))]
      with alpha hCa ⟨hα0, hα_lt⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_of_pos hα0] at hCa
    have hCa' : |(leadingThreshold L - exactRedistributionThreshold N alpha L) - K * alpha ^ 2| ≤
        C' * alpha ^ 3 :=
      hCa.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
    have hC'_pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right C 1)
    have hmul : 2 * C' * alpha < K := by
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * C')).mp hα_lt]
    have hC3 : C' * alpha ^ 3 < (K / 2) * alpha ^ 2 := by nlinarith [sq_pos_of_pos hα0]
    have hpos_K2 : 0 < (K / 2) * alpha ^ 2 := by positivity
    linarith [(abs_le.mp hCa').1]
  obtain ⟨α₀, hα₀_pos, δ, hδ_pos, _, hloc⟩ := local_redistribution_threshold hN c hL
  refine ⟨hbigO, hstrict, ?_⟩
  filter_upwards [hstrict, Ioo_mem_nhdsGT hα₀_pos] with alpha hlt hα_in
  exact ((hloc alpha hα_in).2 (leadingThreshold L) ⟨by linarith, by linarith⟩).2.mpr hlt.le

/-- For fixed `0 < L < 2` and `4 ≤ N`, the unstabilized operator `s = 0` is already spectrally
stable for all sufficiently small `alpha > 0`. -/
theorem unstabilized_stable_below_two {N : ℕ} [NeZero N] (hN : 4 ≤ N) (c : Fin N)
    {L : ℝ} (hL0 : 0 < L) (hL2 : L < 2) :
    ∀ᶠ alpha : ℝ in 𝓝[>] 0, ∀ μ ∈ spectrum ℂ
        ((blendedCellMergingMatrix N c alpha (alpha * L) 0).map Complex.ofReal), ‖μ‖ ≤ 1 := by
  have hKpos : ({L} : Set ℝ) ⊆ Set.Ioi 0 := fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; exact hL0
  filter_upwards [limiting_redistribution_boundary (by omega : 3 ≤ N) c isCompact_singleton hKpos
    (by linarith : 0 < (2 - L) / 2)] with alpha ⟨hstab, _⟩
  rw [blendedCellMergingMatrix_zero]; exact hstab L (Set.mem_singleton L) (by linarith)

/-! ### Non-vacuity instantiation -/

/-- Concrete `N = 4`, `c = 0`, `L = 4` instantiation witnessing `leadingThreshold 4 = 2 / 3`,
eventual strict inequality `exactRedistributionThreshold 4 alpha 4 < 2 / 3`, eventual spectral
stability at `s = 2 / 3`, and exact rational evaluation `726 / 1091` at `alpha = 1 / 10`. -/
theorem concrete_four_cell_redistribution_threshold :
    leadingThreshold 4 = 2 / 3 ∧ exactRedistributionThreshold 4 (1 / 10) 4 = 726 / 1091 ∧
    (∀ᶠ alpha : ℝ in 𝓝[>] 0, exactRedistributionThreshold 4 alpha 4 < 2 / 3 ∧
      ∀ μ ∈ spectrum ℂ
          ((blendedCellMergingMatrix 4 0 alpha (alpha * 4) (2 / 3)).map Complex.ofReal),
        ‖μ‖ ≤ 1) := by
  have hs₀ : leadingThreshold 4 = 2 / 3 := by rw [leadingThreshold_def]; norm_num
  have hexact : exactRedistributionThreshold 4 (1 / 10) 4 = 726 / 1091 := by
    rw [exactRedistributionThreshold_def, exactRedistributionThresholdNum_def,
      exactRedistributionThresholdDen_def, crossingRoot_def]; norm_num
  obtain ⟨_, hlt, hstab⟩ :=
    leadingThreshold_practical_corollary (N := 4) (by omega) 0 (L := 4) (by norm_num)
  rw [hs₀] at hlt hstab; exact ⟨hs₀, hexact, hlt.and hstab⟩

end Papers.arxiv_2607_28808
