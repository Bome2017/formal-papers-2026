module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola, Oscar Peralta,
   "Least Variability in a Polynomial-Square Class of Rational Kernels", arXiv:2608.29143,
   https://arxiv.org/abs/2608.29143. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29143.DegreeSelection
public import Papers.arxiv_2608_29143.EmpiricalMP
public import Papers.arxiv_2608_29143.GaussLaguerre
public import Papers.arxiv_2608_29143.LogSpacing
public import Papers.arxiv_2608_29143.LogSpacingPrufer
public import Papers.arxiv_2608_29143.QuadratureAdjacency
public import Papers.arxiv_2608_29143.RandomizationClass

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field

/-!
# Large-Order Asymptotics and Spatial/Index Localization

This module formalizes under standard Lean axioms Theorem 8.1 and
Corollary 8.2 of Battagliola and Peralta, *Least Variability in a
Polynomial-Square Class of Rational Kernels* (`arXiv:2608.29143`), establishing the sharp
large-order asymptotics and spatial/index localization of the minimal Laguerre zero spacing and
degree-`m` / rational-order `N = 2m + 1` convergence rates for every choice of minimizing adjacent
zero pairs.

## Main declarations

* `Papers.arxiv_2608_29143.tendsto_sq_mul_minAdjGap`,
  `Papers.arxiv_2608_29143.tendsto_mul_minLogLaguerreGap`,
  `Papers.arxiv_2608_29143.tendsto_minAdjGap_left_div`,
  `Papers.arxiv_2608_29143.tendsto_minAdjGap_right_div`,
  `Papers.arxiv_2608_29143.tendsto_minAdjGap_sub`,
  `Papers.arxiv_2608_29143.tendsto_minAdjGap_index_add_one_div`,
  `Papers.arxiv_2608_29143.tendsto_minAdjGap_index_div` (and `_of_nat` variants): sharp
  Laguerre-degree asymptotics $n^2 \Delta_n \to \pi^2 / 4$, $n \ell_n \to \pi$,
  $x_{j_n,n}/n, x_{j_n+1,n}/n \to 2$, $x_{j_n+1,n} - x_{j_n,n} \to 2\pi$, and
  $j_n/n \to 1/2 + 1/\pi$.
* `Papers.arxiv_2608_29143.tendsto_sq_mul_optVar`,
  `Papers.arxiv_2608_29143.tendsto_rationalOrder_sq_mul_optVar`,
  `Papers.arxiv_2608_29143.tendsto_optVar`,
  `Papers.arxiv_2608_29143.tendsto_optVar_left_div`,
  `Papers.arxiv_2608_29143.tendsto_optVar_right_div`,
  `Papers.arxiv_2608_29143.tendsto_optVar_sub`,
  `Papers.arxiv_2608_29143.tendsto_optVar_index_add_one_div`,
  `Papers.arxiv_2608_29143.tendsto_optVar_index_div`: degree-`m` and rational-order
  `N = 2m + 1` asymptotics $m^2 \mathfrak{v}_m \to \pi^2 / 4$ and
  $(2m + 1)^2 \mathfrak{v}_m \to \pi^2$ with deleted-pair localization.

## Source correspondence

* `main-square-class_CME.tex` (`arXiv:2608.29143`):
  - Section 8:
    `tendsto_sq_mul_minAdjGap` through `tendsto_optVar_index_div`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_29143

/-! ### Section 1: Sharp Large-Order Asymptotics and Localization (`thm:large-order`) -/

private lemma self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ Real.sinh t - t)
      (fun t : ℝ ↦ Real.cosh t - 1) hx_pos
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ Real.sinh t - t) (Set.Icc 0 x))
      (fun t _ ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t))
    simp only [Real.sinh_zero, sub_zero] at hc
    have hcosh : 1 ≤ Real.cosh c := by
      rw [Real.cosh_eq]; linarith [Real.add_one_le_exp c, Real.add_one_le_exp (-c)]
    have hmul : 0 ≤ ((Real.sinh x - x) / x) * x :=
      mul_nonneg (hc ▸ sub_nonneg.mpr hcosh) hx_pos.le
    rw [div_mul_cancel₀ _ hx_pos.ne'] at hmul
    linarith

private lemma sum_Ico_sub_eq {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hsub := Finset.sum_range_sub (fun m ↦ f (a + m)) (b - a)
  rw [Nat.add_sub_of_le hab, Nat.add_zero] at hsub
  rw [← hsub]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_assoc]

private lemma tendsto_const_div_natCast (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c

private lemma tendsto_natCast_div_add_const (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + c)) Filter.atTop (𝓝 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + c / (n : ℝ))) Filter.atTop
      (𝓝 ((1 : ℝ) / (1 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_div_natCast c)) (by norm_num)
  rw [add_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma tendsto_natCast_div_two_mul_add_one :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (n : ℝ) + 1)) Filter.atTop (𝓝 (1 / 2)) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 + 1 / (n : ℝ))) Filter.atTop
      (𝓝 ((1 : ℝ) / (2 + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)
      (by norm_num)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

private lemma exists_eps_mp_upper_lt {b : ℝ} (hb : Real.pi ^ 2 / 4 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ε ^ 2 / ((2 - ε) ^ 2 *
        (TauCeti.Probability.marchenkoPastur 1 (Set.Icc (2 - ε) (2 + ε))).toReal ^ 2) < b := by
  let f : ℝ → ℝ := fun ε ↦ Real.pi ^ 2 * (2 + ε) / (2 - ε) ^ 3
  have hf_cont : ContinuousAt f 0 := by fun_prop (disch := norm_num)
  have hf0 : f 0 = Real.pi ^ 2 / 4 := by dsimp only [f]; ring
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp hf_cont (b - Real.pi ^ 2 / 4) (sub_pos.mpr hb)
  set ε : ℝ := min (1 / 2 : ℝ) (δ / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_lt : f ε < b := by
    have hdist : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact (min_le_right _ _).trans_lt (by linarith)
    have habs := hball hdist
    rw [Real.dist_eq, hf0, abs_lt] at habs
    linarith
  set c : ℝ := (ε / Real.pi) * Real.sqrt ((2 - ε) / (2 + ε))
  have hc_pos : 0 < c := by
    have hpi := Real.pi_pos
    have hrad : 0 < (2 - ε) / (2 + ε) := div_pos (by linarith) (by linarith)
    dsimp only [c]; positivity
  have h2m_pos : 0 < 2 - ε := by linarith
  have hfrac_le :
      ε ^ 2 / ((2 - ε) ^ 2 *
        (TauCeti.Probability.marchenkoPastur 1 (Set.Icc (2 - ε) (2 + ε))).toReal ^ 2) ≤
      ε ^ 2 / ((2 - ε) ^ 2 * c ^ 2) := by
    refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
    gcongr; exact marchenkoPastur_one_Icc_two_ge hε0 hε1
  have hfrac_eq : ε ^ 2 / ((2 - ε) ^ 2 * c ^ 2) = f ε := by
    dsimp only [c, f]
    have hsq : Real.sqrt ((2 - ε) / (2 + ε)) ^ 2 = (2 - ε) / (2 + ε) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    have hε_ne := hε0.ne'; have hpi_ne := Real.pi_ne_zero
    have h2m_ne := h2m_pos.ne'; have h2p_ne : 2 + ε ≠ 0 := by linarith
    simp only [mul_pow, div_pow, hsq]; field_simp
  exact ⟨ε, hε0, hε1, hfrac_le.trans_lt (hfrac_eq ▸ hε_lt)⟩

/-- Sharp large-order asymptotic of the minimal adjacent relative zero gap:
`n^2 * minAdjGap n → π^2 / 4` as `n → ∞`. -/
theorem tendsto_sq_mul_minAdjGap :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * minAdjGap n) Filter.atTop (𝓝 (Real.pi ^ 2 / 4)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlim : Filter.Tendsto
        (fun n : ℕ ↦ Real.pi ^ 2 * ((n : ℝ) / (2 * (n : ℝ) + 1)) ^ 2)
        Filter.atTop (𝓝 (Real.pi ^ 2 / 4)) := by
      have hsq := (tendsto_natCast_div_two_mul_add_one.pow 2).const_mul (Real.pi ^ 2)
      rwa [show Real.pi ^ 2 * (1 / 2 : ℝ) ^ 2 = Real.pi ^ 2 / 4 by ring] at hsq
    filter_upwards [Filter.eventually_ge_atTop 2, hlim.eventually (lt_mem_nhds ha)] with n hn hlow
    have hsinh : Real.pi / (2 * (n : ℝ) + 1) ≤ Real.sinh (minLogLaguerreGap n / 2) := by
      have h1 := minLogLaguerreGap_ge hn
      have h2 := self_le_sinh_of_nonneg (x := minLogLaguerreGap n / 2)
        (by linarith [minLogLaguerreGap_pos hn])
      have h3 : Real.pi / (2 * (n : ℝ) + 1) = (Real.pi / ((n : ℝ) + 1 / 2)) / 2 := by
        have hden : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
        field_simp
      linarith
    have hgap : (Real.pi / (2 * (n : ℝ) + 1)) ^ 2 ≤ minAdjGap n := by
      rw [minAdjGap_eq_sinh_sq hn]; exact pow_le_pow_left₀ (by positivity) hsinh 2
    have hmul : Real.pi ^ 2 * ((n : ℝ) / (2 * (n : ℝ) + 1)) ^ 2 ≤ (n : ℝ) ^ 2 * minAdjGap n := by
      rw [show Real.pi ^ 2 * ((n : ℝ) / (2 * (n : ℝ) + 1)) ^ 2 =
        (n : ℝ) ^ 2 * (Real.pi / (2 * (n : ℝ) + 1)) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hgap (sq_nonneg _)
    exact hlow.trans_le hmul
  · obtain ⟨ε, hε0, hε1, hε_lt⟩ := exists_eps_mp_upper_lt hb
    let S : ∀ n : ℕ, Finset (Fin n) := fun n ↦
      Finset.univ.filter (fun r : Fin n ↦
        2 - ε ≤ laguerreNode n r / (n : ℝ) ∧ laguerreNode n r / (n : ℝ) ≤ 2 + ε)
    have hS_lim : Filter.Tendsto (fun n : ℕ ↦ ((S n).card : ℝ) / (n : ℝ)) Filter.atTop
        (𝓝 ((TauCeti.Probability.marchenkoPastur 1 (Set.Icc (2 - ε) (2 + ε))).toReal)) := by
      dsimp only [S]; exact tendsto_card_laguerreNode_Icc_div (2 - ε) (2 + ε) (by linarith)
    set μ := (TauCeti.Probability.marchenkoPastur 1 (Set.Icc (2 - ε) (2 + ε))).toReal
    have hμ_pos : 0 < μ := marchenkoPastur_one_Icc_two_pos hε0 hε1
    have hS_sub_lim : Filter.Tendsto (fun n : ℕ ↦ (((S n).card : ℝ) - 1) / (n : ℝ))
        Filter.atTop (𝓝 μ) := by
      simpa [sub_div] using hS_lim.sub tendsto_one_div_atTop_nhds_zero_nat
    have hU_cont : ContinuousAt (fun u : ℝ ↦ ε ^ 2 / ((2 - ε) ^ 2 * u ^ 2)) μ := by
      have h2m : 2 - ε ≠ 0 := by linarith
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      fun_prop (disch := positivity)
    have hU_lim := hU_cont.tendsto.comp hS_sub_lim
    have hN_card : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ (S n).card := by
      filter_upwards [Filter.eventually_ge_atTop 1,
        hS_lim.eventually (lt_mem_nhds (half_lt_self hμ_pos)),
        tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / μ)]
        with n hn hrate hn_big
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hrate_pos : 0 < ((S n).card : ℝ) / (n : ℝ) := lt_trans (half_pos hμ_pos) hrate
      have h1 : (1 : ℝ) < ((S n).card : ℝ) := by
        calc
          (1 : ℝ) = (μ / 2) * (2 / μ) := by field_simp [hμ_pos.ne']
          _ < (((S n).card : ℝ) / (n : ℝ)) * (n : ℝ) :=
            mul_lt_mul' hrate.le hn_big (by positivity) hrate_pos
          _ = ((S n).card : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
      exact_mod_cast h1
    filter_upwards [Filter.eventually_ge_atTop 2, hN_card,
      hU_lim.eventually (gt_mem_nhds hε_lt)] with n hn hcard hU_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_ne : (S n).Nonempty := Finset.card_pos.mp (by omega)
    set r₀ : Fin n := (S n).min' hS_ne
    set s₀ : Fin n := (S n).max' hS_ne
    have hr₀_mem := Finset.min'_mem (S n) hS_ne
    have hs₀_mem := Finset.max'_mem (S n) hS_ne
    have hr₀_ne_s₀ : r₀ ≠ s₀ := fun heq ↦ by
      have hsub1 : S n ⊆ {r₀} := fun r hr ↦ Finset.mem_singleton.mpr
        (le_antisymm ((Finset.le_max' (S n) r hr).trans_eq heq.symm) (Finset.min'_le (S n) r hr))
      have hle1 := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton r₀)
      omega
    have hr₀_lt_s₀ : (r₀ : ℕ) < (s₀ : ℕ) :=
      lt_of_le_of_ne (Finset.min'_le (S n) s₀ hs₀_mem) (Fin.val_ne_of_ne hr₀_ne_s₀)
    have hcard_le : (S n).card ≤ (s₀ : ℕ) - (r₀ : ℕ) + 1 := by
      have h1 := Finset.card_le_card_of_injOn Fin.val
        (fun r hr ↦ by
          have hmin : r₀ ≤ r := Finset.min'_le (S n) r hr
          have hmax : r ≤ s₀ := Finset.le_max' (S n) r hr
          exact Finset.mem_Icc.mpr ⟨hmin, hmax⟩)
        (fun a _ b _ h ↦ Fin.ext h)
      rw [Nat.card_Icc] at h1; omega
    set I : Finset ℕ := Finset.Ico (r₀ : ℕ) (s₀ : ℕ)
    have hI_card : (S n).card - 1 ≤ I.card := by rw [Nat.card_Ico]; omega
    have hI_pos : 0 < I.card := by omega
    let nodeNat : ℕ → ℝ := fun k ↦ if hk : k < n then laguerreNode n ⟨k, hk⟩ else 0
    have hr₀_bnd := (Finset.mem_filter.mp hr₀_mem).2
    have hs₀_bnd := (Finset.mem_filter.mp hs₀_mem).2
    have hsum_le : ∑ k ∈ I, (nodeNat (k + 1) - nodeNat k) ≤ 2 * ε * (n : ℝ) := by
      rw [sum_Ico_sub_eq hr₀_lt_s₀.le]
      simp only [nodeNat, dite_eq_left s₀.isLt, dite_eq_left r₀.isLt, Fin.eta]
      linarith [(le_div_iff₀ hn_pos).mp hr₀_bnd.1, (div_le_iff₀ hn_pos).mp hs₀_bnd.2]
    have hex_k : ∃ k ∈ I, nodeNat (k + 1) - nodeNat k ≤ 2 * ε * (n : ℝ) / (I.card : ℝ) := by
      by_contra! hgt
      have hlt_sum := Finset.sum_lt_sum_of_nonempty
        ⟨(r₀ : ℕ), Finset.left_mem_Ico.mpr hr₀_lt_s₀⟩ hgt
      have hconst_sum : ∑ _k ∈ I, (2 * ε * (n : ℝ) / (I.card : ℝ)) = 2 * ε * (n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hI_pos.ne')]
      linarith
    obtain ⟨k, hk_mem, hk_le⟩ := hex_k
    rw [Finset.mem_Ico] at hk_mem
    have hs₀_lt : (s₀ : ℕ) < n := s₀.isLt
    set j : Fin (n - 1) := ⟨k, by omega⟩
    set x : ℝ := laguerreNode n (adjLeftIdx j)
    set y : ℝ := laguerreNode n (adjRightIdx j)
    have hxy_lt : x < y := strictMono_laguerreNode n (adjLeftIdx_lt_adjRightIdx j)
    have hx_lo : (2 - ε) * (n : ℝ) ≤ x := ((le_div_iff₀ hn_pos).mp hr₀_bnd.1).trans
      ((strictMono_laguerreNode n).monotone (Fin.mk_le_mk.mpr hk_mem.1))
    have hy_lo : (2 - ε) * (n : ℝ) ≤ y := hx_lo.trans hxy_lt.le
    have hy_sub_x : y - x ≤ 2 * ε * (n : ℝ) / ((S n).card - 1 : ℝ) := by
      have hk1 : nodeNat (k + 1) = y := dite_eq_left (by omega : k + 1 < n)
      have hk0 : nodeNat k = x := dite_eq_left (by omega : k < n)
      rw [← hk1, ← hk0]
      refine hk_le.trans (div_le_div_of_nonneg_left (by positivity)
        (sub_pos.mpr (by exact_mod_cast (by omega : 1 < (S n).card))) ?_)
      have h1 : (I.card : ℝ) ≥ ((S n).card - 1 : ℕ) := by exact_mod_cast hI_card
      rwa [Nat.cast_sub (by omega : 1 ≤ (S n).card), Nat.cast_one] at h1
    have h2m_pos : 0 < 2 - ε := by linarith
    have hadj_le : adjGap n j ≤
        (2 * ε * (n : ℝ) / ((S n).card - 1 : ℝ)) ^ 2 /
          (4 * ((2 - ε) * (n : ℝ)) * ((2 - ε) * (n : ℝ))) := by
      rw [adjGap_def]; simp_rw [← laguerreNode_def]
      have hx0 : 0 ≤ x := (laguerreNode_pos n (adjLeftIdx j)).le
      have hy0 : 0 ≤ y := (laguerreNode_pos n (adjRightIdx j)).le
      have hden_pos : 0 < 4 * ((2 - ε) * (n : ℝ)) * ((2 - ε) * (n : ℝ)) := by positivity
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hxy_lt.le) hy_sub_x 2)
        (by positivity)).trans (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos
          (mul_le_mul (by linarith : 4 * ((2 - ε) * (n : ℝ)) ≤ 4 * x) hy_lo
            (by positivity) (by positivity)))
    have hmul_le : (n : ℝ) ^ 2 * minAdjGap n ≤
        ε ^ 2 / ((2 - ε) ^ 2 * ((((S n).card : ℝ) - 1) / (n : ℝ)) ^ 2) := by
      have h2 : (n : ℝ) ^ 2 *
          ((2 * ε * (n : ℝ) / ((S n).card - 1 : ℝ)) ^ 2 /
            (4 * ((2 - ε) * (n : ℝ)) * ((2 - ε) * (n : ℝ)))) =
          ε ^ 2 / ((2 - ε) ^ 2 * ((((S n).card : ℝ) - 1) / (n : ℝ)) ^ 2) := by
        have hcard_ne : (((S n).card : ℝ) - 1) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast (by omega : (S n).card ≠ 1))
        have hn_ne := hn_pos.ne'; have h2m_ne := h2m_pos.ne'
        field_simp; ring
      exact ((mul_le_mul_of_nonneg_left ((minAdjGap_le hn j).trans hadj_le)
        (sq_nonneg (n : ℝ))).trans_eq h2)
    exact hmul_le.trans_lt hU_lt

/-- Sharp large-order asymptotic of the minimal logarithmic zero gap:
`n * minLogLaguerreGap n → π` as `n → ∞`. -/
theorem tendsto_mul_minLogLaguerreGap :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * minLogLaguerreGap n) Filter.atTop (𝓝 Real.pi) := by
  have hlow : ∀ᶠ n : ℕ in Filter.atTop,
      Real.pi * ((n : ℝ) / ((n : ℝ) + 1 / 2)) ≤ (n : ℝ) * minLogLaguerreGap n := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have h1 := mul_le_mul_of_nonneg_left (minLogLaguerreGap_ge hn) (Nat.cast_nonneg n)
    rwa [show (n : ℝ) * (Real.pi / ((n : ℝ) + 1 / 2)) =
      Real.pi * ((n : ℝ) / ((n : ℝ) + 1 / 2)) by ring] at h1
  have hhigh : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * minLogLaguerreGap n ≤ 2 * Real.sqrt ((n : ℝ) ^ 2 * minAdjGap n) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hhalf_nn : 0 ≤ minLogLaguerreGap n / 2 := by linarith [minLogLaguerreGap_pos hn]
    have hsqrt : minLogLaguerreGap n / 2 ≤ Real.sqrt (minAdjGap n) := by
      rw [minAdjGap_eq_sinh_sq hn]
      exact Real.le_sqrt_of_sq_le (pow_le_pow_left₀ hhalf_nn (self_le_sinh_of_nonneg hhalf_nn) 2)
    have hmul : (n : ℝ) * minLogLaguerreGap n ≤ 2 * ((n : ℝ) * Real.sqrt (minAdjGap n)) := by
      linarith [mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg n)]
    rwa [Real.sqrt_mul (sq_nonneg (n : ℝ)), Real.sqrt_sq (Nat.cast_nonneg n)]
  have hlim_low : Filter.Tendsto (fun n : ℕ ↦ Real.pi * ((n : ℝ) / ((n : ℝ) + 1 / 2)))
      Filter.atTop (𝓝 Real.pi) := by
    simpa using (tendsto_natCast_div_add_const (1 / 2)).const_mul Real.pi
  have hlim_high : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sqrt ((n : ℝ) ^ 2 * minAdjGap n))
      Filter.atTop (𝓝 Real.pi) := by
    have h1 := (Real.continuous_sqrt.tendsto (Real.pi ^ 2 / 4)).comp tendsto_sq_mul_minAdjGap
    have h2 : Real.sqrt (Real.pi ^ 2 / 4) = Real.pi / 2 := by
      rw [show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring,
        Real.sqrt_sq (div_nonneg Real.pi_pos.le (by norm_num))]
    rw [h2] at h1
    simpa [mul_div_cancel₀ Real.pi (by norm_num : (2 : ℝ) ≠ 0)] using h1.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low hlim_high hlow hhigh

private lemma logLaguerreGap_eq_minLogLaguerreGap_of_adjGap_eq {n : ℕ} (hn : 2 ≤ n)
    {j : Fin (n - 1)} (hj : adjGap n j = minAdjGap n) :
    Real.log (laguerreNode n (adjRightIdx j)) - Real.log (laguerreNode n (adjLeftIdx j)) =
      minLogLaguerreGap n := by
  have hx := laguerreNode_pos n (adjLeftIdx j)
  have hxy := strictMono_laguerreNode n (adjLeftIdx_lt_adjRightIdx j)
  have hsinh_eq :
      Real.sinh (logLaguerreGap n j / 2) = Real.sinh (minLogLaguerreGap n / 2) := by
    have hsq : Real.sinh (logLaguerreGap n j / 2) ^ 2 =
        Real.sinh (minLogLaguerreGap n / 2) ^ 2 := by
      rw [← minAdjGap_eq_sinh_sq hn, ← hj, adjGap_def, logLaguerreGap_def]
      simp_rw [← laguerreNode_def]
      exact (adjGap_eq_sinh_sq hx hxy).symm
    have h1 := Real.sinh_nonneg_iff (x := logLaguerreGap n j / 2).mpr
      (by linarith [logLaguerreGap_pos n j])
    have h2 := Real.sinh_nonneg_iff (x := minLogLaguerreGap n / 2).mpr
      (by linarith [minLogLaguerreGap_pos hn])
    nlinarith
  have hhalf := Real.sinh_strictMono.injective hsinh_eq
  simp_rw [laguerreNode_def]
  rw [← logLaguerreGap_def]
  linarith

private lemma adjRight_eq_exp_mul_adjLeft {n : ℕ} (hn : 2 ≤ n)
    {j : Fin (n - 1)} (hj : adjGap n j = minAdjGap n) :
    laguerreNode n (adjRightIdx j) =
      Real.exp (minLogLaguerreGap n) * laguerreNode n (adjLeftIdx j) := by
  set x := laguerreNode n (adjLeftIdx j)
  set y := laguerreNode n (adjRightIdx j)
  have hx := laguerreNode_pos n (adjLeftIdx j)
  have hxy := strictMono_laguerreNode n (adjLeftIdx_lt_adjRightIdx j)
  have hgap := logLaguerreGap_eq_minLogLaguerreGap_of_adjGap_eq hn hj
  calc
    y = Real.exp (Real.log y) := (Real.exp_log (hx.trans hxy)).symm
    _ = Real.exp ((Real.log y - Real.log x) + Real.log x) := by ring_nf
    _ = Real.exp (minLogLaguerreGap n) * Real.exp (Real.log x) := by rw [hgap, Real.exp_add]
    _ = Real.exp (minLogLaguerreGap n) * x := by rw [Real.exp_log hx]

private lemma exists_mem_Icc_log_potential_ge {n : ℕ} (hn : 2 ≤ n)
    {j : Fin (n - 1)} (hj : adjGap n j = minAdjGap n) :
    ∃ t : ℝ, laguerreNode n (adjLeftIdx j) ≤ t ∧ t ≤ laguerreNode n (adjRightIdx j) ∧
      Real.pi ^ 2 / minLogLaguerreGap n ^ 2 ≤ ((n : ℝ) + 1 / 2) * t - t ^ 2 / 4 := by
  set x := laguerreNode n (adjLeftIdx j)
  set y := laguerreNode n (adjRightIdx j)
  have hx := laguerreNode_pos n (adjLeftIdx j)
  have hxy := strictMono_laguerreNode n (adjLeftIdx_lt_adjRightIdx j)
  set a := Real.log x
  set b := Real.log y
  have hab : a < b := Real.log_lt_log hx hxy
  have ha : logLaguerreFun n a = 0 := (logLaguerreFun_eq_zero_iff n a).mpr ⟨adjLeftIdx j, rfl⟩
  have hb : logLaguerreFun n b = 0 := (logLaguerreFun_eq_zero_iff n b).mpr ⟨adjRightIdx j, rfl⟩
  have hno : ∀ s ∈ Set.Ioo a b, logLaguerreFun n s ≠ 0 := by
    intro s hs hzero
    obtain ⟨r, rfl⟩ := (logLaguerreFun_eq_zero_iff n s).mp hzero
    have hr_pos := Polynomial.genLaguerreZero_pos (α := 0) (by norm_num) n r
    have hi1 : adjLeftIdx j < r :=
      (Polynomial.strictMono_genLaguerreZero (by norm_num) n).lt_iff_lt.mp
        ((Real.log_lt_log_iff hx hr_pos).mp hs.1)
    have hi2 : r < adjRightIdx j :=
      (Polynomial.strictMono_genLaguerreZero (by norm_num) n).lt_iff_lt.mp
        ((Real.log_lt_log_iff hr_pos (hx.trans hxy)).mp hs.2)
    have hv1 : j.val < r.val := hi1
    have hv2 : r.val < j.val + 1 := hi2
    omega
  obtain ⟨s, hs_mem, hs_pot⟩ :=
    exists_le_logLaguerrePotential_of_consecutive_zeros n hab ha hb hno
  set t := Real.exp s
  have hxt : x ≤ t := by
    dsimp only [x, t]; rw [← Real.exp_log hx]; exact Real.exp_le_exp.mpr hs_mem.1
  have hty : t ≤ y := by
    dsimp only [y, t]; rw [← Real.exp_log (hx.trans hxy)]; exact Real.exp_le_exp.mpr hs_mem.2
  have hpot_eq : logLaguerrePotential n s = ((n : ℝ) + 1 / 2) * t - t ^ 2 / 4 := by
    rw [logLaguerrePotential_def, show 2 * s = s + s by ring, Real.exp_add, sq]
  rw [logLaguerreGap_eq_minLogLaguerreGap_of_adjGap_eq hn hj, hpot_eq] at hs_pot
  exact ⟨t, hxt, hty, hs_pot⟩

private lemma tendsto_minLogLaguerreGap_zero :
    Filter.Tendsto minLogLaguerreGap Filter.atTop (𝓝 0) := by
  have heq : ∀ᶠ n : ℕ in Filter.atTop,
      minLogLaguerreGap n = ((n : ℝ) * minLogLaguerreGap n) / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) * minLogLaguerreGap n) / (n : ℝ))
      Filter.atTop (𝓝 (Real.pi * 0)) := by
    simpa [div_eq_mul_inv] using tendsto_mul_minLogLaguerreGap.mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hlim
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

private lemma tendsto_minAdjGap_mid_div
    (j : ∀ n : ℕ, 2 ≤ n → Fin (n - 1))
    (hj : ∀ n (hn : 2 ≤ n), adjGap n (j n hn) = minAdjGap n) :
    ∃ t : ℕ → ℝ,
      (∀ n (hn : 2 ≤ n),
        laguerreNode n (adjLeftIdx (j n hn)) ≤ t n ∧
          t n ≤ laguerreNode n (adjRightIdx (j n hn))) ∧
      Filter.Tendsto (fun n : ℕ ↦ t n / (n : ℝ)) Filter.atTop (𝓝 2) := by
  have hex : ∀ n (hn : 2 ≤ n), ∃ t : ℝ,
      laguerreNode n (adjLeftIdx (j n hn)) ≤ t ∧
        t ≤ laguerreNode n (adjRightIdx (j n hn)) ∧
        Real.pi ^ 2 / minLogLaguerreGap n ^ 2 ≤ ((n : ℝ) + 1 / 2) * t - t ^ 2 / 4 :=
    fun n hn ↦ exists_mem_Icc_log_potential_ge hn (hj n hn)
  let t : ℕ → ℝ := fun n ↦ if hn : 2 ≤ n then (hex n hn).choose else 2 * (n : ℝ)
  refine ⟨t, fun n hn ↦ ?_, ?_⟩
  · have hspec := (hex n hn).choose_spec
    simp only [t, dite_eq_left hn]
    exact ⟨hspec.1, hspec.2.1⟩
  · let u : ℕ → ℝ := fun n ↦ t n / (n : ℝ) - 2 - 1 / (n : ℝ)
    let b : ℕ → ℝ := fun n ↦
      4 * ((1 + 1 / (2 * (n : ℝ))) ^ 2 - Real.pi ^ 2 / ((n : ℝ) * minLogLaguerreGap n) ^ 2)
    have hsq_le : ∀ᶠ n : ℕ in Filter.atTop, u n ^ 2 ≤ b n := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have ht_eq : t n = (hex n hn).choose := dite_eq_left hn
      have hpot := (hex n hn).choose_spec.2.2
      rw [← ht_eq] at hpot
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : Real.pi ^ 2 / ((n : ℝ) * minLogLaguerreGap n) ^ 2 ≤
          (1 + 1 / (2 * (n : ℝ))) * (t n / (n : ℝ)) - (t n / (n : ℝ)) ^ 2 / 4 := by
        rw [show Real.pi ^ 2 / ((n : ℝ) * minLogLaguerreGap n) ^ 2 =
            (Real.pi ^ 2 / minLogLaguerreGap n ^ 2) / (n : ℝ) ^ 2 by ring,
          show (1 + 1 / (2 * (n : ℝ))) * (t n / (n : ℝ)) - (t n / (n : ℝ)) ^ 2 / 4 =
            (((n : ℝ) + 1 / 2) * t n - t n ^ 2 / 4) / (n : ℝ) ^ 2 by field_simp]
        exact div_le_div_of_nonneg_right hpot (sq_nonneg _)
      have hid : (1 + 1 / (2 * (n : ℝ))) * (t n / (n : ℝ)) - (t n / (n : ℝ)) ^ 2 / 4 =
          (1 + 1 / (2 * (n : ℝ))) ^ 2 - u n ^ 2 / 4 := by dsimp only [u]; field_simp; ring
      rw [hid] at hdiv
      dsimp only [b]; linarith
    have hb_lim : Filter.Tendsto b Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / (2 * (n : ℝ))) Filter.atTop (𝓝 1) := by
        simpa [div_eq_mul_inv, mul_comm] using
          tendsto_const_nhds.add (tendsto_const_div_natCast (1 / 2))
      have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.pi ^ 2 / ((n : ℝ) * minLogLaguerreGap n) ^ 2)
          Filter.atTop (𝓝 1) := by
        have hdiv : Filter.Tendsto
            (fun n : ℕ ↦ Real.pi ^ 2 / ((n : ℝ) * minLogLaguerreGap n) ^ 2)
            Filter.atTop (𝓝 (Real.pi ^ 2 / Real.pi ^ 2)) :=
          tendsto_const_nhds.div (tendsto_mul_minLogLaguerreGap.pow 2)
            (pow_ne_zero 2 Real.pi_ne_zero)
        rwa [div_self (pow_ne_zero 2 Real.pi_ne_zero)] at hdiv
      simpa [b] using ((h1.pow 2).sub h2).const_mul 4
    have hu_sq_lim : Filter.Tendsto (fun n : ℕ ↦ u n ^ 2) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb_lim
        (Filter.Eventually.of_forall fun n ↦ sq_nonneg (u n)) hsq_le
    have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 0) := by
      have hsqrt : Filter.Tendsto (fun n : ℕ ↦ |u n|) Filter.atTop (𝓝 0) := by
        simpa using ((Real.continuous_sqrt.tendsto 0).comp hu_sq_lim).congr
          fun n ↦ Real.sqrt_sq_eq_abs (u n)
      exact (tendsto_zero_iff_abs_tendsto_zero (f := u) (l := Filter.atTop)).mpr hsqrt
    have hadd : Filter.Tendsto (fun n : ℕ ↦ u n + (2 + 1 / (n : ℝ))) Filter.atTop (𝓝 2) := by
      simpa using hu_lim.add (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)
    exact hadd.congr'
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n _; dsimp only [u]; ring)

/-- Left-endpoint localization:
`laguerreNode n (adjLeftIdx (j n hn)) / n → 2` as `n → ∞` for any sequence of minimizing
indices `j`. -/
theorem tendsto_minAdjGap_left_div
    (j : ∀ n : ℕ, 2 ≤ n → Fin (n - 1))
    (hj : ∀ n (hn : 2 ≤ n), adjGap n (j n hn) = minAdjGap n) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then laguerreNode n (adjLeftIdx (j n hn)) / (n : ℝ) else 2)
      Filter.atTop (𝓝 2) := by
  obtain ⟨t, ht_bnd, ht_lim⟩ := tendsto_minAdjGap_mid_div j hj
  have hlow : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-minLogLaguerreGap n) * (t n / (n : ℝ)) ≤
        if hn : 2 ≤ n then laguerreNode n (adjLeftIdx (j n hn)) / (n : ℝ) else 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [dite_eq_left hn, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    calc
      Real.exp (-minLogLaguerreGap n) * t n
        ≤ Real.exp (-minLogLaguerreGap n) * laguerreNode n (adjRightIdx (j n hn)) :=
            mul_le_mul_of_nonneg_left (ht_bnd n hn).2 (Real.exp_pos _).le
      _ = (Real.exp (-minLogLaguerreGap n) * Real.exp (minLogLaguerreGap n)) *
            laguerreNode n (adjLeftIdx (j n hn)) := by
            rw [adjRight_eq_exp_mul_adjLeft hn (hj n hn)]; ring
      _ = laguerreNode n (adjLeftIdx (j n hn)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hhigh : ∀ᶠ n : ℕ in Filter.atTop,
      (if hn : 2 ≤ n then laguerreNode n (adjLeftIdx (j n hn)) / (n : ℝ) else 2) ≤
        t n / (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [dite_eq_left hn]
    exact div_le_div_of_nonneg_right (ht_bnd n hn).1 (Nat.cast_nonneg n)
  have hlim_low : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (-minLogLaguerreGap n) * (t n / (n : ℝ))) Filter.atTop (𝓝 2) := by
    have hneg : Filter.Tendsto (fun n : ℕ ↦ -minLogLaguerreGap n) Filter.atTop (𝓝 0) := by
      simpa using tendsto_minLogLaguerreGap_zero.neg
    have hexp : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-minLogLaguerreGap n)) Filter.atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg
    simpa using hexp.mul ht_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low ht_lim hlow hhigh

/-- Right-endpoint localization:
`laguerreNode n (adjRightIdx (j n hn)) / n → 2` as `n → ∞` for any sequence of minimizing
indices `j`. -/
theorem tendsto_minAdjGap_right_div
    (j : ∀ n : ℕ, 2 ≤ n → Fin (n - 1))
    (hj : ∀ n (hn : 2 ≤ n), adjGap n (j n hn) = minAdjGap n) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then laguerreNode n (adjRightIdx (j n hn)) / (n : ℝ) else 2)
      Filter.atTop (𝓝 2) := by
  have hleft := tendsto_minAdjGap_left_div j hj
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (minLogLaguerreGap n) *
        (if hn : 2 ≤ n then laguerreNode n (adjLeftIdx (j n hn)) / (n : ℝ) else 2))
      Filter.atTop (𝓝 2) := by
    have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (minLogLaguerreGap n)) Filter.atTop (𝓝 1) := by
      simpa [Function.comp_def] using
        (Real.continuous_exp.tendsto 0).comp tendsto_minLogLaguerreGap_zero
    simpa using hexp.mul hleft
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  rw [dite_eq_left hn, dite_eq_left hn, adjRight_eq_exp_mul_adjLeft hn (hj n hn), mul_div_assoc']

/-- Limiting absolute separation of a minimizing adjacent Laguerre zero pair:
`laguerreNode n (adjRightIdx (j n hn)) - laguerreNode n (adjLeftIdx (j n hn)) → 2 * π` as
`n → ∞`. -/
theorem tendsto_minAdjGap_sub
    (j : ∀ n : ℕ, 2 ≤ n → Fin (n - 1))
    (hj : ∀ n (hn : 2 ≤ n), adjGap n (j n hn) = minAdjGap n) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then
        laguerreNode n (adjRightIdx (j n hn)) - laguerreNode n (adjLeftIdx (j n hn))
      else 2 * Real.pi)
      Filter.atTop (𝓝 (2 * Real.pi)) := by
  let f : ℕ → ℝ := fun n ↦
    2 * Real.sqrt
      ((if hn : 2 ≤ n then laguerreNode n (adjLeftIdx (j n hn)) / (n : ℝ) else 2) *
       (if hn : 2 ≤ n then laguerreNode n (adjRightIdx (j n hn)) / (n : ℝ) else 2) *
       ((n : ℝ) ^ 2 * minAdjGap n))
  have hlim : Filter.Tendsto f Filter.atTop (𝓝 (2 * Real.pi)) := by
    have hprod := ((tendsto_minAdjGap_left_div j hj).mul (tendsto_minAdjGap_right_div j hj)).mul
      tendsto_sq_mul_minAdjGap
    have hsqrt := (Real.continuous_sqrt.tendsto (2 * 2 * (Real.pi ^ 2 / 4))).comp hprod
    have hval : Real.sqrt (2 * 2 * (Real.pi ^ 2 / 4)) = Real.pi := by
      rw [show (2 : ℝ) * 2 * (Real.pi ^ 2 / 4) = Real.pi ^ 2 by ring,
        Real.sqrt_sq Real.pi_pos.le]
    rw [hval] at hsqrt
    exact hsqrt.const_mul 2
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  dsimp only [f]
  rw [dite_eq_left hn, dite_eq_left hn, dite_eq_left hn]
  set x := laguerreNode n (adjLeftIdx (j n hn))
  set y := laguerreNode n (adjRightIdx (j n hn))
  have hx := laguerreNode_pos n (adjLeftIdx (j n hn))
  have hxy := strictMono_laguerreNode n (adjLeftIdx_lt_adjRightIdx (j n hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap : minAdjGap n = (y - x) ^ 2 / (4 * x * y) := by
    dsimp only [x, y]; rw [← hj n hn, adjGap_def]; simp_rw [← laguerreNode_def]
  have hsq : (x / (n : ℝ)) * (y / (n : ℝ)) * ((n : ℝ) ^ 2 * minAdjGap n) =
      ((y - x) / 2) ^ 2 := by
    rw [hgap]
    have hx_ne : x ≠ 0 := hx.ne'
    have hy_ne : y ≠ 0 := (hx.trans hxy).ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp; ring
  rw [hsq, Real.sqrt_sq (by linarith)]
  ring

private lemma marchenkoPastur_one_Ioc_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    (TauCeti.Probability.marchenkoPastur 1 (Set.Ioc a b)).toReal ≤ b - a := by
  have hmp : TauCeti.Probability.marchenkoPastur 1 (Set.Ioc a b) =
      ∫⁻ x in Set.Ioc a b,
        ENNReal.ofReal (Real.sqrt ((4 - x) * x) / (2 * Real.pi * x)) ∂volume := by
    rw [TauCeti.Probability.marchenkoPastur_eq_withDensity (by norm_num : (0 : ℝ≥0) < 1)]
    simp only [NNReal.coe_one, sub_self, zero_div, ENNReal.ofReal_zero, zero_smul, zero_add]
    rw [MeasureTheory.withDensity_apply _ measurableSet_Ioc]
    refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [show (1 + Real.sqrt (1 : ℝ)) ^ 2 = (4 : ℝ) by norm_num,
      show (1 - Real.sqrt (1 : ℝ)) ^ 2 = (0 : ℝ) by norm_num, sub_zero]
    ring_nf
  have hle_vol : TauCeti.Probability.marchenkoPastur 1 (Set.Ioc a b) ≤ volume (Set.Ioc a b) := by
    rw [hmp, ← MeasureTheory.setLIntegral_one (Set.Ioc a b)]
    refine MeasureTheory.lintegral_mono_ae ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hx1 : 1 ≤ x := ha.trans hx.1.le
    have hx3 : x ≤ 3 := hx.2.trans hb
    have hsqrt_le : Real.sqrt ((4 - x) * x) ≤ 2 := by
      calc
        Real.sqrt ((4 - x) * x) ≤ Real.sqrt 4 :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x - 2)])
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hden_ge : 2 ≤ 2 * Real.pi * x := by nlinarith [Real.pi_gt_three]
    exact (ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (hsqrt_le.trans hden_ge)
      (by positivity))).trans_eq ENNReal.ofReal_one
  rw [Real.volume_Ioc, ENNReal.le_ofReal_iff_toReal_le (MeasureTheory.measure_ne_top _ _)
    (sub_nonneg.mpr hab)] at hle_vol
  exact hle_vol

private lemma marchenkoPastur_one_Iic_toReal_eq {a b : ℝ} (hab : a ≤ b) :
    (TauCeti.Probability.marchenkoPastur 1 (Set.Iic b)).toReal =
      (TauCeti.Probability.marchenkoPastur 1 (Set.Iic a)).toReal +
        (TauCeti.Probability.marchenkoPastur 1 (Set.Ioc a b)).toReal := by
  have hadd : TauCeti.Probability.marchenkoPastur 1 (Set.Iic b) =
      TauCeti.Probability.marchenkoPastur 1 (Set.Iic a) +
        TauCeti.Probability.marchenkoPastur 1 (Set.Ioc a b) := by
    rw [← Set.Iic_union_Ioc_eq_Iic hab,
      MeasureTheory.measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  rw [hadd, ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _)]

private lemma marchenkoPastur_one_Iic_two_sub_ge {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 / 2 + 1 / Real.pi) - ε ≤
      (TauCeti.Probability.marchenkoPastur 1 (Set.Iic (2 - ε))).toReal := by
  have hreal := marchenkoPastur_one_Iic_toReal_eq (a := 2 - ε) (b := 2) (by linarith)
  rw [marchenkoPastur_one_Iic_two_eq] at hreal
  linarith [marchenkoPastur_one_Ioc_le (a := 2 - ε) (b := 2) (by linarith) (by linarith)
    (by norm_num)]

private lemma marchenkoPastur_one_Iic_two_add_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (TauCeti.Probability.marchenkoPastur 1 (Set.Iic (2 + ε))).toReal ≤
      (1 / 2 + 1 / Real.pi) + ε := by
  have hreal := marchenkoPastur_one_Iic_toReal_eq (a := 2) (b := 2 + ε) (by linarith)
  rw [marchenkoPastur_one_Iic_two_eq] at hreal
  linarith [marchenkoPastur_one_Ioc_le (a := 2) (b := 2 + ε) (by norm_num) (by linarith)
    (by linarith)]

private lemma tendsto_minAdjGap_index_sandwich
    (j : ∀ n : ℕ, 2 ≤ n → Fin (n - 1))
    (hj : ∀ n (hn : 2 ≤ n), adjGap n (j n hn) = minAdjGap n) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, ∃ hn : 2 ≤ n,
      (1 / 2 + 1 / Real.pi) - δ < ((j n hn : ℕ) : ℝ) / (n : ℝ) ∧
      (((j n hn : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) < (1 / 2 + 1 / Real.pi) + δ := by
  intro δ hδ
  set ε : ℝ := min (1 / 2 : ℝ) (δ / 3)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δ : ε ≤ δ / 3 := min_le_right _ _
  have hmp_low := marchenkoPastur_one_Iic_two_sub_ge hε0.le (by linarith)
  have hmp_high := marchenkoPastur_one_Iic_two_add_le hε0.le (by linarith)
  let A : ∀ n : ℕ, Finset (Fin n) := fun n ↦
    Finset.univ.filter (fun r : Fin n ↦ laguerreNode n r / (n : ℝ) ≤ 2 - ε)
  let B : ∀ n : ℕ, Finset (Fin n) := fun n ↦
    Finset.univ.filter (fun r : Fin n ↦ laguerreNode n r / (n : ℝ) ≤ 2 + ε)
  have hA_lim : Filter.Tendsto (fun n : ℕ ↦ ((A n).card : ℝ) / (n : ℝ)) Filter.atTop
      (𝓝 ((TauCeti.Probability.marchenkoPastur 1 (Set.Iic (2 - ε))).toReal)) := by
    dsimp only [A]; exact tendsto_card_laguerreNode_Iic_div (2 - ε)
  have hB_lim : Filter.Tendsto (fun n : ℕ ↦ ((B n).card : ℝ) / (n : ℝ)) Filter.atTop
      (𝓝 ((TauCeti.Probability.marchenkoPastur 1 (Set.Iic (2 + ε))).toReal)) := by
    dsimp only [B]; exact tendsto_card_laguerreNode_Iic_div (2 + ε)
  filter_upwards [Filter.eventually_ge_atTop 2,
    (tendsto_minAdjGap_left_div j hj).eventually (Metric.ball_mem_nhds 2 hε0),
    hA_lim.eventually (lt_mem_nhds (sub_lt_self _ hε0)),
    hB_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε0))]
    with n hn hloc hA_gt hB_lt
  refine ⟨hn, ?_⟩
  rw [dite_eq_left hn, Real.dist_eq, abs_lt] at hloc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_card : (A n).card ≤ (j n hn : ℕ) := by
    have himg : ∀ r ∈ A n, (r : ℕ) ∈ Finset.range (j n hn : ℕ) := by
      intro r hr
      rw [Finset.mem_range]
      have h1 : laguerreNode n r ≤ (2 - ε) * (n : ℝ) :=
        (div_le_iff₀ hn_pos).mp (Finset.mem_filter.mp hr).2
      have h2 : (2 - ε) * (n : ℝ) < laguerreNode n (adjLeftIdx (j n hn)) := by
        rw [← lt_div_iff₀ hn_pos]; linarith [hloc.1]
      exact (strictMono_laguerreNode n).lt_iff_lt.mp (h1.trans_lt h2)
    exact (Finset.card_le_card_of_injOn Fin.val himg (fun a _ b _ h ↦ Fin.ext h)).trans_eq
      (Finset.card_range _)
  have hB_card : (j n hn : ℕ) + 1 ≤ (B n).card := by
    have hj_lt : (j n hn : ℕ) < n - 1 := (j n hn).isLt
    let f : ℕ → Fin n := fun k ↦ if hk : k < n then ⟨k, hk⟩ else ⟨0, by omega⟩
    have hinj : Set.InjOn f (Finset.range ((j n hn : ℕ) + 1) : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      simp only [f, dite_eq_left (by omega : a < n), dite_eq_left (by omega : b < n),
        Fin.mk.injEq] at hab
      exact hab
    have himg : ∀ k ∈ Finset.range ((j n hn : ℕ) + 1), f k ∈ B n := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_lt : k < n := by omega
      dsimp only [B, f]
      rw [Finset.mem_filter, dite_eq_left hk_lt]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hnode_le : laguerreNode n ⟨k, hk_lt⟩ / (n : ℝ) ≤
          laguerreNode n (adjLeftIdx (j n hn)) / (n : ℝ) :=
        div_le_div_of_nonneg_right
          ((strictMono_laguerreNode n).monotone (Fin.mk_le_mk.mpr (by omega))) hn_pos.le
      linarith [hloc.2]
    exact (Finset.card_range ((j n hn : ℕ) + 1)).symm.trans_le
      (Finset.card_le_card_of_injOn f himg hinj)
  have hA_real : ((A n).card : ℝ) / (n : ℝ) ≤ ((j n hn : ℕ) : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hA_card) hn_pos.le
  have hB_real : (((j n hn : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ((B n).card : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hB_card) hn_pos.le
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_minAdjGap_index_of_sandwich
    (j : ∀ n : ℕ, 2 ≤ n → Fin (n - 1))
    (hj : ∀ n (hn : 2 ≤ n), adjGap n (j n hn) = minAdjGap n)
    (g : ∀ n : ℕ, 2 ≤ n → ℝ)
    (hg_lo : ∀ n (hn : 2 ≤ n), ((j n hn : ℕ) : ℝ) / (n : ℝ) ≤ g n hn)
    (hg_hi : ∀ n (hn : 2 ≤ n), g n hn ≤ (((j n hn : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then g n hn else 1 / 2 + 1 / Real.pi)
      Filter.atTop (𝓝 (1 / 2 + 1 / Real.pi)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_minAdjGap_index_sandwich j hj δ hδ)
  refine ⟨max N 2, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hlow, hhigh⟩ := hN n ((le_max_left N 2).trans hn)
  rw [dite_eq_left hn2, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hg_lo n hn2], by linarith [hg_hi n hn2]⟩

/-- Limiting one-based index proportion:
`(j n hn + 1) / n → 1 / 2 + 1 / π` as `n → ∞` for any sequence of minimizing indices `j`. -/
theorem tendsto_minAdjGap_index_add_one_div
    (j : ∀ n : ℕ, 2 ≤ n → Fin (n - 1))
    (hj : ∀ n (hn : 2 ≤ n), adjGap n (j n hn) = minAdjGap n) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then (((j n hn : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)
        else 1 / 2 + 1 / Real.pi)
      Filter.atTop (𝓝 (1 / 2 + 1 / Real.pi)) :=
  tendsto_minAdjGap_index_of_sandwich j hj
    (fun n hn ↦ (((j n hn : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ))
    (fun n hn ↦ div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (Nat.cast_nonneg n))
    (fun _ _ ↦ le_rfl)

/-- Limiting zero-based index proportion:
`j n hn / n → 1 / 2 + 1 / π` as `n → ∞` for any sequence of minimizing indices `j`. -/
theorem tendsto_minAdjGap_index_div
    (j : ∀ n : ℕ, 2 ≤ n → Fin (n - 1))
    (hj : ∀ n (hn : 2 ≤ n), adjGap n (j n hn) = minAdjGap n) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then ((j n hn : ℕ) : ℝ) / (n : ℝ)
        else 1 / 2 + 1 / Real.pi)
      Filter.atTop (𝓝 (1 / 2 + 1 / Real.pi)) :=
  tendsto_minAdjGap_index_of_sandwich j hj
    (fun n hn ↦ ((j n hn : ℕ) : ℝ) / (n : ℝ))
    (fun _ _ ↦ le_rfl)
    (fun n hn ↦ div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (Nat.cast_nonneg n))

/-- Left-endpoint localization for any `ℕ → ℕ` sequence of minimizing Laguerre zero indices. -/
theorem tendsto_minAdjGap_left_div_of_nat (j : ℕ → ℕ)
    (hj : ∀ n, 2 ≤ n → ∃ hlt : j n < n - 1, adjGap n ⟨j n, hlt⟩ = minAdjGap n) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then
        laguerreNode n ⟨j n, by obtain ⟨hlt, _⟩ := hj n hn; omega⟩ / (n : ℝ)
      else 2)
      Filter.atTop (𝓝 2) :=
  (tendsto_minAdjGap_left_div (fun n hn ↦ ⟨j n, (hj n hn).choose⟩)
    (fun n hn ↦ (hj n hn).choose_spec)).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        rw [dite_eq_left hn, dite_eq_left hn]; rfl)

/-- Right-endpoint localization for any `ℕ → ℕ` sequence of minimizing Laguerre zero indices. -/
theorem tendsto_minAdjGap_right_div_of_nat (j : ℕ → ℕ)
    (hj : ∀ n, 2 ≤ n → ∃ hlt : j n < n - 1, adjGap n ⟨j n, hlt⟩ = minAdjGap n) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then
        laguerreNode n ⟨j n + 1, by obtain ⟨hlt, _⟩ := hj n hn; omega⟩ / (n : ℝ)
      else 2)
      Filter.atTop (𝓝 2) :=
  (tendsto_minAdjGap_right_div (fun n hn ↦ ⟨j n, (hj n hn).choose⟩)
    (fun n hn ↦ (hj n hn).choose_spec)).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        rw [dite_eq_left hn, dite_eq_left hn]; rfl)

/-- Limiting absolute gap for any `ℕ → ℕ` sequence of minimizing Laguerre zero indices. -/
theorem tendsto_minAdjGap_sub_of_nat (j : ℕ → ℕ)
    (hj : ∀ n, 2 ≤ n → ∃ hlt : j n < n - 1, adjGap n ⟨j n, hlt⟩ = minAdjGap n) :
    Filter.Tendsto
      (fun n : ℕ ↦ if hn : 2 ≤ n then
        laguerreNode n ⟨j n + 1, by obtain ⟨hlt, _⟩ := hj n hn; omega⟩ -
          laguerreNode n ⟨j n, by obtain ⟨hlt, _⟩ := hj n hn; omega⟩
      else 2 * Real.pi)
      Filter.atTop (𝓝 (2 * Real.pi)) :=
  (tendsto_minAdjGap_sub (fun n hn ↦ ⟨j n, (hj n hn).choose⟩)
    (fun n hn ↦ (hj n hn).choose_spec)).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        rw [dite_eq_left hn, dite_eq_left hn]; rfl)

/-- Limiting one-based index proportion for any `ℕ → ℕ` sequence of minimizing Laguerre zero
indices. -/
theorem tendsto_minAdjGap_index_add_one_div_of_nat (j : ℕ → ℕ)
    (hj : ∀ n, 2 ≤ n → ∃ hlt : j n < n - 1, adjGap n ⟨j n, hlt⟩ = minAdjGap n) :
    Filter.Tendsto (fun n : ℕ ↦ ((j n + 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (1 / 2 + 1 / Real.pi)) :=
  (tendsto_minAdjGap_index_add_one_div (fun n hn ↦ ⟨j n, (hj n hn).choose⟩)
    (fun n hn ↦ (hj n hn).choose_spec)).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 2] with n hn; rw [dite_eq_left hn])

/-- Limiting zero-based index proportion for any `ℕ → ℕ` sequence of minimizing Laguerre zero
indices. -/
theorem tendsto_minAdjGap_index_div_of_nat (j : ℕ → ℕ)
    (hj : ∀ n, 2 ≤ n → ∃ hlt : j n < n - 1, adjGap n ⟨j n, hlt⟩ = minAdjGap n) :
    Filter.Tendsto (fun n : ℕ ↦ (j n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 (1 / 2 + 1 / Real.pi)) :=
  (tendsto_minAdjGap_index_div (fun n hn ↦ ⟨j n, (hj n hn).choose⟩)
    (fun n hn ↦ (hj n hn).choose_spec)).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 2] with n hn; rw [dite_eq_left hn])

/-! ### Section 2: Degree-`m` and Rational-Order Asymptotics -/

/-- Sharp large-degree asymptotic of the optimal variance:
`m^2 * optVar m → π^2 / 4` as `m → ∞`. -/
theorem tendsto_sq_mul_optVar :
    Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * optVar m) Filter.atTop (𝓝 (Real.pi ^ 2 / 4)) := by
  have hshift := (tendsto_add_atTop_iff_nat 2).mpr tendsto_sq_mul_minAdjGap
  have hprod := ((tendsto_natCast_div_add_const 2).pow 2).mul hshift
  rw [one_pow, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m _
  rw [optVar_eq_minAdjGap m]; push_cast
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- Sharp rational-order asymptotic of the optimal variance:
`(2 * m + 1)^2 * optVar m → π^2` as `m → ∞` for rational order `N = 2 * m + 1`. -/
theorem tendsto_rationalOrder_sq_mul_optVar :
    Filter.Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1) ^ 2 * optVar m)
      Filter.atTop (𝓝 (Real.pi ^ 2)) := by
  have hshift := (tendsto_add_atTop_iff_nat 2).mpr tendsto_sq_mul_minAdjGap
  have hratio : Filter.Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1) / ((m : ℝ) + 2))
      Filter.atTop (𝓝 2) := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (2 + 1 / (m : ℝ)) / (1 + 2 / (m : ℝ)))
        Filter.atTop (𝓝 ((2 + 0) / (1 + 0))) :=
      (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).div
        (tendsto_const_nhds.add (tendsto_const_div_natCast 2)) (by norm_num)
    rw [add_zero, add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hprod := (hratio.pow 2).mul hshift
  rw [show (2 : ℝ) ^ 2 * (Real.pi ^ 2 / 4) = Real.pi ^ 2 by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m _
  rw [optVar_eq_minAdjGap m]; push_cast
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- Vanishing of the optimal variance: `optVar m → 0` as `m → ∞`. -/
theorem tendsto_optVar :
    Filter.Tendsto optVar Filter.atTop (𝓝 0) := by
  have hlow : ∀ m : ℕ, (0 : ℝ) ≤ optVar m := fun m ↦ by
    rw [optVar_eq_minAdjGap m]; exact (minAdjGap_pos (by omega)).le
  have h2m : Filter.Tendsto (fun m : ℕ ↦ 2 * (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop h2m) hlow optVar_le_erlang

private def degSeqToLaguerre (j : ∀ m : ℕ, Fin ((m + 2) - 1)) :
    ∀ n : ℕ, 2 ≤ n → Fin (n - 1) :=
  fun n _ ↦ ⟨(j (n - 2) : ℕ), by have := (j (n - 2)).isLt; omega⟩

private lemma fin_val_eq_of_eq {f : ∀ k : ℕ, Fin ((k + 2) - 1)} {a b : ℕ} (h : a = b) :
    (f a : ℕ) = (f b : ℕ) := by
  subst h; rfl

private lemma degSeqToLaguerre_apply (j : ∀ m : ℕ, Fin ((m + 2) - 1)) (m : ℕ) :
    degSeqToLaguerre j (m + 2) (by omega) = j m :=
  Fin.ext (fin_val_eq_of_eq (Nat.add_sub_cancel m 2))

private lemma degSeqToLaguerre_spec (j : ∀ m : ℕ, Fin ((m + 2) - 1))
    (hj : ∀ m : ℕ, adjGap (m + 2) (j m) = minAdjGap (m + 2))
    (n : ℕ) (hn : 2 ≤ n) :
    adjGap n (degSeqToLaguerre j n hn) = minAdjGap n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [degSeqToLaguerre_apply]
  exact hj m

private lemma tendsto_add_two_of_dite {f : ∀ n : ℕ, 2 ≤ n → ℝ} {c : ℝ}
    (hf : Filter.Tendsto (fun n : ℕ ↦ if hn : 2 ≤ n then f n hn else c) Filter.atTop (𝓝 c)) :
    Filter.Tendsto (fun m : ℕ ↦ f (m + 2) (by omega)) Filter.atTop (𝓝 c) :=
  ((tendsto_add_atTop_iff_nat 2).mpr hf).congr
    fun m ↦ by rw [dite_eq_left (by omega : 2 ≤ m + 2)]

/-- Left-endpoint localization in degree `m`:
`laguerreNode (m + 2) (adjLeftIdx (j m)) / (m + 2) → 2` as `m → ∞`. -/
theorem tendsto_optVar_left_div
    (j : ∀ m : ℕ, Fin ((m + 2) - 1))
    (hj : ∀ m : ℕ, adjGap (m + 2) (j m) = minAdjGap (m + 2)) :
    Filter.Tendsto
      (fun m : ℕ ↦ laguerreNode (m + 2) (adjLeftIdx (j m)) / ((m : ℝ) + 2))
      Filter.atTop (𝓝 2) := by
  have h := tendsto_add_two_of_dite
    (tendsto_minAdjGap_left_div (degSeqToLaguerre j) (degSeqToLaguerre_spec j hj))
  simpa [degSeqToLaguerre_apply, Nat.cast_add, Nat.cast_ofNat] using h

/-- Right-endpoint localization in degree `m`:
`laguerreNode (m + 2) (adjRightIdx (j m)) / (m + 2) → 2` as `m → ∞`. -/
theorem tendsto_optVar_right_div
    (j : ∀ m : ℕ, Fin ((m + 2) - 1))
    (hj : ∀ m : ℕ, adjGap (m + 2) (j m) = minAdjGap (m + 2)) :
    Filter.Tendsto
      (fun m : ℕ ↦ laguerreNode (m + 2) (adjRightIdx (j m)) / ((m : ℝ) + 2))
      Filter.atTop (𝓝 2) := by
  have h := tendsto_add_two_of_dite
    (tendsto_minAdjGap_right_div (degSeqToLaguerre j) (degSeqToLaguerre_spec j hj))
  simpa [degSeqToLaguerre_apply, Nat.cast_add, Nat.cast_ofNat] using h

/-- Limiting absolute gap in degree `m`:
`laguerreNode (m + 2) (adjRightIdx (j m)) - laguerreNode (m + 2) (adjLeftIdx (j m)) → 2 * π` as
`m → ∞`. -/
theorem tendsto_optVar_sub
    (j : ∀ m : ℕ, Fin ((m + 2) - 1))
    (hj : ∀ m : ℕ, adjGap (m + 2) (j m) = minAdjGap (m + 2)) :
    Filter.Tendsto
      (fun m : ℕ ↦
        laguerreNode (m + 2) (adjRightIdx (j m)) - laguerreNode (m + 2) (adjLeftIdx (j m)))
      Filter.atTop (𝓝 (2 * Real.pi)) := by
  have h := tendsto_add_two_of_dite
    (tendsto_minAdjGap_sub (degSeqToLaguerre j) (degSeqToLaguerre_spec j hj))
  simpa [degSeqToLaguerre_apply] using h

/-- Limiting one-based index proportion in degree `m`:
`(j m + 1) / (m + 2) → 1 / 2 + 1 / π` as `m → ∞`. -/
theorem tendsto_optVar_index_add_one_div
    (j : ∀ m : ℕ, Fin ((m + 2) - 1))
    (hj : ∀ m : ℕ, adjGap (m + 2) (j m) = minAdjGap (m + 2)) :
    Filter.Tendsto
      (fun m : ℕ ↦ (((j m : ℕ) + 1 : ℕ) : ℝ) / ((m : ℝ) + 2))
      Filter.atTop (𝓝 (1 / 2 + 1 / Real.pi)) := by
  have h := tendsto_add_two_of_dite
    (tendsto_minAdjGap_index_add_one_div (degSeqToLaguerre j) (degSeqToLaguerre_spec j hj))
  simpa [degSeqToLaguerre_apply, Nat.cast_add, Nat.cast_ofNat] using h

/-- Limiting zero-based index proportion in degree `m`:
`j m / (m + 2) → 1 / 2 + 1 / π` as `m → ∞`. -/
theorem tendsto_optVar_index_div
    (j : ∀ m : ℕ, Fin ((m + 2) - 1))
    (hj : ∀ m : ℕ, adjGap (m + 2) (j m) = minAdjGap (m + 2)) :
    Filter.Tendsto
      (fun m : ℕ ↦ ((j m : ℕ) : ℝ) / ((m : ℝ) + 2))
      Filter.atTop (𝓝 (1 / 2 + 1 / Real.pi)) := by
  have h := tendsto_add_two_of_dite
    (tendsto_minAdjGap_index_div (degSeqToLaguerre j) (degSeqToLaguerre_spec j hj))
  simpa [degSeqToLaguerre_apply, Nat.cast_add, Nat.cast_ofNat] using h

end Papers.arxiv_2608_29143

end
