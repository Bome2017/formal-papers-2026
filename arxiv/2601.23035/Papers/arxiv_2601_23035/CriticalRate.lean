module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen,
   "Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization",
   arXiv:2601.23035, https://arxiv.org/abs/2601.23035. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_23035.AnalyticTools
public import Papers.arxiv_2601_23035.CriticalSchedule

import Papers.arxiv_2601_23035.ParameterTable

/-!
# Critical Decay Rate `O(1 / k^2)` for TRIGA

Formalization of the Stolz–Cesàro energy decay estimate, objective suboptimality rate
`O(1 / k ^ 2)`, discrete velocity rate `O(1 / k)`, and non-vacuity parameter witness for the
critical Tikhonov schedule `ε_k = c / k ^ 2` from
Samir Adly, Vinh Thanh Ho, and Huu Nhan Nguyen,
*Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
(`AHN_12-01-2026.tex`, `arXiv:2601.23035`),
in an arbitrary real Hilbert space `H` without finite-dimensionality restrictions.

## Main declarations

* `Papers.arxiv_2601_23035.triga_critical_energy_isBigO`: Stolz–Cesàro energy decay
  `E_k = O(1 / k ^ 2)`.
* `Papers.arxiv_2601_23035.triga_critical_convergence_rate`: objective suboptimality
  `f(x_k) - min f = O(1 / k ^ 2)` and discrete velocity `x_k - x_{k-1} = O(1 / k)`.
* `Papers.arxiv_2601_23035.exists_critical_rate_params_of_mul_lt_one`: non-vacuity witness
  showing admissible parameters `(a, b, q, lam, c)` exist for all `0 < δ`, `0 < s`, `0 ≤ L`, and
  `L * s < 1`.

## Source correspondence

Anchored to `AHN_12-01-2026.tex` (`arXiv:2601.23035`),
Subsection 3.2 (lines 1072–1128):
* : `triga_critical_energy_isBigO`,
  `triga_critical_convergence_rate`.
* Parameter selection non-vacuity: `exists_critical_rate_params_of_mul_lt_one`.

## Formalization Notes

None (note that `L * s < 1` is encoded inside `TrigaK1.cond_iv`).
-/

public section

namespace Papers.arxiv_2601_23035

noncomputable section

open Filter Finset Set Topology
open scoped BigOperators

/-! ### Stolz–Cesàro energy rate and Theorem `theorem:conv_rate_grad_algo_k^2` -/

section ConvergenceRate

private lemma triga_div_sq_stolz_ratio_tendsto {s c δ a b q lam : ℝ} {N : ℕ}
    (hs : 0 < s) (hc : 0 < c) (hδ : 0 < δ) (hlam_lt : lam < δ)
    (hα : 1 < (δ - lam) * Real.sqrt (s * c)) (hN : 2 ≤ N)
    (hpos : ∀ j ≥ N - 1, s * (c / (j : ℝ) ^ 2) < 1 ∧
      δ * Real.sqrt (s * (c / (j : ℝ) ^ 2)) < 1) :
    (∃ M : ℕ, ∀ k ≥ M,
      trigaGamma s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) N (k + 1) / ((k : ℝ) + 1) ^ 2 <
        trigaGamma s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) N (k + 1 + 1) /
          ((k + 1 : ℕ) + 1 : ℝ) ^ 2) ∧
      Tendsto (fun k ↦
        (∑ j ∈ Finset.Icc N (k + 1),
            trigaGamma s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) N j *
              trigaTheta s a b q δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) j -
          ∑ j ∈ Finset.Icc N k,
            trigaGamma s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) N j *
              trigaTheta s a b q δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) j) /
        (trigaGamma s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) N (k + 1 + 1) /
            ((k + 1 : ℕ) + 1 : ℝ) ^ 2 -
          trigaGamma s δ lam (fun j : ℕ ↦ c / (j : ℝ) ^ 2) N (k + 1) / ((k : ℝ) + 1) ^ 2))
        atTop
        (𝓝 ((4 * (a + b) * lam * Real.sqrt (s * c) + 2 * (1 + q) * s * c) /
          ((δ - lam) * Real.sqrt (s * c) - 1))) := by
  let ε : ℕ → ℝ := fun j ↦ c / (j : ℝ) ^ 2
  let aSeq : ℕ → ℝ := fun k ↦
    ∑ j ∈ Finset.Icc N k, trigaGamma s δ lam ε N j * trigaTheta s a b q δ lam ε j
  let bSeq : ℕ → ℝ := fun k ↦ trigaGamma s δ lam ε N (k + 1) / ((k : ℝ) + 1) ^ 2
  let numSeq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 3 * trigaTheta s a b q δ lam ε (k + 1)
  let denSeq : ℕ → ℝ := fun k ↦
    ((k : ℝ) + 1) ^ 3 *
      ((1 + trigaMu s δ lam ε (k + 2)) / ((k : ℝ) + 2) ^ 2 - 1 / ((k : ℝ) + 1) ^ 2)
  let lNum : ℝ := 4 * (a + b) * lam * Real.sqrt (s * c) + 2 * (1 + q) * s * c
  let lDen : ℝ := (δ - lam) * Real.sqrt (s * c) - 1
  have hlDen_pos : 0 < lDen := sub_pos.mpr hα
  have hε : IsTikhonovSchedule ε := isTikhonovSchedule_div_sq hc
  have hγ_pos : ∀ k : ℕ, 0 < trigaGamma s δ lam ε N k :=
    trigaGamma_pos hε hN hs hδ hlam_lt fun j hj ↦ (hpos j hj).2
  have hsqrt_lim : Tendsto (fun k : ℕ ↦ Real.sqrt (s * ε (k + 1))) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sqrt_mul_div_sq hs.le hc.le)
  have hden_lim1 : Tendsto (fun k : ℕ ↦ 1 - δ * Real.sqrt (s * ε (k + 1))) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hsqrt_lim.const_mul δ)
  have hden_lim2 : Tendsto (fun k : ℕ ↦ 1 - s * ε (k + 1)) atTop (𝓝 1) := by
    have hmul : Tendsto (fun k : ℕ ↦ s * ε (k + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_div_sq (c := c))).const_mul s
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
  have hden_seq_lim : Tendsto denSeq atTop (𝓝 lDen) := by
    have hbase :
        Tendsto (fun k : ℕ ↦
          -(((k : ℝ) + 1) / ((k : ℝ) + 2)) +
            (δ / (1 - δ * Real.sqrt (s * ε (k + 1))) - lam) * Real.sqrt (s * c) *
              (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2)
          atTop (𝓝 (-1 + (δ / 1 - lam) * Real.sqrt (s * c) * 1 ^ 2)) := by
      have hdiv := (tendsto_const_nhds (x := δ)).div hden_lim1 one_ne_zero
      have hsub := hdiv.sub (tendsto_const_nhds (x := lam))
      exact tendsto_succ_div_add_two.neg.add
        ((hsub.mul_const (Real.sqrt (s * c))).mul (tendsto_succ_div_add_two.pow 2))
    have hlim_eq : (-1 + (δ / 1 - lam) * Real.sqrt (s * c) * 1 ^ 2 : ℝ) = lDen := by
      dsimp only [lDen]
      ring
    rw [hlim_eq] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hε1 : 0 ≤ ε (k + 1) := by positivity
    have hε2 : 0 < ε (k + 2) := div_pos hc (by positivity)
    dsimp only [denSeq]
    rw [show k + 2 = (k + 1) + 1 from rfl, one_add_trigaMu_succ s δ lam hε1 hε2,
      sqrt_div_sq_ratio_rev hc (by omega), sqrt_mul_div_sq hs.le hc.le (by omega)]
    push_cast
    field_simp [hk1_pos.ne', hk2_pos.ne']
    ring
  have hnum_seq_lim : Tendsto numSeq atTop (𝓝 lNum) := by
    have h2_lim :
        Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) atTop (𝓝 2) := by
      have hbase :
          Tendsto (fun k : ℕ ↦ (2 + (1 : ℝ) / (k : ℝ)) / (1 + (1 : ℝ) / (k : ℝ)))
            atTop (𝓝 2) := by
        have hnum := (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_natCast
        have hden := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_natCast
        have h : Tendsto (fun k : ℕ ↦ (2 + (1 : ℝ) / (k : ℝ)) / (1 + (1 : ℝ) / (k : ℝ)))
            atTop (𝓝 ((2 + (0 : ℝ)) / (1 + 0))) :=
          (hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)).congr fun _ ↦ rfl
        simpa only [add_zero, div_one] using h
      refine hbase.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
      field_simp [hk_ne]
    have hquad_lim :
        Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2)
          atTop (𝓝 2) := by
      have hbase :
          Tendsto (fun k : ℕ ↦
            (1 + (1 : ℝ) / (k : ℝ)) * (2 + 3 * ((1 : ℝ) / (k : ℝ))) /
              (1 + 2 * ((1 : ℝ) / (k : ℝ))) ^ 2) atTop (𝓝 2) := by
        have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_natCast).mul
          ((tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_one_div_natCast.const_mul 3))
        have hden := ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_natCast.const_mul 2)).pow 2
        have h : Tendsto (fun k : ℕ ↦
            (1 + (1 : ℝ) / (k : ℝ)) * (2 + 3 * ((1 : ℝ) / (k : ℝ))) /
              (1 + 2 * ((1 : ℝ) / (k : ℝ))) ^ 2)
            atTop (𝓝 (((1 : ℝ) + 0) * (2 + 3 * 0) / (1 + 2 * 0) ^ 2)) :=
          (hnum.div hden (by norm_num : (1 + 2 * (0 : ℝ)) ^ 2 ≠ 0)).congr fun _ ↦ rfl
        simpa only [mul_zero, add_zero, one_mul, one_pow, div_one] using h
      refine hbase.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
      field_simp [hk_ne]
    have hterm1 :
        Tendsto (fun k : ℕ ↦
          (a + b) * lam * Real.sqrt (s * c) * (((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2))
          atTop (𝓝 (4 * (a + b) * lam * Real.sqrt (s * c))) := by
      have h := (h2_lim.pow 2).const_mul ((a + b) * lam * Real.sqrt (s * c))
      simpa only [show (a + b) * lam * Real.sqrt (s * c) * 2 ^ 2 =
        4 * (a + b) * lam * Real.sqrt (s * c) by ring] using h
    have hterm2 :
        Tendsto (fun k : ℕ ↦
          (1 + q) * s * c * (((k : ℝ) + 1) * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) /
            ((1 - δ * Real.sqrt (s * ε (k + 1))) * (1 - s * ε (k + 1))) *
            (1 + trigaMu s δ lam ε (k + 2)))
          atTop (𝓝 (2 * (1 + q) * s * c)) := by
      have hdiv :
          Tendsto (fun k : ℕ ↦
            (1 + q) * s * c * (((k : ℝ) + 1) * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) /
              ((1 - δ * Real.sqrt (s * ε (k + 1))) * (1 - s * ε (k + 1))))
            atTop (𝓝 ((1 + q) * s * c * 2 / (1 * 1))) :=
        ((hquad_lim.const_mul ((1 + q) * s * c)).div (hden_lim1.mul hden_lim2)
          (by norm_num : (1 : ℝ) * 1 ≠ 0)).congr fun _ ↦ rfl
      have h :
          Tendsto (fun k : ℕ ↦
            (1 + q) * s * c * (((k : ℝ) + 1) * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) /
              ((1 - δ * Real.sqrt (s * ε (k + 1))) * (1 - s * ε (k + 1))) *
              (1 + trigaMu s δ lam ε (k + 2)))
            atTop (𝓝 (((1 + q) * s * c * 2 / (1 * 1)) * 1)) :=
        (hdiv.mul (tendsto_one_add_trigaMu_succ_div_sq (δ := δ) (lam := lam) hs.le hc)).congr
          fun _ ↦ rfl
      rw [mul_one, mul_one, div_one, show (1 + q) * s * c * 2 = 2 * (1 + q) * s * c by ring] at h
      exact h
    have hcomb := hterm1.add hterm2
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hsqrt_k1 : Real.sqrt (s * ε (k + 1)) = Real.sqrt (s * c) / ((k : ℝ) + 1) := by
      rw [sqrt_mul_div_sq hs.le hc.le (by omega), Nat.cast_succ]
    have he1 :
        (ε (k + 1) - ε k) ^ 2 / (ε k) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1) ^ 4 := by
      dsimp only [ε]
      push_cast
      field_simp [hc.ne', hk_pos.ne', hk1_pos.ne']
      ring
    have he2 :
        -(ε (k + 2) - ε (k + 1)) =
          c * (2 * (k : ℝ) + 3) / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ^ 2) := by
      dsimp only [ε]
      push_cast
      field_simp [hk1_pos.ne', hk2_pos.ne']
      ring
    have hnum_eq :
        numSeq k =
          (a + b) * lam * Real.sqrt (s * c) * ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 +
            (1 + q) * s * c * (((k : ℝ) + 1) * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) /
              ((1 - δ * Real.sqrt (s * ε (k + 1))) * (1 - s * ε (k + 1))) *
              (1 + trigaMu s δ lam ε (k + 2)) := by
      dsimp only [numSeq]
      rw [trigaTheta_def, Nat.add_sub_cancel, show k + 1 + 1 = k + 2 from rfl, he1, mul_sub]
      have hsub1 :
          ((k : ℝ) + 1) ^ 3 *
              ((a + b) * lam * Real.sqrt (s * ε (k + 1)) *
                ((2 * (k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1) ^ 4)) =
            (a + b) * lam * Real.sqrt (s * c) * ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) ^ 2 := by
        rw [hsqrt_k1]
        field_simp [hk1_pos.ne']
      have hsub2 :
          -((k : ℝ) + 1) ^ 3 *
              ((1 + q) * s * (ε (k + 2) - ε (k + 1)) /
                ((1 - δ * Real.sqrt (s * ε (k + 1))) * (1 - s * ε (k + 1))) *
                (1 + trigaMu s δ lam ε (k + 2))) =
            (1 + q) * s * c * (((k : ℝ) + 1) * (2 * (k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) /
              ((1 - δ * Real.sqrt (s * ε (k + 1))) * (1 - s * ε (k + 1))) *
              (1 + trigaMu s δ lam ε (k + 2)) := by
        have hid :
            -((k : ℝ) + 1) ^ 3 * ((1 + q) * s * (ε (k + 2) - ε (k + 1))) =
              (1 + q) * s * (((k : ℝ) + 1) ^ 3 * (-(ε (k + 2) - ε (k + 1)))) := by ring
        calc -((k : ℝ) + 1) ^ 3 *
                ((1 + q) * s * (ε (k + 2) - ε (k + 1)) /
                  ((1 - δ * Real.sqrt (s * ε (k + 1))) * (1 - s * ε (k + 1))) *
                  (1 + trigaMu s δ lam ε (k + 2)))
            = (-((k : ℝ) + 1) ^ 3 * ((1 + q) * s * (ε (k + 2) - ε (k + 1)))) /
                ((1 - δ * Real.sqrt (s * ε (k + 1))) * (1 - s * ε (k + 1))) *
                (1 + trigaMu s δ lam ε (k + 2)) := by ring
          _ = ((1 + q) * s * (((k : ℝ) + 1) ^ 3 * (-(ε (k + 2) - ε (k + 1))))) /
                ((1 - δ * Real.sqrt (s * ε (k + 1))) * (1 - s * ε (k + 1))) *
                (1 + trigaMu s δ lam ε (k + 2)) := by rw [hid]
          _ = _ := by rw [he2]; field_simp [hk1_pos.ne', hk2_pos.ne']
      linarith
    exact hnum_eq.symm
  have hev_den_pos : ∀ᶠ k in atTop, 0 < denSeq k :=
    hden_seq_lim.eventually (lt_mem_nhds hlDen_pos)
  obtain ⟨M, hM_all⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and hev_den_pos)
  have hMN : N ≤ M := (hM_all M le_rfl).1
  have hdiff_b : ∀ k ≥ N,
      bSeq (k + 1) - bSeq k = trigaGamma s δ lam ε N (k + 1) / ((k : ℝ) + 1) ^ 3 * denSeq k := by
    intro k hk
    dsimp only [bSeq, denSeq]
    rw [show (k + 1 + 1 : ℕ) = k + 2 from rfl, trigaGamma_succ s δ lam ε (by omega)]
    push_cast
    field_simp [(by positivity : ((k : ℝ) + 1) ^ 3 ≠ 0)]
    ring
  refine ⟨⟨M, fun k hk ↦ ?_⟩, ?_⟩
  · have hpos_diff : 0 < bSeq (k + 1) - bSeq k := by
      rw [hdiff_b k (hMN.trans hk)]
      exact mul_pos (div_pos (hγ_pos (k + 1)) (by positivity)) (hM_all k hk).2
    change bSeq k < bSeq (k + 1)
    linarith
  · have hq_lim := hnum_seq_lim.div hden_seq_lim hlDen_pos.ne'
    refine hq_lim.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have ha_diff : aSeq (k + 1) - aSeq k =
        trigaGamma s δ lam ε N (k + 1) * trigaTheta s a b q δ lam ε (k + 1) := by
      dsimp only [aSeq]
      rw [Finset.sum_Icc_succ_top (by omega)]
      ring
    change numSeq k / denSeq k = (aSeq (k + 1) - aSeq k) / (bSeq (k + 1) - bSeq k)
    rw [ha_diff, hdiff_b k hk]
    dsimp only [numSeq]
    have hγne : trigaGamma s δ lam ε N (k + 1) ≠ 0 := (hγ_pos (k + 1)).ne'
    have hk1_ne : ((k : ℝ) + 1) ^ 3 ≠ 0 := by positivity
    field_simp [hγne, hk1_ne]

private lemma triga_energy_succ_le_const_div_sq
    {Ek1 γN EN C₁ L₀ xNorm γk1 aSeqk k1 : ℝ}
    (hγN : 0 ≤ γN) (hEN : 0 ≤ EN) (hC₁ : 0 < C₁) (hk1 : 0 < k1)
    (hγk1 : 0 < γk1) (hγ_lt : C₁ * k1 ^ 2 < γk1)
    (hxNorm : 0 ≤ xNorm) (hratio : aSeqk / (γk1 / k1 ^ 2) ≤ L₀ + 1)
    (hlyap : Ek1 ≤ γN / γk1 * EN + 1 / (2 * γk1) * aSeqk * xNorm) :
    Ek1 ≤ (γN * EN / C₁ + 1 / 2 * (L₀ + 1) * xNorm) * (1 / k1 ^ 2) := by
  have hk1_sq : 0 < k1 ^ 2 := sq_pos_of_pos hk1
  have hC₁_sq : 0 < C₁ * k1 ^ 2 := mul_pos hC₁ hk1_sq
  have hterm1 : γN / γk1 * EN ≤ (γN * EN / C₁) * (1 / k1 ^ 2) := by
    have hdiv := div_le_div_of_nonneg_left (mul_nonneg hγN hEN) hC₁_sq hγ_lt.le
    refine hdiv.trans_eq' ?_ |>.trans_eq ?_
    · ring
    · field_simp [hC₁.ne', hk1_sq.ne']
  have hterm2 :
      1 / (2 * γk1) * aSeqk * xNorm ≤ (1 / 2 * (L₀ + 1) * xNorm) * (1 / k1 ^ 2) := by
    have hid :
        1 / (2 * γk1) * aSeqk * xNorm =
          (1 / 2 * (aSeqk / (γk1 / k1 ^ 2)) * xNorm) * (1 / k1 ^ 2) := by
      field_simp [hγk1.ne', hk1_sq.ne']
    have hmul : 1 / 2 * (aSeqk / (γk1 / k1 ^ 2)) ≤ 1 / 2 * (L₀ + 1) :=
      mul_le_mul_of_nonneg_left hratio (by norm_num)
    rw [hid]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul hxNorm) (by positivity)
  linarith

private lemma triga_energy_isBigO_of_est
    {E γ aSeq : ℕ → ℝ} {N M : ℕ} {C₁ L₀ xNorm : ℝ}
    (hMN : N ≤ M) (hC₁ : 0 < C₁) (hxNorm : 0 ≤ xNorm)
    (hγN : 0 ≤ γ N) (hEN : 0 ≤ E N) (hE_nn : ∀ k ≥ N, 0 ≤ E k)
    (hγ_pos : ∀ k ≥ N, 0 < γ k) (hγ_lt : ∀ k ≥ N, C₁ * (k : ℝ) ^ 2 < γ k)
    (hratio : ∀ k ≥ M, aSeq k / (γ (k + 1) / ((k : ℝ) + 1) ^ 2) ≤ L₀ + 1)
    (hlyap : ∀ k ≥ N,
      E (k + 1) ≤ γ N / γ (k + 1) * E N + 1 / (2 * γ (k + 1)) * aSeq k * xNorm) :
    E =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2 := by
  refine Asymptotics.isBigO_iff.mpr ⟨γ N * E N / C₁ + 1 / 2 * (L₀ + 1) * xNorm, ?_⟩
  filter_upwards [eventually_ge_atTop (max M N + 1)] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hkM : M ≤ k := by omega
  have hkN : N ≤ k := hMN.trans hkM
  have hγk1 := hγ_lt (k + 1) (by omega)
  rw [Nat.cast_succ] at hγk1
  have hbound := triga_energy_succ_le_const_div_sq
    hγN hEN hC₁ (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    (hγ_pos (k + 1) (by omega)) hγk1 hxNorm (hratio k hkM) (hlyap k hkN)
  rw [Real.norm_of_nonneg (hE_nn (k + 1) (by omega)),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2), Nat.cast_succ]
  exact hbound

private lemma triga_critical_energy_isBigO_of_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L c s δ a b q lam : ℝ} {f : H → ℝ} {g : H → H} {x : ℕ → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hs : 0 < s) (hc : 0 < c) (hK1 : TrigaK1 δ s L a b q lam)
    (hα_gt : 1 < (δ - lam) * Real.sqrt (s * c))
    (N : ℕ) (hN2 : 2 ≤ N)
    (hN_pred : ∀ k ≥ N - 1, s * (c / (k : ℝ) ^ 2) < 1 ∧
      δ * Real.sqrt (s * (c / (k : ℝ) ^ 2)) < 1)
    (hN_all : ∀ k ≥ N,
      0 < trigaGamma s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) N k ∧
      0 < trigaAlpha s q δ (fun n : ℕ ↦ c / (n : ℝ) ^ 2) k ∧
      0 < trigaBeta s q δ (fun n : ℕ ↦ c / (n : ℝ) ^ 2) k ∧
      trigaStdEnergy f (fun n : ℕ ↦ c / (n : ℝ) ^ 2) s q δ lam x (k + 1) -
          trigaStdEnergy f (fun n : ℕ ↦ c / (n : ℝ) ^ 2) s q δ lam x k +
          trigaMu s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) (k + 1) *
            trigaStdEnergy f (fun n : ℕ ↦ c / (n : ℝ) ^ 2) s q δ lam x (k + 1) ≤
        trigaTheta s a b q δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) k / 2 *
          ‖minNormMinimizer f‖ ^ 2 ∧
      trigaStdEnergy f (fun n : ℕ ↦ c / (n : ℝ) ^ 2) s q δ lam x (k + 1) ≤
        trigaGamma s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) N N /
            trigaGamma s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) N (k + 1) *
            trigaStdEnergy f (fun n : ℕ ↦ c / (n : ℝ) ^ 2) s q δ lam x N +
          1 / (2 * trigaGamma s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) N (k + 1)) *
            (∑ j ∈ Finset.Icc N k,
              trigaGamma s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) N j *
                trigaTheta s a b q δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) j) *
            ‖minNormMinimizer f‖ ^ 2) :
    (fun k : ℕ ↦ trigaStdEnergy f (fun n : ℕ ↦ c / (n : ℝ) ^ 2) s q δ lam x k) =O[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ) ^ 2 := by
  have hε : IsTikhonovSchedule (fun n : ℕ ↦ c / (n : ℝ) ^ 2) := isTikhonovSchedule_div_sq hc
  obtain ⟨hC₁_pos, -, hγ_sq_lt, hγ_top⟩ := trigaGamma_div_sq_lower_bound hs hc hK1.delta_pos
    hK1.lam_lt_delta hα_gt hN2 fun j hj ↦ (hN_pred j hj).2
  obtain ⟨hb_mono, hab_lim⟩ :=
    triga_div_sq_stolz_ratio_tendsto hs hc hK1.delta_pos hK1.lam_lt_delta hα_gt hN2 hN_pred
  have hstolz := tendsto_div_stolz_cesaro_eventually
    (a := fun k : ℕ ↦ ∑ j ∈ Finset.Icc N k,
      trigaGamma s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) N j *
        trigaTheta s a b q δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) j)
    (b := fun k : ℕ ↦
      trigaGamma s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) N (k + 1) / ((k : ℝ) + 1) ^ 2)
    hb_mono hγ_top hab_lim
  let L₀ : ℝ :=
    (4 * (a + b) * lam * Real.sqrt (s * c) + 2 * (1 + q) * s * c) /
      ((δ - lam) * Real.sqrt (s * c) - 1)
  have hev_ratio : ∀ᶠ k in atTop,
      (∑ j ∈ Finset.Icc N k, trigaGamma s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) N j *
          trigaTheta s a b q δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) j) /
        (trigaGamma s δ lam (fun n : ℕ ↦ c / (n : ℝ) ^ 2) N (k + 1) / ((k : ℝ) + 1) ^ 2) ≤
        L₀ + 1 :=
    (hstolz.eventually (gt_mem_nhds (lt_add_one L₀))).mono fun _ h ↦ h.le
  obtain ⟨M, hM_all⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and hev_ratio)
  have hMN : N ≤ M := (hM_all M le_rfl).1
  have hE_nonneg : ∀ k ≥ N,
      0 ≤ trigaStdEnergy f (fun n : ℕ ↦ c / (n : ℝ) ^ 2) s q δ lam x k := fun k hk ↦ by
    rw [trigaStdEnergy_def]
    exact trigaEnergy_nonneg hf_conv hf_lip.continuous (hN_all k hk).2.1.le
      (hN_all k hk).2.2.1.le (hε.pos (by omega))
  exact triga_energy_isBigO_of_est (L₀ := L₀) hMN hC₁_pos (sq_nonneg _)
    (hN_all N le_rfl).1.le (hE_nonneg N le_rfl) hE_nonneg
    (fun k hk ↦ (hN_all k hk).1) hγ_sq_lt (fun k hk ↦ (hM_all k hk).2)
    (fun k hk ↦ (hN_all k hk).2.2.2.2)

/-- Under the critical schedule `ε_k = c / k ^ 2`, the standard TRIGA Lyapunov energy satisfies
`trigaStdEnergy ... =O[atTop] (fun k ↦ 1 / k ^ 2)`. -/
theorem triga_critical_energy_isBigO {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L c s δ a b q lam : ℝ} {f : H → ℝ} {g : H → H} {x y : ℕ → H}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hs : 0 < s) (hc : 0 < c)
    (hK1 : TrigaK1 δ s L a b q lam)
    (hc_bound : 1 / Real.sqrt (s * c) < min ((2 + q) / (1 + q) * lam - δ)
      (min (1 / (1 + q) * (δ - (1 + a * (1 - q)) * lam / a)) (δ - lam)))
    (htriga : IsTrigaSeq g (fun k : ℕ ↦ c / (k : ℝ) ^ 2) δ s x y) :
    (fun k : ℕ ↦ trigaStdEnergy f (fun n : ℕ ↦ c / (n : ℝ) ^ 2) s q δ lam x k) =O[atTop]
      fun k : ℕ ↦ 1 / (k : ℝ) ^ 2 := by
  have hε : IsTikhonovSchedule (fun n : ℕ ↦ c / (n : ℝ) ^ 2) := isTikhonovSchedule_div_sq hc
  obtain ⟨k₀, -, hK0⟩ := exists_trigaK0_div_sq hs hc hf_lip.nonneg hK1 hc_bound
  obtain ⟨N, hN_ge, hN_pred, hN_all⟩ :=
    exists_triga_lyapunov_bound hf_conv hf_lip hne hε hs htriga hK0
  have hN2 : 2 ≤ N := (le_max_right k₀ 2).trans hN_ge
  have hα_gt : 1 < (δ - lam) * Real.sqrt (s * c) := by
    have hc3 : 1 / Real.sqrt (s * c) < δ - lam :=
      lt_of_lt_of_le hc_bound ((min_le_right _ _).trans (min_le_right _ _))
    have hsqrt_pos : 0 < Real.sqrt (s * c) := Real.sqrt_pos.mpr (mul_pos hs hc)
    have hmul := mul_lt_mul_of_pos_right hc3 hsqrt_pos
    rwa [one_div_mul_cancel hsqrt_pos.ne'] at hmul
  exact triga_critical_energy_isBigO_of_bound hf_conv hf_lip hs hc hK1 hα_gt N hN2
    hN_pred hN_all

/-- **Critical-rate convergence theorem**:
for `ε_k = c / k ^ 2` satisfying `TrigaK1` and the critical lower threshold on `√(s * c)`,
any `TRIGA` trajectory generated by an `L`-smooth convex objective `f` with nonempty minimizer set
in a real Hilbert space satisfies `f(x_k) - min f = O(1 / k ^ 2)` and `x_k - x_{k-1} = O(1 / k)`.
-/
theorem triga_critical_convergence_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L c s δ a b q lam : ℝ} {f : H → ℝ} {g : H → H}
    {x y : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : TauCeti.HasLipschitzGrad L f g)
    (hne : (minimizerSet f).Nonempty) (hs : 0 < s) (hc : 0 < c)
    (hK1 : TrigaK1 δ s L a b q lam)
    (hc_bound : 1 / Real.sqrt (s * c) < min ((2 + q) / (1 + q) * lam - δ)
      (min (1 / (1 + q) * (δ - (1 + a * (1 - q)) * lam / a)) (δ - lam)))
    (htriga : IsTrigaSeq g (fun k : ℕ ↦ c / (k : ℝ) ^ 2) δ s x y) :
    ((fun k : ℕ ↦ f (x k) - f (minNormMinimizer f)) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) ∧
    ((fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] fun k : ℕ ↦ 1 / (k : ℝ)) := by
  let ε : ℕ → ℝ := fun k ↦ c / (k : ℝ) ^ 2
  have hε : IsTikhonovSchedule ε := isTikhonovSchedule_div_sq hc
  have hE := triga_critical_energy_isBigO hf_conv hf_lip hne hs hc hK1 hc_bound htriga
  obtain ⟨CE, hCE⟩ := Asymptotics.isBigO_iff.mp hE
  have hev_s : ∀ᶠ k in atTop, s * ε k < 1 := by
    have hlim : Tendsto (fun k : ℕ ↦ s * ε k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_div_sq (c := c)).const_mul s
    exact hlim.eventually (gt_mem_nhds zero_lt_one)
  have hev_d : ∀ᶠ k in atTop, δ * Real.sqrt (s * ε k) < 1 / 2 := by
    have hlim : Tendsto (fun k : ℕ ↦ δ * Real.sqrt (s * ε k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_sqrt_mul_div_sq hs.le hc.le).const_mul δ
    exact hlim.eventually (gt_mem_nhds (by norm_num))
  have hδ : 0 < δ := hK1.delta_pos
  have hq : 0 < q := hK1.q_pos
  have hE_bound : ∀ᶠ k in atTop,
      0 ≤ trigaStdEnergy f ε s q δ lam x k ∧
        trigaStdEnergy f ε s q δ lam x k ≤ max CE 0 * (1 / (k : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1, hCE, hev_s, hev_d] with k hk1 hkCE hsk hdk
    have hdk1 : δ * Real.sqrt (s * ε k) < 1 := by linarith
    have hEnn : 0 ≤ trigaStdEnergy f ε s q δ lam x k := by
      rw [trigaStdEnergy_def]
      exact trigaEnergy_nonneg hf_conv hf_lip.continuous
        (trigaAlpha_pos hs hq hsk hdk1).le (trigaBeta_pos hq hdk1).le (hε.pos hk1)
    rw [Real.norm_of_nonneg hEnn, Real.norm_of_nonneg (by positivity)] at hkCE
    exact ⟨hEnn, hkCE.trans (mul_le_mul_of_nonneg_right (le_max_left CE 0) (by positivity))⟩
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨max CE 0 / s + c / 2 * ‖minNormMinimizer f‖ ^ 2, ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨Real.sqrt (4 / q * max CE 0), ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 1, hE_bound, hev_s, hev_d] with k hk1 ⟨hEnn, hE_le⟩
      hsk hdk
    have hdk1 : δ * Real.sqrt (s * ε k) < 1 := by linarith
    have hsub := trigaStdEnergy_suboptimality_le (x := x) (lam := lam) hf_conv hf_lip.continuous
      hs hq (hε.pos hk1) hsk hdk1
    have hα_gt := s_lt_trigaAlpha hs hq hδ (hε.pos hk1) hsk hdk1
    have hdiv_le : trigaStdEnergy f ε s q δ lam x k / trigaAlpha s q δ ε k ≤
        max CE 0 / s * (1 / (k : ℝ) ^ 2) := by
      calc trigaStdEnergy f ε s q δ lam x k / trigaAlpha s q δ ε k
          ≤ trigaStdEnergy f ε s q δ lam x k / s := div_le_div_of_nonneg_left hEnn hs hα_gt.le
        _ ≤ (max CE 0 * (1 / (k : ℝ) ^ 2)) / s := div_le_div_of_nonneg_right hE_le hs.le
        _ = max CE 0 / s * (1 / (k : ℝ) ^ 2) := by ring
    have hf_nn : 0 ≤ f (x k) - f (minNormMinimizer f) :=
      sub_nonneg.mpr (minNormMinimizer_apply_le hf_conv hf_lip.continuous hne (x k))
    rw [Real.norm_of_nonneg hf_nn, Real.norm_of_nonneg (by positivity)]
    have hεk_eq : ε k / 2 * ‖minNormMinimizer f‖ ^ 2 =
        (c / 2 * ‖minNormMinimizer f‖ ^ 2) * (1 / (k : ℝ) ^ 2) := by
      dsimp only [ε]
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 1, hE_bound, hev_s, hev_d] with k hk1 ⟨hEnn, hE_le⟩
      hsk hdk
    have hdk1 : δ * Real.sqrt (s * ε k) < 1 := by linarith
    have hvel := trigaStdEnergy_velocity_sq_le (x := x) (lam := lam) hf_conv hf_lip.continuous
      hs hq (hε.pos hk1) hsk hdk1
    have hβ_ge : q / 2 ≤ trigaBeta s q δ ε k := by
      rw [trigaBeta_def]
      nlinarith
    have hvel_le : ‖x k - x (k - 1)‖ ^ 2 ≤ (4 / q * max CE 0) * (1 / (k : ℝ) ^ 2) := by
      calc ‖x k - x (k - 1)‖ ^ 2
          ≤ 2 * trigaStdEnergy f ε s q δ lam x k / trigaBeta s q δ ε k := hvel
        _ ≤ 2 * trigaStdEnergy f ε s q δ lam x k / (q / 2) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hβ_ge
        _ ≤ 2 * (max CE 0 * (1 / (k : ℝ) ^ 2)) / (q / 2) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (4 / q * max CE 0) * (1 / (k : ℝ) ^ 2) := by ring
    have hC_nn : 0 ≤ 4 / q * max CE 0 := mul_nonneg (by positivity) (le_max_right CE 0)
    have hrhs_sq :
        (Real.sqrt (4 / q * max CE 0) * (1 / (k : ℝ))) ^ 2 =
          (4 / q * max CE 0) * (1 / (k : ℝ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hC_nn]
      ring
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
    have hk_nn : 0 ≤ Real.sqrt (4 / q * max CE 0) * (1 / (k : ℝ)) := by positivity
    nlinarith [norm_nonneg (x k - x (k - 1)), hrhs_sq]

/-- Existence of admissible critical-rate parameters `(a, b, q, lam, c)` satisfying both
`TrigaK1` and the critical lower threshold on `√(s * c)`, for arbitrary `0 < δ`,
`0 < s`, `0 ≤ L`, and `L * s < 1`. -/
theorem exists_critical_rate_params_of_mul_lt_one {δ s L : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (hL : 0 ≤ L) (hLs : L * s < 1) :
    ∃ a b q lam c : ℝ, 0 < c ∧ TrigaK1 δ s L a b q lam ∧
      1 / Real.sqrt (s * c) < min ((2 + q) / (1 + q) * lam - δ)
        (min (1 / (1 + q) * (δ - (1 + a * (1 - q)) * lam / a)) (δ - lam)) := by
  have h1m : 0 < 1 - L * s := sub_pos.mpr hLs
  have h1p : 0 < 1 + L * s := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hL hs.le)
  let q : ℝ := (1 + L * s) / (1 - L * s)
  have hq : 0 < q := div_pos h1p h1m
  have hLs_q : L * s < q / (q + 1) := by
    have hq_eq : q / (q + 1) = (1 + L * s) / 2 := by
      dsimp only [q]
      field_simp [h1m.ne']
      ring
    rw [hq_eq]
    linarith
  obtain ⟨a, b, lam, hK1⟩ := exists_trigaK1_of_mul_lt_div hδ hq hLs_q
  let M : ℝ :=
    min ((2 + q) / (1 + q) * lam - δ)
      (min (1 / (1 + q) * (δ - (1 + a * (1 - q)) * lam / a)) (δ - lam))
  have hm1 : 0 < (2 + q) / (1 + q) * lam - δ := by
    have hmul := mul_lt_mul_of_pos_left hK1.lower_lt_lam (by positivity : 0 < (2 + q) / (1 + q))
    have hid : (2 + q) / (1 + q) * ((1 + q) / (2 + q) * δ) = δ := by
      field_simp [(by positivity : 1 + q ≠ 0), (by positivity : 2 + q ≠ 0)]
    linarith
  have hm2 : 0 < 1 / (1 + q) * (δ - (1 + a * (1 - q)) * lam / a) := by
    have ha : 0 < a := hK1.a_pos
    have hdiv := div_lt_div_of_pos_right hK1.cond_ii ha
    have hid : ((1 + a * (1 - q)) * lam - a * δ) / a = (1 + a * (1 - q)) * lam / a - δ := by
      field_simp [ha.ne']
    rw [zero_div, hid] at hdiv
    exact mul_pos (by positivity) (by linarith)
  have hm3 : 0 < δ - lam := sub_pos.mpr hK1.lam_lt_delta
  have hM : 0 < M := lt_min hm1 (lt_min hm2 hm3)
  let c : ℝ := 4 / (s * M ^ 2)
  have hc : 0 < c := div_pos (by norm_num) (mul_pos hs (sq_pos_of_pos hM))
  have hsqrt : Real.sqrt (s * c) = 2 / M := by
    have hsq : s * c = (2 / M) ^ 2 := by
      dsimp only [c]
      field_simp [hs.ne', hM.ne']
      norm_num
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hbound : 1 / Real.sqrt (s * c) < M := by
    rw [hsqrt, one_div_div]
    linarith
  exact ⟨a, b, q, lam, c, hc, hK1, hbound⟩

end ConvergenceRate


end

end Papers.arxiv_2601_23035
