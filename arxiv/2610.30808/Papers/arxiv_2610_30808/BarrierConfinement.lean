module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Lv, Chengjin Ni, Manqin Wang, Shenli
   He, "Global Convergence of Detailed Balanced Mass Action Systems", arXiv:2610.30808 (v1),
   https://arxiv.org/abs/2610.30808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30808.NetworkEstimates
public import Papers.arxiv_2610_30808.AffineApproximation

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Barrier Construction, Confinement, and Global Existence for Mass-Action Systems

Construction of finite-minimum affine barrier data, plateau geometry, feasible-direction and
Dini monotonicity criteria, interval confinement, Picard–Lindelöf global existence, logarithmic
confinement for weakly reversible networks, and compact stoichiometric class containers for
detailed balanced systems (Sections 3.1.2, 3.1.5, 3.1.6, and 3.1.8).

## Main declarations

* `Papers.arxiv_2610_30808.feasible_direction_iff_tight`: characterization of feasible
  directions of a finite intersection of closed half-spaces in terms of tight constraints
  (Lemma 3.8).
* `Papers.arxiv_2610_30808.exists_barrier_data`: construction of finite-minimum barrier data
  satisfying (B1)–(B4) for weakly reversible mass-action systems (Proposition 3.6).
* `Papers.arxiv_2610_30808.plateau`, `Papers.arxiv_2610_30808.plateau_geometry`: geometry,
  convexity, compactness, and open-orthant containment of the barrier plateau (Lemma 3.7).
* `Papers.arxiv_2610_30808.finite_min_monotone_of_feasible`: monotonicity of a finite affine
  minimum along differentiable curves whose velocity is feasible in the current superlevel set
  (Lemma 3.9).
* `Papers.arxiv_2610_30808.plateau_confinement`: confinement of finite-interval solutions
  starting on the plateau (Lemma 3.10).
* `Papers.arxiv_2610_30808.exists_global_forward_of_compact_confinement`: Picard–Lindelöf
  extension to global forward solutions from a compact invariant set (Lemma 3.11).
* `Papers.arxiv_2610_30808.weakly_reversible_log_confinement`: existence and uniform
  logarithmic confinement of global forward solutions for weakly reversible systems (Theorem 3.1).
* `Papers.arxiv_2610_30808.forward_solution_sub_mem_stoichSpan`: invariance of the
  stoichiometric compatibility class along forward solutions (Lemma 3.14).
* `Papers.arxiv_2610_30808.exists_compact_class_container`: common compact positive
  stoichiometric container and speed bound for detailed balanced systems (Corollary 3.15).

## Source correspondence

* Section 3.1.5, Proposition 3.6 (`main.tex:208-237`).
* Section 3.1.6, Lemma 3.7, Lemma 3.8, Lemma 3.9, Lemma 3.10, Lemma 3.11, Theorem 3.1
  (`main.tex:239-287`).
* Section 3.1.8, Lemma 3.14, Corollary 3.15 (`main.tex:395-417`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_30808

open Finset Filter Metric Set
open scoped NNReal Topology

public section

/-- Finite affine minimum `F(x) = min_{j : Fin n} (r j · x + c j)` for `n ≥ 1`. -/
@[expose] def affineMin {d n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin d → ℝ)
    (c : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) fun j ↦ dotProduct (r j) x + c j

lemma affineMin_def {d n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin d → ℝ)
    (c : Fin n → ℝ) (x : Fin d → ℝ) :
    affineMin hn r c x =
      Finset.univ.inf' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) fun j ↦ dotProduct (r j) x + c j :=
  rfl

lemma affineMin_le {d n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin d → ℝ)
    (c : Fin n → ℝ) (x : Fin d → ℝ) (j : Fin n) :
    affineMin hn r c x ≤ dotProduct (r j) x + c j :=
  Finset.inf'_le (fun k ↦ dotProduct (r k) x + c k) (Finset.mem_univ j)

lemma le_affineMin_iff {d n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin d → ℝ)
    (c : Fin n → ℝ) (x : Fin d → ℝ) (m : ℝ) :
    m ≤ affineMin hn r c x ↔ ∀ j : Fin n, m ≤ dotProduct (r j) x + c j := by
  rw [affineMin_def, Finset.le_inf'_iff]
  exact ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

lemma exists_active_of_affineMin {d n : ℕ} (hn : 1 ≤ n) (r : Fin n → Fin d → ℝ)
    (c : Fin n → ℝ) (x : Fin d → ℝ) :
    ∃ j : Fin n, dotProduct (r j) x + c j = affineMin hn r c x := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) fun k ↦ dotProduct (r k) x + c k
  exact ⟨j, hj.symm⟩

/-- Feasible directions under finite affine constraints (Lemma 3.8): for `z` satisfying
`r j · z + c j ≥ m` for all `j ∈ J`, a short forward segment `z + s • v` (`0 ≤ s ≤ δ`) stays in
the superlevel set if and only if `r j · v ≥ 0` for every tight constraint `j ∈ J` with
`r j · z + c j = m`. -/
theorem feasible_direction_iff_tight {d : ℕ} {J : Type*} (S : Finset J)
    (r : J → Fin d → ℝ) (c : J → ℝ) (m : ℝ) (z v : Fin d → ℝ)
    (hz : ∀ j ∈ S, m ≤ dotProduct (r j) z + c j) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ δ →
      ∀ j ∈ S, m ≤ dotProduct (r j) (z + s • v) + c j) ↔
    ∀ j ∈ S, dotProduct (r j) z + c j = m → 0 ≤ dotProduct (r j) v := by
  constructor
  · rintro ⟨δ, hδ, hseg⟩ j hjS htight
    have h1 := hseg δ hδ.le le_rfl j hjS
    have hlin : dotProduct (r j) (z + δ • v) + c j =
        (dotProduct (r j) z + c j) + δ * dotProduct (r j) v := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [hlin, htight] at h1
    nlinarith
  · intro hpos
    by_cases hne : (S.filter fun j ↦ m < dotProduct (r j) z + c j).Nonempty
    · let T := S.filter fun j ↦ m < dotProduct (r j) z + c j
      let δj : J → ℝ := fun j ↦ (dotProduct (r j) z + c j - m) / (|dotProduct (r j) v| + 1)
      let δ := min 1 ((T.image δj).min' (hne.image δj))
      have hδ : 0 < δ := by
        refine lt_min zero_lt_one ?_
        rw [Finset.lt_min'_iff]
        intro y hy
        obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.1 hy
        have hlt := (Finset.mem_filter.1 hjT).2
        have hden : 0 < |dotProduct (r j) v| + 1 := by positivity
        exact div_pos (sub_pos.2 hlt) hden
      refine ⟨δ, hδ, fun s hs0 hsδ j hjS ↦ ?_⟩
      have hlin : dotProduct (r j) (z + s • v) + c j - m =
          (dotProduct (r j) z + c j - m) + s * dotProduct (r j) v := by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      rcases eq_or_lt_of_le (hz j hjS) with heq | hlt
      · have hv0 : 0 ≤ dotProduct (r j) v := hpos j hjS heq.symm
        have hsum : 0 ≤ (dotProduct (r j) z + c j - m) + s * dotProduct (r j) v := by
          nlinarith
        linarith [hlin]
      · have hjT : j ∈ T := Finset.mem_filter.2 ⟨hjS, hlt⟩
        have hδ_le : δ ≤ δj j := le_trans (min_le_right _ _)
          (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hjT))
        have hs_le : s ≤ δj j := le_trans hsδ hδ_le
        have hden : 0 < |dotProduct (r j) v| + 1 := by positivity
        have hmul : s * (|dotProduct (r j) v| + 1) ≤ dotProduct (r j) z + c j - m :=
          (le_div_iff₀ hden).1 hs_le
        have habs : -s * |dotProduct (r j) v| ≤ s * dotProduct (r j) v := by
          have h := neg_abs_le (dotProduct (r j) v)
          nlinarith [mul_le_mul_of_nonneg_left h hs0]
        linarith [hlin, hmul, habs]
    · refine ⟨1, zero_lt_one, fun s hs0 _ j hjS ↦ ?_⟩
      have heq : dotProduct (r j) z + c j = m := by
        by_contra hne_eq
        have hlt : m < dotProduct (r j) z + c j := lt_of_le_of_ne (hz j hjS) (Ne.symm hne_eq)
        exact hne ⟨j, Finset.mem_filter.2 ⟨hjS, hlt⟩⟩
      have hlin : dotProduct (r j) (z + s • v) + c j =
          (dotProduct (r j) z + c j) + s * dotProduct (r j) v := by
        simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
        ring
      have hv0 : 0 ≤ dotProduct (r j) v := hpos j hjS heq
      rw [hlin, heq]
      nlinarith

/-- Weakly reversible barrier construction (Proposition 3.6): given `d ≥ 1`, weak reversibility,
positive rate constants `κ`, and `x₀ ∈ ℝ_{>0}^d`, there exist `h ∈ (0, 1)`, `n ≥ 1`, affine
functions `ℓ_j(x) = r_j · x + c_j`, and a flat branch `j₀` (`r_{j₀} = 0`) satisfying (B1)–(B4).
-/
theorem exists_barrier_data {d : ℕ} (hd : 1 ≤ d) {N : CRN d} (hWR : IsWeaklyReversible N)
    {κ : RxnIdx N → ℝ} (hκ : ∀ e, 0 < κ e) {x₀ : Fin d → ℝ} (hx₀ : InOpenOrthant x₀) :
    ∃ (h : ℝ) (n : ℕ) (hn : 1 ≤ n) (r : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (j₀ : Fin n),
      0 < h ∧ h < 1 ∧
      -- (B1)
      r j₀ = 0 ∧
      (∀ k : Fin n, dotProduct (r j₀) x₀ + c j₀ ≤ dotProduct (r k) x₀ + c k) ∧
      -- (B2)
      (∀ i : Fin d, h < x₀ i ∧ x₀ i < h⁻¹) ∧
      -- (B3)
      (∀ z ∈ boxH h, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ δ →
        affineMin hn r c z ≤ affineMin hn r c (z + s • rateField N κ z)) ∧
      -- (B4)
      (∀ x ∈ frontier (boxH h), ¬ ∀ k : Fin n,
        dotProduct (r j₀) x + c j₀ ≤ dotProduct (r k) x + c k) := by
  classical
  let basis : Fin d → Fin d → ℝ := fun i j ↦ if i = j then 1 else 0
  let 𝒟 : Finset (Fin d → ℝ) :=
    (Finset.univ.image basis) ∪
      ((N.complexes ×ˢ N.complexes).image fun yz ↦ fun i ↦ (yz.2 i : ℝ) - (yz.1 i : ℝ))
  obtain ⟨E, hE_bounds, hE_sign⟩ := exists_sign_tolerance 𝒟
  obtain ⟨n, r, cFn, h₀, hn, hh₀_pos, hunif⟩ :=
    uniform_affine_approximation hd E fun r ↦ (hE_bounds r).1
  let 𝒜 : Finset (Fin d → ℝ) := Finset.univ.image r
  obtain ⟨H, hH_pos, hH_le_one, hH_gap⟩ := exists_uniform_exponent_gap 𝒜 𝒟
  have hx₀_abs_tendsto : ∀ i : Fin d,
      Tendsto (fun h : ℝ ↦ |Real.log (x₀ i) / Real.log h|) (𝓝[>] 0) (𝓝 0) := by
    intro i
    have hlog_neg_inf : Tendsto (fun h : ℝ ↦ Real.log h) (𝓝[>] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero
    have hinv_zero : Tendsto (fun h : ℝ ↦ (Real.log h)⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp hlog_neg_inf
    have hmul : Tendsto (fun h : ℝ ↦ Real.log (x₀ i) * (Real.log h)⁻¹) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv_zero
    simpa [div_eq_mul_inv] using hmul.abs
  have hrpow_tendsto : Tendsto (fun h : ℝ ↦ h ^ H) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun h : ℝ ↦ h ^ H) (Set.Ioi 0) 0 :=
      (Real.continuous_rpow_const hH_pos.le).continuousAt.continuousWithinAt
    simpa [Real.zero_rpow hH_pos.ne'] using hc.tendsto
  have hev_p0 : ∀ i : Fin d, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      |Real.log (x₀ i) / Real.log h| < H := fun i ↦
    (hx₀_abs_tendsto i).eventually (gt_mem_nhds hH_pos)
  have hev_rate : ∀ e : RxnIdx N, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      h ^ H * totalRate N κ ≤ κ e := by
    intro e
    have hlim : Tendsto (fun h : ℝ ↦ h ^ H * totalRate N κ) (𝓝[>] 0) (𝓝 0) := by
      simpa using hrpow_tendsto.mul tendsto_const_nhds
    exact hlim.eventually (gt_mem_nhds (hκ e)) |>.mono fun _ h ↦ h.le
  have hev_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), (0 : ℝ) < h :=
    eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ hx ↦ hx)
  have hev_bound : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < min h₀ 1 := by
    rw [eventually_nhdsWithin_iff]
    exact Metric.eventually_nhds_iff.2 ⟨min h₀ 1, lt_min hh₀_pos zero_lt_one, fun {y} hy hy0 ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy0] at hy
      exact hy⟩
  have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 < h ∧ h < min h₀ 1 ∧
      (∀ i : Fin d, |Real.log (x₀ i) / Real.log h| < H) ∧
      (∀ e : RxnIdx N, h ^ H * totalRate N κ ≤ κ e) :=
    hev_pos.and (hev_bound.and ((eventually_all.2 hev_p0).and (eventually_all.2 hev_rate)))
  obtain ⟨h, hh_pos, hh_lt_min, hp₀_lt, hQ⟩ := hev_all.exists
  have hh_lt_h₀ : h < h₀ := lt_of_lt_of_le hh_lt_min (min_le_left _ _)
  have hh_lt_one : h < 1 := lt_of_lt_of_le hh_lt_min (min_le_right _ _)
  let c : Fin n → ℝ := fun j ↦ cFn j h
  let p₀ : Fin d → ℝ := fun i ↦ Real.log (x₀ i) / Real.log h
  have hp₀_norm : ‖p₀‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact le_trans (hp₀_lt i).le hH_le_one
  have hx₀_eq : hPow h p₀ = x₀ := by
    ext i
    rw [hPow_apply]
    have hlog_ne : Real.log h ≠ 0 := (Real.log_neg hh_pos hh_lt_one).ne
    calc h ^ (Real.log (x₀ i) / Real.log h)
      _ = Real.exp (Real.log h * (Real.log (x₀ i) / Real.log h)) :=
        Real.rpow_def_of_pos hh_pos _
      _ = Real.exp (Real.log (x₀ i)) := by rw [mul_div_cancel₀ _ hlog_ne]
      _ = x₀ i := Real.exp_log (hx₀ i)
  have key_est : ∀ (p : Fin d → ℝ) (j : Fin n),
      ‖p‖ ≤ 1 →
      (∀ k : Fin n, dotProduct (r j) (hPow h p) + c j ≤ dotProduct (r k) (hPow h p) + c k) →
      ∀ v ∈ 𝒟, dotProduct (r j) v ≠ 0 →
        (0 < dotProduct (r j) v → 0 < dotProduct p v) ∧
        (dotProduct (r j) v < 0 → dotProduct p v < 0) ∧
        H ≤ |dotProduct p v| := by
    intro p j hp_norm hj_act v hv hrv
    have hclose : ‖p - r j‖ < E (r j) := hunif h hh_pos hh_lt_h₀ p hp_norm j hj_act
    have hsign := hE_sign (r j) p hclose v hv hrv
    have hrj_mem : r j ∈ 𝒜 := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hgap := hH_gap (r j) hrj_mem v hv hrv
    exact ⟨hsign.2.1, hsign.2.2, by linarith [hsign.1]⟩
  obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun k ↦ dotProduct (r k) x₀ + c k) (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
  have hj₀_act : ∀ k : Fin n,
      dotProduct (r j₀) (hPow h p₀) + c j₀ ≤ dotProduct (r k) (hPow h p₀) + c k := by
    rw [hx₀_eq]
    exact fun k ↦ hj₀_min k (Finset.mem_univ k)
  have hrj₀_zero : r j₀ = 0 := by
    ext i
    by_contra hne
    have hbi_mem : basis i ∈ 𝒟 :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hdot_ri : dotProduct (r j₀) (basis i) = r j₀ i := by
      simp [dotProduct, basis]
    have hdot_pi : dotProduct p₀ (basis i) = p₀ i := by
      simp [dotProduct, basis]
    have hrv : dotProduct (r j₀) (basis i) ≠ 0 := by rwa [hdot_ri]
    have hgap := (key_est p₀ j₀ hp₀_norm hj₀_act (basis i) hbi_mem hrv).2.2
    rw [hdot_pi] at hgap
    linarith [hp₀_lt i]
  refine ⟨h, n, hn, r, c, j₀, hh_pos, hh_lt_one, hrj₀_zero, fun k ↦ hj₀_min k (Finset.mem_univ k),
    ?_, ?_, ?_⟩
  · -- (B2) `h < x₀ i < h⁻¹`
    intro i
    have h1 : |p₀ i| < 1 := lt_of_lt_of_le (hp₀_lt i) hH_le_one
    rw [abs_lt] at h1
    have hlog_neg : Real.log h < 0 := Real.log_neg hh_pos hh_lt_one
    have hx₀i : x₀ i = h ^ p₀ i := by
      have := congrFun hx₀_eq i
      simpa [hPow_apply] using this.symm
    rw [hx₀i]
    have hpow_lt : ∀ {u v : ℝ}, u < v → h ^ v < h ^ u := by
      intro u v huv
      rw [Real.rpow_def_of_pos hh_pos, Real.rpow_def_of_pos hh_pos, Real.exp_lt_exp]
      nlinarith
    refine ⟨?_, ?_⟩
    · simpa using hpow_lt h1.2
    · simpa [Real.rpow_neg_one] using hpow_lt h1.1
  · -- (B3) feasible direction at every `z ∈ boxH h`
    intro z hz
    have hp_ex : ∃ p : Fin d → ℝ, ‖p‖ ≤ 1 ∧ hPow h p = z := by
      let p : Fin d → ℝ := fun i ↦ Real.log (z i) / Real.log h
      have hz_pos : InOpenOrthant z := boxH_subset_openOrthant hh_pos hz
      have hlog_neg : Real.log h < 0 := Real.log_neg hh_pos hh_lt_one
      refine ⟨p, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_, ?_⟩
      · rw [Real.norm_eq_abs, abs_le]
        have hzi := (mem_boxH.1 hz) i
        have hlog1 : Real.log h ≤ Real.log (z i) := Real.log_le_log hh_pos hzi.1
        have hlog2 : Real.log (z i) ≤ Real.log h⁻¹ := Real.log_le_log (hz_pos i) hzi.2
        rw [Real.log_inv] at hlog2
        dsimp [p]
        constructor
        · rw [le_div_iff_of_neg hlog_neg]
          linarith
        · rw [div_le_iff_of_neg hlog_neg]
          linarith
      · ext i
        rw [hPow_apply]
        calc h ^ (Real.log (z i) / Real.log h)
          _ = Real.exp (Real.log h * (Real.log (z i) / Real.log h)) :=
            Real.rpow_def_of_pos hh_pos _
          _ = Real.exp (Real.log (z i)) := by rw [mul_div_cancel₀ _ hlog_neg.ne]
          _ = z i := Real.exp_log (hz_pos i)
    obtain ⟨p, hp_norm, rfl⟩ := hp_ex
    have hfeas : ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ δ →
        ∀ k ∈ (Finset.univ : Finset (Fin n)),
          affineMin hn r c (hPow h p) ≤
            dotProduct (r k) (hPow h p + s • rateField N κ (hPow h p)) + c k := by
      rw [feasible_direction_iff_tight Finset.univ r c (affineMin hn r c (hPow h p)) (hPow h p)
        (rateField N κ (hPow h p)) fun k _ ↦ affineMin_le hn r c (hPow h p) k]
      intro j _ hj_tight
      have hj_act : ∀ k : Fin n,
          dotProduct (r j) (hPow h p) + c j ≤ dotProduct (r k) (hPow h p) + c k := by
        intro k
        rw [hj_tight]
        exact affineMin_le hn r c (hPow h p) k
      refine cut_flux_dominance hWR hκ (hPow_pos hh_pos p) (r j) (Real.rpow_nonneg hh_pos.le H)
        ?_ hQ
      intro y hy z' hz' hlt
      have hv_mem : (fun i ↦ (z' i : ℝ) - (y i : ℝ)) ∈ 𝒟 :=
        Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(y, z'), Finset.mem_product.2 ⟨hy, hz'⟩, rfl⟩)
      have hdot_pos : 0 < dotProduct (r j) (fun i ↦ (z' i : ℝ) - (y i : ℝ)) := by
        have hrew : dotProduct (r j) (fun i ↦ (z' i : ℝ) - (y i : ℝ)) =
            complexHeight (r j) z' - complexHeight (r j) y := by
          simp [complexHeight_apply, dotProduct, mul_sub, Finset.sum_sub_distrib]
        linarith
      have hkey_v := key_est p j hp_norm hj_act _ hv_mem hdot_pos.ne'
      have hp_pos : 0 < dotProduct p (fun i ↦ (z' i : ℝ) - (y i : ℝ)) := hkey_v.1 hdot_pos
      have hp_ge : H ≤ dotProduct p (fun i ↦ (z' i : ℝ) - (y i : ℝ)) := by
        have := hkey_v.2.2
        rwa [abs_of_pos hp_pos] at this
      exact monomial_ordering_of_exponent_gap hh_pos hh_lt_one.le p H y z' hp_ge
    obtain ⟨δ, hδ, hseg⟩ := hfeas
    refine ⟨δ, hδ, fun s hs0 hsδ ↦ ?_⟩
    rw [le_affineMin_iff]
    exact fun k ↦ hseg s hs0 hsδ k (Finset.mem_univ k)
  · -- (B4) `j₀` inactive on `frontier (boxH h)`
    intro x hx
    have hx_ex : ∃ p : Fin d → ℝ, hPow h p = x := by
      have hx_box : x ∈ boxH h := by
        have hx_cl : x ∈ closure (boxH h) := frontier_subset_closure hx
        rwa [(isCompact_boxH h).isClosed.closure_eq] at hx_cl
      have hx_pos := boxH_subset_openOrthant hh_pos hx_box
      refine ⟨fun i ↦ Real.log (x i) / Real.log h, ?_⟩
      ext i
      rw [hPow_apply]
      have hlog_ne : Real.log h ≠ 0 := (Real.log_neg hh_pos hh_lt_one).ne
      calc h ^ (Real.log (x i) / Real.log h)
        _ = Real.exp (Real.log h * (Real.log (x i) / Real.log h)) :=
          Real.rpow_def_of_pos hh_pos _
        _ = Real.exp (Real.log (x i)) := by rw [mul_div_cancel₀ _ hlog_ne]
        _ = x i := Real.exp_log (hx_pos i)
    obtain ⟨p, rfl⟩ := hx_ex
    obtain ⟨hp_norm, i, hi_eq⟩ := (mem_frontier_boxH_iff hh_pos hh_lt_one).1 hx
    intro hj₀_act
    have hclose := hunif h hh_pos hh_lt_h₀ p hp_norm j₀ hj₀_act
    have hcoord := norm_le_pi_norm (p - r j₀) i
    have hE_le := (hE_bounds (r j₀)).2
    have hpi : |p i| < 1 / 2 := by
      have hnorm : ‖p - r j₀‖ < 1 / 2 := lt_of_lt_of_le hclose hE_le
      have h1 : |p i| ≤ ‖p - r j₀‖ := by
        calc |p i| = |p i - r j₀ i| := by simp [hrj₀_zero]
          _ ≤ ‖p - r j₀‖ := by simpa [Real.norm_eq_abs] using hcoord
      linarith
    linarith

/-- Barrier plateau `P = { x | ∀ j, r j · x + c j ≥ c j₀ }`. -/
def plateau {d n : ℕ} (r : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (j₀ : Fin n) : Set (Fin d → ℝ) :=
  {x | ∀ j : Fin n, c j₀ ≤ dotProduct (r j) x + c j}

@[simp]
lemma mem_plateau {d n : ℕ} {r : Fin n → Fin d → ℝ} {c : Fin n → ℝ} {j₀ : Fin n}
    {x : Fin d → ℝ} :
    x ∈ plateau r c j₀ ↔ ∀ j : Fin n, c j₀ ≤ dotProduct (r j) x + c j := Iff.rfl

/-- Plateau geometry (Lemma 3.7): under `r j₀ = 0` and `(B1)`, `(B2)`, `(B4)`, `F ≤ c j₀`
everywhere, `x ∈ plateau r c j₀ ↔ F x = c j₀`, `plateau r c j₀` is convex, compact, contains `x₀`,
and lies in `interior (boxH h) ⊆ ℝ_{>0}^d`. -/
theorem plateau_geometry {d n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh0 : 0 < h)
    (r : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (j₀ : Fin n) (x₀ : Fin d → ℝ)
    (hrj₀ : r j₀ = 0)
    (hB1 : ∀ k : Fin n, dotProduct (r j₀) x₀ + c j₀ ≤ dotProduct (r k) x₀ + c k)
    (hB2 : ∀ i : Fin d, h < x₀ i ∧ x₀ i < h⁻¹)
    (hB4 : ∀ x ∈ frontier (boxH h), ¬ ∀ k : Fin n,
      dotProduct (r j₀) x + c j₀ ≤ dotProduct (r k) x + c k) :
    (∀ x : Fin d → ℝ, affineMin hn r c x ≤ c j₀) ∧
    (∀ x : Fin d → ℝ, x ∈ plateau r c j₀ ↔ affineMin hn r c x = c j₀) ∧
    Convex ℝ (plateau r c j₀) ∧
    x₀ ∈ plateau r c j₀ ∧
    plateau r c j₀ ⊆ interior (boxH h) ∧
    IsCompact (plateau r c j₀) ∧
    plateau r c j₀ ⊆ {x | InOpenOrthant x} := by
  have hF_le : ∀ x : Fin d → ℝ, affineMin hn r c x ≤ c j₀ := by
    intro x
    have h1 := affineMin_le hn r c x j₀
    simpa [hrj₀] using h1
  have hiff : ∀ x : Fin d → ℝ, x ∈ plateau r c j₀ ↔ affineMin hn r c x = c j₀ := by
    intro x
    rw [mem_plateau, ← le_affineMin_iff hn r c x (c j₀)]
    exact ⟨fun h ↦ le_antisymm (hF_le x) h, fun h ↦ h.ge⟩
  have hconv : Convex ℝ (plateau r c j₀) := by
    have heq : plateau r c j₀ =
        ⋂ j : Fin n, {x : Fin d → ℝ | c j₀ ≤ dotProduct (r j) x + c j} := by
      ext x
      simp
    rw [heq]
    refine convex_iInter fun j ↦ ?_
    intro x hx y hy a b ha hb hab
    have hlin : dotProduct (r j) (a • x + b • y) + c j =
        a * (dotProduct (r j) x + c j) + b * (dotProduct (r j) y + c j) := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linear_combination -(c j) * hab
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [hlin]
    have h1 : a * c j₀ ≤ a * (dotProduct (r j) x + c j) := mul_le_mul_of_nonneg_left hx ha
    have h2 : b * c j₀ ≤ b * (dotProduct (r j) y + c j) := mul_le_mul_of_nonneg_left hy hb
    have hsum :
        (a + b) * c j₀ ≤ a * (dotProduct (r j) x + c j) + b * (dotProduct (r j) y + c j) := by
      linarith
    rwa [hab, one_mul] at hsum
  have hx₀_P : x₀ ∈ plateau r c j₀ := by
    intro j
    simpa [hrj₀] using hB1 j
  have hP_closed : IsClosed (plateau r c j₀) := by
    have heq : plateau r c j₀ =
        ⋂ j : Fin n, {x : Fin d → ℝ | c j₀ ≤ dotProduct (r j) x + c j} := by
      ext x
      simp
    rw [heq]
    refine isClosed_iInter fun j ↦ ?_
    have hcont_aff : Continuous fun x : Fin d → ℝ ↦ dotProduct (r j) x + c j := by
      simp only [dotProduct]
      fun_prop
    exact isClosed_le continuous_const hcont_aff
  have hP_sub_int : plateau r c j₀ ⊆ interior (boxH h) := by
    by_contra hnsub
    rw [Set.not_subset] at hnsub
    obtain ⟨y, hyP, hy_not_int⟩ := hnsub
    let γ : ℝ → Fin d → ℝ := fun t ↦ (1 - t) • x₀ + t • y
    have hcont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hpath : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ plateau r c j₀ :=
      fun t ht ↦ hconv hx₀_P hyP (sub_nonneg.2 ht.2) ht.1 (by ring)
    let U : Set ℝ := {t | γ t ∈ interior (boxH h)}
    have hU_open : IsOpen U := isOpen_interior.preimage hcont
    let S : Set ℝ := Set.Icc 0 1 ∩ Uᶜ
    have h1_in_S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, fun h1 ↦ by
      change γ 1 ∈ interior (boxH h) at h1
      exact hy_not_int (by simpa [γ] using h1)⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter hU_open.isClosed_compl
    have hS_compact : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
    obtain ⟨t₀, ht₀S, ht₀_min⟩ := hS_compact.exists_isMinOn ⟨1, h1_in_S⟩ continuousOn_id
    have h0_in_U : (0 : ℝ) ∈ U := by
      change γ 0 ∈ interior (boxH h)
      rw [interior_boxH_eq]
      simpa [γ] using hB2
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀S.1.1 fun h0 ↦ by
      rw [← h0] at ht₀S
      exact ht₀S.2 h0_in_U
    have hmem_cl : γ t₀ ∈ closure (interior (boxH h)) := by
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n ↦ γ (t₀ * (1 - 1 / ((n : ℝ) + 2))), fun n ↦ ?_, ?_⟩
      · have hn_lt : t₀ * (1 - 1 / ((n : ℝ) + 2)) < t₀ := by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith
        have hn_nonneg : 0 ≤ t₀ * (1 - 1 / ((n : ℝ) + 2)) := by
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          exact mul_nonneg ht₀_pos.le (sub_nonneg.2 this)
        have hn_le1 : t₀ * (1 - 1 / ((n : ℝ) + 2)) ≤ 1 :=
          le_trans hn_lt.le ht₀S.1.2
        by_contra hnotU
        have hle := ht₀_min ⟨⟨hn_nonneg, hn_le1⟩, hnotU⟩
        dsimp at hle
        linarith
      · refine hcont.continuousAt.tendsto.comp ?_
        have hlim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa using
          (tendsto_const_nhds (x := t₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim)
    have hfront : γ t₀ ∈ frontier (boxH h) :=
      ⟨(closure_mono interior_subset) hmem_cl, ht₀S.2⟩
    have hγt₀_P : γ t₀ ∈ plateau r c j₀ := hpath t₀ ht₀S.1
    exact hB4 (γ t₀) hfront fun k ↦ by simpa [hrj₀] using hγt₀_P k
  have hP_sub_box : plateau r c j₀ ⊆ boxH h := hP_sub_int.trans interior_subset
  have hP_compact : IsCompact (plateau r c j₀) :=
    (isCompact_boxH h).of_isClosed_subset hP_closed hP_sub_box
  have hP_pos : plateau r c j₀ ⊆ {x | InOpenOrthant x} :=
    hP_sub_box.trans (boxH_subset_openOrthant hh0)
  exact ⟨hF_le, hiff, hconv, hx₀_P, hP_sub_int, hP_compact, hP_pos⟩

/-- From feasible directions to monotonicity (Lemma 3.9): if `x : ℝ → ℝ^d` is continuous on
`[a, b]`, differentiable on `(a, b)`, and for each `t ∈ (a, b)` the velocity `x'(t)` is feasible
in the superlevel set `{y | F(x(t)) ≤ F(y)}` at `x(t)`, then `F ∘ x` is monotone on `[a, b]`. -/
theorem finite_min_monotone_of_feasible {d n : ℕ} (hn : 1 ≤ n)
    (r : Fin n → Fin d → ℝ) (c : Fin n → ℝ) {a b : ℝ} (hab : a ≤ b)
    {x x' : ℝ → Fin d → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc a b))
    (hx_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (x' t) t)
    (hfeas : ∀ t ∈ Set.Ioo a b, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ δ →
        affineMin hn r c (x t) ≤ affineMin hn r c (x t + s • x' t)) :
    MonotoneOn (fun t ↦ affineMin hn r c (x t)) (Set.Icc a b) := by
  let F := affineMin hn r c
  let C : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
    fun j ↦ ∑ i : Fin d, |r j i|
  have hC_nonneg : 0 ≤ C := by
    have h0 : ∑ i : Fin d, |r ⟨0, hn⟩ i| ≤ C :=
      Finset.le_sup' (fun j ↦ ∑ i : Fin d, |r j i|) (Finset.mem_univ ⟨0, hn⟩)
    have hnonneg : 0 ≤ ∑ i : Fin d, |r ⟨0, hn⟩ i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact le_trans hnonneg h0
  have hLip : ∀ y z : Fin d → ℝ, |F y - F z| ≤ C * ‖y - z‖ := by
    have hhalf : ∀ y z : Fin d → ℝ, F y - F z ≤ C * ‖y - z‖ := by
      intro y z
      obtain ⟨j, hj⟩ := exists_active_of_affineMin hn r c z
      have h1 : F y ≤ dotProduct (r j) y + c j := affineMin_le hn r c y j
      have hdiff : dotProduct (r j) y - dotProduct (r j) z ≤ C * ‖y - z‖ := by
        have hrew : dotProduct (r j) y - dotProduct (r j) z =
            ∑ i : Fin d, r j i * (y i - z i) := by
          simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
        calc dotProduct (r j) y - dotProduct (r j) z
          _ ≤ |∑ i : Fin d, r j i * (y i - z i)| := by rw [← hrew]; exact le_abs_self _
          _ ≤ ∑ i : Fin d, |r j i * (y i - z i)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin d, |r j i| * |y i - z i| := by simp [abs_mul]
          _ ≤ ∑ i : Fin d, |r j i| * ‖y - z‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - z) i) (abs_nonneg _)
          _ = (∑ i : Fin d, |r j i|) * ‖y - z‖ := by rw [← Finset.sum_mul]
          _ ≤ C * ‖y - z‖ := mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun k ↦ ∑ i : Fin d, |r k i|) (Finset.mem_univ j)) (norm_nonneg _)
      linarith
    intro y z
    rw [abs_le]
    refine ⟨?_, hhalf y z⟩
    have := hhalf z y
    rw [norm_sub_rev] at this
    linarith
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hz
    have h1 := hLip z y
    have hC1 : (0 : ℝ) < C + 1 := by linarith
    calc |F z - F y| ≤ C * ‖z - y‖ := h1
      _ ≤ (C + 1) * ‖z - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hz hC1
      _ = ε := mul_div_cancel₀ _ hC1.ne'
  let g : ℝ → ℝ := fun t ↦ F (x t)
  have hg_cont : ContinuousOn g (Set.Icc a b) := hF_cont.comp_continuousOn hx_cont
  have hg_mono_open : ∀ η : ℝ, 0 < η → ∀ t₁ ∈ Set.Ioo a b, ∀ t₂ ∈ Set.Ioo a b,
      t₁ ≤ t₂ → g t₁ + η * t₁ ≤ g t₂ + η * t₂ := by
    intro η hη t₁ ht₁ t₂ ht₂ ht₁₂
    by_contra hgt
    push Not at hgt
    let gη : ℝ → ℝ := fun s ↦ g s + η * s
    let K := {s ∈ Set.Icc t₁ t₂ | gη t₁ ≤ gη s}
    have hK_closed : IsClosed K := by
      have hcont_sub : ContinuousOn gη (Set.Icc t₁ t₂) :=
        (hg_cont.mono (Set.Icc_subset_Icc ht₁.1.le ht₂.2.le)).add
          (continuousOn_const.mul continuousOn_id)
      exact hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hK_compact : IsCompact K := isCompact_Icc.of_isClosed_subset hK_closed fun _ hs ↦ hs.1
    have hK_ne : K.Nonempty := ⟨t₁, ⟨le_rfl, ht₁₂⟩, le_rfl⟩
    obtain ⟨s₀, hs₀K, hs₀_max⟩ := hK_compact.exists_isMaxOn hK_ne continuousOn_id
    have hs₀_lt : s₀ < t₂ := lt_of_le_of_ne hs₀K.1.2 fun heq ↦ by
      rw [heq] at hs₀K
      linarith [hs₀K.2]
    have hs₀_Ioo : s₀ ∈ Set.Ioo a b :=
      ⟨lt_of_lt_of_le ht₁.1 hs₀K.1.1, lt_trans hs₀_lt ht₂.2⟩
    obtain ⟨δ, hδ, hseg⟩ := hfeas s₀ hs₀_Ioo
    have hd := (hx_deriv s₀ hs₀_Ioo).hasFDerivAt
    have hlim : Tendsto (fun s ↦ ‖x s - x s₀ - (s - s₀) • x' s₀‖ / |s - s₀|) (𝓝[≠] s₀) (𝓝 0) := by
      have hlo : (fun s ↦ x s - x s₀ - (s - s₀) • x' s₀) =o[𝓝 s₀] fun s ↦ s - s₀ := by
        simpa [ContinuousLinearMap.toSpanSingleton_apply] using hd.isLittleO
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hbound := (Asymptotics.isLittleO_iff.1 hlo) (half_pos hε)
      filter_upwards [nhdsWithin_le_nhds hbound, self_mem_nhdsWithin] with s hs hne
      have hne0 : |s - s₀| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 hne)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg _))]
      rw [Real.norm_eq_abs] at hs
      have hdiv : ‖x s - x s₀ - (s - s₀) • x' s₀‖ / |s - s₀| ≤ ε / 2 :=
        (div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))).2 hs
      linarith
    have hev_err : ∀ᶠ s in 𝓝[>] s₀,
        ‖x s - x s₀ - (s - s₀) • x' s₀‖ / (s - s₀) < η / (2 * (C + 1)) := by
      have hlim_gt : Tendsto (fun s ↦ ‖x s - x s₀ - (s - s₀) • x' s₀‖ / |s - s₀|)
          (𝓝[>] s₀) (𝓝 0) :=
        hlim.mono_left (nhdsWithin_mono s₀ fun _ hx ↦ ne_of_gt hx)
      have h1 := hlim_gt.eventually
        (gt_mem_nhds (div_pos hη (by positivity : (0 : ℝ) < 2 * (C + 1))))
      filter_upwards [h1, eventually_nhdsWithin_iff.2 (Eventually.of_forall fun s hs ↦ hs)]
        with s hs hgt_s
      rw [Set.mem_Ioi] at hgt_s
      rwa [abs_of_pos (sub_pos.2 hgt_s)] at hs
    have hev_step : ∀ᶠ s in 𝓝[>] s₀, s ≤ min t₂ (s₀ + δ) := by
      have hlt : s₀ < min t₂ (s₀ + δ) := lt_min hs₀_lt (by linarith)
      exact eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hlt |>.mono fun _ h ↦ h.le)
    have hev_gt : ∀ᶠ s in 𝓝[>] s₀, s₀ < s :=
      eventually_nhdsWithin_iff.2 (Eventually.of_forall fun _ hs ↦ hs)
    obtain ⟨s, hs_err, hs_step, hs_gt⟩ := (hev_err.and (hev_step.and hev_gt)).exists
    have hs_diff_pos : 0 < s - s₀ := sub_pos.2 hs_gt
    have hs_diff_le : s - s₀ ≤ δ := by linarith [le_trans hs_step (min_le_right _ _)]
    have hfeas_s := hseg (s - s₀) hs_diff_pos.le hs_diff_le
    have herr_bound : C * ‖x s - (x s₀ + (s - s₀) • x' s₀)‖ ≤ (η / 2) * (s - s₀) := by
      have hrew : x s - (x s₀ + (s - s₀) • x' s₀) = x s - x s₀ - (s - s₀) • x' s₀ := by
        abel
      rw [hrew]
      have hlt_mul : ‖x s - x s₀ - (s - s₀) • x' s₀‖ < (η / (2 * (C + 1))) * (s - s₀) :=
        (div_lt_iff₀ hs_diff_pos).1 hs_err
      have hC1 : (0 : ℝ) < C + 1 := by linarith
      calc C * ‖x s - x s₀ - (s - s₀) • x' s₀‖
        _ ≤ C * ((η / (2 * (C + 1))) * (s - s₀)) := mul_le_mul_of_nonneg_left hlt_mul.le hC_nonneg
        _ ≤ (C + 1) * ((η / (2 * (C + 1))) * (s - s₀)) := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          exact mul_nonneg (div_pos hη (by positivity)).le hs_diff_pos.le
        _ = (η / 2) * (s - s₀) := by field_simp [hC1.ne']
    have hLip_s : g s₀ - g s ≤ C * ‖x s - (x s₀ + (s - s₀) • x' s₀)‖ := by
      have h1 := hLip (x s₀ + (s - s₀) • x' s₀) (x s)
      rw [abs_le] at h1
      have h2 : F (x s₀ + (s - s₀) • x' s₀) - F (x s) ≤ C * ‖x s₀ + (s - s₀) • x' s₀ - x s‖ :=
        h1.2
      rw [norm_sub_rev] at h2
      dsimp [g]
      have h3 : F (x s₀) - F (x s₀ + (s - s₀) • x' s₀) ≤ 0 := sub_nonpos.2 hfeas_s
      change F (x s₀) - F (x s) ≤ C * ‖x s - (x s₀ + (s - s₀) • x' s₀)‖
      linarith
    have hgη_gt : gη s₀ < gη s := by
      have hlin : g s₀ - g s ≤ (η / 2) * (s - s₀) := le_trans hLip_s herr_bound
      dsimp [gη]
      nlinarith
    have hsK : s ∈ K :=
      ⟨⟨le_trans hs₀K.1.1 hs_gt.le, le_trans hs_step (min_le_left _ _)⟩,
        le_trans hs₀K.2 hgη_gt.le⟩
    have hle_max := hs₀_max hsK
    dsimp at hle_max
    linarith
  have hg_mono_Ioo : ∀ t₁ ∈ Set.Ioo a b, ∀ t₂ ∈ Set.Ioo a b, t₁ ≤ t₂ → g t₁ ≤ g t₂ := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    by_contra hlt
    push Not at hlt
    let η := (g t₁ - g t₂) / (2 * (|t₂ - t₁| + 1))
    have hη : 0 < η := div_pos (sub_pos.2 hlt) (by positivity)
    have h1 := hg_mono_open η hη t₁ ht₁ t₂ ht₂ ht₁₂
    have hbound : η * (t₂ - t₁) ≤ (g t₁ - g t₂) / 2 := by
      have hden : (0 : ℝ) < |t₂ - t₁| + 1 := by positivity
      have hmul : η * (|t₂ - t₁| + 1) = (g t₁ - g t₂) / 2 := by
        dsimp [η]
        field_simp [hden.ne']
      have hle : t₂ - t₁ ≤ |t₂ - t₁| + 1 := by linarith [le_abs_self (t₂ - t₁)]
      nlinarith [mul_le_mul_of_nonneg_left hle hη.le]
    linarith
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have ht1 : t₁ = a := le_antisymm ht₁.2 ht₁.1
    have ht2 : t₂ = a := le_antisymm ht₂.2 ht₂.1
    rw [ht1, ht2]
  · rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁₂_lt
    · exact le_rfl
    · let mid := (t₁ + t₂) / 2
      have hmid_lo : a < mid := by dsimp [mid]; linarith [ht₁.1, ht₁₂_lt]
      have hmid_hi : mid < b := by dsimp [mid]; linarith [ht₂.2, ht₁₂_lt]
      have hmid_mem : mid ∈ Set.Ioo a b := ⟨hmid_lo, hmid_hi⟩
      have hleft : g t₁ ≤ g mid := by
        have hsub : Set.Ioo t₁ mid ⊆ Set.Icc a b :=
          Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ht₁.1 hmid_hi.le)
        have hcont1 : ContinuousWithinAt g (Set.Ioo t₁ mid) t₁ :=
          (hg_cont t₁ ht₁).mono hsub
        have hmem_cl : t₁ ∈ closure (Set.Ioo t₁ mid) := by
          rw [closure_Ioo (by dsimp [mid]; linarith [ht₁₂_lt])]
          exact ⟨le_rfl, by dsimp [mid]; linarith [ht₁₂_lt]⟩
        have : (𝓝[Set.Ioo t₁ mid] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem_cl
        refine le_of_tendsto_of_tendsto hcont1.tendsto tendsto_const_nhds ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hg_mono_Ioo s
          ⟨lt_of_le_of_lt ht₁.1 hs.1, lt_trans hs.2 hmid_hi⟩ mid hmid_mem hs.2.le
      have hright : g mid ≤ g t₂ := by
        have hsub : Set.Ioo mid t₂ ⊆ Set.Icc a b :=
          Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hmid_lo.le ht₂.2)
        have hcont2 : ContinuousWithinAt g (Set.Ioo mid t₂) t₂ :=
          (hg_cont t₂ ht₂).mono hsub
        have hmem_cl : t₂ ∈ closure (Set.Ioo mid t₂) := by
          rw [closure_Ioo (by dsimp [mid]; linarith [ht₁₂_lt])]
          exact ⟨by dsimp [mid]; linarith [ht₁₂_lt], le_rfl⟩
        have : (𝓝[Set.Ioo mid t₂] t₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem_cl
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hcont2.tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hg_mono_Ioo mid hmid_mem s
          ⟨lt_trans hmid_lo hs.1, lt_of_lt_of_le hs.2 ht₂.2⟩ hs.1.le
      exact le_trans hleft hright

/-- Plateau confinement (Lemma 3.10): any finite-interval solution on `[0, T]` (`T ≥ 0`)
starting at `z ∈ plateau r c j₀` under barrier data (B1)–(B4) remains in `plateau r c j₀` on all
of `[0, T]`. -/
theorem plateau_confinement {d n : ℕ} (hn : 1 ≤ n) {N : CRN d} {κ : RxnIdx N → ℝ}
    {h : ℝ} (_hh0 : 0 < h) (r : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (j₀ : Fin n)
    (hrj₀ : r j₀ = 0)
    (hB3 : ∀ w ∈ boxH h, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ δ →
      affineMin hn r c w ≤ affineMin hn r c (w + s • rateField N κ w))
    (hP_int : plateau r c j₀ ⊆ interior (boxH h))
    {z : Fin d → ℝ} (hzP : z ∈ plateau r c j₀) {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Fin d → ℝ} (hx : SolvesOnIcc N κ z T x) :
    ∀ t ∈ Set.Icc 0 T, x t ∈ plateau r c j₀ := by
  have hF_le : ∀ w : Fin d → ℝ, affineMin hn r c w ≤ c j₀ := fun w ↦ by
    simpa [hrj₀] using affineMin_le hn r c w j₀
  have hmem_P_iff : ∀ w : Fin d → ℝ, w ∈ plateau r c j₀ ↔ affineMin hn r c w = c j₀ := by
    intro w
    rw [mem_plateau, ← le_affineMin_iff hn r c w (c j₀)]
    exact ⟨fun h ↦ le_antisymm (hF_le w) h, fun h ↦ h.ge⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, hx.1]
    exact hzP
  · let A : Set ℝ := {s ∈ Set.Icc 0 T | ∀ t ∈ Set.Icc 0 s, x t ∈ boxH h}
    have h0_mem : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hT⟩, fun t ht ↦ by
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, hx.1]
      exact interior_subset (hP_int hzP)⟩
    have hA_bdd : BddAbove A := ⟨T, fun _ hs ↦ hs.1.2⟩
    let τ : ℝ := sSup A
    have hτ_mem_Icc : τ ∈ Set.Icc 0 T :=
      ⟨le_csSup hA_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ hs ↦ hs.1.2⟩
    have hbox_on_τ : ∀ t ∈ Set.Icc 0 τ, x t ∈ boxH h := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · by_cases hτ0 : τ = 0
        · rw [hτ0, hx.1]
          exact interior_subset (hP_int hzP)
        · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem_Icc.1 (Ne.symm hτ0)
          have hseq : ∃ s : ℕ → ℝ, (∀ k : ℕ, s k ∈ A) ∧ Tendsto s atTop (𝓝 τ) := by
            have hchoose : ∀ k : ℕ, ∃ s ∈ A, τ - 1 / ((k : ℝ) + 1) < s := fun k ↦
              exists_lt_of_lt_csSup ⟨0, h0_mem⟩
                (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
            choose s hsA hs_gt using hchoose
            refine ⟨s, hsA, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
            refine ⟨K, fun k hk ↦ ?_⟩
            have hs_le : s k ≤ τ := le_csSup hA_bdd (hsA k)
            have h1 : 1 / ((k : ℝ) + 1) < ε := by
              have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              rw [div_lt_iff₀ hk_pos]
              have hK_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
              have h1_lt : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).1 hK
              nlinarith
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
              abs_of_nonpos (sub_nonpos.2 hs_le)]
            linarith [hs_gt k]
          obtain ⟨s, hsA, hs_lim⟩ := hseq
          have hcont_at : ContinuousWithinAt x (Set.Icc 0 T) τ := hx.2.1 τ hτ_mem_Icc
          have hx_lim : Tendsto (fun k ↦ x (s k)) atTop (𝓝 (x τ)) :=
            hcont_at.tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
              (Eventually.of_forall fun k ↦ (hsA k).1))
          have hx_box : ∀ k : ℕ, x (s k) ∈ boxH h := fun k ↦ (hsA k).2 (s k) ⟨(hsA k).1.1, le_rfl⟩
          exact (isCompact_boxH h).isClosed.isSeqClosed hx_box hx_lim
      · obtain ⟨s, hsA, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ ht_lt
        exact hsA.2 t ⟨ht.1, hts.le⟩
    have hmono : MonotoneOn (fun t ↦ affineMin hn r c (x t)) (Set.Icc 0 τ) := by
      refine finite_min_monotone_of_feasible hn r c hτ_mem_Icc.1
        (hx.2.1.mono (Set.Icc_subset_Icc_right hτ_mem_Icc.2))
        (fun t ht ↦ hx.2.2 t ⟨ht.1, lt_of_lt_of_le ht.2 hτ_mem_Icc.2⟩) ?_
      intro t ht
      exact hB3 (x t) (hbox_on_τ t ⟨ht.1.le, ht.2.le⟩)
    have hP_on_τ : ∀ t ∈ Set.Icc 0 τ, x t ∈ plateau r c j₀ := by
      intro t ht
      rw [hmem_P_iff]
      apply le_antisymm (hF_le _)
      have h0 : affineMin hn r c (x 0) ≤ affineMin hn r c (x t) :=
        hmono ⟨le_rfl, hτ_mem_Icc.1⟩ ht ht.1
      rw [hx.1, (hmem_P_iff z).1 hzP] at h0
      exact h0
    have hτ_eq_T : τ = T := by
      by_contra hne
      have hτ_lt : τ < T := lt_of_le_of_ne hτ_mem_Icc.2 hne
      have hxτ_int : x τ ∈ interior (boxH h) := hP_int (hP_on_τ τ ⟨hτ_mem_Icc.1, le_rfl⟩)
      have hcont_at : ContinuousWithinAt x (Set.Icc 0 T) τ := hx.2.1 τ hτ_mem_Icc
      have hev_box : ∀ᶠ t in 𝓝[Set.Icc 0 T] τ, x t ∈ interior (boxH h) :=
        hcont_at.tendsto (isOpen_interior.mem_nhds hxτ_int)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_box
      obtain ⟨δ, hδ, hball⟩ := hev_box
      let τ' := min T (τ + δ / 2)
      have hτ_lt_τ' : τ < τ' := lt_min hτ_lt (by linarith)
      have hτ'_A : τ' ∈ A := by
        refine ⟨⟨le_trans hτ_mem_Icc.1 hτ_lt_τ'.le, min_le_left _ _⟩, fun t ht ↦ ?_⟩
        by_cases htτ : t ≤ τ
        · exact hbox_on_τ t ⟨ht.1, htτ⟩
        · push Not at htτ
          have hdist : dist t τ < δ := by
            rw [Real.dist_eq, abs_lt]
            have hle : t ≤ τ + δ / 2 := le_trans ht.2 (min_le_right _ _)
            constructor <;> linarith
          exact interior_subset (hball hdist ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩)
      have hle := le_csSup hA_bdd hτ'_A
      linarith
    rw [← hτ_eq_T]
    exact hP_on_τ

/-- Global existence from compact confinement (Lemma 3.11): if `K ⊂ ℝ^d` is compact and every
finite-interval solution starting in `K` remains in `K`, then every `z ∈ K` admits a global
forward solution. -/
theorem exists_global_forward_of_compact_confinement {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hconf : ∀ z ∈ K, ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin d → ℝ,
      SolvesOnIcc N κ z T x → ∀ t ∈ Set.Icc 0 T, x t ∈ K) :
    ∀ z ∈ K, ∃ x : ℝ → Fin d → ℝ, SolvesForward N κ z x := by
  have hrate_c1 : ContDiff ℝ 1 (rateField N κ) := by
    rw [contDiff_pi]
    intro i
    simp only [rateField_apply, xPow_def]
    fun_prop
  by_cases hK_empty : K = ∅
  · intro z hz
    rw [hK_empty] at hz
    exact False.elim hz
  · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.2 hK_empty
    let U : Set (Fin d → ℝ) := {y | ∃ w ∈ K, y ∈ closedBall w 1}
    have hU_eq : U = (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ p.1 + p.2) ''
        (K ×ˢ closedBall (0 : Fin d → ℝ) 1) := by
      ext y
      simp only [U, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, mem_closedBall,
        dist_zero_right, Prod.exists]
      constructor
      · rintro ⟨w, hw, hdist⟩
        refine ⟨w, y - w, ⟨hw, ?_⟩, add_sub_cancel w y⟩
        rwa [← dist_eq_norm]
      · rintro ⟨w, v, ⟨hw, hv⟩, rfl⟩
        exact ⟨w, hw, by simpa [dist_eq_norm] using hv⟩
    have hU_compact : IsCompact U := by
      rw [hU_eq]
      exact (hK.prod (isCompact_closedBall 0 1)).image continuous_add
    have hU_ne : U.Nonempty :=
      let ⟨w, hw⟩ := hK_ne
      ⟨w, w, hw, mem_closedBall_self zero_le_one⟩
    obtain ⟨wL, _, hwL_max⟩ := hU_compact.exists_isMaxOn hU_ne
      hrate_c1.continuous.norm.continuousOn
    let Lval : ℝ := max 1 ‖rateField N κ wL‖
    have hL_pos : 0 < Lval := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let L : ℝ≥0 := ⟨Lval, hL_pos.le⟩
    have hex_unif_lip : ∃ K_unif : ℝ≥0,
        LipschitzOnWith K_unif (rateField N κ) U := by
      obtain ⟨wR, _, hwR_max⟩ := hU_compact.exists_isMaxOn hU_ne continuous_norm.continuousOn
      let R : ℝ := max 1 ‖wR‖
      have hR_nonneg : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
      let B_R : Set (Fin d → ℝ) := closedBall (0 : Fin d → ℝ) R
      have hU_sub_B : U ⊆ B_R := fun y hy ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact le_trans (hwR_max hy) (le_max_right _ _)
      have hB_compact : IsCompact B_R := isCompact_closedBall 0 R
      have hB_ne : B_R.Nonempty := ⟨0, mem_closedBall_self hR_nonneg⟩
      have hderiv_cont : Continuous (fun y ↦ ‖fderiv ℝ (rateField N κ) y‖) :=
        (hrate_c1.continuous_fderiv one_ne_zero).norm
      obtain ⟨wD, _, hwD_max⟩ := hB_compact.exists_isMaxOn hB_ne hderiv_cont.continuousOn
      let Kval : ℝ := max 1 ‖fderiv ℝ (rateField N κ) wD‖
      have hK_nonneg : 0 ≤ Kval := le_trans zero_le_one (le_max_left _ _)
      let K_B : ℝ≥0 := ⟨Kval, hK_nonneg⟩
      have hLip_B : LipschitzOnWith K_B (rateField N κ) B_R := by
        refine (convex_closedBall (0 : Fin d → ℝ) R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
          (f' := fun y ↦ fderiv ℝ (rateField N κ) y) ?_ ?_
        · intro y _
          exact (hrate_c1.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt
        · intro y hy
          exact NNReal.coe_le_coe.1 (le_trans (hwD_max hy) (le_max_right _ _))
      exact ⟨K_B, hLip_B.mono hU_sub_B⟩
    obtain ⟨K_unif, hLip_U⟩ := hex_unif_lip
    let τ₀ : ℝ := 1 / (2 * Lval)
    have hτ₀_pos : 0 < τ₀ := div_pos zero_lt_one (by linarith)
    let τ : ℝ := τ₀ / 2
    have hτ_pos : 0 < τ := half_pos hτ₀_pos
    have hstep_local : ∀ w ∈ K, ∃ α : ℝ → Fin d → ℝ,
        α 0 = w ∧ ∀ t ∈ Set.Icc (-τ₀) τ₀, HasDerivWithinAt α (rateField N κ (α t))
          (Set.Icc (-τ₀) τ₀) t := by
      intro w hw
      let t₀ : Set.Icc (-τ₀) τ₀ := ⟨0, ⟨by linarith, hτ₀_pos.le⟩⟩
      have hball_sub : closedBall w (1 : ℝ≥0) ⊆ U :=
        fun y hy ↦ ⟨w, hw, hy⟩
      have hpl : IsPicardLindelof (fun _ ↦ rateField N κ) t₀ w 1 0 L K_unif := by
        refine IsPicardLindelof.of_time_independent ?_ (hLip_U.mono hball_sub) ?_
        · intro y hy
          exact le_trans (hwL_max (hball_sub hy)) (le_max_right _ _)
        · have hmax : max (τ₀ - (0 : ℝ)) ((0 : ℝ) - (-τ₀)) = τ₀ := by
            simp
          rw [hmax]
          change Lval * τ₀ ≤ (1 : ℝ≥0) - (0 : ℝ≥0)
          have hinv : Lval * (1 / (2 * Lval)) = 1 / 2 := by
            field_simp [hL_pos.ne']
          change Lval * (1 / (2 * Lval)) ≤ 1 - 0
          rw [hinv]
          norm_num
      exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    intro z hz
    choose loc hloc0 hlocD using fun (w : K) ↦ hstep_local w.1 w.2
    have hloc_deriv : ∀ (w : K) (t : ℝ), t ∈ Set.Ioo (-τ₀) τ₀ →
        HasDerivAt (loc w) (rateField N κ (loc w t)) t := by
      intro w t ht
      exact (hlocD w t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hloc_end : ∀ (w : K), loc w τ ∈ K := by
      intro w
      refine hconf w.1 w.2 τ hτ_pos.le (loc w) ⟨hloc0 w, ?_, fun t ht ↦ ?_⟩ τ
        ⟨hτ_pos.le, le_rfl⟩
      · exact (HasDerivWithinAt.continuousOn fun t ht ↦ hlocD w t ht).mono
          (Set.Icc_subset_Icc (by linarith) (by dsimp [τ]; linarith))
      · exact hloc_deriv w t ⟨by linarith [ht.1], by dsimp [τ] at ht; linarith [ht.2]⟩
    let state : ℕ → K := Nat.rec ⟨z, hz⟩ fun _ prev ↦ ⟨loc prev τ, hloc_end prev⟩
    let piece : ℕ → ℝ → Fin d → ℝ := fun m s ↦ loc (state m) (s - (m : ℝ) * τ)
    have hpiece0 : ∀ m : ℕ, piece m ((m : ℝ) * τ) = (state m).1 := by
      intro m
      simp [piece, hloc0]
    have hpiece_end : ∀ m : ℕ, piece m (((m + 1 : ℕ) : ℝ) * τ) = (state (m + 1)).1 := by
      intro m
      have heq : (((m + 1 : ℕ) : ℝ) * τ - (m : ℝ) * τ) = τ := by push_cast; ring
      simp only [piece, heq]
      rfl
    let x : ℝ → Fin d → ℝ := fun t ↦
      if ht : t < 0 then piece 0 t else piece (Nat.floor (t / τ)) t
    have hx0 : x 0 = z := by
      have h0 : ¬ ((0 : ℝ) < 0) := lt_irrefl 0
      simp only [x, dite_eq_right h0, zero_div, Nat.floor_zero]
      simpa [state] using hpiece0 0
    have hpiece_deriv : ∀ m : ℕ, ∀ t : ℝ,
        t ∈ Set.Ioo ((m : ℝ) * τ - τ₀) ((m : ℝ) * τ + τ₀) →
        HasDerivAt (piece m) (rateField N κ (piece m t)) t := by
      intro m t ht
      have hshift : t - (m : ℝ) * τ ∈ Set.Ioo (-τ₀) τ₀ := by
        constructor <;> linarith [ht.1, ht.2]
      have hd := hloc_deriv (state m) (t - (m : ℝ) * τ) hshift
      have hsub : HasDerivAt (fun s : ℝ ↦ s - (m : ℝ) * τ) 1 t :=
        (hasDerivAt_id t).sub_const ((m : ℝ) * τ)
      have hcomp := hd.scomp t hsub
      rw [one_smul] at hcomp
      exact hcomp
    have hx_eq_piece_neg : ∀ t : ℝ, t < 0 → x t = piece 0 t := fun t ht ↦ by
      simp [x, ht]
    have hx_eq_piece_floor : ∀ m : ℕ, ∀ t : ℝ, (m : ℝ) * τ ≤ t → t < ((m : ℝ) + 1) * τ →
        x t = piece m t := by
      intro m t hlt_l hlt_r
      have h0 : ¬ (t < 0) := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) * τ := mul_nonneg (Nat.cast_nonneg m) hτ_pos.le
        linarith
      have hfloor : Nat.floor (t / τ) = m := by
        rw [Nat.floor_eq_iff (div_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg m) hτ_pos.le])
          hτ_pos.le)]
        constructor
        · exact (le_div_iff₀ hτ_pos).2 hlt_l
        · exact (div_lt_iff₀ hτ_pos).2 hlt_r
      simp [x, h0, hfloor]
    refine ⟨x, hx0, fun t ht ↦ ?_⟩
    let m := Nat.floor (t / τ)
    have hm_le : (m : ℝ) * τ ≤ t :=
      (le_div_iff₀ hτ_pos).1 (Nat.floor_le (div_nonneg ht hτ_pos.le))
    have ht_lt : t < ((m : ℝ) + 1) * τ :=
      (div_lt_iff₀ hτ_pos).1 (Nat.lt_floor_add_one (t / τ))
    rcases eq_or_lt_of_le hm_le with hm_eq | hm_gt
    · by_cases hm0 : m = 0
      · have ht0 : t = 0 := by rw [← hm_eq, hm0]; simp
        subst ht0
        have hev : x =ᶠ[𝓝 (0 : ℝ)] piece 0 := by
          rw [Filter.eventuallyEq_iff_exists_mem]
          refine ⟨Set.Ioo (-τ) τ, Ioo_mem_nhds (by linarith) hτ_pos, fun s hs ↦ ?_⟩
          by_cases hs0 : s < 0
          · exact hx_eq_piece_neg s hs0
          · push Not at hs0
            exact hx_eq_piece_floor 0 s (by simpa using hs0) (by simpa using hs.2)
        have hd0 := hpiece_deriv 0 0 ⟨by simp only [Nat.cast_zero, zero_mul, zero_sub]; linarith,
          by simp only [Nat.cast_zero, zero_mul, zero_add]; exact hτ₀_pos⟩
        rw [hev.eq_of_nhds]
        exact hd0.congr_of_eventuallyEq hev
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
        let t_junc : ℝ := ((k + 1 : ℕ) : ℝ) * τ
        have ht_eq_junc : t = t_junc := by
          dsimp [t_junc]
          rw [← hm_eq, hk]
        subst ht_eq_junc
        have ht_junc_lt : t_junc < (((k + 1 : ℕ) : ℝ) + 1) * τ := by
          dsimp [t_junc]
          linarith
        have hx_junc : x t_junc = (state (k + 1)).1 := by
          have := hx_eq_piece_floor (k + 1) t_junc le_rfl ht_junc_lt
          rw [this, hpiece0 (k + 1)]
        have hk_end : piece k t_junc = (state (k + 1)).1 := hpiece_end k
        have hderiv_l :
            HasDerivWithinAt x (rateField N κ (x t_junc)) (Set.Iic t_junc) t_junc := by
          have hev_l : x =ᶠ[𝓝[≤] t_junc] piece k := by
            rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
            refine ⟨τ / 2, half_pos hτ_pos, fun {s} hs hle ↦ ?_⟩
            rw [Real.dist_eq, abs_lt] at hs
            rw [Set.mem_Iic] at hle
            rcases eq_or_lt_of_le hle with rfl | hslt
            · rw [hx_junc, hk_end]
            · refine hx_eq_piece_floor k s ?_ ?_
              · have hs_gt : t_junc - τ / 2 < s := by linarith [hs.1]
                have hk_t : t_junc = ((k : ℝ) + 1) * τ := by dsimp [t_junc]; push_cast; ring
                linarith
              · have hk_t : t_junc = ((k : ℝ) + 1) * τ := by dsimp [t_junc]; push_cast; ring
                linarith
          have hk_t : t_junc = ((k : ℝ) + 1) * τ := by dsimp [t_junc]; push_cast; ring
          have hτ_eq : τ₀ = 2 * τ := by dsimp [τ]; ring
          have hd_k := hpiece_deriv k t_junc
            ⟨by rw [hk_t, hτ_eq]; linarith, by rw [hk_t, hτ_eq]; linarith⟩
          rw [hx_junc, ← hk_end]
          exact hd_k.hasDerivWithinAt.congr_of_eventuallyEq hev_l (by rw [hx_junc, hk_end])
        have hderiv_r :
            HasDerivWithinAt x (rateField N κ (x t_junc)) (Set.Ici t_junc) t_junc := by
          have hev_r : x =ᶠ[𝓝[≥] t_junc] piece (k + 1) := by
            rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
            refine ⟨τ / 2, half_pos hτ_pos, fun {s} hs hge ↦ ?_⟩
            rw [Real.dist_eq, abs_lt] at hs
            rw [Set.mem_Ici] at hge
            refine hx_eq_piece_floor (k + 1) s hge ?_
            have hk_t : t_junc = ((k + 1 : ℕ) : ℝ) * τ := rfl
            have hs_lt : s < t_junc + τ / 2 := by linarith [hs.2]
            have hadd : (((k + 1 : ℕ) : ℝ) + 1) * τ = t_junc + τ := by
              rw [hk_t]; ring
            linarith
          have hk1_eq : piece (k + 1) t_junc = x t_junc :=
            (hx_eq_piece_floor (k + 1) t_junc le_rfl ht_junc_lt).symm
          have hk_t : t_junc = ((k + 1 : ℕ) : ℝ) * τ := rfl
          have hd_k1 := hpiece_deriv (k + 1) t_junc
            ⟨by rw [hk_t]; linarith, by rw [hk_t]; linarith⟩
          rw [← hk1_eq]
          exact hd_k1.hasDerivWithinAt.congr_of_eventuallyEq hev_r hk1_eq.symm
        have hd_both := hderiv_l.union hderiv_r
        rw [Set.Iic_union_Ici] at hd_both
        exact hasDerivWithinAt_univ.1 hd_both
    · have hev : x =ᶠ[𝓝 t] piece m := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨Set.Ioo ((m : ℝ) * τ) (((m : ℝ) + 1) * τ), Ioo_mem_nhds hm_gt ht_lt,
          fun s hs ↦ hx_eq_piece_floor m s hs.1.le hs.2⟩
      have hτ_eq : τ₀ = 2 * τ := by dsimp [τ]; ring
      have hd := hpiece_deriv m t ⟨by linarith, by rw [hτ_eq]; linarith⟩
      rw [hev.eq_of_nhds]
      exact hd.congr_of_eventuallyEq hev

/-- Logarithmic confinement for weakly reversible mass-action systems (Theorem 3.1): if `d ≥ 1`,
the network is weakly reversible with positive rates `κ`, and `x₀ ∈ ℝ_{>0}^d`, then (a) there
exists a global forward solution from `x₀`, and (b) there exists `L ≥ 0` such that every global
forward solution `x` starting at `x₀` stays in `ℝ_{>0}^d` and satisfies `|ln (x t i)| ≤ L` for all
`t ≥ 0` and `i : Fin d`. -/
theorem weakly_reversible_log_confinement {d : ℕ} (hd : 1 ≤ d) {N : CRN d}
    (hWR : IsWeaklyReversible N) {κ : RxnIdx N → ℝ} (hκ : ∀ e, 0 < κ e)
    {x₀ : Fin d → ℝ} (hx₀ : InOpenOrthant x₀) :
    (∃ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x) ∧
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x →
      ∀ t : ℝ, 0 ≤ t → InOpenOrthant (x t) ∧ ∀ i : Fin d, |Real.log (x t i)| ≤ L := by
  obtain ⟨h, n, hn, r, c, j₀, hh0, _, hrj₀, hB1, hB2, hB3, hB4⟩ :=
    exists_barrier_data hd hWR hκ hx₀
  obtain ⟨_, _, _, hx₀_P, hP_int, hP_compact, hP_pos⟩ :=
    plateau_geometry hn hh0 r c j₀ x₀ hrj₀ hB1 hB2 hB4
  have hconf : ∀ z ∈ plateau r c j₀, ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → Fin d → ℝ,
      SolvesOnIcc N κ z T x → ∀ t ∈ Set.Icc 0 T, x t ∈ plateau r c j₀ :=
    fun z hzP T hT x hx ↦ plateau_confinement hn hh0 r c j₀ hrj₀ hB3 hP_int hzP hT hx
  have hex : ∃ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x :=
    exists_global_forward_of_compact_confinement hP_compact hconf x₀ hx₀_P
  have hL_ex : ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ plateau r c j₀, ∀ i : Fin d, |Real.log (z i)| ≤ L := by
    let g : (Fin d → ℝ) → ℝ := fun z ↦
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩) fun i ↦ |Real.log (z i)|
    have hcont : ContinuousOn g (plateau r c j₀) := by
      have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          ContinuousOn (fun z : Fin d → ℝ ↦ |Real.log (z i)|) (plateau r c j₀) :=
        fun i _ ↦ ((continuous_apply i).continuousOn.log fun z hz ↦ (hP_pos hz i).ne').abs
      exact ContinuousOn.finset_sup'_apply (Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩) hcoord
    obtain ⟨w, hwP, hw_max⟩ := hP_compact.exists_isMaxOn ⟨x₀, hx₀_P⟩ hcont
    let L := g w
    refine ⟨L, le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |Real.log (w i)|)
      (Finset.mem_univ ⟨0, hd⟩)), fun z hzP i ↦ ?_⟩
    exact le_trans (Finset.le_sup' (fun k ↦ |Real.log (z k)|) (Finset.mem_univ i)) (hw_max hzP)
  obtain ⟨L, hL0, hL_bound⟩ := hL_ex
  refine ⟨hex, L, hL0, fun x hx t ht ↦ ?_⟩
  have hxt_P := hconf x₀ hx₀_P t ht x (hx.solvesOnIcc t) t ⟨ht, le_rfl⟩
  exact ⟨hP_pos hxt_P, hL_bound (x t) hxt_P⟩

/-- Invariance of the stoichiometric compatibility class (Lemma 3.14): every global forward
solution `x` starting at `x₀` satisfies `x t - x₀ ∈ stoichSpan N` for all `t ≥ 0`. -/
theorem forward_solution_sub_mem_stoichSpan {d : ℕ} {N : CRN d} {κ : RxnIdx N → ℝ}
    {x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ} (hx : SolvesForward N κ x₀ x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t - x₀ ∈ stoichSpan N := by
  by_contra hnot
  let V := stoichSpan N
  have hex_dual : ∃ φ : (Fin d → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ V, φ v = 0) ∧ φ (x t - x₀) ≠ 0 := by
    obtain ⟨φ, hφ_ne, hφ_sub⟩ := Submodule.exists_le_ker_of_notMem hnot
    exact ⟨φ, fun v hv ↦ hφ_sub hv, hφ_ne⟩
  obtain ⟨φ, hφ_ann, hφ_ne⟩ := hex_dual
  have hcont_φ : Continuous (fun w : Fin d → ℝ ↦ φ w) :=
    LinearMap.continuous_of_finiteDimensional φ
  let fφ : (Fin d → ℝ) →L[ℝ] ℝ := ⟨φ, hcont_φ⟩
  have hderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun s ↦ fφ (x s)) 0 s := by
    intro s hs
    have hd := fφ.hasFDerivAt.comp_hasDerivAt s (hx.2 s hs.1)
    have h0 : fφ (rateField N κ (x s)) = 0 := hφ_ann _ (rateField_mem_stoichSpan N κ (x s))
    change HasDerivAt (fun s ↦ fφ (x s)) (fφ (rateField N κ (x s))) s at hd
    rwa [h0] at hd
  have hconst : fφ (x t) = fφ (x 0) := by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have h0_lt : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      exact (convex_Icc 0 t).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hfd := (hderiv s hs).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 t)
          rw [hfd.fderivWithin ((uniqueDiffOn_Icc h0_lt) s hs)]
          simp)
        ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
  have hdiff0 : φ (x t - x₀) = 0 := by
    rw [map_sub, ← hx.1]
    change fφ (x t) - fφ (x 0) = 0
    linarith
  exact hφ_ne hdiff0

/-- Common compact container in the positive orthant (Corollary 3.15): for a detailed balanced
mass-action system with positive rates and `x₀ ∈ ℝ_{>0}^d`, there exist `L ≥ 0` and `B > 0` such
that `K = [e^{-L}, e^L]^d ∩ (x₀ + S)` is compact, lies in `ℝ_{>0}^d`, admits a global forward
solution from `x₀`, traps every global forward solution from `x₀`, and bounds `‖rateField N κ w‖`
by `B` on `K`. -/
theorem exists_compact_class_container {d : ℕ} (hd : 1 ≤ d) {N : CRN d} {κ : RxnIdx N → ℝ}
    (hκ : ∀ e, 0 < κ e) {xStar : Fin d → ℝ} (hDB : IsDetailedBalanced N κ xStar)
    {x₀ : Fin d → ℝ} (hx₀ : InOpenOrthant x₀) :
    ∃ (L B : ℝ), 0 ≤ L ∧ 0 < B ∧
      let K : Set (Fin d → ℝ) := {w | (∀ i : Fin d, Real.exp (-L) ≤ w i ∧ w i ≤ Real.exp L) ∧
        w - x₀ ∈ stoichSpan N}
      (∃ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x) ∧
      (∀ x : ℝ → Fin d → ℝ, SolvesForward N κ x₀ x → ∀ t : ℝ, 0 ≤ t → x t ∈ K) ∧
      IsCompact K ∧
      (K ⊆ {w | InOpenOrthant w}) ∧
      (∀ w ∈ K, ‖rateField N κ w‖ ≤ B) := by
  have hWR : IsWeaklyReversible N := hDB.rev.isWeaklyReversible
  obtain ⟨hex, L, hL0, hbound⟩ := weakly_reversible_log_confinement hd hWR hκ hx₀
  let K : Set (Fin d → ℝ) :=
    {w | (∀ i : Fin d, Real.exp (-L) ≤ w i ∧ w i ≤ Real.exp L) ∧ w - x₀ ∈ stoichSpan N}
  have hbox_compact : IsCompact
      {w : Fin d → ℝ | ∀ i : Fin d, Real.exp (-L) ≤ w i ∧ w i ≤ Real.exp L} := by
    have heq : {w : Fin d → ℝ | ∀ i : Fin d, Real.exp (-L) ≤ w i ∧ w i ≤ Real.exp L} =
        Set.pi Set.univ fun _ ↦ Set.Icc (Real.exp (-L)) (Real.exp L) := by
      ext w; simp [Pi.le_def, forall_and]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcoset_closed : IsClosed {w : Fin d → ℝ | w - x₀ ∈ stoichSpan N} := by
    have hclosed_span : IsClosed (stoichSpan N : Set (Fin d → ℝ)) :=
      (stoichSpan N).isClosed_of_finiteDimensional
    exact hclosed_span.preimage (continuous_id.sub continuous_const)
  have hK_compact : IsCompact K := hbox_compact.inter_right hcoset_closed
  have hK_pos : K ⊆ {w | InOpenOrthant w} := fun w hw i ↦
    lt_of_lt_of_le (Real.exp_pos (-L)) (hw.1 i).1
  have hK_nonempty : K.Nonempty := by
    obtain ⟨x, hx⟩ := hex
    have hx_mem : x 0 ∈ K := by
      have ⟨hpos, hlog⟩ := hbound x hx 0 le_rfl
      refine ⟨fun i ↦ ?_, by rw [hx.1, sub_self]; exact (stoichSpan N).zero_mem⟩
      have h1 := abs_le.1 (hlog i)
      refine ⟨?_, ?_⟩
      · calc Real.exp (-L) ≤ Real.exp (Real.log (x 0 i)) := Real.exp_le_exp.2 h1.1
          _ = x 0 i := Real.exp_log (hpos i)
      · calc x 0 i = Real.exp (Real.log (x 0 i)) := (Real.exp_log (hpos i)).symm
          _ ≤ Real.exp L := Real.exp_le_exp.2 h1.2
    exact ⟨x 0, hx_mem⟩
  have hrate_cont : Continuous (rateField N κ) := by
    rw [continuous_pi_iff]
    intro i
    simp only [rateField_apply, xPow_def]
    fun_prop
  obtain ⟨wB, _, hwB_max⟩ := hK_compact.exists_isMaxOn hK_nonempty
    hrate_cont.norm.continuousOn
  let B : ℝ := max 1 ‖rateField N κ wB‖
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨L, B, hL0, hB_pos, hex, fun x hx t ht ↦ ?_, hK_compact, hK_pos,
    fun w hw ↦ le_trans (hwB_max hw) (le_max_right _ _)⟩
  have ⟨hpos, hlog⟩ := hbound x hx t ht
  refine ⟨fun i ↦ ?_, forward_solution_sub_mem_stoichSpan hx ht⟩
  have h1 := abs_le.1 (hlog i)
  refine ⟨?_, ?_⟩
  · calc Real.exp (-L) ≤ Real.exp (Real.log (x t i)) := Real.exp_le_exp.2 h1.1
      _ = x t i := Real.exp_log (hpos i)
  · calc x t i = Real.exp (Real.log (x t i)) := (Real.exp_log (hpos i)).symm
      _ ≤ Real.exp L := Real.exp_le_exp.2 h1.2

end

end Papers.arxiv_2610_30808
