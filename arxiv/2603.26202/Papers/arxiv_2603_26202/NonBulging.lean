module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Potthink, Jasmin Raissy, "Non-bulging
   Fatou components for transcendental skew-products", arXiv:2603.26202,
   https://arxiv.org/abs/2603.26202v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26202.OrbitRecord
public import Papers.arxiv_2603_26202.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2603_26202.Approximation
import Papers.arxiv_2603_26202.RungeConstruction
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Non-Bulging Fatou Components, Oscillating Perturbations, and Basin at Infinity

This module formalizes the oscillating perturbation limit (Lemma 3.3), the main Julia-set and
non-bulging theorems (Theorem 1.1 and Corollary 1.2), the concrete Herman--Baker wandering-domain
witness, and the polynomial basin-at-infinity counterexample to automatic bulging (Example 3.5) of
Potthink and Raissy, *Non-bulging Fatou components for transcendental skew-products*
(`arXiv:2603.26202v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_26202.exists_oscillating_perturbation`:
  Lemma 3.3: limiting entire perturbation $h$ with one sequence of orbits diverging at step
  $n_k + 1$ and another staying inside the unit disc.
- `Papers.arxiv_2603_26202.exists_entire_mem_juliaSet_linearSkewProduct`:
  Theorem 1.1: for nonconstant entire $f, g$ with $g(0) = 0$ and any $z_0 \in \mathbb{C}$ with an
  unbounded $f$-orbit subsequence, there is an entire $h$ placing $(z_0, 0)$ in all three Julia
  sets of $F_h$.
- `Papers.arxiv_2603_26202.exists_entire_not_bulging_linearSkewProduct`:
  Corollary 1.2: any Fatou component $U$ of $f$ containing an unbounded orbit point $z_0$ admits
  an entire $h$ such that $U$ does not bulge in $\widehat{\mathbb{C}^2}$, $\mathbf{P}_2\mathbb{C}$,
  or $(\widehat{\mathbb{C}})^2$.
- `Papers.arxiv_2603_26202.exists_entire_not_bulging_herman_baker_wanderingDomain`:
  concrete intended-domain witness combining the Herman--Baker wandering domain for
  $f(z) = z + e^{-z} - 1 + 2\pi\mathrm{i}$ and $g(w) = w / 2$ with non-bulging in all three
  compactifications.
- `Papers.arxiv_2603_26202.isFatouComponent_basinAtInfinity_sq`,
  `Papers.arxiv_2603_26202.not_bulging_polynomialSkewProduct_basinAtInfinity`:
  Example 3.5: polynomial skew-product $F(z, w) = (z^2 - w z^3, \lambda w)$ ($0 < \lambda < 1$)
  whose basin at infinity fails to bulge in all three compactifications.

## Source correspondence

Corresponds to `main_wd-final.tex` (arXiv:2603.26202v1):
- Theorem 1.1 (`\label{THEOREM:NONBULGING}`, lines 178--183 & 369--431):
  `exists_entire_mem_juliaSet_linearSkewProduct`.
- Corollary 1.2 (`\label{COROLLARY:NONBULGING}`, lines 190--193):
  `exists_entire_not_bulging_linearSkewProduct`.
- Lemma 3.3 (`\label{PROOF:OSC:LEMMA1}`, lines 380--390 & 571--650):
  `exists_oscillating_perturbation`.
- Example 3.5 (`\label{EXAMPLE:basininfinity}`, lines 657--705):
  `isFatouComponent_basinAtInfinity_sq`, `not_bulging_polynomialSkewProduct_basinAtInfinity`.

## Formalization Notes

None (the inductive nonconstancy repair in Lemma 3.4 is documented in `RungeConstruction.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2603_26202

open Bornology Filter Function Metric Set Topology
open scoped ContDiff ENNReal NNReal Real

/-! ### Part 1: Limiting Oscillating Perturbation (Lemma 3.3) -/

section OscillatingPerturbation

private lemma geomH_subset_of_le {f : ℂ → ℂ} {z₀ : ℂ} {n : ℕ → ℕ}
    {δTilde δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < δTilde k)
    (hδT_anti : Antitone δTilde)
    (hδT_succ : ∀ k, δTilde k < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4)
    {a b : ℕ} (hab : a ≤ b) :
    geomH f z₀ n δ a ⊆ geomH f z₀ n δ b := by
  induction hab with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    exact ih.trans ((geomH_subset_interior_geomH_succ hδ_pos hδ_lt hδT_anti hδT_succ m).trans
      interior_subset)

private lemma diff_seq_eq_telescoping (hSeq : ℕ → ℂ → ℂ) (m d : ℕ) (z : ℂ) :
    hSeq (m + d) z = hSeq m z + ∑ i ∈ Finset.range d, (hSeq (m + i + 1) z - hSeq (m + i) z) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

private lemma tsum_half_pow_shift (r : ℕ) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (r + i + 1)) = (1 / 2 : ℝ) ^ r := by
  have hrew : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (r + i + 1)) =
      fun i : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1) * (1 / 2 : ℝ) ^ i := by
    funext i
    rw [show r + i + 1 = (r + 1) + i by omega, pow_add]
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [pow_succ']
  ring

/-- **Limiting oscillating perturbation (Lemma 3.3)**: given entire $f, g$ with $g$ nonconstant,
$g(0) = 0$, and a record subsequence $(n_k)_{k \in \mathbb{N}}$ with $\|f^{[n_k]}(z_0)\| \to
\infty$, there exist an entire function $h : \mathbb{C} \to \mathbb{C}$ and nonzero sequences
$(w_k), (\widetilde{w}_k) \to 0$ with $\|g^{[n_k+1]}(w_k)\| < 1$,
$\|g^{[n_k+1]}(\widetilde{w}_k)\| < 1$, $\|\pi_z(F_h^{[n_k+1]}(z_0, w_k))\| \ge k$, and
$\|\pi_z(F_h^{[n_k+1]}(z_0, \widetilde{w}_k))\| \le 1$ for all $k \ge 1$. -/
theorem exists_oscillating_perturbation {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂) (hg0 : g 0 = 0)
    {z₀ : ℂ} {n : ℕ → ℕ} (hn0 : n 0 = 0) (hn_strict : StrictMono n)
    (hrec : ∀ k : ℕ, ∀ j < n k, ‖f^[j] z₀‖ < ‖f^[n k] z₀‖)
    (hesc : Tendsto (fun k ↦ ‖f^[n k] z₀‖) atTop atTop) :
    ∃ (h : ℂ → ℂ) (w wTilde : ℕ → ℂ),
      Differentiable ℂ h ∧
      (∀ k, w k ≠ 0 ∧ wTilde k ≠ 0) ∧
      Tendsto w atTop (𝓝 0) ∧
      Tendsto wTilde atTop (𝓝 0) ∧
      (∀ k ≥ 1,
        ‖g^[n k + 1] (w k)‖ < 1 ∧
        ‖g^[n k + 1] (wTilde k)‖ < 1 ∧
        (k : ℝ) ≤ ‖projZ ((linearSkewProduct f g h)^[n k + 1] !₂[z₀, w k])‖ ∧
        ‖projZ ((linearSkewProduct f g h)^[n k + 1] !₂[z₀, wTilde k])‖ ≤ 1) := by
  have hesc_cob : Tendsto (fun k ↦ f^[n k] z₀) atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp hesc
  have hinj := injective_iterate_of_tendsto_cobounded hesc_cob
  obtain ⟨δTilde, hδT_pos, hδT_lt1, hδT_half, hδT_succ, hδT_prev⟩ :=
    exists_deltaTilde hn0 hn_strict hrec
  have hδT_anti := deltaTilde_antitone hδT_pos hδT_half
  obtain ⟨hSeq, w, wTilde, R, δ, hh_diff, _, hw_ne, hR_pos, hδ_prop, hstep⟩ :=
    oscillation_inductive_construction hf hg hg_nc hg0 hn0 hn_strict hinj
      hδT_pos hδT_anti hδT_succ hδT_prev
  have hH_sub := geomH_subset_interior_geomH_succ
    (fun k ↦ (hδ_prop k).1) (fun k ↦ (hδ_prop k).2.2) hδT_anti hδT_succ
  have hH_mono : ∀ {a b : ℕ}, a ≤ b → geomH f z₀ n δ a ⊆ geomH f z₀ n δ b :=
    fun hab ↦ geomH_subset_of_le (fun k ↦ (hδ_prop k).1) (fun k ↦ (hδ_prop k).2.2)
      hδT_anti hδT_succ hab
  have hH_cov := iUnion_interior_geomH_eq_univ
    (fun k ↦ (hδ_prop k).1) (fun k ↦ (hδ_prop k).2.2) hδT_lt1 hδT_anti hδT_succ hesc
  have hstep_bound_inf : ∀ j : ℕ, ∀ z ∈ geomH f z₀ n δ (j + 1),
      ∀ r ≤ j + 1, ‖hSeq (j + 1) z - hSeq j z‖ ≤ (1 / 2 : ℝ) ^ (j + 2) * δ r := by
    intro j z hz r hr
    have h1 : 1 ≤ j + 1 := Nat.le_add_left 1 j
    have hz_cb : z ∈ closedBall 0 (‖f^[n (j + 1)] z₀‖ - 2 * δ (j + 1)) := by
      simpa [geomH_succ] using hz
    have hlt := (hstep (j + 1) h1).2.2.2.2.2.2.2.2.1 z hz_cb
    have hinf_le :
        (Finset.range ((j + 1) + 1)).inf' Finset.nonempty_range_add_one δ ≤ δ r :=
      Finset.inf'_le δ (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    have hmul : (1 / 2 : ℝ) ^ ((j + 1) + 1) *
        ((Finset.range ((j + 1) + 1)).inf' Finset.nonempty_range_add_one δ) ≤
        (1 / 2 : ℝ) ^ (j + 2) * δ r := by
      have hpow_eq : (1 / 2 : ℝ) ^ ((j + 1) + 1) = (1 / 2 : ℝ) ^ (j + 2) := by ring
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_left hinf_le (by positivity)
    exact hlt.le.trans hmul
  have hstep_bound_one : ∀ j : ℕ, ∀ z ∈ geomH f z₀ n δ (j + 1),
      ‖hSeq (j + 1) z - hSeq j z‖ ≤ (1 / 2 : ℝ) ^ (j + 2) := by
    intro j z hz
    have hb := hstep_bound_inf j z hz 0 (Nat.zero_le _)
    have hδ0_le : δ 0 ≤ 1 := (hδ_prop 0).2.1.le.trans (by norm_num)
    exact hb.trans (mul_le_of_le_one_right (by positivity) hδ0_le)
  have hsummable_all : ∀ z : ℂ, Summable (fun j : ℕ ↦ hSeq (j + 1) z - hSeq j z) := by
    intro z
    have hz_univ : z ∈ (⋃ k, interior (geomH f z₀ n δ k)) := by rw [hH_cov]; trivial
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz_univ
    rw [← summable_nat_add_iff m]
    refine Summable.of_norm_bounded
      (g := fun i : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2) * (1 / 2 : ℝ) ^ i)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun i ↦ ?_
    have hz_mi : z ∈ geomH f z₀ n δ (m + i + 1) :=
      hH_mono (by omega : m ≤ m + i + 1) (interior_subset hm)
    have hb := hstep_bound_one (m + i) z hz_mi
    rw [show m + i + 2 = (m + 2) + i by omega, pow_add] at hb
    simpa [Nat.add_comm i m] using hb
  let h : ℂ → ℂ := fun z ↦ hSeq 0 z + ∑' j : ℕ, (hSeq (j + 1) z - hSeq j z)
  have hh_decomp : ∀ (m : ℕ) (z : ℂ),
      h z = hSeq m z + ∑' i : ℕ, (hSeq (m + i + 1) z - hSeq (m + i) z) := by
    intro m z
    dsimp [h]
    rw [← (hsummable_all z).sum_add_tsum_nat_add m, ← add_assoc]
    have htel := diff_seq_eq_telescoping hSeq 0 m z
    simp only [Nat.zero_add] at htel
    rw [← htel]
    simp only [Nat.add_comm _ m]
  have hh_tail_inf : ∀ (m r : ℕ), r ≤ m + 1 → ∀ z ∈ geomH f z₀ n δ m,
      ‖h z - hSeq m z‖ ≤ (1 / 2 : ℝ) ^ (m + 1) * δ r := by
    intro m r hr z hz
    rw [hh_decomp m z, add_sub_cancel_left]
    have hsum_m : Summable (fun i : ℕ ↦ hSeq (m + i + 1) z - hSeq (m + i) z) := by
      simpa [Nat.add_comm _ m] using (summable_nat_add_iff m).mpr (hsummable_all z)
    have hg_sum : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (m + i + 2) * δ r) := by
      have hrew : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (m + i + 2) * δ r) =
          fun i : ℕ ↦ ((1 / 2 : ℝ) ^ (m + 2) * δ r) * (1 / 2 : ℝ) ^ i := by
        funext i
        rw [show m + i + 2 = (m + 2) + i by omega, pow_add]
        ring
      rw [hrew]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : ‖∑' i : ℕ, (hSeq (m + i + 1) z - hSeq (m + i) z)‖ ≤
        ∑' i : ℕ, (1 / 2 : ℝ) ^ (m + i + 2) * δ r := by
      refine (norm_tsum_le_tsum_norm hsum_m.norm).trans (hsum_m.norm.tsum_mono hg_sum ?_)
      intro i
      have hz_mi : z ∈ geomH f z₀ n δ (m + i + 1) := hH_mono (by omega) hz
      exact hstep_bound_inf (m + i) z hz_mi r (hr.trans (by omega))
    have htsum_eq : (∑' i : ℕ, (1 / 2 : ℝ) ^ (m + i + 2) * δ r) = (1 / 2 : ℝ) ^ (m + 1) * δ r := by
      rw [tsum_mul_right, show (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (m + i + 2)) =
        fun i : ℕ ↦ (1 / 2 : ℝ) ^ ((m + 1) + i + 1) by funext i; congr 1; omega,
        tsum_half_pow_shift]
    exact hle.trans_eq htsum_eq
  have hh_conv : ∀ m : ℕ, TendstoUniformlyOn hSeq h atTop (geomH f z₀ n δ m) := by
    intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.mpr ⟨max m N, fun k hk z hz ↦ ?_⟩
    have hkm : m ≤ k := (le_max_left m N).trans hk
    have hkN : N ≤ k := (le_max_right m N).trans hk
    have hz_k : z ∈ geomH f z₀ n δ k := hH_mono hkm hz
    rw [dist_comm, dist_eq_norm]
    have h1 := hh_tail_inf k 0 (Nat.zero_le _) z hz_k
    have hδ0_le : δ 0 ≤ 1 := (hδ_prop 0).2.1.le.trans (by norm_num)
    have h2 : ‖h z - hSeq k z‖ ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      h1.trans (mul_le_of_le_one_right (by positivity) hδ0_le)
    rw [norm_sub_rev] at h2
    have h3 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have hh_entire : Differentiable ℂ h :=
    differentiable_of_tendstoUniformlyOn_compact_exhaustion hH_sub hH_cov hh_diff hh_conv
  have hw_tendsto : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hstep k hk).1.le⟩)
      tendsto_one_div_atTop_nhds_zero_nat
  have hwTilde_tendsto : Tendsto wTilde atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun k hk ↦ (hstep k hk).2.1.le⟩)
      tendsto_one_div_atTop_nhds_zero_nat
  refine ⟨h, w, wTilde, hh_entire, hw_ne, hw_tendsto, hwTilde_tendsto, fun k hk ↦ ?_⟩
  obtain ⟨_, _, hg_lt, _, _, hΔ₁_sub, hΔ₂_sub, _, hdiff_hk, hval_w, hval_wT, hpert_k, hf_osc⟩ :=
    hstep k hk
  have hg_w_nk1 : ‖g^[n k + 1] (w k)‖ < 1 := (hg_lt (n k + 1) (le_refl _)).1
  have hg_wT_nk1 : ‖g^[n k + 1] (wTilde k)‖ < 1 := (hg_lt (n k + 1) (le_refl _)).2
  have hg_w_nk : ‖g^[n k] (w k)‖ < 1 := (hg_lt (n k) (Nat.le_succ _)).1
  have hg_wT_nk : ‖g^[n k] (wTilde k)‖ < 1 := (hg_lt (n k) (Nat.le_succ _)).2
  have hclose_H : ∀ z ∈ closedBall 0 (‖f^[n k] z₀‖ - 2 * δ k),
      ‖hSeq (k - 1) z - h z‖ < δ k := by
    intro z hz
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have hz_H : z ∈ geomH f z₀ n δ (m + 1) := by simpa [geomH_succ] using hz
    have h1 : ‖hSeq (m + 1) z - hSeq m z‖ < (1 / 2 : ℝ) ^ (m + 2) * δ (m + 1) := by
      have hlt := hdiff_hk z hz
      have hinf_le :
          (Finset.range ((m + 1) + 1)).inf' Finset.nonempty_range_add_one δ ≤ δ (m + 1) :=
        Finset.inf'_le δ (Finset.mem_range.mpr (Nat.lt_succ_self _))
      have hmul : (1 / 2 : ℝ) ^ ((m + 1) + 1) *
          ((Finset.range ((m + 1) + 1)).inf' Finset.nonempty_range_add_one δ) ≤
          (1 / 2 : ℝ) ^ (m + 2) * δ (m + 1) := by
        have hpow_eq : (1 / 2 : ℝ) ^ ((m + 1) + 1) = (1 / 2 : ℝ) ^ (m + 2) := by ring
        rw [hpow_eq]
        exact mul_le_mul_of_nonneg_left hinf_le (by positivity)
      exact hlt.trans_le hmul
    have h2 : ‖h z - hSeq (m + 1) z‖ ≤ (1 / 2 : ℝ) ^ (m + 2) * δ (m + 1) :=
      hh_tail_inf (m + 1) (m + 1) (Nat.le_succ _) z hz_H
    have htri := norm_add_le (hSeq m z - hSeq (m + 1) z) (hSeq (m + 1) z - h z)
    rw [norm_sub_rev (hSeq m z) (hSeq (m + 1) z), norm_sub_rev (hSeq (m + 1) z) (h z)] at htri
    have heq : (hSeq m z - hSeq (m + 1) z) + (hSeq (m + 1) z - h z) = hSeq m z - h z := by ring
    rw [heq] at htri
    have hpow_le : (1 / 2 : ℝ) ^ (m + 2) + (1 / 2 : ℝ) ^ (m + 2) ≤ 1 := by
      have hp : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at hp
      linarith
    have hδ_pos := (hδ_prop (m + 1)).1
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    nlinarith
  obtain ⟨hw_in_Δ, hwT_in_ΔT⟩ := hpert_k h hh_entire hclose_H
  let ζ_prev : ℂ := projZ ((linearSkewProduct f g (hSeq (k - 1)))^[n k] !₂[z₀, w k])
  let ζ_cur : ℂ := projZ ((linearSkewProduct f g h)^[n k] !₂[z₀, w k])
  let ζT_prev : ℂ := projZ ((linearSkewProduct f g (hSeq (k - 1)))^[n k] !₂[z₀, wTilde k])
  let ζT_cur : ℂ := projZ ((linearSkewProduct f g h)^[n k] !₂[z₀, wTilde k])
  have hζ_mem_Δ : ζ_cur ∈ closedBall ζ_prev (R k) := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hw_in_Δ.le
  have hζ_prev_Δ : ζ_prev ∈ closedBall ζ_prev (R k) := mem_closedBall_self (hR_pos k).1.le
  have hζ_mem_H : ζ_cur ∈ geomH f z₀ n δ (k + 1) :=
    (geomD_subset_geomH (fun j ↦ (hδ_prop j).1) (fun j ↦ (hδ_prop j).2.2)
      hδT_anti hδT_succ (Nat.lt_succ_self k)).trans interior_subset (hΔ₁_sub hζ_mem_Δ)
  have hζT_mem_ΔT : ζT_cur ∈ closedBall ζT_prev (R k) := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hwT_in_ΔT.le
  have hζT_prev_ΔT : ζT_prev ∈ closedBall ζT_prev (R k) := mem_closedBall_self (hR_pos k).1.le
  have hζT_mem_H : ζT_cur ∈ geomH f z₀ n δ (k + 1) :=
    (geomD_subset_geomH (fun j ↦ (hδ_prop j).1) (fun j ↦ (hδ_prop j).2.2)
      hδT_anti hδT_succ (Nat.lt_succ_self k)).trans interior_subset (hΔ₂_sub hζT_mem_ΔT)
  have hδk1_le : (1 / 2 : ℝ) ^ (k + 1) * δ (k + 1) < 1 / 3 := by
    have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hδ_lt := (hδ_prop (k + 1)).2.1
    have hδ_pos := (hδ_prop (k + 1)).1
    nlinarith
  have hw_dist : ‖projZ ((linearSkewProduct f g h)^[n k + 1] !₂[z₀, w k]) - ((k : ℂ) + 1)‖ < 1 := by
    rw [projZ_linearSkewProduct_iterate_step]
    change ‖(f ζ_cur + g^[n k] (w k) * h ζ_cur) - ((k : ℂ) + 1)‖ < 1
    have hdecomp : (f ζ_cur + g^[n k] (w k) * h ζ_cur) - ((k : ℂ) + 1) =
        (f ζ_cur - f ζ_prev) +
        g^[n k] (w k) * (hSeq k ζ_cur + (g^[n k] (w k))⁻¹ * (f ζ_prev - ((k : ℂ) + 1))) +
        g^[n k] (w k) * (h ζ_cur - hSeq k ζ_cur) := by
      have hgm_ne := (hstep k hk).2.2.2.1
      field_simp [hgm_ne]
      ring
    rw [hdecomp]
    have ht1 : ‖f ζ_cur - f ζ_prev‖ < 1 / 3 :=
      hf_osc ζ_cur ζ_prev (Or.inl ⟨hζ_mem_Δ, hζ_prev_Δ⟩)
    have ht2 : ‖g^[n k] (w k) *
        (hSeq k ζ_cur + (g^[n k] (w k))⁻¹ * (f ζ_prev - ((k : ℂ) + 1)))‖ < 1 / 3 := by
      rw [norm_mul]
      have hval := hval_w ζ_cur hζ_mem_Δ
      calc ‖g^[n k] (w k)‖ * ‖hSeq k ζ_cur + (g^[n k] (w k))⁻¹ * (f ζ_prev - ((k : ℂ) + 1))‖
          ≤ 1 * ‖hSeq k ζ_cur + (g^[n k] (w k))⁻¹ * (f ζ_prev - ((k : ℂ) + 1))‖ :=
            mul_le_mul_of_nonneg_right hg_w_nk.le (norm_nonneg _)
        _ < 1 / 3 := by linarith
    have ht3 : ‖g^[n k] (w k) * (h ζ_cur - hSeq k ζ_cur)‖ < 1 / 3 := by
      rw [norm_mul]
      have htail1 := hstep_bound_inf k ζ_cur hζ_mem_H (k + 1) (le_refl _)
      have htail2 := hh_tail_inf (k + 1) (k + 1) (Nat.le_succ _) ζ_cur hζ_mem_H
      rw [show k + 1 + 1 = k + 2 by omega] at htail2
      have htail : ‖h ζ_cur - hSeq k ζ_cur‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * δ (k + 1) := by
        have htri := norm_add_le (h ζ_cur - hSeq (k + 1) ζ_cur) (hSeq (k + 1) ζ_cur - hSeq k ζ_cur)
        have heq : (h ζ_cur - hSeq (k + 1) ζ_cur) + (hSeq (k + 1) ζ_cur - hSeq k ζ_cur) =
            h ζ_cur - hSeq k ζ_cur := by ring
        rw [heq] at htri
        have hpow : (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ']
          ring
        calc ‖h ζ_cur - hSeq k ζ_cur‖
            ≤ ‖h ζ_cur - hSeq (k + 1) ζ_cur‖ + ‖hSeq (k + 1) ζ_cur - hSeq k ζ_cur‖ := htri
          _ ≤ (1 / 2 : ℝ) ^ (k + 2) * δ (k + 1) + (1 / 2 : ℝ) ^ (k + 2) * δ (k + 1) :=
              add_le_add htail2 htail1
          _ = (1 / 2 : ℝ) ^ (k + 1) * δ (k + 1) := by rw [← add_mul, hpow]
      calc ‖g^[n k] (w k)‖ * ‖h ζ_cur - hSeq k ζ_cur‖
          ≤ 1 * ((1 / 2 : ℝ) ^ (k + 1) * δ (k + 1)) :=
            mul_le_mul hg_w_nk.le htail (norm_nonneg _) zero_le_one
        _ < 1 / 3 := by linarith
    have htri1 := norm_add_le
      ((f ζ_cur - f ζ_prev) +
        g^[n k] (w k) * (hSeq k ζ_cur + (g^[n k] (w k))⁻¹ * (f ζ_prev - ((k : ℂ) + 1))))
      (g^[n k] (w k) * (h ζ_cur - hSeq k ζ_cur))
    have htri2 := norm_add_le (f ζ_cur - f ζ_prev)
      (g^[n k] (w k) * (hSeq k ζ_cur + (g^[n k] (w k))⁻¹ * (f ζ_prev - ((k : ℂ) + 1))))
    linarith
  have hw_ge_k : (k : ℝ) ≤ ‖projZ ((linearSkewProduct f g h)^[n k + 1] !₂[z₀, w k])‖ := by
    have htri := norm_sub_norm_le ((k : ℂ) + 1)
      (projZ ((linearSkewProduct f g h)^[n k + 1] !₂[z₀, w k]))
    rw [norm_sub_rev] at htri
    have hk1_norm : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hwT_le_one : ‖projZ ((linearSkewProduct f g h)^[n k + 1] !₂[z₀, wTilde k])‖ ≤ 1 := by
    rw [projZ_linearSkewProduct_iterate_step]
    change ‖f ζT_cur + g^[n k] (wTilde k) * h ζT_cur‖ ≤ 1
    have hdecomp : f ζT_cur + g^[n k] (wTilde k) * h ζT_cur =
        (f ζT_cur - f ζT_prev) +
        g^[n k] (wTilde k) * (hSeq k ζT_cur + (g^[n k] (wTilde k))⁻¹ * f ζT_prev) +
        g^[n k] (wTilde k) * (h ζT_cur - hSeq k ζT_cur) := by
      have hgm_ne := (hstep k hk).2.2.2.2.1
      field_simp [hgm_ne]
      ring
    rw [hdecomp]
    have ht1 : ‖f ζT_cur - f ζT_prev‖ < 1 / 3 :=
      hf_osc ζT_cur ζT_prev (Or.inr ⟨hζT_mem_ΔT, hζT_prev_ΔT⟩)
    have ht2 : ‖g^[n k] (wTilde k) *
        (hSeq k ζT_cur + (g^[n k] (wTilde k))⁻¹ * f ζT_prev)‖ < 1 / 3 := by
      rw [norm_mul]
      have hval := hval_wT ζT_cur hζT_mem_ΔT
      calc ‖g^[n k] (wTilde k)‖ * ‖hSeq k ζT_cur + (g^[n k] (wTilde k))⁻¹ * f ζT_prev‖
          ≤ 1 * ‖hSeq k ζT_cur + (g^[n k] (wTilde k))⁻¹ * f ζT_prev‖ :=
            mul_le_mul_of_nonneg_right hg_wT_nk.le (norm_nonneg _)
        _ < 1 / 3 := by linarith
    have ht3 : ‖g^[n k] (wTilde k) * (h ζT_cur - hSeq k ζT_cur)‖ < 1 / 3 := by
      rw [norm_mul]
      have htail1 := hstep_bound_inf k ζT_cur hζT_mem_H (k + 1) (le_refl _)
      have htail2 := hh_tail_inf (k + 1) (k + 1) (Nat.le_succ _) ζT_cur hζT_mem_H
      rw [show k + 1 + 1 = k + 2 by omega] at htail2
      have htail : ‖h ζT_cur - hSeq k ζT_cur‖ ≤ (1 / 2 : ℝ) ^ (k + 1) * δ (k + 1) := by
        have htri := norm_add_le (h ζT_cur - hSeq (k + 1) ζT_cur)
          (hSeq (k + 1) ζT_cur - hSeq k ζT_cur)
        have heq : (h ζT_cur - hSeq (k + 1) ζT_cur) + (hSeq (k + 1) ζT_cur - hSeq k ζT_cur) =
            h ζT_cur - hSeq k ζT_cur := by ring
        rw [heq] at htri
        have hpow : (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ']
          ring
        calc ‖h ζT_cur - hSeq k ζT_cur‖
            ≤ ‖h ζT_cur - hSeq (k + 1) ζT_cur‖ + ‖hSeq (k + 1) ζT_cur - hSeq k ζT_cur‖ := htri
          _ ≤ (1 / 2 : ℝ) ^ (k + 2) * δ (k + 1) + (1 / 2 : ℝ) ^ (k + 2) * δ (k + 1) :=
              add_le_add htail2 htail1
          _ = (1 / 2 : ℝ) ^ (k + 1) * δ (k + 1) := by rw [← add_mul, hpow]
      calc ‖g^[n k] (wTilde k)‖ * ‖h ζT_cur - hSeq k ζT_cur‖
          ≤ 1 * ((1 / 2 : ℝ) ^ (k + 1) * δ (k + 1)) :=
            mul_le_mul hg_wT_nk.le htail (norm_nonneg _) zero_le_one
        _ < 1 / 3 := by linarith
    have htri1 := norm_add_le
      ((f ζT_cur - f ζT_prev) +
        g^[n k] (wTilde k) * (hSeq k ζT_cur + (g^[n k] (wTilde k))⁻¹ * f ζT_prev))
      (g^[n k] (wTilde k) * (h ζT_cur - hSeq k ζT_cur))
    have htri2 := norm_add_le (f ζT_cur - f ζT_prev)
      (g^[n k] (wTilde k) * (hSeq k ζT_cur + (g^[n k] (wTilde k))⁻¹ * f ζT_prev))
    linarith
  exact ⟨hg_w_nk1, hg_wT_nk1, hw_ge_k, hwT_le_one⟩

end OscillatingPerturbation

/-! ### Part 2: Main Julia-Set and Non-Bulging Theorems (Theorem 1.1 and Corollary 1.2) -/

section MainNonBulgingTheorems

/-- **Theorem 1.1**: let $f, g : \mathbb{C} \to \mathbb{C}$ be nonconstant entire functions with
$g(0) = 0$, and suppose $z_0 \in \mathbb{C}$ has a subsequence of iterates $f^{[m_k]}(z_0) \to
\infty$. Then there exists an entire function $h : \mathbb{C} \to \mathbb{C}$ such that
$(z_0, 0)$ belongs to the Julia set of $F_h(z, w) = (f(z) + w h(z), g(w))$ with respect to all
three compactifications $\widehat{\mathbb{C}^2}$, $\mathbf{P}_2\mathbb{C}$, and
$(\widehat{\mathbb{C}})^2$. -/
theorem exists_entire_mem_juliaSet_linearSkewProduct {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂) (hg0 : g 0 = 0)
    {z₀ : ℂ} {m : ℕ → ℕ}
    (hesc : Tendsto (fun k ↦ f^[m k] z₀) atTop (Bornology.cobounded ℂ)) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      let F := linearSkewProduct f g h
      !₂[z₀, 0] ∈ onePointJuliaSet F ∧
      !₂[z₀, 0] ∈ projectiveJuliaSet F ∧
      !₂[z₀, 0] ∈ productSphereJuliaSet F := by
  obtain ⟨n, hn0, hn_strict, hrec, hesc_n⟩ := exists_record_subseq_of_tendsto_cobounded hesc
  obtain ⟨h, w, wTilde, hh_diff, _, hw_tendsto, hwTilde_tendsto, hosc⟩ :=
    exists_oscillating_perturbation hf hg hg_nc hg0 hn0 hn_strict hrec hesc_n
  let F := linearSkewProduct f g h
  have hF_diff : Differentiable ℂ F := differentiable_linearSkewProduct hf hg hh_diff
  have hnot_onePoint : !₂[z₀, 0] ∉ onePointFatouSet F := by
    rintro ⟨U, hz₀U, hUnorm⟩
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hz₀U)
    let K : Set U := Subtype.val ⁻¹' closedBall (!₂[z₀, 0] : EuclideanSpace ℂ (Fin 2)) δ
    have hK_cpt : IsCompact K := by
      have himg : Subtype.val '' K = closedBall (!₂[z₀, 0] : EuclideanSpace ℂ (Fin 2)) δ :=
        Set.image_preimage_eq_of_subset (by rwa [Subtype.range_val])
      exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr
        (himg ▸ isCompact_closedBall _ _)
    let seq : ℕ → U → EuclideanSpace ℂ (Fin 2) := fun r p ↦ F^[n (r + 1) + 1] p.1
    obtain ⟨ψ, hψ, ⟨Φ, hΦ_diff, hΦ_conv⟩ | hdiv⟩ :=
      (isOnePointNormal_iff_subseq (EuclideanSpace ℂ (Fin 2))).mp hUnorm seq
        fun r ↦ ⟨n (r + 1) + 1, rfl⟩
    · have hΦ_cont : Continuous Φ := hΦ_diff.continuous
      have hK_ne : K.Nonempty :=
        ⟨⟨!₂[z₀, 0], hz₀U⟩,
          show !₂[z₀, 0] ∈ closedBall (!₂[z₀, 0] : EuclideanSpace ℂ (Fin 2)) δ from
            mem_closedBall_self hδ_pos.le⟩
      have hnormΦ_cont : ContinuousOn (fun p : U ↦ ‖Φ p‖) K :=
        (continuous_norm.comp hΦ_cont).continuousOn
      obtain ⟨pMax, _, hpMax⟩ := hK_cpt.exists_isMaxOn hK_ne hnormΦ_cont
      let A : ℝ := ‖Φ pMax‖
      have hA_nn : 0 ≤ A := norm_nonneg _
      obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp
        (hΦ_conv K hK_cpt {p | dist p.1 p.2 < 1}
          ((isOpen_lt continuous_dist continuous_const).mem_nhdsSet.mpr
            fun p (hp : p.1 = p.2) ↦ by simp [hp]))
      have hw_lim : Tendsto (fun j : ℕ ↦ !₂[z₀, w (ψ j + 1)]) atTop (𝓝 !₂[z₀, 0]) := by
        have h1 : Tendsto (fun j : ℕ ↦ w (ψ j + 1)) atTop (𝓝 0) :=
          hw_tendsto.comp (tendsto_add_atTop_nat 1 |>.comp hψ.tendsto_atTop)
        have hmap : (fun j : ℕ ↦ !₂[z₀, w (ψ j + 1)]) =
            (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm ∘
              (fun j : ℕ ↦ ![z₀, w (ψ j + 1)]) := rfl
        have h0 : !₂[z₀, (0 : ℂ)] =
            (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm ![z₀, 0] := rfl
        rw [hmap, h0]
        refine ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.continuous.tendsto
          _).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
        fin_cases i
        · exact tendsto_const_nhds
        · exact h1
      obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp
        (hw_lim.eventually (closedBall_mem_nhds (!₂[z₀, 0]) hδ_pos))
      obtain ⟨J₃, hJ₃⟩ := eventually_atTop.mp
        (Filter.tendsto_atTop.mp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hψ.tendsto_atTop) (A + 2))
      let j : ℕ := max J₁ (max J₂ J₃)
      have hj₁ : J₁ ≤ j := le_max_left _ _
      have hj₂ : J₂ ≤ j := le_trans (le_max_left J₂ J₃) (le_max_right J₁ (max J₂ J₃))
      have hj₃ : J₃ ≤ j := le_trans (le_max_right J₂ J₃) (le_max_right J₁ (max J₂ J₃))
      have hp_mem : !₂[z₀, w (ψ j + 1)] ∈ closedBall (!₂[z₀, 0]) δ := hJ₂ j hj₂
      let pU : U := ⟨!₂[z₀, w (ψ j + 1)], hball hp_mem⟩
      have hpU_K : pU ∈ K := hp_mem
      have hdist_Φ : ‖Φ pU - seq (ψ j) pU‖ < 1 := by
        simpa [dist_eq_norm] using hJ₁ j hj₁ pU hpU_K
      have hΦ_le : ‖Φ pU‖ ≤ A := hpMax hpU_K
      have hosc_j := hosc (ψ j + 1) (Nat.le_add_left 1 (ψ j))
      have hnorm_ge : ((ψ j : ℝ)) ≤ ‖seq (ψ j) pU‖ := by
        have hproj_le : ‖projZ ((linearSkewProduct f g h)^[n (ψ j + 1) + 1] !₂[z₀, w (ψ j + 1)])‖ ≤
            ‖seq (ψ j) pU‖ := by
          simpa [seq, F, projZ_def, pU] using
            PiLp.norm_apply_le (seq (ψ j) pU) (0 : Fin 2)
        have hk_ge : ((ψ j + 1 : ℕ) : ℝ) ≤
            ‖projZ ((linearSkewProduct f g h)^[n (ψ j + 1) + 1] !₂[z₀, w (ψ j + 1)])‖ :=
          hosc_j.2.2.1
        push_cast at hk_ge
        linarith
      have hψ_gt : A + 2 ≤ (ψ j : ℝ) := hJ₃ j hj₃
      have htri := norm_add_le (Φ pU) (seq (ψ j) pU - Φ pU)
      rw [norm_sub_rev (seq (ψ j) pU) (Φ pU)] at htri
      have heq : Φ pU + (seq (ψ j) pU - Φ pU) = seq (ψ j) pU := by abel
      rw [heq] at htri
      linarith
    · obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hdiv K hK_cpt 2)
      have hwT_lim : Tendsto (fun j : ℕ ↦ !₂[z₀, wTilde (ψ j + 1)]) atTop (𝓝 !₂[z₀, 0]) := by
        have h1 : Tendsto (fun j : ℕ ↦ wTilde (ψ j + 1)) atTop (𝓝 0) :=
          hwTilde_tendsto.comp (tendsto_add_atTop_nat 1 |>.comp hψ.tendsto_atTop)
        have hmap : (fun j : ℕ ↦ !₂[z₀, wTilde (ψ j + 1)]) =
            (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm ∘
              (fun j : ℕ ↦ ![z₀, wTilde (ψ j + 1)]) := rfl
        have h0 : !₂[z₀, (0 : ℂ)] =
            (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm ![z₀, 0] := rfl
        rw [hmap, h0]
        refine ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.continuous.tendsto
          _).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
        fin_cases i
        · exact tendsto_const_nhds
        · exact h1
      obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp
        (hwT_lim.eventually (closedBall_mem_nhds (!₂[z₀, 0]) hδ_pos))
      let j : ℕ := max J₁ J₂
      have hj₁ : J₁ ≤ j := le_max_left _ _
      have hj₂ : J₂ ≤ j := le_max_right _ _
      have hp_mem : !₂[z₀, wTilde (ψ j + 1)] ∈ closedBall (!₂[z₀, 0]) δ := hJ₂ j hj₂
      let pU : U := ⟨!₂[z₀, wTilde (ψ j + 1)], hball hp_mem⟩
      have hbig : (2 : ℝ) ≤ ‖seq (ψ j) pU‖ := hJ₁ j hj₁ pU hp_mem
      have hosc_j := hosc (ψ j + 1) (Nat.le_add_left 1 (ψ j))
      have h0_le : ‖seq (ψ j) pU 0‖ ≤ 1 := by
        simpa [seq, F, projZ_def, pU] using hosc_j.2.2.2
      have h1_lt : ‖seq (ψ j) pU 1‖ < 1 := by
        have hpw : seq (ψ j) pU 1 = g^[n (ψ j + 1) + 1] (wTilde (ψ j + 1)) :=
          projW_skewProduct_iterate (f := f) (g := g) (h := fun z _ ↦ h z)
            (n (ψ j + 1) + 1) z₀ (wTilde (ψ j + 1))
        rw [hpw]
        exact hosc_j.2.1
      have hnorm_lt : ‖seq (ψ j) pU‖ < 2 := by
        have hsq : ‖seq (ψ j) pU‖ ^ 2 < 2 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          nlinarith [norm_nonneg (seq (ψ j) pU 0), norm_nonneg (seq (ψ j) pU 1)]
        nlinarith [norm_nonneg (seq (ψ j) pU)]
      linarith
  refine ⟨h, hh_diff, hnot_onePoint, ?_, ?_⟩
  · exact fun hmem ↦ hnot_onePoint (projectiveFatouSet_subset_onePointFatouSet hF_diff hmem)
  · exact fun hmem ↦ hnot_onePoint (productSphereFatouSet_subset_onePointFatouSet hF_diff hmem)

/-- **Corollary 1.2**: let $f, g : \mathbb{C} \to \mathbb{C}$ be nonconstant entire functions with
$0$ a fixed point of $g$ in $\mathcal{F}(g)$, and let $U \subseteq \mathbb{C}$ be a Fatou
component of $f$ containing a point $z_0 \in U$ with an unbounded $f$-orbit subsequence. Then
there exists an entire function $h : \mathbb{C} \to \mathbb{C}$ such that $U$ does not bulge for
$F_h(z, w) = (f(z) + w h(z), g(w))$ in $\widehat{\mathbb{C}^2}$, $\mathbf{P}_2\mathbb{C}$, or
$(\widehat{\mathbb{C}})^2$. -/
theorem exists_entire_not_bulging_linearSkewProduct {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂) (hg0 : g 0 = 0)
    (_hg_fatou : (0 : ℂ) ∈ Dynamics.fatouSet g)
    {U : Set ℂ} (_hU : IsFatouComponent f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {m : ℕ → ℕ}
    (hesc : Tendsto (fun k ↦ f^[m k] z₀) atTop (Bornology.cobounded ℂ)) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      let F := linearSkewProduct f g h
      ¬ IsOnePointBulging F U 0 ∧
      ¬ IsProjectiveBulging F U 0 ∧
      ¬ IsProductSphereBulging F U 0 := by
  obtain ⟨h, hh_diff, hJ1, hJ2, hJ3⟩ :=
    exists_entire_mem_juliaSet_linearSkewProduct hf hg hg_nc hg0 hesc
  refine ⟨h, hh_diff, ?_, ?_, ?_⟩
  · intro hbulge
    exact hJ1 (isOnePointBulging_iff.mp hbulge z₀ hz₀)
  · intro hbulge
    exact hJ2 (isProjectiveBulging_iff.mp hbulge z₀ hz₀)
  · intro hbulge
    exact hJ3 (isProductSphereBulging_iff.mp hbulge z₀ hz₀)

/-- **Concrete intended-domain witness for Corollary 1.2**:
for the Herman--Baker wandering domain $U_0$ containing $0$ of
$f(z) = z + (e^{-z} - 1) + 2\pi\mathrm{i}$ and the attracting base map $g(w) = w / 2$, there
exists an entire function $h : \mathbb{C} \to \mathbb{C}$ such that $U_0$ fails to bulge in
$\widehat{\mathbb{C}^2}$, $\mathbf{P}_2\mathbb{C}$, and $(\widehat{\mathbb{C}})^2$. -/
theorem exists_entire_not_bulging_herman_baker_wanderingDomain :
    let T : ℂ := 2 * Real.pi * Complex.I
    let p : ℂ → ℂ := fun z ↦ Complex.exp (-z) - 1
    let f : ℂ → ℂ := fun z ↦ z + p z + T
    let g : ℂ → ℂ := fun w ↦ w / 2
    let U₀ : Set ℂ := fatouComponentAt f 0
    IsWanderingFatouComponent f U₀ ∧
      ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
        let F := linearSkewProduct f g h
        ¬ IsOnePointBulging F U₀ 0 ∧
        ¬ IsProjectiveBulging F U₀ 0 ∧
        ¬ IsProductSphereBulging F U₀ 0 := by
  intro T p f g U₀
  have hT : T ≠ 0 := Complex.two_pi_I_ne_zero
  have hp : Differentiable ℂ p :=
    (Complex.differentiable_exp.comp differentiable_neg).sub (differentiable_const 1)
  have hp_per : Function.Periodic p T := fun z ↦ by
    dsimp [p, T]
    have hneg : -(z + 2 * Real.pi * Complex.I) = -z + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hneg, Complex.exp_periodic.int_mul (-1) (-z)]
  have hz₀ : Dynamics.IsAttractingFixedPt (fun z ↦ z + p z) 0 := by
    have hexp_neg : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z)) (Complex.exp (-0) * (-1)) 0 :=
      (Complex.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id (0 : ℂ)).neg
    have hd : HasDerivAt (fun z ↦ z + (Complex.exp (-z) - 1))
        (1 + (Complex.exp (-0) * (-1) - 0)) 0 :=
      (hasDerivAt_id 0).add (hexp_neg.sub (hasDerivAt_const 0 1))
    simp only [neg_zero, Complex.exp_zero, one_mul, sub_zero, add_neg_cancel] at hd
    exact ⟨by simp [Function.IsFixedPt, p], hd.differentiableAt,
      by rw [show (fun z ↦ z + p z) = fun z ↦ z + (Complex.exp (-z) - 1) from rfl, hd.deriv,
          norm_zero]; exact zero_lt_one⟩
  have hf : Differentiable ℂ f := (differentiable_id.add hp).add (differentiable_const T)
  have hg : Differentiable ℂ g := differentiable_id.div_const 2
  have hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂ := ⟨0, 2, by simp [g]⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hg_att : Dynamics.IsAttractingFixedPt g 0 := by
    have hd : HasDerivAt g (1 / 2) 0 := by
      simpa [g] using (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
    exact ⟨by simp [Function.IsFixedPt, g], hd.differentiableAt, by rw [hd.deriv]; norm_num⟩
  have hg_fatou : (0 : ℂ) ∈ Dynamics.fatouSet g :=
    (fatouComponentAt_subset_attractingBasin hg hg_att).1
  obtain ⟨_, _, hUn_comp, _, _, _, hUn_wand⟩ :=
    wanderingDomains_of_periodic_perturbation hT hp hp_per hz₀
  have hU₀_eq : U₀ = fatouComponentAt (fun z ↦ z + p z) 0 := by
    have heq := (fatouSet_add_periodic_shift hT hp hp_per hz₀).symm
    change fatouComponentAt f 0 = fatouComponentAt (fun z ↦ z + p z) 0
    rw [fatouComponentAt_def, fatouComponentAt_def, heq]
  have hU₀_shift0 : (fun z ↦ z + ((0 : ℤ) : ℂ) * T) '' fatouComponentAt (fun z ↦ z + p z) 0 =
      fatouComponentAt (fun z ↦ z + p z) 0 := by
    simp
  have hU₀_comp : IsFatouComponent f U₀ := by
    rw [hU₀_eq, ← hU₀_shift0]
    exact hUn_comp 0
  have hU₀_wand : IsWanderingFatouComponent f U₀ := by
    rw [hU₀_eq, ← hU₀_shift0]
    exact hUn_wand 0
  have h0_in_U₀ : (0 : ℂ) ∈ U₀ := by
    rw [hU₀_eq]
    exact mem_fatouComponentAt_self
      (fatouComponentAt_subset_attractingBasin (differentiable_id.add hp) hz₀).1
  have hp0 : p 0 = 0 := by simp [p]
  have hf_iter : ∀ k : ℕ, f^[k] 0 = (k : ℂ) * T := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp [f]
      have hpk : p ((k : ℂ) * T) = 0 := by
        have hper := hp_per.nat_mul k 0
        simpa [hp0, mul_comm] using hper
      rw [hpk]
      push_cast
      ring
  have hesc : Tendsto (fun k : ℕ ↦ f^[k] 0) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm_eq : (fun k : ℕ ↦ ‖f^[k] 0‖) = fun k : ℕ ↦ (k : ℝ) * ‖T‖ := by
      funext k
      rw [hf_iter k, norm_mul, Complex.norm_natCast]
    rw [hnorm_eq]
    exact Tendsto.atTop_mul_const (norm_pos_iff.mpr hT) tendsto_natCast_atTop_atTop
  exact ⟨hU₀_wand, exists_entire_not_bulging_linearSkewProduct hf hg hg_nc hg0 hg_fatou
    hU₀_comp h0_in_U₀ hesc⟩

end MainNonBulgingTheorems

/-! ### Part 3: Polynomial Basin-at-Infinity Counterexample (Example 3.5) -/

section PolynomialBasinAtInfinity

/-- The basin of attraction at infinity $\{z \in \mathbb{C} \mid 1 < \|z\|\}$ is a Fatou
component of $z \mapsto z^2$. -/
theorem isFatouComponent_basinAtInfinity_sq :
    IsFatouComponent (fun z : ℂ ↦ z ^ 2) {z : ℂ | 1 < ‖z‖} := by
  let f : ℂ → ℂ := fun z ↦ z ^ 2
  have hfatou_eq : Dynamics.fatouSet f = ball (0 : ℂ) 1 ∪ {z : ℂ | 1 < ‖z‖} :=
    Dynamics.fatouSet_pow (le_refl 2)
  have hsub : {z : ℂ | 1 < ‖z‖} ⊆ Dynamics.fatouSet f := by
    rw [hfatou_eq]
    exact subset_union_right
  have hconn : IsConnected {z : ℂ | 1 < ‖z‖} := by
    have heq : {z : ℂ | 1 < ‖z‖} = (closedBall (0 : ℂ) 1)ᶜ := by
      ext z
      simp [not_le]
    rw [heq]
    exact (TauCeti.isPathConnected_compl_closedBall
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) (0 : ℂ) 1).isConnected
  have hopen : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hclosed : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  have hdisj : Disjoint (ball (0 : ℂ) 1) {z : ℂ | 1 < ‖z‖} := by
    rw [disjoint_left]
    intro z hz1 hz2
    rw [mem_ball_zero_iff] at hz1
    change 1 < ‖z‖ at hz2
    linarith
  have h2_mem : (2 : ℂ) ∈ {z : ℂ | 1 < ‖z‖} := by norm_num
  refine ⟨2, hsub h2_mem,
    Subset.antisymm (hconn.isPreconnected.subset_connectedComponentIn h2_mem hsub) ?_⟩
  intro z hz
  have hz_fatou_mem : z ∈ Dynamics.fatouSet f := fatouComponentAt_subset_fatouSet f 2 hz
  have hz_or : z ∈ ball (0 : ℂ) 1 ∨ z ∈ {z : ℂ | 1 < ‖z‖} := by
    simpa [hfatou_eq] using hz_fatou_mem
  rcases hz_or with hz_ball | hz_inf
  · exfalso
    have hclopen : IsClopen {w : Dynamics.fatouSet f | (w : ℂ) ∈ {z : ℂ | 1 < ‖z‖}} := by
      refine ⟨?_, isOpen_induced hopen⟩
      have heq_cl : {w : Dynamics.fatouSet f | (w : ℂ) ∈ {z : ℂ | 1 < ‖z‖}} =
          Subtype.val ⁻¹' {z : ℂ | 1 ≤ ‖z‖} := by
        ext ⟨w, hw⟩
        rw [hfatou_eq, mem_union] at hw
        simp only [mem_ofPred_eq, mem_preimage, mem_ball_zero_iff] at hw ⊢
        constructor
        · exact le_of_lt
        · intro h1
          rcases hw with hw1 | hw2
          · linarith
          · exact hw2
      rw [heq_cl]
      exact isClosed_induced hclosed
    have hmem_sub : (⟨z, hz_fatou_mem⟩ : Dynamics.fatouSet f) ∈
        connectedComponent ⟨(2 : ℂ), hsub h2_mem⟩ := by
      have hz' : z ∈ connectedComponentIn (Dynamics.fatouSet f) 2 := hz
      obtain ⟨w, hw_cc, hw_val⟩ :=
        (Set.ext_iff.mp (connectedComponentIn_eq_image (hsub h2_mem)) z).mp hz'
      have hw_eq : w = ⟨z, hz_fatou_mem⟩ := Subtype.ext hw_val
      exact hw_eq ▸ hw_cc
    have hsub_cc : connectedComponent (⟨(2 : ℂ), hsub h2_mem⟩ : Dynamics.fatouSet f) ⊆
        {w : Dynamics.fatouSet f | (w : ℂ) ∈ {z : ℂ | 1 < ‖z‖}} :=
      hclopen.connectedComponent_subset h2_mem
    have hz_gt : 1 < ‖z‖ := hsub_cc hmem_sub
    rw [mem_ball_zero_iff] at hz_ball
    linarith
  · exact hz_inf

private lemma polySkew_real_orbit (lam x₀ y₀ : ℝ) :
    ∀ k : ℕ,
      let F := skewProduct (fun z : ℂ ↦ z ^ 2) (fun w : ℂ ↦ (lam : ℂ) * w) (fun z _ ↦ -z ^ 3)
      ∃ x y : ℝ, F^[k] !₂[(x₀ : ℂ), (y₀ : ℂ)] = !₂[(x : ℂ), (y : ℂ)] ∧ y = lam ^ k * y₀ := by
  intro k
  induction k with
  | zero =>
    exact ⟨x₀, y₀, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨xk, yk, hFk, hyk⟩ := ih
    dsimp only
    rw [Function.iterate_succ_apply', hFk, skewProduct_apply]
    refine ⟨xk ^ 2 - yk * xk ^ 3, lam * yk, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp; ring
      · simp
    · rw [hyk, pow_succ']; ring

private lemma polySkew_zero_fiber_iterate (lam : ℝ) (w : ℂ) (k : ℕ) :
    let F := skewProduct (fun z : ℂ ↦ z ^ 2) (fun w : ℂ ↦ (lam : ℂ) * w) (fun z _ ↦ -z ^ 3)
    F^[k] !₂[0, w] = !₂[0, ((lam : ℂ) ^ k) * w] := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', ih, skewProduct_apply]
    ext i
    fin_cases i
    · simp
    · simp [pow_succ']; ring

/-- **Example 3.5**: for any real $0 < \lambda < 1$, the basin of attraction at infinity
$\{z \in \mathbb{C} \mid 1 < \|z\|\}$ of $z \mapsto z^2$ does not bulge on $\{w = 0\}$ for the
polynomial skew-product $F(z, w) = (z^2 - w z^3, \lambda w)$ in $\widehat{\mathbb{C}^2}$,
$\mathbf{P}_2\mathbb{C}$, or $(\widehat{\mathbb{C}})^2$. -/
theorem not_bulging_polynomialSkewProduct_basinAtInfinity {lam : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) :
    let F := skewProduct (fun z : ℂ ↦ z ^ 2) (fun w : ℂ ↦ (lam : ℂ) * w) (fun z _ ↦ -z ^ 3)
    let UInf : Set ℂ := {z : ℂ | 1 < ‖z‖}
    ¬ IsOnePointBulging F UInf 0 ∧
    ¬ IsProjectiveBulging F UInf 0 ∧
    ¬ IsProductSphereBulging F UInf 0 := by
  intro F UInf
  have hF_diff : Differentiable ℂ F := by
    refine differentiable_skewProduct (differentiable_id.pow 2)
      ((differentiable_const _).mul differentiable_id) ?_
    exact ((differentiable_projZ.pow 3).neg)
  have hnot_onePoint : ¬ IsOnePointBulging F UInf 0 := by
    intro hbulge
    let x₀ : ℝ := 2 / lam ^ 2
    have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
    have hlam_x₀ : 1 < lam * x₀ := by
      dsimp [x₀]
      have hsq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_pos.ne'
      have h1 : lam * (2 / lam ^ 2) = 2 / lam := by field_simp [hsq]
      rw [h1]
      exact (one_lt_div hlam_pos).mpr (by linarith)
    have hlam2_x₀ : 1 < lam ^ 2 * x₀ := by
      dsimp [x₀]
      have hsq : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_pos.ne'
      have h1 : lam ^ 2 * (2 / lam ^ 2) = 2 := by field_simp [hsq]
      linarith
    have hx₀_gt1 : 1 < x₀ := by
      have h1 : lam * x₀ < 1 * x₀ := mul_lt_mul_of_pos_right hlam_lt hx₀_pos
      linarith
    have hx₀_mem : (x₀ : ℂ) ∈ UInf := by
      change 1 < ‖(x₀ : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le]
      exact hx₀_gt1
    have hfatou : !₂[(x₀ : ℂ), 0] ∈ onePointFatouSet F :=
      isOnePointBulging_iff.mp hbulge (x₀ : ℂ) hx₀_mem
    obtain ⟨U, hx₀U, hUnorm⟩ := hfatou
    let : ChartedSpace (EuclideanSpace ℂ (Fin 2)) U := TopologicalSpace.Opens.instChartedSpace U
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx₀U)
    have hbase_iter : ∀ k : ℕ, F^[k] !₂[(x₀ : ℂ), 0] = !₂[(x₀ : ℂ) ^ (2 ^ k), 0] := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        dsimp only [F]
        rw [skewProduct_apply]
        ext i
        fin_cases i
        · simp [pow_succ', pow_mul]; ring
        · simp
    have hbase_esc : Tendsto (fun k : ℕ ↦ ‖F^[k] !₂[(x₀ : ℂ), 0]‖) atTop atTop := by
      have hge : ∀ k : ℕ, x₀ ^ k ≤ ‖F^[k] !₂[(x₀ : ℂ), 0]‖ := fun k ↦ by
        rw [hbase_iter k]
        have h0_le : ‖(x₀ : ℂ) ^ (2 ^ k)‖ ≤ ‖(!₂[(x₀ : ℂ) ^ (2 ^ k), 0] :
            EuclideanSpace ℂ (Fin 2))‖ :=
          PiLp.norm_apply_le (!₂[(x₀ : ℂ) ^ (2 ^ k), 0] : EuclideanSpace ℂ (Fin 2)) (0 : Fin 2)
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le] at h0_le
        have hk_le : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
        exact (pow_le_pow_right₀ hx₀_gt1.le hk_le).trans h0_le
      exact tendsto_atTop_mono hge (tendsto_pow_atTop_atTop_of_one_lt hx₀_gt1)
    have hex_zero_orbit : ∃ (N : ℕ) (yTilde : ℝ), 0 ≤ yTilde ∧ yTilde < δ ∧
        F^[N] !₂[(x₀ : ℂ), (yTilde : ℂ)] = !₂[0, (((lam : ℂ) ^ N) * (yTilde : ℂ))] := by
      have hpow_esc : Tendsto (fun k : ℕ ↦ (lam ^ 2 * x₀) ^ (2 ^ k)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hlam2_x₀).comp
          (tendsto_atTop_mono (fun k ↦ (Nat.lt_two_pow_self (n := k)).le) tendsto_id)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (Filter.tendsto_atTop.mp hpow_esc ((1 - lam)⁻¹ + 1))
      have hdenom_esc : Tendsto (fun n : ℕ ↦ (lam * x₀) ^ (2 ^ n) * lam ^ n) atTop atTop := by
        have hge : ∀ n : ℕ, 1 ≤ n → (lam ^ 2 * x₀) ^ n ≤ (lam * x₀) ^ (2 ^ n) * lam ^ n := by
          intro n hn
          have hn_le : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
          calc (lam ^ 2 * x₀) ^ n = (lam * x₀) ^ n * lam ^ n := by rw [sq, mul_right_comm, mul_pow]
            _ ≤ (lam * x₀) ^ (2 ^ n) * lam ^ n :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam_x₀.le hn_le) (by positivity)
        exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, hge⟩)
          (tendsto_pow_atTop_atTop_of_one_lt hlam2_x₀)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
        (Filter.tendsto_atTop.mp hdenom_esc (lam⁻¹ * (δ⁻¹ + 1)))
      let n₀ : ℕ := max (N₁ + 1) N₂
      have hn₀_1 : 1 ≤ n₀ := (Nat.le_add_left 1 N₁).trans (le_max_left _ _)
      have hn₀_N₁ : N₁ ≤ n₀ - 1 := Nat.le_sub_of_add_le (le_max_left (N₁ + 1) N₂)
      have hn₀_N₂ : N₂ ≤ n₀ := le_max_right (N₁ + 1) N₂
      let y₀ : ℝ := 1 / ((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1))
      have hy₀_pos : 0 < y₀ := by dsimp [y₀]; positivity
      have hy₀_lt_δ : y₀ < δ := by
        have hd_ge := hN₂ n₀ hn₀_N₂
        have hlam_le1 : lam ≤ 1 := hlam_lt.le
        have hpow_eq : (lam * x₀) ^ (2 ^ n₀) * lam ^ n₀ =
            ((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1)) * lam := by
          have hs : (n₀ - 1) + 1 = n₀ := Nat.sub_add_cancel hn₀_1
          have hlp : lam ^ n₀ = lam ^ (n₀ - 1) * lam := by
            calc lam ^ n₀ = lam ^ ((n₀ - 1) + 1) := by rw [hs]
              _ = lam ^ (n₀ - 1) * lam := pow_succ _ _
          rw [hlp]
          ring
        have hden_gt : δ⁻¹ < (lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1) := by
          have h1 : lam⁻¹ * δ⁻¹ < ((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1)) * lam := by
            rw [← hpow_eq]
            have hpos_inv : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
            nlinarith
          have h2 : lam * (lam⁻¹ * δ⁻¹) < lam * (((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1)) * lam) :=
            mul_lt_mul_of_pos_left h1 hlam_pos
          have hl : lam * (lam⁻¹ * δ⁻¹) = δ⁻¹ := by field_simp [hlam_pos.ne']
          rw [hl] at h2
          have hr : lam * (((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1)) * lam) ≤
              ((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1)) * 1 := by
            have hlam2_le : lam * lam ≤ 1 := by nlinarith
            nlinarith [show 0 < (lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1) by positivity]
          linarith
        dsimp [y₀]
        rw [one_div, inv_lt_comm₀ (by positivity) hδ_pos]
        exact hden_gt
      let xSeq : ℕ → ℝ → ℝ := fun k y ↦ (F^[k] !₂[(x₀ : ℂ), (y : ℂ)] 0).re
      have hxSeq_cont : ∀ k : ℕ, Continuous (xSeq k) := fun k ↦ by
        have h1 : Continuous (fun y : ℝ ↦ (y : ℂ)) := Complex.continuous_ofReal
        have h2 : Continuous (fun y : ℝ ↦ (!₂[(x₀ : ℂ), (y : ℂ)] : EuclideanSpace ℂ (Fin 2))) := by
          have hmap : (fun y : ℝ ↦ (!₂[(x₀ : ℂ), (y : ℂ)] : EuclideanSpace ℂ (Fin 2))) =
              (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm ∘
                (fun y : ℝ ↦ ![(x₀ : ℂ), (y : ℂ)]) := rfl
          rw [hmap]
          exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm.continuous.comp
            (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact h1])
        exact Complex.continuous_re.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℂ) 0).comp
            ((hF_diff.continuous.iterate k).comp h2))
      have hxSeq_zero : ∀ k : ℕ, 0 < xSeq k 0 := fun k ↦ by
        dsimp [xSeq]
        rw [hbase_iter k]
        simp only [Matrix.cons_val_zero]
        have hre : ((x₀ : ℂ) ^ (2 ^ k)).re = x₀ ^ (2 ^ k) := by
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hre]
        positivity
      have hxSeq_step : ∀ k : ℕ, ∀ y : ℝ,
          xSeq (k + 1) y = (xSeq k y) ^ 2 * (1 - xSeq k y * (lam ^ k * y)) := fun k y ↦ by
        obtain ⟨xk, yk, hFk, hyk⟩ := polySkew_real_orbit lam x₀ y k
        have hxk_eq : xSeq k y = xk := by
          dsimp [xSeq]
          rw [hFk]
          simp
        change (F^[k + 1] !₂[(x₀ : ℂ), (y : ℂ)] 0).re = _
        rw [Function.iterate_succ_apply', hFk]
        dsimp only [F]
        rw [skewProduct_apply, hyk, hxk_eq]
        simp only [Matrix.cons_val_zero]
        have hcast : ((xk : ℂ) ^ 2 + ((lam ^ k * y : ℝ) : ℂ) * -(xk : ℂ) ^ 3) =
            ((xk ^ 2 * (1 - xk * (lam ^ k * y)) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.ofReal_re]
      have hivt_at : ∀ N : ℕ, xSeq N y₀ ≤ 0 →
          ∃ (N' : ℕ) (yTilde : ℝ), 0 ≤ yTilde ∧ yTilde < δ ∧
            F^[N'] !₂[(x₀ : ℂ), (yTilde : ℂ)] = !₂[0, (((lam : ℂ) ^ N') * (yTilde : ℂ))] := by
        intro N hN_le
        have h0_gt : (0 : ℝ) ∈ Icc (xSeq N y₀) (xSeq N 0) := ⟨hN_le, (hxSeq_zero N).le⟩
        obtain ⟨yTilde, ⟨hyT0, hyTy₀⟩, hyT_root⟩ :=
          intermediate_value_Icc' hy₀_pos.le (hxSeq_cont N).continuousOn h0_gt
        obtain ⟨xN, yN, hFN, hyN⟩ := polySkew_real_orbit lam x₀ yTilde N
        have hxN_zero : xN = 0 := by
          have h1 : xSeq N yTilde = xN := by dsimp [xSeq]; rw [hFN]; simp
          linarith
        refine ⟨N, yTilde, hyT0, hyTy₀.trans_lt hy₀_lt_δ, ?_⟩
        rw [hFN, hxN_zero, hyN]
        ext i
        fin_cases i
        · simp
        · simp
      by_cases hex_early : ∃ k ≤ n₀, xSeq k y₀ ≤ 0
      · obtain ⟨k, _, hk_le⟩ := hex_early
        exact hivt_at k hk_le
      · push Not at hex_early
        have hbound_up : ∀ k ≤ n₀, xSeq k y₀ ≤ x₀ ^ (2 ^ k) := by
          intro k hk
          induction k with
          | zero =>
            dsimp [xSeq]
            simp
          | succ k ih =>
            have hk_lt : k < n₀ := hk
            have ih_k := ih hk_lt.le
            have hx_pos := hex_early k hk_lt.le
            rw [hxSeq_step k y₀]
            have hfac : 1 - xSeq k y₀ * (lam ^ k * y₀) ≤ 1 := by
              have : 0 ≤ xSeq k y₀ * (lam ^ k * y₀) := by positivity
              linarith
            calc (xSeq k y₀) ^ 2 * (1 - xSeq k y₀ * (lam ^ k * y₀))
                ≤ (xSeq k y₀) ^ 2 * 1 := mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
              _ = (xSeq k y₀) ^ 2 := mul_one _
              _ ≤ (x₀ ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ hx_pos.le ih_k 2
              _ = x₀ ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ]
        have hsmall_prod : ∀ k ≤ n₀ - 1, xSeq k y₀ * (lam ^ k * y₀) < 1 - lam := by
          intro k hk
          have hk_le_n₀ : k ≤ n₀ := hk.trans (Nat.sub_le n₀ 1)
          have hdiff_mono : 2 ^ k - k ≤ 2 ^ (n₀ - 1) - (n₀ - 1) := by
            have hgen : ∀ a b : ℕ, a ≤ b → 2 ^ a - a ≤ 2 ^ b - b := by
              intro a b hab
              induction hab with
              | refl => exact le_refl _
              | @step m _ ih =>
                have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
                omega
            exact hgen k (n₀ - 1) hk
          have hpow1 : (lam * x₀) ^ k ≤ (lam * x₀) ^ (n₀ - 1) :=
            pow_le_pow_right₀ hlam_x₀.le hk
          have hpow2 : x₀ ^ (2 ^ k - k) ≤ x₀ ^ (2 ^ (n₀ - 1) - (n₀ - 1)) :=
            pow_le_pow_right₀ hx₀_gt1.le hdiff_mono
          have hmono_xl : x₀ ^ (2 ^ k) * lam ^ k ≤ x₀ ^ (2 ^ (n₀ - 1)) * lam ^ (n₀ - 1) := by
            have hk_le_2k : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
            have hm_le_2m : n₀ - 1 ≤ 2 ^ (n₀ - 1) := (Nat.lt_two_pow_self (n := n₀ - 1)).le
            have hdecomp_k : x₀ ^ (2 ^ k) * lam ^ k = (lam * x₀) ^ k * x₀ ^ (2 ^ k - k) := by
              rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hk_le_2k, mul_comm]
            have hdecomp_m : x₀ ^ (2 ^ (n₀ - 1)) * lam ^ (n₀ - 1) =
                (lam * x₀) ^ (n₀ - 1) * x₀ ^ (2 ^ (n₀ - 1) - (n₀ - 1)) := by
              rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hm_le_2m, mul_comm]
            rw [hdecomp_k, hdecomp_m]
            exact mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
          have hle_top : xSeq k y₀ * (lam ^ k * y₀) ≤
              x₀ ^ (2 ^ (n₀ - 1)) * (lam ^ (n₀ - 1) * y₀) := by
            calc xSeq k y₀ * (lam ^ k * y₀)
                ≤ x₀ ^ (2 ^ k) * (lam ^ k * y₀) :=
                  mul_le_mul_of_nonneg_right (hbound_up k hk_le_n₀) (by positivity)
              _ = (x₀ ^ (2 ^ k) * lam ^ k) * y₀ := by ring
              _ ≤ (x₀ ^ (2 ^ (n₀ - 1)) * lam ^ (n₀ - 1)) * y₀ :=
                  mul_le_mul_of_nonneg_right hmono_xl hy₀_pos.le
              _ = x₀ ^ (2 ^ (n₀ - 1)) * (lam ^ (n₀ - 1) * y₀) := by ring
          have heq_top : x₀ ^ (2 ^ (n₀ - 1)) * (lam ^ (n₀ - 1) * y₀) =
              1 / (lam ^ 2 * x₀) ^ (2 ^ (n₀ - 1)) := by
            dsimp [y₀]
            have hs : (n₀ - 1) + 1 = n₀ := Nat.sub_add_cancel hn₀_1
            have hp2 : (2 : ℕ) ^ n₀ = 2 * 2 ^ (n₀ - 1) := by
              calc (2 : ℕ) ^ n₀ = 2 ^ ((n₀ - 1) + 1) := by rw [hs]
                _ = 2 * 2 ^ (n₀ - 1) := pow_succ' 2 (n₀ - 1)
            rw [hp2, pow_mul, mul_pow, sq, mul_right_comm, mul_pow]
            have hne1 : (lam ^ 2 * x₀) ^ (2 ^ (n₀ - 1)) ≠ 0 := by positivity
            have hne2 : lam ^ (n₀ - 1) ≠ 0 := by positivity
            have hne3 : x₀ ^ (2 ^ (n₀ - 1)) ≠ 0 := by positivity
            field_simp [hne1, hne2, hne3]
            rw [← mul_pow, ← mul_pow]
            congr 1
            ring
          have hgt_inv : (1 - lam)⁻¹ < (lam ^ 2 * x₀) ^ (2 ^ (n₀ - 1)) := by
            have := hN₁ (n₀ - 1) hn₀_N₁
            linarith
          have hinv_lt : 1 / (lam ^ 2 * x₀) ^ (2 ^ (n₀ - 1)) < 1 - lam := by
            rw [one_div, inv_lt_comm₀ (by positivity) (sub_pos.mpr hlam_lt)]
            exact hgt_inv
          linarith
        have hbound_lo : ∀ k ≤ n₀, x₀ ^ (2 ^ k) * lam ^ (2 ^ k - 1) ≤ xSeq k y₀ := by
          intro k hk
          induction k with
          | zero =>
            dsimp [xSeq]
            simp
          | succ k ih =>
            have hk_lt : k < n₀ := hk
            have ih_k := ih hk_lt.le
            have hsp := hsmall_prod k (by omega)
            rw [hxSeq_step k y₀]
            have h1_sub : lam ≤ 1 - xSeq k y₀ * (lam ^ k * y₀) := by linarith
            calc x₀ ^ (2 ^ (k + 1)) * lam ^ (2 ^ (k + 1) - 1)
                = (x₀ ^ (2 ^ k) * lam ^ (2 ^ k - 1)) ^ 2 * lam := by
                  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                  have h2k1_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
                  have hsub_eq : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
                    rw [pow_succ']
                    omega
                  rw [hsub_eq, mul_pow, ← pow_mul, ← pow_mul, pow_succ, pow_succ']
                  ring
              _ ≤ (xSeq k y₀) ^ 2 * (1 - xSeq k y₀ * (lam ^ k * y₀)) :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) ih_k 2) h1_sub
                    hlam_pos.le (sq_nonneg _)
        have hxn₀_prod : 1 ≤ xSeq n₀ y₀ * (lam ^ n₀ * y₀) := by
          have hlo := hbound_lo n₀ (le_refl n₀)
          have heq_one : (x₀ ^ (2 ^ n₀) * lam ^ (2 ^ n₀ - 1)) * (lam ^ n₀ * y₀) = 1 := by
            dsimp [y₀]
            have hs : (n₀ - 1) + 1 = n₀ := Nat.sub_add_cancel hn₀_1
            have h2n_pos : 1 ≤ 2 ^ n₀ := Nat.one_le_two_pow
            have hp_lam : lam ^ (2 ^ n₀ - 1) * lam ^ n₀ = lam ^ (2 ^ n₀) * lam ^ (n₀ - 1) := by
              rw [← pow_add, ← pow_add]
              congr 1
              omega
            have hne : (lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1) ≠ 0 := by positivity
            calc (x₀ ^ (2 ^ n₀) * lam ^ (2 ^ n₀ - 1)) *
                  (lam ^ n₀ * (1 / ((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1))))
                = (x₀ ^ (2 ^ n₀) * (lam ^ (2 ^ n₀ - 1) * lam ^ n₀)) /
                    ((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1)) := by ring
              _ = ((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1)) /
                    ((lam * x₀) ^ (2 ^ n₀) * lam ^ (n₀ - 1)) := by
                  rw [hp_lam, mul_pow]
                  ring
              _ = 1 := div_self hne
          have hmul : (x₀ ^ (2 ^ n₀) * lam ^ (2 ^ n₀ - 1)) * (lam ^ n₀ * y₀) ≤
              xSeq n₀ y₀ * (lam ^ n₀ * y₀) :=
            mul_le_mul_of_nonneg_right hlo (by positivity)
          linarith
        have hxn₀1_le : xSeq (n₀ + 1) y₀ ≤ 0 := by
          rw [hxSeq_step n₀ y₀]
          have hnonpos : 1 - xSeq n₀ y₀ * (lam ^ n₀ * y₀) ≤ 0 := by linarith
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hnonpos
        exact hivt_at (n₀ + 1) hxn₀1_le
    obtain ⟨N, yTilde, hyT_nn, hyT_lt_δ, hFN_eq⟩ := hex_zero_orbit
    let p_yT : U := ⟨!₂[(x₀ : ℂ), (yTilde : ℂ)], by
      apply hball
      rw [mem_closedBall, dist_eq_norm]
      have hdiff_eq : (!₂[(x₀ : ℂ), (yTilde : ℂ)] : EuclideanSpace ℂ (Fin 2)) - !₂[(x₀ : ℂ), 0] =
          !₂[0, (yTilde : ℂ)] := by
        ext i; fin_cases i <;> simp
      rw [hdiff_eq]
      have hsq : ‖(!₂[0, (yTilde : ℂ)] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 < δ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, Complex.norm_real, Real.norm_of_nonneg hyT_nn]
        nlinarith
      nlinarith [norm_nonneg (!₂[0, (yTilde : ℂ)] : EuclideanSpace ℂ (Fin 2))]⟩
    let p_0 : U := ⟨!₂[(x₀ : ℂ), 0], hx₀U⟩
    let K : Set U := {p_0, p_yT}
    have hK_cpt : IsCompact K := isCompact_singleton.union isCompact_singleton
    let seq0 : ℕ → U → EuclideanSpace ℂ (Fin 2) := fun k p ↦ F^[k] p.1
    obtain ⟨ψ, hψ, ⟨Φ, _, hΦ_conv⟩ | hdiv⟩ :=
      (isOnePointNormal_iff_subseq (EuclideanSpace ℂ (Fin 2))).mp hUnorm
        seq0 fun k ↦ ⟨k, rfl⟩
    · have hunif : TendstoUniformlyOn (fun k ↦ seq0 (ψ k)) Φ atTop K :=
        hΦ_conv.tendstoUniformlyOn K hK_cpt
      obtain ⟨J, hJ⟩ := eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one)
      obtain ⟨J', hJ'⟩ := eventually_atTop.mp
        (Filter.tendsto_atTop.mp (hbase_esc.comp hψ.tendsto_atTop) (‖Φ p_0‖ + 2))
      let j : ℕ := max J J'
      have h1 : dist (Φ p_0) (F^[ψ j] p_0.1) < 1 := hJ j (le_max_left J J') p_0 (by simp [K])
      have h2 : ‖Φ p_0‖ + 2 ≤ ‖F^[ψ j] p_0.1‖ := hJ' j (le_max_right J J')
      rw [dist_eq_norm, norm_sub_rev] at h1
      have htri := norm_sub_norm_le (F^[ψ j] p_0.1) (Φ p_0)
      linarith
    · obtain ⟨J, hJ⟩ := eventually_atTop.mp (hdiv K hK_cpt (yTilde + 2))
      obtain ⟨J', hJ'⟩ := eventually_atTop.mp
        (Filter.tendsto_atTop.mp hψ.tendsto_atTop (N + 1))
      let j : ℕ := max J J'
      have hbig : yTilde + 2 ≤ ‖seq0 (ψ j) p_yT‖ := hJ j (le_max_left J J') p_yT (by simp [K])
      have hψ_ge : N ≤ ψ j := by
        have := hJ' j (le_max_right J J')
        omega
      let m : ℕ := ψ j - N
      have hsplit : ψ j = m + N := (Nat.sub_add_cancel hψ_ge).symm
      have horb_eq : F^[ψ j] p_yT.1 =
          !₂[0, ((lam : ℂ) ^ m) * (((lam : ℂ) ^ N) * (yTilde : ℂ))] := by
        change F^[ψ j] !₂[(x₀ : ℂ), (yTilde : ℂ)] = _
        rw [hsplit, Function.iterate_add_apply, hFN_eq]
        exact polySkew_zero_fiber_iterate lam (((lam : ℂ) ^ N) * (yTilde : ℂ)) m
      have hnorm_le : ‖F^[ψ j] p_yT.1‖ ≤ yTilde := by
        rw [horb_eq]
        have hsq : ‖(!₂[0, ((lam : ℂ) ^ m) * (((lam : ℂ) ^ N) * (yTilde : ℂ))] :
            EuclideanSpace ℂ (Fin 2))‖ ^ 2 ≤ yTilde ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_add, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
            Real.norm_of_nonneg hyT_nn]
          have hm1 : lam ^ m ≤ 1 := pow_le_one₀ hlam_pos.le hlam_lt.le
          have hN1 : lam ^ N ≤ 1 := pow_le_one₀ hlam_pos.le hlam_lt.le
          have hprod_le : lam ^ m * (lam ^ N * yTilde) ≤ yTilde := by
            calc lam ^ m * (lam ^ N * yTilde)
                ≤ 1 * (1 * yTilde) :=
                  mul_le_mul hm1 (mul_le_mul_of_nonneg_right hN1 hyT_nn) (by positivity) zero_le_one
              _ = yTilde := by ring
          exact pow_le_pow_left₀ (by positivity) hprod_le 2
        nlinarith [norm_nonneg (!₂[0, ((lam : ℂ) ^ m) * (((lam : ℂ) ^ N) * (yTilde : ℂ))] :
          EuclideanSpace ℂ (Fin 2))]
      linarith
  refine ⟨hnot_onePoint, ?_, ?_⟩
  · exact fun hbulge ↦ hnot_onePoint (hbulge.isOnePointBulging hF_diff)
  · exact fun hbulge ↦ hnot_onePoint (hbulge.isOnePointBulging hF_diff)

end PolynomialBasinAtInfinity

end Papers.arxiv_2603_26202
