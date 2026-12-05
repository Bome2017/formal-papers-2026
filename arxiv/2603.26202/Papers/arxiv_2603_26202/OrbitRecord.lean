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

public import Papers.arxiv_2603_26202.Preliminaries

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Orbit Record Subsequences, Exhaustion Geometry, and Skew-Product Perturbation Bounds

This module formalizes the dynamical and geometric prerequisites for Section 3 of Potthink and
Raissy, *Non-bulging Fatou components for transcendental skew-products* (`arXiv:2603.26202v1`),
under standard Lean axioms:

1. **Orbit injectivity and record subsequences**:
   pairwise distinctness of forward iterates $(f^{[j]}(z_0))_{j \in \mathbb{N}}$ and extraction of
   a strictly increasing norm-record subsequence $(n_k)_{k \in \mathbb{N}}$ with $n_0 = 0$ and
   $\|f^{[j]}(z_0)\| < \|f^{[n_k]}(z_0)\|$ for all $j < n_k$ whenever a subsequence of iterates
   diverges to $\infty$.
2. **Admissible radii and compact exhaustion geometry**:
   existence of strictly decreasing radius bounds $(\widetilde{\delta}_k)_{k \in \mathbb{N}}$ and
   disjointness, nested interior containment, orbit inclusion, and exhaustion properties of the
   compact discs $D_k = \overline{D(z_{n_k}, \delta_k)}$ and $H_k = \overline{D(0, |z_{n_k}| -
   2\delta_k)}$.
3. **Analytic order-of-vanishing and skew-product perturbation estimates**:
   local polynomial-order bounds at $0$ for nonconstant entire maps, nonconstancy of iterates, and
   Lipschitz-type perturbation bounds for $\pi_z(F_h^{[j]}(z_0, w))$ under compact variations of
   $h$.

## Main declarations

- `Papers.arxiv_2603_26202.injective_iterate_of_tendsto_cobounded`,
  `Papers.arxiv_2603_26202.exists_record_subseq_of_tendsto_cobounded`:
  orbit injectivity and strictly increasing record subsequence extraction.
- `Papers.arxiv_2603_26202.exists_deltaTilde`,
  `Papers.arxiv_2603_26202.deltaTilde_antitone`,
  `Papers.arxiv_2603_26202.deltaTilde_le_half_pow`,
  `Papers.arxiv_2603_26202.geomD`, `Papers.arxiv_2603_26202.geomH`,
  `Papers.arxiv_2603_26202.geomD_disjoint_geomD`,
  `Papers.arxiv_2603_26202.geomD_subset_geomH`,
  `Papers.arxiv_2603_26202.geomH_disjoint_geomD`,
  `Papers.arxiv_2603_26202.geomH_subset_interior_geomH_succ`,
  `Papers.arxiv_2603_26202.iterate_mem_interior_geomH`,
  `Papers.arxiv_2603_26202.iUnion_interior_geomH_eq_univ`:
  admissible radius bounds and properties (a)--(d) of the sets $D_k$ and $H_k$.
- `Papers.arxiv_2603_26202.differentiable_iterate_linearSkewProduct`,
  `Papers.arxiv_2603_26202.differentiable_projZ_linearSkewProduct_iterate`,
  `Papers.arxiv_2603_26202.projZ_linearSkewProduct_iterate_zero_w`,
  `Papers.arxiv_2603_26202.projZ_linearSkewProduct_iterate_step`,
  `Papers.arxiv_2603_26202.projZ_linearSkewProduct_iterate_eq_of_eqOn`,
  `Papers.arxiv_2603_26202.iterate_ne_const_of_ne_const`,
  `Papers.arxiv_2603_26202.analytic_eventually_ne_zero_and_nc_at_zero`,
  `Papers.arxiv_2603_26202.analytic_sub_at_zero_bounds`,
  `Papers.arxiv_2603_26202.projZ_linearSkewProduct_iterate_delta_pert_bound`:
  analytic and perturbation bounds for fiber-linear skew-products.

## Source correspondence

Corresponds to Section 3 (`\label{SECTION:4}`, lines 370--450 and 514--555) of
`main_wd-final.tex` (arXiv:2603.26202v1):
- Line 370 (record subsequence): `injective_iterate_of_tendsto_cobounded`,
  `exists_record_subseq_of_tendsto_cobounded`.
- Lines 436--450 (radii $\widetilde{\delta}_k$ and sets $D_k, H_k$): `exists_deltaTilde`,
  `geomD`, `geomH`, and properties (a)--(d).
- Lines 515--555 (fiber-zero identity and uniform perturbation continuity):
  `projZ_linearSkewProduct_iterate_zero_w`, `projZ_linearSkewProduct_iterate_delta_pert_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_26202

open Bornology Filter Function Metric Polynomial Set Topology
open scoped ContDiff Real

/-! ### Part 1: Orbit Injectivity and Strictly Increasing Record Subsequence -/

section RecordSubsequence

private lemma eventually_periodic_iterate_of_eq {α : Type*} (f : α → α) (z₀ : α)
    {a b : ℕ} (hab : a < b) (heq : f^[a] z₀ = f^[b] z₀) :
    ∀ k : ℕ, ∃ r < b, f^[k] z₀ = f^[r] z₀ := by
  intro k
  by_cases hkb : k < b
  · exact ⟨k, hkb, rfl⟩
  · have hpos : 0 < b - a := Nat.sub_pos_of_lt hab
    have hstep : ∀ q : ℕ, f^[a + q * (b - a)] z₀ = f^[a] z₀ := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        have hadd : a + (q + 1) * (b - a) = (b - a) + (a + q * (b - a)) := by ring
        rw [hadd, Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
          show b - a + a = b from Nat.sub_add_cancel hab.le, ← heq]
    let d : ℕ := b - a
    let r : ℕ := a + (k - a) % d
    have hr_lt : r < b := by
      have hmod : (k - a) % d < d := Nat.mod_lt _ hpos
      omega
    refine ⟨r, hr_lt, ?_⟩
    have hcomm : ∀ q : ℕ, f^[r + q * d] z₀ = f^[r] z₀ := fun q ↦ by
      have hsplit : r + q * d = (k - a) % d + (a + q * d) := by dsimp [r]; ring
      rw [hsplit, Function.iterate_add_apply, hstep q, ← Function.iterate_add_apply,
        add_comm ((k - a) % d) a]
    have hq_eq : (k - a) / d * d + (k - a) % d = k - a := Nat.div_add_mod' (k - a) d
    have hka_le : a ≤ k := Nat.le_of_not_lt (fun hlt ↦ hkb (hlt.trans hab))
    have hka : r + (k - a) / d * d = k := by
      calc r + (k - a) / d * d
          = a + ((k - a) / d * d + (k - a) % d) := by dsimp [r]; ring
        _ = a + (k - a) := by rw [hq_eq]
        _ = k := Nat.add_sub_of_le hka_le
    simpa [hka] using hcomm ((k - a) / d)

/-- If a subsequence of iterates $(f^{[m_k]}(z_0))_{k \in \mathbb{N}}$ diverges to $\infty$, then
all forward iterates $j \mapsto f^{[j]}(z_0)$ are pairwise distinct. -/
theorem injective_iterate_of_tendsto_cobounded {f : ℂ → ℂ} {z₀ : ℂ} {m : ℕ → ℕ}
    (hesc : Tendsto (fun k ↦ f^[m k] z₀) atTop (Bornology.cobounded ℂ)) :
    Function.Injective (fun j : ℕ ↦ f^[j] z₀) := by
  intro a b heq
  wlog hab : a ≤ b generalizing a b
  · exact (this heq.symm (le_of_not_ge hab)).symm
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · exfalso
    let M : ℝ := ‖z₀‖ + (Finset.range (b + 1)).sup' Finset.nonempty_range_add_one
      (fun r ↦ ‖f^[r] z₀‖)
    have hnorm := tendsto_norm_atTop_iff_cobounded.mpr hesc
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hnorm (M + 1)).exists
    obtain ⟨r, hr_lt, hreq⟩ := eventually_periodic_iterate_of_eq f z₀ hlt heq (m k)
    have hr_le : ‖f^[r] z₀‖ ≤
        (Finset.range (b + 1)).sup' Finset.nonempty_range_add_one (fun r ↦ ‖f^[r] z₀‖) :=
      Finset.le_sup' (fun r ↦ ‖f^[r] z₀‖) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hr_lt))
    rw [hreq] at hk
    linarith [norm_nonneg z₀]

/-- If $(f^{[m_k]}(z_0))_{k \in \mathbb{N}}$ diverges to $\infty$, there exists a strictly
increasing record subsequence $n : \mathbb{N} \to \mathbb{N}$ with $n_0 = 0$,
$\lVert f^{[j]}(z_0) \rVert < \lVert f^{[n_k]}(z_0) \rVert$ for all $j < n_k$, and
$\lVert f^{[n_k]}(z_0) \rVert \to \infty$ as $k \to \infty$. -/
theorem exists_record_subseq_of_tendsto_cobounded {f : ℂ → ℂ} {z₀ : ℂ} {m : ℕ → ℕ}
    (hesc : Tendsto (fun k ↦ f^[m k] z₀) atTop (Bornology.cobounded ℂ)) :
    ∃ n : ℕ → ℕ, n 0 = 0 ∧ StrictMono n ∧
      (∀ k : ℕ, ∀ j < n k, ‖f^[j] z₀‖ < ‖f^[n k] z₀‖) ∧
      Tendsto (fun k ↦ ‖f^[n k] z₀‖) atTop atTop := by
  classical
  have hnorm : Tendsto (fun k ↦ ‖f^[m k] z₀‖) atTop atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr hesc
  have hex_gt : ∀ M : ℝ, ∃ r : ℕ, M < ‖f^[r] z₀‖ := fun M ↦ by
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hnorm (M + 1)).exists
    exact ⟨m k, by linarith⟩
  let recStep : ℕ → ℕ := fun prev ↦
    let M : ℝ := max (‖f^[prev] z₀‖) ((Finset.range (prev + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ ‖f^[j] z₀‖))
    Nat.find (hex_gt M)
  let n : ℕ → ℕ := fun k ↦ Nat.recOn k 0 (fun _ prev ↦ recStep prev)
  have hrec_gt : ∀ prev, ∀ j ≤ prev, ‖f^[j] z₀‖ < ‖f^[recStep prev] z₀‖ := by
    intro prev j hj
    let M : ℝ := max (‖f^[prev] z₀‖) ((Finset.range (prev + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ ‖f^[j] z₀‖))
    have hspec : M < ‖f^[Nat.find (hex_gt M)] z₀‖ := Nat.find_spec (hex_gt M)
    have hsup : ‖f^[j] z₀‖ ≤ M :=
      (Finset.le_sup' (fun j ↦ ‖f^[j] z₀‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)
    exact hsup.trans_lt hspec
  have hrec_lt : ∀ prev, prev < recStep prev := fun prev ↦ by
    by_contra hle
    have hj : recStep prev ≤ prev := not_lt.mp hle
    exact (hrec_gt prev (recStep prev) hj).false
  have hstrict : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ hrec_lt (n k)
  have hrec_min : ∀ k j, j < n k → ‖f^[j] z₀‖ < ‖f^[n k] z₀‖ := by
    intro k
    cases k with
    | zero => intro j hj; exfalso; exact Nat.not_lt_zero j hj
    | succ k =>
      intro j hj
      let M : ℝ := max (‖f^[n k] z₀‖) ((Finset.range (n k + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ‖f^[i] z₀‖))
      rcases le_or_gt j (n k) with hj_le | hj_gt
      · exact hrec_gt (n k) j hj_le
      · have hmin := Nat.find_min (hex_gt M) hj
        have hle_M : ‖f^[j] z₀‖ ≤ M := not_lt.mp hmin
        have hspec : M < ‖f^[n (k + 1)] z₀‖ := Nat.find_spec (hex_gt M)
        exact hle_M.trans_lt hspec
  have hex_atTop : Tendsto (fun k ↦ ‖f^[n k] z₀‖) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    obtain ⟨r₀, hr₀⟩ := hex_gt R
    obtain ⟨k₀, hk₀⟩ := (Filter.tendsto_atTop.mp hstrict.tendsto_atTop (r₀ + 1)).exists
    refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩
    have hr_lt : r₀ < n k := by
      have := hk₀.trans (hstrict.monotone hk)
      omega
    exact hr₀.le.trans (hrec_min k r₀ hr_lt).le
  exact ⟨n, rfl, hstrict, hrec_min, hex_atTop⟩

end RecordSubsequence

/-! ### Part 2: Admissible Radii and Compact Exhaustion Geometry -/

section ExhaustionGeometry

/-- Existence of the strictly decreasing upper-bound radii
$(\widetilde{\delta}_k)_{k \in \mathbb{N}}$ associated with a record subsequence
$(n_k)_{k \in \mathbb{N}}$. -/
theorem exists_deltaTilde {f : ℂ → ℂ} {z₀ : ℂ} {n : ℕ → ℕ}
    (_hn0 : n 0 = 0) (hn_strict : StrictMono n)
    (hrec : ∀ k : ℕ, ∀ j < n k, ‖f^[j] z₀‖ < ‖f^[n k] z₀‖) :
    ∃ δTilde : ℕ → ℝ,
      (∀ k, 0 < δTilde k) ∧
      (∀ k, δTilde k < 1) ∧
      (∀ k, δTilde (k + 1) < δTilde k / 2) ∧
      (∀ k, δTilde k < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4) ∧
      (∀ k, 1 ≤ k → ∀ j < n k, δTilde k < (‖f^[n k] z₀‖ - ‖f^[j] z₀‖) / 4) := by
  let z : ℕ → ℂ := fun j ↦ f^[j] z₀
  have hgap_succ : ∀ k, 0 < (‖z (n (k + 1))‖ - ‖z (n k)‖) / 4 := fun k ↦ by
    have hlt := hrec (k + 1) (n k) (hn_strict (Nat.lt_succ_self k))
    linarith
  have hn_pos_of_pos : ∀ k, 1 ≤ k → 0 < n k := fun k hk ↦ by
    have hlt : n 0 < n k := hn_strict (by omega)
    omega
  let gapPrev : ℕ → ℝ := fun k ↦
    if hk : 1 ≤ k then
      ((Finset.range (n k)).image (fun j ↦ (‖z (n k)‖ - ‖z j‖) / 4)).min'
        (Finset.Nonempty.image (Finset.nonempty_range_iff.mpr (hn_pos_of_pos k hk).ne') _)
    else 1
  have hgap_prev : ∀ k, 0 < gapPrev k := fun k ↦ by
    dsimp [gapPrev]
    split_ifs with hk
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, hj_eq⟩
      rw [← hj_eq]
      have hlt := hrec k j (Finset.mem_range.mp hj)
      dsimp [z]
      linarith
    · exact one_pos
  have hgap_prev_le : ∀ k, 1 ≤ k → ∀ j < n k, gapPrev k ≤ (‖z (n k)‖ - ‖z j‖) / 4 := by
    intro k hk j hj
    change (if hk' : 1 ≤ k then _ else 1) ≤ (‖z (n k)‖ - ‖z j‖) / 4
    rw [dite_eq_left hk]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
  let δ₀ : ℝ := min ((‖z (n 1)‖ - ‖z (n 0)‖) / 4) 1 / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (lt_min (hgap_succ 0) one_pos)
  let step : ℕ → ℝ → ℝ := fun k prev ↦
    min (gapPrev (k + 1)) (min ((‖z (n (k + 2))‖ - ‖z (n (k + 1))‖) / 4) (prev / 2)) / 2
  let δTilde : ℕ → ℝ := fun k ↦ Nat.recOn k δ₀ step
  have hpos : ∀ k, 0 < δTilde k := fun k ↦ by
    induction k with
    | zero => exact hδ₀_pos
    | succ k ih =>
      dsimp [δTilde, step]
      exact half_pos (lt_min (hgap_prev (k + 1)) (lt_min (hgap_succ (k + 1)) (half_pos ih)))
  have hlt_half : ∀ k, δTilde (k + 1) < δTilde k / 2 := fun k ↦ by
    change step k (δTilde k) < δTilde k / 2
    dsimp [step]
    have hmin_le : min (gapPrev (k + 1))
        (min ((‖z (n (k + 2))‖ - ‖z (n (k + 1))‖) / 4) (δTilde k / 2)) ≤ δTilde k / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hpos_m : 0 < min (gapPrev (k + 1))
        (min ((‖z (n (k + 2))‖ - ‖z (n (k + 1))‖) / 4) (δTilde k / 2)) :=
      lt_min (hgap_prev (k + 1)) (lt_min (hgap_succ (k + 1)) (half_pos (hpos k)))
    linarith
  have hlt_one : ∀ k, δTilde k < 1 := fun k ↦ by
    induction k with
    | zero =>
      dsimp [δTilde, δ₀]
      have h1 : min ((‖z (n 1)‖ - ‖z (n 0)‖) / 4) 1 ≤ 1 := min_le_right _ _
      linarith
    | succ k ih =>
      have hk := hlt_half k
      linarith
  have hlt_succ : ∀ k, δTilde k < (‖z (n (k + 1))‖ - ‖z (n k)‖) / 4 := fun k ↦ by
    cases k with
    | zero =>
      dsimp [δTilde, δ₀]
      have h1 : min ((‖z (n 1)‖ - ‖z (n 0)‖) / 4) 1 ≤ (‖z (n 1)‖ - ‖z (n 0)‖) / 4 :=
        min_le_left _ _
      have h0 : 0 < min ((‖z (n 1)‖ - ‖z (n 0)‖) / 4) 1 := lt_min (hgap_succ 0) one_pos
      linarith
    | succ k =>
      change step k (δTilde k) < (‖z (n (k + 2))‖ - ‖z (n (k + 1))‖) / 4
      dsimp [step]
      have h1 : min (gapPrev (k + 1))
          (min ((‖z (n (k + 2))‖ - ‖z (n (k + 1))‖) / 4) (δTilde k / 2)) ≤
          (‖z (n (k + 2))‖ - ‖z (n (k + 1))‖) / 4 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h0 : 0 < min (gapPrev (k + 1))
          (min ((‖z (n (k + 2))‖ - ‖z (n (k + 1))‖) / 4) (δTilde k / 2)) :=
        lt_min (hgap_prev (k + 1)) (lt_min (hgap_succ (k + 1)) (half_pos (hpos k)))
      linarith
  have hlt_prev : ∀ k, 1 ≤ k → ∀ j < n k, δTilde k < (‖z (n k)‖ - ‖z j‖) / 4 := by
    intro k hk j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    change step m (δTilde m) < (‖z (n (m + 1))‖ - ‖z j‖) / 4
    dsimp [step]
    have h1 : min (gapPrev (m + 1))
        (min ((‖z (n (m + 2))‖ - ‖z (n (m + 1))‖) / 4) (δTilde m / 2)) ≤
        (‖z (n (m + 1))‖ - ‖z j‖) / 4 :=
      (min_le_left _ _).trans (hgap_prev_le (m + 1) hk j hj)
    have h0 : 0 < min (gapPrev (m + 1))
        (min ((‖z (n (m + 2))‖ - ‖z (n (m + 1))‖) / 4) (δTilde m / 2)) :=
      lt_min (hgap_prev (m + 1)) (lt_min (hgap_succ (m + 1)) (half_pos (hpos m)))
    linarith
  exact ⟨δTilde, hpos, hlt_one, hlt_half, hlt_succ, hlt_prev⟩

/-- Any positive sequence satisfying $\widetilde{\delta}_{k+1} < \widetilde{\delta}_k / 2$ is
antitone. -/
theorem deltaTilde_antitone {δTilde : ℕ → ℝ} (hpos : ∀ k, 0 < δTilde k)
    (hhalf : ∀ k, δTilde (k + 1) < δTilde k / 2) : Antitone δTilde :=
  antitone_nat_of_succ_le fun k ↦ (hhalf k).le.trans (half_le_self (hpos k).le)

/-- Geometric decay bound $\widetilde{\delta}_k \le (1 / 2)^k \widetilde{\delta}_0$. -/
theorem deltaTilde_le_half_pow {δTilde : ℕ → ℝ} (_hpos : ∀ k, 0 < δTilde k)
    (hhalf : ∀ k, δTilde (k + 1) < δTilde k / 2) (k : ℕ) :
    δTilde k ≤ (1 / 2 : ℝ) ^ k * δTilde 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc δTilde (k + 1) ≤ δTilde k / 2 := (hhalf k).le
      _ = (1 / 2 : ℝ) * δTilde k := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * δTilde 0) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) * δTilde 0 := by ring

/-- Closed disc $D_k = \overline{D(f^{[n_k]}(z_0), \delta_k)}$ around the $k$-th record iterate. -/
noncomputable def geomD (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℝ) (k : ℕ) : Set ℂ :=
  closedBall (f^[n k] z₀) (δ k)

/-- Definitional unfolding of `geomD`. -/
@[simp]
theorem geomD_def (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℝ) (k : ℕ) :
    geomD f z₀ n δ k = closedBall (f^[n k] z₀) (δ k) := rfl

/-- Compact exhaustion set $H_k$: $H_0 = \emptyset$ and
$H_{k+1} = \overline{D(0, \|f^{[n_{k+1}]}(z_0)\| - 2\delta_{k+1})}$. -/
noncomputable def geomH (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℝ) : ℕ → Set ℂ
  | 0 => ∅
  | k + 1 => closedBall 0 (‖f^[n (k + 1)] z₀‖ - 2 * δ (k + 1))

/-- Evaluation of `geomH` at $0$. -/
@[simp]
theorem geomH_zero (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℝ) :
    geomH f z₀ n δ 0 = ∅ := rfl

/-- Evaluation of `geomH` at $k + 1$. -/
@[simp]
theorem geomH_succ (f : ℂ → ℂ) (z₀ : ℂ) (n : ℕ → ℕ) (δ : ℕ → ℝ) (k : ℕ) :
    geomH f z₀ n δ (k + 1) = closedBall 0 (‖f^[n (k + 1)] z₀‖ - 2 * δ (k + 1)) := rfl

private lemma norm_subseq_mono {f : ℂ → ℂ} {z₀ : ℂ} {n : ℕ → ℕ}
    {δTilde δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < δTilde k)
    (hδT_succ : ∀ k, δTilde k < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4)
    {a b : ℕ} (hab : a ≤ b) :
    ‖f^[n a] z₀‖ ≤ ‖f^[n b] z₀‖ := by
  induction hab with
  | refl => rfl
  | @step m _ ih =>
    exact ih.trans (by linarith [hδT_succ m, hδ_pos m, hδ_lt m])

/-- Pairwise disjointness of the closed discs $D_j$ and $D_k$ for $j \ne k$. -/
theorem geomD_disjoint_geomD {f : ℂ → ℂ} {z₀ : ℂ} {n : ℕ → ℕ}
    {δTilde δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < δTilde k)
    (hδT_anti : Antitone δTilde)
    (hδT_succ : ∀ k, δTilde k < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4)
    {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (geomD f z₀ n δ j) (geomD f z₀ n δ k) := by
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
  let z : ℕ → ℂ := fun i ↦ f^[i] z₀
  have hmono_z : ‖z (n (j + 1))‖ ≤ ‖z (n k)‖ :=
    norm_subseq_mono hδ_pos hδ_lt hδT_succ hlt
  have hdist_gt : δ j + δ k < ‖z (n k) - z (n j)‖ := by
    have hj_lt : δ j < (‖z (n (j + 1))‖ - ‖z (n j)‖) / 4 := (hδ_lt j).trans (hδT_succ j)
    have hk_lt : δ k < δTilde j := (hδ_lt k).trans_le (hδT_anti hlt.le)
    have hk_lt' : δ k < (‖z (n (j + 1))‖ - ‖z (n j)‖) / 4 := hk_lt.trans (hδT_succ j)
    have htri : ‖z (n k)‖ - ‖z (n j)‖ ≤ ‖z (n k) - z (n j)‖ := norm_sub_norm_le _ _
    dsimp [z] at hmono_z hj_lt hk_lt' htri ⊢
    linarith [hδ_pos j, hδ_pos k]
  rw [geomD_def, geomD_def, disjoint_left]
  intro w hwj hwk
  rw [mem_closedBall, dist_eq_norm] at hwj hwk
  have htri : ‖z (n k) - z (n j)‖ ≤ ‖w - z (n j)‖ + ‖w - z (n k)‖ := by
    rw [norm_sub_rev w (z (n k))]
    simpa [add_comm] using norm_add_le (z (n k) - w) (w - z (n j))
  linarith

/-- For $j < k$, $D_j \subseteq \mathrm{int}(H_k)$. -/
theorem geomD_subset_geomH {f : ℂ → ℂ} {z₀ : ℂ} {n : ℕ → ℕ}
    {δTilde δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < δTilde k)
    (hδT_anti : Antitone δTilde)
    (hδT_succ : ∀ k, δTilde k < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4)
    {j k : ℕ} (hjk : j < k) :
    geomD f z₀ n δ j ⊆ interior (geomH f z₀ n δ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hjk).ne'
  have hjm : j ≤ m := Nat.lt_succ_iff.mp hjk
  have hr_pos : 0 < ‖f^[n (m + 1)] z₀‖ - 2 * δ (m + 1) := by
    have h1 : δ (m + 1) < (‖f^[n (m + 1)] z₀‖ - ‖f^[n m] z₀‖) / 4 :=
      (hδ_lt (m + 1)).trans_le ((hδT_anti (Nat.le_succ m)).trans (hδT_succ m).le)
    have h0 := hδ_pos (m + 1)
    linarith [norm_nonneg (f^[n m] z₀)]
  intro w hw
  rw [geomH_succ, interior_closedBall (0 : ℂ) hr_pos.ne', mem_ball_zero_iff]
  rw [geomD_def, mem_closedBall, dist_eq_norm] at hw
  have hmono_z : ‖f^[n (j + 1)] z₀‖ ≤ ‖f^[n (m + 1)] z₀‖ :=
    norm_subseq_mono hδ_pos hδ_lt hδT_succ (Nat.succ_le_succ hjm)
  have hδj : δ j < (‖f^[n (j + 1)] z₀‖ - ‖f^[n j] z₀‖) / 4 := (hδ_lt j).trans (hδT_succ j)
  have hδm1 : δ (m + 1) < (‖f^[n (j + 1)] z₀‖ - ‖f^[n j] z₀‖) / 4 :=
    (hδ_lt (m + 1)).trans_le ((hδT_anti (by omega : j ≤ m + 1)).trans (hδT_succ j).le)
  have htri : ‖w‖ ≤ ‖w - f^[n j] z₀‖ + ‖f^[n j] z₀‖ := by
    simpa using norm_add_le (w - f^[n j] z₀) (f^[n j] z₀)
  linarith [hδ_pos j, hδ_pos (m + 1)]

/-- For $k \le j$, $H_k$ and $D_j$ are disjoint. -/
theorem geomH_disjoint_geomD {f : ℂ → ℂ} {z₀ : ℂ} {n : ℕ → ℕ}
    {δTilde δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < δTilde k)
    (hδT_anti : Antitone δTilde)
    (hδT_succ : ∀ k, δTilde k < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4)
    {j k : ℕ} (hkj : k ≤ j) :
    Disjoint (geomH f z₀ n δ k) (geomD f z₀ n δ j) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [geomH_succ, geomD_def, disjoint_left]
    intro w hwH hwD
    rw [mem_closedBall_zero_iff] at hwH
    rw [mem_closedBall, dist_eq_norm] at hwD
    have htri : ‖f^[n j] z₀‖ ≤ ‖w‖ + ‖w - f^[n j] z₀‖ := by
      simpa [norm_sub_rev] using norm_add_le w (f^[n j] z₀ - w)
    rcases eq_or_lt_of_le hkj with rfl | hm_lt
    · linarith [hδ_pos (m + 1)]
    · have hmono_z : ‖f^[n (m + 2)] z₀‖ ≤ ‖f^[n j] z₀‖ :=
        norm_subseq_mono hδ_pos hδ_lt hδT_succ hm_lt
      have hδj : δ j < (‖f^[n (m + 2)] z₀‖ - ‖f^[n (m + 1)] z₀‖) / 4 :=
        (hδ_lt j).trans_le ((hδT_anti hm_lt.le).trans (hδT_succ (m + 1)).le)
      linarith [hδ_pos (m + 1), hδ_pos j, hδ_lt (m + 1), hδT_succ (m + 1)]

/-- Nested interior inclusion $H_k \subseteq \mathrm{int}(H_{k+1})$. -/
theorem geomH_subset_interior_geomH_succ {f : ℂ → ℂ} {z₀ : ℂ} {n : ℕ → ℕ}
    {δTilde δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < δTilde k)
    (hδT_anti : Antitone δTilde)
    (hδT_succ : ∀ k, δTilde k < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4)
    (k : ℕ) :
    geomH f z₀ n δ k ⊆ interior (geomH f z₀ n δ (k + 1)) := by
  have hr_pos : 0 < ‖f^[n (k + 1)] z₀‖ - 2 * δ (k + 1) := by
    have h1 : δ (k + 1) < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4 :=
      (hδ_lt (k + 1)).trans_le ((hδT_anti (Nat.le_succ k)).trans (hδT_succ k).le)
    have h0 := hδ_pos (k + 1)
    linarith [norm_nonneg (f^[n k] z₀)]
  cases k with
  | zero => simp
  | succ m =>
    intro w hw
    rw [geomH_succ, interior_closedBall (0 : ℂ) hr_pos.ne', mem_ball_zero_iff]
    rw [geomH_succ, mem_closedBall_zero_iff] at hw
    have h1 : δ (m + 2) < (‖f^[n (m + 2)] z₀‖ - ‖f^[n (m + 1)] z₀‖) / 4 :=
      (hδ_lt (m + 2)).trans_le ((hδT_anti (Nat.le_succ (m + 1))).trans (hδT_succ (m + 1)).le)
    linarith [hδ_pos (m + 1), hδ_pos (m + 2)]

/-- Every earlier orbit point $f^{[j]}(z_0)$ ($j < n_k$, $k \ge 1$) lies in
$\mathrm{int}(H_k)$. -/
theorem iterate_mem_interior_geomH {f : ℂ → ℂ} {z₀ : ℂ} {n : ℕ → ℕ}
    {δTilde δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < δTilde k)
    (hδT_prev : ∀ k, 1 ≤ k → ∀ j < n k, δTilde k < (‖f^[n k] z₀‖ - ‖f^[j] z₀‖) / 4)
    {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j < n k) :
    f^[j] z₀ ∈ interior (geomH f z₀ n δ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have h1 : δ (m + 1) < (‖f^[n (m + 1)] z₀‖ - ‖f^[j] z₀‖) / 4 :=
    (hδ_lt (m + 1)).trans (hδT_prev (m + 1) hk j hj)
  have hr_pos : 0 < ‖f^[n (m + 1)] z₀‖ - 2 * δ (m + 1) := by
    have h0 := hδ_pos (m + 1)
    linarith [norm_nonneg (f^[j] z₀)]
  rw [geomH_succ, interior_closedBall (0 : ℂ) hr_pos.ne', mem_ball_zero_iff]
  linarith [hδ_pos (m + 1)]

/-- Exhaustion $\bigcup_{k \in \mathbb{N}} \mathrm{int}(H_k) = \mathbb{C}$. -/
theorem iUnion_interior_geomH_eq_univ {f : ℂ → ℂ} {z₀ : ℂ} {n : ℕ → ℕ}
    {δTilde δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_lt : ∀ k, δ k < δTilde k)
    (hδT_lt1 : ∀ k, δTilde k < 1) (hδT_anti : Antitone δTilde)
    (hδT_succ : ∀ k, δTilde k < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4)
    (hesc : Tendsto (fun k ↦ ‖f^[n k] z₀‖) atTop atTop) :
    (⋃ k, interior (geomH f z₀ n δ k)) = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun z _ ↦ ?_
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hesc (‖z‖ + 4)).exists
  refine mem_iUnion.mpr ⟨k + 1, ?_⟩
  have h1 : δ (k + 1) < (‖f^[n (k + 1)] z₀‖ - ‖f^[n k] z₀‖) / 4 :=
    (hδ_lt (k + 1)).trans_le ((hδT_anti (Nat.le_succ k)).trans (hδT_succ k).le)
  have h0 := hδ_pos (k + 1)
  have hr_pos : 0 < ‖f^[n (k + 1)] z₀‖ - 2 * δ (k + 1) := by
    linarith [norm_nonneg (f^[n k] z₀)]
  have hδ1 : δ (k + 1) < 1 := (hδ_lt (k + 1)).trans (hδT_lt1 (k + 1))
  have hmono : ‖f^[n k] z₀‖ ≤ ‖f^[n (k + 1)] z₀‖ :=
    norm_subseq_mono hδ_pos hδ_lt hδT_succ (Nat.le_succ k)
  rw [geomH_succ, interior_closedBall (0 : ℂ) hr_pos.ne', mem_ball_zero_iff]
  linarith

end ExhaustionGeometry

/-! ### Part 3: Analytic Order Bounds and Skew-Product Perturbation Estimates -/

section SkewLinearPerturbation

/-- Iterates of a fiber-linear skew-product $F_h$ with entire $f, g, h$ are entire on
$\mathbb{C}^2$. -/
theorem differentiable_iterate_linearSkewProduct {f g h : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (j : ℕ) :
    Differentiable ℂ (linearSkewProduct f g h)^[j] :=
  (differentiable_linearSkewProduct hf hg hh).iterate j

/-- For entire $f, g, h$ and fixed $z_0 \in \mathbb{C}$, $w \mapsto \pi_z(F_h^{[j]}(z_0, w))$ is
entire. -/
theorem differentiable_projZ_linearSkewProduct_iterate {f g h : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (j : ℕ) (z₀ : ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ projZ ((linearSkewProduct f g h)^[j] !₂[z₀, w])) := by
  have hmk : Differentiable ℂ (fun w : ℂ ↦ !₂[z₀, w]) := by
    rw [show (fun w : ℂ ↦ !₂[z₀, w]) = fun w ↦ WithLp.toLp 2 ![z₀, w] from rfl]
    rw [← (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).comp_differentiable_iff]
    rw [differentiable_pi]
    intro i
    fin_cases i
    · exact differentiable_const z₀
    · exact differentiable_id
  exact differentiable_projZ.comp ((differentiable_iterate_linearSkewProduct hf hg hh j).comp hmk)

/-- On the invariant fiber $w = 0$ ($g(0) = 0$), $\pi_z(F_h^{[j]}(z_0, 0)) = f^{[j]}(z_0)$ for
every $h$. -/
theorem projZ_linearSkewProduct_iterate_zero_w {f g h : ℂ → ℂ} (hg0 : g 0 = 0)
    (j : ℕ) (z₀ : ℂ) :
    projZ ((linearSkewProduct f g h)^[j] !₂[z₀, 0]) = f^[j] z₀ := by
  have heq : linearSkewProduct f g h = skewProduct f g (fun z _ ↦ h z) := rfl
  rw [heq, skewProduct_iterate_fiber_zero hg0 j z₀, projZ_mk]

/-- One-step recurrence for $\pi_z(F_h^{[j+1]}(z_0, w))$. -/
theorem projZ_linearSkewProduct_iterate_step {f g h : ℂ → ℂ} (j : ℕ) (z₀ w : ℂ) :
    projZ ((linearSkewProduct f g h)^[j + 1] !₂[z₀, w]) =
      f (projZ ((linearSkewProduct f g h)^[j] !₂[z₀, w])) +
        g^[j] w * h (projZ ((linearSkewProduct f g h)^[j] !₂[z₀, w])) := by
  rw [Function.iterate_succ_apply']
  have hdecomp : (linearSkewProduct f g h)^[j] !₂[z₀, w] =
      !₂[projZ ((linearSkewProduct f g h)^[j] !₂[z₀, w]), g^[j] w] := by
    ext i
    fin_cases i
    · rfl
    · have hpw : projW ((linearSkewProduct f g h)^[j] !₂[z₀, w]) = g^[j] w :=
        projW_skewProduct_iterate (h := fun z _ ↦ h z) j z₀ w
      exact hpw
  conv_lhs => rw [hdecomp, linearSkewProduct_apply, projZ_mk]

/-- Agreement of $F_{h_1}^{[j]}(z_0, w)$ and $F_{h_2}^{[j]}(z_0, w)$ when $h_1$ and $h_2$ agree
along the first $m$ projected orbit points. -/
theorem projZ_linearSkewProduct_iterate_eq_of_eqOn {f g h₁ h₂ : ℂ → ℂ}
    {m : ℕ} {z₀ w : ℂ}
    (heq : ∀ j < m, h₁ (projZ ((linearSkewProduct f g h₁)^[j] !₂[z₀, w])) =
      h₂ (projZ ((linearSkewProduct f g h₁)^[j] !₂[z₀, w]))) :
    ∀ j ≤ m, (linearSkewProduct f g h₁)^[j] !₂[z₀, w] =
      (linearSkewProduct f g h₂)^[j] !₂[z₀, w] := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < m := hj
    have ih_j := ih hj_lt.le
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih_j]
    have hdecomp : (linearSkewProduct f g h₁)^[j] !₂[z₀, w] =
        !₂[projZ ((linearSkewProduct f g h₁)^[j] !₂[z₀, w]), g^[j] w] := by
      ext i
      fin_cases i
      · rfl
      · have hpw : projW ((linearSkewProduct f g h₁)^[j] !₂[z₀, w]) = g^[j] w :=
          projW_skewProduct_iterate (h := fun z _ ↦ h₁ z) j z₀ w
        exact hpw
    rw [hdecomp, linearSkewProduct_apply, linearSkewProduct_apply, heq j hj_lt]

/-- Every positive iterate $g^{[m]}$ ($m \ge 1$) of a nonconstant entire function $g$ is
nonconstant. -/
theorem iterate_ne_const_of_ne_const {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg_nc : ∃ w₁ w₂ : ℂ, g w₁ ≠ g w₂) (m : ℕ) (hm : 1 ≤ m) :
    ∃ w₁ w₂ : ℂ, g^[m] w₁ ≠ g^[m] w₂ := by
  have hopen : IsOpenMap g := by
    rcases (hg.differentiableOn.analyticOnNhd isOpen_univ).is_constant_or_isOpenMap with
      ⟨c, hc⟩ | hopen
    · obtain ⟨w₁, w₂, hne⟩ := hg_nc
      exact False.elim (hne (by rw [hc w₁, hc w₂]))
    · exact hopen
  have hopen_iter : ∀ k : ℕ, 1 ≤ k → IsOpenMap (g^[k]) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simpa using hopen
    | @succ k _ ih =>
      rw [Function.iterate_succ']
      exact hopen.comp ih
  have hopen_m := hopen_iter m hm
  have hU_open : IsOpen ((g^[m]) '' Set.univ) := hopen_m Set.univ isOpen_univ
  by_contra hconst
  push Not at hconst
  have himg_sub : (g^[m]) '' Set.univ ⊆ {g^[m] 0} := by
    rintro _ ⟨w, _, rfl⟩
    exact hconst w 0
  have heq_sing : (g^[m]) '' Set.univ = {g^[m] 0} :=
    Subset.antisymm himg_sub (singleton_subset_iff.mpr ⟨0, mem_univ 0, rfl⟩)
  have hopen_sing : IsOpen ({g^[m] 0} : Set ℂ) := heq_sing ▸ hU_open
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_sing (g^[m] 0) rfl
  have hmem : g^[m] 0 + ((r / 2 : ℝ) : ℂ) ∈ ball (g^[m] 0) r := by
    rw [mem_ball, dist_eq_norm]
    simpa [abs_of_pos hr] using half_lt_self hr
  have heq0 := mem_singleton_iff.mp (hball hmem)
  have hr0 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination heq0
  have : r / 2 = 0 := Complex.ofReal_eq_zero.mp hr0
  linarith

/-- A nonconstant entire function $\varphi : \mathbb{C} \to \mathbb{C}$ satisfies
$\varphi(w) \ne \varphi(0)$ on a punctured neighborhood of $0$. -/
theorem analytic_eventually_ne_zero_and_nc_at_zero {φ : ℂ → ℂ}
    (hφ : Differentiable ℂ φ) (hφ_nc : ∃ w₁ w₂ : ℂ, φ w₁ ≠ φ w₂) :
    (∀ᶠ w in 𝓝[≠] (0 : ℂ), φ w ≠ φ 0) := by
  have han : AnalyticAt ℂ (fun w ↦ φ w - φ 0) 0 :=
    ((hφ.differentiableOn.analyticOnNhd isOpen_univ) 0 (mem_univ 0)).sub analyticAt_const
  rcases han.eventually_eq_zero_or_eventually_ne_zero with hev0 | hevne
  · exfalso
    have hall : ∀ w : ℂ, φ w - φ 0 = 0 := fun w ↦ by
      have hid := (hφ.sub_const (φ 0)).differentiableOn.analyticOnNhd isOpen_univ
      exact hid.eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (mem_univ 0) ((hev0.filter_mono nhdsWithin_le_nhds).frequently)
        (mem_univ w)
    obtain ⟨w₁, w₂, hne⟩ := hφ_nc
    have h1 : φ w₁ = φ 0 := sub_eq_zero.mp (hall w₁)
    have h2 : φ w₂ = φ 0 := sub_eq_zero.mp (hall w₂)
    exact hne (h1.trans h2.symm)
  · filter_upwards [hevne] with w hw
    exact sub_ne_zero.mp hw

private lemma lipschitz_bound_on_closedBall {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ) (c : ℂ) (r : ℝ)
    (hr : 0 ≤ r) :
    ∃ L : ℝ, 0 < L ∧ ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, ‖φ y - φ x‖ ≤ L * ‖y - x‖ := by
  have hcont : ContinuousOn (fun z ↦ ‖deriv φ z‖) (closedBall c r) :=
    ((hφ.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl).norm.continuousOn
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall c r).exists_isMaxOn ⟨c, mem_closedBall_self hr⟩ hcont
  let L : ℝ := ‖deriv φ z₀‖ + 1
  refine ⟨L, by positivity, fun x hx y hy ↦ ?_⟩
  have hdiff : ∀ z ∈ closedBall c r, HasDerivAt φ (deriv φ z) z := fun z _ ↦ (hφ z).hasDerivAt
  have hnorm : ∀ z ∈ closedBall c r, ‖deriv φ z‖ ≤ L := fun z hz ↦
    (hz₀ hz).trans (by dsimp [L]; linarith)
  simpa [norm_sub_rev] using (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hdiff z hz).hasDerivWithinAt) hnorm hx hy

/-- Local vanishing-order bounds $(a / 2) \|w\|^d \le \|\varphi(w) - \varphi(0)\| \le 2 a \|w\|^d$
($d \ge 1$, $a > 0$) near $0$ for any nonconstant entire function $\varphi$. -/
theorem analytic_sub_at_zero_bounds {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    (hφ_nc : ∃ w₁ w₂ : ℂ, φ w₁ ≠ φ w₂) :
    ∃ (d : ℕ) (a r₀ : ℝ), 1 ≤ d ∧ 0 < a ∧ 0 < r₀ ∧
      ∀ w ∈ ball (0 : ℂ) r₀,
        (a / 2) * ‖w‖ ^ d ≤ ‖φ w - φ 0‖ ∧ ‖φ w - φ 0‖ ≤ (2 * a) * ‖w‖ ^ d := by
  let ψ : ℂ → ℂ := fun w ↦ φ w - φ 0
  have hψ_diff : Differentiable ℂ ψ := hφ.sub_const (φ 0)
  have hψ_an : AnalyticAt ℂ ψ 0 := (hψ_diff.differentiableOn.analyticOnNhd isOpen_univ) 0 trivial
  obtain ⟨p, r_p, hp⟩ := hψ_an
  have hp_at : HasFPowerSeriesAt ψ p 0 := ⟨r_p, hp⟩
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hp0_at : HasFPowerSeriesAt ψ 0 0 := ⟨r_p, hp0 ▸ hp⟩
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ψ w = 0 := hp0_at.eventually_eq_zero
    have hall : ∀ w : ℂ, ψ w = 0 := fun w ↦
      ((hψ_diff.differentiableOn.analyticOnNhd
          isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (mem_univ 0)
        (hev.filter_mono nhdsWithin_le_nhds).frequently (mem_univ w))
    obtain ⟨w₁, w₂, hne⟩ := hφ_nc
    have h1 : φ w₁ = φ 0 := sub_eq_zero.mp (hall w₁)
    have h2 : φ w₂ = φ 0 := sub_eq_zero.mp (hall w₂)
    exact hne (h1.trans h2.symm)
  let d : ℕ := p.order
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    have hcoeff0 : p 0 ≠ 0 := by
      have hne := p.apply_order_ne_zero hp_ne
      rwa [show p.order = 0 from hd_eq] at hne
    have hψ0 : ψ 0 = 0 := sub_self (φ 0)
    have hp0_eq : p.coeff 0 = ψ 0 := by
      simpa using hp.coeff_zero 1
    have h0_eq : p.coeff 0 = 0 := hp0_eq.trans hψ0
    apply hcoeff0
    refine ContinuousMultilinearMap.ext fun m ↦ ?_
    have hm : m = fun _ ↦ 1 := Subsingleton.elim m (fun _ ↦ 1)
    rw [hm]
    exact h0_eq
  let gSlope : ℂ → ℂ := (swap dslope 0)^[d] ψ
  have hg_cont : ContinuousAt gSlope 0 :=
    (hp_at.has_fpower_series_iterate_dslope_fslope d).continuousAt
  have hg0_ne : gSlope 0 ≠ 0 := hp_at.iterate_dslope_fslope_ne_zero hp_ne
  let a : ℝ := ‖gSlope 0‖
  have ha_pos : 0 < a := norm_pos_iff.mpr hg0_ne
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousAt_iff.mp hg_cont (a / 2) (half_pos ha_pos)
  refine ⟨d, a, r₀, hd_pos, ha_pos, hr₀_pos, fun w hw ↦ ?_⟩
  have hdist : ‖gSlope w - gSlope 0‖ < a / 2 := by
    simpa [dist_eq_norm] using hr₀ (by simpa [dist_eq_norm] using mem_ball_zero_iff.mp hw)
  have hnorm_lo : a / 2 ≤ ‖gSlope w‖ := by
    have h1 := norm_sub_norm_le (gSlope 0) (gSlope w)
    rw [norm_sub_rev] at h1
    linarith
  have hnorm_hi : ‖gSlope w‖ ≤ 2 * a := by
    have h1 : ‖gSlope w‖ - ‖gSlope 0‖ ≤ ‖gSlope w - gSlope 0‖ := norm_sub_norm_le _ _
    linarith
  have hfac : ψ w = w ^ d * gSlope w := by
    simpa [sub_zero, smul_eq_mul, d, gSlope] using
      hp_at.eq_pow_order_mul_iterate_dslope w
  change (a / 2) * ‖w‖ ^ d ≤ ‖ψ w‖ ∧ ‖ψ w‖ ≤ (2 * a) * ‖w‖ ^ d
  rw [hfac, norm_mul, norm_pow, mul_comm (‖w‖ ^ d) ‖gSlope w‖]
  exact ⟨mul_le_mul_of_nonneg_right hnorm_lo (pow_nonneg (norm_nonneg w) d),
    mul_le_mul_of_nonneg_right hnorm_hi (pow_nonneg (norm_nonneg w) d)⟩

/-- Quantitative perturbation bound $\|\pi_z(F_h^{[j]}(z_0, w)) - \pi_z(F_{h_0}^{[j]}(z_0, w))\|
\le C \|w\| \delta$ for $\|h - h_0\| \le \delta$ on $\overline{D(0, r_{\min})}$. -/
theorem projZ_linearSkewProduct_iterate_delta_pert_bound
    {f g h₀ : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hh₀ : Differentiable ℂ h₀) (hg0 : g 0 = 0) {z₀ : ℂ}
    {rad_min : ℝ} (hrad_pos : 0 < rad_min) (m : ℕ)
    (hprefix : ∀ j < m, ‖f^[j] z₀‖ < rad_min) :
    ∃ (r_w δ_max C : ℝ), 0 < r_w ∧ 0 < δ_max ∧ 0 < C ∧
      ∀ (w : ℂ), ‖w‖ ≤ r_w → ∀ (δ : ℝ), 0 ≤ δ → δ ≤ δ_max →
        ∀ (h : ℂ → ℂ), (∀ z ∈ closedBall (0 : ℂ) rad_min, ‖h z - h₀ z‖ ≤ δ) →
        ∀ j ≤ m, ‖projZ ((linearSkewProduct f g h)^[j] !₂[z₀, w]) -
          projZ ((linearSkewProduct f g h₀)^[j] !₂[z₀, w])‖ ≤ C * ‖w‖ * δ := by
  obtain ⟨Lg, _, hLg⟩ := lipschitz_bound_on_closedBall hg 0 1 zero_le_one
  obtain ⟨Lf, _, hLf⟩ := lipschitz_bound_on_closedBall hf 0 rad_min hrad_pos.le
  obtain ⟨Lh, _, hLh⟩ := lipschitz_bound_on_closedBall hh₀ 0 rad_min hrad_pos.le
  let Lg' : ℝ := max Lg 1
  have hLg'_ge : 1 ≤ Lg' := le_max_right _ _
  have hg_lip : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖g w‖ ≤ Lg' * ‖w‖ := fun w hw ↦ by
    have h := hLg 0 (mem_closedBall_self zero_le_one) w (mem_closedBall_zero_iff.mpr hw)
    rw [hg0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left Lg 1) (norm_nonneg w))
  let r_g : ℝ := (Lg' ^ m)⁻¹
  have hr_g_pos : 0 < r_g := by positivity
  have hg_iter_bound : ∀ (j : ℕ) (w : ℂ), j ≤ m → ‖w‖ ≤ r_g →
      ‖g^[j] w‖ ≤ Lg' ^ j * ‖w‖ ∧ ‖g^[j] w‖ ≤ 1 := by
    intro j w hj hw
    induction j with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      have hrg1 : r_g ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLg'_ge)
      exact ⟨le_refl _, hw.trans hrg1⟩
    | succ j ih =>
      obtain ⟨ih_le, ih_one⟩ := ih (Nat.le_of_succ_le hj)
      rw [Function.iterate_succ_apply']
      have h1 := hg_lip (g^[j] w) ih_one
      have h2 : Lg' * ‖g^[j] w‖ ≤ Lg' ^ (j + 1) * ‖w‖ := by
        calc Lg' * ‖g^[j] w‖ ≤ Lg' * (Lg' ^ j * ‖w‖) :=
              mul_le_mul_of_nonneg_left ih_le (by positivity)
          _ = Lg' ^ (j + 1) * ‖w‖ := by rw [pow_succ']; ring
      have h3 : Lg' ^ (j + 1) * ‖w‖ ≤ 1 := by
        have hp_le : Lg' ^ (j + 1) ≤ Lg' ^ m := pow_le_pow_right₀ hLg'_ge hj
        calc Lg' ^ (j + 1) * ‖w‖ ≤ Lg' ^ m * r_g :=
              mul_le_mul hp_le hw (norm_nonneg _) (by positivity)
          _ = 1 := by dsimp [r_g]; field_simp
      exact ⟨h1.trans h2, h1.trans (h2.trans h3)⟩
  let maxNorm : ℝ := if hm : 0 < m then
      ((Finset.range m).image (fun j ↦ ‖f^[j] z₀‖)).max'
        (Finset.Nonempty.image (Finset.nonempty_range_iff.mpr hm.ne') _)
    else 0
  have hmaxNorm_lt : maxNorm < rad_min := by
    dsimp [maxNorm]
    split_ifs with hm
    · rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact hprefix j (Finset.mem_range.mp hj)
    · exact hrad_pos
  have hle_maxNorm : ∀ i < m, ‖f^[i] z₀‖ ≤ maxNorm := fun i hi ↦ by
    have hm0 : 0 < m := Nat.zero_lt_of_lt hi
    change ‖f^[i] z₀‖ ≤ if hm : 0 < m then _ else 0
    rw [dite_eq_left hm0]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j ↦ ‖f^[j] z₀‖)
      (Finset.mem_range.mpr hi))
  let margin : ℝ := min (rad_min - maxNorm) 1
  have hmargin_pos : 0 < margin := lt_min (sub_pos.mpr hmaxNorm_lt) one_pos
  have hev_h0_ball : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j ∈ Finset.range m,
      ‖projZ ((linearSkewProduct f g h₀)^[j] !₂[z₀, w]) - f^[j] z₀‖ ≤ margin / 3 := by
    rw [Filter.eventually_all_finset]
    intro j _
    have hcont : ContinuousAt (fun w ↦ projZ ((linearSkewProduct f g h₀)^[j] !₂[z₀, w])) 0 :=
      (differentiable_projZ_linearSkewProduct_iterate hf hg hh₀ j z₀).continuous.continuousAt
    have h0 : projZ ((linearSkewProduct f g h₀)^[j] !₂[z₀, 0]) = f^[j] z₀ :=
      projZ_linearSkewProduct_iterate_zero_w hg0 j z₀
    have hmem : ∀ᶠ w in 𝓝 (0 : ℂ),
        projZ ((linearSkewProduct f g h₀)^[j] !₂[z₀, w]) ∈ closedBall (f^[j] z₀) (margin / 3) := by
      have hcb : closedBall (f^[j] z₀) (margin / 3) ∈ 𝓝 (f^[j] z₀) :=
        closedBall_mem_nhds (f^[j] z₀) (by positivity)
      have hct : ContinuousAt (fun w ↦ projZ ((linearSkewProduct f g h₀)^[j] !₂[z₀, w])) 0 :=
        hcont
      rw [ContinuousAt, h0] at hct
      exact hct hcb
    filter_upwards [hmem] with w hw
    simpa [mem_closedBall, dist_eq_norm] using hw
  obtain ⟨r_b, hr_b_pos, hr_b⟩ := Metric.eventually_nhds_iff.mp hev_h0_ball
  let r_w : ℝ := min (r_b / 2) r_g
  have hr_w_pos : 0 < r_w := lt_min (half_pos hr_b_pos) hr_g_pos
  let K : ℝ := Lf + Lg' ^ m * Lh + 1
  have hK_ge : 1 ≤ K := by dsimp [K]; linarith [show 0 ≤ Lf + Lg' ^ m * Lh by positivity]
  let C : ℝ := ((m : ℝ) + 1) * K ^ m * Lg' ^ m + 1
  have hC_pos : 0 < C := by positivity
  let δ_max : ℝ := margin / (3 * (C * r_w + 1))
  have hδ_max_pos : 0 < δ_max := by positivity
  refine ⟨r_w, δ_max, C, hr_w_pos, hδ_max_pos, hC_pos, fun w hw δ hδ0 hδ_le h hh j hj ↦ ?_⟩
  have hw_rb : dist w 0 < r_b := by
    rw [dist_zero_right]
    exact hw.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_b_pos))
  have hw_rg : ‖w‖ ≤ r_g := hw.trans (min_le_right _ _)
  have hsum_le : ∀ r ≤ m,
      (∑ s ∈ Finset.range r, K ^ s * (Lg' ^ m * ‖w‖ * δ)) ≤ C * ‖w‖ * δ := by
    intro r hr
    have hterm_le : ∀ s ∈ Finset.range r,
        K ^ s * (Lg' ^ m * ‖w‖ * δ) ≤ K ^ m * (Lg' ^ m * ‖w‖ * δ) := fun s hs ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK_ge ((Finset.mem_range.mp hs).le.trans hr))
        (by positivity)
    calc ∑ s ∈ Finset.range r, K ^ s * (Lg' ^ m * ‖w‖ * δ)
        ≤ ∑ _s ∈ Finset.range r, K ^ m * (Lg' ^ m * ‖w‖ * δ) := Finset.sum_le_sum hterm_le
      _ = (r : ℝ) * (K ^ m * (Lg' ^ m * ‖w‖ * δ)) := by simp
      _ ≤ ((m : ℝ) + 1) * (K ^ m * (Lg' ^ m * ‖w‖ * δ)) := by
          gcongr; linarith [show (r : ℝ) ≤ (m : ℝ) by exact_mod_cast hr]
      _ ≤ C * ‖w‖ * δ := by
          have h1 : ((m : ℝ) + 1) * K ^ m * Lg' ^ m ≤ C := by dsimp [C]; linarith
          have h2 : (((m : ℝ) + 1) * K ^ m * Lg' ^ m) * (‖w‖ * δ) ≤ C * (‖w‖ * δ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith
  have hstep_bound : ∀ i ≤ m,
      ‖projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w]) -
          projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w])‖ ≤
        (∑ s ∈ Finset.range i, K ^ s * (Lg' ^ m * ‖w‖ * δ)) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi_lt : i < m := hi
      have ih_i := ih hi_lt.le
      have hi_le_C : ‖projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w]) -
          projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w])‖ ≤ C * ‖w‖ * δ :=
        ih_i.trans (hsum_le i hi_lt.le)
      have hC_margin : C * ‖w‖ * δ ≤ margin / 3 := by
        have hpos_C : 0 ≤ C := hC_pos.le
        have h1 : C * ‖w‖ * δ ≤ C * r_w * δ_max :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw hpos_C) hδ_le hδ0 (by positivity)
        have h2 : C * r_w * δ_max ≤ margin / 3 := by
          dsimp [δ_max]
          have hpos_d : 0 < C * r_w + 1 := by positivity
          have hdiv1 : C * r_w / (C * r_w + 1) ≤ 1 := (div_le_one hpos_d).mpr (by linarith)
          have hrew : C * r_w * (margin / (3 * (C * r_w + 1))) =
              (C * r_w / (C * r_w + 1)) * (margin / 3) := by
            field_simp [hpos_d.ne']
          rw [hrew]
          calc (C * r_w / (C * r_w + 1)) * (margin / 3) ≤ 1 * (margin / 3) := by gcongr
            _ = margin / 3 := one_mul _
        exact h1.trans h2
      have hmargin_rad : ‖f^[i] z₀‖ + margin ≤ rad_min := by
        have h1 : margin ≤ rad_min - maxNorm := min_le_left _ _
        linarith [hle_maxNorm i hi_lt]
      have h0_diff : ‖projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w]) - f^[i] z₀‖ ≤ margin / 3 :=
        hr_b hw_rb i (Finset.mem_range.mpr hi_lt)
      have hz0_in :
          projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w]) ∈ closedBall (0 : ℂ) rad_min := by
        rw [mem_closedBall_zero_iff]
        have htri := norm_add_le
          (projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w]) - f^[i] z₀) (f^[i] z₀)
        linarith [show ‖projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w])‖ ≤
          ‖projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w]) - f^[i] z₀‖ + ‖f^[i] z₀‖ by
          simpa using htri]
      have hz_in :
          projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w]) ∈ closedBall (0 : ℂ) rad_min := by
        rw [mem_closedBall_zero_iff]
        have htri1 := norm_add_le
          (projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w]) -
            projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w]))
          (projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w]) - f^[i] z₀)
        have htri2 := norm_add_le
          (projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w]) - f^[i] z₀) (f^[i] z₀)
        have hsub_n : ‖projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w]) - f^[i] z₀‖ ≤
            ‖projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w]) -
              projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w])‖ +
            ‖projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w]) - f^[i] z₀‖ := by
          simpa using htri1
        have htot : ‖projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w])‖ ≤
            ‖projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w]) - f^[i] z₀‖ + ‖f^[i] z₀‖ := by
          simpa using htri2
        linarith
      let zi := projZ ((linearSkewProduct f g h)^[i] !₂[z₀, w])
      let z0i := projZ ((linearSkewProduct f g h₀)^[i] !₂[z₀, w])
      have hgi := (hg_iter_bound i w hi_lt.le hw_rg).1
      have hgi_le_m : ‖g^[i] w‖ ≤ Lg' ^ m * ‖w‖ :=
        hgi.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hLg'_ge hi_lt.le) (norm_nonneg _))
      have hgi_one : ‖g^[i] w‖ ≤ Lg' ^ m := (hg_iter_bound i w hi_lt.le hw_rg).2.trans
        (one_le_pow₀ hLg'_ge)
      have hf_diff := hLf z0i hz0_in zi hz_in
      have hh0_diff := hLh z0i hz0_in zi hz_in
      have hh_close := hh zi hz_in
      have hdecomp :
          (f zi + g^[i] w * h zi) - (f z0i + g^[i] w * h₀ z0i) =
            (f zi - f z0i) + g^[i] w * (h₀ zi - h₀ z0i) + g^[i] w * (h zi - h₀ zi) := by ring
      rw [projZ_linearSkewProduct_iterate_step, projZ_linearSkewProduct_iterate_step]
      change ‖(f zi + g^[i] w * h zi) - (f z0i + g^[i] w * h₀ z0i)‖ ≤ _
      rw [hdecomp]
      have htri1 : ‖((f zi - f z0i) + g^[i] w * (h₀ zi - h₀ z0i)) + g^[i] w * (h zi - h₀ zi)‖ ≤
          ‖(f zi - f z0i) + g^[i] w * (h₀ zi - h₀ z0i)‖ + ‖g^[i] w * (h zi - h₀ zi)‖ :=
        norm_add_le _ _
      have htri2 : ‖(f zi - f z0i) + g^[i] w * (h₀ zi - h₀ z0i)‖ ≤
          ‖f zi - f z0i‖ + ‖g^[i] w * (h₀ zi - h₀ z0i)‖ :=
        norm_add_le _ _
      have htri : ‖(f zi - f z0i) + g^[i] w * (h₀ zi - h₀ z0i) + g^[i] w * (h zi - h₀ zi)‖ ≤
          ‖f zi - f z0i‖ + ‖g^[i] w * (h₀ zi - h₀ z0i)‖ + ‖g^[i] w * (h zi - h₀ zi)‖ := by
        linarith
      have ht1 : ‖f zi - f z0i‖ ≤ Lf * ‖zi - z0i‖ := hf_diff
      have ht2 : ‖g^[i] w * (h₀ zi - h₀ z0i)‖ ≤ Lg' ^ m * Lh * ‖zi - z0i‖ := by
        rw [norm_mul]
        calc ‖g^[i] w‖ * ‖h₀ zi - h₀ z0i‖ ≤ Lg' ^ m * (Lh * ‖zi - z0i‖) :=
              mul_le_mul hgi_one hh0_diff (norm_nonneg _) (by positivity)
          _ = Lg' ^ m * Lh * ‖zi - z0i‖ := by ring
      have ht3 : ‖g^[i] w * (h zi - h₀ zi)‖ ≤ Lg' ^ m * ‖w‖ * δ := by
        rw [norm_mul]
        calc ‖g^[i] w‖ * ‖h zi - h₀ zi‖ ≤ (Lg' ^ m * ‖w‖) * δ :=
              mul_le_mul hgi_le_m hh_close (norm_nonneg _) (by positivity)
          _ = Lg' ^ m * ‖w‖ * δ := by ring
      have hcomb : ‖(f zi - f z0i) + g^[i] w * (h₀ zi - h₀ z0i) + g^[i] w * (h zi - h₀ zi)‖ ≤
          K * ‖zi - z0i‖ + Lg' ^ m * ‖w‖ * δ := by
        have hK_eq : Lf * ‖zi - z0i‖ + Lg' ^ m * Lh * ‖zi - z0i‖ ≤ K * ‖zi - z0i‖ := by
          dsimp [K]
          nlinarith [norm_nonneg (zi - z0i)]
        linarith
      have hK_step : K * ‖zi - z0i‖ + Lg' ^ m * ‖w‖ * δ ≤
          K * (∑ s ∈ Finset.range i, K ^ s * (Lg' ^ m * ‖w‖ * δ)) + Lg' ^ m * ‖w‖ * δ := by
        gcongr
      have hsum_succ : K * (∑ s ∈ Finset.range i, K ^ s * (Lg' ^ m * ‖w‖ * δ)) + Lg' ^ m * ‖w‖ * δ =
          ∑ s ∈ Finset.range (i + 1), K ^ s * (Lg' ^ m * ‖w‖ * δ) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp [pow_succ', mul_assoc]
      exact hcomb.trans (hK_step.trans hsum_succ.le)
  exact (hstep_bound j hj).trans (hsum_le j hj)

end SkewLinearPerturbation

end Papers.arxiv_2603_26202
