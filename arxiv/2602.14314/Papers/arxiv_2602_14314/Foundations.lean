module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "The construction of
   $q$-analogues via $_3\phi_2$-series and $q$-difference equations", arXiv:2602.14314 (v1),
   https://arxiv.org/abs/2602.14314v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Summation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
public import PaperLib.Analysis.SpecialFunctions.Racah

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Foundations for Multiparameter `EKHAD`-Normalization and `₃ϕ₂` `q`-Analogues

This module develops the shared algebraic and analytic proof engine under standard Lean axioms
for John M. Campbell's paper *"The construction of $q$-analogues via $_3\phi_2$-series and
$q$-difference equations"* (`arXiv:2602.14314v1`):

1. **Wilf--Zeilberger pairs, `EKHAD`-normalization, and bilateral telescoping**:
   `IsWZPair`, finite rectangle telescoping (`IsWZPair.sum_range_sub`), first-order
   `EKHAD`-normalization (`ekhadNormalize`, `isWZPair_ekhadNormalize`), semi-infinite and
   bilateral infinite-series WZ summation identities (`sum_range_eq_tsum_sub_tsum`,
   `hasSum_wz_of_tendsto_zero`, `tsum_wz_of_tendsto_zero`), Campbell's uniform-certificate
   ratio-domination criterion (`hasSum_wz_of_uniform_cert_and_ratio`), and division-free
   ratio-test summability and decay helpers (`summable_norm_of_eventually_le_mul`,
   `summable_norm_of_tendsto_factor_lt_one`, `tendsto_zero_of_tendsto_factor_lt_one`).
2. **Exterior-disk (`1 < ‖q‖`) `q`-Pochhammer and `₃ϕ₂(α, β, q; γ, δ; q, q)` infrastructure**:
   nonvanishing criteria for `TauCeti.qPochhammer` when `1 < ‖q‖` (including automatic
   nonvanishing of shifted `q`-Pochhammer denominators under `‖α * β * q‖ < ‖γ * δ‖`),
   simplification `phi32_self_eq_tsum` of `QCalculus.phi32 α β q γ δ q q`, uniform step-ratio
   domination (`exists_uniform_qPochhammer_step_bound`), and absolute summability of the `₃ϕ₂`
   summand on `1 < ‖q‖`.
3. **Classical Pochhammer helpers, WZ asymptotics, rational Gamma values, and Gauss `₂F₁(1)`**:
   rising-factorial `pochhammer` bridges, uniform rational-product telescoping
   (`pochhammer_ratio_le_div_add`, `add_one_mul_pochhammer_ratio_le`), fixed-`n` asymptotic decay
   and balanced limits (`tendsto_pochhammer_ratio_zero`,
   `tendsto_add_one_mul_pochhammer_ratio_zero`, `tendsto_pochhammer_ratio_of_balanced`),
   Euler--Legendre rational Gamma identities at halves/thirds/quarters/sixths, and Gauss's `₂F₁(1)`
   summation bridge (`hasSum_gauss_hypergeom`, `hasSum_gauss_hypergeom_symm`).

## Main declarations

* `Papers.arxiv_2602_14314.IsWZPair`, `Papers.arxiv_2602_14314.IsWZPair.sum_range_sub`,
  `Papers.arxiv_2602_14314.ekhadNormalize`, `Papers.arxiv_2602_14314.isWZPair_ekhadNormalize`.
* `Papers.arxiv_2602_14314.sum_range_eq_tsum_sub_tsum`,
  `Papers.arxiv_2602_14314.hasSum_wz_of_tendsto_zero`,
  `Papers.arxiv_2602_14314.tsum_wz_of_tendsto_zero`,
  `Papers.arxiv_2602_14314.hasSum_wz_of_uniform_cert_and_ratio`,
  `Papers.arxiv_2602_14314.summable_norm_of_eventually_le_mul`,
  `Papers.arxiv_2602_14314.summable_norm_of_tendsto_factor_lt_one`,
  `Papers.arxiv_2602_14314.tendsto_zero_of_tendsto_factor_lt_one`.
* `Papers.arxiv_2602_14314.qPochhammer_ne_zero_of_one_lt_norm`,
  `Papers.arxiv_2602_14314.qPochhammer_self_ne_zero_of_one_lt_norm`,
  `Papers.arxiv_2602_14314.phi32_self_eq_tsum`,
  `Papers.arxiv_2602_14314.exists_uniform_qPochhammer_step_bound`,
  `Papers.arxiv_2602_14314.summable_norm_phi32_self_term`.
* `Papers.arxiv_2602_14314.pochhammer`,
  `Papers.arxiv_2602_14314.pochhammer_ratio_le_div_add`,
  `Papers.arxiv_2602_14314.tendsto_tsum_zero_of_eventually_dominated`,
  `Papers.arxiv_2602_14314.hasSum_gauss_hypergeom`.

## Source correspondence

* `qaccelerateV238.tex`:
  - `\label{sectionEKHAD}`, `\label{fundamentalWZ}`: `IsWZPair`, `isWZPair_def`, `isWZPair_iff`.
  - `\label{displaynormal}`: `ekhadNormalize`, `isWZPair_ekhadNormalize`.
  - `\label{kbarN}`: `IsWZPair.sum_range_sub`.
  - `\label{bothconverge}`, `\label{kbarineq}`:
    `sum_range_eq_tsum_sub_tsum`, `hasSum_wz_of_tendsto_zero`, `tsum_wz_of_tendsto_zero`,
    `hasSum_wz_of_uniform_cert_and_ratio`, `exists_uniform_qPochhammer_step_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14314

open Filter Finset Polynomial
open scoped Asymptotics Nat Topology

/-! ### Part 1: WZ Pairs, `EKHAD`-Normalization, and Infinite-Series Telescoping -/

section WZEngine

/-- A pair of bivariate sequences `(Fbar, Gbar)` is a Wilf--Zeilberger (WZ) pair if
`Fbar (n + 1) k - Fbar n k = Gbar n (k + 1) - Gbar n k` holds for all `n, k : ℕ`. -/
def IsWZPair {G : Type*} [AddCommGroup G] (Fbar Gbar : ℕ → ℕ → G) : Prop :=
  ∀ n k : ℕ, Fbar (n + 1) k - Fbar n k = Gbar n (k + 1) - Gbar n k

theorem isWZPair_def {G : Type*} [AddCommGroup G] (Fbar Gbar : ℕ → ℕ → G) :
    IsWZPair Fbar Gbar = (∀ n k : ℕ, Fbar (n + 1) k - Fbar n k = Gbar n (k + 1) - Gbar n k) :=
  rfl

@[simp, grind =]
theorem isWZPair_iff {G : Type*} [AddCommGroup G] (Fbar Gbar : ℕ → ℕ → G) :
    IsWZPair Fbar Gbar ↔ (∀ n k : ℕ, Fbar (n + 1) k - Fbar n k = Gbar n (k + 1) - Gbar n k) :=
  Iff.rfl

/-- Finite rectangle telescoping for a WZ pair `(Fbar, Gbar)`: summing the WZ difference identity
over `0 ≤ n < N` and `0 ≤ k < K` equates row boundary differences and column boundary
differences. -/
theorem IsWZPair.sum_range_sub {G : Type*} [AddCommGroup G] {Fbar Gbar : ℕ → ℕ → G}
    (h : IsWZPair Fbar Gbar) (N K : ℕ) :
    ∑ k ∈ range K, (Fbar N k - Fbar 0 k) = ∑ n ∈ range N, (Gbar n K - Gbar n 0) := by
  calc
    ∑ k ∈ range K, (Fbar N k - Fbar 0 k)
        = ∑ k ∈ range K, ∑ n ∈ range N, (Fbar (n + 1) k - Fbar n k) :=
          sum_congr rfl fun k _ ↦ (Finset.sum_range_sub (fun n ↦ Fbar n k) N).symm
    _ = ∑ k ∈ range K, ∑ n ∈ range N, (Gbar n (k + 1) - Gbar n k) :=
          sum_congr rfl fun k _ ↦ sum_congr rfl fun n _ ↦ h n k
    _ = ∑ n ∈ range N, ∑ k ∈ range K, (Gbar n (k + 1) - Gbar n k) := sum_comm
    _ = ∑ n ∈ range N, (Gbar n K - Gbar n 0) :=
          sum_congr rfl fun n _ ↦ Finset.sum_range_sub (fun k ↦ Gbar n k) K

/-- First-order `EKHAD`-normalization of a bivariate sequence `F` with multiplicative step ratio
`p₁ : ℕ → R`, defined by `(∏ i ∈ range n, p₁ i) * F n k`. -/
def ekhadNormalize {R : Type*} [CommRing R] (p₁ : ℕ → R) (F : ℕ → ℕ → R) (n k : ℕ) : R :=
  (∏ i ∈ range n, p₁ i) * F n k

theorem ekhadNormalize_def {R : Type*} [CommRing R] (p₁ : ℕ → R) (F : ℕ → ℕ → R) (n k : ℕ) :
    ekhadNormalize p₁ F n k = (∏ i ∈ range n, p₁ i) * F n k := rfl

@[simp, grind =]
theorem ekhadNormalize_zero {R : Type*} [CommRing R] (p₁ : ℕ → R) (F : ℕ → ℕ → R) (k : ℕ) :
    ekhadNormalize p₁ F 0 k = F 0 k := by
  simp [ekhadNormalize_def]

/-- Step recurrence `ekhadNormalize p₁ F (n + 1) k = (∏ i ∈ range n, p₁ i) * p₁ n * F (n + 1) k`. -/
theorem ekhadNormalize_succ {R : Type*} [CommRing R] (p₁ : ℕ → R) (F : ℕ → ℕ → R) (n k : ℕ) :
    ekhadNormalize p₁ F (n + 1) k = (∏ i ∈ range n, p₁ i) * (p₁ n * F (n + 1) k) := by
  rw [ekhadNormalize_def, prod_range_succ, mul_assoc]

/-- First-order `EKHAD`-normalization turns any homogeneous first-order creative-telescoping
relation `p₁ n * F (n + 1) k - F n k = Rcert n (k + 1) * F n (k + 1) - Rcert n k * F n k` into a
genuine WZ pair `(ekhadNormalize p₁ F, fun n k ↦ Rcert n k * ekhadNormalize p₁ F n k)`. -/
theorem isWZPair_ekhadNormalize {R : Type*} [CommRing R] {p₁ : ℕ → R} {F Rcert : ℕ → ℕ → R}
    (h : ∀ n k : ℕ, p₁ n * F (n + 1) k - F n k =
      Rcert n (k + 1) * F n (k + 1) - Rcert n k * F n k) :
    IsWZPair (ekhadNormalize p₁ F) (fun n k ↦ Rcert n k * ekhadNormalize p₁ F n k) := by
  rw [isWZPair_iff]
  intro n k
  rw [ekhadNormalize_succ, ekhadNormalize_def, ekhadNormalize_def]
  linear_combination (∏ i ∈ range n, p₁ i) * h n k

end WZEngine

section AnalyticWZEngine

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma tendsto_sum_range_zero {g : ℕ → ℕ → 𝕜} (K : ℕ)
    (hg : ∀ k < K, Tendsto (fun N ↦ g N k) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑ k ∈ range K, g N k) atTop (𝓝 0) := by
  induction K with
  | zero => simp
  | succ K ih =>
    simpa only [sum_range_succ, add_zero] using
      (ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)).add (hg K (Nat.lt_succ_self K))

/-- Semi-infinite column limit for a WZ pair: if `Fbar N k → 0` as `N → ∞` for each `k` and each
column `n ↦ Gbar n k` is summable, then for every `K : ℕ` the finite row sum
`∑ k ∈ range K, Fbar 0 k` equals `(∑' n, Gbar n 0) - (∑' n, Gbar n K)`. -/
theorem sum_range_eq_tsum_sub_tsum {Fbar Gbar : ℕ → ℕ → 𝕜} (h : IsWZPair Fbar Gbar)
    (hF : ∀ k : ℕ, Tendsto (fun N ↦ Fbar N k) atTop (𝓝 0))
    (hG : ∀ k : ℕ, Summable (fun n ↦ Gbar n k)) (K : ℕ) :
    ∑ k ∈ range K, Fbar 0 k = (∑' n : ℕ, Gbar n 0) - ∑' n : ℕ, Gbar n K := by
  have hLHS : Tendsto (fun N ↦ ∑ k ∈ range K, (Fbar N k - Fbar 0 k)) atTop
      (𝓝 (-∑ k ∈ range K, Fbar 0 k)) := by
    have h0 := tendsto_sum_range_zero K (g := Fbar) fun k _ ↦ hF k
    simpa only [sum_sub_distrib, zero_sub] using
      h0.sub (tendsto_const_nhds (x := ∑ k ∈ range K, Fbar 0 k))
  have hRHS : Tendsto (fun N ↦ ∑ n ∈ range N, (Gbar n K - Gbar n 0)) atTop
      (𝓝 ((∑' n : ℕ, Gbar n K) - ∑' n : ℕ, Gbar n 0)) :=
    ((hG K).hasSum.sub (hG 0).hasSum).tendsto_sum_nat
  have heq := tendsto_nhds_unique (hLHS.congr fun N ↦ h.sum_range_sub N K) hRHS
  linear_combination -heq

/-- Single-column telescoping identity `-Fbar 0 k = ∑' n, Gbar n (k + 1) - ∑' n, Gbar n k` for a
WZ pair whose rows tend to `0` in `n` and whose columns are summable in `n`. -/
theorem hasSum_wz_col_diff {Fbar Gbar : ℕ → ℕ → 𝕜} (h : IsWZPair Fbar Gbar)
    (hF : ∀ k : ℕ, Tendsto (fun N ↦ Fbar N k) atTop (𝓝 0))
    (hG : ∀ k : ℕ, Summable (fun n ↦ Gbar n k)) (k : ℕ) :
    HasSum (fun n : ℕ ↦ Gbar n (k + 1) - Gbar n k) (-Fbar 0 k) := by
  have h1 := sum_range_eq_tsum_sub_tsum h hF hG (k + 1)
  have h2 := sum_range_eq_tsum_sub_tsum h hF hG k
  rw [sum_range_succ] at h1
  have hval : (∑' n : ℕ, Gbar n (k + 1)) - ∑' n : ℕ, Gbar n k = -Fbar 0 k := by
    linear_combination h1 - h2
  exact hval ▸ (hG (k + 1)).hasSum.sub (hG k).hasSum

/-- Partial-sum form of the bilateral WZ identity: if `(Fbar, Gbar)` is a WZ pair with
`Fbar N k → 0` as `N → ∞`, summable columns `n ↦ Gbar n k`, and `∑' n, Gbar n K → 0` as `K → ∞`,
then `∑ k ∈ range K, Fbar 0 k → ∑' n, Gbar n 0` as `K → ∞`. -/
theorem tendsto_sum_range_wz_of_tendsto_zero {Fbar Gbar : ℕ → ℕ → 𝕜} (h : IsWZPair Fbar Gbar)
    (hF : ∀ k : ℕ, Tendsto (fun N ↦ Fbar N k) atTop (𝓝 0))
    (hG : ∀ k : ℕ, Summable (fun n ↦ Gbar n k))
    (hGK : Tendsto (fun K : ℕ ↦ ∑' n : ℕ, Gbar n K) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ range K, Fbar 0 k) atTop (𝓝 (∑' n : ℕ, Gbar n 0)) := by
  have hsub : Tendsto (fun K : ℕ ↦ (∑' n : ℕ, Gbar n 0) - ∑' n : ℕ, Gbar n K) atTop
      (𝓝 ((∑' n : ℕ, Gbar n 0) - 0)) :=
    tendsto_const_nhds.sub hGK
  rw [sub_zero] at hsub
  exact hsub.congr fun K ↦ (sum_range_eq_tsum_sub_tsum h hF hG K).symm

/-- Bilateral infinite-series WZ identity (`HasSum` form): if `(Fbar, Gbar)` is a WZ pair with
summable initial row `k ↦ Fbar 0 k`, vanishing row limits `Fbar N k → 0`, summable columns
`n ↦ Gbar n k`, and vanishing column tail `∑' n, Gbar n K → 0`, then
`HasSum (fun k ↦ Fbar 0 k) (∑' n, Gbar n 0)`. -/
theorem hasSum_wz_of_tendsto_zero {Fbar Gbar : ℕ → ℕ → 𝕜} (h : IsWZPair Fbar Gbar)
    (hF0 : Summable (fun k : ℕ ↦ Fbar 0 k))
    (hF : ∀ k : ℕ, Tendsto (fun N ↦ Fbar N k) atTop (𝓝 0))
    (hG : ∀ k : ℕ, Summable (fun n ↦ Gbar n k))
    (hGK : Tendsto (fun K : ℕ ↦ ∑' n : ℕ, Gbar n K) atTop (𝓝 0)) :
    HasSum (fun k : ℕ ↦ Fbar 0 k) (∑' n : ℕ, Gbar n 0) := by
  have heq := tendsto_nhds_unique hF0.hasSum.tendsto_sum_nat
    (tendsto_sum_range_wz_of_tendsto_zero h hF hG hGK)
  exact heq ▸ hF0.hasSum

/-- Bilateral infinite-series WZ identity (`tsum` form): under the hypotheses of
`hasSum_wz_of_tendsto_zero`, `(∑' k, Fbar 0 k) = ∑' n, Gbar n 0`. -/
theorem tsum_wz_of_tendsto_zero {Fbar Gbar : ℕ → ℕ → 𝕜} (h : IsWZPair Fbar Gbar)
    (hF0 : Summable (fun k : ℕ ↦ Fbar 0 k))
    (hF : ∀ k : ℕ, Tendsto (fun N ↦ Fbar N k) atTop (𝓝 0))
    (hG : ∀ k : ℕ, Summable (fun n ↦ Gbar n k))
    (hGK : Tendsto (fun K : ℕ ↦ ∑' n : ℕ, Gbar n K) atTop (𝓝 0)) :
    (∑' k : ℕ, Fbar 0 k) = ∑' n : ℕ, Gbar n 0 :=
  (hasSum_wz_of_tendsto_zero h hF0 hF hG hGK).tsum_eq

private lemma norm_le_pow_mul_of_step {f : ℕ → 𝕜} {ρ : ℝ} {k₀ : ℕ} (hρ0 : 0 ≤ ρ)
    (hstep : ∀ k ≥ k₀, ‖f (k + 1)‖ ≤ ρ * ‖f k‖) {k : ℕ} (hk : k₀ ≤ k) :
    ‖f k‖ ≤ ρ ^ (k - k₀) * ‖f k₀‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      ‖f (k₀ + (m + 1))‖ = ‖f ((k₀ + m) + 1)‖ := by rw [add_assoc]
      _ ≤ ρ * ‖f (k₀ + m)‖ := hstep (k₀ + m) (Nat.le_add_right k₀ m)
      _ ≤ ρ * (ρ ^ m * ‖f k₀‖) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ ^ (m + 1) * ‖f k₀‖ := by rw [pow_succ']; ring

/-- Division-free ratio-test summability: if eventually `‖f (n + 1)‖ ≤ r * ‖f n‖` for some
`r < 1`, then `∑ n, ‖f n‖` is summable (valid even when terms of `f` vanish). -/
theorem summable_norm_of_eventually_le_mul {f : ℕ → 𝕜} {r : ℝ} (hr : r < 1)
    (hstep : ∀ᶠ n : ℕ in atTop, ‖f (n + 1)‖ ≤ r * ‖f n‖) :
    Summable (fun n : ℕ ↦ ‖f n‖) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hstep
  set ρ : ℝ := max r 0
  have hρ0 : 0 ≤ ρ := le_max_right r 0
  have hρ1 : ρ < 1 := max_lt hr zero_lt_one
  have hstep' : ∀ n ≥ N₀, ‖f (n + 1)‖ ≤ ρ * ‖f n‖ := fun n hn ↦
    (hN₀ n hn).trans (mul_le_mul_of_nonneg_right (le_max_left r 0) (norm_nonneg (f n)))
  rw [← summable_nat_add_iff N₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) ((summable_geometric_of_lt_one hρ0 hρ1).mul_right ‖f N₀‖)
  have hle := norm_le_pow_mul_of_step hρ0 hstep' (Nat.le_add_left N₀ m)
  rwa [Nat.add_sub_cancel] at hle

/-- Division-free factor-form ratio test for summability: if eventually `f (n + 1) = C n * f n`
where `C n → L` with `‖L‖ < 1`, then `∑ n, ‖f n‖` is summable without any nonvanishing assumption
on `f`. -/
theorem summable_norm_of_tendsto_factor_lt_one {f C : ℕ → 𝕜} {L : 𝕜}
    (hL : ‖L‖ < 1) (hC : Tendsto C atTop (𝓝 L))
    (hf : ∀ᶠ n : ℕ in atTop, f (n + 1) = C n * f n) :
    Summable (fun n : ℕ ↦ ‖f n‖) := by
  set r : ℝ := (‖L‖ + 1) / 2
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hCr : ∀ᶠ n : ℕ in atTop, ‖C n‖ < r :=
    hC.norm.eventually (gt_mem_nhds (by dsimp only [r]; linarith))
  refine summable_norm_of_eventually_le_mul hr1 ?_
  filter_upwards [hf, hCr] with n hfn hCn
  rw [hfn, norm_mul]
  exact mul_le_mul_of_nonneg_right hCn.le (norm_nonneg (f n))

/-- Division-free factor-form decay to `0`: if eventually `f (n + 1) = C n * f n` where `C n → L`
with `‖L‖ < 1`, then `f n → 0` as `n → ∞`. -/
theorem tendsto_zero_of_tendsto_factor_lt_one {f C : ℕ → 𝕜} {L : 𝕜}
    (hL : ‖L‖ < 1) (hC : Tendsto C atTop (𝓝 L))
    (hf : ∀ᶠ n : ℕ in atTop, f (n + 1) = C n * f n) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| by
    simpa only [sub_zero] using (summable_norm_of_tendsto_factor_lt_one hL hC hf).tendsto_atTop_zero

/-- Campbell's uniform-certificate and tail-ratio criterion for bilateral WZ summation:
if `(Fbar, Gbar)` is a WZ pair such that
1. `Fbar N k → 0` as `N → ∞` for every `k : ℕ`,
2. `‖Gbar n k‖ ≤ M * ‖Fbar n k‖` uniformly in `n, k : ℕ` for some `M ≥ 0`,
3. `n ↦ ‖Fbar n k‖` is summable for every `k ≤ k₀`, and
4. `‖Fbar n (k + 1)‖ ≤ ρ * ‖Fbar n k‖` for all `n : ℕ` and `k ≥ k₀` with `0 ≤ ρ < 1`,
then `k ↦ ‖Fbar 0 k‖` and `n ↦ ‖Gbar n 0‖` are summable and
`HasSum (fun k ↦ Fbar 0 k) (∑' n, Gbar n 0)`. -/
theorem hasSum_wz_of_uniform_cert_and_ratio [CompleteSpace 𝕜]
    {Fbar Gbar : ℕ → ℕ → 𝕜} (h : IsWZPair Fbar Gbar)
    (hF : ∀ k : ℕ, Tendsto (fun N ↦ Fbar N k) atTop (𝓝 0))
    {M : ℝ} (hM0 : 0 ≤ M) (hcert : ∀ n k : ℕ, ‖Gbar n k‖ ≤ M * ‖Fbar n k‖)
    {k₀ : ℕ} (hF_init : ∀ k ≤ k₀, Summable (fun n : ℕ ↦ ‖Fbar n k‖))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hratio : ∀ n : ℕ, ∀ k ≥ k₀, ‖Fbar n (k + 1)‖ ≤ ρ * ‖Fbar n k‖) :
    Summable (fun k : ℕ ↦ ‖Fbar 0 k‖) ∧
      Summable (fun n : ℕ ↦ ‖Gbar n 0‖) ∧
      HasSum (fun k : ℕ ↦ Fbar 0 k) (∑' n : ℕ, Gbar n 0) := by
  have hF0_norm : Summable (fun k : ℕ ↦ ‖Fbar 0 k‖) :=
    summable_norm_of_eventually_le_mul hρ1 (eventually_atTop.mpr ⟨k₀, hratio 0⟩)
  have hF_all : ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖Fbar n k‖) := fun k ↦ by
    rcases le_or_gt k k₀ with hk | hk
    · exact hF_init k hk
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_le_pow_mul_of_step hρ0 (hratio n) hk.le)
        ((hF_init k₀ le_rfl).mul_left (ρ ^ (k - k₀)))
  have hG_norm : ∀ k : ℕ, Summable (fun n : ℕ ↦ ‖Gbar n k‖) := fun k ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hcert n k)
      ((hF_all k).mul_left M)
  have hG : ∀ k : ℕ, Summable (fun n : ℕ ↦ Gbar n k) := fun k ↦ (hG_norm k).of_norm
  have hGK : Tendsto (fun K : ℕ ↦ ∑' n : ℕ, Gbar n K) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    suffices hshift : Tendsto (fun m : ℕ ↦ ‖∑' n : ℕ, Gbar n (k₀ + m)‖) atTop (𝓝 0) by
      rw [← tendsto_add_atTop_iff_nat k₀]
      simpa only [add_comm k₀] using hshift
    have hmaj : Tendsto (fun m : ℕ ↦ M * (∑' n : ℕ, ‖Fbar n k₀‖) * ρ ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul
        (M * ∑' n : ℕ, ‖Fbar n k₀‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hmaj
    calc
      ‖∑' n : ℕ, Gbar n (k₀ + m)‖ ≤ ∑' n : ℕ, ‖Gbar n (k₀ + m)‖ :=
        norm_tsum_le_tsum_norm (hG_norm (k₀ + m))
      _ ≤ ∑' n : ℕ, M * (ρ ^ m * ‖Fbar n k₀‖) := by
        refine (hG_norm (k₀ + m)).tsum_le_tsum (fun n ↦ ?_)
          (((hF_init k₀ le_rfl).mul_left (ρ ^ m)).mul_left M)
        calc
          ‖Gbar n (k₀ + m)‖ ≤ M * ‖Fbar n (k₀ + m)‖ := hcert n (k₀ + m)
          _ ≤ M * (ρ ^ (k₀ + m - k₀) * ‖Fbar n k₀‖) :=
            mul_le_mul_of_nonneg_left
              (norm_le_pow_mul_of_step hρ0 (hratio n) (Nat.le_add_right k₀ m)) hM0
          _ = M * (ρ ^ m * ‖Fbar n k₀‖) := by rw [Nat.add_sub_cancel_left]
      _ = M * (∑' n : ℕ, ‖Fbar n k₀‖) * ρ ^ m := by
        rw [tsum_mul_left, tsum_mul_left]; ring
  exact ⟨hF0_norm, hG_norm 0, hasSum_wz_of_tendsto_zero h hF0_norm.of_norm hF hG hGK⟩

/-- `tsum` corollary of `hasSum_wz_of_uniform_cert_and_ratio`. -/
theorem tsum_wz_of_uniform_cert_and_ratio [CompleteSpace 𝕜]
    {Fbar Gbar : ℕ → ℕ → 𝕜} (h : IsWZPair Fbar Gbar)
    (hF : ∀ k : ℕ, Tendsto (fun N ↦ Fbar N k) atTop (𝓝 0))
    {M : ℝ} (hM0 : 0 ≤ M) (hcert : ∀ n k : ℕ, ‖Gbar n k‖ ≤ M * ‖Fbar n k‖)
    {k₀ : ℕ} (hF_init : ∀ k ≤ k₀, Summable (fun n : ℕ ↦ ‖Fbar n k‖))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hratio : ∀ n : ℕ, ∀ k ≥ k₀, ‖Fbar n (k + 1)‖ ≤ ρ * ‖Fbar n k‖) :
    (∑' k : ℕ, Fbar 0 k) = ∑' n : ℕ, Gbar n 0 :=
  (hasSum_wz_of_uniform_cert_and_ratio h hF hM0 hcert hF_init hρ0 hρ1 hratio).2.2.tsum_eq

end AnalyticWZEngine

/-! ### Part 2: Exterior-Disk (`1 < ‖q‖`) `q`-Pochhammer and `₃ϕ₂` Infrastructure -/

section ExteriorDiskQPochhammer

variable {𝕜 : Type*} [NormedField 𝕜]

/-- When `1 ≤ ‖q‖` and `1 < ‖x‖`, every finite `q`-Pochhammer symbol `(x; q)_n` is nonzero. -/
theorem qPochhammer_ne_zero_of_one_lt_norm {x q : 𝕜} (hq : 1 ≤ ‖q‖) (hx : 1 < ‖x‖) (n : ℕ) :
    TauCeti.qPochhammer x q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ hk
  have hgt : 1 < ‖x * q ^ k‖ := by
    rw [norm_mul, norm_pow]
    exact hx.trans_le (le_mul_of_one_le_right (norm_nonneg x) (one_le_pow₀ hq))
  rw [hk, norm_one] at hgt
  exact lt_irrefl 1 hgt

/-- When `1 < ‖q‖`, `(q; q)_n ≠ 0` for all `n : ℕ`. -/
theorem qPochhammer_self_ne_zero_of_one_lt_norm {q : 𝕜} (hq : 1 < ‖q‖) (n : ℕ) :
    TauCeti.qPochhammer q q n ≠ 0 :=
  qPochhammer_ne_zero_of_one_lt_norm hq.le hq n

/-- From `‖α * β * q‖ < ‖γ * δ‖`, both `γ` and `δ` are nonzero and `‖α * β * q / (γ * δ)‖ < 1`. -/
theorem norm_div_lt_one_of_norm_mul_lt {α β γ δ q : 𝕜} (h : ‖α * β * q‖ < ‖γ * δ‖) :
    γ ≠ 0 ∧ δ ≠ 0 ∧ ‖α * β * q / (γ * δ)‖ < 1 := by
  have hgd_pos : 0 < ‖γ * δ‖ := (norm_nonneg _).trans_lt h
  have hgd_ne : γ * δ ≠ 0 := norm_pos_iff.mp hgd_pos
  exact ⟨left_ne_zero_of_mul hgd_ne, right_ne_zero_of_mul hgd_ne,
    by rw [norm_div]; exact (div_lt_one hgd_pos).mpr h⟩

/-- When `1 < ‖q‖` and `‖α * β * q‖ < ‖γ * δ‖`, every shifted `q`-Pochhammer denominator
`(γ * δ / (α * β * q) * q ^ r; q ^ s)_n` is automatically nonzero (including when `α * β = 0`). -/
theorem qPochhammer_div_mul_pow_ne_zero {α β γ δ q : 𝕜} (hq : 1 < ‖q‖)
    (h : ‖α * β * q‖ < ‖γ * δ‖) (r s n : ℕ) :
    TauCeti.qPochhammer (γ * δ / (α * β * q) * q ^ r) (q ^ s) n ≠ 0 := by
  by_cases hab : α * β = 0
  · simp [hab]
  · have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
    have habq_pos : 0 < ‖α * β * q‖ := norm_pos_iff.mpr (mul_ne_zero hab hq0)
    have hqs : 1 ≤ ‖q ^ s‖ := by rw [norm_pow]; exact one_le_pow₀ hq.le
    refine qPochhammer_ne_zero_of_one_lt_norm hqs ?_ n
    rw [norm_mul, norm_div, norm_pow]
    exact ((one_lt_div habq_pos).mpr h).trans_le
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq.le))

/-- Companion nonvanishing for `(γ * δ / (α * β) * q ^ r; q ^ s)_n` under `1 < ‖q‖` and
`‖α * β * q‖ < ‖γ * δ‖`. -/
theorem qPochhammer_div_ab_mul_pow_ne_zero {α β γ δ q : 𝕜} (hq : 1 < ‖q‖)
    (h : ‖α * β * q‖ < ‖γ * δ‖) (r s n : ℕ) :
    TauCeti.qPochhammer (γ * δ / (α * β) * q ^ r) (q ^ s) n ≠ 0 := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hrew : γ * δ / (α * β) * q ^ r = γ * δ / (α * β * q) * q ^ (r + 1) := by
    by_cases hab : α * β = 0
    · simp [hab]
    · rw [pow_succ']
      field_simp [hab, hq0]
  rw [hrew]
  exact qPochhammer_div_mul_pow_ne_zero hq h (r + 1) s n

/-- Norm of a complex power `q ^ (x : ℂ)` with real exponent `x : ℝ` and `q ≠ 0` equals `‖q‖ ^ x`
(independent of `Complex.arg q`). -/
theorem norm_cpow_ofReal {q : ℂ} (hq : q ≠ 0) (x : ℝ) :
    ‖q ^ (x : ℂ)‖ = ‖q‖ ^ x := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [Complex.cpow_def_of_ne_zero hq, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.log_re, mul_zero, sub_zero, Real.rpow_def_of_pos hq_pos, mul_comm]

/-- Complex-power bridge for the exterior-disk convergence condition
`‖q ^ ((a : ℂ) + b + 1) / q ^ ((c : ℂ) + d)‖ < 1` with real parameters `a, b, c, d : ℝ` and
`1 < ‖q‖`: equivalent to `a + b + 1 < c + d` and implies
`‖q ^ (a : ℂ) * q ^ (b : ℂ) * q‖ < ‖q ^ (c : ℂ) * q ^ (d : ℂ)‖`. -/
theorem norm_cpow_mul_lt_of_div_lt_one {q : ℂ} (hq : 1 < ‖q‖) {a b c d : ℝ}
    (h : ‖q ^ ((a : ℂ) + b + 1) / q ^ ((c : ℂ) + d)‖ < 1) :
    a + b + 1 < c + d ∧ ‖q ^ (a : ℂ) * q ^ (b : ℂ) * q‖ < ‖q ^ (c : ℂ) * q ^ (d : ℂ)‖ := by
  have hq_pos : 0 < ‖q‖ := zero_lt_one.trans hq
  have hq0 : q ≠ 0 := norm_pos_iff.mp hq_pos
  have hcast1 : ((a : ℂ) + b + 1) = ((a + b + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hcast2 : ((c : ℂ) + d) = ((c + d : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast1, hcast2, norm_div, norm_cpow_ofReal hq0, norm_cpow_ofReal hq0,
    div_lt_one (Real.rpow_pos_of_pos hq_pos _)] at h
  have hlt : a + b + 1 < c + d := (Real.rpow_lt_rpow_left_iff hq).mp h
  refine ⟨hlt, ?_⟩
  rw [norm_mul, norm_mul, norm_mul, norm_cpow_ofReal hq0, norm_cpow_ofReal hq0,
    norm_cpow_ofReal hq0, norm_cpow_ofReal hq0, ← Real.rpow_add hq_pos,
    ← Real.rpow_add_one hq_pos.ne', ← Real.rpow_add hq_pos]
  exact h

/-- Real-power bridge for `|q ^ (a + b + 1) / q ^ (c + d)| < 1` when `1 < q`: equivalent to
`a + b + 1 < c + d` and implies `|q ^ a * q ^ b * q| < |q ^ c * q ^ d|`. -/
theorem abs_rpow_mul_lt_of_div_lt_one {q : ℝ} (hq : 1 < q) {a b c d : ℝ}
    (h : |q ^ (a + b + 1) / q ^ (c + d)| < 1) :
    a + b + 1 < c + d ∧ |q ^ a * q ^ b * q| < |q ^ c * q ^ d| := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  rw [abs_of_pos (div_pos (Real.rpow_pos_of_pos hq_pos _) (Real.rpow_pos_of_pos hq_pos _)),
    div_lt_one (Real.rpow_pos_of_pos hq_pos _)] at h
  refine ⟨(Real.rpow_lt_rpow_left_iff hq).mp h, ?_⟩
  rw [← Real.rpow_add hq_pos, ← Real.rpow_add_one hq_pos.ne', ← Real.rpow_add hq_pos,
    abs_of_pos (Real.rpow_pos_of_pos hq_pos _), abs_of_pos (Real.rpow_pos_of_pos hq_pos _)]
  exact h

/-- For `1 < ‖q‖`, the `(q; q)_k` factors in `QCalculus.phi32 α β q γ δ q q` cancel, simplifying
`${}_3\phi_2(\alpha, \beta, q; \gamma, \delta; q, q)` to
`∑' k, ((α; q)_k * (β; q)_k / ((γ; q)_k * (δ; q)_k)) * q ^ k`. -/
theorem phi32_self_eq_tsum (α β γ δ : 𝕜) {q : 𝕜} (hq : 1 < ‖q‖) :
    QCalculus.phi32 α β q γ δ q q =
      ∑' k : ℕ, (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k /
        (TauCeti.qPochhammer γ q k * TauCeti.qPochhammer δ q k)) * q ^ k := by
  rw [QCalculus.phi32_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  have hqk : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero_of_one_lt_norm hq k
  rw [mul_comm (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k),
    mul_div_mul_left _ _ hqk]

/-- Uniform exterior-disk step-ratio bound across all five multiparameter `q`-WZ seeds:
whenever `1 < ‖q‖`, `‖α * β * q‖ < ‖γ * δ‖`, and `r₁ + r₂ ≤ s₁ + s₂`, there exist `k₀ : ℕ` and
`0 ≤ ρ < 1` such that for all `n : ℕ` and all `k ≥ k₀`, the `k`-step factor satisfies
`1 - γ * q ^ (s₁ * n + k) ≠ 0`, `1 - δ * q ^ (s₂ * n + k) ≠ 0`, and
`‖(1 - α * q ^ (r₁ * n + k)) * (1 - β * q ^ (r₂ * n + k)) * q /
  ((1 - γ * q ^ (s₁ * n + k)) * (1 - δ * q ^ (s₂ * n + k)))‖ ≤ ρ`. -/
theorem exists_uniform_qPochhammer_step_bound {α β γ δ q : 𝕜} (hq : 1 < ‖q‖)
    (habcd : ‖α * β * q‖ < ‖γ * δ‖) {r₁ r₂ s₁ s₂ : ℕ} (hrs : r₁ + r₂ ≤ s₁ + s₂) :
    ∃ k₀ : ℕ, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ, ∀ k ≥ k₀,
      1 - γ * q ^ (s₁ * n + k) ≠ 0 ∧
      1 - δ * q ^ (s₂ * n + k) ≠ 0 ∧
      ‖(1 - α * q ^ (r₁ * n + k)) * (1 - β * q ^ (r₂ * n + k)) * q /
        ((1 - γ * q ^ (s₁ * n + k)) * (1 - δ * q ^ (s₂ * n + k)))‖ ≤ ρ := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hq)
  have hqinv : ‖q⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨hγ0, hδ0, hratio_lt⟩ := norm_div_lt_one_of_norm_mul_lt habcd
  have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ0
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
  set ρ : ℝ := (‖α * β * q / (γ * δ)‖ + 1) / 2
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hlim : Tendsto (fun k : ℕ ↦
      ((‖q⁻¹‖ ^ k + ‖α‖) * (‖q⁻¹‖ ^ k + ‖β‖) * ‖q‖) /
        ((‖γ‖ - ‖q⁻¹‖ ^ k) * (‖δ‖ - ‖q⁻¹‖ ^ k)))
      atTop (𝓝 (‖α * β * q / (γ * δ)‖)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqinv
    have hp' : Tendsto (fun k : ℕ ↦ ‖q⁻¹‖ ^ k) atTop (𝓝 0) := by
      simpa only [norm_pow, norm_zero] using hp.norm
    have hnum : Tendsto (fun k : ℕ ↦ (‖q⁻¹‖ ^ k + ‖α‖) * (‖q⁻¹‖ ^ k + ‖β‖) * ‖q‖)
        atTop (𝓝 (‖α‖ * ‖β‖ * ‖q‖)) := by
      simpa using ((hp'.add tendsto_const_nhds).mul (hp'.add tendsto_const_nhds)).mul
        tendsto_const_nhds
    have hden : Tendsto (fun k : ℕ ↦ (‖γ‖ - ‖q⁻¹‖ ^ k) * (‖δ‖ - ‖q⁻¹‖ ^ k))
        atTop (𝓝 (‖γ‖ * ‖δ‖)) := by
      simpa using (tendsto_const_nhds.sub hp').mul (tendsto_const_nhds.sub hp')
    have hval : ‖α * β * q / (γ * δ)‖ = (‖α‖ * ‖β‖ * ‖q‖) / (‖γ‖ * ‖δ‖) := by
      rw [norm_div, norm_mul, norm_mul, norm_mul]
    rw [hval]
    exact hnum.div hden (mul_ne_zero hγ_pos.ne' hδ_pos.ne')
  have hev1 : ∀ᶠ k : ℕ in atTop, ‖q⁻¹‖ ^ k < min (‖γ‖ / 2) (‖δ‖ / 2) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q⁻¹) hqinv)
    exact hp.eventually (gt_mem_nhds (lt_min (half_pos hγ_pos) (half_pos hδ_pos)))
  have hev2 : ∀ᶠ k : ℕ in atTop,
      ((‖q⁻¹‖ ^ k + ‖α‖) * (‖q⁻¹‖ ^ k + ‖β‖) * ‖q‖) /
        ((‖γ‖ - ‖q⁻¹‖ ^ k) * (‖δ‖ - ‖q⁻¹‖ ^ k)) < ρ :=
    hlim.eventually (gt_mem_nhds (by dsimp only [ρ]; linarith))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨k₀, ρ, hρ0, hρ1, fun n k hk ↦ ?_⟩
  obtain ⟨hk_min, hk_ρ⟩ := hk₀ k hk
  have hpow_le : ∀ m : ℕ, ‖q⁻¹‖ ^ (m + k) ≤ ‖q⁻¹‖ ^ k := fun m ↦
    pow_le_pow_of_le_one (norm_nonneg _) hqinv.le (Nat.le_add_left k m)
  have hγ_lt : ‖q⁻¹‖ ^ (s₁ * n + k) < ‖γ‖ / 2 :=
    (hpow_le (s₁ * n)).trans_lt (lt_of_lt_of_le hk_min (min_le_left _ _))
  have hδ_lt : ‖q⁻¹‖ ^ (s₂ * n + k) < ‖δ‖ / 2 :=
    (hpow_le (s₂ * n)).trans_lt (lt_of_lt_of_le hk_min (min_le_right _ _))
  have hfactor : ∀ (x : 𝕜) (m : ℕ), 1 - x * q ^ m = q ^ m * ((q⁻¹) ^ m - x) := fun x m ↦ by
    rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_comm x (q ^ m)]
  have hγ_ne : 1 - γ * q ^ (s₁ * n + k) ≠ 0 := by
    rw [hfactor]
    refine mul_ne_zero (pow_ne_zero _ hq0) (sub_ne_zero.mpr fun heq ↦ ?_)
    have : ‖γ‖ = ‖q⁻¹‖ ^ (s₁ * n + k) := by rw [← heq, norm_pow]
    linarith
  have hδ_ne : 1 - δ * q ^ (s₂ * n + k) ≠ 0 := by
    rw [hfactor]
    refine mul_ne_zero (pow_ne_zero _ hq0) (sub_ne_zero.mpr fun heq ↦ ?_)
    have : ‖δ‖ = ‖q⁻¹‖ ^ (s₂ * n + k) := by rw [← heq, norm_pow]
    linarith
  refine ⟨hγ_ne, hδ_ne, ?_⟩
  have hrew : (1 - α * q ^ (r₁ * n + k)) * (1 - β * q ^ (r₂ * n + k)) * q /
      ((1 - γ * q ^ (s₁ * n + k)) * (1 - δ * q ^ (s₂ * n + k))) =
      (q⁻¹) ^ ((s₁ + s₂ - (r₁ + r₂)) * n) *
        ((((q⁻¹) ^ (r₁ * n + k) - α) * ((q⁻¹) ^ (r₂ * n + k) - β) * q) /
          (((q⁻¹) ^ (s₁ * n + k) - γ) * ((q⁻¹) ^ (s₂ * n + k) - δ))) := by
    rw [hfactor α, hfactor β, hfactor γ, hfactor δ]
    have hsub : r₁ * n + r₂ * n + (s₁ + s₂ - (r₁ + r₂)) * n = s₁ * n + s₂ * n := by
      rw [← add_mul, ← add_mul, ← add_mul, Nat.add_sub_of_le hrs]
    have hq_exp : q ^ (s₁ * n + k) * q ^ (s₂ * n + k) =
        q ^ ((r₁ * n + k) + (r₂ * n + k)) * q ^ ((s₁ + s₂ - (r₁ + r₂)) * n) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have h1 : (q ^ (r₁ * n + k) * ((q⁻¹) ^ (r₁ * n + k) - α)) *
        (q ^ (r₂ * n + k) * ((q⁻¹) ^ (r₂ * n + k) - β)) * q =
        q ^ ((r₁ * n + k) + (r₂ * n + k)) *
          (((q⁻¹) ^ (r₁ * n + k) - α) * ((q⁻¹) ^ (r₂ * n + k) - β) * q) := by
      rw [pow_add]; ring
    have h2 : (q ^ (s₁ * n + k) * ((q⁻¹) ^ (s₁ * n + k) - γ)) *
        (q ^ (s₂ * n + k) * ((q⁻¹) ^ (s₂ * n + k) - δ)) =
        q ^ ((r₁ * n + k) + (r₂ * n + k)) *
          (q ^ ((s₁ + s₂ - (r₁ + r₂)) * n) *
            (((q⁻¹) ^ (s₁ * n + k) - γ) * ((q⁻¹) ^ (s₂ * n + k) - δ))) := by
      calc _ = (q ^ (s₁ * n + k) * q ^ (s₂ * n + k)) *
            (((q⁻¹) ^ (s₁ * n + k) - γ) * ((q⁻¹) ^ (s₂ * n + k) - δ)) := by ring
        _ = _ := by rw [hq_exp, mul_assoc]
    rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero _ hq0), mul_comm (q ^ _),
      ← div_div, div_eq_mul_inv _ (q ^ _), ← inv_pow, mul_comm]
  rw [hrew, norm_mul, norm_pow, norm_div, norm_mul, norm_mul, norm_mul]
  have hpref : ‖q⁻¹‖ ^ ((s₁ + s₂ - (r₁ + r₂)) * n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hqinv.le
  have hnum_a : ‖(q⁻¹) ^ (r₁ * n + k) - α‖ ≤ ‖q⁻¹‖ ^ k + ‖α‖ := by
    have htri := norm_sub_le ((q⁻¹) ^ (r₁ * n + k)) α
    rw [norm_pow] at htri
    linarith [hpow_le (r₁ * n)]
  have hnum_b : ‖(q⁻¹) ^ (r₂ * n + k) - β‖ ≤ ‖q⁻¹‖ ^ k + ‖β‖ := by
    have htri := norm_sub_le ((q⁻¹) ^ (r₂ * n + k)) β
    rw [norm_pow] at htri
    linarith [hpow_le (r₂ * n)]
  have hden_c : ‖γ‖ - ‖q⁻¹‖ ^ k ≤ ‖(q⁻¹) ^ (s₁ * n + k) - γ‖ := by
    have htri := norm_sub_norm_le γ ((q⁻¹) ^ (s₁ * n + k))
    rw [norm_sub_rev, norm_pow] at htri
    linarith [hpow_le (s₁ * n)]
  have hden_d : ‖δ‖ - ‖q⁻¹‖ ^ k ≤ ‖(q⁻¹) ^ (s₂ * n + k) - δ‖ := by
    have htri := norm_sub_norm_le δ ((q⁻¹) ^ (s₂ * n + k))
    rw [norm_sub_rev, norm_pow] at htri
    linarith [hpow_le (s₂ * n)]
  have hgc_pos : 0 < ‖γ‖ - ‖q⁻¹‖ ^ k := by linarith [lt_of_lt_of_le hk_min (min_le_left _ _)]
  have hgd_pos : 0 < ‖δ‖ - ‖q⁻¹‖ ^ k := by linarith [lt_of_lt_of_le hk_min (min_le_right _ _)]
  have hquot_le : (‖(q⁻¹) ^ (r₁ * n + k) - α‖ * ‖(q⁻¹) ^ (r₂ * n + k) - β‖ * ‖q‖) /
      (‖(q⁻¹) ^ (s₁ * n + k) - γ‖ * ‖(q⁻¹) ^ (s₂ * n + k) - δ‖) ≤
      ((‖q⁻¹‖ ^ k + ‖α‖) * (‖q⁻¹‖ ^ k + ‖β‖) * ‖q‖) /
        ((‖γ‖ - ‖q⁻¹‖ ^ k) * (‖δ‖ - ‖q⁻¹‖ ^ k)) := by
    gcongr
  exact (mul_le_of_le_one_left (by positivity) hpref).trans (hquot_le.trans hk_ρ.le)

/-- Absolute summability of the `${}_3\phi_2(\alpha, \beta, q; \gamma, \delta; q, q)` summand for
`1 < ‖q‖` and `‖α * β * q‖ < ‖γ * δ‖` (valid without nonvanishing hypotheses on `α`, `β`, `γ`, `δ`
since any finitely many zero denominators only affect a finite prefix). -/
theorem summable_norm_phi32_self_term {α β γ δ q : 𝕜} (hq : 1 < ‖q‖)
    (habcd : ‖α * β * q‖ < ‖γ * δ‖) :
    Summable (fun k : ℕ ↦ ‖(TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k /
      (TauCeti.qPochhammer γ q k * TauCeti.qPochhammer δ q k)) * q ^ k‖) := by
  obtain ⟨k₀, ρ, _, hρ1, hbound⟩ :=
    exists_uniform_qPochhammer_step_bound hq habcd (r₁ := 0) (r₂ := 0) (s₁ := 0) (s₂ := 0) le_rfl
  refine summable_norm_of_eventually_le_mul hρ1 (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
  obtain ⟨hγ_ne, hδ_ne, hstep⟩ := hbound 0 k hk
  simp only [zero_mul, zero_add] at hγ_ne hδ_ne hstep
  rw [TauCeti.qPochhammer_succ α q k, TauCeti.qPochhammer_succ β q k,
    TauCeti.qPochhammer_succ γ q k, TauCeti.qPochhammer_succ δ q k, pow_succ]
  have hrew : (TauCeti.qPochhammer α q k * (1 - α * q ^ k) *
      (TauCeti.qPochhammer β q k * (1 - β * q ^ k)) /
        (TauCeti.qPochhammer γ q k * (1 - γ * q ^ k) *
          (TauCeti.qPochhammer δ q k * (1 - δ * q ^ k)))) * (q ^ k * q) =
      ((1 - α * q ^ k) * (1 - β * q ^ k) * q / ((1 - γ * q ^ k) * (1 - δ * q ^ k))) *
        ((TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k /
          (TauCeti.qPochhammer γ q k * TauCeti.qPochhammer δ q k)) * q ^ k) := by
    calc _ = ((1 - α * q ^ k) * (1 - β * q ^ k) *
          (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k) /
          (((1 - γ * q ^ k) * (1 - δ * q ^ k)) *
            (TauCeti.qPochhammer γ q k * TauCeti.qPochhammer δ q k))) * (q ^ k * q) := by ring
      _ = _ := by rw [← div_mul_div_comm]; ring
  rw [hrew, norm_mul]
  exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)

/-- Summability of the `${}_3\phi_2(\alpha, \beta, q; \gamma, \delta; q, q)` summand in a complete
normed field `𝕜` when `1 < ‖q‖` and `‖α * β * q‖ < ‖γ * δ‖`. -/
theorem summable_phi32_self_term [CompleteSpace 𝕜] {α β γ δ q : 𝕜} (hq : 1 < ‖q‖)
    (habcd : ‖α * β * q‖ < ‖γ * δ‖) :
    Summable (fun k : ℕ ↦ (TauCeti.qPochhammer α q k * TauCeti.qPochhammer β q k /
      (TauCeti.qPochhammer γ q k * TauCeti.qPochhammer δ q k)) * q ^ k) :=
  (summable_norm_phi32_self_term hq habcd).of_norm

end ExteriorDiskQPochhammer

/-! ### Part 3: Classical Pochhammer Helpers, WZ Asymptotics, Rational Gamma, and Gauss `₂F₁(1)` -/

section ClassicalPochhammer

/-- Rising factorial (Pochhammer symbol) `(a)_k = a (a + 1) ⋯ (a + k - 1)`, defined via
`Polynomial.ascPochhammer`. -/
noncomputable def pochhammer {R : Type*} [CommSemiring R] (a : R) (k : ℕ) : R :=
  (ascPochhammer R k).eval a

theorem pochhammer_def {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    pochhammer a k = (ascPochhammer R k).eval a := rfl

@[simp, grind =]
theorem pochhammer_zero {R : Type*} [CommSemiring R] (a : R) : pochhammer a 0 = 1 := by
  simp [pochhammer_def]

@[simp, grind =]
theorem pochhammer_one {R : Type*} [CommSemiring R] (a : R) : pochhammer a 1 = a := by
  simp [pochhammer_def]

/-- Rightward recurrence `(a)_{k + 1} = (a)_k * (a + k)`. -/
theorem pochhammer_succ {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    pochhammer a (k + 1) = pochhammer a k * (a + k) :=
  ascPochhammer_succ_eval k a

/-- Leftward shift recurrence `(a)_{k + 1} = a * (a + 1)_k`. -/
theorem pochhammer_succ_left {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    pochhammer a (k + 1) = a * pochhammer (a + 1) k := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [pochhammer_def, pochhammer_def, ascPochhammer_succ_left, eval_mul, eval_X, h1,
    ascPochhammer_eval_comp]
  simp

/-- Addition law `(a)_{m + n} = (a)_m * (a + m)_n`. -/
theorem pochhammer_add {R : Type*} [CommSemiring R] (a : R) (m n : ℕ) :
    pochhammer a (m + n) = pochhammer a m * pochhammer (a + m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, pochhammer_succ, ih, pochhammer_succ, mul_assoc, add_assoc]
    push_cast
    rfl

/-- Explicit product formula `(a)_k = ∏ j ∈ range k, (a + j)`. -/
theorem pochhammer_eq_prod_range {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    pochhammer a k = ∏ j ∈ range k, (a + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pochhammer_succ, ih, prod_range_succ]

@[simp, grind =]
theorem pochhammer_one_left {R : Type*} [CommSemiring R] (k : ℕ) :
    pochhammer (1 : R) k = (k.factorial : R) :=
  ascPochhammer_eval_one R k

theorem pochhammer_two_left {R : Type*} [CommSemiring R] (k : ℕ) :
    pochhammer (2 : R) k = ((k + 1).factorial : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pochhammer_succ, ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

/-- Over a field, `(a)_k ≠ 0` whenever `a + j ≠ 0` for all `j < k`. -/
theorem pochhammer_ne_zero {K : Type*} [Field K] {a : K} {k : ℕ}
    (ha : ∀ j < k, a + j ≠ 0) : pochhammer a k ≠ 0 := by
  rw [pochhammer_eq_prod_range]
  exact prod_ne_zero_iff.mpr fun j hj ↦ ha j (mem_range.mp hj)

/-- Strict positivity of `(a)_k` for `a > 0` over `ℝ`. -/
theorem pochhammer_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < pochhammer a k := by
  rw [pochhammer_eq_prod_range]
  exact prod_pos fun j _ ↦ by positivity

/-- Duplication identity `(a)_{2k} = 4^k (a / 2)_k ((a + 1) / 2)_k` over a characteristic-zero
field. -/
theorem pochhammer_two_mul {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    pochhammer a (2 * k) = (4 : K) ^ k * pochhammer (a / 2) k * pochhammer ((a + 1) / 2) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, pochhammer_succ, pochhammer_succ, ih, pochhammer_succ, pochhammer_succ, pow_succ]
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    push_cast
    field_simp [htwo]
    ring

/-- Triplication identity `(a)_{3k} = 27^k (a / 3)_k ((a + 1) / 3)_k ((a + 2) / 3)_k` over a
characteristic-zero field. -/
theorem pochhammer_three_mul {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    pochhammer a (3 * k) =
      (27 : K) ^ k * pochhammer (a / 3) k * pochhammer ((a + 1) / 3) k *
        pochhammer ((a + 2) / 3) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
    rw [h3, pochhammer_succ, pochhammer_succ, pochhammer_succ, ih, pochhammer_succ,
      pochhammer_succ, pochhammer_succ, pow_succ]
    have hthree : (3 : K) ≠ 0 := three_ne_zero
    push_cast
    field_simp [hthree]
    ring

/-- Telescoping simplification `(1 / 2)_k / (3 / 2)_k = 1 / (2k + 1)` over a characteristic-zero
field. -/
theorem pochhammer_half_div_three_halves {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    pochhammer (1 / 2 : K) k / pochhammer (3 / 2 : K) k = 1 / (2 * (k : K) + 1) := by
  have hden : pochhammer (3 / 2 : K) k ≠ 0 := by
    refine pochhammer_ne_zero fun j _ hj ↦ ?_
    have h2j : (2 * j + 3 : ℕ) = (0 : ℕ) := by
      exact_mod_cast (show (2 * (j : K) + 3 : K) = 0 by linear_combination 2 * hj)
    omega
  have hstep : pochhammer (1 / 2 : K) (k + 1) =
      pochhammer (1 / 2 : K) k * ((2 * (k : K) + 1) / 2) := by
    rw [pochhammer_succ]; congr 1; ring
  have hstep2 : pochhammer (1 / 2 : K) (k + 1) =
      (1 / 2 : K) * pochhammer (3 / 2 : K) k := by
    rw [pochhammer_succ_left]; norm_num
  have h2k1 : (2 * (k : K) + 1 : K) ≠ 0 := by
    intro hj
    have : (2 * k + 1 : ℕ) = (0 : ℕ) := by
      exact_mod_cast (show (2 * (k : K) + 1 : K) = 0 from hj)
    omega
  rw [div_eq_iff hden]
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  field_simp [h2k1, htwo]
  linear_combination 2 * (hstep.symm.trans hstep2)

/-- Bridge between `pochhammer a k * pochhammer b k / (pochhammer 1 k * pochhammer d k)` and
`ordinaryHypergeometricCoefficient a b d k`. -/
theorem pochhammer_ratio_eq_ordinaryHypergeometricCoefficient
    {K : Type*} [Field K] [CharZero K] (a b d : K) (k : ℕ) :
    pochhammer a k * pochhammer b k / (pochhammer 1 k * pochhammer d k) =
      ordinaryHypergeometricCoefficient a b d k := by
  simp only [pochhammer_def, ascPochhammer_eval_one, ordinaryHypergeometricCoefficient]
  ring

/-- Bridge between `Hypergeometric.generalizedCoeff ![a, b, 1] ![c, d] 1 k` and
`pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k)` (cancelling `(1)_k` with
`k!`). -/
theorem generalizedCoeff_three_two_one {K : Type*} [Field K] [CharZero K] (a b c d : K) (k : ℕ) :
    Hypergeometric.generalizedCoeff ![a, b, 1] ![c, d] 1 k =
      pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer d k) := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two, one_pow,
    mul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ← pochhammer_def, pochhammer_one_left]
  have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [mul_comm (k.factorial : K), mul_div_mul_right _ _ hkf]

end ClassicalPochhammer

section ClassicalWZAsymptotics

/-- Telescoping upper bound on rising-factorial ratios: if `1 < u`, `0 < v`, and
`0 ≤ (a + j) * (b + j) ≤ (u - 1 + j) * (v + j)` for all `j < K`, then
`0 ≤ pochhammer a K * pochhammer b K / (pochhammer u K * pochhammer v K) ≤ (u - 1) / (u - 1 + K)`.
-/
theorem pochhammer_ratio_le_div_add {a b u v : ℝ} (hu : 1 < u) (hv : 0 < v) (K : ℕ)
    (hnn : ∀ j < K, 0 ≤ (a + j) * (b + j))
    (hstep : ∀ j < K, (a + j) * (b + j) ≤ (u - 1 + j) * (v + j)) :
    0 ≤ pochhammer a K * pochhammer b K / (pochhammer u K * pochhammer v K) ∧
      pochhammer a K * pochhammer b K / (pochhammer u K * pochhammer v K) ≤
        (u - 1) / (u - 1 + K) := by
  induction K with
  | zero =>
    have hu1 : u - 1 ≠ 0 := (sub_pos.mpr hu).ne'
    simp [div_self hu1]
  | succ K ih =>
    obtain ⟨hnnK, hleK⟩ := ih (fun j hj ↦ hnn j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    have huK : 0 < u + K := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hvK : 0 < v + K := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hu1K : 0 < u - 1 + K := by linarith [Nat.cast_nonneg (α := ℝ) K]
    have hfac_nn : 0 ≤ (a + K) * (b + K) / ((u + K) * (v + K)) :=
      div_nonneg (hnn K (Nat.lt_succ_self K)) (by positivity)
    have hrew : pochhammer a (K + 1) * pochhammer b (K + 1) /
        (pochhammer u (K + 1) * pochhammer v (K + 1)) =
        (pochhammer a K * pochhammer b K / (pochhammer u K * pochhammer v K)) *
          ((a + K) * (b + K) / ((u + K) * (v + K))) := by
      simp only [pochhammer_succ]
      rw [div_mul_div_comm]
      ring
    rw [hrew]
    refine ⟨mul_nonneg hnnK hfac_nn, ?_⟩
    have hfac_le : (a + K) * (b + K) / ((u + K) * (v + K)) ≤
        (u - 1 + K) / (u + K) := by
      rw [div_le_div_iff₀ (by positivity) huK]
      have h1 := hstep K (Nat.lt_succ_self K)
      nlinarith
    calc
      (pochhammer a K * pochhammer b K / (pochhammer u K * pochhammer v K)) *
          ((a + K) * (b + K) / ((u + K) * (v + K)))
          ≤ ((u - 1) / (u - 1 + K)) * ((u - 1 + K) / (u + K)) :=
        mul_le_mul hleK hfac_le hfac_nn (by positivity)
      _ = (u - 1) / (u - 1 + (K + 1 : ℕ)) := by
        push_cast
        have hsum : u - 1 + ((K : ℝ) + 1) = u + K := by ring
        rw [hsum]
        field_simp [hu1K.ne', huK.ne']

/-- Uniform `(K + 1)`-multiplied upper bound `((K : ℝ) + 1) * (...) ≤ u` from
`pochhammer_ratio_le_div_add`. -/
theorem add_one_mul_pochhammer_ratio_le {a b u v : ℝ} (hu : 1 < u) (hv : 0 < v) (K : ℕ)
    (hnn : ∀ j < K, 0 ≤ (a + j) * (b + j))
    (hstep : ∀ j < K, (a + j) * (b + j) ≤ (u - 1 + j) * (v + j)) :
    ((K : ℝ) + 1) * (pochhammer a K * pochhammer b K / (pochhammer u K * pochhammer v K)) ≤ u := by
  obtain ⟨_, hle⟩ := pochhammer_ratio_le_div_add hu hv K hnn hstep
  have hu1K : 0 < u - 1 + K := by linarith [Nat.cast_nonneg (α := ℝ) K]
  calc
    ((K : ℝ) + 1) * (pochhammer a K * pochhammer b K / (pochhammer u K * pochhammer v K))
        ≤ ((K : ℝ) + 1) * ((u - 1) / (u - 1 + K)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ u := by
      rw [mul_div_assoc', div_le_iff₀ hu1K]
      have hsq : 0 ≤ (u - 1) ^ 2 + (K : ℝ) := by positivity
      nlinarith

private lemma isEquivalent_pochhammer_ratio {a b u v : ℝ}
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m)
    (hu : ∀ m : ℕ, u + m ≠ 0) (hv : ∀ m : ℕ, v + m ≠ 0) :
    (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer u k * pochhammer v k)) ~[atTop]
      fun k : ℕ ↦ (Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b)) *
        (k : ℝ) ^ (a + b - u - v) := by
  have hu' : ∀ m : ℕ, u ≠ -m := fun m hm ↦ hu m (by linear_combination hm)
  have hv' : ∀ m : ℕ, v ≠ -m := fun m hm ↦ hv m (by linear_combination hm)
  have hGa := Real.Gamma_ne_zero ha
  have hGb := Real.Gamma_ne_zero hb
  have hGu := Real.Gamma_ne_zero hu'
  have hGv := Real.Gamma_ne_zero hv'
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
      Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b))).mul
    (((Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).mul
      (Real.isEquivalent_Gamma_natCast_add_one_add (b - 1))).div
      ((Real.isEquivalent_Gamma_natCast_add_one_add (u - 1)).mul
        (Real.isEquivalent_Gamma_natCast_add_one_add (v - 1))))
  refine (hquot.congr_left ?_).congr_right ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have hGuk : Real.Gamma (u + k) ≠ 0 :=
      Real.Gamma_ne_zero fun m hm ↦ hu (k + m) (by push_cast; linear_combination hm)
    have hGvk : Real.Gamma (v + k) ≠ 0 :=
      Real.Gamma_ne_zero fun m hm ↦ hv (k + m) (by push_cast; linear_combination hm)
    simp only [Pi.mul_apply, Pi.div_apply, pochhammer_def]
    rw [show (k : ℝ) + 1 + (a - 1) = a + k by ring,
      show (k : ℝ) + 1 + (b - 1) = b + k by ring,
      show (k : ℝ) + 1 + (u - 1) = u + k by ring,
      show (k : ℝ) + 1 + (v - 1) = v + k by ring,
      ← Real.Gamma_add_nat_div_Gamma_eq a ha, ← Real.Gamma_add_nat_div_Gamma_eq b hb,
      ← Real.Gamma_add_nat_div_Gamma_eq u hu', ← Real.Gamma_add_nat_div_Gamma_eq v hv']
    field_simp [hGa, hGb, hGu, hGv, hGuk, hGvk]
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply]
    congr 1
    rw [show (k : ℝ) ^ (a - 1) * (k ! : ℝ) * ((k : ℝ) ^ (b - 1) * (k ! : ℝ)) /
        ((k : ℝ) ^ (u - 1) * (k ! : ℝ) * ((k : ℝ) ^ (v - 1) * (k ! : ℝ))) =
        (k : ℝ) ^ (a - 1) * (k : ℝ) ^ (b - 1) / ((k : ℝ) ^ (u - 1) * (k : ℝ) ^ (v - 1)) by
          field_simp [hfac],
      ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, ← Real.rpow_sub hk_pos]
    congr 1; ring

private lemma eventually_zero_pochhammer_ratio {a b u v : ℝ}
    (hab : (∃ m : ℕ, a = -m) ∨ ∃ m : ℕ, b = -m) :
    ∃ K : ℕ, ∀ k, K < k →
      pochhammer a k * pochhammer b k / (pochhammer u k * pochhammer v k) = 0 := by
  rcases hab with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> refine ⟨m, fun k hmk ↦ ?_⟩ <;>
    (have h0 := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) hmk
     simp [pochhammer_def, h0])

/-- Absolute summability of `(a)_k (b)_k / ((u)_k (v)_k)` whenever `u + k ≠ 0`, `v + k ≠ 0`, and
`a + b + 1 < u + v`. -/
theorem summable_abs_pochhammer_ratio {a b u v : ℝ}
    (hu : ∀ k : ℕ, u + k ≠ 0) (hv : ∀ k : ℕ, v + k ≠ 0) (hab : a + b + 1 < u + v) :
    Summable (fun k : ℕ ↦
      |pochhammer a k * pochhammer b k / (pochhammer u k * pochhammer v k)|) := by
  by_cases hneg : (∃ m : ℕ, a = -m) ∨ ∃ m : ℕ, b = -m
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammer_ratio (u := u) (v := v) hneg
    refine summable_of_ne_finset_zero (s := range (K + 1)) fun k hk ↦ ?_
    rw [hK k (by rw [mem_range, not_lt] at hk; omega), abs_zero]
  push Not at hneg
  have hsum := (Real.summable_nat_rpow.mpr (by linarith : a + b - u - v < -1)).mul_left
    |Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b)|
  refine summable_of_isBigO_nat hsum
    ((isEquivalent_pochhammer_ratio hneg.1 hneg.2 hu hv).isBigO.norm_left.trans
      (Asymptotics.isBigO_of_le atTop fun k ↦ ?_))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _))]

/-- Decay `(a)_k (b)_k / ((u)_k (v)_k) → 0` as `k → ∞` whenever `u + k ≠ 0`, `v + k ≠ 0`, and
`a + b < u + v`. -/
theorem tendsto_pochhammer_ratio_zero {a b u v : ℝ}
    (hu : ∀ k : ℕ, u + k ≠ 0) (hv : ∀ k : ℕ, v + k ≠ 0) (hab : a + b < u + v) :
    Tendsto (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer u k * pochhammer v k))
      atTop (𝓝 0) := by
  by_cases hneg : (∃ m : ℕ, a = -m) ∨ ∃ m : ℕ, b = -m
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammer_ratio (u := u) (v := v) hneg
    exact tendsto_atTop_of_eventually_const (i₀ := K + 1) fun k hk ↦ hK k (by omega)
  push Not at hneg
  have heq := isEquivalent_pochhammer_ratio hneg.1 hneg.2 hu hv
  have hlim : Tendsto (fun k : ℕ ↦
      (Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b)) *
        (k : ℝ) ^ (a + b - u - v)) atTop (𝓝 0) := by
    have hr := ((tendsto_rpow_neg_atTop (by linarith : 0 < u + v - a - b)).comp
      tendsto_natCast_atTop_atTop).const_mul
      (Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b))
    rw [mul_zero] at hr
    exact hr.congr fun k ↦ by simp [show -(u + v - a - b) = a + b - u - v by ring]
  exact heq.symm.tendsto_nhds hlim

/-- Decay `(k + 1) * (a)_k (b)_k / ((u)_k (v)_k) → 0` as `k → ∞` whenever `u + k ≠ 0`,
`v + k ≠ 0`, and `a + b + 1 < u + v` (handles degree-`1` polynomial numerators in classical WZ
certificates). -/
theorem tendsto_add_one_mul_pochhammer_ratio_zero {a b u v : ℝ}
    (hu : ∀ k : ℕ, u + k ≠ 0) (hv : ∀ k : ℕ, v + k ≠ 0) (hab : a + b + 1 < u + v) :
    Tendsto (fun k : ℕ ↦
      ((k : ℝ) + 1) * (pochhammer a k * pochhammer b k / (pochhammer u k * pochhammer v k)))
      atTop (𝓝 0) := by
  by_cases hneg : (∃ m : ℕ, a = -m) ∨ ∃ m : ℕ, b = -m
  · obtain ⟨K, hK⟩ := eventually_zero_pochhammer_ratio (u := u) (v := v) hneg
    refine tendsto_atTop_of_eventually_const (i₀ := K + 1) fun k hk ↦ ?_
    rw [hK k (by omega), mul_zero]
  push Not at hneg
  have hk_equiv : (fun k : ℕ ↦ (k : ℝ) + 1) ~[atTop] fun k : ℕ ↦ (k : ℝ) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have h1 : Tendsto (fun k : ℕ ↦ 1 + (1 : ℝ) / (k : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      simp only [Pi.div_apply]
      field_simp [hk0]
    · filter_upwards [eventually_ne_atTop 0] with k hk using Nat.cast_ne_zero.mpr hk
  have heq := hk_equiv.mul (isEquivalent_pochhammer_ratio hneg.1 hneg.2 hu hv)
  have hlim : Tendsto (fun k : ℕ ↦
      (Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b)) *
        (k : ℝ) ^ (a + b + 1 - u - v)) atTop (𝓝 0) := by
    have hr := ((tendsto_rpow_neg_atTop (by linarith : 0 < u + v - a - b - 1)).comp
      tendsto_natCast_atTop_atTop).const_mul
      (Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b))
    rw [mul_zero] at hr
    exact hr.congr fun k ↦ by simp [show -(u + v - a - b - 1) = a + b + 1 - u - v by ring]
  refine heq.symm.tendsto_nhds (hlim.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  simp only [Pi.mul_apply]
  calc
    (Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b)) *
        (k : ℝ) ^ (a + b + 1 - u - v)
      = (Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b)) *
          ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (a + b - u - v)) := by
        rw [← Real.rpow_add hk_pos, show (1 : ℝ) + (a + b - u - v) = a + b + 1 - u - v by ring]
    _ = (k : ℝ) * ((Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b)) *
          (k : ℝ) ^ (a + b - u - v)) := by rw [Real.rpow_one]; ring

/-- Balanced rising-factorial ratio limit: when `a + b = u + v` and none of `a, b, u, v` is a
nonpositive integer, `(a)_k (b)_k / ((u)_k (v)_k) → Γ(u) Γ(v) / (Γ(a) Γ(b))` as `k → ∞`. -/
theorem tendsto_pochhammer_ratio_of_balanced {a b u v : ℝ}
    (ha : ∀ m : ℕ, a ≠ -m) (hb : ∀ m : ℕ, b ≠ -m)
    (hu : ∀ m : ℕ, u + m ≠ 0) (hv : ∀ m : ℕ, v + m ≠ 0) (hbal : a + b = u + v) :
    Tendsto (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer u k * pochhammer v k))
      atTop (𝓝 (Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b))) := by
  have heq := isEquivalent_pochhammer_ratio ha hb hu hv
  have hexp : a + b - u - v = 0 := by linarith
  refine heq.symm.tendsto_nhds ?_
  simpa only [hexp, Real.rpow_zero, mul_one] using
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b))
        atTop (𝓝 (Real.Gamma u * Real.Gamma v / (Real.Gamma a * Real.Gamma b))))

/-- Dominated-tail criterion for classical WZ column-tail vanishing: if `G n K → 0` as `K → ∞` for
every fixed `n : ℕ` and `‖G n K‖ ≤ B n` uniformly in `K : ℕ` for all `n ≥ N₀` where `B` is
summable, then every column `n ↦ G n K` is summable and `∑' n, G n K → 0` as `K → ∞`. -/
theorem tendsto_tsum_zero_of_eventually_dominated {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {G : ℕ → ℕ → 𝕜} (hlim : ∀ n : ℕ, Tendsto (fun K : ℕ ↦ G n K) atTop (𝓝 0))
    {N₀ : ℕ} {B : ℕ → ℝ} (hB : Summable B) (hdom : ∀ n ≥ N₀, ∀ K : ℕ, ‖G n K‖ ≤ B n) :
    (∀ K : ℕ, Summable (fun n : ℕ ↦ G n K)) ∧
      Tendsto (fun K : ℕ ↦ ∑' n : ℕ, G n K) atTop (𝓝 0) := by
  have hB_shift : Summable (fun m : ℕ ↦ B (m + N₀)) :=
    (summable_nat_add_iff N₀).mpr hB
  have htail_sum : ∀ K : ℕ, Summable (fun m : ℕ ↦ G (m + N₀) K) := fun K ↦
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ hdom (m + N₀) (Nat.le_add_left N₀ m) K) hB_shift
  have hcol_sum : ∀ K : ℕ, Summable (fun n : ℕ ↦ G n K) := fun K ↦
    (summable_nat_add_iff N₀).mp (htail_sum K)
  have hpref : Tendsto (fun K : ℕ ↦ ∑ n ∈ range N₀, G n K) atTop (𝓝 0) :=
    tendsto_sum_range_zero N₀ (g := fun K n ↦ G n K) fun n _ ↦ hlim n
  have htail : Tendsto (fun K : ℕ ↦ ∑' m : ℕ, G (m + N₀) K) atTop (𝓝 0) := by
    have htd := tendsto_tsum_of_dominated_convergence hB_shift
      (fun m ↦ hlim (m + N₀))
      (Eventually.of_forall fun K m ↦ hdom (m + N₀) (Nat.le_add_left N₀ m) K)
    simpa only [tsum_zero] using htd
  refine ⟨hcol_sum, ?_⟩
  have hadd : Tendsto (fun K : ℕ ↦ (∑ n ∈ range N₀, G n K) + ∑' m : ℕ, G (m + N₀) K)
      atTop (𝓝 (0 + 0)) := hpref.add htail
  rw [add_zero] at hadd
  exact hadd.congr fun K ↦ (hcol_sum K).sum_add_tsum_nat_add N₀

end ClassicalWZAsymptotics

section RationalGammaAndGauss

/-- Evaluation `Γ(3 / 2) = √π / 2`. -/
theorem gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- Euler reflection at `1 / 3`: `Γ(2 / 3) = 2π / (√3 * Γ(1 / 3))`. -/
theorem gamma_two_thirds :
    Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
  have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [eq_div_iff (mul_ne_zero hs3 hG3)]
  have hdiv : Real.pi / (Real.sqrt 3 / 2) = 2 * Real.pi / Real.sqrt 3 := by field_simp [hs3]
  rw [hdiv] at href
  have href' : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.sqrt 3 = 2 * Real.pi :=
    (eq_div_iff hs3).mp href
  linear_combination href'

/-- Euler reflection at `1 / 4`: `Γ(3 / 4) = √2 * π / Γ(1 / 4)`. -/
theorem gamma_three_quarters :
    Real.Gamma (3 / 4) = Real.sqrt 2 * Real.pi / Real.Gamma (1 / 4) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at href
  have hG4 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [eq_div_iff hG4]
  have href' : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) * (Real.sqrt 2 / 2) = Real.pi :=
    (eq_div_iff (by positivity)).mp href
  linear_combination (Real.sqrt 2) * href' -
    (Real.Gamma (1 / 4) * Real.Gamma (3 / 4) / 2) * hs2_sq

/-- Euler reflection at `1 / 6`: `Γ(5 / 6) = 2π / Γ(1 / 6)`. -/
theorem gamma_five_sixths : Real.Gamma (5 / 6) = 2 * Real.pi / Real.Gamma (1 / 6) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
    show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six] at href
  have hG6 : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [eq_div_iff hG6]
  linear_combination href

/-- Legendre duplication + reflection expressing `Γ(1 / 6)` in terms of `Γ(1 / 3) ^ 2`:
`Γ(1 / 6) = 2 ^ (-1 / 3) * (√3 / √π) * Γ(1 / 3) ^ 2`. -/
theorem gamma_one_sixth_eq_gamma_one_third :
    Real.Gamma (1 / 6) =
      (2 : ℝ) ^ (-1 / 3 : ℝ) * (Real.sqrt 3 / Real.sqrt Real.pi) * Real.Gamma (1 / 3) ^ 2 := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6 : ℝ)
  rw [show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num,
    show 2 * (1 / 6 : ℝ) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, gamma_two_thirds] at hdup
  have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hspi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpow_tot : (2 : ℝ) ^ (2 / 3 : ℝ) * 2⁻¹ = (2 : ℝ) ^ (-1 / 3 : ℝ) := by
    rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h1 : Real.Gamma (1 / 6) * (2 * Real.pi) =
      Real.Gamma (1 / 3) * (2 : ℝ) ^ (2 / 3 : ℝ) * Real.sqrt Real.pi *
        (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
    have hd := (mul_div_assoc' (Real.Gamma (1 / 6)) (2 * Real.pi)
      (Real.sqrt 3 * Real.Gamma (1 / 3))).symm.trans hdup
    exact (div_eq_iff (mul_ne_zero hs3 hG3)).mp hd
  have h2 : Real.Gamma (1 / 6) =
      ((2 : ℝ) ^ (2 / 3 : ℝ) * 2⁻¹) * (Real.sqrt 3 / Real.sqrt Real.pi) *
        Real.Gamma (1 / 3) ^ 2 := by
    refine mul_right_cancel₀ (mul_ne_zero two_ne_zero hpi) ?_
    have hpi2 : 2 * Real.pi = 2 * Real.sqrt Real.pi ^ 2 := by rw [hspi_sq]
    rw [h1, hpi2]
    field_simp [hspi]
  rwa [hpow_tot] at h2

/-- Expressing `Γ(5 / 6)` in terms of `Γ(1 / 3) ^ 2`:
`Γ(5 / 6) = 2 ^ (4 / 3) * π * √π / (√3 * Γ(1 / 3) ^ 2)`. -/
theorem gamma_five_sixths_eq_gamma_one_third :
    Real.Gamma (5 / 6) =
      (2 : ℝ) ^ (4 / 3 : ℝ) * Real.pi * Real.sqrt Real.pi /
        (Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2) := by
  rw [gamma_five_sixths, gamma_one_sixth_eq_gamma_one_third]
  have hG3 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hexp : (-1 / 3 : ℝ) = -(1 / 3 : ℝ) := by norm_num
  rw [hexp]
  have hp1 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hp2 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (4 / 3 : ℝ) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  field_simp [hG3, hs3, hspi, hp1]
  rw [hp2]

/-- Gauss's summation theorem at `z = 1` in rising-factorial `₃F₂(a, b, 1; 1, d | 1)` form:
whenever `d + n ≠ 0` (`∀ n : ℕ`) and `a + b < d`,
`HasSum (fun k ↦ pochhammer a k * pochhammer b k / (pochhammer 1 k * pochhammer d k))`
`(Γ(d) * Γ(d - a - b) / (Γ(d - a) * Real.Gamma (d - b)))`. -/
theorem hasSum_gauss_hypergeom {a b d : ℝ} (hd : ∀ n : ℕ, d + n ≠ 0) (habd : a + b < d) :
    HasSum (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer 1 k * pochhammer d k))
      (Real.Gamma d * Real.Gamma (d - a - b) / (Real.Gamma (d - a) * Real.Gamma (d - b))) := by
  have hpos : 0 < d - a - b := by linarith
  refine (Real.hasSum_ordinaryHypergeometricCoefficient hd hpos).congr_fun fun k ↦ ?_
  exact pochhammer_ratio_eq_ordinaryHypergeometricCoefficient a b d k

/-- Symmetric `₃F₂(a, b, 1; c, 1 | 1)` form of `hasSum_gauss_hypergeom`. -/
theorem hasSum_gauss_hypergeom_symm {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (habc : a + b < c) :
    HasSum (fun k : ℕ ↦ pochhammer a k * pochhammer b k / (pochhammer c k * pochhammer 1 k))
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
  refine (hasSum_gauss_hypergeom hc habc).congr_fun fun k ↦ ?_
  rw [mul_comm (pochhammer c k)]

end RationalGammaAndGauss

end Papers.arxiv_2602_14314
