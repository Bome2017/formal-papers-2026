module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hitesh Kumar, Bojan Mohar, Shivaramakrishna
   Pragada, "An improved bound for the strong clique index of graphs", arXiv:2607.02698,
   https://arxiv.org/abs/2607.02698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrongClique
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2607_02698.PolarityProduct
import Papers.arxiv_2607_02698.SmallCounterexamples
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Asymptotic Cubic Lower Bounds for the Edge Degree-Diameter Function `h_3(Δ)`

This module formalizes the asymptotic lower bound on `h_3(Δ) / Δ^3` obtained by combining the
projective-plane polarity product `G[H, p]` over prime-order fields `𝔽_p` with the Prime Number
Theorem in short multiplicative intervals `[(1 - ε) N, N]`, and specializes the general bound to
the Odd graph `O_4` and the Truncated Witt graph `W`.

All proofs rely solely on standard Lean axioms.

## Main Definitions

* `Papers.«arxiv-2607.02698».EdgeDegDiamThreeUpperProblem`: the open problem asking whether
  `h_3(Δ) ≤ (253 / 225) Δ^3` holds for all sufficiently large `Δ`.

## Main Results

* `Papers.«arxiv-2607.02698».exists_prime_in_interval` and
  `Papers.«arxiv-2607.02698».eventually_exists_prime_in_interval`: for every `ε > 0` and all
  sufficiently large `N : ℝ`, there exists a prime `p` with `(1 - ε) * N ≤ p ≤ N`.
* `Papers.«arxiv-2607.02698».isBoundedUnder_ge_edgeDegDiamNum_three_div_cube`,
  `Papers.«arxiv-2607.02698».isBoundedUnder_le_edgeDegDiamNum_three_div_cube`,
  `Papers.«arxiv-2607.02698».isCoboundedUnder_ge_edgeDegDiamNum_three_div_cube`, and
  `Papers.«arxiv-2607.02698».isCoboundedUnder_le_edgeDegDiamNum_three_div_cube`: unconditional
  boundedness and coboundedness of `h_3(Δ) / Δ^3` in `ℝ`, guarding `Filter.liminf` and
  `Filter.limsup` against conditional-completeness defaults.
* `Papers.«arxiv-2607.02698».liminf_edgeDegDiamNum_three_div_cube_ge_of_pos_maxDegree` and
  `Papers.«arxiv-2607.02698».liminf_edgeDegDiamNum_three_div_cube_ge_of_isRegular`: for any
  `Δ(H)`-regular finite graph `H` with `ediam(L(H)) ≤ 3`,
  `liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ |E(H)| / Δ(H)^3`.
* `Papers.«arxiv-2607.02698».thirtyFive_div_thirtyTwo_le_liminf_edgeDegDiamNum_three`:
  specialization to `O_4`, yielding `liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ 35 / 32`.
* `Papers.«arxiv-2607.02698».liminf_edgeDegDiamNum_three_div_cube_ge`,
  `Papers.«arxiv-2607.02698».liminf_edgeDegDiamNum_three_div_cube_ge_iff`,
  `Papers.«arxiv-2607.02698».eventually_gt_one_add_mul_cube_of_lt`, and
  `Papers.«arxiv-2607.02698».eventually_gt_one_add_mul_cube_of_mem_Ioo`: specialization to the
  Truncated Witt graph `W`, proving `liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ 253 / 225` and its equivalence
  with `h_3(Δ) > (1 + ε) Δ^3` eventually for every `0 < ε < 28 / 225`.
* `Papers.«arxiv-2607.02698».not_edgeDegDiamAsymptoticConjecture` and
  `Papers.«arxiv-2607.02698».eventually_edgeDegDiamNum_three_gt_cubic_bound`: disproof of
  `SimpleGraph.EdgeDegDiamAsymptoticConjecture` at `t = 3` and eventual strict failure of
  `h_3(Δ) ≤ Δ^3 - Δ^2 + Δ + 2` for all sufficiently large `Δ`.
* `Papers.«arxiv-2607.02698».tendsto_edgeDegDiamNum_three_div_cube_of_upperProblem`: if
  `EdgeDegDiamThreeUpperProblem` holds, then `h_3(Δ) / Δ^3 → 253 / 225` as `Δ → ∞`.

## Source correspondence

Corresponds to `arXiv:2607.02698v1` (`line_graph.tex`):
* `\label{conj:power_3}` and `\label{conj:large_max_degree}` (`line_graph.tex`, lines 166–177):
  `eventually_edgeDegDiamNum_three_gt_cubic_bound`, `not_edgeDegDiamAsymptoticConjecture`.
* `\label{thm:infinite_counter_power_3}` (`line_graph.tex`, lines 179–188 & 579–588):
  `thirtyFive_div_thirtyTwo_le_liminf_edgeDegDiamNum_three`,
  `liminf_edgeDegDiamNum_three_div_cube_ge`, `liminf_edgeDegDiamNum_three_div_cube_ge_iff`,
  `eventually_gt_one_add_mul_cube_of_mem_Ioo`, `infinite_counterexample_power_three`.
* Open Problem (`line_graph.tex`, lines 192–194): `EdgeDegDiamThreeUpperProblem`,
  `tendsto_edgeDegDiamNum_three_div_cube_of_upperProblem`.
* `\label{lemma:h_3_lower_bound}` (`line_graph.tex`, lines 561–577): `exists_prime_in_interval`,
  `liminf_edgeDegDiamNum_three_div_cube_ge_of_pos_maxDegree`,
  `liminf_edgeDegDiamNum_three_div_cube_ge_of_isRegular`.
-/

public section

namespace Papers.arxiv_2607_02698

/-! ### Prime Number Theorem in Short Multiplicative Intervals -/

private lemma exists_abs_primeTheta_rat_sub_self_le_mul {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |TauCeti.primeTheta ℚ Set.univ x - x| ≤ δ * x := by
  have hev : ∀ᶠ x : ℝ in Filter.atTop, ‖TauCeti.primeTheta ℚ Set.univ x - x‖ ≤ δ * ‖x‖ :=
    (TauCeti.primeIdealTheorem ℚ).2.1.isLittleO.bound hδ
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₁, hX₁⟩ := hev
  refine ⟨max 2 X₁, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have h := hX₁ x ((le_max_right _ _).trans hx)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0] at h

private lemma exists_prime_gt_le_of_primeTheta_rat_lt {y N : ℝ}
    (hlt : TauCeti.primeTheta ℚ Set.univ y < TauCeti.primeTheta ℚ Set.univ N) :
    ∃ p : ℕ, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ N := by
  by_contra! hno
  have hsub : TauCeti.primesLE ℚ N ⊆ TauCeti.primesLE ℚ y := by
    intro v hv
    rw [TauCeti.mem_normLE] at hv ⊢
    have hp : (Ideal.absNorm v.asIdeal).Prime := by
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    exact le_of_not_gt fun hy_lt ↦ (hno (Ideal.absNorm v.asIdeal) hp hy_lt).not_ge hv
  have hnonneg : ∀ v ∈ TauCeti.primesLE ℚ y, v ∉ TauCeti.primesLE ℚ N →
      0 ≤ (Set.univ : Set _).indicator (fun w ↦ Real.log (Ideal.absNorm w.asIdeal : ℝ)) v := by
    intro v _ _
    rw [Set.indicator_univ]
    exact Real.log_nonneg (by linarith [TauCeti.two_le_absNorm_asIdeal_real v])
  have hle : TauCeti.primeTheta ℚ Set.univ N ≤ TauCeti.primeTheta ℚ Set.univ y := by
    rw [TauCeti.primeTheta_apply, TauCeti.primeTheta_apply]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg
  exact hlt.not_ge hle

/-- Explicit threshold form of the Prime Number Theorem in short multiplicative intervals:
for every `ε > 0`, there exists `N₀ : ℝ` such that every `N ≥ N₀` admits a prime `p` satisfying
`(1 - ε) * N ≤ p ≤ N`. -/
theorem exists_prime_in_interval {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∃ p : ℕ, p.Prime ∧ (1 - ε) * N ≤ (p : ℝ) ∧ (p : ℝ) ≤ N := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨2, fun N hN ↦ ⟨2, Nat.prime_two, ?_, by norm_num; linarith⟩⟩
    have hN0 : 0 ≤ N := by linarith
    have hnonpos : (1 - ε) * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hN0
    norm_num
    linarith
  · push Not at hε1
    have h1sub_pos : 0 < 1 - ε := by linarith
    obtain ⟨X₀, hX₀, htheta⟩ :=
      exists_abs_primeTheta_rat_sub_self_le_mul (by linarith : 0 < ε / 3)
    refine ⟨X₀ / (1 - ε), fun N hN ↦ ?_⟩
    have hyX₀ : X₀ ≤ (1 - ε) * N := by
      have h := mul_le_mul_of_nonneg_left hN h1sub_pos.le
      rwa [mul_div_cancel₀ X₀ h1sub_pos.ne'] at h
    have hN_pos : 0 < N := by
      have hXpos : 0 < X₀ := by linarith
      exact pos_of_mul_pos_right (hXpos.trans_le hyX₀) h1sub_pos.le
    have hNX₀ : X₀ ≤ N := by nlinarith
    have hy_ub : TauCeti.primeTheta ℚ Set.univ ((1 - ε) * N) ≤
        (1 + ε / 3) * ((1 - ε) * N) := by
      have h := (abs_le.mp (htheta ((1 - ε) * N) hyX₀)).2
      linarith
    have hN_lb : (1 - ε / 3) * N ≤ TauCeti.primeTheta ℚ Set.univ N := by
      have h := (abs_le.mp (htheta N hNX₀)).1
      linarith
    have hstrict : (1 + ε / 3) * ((1 - ε) * N) < (1 - ε / 3) * N := by
      have hdiff : (1 - ε / 3) * N - (1 + ε / 3) * ((1 - ε) * N) =
          (ε * (1 + ε) / 3) * N := by ring
      have hpos : 0 < (ε * (1 + ε) / 3) * N := by positivity
      linarith
    obtain ⟨p, hp, hpy, hpN⟩ :=
      exists_prime_gt_le_of_primeTheta_rat_lt (hy_ub.trans_lt (hstrict.trans_le hN_lb))
    exact ⟨p, hp, hpy.le, hpN⟩

/-- Filter-eventual form of the Prime Number Theorem in short multiplicative intervals:
for every `ε > 0`, eventually for large `N : ℝ` there is a prime `p ∈ [(1 - ε) * N, N]`. -/
theorem eventually_exists_prime_in_interval {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in Filter.atTop, ∃ p : ℕ, p.Prime ∧ (1 - ε) * N ≤ (p : ℝ) ∧ (p : ℝ) ≤ N := by
  rw [Filter.eventually_atTop]
  exact exists_prime_in_interval hε

/-! ### Boundedness and Coboundedness of `h_3(Δ) / Δ^3` in `ℝ` -/

/-- Strict positivity of the normalized cubic edge degree-diameter ratio `h_3(Δ) / Δ^3` for every
`Δ ≥ 1`. -/
theorem edgeDegDiamNum_three_div_cube_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    0 < (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3 := by
  have hnum : 0 < (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) := by
    exact_mod_cast SimpleGraph.edgeDegDiamNum_pos 3 Δ
  have hden : 0 < (Δ : ℝ) ^ 3 := by
    have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    positivity
  exact div_pos hnum hden

/-- Explicit elementary upper bound `h_3(Δ) / Δ^3 ≤ 17` for every `Δ ≥ 1`, derived from the
closed-ball bound `h_3(Δ) ≤ 2 * (Δ + 1)^3 + 1`. -/
theorem edgeDegDiamNum_three_div_cube_le_seventeen {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3 ≤ 17 := by
  have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hcube_pos : 0 < (Δ : ℝ) ^ 3 := by positivity
  rw [div_le_iff₀ hcube_pos]
  have hnat : SimpleGraph.edgeDegDiamNum 3 Δ ≤ 2 * (Δ + 1) ^ 3 + 1 :=
    SimpleGraph.edgeDegDiamNum_le_two_mul_add_one_pow_succ 3 Δ
  have hreal : (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) ≤ 2 * ((Δ : ℝ) + 1) ^ 3 + 1 := by
    exact_mod_cast hnat
  have hpoly : 2 * ((Δ : ℝ) + 1) ^ 3 + 1 ≤ 17 * (Δ : ℝ) ^ 3 := by
    have hdiff : 17 * (Δ : ℝ) ^ 3 - (2 * ((Δ : ℝ) + 1) ^ 3 + 1) =
        ((Δ : ℝ) - 1) * (15 * (Δ : ℝ) ^ 2 + 9 * (Δ : ℝ) + 3) := by ring
    nlinarith
  exact hreal.trans hpoly

/-- `h_3(Δ) / Δ^3` is bounded below along `Filter.atTop` in `ℝ`. -/
theorem isBoundedUnder_ge_edgeDegDiamNum_three_div_cube :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3) :=
  ⟨0, (Filter.eventually_ge_atTop 1).mono fun _ hΔ ↦
    (edgeDegDiamNum_three_div_cube_pos hΔ).le⟩

/-- `h_3(Δ) / Δ^3` is bounded above along `Filter.atTop` in `ℝ`. -/
theorem isBoundedUnder_le_edgeDegDiamNum_three_div_cube :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3) :=
  ⟨17, (Filter.eventually_ge_atTop 1).mono fun _ hΔ ↦
    edgeDegDiamNum_three_div_cube_le_seventeen hΔ⟩

/-- `h_3(Δ) / Δ^3` is cobounded below along `Filter.atTop` in `ℝ`, guarding `Filter.liminf`. -/
theorem isCoboundedUnder_ge_edgeDegDiamNum_three_div_cube :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3) :=
  isBoundedUnder_le_edgeDegDiamNum_three_div_cube.isCobounded_ge

/-- `h_3(Δ) / Δ^3` is cobounded above along `Filter.atTop` in `ℝ`, guarding `Filter.limsup`. -/
theorem isCoboundedUnder_le_edgeDegDiamNum_three_div_cube :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3) :=
  isBoundedUnder_ge_edgeDegDiamNum_three_div_cube.isCobounded_le

/-! ### General Polarity-Product Asymptotic Lower Bound -/

/-- Explicit eventual lower bound on `h_3(Δ) / Δ^3` from any `Δ(H)`-regular graph `H` of positive
maximum degree with `ediam(L(H)) ≤ 3`: for every `c < |E(H)| / Δ(H)^3`, eventually
`c < h_3(Δ) / Δ^3`. -/
theorem eventually_lt_edgeDegDiamNum_three_div_cube_of_lt {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree H.maxDegree) (hdiam : H.lineGraph.ediam ≤ 3)
    (hΔH : 1 ≤ H.maxDegree) {c : ℝ}
    (hc : c < (H.edgeFinset.card : ℝ) / (H.maxDegree : ℝ) ^ 3) :
    ∀ᶠ Δ : ℕ in Filter.atTop,
      c < (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3 := by
  by_cases hc0 : c < 0
  · refine (Filter.eventually_ge_atTop 1).mono fun Δ hΔ1 ↦ ?_
    exact hc0.trans (edgeDegDiamNum_three_div_cube_pos hΔ1)
  · push Not at hc0
    set d : ℝ := (H.maxDegree : ℝ)
    set R : ℝ := (H.edgeFinset.card : ℝ) / d ^ 3
    have hd_pos : 0 < d := by
      have hd1 : (1 : ℝ) ≤ (H.maxDegree : ℝ) := by exact_mod_cast hΔH
      linarith
    have hR_pos : 0 < R := hc0.trans_lt hc
    have hE_pos : 0 < (H.edgeFinset.card : ℝ) := by
      rw [div_pos_iff_of_pos_right (pow_pos hd_pos 3)] at hR_pos
      exact hR_pos
    set δ : ℝ := min (1 / 2) ((R - c) / (8 * R))
    have hδ_pos : 0 < δ := by
      refine lt_min (by norm_num) ?_
      exact div_pos (by linarith) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_gap : δ ≤ (R - c) / (8 * R) := min_le_right _ _
    obtain ⟨N₀, hPNT⟩ := exists_prime_in_interval hδ_pos
    set B : ℝ := d * (max N₀ (2 / δ) + 1)
    obtain ⟨Δ₀, hΔ₀⟩ := exists_nat_gt B
    rw [Filter.eventually_atTop]
    refine ⟨max Δ₀ 1, fun Δ hΔ_max ↦ ?_⟩
    have hΔ_ge₀ : Δ₀ ≤ Δ := (le_max_left Δ₀ 1).trans hΔ_max
    have hΔ1 : 1 ≤ Δ := (le_max_right Δ₀ 1).trans hΔ_max
    have hΔ_pos : 0 < (Δ : ℝ) := by exact_mod_cast hΔ1
    have hB_lt : B < (Δ : ℝ) := hΔ₀.trans_le (by exact_mod_cast hΔ_ge₀)
    set N : ℝ := (Δ : ℝ) / d - 1
    have hN_ge_max : max N₀ (2 / δ) ≤ N := by
      have hlt : d * (max N₀ (2 / δ) + 1) < d * (N + 1) := by
        have hEq : d * (N + 1) = (Δ : ℝ) := by
          dsimp [N]
          field_simp [hd_pos.ne']
          ring
        rwa [hEq]
      have h1 : max N₀ (2 / δ) + 1 < N + 1 := lt_of_mul_lt_mul_left hlt hd_pos.le
      linarith
    obtain ⟨p, hp, hp_lo, hp_hi⟩ := hPNT N ((le_max_left _ _).trans hN_ge_max)
    have hdp_le_real : (H.maxDegree : ℝ) * ((p : ℝ) + 1) ≤ (Δ : ℝ) := by
      have h1 : (p : ℝ) + 1 ≤ (Δ : ℝ) / d := by
        dsimp [N] at hp_hi
        linarith
      exact (le_div_iff₀' hd_pos).mp h1
    have hdp_le : H.maxDegree * (p + 1) ≤ Δ := by
      exact_mod_cast hdp_le_real
    have hdp_ge_real : (1 - δ) * (Δ : ℝ) ≤ d * ((p : ℝ) + 1) := by
      have h1 : d * ((1 - δ) * N + 1) ≤ d * ((p : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
      have hident : d * ((1 - δ) * N + 1) = (1 - δ) * (Δ : ℝ) + δ * d := by
        dsimp [N]
        field_simp [hd_pos.ne']
        ring
      have hδd : 0 ≤ δ * d := by positivity
      linarith
    have hp1_mul_δ : 1 ≤ δ * ((p : ℝ) + 1) := by
      have hN_ge_two_div : 2 / δ ≤ N := (le_max_right _ _).trans hN_ge_max
      have h2_le_δN : 2 ≤ N * δ := (div_le_iff₀ hδ_pos).mp hN_ge_two_div
      have h1ml : 1 / 2 ≤ 1 - δ := by linarith
      have hN_nonneg : 0 ≤ N := le_trans (by positivity) hN_ge_two_div
      have hmul : δ * ((1 - δ) * N) ≤ δ * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hp_lo hδ_pos.le
      have hhalf : 1 ≤ δ * ((1 - δ) * N) := by
        have hstep : (1 / 2) * (N * δ) ≤ (1 - δ) * (N * δ) :=
          mul_le_mul_of_nonneg_right h1ml (by positivity)
        nlinarith
      have hδ_nonneg : 0 ≤ δ := hδ_pos.le
      linarith
    have hpoly_p : (1 - δ) * ((p : ℝ) + 1) ^ 3 ≤ ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) := by
      have hsq : (1 - δ) * ((p : ℝ) + 1) ^ 2 ≤ (p : ℝ) ^ 2 + (p : ℝ) + 1 := by
        have hdiff : ((p : ℝ) ^ 2 + (p : ℝ) + 1) - (1 - δ) * ((p : ℝ) + 1) ^ 2 =
            ((p : ℝ) + 1) * (δ * ((p : ℝ) + 1) - 1) + 1 := by ring
        have hp1_nonneg : 0 ≤ (p : ℝ) + 1 := by positivity
        nlinarith
      have hp1_nonneg : 0 ≤ (p : ℝ) + 1 := by positivity
      calc
        (1 - δ) * ((p : ℝ) + 1) ^ 3
          = ((p : ℝ) + 1) * ((1 - δ) * ((p : ℝ) + 1) ^ 2) := by ring
        _ ≤ ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsq hp1_nonneg
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨⟨_, hmaxG⟩, hedgeG, hdiamG⟩ := polarityProductZMod_properties p H hreg hdiam
    have hG_le : (polarityProductGraph (ZMod p) H).edgeSet.ncard + 1 ≤
        SimpleGraph.edgeDegDiamNum 3 (H.maxDegree * (p + 1)) :=
      SimpleGraph.ncard_edgeSet_add_one_le_edgeDegDiamNum_of_ediam_le
        (polarityProductGraph (ZMod p) H) (by decide : 1 ≤ 3) hmaxG.le hdiamG
    have hmono : SimpleGraph.edgeDegDiamNum 3 (H.maxDegree * (p + 1)) ≤
        SimpleGraph.edgeDegDiamNum 3 Δ :=
      SimpleGraph.edgeDegDiamNum_mono_right hdp_le
    have hncard_eq : (polarityProductGraph (ZMod p) H).edgeSet.ncard =
        H.edgeFinset.card * (p + 1) * (p ^ 2 + p + 1) := by
      rw [← (polarityProductGraph (ZMod p) H).coe_edgeFinset, Set.ncard_coe_finset, hedgeG]
    have hed_lt : (H.edgeFinset.card : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) <
        (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) := by
      have hnat : H.edgeFinset.card * (p + 1) * (p ^ 2 + p + 1) + 1 ≤
          SimpleGraph.edgeDegDiamNum 3 Δ := by
        rw [← hncard_eq]
        exact hG_le.trans hmono
      have hcast : (H.edgeFinset.card : ℝ) * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1) + 1 ≤
          (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) := by
        exact_mod_cast hnat
      linarith
    have h1mδ_nonneg : 0 ≤ 1 - δ := by linarith
    have hcube_ratio : (1 - δ) ^ 3 ≤ (d * ((p : ℝ) + 1)) ^ 3 / (Δ : ℝ) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hΔ_pos 3), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hdp_ge_real 3
    have hfourth : (1 - δ) ^ 4 * R <
        (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3 := by
      have hstep1 : (H.edgeFinset.card : ℝ) * ((1 - δ) * ((p : ℝ) + 1) ^ 3) ≤
          (H.edgeFinset.card : ℝ) * (((p : ℝ) + 1) * ((p : ℝ) ^ 2 + (p : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hpoly_p hE_pos.le
      have hstep2 : (H.edgeFinset.card : ℝ) * (1 - δ) * ((p : ℝ) + 1) ^ 3 <
          (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) := by
        linarith
      have hdiv : ((H.edgeFinset.card : ℝ) * (1 - δ) * ((p : ℝ) + 1) ^ 3) / (Δ : ℝ) ^ 3 <
          (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3 :=
        div_lt_div_of_pos_right hstep2 (pow_pos hΔ_pos 3)
      have hident : ((H.edgeFinset.card : ℝ) * (1 - δ) * ((p : ℝ) + 1) ^ 3) / (Δ : ℝ) ^ 3 =
          R * (1 - δ) * ((d * ((p : ℝ) + 1)) ^ 3 / (Δ : ℝ) ^ 3) := by
        dsimp [R]
        field_simp [hd_pos.ne', hΔ_pos.ne']
      have hle_prod : (1 - δ) ^ 4 * R ≤
          R * (1 - δ) * ((d * ((p : ℝ) + 1)) ^ 3 / (Δ : ℝ) ^ 3) := by
        have hpow4 : (1 - δ) ^ 4 * R = (R * (1 - δ)) * (1 - δ) ^ 3 := by ring
        rw [hpow4]
        exact mul_le_mul_of_nonneg_left hcube_ratio (by positivity)
      exact hle_prod.trans_lt (hident ▸ hdiv)
    have hc_lt_fourth : c < (1 - δ) ^ 4 * R := by
      have hbern : 1 - 4 * δ ≤ (1 - δ) ^ 4 := by
        have hsq : (1 - δ) ^ 4 - (1 - 4 * δ) = δ ^ 2 * ((δ - 2) ^ 2 + 2) := by ring
        nlinarith [sq_nonneg δ, sq_nonneg (δ - 2)]
      have h4δR : 4 * δ * R ≤ (R - c) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hδ_le_gap (by positivity : 0 ≤ 8 * R)
        have hcancel : (R - c) / (8 * R) * (8 * R) = R - c :=
          div_mul_cancel₀ (R - c) (by positivity)
        linarith
      have hlin : c < (1 - 4 * δ) * R := by linarith
      exact hlin.trans_le (mul_le_mul_of_nonneg_right hbern hR_pos.le)
    exact hc_lt_fourth.trans hfourth

/-- Guarded asymptotic cubic lower bound (`1 ≤ Δ(H)`): for any `Δ(H)`-regular finite graph `H` of
positive maximum degree with `ediam(L(H)) ≤ 3`,
`liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ |E(H)| / Δ(H)^3`. -/
theorem liminf_edgeDegDiamNum_three_div_cube_ge_of_pos_maxDegree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree H.maxDegree) (hdiam : H.lineGraph.ediam ≤ 3)
    (hΔH : 1 ≤ H.maxDegree) :
    (H.edgeFinset.card : ℝ) / (H.maxDegree : ℝ) ^ 3 ≤
      Filter.liminf (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3)
        Filter.atTop := by
  rw [Filter.le_liminf_iff isCoboundedUnder_ge_edgeDegDiamNum_three_div_cube
    isBoundedUnder_ge_edgeDegDiamNum_three_div_cube]
  intro y hy
  exact eventually_lt_edgeDegDiamNum_three_div_cube_of_lt H hreg hdiam hΔH hy

/-- General asymptotic cubic lower bound: for any `Δ(H)`-regular finite graph `H` with
`ediam(L(H)) ≤ 3`, `liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ |E(H)| / Δ(H)^3` (when `Δ(H) = 0`, `H` is
edgeless and `0 ≤ liminf`; for the nonzero-denominator statement see
`liminf_edgeDegDiamNum_three_div_cube_ge_of_pos_maxDegree`). -/
theorem liminf_edgeDegDiamNum_three_div_cube_ge_of_isRegular {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hreg : H.IsRegularOfDegree H.maxDegree) (hdiam : H.lineGraph.ediam ≤ 3) :
    (H.edgeFinset.card : ℝ) / (H.maxDegree : ℝ) ^ 3 ≤
      Filter.liminf (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3)
        Filter.atTop := by
  by_cases hΔH : 1 ≤ H.maxDegree
  · exact liminf_edgeDegDiamNum_three_div_cube_ge_of_pos_maxDegree H hreg hdiam hΔH
  · have hzero : H.maxDegree = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_pow three_ne_zero, div_zero]
    rw [Filter.le_liminf_iff isCoboundedUnder_ge_edgeDegDiamNum_three_div_cube
      isBoundedUnder_ge_edgeDegDiamNum_three_div_cube]
    intro y hy
    exact (Filter.eventually_ge_atTop 1).mono fun _ hΔ ↦
      hy.trans (edgeDegDiamNum_three_div_cube_pos hΔ)

/-! ### Specializations to `O_4` and `W` and Disproof of the Cubic Conjectures -/

/-- Specialization of the polarity-product asymptotic bound to the Odd graph `O_4` (`4`-regular,
`70` edges, `70 / 4^3 = 35 / 32`):
`liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ 35 / 32`. -/
theorem thirtyFive_div_thirtyTwo_le_liminf_edgeDegDiamNum_three :
    (35 / 32 : ℝ) ≤
      Filter.liminf (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3)
        Filter.atTop := by
  have hreg : oddGraphFour.IsRegularOfDegree oddGraphFour.maxDegree := by
    rw [maxDegree_oddGraphFour]
    exact isRegularOfDegree_oddGraphFour
  have hΔH : 1 ≤ oddGraphFour.maxDegree := by
    rw [maxDegree_oddGraphFour]
    decide
  have h := liminf_edgeDegDiamNum_three_div_cube_ge_of_pos_maxDegree oddGraphFour hreg
    ediam_lineGraph_oddGraphFour_le_three hΔH
  rw [card_edgeFinset_oddGraphFour, maxDegree_oddGraphFour] at h
  norm_num at h
  exact h

/-- Specialization of the polarity-product asymptotic bound to the Truncated Witt graph `W`
(`15`-regular, `3795` edges, `3795 / 15^3 = 253 / 225`), improving upon `35 / 32`:
`liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ 253 / 225`. -/
theorem liminf_edgeDegDiamNum_three_div_cube_ge :
    (253 / 225 : ℝ) ≤
      Filter.liminf (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3)
        Filter.atTop := by
  have hreg : truncatedWittGraph.IsRegularOfDegree truncatedWittGraph.maxDegree := by
    rw [maxDegree_truncatedWittGraph]
    exact isRegularOfDegree_truncatedWittGraph
  have hΔH : 1 ≤ truncatedWittGraph.maxDegree := by
    rw [maxDegree_truncatedWittGraph]
    decide
  have h := liminf_edgeDegDiamNum_three_div_cube_ge_of_pos_maxDegree truncatedWittGraph hreg
    ediam_lineGraph_truncatedWittGraph_le_three hΔH
  rw [card_edgeFinset_truncatedWittGraph, maxDegree_truncatedWittGraph] at h
  norm_num at h
  exact h

/-- Comparison of the two polarity-product base ratios: `35 / 32 < 253 / 225`. -/
theorem thirtyFive_div_thirtyTwo_lt_twoHundredFiftyThree_div_twoHundredTwentyFive :
    (35 / 32 : ℝ) < 253 / 225 := by
  norm_num

/-- Equivalence between the limit-inferior bound `liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ 253 / 225` and the
eventual strict lower bound `h_3(Δ) > (1 + ε) Δ^3` for every `0 < ε < 28 / 225`. -/
theorem liminf_edgeDegDiamNum_three_div_cube_ge_iff :
    (253 / 225 : ℝ) ≤
        Filter.liminf (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3)
          Filter.atTop ↔
      ∀ ε : ℝ, 0 < ε → ε < 28 / 225 →
        ∀ᶠ Δ : ℕ in Filter.atTop, (1 + ε) * (Δ : ℝ) ^ 3 < (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) := by
  rw [Filter.le_liminf_iff isCoboundedUnder_ge_edgeDegDiamNum_three_div_cube
    isBoundedUnder_ge_edgeDegDiamNum_three_div_cube]
  constructor
  · intro hlim ε _ hε
    have hlt : 1 + ε < (253 / 225 : ℝ) := by linarith
    filter_upwards [hlim (1 + ε) hlt, Filter.eventually_ge_atTop 1] with Δ hΔ hΔ1
    have hcube_pos : 0 < (Δ : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
      positivity
    exact (lt_div_iff₀ hcube_pos).mp hΔ
  · intro hev y hy
    set ε : ℝ := max (1 / 10) (y - 1)
    have hε0 : 0 < ε := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hε_lt : ε < 28 / 225 := max_lt (by norm_num) (by linarith)
    have hy_le : y ≤ 1 + ε := by
      have h1 : y - 1 ≤ ε := le_max_right _ _
      linarith
    filter_upwards [hev ε hε0 hε_lt, Filter.eventually_ge_atTop 1] with Δ hΔ hΔ1
    have hcube_pos : 0 < (Δ : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
      positivity
    exact hy_le.trans_lt ((lt_div_iff₀ hcube_pos).mpr hΔ)

/-- For every `ε < 28 / 225` and all sufficiently large `Δ`, `h_3(Δ) > (1 + ε) Δ^3`. -/
theorem eventually_gt_one_add_mul_cube_of_lt {ε : ℝ} (hε : ε < 28 / 225) :
    ∀ᶠ Δ : ℕ in Filter.atTop, (1 + ε) * (Δ : ℝ) ^ 3 < (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) := by
  set ε' : ℝ := max (1 / 10) ε
  have hε'0 : 0 < ε' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hε'_lt : ε' < 28 / 225 := max_lt (by norm_num) hε
  have hev := liminf_edgeDegDiamNum_three_div_cube_ge_iff.mp
    liminf_edgeDegDiamNum_three_div_cube_ge ε' hε'0 hε'_lt
  filter_upwards [hev] with Δ hΔ
  have hle : (1 + ε) * (Δ : ℝ) ^ 3 ≤ (1 + ε') * (Δ : ℝ) ^ 3 := by
    have h1 : ε ≤ ε' := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact hle.trans_lt hΔ

/-- Open-interval form: for every `ε ∈ (0, 28 / 225)` and all sufficiently large `Δ`,
`h_3(Δ) > (1 + ε) Δ^3`. -/
theorem eventually_gt_one_add_mul_cube_of_mem_Ioo {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (28 / 225)) :
    ∀ᶠ Δ : ℕ in Filter.atTop, (1 + ε) * (Δ : ℝ) ^ 3 < (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) :=
  eventually_gt_one_add_mul_cube_of_lt hε.2

/-- Combined asymptotic counterexample theorem for `h_3(Δ)`:
`liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ 253 / 225`, and for every `0 < ε < 28 / 225` and all sufficiently
large `Δ`, `h_3(Δ) > (1 + ε) Δ^3`. -/
theorem infinite_counterexample_power_three :
    ((253 / 225 : ℝ) ≤
        Filter.liminf (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3)
          Filter.atTop) ∧
      (∀ ε : ℝ, 0 < ε → ε < 28 / 225 →
        ∀ᶠ Δ : ℕ in Filter.atTop, (1 + ε) * (Δ : ℝ) ^ 3 < (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ)) :=
  ⟨liminf_edgeDegDiamNum_three_div_cube_ge,
    liminf_edgeDegDiamNum_three_div_cube_ge_iff.mp liminf_edgeDegDiamNum_three_div_cube_ge⟩

/-- Disproof of `SimpleGraph.EdgeDegDiamAsymptoticConjecture`, witnessed at `t = 3` and
`ε = 1 / 10 < 28 / 225`. -/
theorem not_edgeDegDiamAsymptoticConjecture :
    ¬ SimpleGraph.EdgeDegDiamAsymptoticConjecture := by
  rw [SimpleGraph.edgeDegDiamAsymptoticConjecture_iff]
  intro hconj
  have hupper := hconj 3 le_rfl (1 / 10) (by norm_num)
  have hlower := eventually_gt_one_add_mul_cube_of_lt (ε := 1 / 10) (by norm_num)
  obtain ⟨Δ, hle, hgt⟩ := (hupper.and hlower).exists
  exact hgt.not_ge hle

/-- Real-valued eventual disproof of the cubic bound `h_3(Δ) ≤ Δ^3 - Δ^2 + Δ + 2` for all
sufficiently large `Δ`. -/
theorem eventually_edgeDegDiamNum_three_gt_cubic_bound_real :
    ∀ᶠ Δ : ℕ in Filter.atTop,
      (Δ : ℝ) ^ 3 - (Δ : ℝ) ^ 2 + (Δ : ℝ) + 2 < (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) := by
  filter_upwards [eventually_gt_one_add_mul_cube_of_lt (ε := 1 / 10) (by norm_num),
    Filter.eventually_ge_atTop 4] with Δ hΔ hΔ4
  have hΔR : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ4
  have hpoly : (Δ : ℝ) ^ 3 - (Δ : ℝ) ^ 2 + (Δ : ℝ) + 2 ≤ (1 + 1 / 10 : ℝ) * (Δ : ℝ) ^ 3 := by
    have hdiff : (1 + 1 / 10 : ℝ) * (Δ : ℝ) ^ 3 - ((Δ : ℝ) ^ 3 - (Δ : ℝ) ^ 2 + (Δ : ℝ) + 2) =
        ((Δ : ℝ) - 4) * ((1 / 10 : ℝ) * (Δ : ℝ) ^ 2 + (7 / 5 : ℝ) * (Δ : ℝ) + 23 / 5) +
          82 / 5 := by ring
    nlinarith
  exact hpoly.trans_lt hΔ

/-- Natural-number eventual disproof of `h_3(Δ) ≤ Δ^3 - Δ^2 + Δ + 2`: for all sufficiently large
`Δ`, `Δ^3 - Δ^2 + Δ + 2 < h_3(Δ)`. -/
theorem eventually_edgeDegDiamNum_three_gt_cubic_bound :
    ∀ᶠ Δ : ℕ in Filter.atTop,
      Δ ^ 3 - Δ ^ 2 + Δ + 2 < SimpleGraph.edgeDegDiamNum 3 Δ := by
  filter_upwards [eventually_edgeDegDiamNum_three_gt_cubic_bound_real,
    Filter.eventually_ge_atTop 1] with Δ hΔ hΔ1
  have hle : Δ ^ 2 ≤ Δ ^ 3 := by
    calc
      Δ ^ 2 = Δ ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ Δ ^ 2 * Δ := Nat.mul_le_mul_left _ hΔ1
      _ = Δ ^ 3 := (pow_succ Δ 2).symm
  have hcast : ((Δ ^ 3 - Δ ^ 2 + Δ + 2 : ℕ) : ℝ) =
      (Δ : ℝ) ^ 3 - (Δ : ℝ) ^ 2 + (Δ : ℝ) + 2 := by
    push_cast [hle]
    ring
  rw [← hcast] at hΔ
  exact_mod_cast hΔ

/-! ### Open Asymptotic Upper-Bound Problem for `h_3(Δ)` -/

/-- The open problem asking whether `h_3(Δ) ≤ (253 / 225) Δ^3` holds for all sufficiently large
maximum degrees `Δ`. -/
def EdgeDegDiamThreeUpperProblem : Prop :=
  ∀ᶠ Δ : ℕ in Filter.atTop,
    (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) ≤ (253 / 225 : ℝ) * (Δ : ℝ) ^ 3

/-- Definitional expansion of `EdgeDegDiamThreeUpperProblem`. -/
theorem edgeDegDiamThreeUpperProblem_def :
    EdgeDegDiamThreeUpperProblem =
      (∀ᶠ Δ : ℕ in Filter.atTop,
        (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) ≤ (253 / 225 : ℝ) * (Δ : ℝ) ^ 3) := by
  unfold EdgeDegDiamThreeUpperProblem
  rfl

/-- Simp characterization of `EdgeDegDiamThreeUpperProblem`. -/
@[simp, grind =]
theorem edgeDegDiamThreeUpperProblem_iff :
    EdgeDegDiamThreeUpperProblem ↔
      ∀ᶠ Δ : ℕ in Filter.atTop,
        (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) ≤ (253 / 225 : ℝ) * (Δ : ℝ) ^ 3 := by
  rw [edgeDegDiamThreeUpperProblem_def]

/-- Explicit threshold characterization of `EdgeDegDiamThreeUpperProblem`. -/
theorem edgeDegDiamThreeUpperProblem_iff_exists :
    EdgeDegDiamThreeUpperProblem ↔
      ∃ Δ₀ : ℕ, ∀ Δ : ℕ, Δ₀ ≤ Δ →
        (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) ≤ (253 / 225 : ℝ) * (Δ : ℝ) ^ 3 := by
  rw [edgeDegDiamThreeUpperProblem_iff, Filter.eventually_atTop]

/-- Conditional exact asymptotic limit: if `EdgeDegDiamThreeUpperProblem` holds, then combining it
with `liminf_{Δ → ∞} h_3(Δ) / Δ^3 ≥ 253 / 225` implies `h_3(Δ) / Δ^3 → 253 / 225` as `Δ → ∞`. -/
theorem tendsto_edgeDegDiamNum_three_div_cube_of_upperProblem
    (h : EdgeDegDiamThreeUpperProblem) :
    Filter.Tendsto (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3)
      Filter.atTop (nhds (253 / 225)) := by
  rw [edgeDegDiamThreeUpperProblem_iff] at h
  have hdiv : ∀ᶠ Δ : ℕ in Filter.atTop,
      (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3 ≤ 253 / 225 := by
    filter_upwards [h, Filter.eventually_ge_atTop 1] with Δ hΔ hΔ1
    have hcube_pos : 0 < (Δ : ℝ) ^ 3 := by
      have h1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
      positivity
    exact (div_le_iff₀ hcube_pos).mpr hΔ
  have hsup : Filter.limsup (fun Δ : ℕ ↦ (SimpleGraph.edgeDegDiamNum 3 Δ : ℝ) / (Δ : ℝ) ^ 3)
      Filter.atTop ≤ 253 / 225 :=
    Filter.limsup_le_of_le isCoboundedUnder_le_edgeDegDiamNum_three_div_cube hdiv
  exact tendsto_of_le_liminf_of_limsup_le liminf_edgeDegDiamNum_three_div_cube_ge hsup
    isBoundedUnder_le_edgeDegDiamNum_three_div_cube isBoundedUnder_ge_edgeDegDiamNum_three_div_cube

end Papers.arxiv_2607_02698
