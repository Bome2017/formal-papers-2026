module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Huang, Licheng Zhang, "On the
   maximum number of edges of k-cacti", arXiv:2606.06298, https://arxiv.org/abs/2606.06298.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06298.Defs
public import Papers.arxiv_2606_06298.CyclesAndCalculus
public import Papers.arxiv_2606_06298.MinorClosed
public import PaperLib.Combinatorics.ExtremalGraphTheory.KostochkaThomason
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Excluded Complete Minors, Edge-Density Upper Bounds, and Windmill Lower Bounds

This module formalizes the excluded-minor edge-density upper bounds and the windmill lower-bound
construction for finite $k$-cacti from Sections 1, 3.2, and 4 of Yuanqiu Huang and Licheng Zhang,
*On the maximum number of edges of $k$-cacti* (`arXiv:2606.06298v2`).

## Main declarations

- `Papers.arxiv_2606_06298.exists_kostochka_thomason_const`: existence of an absolute constant
  $c > 0$ forcing $K_r$ minors above $c \, r \sqrt{\log r} \, n$ edges.
- `Papers.arxiv_2606_06298.exists_edge_floor_exp_factorial_le_edgeCycleCount` and
  `Papers.arxiv_2606_06298.counterexample_lem_minor_cycle_r_two`: lifting of the $K_r$ edge-cycle
  count ($r \ge 3$) across graph minors, paired with the concrete $r = 2$ counterexample on $K_2$.
- `Papers.arxiv_2606_06298.not_hasCliqueMinor_of_isKCactus`,
  `Papers.arxiv_2606_06298.not_hasCliqueMinor_minorThreshold`,
  `Papers.arxiv_2606_06298.card_edgeFinset_le_kostochkaThomasonConst_mul_minorThreshold`, and
  `Papers.arxiv_2606_06298.exists_const_card_edgeFinset_le_minorThreshold`: exclusion of
  $K_{R(k)}$ minors and the resulting $c \, R(k)\sqrt{\log R(k)} \, n$ edge bound.
- `Papers.arxiv_2606_06298.exists_minorThreshold_mul_sqrt_log_le_two`,
  `Papers.arxiv_2606_06298.minorThreshold_mul_sqrt_log_isBigO`,
  `Papers.arxiv_2606_06298.exists_const_card_edgeFinset_le_log_div_sqrt_log_log`,
  `Papers.arxiv_2606_06298.card_edgeFinset_isBigO_of_isKCactus`, and
  `Papers.arxiv_2606_06298.exists_card_edgeFinset_le_two_mul_kostochkaThomasonConst`:
  asymptotic and explicit $O((\log k / \sqrt{\log \log k}) \, n)$ upper bounds.
- `Papers.arxiv_2606_06298.windmillGraph`,
  `Papers.arxiv_2606_06298.card_edgeFinset_windmillGraph`,
  `Papers.arxiv_2606_06298.infinitely_many_exists_isKCactus_card_edges_eq`,
  `Papers.arxiv_2606_06298.infinitely_many_isKCactus_card_edges_ge_one_sixteenth`, and
  `Papers.arxiv_2606_06298.exists_const_infinitely_many_isKCactus_card_edges_ge`: coalesced-$K_r$
  lower-bound construction achieving $\Omega((\log k / \log \log k) \, n)$ edges for infinitely
  many vertex counts $n$.

## Source correspondence

Corresponds to Sections 1, 3.2, and 4 of `The_density_of_k-cacti_hz.tex` (`arXiv:2606.06298v2`):
- Lemma 1.4 (`The_density_of_k-cacti_hz.tex:319-323`): `exists_kostochka_thomason_const`.
- Lemma 3.3 (`The_density_of_k-cacti_hz.tex:875-881`) and Lemma 3.4
  (`The_density_of_k-cacti_hz.tex:895-901`):
  `exists_edge_floor_exp_factorial_le_edgeCycleCount`, `not_hasCliqueMinor_of_isKCactus`.
- Theorem 1.1 (`The_density_of_k-cacti_hz.tex:144-154`): `not_hasCliqueMinor_minorThreshold`,
  `card_edgeFinset_le_kostochkaThomasonConst_mul_minorThreshold`,
  `exists_const_card_edgeFinset_le_minorThreshold`.
- Corollary 1.2 (`The_density_of_k-cacti_hz.tex:162-168`):
  `exists_minorThreshold_mul_sqrt_log_le_two`, `minorThreshold_mul_sqrt_log_isBigO`,
  `exists_const_card_edgeFinset_le_log_div_sqrt_log_log`, `card_edgeFinset_isBigO_of_isKCactus`,
  `exists_card_edgeFinset_le_two_mul_kostochkaThomasonConst`.
- Lemma 4.1 (`The_density_of_k-cacti_hz.tex:1131-1140`) and Proposition 4.2
  (`The_density_of_k-cacti_hz.tex:1171-1181`): `windmillGraph`, `card_edgeFinset_windmillGraph`,
  `isKCactus_windmillGraph`, `infinitely_many_exists_isKCactus_card_edges_eq`,
  `infinitely_many_isKCactus_card_edges_ge_one_sixteenth`,
  `exists_const_infinitely_many_isKCactus_card_edges_ge`.

## Formalization Notes

In `The_density_of_k-cacti_hz.tex` (`arXiv:2606.06298v2`), Lemma 3.3 (`:875-881`) and Lemma 3.4
(`:895-901`) omit the hypothesis $r \ge 3$ (carried from Lemma 1.5 at `:338-343`); at $r = 2$ and
$k = 0$, $G = K_2$ is a $0$-cactus containing $K_2$ as a minor while
$\lfloor e(2 - 2)!\rfloor - 1 = 1 > 0$ (`counterexample_lem_minor_cycle_r_two`). Both lemmas are
formalized with `3 ≤ r`; see `README.md#formalization-notes`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

universe u

namespace Papers.arxiv_2606_06298

open SimpleGraph

/-! ### Excluded Complete Minors and $c \, R(k)\sqrt{\log R(k)} \, n$ Upper Bounds -/

/-- Existence of an absolute constant $c > 0$ such that every $n$-vertex simple graph with more
than $c \, r \sqrt{\log r} \, n$ edges contains $K_r$ as a minor. -/
theorem exists_kostochka_thomason_const :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (r : ℕ),
      c * (r : ℝ) * Real.sqrt (Real.log r) * Fintype.card V < G.edgeFinset.card →
        G.HasCliqueMinor r :=
  SimpleGraph.kostochka_thomason_all

/-- If a finite graph $G$ contains $K_r$ ($3 \le r$) as a minor, then some edge of $G$ lies on at
least $\lfloor e(r - 2)!\rfloor - 1$ simple cycles. -/
theorem exists_edge_floor_exp_factorial_le_edgeCycleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r) (hKr : G.HasCliqueMinor r) :
    ∃ e ∈ G.edgeSet,
      ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1 ≤ (edgeCycleCount G e : ℤ) := by
  let u : Fin r := ⟨0, by omega⟩
  let v : Fin r := ⟨1, by omega⟩
  have huv : u ≠ v := by simp [u, v]
  have hh : s(u, v) ∈ (completeGraph (Fin r)).edgeSet := by
    rw [mem_edgeSet]
    exact huv
  have hminor : SimpleGraph.IsMinor (completeGraph (Fin r)) G :=
    (hasCliqueMinor_iff G r).mp hKr
  obtain ⟨e, he, hle⟩ := exists_edge_edgeCycleCount_le_of_isMinor hminor hh
  refine ⟨e, he, ?_⟩
  have hKr_eq := edgeCycleCount_completeGraph hr huv
  have hle_z : (edgeCycleCount (⊤ : SimpleGraph (Fin r)) s(u, v) : ℤ) ≤
      (edgeCycleCount G e : ℤ) := by
    exact_mod_cast hle
  linarith

/-- At $r = 2$ and $k = 0$, the graph $K_2$ contains $K_2$ as a minor, is a $0$-cactus, and
satisfies $\lfloor e(2 - 2)!\rfloor - 1 = 1 > 0$, yet every edge of $K_2$ lies in $0$ cycles; thus
$3 \le r$ is essential when lifting cycle counts from $K_r$ minors. -/
theorem counterexample_lem_minor_cycle_r_two :
    (⊤ : SimpleGraph (Fin 2)).HasCliqueMinor 2 ∧
      IsKCactus (⊤ : SimpleGraph (Fin 2)) 0 ∧
      (0 : ℤ) < ⌊Real.exp 1 * ((2 - 2).factorial : ℝ)⌋ - 1 ∧
      ¬ ∃ e ∈ (⊤ : SimpleGraph (Fin 2)).edgeSet,
        ⌊Real.exp 1 * ((2 - 2).factorial : ℝ)⌋ - 1 ≤
          (edgeCycleCount (⊤ : SimpleGraph (Fin 2)) e : ℤ) := by
  have hKr : (⊤ : SimpleGraph (Fin 2)).HasCliqueMinor 2 :=
    SimpleGraph.hasCliqueMinor_completeGraph 2
  have hAcyc : (⊤ : SimpleGraph (Fin 2)).IsAcyclic := by
    intro u c hc
    have h3 : 3 ≤ (SimpleCycle.ofWalk c hc).length := by
      rw [SimpleCycle.length_ofWalk]
      exact hc.three_le_length
    have hle2 : (SimpleCycle.ofWalk c hc).length ≤ 2 := by
      simpa using (SimpleCycle.ofWalk c hc).length_le_card
    omega
  have hKCac : IsKCactus (⊤ : SimpleGraph (Fin 2)) 0 :=
    (isKCactus_zero_iff_isAcyclic _).mpr hAcyc
  have hpos_fl : (0 : ℤ) < ⌊Real.exp 1 * ((2 - 2).factorial : ℝ)⌋ - 1 := by
    have hfl : (2 : ℤ) ≤ ⌊Real.exp 1 * (((2 - 2).factorial : ℕ) : ℝ)⌋ := by
      apply Int.le_floor.mpr
      have := Real.exp_one_gt_d9
      norm_num
      linarith
    omega
  refine ⟨hKr, hKCac, hpos_fl, ?_⟩
  rintro ⟨e, he, hle⟩
  rw [isKCactus_iff] at hKCac
  have he0 : edgeCycleCount (⊤ : SimpleGraph (Fin 2)) e ≤ 0 := hKCac e he
  have he_zero : (edgeCycleCount (⊤ : SimpleGraph (Fin 2)) e : ℤ) = 0 := by omega
  omega

/-- If $G$ is a finite $k$-cactus, $3 \le r$, and $k < \lfloor e(r - 2)!\rfloor - 1$, then $G$
contains no $K_r$ minor. -/
theorem not_hasCliqueMinor_of_isKCactus {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k r : ℕ} (hr : 3 ≤ r) (hG : IsKCactus G k)
    (hk : (k : ℤ) < ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1) :
    ¬ G.HasCliqueMinor r := by
  intro hKr
  obtain ⟨e, he, hle⟩ := exists_edge_floor_exp_factorial_le_edgeCycleCount hr hKr
  rw [isKCactus_iff] at hG
  have he_le : edgeCycleCount G e ≤ k := hG e he
  have he_le_z : (edgeCycleCount G e : ℤ) ≤ (k : ℤ) := by exact_mod_cast he_le
  omega

/-- Every finite $k$-cactus excludes $K_{R(k)}$ as a minor. -/
theorem not_hasCliqueMinor_minorThreshold {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hG : IsKCactus G k) :
    ¬ G.HasCliqueMinor (minorThreshold k) :=
  not_hasCliqueMinor_of_isKCactus (three_le_minorThreshold k) hG
    (lt_floor_exp_mul_factorial_sub_one k)

private lemma card_edgeFinset_le_minorThreshold_of_kt_const {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hG : IsKCactus G k) {c : ℝ}
    (hc : ∀ (H : SimpleGraph V) [Fintype H.edgeSet] (r : ℕ), 3 ≤ r →
      c * (r : ℝ) * Real.sqrt (Real.log r) * Fintype.card V < H.edgeFinset.card →
        H.HasCliqueMinor r) :
    ¬ G.HasCliqueMinor (minorThreshold k) ∧
      (G.edgeFinset.card : ℝ) ≤
        c * (minorThreshold k : ℝ) * Real.sqrt (Real.log (minorThreshold k)) * Fintype.card V := by
  have hno := not_hasCliqueMinor_minorThreshold hG
  refine ⟨hno, ?_⟩
  by_contra hgt
  push Not at hgt
  exact hno (hc G (minorThreshold k) (three_le_minorThreshold k) hgt)

/-- Explicit excluded-minor edge bound with `SimpleGraph.kostochkaThomasonConst`: every finite
$n$-vertex $k$-cactus $G$ excludes $K_{R(k)}$ as a minor and satisfies
$|E(G)| \le c \, R(k)\sqrt{\log R(k)} \, n$ with $c = \mathrm{kostochkaThomasonConst}$. -/
theorem card_edgeFinset_le_kostochkaThomasonConst_mul_minorThreshold {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hG : IsKCactus G k) :
    ¬ G.HasCliqueMinor (minorThreshold k) ∧
      (G.edgeFinset.card : ℝ) ≤
        SimpleGraph.kostochkaThomasonConst * (minorThreshold k : ℝ) *
          Real.sqrt (Real.log (minorThreshold k)) * Fintype.card V :=
  card_edgeFinset_le_minorThreshold_of_kt_const hG fun H _ r hr hE ↦
    SimpleGraph.exists_hasCliqueMinor_of_card_edgeFinset_gt H r hr
      (by rwa [SimpleGraph.kostochkaThomasonConst_def] at hE)

/-- Unconditional excluded-minor edge bound: there exists an absolute constant $c > 0$ such that
every $n$-vertex graph with more than $c \, r\sqrt{\log r} \, n$ edges has a $K_r$ minor, and
every $n$-vertex $k$-cactus $G$ excludes $K_{R(k)}$ as a minor and satisfies
$|E(G)| \le c \, R(k)\sqrt{\log R(k)} \, n$. -/
theorem exists_const_card_edgeFinset_le_minorThreshold :
    ∃ c : ℝ, 0 < c ∧
      (∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (r : ℕ),
        c * (r : ℝ) * Real.sqrt (Real.log r) * Fintype.card V < G.edgeFinset.card →
          G.HasCliqueMinor r) ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ),
        IsKCactus G k →
          ¬ G.HasCliqueMinor (minorThreshold k) ∧
            (G.edgeFinset.card : ℝ) ≤
              c * (minorThreshold k : ℝ) * Real.sqrt (Real.log (minorThreshold k)) *
                Fintype.card V := by
  obtain ⟨c, hc_pos, hc⟩ := exists_kostochka_thomason_const.{u}
  refine ⟨c, hc_pos, hc, fun {V} _ G _ k hG ↦ ?_⟩
  exact card_edgeFinset_le_minorThreshold_of_kt_const hG fun H _ r _ hE ↦ hc H r hE

/-! ### Sharp Asymptotic and Explicit Estimates on $R(k) \sqrt{\log R(k)}$ -/

private lemma minorThreshold_le_ceil_three_halves {k : ℕ}
    (hk : Nat.ceil (Real.exp (Real.exp 18)) ≤ k) :
    minorThreshold k ≤ Nat.ceil ((3 / 2 : ℝ) * Real.log k / Real.log (Real.log k)) + 2 := by
  let L : ℝ := Real.log k
  let LL : ℝ := Real.log L
  have hk_exp : Real.exp (Real.exp 18) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hexp18_le_L : Real.exp 18 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hk_exp
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := (Real.exp_pos 18).trans_le hexp18_le_L
  have h18_le_LL : 18 ≤ LL := by
    have h := Real.log_le_log (Real.exp_pos 18) hexp18_le_L
    rwa [Real.log_exp] at h
  have hLL_pos : 0 < LL := by linarith
  have hLL_lt_L : LL < L := by
    have := Real.log_le_sub_one_of_pos hL_pos
    linarith
  have h1_lt_quot : 1 < L / LL := (one_lt_div hLL_pos).mpr hLL_lt_L
  let m : ℕ := Nat.ceil ((3 / 2 : ℝ) * L / LL)
  have hquot_le_m : (3 / 2 : ℝ) * L / LL ≤ (m : ℝ) := Nat.le_ceil _
  have hquot_eq : (3 / 2 : ℝ) * (L / LL) = (3 / 2 : ℝ) * L / LL := by ring
  have h1_lt_m_real : (1 : ℝ) < (m : ℝ) := by linarith
  have hm_ge_1 : 1 ≤ m := by
    have : 1 < m := by exact_mod_cast h1_lt_m_real
    omega
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_m_ge : Real.log (3 / 2 : ℝ) + LL - Real.log LL ≤ Real.log m := by
    have h1 := Real.log_le_log (by positivity) hquot_le_m
    rwa [Real.log_div (by positivity) hLL_pos.ne',
         Real.log_mul (by norm_num) hL_pos.ne'] at h1
  have hlog_LL_lt : Real.log LL < LL / 4 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < LL / 8)
    rw [Real.log_div hLL_pos.ne' (by norm_num)] at h1
    have hlog8_lt_3 : Real.log 8 < 3 := by
      rw [← Real.log_exp 3]
      have hexp3 : (8 : ℝ) < Real.exp 3 := by
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
        have := Real.exp_one_gt_d9
        nlinarith
      exact Real.log_lt_log (by norm_num) hexp3
    linarith
  have hlog_m_sub_one : (11 / 16 : ℝ) * LL ≤ Real.log m - 1 := by linarith
  have hlog_fac_gt : L < Real.log (m.factorial : ℝ) := by
    have hob := log_factorial_ge hm_ge_1
    have hprod : ((3 / 2 : ℝ) * L / LL) * ((11 / 16 : ℝ) * LL) ≤
        (m : ℝ) * (Real.log m - 1) :=
      mul_le_mul hquot_le_m hlog_m_sub_one (by positivity) (by positivity)
    have hsimp : ((3 / 2 : ℝ) * L / LL) * ((11 / 16 : ℝ) * LL) = (33 / 32 : ℝ) * L := by
      field_simp [hLL_pos.ne']
      ring
    linarith
  have hk_lt_fac_real : (k : ℝ) < (m.factorial : ℝ) := by
    by_contra hle
    push Not at hle
    have hm_fac_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    exact absurd hlog_fac_gt (not_lt_of_ge (Real.log_le_log hm_fac_pos hle))
  have hk_lt_fac : k < m.factorial := by exact_mod_cast hk_lt_fac_real
  have hprod_floor : ((2 * m.factorial : ℤ) : ℝ) ≤ Real.exp 1 * (m.factorial : ℝ) := by
    have hexp_gt_2 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have hpos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    push_cast
    nlinarith
  have hfl : (2 * m.factorial : ℤ) ≤ ⌊Real.exp 1 * (m.factorial : ℝ)⌋ :=
    Int.le_floor.mpr hprod_floor
  apply minorThreshold_le_of_lt (r := m + 2) (by omega)
  simp only [Nat.add_sub_cancel]
  omega

/-- For all sufficiently large $k$,
$R(k) \sqrt{\log R(k)} \le 2 \, \frac{\log k}{\sqrt{\log \log k}}$. -/
theorem exists_minorThreshold_mul_sqrt_log_le_two :
    ∃ k₀ : ℕ, 16 ≤ k₀ ∧ ∀ ⦃k : ℕ⦄, k₀ ≤ k →
      (minorThreshold k : ℝ) * Real.sqrt (Real.log (minorThreshold k)) ≤
        2 * (Real.log k / Real.sqrt (Real.log (Real.log k))) := by
  let k₀ : ℕ := max 16 (Nat.ceil (Real.exp (Real.exp 18)))
  refine ⟨k₀, le_max_left _ _, fun {k} hk ↦ ?_⟩
  have hk_ceil : Nat.ceil (Real.exp (Real.exp 18)) ≤ k := (le_max_right 16 _).trans hk
  let L : ℝ := Real.log k
  let LL : ℝ := Real.log L
  have hk_exp : Real.exp (Real.exp 18) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk_ceil)
  have hexp18_le_L : Real.exp 18 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hk_exp
    rwa [Real.log_exp] at h
  have hL_pos : 0 < L := (Real.exp_pos 18).trans_le hexp18_le_L
  have h18_le_LL : 18 ≤ LL := by
    have h := Real.log_le_log (Real.exp_pos 18) hexp18_le_L
    rwa [Real.log_exp] at h
  have hLL_pos : 0 < LL := by linarith
  have hcub_le_L : LL ^ 3 / 6 ≤ L := by
    have hterm : LL ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
        ∑ j ∈ Finset.range 4, LL ^ j / (j.factorial : ℝ) :=
      Finset.single_le_sum (f := fun j : ℕ ↦ LL ^ j / (j.factorial : ℝ))
        (fun j _ ↦ by positivity) (by decide)
    have hsum : (∑ j ∈ Finset.range 4, LL ^ j / (j.factorial : ℝ)) ≤ Real.exp LL :=
      Real.sum_le_exp_of_nonneg hLL_pos.le 4
    have hexp_LL : Real.exp LL = L := Real.exp_log hL_pos
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    linarith
  have h48_le_quot : 48 ≤ L / LL := by
    rw [le_div_iff₀ hLL_pos]
    have hsq18 : 288 ≤ LL ^ 2 := by nlinarith
    have hcub48 : 48 * LL ≤ LL ^ 3 / 6 := by nlinarith
    linarith
  have hR_ge_3 : (3 : ℝ) ≤ (minorThreshold k : ℝ) := by
    exact_mod_cast three_le_minorThreshold k
  have hR_le_nat := minorThreshold_le_ceil_three_halves hk_ceil
  have hR_le_real : (minorThreshold k : ℝ) ≤
      (Nat.ceil ((3 / 2 : ℝ) * L / LL) : ℝ) + 2 := by
    exact_mod_cast hR_le_nat
  have hceil_lt : (Nat.ceil ((3 / 2 : ℝ) * L / LL) : ℝ) < (3 / 2 : ℝ) * L / LL + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hquot_eq : (3 / 2 : ℝ) * L / LL = (3 / 2 : ℝ) * (L / LL) := by ring
  have hR_le_quot : (minorThreshold k : ℝ) ≤ (25 / 16 : ℝ) * (L / LL) := by linarith
  have hR_le_2L : (minorThreshold k : ℝ) ≤ 2 * L := by
    have hquot_le_L : L / LL ≤ L := div_le_self hL_pos.le (by linarith)
    linarith
  have hlogR_le : Real.log (minorThreshold k) ≤ (5 / 4 : ℝ) ^ 2 * LL := by
    have h1 := Real.log_le_log (by positivity) hR_le_2L
    rw [Real.log_mul (by norm_num) hL_pos.ne'] at h1
    have hlog2_lt_1 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (by have := Real.exp_one_gt_d9; linarith)
    linarith
  have hsqrt_le : Real.sqrt (Real.log (minorThreshold k)) ≤ (5 / 4 : ℝ) * Real.sqrt LL := by
    have h1 := Real.sqrt_le_sqrt hlogR_le
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at h1
  have hmul_le : (minorThreshold k : ℝ) * Real.sqrt (Real.log (minorThreshold k)) ≤
      ((25 / 16 : ℝ) * (L / LL)) * ((5 / 4 : ℝ) * Real.sqrt LL) :=
    mul_le_mul hR_le_quot hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have hsqrt_pos : 0 < Real.sqrt LL := Real.sqrt_pos.mpr hLL_pos
  have hrewrite : ((25 / 16 : ℝ) * (L / LL)) * ((5 / 4 : ℝ) * Real.sqrt LL) =
      (125 / 64 : ℝ) * (L / Real.sqrt LL) := by
    have hsq : Real.sqrt LL * Real.sqrt LL = LL := Real.mul_self_sqrt hLL_pos.le
    field_simp [hLL_pos.ne', hsqrt_pos.ne']
    nlinarith
  have hpos_rhs : 0 ≤ L / Real.sqrt LL := by positivity
  linarith

/-- Asymptotic estimate $R(k)\sqrt{\log R(k)} = O(\log k / \sqrt{\log \log k})$ as
$k \to \infty$. -/
theorem minorThreshold_mul_sqrt_log_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ (minorThreshold k : ℝ) * Real.sqrt (Real.log (minorThreshold k)))
      (fun k : ℕ ↦ Real.log k / Real.sqrt (Real.log (Real.log k))) := by
  obtain ⟨k₀, hk₀16, hbound⟩ := exists_minorThreshold_mul_sqrt_log_le_two
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩⟩
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
  have h1_lt_L : 1 < Real.log k := by
    have hexp_lt : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h1 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    exact h1.trans_le (Real.log_le_log (by norm_num) hk3)
  have hLL_pos : 0 < Real.log (Real.log k) := Real.log_pos h1_lt_L
  have hR_nonneg : 0 ≤ (minorThreshold k : ℝ) * Real.sqrt (Real.log (minorThreshold k)) := by
    positivity
  have hrhs_nonneg : 0 ≤ Real.log k / Real.sqrt (Real.log (Real.log k)) := by positivity
  rw [Real.norm_of_nonneg hR_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact hbound hk

/-- Explicit asymptotic upper bound: there exist an absolute constant $C > 0$ and a threshold
$k_0 \in \mathbb{N}$ such that for every $k \ge k_0$ and every finite $k$-cactus $G$,
$|E(G)| \le C \, \frac{\log k}{\sqrt{\log \log k}} \, |V(G)|$. -/
theorem exists_const_card_edgeFinset_le_log_div_sqrt_log_log :
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
        IsKCactus G k →
          (G.edgeFinset.card : ℝ) ≤
            C * (Real.log k / Real.sqrt (Real.log (Real.log k))) * Fintype.card V := by
  obtain ⟨c, hc_pos, _, hmain⟩ := exists_const_card_edgeFinset_le_minorThreshold
  obtain ⟨k₀, _, hR⟩ := exists_minorThreshold_mul_sqrt_log_le_two
  refine ⟨2 * c, by positivity, k₀, fun {k} hk {V} _ G _ hG ↦ ?_⟩
  have h1 := (hmain G k hG).2
  have h2 := hR hk
  have hc_nn : 0 ≤ c := hc_pos.le
  have hn_nn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  calc
    (G.edgeFinset.card : ℝ)
        ≤ c * ((minorThreshold k : ℝ) * Real.sqrt (Real.log (minorThreshold k))) *
            Fintype.card V := by linarith
    _ ≤ c * (2 * (Real.log k / Real.sqrt (Real.log (Real.log k)))) * Fintype.card V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc_nn) hn_nn
    _ = (2 * c) * (Real.log k / Real.sqrt (Real.log (Real.log k))) * Fintype.card V := by ring

/-- `Asymptotics.IsBigO` formulation of the edge-density upper bound: for any sequence of finite
graphs $G_k$ on vertex sets $V_k$ such that $G_k$ is eventually a $k$-cactus,
$|E(G_k)| = O((\log k / \sqrt{\log \log k}) \, |V_k|)$ as $k \to \infty$. -/
theorem card_edgeFinset_isBigO_of_isKCactus {V : ℕ → Type*} [∀ k, Fintype (V k)]
    (G : ∀ k, SimpleGraph (V k)) [∀ k, Fintype (G k).edgeSet]
    (hG : ∀ᶠ k in Filter.atTop, IsKCactus (G k) k) :
    Asymptotics.IsBigO Filter.atTop
      (fun k : ℕ ↦ ((G k).edgeFinset.card : ℝ))
      (fun k : ℕ ↦ (Real.log k / Real.sqrt (Real.log (Real.log k))) * Fintype.card (V k)) := by
  obtain ⟨C, _, k₀, hbound⟩ := exists_const_card_edgeFinset_le_log_div_sqrt_log_log
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [hG, Filter.eventually_ge_atTop (max k₀ 3)] with k hk_cac hk_ge
  have hk₀ : k₀ ≤ k := (le_max_left k₀ 3).trans hk_ge
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by
    have : 3 ≤ k := (le_max_right k₀ 3).trans hk_ge
    exact_mod_cast this
  have h1_lt_L : 1 < Real.log k := by
    have hexp_lt : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h1 : 1 < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    exact h1.trans_le (Real.log_le_log (by norm_num) hk3)
  have hLL_pos : 0 < Real.log (Real.log k) := Real.log_pos h1_lt_L
  have hlhs_nn : 0 ≤ ((G k).edgeFinset.card : ℝ) := by positivity
  have hrhs_nn : 0 ≤ (Real.log k / Real.sqrt (Real.log (Real.log k))) * Fintype.card (V k) := by
    positivity
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn, ← mul_assoc]
  exact hbound hk₀ (G k) hk_cac

/-- Explicit unconditional upper bound with constant $2 \, \mathrm{kostochkaThomasonConst}$: for
all sufficiently large $k$, every finite $n$-vertex $k$-cactus $G$ satisfies
$|E(G)| \le 2 \, \mathrm{kostochkaThomasonConst} \, \frac{\log k}{\sqrt{\log \log k}} \, |V(G)|$. -/
theorem exists_card_edgeFinset_le_two_mul_kostochkaThomasonConst :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
        IsKCactus G k →
          (G.edgeFinset.card : ℝ) ≤
            (2 * SimpleGraph.kostochkaThomasonConst) *
              (Real.log k / Real.sqrt (Real.log (Real.log k))) * Fintype.card V := by
  obtain ⟨k₀, _, hR⟩ := exists_minorThreshold_mul_sqrt_log_le_two
  refine ⟨k₀, fun {k} hk {V} _ G _ hG ↦ ?_⟩
  have h1 := (card_edgeFinset_le_kostochkaThomasonConst_mul_minorThreshold hG).2
  have h2 := hR hk
  have hc_nn : 0 ≤ SimpleGraph.kostochkaThomasonConst := SimpleGraph.kostochkaThomasonConst_pos.le
  have hn_nn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  calc
    (G.edgeFinset.card : ℝ)
        ≤ SimpleGraph.kostochkaThomasonConst *
            ((minorThreshold k : ℝ) * Real.sqrt (Real.log (minorThreshold k))) *
            Fintype.card V := by linarith
    _ ≤ SimpleGraph.kostochkaThomasonConst *
          (2 * (Real.log k / Real.sqrt (Real.log (Real.log k)))) * Fintype.card V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc_nn) hn_nn
    _ = (2 * SimpleGraph.kostochkaThomasonConst) *
          (Real.log k / Real.sqrt (Real.log (Real.log k))) * Fintype.card V := by ring

/-! ### Windmill Graph Lower-Bound Construction -/

/-- Coalescence of $s$ copies of $K_r$ at a single shared hub vertex `none` on the vertex type
`Option (Fin s × Fin (r - 1))`. -/
def windmillGraph (r s : ℕ) : SimpleGraph (Option (Fin s × Fin (r - 1))) where
  Adj x y :=
    match x, y with
    | none, some _ => True
    | some _, none => True
    | some p, some q => p.1 = q.1 ∧ p.2 ≠ q.2
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) h <;> simp_all [eq_comm]⟩
  loopless := ⟨by rintro (_ | ⟨i, j⟩) h <;> simp at h⟩

/-- Structural expansion of `windmillGraph`. -/
theorem windmillGraph_def (r s : ℕ) :
    windmillGraph r s =
      { Adj := fun x y ↦
          match x, y with
          | none, some _ => True
          | some _, none => True
          | some p, some q => p.1 = q.1 ∧ p.2 ≠ q.2
          | none, none => False
        symm := ⟨by
          rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) h <;> simp_all [eq_comm]⟩
        loopless := ⟨by rintro (_ | ⟨i, j⟩) h <;> simp at h⟩ } := by
  rfl

/-- The hub vertex `none` is not adjacent to itself in `windmillGraph r s`. -/
theorem not_windmillGraph_adj_none_none (r s : ℕ) :
    ¬ (windmillGraph r s).Adj none none := by
  change ¬ False
  exact not_false

/-- The hub vertex `none` is adjacent to every blade vertex `some p` in `windmillGraph r s`. -/
@[simp]
theorem windmillGraph_adj_none_some (r s : ℕ) (p : Fin s × Fin (r - 1)) :
    (windmillGraph r s).Adj none (some p) := by
  trivial

/-- Every blade vertex `some p` is adjacent to the hub vertex `none` in `windmillGraph r s`. -/
@[simp]
theorem windmillGraph_adj_some_none (r s : ℕ) (p : Fin s × Fin (r - 1)) :
    (windmillGraph r s).Adj (some p) none := by
  trivial

/-- Two blade vertices `some p` and `some q` are adjacent in `windmillGraph r s` if and only if
they belong to the same blade (`p.1 = q.1`) and are distinct (`p.2 ≠ q.2`). -/
@[simp]
theorem windmillGraph_adj_some_some (r s : ℕ) (p q : Fin s × Fin (r - 1)) :
    (windmillGraph r s).Adj (some p) (some q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by
  rfl

/-- Decidable adjacency instance for `windmillGraph r s`. -/
scoped instance instDecidableRelWindmillGraphAdj (r s : ℕ) :
    DecidableRel (windmillGraph r s).Adj := by
  rintro (_ | p) (_ | q)
  · rw [show (windmillGraph r s).Adj none none ↔ False by simp]
    exact inferInstance
  · rw [show (windmillGraph r s).Adj none (some q) ↔ True by simp]
    exact inferInstance
  · rw [show (windmillGraph r s).Adj (some p) none ↔ True by simp]
    exact inferInstance
  · rw [windmillGraph_adj_some_some]
    exact inferInstance

private lemma card_windmillGraph_verts (r s : ℕ) :
    Fintype.card (Option (Fin s × Fin (r - 1))) = 1 + s * (r - 1) := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, add_comm]

private lemma degree_windmillGraph_none (r s : ℕ) :
    (windmillGraph r s).degree none = s * (r - 1) := by
  rw [← card_neighborFinset_eq_degree]
  have heq : (windmillGraph r s).neighborFinset none =
      Finset.univ.map ⟨Option.some, Option.some_injective _⟩ := by
    ext x
    cases x with
    | none => simp
    | some p => simp
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]

private lemma degree_windmillGraph_some {r : ℕ} (hr : 2 ≤ r) (s : ℕ)
    (p : Fin s × Fin (r - 1)) :
    (windmillGraph r s).degree (some p) = r - 1 := by
  rw [← card_neighborFinset_eq_degree]
  let bladeNbrs : Finset (Option (Fin s × Fin (r - 1))) :=
    (Finset.univ.erase p.2).map
      ⟨fun j ↦ some (p.1, j), fun j₁ j₂ h ↦ by simpa using h⟩
  have heq : (windmillGraph r s).neighborFinset (some p) = insert none bladeNbrs := by
    ext x
    cases x with
    | none => simp [bladeNbrs]
    | some q =>
      rw [mem_neighborFinset, windmillGraph_adj_some_some, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        refine Or.inr (Finset.mem_map.mpr ⟨q.2, Finset.mem_erase.mpr ⟨h2.symm,
          Finset.mem_univ _⟩, ?_⟩)
        change some (p.1, q.2) = some q
        rw [h1]
      · rintro (h | h)
        · cases h
        · obtain ⟨j, hj, hsome⟩ := Finset.mem_map.mp h
          have hpq : (p.1, j) = q := Option.some.inj hsome
          rw [← hpq]
          exact ⟨rfl, (Finset.mem_erase.mp hj).1.symm⟩
  have hnotMem : none ∉ bladeNbrs := by simp [bladeNbrs]
  rw [heq, Finset.card_insert_of_notMem hnotMem, Finset.card_map,
      Finset.card_erase_of_mem (Finset.mem_univ p.2), Finset.card_univ, Fintype.card_fin]
  omega

/-- Twice the number of edges of `windmillGraph r s` equals $s \, r (r - 1)$ for $2 \le r$. -/
theorem two_mul_card_edgeFinset_windmillGraph {r : ℕ} (hr : 2 ≤ r) (s : ℕ) :
    2 * (windmillGraph r s).edgeFinset.card = s * r * (r - 1) := by
  have hsum := (windmillGraph r s).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option, degree_windmillGraph_none] at hsum
  have hsome : (∑ p : Fin s × Fin (r - 1), (windmillGraph r s).degree (some p)) =
      (s * (r - 1)) * (r - 1) := by
    rw [Finset.sum_congr rfl fun p _ ↦ degree_windmillGraph_some hr s p, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  rw [hsome] at hsum
  calc
    2 * (windmillGraph r s).edgeFinset.card
        = s * (r - 1) + s * (r - 1) * (r - 1) := hsum.symm
    _ = s * (1 + (r - 1)) * (r - 1) := by ring
    _ = s * r * (r - 1) := by rw [show 1 + (r - 1) = r by omega]

/-- For $2 \le r$, `windmillGraph r s` has exactly $s \binom{r}{2}$ edges. -/
theorem card_edgeFinset_windmillGraph {r : ℕ} (hr : 2 ≤ r) (s : ℕ) :
    (windmillGraph r s).edgeFinset.card = s * r.choose 2 := by
  have h2 := two_mul_card_edgeFinset_windmillGraph hr s
  have hchoose : 2 * r.choose 2 = r * (r - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
  have hmul : 2 * (windmillGraph r s).edgeFinset.card = 2 * (s * r.choose 2) := by
    calc
      2 * (windmillGraph r s).edgeFinset.card = s * (r * (r - 1)) := by linarith
      _ = s * (2 * r.choose 2) := by rw [hchoose]
      _ = 2 * (s * r.choose 2) := by ring
  omega

/-- Exact real edge-count identity $|E(\mathrm{windmillGraph}(r, s))| = \frac{r}{2}(|V| - 1)$ for
$2 \le r$. -/
theorem card_edgeFinset_windmillGraph_eq {r : ℕ} (hr : 2 ≤ r) (s : ℕ) :
    ((windmillGraph r s).edgeFinset.card : ℝ) =
      ((r : ℝ) / 2) * ((Fintype.card (Option (Fin s × Fin (r - 1))) : ℝ) - 1) := by
  have h2 := two_mul_card_edgeFinset_windmillGraph hr s
  have h2_real : (2 : ℝ) * ((windmillGraph r s).edgeFinset.card : ℝ) =
      (s : ℝ) * (r : ℝ) * ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  rw [card_windmillGraph_verts]
  push_cast
  linarith

private def petalSet (r s : ℕ) (i : Fin s) : Set (Option (Fin s × Fin (r - 1))) :=
  {x | ∀ p, x = some p → p.1 = i}

private lemma blade_eq_of_walk_avoiding_none {r s : ℕ}
    {a b : Option (Fin s × Fin (r - 1))} (q : (windmillGraph r s).Walk a b)
    (hnone : none ∉ q.support) {p₁ p₂ : Fin s × Fin (r - 1)}
    (ha : a = some p₁) (hb : b = some p₂) : p₁.1 = p₂.1 := by
  induction q generalizing p₁ with
  | nil =>
    subst ha
    exact congrArg Prod.fst (Option.some.inj hb)
  | @cons x y z hadj q' ih =>
    subst ha
    have hy_ne_none : y ≠ none := by
      intro hy
      subst hy
      exact hnone (by simp)
    cases y with
    | none => exact absurd rfl hy_ne_none
    | some p_mid =>
      have h1 : p₁.1 = p_mid.1 := (windmillGraph_adj_some_some r s p₁ p_mid).mp hadj |>.1
      have hnone' : none ∉ q'.support := fun h ↦ hnone (List.mem_cons_of_mem _ h)
      exact h1.trans (ih hnone' rfl hb)

private lemma support_cycle_subset_petalSet {r s : ℕ} (i : Fin s)
    {j₀ : Fin (r - 1)} {w : Option (Fin s × Fin (r - 1))}
    (c : (windmillGraph r s).Walk w w) (hc : c.IsCycle)
    (hv₀ : some (i, j₀) ∈ c.support) :
    ∀ z ∈ c.support, z ∈ petalSet r s i := by
  classical
  let v₀ : Option (Fin s × Fin (r - 1)) := some (i, j₀)
  let c₁ := c.rotate v₀ hv₀
  have hc₁ : c₁.IsCycle := hc.rotate hv₀
  intro z hz_c
  have hz : z ∈ c₁.support := (c.mem_support_rotate_iff v₀ hv₀).mpr hz_c
  intro p hp
  subst z
  by_contra hpi
  let p₁ := c₁.takeUntil (some p) hz
  let p₂ := c₁.dropUntil (some p) hz
  have happ : p₁.append p₂ = c₁ := c₁.take_spec hz
  have hnone₁ : none ∈ p₁.support := by
    by_contra hno
    exact hpi (blade_eq_of_walk_avoiding_none p₁ hno rfl rfl).symm
  have hnone₂ : none ∈ p₂.support := by
    by_contra hno
    exact hpi (blade_eq_of_walk_avoiding_none p₂ hno rfl rfl)
  have htail₁ : none ∈ p₁.support.tail := by
    cases hsup₁ : p₁.support with
    | nil => exact absurd hsup₁ (Walk.support_ne_nil p₁)
    | cons a tl =>
      have ha : a = v₀ := by
        have h0 := p₁.start_mem_support
        have hhd : p₁.support.head (Walk.support_ne_nil p₁) = v₀ := Walk.head_support p₁
        simpa [hsup₁] using hhd
      rw [hsup₁, List.mem_cons] at hnone₁
      exact hnone₁.resolve_left (by simp [ha, v₀])
  have htail₂ : none ∈ p₂.support.tail := by
    cases hsup₂ : p₂.support with
    | nil => exact absurd hsup₂ (Walk.support_ne_nil p₂)
    | cons a tl =>
      have ha : a = some p := by
        have hhd : p₂.support.head (Walk.support_ne_nil p₂) = some p := Walk.head_support p₂
        simpa [hsup₂] using hhd
      rw [hsup₂, List.mem_cons] at hnone₂
      exact hnone₂.resolve_left (by simp [ha])
  have hsup_c₁ : c₁.support.tail = p₁.support.tail ++ p₂.support.tail := by
    rw [← happ, Walk.support_append]
    cases hsup₁ : p₁.support with
    | nil => exact absurd hsup₁ (Walk.support_ne_nil p₁)
    | cons _ _ => rfl
  have hnd : (p₁.support.tail ++ p₂.support.tail).Nodup := hsup_c₁ ▸ hc₁.support_nodup
  exact (List.nodup_append.mp hnd).2.2 none htail₁ none htail₂ rfl

private def petalIsoComplete {r s : ℕ} (hr : 1 ≤ r) (i : Fin s) :
    (windmillGraph r s).induce (petalSet r s i) ≃g (⊤ : SimpleGraph (Fin r)) := by
  let toFin : petalSet r s i → Fin r := fun ⟨x, _⟩ ↦
    match x with
    | none => ⟨r - 1, by omega⟩
    | some (_, j) => ⟨j.1, by omega⟩
  let fromFin : Fin r → petalSet r s i := fun k ↦
    if hk : k.1 < r - 1 then
      ⟨some (i, ⟨k.1, hk⟩), by intro p hp; cases hp; rfl⟩
    else
      ⟨none, by intro p hp; cases hp⟩
  have hleft : Function.LeftInverse fromFin toFin := by
    rintro ⟨_ | ⟨i', j⟩, hx⟩
    · simp only [toFin, fromFin, lt_self_iff_false, ↓reduceDIte]
    · have hi' : i' = i := hx (i', j) rfl
      subst hi'
      simp only [toFin, fromFin, j.2, ↓reduceDIte]
  have hright : Function.RightInverse fromFin toFin := by
    intro k
    by_cases hk : k.1 < r - 1
    · simp only [fromFin, hk, ↓reduceDIte, toFin, Fin.eta]
    · simp only [fromFin, hk, ↓reduceDIte, toFin]
      apply Fin.ext
      dsimp
      omega
  let eEquiv : petalSet r s i ≃ Fin r := ⟨toFin, fromFin, hleft, hright⟩
  refine
    { toEquiv := eEquiv
      map_rel_iff' := ?_ }
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [top_adj]
  have hne_iff : eEquiv ⟨x, hx⟩ ≠ eEquiv ⟨y, hy⟩ ↔ (⟨x, hx⟩ : petalSet r s i) ≠ ⟨y, hy⟩ :=
    eEquiv.injective.ne_iff
  change eEquiv ⟨x, hx⟩ ≠ eEquiv ⟨y, hy⟩ ↔ (windmillGraph r s).Adj x y
  rw [hne_iff]
  cases x with
  | none =>
    cases y with
    | none => simp
    | some q => simp
  | some p =>
    cases y with
    | none => simp
    | some q =>
      have hp : p.1 = i := hx p rfl
      have hq : q.1 = i := hy q rfl
      simp only [ne_eq, Subtype.mk.injEq, Option.some.injEq, Prod.ext_iff,
        windmillGraph_adj_some_some, hp, hq, true_and]

private lemma isCycle_induce_petal {W : Type*} {H : SimpleGraph W} (S : Set W) {w : W}
    (c : H.Walk w w) (hc : c.IsCycle) (hw : ∀ x ∈ c.support, x ∈ S) :
    (c.induce S hw).IsCycle := by
  let emb : H.induce S ↪g H := Embedding.induce S
  let cS := c.induce S hw
  have hmap : cS.map emb.toHom = c := Walk.map_induce c hw
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · have hed : (cS.map emb.toHom).edges = cS.edges.map (Sym2.map emb) := Walk.edges_map _ _
    have hnd : (cS.edges.map (Sym2.map emb)).Nodup := by
      rw [← hed, hmap]
      exact hc.edges_nodup
    exact List.Nodup.of_map _ hnd
  · intro hnil
    have hmap' : (c.induce S hw).map emb.toHom = c := hmap
    rw [hnil, Walk.map_nil] at hmap'
    exact hc.ne_nil hmap'.symm
  · have hsup : (cS.map emb.toHom).support.tail = cS.support.tail.map emb := by
      rw [Walk.support_map]
      cases cS.support <;> rfl
    have hnd : (cS.support.tail.map emb).Nodup := by
      rw [← hsup, hmap]
      exact hc.support_nodup
    exact List.Nodup.of_map _ hnd

/-- Whenever $3 \le r$ and $\lfloor e(r - 2)!\rfloor - 1 \le k$, every coalescence
`windmillGraph r s` is a $k$-cactus. -/
theorem isKCactus_windmillGraph {r k : ℕ} (hr : 3 ≤ r)
    (hk : ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1 ≤ (k : ℤ)) (s : ℕ) :
    IsKCactus (windmillGraph r s) k := by
  classical
  rw [isKCactus_iff]
  intro e heG
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : (windmillGraph r s).Adj x y := (windmillGraph r s).mem_edgeSet.mp heG
    have hnoneP : ∀ i : Fin s, none ∈ petalSet r s i := fun _ _ hp ↦ by cases hp
    have hex_petal : ∃ (i : Fin s) (j₀ : Fin (r - 1)),
        x ∈ petalSet r s i ∧ y ∈ petalSet r s i ∧
          (x = some (i, j₀) ∨ y = some (i, j₀)) := by
      cases x with
      | none =>
        cases y with
        | none => exact absurd hadj (not_windmillGraph_adj_none_none r s)
        | some q =>
          exact ⟨q.1, q.2, hnoneP q.1, fun p hp ↦ by cases hp; rfl, Or.inr rfl⟩
      | some p =>
        cases y with
        | none =>
          exact ⟨p.1, p.2, fun _ hp ↦ by cases hp; rfl, hnoneP p.1, Or.inl rfl⟩
        | some q =>
          have hpq : p.1 = q.1 := (windmillGraph_adj_some_some r s p q).mp hadj |>.1
          exact ⟨p.1, p.2, fun _ hp ↦ by cases hp; rfl,
            fun _ hq ↦ by cases hq; exact hpq.symm, Or.inl rfl⟩
    obtain ⟨i, j₀, hxP, hyP, hsome_xy⟩ := hex_petal
    let P := petalSet r s i
    let H := (windmillGraph r s).induce P
    let emb : H ↪g windmillGraph r s := Embedding.induce P
    let eP : Sym2 P := s(⟨x, hxP⟩, ⟨y, hyP⟩)
    let liftMap :
        {γ : SimpleCycle (windmillGraph r s) // s(x, y) ∈ γ.edges} →
          {γ' : SimpleCycle H // eP ∈ γ'.edges} :=
      fun ⟨γ, heγ⟩ ↦ by
        let u := Classical.choose γ.exists_ofWalk_eq
        let c := Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq)
        let hc := Classical.choose (Classical.choose_spec
          (Classical.choose_spec γ.exists_ofWalk_eq))
        have hγ_eq : SimpleCycle.ofWalk c hc = γ :=
          Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec γ.exists_ofWalk_eq))
        have he_c : s(x, y) ∈ c.edges := by
          rw [← SimpleCycle.mem_edges_ofWalk_iff c hc, hγ_eq]
          exact heγ
        have hv₀_c : some (i, j₀) ∈ c.support := by
          rcases hsome_xy with hxeq | hyeq
          · exact hxeq ▸ c.fst_mem_support_of_mem_edges he_c
          · exact hyeq ▸ c.snd_mem_support_of_mem_edges he_c
        have hsupp_P : ∀ z ∈ c.support, z ∈ P :=
          support_cycle_subset_petalSet i c hc hv₀_c
        let cP := c.induce P hsupp_P
        have hcP : cP.IsCycle := isCycle_induce_petal P c hc hsupp_P
        refine ⟨SimpleCycle.ofWalk cP hcP, ?_⟩
        rw [SimpleCycle.mem_edges_ofWalk_iff]
        have hedges_map : (cP.map emb.toHom).edges = c.edges :=
          congrArg Walk.edges (Walk.map_induce c hsupp_P)
        have hmem_map : eP.map emb ∈ (cP.map emb.toHom).edges := by
          rw [hedges_map]
          exact he_c
        rw [Walk.edges_map, List.mem_map] at hmem_map
        obtain ⟨f, hf, hfeq⟩ := hmem_map
        exact (Sym2.map.injective emb.injective hfeq) ▸ hf
    have hinj_lift : Function.Injective liftMap := by
      rintro ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ heq
      apply Subtype.ext
      apply SimpleCycle.ext
      ext f
      have hchar : ∀ (γ : SimpleCycle (windmillGraph r s)) (h : s(x, y) ∈ γ.edges),
          f ∈ γ.edges ↔ ∃ fP ∈ (liftMap ⟨γ, h⟩).1.edges, f = fP.map emb := by
        intro γ h
        let u := Classical.choose γ.exists_ofWalk_eq
        let c := Classical.choose (Classical.choose_spec γ.exists_ofWalk_eq)
        let hc := Classical.choose (Classical.choose_spec
          (Classical.choose_spec γ.exists_ofWalk_eq))
        have hγ_eq : SimpleCycle.ofWalk c hc = γ :=
          Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec γ.exists_ofWalk_eq))
        have he_c : s(x, y) ∈ c.edges := by
          rw [← SimpleCycle.mem_edges_ofWalk_iff c hc, hγ_eq]
          exact h
        have hv₀_c : some (i, j₀) ∈ c.support := by
          rcases hsome_xy with hxeq | hyeq
          · exact hxeq ▸ c.fst_mem_support_of_mem_edges he_c
          · exact hyeq ▸ c.snd_mem_support_of_mem_edges he_c
        have hsupp_P : ∀ z ∈ c.support, z ∈ P :=
          support_cycle_subset_petalSet i c hc hv₀_c
        let cP := c.induce P hsupp_P
        have hcP : cP.IsCycle := isCycle_induce_petal P c hc hsupp_P
        have hlift_eq : (liftMap ⟨γ, h⟩).1 = SimpleCycle.ofWalk cP hcP := rfl
        have hfγ : f ∈ γ.edges ↔ f ∈ c.edges := by
          have h1 := SimpleCycle.mem_edges_ofWalk_iff c hc f
          rwa [hγ_eq] at h1
        rw [hlift_eq, hfγ]
        have hedges_map : (cP.map emb.toHom).edges = c.edges :=
          congrArg Walk.edges (Walk.map_induce c hsupp_P)
        rw [← hedges_map, Walk.edges_map, List.mem_map]
        refine ⟨fun ⟨fP, hfP, hfeq⟩ ↦
          ⟨fP, (SimpleCycle.mem_edges_ofWalk_iff cP hcP fP).mpr hfP, hfeq.symm⟩,
          fun ⟨fP, hfP, hfeq⟩ ↦
          ⟨fP, (SimpleCycle.mem_edges_ofWalk_iff cP hcP fP).mp hfP, hfeq.symm⟩⟩
      rw [hchar γ₁ h₁, hchar γ₂ h₂, congrArg Subtype.val heq]
    let filtG := (windmillGraph r s).allSimpleCycles.filter fun γ ↦ s(x, y) ∈ γ.edges
    let filtH := H.allSimpleCycles.filter fun γ' ↦ eP ∈ γ'.edges
    let eqG : filtG ≃ {γ : SimpleCycle (windmillGraph r s) // s(x, y) ∈ γ.edges} :=
      { toFun := fun ⟨γ, h⟩ ↦ ⟨γ, (Finset.mem_filter.mp h).2⟩
        invFun := fun ⟨γ, h⟩ ↦ ⟨γ, Finset.mem_filter.mpr
          ⟨(windmillGraph r s).mem_allSimpleCycles γ, h⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eqH : {γ' : SimpleCycle H // eP ∈ γ'.edges} ≃ filtH :=
      { toFun := fun ⟨γ', h⟩ ↦ ⟨γ', Finset.mem_filter.mpr ⟨H.mem_allSimpleCycles γ', h⟩⟩
        invFun := fun ⟨γ', h⟩ ↦ ⟨γ', (Finset.mem_filter.mp h).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard_le : edgeCycleCount (windmillGraph r s) s(x, y) ≤ edgeCycleCount H eP := by
      rw [SimpleGraph.edgeCycleCount_def, SimpleGraph.edgeCycleCount_def,
          ← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_le_of_injective (eqH ∘ liftMap ∘ eqG)
        (eqH.injective.comp (hinj_lift.comp eqG.injective))
    let φ : H ≃g (⊤ : SimpleGraph (Fin r)) := petalIsoComplete (by omega) i
    have hiso_eq : edgeCycleCount H eP =
        edgeCycleCount (⊤ : SimpleGraph (Fin r)) (eP.map φ) :=
      (φ.edgeCycleCount_map eP).symm
    have hxy_ne : (⟨x, hxP⟩ : P) ≠ ⟨y, hyP⟩ := by
      intro h
      exact (windmillGraph r s).ne_of_adj hadj (congrArg Subtype.val h)
    have hφ_ne : φ ⟨x, hxP⟩ ≠ φ ⟨y, hyP⟩ := φ.injective.ne hxy_ne
    have hKr_le : edgeCycleCount (⊤ : SimpleGraph (Fin r)) (eP.map φ) ≤ k := by
      have hKr := (isKCactus_completeGraph_iff (k := k) hr).mpr hk
      rw [isKCactus_iff] at hKr
      have he_top : eP.map φ ∈ (⊤ : SimpleGraph (Fin r)).edgeSet := by
        change s(φ ⟨x, hxP⟩, φ ⟨y, hyP⟩) ∈ (⊤ : SimpleGraph (Fin r)).edgeSet
        rw [mem_edgeSet, top_adj]
        exact hφ_ne
      exact hKr (eP.map φ) he_top
    exact hcard_le.trans (hiso_eq.trans_le hKr_le)

/-- If $3 \le r$ and $\lfloor e(r - 2)!\rfloor - 1 \le k$, then for infinitely many integers $n$
there exists a $k$-cactus $G$ on `Fin n` with $|E(G)| = \frac{r}{2}(n - 1)$. -/
theorem infinitely_many_exists_isKCactus_card_edges_eq {r k : ℕ} (hr : 3 ≤ r)
    (hk : ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1 ≤ (k : ℤ)) :
    Set.Infinite {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : Fintype G.edgeSet),
      IsKCactus G k ∧ (G.edgeFinset.card : ℝ) = ((r : ℝ) / 2) * ((n : ℝ) - 1)} := by
  let f : ℕ → ℕ := fun s ↦ 1 + s * (r - 1)
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ heq
    have hmul : s₁ * (r - 1) = s₂ * (r - 1) := by dsimp [f] at heq; omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r - 1) hmul
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro n ⟨s, rfl⟩
  let ev : Fin (f s) ≃ Option (Fin s × Fin (r - 1)) :=
    (Fintype.equivFinOfCardEq (card_windmillGraph_verts r s)).symm
  let G : SimpleGraph (Fin (f s)) := (windmillGraph r s).comap ev
  let φ : G ≃g windmillGraph r s := ⟨ev, fun {_ _} ↦ Iff.rfl⟩
  let hFE : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hKCac : IsKCactus G k := by
    rw [isKCactus_iff]
    intro e he
    have he' : e.map φ ∈ (windmillGraph r s).edgeSet := by
      rcases e with ⟨x, y⟩
      exact φ.map_adj_iff.mpr he
    have h1 := (isKCactus_iff _ _).mp (isKCactus_windmillGraph hr hk s) (e.map φ) he'
    simpa only [φ.edgeCycleCount_map] using h1
  have hcardE : G.edgeFinset.card = (windmillGraph r s).edgeFinset.card := by
    simp only [edgeFinset, Set.toFinset_card]
    exact Fintype.card_congr φ.mapEdgeSet
  refine ⟨G, hFE, hKCac, ?_⟩
  rw [hcardE]
  dsimp only [f]
  rw [← card_windmillGraph_verts r s]
  exact card_edgeFinset_windmillGraph_eq (by omega) s

/-- Explicit lower-bound construction: for all sufficiently large $k$, there are infinitely many
values of $n$ admitting a $k$-cactus $G$ on `Fin n` with
$|E(G)| \ge \frac{1}{16} \frac{\log k}{\log \log k} \, n$. -/
theorem infinitely_many_isKCactus_card_edges_ge_one_sixteenth :
    ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k →
      Set.Infinite {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : Fintype G.edgeSet),
        IsKCactus G k ∧
          (1 / 16 : ℝ) * (Real.log k / Real.log (Real.log k)) * (n : ℝ) ≤
            (G.edgeFinset.card : ℝ)} := by
  obtain ⟨K₀, hK₀16, hK₀⟩ := exists_quarter_log_div_log_log_le_floor_half
  refine ⟨K₀, fun {k} hk ↦ ?_⟩
  have hk16 : 16 ≤ k := hK₀16.trans hk
  let m : ℕ := Nat.floor ((1 / 2 : ℝ) * Real.log k / Real.log (Real.log k))
  let r : ℕ := m + 2
  obtain ⟨hm1, hadm⟩ := floor_exp_mul_factorial_sub_one_le_of_floor_half hk16
  have hr3 : 3 ≤ r := by omega
  have hadm_r : ⌊Real.exp 1 * ((r - 2).factorial : ℝ)⌋ - 1 ≤ (k : ℤ) := by
    simpa [r, m] using hadm
  have hinf := infinitely_many_exists_isKCactus_card_edges_eq hr3 hadm_r
  have hinf2 : Set.Infinite
      ({n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : Fintype G.edgeSet),
        IsKCactus G k ∧
          (G.edgeFinset.card : ℝ) = ((r : ℝ) / 2) * ((n : ℝ) - 1)} \ {0, 1}) :=
    hinf.sdiff (Set.toFinite {0, 1})
  refine hinf2.mono ?_
  rintro n ⟨⟨G, hFE, hKCac, hed⟩, hn01⟩
  have hn2 : 2 ≤ n := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn01
    omega
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
  have hm_ge_quarter : (1 / 4 : ℝ) * Real.log k / Real.log (Real.log k) ≤ (m : ℝ) :=
    hK₀ k hk
  have hr_ge_m : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : m ≤ r)
  have hr_ge_quarter : (1 / 4 : ℝ) * (Real.log k / Real.log (Real.log k)) ≤ (r : ℝ) := by
    have hq : (1 / 4 : ℝ) * (Real.log k / Real.log (Real.log k)) =
        (1 / 4 : ℝ) * Real.log k / Real.log (Real.log k) := by ring
    linarith
  refine ⟨G, hFE, hKCac, ?_⟩
  rw [hed]
  have hstep1 : ((r : ℝ) / 4) * (n : ℝ) ≤ ((r : ℝ) / 2) * ((n : ℝ) - 1) := by
    have hr_pos : (0 : ℝ) ≤ (r : ℝ) := by positivity
    nlinarith
  have hstep2 : (1 / 16 : ℝ) * (Real.log k / Real.log (Real.log k)) * (n : ℝ) ≤
      ((r : ℝ) / 4) * (n : ℝ) := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  exact hstep2.trans hstep1

/-- Asymptotic $\Omega((\log k / \log \log k) \, n)$ lower bound on the maximum edge count of
$n$-vertex $k$-cacti across infinitely many vertex counts $n$. -/
theorem exists_const_infinitely_many_isKCactus_card_edges_ge :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ ⦃k : ℕ⦄, k₀ ≤ k →
      Set.Infinite {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : Fintype G.edgeSet),
        IsKCactus G k ∧
          c * (Real.log k / Real.log (Real.log k)) * (n : ℝ) ≤ (G.edgeFinset.card : ℝ)} :=
  ⟨1 / 16, by norm_num, infinitely_many_isKCactus_card_edges_ge_one_sixteenth⟩

end Papers.arxiv_2606_06298
