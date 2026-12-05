module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Girth
public import Papers.arxiv_2603_06799.RandomOrderings
public import Papers.arxiv_2603_06799.SteppingUp
import Mathlib.Tactic

/-!
# Main Tower-Type Ramsey Lower Bound for Partial Steiner Systems and Open Problems

This module completes Section 4 and Section 5 of Ayush Basu, Daniel Dobak, Vojtěch Rödl, and
Marcelo Sales, *"On Ramsey numbers of Steiner systems"* (`arXiv:2603.06799`):

- **Section 4**: Combines the stepping-up 4-coloring construction from Section 2
  (`exists_four_coloring_avoiding_FFamily_and_revFFamily` / `thm_steppingUp`) with the random
  projective-plane superposition $(k, k-1)$-system from Section 3 (`thm_winkler`) to prove the
  main tower-type Ramsey lower bound (`thm_main`): for every $k \ge 3$, there exist $c_k > 0$ and
  $h_0 \in \mathbb{N}$ such that for every $h \ge h_0$, there is a partial Steiner $(k, k-1)$-system
  $H$ on $h$ vertices satisfying $R(H; 4) \ge t_{k-1}(h^{c_k})$.
- **Specialization to linear $3$-uniform hypergraphs**: Deduces the existence of linear $3$-graphs
  on $h$ vertices whose $4$-color Ramsey number is at least $t_2(h^c) = 2^{2^{h^c}}$
  (`exists_linear_three_hypergraph_double_exp_ramsey`).
- **Section 5 Concluding Remarks**: Formalizes the two open problems posed in Section 5 as `Prop`
  predicates (`PartialSteinerTowerProblem` and `LargeGirthLinearThreeRamseyProblem`), proves the
  resolved $\ell = k - 1$ case of the first problem (`partialSteinerTowerProblem_sub_one`), and
  establishes the girth-$3$ linearity characterization and $g = 3$ base case of the second problem.

## Main declarations

- `Papers.«arxiv-2603.06799».thm_main`: main theorem giving a $(k, k-1)$-system $H$ on $h$ vertices
  with $R(H; 4) \ge t_{k-1}(h^{c_k})$.
- `Papers.«arxiv-2603.06799».exists_linear_three_hypergraph_double_exp_ramsey`: doubly exponential
  $4$-color Ramsey lower bound for linear $3$-uniform hypergraphs.
- `Papers.«arxiv-2603.06799».PartialSteinerTowerProblem`: open problem predicate on tower-height
  $k - 1$ Ramsey lower bounds for $(k, \ell)$-systems ($2 \le \ell \le k$).
- `Papers.«arxiv-2603.06799».LargeGirthLinearThreeRamseyProblem`: open problem predicate on doubly
  exponential Ramsey numbers for linear $3$-uniform hypergraphs of arbitrarily large Berge girth.

## Source correspondence

- `ramsey_steiner.tex`, lines 206–215 (`\label{thm:main}`): `thm_main`,
  `exists_linear_three_hypergraph_double_exp_ramsey`.
- `ramsey_steiner.tex`, lines 3268–3289 (`\label{sec:main}`, `\label{eq:chi}`): proof of
  `thm_main`.
- `ramsey_steiner.tex`, lines 3300–3309 (`\label{sec:remarks}`): `PartialSteinerTowerProblem`,
  `partialSteinerTowerProblem_sub_one`, `LargeGirthLinearThreeRamseyProblem`,
  `isLinear_of_three_le_egirth`, `exists_girth_three_linear_three_double_exp_ramsey`.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset TauCeti

/-! ### Helper arithmetic for $n = \lfloor h^{1/C} \rfloor$ -/

private lemma floor_rpow_inv_bounds {C h m : ℕ} (hC : 0 < C) (hm2 : 2 ≤ m) (hh : m ^ C ≤ h) :
    let n := ⌊(h : ℝ) ^ (1 / (C : ℝ))⌋₊
    m ≤ n ∧ n ^ C ≤ h ∧
      ∀ {b : ℝ}, 0 < b → (h : ℝ) ^ (b / (2 * (C : ℝ))) ≤ (n : ℝ) ^ b := by
  dsimp only
  set x : ℝ := (h : ℝ) ^ (1 / (C : ℝ))
  set n : ℕ := ⌊x⌋₊
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hC_ne : (C : ℝ) ≠ 0 := ne_of_gt hC_pos
  have hh_nonneg : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg hh_nonneg _
  have hm_le_x : (m : ℝ) ≤ x := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hpow_le : (m : ℝ) ^ (C : ℝ) ≤ (h : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hh
    calc
      (m : ℝ) = ((m : ℝ) ^ (C : ℝ)) ^ (1 / (C : ℝ)) := by
        rw [← Real.rpow_mul hm_nonneg, mul_one_div_cancel hC_ne, Real.rpow_one]
      _ ≤ (h : ℝ) ^ (1 / (C : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hm_nonneg _) hpow_le (by positivity)
  have hm_le_n : m ≤ n := Nat.le_floor hm_le_x
  have hn_ge2 : 2 ≤ n := hm2.trans hm_le_n
  have hnC_le_h : n ^ C ≤ h := by
    have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow : ((n ^ C : ℕ) : ℝ) ≤ (h : ℝ) := by
      calc
        ((n ^ C : ℕ) : ℝ) = (n : ℝ) ^ (C : ℝ) := by
          rw [Real.rpow_natCast]
          norm_cast
        _ ≤ x ^ (C : ℝ) := Real.rpow_le_rpow hn_nonneg hn_le_x hC_pos.le
        _ = (h : ℝ) := by
          rw [← Real.rpow_mul hh_nonneg, one_div_mul_cancel hC_ne, Real.rpow_one]
    exact Nat.cast_le.mp hpow
  refine ⟨hm_le_n, hnC_le_h, fun {b} hb ↦ ?_⟩
  have hn_real_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have hx_le_sq : x ≤ (n : ℝ) ^ (2 : ℝ) := by
    have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    calc
      x ≤ (n : ℝ) + 1 := hx_lt.le
      _ ≤ (n : ℝ) ^ 2 := hsq
      _ = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_two (n : ℝ)).symm
  calc
    (h : ℝ) ^ (b / (2 * (C : ℝ)))
      = ((h : ℝ) ^ (1 / (C : ℝ))) ^ (b / 2) := by
        rw [← Real.rpow_mul hh_nonneg]
        congr 1
        ring
    _ ≤ ((n : ℝ) ^ (2 : ℝ)) ^ (b / 2) :=
      Real.rpow_le_rpow hx_nonneg hx_le_sq (by positivity)
    _ = (n : ℝ) ^ b := by
      rw [← Real.rpow_mul hn_nonneg]
      congr 1
      ring

/-! ### Proof of the main Ramsey lower bound for $(k, k-1)$-systems -/

/-- For every integer $k \ge 3$, there exist a positive constant $c_k > 0$ and a threshold
$h_0 \in \mathbb{N}$ such that for every integer $h \ge h_0$, there exists a partial Steiner
$(k, k-1)$-system $H$ on `Fin h` whose $4$-color Ramsey number satisfies
$R(H; 4) \ge t_{k-1}(h^{c_k})$. -/
theorem thm_main (k : ℕ) (hk : 3 ≤ k) :
    ∃ (c_k : ℝ) (h₀ : ℕ), 0 < c_k ∧
      ∀ ⦃h : ℕ⦄, h₀ ≤ h →
        ∃ H : UniformHypergraph k (Fin h),
          IsPartialSteinerSystem (k - 1) H ∧
          towerReal (k - 1) ((h : ℝ) ^ c_k) ≤ (ramseyNumber H 4 : ℝ) := by
  obtain ⟨b_k, n₀, hb_pos, hstep⟩ := exists_four_coloring_avoiding_FFamily_and_revFFamily.{0} k hk
  obtain ⟨n₁, C, hC_pos, hwink⟩ := thm_winkler hk
  let n₂ : ℕ := max (max n₀ n₁) 2
  let h₀ : ℕ := n₂ ^ C
  let c_k : ℝ := b_k / (2 * (C : ℝ))
  have hc_pos : 0 < c_k := by
    have : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
    positivity
  refine ⟨c_k, h₀, hc_pos, fun h hh ↦ ?_⟩
  have hn₂_ge2 : 2 ≤ n₂ := le_max_right _ _
  obtain ⟨hn_ge, hnC_le_h, hpow_le⟩ := floor_rpow_inv_bounds hC_pos hn₂_ge2 hh
  set n : ℕ := ⌊(h : ℝ) ^ (1 / (C : ℝ))⌋₊
  have hn₀ : n₀ ≤ n := (le_trans (le_max_left n₀ n₁) (le_max_left _ 2)).trans hn_ge
  have hn₁ : n₁ ≤ n := (le_trans (le_max_right n₀ n₁) (le_max_left _ 2)).trans hn_ge
  obtain ⟨I, hI, h1I, χ, hnoBoth⟩ := hstep hn₀
  obtain ⟨H₀, hSteiner₀, hOrdFwd₀, hOrdRev₀⟩ := hwink hn₁ hI h1I
  let emb : Fin (n ^ C) ↪ Fin h := (Fin.castLEOrderEmb hnC_le_h).toEmbedding
  let H : UniformHypergraph k (Fin h) := H₀.mapEmb emb
  have hSteiner : IsPartialSteinerSystem (k - 1) H := hSteiner₀.mapEmb emb
  have hmem : ∀ ⦃e : Finset (Fin (n ^ C))⦄, e ∈ H₀.edges → e.map emb ∈ H.edges :=
    fun e he ↦ UniformHypergraph.mem_mapEmb_edges_iff.mpr ⟨e, he, rfl⟩
  have hIsub : I ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp hI).1
  have hOrdFwd : OrdArrows H (FFamily.{0} k n I) :=
    (OrdArrows.of_isEmbed emb hmem hOrdFwd₀).mono (GFamily_subset_FFamily hIsub)
  have hOrdRev : OrdArrows H (revFFamily.{0} k n I) :=
    (OrdArrows.of_isEmbed emb hmem hOrdRev₀).mono (revGFamily_subset_revFFamily hIsub)
  have hnotArr : ¬ Arrows ⌊towerReal (k - 1) ((n : ℝ) ^ b_k)⌋₊ H 4 :=
    not_arrows_of_ordArrows hOrdFwd hOrdRev ⟨χ, hnoBoth⟩
  have hnonneg : 0 ≤ towerReal (k - 1) ((n : ℝ) ^ b_k) :=
    towerReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) b_k)
  have hlt : towerReal (k - 1) ((n : ℝ) ^ b_k) < (ramseyNumber H 4 : ℝ) :=
    real_lt_ramseyNumber_of_not_arrows_floor hnonneg (by decide) hnotArr
  have hmono : towerReal (k - 1) ((h : ℝ) ^ c_k) ≤ towerReal (k - 1) ((n : ℝ) ^ b_k) :=
    towerReal_mono (k - 1) (hpow_le hb_pos)
  exact ⟨H, hSteiner, hmono.trans hlt.le⟩

/-- Carrier-existential formulation of `thm_main`: for every $k \ge 3$ and every sufficiently
large vertex count $h$, there exists a finite vertex type $V$ of cardinality $h$ and a partial
Steiner $(k, k-1)$-system $H$ on $V$ with $R(H; 4) \ge t_{k-1}(h^{c_k})$. -/
theorem exists_partialSteinerSystem_ramsey_ge_tower (k : ℕ) (hk : 3 ≤ k) :
    ∃ (c_k : ℝ) (h₀ : ℕ), 0 < c_k ∧
      ∀ ⦃h : ℕ⦄, h₀ ≤ h →
        ∃ (V : Type) (_ : Fintype V) (H : UniformHypergraph k V),
          Fintype.card V = h ∧
          IsPartialSteinerSystem (k - 1) H ∧
          towerReal (k - 1) ((h : ℝ) ^ c_k) ≤ (ramseyNumber H 4 : ℝ) := by
  obtain ⟨c_k, h₀, hc_pos, hmain⟩ := thm_main k hk
  refine ⟨c_k, h₀, hc_pos, fun h hh ↦ ?_⟩
  obtain ⟨H, hS, hR⟩ := hmain hh
  exact ⟨Fin h, inferInstance, H, Fintype.card_fin h, hS, hR⟩

/-- Specialization of `thm_main` to $k = 3$: there exist $c > 0$ and $h_0 \in \mathbb{N}$ such
that for every $h \ge h_0$, there is a linear $3$-uniform hypergraph $H$ on $h$ vertices whose
$4$-color Ramsey number satisfies $R(H; 4) \ge t_2(h^c) = 2^{2^{h^c}}$. -/
theorem exists_linear_three_hypergraph_double_exp_ramsey :
    ∃ (c : ℝ) (h₀ : ℕ), 0 < c ∧
      ∀ ⦃h : ℕ⦄, h₀ ≤ h →
        ∃ H : UniformHypergraph 3 (Fin h),
          H.IsLinear ∧
          towerReal 2 ((h : ℝ) ^ c) ≤ (ramseyNumber H 4 : ℝ) := by
  obtain ⟨c, h₀, hc_pos, hmain⟩ := thm_main 3 (by decide)
  refine ⟨c, h₀, hc_pos, fun h hh ↦ ?_⟩
  obtain ⟨H, hS, hR⟩ := hmain hh
  exact ⟨H, isPartialSteinerSystem_two_iff_isLinear.mp hS, hR⟩

/-! ### Section 5 concluding remarks and open problems -/

/-- Open problem on partial Steiner $(k, \ell)$-systems ($2 \le \ell \le k$): existence of a color
count $r \ge 2$ and an exponent $c > 0$ such that for all sufficiently large $n$, there is a
partial Steiner $(k, \ell)$-system $H$ on $n$ vertices satisfying $R(H; r) \ge t_{k-1}(n^c)$. -/
def PartialSteinerTowerProblem (k ℓ : ℕ) : Prop :=
  2 ≤ ℓ ∧ ℓ ≤ k ∧
    ∃ (r : ℕ) (c : ℝ) (n₀ : ℕ), 2 ≤ r ∧ 0 < c ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∃ H : UniformHypergraph k (Fin n),
          IsPartialSteinerSystem ℓ H ∧
          towerReal (k - 1) ((n : ℝ) ^ c) ≤ (ramseyNumber H r : ℝ)

lemma partialSteinerTowerProblem_iff {k ℓ : ℕ} :
    PartialSteinerTowerProblem k ℓ ↔
      2 ≤ ℓ ∧ ℓ ≤ k ∧
        ∃ (r : ℕ) (c : ℝ) (n₀ : ℕ), 2 ≤ r ∧ 0 < c ∧
          ∀ ⦃n : ℕ⦄, n₀ ≤ n →
            ∃ H : UniformHypergraph k (Fin n),
              IsPartialSteinerSystem ℓ H ∧
              towerReal (k - 1) ((n : ℝ) ^ c) ≤ (ramseyNumber H r : ℝ) := Iff.rfl

/-- Resolution of `PartialSteinerTowerProblem k (k - 1)` for every $k \ge 3$ (with $r = 4$ colors)
by `thm_main`. -/
theorem partialSteinerTowerProblem_sub_one (k : ℕ) (hk : 3 ≤ k) :
    PartialSteinerTowerProblem k (k - 1) := by
  obtain ⟨c_k, h₀, hc_pos, hmain⟩ := thm_main k hk
  exact ⟨by omega, by omega, 4, c_k, h₀, by decide, hc_pos, hmain⟩

/-- Open problem on high-girth linear $3$-uniform hypergraphs: whether there exists a fixed number
of colors $r \ge 2$ such that for every girth bound $g$ and all sufficiently large $n$, there is a
linear $3$-uniform hypergraph $H$ on $n$ vertices of Berge girth at least $g$ whose $r$-color
Ramsey number is doubly exponential in a positive power of $n$. -/
def LargeGirthLinearThreeRamseyProblem : Prop :=
  ∃ r : ℕ, 2 ≤ r ∧
    ∀ g : ℕ, ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∃ H : UniformHypergraph 3 (Fin n),
          H.IsLinear ∧ (g : ℕ∞) ≤ H.toHypergraph.egirth ∧
          towerReal 2 ((n : ℝ) ^ c) ≤ (ramseyNumber H r : ℝ)

lemma largeGirthLinearThreeRamseyProblem_iff :
    LargeGirthLinearThreeRamseyProblem ↔
      ∃ r : ℕ, 2 ≤ r ∧
        ∀ g : ℕ, ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
          ∀ ⦃n : ℕ⦄, n₀ ≤ n →
            ∃ H : UniformHypergraph 3 (Fin n),
              H.IsLinear ∧ (g : ℕ∞) ≤ H.toHypergraph.egirth ∧
              towerReal 2 ((n : ℝ) ^ c) ≤ (ramseyNumber H r : ℝ) := Iff.rfl

/-- Every $k$-uniform hypergraph of Berge girth at least $3$ is linear. -/
theorem isLinear_of_three_le_egirth {k : ℕ} {V : Type*} {H : UniformHypergraph k V}
    (hg : (3 : ℕ∞) ≤ H.toHypergraph.egirth) : H.IsLinear :=
  UniformHypergraph.isLinear_toHypergraph_iff.mp (Hypergraph.three_le_egirth_iff_isLinear.mp hg)

/-- The $g = 3$ case of `LargeGirthLinearThreeRamseyProblem` holds unconditionally with $r = 4$
colors. -/
theorem exists_girth_three_linear_three_double_exp_ramsey :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
      ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        ∃ H : UniformHypergraph 3 (Fin n),
          H.IsLinear ∧ (3 : ℕ∞) ≤ H.toHypergraph.egirth ∧
          towerReal 2 ((n : ℝ) ^ c) ≤ (ramseyNumber H 4 : ℝ) := by
  obtain ⟨c, h₀, hc_pos, hlin⟩ := exists_linear_three_hypergraph_double_exp_ramsey
  refine ⟨c, h₀, hc_pos, fun n hn ↦ ?_⟩
  obtain ⟨H, hHlin, hR⟩ := hlin hn
  have heg : (3 : ℕ∞) ≤ H.toHypergraph.egirth :=
    Hypergraph.three_le_egirth_iff_isLinear.mpr
      (UniformHypergraph.isLinear_toHypergraph_iff.mpr hHlin)
  exact ⟨H, hHlin, heg, hR⟩

/-! ### Non-degenerate intended-domain inhabitation and non-vacuity checks -/

private lemma nat_add_one_le_two_pow {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    have h2 : 2 ≤ 2 ^ p := by
      calc
        2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
    calc
      p + 1 + 1 ≤ 2 ^ p + 2 ^ p := by omega
      _ = 2 ^ (p + 1) := by ring

private lemma lt_two_rpow_of_one_le {z : ℝ} (hz : 1 ≤ z) : z < (2 : ℝ) ^ z := by
  set zn : ℕ := ⌊z⌋₊
  have hzn1 : 1 ≤ zn := Nat.le_floor (by exact_mod_cast hz)
  have hzn_le : (zn : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hz_lt : z < (zn : ℝ) + 1 := Nat.lt_floor_add_one z
  have hnat : ((zn + 1 : ℕ) : ℝ) ≤ ((2 ^ zn : ℕ) : ℝ) := by
    exact_mod_cast nat_add_one_le_two_pow hzn1
  calc
    z < (zn : ℝ) + 1 := hz_lt
    _ = ((zn + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((2 ^ zn : ℕ) : ℝ) := hnat
    _ = (2 : ℝ) ^ (zn : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    _ ≤ (2 : ℝ) ^ z := Real.rpow_le_rpow_of_exponent_le one_le_two hzn_le

private lemma sq_le_two_pow {u : ℕ} (hu : 4 ≤ u) : u ^ 2 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ p _ ih =>
    have hlin : 2 * p + 1 ≤ p ^ 2 := by nlinarith
    calc
      (p + 1) ^ 2 = p ^ 2 + (2 * p + 1) := by ring
      _ ≤ 2 ^ p + 2 ^ p := by omega
      _ = 2 ^ (p + 1) := by ring

private lemma towerReal_le_of_le_height {m j : ℕ} {x : ℝ} (hmj : m ≤ j)
    (hx : 1 ≤ towerReal m x) : towerReal m x ≤ towerReal j x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmj
  clear hmj
  induction d with
  | zero => simp
  | succ r ihr =>
    rw [Nat.add_succ, towerReal_succ]
    exact ihr.trans (lt_two_rpow_of_one_le (hx.trans ihr)).le

/-- Joint intended-domain non-vacuity check: for every $k \ge 3$, `thm_main` produces a genuinely
non-empty partial Steiner $(k, k-1)$-system $H$ on $h > k$ vertices with at least one edge and
$4$-color Ramsey number strictly exceeding $h$. -/
theorem exists_nondegenerate_partialSteinerSystem_witness (k : ℕ) (hk : 3 ≤ k) :
    ∃ (h : ℕ) (H : UniformHypergraph k (Fin h)),
      k < h ∧
      H.edges.Nonempty ∧
      IsPartialSteinerSystem (k - 1) H ∧
      h < ramseyNumber H 4 := by
  obtain ⟨c_k, h₀, hc_pos, hmain⟩ := thm_main k hk
  let d : ℕ := ⌊1 / c_k⌋₊ + 1
  have hd1 : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le _)
  have hd_ne : d ≠ 0 := by omega
  have h1_lt_dc : 1 < (d : ℝ) * c_k := by
    have hlt : 1 / c_k < (d : ℝ) := by
      dsimp [d]
      push_cast
      exact Nat.lt_floor_add_one (1 / c_k)
    exact (div_lt_iff₀ hc_pos).mp hlt
  let u : ℕ := max d (max h₀ (k + 2))
  have hdu : d ≤ u := le_max_left _ _
  have hh₀u : h₀ ≤ u := (le_max_left h₀ (k + 2)).trans (le_max_right d _)
  have hk2u : k + 2 ≤ u := (le_max_right h₀ (k + 2)).trans (le_max_right d _)
  have hu4 : 4 ≤ u := by omega
  let h : ℕ := u ^ d
  have huh : u ≤ h := by
    calc
      u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ d := Nat.pow_le_pow_right (by omega) hd1
  have hh₀ : h₀ ≤ h := hh₀u.trans huh
  have hkh : k < h := by omega
  obtain ⟨H, hS, hR⟩ := hmain hh₀
  have hh_lt_twopow : h < 2 ^ (2 ^ u) := by
    have h1 : u ^ d < (2 ^ u) ^ d := Nat.pow_lt_pow_left Nat.lt_two_pow_self hd_ne
    have h2 : (2 ^ u) ^ d = 2 ^ (u * d) := (Nat.pow_mul 2 u d).symm
    have h3 : u * d ≤ 2 ^ u := by
      calc
        u * d ≤ u * u := Nat.mul_le_mul_left u hdu
        _ = u ^ 2 := (sq u).symm
        _ ≤ 2 ^ u := sq_le_two_pow hu4
    exact lt_of_lt_of_le (h2 ▸ h1) (Nat.pow_le_pow_right (by decide) h3)
  have hu_le_hc : (u : ℝ) ≤ (h : ℝ) ^ c_k := by
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := by positivity
    have hh_cast : (h : ℝ) = (u : ℝ) ^ (d : ℝ) := by
      dsimp [h]
      rw [Real.rpow_natCast]
      norm_cast
    calc
      (u : ℝ) = (u : ℝ) ^ (1 : ℝ) := (Real.rpow_one (u : ℝ)).symm
      _ ≤ (u : ℝ) ^ ((d : ℝ) * c_k) := Real.rpow_le_rpow_of_exponent_le hu1 h1_lt_dc.le
      _ = (h : ℝ) ^ c_k := by rw [hh_cast, ← Real.rpow_mul hu0]
  have ht2_eq : ((2 ^ (2 ^ u) : ℕ) : ℝ) = towerReal 2 (u : ℝ) := by
    rw [towerReal_succ, towerReal_succ, towerReal_zero, Real.rpow_natCast]
    have h2u : (2 : ℝ) ^ u = ((2 ^ u : ℕ) : ℝ) := by norm_cast
    rw [h2u, Real.rpow_natCast]
    norm_cast
  have ht2_le : towerReal 2 (u : ℝ) ≤ towerReal 2 ((h : ℝ) ^ c_k) := towerReal_mono 2 hu_le_hc
  have ht2_ge1 : (1 : ℝ) ≤ towerReal 2 ((h : ℝ) ^ c_k) := by
    have h2pos : (1 : ℝ) ≤ ((2 ^ (2 ^ u) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    linarith
  have htower_le : towerReal 2 ((h : ℝ) ^ c_k) ≤ towerReal (k - 1) ((h : ℝ) ^ c_k) :=
    towerReal_le_of_le_height (by omega) ht2_ge1
  have hh_lt_R : h < ramseyNumber H 4 := by
    have hh_lt_real : (h : ℝ) < ((2 ^ (2 ^ u) : ℕ) : ℝ) := by exact_mod_cast hh_lt_twopow
    exact Nat.cast_lt.mp (by linarith : (h : ℝ) < (ramseyNumber H 4 : ℝ))
  have hnonempty : H.edges.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hnot : ¬ Arrows h H 4 := (lt_ramseyNumber_iff (by decide)).mp hh_lt_R
    apply hnot
    rw [arrows_iff]
    intro c
    refine ⟨0, containsMonoCopy_iff.mpr ⟨Function.Embedding.refl (Fin h), ?_⟩⟩
    rw [isMonoCopy_iff]
    intro e he
    rw [hempty] at he
    exact absurd he (Finset.notMem_empty e)
  exact ⟨h, H, hkh, hnonempty, hS, hh_lt_R⟩

end Papers.arxiv_2603_06799

end

