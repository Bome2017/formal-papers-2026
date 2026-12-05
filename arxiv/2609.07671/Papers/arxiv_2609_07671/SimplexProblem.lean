module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2609_07671.Defs
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# OGM and OGM-G Parameters, H-Duality, and the Simplex Problem

Formalizes the scalar parameter recurrences, optimal rates, step-size matrices, cumulative
reversal H-duality, and simplex optimization problem underlying the minimax optimality and
uniqueness theory of OGM and OGM-G (`arXiv:2609.07671`):

1. **OGM scalar sequence and optimal rate**: auxiliary recurrence `ogmThetaAux`, finite-horizon
   sequence `ogmTheta`, positivity and quadratic equations (`eq:ogm-rate-recursion`), uniqueness
   of the positive solution, optimal rate `ogmRate`, and explicit `Θ(1 / N ^ 2)` bounds.
2. **OGM matrix, cumulative reversal H-duality, and OGM-G matrix**: `ogmMatrix` (`eq:ogm-W`),
   coordinate reversal `revMatrix`, bidiagonal difference operator `upperBidiagDiff`, cumulative
   reversal matrix `cumRevMatrix` (`S = P⁻ᵀ J`), H-dual involution `hDualMatrix`, and
   `ogmgMatrix`.
3. **The Simplex Problem and sequential stability**: canonical standard simplex `stdSimplexSet`,
   objective `simplexTerm` and `simplexObj`, optimal vector `ogmDeltaStar`, exact minimax value
   and uniqueness (`lem:ogm-simplex-prob`), and sequential stability on `stdSimplexSet` under
   standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_07671.ogmThetaAux`, `Papers.arxiv_2609_07671.ogmTheta`,
  `Papers.arxiv_2609_07671.ogmTheta_unique`, `Papers.arxiv_2609_07671.ogmRate`,
  `Papers.arxiv_2609_07671.ogmRate_isTheta`.
* `Papers.arxiv_2609_07671.ogmMatrix`, `Papers.arxiv_2609_07671.revMatrix`,
  `Papers.arxiv_2609_07671.upperBidiagDiff`, `Papers.arxiv_2609_07671.cumRevMatrix`,
  `Papers.arxiv_2609_07671.hDualMatrix`, `Papers.arxiv_2609_07671.ogmgMatrix`.
* `Papers.arxiv_2609_07671.stdSimplexSet`, `Papers.arxiv_2609_07671.simplexTerm`,
  `Papers.arxiv_2609_07671.simplexObj`, `Papers.arxiv_2609_07671.ogmDeltaStar`,
  `Papers.arxiv_2609_07671.simplex_chain_envelope`,
  `Papers.arxiv_2609_07671.sInf_simplexObj_eq_ogmRate`,
  `Papers.arxiv_2609_07671.simplexObj_le_ogmRate_iff`,
  `Papers.arxiv_2609_07671.tendsto_ogmDeltaStar_of_tendsto_simplexObj`,
  `Papers.arxiv_2609_07671.tendsto_ogmDeltaStar_of_simplexObj_le_tendsto`.

## Source correspondence

Formalizes results from `arXiv:2609.07671`:
* `contents/ogm.tex`: `ogmTheta`, `ogmRate`, `ogmMatrix`, `simplexTerm`,
  `simplexObj`, `ogmDeltaStar`, and Lemma 3.1.
* `contents/ogmg.tex` and `appendix/optimal_method_discovery.tex`: `revMatrix`,
  `upperBidiagDiff`, `cumRevMatrix`,
  `hDualMatrix`, and `ogmgMatrix`.
* `appendix/limiting_factors.tex`: compactness-uniqueness
  convergence `tendsto_ogmDeltaStar_of_tendsto_simplexObj` and
  `tendsto_ogmDeltaStar_of_simplexObj_le_tendsto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix Set Filter Asymptotics Convexity

/-! ### 1. OGM scalar sequence and optimal rate -/

section OGMParameters

/-- Auxiliary horizon-independent OGM sequence `θ_0 = 1`,
`θ_{k + 1} = (1 + √(1 + 4 θ_k^2)) / 2`. -/
noncomputable def ogmThetaAux : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * ogmThetaAux k ^ 2)) / 2

@[simp]
theorem ogmThetaAux_zero : ogmThetaAux 0 = 1 := by rfl

@[simp]
theorem ogmThetaAux_succ (k : ℕ) :
    ogmThetaAux (k + 1) = (1 + Real.sqrt (1 + 4 * ogmThetaAux k ^ 2)) / 2 := by rfl

/-- Every term of `ogmThetaAux` is at least `1`. -/
theorem ogmThetaAux_ge_one (k : ℕ) : 1 ≤ ogmThetaAux k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [ogmThetaAux_succ]
    have hsq : 1 ≤ Real.sqrt (1 + 4 * ogmThetaAux k ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg (ogmThetaAux k)]
    linarith

/-- Every term of `ogmThetaAux` is strictly positive. -/
theorem ogmThetaAux_pos (k : ℕ) : 0 < ogmThetaAux k :=
  lt_of_lt_of_le zero_lt_one (ogmThetaAux_ge_one k)

/-- Quadratic recurrence `θ_{k + 1}^2 - θ_{k + 1} - θ_k^2 = 0` for `ogmThetaAux`. -/
theorem ogmThetaAux_quad (k : ℕ) :
    ogmThetaAux (k + 1) ^ 2 - ogmThetaAux (k + 1) - ogmThetaAux k ^ 2 = 0 := by
  rw [ogmThetaAux_succ]
  set s := Real.sqrt (1 + 4 * ogmThetaAux k ^ 2)
  have hs : s ^ 2 = 1 + 4 * ogmThetaAux k ^ 2 := Real.sq_sqrt (by positivity)
  linarith [show ((1 + s) / 2) ^ 2 - (1 + s) / 2 - ogmThetaAux k ^ 2 =
    (s ^ 2 - (1 + 4 * ogmThetaAux k ^ 2)) / 4 by ring]

/-- Explicit linear lower bound `(k + 2) / 2 ≤ ogmThetaAux k`. -/
theorem ogmThetaAux_lower (k : ℕ) : ((k : ℝ) + 2) / 2 ≤ ogmThetaAux k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ogmThetaAux_succ, Nat.cast_succ]
    have hk0 : 0 ≤ ogmThetaAux k := (ogmThetaAux_pos k).le
    have hsq : 2 * ogmThetaAux k ≤ Real.sqrt (1 + 4 * ogmThetaAux k ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    linarith

/-- Explicit linear upper bound `ogmThetaAux k ≤ k + 1`. -/
theorem ogmThetaAux_upper (k : ℕ) : ogmThetaAux k ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ogmThetaAux_succ, Nat.cast_succ]
    have hk0 : 0 ≤ ogmThetaAux k := (ogmThetaAux_pos k).le
    have hsq : Real.sqrt (1 + 4 * ogmThetaAux k ^ 2) ≤ 2 * (k : ℝ) + 3 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith

/-- Finite-horizon OGM scalar sequence `(θ_0, …, θ_N)` (`eq:ogm-rate-recursion`), with terminal
boost `θ_N = (1 + √(1 + 8 θ_{N - 1}^2)) / 2` for `N ≥ 1` and `θ_0 = 1` when `N = 0`. -/
noncomputable def ogmTheta (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  if N = 0 then 1
  else if i.1 < N then ogmThetaAux i.1
  else (1 + Real.sqrt (1 + 8 * ogmThetaAux (N - 1) ^ 2)) / 2

theorem ogmTheta_def (N : ℕ) (i : Fin (N + 1)) :
    ogmTheta N i =
      if N = 0 then 1
      else if i.1 < N then ogmThetaAux i.1
      else (1 + Real.sqrt (1 + 8 * ogmThetaAux (N - 1) ^ 2)) / 2 := by rfl

@[simp]
theorem ogmTheta_zero_steps (i : Fin 1) : ogmTheta 0 i = 1 := by rfl

/-- For non-terminal indices `i.1 < N`, `ogmTheta N i` agrees with `ogmThetaAux i.1`. -/
theorem ogmTheta_of_lt {N : ℕ} {i : Fin (N + 1)} (hi : i.1 < N) :
    ogmTheta N i = ogmThetaAux i.1 := by
  have hN : N ≠ 0 := by omega
  simp [ogmTheta_def, hN, hi]

@[simp]
theorem ogmTheta_castSucc {N : ℕ} (k : Fin N) :
    ogmTheta N k.castSucc = ogmThetaAux k.1 :=
  ogmTheta_of_lt k.2

/-- Initial condition `θ_0 = 1` for `ogmTheta`. -/
@[simp]
theorem ogmTheta_zero (N : ℕ) : ogmTheta N 0 = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rfl
  · rw [ogmTheta_of_lt (by simpa using hN), Fin.val_zero, ogmThetaAux_zero]

/-- Terminal value `θ_N = (1 + √(1 + 8 θ_{N - 1}^2)) / 2` for `1 ≤ N`. -/
theorem ogmTheta_last {N : ℕ} (hN : 1 ≤ N) :
    ogmTheta N (Fin.last N) = (1 + Real.sqrt (1 + 8 * ogmThetaAux (N - 1) ^ 2)) / 2 := by
  have hN0 : N ≠ 0 := by omega
  simp [ogmTheta_def, hN0]

/-- Every entry of `ogmTheta N` is at least `1`. -/
theorem ogmTheta_ge_one (N : ℕ) (i : Fin (N + 1)) : 1 ≤ ogmTheta N i := by
  rw [ogmTheta_def]
  split_ifs with hN hi
  · exact le_rfl
  · exact ogmThetaAux_ge_one i.1
  · have hsq : 1 ≤ Real.sqrt (1 + 8 * ogmThetaAux (N - 1) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg (ogmThetaAux (N - 1))]
    linarith

/-- Every entry of `ogmTheta N` is strictly positive. -/
theorem ogmTheta_pos (N : ℕ) (i : Fin (N + 1)) : 0 < ogmTheta N i :=
  lt_of_lt_of_le zero_lt_one (ogmTheta_ge_one N i)

/-- Explicit recurrence formula for `ogmTheta N i` when `1 ≤ i.1 < N`. -/
theorem ogmTheta_eq_of_lt {N : ℕ} {i : Fin (N + 1)} (hi0 : 1 ≤ i.1) (hiN : i.1 < N) :
    ogmTheta N i =
      (1 + Real.sqrt (1 + 4 * ogmTheta N ⟨i.1 - 1, by omega⟩ ^ 2)) / 2 := by
  rw [ogmTheta_of_lt hiN, ogmTheta_of_lt (show i.1 - 1 < N by omega)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i.1 ≠ 0 by omega)
  simp [hk]

/-- Explicit terminal recurrence formula for `ogmTheta N (Fin.last N)` when `1 ≤ N`. -/
theorem ogmTheta_last_eq {N : ℕ} (hN : 1 ≤ N) :
    ogmTheta N (Fin.last N) =
      (1 + Real.sqrt (1 + 8 * ogmTheta N ⟨N - 1, by omega⟩ ^ 2)) / 2 := by
  rw [ogmTheta_last hN, ogmTheta_of_lt (show N - 1 < N by omega)]

/-- Interior quadratic equation `θ_i^2 - θ_i - θ_{i - 1}^2 = 0` (`eq:ogm-rate-recursion`) for
`1 ≤ i.1 < N`. -/
theorem ogmTheta_quad_lt {N : ℕ} {i : Fin (N + 1)} (hi0 : 1 ≤ i.1) (hiN : i.1 < N) :
    ogmTheta N i ^ 2 - ogmTheta N i - ogmTheta N ⟨i.1 - 1, by omega⟩ ^ 2 = 0 := by
  rw [ogmTheta_of_lt hiN, ogmTheta_of_lt (show i.1 - 1 < N by omega)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i.1 ≠ 0 by omega)
  simpa [hk] using ogmThetaAux_quad k

/-- `Fin.succ` / `Fin.castSucc` form of the interior quadratic equation
`θ_{k + 1}^2 - θ_{k + 1} - θ_k^2 = 0` for `k.succ < Fin.last N`. -/
theorem ogmTheta_quad_succ {N : ℕ} {k : Fin N} (hk : k.succ < Fin.last N) :
    ogmTheta N k.succ ^ 2 - ogmTheta N k.succ - ogmTheta N k.castSucc ^ 2 = 0 := by
  have hkN : (k.succ : Fin (N + 1)).1 < N := Fin.lt_def.mp hk
  rw [ogmTheta_of_lt hkN, ogmTheta_castSucc, Fin.val_succ]
  exact ogmThetaAux_quad k.1

/-- Terminal quadratic equation `θ_N^2 - θ_N - 2 θ_{N - 1}^2 = 0` (`eq:ogm-rate-recursion`) for
`1 ≤ N`. -/
theorem ogmTheta_quad_last {N : ℕ} (hN : 1 ≤ N) :
    ogmTheta N (Fin.last N) ^ 2 - ogmTheta N (Fin.last N) -
      2 * ogmTheta N ⟨N - 1, by omega⟩ ^ 2 = 0 := by
  rw [ogmTheta_last_eq hN]
  set x := ogmTheta N ⟨N - 1, by omega⟩
  set s := Real.sqrt (1 + 8 * x ^ 2)
  have hs : s ^ 2 = 1 + 8 * x ^ 2 := Real.sq_sqrt (by positivity)
  linarith [show ((1 + s) / 2) ^ 2 - (1 + s) / 2 - 2 * x ^ 2 =
    (s ^ 2 - (1 + 8 * x ^ 2)) / 4 by ring]

private lemma pos_root_unique_of_quad {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (hxq : x ^ 2 - x - c = 0) (hyq : y ^ 2 - y - c = 0) : x = y := by
  have hx1 : 1 < x := by nlinarith
  have hdiff : (x - y) * (x + y - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with hxy | hsum
  · linarith
  · linarith

/-- `ogmTheta N` is the unique positive sequence satisfying `θ_0 = 1` and the interior and
terminal quadratic equations in `eq:ogm-rate-recursion`. -/
theorem ogmTheta_unique {N : ℕ} (hN : 1 ≤ N) {θ : Fin (N + 1) → ℝ}
    (hpos : ∀ i, 0 < θ i) (h0 : θ 0 = 1)
    (hquad : ∀ k : Fin N, k.succ < Fin.last N →
      θ k.succ ^ 2 - θ k.succ - θ k.castSucc ^ 2 = 0)
    (hlast : θ (Fin.last N) ^ 2 - θ (Fin.last N) - 2 * θ ⟨N - 1, by omega⟩ ^ 2 = 0) :
    θ = ogmTheta N := by
  have hlt : ∀ m (hm : m < N), θ ⟨m, by omega⟩ = ogmTheta N ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      change θ 0 = ogmTheta N 0
      rw [h0, ogmTheta_zero]
    | succ m ih =>
      intro hm
      let k : Fin N := ⟨m, by omega⟩
      have hk : k.succ < Fin.last N := Fin.lt_def.mpr hm
      have hprev : θ k.castSucc = ogmTheta N k.castSucc := ih (by omega)
      have hq1 : θ k.succ ^ 2 - θ k.succ - ogmTheta N k.castSucc ^ 2 = 0 := by
        rw [← hprev]; exact hquad k hk
      have hq2 := ogmTheta_quad_succ hk
      exact pos_root_unique_of_quad (hpos k.succ) (ogmTheta_pos N k.succ)
        (sq_pos_of_pos (ogmTheta_pos N k.castSucc)) hq1 hq2
  ext ⟨m, hm⟩
  by_cases hmN : m < N
  · exact hlt m hmN
  · have hmEq : (⟨m, hm⟩ : Fin (N + 1)) = Fin.last N := by ext; simp; omega
    rw [hmEq]
    have hprev : θ ⟨N - 1, by omega⟩ = ogmTheta N ⟨N - 1, by omega⟩ := hlt (N - 1) (by omega)
    have hq1 :
        θ (Fin.last N) ^ 2 - θ (Fin.last N) - 2 * ogmTheta N ⟨N - 1, by omega⟩ ^ 2 = 0 := by
      rw [← hprev]; exact hlast
    have hq2 := ogmTheta_quad_last hN
    have hc : 0 < 2 * ogmTheta N ⟨N - 1, by omega⟩ ^ 2 := by
      have := ogmTheta_pos N ⟨N - 1, by omega⟩; positivity
    exact pos_root_unique_of_quad (hpos _) (ogmTheta_pos N _) hc hq1 hq2

/-- Optimal OGM convergence rate `r_{\mathtt{OGM}}(N) = 1 / θ_N^2`. -/
noncomputable def ogmRate (N : ℕ) : ℝ :=
  1 / ogmTheta N (Fin.last N) ^ 2

theorem ogmRate_def (N : ℕ) : ogmRate N = 1 / ogmTheta N (Fin.last N) ^ 2 := by rfl

@[simp]
theorem ogmRate_zero : ogmRate 0 = 1 := by
  simp [ogmRate_def, Fin.last]

/-- `ogmRate N` is strictly positive for every `N`. -/
theorem ogmRate_pos (N : ℕ) : 0 < ogmRate N := by
  rw [ogmRate_def]
  have := ogmTheta_pos N (Fin.last N)
  positivity

/-- `√(ogmRate N) = 1 / θ_N`. -/
@[simp]
theorem sqrt_ogmRate (N : ℕ) : Real.sqrt (ogmRate N) = 1 / ogmTheta N (Fin.last N) := by
  rw [ogmRate_def, one_div, Real.sqrt_inv, Real.sqrt_sq (ogmTheta_pos N (Fin.last N)).le, one_div]

/-- Explicit linear lower bound `(N + 2) / 2 ≤ θ_N` for `1 ≤ N`. -/
theorem ogmTheta_last_lower {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) + 2) / 2 ≤ ogmTheta N (Fin.last N) := by
  rw [ogmTheta_last hN]
  have hlow := ogmThetaAux_lower (N - 1)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
  rw [hcast] at hlow
  have hsq : (N : ℝ) + 1 ≤ Real.sqrt (1 + 8 * ogmThetaAux (N - 1) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [ogmThetaAux_pos (N - 1)]
  linarith

/-- Explicit linear upper bound `θ_N ≤ 2 N` for `1 ≤ N`. -/
theorem ogmTheta_last_upper {N : ℕ} (hN : 1 ≤ N) :
    ogmTheta N (Fin.last N) ≤ 2 * (N : ℝ) := by
  rw [ogmTheta_last hN]
  have hup := ogmThetaAux_upper (N - 1)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN]
  rw [hcast] at hup
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : Real.sqrt (1 + 8 * ogmThetaAux (N - 1) ^ 2) ≤ 3 * (N : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [ogmThetaAux_pos (N - 1)]
  linarith

/-- Explicit lower bound `1 / (4 N^2) ≤ ogmRate N` for `1 ≤ N` (tight at `N = 1`). -/
theorem ogmRate_lower {N : ℕ} (hN : 1 ≤ N) :
    1 / (4 * (N : ℝ) ^ 2) ≤ ogmRate N := by
  rw [ogmRate_def]
  have hθpos : 0 < ogmTheta N (Fin.last N) := ogmTheta_pos N (Fin.last N)
  have hup : ogmTheta N (Fin.last N) ≤ 2 * (N : ℝ) := ogmTheta_last_upper hN
  have hsq : ogmTheta N (Fin.last N) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by positivity) hsq

/-- Explicit upper bound `ogmRate N ≤ 4 / N^2` for `1 ≤ N`. -/
theorem ogmRate_upper {N : ℕ} (hN : 1 ≤ N) :
    ogmRate N ≤ 4 / (N : ℝ) ^ 2 := by
  rw [ogmRate_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlow : (N : ℝ) / 2 ≤ ogmTheta N (Fin.last N) := by
    linarith [ogmTheta_last_lower hN]
  have hsq : (N : ℝ) ^ 2 / 4 ≤ ogmTheta N (Fin.last N) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (sq_pos_of_pos (ogmTheta_pos N _)) (sq_pos_of_pos hNpos)]
  linarith

/-- The optimal OGM rate satisfies `ogmRate =Θ[atTop] (fun N ↦ 1 / N^2)`. -/
theorem ogmRate_isTheta :
    ogmRate =Θ[Filter.atTop] (fun N : ℕ ↦ 1 / (N : ℝ) ^ 2) := by
  refine ⟨IsBigO.of_bound 4 ?_, IsBigO.of_bound 4 ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (ogmRate_pos N).le, Real.norm_of_nonneg hN0]
    have hup := ogmRate_upper hN
    have hrew : 4 / (N : ℝ) ^ 2 = 4 * (1 / (N : ℝ) ^ 2) := by ring
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 := by positivity
    rw [Real.norm_of_nonneg hN0, Real.norm_of_nonneg (ogmRate_pos N).le]
    have hlow := ogmRate_lower hN
    have hrew : 4 * (1 / (4 * (N : ℝ) ^ 2)) = 1 / (N : ℝ) ^ 2 := by ring
    linarith

end OGMParameters

/-! ### 2. OGM matrix, cumulative reversal H-duality, and OGM-G matrix -/

section OGMMathAndHDuality

/-- The OGM fixed-step matrix `W_{\mathtt{OGM}}` (`eq:ogm-W`). -/
noncomputable def ogmMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun n i ↦
    if n = i then 1
    else if i < n then
      if n < Fin.last N then
        ogmTheta N i ^ 2 / ogmTheta N n ^ 2 +
          2 * ogmTheta N i * (1 - ogmTheta N i ^ 2 / ogmTheta N n ^ 2)
      else
        2 * ogmTheta N i ^ 2 / ogmTheta N (Fin.last N) ^ 2 +
          2 * ogmTheta N i * (1 - 2 * ogmTheta N i ^ 2 / ogmTheta N (Fin.last N) ^ 2)
    else 0

theorem ogmMatrix_def (N : ℕ) :
    ogmMatrix N = Matrix.of fun n i ↦
      if n = i then 1
      else if i < n then
        if n < Fin.last N then
          ogmTheta N i ^ 2 / ogmTheta N n ^ 2 +
            2 * ogmTheta N i * (1 - ogmTheta N i ^ 2 / ogmTheta N n ^ 2)
        else
          2 * ogmTheta N i ^ 2 / ogmTheta N (Fin.last N) ^ 2 +
            2 * ogmTheta N i * (1 - 2 * ogmTheta N i ^ 2 / ogmTheta N (Fin.last N) ^ 2)
      else 0 := by rfl

@[simp]
theorem ogmMatrix_apply_diag (N : ℕ) (n : Fin (N + 1)) : ogmMatrix N n n = 1 := by
  simp [ogmMatrix_def]

theorem ogmMatrix_apply_of_lt {N : ℕ} {n i : Fin (N + 1)} (h : n < i) :
    ogmMatrix N n i = 0 := by
  have hne : n ≠ i := h.ne
  have hnot : ¬ i < n := not_lt_of_gt h
  simp [ogmMatrix_def, hne, hnot]

theorem ogmMatrix_apply_lt_lt {N : ℕ} {n i : Fin (N + 1)} (hin : i < n) (hn : n < Fin.last N) :
    ogmMatrix N n i =
      ogmTheta N i ^ 2 / ogmTheta N n ^ 2 +
        2 * ogmTheta N i * (1 - ogmTheta N i ^ 2 / ogmTheta N n ^ 2) := by
  have hne : n ≠ i := hin.ne'
  simp [ogmMatrix_def, hne, hin, hn]

theorem ogmMatrix_apply_last_of_lt {N : ℕ} {i : Fin (N + 1)} (hi : i < Fin.last N) :
    ogmMatrix N (Fin.last N) i =
      2 * ogmTheta N i ^ 2 / ogmTheta N (Fin.last N) ^ 2 +
        2 * ogmTheta N i * (1 - 2 * ogmTheta N i ^ 2 / ogmTheta N (Fin.last N) ^ 2) := by
  have hne : Fin.last N ≠ i := hi.ne'
  simp [ogmMatrix_def, hne, hi]

/-- `ogmMatrix N` is unit lower triangular. -/
theorem ogmMatrix_isUnitLowerTriangular (N : ℕ) : (ogmMatrix N).IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def]
  exact ⟨fun _ _ h ↦ ogmMatrix_apply_of_lt h, ogmMatrix_apply_diag N⟩

/-- `ogmMatrix N` belongs to `fixedStepMethods N`. -/
theorem ogmMatrix_mem_fixedStepMethods (N : ℕ) : ogmMatrix N ∈ fixedStepMethods N :=
  mem_fixedStepMethods_iff.mpr (ogmMatrix_isUnitLowerTriangular N)

/-- Coordinate-reversal permutation matrix `J` on `Fin (N + 1)` (`J_{i, j} = 1` iff `j = i.rev`). -/
def revMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ if j = i.rev then 1 else 0

theorem revMatrix_def (N : ℕ) :
    revMatrix N = Matrix.of fun i j ↦ if j = i.rev then 1 else 0 := by rfl

@[simp]
theorem revMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    revMatrix N i j = if j = i.rev then 1 else 0 := by rfl

theorem revMatrix_isSymm (N : ℕ) : (revMatrix N).IsSymm := by
  ext i j
  simp only [transpose_apply, revMatrix_apply]
  have : (i = j.rev) ↔ (j = i.rev) :=
    ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp [this]

@[simp]
theorem revMatrix_transpose (N : ℕ) : (revMatrix N)ᵀ = revMatrix N :=
  revMatrix_isSymm N

@[simp]
theorem revMatrix_mul_apply {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (i j : Fin (N + 1)) :
    (revMatrix N * A) i j = A i.rev j := by
  simp [Matrix.mul_apply]

@[simp]
theorem mul_revMatrix_apply {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (i j : Fin (N + 1)) :
    (A * revMatrix N) i j = A i j.rev := by
  have hrew : ∀ k : Fin (N + 1), (j = k.rev) ↔ (k = j.rev) :=
    fun k ↦ ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
  simp [Matrix.mul_apply, hrew]

@[simp]
theorem revMatrix_mul_self (N : ℕ) : revMatrix N * revMatrix N = 1 := by
  ext i j
  rw [revMatrix_mul_apply, revMatrix_apply, Matrix.one_apply, Fin.rev_rev]
  simp [eq_comm]

/-- Unit upper bidiagonal difference matrix `P` with `1` on the diagonal and `-1` on the first
superdiagonal (`subsec:discovering-ogmg`). -/
def upperBidiagDiff (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.1 + 1 = j.1 then -1 else 0

theorem upperBidiagDiff_def (N : ℕ) :
    upperBidiagDiff N =
      Matrix.of fun i j ↦ if i = j then 1 else if i.1 + 1 = j.1 then -1 else 0 := by rfl

@[simp]
theorem upperBidiagDiff_apply (N : ℕ) (i j : Fin (N + 1)) :
    upperBidiagDiff N i j = if i = j then 1 else if i.1 + 1 = j.1 then -1 else 0 := by rfl

theorem upperBidiagDiff_isUpperUnitriangular (N : ℕ) :
    (upperBidiagDiff N).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun _ ↦ by simp⟩
  have hlt : j < i := hij
  have hne : i ≠ j := hlt.ne'
  have hns : i.1 + 1 ≠ j.1 := by have := Fin.lt_def.mp hlt; omega
  simp [hne, hns]

theorem upperBidiagDiff_transpose_isUnitLowerTriangular (N : ℕ) :
    (upperBidiagDiff N)ᵀ.IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def]
  have hU := upperBidiagDiff_isUpperUnitriangular N
  exact ⟨fun i j hij ↦ hU.isUpperTriangular hij, fun i ↦ hU.apply_diag i⟩

private def upperTriOnes (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

private lemma upperTriOnes_transpose_isUnitLowerTriangular (N : ℕ) :
    (upperTriOnes N)ᵀ.IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun _ ↦ by simp [upperTriOnes]⟩
  have hlt : i < j := hij
  have hnot : ¬ j ≤ i := not_le_of_gt hlt
  simp [upperTriOnes, hnot]

private lemma upperBidiagDiff_mul_upperTriOnes (N : ℕ) :
    upperBidiagDiff N * upperTriOnes N = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i.1 < N
  · have hi'lt : i.1 + 1 < N + 1 := by omega
    let i' : Fin (N + 1) := ⟨i.1 + 1, hi'lt⟩
    have hi'val : i'.1 = i.1 + 1 := rfl
    have hne : i ≠ i' := by intro h; have := congrArg Fin.val h; omega
    have hpair : ({i, i'} : Finset (Fin (N + 1))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair]
    · rw [Finset.sum_pair hne]
      have h1 : upperBidiagDiff N i i = 1 := by simp
      have h2 : upperBidiagDiff N i i' = -1 := by simp [hne, hi'val]
      rw [h1, h2]
      simp only [upperTriOnes, Matrix.of_apply, one_mul, neg_one_mul, Fin.le_iff_val_le_val,
        Fin.ext_iff, hi'val]
      split_ifs <;> (try omega) <;> ring
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : i ≠ j := Ne.symm hj.1
      have h2 : i.1 + 1 ≠ j.1 := by
        intro h; apply hj.2; ext; exact h.symm
      simp [h1, h2]
  · have hiEq : i = Fin.last N := by ext; simp; omega
    subst hiEq
    rw [Finset.sum_eq_single (Fin.last N)]
    · simp only [upperBidiagDiff_apply, ↓reduceIte, one_mul, upperTriOnes, Matrix.of_apply,
        Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_last]
      have hk := k.2
      split_ifs <;> first | rfl | omega
    · intro j _ hj
      have h1 : Fin.last N ≠ j := hj.symm
      simp only [upperBidiagDiff_apply, h1, ↓reduceIte, Fin.val_last]
      have := j.2
      split_ifs <;> first | omega | ring
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma upperBidiagDiff_inv_eq_upperTriOnes (N : ℕ) :
    (upperBidiagDiff N)⁻¹ = upperTriOnes N := by
  have hdet : IsUnit (upperBidiagDiff N).det :=
    (upperBidiagDiff_isUpperUnitriangular N).isUnit_det
  calc
    (upperBidiagDiff N)⁻¹
      = (upperBidiagDiff N)⁻¹ * (upperBidiagDiff N * upperTriOnes N) := by
          rw [upperBidiagDiff_mul_upperTriOnes, Matrix.mul_one]
    _ = ((upperBidiagDiff N)⁻¹ * upperBidiagDiff N) * upperTriOnes N := by
          rw [Matrix.mul_assoc]
    _ = upperTriOnes N := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma upperTriOnes_mul_upperBidiagDiff (N : ℕ) :
    upperTriOnes N * upperBidiagDiff N = 1 := by
  rw [← upperBidiagDiff_inv_eq_upperTriOnes]
  exact Matrix.nonsing_inv_mul _ (upperBidiagDiff_isUpperUnitriangular N).isUnit_det

theorem isUnit_upperBidiagDiff (N : ℕ) : IsUnit (upperBidiagDiff N) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (upperBidiagDiff_isUpperUnitriangular N).isUnit_det

/-- The inverse of `upperBidiagDiff N` is the upper-triangular all-ones matrix. -/
theorem upperBidiagDiff_inv_apply (N : ℕ) (i j : Fin (N + 1)) :
    (upperBidiagDiff N)⁻¹ i j = if i ≤ j then 1 else 0 := by
  rw [upperBidiagDiff_inv_eq_upperTriOnes]
  rfl

/-- Commutation relation `J Pᵀ = P J` (`subsec:discovering-ogmg`). -/
theorem revMatrix_mul_upperBidiagDiff_transpose (N : ℕ) :
    revMatrix N * (upperBidiagDiff N)ᵀ = upperBidiagDiff N * revMatrix N := by
  ext i j
  rw [revMatrix_mul_apply, mul_revMatrix_apply, transpose_apply,
    upperBidiagDiff_apply, upperBidiagDiff_apply]
  simp only [Fin.ext_iff, Fin.val_rev]
  have hi := i.2
  have hj := j.2
  split_ifs <;> first | rfl | omega

/-- Cumulative reversal matrix `S` (`S_{i, j} = 1` if `N ≤ i + j`, else `0`). -/
def cumRevMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ if N ≤ i.1 + j.1 then 1 else 0

theorem cumRevMatrix_def (N : ℕ) :
    cumRevMatrix N = Matrix.of fun i j ↦ if N ≤ i.1 + j.1 then 1 else 0 := by rfl

@[simp]
theorem cumRevMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    cumRevMatrix N i j = if N ≤ i.1 + j.1 then 1 else 0 := by rfl

/-- `cumRevMatrix N` is symmetric. -/
theorem cumRevMatrix_isSymm (N : ℕ) : (cumRevMatrix N).IsSymm := by
  ext i j
  simp [Nat.add_comm]

@[simp]
theorem cumRevMatrix_transpose (N : ℕ) : (cumRevMatrix N)ᵀ = cumRevMatrix N :=
  cumRevMatrix_isSymm N

private lemma cumRevMatrix_eq_upperTriOnes_transpose_mul_revMatrix (N : ℕ) :
    cumRevMatrix N = (upperTriOnes N)ᵀ * revMatrix N := by
  ext i j
  rw [mul_revMatrix_apply, transpose_apply, cumRevMatrix_apply]
  simp only [upperTriOnes, Matrix.of_apply, Fin.le_iff_val_le_val, Fin.val_rev]
  have hj := j.2
  split_ifs <;> first | rfl | omega

/-- Factorization `S = P⁻ᵀ J` (`subsec:discovering-ogmg`). -/
theorem cumRevMatrix_eq_upperBidiagDiff_inv_transpose_mul_revMatrix (N : ℕ) :
    cumRevMatrix N = ((upperBidiagDiff N)⁻¹)ᵀ * revMatrix N := by
  rw [upperBidiagDiff_inv_eq_upperTriOnes, cumRevMatrix_eq_upperTriOnes_transpose_mul_revMatrix]

private lemma cumRevMatrix_mul_revMatrix_mul_upperBidiagDiff_transpose (N : ℕ) :
    cumRevMatrix N * (revMatrix N * (upperBidiagDiff N)ᵀ) = 1 := by
  calc
    cumRevMatrix N * (revMatrix N * (upperBidiagDiff N)ᵀ)
      = (upperTriOnes N)ᵀ * ((revMatrix N * revMatrix N) * (upperBidiagDiff N)ᵀ) := by
          rw [cumRevMatrix_eq_upperTriOnes_transpose_mul_revMatrix]
          simp only [Matrix.mul_assoc]
    _ = (upperTriOnes N)ᵀ * (upperBidiagDiff N)ᵀ := by rw [revMatrix_mul_self, Matrix.one_mul]
    _ = (upperBidiagDiff N * upperTriOnes N)ᵀ := by rw [Matrix.transpose_mul]
    _ = 1 := by rw [upperBidiagDiff_mul_upperTriOnes, Matrix.transpose_one]

private lemma revMatrix_mul_upperBidiagDiff_transpose_mul_cumRevMatrix (N : ℕ) :
    (revMatrix N * (upperBidiagDiff N)ᵀ) * cumRevMatrix N = 1 := by
  calc
    (revMatrix N * (upperBidiagDiff N)ᵀ) * cumRevMatrix N
      = revMatrix N * ((upperBidiagDiff N)ᵀ * (upperTriOnes N)ᵀ) * revMatrix N := by
          rw [cumRevMatrix_eq_upperTriOnes_transpose_mul_revMatrix]
          simp only [Matrix.mul_assoc]
    _ = revMatrix N * (upperTriOnes N * upperBidiagDiff N)ᵀ * revMatrix N := by
          rw [Matrix.transpose_mul]
    _ = revMatrix N * revMatrix N := by
          rw [upperTriOnes_mul_upperBidiagDiff, Matrix.transpose_one, Matrix.mul_one]
    _ = 1 := revMatrix_mul_self N

/-- `cumRevMatrix N` is invertible as a matrix. -/
theorem isUnit_cumRevMatrix (N : ℕ) : IsUnit (cumRevMatrix N) :=
  ⟨⟨cumRevMatrix N, revMatrix N * (upperBidiagDiff N)ᵀ,
    cumRevMatrix_mul_revMatrix_mul_upperBidiagDiff_transpose N,
    revMatrix_mul_upperBidiagDiff_transpose_mul_cumRevMatrix N⟩, rfl⟩

/-- `cumRevMatrix N` has unit determinant. -/
theorem isUnit_det_cumRevMatrix (N : ℕ) : IsUnit (cumRevMatrix N).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cumRevMatrix N)

@[simp]
theorem cumRevMatrix_mul_inv (N : ℕ) : cumRevMatrix N * (cumRevMatrix N)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_cumRevMatrix N)

@[simp]
theorem cumRevMatrix_inv_mul (N : ℕ) : (cumRevMatrix N)⁻¹ * cumRevMatrix N = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_cumRevMatrix N)

/-- Explicit inverse factorization `S⁻¹ = J Pᵀ`. -/
theorem cumRevMatrix_inv_eq_revMatrix_mul_upperBidiagDiff_transpose (N : ℕ) :
    (cumRevMatrix N)⁻¹ = revMatrix N * (upperBidiagDiff N)ᵀ :=
  Matrix.inv_eq_right_inv (cumRevMatrix_mul_revMatrix_mul_upperBidiagDiff_transpose N)

/-- Explicit inverse factorization `S⁻¹ = P J`. -/
theorem cumRevMatrix_inv_eq_upperBidiagDiff_mul_revMatrix (N : ℕ) :
    (cumRevMatrix N)⁻¹ = upperBidiagDiff N * revMatrix N := by
  rw [cumRevMatrix_inv_eq_revMatrix_mul_upperBidiagDiff_transpose,
    revMatrix_mul_upperBidiagDiff_transpose]

/-- Explicit entrywise formula for `(cumRevMatrix N)⁻¹`. -/
theorem cumRevMatrix_inv_apply (N : ℕ) (i j : Fin (N + 1)) :
    (cumRevMatrix N)⁻¹ i j =
      if i.1 + j.1 = N then 1 else if i.1 + j.1 + 1 = N then -1 else 0 := by
  rw [cumRevMatrix_inv_eq_upperBidiagDiff_mul_revMatrix, mul_revMatrix_apply,
    upperBidiagDiff_apply]
  simp only [Fin.ext_iff, Fin.val_rev]
  have hj := j.2
  split_ifs <;> first | rfl | omega

theorem cumRevMatrix_inv_isSymm (N : ℕ) : ((cumRevMatrix N)⁻¹).IsSymm := by
  ext i j
  simp only [transpose_apply, cumRevMatrix_inv_apply, Nat.add_comm]

@[simp]
theorem cumRevMatrix_inv_transpose (N : ℕ) : ((cumRevMatrix N)⁻¹)ᵀ = (cumRevMatrix N)⁻¹ :=
  cumRevMatrix_inv_isSymm N

/-- The H-dual `Ŵ = S Wᵀ S⁻¹` of a step matrix `W` (`sec:ogmg`). -/
noncomputable def hDualMatrix {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  cumRevMatrix N * Wᵀ * (cumRevMatrix N)⁻¹

theorem hDualMatrix_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    hDualMatrix W = cumRevMatrix N * Wᵀ * (cumRevMatrix N)⁻¹ := by rfl

private lemma revMatrix_conj_transpose_isUnitLowerTriangular {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    (revMatrix N * Wᵀ * revMatrix N).IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [mul_revMatrix_apply, revMatrix_mul_apply, transpose_apply]
    exact hW.apply_of_lt (Fin.rev_lt_rev.mpr hij)
  · rw [mul_revMatrix_apply, revMatrix_mul_apply, transpose_apply]
    exact hW.apply_diag i.rev

/-- H-duality preserves unit lower triangularity. -/
theorem hDualMatrix_isUnitLowerTriangular {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    (hDualMatrix W).IsUnitLowerTriangular := by
  have hfac : hDualMatrix W =
      (upperTriOnes N)ᵀ * (revMatrix N * Wᵀ * revMatrix N) * (upperBidiagDiff N)ᵀ := by
    rw [hDualMatrix_def, cumRevMatrix_inv_eq_revMatrix_mul_upperBidiagDiff_transpose,
      cumRevMatrix_eq_upperTriOnes_transpose_mul_revMatrix]
    simp only [Matrix.mul_assoc]
  rw [hfac]
  exact ((upperTriOnes_transpose_isUnitLowerTriangular N).mul
    (revMatrix_conj_transpose_isUnitLowerTriangular hW)).mul
      (upperBidiagDiff_transpose_isUnitLowerTriangular N)

/-- H-duality maps `fixedStepMethods N` into itself. -/
theorem hDualMatrix_mem_fixedStepMethods {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W ∈ fixedStepMethods N) :
    hDualMatrix W ∈ fixedStepMethods N :=
  mem_fixedStepMethods_iff.mpr (hDualMatrix_isUnitLowerTriangular (mem_fixedStepMethods_iff.mp hW))

/-- H-duality `W ↦ S Wᵀ S⁻¹` is an involution. -/
@[simp]
theorem hDualMatrix_involutive {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    hDualMatrix (hDualMatrix W) = W := by
  rw [hDualMatrix_def, hDualMatrix_def]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, cumRevMatrix_transpose,
    cumRevMatrix_inv_transpose]
  calc
    cumRevMatrix N * ((cumRevMatrix N)⁻¹ * (W * cumRevMatrix N)) * (cumRevMatrix N)⁻¹
      = (cumRevMatrix N * (cumRevMatrix N)⁻¹) * W * (cumRevMatrix N * (cumRevMatrix N)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = W := by simp

/-- The OGM-G fixed-step matrix `W_{\mathtt{OGM-G}} = S W_{\mathtt{OGM}}ᵀ S⁻¹` (`sec:ogmg`). -/
noncomputable def ogmgMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  hDualMatrix (ogmMatrix N)

theorem ogmgMatrix_def (N : ℕ) : ogmgMatrix N = hDualMatrix (ogmMatrix N) := by rfl

/-- `ogmgMatrix N` is unit lower triangular. -/
theorem ogmgMatrix_isUnitLowerTriangular (N : ℕ) : (ogmgMatrix N).IsUnitLowerTriangular :=
  hDualMatrix_isUnitLowerTriangular (ogmMatrix_isUnitLowerTriangular N)

/-- `ogmgMatrix N` belongs to `fixedStepMethods N`. -/
theorem ogmgMatrix_mem_fixedStepMethods (N : ℕ) : ogmgMatrix N ∈ fixedStepMethods N :=
  mem_fixedStepMethods_iff.mpr (ogmgMatrix_isUnitLowerTriangular N)

/-- The H-dual of `ogmgMatrix N` is `ogmMatrix N`. -/
@[simp]
theorem hDualMatrix_ogmgMatrix (N : ℕ) : hDualMatrix (ogmgMatrix N) = ogmMatrix N :=
  hDualMatrix_involutive (ogmMatrix N)

end OGMMathAndHDuality

/-! ### 3. The Simplex Problem and sequential stability -/

section SimplexProblem

/-- The standard probability simplex `Δ_{N + 1} ⊆ ℝ^{N + 1}`, realized canonically as the
weight-vector image of `Convexity.StdSimplex ℝ (Fin (N + 1))`. -/
def stdSimplexSet (N : ℕ) : Set (Fin (N + 1) → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin (N + 1)) ↦ ⇑t.weights

theorem stdSimplexSet_def (N : ℕ) :
    stdSimplexSet N = Set.range fun t : Convexity.StdSimplex ℝ (Fin (N + 1)) ↦ ⇑t.weights := by rfl

@[simp]
theorem mem_stdSimplexSet_iff {N : ℕ} {δ : Fin (N + 1) → ℝ} :
    δ ∈ stdSimplexSet N ↔ (∀ i, 0 ≤ δ i) ∧ ∑ i, δ i = 1 := by
  rw [stdSimplexSet_def, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- `stdSimplexSet N` is compact in `Fin (N + 1) → ℝ`. -/
theorem isCompact_stdSimplexSet (N : ℕ) : IsCompact (stdSimplexSet N) := by
  rw [stdSimplexSet_def]
  exact isCompact_range
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (N + 1))).continuous

/-- The `i`-th term in the finite maximum defining `Φ(δ)` (`lem:ogm-simplex-prob`), using
`0 / 0 = 0` when `∑_{j ≤ i} δ_j = 0`. -/
noncomputable def simplexTerm {N : ℕ} (δ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  if i < Fin.last N then δ i ^ 2 / (2 * ∑ j ∈ Finset.Iic i, δ j) else δ (Fin.last N) ^ 2

theorem simplexTerm_def {N : ℕ} (δ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    simplexTerm δ i =
      if i < Fin.last N then δ i ^ 2 / (2 * ∑ j ∈ Finset.Iic i, δ j)
      else δ (Fin.last N) ^ 2 := by rfl

theorem simplexTerm_of_lt {N : ℕ} (δ : Fin (N + 1) → ℝ) {i : Fin (N + 1)} (hi : i < Fin.last N) :
    simplexTerm δ i = δ i ^ 2 / (2 * ∑ j ∈ Finset.Iic i, δ j) := by
  simp [simplexTerm_def, hi]

@[simp]
theorem simplexTerm_last {N : ℕ} (δ : Fin (N + 1) → ℝ) :
    simplexTerm δ (Fin.last N) = δ (Fin.last N) ^ 2 := by
  simp [simplexTerm_def]

/-- The simplex objective `Φ(δ) = max_{0 ≤ i ≤ N} simplexTerm δ i` (`lem:ogm-simplex-prob`). -/
noncomputable def simplexObj {N : ℕ} (δ : Fin (N + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (simplexTerm δ)

theorem simplexObj_def {N : ℕ} (δ : Fin (N + 1) → ℝ) :
    simplexObj δ = Finset.univ.sup' Finset.univ_nonempty (simplexTerm δ) := by rfl

theorem simplexTerm_le_simplexObj {N : ℕ} (δ : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    simplexTerm δ i ≤ simplexObj δ :=
  Finset.le_sup' (simplexTerm δ) (Finset.mem_univ i)

@[simp]
theorem simplexObj_le_iff {N : ℕ} {δ : Fin (N + 1) → ℝ} {m : ℝ} :
    simplexObj δ ≤ m ↔ ∀ i : Fin (N + 1), simplexTerm δ i ≤ m := by
  rw [simplexObj_def, Finset.sup'_le_iff]
  simp

/-- `simplexObj δ` is nonnegative for every vector `δ`. -/
theorem simplexObj_nonneg {N : ℕ} (δ : Fin (N + 1) → ℝ) : 0 ≤ simplexObj δ := by
  calc
    0 ≤ δ (Fin.last N) ^ 2 := sq_nonneg _
    _ = simplexTerm δ (Fin.last N) := (simplexTerm_last δ).symm
    _ ≤ simplexObj δ := simplexTerm_le_simplexObj δ (Fin.last N)

/-- Unique optimal simplex increment vector `δ^⋆` (`eq:ogm-chain-increments`). -/
noncomputable def ogmDeltaStar (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  if i < Fin.last N then 2 * ogmRate N * ogmTheta N i else Real.sqrt (ogmRate N)

theorem ogmDeltaStar_def (N : ℕ) (i : Fin (N + 1)) :
    ogmDeltaStar N i =
      if i < Fin.last N then 2 * ogmRate N * ogmTheta N i else Real.sqrt (ogmRate N) := by rfl

theorem ogmDeltaStar_of_lt {N : ℕ} {i : Fin (N + 1)} (hi : i < Fin.last N) :
    ogmDeltaStar N i = 2 * ogmRate N * ogmTheta N i := by
  simp [ogmDeltaStar_def, hi]

@[simp]
theorem ogmDeltaStar_last (N : ℕ) :
    ogmDeltaStar N (Fin.last N) = Real.sqrt (ogmRate N) := by
  simp [ogmDeltaStar_def]

/-- Every coordinate of `ogmDeltaStar N` is strictly positive. -/
theorem ogmDeltaStar_pos (N : ℕ) (i : Fin (N + 1)) : 0 < ogmDeltaStar N i := by
  rw [ogmDeltaStar_def]
  split_ifs
  · have := ogmRate_pos N; have := ogmTheta_pos N i; positivity
  · exact Real.sqrt_pos.mpr (ogmRate_pos N)

private lemma Iic_zero_fin {N : ℕ} : Finset.Iic (0 : Fin (N + 1)) = {0} := by
  ext j
  simp only [Finset.mem_Iic, Finset.mem_singleton]
  exact ⟨fun h ↦ le_antisymm h (Fin.zero_le j), fun h ↦ h.le⟩

private lemma sum_Iic_succ_fin {N : ℕ} (f : Fin (N + 1) → ℝ) {k : ℕ} (hk : k + 1 < N + 1) :
    ∑ j ∈ Finset.Iic (⟨k + 1, hk⟩ : Fin (N + 1)), f j =
      f ⟨k + 1, hk⟩ + ∑ j ∈ Finset.Iic ⟨k, by omega⟩, f j := by
  let i₁ : Fin (N + 1) := ⟨k + 1, hk⟩
  let i₀ : Fin (N + 1) := ⟨k, by omega⟩
  have hmem : i₁ ∉ Finset.Iic i₀ := by simp [i₁, i₀, Fin.le_iff_val_le_val]
  have hins : Finset.Iic i₁ = insert i₁ (Finset.Iic i₀) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, i₁, i₀]
    omega
  rw [hins, Finset.sum_insert hmem]

private lemma sum_univ_eq_last_add_Iic {N : ℕ} (hN : 1 ≤ N) (f : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), f j = f (Fin.last N) + ∑ j ∈ Finset.Iic ⟨N - 1, by omega⟩, f j := by
  let i₀ : Fin (N + 1) := ⟨N - 1, by omega⟩
  have hmem : Fin.last N ∉ Finset.Iic i₀ := by
    simp [i₀, Fin.le_iff_val_le_val]; omega
  have hins : (Finset.univ : Finset (Fin (N + 1))) = insert (Fin.last N) (Finset.Iic i₀) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iic, Fin.le_iff_val_le_val,
      Fin.ext_iff, Fin.val_last, i₀, true_iff]
    have := j.2
    omega
  rw [hins, Finset.sum_insert hmem]

/-- Partial sum identity `∑_{j ≤ i} δ_j^⋆ = 2 r_{\mathtt{OGM}} θ_i^2` for `i < Fin.last N`. -/
theorem sum_Iic_ogmDeltaStar_of_lt {N : ℕ} {i : Fin (N + 1)} (hi : i < Fin.last N) :
    ∑ j ∈ Finset.Iic i, ogmDeltaStar N j = 2 * ogmRate N * ogmTheta N i ^ 2 := by
  have haux : ∀ k (hk : k < N),
      ∑ j ∈ Finset.Iic (⟨k, by omega⟩ : Fin (N + 1)), ogmDeltaStar N j =
        2 * ogmRate N * ogmTheta N ⟨k, by omega⟩ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      change ∑ j ∈ Finset.Iic (0 : Fin (N + 1)), ogmDeltaStar N j =
        2 * ogmRate N * ogmTheta N 0 ^ 2
      have h0lt : (0 : Fin (N + 1)) < Fin.last N := Fin.lt_def.mpr hk
      rw [Iic_zero_fin, Finset.sum_singleton, ogmDeltaStar_of_lt h0lt, ogmTheta_zero]
      ring
    | succ k ih =>
      intro hk
      rw [sum_Iic_succ_fin (ogmDeltaStar N) (by omega), ih (by omega)]
      have hklt : (⟨k + 1, by omega⟩ : Fin (N + 1)) < Fin.last N := Fin.lt_def.mpr hk
      rw [ogmDeltaStar_of_lt hklt]
      have hq : ogmTheta N ⟨k + 1, by omega⟩ ^ 2 - ogmTheta N ⟨k + 1, by omega⟩ -
          ogmTheta N ⟨k, by omega⟩ ^ 2 = 0 :=
        ogmTheta_quad_succ (k := ⟨k, by omega⟩) hklt
      linear_combination -2 * ogmRate N * hq
  rcases i with ⟨k, hk⟩
  exact haux k (Fin.lt_def.mp hi)

/-- Total sum identity `∑_{j = 0}^N δ_j^⋆ = 1`. -/
@[simp]
theorem sum_ogmDeltaStar (N : ℕ) : ∑ j : Fin (N + 1), ogmDeltaStar N j = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Fin.sum_univ_one]
    change ogmDeltaStar 0 (Fin.last 0) = 1
    rw [ogmDeltaStar_last, ogmRate_zero, Real.sqrt_one]
  · rw [sum_univ_eq_last_add_Iic hN, ogmDeltaStar_last, sqrt_ogmRate,
      sum_Iic_ogmDeltaStar_of_lt (show (⟨N - 1, by omega⟩ : Fin (N + 1)) < Fin.last N by
        simp [Fin.lt_def]; omega), ogmRate_def]
    have hθpos : 0 < ogmTheta N (Fin.last N) := ogmTheta_pos N (Fin.last N)
    have hq := ogmTheta_quad_last hN
    field_simp
    linarith

/-- `ogmDeltaStar N` belongs to the standard simplex `stdSimplexSet N`. -/
theorem ogmDeltaStar_mem_stdSimplexSet (N : ℕ) : ogmDeltaStar N ∈ stdSimplexSet N :=
  mem_stdSimplexSet_iff.mpr ⟨fun i ↦ (ogmDeltaStar_pos N i).le, sum_ogmDeltaStar N⟩

/-- Equal-term property: every term `simplexTerm (ogmDeltaStar N) i` equals `ogmRate N`. -/
@[simp]
theorem simplexTerm_ogmDeltaStar (N : ℕ) (i : Fin (N + 1)) :
    simplexTerm (ogmDeltaStar N) i = ogmRate N := by
  by_cases hi : i < Fin.last N
  · rw [simplexTerm_of_lt _ hi, ogmDeltaStar_of_lt hi, sum_Iic_ogmDeltaStar_of_lt hi]
    have hr := (ogmRate_pos N).ne'
    have hθ := (ogmTheta_pos N i).ne'
    field_simp
  · have hiEq : i = Fin.last N := le_antisymm (Fin.le_last i) (not_lt.mp hi)
    rw [hiEq, simplexTerm_last, ogmDeltaStar_last, Real.sq_sqrt (ogmRate_pos N).le]

/-- At `ogmDeltaStar N`, the simplex objective equals `ogmRate N`. -/
@[simp]
theorem simplexObj_ogmDeltaStar (N : ℕ) : simplexObj (ogmDeltaStar N) = ogmRate N := by
  apply le_antisymm
  · rw [simplexObj_le_iff]; intro i; simp
  · simpa using simplexTerm_le_simplexObj (ogmDeltaStar N) 0

private lemma sq_le_two_mul_sum_Iic_of_simplexTerm_le {N : ℕ} {δ : Fin (N + 1) → ℝ}
    (hδ0 : ∀ j, 0 ≤ δ j) {m : ℝ} {i : Fin (N + 1)} (hi : i < Fin.last N)
    (hterm : simplexTerm δ i ≤ m) :
    δ i ^ 2 ≤ 2 * m * ∑ j ∈ Finset.Iic i, δ j := by
  rw [simplexTerm_of_lt δ hi] at hterm
  set S := ∑ j ∈ Finset.Iic i, δ j
  have hle : δ i ≤ S := Finset.single_le_sum (fun j _ ↦ hδ0 j) (Finset.mem_Iic.mpr le_rfl)
  have hS0 : 0 ≤ S := le_trans (hδ0 i) hle
  rcases eq_or_lt_of_le hS0 with hSz | hSpos
  · have hδi : δ i = 0 := le_antisymm (hSz ▸ hle) (hδ0 i)
    rw [hδi, ← hSz]; ring_nf; exact le_rfl
  · linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < 2 * S)).mp hterm]

private lemma sum_Iic_le_of_sq_bound {N : ℕ} {δ : Fin (N + 1) → ℝ} (hδ0 : ∀ j, 0 ≤ δ j)
    {m : ℝ} (hm : 0 ≤ m)
    (hsq : ∀ i : Fin (N + 1), i < Fin.last N → δ i ^ 2 ≤ 2 * m * ∑ j ∈ Finset.Iic i, δ j)
    {i : Fin (N + 1)} (hi : i < Fin.last N) :
    ∑ j ∈ Finset.Iic i, δ j ≤ 2 * m * ogmTheta N i ^ 2 := by
  have haux : ∀ k (hk : k < N),
      ∑ j ∈ Finset.Iic (⟨k, by omega⟩ : Fin (N + 1)), δ j ≤
        2 * m * ogmTheta N ⟨k, by omega⟩ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      change ∑ j ∈ Finset.Iic (0 : Fin (N + 1)), δ j ≤ 2 * m * ogmTheta N 0 ^ 2
      have h0lt : (0 : Fin (N + 1)) < Fin.last N := Fin.lt_def.mpr hk
      have hb := hsq 0 h0lt
      rw [Iic_zero_fin, Finset.sum_singleton] at hb ⊢
      rw [ogmTheta_zero, one_pow, mul_one]
      rcases eq_or_lt_of_le (hδ0 0) with h0 | hpos
      · linarith
      · nlinarith
    | succ k ih =>
      intro hk
      let i₁ : Fin (N + 1) := ⟨k + 1, by omega⟩
      let i₀ : Fin (N + 1) := ⟨k, by omega⟩
      have hi₁lt : i₁ < Fin.last N := Fin.lt_def.mpr hk
      have hprev : ∑ j ∈ Finset.Iic i₀, δ j ≤ 2 * m * ogmTheta N i₀ ^ 2 := ih (by omega)
      have hb : δ i₁ ^ 2 ≤ 2 * m * ∑ j ∈ Finset.Iic i₁, δ j := hsq i₁ hi₁lt
      have hsplit : ∑ j ∈ Finset.Iic i₁, δ j = δ i₁ + ∑ j ∈ Finset.Iic i₀, δ j :=
        sum_Iic_succ_fin δ (by omega)
      rcases eq_or_lt_of_le hm with rfl | hmpos
      · have hδz : δ i₁ = 0 := by nlinarith [hδ0 i₁]
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.Iic i₀) ↦ hδ0 j]
      · set S₁ := ∑ j ∈ Finset.Iic i₁, δ j
        have hS₁0 : 0 ≤ S₁ := Finset.sum_nonneg fun j _ ↦ hδ0 j
        set t := Real.sqrt S₁
        set c := Real.sqrt (2 * m)
        have ht0 : 0 ≤ t := Real.sqrt_nonneg _
        have hcpos : 0 < c := Real.sqrt_pos.mpr (by positivity)
        have ht2 : t ^ 2 = S₁ := Real.sq_sqrt hS₁0
        have hc2 : c ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
        have hδle : δ i₁ ≤ c * t := by
          have : δ i₁ ^ 2 ≤ (c * t) ^ 2 := by rw [mul_pow, hc2, ht2]; exact hb
          nlinarith [hδ0 i₁, mul_nonneg hcpos.le ht0]
        have hq : ogmTheta N i₁ ^ 2 - ogmTheta N i₁ - ogmTheta N i₀ ^ 2 = 0 :=
          ogmTheta_quad_succ (k := ⟨k, by omega⟩) hi₁lt
        have hθ0 : ogmTheta N i₀ ^ 2 = ogmTheta N i₁ ^ 2 - ogmTheta N i₁ := by linarith
        have hθ1 : 1 < ogmTheta N i₁ := by
          have := ogmTheta_pos N i₁
          have : 0 < ogmTheta N i₀ ^ 2 := sq_pos_of_pos (ogmTheta_pos N i₀)
          nlinarith
        have hquad_ineq : (t - c * ogmTheta N i₁) * (t + c * ogmTheta N i₁ - c) ≤ 0 := by
          have hstep : t ^ 2 - c * t ≤ c ^ 2 * (ogmTheta N i₁ ^ 2 - ogmTheta N i₁) := by
            linarith [ht2, hc2, hprev, hsplit, hδle,
              show 2 * m * ogmTheta N i₀ ^ 2 = c ^ 2 * (ogmTheta N i₁ ^ 2 - ogmTheta N i₁) by
                rw [hc2, hθ0]]
          linarith [show (t - c * ogmTheta N i₁) * (t + c * ogmTheta N i₁ - c) =
            (t ^ 2 - c * t) - c ^ 2 * (ogmTheta N i₁ ^ 2 - ogmTheta N i₁) by ring]
        have hpos_fac : 0 < t + c * ogmTheta N i₁ - c := by nlinarith
        have htle : t ≤ c * ogmTheta N i₁ := by nlinarith
        have hsq_le : t ^ 2 ≤ (c * ogmTheta N i₁) ^ 2 := by nlinarith
        rw [ht2, mul_pow, hc2] at hsq_le
        exact hsq_le
  rcases i with ⟨k, hk⟩
  exact haux k (Fin.lt_def.mp hi)

/-- Chain envelope inequality `∑_{j ≤ i} δ_j ≤ 2 Φ(δ) θ_i^2` (`eq:ogm-chain-envelope`) for
`δ ∈ stdSimplexSet N` and `i < Fin.last N`. -/
theorem simplex_chain_envelope {N : ℕ} {δ : Fin (N + 1) → ℝ} (hδ : δ ∈ stdSimplexSet N)
    {i : Fin (N + 1)} (hi : i < Fin.last N) :
    ∑ j ∈ Finset.Iic i, δ j ≤ 2 * simplexObj δ * ogmTheta N i ^ 2 := by
  obtain ⟨hδ0, _⟩ := mem_stdSimplexSet_iff.mp hδ
  refine sum_Iic_le_of_sq_bound hδ0 (simplexObj_nonneg δ) (fun j hj ↦ ?_) hi
  exact sq_le_two_mul_sum_Iic_of_simplexTerm_le hδ0 hj (simplexTerm_le_simplexObj δ j)

/-- Lower bound in Lemma 3.1 (`lem:ogm-simplex-prob`): `r_{\mathtt{OGM}} ≤ Φ(δ)` for every
`δ ∈ stdSimplexSet N`. -/
theorem ogmRate_le_simplexObj {N : ℕ} {δ : Fin (N + 1) → ℝ} (hδ : δ ∈ stdSimplexSet N) :
    ogmRate N ≤ simplexObj δ := by
  obtain ⟨hδ0, hδ1⟩ := mem_stdSimplexSet_iff.mp hδ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : δ 0 = 1 := by simpa [Fin.sum_univ_one] using hδ1
    calc
      ogmRate 0 = 1 := ogmRate_zero
      _ = simplexTerm δ (Fin.last 0) := by
        rw [simplexTerm_last]
        change 1 = δ 0 ^ 2
        rw [h0]; ring
      _ ≤ simplexObj δ := simplexTerm_le_simplexObj δ (Fin.last 0)
  · let i₀ : Fin (N + 1) := ⟨N - 1, by omega⟩
    have hi₀ : i₀ < Fin.last N := by simp [i₀, Fin.lt_def]; omega
    have henv : ∑ j ∈ Finset.Iic i₀, δ j ≤ 2 * simplexObj δ * ogmTheta N i₀ ^ 2 :=
      simplex_chain_envelope hδ hi₀
    have hlast_sq : δ (Fin.last N) ^ 2 ≤ simplexObj δ := by
      simpa using simplexTerm_le_simplexObj δ (Fin.last N)
    set u := Real.sqrt (simplexObj δ)
    set uStar := Real.sqrt (ogmRate N)
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have huStar : 0 < uStar := Real.sqrt_pos.mpr (ogmRate_pos N)
    have hu2 : u ^ 2 = simplexObj δ := Real.sq_sqrt (simplexObj_nonneg δ)
    have huStar2 : uStar ^ 2 = ogmRate N := Real.sq_sqrt (ogmRate_pos N).le
    have hδlast : δ (Fin.last N) ≤ u := by
      have : δ (Fin.last N) ^ 2 ≤ u ^ 2 := by rw [hu2]; exact hlast_sq
      nlinarith [hδ0 (Fin.last N)]
    have hsum1 : 1 ≤ u + 2 * u ^ 2 * ogmTheta N i₀ ^ 2 := by
      have hsplit := sum_univ_eq_last_add_Iic hN δ
      rw [← hu2] at henv
      linarith [hδ1, hsplit, hδlast, henv]
    have hsumStar : 1 = uStar + 2 * uStar ^ 2 * ogmTheta N i₀ ^ 2 := by
      have hsplit := sum_univ_eq_last_add_Iic hN (ogmDeltaStar N)
      have hS := sum_Iic_ogmDeltaStar_of_lt hi₀
      have htot := sum_ogmDeltaStar N
      rw [ogmDeltaStar_last] at hsplit
      rw [← huStar2] at hS
      linarith [htot, hsplit, hS]
    have hfac : (u - uStar) * (1 + 2 * ogmTheta N i₀ ^ 2 * (u + uStar)) ≥ 0 := by
      linarith [show (u - uStar) * (1 + 2 * ogmTheta N i₀ ^ 2 * (u + uStar)) =
        (u + 2 * u ^ 2 * ogmTheta N i₀ ^ 2) - (uStar + 2 * uStar ^ 2 * ogmTheta N i₀ ^ 2) by ring]
    have hpos_fac : 0 < 1 + 2 * ogmTheta N i₀ ^ 2 * (u + uStar) := by positivity
    have hule : uStar ≤ u := by nlinarith
    nlinarith

/-- Exact optimal value of the Simplex Problem (`lem:ogm-simplex-prob`):
`inf_{δ ∈ Δ_{N + 1}} Φ(δ) = r_{\mathtt{OGM}}`. -/
theorem sInf_simplexObj_eq_ogmRate (N : ℕ) :
    sInf (simplexObj '' stdSimplexSet N) = ogmRate N := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨ogmRate N, ?_⟩ ⟨ogmDeltaStar N, ogmDeltaStar_mem_stdSimplexSet N,
      simplexObj_ogmDeltaStar N⟩
    rintro _ ⟨δ, hδ, rfl⟩
    exact ogmRate_le_simplexObj hδ
  · refine le_csInf ⟨ogmRate N, ogmDeltaStar N, ogmDeltaStar_mem_stdSimplexSet N,
      simplexObj_ogmDeltaStar N⟩ ?_
    rintro _ ⟨δ, hδ, rfl⟩
    exact ogmRate_le_simplexObj hδ

private lemma eq_of_sum_Iic_eq {N : ℕ} {f g : Fin (N + 1) → ℝ}
    (h : ∀ i : Fin (N + 1), ∑ j ∈ Finset.Iic i, f j = ∑ j ∈ Finset.Iic i, g j) : f = g := by
  ext ⟨k, hk⟩
  cases k with
  | zero =>
    have h0 := h 0
    simpa [Iic_zero_fin] using h0
  | succ k =>
    have h1 := h ⟨k + 1, hk⟩
    have h0 := h ⟨k, by omega⟩
    rw [sum_Iic_succ_fin f hk, sum_Iic_succ_fin g hk] at h1
    linarith

/-- Uniqueness of the optimal solution to the Simplex Problem (`lem:ogm-simplex-prob`):
for `δ ∈ stdSimplexSet N`, `Φ(δ) ≤ r_{\mathtt{OGM}} ↔ δ = δ^⋆`. -/
theorem simplexObj_le_ogmRate_iff {N : ℕ} {δ : Fin (N + 1) → ℝ} (hδ : δ ∈ stdSimplexSet N) :
    simplexObj δ ≤ ogmRate N ↔ δ = ogmDeltaStar N := by
  refine ⟨fun hle ↦ ?_, fun hEq ↦ by rw [hEq, simplexObj_ogmDeltaStar]⟩
  obtain ⟨hδ0, hδ1⟩ := mem_stdSimplexSet_iff.mp hδ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i
    fin_cases i
    have h0 : δ 0 = 1 := by simpa [Fin.sum_univ_one] using hδ1
    simp [h0, ogmDeltaStar_def, Fin.last]
  · have hterm : ∀ i, simplexTerm δ i ≤ ogmRate N :=
      fun i ↦ (simplexTerm_le_simplexObj δ i).trans hle
    have hsq : ∀ i : Fin (N + 1), i < Fin.last N →
        δ i ^ 2 ≤ 2 * ogmRate N * ∑ j ∈ Finset.Iic i, δ j :=
      fun i hi ↦ sq_le_two_mul_sum_Iic_of_simplexTerm_le hδ0 hi (hterm i)
    have henv : ∀ i : Fin (N + 1), i < Fin.last N →
        ∑ j ∈ Finset.Iic i, δ j ≤ 2 * ogmRate N * ogmTheta N i ^ 2 :=
      fun i hi ↦ sum_Iic_le_of_sq_bound hδ0 (ogmRate_pos N).le hsq hi
    let i₀ : Fin (N + 1) := ⟨N - 1, by omega⟩
    have hi₀ : i₀ < Fin.last N := by simp [i₀, Fin.lt_def]; omega
    have hlast_le : δ (Fin.last N) ≤ Real.sqrt (ogmRate N) := by
      have h1 : δ (Fin.last N) ^ 2 ≤ (Real.sqrt (ogmRate N)) ^ 2 := by
        rw [Real.sq_sqrt (ogmRate_pos N).le]; simpa using hterm (Fin.last N)
      nlinarith [hδ0 (Fin.last N), Real.sqrt_nonneg (ogmRate N)]
    have hsplit1 := sum_univ_eq_last_add_Iic hN δ
    have hsplitStar := sum_univ_eq_last_add_Iic hN (ogmDeltaStar N)
    have hS_i₀ : ∑ j ∈ Finset.Iic i₀, δ j = 2 * ogmRate N * ogmTheta N i₀ ^ 2 := by
      have hStar_i₀ := sum_Iic_ogmDeltaStar_of_lt hi₀
      have htotStar := sum_ogmDeltaStar N
      rw [ogmDeltaStar_last] at hsplitStar
      linarith [henv i₀ hi₀, hlast_le, hδ1, hsplit1, htotStar, hsplitStar, hStar_i₀]
    have hback : ∀ d (hd : d ≤ N - 1),
        ∑ j ∈ Finset.Iic (⟨N - 1 - d, by omega⟩ : Fin (N + 1)), δ j =
          2 * ogmRate N * ogmTheta N ⟨N - 1 - d, by omega⟩ ^ 2 := by
      intro d
      induction d with
      | zero => intro _; simpa [i₀] using hS_i₀
      | succ d ih =>
        intro hd
        let m := N - 1 - (d + 1)
        have hm1 : N - 1 - d = m + 1 := by omega
        let idx1 : Fin (N + 1) := ⟨m + 1, by omega⟩
        let idx0 : Fin (N + 1) := ⟨m, by omega⟩
        have hcur : ∑ j ∈ Finset.Iic idx1, δ j = 2 * ogmRate N * ogmTheta N idx1 ^ 2 := by
          simpa [idx1, hm1] using ih (by omega)
        have hidx1_lt : idx1 < Fin.last N := by simp [idx1, Fin.lt_def]; omega
        have hidx0_lt : idx0 < Fin.last N := by simp [idx0, Fin.lt_def]; omega
        have hδ_sq : δ idx1 ^ 2 ≤ (2 * ogmRate N * ogmTheta N idx1) ^ 2 := by
          have hb := hsq idx1 hidx1_lt
          rw [hcur] at hb
          linarith [show 2 * ogmRate N * (2 * ogmRate N * ogmTheta N idx1 ^ 2) =
            (2 * ogmRate N * ogmTheta N idx1) ^ 2 by ring]
        have hδ_le : δ idx1 ≤ 2 * ogmRate N * ogmTheta N idx1 := by
          have hpos : 0 ≤ 2 * ogmRate N * ogmTheta N idx1 := by
            have := ogmRate_pos N; have := ogmTheta_pos N idx1; positivity
          nlinarith [hδ0 idx1]
        have hstep := sum_Iic_succ_fin δ (k := m) (by omega)
        have hq := ogmTheta_quad_lt (N := N) (i := idx1) (by simp [idx1]) (by simp [idx1]; omega)
        have hlow : 2 * ogmRate N * ogmTheta N idx0 ^ 2 ≤ ∑ j ∈ Finset.Iic idx0, δ j := by
          have hq' : ogmTheta N idx1 ^ 2 - ogmTheta N idx1 = ogmTheta N idx0 ^ 2 := by
            simpa [idx0, idx1] using eq_of_sub_eq_zero hq
          linarith [hcur, hstep, hδ_le,
            show 2 * ogmRate N * ogmTheta N idx1 ^ 2 - 2 * ogmRate N * ogmTheta N idx1 =
              2 * ogmRate N * (ogmTheta N idx1 ^ 2 - ogmTheta N idx1) by ring,
            congrArg (2 * ogmRate N * ·) hq']
        exact le_antisymm (henv idx0 hidx0_lt) hlow
    refine eq_of_sum_Iic_eq fun i ↦ ?_
    by_cases hi : i < Fin.last N
    · have hiN : i.1 < N := Fin.lt_def.mp hi
      have h1 := hback (N - 1 - i.1) (by omega)
      have hidx : (⟨N - 1 - (N - 1 - i.1), by omega⟩ : Fin (N + 1)) = i := by ext; simp; omega
      rw [hidx] at h1
      rw [h1, sum_Iic_ogmDeltaStar_of_lt hi]
    · have hiEq : i = Fin.last N := le_antisymm (Fin.le_last i) (not_lt.mp hi)
      have hIic_last : Finset.Iic (Fin.last N) = Finset.univ := by
        ext j; simp [Fin.le_last]
      rw [hiEq, hIic_last, hδ1, sum_ogmDeltaStar]

/-- Equality characterization of the unique optimizer `ogmDeltaStar N` on `stdSimplexSet N`. -/
theorem simplexObj_eq_ogmRate_iff {N : ℕ} {δ : Fin (N + 1) → ℝ} (hδ : δ ∈ stdSimplexSet N) :
    simplexObj δ = ogmRate N ↔ δ = ogmDeltaStar N := by
  refine ⟨fun hEq ↦ (simplexObj_le_ogmRate_iff hδ).mp hEq.le,
    fun hEq ↦ by rw [hEq, simplexObj_ogmDeltaStar]⟩

/-- Sequential stability of the Simplex Problem (`app:limiting-factors`): any sequence in
`stdSimplexSet N` whose objective values converge to `ogmRate N` converges to `ogmDeltaStar N`. -/
theorem tendsto_ogmDeltaStar_of_tendsto_simplexObj {N : ℕ} {δSeq : ℕ → Fin (N + 1) → ℝ}
    (hδ : ∀ k, δSeq k ∈ stdSimplexSet N)
    (hlim : Filter.Tendsto (fun k ↦ simplexObj (δSeq k)) Filter.atTop (nhds (ogmRate N))) :
    Filter.Tendsto δSeq Filter.atTop (nhds (ogmDeltaStar N)) := by
  rw [Filter.tendsto_def]
  intro U hU
  by_contra hnot
  have hfreq : ∃ᶠ k in Filter.atTop, δSeq k ∉ U := Filter.not_eventually.mp hnot
  obtain ⟨φ, hφ, hφU⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨δLim, hδLim, ψ, hψ, hconv⟩ :=
    (isCompact_stdSimplexSet N).tendsto_subseq (fun m ↦ hδ (φ m))
  have hsub : Filter.Tendsto (fun m ↦ simplexObj (δSeq (φ (ψ m))))
      Filter.atTop (nhds (ogmRate N)) :=
    hlim.comp (hφ.comp hψ).tendsto_atTop
  have hLim_le : simplexObj δLim ≤ ogmRate N := by
    rw [simplexObj_le_iff]
    intro i
    by_cases hi : i < Fin.last N
    · have hineq : ∀ m, δSeq (φ (ψ m)) i ^ 2 ≤
          2 * simplexObj (δSeq (φ (ψ m))) * ∑ j ∈ Finset.Iic i, δSeq (φ (ψ m)) j := by
        intro m
        obtain ⟨h0, _⟩ := mem_stdSimplexSet_iff.mp (hδ (φ (ψ m)))
        exact sq_le_two_mul_sum_Iic_of_simplexTerm_le h0 hi (simplexTerm_le_simplexObj _ i)
      have hL : Filter.Tendsto (fun m ↦ δSeq (φ (ψ m)) i ^ 2)
          Filter.atTop (nhds (δLim i ^ 2)) :=
        ((continuous_apply i).tendsto δLim).comp hconv |>.pow 2
      have hsum_lim : Filter.Tendsto (fun m ↦ ∑ j ∈ Finset.Iic i, δSeq (φ (ψ m)) j)
          Filter.atTop (nhds (∑ j ∈ Finset.Iic i, δLim j)) := by
        classical
        refine Finset.induction_on (Finset.Iic i) (by simp) fun a s ha hs ↦ ?_
        simp_rw [Finset.sum_insert ha]
        exact (((continuous_apply a).tendsto δLim).comp hconv).add hs
      have hR : Filter.Tendsto
          (fun m ↦ 2 * simplexObj (δSeq (φ (ψ m))) * ∑ j ∈ Finset.Iic i, δSeq (φ (ψ m)) j)
          Filter.atTop (nhds (2 * ogmRate N * ∑ j ∈ Finset.Iic i, δLim j)) :=
        (tendsto_const_nhds.mul hsub).mul hsum_lim
      have hlim_sq : δLim i ^ 2 ≤ 2 * ogmRate N * ∑ j ∈ Finset.Iic i, δLim j :=
        le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall hineq)
      rw [simplexTerm_of_lt δLim hi]
      obtain ⟨hLim0, _⟩ := mem_stdSimplexSet_iff.mp hδLim
      set S := ∑ j ∈ Finset.Iic i, δLim j
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hLim0 j
      rcases eq_or_lt_of_le hS0 with hSz | hSpos
      · rw [← hSz, mul_zero, div_zero]; exact (ogmRate_pos N).le
      · exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    · have hiEq : i = Fin.last N := le_antisymm (Fin.le_last i) (not_lt.mp hi)
      rw [hiEq, simplexTerm_last]
      have hineq : ∀ m, δSeq (φ (ψ m)) (Fin.last N) ^ 2 ≤ simplexObj (δSeq (φ (ψ m))) :=
        fun m ↦ by simpa using simplexTerm_le_simplexObj (δSeq (φ (ψ m))) (Fin.last N)
      have hL : Filter.Tendsto (fun m ↦ δSeq (φ (ψ m)) (Fin.last N) ^ 2)
          Filter.atTop (nhds (δLim (Fin.last N) ^ 2)) :=
        ((continuous_apply (Fin.last N)).tendsto δLim).comp hconv |>.pow 2
      exact le_of_tendsto_of_tendsto hL hsub (Filter.Eventually.of_forall hineq)
  have hEq : δLim = ogmDeltaStar N := (simplexObj_le_ogmRate_iff hδLim).mp hLim_le
  rw [hEq] at hconv
  obtain ⟨m, hm⟩ := (hconv.eventually hU).exists
  exact hφU (ψ m) hm

/-- Squeeze-form sequential stability (`app:limiting-factors`): if `δSeq k ∈ stdSimplexSet N`
satisfies `Φ(δSeq k) ≤ rSeq k` with `rSeq k → ogmRate N`, then `δSeq k → ogmDeltaStar N`. -/
theorem tendsto_ogmDeltaStar_of_simplexObj_le_tendsto {N : ℕ}
    {δSeq : ℕ → Fin (N + 1) → ℝ} {rSeq : ℕ → ℝ}
    (hδ : ∀ k, δSeq k ∈ stdSimplexSet N)
    (hle : ∀ k, simplexObj (δSeq k) ≤ rSeq k)
    (hr : Filter.Tendsto rSeq Filter.atTop (nhds (ogmRate N))) :
    Filter.Tendsto δSeq Filter.atTop (nhds (ogmDeltaStar N)) :=
  tendsto_ogmDeltaStar_of_tendsto_simplexObj hδ
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun k ↦ ogmRate_le_simplexObj (hδ k)) hle)

end SimplexProblem

end Papers.arxiv_2609_07671
