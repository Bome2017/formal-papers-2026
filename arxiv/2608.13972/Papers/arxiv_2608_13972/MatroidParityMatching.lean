module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.MatroidParityPrimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable `O(n⁵ m⁴)` Half-Integral Optimal Fractional Matching Algorithm (§4.1)

Formalizes the executable `O(n⁵ m⁴)` capacity-reduction algorithm (`main.tex:1081-1086`) computing
an exact half-integral optimal fractional matching `x ∈ {0, 1/2, 1}^m` for fractional linear
matroid parity (`dim S_k = 2`), from Hiroshi Hirai, *Horospherically convex optimization for
fractional subspace packing and its applications* (`arXiv:2608.13972`).

## Main definitions

* `Papers.arxiv_2608_13972.reduceCapStepProg`: single coordinate capacity-reduction step testing
  `u_k = 0` and `u_k = 1/2` via `incrementalBusemannProg` with accuracy `ε = 1/5 < 1/4`.
* `Papers.arxiv_2608_13972.optHalfIntegralMatchingProg`: executable `O(n⁵ m⁴)` algebraic RAM
  algorithm returning an exact half-integral optimal fractional matching.

## Main results

* `Papers.arxiv_2608_13972.theorem_optHalfIntegralMatching_algo`: exact optimality,
  half-integrality (`x k ∈ {0, 1/2, 1}`), and `O(n⁵ m⁴)` operation bound (`main.tex:1081-1086`).
-/

public section

namespace Papers.arxiv_2608_13972

open Submodule Finset Matrix EuclideanBuilding

section OptimalHalfIntegralMatchingAlgorithm

variable {K : Type} [Field K] [DecidableEq K]

/-- Single capacity-reduction step for index `k` (`main.tex:1081-1084`): test `u_k = 0`, then
`u_k = 1/2`, using `incrementalBusemannProg` with accuracy `ε = 1/5 < 1/4`. -/
def reduceCapStepProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (tauStarQ : ℚ) (u : Fin m → ℚ) (k : Fin m) : AlgRAM K (Fin m → ℚ) := do
  let N := subgradIters n m 1 (1 / 5)
  let u0 := Function.update u k 0
  let res0 ← incrementalBusemannProg S_mat (fun _ => 1) u0 1 N
  let ok0 ← doLeQ tauStarQ res0.2
  if ok0 then
    pure u0
  else
    let uHalf := Function.update u k (1 / 2)
    let resH ← incrementalBusemannProg S_mat (fun _ => 1) uHalf 1 N
    let okH ← doLeQ tauStarQ resH.2
    if okH then
      pure uHalf
    else
      pure u

/-- **Executable `O(n⁵ m⁴)` half-integral optimal fractional matching algorithm**
(`main.tex:1081-1086`): computes exact `τ*` via `optTwoCoverProg` and sequentially fixes each
coordinate `u_k` to the minimum value in `{0, 1/2, 1}` preserving the optimal value `τ*`. -/
def optHalfIntegralMatchingProg {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K) : AlgRAM K (Fin m → ℚ) := do
  let tc ← optTwoCoverProg S_mat
  let tauStarQ := tc.2.2.2
  foldlRAM (fun u k => reduceCapStepProg S_mat tauStarQ u k) (fun _ => 1) (List.finRange m)

private theorem matching_step_ops_le {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) :
    let N := subgradIters n m 1 (1 / 5)
    2 * (N * (28 * m * n ^ 3) +
      (3 * m + N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4)) + 1) ≤
      1360000 * n ^ 5 * m ^ 3 := by
  dsimp only
  set N := subgradIters n m 1 (1 / 5)
  have hN_le : N ≤ 14401 * n ^ 2 * m ^ 2 := by
    have hm2 : ((m + 1 : ℕ) : ℚ) ≤ 2 * (m : ℚ) := by
      have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1
      push_cast; linarith
    have hlin : 12 * ((m + 1 : ℕ) : ℚ) * 1 * (n : ℚ) / (1 / 5 : ℚ) ≤
        120 * (m : ℚ) * (n : ℚ) := by
      have hnn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
      nlinarith
    have hsq : (12 * ((m + 1 : ℕ) : ℚ) * 1 * (n : ℚ) / (1 / 5 : ℚ)) ^ 2 ≤
        ((14400 * n ^ 2 * m ^ 2 : ℕ) : ℚ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hlin 2
      refine h1.trans (le_of_eq ?_)
      push_cast; ring
    have hceil := Nat.ceil_le.mpr hsq
    have hge1 : 1 ≤ n ^ 2 * m ^ 2 :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ hn1) (Nat.one_le_pow _ _ hm1)
    have h14401 : 14401 * n ^ 2 * m ^ 2 = 14401 * (n ^ 2 * m ^ 2) := by ring
    have h14400 : 14400 * n ^ 2 * m ^ 2 = 14400 * (n ^ 2 * m ^ 2) := by ring
    rw [show N = subgradIters n m 1 (1 / 5) from rfl, subgradIters_eq_max]
    exact max_le (by omega) (hceil.trans (by omega))
  have hclog : Nat.clog 2 n ≤ n := nat_clog_two_le n
  have hper : 28 * m * n ^ 3 + (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) ≤
      47 * m * n ^ 3 := by
    have h1 : n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n hclog
    have h2 : n * n ≤ n ^ 3 := by nlinarith
    have h3 : n ≤ n ^ 3 := by nlinarith
    have h4 : 1 ≤ m * n ^ 3 := by nlinarith
    have h5 : m * (n * Nat.clog 2 n + 4 * n + 7) ≤ m * (12 * n ^ 3) :=
      Nat.mul_le_mul_left m (by nlinarith)
    have h6 : 3 * n + 4 ≤ 7 * m * n ^ 3 := by nlinarith
    nlinarith
  have hsum : N * (28 * m * n ^ 3) +
      N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) ≤ N * (47 * m * n ^ 3) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left N hper
  have hmain : N * (47 * m * n ^ 3) ≤ 676847 * n ^ 5 * m ^ 3 := by
    have h1 := Nat.mul_le_mul_right (47 * m * n ^ 3) hN_le
    have h2 : 14401 * n ^ 2 * m ^ 2 * (47 * m * n ^ 3) = 676847 * n ^ 5 * m ^ 3 := by ring
    rwa [h2] at h1
  have htail : 3 * m + 1 ≤ 4 * n ^ 5 * m ^ 3 := by
    have hn5 : 1 ≤ n ^ 5 := Nat.one_le_pow _ _ hn1
    have hm3 : m ≤ m ^ 3 := by
      calc m = m * 1 := (mul_one m).symm
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_left m (Nat.one_le_pow _ _ hm1)
        _ = m ^ 3 := by ring
    have hm3' : 1 ≤ m ^ 3 := Nat.one_le_pow _ _ hm1
    have h1 : 1 ≤ n ^ 5 * m ^ 3 := Nat.mul_le_mul hn5 hm3'
    have hm_le : m ≤ n ^ 5 * m ^ 3 := by
      calc m ≤ 1 * m ^ 3 := by omega
        _ ≤ n ^ 5 * m ^ 3 := Nat.mul_le_mul_right _ hn5
    have h4 : 4 * n ^ 5 * m ^ 3 = 4 * (n ^ 5 * m ^ 3) := by ring
    omega
  have hA : 676847 * n ^ 5 * m ^ 3 = 676847 * (n ^ 5 * m ^ 3) := by ring
  have hB : 4 * n ^ 5 * m ^ 3 = 4 * (n ^ 5 * m ^ 3) := by ring
  have hC : 1360000 * n ^ 5 * m ^ 3 = 1360000 * (n ^ 5 * m ^ 3) := by ring
  omega

/-- **Correctness and `O(n⁵ m⁴)` complexity of `optHalfIntegralMatchingProg`**
(`main.tex:1081-1086`): when every subspace `S_k` has `dim S_k = 2`,
`optHalfIntegralMatchingProg S_mat` computes an exact half-integral optimal fractional matching
`x ∈ {0, 1/2, 1}^m` in `O(n⁵ m⁴)` algebraic RAM operations. -/
theorem theorem_optHalfIntegralMatching_algo {n m : ℕ} {d : Fin m → ℕ}
    (S_mat : (k : Fin m) → Matrix (Fin n) (Fin (d k)) K)
    (hd2 : ∀ k, d k = 2)
    (hS_li : ∀ k, LinearIndependent K (fun h : Fin (d k) => fun r : Fin n => S_mat k r h)) :
    let S : Fin m → Submodule K (Fin n → K) :=
      fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
    let x := evalRAM (optHalfIntegralMatchingProg S_mat)
    (∀ k : Fin m, x k = 0 ∨ x k = 1 / 2 ∨ x k = 1) ∧
    IsPrimalFeasible S (fun _ => 1) (fun k => (x k : ℝ)) ∧
    primalObj (fun _ => 1) (fun k => (x k : ℝ)) = tauStarUnweighted S ∧
    (1 ≤ n → 1 ≤ m → totalOps (optHalfIntegralMatchingProg S_mat) ≤ 1630016 * n ^ 5 * m ^ 4) := by
  dsimp only
  set S : Fin m → Submodule K (Fin n → K) :=
    fun k => Submodule.span K (Set.range fun h : Fin (d k) => fun r : Fin n => S_mat k r h)
  have hS_dim2 : ∀ k, Module.finrank K (S k) = 2 := fun k => by
    have hfr := finrank_span_eq_card (hS_li k)
    simpa [S, Fintype.card_fin, hd2 k] using hfr
  have hd : ∀ k, d k ≤ n := fun k => by
    have hcard := (hS_li k).fintype_card_le_finrank
    simpa [Fintype.card_fin, Module.finrank_pi] using hcard
  obtain ⟨_, _, _, htauQ_eq, hops_tc⟩ := theorem_optTwoCover_algo S_mat hd2 hS_li
  set tauStarQ := (evalRAM (optTwoCoverProg S_mat)).2.2.2
  have htest_iff : ∀ u' : Fin m → ℚ,
      (∀ l, u' l = 0 ∨ u' l = 1 / 2 ∨ u' l = 1) →
      let res := evalRAM
        (incrementalBusemannProg S_mat (fun _ => 1) u' 1 (subgradIters n m 1 (1 / 5)))
      (tauStarQ ≤ res.2 ↔
        tauStar S (fun _ => 1) (fun l => (u' l : ℝ)) = tauStarUnweighted S) := by
    intro u' hu' res
    have hu'0 : ∀ l, 0 ≤ u' l := fun l => by rcases hu' l with h | h | h <;> rw [h] <;> norm_num
    have hu'1 : ∀ l, u' l ≤ 1 := fun l => by rcases hu' l with h | h | h <;> rw [h] <;> norm_num
    have hu'R : ∀ l, (u' l : ℝ) = 0 ∨ (u' l : ℝ) = 1 / 2 ∨ (u' l : ℝ) = 1 := fun l => by
      rcases hu' l with h | h | h
      · left; simp [h]
      · right; left; rw [h]; norm_num
      · right; right; simp [h]
    obtain ⟨hV, hp, hbox, hval_eq, hacc, _⟩ := theorem_incremental_busemann S_mat hS_li
      (fun _ => 1) u' zero_le_one (fun _ => le_rfl) hu'0 hu'1 (by norm_num : (0 : ℚ) < 1 / 5)
    simp only [Rat.cast_one] at hval_eq hacc
    have hres_ge : tauStar S (fun _ => 1) (fun l => (u' l : ℝ)) ≤ (res.2 : ℝ) := by
      rw [hval_eq]
      exact tauStar_le_busemannObj (fun l => Rat.cast_nonneg.mpr (hu'0 l)) (fun i => (hbox i).1)
    have hres_le : (res.2 : ℝ) ≤ tauStar S (fun _ => 1) (fun l => (u' l : ℝ)) + 1 / 5 := by
      have h5 : ((1 / 5 : ℚ) : ℝ) = 1 / 5 := by norm_num
      rw [← hval_eq, h5] at hacc; linarith
    have htau_le : tauStar S (fun _ => 1) (fun l => (u' l : ℝ)) ≤ tauStarUnweighted S := by
      obtain ⟨x, hx, hobj⟩ := (tauStar_isGreatest_primal S (fun _ => 1) (fun l => (u' l : ℝ))
        (fun l => Rat.cast_nonneg.mpr (hu'0 l))).1
      rw [← hobj]
      exact primalObj_le_tauStar (fun _ => zero_le_one)
        ⟨hx.1, fun l => ⟨(hx.2 l).1, (hx.2 l).2.trans (show (u' l : ℝ) ≤
          1 by exact_mod_cast hu'1 l)⟩⟩
    obtain ⟨tU, htU⟩ := four_mul_tauStar_eq_nat_of_half_int_cap hS_dim2 hu'R
    obtain ⟨tStar, htStar⟩ := two_mul_tauStarUnweighted_eq_nat hS_dim2
    constructor
    · intro hleQ
      have hleR : tauStarUnweighted S ≤ (res.2 : ℝ) := by
        rw [← htauQ_eq]; exact Rat.cast_le.mpr hleQ
      have hdiff : (tStar : ℝ) * 2 - (tU : ℝ) ≤ 4 / 5 := by linarith
      have hle_n : tU ≤ 2 * tStar := by
        have : (tU : ℝ) ≤ ((2 * tStar : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hge_n : 2 * tStar ≤ tU := by
        by_contra hlt
        have h1 : tU + 1 ≤ 2 * tStar := by omega
        have h2 : (tU : ℝ) + 1 ≤ 2 * (tStar : ℝ) := by exact_mod_cast h1
        linarith
      have heq_n : tU = 2 * tStar := by omega
      have heq_r : (tU : ℝ) = 2 * (tStar : ℝ) := by exact_mod_cast heq_n
      linarith
    · intro heq
      have hleR : (tauStarQ : ℝ) ≤ (res.2 : ℝ) := by rw [htauQ_eq, ← heq]; exact hres_ge
      exact Rat.cast_le.mp hleR
  let P1 : Set (Fin m → ℝ) := {x | IsPrimalFeasible S (fun _ => 1) x}
  let faceOf (u : Fin m → ℚ) : Set (Fin m → ℝ) :=
    {x ∈ P1 | primalObj (fun _ => 1) x = tauStarUnweighted S ∧ ∀ l, x l ≤ (u l : ℝ)}
  let inv (done : List (Fin m)) (u : Fin m → ℚ) : Prop :=
    (∀ l, u l = 0 ∨ u l = 1 / 2 ∨ u l = 1) ∧
    (∀ l, l ∉ done → u l = 1) ∧
    (faceOf u).Nonempty ∧
    IsFace P1 (faceOf u) ∧
    (∀ l ∈ done, ∀ x ∈ faceOf u, x l = (u l : ℝ))
  have hstep : ∀ {done : List (Fin m)} {u : Fin m → ℚ} {k : Fin m},
      k ∉ done → inv done u →
      inv (k :: done) (evalRAM (reduceCapStepProg S_mat tauStarQ u k)) := by
    intro done u k hk_not ⟨hu_vals, hu_rest, hF_ne, hF_face, hF_eq⟩
    have huk1 : u k = 1 := hu_rest k hk_not
    obtain ⟨v, hv_mem, hv_min, hv_half⟩ := exists_halfIntegral_coord_min_on_face hS_dim2
      (u := fun l => (u l : ℝ)) (F := faceOf u) rfl hF_ne hF_face k
    have htau_eq_iff : ∀ u' : Fin m → ℚ, (∀ l, 0 ≤ u' l ∧ u' l ≤ 1) →
        (tauStar S (fun _ => 1) (fun l => (u' l : ℝ)) = tauStarUnweighted S ↔
          (faceOf u').Nonempty) := fun u' hu' => by
      constructor
      · intro heq
        obtain ⟨x, hx, hobj⟩ := (tauStar_isGreatest_primal S (fun _ => 1) (fun l => (u' l : ℝ))
          (fun l => Rat.cast_nonneg.mpr (hu' l).1)).1
        exact ⟨x, ⟨hx.1, fun l => ⟨(hx.2 l).1,
            (hx.2 l).2.trans (show (u' l : ℝ) ≤ 1 by exact_mod_cast (hu' l).2)⟩⟩,
          hobj.trans heq, fun l => (hx.2 l).2⟩
      · rintro ⟨x, hxP, hxObj, hxu'⟩
        have hxF : IsPrimalFeasible S (fun l => (u' l : ℝ)) x :=
          ⟨hxP.1, fun l => ⟨(hxP.2 l).1, hxu' l⟩⟩
        have hge : tauStarUnweighted S ≤ tauStar S (fun _ => 1) (fun l => (u' l : ℝ)) := by
          rw [← hxObj]
          exact primalObj_le_tauStar (fun l => Rat.cast_nonneg.mpr (hu' l).1) hxF
        have hle : tauStar S (fun _ => 1) (fun l => (u' l : ℝ)) ≤ tauStarUnweighted S := by
          obtain ⟨y, hy, hobj⟩ := (tauStar_isGreatest_primal S (fun _ => 1) (fun l => (u' l : ℝ))
            (fun l => Rat.cast_nonneg.mpr (hu' l).1)).1
          rw [← hobj]
          exact primalObj_le_tauStar (fun _ => zero_le_one)
            ⟨hy.1, fun l => ⟨(hy.2 l).1,
              (hy.2 l).2.trans (show (u' l : ℝ) ≤ 1 by exact_mod_cast (hu' l).2)⟩⟩
        exact le_antisymm hle hge
    let u0 := Function.update u k 0
    have hu0_vals : ∀ l, u0 l = 0 ∨ u0 l = 1 / 2 ∨ u0 l = 1 := fun l => by
      by_cases h : l = k
      · subst h; left; simp [u0]
      · rw [show u0 l = u l from Function.update_of_ne h _ _]; exact hu_vals l
    have hu0_01 : ∀ l, 0 ≤ u0 l ∧ u0 l ≤ 1 := fun l => by
      rcases hu0_vals l with h | h | h <;> rw [h] <;> norm_num
    let uHalf := Function.update u k (1 / 2)
    have huH_vals : ∀ l, uHalf l = 0 ∨ uHalf l = 1 / 2 ∨ uHalf l = 1 := fun l => by
      by_cases h : l = k
      · subst h; right; left; simp [uHalf]
      · rw [show uHalf l = u l from Function.update_of_ne h _ _]; exact hu_vals l
    have huH_01 : ∀ l, 0 ≤ uHalf l ∧ uHalf l ≤ 1 := fun l => by
      rcases huH_vals l with h | h | h <;> rw [h] <;> norm_num
    have hface_sub : ∀ (cQ : ℚ), (cQ = 0 ∨ cQ = 1 / 2) →
        faceOf (Function.update u k cQ) = {x ∈ faceOf u | x k ≤ (cQ : ℝ)} := fun cQ _ => by
      ext x
      simp only [faceOf, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hxP, hxObj, hxu⟩
        refine ⟨⟨hxP, hxObj, fun l => ?_⟩, by simpa using hxu k⟩
        by_cases h : l = k
        · subst h; rw [huk1, Rat.cast_one]; exact (hxP.2 l).2
        · simpa [Function.update_of_ne h] using hxu l
      · rintro ⟨⟨hxP, hxObj, hxu⟩, hxk⟩
        refine ⟨hxP, hxObj, fun l => ?_⟩
        by_cases h : l = k
        · subst h; simpa using hxk
        · simpa [Function.update_of_ne h] using hxu l
    unfold reduceCapStepProg
    simp only [evalRAM_bind, evalRAM_doLeQ]
    have hok0_iff := (htest_iff u0 hu0_vals).trans (htau_eq_iff u0 hu0_01)
    have hokH_iff := (htest_iff uHalf huH_vals).trans (htau_eq_iff uHalf huH_01)
    rcases hv_half with hv0 | hvHalf | hv1
    · have hne0 : (faceOf u0).Nonempty :=
        ⟨v, by rw [hface_sub 0 (Or.inl rfl)]; exact ⟨hv_mem, by simp [hv0]⟩⟩
      have hle0 := hok0_iff.mpr hne0
      dsimp only [u0] at hle0
      simp only [hle0, decide_true, ↓reduceIte, evalRAM_pure]
      refine ⟨hu0_vals, fun l hl => by
          have hne : l ≠ k := fun h => hl (h ▸ List.mem_cons_self ..)
          simp [Function.update_of_ne hne, hu_rest l fun h => hl (List.mem_cons_of_mem k h)],
        hne0, ?_, ?_⟩
      · rw [hface_sub 0 (Or.inl rfl)]
        refine ⟨fun x hx => hF_face.1 hx.1, fun x hx y hy t ht0 ht1 hcomb => ?_⟩
        have ⟨hxF, hyF⟩ := hF_face.2 x hx y hy t ht0 ht1 hcomb.1
        have hxk0 : 0 ≤ x k := (hx.2 k).1
        have hyk0 : 0 ≤ y k := (hy.2 k).1
        have hck : (1 - t) * x k + t * y k ≤ 0 := by simpa using hcomb.2
        exact ⟨⟨hxF, by simp; nlinarith⟩, ⟨hyF, by simp; nlinarith⟩⟩
      · intro l hl x hx
        rw [hface_sub 0 (Or.inl rfl)] at hx
        rcases List.mem_cons.mp hl with rfl | hl'
        · have hx0 : 0 ≤ x l := (hx.1.1.2 l).1
          have hxle : x l ≤ 0 := by simpa using hx.2
          simp only [Function.update_self, Rat.cast_zero]; linarith
        · have hne : l ≠ k := fun h => hk_not (h ▸ hl')
          simp only [Function.update_of_ne hne]
          exact hF_eq l hl' x hx.1
    · have hno0 : ¬ (faceOf u0).Nonempty := by
        rintro ⟨x, hx⟩
        rw [hface_sub 0 (Or.inl rfl)] at hx
        have h1 := hv_min x hx.1
        have h2 : x k ≤ 0 := by simpa using hx.2
        linarith
      have hnot0 : ¬ tauStarQ ≤ (evalRAM (incrementalBusemannProg S_mat (fun _ => 1) u0 1
          (subgradIters n m 1 (1 / 5)))).2 := fun h => hno0 (hok0_iff.mp h)
      have hneH : (faceOf uHalf).Nonempty :=
        ⟨v, by rw [hface_sub (1 / 2) (Or.inr rfl)]; exact ⟨hv_mem, by norm_num; linarith⟩⟩
      have hleH := hokH_iff.mpr hneH
      dsimp only [u0] at hnot0
      dsimp only [uHalf] at hleH
      simp only [hnot0, decide_false, Bool.false_eq_true, ↓reduceIte, evalRAM_bind, evalRAM_doLeQ,
        hleH, decide_true, evalRAM_pure]
      refine ⟨huH_vals, fun l hl => by
          have hne : l ≠ k := fun h => hl (h ▸ List.mem_cons_self ..)
          simp [Function.update_of_ne hne, hu_rest l fun h => hl (List.mem_cons_of_mem k h)],
        hneH, ?_, ?_⟩
      · rw [hface_sub (1 / 2) (Or.inr rfl)]
        refine ⟨fun x hx => hF_face.1 hx.1, fun x hx y hy t ht0 ht1 hcomb => ?_⟩
        have ⟨hxF, hyF⟩ := hF_face.2 x hx y hy t ht0 ht1 hcomb.1
        have hxk : 1 / 2 ≤ x k := by linarith [hv_min x hxF]
        have hyk : 1 / 2 ≤ y k := by linarith [hv_min y hyF]
        have hck : (1 - t) * x k + t * y k ≤ 1 / 2 := by
          have := hcomb.2; norm_num at this; exact this
        exact ⟨⟨hxF, by norm_num; nlinarith⟩, ⟨hyF, by norm_num; nlinarith⟩⟩
      · intro l hl x hx
        rw [hface_sub (1 / 2) (Or.inr rfl)] at hx
        rcases List.mem_cons.mp hl with rfl | hl'
        · have hxge : 1 / 2 ≤ x l := by linarith [hv_min x hx.1]
          have hxle : x l ≤ 1 / 2 := by have := hx.2; norm_num at this; exact this
          simp only [Function.update_self]; norm_num; linarith
        · have hne : l ≠ k := fun h => hk_not (h ▸ hl')
          simp only [Function.update_of_ne hne]
          exact hF_eq l hl' x hx.1
    · have hno0 : ¬ (faceOf u0).Nonempty := by
        rintro ⟨x, hx⟩; rw [hface_sub 0 (Or.inl rfl)] at hx
        have h1 := hv_min x hx.1
        have h2 : x k ≤ 0 := by simpa using hx.2
        linarith
      have hnoH : ¬ (faceOf uHalf).Nonempty := by
        rintro ⟨x, hx⟩; rw [hface_sub (1 / 2) (Or.inr rfl)] at hx
        have h1 := hv_min x hx.1
        have h2 : x k ≤ 1 / 2 := by have := hx.2; norm_num at this; exact this
        linarith
      have hnot0 : ¬ tauStarQ ≤ (evalRAM (incrementalBusemannProg S_mat (fun _ => 1) u0 1
          (subgradIters n m 1 (1 / 5)))).2 := fun h => hno0 (hok0_iff.mp h)
      have hnotH : ¬ tauStarQ ≤ (evalRAM (incrementalBusemannProg S_mat (fun _ => 1) uHalf 1
          (subgradIters n m 1 (1 / 5)))).2 := fun h => hnoH (hokH_iff.mp h)
      dsimp only [u0] at hnot0
      dsimp only [uHalf] at hnotH
      simp only [hnot0, hnotH, decide_false, Bool.false_eq_true, ↓reduceIte, evalRAM_bind,
        evalRAM_doLeQ, evalRAM_pure]
      refine ⟨hu_vals, fun l hl => hu_rest l fun h => hl (List.mem_cons_of_mem k h),
        hF_ne, hF_face, fun l hl x hx => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl'
      · have hge : 1 ≤ x l := by linarith [hv_min x hx]
        have hle : x l ≤ 1 := (hx.1.2 l).2
        rw [huk1, Rat.cast_one]; linarith
      · exact hF_eq l hl' x hx
  have hfold_inv : ∀ (xs done : List (Fin m)) (u : Fin m → ℚ),
      xs.Nodup → (∀ k ∈ xs, k ∉ done) → inv done u →
      inv (xs.reverse ++ done)
        (xs.foldl (fun acc k => evalRAM (reduceCapStepProg S_mat tauStarQ acc k)) u) := by
    intro xs
    induction xs with
    | nil => intro done u _ _ hinv; simpa using hinv
    | cons k xs ih =>
      intro done u hnd hdisj hinv
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      have hk_not : k ∉ done := hdisj k (List.mem_cons_self ..)
      refine ih (k :: done) _ hnd.2 (fun l hl hmem => ?_) (hstep hk_not hinv)
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hnd.1 hl
      · exact hdisj l (List.mem_cons_of_mem k hl) hmem'
  have hinit_inv : inv [] (fun _ => 1) := by
    obtain ⟨xOpt, hxOpt, hobjOpt⟩ := (tauStar_isGreatest_primal S (fun _ => 1) (fun _ => 1)
      (fun _ => zero_le_one)).1
    refine ⟨fun _ => Or.inr (Or.inr rfl), fun _ _ => rfl,
      ⟨xOpt, hxOpt, hobjOpt, fun l => by simpa using (hxOpt.2 l).2⟩, ?_, fun _ h => by cases h⟩
    refine ⟨fun _ hx => hx.1, fun x hx y hy t ht0 ht1 hcomb => ?_⟩
    have hx_le : primalObj (fun _ => 1) x ≤ tauStarUnweighted S :=
      primalObj_le_tauStar (fun _ => zero_le_one) hx
    have hy_le : primalObj (fun _ => 1) y ≤ tauStarUnweighted S :=
      primalObj_le_tauStar (fun _ => zero_le_one) hy
    have hcomb_eq : (1 - t) * primalObj (fun _ => 1) x + t * primalObj (fun _ => 1) y =
        tauStarUnweighted S := by
      have h := hcomb.2.1
      simp_rw [primalObj_eq_sum] at h ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at h ⊢
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      simpa [mul_add, mul_assoc] using h
    refine ⟨⟨hx, by nlinarith, fun l => by simpa using (hx.2 l).2⟩,
      ⟨hy, by nlinarith, fun l => by simpa using (hy.2 l).2⟩⟩
  have hfinal := hfold_inv (List.finRange m) [] (fun _ => 1) (List.nodup_finRange m)
    (fun _ _ h => by cases h) hinit_inv
  have hx_eq : evalRAM (optHalfIntegralMatchingProg S_mat) =
      (List.finRange m).foldl (fun acc k => evalRAM (reduceCapStepProg S_mat tauStarQ acc k))
        (fun _ => 1) := by
    unfold optHalfIntegralMatchingProg
    simp only [evalRAM_bind, evalRAM_foldlRAM]
    rfl
  rw [← hx_eq] at hfinal
  obtain ⟨hx_vals, _, ⟨xStar, hxStar_mem⟩, _, hx_eq_star⟩ := hfinal
  have hx_eq_fun : (fun k => ((evalRAM (optHalfIntegralMatchingProg S_mat) k : ℚ) : ℝ)) =
    xStar := by
    funext k
    have hk_mem : k ∈ (List.finRange m).reverse ++ [] := by simp
    exact (hx_eq_star k hk_mem xStar hxStar_mem).symm
  refine ⟨hx_vals, hx_eq_fun ▸ hxStar_mem.1, hx_eq_fun ▸ hxStar_mem.2.1, ?_⟩
  intro hn1 hm1
  rw [totalOps_eq_fieldOps_add_ratOps]
  unfold optHalfIntegralMatchingProg
  simp only [fieldOps_bind, ratOps_bind]
  have htot_tc : fieldOps (optTwoCoverProg S_mat) + ratOps (optTwoCoverProg S_mat) ≤
      270016 * n ^ 5 * m ^ 3 := by
    rw [← totalOps_eq_fieldOps_add_ratOps]; exact hops_tc hn1 hm1
  set N := subgradIters n m 1 (1 / 5)
  have hf_step : ∀ (u : Fin m → ℚ) (k : Fin m),
      fieldOps (reduceCapStepProg S_mat tauStarQ u k) ≤ 2 * (N * (28 * m * n ^ 3)) := fun u k => by
    unfold reduceCapStepProg
    simp only [fieldOps_bind, fieldOps_doLeQ]
    have hf0 := fieldOps_incrementalBusemannProg_le hd S_mat (fun _ => 1)
      (Function.update u k 0) 1 N
    have hfH := fieldOps_incrementalBusemannProg_le hd S_mat (fun _ => 1)
      (Function.update u k (1 / 2)) 1 N
    dsimp only [N] at hf0 hfH ⊢
    split_ifs
    · simp only [fieldOps_pure]; omega
    · simp only [fieldOps_bind, fieldOps_doLeQ]
      split_ifs <;> simp only [fieldOps_pure] <;> omega
  have hr_step : ∀ (u : Fin m → ℚ) (k : Fin m),
      ratOps (reduceCapStepProg S_mat tauStarQ u k) ≤
        2 * (3 * m + N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) + 1) := fun u k => by
    unfold reduceCapStepProg
    simp only [ratOps_bind, ratOps_doLeQ]
    have hr0 := ratOps_incrementalBusemannProg_le S_mat (fun _ => 1) (Function.update u k 0) 1 N
    have hrH := ratOps_incrementalBusemannProg_le S_mat (fun _ => 1)
      (Function.update u k (1 / 2)) 1 N
    dsimp only [N] at hr0 hrH ⊢
    split_ifs
    · simp only [ratOps_pure]; omega
    · simp only [ratOps_bind, ratOps_doLeQ]
      split_ifs <;> simp only [ratOps_pure] <;> omega
  have hf_fold := fieldOps_foldlRAM_le (K := K) (B := 2 * (N * (28 * m * n ^ 3)))
    (fun u k => reduceCapStepProg S_mat tauStarQ u k) hf_step (fun _ => 1) (List.finRange m)
  have hr_fold := ratOps_foldlRAM_le (K := K)
    (B := 2 * (3 * m + N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) + 1))
    (fun u k => reduceCapStepProg S_mat tauStarQ u k) hr_step (fun _ => 1) (List.finRange m)
  simp only [List.length_finRange] at hf_fold hr_fold
  have hper := matching_step_ops_le hn1 hm1
  have hfold_tot : m * (2 * (N * (28 * m * n ^ 3))) +
      m * (2 * (3 * m + N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) + 1)) ≤
      1360000 * n ^ 5 * m ^ 4 := by
    have hfact : m * (2 * (N * (28 * m * n ^ 3))) +
        m * (2 * (3 * m + N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4) + 1)) =
        m * (2 * (N * (28 * m * n ^ 3) +
          (3 * m + N * (m * (n * Nat.clog 2 n + 4 * n + 7) + 3 * n + 4)) + 1)) := by ring
    rw [hfact]
    have hmul := Nat.mul_le_mul_left m hper
    have hpow : m * (1360000 * n ^ 5 * m ^ 3) = 1360000 * n ^ 5 * m ^ 4 := by ring
    rwa [hpow] at hmul
  have htc_m4 : 270016 * n ^ 5 * m ^ 3 ≤ 270016 * n ^ 5 * m ^ 4 := by
    have h1 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by omega)
    have h2 := Nat.mul_le_mul_left (270016 * n ^ 5) h1
    simpa [mul_assoc] using h2
  have hA : 270016 * n ^ 5 * m ^ 4 + 1360000 * n ^ 5 * m ^ 4 = 1630016 * n ^ 5 * m ^ 4 := by ring
  dsimp only [tauStarQ] at hf_fold hr_fold
  omega

end OptimalHalfIntegralMatchingAlgorithm

end Papers.arxiv_2608_13972
