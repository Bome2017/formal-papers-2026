module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_23801.AbsorbingTuple

/-!
# Reservoir Sets and Scale Counterexample in Dirac Graphs

Probabilistic reservoir construction and scale-coupling counterexample
for Section 2.2 of `arXiv:2602.23801v1` (*Colour diversity in spanning structures under Dirac-type
conditions* by Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang, and Zhifei Yan).

## Main declarations

- **Upper-bound counterexample**:
  `Papers.arxiv_2602_23801.lem_reservoir_large_m_counterexample`.
- **Repaired reservoir theorems**: `Papers.arxiv_2602_23801.exists_reservoir_set`,
  `Papers.arxiv_2602_23801.exists_reservoir_set_eq_mul`.

## Source correspondence

- Section 2.2: `lem_reservoir_large_m_counterexample`,
  `exists_reservoir_set`, `exists_reservoir_set_eq_mul`.

## Formalization Notes

In `arXiv:2602.23801v1`, `\label{lem:reservoir}` states `m ≤ ε n / (2 d)` independently of `C > 1`
for an excluded set `W` of size `|W| ≤ C m` and target `R ⊆ V(G) \ W` of exact size `|R| = d m`.
When `C > 2 d / ε` (e.g. `d = 1 / 8`, `ε = 1 / 4`, `C = 2`, `m = n`), `|W|` can reach
`(1 - d) n + 1 ≤ C m`, leaving `|V(G) \ W| = d m - 1 < d m`
(`lem_reservoir_large_m_counterexample`).
Moreover, `d m` need not be an integer. Tightening to `m ≤ ε n / (4 C)` and rounding to `⌊d m⌋₊`
restores the lemma (`exists_reservoir_set`, `exists_reservoir_set_eq_mul`).
-/

public section

namespace Papers.arxiv_2602_23801

open SimpleGraph Finset

/-! ### 1. Probabilistic Block-Sampling Helpers -/

section ReservoirHelpers

private lemma sq_log_lt_self {x : ℝ} (hx : 1 ≤ x) : (Real.log x) ^ 2 < x := by
  let t := Real.sqrt x
  have ht : 0 ≤ t := Real.sqrt_nonneg x
  have ht_sq : t ^ 2 = x := Real.sq_sqrt (by linarith)
  have hsum := Real.sum_le_exp_of_nonneg ht 4
  have hsum4 : ∑ i ∈ range 4, t ^ i / (i.factorial : ℝ) = 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hmul : 0 ≤ t * ((t - 3 / 2) ^ 2 + 15 / 4) :=
    mul_nonneg ht (by linarith [sq_nonneg (t - 3 / 2)])
  have hlog_lt : Real.log x < t :=
    (Real.log_lt_log (by linarith) (by linarith : x < Real.exp t)).trans_eq (Real.log_exp t)
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  nlinarith

private lemma card_filter_hits_le_three_quarters_mean {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (S : Finset α) (q : ℕ) :
    let p : ℝ := (#S : ℝ) / (Fintype.card α : ℝ)
    (#(univ.filter fun f : Fin q → α ↦
      (#(univ.filter fun i : Fin q ↦ f i ∈ S) : ℝ) ≤ (3 / 4 : ℝ) * (q : ℝ) * p) : ℝ) ≤
      (Fintype.card α : ℝ) ^ q * Real.exp (- (q : ℝ) * p / 60) := by
  intro p
  let N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hα
  let X (f : Fin q → α) := #(univ.filter fun i ↦ f i ∈ S)
  let B := univ.filter fun f : Fin q → α ↦ (X f : ℝ) ≤ (3 / 4 : ℝ) * (q : ℝ) * p
  have h1 : ∑ f : Fin q → α, Real.exp (- (1 / 5 : ℝ) * (X f : ℝ)) =
      (∑ a : α, if a ∈ S then Real.exp (- 1 / 5) else (1 : ℝ)) ^ q := by
    simp_rw [show ∀ f, Real.exp (- (1 / 5 : ℝ) * (X f : ℝ)) =
        ∏ i : Fin q, if f i ∈ S then Real.exp (- 1 / 5) else 1 from fun f ↦ by
      simp only [X, card_filter, Nat.cast_sum, mul_sum, Real.exp_sum]
      exact prod_congr rfl fun _ _ ↦ by split_ifs <;> simp [neg_div]]
    rw [← Fintype.prod_sum (fun (_ : Fin q) a ↦ if a ∈ S then Real.exp (- 1 / 5) else (1 : ℝ)),
      prod_const, card_univ, Fintype.card_fin]
  have h2 : ∑ a : α, (if a ∈ S then Real.exp (- 1 / 5) else (1 : ℝ)) ≤ N * Real.exp (- p / 6) := by
    have hexp_inv : Real.exp (- 1 / 5) * Real.exp (1 / 5) = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_le : Real.exp (- 1 / 5) ≤ 5 / 6 := by
      nlinarith [Real.add_one_le_exp (1 / 5 : ℝ), Real.exp_pos (- 1 / 5)]
    have h3 := sum_le_sum (s := (univ : Finset α)) fun a _ ↦
      show (if a ∈ S then Real.exp (- 1 / 5) else (1 : ℝ)) ≤
        1 - if a ∈ S then (1 / 6 : ℝ) else 0 by split_ifs <;> linarith
    have h4 : ∑ a : α, ((1 : ℝ) - if a ∈ S then (1 / 6 : ℝ) else 0) = N * (1 + - p / 6) := by
      simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_filter,
        filter_mem_eq_inter, univ_inter]
      have := mul_div_cancel₀ (#S : ℝ) hN.ne'; simp only [N, p] at this ⊢; linarith
    nlinarith [Real.add_one_le_exp (- p / 6)]
  have h3 : (#B : ℝ) * Real.exp (- (3 / 20 : ℝ) * (q : ℝ) * p) ≤ (N * Real.exp (- p / 6)) ^ q :=
    (by rw [sum_const, nsmul_eq_mul] : _ = ∑ _f ∈ B, _).trans_le <|
      (sum_le_sum fun f h ↦ Real.exp_le_exp.mpr (by linarith [(mem_filter.mp h).2])).trans <|
      (sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le).trans <|
      h1 ▸ pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) h2 q
  have h4 : (N * Real.exp (- p / 6)) ^ q =
      N ^ q * (Real.exp (- (3 / 20 : ℝ) * (q : ℝ) * p) * Real.exp (- (q : ℝ) * p / 60)) := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
  nlinarith [Real.exp_pos (- (3 / 20 : ℝ) * (q : ℝ) * p)]

private def pairCollisions {α : Type*} [DecidableEq α] {q : ℕ} (f : Fin q → α) : ℕ :=
  ∑ i : Fin q, ∑ j : Fin q, if i ≠ j then if f i = f j then 1 else 0 else 0

private lemma card_filter_pairCollisions_le {α : Type*} [Fintype α] [DecidableEq α]
    {q : ℕ} (hq : 1 ≤ q) :
    (#(univ.filter fun f : Fin q → α ↦
      2 * (q : ℝ) * (q : ℝ) ≤ (Fintype.card α : ℝ) * (pairCollisions f : ℝ)) : ℝ) ≤
      (1 / 2) * (Fintype.card α : ℝ) ^ q := by
  have hbij {i j : Fin q} (hij : i ≠ j) :
      Fintype.card α * #{f : Fin q → α | f i = f j} = Fintype.card α ^ q := by
    simpa [Fintype.card_fun] using card_bij
      (s := (univ : Finset α) ×ˢ univ.filter fun f : Fin q → α ↦ f i = f j)
      (t := univ) (fun p _ ↦ Function.update p.2 i p.1)
      (fun _ _ ↦ mem_univ _)
      (fun p₁ h₁ p₂ h₂ hE ↦ Prod.ext (by simpa using congrFun hE i) <| by
        funext k
        by_cases hk : k = i
        · subst hk
          have hj := congrFun hE j
          simp only [Function.update_of_ne hij.symm] at hj
          simp only [mem_product, mem_filter] at h₁ h₂
          rw [h₁.2.2, h₂.2.2, hj]
        · simpa [hk] using congrFun hE k)
      (fun f _ ↦ ⟨(f i, Function.update f i (f j)),
        by simp [hij.symm], by funext k; by_cases hk : k = i <;> simp [hk]⟩)
  have hCol : Fintype.card α * ∑ f : Fin q → α, pairCollisions f ≤ q * q * Fintype.card α ^ q := by
    dsimp only [pairCollisions]
    rw [sum_comm, mul_sum]
    refine (sum_le_sum fun i _ ↦ ?_).trans_eq
      (by simp; ring : ∑ _i : Fin q, ∑ _j : Fin q, Fintype.card α ^ q = _)
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, ite_true]
      rw [← sum_filter, ← card_eq_sum_ones, hbij hij]
  have hColR : (Fintype.card α : ℝ) * ∑ f : Fin q → α, (pairCollisions f : ℝ) ≤
      (q : ℝ) * (q : ℝ) * (Fintype.card α : ℝ) ^ q := by exact_mod_cast hCol
  let B₂ := univ.filter fun f : Fin q → α ↦
    2 * (q : ℝ) * (q : ℝ) ≤ (Fintype.card α : ℝ) * (pairCollisions f : ℝ)
  have hMarkov : (#B₂ : ℝ) * (2 * (q : ℝ) * (q : ℝ)) ≤
      ∑ f : Fin q → α, (Fintype.card α : ℝ) * (pairCollisions f : ℝ) :=
    (by rw [sum_const, nsmul_eq_mul] : _ = ∑ _f ∈ B₂, _).trans_le <|
      (sum_le_sum fun _ h ↦ (mem_filter.mp h).2).trans
      (sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
  rw [← mul_sum] at hMarkov
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  nlinarith [show (0 : ℝ) < (q : ℝ) * (q : ℝ) by positivity]

private lemma exists_reservoir_block {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hdeg : ∀ v : V, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    {U : Finset V} {q : ℕ} (hq_pos : 1 ≤ q)
    (hCompl : (#(univ \ U) : ℝ) ≤ (3 / 8) * ε * (Fintype.card V : ℝ))
    (hq_hi : (q : ℝ) ≤ (ε / 128) * (Fintype.card V : ℝ))
    (hunion : (Fintype.card V : ℝ) ^ 2 * Real.exp (- (13 / 480) * ε * (q : ℝ)) < 1 / 2) :
    ∃ B : Finset V, B ⊆ U ∧ #B = q ∧
      ∀ x y : V, (19 / 16) * ε * (q : ℝ) ≤
        (#(G.neighborFinset x ∩ G.neighborFinset y ∩ B) : ℝ) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hq_rpos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hn_pos : 0 < n := by
    by_contra! hn0
    linarith [hq_hi.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn0)]
  have hU_ge : (13 / 16) * n ≤ (#U : ℝ) := by
    have hsumR : (#(univ \ U) : ℝ) + (#U : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast (by simpa using card_sdiff_add_card_eq_card (subset_univ U))
    dsimp only [n] at *; nlinarith
  have hU_le : (#U : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (card_le_univ U)
  have hU_pos : 0 < Fintype.card U := by
    rw [Fintype.card_coe]
    exact_mod_cast (lt_of_lt_of_le (by positivity) hU_ge : (0 : ℝ) < #U)
  let Ω := Fin q → U
  let N_U : ℝ := (#U : ℝ)
  have hNU_eq : (Fintype.card U : ℝ) = N_U := by simp [N_U]
  have hNU_pos : 0 < N_U := lt_of_lt_of_le (by positivity) hU_ge
  let S_xy (p : V × V) : Finset U :=
    univ.filter fun u : U ↦ u.1 ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2
  have hS_xy_ge (p : V × V) : (13 / 8) * ε * n ≤ (#(S_xy p) : ℝ) := by
    have hBij : #(S_xy p) = #(G.neighborFinset p.1 ∩ G.neighborFinset p.2 ∩ U) :=
      card_bij (fun u _ ↦ u.1)
        (fun u hu ↦ mem_inter.mpr ⟨(mem_filter.mp hu).2, u.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, (mem_inter.mp hv).2⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hv).1⟩, rfl⟩)
    rw [hBij]
    let CN := G.neighborFinset p.1 ∩ G.neighborFinset p.2
    have hSplit : #CN ≤ #(CN ∩ U) + #(univ \ U) := by
      have hSub : CN ⊆ (CN ∩ U) ∪ (univ \ U) := fun v hv ↦
        if hvU : v ∈ U then mem_union_left _ (mem_inter.mpr ⟨hv, hvU⟩)
        else mem_union_right _ (mem_sdiff.mpr ⟨mem_univ v, hvU⟩)
      exact (card_le_card hSub).trans (card_union_le _ _)
    have hSplitR : (#CN : ℝ) ≤ (#(CN ∩ U) : ℝ) + (#(univ \ U) : ℝ) := by exact_mod_cast hSplit
    have hCN_ge := two_mul_card_le_card_neighborFinset_inter G hdeg p.1 p.2
    dsimp only [CN, n] at *; linarith
  let B₁ (p : V × V) : Finset Ω :=
    univ.filter fun f : Ω ↦
      (#(univ.filter fun i : Fin q ↦ f i ∈ S_xy p) : ℝ) ≤ (39 / 32) * ε * (q : ℝ)
  have hB₁ (p : V × V) : (#(B₁ p) : ℝ) ≤ N_U ^ q * Real.exp (- (13 / 480) * ε * (q : ℝ)) := by
    let pr : ℝ := (#(S_xy p) : ℝ) / N_U
    have hpr_ge : (13 / 8) * ε ≤ pr := by
      rw [le_div_iff₀ hNU_pos]
      exact (mul_le_mul_of_nonneg_left hU_le (by positivity)).trans (hS_xy_ge p)
    have hSub : B₁ p ⊆ univ.filter fun f : Ω ↦
        (#(univ.filter fun i : Fin q ↦ f i ∈ S_xy p) : ℝ) ≤ (3 / 4 : ℝ) * (q : ℝ) * pr :=
      fun f hf ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.trans (by nlinarith)⟩
    have hChern : (#(univ.filter fun f : Ω ↦
        (#(univ.filter fun i : Fin q ↦ f i ∈ S_xy p) : ℝ) ≤ (3 / 4 : ℝ) * (q : ℝ) * pr) : ℝ) ≤
        N_U ^ q * Real.exp (- (q : ℝ) * pr / 60) := by
      have h0 := card_filter_hits_le_three_quarters_mean hU_pos (S_xy p) q
      dsimp only at h0; rwa [hNU_eq] at h0
    have hexp_le : - (q : ℝ) * pr / 60 ≤ - (13 / 480) * ε * (q : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hpr_ge hq_rpos.le]
    exact ((Nat.cast_le.mpr (card_le_card hSub)).trans hChern).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (pow_nonneg hNU_pos.le q))
  let B₂ : Finset Ω :=
    univ.filter fun f : Ω ↦ 2 * (q : ℝ) * (q : ℝ) ≤ N_U * (pairCollisions f : ℝ)
  have hB₂ : (#B₂ : ℝ) ≤ (1 / 2) * N_U ^ q := by
    simpa [B₂, Ω, hNU_eq] using card_filter_pairCollisions_le (α := U) hq_pos
  have ⟨f, hf⟩ : ∃ f : Ω, f ∉ univ.biUnion B₁ ∪ B₂ := by
    by_contra hAll; push Not at hAll
    have hCardΩ : (Fintype.card Ω : ℝ) = N_U ^ q := by simp [Ω, N_U]
    have h1 : N_U ^ q ≤ (#(univ.biUnion B₁ ∪ B₂) : ℝ) := by
      rw [← hCardΩ]; exact_mod_cast (card_le_card fun x _ ↦ hAll x).trans_eq' card_univ.symm
    have h2 : (#(univ.biUnion B₁ ∪ B₂) : ℝ) ≤ (∑ p : V × V, (#(B₁ p) : ℝ)) + (#B₂ : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)
    have h3 : ∑ p : V × V, (#(B₁ p) : ℝ) ≤
        n ^ 2 * (N_U ^ q * Real.exp (- (13 / 480) * ε * (q : ℝ))) :=
      (sum_le_sum fun p _ ↦ hB₁ p).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; simp [n, sq])
    have h4 := mul_lt_mul_of_pos_right hunion (pow_pos hNU_pos q)
    linarith
  let D : Finset (Fin q) := univ.filter fun i : Fin q ↦ ∃ j : Fin q, i ≠ j ∧ f i = f j
  have hD_le_col : #D ≤ pairCollisions f :=
    (by rw [card_eq_sum_ones] : #D = ∑ _i ∈ D, 1).trans_le <|
      (sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
        simp only [sum_eq_zero_iff, mem_univ, true_implies, ite_eq_right_iff, one_ne_zero,
          imp_false] at h0
        obtain ⟨j, hij, heq⟩ := (mem_filter.mp hi).2
        exact h0 j hij heq).trans (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  have hD_lt : (#D : ℝ) < (1 / 32) * ε * (q : ℝ) := by
    have hNotB₂ : N_U * (pairCollisions f : ℝ) < 2 * (q : ℝ) * (q : ℝ) := by
      simpa [B₂] using mt (fun h ↦ mem_union_right _ (mem_filter.mpr ⟨mem_univ f, h⟩)) hf
    have h1 : N_U * (#D : ℝ) < 2 * (q : ℝ) * (q : ℝ) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hD_le_col) hNU_pos.le).trans_lt hNotB₂
    have h2 : 2 * (q : ℝ) ≤ (1 / 32) * ε * N_U := by dsimp only [N_U] at *; nlinarith
    nlinarith
  let S₀ : Finset V := (univ \ D).image fun i : Fin q ↦ (f i).1
  have hS₀_sub : S₀ ⊆ U := by
    rintro v hv; obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact (f i).2
  have hS₀_le_q : #S₀ ≤ q :=
    (card_image_le (s := univ \ D)).trans ((card_le_univ _).trans_eq (Fintype.card_fin q))
  have hq_le_U : q ≤ #U := by
    exact_mod_cast (hq_hi.trans (by dsimp only [n] at *; nlinarith) : (q : ℝ) ≤ #U)
  obtain ⟨B, hS₀B, hBU, hB_card⟩ := exists_subsuperset_card_eq hS₀_sub hS₀_le_q hq_le_U
  refine ⟨B, hBU, hB_card, fun x y ↦ ?_⟩
  let F_xy := univ.filter fun i : Fin q ↦ f i ∈ S_xy (x, y)
  have hF_gt : (39 / 32) * ε * (q : ℝ) < (#F_xy : ℝ) := by
    simpa [B₁, F_xy] using mt (fun h ↦
      mem_union_left _ (mem_biUnion.mpr ⟨(x, y), mem_univ _, mem_filter.mpr ⟨mem_univ f, h⟩⟩)) hf
  have hInjOn : Set.InjOn (fun i : Fin q ↦ (f i).1) ↑(F_xy \ D) := by
    intro i₁ hi₁ i₂ hi₂ hEq; by_contra hne
    exact (mem_sdiff.mp (mem_coe.mp hi₁)).2 (mem_filter.mpr ⟨mem_univ _, i₂, hne, Subtype.ext hEq⟩)
  have hImgSub : (F_xy \ D).image (fun i : Fin q ↦ (f i).1) ⊆
      G.neighborFinset x ∩ G.neighborFinset y ∩ B := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨hiF, hiNotD⟩ := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp hiF).2).2,
      hS₀B (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ i, hiNotD⟩, rfl⟩)⟩
  have hCardImgR : (#(F_xy \ D) : ℝ) ≤ (#(G.neighborFinset x ∩ G.neighborFinset y ∩ B) : ℝ) := by
    exact_mod_cast (card_image_of_injOn hInjOn).symm.trans_le (card_le_card hImgSub)
  have hSdiffR : (#F_xy : ℝ) ≤ (#(F_xy \ D) : ℝ) + (#D : ℝ) := by
    have := card_sdiff_add_card_inter F_xy D
    have := card_le_card (inter_subset_right (s₁ := F_xy) (s₂ := D))
    exact_mod_cast (by omega : #F_xy ≤ #(F_xy \ D) + #D)
  linarith

private lemma exists_reservoir_blocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hdeg : ∀ v : V, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ))
    {W_fin : Finset V} {q : ℕ} (hq_pos : 1 ≤ q)
    (hq_hi : (q : ℝ) ≤ (ε / 128) * (Fintype.card V : ℝ))
    (hunion : (Fintype.card V : ℝ) ^ 2 * Real.exp (- (13 / 480) * ε * (q : ℝ)) < 1 / 2)
    (t : ℕ) (hBudget : (#W_fin : ℝ) + (t : ℝ) * (q : ℝ) ≤ (3 / 8) * ε * (Fintype.card V : ℝ)) :
    ∃ B : Fin t → Finset V,
      (∀ j : Fin t, Disjoint (B j) W_fin) ∧
      (∀ j₁ j₂ : Fin t, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
      (∀ j : Fin t, #(B j) = q) ∧
      ∀ (j : Fin t) (x y : V), (19 / 16) * ε * (q : ℝ) ≤
        (#(G.neighborFinset x ∩ G.neighborFinset y ∩ B j) : ℝ) := by
  induction t with
  | zero => exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ t ih =>
    have hBudget' : (#W_fin : ℝ) + (t : ℝ) * (q : ℝ) ≤ (3 / 8) * ε * (Fintype.card V : ℝ) := by
      push_cast at hBudget; nlinarith
    obtain ⟨B, hBW, hBB, hBcard, hBcn⟩ := ih hBudget'
    let F : Finset V := W_fin ∪ univ.biUnion B
    let U : Finset V := univ \ F
    have hComplEq : univ \ U = F := by ext v; simp [U]
    have hF_le : #F ≤ #W_fin + t * q := by
      refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      exact card_biUnion_le.trans ((sum_le_sum fun j _ ↦ (hBcard j).le).trans (by simp))
    have hCompl : (#(univ \ U) : ℝ) ≤ (3 / 8) * ε * (Fintype.card V : ℝ) := by
      rw [hComplEq]; exact (by exact_mod_cast hF_le : (#F : ℝ) ≤ _).trans hBudget'
    obtain ⟨B_last, hB_subU, hB_last_card, hB_last_cn⟩ :=
      exists_reservoir_block G hε hε_le hdeg hq_pos hCompl hq_hi hunion
    have hDisjF : Disjoint B_last F := Finset.disjoint_left.mpr fun v hvB hvF ↦
      (mem_sdiff.mp (hB_subU hvB)).2 hvF
    have hDisjW : Disjoint B_last W_fin := hDisjF.mono_right subset_union_left
    have hDisjB : ∀ j : Fin t, Disjoint B_last (B j) := fun j ↦
      hDisjF.mono_right ((subset_biUnion_of_mem B (mem_univ j)).trans subset_union_right)
    refine ⟨Fin.snoc B B_last,
      Fin.lastCases (by simpa using hDisjW) fun j ↦ by simpa using hBW j,
      Fin.lastCases (Fin.lastCases (fun h ↦ absurd rfl h) fun j _ ↦ by simpa using hDisjB j)
        fun i ↦ Fin.lastCases (fun _ ↦ by simpa using (hDisjB i).symm)
          fun j hij ↦ by simpa using hBB i j fun e ↦ hij (congrArg Fin.castSucc e),
      Fin.lastCases (by simpa using hB_last_card) fun j ↦ by simpa using hBcard j,
      Fin.lastCases (by simpa using hB_last_cn) fun j x y ↦ by simpa using hBcn j x y⟩

private lemma sq_mul_exp_neg_three_log_lt_half {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ 2 * Real.exp (- 3 * Real.log (n : ℝ)) < 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : Real.exp (3 * Real.log (n : ℝ)) = (n : ℝ) ^ 3 := by
    rw [show 3 * Real.log (n : ℝ) = Real.log (n : ℝ) + (Real.log (n : ℝ) + Real.log (n : ℝ))
        by ring, Real.exp_add, Real.exp_add, Real.exp_log hn_pos]
    ring
  rw [show - 3 * Real.log (n : ℝ) = - (3 * Real.log (n : ℝ)) by ring, Real.exp_neg, hexp,
    ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  nlinarith

end ReservoirHelpers

/-! ### 2. Reservoir Counterexample and Repaired Reservoir Theorems -/

/-- Counterexample showing that the uncoupled upper bound `m ≤ ε * n / (2 * d)` in the reservoir
statement does not guarantee the existence of a subset `R ⊆ Wᶜ` of cardinality `d * m` (or
`⌊d * m⌋₊`) when `|W| ≤ C * m`: for `d = 1 / 8`, `ε = 1 / 4`, `C = 2`, and every threshold `n₀`,
taking `k = max n₀ 2` and `n = m = 8 * k` on the complete graph `⊤ : SimpleGraph (Fin n)` with
`W = {x | x.val < 7 * k + 1} ⊂ Set.univ` satisfies all degree, scale, and excluded-set hypotheses
with exact integer `d * m = k`, yet `Wᶜ` has size `k - 1 < k`. -/
theorem lem_reservoir_large_m_counterexample (n₀ : ℕ) :
    let d : ℝ := 1 / 8
    let ε : ℝ := 1 / 4
    let C : ℝ := 2
    0 < d ∧ d ≤ 1 / 2 ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 < C ∧
    ∃ (n m k : ℕ),
      2 ≤ k ∧ n = 8 * k ∧ m = n ∧
      n₀ ≤ Fintype.card (Fin n) ∧
      (Real.log (Fintype.card (Fin n) : ℝ)) ^ 2 ≤ (m : ℝ) ∧
      (m : ℝ) ≤ ε * (Fintype.card (Fin n) : ℝ) / (2 * d) ∧
      d * (m : ℝ) = (k : ℝ) ∧
      (∀ v : Fin n,
        (1 / 2 + ε) * (Fintype.card (Fin n) : ℝ) ≤ ((⊤ : SimpleGraph (Fin n)).degree v : ℝ)) ∧
      ∃ W : Set (Fin n),
        W ⊂ Set.univ ∧
        (W.ncard : ℝ) ≤ C * (m : ℝ) ∧
        ∀ R : Set (Fin n), R ⊆ Wᶜ →
          (R.ncard : ℝ) ≠ d * (m : ℝ) ∧ R.ncard ≠ ⌊d * (m : ℝ)⌋₊ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  let k := max n₀ 2
  have hk2 : 2 ≤ k := le_max_right n₀ 2
  have hk_n₀ : n₀ ≤ k := le_max_left n₀ 2
  let n := 8 * k
  refine ⟨n, n, k, hk2, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]
    exact (sq_log_lt_self (by exact_mod_cast (by omega : 1 ≤ n))).le
  · rw [Fintype.card_fin]; ring_nf; exact le_rfl
  · push_cast [n]; ring
  · intro v
    rw [Fintype.card_fin, complete_graph_degree, Fintype.card_fin]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ n)
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hnR : (n : ℝ) = 8 * (k : ℝ) := by push_cast [n]; ring
    rw [hsub]; linarith
  · let W_fin : Finset (Fin n) := univ.filter fun x : Fin n ↦ x.val < 7 * k + 1
    let W : Set (Fin n) := ↑W_fin
    have hW_card : W.ncard = 7 * k + 1 := by
      rw [Set.ncard_coe_finset]
      refine (card_bij (fun (x : Fin n) _ ↦ x.val)
        (fun x hx ↦ mem_range.mpr (mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, by have := mem_range.mp hi; omega⟩,
          mem_filter.mpr ⟨mem_univ _, mem_range.mp hi⟩, rfl⟩)).trans (card_range _)
    have hWc_card : Wᶜ.ncard = k - 1 := by
      have hSum := Set.ncard_add_ncard_compl W
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hW_card] at hSum; omega
    refine ⟨W, ⟨Set.subset_univ W, fun hUniv ↦ ?_⟩, ?_, fun R hR ↦ ?_⟩
    · have hx : (⟨7 * k + 1, by omega⟩ : Fin n) ∈ W := hUniv (Set.mem_univ _)
      simp [W, W_fin] at hx
    · rw [hW_card]; exact_mod_cast (by omega : 7 * k + 1 ≤ 2 * n)
    · have hR_lt : R.ncard < k :=
        ((Set.ncard_le_ncard hR (Set.toFinite _)).trans_eq hWc_card).trans_lt (by omega)
      have hdm : (1 / 8 : ℝ) * (n : ℝ) = (k : ℝ) := by push_cast [n]; ring
      have hfloor : ⌊(1 / 8 : ℝ) * (n : ℝ)⌋₊ = k := by rw [hdm, Nat.floor_natCast]
      exact ⟨by rw [hdm]; exact_mod_cast hR_lt.ne, by rw [hfloor]; exact hR_lt.ne⟩

/-- Reservoir existence in Dirac graphs: for every `0 < d ≤ 1 / 2`, `0 < ε ≤ 1 / 2`, and `C > 1`,
there exists `n₀` such that for every `n`-vertex graph `G` (`n ≥ n₀`) with minimum degree at least
`(1 / 2 + ε) * n`, every integer `m` with `(log n) ^ 2 ≤ m ≤ ε * n / (4 * C)`, and every excluded
set `W ⊆ V` with `|W| ≤ C * m`, there exists a reservoir set `R ⊆ Wᶜ` of cardinality `⌊d * m⌋₊` in
which every pair of vertices `x, y : V` has at least `ε * |R|` common neighbors. -/
theorem exists_reservoir_set {d ε C : ℝ} (hd : 0 < d) (hd_le : d ≤ 1 / 2)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) (hC : 1 < C) :
    ∃ n₀ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V →
        (∀ v : V, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
        ∀ m : ℕ, (Real.log (Fintype.card V : ℝ)) ^ 2 ≤ (m : ℝ) →
          (m : ℝ) ≤ ε * (Fintype.card V : ℝ) / (4 * C) →
          ∀ W : Set V, (W.ncard : ℝ) ≤ C * (m : ℝ) →
            ∃ R : Set V,
              R ⊆ Wᶜ ∧
              R.ncard = ⌊d * (m : ℝ)⌋₊ ∧
              ∀ x y : V,
                ε * (R.ncard : ℝ) ≤ ((G.neighborSet x ∩ G.neighborSet y ∩ R).ncard : ℝ) := by
  let L_thr : ℝ := max (16 / d) (46080 / (13 * ε * d))
  let n₀ : ℕ := max 20 (⌈Real.exp L_thr⌉₊ + 1)
  refine ⟨n₀, fun {V} _ G _ hn₀ hdeg m hm_lo hm_hi W hW ↦ ?_⟩
  classical
  let n := Fintype.card V
  have hn20 : 20 ≤ n := (le_max_left _ _).trans hn₀
  have hlog_ge : L_thr ≤ Real.log (n : ℝ) := by
    have hlt : ⌈Real.exp L_thr⌉₊ < n := Nat.lt_of_succ_le ((le_max_right _ _).trans hn₀)
    have hexp_le : Real.exp L_thr ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
  have hlog1 : 16 / d ≤ Real.log (n : ℝ) := (le_max_left _ _).trans hlog_ge
  have hlog2 : 46080 / (13 * ε * d) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlog_ge
  have hlog_ge32 : 32 ≤ Real.log (n : ℝ) := by
    have : (32 : ℝ) ≤ 16 / d := by rw [le_div_iff₀ hd]; linarith
    linarith
  have hdm_ge : 256 ≤ d * (m : ℝ) := by
    have h1 : 16 ≤ d * Real.log (n : ℝ) := by linarith [(div_le_iff₀ hd).mp hlog1]
    have h2 : 16 * 32 ≤ (d * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
      mul_le_mul h1 hlog_ge32 (by norm_num) (by positivity)
    have h3 : (d * Real.log (n : ℝ)) * Real.log (n : ℝ) ≤ d * (m : ℝ) := by
      rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left hm_lo hd.le
    linarith
  let k : ℕ := ⌊d * (m : ℝ)⌋₊
  have hk_le_dm : (k : ℝ) ≤ d * (m : ℝ) := Nat.floor_le (by positivity)
  have hdm_lt_k1 : d * (m : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  let q : ℕ := k / 16
  let rem : ℕ := k % 16
  have hk_div : 16 * q + rem = k := Nat.div_add_mod k 16
  have hrem_lt : rem < 16 := Nat.mod_lt k (by omega)
  have hq_ge_dm32 : d * (m : ℝ) / 32 ≤ (q : ℝ) := by
    have hk_eq : (16 : ℝ) * (q : ℝ) + (rem : ℝ) = (k : ℝ) := by exact_mod_cast hk_div
    have hremR : (rem : ℝ) ≤ 15 := by exact_mod_cast (Nat.lt_succ_iff.mp hrem_lt)
    linarith
  have hq_ge6 : 6 ≤ q := by exact_mod_cast (by linarith : (6 : ℝ) ≤ (q : ℝ))
  have hm_bound : C * (m : ℝ) ≤ (ε / 4) * (n : ℝ) := by
    have := (le_div_iff₀ (show 0 < 4 * C by linarith)).mp hm_hi
    dsimp only [n] at *; linarith
  have hq_hi : (q : ℝ) ≤ (ε / 128) * (n : ℝ) := by
    have h16q : 16 * (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 16 * q ≤ k)
    have hdm_half : d * (m : ℝ) ≤ (1 / 2) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hd_le (Nat.cast_nonneg m)
    have hm_le_Cm : (m : ℝ) ≤ C * (m : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  have hunion : (n : ℝ) ^ 2 * Real.exp (- (13 / 480) * ε * (q : ℝ)) < 1 / 2 := by
    have h1 : 46080 ≤ (13 * ε * d) * Real.log (n : ℝ) := by
      linarith [(div_le_iff₀ (show 0 < 13 * ε * d by positivity)).mp hlog2]
    have h2 : 46080 * Real.log (n : ℝ) ≤ (13 * ε * d) * (Real.log (n : ℝ)) ^ 2 := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (13 * ε * d) * (Real.log (n : ℝ)) ^ 2 ≤ (13 * ε) * (d * (m : ℝ)) := by
      rw [mul_assoc (13 * ε)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_lo hd.le) (by positivity)
    have h4 : 3 * Real.log (n : ℝ) ≤ (13 / 480) * ε * (q : ℝ) := by
      have hq_mul := mul_le_mul_of_nonneg_left hq_ge_dm32 (show 0 ≤ (13 / 480) * ε by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans_lt
      (sq_mul_exp_neg_three_log_lt_half (by omega : 3 ≤ n))
  let W_fin : Finset V := W.toFinset
  have hW_fin_eq : (#W_fin : ℝ) = (W.ncard : ℝ) := by rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hBudget : (#W_fin : ℝ) + (16 : ℕ) * (q : ℝ) ≤ (3 / 8) * ε * (n : ℝ) := by
    have h16q : (16 : ℝ) * (q : ℝ) ≤ d * (m : ℝ) :=
      (show (16 : ℝ) * (q : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 16 * q ≤ k)).trans hk_le_dm
    have hd_half : d * (m : ℝ) ≤ (1 / 2) * C * (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    push_cast; linarith
  obtain ⟨B, hBW, hBB, hBcard, hBcn⟩ :=
    exists_reservoir_blocks G hε hε_le hdeg (by omega : 1 ≤ q) hq_hi hunion 16 hBudget
  let B_union : Finset V := univ.biUnion B
  have hBu_sub : B_union ⊆ univ \ W_fin := fun v hv ↦ by
    obtain ⟨j, _, hvj⟩ := mem_biUnion.mp hv
    exact mem_sdiff.mpr ⟨mem_univ v, Finset.disjoint_left.mp (hBW j) hvj⟩
  have hBu_card : #B_union = 16 * q := by
    rw [card_biUnion (fun i _ j _ hij ↦ hBB i j hij)]; simp [hBcard]
  have hk_le_compl : k ≤ #(univ \ W_fin) := by
    have hsumR : (#W_fin : ℝ) + (#(univ \ W_fin) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by simpa [add_comm, n] using card_sdiff_add_card_eq_card (subset_univ W_fin))
    have hd_half : d * (m : ℝ) ≤ (1 / 2) * C * (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hε_bound : (3 / 8) * ε * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast (by linarith : (k : ℝ) ≤ (#(univ \ W_fin) : ℝ))
  obtain ⟨R_fin, hBu_R, hR_compl, hR_card⟩ :=
    exists_subsuperset_card_eq hBu_sub (by omega : #B_union ≤ k) hk_le_compl
  refine ⟨↑R_fin, fun v hv hvW ↦ (mem_sdiff.mp (hR_compl (mem_coe.mp hv))).2
    (Set.mem_toFinset.mpr hvW), by rw [Set.ncard_coe_finset, hR_card], fun x y ↦ ?_⟩
  rw [Set.ncard_coe_finset, hR_card]
  have hSetEq : G.neighborSet x ∩ G.neighborSet y ∩ (↑R_fin : Set V) =
      ↑(G.neighborFinset x ∩ G.neighborFinset y ∩ R_fin) := by
    ext z; simp only [Set.mem_inter_iff, mem_coe, mem_inter, mem_neighborSet, mem_neighborFinset]
  rw [hSetEq, Set.ncard_coe_finset]
  let CN := G.neighborFinset x ∩ G.neighborFinset y
  have hDisjCN : ∀ i ∈ (univ : Finset (Fin 16)), ∀ j ∈ (univ : Finset (Fin 16)),
      i ≠ j → Disjoint (CN ∩ B i) (CN ∩ B j) :=
    fun i _ j _ hij ↦ (hBB i j hij).mono inter_subset_right inter_subset_right
  have hBiU_eq : CN ∩ B_union = univ.biUnion fun j : Fin 16 ↦ CN ∩ B j := by
    ext v; simp [B_union, mem_biUnion]
  have hSumCN : (19 : ℝ) * ε * (q : ℝ) ≤ (#(CN ∩ B_union) : ℝ) := by
    rw [hBiU_eq, card_biUnion hDisjCN, Nat.cast_sum]
    refine (by ring : (19 : ℝ) * ε * (q : ℝ) = (16 : ℝ) * ((19 / 16) * ε * (q : ℝ))).trans_le ?_
    exact (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num :
        _ = ∑ _j : Fin 16, _).trans_le (sum_le_sum fun j _ ↦ hBcn j x y)
  have hMono : (#(CN ∩ B_union) : ℝ) ≤ (#(CN ∩ R_fin) : ℝ) := by
    exact_mod_cast card_le_card (inter_subset_inter_left hBu_R)
  have hk_le_19q : ε * (k : ℝ) ≤ (19 : ℝ) * ε * (q : ℝ) := by
    have hk_eq : (k : ℝ) = 16 * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hk_div.symm
    have hremR : (rem : ℝ) ≤ 15 := by exact_mod_cast (Nat.lt_succ_iff.mp hrem_lt)
    have hqR : (6 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge6
    nlinarith
  exact (hk_le_19q.trans hSumCN).trans hMono

/-- Exact-integer corollary of `exists_reservoir_set`: whenever `d * m` is a natural number, the
reservoir `R ⊆ Wᶜ` satisfies `(R.ncard : ℝ) = d * m`. -/
theorem exists_reservoir_set_eq_mul {d ε C : ℝ} (hd : 0 < d) (hd_le : d ≤ 1 / 2)
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) (hC : 1 < C) :
    ∃ n₀ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        n₀ ≤ Fintype.card V →
        (∀ v : V, (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) →
        ∀ m : ℕ, (Real.log (Fintype.card V : ℝ)) ^ 2 ≤ (m : ℝ) →
          (m : ℝ) ≤ ε * (Fintype.card V : ℝ) / (4 * C) →
          (∃ k : ℕ, (k : ℝ) = d * (m : ℝ)) →
          ∀ W : Set V, (W.ncard : ℝ) ≤ C * (m : ℝ) →
            ∃ R : Set V,
              R ⊆ Wᶜ ∧
              (R.ncard : ℝ) = d * (m : ℝ) ∧
              ∀ x y : V,
                ε * (R.ncard : ℝ) ≤ ((G.neighborSet x ∩ G.neighborSet y ∩ R).ncard : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_reservoir_set hd hd_le hε hε_le hC
  refine ⟨n₀, fun {V} _ G _ hV hdeg m hm_lo hm_hi ⟨k, hk⟩ W hW ↦ ?_⟩
  obtain ⟨R, hRW, hRcard, hRcn⟩ := hn₀ G hV hdeg m hm_lo hm_hi W hW
  exact ⟨R, hRW, by rw [hRcard, ← hk, Nat.floor_natCast], hRcn⟩

end Papers.arxiv_2602_23801
