module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Papers.arxiv_2602_21275.AlgebraicIndependence
public import Papers.arxiv_2602_21275.Collinearity
public import Papers.arxiv_2602_21275.Classification
public import Papers.arxiv_2602_21275.MainTheorem
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finitary Quantitative Bounds for Half-Size No-Three-Collinear Sets

This module proves the finitary quantitative bounds noted in the Remark of Section 1 of
Putterman, Sawhney, and Valiant, *On infinite sets with no $3$ on a line* (`arXiv:2602.21275`,
`CC0 1.0`, `main_single_clean3.tex`):

1. **Iterative $O(\log k)$ upper bound**: any finite planar set `S` satisfying
   `HasHalfNoThreeCollinear S` can be partitioned into at most `Nat.clog 2 (S.card + 1)` (and
   for `2 ≤ S.card`, at most `2 * (Real.log S.card / Real.log 2)`) `NoThreeCollinear` subsets.
2. **Ramsey-based $\Omega(\log k / \log \log k)$ lower bound**: for every `N ≥ 14` (on the pair
   set `finPairPointSet t N` of size `N.choose 2`) and for **every** cardinality `k ≥ 91` (by
   monotone interpolation between `N.choose 2` and `(N + 1).choose 2`), there exists a `k`-point
   planar set `S` satisfying `HasHalfNoThreeCollinear S` whose every finite cover or partition by
   `NoThreeCollinear` subsets requires at least `c * (Real.log S.card / Real.log (Real.log S.card))`
   pieces.

## Main declarations

* `Papers.«arxiv-2602.21275».exists_partition_noThreeCollinear_card_le_clog`,
  `Papers.«arxiv-2602.21275».exists_partition_noThreeCollinear_card_le_log`: iterative
  $O(\log k)$ upper bounds on `NoThreeCollinear` partitions.
* `Papers.«arxiv-2602.21275».multicolorCliqueRamsey_const_three_le`,
  `Papers.«arxiv-2602.21275».lt_multicolorCliqueRamsey_three_of_finPairPointSet_cover`,
  `Papers.«arxiv-2602.21275».finPairPointSet_cover_log_div_log_log_le`,
  `Papers.«arxiv-2602.21275».exists_finset_half_noThreeCollinear_omega_log_div_log_log`:
  $\Omega(\log k / \log \log k)$ lower bound on `finPairPointSet t N` for all `N ≥ 14`.
* `Papers.«arxiv-2602.21275».exists_finset_card_eq_half_noThreeCollinear_omega_log_div_log_log`
  and its disjoint partition counterpart
  `exists_finset_card_eq_half_noThreeCollinear_partition_omega_log_div_log_log` (in
  `Papers.«arxiv-2602.21275»`): all-`k ≥ 91` finitary $\Omega(\log k / \log \log k)$ lower bounds
  in cover and disjoint partition form.

## Source correspondence

* `main_single_clean3.tex`:
  - Section 1, Finitary Remark (line 249):
    `Papers.«arxiv-2602.21275».exists_partition_noThreeCollinear_card_le_clog`,
    `Papers.«arxiv-2602.21275».exists_partition_noThreeCollinear_card_le_log`,
    `Papers.«arxiv-2602.21275».multicolorCliqueRamsey_const_three_le`,
    `Papers.«arxiv-2602.21275».lt_multicolorCliqueRamsey_three_of_finPairPointSet_cover`,
    `Papers.«arxiv-2602.21275».finPairPointSet_cover_log_div_log_log_le`,
    `Papers.«arxiv-2602.21275».exists_finset_half_noThreeCollinear_omega_log_div_log_log`,
    `Papers.«arxiv-2602.21275».exists_finset_card_eq_half_noThreeCollinear_omega_log_div_log_log`,
    and `exists_finset_card_eq_half_noThreeCollinear_partition_omega_log_div_log_log` (in
    `Papers.«arxiv-2602.21275»`).

## Formalization notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2602_21275

/-! ### Section 1: Finitary $O(\log k)$ Upper Bound -/

section FinitaryUpperBound

private lemma clog_sdiff_add_one_lt_clog_add_one {n p : ℕ} (hn : 1 ≤ n) (hp : p ≤ n)
    (hnp : n ≤ 2 * p) :
    Nat.clog 2 ((n - p) + 1) + 1 ≤ Nat.clog 2 (n + 1) := by
  have hpos : 0 < Nat.clog 2 (n + 1) := Nat.clog_pos (by decide) (by omega)
  cases hc : Nat.clog 2 (n + 1) with
  | zero => exact absurd hc hpos.ne'
  | succ c =>
    refine Nat.succ_le_succ (Nat.clog_le_of_le_pow ?_)
    have hpow : n + 1 ≤ 2 ^ (c + 1) := by
      rw [← hc]
      exact Nat.le_pow_clog (by decide) (n + 1)
    rw [Nat.pow_succ] at hpow
    omega

/-- Iterative $O(\log k)$ upper bound (exact `Nat.clog` form): any finite planar set `S`
satisfying `HasHalfNoThreeCollinear S` can be partitioned into at most `Nat.clog 2 (S.card + 1)`
finite subsets each having no three collinear points. -/
theorem exists_partition_noThreeCollinear_card_le_clog
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : HasHalfNoThreeCollinear S) :
    ∃ (m : ℕ) (B : Fin m → Finset (EuclideanSpace ℝ (Fin 2))),
      m ≤ Nat.clog 2 (S.card + 1) ∧ Pairwise (Function.onFun Disjoint B) ∧
      Finset.univ.biUnion B = S ∧
      ∀ i, NoThreeCollinear ℝ (B i : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      refine ⟨0, Fin.elim0, Nat.zero_le _, fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i⟩
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      obtain ⟨P', hP'S, hP'card, hP'ncol⟩ :=
        (hasHalfNoThreeCollinear_iff_nat.mp hS) S Finset.Subset.rfl
      have hP'_pos : 1 ≤ P'.card := by omega
      have hsdiff_card : (S \ P').card = S.card - P'.card :=
        Finset.card_sdiff_of_subset hP'S
      have hlt : (S \ P').card < n := by
        rw [hsdiff_card, hcard]
        omega
      obtain ⟨m', B', hm', hdisj', hun', hncol'⟩ :=
        ih (S \ P').card hlt (S \ P')
          (hasHalfNoThreeCollinear_mono Finset.sdiff_subset hS) rfl
      refine ⟨m' + 1, Fin.cons P' B', ?_, ?_, ?_, ?_⟩
      · have hclog : Nat.clog 2 ((S \ P').card + 1) + 1 ≤ Nat.clog 2 (S.card + 1) := by
          rw [hsdiff_card]
          exact clog_sdiff_add_one_lt_clog_add_one (hcard ▸ hn1)
            (Finset.card_le_card hP'S) hP'card
        rw [← hcard]
        exact (Nat.add_le_add_right hm' 1).trans hclog
      · intro i j hij
        refine Fin.cases (fun j hij' ↦ ?_) (fun i' j hij' ↦ ?_) i j hij
        · refine Fin.cases (fun h00 ↦ (h00 rfl).elim) (fun j' _ ↦ ?_) j hij'
          simp only [Function.onFun, Fin.cons_zero, Fin.cons_succ]
          refine Finset.disjoint_right.mpr fun x hx ↦ ?_
          have hx_sdiff : x ∈ S \ P' := by
            rw [← hun']
            exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hx⟩
          exact (Finset.mem_sdiff.mp hx_sdiff).2
        · refine Fin.cases (fun _ ↦ ?_) (fun j' hij'' ↦ ?_) j hij'
          · simp only [Function.onFun, Fin.cons_succ, Fin.cons_zero]
            refine Finset.disjoint_left.mpr fun x hx ↦ ?_
            have hx_sdiff : x ∈ S \ P' := by
              rw [← hun']
              exact Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hx⟩
            exact (Finset.mem_sdiff.mp hx_sdiff).2
          · simp only [Function.onFun, Fin.cons_succ]
            exact hdisj' fun h ↦ hij'' (congrArg Fin.succ h)
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
        constructor
        · rintro (hxP' | ⟨i, hxBi⟩)
          · exact hP'S hxP'
          · have hx_sdiff : x ∈ S \ P' := by
              rw [← hun']
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxBi⟩
            exact (Finset.mem_sdiff.mp hx_sdiff).1
        · intro hxS
          by_cases hxP' : x ∈ P'
          · exact Or.inl hxP'
          · have hx_sdiff : x ∈ S \ P' := Finset.mem_sdiff.mpr ⟨hxS, hxP'⟩
            rw [← hun', Finset.mem_biUnion] at hx_sdiff
            obtain ⟨i, _, hi⟩ := hx_sdiff
            exact Or.inr ⟨i, hi⟩
      · exact Fin.cases hP'ncol hncol'

/-- Iterative $O(\log k)$ upper bound (real logarithm form): for `2 ≤ S.card`, any finite planar
set `S` satisfying `HasHalfNoThreeCollinear S` can be partitioned into at most
`2 * (Real.log S.card / Real.log 2)` finite subsets each having no three collinear points. -/
theorem exists_partition_noThreeCollinear_card_le_log
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : 2 ≤ S.card)
    (hS : HasHalfNoThreeCollinear S) :
    ∃ (m : ℕ) (B : Fin m → Finset (EuclideanSpace ℝ (Fin 2))),
      (m : ℝ) ≤ 2 * (Real.log (S.card : ℝ) / Real.log 2) ∧
      Pairwise (Function.onFun Disjoint B) ∧
      Finset.univ.biUnion B = S ∧
      ∀ i, NoThreeCollinear ℝ (B i : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨m, B, hm, hdisj, hun, hncol⟩ := exists_partition_noThreeCollinear_card_le_clog S hS
  refine ⟨m, B, ?_, hdisj, hun, hncol⟩
  set c := Nat.clog 2 (S.card + 1)
  have hc2 : 2 ≤ c := by
    rw [← Nat.lt_iff_add_one_le, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    omega
  have hpow_le : (2 ^ (c - 1) : ℕ) ≤ S.card := by
    have hlt : 2 ^ (c - 1) < S.card + 1 := by
      rw [← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
      omega
    omega
  have hpow_real : (2 : ℝ) ^ (c - 1) ≤ (S.card : ℝ) := by exact_mod_cast hpow_le
  have hlog_le : ((c - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (S.card : ℝ) := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (c - 1) := by positivity
    simpa [Real.log_pow] using Real.log_le_log h2 hpow_real
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : ((c - 1 : ℕ) : ℝ) ≤ Real.log (S.card : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog_le
  have hm_le : m ≤ 2 * (c - 1) := by omega
  have hm_real : (m : ℝ) ≤ 2 * ((c - 1 : ℕ) : ℝ) := by exact_mod_cast hm_le
  linarith

end FinitaryUpperBound

/-! ### Section 2: Finitary $\Omega(\log k / \log \log k)$ Lower Bound -/

section FinitaryLowerBound

private lemma multicolorCliqueRamsey_update_two_le (m : ℕ) (i : Fin (m + 1)) :
    SimpleGraph.multicolorCliqueRamsey (Function.update (fun _ : Fin (m + 1) ↦ 3) i 2) ≤
      SimpleGraph.multicolorCliqueRamsey (fun _ : Fin m ↦ 3) := by
  classical
  let k' : Fin (m + 1) → ℕ := Function.update (fun _ : Fin (m + 1) ↦ 3) i 2
  let N : ℕ := SimpleGraph.multicolorCliqueRamsey (fun _ : Fin m ↦ 3)
  rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff]
  intro C
  by_cases hex : ∃ e : (⊤ : SimpleGraph (Fin N)).edgeSet, C e = i
  · obtain ⟨⟨e, he⟩, hCe⟩ := hex
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he
      have hadj : (C.labelGraph i).Adj u v :=
        (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mpr ⟨he, hCe⟩
      refine ⟨i, ?_⟩
      have hk'i : k' i = 2 := Function.update_self i 2 _
      change SimpleGraph.IsContained (⊤ : SimpleGraph (Fin (k' i))) (C.labelGraph i)
      rw [hk'i]
      let f : Fin 2 → Fin N := fun x ↦ if x = 0 then u else v
      have hinj : Function.Injective f := by
        intro x y hxy
        fin_cases x <;> fin_cases y
        · rfl
        · exact absurd hxy he
        · exact absurd hxy.symm he
        · rfl
      refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hinj⟩⟩
      fin_cases x <;> fin_cases y
      · exact absurd rfl hxy
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hxy
  · push Not at hex
    let α := {j : Fin (m + 1) // j ≠ i}
    have hcard_α : Fintype.card α = m := by
      have hcard_eq : Fintype.card {j : Fin (m + 1) // ¬ j = i} = m := by
        rw [Fintype.card_subtype_compl (fun j : Fin (m + 1) ↦ j = i),
          Fintype.card_fin, Fintype.card_unique]
        omega
      exact hcard_eq
    let eα : α ≃ Fin m := Fintype.equivFinOfCardEq hcard_α
    have hRα : SimpleGraph.multicolorCliqueRamsey (fun _ : α ↦ 3) = N :=
      SimpleGraph.multicolorCliqueRamsey_comp_equiv eα (fun _ : Fin m ↦ 3)
    let C' : (⊤ : SimpleGraph (Fin N)).EdgeLabeling α := fun e ↦ ⟨C e, hex e⟩
    obtain ⟨j, hj⟩ := SimpleGraph.isEdgeRamsey_iff.mp
      (hRα ▸ SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : α ↦ 3)) C'
    have hlg : C'.labelGraph j = C.labelGraph j.1 := by
      ext u v
      rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj, SimpleGraph.TopEdgeLabeling.labelGraph_adj]
      exact exists_congr fun _ ↦ by
        change (⟨C _, _⟩ : α) = j ↔ C _ = j.1
        exact Subtype.ext_iff
    have hk'j : k' j.1 = 3 := Function.update_of_ne j.2 2 _
    refine ⟨j.1, ?_⟩
    change SimpleGraph.IsContained (⊤ : SimpleGraph (Fin (k' j.1))) (C.labelGraph j.1)
    rw [hk'j, ← hlg]
    exact hj

/-- Upper bound `R(3, ..., 3) ≤ 3 * m!` for `m`-color triangle Ramsey numbers. -/
theorem multicolorCliqueRamsey_const_three_le (m : ℕ) :
    SimpleGraph.multicolorCliqueRamsey (fun _ : Fin m ↦ 3) ≤ 3 * m ! := by
  induction m with
  | zero =>
    rw [SimpleGraph.multicolorCliqueRamsey_isEmpty]
    norm_num
  | succ m ih =>
    cases m with
    | zero =>
      change SimpleGraph.multicolorCliqueRamsey (fun _ : Fin 1 ↦ 3) ≤ 3 * (1 : ℕ)!
      rw [SimpleGraph.multicolorCliqueRamsey_unique]
      norm_num
    | succ m' =>
      change SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m' + 2) ↦ 3) ≤ 3 * (m' + 2)!
      have hrec := SimpleGraph.multicolorCliqueRamsey_add_card_le
        (k := fun _ : Fin (m' + 2) ↦ 3) (fun _ ↦ by omega)
      rw [Fintype.card_fin] at hrec
      have hsum : ∑ i : Fin (m' + 2), SimpleGraph.multicolorCliqueRamsey
          (Function.update (fun _ : Fin (m' + 2) ↦ 3) i (3 - 1)) ≤
          (m' + 2) * (3 * (m' + 1)!) := by
        calc ∑ i : Fin (m' + 2), SimpleGraph.multicolorCliqueRamsey
              (Function.update (fun _ : Fin (m' + 2) ↦ 3) i (3 - 1))
            ≤ ∑ _i : Fin (m' + 2),
                SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m' + 1) ↦ 3) :=
              Finset.sum_le_sum fun i _ ↦ multicolorCliqueRamsey_update_two_le (m' + 1) i
          _ = (m' + 2) * SimpleGraph.multicolorCliqueRamsey (fun _ : Fin (m' + 1) ↦ 3) := by
              simp
          _ ≤ (m' + 2) * (3 * (m' + 1)!) := Nat.mul_le_mul_left _ ih
      have hfac : (m' + 2) * (3 * (m' + 1)!) = 3 * (m' + 2)! := by
        rw [Nat.factorial_succ (m' + 1)]
        change (m' + 2) * (3 * (m' + 1)!) = 3 * ((m' + 2) * (m' + 1)!)
        rw [mul_left_comm]
      omega

/-- Any covering of `finPairPointSet t N` by `m` sets with no three collinear points forces `N` to
be strictly smaller than the `m`-color triangle Ramsey number. -/
theorem lt_multicolorCliqueRamsey_three_of_finPairPointSet_cover {t : ℕ → ℝ}
    (ht : AlgebraicIndependent ℚ t) {N m : ℕ} {B : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (hcov : (finPairPointSet t N : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ i, B i)
    (hB : ∀ i, NoThreeCollinear ℝ (B i)) :
    N < SimpleGraph.multicolorCliqueRamsey (fun _ : Fin m ↦ 3) := by
  rw [SimpleGraph.lt_multicolorCliqueRamsey_iff]
  exact not_isEdgeRamsey_of_finPairPointSet_cover ht hcov hB

private lemma factorial_le_pow_self (m : ℕ) : m ! ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

private lemma div_log_mono {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    x / Real.log x ≤ y / Real.log y := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlogx_ge : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hlogx : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx_ge
  have hlogy : 0 < Real.log y := lt_of_lt_of_le hlogx (Real.log_le_log hx0 hxy)
  rw [div_le_div_iff₀ hlogx hlogy]
  have hlog_sub : Real.log y - Real.log x ≤ y / x - 1 := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  have hmul : x * (Real.log y - Real.log x) ≤ y - x := by
    have h1 := mul_le_mul_of_nonneg_left hlog_sub hx0.le
    have h2 : x * (y / x - 1) = y - x := by
      rw [mul_sub, mul_div_cancel₀ _ hx0.ne', mul_one]
    linarith
  have h3 : y - x ≤ (y - x) * Real.log x :=
    le_mul_of_one_le_right (sub_nonneg.mpr hxy) hlogx_ge
  linarith

private lemma log_finPairPointSet_gt_three {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {N : ℕ} (hN : 14 ≤ N) :
    3 < Real.log ((finPairPointSet t N).card : ℝ) := by
  have hk_ge91 : 91 ≤ (finPairPointSet t N).card := by
    rw [card_finPairPointSet ht N]
    exact le_trans (by decide : 91 ≤ Nat.choose 14 2) (Nat.choose_le_choose 2 hN)
  have hk_real_ge91 : (91 : ℝ) ≤ ((finPairPointSet t N).card : ℝ) := by
    exact_mod_cast hk_ge91
  have h3 : (Real.exp 1) ^ 3 < 27 :=
    lt_of_lt_of_eq
      (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 3 ≠ 0))
      (by norm_num)
  have hexp : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [(Real.exp_nat_mul 1 3).symm]
    norm_num
  have hexp3_lt : Real.exp 3 < ((finPairPointSet t N).card : ℝ) := by linarith
  simpa using Real.log_lt_log (Real.exp_pos 3) hexp3_lt

/-- Quantitative finitary $\Omega(\log k / \log \log k)$ lower bound for `finPairPointSet t N`:
whenever `14 ≤ N` and `finPairPointSet t N` is covered by `m` sets each having no three collinear
points, `0 < Real.log (finPairPointSet t N).card`,
`1 < Real.log (Real.log (finPairPointSet t N).card)`, and
`(1 / 4) * (Real.log (finPairPointSet t N).card / Real.log (Real.log (finPairPointSet t N).card))`
is at most `m`. -/
theorem finPairPointSet_cover_log_div_log_log_le {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {N m : ℕ} (hN : 14 ≤ N) {B : Fin m → Set (EuclideanSpace ℝ (Fin 2))}
    (hcov : (finPairPointSet t N : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ i, B i)
    (hB : ∀ i, NoThreeCollinear ℝ (B i)) :
    0 < Real.log ((finPairPointSet t N).card : ℝ) ∧
      1 < Real.log (Real.log ((finPairPointSet t N).card : ℝ)) ∧
      (1 / 4 : ℝ) * (Real.log ((finPairPointSet t N).card : ℝ) /
        Real.log (Real.log ((finPairPointSet t N).card : ℝ))) ≤ (m : ℝ) := by
  have hN_lt_R : N < SimpleGraph.multicolorCliqueRamsey (fun _ : Fin m ↦ 3) :=
    lt_multicolorCliqueRamsey_three_of_finPairPointSet_cover ht hcov hB
  have hR_le : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin m ↦ 3) ≤ 3 * m ! :=
    multicolorCliqueRamsey_const_three_le m
  have hN_lt : N < 3 * m ! := lt_of_lt_of_le hN_lt_R hR_le
  have hm3 : 3 ≤ m := by
    by_contra hm
    have hm_le : m ≤ 2 := by omega
    have hfac_le : m ! ≤ 2 := by
      rcases m with _ | _ | _ <;> simp_all
    omega
  have hk_eq : (finPairPointSet t N).card = N.choose 2 := card_finPairPointSet ht N
  have hlogk_gt3 : 3 < Real.log ((finPairPointSet t N).card : ℝ) :=
    log_finPairPointSet_gt_three ht hN
  have hlogk_pos : 0 < Real.log ((finPairPointSet t N).card : ℝ) := by linarith
  have hexp1_le_logk : Real.exp 1 ≤ Real.log ((finPairPointSet t N).card : ℝ) :=
    le_trans Real.exp_one_lt_three.le hlogk_gt3.le
  have hloglogk_gt1 : 1 < Real.log (Real.log ((finPairPointSet t N).card : ℝ)) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three hlogk_gt3.le)
  refine ⟨hlogk_pos, hloglogk_gt1, ?_⟩
  have hk_pos : (0 : ℝ) < ((finPairPointSet t N).card : ℝ) := by
    rw [hk_eq]
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < Nat.choose 14 2) (Nat.choose_le_choose 2 hN)
  have hN_le_pow : N ≤ m ^ (m + 1) := by
    calc N ≤ 3 * m ! := hN_lt.le
      _ ≤ m * m ! := Nat.mul_le_mul_right _ hm3
      _ ≤ m * m ^ m := Nat.mul_le_mul_left _ (factorial_le_pow_self m)
      _ = m ^ (m + 1) := (pow_succ' m m).symm
  have hk_le_pow : (finPairPointSet t N).card ≤ m ^ (2 * m + 2) := by
    rw [hk_eq]
    have hch_le : N.choose 2 ≤ N ^ 2 := by
      rw [Nat.choose_two_right, pow_two]
      exact Nat.le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left N (Nat.sub_le N 1))
    calc N.choose 2 ≤ N ^ 2 := hch_le
      _ ≤ (m ^ (m + 1)) ^ 2 := Nat.pow_le_pow_left hN_le_pow 2
      _ = m ^ (2 * m + 2) := by rw [← pow_mul, show (m + 1) * 2 = 2 * m + 2 by omega]
  have hk_real_le : ((finPairPointSet t N).card : ℝ) ≤ (m : ℝ) ^ (2 * m + 2) := by
    exact_mod_cast hk_le_pow
  set x : ℝ := Real.log ((finPairPointSet t N).card : ℝ)
  set y : ℝ := (2 * (m : ℝ) + 2) * Real.log (m : ℝ)
  have hxy : x ≤ y := by
    have h1 := Real.log_le_log hk_pos hk_real_le
    rw [Real.log_pow] at h1
    simpa [x, y] using h1
  have hmono := div_log_mono hexp1_le_logk hxy
  have hm_real3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hm_real3
    linarith [Real.log_three_gt_d9]
  have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith
  have hm_le_y : (m : ℝ) ≤ y := by
    have hle1 : (m : ℝ) ≤ 2 * (m : ℝ) + 2 := by linarith
    have hle2 : 2 * (m : ℝ) + 2 ≤ (2 * (m : ℝ) + 2) * Real.log (m : ℝ) :=
      le_mul_of_one_le_right (by linarith) hlogm_gt1.le
    exact hle1.trans hle2
  have hlogy_ge : Real.log (m : ℝ) ≤ Real.log y :=
    Real.log_le_log (by linarith) hm_le_y
  have hy_div_le : y / Real.log y ≤ 2 * (m : ℝ) + 2 := by
    have hy0 : 0 ≤ y := by linarith
    have h1 : y / Real.log y ≤ y / Real.log (m : ℝ) :=
      div_le_div_of_nonneg_left hy0 hlogm_pos hlogy_ge
    have h2 : y / Real.log (m : ℝ) = 2 * (m : ℝ) + 2 := by
      dsimp only [y]
      exact mul_div_cancel_right₀ _ hlogm_pos.ne'
    linarith
  have hbound : x / Real.log x ≤ 4 * (m : ℝ) := by
    linarith [hmono, hy_div_le, hm_real3]
  linarith

/-- Existential finitary $\Omega(\log k / \log \log k)$ lower bound: there exists a constant
`c > 0` such that for every `N ≥ 14`, there is a finite planar set `S` of size `N.choose 2`
satisfying `HasHalfNoThreeCollinear S` for which every finite cover of `S` by `NoThreeCollinear`
sets uses at least `c * (Real.log S.card / Real.log (Real.log S.card))` sets. -/
theorem exists_finset_half_noThreeCollinear_omega_log_div_log_log :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 14 ≤ N →
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = N.choose 2 ∧ HasHalfNoThreeCollinear S ∧
        0 < Real.log (S.card : ℝ) ∧ 1 < Real.log (Real.log (S.card : ℝ)) ∧
        ∀ (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
          (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ i, B i →
          (∀ i, NoThreeCollinear ℝ (B i)) →
          c * (Real.log (S.card : ℝ) / Real.log (Real.log (S.card : ℝ))) ≤ (m : ℝ) := by
  obtain ⟨t, ht⟩ := exists_nat_real
  refine ⟨1 / 4, by norm_num, fun N hN ↦ ?_⟩
  refine ⟨finPairPointSet t N, card_finPairPointSet ht N,
    finPairPointSet_hasHalfNoThreeCollinear ht N, ?_⟩
  have hlog3 : 3 < Real.log ((finPairPointSet t N).card : ℝ) :=
    log_finPairPointSet_gt_three ht hN
  have hlog : 0 < Real.log ((finPairPointSet t N).card : ℝ) := by linarith
  have hloglog : 1 < Real.log (Real.log ((finPairPointSet t N).card : ℝ)) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three hlog3.le)
  exact ⟨hlog, hloglog, fun m B hcov hB ↦
    (finPairPointSet_cover_log_div_log_log_le ht hN hcov hB).2.2⟩

private lemma exists_choose_interval_of_ge_91 {k : ℕ} (hk : 91 ≤ k) :
    ∃ N : ℕ, 14 ≤ N ∧ N.choose 2 ≤ k ∧ k < (N + 1).choose 2 := by
  classical
  have hex : ∃ n : ℕ, k < (n + 1).choose 2 := by
    refine ⟨k + 1, ?_⟩
    rw [Nat.choose_two_right]
    have hk_prod : 2 * k + 1 < (k + 1 + 1) * (k + 1 + 1 - 1) := by
      have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [h1]
      nlinarith
    omega
  let N := Nat.find hex
  have hN_lt : k < (N + 1).choose 2 := Nat.find_spec hex
  have hN14 : 14 ≤ N := by
    by_contra hlt
    have hle13 : N + 1 ≤ 14 := Nat.lt_of_not_le hlt
    have hch_le : (N + 1).choose 2 ≤ Nat.choose 14 2 := Nat.choose_le_choose 2 hle13
    have h14 : Nat.choose 14 2 = 91 := by decide
    omega
  have hN_pos : 0 < N := by omega
  have hN_pred : ¬ k < ((N - 1) + 1).choose 2 := Nat.find_min hex (Nat.sub_lt hN_pos one_pos)
  have hN_le : N.choose 2 ≤ k := by
    have hpred_eq : (N - 1) + 1 = N := Nat.sub_add_cancel hN_pos
    rw [hpred_eq] at hN_pred
    exact Nat.le_of_not_lt hN_pred
  exact ⟨N, hN14, hN_le, hN_lt⟩

private lemma exists_subset_between {α : Type*} {A B : Finset α}
    (hAB : A ⊆ B) {k : ℕ} (hAk : A.card ≤ k) (hkB : k ≤ B.card) :
    ∃ S : Finset α, S.card = k ∧ A ⊆ S ∧ S ⊆ B := by
  classical
  have hdiff_le : k - A.card ≤ (B \ A).card := by
    rw [Finset.card_sdiff_of_subset hAB]
    omega
  obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
  have hdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro x hxA hxT
    exact (Finset.mem_sdiff.mp (hTB hxT)).2 hxA
  refine ⟨A ∪ T, ?_, Finset.subset_union_left,
    Finset.union_subset hAB (hTB.trans Finset.sdiff_subset)⟩
  rw [Finset.card_union_of_disjoint hdisj, hTcard]
  omega

/-- All-`k ≥ 91` finitary $\Omega(\log k / \log \log k)$ lower bound (cover form): for every
`k ≥ 91`, there exists a `k`-element planar set `S` satisfying `HasHalfNoThreeCollinear S` for which
every cover of `S` by `m` `NoThreeCollinear` sets requires
`(1 / 8) * (Real.log S.card / Real.log (Real.log S.card)) ≤ m`. -/
theorem exists_finset_card_eq_half_noThreeCollinear_omega_log_div_log_log :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 91 ≤ k →
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = k ∧ HasHalfNoThreeCollinear S ∧
        0 < Real.log (S.card : ℝ) ∧ 1 < Real.log (Real.log (S.card : ℝ)) ∧
        ∀ (m : ℕ) (B : Fin m → Set (EuclideanSpace ℝ (Fin 2))),
          (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ i, B i →
          (∀ i, NoThreeCollinear ℝ (B i)) →
          c * (Real.log (S.card : ℝ) / Real.log (Real.log (S.card : ℝ))) ≤ (m : ℝ) := by
  obtain ⟨t, ht⟩ := exists_nat_real
  refine ⟨1 / 8, by norm_num, fun k hk ↦ ?_⟩
  obtain ⟨N, hN14, hN_le, hk_lt⟩ := exists_choose_interval_of_ge_91 hk
  have hA_sub : finPairPointSet t N ⊆ finPairPointSet t (N + 1) :=
    finPairPointSet_mono (Nat.le_succ N)
  have hA_card : (finPairPointSet t N).card = N.choose 2 := card_finPairPointSet ht N
  have hB_card : (finPairPointSet t (N + 1)).card = (N + 1).choose 2 :=
    card_finPairPointSet ht (N + 1)
  obtain ⟨S, hS_card, hAS, hSB⟩ :=
    exists_subset_between hA_sub (hA_card ▸ hN_le) (hB_card ▸ hk_lt.le)
  have hS_half : HasHalfNoThreeCollinear S :=
    hasHalfNoThreeCollinear_mono hSB (finPairPointSet_hasHalfNoThreeCollinear ht (N + 1))
  have hA_ge_91 : 91 ≤ (finPairPointSet t N).card := by
    rw [hA_card]
    exact le_trans (by decide : 91 ≤ Nat.choose 14 2) (Nat.choose_le_choose 2 hN14)
  have hA_real_91 : (91 : ℝ) ≤ ((finPairPointSet t N).card : ℝ) := by
    exact_mod_cast hA_ge_91
  have hA_pos : (0 : ℝ) < ((finPairPointSet t N).card : ℝ) := by linarith
  have hlogA_gt3 : 3 < Real.log ((finPairPointSet t N).card : ℝ) :=
    log_finPairPointSet_gt_three ht hN14
  have hAS_card : (finPairPointSet t N).card ≤ S.card := by omega
  have hAS_real : ((finPairPointSet t N).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast hAS_card
  have hlogA_le_logS : Real.log ((finPairPointSet t N).card : ℝ) ≤ Real.log (S.card : ℝ) :=
    Real.log_le_log hA_pos hAS_real
  have hlogS_gt3 : 3 < Real.log (S.card : ℝ) := lt_of_lt_of_le hlogA_gt3 hlogA_le_logS
  have hlogS_pos : 0 < Real.log (S.card : ℝ) := by linarith
  have hloglogS_gt1 : 1 < Real.log (Real.log (S.card : ℝ)) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three hlogS_gt3.le)
  refine ⟨S, hS_card, hS_half, hlogS_pos, hloglogS_gt1, fun m B hcov hB ↦ ?_⟩
  have hcovA : (finPairPointSet t N : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ⋃ i, B i :=
    (Finset.coe_subset.mpr hAS).trans hcov
  have hbase := finPairPointSet_cover_log_div_log_log_le ht hN14 hcovA hB
  have hN_le_choose : N ≤ N.choose 2 := by
    rw [Nat.choose_two_right]
    have hprod : 2 * N ≤ N * (N - 1) := by
      have h13 : 13 ≤ N - 1 := by omega
      nlinarith
    omega
  have hk_le_twoA : S.card ≤ 2 * (finPairPointSet t N).card := by
    rw [hS_card, hA_card]
    have hsucc : (N + 1).choose 2 = N.choose 2 + N := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega
  have hk_real_le : (S.card : ℝ) ≤ 2 * ((finPairPointSet t N).card : ℝ) := by
    exact_mod_cast hk_le_twoA
  have hlogS_le_mul : Real.log (S.card : ℝ) ≤
      Real.log 2 + Real.log ((finPairPointSet t N).card : ℝ) := by
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le hA_pos hAS_real
    have hle := Real.log_le_log hS_pos hk_real_le
    rwa [Real.log_mul (by norm_num) hA_pos.ne'] at hle
  have hlog2_lt : Real.log 2 < Real.log ((finPairPointSet t N).card : ℝ) :=
    Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by linarith)
  have hlogS_le_two : Real.log (S.card : ℝ) ≤ 2 * Real.log ((finPairPointSet t N).card : ℝ) := by
    linarith
  have hloglog_le : Real.log (Real.log ((finPairPointSet t N).card : ℝ)) ≤
      Real.log (Real.log (S.card : ℝ)) :=
    Real.log_le_log (by linarith) hlogA_le_logS
  have hloglogA_pos : 0 < Real.log (Real.log ((finPairPointSet t N).card : ℝ)) := by
    linarith [hbase.2.1]
  have hloglogS_pos : 0 < Real.log (Real.log (S.card : ℝ)) := by linarith
  have hdiv_le : Real.log (S.card : ℝ) / Real.log (Real.log (S.card : ℝ)) ≤
      2 * (Real.log ((finPairPointSet t N).card : ℝ) /
        Real.log (Real.log ((finPairPointSet t N).card : ℝ))) := by
    have h1 : Real.log (S.card : ℝ) / Real.log (Real.log (S.card : ℝ)) ≤
        (2 * Real.log ((finPairPointSet t N).card : ℝ)) / Real.log (Real.log (S.card : ℝ)) :=
      div_le_div_of_nonneg_right hlogS_le_two hloglogS_pos.le
    have h2 : (2 * Real.log ((finPairPointSet t N).card : ℝ)) / Real.log (Real.log (S.card : ℝ)) ≤
        (2 * Real.log ((finPairPointSet t N).card : ℝ)) /
          Real.log (Real.log ((finPairPointSet t N).card : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hloglogA_pos hloglog_le
    calc Real.log (S.card : ℝ) / Real.log (Real.log (S.card : ℝ))
        ≤ (2 * Real.log ((finPairPointSet t N).card : ℝ)) / Real.log (Real.log (S.card : ℝ)) := h1
      _ ≤ (2 * Real.log ((finPairPointSet t N).card : ℝ)) /
            Real.log (Real.log ((finPairPointSet t N).card : ℝ)) := h2
      _ = 2 * (Real.log ((finPairPointSet t N).card : ℝ) /
            Real.log (Real.log ((finPairPointSet t N).card : ℝ))) := mul_div_assoc _ _ _
  linarith [hbase.2.2]

/-- All-`k ≥ 91` finitary $\Omega(\log k / \log \log k)$ lower bound (`Finset` disjoint partition
form): for every `k ≥ 91`, there exists a `k`-element planar set `S` satisfying
`HasHalfNoThreeCollinear S` for which every pairwise-disjoint partition of `S` into `m`
`NoThreeCollinear` `Finset`s requires
`(1 / 8) * (Real.log S.card / Real.log (Real.log S.card)) ≤ m`. -/
theorem exists_finset_card_eq_half_noThreeCollinear_partition_omega_log_div_log_log :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 91 ≤ k →
      ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = k ∧ HasHalfNoThreeCollinear S ∧
        0 < Real.log (S.card : ℝ) ∧ 1 < Real.log (Real.log (S.card : ℝ)) ∧
        ∀ (m : ℕ) (B : Fin m → Finset (EuclideanSpace ℝ (Fin 2))),
          Pairwise (Function.onFun Disjoint B) →
          Finset.univ.biUnion B = S →
          (∀ i, NoThreeCollinear ℝ (B i : Set (EuclideanSpace ℝ (Fin 2)))) →
          c * (Real.log (S.card : ℝ) / Real.log (Real.log (S.card : ℝ))) ≤ (m : ℝ) := by
  obtain ⟨c, hc, hcov⟩ := exists_finset_card_eq_half_noThreeCollinear_omega_log_div_log_log
  refine ⟨c, hc, fun k hk ↦ ?_⟩
  obtain ⟨S, hScard, hShalf, hlog, hloglog, hbound⟩ := hcov k hk
  refine ⟨S, hScard, hShalf, hlog, hloglog,
    fun m B _ hun hB ↦ hbound m (fun i ↦ (B i : Set _)) ?_ hB⟩
  intro x hx
  rw [Finset.mem_coe, ← hun, Finset.mem_biUnion] at hx
  obtain ⟨i, _, hi⟩ := hx
  exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hi⟩

end FinitaryLowerBound

end Papers.arxiv_2602_21275
