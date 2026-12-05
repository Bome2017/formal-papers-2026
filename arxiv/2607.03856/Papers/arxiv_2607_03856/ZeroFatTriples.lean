module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zian Chen, Jinghua Deng, "The exact
   generalized Turán number for \(C_6\) in \(C_8\)-free graphs", arXiv:2607.03856,
   https://arxiv.org/abs/2607.03856. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03856.CodegreeDecomposition
public import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
public import PaperLib.Combinatorics.ExtremalGraphTheory.OctagonFourCycle

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Fat Triples and Thin Six-Cycles in `C_8`-Free Graphs

This module formalizes Section 2.3 (The zero-fat part) of Zian Chen and Jinghua Deng,
"The exact generalized Turán number for $C_6$ in $C_8$-free graphs" (`arXiv:2607.03856`),
establishing:
- Lemma 2.7: dyadic scale bound $O_K(L n^2)$ on the sum of triple
  codegree products $d(p, q) d(q, r) d(r, p)$ over triples with all three pair codegrees in
  $[K, L)$.
- Lemma 2.8: nine-placement classification and $O_K(n^{5/2})$ bound on the
  number of $K$-thin copies of $C_6$ (those having a pair of codegree $< K$ in both alternating
  triples).
- Lemma 2.9: upper bound $O_K(\rho n^3) + O_K(n^{5/2})$ on the total
  charge $\sum_{S\text{ 0-fat}} F^\#(S)$ over all $0$-fat triples with respect to
  $\tilde{G}_{\rho n}$.

## Main declarations

* `exists_sum_tripleProdCodegree_ge_lt_le`: Lemma 2.7, bounding $\sum_{\{p,q,r\}: K \le
  d(p,q),d(q,r),d(r,p) < L}
  d(p,q) d(q,r) d(r,p) \le C L n^2$ for $8 \le K \le L$.
* `Papers.arxiv_2607_03856.HasThinPair`, `Papers.arxiv_2607_03856.IsThinCycleSix`: predicates
  for $K$-thin vertex pairs and $K$-thin six-cycles.
* `Papers.arxiv_2607_03856.exists_card_thin_cycleGraph_six_le`: Lemma 2.8,
  bounding the number of $K$-thin copies of $C_6$ by $C_K n^{5/2}$.
* `exists_sum_zero_fat_chargedCount_le`: Lemma 2.9, bounding $\sum_{S\text{ 0-fat}} F^\#(S) \le
  C_K \rho n^3 +
  C_K n^{5/2}$ for $8 \le K$ and $0 < \rho$.

## Source correspondence

Corresponds to Section 2.3 (`\subsection{The zero-fat part}`, lines 430–590) of
`Count_C6_full_rewrite_v8.tex` (`arXiv:2607.03856`):
Lemma 2.7, Lemma 2.8, and Lemma 2.9. Verified under the standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03856

open SimpleGraph Finset

/-! ### 1. Uniformly Large Codegree Triples (Lemma 2.7, `lem:all-large`) -/

section UniformlyLargeTriples

private lemma sum_geom_two_pow_mul_le_two_mul (J : Finset ℕ) {K L : ℝ} (hK : 0 < K)
    (hL : 0 < L) (hJ : ∀ m ∈ J, (2 : ℝ) ^ m * K < L) :
    ∑ m ∈ J, (2 : ℝ) ^ m * K ≤ 2 * L := by
  by_cases hne : J.Nonempty
  · set m₀ := J.max' hne
    have hm₀_lt : (2 : ℝ) ^ m₀ * K < L := hJ m₀ (Finset.max'_mem J hne)
    have hsub : J ⊆ Finset.range (m₀ + 1) := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J m hm))
    have hgeom : ∑ m ∈ Finset.range (m₀ + 1), (2 : ℝ) ^ m = (2 : ℝ) ^ (m₀ + 1) - 1 := by
      have hg := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (m₀ + 1)
      linarith
    calc ∑ m ∈ J, (2 : ℝ) ^ m * K
        ≤ ∑ m ∈ Finset.range (m₀ + 1), (2 : ℝ) ^ m * K :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (∑ m ∈ Finset.range (m₀ + 1), (2 : ℝ) ^ m) * K := (Finset.sum_mul _ _ _).symm
      _ = ((2 : ℝ) ^ (m₀ + 1) - 1) * K := by rw [hgeom]
      _ ≤ 2 * ((2 : ℝ) ^ m₀ * K) := by rw [pow_succ']; nlinarith
      _ ≤ 2 * L := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

private lemma triple_eq_of_pair_subset {V : Type*} [DecidableEq V] {S : Finset V}
    (hcard : #S = 3) {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) : S = {u, v, w} := by
  have hsub : ({u, v, w} : Finset V) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc : #({u, v, w} : Finset V) = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
      Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma card_scale_triples_le_fatGraph_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {K M : ℝ} (hK : 8 ≤ K) (𝒯m : Finset (Finset V))
    (h𝒯m : ∀ S ∈ 𝒯m, #S = 3 ∧
      (∀ p ∈ S.offDiag, K ≤ (pairCodegree G p.1 p.2 : ℝ)) ∧
      (∃ p ∈ S.offDiag, M ≤ (pairCodegree G p.1 p.2 : ℝ))) :
    #𝒯m ≤ #(fatGraph G M).edgeFinset := by
  classical
  have hex_edge : ∀ S ∈ 𝒯m, ∃ e ∈ (fatGraph G M).edgeFinset, ∀ x ∈ e, x ∈ S := by
    intro S hS
    obtain ⟨_, _, p, hp_mem, hp_ge⟩ := h𝒯m S hS
    rw [Finset.mem_offDiag] at hp_mem
    refine ⟨s(p.1, p.2), (fatGraph G M).mem_edgeFinset.mpr
      (fatGraph_adj_iff_pairCodegree.mpr ⟨hp_mem.2.2, hp_ge⟩), fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hp_mem.1
    · exact hp_mem.2.1
  choose φ hφ_edge hφ_sub using hex_edge
  have hφ_inj : ∀ S₁ (hS₁ : S₁ ∈ 𝒯m) S₂ (hS₂ : S₂ ∈ 𝒯m),
      φ S₁ hS₁ = φ S₂ hS₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ hφ_eq
    have he_mem := hφ_edge S₁ hS₁
    induction he : φ S₁ hS₁ using Sym2.ind with
    | _ u v =>
      rw [he] at he_mem
      have hadjM : (fatGraph G M).Adj u v := (fatGraph G M).mem_edgeFinset.mp he_mem
      have huv : u ≠ v := (fatGraph G M).ne_of_adj hadjM
      have hu1 : u ∈ S₁ := hφ_sub S₁ hS₁ u (by simp [he])
      have hv1 : v ∈ S₁ := hφ_sub S₁ hS₁ v (by simp [he])
      have hu2 : u ∈ S₂ := hφ_sub S₂ hS₂ u (by simp [← hφ_eq, he])
      have hv2 : v ∈ S₂ := hφ_sub S₂ hS₂ v (by simp [← hφ_eq, he])
      have hsub1 : ({u, v} : Finset V) ⊆ S₁ := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsub2 : ({u, v} : Finset V) ⊆ S₂ := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard1 : #(S₁ \ {u, v}) = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1, (h𝒯m S₁ hS₁).1, Finset.card_pair huv]
      have hcard2 : #(S₂ \ {u, v}) = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2, (h𝒯m S₂ hS₂).1, Finset.card_pair huv]
      obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hcard1
      obtain ⟨w₂, hw₂_eq⟩ := Finset.card_eq_one.mp hcard2
      have hw₁_sd : w₁ ∈ S₁ \ {u, v} := by rw [hw₁_eq]; simp
      have hw₂_sd : w₂ ∈ S₂ \ {u, v} := by rw [hw₂_eq]; simp
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw₁_sd hw₂_sd
      have hw₁_w₂ : w₁ = w₂ := by
        by_contra hne
        have hadj_uw₁ : (fatGraph G K).Adj u w₁ := fatGraph_adj_iff_pairCodegree.mpr
          ⟨Ne.symm hw₁_sd.2.1, (h𝒯m S₁ hS₁).2.1 (u, w₁)
            (Finset.mem_offDiag.mpr ⟨hu1, hw₁_sd.1, Ne.symm hw₁_sd.2.1⟩)⟩
        have hadj_w₁v : (fatGraph G K).Adj w₁ v := fatGraph_adj_iff_pairCodegree.mpr
          ⟨hw₁_sd.2.2, (h𝒯m S₁ hS₁).2.1 (w₁, v)
            (Finset.mem_offDiag.mpr ⟨hw₁_sd.1, hv1, hw₁_sd.2.2⟩)⟩
        have hadj_vw₂ : (fatGraph G K).Adj v w₂ := fatGraph_adj_iff_pairCodegree.mpr
          ⟨Ne.symm hw₂_sd.2.2, (h𝒯m S₂ hS₂).2.1 (v, w₂)
            (Finset.mem_offDiag.mpr ⟨hv2, hw₂_sd.1, Ne.symm hw₂_sd.2.2⟩)⟩
        have hadj_w₂u : (fatGraph G K).Adj w₂ u := fatGraph_adj_iff_pairCodegree.mpr
          ⟨hw₂_sd.2.1, (h𝒯m S₂ hS₂).2.1 (w₂, u)
            (Finset.mem_offDiag.mpr ⟨hw₂_sd.1, hu2, hw₂_sd.2.1⟩)⟩
        let f : Fin 4 → V := ![u, w₁, v, w₂]
        have hf_inj : Function.Injective f := fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
            first
            | rfl | exact absurd hij huv | exact absurd hij (Ne.symm huv)
            | exact absurd hij hw₁_sd.2.1 | exact absurd hij (Ne.symm hw₁_sd.2.1)
            | exact absurd hij hw₁_sd.2.2 | exact absurd hij (Ne.symm hw₁_sd.2.2)
            | exact absurd hij hw₂_sd.2.1 | exact absurd hij (Ne.symm hw₂_sd.2.1)
            | exact absurd hij hw₂_sd.2.2 | exact absurd hij (Ne.symm hw₂_sd.2.2)
            | exact absurd hij hne | exact absurd hij (Ne.symm hne)
        have hf_adj : ∀ {i j : Fin 4},
            (cycleGraph 4).Adj i j → (fatGraph G K).Adj (f i) (f j) := by
          intro i j hij
          have hstep : ∀ k : Fin 4, (fatGraph G K).Adj (f k) (f (k + 1)) := fun k ↦ by
            fin_cases k
            · exact hadj_uw₁
            · exact hadj_w₁v
            · exact hadj_vw₂
            · exact hadj_w₂u
          rcases cycleGraph_adj.mp hij with h | h
          · rw [sub_eq_iff_eq_add.mp h, add_comm 1 j]; exact (hstep j).symm
          · rw [sub_eq_iff_eq_add.mp h, add_comm 1 i]; exact hstep i
        exact free_cycleGraph_four_fatGraph_of_eight_le hfree hK ⟨⟨f, hf_adj⟩, hf_inj⟩
      rw [triple_eq_of_pair_subset (h𝒯m S₁ hS₁).1 hu1 hv1 hw₁_sd.1 huv hw₁_sd.2.1 hw₁_sd.2.2,
        triple_eq_of_pair_subset (h𝒯m S₂ hS₂).1 hu2 hv2 hw₂_sd.1 huv hw₂_sd.2.1 hw₂_sd.2.2,
        hw₁_w₂]
  calc #𝒯m = #(𝒯m.attach.image fun S ↦ φ S.1 S.2) := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ h; exact Subtype.ext (hφ_inj S₁ hS₁ S₂ hS₂ h)
    _ ≤ #(fatGraph G M).edgeFinset := Finset.card_le_card fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨⟨S, hS⟩, _, rfl⟩; exact hφ_edge S hS

private lemma tripleProdCodegree_le_eight_mul_cube {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) {M : ℝ} (hM : 0 ≤ M)
    (hub : ∀ x y : V, x ∈ ({u, v, w} : Finset V) → y ∈ ({u, v, w} : Finset V) →
      x ≠ y → (pairCodegree G x y : ℝ) ≤ 2 * M) :
    (tripleProdCodegree G {u, v, w} : ℝ) ≤ 8 * M ^ 3 := by
  rw [tripleProdCodegree_eq_of_triple G huv hvw huw.symm]; push_cast
  have huv_le := hub u v (by simp) (by simp) huv
  have hvw_le := hub v w (by simp) (by simp) hvw
  have hwu_le := hub w u (by simp) (by simp) huw.symm
  have hc2 : (0 : ℝ) ≤ pairCodegree G v w := Nat.cast_nonneg _
  have hc3 : (0 : ℝ) ≤ pairCodegree G w u := Nat.cast_nonneg _
  calc (pairCodegree G u v : ℝ) * (pairCodegree G v w : ℝ) * (pairCodegree G w u : ℝ)
      ≤ (2 * M) * (2 * M) * (2 * M) :=
        mul_le_mul (mul_le_mul huv_le hvw_le hc2 (by positivity)) hwu_le hc3 (by positivity)
    _ = 8 * M ^ 3 := by ring

/-- **Lemma 2.7 (`lem:all-large`)**: there exists an absolute constant $C > 0$ such that for
every finite $C_8$-free graph $G$ on $n$ vertices and all real thresholds $8 \le K \le L$,
$\sum_{\{p,q,r\}:\, K \le d(p,q),d(q,r),d(r,p) < L} d(p,q) d(q,r) d(r,p) \le C L n^2$. -/
theorem exists_sum_tripleProdCodegree_ge_lt_le.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (cycleGraph 8).Free G →
        ∀ {K L : ℝ}, 8 ≤ K → K ≤ L →
          ∑ S ∈ (Finset.univ.powersetCard 3).filter
              (fun S ↦ ∀ p ∈ S.offDiag,
                K ≤ (pairCodegree G p.1 p.2 : ℝ) ∧ (pairCodegree G p.1 p.2 : ℝ) < L),
            (tripleProdCodegree G S : ℝ) ≤
            C * L * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨C₂, hC₂_pos, hsq⟩ := exists_sum_sq_codegree_le_of_free_cycleGraph_eight.{u}
  refine ⟨8 * C₂, by positivity, fun {V} _ _ G _ hfree {K L} hK hKL ↦ ?_⟩
  let n : ℝ := Fintype.card V
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯, 𝒯 = (Finset.univ.powersetCard 3).filter
      (fun S ↦ ∀ p ∈ S.offDiag,
        K ≤ (pairCodegree G p.1 p.2 : ℝ) ∧ (pairCodegree G p.1 p.2 : ℝ) < L) := ⟨_, rfl⟩
  rw [← h𝒯]
  have hK_pos : 0 < K := by linarith
  have hL_pos : 0 < L := by linarith
  by_cases h𝒯_empty : 𝒯 = ∅
  · rw [h𝒯_empty, Finset.sum_empty]; positivity
  · obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒯_empty
    have hS₀_mem : S₀ ∈ (Finset.univ.powersetCard 3).filter
        (fun S ↦ ∀ p ∈ S.offDiag,
          K ≤ (pairCodegree G p.1 p.2 : ℝ) ∧ (pairCodegree G p.1 p.2 : ℝ) < L) := h𝒯 ▸ hS₀
    have hS₀_card : #S₀ = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₀_mem).1).2
    have hn_pos : 0 < n := by
      have h3 : 3 ≤ Fintype.card V := by rw [← hS₀_card]; exact Finset.card_le_univ S₀
      change (0 : ℝ) < (Fintype.card V : ℝ); exact_mod_cast (by omega : 0 < Fintype.card V)
    have hsq' : ∑ u : V, ∑ v ∈ Finset.univ.erase u, (pairCodegree G u v : ℝ) ^ 2 ≤ C₂ * n ^ 2 := by
      simpa only [card_neighborFinset_inter_eq_pairCodegree] using hsq G hfree
    obtain ⟨maxCd, hmaxCd⟩ : ∃ maxCd : Finset V → ℕ,
        maxCd = fun S ↦ S.offDiag.sup fun p ↦ pairCodegree G p.1 p.2 := ⟨_, rfl⟩
    have hmax_spec : ∀ S ∈ 𝒯, K ≤ (maxCd S : ℝ) ∧ (maxCd S : ℝ) < L ∧
        (∀ p ∈ S.offDiag, (pairCodegree G p.1 p.2 : ℝ) ≤ (maxCd S : ℝ)) ∧
        ∃ p ∈ S.offDiag, pairCodegree G p.1 p.2 = maxCd S := by
      intro S hS
      rw [h𝒯] at hS
      obtain ⟨hpow, hall⟩ := Finset.mem_filter.mp hS
      obtain ⟨u, v, w, huv, _, _, rfl⟩ :=
        Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hpow).2
      have hoff_ne : ({u, v, w} : Finset V).offDiag.Nonempty :=
        ⟨(u, v), Finset.mem_offDiag.mpr ⟨by simp, by simp, huv⟩⟩
      obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := Finset.exists_max_image _
        (fun p : V × V ↦ pairCodegree G p.1 p.2) hoff_ne
      have hmax_eq : maxCd {u, v, w} = pairCodegree G p₀.1 p₀.2 := by
        rw [hmaxCd]
        exact le_antisymm (Finset.sup_le fun p hp ↦ hp₀_max p hp)
          (Finset.le_sup (f := fun p : V × V ↦ pairCodegree G p.1 p.2) hp₀_mem)
      rw [hmax_eq]
      exact ⟨(hall p₀ hp₀_mem).1, (hall p₀ hp₀_mem).2,
        fun p hp ↦ Nat.cast_le.mpr (hp₀_max p hp), p₀, hp₀_mem, rfl⟩
    obtain ⟨scale, hscale⟩ : ∃ scale : Finset V → ℕ,
        scale = fun S ↦ Nat.log 2 (Nat.floor ((maxCd S : ℝ) / K)) := ⟨_, rfl⟩
    have hscale_spec : ∀ S ∈ 𝒯,
        (2 : ℝ) ^ scale S * K ≤ (maxCd S : ℝ) ∧
        (maxCd S : ℝ) < 2 * ((2 : ℝ) ^ scale S * K) ∧
        (2 : ℝ) ^ scale S * K < L := by
      intro S hS
      obtain ⟨hgeK, hltL, _, _⟩ := hmax_spec S hS
      rw [hscale]
      set q : ℕ := Nat.floor ((maxCd S : ℝ) / K)
      have hq_ge1 : 1 ≤ q := by
        rw [Nat.le_floor_iff (by positivity), Nat.cast_one, le_div_iff₀ hK_pos, one_mul]; exact hgeK
      have hlo : (2 : ℝ) ^ Nat.log 2 q * K ≤ (maxCd S : ℝ) := by
        have h1 : (2 : ℝ) ^ Nat.log 2 q ≤ (q : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h3 := h1.trans (Nat.floor_le (by positivity) : (q : ℝ) ≤ (maxCd S : ℝ) / K)
        rwa [le_div_iff₀ hK_pos] at h3
      have hhi : (maxCd S : ℝ) < 2 * ((2 : ℝ) ^ Nat.log 2 q * K) := by
        have h1 : (maxCd S : ℝ) / K < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (q : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 q + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by decide) q
        have h3 : ((2 ^ (Nat.log 2 q + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ Nat.log 2 q := by
          push_cast; ring
        have h4 : (maxCd S : ℝ) / K < 2 * (2 : ℝ) ^ Nat.log 2 q := by linarith
        rw [div_lt_iff₀ hK_pos] at h4; linarith
      exact ⟨hlo, hhi, lt_of_le_of_lt hlo hltL⟩
    let J : Finset ℕ := 𝒯.image scale
    have hbucket : ∀ m ∈ J,
        ∑ S ∈ 𝒯.filter (fun S ↦ scale S = m), (tripleProdCodegree G S : ℝ) ≤
          4 * C₂ * ((2 : ℝ) ^ m * K) * n ^ 2 := by
      intro m _
      let 𝒯m := 𝒯.filter (fun S ↦ scale S = m)
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (2 : ℝ) ^ m * K := ⟨_, rfl⟩
      have hM_pos : 0 < M := by rw [hM]; positivity
      have hterm : ∀ S ∈ 𝒯m, (tripleProdCodegree G S : ℝ) ≤ 8 * M ^ 3 := by
        intro S hS
        obtain ⟨hS_𝒯, hm_eq⟩ := Finset.mem_filter.mp hS
        have hall_le := (hmax_spec S hS_𝒯).2.2.1
        have hhi := (hscale_spec S hS_𝒯).2.1; rw [hm_eq, ← hM] at hhi
        obtain ⟨u, v, w, huv, huw, hvw, hSeq⟩ :=
          Finset.card_eq_three.mp
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (h𝒯 ▸ hS_𝒯)).1).2
        rw [hSeq] at hall_le hhi ⊢
        refine tripleProdCodegree_le_eight_mul_cube G huv huw hvw hM_pos.le fun x y hx hy hxy ↦ ?_
        have hle := hall_le (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩)
        exact le_trans hle hhi.le
      have hcard_le : (#𝒯m : ℝ) ≤ C₂ * n ^ 2 / (2 * M ^ 2) := by
        have hnat : #𝒯m ≤ #(fatGraph G M).edgeFinset := by
          refine card_scale_triples_le_fatGraph_edges G hfree hK 𝒯m fun S hS ↦ ?_
          obtain ⟨hS_𝒯, hm_eq⟩ := Finset.mem_filter.mp hS
          obtain ⟨hpow, hall⟩ := Finset.mem_filter.mp (h𝒯 ▸ hS_𝒯)
          obtain ⟨_, _, _, p, hp_mem, hp_eq⟩ := hmax_spec S hS_𝒯
          have hlo := (hscale_spec S hS_𝒯).1; rw [hm_eq, ← hp_eq, ← hM] at hlo
          exact ⟨(Finset.mem_powersetCard.mp hpow).2, fun q hq ↦ (hall q hq).1, p, hp_mem, hlo⟩
        have hcast : (#𝒯m : ℝ) ≤ (#(fatGraph G M).edgeFinset : ℝ) := Nat.cast_le.mpr hnat
        have hedge := card_edgeFinset_fatGraph_le_of_sum_sq_codegree G
          (ρ := M / n) (by positivity) hC₂_pos.le hsq'
        rw [div_mul_cancel₀ M hn_pos.ne'] at hedge
        have hdiv : C₂ / (2 * (M / n) ^ 2) = C₂ * n ^ 2 / (2 * M ^ 2) := by
          field_simp [hn_pos.ne', hM_pos.ne']
        linarith
      calc ∑ S ∈ 𝒯m, (tripleProdCodegree G S : ℝ)
          ≤ ∑ _ ∈ 𝒯m, 8 * M ^ 3 := Finset.sum_le_sum hterm
        _ = (#𝒯m : ℝ) * (8 * M ^ 3) := by simp
        _ ≤ (C₂ * n ^ 2 / (2 * M ^ 2)) * (8 * M ^ 3) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 4 * C₂ * M * n ^ 2 := by field_simp [hM_pos.ne']; ring
        _ = 4 * C₂ * ((2 : ℝ) ^ m * K) * n ^ 2 := by rw [hM]
    calc ∑ S ∈ 𝒯, (tripleProdCodegree G S : ℝ)
        = ∑ m ∈ J, ∑ S ∈ 𝒯.filter (fun S ↦ scale S = m), (tripleProdCodegree G S : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to
            (fun S hS ↦ Finset.mem_image_of_mem scale hS) _).symm
      _ ≤ ∑ m ∈ J, 4 * C₂ * ((2 : ℝ) ^ m * K) * n ^ 2 := Finset.sum_le_sum hbucket
      _ = 4 * C₂ * n ^ 2 * ∑ m ∈ J, (2 : ℝ) ^ m * K := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ 4 * C₂ * n ^ 2 * (2 * L) :=
          mul_le_mul_of_nonneg_left (sum_geom_two_pow_mul_le_two_mul J hK_pos hL_pos fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨S, hS, rfl⟩; exact (hscale_spec S hS).2.2)
            (by positivity)
      _ = 8 * C₂ * L * n ^ 2 := by ring

end UniformlyLargeTriples

/-! ### 2. `K`-Thin Six-Cycles and the Nine-Placement Bound (Lemma 2.8, `lem:thin`) -/

section ThinCycleSix

/-- A vertex subset $S$ has a **$K$-thin pair** if it contains two distinct vertices $u \ne v$
with $d_G(u, v) < K$. -/
@[expose] def HasThinPair {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (K : ℕ) (S : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ pairCodegree G u v < K

/-- Definitional unfolding of `HasThinPair`. -/
theorem hasThinPair_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (K : ℕ) (S : Finset V) :
    HasThinPair G K S = (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ pairCodegree G u v < K) := rfl

/-- Characterization of `HasThinPair G K S`. -/
@[simp, grind =]
theorem hasThinPair_iff {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {K : ℕ} {S : Finset V} :
    HasThinPair G K S ↔ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ pairCodegree G u v < K := Iff.rfl

/-- A subgraph `H : G.Subgraph` is a **$K$-thin six-cycle** if `H` is isomorphic to `cycleGraph 6`
and both alternating triples of `H` contain a $K$-thin pair. -/
@[expose] def IsThinCycleSix {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (H : G.Subgraph) : Prop :=
  Nonempty (cycleGraph 6 ≃g H.coe) ∧
    HasThinPair G K (altTriplePair G H).1 ∧
    HasThinPair G K (altTriplePair G H).2

/-- Definitional unfolding of `IsThinCycleSix`. -/
theorem isThinCycleSix_def {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (H : G.Subgraph) :
    IsThinCycleSix G K H =
      (Nonempty (cycleGraph 6 ≃g H.coe) ∧
        HasThinPair G K (altTriplePair G H).1 ∧
        HasThinPair G K (altTriplePair G H).2) := rfl

/-- Characterization of `IsThinCycleSix G K H`. -/
@[simp, grind =]
theorem isThinCycleSix_iff {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ} {H : G.Subgraph} :
    IsThinCycleSix G K H ↔
      Nonempty (cycleGraph 6 ≃g H.coe) ∧
        HasThinPair G K (altTriplePair G H).1 ∧
        HasThinPair G K (altTriplePair G H).2 := Iff.rfl

private def rot6 (k : Fin 6) : cycleGraph 6 ≃g cycleGraph 6 where
  toFun i := k + i
  invFun i := i - k
  left_inv i := add_sub_cancel_left k i
  right_inv i := add_sub_cancel k i
  map_rel_iff' := by
    intro i j; simp only [Equiv.coe_fn_mk, cycleGraph_adj, add_sub_add_left_eq_sub]

private def refl6 (k : Fin 6) : cycleGraph 6 ≃g cycleGraph 6 where
  toFun i := k - i
  invFun i := k - i
  left_inv i := sub_sub_cancel k i
  right_inv i := sub_sub_cancel k i
  map_rel_iff' := by
    intro i j; simp only [Equiv.coe_fn_mk, cycleGraph_adj, sub_sub_sub_cancel_left, or_comm]

private lemma subgraph_eq_of_iso_eq {V : Type*} {G : SimpleGraph V}
    {H₁ H₂ : G.Subgraph} (e₁ : cycleGraph 6 ≃g H₁.coe) (e₂ : cycleGraph 6 ≃g H₂.coe)
    (h : ∀ i : Fin 6, (e₁ i).1 = (e₂ i).1) : H₁ = H₂ := by
  have hmap : ∀ (H : G.Subgraph) (e : cycleGraph 6 ≃g H.coe),
      Subgraph.map (H.hom.comp e.toHom) ⊤ = H := by
    intro H e
    ext u v
    · simp only [Subgraph.map_verts, Set.mem_image]
      exact ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ (e w).2, fun hu ↦ ⟨e.symm ⟨u, hu⟩, trivial, by simp⟩⟩
    · simp only [Subgraph.map_adj]
      refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ (e.map_rel_iff.mpr hab).coe, fun huv ↦ ?_⟩
      refine ⟨e.symm ⟨u, H.edge_vert huv⟩, e.symm ⟨v, H.edge_vert huv.symm⟩,
        e.symm.map_rel_iff.mpr huv, by simp, by simp⟩
  have hhom : H₁.hom.comp e₁.toHom = H₂.hom.comp e₂.toHom := by ext i; exact h i
  rw [← hmap H₁ e₁, ← hmap H₂ e₂, hhom]

private lemma hasThinPair_image_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) {x y z : V}
    (h : HasThinPair G K {x, y, z}) :
    pairCodegree G x y < K ∨ pairCodegree G y z < K ∨ pairCodegree G z x < K := by
  obtain ⟨u, hu, v, hv, huv, hlt⟩ := h
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl hlt
  · rw [pairCodegree_comm] at hlt; exact Or.inr (Or.inr hlt)
  · rw [pairCodegree_comm] at hlt; exact Or.inl hlt
  · exact absurd rfl huv
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr hlt)
  · rw [pairCodegree_comm] at hlt; exact Or.inr (Or.inl hlt)
  · exact absurd rfl huv

private lemma orderTriplePair_cases {V : Type*} [LinearOrder V] (A B : Finset V) :
    orderTriplePair A B = (A, B) ∨ orderTriplePair A B = (B, A) := by
  classical
  change (if A.sort (· ≤ ·) < B.sort (· ≤ ·) then (A, B) else (B, A)) = (A, B) ∨
    (if A.sort (· ≤ ·) < B.sort (· ≤ ·) then (A, B) else (B, A)) = (B, A)
  split_ifs <;> simp

private lemma tripleAvgCodegree_other_le_chargedTriple {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph) :
    tripleAvgCodegree G
      (if chargedTriple G H = (altTriplePair G H).1
        then (altTriplePair G H).2 else (altTriplePair G H).1) ≤
      tripleAvgCodegree G (chargedTriple G H) := by
  classical
  let p := altTriplePair G H
  let c := if tripleAvgCodegree G p.2 < tripleAvgCodegree G p.1 then p.1
    else if tripleAvgCodegree G p.1 < tripleAvgCodegree G p.2 then p.2
    else if p.1.sort (· ≤ ·) < p.2.sort (· ≤ ·) then p.1
    else p.2
  change tripleAvgCodegree G (if c = p.1 then p.2 else p.1) ≤ tripleAvgCodegree G c
  dsimp only [c]
  rcases lt_trichotomy (tripleAvgCodegree G p.2) (tripleAvgCodegree G p.1) with h1 | h2 | h3
  · simp [h1, h1.le]
  · have hnot1 : ¬ tripleAvgCodegree G p.2 < tripleAvgCodegree G p.1 := by linarith
    have hnot2 : ¬ tripleAvgCodegree G p.1 < tripleAvgCodegree G p.2 := by linarith
    simp only [hnot1, hnot2, ↓reduceIte]; split_ifs <;> simp [h2]
  · have hnot1 : ¬ tripleAvgCodegree G p.2 < tripleAvgCodegree G p.1 := lt_asymm h3
    have hneq : p.2 ≠ p.1 := fun heq ↦ by rw [heq] at h3; exact lt_irrefl _ h3
    simp [hnot1, h3, hneq, h3.le]

private lemma exists_iso_opposite_or_adjacent_of_isThinCycleSix {V : Type*}
    [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] {K : ℕ}
    {H : G.Subgraph} (h : IsThinCycleSix G K H) :
    (∃ e : cycleGraph 6 ≃g H.coe,
      pairCodegree G (e 0).1 (e 2).1 < K ∧ pairCodegree G (e 3).1 (e 5).1 < K) ∨
    (∃ e : cycleGraph 6 ≃g H.coe,
      pairCodegree G (e 0).1 (e 2).1 < K ∧ pairCodegree G (e 1).1 (e 3).1 < K) := by
  classical
  obtain ⟨⟨e₀⟩, ht1, ht2⟩ := h
  have halt := altTriplePair_eq_of_iso G e₀
  have h1' : HasThinPair G K (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) ∧
      HasThinPair G K (({1, 3, 5} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) := by
    rcases orderTriplePair_cases
      (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₀ i).1)
      (({1, 3, 5} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) with hord | hord <;>
      rw [hord] at halt <;> rw [halt] at ht1 ht2
    · exact ⟨ht1, ht2⟩
    · exact ⟨ht2, ht1⟩
  have h024 : (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) =
      {(e₀ 0).1, (e₀ 2).1, (e₀ 4).1} := by ext x; simp
  have h135 : (({1, 3, 5} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) =
      {(e₀ 1).1, (e₀ 3).1, (e₀ 5).1} := by ext x; simp
  rw [h024] at h1'; rw [h135] at h1'
  rcases hasThinPair_image_three G K h1'.1 with h02 | h24 | h40 <;>
    rcases hasThinPair_image_three G K h1'.2 with h13 | h35 | h51
  · exact Or.inr ⟨e₀, h02, h13⟩
  · exact Or.inl ⟨e₀, h02, h35⟩
  · refine Or.inr ⟨e₀.comp (refl6 2), ?_, ?_⟩
    · simpa [refl6, pairCodegree_comm] using h02
    · simpa [refl6, pairCodegree_comm] using h51
  · refine Or.inr ⟨e₀.comp (refl6 4), ?_, ?_⟩
    · simpa [refl6, pairCodegree_comm] using h24
    · simpa [refl6, pairCodegree_comm] using h13
  · refine Or.inr ⟨e₀.comp (rot6 2), ?_, ?_⟩
    · simpa [rot6] using h24
    · simpa [rot6] using h35
  · refine Or.inl ⟨e₀.comp (rot6 2), ?_, ?_⟩
    · simpa [rot6] using h24
    · simpa [rot6] using h51
  · refine Or.inl ⟨e₀.comp (rot6 4), ?_, ?_⟩
    · simpa [rot6] using h40
    · simpa [rot6] using h13
  · refine Or.inr ⟨e₀.comp (refl6 0), ?_, ?_⟩
    · change pairCodegree G (e₀ (refl6 0 0)).1 (e₀ (refl6 0 2)).1 < K
      rw [show refl6 0 0 = (0 : Fin 6) by decide, show refl6 0 2 = (4 : Fin 6) by decide,
        pairCodegree_comm]; exact h40
    · change pairCodegree G (e₀ (refl6 0 1)).1 (e₀ (refl6 0 3)).1 < K
      rw [show refl6 0 1 = (5 : Fin 6) by decide, show refl6 0 3 = (3 : Fin 6) by decide,
        pairCodegree_comm]; exact h35
  · refine Or.inr ⟨e₀.comp (rot6 4), ?_, ?_⟩
    · simpa [rot6] using h40
    · simpa [rot6] using h51

private lemma card_directedEdges_eq_two_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(Finset.univ.offDiag.filter fun p : V × V ↦ G.Adj p.1 p.2) = 2 * #G.edgeFinset := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges, Finset.card_filter]
  have hoff : Finset.univ.offDiag =
      (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ p.1 ≠ p.2 := by
    ext p; simp [Finset.mem_offDiag]
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  have hflt : G.neighborFinset u = Finset.univ.filter (fun v ↦ u ≠ v ∧ G.Adj u v) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.mem_neighborFinset]
    exact ⟨fun h ↦ ⟨G.ne_of_adj h, h⟩, fun h ↦ h.2⟩
  rw [hflt, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

private lemma card_opposite_thin_cycleSix_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) :
    #(@Finset.filter _ (fun H : G.Subgraph ↦
      ∃ e : cycleGraph 6 ≃g H.coe,
        pairCodegree G (e 0).1 (e 2).1 < K ∧ pairCodegree G (e 3).1 (e 5).1 < K)
      (Classical.decPred _) Finset.univ) ≤
      4 * K ^ 2 * (#G.edgeFinset) ^ 2 := by
  classical
  set ℱ := @Finset.filter _ (fun H : G.Subgraph ↦
    ∃ e : cycleGraph 6 ≃g H.coe,
      pairCodegree G (e 0).1 (e 2).1 < K ∧ pairCodegree G (e 3).1 (e 5).1 < K)
    (Classical.decPred _) Finset.univ
  let Edir := Finset.univ.offDiag.filter fun p : V × V ↦ G.Adj p.1 p.2
  let fib : (V × V) × (V × V) → Finset (V × V) := fun r ↦
    (if pairCodegree G r.2.2 r.1.1 < K then
      G.neighborFinset r.2.2 ∩ G.neighborFinset r.1.1 else ∅) ×ˢ
    (if pairCodegree G r.1.2 r.2.1 < K then
      G.neighborFinset r.1.2 ∩ G.neighborFinset r.2.1 else ∅)
  let target := (Edir ×ˢ Edir).sigma fib
  have hmap : ∀ H ∈ ℱ, ∃ t ∈ target, ∃ e : cycleGraph 6 ≃g H.coe,
      t.1.1.1 = (e 2).1 ∧ t.1.1.2 = (e 3).1 ∧
      t.1.2.1 = (e 5).1 ∧ t.1.2.2 = (e 0).1 ∧
      t.2.1 = (e 1).1 ∧ t.2.2 = (e 4).1 := by
    intro H hH
    obtain ⟨e, hab, hyz⟩ := (Finset.mem_filter.mp hH).2
    have hadj : ∀ {i j : Fin 6}, (cycleGraph 6).Adj i j → G.Adj (e i).1 (e j).1 := fun h ↦
      H.adj_sub (e.map_rel_iff.mpr h).coe
    have h23 := hadj (by decide : (cycleGraph 6).Adj 2 3)
    have h50 := hadj (by decide : (cycleGraph 6).Adj 5 0)
    have h01 := hadj (by decide : (cycleGraph 6).Adj 0 1)
    have h12 := hadj (by decide : (cycleGraph 6).Adj 1 2)
    have h34 := hadj (by decide : (cycleGraph 6).Adj 3 4)
    have h45 := hadj (by decide : (cycleGraph 6).Adj 4 5)
    refine ⟨⟨(((e 2).1, (e 3).1), ((e 5).1, (e 0).1)), ((e 1).1, (e 4).1)⟩, ?_,
      e, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_product]
    refine ⟨⟨Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, G.ne_of_adj h23⟩, h23⟩,
      Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, G.ne_of_adj h50⟩, h50⟩⟩, ?_⟩
    simp only [fib, hab, hyz, ↓reduceIte, Finset.mem_product, Finset.mem_inter,
      G.mem_neighborFinset]
    exact ⟨⟨h01, h12.symm⟩, ⟨h34, h45.symm⟩⟩
  choose φ hφ_mem e_of hb hy hz ha hx hc using hmap
  have hφ_inj : ∀ H₁ (hH₁ : H₁ ∈ ℱ) H₂ (hH₂ : H₂ ∈ ℱ),
      φ H₁ hH₁ = φ H₂ hH₂ → H₁ = H₂ := by
    intro H₁ hH₁ H₂ hH₂ hφ_eq
    refine subgraph_eq_of_iso_eq (e_of H₁ hH₁) (e_of H₂ hH₂) fun i ↦ ?_
    match i with
    | 0 => rw [← ha H₁ hH₁, ← ha H₂ hH₂, hφ_eq]
    | 1 => rw [← hx H₁ hH₁, ← hx H₂ hH₂, hφ_eq]
    | 2 => rw [← hb H₁ hH₁, ← hb H₂ hH₂, hφ_eq]
    | 3 => rw [← hy H₁ hH₁, ← hy H₂ hH₂, hφ_eq]
    | 4 => rw [← hc H₁ hH₁, ← hc H₂ hH₂, hφ_eq]
    | 5 => rw [← hz H₁ hH₁, ← hz H₂ hH₂, hφ_eq]
  have hfib_le : ∀ r ∈ Edir ×ˢ Edir, #(fib r) ≤ K ^ 2 := by
    intro r _
    dsimp only [fib]; rw [Finset.card_product]
    have h1 : #(if pairCodegree G r.2.2 r.1.1 < K then
        G.neighborFinset r.2.2 ∩ G.neighborFinset r.1.1 else ∅) ≤ K := by
      split_ifs with hlt
      · rw [card_neighborFinset_inter_eq_pairCodegree]; omega
      · simp
    have h2 : #(if pairCodegree G r.1.2 r.2.1 < K then
        G.neighborFinset r.1.2 ∩ G.neighborFinset r.2.1 else ∅) ≤ K := by
      split_ifs with hlt
      · rw [card_neighborFinset_inter_eq_pairCodegree]; omega
      · simp
    calc _ ≤ K * K := Nat.mul_le_mul h1 h2
      _ = K ^ 2 := (sq K).symm
  calc #ℱ = #(ℱ.attach.image fun H ↦ φ H.1 H.2) := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ h; exact Subtype.ext (hφ_inj H₁ hH₁ H₂ hH₂ h)
    _ ≤ #target := Finset.card_le_card fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨⟨H, hH⟩, _, rfl⟩; exact hφ_mem H hH
    _ = ∑ r ∈ Edir ×ˢ Edir, #(fib r) := Finset.card_sigma _ _
    _ ≤ ∑ _ ∈ Edir ×ˢ Edir, K ^ 2 := Finset.sum_le_sum hfib_le
    _ = #(Edir ×ˢ Edir) * K ^ 2 := by simp
    _ = 4 * K ^ 2 * (#G.edgeFinset) ^ 2 := by
        rw [Finset.card_product, card_directedEdges_eq_two_mul]; ring

private lemma not_free_cycleGraph_eight_of_nodup {V : Type*} {G : SimpleGraph V}
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : V}
    (hnd : [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇].Nodup)
    (h01 : G.Adj a₀ a₁) (h12 : G.Adj a₁ a₂) (h23 : G.Adj a₂ a₃) (h34 : G.Adj a₃ a₄)
    (h45 : G.Adj a₄ a₅) (h56 : G.Adj a₅ a₆) (h67 : G.Adj a₆ a₇) (h70 : G.Adj a₇ a₀) :
    ¬ (cycleGraph 8).Free G := by
  let l : List V := [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇]
  let x : Fin 8 → V := fun i ↦ l[i.val]'(by simp [l])
  have hx_inj : Function.Injective x := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
  have hx_adj : ∀ i : Fin 8, G.Adj (x i) (x (i + 1)) := fun i ↦ by fin_cases i <;> assumption
  exact fun hfree ↦ hfree ⟨⟨x, fun {i j} hij ↦ by
    rcases cycleGraph_adj.mp hij with h | h
    · rw [sub_eq_iff_eq_add.mp h, add_comm 1 j]; exact (hx_adj j).symm
    · rw [sub_eq_iff_eq_add.mp h, add_comm 1 i]; exact hx_adj i⟩, hx_inj⟩

private lemma free_pathGraph_four_of_endpoints_PQ {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hfree : (cycleGraph 8).Free G) {a x b y : V}
    (hax : G.Adj a x) (hxb : G.Adj x b) (hby : G.Adj b y)
    (hnd4 : [a, x, b, y].Nodup)
    {W : Type*} (val : W → V) (hval_inj : Function.Injective val)
    (H : SimpleGraph W)
    (hH_adj : ∀ u v : W, H.Adj u v → G.Adj (val u) (val v))
    (hH_disj : ∀ u : W, val u ∉ ({a, x, b, y} : Finset V))
    (hH_ends : ∀ (f : (pathGraph 4).Copy H),
      (G.Adj a (val (f 0)) ∧ G.Adj (val (f 3)) y) ∨
      (G.Adj a (val (f 3)) ∧ G.Adj (val (f 0)) y)) :
    (pathGraph 4).Free H := by
  rintro ⟨f⟩
  let p₁ := val (f 0); let p₂ := val (f 1); let p₃ := val (f 2); let p₄ := val (f 3)
  have hp12 : G.Adj p₁ p₂ := hH_adj _ _ (f.toHom.map_adj (by decide : (pathGraph 4).Adj 0 1))
  have hp23 : G.Adj p₂ p₃ := hH_adj _ _ (f.toHom.map_adj (by decide : (pathGraph 4).Adj 1 2))
  have hp34 : G.Adj p₃ p₄ := hH_adj _ _ (f.toHom.map_adj (by decide : (pathGraph 4).Adj 2 3))
  have hp_inj : ∀ i j : Fin 4, i ≠ j → val (f i) ≠ val (f j) := fun _ _ hij ↦
    hval_inj.ne (f.injective.ne hij)
  have hd : ∀ i : Fin 4, val (f i) ≠ a ∧ val (f i) ≠ x ∧ val (f i) ≠ b ∧ val (f i) ≠ y := by
    intro i; have hm := hH_disj (f i)
    simp only [mem_insert, mem_singleton, not_or] at hm; exact hm
  have hnd4' : a ≠ x ∧ a ≠ b ∧ a ≠ y ∧ x ≠ b ∧ x ≠ y ∧ b ≠ y := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd4
    exact ⟨hnd4.1.1, hnd4.1.2.1, hnd4.1.2.2, hnd4.2.1.1, hnd4.2.1.2, hnd4.2.2.1⟩
  rcases hH_ends f with ⟨ha1, h4y⟩ | ⟨ha4, h1y⟩
  · have hnd8 : [a, p₁, p₂, p₃, p₄, y, b, x].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨Ne.symm (hd 0).1, Ne.symm (hd 1).1, Ne.symm (hd 2).1, Ne.symm (hd 3).1,
          hnd4'.2.2.1, hnd4'.2.1, hnd4'.1⟩,
        ⟨hp_inj 0 1 (by decide), hp_inj 0 2 (by decide), hp_inj 0 3 (by decide),
          (hd 0).2.2.2, (hd 0).2.2.1, (hd 0).2.1⟩,
        ⟨hp_inj 1 2 (by decide), hp_inj 1 3 (by decide),
          (hd 1).2.2.2, (hd 1).2.2.1, (hd 1).2.1⟩,
        ⟨hp_inj 2 3 (by decide), (hd 2).2.2.2, (hd 2).2.2.1, (hd 2).2.1⟩,
        ⟨(hd 3).2.2.2, (hd 3).2.2.1, (hd 3).2.1⟩,
        ⟨Ne.symm hnd4'.2.2.2.2.2, Ne.symm hnd4'.2.2.2.2.1⟩, Ne.symm hnd4'.2.2.2.1⟩
    exact not_free_cycleGraph_eight_of_nodup hnd8
      ha1 hp12 hp23 hp34 h4y hby.symm hxb.symm hax.symm hfree
  · have hnd8 : [a, p₄, p₃, p₂, p₁, y, b, x].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨Ne.symm (hd 3).1, Ne.symm (hd 2).1, Ne.symm (hd 1).1, Ne.symm (hd 0).1,
          hnd4'.2.2.1, hnd4'.2.1, hnd4'.1⟩,
        ⟨hp_inj 3 2 (by decide), hp_inj 3 1 (by decide), hp_inj 3 0 (by decide),
          (hd 3).2.2.2, (hd 3).2.2.1, (hd 3).2.1⟩,
        ⟨hp_inj 2 1 (by decide), hp_inj 2 0 (by decide),
          (hd 2).2.2.2, (hd 2).2.2.1, (hd 2).2.1⟩,
        ⟨hp_inj 1 0 (by decide), (hd 1).2.2.2, (hd 1).2.2.1, (hd 1).2.1⟩,
        ⟨(hd 0).2.2.2, (hd 0).2.2.1, (hd 0).2.1⟩,
        ⟨Ne.symm hnd4'.2.2.2.2.2, Ne.symm hnd4'.2.2.2.2.1⟩, Ne.symm hnd4'.2.2.2.1⟩
    exact not_free_cycleGraph_eight_of_nodup hnd8
      ha4 hp34.symm hp23.symm hp12.symm h1y hby.symm hxb.symm hax.symm hfree

private lemma card_adjacent_completions_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G)
    {a x b y : V} (hax : G.Adj a x) (hxb : G.Adj x b) (hby : G.Adj b y)
    (hnd4 : [a, x, b, y].Nodup) :
    #(((G.neighborFinset y \ {a, x, b, y}) ×ˢ (G.neighborFinset a \ {a, x, b, y})).filter
      fun r : V × V ↦ G.Adj r.1 r.2) ≤ 8 * (G.degree a + G.degree y) := by
  classical
  let P := G.neighborFinset y \ {a, x, b, y}
  let Q := G.neighborFinset a \ {a, x, b, y}
  let I := P ∩ Q; let P₀ := P \ Q; let Q₀ := Q \ P
  let W := ↥(P ∪ Q)
  let H₁ : SimpleGraph W :=
    { Adj := fun u v ↦ G.Adj u.1 v.1 ∧ ((u.1 ∈ P₀ ∧ v.1 ∈ Q₀) ∨ (u.1 ∈ Q₀ ∧ v.1 ∈ P₀))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩)
        (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  let H₂ : SimpleGraph W :=
    { Adj := fun u v ↦ G.Adj u.1 v.1 ∧ ((u.1 ∈ P₀ ∧ v.1 ∈ I) ∨ (u.1 ∈ I ∧ v.1 ∈ P₀))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩)
        (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  let H₃ : SimpleGraph W :=
    { Adj := fun u v ↦ G.Adj u.1 v.1 ∧ ((u.1 ∈ I ∧ v.1 ∈ Q₀) ∨ (u.1 ∈ Q₀ ∧ v.1 ∈ I))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩)
        (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  let H₄ : SimpleGraph W :=
    { Adj := fun u v ↦ G.Adj u.1 v.1 ∧ u.1 ∈ I ∧ v.1 ∈ I
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ }
  have hadj_a : ∀ z ∈ Q, G.Adj a z := fun z hz ↦
    (G.mem_neighborFinset a z).mp (Finset.mem_sdiff.mp hz).1
  have hadj_y : ∀ c ∈ P, G.Adj c y := fun c hc ↦
    ((G.mem_neighborFinset y c).mp (Finset.mem_sdiff.mp hc).1).symm
  have hfree1 : (pathGraph 4).Free H₁ := by
    refine free_pathGraph_four_of_endpoints_PQ hfree hax hxb hby hnd4
      Subtype.val Subtype.val_injective H₁ (fun _ _ h ↦ h.1) (fun u ↦ ?_) (fun f ↦ ?_)
    · rcases Finset.mem_union.mp u.2 with h | h <;> exact (Finset.mem_sdiff.mp h).2
    · have h01 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 0 1)).2
      have h12 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 1 2)).2
      have h23 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 2 3)).2
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rcases h12 with ⟨h1', _⟩ | ⟨_, h2⟩
        · exact False.elim ((Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h1').1)
        · rcases h23 with ⟨_, h3⟩ | ⟨h2', _⟩
          · exact Or.inr ⟨hadj_a _ (Finset.mem_sdiff.mp h3).1, hadj_y _ (Finset.mem_sdiff.mp h0).1⟩
          · exact False.elim ((Finset.mem_sdiff.mp h2').2 (Finset.mem_sdiff.mp h2).1)
      · rcases h12 with ⟨_, h2⟩ | ⟨h1', _⟩
        · rcases h23 with ⟨h2', _⟩ | ⟨_, h3⟩
          · exact False.elim ((Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h2').1)
          · exact Or.inl ⟨hadj_a _ (Finset.mem_sdiff.mp h0).1, hadj_y _ (Finset.mem_sdiff.mp h3).1⟩
        · exact False.elim ((Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h1').1)
  have hfree2 : (pathGraph 4).Free H₂ := by
    refine free_pathGraph_four_of_endpoints_PQ hfree hax hxb hby hnd4
      Subtype.val Subtype.val_injective H₂ (fun _ _ h ↦ h.1) (fun u ↦ ?_) (fun f ↦ ?_)
    · rcases Finset.mem_union.mp u.2 with h | h <;> exact (Finset.mem_sdiff.mp h).2
    · have h01 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 0 1)).2
      have h12 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 1 2)).2
      have h23 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 2 3)).2
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rcases h12 with ⟨h1', _⟩ | ⟨_, h2⟩
        · exact False.elim ((Finset.mem_sdiff.mp h1').2 (Finset.mem_inter.mp h1).2)
        · rcases h23 with ⟨_, h3⟩ | ⟨h2', _⟩
          · exact Or.inr ⟨hadj_a _ (Finset.mem_inter.mp h3).2, hadj_y _ (Finset.mem_sdiff.mp h0).1⟩
          · exact False.elim ((Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h2').2)
      · rcases h12 with ⟨_, h2⟩ | ⟨h1', _⟩
        · rcases h23 with ⟨h2', _⟩ | ⟨_, h3⟩
          · exact False.elim ((Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h2).2)
          · exact Or.inl ⟨hadj_a _ (Finset.mem_inter.mp h0).2, hadj_y _ (Finset.mem_sdiff.mp h3).1⟩
        · exact False.elim ((Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h1').2)
  have hfree3 : (pathGraph 4).Free H₃ := by
    refine free_pathGraph_four_of_endpoints_PQ hfree hax hxb hby hnd4
      Subtype.val Subtype.val_injective H₃ (fun _ _ h ↦ h.1) (fun u ↦ ?_) (fun f ↦ ?_)
    · rcases Finset.mem_union.mp u.2 with h | h <;> exact (Finset.mem_sdiff.mp h).2
    · have h01 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 0 1)).2
      have h12 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 1 2)).2
      have h23 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 2 3)).2
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rcases h12 with ⟨h1', _⟩ | ⟨_, h2⟩
        · exact False.elim ((Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h1').1)
        · rcases h23 with ⟨_, h3⟩ | ⟨h2', _⟩
          · exact Or.inr ⟨hadj_a _ (Finset.mem_sdiff.mp h3).1, hadj_y _ (Finset.mem_inter.mp h0).1⟩
          · exact False.elim ((Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h2).1)
      · rcases h12 with ⟨_, h2⟩ | ⟨h1', _⟩
        · rcases h23 with ⟨h2', _⟩ | ⟨_, h3⟩
          · exact False.elim ((Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h2').1)
          · exact Or.inl ⟨hadj_a _ (Finset.mem_sdiff.mp h0).1, hadj_y _ (Finset.mem_inter.mp h3).1⟩
        · exact False.elim ((Finset.mem_sdiff.mp h1').2 (Finset.mem_inter.mp h1).1)
  have hfree4 : (pathGraph 4).Free H₄ := by
    refine free_pathGraph_four_of_endpoints_PQ hfree hax hxb hby hnd4
      Subtype.val Subtype.val_injective H₄ (fun _ _ h ↦ h.1) (fun u ↦ ?_) (fun f ↦ ?_)
    · rcases Finset.mem_union.mp u.2 with h | h <;> exact (Finset.mem_sdiff.mp h).2
    · have h01 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 0 1)).2
      have h23 := (f.toHom.map_adj (by decide : (pathGraph 4).Adj 2 3)).2
      exact Or.inl ⟨hadj_a _ (Finset.mem_inter.mp h01.1).2, hadj_y _ (Finset.mem_inter.mp h23.2).1⟩
  have hcardW : Fintype.card W ≤ #P + #Q := by rw [Fintype.card_coe]; exact Finset.card_union_le P Q
  have hE1 : #H₁.edgeFinset ≤ #P + #Q := by
    have h := two_mul_card_edgeFinset_le_of_free_pathGraph (by decide : 2 ≤ 4) hfree1; omega
  have hE2 : #H₂.edgeFinset ≤ #P + #Q := by
    have h := two_mul_card_edgeFinset_le_of_free_pathGraph (by decide : 2 ≤ 4) hfree2; omega
  have hE3 : #H₃.edgeFinset ≤ #P + #Q := by
    have h := two_mul_card_edgeFinset_le_of_free_pathGraph (by decide : 2 ≤ 4) hfree3; omega
  have hE4 : #H₄.edgeFinset ≤ #P + #Q := by
    have h := two_mul_card_edgeFinset_le_of_free_pathGraph (by decide : 2 ≤ 4) hfree4; omega
  let S_comp := (P ×ˢ Q).filter fun r : V × V ↦ G.Adj r.1 r.2
  let E_all := (H₁.edgeFinset.disjSum H₂.edgeFinset).disjSum
    (H₃.edgeFinset.disjSum (H₄.edgeFinset.disjSum H₄.edgeFinset))
  let ψ : ∀ r ∈ S_comp,
      (Sym2 W ⊕ Sym2 W) ⊕ (Sym2 W ⊕ (Sym2 W ⊕ Sym2 W)) := fun r hr ↦
    let hmem := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
    let u₀ : W := ⟨r.1, Finset.mem_union_left Q hmem.1⟩
    let v₀ : W := ⟨r.2, Finset.mem_union_right P hmem.2⟩
    if r.1 ∈ Q then
      if r.2 ∈ P then
        if r.1 < r.2 then Sum.inr (Sum.inr (Sum.inl s(u₀, v₀)))
        else Sum.inr (Sum.inr (Sum.inr s(u₀, v₀)))
      else Sum.inr (Sum.inl s(u₀, v₀))
    else
      if r.2 ∈ P then Sum.inl (Sum.inr s(u₀, v₀))
      else Sum.inl (Sum.inl s(u₀, v₀))
  have hψ_mem : ∀ r (hr : r ∈ S_comp), ψ r hr ∈ E_all := by
    intro r hr
    obtain ⟨hr_pq, hcz⟩ := Finset.mem_filter.mp hr
    obtain ⟨hcP, hzQ⟩ := Finset.mem_product.mp hr_pq
    let u₀ : W := ⟨r.1, Finset.mem_union_left Q hcP⟩
    let v₀ : W := ⟨r.2, Finset.mem_union_right P hzQ⟩
    dsimp only [ψ]
    split_ifs with hcQ hzP _ hzP <;>
      simp only [E_all, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    · exact ⟨hcz, Finset.mem_inter.mpr ⟨hcP, hcQ⟩, Finset.mem_inter.mpr ⟨hzP, hzQ⟩⟩
    · exact ⟨hcz, Finset.mem_inter.mpr ⟨hcP, hcQ⟩, Finset.mem_inter.mpr ⟨hzP, hzQ⟩⟩
    · exact ⟨hcz, Or.inl ⟨Finset.mem_inter.mpr ⟨hcP, hcQ⟩, Finset.mem_sdiff.mpr ⟨hzQ, hzP⟩⟩⟩
    · exact ⟨hcz, Or.inl ⟨Finset.mem_sdiff.mpr ⟨hcP, hcQ⟩, Finset.mem_inter.mpr ⟨hzP, hzQ⟩⟩⟩
    · exact ⟨hcz, Or.inl ⟨Finset.mem_sdiff.mpr ⟨hcP, hcQ⟩, Finset.mem_sdiff.mpr ⟨hzQ, hzP⟩⟩⟩
  have hψ_inj : ∀ r₁ (hr₁ : r₁ ∈ S_comp) r₂ (hr₂ : r₂ ∈ S_comp),
      ψ r₁ hr₁ = ψ r₂ hr₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ hψ_eq
    have hpq₁ := Finset.mem_product.mp (Finset.mem_filter.mp hr₁).1
    have hpq₂ := Finset.mem_product.mp (Finset.mem_filter.mp hr₂).1
    have hcz₁ := (Finset.mem_filter.mp hr₁).2
    dsimp only [ψ] at hψ_eq
    split_ifs at hψ_eq <;> try cases hψ_eq
    · rename_i hc₁Q hz₁P hlt₁ hc₂Q hz₂P hlt₂
      injection hψ_eq with h1; injection h1 with h2; injection h2 with hsym
      rcases Sym2.eq_iff.mp hsym with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact Prod.ext (congrArg Subtype.val ha') (congrArg Subtype.val hb')
      · have h1' : r₁.1 = r₂.2 := congrArg Subtype.val ha'
        have h2' : r₁.2 = r₂.1 := congrArg Subtype.val hb'
        have hlt_rev : r₂.2 < r₂.1 := by rwa [← h1', ← h2']
        exact False.elim (lt_asymm hlt_rev hlt₂)
    · rename_i hc₁Q hz₁P hlt₁ hc₂Q hz₂P hlt₂
      injection hψ_eq with h1; injection h1 with h2; injection h2 with hsym
      rcases Sym2.eq_iff.mp hsym with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact Prod.ext (congrArg Subtype.val ha') (congrArg Subtype.val hb')
      · have h1' : r₁.1 = r₂.2 := congrArg Subtype.val ha'
        have h2' : r₁.2 = r₂.1 := congrArg Subtype.val hb'
        have hlt_rev : r₂.1 < r₂.2 := by
          rw [← h2', ← h1']; exact lt_of_le_of_ne (not_lt.mp hlt₁) (G.ne_of_adj hcz₁).symm
        exact False.elim (hlt₂ hlt_rev)
    · rename_i hc₁Q hz₁P hc₂Q hz₂P
      injection hψ_eq with h1; injection h1 with hsym
      rcases Sym2.eq_iff.mp hsym with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact Prod.ext (congrArg Subtype.val ha') (congrArg Subtype.val hb')
      · have h2' : r₁.2 = r₂.1 := congrArg Subtype.val hb'
        exact False.elim (hz₁P (h2' ▸ hpq₂.1))
    · rename_i hc₁Q hz₁P hc₂Q hz₂P
      injection hψ_eq with h1; injection h1 with hsym
      rcases Sym2.eq_iff.mp hsym with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact Prod.ext (congrArg Subtype.val ha') (congrArg Subtype.val hb')
      · have h1' : r₁.1 = r₂.2 := congrArg Subtype.val ha'
        exact False.elim (hc₁Q (h1' ▸ hpq₂.2))
    · rename_i hc₁Q hz₁P hc₂Q hz₂P
      injection hψ_eq with h1; injection h1 with hsym
      rcases Sym2.eq_iff.mp hsym with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact Prod.ext (congrArg Subtype.val ha') (congrArg Subtype.val hb')
      · have h1' : r₁.1 = r₂.2 := congrArg Subtype.val ha'
        exact False.elim (hc₁Q (h1' ▸ hpq₂.2))
  have hcomp_le : #S_comp ≤ #E_all := by
    calc #S_comp = #(S_comp.attach.image fun r ↦ ψ r.1 r.2) := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ h; exact Subtype.ext (hψ_inj r₁ hr₁ r₂ hr₂ h)
      _ ≤ #E_all := Finset.card_le_card fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨⟨r, hr⟩, _, rfl⟩; exact hψ_mem r hr
  have hE_all_card : #E_all =
      (#H₁.edgeFinset + #H₂.edgeFinset) + (#H₃.edgeFinset + (#H₄.edgeFinset + #H₄.edgeFinset)) := by
    simp [E_all]
  have hP_le : #P ≤ G.degree y := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.sdiff_subset
  have hQ_le : #Q ≤ G.degree a := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.sdiff_subset
  change #S_comp ≤ 8 * (G.degree a + G.degree y)
  omega

private lemma sum_deg_proj_le {V α : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (P : Finset α)
    (fstPair sndPair : α → V × V)
    (h_inj : Function.Injective fun q ↦ (fstPair q, sndPair q))
    (h_ne : ∀ q ∈ P, (fstPair q).1 ≠ (fstPair q).2)
    (h_lt : ∀ q ∈ P, pairCodegree G (fstPair q).1 (fstPair q).2 < K)
    (h_w1 : ∀ q ∈ P,
      (sndPair q).1 ∈ G.neighborFinset (fstPair q).1 ∩ G.neighborFinset (fstPair q).2)
    (h_w2 : ∀ q ∈ P, (sndPair q).2 ∈ G.neighborFinset (fstPair q).2) :
    ∑ q ∈ P, G.degree (fstPair q).1 ≤ 4 * K * (#G.edgeFinset) ^ 2 := by
  let T := Finset.univ.offDiag.filter fun p : V × V ↦ pairCodegree G p.1 p.2 < K
  let fib : V × V → Finset (V × V) := fun p ↦
    (G.neighborFinset p.1 ∩ G.neighborFinset p.2) ×ˢ G.neighborFinset p.2
  let ψ : α → Σ _ : V × V, V × V := fun q ↦ ⟨fstPair q, sndPair q⟩
  have hψ_mem : ∀ q ∈ P, ψ q ∈ T.sigma fib := fun q hq ↦ Finset.mem_sigma.mpr
    ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, h_ne q hq⟩, h_lt q hq⟩,
      Finset.mem_product.mpr ⟨h_w1 q hq, h_w2 q hq⟩⟩
  have hψ_inj : Function.Injective ψ := fun q₁ q₂ h ↦ by
    apply h_inj
    exact Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
  calc ∑ q ∈ P, G.degree (fstPair q).1
      = ∑ r ∈ P.image ψ, G.degree r.1.1 :=
          (Finset.sum_image (f := fun r : (Σ _ : V × V, V × V) ↦ G.degree r.1.1)
            fun q₁ _ q₂ _ h ↦ hψ_inj h).symm
    _ ≤ ∑ r ∈ T.sigma fib, G.degree r.1.1 :=
        Finset.sum_le_sum_of_subset fun r hr ↦ by
          rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩; exact hψ_mem q hq
    _ = ∑ p ∈ T, ∑ _ ∈ fib p, G.degree p.1 := Finset.sum_sigma _ _ _
    _ = ∑ p ∈ T, pairCodegree G p.1 p.2 * G.degree p.2 * G.degree p.1 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [fib, Finset.sum_const, Finset.card_product,
          card_neighborFinset_inter_eq_pairCodegree, G.card_neighborFinset_eq_degree,
          smul_eq_mul, mul_assoc]
    _ ≤ ∑ p ∈ T, K * (G.degree p.1 * G.degree p.2) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hlt := (Finset.mem_filter.mp hp).2.le
        calc pairCodegree G p.1 p.2 * G.degree p.2 * G.degree p.1
            ≤ K * G.degree p.2 * G.degree p.1 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlt)
          _ = K * (G.degree p.1 * G.degree p.2) := by ring
    _ ≤ ∑ p ∈ Finset.univ ×ˢ Finset.univ, K * (G.degree p.1 * G.degree p.2) :=
        Finset.sum_le_sum_of_subset fun _ _ ↦
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    _ = K * ((∑ a : V, G.degree a) * (∑ b : V, G.degree b)) := by
        rw [Finset.sum_product]; simp_rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    _ = 4 * K * (#G.edgeFinset) ^ 2 := by rw [G.sum_degrees_eq_twice_card_edges]; ring

private lemma card_adjacent_thin_cycleSix_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (cycleGraph 8).Free G) (K : ℕ) :
    #(@Finset.filter _ (fun H : G.Subgraph ↦
      ∃ e : cycleGraph 6 ≃g H.coe,
        pairCodegree G (e 0).1 (e 2).1 < K ∧ pairCodegree G (e 1).1 (e 3).1 < K)
      (Classical.decPred _) Finset.univ) ≤
      64 * K * (#G.edgeFinset) ^ 2 := by
  classical
  set ℱ := @Finset.filter _ (fun H : G.Subgraph ↦
    ∃ e : cycleGraph 6 ≃g H.coe,
      pairCodegree G (e 0).1 (e 2).1 < K ∧ pairCodegree G (e 1).1 (e 3).1 < K)
    (Classical.decPred _) Finset.univ
  let P4 := ((Finset.univ ×ˢ Finset.univ) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter
    fun q : (V × V) × (V × V) ↦
      [q.1.1, q.1.2, q.2.1, q.2.2].Nodup ∧
      G.Adj q.1.1 q.1.2 ∧ G.Adj q.1.2 q.2.1 ∧ G.Adj q.2.1 q.2.2 ∧
      pairCodegree G q.1.1 q.2.1 < K ∧ pairCodegree G q.1.2 q.2.2 < K
  let comp : (V × V) × (V × V) → Finset (V × V) := fun q ↦
    ((G.neighborFinset q.2.2 \ {q.1.1, q.1.2, q.2.1, q.2.2}) ×ˢ
     (G.neighborFinset q.1.1 \ {q.1.1, q.1.2, q.2.1, q.2.2})).filter fun r : V × V ↦ G.Adj r.1 r.2
  let target := P4.sigma comp
  have hmap : ∀ H ∈ ℱ, ∃ t ∈ target, ∃ e : cycleGraph 6 ≃g H.coe,
      t.1.1.1 = (e 0).1 ∧ t.1.1.2 = (e 1).1 ∧
      t.1.2.1 = (e 2).1 ∧ t.1.2.2 = (e 3).1 ∧
      t.2.1 = (e 4).1 ∧ t.2.2 = (e 5).1 := by
    intro H hH
    obtain ⟨e, hab, hxy⟩ := (Finset.mem_filter.mp hH).2
    have hadj : ∀ {i j : Fin 6}, (cycleGraph 6).Adj i j → G.Adj (e i).1 (e j).1 := fun h ↦
      H.adj_sub (e.map_rel_iff.mpr h).coe
    have h01 := hadj (by decide : (cycleGraph 6).Adj 0 1)
    have h12 := hadj (by decide : (cycleGraph 6).Adj 1 2)
    have h23 := hadj (by decide : (cycleGraph 6).Adj 2 3)
    have h34 := hadj (by decide : (cycleGraph 6).Adj 3 4)
    have h45 := hadj (by decide : (cycleGraph 6).Adj 4 5)
    have h50 := hadj (by decide : (cycleGraph 6).Adj 5 0)
    have hinj : ∀ i j : Fin 6, i ≠ j → (e i).1 ≠ (e j).1 := fun _ _ hij ↦
      Subtype.val_injective.ne (e.injective.ne hij)
    have hnd4 : [(e 0).1, (e 1).1, (e 2).1, (e 3).1].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      exact ⟨⟨hinj 0 1 (by decide), hinj 0 2 (by decide), hinj 0 3 (by decide)⟩,
        ⟨hinj 1 2 (by decide), hinj 1 3 (by decide)⟩, hinj 2 3 (by decide)⟩
    refine ⟨⟨(((e 0).1, (e 1).1), ((e 2).1, (e 3).1)), ((e 4).1, (e 5).1)⟩, ?_,
      e, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_filter.mpr ⟨by simp, hnd4, h01, h12, h23, hab, hxy⟩, ?_⟩
    simp only [comp, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨⟨⟨h34, hinj 4 0 (by decide), hinj 4 1 (by decide), hinj 4 2 (by decide),
          hinj 4 3 (by decide)⟩,
        ⟨h50.symm, hinj 5 0 (by decide), hinj 5 1 (by decide), hinj 5 2 (by decide),
          hinj 5 3 (by decide)⟩⟩, h45⟩
  choose φ hφ_mem e_of ha hx hb hy hc hz using hmap
  have hφ_inj : ∀ H₁ (hH₁ : H₁ ∈ ℱ) H₂ (hH₂ : H₂ ∈ ℱ),
      φ H₁ hH₁ = φ H₂ hH₂ → H₁ = H₂ := by
    intro H₁ hH₁ H₂ hH₂ hφ_eq
    refine subgraph_eq_of_iso_eq (e_of H₁ hH₁) (e_of H₂ hH₂) fun i ↦ ?_
    match i with
    | 0 => rw [← ha H₁ hH₁, ← ha H₂ hH₂, hφ_eq]
    | 1 => rw [← hx H₁ hH₁, ← hx H₂ hH₂, hφ_eq]
    | 2 => rw [← hb H₁ hH₁, ← hb H₂ hH₂, hφ_eq]
    | 3 => rw [← hy H₁ hH₁, ← hy H₂ hH₂, hφ_eq]
    | 4 => rw [← hc H₁ hH₁, ← hc H₂ hH₂, hφ_eq]
    | 5 => rw [← hz H₁ hH₁, ← hz H₂ hH₂, hφ_eq]
  have hcomp_bd : ∀ q ∈ P4, #(comp q) ≤ 8 * (G.degree q.1.1 + G.degree q.2.2) := by
    intro q hq
    obtain ⟨_, hnd4, hax, hxb, hby, _, _⟩ := Finset.mem_filter.mp hq
    exact card_adjacent_completions_le G hfree hax hxb hby hnd4
  have hsum_deg_a : ∑ q ∈ P4, G.degree q.1.1 ≤ 4 * K * (#G.edgeFinset) ^ 2 := by
    refine sum_deg_proj_le G K P4 (fun q ↦ (q.1.1, q.2.1)) (fun q ↦ (q.1.2, q.2.2))
      (fun q₁ q₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2))
      (fun q hq ↦ by
        obtain ⟨_, hnd4, _⟩ := Finset.mem_filter.mp hq
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd4; exact hnd4.1.2.1)
      (fun q hq ↦ (Finset.mem_filter.mp hq).2.2.2.2.2.1)
      (fun q hq ↦ by
        obtain ⟨_, _, hax, hxb, _⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hax,
          (G.mem_neighborFinset _ _).mpr hxb.symm⟩)
      (fun q hq ↦ (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hq).2.2.2.2.1)
  have hsum_deg_y : ∑ q ∈ P4, G.degree q.2.2 ≤ 4 * K * (#G.edgeFinset) ^ 2 := by
    refine sum_deg_proj_le G K P4 (fun q ↦ (q.2.2, q.1.2)) (fun q ↦ (q.2.1, q.1.1))
      (fun q₁ q₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2.2 h.1.2) (Prod.ext h.2.1 h.1.1))
      (fun q hq ↦ by
        obtain ⟨_, hnd4, _⟩ := Finset.mem_filter.mp hq
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd4; exact Ne.symm hnd4.2.1.2.1)
      (fun q hq ↦ by
        rw [pairCodegree_comm]; exact (Finset.mem_filter.mp hq).2.2.2.2.2.2)
      (fun q hq ↦ by
        obtain ⟨_, _, _, hxb, hby, _⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hby.symm,
          (G.mem_neighborFinset _ _).mpr hxb⟩)
      (fun q hq ↦ (G.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hq).2.2.1.symm)
  calc #ℱ = #(ℱ.attach.image fun H ↦ φ H.1 H.2) := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ h; exact Subtype.ext (hφ_inj H₁ hH₁ H₂ hH₂ h)
    _ ≤ #target := Finset.card_le_card fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨⟨H, hH⟩, _, rfl⟩; exact hφ_mem H hH
    _ = ∑ q ∈ P4, #(comp q) := Finset.card_sigma _ _
    _ ≤ ∑ q ∈ P4, 8 * (G.degree q.1.1 + G.degree q.2.2) := Finset.sum_le_sum hcomp_bd
    _ = 8 * (∑ q ∈ P4, G.degree q.1.1) + 8 * (∑ q ∈ P4, G.degree q.2.2) := by
        simp_rw [Nat.mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 8 * (4 * K * (#G.edgeFinset) ^ 2) + 8 * (4 * K * (#G.edgeFinset) ^ 2) := by omega
    _ = 64 * K * (#G.edgeFinset) ^ 2 := by ring

/-- **Lemma 2.8 (`lem:thin`)**: for every $K \in \mathbb{N}$, there exists $C_K > 0$ such that
every finite linearly ordered $C_8$-free graph $G$ on $n$ vertices contains at most
$C_K n^{5/2}$ $K$-thin copies of $C_6$. -/
theorem exists_card_thin_cycleGraph_six_le.{u} (K : ℕ) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (cycleGraph 8).Free G →
        (#(@Finset.filter _ (fun H : G.Subgraph ↦ IsThinCycleSix G K H)
            (Classical.decPred _) Finset.univ) : ℝ) ≤
          C_K * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) := by
  refine ⟨(4 * (K : ℝ) ^ 2 + 64 * (K : ℝ) + 1) * 5184, by positivity,
    fun {V} _ _ G _ hfree ↦ ?_⟩
  classical
  let n : ℝ := Fintype.card V
  set ℱ := @Finset.filter _ (fun H : G.Subgraph ↦ IsThinCycleSix G K H)
    (Classical.decPred _) Finset.univ
  let ℱ_opp := @Finset.filter _ (fun H : G.Subgraph ↦
    ∃ e : cycleGraph 6 ≃g H.coe,
      pairCodegree G (e 0).1 (e 2).1 < K ∧ pairCodegree G (e 3).1 (e 5).1 < K)
    (Classical.decPred _) Finset.univ
  let ℱ_adj := @Finset.filter _ (fun H : G.Subgraph ↦
    ∃ e : cycleGraph 6 ≃g H.coe,
      pairCodegree G (e 0).1 (e 2).1 < K ∧ pairCodegree G (e 1).1 (e 3).1 < K)
    (Classical.decPred _) Finset.univ
  have hsub : ℱ ⊆ ℱ_opp ∪ ℱ_adj := by
    intro H hH
    rcases exists_iso_opposite_or_adjacent_of_isThinCycleSix (Finset.mem_filter.mp hH).2 with
      hopp | hadj
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hopp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hadj⟩)
  have hcard_nat : #ℱ ≤ (4 * K ^ 2 + 64 * K + 1) * (#G.edgeFinset) ^ 2 := by
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hopp : #ℱ_opp ≤ 4 * K ^ 2 * (#G.edgeFinset) ^ 2 := card_opposite_thin_cycleSix_le G K
    have hadj : #ℱ_adj ≤ 64 * K * (#G.edgeFinset) ^ 2 := card_adjacent_thin_cycleSix_le G hfree K
    have h1 : (4 * K ^ 2 + 64 * K) * (#G.edgeFinset) ^ 2 ≤
        (4 * K ^ 2 + 64 * K + 1) * (#G.edgeFinset) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hcard_real : (#ℱ : ℝ) ≤
      (4 * (K : ℝ) ^ 2 + 64 * (K : ℝ) + 1) * ((#G.edgeFinset : ℝ)) ^ 2 := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (Nat.cast_le.mpr hcard_nat : (#ℱ : ℝ) ≤ _)
  have hedge := card_edgeFinset_le_of_free_cycleGraph_eight hfree
  have hedge_sq : ((#G.edgeFinset : ℝ)) ^ 2 ≤ 5184 * n ^ ((5 : ℝ) / 2) := by
    have he0 : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc ((#G.edgeFinset : ℝ)) ^ 2 ≤ (72 * n ^ ((5 : ℝ) / 4)) ^ 2 := by nlinarith
      _ = 5184 * n ^ ((5 : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast (n ^ ((5 : ℝ) / 4)) 2, ← Real.rpow_mul hn0]; norm_num
  calc (#ℱ : ℝ) ≤ (4 * (K : ℝ) ^ 2 + 64 * (K : ℝ) + 1) * ((#G.edgeFinset : ℝ)) ^ 2 := hcard_real
    _ ≤ (4 * (K : ℝ) ^ 2 + 64 * (K : ℝ) + 1) * (5184 * n ^ ((5 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hedge_sq (by positivity)
    _ = (4 * (K : ℝ) ^ 2 + 64 * (K : ℝ) + 1) * 5184 * n ^ ((5 : ℝ) / 2) := by ring

end ThinCycleSix

/-! ### 3. Zero-Fat Triples (Lemma 2.9, `lem:zero-fat`) -/

section ZeroFatTriples

private lemma card_cycleSix_with_altTriple_le_tripleProdCodegree {V : Type*}
    [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(@Finset.filter _ (fun H : G.Subgraph ↦
      Nonempty (cycleGraph 6 ≃g H.coe) ∧
      (S = (altTriplePair G H).1 ∨ S = (altTriplePair G H).2))
      (Classical.decPred _) Finset.univ) ≤
      tripleProdCodegree G S := by
  classical
  rw [Finset.filter_congr_decidable (h := Classical.decPred _) _]
  by_cases hcard : #S = 3
  · obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard
    rw [tripleProdCodegree_eq_of_triple G huv hvw huw.symm]
    set ℱ := Finset.univ.filter fun H : G.Subgraph ↦
      Nonempty (cycleGraph 6 ≃g H.coe) ∧
      ({u, v, w} = (altTriplePair G H).1 ∨ {u, v, w} = (altTriplePair G H).2)
    let Nuv := G.neighborFinset u ∩ G.neighborFinset v
    let Nvw := G.neighborFinset v ∩ G.neighborFinset w
    let Nwu := G.neighborFinset w ∩ G.neighborFinset u
    let target : Finset (V × V × V) := Nuv ×ˢ (Nvw ×ˢ Nwu)
    have hmap : ∀ H ∈ ℱ, ∃ t ∈ target,
        ∃ e : cycleGraph 6 ≃g H.coe,
          (e 0).1 = u ∧ (e 1).1 = t.1 ∧ (e 2).1 = v ∧
          (e 3).1 = t.2.1 ∧ (e 4).1 = w ∧ (e 5).1 = t.2.2 := by
      intro H hH
      rcases (Finset.mem_filter.mp hH).2 with ⟨⟨e₀⟩, hmem⟩
      rw [altTriplePair_eq_of_iso G e₀] at hmem
      have hbase : {u, v, w} = (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) ∨
          {u, v, w} = (({1, 3, 5} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) := by
        rcases orderTriplePair_cases
          (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₀ i).1)
          (({1, 3, 5} : Finset (Fin 6)).image fun i ↦ (e₀ i).1) with hord | hord <;>
          rw [hord] at hmem
        · exact hmem
        · exact hmem.symm
      have heven : ∃ e₁ : cycleGraph 6 ≃g H.coe,
          (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₁ i).1) = {u, v, w} := by
        rcases hbase with h0 | h1
        · exact ⟨e₀, h0.symm⟩
        · refine ⟨e₀.comp (rot6 1), ?_⟩
          have hrot1 : (({0, 2, 4} : Finset (Fin 6)).image (rot6 1)) = {1, 3, 5} := by decide
          have hcomp : (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₀.comp (rot6 1) i).1) =
              (({0, 2, 4} : Finset (Fin 6)).image (rot6 1)).image fun i ↦ (e₀ i).1 := by
            rw [Finset.image_image]; rfl
          rw [hcomp, hrot1, ← h1]
      obtain ⟨e₁, he₁⟩ := heven
      have hu_mem : u ∈ (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₁ i).1) := by rw [he₁]; simp
      obtain ⟨i₀, hi₀, hui₀⟩ := Finset.mem_image.mp hu_mem
      let e₂ : cycleGraph 6 ≃g H.coe := e₁.comp (rot6 i₀)
      have he₂_0 : (e₂ 0).1 = u := by change (e₁ (i₀ + 0)).1 = u; simpa using hui₀
      have hrot_i₀ : (({0, 2, 4} : Finset (Fin 6)).image (rot6 i₀)) = {0, 2, 4} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀
        rcases hi₀ with rfl | rfl | rfl <;> decide
      have he₂_img : (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₂ i).1) = {u, v, w} := by
        have hcomp_img : (({0, 2, 4} : Finset (Fin 6)).image fun i ↦ (e₂ i).1) =
            (({0, 2, 4} : Finset (Fin 6)).image (rot6 i₀)).image fun i ↦ (e₁ i).1 := by
          rw [Finset.image_image]; rfl
        rw [hcomp_img, hrot_i₀, he₁]
      obtain ⟨iv, hiv, hviv⟩ := Finset.mem_image.mp (show v ∈ _ by rw [he₂_img]; simp)
      obtain ⟨iw, hiw, hwiw⟩ := Finset.mem_image.mp (show w ∈ _ by rw [he₂_img]; simp)
      have hiv0 : iv ≠ 0 := fun h ↦ huv (he₂_0.symm.trans (h ▸ hviv))
      have hiw0 : iw ≠ 0 := fun h ↦ huw.symm ((h ▸ hwiw).symm.trans he₂_0)
      have hivw : iv ≠ iw := fun h ↦ hvw (hviv.symm.trans (h ▸ hwiw))
      have halign : ∃ e : cycleGraph 6 ≃g H.coe,
          (e 0).1 = u ∧ (e 2).1 = v ∧ (e 4).1 = w := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiv hiw
        rcases hiv with rfl | rfl | rfl
        · exact absurd rfl hiv0
        · rcases hiw with rfl | rfl | rfl
          · exact absurd rfl hiw0
          · exact absurd rfl hivw
          · exact ⟨e₂, he₂_0, hviv, hwiw⟩
        · rcases hiw with rfl | rfl | rfl
          · exact absurd rfl hiw0
          · refine ⟨e₂.comp (refl6 0), ?_, ?_, ?_⟩
            · change (e₂ (refl6 0 0)).1 = u
              rw [show refl6 0 0 = (0 : Fin 6) by decide]; exact he₂_0
            · change (e₂ (refl6 0 2)).1 = v
              rw [show refl6 0 2 = (4 : Fin 6) by decide]; exact hviv
            · change (e₂ (refl6 0 4)).1 = w
              rw [show refl6 0 4 = (2 : Fin 6) by decide]; exact hwiw
          · exact absurd rfl hivw
      obtain ⟨e, h0, h2, h4⟩ := halign
      refine ⟨((e 1).1, (e 3).1, (e 5).1), ?_, e, h0, rfl, h2, rfl, h4, rfl⟩
      simp only [target, Nuv, Nvw, Nwu, Finset.mem_product, Finset.mem_inter,
        G.mem_neighborFinset]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [← h0]; exact H.adj_sub (e.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 0 1)).coe
      · rw [← h2]; exact H.adj_sub (e.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 2 1)).coe
      · rw [← h2]; exact H.adj_sub (e.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 2 3)).coe
      · rw [← h4]; exact H.adj_sub (e.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 4 3)).coe
      · rw [← h4]; exact H.adj_sub (e.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 4 5)).coe
      · rw [← h0]; exact H.adj_sub (e.map_rel_iff.mpr (by decide : (cycleGraph 6).Adj 0 5)).coe
    choose φ hφ_mem e_align h0 h1 h2 h3 h4 h5 using hmap
    have hφ_inj : ∀ H₁ (hH₁ : H₁ ∈ ℱ) H₂ (hH₂ : H₂ ∈ ℱ),
        φ H₁ hH₁ = φ H₂ hH₂ → H₁ = H₂ := by
      intro H₁ hH₁ H₂ hH₂ hφ_eq
      refine subgraph_eq_of_iso_eq (e_align H₁ hH₁) (e_align H₂ hH₂) fun i ↦ ?_
      match i with
      | 0 => exact (h0 H₁ hH₁).trans (h0 H₂ hH₂).symm
      | 1 => rw [h1 H₁ hH₁, h1 H₂ hH₂, hφ_eq]
      | 2 => exact (h2 H₁ hH₁).trans (h2 H₂ hH₂).symm
      | 3 => rw [h3 H₁ hH₁, h3 H₂ hH₂, hφ_eq]
      | 4 => exact (h4 H₁ hH₁).trans (h4 H₂ hH₂).symm
      | 5 => rw [h5 H₁ hH₁, h5 H₂ hH₂, hφ_eq]
    calc #ℱ = #(ℱ.attach.image fun H ↦ φ H.1 H.2) := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ h; exact Subtype.ext (hφ_inj H₁ hH₁ H₂ hH₂ h)
      _ ≤ #target := Finset.card_le_card fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨⟨H, hH⟩, _, rfl⟩; exact hφ_mem H hH
      _ = pairCodegree G u v * pairCodegree G v w * pairCodegree G w u := by
          simp only [target, Nuv, Nvw, Nwu, Finset.card_product,
            card_neighborFinset_inter_eq_pairCodegree, mul_assoc]
  · have hzero : #(Finset.univ.filter fun H : G.Subgraph ↦
        Nonempty (cycleGraph 6 ≃g H.coe) ∧
        (S = (altTriplePair G H).1 ∨ S = (altTriplePair G H).2)) = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro H; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hiso hmem; apply hcard
      rcases hmem with rfl | rfl
      · exact (card_altTriplePair_of_iso G hiso).1
      · exact (card_altTriplePair_of_iso G hiso).2
    rw [hzero]; exact Nat.zero_le _

/-- **Lemma 2.9 (`lem:zero-fat`)**: for every $K \ge 8$, there exists $C_K > 0$ such that for
every finite linearly ordered $C_8$-free graph $G$ on $n$ vertices and every $\rho > 0$,
$\sum_{S\text{ 0-fat}} F^\#(S) \le C_K \rho n^3 + C_K n^{5/2}$. -/
theorem exists_sum_zero_fat_chargedCount_le.{u} {K : ℕ} (hK : 8 ≤ K) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {ρ : ℝ}, 0 < ρ →
        (cycleGraph 8).Free G →
        ∑ S ∈ @Finset.filter _ (fun S ↦ IsIFat G (ρ * Fintype.card V) S 0)
            (Classical.decPred _) (Finset.univ.powersetCard 3),
          (chargedCount G S : ℝ) ≤
          C_K * ρ * (Fintype.card V : ℝ) ^ 3 +
            C_K * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C₁, hC₁_pos, h_all_large⟩ := exists_sum_tripleProdCodegree_ge_lt_le.{u}
  obtain ⟨C₂, hC₂_pos, h_thin⟩ := exists_card_thin_cycleGraph_six_le.{u} K
  refine ⟨max (3 * C₁) C₂, by positivity, fun {V} _ _ G _ {ρ} hρ hfree ↦ ?_⟩
  classical
  rw [Finset.filter_congr_decidable (h := Classical.decPred _) _]
  let n : ℝ := Fintype.card V
  let L₀ : ℝ := ρ * n
  set 𝒯₀ := (Finset.univ.powersetCard 3).filter (fun S ↦ IsIFat G L₀ S 0)
  let 𝒞₀ := Finset.univ.filter fun H : G.Subgraph ↦
    Nonempty (cycleGraph 6 ≃g H.coe) ∧ IsIFat G L₀ (chargedTriple G H) 0
  have hmaps : ∀ H ∈ 𝒞₀, chargedTriple G H ∈ 𝒯₀ := by
    intro H hH
    rcases (Finset.mem_filter.mp hH).2 with ⟨hiso, hfat⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, hfat⟩
    rcases chargedTriple_mem_altTriplePair G H with h1 | h2
    · rw [h1]; exact (card_altTriplePair_of_iso G hiso).1
    · rw [h2]; exact (card_altTriplePair_of_iso G hiso).2
  have hsum_eq : ∑ S ∈ 𝒯₀, (chargedCount G S : ℝ) = (#𝒞₀ : ℝ) := by
    have hnat : ∑ S ∈ 𝒯₀, chargedCount G S = #𝒞₀ := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hfatS : IsIFat G L₀ S 0 := (Finset.mem_filter.mp hS).2
      dsimp only [chargedCount, 𝒞₀]; congr 1; ext H
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hiso, hchg⟩ ↦ ⟨⟨hiso, hchg.symm ▸ hfatS⟩, hchg⟩,
        fun ⟨⟨hiso, _⟩, hchg⟩ ↦ ⟨hiso, hchg⟩⟩
    exact_mod_cast hnat
  let 𝒞_thin := 𝒞₀.filter fun H ↦ IsThinCycleSix G K H
  let 𝒞_large := 𝒞₀.filter fun H ↦ ¬ IsThinCycleSix G K H
  have hsplit_C₀ : (#𝒞₀ : ℝ) = (#𝒞_thin : ℝ) + (#𝒞_large : ℝ) := by
    have hnat := (Finset.card_filter_add_card_filter_not (s := 𝒞₀)
      (fun H ↦ IsThinCycleSix G K H)).symm
    exact_mod_cast hnat
  have hthin_bd : (#𝒞_thin : ℝ) ≤ max (3 * C₁) C₂ * n ^ ((5 : ℝ) / 2) := by
    have hsub : 𝒞_thin ⊆ @Finset.filter _ (fun H : G.Subgraph ↦ IsThinCycleSix G K H)
        (Classical.decPred _) Finset.univ := fun H hH ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ H, (Finset.mem_filter.mp hH).2⟩
    have hle : (#𝒞_thin : ℝ) ≤
        (#(@Finset.filter _ (fun H : G.Subgraph ↦ IsThinCycleSix G K H)
          (Classical.decPred _) Finset.univ) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact (hle.trans (h_thin G hfree)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  let L₁ : ℝ := 3 * ρ * n
  let 𝒯_large := (Finset.univ.powersetCard 3).filter
    (fun S ↦ ∀ p ∈ S.offDiag,
      (K : ℝ) ≤ (pairCodegree G p.1 p.2 : ℝ) ∧ (pairCodegree G p.1 p.2 : ℝ) < L₁)
  have hlarge_bd : (#𝒞_large : ℝ) ≤ max (3 * C₁) C₂ * ρ * n ^ 3 := by
    have hex_S : ∀ H ∈ 𝒞_large, ∃ S ∈ 𝒯_large,
        S = (altTriplePair G H).1 ∨ S = (altTriplePair G H).2 := by
      intro H hH
      obtain ⟨hH_C₀, hnot_thin⟩ := Finset.mem_filter.mp hH
      obtain ⟨hiso, hfatT⟩ := (Finset.mem_filter.mp hH_C₀).2
      let T := chargedTriple G H; let p := altTriplePair G H
      let W := if T = p.1 then p.2 else p.1
      have hT_alt : T = p.1 ∨ T = p.2 := chargedTriple_mem_altTriplePair G H
      have hW_alt : W = p.1 ∨ W = p.2 := by dsimp only [W]; split_ifs <;> simp
      have hTW_pair : (T = p.1 ∧ W = p.2) ∨ (T = p.2 ∧ W = p.1) := by
        dsimp only [W]; rcases hT_alt with h1 | h2
        · simp [h1]
        · by_cases h12 : p.2 = p.1 <;> simp [h2, h12]
      have hT_card : #T = 3 := hfatT.1
      have hW_card : #W = 3 := by
        rcases hW_alt with h1 | h2
        · rw [h1]; exact (card_altTriplePair_of_iso G hiso).1
        · rw [h2]; exact (card_altTriplePair_of_iso G hiso).2
      have hT_lt : ∀ q ∈ T.offDiag, (pairCodegree G q.1 q.2 : ℝ) < L₀ := by
        obtain ⟨u, v, w, huv, huw, hvw, hTeq⟩ := Finset.card_eq_three.mp hT_card
        have hfat' : IsIFat G L₀ {u, v, w} 0 := hTeq ▸ hfatT
        rw [isIFat_zero_triple_iff G L₀ huv hvw huw.symm] at hfat'
        have hlt_of : ∀ x y : V, x ≠ y → ¬ (fatGraph G L₀).Adj x y →
            (pairCodegree G x y : ℝ) < L₀ := by
          intro x y hxy hnot; by_contra hge; push Not at hge
          exact hnot (fatGraph_adj_iff_pairCodegree.mpr ⟨hxy, hge⟩)
        have huv_lt := hlt_of u v huv hfat'.1
        have hvw_lt := hlt_of v w hvw hfat'.2.1
        have hwu_lt := hlt_of w u huw.symm hfat'.2.2
        intro q hq
        rw [hTeq, Finset.mem_offDiag] at hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with ⟨hq1, hq2, hne⟩
        rcases hq1 with h1 | h1 | h1 <;> rcases hq2 with h2 | h2 | h2 <;> rw [h1, h2] at hne ⊢
        · exact absurd rfl hne
        · exact huv_lt
        · rw [pairCodegree_comm]; exact hwu_lt
        · rw [pairCodegree_comm]; exact huv_lt
        · exact absurd rfl hne
        · exact hvw_lt
        · exact hwu_lt
        · rw [pairCodegree_comm]; exact hvw_lt
        · exact absurd rfl hne
      have havg_W_le_T : tripleAvgCodegree G W ≤ tripleAvgCodegree G T :=
        tripleAvgCodegree_other_le_chargedTriple G H
      have havg_T_lt : tripleAvgCodegree G T < L₀ := by
        obtain ⟨u, v, w, huv, huw, hvw, hTeq⟩ := Finset.card_eq_three.mp hT_card
        rw [hTeq, tripleAvgCodegree_eq_of_triple G huv hvw huw.symm]
        have h1 := hT_lt (u, v) (by rw [hTeq]; exact Finset.mem_offDiag.mpr ⟨by simp, by simp, huv⟩)
        have h2 := hT_lt (v, w) (by rw [hTeq]; exact Finset.mem_offDiag.mpr ⟨by simp, by simp, hvw⟩)
        have h3 := hT_lt (w, u)
          (by rw [hTeq]; exact Finset.mem_offDiag.mpr ⟨by simp, by simp, huw.symm⟩)
        linarith
      have hW_lt : ∀ q ∈ W.offDiag, (pairCodegree G q.1 q.2 : ℝ) < L₁ := by
        obtain ⟨x, y, z, hxy, hxz, hyz, hWeq⟩ := Finset.card_eq_three.mp hW_card
        have havg_W : ((pairCodegree G x y : ℝ) + (pairCodegree G y z : ℝ) +
            (pairCodegree G z x : ℝ)) / 3 < L₀ := by
          rw [← tripleAvgCodegree_eq_of_triple G hxy hyz hxz.symm, ← hWeq]
          exact lt_of_le_of_lt havg_W_le_T havg_T_lt
        have hc1 : (0 : ℝ) ≤ pairCodegree G x y := Nat.cast_nonneg _
        have hc2 : (0 : ℝ) ≤ pairCodegree G y z := Nat.cast_nonneg _
        have hc3 : (0 : ℝ) ≤ pairCodegree G z x := Nat.cast_nonneg _
        have hxy_lt : (pairCodegree G x y : ℝ) < L₁ := by dsimp [L₁, L₀] at *; linarith
        have hyz_lt : (pairCodegree G y z : ℝ) < L₁ := by dsimp [L₁, L₀] at *; linarith
        have hzx_lt : (pairCodegree G z x : ℝ) < L₁ := by dsimp [L₁, L₀] at *; linarith
        intro q hq
        rw [hWeq, Finset.mem_offDiag] at hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with ⟨hq1, hq2, hne⟩
        rcases hq1 with h1 | h1 | h1 <;> rcases hq2 with h2 | h2 | h2 <;> rw [h1, h2] at hne ⊢
        · exact absurd rfl hne
        · exact hxy_lt
        · rw [pairCodegree_comm]; exact hzx_lt
        · rw [pairCodegree_comm]; exact hxy_lt
        · exact absurd rfl hne
        · exact hyz_lt
        · exact hzx_lt
        · rw [pairCodegree_comm]; exact hyz_lt
        · exact absurd rfl hne
      have hL₀_le_L₁ : L₀ ≤ L₁ := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _; dsimp [L₀, L₁]; nlinarith
      have hnot_both_thin : ¬ HasThinPair G K T ∨ ¬ HasThinPair G K W := by
        by_contra hboth; push Not at hboth; apply hnot_thin
        refine ⟨hiso, ?_, ?_⟩
        · rcases hTW_pair with ⟨hT1, _⟩ | ⟨_, hW1⟩
          · exact hT1 ▸ hboth.1
          · exact hW1 ▸ hboth.2
        · rcases hTW_pair with ⟨_, hW2⟩ | ⟨hT2, _⟩
          · exact hW2 ▸ hboth.2
          · exact hT2 ▸ hboth.1
      have hge_of_not_thin : ∀ (S : Finset V), ¬ HasThinPair G K S →
          ∀ q ∈ S.offDiag, (K : ℝ) ≤ (pairCodegree G q.1 q.2 : ℝ) := by
        intro S hnt q hq; rw [Finset.mem_offDiag] at hq
        by_contra hlt; push Not at hlt
        exact hnt ⟨q.1, hq.1, q.2, hq.2.1, hq.2.2, by exact_mod_cast hlt⟩
      rcases hnot_both_thin with hntT | hntW
      · refine ⟨T, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card⟩, fun q hq ↦
            ⟨hge_of_not_thin T hntT q hq, (hT_lt q hq).trans_le hL₀_le_L₁⟩⟩, hT_alt⟩
      · refine ⟨W, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hW_card⟩, fun q hq ↦
            ⟨hge_of_not_thin W hntW q hq, hW_lt q hq⟩⟩, hW_alt⟩
    by_cases h𝒯_empty : 𝒯_large = ∅
    · have hCl_empty : 𝒞_large = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro H hH; obtain ⟨S, hS, _⟩ := hex_S H hH
        rw [h𝒯_empty] at hS; exact Finset.notMem_empty S hS
      rw [hCl_empty, Finset.card_empty, Nat.cast_zero]; positivity
    · obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr h𝒯_empty
      obtain ⟨hpow₀, hall₀⟩ := Finset.mem_filter.mp hS₀
      obtain ⟨u₀, v₀, _, huv₀, _, _, rfl⟩ :=
        Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hpow₀).2
      have hp₀ := hall₀ (u₀, v₀) (Finset.mem_offDiag.mpr ⟨by simp, by simp, huv₀⟩)
      have hK_real : (8 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hKL₁ : (K : ℝ) ≤ L₁ := le_trans hp₀.1 hp₀.2.le
      choose φ hφ_mem hφ_alt using hex_S
      have hcard_nat : #𝒞_large ≤ ∑ S ∈ 𝒯_large, tripleProdCodegree G S := by
        calc #𝒞_large
            ≤ ∑ S ∈ 𝒯_large, #(𝒞_large.filter fun H ↦
                Nonempty (cycleGraph 6 ≃g H.coe) ∧
                (S = (altTriplePair G H).1 ∨ S = (altTriplePair G H).2)) := by
              have hfib := Finset.card_eq_sum_card_fiberwise
                (f := fun H : ↥𝒞_large ↦ φ H.1 H.2) (s := 𝒞_large.attach) (t := 𝒯_large)
                (fun H _ ↦ hφ_mem H.1 H.2)
              rw [Finset.card_attach] at hfib; rw [hfib]
              refine Finset.sum_le_sum fun S _ ↦ ?_
              refine Finset.card_le_card_of_injOn (fun H ↦ H.1) (fun H hH ↦ ?_)
                (fun _ _ _ _ h ↦ Subtype.ext h)
              have hφS : φ H.1 H.2 = S := (Finset.mem_filter.mp hH).2
              have hiso : Nonempty (cycleGraph 6 ≃g H.1.coe) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp H.2).1).2.1
              refine Finset.mem_filter.mpr ⟨H.2, hiso, ?_⟩
              rw [← hφS]; exact hφ_alt H.1 H.2
          _ ≤ ∑ S ∈ 𝒯_large, #(@Finset.filter _ (fun H : G.Subgraph ↦
                Nonempty (cycleGraph 6 ≃g H.coe) ∧
                (S = (altTriplePair G H).1 ∨ S = (altTriplePair G H).2))
                (Classical.decPred _) Finset.univ) :=
              Finset.sum_le_sum fun S _ ↦ Finset.card_le_card fun H hH ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact (Finset.mem_filter.mp hH).2
          _ ≤ ∑ S ∈ 𝒯_large, tripleProdCodegree G S :=
              Finset.sum_le_sum fun S _ ↦ card_cycleSix_with_altTriple_le_tripleProdCodegree G S
      have hcard_real : (#𝒞_large : ℝ) ≤ ∑ S ∈ 𝒯_large, (tripleProdCodegree G S : ℝ) := by
        simpa only [Nat.cast_sum] using (Nat.cast_le.mpr hcard_nat : (#𝒞_large : ℝ) ≤ _)
      have h1 := hcard_real.trans (h_all_large G hfree hK_real hKL₁)
      have h2 : C₁ * L₁ * n ^ 2 = (3 * C₁) * ρ * n ^ 3 := by dsimp [L₁]; ring
      have h4 : (3 * C₁) * ρ * n ^ 3 ≤ max (3 * C₁) C₂ * ρ * n ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le) (by positivity)
      linarith
  linarith

end ZeroFatTriples
end Papers.arxiv_2607_03856
