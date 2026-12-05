module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.SixVertexC10
public import Papers.arxiv_2606_22828.SixVertexStructure

import PaperLib.Combinatorics.Hypergraph.Supersaturation
import Papers.arxiv_2606_22828.SixVertexC6Minus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global SOS Averaging, Turán Density, and Stability for $C_{4k+2}^4$ ($k \ge 2$)

This module completes Section 3.2 of Chen–Hou–Liu–Zhang–Zhao (`arXiv:2606.22828`), proving in Lean
with standard axioms:

1. **Global averaging and Cauchy–Schwarz lower bound for `c10ExtraQuad6` and `slack1440`**:
   averaging `c10ExtraQuad6` over all `6`-vertex induced subhypergraphs reproduces `c10ExtraQuad6 H`
   (`sum_c10ExtraQuad6_induceSubtype_powersetCard_six`), summing `c10LocalTerm H R u w` over all
   pairs `u, w ∈ T` is nonnegative by quadratic factorization (`sum_c10LocalTerm_all_nonneg`), and
   subtracting the diagonal yields `- (300 * |V| ^ 5) ≤ c10ExtraQuad6 H`
   (`neg_300_mul_pow_five_le_c10ExtraQuad6`) and the global `slack1440` upper bound
   (`sum_slack1440_induceSubtype_le`).
2. **Turán density and six-vertex sparse-copy lemma for $C_{10}^4$**:
`singleTuranDensity_tightCycle_ten` and
   `indCount_six_le_of_tightCycle_ten_free`.
3. **Stability for $C_{10}^4$ and main theorem for $C_{4k+2}^4$**:
   `stability_tightCycle_ten` and `tightCycle_four_k_add_two_turanDensity_and_stability`.

## Main declarations

- `Papers.arxiv_2606_22828.sum_c10ExtraQuad6_induceSubtype_powersetCard_six`
- `Papers.arxiv_2606_22828.sum_c10LocalTerm_all_nonneg`
- `Papers.arxiv_2606_22828.neg_300_mul_pow_five_le_c10ExtraQuad6`
- `Papers.arxiv_2606_22828.sum_slack1440_induceSubtype_le`
- `Papers.arxiv_2606_22828.singleTuranDensity_tightCycle_ten`
- `Papers.arxiv_2606_22828.indCount_six_le_of_tightCycle_ten_free`
- `Papers.arxiv_2606_22828.stability_tightCycle_ten`
- `Papers.arxiv_2606_22828.tightCycle_four_k_add_two_turanDensity_and_stability`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{LEM:density_C10}` (L842–855): `singleTuranDensity_tightCycle_ten_le_one_half`,
  `singleTuranDensity_tightCycle_ten`.
- `\label{LEM:no_6vertex_C10}` (L842–873): `indCount_six_le_of_tightCycle_ten_free`.
- `\label{THM:main_C_4k+2}` (L441–444, L877–892): `stability_tightCycle_ten`,
  `tightCycle_four_k_add_two_turanDensity_and_stability`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Global averaging of `c10ExtraQuad6` and `slack1440` -/

private lemma nat_choose_le_pow (a b : ℕ) : a.choose b ≤ a ^ b :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)).trans <|
    (Nat.descFactorial_eq_factorial_mul_choose a b).symm.le.trans (Nat.descFactorial_le_pow a b)

private lemma sum_card_edges_induceSubtype_powersetCard_six {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    (∑ S ∈ (univ : Finset V).powersetCard 6, #(H.induceSubtype S).edges) =
      #H.edges * (Fintype.card V - 4).choose 2 := by
  have hlhs : (∑ S ∈ (univ : Finset V).powersetCard 6, #(H.induceSubtype S).edges) =
      ∑ e ∈ H.edges, #(((univ : Finset V).powersetCard 6).filter (e ⊆ ·)) := by
    simp_rw [card_edges_induceSubtype_eq_card_filter_subset]
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [hlhs]
  have hfib : ∀ e ∈ H.edges,
      #(((univ : Finset V).powersetCard 6).filter (e ⊆ ·)) = (Fintype.card V - 4).choose 2 := by
    intro e he
    have he4 : #e = 4 := H.edge_card e he
    have hbij : #(((univ : Finset V).powersetCard 6).filter (e ⊆ ·)) =
        #((univ \ e).powersetCard 2) := by
      refine card_bij (fun S _ ↦ S \ e) ?_ ?_ ?_
      · intro S hS
        rcases mem_filter.mp hS with ⟨hS6, heS⟩
        exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) Subset.rfl,
          by rw [card_sdiff_of_subset heS, (mem_powersetCard.mp hS6).2, he4]⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [← union_sdiff_of_subset (mem_filter.mp hS₁).2,
          ← union_sdiff_of_subset (mem_filter.mp hS₂).2, hEq]
      · intro R hR
        rcases mem_powersetCard.mp hR with ⟨hRe, hcR⟩
        have hdisj : Disjoint e R := (subset_sdiff.mp hRe).2.symm
        have hsdiff : (e ∪ R) \ e = R := by
          ext z; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne,
            fun hzR ↦ ⟨Or.inr hzR, disjoint_right.mp hdisj hzR⟩⟩
        exact ⟨e ∪ R, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
          by rw [card_union_of_disjoint hdisj, he4, hcR]⟩, subset_union_left⟩, hsdiff⟩
    rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ e), card_univ, he4]
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]

private lemma choose_four_mul_sub_four_choose_two (n : ℕ) :
    n.choose 4 * (n - 4).choose 2 = 15 * n.choose 6 := by
  have hd4 := Nat.descFactorial_eq_factorial_mul_choose n 4
  have hd2 := Nat.descFactorial_eq_factorial_mul_choose (n - 4) 2
  have hd6 := Nat.descFactorial_eq_factorial_mul_choose n 6
  have hf4 : (4 : ℕ).factorial = 24 := by decide
  have hf2 : (2 : ℕ).factorial = 2 := by decide
  have hf6 : (6 : ℕ).factorial = 720 := by decide
  rw [hf4] at hd4; rw [hf2] at hd2; rw [hf6] at hd6
  have hprod : n.descFactorial 6 = n.descFactorial 4 * (n - 4).descFactorial 2 := by
    rw [show (6 : ℕ) = 4 + 1 + 1 from rfl, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ (n - 4) 1, Nat.descFactorial_one, Nat.sub_sub]
    ring
  have h48 : 48 * (n.choose 4 * (n - 4).choose 2) = 48 * (15 * n.choose 6) := by
    calc 48 * (n.choose 4 * (n - 4).choose 2)
        = (24 * n.choose 4) * (2 * (n - 4).choose 2) := by ring
      _ = n.descFactorial 4 * (n - 4).descFactorial 2 := by rw [← hd4, ← hd2]
      _ = n.descFactorial 6 := hprod.symm
      _ = 720 * n.choose 6 := hd6
      _ = 48 * (15 * n.choose 6) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 48) h48

private lemma c10ExtraQuad6_induceSubtype {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 4 V) (S : Finset V) :
    c10ExtraQuad6 (H.induceSubtype S) =
      ∑ R ∈ S.powersetCard 4, ∑ u ∈ S \ R, ∑ w ∈ (S \ R).erase u, c10LocalTerm H R u w := by
  let emb : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have hemb_edge : ∀ e : Finset S, #e = 4 →
      (e.map emb ∈ H.edges ↔ e ∈ (H.induceSubtype S).edges) := fun _ _ ↦
    mem_edges_induceSubtype_iff.symm
  have hpow4 : S.powersetCard 4 =
      ((univ : Finset S).powersetCard 4).map (mapEmbedding emb).toEmbedding := by
    ext R
    simp only [mem_powersetCard, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    constructor
    · rintro ⟨hRS, hR4⟩
      have hmap : (R.subtype (· ∈ S)).map emb = R := by
        ext x
        simp only [mem_map, emb, Function.Embedding.coe_subtype, Subtype.exists, mem_subtype,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hRS hx, hx⟩⟩
      exact ⟨R.subtype (· ∈ S), ⟨subset_univ _, by rwa [← card_map emb, hmap]⟩, hmap⟩
    · rintro ⟨R', ⟨_, hR'4⟩, rfl⟩
      refine ⟨fun x hx ↦ ?_, by rw [card_map, hR'4]⟩
      rcases mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.2
  rw [c10ExtraQuad6_def, hpow4, sum_map]
  refine sum_congr rfl fun R' hR' ↦ ?_
  have hR'4 : #R' = 4 := (mem_powersetCard.mp hR').2
  let R : Finset V := R'.map emb
  have hR_eq : (mapEmbedding emb).toEmbedding R' = R := rfl
  have hsdiff : S \ R = (univ \ R').map emb := by
    ext x
    simp only [R, mem_sdiff, mem_map, mem_univ, true_and, emb, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hxS, hxR⟩
      exact ⟨⟨x, hxS⟩, fun h ↦ hxR ⟨⟨x, hxS⟩, h, rfl⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, fun ⟨b, hb, hba⟩ ↦ ha (Subtype.ext hba ▸ hb)⟩
  rw [hR_eq, hsdiff, sum_map]
  refine sum_congr rfl fun u' hu' ↦ ?_
  have hu'R' : u' ∉ R' := (mem_sdiff.mp hu').2
  have herase : ((univ \ R').map emb).erase (emb u') = ((univ \ R').erase u').map emb := by
    ext x; simp
  rw [herase, sum_map]
  refine sum_congr rfl fun w' hw' ↦ ?_
  have hw'R' : w' ∉ R' := (mem_sdiff.mp (mem_of_mem_erase hw')).2
  exact (c10LocalTerm_map_emb hemb_edge hR'4 hu'R' hw'R').symm

/-- Averaging `c10ExtraQuad6` over all `6`-element induced subhypergraphs of `H` reproduces
`c10ExtraQuad6 H` (`1`-to-`1` correspondence between `(R, u, w)` and `S = R ∪ {u, w}`). -/
theorem sum_c10ExtraQuad6_induceSubtype_powersetCard_six {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    (∑ S ∈ (univ : Finset V).powersetCard 6, c10ExtraQuad6 (H.induceSubtype S)) =
      c10ExtraQuad6 H := by
  have hrewrite : ∀ S : Finset V,
      c10ExtraQuad6 (H.induceSubtype S) =
        ∑ R ∈ (univ : Finset V).powersetCard 4, ∑ u ∈ univ \ R, ∑ w ∈ (univ \ R).erase u,
          (if R ⊆ S ∧ u ∈ S ∧ w ∈ S then c10LocalTerm H R u w else 0) := by
    intro S
    rw [c10ExtraQuad6_induceSubtype]
    have hpow : S.powersetCard 4 = ((univ : Finset V).powersetCard 4).filter (· ⊆ S) := by
      ext R; simp [mem_powersetCard, mem_filter, and_comm]
    rw [hpow, sum_filter]
    refine sum_congr rfl fun R _ ↦ ?_
    by_cases hRS : R ⊆ S
    · simp only [hRS, true_and, ↓reduceIte]
      have hsdiff : S \ R = (univ \ R).filter (· ∈ S) := by
        ext x; simp [mem_sdiff, mem_filter, and_comm]
      rw [hsdiff, sum_filter]
      refine sum_congr rfl fun u _ ↦ ?_
      by_cases huS : u ∈ S
      · simp only [huS, true_and, ↓reduceIte]
        have herase : ((univ \ R).filter (· ∈ S)).erase u =
            ((univ \ R).erase u).filter (· ∈ S) := by
          ext x; simp [mem_erase, mem_filter]; tauto
        rw [herase, sum_filter]
      · simp [huS]
    · simp [hRS]
  simp_rw [hrewrite]
  rw [sum_comm]
  rw [c10ExtraQuad6_def]
  refine sum_congr rfl fun R hR ↦ ?_
  have hR4 : #R = 4 := (mem_powersetCard.mp hR).2
  rw [sum_comm]
  refine sum_congr rfl fun u hu ↦ ?_
  have huR : u ∉ R := (mem_sdiff.mp hu).2
  rw [sum_comm]
  refine sum_congr rfl fun w hw ↦ ?_
  have hwu : w ≠ u := ne_of_mem_erase hw
  have hwR : w ∉ R := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  let S₀ : Finset V := insert u (insert w R)
  have hS₀_mem : S₀ ∈ (univ : Finset V).powersetCard 6 := by
    refine mem_powersetCard.mpr ⟨subset_univ S₀, ?_⟩
    rw [card_insert_of_notMem (by simp [Ne.symm hwu, huR]),
      card_insert_of_notMem hwR, hR4]
  have hiff : ∀ S ∈ (univ : Finset V).powersetCard 6,
      (R ⊆ S ∧ u ∈ S ∧ w ∈ S) ↔ S = S₀ := fun S hS ↦ by
    have hS6 : #S = 6 := (mem_powersetCard.mp hS).2
    have hS₀6 : #S₀ = 6 := (mem_powersetCard.mp hS₀_mem).2
    refine ⟨fun ⟨hRS, huS, hwS⟩ ↦ ?_, fun hEq ↦ by subst hEq; exact ⟨fun _ hx ↦ by
      simp [S₀, hx], by simp [S₀], by simp [S₀]⟩⟩
    have hsub : S₀ ⊆ S := insert_subset huS (insert_subset hwS hRS)
    exact (eq_of_subset_of_card_le hsub (hS6.trans_le hS₀6.symm.le)).symm
  have hcongr : ∑ S ∈ (univ : Finset V).powersetCard 6,
      (if R ⊆ S ∧ u ∈ S ∧ w ∈ S then c10LocalTerm H R u w else 0) =
      ∑ S ∈ (univ : Finset V).powersetCard 6,
        (if S = S₀ then c10LocalTerm H R u w else 0) :=
    sum_congr rfl fun S hS ↦ if_congr (hiff S hS) rfl rfl
  rw [hcongr, sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hS₀_mem h]

private lemma sum_mul_sum_sq {V : Type*} (T : Finset V) (c : ℤ) (f : V → ℤ) :
    (∑ u ∈ T, ∑ w ∈ T, c * f u * f w) = c * (∑ u ∈ T, f u) ^ 2 := by
  rw [sq, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun w _ ↦ by ring

private lemma sum_sum_sum_comm {α β γ : Type*} (s : Finset α) (t : Finset β) (r : Finset γ)
    (f : α → β → γ → ℤ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ r, f a b c) = ∑ c ∈ r, ∑ a ∈ s, ∑ b ∈ t, f a b c := by
  have h1 : ∀ a ∈ s, (∑ b ∈ t, ∑ c ∈ r, f a b c) = ∑ c ∈ r, ∑ b ∈ t, f a b c :=
    fun _ _ ↦ sum_comm
  rw [sum_congr rfl h1, sum_comm]

/-- Summing `c10LocalTerm H R u w` over all ordered pairs `(u, w) ∈ T × T` is nonnegative by
factoring into sums of squares. -/
theorem sum_c10LocalTerm_all_nonneg {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 4 V) (R T : Finset V) :
    0 ≤ ∑ u ∈ T, ∑ w ∈ T, c10LocalTerm H R u w := by
  simp_rw [c10LocalTerm_def]
  by_cases hRe : R ∈ H.edges
  · simp only [hRe, not_true_eq_false, ↓reduceIte]
    rw [sum_sum_sum_comm]
    refine sum_nonneg fun P _ ↦ ?_
    let k (v : V) : ℤ :=
      if #(c10LinkSub H R v) = 2 then
        (if c10LinkSub H R v = P ∨ c10LinkSub H R v = R \ P then 2 else -1)
      else 0
    have hsq : (∑ u ∈ T, ∑ w ∈ T, 3 * k u * k w) = 3 * (∑ u ∈ T, k u) ^ 2 :=
      sum_mul_sum_sq T 3 k
    change 0 ≤ ∑ u ∈ T, ∑ w ∈ T, 3 * k u * k w
    rw [hsq]
    positivity
  · simp only [hRe, not_false_eq_true, ↓reduceIte]
    have houter : (∑ u ∈ T, ∑ w ∈ T,
        ((if #(c10LinkSub H R u) = 1 ∧ #(c10LinkSub H R w) = 1 then (16 : ℤ) else 0) +
          ∑ x ∈ R,
            (let u1 (v : V) : ℤ :=
              if #(c10LinkSub H R v) = 1 then (if x ∈ c10LinkSub H R v then 3 else -1) else 0
             let u3 (v : V) : ℤ :=
              if #(c10LinkSub H R v) = 3 then (if x ∉ c10LinkSub H R v then 3 else -1) else 0
             let g (v : V) : ℤ := -u1 v + 2 * u3 v
             2 * g u * g w + u1 u * u1 w))) =
        (∑ u ∈ T, ∑ w ∈ T,
          if #(c10LinkSub H R u) = 1 ∧ #(c10LinkSub H R w) = 1 then (16 : ℤ) else 0) +
        (∑ u ∈ T, ∑ w ∈ T, ∑ x ∈ R,
          (let u1 (v : V) : ℤ :=
            if #(c10LinkSub H R v) = 1 then (if x ∈ c10LinkSub H R v then 3 else -1) else 0
           let u3 (v : V) : ℤ :=
            if #(c10LinkSub H R v) = 3 then (if x ∉ c10LinkSub H R v then 3 else -1) else 0
           let g (v : V) : ℤ := -u1 v + 2 * u3 v
           2 * g u * g w + u1 u * u1 w)) := by
      calc _ = ∑ u ∈ T,
            ((∑ w ∈ T, if #(c10LinkSub H R u) = 1 ∧ #(c10LinkSub H R w) = 1 then (16 : ℤ) else 0) +
              ∑ w ∈ T, ∑ x ∈ R, _) := sum_congr rfl fun u _ ↦ sum_add_distrib
        _ = _ := sum_add_distrib
    rw [houter]
    let a (v : V) : ℤ := if #(c10LinkSub H R v) = 1 then 4 else 0
    have hfirst : (∑ u ∈ T, ∑ w ∈ T,
        if #(c10LinkSub H R u) = 1 ∧ #(c10LinkSub H R w) = 1 then (16 : ℤ) else 0) =
        1 * (∑ u ∈ T, a u) ^ 2 := by
      rw [← sum_mul_sum_sq T 1 a]
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ ?_
      by_cases hu : #(c10LinkSub H R u) = 1 <;> by_cases hw : #(c10LinkSub H R w) = 1 <;>
        simp [a, hu, hw]
    have hsecond : 0 ≤ ∑ u ∈ T, ∑ w ∈ T, ∑ x ∈ R,
        (let u1 (v : V) : ℤ :=
          if #(c10LinkSub H R v) = 1 then (if x ∈ c10LinkSub H R v then 3 else -1) else 0
         let u3 (v : V) : ℤ :=
          if #(c10LinkSub H R v) = 3 then (if x ∉ c10LinkSub H R v then 3 else -1) else 0
         let g (v : V) : ℤ := -u1 v + 2 * u3 v
         2 * g u * g w + u1 u * u1 w) := by
      rw [sum_sum_sum_comm]
      refine sum_nonneg fun x _ ↦ ?_
      let u1 (v : V) : ℤ :=
        if #(c10LinkSub H R v) = 1 then (if x ∈ c10LinkSub H R v then 3 else -1) else 0
      let u3 (v : V) : ℤ :=
        if #(c10LinkSub H R v) = 3 then (if x ∉ c10LinkSub H R v then 3 else -1) else 0
      let g (v : V) : ℤ := -u1 v + 2 * u3 v
      have hsplit : (∑ u ∈ T, ∑ w ∈ T, (2 * g u * g w + u1 u * u1 w)) =
          2 * (∑ u ∈ T, g u) ^ 2 + 1 * (∑ u ∈ T, u1 u) ^ 2 := by
        calc (∑ u ∈ T, ∑ w ∈ T, (2 * g u * g w + u1 u * u1 w))
            = ∑ u ∈ T, ((∑ w ∈ T, 2 * g u * g w) + (∑ w ∈ T, u1 u * u1 w)) :=
              sum_congr rfl fun u _ ↦ sum_add_distrib
          _ = (∑ u ∈ T, ∑ w ∈ T, 2 * g u * g w) + (∑ u ∈ T, ∑ w ∈ T, u1 u * u1 w) :=
              sum_add_distrib
          _ = 2 * (∑ u ∈ T, g u) ^ 2 + 1 * (∑ u ∈ T, u1 u) ^ 2 := by
              rw [sum_mul_sum_sq T 2 g, ← sum_mul_sum_sq T 1 u1]
              congr 1; exact sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ by ring
      change 0 ≤ ∑ u ∈ T, ∑ w ∈ T, (2 * g u * g w + u1 u * u1 w)
      rw [hsplit]
      positivity
    rw [hfirst]
    exact add_nonneg (by positivity) hsecond

/-- Global lower bound `- (300 * |V| ^ 5) ≤ c10ExtraQuad6 H` obtained by subtracting the diagonal
from `sum_c10LocalTerm_all_nonneg`. -/
theorem neg_300_mul_pow_five_le_c10ExtraQuad6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    - (300 * (Fintype.card V : ℤ) ^ 5) ≤ c10ExtraQuad6 H := by
  set n : ℕ := Fintype.card V
  have hR_le : ∀ R ∈ (univ : Finset V).powersetCard 4,
      - (300 * (n : ℤ)) ≤
        ∑ u ∈ univ \ R, ∑ w ∈ (univ \ R).erase u, c10LocalTerm H R u w := by
    intro R hR
    have hR4 : #R = 4 := (mem_powersetCard.mp hR).2
    let T := univ \ R
    have hT_le : #T ≤ n := (card_le_univ T).trans_eq rfl
    have hsplit : (∑ u ∈ T, ∑ w ∈ T.erase u, c10LocalTerm H R u w) =
        (∑ u ∈ T, ∑ w ∈ T, c10LocalTerm H R u w) - ∑ u ∈ T, c10LocalTerm H R u u := by
      have hpt : ∀ u ∈ T,
          (∑ w ∈ T.erase u, c10LocalTerm H R u w) =
            (∑ w ∈ T, c10LocalTerm H R u w) - c10LocalTerm H R u u := fun u hu ↦
        sum_erase_eq_sub hu
      rw [sum_congr rfl hpt, sum_sub_distrib]
    have hnonneg := sum_c10LocalTerm_all_nonneg H R T
    have hdiag : ∑ u ∈ T, c10LocalTerm H R u u ≤ 300 * (n : ℤ) := by
      calc ∑ u ∈ T, c10LocalTerm H R u u
          ≤ ∑ _u ∈ T, (300 : ℤ) := sum_le_sum fun u _ ↦ c10LocalTerm_le_300 H hR4 u u
        _ = (#T : ℤ) * 300 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (n : ℤ) * 300 := mul_le_mul_of_nonneg_right (by exact_mod_cast hT_le) (by norm_num)
        _ = 300 * (n : ℤ) := by ring
    change - (300 * (n : ℤ)) ≤ ∑ u ∈ T, ∑ w ∈ T.erase u, c10LocalTerm H R u w
    linarith
  have hcR4 : #((univ : Finset V).powersetCard 4) ≤ n ^ 4 := by
    rw [card_powersetCard, card_univ]
    exact nat_choose_le_pow n 4
  rw [c10ExtraQuad6_def]
  calc - (300 * (n : ℤ) ^ 5)
      = - ((n : ℤ) ^ 4 * (300 * (n : ℤ))) := by ring
    _ ≤ - ((#((univ : Finset V).powersetCard 4) : ℤ) * (300 * (n : ℤ))) := by
        have hmul : (#((univ : Finset V).powersetCard 4) : ℤ) * (300 * (n : ℤ)) ≤
            (n : ℤ) ^ 4 * (300 * (n : ℤ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcR4) (by positivity)
        linarith
    _ = ∑ _R ∈ (univ : Finset V).powersetCard 4, - (300 * (n : ℤ)) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ R ∈ (univ : Finset V).powersetCard 4,
          ∑ u ∈ univ \ R, ∑ w ∈ (univ \ R).erase u, c10LocalTerm H R u w := sum_le_sum hR_le

/-- Global six-vertex `slack1440` upper bound on every $4$-uniform hypergraph `H`. -/
theorem sum_slack1440_induceSubtype_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    (∑ S ∈ (univ : Finset V).powersetCard 6, (slack1440 (H.induceSubtype S) : ℝ)) ≤
      2880 * ((1 / 2 : ℝ) * ((Fintype.card V).choose 6 : ℝ) -
        (1 / 15 : ℝ) * (#H.edges : ℝ) * ((Fintype.card V - 4).choose 2 : ℝ)) +
        332 * (Fintype.card V : ℝ) ^ 5 := by
  have hbase_id : (1 / 45 : ℝ) * (∑ S ∈ (univ : Finset V).powersetCard 6,
        (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ))) =
      (1 / 2 : ℝ) * ((Fintype.card V).choose 6 : ℝ) -
        (1 / 15 : ℝ) * (#H.edges : ℝ) * ((Fintype.card V - 4).choose 2 : ℝ) -
        ∑ S ∈ (univ : Finset V).powersetCard 6, sixSetQuad H S := by
    have hsum_m : (∑ S ∈ (univ : Finset V).powersetCard 6,
        (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ)) =
        (#H.edges : ℝ) * ((Fintype.card V - 4).choose 2 : ℝ) := by
      have hcongr : (∑ S ∈ (univ : Finset V).powersetCard 6,
          (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ)) =
          ∑ S ∈ (univ : Finset V).powersetCard 6, (#(H.induceSubtype S).edges : ℝ) :=
        sum_congr rfl fun S hS ↦ by
          rw [card_edgeFinset_complementPairGraph (H.induceSubtype S)
            (by rw [Fintype.card_coe]; exact (mem_powersetCard.mp hS).2)]
      rw [hcongr, ← Nat.cast_sum, sum_card_edges_induceSubtype_powersetCard_six, Nat.cast_mul]
    rw [mul_assoc (1 / 15 : ℝ), ← hsum_m, mul_sum]
    have hpt : ∀ S ∈ (univ : Finset V).powersetCard 6,
        (1 / 45 : ℝ) * (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ)) =
        (1 / 2 : ℝ) - (1 / 15 : ℝ) * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          sixSetQuad H S := fun S _ ↦ by
      have h := (one_half_sub_div_fifteen_sub_sixSetQuad H S).symm
      linarith
    rw [sum_congr rfl hpt, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_powersetCard, card_univ, nsmul_eq_mul]
    ring
  have hquad := neg_div_90_mul_pow_five_le_sum_sixSetQuad H
  have hbase_le : (∑ S ∈ (univ : Finset V).powersetCard 6,
        (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
          2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ))) ≤
      45 * ((1 / 2 : ℝ) * ((Fintype.card V).choose 6 : ℝ) -
        (1 / 15 : ℝ) * (#H.edges : ℝ) * ((Fintype.card V - 4).choose 2 : ℝ)) +
        (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ 5 := by
    linarith
  have hextra_real : - (300 * (Fintype.card V : ℝ) ^ 5) ≤
      (∑ S ∈ (univ : Finset V).powersetCard 6, (c10ExtraQuad6 (H.induceSubtype S) : ℝ)) := by
    rw [← Int.cast_sum, sum_c10ExtraQuad6_induceSubtype_powersetCard_six]
    exact_mod_cast neg_300_mul_pow_five_le_c10ExtraQuad6 H
  have hslack_split : (∑ S ∈ (univ : Finset V).powersetCard 6,
        (slack1440 (H.induceSubtype S) : ℝ)) =
      64 * (∑ S ∈ (univ : Finset V).powersetCard 6,
          (3 * (#(complementPairGraph (H.induceSubtype S)).edgeFinset : ℝ) -
            2 * (disjointEdgePairs (complementPairGraph (H.induceSubtype S)) : ℝ))) -
        ∑ S ∈ (univ : Finset V).powersetCard 6, (c10ExtraQuad6 (H.induceSubtype S) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun S _ ↦ ?_
    rw [slack1440_def]
    push_cast
    ring
  rw [hslack_split]
  linarith

/-! ### 2. Turán density and six-vertex sparse copies for $C_{10}^4$ -/

private lemma slack1440_ge_neg_bad {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) :
    - (40000 : ℝ) * (#(((univ : Finset V).powersetCard 6).filter fun S ↦
        0 < configJ50.injHomCount (H.induceSubtype S) ∨
          ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)) : ℝ) ≤
      ∑ S ∈ (univ : Finset V).powersetCard 6, (slack1440 (H.induceSubtype S) : ℝ) := by
  let Bad := ((univ : Finset V).powersetCard 6).filter fun S ↦
    0 < configJ50.injHomCount (H.induceSubtype S) ∨
      ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)
  change - (40000 : ℝ) * (#Bad : ℝ) ≤ _
  have hpt : ∀ S ∈ (univ : Finset V).powersetCard 6,
      (if S ∈ Bad then (-40000 : ℝ) else 0) ≤ (slack1440 (H.induceSubtype S) : ℝ) := by
    intro S hS
    have hS6 : Fintype.card S = 6 := by rw [Fintype.card_coe]; exact (mem_powersetCard.mp hS).2
    by_cases hB : S ∈ Bad
    · simp only [hB, ↓reduceIte]
      exact_mod_cast neg_40000_le_slack1440 (H.induceSubtype S) hS6
    · simp only [hB, ↓reduceIte]
      have hnot : ¬ (0 < configJ50.injHomCount (H.induceSubtype S) ∨
          ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)) :=
        fun h ↦ hB (mem_filter.mpr ⟨hS, h⟩)
      push Not at hnot
      have h50 : ¬ configJ50.Embeds (H.induceSubtype S) :=
        mt pos_injHomCount_iff_embeds.mpr (by omega)
      have h6 : ∀ i : Fin 7, ¬ (configJ6 i).Embeds (H.induceSubtype S) := fun i ↦
        mt pos_injHomCount_iff_embeds.mpr (by have := hnot.2 i; omega)
      exact_mod_cast slack1440_nonneg_of_configJ_free hS6 h50 h6
  have hsum_bad : (∑ S ∈ (univ : Finset V).powersetCard 6,
        (if S ∈ Bad then (-40000 : ℝ) else 0)) =
      - (40000 : ℝ) * (#Bad : ℝ) := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _), sum_const,
      nsmul_eq_mul]
    ring
  calc - (40000 : ℝ) * (#Bad : ℝ)
      = ∑ S ∈ (univ : Finset V).powersetCard 6, (if S ∈ Bad then (-40000 : ℝ) else 0) :=
        hsum_bad.symm
    _ ≤ ∑ S ∈ (univ : Finset V).powersetCard 6, (slack1440 (H.induceSubtype S) : ℝ) :=
        sum_le_sum hpt

/-- Upper bound `singleTuranDensity (tightCycle 4 10 _) ≤ 1 / 2` proved from the six-vertex SOS
slack bound (`slack1440_nonneg_of_configJ_free`) and global averaging. -/
theorem singleTuranDensity_tightCycle_ten_le_one_half :
    singleTuranDensity (tightCycle 4 10 (by decide)) ≤ 1 / 2 := by
  let F := tightCycle 4 10 (by decide)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_ch6 : ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) < ((6 : ℕ).factorial : ℝ) * (n.choose 6 : ℝ) / (n : ℝ) ^ 6 :=
    (tendsto_factorial_mul_choose_div_pow 6).eventually (lt_mem_nhds (by norm_num))
  rcases Filter.eventually_atTop.mp hev_ch6 with ⟨N₁, hN₁⟩
  obtain ⟨N₂, hBad_le⟩ :=
    card_powersetCard_six_embeds_configJ_le.{0} (ε := ε / 40000) (by positivity)
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (singleTuranNumber F n : ℝ) / (n.choose 4 : ℝ) ≤ 1 / 2 + ε := by
    filter_upwards [Filter.eventually_ge_atTop
        (max 6 (max N₁ (max N₂ (⌈332 / ε⌉₊ + 1))))] with n hn
    have hn6 : 6 ≤ n := (le_max_left 6 _).trans hn
    have hn_rest := (le_max_right 6 _).trans hn
    have hnN₁ : N₁ ≤ n := (le_max_left N₁ _).trans hn_rest
    have hnN₂ : N₂ ≤ n := (le_max_left N₂ _).trans ((le_max_right N₁ _).trans hn_rest)
    have hn_ceil : ⌈332 / ε⌉₊ + 1 ≤ n :=
      (le_max_right N₂ _).trans ((le_max_right N₁ _).trans hn_rest)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hch4_pos : (0 : ℝ) < (n.choose 4 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hsub2_pos : (0 : ℝ) < ((n - 4).choose 2 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hnot_emp : ¬ F.Embeds (empty 4 (Fin n)) := fun hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨g, hg⟩
      have h10 : #F.edges = 10 := card_edges_tightCycle (by decide) (by decide)
      rcases card_pos.mp (by omega : 0 < #F.edges) with ⟨e, he⟩
      have himg := (isEmbed_iff.mp hg).2.image_mem he
      simp at himg
    obtain ⟨H, hH_free, hH_card⟩ := exists_not_embeds_card_edges_eq_singleTuranNumber hnot_emp
    have hbad_H := hBad_le H (by simpa using hnN₂) hH_free
    rw [Fintype.card_fin] at hbad_H
    have hslack_lo := slack1440_ge_neg_bad H
    have hεn6 : - (ε * (n : ℝ) ^ 6) ≤
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard 6, (slack1440 (H.induceSubtype S) : ℝ) := by
      calc - (ε * (n : ℝ) ^ 6)
          = - (40000 : ℝ) * ((ε / 40000) * (n : ℝ) ^ 6) := by ring
        _ ≤ - (40000 : ℝ) * (#(((univ : Finset (Fin n)).powersetCard 6).filter fun S ↦
            0 < configJ50.injHomCount (H.induceSubtype S) ∨
              ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)) : ℝ) := by
            linarith
        _ ≤ ∑ S ∈ (univ : Finset (Fin n)).powersetCard 6, (slack1440 (H.induceSubtype S) : ℝ) :=
            hslack_lo
    have hslack_hi := sum_slack1440_induceSubtype_le H
    rw [Fintype.card_fin, hH_card] at hslack_hi
    have h332 : 332 * (n : ℝ) ^ 5 ≤ ε * (n : ℝ) ^ 6 := by
      have hceil : 332 / ε ≤ (n : ℝ) :=
        (Nat.le_ceil (332 / ε)).trans (by exact_mod_cast (Nat.le_succ _).trans hn_ceil)
      have h332_le : 332 ≤ ε * (n : ℝ) := (div_le_iff₀' hε).mp hceil
      calc 332 * (n : ℝ) ^ 5
          ≤ (ε * (n : ℝ)) * (n : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_right h332_le (pow_nonneg hn_pos.le 5)
        _ = ε * (n : ℝ) ^ 6 := by ring
    have h720_nat : (6 : ℕ).factorial = 720 := by decide
    have h720 : ((6 : ℕ).factorial : ℝ) = 720 := by exact_mod_cast h720_nat
    have hch6_ge : (n : ℝ) ^ 6 ≤ 1440 * (n.choose 6 : ℝ) := by
      have hlt := hN₁ n hnN₁
      rw [h720, lt_div_iff₀ (pow_pos hn_pos 6)] at hlt
      linarith
    have hch_id : (n.choose 4 : ℝ) * ((n - 4).choose 2 : ℝ) = 15 * (n.choose 6 : ℝ) := by
      exact_mod_cast choose_four_mul_sub_four_choose_two n
    have hineq : 192 * (singleTuranNumber F n : ℝ) * ((n - 4).choose 2 : ℝ) ≤
        192 * ((1 / 2 + ε) * (n.choose 4 : ℝ)) * ((n - 4).choose 2 : ℝ) := by
      calc 192 * (singleTuranNumber F n : ℝ) * ((n - 4).choose 2 : ℝ)
          ≤ 1440 * (n.choose 6 : ℝ) + 2 * ε * (n : ℝ) ^ 6 := by linarith
        _ ≤ 1440 * (n.choose 6 : ℝ) + 2 * ε * (1440 * (n.choose 6 : ℝ)) := by gcongr
        _ = 192 * (1 / 2 + ε) * (15 * (n.choose 6 : ℝ)) := by ring
        _ = 192 * ((1 / 2 + ε) * (n.choose 4 : ℝ)) * ((n - 4).choose 2 : ℝ) := by
            rw [← hch_id]; ring
    have hmul_pos : 0 < 192 * ((n - 4).choose 2 : ℝ) := by positivity
    have hle_num : (singleTuranNumber F n : ℝ) ≤ (1 / 2 + ε) * (n.choose 4 : ℝ) := by
      have hre : 192 * ((n - 4).choose 2 : ℝ) * (singleTuranNumber F n : ℝ) ≤
          192 * ((n - 4).choose 2 : ℝ) * ((1 / 2 + ε) * (n.choose 4 : ℝ)) := by linarith
      exact le_of_mul_le_mul_left hre hmul_pos
    exact (div_le_iff₀ hch4_pos).mpr hle_num
  exact le_of_tendsto (tendsto_singleTuranNumber_div_choose F) hbound

/-- **Lemma 3.1(i)**: $\pi(C_{10}^4) = 1 / 2$. -/
theorem singleTuranDensity_tightCycle_ten :
    singleTuranDensity (tightCycle 4 10 (by decide)) = 1 / 2 :=
  le_antisymm singleTuranDensity_tightCycle_ten_le_one_half
    (one_half_le_singleTuranDensity_tightCycle_of_not_dvd (by decide) (by decide))

/-- **Lemma 3.1(ii)**: for every `0 < γ`, there exist `0 < ε` and
`N₀` such that in any $C_{10}^4$-free $4$-graph `H` on `Fintype.card V ≥ N₀` vertices with
`(#H.edges : ℝ) ≥ (1 / 2 - ε) * (Fintype.card V).choose 4`, every $6$-vertex $4$-graph `Q` not
isomorphic to any of `sixGraphQ 0 .. sixGraphQ 5` satisfies
`(indCount Q H : ℝ) ≤ γ * |V| ^ 6`. -/
theorem indCount_six_le_of_tightCycle_ten_free.{u} {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
        N₀ ≤ Fintype.card V →
        ¬ (tightCycle 4 10 (by decide)).Embeds H →
        (1 / 2 - ε) * ((Fintype.card V).choose 4 : ℝ) ≤ (#H.edges : ℝ) →
        ∀ Q : UniformHypergraph 4 (Fin 6),
          (∀ i : Fin 6, ¬ Q.IsIso (sixGraphQ i)) →
          (indCount Q H : ℝ) ≤ γ * (Fintype.card V : ℝ) ^ 6 := by
  classical
  let ε : ℝ := γ / 2000
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨N_J, hJ⟩ := indCount_le_of_embeds_configJ.{u} hγ
  obtain ⟨N_bad, hBad_bound⟩ :=
    card_powersetCard_six_embeds_configJ_le.{u} (ε := γ / 200000) (by positivity)
  let N₀ : ℕ := max 6 (max N_J (max N_bad (⌈332 / γ⌉₊ + 1)))
  refine ⟨ε, hε, N₀, fun {V} _ _ H hV hfree hdense Q hQ ↦ ?_⟩
  have hnN_J : N_J ≤ Fintype.card V :=
    (le_max_left N_J _).trans ((le_max_right 6 _).trans hV)
  by_cases hQ_bad : configJ50.Embeds Q ∨ ∃ i : Fin 7, (configJ6 i).Embeds Q
  · exact hJ H hnN_J hfree Q hQ_bad
  · push Not at hQ_bad
    rcases hQ_bad with ⟨hQ50, hQ6⟩
    set n : ℕ := Fintype.card V
    have hn6 : 6 ≤ n := (le_max_left 6 _).trans hV
    have hnN_bad : N_bad ≤ n :=
      (le_max_left N_bad _).trans ((le_max_right N_J _).trans ((le_max_right 6 _).trans hV))
    have hn_ceil : ⌈332 / γ⌉₊ + 1 ≤ n :=
      (le_max_right N_bad _).trans ((le_max_right N_J _).trans ((le_max_right 6 _).trans hV))
    let Copies : Finset (Finset V) :=
      ((univ : Finset V).powersetCard 6).filter fun S ↦ (H.induceSubtype S).IsIso Q
    let Bad : Finset (Finset V) :=
      ((univ : Finset V).powersetCard 6).filter fun S ↦
        0 < configJ50.injHomCount (H.induceSubtype S) ∨
          ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)
    have hCopies_card : #Copies = indCount Q H := by rw [indCount_def, Fintype.card_fin]
    have hpt : ∀ S ∈ (univ : Finset V).powersetCard 6,
        ((if S ∈ Copies then (16 : ℝ) else 0) - (if S ∈ Bad then (40000 : ℝ) else 0)) ≤
          (slack1440 (H.induceSubtype S) : ℝ) := by
      intro S hS
      have hS6 : Fintype.card S = 6 := by
        rw [Fintype.card_coe]; exact (mem_powersetCard.mp hS).2
      have hS_free_of_copy : S ∈ Copies →
          ¬ configJ50.Embeds (H.induceSubtype S) ∧
            (∀ k : Fin 7, ¬ (configJ6 k).Embeds (H.induceSubtype S)) ∧
            (∀ i : Fin 6, ¬ (H.induceSubtype S).IsIso (sixGraphQ i)) := by
        intro hSC
        have hiso := (mem_filter.mp hSC).2
        rcases isIso_iff.mp hiso with ⟨φ⟩
        refine ⟨fun h50 ↦ ?_, fun k hk ↦ ?_, fun i hi ↦ hQ i (hiso.symm.trans hi)⟩
        · rcases embeds_iff.mp h50 with ⟨_, hf⟩
          exact hQ50 (φ.isInducedEmbed.isEmbed.comp hf).embeds
        · rcases embeds_iff.mp hk with ⟨_, hf⟩
          exact hQ6 k (φ.isInducedEmbed.isEmbed.comp hf).embeds
      by_cases hSC : S ∈ Copies
      · obtain ⟨h50, h6, hQi⟩ := hS_free_of_copy hSC
        have hnotB : S ∉ Bad := fun hSB ↦ by
          rcases (mem_filter.mp hSB).2 with hpos | ⟨k, hpos⟩
          · exact h50 (pos_injHomCount_iff_embeds.mp hpos)
          · exact h6 k (pos_injHomCount_iff_embeds.mp hpos)
        simp only [hSC, hnotB, ↓reduceIte, sub_zero]
        exact_mod_cast sixteen_le_slack1440_of_not_isIso_sixGraphQ hS6 h50 h6 hQi
      · by_cases hSB : S ∈ Bad
        · simp only [hSC, hSB, ↓reduceIte, zero_sub]
          exact_mod_cast neg_40000_le_slack1440 (H.induceSubtype S) hS6
        · simp only [hSC, hSB, ↓reduceIte, sub_zero]
          have hnot : ¬ (0 < configJ50.injHomCount (H.induceSubtype S) ∨
              ∃ i : Fin 7, 0 < (configJ6 i).injHomCount (H.induceSubtype S)) :=
            fun h ↦ hSB (mem_filter.mpr ⟨hS, h⟩)
          push Not at hnot
          have h50 : ¬ configJ50.Embeds (H.induceSubtype S) :=
            mt pos_injHomCount_iff_embeds.mpr (by omega)
          have h6 : ∀ k : Fin 7, ¬ (configJ6 k).Embeds (H.induceSubtype S) := fun k ↦
            mt pos_injHomCount_iff_embeds.mpr (by have := hnot.2 k; omega)
          exact_mod_cast slack1440_nonneg_of_configJ_free hS6 h50 h6
    have hsum_Copies : (∑ S ∈ (univ : Finset V).powersetCard 6,
          if S ∈ Copies then (16 : ℝ) else 0) = 16 * (indCount Q H : ℝ) := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _), sum_const,
        hCopies_card, nsmul_eq_mul, mul_comm]
    have hsum_Bad : (∑ S ∈ (univ : Finset V).powersetCard 6,
          if S ∈ Bad then (40000 : ℝ) else 0) = 40000 * (#Bad : ℝ) := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _), sum_const,
        nsmul_eq_mul, mul_comm]
    have hslack_lo : 16 * (indCount Q H : ℝ) - 40000 * (#Bad : ℝ) ≤
        ∑ S ∈ (univ : Finset V).powersetCard 6, (slack1440 (H.induceSubtype S) : ℝ) := by
      rw [← hsum_Copies, ← hsum_Bad, ← sum_sub_distrib]
      exact sum_le_sum hpt
    have hslack_hi := sum_slack1440_induceSubtype_le H
    have hch_id : (n.choose 4 : ℝ) * ((n - 4).choose 2 : ℝ) = 15 * (n.choose 6 : ℝ) := by
      exact_mod_cast choose_four_mul_sub_four_choose_two n
    have hmul_dense : (1 / 2 - ε) * (15 * (n.choose 6 : ℝ)) ≤
        (#H.edges : ℝ) * ((n - 4).choose 2 : ℝ) := by
      rw [← hch_id, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdense (Nat.cast_nonneg _)
    have hch6_le_pow : (n.choose 6 : ℝ) ≤ (n : ℝ) ^ 6 := by exact_mod_cast nat_choose_le_pow n 6
    have hBad_le := hBad_bound H hnN_bad hfree
    have hBad_mul : 40000 * (#Bad : ℝ) ≤ (1 / 5 : ℝ) * γ * (n : ℝ) ^ 6 := by
      calc 40000 * (#Bad : ℝ)
          ≤ 40000 * ((γ / 200000) * (n : ℝ) ^ 6) := by gcongr
        _ = (1 / 5 : ℝ) * γ * (n : ℝ) ^ 6 := by ring
    have h332 : 332 * (n : ℝ) ^ 5 ≤ γ * (n : ℝ) ^ 6 := by
      have hceil : 332 / γ ≤ (n : ℝ) :=
        (Nat.le_ceil (332 / γ)).trans (by exact_mod_cast (Nat.le_succ _).trans hn_ceil)
      have h332_le : 332 ≤ γ * (n : ℝ) := (div_le_iff₀' hγ).mp hceil
      have hn5_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ 5 := pow_nonneg (Nat.cast_nonneg _) 5
      calc 332 * (n : ℝ) ^ 5
          ≤ (γ * (n : ℝ)) * (n : ℝ) ^ 5 := mul_le_mul_of_nonneg_right h332_le hn5_nonneg
        _ = γ * (n : ℝ) ^ 6 := by ring
    have heps_le : 2880 * ε * (n.choose 6 : ℝ) ≤ 2 * γ * (n : ℝ) ^ 6 := by
      dsimp only [ε]
      calc 2880 * (γ / 2000) * (n.choose 6 : ℝ)
          ≤ 2880 * (γ / 2000) * (n : ℝ) ^ 6 := by gcongr
        _ ≤ 2 * γ * (n : ℝ) ^ 6 := by
            have hn6_nonneg : (0 : ℝ) ≤ γ * (n : ℝ) ^ 6 := by positivity
            linarith
    have h16_le : 16 * (indCount Q H : ℝ) ≤ 16 * (γ * (n : ℝ) ^ 6) := by
      change (∑ S ∈ (univ : Finset V).powersetCard 6, (slack1440 (H.induceSubtype S) : ℝ)) ≤
        2880 * ((1 / 2 : ℝ) * (n.choose 6 : ℝ) -
          (1 / 15 : ℝ) * (#H.edges : ℝ) * ((n - 4).choose 2 : ℝ)) +
          332 * (n : ℝ) ^ 5 at hslack_hi
      have hn6_nonneg : (0 : ℝ) ≤ γ * (n : ℝ) ^ 6 := by positivity
      linarith
    linarith

/-! ### 3. Stability for $C_{10}^4$ and main theorem for $C_{4k+2}^4$ -/

/-- Edit-distance stability for $C_{10}^4$: for every `0 < δ`, there exist `0 < ε` and `N₀` such
that every $C_{10}^4$-free $4$-graph `H` on `Fintype.card V ≥ N₀` vertices with at least
`(1 / 2 - ε) * (Fintype.card V).choose 4` edges is within edit distance `δ * |V| ^ 4` of a
complete odd-bipartite $4$-graph `G`. -/
theorem stability_tightCycle_ten.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
        N₀ ≤ Fintype.card V →
        ¬ (tightCycle 4 10 (by decide)).Embeds H →
        (1 / 2 - ε) * ((Fintype.card V).choose 4 : ℝ) ≤ (#H.edges : ℝ) →
        ∃ G : UniformHypergraph 4 V,
          IsCompleteOddBipartite G ∧ (H.editDist G : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 4 := by
  obtain ⟨γ, hγ, N₁, hstruct⟩ := structure_from_six_vertex.{u} hδ
  obtain ⟨ε, hε, N₂, hno6⟩ := indCount_six_le_of_tightCycle_ten_free.{u} hγ
  refine ⟨ε, hε, max N₁ N₂, fun {V} _ _ H hV hfree hdense ↦ ?_⟩
  exact hstruct H ((le_max_left _ _).trans hV)
    (hno6 H ((le_max_right _ _).trans hV) hfree hdense)

/-- **Theorem 1.1**: for every `k ≥ 2`, the Turán density of the
$4$-uniform tight cycle $C_{4k+2}^4$ equals `1 / 2`, and every sufficiently large $C_{4k+2}^4$-free
$4$-graph with at least `(1 / 2 - ε) * (Fintype.card V).choose 4` edges is within edit distance
`δ * |V| ^ 4` of a complete odd-bipartite $4$-graph. -/
theorem tightCycle_four_k_add_two_turanDensity_and_stability.{u} {k : ℕ} (hk : 2 ≤ k) :
    singleTuranDensity (tightCycle 4 (4 * k + 2) (by omega)) = 1 / 2 ∧
      ∀ {δ : ℝ}, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ,
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
          N₀ ≤ Fintype.card V →
          ¬ (tightCycle 4 (4 * k + 2) (by omega)).Embeds H →
          (1 / 2 - ε) * ((Fintype.card V).choose 4 : ℝ) ≤ (#H.edges : ℝ) →
          ∃ G : UniformHypergraph 4 V,
            IsCompleteOddBipartite G ∧ (H.editDist G : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 4 := by
  have hpi_le : singleTuranDensity (tightCycle 4 (4 * k + 2) (by omega)) ≤ 1 / 2 := by
    have hemb : (tightCycle 4 (4 * k + 2) (by omega)).Embeds
        ((tightCycle 4 10 (by decide)).uniformBlowup (k - 1)) :=
      tightCycle_embeds_blowup_tightCycle_ten hk
    calc singleTuranDensity (tightCycle 4 (4 * k + 2) (by omega))
        ≤ singleTuranDensity ((tightCycle 4 10 (by decide)).uniformBlowup (k - 1)) :=
          singleTuranDensity_mono_of_embeds hemb
      _ = singleTuranDensity (tightCycle 4 10 (by decide)) :=
          singleTuranDensity_uniformBlowup (tightCycle 4 10 (by decide)) (by omega)
      _ = 1 / 2 := singleTuranDensity_tightCycle_ten
  have hndvd : ¬ 4 ∣ (4 * k + 2) := by omega
  have hpi_eq : singleTuranDensity (tightCycle 4 (4 * k + 2) (by omega)) = 1 / 2 :=
    le_antisymm hpi_le (one_half_le_singleTuranDensity_tightCycle_of_not_dvd (by omega) hndvd)
  refine ⟨hpi_eq, fun {δ} hδ ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact stability_tightCycle_ten.{u} hδ
  · obtain ⟨ε₁₀, hε₁₀, N₁, hstab₁₀⟩ := stability_tightCycle_ten.{u} (half_pos hδ)
    let η : ℝ := min (δ / 2) (ε₁₀ / 100)
    have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
    obtain ⟨N₂, hblow⟩ :=
      exists_free_subhypergraph_of_blowup_free.{u, 0} (tightCycle 4 10 (by decide))
        (by omega : 1 ≤ k - 1) hη
    have hev_ch4 : ∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℝ) < ((4 : ℕ).factorial : ℝ) * (n.choose 4 : ℝ) / (n : ℝ) ^ 4 :=
      (tendsto_factorial_mul_choose_div_pow 4).eventually (lt_mem_nhds (by norm_num))
    rcases Filter.eventually_atTop.mp hev_ch4 with ⟨N₃, hN₃⟩
    refine ⟨ε₁₀ / 2, half_pos hε₁₀, max 1 (max N₁ (max N₂ N₃)),
      fun {V} _ _ H hV hfree hdense ↦ ?_⟩
    set n : ℕ := Fintype.card V
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hV
    have hn_rest := (le_max_right 1 _).trans hV
    have hnN₁ : N₁ ≤ n := (le_max_left N₁ _).trans hn_rest
    have hnN₂ : N₂ ≤ n := (le_max_left N₂ _).trans ((le_max_right N₁ _).trans hn_rest)
    have hnN₃ : N₃ ≤ n := (le_max_right N₂ _).trans ((le_max_right N₁ _).trans hn_rest)
    have hblow_free : ¬ ((tightCycle 4 10 (by decide)).uniformBlowup (k - 1)).Embeds H :=
      fun hb ↦ by
      rcases embeds_iff.mp (tightCycle_embeds_blowup_tightCycle_ten hk) with ⟨_, hf⟩
      rcases embeds_iff.mp hb with ⟨_, hg⟩
      exact hfree (hg.comp hf).embeds
    obtain ⟨H', hH'_sub, hH'_free, hdel⟩ := hblow H hnN₂ hblow_free
    have h24_nat : (4 : ℕ).factorial = 24 := by decide
    have h24 : ((4 : ℕ).factorial : ℝ) = 24 := by exact_mod_cast h24_nat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow4_le : (n : ℝ) ^ 4 ≤ 48 * (n.choose 4 : ℝ) := by
      have hlt := hN₃ n hnN₃
      rw [h24, lt_div_iff₀ (pow_pos hn_pos 4)] at hlt
      linarith
    have hdel_ch4 : (#(H.edges \ H'.edges) : ℝ) ≤ (ε₁₀ / 2) * (n.choose 4 : ℝ) := by
      have hη_le : η ≤ ε₁₀ / 100 := min_le_right _ _
      calc (#(H.edges \ H'.edges) : ℝ)
          ≤ η * (n : ℝ) ^ 4 := hdel
        _ ≤ (ε₁₀ / 100) * (48 * (n.choose 4 : ℝ)) := by gcongr
        _ = ((48 / 100 : ℝ) * ε₁₀) * (n.choose 4 : ℝ) := by ring
        _ ≤ (ε₁₀ / 2) * (n.choose 4 : ℝ) := by
            have hch_nonneg : (0 : ℝ) ≤ (n.choose 4 : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (by linarith) hch_nonneg
    have hcard_split : #H'.edges + #(H.edges \ H'.edges) = #H.edges := by
      rw [add_comm]
      exact card_sdiff_add_card_eq_card hH'_sub
    have hH'_dense : (1 / 2 - ε₁₀) * (n.choose 4 : ℝ) ≤ (#H'.edges : ℝ) := by
      have hcast : (#H'.edges : ℝ) + (#(H.edges \ H'.edges) : ℝ) = (#H.edges : ℝ) := by
        exact_mod_cast hcard_split
      linarith
    obtain ⟨G, hG_odd, hG_edit⟩ := hstab₁₀ H' hnN₁ hH'_free hH'_dense
    have hedit_HH' : H.editDist H' = #(H.edges \ H'.edges) := by
      rw [editDist_def, symmDiff_def, sdiff_eq_empty_iff_subset.mpr hH'_sub, union_empty]
    have htri : (H.editDist G : ℝ) ≤ (H.editDist H' : ℝ) + (H'.editDist G : ℝ) := by
      exact_mod_cast H.editDist_triangle H' G
    have hη_half : η ≤ δ / 2 := min_le_left _ _
    have hedit_le : (H.editDist H' : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 4 := by
      rw [hedit_HH']
      calc (#(H.edges \ H'.edges) : ℝ)
          ≤ η * (n : ℝ) ^ 4 := hdel
        _ ≤ (δ / 2) * (n : ℝ) ^ 4 := by gcongr
    refine ⟨G, hG_odd, by linarith⟩

end Papers.arxiv_2606_22828
