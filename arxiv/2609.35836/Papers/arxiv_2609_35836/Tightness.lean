module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sichen Wang, "A Tight Fractional Version of Generalized Tuza's Conjecture", arXiv:2609.35836,
https://arxiv.org/abs/2609.35836. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2609_35836/README.md. -/

public import Papers.arxiv_2609_35836.MainTheorem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tightness on $K^{(r)}_{r+1}$ and Sharpness of the Local Fiber Lemma

This module formalizes the exact invariants of the complete $r$-uniform hypergraph $K^{(r)}_{r+1}$
(`TauCeti.UniformHypergraph.complete r (Fin (r + 1))`), establishing equality in the main theorem
$\tau^*(K^{(r)}_{r+1}) = \frac{r+1}{2}\,\nu(K^{(r)}_{r+1})$, the integral evaluations
$\nu(K^{(r)}_{r+1}) = 1$ and $\tau(K^{(r)}_{r+1}) = \lceil \frac{r+1}{2} \rceil$, the combined
main theorem statement, the counterexample showing that maximizing $y(M)$ cannot be omitted in the
local fiber bound for $r \ge 3$, and concrete non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2609_35836.codimOneMatchingNum_complete_succ`: $\nu(K^{(r)}_{r+1}) = 1$ for
  $r \ge 1$.
- `Papers.arxiv_2609_35836.codimOneTransversalNum_complete_succ`,
  `Papers.arxiv_2609_35836.codimOneTransversalNum_complete_succ_eq_ceil`:
  $\tau(K^{(r)}_{r+1}) = \lceil (r + 1) / 2 \rceil$ for $r \ge 1$.
- `Papers.arxiv_2609_35836.isFracCodimOneMatching_half_complete_succ`,
  `Papers.arxiv_2609_35836.fracCodimOneTransversalNum_complete_succ`: the half-integral
  matching and exact equality $\tau^*(K^{(r)}_{r+1}) = \frac{r+1}{2} = \frac{r+1}{2}\,
  \nu(K^{(r)}_{r+1})$ for $r \ge 2$.
- `Papers.arxiv_2609_35836.fractional_generalized_tuza`: full main theorem combining the upper
  bound $\tau^*(H) \le \frac{r+1}{2}\,\nu(H)$ with tightness on $K^{(r)}_{r+1}$.
- `Papers.arxiv_2609_35836.local_bound_counterexample_without_maxWeight`,
  `Papers.arxiv_2609_35836.exists_local_bound_counterexample_without_maxWeight`: for every
  $r \ge 3$, $K^{(r)}_{r+1}$ with $y_e = 0$ on an edge $e$ and $y_f = 1/2$ elsewhere has
  $M = \{e\}$ a maximum $(r - 1)$-matching yet $y(P_e) = r/2 > 1 + (r - 2)\,y_e$.
- `Papers.arxiv_2609_35836.k4_5_separation_witness`,
  `Papers.arxiv_2609_35836.disjointTwoEdges_witness`: concrete non-vacuity and separation
  witnesses.

## Source correspondence

- `fractional-tuza.tex` (`arXiv:2609.35836`):
  - Paragraph 1 (`K^{(r)}_{r+1}` integral invariants, line 33):
    `exists_sub_of_mem_edges_complete_succ`, `card_filter_complete_succ_eq_two`,
    `codimOneMatchingNum_complete_succ`, `codimOneTransversalNum_complete_succ`,
    `codimOneTransversalNum_complete_succ_eq_ceil`.
  - Theorem (`\label{thm:main}`, lines 37–43 & 62–64):
    `isFracCodimOneMatching_half_complete_succ`, `fracCodimOneTransversalNum_complete_succ`,
    `fractional_generalized_tuza`.
  - Sharpness remark on Lemma `lem:local` (line 61):
    `local_bound_counterexample_without_maxWeight`,
    `exists_local_bound_counterexample_without_maxWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35836

open Finset
open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

section CompleteSucc

/-- Every `r`-element subset of `Fin (r + 1)` is `Finset.univ.erase i` for a unique
`i : Fin (r + 1)`. -/
private lemma mem_edges_complete_succ_iff {r : ℕ} {e : Finset (Fin (r + 1))} :
    e ∈ (complete r (Fin (r + 1))).edges ↔ ∃ i : Fin (r + 1), e = Finset.univ.erase i := by
  rw [mem_edges_complete]
  constructor
  · intro hcard
    have hc : (Finset.univ \ e).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ e), Finset.card_univ, Fintype.card_fin,
        hcard]
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    refine ⟨i, ?_⟩
    have hi_sdiff : i ∈ Finset.univ \ e := hi ▸ Finset.mem_singleton_self i
    have hi_not : i ∉ e := (Finset.mem_sdiff.mp hi_sdiff).2
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hxe hxi
      exact hi_not (hxi ▸ hxe)
    · intro hne
      by_contra hxe
      have hxs : x ∈ Finset.univ \ e := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxe⟩
      rw [hi, Finset.mem_singleton] at hxs
      exact hne hxs
  · rintro ⟨i, rfl⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega

/-- `K^{(r)}_{r+1}` has `r + 1` edges. -/
theorem card_edges_complete_succ (r : ℕ) :
    #(complete r (Fin (r + 1))).edges = r + 1 := by
  rw [card_edges_complete, Fintype.card_fin, Nat.choose_succ_self_right]

/-- Any two edges of `K^{(r)}_{r+1}` share at least `r - 1` vertices. -/
theorem exists_sub_of_mem_edges_complete_succ {r : ℕ} {e₁ e₂ : Finset (Fin (r + 1))}
    (he₁ : e₁ ∈ (complete r (Fin (r + 1))).edges)
    (he₂ : e₂ ∈ (complete r (Fin (r + 1))).edges) :
    ∃ s : Finset (Fin (r + 1)), s.card = r - 1 ∧ s ⊆ e₁ ∧ s ⊆ e₂ := by
  have hc1 : e₁.card = r := (complete r (Fin (r + 1))).edge_card e₁ he₁
  have hc2 : e₂.card = r := (complete r (Fin (r + 1))).edge_card e₂ he₂
  have hunion : (e₁ ∪ e₂).card ≤ r + 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (e₁ ∪ e₂)
  have hcard_inter : r - 1 ≤ (e₁ ∩ e₂).card := by
    have h := Finset.card_union_add_card_inter e₁ e₂
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard_inter
  exact ⟨s, hs_card, hs_sub.trans Finset.inter_subset_left, hs_sub.trans Finset.inter_subset_right⟩

/-- **Matching number of `K^{(r)}_{r+1}`**: `ν(K^{(r)}_{r+1}) = 1` for every `r ≥ 1`. -/
theorem codimOneMatchingNum_complete_succ {r : ℕ} (hr : 1 ≤ r) :
    codimOneMatchingNum (complete r (Fin (r + 1))) = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hMcard⟩ := exists_isCodimOneMatching_card_eq (complete r (Fin (r + 1)))
    rw [← hMcard, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    by_contra hne
    exact hM.pairwise he₁ he₂ hne
      (exists_sub_of_mem_edges_complete_succ (hM.subset_edges he₁) (hM.subset_edges he₂))
  · refine one_le_codimOneMatchingNum_of_nonempty ?_
    rw [← Finset.card_pos, card_edges_complete_succ]
    omega

/-- For `r ≥ 1`, every `(r - 1)`-subset of `Fin (r + 1)` lies in exactly `2` edges of
`K^{(r)}_{r+1}`. -/
theorem card_filter_complete_succ_eq_two {r : ℕ} (hr : 1 ≤ r)
    {s : Finset (Fin (r + 1))} (hs : s.card = r - 1) :
    ((complete r (Fin (r + 1))).edges.filter (s ⊆ ·)).card = 2 := by
  have hcomp_card : (Finset.univ \ s).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hs]
    omega
  rw [← hcomp_card]
  symm
  refine Finset.card_bij (fun a _ ↦ insert a s) ?_ ?_ ?_
  · intro a ha
    have ha_not : a ∉ s := (Finset.mem_sdiff.mp ha).2
    rw [Finset.mem_filter, mem_edges_complete, Finset.card_insert_of_notMem ha_not, hs]
    exact ⟨by omega, Finset.subset_insert a s⟩
  · intro a₁ ha₁ a₂ _ heq
    have ha₁_not : a₁ ∉ s := (Finset.mem_sdiff.mp ha₁).2
    have hmem : a₁ ∈ insert a₂ s := heq ▸ Finset.mem_insert_self a₁ s
    rcases Finset.mem_insert.mp hmem with rfl | h
    · rfl
    · exact absurd h ha₁_not
  · intro e he
    rw [Finset.mem_filter, mem_edges_complete] at he
    have hdiff : (e \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset he.2, he.1, hs]
      omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdiff
    have ha_sdiff : a ∈ e \ s := ha ▸ Finset.mem_singleton_self a
    have ha_e : a ∈ e := (Finset.mem_sdiff.mp ha_sdiff).1
    have ha_not_s : a ∉ s := (Finset.mem_sdiff.mp ha_sdiff).2
    refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha_not_s⟩, ?_⟩
    ext x
    simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | hxs)
      · exact ha_e
      · exact he.2 hxs
    · intro hxe
      by_cases hxs : x ∈ s
      · exact Or.inr hxs
      · have hmem : x ∈ e \ s := Finset.mem_sdiff.mpr ⟨hxe, hxs⟩
        rw [ha, Finset.mem_singleton] at hmem
        exact Or.inl hmem

/-- **Integral transversal number of `K^{(r)}_{r+1}`**:
`τ(K^{(r)}_{r+1}) = (r + 2) / 2` for every `r ≥ 1`. -/
theorem codimOneTransversalNum_complete_succ {r : ℕ} (hr : 1 ≤ r) :
    codimOneTransversalNum (complete r (Fin (r + 1))) = (r + 2) / 2 := by
  refine le_antisymm ?_ ?_
  · let q : ℕ := (r + 1) / 2
    let pairSet : Fin q → Finset (Fin (r + 1)) := fun k ↦
      (Finset.univ.erase ⟨2 * k.1, by omega⟩).erase ⟨2 * k.1 + 1, by omega⟩
    let T₀ : Finset (Finset (Fin (r + 1))) := Finset.univ.image pairSet
    let sLast : Finset (Fin (r + 1)) :=
      (Finset.univ.erase ⟨r, Nat.lt_succ_self r⟩).erase (0 : Fin (r + 1))
    let T : Finset (Finset (Fin (r + 1))) :=
      if (r + 1) % 2 = 0 then T₀ else insert sLast T₀
    have hpair_card : ∀ k : Fin q, (pairSet k).card = r - 1 := fun k ↦ by
      have hne : (⟨2 * k.1 + 1, by omega⟩ : Fin (r + 1)) ≠ ⟨2 * k.1, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      dsimp [pairSet]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hsLast_card : sLast.card = r - 1 := by
      have hne : (0 : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      dsimp [sLast]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hT : IsCodimOneTransversal (complete r (Fin (r + 1))) T := by
      rw [isCodimOneTransversal_iff]
      refine ⟨fun s hs ↦ ?_, fun e he ↦ ?_⟩
      · dsimp [T] at hs
        split_ifs at hs with hrem
        · rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩
          exact hpair_card k
        · rcases Finset.mem_insert.mp hs with rfl | hs₀
          · exact hsLast_card
          · rcases Finset.mem_image.mp hs₀ with ⟨k, _, rfl⟩
            exact hpair_card k
      · obtain ⟨i, he_eq⟩ := mem_edges_complete_succ_iff.mp he
        subst he_eq
        by_cases hi : i.1 < 2 * q
        · let k : Fin q := ⟨i.1 / 2, by omega⟩
          have hk_mem : pairSet k ∈ T := by
            have hk_T₀ : pairSet k ∈ T₀ := Finset.mem_image_of_mem pairSet (Finset.mem_univ k)
            dsimp [T]
            split_ifs
            · exact hk_T₀
            · exact Finset.mem_insert_of_mem hk_T₀
          refine ⟨pairSet k, hk_mem, fun x hx ↦ ?_⟩
          rw [Finset.mem_erase]
          refine ⟨fun hxi ↦ ?_, Finset.mem_univ x⟩
          dsimp [pairSet] at hx
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          subst hxi
          have hval : x.1 = 2 * k.1 ∨ x.1 = 2 * k.1 + 1 := by
            have hkval : k.1 = x.1 / 2 := rfl
            omega
          rcases hval with h | h
          · exact hx.2.1 (Fin.ext h)
          · exact hx.1 (Fin.ext h)
        · have hqi : 2 * ((r + 1) / 2) ≤ i.1 := Nat.le_of_not_lt hi
          have hi_lt : i.1 < r + 1 := i.2
          have hrem : (r + 1) % 2 ≠ 0 := by omega
          have hi_val : i.1 = r := by omega
          have hi_eq : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hi_val
          rw [hi_eq]
          have hs_mem : sLast ∈ T := by
            dsimp [T]
            split_ifs with h0
            · exact absurd h0 hrem
            · exact Finset.mem_insert_self _ _
          exact ⟨sLast, hs_mem, Finset.erase_subset _ _⟩
    have hT_card : T.card ≤ (r + 2) / 2 := by
      dsimp [T]
      split_ifs with hrem
      · calc
          T₀.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
          _ = q := Fintype.card_fin q
          _ ≤ (r + 2) / 2 := by omega
      · calc
          (insert sLast T₀).card ≤ T₀.card + 1 := Finset.card_insert_le _ _
          _ ≤ q + 1 := Nat.add_le_add_right
              ((Finset.card_image_le).trans_eq (Fintype.card_fin q)) 1
          _ ≤ (r + 2) / 2 := by omega
    exact hT.codimOneTransversalNum_le.trans hT_card
  · obtain ⟨T, hT, hTcard⟩ := exists_isCodimOneTransversal_card_eq (complete r (Fin (r + 1)))
    have hcover : (complete r (Fin (r + 1))).edges ⊆
        T.biUnion fun s ↦ (complete r (Fin (r + 1))).edges.filter (s ⊆ ·) := by
      intro e he
      obtain ⟨s, hsT, hse⟩ := hT.exists_subset he
      exact Finset.mem_biUnion.mpr ⟨s, hsT, Finset.mem_filter.mpr ⟨he, hse⟩⟩
    have hle : r + 1 ≤ 2 * T.card := by
      calc
        r + 1 = #(complete r (Fin (r + 1))).edges := (card_edges_complete_succ r).symm
        _ ≤ (T.biUnion fun s ↦ (complete r (Fin (r + 1))).edges.filter (s ⊆ ·)).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ s ∈ T, ((complete r (Fin (r + 1))).edges.filter (s ⊆ ·)).card :=
            Finset.card_biUnion_le
        _ = ∑ _s ∈ T, 2 := Finset.sum_congr rfl fun s hsT ↦
            card_filter_complete_succ_eq_two hr (hT.card_eq hsT)
        _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

/-- Ceiling equality `⌈(r + 1) / 2⌉ = (r + 2) / 2` in `ℕ`. -/
theorem nat_ceil_add_one_div_two (r : ℕ) :
    Nat.ceil (((r : ℝ) + 1) / 2) = (r + 2) / 2 := by
  have hne : (r + 2) / 2 ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hne]
  constructor
  · rcases Nat.eq_zero_or_pos r with rfl | _
    · norm_num
    · have h1 : (r + 2) / 2 - 1 = r / 2 := by omega
      rw [h1]
      have h2 : (r / 2 : ℕ) * 2 ≤ r := Nat.div_mul_le_self r 2
      have h3 : ((r / 2 : ℕ) : ℝ) * 2 ≤ (r : ℝ) := by exact_mod_cast h2
      linarith
  · have h1 : r + 1 ≤ 2 * ((r + 2) / 2) := by omega
    have h2 : (r : ℝ) + 1 ≤ 2 * (((r + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith

/-- Ceiling form of the integral transversal number: `τ(K^{(r)}_{r+1}) = ⌈(r + 1) / 2⌉` for
`r ≥ 1`. -/
theorem codimOneTransversalNum_complete_succ_eq_ceil {r : ℕ} (hr : 1 ≤ r) :
    codimOneTransversalNum (complete r (Fin (r + 1))) = Nat.ceil (((r : ℝ) + 1) / 2) := by
  rw [codimOneTransversalNum_complete_succ hr, nat_ceil_add_one_div_two]

/-- On `K^{(r)}_{r+1}` (`r ≥ 1`), the constant edge weight `1 / 2` is a fractional
`(r - 1)`-matching of total weight `(r + 1) / 2`. -/
theorem isFracCodimOneMatching_half_complete_succ {r : ℕ} (hr : 1 ≤ r) :
    IsFracCodimOneMatching (complete r (Fin (r + 1))) (fun _ ↦ 1 / 2) ∧
      fracCodimOneMatchingWeight (complete r (Fin (r + 1))) (fun _ ↦ 1 / 2) =
        ((r : ℝ) + 1) / 2 := by
  rw [isFracCodimOneMatching_iff_filter]
  refine ⟨⟨fun _ _ ↦ by norm_num, fun s hs ↦ ?_⟩, ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, card_filter_complete_succ_eq_two hr hs]
    norm_num
  · rw [fracCodimOneMatchingWeight_def, Finset.sum_const, nsmul_eq_mul,
      card_edges_complete_succ]
    push_cast
    ring

/-- Tightness on `K^{(r)}_{r+1}`: for every `r ≥ 2`, `K^{(r)}_{r+1}` satisfies
`τ*(K^{(r)}_{r+1}) = (r + 1) / 2 = ((r + 1) / 2) * ν(K^{(r)}_{r+1})`. -/
theorem fracCodimOneTransversalNum_complete_succ {r : ℕ} (hr : 2 ≤ r) :
    fracCodimOneTransversalNum (complete r (Fin (r + 1))) = ((r : ℝ) + 1) / 2 ∧
      fracCodimOneTransversalNum (complete r (Fin (r + 1))) =
        ((r : ℝ) + 1) / 2 * (codimOneMatchingNum (complete r (Fin (r + 1))) : ℝ) := by
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) hr
  obtain ⟨hy, hwt⟩ := isFracCodimOneMatching_half_complete_succ hr1
  have hlower : ((r : ℝ) + 1) / 2 ≤ fracCodimOneTransversalNum (complete r (Fin (r + 1))) := by
    rw [← hwt]
    exact hy.weight_le_fracCodimOneTransversalNum
  have hupper : fracCodimOneTransversalNum (complete r (Fin (r + 1))) ≤ ((r : ℝ) + 1) / 2 := by
    have hle := fracCodimOneTransversalNum_le hr (complete r (Fin (r + 1)))
    rwa [codimOneMatchingNum_complete_succ hr1, Nat.cast_one, mul_one] at hle
  have htau : fracCodimOneTransversalNum (complete r (Fin (r + 1))) = ((r : ℝ) + 1) / 2 :=
    le_antisymm hupper hlower
  refine ⟨htau, ?_⟩
  rw [htau, codimOneMatchingNum_complete_succ hr1, Nat.cast_one, mul_one]

/-- **Fractional generalized Tuza bound with tightness**: every `r`-uniform hypergraph `H` on a
finite vertex set with `r ≥ 2` satisfies `τ*(H) ≤ ((r + 1) / 2) * ν(H)`, with equality for
`K^{(r)}_{r+1}`. -/
theorem fractional_generalized_tuza.{u} {r : ℕ} (hr : 2 ≤ r) :
    (∀ {V : Type u} [Fintype V] (H : UniformHypergraph r V),
      fracCodimOneTransversalNum H ≤ ((r : ℝ) + 1) / 2 * (codimOneMatchingNum H : ℝ)) ∧
      fracCodimOneTransversalNum (complete r (Fin (r + 1))) =
        ((r : ℝ) + 1) / 2 * (codimOneMatchingNum (complete r (Fin (r + 1))) : ℝ) :=
  ⟨fun H ↦ fracCodimOneTransversalNum_le hr H,
    (fracCodimOneTransversalNum_complete_succ hr).2⟩

/-- Sharpness of maximizing `y(M)` in the local fiber bound for an arbitrary edge `e₀` of
`K^{(r)}_{r+1}` (`r ≥ 3`): setting `y` to `0` on `e₀` and `1 / 2` elsewhere gives a fractional
`(r - 1)`-matching with maximum matching `M = {e₀}` and
`y(P_{e₀}) = r / 2 > 1 + (r - 2) * y_{e₀}`. -/
theorem local_bound_counterexample_without_maxWeight {r : ℕ} (hr : 3 ≤ r)
    {e₀ : Finset (Fin (r + 1))} (he₀ : e₀ ∈ (complete r (Fin (r + 1))).edges) :
    let H := complete r (Fin (r + 1))
    let M : Finset (Finset (Fin (r + 1))) := {e₀}
    let y : Finset (Fin (r + 1)) → ℝ := fun f ↦ if f = e₀ then 0 else 1 / 2
    IsFracCodimOneMatching H y ∧
      IsCodimOneMatching H M ∧ M.card = codimOneMatchingNum H ∧ e₀ ∈ M ∧
      ∑ f ∈ uniqueOverlapFiber H M e₀, y f = (r : ℝ) / 2 ∧
      1 + ((r : ℝ) - 2) * y e₀ < ∑ f ∈ uniqueOverlapFiber H M e₀, y f := by
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 3) hr
  let H := complete r (Fin (r + 1))
  let M : Finset (Finset (Fin (r + 1))) := {e₀}
  let y : Finset (Fin (r + 1)) → ℝ := fun f ↦ if f = e₀ then 0 else 1 / 2
  have hy : IsFracCodimOneMatching H y := by
    rw [isFracCodimOneMatching_iff_filter]
    refine ⟨fun f _ ↦ by dsimp [y]; split_ifs <;> norm_num, fun s hs ↦ ?_⟩
    calc
      ∑ f ∈ H.edges.filter (s ⊆ ·), y f
          ≤ ∑ _f ∈ H.edges.filter (s ⊆ ·), (1 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun f _ ↦ ?_
            dsimp [y]
            split_ifs <;> norm_num
      _ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, card_filter_complete_succ_eq_two hr1 hs]
            norm_num
  have hM : IsCodimOneMatching H M := isCodimOneMatching_singleton_iff.mpr he₀
  have hMcard : M.card = codimOneMatchingNum H := by
    rw [Finset.card_singleton, codimOneMatchingNum_complete_succ hr1]
  have hP_eq : uniqueOverlapFiber H M e₀ = H.edges.erase e₀ := by
    classical
    ext f
    rw [mem_uniqueOverlapFiber_iff, mem_uniqueOverlapEdges_iff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hfH, hfM, _⟩, _⟩
      exact ⟨fun h ↦ hfM (Finset.mem_singleton.mpr h), hfH⟩
    · rintro ⟨hf_ne, hfH⟩
      have hshare := exists_sub_of_mem_edges_complete_succ he₀ hfH
      have hfilt : sharedCodimOneEdges r M f = {e₀} := by
        ext e
        simp only [mem_sharedCodimOneEdges_iff, mem_singleton, M]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ hshare⟩⟩
      refine ⟨⟨hfH, ?_, ?_⟩, hshare⟩
      · rwa [Finset.mem_singleton]
      · rw [hfilt, Finset.card_singleton]
  have hsum : ∑ f ∈ uniqueOverlapFiber H M e₀, y f = (r : ℝ) / 2 := by
    rw [hP_eq]
    have hsum_half : ∑ f ∈ H.edges.erase e₀, y f = ∑ _f ∈ H.edges.erase e₀, (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      have hne : f ≠ e₀ := (Finset.mem_erase.mp hf).1
      simp [y, hne]
    rw [hsum_half, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem he₀,
      card_edges_complete_succ]
    simp only [Nat.add_sub_cancel]
    ring
  refine ⟨hy, hM, hMcard, Finset.mem_singleton_self e₀, hsum, ?_⟩
  rw [hsum]
  dsimp only
  simp only [↓reduceIte, mul_zero, add_zero]
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

/-- Existential form of sharpness for maximizing `y(M)` in the local fiber bound (`r ≥ 3`). -/
theorem exists_local_bound_counterexample_without_maxWeight {r : ℕ} (hr : 3 ≤ r) :
    ∃ (y : Finset (Fin (r + 1)) → ℝ) (M : Finset (Finset (Fin (r + 1))))
      (e₀ : Finset (Fin (r + 1))),
      let H := complete r (Fin (r + 1))
      IsFracCodimOneMatching H y ∧
      IsCodimOneMatching H M ∧ M.card = codimOneMatchingNum H ∧ e₀ ∈ M ∧
      ∑ f ∈ uniqueOverlapFiber H M e₀, y f = (r : ℝ) / 2 ∧
      1 + ((r : ℝ) - 2) * y e₀ < ∑ f ∈ uniqueOverlapFiber H M e₀, y f := by
  let e₀ : Finset (Fin (r + 1)) := Finset.univ.erase 0
  have he₀ : e₀ ∈ (complete r (Fin (r + 1))).edges :=
    mem_edges_complete_succ_iff.mpr ⟨0, rfl⟩
  exact ⟨_, _, e₀, local_bound_counterexample_without_maxWeight hr he₀⟩

/-- Non-vacuity and separation witness at `r = 4` (`K^{(4)}_5`):
`ν = 1`, `τ* = 5 / 2 < 8 / 3 < 3 = τ`, separating the exact bound `(r + 1) / 2` from `8 / 3`
and from the integral transversal number `τ`. -/
theorem k4_5_separation_witness :
    codimOneMatchingNum (complete 4 (Fin 5)) = 1 ∧
      codimOneTransversalNum (complete 4 (Fin 5)) = 3 ∧
      fracCodimOneTransversalNum (complete 4 (Fin 5)) = 5 / 2 ∧
      fracCodimOneTransversalNum (complete 4 (Fin 5)) < 8 / 3 := by
  have hm := codimOneMatchingNum_complete_succ (r := 4) (by decide)
  have ht := codimOneTransversalNum_complete_succ (r := 4) (by decide)
  have hf := (fracCodimOneTransversalNum_complete_succ (r := 4) (by decide)).1
  norm_num at ht hf
  refine ⟨hm, ht, hf, ?_⟩
  rw [hf]
  norm_num

/-- Non-vacuity witness on a non-complete `3`-uniform hypergraph on `Fin 6` consisting of two
disjoint triples, attaining `ν = 2`, `τ = 2`, and `τ* = 2 ≤ ((3 + 1) / 2) * ν = 4`. -/
theorem disjointTwoEdges_witness :
    let H : UniformHypergraph 3 (Fin 6) :=
      ⟨{{0, 1, 2}, {3, 4, 5}}, fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he'
        · decide
        · rw [Finset.mem_singleton.mp he']; decide⟩
    codimOneMatchingNum H = 2 ∧
      codimOneTransversalNum H = 2 ∧
      fracCodimOneTransversalNum H = 2 ∧
      fracCodimOneTransversalNum H ≤ ((3 : ℝ) + 1) / 2 * (codimOneMatchingNum H : ℝ) := by
  let e₁ : Finset (Fin 6) := {0, 1, 2}
  let e₂ : Finset (Fin 6) := {3, 4, 5}
  let H : UniformHypergraph 3 (Fin 6) :=
    ⟨{e₁, e₂}, fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · decide
      · rw [Finset.mem_singleton.mp he']; decide⟩
  have hne : e₁ ≠ e₂ := by decide
  have hM : IsCodimOneMatching H {e₁, e₂} := by
    rw [isCodimOneMatching_iff]
    refine ⟨Finset.Subset.rfl, fun a ha b hb hab ⟨s, hscard, hsa, hsb⟩ ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    have hinter : (a ∩ b).card = 0 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · decide
      · decide
      · exact absurd rfl hab
    have hle : s.card ≤ (a ∩ b).card := Finset.card_le_card (Finset.subset_inter hsa hsb)
    omega
  have hν_ge : 2 ≤ codimOneMatchingNum H := by
    have hcard : ({e₁, e₂} : Finset (Finset (Fin 6))).card = 2 := Finset.card_pair hne
    simpa [hcard] using hM.card_le_codimOneMatchingNum
  have hν_le : codimOneMatchingNum H ≤ 2 := by
    have hcards : H.edges.card = 2 := Finset.card_pair hne
    exact (codimOneMatchingNum_le_card_edges H).trans_eq hcards
  have hν : codimOneMatchingNum H = 2 := le_antisymm hν_le hν_ge
  have hT : IsCodimOneTransversal H {{0, 1}, {3, 4}} := by
    rw [isCodimOneTransversal_iff]
    refine ⟨fun s hs ↦ ?_, fun e he ↦ ?_⟩
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · decide
      · rw [Finset.mem_singleton.mp hs']; decide
    · rcases Finset.mem_insert.mp he with rfl | he'
      · exact ⟨{0, 1}, Finset.mem_insert_self _ _, by decide⟩
      · rw [Finset.mem_singleton.mp he']
        exact ⟨{3, 4}, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by decide⟩
  have hτ_le : codimOneTransversalNum H ≤ 2 :=
    hT.codimOneTransversalNum_le.trans (Finset.card_le_two)
  have hτ_ge : 2 ≤ codimOneTransversalNum H :=
    hν ▸ codimOneMatchingNum_le_codimOneTransversalNum H
  have hτ : codimOneTransversalNum H = 2 := le_antisymm hτ_le hτ_ge
  have hτstar_ge : (2 : ℝ) ≤ fracCodimOneTransversalNum H := by
    have h1 := codimOneMatchingNum_le_fracCodimOneTransversalNum H
    rwa [hν, Nat.cast_ofNat] at h1
  have hτstar_le : fracCodimOneTransversalNum H ≤ 2 := by
    have h1 := fracCodimOneTransversalNum_le_codimOneTransversalNum H
    rwa [hτ, Nat.cast_ofNat] at h1
  have hτstar : fracCodimOneTransversalNum H = 2 := le_antisymm hτstar_le hτstar_ge
  refine ⟨hν, hτ, hτstar, ?_⟩
  rw [hτstar, hν]
  norm_num

end CompleteSucc

end Papers.arxiv_2609_35836
