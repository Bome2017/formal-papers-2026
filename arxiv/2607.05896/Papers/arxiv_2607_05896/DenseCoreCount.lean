module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Yang, "On the maximal anti-Ramsey
   problem of Burr, Erdős, Graham, and Sós for $P_4$", arXiv:2607.05896 (v1),
   https://arxiv.org/abs/2607.05896v1. Original paper copyright (c) 2026 Zixuan Yang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2607_05896.Defs

import Mathlib.Algebra.Order.Chebyshev

/-!
# Double-Counting Triple Set and Induced-Matching Partition Lower Bound

This module formalizes the double-counting argument on vertex-matching-edge triples and the
quadratic lower bound on induced-matching partitions of the dense core (`\label{lem:dense-core}`
part (ii)) from Section 2 of Zixuan Yang, *On the maximal anti-Ramsey problem of Burr, Erdős,
Graham, and Sós for $P_4$* (`arXiv:2607.05896v1`).

Given an `n`-vertex simple graph `G` whose complement `H = Gᶜ` satisfies `|E(H)| ≤ n ^ (3 / 2)`,
let `U = denseCoreVerts G` and `F = denseCoreGraph G`. For any family `M : Fin q → Set (Sym2 U)` of
induced matchings of `F`, double-counting the triple set
`𝒯 = {(v, i, e) | e ∈ M_i, v ∈ V(M_i), v ∉ e}` yields:
- exact matching-side count `|𝒯| = ∑ i, 2 |M_i| (|M_i| - 1)`,
- vertex-fiber upper bound `(d_{\overline{F}}(v)).choose 2` when the `M_i` are pairwise disjoint
  (`\label{c3}`, Claim 4),
- complement-degree bounds `d_{\overline{F}}(v) ≤ 8 √n`,
  `∑_{v ∈ U} d_{\overline{F}}(v) ≤ 2 n ^ (3 / 2)`, and
  `∑_{v ∈ U} (d_{\overline{F}}(v)).choose 2 ≤ 8 n ^ 2`,
- second-moment bounds `∑ i, |M_i| (|M_i| - 1) ≤ 4 n ^ 2` and
  `∑ i, |M_i| ^ 2 < 9 n ^ 2 / 2`, and
- Cauchy–Schwarz lower bound `n ^ 2 / 72 < q` for any partition of `E(F)` into `q` induced matchings
  when `1089 ≤ n` (`\label{lem:dense-core}` part (ii)).

## Main declarations

- **Double-counting triple set and fiber bound**:
  `Papers.arxiv_2607_05896.denseCoreTriples`, `Papers.arxiv_2607_05896.denseCoreTriples_def`,
  `Papers.arxiv_2607_05896.mem_denseCoreTriples_iff`,
  `Papers.arxiv_2607_05896.ncard_denseCoreTriples_eq`,
  `Papers.arxiv_2607_05896.ncard_denseCoreTriples_fiber_le`,
  `Papers.arxiv_2607_05896.sum_two_mul_ncard_mul_sub_one_le_sum_choose_two`.
- **Complement-degree and second-moment bounds**:
  `Papers.arxiv_2607_05896.ncard_neighborSet_compl_denseCoreGraph_le`,
  `Papers.arxiv_2607_05896.sum_ncard_neighborSet_compl_denseCoreGraph_le`,
  `Papers.arxiv_2607_05896.sum_choose_two_compl_denseCoreGraph_le`,
  `Papers.arxiv_2607_05896.sum_ncard_mul_sub_one_le`,
  `Papers.arxiv_2607_05896.sum_sq_ncard_lt`.
- **Induced-matching partition lower bound (`\label{lem:dense-core}` part (ii))**:
  `Papers.arxiv_2607_05896.sq_div_72_lt_of_isInducedMatching_partition`,
  `Papers.arxiv_2607_05896.sq_div_72_lt_card_parts_of_finpartition_isInducedMatching`.

## Source correspondence

Corresponds to `p4_quadratic_lower_bound.tex` (`arXiv:2607.05896v1`),
Section 2 (lines 307–418):
- `\label{eq:T-lower}` and `\label{c3}` (lines 318–351):
  `Papers.arxiv_2607_05896.denseCoreTriples`,
  `Papers.arxiv_2607_05896.ncard_denseCoreTriples_eq`,
  `Papers.arxiv_2607_05896.ncard_denseCoreTriples_fiber_le`.
- `\label{eq:key-count}`,
  `\label{eq:square-sum}` (lines 354–404):
  `Papers.arxiv_2607_05896.sum_two_mul_ncard_mul_sub_one_le_sum_choose_two`,
  `Papers.arxiv_2607_05896.ncard_neighborSet_compl_denseCoreGraph_le`,
  `Papers.arxiv_2607_05896.sum_ncard_neighborSet_compl_denseCoreGraph_le`,
  `Papers.arxiv_2607_05896.sum_choose_two_compl_denseCoreGraph_le`,
  `Papers.arxiv_2607_05896.sum_ncard_mul_sub_one_le`,
  `Papers.arxiv_2607_05896.sum_sq_ncard_lt`.
- `\label{lem:dense-core}` part (ii) (lines 227, 407–418):
  `Papers.arxiv_2607_05896.sq_div_72_lt_of_isInducedMatching_partition`,
  `Papers.arxiv_2607_05896.sq_div_72_lt_card_parts_of_finpartition_isInducedMatching`.

## Formalization Notes

None in Section 2; see `README.md#formalization-notes` for the Section 1 induced-matching note.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2607_05896

/-! ### 1. Double-Counting Triple Set, Fiber Bound, and Second-Moment Estimates -/

section DoubleCounting

private lemma rpow_three_div_two_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [(by norm_num : ((3 : ℝ) / 2) = 1 + 1 / 2), Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma cast_choose_two (d : ℕ) : (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  rcases d with _ | k
  · simp
  · have h2 : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    have h2r : (2 : ℝ) * ((k + 1).choose 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast h2
    push_cast at h2r ⊢
    linarith

private lemma cast_two_mul_mul_sub_one (d : ℕ) :
    ((2 * d * (d - 1) : ℕ) : ℝ) = 2 * (d : ℝ) * ((d : ℝ) - 1) := by
  rcases d with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    ring

private lemma sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet {W : Type*} [Fintype W]
    (H : SimpleGraph W) :
    ∑ w : W, (H.neighborSet w).ncard = 2 * H.edgeSet.ncard := by
  classical
  have hdeg : ∀ w : W, (H.neighborSet w).ncard = H.degree w := fun w ↦ H.ncard_neighborSet w
  have hedge : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  simp_rw [hdeg, hedge]
  exact H.sum_degrees_eq_twice_card_edges

private lemma ncard_edgeSet_induce_le {V : Type*} [Finite V] (H : SimpleGraph V) (s : Set V) :
    (H.induce s).edgeSet.ncard ≤ H.edgeSet.ncard := by
  refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_
    (Sym2.map.injective Subtype.coe_injective).injOn
  intro e he
  induction e using Sym2.ind with
  | _ u v => exact he

/-- Given a family `M : Fin q → Set (Sym2 (denseCoreVerts G))` of edge sets in the dense core,
`denseCoreTriples G M` is the set of triples `(v, i, e)` where `e ∈ M i`, `v` belongs to some edge
`f ∈ M i`, and `v ∉ e`. -/
def denseCoreTriples {V : Type*} [Fintype V] (G : SimpleGraph V) {q : ℕ}
    (M : Fin q → Set (Sym2 (denseCoreVerts G))) :
    Set (denseCoreVerts G × Fin q × Sym2 (denseCoreVerts G)) :=
  {t | t.2.2 ∈ M t.2.1 ∧ (∃ f ∈ M t.2.1, t.1 ∈ f) ∧ t.1 ∉ t.2.2}

lemma denseCoreTriples_def {V : Type*} [Fintype V] (G : SimpleGraph V) {q : ℕ}
    (M : Fin q → Set (Sym2 (denseCoreVerts G))) :
    denseCoreTriples G M =
      {t | t.2.2 ∈ M t.2.1 ∧ (∃ f ∈ M t.2.1, t.1 ∈ f) ∧ t.1 ∉ t.2.2} := by
  rfl

@[simp, grind =]
theorem mem_denseCoreTriples_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    {M : Fin q → Set (Sym2 (denseCoreVerts G))}
    {t : denseCoreVerts G × Fin q × Sym2 (denseCoreVerts G)} :
    t ∈ denseCoreTriples G M ↔
      t.2.2 ∈ M t.2.1 ∧ (∃ f ∈ M t.2.1, t.1 ∈ f) ∧ t.1 ∉ t.2.2 := by
  rfl

/-- Equation `\label{eq:T-lower}`: if each `M i` is an induced matching of `denseCoreGraph G`, then
`denseCoreTriples G M` has exact cardinality `∑ i : Fin q, 2 * (M i).ncard * ((M i).ncard - 1)`. -/
theorem ncard_denseCoreTriples_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    {M : Fin q → Set (Sym2 (denseCoreVerts G))}
    (hM : ∀ i, (denseCoreGraph G).IsInducedMatching (M i)) :
    (denseCoreTriples G M).ncard = ∑ i : Fin q, 2 * (M i).ncard * ((M i).ncard - 1) := by
  classical
  rw [Set.ncard_eq_toFinset_card',
    Finset.card_eq_sum_card_fiberwise (f := fun t ↦ t.2.1) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let S : Finset (denseCoreVerts G) := (matchingSupport (M i)).toFinset
  let E : Finset (Sym2 (denseCoreVerts G)) := (M i).toFinset
  have hbij : #{t ∈ (denseCoreTriples G M).toFinset | t.2.1 = i} =
      #(S.sigma fun v ↦ {e ∈ E | v ∉ e}) := by
    refine Finset.card_bij (fun t _ ↦ ⟨t.1, t.2.2⟩) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Set.mem_toFinset, mem_denseCoreTriples_iff] at ht
      obtain ⟨⟨he, hcov, hvne⟩, rfl⟩ := ht
      simp only [Finset.mem_sigma, S, E, Set.mem_toFinset, mem_matchingSupport_iff,
        Finset.mem_filter]
      exact ⟨hcov, he, hvne⟩
    · rintro ⟨v₁, j₁, e₁⟩ ht₁ ⟨v₂, j₂, e₂⟩ ht₂ heq
      simp only [Finset.mem_filter] at ht₁ ht₂
      rw [Sigma.mk.inj_iff] at heq
      obtain ⟨rfl, heq_e⟩ := heq
      obtain rfl : e₁ = e₂ := eq_of_heq heq_e
      rw [ht₁.2, ht₂.2]
    · rintro ⟨v, e⟩ hve
      simp only [Finset.mem_sigma, S, E, Set.mem_toFinset, mem_matchingSupport_iff,
        Finset.mem_filter] at hve
      refine ⟨(v, i, e), ?_, rfl⟩
      simp only [Finset.mem_filter, Set.mem_toFinset, mem_denseCoreTriples_iff]
      exact ⟨⟨hve.2.1, hve.1, hve.2.2⟩, trivial⟩
  rw [hbij, Finset.card_sigma]
  have hinner : ∀ v ∈ S, #{e ∈ E | v ∉ e} = (M i).ncard - 1 := by
    intro v hv
    obtain ⟨f, hf, hvf⟩ := mem_matchingSupport_iff.mp (Set.mem_toFinset.mp hv)
    have hfeq : {e ∈ E | v ∉ e} = E.erase f := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_erase, E, Set.mem_toFinset]
      refine ⟨fun ⟨he, hvne⟩ ↦ ⟨fun h ↦ hvne (h ▸ hvf), he⟩, fun ⟨hne, he⟩ ↦ ⟨he, ?_⟩⟩
      exact (hM i).not_mem_of_ne hf he hne.symm hvf
    rw [hfeq, Finset.card_erase_of_mem (Set.mem_toFinset.mpr hf), ← Set.ncard_eq_toFinset_card']
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hS : #S = 2 * (M i).ncard := by
    rw [← Set.ncard_eq_toFinset_card']
    exact (hM i).ncard_matchingSupport_eq_two_mul (Set.toFinite (M i))
  rw [hS]

/-- Claim 4: for pairwise disjoint induced matchings `M i` of `denseCoreGraph G` and
any vertex `v : denseCoreVerts G`, the fiber of `denseCoreTriples G M` over `v` has cardinality at
most `(d_{\overline{F}}(v)).choose 2`. -/
theorem ncard_denseCoreTriples_fiber_le {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    {M : Fin q → Set (Sym2 (denseCoreVerts G))}
    (hM : ∀ i, (denseCoreGraph G).IsInducedMatching (M i))
    (hdisj : Pairwise (Function.onFun Disjoint M)) (v : denseCoreVerts G) :
    {p : Fin q × Sym2 (denseCoreVerts G) | (v, p.1, p.2) ∈ denseCoreTriples G M}.ncard ≤
      (((denseCoreGraph G)ᶜ.neighborSet v).ncard).choose 2 := by
  classical
  let N : Finset (denseCoreVerts G) := ((denseCoreGraph G)ᶜ.neighborSet v).toFinset
  have htarget : ((N.powersetCard 2 : Finset (Finset (denseCoreVerts G))) :
      Set (Finset (denseCoreVerts G))).ncard =
      (((denseCoreGraph G)ᶜ.neighborSet v).ncard).choose 2 := by
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card']
  rw [← htarget]
  refine Set.ncard_le_ncard_of_injOn (fun p ↦ p.2.toFinset) ?_ ?_
  · rintro ⟨i, e⟩ hp
    simp only [Set.mem_ofPred_eq, mem_denseCoreTriples_iff] at hp
    obtain ⟨he, ⟨f, hf, hvf⟩, hvne⟩ := hp
    have heF : e ∈ (denseCoreGraph G).edgeSet := (hM i).subset_edgeSet he
    have hf_ne_e : f ≠ e := fun h ↦ hvne (h ▸ hvf)
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, Sym2.card_toFinset_of_not_isDiag e
      ((denseCoreGraph G).not_isDiag_of_mem_edgeSet heF)⟩
    intro u hu
    have hue : u ∈ e := Sym2.mem_toFinset.mp hu
    rw [Set.mem_toFinset, mem_neighborSet, compl_adj]
    exact ⟨fun hvu ↦ hvne (hvu ▸ hue), (hM i).not_adj hf he hf_ne_e hvf hue⟩
  · rintro ⟨i₁, e₁⟩ hp₁ ⟨i₂, e₂⟩ hp₂ hfin_eq
    dsimp only at hfin_eq
    simp only [Set.mem_ofPred_eq, mem_denseCoreTriples_iff] at hp₁ hp₂
    have he₁F : e₁ ∈ (denseCoreGraph G).edgeSet := (hM i₁).subset_edgeSet hp₁.1
    have he_eq : e₁ = e₂ := by
      induction e₁ using Sym2.ind with
      | _ x y =>
        have hxy : (denseCoreGraph G).Adj x y := he₁F
        have hx_mem : x ∈ s(x, y).toFinset := Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)
        have hy_mem : y ∈ s(x, y).toFinset := Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x y)
        rw [hfin_eq] at hx_mem hy_mem
        exact ((Sym2.mem_and_mem_iff hxy.ne).mp
          ⟨Sym2.mem_toFinset.mp hx_mem, Sym2.mem_toFinset.mp hy_mem⟩).symm
    subst he_eq
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hp₁.1 hp₂.1
    subst hi_eq
    rfl

/-- Inequality `\label{eq:key-count}`: summing the fiber upper bound over `v : denseCoreVerts G`
yields `∑ i, 2 |M_i| (|M_i| - 1) ≤ ∑_{v ∈ U} (d_{\overline{F}}(v)).choose 2`. -/
theorem sum_two_mul_ncard_mul_sub_one_le_sum_choose_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {q : ℕ} {M : Fin q → Set (Sym2 (denseCoreVerts G))}
    (hM : ∀ i, (denseCoreGraph G).IsInducedMatching (M i))
    (hdisj : Pairwise (Function.onFun Disjoint M)) :
    ∑ i : Fin q, 2 * (M i).ncard * ((M i).ncard - 1) ≤
      ∑ v : denseCoreVerts G, (((denseCoreGraph G)ᶜ.neighborSet v).ncard).choose 2 := by
  classical
  rw [← ncard_denseCoreTriples_eq hM, Set.ncard_eq_toFinset_card',
    Finset.card_eq_sum_card_fiberwise (f := fun t ↦ t.1) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hfib : #{t ∈ (denseCoreTriples G M).toFinset | t.1 = v} =
      {p : Fin q × Sym2 (denseCoreVerts G) | (v, p.1, p.2) ∈ denseCoreTriples G M}.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun t _ ↦ t.2) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Set.mem_toFinset] at ht
      rw [Set.mem_toFinset, Set.mem_ofPred_eq, ← ht.2]
      exact ht.1
    · rintro ⟨v₁, p₁⟩ ht₁ ⟨v₂, p₂⟩ ht₂ heq
      simp only [Finset.mem_filter] at ht₁ ht₂
      exact Prod.ext (ht₁.2.trans ht₂.2.symm) heq
    · intro p hp
      rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hp
      refine ⟨(v, p), ?_, rfl⟩
      simp only [Finset.mem_filter, Set.mem_toFinset]
      exact ⟨hp, trivial⟩
  rw [hfib]
  exact ncard_denseCoreTriples_fiber_le hM hdisj v

/-- Inequality `\label{eq0}`: every vertex `v : denseCoreVerts G` has complement degree at most
`8 √n` inside `denseCoreGraph G`. -/
theorem ncard_neighborSet_compl_denseCoreGraph_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : denseCoreVerts G) :
    (((denseCoreGraph G)ᶜ.neighborSet v).ncard : ℝ) ≤ 8 * Real.sqrt (Fintype.card V : ℝ) := by
  have hle : ((denseCoreGraph G)ᶜ.neighborSet v).ncard ≤ (Gᶜ.neighborSet v.1).ncard := by
    rw [compl_denseCoreGraph_eq_induce_compl]
    refine Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.coe_injective.injOn
    intro w hw
    exact hw
  exact (Nat.cast_le.mpr hle).trans (mem_denseCoreVerts_iff.mp v.2)

/-- Inequality `\label{eq00}`: if `|E(Gᶜ)| ≤ n ^ (3 / 2)`, then the sum of complement degrees across
`denseCoreVerts G` inside `denseCoreGraph G` is at most `2 n ^ (3 / 2)`. -/
theorem sum_ncard_neighborSet_compl_denseCoreGraph_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) :
    (∑ v : denseCoreVerts G, (((denseCoreGraph G)ᶜ.neighborSet v).ncard : ℝ)) ≤
      2 * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) := by
  have hhand : (∑ v : denseCoreVerts G, (((denseCoreGraph G)ᶜ.neighborSet v).ncard : ℝ)) =
      2 * ((denseCoreGraph G)ᶜ.edgeSet.ncard : ℝ) := by
    exact_mod_cast sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet (denseCoreGraph G)ᶜ
  have hle : (denseCoreGraph G)ᶜ.edgeSet.ncard ≤ Gᶜ.edgeSet.ncard := by
    rw [compl_denseCoreGraph_eq_induce_compl]
    exact ncard_edgeSet_induce_le Gᶜ (denseCoreVerts G)
  have hle_r : (((denseCoreGraph G)ᶜ.edgeSet.ncard : ℝ)) ≤ (Gᶜ.edgeSet.ncard : ℝ) := by
    exact_mod_cast hle
  linarith

/-- Inequality `\label{eq5}`: if `|E(Gᶜ)| ≤ n ^ (3 / 2)`, then the sum of
`(d_{\overline{F}}(v)).choose 2` over `v : denseCoreVerts G` is at most `8 n ^ 2`. -/
theorem sum_choose_two_compl_denseCoreGraph_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) :
    (∑ v : denseCoreVerts G, ((((denseCoreGraph G)ᶜ.neighborSet v).ncard).choose 2 : ℝ)) ≤
      8 * (Fintype.card V : ℝ) ^ 2 := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hterm : ∀ v : denseCoreVerts G,
      ((((denseCoreGraph G)ᶜ.neighborSet v).ncard).choose 2 : ℝ) ≤
        4 * Real.sqrt n * (((denseCoreGraph G)ᶜ.neighborSet v).ncard : ℝ) := by
    intro v
    set d : ℕ := ((denseCoreGraph G)ᶜ.neighborSet v).ncard
    rw [cast_choose_two]
    rcases eq_or_ne d 0 with hd | hd
    · simp [hd]
    · have hd_le : (d : ℝ) ≤ 8 * Real.sqrt n := ncard_neighborSet_compl_denseCoreGraph_le G v
      have hd_pos : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
  have hsum1 : (∑ v : denseCoreVerts G,
      ((((denseCoreGraph G)ᶜ.neighborSet v).ncard).choose 2 : ℝ)) ≤
      ∑ v : denseCoreVerts G,
        (4 * Real.sqrt n * (((denseCoreGraph G)ᶜ.neighborSet v).ncard : ℝ)) :=
    Finset.sum_le_sum fun v _ ↦ hterm v
  rw [← Finset.mul_sum] at hsum1
  have hsum2 := sum_ncard_neighborSet_compl_denseCoreGraph_le hH
  have hsqrt_nonneg : 0 ≤ 4 * Real.sqrt n := by positivity
  have hmul : 4 * Real.sqrt n *
      (∑ v : denseCoreVerts G, (((denseCoreGraph G)ᶜ.neighborSet v).ncard : ℝ)) ≤
      4 * Real.sqrt n * (2 * n ^ ((3 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left hsum2 hsqrt_nonneg
  have hrhs : 4 * Real.sqrt n * (2 * n ^ ((3 : ℝ) / 2)) = 8 * n ^ 2 := by
    rw [rpow_three_div_two_eq_mul_sqrt (by positivity)]
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
    nlinarith
  linarith

/-- Inequality `\label{eq:ki-ki-1}`: for pairwise disjoint induced matchings `M i` in
`denseCoreGraph G` under `|E(Gᶜ)| ≤ n ^ (3 / 2)`, one has `∑ i, |M_i| (|M_i| - 1) ≤ 4 n ^ 2`. -/
theorem sum_ncard_mul_sub_one_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) {q : ℕ}
    {M : Fin q → Set (Sym2 (denseCoreVerts G))}
    (hM : ∀ i, (denseCoreGraph G).IsInducedMatching (M i))
    (hdisj : Pairwise (Function.onFun Disjoint M)) :
    (∑ i : Fin q, ((M i).ncard : ℝ) * (((M i).ncard : ℝ) - 1)) ≤
      4 * (Fintype.card V : ℝ) ^ 2 := by
  have hkey : ((∑ i : Fin q, 2 * (M i).ncard * ((M i).ncard - 1) : ℕ) : ℝ) ≤
      ((∑ v : denseCoreVerts G,
        (((denseCoreGraph G)ᶜ.neighborSet v).ncard).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast sum_two_mul_ncard_mul_sub_one_le_sum_choose_two hM hdisj
  simp only [Nat.cast_sum] at hkey
  have hcast : (∑ i : Fin q, ((2 * (M i).ncard * ((M i).ncard - 1) : ℕ) : ℝ)) =
      2 * ∑ i : Fin q, ((M i).ncard : ℝ) * (((M i).ncard : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cast_two_mul_mul_sub_one]
    ring
  have h5 := sum_choose_two_compl_denseCoreGraph_le hH
  linarith

private lemma sum_ncard_eq_ncard_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    {M : Fin q → Set (Sym2 (denseCoreVerts G))} (hdisj : Pairwise (Function.onFun Disjoint M))
    (hcov : (⋃ i, M i) = (denseCoreGraph G).edgeSet) :
    ∑ i : Fin q, (M i).ncard = (denseCoreGraph G).edgeSet.ncard := by
  classical
  have hpdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
      fun i ↦ (M i).toFinset := by
    intro i _ j _ hne
    exact Set.disjoint_toFinset.mpr (hdisj hne)
  have hbiu : Finset.univ.biUnion (fun i ↦ (M i).toFinset) =
      (denseCoreGraph G).edgeSet.toFinset := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset, ← hcov,
      Set.mem_iUnion]
  rw [Set.ncard_eq_toFinset_card' (denseCoreGraph G).edgeSet, ← hbiu, Finset.card_biUnion hpdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Set.ncard_eq_toFinset_card' (M i)

/-- Inequality `\label{eq:square-sum}`: if `1 ≤ Fintype.card V`, `|E(Gᶜ)| ≤ n ^ (3 / 2)`, and `M`
partitions `(denseCoreGraph G).edgeSet` into induced matchings, then
`∑ i, |M_i| ^ 2 < 9 n ^ 2 / 2`. -/
theorem sum_sq_ncard_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 1 ≤ Fintype.card V)
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2))
    {q : ℕ} {M : Fin q → Set (Sym2 (denseCoreVerts G))}
    (hM : ∀ i, (denseCoreGraph G).IsInducedMatching (M i))
    (hdisj : Pairwise (Function.onFun Disjoint M))
    (hcov : (⋃ i, M i) = (denseCoreGraph G).edgeSet) :
    (∑ i : Fin q, ((M i).ncard : ℝ) ^ 2) < 9 * (Fintype.card V : ℝ) ^ 2 / 2 := by
  classical
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ)
  have hsplit : (∑ i : Fin q, ((M i).ncard : ℝ) ^ 2) =
      (∑ i : Fin q, ((M i).ncard : ℝ)) +
        ∑ i : Fin q, ((M i).ncard : ℝ) * (((M i).ncard : ℝ) - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum_m : (∑ i : Fin q, ((M i).ncard : ℝ)) = ((denseCoreGraph G).edgeSet.ncard : ℝ) := by
    exact_mod_cast sum_ncard_eq_ncard_edgeSet hdisj hcov
  have hm_le_G : (denseCoreGraph G).edgeSet.ncard ≤ G.edgeSet.ncard := by
    refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_
      (Sym2.map.injective Subtype.coe_injective).injOn
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact denseCoreGraph_adj.mp he
  have hm_le : (denseCoreGraph G).edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
    refine hm_le_G.trans ?_
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    exact G.card_edgeFinset_le_card_choose_two
  have hm_lt : ((denseCoreGraph G).edgeSet.ncard : ℝ) < n ^ 2 / 2 := by
    have hm_le_r : ((denseCoreGraph G).edgeSet.ncard : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
      exact_mod_cast hm_le
    rw [cast_choose_two] at hm_le_r
    linarith
  have hki := sum_ncard_mul_sub_one_le hH hM hdisj
  linarith

end DoubleCounting

/-! ### 2. Induced-Matching Partition Lower Bound (`\label{lem:dense-core}` part (ii)) -/

section PartitionLowerBound

/-- Lemma 1(ii): if `1089 ≤ Fintype.card V`, `|E(Gᶜ)| ≤ n ^ (3 / 2)`,
and `M : Fin q → Set (Sym2 (denseCoreVerts G))` partitions `(denseCoreGraph G).edgeSet` into induced
matchings, then `n ^ 2 / 72 < q`. -/
theorem sq_div_72_lt_of_isInducedMatching_partition {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 1089 ≤ Fintype.card V)
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2))
    {q : ℕ} {M : Fin q → Set (Sym2 (denseCoreVerts G))}
    (hM : ∀ i, (denseCoreGraph G).IsInducedMatching (M i))
    (hdisj : Pairwise (Function.onFun Disjoint M))
    (hcov : (⋃ i, M i) = (denseCoreGraph G).edgeSet) :
    (Fintype.card V : ℝ) ^ 2 / 72 < (q : ℝ) := by
  have hn_r : (1089 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hsum_m :
      (∑ i : Fin q, ((M i).ncard : ℝ)) = ((denseCoreGraph G).edgeSet.ncard : ℝ) := by
    exact_mod_cast sum_ncard_eq_ncard_edgeSet hdisj hcov
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := ((denseCoreGraph G).edgeSet.ncard : ℝ)
  have hn_pos : 0 < n := by linarith
  have hm_gt : n ^ 2 / 4 < m := sq_div_four_lt_ncard_edgeSet_denseCoreGraph hn hH
  have hm_sq : n ^ 4 / 16 < m ^ 2 := by
    have hn2_pos : 0 < n ^ 2 := sq_pos_of_pos hn_pos
    nlinarith
  have hcs : m ^ 2 ≤ (q : ℝ) * ∑ i : Fin q, ((M i).ncard : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q)))
      (f := fun i : Fin q ↦ ((M i).ncard : ℝ))
    simpa [hsum_m] using h
  have hq_pos : 0 < (q : ℝ) := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [Nat.cast_zero, zero_mul] at hcs
      have hn4_pos : 0 < n ^ 4 := by positivity
      linarith
    · exact_mod_cast hq
  have hsq_lt := sum_sq_ncard_lt (by omega) hH hM hdisj hcov
  have hmul_lt : (q : ℝ) * (∑ i : Fin q, ((M i).ncard : ℝ) ^ 2) <
      (q : ℝ) * (9 * n ^ 2 / 2) :=
    mul_lt_mul_of_pos_left hsq_lt hq_pos
  have hn2_pos : 0 < n ^ 2 := sq_pos_of_pos hn_pos
  have hscaled : n ^ 2 * (n ^ 2 / 72) < n ^ 2 * (q : ℝ) := by linarith
  exact (mul_lt_mul_iff_right₀ hn2_pos).mp hscaled

/-- `Finpartition` formulation of Lemma 1(ii): if
`1089 ≤ Fintype.card V`, `|E(Gᶜ)| ≤ n ^ (3 / 2)`, and every part of a `Finpartition` `P` of
`(denseCoreGraph G).edgeFinset` is an induced matching of `denseCoreGraph G`, then
`n ^ 2 / 72 < P.parts.card`. -/
theorem sq_div_72_lt_card_parts_of_finpartition_isInducedMatching {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 1089 ≤ Fintype.card V)
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2))
    {P : Finpartition (denseCoreGraph G).edgeFinset}
    (hP : ∀ p ∈ P.parts,
      (denseCoreGraph G).IsInducedMatching (p : Set (Sym2 (denseCoreVerts G)))) :
    (Fintype.card V : ℝ) ^ 2 / 72 < (P.parts.card : ℝ) := by
  let e : Fin P.parts.card ≃ P.parts := P.parts.equivFin.symm
  let M : Fin P.parts.card → Set (Sym2 (denseCoreVerts G)) := fun i ↦ ((e i).1 : Set _)
  have hM : ∀ i, (denseCoreGraph G).IsInducedMatching (M i) :=
    fun i ↦ hP (e i).1 (e i).2
  have hdisj : Pairwise (Function.onFun Disjoint M) := by
    intro i j hne
    have hne_val : (e i).1 ≠ (e j).1 := fun h ↦ hne (e.injective (Subtype.ext h))
    exact Finset.disjoint_coe.mpr (P.disjoint (e i).2 (e j).2 hne_val)
  have hcov : (⋃ i, M i) = (denseCoreGraph G).edgeSet := by
    ext x
    simp only [Set.mem_iUnion, M, Finset.mem_coe, ← (denseCoreGraph G).mem_edgeFinset,
      ← P.biUnion_parts, Finset.mem_biUnion, id_eq]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨(e i).1, (e i).2, hx⟩,
      fun ⟨p, hp, hx⟩ ↦ ⟨e.symm ⟨p, hp⟩, by simpa using hx⟩⟩
  exact sq_div_72_lt_of_isInducedMatching_partition hn hH hM hdisj hcov

end PartitionLowerBound

end Papers.arxiv_2607_05896
