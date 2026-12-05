module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury Person, "Another proof that the two
   color bipartite Ramsey number is $O(2^t)$", arXiv:2609.40288,
   https://arxiv.org/abs/2609.40288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40288.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Auxiliary Lemmas: Common-Neighbor Averaging, Moment Bounds, and Counting Helpers

This module formalizes Section 2 and the auxiliary combinatorial counting estimates used in
Section 4 of Yury Person, *Another proof that the two color bipartite Ramsey number is $O(2^t)$*
(`arXiv:2609.40288`), under standard Lean axioms:

1. **Common-neighbor averaging (Lemma 2.1, )**: double counting of common
   neighborhoods (`sum_card_commonNeighborsLeft_eq_sum_choose_degree` and its swapped form),
   factorial–binomial inequalities (`posPart_sub_add_one_pow_le_factorial_mul_choose`,
   `factorial_mul_choose_le_pow`), Jensen lower bounds on average and maximum common neighborhood
   sizes (`commonNeighborsLeft_avg_ge`, `exists_card_commonNeighborsLeft_ge`, and class-swapped
   counterparts), the forbidden-biclique star-counting bound
   (`sum_choose_degree_inr_le_of_not_hasBiclique`, `sum_choose_degree_inl_le_of_not_hasBiclique`),
   and the rectangular Kővári–Sós–Turán bound
   (`card_edgeFinset_le_kst_rect`, `\eqref{eq:kst-rect}`).
2. **Lower-tail moment estimate (Lemma 2.2, )**: the general probability-space
   lower-tail inequality (`integral_posPart_one_sub_le`), its finite uniform average specialization
   (`avg_posPart_one_sub_le`), the scaled degree variable (`scaledDegreeVar`, `\eqref{eq:X}`), and
   its $r$-th moment bound (`avg_scaledDegreeVar_pow_le`, `\eqref{eq:exact-moment}`).
3. **Section 4 counting helpers**: binomial ratio inequality (`choose_div_choose_le_div_pow`),
   existence of an $a$-set with many high-degree common neighbors
   (`exists_high_commonNeighborsRight_card_ge`, `\eqref{eq:H}`), and preservation of edge density
   after deleting below-average vertices (`bipartiteEdgeDensity_le_inducedBipartite_filter_right`).
-/

public section

namespace Papers.arxiv_2609_40288

open Finset SimpleGraph MeasureTheory

/-! ### 1. Lemma 2.1: Common-Neighbor Averaging and Forbidden Bicliques -/

section CommonNeighborAveraging

variable {V₁ V₂ : Type*}

private lemma commonNeighborsLeft_swapBipartite [Fintype V₁]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] (U : Finset V₂) :
    commonNeighborsLeft (swapBipartite G) U = commonNeighborsRight G U := by
  ext x
  simp [mem_commonNeighborsLeft, mem_commonNeighborsRight]

private lemma degree_swapBipartite_inr [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] (x : V₁) :
    (swapBipartite G).degree (Sum.inr x) = G.degree (Sum.inl x) := by
  let iso : swapBipartite G ≃g G :=
    { toEquiv := Equiv.sumComm V₂ V₁,
      map_rel_iff' := by rw [swapBipartite_def]; exact Iff.rfl }
  exact (iso.degree_eq (Sum.inr x)).symm

private lemma card_filter_adj_left_eq_degree [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (y : V₂) :
    #(Finset.univ.filter fun x : V₁ ↦ G.Adj (Sum.inl x) (Sum.inr y)) =
      G.degree (Sum.inr y) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ Sum.inl x) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [SimpleGraph.mem_neighborFinset]
    exact hx.2.symm
  · intro x₁ _ x₂ _ h
    exact Sum.inl.inj h
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    have hadj := hG hv
    cases v with
    | inl x =>
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hv.symm⟩, rfl⟩
    | inr y' =>
      simp [completeBipartiteGraph_adj] at hadj

private lemma card_filter_adj_right_eq_degree [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (x : V₁) :
    #(Finset.univ.filter fun y : V₂ ↦ G.Adj (Sum.inl x) (Sum.inr y)) =
      G.degree (Sum.inl x) := by
  have h := card_filter_adj_left_eq_degree (swapBipartite_le_completeBipartiteGraph hG) x
  rw [degree_swapBipartite_inr] at h
  simpa [swapBipartite_adj_inl_inr] using h

private lemma degree_inl_le_card [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (x : V₁) :
    G.degree (Sum.inl x) ≤ Fintype.card V₂ := by
  rw [← card_filter_adj_right_eq_degree hG x]
  exact Finset.card_filter_le _ _

private lemma degree_inr_le_card [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (y : V₂) :
    G.degree (Sum.inr y) ≤ Fintype.card V₁ := by
  rw [← card_filter_adj_left_eq_degree hG y]
  exact Finset.card_filter_le _ _

private lemma sum_card_commonNeighborsLeft_inter_eq_sum_choose_degree [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (S : Finset V₂) (a : ℕ) :
    ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a,
        #(S.filter fun y : V₂ ↦ ∀ x ∈ U, G.Adj (Sum.inl x) (Sum.inr y)) =
      ∑ y ∈ S, (G.degree (Sum.inr y)).choose a := by
  calc
    ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a,
        #(S.filter fun y : V₂ ↦ ∀ x ∈ U, G.Adj (Sum.inl x) (Sum.inr y))
      = ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a,
          ∑ y ∈ S, if ∀ x ∈ U, G.Adj (Sum.inl x) (Sum.inr y) then 1 else 0 := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [Finset.card_filter]
    _ = ∑ y ∈ S, ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a,
          if ∀ x ∈ U, G.Adj (Sum.inl x) (Sum.inr y) then 1 else 0 := Finset.sum_comm
    _ = ∑ y ∈ S, (G.degree (Sum.inr y)).choose a := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.card_filter, ← card_filter_adj_left_eq_degree hG y,
          ← Finset.card_powersetCard]
        congr 1
        ext U
        simp [Finset.mem_powersetCard, Finset.subset_iff, and_comm]

/-- Double-counting identity for common neighborhoods in $V_2$ of $a$-element subsets of $V_1$
(Lemma 2.1, , L145–148):
$\sum_{U \subseteq V_1, |U| = a} |N(U)| = \sum_{y \in V_2} \binom{\deg(y)}{a}$. -/
theorem sum_card_commonNeighborsLeft_eq_sum_choose_degree [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (a : ℕ) :
    ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a, #(commonNeighborsLeft G U) =
      ∑ y : V₂, (G.degree (Sum.inr y)).choose a := by
  simpa [commonNeighborsLeft_def] using
    sum_card_commonNeighborsLeft_inter_eq_sum_choose_degree hG Finset.univ a

/-- Swapped double-counting identity for common neighborhoods in $V_1$ of $a$-element subsets of
$V_2$ (Lemma 2.1, , L141):
$\sum_{U \subseteq V_2, |U| = a} |N(U)| = \sum_{x \in V_1} \binom{\deg(x)}{a}$. -/
theorem sum_card_commonNeighborsRight_eq_sum_choose_degree [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (a : ℕ) :
    ∑ U ∈ (Finset.univ : Finset V₂).powersetCard a, #(commonNeighborsRight G U) =
      ∑ x : V₁, (G.degree (Sum.inl x)).choose a := by
  have h := sum_card_commonNeighborsLeft_eq_sum_choose_degree
    (swapBipartite_le_completeBipartiteGraph hG) a
  simpa [commonNeighborsLeft_swapBipartite, degree_swapBipartite_inr] using h

/-- Factorial lower bound $(z - a + 1)_+^a \le a! \binom{z}{a}$ for all nonnegative integers $z, a$
(Lemma 2.1 proof, L151). -/
theorem posPart_sub_add_one_pow_le_factorial_mul_choose (z a : ℕ) :
    posPart ((z : ℝ) - (a : ℝ) + 1) ^ a ≤ (a.factorial : ℝ) * (z.choose a : ℝ) := by
  by_cases ha : a = 0
  · subst ha
    simp
  · by_cases hza : a ≤ z
    · have hnonneg : (0 : ℝ) ≤ (z : ℝ) - (a : ℝ) + 1 := by
        have hle : (a : ℝ) ≤ (z : ℝ) := Nat.cast_le.mpr hza
        linarith
      rw [posPart_eq_self hnonneg]
      have hcast : ((z - a + 1 : ℕ) : ℝ) = (z : ℝ) - (a : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hza, Nat.cast_one]
      rw [← hcast]
      have hnat : (z - a + 1) ^ a ≤ a.factorial * z.choose a := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        calc
          (z - a + 1) ^ a = ∏ _i ∈ Finset.range a, (z - a + 1) := by
            simp [Finset.prod_const]
          _ ≤ ∏ i ∈ Finset.range a, (z - i) := by
            refine Finset.prod_le_prod fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            omega
      exact_mod_cast hnat
    · have hle : (z : ℝ) - (a : ℝ) + 1 ≤ 0 := by
        have hlt : z + 1 ≤ a := by omega
        have hlt' : (z : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
        linarith
      rw [posPart_eq_zero hle, zero_pow ha]
      positivity

/-- Factorial upper bound $a! \binom{n}{a} \le n^a$ for all nonnegative integers $n, a$
(Lemma 2.1 proof, L153). -/
theorem factorial_mul_choose_le_pow (n a : ℕ) :
    (a.factorial : ℝ) * (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by
  have hnat : a.factorial * n.choose a ≤ n ^ a := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n a
  exact_mod_cast hnat

private lemma convexOn_posPart_pow (a : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ posPart x ^ a) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  have hpos : posPart (t₁ * x + t₂ * y) ≤ t₁ * posPart x + t₂ * posPart y := by
    rw [posPart_def]
    refine max_le ?_ ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_posPart x) ht₁)
        (mul_le_mul_of_nonneg_left (le_posPart y) ht₂)
    · exact add_nonneg (mul_nonneg ht₁ (posPart_nonneg x)) (mul_nonneg ht₂ (posPart_nonneg y))
  have hpow : posPart (t₁ * x + t₂ * y) ^ a ≤ (t₁ * posPart x + t₂ * posPart y) ^ a :=
    pow_le_pow_left₀ (posPart_nonneg _) hpos a
  have hconv := (convexOn_pow a).2 (Set.mem_Ici.mpr (posPart_nonneg x))
    (Set.mem_Ici.mpr (posPart_nonneg y)) ht₁ ht₂ ht
  exact hpow.trans hconv

/-- Common-neighbor averaging lower bound (Lemma 2.1, `\eqref{eq:average}`, L131–135):
$\frac{1}{\binom{n_1}{a}} \sum_{U \subseteq V_1, |U|=a} |N(U)| \ge n_2 (p - (a-1)/n_1)_+^a$. -/
theorem commonNeighborsLeft_avg_ge [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {a : ℕ}
    (ha1 : 1 ≤ a) (ha : a ≤ Fintype.card V₁) :
    (Fintype.card V₂ : ℝ) *
        posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ a ≤
      (∑ U ∈ (Finset.univ : Finset V₁).powersetCard a, (#(commonNeighborsLeft G U) : ℝ)) /
        ((Fintype.card V₁).choose a : ℝ) := by
  by_cases hn₂ : Fintype.card V₂ = 0
  · simp only [hn₂, Nat.cast_zero, zero_mul]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hn₁_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ha1.trans ha))
    have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn₂
    have hchoose_pos : (0 : ℝ) < ((Fintype.card V₁).choose a : ℝ) := by
      exact_mod_cast Nat.choose_pos ha
    have hfact_pos : (0 : ℝ) < (a.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos a
    have hw_sum : ∑ _y : V₂, (1 / (Fintype.card V₂ : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn₂_pos.ne']
    have hjensen := (convexOn_posPart_pow a).map_sum_le (t := Finset.univ)
      (w := fun _ : V₂ ↦ (1 / (Fintype.card V₂ : ℝ)))
      (p := fun y : V₂ ↦ (G.degree (Sum.inr y) : ℝ) - (a : ℝ) + 1)
      (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hjensen
    have havg : ∑ y : V₂, (1 / (Fintype.card V₂ : ℝ)) *
        ((G.degree (Sum.inr y) : ℝ) - (a : ℝ) + 1) =
        (Fintype.card V₁ : ℝ) *
          (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₁ : ℝ)) := by
      rw [← Finset.mul_sum]
      have hdeg_sum : ∑ y : V₂, (G.degree (Sum.inr y) : ℝ) = (#G.edgeFinset : ℝ) := by
        exact_mod_cast SimpleGraph.sum_degree_inr_eq_card_edgeFinset hG
      have hsplit : ∑ y : V₂, ((G.degree (Sum.inr y) : ℝ) - (a : ℝ) + 1) =
          (#G.edgeFinset : ℝ) - (Fintype.card V₂ : ℝ) * ((a : ℝ) - 1) := by
        have : ∑ y : V₂, ((G.degree (Sum.inr y) : ℝ) - (a : ℝ) + 1) =
            (∑ y : V₂, (G.degree (Sum.inr y) : ℝ)) - ∑ _y : V₂, ((a : ℝ) - 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
        rw [this, hdeg_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsplit, bipartiteEdgeDensity_def]
      field_simp [hn₁_pos.ne', hn₂_pos.ne']
    have hscale : posPart ((Fintype.card V₁ : ℝ) *
        (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₁ : ℝ))) =
        (Fintype.card V₁ : ℝ) *
          posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₁ : ℝ)) := by
      rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ hn₁_pos.le, mul_zero]
    rw [havg, hscale, mul_pow, ← Finset.mul_sum] at hjensen
    have hsum_le : ∑ y : V₂, posPart ((G.degree (Sum.inr y) : ℝ) - (a : ℝ) + 1) ^ a ≤
        (a.factorial : ℝ) *
          ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a, (#(commonNeighborsLeft G U) : ℝ) := by
      calc
        ∑ y : V₂, posPart ((G.degree (Sum.inr y) : ℝ) - (a : ℝ) + 1) ^ a
          ≤ ∑ y : V₂, (a.factorial : ℝ) * ((G.degree (Sum.inr y)).choose a : ℝ) :=
            Finset.sum_le_sum fun y _ ↦ posPart_sub_add_one_pow_le_factorial_mul_choose _ a
        _ = (a.factorial : ℝ) * ∑ y : V₂, ((G.degree (Sum.inr y)).choose a : ℝ) := by
            rw [Finset.mul_sum]
        _ = (a.factorial : ℝ) *
              ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a,
                (#(commonNeighborsLeft G U) : ℝ) := by
            congr 1
            exact_mod_cast (sum_card_commonNeighborsLeft_eq_sum_choose_degree hG a).symm
    have hstep : (Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ) ^ a *
        posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ a ≤
        (a.factorial : ℝ) *
          ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a, (#(commonNeighborsLeft G U) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hjensen hn₂_pos.le
      have hcancel : (Fintype.card V₂ : ℝ) *
          (1 / (Fintype.card V₂ : ℝ) *
            ∑ y : V₂, posPart ((G.degree (Sum.inr y) : ℝ) - (a : ℝ) + 1) ^ a) =
          ∑ y : V₂, posPart ((G.degree (Sum.inr y) : ℝ) - (a : ℝ) + 1) ^ a := by
        field_simp [hn₂_pos.ne']
      rw [hcancel] at hmul
      linarith [hmul.trans hsum_le]
    have hfact_choose : (a.factorial : ℝ) * ((Fintype.card V₁).choose a : ℝ) ≤
        (Fintype.card V₁ : ℝ) ^ a := factorial_mul_choose_le_pow (Fintype.card V₁) a
    have hprod_pos : 0 < (a.factorial : ℝ) * ((Fintype.card V₁).choose a : ℝ) :=
      mul_pos hfact_pos hchoose_pos
    have hleft_le : (Fintype.card V₂ : ℝ) *
        ((a.factorial : ℝ) * ((Fintype.card V₁).choose a : ℝ)) *
        posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ a ≤
        (a.factorial : ℝ) *
          ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a, (#(commonNeighborsLeft G U) : ℝ) := by
      have hnonneg_base : 0 ≤ (Fintype.card V₂ : ℝ) *
          posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ a :=
        mul_nonneg hn₂_pos.le (pow_nonneg (posPart_nonneg _) a)
      have h1 := mul_le_mul_of_nonneg_right hfact_choose hnonneg_base
      linarith
    rw [le_div_iff₀ hchoose_pos]
    have hcancel_fact : (a.factorial : ℝ) *
        ((Fintype.card V₂ : ℝ) *
          posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ a *
          ((Fintype.card V₁).choose a : ℝ)) ≤
        (a.factorial : ℝ) *
          ∑ U ∈ (Finset.univ : Finset V₁).powersetCard a, (#(commonNeighborsLeft G U) : ℝ) := by
      linarith
    exact le_of_mul_le_mul_left hcancel_fact hfact_pos

private lemma exists_mem_le_of_avg_le {ι : Type*} {s : Finset ι} {f : ι → ℝ} {c : ℝ}
    (hs : s.Nonempty) (havg : c ≤ (∑ i ∈ s, f i) / (#s : ℝ)) :
    ∃ i ∈ s, c ≤ f i := by
  by_contra h
  push Not at h
  have hsum_lt : ∑ i ∈ s, f i < ∑ _i ∈ s, c := Finset.sum_lt_sum_of_nonempty hs h
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
  have hcard_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hle : (#s : ℝ) * c ≤ ∑ i ∈ s, f i := by
    have := (le_div_iff₀ hcard_pos).mp havg
    linarith
  linarith

/-- Existence of an $a$-element subset $U \subseteq V_1$ whose common neighborhood $N(U)$ attains
at least the Lemma 2.1 averaging lower bound `\eqref{eq:average}`. -/
theorem exists_card_commonNeighborsLeft_ge [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {a : ℕ}
    (ha1 : 1 ≤ a) (ha : a ≤ Fintype.card V₁) :
    ∃ U : Finset V₁, #U = a ∧
      (Fintype.card V₂ : ℝ) *
          posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ a ≤
        (#(commonNeighborsLeft G U) : ℝ) := by
  have havg := commonNeighborsLeft_avg_ge hG ha1 ha
  have hcard_pc : #((Finset.univ : Finset V₁).powersetCard a) = (Fintype.card V₁).choose a := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hne : ((Finset.univ : Finset V₁).powersetCard a).Nonempty :=
    Finset.card_pos.mp (by rw [hcard_pc]; exact Nat.choose_pos ha)
  rw [← hcard_pc] at havg
  obtain ⟨U, hUmem, hUle⟩ := exists_mem_le_of_avg_le hne havg
  exact ⟨U, (Finset.mem_powersetCard.mp hUmem).2, hUle⟩

/-- Swapped common-neighbor averaging lower bound (Lemma 2.1, L141):
$\frac{1}{\binom{n_2}{a}} \sum_{U \subseteq V_2, |U|=a} |N(U)| \ge n_1 (p - (a-1)/n_2)_+^a$. -/
theorem commonNeighborsRight_avg_ge [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {a : ℕ}
    (ha1 : 1 ≤ a) (ha : a ≤ Fintype.card V₂) :
    (Fintype.card V₁ : ℝ) *
        posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ a ≤
      (∑ U ∈ (Finset.univ : Finset V₂).powersetCard a, (#(commonNeighborsRight G U) : ℝ)) /
        ((Fintype.card V₂).choose a : ℝ) := by
  have h := commonNeighborsLeft_avg_ge (swapBipartite_le_completeBipartiteGraph hG) ha1 ha
  simpa [commonNeighborsLeft_swapBipartite, bipartiteEdgeDensity_swapBipartite] using h

/-- Existence of an $a$-element subset $U \subseteq V_2$ whose common neighborhood $N(U) \subseteq
V_1$ attains at least the swapped Lemma 2.1 averaging lower bound. -/
theorem exists_card_commonNeighborsRight_ge [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {a : ℕ}
    (ha1 : 1 ≤ a) (ha : a ≤ Fintype.card V₂) :
    ∃ U : Finset V₂, #U = a ∧
      (Fintype.card V₁ : ℝ) *
          posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ a ≤
        (#(commonNeighborsRight G U) : ℝ) := by
  have h := exists_card_commonNeighborsLeft_ge (swapBipartite_le_completeBipartiteGraph hG) ha1 ha
  simpa [commonNeighborsLeft_swapBipartite, bipartiteEdgeDensity_swapBipartite] using h

/-- Forbidden-biclique star-counting bound (Lemma 2.1, `\eqref{eq:forbidden-stars}`, L136–140):
if $G$ contains no oriented $K_{r,s}$ with $r$ vertices in $V_1$, then
$\sum_{y \in V_2} \binom{\deg(y)}{r} \le (s - 1) \binom{n_1}{r}$. -/
theorem sum_choose_degree_inr_le_of_not_hasBiclique [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {r s : ℕ}
    (_hr1 : 1 ≤ r) (_hr : r ≤ Fintype.card V₁) (hfree : ¬ HasBiclique G r s) :
    ∑ y : V₂, (G.degree (Sum.inr y)).choose r ≤ (s - 1) * (Fintype.card V₁).choose r := by
  rw [← sum_card_commonNeighborsLeft_eq_sum_choose_degree hG r]
  calc
    ∑ U ∈ (Finset.univ : Finset V₁).powersetCard r, #(commonNeighborsLeft G U)
      ≤ ∑ _U ∈ (Finset.univ : Finset V₁).powersetCard r, (s - 1) := by
        refine Finset.sum_le_sum fun U hU ↦ ?_
        have hUcard : #U = r := (Finset.mem_powersetCard.mp hU).2
        have hlt : #(commonNeighborsLeft G U) < s := by
          by_contra hge
          push Not at hge
          exact hfree ((hasBiclique_iff_exists_commonNeighborsLeft_card_ge G r s).mpr
            ⟨U, hUcard, hge⟩)
        omega
    _ = (s - 1) * (Fintype.card V₁).choose r := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Swapped forbidden-biclique star-counting bound (Lemma 2.1, L141):
if $G$ contains no oriented $K_{r,s}$ with $r$ vertices in $V_1$ and $s$ vertices in $V_2$, then
$\sum_{x \in V_1} \binom{\deg(x)}{s} \le (r - 1) \binom{n_2}{s}$. -/
theorem sum_choose_degree_inl_le_of_not_hasBiclique [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {r s : ℕ}
    (hs1 : 1 ≤ s) (hs : s ≤ Fintype.card V₂) (hfree : ¬ HasBiclique G r s) :
    ∑ x : V₁, (G.degree (Sum.inl x)).choose s ≤ (r - 1) * (Fintype.card V₂).choose s := by
  have hfree' : ¬ HasBiclique (swapBipartite G) s r := by
    rwa [hasBiclique_swapBipartite_iff]
  have h := sum_choose_degree_inr_le_of_not_hasBiclique
    (swapBipartite_le_completeBipartiteGraph hG) hs1 hs hfree'
  simpa [degree_swapBipartite_inr] using h

/-- Rectangular Kővári–Sós–Turán bound (Section 1 `\eqref{eq:kst-rect}`, Section 2 Remark L167):
if a bipartite graph $G$ on $V_1 \dot\cup V_2$ contains no oriented $K_{s,t}$, then
$e(G) \le (t - 1)^{1/s} n_1 n_2^{1 - 1/s} + (s - 1) n_2$. -/
theorem card_edgeFinset_le_kst_rect [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hfree : ¬ HasBiclique G s t) :
    (#G.edgeFinset : ℝ) ≤
      ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (Fintype.card V₁ : ℝ) *
        (Fintype.card V₂ : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) +
      ((s : ℝ) - 1) * (Fintype.card V₂ : ℝ) := by
  have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hfirst_nonneg : 0 ≤ ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (Fintype.card V₁ : ℝ) *
      (Fintype.card V₂ : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
    refine mul_nonneg (mul_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · exact Real.rpow_nonneg ht1 _
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hn₂ : Fintype.card V₂ = 0
  · have hedges : #G.edgeFinset = 0 := by
      rw [← SimpleGraph.sum_degree_inr_eq_card_edgeFinset hG]
      have : IsEmpty V₂ := Fintype.card_eq_zero_iff.mp hn₂
      simp
    rw [hedges, Nat.cast_zero, hn₂, Nat.cast_zero, mul_zero, add_zero]
    simpa [hn₂] using hfirst_nonneg
  · by_cases hsn₁ : s ≤ Fintype.card V₁
    · have hn₁_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hs.trans hsn₁))
      have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hn₂
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hs)
      have hchoose_pos : (0 : ℝ) < ((Fintype.card V₁).choose s : ℝ) := by
        exact_mod_cast Nat.choose_pos hsn₁
      have havg := commonNeighborsLeft_avg_ge hG hs hsn₁
      have hstar := sum_choose_degree_inr_le_of_not_hasBiclique hG hs hsn₁ hfree
      have hstar_real : (∑ U ∈ (Finset.univ : Finset V₁).powersetCard s,
            (#(commonNeighborsLeft G U) : ℝ)) ≤
          ((t : ℝ) - 1) * ((Fintype.card V₁).choose s : ℝ) := by
        have hnat : ∑ U ∈ (Finset.univ : Finset V₁).powersetCard s, #(commonNeighborsLeft G U) ≤
            (t - 1) * (Fintype.card V₁).choose s := by
          rw [sum_card_commonNeighborsLeft_eq_sum_choose_degree hG s]
          exact hstar
        have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
          rw [Nat.cast_sub ht, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hnat
      have hpow_le : (Fintype.card V₂ : ℝ) *
          posPart (bipartiteEdgeDensity G - ((s : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ s ≤
          (t : ℝ) - 1 := by
        have hdiv : (∑ U ∈ (Finset.univ : Finset V₁).powersetCard s,
              (#(commonNeighborsLeft G U) : ℝ)) / ((Fintype.card V₁).choose s : ℝ) ≤
            (t : ℝ) - 1 :=
          (div_le_iff₀ hchoose_pos).mpr hstar_real
        exact havg.trans hdiv
      have hpow_div : posPart (bipartiteEdgeDensity G - ((s : ℝ) - 1) / (Fintype.card V₁ : ℝ)) ^ s ≤
          ((t : ℝ) - 1) / (Fintype.card V₂ : ℝ) :=
        (le_div_iff₀ hn₂_pos).mpr (by linarith)
      set q := posPart (bipartiteEdgeDensity G - ((s : ℝ) - 1) / (Fintype.card V₁ : ℝ)) with hq_def
      have hq_nonneg : 0 ≤ q := posPart_nonneg _
      have hrpow_le : q ≤ (((t : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) := by
        have h1 : (q ^ (s : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) ≤
            (((t : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) := by
          refine Real.rpow_le_rpow (by rw [Real.rpow_natCast]; exact pow_nonneg hq_nonneg s)
            (by rw [Real.rpow_natCast]; exact hpow_div) (by positivity)
        rw [← Real.rpow_mul hq_nonneg, mul_one_div_cancel hs_pos.ne', Real.rpow_one] at h1
        exact h1
      have hp_sub : bipartiteEdgeDensity G - ((s : ℝ) - 1) / (Fintype.card V₁ : ℝ) ≤ q :=
        le_posPart _
      have hp_bound : bipartiteEdgeDensity G - ((s : ℝ) - 1) / (Fintype.card V₁ : ℝ) ≤
          ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) /
            (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / (s : ℝ)) := by
        rw [← Real.div_rpow ht1 hn₂_pos.le]
        exact hp_sub.trans hrpow_le
      have hmul := mul_le_mul_of_nonneg_left hp_bound (mul_pos hn₁_pos hn₂_pos).le
      have hlhs : (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
          (bipartiteEdgeDensity G - ((s : ℝ) - 1) / (Fintype.card V₁ : ℝ)) =
          (#G.edgeFinset : ℝ) - ((s : ℝ) - 1) * (Fintype.card V₂ : ℝ) := by
        rw [bipartiteEdgeDensity_def]
        field_simp [hn₁_pos.ne', hn₂_pos.ne']
      have hrhs : (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) *
          (((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) /
            (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / (s : ℝ))) =
          ((t : ℝ) - 1) ^ ((1 : ℝ) / (s : ℝ)) * (Fintype.card V₁ : ℝ) *
            (Fintype.card V₂ : ℝ) ^ (1 - (1 : ℝ) / (s : ℝ)) := by
        rw [Real.rpow_sub hn₂_pos, Real.rpow_one]
        ring
      rw [hlhs, hrhs] at hmul
      linarith
    · have hnat : #G.edgeFinset ≤ (s - 1) * Fintype.card V₂ := by
        rw [← SimpleGraph.sum_degree_inr_eq_card_edgeFinset hG]
        calc
          ∑ y : V₂, G.degree (Sum.inr y)
            ≤ ∑ _y : V₂, (s - 1) := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              have hdeg := degree_inr_le_card hG y
              omega
          _ = (s - 1) * Fintype.card V₂ := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have hreal : (#G.edgeFinset : ℝ) ≤ ((s : ℝ) - 1) * (Fintype.card V₂ : ℝ) := by
        have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub hs, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hnat
      linarith

end CommonNeighborAveraging

/-! ### 2. Lemma 2.2: Lower-Tail Moment Estimate -/

section MomentEstimate

private lemma max_one_pow_le_one_add_pow {x : ℝ} {r : ℕ} (hx : 0 ≤ x) :
    (max x 1) ^ r ≤ 1 + x ^ r := by
  rcases le_total x 1 with hle | hge
  · rw [max_eq_right hle, one_pow]
    linarith [pow_nonneg hx r]
  · rw [max_eq_left hge]
    linarith

/-- General probability-space lower-tail moment estimate (Lemma 2.2, `\eqref{eq:moment}`,
L172–175): for a nonnegative random variable $X$ with $\mathbb{E}[X^r] \le C$ ($r \ge 1$),
$\mathbb{E}[(1 - X)_+] \le (1 + C)^{1/r} - \mathbb{E}[X]$. -/
theorem integral_posPart_one_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {r : ℕ} {C : ℝ}
    (hr : 1 ≤ r) (hX_nonneg : ∀ ω, 0 ≤ X ω)
    (hX_int : Integrable X μ)
    (hXr_int : Integrable (fun ω ↦ (X ω) ^ r) μ)
    (hC : ∫ ω, (X ω) ^ r ∂μ ≤ C) :
    ∫ ω, posPart (1 - X ω) ∂μ ≤ (1 + C) ^ ((1 : ℝ) / (r : ℝ)) - ∫ ω, X ω ∂μ := by
  let Y : Ω → ℝ := fun ω ↦ max (X ω) 1
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω ↦ le_trans zero_le_one (le_max_right _ _)
  have hY_int : Integrable Y μ := hX_int.sup (integrable_const 1)
  have hYr_le : ∀ ω, (Y ω) ^ r ≤ 1 + (X ω) ^ r := fun ω ↦ max_one_pow_le_one_add_pow (hX_nonneg ω)
  have hYr_int : Integrable (fun ω ↦ (Y ω) ^ r) μ := by
    refine ((integrable_const (1 : ℝ)).add hXr_int).mono'
      (hY_int.aestronglyMeasurable.pow r) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hY_nonneg ω) r)]
    exact hYr_le ω
  have hjensen : (∫ ω, Y ω ∂μ) ^ r ≤ ∫ ω, (Y ω) ^ r ∂μ :=
    (convexOn_pow r).map_integral_le (continuous_pow r).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun ω ↦ Set.mem_Ici.mpr (hY_nonneg ω)) hY_int hYr_int
  have hYr_int_le : ∫ ω, (Y ω) ^ r ∂μ ≤ 1 + C := by
    calc
      ∫ ω, (Y ω) ^ r ∂μ ≤ ∫ ω, (1 + (X ω) ^ r) ∂μ :=
        integral_mono hYr_int ((integrable_const (1 : ℝ)).add hXr_int) hYr_le
      _ = (∫ _ω, (1 : ℝ) ∂μ) + ∫ ω, (X ω) ^ r ∂μ :=
        integral_add (integrable_const 1) hXr_int
      _ = 1 + ∫ ω, (X ω) ^ r ∂μ := by simp
      _ ≤ 1 + C := by linarith
  have hEY_nonneg : 0 ≤ ∫ ω, Y ω ∂μ := integral_nonneg hY_nonneg
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hEY_le : ∫ ω, Y ω ∂μ ≤ (1 + C) ^ ((1 : ℝ) / (r : ℝ)) := by
    have hpow : (∫ ω, Y ω ∂μ) ^ (r : ℝ) ≤ 1 + C := by
      rw [Real.rpow_natCast]
      exact hjensen.trans hYr_int_le
    have h1 := Real.rpow_le_rpow (z := (1 : ℝ) / (r : ℝ))
      (by rw [Real.rpow_natCast]; exact pow_nonneg hEY_nonneg r) hpow (by positivity)
    rw [← Real.rpow_mul hEY_nonneg, mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h1
    exact h1
  have hpos_eq : (fun ω ↦ posPart (1 - X ω)) = fun ω ↦ Y ω - X ω := by
    funext ω
    have := posPart_one_sub_add (X ω)
    dsimp [Y]
    linarith
  rw [hpos_eq, integral_sub hY_int hX_int]
  linarith

/-- Finite uniform average specialization of Lemma 2.2 (`\eqref{eq:moment}`, L172–175). -/
theorem avg_posPart_one_sub_le {α : Type*} [Fintype α] [Nonempty α]
    (X : α → ℝ) {r : ℕ} {C : ℝ}
    (hr : 1 ≤ r) (hX_nonneg : ∀ y, 0 ≤ X y)
    (hC : (∑ y, (X y) ^ r) / (Fintype.card α : ℝ) ≤ C) :
    (∑ y, posPart (1 - X y)) / (Fintype.card α : ℝ) ≤
      (1 + C) ^ ((1 : ℝ) / (r : ℝ)) - (∑ y, X y) / (Fintype.card α : ℝ) := by
  let Y : α → ℝ := fun y ↦ max (X y) 1
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hw_sum : ∑ _y : α, (1 / (Fintype.card α : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hjensen := (convexOn_pow r).map_sum_le (t := Finset.univ)
    (w := fun _ : α ↦ (1 / (Fintype.card α : ℝ))) (p := Y)
    (fun _ _ ↦ by positivity) hw_sum
    (fun y _ ↦ Set.mem_Ici.mpr (le_trans zero_le_one (le_max_right (X y) 1)))
  simp only [smul_eq_mul, one_div_mul_eq_div, ← Finset.sum_div] at hjensen
  have hY_pow_le : (∑ y : α, (Y y) ^ r) / (Fintype.card α : ℝ) ≤ 1 + C := by
    calc
      (∑ y : α, (Y y) ^ r) / (Fintype.card α : ℝ)
        ≤ (∑ y : α, (1 + (X y) ^ r)) / (Fintype.card α : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact Finset.sum_le_sum fun y _ ↦ max_one_pow_le_one_add_pow (hX_nonneg y)
      _ = 1 + (∑ y : α, (X y) ^ r) / (Fintype.card α : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            add_div, div_self hn_pos.ne']
      _ ≤ 1 + C := by linarith
  have hEY_nonneg : 0 ≤ (∑ y : α, Y y) / (Fintype.card α : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun y _ ↦ le_trans zero_le_one (le_max_right _ _)) hn_pos.le
  have hEY_le : (∑ y : α, Y y) / (Fintype.card α : ℝ) ≤ (1 + C) ^ ((1 : ℝ) / (r : ℝ)) := by
    have hpow : ((∑ y : α, Y y) / (Fintype.card α : ℝ)) ^ (r : ℝ) ≤ 1 + C := by
      rw [Real.rpow_natCast]
      exact hjensen.trans hY_pow_le
    have h1 := Real.rpow_le_rpow (z := (1 : ℝ) / (r : ℝ))
      (by rw [Real.rpow_natCast]; exact pow_nonneg hEY_nonneg r) hpow (by positivity)
    rw [← Real.rpow_mul hEY_nonneg, mul_one_div_cancel hr_pos.ne', Real.rpow_one] at h1
    exact h1
  have hsum_eq : ∑ y : α, posPart (1 - X y) = (∑ y : α, Y y) - ∑ y : α, X y := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have := posPart_one_sub_add (X y)
    dsimp [Y]
    linarith
  rw [hsum_eq, sub_div]
  linarith

variable {V₁ V₂ : Type*}

/-- The scaled degree variable $X(y) := \frac{b (\deg(y) - r + 1)_+}{n_1}$ for $y \in V_2$
(Lemma 2.2, `\eqref{eq:X}`, L178). -/
noncomputable def scaledDegreeVar [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] (b : ℝ) (r : ℕ) (y : V₂) : ℝ :=
  b * posPart ((G.degree (Sum.inr y) : ℝ) - (r : ℝ) + 1) / (Fintype.card V₁ : ℝ)

theorem scaledDegreeVar_def [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] (b : ℝ) (r : ℕ) (y : V₂) :
    scaledDegreeVar G b r y =
      b * posPart ((G.degree (Sum.inr y) : ℝ) - (r : ℝ) + 1) / (Fintype.card V₁ : ℝ) := by rfl

theorem scaledDegreeVar_nonneg [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] {b : ℝ} (hb : 0 ≤ b) (r : ℕ) (y : V₂) :
    0 ≤ scaledDegreeVar G b r y := by
  rw [scaledDegreeVar_def]
  exact div_nonneg (mul_nonneg hb (posPart_nonneg _)) (Nat.cast_nonneg _)

/-- Exact $r$-th moment bound for `scaledDegreeVar` (Lemma 2.2, `\eqref{eq:exact-moment}`,
L181–183): under $n_2 = \beta b^r$ and absence of oriented $K_{r,s}$,
$\frac{1}{n_2} \sum_{y \in V_2} X(y)^r \le \frac{s - 1}{\beta}$. -/
theorem avg_scaledDegreeVar_pow_le [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {r s : ℕ} {b β : ℝ}
    (hr1 : 1 ≤ r) (hr : r ≤ Fintype.card V₁) (hfree : ¬ HasBiclique G r s)
    (hb : 0 < b) (hβ : 0 < β) (hn₂ : (Fintype.card V₂ : ℝ) = β * b ^ r) :
    (∑ y : V₂, (scaledDegreeVar G b r y) ^ r) / (Fintype.card V₂ : ℝ) ≤
      ((s - 1 : ℕ) : ℝ) / β := by
  have hn₁_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hr1.trans hr))
  have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := by
    rw [hn₂]
    positivity
  have hscale_nonneg : 0 ≤ b ^ r / ((Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ) ^ r) := by
    positivity
  have hsum_rewrite : (∑ y : V₂, (scaledDegreeVar G b r y) ^ r) / (Fintype.card V₂ : ℝ) =
      b ^ r / ((Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ) ^ r) *
        ∑ y : V₂, posPart ((G.degree (Sum.inr y) : ℝ) - (r : ℝ) + 1) ^ r := by
    simp only [scaledDegreeVar_def, div_pow, mul_pow]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    field_simp [hn₁_pos.ne', hn₂_pos.ne']
  rw [hsum_rewrite]
  have hstar_real : ∑ y : V₂, ((G.degree (Sum.inr y)).choose r : ℝ) ≤
      ((s - 1 : ℕ) : ℝ) * ((Fintype.card V₁).choose r : ℝ) := by
    exact_mod_cast sum_choose_degree_inr_le_of_not_hasBiclique hG hr1 hr hfree
  calc
    b ^ r / ((Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ) ^ r) *
        ∑ y : V₂, posPart ((G.degree (Sum.inr y) : ℝ) - (r : ℝ) + 1) ^ r
      ≤ b ^ r / ((Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ) ^ r) *
          ∑ y : V₂, (r.factorial : ℝ) * ((G.degree (Sum.inr y)).choose r : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hscale_nonneg
        exact Finset.sum_le_sum fun y _ ↦ posPart_sub_add_one_pow_le_factorial_mul_choose _ r
    _ = b ^ r / ((Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ) ^ r) *
          ((r.factorial : ℝ) * ∑ y : V₂, ((G.degree (Sum.inr y)).choose r : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ b ^ r / ((Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ) ^ r) *
          ((r.factorial : ℝ) * (((s - 1 : ℕ) : ℝ) * ((Fintype.card V₁).choose r : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hscale_nonneg
        exact mul_le_mul_of_nonneg_left hstar_real (Nat.cast_nonneg _)
    _ = b ^ r / ((Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ) ^ r) *
          (((s - 1 : ℕ) : ℝ) * ((r.factorial : ℝ) * ((Fintype.card V₁).choose r : ℝ))) := by
        ring
    _ ≤ b ^ r / ((Fintype.card V₂ : ℝ) * (Fintype.card V₁ : ℝ) ^ r) *
          (((s - 1 : ℕ) : ℝ) * (Fintype.card V₁ : ℝ) ^ r) := by
        refine mul_le_mul_of_nonneg_left ?_ hscale_nonneg
        exact mul_le_mul_of_nonneg_left (factorial_mul_choose_le_pow (Fintype.card V₁) r)
          (Nat.cast_nonneg _)
    _ = ((s - 1 : ℕ) : ℝ) / β := by
        rw [hn₂]
        have hbr_ne : b ^ r ≠ 0 := (pow_pos hb r).ne'
        have hn₁r_ne : (Fintype.card V₁ : ℝ) ^ r ≠ 0 := (pow_pos hn₁_pos r).ne'
        field_simp [hβ.ne', hbr_ne, hn₁r_ne]

end MomentEstimate

/-! ### 3. Section 4 Combinatorial Counting Helpers -/

section Section4Helpers

variable {V₁ V₂ : Type*}

/-- Binomial ratio inequality $\binom{d}{a} / \binom{n}{a} \le (d / n)^a$ for $d \le n$ and
$1 \le a \le n$ (Section 4, L487). -/
theorem choose_div_choose_le_div_pow {d n a : ℕ}
    (hdn : d ≤ n) (ha1 : 1 ≤ a) (han : a ≤ n) :
    (d.choose a : ℝ) / (n.choose a : ℝ) ≤ ((d : ℝ) / (n : ℝ)) ^ a := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ha1.trans han))
  by_cases had : a ≤ d
  · have hfact_pos : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
    have hchoose_pos : (0 : ℝ) < (n.choose a : ℝ) := by exact_mod_cast Nat.choose_pos han
    have hdesc_d : (a.factorial : ℝ) * (d.choose a : ℝ) =
        ∏ i ∈ Finset.range a, ((d - i : ℕ) : ℝ) := by
      have : a.factorial * d.choose a = ∏ i ∈ Finset.range a, (d - i) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      exact_mod_cast this
    have hdesc_n : (a.factorial : ℝ) * (n.choose a : ℝ) =
        ∏ i ∈ Finset.range a, ((n - i : ℕ) : ℝ) := by
      have : a.factorial * n.choose a = ∏ i ∈ Finset.range a, (n - i) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
      exact_mod_cast this
    calc
      (d.choose a : ℝ) / (n.choose a : ℝ)
        = ((a.factorial : ℝ) * (d.choose a : ℝ)) / ((a.factorial : ℝ) * (n.choose a : ℝ)) := by
          field_simp [hfact_pos.ne', hchoose_pos.ne']
      _ = (∏ i ∈ Finset.range a, ((d - i : ℕ) : ℝ)) /
            (∏ i ∈ Finset.range a, ((n - i : ℕ) : ℝ)) := by
          rw [hdesc_d, hdesc_n]
      _ = ∏ i ∈ Finset.range a, (((d - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := by
          rw [Finset.prod_div_distrib]
      _ ≤ ∏ _i ∈ Finset.range a, ((d : ℝ) / (n : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 0 < n - i)
          rw [div_le_div_iff₀ hni_pos hn_pos]
          have hdi : ((d - i : ℕ) : ℝ) = (d : ℝ) - (i : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          have hni : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          rw [hdi, hni]
          have hdn' : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
          nlinarith [Nat.cast_nonneg (α := ℝ) i]
      _ = ((d : ℝ) / (n : ℝ)) ^ a := by
          rw [Finset.prod_const, Finset.card_range]
  · have hzero : d.choose a = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, zero_div]
    positivity

private lemma sum_card_commonNeighborsRight_inter_eq_sum_choose_degree [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (S : Finset V₁) (a : ℕ) :
    ∑ U ∈ (Finset.univ : Finset V₂).powersetCard a, #(commonNeighborsRight G U ∩ S) =
      ∑ x ∈ S, (G.degree (Sum.inl x)).choose a := by
  have h := sum_card_commonNeighborsLeft_inter_eq_sum_choose_degree
    (swapBipartite_le_completeBipartiteGraph hG) S a
  have hEq : ∀ U : Finset V₂,
      commonNeighborsRight G U ∩ S =
        S.filter fun x : V₁ ↦ ∀ y ∈ U, (swapBipartite G).Adj (Sum.inl y) (Sum.inr x) := by
    intro U
    ext x
    simp [mem_commonNeighborsRight, and_comm]
  simpa [hEq, degree_swapBipartite_inr] using h

/-- Existence of an $a$-element subset $U \subseteq V_2$ with many high-degree common neighbors in
$V_1$ (Section 4, `\eqref{eq:H}`, L485–494). -/
theorem exists_high_commonNeighborsRight_card_ge [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {a : ℕ} {τ : ℝ}
    [DecidablePred fun x : V₁ ↦ τ * (Fintype.card V₂ : ℝ) ≤ (G.degree (Sum.inl x) : ℝ)]
    (ha1 : 1 ≤ a) (ha : a ≤ Fintype.card V₂) (hτ : 0 ≤ τ) :
    ∃ U : Finset V₂, #U = a ∧
      (Fintype.card V₁ : ℝ) *
          (posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ a -
            τ ^ a) ≤
        (#(commonNeighborsRight G U ∩
          Finset.univ.filter fun x : V₁ ↦
            τ * (Fintype.card V₂ : ℝ) ≤ (G.degree (Sum.inl x) : ℝ)) : ℝ) := by
  let V₁_high : Finset V₁ := Finset.univ.filter fun x : V₁ ↦
    τ * (Fintype.card V₂ : ℝ) ≤ (G.degree (Sum.inl x) : ℝ)
  let V₁_low : Finset V₁ := V₁_highᶜ
  have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (ha1.trans ha))
  have hsplit : ∀ U : Finset V₂,
      (#(commonNeighborsRight G U) : ℝ) =
        (#(commonNeighborsRight G U ∩ V₁_high) : ℝ) +
          (#(commonNeighborsRight G U ∩ V₁_low) : ℝ) := by
    intro U
    have hdisj : Disjoint (commonNeighborsRight G U ∩ V₁_high)
        (commonNeighborsRight G U ∩ V₁_low) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx₂).2) (Finset.mem_inter.mp hx₁).2
    have hunion : commonNeighborsRight G U =
        (commonNeighborsRight G U ∩ V₁_high) ∪ (commonNeighborsRight G U ∩ V₁_low) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, V₁_low, Finset.mem_compl]
      by_cases h : x ∈ V₁_high <;> simp [h]
    have hcard : #(commonNeighborsRight G U) =
        #(commonNeighborsRight G U ∩ V₁_high) + #(commonNeighborsRight G U ∩ V₁_low) := by
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    exact_mod_cast hcard
  have hlow_avg : (∑ U ∈ (Finset.univ : Finset V₂).powersetCard a,
        (#(commonNeighborsRight G U ∩ V₁_low) : ℝ)) / ((Fintype.card V₂).choose a : ℝ) ≤
      (Fintype.card V₁ : ℝ) * τ ^ a := by
    have hcount : ∑ U ∈ (Finset.univ : Finset V₂).powersetCard a,
        (#(commonNeighborsRight G U ∩ V₁_low) : ℝ) =
        ∑ x ∈ V₁_low, ((G.degree (Sum.inl x)).choose a : ℝ) := by
      exact_mod_cast sum_card_commonNeighborsRight_inter_eq_sum_choose_degree hG V₁_low a
    rw [hcount, Finset.sum_div]
    calc
      ∑ x ∈ V₁_low, ((G.degree (Sum.inl x)).choose a : ℝ) / ((Fintype.card V₂).choose a : ℝ)
        ≤ ∑ _x ∈ V₁_low, τ ^ a := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hdeg_le : G.degree (Sum.inl x) ≤ Fintype.card V₂ := degree_inl_le_card hG x
          have hdeg_lt : (G.degree (Sum.inl x) : ℝ) < τ * (Fintype.card V₂ : ℝ) := by
            have hnot : x ∉ V₁_high := Finset.mem_compl.mp hx
            simp only [V₁_high, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact hnot
          have hratio : (G.degree (Sum.inl x) : ℝ) / (Fintype.card V₂ : ℝ) ≤ τ :=
            (div_le_iff₀ hn₂_pos).mpr hdeg_lt.le
          exact (choose_div_choose_le_div_pow hdeg_le ha1 ha).trans
            (pow_le_pow_left₀ (by positivity) hratio a)
      _ = (#V₁_low : ℝ) * τ ^ a := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card V₁ : ℝ) * τ ^ a := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hτ a)
          exact_mod_cast Finset.card_le_univ V₁_low
  have htot_avg := commonNeighborsRight_avg_ge hG ha1 ha
  have hhigh_avg : (Fintype.card V₁ : ℝ) *
        (posPart (bipartiteEdgeDensity G - ((a : ℝ) - 1) / (Fintype.card V₂ : ℝ)) ^ a - τ ^ a) ≤
      (∑ U ∈ (Finset.univ : Finset V₂).powersetCard a,
        (#(commonNeighborsRight G U ∩ V₁_high) : ℝ)) / ((Fintype.card V₂).choose a : ℝ) := by
    have hsum_split : (∑ U ∈ (Finset.univ : Finset V₂).powersetCard a,
          (#(commonNeighborsRight G U) : ℝ)) / ((Fintype.card V₂).choose a : ℝ) =
        (∑ U ∈ (Finset.univ : Finset V₂).powersetCard a,
          (#(commonNeighborsRight G U ∩ V₁_high) : ℝ)) / ((Fintype.card V₂).choose a : ℝ) +
        (∑ U ∈ (Finset.univ : Finset V₂).powersetCard a,
          (#(commonNeighborsRight G U ∩ V₁_low) : ℝ)) / ((Fintype.card V₂).choose a : ℝ) := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun U _ ↦ hsplit U
    linarith
  have hcard_pc : #((Finset.univ : Finset V₂).powersetCard a) = (Fintype.card V₂).choose a := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hne : ((Finset.univ : Finset V₂).powersetCard a).Nonempty :=
    Finset.card_pos.mp (by rw [hcard_pc]; exact Nat.choose_pos ha)
  rw [← hcard_pc] at hhigh_avg
  obtain ⟨U, hUmem, hUle⟩ := exists_mem_le_of_avg_le hne hhigh_avg
  exact ⟨U, (Finset.mem_powersetCard.mp hUmem).2, hUle⟩

private lemma degree_inducedBipartite_univ_inr [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) (B : Finset V₂) (y : ↥B) :
    (inducedBipartite G Finset.univ B).degree (Sum.inr y) = G.degree (Sum.inr y.1) := by
  have hind := inducedBipartite_le_completeBipartiteGraph hG (Finset.univ : Finset V₁) B
  rw [← card_filter_adj_left_eq_degree hind y, ← card_filter_adj_left_eq_degree hG y.1]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, (inducedBipartite_adj_inl_inr ..).mp hx.2⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨⟨x, Finset.mem_univ x⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (inducedBipartite_adj_inl_inr ..).mpr hx.2⟩, rfl⟩

/-- Deleting vertices of $V_2$ whose degree into $V_1$ is at most $p n_1$ does not decrease edge
density below $p$ (Section 4, L390). -/
theorem bipartiteEdgeDensity_le_inducedBipartite_filter_right [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V₁ V₂) {p : ℝ}
    (hp : p ≤ bipartiteEdgeDensity G) {B : Finset V₂} (hB : B.Nonempty)
    (hbad : ∀ y : V₂, y ∉ B → (G.degree (Sum.inr y) : ℝ) ≤ p * (Fintype.card V₁ : ℝ)) :
    p ≤ bipartiteEdgeDensity (inducedBipartite G Finset.univ B) := by
  classical
  have hcard₁ : Fintype.card ↥(Finset.univ : Finset V₁) = Fintype.card V₁ := by simp
  have hcard₂ : Fintype.card ↥B = #B := Fintype.card_coe B
  by_cases hn₁ : Fintype.card V₁ = 0
  · rw [bipartiteEdgeDensity_def, hn₁] at hp
    rw [bipartiteEdgeDensity_def, hcard₁, hn₁]
    simpa using hp
  · have hn₁_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn₁)
    have hB_pos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hn₂_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) :=
      lt_of_lt_of_le hB_pos (Nat.cast_le.mpr (Finset.card_le_univ B))
    have hedges_ind : (#(inducedBipartite G Finset.univ B).edgeFinset : ℝ) =
        ∑ y ∈ B, (G.degree (Sum.inr y) : ℝ) := by
      have hind := inducedBipartite_le_completeBipartiteGraph hG (Finset.univ : Finset V₁) B
      have hnat : #(inducedBipartite G Finset.univ B).edgeFinset =
          ∑ y ∈ B, G.degree (Sum.inr y) := by
        rw [← SimpleGraph.sum_degree_inr_eq_card_edgeFinset hind]
        calc
          ∑ y : ↥B, (inducedBipartite G Finset.univ B).degree (Sum.inr y)
            = ∑ y : ↥B, G.degree (Sum.inr y.1) :=
              Finset.sum_congr rfl fun y _ ↦ degree_inducedBipartite_univ_inr hG B y
          _ = ∑ y ∈ B, G.degree (Sum.inr y) := Finset.sum_coe_sort B (fun y ↦ G.degree (Sum.inr y))
      exact_mod_cast hnat
    have hedges_G : (#G.edgeFinset : ℝ) =
        (∑ y ∈ B, (G.degree (Sum.inr y) : ℝ)) + (∑ y ∈ Bᶜ, (G.degree (Sum.inr y) : ℝ)) := by
      have hnat : #G.edgeFinset =
          (∑ y ∈ B, G.degree (Sum.inr y)) + (∑ y ∈ Bᶜ, G.degree (Sum.inr y)) := by
        rw [← SimpleGraph.sum_degree_inr_eq_card_edgeFinset hG, Finset.sum_add_sum_compl]
      exact_mod_cast hnat
    have hbad_sum : ∑ y ∈ Bᶜ, (G.degree (Sum.inr y) : ℝ) ≤
        (#(Bᶜ) : ℝ) * (p * (Fintype.card V₁ : ℝ)) := by
      calc
        ∑ y ∈ Bᶜ, (G.degree (Sum.inr y) : ℝ)
          ≤ ∑ _y ∈ Bᶜ, (p * (Fintype.card V₁ : ℝ)) :=
            Finset.sum_le_sum fun y hy ↦ hbad y (Finset.mem_compl.mp hy)
        _ = (#(Bᶜ) : ℝ) * (p * (Fintype.card V₁ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_compl : (#B : ℝ) + (#(Bᶜ) : ℝ) = (Fintype.card V₂ : ℝ) := by
      exact_mod_cast Finset.card_add_card_compl B
    have htotal : p * ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) ≤ (#G.edgeFinset : ℝ) := by
      rw [bipartiteEdgeDensity_def] at hp
      exact (le_div_iff₀ (mul_pos hn₁_pos hn₂_pos)).mp hp
    rw [bipartiteEdgeDensity_def, hcard₁, hcard₂, hedges_ind,
      le_div_iff₀ (mul_pos hn₁_pos hB_pos)]
    nlinarith

end Section4Helpers

end Papers.arxiv_2609_40288
