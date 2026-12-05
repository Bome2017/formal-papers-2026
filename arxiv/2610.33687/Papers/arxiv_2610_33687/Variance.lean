module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2610_33687.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Variance Calculation and Almost Sure Centering for Tensor Sample Covariance Moments
Formalization of the variance expansion, joined bipartite moment-graph combinatorics, single-factor
and weight bounds, the main variance estimate for unnormalized and normalized tensor sample
covariance matrices, and almost sure centering of empirical spectral moments via Chebyshev's
inequality and the Borel--Cantelli lemma.
## Main declarations
- `jointWalkEntryMoment_eq_mul_of_disjoint`,
  `sum_jointWalkEntryMoment_eq_mul_singleFactorMoment_of_disjoint`:
  factorization $E'(i, \alpha; j, \beta) = E(i, \alpha)\, E(j, \beta)$ and single-factor sum
  factorization when $\alpha \cap \beta = \varnothing$.
- `joinedEdgeMult`, `joinedSimplifiedGraph`,
  `connected_joinedSimplifiedGraph`,
  `card_union_image_sub_one_le_two_mul`: joined bipartite moment graph on
  overlapping sequences $(\alpha, \beta)$, singleton-edge vanishing, connectivity, and the vertex
  bound $r + s - 1 \le 2p$.
- `norm_jointWalkEntryMoment_le_absMoment`,
  `norm_walkEntryMoment_mul_le_absMoment`,
  `exists_norm_sum_jointWalkEntryMoment_add_le`: moment magnitude bounds by
  $m_{4p}$ and the single-factor bound $C_p n^{2p+1-s}$.
- `memLp_two_trace_tensorSampleCov_pow`,
  `coe_variance_trace_tensorSampleCov_pow_eq_sum`,
  `sum_embedding_prod_pow_seqDeg_le`,
  `exists_variance_trace_tensorSampleCov_pow_le`: $L^2$ integrability, variance
  expansion, weight-sum bound, and the asymptotic variance bound
  $\mathrm{Var}(n^{-k} \mathrm{Tr}\, M_{n,k,m}^p) \le C_p^k n^{(2p-1)k}$.
- `exists_variance_trace_normalizedTensorSampleCov_pow_le`,
  `summable_variance_trace_normalizedTensorSampleCov_pow`,
  `ae_tendsto_trace_normalizedTensorSampleCov_pow_sub_integral`: variance bound
  $(C_p / n)^k$, variance summability, and almost sure centering of normalized trace moments.
## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 1: `\label{Thm-variance}`, `\label{eq-main-variance}`.
  - Section 5: `\label{eq-def-E'}`,
    `\label{eq-variance-weight-bound}`.
  - Section 6: variance scaling, summability, and almost sure centering
    `\label{eq-example-centered-moment-as}` in `\label{cor-normalized-moment-as}`.
## Formalization notes
None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_33687

section DisjointSequences

private lemma downEdgeMult_eq_zero_of_notMem_image {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) {a : Fin m} (ha : a ∉ Finset.univ.image α) (b : Fin n) :
    downEdgeMult i α a b = 0 := by
  rw [downEdgeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun u _ h ↦ ha (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h.1⟩)
private lemma upEdgeMult_eq_zero_of_notMem_image {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) {a : Fin m} (ha : a ∉ Finset.univ.image α) (b : Fin n) :
    upEdgeMult i α a b = 0 := by
  rw [upEdgeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun u _ h ↦ ha (Finset.mem_image.mpr ⟨finRotate p u, Finset.mem_univ _, h.1⟩)
/-- When $\alpha$ and $\beta$ share no common value, the joint closed-walk expectation factors as
$E'(i, \alpha; j, \beta) = E(i, \alpha)\, E(j, \beta)$. -/
theorem jointWalkEntryMoment_eq_mul_of_disjoint {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (j : Fin p → Fin n) (β : Fin p → Fin m)
    (hdisj : Disjoint (Finset.univ.image α) (Finset.univ.image β)) :
    jointWalkEntryMoment ξ P i α j β = walkEntryMoment ξ P i α * walkEntryMoment ξ P j β := by
  rw [jointWalkEntryMoment_eq_prod, walkEntryMoment_eq_prod, walkEntryMoment_eq_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun b _ ↦ ?_
  by_cases ha : a ∈ Finset.univ.image α
  · have hb : a ∉ Finset.univ.image β := Finset.disjoint_left.mp hdisj ha
    rw [downEdgeMult_eq_zero_of_notMem_image j β hb b, upEdgeMult_eq_zero_of_notMem_image j β hb b]
    simp
  · rw [downEdgeMult_eq_zero_of_notMem_image i α ha b, upEdgeMult_eq_zero_of_notMem_image i α ha b]
    simp
/-- For $p \ge 1$ and an admissible base entry $\xi$, if $\alpha$ and $\beta$ share no common
value then $\sum_{i, j} E'(i, \alpha; j, \beta) = S_n(\alpha)\, S_n(\beta)$. -/
theorem sum_jointWalkEntryMoment_eq_mul_singleFactorMoment_of_disjoint {Ω : Type*}
    [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsAdmissibleBaseEntry ξ P) {n p m : ℕ} (hp : 1 ≤ p) (α β : Fin p → Fin m)
    (hdisj : Disjoint (Finset.univ.image α) (Finset.univ.image β)) :
    (∑ i : Fin p → Fin n, ∑ j : Fin p → Fin n, jointWalkEntryMoment ξ P i α j β) =
      singleFactorMoment ξ P n α * singleFactorMoment ξ P n β := by
  rw [singleFactorMoment_eq_sum_walkEntryMoment hξ hp α,
    singleFactorMoment_eq_sum_walkEntryMoment hξ hp β, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ jointWalkEntryMoment_eq_mul_of_disjoint i α j β hdisj

end DisjointSequences

section JoinedMomentGraph

/-- Combined undirected edge multiplicity between $\alpha$-vertex $a$ and $i$-vertex $b$ in the
joined moment graph formed from $g(i, \alpha)$ and $g(j, \beta)$. -/
def joinedEdgeMult {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) (j : Fin p → Fin n)
    (β : Fin p → Fin m) (a : Fin m) (b : Fin n) : ℕ :=
  (downEdgeMult i α a b + downEdgeMult j β a b) + (upEdgeMult i α a b + upEdgeMult j β a b)
theorem joinedEdgeMult_def {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (j : Fin p → Fin n) (β : Fin p → Fin m) (a : Fin m) (b : Fin n) :
    joinedEdgeMult i α j β a b = (downEdgeMult i α a b + downEdgeMult j β a b) +
      (upEdgeMult i α a b + upEdgeMult j β a b) := by rfl
/-- Adjacency relation for `joinedSimplifiedGraph i α j β`. -/
@[expose] def joinedSimplifiedGraphAdj {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (j : Fin p → Fin n) (β : Fin p → Fin m) :
    ↥(Finset.univ.image α ∪ Finset.univ.image β) ⊕ ↥(Finset.univ.image i ∪ Finset.univ.image j) →
      ↥(Finset.univ.image α ∪ Finset.univ.image β) ⊕
        ↥(Finset.univ.image i ∪ Finset.univ.image j) → Prop
  | Sum.inl a, Sum.inr b => 0 < joinedEdgeMult i α j β a.1 b.1
  | Sum.inr b, Sum.inl a => 0 < joinedEdgeMult i α j β a.1 b.1
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False
/-- Joined simple bipartite graph obtained by identifying common $\alpha$-vertices and common
$i$-vertices across $g(i, \alpha)$ and $g(j, \beta)$. -/
@[expose] def joinedSimplifiedGraph {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (j : Fin p → Fin n) (β : Fin p → Fin m) :
    SimpleGraph (↥(Finset.univ.image α ∪ Finset.univ.image β) ⊕
      ↥(Finset.univ.image i ∪ Finset.univ.image j)) where
  Adj := joinedSimplifiedGraphAdj i α j β
  symm := ⟨fun {x y} h ↦ by rcases x with a | b <;> rcases y with a' | b' <;> exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with a | b <;> exact h⟩
instance instDecidableRelJoinedSimplifiedGraphAdj {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) (j : Fin p → Fin n) (β : Fin p → Fin m) :
    DecidableRel (joinedSimplifiedGraph i α j β).Adj := fun x y ↦ by
  rcases x with a | b <;> rcases y with a' | b'
  · exact instDecidableFalse
  · exact Nat.decLt _ _
  · exact Nat.decLt _ _
  · exact instDecidableFalse
@[simp, grind =]
theorem joinedSimplifiedGraph_adj_inl_inr {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (j : Fin p → Fin n) (β : Fin p → Fin m) (a : ↥(Finset.univ.image α ∪ Finset.univ.image β))
    (b : ↥(Finset.univ.image i ∪ Finset.univ.image j)) :
    (joinedSimplifiedGraph i α j β).Adj (Sum.inl a) (Sum.inr b) ↔
      0 < joinedEdgeMult i α j β a.1 b.1 := Iff.rfl
@[simp, grind =]
theorem joinedSimplifiedGraph_adj_inr_inl {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (j : Fin p → Fin n) (β : Fin p → Fin m) (b : ↥(Finset.univ.image i ∪ Finset.univ.image j))
    (a : ↥(Finset.univ.image α ∪ Finset.univ.image β)) :
    (joinedSimplifiedGraph i α j β).Adj (Sum.inr b) (Sum.inl a) ↔
      0 < joinedEdgeMult i α j β a.1 b.1 := Iff.rfl
@[simp]
theorem joinedSimplifiedGraph_not_adj_inl_inl {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (j : Fin p → Fin n) (β : Fin p → Fin m)
    (a a' : ↥(Finset.univ.image α ∪ Finset.univ.image β)) :
    ¬ (joinedSimplifiedGraph i α j β).Adj (Sum.inl a) (Sum.inl a') := id
@[simp]
theorem joinedSimplifiedGraph_not_adj_inr_inr {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (j : Fin p → Fin n) (β : Fin p → Fin m)
    (b b' : ↥(Finset.univ.image i ∪ Finset.univ.image j)) :
    ¬ (joinedSimplifiedGraph i α j β).Adj (Sum.inr b) (Sum.inr b') := id
private lemma integral_conj_pow_mul_pow_eq_zero_of_add_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} (hξ : IsAdmissibleBaseEntry ξ P) {d u : ℕ} (hdu : d + u = 1) :
    ∫ ω, star (ξ ω) ^ d * ξ ω ^ u ∂P = 0 := by
  rcases (by omega : (d = 1 ∧ u = 0) ∨ (d = 0 ∧ u = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using hξ.integral_conj_eq_zero
  · simpa using hξ.integral_eq_zero
/-- Singleton-edge vanishing for $E'(i, \alpha; j, \beta)$: if some vertex pair $(a, b)$ has total
multiplicity $1$ in the joined graph, then $E'(i, \alpha; j, \beta) = 0$. -/
theorem jointWalkEntryMoment_eq_zero_of_joinedEdgeMult_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    {p m n : ℕ} {i j : Fin p → Fin n} {α β : Fin p → Fin m} {a : Fin m} {b : Fin n}
    (hmult : joinedEdgeMult i α j β a b = 1) : jointWalkEntryMoment ξ P i α j β = 0 := by
  rw [joinedEdgeMult_def] at hmult; rw [jointWalkEntryMoment_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b)
    (integral_conj_pow_mul_pow_eq_zero_of_add_eq_one hξ hmult))
/-- Singleton-edge vanishing for $E(i, \alpha)\, E(j, \beta)$: if some vertex pair $(a, b)$ has
total multiplicity $1$ in the joined graph, then $E(i, \alpha)\, E(j, \beta) = 0$. -/
theorem walkEntryMoment_mul_eq_zero_of_joinedEdgeMult_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    {p m n : ℕ} {i j : Fin p → Fin n} {α β : Fin p → Fin m} {a : Fin m} {b : Fin n}
    (hmult : joinedEdgeMult i α j β a b = 1) :
    walkEntryMoment ξ P i α * walkEntryMoment ξ P j β = 0 := by
  rw [joinedEdgeMult_def] at hmult
  rcases (by omega : downEdgeMult i α a b + upEdgeMult i α a b = 1 ∨
      downEdgeMult j β a b + upEdgeMult j β a b = 1) with h1 | h2
  · refine mul_eq_zero_of_left ?_ _; rw [walkEntryMoment_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b)
      (integral_conj_pow_mul_pow_eq_zero_of_add_eq_one hξ h1))
  · refine mul_eq_zero_of_right _ ?_; rw [walkEntryMoment_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ b)
      (integral_conj_pow_mul_pow_eq_zero_of_add_eq_one hξ h2))
private lemma reachable_of_walk_adj {V : Type*} {G : SimpleGraph V} {q : ℕ}
    (f g : Fin (q + 1) → V) (hf : ∀ u, G.Adj (f u) (g u))
    (hg : ∀ u, G.Adj (g u) (f (finRotate (q + 1) u))) :
    ∀ u : Fin (q + 1), G.Reachable (f 0) (f u) ∧ G.Reachable (f 0) (g u) := by
  have hf0 : ∀ (r : ℕ) (hr : r < q + 1), G.Reachable (f 0) (f ⟨r, hr⟩) := by
    intro r; induction r with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ r ih =>
        intro hr; have hlt : r < q := Nat.lt_of_succ_lt_succ hr
        let u' : Fin (q + 1) := ⟨r, hlt.trans_le q.le_succ⟩
        have hrot : finRotate (q + 1) u' = ⟨r + 1, hr⟩ := finRotate_of_lt hlt
        exact (ih u'.2).trans ((hf u').reachable.trans (hrot ▸ (hg u').reachable))
  exact fun u ↦ ⟨hf0 u.1 u.2, (hf0 u.1 u.2).trans (hf u).reachable⟩
private lemma pos_downEdgeMult_self {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (u : Fin p) : 0 < downEdgeMult i α (α u) (i u) := by
  rw [downEdgeMult_def]
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl, rfl⟩⟩
private lemma pos_upEdgeMult_self {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (u : Fin p) : 0 < upEdgeMult i α (α (finRotate p u)) (i u) := by
  rw [upEdgeMult_def]
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl, rfl⟩⟩
/-- When $p \ge 1$ and $\alpha, \beta$ share at least one value, `joinedSimplifiedGraph i α j β` is
connected. -/
theorem connected_joinedSimplifiedGraph {p m n : ℕ} (hp : 1 ≤ p) (i : Fin p → Fin n)
    (α : Fin p → Fin m) (j : Fin p → Fin n) (β : Fin p → Fin m)
    (hndisj : ¬ Disjoint (Finset.univ.image α) (Finset.univ.image β)) :
    (joinedSimplifiedGraph i α j β).Connected := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.mpr hp
  obtain ⟨a₀, ha₀α, ha₀β⟩ := Finset.not_disjoint_iff.mp hndisj
  obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp ha₀α
  obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp ha₀β
  let G := joinedSimplifiedGraph i α j β
  let fα : Fin (q + 1) → ↥(Finset.univ.image α ∪ Finset.univ.image β) ⊕
      ↥(Finset.univ.image i ∪ Finset.univ.image j) :=
    fun u ↦ Sum.inl ⟨α u, Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ u))⟩
  let gi : Fin (q + 1) → ↥(Finset.univ.image α ∪ Finset.univ.image β) ⊕
      ↥(Finset.univ.image i ∪ Finset.univ.image j) :=
    fun u ↦ Sum.inr ⟨i u, Finset.mem_union_left _ (Finset.mem_image_of_mem i (Finset.mem_univ u))⟩
  let fβ : Fin (q + 1) → ↥(Finset.univ.image α ∪ Finset.univ.image β) ⊕
      ↥(Finset.univ.image i ∪ Finset.univ.image j) :=
    fun u ↦ Sum.inl ⟨β u, Finset.mem_union_right _ (Finset.mem_image_of_mem β (Finset.mem_univ u))⟩
  let gj : Fin (q + 1) → ↥(Finset.univ.image α ∪ Finset.univ.image β) ⊕
      ↥(Finset.univ.image i ∪ Finset.univ.image j) :=
    fun u ↦ Sum.inr ⟨j u, Finset.mem_union_right _ (Finset.mem_image_of_mem j (Finset.mem_univ u))⟩
  have hwalk1 := reachable_of_walk_adj (G := G) fα gi
    (fun u ↦ by
      simp only [G, fα, gi, joinedSimplifiedGraph_adj_inl_inr, joinedEdgeMult_def]
      have := pos_downEdgeMult_self i α u; omega)
    (fun u ↦ by
      simp only [G, fα, gi, joinedSimplifiedGraph_adj_inr_inl, joinedEdgeMult_def]
      have := pos_upEdgeMult_self i α u; omega)
  have hwalk2 := reachable_of_walk_adj (G := G) fβ gj
    (fun u ↦ by
      simp only [G, fβ, gj, joinedSimplifiedGraph_adj_inl_inr, joinedEdgeMult_def]
      have := pos_downEdgeMult_self j β u; omega)
    (fun u ↦ by
      simp only [G, fβ, gj, joinedSimplifiedGraph_adj_inr_inl, joinedEdgeMult_def]
      have := pos_upEdgeMult_self j β u; omega)
  have hcommon : fβ v₀ = fα u₀ := by simp [fα, fβ, hv₀]
  have hreach_root : ∀ x, G.Reachable (fα u₀) x := by
    intro x; rcases x with ⟨a, ha⟩ | ⟨b, hb⟩
    · rcases Finset.mem_union.mp ha with haα | haβ
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp haα; exact (hwalk1 u₀).1.symm.trans (hwalk1 u).1
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp haβ
        exact hcommon ▸ (hwalk2 v₀).1.symm.trans (hwalk2 u).1
    · rcases Finset.mem_union.mp hb with hbi | hbj
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hbi; exact (hwalk1 u₀).1.symm.trans (hwalk1 u).2
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hbj
        exact hcommon ▸ (hwalk2 v₀).1.symm.trans (hwalk2 u).2
  have : Nonempty (↥(Finset.univ.image α ∪ Finset.univ.image β) ⊕
      ↥(Finset.univ.image i ∪ Finset.univ.image j)) := ⟨fα u₀⟩
  exact ⟨fun x y ↦ (hreach_root x).symm.trans (hreach_root y)⟩
private lemma sum_fiber_card_eq {p m n : ℕ} (f : Fin p → Fin m × Fin n) :
    ∑ idx : Fin m × Fin n, #{u : Fin p | (f u).1 = idx.1 ∧ (f u).2 = idx.2} = p := by
  have hcard := Finset.card_eq_sum_card_image f (Finset.univ : Finset (Fin p))
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  calc
    ∑ idx : Fin m × Fin n, #{u : Fin p | (f u).1 = idx.1 ∧ (f u).2 = idx.2} =
        ∑ idx : Fin m × Fin n, #{u : Fin p | f u = idx} :=
      Finset.sum_congr rfl fun idx _ ↦ congrArg Finset.card (by ext u; simp [Prod.ext_iff])
    _ = ∑ idx ∈ Finset.univ.image f, #{u : Fin p | f u = idx} := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun idx _ hidx ↦ ?_).symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u _ hu ↦ hidx (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu⟩)
    _ = p := hcard.symm
private lemma sum_downEdgeMult_eq {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    ∑ a : Fin m, ∑ b : Fin n, downEdgeMult i α a b = p := by
  rw [← Fintype.sum_prod_type']; simp_rw [downEdgeMult_def]
  exact sum_fiber_card_eq fun u ↦ (α u, i u)
private lemma sum_upEdgeMult_eq {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    ∑ a : Fin m, ∑ b : Fin n, upEdgeMult i α a b = p := by
  rw [← Fintype.sum_prod_type']; simp_rw [upEdgeMult_def]
  exact sum_fiber_card_eq fun u ↦ (α (finRotate p u), i u)
private lemma sum_joinedEdgeMult_eq {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    (j : Fin p → Fin n) (β : Fin p → Fin m) :
    ∑ a : Fin m, ∑ b : Fin n, joinedEdgeMult i α j β a b = 4 * p := by
  simp_rw [joinedEdgeMult_def, Finset.sum_add_distrib, sum_downEdgeMult_eq, sum_upEdgeMult_eq]
  omega
private lemma card_edgeSet_joinedSimplifiedGraph_le_two_mul {p m n : ℕ}
    {i j : Fin p → Fin n} {α β : Fin p → Fin m}
    (hge2 : ∀ a b, 0 < joinedEdgeMult i α j β a b → 2 ≤ joinedEdgeMult i α j β a b) :
    Nat.card (joinedSimplifiedGraph i α j β).edgeSet ≤ 2 * p := by
  classical
  let A := ↥(Finset.univ.image α ∪ Finset.univ.image β)
  let B := ↥(Finset.univ.image i ∪ Finset.univ.image j)
  let G := joinedSimplifiedGraph i α j β
  let S : Finset (A × B) := Finset.univ.filter fun ab ↦ 0 < joinedEdgeMult i α j β ab.1.1 ab.2.1
  let φ : A × B → Sym2 (A ⊕ B) := fun ab ↦ s(Sum.inl ab.1, Sum.inr ab.2)
  have hφ_inj : Function.Injective φ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨hab, _⟩
    · exact Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb)
    · cases hab
  have hedge : G.edgeFinset = S.image φ := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image, S,
        Finset.mem_filter, Finset.mem_univ, true_and, φ]
      rcases x with a | b <;> rcases y with a' | b'
      · simp [G]
      · simp only [G, joinedSimplifiedGraph_adj_inl_inr]
        exact ⟨fun h ↦ ⟨(a, b'), h, rfl⟩, fun ⟨⟨a₀, b₀⟩, h, heq⟩ ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨hab, _⟩
          · cases Sum.inl.inj ha; cases Sum.inr.inj hb; exact h
          · cases hab⟩
      · simp only [G, joinedSimplifiedGraph_adj_inr_inl]
        exact ⟨fun h ↦ ⟨(a', b), h, Sym2.eq_swap⟩, fun ⟨⟨a₀, b₀⟩, h, heq⟩ ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨hab, _⟩ | ⟨ha, hb⟩
          · cases hab
          · cases Sum.inl.inj ha; cases Sum.inr.inj hb; exact h⟩
      · simp [G]
  have hcard : Nat.card G.edgeSet = #S := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge,
      Finset.card_image_of_injective _ hφ_inj]
  let emb : A × B ↪ Fin m × Fin n := ⟨fun ab ↦ (ab.1.1, ab.2.1), fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)⟩
  have h2S : 2 * #S ≤ 4 * p := by
    calc
      2 * #S = ∑ _ab ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ ab ∈ S, joinedEdgeMult i α j β ab.1.1 ab.2.1 :=
        Finset.sum_le_sum fun ab hab ↦ hge2 ab.1.1 ab.2.1 (Finset.mem_filter.mp hab).2
      _ = ∑ idx ∈ S.map emb, joinedEdgeMult i α j β idx.1 idx.2 :=
        (Finset.sum_map S emb (fun idx ↦ joinedEdgeMult i α j β idx.1 idx.2)).symm
      _ ≤ ∑ idx : Fin m × Fin n, joinedEdgeMult i α j β idx.1 idx.2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = ∑ a : Fin m, ∑ b : Fin n, joinedEdgeMult i α j β a b := Fintype.sum_prod_type _
      _ = 4 * p := sum_joinedEdgeMult_eq i α j β
  rw [hcard]; omega
/-- Vertex count bound $r + s \le 2p + 1$ for overlapping sequences $(\alpha, \beta)$ whenever
either $E'(i, \alpha; j, \beta) \ne 0$ or $E(i, \alpha)\, E(j, \beta) \ne 0$. -/
theorem card_union_image_add_le_two_mul_add_one {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {p m n : ℕ}
    (hp : 1 ≤ p) {i j : Fin p → Fin n} {α β : Fin p → Fin m}
    (hndisj : ¬ Disjoint (Finset.univ.image α) (Finset.univ.image β))
    (hnz : jointWalkEntryMoment ξ P i α j β ≠ 0 ∨
      walkEntryMoment ξ P i α * walkEntryMoment ξ P j β ≠ 0) :
    #(Finset.univ.image i ∪ Finset.univ.image j) +
      #(Finset.univ.image α ∪ Finset.univ.image β) ≤ 2 * p + 1 := by
  have hconn := connected_joinedSimplifiedGraph hp i α j β hndisj
  have hge2 : ∀ a b, 0 < joinedEdgeMult i α j β a b → 2 ≤ joinedEdgeMult i α j β a b := by
    intro a b hpos; by_contra hlt; have heq1 : joinedEdgeMult i α j β a b = 1 := by omega
    rcases hnz with h1 | h2
    · exact h1 (jointWalkEntryMoment_eq_zero_of_joinedEdgeMult_eq_one hξ heq1)
    · exact h2 (walkEntryMoment_mul_eq_zero_of_joinedEdgeMult_eq_one hξ heq1)
  have hvert := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hvert
  have hedge := card_edgeSet_joinedSimplifiedGraph_le_two_mul hge2; omega
/-- Joined-graph vertex bound $r + s - 1 \le 2p$ for
overlapping sequences $(\alpha, \beta)$ with nonvanishing joint or product walk moment. -/
theorem card_union_image_sub_one_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {p m n : ℕ}
    (hp : 1 ≤ p) {i j : Fin p → Fin n} {α β : Fin p → Fin m}
    (hndisj : ¬ Disjoint (Finset.univ.image α) (Finset.univ.image β))
    (hnz : jointWalkEntryMoment ξ P i α j β ≠ 0 ∨
      walkEntryMoment ξ P i α * walkEntryMoment ξ P j β ≠ 0) :
    #(Finset.univ.image i ∪ Finset.univ.image j) +
      #(Finset.univ.image α ∪ Finset.univ.image β) - 1 ≤ 2 * p := by
  have h := card_union_image_add_le_two_mul_add_one hξ hp hndisj hnz; omega

end JoinedMomentGraph

section SingleFactorBound

private lemma rpow_pow_div_eq_pow {u : ℝ} (hu : 0 ≤ u) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (u ^ N) ^ ((k : ℝ) / (N : ℝ)) = u ^ k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hk_pos : (0 : ℝ) < (k : ℝ) / (N : ℝ) :=
        div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hN_pos
      rw [zero_pow (by omega), Real.zero_rpow hk_pos.ne', zero_pow hk]
    · rw [← Real.rpow_natCast u N, ← Real.rpow_mul hu, mul_div_cancel₀ _ hN_pos.ne',
        Real.rpow_natCast]
private lemma absMoment_le_rpow_of_le {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {k N : ℕ}
    (hN : 1 ≤ N) (hk : k ≤ N) : absMoment ξ P k ≤ absMoment ξ P N ^ ((k : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_lt_of_le (absMoment_nonneg ξ P N) with hzero | hM_pos
    · have hae : (fun ω ↦ ‖ξ ω‖ ^ N) =ᵐ[P] 0 := by
        rw [absMoment_def] at hzero
        exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
          (hξ.integrable_norm_pow N)).mp hzero.symm
      have hae_k : (fun ω ↦ ‖ξ ω‖ ^ k) =ᵐ[P] fun _ ↦ (0 : ℝ) := hae.mono fun ω hω ↦ by
        change ‖ξ ω‖ ^ N = 0 at hω
        have h0 : ‖ξ ω‖ = 0 := (pow_eq_zero_iff (by omega)).mp hω; dsimp only; rw [h0, zero_pow hk0]
      rw [absMoment_def, integral_congr_ae hae_k, integral_zero]
      exact Real.rpow_nonneg (absMoment_nonneg ξ P N) _
    · let M := absMoment ξ P N; let t := M ^ ((1 : ℝ) / (N : ℝ))
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hM_pos _
      have htN : t ^ N = M := by
        dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le,
          one_div_mul_cancel hN_pos.ne', Real.rpow_one]
      have hw1 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
      have hw2 : 0 ≤ 1 - (k : ℝ) / (N : ℝ) := by
        rw [sub_nonneg, div_le_one hN_pos]; exact_mod_cast hk
      have hpt : ∀ ω : Ω, ‖ξ ω‖ ^ k / t ^ k ≤
          ((k : ℝ) / (N : ℝ) / t ^ N) * ‖ξ ω‖ ^ N + (1 - (k : ℝ) / (N : ℝ)) := fun ω ↦ by
        have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
          (by positivity : 0 ≤ (‖ξ ω‖ / t) ^ N) zero_le_one (add_sub_cancel _ _)
        rw [Real.one_rpow, mul_one, mul_one, rpow_pow_div_eq_pow (by positivity) hN k,
          div_pow, div_pow] at hamgm
        linarith [show (k : ℝ) / (N : ℝ) * (‖ξ ω‖ ^ N / t ^ N) =
          ((k : ℝ) / (N : ℝ) / t ^ N) * ‖ξ ω‖ ^ N by ring]
      have hint_l : Integrable (fun ω ↦ ‖ξ ω‖ ^ k / t ^ k) P :=
        (hξ.integrable_norm_pow k).div_const (t ^ k)
      have hint_r : Integrable (fun ω ↦
          ((k : ℝ) / (N : ℝ) / t ^ N) * ‖ξ ω‖ ^ N + (1 - (k : ℝ) / (N : ℝ))) P :=
        ((hξ.integrable_norm_pow N).const_mul _).add (integrable_const _)
      have hint_le := integral_mono hint_l hint_r hpt
      rw [integral_div, ← absMoment_def, integral_add ((hξ.integrable_norm_pow N).const_mul _)
        (integrable_const _), integral_const_mul, ← absMoment_def, integral_const, probReal_univ,
        one_smul] at hint_le
      have hrhs : ((k : ℝ) / (N : ℝ) / t ^ N) * M + (1 - (k : ℝ) / (N : ℝ)) = 1 := by
        rw [htN, div_mul_cancel₀ _ hM_pos.ne']; ring
      rw [hrhs, div_le_one (pow_pos ht_pos k)] at hint_le
      exact hint_le.trans_eq (by
        dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le, one_div_mul_eq_div])
private lemma prod_absMoment_le_of_sum_eq {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    {ι : Type*} [Fintype ι] {c : ι → ℕ} {N : ℕ} (hN : 1 ≤ N) (hsum : ∑ x : ι, c x = N) :
    ∏ x : ι, absMoment ξ P (c x) ≤ absMoment ξ P N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hle : ∀ x : ι, c x ≤ N := fun x ↦
    hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
  calc
    ∏ x : ι, absMoment ξ P (c x) ≤ ∏ x : ι, absMoment ξ P N ^ ((c x : ℝ) / (N : ℝ)) := by
      gcongr with x _
      · exact fun i _ ↦ absMoment_nonneg ξ P (c i)
      · exact absMoment_le_rpow_of_le hξ hN (hle x)
    _ = absMoment ξ P N := by
      have hw_sum : ∑ x : ι, (c x : ℝ) / (N : ℝ) = 1 := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hN_pos.ne']
      rcases eq_or_lt_of_le (absMoment_nonneg ξ P N) with hzero | hpos
      · rw [← hzero]
        have hex : ∃ x : ι, (c x : ℝ) / (N : ℝ) ≠ 0 := by
          by_contra! hall; have : ∑ x : ι, (c x : ℝ) / (N : ℝ) = 0 := by simp [hall]
          linarith
        obtain ⟨x₀, hx₀⟩ := hex; exact Finset.prod_eq_zero (Finset.mem_univ x₀) (Real.zero_rpow hx₀)
      · rw [← Real.rpow_sum_of_pos hpos, hw_sum, Real.rpow_one]
/-- Magnitude bound $|E(i, \alpha)| \le m_{2p}$ for $p \ge 1$ under an admissible base entry. -/
theorem norm_walkEntryMoment_le_absMoment {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {p m n : ℕ}
    (hp : 1 ≤ p) (i : Fin p → Fin n) (α : Fin p → Fin m) :
    ‖walkEntryMoment ξ P i α‖ ≤ absMoment ξ P (2 * p) := by
  rw [walkEntryMoment_eq_prod, ← Fintype.prod_prod_type (fun idx : Fin m × Fin n ↦
    ∫ ω, star (ξ ω) ^ downEdgeMult i α idx.1 idx.2 * ξ ω ^ upEdgeMult i α idx.1 idx.2 ∂P)]
  simp_rw [norm_prod]
  calc
    (∏ idx : Fin m × Fin n,
        ‖∫ ω, star (ξ ω) ^ downEdgeMult i α idx.1 idx.2 *
          ξ ω ^ upEdgeMult i α idx.1 idx.2 ∂P‖) ≤
        ∏ idx : Fin m × Fin n,
          absMoment ξ P (downEdgeMult i α idx.1 idx.2 + upEdgeMult i α idx.1 idx.2) := by
      gcongr with idx _; rw [absMoment_def]
      calc
        ‖∫ ω, star (ξ ω) ^ downEdgeMult i α idx.1 idx.2 *
            ξ ω ^ upEdgeMult i α idx.1 idx.2 ∂P‖ ≤
            ∫ ω, ‖star (ξ ω) ^ downEdgeMult i α idx.1 idx.2 *
              ξ ω ^ upEdgeMult i α idx.1 idx.2‖ ∂P := norm_integral_le_integral_norm _
        _ = ∫ ω, ‖ξ ω‖ ^ (downEdgeMult i α idx.1 idx.2 + upEdgeMult i α idx.1 idx.2) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [pow_add])
    _ ≤ absMoment ξ P (2 * p) := by
      refine prod_absMoment_le_of_sum_eq hξ (by omega) ?_; rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_add_distrib, sum_downEdgeMult_eq, sum_upEdgeMult_eq]; omega
/-- Cauchy--Schwarz / Jensen inequality $m_{2p}^2 \le m_{4p}$ for absolute moments on a
probability space. -/
theorem sq_absMoment_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) (p : ℕ) :
    absMoment ξ P (2 * p) ^ 2 ≤ absMoment ξ P (4 * p) := by
  let c := absMoment ξ P (2 * p)
  have hnonneg : 0 ≤ ∫ ω, (‖ξ ω‖ ^ (2 * p) - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : (fun ω ↦ (‖ξ ω‖ ^ (2 * p) - c) ^ 2) =
      fun ω ↦ (‖ξ ω‖ ^ (4 * p) - 2 * c * ‖ξ ω‖ ^ (2 * p)) + c ^ 2 := by
    ext ω
    have hpow : (‖ξ ω‖ ^ (2 * p)) ^ 2 = ‖ξ ω‖ ^ (4 * p) := by rw [← pow_mul]; congr 1; omega
    linarith [show (‖ξ ω‖ ^ (2 * p) - c) ^ 2 =
      (‖ξ ω‖ ^ (2 * p)) ^ 2 - 2 * c * ‖ξ ω‖ ^ (2 * p) + c ^ 2 by ring]
  have hint_sub : Integrable (fun ω ↦ ‖ξ ω‖ ^ (4 * p) - 2 * c * ‖ξ ω‖ ^ (2 * p)) P :=
    (hξ.integrable_norm_pow (4 * p)).sub ((hξ.integrable_norm_pow (2 * p)).const_mul _)
  rw [hexpand, integral_add hint_sub (integrable_const _),
    integral_sub (hξ.integrable_norm_pow (4 * p)) ((hξ.integrable_norm_pow (2 * p)).const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← absMoment_def,
    ← absMoment_def] at hnonneg
  dsimp only [c] at hnonneg; nlinarith
/-- Magnitude bound $|E'(i, \alpha; j, \beta)| \le m_{4p}$ for $p \ge 1$ under an admissible base
entry. -/
theorem norm_jointWalkEntryMoment_le_absMoment {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {p m n : ℕ}
    (hp : 1 ≤ p) (i : Fin p → Fin n) (α : Fin p → Fin m) (j : Fin p → Fin n)
    (β : Fin p → Fin m) : ‖jointWalkEntryMoment ξ P i α j β‖ ≤ absMoment ξ P (4 * p) := by
  rw [jointWalkEntryMoment_eq_prod, ← Fintype.prod_prod_type (fun idx : Fin m × Fin n ↦
    ∫ ω, star (ξ ω) ^ (downEdgeMult i α idx.1 idx.2 + downEdgeMult j β idx.1 idx.2) *
      ξ ω ^ (upEdgeMult i α idx.1 idx.2 + upEdgeMult j β idx.1 idx.2) ∂P)]
  simp_rw [norm_prod]
  calc
    (∏ idx : Fin m × Fin n,
        ‖∫ ω, star (ξ ω) ^ (downEdgeMult i α idx.1 idx.2 + downEdgeMult j β idx.1 idx.2) *
          ξ ω ^ (upEdgeMult i α idx.1 idx.2 + upEdgeMult j β idx.1 idx.2) ∂P‖) ≤
        ∏ idx : Fin m × Fin n, absMoment ξ P (joinedEdgeMult i α j β idx.1 idx.2) := by
      gcongr with idx _; rw [absMoment_def, joinedEdgeMult_def]
      calc
        ‖∫ ω, star (ξ ω) ^ (downEdgeMult i α idx.1 idx.2 + downEdgeMult j β idx.1 idx.2) *
            ξ ω ^ (upEdgeMult i α idx.1 idx.2 + upEdgeMult j β idx.1 idx.2) ∂P‖ ≤
            ∫ ω, ‖star (ξ ω) ^ (downEdgeMult i α idx.1 idx.2 + downEdgeMult j β idx.1 idx.2) *
              ξ ω ^ (upEdgeMult i α idx.1 idx.2 + upEdgeMult j β idx.1 idx.2)‖ ∂P :=
          norm_integral_le_integral_norm _
        _ = ∫ ω, ‖ξ ω‖ ^ ((downEdgeMult i α idx.1 idx.2 + downEdgeMult j β idx.1 idx.2) +
              (upEdgeMult i α idx.1 idx.2 + upEdgeMult j β idx.1 idx.2)) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [pow_add])
    _ ≤ absMoment ξ P (4 * p) := by
      refine prod_absMoment_le_of_sum_eq hξ (by omega) ?_
      rw [Fintype.sum_prod_type, sum_joinedEdgeMult_eq]
/-- Magnitude bound $|E(i, \alpha)\, E(j, \beta)| \le m_{4p}$ for $p \ge 1$ under an admissible
base entry. -/
theorem norm_walkEntryMoment_mul_le_absMoment {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {p m n : ℕ}
    (hp : 1 ≤ p) (i : Fin p → Fin n) (α : Fin p → Fin m) (j : Fin p → Fin n)
    (β : Fin p → Fin m) :
    ‖walkEntryMoment ξ P i α * walkEntryMoment ξ P j β‖ ≤ absMoment ξ P (4 * p) := by
  rw [norm_mul]
  calc
    ‖walkEntryMoment ξ P i α‖ * ‖walkEntryMoment ξ P j β‖ ≤
        absMoment ξ P (2 * p) * absMoment ξ P (2 * p) :=
      mul_le_mul (norm_walkEntryMoment_le_absMoment hξ hp i α)
        (norm_walkEntryMoment_le_absMoment hξ hp j β) (norm_nonneg _)
        (absMoment_nonneg ξ P (2 * p))
    _ = absMoment ξ P (2 * p) ^ 2 := (sq _).symm
    _ ≤ absMoment ξ P (4 * p) := sq_absMoment_two_mul_le hξ p
private lemma isCanonicalSeq_exists_le {r L : ℕ} {γ : Fin L → Fin r} (hγ : IsCanonicalSeq γ) :
    ∀ (u : Fin L) (c : Fin r), (c : ℕ) ≤ (γ u : ℕ) → ∃ w ≤ u, γ w = c := by
  suffices h : ∀ (m : ℕ) (hm : m < L) (c : Fin r),
      (c : ℕ) ≤ (γ ⟨m, hm⟩ : ℕ) → ∃ w ≤ (⟨m, hm⟩ : Fin L), γ w = c from
    fun u c hc ↦ h u.1 u.2 c hc
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm c hc; let u : Fin L := ⟨m, hm⟩
    by_cases hcu : c = γ u
    · exact ⟨u, le_rfl, hcu.symm⟩
    · have hlt : (c : ℕ) < (γ u : ℕ) := lt_of_le_of_ne hc fun hval ↦ hcu (Fin.ext hval)
      rcases (isCanonicalSeq_iff.mp hγ).2 u with h0 | ⟨v, hvu, hvle⟩
      · omega
      · have hcv : (c : ℕ) ≤ (γ ⟨v.1, v.2⟩ : ℕ) := by simp only [Fin.eta]; omega
        obtain ⟨w, hwu, rfl⟩ := ih v.1 hvu v.2 c hcv; exact ⟨w, hwu.trans hvu.le, rfl⟩
private lemma isCanonicalSeq_eq_of_eq_iff {r L : ℕ} {γ₀ γ₁ : Fin L → Fin r}
    (hγ₀ : IsCanonicalSeq γ₀) (hγ₁ : IsCanonicalSeq γ₁)
    (heq : ∀ u v : Fin L, γ₀ u = γ₀ v ↔ γ₁ u = γ₁ v) : γ₀ = γ₁ := by
  suffices h : ∀ (m : ℕ) (hm : m < L), γ₀ ⟨m, hm⟩ = γ₁ ⟨m, hm⟩ by funext u; exact h u.1 u.2
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm; let u : Fin L := ⟨m, hm⟩
    by_cases hex : ∃ v < u, γ₀ v = γ₀ u
    · obtain ⟨v, hvu, hv⟩ := hex
      exact hv.symm.trans ((ih v.1 hvu v.2).trans ((heq v u).mp hv))
    · push Not at hex
      have hex1 : ∀ v < u, γ₁ v ≠ γ₁ u := fun v hvu h1 ↦ hex v hvu ((heq v u).mpr h1)
      rcases lt_trichotomy (γ₀ u : ℕ) (γ₁ u : ℕ) with hlt | hval | hgt
      · obtain ⟨w, hwu, hw⟩ := isCanonicalSeq_exists_le hγ₁ u (γ₀ u) hlt.le
        rcases eq_or_lt_of_le hwu with rfl | hwlt
        · rw [hw] at hlt; exact absurd hlt (lt_irrefl _)
        · exact absurd ((ih w.1 hwlt w.2).trans hw) (hex w hwlt)
      · exact Fin.ext hval
      · obtain ⟨w, hwu, hw⟩ := isCanonicalSeq_exists_le hγ₀ u (γ₁ u) hgt.le
        rcases eq_or_lt_of_le hwu with rfl | hwlt
        · rw [hw] at hgt; exact absurd hgt (lt_irrefl _)
        · exact absurd ((ih w.1 hwlt w.2).symm.trans hw) (hex1 w hwlt)
private lemma sum_sSeqFinset_eq_sum_canonicalSeqFinset_embedding {M : Type*} [AddCommMonoid M]
    (r L N : ℕ) (f : (Fin L → Fin N) → M) : ∑ γ ∈ sSeqFinset r L N, f γ =
      ∑ γ₀ ∈ canonicalSeqFinset r L, ∑ φ : Fin r ↪ Fin N, f (embedSeq φ γ₀) := by
  rw [← Finset.sum_product']
  let S : Finset ((Fin L → Fin r) × (Fin r ↪ Fin N)) :=
    canonicalSeqFinset r L ×ˢ (Finset.univ : Finset (Fin r ↪ Fin N))
  refine (Finset.sum_nbij (i := fun p : (Fin L → Fin r) × (Fin r ↪ Fin N) ↦ embedSeq p.2 p.1)
    (s := S) (t := sSeqFinset r L N) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro ⟨γ₀, φ⟩ hp
    have hγ₀ : IsCanonicalSeq γ₀ := mem_canonicalSeqFinset.mp (Finset.mem_product.mp hp).1
    rw [mem_sSeqFinset, seqCard_def]
    have himg : Finset.univ.image (embedSeq φ γ₀) = Finset.univ.image φ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, embedSeq_apply]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨γ₀ u, hu⟩, fun ⟨a, ha⟩ ↦
        let ⟨u, hu⟩ := (isCanonicalSeq_iff.mp hγ₀).1 a; ⟨u, hu ▸ ha⟩⟩
    rw [himg, Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
  · intro ⟨γ₀, φ₀⟩ hp₀ ⟨γ₁, φ₁⟩ hp₁ heq; dsimp only at heq
    have hγ₀ : IsCanonicalSeq γ₀ := mem_canonicalSeqFinset.mp (Finset.mem_product.mp hp₀).1
    have hγ₁ : IsCanonicalSeq γ₁ := mem_canonicalSeqFinset.mp (Finset.mem_product.mp hp₁).1
    have hker : ∀ u v : Fin L, γ₀ u = γ₀ v ↔ γ₁ u = γ₁ v := fun u v ↦ by
      rw [← φ₀.injective.eq_iff, ← embedSeq_apply φ₀, ← embedSeq_apply φ₀, heq,
        embedSeq_apply, embedSeq_apply, φ₁.injective.eq_iff]
    have hγ_eq : γ₀ = γ₁ := isCanonicalSeq_eq_of_eq_iff hγ₀ hγ₁ hker; subst hγ_eq
    refine Prod.ext rfl (DFunLike.ext φ₀ φ₁ fun a ↦ ?_)
    obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp hγ₀).1 a
    simpa only [embedSeq_apply] using congrFun heq u
  · intro γ hγ
    have hr : #(Finset.univ.image γ) = r := by
      have hγ' := Finset.mem_coe.mp hγ; rwa [mem_sSeqFinset, seqCard_def] at hγ'
    let e : Fin #(Finset.univ.image γ) ≃ Fin r := finCongr hr
    let γ₀ : Fin L → Fin r := fun u ↦ e (canonicalizeSeq γ u)
    let φ : Fin r ↪ Fin N := e.symm.toEmbedding.trans (canonicalizeEmbedding γ)
    have hγ₀_can : IsCanonicalSeq γ₀ := by
      have hcan := isCanonicalSeq_iff.mp (isCanonicalSeq_canonicalizeSeq γ); rw [isCanonicalSeq_iff]
      refine ⟨e.surjective.comp hcan.1, fun u ↦ ?_⟩
      simpa only [γ₀, e, finCongr_apply, Fin.val_cast] using hcan.2 u
    refine ⟨(γ₀, φ), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨mem_canonicalSeqFinset.mpr hγ₀_can, Finset.mem_univ φ⟩), ?_⟩
    funext u; simp [embedSeq_apply, φ, γ₀, e]
private lemma card_sSeqFinset_eq (r L N : ℕ) :
    #(sSeqFinset r L N) = #(canonicalSeqFinset r L) * N.descFactorial r := by
  have h := sum_sSeqFinset_eq_sum_canonicalSeqFinset_embedding r L N (fun _ ↦ (1 : ℕ))
  simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h
private def pairIndexEquiv (p : ℕ) : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
  finSumFinEquiv.trans (finCongr (two_mul p).symm)
private def pairSeqEquiv (p : ℕ) (X : Type*) : (Fin (2 * p) → X) ≃ (Fin p → X) × (Fin p → X) :=
  (Equiv.arrowCongr (pairIndexEquiv p) (Equiv.refl X)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin p) (Fin p) X)
private lemma image_fst_union_image_snd_pairSeqEquiv {p : ℕ} {X : Type*} [DecidableEq X]
    (γ : Fin (2 * p) → X) :
    Finset.univ.image (pairSeqEquiv p X γ).1 ∪ Finset.univ.image (pairSeqEquiv p X γ).2 =
      Finset.univ.image γ := by
  ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨pairIndexEquiv p (Sum.inl t), rfl⟩
    · exact ⟨pairIndexEquiv p (Sum.inr t), rfl⟩
  · obtain ⟨s, rfl⟩ := (pairIndexEquiv p).surjective u
    rcases s with t | t
    · exact Or.inl ⟨t, hu⟩
    · exact Or.inr ⟨t, hu⟩
private lemma card_union_image_mem_Icc_of_not_disjoint {p m : ℕ} (hp : 1 ≤ p)
    {α β : Fin p → Fin m} (hndisj : ¬ Disjoint (Finset.univ.image α) (Finset.univ.image β)) :
    #(Finset.univ.image α ∪ Finset.univ.image β) ∈ Finset.Icc 1 (2 * p - 1) := by
  have h1 : 1 ≤ #(Finset.univ.image α ∪ Finset.univ.image β) :=
    Finset.card_pos.mpr ⟨α ⟨0, hp⟩, Finset.mem_union_left _
      (Finset.mem_image_of_mem α (Finset.mem_univ _))⟩
  obtain ⟨a₀, ha₀α, ha₀β⟩ := Finset.not_disjoint_iff.mp hndisj
  have hinter : 1 ≤ #(Finset.univ.image α ∩ Finset.univ.image β) :=
    Finset.card_pos.mpr ⟨a₀, Finset.mem_inter.mpr ⟨ha₀α, ha₀β⟩⟩
  have hα : #(Finset.univ.image α) ≤ p := Finset.card_image_le.trans (by simp)
  have hβ : #(Finset.univ.image β) ≤ p := Finset.card_image_le.trans (by simp)
  have hunion := Finset.card_union_add_card_inter (Finset.univ.image α) (Finset.univ.image β)
  exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
private lemma nat_pow_le_pow_of_one_le (n : ℕ) {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    n ^ r ≤ n ^ d := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [zero_pow (by omega), zero_pow (by omega)]
  · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn0) hrd
/-- Single-factor variance bound: for every $p \ge 1$
and admissible base entry $\xi$, there exists $C_p \ge 1$ depending only on $p$ and $m_{4p}$ such
that for all $n, m \in \mathbb{N}$ and all overlapping $\alpha, \beta \in [\,m\,]^p$ with $s$
combined distinct values,
$\|\sum_{i, j} E'(i, \alpha; j, \beta)\| + \|S_n(\alpha)\, S_n(\beta)\| \le C_p n^{2p+1-s}$. -/
theorem exists_norm_sum_jointWalkEntryMoment_add_le {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {p : ℕ}
    (hp : 1 ≤ p) : ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ (n m : ℕ) (α β : Fin p → Fin m),
      ¬ Disjoint (Finset.univ.image α) (Finset.univ.image β) →
        ‖∑ i : Fin p → Fin n, ∑ j : Fin p → Fin n, jointWalkEntryMoment ξ P i α j β‖ +
          ‖singleFactorMoment ξ P n α * singleFactorMoment ξ P n β‖ ≤
          C_p * (n : ℝ) ^ (2 * p + 1 - #(Finset.univ.image α ∪ Finset.univ.image β)) := by
  let K_p : ℝ := ∑ r ∈ Finset.Icc 1 (2 * p), (#(canonicalSeqFinset r (2 * p)) : ℝ)
  let C_p : ℝ := max 1 (2 * absMoment ξ P (4 * p) * K_p)
  refine ⟨C_p, le_max_left _ _, fun n m α β hndisj ↦ ?_⟩
  let s := #(Finset.univ.image α ∪ Finset.univ.image β)
  have hs_ge1 : 1 ≤ s := (Finset.mem_Icc.mp (card_union_image_mem_Icc_of_not_disjoint hp hndisj)).1
  rw [singleFactorMoment_eq_sum_walkEntryMoment hξ hp α,
    singleFactorMoment_eq_sum_walkEntryMoment hξ hp β, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let F : (Fin p → Fin n) × (Fin p → Fin n) → ℝ := fun ij ↦
    ‖jointWalkEntryMoment ξ P ij.1 α ij.2 β‖ +
      ‖walkEntryMoment ξ P ij.1 α * walkEntryMoment ξ P ij.2 β‖
  have htri : ‖∑ i : Fin p → Fin n, ∑ j : Fin p → Fin n, jointWalkEntryMoment ξ P i α j β‖ +
      ‖∑ i : Fin p → Fin n, ∑ j : Fin p → Fin n,
        walkEntryMoment ξ P i α * walkEntryMoment ξ P j β‖ ≤
      ∑ ij : (Fin p → Fin n) × (Fin p → Fin n), F ij := by
    refine (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))).trans (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
    exact (Fintype.sum_prod_type F).symm
  let T : Finset (Fin (2 * p) → Fin n) :=
    Finset.univ.filter fun γ ↦ #(Finset.univ.image γ) ∈ Finset.Icc 1 (2 * p + 1 - s)
  have hsum_pair : ∑ ij : (Fin p → Fin n) × (Fin p → Fin n), F ij ≤
      (2 * absMoment ξ P (4 * p)) * (#T : ℝ) := by
    rw [← (pairSeqEquiv p (Fin n)).sum_comp]
    have hsub : ∑ γ : Fin (2 * p) → Fin n, F (pairSeqEquiv p (Fin n) γ) =
        ∑ γ ∈ T, F (pairSeqEquiv p (Fin n) γ) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun γ _ hγ ↦ ?_).symm
      by_contra hnz_sum
      have hnz : jointWalkEntryMoment ξ P (pairSeqEquiv p (Fin n) γ).1 α
          (pairSeqEquiv p (Fin n) γ).2 β ≠ 0 ∨
          walkEntryMoment ξ P (pairSeqEquiv p (Fin n) γ).1 α *
            walkEntryMoment ξ P (pairSeqEquiv p (Fin n) γ).2 β ≠ 0 := by
        by_contra! hall; dsimp only [F] at hnz_sum
        rw [hall.1, hall.2, norm_zero, add_zero] at hnz_sum; exact hnz_sum rfl
      have hr_bound := card_union_image_add_le_two_mul_add_one hξ hp hndisj hnz
      rw [image_fst_union_image_snd_pairSeqEquiv] at hr_bound
      have hr_ge1 : 1 ≤ #(Finset.univ.image γ) := Finset.card_pos.mpr
        ⟨γ ⟨0, by omega⟩, Finset.mem_image_of_mem γ (Finset.mem_univ _)⟩
      exact hγ (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, Finset.mem_Icc.mpr ⟨hr_ge1, by omega⟩⟩)
    rw [hsub]
    calc
      ∑ γ ∈ T, F (pairSeqEquiv p (Fin n) γ) ≤ ∑ _γ ∈ T, (2 * absMoment ξ P (4 * p)) := by
        refine Finset.sum_le_sum fun γ _ ↦ ?_
        have h1 := norm_jointWalkEntryMoment_le_absMoment hξ hp
          (pairSeqEquiv p (Fin n) γ).1 α (pairSeqEquiv p (Fin n) γ).2 β
        have h2 := norm_walkEntryMoment_mul_le_absMoment hξ hp
          (pairSeqEquiv p (Fin n) γ).1 α (pairSeqEquiv p (Fin n) γ).2 β
        dsimp only [F]; linarith
      _ = (2 * absMoment ξ P (4 * p)) * (#T : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_T : (#T : ℝ) ≤ K_p * (n : ℝ) ^ (2 * p + 1 - s) := by
    have hT_eq : T = (Finset.Icc 1 (2 * p + 1 - s)).biUnion fun r ↦ sSeqFinset r (2 * p) n := by
      ext γ; simp [T, mem_sSeqFinset, seqCard_def]
    have hdisj_T : ((Finset.Icc 1 (2 * p + 1 - s) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        fun r ↦ sSeqFinset r (2 * p) n := by
      intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      exact fun γ h₁ h₂ ↦ hne ((mem_sSeqFinset.mp h₁).symm.trans (mem_sSeqFinset.mp h₂))
    have hnat : #T ≤ (∑ r ∈ Finset.Icc 1 (2 * p), #(canonicalSeqFinset r (2 * p))) *
        n ^ (2 * p + 1 - s) := by
      rw [hT_eq, Finset.card_biUnion hdisj_T]
      calc
        ∑ r ∈ Finset.Icc 1 (2 * p + 1 - s), #(sSeqFinset r (2 * p) n) =
            ∑ r ∈ Finset.Icc 1 (2 * p + 1 - s),
              #(canonicalSeqFinset r (2 * p)) * n.descFactorial r :=
          Finset.sum_congr rfl fun r _ ↦ card_sSeqFinset_eq r (2 * p) n
        _ ≤ ∑ r ∈ Finset.Icc 1 (2 * p + 1 - s),
              #(canonicalSeqFinset r (2 * p)) * n ^ (2 * p + 1 - s) :=
          Finset.sum_le_sum fun r hr ↦ Nat.mul_le_mul_left _
            ((Nat.descFactorial_le_pow n r).trans
              (nat_pow_le_pow_of_one_le n (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2))
        _ = (∑ r ∈ Finset.Icc 1 (2 * p + 1 - s), #(canonicalSeqFinset r (2 * p))) *
              n ^ (2 * p + 1 - s) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ r ∈ Finset.Icc 1 (2 * p), #(canonicalSeqFinset r (2 * p))) *
              n ^ (2 * p + 1 - s) :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset fun r hr ↦ Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans (by omega)⟩)
    have hreal : (#T : ℝ) ≤ ((∑ r ∈ Finset.Icc 1 (2 * p), #(canonicalSeqFinset r (2 * p))) *
        n ^ (2 * p + 1 - s) : ℕ) := by exact_mod_cast hnat
    simpa [K_p] using hreal
  calc
    ‖∑ i, ∑ j, jointWalkEntryMoment ξ P i α j β‖ +
        ‖∑ i, ∑ j, walkEntryMoment ξ P i α * walkEntryMoment ξ P j β‖ ≤
        (2 * absMoment ξ P (4 * p)) * (#T : ℝ) := htri.trans hsum_pair
    _ ≤ (2 * absMoment ξ P (4 * p)) * (K_p * (n : ℝ) ^ (2 * p + 1 - s)) :=
      mul_le_mul_of_nonneg_left hcard_T (mul_nonneg zero_le_two (absMoment_nonneg ξ P (4 * p)))
    _ = (2 * absMoment ξ P (4 * p) * K_p) * (n : ℝ) ^ (2 * p + 1 - s) := by ring
    _ ≤ C_p * (n : ℝ) ^ (2 * p + 1 - s) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end SingleFactorBound

section VarianceBound

private lemma holderTriple_two_mul_nat (q : ℕ) :
    ENNReal.HolderTriple ((2 * q : ℕ) : ℝ≥0∞) ((2 * q : ℕ) : ℝ≥0∞) ((q : ℕ) : ℝ≥0∞) where
  inv_add_inv_eq_inv := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
private lemma memLp_all_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℂ}
    (hf : ∀ q : ℕ, 1 ≤ q → MemLp f q P) (hg : ∀ q : ℕ, 1 ≤ q → MemLp g q P) :
    ∀ q : ℕ, 1 ≤ q → MemLp (fun ω ↦ f ω * g ω) q P := fun q hq ↦ by
  have := holderTriple_two_mul_nat q
  exact (hf (2 * q) (by omega)).fun_mul (hg (2 * q) (by omega))
private lemma memLp_all_finsetProd {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, ∀ q : ℕ, 1 ≤ q → MemLp (f i) q P) :
    ∀ q : ℕ, 1 ≤ q → MemLp (fun ω ↦ ∏ i ∈ s, f i ω) q P := by
  classical
  induction s using Finset.induction_on with
  | empty => intro q _; simpa using memLp_const (1 : ℂ)
  | @insert a s ha ih =>
    intro q hq; simp_rw [Finset.prod_insert ha]
    exact memLp_all_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) q hq
private lemma memLp_all_tensorSampleCov_pow_entry {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {n k m : ℕ}
    (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ} (hy : IsIIDBaseCopyFamily ξ y P) :
    ∀ (p : ℕ) (i j : Fin k → Fin n) (q : ℕ), 1 ≤ q →
      MemLp (fun ω ↦ (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p) i j) q P := by
  have hy_lp : ∀ α l b (q : ℕ), 1 ≤ q → MemLp (y α l b) q P := fun α l b q hq ↦
    (hy.ident α l b).symm.memLp_snd (hξ.memLp q hq)
  have hvec : ∀ α (u : Fin k → Fin n) (q : ℕ), 1 ≤ q →
      MemLp (fun ω ↦ tensorFoldVec (fun l b ↦ y α l b ω) u) q P := fun α u q hq ↦ by
    simp_rw [tensorFoldVec_apply]
    exact memLp_all_finsetProd Finset.univ (fun l _ ↦ hy_lp α l (u l)) q hq
  have hM : ∀ (i j : Fin k → Fin n) (q : ℕ), 1 ≤ q →
      MemLp (fun ω ↦ tensorSampleCov τ (fun α l b ↦ y α l b ω) i j) q P := fun i j q hq ↦ by
    simp_rw [tensorSampleCov_apply]
    refine memLp_finsetSum Finset.univ fun α _ ↦
      (memLp_all_mul (hvec α i) (fun q' hq' ↦ ?_) q hq).const_mul (τ α : ℂ)
    exact Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hvec α j q' hq')
  intro p; induction p with
  | zero =>
    intro i j q _; by_cases hij : i = j
    · subst hij; simpa using memLp_const (1 : ℂ)
    · simp [hij]
  | succ p ih =>
    intro i j q hq; simp_rw [pow_succ, Matrix.mul_apply]
    exact memLp_finsetSum Finset.univ fun u _ ↦ memLp_all_mul (ih i u) (hM u j) q hq
/-- Under an i.i.d. admissible base copy family, $n^{-k}\, \mathrm{Re}(\mathrm{Tr}\, M_{n,k,m}^p)$
belongs to $L^2(P)$. -/
theorem memLp_two_trace_tensorSampleCov_pow {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {n k m p : ℕ}
    (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ} (hy : IsIIDBaseCopyFamily ξ y P) :
    MemLp (fun ω ↦ (1 / (n : ℝ) ^ k) *
      ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re) 2 P := by
  have htr : MemLp (fun ω ↦ (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace) (2 : ℕ) P := by
    simp_rw [Matrix.trace, Matrix.diag_apply]
    exact memLp_finsetSum Finset.univ fun i _ ↦
      memLp_all_tensorSampleCov_pow_entry hξ τ hy p i i 2 (by omega)
  exact (Complex.reCLM.comp_memLp' htr).const_mul (1 / (n : ℝ) ^ k)
/-- Exact variance expansion for
$n^{-k}\, \mathrm{Tr}\, M_{n,k,m}^p$ with $p \ge 1$ under an i.i.d. admissible base copy family. -/
theorem coe_variance_trace_tensorSampleCov_pow_eq_sum {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {n k m p : ℕ}
    (hp : 1 ≤ p) (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ}
    (hy : IsIIDBaseCopyFamily ξ y P) :
    ((ProbabilityTheory.variance
        (fun ω ↦ (1 / (n : ℝ) ^ k) *
          ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re) P : ℝ) : ℂ) =
      (1 / (n : ℂ) ^ (2 * k)) * ∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m,
        (∏ t : Fin p, (τ (α t) * τ (β t) : ℂ)) *
          ((∑ i : Fin p → Fin n, ∑ j : Fin p → Fin n, jointWalkEntryMoment ξ P i α j β) ^ k -
            (singleFactorMoment ξ P n α * singleFactorMoment ξ P n β) ^ k) := by
  let X : Ω → ℝ := fun ω ↦
    (1 / (n : ℝ) ^ k) * ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re
  have hX_lp : MemLp X 2 P := memLp_two_trace_tensorSampleCov_pow hξ τ hy
  rw [ProbabilityTheory.variance_eq_sub hX_lp, Complex.ofReal_sub, Complex.ofReal_pow]
  have hcoe_X : ∀ ω, ((X ω : ℝ) : ℂ) =
      (1 / (n : ℂ) ^ k) * (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace := fun ω ↦ by
    simp only [X, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_natCast, coe_re_trace_tensorSampleCov_pow]
  have hpref : (1 / (n : ℂ) ^ k) ^ 2 = 1 / (n : ℂ) ^ (2 * k) := by
    rw [one_div, one_div, inv_pow, ← pow_mul, mul_comm k 2]
  have hint1 : ((∫ ω, X ω ∂P : ℝ) : ℂ) = (1 / (n : ℂ) ^ k) *
      ∑ α : Fin p → Fin m, (∏ t : Fin p, (τ (α t) : ℂ)) * (singleFactorMoment ξ P n α) ^ k := by
    rw [← integral_complex_ofReal]
    simp_rw [hcoe_X, integral_const_mul,
      integral_trace_tensorSampleCov_pow_eq_sum_singleFactorMoment hξ hp τ hy]
  have hint2 : ((∫ ω, (X ^ 2) ω ∂P : ℝ) : ℂ) = (1 / (n : ℂ) ^ (2 * k)) *
      ∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m, (∏ t : Fin p, (τ (α t) * τ (β t) : ℂ)) *
        (∑ i : Fin p → Fin n, ∑ j : Fin p → Fin n, jointWalkEntryMoment ξ P i α j β) ^ k := by
    rw [← integral_complex_ofReal]
    have hsq : ∀ ω, (((X ^ 2) ω : ℝ) : ℂ) = (1 / (n : ℂ) ^ (2 * k)) *
        ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace *
          (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace) := fun ω ↦ by
      rw [Pi.pow_apply, Complex.ofReal_pow, hcoe_X, mul_pow, hpref, sq]
    simp_rw [hsq, integral_const_mul, integral_trace_tensorSampleCov_pow_mul_self_eq_sum hξ hp τ hy]
  rw [hint2, hint1]
  have hsq_sum : ((1 / (n : ℂ) ^ k) * ∑ α : Fin p → Fin m,
      (∏ t : Fin p, (τ (α t) : ℂ)) * (singleFactorMoment ξ P n α) ^ k) ^ 2 =
      (1 / (n : ℂ) ^ (2 * k)) * ∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m,
        (∏ t : Fin p, (τ (α t) * τ (β t) : ℂ)) *
          (singleFactorMoment ξ P n α * singleFactorMoment ξ P n β) ^ k := by
    rw [mul_pow, hpref, sq (∑ α : Fin p → Fin m, _), Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    calc
      (∏ t, (τ (α t) : ℂ)) * singleFactorMoment ξ P n α ^ k *
          ((∏ t, (τ (β t) : ℂ)) * singleFactorMoment ξ P n β ^ k) =
          ((∏ t, (τ (α t) : ℂ)) * ∏ t, (τ (β t) : ℂ)) *
            (singleFactorMoment ξ P n α ^ k * singleFactorMoment ξ P n β ^ k) := by ring
      _ = (∏ t : Fin p, (τ (α t) * τ (β t) : ℂ)) *
            (singleFactorMoment ξ P n α * singleFactorMoment ξ P n β) ^ k := by
        rw [← Finset.prod_mul_distrib, mul_pow]
  rw [hsq_sum, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ ↦ (mul_sub _ _ _).symm
/-- Weight-sum bound over injective embeddings: for
nonnegative weights $\tau$, summing $\prod_{t} \tau_{\varphi(\gamma_t)}$ over all embeddings
$\varphi : \mathrm{Fin}\, s \hookrightarrow \mathrm{Fin}\, m$ is bounded by
$\prod_{a=1}^s \sum_{j < m} \tau_j^{\deg_a(\gamma)}$. -/
theorem sum_embedding_prod_pow_seqDeg_le {s L m : ℕ} {τ : ℕ → ℝ} (hτ : ∀ j : ℕ, 0 ≤ τ j)
    (γ : Fin L → Fin s) : (∑ φ : Fin s ↪ Fin m, ∏ u : Fin L, τ (φ (γ u))) ≤
      ∏ a : Fin s, ∑ j ∈ Finset.range m, τ j ^ seqDeg a γ := by
  have hfiber : ∀ f : Fin s → Fin m,
      (∏ u : Fin L, τ (f (γ u))) = ∏ a : Fin s, τ (f a) ^ seqDeg a γ := fun f ↦ by
    rw [← Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin L))) γ (fun u ↦ τ (f (γ u)))]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hcon : (∏ u ∈ Finset.univ.filter (fun u ↦ γ u = a), τ (f (γ u))) =
        ∏ _u ∈ Finset.univ.filter (fun u ↦ γ u = a), τ (f a) :=
      Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    rw [hcon, Finset.prod_const, seqDeg_def]
  simp_rw [hfiber]
  let emb : (Fin s ↪ Fin m) ↪ (Fin s → Fin m) := ⟨fun φ ↦ ⇑φ, DFunLike.coe_injective⟩
  calc
    (∑ φ : Fin s ↪ Fin m, ∏ a : Fin s, τ (φ a) ^ seqDeg a γ) =
        ∑ f ∈ (Finset.univ : Finset (Fin s ↪ Fin m)).map emb, ∏ a : Fin s, τ (f a) ^ seqDeg a γ :=
      (Finset.sum_map Finset.univ emb
        (fun f : Fin s → Fin m ↦ ∏ a : Fin s, τ (f a) ^ seqDeg a γ)).symm
    _ ≤ ∑ f : Fin s → Fin m, ∏ a : Fin s, τ (f a) ^ seqDeg a γ :=
      Finset.sum_le_univ_sum_of_nonneg fun f ↦ Finset.prod_nonneg fun a _ ↦ pow_nonneg (hτ _) _
    _ = ∏ a : Fin s, ∑ j : Fin m, τ j ^ seqDeg a γ :=
      (Fintype.prod_sum fun (a : Fin s) (j : Fin m) ↦ τ j ^ seqDeg a γ).symm
    _ = ∏ a : Fin s, ∑ j ∈ Finset.range m, τ j ^ seqDeg a γ :=
      Finset.prod_congr rfl fun a _ ↦ Fin.sum_univ_eq_sum_range (fun j ↦ τ j ^ seqDeg a γ) m
private lemma add_pow_le_pow_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ {k : ℕ}, 1 ≤ k → a ^ k + b ^ k ≤ (a + b) ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := add_pow_le_pow_add ha hb (Nat.le_add_left 1 k)
      calc
        a ^ (k + 2) + b ^ (k + 2) ≤
            a ^ (k + 2) + b ^ (k + 2) + (a * b ^ (k + 1) + b * a ^ (k + 1)) :=
          le_add_of_nonneg_right (by positivity)
        _ = (a + b) * (a ^ (k + 1) + b ^ (k + 1)) := by ring
        _ ≤ (a + b) * (a + b) ^ (k + 1) := mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
        _ = (a + b) ^ (k + 2) := (pow_succ' (a + b) (k + 1)).symm
private lemma norm_pow_sub_pow_le_add_norm_pow (A B : ℂ) (k : ℕ) :
    ‖A ^ k - B ^ k‖ ≤ (‖A‖ + ‖B‖) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact (norm_sub_le _ _).trans (by
      rw [norm_pow, norm_pow]
      exact add_pow_le_pow_add (norm_nonneg A) (norm_nonneg B) (Nat.pos_of_ne_zero hk))
private lemma prod_mul_pairSeqEquiv {p : ℕ} {X R : Type*} [CommMonoid R] (f : X → R)
    (γ : Fin (2 * p) → X) :
    (∏ t : Fin p, f ((pairSeqEquiv p X γ).1 t) * f ((pairSeqEquiv p X γ).2 t)) =
      ∏ u : Fin (2 * p), f (γ u) := by
  rw [Finset.prod_mul_distrib]
  have hsum := (Fintype.prod_sum_type fun s : Fin p ⊕ Fin p ↦ f (γ (pairIndexEquiv p s))).symm
  dsimp only [pairSeqEquiv] at *
  exact hsum.trans (Fintype.prod_equiv (pairIndexEquiv p)
    (fun s ↦ f (γ (pairIndexEquiv p s))) (fun u ↦ f (γ u)) fun _ ↦ rfl)
private lemma variance_trace_tensorSampleCov_pow_le_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℂ} (hξ : IsAdmissibleBaseEntry ξ P)
    {τ : ℕ → ℝ} (hτ : ∀ j : ℕ, 0 ≤ τ j) {n : ℕ+} {k m p : ℕ} (hm1 : 1 ≤ m) (hp : 1 ≤ p)
    {y : Fin m → Fin k → Fin n → Ω → ℂ} (hy : IsIIDBaseCopyFamily ξ y P)
    {C₁ : ℝ} (hC₁_ge1 : 1 ≤ C₁) (hC₁_bound : ∀ (n' m' : ℕ) (α β : Fin p → Fin m'),
      ¬ Disjoint (Finset.univ.image α) (Finset.univ.image β) →
        ‖∑ i : Fin p → Fin n', ∑ j : Fin p → Fin n', jointWalkEntryMoment ξ P i α j β‖ +
          ‖singleFactorMoment ξ P n' α * singleFactorMoment ξ P n' β‖ ≤
          C₁ * (n' : ℝ) ^ (2 * p + 1 - #(Finset.univ.image α ∪ Finset.univ.image β))) :
    ProbabilityTheory.variance (fun ω ↦ (1 / ((n : ℕ) : ℝ) ^ k) *
        ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re) P ≤
      C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k) *
        ∑ s ∈ Finset.Icc 1 (2 * p - 1), ((m : ℝ) / ((n : ℕ) : ℝ) ^ k) ^ s *
          ∑ γ₀ ∈ canonicalSeqFinset s (2 * p),
            ∏ a : Fin s, ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ seqDeg a γ₀) := by
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  let V := ProbabilityTheory.variance
    (fun ω ↦ (1 / ((n : ℕ) : ℝ) ^ k) * ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re) P
  have hV_eq_norm : V = ‖((V : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (ProbabilityTheory.variance_nonneg _ _)]
  change V ≤ _; rw [hV_eq_norm, coe_variance_trace_tensorSampleCov_pow_eq_sum hξ hp τ hy, norm_mul]
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hpref_norm : ‖(1 / ((n : ℕ) : ℂ) ^ (2 * k))‖ = 1 / ((n : ℕ) : ℝ) ^ (2 * k) := by
    rw [one_div, norm_inv, norm_pow, Complex.norm_natCast, one_div]
  rw [hpref_norm]
  let Term : (Fin p → Fin m) × (Fin p → Fin m) → ℂ := fun αβ ↦
    (∏ t : Fin p, (τ (αβ.1 t) * τ (αβ.2 t) : ℂ)) *
      ((∑ i : Fin p → Fin n, ∑ j : Fin p → Fin n, jointWalkEntryMoment ξ P i αβ.1 j αβ.2) ^ k -
        (singleFactorMoment ξ P n αβ.1 * singleFactorMoment ξ P n αβ.2) ^ k)
  let Overlap : Finset (Fin (2 * p) → Fin m) := Finset.univ.filter fun γ ↦
    ¬ Disjoint (Finset.univ.image (pairSeqEquiv p (Fin m) γ).1)
      (Finset.univ.image (pairSeqEquiv p (Fin m) γ).2)
  have hsum_eq : (∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m, Term (α, β)) =
      ∑ γ ∈ Overlap, Term (pairSeqEquiv p (Fin m) γ) := by
    rw [← Fintype.sum_prod_type', ← (pairSeqEquiv p (Fin m)).sum_comp]
    refine (Finset.sum_subset (Finset.subset_univ _) fun γ _ hγ ↦ ?_).symm
    have hdisj : Disjoint (Finset.univ.image (pairSeqEquiv p (Fin m) γ).1)
        (Finset.univ.image (pairSeqEquiv p (Fin m) γ).2) := by simpa [Overlap] using hγ
    simp only [Term, sum_jointWalkEntryMoment_eq_mul_singleFactorMoment_of_disjoint hξ hp _ _ hdisj,
      sub_self, mul_zero]
  have hpart : Overlap = (Finset.Icc 1 (2 * p - 1)).biUnion fun s ↦
      (sSeqFinset s (2 * p) m).filter fun γ ↦ γ ∈ Overlap := by
    ext γ; simp only [Finset.mem_biUnion, Finset.mem_filter, mem_sSeqFinset, seqCard_def]
    refine ⟨fun hγ ↦ ⟨#(Finset.univ.image γ), ?_, rfl, hγ⟩, fun ⟨_, _, _, hγ⟩ ↦ hγ⟩
    simpa only [image_fst_union_image_snd_pairSeqEquiv] using
      card_union_image_mem_Icc_of_not_disjoint hp (Finset.mem_filter.mp hγ).2
  have hdisj_s : ((Finset.Icc 1 (2 * p - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun s ↦ (sSeqFinset s (2 * p) m).filter fun γ ↦ γ ∈ Overlap := by
    intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    exact fun γ h₁ h₂ ↦ hne ((mem_sSeqFinset.mp (Finset.mem_filter.mp h₁).1).symm.trans
      (mem_sSeqFinset.mp (Finset.mem_filter.mp h₂).1))
  have hnorm_sum : ‖∑ α : Fin p → Fin m, ∑ β : Fin p → Fin m, Term (α, β)‖ ≤
      ∑ s ∈ Finset.Icc 1 (2 * p - 1), C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p + 1 - s) * k) * (m : ℝ) ^ s *
        ∑ γ₀ ∈ canonicalSeqFinset s (2 * p),
          ∏ a : Fin s, ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ seqDeg a γ₀) := by
    rw [hsum_eq, hpart, Finset.sum_biUnion hdisj_s]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ (norm_sum_le _ _).trans ?_)
    have hterm_le : ∀ γ ∈ (sSeqFinset s (2 * p) m).filter (fun γ ↦ γ ∈ Overlap),
        ‖Term (pairSeqEquiv p (Fin m) γ)‖ ≤
          (∏ u : Fin (2 * p), τ (γ u)) * (C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p + 1 - s) * k)) := by
      intro γ hγ
      have hs_eq : #(Finset.univ.image γ) = s := by
        have := (Finset.mem_filter.mp hγ).1; rwa [mem_sSeqFinset, seqCard_def] at this
      have hnd := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).2).2
      dsimp only [Term]; rw [norm_mul]
      have hwt_norm : ‖∏ t : Fin p, (τ ((pairSeqEquiv p (Fin m) γ).1 t) *
          τ ((pairSeqEquiv p (Fin m) γ).2 t) : ℂ)‖ = ∏ u : Fin (2 * p), τ (γ u) := by
        have hcast : (∏ t : Fin p, (τ ((pairSeqEquiv p (Fin m) γ).1 t) *
            τ ((pairSeqEquiv p (Fin m) γ).2 t) : ℂ)) =
            (((∏ u : Fin (2 * p), τ (γ u)) : ℝ) : ℂ) := by
          rw [← prod_mul_pairSeqEquiv (fun x : Fin m ↦ τ x) γ]; push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hτ _)]
      rw [hwt_norm]; refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ hτ _)
      have hdiff := norm_pow_sub_pow_le_add_norm_pow
        (∑ i : Fin p → Fin n, ∑ j : Fin p → Fin n, jointWalkEntryMoment ξ P i
          (pairSeqEquiv p (Fin m) γ).1 j (pairSeqEquiv p (Fin m) γ).2)
        (singleFactorMoment ξ P n (pairSeqEquiv p (Fin m) γ).1 *
          singleFactorMoment ξ P n (pairSeqEquiv p (Fin m) γ).2) k
      have hsf := hC₁_bound n m (pairSeqEquiv p (Fin m) γ).1 (pairSeqEquiv p (Fin m) γ).2 hnd
      rw [image_fst_union_image_snd_pairSeqEquiv, hs_eq] at hsf
      exact (hdiff.trans (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsf
        k)).trans_eq (by rw [mul_pow, ← pow_mul])
    calc
      ∑ γ ∈ (sSeqFinset s (2 * p) m).filter (fun γ ↦ γ ∈ Overlap),
          ‖Term (pairSeqEquiv p (Fin m) γ)‖ ≤
          ∑ γ ∈ sSeqFinset s (2 * p) m,
            (∏ u : Fin (2 * p), τ (γ u)) * (C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p + 1 - s) * k)) :=
        (Finset.sum_le_sum hterm_le).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
            mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hτ _) (by positivity))
      _ = C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p + 1 - s) * k) *
            ∑ γ₀ ∈ canonicalSeqFinset s (2 * p),
              ∑ φ : Fin s ↪ Fin m, ∏ u : Fin (2 * p), τ (φ (γ₀ u)) := by
        rw [← Finset.sum_mul, mul_comm, sum_sSeqFinset_eq_sum_canonicalSeqFinset_embedding]
        simp_rw [embedSeq_apply]
      _ ≤ C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p + 1 - s) * k) * ∑ γ₀ ∈ canonicalSeqFinset s (2 * p),
            ∏ a : Fin s, ∑ j ∈ Finset.range m, τ j ^ seqDeg a γ₀ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun γ₀ _ ↦
          sum_embedding_prod_pow_seqDeg_le hτ γ₀) (by positivity)
      _ = C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p + 1 - s) * k) * (m : ℝ) ^ s *
            ∑ γ₀ ∈ canonicalSeqFinset s (2 * p),
              ∏ a : Fin s, ((1 / (m : ℝ)) * ∑ j ∈ Finset.range m, τ j ^ seqDeg a γ₀) := by
        rw [mul_assoc (C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p + 1 - s) * k)) ((m : ℝ) ^ s)]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
        have hms : (m : ℝ) ^ s = ∏ _a : Fin s, (m : ℝ) := by simp
        rw [hms, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun a _ ↦ by
          rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul]
  refine (mul_le_mul_of_nonneg_left hnorm_sum (by positivity)).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ 2 * p - 1 := (Finset.mem_Icc.mp hs).2
  have hexp_eq : (2 * p + 1 - s) * k = 2 * k + ((2 * p - 1) * k - s * k) := by
    have : (2 * p + 1 - s) = 2 + (2 * p - 1 - s) := by omega
    rw [this, add_mul, Nat.sub_mul]
  have hsk_le : s * k ≤ (2 * p - 1) * k := Nat.mul_le_mul_right k hs_le
  have hpow_split : ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k) =
      ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k - s * k) * ((n : ℕ) : ℝ) ^ (s * k) := by
    rw [← pow_add, Nat.sub_add_cancel hsk_le]
  have hscale : (1 / ((n : ℕ) : ℝ) ^ (2 * k)) *
      (C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p + 1 - s) * k) * (m : ℝ) ^ s) =
      C₁ ^ k * ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k) * ((m : ℝ) / ((n : ℕ) : ℝ) ^ k) ^ s := by
    rw [div_pow, ← pow_mul (a := ((n : ℕ) : ℝ)) k s, mul_comm k s, hexp_eq,
      pow_add ((n : ℕ) : ℝ) (2 * k), hpow_split]
    have hnk_ne : ((n : ℕ) : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hn_pos.ne'
    have hsk_ne : ((n : ℕ) : ℝ) ^ (s * k) ≠ 0 := pow_ne_zero _ hn_pos.ne'
    field_simp [hnk_ne, hsk_ne]
  rw [← mul_assoc (1 / ((n : ℕ) : ℝ) ^ (2 * k)), hscale, mul_assoc]
/-- Asymptotic variance estimate for unnormalized tensor sample covariance matrices: under an
admissible base entry, asymptotic dimension ratio $m(n)/n^{k(n)} \to c \in (0, \infty)$, and
convergent nonnegative weight moments, for every $p \ge 1$ there exists $C_p \ge 1$ such that
eventually $\mathrm{Var}(n^{-k} \mathrm{Tr}\, M_{n,k,m}^p) \le C_p^k n^{(2p-1)k}$. -/
theorem exists_variance_trace_tensorSampleCov_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℂ} (hξ : IsAdmissibleBaseEntry ξ P)
    {k m : ℕ+ → ℕ} {c : ℝ} (hreg : IsAsymptoticTensorRegime k m c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau)
    {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ᶠ n : ℕ+ in Filter.atTop,
      ProbabilityTheory.variance (fun ω ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) P ≤
        C_p ^ k n * ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k n) := by
  obtain ⟨C₁, hC₁_ge1, hC₁_bound⟩ := exists_norm_sum_jointWalkEntryMoment_add_le hξ hp
  let B_p : ℝ := max 1 (∑ s ∈ Finset.Icc 1 (2 * p - 1), (c + 1) ^ s *
    ∑ γ₀ ∈ canonicalSeqFinset s (2 * p), ∏ a : Fin s, (mTau (seqDeg a γ₀) + 1))
  have hB_ge1 : 1 ≤ B_p := le_max_left _ _
  refine ⟨C₁ * B_p, one_le_mul_of_one_le_of_one_le hC₁_ge1 hB_ge1, ?_⟩
  have hev_k : ∀ᶠ n : ℕ+ in Filter.atTop, 1 ≤ k n :=
    hreg.tendsto_k.eventually (Filter.eventually_ge_atTop 1)
  have hev_m : ∀ᶠ n : ℕ+ in Filter.atTop, 1 ≤ m n :=
    hreg.tendsto_m.eventually (Filter.eventually_ge_atTop 1)
  have hev_ratio : ∀ᶠ n : ℕ+ in Filter.atTop, (m n : ℝ) / ((n : ℕ) : ℝ) ^ k n ≤ c + 1 :=
    (hreg.tendsto_ratio.eventually (gt_mem_nhds (lt_add_one c))).mono fun _ h ↦ h.le
  have hev_tau : ∀ᶠ n : ℕ+ in Filter.atTop, ∀ q ∈ Finset.Icc 1 (2 * p),
      (1 / (m n : ℝ)) * ∑ j ∈ Finset.range (m n), τ j ^ q ≤ mTau q + 1 := by
    rw [Filter.eventually_all_finset]; intro q hq
    exact (((hτ.tendsto_moment q (Finset.mem_Icc.mp hq).1).comp hreg.tendsto_m).eventually
      (gt_mem_nhds (lt_add_one (mTau q)))).mono fun _ h ↦ h.le
  filter_upwards [hev_k, hev_m, hev_ratio, hev_tau] with n hk1 hm1 hratio htau
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm1
  have hB_bound : (∑ s ∈ Finset.Icc 1 (2 * p - 1), ((m n : ℝ) / ((n : ℕ) : ℝ) ^ k n) ^ s *
      ∑ γ₀ ∈ canonicalSeqFinset s (2 * p),
        ∏ a : Fin s, ((1 / (m n : ℝ)) * ∑ j ∈ Finset.range (m n), τ j ^ seqDeg a γ₀)) ≤ B_p := by
    refine le_trans (Finset.sum_le_sum fun s _ ↦ ?_) (le_max_right 1 _)
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) hratio s) ?_
      (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hτ.nonneg _) _))
      (pow_nonneg (by linarith [hreg.c_pos]) s)
    refine Finset.sum_le_sum fun γ₀ hγ₀ ↦ ?_
    have hγ₀_can : IsCanonicalSeq γ₀ := mem_canonicalSeqFinset.mp hγ₀
    gcongr with a _
    · exact fun _ _ ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hτ.nonneg _) _)
    · obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp hγ₀_can).1 a
      have hdeg_ge1 : 1 ≤ seqDeg (γ₀ u) γ₀ := by
        rw [seqDeg_def]
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
      have hle_sum : seqDeg (γ₀ u) γ₀ ≤ ∑ t : Fin s, seqDeg t γ₀ :=
        Finset.single_le_sum (f := fun t ↦ seqDeg t γ₀) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (γ₀ u))
      exact htau (seqDeg (γ₀ u) γ₀)
        (Finset.mem_Icc.mpr ⟨hdeg_ge1, hle_sum.trans_eq (sum_seqDeg_eq γ₀)⟩)
  calc
    ProbabilityTheory.variance (fun ω ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((tensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) P ≤
        C₁ ^ k n * ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k n) *
          ∑ s ∈ Finset.Icc 1 (2 * p - 1), ((m n : ℝ) / ((n : ℕ) : ℝ) ^ k n) ^ s *
            ∑ γ₀ ∈ canonicalSeqFinset s (2 * p),
              ∏ a : Fin s, ((1 / (m n : ℝ)) * ∑ j ∈ Finset.range (m n), τ j ^ seqDeg a γ₀) :=
      variance_trace_tensorSampleCov_pow_le_sum hξ hτ.nonneg hm1 hp (hy n) hC₁_ge1 hC₁_bound
    _ ≤ C₁ ^ k n * ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k n) * B_p :=
      mul_le_mul_of_nonneg_left hB_bound (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))
    _ ≤ C₁ ^ k n * ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k n) * B_p ^ k n :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hB_ge1 (by omega))
        (mul_nonneg (pow_nonneg (by linarith) _) (by positivity))
    _ = (C₁ * B_p) ^ k n * ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k n) := by rw [mul_pow]; ring

end VarianceBound

section NormalizedCorollaries

private lemma scaled_re_trace_normalizedTensorSampleCov_pow {Ω : Type*} {n k m p : ℕ} (τ : ℕ → ℝ)
    (y : Fin m → Fin k → Fin n → Ω → ℂ) :
    (fun ω ↦ (1 / (n : ℝ) ^ k) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re) =
      fun ω ↦ ((n : ℝ) ^ (p * k))⁻¹ *
        ((1 / (n : ℝ) ^ k) * ((tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace).re) := by
  ext ω; rw [re_trace_normalizedTensorSampleCov_pow]; ring
/-- Asymptotic variance estimate for the normalized tensor sample covariance matrix
$\widetilde{M}_{n,k,m}$: for every $p \ge 1$ there exists $C_p \ge 1$ such that eventually
$\mathrm{Var}(n^{-k} \mathrm{Tr}\, \widetilde{M}_{n,k,m}^p) \le (C_p / n)^{k(n)}$. -/
theorem exists_variance_trace_normalizedTensorSampleCov_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℂ} (hξ : IsAdmissibleBaseEntry ξ P)
    {k m : ℕ+ → ℕ} {c : ℝ} (hreg : IsAsymptoticTensorRegime k m c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau)
    {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∃ C_p : ℝ, 1 ≤ C_p ∧ ∀ᶠ n : ℕ+ in Filter.atTop,
      ProbabilityTheory.variance (fun ω ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) P ≤
        (C_p / (n : ℕ)) ^ k n := by
  obtain ⟨C_p, hC_ge1, hvar⟩ := exists_variance_trace_tensorSampleCov_pow_le hξ hreg hτ hy hp
  refine ⟨C_p, hC_ge1, hvar.mono fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  rw [scaled_re_trace_normalizedTensorSampleCov_pow, ProbabilityTheory.variance_const_mul]
  refine (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans_eq ?_
  have hexp : 2 * (p * k n) = (2 * p - 1) * k n + k n := by
    calc
      2 * (p * k n) = (2 * p) * k n := (mul_assoc 2 p (k n)).symm
      _ = ((2 * p - 1) + 1) * k n := congrArg (· * k n) (by omega)
      _ = (2 * p - 1) * k n + k n := by rw [add_mul, one_mul]
  rw [inv_pow, ← pow_mul, mul_comm (p * k n) 2, hexp, pow_add, div_pow]
  have h1 : ((n : ℕ) : ℝ) ^ ((2 * p - 1) * k n) ≠ 0 := pow_ne_zero _ hn_pos.ne'
  have h2 : ((n : ℕ) : ℝ) ^ k n ≠ 0 := pow_ne_zero _ hn_pos.ne'
  field_simp [h1, h2]
/-- Summability over $n \in \mathbb{N}_+$ of $\mathrm{Var}(n^{-k} \mathrm{Tr}\,
\widetilde{M}_{n,k,m}^p)$ for every fixed $p \ge 1$. -/
theorem summable_variance_trace_normalizedTensorSampleCov_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℂ} (hξ : IsAdmissibleBaseEntry ξ P)
    {k m : ℕ+ → ℕ} {c : ℝ} (hreg : IsAsymptoticTensorRegime k m c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau)
    {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    Summable (fun n : ℕ+ ↦ ProbabilityTheory.variance (fun ω ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
      ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) P) := by
  obtain ⟨C_p, hC_ge1, hvar⟩ := exists_variance_trace_normalizedTensorSampleCov_pow_le
    hξ hreg hτ hy hp
  have hev_k2 : ∀ᶠ n : ℕ+ in Filter.atTop, 2 ≤ k n :=
    hreg.tendsto_k.eventually (Filter.eventually_ge_atTop 2)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hvar.and hev_k2)
  let M : ℕ := max N₀.1 (Nat.ceil C_p + 1)
  let f : ℕ+ → ℝ := fun n ↦ ProbabilityTheory.variance (fun ω ↦ (1 / ((n : ℕ) : ℝ) ^ k n) *
    ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re) P
  let g : ℕ → ℝ := fun r ↦ if hr : 0 < r then f ⟨r, hr⟩ else 0
  have hg_tail : Summable (fun j : ℕ ↦ g (j + M)) := by
    have hdom : Summable (fun j : ℕ ↦ C_p ^ 2 * (((j + M : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
        (add_left_injective M)).mul_left (C_p ^ 2)
    refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hdom
    · dsimp only [g]; split_ifs
      · exact ProbabilityTheory.variance_nonneg _ _
      · exact le_rfl
    · have hr_pos : 0 < j + M :=
        lt_of_lt_of_le N₀.pos ((le_max_left _ _).trans (Nat.le_add_left M j))
      let n : ℕ+ := ⟨j + M, hr_pos⟩
      obtain ⟨hvn, hk2⟩ := hN₀ n
        (Subtype.coe_le_coe.mp ((le_max_left _ _).trans (Nat.le_add_left M j)))
      have hC_le : C_p ≤ (n : ℝ) := by
        have hceil : (Nat.ceil C_p : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (Nat.le_succ _).trans (le_max_right N₀.1 _)
        have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_left M j
        exact (Nat.le_ceil C_p).trans (hceil.trans hMn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hr_pos
      dsimp only [g]; simp only [hr_pos, ↓reduceDIte]
      exact (hvn.trans (pow_le_pow_of_le_one (div_nonneg (by linarith) hn_pos.le)
        ((div_le_one hn_pos).mpr hC_le) hk2)).trans_eq (by rw [div_pow, div_eq_mul_inv]; rfl)
  have hg_sum : Summable g := (summable_nat_add_iff M).mp hg_tail
  have hf_eq : f = fun n : ℕ+ ↦ g (n : ℕ) := by ext n; simp only [g, n.pos, ↓reduceDIte]; rfl
  change Summable f; rw [hf_eq]; exact hg_sum.comp_injective PNat.coe_injective
private lemma ae_tendsto_sub_integral_of_summable_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ+ → Ω → ℝ} (hX : ∀ n : ℕ+, MemLp (X n) 2 P)
    (hsum : Summable (fun n : ℕ+ ↦ ProbabilityTheory.variance (X n) P)) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦ X n ω - ∫ ω', X n ω' ∂P) Filter.atTop (nhds 0) := by
  let idx : ℕ → ℕ+ := fun j ↦ ⟨j + 1, Nat.succ_pos j⟩
  have hidx_inj : Function.Injective idx := fun _ _ h ↦ Nat.succ.inj (PNat.coe_inj.mpr h)
  have hbc : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in Filter.atTop,
      |X (idx j) ω - ∫ ω', X (idx j) ω' ∂P| < 1 / ((m : ℝ) + 1) := fun m ↦ by
    let ε : ℝ := 1 / ((m : ℝ) + 1); have hε : 0 < ε := by positivity
    let s : ℕ → Set Ω := fun j ↦ {ω | ε ≤ |X (idx j) ω - ∫ ω', X (idx j) ω' ∂P|}
    have hmeas_le : ∀ j : ℕ, P (s j) ≤
        ENNReal.ofReal (ProbabilityTheory.variance (X (idx j)) P / ε ^ 2) := fun j ↦
      ProbabilityTheory.meas_ge_le_variance_div_sq (hX (idx j)) hε
    have hsum_div : Summable (fun j : ℕ ↦ ProbabilityTheory.variance (X (idx j)) P / ε ^ 2) :=
      (hsum.comp_injective hidx_inj).div_const (ε ^ 2)
    have htsum_lt : (∑' j : ℕ, P (s j)) < ∞ := by
      calc
        (∑' j : ℕ, P (s j)) ≤
            ∑' j : ℕ, ENNReal.ofReal (ProbabilityTheory.variance (X (idx j)) P / ε ^ 2) :=
          tsum_le_tsum hmeas_le
        _ = ENNReal.ofReal (∑' j : ℕ, ProbabilityTheory.variance (X (idx j)) P / ε ^ 2) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg ε))
            hsum_div).symm
        _ < ∞ := ENNReal.ofReal_lt_top
    exact (MeasureTheory.ae_eventually_notMem htsum_lt.ne).mono fun _ hω ↦
      hω.mono fun _ hj ↦ lt_of_not_ge hj
  refine (ae_all_iff.mpr hbc).mono fun ω hω ↦ ?_
  rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hω m)
  refine ⟨⟨J + 1, Nat.succ_pos J⟩, fun n hn ↦ ?_⟩
  have hn_eq : n = idx (n.1 - 1) := PNat.eq (Nat.sub_add_cancel n.pos).symm
  have hj_ge : J ≤ n.1 - 1 := by have : J + 1 ≤ n.1 := Subtype.coe_le_coe.mpr hn; omega
  rw [Real.dist_eq, sub_zero, hn_eq]; exact (hJ (n.1 - 1) hj_ge).trans hm
/-- Almost sure centering of the normalized empirical
spectral moment $n^{-k} \mathrm{Tr}\, \widetilde{M}_{n,k,m}^p$ via Chebyshev's inequality and the
Borel--Cantelli lemma. -/
theorem ae_tendsto_trace_normalizedTensorSampleCov_pow_sub_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℂ} (hξ : IsAdmissibleBaseEntry ξ P)
    {k m : ℕ+ → ℕ} {c : ℝ} (hreg : IsAsymptoticTensorRegime k m c)
    {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau)
    {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun n : ℕ+ ↦
      (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re -
      ∫ ω', (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω') ^ p).trace).re ∂P)
      Filter.atTop (nhds 0) := by
  refine ae_tendsto_sub_integral_of_summable_variance (fun n ↦ ?_)
    (summable_variance_trace_normalizedTensorSampleCov_pow hξ hreg hτ hy hp)
  rw [scaled_re_trace_normalizedTensorSampleCov_pow]
  exact (memLp_two_trace_tensorSampleCov_pow hξ τ (hy n)).const_mul _
/-- Simultaneous almost sure centering of $n^{-k} \mathrm{Tr}\, \widetilde{M}_{n,k,m}^p$ across all
orders $p \ge 1$. -/
theorem ae_forall_tendsto_trace_normalizedTensorSampleCov_pow_sub_integral {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℂ}
    (hξ : IsAdmissibleBaseEntry ξ P) {k m : ℕ+ → ℕ} {c : ℝ}
    (hreg : IsAsymptoticTensorRegime k m c) {τ mTau : ℕ → ℝ} (hτ : IsConvergentWeightSeq τ mTau)
    {y : (n : ℕ+) → Fin (m n) → Fin (k n) → Fin n → Ω → ℂ}
    (hy : ∀ n : ℕ+, IsIIDBaseCopyFamily ξ (y n) P) :
    ∀ᵐ ω ∂P, ∀ p : ℕ, 1 ≤ p → Filter.Tendsto (fun n : ℕ+ ↦
      (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω) ^ p).trace).re -
      ∫ ω', (1 / ((n : ℕ) : ℝ) ^ k n) *
        ((normalizedTensorSampleCov τ (fun α l b ↦ y n α l b ω') ^ p).trace).re ∂P)
      Filter.atTop (nhds 0) :=
  ae_all_iff.mpr fun p ↦ by
    by_cases hp : 1 ≤ p
    · exact (ae_tendsto_trace_normalizedTensorSampleCov_pow_sub_integral
        hξ hreg hτ hy hp).mono fun _ h _ ↦ h
    · exact Filter.Eventually.of_forall fun _ hp' ↦ absurd hp' hp

end NormalizedCorollaries

end Papers.arxiv_2610_33687
