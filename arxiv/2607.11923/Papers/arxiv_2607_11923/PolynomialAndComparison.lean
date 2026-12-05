module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prarthana Agrawal, Abdurrahman Hadi Erturk,
   Ard A. Louis, "Counting Connected and Disconnected Ways to Assemble a Jigsaw Puzzle",
   arXiv:2607.11923 (v1), https://arxiv.org/abs/2607.11923. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2607_11923.OrderingsFormula

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Successive Ordering Polynomial Derivatives and Assembly Strategy Comparison

Formalization of Sections 4.3 and 5 of Prarthana Agrawal, Abdurrahman Hadi Erturk, and
Ard A. Louis, *Counting Connected and Disconnected Ways to Assemble a Jigsaw Puzzle*
(`puzzle_paper_arxiv.tex`, `arXiv:2607.11923v1`).

## Main declarations

- `Papers.arxiv_2607_11923.factorial_mul_successiveOrderingPoly_eq`:
  The expansion $|V|!\,P_G(x) = \sum_{r = 0}^{|V| - 1} A_r(G)(1 + x)^r$.
- `Papers.arxiv_2607_11923.multiComponentCount_eq_derivative_eval`:
  The derivative extraction formula $A_k(G) = \frac{|V|!}{k!} P_G^{(k)}(-1)$.
- `Papers.arxiv_2607_11923.sigma_eq_factorial_mul_eval_neg_one`:
  Evaluation at $x = -1$ recovering $\sigma(G) = |V|!\,P_G(-1)$.
- `Papers.arxiv_2607_11923.multiComponentCount_eq_zero_of_indepNum_le`:
  Vanishing $A_k(G) = 0$ for $k \ge \alpha(G)$.
- `Papers.arxiv_2607_11923.sum_tau_le_multiComponentCount`,
  `Papers.arxiv_2607_11923.sum_tau_eq_multiComponentCount_iff`:
  Comparison inequality $\sum_{|S| = k + 1,\,S \text{ indep.}} \tau(G, S) \le A_k(G)$ and
  necessary and sufficient condition for equality.
- `Papers.arxiv_2607_11923.indepNum_rectGridGraph_five`,
  `Papers.arxiv_2607_11923.multiComponentCount_rectGridGraph_five_eq_zero`,
  `Papers.arxiv_2607_11923.indepNum_rectGridGraph_three`,
  `Papers.arxiv_2607_11923.multiComponentCount_rectGridGraph_three_eq_zero`:
  Independence numbers $\alpha(G_{5,5}) = 13$ and $\alpha(G_{3,3}) = 5$ and vanishing of
  $A_k$ at and above those thresholds.

## Source correspondence

- `puzzle_paper_arxiv.tex`, Section 4.3 and Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_11923

open Finset Polynomial SimpleGraph
open scoped Nat

/-! ### 1. Successive Ordering Polynomial Expansion and Derivative Formula -/

section PolynomialExpansion

private theorem multiComponentCount_eq_card_filter {V : Type*} [Fintype V]
    [Fintype (VertexOrdering V)] (G : SimpleGraph V) (k : ℕ) :
    multiComponentCount G k =
      (Finset.univ.filter fun π : VertexOrdering V ↦ (badVertices G π).card = k).card := by
  have hmc : multiComponentCount G k =
      let _ := Classical.decEq V
      let _ := Classical.propDecidable
      let _ : Fintype (VertexOrdering V) := Equiv.instFintype
      (Finset.univ.filter fun π : VertexOrdering V ↦ (badVertices G π).card = k).card := rfl
  classical
  rw [hmc]
  refine Finset.card_bij (fun π _ ↦ π) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ h) (fun π hπ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact hπ
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    exact ⟨π, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hπ, rfl⟩

private theorem sum_powerset_X_pow_card {α : Type*} (B : Finset α) :
    ∑ I ∈ B.powerset, (Polynomial.X : Polynomial ℚ) ^ I.card = (1 + Polynomial.X) ^ B.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun J hJ1 hJ2 ↦ by
        rcases Finset.mem_image.mp hJ2 with ⟨K, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hJ1 (Finset.mem_insert_self a K))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
      rw [← Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hJ₁ h)), heq,
        Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp hJ₂ h))]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hshift :
        ∑ J ∈ s.powerset, (Polynomial.X : Polynomial ℚ) ^ (insert a J).card =
          (∑ J ∈ s.powerset, (Polynomial.X : Polynomial ℚ) ^ J.card) * Polynomial.X := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hJ h)), pow_succ]
    rw [hshift, ih, Finset.card_insert_of_notMem ha]
    ring

private theorem iterate_derivative_C_mul (k : ℕ) (c : ℚ) (p : Polynomial ℚ) :
    Polynomial.derivative^[k] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]

private theorem iterate_derivative_zero (k : ℕ) :
    Polynomial.derivative^[k] (0 : Polynomial ℚ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]

private theorem iterate_derivative_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (k : ℕ) :
    Polynomial.derivative^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[k] (f i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_sum]

private theorem eval_neg_one_iterate_derivative_one_add_X_pow (k r : ℕ) :
    (Polynomial.derivative^[k] ((1 + Polynomial.X : Polynomial ℚ) ^ r)).eval (-1) =
      if r = k then (k ! : ℚ) else 0 := by
  induction k generalizing r with
  | zero =>
    cases r <;> simp
  | succ k ih =>
    cases r with
    | zero =>
      simp
    | succ m =>
      have hderiv :
          Polynomial.derivative ((1 + Polynomial.X : Polynomial ℚ) ^ (m + 1)) =
            Polynomial.C ((m + 1 : ℕ) : ℚ) * (1 + Polynomial.X) ^ m := by
        simp [Polynomial.derivative_pow]
      rw [Function.iterate_succ_apply, hderiv, iterate_derivative_C_mul,
        Polynomial.eval_mul, Polynomial.eval_C, ih]
      by_cases hmk : m = k
      · subst hmk
        simp [Nat.factorial_succ]
      · simp [hmk]

variable {V : Type*} [Fintype V]

/-- Expansion of $|V|!\,P_G(x)$ in powers of $1 + x$ grouped by the number $r$ of bad vertices. -/
theorem factorial_mul_successiveOrderingPoly_eq [Nonempty V] (G : SimpleGraph V) :
    Polynomial.C (((Fintype.card V)! : ℚ)) * successiveOrderingPoly G =
      ∑ r ∈ Finset.range (Fintype.card V),
        Polynomial.C (multiComponentCount G r : ℚ) * (1 + Polynomial.X) ^ r := by
  classical
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  have hV_ne : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hfac : ((Fintype.card V)! : ℚ) =
      (Fintype.card V : ℚ) * ((Fintype.card V - 1)! : ℚ) := by
    exact_mod_cast (Nat.mul_factorial_pred Fintype.card_pos.ne').symm
  have hpoly : successiveOrderingPoly G =
      ∑ I ∈ G.indepFinsets,
        Polynomial.C (((aCoeff G I : ℚ) / (Fintype.card V : ℚ)) * bCoeff G I) *
          Polynomial.X ^ I.card := rfl
  have h1 :
      Polynomial.C (((Fintype.card V)! : ℚ)) * successiveOrderingPoly G =
        ∑ I : Finset V, Polynomial.C ((badSetOrderings G I).card : ℚ) * Polynomial.X ^ I.card := by
    rw [hpoly, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ G.indepFinsets)]
    · refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [← mul_assoc, ← Polynomial.C_mul]
      congr 2
      rw [card_badSetOrderings_eq G ((G.mem_indepFinsets I).mp hI), hfac]
      field_simp [hV_ne]
    · intro I _ hI
      rw [G.mem_indepFinsets] at hI
      rw [badSetOrderings_eq_empty_of_not_isIndepSet G hI]
      simp
  have h2 :
      (∑ I : Finset V, Polynomial.C ((badSetOrderings G I).card : ℚ) * Polynomial.X ^ I.card) =
        ∑ π : VertexOrdering V, (1 + Polynomial.X : Polynomial ℚ) ^ (badVertices G π).card := by
    have hcard : ∀ I : Finset V,
        ((badSetOrderings G I).card : ℚ) =
          ∑ π : VertexOrdering V, if π ∈ badSetOrderings G I then (1 : ℚ) else 0 := fun I ↦ by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum,
        ← Finset.sum_subset (Finset.subset_univ (badSetOrderings G I))]
      · exact Finset.sum_congr rfl fun π hπ ↦ by simp [hπ]
      · intro π _ hπ
        simp [hπ]
    simp_rw [hcard, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← sum_powerset_X_pow_card (badVertices G π),
      ← Finset.sum_subset (Finset.subset_univ (badVertices G π).powerset)]
    · refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hmem : π ∈ badSetOrderings G I :=
        mem_badSetOrderings_iff_subset.mpr (Finset.mem_powerset.mp hI)
      simp [hmem]
    · intro I _ hI
      have hnot : π ∉ badSetOrderings G I := by
        rwa [mem_badSetOrderings_iff_subset, ← Finset.mem_powerset]
      simp [hnot]
  rw [h1, h2, ← Finset.sum_fiberwise_of_maps_to (g := fun π : VertexOrdering V ↦
      (badVertices G π).card) (t := Finset.range (Fintype.card V))
      (fun π _ ↦ Finset.mem_range.mpr (card_badVertices_lt G π))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcongr :
      (∑ π ∈ Finset.univ.filter (fun π : VertexOrdering V ↦ (badVertices G π).card = r),
        (1 + Polynomial.X : Polynomial ℚ) ^ (badVertices G π).card) =
      ∑ _π ∈ Finset.univ.filter (fun π : VertexOrdering V ↦ (badVertices G π).card = r),
        (1 + Polynomial.X : Polynomial ℚ) ^ r :=
    Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, Polynomial.C_eq_natCast,
    multiComponentCount_eq_card_filter]

/-- Derivative extraction formula $A_k(G) = \frac{|V|!}{k!} P_G^{(k)}(-1)$ for all $k \ge 0$. -/
theorem multiComponentCount_eq_derivative_eval [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    (multiComponentCount G k : ℚ) =
      (((Fintype.card V)! : ℚ) / (k ! : ℚ)) *
        (Polynomial.derivative^[k] (successiveOrderingPoly G)).eval (-1) := by
  have heval := congrArg (fun p ↦ (Polynomial.derivative^[k] p).eval (-1))
    (factorial_mul_successiveOrderingPoly_eq G)
  rw [iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    iterate_derivative_sum, ← Polynomial.coe_evalRingHom, map_sum,
    Polynomial.coe_evalRingHom] at heval
  simp_rw [iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    eval_neg_one_iterate_derivative_one_add_X_pow] at heval
  have hrhs :
      (∑ r ∈ Finset.range (Fintype.card V),
        (multiComponentCount G r : ℚ) * if r = k then (k ! : ℚ) else 0) =
      (multiComponentCount G k : ℚ) * (k ! : ℚ) := by
    by_cases hk : k < Fintype.card V
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk
        simp [hrk]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hk) hnot
    · have hsum0 :
          (∑ r ∈ Finset.range (Fintype.card V),
            (multiComponentCount G r : ℚ) * if r = k then (k ! : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrk : r ≠ k := by
          have := Finset.mem_range.mp hr
          omega
        simp [hrk]
      have hmc0 : multiComponentCount G k = 0 := by
        classical
        let _ : Fintype (VertexOrdering V) := Equiv.instFintype
        rw [multiComponentCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro π _
        have hlt := card_badVertices_lt G π
        omega
      rw [hsum0, hmc0]
      simp
  rw [hrhs] at heval
  have hk_ne : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_mul_eq_mul_div, eq_div_iff hk_ne]
  exact heval.symm

/-- Evaluating the successive ordering polynomial at $x = -1$ gives $\sigma(G) = |V|!\,P_G(-1)$. -/
theorem sigma_eq_factorial_mul_eval_neg_one [Nonempty V] (G : SimpleGraph V) :
    (sigma G : ℚ) = ((Fintype.card V)! : ℚ) * (successiveOrderingPoly G).eval (-1) := by
  have h0 := multiComponentCount_eq_derivative_eval G 0
  rw [multiComponentCount_zero_eq_sigma] at h0
  simpa using h0

end PolynomialExpansion

/-! ### 2. Strategy Comparison and Rectangular Grid Bounds -/

section StrategyComparison

variable {V : Type*} [Fintype V]

private theorem tau_eq_card_filter [Fintype (VertexOrdering V)]
    (G : SimpleGraph V) (S : Finset V)
    [DecidablePred (IsMultiSeedConnected G S)] :
    tau G S = (Finset.univ.filter (IsMultiSeedConnected G S)).card := by
  have htau : tau G S =
      let _ := Classical.decEq V
      let _ := Classical.propDecidable
      let _ : Fintype (VertexOrdering V) := Equiv.instFintype
      (Finset.univ.filter (IsMultiSeedConnected G S)).card := rfl
  classical
  rw [htau]
  refine Finset.card_bij (fun π _ ↦ π) (fun π hπ ↦ ?_) (fun _ _ _ _ h ↦ h) (fun π hπ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact hπ
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    exact ⟨π, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hπ, rfl⟩

private theorem isIndepSet_insert_first_badVertices [Nonempty V]
    (G : SimpleGraph V) (π : VertexOrdering V) :
    G.IsIndepSet (insert (π ⟨0, Fintype.card_pos⟩) (badVertices G π : Set V)) := by
  refine (isIndepSet_badVertices G π).insert fun u hu _ ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
  · have hbad := (mem_badVertices.mp hu).2 (π ⟨0, Fintype.card_pos⟩) hadj.symm
    simp at hbad
  · have hbad := (mem_badVertices.mp hu).2 (π ⟨0, Fintype.card_pos⟩) hadj
    simp at hbad

private theorem card_badVertices_lt_indepNum [Nonempty V] (G : SimpleGraph V)
    (π : VertexOrdering V) :
    (badVertices G π).card < G.indepNum := by
  classical
  let v₀ : V := π ⟨0, Fintype.card_pos⟩
  have hv₀_not_bad : v₀ ∉ badVertices G π := by
    rw [mem_badVertices]
    rintro ⟨hpos, _⟩
    simp [v₀] at hpos
  have hind : G.IsIndepSet ((insert v₀ (badVertices G π) : Finset V) : Set V) := by
    rw [Finset.coe_insert]
    exact isIndepSet_insert_first_badVertices G π
  have hle := hind.card_le_indepNum
  rw [Finset.card_insert_of_notMem hv₀_not_bad] at hle
  omega

/-- Because the initial seed vertex is never bad and forms an independent set together with all
bad vertices, $A_k(G) = 0$ whenever $k \ge \alpha(G)$. -/
theorem multiComponentCount_eq_zero_of_indepNum_le [Nonempty V] (G : SimpleGraph V) {k : ℕ}
    (hk : G.indepNum ≤ k) : multiComponentCount G k = 0 := by
  classical
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  rw [multiComponentCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _
  have hlt := card_badVertices_lt_indepNum G π
  omega

private theorem insert_first_badVertices_eq_of_isMultiSeedConnected [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) (hSne : S.Nonempty)
    {π : VertexOrdering V} (hπ : IsMultiSeedConnected G S π) :
    insert (π ⟨0, lt_of_lt_of_le (Finset.card_pos.mpr hSne) (Finset.card_le_univ S)⟩)
      (badVertices G π) = S ∧ (badVertices G π).card + 1 = S.card := by
  have hV_pos : 0 < Fintype.card V :=
    lt_of_lt_of_le (Finset.card_pos.mpr hSne) (Finset.card_le_univ S)
  have h0_mem : π ⟨0, hV_pos⟩ ∈ S := hπ.1 ⟨0, hV_pos⟩ (Finset.card_pos.mpr hSne)
  have hbad_eq := badVertices_eq_erase_first_of_isMultiSeedConnected G hS hSne hπ
  have hins : insert (π ⟨0, hV_pos⟩) (badVertices G π) = S := by
    rw [hbad_eq, Finset.insert_erase h0_mem]
  have hcard : (badVertices G π).card + 1 = S.card := by
    rw [hbad_eq, Finset.card_erase_add_one h0_mem]
  exact ⟨hins, hcard⟩

/-- Every multi-seed connected assembly sequence starting from an independent seed set $S$ of
size $k + 1$ has $S \setminus \{\pi(0)\}$ as its exact set of $k$ bad vertices, yielding
$\sum_{|S| = k + 1,\,S \text{ indep.}} \tau(G, S) \le A_k(G)$. -/
theorem sum_tau_le_multiComponentCount (G : SimpleGraph V) (k : ℕ) :
    ∑ S ∈ G.indepFinsets.filter (fun S ↦ S.card = k + 1), tau G S ≤
      multiComponentCount G k := by
  classical
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  let 𝒜 : Finset (Finset V) := G.indepFinsets.filter (fun S ↦ S.card = k + 1)
  let F : Finset V → Finset (VertexOrdering V) :=
    fun S ↦ Finset.univ.filter (IsMultiSeedConnected G S)
  have hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint F := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, Finset.mem_filter, G.mem_indepFinsets] at hS₁ hS₂
    refine Finset.disjoint_left.mpr fun π hπ₁ hπ₂ ↦ hne ?_
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
    have hSne₁ : S₁.Nonempty := Finset.card_pos.mp (by omega)
    have hSne₂ : S₂.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := (insert_first_badVertices_eq_of_isMultiSeedConnected G hS₁.1 hSne₁ hπ₁).1
    have h2 := (insert_first_badVertices_eq_of_isMultiSeedConnected G hS₂.1 hSne₂ hπ₂).1
    exact h1.symm.trans h2
  have hsub : 𝒜.biUnion F ⊆
      Finset.univ.filter (fun π : VertexOrdering V ↦ (badVertices G π).card = k) := by
    intro π hπ
    rcases Finset.mem_biUnion.mp hπ with ⟨S, hS, hπS⟩
    rw [Finset.mem_filter, G.mem_indepFinsets] at hS
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπS ⊢
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcard := (insert_first_badVertices_eq_of_isMultiSeedConnected G hS.1 hSne hπS).2
    omega
  calc
    ∑ S ∈ 𝒜, tau G S = ∑ S ∈ 𝒜, (F S).card :=
      Finset.sum_congr rfl fun S _ ↦ tau_eq_card_filter G S
    _ = (𝒜.biUnion F).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ.filter fun π : VertexOrdering V ↦ (badVertices G π).card = k).card :=
      Finset.card_le_card hsub
    _ = multiComponentCount G k := (multiComponentCount_eq_card_filter G k).symm

/-- Equality $\sum_{|S| = k + 1,\,S \text{ indep.}} \tau(G, S) = A_k(G)$ holds if and only if
every ordering with $k$ bad vertices is multi-seed connected starting from
$\{\pi(0)\} \cup \mathrm{bad}(\pi)$. -/
theorem sum_tau_eq_multiComponentCount_iff [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    (∑ S ∈ G.indepFinsets.filter (fun S ↦ S.card = k + 1), tau G S =
      multiComponentCount G k) ↔
    ∀ π : VertexOrdering V, (badVertices G π).card = k →
      IsMultiSeedConnected G (insert (π ⟨0, Fintype.card_pos⟩) (badVertices G π)) π := by
  classical
  let _ : Fintype (VertexOrdering V) := Equiv.instFintype
  let 𝒜 : Finset (Finset V) := G.indepFinsets.filter (fun S ↦ S.card = k + 1)
  let F : Finset V → Finset (VertexOrdering V) :=
    fun S ↦ Finset.univ.filter (IsMultiSeedConnected G S)
  let Bk : Finset (VertexOrdering V) :=
    Finset.univ.filter (fun π : VertexOrdering V ↦ (badVertices G π).card = k)
  have hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint F := by
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, Finset.mem_filter, G.mem_indepFinsets] at hS₁ hS₂
    refine Finset.disjoint_left.mpr fun π hπ₁ hπ₂ ↦ hne ?_
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
    have hSne₁ : S₁.Nonempty := Finset.card_pos.mp (by omega)
    have hSne₂ : S₂.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := (insert_first_badVertices_eq_of_isMultiSeedConnected G hS₁.1 hSne₁ hπ₁).1
    have h2 := (insert_first_badVertices_eq_of_isMultiSeedConnected G hS₂.1 hSne₂ hπ₂).1
    exact h1.symm.trans h2
  have hsub : 𝒜.biUnion F ⊆ Bk := by
    intro π hπ
    rcases Finset.mem_biUnion.mp hπ with ⟨S, hS, hπS⟩
    rw [Finset.mem_filter, G.mem_indepFinsets] at hS
    simp only [F, Bk, Finset.mem_filter, Finset.mem_univ, true_and] at hπS ⊢
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcard := (insert_first_badVertices_eq_of_isMultiSeedConnected G hS.1 hSne hπS).2
    omega
  have hsum_eq : ∑ S ∈ 𝒜, tau G S = (𝒜.biUnion F).card := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun S _ ↦ tau_eq_card_filter G S
  rw [hsum_eq, multiComponentCount_eq_card_filter G k]
  change (𝒜.biUnion F).card = Bk.card ↔ _
  constructor
  · intro hcard_eq π hbad_card
    have hset_eq : 𝒜.biUnion F = Bk := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : π ∈ 𝒜.biUnion F := by
      rw [hset_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad_card⟩
    rcases Finset.mem_biUnion.mp hmem with ⟨S, hS, hπS⟩
    rw [Finset.mem_filter, G.mem_indepFinsets] at hS
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hπS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hins := (insert_first_badVertices_eq_of_isMultiSeedConnected G hS.1 hSne hπS).1
    rw [hins]
    exact hπS
  · intro hall
    have hset_eq : 𝒜.biUnion F = Bk := by
      apply Finset.Subset.antisymm hsub
      intro π hπ
      simp only [Bk, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      let v₀ : V := π ⟨0, Fintype.card_pos⟩
      let S₀ : Finset V := insert v₀ (badVertices G π)
      have hv₀_not_bad : v₀ ∉ badVertices G π := by
        rw [mem_badVertices]
        rintro ⟨hpos, _⟩
        simp [v₀] at hpos
      have hS₀_ind : G.IsIndepSet (S₀ : Set V) := by
        rw [Finset.coe_insert]
        exact isIndepSet_insert_first_badVertices G π
      have hS₀_card : S₀.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hv₀_not_bad, hπ]
      refine Finset.mem_biUnion.mpr ⟨S₀, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨(G.mem_indepFinsets S₀).mpr hS₀_ind, hS₀_card⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall π hπ⟩
    rw [hset_eq]

private def oddGridDominoBucket (n : ℕ) (u : Fin (2 * n + 1) × Fin (2 * n + 1)) :
    (Fin (2 * n + 1) × Fin n) ⊕ (Fin n ⊕ Unit) :=
  if h2 : (u.2 : ℕ) < 2 * n then
    Sum.inl (u.1, ⟨(u.2 : ℕ) / 2, by omega⟩)
  else if h1 : (u.1 : ℕ) < 2 * n then
    Sum.inr (Sum.inl ⟨(u.1 : ℕ) / 2, by omega⟩)
  else
    Sum.inr (Sum.inr ())

private theorem oddGridDominoBucket_eq_imp (n : ℕ) {u v : Fin (2 * n + 1) × Fin (2 * n + 1)}
    (hb : oddGridDominoBucket n u = oddGridDominoBucket n v) :
    u = v ∨ (Combinatorics.Grid.rectGridGraph (2 * n + 1) (2 * n + 1)).Adj u v := by
  by_cases hu2 : (u.2 : ℕ) < 2 * n <;> by_cases hv2 : (v.2 : ℕ) < 2 * n <;>
    simp only [oddGridDominoBucket, hu2, hv2, ↓reduceDIte] at hb
  · have hpair := Prod.mk.inj (Sum.inl.inj hb)
    have hfst : u.1 = v.1 := hpair.1
    have hsnd : (u.2 : ℕ) / 2 = (v.2 : ℕ) / 2 := congrArg Fin.val hpair.2
    by_cases heq : u = v
    · exact Or.inl heq
    · right
      rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def]
      have h1 : (u.1 : ℕ) = v.1 := congrArg Fin.val hfst
      have h2 : (u.2 : ℕ) ≠ v.2 := fun h ↦ heq (Prod.ext hfst (Fin.ext h))
      omega
  · split_ifs at hb
  · split_ifs at hb
  · by_cases hu1 : (u.1 : ℕ) < 2 * n
    · by_cases hv1 : (v.1 : ℕ) < 2 * n
      · simp only [hu1, hv1, ↓reduceDIte] at hb
        have hfin := Sum.inl.inj (Sum.inr.inj hb)
        have hfst : (u.1 : ℕ) / 2 = (v.1 : ℕ) / 2 := congrArg Fin.val hfin
        by_cases heq : u = v
        · exact Or.inl heq
        · right
          rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def]
          have h2u : (u.2 : ℕ) = 2 * n := by have := u.2.isLt; omega
          have h2v : (v.2 : ℕ) = 2 * n := by have := v.2.isLt; omega
          have h1 : (u.1 : ℕ) ≠ v.1 :=
            fun h ↦ heq (Prod.ext (Fin.ext h) (Fin.ext (h2u.trans h2v.symm)))
          omega
      · simp only [hu1, hv1, ↓reduceDIte] at hb
        cases hb
    · by_cases hv1 : (v.1 : ℕ) < 2 * n
      · simp only [hu1, hv1, ↓reduceDIte] at hb
        cases hb
      · left
        have h1u : (u.1 : ℕ) = 2 * n := by have := u.1.isLt; omega
        have h1v : (v.1 : ℕ) = 2 * n := by have := v.1.isLt; omega
        have h2u : (u.2 : ℕ) = 2 * n := by have := u.2.isLt; omega
        have h2v : (v.2 : ℕ) = 2 * n := by have := v.2.isLt; omega
        exact Prod.ext (Fin.ext (h1u.trans h1v.symm)) (Fin.ext (h2u.trans h2v.symm))

private theorem indepNum_rectGridGraph_odd_le (n : ℕ) :
    (Combinatorics.Grid.rectGridGraph (2 * n + 1) (2 * n + 1)).indepNum ≤
      2 * n * n + 2 * n + 1 := by
  classical
  obtain ⟨S, hS_ind, hS_card⟩ :=
    (Combinatorics.Grid.rectGridGraph (2 * n + 1) (2 * n + 1)).exists_isNIndepSet_indepNum
  have hinj : Set.InjOn (oddGridDominoBucket n) (S : Set (Fin (2 * n + 1) × Fin (2 * n + 1))) := by
    intro u hu v hv hb
    rcases oddGridDominoBucket_eq_imp n hb with rfl | hadj
    · rfl
    · exact False.elim (hS_ind hu hv (fun h ↦
        (Combinatorics.Grid.rectGridGraph _ _).loopless.irrefl u (h ▸ hadj)) hadj)
  have hle : (S.image (oddGridDominoBucket n)).card ≤
      Fintype.card ((Fin (2 * n + 1) × Fin n) ⊕ (Fin n ⊕ Unit)) :=
    Finset.card_le_univ _
  rw [Finset.card_image_of_injOn hinj, hS_card] at hle
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] at hle
  linarith

private theorem isIndepSet_evenParityCells (m n : ℕ) :
    (Combinatorics.Grid.rectGridGraph m n).IsIndepSet
      ((Finset.univ.filter fun u : Fin m × Fin n ↦
        Combinatorics.Grid.rectGridParity u = 0) : Set (Fin m × Fin n)) := by
  intro u hu v hv _ hadj
  rw [Finset.mem_coe, Finset.mem_filter] at hu hv
  exact Combinatorics.Grid.rectGridParity_ne_of_adj hadj (hu.2.trans hv.2.symm)

/-- The $5 \times 5$ rectangular grid graph has independence number $\alpha(G_{5,5}) = 13$. -/
theorem indepNum_rectGridGraph_five :
    (Combinatorics.Grid.rectGridGraph 5 5).indepNum = 13 := by
  apply le_antisymm
  · simpa using indepNum_rectGridGraph_odd_le 2
  · have hcard :
        (Finset.univ.filter fun u : Fin 5 × Fin 5 ↦
          Combinatorics.Grid.rectGridParity u = 0).card = 13 := by
      decide
    rw [← hcard]
    exact (isIndepSet_evenParityCells 5 5).card_le_indepNum

/-- For the $5 \times 5$ rectangular grid graph, $A_k(G_{5,5}) = 0$ for all $k \ge 13$. -/
theorem multiComponentCount_rectGridGraph_five_eq_zero {k : ℕ} (hk : 13 ≤ k) :
    multiComponentCount (Combinatorics.Grid.rectGridGraph 5 5) k = 0 :=
  multiComponentCount_eq_zero_of_indepNum_le (Combinatorics.Grid.rectGridGraph 5 5)
    (indepNum_rectGridGraph_five.le.trans hk)

/-- The $3 \times 3$ rectangular grid graph has independence number $\alpha(G_{3,3}) = 5$. -/
theorem indepNum_rectGridGraph_three :
    (Combinatorics.Grid.rectGridGraph 3 3).indepNum = 5 := by
  apply le_antisymm
  · simpa using indepNum_rectGridGraph_odd_le 1
  · have hcard :
        (Finset.univ.filter fun u : Fin 3 × Fin 3 ↦
          Combinatorics.Grid.rectGridParity u = 0).card = 5 := by
      decide
    rw [← hcard]
    exact (isIndepSet_evenParityCells 3 3).card_le_indepNum

/-- For the $3 \times 3$ rectangular grid graph, $A_k(G_{3,3}) = 0$ for all $k \ge 5$. -/
theorem multiComponentCount_rectGridGraph_three_eq_zero {k : ℕ} (hk : 5 ≤ k) :
    multiComponentCount (Combinatorics.Grid.rectGridGraph 3 3) k = 0 :=
  multiComponentCount_eq_zero_of_indepNum_le (Combinatorics.Grid.rectGridGraph 3 3)
    (indepNum_rectGridGraph_three.le.trans hk)

end StrategyComparison

end Papers.arxiv_2607_11923

end
