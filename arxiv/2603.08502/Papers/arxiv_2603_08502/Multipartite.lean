module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Hibi, Selvi Kara, Dalena Vien,
   "Pseudo-Gorenstein$^{*}$ Graphs", arXiv:2603.08502 (v1), https://arxiv.org/abs/2603.08502v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StrengthBounds
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2603_08502.Defs
public import Papers.arxiv_2603_08502.Preliminaries

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Pseudo-Gorenstein$^{*}$ Complete Multipartite Graphs

This module formalizes Section 3 (*Pseudo-Gorenstein$^{*}$ Multipartite Graphs*) of
Takayuki Hibi, Selvi Kara, and Dalena Vien, *"Pseudo-Gorenstein$^{*}$ Graphs"*
(`arXiv:2603.08502v1`), under standard Lean axioms.

For a complete multipartite graph $K_{m_1, \dots, m_k}$ represented via Mathlib's
`SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))`, we establish:
1. Its independence number $\alpha(K_{m_1, \dots, m_k}) = \max_{1 \le i \le k} m_i$
   (and hence the Krull dimension of its edge ring).
2. Both closed forms of its independence polynomial:
   $$P_G(x) = 1 + \sum_{i=1}^k \sum_{r=1}^{m_i} \binom{m_i}{r} x^r
     = \sum_{i=1}^k (1 + x)^{m_i} - (k - 1),$$
   together with its specialization $P_G(-1) = 1 - k$ when $m_i \ge 1$ for all $i$.
3. Its $\mathfrak{a}$-invariant ($\mathfrak{a}(G) = 0$ for $k \ge 2$ and $\mathfrak{a}(G) = -m_1$
   for $k = 1$) and the exact classification: $K_{m_1, \dots, m_k}$ is pseudo-Gorenstein$^{*}$
   if and only if $k = 2$ and $\alpha(G)$ is odd.
4. Concrete non-degenerate witnesses on $K_{2,3}$, $K_{2,4}$, $K_{1,2,3}$, and the $1$-partite
   edgeless graph on $3$ vertices.

## Main declarations

- **Independence number and Krull dimension**: `indepNum_completeMultipartiteGraph`,
  `ringKrullDim_edgeRing_completeMultipartiteGraph`.
- **Independence polynomial**: `independencePolynomial_completeMultipartiteGraph_eq_sum_choose`,
  `independencePolynomial_completeMultipartiteGraph`,
  `eval_neg_one_independencePolynomial_completeMultipartiteGraph`.
- **$\mathfrak{a}$-invariant and pseudo-Gorenstein$^{*}$ classification**:
  `aInvariant_completeMultipartiteGraph`, `aInvariant_completeMultipartiteGraph_eq_zero_iff`,
  `isPseudoGorensteinStar_completeMultipartiteGraph_iff`,
  `isPseudoGorensteinStar_completeMultipartiteGraph_iff_sup`.
- **Concrete witnesses**: `isPseudoGorensteinStar_completeMultipartite_two_three`,
  `aInvariant_completeMultipartite_two_four`,
  `not_isPseudoGorensteinStar_completeMultipartite_two_four`,
  `aInvariant_completeMultipartite_one_two_three`,
  `not_isPseudoGorensteinStar_completeMultipartite_one_two_three`,
  `aInvariant_completeMultipartite_one_part_three`,
  `not_isPseudoGorensteinStar_completeMultipartite_one_part_three`.

## Source correspondence

Corresponds to Section 3 (*Pseudo-Gorenstein$^{*}$ Multipartite Graphs*, lines 495–564) of
`main_paper1.tex`:
- Setup (lines 498–508): `indepNum_completeMultipartiteGraph`,
  `ringKrullDim_edgeRing_completeMultipartiteGraph`.
- `\label{lem:multu_indep_poly}`: `independencePolynomial_completeMultipartiteGraph_eq_sum_choose`,
  `independencePolynomial_completeMultipartiteGraph`,
  `eval_neg_one_independencePolynomial_completeMultipartiteGraph`.
- Section 3 Corollary (lines 550–563): `aInvariant_completeMultipartiteGraph`,
  `aInvariant_completeMultipartiteGraph_eq_zero_iff`,
  `isPseudoGorensteinStar_completeMultipartiteGraph_iff`,
  `isPseudoGorensteinStar_completeMultipartiteGraph_iff_sup`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_08502

/-! ### 1. Independence Number and Independence Polynomial -/

section IndependencePolynomial

private lemma completeMultipartiteGraph_adj_iff {ι : Type*} (W : ι → Type*) (u v : Σ i, W i) :
    (SimpleGraph.completeMultipartiteGraph W).Adj u v ↔ u.1 ≠ v.1 := by
  simp [SimpleGraph.completeMultipartiteGraph]

private lemma eq_fst_of_isIndepSet_completeMultipartiteGraph {ι : Type*} {W : ι → Type*}
    {I : Finset (Σ i, W i)}
    (hI : (SimpleGraph.completeMultipartiteGraph W).IsIndepSet (I : Set (Σ i, W i)))
    {i : ι} {x : W i} (hix : (⟨i, x⟩ : Σ j, W j) ∈ I)
    {v : Σ j, W j} (hv : v ∈ I) : v.1 = i := by
  by_contra hne
  have hne_v : (⟨i, x⟩ : Σ j, W j) ≠ v := fun heq ↦ hne (congrArg Sigma.fst heq).symm
  exact hI hix hv hne_v ((completeMultipartiteGraph_adj_iff W ⟨i, x⟩ v).mpr (Ne.symm hne))

private noncomputable def fiberPreimage {ι : Type*} {W : ι → Type*}
    (I : Finset (Σ i, W i)) (i : ι) : Finset (W i) :=
  I.preimage (Sigma.mk i) (fun _ _ _ _ h ↦ by cases h; rfl)

private lemma mem_fiberPreimage {ι : Type*} {W : ι → Type*} (I : Finset (Σ i, W i))
    (i : ι) (x : W i) : x ∈ fiberPreimage I i ↔ (⟨i, x⟩ : Σ j, W j) ∈ I :=
  Finset.mem_preimage

private lemma map_fiberPreimage_eq {ι : Type*} {W : ι → Type*}
    (I : Finset (Σ i, W i)) {i : ι} (hfst : ∀ v ∈ I, v.1 = i) :
    (fiberPreimage I i).map ⟨Sigma.mk i, sigma_mk_injective⟩ = I := by
  ext ⟨j, y⟩
  simp only [Finset.mem_map, mem_fiberPreimage, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, h⟩
    cases h
    exact hx
  · intro hv
    have hj : j = i := hfst ⟨j, y⟩ hv
    subst hj
    exact ⟨y, hv, rfl⟩

private lemma isIndepSet_map_sigma_mk {ι : Type*} (W : ι → Type*) (i : ι)
    (J : Finset (W i)) :
    (SimpleGraph.completeMultipartiteGraph W).IsIndepSet
      ((J.map ⟨Sigma.mk i, sigma_mk_injective⟩ : Finset (Σ j, W j)) : Set (Σ j, W j)) := by
  intro u hu v hv _ hadj
  simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at hu hv
  obtain ⟨x, _, rfl⟩ := hu
  obtain ⟨y, _, rfl⟩ := hv
  exact (completeMultipartiteGraph_adj_iff W ⟨i, x⟩ ⟨i, y⟩).mp hadj rfl

/-- The independence number of the complete multipartite graph $K_{m_1, \dots, m_k}$ equals
$\max_{1 \le i \le k} m_i$ (and `0` when `k = 0`). -/
theorem indepNum_completeMultipartiteGraph (k : ℕ) (m : Fin k → ℕ) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).indepNum =
      Finset.univ.sup m := by
  simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
    SimpleGraph.indepNum_completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))

/-- Over any field `K`, the Krull dimension of the edge ring of $K_{m_1, \dots, m_k}$ equals
$\max_{1 \le i \le k} m_i$. -/
theorem ringKrullDim_edgeRing_completeMultipartiteGraph (K : Type*) [Field K]
    (k : ℕ) (m : Fin k → ℕ) :
    ringKrullDim
        ((SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).EdgeRing K) =
      ((Finset.univ.sup m : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_edgeRing_eq_indepNum, indepNum_completeMultipartiteGraph]

private lemma sum_X_pow_card_erase_empty (n : ℕ) :
    ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        (Polynomial.X : Polynomial ℤ) ^ J.card =
      ∑ r ∈ Finset.Ico 1 (n + 1), Polynomial.C ((Nat.choose n r : ℕ) : ℤ) * Polynomial.X ^ r := by
  classical
  have hmaps :
      ∀ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        J.card ∈ Finset.Ico 1 (n + 1) := by
    intro J hJ
    rw [Finset.mem_erase, Finset.mem_powerset] at hJ
    rw [Finset.mem_Ico]
    refine ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ.1), ?_⟩
    have hle : J.card ≤ n := by simpa using J.card_le_univ
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr
  have hfilter :
      ((Finset.univ : Finset (Fin n)).powerset.erase ∅).filter (fun J ↦ J.card = r) =
        (Finset.univ : Finset (Fin n)).powersetCard r := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ,
      and_true, Finset.mem_powersetCard, true_and]
    constructor
    · exact fun ⟨_, hcard⟩ ↦ hcard
    · intro hcard
      refine ⟨fun h0 ↦ ?_, hcard⟩
      rw [h0, Finset.card_empty] at hcard
      omega
  have hconst :
      ∑ J ∈ ((Finset.univ : Finset (Fin n)).powerset.erase ∅).filter (fun J ↦ J.card = r),
          (Polynomial.X : Polynomial ℤ) ^ J.card =
        ∑ _J ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          (Polynomial.X : Polynomial ℤ) ^ r := by
    rw [hfilter]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [(Finset.mem_powersetCard.mp hJ).2]
  rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Polynomial.C_eq_natCast]

private lemma independencePolynomial_completeMultipartiteGraph_eq_sum_choose_aux
    (k : ℕ) (m : Fin k → ℕ) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).independencePolynomial =
      1 + ∑ i : Fin k, ∑ r ∈ Finset.Ico 1 (m i + 1),
        Polynomial.C ((Nat.choose (m i) r : ℕ) : ℤ) * Polynomial.X ^ r := by
  classical
  let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))
  rw [SimpleGraph.independencePolynomial_def]
  have hempty : (∅ : Finset ((i : Fin k) × Fin (m i))) ∈ G.indepFinsets :=
    SimpleGraph.empty_mem_indepFinsets G
  rw [← Finset.insert_erase hempty, Finset.sum_insert (Finset.notMem_erase _ _),
    Finset.card_empty, pow_zero]
  congr 1
  have hbij :
      ∑ I ∈ G.indepFinsets.erase ∅, (Polynomial.X : Polynomial ℤ) ^ I.card =
        ∑ x ∈ (Finset.univ : Finset (Fin k)).sigma
            (fun i ↦ (Finset.univ : Finset (Fin (m i))).powerset.erase ∅),
          (Polynomial.X : Polynomial ℤ) ^ x.2.card := by
    refine (Finset.sum_bij
      (s := (Finset.univ : Finset (Fin k)).sigma
        (fun i ↦ (Finset.univ : Finset (Fin (m i))).powerset.erase ∅))
      (t := G.indepFinsets.erase ∅)
      (fun x _ ↦ x.2.map ⟨Sigma.mk x.1, sigma_mk_injective⟩) ?_ ?_ ?_ ?_).symm
    · rintro ⟨i, J⟩ hx
      rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset] at hx
      rw [Finset.mem_erase, SimpleGraph.mem_indepFinsets]
      refine ⟨?_, isIndepSet_map_sigma_mk (fun j : Fin k ↦ Fin (m j)) i J⟩
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hx.2.1
      exact Finset.Nonempty.ne_empty ⟨⟨i, y⟩, Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩
    · rintro ⟨i₁, J₁⟩ hx₁ ⟨i₂, J₂⟩ hx₂ heq
      rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset] at hx₁ hx₂
      obtain ⟨y₁, hy₁⟩ := Finset.nonempty_iff_ne_empty.mpr hx₁.2.1
      have hmem : (⟨i₁, y₁⟩ : (j : Fin k) × Fin (m j)) ∈
          J₂.map ⟨Sigma.mk i₂, sigma_mk_injective⟩ := by
        rw [← heq]
        exact Finset.mem_map.mpr ⟨y₁, hy₁, rfl⟩
      obtain ⟨y₂, _, hy₂⟩ := Finset.mem_map.mp hmem
      have hi : i₁ = i₂ := (congrArg Sigma.fst hy₂).symm
      subst hi
      have hJ : J₁ = J₂ := Finset.map_injective ⟨Sigma.mk i₁, sigma_mk_injective⟩ heq
      subst hJ
      rfl
    · intro I hI
      rw [Finset.mem_erase, SimpleGraph.mem_indepFinsets] at hI
      obtain ⟨⟨i, x⟩, hix⟩ := Finset.nonempty_iff_ne_empty.mpr hI.1
      have hfst : ∀ v ∈ I, v.1 = i := fun v hv ↦
        eq_fst_of_isIndepSet_completeMultipartiteGraph hI.2 hix hv
      let J : Finset (Fin (m i)) := fiberPreimage I i
      refine ⟨⟨i, J⟩, ?_, map_fiberPreimage_eq I hfst⟩
      rw [Finset.mem_sigma, Finset.mem_erase, Finset.mem_powerset]
      refine ⟨Finset.mem_univ i,
        Finset.Nonempty.ne_empty ⟨x, (mem_fiberPreimage I i x).mpr hix⟩,
        Finset.subset_univ J⟩
    · rintro ⟨i, J⟩ _
      rw [Finset.card_map]
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ sum_X_pow_card_erase_empty (m i)

/-- The independence polynomial of the complete multipartite graph $K_{m_1, \dots, m_k}$ in
binomial-sum form:
$$P_G(x) = 1 + \sum_{i=1}^k \sum_{r=1}^{m_i} \binom{m_i}{r} x^r.$$ -/
theorem independencePolynomial_completeMultipartiteGraph_eq_sum_choose
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).independencePolynomial =
      1 + ∑ i : Fin k, ∑ r ∈ Finset.Ico 1 (m i + 1),
        Polynomial.C ((Nat.choose (m i) r : ℕ) : ℤ) * Polynomial.X ^ r := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact independencePolynomial_completeMultipartiteGraph_eq_sum_choose_aux (k' + 1) m

private lemma sum_Ico_choose_mul_X_pow (n : ℕ) :
    ∑ r ∈ Finset.Ico 1 (n + 1), Polynomial.C ((Nat.choose n r : ℕ) : ℤ) * Polynomial.X ^ r =
      (1 + Polynomial.X : Polynomial ℤ) ^ n - 1 := by
  have hbin :
      (1 + Polynomial.X : Polynomial ℤ) ^ n =
        ∑ r ∈ Finset.range (n + 1), Polynomial.C ((Nat.choose n r : ℕ) : ℤ) * Polynomial.X ^ r := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [mul_comm]
  rw [hbin, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp only [Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, mul_one]
  ring

/-- The independence polynomial of the complete multipartite graph $K_{m_1, \dots, m_k}$ in
binomial-power form:
$$P_G(x) = \sum_{i=1}^k (1 + x)^{m_i} - (k - 1).$$ -/
theorem independencePolynomial_completeMultipartiteGraph
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).independencePolynomial =
      (∑ i : Fin k, (1 + Polynomial.X) ^ m i) - Polynomial.C ((k : ℤ) - 1) := by
  rw [independencePolynomial_completeMultipartiteGraph_eq_sum_choose hk m]
  have hsum :
      ∑ i : Fin k, ∑ r ∈ Finset.Ico 1 (m i + 1),
          Polynomial.C ((Nat.choose (m i) r : ℕ) : ℤ) * Polynomial.X ^ r =
        (∑ i : Fin k, (1 + Polynomial.X : Polynomial ℤ) ^ m i) - (k : Polynomial ℤ) := by
    have hterm :
        ∑ i : Fin k, ∑ r ∈ Finset.Ico 1 (m i + 1),
            Polynomial.C ((Nat.choose (m i) r : ℕ) : ℤ) * Polynomial.X ^ r =
          ∑ i : Fin k, ((1 + Polynomial.X : Polynomial ℤ) ^ m i - 1) :=
      Finset.sum_congr rfl fun i _ ↦ sum_Ico_choose_mul_X_pow (m i)
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hk_sub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := (Nat.cast_sub hk).symm
  rw [hsum, hk_sub, map_natCast, Nat.cast_sub hk]
  ring

/-- Evaluating the independence polynomial of $K_{m_1, \dots, m_k}$ (with $m_i \ge 1$) at
$x = -1$ yields $P_G(-1) = 1 - k$. -/
theorem eval_neg_one_independencePolynomial_completeMultipartiteGraph
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i) :
    (SimpleGraph.completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (m i))).independencePolynomial.eval (-1) = 1 - (k : ℤ) := by
  rw [independencePolynomial_completeMultipartiteGraph hk m, Polynomial.eval_sub,
    Polynomial.eval_finsetSum, Polynomial.eval_C]
  have hzero : ∑ i : Fin k, ((1 + Polynomial.X : Polynomial ℤ) ^ m i).eval (-1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
      add_neg_cancel, zero_pow (by have := hm i; omega)]
  rw [hzero]
  ring

end IndependencePolynomial

/-! ### 2. The $\mathfrak{a}$-Invariant and Pseudo-Gorenstein$^{*}$ Characterization -/

section Classification

/-- For $K_{m_1, \dots, m_k}$ with $m_i \ge 1$, the $\mathfrak{a}$-invariant equals `0` if
$k \ge 2$ and $-m_1$ if $k = 1$. -/
theorem aInvariant_completeMultipartiteGraph
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i) :
    aInvariant (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))) =
      if 2 ≤ k then 0 else -((m ⟨0, hk⟩ : ℕ) : ℤ) := by
  split_ifs with hk2
  · rw [aInvariant_eq_zero_iff,
      eval_neg_one_independencePolynomial_completeMultipartiteGraph hk m hm]
    omega
  · have hk1 : k = 1 := by omega
    rw [aInvariant_eq_neg_rootMultiplicityNegOne, rootMultiplicityNegOne_def,
      independencePolynomial_completeMultipartiteGraph hk m]
    have hsub : ((k : ℤ) - 1) = 0 := by omega
    have hsum :
        (∑ i : Fin k, (1 + Polynomial.X : Polynomial ℤ) ^ m i) =
          (Polynomial.X - Polynomial.C (-1 : ℤ)) ^ m ⟨0, hk⟩ := by
      have huniq : Finset.univ = ({⟨0, hk⟩} : Finset (Fin k)) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        have hi := i.isLt
        exact Fin.ext (by omega)
      rw [huniq, Finset.sum_singleton]
      congr 1
      rw [map_neg, map_one, sub_neg_eq_add, add_comm]
    rw [hsub, map_zero, sub_zero, hsum, Polynomial.rootMultiplicity_X_sub_C_pow]

/-- For $K_{m_1, \dots, m_k}$ with $m_i \ge 1$, $\mathfrak{a}(G) = 0$ if and only if $k \ge 2$. -/
theorem aInvariant_completeMultipartiteGraph_eq_zero_iff
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i) :
    aInvariant (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))) = 0 ↔
      2 ≤ k := by
  rw [aInvariant_completeMultipartiteGraph hk m hm]
  split_ifs with hk2
  · exact iff_of_true rfl hk2
  · have hm0 := hm ⟨0, hk⟩
    exact iff_of_false (by omega) hk2

/-- A complete multipartite graph $K_{m_1, \dots, m_k}$ ($m_i \ge 1$) is pseudo-Gorenstein$^{*}$
if and only if $k = 2$ and its independence number is odd. -/
theorem isPseudoGorensteinStar_completeMultipartiteGraph_iff
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i) :
    IsPseudoGorensteinStar
        (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))) ↔
      k = 2 ∧
        Odd (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).indepNum := by
  rw [isPseudoGorensteinStar_iff,
    eval_neg_one_independencePolynomial_completeMultipartiteGraph hk m hm]
  constructor
  · intro h
    rcases Nat.even_or_odd
        (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).indepNum with
        ⟨r, hr⟩ | ⟨r, hr⟩
    · have hpow :
          (-1 : ℤ) ^
              (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).indepNum =
            1 := by
        rw [hr, ← two_mul, pow_mul]
        norm_num
      rw [hpow] at h
      omega
    · have hpow :
          (-1 : ℤ) ^
              (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))).indepNum =
            -1 := by
        rw [hr, pow_add, pow_mul]
        norm_num
      rw [hpow] at h
      exact ⟨by omega, ⟨r, hr⟩⟩
  · rintro ⟨rfl, ⟨r, hr⟩⟩
    rw [hr, pow_add, pow_mul]
    norm_num

/-- A complete multipartite graph $K_{m_1, \dots, m_k}$ ($m_i \ge 1$) is pseudo-Gorenstein$^{*}$
if and only if $k = 2$ and $\max_{1 \le i \le k} m_i$ is odd. -/
theorem isPseudoGorensteinStar_completeMultipartiteGraph_iff_sup
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) (hm : ∀ i : Fin k, 1 ≤ m i) :
    IsPseudoGorensteinStar
        (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (m i))) ↔
      k = 2 ∧ Odd (Finset.univ.sup m) := by
  rw [isPseudoGorensteinStar_completeMultipartiteGraph_iff hk m hm,
    indepNum_completeMultipartiteGraph]

end Classification

/-! ### 3. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Witness 1: The complete bipartite graph $K_{2,3}$ is pseudo-Gorenstein$^{*}$
($k = 2$ and $\alpha(K_{2,3}) = \max(2, 3) = 3$ is odd). -/
theorem isPseudoGorensteinStar_completeMultipartite_two_three :
    IsPseudoGorensteinStar
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (![2, 3] i))) := by
  rw [isPseudoGorensteinStar_completeMultipartiteGraph_iff_sup (by omega) ![2, 3]
    (fun i ↦ by fin_cases i <;> decide)]
  refine ⟨rfl, ?_⟩
  have hsup : (Finset.univ.sup (![2, 3] : Fin 2 → ℕ)) = 3 := by decide
  rw [hsup]
  exact ⟨1, rfl⟩

/-- Witness 2: The complete bipartite graph $K_{2,4}$ has $\mathfrak{a}(K_{2,4}) = 0$
since $k = 2 \ge 2$. -/
theorem aInvariant_completeMultipartite_two_four :
    aInvariant
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (![2, 4] i))) = 0 := by
  rw [aInvariant_completeMultipartiteGraph (by omega) ![2, 4]
    (fun i ↦ by fin_cases i <;> decide)]
  simp

/-- The complete bipartite graph $K_{2,4}$ is not pseudo-Gorenstein$^{*}$ since
$\alpha(K_{2,4}) = \max(2, 4) = 4$ is even. -/
theorem not_isPseudoGorensteinStar_completeMultipartite_two_four :
    ¬ IsPseudoGorensteinStar
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 2 ↦ Fin (![2, 4] i))) := by
  rw [isPseudoGorensteinStar_completeMultipartiteGraph_iff_sup (by omega) ![2, 4]
    (fun i ↦ by fin_cases i <;> decide)]
  have hsup : (Finset.univ.sup (![2, 4] : Fin 2 → ℕ)) = 4 := by decide
  rw [hsup]
  rintro ⟨_, ⟨r, hr⟩⟩
  omega

/-- Witness 3: The complete $3$-partite graph $K_{1,2,3}$ has $\mathfrak{a}(K_{1,2,3}) = 0$
since $k = 3 \ge 2$. -/
theorem aInvariant_completeMultipartite_one_two_three :
    aInvariant
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, 2, 3] i))) = 0 := by
  rw [aInvariant_completeMultipartiteGraph (by omega) ![1, 2, 3]
    (fun i ↦ by fin_cases i <;> decide)]
  simp

/-- The complete $3$-partite graph $K_{1,2,3}$ is not pseudo-Gorenstein$^{*}$ since $k = 3 \neq 2$
(even though $\alpha(K_{1,2,3}) = 3$ is odd and $\mathfrak{a}(K_{1,2,3}) = 0$). -/
theorem not_isPseudoGorensteinStar_completeMultipartite_one_two_three :
    ¬ IsPseudoGorensteinStar
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, 2, 3] i))) := by
  rw [isPseudoGorensteinStar_completeMultipartiteGraph_iff (by omega) ![1, 2, 3]
    (fun i ↦ by fin_cases i <;> decide)]
  rintro ⟨hk, _⟩
  omega

/-- Witness 4: The $1$-partite edgeless graph on $3$ vertices ($k = 1, m = ![3]$) has
$\mathfrak{a}$-invariant equal to `-3`. -/
theorem aInvariant_completeMultipartite_one_part_three :
    aInvariant
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 1 ↦ Fin (![3] i))) = -3 := by
  rw [aInvariant_completeMultipartiteGraph (by omega) ![3]
    (fun i ↦ by fin_cases i; decide)]
  simp

/-- The $1$-partite edgeless graph on $3$ vertices ($k = 1, m = ![3]$) is not
pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_completeMultipartite_one_part_three :
    ¬ IsPseudoGorensteinStar
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 1 ↦ Fin (![3] i))) := by
  rw [isPseudoGorensteinStar_completeMultipartiteGraph_iff (by omega) ![3]
    (fun i ↦ by fin_cases i; decide)]
  rintro ⟨hk, _⟩
  omega

end Witnesses

end Papers.arxiv_2603_08502
