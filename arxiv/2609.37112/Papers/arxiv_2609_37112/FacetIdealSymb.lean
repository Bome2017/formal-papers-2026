module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Huo, Guangjun Zhu, Jiaxin Li, "The
   $\mathrm{v}$-number of powers of ideals associated with chessboard complexes",
   arXiv:2609.37112 (v1), https://arxiv.org/abs/2609.37112. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37112.ChessboardComplex

import Mathlib.Tactic

/-!
# v-Number of Symbolic Powers of Chessboard Facet Ideals

This module formalizes the exact $\mathrm{v}$-number formulas for the facet ideal
$\mathcal{F}(\Delta_{m,n})$ of a chessboard complex $\Delta_{m,n}$ (`chessboardComplex m n`) and
its symbolic powers $\mathcal{F}(\Delta_{m,n})^{(t)}$ (`minimalSymbolicPow t`) over any field `k`
under standard Lean axioms.

## Main declarations

- `chessboardFacetIdeal_one_minimalSymbolicPow_eq_pow`,
  `vNumber_chessboardFacetIdeal_one_pow`, `vNumber_chessboardFacetIdeal_one_minimalSymbolicPow`,
  `vNumber_chessboardFacetIdeal_one`: the prime boundary case `m = 1` (`1 ≤ n`, `1 ≤ t`), where
  `vNumber ((chessboardFacetIdeal k 1 n).minimalSymbolicPow t) = t - 1`.
- `lowbound2_chessboardFacetIdeal`, `erratum_lowbound2_step_counterexample`,
  `vNumber_chessboardFacetIdeal`, `vNumber_chessboardFacetIdeal_of_one_le`: repaired lower bound
  `2 * m - 2 ≤ vNumber (chessboardFacetIdeal k m n)` for `2 ≤ m ≤ n`, counterexample to the
  arbitrary-facet step in the `3 × 3` chessboard complex, and exact identity
  `vNumber (chessboardFacetIdeal k m n) = 2 * m - 2`.
- `lowbound3_chessboardFacetIdeal_minimalSymbolicPow`,
  `vNumber_chessboardFacetIdeal_minimalSymbolicPow`,
  `vNumber_chessboardFacetIdeal_minimalSymbolicPow_of_one_le`: sharp lower bound and exact formula
  `vNumber ((chessboardFacetIdeal k m n).minimalSymbolicPow t) = if m = n then m * t else m * t - 1`
  for `2 ≤ m ≤ n` and `2 ≤ t` (extended to `1 ≤ m ≤ n`).

## Source correspondence

Formalizes Introduction Theorems 4–5 and the symbolic-powers part of Section 4 of
`arXiv:2609.37112v1`
(`vnumberchessboard.tex`):

- Boundary `m = 1`: `vNumber_chessboardFacetIdeal_one_minimalSymbolicPow`,
  `vNumber_chessboardFacetIdeal_one_pow`, `vNumber_chessboardFacetIdeal_one`.
- : `lowbound2_chessboardFacetIdeal` (repaired proof using coupled rook
  completions) and `erratum_lowbound2_step_counterexample`.
-  and Introduction Theorem 4: `vNumber_chessboardFacetIdeal`,
  `vNumber_chessboardFacetIdeal_of_one_le`.
- : `lowbound3_chessboardFacetIdeal_minimalSymbolicPow`.
-  and Introduction Theorem 5:
  `vNumber_chessboardFacetIdeal_minimalSymbolicPow`,
  `vNumber_chessboardFacetIdeal_minimalSymbolicPow_of_one_le`.

## Formalization Notes

In the proof of Lemma `\ref{lowbound2}` (`2 * m - 2 ≤ vNumber (chessboardFacetIdeal k m n)`), after
selecting two distinct vertices `x_{a_1, b_1}, x_{a_2, b_2}` in the facet neighbor set of `A` and
taking arbitrary facets `F'_{a_1, b_1}` and `F'_{a_2, b_2}` of the two induced chessboard
subcomplexes, `arXiv:2609.37112v1` claims that for every column `ℓ` outside `V`, these facets yield
distinct rows `r_1 ≠ r_2` matched to column `ℓ`. Even when `a_1 ≠ a_2` and both facets lie inside
`A`, arbitrary facets of the two induced subcomplexes can match column `ℓ` to the same row, as
witnessed on `chessboardComplex 3 3` by `erratum_lowbound2_step_counterexample`. The lemma statement
itself holds and is proved in `lowbound2_chessboardFacetIdeal` by choosing the second vertex
`(r_1, b_1)` adaptively after finding `(r_1, ℓ) ∈ A` from the first rook completion.
-/

@[expose] public section

namespace Papers.arxiv_2609_37112

open MvPolynomial

/-! ### 1. General helpers for monomial degrees and symbolic power associated primes -/

section Helpers

private lemma isHomogeneous_monomial_one_of_coordVarDeg {V R : Type*} [CommSemiring R]
    (s : V →₀ ℕ) {d : ℕ} (hd : coordVarDeg Set.univ s = d) :
    (monomial s (1 : R)).IsHomogeneous d := by
  refine isHomogeneous_monomial 1 ?_
  rw [Finsupp.degree_apply, ← hd, coordVarDeg_univ]
  rfl

private lemma associatedPrimes_minimalSymbolicPow_subset {V k : Type*} [Field k] [Finite V]
    {J : Ideal (MvPolynomial V k)} (hJ : IsSquarefreeMonomialIdeal J) {t : ℕ} (ht : 1 ≤ t) :
    (J.minimalSymbolicPow t).associatedPrimes ⊆ J.associatedPrimes := by
  classical
  have hsub : J.associatedPrimes ⊆
      Set.range (coordVarIdeal k : Set V → Ideal (MvPolynomial V k)) := by
    intro R hR
    refine ⟨coordVarSet R, ?_⟩
    exact (hJ.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
      (Ideal.ideal_associatedPrimes_eq_quotient J ▸ hR)).symm
  have hfin : J.associatedPrimes.Finite := (Set.finite_range _).subset hsub
  let S : Finset (Ideal (MvPolynomial V k)) := hfin.toFinset
  have hinf : J.minimalSymbolicPow t = S.inf (fun P ↦ P ^ t) := by
    ext f
    rw [hJ.minimalSymbolicPow_eq_iInf_associatedPrimes t, Ideal.mem_iInf, Submodule.mem_finsetInf]
    simp only [Ideal.mem_iInf, S, hfin.mem_toFinset]
  intro Q hQ
  have hnoeth : IsNoetherianRing (MvPolynomial V k) := MvPolynomial.isNoetherianRing
  obtain ⟨hQp, g, hg⟩ :=
    (Submodule.isAssociatedPrime_iff (N := J.minimalSymbolicPow t) (I := Q)).mp
      (Submodule.AssociatePrimes.mem_iff.mp hQ)
  have hcol_inf : S.inf (fun P ↦ (P ^ t).colon ({g} : Set (MvPolynomial V k))) = Q := by
    rw [hg, hinf]
    ext r
    simp only [Submodule.mem_finsetInf, Submodule.mem_colon_singleton, smul_eq_mul]
  obtain ⟨P, hPS, hPQ⟩ := (Ideal.IsPrime.inf_le' hQp).mp hcol_inf.le
  have hPJ : P ∈ J.associatedPrimes := hfin.mem_toFinset.mp hPS
  have hPT : P = coordVarIdeal k (coordVarSet P) :=
    hJ.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
      (Ideal.ideal_associatedPrimes_eq_quotient J ▸ hPJ)
  have hPprim : (P ^ t).IsPPrimary P := by
    rw [hPT]
    exact isPPrimary_coordVarIdeal_pow (R := k) (coordVarSet P) ht
  have hg_not : g ∉ P ^ t := by
    intro hmem
    apply hQp.ne_top
    refine eq_top_iff.mpr (le_trans ?_ hPQ)
    intro r _
    rw [Submodule.mem_colon_singleton, smul_eq_mul]
    exact (P ^ t).mul_mem_left r hmem
  have hcol_prim : ((P ^ t).colon ({g} : Set (MvPolynomial V k))).IsPPrimary P :=
    hPprim.colon_singleton_of_notMem hg_not
  have hP_le_Q : P ≤ Q := by
    rw [← hcol_prim.radical_eq, ← hQp.radical]
    exact Ideal.radical_mono hPQ
  have hQ_le_P : Q ≤ P := by
    rw [← hcol_inf]
    exact (Finset.inf_le hPS).trans hcol_prim.le
  exact (le_antisymm hQ_le_P hP_le_Q) ▸ hPJ

end Helpers

/-! ### 2. Boundary case `m = 1` -/

section BoundaryOne

/-- When `m = 1` and `1 ≤ n`, `(chessboardFacetIdeal k 1 n).minimalSymbolicPow t` equals
`chessboardFacetIdeal k 1 n ^ t`. -/
theorem chessboardFacetIdeal_one_minimalSymbolicPow_eq_pow {k : Type*} [Field k] {n : ℕ}
    (hn : 1 ≤ n) (t : ℕ) :
    (chessboardFacetIdeal k 1 n).minimalSymbolicPow t = chessboardFacetIdeal k 1 n ^ t := by
  have heq : chessboardFacetIdeal k 1 n = coordVarIdeal k (Set.univ : Set (Fin 1 × Fin n)) := by
    rw [chessboardFacetIdeal_one_eq_idealOfVars k hn, coordVarIdeal_univ]
  have hprime : (coordVarIdeal k (Set.univ : Set (Fin 1 × Fin n))).IsPrime :=
    isPrime_coordVarIdeal k Set.univ
  rw [heq, Ideal.minimalSymbolicPow_of_isPrime, coordVarIdeal_symbolicPow_eq_pow]

/-- For `m = 1`, `1 ≤ n`, and `1 ≤ t`, `vNumber (chessboardFacetIdeal k 1 n ^ t) = t - 1`. -/
theorem vNumber_chessboardFacetIdeal_one_pow {k : Type*} [Field k] {n t : ℕ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) :
    vNumber (chessboardFacetIdeal k 1 n ^ t) = t - 1 := by
  have heq : chessboardFacetIdeal k 1 n = coordVarIdeal k (Set.univ : Set (Fin 1 × Fin n)) := by
    rw [chessboardFacetIdeal_one_eq_idealOfVars k hn, coordVarIdeal_univ]
  have hmon : IsMonomialIdeal (chessboardFacetIdeal k 1 n ^ t) :=
    (isMonomialIdeal_chessboardFacetIdeal k 1 n).pow t
  have hge : t - 1 ≤ vNumber (chessboardFacetIdeal k 1 n ^ t) := by
    have hα := hmon.alphaDeg_sub_one_le_vNumber
    rw [alphaDeg_chessboardFacetIdeal_pow hn t, one_mul] at hα
    exact hα
  let P : Ideal (MvPolynomial (Fin 1 × Fin n) k) := coordVarIdeal k Set.univ
  let s : (Fin 1 × Fin n) →₀ ℕ := Finsupp.single (0, ⟨0, hn⟩) (t - 1)
  have hs_deg : coordVarDeg Set.univ s = t - 1 := coordVarDeg_single_of_mem (Set.mem_univ _) _
  have hcol : (P ^ t).colon ({monomial s (1 : k)} : Set (MvPolynomial (Fin 1 × Fin n) k)) = P := by
    refine le_antisymm ?_ ?_
    · intro f hf
      rw [mem_coordVarIdeal_iff]
      intro α hα
      have hα_col : monomial α (1 : k) ∈
          (P ^ t).colon ({monomial s (1 : k)} : Set (MvPolynomial (Fin 1 × Fin n) k)) :=
        (((isMonomialIdeal_coordVarIdeal k Set.univ).pow t).isMonomialIdeal_colon_singleton_monomial
          s).mem_iff.mp hf α hα
      rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul,
        monomial_mem_coordVarIdeal_pow_iff, coordVarDeg_add, hs_deg] at hα_col
      exact (one_le_coordVarDeg_iff Set.univ α).mp (by omega)
    · have hle_span : coordVarIdeal k (Set.univ : Set (Fin 1 × Fin n)) ≤
          (P ^ t).colon ({monomial s (1 : k)} : Set (MvPolynomial (Fin 1 × Fin n) k)) := by
        rw [coordVarIdeal_def, Ideal.span_le]
        rintro _ ⟨v, _, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
          one_mul]
        dsimp only [P]
        rw [monomial_mem_coordVarIdeal_pow_iff, coordVarDeg_add,
          coordVarDeg_single_of_mem (Set.mem_univ _), hs_deg]
        omega
      exact hle_span
  have hP_ass : P ∈ (chessboardFacetIdeal k 1 n ^ t).associatedPrimes := by
    rw [heq]
    exact ((isMonomialIdeal_coordVarIdeal k Set.univ).pow
      t).mem_associatedPrimes_iff_exists_monomial_colon Set.univ |>.mpr ⟨s, hcol⟩
  have hcol' : (chessboardFacetIdeal k 1 n ^ t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin 1 × Fin n) k)) = P := by
    rwa [heq]
  exact le_antisymm
    (vNumber_le_of_isHomogeneous_colon_eq hP_ass
      (isHomogeneous_monomial_one_of_coordVarDeg s hs_deg) hcol')
    hge

/-- For `m = 1`, `1 ≤ n`, and `1 ≤ t`, the `v`-number of the `t`-th symbolic power of
`chessboardFacetIdeal k 1 n` is `t - 1`. -/
theorem vNumber_chessboardFacetIdeal_one_minimalSymbolicPow {k : Type*} [Field k] {n t : ℕ}
    (hn : 1 ≤ n) (ht : 1 ≤ t) :
    vNumber ((chessboardFacetIdeal k 1 n).minimalSymbolicPow t) = t - 1 := by
  rw [chessboardFacetIdeal_one_minimalSymbolicPow_eq_pow hn t]
  exact vNumber_chessboardFacetIdeal_one_pow hn ht

/-- For `m = 1` and `1 ≤ n`, `vNumber (chessboardFacetIdeal k 1 n) = 0`. -/
theorem vNumber_chessboardFacetIdeal_one {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n) :
    vNumber (chessboardFacetIdeal k 1 n) = 0 := by
  simpa using vNumber_chessboardFacetIdeal_one_pow (k := k) hn le_rfl

end BoundaryOne

/-! ### 3. Repaired lower bound for `vNumber (chessboardFacetIdeal k m n)` and counterexample -/

section FacetVNumber

private lemma exists_rookEmbedding_of_mem_product {m n : ℕ} (hmn : m ≤ n)
    {A : Finset (Fin m × Fin n)} {U : Finset (Fin m)} {V : Finset (Fin n)}
    (hIndep : (chessboardComplex m n).IsFacetIndep (A : Set (Fin m × Fin n)))
    (hN : (chessboardComplex m n).facetNeighborSet (A : Set (Fin m × Fin n)) =
      ((U ×ˢ V : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)))
    (hsum : U.card + V.card = n + 1)
    {a : Fin m} {b : Fin n} (haU : a ∈ U) (hbV : b ∈ V) :
    ∃ q : Fin m ↪ Fin n, q a = b ∧ (∀ i : Fin m, i ≠ a → (i, q i) ∈ A) ∧
      (U.erase a).image q = Finset.univ \ V ∧ (∀ r : Fin m, r ∉ U → q r ∈ V) := by
  have hab_N : (a, b) ∈ (chessboardComplex m n).facetNeighborSet (A : Set (Fin m × Fin n)) := by
    rw [hN]
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨haU, hbV⟩)
  obtain ⟨G, hGfacet, hGins⟩ := LowerSet.mem_facetNeighborSet_iff.mp hab_N
  obtain ⟨q, rfl⟩ := (isFacet_chessboardComplex_iff hmn).mp hGfacet
  have hab_G : (a, b) ∈ rookGraph q := by
    by_contra hnot
    refine hIndep hGfacet fun y hy ↦ (Set.mem_insert_iff.mp (hGins hy)).resolve_left ?_
    exact fun heq ↦ hnot (heq ▸ Finset.mem_coe.mp hy)
  have hqa : q a = b := mem_rookGraph_iff.mp hab_G
  have hmemA : ∀ i : Fin m, i ≠ a → (i, q i) ∈ A := fun i hia ↦ Finset.mem_coe.mp <|
    (Set.mem_insert_iff.mp (hGins (Finset.mem_coe.mpr (mem_rookGraph_iff.mpr rfl)))).resolve_left
      fun heq ↦ hia (Prod.ext_iff.mp heq).1
  have hdisj := LowerSet.disjoint_facetNeighborSet_of_isFacetIndep hIndep
  have himg_sub : (U.erase a).image q ⊆ Finset.univ \ V := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hia, hiU⟩ := Finset.mem_erase.mp hi
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hqV ↦ Set.disjoint_left.mp hdisj ?_
      (Finset.mem_coe.mpr (hmemA i hia))⟩
    rw [hN]
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hiU, hqV⟩)
  have himg_card : ((U.erase a).image q).card = (Finset.univ \ V).card := by
    rw [Finset.card_image_of_injective _ q.injective, Finset.card_erase_of_mem haU,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hVle : V.card ≤ n := by simpa using Finset.card_le_univ V
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨a, haU⟩
    omega
  have himg_eq : (U.erase a).image q = Finset.univ \ V :=
    Finset.eq_of_subset_of_card_le himg_sub (le_of_eq himg_card.symm)
  refine ⟨q, hqa, hmemA, himg_eq, fun r hrU ↦ ?_⟩
  by_contra hrnotV
  have hmem : q r ∈ (U.erase a).image q := by
    rw [himg_eq]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrnotV⟩
  obtain ⟨i, hi, hiq⟩ := Finset.mem_image.mp hmem
  exact hrU (q.injective hiq ▸ Finset.erase_subset a U hi)

/-- Repaired lower bound: over any field `k`, for `2 ≤ m ≤ n`,
`2 * m - 2 ≤ vNumber (chessboardFacetIdeal k m n)`. -/
theorem lowbound2_chessboardFacetIdeal {k : Type*} [Field k] {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    2 * m - 2 ≤ vNumber (chessboardFacetIdeal k m n) := by
  classical
  rw [chessboardFacetIdeal_def, vNumber_facetIdeal_eq_sInf_card_assocFacetIndepSets]
  obtain ⟨Aset, hAset⟩ := LowerSet.nonempty_assocFacetIndepSets_iff.mpr
    (empty_notMem_facets_chessboardComplex (by omega) hmn)
  let A₀ : Finset (Fin m × Fin n) := Aset.toFinite.toFinset
  have hne : {d : ℕ | ∃ A : Finset (Fin m × Fin n),
      (A : Set (Fin m × Fin n)) ∈ (chessboardComplex m n).assocFacetIndepSets ∧
        A.card = d}.Nonempty :=
    ⟨A₀.card, A₀, by simpa [A₀, Aset.toFinite.coe_toFinset] using hAset, rfl⟩
  refine le_csInf hne ?_
  rintro d ⟨A, hA, rfl⟩
  obtain ⟨hIndep, hMinVC⟩ := LowerSet.mem_assocFacetIndepSets_iff.mp hA
  obtain ⟨U, V, hsum, hN⟩ := (isMinimalVertexCover_chessboardComplex_iff hmn).mp hMinVC
  obtain ⟨hUpos, hVpos⟩ := product_nonempty_of_card_add_eq hmn hsum
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp hUpos
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp hVpos
  let U_miss : Finset (Fin m) := Finset.univ \ U
  let V_miss : Finset (Fin n) := Finset.univ \ V
  have hcol_ge : ∀ ℓ ∈ V_miss, 2 ≤ (A ∩ (U ×ˢ {ℓ})).card := by
    intro ℓ hℓ
    have hℓ_sdiff : ℓ ∈ Finset.univ \ V := hℓ
    obtain ⟨q₁, _, hmemA₁, himg₁, _⟩ :=
      exists_rookEmbedding_of_mem_product hmn hIndep hN hsum ha₁ hb₁
    have hℓ₁ : ℓ ∈ (U.erase a₁).image q₁ := by rw [himg₁]; exact hℓ_sdiff
    obtain ⟨r₁, hr₁, hr₁q⟩ := Finset.mem_image.mp hℓ₁
    obtain ⟨hr₁a, hr₁U⟩ := Finset.mem_erase.mp hr₁
    obtain ⟨q₂, _, hmemA₂, himg₂, _⟩ :=
      exists_rookEmbedding_of_mem_product hmn hIndep hN hsum hr₁U hb₁
    have hℓ₂ : ℓ ∈ (U.erase r₁).image q₂ := by rw [himg₂]; exact hℓ_sdiff
    obtain ⟨r₂, hr₂, hr₂q⟩ := Finset.mem_image.mp hℓ₂
    obtain ⟨hr₂r₁, hr₂U⟩ := Finset.mem_erase.mp hr₂
    have h1mem : (r₁, ℓ) ∈ A := by rw [← hr₁q]; exact hmemA₁ r₁ hr₁a
    have h2mem : (r₂, ℓ) ∈ A := by rw [← hr₂q]; exact hmemA₂ r₂ hr₂r₁
    have hne12 : (r₁, ℓ) ≠ (r₂, ℓ) := fun h ↦ hr₂r₁ (congrArg Prod.fst h).symm
    have hsub : ({(r₁, ℓ), (r₂, ℓ)} : Finset (Fin m × Fin n)) ⊆ A ∩ (U ×ˢ {ℓ}) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨h1mem,
          Finset.mem_product.mpr ⟨hr₁U, Finset.mem_singleton_self _⟩⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_inter.mpr ⟨h2mem,
          Finset.mem_product.mpr ⟨hr₂U, Finset.mem_singleton_self _⟩⟩
    exact (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card hsub)
  have hrow_ge : ∀ r ∈ U_miss, 2 ≤ (A ∩ ({r} ×ˢ V)).card := by
    intro r hr
    have hrU : r ∉ U := (Finset.mem_sdiff.mp hr).2
    have hra₁ : r ≠ a₁ := fun h ↦ hrU (h ▸ ha₁)
    obtain ⟨q₁, _, hmemA₁, _, hrV₁⟩ :=
      exists_rookEmbedding_of_mem_product hmn hIndep hN hsum ha₁ hb₁
    have hc₁V : q₁ r ∈ V := hrV₁ r hrU
    obtain ⟨q₂, hq₂a, hmemA₂, _, hrV₂⟩ :=
      exists_rookEmbedding_of_mem_product hmn hIndep hN hsum ha₁ hc₁V
    have hc₂V : q₂ r ∈ V := hrV₂ r hrU
    have hc_ne : q₁ r ≠ q₂ r := fun h ↦ hra₁ (q₂.injective (hq₂a.trans h)).symm
    have hne12 : (r, q₁ r) ≠ (r, q₂ r) := fun h ↦ hc_ne (congrArg Prod.snd h)
    have hsub : ({(r, q₁ r), (r, q₂ r)} : Finset (Fin m × Fin n)) ⊆ A ∩ ({r} ×ˢ V) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨hmemA₁ r hra₁,
          Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hc₁V⟩⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_inter.mpr ⟨hmemA₂ r hra₁,
          Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hc₂V⟩⟩
    exact (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card hsub)
  have hS₁_eq : A ∩ (U ×ˢ V_miss) = V_miss.biUnion (fun ℓ ↦ A ∩ (U ×ˢ {ℓ})) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨fun ⟨hxA, hxU, hxV⟩ ↦ ⟨x.2, hxV, hxA, hxU, rfl⟩,
      fun ⟨ℓ, hℓ, hxA, hxU, hxℓ⟩ ↦ ⟨hxA, hxU, hxℓ ▸ hℓ⟩⟩
  have hS₂_eq : A ∩ (U_miss ×ˢ V) = U_miss.biUnion (fun r ↦ A ∩ ({r} ×ˢ V)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨fun ⟨hxA, hxU, hxV⟩ ↦ ⟨x.1, hxU, hxA, rfl, hxV⟩,
      fun ⟨r, hr, hxA, hxr, hxV⟩ ↦ ⟨hxA, hxr ▸ hr, hxV⟩⟩
  have hS₁_card : (A ∩ (U ×ˢ V_miss)).card = ∑ ℓ ∈ V_miss, (A ∩ (U ×ˢ {ℓ})).card := by
    rw [hS₁_eq]
    refine Finset.card_biUnion fun ℓ₁ _ ℓ₂ _ hne ↦ ?_
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hx₁).2).2
    have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hx₂).2).2
    exact hne (h1.symm.trans h2)
  have hS₂_card : (A ∩ (U_miss ×ˢ V)).card = ∑ r ∈ U_miss, (A ∩ ({r} ×ˢ V)).card := by
    rw [hS₂_eq]
    refine Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ ?_
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hx₁).2).1
    have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp (Finset.mem_inter.mp hx₂).2).1
    exact hne (h1.symm.trans h2)
  have hdisj : Disjoint (A ∩ (U ×ˢ V_miss)) (A ∩ (U_miss ×ˢ V)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_inter.mp hx₂).2).1).2
      (Finset.mem_product.mp (Finset.mem_inter.mp hx₁).2).1
  have hle_A : (A ∩ (U ×ˢ V_miss)).card + (A ∩ (U_miss ×ˢ V)).card ≤ A.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hV_miss_card : V_miss.card = U.card - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hVle : V.card ≤ n := by simpa using Finset.card_le_univ V
    omega
  have hU_miss_card : U_miss.card = m - U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hUle : U.card ≤ m := by simpa using Finset.card_le_univ U
  have hsum₁ : 2 * V_miss.card ≤ (A ∩ (U ×ˢ V_miss)).card := by
    rw [hS₁_card]
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hcol_ge
  have hsum₂ : 2 * U_miss.card ≤ (A ∩ (U_miss ×ˢ V)).card := by
    rw [hS₂_card]
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hrow_ge
  omega

/-- Counterexample on the `3 × 3` chessboard complex `chessboardComplex 3 3` showing that picking
two distinct vertices `x₁ = (0, 2)` and `x₂ = (1, 2)` in `facetNeighborSet A` and arbitrary facets
`F'₁, F'₂ ⊂ A` of the induced subcomplexes on `W₁` and `W₂` fails to guarantee distinct rows for
column `1` (both facets place a rook at `(2, 1)`). -/
theorem erratum_lowbound2_step_counterexample :
    let A : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun x : Fin 3 × Fin 3 ↦ x.2 ≠ 2
    let W₁ : Set (Fin 3 × Fin 3) :=
      {i : Fin 3 × Fin 3 | i.1 ∈ Finset.univ.erase 0 ∧ i.2 ∈ ({0, 1} : Finset (Fin 3))}
    let W₂ : Set (Fin 3 × Fin 3) :=
      {i : Fin 3 × Fin 3 | i.1 ∈ Finset.univ.erase 1 ∧ i.2 ∈ ({0, 1} : Finset (Fin 3))}
    let F'₁ : Finset (Fin 3 × Fin 3) := {(1, 0), (2, 1)}
    let F'₂ : Finset (Fin 3 × Fin 3) := {(0, 0), (2, 1)}
    (A : Set (Fin 3 × Fin 3)) ∈ (chessboardComplex 3 3).assocFacetIndepSets ∧
    (chessboardComplex 3 3).facetNeighborSet (A : Set (Fin 3 × Fin 3)) =
      ((Finset.univ ×ˢ ({2} : Finset (Fin 3)) : Finset (Fin 3 × Fin 3)) :
        Set (Fin 3 × Fin 3)) ∧
    ((0, 2) : Fin 3 × Fin 3) ∈
      (chessboardComplex 3 3).facetNeighborSet (A : Set (Fin 3 × Fin 3)) ∧
    ((1, 2) : Fin 3 × Fin 3) ∈
      (chessboardComplex 3 3).facetNeighborSet (A : Set (Fin 3 × Fin 3)) ∧
    ((0, 2) : Fin 3 × Fin 3) ≠ (1, 2) ∧
    (chessboardComplex 3 3 ⊓ LowerSet.Iic W₁).IsFacet (F'₁ : Set (Fin 3 × Fin 3)) ∧
    (chessboardComplex 3 3 ⊓ LowerSet.Iic W₂).IsFacet (F'₂ : Set (Fin 3 × Fin 3)) ∧
    F'₁ ⊂ A ∧ F'₂ ⊂ A ∧ F'₁.card = 2 ∧ F'₂.card = 2 ∧
    (∀ p ∈ F'₁, ∀ q ∈ F'₂, p.2 = 1 → q.2 = 1 → p.1 = q.1) := by
  intro A W₁ W₂ F'₁ F'₂
  have hIndep : (chessboardComplex 3 3).IsFacetIndep (A : Set (Fin 3 × Fin 3)) := by
    intro G hG hGA
    obtain ⟨q, rfl⟩ := (isFacet_chessboardComplex_iff (le_rfl : 3 ≤ 3)).mp hG
    have himg : Finset.univ.image q ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      have hiA : (i, q i) ∈ A :=
        Finset.mem_coe.mp (hGA (Finset.mem_coe.mpr (mem_rookGraph_iff.mpr rfl)))
      have hne2 : q i ≠ 2 := (Finset.mem_filter.mp hiA).2
      have hlt : (q i).val < 3 := (q i).isLt
      rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
      have hne2' : (q i).val ≠ 2 := fun h ↦ hne2 (Fin.ext h)
      omega
    have hcard := (Finset.card_le_card himg).trans (by decide : ({0, 1} : Finset (Fin 3)).card ≤ 2)
    rw [Finset.card_image_of_injective _ q.injective, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hN : (chessboardComplex 3 3).facetNeighborSet (A : Set (Fin 3 × Fin 3)) =
      ((Finset.univ ×ˢ ({2} : Finset (Fin 3)) : Finset (Fin 3 × Fin 3)) :
        Set (Fin 3 × Fin 3)) := by
    ext x
    simp only [LowerSet.mem_facetNeighborSet_iff, isFacet_chessboardComplex_iff (le_rfl : 3 ≤ 3),
      Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_singleton, true_and]
    constructor
    · rintro ⟨G, ⟨q, rfl⟩, hGins⟩
      have hbij : Function.Bijective q :=
        (Fintype.bijective_iff_injective_and_card q).mpr ⟨q.injective, rfl⟩
      obtain ⟨i, hi⟩ := hbij.surjective 2
      rcases Set.mem_insert_iff.mp
          (hGins (Finset.mem_coe.mpr ((mem_rookGraph_iff (x := (i, 2))).mpr hi))) with
        heq | hiA
      · exact (congrArg Prod.snd heq).symm
      · exact False.elim ((Finset.mem_filter.mp (Finset.mem_coe.mp hiA)).2 rfl)
    · intro hx2
      have hprod : ∃ q : Fin 3 ↪ Fin 3, q x.1 = 2 ∧ ∀ i : Fin 3, i ≠ x.1 → q i ≠ 2 := by
        rcases x with ⟨i₀, j₀⟩
        dsimp only at hx2
        subst hx2
        fin_cases i₀
        · refine ⟨⟨![2, 0, 1], by decide⟩, rfl, fun i hi ↦ ?_⟩; fin_cases i <;> simp_all
        · refine ⟨⟨![0, 2, 1], by decide⟩, rfl, fun i hi ↦ ?_⟩; fin_cases i <;> simp_all
        · refine ⟨⟨![0, 1, 2], by decide⟩, rfl, fun i hi ↦ ?_⟩; fin_cases i <;> simp_all
      obtain ⟨q, hqx, hqne⟩ := hprod
      refine ⟨(rookGraph q : Set (Fin 3 × Fin 3)), ⟨q, rfl⟩, fun y hy ↦ ?_⟩
      have hqy : q y.1 = y.2 := mem_rookGraph_iff.mp (Finset.mem_coe.mp hy)
      by_cases hyx : y.1 = x.1
      · exact Or.inl (Prod.ext hyx (by rw [← hqy, hyx, hqx, hx2]))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hqy ▸ hqne y.1 hyx⟩))
  have hMinVC : (chessboardComplex 3 3).IsMinimalVertexCover
      ((chessboardComplex 3 3).facetNeighborSet (A : Set (Fin 3 × Fin 3))) := by
    rw [hN, isMinimalVertexCover_chessboardComplex_iff (le_rfl : 3 ≤ 3)]
    exact ⟨Finset.univ, {2}, by decide, rfl⟩
  have hF₁_mem : (F'₁ : Set (Fin 3 × Fin 3)) ∈ chessboardComplex 3 3 := by
    rw [mem_chessboardComplex_iff]
    constructor <;> intro a ha b hb h
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at h; exact False.elim (by revert h; decide)
      · rw [Finset.mem_singleton.mp ha'] at h; exact False.elim (by revert h; decide)
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at h; exact False.elim (by revert h; decide)
      · rw [Finset.mem_singleton.mp ha'] at h; exact False.elim (by revert h; decide)
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
  have hF₂_mem : (F'₂ : Set (Fin 3 × Fin 3)) ∈ chessboardComplex 3 3 := by
    rw [mem_chessboardComplex_iff]
    constructor <;> intro a ha b hb h
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at h; exact False.elim (by revert h; decide)
      · rw [Finset.mem_singleton.mp ha'] at h; exact False.elim (by revert h; decide)
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | ha' <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at h; exact False.elim (by revert h; decide)
      · rw [Finset.mem_singleton.mp ha'] at h; exact False.elim (by revert h; decide)
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
  have hF₁ : (chessboardComplex 3 3 ⊓ LowerSet.Iic W₁).IsFacet (F'₁ : Set (Fin 3 × Fin 3)) := by
    rw [LowerSet.isFacet_iff]
    refine ⟨⟨hF₁_mem, fun x hx ↦ ?_⟩, fun T ⟨hTcc, hTW⟩ hF₁T x hxT ↦ ?_⟩
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
      · simp [W₁]
      · rw [Finset.mem_singleton.mp hx']; simp [W₁]
    · have hne0 : x.1.val ≠ 0 := fun h ↦
        (Finset.mem_erase.mp (hTW hxT).1).1 (Fin.ext h)
      have hlt := x.1.isLt
      have hx1 : x.1 = 1 ∨ x.1 = 2 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
      rcases hx1 with h1 | h2
      · have h10 : ((1, 0) : Fin 3 × Fin 3) ∈ T := hF₁T (by simp [F'₁])
        rw [(mem_chessboardComplex_iff.mp hTcc).1 hxT h10 (by simp [h1])]
        exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      · have h21 : ((2, 1) : Fin 3 × Fin 3) ∈ T := hF₁T (by simp [F'₁])
        rw [(mem_chessboardComplex_iff.mp hTcc).1 hxT h21 (by simp [h2])]
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hF₂ : (chessboardComplex 3 3 ⊓ LowerSet.Iic W₂).IsFacet (F'₂ : Set (Fin 3 × Fin 3)) := by
    rw [LowerSet.isFacet_iff]
    refine ⟨⟨hF₂_mem, fun x hx ↦ ?_⟩, fun T ⟨hTcc, hTW⟩ hF₂T x hxT ↦ ?_⟩
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
      · simp [W₂]
      · rw [Finset.mem_singleton.mp hx']; simp [W₂]
    · have hne1 : x.1.val ≠ 1 := fun h ↦
        (Finset.mem_erase.mp (hTW hxT).1).1 (Fin.ext h)
      have hlt := x.1.isLt
      have hx1 : x.1 = 0 ∨ x.1 = 2 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
      rcases hx1 with h0 | h2
      · have h00 : ((0, 0) : Fin 3 × Fin 3) ∈ T := hF₂T (by simp [F'₂])
        rw [(mem_chessboardComplex_iff.mp hTcc).1 hxT h00 (by simp [h0])]
        exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
      · have h21 : ((2, 1) : Fin 3 × Fin 3) ∈ T := hF₂T (by simp [F'₂])
        rw [(mem_chessboardComplex_iff.mp hTcc).1 hxT h21 (by simp [h2])]
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  refine ⟨⟨hIndep, hMinVC⟩, hN, by rw [hN]; simp, by rw [hN]; simp, by decide, hF₁, hF₂,
    by decide, by decide, by decide, by decide, fun p hp q hq hp1 hq1 ↦ ?_⟩
  rcases Finset.mem_insert.mp hp with rfl | hp' <;>
    rcases Finset.mem_insert.mp hq with rfl | hq'
  · simp at hp1
  · rw [Finset.mem_singleton.mp hq']; simp at hp1
  · simp at hq1
  · rw [Finset.mem_singleton.mp hp', Finset.mem_singleton.mp hq']

/-- Exact `v`-number of `chessboardFacetIdeal k m n` over any field `k` for `2 ≤ m ≤ n`:
`vNumber (chessboardFacetIdeal k m n) = 2 * m - 2`. -/
theorem vNumber_chessboardFacetIdeal {k : Type*} [Field k] {m n : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) :
    vNumber (chessboardFacetIdeal k m n) = 2 * m - 2 := by
  classical
  refine le_antisymm ?_ (lowbound2_chessboardFacetIdeal hm hmn)
  let r₀ : Fin m := ⟨0, by omega⟩
  let A : Finset (Fin m × Fin n) :=
    (Finset.univ.erase r₀).biUnion fun i ↦
      if hi : 1 ≤ i.val then
        {(i, ⟨i.val - 1, by omega⟩), (i, ⟨i.val, by omega⟩)}
      else ∅
  have hA_card : A.card = 2 * m - 2 := by
    dsimp only [A]
    rw [Finset.card_biUnion]
    · have hsum : ∑ i ∈ Finset.univ.erase r₀,
          (if hi : 1 ≤ i.val then
            ({(i, ⟨i.val - 1, by omega⟩), (i, ⟨i.val, by omega⟩)} : Finset (Fin m × Fin n))
          else ∅).card = ∑ _ ∈ Finset.univ.erase r₀, 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir₀ : i ≠ r₀ := (Finset.mem_erase.mp hi).1
        have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hir₀ (Fin.ext h)
        rw [dite_eq_left hi1]
        have hne : (i, (⟨i.val - 1, by omega⟩ : Fin n)) ≠ (i, ⟨i.val, by omega⟩) := fun h ↦ by
          have h2 := congrArg (fun x : Fin m × Fin n ↦ x.2.val) h
          dsimp only at h2
          omega
        exact Finset.card_pair hne
      rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    · intro i₁ hi₁_mem i₂ hi₂_mem hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hi₁ : 1 ≤ i₁.val :=
        Nat.one_le_iff_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi₁_mem).1 (Fin.ext h)
      have hi₂ : 1 ≤ i₂.val :=
        Nat.one_le_iff_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hi₂_mem).1 (Fin.ext h)
      dsimp only at hx₁ hx₂
      rw [dite_eq_left hi₁] at hx₁
      rw [dite_eq_left hi₂] at hx₂
      rcases Finset.mem_insert.mp hx₁ with rfl | hx₁'
      · rcases Finset.mem_insert.mp hx₂ with h | hx₂'
        · exact hne (congrArg Prod.fst h)
        · rw [Finset.mem_singleton] at hx₂'; exact hne (congrArg Prod.fst hx₂')
      · rw [Finset.mem_singleton] at hx₁'
        subst hx₁'
        rcases Finset.mem_insert.mp hx₂ with h | hx₂'
        · exact hne (congrArg Prod.fst h)
        · rw [Finset.mem_singleton] at hx₂'; exact hne (congrArg Prod.fst hx₂')
  have hA_no0 : ∀ x ∈ A, x.1 ≠ r₀ := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    have hir₀ : i ≠ r₀ := (Finset.mem_erase.mp hi).1
    have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hir₀ (Fin.ext h)
    rw [dite_eq_left hi1] at hxi
    rcases Finset.mem_insert.mp hxi with rfl | hxi'
    · exact hir₀
    · rw [Finset.mem_singleton.mp hxi']; exact hir₀
  have hIndep : (chessboardComplex m n).IsFacetIndep (A : Set (Fin m × Fin n)) := by
    intro G hG hGA
    obtain ⟨q, rfl⟩ := (isFacet_chessboardComplex_iff hmn).mp hG
    have h0q : (r₀, q r₀) ∈ A :=
      Finset.mem_coe.mp (hGA (Finset.mem_coe.mpr ((mem_rookGraph_iff (x := (r₀, q r₀))).mpr rfl)))
    exact hA_no0 _ h0q rfl
  have hN : (chessboardComplex m n).facetNeighborSet (A : Set (Fin m × Fin n)) =
      ((({r₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) : Finset (Fin m × Fin n)) :
        Set (Fin m × Fin n)) := by
    ext x
    simp only [LowerSet.mem_facetNeighborSet_iff, isFacet_chessboardComplex_iff hmn,
      Finset.mem_coe, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨G, ⟨q, rfl⟩, hGins⟩
      rcases Set.mem_insert_iff.mp
          (hGins (Finset.mem_coe.mpr ((mem_rookGraph_iff (x := (r₀, q r₀))).mpr rfl))) with
        heq | h0A
      · exact (congrArg Prod.fst heq).symm
      · exact False.elim (hA_no0 _ (Finset.mem_coe.mp h0A) rfl)
    · intro hx0
      rcases x with ⟨i₀, j⟩
      dsimp only at hx0
      subst hx0
      have hq : ∃ q : Fin m ↪ Fin n, q r₀ = j ∧
          ∀ i : Fin m, i ≠ r₀ → q i = ⟨i.val - 1, by omega⟩ ∨ q i = ⟨i.val, by omega⟩ := by
        by_cases hj : j.val < m - 1
        · let qFun : Fin m → Fin n := fun i ↦
            if i.val = 0 then j
            else if i.val ≤ j.val then ⟨i.val - 1, by omega⟩
            else ⟨i.val, by omega⟩
          have hq_inj : Function.Injective qFun := by
            intro a b heq
            dsimp only [qFun] at heq
            by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
            · exact Fin.ext (ha0.trans hb0.symm)
            · rw [ite_eq_left ha0, ite_eq_right hb0] at heq
              split_ifs at heq with hb1 <;>
                · have := congrArg Fin.val heq; dsimp only at this; omega
            · rw [ite_eq_right ha0, ite_eq_left hb0] at heq
              split_ifs at heq with ha1 <;>
                · have := congrArg Fin.val heq; dsimp only at this; omega
            · rw [ite_eq_right ha0, ite_eq_right hb0] at heq
              split_ifs at heq with ha1 hb1
              · have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
              · have := congrArg Fin.val heq; dsimp only at this; omega
              · have := congrArg Fin.val heq; dsimp only at this; omega
              · have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
          refine ⟨⟨qFun, hq_inj⟩, by simp [qFun, r₀], fun i hi ↦ ?_⟩
          have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          dsimp only [Function.Embedding.coeFn_mk, qFun]
          rw [ite_eq_right hi0]
          split_ifs <;> [left; right] <;> rfl
        · let qFun : Fin m → Fin n := fun i ↦
            if i.val = 0 then j else ⟨i.val - 1, by omega⟩
          have hq_inj : Function.Injective qFun := by
            intro a b heq
            dsimp only [qFun] at heq
            by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
            · exact Fin.ext (ha0.trans hb0.symm)
            · rw [ite_eq_left ha0, ite_eq_right hb0] at heq
              have := congrArg Fin.val heq; dsimp only at this; omega
            · rw [ite_eq_right ha0, ite_eq_left hb0] at heq
              have := congrArg Fin.val heq; dsimp only at this; omega
            · rw [ite_eq_right ha0, ite_eq_right hb0] at heq
              have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega)
          refine ⟨⟨qFun, hq_inj⟩, by simp [qFun, r₀], fun i hi ↦ ?_⟩
          have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
          left
          dsimp only [Function.Embedding.coeFn_mk, qFun]
          rw [ite_eq_right hi0]
      obtain ⟨q, hq0, hqi⟩ := hq
      refine ⟨(rookGraph q : Set (Fin m × Fin n)), ⟨q, rfl⟩, fun y hy ↦ ?_⟩
      have hqy : q y.1 = y.2 := mem_rookGraph_iff.mp (Finset.mem_coe.mp hy)
      by_cases hy0 : y.1 = r₀
      · exact Or.inl (Prod.ext hy0 (by rw [← hqy, hy0, hq0]))
      · refine Or.inr (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨y.1,
          Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, ?_⟩))
        have hy1 : 1 ≤ y.1.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hy0 (Fin.ext h)
        rw [dite_eq_left hy1]
        rcases hqi y.1 hy0 with h1 | h2
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl (hqy.symm.trans h1)))
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr (Prod.ext rfl (hqy.symm.trans h2))))
  have hMinVC : (chessboardComplex m n).IsMinimalVertexCover
      ((chessboardComplex m n).facetNeighborSet (A : Set (Fin m × Fin n))) := by
    rw [hN, isMinimalVertexCover_chessboardComplex_iff hmn]
    refine ⟨{r₀}, Finset.univ, ?_, rfl⟩
    simp [Nat.add_comm]
  rw [chessboardFacetIdeal_def, vNumber_facetIdeal_eq_sInf_card_assocFacetIndepSets]
  have hle_sInf : sInf {d : ℕ | ∃ B : Finset (Fin m × Fin n),
      (B : Set (Fin m × Fin n)) ∈ (chessboardComplex m n).assocFacetIndepSets ∧ B.card = d} ≤
      A.card := Nat.sInf_le ⟨A, ⟨hIndep, hMinVC⟩, rfl⟩
  exact hle_sInf.trans_eq hA_card

/-- Unified `v`-number formula for `chessboardFacetIdeal k m n` for all `1 ≤ m ≤ n`:
`vNumber (chessboardFacetIdeal k m n) = 2 * m - 2`. -/
theorem vNumber_chessboardFacetIdeal_of_one_le {k : Type*} [Field k] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    vNumber (chessboardFacetIdeal k m n) = 2 * m - 2 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simpa using vNumber_chessboardFacetIdeal_one (k := k) hmn
  · exact vNumber_chessboardFacetIdeal hm2 hmn

end FacetVNumber

/-! ### 4. Lower bound and exact formula for symbolic powers of `chessboardFacetIdeal` -/

section FacetSymbolicVNumber

/-- Lower bound on the `v`-number of the `t`-th symbolic power of `chessboardFacetIdeal k m n` for
`2 ≤ m ≤ n` and `2 ≤ t`: `m * t ≤ vNumber ...` if `m = n`, else `m * t - 1 ≤ vNumber ...`. -/
theorem lowbound3_chessboardFacetIdeal_minimalSymbolicPow {k : Type*} [Field k] {m n t : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (ht : 2 ≤ t) :
    (if m = n then m * t else m * t - 1) ≤
      vNumber ((chessboardFacetIdeal k m n).minimalSymbolicPow t) := by
  classical
  let J := chessboardFacetIdeal k m n
  have hJ : IsSquarefreeMonomialIdeal J := isSquarefreeMonomialIdeal_chessboardFacetIdeal k m n
  have hJne : J ≠ ⊥ := chessboardFacetIdeal_ne_bot k hmn
  have hJmon : IsMonomialIdeal (J.minimalSymbolicPow t) := hJ.isMonomialIdeal_minimalSymbolicPow t
  have hne_top : J ≠ ⊤ := by
    dsimp only [J]
    rw [chessboardFacetIdeal_def, ne_eq, facetIdeal_eq_top_iff]
    simpa [LowerSet.mem_facets_iff] using empty_notMem_facets_chessboardComplex (by omega) hmn
  have hsym_ne_top : J.minimalSymbolicPow t ≠ ⊤ :=
    (Ideal.minimalSymbolicPow_ne_top_iff (by omega)).mpr hne_top
  have hnonempty : ({d : ℕ | ∃ P ∈ (J.minimalSymbolicPow t).associatedPrimes,
      ∃ s : (Fin m × Fin n) →₀ ℕ, s.sum (fun _ e ↦ e) = d ∧
        (J.minimalSymbolicPow t).colon ({monomial s (1 : k)} :
          Set (MvPolynomial (Fin m × Fin n) k)) = P}).Nonempty := by
    have : Nontrivial (MvPolynomial (Fin m × Fin n) k ⧸ J.minimalSymbolicPow t) :=
      Ideal.Quotient.nontrivial_iff.mpr hsym_ne_top
    have : IsNoetherianRing (MvPolynomial (Fin m × Fin n) k) := MvPolynomial.isNoetherianRing
    obtain ⟨Q, hQ⟩ := associatedPrimes.nonempty (MvPolynomial (Fin m × Fin n) k)
      (MvPolynomial (Fin m × Fin n) k ⧸ J.minimalSymbolicPow t)
    rw [← Ideal.ideal_associatedPrimes_eq_quotient] at hQ
    obtain ⟨s, _, hcol⟩ := exists_monomial_colon_eq_of_mem_associatedPrimes hJmon hQ
    exact ⟨s.sum (fun _ e ↦ e), Q, hQ, s, rfl, hcol⟩
  rw [vNumber_eq_sInf_monomial hJmon]
  refine le_csInf hnonempty ?_
  rintro d ⟨Q, hQ_sym, s, rfl, hcol⟩
  have hQ : Q ∈ J.associatedPrimes :=
    associatedPrimes_minimalSymbolicPow_subset hJ (by omega) hQ_sym
  obtain ⟨U, V, hsum, hQUV⟩ := (mem_associatedPrimes_chessboardFacetIdeal_iff hmn).mp hQ
  obtain ⟨hdeg_Q, hother⟩ :=
    (hJ.colon_minimalSymbolicPow_monomial_eq_coordVarIdeal_iff (by omega) hJne hQ hQUV).mp hcol
  have htotal_rows : s.sum (fun _ e ↦ e) = ∑ r : Fin m, ∑ c : Fin n, s (r, c) := by
    rw [← coordVarDeg_univ s, coordVarDeg_eq_sum_fintype, Fintype.sum_prod_type]
    simp
  have hrow_prime (r : Fin m) :
      coordVarIdeal k ((({r} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
        Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ∈ J.associatedPrimes :=
    (mem_associatedPrimes_chessboardFacetIdeal_iff hmn).mpr
      ⟨{r}, Finset.univ, by simp [Nat.add_comm], rfl⟩
  have hrow_deg (r : Fin m) :
      coordVarDeg ((({r} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
        Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) s = ∑ c : Fin n, s (r, c) := by
    rw [coordVarDeg_product, Finset.sum_singleton]
  by_cases hrow : ∃ r₀ : Fin m, U = {r₀}
  · obtain ⟨r₀, rfl⟩ := hrow
    have hV_univ : V = Finset.univ := by
      refine Finset.eq_univ_of_card V ?_
      rw [Finset.card_singleton] at hsum
      rw [Fintype.card_fin]
      omega
    subst hV_univ
    by_cases hmn_eq : m = n
    · have hcol_prime (c : Fin n) :
          coordVarIdeal k ((Finset.univ ×ˢ ({c} : Finset (Fin n)) :
            Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ∈ J.associatedPrimes :=
        (mem_associatedPrimes_chessboardFacetIdeal_iff hmn).mpr
          ⟨Finset.univ, {c}, by simp [hmn_eq], rfl⟩
      have hcol_ge : ∀ c : Fin n, t ≤ ∑ r : Fin m, s (r, c) := by
        intro c
        have hne : coordVarIdeal k ((Finset.univ ×ˢ ({c} : Finset (Fin n)) :
            Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ≠ Q := by
          intro heq
          rw [hQUV] at heq
          obtain ⟨hUeq, _⟩ := coordVarIdeal_product_inj hmn (by simp [hmn_eq]) hsum heq
          have hcard := congrArg Finset.card hUeq
          simp at hcard
          omega
        obtain ⟨S, hSequiv, hSge⟩ := hother _ (hcol_prime c) hne
        have hSset : S = ((Finset.univ ×ˢ ({c} : Finset (Fin n)) :
            Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) := by
          simpa using congr_arg coordVarSet hSequiv.symm
        rw [hSset, coordVarDeg_product] at hSge
        simpa using hSge
      have htotal_cols : s.sum (fun _ e ↦ e) = ∑ c : Fin n, ∑ r : Fin m, s (r, c) := by
        rw [htotal_rows, Finset.sum_comm]
      rw [ite_eq_left hmn_eq, htotal_cols]
      calc
        m * t = n * t := by rw [hmn_eq]
        _ = ∑ _ : Fin n, t := by simp
        _ ≤ ∑ c : Fin n, ∑ r : Fin m, s (r, c) := Finset.sum_le_sum fun c _ ↦ hcol_ge c
    · have hr₀_eq : ∑ c : Fin n, s (r₀, c) = t - 1 := by
        simpa [← hrow_deg r₀] using hdeg_Q
      have hother_rows : ∀ r ∈ Finset.univ.erase r₀, t ≤ ∑ c : Fin n, s (r, c) := by
        intro r hr
        have hrr₀ : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        have hne : coordVarIdeal k ((({r} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
            Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ≠ Q := by
          intro heq
          rw [hQUV] at heq
          obtain ⟨hUeq, _⟩ := coordVarIdeal_product_inj hmn (by simp [Nat.add_comm]) hsum heq
          exact hrr₀ (Finset.mem_singleton.mp (hUeq ▸ Finset.mem_singleton_self r))
        obtain ⟨S, hSequiv, hSge⟩ := hother _ (hrow_prime r) hne
        have hSset : S = ((({r} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
            Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) := by
          simpa using congr_arg coordVarSet hSequiv.symm
        rw [hSset, hrow_deg] at hSge
        exact hSge
      have hsplit : ∑ r : Fin m, ∑ c : Fin n, s (r, c) =
          (∑ c : Fin n, s (r₀, c)) + ∑ r ∈ Finset.univ.erase r₀, ∑ c : Fin n, s (r, c) :=
        (Finset.add_sum_erase Finset.univ (fun r ↦ ∑ c : Fin n, s (r, c)) (Finset.mem_univ r₀)).symm
      have hsum_ge : (m - 1) * t ≤ ∑ r ∈ Finset.univ.erase r₀, ∑ c : Fin n, s (r, c) := by
        calc
          (m - 1) * t = ∑ _ ∈ Finset.univ.erase r₀, t := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ r₀)]
          _ ≤ ∑ r ∈ Finset.univ.erase r₀, ∑ c : Fin n, s (r, c) := Finset.sum_le_sum hother_rows
      rw [ite_eq_right hmn_eq, htotal_rows, hsplit, hr₀_eq]
      have hmt : (t - 1) + (m - 1) * t = m * t - 1 := by
        have : m = (m - 1) + 1 := by omega
        calc
          (t - 1) + (m - 1) * t = t + (m - 1) * t - 1 := by omega
          _ = ((m - 1) + 1) * t - 1 := by ring_nf
          _ = m * t - 1 := by rw [← this]
      omega
  · push Not at hrow
    have hall_rows : ∀ r : Fin m, t ≤ ∑ c : Fin n, s (r, c) := by
      intro r
      have hne : coordVarIdeal k ((({r} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
          Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) ≠ Q := by
        intro heq
        rw [hQUV] at heq
        obtain ⟨hUeq, _⟩ := coordVarIdeal_product_inj hmn (by simp [Nat.add_comm]) hsum heq
        exact hrow r hUeq.symm
      obtain ⟨S, hSequiv, hSge⟩ := hother _ (hrow_prime r) hne
      have hSset : S = ((({r} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
          Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) := by
        simpa using congr_arg coordVarSet hSequiv.symm
      rw [hSset, hrow_deg] at hSge
      exact hSge
    have hmt : m * t ≤ s.sum (fun _ e ↦ e) := by
      rw [htotal_rows]
      calc
        m * t = ∑ _ : Fin m, t := by simp
        _ ≤ ∑ r : Fin m, ∑ c : Fin n, s (r, c) := Finset.sum_le_sum fun r _ ↦ hall_rows r
    split_ifs <;> omega

private noncomputable def diagPairs {m n : ℕ} (hmn : m ≤ n) (t : ℕ) (W : Finset (Fin m)) :
    (Fin m × Fin n) →₀ ℕ :=
  ∑ i ∈ W, (if hi : 1 ≤ i.val then
    Finsupp.single (i, ⟨i.val - 1, by omega⟩) 1 +
      Finsupp.single (i, ⟨i.val, by omega⟩) (t - 1)
  else 0)

private lemma diagPairs_mono {m n : ℕ} (hmn : m ≤ n) (t : ℕ) {W₁ W₂ : Finset (Fin m)}
    (hW : W₁ ⊆ W₂) : diagPairs hmn t W₁ ≤ diagPairs hmn t W₂ :=
  Finset.sum_le_sum_of_subset hW

private lemma coordVarDeg_univ_diagPairs {m n : ℕ} (hmn : m ≤ n) {t : ℕ} (ht : 1 ≤ t)
    {W : Finset (Fin m)} (h0 : ∀ r ∈ W, 1 ≤ r.val) :
    coordVarDeg Set.univ (diagPairs hmn t W) = W.card * t := by
  classical
  induction W using Finset.induction_on with
  | empty => simp [diagPairs]
  | insert a s ha ih =>
    have ha1 : 1 ≤ a.val := h0 a (Finset.mem_insert_self a s)
    have hdiag_ins : diagPairs hmn t (insert a s) =
        (if hi : 1 ≤ a.val then
          Finsupp.single (a, ⟨a.val - 1, by omega⟩) 1 +
            Finsupp.single (a, ⟨a.val, by omega⟩) (t - 1)
        else 0) + diagPairs hmn t s := by
      rw [diagPairs, Finset.sum_insert ha]; rfl
    rw [hdiag_ins, dite_eq_left ha1, coordVarDeg_add, coordVarDeg_add,
      coordVarDeg_single_of_mem (Set.mem_univ _), coordVarDeg_single_of_mem (Set.mem_univ _),
      ih (fun r hr ↦ h0 r (Finset.mem_insert_of_mem hr)), Finset.card_insert_of_notMem ha]
    have hadd_t : 1 + (t - 1) = t := by omega
    rw [hadd_t]
    ring

private lemma diagPairs_apply {m n : ℕ} (hmn : m ≤ n) (t : ℕ) (W : Finset (Fin m))
    (r : Fin m) (c : Fin n) :
    diagPairs hmn t W (r, c) = if r ∈ W ∧ 1 ≤ r.val then
      (if c.val = r.val - 1 then 1 else 0) + (if c.val = r.val then t - 1 else 0)
    else 0 := by
  classical
  rw [diagPairs]
  change (Finsupp.lapply (r, c) : ((Fin m × Fin n) →₀ ℕ) →ₗ[ℕ] ℕ)
      (∑ i ∈ W, if hi : 1 ≤ i.val then
        Finsupp.single (i, ⟨i.val - 1, by omega⟩) 1 +
          Finsupp.single (i, ⟨i.val, by omega⟩) (t - 1)
      else 0) = _
  rw [map_sum]
  simp only [Finsupp.lapply_apply]
  by_cases hcond : r ∈ W ∧ 1 ≤ r.val
  · rw [ite_eq_left hcond, Finset.sum_eq_single r]
    · rw [dite_eq_left hcond.2, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      congr 1
      · by_cases hc : c.val = r.val - 1
        · have hpeq : (r, (⟨r.val - 1, by omega⟩ : Fin n)) = (r, c) :=
            Prod.ext rfl (Fin.ext hc.symm)
          rw [ite_eq_left hpeq, ite_eq_left hc]
        · have hpne : (r, (⟨r.val - 1, by omega⟩ : Fin n)) ≠ (r, c) := fun h ↦
            hc (congrArg Fin.val (congrArg Prod.snd h)).symm
          rw [ite_eq_right hpne, ite_eq_right hc]
      · by_cases hc : c.val = r.val
        · have hpeq : (r, (⟨r.val, by omega⟩ : Fin n)) = (r, c) :=
            Prod.ext rfl (Fin.ext hc.symm)
          rw [ite_eq_left hpeq, ite_eq_left hc]
        · have hpne : (r, (⟨r.val, by omega⟩ : Fin n)) ≠ (r, c) := fun h ↦
            hc (congrArg Fin.val (congrArg Prod.snd h)).symm
          rw [ite_eq_right hpne, ite_eq_right hc]
    · intro i _ hir
      split_ifs with hi1
      · rw [Finsupp.add_apply,
          Finsupp.single_eq_of_ne (fun h ↦ hir (congrArg Prod.fst h).symm),
          Finsupp.single_eq_of_ne (fun h ↦ hir (congrArg Prod.fst h).symm), add_zero]
      · rfl
    · exact fun hnot ↦ False.elim (hnot hcond.1)
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun i hiW ↦ ?_
    split_ifs with hi1
    · have hir : i ≠ r := fun h ↦ hcond ⟨h ▸ hiW, h ▸ hi1⟩
      rw [Finsupp.add_apply,
        Finsupp.single_eq_of_ne (fun h ↦ hir (congrArg Prod.fst h).symm),
        Finsupp.single_eq_of_ne (fun h ↦ hir (congrArg Prod.fst h).symm), add_zero]
    · rfl

private lemma sum_col_diagPairs_of_mem {m n : ℕ} (hmn : m ≤ n) {t : ℕ} (ht : 1 ≤ t)
    {W : Finset (Fin m)} {r : Fin m} (hrW : r ∈ W) (hr1 : 1 ≤ r.val) :
    ∑ c : Fin n, diagPairs hmn t W (r, c) = t := by
  classical
  have hrew : ∑ c : Fin n, diagPairs hmn t W (r, c) =
      (∑ c : Fin n, if c.val = r.val - 1 then 1 else 0) +
        (∑ c : Fin n, if c.val = r.val then t - 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [diagPairs_apply, ite_eq_left ⟨hrW, hr1⟩]
  rw [hrew, Finset.sum_eq_single (⟨r.val - 1, by omega⟩ : Fin n)
      (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext h))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _))),
    Finset.sum_eq_single (⟨r.val, by omega⟩ : Fin n)
      (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext h))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
  simp only [↓reduceIte]
  omega

private lemma sum_row_diagPairs_le {m n : ℕ} (hmn : m ≤ n) {t : ℕ} (ht : 1 ≤ t)
    (W : Finset (Fin m)) (c : Fin n) :
    ∑ r : Fin m, diagPairs hmn t W (r, c) ≤ t := by
  classical
  have hterm : ∀ r : Fin m, diagPairs hmn t W (r, c) ≤
      (if c.val = r.val - 1 ∧ 1 ≤ r.val then 1 else 0) +
        (if c.val = r.val ∧ 1 ≤ r.val then t - 1 else 0) := by
    intro r
    rw [diagPairs_apply]
    split_ifs <;> omega
  have hs1 : ∑ r : Fin m, (if c.val = r.val - 1 ∧ 1 ≤ r.val then 1 else 0) ≤ 1 := by
    by_cases hlt : c.val + 1 < m
    · rw [Finset.sum_eq_single (⟨c.val + 1, hlt⟩ : Fin m)]
      · split_ifs <;> omega
      · intro r _ hr
        refine ite_eq_right fun h ↦ hr (Fin.ext (by dsimp only; omega))
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · rw [Finset.sum_eq_zero (fun r _ ↦ ite_eq_right fun h ↦ by have := r.isLt; omega)]
      exact Nat.zero_le _
  have hs2 : ∑ r : Fin m, (if c.val = r.val ∧ 1 ≤ r.val then t - 1 else 0) ≤ t - 1 := by
    by_cases hlt : c.val < m
    · rw [Finset.sum_eq_single (⟨c.val, hlt⟩ : Fin m)]
      · split_ifs <;> omega
      · intro r _ hr
        refine ite_eq_right fun h ↦ hr (Fin.ext h.1.symm)
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · rw [Finset.sum_eq_zero (fun r _ ↦ ite_eq_right fun h ↦ by have := r.isLt; omega)]
      exact Nat.zero_le _
  calc
    ∑ r : Fin m, diagPairs hmn t W (r, c)
        ≤ ∑ r : Fin m, ((if c.val = r.val - 1 ∧ 1 ≤ r.val then 1 else 0) +
            (if c.val = r.val ∧ 1 ≤ r.val then t - 1 else 0)) := Finset.sum_le_sum fun r _ ↦ hterm r
    _ = (∑ r : Fin m, if c.val = r.val - 1 ∧ 1 ≤ r.val then 1 else 0) +
          (∑ r : Fin m, if c.val = r.val ∧ 1 ≤ r.val then t - 1 else 0) :=
        Finset.sum_add_distrib
    _ ≤ 1 + (t - 1) := Nat.add_le_add hs1 hs2
    _ = t := by omega

/-- Exact `v`-number of the `t`-th symbolic power of `chessboardFacetIdeal k m n` over any field
`k` for `2 ≤ m ≤ n` and `2 ≤ t`: `m * t` if `m = n`, and `m * t - 1` if `m < n`. -/
theorem vNumber_chessboardFacetIdeal_minimalSymbolicPow {k : Type*} [Field k] {m n t : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (ht : 2 ≤ t) :
    vNumber ((chessboardFacetIdeal k m n).minimalSymbolicPow t) =
      if m = n then m * t else m * t - 1 := by
  classical
  refine le_antisymm ?_ (lowbound3_chessboardFacetIdeal_minimalSymbolicPow hm hmn ht)
  let J := chessboardFacetIdeal k m n
  have hJ : IsSquarefreeMonomialIdeal J := isSquarefreeMonomialIdeal_chessboardFacetIdeal k m n
  have hJne : J ≠ ⊥ := chessboardFacetIdeal_ne_bot k hmn
  let j₀ : Fin n := ⟨if m = n then 0 else m, by split_ifs <;> omega⟩
  let r₀ : Fin m := ⟨0, by omega⟩
  let r₁ : Fin m := ⟨1, by omega⟩
  let cₘ : Fin n := ⟨m - 1, by omega⟩
  let base : (Fin m × Fin n) →₀ ℕ :=
    Finsupp.single (r₀, j₀) (t - 1) + diagPairs hmn t (Finset.univ.erase r₀)
  let s : (Fin m × Fin n) →₀ ℕ :=
    if m = n then base + Finsupp.single (r₁, cₘ) 1 else base
  have hr_pos : ∀ r ∈ Finset.univ.erase r₀, 1 ≤ r.val := fun r hr ↦
    Nat.one_le_iff_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
  have hs_deg : coordVarDeg Set.univ s = if m = n then m * t else m * t - 1 := by
    have hbase_deg : coordVarDeg Set.univ base = m * t - 1 := by
      rw [coordVarDeg_add, coordVarDeg_single_of_mem (Set.mem_univ _),
        coordVarDeg_univ_diagPairs hmn (by omega) hr_pos,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hm1 : m = (m - 1) + 1 := by omega
      calc
        (t - 1) + (m - 1) * t = t + (m - 1) * t - 1 := by omega
        _ = ((m - 1) + 1) * t - 1 := by ring_nf
        _ = m * t - 1 := by rw [← hm1]
    by_cases hmn_eq : m = n
    · dsimp only [s]
      rw [ite_eq_left hmn_eq, ite_eq_left hmn_eq, coordVarDeg_add, hbase_deg,
        coordVarDeg_single_of_mem (Set.mem_univ _)]
      have hmt_pos : 1 ≤ m * t := by nlinarith
      omega
    · dsimp only [s]
      rw [ite_eq_right hmn_eq, ite_eq_right hmn_eq, hbase_deg]
  let P₀ : Ideal (MvPolynomial (Fin m × Fin n) k) :=
    coordVarIdeal k ((({r₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
      Finset (Fin m × Fin n)) : Set (Fin m × Fin n))
  have hP₀ : P₀ ∈ J.associatedPrimes :=
    (mem_associatedPrimes_chessboardFacetIdeal_iff hmn).mpr
      ⟨{r₀}, Finset.univ, by simp [Nat.add_comm], rfl⟩
  have hdeg_P₀ :
      coordVarDeg ((({r₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) :
        Finset (Fin m × Fin n)) : Set (Fin m × Fin n)) s = t - 1 := by
    rw [coordVarDeg_product, Finset.sum_singleton]
    have hterm : ∀ c : Fin n, s (r₀, c) = if c = j₀ then t - 1 else 0 := by
      intro c
      have hbase_r₀ : base (r₀, c) = if c = j₀ then t - 1 else 0 := by
        dsimp only [base]
        rw [Finsupp.add_apply, diagPairs_apply, ite_eq_right (by simp [r₀]), add_zero,
          Finsupp.single_apply]
        by_cases hc : c = j₀
        · subst hc; simp
        · rw [ite_eq_right (fun h ↦ hc (congrArg Prod.snd h).symm), ite_eq_right hc]
      by_cases hmn_eq : m = n
      · dsimp only [s]
        rw [ite_eq_left hmn_eq, Finsupp.add_apply, hbase_r₀]
        have hr10 : r₁ ≠ r₀ := fun h ↦ by
          have := congrArg Fin.val h; simp [r₁, r₀] at this
        rw [Finsupp.single_eq_of_ne (fun h ↦ hr10 (congrArg Prod.fst h).symm), add_zero]
      · dsimp only [s]
        rw [ite_eq_right hmn_eq, hbase_r₀]
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_ite_eq']
    simp
  have hother : ∀ Q ∈ J.associatedPrimes, Q ≠ P₀ →
      ∃ S : Set (Fin m × Fin n), Q = coordVarIdeal k S ∧ t ≤ coordVarDeg S s := by
    intro Q hQ hQP₀
    obtain ⟨U, V, hsum, rfl⟩ := (mem_associatedPrimes_chessboardFacetIdeal_iff hmn).mp hQ
    refine ⟨((U ×ˢ V : Finset (Fin m × Fin n)) : Set (Fin m × Fin n)), rfl, ?_⟩
    rw [coordVarDeg_product]
    have hU_ne0 : U ≠ {r₀} := by
      intro hUeq
      apply hQP₀
      have hV_univ : V = Finset.univ := by
        refine Finset.eq_univ_of_card V ?_
        rw [hUeq, Finset.card_singleton] at hsum
        rw [Fintype.card_fin]
        omega
      rw [hUeq, hV_univ]
    obtain ⟨hUpos, _⟩ := product_nonempty_of_card_add_eq hmn hsum
    have hV_miss_card : (Finset.univ \ V).card = U.card - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have hVle : V.card ≤ n := by simpa using Finset.card_le_univ V
      omega
    by_cases hcase1 : (m = n ∧ r₁ ∈ U) ∨ r₀ ∉ U
    · have hrow_sum : U.card * t ≤ ∑ r ∈ U, ∑ c : Fin n, s (r, c) := by
        have hbase_row (r : Fin m) : ∑ c : Fin n, base (r, c) = if r = r₀ then t - 1 else t := by
          have hrew : ∑ c : Fin n, base (r, c) =
              (∑ c : Fin n, Finsupp.single (r₀, j₀) (t - 1) (r, c)) +
                ∑ c : Fin n, diagPairs hmn t (Finset.univ.erase r₀) (r, c) := by
            rw [← Finset.sum_add_distrib]; rfl
          rw [hrew]
          by_cases hr : r = r₀
          · subst hr
            have hzero : ∑ c : Fin n, diagPairs hmn t (Finset.univ.erase r₀) (r₀, c) = 0 :=
              Finset.sum_eq_zero fun c _ ↦ by rw [diagPairs_apply, ite_eq_right (by simp [r₀])]
            rw [ite_eq_left rfl, hzero, add_zero, Finset.sum_eq_single j₀
              (fun c _ hcj ↦ Finsupp.single_eq_of_ne fun h ↦ hcj (congrArg Prod.snd h))
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
            simp
          · rw [ite_eq_right hr]
            have hr1 : 1 ≤ r.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hr (Fin.ext h)
            rw [Finset.sum_eq_zero (fun c _ ↦
                Finsupp.single_eq_of_ne fun h ↦ hr (congrArg Prod.fst h)), zero_add,
              sum_col_diagPairs_of_mem hmn (by omega)
                (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩) hr1]
        have hs_row (r : Fin m) : ∑ c : Fin n, s (r, c) =
            (if r = r₀ then t - 1 else t) + if m = n ∧ r = r₁ then 1 else 0 := by
          by_cases hmn_eq : m = n
          · dsimp only [s]
            rw [ite_eq_left hmn_eq]
            have hrew : ∑ c : Fin n, (base + Finsupp.single (r₁, cₘ) (1 : ℕ)) (r, c) =
                (∑ c : Fin n, base (r, c)) +
                  ∑ c : Fin n, Finsupp.single (r₁, cₘ) (1 : ℕ) (r, c) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun c _ ↦ Finsupp.add_apply _ _ _
            rw [hrew, hbase_row]
            congr 1
            by_cases hr : r = r₁
            · subst hr
              rw [ite_eq_left ⟨hmn_eq, rfl⟩, Finset.sum_eq_single cₘ
                (fun c _ hcm ↦ Finsupp.single_eq_of_ne fun h ↦ hcm (congrArg Prod.snd h))
                (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
              simp
            · rw [ite_eq_right (fun h ↦ hr h.2)]
              exact Finset.sum_eq_zero fun c _ ↦
                Finsupp.single_eq_of_ne fun h ↦ hr (congrArg Prod.fst h)
          · dsimp only [s]
            rw [ite_eq_right hmn_eq, hbase_row,
              ite_eq_right (fun (h : m = n ∧ r = r₁) ↦ hmn_eq h.1), add_zero]
        rcases hcase1 with ⟨hmn_eq, hr₁U⟩ | hr₀U
        · calc
            U.card * t ≤ ∑ r ∈ U, (if r = r₀ then t - 1 else t) +
                ∑ r ∈ U, (if m = n ∧ r = r₁ then 1 else 0) := by
              have h1 : ∑ r ∈ U, (if m = n ∧ r = r₁ then 1 else 0) = 1 := by
                rw [Finset.sum_eq_single r₁ (fun r _ hrr₁ ↦ ite_eq_right fun h ↦ hrr₁ h.2)
                  (fun hnot ↦ False.elim (hnot hr₁U))]
                simp [hmn_eq]
              rw [h1]
              by_cases hr₀U : r₀ ∈ U
              · rw [← Finset.add_sum_erase U (fun r ↦ if r = r₀ then t - 1 else t) hr₀U,
                  ite_eq_left rfl]
                have hrest :
                    ∑ r ∈ U.erase r₀, (if r = r₀ then t - 1 else t) = (U.card - 1) * t := by
                  rw [Finset.sum_congr rfl (fun r hr ↦ ite_eq_right (Finset.mem_erase.mp hr).1),
                    Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hr₀U]
                rw [hrest]
                have hm1 : U.card = (U.card - 1) + 1 := by omega
                calc
                  U.card * t = ((U.card - 1) + 1) * t := by rw [← hm1]
                  _ = t + (U.card - 1) * t := by ring
                  _ ≤ (t - 1) + (U.card - 1) * t + 1 := by omega
              · rw [Finset.sum_congr rfl (fun r hr ↦ ite_eq_right fun (h : r = r₀) ↦ hr₀U (h ▸ hr)),
                  Finset.sum_const, smul_eq_mul]
                omega
            _ = ∑ r ∈ U, ∑ c : Fin n, s (r, c) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ ↦ (hs_row r).symm
        · calc
            U.card * t = ∑ _ ∈ U, t := by simp
            _ ≤ ∑ r ∈ U, ∑ c : Fin n, s (r, c) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              rw [hs_row r, ite_eq_right (fun (h : r = r₀) ↦ hr₀U (h ▸ hr))]
              omega
      have hcol_bound : ∀ c : Fin n, ∑ r : Fin m, s (r, c) ≤ t := by
        intro c
        have hdiag_le := sum_row_diagPairs_le hmn (by omega : 1 ≤ t) (Finset.univ.erase r₀) c
        have hbase_col : ∑ r : Fin m, base (r, c) =
            (if c = j₀ then t - 1 else 0) +
              ∑ r : Fin m, diagPairs hmn t (Finset.univ.erase r₀) (r, c) := by
          have h1 : ∑ r : Fin m, Finsupp.single (r₀, j₀) (t - 1) (r, c) =
              if c = j₀ then t - 1 else 0 := by
            rw [Finset.sum_eq_single r₀
              (fun r _ hrr₀ ↦ Finsupp.single_eq_of_ne fun h ↦ hrr₀ (congrArg Prod.fst h))
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
            by_cases hc : c = j₀
            · subst hc; simp
            · rw [ite_eq_right hc, Finsupp.single_eq_of_ne fun h ↦ hc (congrArg Prod.snd h)]
          rw [← h1, ← Finset.sum_add_distrib]; rfl
        by_cases hmn_eq : m = n
        · dsimp only [s]
          rw [ite_eq_left hmn_eq]
          have hrew : ∑ r : Fin m, (base + Finsupp.single (r₁, cₘ) (1 : ℕ)) (r, c) =
              (∑ r : Fin m, base (r, c)) +
                ∑ r : Fin m, Finsupp.single (r₁, cₘ) (1 : ℕ) (r, c) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun r _ ↦ Finsupp.add_apply _ _ _
          have hlast : ∑ r : Fin m, Finsupp.single (r₁, cₘ) (1 : ℕ) (r, c) =
              if c = cₘ then 1 else 0 := by
            rw [Finset.sum_eq_single r₁
              (fun r _ hrr₁ ↦ Finsupp.single_eq_of_ne fun h ↦ hrr₁ (congrArg Prod.fst h))
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
            by_cases hc : c = cₘ
            · subst hc; simp
            · rw [ite_eq_right hc, Finsupp.single_eq_of_ne fun h ↦ hc (congrArg Prod.snd h)]
          rw [hrew, hbase_col, hlast]
          by_cases hcj₀ : c = j₀
          · have hne_cm : c ≠ cₘ := fun h ↦ by
              have hv : j₀.val = cₘ.val := hcj₀ ▸ congrArg Fin.val h
              have hj₀0 : j₀.val = 0 := by simp [j₀, hmn_eq]
              have hcm_m : cₘ.val = m - 1 := rfl
              omega
            rw [ite_eq_left hcj₀, ite_eq_right hne_cm, add_zero]
            have hc0 : c.val = 0 := by rw [hcj₀]; simp [j₀, hmn_eq]
            have hle : ∀ r : Fin m, diagPairs hmn t (Finset.univ.erase r₀) (r, c) ≤
                if r = r₁ then 1 else 0 := by
              intro r
              rw [diagPairs_apply]
              by_cases hrr1 : r = r₁
              · subst hrr1
                have hr1_val : r₁.val = 1 := rfl
                split_ifs with hcond h1 h2 <;> omega
              · have hne1 : r.val ≠ 1 := fun hv ↦ hrr1 (Fin.ext (by dsimp [r₁]; omega))
                split_ifs with hcond h1 h2 <;> omega
            have hr_1 : ∑ r : Fin m, diagPairs hmn t (Finset.univ.erase r₀) (r, c) ≤ 1 :=
              (Finset.sum_le_sum fun r _ ↦ hle r).trans_eq (by simp)
            omega
          · by_cases hccm : c = cₘ
            · rw [ite_eq_right hcj₀, zero_add, ite_eq_left hccm]
              have hcval : c.val = m - 1 := by rw [hccm]
              have hle : ∀ r : Fin m, diagPairs hmn t (Finset.univ.erase r₀) (r, c) ≤
                  if r.val = m - 1 then t - 1 else 0 := by
                intro r
                have hrlt := r.isLt
                rw [diagPairs_apply]
                by_cases hrm : r.val = m - 1 <;> split_ifs with hcond h1 h2 <;> omega
              have hdiag_cm : ∑ r : Fin m, diagPairs hmn t (Finset.univ.erase r₀) (r, c) ≤ t - 1 :=
                (Finset.sum_le_sum fun r _ ↦ hle r).trans_eq <| by
                  rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m)
                    (fun r _ hne ↦ ite_eq_right fun h ↦ hne (Fin.ext h))
                    (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
                  simp
              omega
            · rw [ite_eq_right hcj₀, ite_eq_right hccm]; omega
        · dsimp only [s]
          rw [ite_eq_right hmn_eq, hbase_col]
          by_cases hcj₀ : c = j₀
          · have hzero : ∑ r : Fin m, diagPairs hmn t (Finset.univ.erase r₀) (r, c) = 0 := by
              refine Finset.sum_eq_zero fun r _ ↦ ?_
              have hcge : m ≤ c.val := by rw [hcj₀]; simp [j₀, hmn_eq]
              have hrlt := r.isLt
              rw [diagPairs_apply]
              split_ifs with hcond h1 h2 <;> omega
            rw [ite_eq_left hcj₀, hzero]; omega
          · rw [ite_eq_right hcj₀, zero_add]; exact hdiag_le
      have hcompl_le : ∑ r ∈ U, ∑ c ∈ Finset.univ \ V, s (r, c) ≤ (U.card - 1) * t := by
        calc
          ∑ r ∈ U, ∑ c ∈ Finset.univ \ V, s (r, c)
              = ∑ c ∈ Finset.univ \ V, ∑ r ∈ U, s (r, c) := Finset.sum_comm
          _ ≤ ∑ c ∈ Finset.univ \ V, ∑ r : Fin m, s (r, c) :=
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum_of_subset (Finset.subset_univ U)
          _ ≤ ∑ _ ∈ Finset.univ \ V, t := Finset.sum_le_sum fun c _ ↦ hcol_bound c
          _ = (U.card - 1) * t := by simp [hV_miss_card]
      have hsplit : ∑ r ∈ U, ∑ c ∈ Finset.univ \ V, s (r, c) + ∑ r ∈ U, ∑ c ∈ V, s (r, c) =
          ∑ r ∈ U, ∑ c : Fin n, s (r, c) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_sdiff (Finset.subset_univ V)
      have hsub_t : U.card * t - (U.card - 1) * t = t := by
        have hU1 : U.card = (U.card - 1) + 1 := by omega
        calc
          U.card * t - (U.card - 1) * t = ((U.card - 1) + 1) * t - (U.card - 1) * t := by
            rw [← hU1]
          _ = t := by ring_nf; omega
      omega
    · push Not at hcase1
      rcases hcase1 with ⟨hcond, hr₀U⟩
      let W : Finset (Fin m) := U.erase r₀
      have hW_sub : W ⊆ Finset.univ.erase r₀ := Finset.erase_subset_erase r₀ (Finset.subset_univ U)
      have hW_ne : W.Nonempty := by
        by_contra hWemp
        rw [Finset.not_nonempty_iff_eq_empty] at hWemp
        have hU_sub : U ⊆ {r₀} := fun x hx ↦ by
          by_contra hx0
          have hxW : x ∈ W := Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hx0, hx⟩
          rw [hWemp] at hxW
          exact Finset.notMem_empty x hxW
        exact hU_ne0 (Finset.Subset.antisymm hU_sub (Finset.singleton_subset_iff.mpr hr₀U))
      have hU2 : 2 ≤ U.card := by
        have hWpos : 1 ≤ W.card := Finset.card_pos.mpr hW_ne
        rw [Finset.card_erase_of_mem hr₀U] at hWpos
        omega
      let g : (Fin m × Fin n) →₀ ℕ := Finsupp.single (r₀, j₀) (t - 1) + diagPairs hmn t W
      have hg_le_s : g ≤ s := by
        have hg_le_base : g ≤ base := by
          dsimp only [g, base]
          exact add_le_add le_rfl (diagPairs_mono hmn t hW_sub)
        by_cases hmn_eq : m = n
        · dsimp only [s]; rw [ite_eq_left hmn_eq]; exact hg_le_base.trans le_self_add
        · dsimp only [s]; rw [ite_eq_right hmn_eq]; exact hg_le_base
      have hg_deg : ∑ r ∈ U, ∑ c : Fin n, g (r, c) = U.card * t - 1 := by
        have hU_eq : ∑ r ∈ U, ∑ c : Fin n, g (r, c) = ∑ r : Fin m, ∑ c : Fin n, g (r, c) := by
          refine Finset.sum_subset (Finset.subset_univ U) fun r _ hrU ↦
            Finset.sum_eq_zero fun c _ ↦ ?_
          have hrr₀ : r ≠ r₀ := fun h ↦ hrU (h ▸ hr₀U)
          have hrW : r ∉ W := fun h ↦ hrU (Finset.erase_subset _ _ h)
          dsimp only [g]
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h ↦ hrr₀ (congrArg Prod.fst h)),
            diagPairs_apply, ite_eq_right (fun h ↦ hrW h.1), add_zero]
        have htot : ∑ r : Fin m, ∑ c : Fin n, g (r, c) = coordVarDeg Set.univ g := by
          rw [coordVarDeg_eq_sum_fintype, Fintype.sum_prod_type]
          simp
        rw [hU_eq, htot]
        dsimp only [g]
        rw [coordVarDeg_add, coordVarDeg_single_of_mem (Set.mem_univ _),
          coordVarDeg_univ_diagPairs hmn (by omega) (fun r hr ↦ hr_pos r (hW_sub hr)),
          Finset.card_erase_of_mem hr₀U]
        have hU1 : U.card = (U.card - 1) + 1 := by omega
        calc
          (t - 1) + (U.card - 1) * t = t + (U.card - 1) * t - 1 := by omega
          _ = ((U.card - 1) + 1) * t - 1 := by ring_nf
          _ = U.card * t - 1 := by rw [← hU1]
      have hg_le_deg : ∑ r ∈ U, ∑ c ∈ V, g (r, c) ≤ ∑ r ∈ U, ∑ c ∈ V, s (r, c) :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ hg_le_s (r, c)
      refine le_trans ?_ hg_le_deg
      by_cases hj₀V : j₀ ∈ V
      · have hbase_val : t - 1 ≤ g (r₀, j₀) := by
          dsimp only [g]; rw [Finsupp.add_apply, Finsupp.single_eq_same]; exact Nat.le_add_right _ _
        have hpair_le (r : Fin m) (c : Fin n) (hrU : r ∈ U) (hcV : c ∈ V) (hrc : (r, c) ≠ (r₀, j₀))
            (h1 : 1 ≤ g (r, c)) : t ≤ ∑ i ∈ U, ∑ j ∈ V, g (i, j) := by
          rw [← Finset.sum_product']
          have hsub : ({(r₀, j₀), (r, c)} : Finset (Fin m × Fin n)) ⊆ U ×ˢ V := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_product.mpr ⟨hr₀U, hj₀V⟩
            · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_product.mpr ⟨hrU, hcV⟩
          have hsum2 := Finset.sum_le_sum_of_subset (f := fun x : Fin m × Fin n ↦ g (x.1, x.2)) hsub
          rw [Finset.sum_pair hrc.symm] at hsum2
          dsimp only at hsum2
          omega
        by_cases hex_diag : ∃ i ∈ W, (⟨i.val, by omega⟩ : Fin n) ∈ V
        · obtain ⟨i, hiW, hiV⟩ := hex_diag
          have hir₀ : i ≠ r₀ := (Finset.mem_erase.mp hiW).1
          have hi1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hir₀ (Fin.ext h)
          have hg_val : 1 ≤ g (i, ⟨i.val, by omega⟩) := by
            dsimp only [g]
            rw [Finsupp.add_apply, diagPairs_apply, ite_eq_left ⟨hiW, hi1⟩, ite_eq_left rfl]
            omega
          exact hpair_le i ⟨i.val, by omega⟩ (Finset.erase_subset _ _ hiW) hiV
            (fun h ↦ hir₀ (congrArg Prod.fst h)) hg_val
        · push Not at hex_diag
          let Wimg : Finset (Fin n) := W.image fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin n)
          have hWimg_sub : Wimg ⊆ Finset.univ \ V := by
            intro c hc
            obtain ⟨i, hiW, rfl⟩ := Finset.mem_image.mp hc
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hex_diag i hiW⟩
          have hWimg_card : Wimg.card = (Finset.univ \ V).card := by
            dsimp only [Wimg]
            rw [Finset.card_image_of_injective (s := W)
                (f := fun i : Fin m ↦ (⟨i.val, by omega⟩ : Fin n))
                (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
              Finset.card_erase_of_mem hr₀U, hV_miss_card]
          have hWimg_eq : Wimg = Finset.univ \ V :=
            Finset.eq_of_subset_of_card_le hWimg_sub (le_of_eq hWimg_card.symm)
          let δ : Fin m := W.min' hW_ne
          have hδW : δ ∈ W := Finset.min'_mem W hW_ne
          have hδr₀ : δ ≠ r₀ := (Finset.mem_erase.mp hδW).1
          have hδ1 : 1 ≤ δ.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hδr₀ (Fin.ext h)
          let δ_pred : Fin n := ⟨δ.val - 1, by omega⟩
          have hδ_pred_V : δ_pred ∈ V := by
            by_contra hnotV
            have hmem : δ_pred ∈ Finset.univ \ V :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotV⟩
            rw [← hWimg_eq, Finset.mem_image] at hmem
            obtain ⟨i, hiW, hi_eq⟩ := hmem
            have hlt : i < δ := Fin.lt_def.mpr
              (by have := congrArg Fin.val hi_eq; dsimp [δ_pred] at this; omega)
            exact absurd (Finset.min'_le W i hiW) (not_le_of_gt hlt)
          have hg_val : 1 ≤ g (δ, δ_pred) := by
            dsimp only [g]
            rw [Finsupp.add_apply, diagPairs_apply, ite_eq_left ⟨hδW, hδ1⟩, ite_eq_left rfl]
            omega
          exact hpair_le δ δ_pred (Finset.erase_subset _ _ hδW) hδ_pred_V
            (fun h ↦ hδr₀ (congrArg Prod.fst h)) hg_val
      · have hj₀_sdiff : j₀ ∈ Finset.univ \ V :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₀V⟩
        have hcol_j₀ : ∑ r ∈ U, g (r, j₀) = t - 1 := by
          have hzero : ∀ r ∈ U, r ≠ r₀ → g (r, j₀) = 0 := by
            intro r hr hrr₀
            have hrW : r ∈ W := Finset.mem_erase.mpr ⟨hrr₀, hr⟩
            have hr1 : 1 ≤ r.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hrr₀ (Fin.ext h)
            dsimp only [g]
            rw [Finsupp.add_apply,
              Finsupp.single_eq_of_ne (fun h ↦ hrr₀ (congrArg Prod.fst h)), zero_add,
              diagPairs_apply, ite_eq_left ⟨hrW, hr1⟩]
            by_cases hmn_eq : m = n
            · have hrr₁ : r ≠ r₁ := fun h ↦ hcond hmn_eq (h ▸ hr)
              have hj₀0 : j₀.val = 0 := by simp [j₀, hmn_eq]
              have hne1 : j₀.val ≠ r.val - 1 := fun h ↦ hrr₁ (Fin.ext (by dsimp [r₁]; omega))
              have hne2 : j₀.val ≠ r.val := by omega
              rw [ite_eq_right hne1, ite_eq_right hne2, add_zero]
            · have hj₀m : j₀.val = m := by simp [j₀, hmn_eq]
              have hrlt := r.isLt
              rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
          rw [Finset.sum_eq_single r₀ hzero (fun hnot ↦ False.elim (hnot hr₀U))]
          dsimp only [g]
          rw [Finsupp.add_apply, Finsupp.single_eq_same, diagPairs_apply,
            ite_eq_right (by simp [W]), add_zero]
        have hcol_other : ∀ c ∈ (Finset.univ \ V).erase j₀, ∑ r ∈ U, g (r, c) ≤ t := by
          intro c hc
          have hcj₀ : c ≠ j₀ := (Finset.mem_erase.mp hc).1
          calc
            ∑ r ∈ U, g (r, c) = ∑ r ∈ U, diagPairs hmn t W (r, c) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [g]
              rw [Finsupp.add_apply,
                Finsupp.single_eq_of_ne (fun h ↦ hcj₀ (congrArg Prod.snd h)), zero_add]
            _ ≤ ∑ r : Fin m, diagPairs hmn t W (r, c) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ U)
            _ ≤ t := sum_row_diagPairs_le hmn (by omega) W c
        have hcompl_le : ∑ r ∈ U, ∑ c ∈ Finset.univ \ V, g (r, c) ≤ (t - 1) + (U.card - 2) * t := by
          rw [Finset.sum_comm, ← Finset.add_sum_erase (Finset.univ \ V)
            (fun c ↦ ∑ r ∈ U, g (r, c)) hj₀_sdiff, hcol_j₀]
          have hcard2 : ((Finset.univ \ V).erase j₀).card = U.card - 2 := by
            rw [Finset.card_erase_of_mem hj₀_sdiff, hV_miss_card]; omega
          calc
            (t - 1) + ∑ c ∈ (Finset.univ \ V).erase j₀, ∑ r ∈ U, g (r, c)
                ≤ (t - 1) + ∑ _ ∈ (Finset.univ \ V).erase j₀, t :=
              Nat.add_le_add_left (Finset.sum_le_sum hcol_other) _
            _ = (t - 1) + (U.card - 2) * t := by simp [hcard2]
        have hsplit : ∑ r ∈ U, ∑ c ∈ Finset.univ \ V, g (r, c) + ∑ r ∈ U, ∑ c ∈ V, g (r, c) =
            ∑ r ∈ U, ∑ c : Fin n, g (r, c) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_sdiff (Finset.subset_univ V)
        have hU2' : U.card = (U.card - 2) + 2 := by omega
        have halg : (U.card * t - 1) - ((t - 1) + (U.card - 2) * t) = t := by
          calc
            (U.card * t - 1) - ((t - 1) + (U.card - 2) * t)
                = (((U.card - 2) + 2) * t - 1) - ((t - 1) + (U.card - 2) * t) := by rw [← hU2']
            _ = t := by ring_nf; omega
        omega
  have hcol : (J.minimalSymbolicPow t).colon
      ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) = P₀ :=
    (hJ.colon_minimalSymbolicPow_monomial_eq_coordVarIdeal_iff (by omega) hJne hP₀ rfl).mpr
      ⟨hdeg_P₀, hother⟩
  have hP₀_sym : P₀ ∈ (J.minimalSymbolicPow t).associatedPrimes :=
    ((hJ.isMonomialIdeal_minimalSymbolicPow t).mem_associatedPrimes_iff_exists_monomial_colon
      _).mpr ⟨s, hcol⟩
  exact vNumber_le_of_isHomogeneous_colon_eq hP₀_sym
    (isHomogeneous_monomial_one_of_coordVarDeg s hs_deg) hcol

/-- Unified `v`-number formula for the `t`-th symbolic power of `chessboardFacetIdeal k m n` for
all `1 ≤ m ≤ n` and `2 ≤ t`. -/
theorem vNumber_chessboardFacetIdeal_minimalSymbolicPow_of_one_le {k : Type*} [Field k]
    {m n t : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (ht : 2 ≤ t) :
    vNumber ((chessboardFacetIdeal k m n).minimalSymbolicPow t) =
      if m = 1 then t - 1 else if m = n then m * t else m * t - 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · simp [vNumber_chessboardFacetIdeal_one_minimalSymbolicPow hmn (by omega : 1 ≤ t)]
  · rw [ite_eq_right (by omega : m ≠ 1)]
    exact vNumber_chessboardFacetIdeal_minimalSymbolicPow hm2 hmn ht

end FacetSymbolicVNumber

end Papers.arxiv_2609_37112
end
