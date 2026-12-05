module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import PaperLib.RingTheory.MvPolynomial.MonomialIntegralClosure
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Core Definitions and Foundational Lemmas for `arXiv:2610.31901`

This module provides the shared definitions and foundational lemmas for our formalization of
Chau–Hà–Vu (*Associated primes and v-numbers of integral closures of powers of edge ideals*,
`arXiv:2610.31901`):

1. **Local and global $v$-numbers**: `localVNumber`, `vNumber`, and monomial colon realization
   for homogeneous colon witnesses of monomial ideals.
2. **Graph parallelizations and ordinary power membership**: `parallelGraph`, bipartiteness
   preservation, and equivalence between `monomial a 1 ∈ G.edgeIdeal k ^ t` and matching number
   `t ≤ (parallelGraph G a).matchingNumber`.
3. **Capacity fractional matchings and LP duality**: `IsFracMatching`, `fracMatchingNum`,
   `coveringPolyhedron`, strong LP duality (`fracMatchingNum_eq_sInf_coveringPolyhedron`), and the
   Hà–Trung integral-closure membership criterion (`lem_criterion_int`).

## Main declarations

- `localVNumber`, `vNumber`, `exists_monomial_colon_eq_of_isHomogeneous_colon_eq`,
  `exists_monomial_colon_eq_of_isAssociatedPrime_vNumber`,
  `exists_isAssociatedPrime_vNumber_eq`: local/global $v$-numbers and monomial witness realization.
- `parallelGraph`, `isBipartite_parallelGraph`, `isSquarefreeMonomialIdeal_edgeIdeal`,
  `mem_edgeIdeal_pow_iff_le_matchingNumber`: graph parallelizations and ordinary-power membership.
- `IsFracMatching`, `fracMatchingNum`, `coveringPolyhedron`,
  `fracMatchingNum_eq_sInf_coveringPolyhedron`, `exists_isFracMatching_eq`,
  `lem_criterion_int`: fractional matching number with vertex capacities and integral-closure
  membership criterion.

## Source correspondence

Formalizes Section 1 (definitions) and Section 2 (Preliminaries) of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`):

- Section 1 (`VnumberIntegralClosures.tex:95-102`): `localVNumber`, `vNumber`.
- Section 2 (`VnumberIntegralClosures.tex:213-216`): `parallelGraph`.
- Section 2 (`VnumberIntegralClosures.tex:219-224,232-239`): `IsFracMatching`, `fracMatchingNum`,
  `coveringPolyhedron`, `fracMatchingNum_eq_sInf_coveringPolyhedron`.
- `\label{lem_criterion_int}` (`VnumberIntegralClosures.tex:228-230`): `lem_criterion_int`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Local and Global v-Numbers -/

section VNumber

variable {V k : Type*}

/-- The local `v`-number `v_P(I)` of an ideal `I` at `P` in `MvPolynomial V k`, defined as
`sInf {d : ℕ | ∃ f, f.IsHomogeneous d ∧ I.colon {f} = P}`. -/
noncomputable def localVNumber [CommSemiring k] (I P : Ideal (MvPolynomial V k)) : ℕ :=
  sInf {d : ℕ | ∃ f : MvPolynomial V k, f.IsHomogeneous d ∧ I.colon {f} = P}

/-- Definitional unfolding of `localVNumber`. -/
theorem localVNumber_def [CommSemiring k] (I P : Ideal (MvPolynomial V k)) :
    localVNumber I P =
      sInf {d : ℕ | ∃ f : MvPolynomial V k, f.IsHomogeneous d ∧ I.colon {f} = P} := by
  rw [localVNumber]

/-- The `v`-number `v(I)` of an ideal `I` in `MvPolynomial V k`, defined as the infimum of
`localVNumber I P` over all associated primes `P ∈ associatedPrimes (MvPolynomial V k) (S ⧸ I)`.
-/
noncomputable def vNumber [CommRing k] (I : Ideal (MvPolynomial V k)) : ℕ :=
  sInf (localVNumber I '' associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I))

/-- Definitional unfolding of `vNumber`. -/
theorem vNumber_def [CommRing k] (I : Ideal (MvPolynomial V k)) :
    vNumber I =
      sInf (localVNumber I '' associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)) := by
  rw [vNumber]

/-- Any homogeneous polynomial `f` of degree `d` satisfying `I.colon {f} = P` witnesses
`localVNumber I P ≤ d`. -/
theorem localVNumber_le_of_isHomogeneous [CommSemiring k] {I P : Ideal (MvPolynomial V k)}
    {f : MvPolynomial V k} {d : ℕ} (hf : f.IsHomogeneous d) (hcol : I.colon {f} = P) :
    localVNumber I P ≤ d := by
  rw [localVNumber_def]
  exact Nat.sInf_le ⟨f, hf, hcol⟩

/-- Any monomial `monomial α 1` satisfying `I.colon {monomial α 1} = P` witnesses
`localVNumber I P ≤ α.degree`. -/
theorem localVNumber_le_of_monomial [CommSemiring k] {I P : Ideal (MvPolynomial V k)}
    {α : V →₀ ℕ} (hcol : I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P) :
    localVNumber I P ≤ α.degree :=
  localVNumber_le_of_isHomogeneous (isHomogeneous_monomial (d := α) (1 : k) rfl) hcol

/-- The global `v`-number `vNumber I` is at most the local `v`-number `localVNumber I P` for any
associated prime `P`. -/
theorem vNumber_le_localVNumber [CommRing k] {I P : Ideal (MvPolynomial V k)}
    (hP : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)) :
    vNumber I ≤ localVNumber I P := by
  rw [vNumber_def]
  exact Nat.sInf_le ⟨P, hP, rfl⟩

/-- For a monomial ideal `I` and prime ideal `P` over `[Field k] [Finite V]`, any homogeneous
witness `f` of degree `d` with `I.colon {f} = P` yields a monomial witness `monomial α 1` of the
same degree `α.degree = d` with `I.colon {monomial α 1} = P`. -/
theorem exists_monomial_colon_eq_of_isHomogeneous_colon_eq [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hP : P.IsPrime)
    {f : MvPolynomial V k} {d : ℕ} (hf : f.IsHomogeneous d) (hcol : I.colon {f} = P) :
    ∃ α : V →₀ ℕ, α.degree = d ∧
      I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P := by
  classical
  have hPass : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) := by
    rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
      Submodule.isAssociatedPrime_iff]
    exact ⟨hP, f, hcol.symm⟩
  have hPeq : P = coordVarIdeal k {v : V | X v ∈ P} :=
    hI.eq_coordVarIdeal_of_isAssociatedPrime hPass
  let f' : MvPolynomial V k :=
    ∑ m ∈ f.support with monomial m (1 : k) ∉ I, monomial m (f.coeff m)
  have hf_sub : f - f' ∈ I := by
    have hsplit : f = f' + ∑ m ∈ f.support with monomial m (1 : k) ∈ I, monomial m (f.coeff m) := by
      conv_lhs => rw [f.as_sum]
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hmem : (∑ m ∈ f.support with monomial m (1 : k) ∈ I, monomial m (f.coeff m)) ∈ I := by
      refine Ideal.sum_mem I fun m hm ↦ ?_
      have hm_eq : monomial m (f.coeff m) = C (f.coeff m) * monomial m (1 : k) := by
        rw [C_mul_monomial, mul_one]
      exact hm_eq ▸ I.mul_mem_left _ (Finset.mem_filter.mp hm).2
    have hsub : f - f' =
        ∑ m ∈ f.support with monomial m (1 : k) ∈ I, monomial m (f.coeff m) :=
      sub_eq_of_eq_add' hsplit
    exact hsub ▸ hmem
  have hcol' : I.colon {f'} = P := by
    rw [← hcol]
    ext r
    simp only [Submodule.mem_colon_singleton, smul_eq_mul]
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · have hmul : r * f = r * f' + r * (f - f') := by ring
      exact hmul ▸ I.add_mem hr (I.mul_mem_left r hf_sub)
    · have hmul : r * f' = r * f - r * (f - f') := by ring
      exact hmul ▸ I.sub_mem hr (I.mul_mem_left r hf_sub)
  have hf'_supp_sub : ∀ m ∈ f'.support, m ∈ f.support ∧ monomial m (1 : k) ∉ I := by
    intro m hm
    dsimp only [f'] at hm
    rw [mem_support_iff, coeff_sum] at hm
    by_contra! hnot
    apply hm
    refine Finset.sum_eq_zero fun m' hm' ↦ ?_
    rw [Finset.mem_filter] at hm'
    rw [coeff_monomial]
    split_ifs with heq
    · subst heq
      exfalso
      exact hm'.2 (hnot hm'.1)
    · rfl
  have hf'_ne : f' ≠ 0 := by
    intro h0
    apply hP.ne_top
    rw [← hcol', h0]
    exact eq_top_iff.mpr fun r _ ↦ Submodule.mem_colon_singleton.mpr (by simp)
  have hle_mon : ∀ m ∈ f'.support,
      P ≤ I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) := by
    intro m hm
    rw [hPeq, coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hvP, rfl⟩
    have hv_col : X v ∈ I.colon {f'} := hcol' ▸ hvP
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hv_col
    have hcoeff : (X v * f').coeff (Finsupp.single v 1 + m) = f'.coeff m := by
      rw [X, coeff_monomial_mul, one_mul]
    have hsupp : Finsupp.single v 1 + m ∈ (X v * f').support := by
      rw [mem_support_iff, hcoeff]
      exact mem_support_iff.mp hm
    have hmemI := hI.mem_iff.mp hv_col _ hsupp
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
      one_mul]
    exact hmemI
  have hex : ∃ m ∈ f'.support, I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) = P := by
    by_contra! hnone
    have hwitness : ∀ m ∈ f'.support, ∃ β : V →₀ ℕ,
        monomial β (1 : k) ∈ I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) ∧
          monomial β (1 : k) ∉ P := by
      intro m hm
      have hne := hnone m hm
      have hlt : P < I.colon ({monomial m (1 : k)} : Set (MvPolynomial V k)) :=
        lt_of_le_of_ne (hle_mon m hm) (Ne.symm hne)
      obtain ⟨g, hg_col, hg_notP⟩ := IsConcreteLE.exists_of_lt hlt
      have hP_mon : IsMonomialIdeal P := hI.isMonomialIdeal_of_isAssociatedPrime hPass
      have hnot : ¬ ∀ β ∈ g.support, monomial β (1 : k) ∈ P :=
        fun hall ↦ hg_notP (hP_mon.mem_iff.mpr hall)
      push Not at hnot
      obtain ⟨β, hβ_supp, hβ_notP⟩ := hnot
      have hcol_mon := hI.isMonomialIdeal_colon_singleton_monomial m
      exact ⟨β, hcol_mon.mem_iff.mp hg_col β hβ_supp, hβ_notP⟩
    choose β hβ_col hβ_notP using hwitness
    let gprod : MvPolynomial V k := ∏ m ∈ f'.support.attach, monomial (β m.1 m.2) (1 : k)
    have hgprod_notP : gprod ∉ P := by
      rw [hP.prod_mem_iff]
      push Not
      intro m _
      exact hβ_notP m.1 m.2
    have hgprod_col : gprod ∈ I.colon {f'} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      have hf'_sum : f' = ∑ m ∈ f'.support, monomial m (f'.coeff m) := f'.as_sum
      rw [show gprod * f' = gprod * ∑ m ∈ f'.support, monomial m (f'.coeff m) from
        congrArg (gprod * ·) hf'_sum]
      rw [Finset.mul_sum]
      refine Ideal.sum_mem I fun m hm ↦ ?_
      have hfac : monomial (β m hm) (1 : k) ∣ gprod :=
        Finset.dvd_prod_of_mem _ (Finset.mem_attach f'.support ⟨m, hm⟩)
      rcases hfac with ⟨q, hq⟩
      have hmeq : monomial m (f'.coeff m) = C (f'.coeff m) * monomial m (1 : k) := by
        rw [C_mul_monomial, mul_one]
      have hmul_eq : gprod * monomial m (f'.coeff m) =
          (q * C (f'.coeff m)) * (monomial (β m hm) (1 : k) * monomial m (1 : k)) := by
        rw [hq, hmeq]
        ring
      rw [hmul_eq]
      have hmemI : monomial (β m hm) (1 : k) * monomial m (1 : k) ∈ I := by
        simpa [Submodule.mem_colon_singleton] using hβ_col m hm
      exact I.mul_mem_left _ hmemI
    rw [hcol'] at hgprod_col
    exact hgprod_notP hgprod_col
  obtain ⟨α, hα_supp, hα_col⟩ := hex
  have hα_f : α ∈ f.support := (hf'_supp_sub α hα_supp).1
  have hdeg : α.degree = d := by
    have h := hf.degree_eq_sum_deg_support hα_f
    simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] using h.symm
  exact ⟨α, hdeg, hα_col⟩

/-- For a monomial ideal `I` and associated prime `P` over `[Field k] [Finite V]`,
`localVNumber I P` is attained by a monomial colon witness `monomial α 1`. -/
theorem exists_monomial_colon_eq_of_isAssociatedPrime_vNumber [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I)
    (hP : P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I)) :
    ∃ α : V →₀ ℕ, α.degree = localVNumber I P ∧
      I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P := by
  obtain ⟨α₀, hα₀⟩ := (hI.exists_monomial_colon_eq_of_isAssociatedPrime hP).2
  have hne : {d : ℕ | ∃ f : MvPolynomial V k, f.IsHomogeneous d ∧ I.colon {f} = P}.Nonempty :=
    ⟨α₀.degree, monomial α₀ 1, isHomogeneous_monomial (d := α₀) (1 : k) rfl, hα₀⟩
  obtain ⟨f, hf_hom, hf_col⟩ := Nat.sInf_mem hne
  rw [← localVNumber_def] at hf_hom
  exact exists_monomial_colon_eq_of_isHomogeneous_colon_eq hI hP.isPrime hf_hom hf_col

/-- If `I` is a proper monomial ideal over `[Field k] [Finite V]`, then `vNumber I` is attained by
some associated prime `P` and monomial witness `monomial α 1`. -/
theorem exists_isAssociatedPrime_vNumber_eq [Field k] [Finite V]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) (hne : I ≠ ⊤) :
    ∃ P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I),
      localVNumber I P = vNumber I ∧
        ∃ α : V →₀ ℕ, α.degree = vNumber I ∧
          I.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P := by
  have hnt : Nontrivial (MvPolynomial V k ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
  obtain ⟨P, hP⟩ := associatedPrimes.nonempty (MvPolynomial V k) (MvPolynomial V k ⧸ I)
  have hS_ne : (localVNumber I '' associatedPrimes (MvPolynomial V k)
      (MvPolynomial V k ⧸ I)).Nonempty := ⟨localVNumber I P, P, hP, rfl⟩
  obtain ⟨Q, hQ, hQ_eq⟩ := Nat.sInf_mem hS_ne
  rw [← vNumber_def] at hQ_eq
  obtain ⟨α, hα_deg, hα_col⟩ := exists_monomial_colon_eq_of_isAssociatedPrime_vNumber hI hQ
  exact ⟨Q, hQ, hQ_eq, α, hα_deg.trans hQ_eq, hα_col⟩

end VNumber

/-! ### 2. Parallelization and Ordinary Power Membership -/

section Parallelization

variable {V : Type*}

/-- The parallelization `G_a` of `G : SimpleGraph V` with respect to capacity `a : V → ℕ`,
obtained by replicating each vertex `v` into `a v` copies joined whenever their base vertices
are adjacent in `G`. -/
def parallelGraph (G : SimpleGraph V) (a : V → ℕ) : SimpleGraph (Σ v : V, Fin (a v)) where
  Adj x y := G.Adj x.1 y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.1 h⟩

@[simp]
theorem parallelGraph_adj (G : SimpleGraph V) (a : V → ℕ) (x y : Σ v : V, Fin (a v)) :
    (parallelGraph G a).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- The parallelization `parallelGraph G a` preserves bipartiteness. -/
theorem isBipartite_parallelGraph (G : SimpleGraph V) (a : V → ℕ) (hG : G.IsBipartite) :
    (parallelGraph G a).IsBipartite := by
  obtain ⟨U, W, hUW⟩ := hG.exists_isBipartiteWith
  refine IsBipartiteWith.isBipartite (G := parallelGraph G a)
    (s := {x | x.1 ∈ U}) (t := {x | x.1 ∈ W}) ⟨?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x hxU hxW ↦ hUW.disjoint.notMem_of_mem_left hxU hxW
  · intro x y hxy
    exact (hUW.mem_of_adj hxy).imp (fun h ↦ ⟨h.1, h.2⟩) (fun h ↦ ⟨h.1, h.2⟩)

/-- Every edge ideal `G.edgeIdeal R` is a squarefree monomial ideal. -/
theorem isSquarefreeMonomialIdeal_edgeIdeal {R : Type*} [CommSemiring R] (G : SimpleGraph V) :
    IsSquarefreeMonomialIdeal (G.edgeIdeal R) := by
  rw [edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R G]
  exact isSquarefreeMonomialIdeal_stanleyReisnerIdeal R G.indepLowerSet

/-- Every edge ideal `G.edgeIdeal R` is a monomial ideal. -/
theorem isMonomialIdeal_edgeIdeal {R : Type*} [CommSemiring R] (G : SimpleGraph V) :
    IsMonomialIdeal (G.edgeIdeal R) :=
  (isSquarefreeMonomialIdeal_edgeIdeal G).isMonomialIdeal

private lemma mem_edgeIdeal_iff_exists_adj {R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {δ : V →₀ ℕ} :
    monomial δ (1 : R) ∈ G.edgeIdeal R ↔
      ∃ u v : V, G.Adj u v ∧ Finsupp.single u 1 + Finsupp.single v 1 ≤ δ := by
  classical
  rw [mem_edgeIdeal_iff]
  constructor
  · intro h
    have hδ_supp : δ ∈ (monomial δ (1 : R)).support := mem_support_iff.mpr (by simp)
    have hnot : ¬ G.IsIndepSet (δ.support : Set V) := h δ hδ_supp
    simp only [isIndepSet_iff, Set.Pairwise] at hnot
    push Not at hnot
    obtain ⟨u, hu, v, hv, hne, hadj⟩ := hnot
    refine ⟨u, v, hadj, fun x ↦ ?_⟩
    rw [Finsupp.add_apply]
    by_cases hxu : x = u
    · subst hxu
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hu))
    · by_cases hxv : x = v
      · subst hxv
        rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same, zero_add]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hv))
      · rw [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv, add_zero]
        exact Nat.zero_le _
  · rintro ⟨u, v, hadj, hle⟩ m hm
    rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
    subst hm
    have hmem : MvPolynomial.X u * MvPolynomial.X v ∈ G.edgeIdeal R :=
      mul_X_mem_edgeIdeal_of_adj R hadj
    have hmon : monomial (Finsupp.single u 1 + Finsupp.single v 1) (1 : R) ∈ G.edgeIdeal R := by
      simpa [X, monomial_mul_monomial, one_mul] using hmem
    have hsub := monomial_one_mem_of_le hle hmon
    exact (mem_edgeIdeal_iff.mp hsub) m (mem_support_iff.mpr (by simp))

private lemma mem_edgeIdeal_pow_iff_exists_edges {R : Type*} [CommSemiring R] [Nontrivial R]
    {G : SimpleGraph V} {t : ℕ} {a : V →₀ ℕ} :
    monomial a (1 : R) ∈ G.edgeIdeal R ^ t ↔
      ∃ (u v : Fin t → V), (∀ i, G.Adj (u i) (v i)) ∧
        (∑ i, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1)) ≤ a := by
  have hI : IsMonomialIdeal (G.edgeIdeal R) := isMonomialIdeal_edgeIdeal G
  rw [← mem_monomialUpperSet_iff, (hI.mem_monomialUpperSet_pow_iff (t := t) (δ := a))]
  constructor
  · rintro ⟨f, hf, hfle⟩
    have hex : ∀ i, ∃ uv : V × V,
        G.Adj uv.1 uv.2 ∧ Finsupp.single uv.1 1 + Finsupp.single uv.2 1 ≤ f i := fun i ↦ by
      obtain ⟨u, v, hadj, hle⟩ :=
        mem_edgeIdeal_iff_exists_adj.mp (mem_monomialUpperSet_iff.mp (hf i))
      exact ⟨(u, v), hadj, hle⟩
    choose uv huv_adj huv_le using hex
    refine ⟨fun i ↦ (uv i).1, fun i ↦ (uv i).2, huv_adj, ?_⟩
    exact (Finset.sum_le_sum fun i _ ↦ huv_le i).trans hfle
  · rintro ⟨u, v, hadj, hle⟩
    refine ⟨fun i ↦ Finsupp.single (u i) 1 + Finsupp.single (v i) 1, fun i ↦ ?_, hle⟩
    rw [mem_monomialUpperSet_iff]
    exact mem_edgeIdeal_iff_exists_adj.mpr ⟨u i, v i, hadj i, le_rfl⟩

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (x : β) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- **Matching-number criterion for ordinary powers of edge ideals**:
over `[CommSemiring k] [Nontrivial k] [Finite V]`, `monomial a 1 ∈ G.edgeIdeal k ^ t` iff
`(parallelGraph G a).matchingNumber ≥ t`. -/
theorem mem_edgeIdeal_pow_iff_le_matchingNumber {R : Type*} [CommSemiring R] [Nontrivial R]
    [Finite V] (G : SimpleGraph V) (t : ℕ) (a : V →₀ ℕ) :
    monomial a (1 : R) ∈ G.edgeIdeal R ^ t ↔ t ≤ (parallelGraph G a).matchingNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [mem_edgeIdeal_pow_iff_exists_edges, le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
  constructor
  · rintro ⟨u, v, hadj, hle⟩
    let w : Fin t × Fin 2 → V := fun p ↦ if p.2 = 0 then u p.1 else v p.1
    let idx : Fin t × Fin 2 → ℕ := fun p ↦
      (Finset.univ.filter fun q : Fin t × Fin 2 ↦
        finProdFinEquiv q < finProdFinEquiv p ∧ w q = w p).card
    have hcount_eq : ∀ x : V,
        (Finset.univ.filter fun q : Fin t × Fin 2 ↦ w q = x).card =
          (∑ i : Fin t, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) : V →₀ ℕ) x := by
      intro x
      have hsum : (∑ i : Fin t, (Finsupp.single (u i) 1 + Finsupp.single (v i) 1) : V →₀ ℕ) x =
          ∑ i : Fin t, ((if u i = x then 1 else 0) + (if v i = x then 1 else 0)) := by
        rw [finsupp_sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
      rw [hsum, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_two]
      simp [w]
    have hlt : ∀ p : Fin t × Fin 2, idx p < a (w p) := fun p ↦ by
      have hss : (Finset.univ.filter fun q : Fin t × Fin 2 ↦
          finProdFinEquiv q < finProdFinEquiv p ∧ w q = w p) ⊂
            (Finset.univ.filter fun q : Fin t × Fin 2 ↦ w q = w p) := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨p, ?_, ?_⟩
        · intro q hq
          rw [Finset.mem_filter] at hq ⊢
          exact ⟨hq.1, hq.2.2⟩
        · simp
        · simp
      have hcard := Finset.card_lt_card hss
      rw [hcount_eq (w p)] at hcard
      exact hcard.trans_le (hle (w p))
    let f' : Fin t → Σ x : V, Fin (a x) := fun i ↦ ⟨w (i, 0), ⟨idx (i, 0), hlt (i, 0)⟩⟩
    let g' : Fin t → Σ x : V, Fin (a x) := fun i ↦ ⟨w (i, 1), ⟨idx (i, 1), hlt (i, 1)⟩⟩
    have hinj_all : ∀ p q : Fin t × Fin 2,
        (⟨w p, ⟨idx p, hlt p⟩⟩ : Σ x : V, Fin (a x)) = ⟨w q, ⟨idx q, hlt q⟩⟩ → p = q := by
      intro p q hpq
      by_contra hne
      have hw : w p = w q := congrArg Sigma.fst hpq
      have hidx_eq : idx p = idx q := congrArg (fun z : Σ x : V, Fin (a x) ↦ z.2.1) hpq
      have hlt_or : finProdFinEquiv p < finProdFinEquiv q ∨
          finProdFinEquiv q < finProdFinEquiv p :=
        lt_or_gt_of_ne fun he ↦ hne (finProdFinEquiv.injective he)
      rcases hlt_or with hpq_lt | hqp_lt
      · have hsub : (Finset.univ.filter fun r : Fin t × Fin 2 ↦
            finProdFinEquiv r < finProdFinEquiv p ∧ w r = w p) ⊂
              (Finset.univ.filter fun r : Fin t × Fin 2 ↦
                finProdFinEquiv r < finProdFinEquiv q ∧ w r = w q) := by
          refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨p, ?_, ?_⟩
          · intro r hr
            rw [Finset.mem_filter] at hr ⊢
            exact ⟨hr.1, hr.2.1.trans hpq_lt, hr.2.2.trans hw⟩
          · simp [hpq_lt, hw]
          · simp
        exact (Finset.card_lt_card hsub).ne hidx_eq
      · have hsub : (Finset.univ.filter fun r : Fin t × Fin 2 ↦
            finProdFinEquiv r < finProdFinEquiv q ∧ w r = w q) ⊂
              (Finset.univ.filter fun r : Fin t × Fin 2 ↦
                finProdFinEquiv r < finProdFinEquiv p ∧ w r = w p) := by
          refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨q, ?_, ?_⟩
          · intro r hr
            rw [Finset.mem_filter] at hr ⊢
            exact ⟨hr.1, hr.2.1.trans hqp_lt, hr.2.2.trans hw.symm⟩
          · simp [hqp_lt, hw]
          · simp
        exact (Finset.card_lt_card hsub).ne hidx_eq.symm
    refine ⟨f', g', ?_, ?_, ?_, ?_⟩
    · intro i j hij
      exact congrArg Prod.fst (hinj_all (i, 0) (j, 0) hij)
    · intro i j hij
      exact congrArg Prod.fst (hinj_all (i, 1) (j, 1) hij)
    · intro i j hij
      have hbad := congrArg Prod.snd (hinj_all (i, 0) (j, 1) hij)
      exact False.elim (zero_ne_one hbad)
    · intro i
      exact hadj i
  · rintro ⟨f', g', hf', hg', hfg', hadj⟩
    refine ⟨fun i ↦ (f' i).1, fun i ↦ (g' i).1, hadj, fun x ↦ ?_⟩
    let Sx : Finset (Fin t × Fin 2) :=
      Finset.univ.filter fun p ↦ (if p.2 = 0 then (f' p.1).1 else (g' p.1).1) = x
    have hsum : (∑ i : Fin t,
        (Finsupp.single (f' i).1 1 + Finsupp.single (g' i).1 1) : V →₀ ℕ) x = Sx.card := by
      have h1 : (∑ i : Fin t,
          (Finsupp.single (f' i).1 1 + Finsupp.single (g' i).1 1) : V →₀ ℕ) x =
          ∑ i : Fin t, ((if (f' i).1 = x then 1 else 0) + (if (g' i).1 = x then 1 else 0)) := by
        rw [finsupp_sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_two]
      simp
    rw [hsum]
    let ψ : Sx → Σ v : V, Fin (a v) := fun p ↦
      if p.1.2 = 0 then f' p.1.1 else g' p.1.1
    have hψ_fst : ∀ p : Sx, (ψ p).1 = x := fun p ↦ by
      have hp := (Finset.mem_filter.mp p.2).2
      dsimp only [ψ]
      split_ifs with h0
      · simpa [h0] using hp
      · simpa [h0] using hp
    have hψ_inj : Function.Injective ψ := by
      intro p q hpq
      dsimp only [ψ] at hpq
      rcases (by omega : p.1.2 = 0 ∨ p.1.2 = 1) with hp2 | hp2 <;>
        rcases (by omega : q.1.2 = 0 ∨ q.1.2 = 1) with hq2 | hq2
      · simp only [hp2, hq2, ↓reduceIte] at hpq
        exact Subtype.ext (Prod.ext (hf' hpq) (hp2.trans hq2.symm))
      · simp only [hp2, hq2, Fin.isValue, one_ne_zero, ↓reduceIte] at hpq
        exact False.elim (hfg' p.1.1 q.1.1 hpq)
      · simp only [hp2, hq2, Fin.isValue, one_ne_zero, ↓reduceIte] at hpq
        exact False.elim (hfg' q.1.1 p.1.1 hpq.symm)
      · simp only [hp2, hq2, Fin.isValue, one_ne_zero, ↓reduceIte] at hpq
        exact Subtype.ext (Prod.ext (hg' hpq) (hp2.trans hq2.symm))
    have hcard_le : Sx.card ≤ (Finset.range (a x)).card := by
      rw [← Finset.card_attach (s := Sx)]
      refine Finset.card_le_card_of_injOn (fun p ↦ (ψ p).2.1) ?_ ?_
      · intro p _
        simp only [Finset.coe_range, Set.mem_Iio]
        exact (hψ_fst p) ▸ (ψ p).2.2
      · intro p _ q _ hpq
        apply hψ_inj
        exact Sigma.ext ((hψ_fst p).trans (hψ_fst q).symm)
          ((Fin.heq_ext_iff (congrArg a ((hψ_fst p).trans (hψ_fst q).symm))).mpr hpq)
    simpa [Finset.card_range] using hcard_le

end Parallelization

/-! ### 3. Fractional Matchings, Covering Polyhedron, and Integral Closure Criterion -/

section FractionalMatching

open LinearProgramming
open scoped Matrix

variable {V : Type*}

/-- Nonnegative edge weights `z : G.edgeSet → ℝ` satisfying vertex capacity `a : V → ℕ`. -/
def IsFracMatching (G : SimpleGraph V) (a : V → ℕ) (z : G.edgeSet → ℝ) : Prop :=
  (∀ e, 0 ≤ z e) ∧
    ∀ v : V, (∑ᶠ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, z e.1) ≤ (a v : ℝ)

/-- Unfolding characterization for `IsFracMatching`. -/
theorem isFracMatching_iff (G : SimpleGraph V) (a : V → ℕ) (z : G.edgeSet → ℝ) :
    IsFracMatching G a z ↔
      (∀ e, 0 ≤ z e) ∧
        ∀ v : V, (∑ᶠ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, z e.1) ≤ (a v : ℝ) :=
  Iff.rfl

/-- Capacity fractional matching number `ν_G^*(a)` of `G` with vertex capacities `a`. -/
noncomputable def fracMatchingNum (G : SimpleGraph V) (a : V → ℕ) : ℝ :=
  sSup ((fun z : G.edgeSet → ℝ ↦ ∑ᶠ e : G.edgeSet, z e) '' {z | IsFracMatching G a z})

/-- Definitional unfolding of `fracMatchingNum`. -/
theorem fracMatchingNum_def (G : SimpleGraph V) (a : V → ℕ) :
    fracMatchingNum G a =
      sSup ((fun z : G.edgeSet → ℝ ↦ ∑ᶠ e : G.edgeSet, z e) '' {z | IsFracMatching G a z}) := by
  rw [fracMatchingNum]

/-- The vertex-covering polyhedron `Q(G) = {y ≥ 0 | ∀ {u,v} ∈ E(G), y_u + y_v ≥ 1}`. -/
def coveringPolyhedron (G : SimpleGraph V) : Set (V → ℝ) :=
  {y : V → ℝ | (∀ v, 0 ≤ y v) ∧ ∀ u v, G.Adj u v → 1 ≤ y u + y v}

/-- Membership characterization for `coveringPolyhedron`. -/
theorem mem_coveringPolyhedron_iff {G : SimpleGraph V} {y : V → ℝ} :
    y ∈ coveringPolyhedron G ↔ (∀ v, 0 ≤ y v) ∧ ∀ u v, G.Adj u v → 1 ≤ y u + y v :=
  Iff.rfl

private noncomputable def edgeToExp (G : SimpleGraph V) (e : G.edgeSet) : V →₀ ℕ :=
  Sym2.lift ⟨fun u v ↦ Finsupp.single u 1 + Finsupp.single v 1, fun _ _ ↦ add_comm _ _⟩ e.1

private lemma edgeToExp_apply [DecidableEq V] {G : SimpleGraph V} (e : G.edgeSet) (w : V) :
    edgeToExp G e w = if w ∈ (e : Sym2 V) then 1 else 0 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := G.ne_of_adj he
  simp only [edgeToExp, Sym2.lift_mk, Finsupp.add_apply, Finsupp.single_apply, Sym2.mem_iff]
  by_cases hwu : w = u <;> by_cases hwv : w = v
  · exact False.elim (huv (hwu.symm.trans hwv))
  · simp [hwu, huv, eq_comm]
  · simp [hwv, huv, eq_comm]
  · simp [hwu, hwv, eq_comm]

private lemma edgeToExp_injective (G : SimpleGraph V) : Function.Injective (edgeToExp G) := by
  classical
  intro e₁ e₂ heq
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  apply Subtype.ext
  have h12 : ∀ w : V, (w = u₁ ∨ w = v₁) ↔ (w = u₂ ∨ w = v₂) := fun w ↦ by
    have hw := congrFun (congrArg DFunLike.coe heq) w
    rw [edgeToExp_apply ⟨s(u₁, v₁), he₁⟩ w, edgeToExp_apply ⟨s(u₂, v₂), he₂⟩ w] at hw
    simp only [Sym2.mem_iff] at hw
    by_cases hA : w = u₁ ∨ w = v₁ <;> by_cases hB : w = u₂ ∨ w = v₂
    · exact iff_of_true hA hB
    · simp only [hA, hB, ↓reduceIte] at hw; exact absurd hw one_ne_zero
    · simp only [hA, hB, ↓reduceIte] at hw; exact absurd hw zero_ne_one
    · exact iff_of_false hA hB
  rw [Sym2.eq_iff]
  rcases (h12 u₁).mp (Or.inl rfl) with hu | hu
  · rcases (h12 v₁).mp (Or.inr rfl) with hv | hv
    · exact False.elim (G.ne_of_adj he₁ (hu.trans hv.symm))
    · exact Or.inl ⟨hu, hv⟩
  · rcases (h12 v₁).mp (Or.inr rfl) with hv | hv
    · exact Or.inr ⟨hu, hv⟩
    · exact False.elim (G.ne_of_adj he₁ (hu.trans hv.symm))

private lemma sum_incident_edgeSet_eq_filter {α : Type*} [AddCommMonoid α]
    (G : SimpleGraph V) (f : G.edgeSet → α) (v : V) [Fintype G.edgeSet]
    [Fintype {e : G.edgeSet // v ∈ (e : Sym2 V)}]
    [DecidablePred fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)] :
    (∑ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, f e.1) =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), f e := by
  let eEquiv : {e : G.edgeSet // v ∈ (e : Sym2 V)} ≃
      {e : G.edgeSet // e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  calc (∑ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, f e.1)
      = ∑ e : {e : G.edgeSet // e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))},
          f e.1 := Fintype.sum_equiv eEquiv (fun x ↦ f x.1) (fun x ↦ f x.1) fun _ ↦ rfl
    _ = ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), f e :=
        (Finset.sum_subtype (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))
          (fun _ ↦ Iff.rfl) f).symm

private lemma fracMatching_lp_duality_rat [Finite V] (G : SimpleGraph V) (a : V → ℕ) :
    ∃ (y : V → ℚ) (z : G.edgeSet → ℚ),
      (∀ v, 0 ≤ y v) ∧ (∀ u v, G.Adj u v → 1 ≤ y u + y v) ∧
      (∀ e, 0 ≤ z e) ∧
      (∀ v : V, (∑ᶠ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, (z e.1 : ℝ)) ≤ (a v : ℝ)) ∧
      (∑ᶠ v : V, (a v : ℝ) * (y v : ℝ) = ∑ᶠ e : G.edgeSet, (z e : ℝ)) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype G.edgeSet := Fintype.ofFinite _
  let M : Matrix G.edgeSet V ℚ := Matrix.of fun e v ↦ if v ∈ (e : Sym2 V) then 1 else 0
  let b : G.edgeSet → ℚ := fun _ ↦ 1
  let c : V → ℚ := fun v ↦ (a v : ℚ)
  have hmulVec_eq : ∀ (y : V → ℚ) (e : G.edgeSet),
      ∀ u v : V, (e : Sym2 V) = s(u, v) → G.Adj u v → (M *ᵥ y) e = y u + y v := by
    intro y e u v he huv
    have hne : u ≠ v := G.ne_of_adj huv
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ x : V, M e x * y x) = ∑ x ∈ ({u, v} : Finset V), y x := by
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V))]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hmem : x ∈ (e : Sym2 V) := by
          rw [he, Sym2.mem_iff]
          simpa using hx
        simp [M, hmem]
      · intro x _ hx
        have hnot : x ∉ (e : Sym2 V) := by
          rw [he, Sym2.mem_iff]
          simpa using hx
        simp [M, hnot]
    rw [hsum, Finset.sum_pair hne]
  have hP : ∃ y : V → ℚ, IsIneqPrimalFeasible M b y := by
    refine ⟨fun _ ↦ 1, fun e ↦ ?_, fun _ ↦ zero_le_one⟩
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    rw [hmulVec_eq (fun _ ↦ 1) ⟨s(u, v), he⟩ u v rfl he]
    norm_num [b]
  have hD : ∃ z : G.edgeSet → ℚ, IsIneqDualFeasible M c z :=
    ⟨0, fun v ↦ by simp [Matrix.mulVec, dotProduct, c], fun _ ↦ le_rfl⟩
  obtain ⟨y, z, hy, hz, hEq⟩ := exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  refine ⟨y, z, hy.isIneqPrimalFeasible.nonneg, fun u v huv ↦ ?_,
    hz.isIneqDualFeasible.nonneg, fun v ↦ ?_, ?_⟩
  · have h1 := hy.isIneqPrimalFeasible.le_mulVec ⟨s(u, v), huv⟩
    rw [hmulVec_eq y ⟨s(u, v), huv⟩ u v rfl huv] at h1
    exact h1
  · have hzv := hz.isIneqDualFeasible.le v
    rw [Matrix.mulVec_transpose] at hzv
    have hzv_eq : Matrix.vecMul z M v =
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), z e := by
      rw [Matrix.vecMul, dotProduct]
      simp_rw [M, Matrix.of_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [hzv_eq] at hzv
    have _ : Fintype {e : G.edgeSet // v ∈ (e : Sym2 V)} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, sum_incident_edgeSet_eq_filter G (fun e ↦ (z e : ℝ)) v]
    have hsum_cast : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)),
        (z e : ℝ)) =
        ((∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), z e : ℚ) : ℝ) := by
      push_cast; rfl
    rw [hsum_cast]
    have hc_le := Rat.cast_le (K := ℝ).mpr hzv
    simpa [c] using hc_le
  · rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    have h1 : (∑ v : V, (a v : ℝ) * (y v : ℝ)) = ((c ⬝ᵥ y : ℚ) : ℝ) := by
      simp [c, dotProduct]
    have h2 : (∑ e : G.edgeSet, (z e : ℝ)) = ((b ⬝ᵥ z : ℚ) : ℝ) := by
      simp [b, dotProduct]
    rw [h1, h2, hEq]

private lemma fracMatching_weak_duality [Finite V] {G : SimpleGraph V} {a : V → ℕ}
    {y : V → ℝ} {z : G.edgeSet → ℝ}
    (hy : y ∈ coveringPolyhedron G) (hz : IsFracMatching G a z) :
    ∑ᶠ e : G.edgeSet, z e ≤ ∑ᶠ v : V, (a v : ℝ) * y v := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype G.edgeSet := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  let M : Matrix G.edgeSet V ℝ := Matrix.of fun e v ↦ if v ∈ (e : Sym2 V) then 1 else 0
  have hyP : IsIneqPrimalFeasible M (fun _ ↦ 1) y := by
    refine ⟨fun e ↦ ?_, hy.1⟩
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    have hne : u ≠ v := G.ne_of_adj he
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ x : V, M ⟨s(u, v), he⟩ x * y x) = y u + y v := by
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V))]
      · rw [Finset.sum_pair hne]
        simp [M]
      · intro x _ hx
        have hnot : x ∉ s(u, v) := by simpa using hx
        simp [M, hnot]
    rw [hsum]
    exact hy.2 u v he
  have hzD : IsIneqDualFeasible M (fun v ↦ (a v : ℝ)) z := by
    refine ⟨fun v ↦ ?_, hz.1⟩
    rw [Matrix.mulVec_transpose]
    have hzv := hz.2 v
    have _ : Fintype {e : G.edgeSet // v ∈ (e : Sym2 V)} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype, sum_incident_edgeSet_eq_filter] at hzv
    have hsum_eq : Matrix.vecMul z M v =
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), z e := by
      rw [Matrix.vecMul, dotProduct]
      simp_rw [M, Matrix.of_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rwa [hsum_eq]
  simpa [dotProduct] using ineq_weak_duality hyP hzD

/-- **LP weak duality and attainment for capacity fractional matchings**:
for `[Finite V]`, `fracMatchingNum G a` is attained by a rational fractional matching, and equals
`sInf ((fun y ↦ ∑ᶠ v, (a v : ℝ) * y v) '' coveringPolyhedron G)` (also attained). -/
theorem fracMatchingNum_eq_sInf_coveringPolyhedron [Finite V] (G : SimpleGraph V) (a : V → ℕ) :
    fracMatchingNum G a =
      sInf ((fun y : V → ℝ ↦ ∑ᶠ v : V, (a v : ℝ) * y v) '' coveringPolyhedron G) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨yq, zq, hyq0, hyq_edge, hzq0, hzq_cap, hEq⟩ := fracMatching_lp_duality_rat G a
  let yr : V → ℝ := fun v ↦ (yq v : ℝ)
  let zr : G.edgeSet → ℝ := fun e ↦ (zq e : ℝ)
  have hyr : yr ∈ coveringPolyhedron G := ⟨fun v ↦ Rat.cast_nonneg.mpr (hyq0 v),
    fun u v huv ↦ by
      have h := Rat.cast_le (K := ℝ).mpr (hyq_edge u v huv)
      simpa [yr] using h⟩
  have hzr : IsFracMatching G a zr := ⟨fun e ↦ Rat.cast_nonneg.mpr (hzq0 e), hzq_cap⟩
  have hsup_eq : fracMatchingNum G a = ∑ᶠ e : G.edgeSet, zr e := by
    rw [fracMatchingNum_def]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, zr, hzr, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact (fracMatching_weak_duality hyr hz).trans_eq hEq
    · refine le_csSup ?_ ⟨zr, hzr, rfl⟩
      exact ⟨∑ᶠ v : V, (a v : ℝ) * yr v,
        by rintro _ ⟨z, hz, rfl⟩; exact fracMatching_weak_duality hyr hz⟩
  have hinf_eq : sInf ((fun y : V → ℝ ↦ ∑ᶠ v : V, (a v : ℝ) * y v) '' coveringPolyhedron G) =
      ∑ᶠ v : V, (a v : ℝ) * yr v := by
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨yr, hyr, rfl⟩
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [finsum_eq_sum_of_fintype]
      exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy.1 v)
    · refine le_csInf ⟨_, yr, hyr, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hEq.trans_le (fracMatching_weak_duality hy hzr)
  rw [hsup_eq, hinf_eq, hEq]

/-- Existence of a fractional matching with capacity `a` attaining `fracMatchingNum G a`. -/
theorem exists_isFracMatching_eq [Finite V] (G : SimpleGraph V) (a : V → ℕ) :
    ∃ z : G.edgeSet → ℝ, IsFracMatching G a z ∧ ∑ᶠ e : G.edgeSet, z e = fracMatchingNum G a := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype G.edgeSet := Fintype.ofFinite _
  obtain ⟨yq, zq, hyq0, hyq_edge, hzq0, hzq_cap, hEq⟩ := fracMatching_lp_duality_rat G a
  let yr : V → ℝ := fun v ↦ (yq v : ℝ)
  let zr : G.edgeSet → ℝ := fun e ↦ (zq e : ℝ)
  have hyr : yr ∈ coveringPolyhedron G := ⟨fun v ↦ Rat.cast_nonneg.mpr (hyq0 v),
    fun u v huv ↦ by
      have h := Rat.cast_le (K := ℝ).mpr (hyq_edge u v huv)
      simpa [yr] using h⟩
  have hzr : IsFracMatching G a zr := ⟨fun e ↦ Rat.cast_nonneg.mpr (hzq0 e), hzq_cap⟩
  refine ⟨zr, hzr, le_antisymm ?_ ?_⟩
  · refine le_csSup ?_ ⟨zr, hzr, rfl⟩
    exact ⟨∑ᶠ v : V, (a v : ℝ) * yr v,
      by rintro _ ⟨z, hz, rfl⟩; exact fracMatching_weak_duality hyr hz⟩
  · rw [fracMatchingNum_def]
    refine csSup_le ⟨_, zr, hzr, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (fracMatching_weak_duality hyr hz).trans_eq hEq

/-- Any feasible vertex-covering vector `y ∈ coveringPolyhedron G` upper-bounds
`fracMatchingNum G a`. -/
theorem fracMatchingNum_le_sum_covering [Finite V] {G : SimpleGraph V} {a : V → ℕ} {y : V → ℝ}
    (hy : y ∈ coveringPolyhedron G) :
    fracMatchingNum G a ≤ ∑ᶠ v : V, (a v : ℝ) * y v := by
  rw [fracMatchingNum_eq_sInf_coveringPolyhedron]
  classical
  have _ : Fintype V := Fintype.ofFinite V
  refine csInf_le ⟨0, ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨y', hy', rfl⟩
  dsimp only
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy'.1 v)

/-- Any fractional matching `z` with capacity `a` lower-bounds `fracMatchingNum G a`. -/
theorem le_fracMatchingNum_of_isFracMatching [Finite V] {G : SimpleGraph V} {a : V → ℕ}
    {z : G.edgeSet → ℝ} (hz : IsFracMatching G a z) :
    ∑ᶠ e : G.edgeSet, z e ≤ fracMatchingNum G a := by
  rw [fracMatchingNum_def]
  refine le_csSup ?_ ⟨z, hz, rfl⟩
  let y1 : V → ℝ := fun _ ↦ 1
  have hy1 : y1 ∈ coveringPolyhedron G := ⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ by norm_num⟩
  refine ⟨∑ᶠ v : V, (a v : ℝ) * y1 v, ?_⟩
  rintro _ ⟨z', hz', rfl⟩
  exact fracMatching_weak_duality hy1 hz'

private lemma minimalMonomialExponents_edgeIdeal {R : Type*} [CommSemiring R] [Nontrivial R]
    (G : SimpleGraph V) :
    minimalMonomialExponents (G.edgeIdeal R) = Set.range (edgeToExp G) := by
  have hI := isMonomialIdeal_edgeIdeal (R := R) G
  refine (hI.eq_minimalMonomialExponents_iff.mpr ⟨?_, ?_⟩).symm
  · rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ hne hle
    apply hne
    apply congrArg (edgeToExp G)
    rcases e₁ with ⟨e₁, he₁⟩
    rcases e₂ with ⟨e₂, he₂⟩
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have hdeg1 : (edgeToExp G ⟨s(u₁, v₁), he₁⟩).degree = 2 := by
      simp [edgeToExp, map_add, Finsupp.degree_single]
    have hdeg2 : (edgeToExp G ⟨s(u₂, v₂), he₂⟩).degree = 2 := by
      simp [edgeToExp, map_add, Finsupp.degree_single]
    have hdiff_deg :
        (edgeToExp G ⟨s(u₂, v₂), he₂⟩ - edgeToExp G ⟨s(u₁, v₁), he₁⟩).degree = 0 := by
      have hadd := tsub_add_cancel_of_le hle
      have hdeg := congrArg (Finsupp.degree : (V →₀ ℕ) →+ ℕ) hadd
      rw [map_add, hdeg1, hdeg2] at hdeg
      omega
    have hdiff_zero : edgeToExp G ⟨s(u₂, v₂), he₂⟩ - edgeToExp G ⟨s(u₁, v₁), he₁⟩ = 0 := by
      ext w
      have hle_w : (edgeToExp G ⟨s(u₂, v₂), he₂⟩ - edgeToExp G ⟨s(u₁, v₁), he₁⟩) w ≤
          (edgeToExp G ⟨s(u₂, v₂), he₂⟩ - edgeToExp G ⟨s(u₁, v₁), he₁⟩).degree := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum]
        by_cases hw : w ∈ (edgeToExp G ⟨s(u₂, v₂), he₂⟩ - edgeToExp G ⟨s(u₁, v₁), he₁⟩).support
        · simpa only [smul_eq_mul, mul_one] using
            Finset.single_le_sum (fun x _ ↦ Nat.zero_le _) hw
        · rw [Finsupp.notMem_support_iff.mp hw]
          exact Nat.zero_le _
      change (edgeToExp G ⟨s(u₂, v₂), he₂⟩ - edgeToExp G ⟨s(u₁, v₁), he₁⟩) w = 0
      omega
    have hle_eq : edgeToExp G ⟨s(u₁, v₁), he₁⟩ = edgeToExp G ⟨s(u₂, v₂), he₂⟩ :=
      le_antisymm hle (tsub_eq_zero_iff_le.mp hdiff_zero)
    exact edgeToExp_injective G hle_eq
  · rw [edgeIdeal_def]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨u, v, hadj, rfl⟩
      refine ⟨edgeToExp G ⟨s(u, v), hadj⟩, ⟨⟨s(u, v), hadj⟩, rfl⟩, ?_⟩
      simp [edgeToExp, X, monomial_mul_monomial, mul_one]
    · rintro ⟨_, ⟨⟨e, he⟩, rfl⟩, rfl⟩
      induction e using Sym2.ind with | _ u v =>
      refine ⟨u, v, he, ?_⟩
      simp [edgeToExp, X, monomial_mul_monomial, mul_one]

private noncomputable def edgeEquivMinimal (R : Type*) [CommSemiring R] [Nontrivial R] [Finite V]
    (G : SimpleGraph V) : G.edgeSet ≃ minimalMonomialFinset (G.edgeIdeal R) :=
  Equiv.ofBijective
    (fun e ↦ ⟨edgeToExp G e, mem_minimalMonomialFinset_iff.mpr
      ((minimalMonomialExponents_edgeIdeal (R := R) G) ▸ ⟨e, rfl⟩)⟩)
    ⟨fun _ _ h ↦ edgeToExp_injective G (congrArg Subtype.val h), fun g ↦ by
      have hg := mem_minimalMonomialFinset_iff.mp g.2
      rw [minimalMonomialExponents_edgeIdeal (R := R) G] at hg
      obtain ⟨e, he⟩ := hg
      exact ⟨e, Subtype.ext he⟩⟩

private lemma coe_edgeEquivMinimal {R : Type*} [CommSemiring R] [Nontrivial R] [Finite V]
    (G : SimpleGraph V) (e : G.edgeSet) :
    (edgeEquivMinimal R G e : V →₀ ℕ) = edgeToExp G e := rfl

/-- **Integral-closure membership criterion (Hà–Trung)**:
over a domain `k` on finitely many vertices `V`,
`monomial a 1 ∈ (G.edgeIdeal k ^ t).integralClosureIdeal` iff `fracMatchingNum G a ≥ t`. -/
theorem lem_criterion_int {k : Type*} [CommRing k] [IsDomain k] [Finite V]
    (G : SimpleGraph V) (t : ℕ) (a : V →₀ ℕ) :
    monomial a (1 : k) ∈ (G.edgeIdeal k ^ t).integralClosureIdeal ↔
      (t : ℝ) ≤ fracMatchingNum G a := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype G.edgeSet := Fintype.ofFinite _
  have hI : IsMonomialIdeal (G.edgeIdeal k) := isMonomialIdeal_edgeIdeal G
  rw [hI.monomial_mem_integralClosureIdeal_pow_iff t a]
  let equiv := edgeEquivMinimal k G
  constructor
  · rintro ⟨y, hy0, hyle, hysum⟩
    let z : G.edgeSet → ℝ := fun e ↦ y (equiv e)
    have hz : IsFracMatching G a z := by
      refine ⟨fun e ↦ hy0 (equiv e), fun v ↦ ?_⟩
      have _ : Fintype {e : G.edgeSet // v ∈ (e : Sym2 V)} := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype, sum_incident_edgeSet_eq_filter]
      have h1 : (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), z e) =
          ∑ e : G.edgeSet, (edgeToExp G e v : ℝ) * y (equiv e) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [edgeToExp_apply]
        split_ifs <;> simp [z]
      rw [h1]
      have h2 : (∑ e : G.edgeSet, (edgeToExp G e v : ℝ) * y (equiv e)) =
          ∑ g : minimalMonomialFinset (G.edgeIdeal k), (g.1 v : ℝ) * y g := by
        rw [← Equiv.sum_comp equiv (fun g ↦ (g.1 v : ℝ) * y g)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp [equiv, coe_edgeEquivMinimal]
      rw [h2]
      exact hyle v
    have hz_sum : (t : ℝ) ≤ ∑ᶠ e : G.edgeSet, z e := by
      rw [finsum_eq_sum_of_fintype]
      have hsum_eq : ∑ e : G.edgeSet, z e = ∑ g : minimalMonomialFinset (G.edgeIdeal k), y g :=
        Equiv.sum_comp equiv y
      rw [hsum_eq]
      exact hysum
    exact hz_sum.trans (le_fracMatchingNum_of_isFracMatching hz)
  · intro ht
    obtain ⟨z, hz, hz_eq⟩ := exists_isFracMatching_eq G a
    let y : minimalMonomialFinset (G.edgeIdeal k) → ℝ := fun g ↦ z (equiv.symm g)
    refine ⟨y, fun g ↦ hz.1 (equiv.symm g), fun v ↦ ?_, ?_⟩
    · have hzv := hz.2 v
      have _ : Fintype {e : G.edgeSet // v ∈ (e : Sym2 V)} := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype, sum_incident_edgeSet_eq_filter] at hzv
      have h1 : (∑ g : minimalMonomialFinset (G.edgeIdeal k), (g.1 v : ℝ) * y g) =
          ∑ e : G.edgeSet, (edgeToExp G e v : ℝ) * z e := by
        rw [← Equiv.sum_comp equiv (fun g ↦ (g.1 v : ℝ) * y g)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp [y, equiv, coe_edgeEquivMinimal]
      rw [h1]
      have h2 : (∑ e : G.edgeSet, (edgeToExp G e v : ℝ) * z e) =
          ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), z e := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [edgeToExp_apply]
        split_ifs <;> simp
      rwa [h2]
    · have h1 : ∑ g : minimalMonomialFinset (G.edgeIdeal k), y g = ∑ᶠ e : G.edgeSet, z e := by
        rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp equiv y]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp [y]
      rw [h1, hz_eq]
      exact ht

end FractionalMatching

end Papers.arxiv_2610_31901


