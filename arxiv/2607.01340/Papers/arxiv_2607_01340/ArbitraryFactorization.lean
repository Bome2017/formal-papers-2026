module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Blanco-Chacón, Rodrigo Martín
   Sánchez-Ledesma, Raúl Durán Díaz, "Extensions of root-based attacks against PLWE via
   isomorphisms of rings", arXiv:2607.01340, https://arxiv.org/abs/2607.01340. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2607_01340.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Arbitrary Polynomial Factorizations and Ring Isomorphisms

Formalization of Sections 3 and 4 (`main.tex:588-914`) of
Blanco-Chacón, Martín Sánchez-Ledesma, and Durán Díaz,
*Extensions of root-based attacks against PLWE via isomorphisms of rings* (`arXiv:2607.01340`).

## Main results

* `Papers.arxiv_2607_01340.trace_pow_recurrence` and
  `Papers.arxiv_2607_01340.trace_pow_piecewise`: Lemma `l.1` (`main.tex:648-667`), linear
  recurrence for traces of powers $\mathrm{Tr}(\alpha^j)$ of a root of a monic polynomial.
* `Papers.arxiv_2607_01340.trace_aeval_eq_sum_coeff_mul_trace_pow`: trace evaluation formula
  (`main.tex:674-676`).
* `Papers.arxiv_2607_01340.exists_ringEquiv_of_sameFactorizationStructure` and
  `Papers.arxiv_2607_01340.exists_ringEquiv_of_intPoly_sameFactorizationStructure`:
  Proposition `p.1` (`main.tex:727-752`), existence of a ring isomorphism between polynomial
  quotient rings with the same factorization structure over $\mathbb{F}_q$.
* `Papers.arxiv_2607_01340.exists_ringHom_comp_of_ringEquiv`: Lemma `gen_comp_iso`
  (`main.tex:819-830`).
* `Papers.arxiv_2607_01340.ringHom_eq_evalQuotHom`,
  `Papers.arxiv_2607_01340.ringHom_root_degree_dvd`,
  `Papers.arxiv_2607_01340.surjective_ringHom_eq_evalQuotHom`, and
  `Papers.arxiv_2607_01340.counterexample_unique_eval_hom_without_surjective`:
  Lemma `unique_eval_hom` (`main.tex:833-854`), showing that every ring homomorphism
  $\mathbb{F}_q[x]/(f) \to E$ is evaluation at a root of $f$ of degree dividing
  $[E : \mathbb{F}_q]$, with exact degree $[E : \mathbb{F}_q]$ under surjectivity, together with a
  concrete counterexample showing surjectivity cannot be dropped for the exact-degree conclusion.
* `Papers.arxiv_2607_01340.evalQuotHom_comp_ringEquiv` and
  `Papers.arxiv_2607_01340.trace_evalQuotHom_comp_eq`: Lemma `equality_evaluation`,
  Corollary `c.1`, and Equation `eq.5` (`main.tex:859-898`).
-/

open scoped Polynomial

public section

namespace Papers.arxiv_2607_01340

/-! ### Section 3: Lemma `l.1` — Trace Recurrence for Arbitrary Factors -/

/-- Lemma `l.1` (`main.tex:648-667`), recurrence branch: if $\alpha \in E$ is a root of
$g(x) = x^n - \sum_{k=0}^{n-1} a_k x^k \in \mathbb{F}_q[x]$, then for every $j \ge n$,
$$\mathrm{Tr}(\alpha^j) = \sum_{k=0}^{n-1} a_k \mathrm{Tr}(\alpha^{j - n + k}).$$ -/
public theorem trace_pow_recurrence {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    {n : ℕ} (a : ℕ → ZMod q) {α : E}
    (hα : Polynomial.aeval α
      (Polynomial.X ^ n - ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k) = 0)
    {j : ℕ} (hj : n ≤ j) :
    Algebra.trace (ZMod q) E (α ^ j) =
      ∑ k ∈ Finset.range n, a k * Algebra.trace (ZMod q) E (α ^ (j - n + k)) := by
  have hpow_n : α ^ n = ∑ k ∈ Finset.range n, a k • α ^ k := by
    have h0 := hα
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
      ← Algebra.smul_def, sub_eq_zero] at h0
    exact h0
  have hpow_j : α ^ j = ∑ k ∈ Finset.range n, a k • α ^ (j - n + k) := by
    calc
      α ^ j = α ^ (j - n + n) := by rw [Nat.sub_add_cancel hj]
      _ = α ^ (j - n) * α ^ n := by rw [pow_add]
      _ = α ^ (j - n) * ∑ k ∈ Finset.range n, a k • α ^ k := by rw [hpow_n]
      _ = ∑ k ∈ Finset.range n, a k • α ^ (j - n + k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_smul_comm, ← pow_add]
  rw [hpow_j, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Lemma `l.1` (`main.tex:648-667`), piecewise formulation for $\beta_j := \mathrm{Tr}(\alpha^j)$
matching the displayed equation in the paper. -/
public theorem trace_pow_piecewise {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    {n : ℕ} (a : ℕ → ZMod q) {α : E}
    (hα : Polynomial.aeval α
      (Polynomial.X ^ n - ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k) = 0)
    (j : ℕ) :
    Algebra.trace (ZMod q) E (α ^ j) =
      if j < n then Algebra.trace (ZMod q) E (α ^ j)
      else ∑ k ∈ Finset.range n, a k * Algebra.trace (ZMod q) E (α ^ (j - n + k)) := by
  split_ifs with hlt
  · rfl
  · exact trace_pow_recurrence a hα (Nat.le_of_not_lt hlt)

/-- Section 3 (`main.tex:674-676`): for any polynomial $e(x) \in \mathbb{F}_q[x]$ of degree $< N$,
$\mathrm{Tr}(e(\alpha)) = \sum_{i=0}^{N-1} e_i \mathrm{Tr}(\alpha^i)$. -/
public theorem trace_aeval_eq_sum_coeff_mul_trace_pow {q : ℕ} {E : Type*} [CommRing E]
    [Algebra (ZMod q) E] (α : E) {N : ℕ} {e : (ZMod q)[X]} (he : e.natDegree < N) :
    Algebra.trace (ZMod q) E (Polynomial.aeval α e) =
      ∑ i ∈ Finset.range N, e.coeff i * Algebra.trace (ZMod q) E (α ^ i) := by
  have hesum : e = ∑ i ∈ Finset.range N, Polynomial.C (e.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range' e N he]
    refine Finset.sum_congr rfl fun i _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
  conv_lhs => rw [hesum]
  simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, ← Algebra.smul_def,
    map_smul, smul_eq_mul]

/-! ### Section 4: Proposition `p.1` — Existence of Ring Isomorphisms via CRT -/

private theorem separable_nodup_normalizedFactors {F : Type*} [Field F] [DecidableEq F] {f : F[X]}
    (hf : f.Separable) : (UniqueFactorizationMonoid.normalizedFactors f).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro p
  by_contra hgt
  have h2 : 2 ≤ (UniqueFactorizationMonoid.normalizedFactors f).count p := by omega
  have hp_mem : p ∈ UniqueFactorizationMonoid.normalizedFactors f :=
    Multiset.count_pos.mp (by omega)
  have hpirr : Irreducible p :=
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp_mem
  have hle : Multiset.replicate 2 p ≤ UniqueFactorizationMonoid.normalizedFactors f :=
    Multiset.le_iff_count.mpr fun a ↦ by
      by_cases ha : a = p
      · subst ha; simpa using h2
      · simp [ha]
  have hdvd_prod : p * p ∣ (UniqueFactorizationMonoid.normalizedFactors f).prod := by
    have h1 := Multiset.prod_dvd_prod_of_le hle
    simpa [Multiset.prod_replicate, sq] using h1
  have hdvd_f : p * p ∣ f :=
    hdvd_prod.trans (UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero).dvd
  exact hpirr.not_isUnit (hf.squarefree p hdvd_f)

private theorem card_fiber_fin_eq_list_count {α : Type*} (L : List α) (f : α → ℕ) (d : ℕ) :
    Fintype.card {i : Fin L.length // f L[i] = d} = (L.map f).count d := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.count_cons]
    have hsplit : Fintype.card {i : Fin (a :: t).length // f (a :: t)[i] = d} =
        (if f a = d then 1 else 0) + Fintype.card {j : Fin t.length // f t[j] = d} := by
      simp only [Fintype.card_subtype, Finset.card_filter]
      exact Fin.sum_univ_succ (f := fun i : Fin (t.length + 1) ↦
        if f (a :: t)[i] = d then (1 : ℕ) else 0)
    rw [hsplit, ih]
    by_cases hfa : f a = d
    · simp [hfa, Nat.add_comm]
    · simp [hfa]

private theorem exists_equiv_of_list_perm {α β : Type*} {L₁ : List α} {L₂ : List β}
    {f : α → ℕ} {g : β → ℕ} (h : (L₁.map f).Perm (L₂.map g)) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, f L₁[i] = g L₂[e i] := by
  have hcard : ∀ d : ℕ,
      Fintype.card {i : Fin L₁.length // f L₁[i] = d} =
        Fintype.card {j : Fin L₂.length // g L₂[j] = d} := fun d ↦ by
    rw [card_fiber_fin_eq_list_count, card_fiber_fin_eq_list_count]
    exact h.count_eq d
  let eFiber : ∀ d : ℕ, {i : Fin L₁.length // f L₁[i] = d} ≃ {j : Fin L₂.length // g L₂[j] = d} :=
    fun d ↦ Fintype.equivOfCardEq (hcard d)
  let e : Fin L₁.length ≃ Fin L₂.length :=
    ((Equiv.sigmaFiberEquiv (fun i : Fin L₁.length ↦ f L₁[i])).symm.trans
      (Equiv.sigmaCongrRight eFiber)).trans
      (Equiv.sigmaFiberEquiv (fun j : Fin L₂.length ↦ g L₂[j]))
  refine ⟨e, fun i ↦ ?_⟩
  exact (eFiber (f L₁[i]) ⟨i, rfl⟩).property.symm

private noncomputable def quotSpanEquivPiOfList {q : ℕ} [Fact (Nat.Prime q)]
    {f : (ZMod q)[X]} (hf : f.Separable) :
    let L := (UniqueFactorizationMonoid.normalizedFactors f).toList
    ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) ≃+*
      ∀ i : Fin L.length, ((ZMod q)[X] ⧸ Ideal.span ({L[i]} : Set (ZMod q)[X])) := by
  intro L
  have hnodup_ms : (UniqueFactorizationMonoid.normalizedFactors f).Nodup :=
    separable_nodup_normalizedFactors hf
  have hnodup : L.Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact hnodup_ms
  have hmem : ∀ i : Fin L.length, L[i] ∈ UniqueFactorizationMonoid.normalizedFactors f := fun i ↦
    Multiset.mem_toList.mp (List.getElem_mem i.isLt)
  have hcop : ∀ i j : Fin L.length, i ≠ j → IsCoprime L[i] L[j] := by
    intro i j hij
    have hi_irr : Irreducible L[i] :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (hmem i)
    have hne : L[i] ≠ L[j] := fun heq ↦ hij ((List.nodup_iff_injective_getElem.mp hnodup) heq)
    have hnotdvd : ¬ L[i] ∣ L[j] := fun hdvd ↦
      hne (UniqueFactorizationMonoid.normalizedFactors_eq_of_dvd f _ (hmem i) _ (hmem j) hdvd)
    exact hi_irr.coprime_iff_not_dvd.mpr hnotdvd
  have hspan_eq : Ideal.span ({f} : Set (ZMod q)[X]) =
      ⨅ i : Fin L.length, Ideal.span ({L[i]} : Set (ZMod q)[X]) := by
    rw [Ideal.iInf_span_singleton hcop]
    have hprod_eq : (∏ i : Fin L.length, L[i]) =
        (UniqueFactorizationMonoid.normalizedFactors f).prod := by
      have hfin : (∏ i : Fin L.length, L[i]) = L.prod := by
        rw [← List.prod_ofFn]
        congr 1
        exact List.ofFn_getElem
      rw [hfin]
      have hcoe : (L : Multiset (ZMod q)[X]) = UniqueFactorizationMonoid.normalizedFactors f :=
        Multiset.coe_toList _
      rw [← hcoe, Multiset.prod_coe]
    rw [hprod_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr
      (UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero).symm
  exact (Ideal.quotEquivOfEq hspan_eq).trans
    (Ideal.quotientInfRingEquivPiQuotient
      (fun i : Fin L.length ↦ Ideal.span ({L[i]} : Set (ZMod q)[X]))
      fun i j hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop i j hij))

private theorem card_quotient_span_of_irreducible {q : ℕ} [Fact (Nat.Prime q)]
    {p : (ZMod q)[X]} (hp : Irreducible p) :
    Nat.card ((ZMod q)[X] ⧸ Ideal.span ({p} : Set (ZMod q)[X])) = q ^ p.natDegree := by
  have : Fact (Irreducible p) := ⟨hp⟩
  change Nat.card (AdjoinRoot p) = q ^ p.natDegree
  let pb : PowerBasis (ZMod q) (AdjoinRoot p) := AdjoinRoot.powerBasis hp.ne_zero
  have _ : FiniteDimensional (ZMod q) (AdjoinRoot p) := pb.finite
  have _ : Finite (AdjoinRoot p) := Module.finite_of_finite (ZMod q)
  let _ : Fintype (AdjoinRoot p) := Fintype.ofFinite (AdjoinRoot p)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q), ZMod.card,
    pb.finrank, AdjoinRoot.powerBasis_dim]

/-- Proposition `p.1` (`main.tex:727-752`): if two separable polynomials $f, g \in \mathbb{F}_q[x]$
have the same factorization structure over $\mathbb{F}_q$, then there exists a ring isomorphism
$\mathbb{F}_q[x]/(f(x)) \simeq \mathbb{F}_q[x]/(g(x))$. -/
public theorem exists_ringEquiv_of_sameFactorizationStructure {q : ℕ} [Fact (Nat.Prime q)]
    {f g : (ZMod q)[X]} (h : SameFactorizationStructure f g) :
    Nonempty (((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) ≃+*
      ((ZMod q)[X] ⧸ Ideal.span ({g} : Set (ZMod q)[X]))) := by
  let Lf := (UniqueFactorizationMonoid.normalizedFactors f).toList
  let Lg := (UniqueFactorizationMonoid.normalizedFactors g).toList
  have hperm : (Lf.map Polynomial.natDegree).Perm (Lg.map Polynomial.natDegree) := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((Lf.map Polynomial.natDegree : List ℕ) : Multiset ℕ) =
        (UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree := by
      rw [← Multiset.map_coe, Multiset.coe_toList]
    have h2 : ((Lg.map Polynomial.natDegree : List ℕ) : Multiset ℕ) =
        (UniqueFactorizationMonoid.normalizedFactors g).map Polynomial.natDegree := by
      rw [← Multiset.map_coe, Multiset.coe_toList]
    rw [h1, h2, h.map_natDegree_eq]
  rcases exists_equiv_of_list_perm hperm with ⟨e, he⟩
  have hfactor_iso : ∀ i : Fin Lf.length,
      Nonempty (((ZMod q)[X] ⧸ Ideal.span ({Lf[i]} : Set (ZMod q)[X])) ≃+*
        ((ZMod q)[X] ⧸ Ideal.span ({Lg[e i]} : Set (ZMod q)[X]))) := by
    intro i
    have hfi : Irreducible Lf[i] :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor _
        (Multiset.mem_toList.mp (List.getElem_mem i.isLt))
    have hgi : Irreducible Lg[e i] :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor _
        (Multiset.mem_toList.mp (List.getElem_mem (e i).isLt))
    have _ : (Ideal.span ({Lf[i]} : Set (ZMod q)[X])).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hfi
    have _ : (Ideal.span ({Lg[e i]} : Set (ZMod q)[X])).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hgi
    let _ : Field ((ZMod q)[X] ⧸ Ideal.span ({Lf[i]} : Set (ZMod q)[X])) := Ideal.Quotient.field _
    let _ : Field ((ZMod q)[X] ⧸ Ideal.span ({Lg[e i]} : Set (ZMod q)[X])) := Ideal.Quotient.field _
    have hcard_f := card_quotient_span_of_irreducible hfi
    have hcard_g := card_quotient_span_of_irreducible hgi
    have _ : Finite ((ZMod q)[X] ⧸ Ideal.span ({Lf[i]} : Set (ZMod q)[X])) :=
      Nat.finite_of_card_ne_zero
        (by rw [hcard_f]; exact pow_ne_zero _ (Fact.out : Nat.Prime q).ne_zero)
    have _ : Finite ((ZMod q)[X] ⧸ Ideal.span ({Lg[e i]} : Set (ZMod q)[X])) :=
      Nat.finite_of_card_ne_zero
        (by rw [hcard_g]; exact pow_ne_zero _ (Fact.out : Nat.Prime q).ne_zero)
    let _ : Fintype ((ZMod q)[X] ⧸ Ideal.span ({Lf[i]} : Set (ZMod q)[X])) := Fintype.ofFinite _
    let _ : Fintype ((ZMod q)[X] ⧸ Ideal.span ({Lg[e i]} : Set (ZMod q)[X])) := Fintype.ofFinite _
    have hcard_eq :
        Fintype.card ((ZMod q)[X] ⧸ Ideal.span ({Lf[i]} : Set (ZMod q)[X])) =
          Fintype.card ((ZMod q)[X] ⧸ Ideal.span ({Lg[e i]} : Set (ZMod q)[X])) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_f, hcard_g, he i]
    exact ⟨FiniteField.ringEquivOfCardEq hcard_eq⟩
  let φ : ∀ i : Fin Lf.length,
      ((ZMod q)[X] ⧸ Ideal.span ({Lf[i]} : Set (ZMod q)[X])) ≃+*
        ((ZMod q)[X] ⧸ Ideal.span ({Lg[e i]} : Set (ZMod q)[X])) :=
    fun i ↦ Classical.choice (hfactor_iso i)
  let isoPi : (∀ i : Fin Lf.length, ((ZMod q)[X] ⧸ Ideal.span ({Lf[i]} : Set (ZMod q)[X]))) ≃+*
      (∀ j : Fin Lg.length, ((ZMod q)[X] ⧸ Ideal.span ({Lg[j]} : Set (ZMod q)[X]))) :=
    (RingEquiv.piCongrRight φ).trans
      (RingEquiv.piCongrLeft' (fun j : Fin Lg.length ↦
        ((ZMod q)[X] ⧸ Ideal.span ({Lg[j]} : Set (ZMod q)[X]))) e.symm).symm
  exact ⟨((quotSpanEquivPiOfList h.separable_left).trans isoPi).trans
    (quotSpanEquivPiOfList h.separable_right).symm⟩

/-- Proposition `p.1` (`main.tex:727-752`), integer-polynomial form: if $f, g \in \mathbb{Z}[x]$
have the same factorization structure modulo $q$, then
$\mathbb{F}_q[x]/(f \bmod q) \simeq \mathbb{F}_q[x]/(g \bmod q)$. -/
public theorem exists_ringEquiv_of_intPoly_sameFactorizationStructure {q : ℕ} [Fact (Nat.Prime q)]
    {f g : ℤ[X]}
    (h : SameFactorizationStructure (f.map (Int.castRingHom (ZMod q)))
      (g.map (Int.castRingHom (ZMod q)))) :
    Nonempty (((ZMod q)[X] ⧸
        Ideal.span ({f.map (Int.castRingHom (ZMod q))} : Set (ZMod q)[X])) ≃+*
      ((ZMod q)[X] ⧸ Ideal.span ({g.map (Int.castRingHom (ZMod q))} : Set (ZMod q)[X]))) :=
  exists_ringEquiv_of_sameFactorizationStructure h

/-! ### Section 4: Lemmas `gen_comp_iso`, `unique_eval_hom`, `equality_evaluation`,
Corollary `c.1` -/

/-- Lemma `gen_comp_iso` (`main.tex:819-830`): given a ring isomorphism $\psi \colon A \simeq B$,
every ring homomorphism $\eta \colon A \to C$ factors as $\eta = \xi \circ \psi$ for a ring
homomorphism $\xi \colon B \to C$. -/
public theorem exists_ringHom_comp_of_ringEquiv {A B C : Type*} [Semiring A] [Semiring B]
    [Semiring C] (ψ : A ≃+* B) (η : A →+* C) :
    ∃ ξ : B →+* C, η = ξ.comp ψ.toRingHom :=
  ⟨η.comp ψ.symm.toRingHom, by ext x; simp⟩

private theorem ringHom_eq_algebraMap_on_zmod {q : ℕ} {E : Type*} [CommRing E]
    [Algebra (ZMod q) E] (g : ZMod q →+* E) (c : ZMod q) :
    g c = algebraMap (ZMod q) E c := by
  rcases ZMod.intCast_surjective c with ⟨a, rfl⟩
  rw [map_intCast, map_intCast]

/-- Lemma `unique_eval_hom` (`main.tex:833-854`), evaluation characterization: every ring
homomorphism $\phi \colon \mathbb{F}_q[x]/(f(x)) \to E$ into a commutative $\mathbb{F}_q$-algebra
$E$ is uniquely of the form $\mathrm{ev}_\alpha$ for a root $\alpha \in E$ of $f$. -/
public theorem ringHom_eq_evalQuotHom {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) (φ : ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) →+* E) :
    ∃ (α : E) (hα : Polynomial.aeval α f = 0), φ = evalQuotHom f α hα := by
  let α : E := φ (Ideal.Quotient.mk _ Polynomial.X)
  have hcomp : φ.comp (Ideal.Quotient.mk (Ideal.span ({f} : Set (ZMod q)[X]))) =
      (Polynomial.aeval α).toRingHom := by
    apply Polynomial.ringHom_ext'
    · ext c
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]
        using ringHom_eq_algebraMap_on_zmod
          ((φ.comp (Ideal.Quotient.mk (Ideal.span ({f} : Set (ZMod q)[X])))).comp Polynomial.C) c
    · simp [α]
  have hα : Polynomial.aeval α f = 0 := by
    have h1 := congrFun (congrArg DFunLike.coe hcomp) f
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    rw [← h1]
    have hf0 : Ideal.Quotient.mk (Ideal.span ({f} : Set (ZMod q)[X])) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
    rw [hf0, map_zero]
  refine ⟨α, hα, ?_⟩
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro p
  have hp := congrFun (congrArg DFunLike.coe hcomp) p
  simpa only [RingHom.comp_apply, evalQuotHom_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hp

/-- Uniqueness of the root representing a ring homomorphism $\mathbb{F}_q[x]/(f) \to E$. -/
public theorem evalQuotHom_inj_root {q : ℕ} {E : Type*} [CommRing E] [Algebra (ZMod q) E]
    (f : (ZMod q)[X]) {α₁ α₂ : E} (h₁ : Polynomial.aeval α₁ f = 0)
    (h₂ : Polynomial.aeval α₂ f = 0) (heq : evalQuotHom f α₁ h₁ = evalQuotHom f α₂ h₂) :
    α₁ = α₂ := by
  have h := congrFun (congrArg DFunLike.coe heq) (Ideal.Quotient.mk _ Polynomial.X)
  simpa using h

/-- For any ring homomorphism $\phi \colon \mathbb{F}_q[x]/(f) \to E$ into a finite field
extension $E/\mathbb{F}_q$, the root $\alpha = \phi(\bar{x})$ has minimal polynomial dividing `f`
and degree dividing $[E : \mathbb{F}_q]$. -/
public theorem ringHom_root_degree_dvd {q : ℕ} [Fact (Nat.Prime q)] {E : Type*} [Field E]
    [Algebra (ZMod q) E] [FiniteDimensional (ZMod q) E]
    (f : (ZMod q)[X]) (φ : ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) →+* E) :
    let α := φ (Ideal.Quotient.mk _ Polynomial.X)
    minpoly (ZMod q) α ∣ f ∧
      (minpoly (ZMod q) α).natDegree ∣ Module.finrank (ZMod q) E := by
  intro α
  rcases ringHom_eq_evalQuotHom f φ with ⟨α', hα', hφ⟩
  have hαeq : α = α' := by
    have := congrFun (congrArg DFunLike.coe hφ) (Ideal.Quotient.mk _ Polynomial.X)
    simpa [α] using this
  subst hαeq
  refine ⟨minpoly.dvd (ZMod q) α hα', ?_⟩
  have hint : IsIntegral (ZMod q) α := Algebra.IsIntegral.isIntegral α
  rw [← IntermediateField.adjoin.finrank hint]
  exact ⟨Module.finrank (IntermediateField.adjoin (ZMod q) {α}) E,
    (Module.finrank_mul_finrank (ZMod q) (IntermediateField.adjoin (ZMod q) {α}) E).symm⟩

/-- Lemma `unique_eval_hom` (`main.tex:833-854`), repaired exact-degree version: a *surjective*
ring homomorphism $\phi \colon \mathbb{F}_q[x]/(f) \to E$ onto a finite extension
$E/\mathbb{F}_q$ is $\mathrm{ev}_\alpha$ for a root $\alpha \in E$ of $f$ of degree
*exactly* $[E : \mathbb{F}_q]$ over $\mathbb{F}_q$. -/
public theorem surjective_ringHom_eq_evalQuotHom {q : ℕ} [Fact (Nat.Prime q)] {E : Type*} [Field E]
    [Algebra (ZMod q) E] [FiniteDimensional (ZMod q) E]
    (f : (ZMod q)[X]) (φ : ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) →+* E)
    (hsurj : Function.Surjective φ) :
    ∃ (α : E) (hα : Polynomial.aeval α f = 0),
      (minpoly (ZMod q) α).natDegree = Module.finrank (ZMod q) E ∧ φ = evalQuotHom f α hα := by
  rcases ringHom_eq_evalQuotHom f φ with ⟨α, hα, hφ⟩
  refine ⟨α, hα, ?_, hφ⟩
  have hint : IsIntegral (ZMod q) α := Algebra.IsIntegral.isIntegral α
  have hadj_top : IntermediateField.adjoin (ZMod q) {α} = ⊤ := by
    rw [IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic]
    rw [eq_top_iff]
    intro y _
    rcases hsurj y with ⟨x, rfl⟩
    rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    rw [hφ, evalQuotHom_mk, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨p, rfl⟩
  rw [← IntermediateField.adjoin.finrank hint, hadj_top, IntermediateField.finrank_top']

private theorem irreducible_int_of_monic_of_irreducible_map {p : ℕ} [Fact (Nat.Prime p)]
    {f : ℤ[X]} (hf : f.Monic)
    (hmap : Irreducible (f.map (Int.castRingHom (ZMod p)))) : Irreducible f := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · exact hmap.not_isUnit (hu.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
  · have hdeg_f : (f.map (Int.castRingHom (ZMod p))).natDegree = f.natDegree :=
      hf.natDegree_map (Int.castRingHom (ZMod p))
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hab
      rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul] at this
      exact this.symm
    have ha_unit : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlead⟩
    have hb_unit : IsUnit b.leadingCoeff :=
      isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, mul_comm a.leadingCoeff b.leadingCoeff ▸ hlead⟩
    have ha_map_ne : Int.castRingHom (ZMod p) a.leadingCoeff ≠ 0 :=
      (ha_unit.map (Int.castRingHom (ZMod p))).ne_zero
    have hb_map_ne : Int.castRingHom (ZMod p) b.leadingCoeff ≠ 0 :=
      (hb_unit.map (Int.castRingHom (ZMod p))).ne_zero
    have hdeg_a : (a.map (Int.castRingHom (ZMod p))).natDegree = a.natDegree :=
      le_antisymm Polynomial.natDegree_map_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact ha_map_ne))
    have hdeg_b : (b.map (Int.castRingHom (ZMod p))).natDegree = b.natDegree :=
      le_antisymm Polynomial.natDegree_map_le
        (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hb_map_ne))
    have hmap_mul : f.map (Int.castRingHom (ZMod p)) =
        a.map (Int.castRingHom (ZMod p)) * b.map (Int.castRingHom (ZMod p)) := by
      rw [hab, Polynomial.map_mul]
    rcases hmap.isUnit_or_isUnit hmap_mul with hu | hu
    · left
      have ha0 : a.natDegree = 0 := by
        rw [← hdeg_a]
        exact Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      have hcoeff : a.coeff 0 = a.leadingCoeff := by
        rw [Polynomial.leadingCoeff, ha0]
      rw [hcoeff]
      exact ha_unit.map Polynomial.C
    · right
      have hb0 : b.natDegree = 0 := by
        rw [← hdeg_b]
        exact Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
      have hcoeff : b.coeff 0 = b.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hb0]
      rw [hcoeff]
      exact hb_unit.map Polynomial.C

private theorem irreducible_X_sq_add_one_zmod3 :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    Irreducible (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]) := by
  intro _
  have hdeg : (Polynomial.X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) ?_
  intro x hx
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  have hval := congrArg ZMod.val hx
  rw [ZMod.val_zero] at hval
  fin_cases x <;> contradiction

/-- Counterexample showing that surjectivity is necessary for the exact-degree conclusion of
Lemma `unique_eval_hom` (`main.tex:833-854`): for $q = 3$, the monic irreducible integer
polynomial $f_{\mathbb{Z}}(x) = x^3 + 2x^2 + x + 5$ reduces modulo $3$ to the separable polynomial
$f(x) = (x - 1)(x^2 + 1) \in \mathbb{F}_3[x]$, yet for every quadratic extension $E/\mathbb{F}_3$
(in particular $\mathbb{F}_9$), $\mathrm{ev}_1 \colon \mathbb{F}_3[x]/(f) \to E$ is a ring
homomorphism whose root $1$ has degree $1 \ne 2 = [E : \mathbb{F}_3]$. -/
public theorem counterexample_unique_eval_hom_without_surjective :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let fZ : ℤ[X] := Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + Polynomial.X + 5
    let f : (ZMod 3)[X] := fZ.map (Int.castRingHom (ZMod 3))
    fZ.Monic ∧ Irreducible fZ ∧ f.Separable ∧
      (∀ (E : Type) [Field E] [Algebra (ZMod 3) E] [FiniteDimensional (ZMod 3) E],
        Module.finrank (ZMod 3) E = 2 →
          ∃ φ : ((ZMod 3)[X] ⧸ Ideal.span ({f} : Set (ZMod 3)[X])) →+* E,
            (minpoly (ZMod 3) (φ (Ideal.Quotient.mk _ Polynomial.X))).natDegree ≠
              Module.finrank (ZMod 3) E) ∧
      (∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 3) E) (_ : FiniteDimensional (ZMod 3) E),
        Module.finrank (ZMod 3) E = 2) := by
  intro _ fZ f
  let g : (ZMod 3)[X] := Polynomial.X ^ 2 + 1
  have hg_irr : Irreducible g := irreducible_X_sq_add_one_zmod3
  have _ : Fact (Irreducible g) := ⟨hg_irr⟩
  have hfZ_monic : fZ.Monic := by
    dsimp only [fZ]
    monicity!
  have hfZ_irr : Irreducible fZ := by
    have _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    refine irreducible_int_of_monic_of_irreducible_map (p := 2) hfZ_monic ?_
    have hmap2 : fZ.map (Int.castRingHom (ZMod 2)) = Polynomial.X ^ 3 + Polynomial.X + 1 := by
      dsimp only [fZ]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_ofNat]
      have h2 : (2 : (ZMod 2)[X]) = 0 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_0]
        exact congrArg Polynomial.C (ZMod.val_injective 2 rfl)
      have h5 : (5 : (ZMod 2)[X]) = 1 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_1]
        exact congrArg Polynomial.C (ZMod.val_injective 2 rfl)
      rw [h2, h5]
      ring
    rw [hmap2]
    have hdeg2 : (Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 3 := by
      compute_degree!
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg2]) ?_
    intro x hx
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    have hval := congrArg ZMod.val hx
    rw [ZMod.val_zero] at hval
    fin_cases x <;> contradiction
  have hf_eq : f = (Polynomial.X - 1) * g := by
    dsimp only [f, fZ, g]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_ofNat]
    have h2 : (2 : (ZMod 3)[X]) = -1 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_1, ← Polynomial.C_neg]
      exact congrArg Polynomial.C (ZMod.val_injective 3 rfl)
    have h5 : (5 : (ZMod 3)[X]) = -1 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_1, ← Polynomial.C_neg]
      have h52 : (5 : ZMod 3) = 2 := ZMod.val_injective 3 rfl
      have h2m : (2 : ZMod 3) = -1 := ZMod.val_injective 3 rfl
      exact congrArg Polynomial.C (h52.trans h2m)
    rw [h2, h5]
    ring
  have hf_sep : f.Separable := by
    rw [hf_eq]
    have h1 : (Polynomial.X - 1 : (ZMod 3)[X]).Separable := by
      simpa [Polynomial.C_1] using (Polynomial.separable_X_sub_C (x := (1 : ZMod 3)))
    have h2 : g.Separable := PerfectField.separable_of_irreducible hg_irr
    have hcop : IsCoprime (Polynomial.X - 1 : (ZMod 3)[X]) g := by
      have hirr1 : Irreducible (Polynomial.X - 1 : (ZMod 3)[X]) := by
        simpa [Polynomial.C_1] using Polynomial.irreducible_X_sub_C (1 : ZMod 3)
      refine hirr1.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hdvd' : Polynomial.X - Polynomial.C (1 : ZMod 3) ∣ g := by
        simpa [Polynomial.C_1] using hdvd
      have hroot : g.eval 1 = 0 := Polynomial.dvd_iff_isRoot.mp hdvd'
      simp only [g, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, one_pow] at hroot
      have hval := congrArg ZMod.val hroot
      rw [ZMod.val_zero] at hval
      contradiction
    exact h1.mul h2 hcop
  refine ⟨hfZ_monic, hfZ_irr, hf_sep, ?_, ?_⟩
  · intro E _ _ _ hfinrank
    have hroot1 : Polynomial.aeval (1 : E) f = 0 := by
      rw [hf_eq, map_mul, map_sub, Polynomial.aeval_X, map_one, sub_self, zero_mul]
    refine ⟨evalQuotHom f (1 : E) hroot1, ?_⟩
    rw [evalQuotHom_mk_X, hfinrank]
    have hmp : minpoly (ZMod 3) (1 : E) = Polynomial.X - Polynomial.C 1 := by
      have h1 : (1 : E) = algebraMap (ZMod 3) E 1 := (map_one _).symm
      rw [h1, minpoly.eq_X_sub_C]
    rw [hmp, Polynomial.natDegree_X_sub_C]
    decide
  · refine ⟨AdjoinRoot g, inferInstance, inferInstance,
      (AdjoinRoot.powerBasis hg_irr.ne_zero).finite, ?_⟩
    rw [(AdjoinRoot.powerBasis hg_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    dsimp only [g]
    compute_degree!

/-- An evaluation homomorphism $\mathrm{ev}_\beta \colon \mathbb{F}_q[x]/(g) \to E$ at a root
$\beta \in E$ of degree $[E : \mathbb{F}_q]$ over $\mathbb{F}_q$ is surjective onto $E$. -/
public theorem evalQuotHom_surjective_of_minpoly_natDegree_eq {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E] [FiniteDimensional (ZMod q) E]
    (g : (ZMod q)[X]) {β : E} (hβ : Polynomial.aeval β g = 0)
    (hdeg : (minpoly (ZMod q) β).natDegree = Module.finrank (ZMod q) E) :
    Function.Surjective (evalQuotHom g β hβ) := by
  have hint : IsIntegral (ZMod q) β := Algebra.IsIntegral.isIntegral β
  have hadj_finrank :
      Module.finrank (ZMod q) (IntermediateField.adjoin (ZMod q) {β}) =
        Module.finrank (ZMod q) E := by
    rw [IntermediateField.adjoin.finrank hint, hdeg]
  have hadj_top : IntermediateField.adjoin (ZMod q) {β} = ⊤ := by
    have hmul := Module.finrank_mul_finrank (ZMod q) (IntermediateField.adjoin (ZMod q) {β}) E
    rw [hadj_finrank] at hmul
    have hpos : 0 < Module.finrank (ZMod q) E := Module.finrank_pos
    have h1 : Module.finrank (IntermediateField.adjoin (ZMod q) {β}) E = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (by simpa using hmul)
    exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1
  have halg_top : Algebra.adjoin (ZMod q) ({β} : Set E) = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hint.isAlgebraic).mp hadj_top
  intro y
  have hy : y ∈ Algebra.adjoin (ZMod q) ({β} : Set E) := by rw [halg_top]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  rcases hy with ⟨p, rfl⟩
  exact ⟨Ideal.Quotient.mk _ p, evalQuotHom_mk g β hβ p⟩

/-- Lemma `equality_evaluation` and Corollary `c.1` (`main.tex:859-888`): given any ring
isomorphism $\psi \colon \mathbb{F}_q[x]/(f) \simeq \mathbb{F}_q[x]/(g)$ and any root
$\beta \in E$ of $g$ of degree $k = [E : \mathbb{F}_q]$ over $\mathbb{F}_q$, there exists a root
$\alpha \in E$ of $f$ of the same degree $k$ over $\mathbb{F}_q$ such that
$\mathrm{ev}_\alpha = \mathrm{ev}_\beta \circ \psi$. -/
public theorem evalQuotHom_comp_ringEquiv {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E] [FiniteDimensional (ZMod q) E]
    (f g : (ZMod q)[X])
    (ψ : ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) ≃+*
      ((ZMod q)[X] ⧸ Ideal.span ({g} : Set (ZMod q)[X])))
    {β : E} (hβ : Polynomial.aeval β g = 0)
    (hdeg : (minpoly (ZMod q) β).natDegree = Module.finrank (ZMod q) E) :
    ∃ (α : E) (hα : Polynomial.aeval α f = 0),
      (minpoly (ZMod q) α).natDegree = Module.finrank (ZMod q) E ∧
        evalQuotHom f α hα = (evalQuotHom g β hβ).comp ψ.toRingHom := by
  have hsurj : Function.Surjective ((evalQuotHom g β hβ).comp ψ.toRingHom) :=
    (evalQuotHom_surjective_of_minpoly_natDegree_eq g hβ hdeg).comp ψ.surjective
  rcases surjective_ringHom_eq_evalQuotHom f ((evalQuotHom g β hβ).comp ψ.toRingHom) hsurj with
    ⟨α, hα, hdeg_α, heq⟩
  exact ⟨α, hα, hdeg_α, heq.symm⟩

/-- Equation `eq.5` (`main.tex:895-898`): composing the trace-evaluation attack map
$\mathrm{Tr} \circ \mathrm{ev}_\beta$ with any ring isomorphism
$\psi \colon \mathbb{F}_q[x]/(f) \simeq \mathbb{F}_q[x]/(g)$ reduces identically to
$\mathrm{Tr} \circ \mathrm{ev}_\alpha$ for a degree-matched root $\alpha$ of $f$. -/
public theorem trace_evalQuotHom_comp_eq {q : ℕ} [Fact (Nat.Prime q)]
    {E : Type*} [Field E] [Algebra (ZMod q) E] [FiniteDimensional (ZMod q) E]
    (f g : (ZMod q)[X])
    (ψ : ((ZMod q)[X] ⧸ Ideal.span ({f} : Set (ZMod q)[X])) ≃+*
      ((ZMod q)[X] ⧸ Ideal.span ({g} : Set (ZMod q)[X])))
    {β : E} (hβ : Polynomial.aeval β g = 0)
    (hdeg : (minpoly (ZMod q) β).natDegree = Module.finrank (ZMod q) E) :
    ∃ (α : E) (hα : Polynomial.aeval α f = 0),
      (minpoly (ZMod q) α).natDegree = Module.finrank (ZMod q) E ∧
        ∀ x, Algebra.trace (ZMod q) E (evalQuotHom g β hβ (ψ x)) =
          Algebra.trace (ZMod q) E (evalQuotHom f α hα x) := by
  rcases evalQuotHom_comp_ringEquiv f g ψ hβ hdeg with ⟨α, hα, hdeg_α, heq⟩
  refine ⟨α, hα, hdeg_α, fun x ↦ ?_⟩
  have hx := congrFun (congrArg DFunLike.coe heq) x
  exact congrArg (Algebra.trace (ZMod q) E) hx.symm

end Papers.arxiv_2607_01340
