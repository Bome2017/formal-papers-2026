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

public import Papers.arxiv_2610_31901.Defs
public import PaperLib.RingTheory.Ideal.SymbolicPower
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDim

import PaperLib.RingTheory.Ideal.Colon

/-!
# Local v-Number Equality at Minimal Primes (`arXiv:2610.31901`)

This module formalizes the minimal-prime local `v`-number comparison and equality results from
Section 4 of Chau–Hà–Vu (*Associated primes and v-numbers of integral closures of powers of edge
ideals*, `arXiv:2610.31901`):

1. `lem_squarefree_minimal_prime_vNumber_le`: for a squarefree monomial ideal `I`, minimal prime
   `P ∈ I.minimalPrimes`, and `t ≥ 1`,
   `localVNumber (I ^ t).integralClosureIdeal P ≤ localVNumber (I ^ t) P`.
2. `integralClosureIdeal_pow_eq_of_isBipartite`: powers of edge ideals of finite bipartite graphs
   are integrally closed (`[SVV]`).
3. `lem_int_t`: if `C` is a vertex cover of `G` and `monomial a 1 ∈ \overline{I(G)^t}` has
   `C`-degree `t`, then `monomial a 1 ∈ I(G)^t`.
4. `thm_local_v`: for a simple graph `G`, `t ≥ 1`, and minimal prime
   `P ∈ (G.edgeIdeal k).minimalPrimes`, `(I(G)^t : x^α) = P ↔ (\overline{I(G)^t} : x^α) = P` and
   `v_P(\overline{I(G)^t}) = v_P(I(G)^t)`.

## Main declarations

- `lem_squarefree_minimal_prime_vNumber_le`
- `integralClosureIdeal_pow_eq_of_isBipartite`
- `lem_int_t`
- `thm_local_v`

## Source correspondence

Formalizes Section 4 (`VnumberIntegralClosures.tex:633-703`) of
`VnumberIntegralClosures.tex` (`arXiv:2610.31901`):
- Squarefree minimal-prime lemma (`637-642`): `lem_squarefree_minimal_prime_vNumber_le`.
- `\label{thm_local_v}` (`663-672`): `thm_local_v`.
- `\label{lem_int_t}` (`676-678`): `lem_int_t`.
- Bipartite normality `[SVV]` (`682`): `integralClosureIdeal_pow_eq_of_isBipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### 1. Squarefree Minimal-Prime Local v-Number Bound -/

section SquarefreeMinimalPrime

variable {V k : Type*}

private lemma finsupp_sum_apply' {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (x : β) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma X_mem_coordVarIdeal_iff' {R : Type*} [CommSemiring R] [Nontrivial R]
    {S : Set V} {v : V} : (X v : MvPolynomial V R) ∈ coordVarIdeal R S ↔ v ∈ S := by
  classical
  rw [mem_coordVarIdeal_iff]; refine ⟨fun h ↦ ?_, fun hv m hm ↦ ?_⟩
  · obtain ⟨i, hiS, hne⟩ := h (Finsupp.single v 1)
      (by rw [X, support_monomial, ite_eq_right one_ne_zero]; simp)
    have hiv : i = v := by by_contra hneq; exact hne (Finsupp.single_eq_of_ne hneq)
    exact hiv ▸ hiS
  · rw [X, support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
    subst hm; exact ⟨v, hv, by simp⟩

private lemma sum_sub_single_add_one (s : Finset V) (a : V →₀ ℕ) {v₀ : V} (hv₀ : v₀ ∈ s)
    (hnz : a v₀ ≠ 0) : ∑ v ∈ s, (a - Finsupp.single v₀ (1 : ℕ)) v + 1 = ∑ v ∈ s, a v := by
  classical
  have h : ∀ v ∈ s, (a - Finsupp.single v₀ (1 : ℕ)) v + (if v = v₀ then 1 else 0) = a v := by
    intro v _; by_cases hvv : v = v₀
    · subst hvv; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, ↓reduceIte]; omega
    · simp [hvv]
  rw [← Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hv₀]

private lemma mem_coordVarIdeal_pow_iff {R : Type*} [CommSemiring R] [Nontrivial R] [Finite V]
    {T : Set V} {t : ℕ} {a : V →₀ ℕ} :
    monomial a (1 : R) ∈ coordVarIdeal R T ^ t ↔ t ≤ ∑ v ∈ T.toFinite.toFinset, a v := by
  classical
  have hI : IsMonomialIdeal (coordVarIdeal R T) := isMonomialIdeal_coordVarIdeal R T
  constructor
  · intro ha; rw [← mem_monomialUpperSet_iff, hI.mem_monomialUpperSet_pow_iff] at ha
    obtain ⟨f, hf, hfle⟩ := ha
    have h1 : ∀ j : Fin t, 1 ≤ ∑ v ∈ T.toFinite.toFinset, f j v := fun j ↦ by
      obtain ⟨v, hvT, hvnz⟩ := (mem_coordVarIdeal_iff R).mp (mem_monomialUpperSet_iff.mp (hf j))
        (f j) (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
      exact (Nat.one_le_iff_ne_zero.mpr hvnz).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (T.toFinite.mem_toFinset.mpr hvT))
    calc t = ∑ _j : Fin t, 1 := by simp
      _ ≤ ∑ j : Fin t, ∑ v ∈ T.toFinite.toFinset, f j v := Finset.sum_le_sum fun j _ ↦ h1 j
      _ = ∑ v ∈ T.toFinite.toFinset, (∑ j : Fin t, f j) v := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ (finsupp_sum_apply' _ f v).symm
      _ ≤ ∑ v ∈ T.toFinite.toFinset, a v := Finset.sum_le_sum fun v _ ↦ hfle v
  · intro hle; induction t generalizing a with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ t ih =>
      have hpos : 0 < ∑ v ∈ T.toFinite.toFinset, a v := by omega
      obtain ⟨v₀, hv₀, hv₀pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have ha_eq : a = Finsupp.single v₀ 1 + (a - Finsupp.single v₀ 1) := by
        ext v; by_cases hvv : v = v₀
        · subst hvv
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]; omega
        · simp [hvv]
      have hsum := sum_sub_single_add_one T.toFinite.toFinset a hv₀ hv₀pos
      rw [ha_eq, ← one_mul (1 : R), ← monomial_mul_monomial, ← X, pow_succ']
      exact Ideal.mul_mem_mul (X_mem_coordVarIdeal_iff'.mpr (T.toFinite.mem_toFinset.mp hv₀))
        (ih (by omega))

private lemma integralClosureIdeal_coordVarIdeal_pow [CommRing k] [IsDomain k] [Finite V]
    (T : Set V) (t : ℕ) : (coordVarIdeal k T ^ t).integralClosureIdeal = coordVarIdeal k T ^ t := by
  classical
  refine le_antisymm ?_ (Ideal.le_integralClosureIdeal _)
  have hL := (isMonomialIdeal_coordVarIdeal k T).isMonomialIdeal_integralClosureIdeal_pow t
  rw [← hL.monomialUpperSet_subset_iff]
  intro a ha; rw [SetLike.mem_coe, mem_monomialUpperSet_iff] at ha ⊢
  obtain ⟨y, hy0, hyle, hysum⟩ :=
    ((isMonomialIdeal_coordVarIdeal k T).monomial_mem_integralClosureIdeal_pow_iff t a).mp ha
  have hg1 : ∀ g : minimalMonomialFinset (coordVarIdeal k T),
      (1 : ℝ) ≤ ∑ v ∈ T.toFinite.toFinset, (g.1 v : ℝ) := fun g ↦ by
    have h1 : (1 : ℝ) ≤ ((∑ v ∈ T.toFinite.toFinset, g.1 v : ℕ) : ℝ) := by
      exact_mod_cast mem_coordVarIdeal_pow_iff.mp
        (by rw [pow_one]; exact (mem_minimalMonomialFinset_iff.mp g.2).prop)
    simpa only [Nat.cast_sum] using h1
  have hle_real : (t : ℝ) ≤ ∑ v ∈ T.toFinite.toFinset, (a v : ℝ) :=
    calc (t : ℝ) ≤ ∑ g, y g := hysum
      _ = ∑ g, 1 * y g := by simp
      _ ≤ ∑ g, (∑ v ∈ T.toFinite.toFinset, (g.1 v : ℝ)) * y g :=
        Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hg1 g) (hy0 g)
      _ = ∑ v ∈ T.toFinite.toFinset, ∑ g, (g.1 v : ℝ) * y g := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ ≤ ∑ v ∈ T.toFinite.toFinset, (a v : ℝ) := Finset.sum_le_sum fun v _ ↦ hyle v
  have hcast : ((t : ℕ) : ℝ) ≤ ((∑ v ∈ T.toFinite.toFinset, a v : ℕ) : ℝ) := by
    simpa only [Nat.cast_sum] using hle_real
  exact mem_coordVarIdeal_pow_iff.mpr (Nat.cast_le.mp hcast)

private lemma coeff_filter_sum {R : Type*} [CommSemiring R] (p : MvPolynomial V R)
    (P : (V →₀ ℕ) → Prop) [DecidablePred P] (x : V →₀ ℕ) :
    (∑ m ∈ p.support with P m, monomial m (p.coeff m)).coeff x =
      if P x then p.coeff x else 0 := by
  classical
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hx : x ∈ p.support ∧ P x
  · rw [Finset.sum_eq_single x (fun m _ hm ↦ ite_eq_right hm)
      (fun h ↦ False.elim (h (Finset.mem_filter.mpr hx)))]
    simp [hx.2]
  · rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right fun h ↦ hx
      (by subst h; exact Finset.mem_filter.mp hm)]
    by_cases hPx : P x
    · rw [ite_eq_left hPx, not_and] at *
      exact (notMem_support_iff.mp fun hs ↦ hx hs hPx).symm
    · simp [hPx]

private lemma symbolicPow_coordVarIdeal_eq_pow [CommRing k] [IsDomain k] [Finite V]
    (T : Set V) (t : ℕ) :
    have : (coordVarIdeal k T).IsPrime := isPrime_coordVarIdeal k T
    (coordVarIdeal k T).symbolicPow t = coordVarIdeal k T ^ t := by
  classical
  have : (coordVarIdeal k T).IsPrime := isPrime_coordVarIdeal k T
  refine le_antisymm ?_ (Ideal.pow_le_symbolicPow _ t)
  intro f hf; obtain ⟨s, hs, hsf⟩ := Ideal.mem_symbolicPow_iff.mp hf; by_contra hf_not
  let degT : (V →₀ ℕ) → ℕ := fun m ↦ ∑ v ∈ T.toFinite.toFinset, m v
  have hdeg_add : ∀ a b : V →₀ ℕ, degT (a + b) = degT a + degT b := fun a b ↦ by
    simp [degT, Finset.sum_add_distrib]
  have hmem_iff : ∀ p : MvPolynomial V k, p ∈ coordVarIdeal k T ^ t ↔ ∀ m ∈ p.support, t ≤ degT m :=
    fun p ↦ by rw [((isMonomialIdeal_coordVarIdeal k T).pow t).mem_iff]
               exact forall₂_congr fun m _ ↦ mem_coordVarIdeal_pow_iff
  obtain ⟨α₀, hα₀⟩ : ∃ α ∈ s.support, degT α = 0 := by
    by_contra! hall; apply hs; rw [(isMonomialIdeal_coordVarIdeal k T).mem_iff]
    intro m hm; rw [← pow_one (coordVarIdeal k T), mem_coordVarIdeal_pow_iff]
    exact Nat.one_le_iff_ne_zero.mpr (hall m hm)
  obtain ⟨β, hβ_supp, hβ_lt⟩ : ∃ β ∈ f.support, degT β < t := by
    by_contra! hall; exact hf_not ((hmem_iff f).mpr hall)
  obtain ⟨dmin, hdmin_mem, hdmin_le⟩ := Finset.exists_min_image f.support degT ⟨β, hβ_supp⟩
  have hd_lt : degT dmin < t := (hdmin_le β hβ_supp).trans_lt hβ_lt
  let s₀ : MvPolynomial V k := ∑ α ∈ s.support with degT α = 0, monomial α (s.coeff α)
  let f₀ : MvPolynomial V k := ∑ γ ∈ f.support with degT γ = degT dmin, monomial γ (f.coeff γ)
  have hs₀ : s₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun q : MvPolynomial V k ↦ q.coeff α₀) h0
    rw [coeff_filter_sum, ite_eq_left hα₀.2, AddMonoidAlgebra.coeff_zero] at this
    exact mem_support_iff.mp hα₀.1 this
  have hf₀ : f₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun q : MvPolynomial V k ↦ q.coeff dmin) h0
    rw [coeff_filter_sum, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at this
    exact mem_support_iff.mp hdmin_mem this
  obtain ⟨m, hm_supp⟩ :=
    Finset.nonempty_of_ne_empty (support_eq_empty.not.mpr (mul_ne_zero hs₀ hf₀))
  have hm_ne := mem_support_iff.mp hm_supp
  have hm_deg : degT m = degT dmin := by
    rw [coeff_mul] at hm_ne
    obtain ⟨pq, hpq_mem, hpq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_ne
    have hs1 : s₀.coeff pq.1 ≠ 0 := left_ne_zero_of_mul hpq_ne
    have hf1 : f₀.coeff pq.2 ≠ 0 := right_ne_zero_of_mul hpq_ne
    rw [coeff_filter_sum] at hs1 hf1
    have h1 : degT pq.1 = 0 := by by_contra h; exact hs1 (ite_eq_right h)
    have h2 : degT pq.2 = degT dmin := by by_contra h; exact hf1 (ite_eq_right h)
    rw [← Finset.mem_antidiagonal.mp hpq_mem, hdeg_add, h1, zero_add, h2]
  have hcoeff_eq : (s * f).coeff m = (s₀ * f₀).coeff m := by
    rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_deg : degT pq.1 + degT pq.2 = degT dmin := by
      rw [← hdeg_add, Finset.mem_antidiagonal.mp hpq, hm_deg]
    change s.coeff pq.1 * f.coeff pq.2 = s₀.coeff pq.1 * f₀.coeff pq.2
    rw [coeff_filter_sum, coeff_filter_sum]
    by_cases h12 : degT pq.1 = 0 ∧ degT pq.2 = degT dmin
    · simp [h12.1, h12.2]
    · have hq : pq.2 ∉ f.support := fun hm ↦ h12 (by have := hdmin_le pq.2 hm; omega)
      rw [notMem_support_iff.mp hq, mul_zero]; symm
      rcases not_and_or.mp h12 with h | h <;> simp [h]
  exact absurd ((hmem_iff (s * f)).mp hsf m (mem_support_iff.mpr (hcoeff_eq ▸ hm_ne))) (by omega)

private lemma symbolicPow_eq_pow_of_eq_coordVarIdeal [CommRing k] [IsDomain k] [Finite V]
    {P : Ideal (MvPolynomial V k)} (hP : P.IsPrime) {T : Set V} (hPT : P = coordVarIdeal k T)
    (t : ℕ) : P.symbolicPow t = P ^ t := by subst hPT; exact symbolicPow_coordVarIdeal_eq_pow T t

private lemma mem_minimalPrimes_subset_associatedPrimes [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} (hP : P ∈ I.minimalPrimes) :
    P ∈ associatedPrimes (MvPolynomial V k) (MvPolynomial V k ⧸ I) := by
  obtain ⟨t, ht⟩ := Ideal.exists_isMinimalPrimaryDecomposition I
  rw [← Ideal.ideal_associatedPrimes_eq_quotient,
    ← Ideal.image_radical_eq_associatedPrimes_ideal ht]
  exact Ideal.IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical ht hP

private lemma minimalPrimes_pow_eq {R : Type*} [CommSemiring R] {I : Ideal R}
    {t : ℕ} (ht : 1 ≤ t) : (I ^ t).minimalPrimes = I.minimalPrimes := by
  ext P; simp only [Ideal.minimalPrimes, Set.mem_ofPred_eq]
  have hiff : ∀ Q : Ideal R, Q.IsPrime → (I ^ t ≤ Q ↔ I ≤ Q) := fun Q hQ ↦
    ⟨fun h x hx ↦ hQ.mem_of_pow_mem t (h (Ideal.pow_mem_pow hx t)),
      fun h ↦ (Ideal.pow_right_mono h t).trans (Ideal.pow_le_self (by omega))⟩
  exact ⟨fun ⟨⟨hP, h⟩, m⟩ ↦ ⟨⟨hP, (hiff P hP).mp h⟩, fun Q hQ ↦ m ⟨hQ.1, (hiff Q hQ.1).mpr hQ.2⟩⟩,
    fun ⟨⟨hP, h⟩, m⟩ ↦ ⟨⟨hP, (hiff P hP).mpr h⟩, fun Q hQ ↦ m ⟨hQ.1, (hiff Q hQ.1).mp hQ.2⟩⟩⟩

private lemma exists_witness_outside_of_mem_minimalPrimes [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} (hI : IsSquarefreeMonomialIdeal I)
    (hP : P ∈ I.minimalPrimes) {v : V} (hv : (X v : MvPolynomial V k) ∈ P) :
    ∃ τ : Finset V, (τ : Set V) ⊆ {u : V | (X u : MvPolynomial V k) ∉ P} ∧
      X v * squarefreeMonomial k τ ∈ I := by
  classical
  let T : Set V := {u : V | (X u : MvPolynomial V k) ∈ P}
  have hP_eq := hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
    (mem_minimalPrimes_subset_associatedPrimes hP)
  have hnot_le : ¬ I ≤ coordVarIdeal k (T \ {v}) := fun hIQ' ↦
    ((X_mem_coordVarIdeal_iff').mp ((hP.2 ⟨isPrime_coordVarIdeal k (T \ {v}), hIQ'⟩
      (hP_eq ▸ coordVarIdeal_mono k Set.sdiff_subset)) hv)).2 rfl
  obtain ⟨s, hs⟩ := isSquarefreeMonomialIdeal_iff.mp hI; rw [hs, Ideal.span_le] at hnot_le
  obtain ⟨_, ⟨σ, hσs, rfl⟩, hpQ'⟩ := Set.not_subset.mp hnot_le
  have hσ_mem_I : squarefreeMonomial k σ ∈ I := hs ▸ Ideal.subset_span ⟨σ, hσs, rfl⟩
  have hσ_sub : ∀ u ∈ σ, u ∉ T \ {v} := fun u hu hudiff ↦ by
    obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset k (Finset.singleton_subset_iff.mpr hu)
    exact hpQ' (hq ▸ squarefreeMonomial_singleton k u ▸
      (coordVarIdeal k (T \ {v})).mul_mem_right q (X_mem_coordVarIdeal_iff'.mpr hudiff))
  have hvσ : v ∈ σ := by
    by_contra hv_not; have hmemP := hP.le hσ_mem_I
    rw [hP_eq, squarefreeMonomial_eq_monomial, mem_coordVarIdeal_iff] at hmemP
    obtain ⟨i, hiT, hne⟩ := hmemP (∑ j ∈ σ, Finsupp.single j 1)
      (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
    have hiσ : i ∈ σ := by
      by_contra hi_not; apply hne; rw [finsupp_sum_apply']
      exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (fun hij ↦ hi_not (hij ▸ hj))
    exact hσ_sub i hiσ ⟨hiT, fun huv ↦ hv_not (huv ▸ hiσ)⟩
  refine ⟨σ.erase v, fun u hu huP ↦ hσ_sub u (Finset.mem_of_mem_erase hu)
    ⟨huP, Finset.ne_of_mem_erase hu⟩, ?_⟩
  have hmul : X v * squarefreeMonomial k (σ.erase v) = squarefreeMonomial k σ := by
    conv_rhs =>
      rw [← Finset.insert_erase hvσ, squarefreeMonomial_insert k (Finset.notMem_erase v σ)]
  exact hmul ▸ hσ_mem_I

private lemma deg_lt_of_colon_monomial_eq_of_mem_minimalPrimes [Field k] [Finite V]
    {I P J : Ideal (MvPolynomial V k)} (hI : IsSquarefreeMonomialIdeal I)
    (hP : P ∈ I.minimalPrimes) {t : ℕ} (hIJ : I ^ t ≤ J) {α : V →₀ ℕ}
    (hcol : J.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P) :
    ∑ v ∈ ({v : V | (X v : MvPolynomial V k) ∈ P}).toFinite.toFinset, α v < t := by
  classical
  let T : Set V := {v : V | (X v : MvPolynomial V k) ∈ P}
  have hP_eq := hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
    (mem_minimalPrimes_subset_associatedPrimes hP)
  have hex_step : ∀ (m : ℕ) (β : V →₀ ℕ), m ≤ ∑ v ∈ T.toFinite.toFinset, β v →
      ∃ δ : V →₀ ℕ, monomial δ (1 : k) ∉ P ∧ monomial (δ + β) (1 : k) ∈ I ^ m := by
    intro m; induction m with
    | zero =>
      intro β _; refine ⟨0, ?_, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
      rw [← one_def]; exact hP.isPrime.one_notMem
    | succ m ih =>
      intro β hβ; have hpos : 0 < ∑ v ∈ T.toFinite.toFinset, β v := by omega
      obtain ⟨v₀, hv₀, hv₀nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      have hβ_eq : β = Finsupp.single v₀ 1 + (β - Finsupp.single v₀ 1) := by
        ext v; by_cases hvv : v = v₀
        · subst hvv
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]; omega
        · simp [hvv]
      have hsum := sum_sub_single_add_one T.toFinite.toFinset β hv₀ hv₀nz
      obtain ⟨δ₁, hδ₁_notP, hδ₁_mem⟩ := ih (β - Finsupp.single v₀ 1) (by omega)
      obtain ⟨τ, hτ_sub, hτ_mem⟩ := exists_witness_outside_of_mem_minimalPrimes hI hP
        (T.toFinite.mem_toFinset.mp hv₀)
      have hτ_notP : squarefreeMonomial k τ ∉ P := by
        intro hmem; rw [hP_eq, squarefreeMonomial_eq_monomial, mem_coordVarIdeal_iff] at hmem
        obtain ⟨i, hiT, hne⟩ := hmem (∑ u ∈ τ, Finsupp.single u 1)
          (by rw [support_monomial, ite_eq_right one_ne_zero]; simp)
        have hiτ : i ∈ τ := by
          by_contra hi_not; apply hne; rw [finsupp_sum_apply']
          exact Finset.sum_eq_zero fun u hu ↦ Finsupp.single_eq_of_ne (fun hiu ↦ hi_not (hiu ▸ hu))
        exact hτ_sub hiτ hiT
      refine ⟨δ₁ + ∑ u ∈ τ, Finsupp.single u 1, ?_, ?_⟩
      · rw [← one_mul (1 : k), ← monomial_mul_monomial, ← squarefreeMonomial_eq_monomial]
        exact hP.isPrime.mul_notMem hδ₁_notP hτ_notP
      · have hexp : (δ₁ + ∑ u ∈ τ, Finsupp.single u 1) + β =
            (Finsupp.single v₀ 1 + ∑ u ∈ τ, Finsupp.single u 1) +
              (δ₁ + (β - Finsupp.single v₀ 1)) := by
          conv_lhs => rw [hβ_eq]
          ac_rfl
        rw [hexp, ← one_mul (1 : k), ← monomial_mul_monomial, pow_succ']
        exact Ideal.mul_mem_mul
          (by simpa [X, squarefreeMonomial_eq_monomial, monomial_mul_monomial] using hτ_mem)
          hδ₁_mem
  by_contra! hge; obtain ⟨δ, hδ_notP, hδ_mem⟩ := hex_step t α hge
  apply hδ_notP
  rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul]
  exact hIJ hδ_mem

private lemma integralClosureIdeal_pow_colon_monomial_eq_of_colon_eq [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} (hI : IsSquarefreeMonomialIdeal I)
    (hP : P ∈ I.minimalPrimes) {t : ℕ} {α : V →₀ ℕ}
    (hcol : (I ^ t).colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P) :
    (I ^ t).integralClosureIdeal.colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P := by
  classical
  have hP_eq := hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
    (mem_minimalPrimes_subset_associatedPrimes hP)
  have hdeg := deg_lt_of_colon_monomial_eq_of_mem_minimalPrimes hI hP le_rfl hcol
  have hle_sym : (I ^ t).integralClosureIdeal ≤ I.minimalSymbolicPow t := le_iInf fun Q ↦ by
    have hQ_eq := hI.isMonomialIdeal.eq_coordVarIdeal_of_isAssociatedPrime
      (mem_minimalPrimes_subset_associatedPrimes Q.2)
    calc (I ^ t).integralClosureIdeal
        ≤ (Q.1 ^ t).integralClosureIdeal :=
          Ideal.integralClosureIdeal_mono (Ideal.pow_right_mono Q.2.le t)
      _ = Q.1 ^ t := by
        conv_lhs => rw [hQ_eq, integralClosureIdeal_coordVarIdeal_pow, ← hQ_eq]
      _ = Q.1.symbolicPow t := (symbolicPow_eq_pow_of_eq_coordVarIdeal Q.2.isPrime hQ_eq t).symm
  have hsym_colon : (I.minimalSymbolicPow t).colon
      ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P := by
    refine le_antisymm (fun r hr ↦ ?_)
      (hcol.symm.trans_le (Submodule.colon_mono (Ideal.pow_le_minimalSymbolicPow I t)
        Set.Subset.rfl))
    have : P.IsPrime := hP.isPrime; rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr
    have hrP : r * monomial α (1 : k) ∈ P ^ t := by
      rw [← symbolicPow_eq_pow_of_eq_coordVarIdeal hP.isPrime hP_eq t]
      exact iInf_le (fun Q : I.minimalPrimes ↦ Q.1.symbolicPow t) ⟨P, hP⟩ hr
    by_contra hrP'
    have hPMon : IsMonomialIdeal P := hI.isMonomialIdeal.isMonomialIdeal_of_isAssociatedPrime
      (mem_minimalPrimes_subset_associatedPrimes hP)
    have hnot : ¬ ∀ β ∈ r.support, monomial β (1 : k) ∈ P := fun h ↦ hrP' (hPMon.mem_iff.mpr h)
    push Not at hnot; obtain ⟨β, hβ_supp, hβ_notP⟩ := hnot
    have hβ_col : monomial β (1 : k) ∈
        (P ^ t).colon ({monomial α (1 : k)} : Set (MvPolynomial V k)) :=
      ((hPMon.pow t).isMonomialIdeal_colon_singleton_monomial α).mem_iff.mp
        (Submodule.mem_colon_singleton.mpr hrP) β hβ_supp
    rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_mul_monomial, one_mul, hP_eq,
      mem_coordVarIdeal_pow_iff] at hβ_col
    have hβ0 : ∀ v ∈ ({v : V | (X v : MvPolynomial V k) ∈ P}).toFinite.toFinset, β v = 0 := by
      intro v hv; by_contra hnz; apply hβ_notP; rw [hP_eq, mem_coordVarIdeal_iff]
      intro m hm; rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
      subst hm; exact ⟨v, (Set.Finite.mem_toFinset _).mp hv, hnz⟩
    have hsum : ∑ v ∈ ({v : V | (X v : MvPolynomial V k) ∈ P}).toFinite.toFinset, (β + α) v =
        ∑ v ∈ ({v : V | (X v : MvPolynomial V k) ∈ P}).toFinite.toFinset, α v :=
      Finset.sum_congr rfl fun v hv ↦ by rw [Finsupp.add_apply, hβ0 v hv, zero_add]
    rw [hsum] at hβ_col; omega
  exact le_antisymm ((Submodule.colon_mono hle_sym Set.Subset.rfl).trans_eq hsym_colon)
    (hcol.symm.trans_le (Submodule.colon_mono (Ideal.le_integralClosureIdeal _) Set.Subset.rfl))

/-- For a squarefree monomial ideal `I`, every minimal prime `P ∈ I.minimalPrimes`, and every
`t ≥ 1`, `localVNumber (I ^ t).integralClosureIdeal P ≤ localVNumber (I ^ t) P`. -/
theorem lem_squarefree_minimal_prime_vNumber_le {V k : Type*} [Field k] [Finite V]
    {I P : Ideal (MvPolynomial V k)} (hI : IsSquarefreeMonomialIdeal I)
    (hP : P ∈ I.minimalPrimes) {t : ℕ} (ht : 1 ≤ t) :
    localVNumber (I ^ t).integralClosureIdeal P ≤ localVNumber (I ^ t) P := by
  have hP_pow : P ∈ (I ^ t).minimalPrimes := by rw [minimalPrimes_pow_eq ht]; exact hP
  obtain ⟨α, hdeg, hcol⟩ := exists_monomial_colon_eq_of_isAssociatedPrime_vNumber
    (hI.isMonomialIdeal.pow t) (mem_minimalPrimes_subset_associatedPrimes hP_pow)
  exact hdeg ▸ localVNumber_le_of_monomial
    (integralClosureIdeal_pow_colon_monomial_eq_of_colon_eq hI hP hcol)

end SquarefreeMinimalPrime

/-! ### 2. Bipartite Normality, `lem_int_t`, and Local Equality (`thm_local_v`) -/

section BipartiteAndLocalV

/-- Powers of the edge ideal of any finite bipartite simple graph are integrally closed
(`[SVV]`). -/
theorem integralClosureIdeal_pow_eq_of_isBipartite {V k : Type*} [CommRing k] [IsDomain k]
    [Finite V] {H : SimpleGraph V} (hH : H.IsBipartite) (t : ℕ) :
    (H.edgeIdeal k ^ t).integralClosureIdeal = H.edgeIdeal k ^ t := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ (Ideal.le_integralClosureIdeal _)
  have hL := (isMonomialIdeal_edgeIdeal (R := k) H).isMonomialIdeal_integralClosureIdeal_pow t
  rw [← hL.monomialUpperSet_subset_iff]
  intro a ha; rw [SetLike.mem_coe, mem_monomialUpperSet_iff] at ha ⊢; by_contra ha_not
  rw [mem_edgeIdeal_pow_iff_le_matchingNumber, not_le, matchingNumber_lt_iff] at ha_not
  obtain ⟨S, hScov, hScard⟩ :=
    (isBipartite_parallelGraph H a hH).exists_isVertexCover_card_lt_of_not_cliqueUnion_two ha_not
  let y : V → ℝ := fun v ↦ if ∀ i : Fin (a v), ⟨v, i⟩ ∈ S then 1 else 0
  have hy : y ∈ coveringPolyhedron H := by
    refine mem_coveringPolyhedron_iff.mpr
      ⟨fun v ↦ by dsimp only [y]; split_ifs <;> norm_num, fun u v huv ↦ ?_⟩
    by_contra! hlt
    have hyu : ∃ i : Fin (a u), ⟨u, i⟩ ∉ S := by
      by_contra! hall; have h1 : y u = 1 := ite_eq_left hall
      have h0 : 0 ≤ y v := by dsimp only [y]; split_ifs <;> norm_num
      linarith
    have hyv : ∃ j : Fin (a v), ⟨v, j⟩ ∉ S := by
      by_contra! hall; have h1 : y v = 1 := ite_eq_left hall
      have h0 : 0 ≤ y u := by dsimp only [y]; split_ifs <;> norm_num
      linarith
    obtain ⟨i, hi⟩ := hyu; obtain ⟨j, hj⟩ := hyv
    exact (hScov ((parallelGraph_adj H a ⟨u, i⟩ ⟨v, j⟩).mpr huv)).elim hi hj
  have hsum_le : ∑ᶠ v : V, (a v : ℝ) * y v ≤ (S.card : ℝ) := by
    rw [finsum_eq_sum_of_fintype]
    have hfib : ∀ v : V, a v * (if ∀ i : Fin (a v), ⟨v, i⟩ ∈ S then 1 else 0) ≤
        (S.filter fun p : Σ w : V, Fin (a w) ↦ p.1 = v).card := fun v ↦ by
      split_ifs with hall
      · rw [mul_one, ← Finset.card_fin (a v)]
        exact Finset.card_le_card_of_injOn (fun i : Fin (a v) ↦ (⟨v, i⟩ : Σ w : V, Fin (a w)))
          (fun i _ ↦ by simp [hall])
          (fun _ _ _ _ h ↦ Fin.ext (Fin.val_eq_of_eq (eq_of_heq (Sigma.ext_iff.mp h).2)))
      · simp
    have hnat : (∑ v : V, a v * (if ∀ i : Fin (a v), ⟨v, i⟩ ∈ S then 1 else 0)) ≤ S.card :=
      (Finset.sum_le_sum fun v _ ↦ hfib v).trans_eq (by
        rw [← Finset.card_biUnion (fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
          huv ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2))]
        congr 1; ext p; simp)
    have hcast : (∑ v : V, (a v : ℝ) * y v) =
        ((∑ v : V, a v * (if ∀ i : Fin (a v), ⟨v, i⟩ ∈ S then 1 else 0) : ℕ) : ℝ) := by
      push_cast; rfl
    exact hcast ▸ Nat.cast_le.mpr hnat
  have hlt : fracMatchingNum H a < (t : ℝ) :=
    (fracMatchingNum_le_sum_covering hy).trans_lt (hsum_le.trans_lt (Nat.cast_lt.mpr hScard))
  exact absurd (((lem_criterion_int H t a).mp ha).trans_lt hlt) (lt_irrefl _)

/-- If `C` is a vertex cover of `G` and `monomial a 1 ∈ (G.edgeIdeal k ^ t).integralClosureIdeal`
has `C`-degree `∑ v ∈ C, a v = t`, then `monomial a 1 ∈ G.edgeIdeal k ^ t`. -/
theorem lem_int_t {V k : Type*} [CommRing k] [IsDomain k] [Finite V]
    {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C) {t : ℕ} {a : V →₀ ℕ}
    (hdeg : ∑ v ∈ C.toFinite.toFinset, a v = t)
    (ha : monomial a (1 : k) ∈ (G.edgeIdeal k ^ t).integralClosureIdeal) :
    monomial a (1 : k) ∈ G.edgeIdeal k ^ t := by
  classical
  have _ : Fintype V := Fintype.ofFinite V; have _ : Fintype G.edgeSet := Fintype.ofFinite _
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ ((u ∈ C ∧ v ∉ C) ∨ (u ∉ C ∧ v ∈ C))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (h.2.imp And.symm And.symm).symm⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  have hHG : H ≤ G := fun _ _ h ↦ h.1
  have hH_bip : H.IsBipartite :=
    IsBipartiteWith.isBipartite (G := H) (s := C) (t := Cᶜ) ⟨disjoint_compl_right, fun _ _ h ↦ h.2⟩
  obtain ⟨z, hz, hz_sum⟩ := exists_isFracMatching_eq G a; rw [isFracMatching_iff] at hz
  let E₂ : Finset G.edgeSet := Finset.univ.filter fun e ↦ ∀ v ∈ (e : Sym2 V), v ∈ C
  let E₁ : Finset G.edgeSet := Finset.univ.filter fun e ↦ ¬ ∀ v ∈ (e : Sym2 V), v ∈ C
  have he_cnt : ∀ e : G.edgeSet,
      (∑ v ∈ C.toFinite.toFinset, if v ∈ (e : Sym2 V) then (1 : ℝ) else 0) =
        if ∀ v ∈ (e : Sym2 V), v ∈ C then 2 else 1 := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := G.ne_of_adj he
    have hiff : (∀ w ∈ s(u, v), w ∈ C) ↔ u ∈ C ∧ v ∈ C := by
      simp only [Sym2.mem_iff]; exact ⟨fun h ↦ ⟨h u (.inl rfl), h v (.inr rfl)⟩,
        fun ⟨hu, hv⟩ w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
    rw [if_congr hiff rfl rfl, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
    · have hEq : C.toFinite.toFinset.filter (· ∈ s(u, v)) = {u, v} := by
        ext w; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton, Sym2.mem_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.elim (· ▸ huC) (· ▸ hvC), h⟩⟩
      rw [hEq, Finset.card_pair huv, ite_eq_left ⟨huC, hvC⟩]; norm_num
    · have hEq : C.toFinite.toFinset.filter (· ∈ s(u, v)) = {u} := by
        ext w; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_singleton,
          Sym2.mem_iff]
        exact ⟨fun ⟨hw, h⟩ ↦ h.elim id fun h ↦ False.elim (hvC (h ▸ hw)), fun h ↦ ⟨h ▸ huC, .inl h⟩⟩
      rw [hEq, Finset.card_singleton, ite_eq_right (fun h ↦ hvC h.2)]; norm_num
    · have hEq : C.toFinite.toFinset.filter (· ∈ s(u, v)) = {v} := by
        ext w; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_singleton,
          Sym2.mem_iff]
        exact ⟨fun ⟨hw, h⟩ ↦ h.elim (fun h ↦ False.elim (huC (h ▸ hw))) id,
          fun h ↦ ⟨h ▸ hvC, .inr h⟩⟩
      rw [hEq, Finset.card_singleton, ite_eq_right (fun h ↦ huC h.1)]; norm_num
    · exact False.elim ((hC he).elim huC hvC)
  have hdouble : 2 * (∑ e ∈ E₂, z e) + ∑ e ∈ E₁, z e ≤ (t : ℝ) := by
    have hsum_v : ∑ v ∈ C.toFinite.toFinset,
        (∑ᶠ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, z e.1) ≤ (t : ℝ) :=
      (Finset.sum_le_sum fun v _ ↦ hz.2 v).trans_eq (by exact_mod_cast hdeg)
    have hrewrite : ∀ v : V, (∑ᶠ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, z e.1) =
        ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then z e else 0 := fun v ↦ by
      have _ : Fintype {e : G.edgeSet // v ∈ (e : Sym2 V)} := Fintype.ofFinite _
      rw [finsum_eq_sum_of_fintype]
      let eEq : {e : G.edgeSet // v ∈ (e : Sym2 V)} ≃
          {e : G.edgeSet // e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V))} :=
        Equiv.subtypeEquivRight fun _ ↦ by simp
      rw [Fintype.sum_equiv eEq (fun x ↦ z x.1) (fun x ↦ z x.1) fun _ ↦ rfl,
        ← Finset.sum_subtype _ (fun _ ↦ Iff.rfl) z, Finset.sum_filter]
    simp_rw [hrewrite] at hsum_v; rw [Finset.sum_comm] at hsum_v
    have hterm : ∀ e : G.edgeSet,
        (∑ v ∈ C.toFinite.toFinset, if v ∈ (e : Sym2 V) then z e else 0) =
          (if ∀ v ∈ (e : Sym2 V), v ∈ C then 2 else 1) * z e := fun e ↦ by
      rw [← he_cnt e, Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    simp_rw [hterm] at hsum_v
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G.edgeSet)
      (fun e ↦ ∀ v ∈ (e : Sym2 V), v ∈ C)] at hsum_v
    have h2 : ∑ e ∈ E₂, (if ∀ v ∈ (e : Sym2 V), v ∈ C then (2 : ℝ) else 1) * z e =
        2 * ∑ e ∈ E₂, z e := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e he ↦ by rw [ite_eq_left (Finset.mem_filter.mp he).2]
    have h1 : ∑ e ∈ E₁, (if ∀ v ∈ (e : Sym2 V), v ∈ C then (2 : ℝ) else 1) * z e =
        ∑ e ∈ E₁, z e :=
      Finset.sum_congr rfl fun e he ↦ by rw [ite_eq_right (Finset.mem_filter.mp he).2, one_mul]
    change (∑ e ∈ E₂, _) + (∑ e ∈ E₁, _) ≤ _ at hsum_v; rwa [h2, h1] at hsum_v
  have htot : (t : ℝ) ≤ (∑ e ∈ E₂, z e) + ∑ e ∈ E₁, z e := by
    rw [Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G.edgeSet) _,
      ← finsum_eq_sum_of_fintype, hz_sum]
    exact (lem_criterion_int G t a).mp ha
  have hE₂_nonneg : 0 ≤ ∑ e ∈ E₂, z e := Finset.sum_nonneg fun e _ ↦ hz.1 e
  have hE₁_ge : (t : ℝ) ≤ ∑ e ∈ E₁, z e := by linarith
  let zH : H.edgeSet → ℝ := fun e ↦ z ⟨e.1, edgeSet_mono hHG e.2⟩
  have hzH : IsFracMatching H a zH := by
    refine (isFracMatching_iff H a zH).mpr ⟨fun e ↦ hz.1 _, fun v ↦ ?_⟩
    let φ : {e : H.edgeSet // v ∈ (e : Sym2 V)} → {e : G.edgeSet // v ∈ (e : Sym2 V)} :=
      fun e ↦ ⟨⟨e.1.1, edgeSet_mono hHG e.1.2⟩, e.2⟩
    have hφ_inj : Function.Injective φ := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x ↦ (x.1 : Sym2 V)) h))
    have _ : Fintype {e : H.edgeSet // v ∈ (e : Sym2 V)} := Fintype.ofFinite _
    have _ : Fintype {e : G.edgeSet // v ∈ (e : Sym2 V)} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]
    calc (∑ e : {e : H.edgeSet // v ∈ (e : Sym2 V)}, zH e.1)
        ≤ ∑ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, z e.1 :=
          Finset.sum_le_sum_of_injOn φ (fun _ _ _ _ h ↦ hφ_inj h) (Finset.subset_univ _)
            (fun _ _ ↦ le_rfl) (fun e _ _ ↦ hz.1 e.1)
      _ = ∑ᶠ e : {e : G.edgeSet // v ∈ (e : Sym2 V)}, z e.1 := (finsum_eq_sum_of_fintype _).symm
      _ ≤ (a v : ℝ) := hz.2 v
  have hzH_sum : ∑ᶠ e : H.edgeSet, zH e = ∑ e ∈ E₁, z e := by
    have _ : Fintype H.edgeSet := Fintype.ofFinite _; rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_bij (fun e _ ↦ ⟨e.1, edgeSet_mono hHG e.2⟩) (fun ⟨e, he⟩ _ ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : G.edgeSet ↦ (x.1 : Sym2 V)) h))
      (fun ⟨e, he⟩ heE₁ ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun hall ↦ ?_⟩
      induction e using Sym2.ind with | _ u v =>
      rcases he with ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact hv (hall v (Sym2.mem_mk_right u v))
      · exact hu (hall u (Sym2.mem_mk_left u v))
    · have heH : e ∈ H.edgeSet := by
        induction e using Sym2.ind with | _ u v =>
        have hnot : ¬ (u ∈ C ∧ v ∈ C) := fun ⟨huC, hvC⟩ ↦
          (Finset.mem_filter.mp heE₁).2 fun w hw ↦
            (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ huC) (fun h ↦ h ▸ hvC)
        rcases hC he with huC | hvC
        · exact ⟨he, .inl ⟨huC, fun hvC ↦ hnot ⟨huC, hvC⟩⟩⟩
        · exact ⟨he, .inr ⟨fun huC ↦ hnot ⟨huC, hvC⟩, hvC⟩⟩
      exact ⟨⟨e, heH⟩, Finset.mem_univ _, rfl⟩
  have hH_mem : monomial a (1 : k) ∈ (H.edgeIdeal k ^ t).integralClosureIdeal :=
    (lem_criterion_int H t a).mpr
      ((hE₁_ge.trans_eq hzH_sum.symm).trans (le_fracMatchingNum_of_isFracMatching hzH))
  rw [integralClosureIdeal_pow_eq_of_isBipartite hH_bip t] at hH_mem
  exact Ideal.pow_right_mono (edgeIdeal_mono k hHG) t hH_mem

/-- For every simple graph `G`, `t ≥ 1`, and minimal prime `P ∈ (G.edgeIdeal k).minimalPrimes`,
monomial colons into `G.edgeIdeal k ^ t` and `(G.edgeIdeal k ^ t).integralClosureIdeal` coincide
at `P`, and
`localVNumber (G.edgeIdeal k ^ t).integralClosureIdeal P = localVNumber (G.edgeIdeal k ^ t) P`. -/
theorem thm_local_v {V k : Type*} [Field k] [Finite V] {G : SimpleGraph V}
    {P : Ideal (MvPolynomial V k)} (hP : P ∈ (G.edgeIdeal k).minimalPrimes)
    {t : ℕ} (ht : 1 ≤ t) :
    (∀ α : V →₀ ℕ, (G.edgeIdeal k ^ t).colon
        ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P ↔
      (G.edgeIdeal k ^ t).integralClosureIdeal.colon
        ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P) ∧
      localVNumber (G.edgeIdeal k ^ t).integralClosureIdeal P =
        localVNumber (G.edgeIdeal k ^ t) P := by
  classical
  have hI_sqf := isSquarefreeMonomialIdeal_edgeIdeal (R := k) G
  have hI_mon := hI_sqf.isMonomialIdeal
  have hP_eq := hI_mon.eq_coordVarIdeal_of_isAssociatedPrime
    (mem_minimalPrimes_subset_associatedPrimes hP)
  have hiff : ∀ α : V →₀ ℕ, (G.edgeIdeal k ^ t).colon
        ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P ↔
      (G.edgeIdeal k ^ t).integralClosureIdeal.colon
        ({monomial α (1 : k)} : Set (MvPolynomial V k)) = P := by
    intro α
    refine ⟨integralClosureIdeal_pow_colon_monomial_eq_of_colon_eq hI_sqf hP, fun hcol ↦ ?_⟩
    by_cases hGbot : G = ⊥
    · subst hGbot; rw [edgeIdeal_bot, Ideal.bot_pow (by omega), Ideal.integralClosureIdeal_bot,
        nilradical_eq_zero] at hcol
      rwa [edgeIdeal_bot, Ideal.bot_pow (by omega)]
    · let C : Set V := {v : V | (X v : MvPolynomial V k) ∈ P}
      have hC_cov := (edgeIdeal_le_iff_isVertexCover_of_isPrime hP.isPrime).mp hP.le
      have hC_ne : C.Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hPbot : P = ⊥ := by
          rw [hP_eq, show {v : V | X v ∈ P} = ∅ from hemp, coordVarIdeal_empty]
        exact hGbot ((edgeIdeal_eq_bot_iff k).mp (le_bot_iff.mp (hPbot ▸ hP.le)))
      have hJ_le_Pt : (G.edgeIdeal k ^ t).integralClosureIdeal ≤ P ^ t := by
        have hmono := Ideal.integralClosureIdeal_mono (Ideal.pow_right_mono hP.le t)
        have hclosed : (P ^ t).integralClosureIdeal = P ^ t := by
          conv_lhs => rw [hP_eq, integralClosureIdeal_coordVarIdeal_pow, ← hP_eq]
        exact hmono.trans_eq hclosed
      have hsum_single : ∀ v ∈ C, ∑ w ∈ C.toFinite.toFinset, (Finsupp.single v (1 : ℕ) + α) w =
          1 + ∑ w ∈ C.toFinite.toFinset, α w := fun v hv ↦ by
        simp_rw [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
        rw [Finset.sum_ite_eq, ite_eq_left (C.toFinite.mem_toFinset.mpr hv)]
      have hdeg_ge : t - 1 ≤ ∑ v ∈ C.toFinite.toFinset, α v := by
        obtain ⟨v₀, hv₀⟩ := hC_ne
        have hv₀_col : X v₀ ∈ (G.edgeIdeal k ^ t).integralClosureIdeal.colon
            ({monomial α (1 : k)} : Set (MvPolynomial V k)) := by
          rw [hcol, hP_eq, coordVarIdeal_def]; exact Ideal.subset_span ⟨v₀, hv₀, rfl⟩
        rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul]
          at hv₀_col
        have hPt := hJ_le_Pt hv₀_col
        rw [hP_eq, mem_coordVarIdeal_pow_iff, hsum_single v₀ hv₀] at hPt; omega
      have hdeg_lt := deg_lt_of_colon_monomial_eq_of_mem_minimalPrimes hI_sqf hP
        (Ideal.le_integralClosureIdeal _) hcol
      have hdeg_eq : ∑ v ∈ C.toFinite.toFinset, α v = t - 1 := by omega
      refine le_antisymm
        ((Submodule.colon_mono (Ideal.le_integralClosureIdeal _) Set.Subset.rfl).trans_eq hcol) ?_
      rw [hP_eq, coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨v, hvC, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
        one_mul]
      have hvP : (X v : MvPolynomial V k) ∈ P := hvC
      rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul]
        at hvP
      exact lem_int_t hC_cov (by rw [hsum_single v hvC]; omega) hvP
  refine ⟨hiff, le_antisymm (lem_squarefree_minimal_prime_vNumber_le hI_sqf hP ht) ?_⟩
  have hP_pow : P ∈ (G.edgeIdeal k ^ t).minimalPrimes := by rw [minimalPrimes_pow_eq ht]; exact hP
  obtain ⟨α₀, -, hα₀⟩ := exists_monomial_colon_eq_of_isAssociatedPrime_vNumber
    (hI_mon.pow t) (mem_minimalPrimes_subset_associatedPrimes hP_pow)
  have hP_int_ass : P ∈ associatedPrimes (MvPolynomial V k)
      (MvPolynomial V k ⧸ (G.edgeIdeal k ^ t).integralClosureIdeal) := by
    rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
      Submodule.isAssociatedPrime_iff]
    exact ⟨hP.isPrime, monomial α₀ 1, ((hiff α₀).mp hα₀).symm⟩
  obtain ⟨α₁, hdeg₁, hcol₁⟩ := exists_monomial_colon_eq_of_isAssociatedPrime_vNumber
    (hI_mon.isMonomialIdeal_integralClosureIdeal_pow t) hP_int_ass
  exact hdeg₁ ▸ localVNumber_le_of_monomial ((hiff α₁).mpr hcol₁)

end BipartiteAndLocalV

end Papers.arxiv_2610_31901

end
