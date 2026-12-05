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

public import PaperLib.Combinatorics.Graph.RegularMatrix
public import Papers.arxiv_2609_37112.ChessboardComplex

import Mathlib.Tactic

/-!
# Ordinary Powers of Square Chessboard Facet Ideals

This module characterizes degree-`m * t` monomials in ordinary powers
`chessboardFacetIdeal k m m ^ t` via König's regular matrix decomposition and establishes the
initial-degree lower bound `lowbound_chessboardFacetIdeal_pow` and the exact `v`-number formula
`vNumber (chessboardFacetIdeal k m m ^ t) = m * t` for `2 ≤ m` and `m - 1 ≤ t`, over any field `k`
under standard Lean axioms.

## Main declarations

- `monomial_mem_chessboardFacetIdeal_pow_iff`: monomial membership criterion in
  `chessboardFacetIdeal k m n ^ t` via sums of `t` rook-graph indicator functions.
- `monomial_mem_chessboardFacetIdeal_square_pow_iff`: König characterization of degree-`m * t`
  monomials in `chessboardFacetIdeal k m m ^ t` via row and column exponent sums equal to `t`.
- `lowbound_chessboardFacetIdeal_pow`: initial-degree lower bound
  `m * t - 1 ≤ vNumber (chessboardFacetIdeal k m n ^ t)` for `m ≤ n`.
- `vNumber_chessboardFacetIdeal_square_pow`: exact formula
  `vNumber (chessboardFacetIdeal k m m ^ t) = m * t` for `2 ≤ m` and `m - 1 ≤ t`.

## Source correspondence

Formalizes Lemma `\ref{F^t}`, Theorem `\ref{n=m}`, and the
`m = n ≥ 2` case of Introduction Theorem 6 of `arXiv:2609.37112v1`
(`vnumberchessboard.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37112

open MvPolynomial

/-! ### 2. Monomial membership in powers of `chessboardFacetIdeal` -/

section Membership

private lemma finsupp_finset_sum_apply {α ι R : Type*} [AddCommMonoid R]
    (s : Finset ι) (f : ι → α →₀ R) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finsupp.add_apply, ih, Finset.sum_insert hi]

/-- Product of `t` rook-graph monomials gives a monomial whose exponent `Finsupp` is the sum of
their rook-graph indicators. -/
private lemma prod_rookGraph_monomials (R : Type*) [CommSemiring R] {m n t : ℕ}
    (q : Fin t → Fin m ↪ Fin n) :
    (∏ r : Fin t, ∏ i : Fin m, (X (i, q r i) : MvPolynomial (Fin m × Fin n) R)) =
      monomial (∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q r i) 1) (1 : R) := by
  have hsingle (q' : Fin m ↪ Fin n) :
      (∏ i : Fin m, (X (i, q' i) : MvPolynomial (Fin m × Fin n) R)) =
        monomial (∑ i : Fin m, Finsupp.single (i, q' i) 1) (1 : R) := by
    rw [← squarefreeMonomial_rookGraph R q', squarefreeMonomial_def, rookGraph_def]
    rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ (Prod.ext_iff.mp h).1)]
    have hX (f : Fin m → Fin m × Fin n) (s : Finset (Fin m)) :
        (∏ i ∈ s, (X (f i) : MvPolynomial (Fin m × Fin n) R)) =
          monomial (∑ i ∈ s, Finsupp.single (f i) 1) (1 : R) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
    exact hX (fun i ↦ (i, q' i)) Finset.univ
  simp_rw [hsingle]
  have hmon (s : Finset (Fin t)) (g : Fin t → (Fin m × Fin n) →₀ ℕ) :
      (∏ r ∈ s, monomial (g r) (1 : R)) = monomial (∑ r ∈ s, g r) (1 : R) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]
  exact hmon Finset.univ (fun r ↦ ∑ i : Fin m, Finsupp.single (i, q r i) 1)

/-- `monomial s (1 : k)` belongs to `chessboardFacetIdeal k m n ^ t` iff `s` dominates a sum of
`t` rook-graph indicator functions. -/
theorem monomial_mem_chessboardFacetIdeal_pow_iff {k : Type*} [Field k] {m n t : ℕ}
    (hmn : m ≤ n) (s : (Fin m × Fin n) →₀ ℕ) :
    monomial s (1 : k) ∈ chessboardFacetIdeal k m n ^ t ↔
      ∃ q : Fin t → Fin m ↪ Fin n,
        (∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q r i) 1) ≤ s := by
  classical
  let G : Set (MvPolynomial (Fin m × Fin n) k) :=
    (fun q : Fin m ↪ Fin n ↦ ∏ i : Fin m, (X (i, q i) : MvPolynomial (Fin m × Fin n) k)) ''
      Set.univ
  have hgen : chessboardFacetIdeal k m n ^ t =
      Ideal.span (Set.range fun q : Fin t → Fin m ↪ Fin n ↦
        monomial (∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q r i) 1) (1 : k)) := by
    rw [chessboardFacetIdeal_eq_span k hmn]
    change Ideal.span G ^ t = _
    refine le_antisymm ?_ ?_
    · induction t with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top]
        refine top_le_iff.mpr ?_
        rw [Ideal.eq_top_iff_one]
        refine Ideal.subset_span ⟨Fin.elim0, ?_⟩
        simp
      | succ t ih =>
        rw [pow_succ, Ideal.mul_le]
        intro x hx y hy
        have hx' : x ∈ Ideal.span (Set.range fun q : Fin t → Fin m ↪ Fin n ↦
            monomial (∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q r i) 1) (1 : k)) := ih hx
        refine Submodule.span_induction (fun p hp ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ by
            rw [add_mul]; exact Ideal.add_mem _ ha hb)
          (fun c a _ ha ↦ by
            rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c ha) hx'
        · refine Submodule.span_induction (fun g hg ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ by
              rw [mul_add]; exact Ideal.add_mem _ ha hb)
            (fun c a _ ha ↦ by
              rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c ha) hy
          obtain ⟨q₁, rfl⟩ := hp
          obtain ⟨q₂, _, rfl⟩ := hg
          let q' : Fin (t + 1) → Fin m ↪ Fin n := Fin.snoc q₁ q₂
          have hmul : monomial (∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q₁ r i) 1) (1 : k) *
              ∏ i : Fin m, (X (i, q₂ i) : MvPolynomial (Fin m × Fin n) k) =
              monomial (∑ r : Fin (t + 1), ∑ i : Fin m, Finsupp.single (i, q' r i) 1) (1 : k) := by
            rw [← prod_rookGraph_monomials k q₁, ← prod_rookGraph_monomials k q',
              Fin.prod_univ_castSucc]
            congr 1
            · refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
              simp [q']
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              simp [q']
          rw [hmul]
          exact Ideal.subset_span ⟨q', rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨q, rfl⟩
      change (monomial (∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q r i) 1) (1 : k)) ∈
        (Ideal.span G ^ t : Ideal (MvPolynomial (Fin m × Fin n) k))
      rw [← prod_rookGraph_monomials k q]
      have hmem (r : Fin t) :
          (∏ i : Fin m, (X (i, q r i) : MvPolynomial (Fin m × Fin n) k)) ∈ Ideal.span G :=
        Ideal.subset_span ⟨q r, Set.mem_univ _, rfl⟩
      have hprod : (∏ _r : Fin t, Ideal.span G) = Ideal.span G ^ t := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← hprod]
      exact Ideal.prod_mem_prod fun r _ ↦ hmem r
  rw [hgen]
  constructor
  · intro hs
    have hs' : monomial s (1 : k) ∈ Ideal.span
        ((fun e : (Fin m × Fin n) →₀ ℕ ↦ monomial e (1 : k)) ''
          Set.range fun q : Fin t → Fin m ↪ Fin n ↦
            ∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q r i) 1) := by
      have hset : Set.range (fun q : Fin t → Fin m ↪ Fin n ↦
          monomial (∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q r i) 1) (1 : k)) =
          (fun e : (Fin m × Fin n) →₀ ℕ ↦ monomial e (1 : k)) ''
            Set.range fun q : Fin t → Fin m ↪ Fin n ↦
              ∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q r i) 1 := by
        ext p; simp
      rwa [← hset]
    rw [MvPolynomial.mem_ideal_span_monomial_image] at hs'
    have hs_supp : s ∈ (monomial s (1 : k)).support := by simp
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hs' s hs_supp
    exact ⟨q, hq⟩
  · rintro ⟨q, hqs⟩
    obtain ⟨d, hd⟩ := exists_add_of_le hqs
    have hmul : monomial s (1 : k) = monomial d (1 : k) *
        monomial (∑ r : Fin t, ∑ i : Fin m, Finsupp.single (i, q r i) 1) (1 : k) := by
      rw [monomial_mul_monomial, one_mul, add_comm, ← hd]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q, rfl⟩)

/-- A degree-`m * t` monomial `monomial s (1 : k)` lies in `chessboardFacetIdeal k m m ^ t`
if and only if every row sum and every column sum of `s` equals `t`. -/
theorem monomial_mem_chessboardFacetIdeal_square_pow_iff {k : Type*} [Field k] {m t : ℕ}
    {s : (Fin m × Fin m) →₀ ℕ} (hs_deg : s.sum (fun _ e ↦ e) = m * t) :
    monomial s (1 : k) ∈ chessboardFacetIdeal k m m ^ t ↔
      (∀ c : Fin m, ∑ r : Fin m, s (r, c) = t) ∧ (∀ r : Fin m, ∑ c : Fin m, s (r, c) = t) := by
  classical
  have htot : ∑ r : Fin m, ∑ c : Fin m, s (r, c) = m * t := by
    rw [← coordVarDeg_univ s, coordVarDeg_eq_sum_fintype, Fintype.sum_prod_type] at hs_deg
    simpa using hs_deg
  constructor
  · intro hs
    obtain ⟨q, hqs⟩ := (monomial_mem_chessboardFacetIdeal_pow_iff (le_rfl : m ≤ m) s).mp hs
    let a : (Fin m × Fin m) →₀ ℕ := ∑ u : Fin t, ∑ i : Fin m, Finsupp.single (i, q u i) 1
    have ha_sum : a.sum (fun _ e ↦ e) = m * t := by
      have ha_univ : a.sum (fun _ e ↦ e) = coordVarDeg Set.univ a := (coordVarDeg_univ a).symm
      rw [ha_univ]
      dsimp only [a]
      have hcoord_sum (s₀ : Finset (Fin t)) (g : Fin t → (Fin m × Fin m) →₀ ℕ) :
          coordVarDeg Set.univ (∑ u ∈ s₀, g u) = ∑ u ∈ s₀, coordVarDeg Set.univ (g u) := by
        induction s₀ using Finset.induction_on with
        | empty => simp
        | insert x s₀ hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, coordVarDeg_add, ih]
      have hcoord_inner (u : Fin t) (s₀ : Finset (Fin m)) :
          coordVarDeg Set.univ (∑ i ∈ s₀, Finsupp.single (i, q u i) 1) = s₀.card := by
        induction s₀ using Finset.induction_on with
        | empty => simp
        | insert x s₀ hx ih =>
          rw [Finset.sum_insert hx, coordVarDeg_add, coordVarDeg_single_of_mem (Set.mem_univ _),
            ih, Finset.card_insert_of_notMem hx]
          omega
      rw [hcoord_sum]
      simp [hcoord_inner, mul_comm]
    have ha_tot : ∑ r : Fin m, ∑ c : Fin m, a (r, c) = m * t := by
      rw [← coordVarDeg_univ a, coordVarDeg_eq_sum_fintype, Fintype.sum_prod_type] at ha_sum
      simpa using ha_sum
    have ha_eq_s : a = s := by
      have hle : ∀ x : Fin m × Fin m, a x ≤ s x := hqs
      have hsum_eq : ∑ x : Fin m × Fin m, a x = ∑ x : Fin m × Fin m, s x := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ha_tot, htot]
      ext ⟨r, c⟩
      exact (Finset.sum_eq_sum_iff_of_le fun x _ ↦ hle x).mp hsum_eq (r, c) (Finset.mem_univ _)
    have ha_val (r c : Fin m) : a (r, c) = ∑ u : Fin t, if q u r = c then 1 else 0 := by
      dsimp only [a]
      rw [finsupp_finset_sum_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [finsupp_finset_sum_apply]
      rw [Finset.sum_eq_single r
        (fun i _ hir ↦ Finsupp.single_eq_of_ne fun h ↦ hir (congrArg Prod.fst h).symm)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
      by_cases hrc : q u r = c
      · have heq : (r, q u r) = (r, c) := Prod.ext rfl hrc
        rw [ite_eq_left hrc, heq, Finsupp.single_eq_same]
      · rw [ite_eq_right hrc, Finsupp.single_eq_of_ne fun h ↦ hrc (congrArg Prod.snd h).symm]
    rw [← ha_eq_s]
    constructor
    · intro c
      have hsum_eq :
          ∑ r : Fin m, a (r, c) = ∑ u : Fin t, ∑ r : Fin m, if q u r = c then 1 else 0 := by
        simp_rw [ha_val]
        exact Finset.sum_comm
      rw [hsum_eq]
      have heach : ∀ u : Fin t, (∑ r : Fin m, if q u r = c then 1 else 0) = 1 := fun u ↦ by
        have hbij : Function.Bijective (q u) :=
          (Fintype.bijective_iff_injective_and_card (q u)).mpr ⟨(q u).injective, rfl⟩
        obtain ⟨r₀, hr₀⟩ := hbij.surjective c
        rw [Finset.sum_eq_single r₀]
        · rw [ite_eq_left hr₀]
        · intro r _ hrr₀
          exact ite_eq_right fun h ↦ hrr₀ ((q u).injective (h.trans hr₀.symm))
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
      simp [heach]
    · intro r
      have hsum_eq :
          ∑ c : Fin m, a (r, c) = ∑ u : Fin t, ∑ c : Fin m, if q u r = c then 1 else 0 := by
        simp_rw [ha_val]
        exact Finset.sum_comm
      rw [hsum_eq]
      simp
  · rintro ⟨hcol, hrow⟩
    let A : Matrix (Fin m) (Fin m) ℕ := Matrix.of fun r c ↦ s (r, c)
    obtain ⟨σ, hA_eq⟩ := Matrix.exists_eq_sum_permMatrix_of_sum_eq A t
      (fun r ↦ by simpa [A] using hrow r) (fun c ↦ by simpa [A] using hcol c)
    refine (monomial_mem_chessboardFacetIdeal_pow_iff (le_rfl : m ≤ m) s).mpr ?_
    refine ⟨fun u ↦ (σ u).toEmbedding, fun ⟨r, c⟩ ↦ ?_⟩
    have hentry := congrArg (fun M : Matrix (Fin m) (Fin m) ℕ ↦ M r c) hA_eq
    rw [Matrix.sum_permMatrix_apply_nat] at hentry
    have hval : (∑ u : Fin t, ∑ i : Fin m, Finsupp.single (i, (σ u).toEmbedding i) 1) (r, c) =
        ∑ u : Fin t, if σ u r = c then 1 else 0 := by
      rw [finsupp_finset_sum_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [finsupp_finset_sum_apply]
      rw [Finset.sum_eq_single r
        (fun i _ hir ↦ Finsupp.single_eq_of_ne fun h ↦ hir (congrArg Prod.fst h).symm)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
      by_cases hrc : σ u r = c
      · have heq : (r, (σ u).toEmbedding r) = (r, c) := Prod.ext rfl hrc
        rw [ite_eq_left hrc, heq, Finsupp.single_eq_same]
      · rw [ite_eq_right hrc, Finsupp.single_eq_of_ne fun h ↦ hrc (congrArg Prod.snd h).symm]
    have hcard : Finset.card (Finset.univ.filter fun u : Fin t ↦ σ u r = c) =
        ∑ u : Fin t, if σ u r = c then 1 else 0 := by
      rw [Finset.card_filter]
    have hentry' : s (r, c) = Finset.card (Finset.univ.filter fun u : Fin t ↦ σ u r = c) := by
      simpa [A] using hentry
    rw [hval, ← hcard, ← hentry']

end Membership

/-! ### 3. Ordinary powers of `chessboardFacetIdeal` -/

section OrdinaryPowers

/-- Initial-degree lower bound `m * t - 1 ≤ vNumber (chessboardFacetIdeal k m n ^ t)` for
`m ≤ n`. -/
lemma lowbound_chessboardFacetIdeal_pow {k : Type*} [Field k] {m n t : ℕ}
    (hmn : m ≤ n) :
    m * t - 1 ≤ vNumber (chessboardFacetIdeal k m n ^ t) := by
  have hmon : IsMonomialIdeal (chessboardFacetIdeal k m n ^ t) :=
    (isMonomialIdeal_chessboardFacetIdeal k m n).pow t
  have hα := hmon.alphaDeg_sub_one_le_vNumber
  rwa [alphaDeg_chessboardFacetIdeal_pow hmn t] at hα

private lemma exists_vNumber_witness_pow {k : Type*} [Field k] {m n t : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (ht : 1 ≤ t) :
    ∃ P ∈ (chessboardFacetIdeal k m n ^ t).associatedPrimes,
      ∃ s : (Fin m × Fin n) →₀ ℕ,
        s.sum (fun _ e ↦ e) = vNumber (chessboardFacetIdeal k m n ^ t) ∧
          (chessboardFacetIdeal k m n ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) = P := by
  have hmon : IsMonomialIdeal (chessboardFacetIdeal k m n ^ t) :=
    (isMonomialIdeal_chessboardFacetIdeal k m n).pow t
  have hne_top : chessboardFacetIdeal k m n ^ t ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin m × Fin n) k) ∈ chessboardFacetIdeal k m n :=
      Ideal.pow_le_self (by omega) (htop ▸ Submodule.mem_top)
    have hα : alphaDeg (chessboardFacetIdeal k m n ^ 1) ≤ 0 :=
      Nat.sInf_le ⟨1, by simpa using h1, one_ne_zero, isHomogeneous_one (Fin m × Fin n) k⟩
    rw [alphaDeg_chessboardFacetIdeal_pow hmn 1, mul_one] at hα
    omega
  have : Nontrivial (MvPolynomial (Fin m × Fin n) k ⧸ (chessboardFacetIdeal k m n ^ t)) :=
    Ideal.Quotient.nontrivial_iff.mpr hne_top
  have : IsNoetherianRing (MvPolynomial (Fin m × Fin n) k) := MvPolynomial.isNoetherianRing
  have hS : ({d : ℕ | ∃ P ∈ (chessboardFacetIdeal k m n ^ t).associatedPrimes,
      ∃ s : (Fin m × Fin n) →₀ ℕ, s.sum (fun _ e ↦ e) = d ∧
        (chessboardFacetIdeal k m n ^ t).colon
          ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) = P}).Nonempty := by
    obtain ⟨P, hP⟩ := associatedPrimes.nonempty (MvPolynomial (Fin m × Fin n) k)
      (MvPolynomial (Fin m × Fin n) k ⧸ (chessboardFacetIdeal k m n ^ t))
    rw [← Ideal.ideal_associatedPrimes_eq_quotient] at hP
    obtain ⟨s, _, hcol⟩ := exists_monomial_colon_eq_of_mem_associatedPrimes hmon hP
    exact ⟨s.sum (fun _ e ↦ e), P, hP, s, rfl, hcol⟩
  have hmem := Nat.sInf_mem hS
  have hv : vNumber (chessboardFacetIdeal k m n ^ t) =
      sInf {d : ℕ | ∃ P ∈ (chessboardFacetIdeal k m n ^ t).associatedPrimes,
        ∃ s : (Fin m × Fin n) →₀ ℕ, s.sum (fun _ e ↦ e) = d ∧
          (chessboardFacetIdeal k m n ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) = P} :=
    vNumber_eq_sInf_monomial hmon
  change vNumber (chessboardFacetIdeal k m n ^ t) ∈
      {d : ℕ | ∃ P ∈ (chessboardFacetIdeal k m n ^ t).associatedPrimes,
        ∃ s : (Fin m × Fin n) →₀ ℕ, s.sum (fun _ e ↦ e) = d ∧
          (chessboardFacetIdeal k m n ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin n) k)) = P}
  rwa [hv]

/-- Exact `v`-number of ordinary powers of `chessboardFacetIdeal k m m` (`2 ≤ m` and `m - 1 ≤ t`):
`vNumber (chessboardFacetIdeal k m m ^ t) = m * t`. -/
theorem vNumber_chessboardFacetIdeal_square_pow {k : Type*} [Field k] {m t : ℕ}
    (hm : 2 ≤ m) (ht : m - 1 ≤ t) :
    vNumber (chessboardFacetIdeal k m m ^ t) = m * t := by
  classical
  rcases eq_or_lt_of_le (by omega : 1 ≤ t) with rfl | ht2
  · have hm2 : m = 2 := by omega
    subst hm2
    have hlb : 2 ≤ vNumber (chessboardFacetIdeal k 2 2 ^ 1) := by
      have h1 : 1 ≤ vNumber (chessboardFacetIdeal k 2 2 ^ 1) := by
        simpa using lowbound_chessboardFacetIdeal_pow (k := k) (m := 2) (n := 2) (t := 1) le_rfl
      by_contra hlt
      have hveq : vNumber (chessboardFacetIdeal k 2 2 ^ 1) = 1 := by omega
      obtain ⟨P, hP, s, hs_deg, hcol⟩ :=
        exists_vNumber_witness_pow (k := k) (by decide : 1 ≤ 2) le_rfl le_rfl
      rw [hveq] at hs_deg
      have hs_nz : s ≠ 0 := by
        intro h0; subst h0
        simp at hs_deg
      obtain ⟨⟨a, b⟩, hab⟩ := Finsupp.ne_iff.mp hs_nz
      have hsum_eq : s (a, b) = 1 := by
        have hab_pos : 1 ≤ s (a, b) := Nat.one_le_iff_ne_zero.mpr hab
        have hle : s (a, b) ≤ 1 := by
          rw [← hs_deg]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hab)
        omega
      have hs_eq : s = Finsupp.single (a, b) 1 := by
        have hsupp : s.support = {(a, b)} := by
          ext x
          by_cases hxa : x = (a, b)
          · subst hxa
            exact ⟨fun _ ↦ Finset.mem_singleton_self _, fun _ ↦ Finsupp.mem_support_iff.mpr hab⟩
          · simp only [Finsupp.mem_support_iff, Finset.mem_singleton, hxa, iff_false, not_not]
            by_contra hmem_x
            have hx_pos : 1 ≤ s x := Nat.one_le_iff_ne_zero.mpr hmem_x
            have hle : s (a, b) + s x ≤ 1 := by
              rw [← hs_deg]
              exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hab)
                (Finsupp.mem_support_iff.mpr hmem_x) (Ne.symm hxa)
            omega
        ext x
        by_cases hxa : x = (a, b)
        · subst hxa; simp [hsum_eq]
        · have hx : x ∉ s.support := by simp [hsupp, hxa]
          have hs0 : s x = 0 := Finsupp.notMem_support_iff.mp hx
          have hsg : (Finsupp.single (a, b) 1 : (Fin 2 × Fin 2) →₀ ℕ) x = 0 :=
            Finsupp.single_eq_of_ne hxa
          exact hs0.trans hsg.symm
      have hP_ass : P ∈ (chessboardFacetIdeal k 2 2).associatedPrimes := by rwa [pow_one] at hP
      obtain ⟨U, V, hUV_card, hUV_eq⟩ :=
        (mem_associatedPrimes_chessboardFacetIdeal_iff (le_rfl : 2 ≤ 2)).mp hP_ass
      have hP_mem_iff (x : Fin 2 × Fin 2) : (X x : MvPolynomial (Fin 2 × Fin 2) k) ∈ P ↔
          x ∈ (U ×ˢ V : Finset (Fin 2 × Fin 2)) := by
        rw [hUV_eq, mem_coordVarIdeal_iff]
        constructor
        · intro hmem
          obtain ⟨i, hi, hix⟩ := hmem (Finsupp.single x 1) (by simp [X])
          have : i = x := by
            by_contra hne
            have := Finsupp.single_eq_of_ne hne (a := x) (b := (1 : ℕ))
            exact hix (by simpa using this)
          exact Finset.mem_coe.mp (this ▸ hi)
        · intro hx m hm
          rw [X, support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
          subst hm
          exact ⟨x, Finset.mem_coe.mpr hx, by simp⟩
      let a' : Fin 2 := ⟨1 - a.val, by omega⟩
      let b' : Fin 2 := ⟨1 - b.val, by omega⟩
      have ha_ne : a ≠ a' := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [a'] at hv; omega
      have hb_ne : b ≠ b' := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp [b'] at hv; omega
      have ha'b'_mem : (X (a', b') : MvPolynomial (Fin 2 × Fin 2) k) ∈ P := by
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, hs_eq, X, monomial_mul_monomial,
          one_mul, pow_one]
        let q : Fin 2 ↪ Fin 2 := ⟨fun i ↦ if i = a then b else b', by
          intro i j hij
          dsimp only at hij
          by_cases hi : i = a <;> by_cases hj : j = a
          · exact hi.trans hj.symm
          · rw [ite_eq_left hi, ite_eq_right hj] at hij; exact False.elim (hb_ne hij)
          · rw [ite_eq_right hi, ite_eq_left hj] at hij; exact False.elim (hb_ne hij.symm)
          · have hi' : i = a' := by
              have h1 := i.isLt; have h2 := a.isLt
              exact Fin.ext (by have : i.val ≠ a.val := fun hv ↦ hi (Fin.ext hv); dsimp [a']; omega)
            have hj' : j = a' := by
              have h1 := j.isLt; have h2 := a.isLt
              exact Fin.ext (by have : j.val ≠ a.val := fun hv ↦ hj (Fin.ext hv); dsimp [a']; omega)
            exact hi'.trans hj'.symm⟩
        rw [chessboardFacetIdeal_eq_span k (le_rfl : 2 ≤ 2)]
        have hmem : (∏ i : Fin 2, (X (i, q i) : MvPolynomial (Fin 2 × Fin 2) k)) ∈
            Ideal.span ((fun q : Fin 2 ↪ Fin 2 ↦
              ∏ i : Fin 2, (X (i, q i) : MvPolynomial (Fin 2 × Fin 2) k)) '' Set.univ) :=
          Ideal.subset_span ⟨q, Set.mem_univ _, rfl⟩
        have hprod : (∏ i : Fin 2, (X (i, q i) : MvPolynomial (Fin 2 × Fin 2) k)) =
            monomial (Finsupp.single (a', b') 1 + Finsupp.single (a, b) 1) 1 := by
          have ha_not : a' ≠ a := ha_ne.symm
          have huniv : (Finset.univ : Finset (Fin 2)) = {a', a} := by
            ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            have h1 := i.isLt; have h2 := a.isLt; dsimp [a']
            by_cases hi : i.val = a.val
            · right; exact Fin.ext hi
            · left; exact Fin.ext (by omega)
          rw [huniv, Finset.prod_pair ha_not, X, X, monomial_mul_monomial, one_mul]
          have hqa' : q a' = b' := by dsimp [q]; exact ite_eq_right ha_not
          have hqa : q a = b := by dsimp [q]; exact ite_eq_left rfl
          rw [hqa', hqa]
        rwa [← hprod]
      have ha'b'_in : (a', b') ∈ (U ×ˢ V : Finset (Fin 2 × Fin 2)) :=
        (hP_mem_iff (a', b')).mp ha'b'_mem
      obtain ⟨ha'U, hb'V⟩ := Finset.mem_product.mp ha'b'_in
      have hUle : U.card ≤ 2 := (Finset.card_le_univ U).trans_eq (Fintype.card_fin 2)
      have hVle : V.card ≤ 2 := (Finset.card_le_univ V).trans_eq (Fintype.card_fin 2)
      have hUV_cases : U.card = 2 ∨ V.card = 2 := by omega
      rcases hUV_cases with hU2 | hV2
      · have hU_eq : U = Finset.univ := Finset.eq_univ_of_card U (by simp [hU2])
        have haU : a ∈ U := hU_eq ▸ Finset.mem_univ a
        have hab'_mem : (X (a, b') : MvPolynomial (Fin 2 × Fin 2) k) ∈ P :=
          (hP_mem_iff (a, b')).mpr (Finset.mem_product.mpr ⟨haU, hb'V⟩)
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, hs_eq, X, monomial_mul_monomial,
          one_mul, pow_one] at hab'_mem
        have hab'_mem' : monomial (Finsupp.single (a, b') 1 + Finsupp.single (a, b) 1) (1 : k) ∈
            chessboardFacetIdeal k 2 2 ^ 1 := by simpa using hab'_mem
        obtain ⟨q, hq⟩ :=
          (monomial_mem_chessboardFacetIdeal_pow_iff (le_rfl : 2 ≤ 2) _).mp hab'_mem'
        have hsum_row : ∑ j : Fin 2, (Finsupp.single (a, b') 1 + Finsupp.single (a, b) 1 :
            (Fin 2 × Fin 2) →₀ ℕ) (a', j) = 0 := by
          simp [ha_ne]
        have hsum_q : 1 ≤ ∑ j : Fin 2, (∑ u : Fin 1, ∑ i : Fin 2,
            Finsupp.single (i, q u i) 1) (a', j) := by
          have hle1 : 1 ≤ (∑ u : Fin 1, ∑ i : Fin 2, Finsupp.single (i, q u i) 1) (a', q 0 a') := by
            rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
              finsupp_finset_sum_apply]
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a'))
            rw [Finsupp.single_eq_same]
          exact hle1.trans (Finset.single_le_sum
            (f := fun j : Fin 2 ↦ (∑ u : Fin 1, ∑ i : Fin 2, Finsupp.single (i, q u i) 1) (a', j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (q 0 a')))
        have hle_sum : ∑ j : Fin 2, (∑ u : Fin 1, ∑ i : Fin 2,
            Finsupp.single (i, q u i) 1) (a', j) ≤
            ∑ j : Fin 2, (Finsupp.single (a, b') 1 + Finsupp.single (a, b) 1 :
              (Fin 2 × Fin 2) →₀ ℕ) (a', j) :=
          Finset.sum_le_sum fun j _ ↦ hq (a', j)
        omega
      · have hV_eq : V = Finset.univ := Finset.eq_univ_of_card V (by simp [hV2])
        have hbV : b ∈ V := hV_eq ▸ Finset.mem_univ b
        have ha'b_mem : (X (a', b) : MvPolynomial (Fin 2 × Fin 2) k) ∈ P :=
          (hP_mem_iff (a', b)).mpr (Finset.mem_product.mpr ⟨ha'U, hbV⟩)
        rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul, hs_eq, X, monomial_mul_monomial,
          one_mul, pow_one] at ha'b_mem
        have ha'b_mem' : monomial (Finsupp.single (a', b) 1 + Finsupp.single (a, b) 1) (1 : k) ∈
            chessboardFacetIdeal k 2 2 ^ 1 := by simpa using ha'b_mem
        obtain ⟨q, hq⟩ :=
          (monomial_mem_chessboardFacetIdeal_pow_iff (le_rfl : 2 ≤ 2) _).mp ha'b_mem'
        have hsum_col : ∑ i : Fin 2, (Finsupp.single (a', b) 1 + Finsupp.single (a, b) 1 :
            (Fin 2 × Fin 2) →₀ ℕ) (i, b') = 0 := by
          simp [hb_ne.symm]
        have hsum_q : 1 ≤ ∑ i : Fin 2, (∑ u : Fin 1, ∑ j : Fin 2,
            Finsupp.single (j, q u j) 1) (i, b') := by
          have hbij : Function.Bijective (q 0) :=
            (Fintype.bijective_iff_injective_and_card (q 0)).mpr ⟨(q 0).injective, rfl⟩
          obtain ⟨i₀, hi₀⟩ := hbij.surjective b'
          have hle1 : 1 ≤ (∑ u : Fin 1, ∑ j : Fin 2, Finsupp.single (j, q u j) 1) (i₀, b') := by
            rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
              finsupp_finset_sum_apply]
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
            rw [hi₀, Finsupp.single_eq_same]
          exact hle1.trans (Finset.single_le_sum
            (f := fun i : Fin 2 ↦ (∑ u : Fin 1, ∑ j : Fin 2, Finsupp.single (j, q u j) 1) (i, b'))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
        have hle_sum : ∑ i : Fin 2, (∑ u : Fin 1, ∑ j : Fin 2,
            Finsupp.single (j, q u j) 1) (i, b') ≤
            ∑ i : Fin 2, (Finsupp.single (a', b) 1 + Finsupp.single (a, b) 1 :
              (Fin 2 × Fin 2) →₀ ℕ) (i, b') :=
          Finset.sum_le_sum fun i _ ↦ hq (i, b')
        omega
    refine le_antisymm ?_ hlb
    let r₀ : Fin 2 := ⟨0, by decide⟩
    let r₁ : Fin 2 := ⟨1, by decide⟩
    let c₀ : Fin 2 := ⟨0, by decide⟩
    let c₁ : Fin 2 := ⟨1, by decide⟩
    let P₀ : Ideal (MvPolynomial (Fin 2 × Fin 2) k) :=
      coordVarIdeal k ((({r₀} : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)) :
        Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2))
    have hP₀_ass : P₀ ∈ (chessboardFacetIdeal k 2 2).associatedPrimes :=
      (mem_associatedPrimes_chessboardFacetIdeal_iff (le_rfl : 2 ≤ 2)).mpr
        ⟨{r₀}, Finset.univ, by decide, rfl⟩
    let s : (Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (r₁, c₀) 1 + Finsupp.single (r₁, c₁) 1
    have hs_deg : s.sum (fun _ e ↦ e) = 2 := by
      rw [← coordVarDeg_univ s]
      dsimp only [s]
      rw [coordVarDeg_add, coordVarDeg_single_of_mem (Set.mem_univ _),
        coordVarDeg_single_of_mem (Set.mem_univ _)]
    have hdeg_P₀ : coordVarDeg ((({r₀} : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)) :
        Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)) s = 0 := by
      rw [coordVarDeg_eq_zero_iff]
      rintro ⟨a, b⟩ hab
      obtain ⟨ha, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab)
      rw [Finset.mem_singleton] at ha
      subst ha
      dsimp only [s]
      have hne1 : (r₁, c₀) ≠ (r₀, b) := fun h ↦ by
        have hv := congrArg Fin.val (congrArg Prod.fst h); simp [r₀, r₁] at hv
      have hne2 : (r₁, c₁) ≠ (r₀, b) := fun h ↦ by
        have hv := congrArg Fin.val (congrArg Prod.fst h); simp [r₀, r₁] at hv
      change (Finsupp.single (r₁, c₀) 1 : (Fin 2 × Fin 2) →₀ ℕ) (r₀, b) +
        (Finsupp.single (r₁, c₁) 1 : (Fin 2 × Fin 2) →₀ ℕ) (r₀, b) = 0
      rw [Finsupp.single_eq_of_ne hne1.symm, Finsupp.single_eq_of_ne hne2.symm, add_zero]
    have hP₀_le : P₀ ≤ (chessboardFacetIdeal k 2 2 ^ 1).colon
        ({monomial s (1 : k)} : Set (MvPolynomial (Fin 2 × Fin 2) k)) := by
      dsimp only [P₀]
      rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨⟨a, b⟩, hab, rfl⟩
      obtain ⟨ha, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab)
      rw [Finset.mem_singleton] at ha
      subst ha
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
        one_mul, pow_one]
      have hb_cases : b = c₀ ∨ b = c₁ := by fin_cases b <;> [left; right] <;> rfl
      rcases hb_cases with rfl | rfl
      · let q : Fin 2 ↪ Fin 2 := ⟨![c₀, c₁], by decide⟩
        have hmem : ∏ i : Fin 2, (X (i, q i) : MvPolynomial (Fin 2 × Fin 2) k) ∈
            chessboardFacetIdeal k 2 2 := by
          rw [chessboardFacetIdeal_eq_span k (le_rfl : 2 ≤ 2)]
          exact Ideal.subset_span ⟨q, Set.mem_univ _, rfl⟩
        have heq : monomial (Finsupp.single (r₀, c₀) 1 + s) (1 : k) =
            monomial (Finsupp.single (r₁, c₀) 1) 1 *
              ∏ i : Fin 2, (X (i, q i) : MvPolynomial (Fin 2 × Fin 2) k) := by
          rw [Fin.prod_univ_two, X, X, monomial_mul_monomial, monomial_mul_monomial,
            one_mul, one_mul]
          refine congrArg (fun e ↦ monomial e (1 : k)) ?_
          dsimp [s, q, r₀, r₁, c₀, c₁]
          abel
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
      · let q : Fin 2 ↪ Fin 2 := ⟨![c₁, c₀], by decide⟩
        have hmem : ∏ i : Fin 2, (X (i, q i) : MvPolynomial (Fin 2 × Fin 2) k) ∈
            chessboardFacetIdeal k 2 2 := by
          rw [chessboardFacetIdeal_eq_span k (le_rfl : 2 ≤ 2)]
          exact Ideal.subset_span ⟨q, Set.mem_univ _, rfl⟩
        have heq : monomial (Finsupp.single (r₀, c₁) 1 + s) (1 : k) =
            monomial (Finsupp.single (r₁, c₁) 1) 1 *
              ∏ i : Fin 2, (X (i, q i) : MvPolynomial (Fin 2 × Fin 2) k) := by
          rw [Fin.prod_univ_two, X, X, monomial_mul_monomial, monomial_mul_monomial,
            one_mul, one_mul]
          refine congrArg (fun e ↦ monomial e (1 : k)) ?_
          dsimp [s, q, r₀, r₁, c₀, c₁]
          abel
        rw [heq]
        exact Ideal.mul_mem_left _ _ hmem
    have hcol_eq : (chessboardFacetIdeal k 2 2 ^ 1).colon
        ({monomial s (1 : k)} : Set (MvPolynomial (Fin 2 × Fin 2) k)) = P₀ := by
      have hJ : IsSquarefreeMonomialIdeal (chessboardFacetIdeal k 2 2) :=
        isSquarefreeMonomialIdeal_chessboardFacetIdeal k 2 2
      have hJmon : IsMonomialIdeal (chessboardFacetIdeal k 2 2 ^ 1) :=
        (isMonomialIdeal_chessboardFacetIdeal k 2 2).pow 1
      exact hJ.colon_monomial_eq_of_le_minimalSymbolicPow le_rfl hJmon
        (Ideal.pow_le_minimalSymbolicPow _ 1) hP₀_ass rfl hdeg_P₀ hP₀_le
    have hP₀_pow : P₀ ∈ (chessboardFacetIdeal k 2 2 ^ 1).associatedPrimes :=
      (((isMonomialIdeal_chessboardFacetIdeal k 2 2).pow
        1).mem_associatedPrimes_iff_exists_monomial_colon _).mpr ⟨s, hcol_eq⟩
    exact (vNumber_le_of_isHomogeneous_colon_eq hP₀_pow
      (isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum]))
      hcol_eq).trans_eq hs_deg
  · have hge : m * t ≤ vNumber (chessboardFacetIdeal k m m ^ t) := by
      have hlb : m * t - 1 ≤ vNumber (chessboardFacetIdeal k m m ^ t) :=
        lowbound_chessboardFacetIdeal_pow (le_rfl : m ≤ m)
      have hmt_pos : 1 ≤ m * t := by nlinarith
      by_contra hlt
      have hveq : vNumber (chessboardFacetIdeal k m m ^ t) = m * t - 1 := by omega
      obtain ⟨P, hP, s, hs_deg, hcol⟩ :=
        exists_vNumber_witness_pow (k := k) (by omega : 1 ≤ m) le_rfl (by omega : 1 ≤ t)
      have hs_deg' : s.sum (fun _ e ↦ e) = m * t - 1 := hs_deg.trans hveq
      have hP_prime : P.IsPrime := hP.1
      have hP_eq : P = coordVarIdeal k (coordVarSet P) :=
        ((isMonomialIdeal_chessboardFacetIdeal k m m).pow t).eq_coordVarIdeal_of_isAssociatedPrime
          (by rw [← Ideal.ideal_associatedPrimes_eq_quotient]; exact hP)
      have hP_ne_bot : P ≠ ⊥ := by
        intro hbot
        obtain ⟨_, x, hx⟩ := hP
        have hmem_pow : chessboardFacetIdeal k m m ^ t ≤ P := fun y hy ↦ by
          rw [hx, Ideal.mem_radical_iff]
          exact ⟨1, by
            rw [pow_one, Submodule.mem_colon_singleton, smul_eq_mul]
            exact Ideal.mul_mem_right _ _ hy⟩
        rw [hbot] at hmem_pow
        have hne_pow : chessboardFacetIdeal k m m ^ t ≠ ⊥ := by
          intro hp
          have hmem : squarefreeMonomial k (rookGraph (rookEmbedding (le_rfl : m ≤ m))) ∈
              chessboardFacetIdeal k m m := by
            rw [chessboardFacetIdeal_def]
            exact squarefreeMonomial_mem_facetIdeal k
              ((isFacet_coe_chessboardComplex_iff le_rfl).mpr ⟨rookEmbedding le_rfl, rfl⟩)
          have hpow := Ideal.pow_mem_pow hmem t
          rw [hp, Ideal.mem_bot] at hpow
          exact (pow_ne_zero t (by
            intro hz
            have hs := congrArg MvPolynomial.support hz
            rw [support_squarefreeMonomial, support_zero] at hs
            have hne_emp : (rookGraph (rookEmbedding (le_rfl : m ≤ m))).Nonempty :=
              ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), mem_rookGraph_iff.mpr rfl⟩
            exact hne_emp.ne_empty (Finset.coe_injective (by simp at hs)))) hpow
        exact hne_pow (le_bot_iff.mp hmem_pow)
      have hP_nonempty : (coordVarSet P).Nonempty := by
        by_contra hE
        rw [Set.not_nonempty_iff_eq_empty.mp hE, coordVarIdeal_empty] at hP_eq
        exact hP_ne_bot hP_eq
      have hvar_sum (a b : Fin m) (hab : X (a, b) ∈ P) :
          1 + ∑ i : Fin m, s (i, b) = t ∧ (∀ c : Fin m, c ≠ b → ∑ i : Fin m, s (i, c) = t) ∧
          1 + ∑ j : Fin m, s (a, j) = t ∧ (∀ r : Fin m, r ≠ a → ∑ j : Fin m, s (r, j) = t) := by
        have hmem_col : X (a, b) ∈ (chessboardFacetIdeal k m m ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin m) k)) := by
          rw [hcol]; exact hab
        rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul]
          at hmem_col
        have hdeg_new : (Finsupp.single (a, b) 1 + s).sum (fun _ e ↦ e) = m * t := by
          rw [← coordVarDeg_univ (Finsupp.single (a, b) 1 + s), coordVarDeg_add,
            coordVarDeg_single_of_mem (Set.mem_univ _), coordVarDeg_univ, hs_deg']
          have hmt : 1 ≤ m * t := by nlinarith
          omega
        obtain ⟨hc, hr⟩ := (monomial_mem_chessboardFacetIdeal_square_pow_iff hdeg_new).mp hmem_col
        refine ⟨?_, fun c hcb ↦ ?_, ?_, fun r hra ↦ ?_⟩
        · have hcb' := hc b
          have hterm (i : Fin m) :
              (Finsupp.single (a, b) (1 : ℕ) + s) (i, b) =
                (if i = a then 1 else 0) + s (i, b) := by
            rw [Finsupp.add_apply, Finsupp.single_apply]
            congr 1
            by_cases hi : i = a
            · subst hi; simp
            · rw [ite_eq_right hi, ite_eq_right (fun h ↦ hi (congrArg Prod.fst h).symm)]
          simp_rw [hterm, Finset.sum_add_distrib] at hcb'
          simpa using hcb'
        · have hcc := hc c
          have hterm (i : Fin m) : (Finsupp.single (a, b) (1 : ℕ) + s) (i, c) = s (i, c) := by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun h ↦ hcb (congrArg Prod.snd h),
              zero_add]
          simp_rw [hterm] at hcc
          exact hcc
        · have hra' := hr a
          have hterm (j : Fin m) :
              (Finsupp.single (a, b) (1 : ℕ) + s) (a, j) =
                (if j = b then 1 else 0) + s (a, j) := by
            rw [Finsupp.add_apply, Finsupp.single_apply]
            congr 1
            by_cases hj : j = b
            · subst hj; simp
            · rw [ite_eq_right hj, ite_eq_right (fun h ↦ hj (congrArg Prod.snd h).symm)]
          simp_rw [hterm, Finset.sum_add_distrib] at hra'
          simpa using hra'
        · have hrr := hr r
          have hterm (j : Fin m) : (Finsupp.single (a, b) (1 : ℕ) + s) (r, j) = s (r, j) := by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne fun h ↦ hra (congrArg Prod.fst h),
              zero_add]
          simp_rw [hterm] at hrr
          exact hrr
      obtain ⟨⟨α, β⟩, hαβ⟩ := hP_nonempty
      have hαβ_P : (X (α, β) : MvPolynomial (Fin m × Fin m) k) ∈ P := by
        rw [hP_eq, ← mem_coordVarSet_iff, coordVarSet_coordVarIdeal]
        exact hαβ
      have huniq : ∀ a b : Fin m, X (a, b) ∈ P → (a, b) = (α, β) := by
        intro a b hab
        obtain ⟨hb1, hbc, ha1, har⟩ := hvar_sum a b hab
        obtain ⟨hβ1, hβc, hα1, hαr⟩ := hvar_sum α β hαβ_P
        have ha_eq : a = α := by
          by_contra hne
          have h1 := hαr a hne
          omega
        have hb_eq : b = β := by
          by_contra hne
          have h1 := hβc b hne
          omega
        exact Prod.ext ha_eq hb_eq
      obtain ⟨hβ1, hβc, hα1, hαr⟩ := hvar_sum α β hαβ_P
      have htot_s : ∑ i : Fin m, ∑ j : Fin m, s (i, j) = m * t - 1 := by
        rw [← coordVarDeg_univ s, coordVarDeg_eq_sum_fintype, Fintype.sum_prod_type] at hs_deg'
        simpa using hs_deg'
      have hcompl_pos : 1 ≤ ∑ i ∈ Finset.univ.erase α, ∑ j ∈ Finset.univ.erase β, s (i, j) := by
        have hsplit1 : ∑ i : Fin m, ∑ j : Fin m, s (i, j) =
            (∑ j : Fin m, s (α, j)) + ∑ i ∈ Finset.univ.erase α, ∑ j : Fin m, s (i, j) :=
          (Finset.add_sum_erase Finset.univ (fun i ↦ ∑ j : Fin m, s (i, j))
            (Finset.mem_univ α)).symm
        have hsplit2 : ∑ i ∈ Finset.univ.erase α, ∑ j : Fin m, s (i, j) =
            (∑ i ∈ Finset.univ.erase α, s (i, β)) +
              ∑ i ∈ Finset.univ.erase α, ∑ j ∈ Finset.univ.erase β, s (i, j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Finset.add_sum_erase Finset.univ (fun j ↦ s (i, j)) (Finset.mem_univ β)).symm
        have hcol_erase : ∑ i ∈ Finset.univ.erase α, s (i, β) = t - 1 - s (α, β) := by
          have hs := Finset.add_sum_erase Finset.univ (fun i ↦ s (i, β)) (Finset.mem_univ α)
          omega
        have hrow_α : ∑ j : Fin m, s (α, j) = t - 1 := by omega
        have hrow_other : ∑ i ∈ Finset.univ.erase α, ∑ j : Fin m, s (i, j) = (m - 1) * t := by
          rw [Finset.sum_congr rfl fun i hi ↦ hαr i (Finset.mem_erase.mp hi).1,
            Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        have hmt : 1 ≤ m * t := by nlinarith
        have hmt' : (t - 1) + (m - 1) * t = m * t - 1 := by
          have hm1 : m = (m - 1) + 1 := by omega
          calc
            (t - 1) + (m - 1) * t = t + (m - 1) * t - 1 := by omega
            _ = ((m - 1) + 1) * t - 1 := by ring_nf
            _ = m * t - 1 := by rw [← hm1]
        have hm1_t : t ≤ (m - 1) * t := Nat.le_mul_of_pos_left t (by omega)
        have hle_t : s (α, β) ≤ t - 1 := by
          have hle1 : s (α, β) ≤ ∑ i : Fin m, s (i, β) :=
            Finset.single_le_sum (f := fun i : Fin m ↦ s (i, β))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
          omega
        omega
      have hex_uv : ∃ u ∈ Finset.univ.erase α, ∃ v ∈ Finset.univ.erase β, 1 ≤ s (u, v) := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ i ∈ Finset.univ.erase α, ∑ j ∈ Finset.univ.erase β, s (i, j) = 0 :=
          Finset.sum_eq_zero fun i hi ↦
            Finset.sum_eq_zero fun j hj ↦ Nat.lt_one_iff.mp (hnone i hi j hj)
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := hex_uv
      have huα : u ≠ α := (Finset.mem_erase.mp hu).1
      have hvβ : v ≠ β := (Finset.mem_erase.mp hv).1
      have huv_le : Finsupp.single (u, v) 1 ≤ s := Finsupp.single_le_iff.mpr huv
      let s' : (Fin m × Fin m) →₀ ℕ :=
        Finsupp.single (α, v) 1 + Finsupp.single (u, β) 1 + (s - Finsupp.single (u, v) 1)
      have hs'_deg : s'.sum (fun _ e ↦ e) = m * t := by
        have hsub : (s - Finsupp.single (u, v) 1).sum (fun _ e ↦ e) = m * t - 2 := by
          rw [← coordVarDeg_univ, coordVarDeg_tsub Set.univ huv_le, coordVarDeg_univ, hs_deg',
            coordVarDeg_single_of_mem (Set.mem_univ _)]
          have hmt : 2 ≤ m * t := by nlinarith
          omega
        dsimp only [s']
        rw [← coordVarDeg_univ (Finsupp.single (α, v) 1 + Finsupp.single (u, β) 1 +
            (s - Finsupp.single (u, v) 1)),
          coordVarDeg_add, coordVarDeg_add, coordVarDeg_single_of_mem (Set.mem_univ _),
          coordVarDeg_single_of_mem (Set.mem_univ _), coordVarDeg_univ, hsub]
        have hmt : 2 ≤ m * t := by nlinarith
        omega
      have hs'_col : ∀ c : Fin m, ∑ r : Fin m, s' (r, c) = t := by
        intro c
        have hterm (r : Fin m) : s' (r, c) =
            (if r = α ∧ c = v then 1 else 0) + (if r = u ∧ c = β then 1 else 0) +
              (s (r, c) - if r = u ∧ c = v then 1 else 0) := by
          dsimp only [s']
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
            Finsupp.single_apply, Finsupp.single_apply]
          simp [Prod.ext_iff, eq_comm]
        have hsub_le (r : Fin m) :
            (if r = u ∧ c = v then 1 else 0) ≤ s (r, c) := by
          split_ifs with hrc
          · rcases hrc with ⟨rfl, rfl⟩; exact huv
          · exact Nat.zero_le _
        have hadd_sum : ∑ r : Fin m, ((if r = u ∧ c = v then 1 else 0) +
            (s (r, c) - if r = u ∧ c = v then 1 else 0)) = ∑ r : Fin m, s (r, c) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact Nat.add_sub_of_le (hsub_le r)
        rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hsum_rem : ∑ r : Fin m, (s (r, c) - if r = u ∧ c = v then 1 else 0) =
            (∑ r : Fin m, s (r, c)) - if c = v then 1 else 0 := by
          have hsum_ind : ∑ r : Fin m, (if r = u ∧ c = v then 1 else 0) =
              if c = v then 1 else 0 := by
            rw [Finset.sum_eq_single u (fun r _ hr ↦ ite_eq_right fun h ↦ hr h.1)
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
            simp
          rw [Finset.sum_add_distrib, hsum_ind] at hadd_sum
          omega
        have h1 : ∑ r : Fin m, (if r = α ∧ c = v then 1 else 0) = if c = v then 1 else 0 := by
          rw [Finset.sum_eq_single α (fun r _ hr ↦ ite_eq_right fun h ↦ hr h.1)
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        have h2 : ∑ r : Fin m, (if r = u ∧ c = β then 1 else 0) = if c = β then 1 else 0 := by
          rw [Finset.sum_eq_single u (fun r _ hr ↦ ite_eq_right fun h ↦ hr h.1)
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        rw [hsum_rem, h1, h2]
        by_cases hcβ : c = β
        · subst hcβ
          rw [ite_eq_right hvβ.symm, ite_eq_left rfl]
          omega
        · have hcol_c := hβc c hcβ
          by_cases hcv : c = v
          · rw [ite_eq_left hcv, ite_eq_right hcβ]; omega
          · rw [ite_eq_right hcv, ite_eq_right hcβ]; omega
      have hs'_row : ∀ r : Fin m, ∑ c : Fin m, s' (r, c) = t := by
        intro r
        have hterm (c : Fin m) : s' (r, c) =
            (if r = α ∧ c = v then 1 else 0) + (if r = u ∧ c = β then 1 else 0) +
              (s (r, c) - if r = u ∧ c = v then 1 else 0) := by
          dsimp only [s']
          rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
            Finsupp.single_apply, Finsupp.single_apply]
          simp [Prod.ext_iff, eq_comm]
        have hsub_le (c : Fin m) :
            (if r = u ∧ c = v then 1 else 0) ≤ s (r, c) := by
          split_ifs with hrc
          · rcases hrc with ⟨rfl, rfl⟩; exact huv
          · exact Nat.zero_le _
        have hadd_sum : ∑ c : Fin m, ((if r = u ∧ c = v then 1 else 0) +
            (s (r, c) - if r = u ∧ c = v then 1 else 0)) = ∑ c : Fin m, s (r, c) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          exact Nat.add_sub_of_le (hsub_le c)
        rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hsum_rem : ∑ c : Fin m, (s (r, c) - if r = u ∧ c = v then 1 else 0) =
            (∑ c : Fin m, s (r, c)) - if r = u then 1 else 0 := by
          have hsum_ind : ∑ c : Fin m, (if r = u ∧ c = v then 1 else 0) =
              if r = u then 1 else 0 := by
            rw [Finset.sum_eq_single v (fun c _ hc ↦ ite_eq_right fun h ↦ hc h.2)
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
            simp
          rw [Finset.sum_add_distrib, hsum_ind] at hadd_sum
          omega
        have h1 : ∑ c : Fin m, (if r = α ∧ c = v then 1 else 0) = if r = α then 1 else 0 := by
          rw [Finset.sum_eq_single v (fun c _ hc ↦ ite_eq_right fun h ↦ hc h.2)
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        have h2 : ∑ c : Fin m, (if r = u ∧ c = β then 1 else 0) = if r = u then 1 else 0 := by
          rw [Finset.sum_eq_single β (fun c _ hc ↦ ite_eq_right fun h ↦ hc h.2)
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        rw [hsum_rem, h1, h2]
        by_cases hrα : r = α
        · subst hrα
          rw [ite_eq_right huα.symm, ite_eq_left rfl]
          omega
        · have hrow_r := hαr r hrα
          by_cases hru : r = u
          · rw [ite_eq_left hru, ite_eq_right hrα]; omega
          · rw [ite_eq_right hru, ite_eq_right hrα]; omega
      have hs'_mem := (monomial_mem_chessboardFacetIdeal_square_pow_iff (k := k) hs'_deg).mpr
        ⟨hs'_col, hs'_row⟩
      have hmul_eq : (X (α, v) * X (u, β) : MvPolynomial (Fin m × Fin m) k) * monomial s 1 =
          monomial (Finsupp.single (u, v) 1) 1 * monomial s' 1 := by
        rw [X, X, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
          one_mul, one_mul]
        refine congrArg (fun e ↦ monomial e (1 : k)) ?_
        dsimp only [s']
        ext x
        simp only [Finsupp.add_apply, Finsupp.tsub_apply]
        have hx := huv_le x
        omega
      have hcol_mem : (X (α, v) * X (u, β) : MvPolynomial (Fin m × Fin m) k) ∈
          (chessboardFacetIdeal k m m ^ t).colon
            ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin m) k)) := by
        rw [Submodule.mem_colon_singleton, smul_eq_mul, hmul_eq]
        exact (chessboardFacetIdeal k m m ^ t).mul_mem_left _ hs'_mem
      rw [hcol] at hcol_mem
      rcases hP_prime.mul_mem_iff_mem_or_mem.mp hcol_mem with h1 | h2
      · exact hvβ (congrArg Prod.snd (huniq α v h1))
      · exact huα (congrArg Prod.fst (huniq u β h2))
    refine le_antisymm ?_ hge
    let r₀ : Fin m := ⟨0, by omega⟩
    let r₁ : Fin m := ⟨1, by omega⟩
    let c₀ : Fin m := ⟨0, by omega⟩
    let cₘ : Fin m := ⟨m - 1, by omega⟩
    let tailRows : Finset (Fin m) := (Finset.univ.erase r₀).erase r₁
    let g_row : Fin m → (Fin m × Fin m) →₀ ℕ := fun j ↦
      if hj : 2 ≤ j.val then
        Finsupp.single (j, ⟨j.val - 1, by omega⟩) (t - 1) + Finsupp.single (j, cₘ) 1
      else 0
    let s : (Fin m × Fin m) →₀ ℕ :=
      Finsupp.single (r₀, c₀) (t - 1) + Finsupp.single (r₁, cₘ) (t + 2 - m) +
        (∑ i ∈ Finset.univ.erase cₘ, Finsupp.single (r₁, i) 1) +
        ∑ j ∈ tailRows, g_row j
    have hg_row_apply (j r c : Fin m) :
        g_row j (r, c) = if j = r ∧ 2 ≤ j.val then
          (if c.val = j.val - 1 then t - 1 else 0) + (if c = cₘ then 1 else 0)
        else 0 := by
      dsimp only [g_row]
      by_cases hj : j = r ∧ 2 ≤ j.val
      · rcases hj with ⟨rfl, hj2⟩
        have hlt := j.isLt
        rw [ite_eq_left ⟨rfl, hj2⟩, dite_eq_left hj2, Finsupp.add_apply, Finsupp.single_apply,
          Finsupp.single_apply]
        congr 1
        · by_cases hc : c.val = j.val - 1
          · have heq : (j, (⟨j.val - 1, by omega⟩ : Fin m)) = (j, c) :=
              Prod.ext rfl (Fin.ext hc.symm)
            rw [ite_eq_left hc, heq, ite_eq_left rfl]
          · have hne : (j, (⟨j.val - 1, by omega⟩ : Fin m)) ≠ (j, c) := fun h ↦
              hc (congrArg Fin.val (congrArg Prod.snd h)).symm
            rw [ite_eq_right hc, ite_eq_right hne]
        · by_cases hc : c = cₘ
          · subst hc; simp
          · rw [ite_eq_right (fun h ↦ hc (congrArg Prod.snd h).symm), ite_eq_right hc]
      · rw [ite_eq_right hj]
        by_cases hj2 : 2 ≤ j.val
        · have hjr : j ≠ r := fun h ↦ hj ⟨h, hj2⟩
          rw [dite_eq_left hj2, Finsupp.add_apply,
            Finsupp.single_eq_of_ne (fun h ↦ hjr (congrArg Prod.fst h).symm),
            Finsupp.single_eq_of_ne (fun h ↦ hjr (congrArg Prod.fst h).symm), add_zero]
        · rw [dite_eq_right hj2]; rfl
    have htail_sum_apply (r c : Fin m) :
        (∑ j ∈ tailRows, g_row j) (r, c) =
          if 2 ≤ r.val then (if c.val = r.val - 1 then t - 1 else 0) + (if c = cₘ then 1 else 0)
          else 0 := by
      rw [finsupp_finset_sum_apply]
      by_cases hr2 : 2 ≤ r.val
      · have hr_mem : r ∈ tailRows := Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [r₁] at this; omega,
            Finset.mem_erase.mpr
              ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [r₀] at this; omega,
                Finset.mem_univ _⟩⟩
        rw [ite_eq_left hr2, Finset.sum_eq_single r]
        · rw [hg_row_apply, ite_eq_left ⟨rfl, hr2⟩]
        · intro j _ hjr
          rw [hg_row_apply, ite_eq_right (fun h ↦ hjr h.1)]
        · exact fun hnot ↦ False.elim (hnot hr_mem)
      · rw [ite_eq_right hr2]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hfalse (j : Fin m) : ¬ (j = r ∧ 2 ≤ j.val) := fun h ↦ hr2 (h.1 ▸ h.2)
        rw [hg_row_apply, ite_eq_right (hfalse j)]
    have hrow1_apply (r c : Fin m) :
        (∑ i ∈ Finset.univ.erase cₘ, Finsupp.single (r₁, i) 1) (r, c) =
          if r = r₁ ∧ c ≠ cₘ then 1 else 0 := by
      rw [finsupp_finset_sum_apply]
      by_cases hcond : r = r₁ ∧ c ≠ cₘ
      · rcases hcond with ⟨rfl, hcm⟩
        rw [ite_eq_left ⟨rfl, hcm⟩, Finset.sum_eq_single c]
        · simp
        · intro i _ hic
          exact Finsupp.single_eq_of_ne fun h ↦ hic (congrArg Prod.snd h).symm
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hcm, Finset.mem_univ _⟩))
      · rw [ite_eq_right hcond]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i ≠ cₘ := (Finset.mem_erase.mp hi).1
        exact Finsupp.single_eq_of_ne fun heq ↦
          hcond ⟨(congrArg Prod.fst heq), fun hcm ↦ him ((congrArg Prod.snd heq).symm.trans hcm)⟩
    have hs_apply (r c : Fin m) :
        s (r, c) =
          (if r = r₀ ∧ c = c₀ then t - 1 else 0) +
          (if r = r₁ ∧ c = cₘ then t + 2 - m else 0) +
          (if r = r₁ ∧ c ≠ cₘ then 1 else 0) +
          (if 2 ≤ r.val then
            (if c.val = r.val - 1 then t - 1 else 0) + (if c = cₘ then 1 else 0) else 0) := by
      dsimp only [s]
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, htail_sum_apply, hrow1_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      congr 3
      · by_cases h : r = r₀ ∧ c = c₀
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [ite_eq_right h, ite_eq_right fun heq ↦
            h ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩]
      · by_cases h : r = r₁ ∧ c = cₘ
        · rcases h with ⟨rfl, rfl⟩; simp
        · rw [ite_eq_right h, ite_eq_right fun heq ↦
            h ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩]
    have hs_r₀ (c : Fin m) : s (r₀, c) = if c = c₀ then t - 1 else 0 := by
      rw [hs_apply]
      have h01 : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
      have h02 : ¬ (2 ≤ r₀.val) := by dsimp [r₀]; omega
      simp [h01, h02]
    have hs_r₁ (c : Fin m) : s (r₁, c) = if c = cₘ then t + 2 - m else 1 := by
      rw [hs_apply]
      have h10 : r₁ ≠ r₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
      have h12 : ¬ (2 ≤ r₁.val) := by dsimp [r₁]; omega
      by_cases hc : c = cₘ <;> simp [h10, h12, hc]
    have hs_deg : s.sum (fun _ e ↦ e) = m * t := by
      have htot_row : ∑ r : Fin m, ∑ c : Fin m, s (r, c) = m * t := by
        have hsum_r₀ : ∑ c : Fin m, s (r₀, c) = t - 1 := by
          simp_rw [hs_r₀]
          rw [Finset.sum_ite_eq']
          simp
        have hsum_r₁ : ∑ c : Fin m, s (r₁, c) = t + 1 := by
          simp_rw [hs_r₁]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cₘ)]
          have hcm : (if cₘ = cₘ then t + 2 - m else 1) = t + 2 - m := ite_eq_left rfl
          have hrest : ∑ c ∈ Finset.univ.erase cₘ, (if c = cₘ then t + 2 - m else 1) = m - 1 := by
            rw [Finset.sum_congr rfl fun c hc ↦ ite_eq_right (Finset.mem_erase.mp hc).1,
              Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [hcm, hrest]
          omega
        have hsum_tail : ∀ r ∈ tailRows, ∑ c : Fin m, s (r, c) = t := by
          intro r hr
          have hr0 : r ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hr1 : r ≠ r₁ := (Finset.mem_erase.mp hr).1
          have hr2 : 2 ≤ r.val := by
            have hlt := r.isLt
            have hv0 : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
            have hv1 : r.val ≠ 1 := fun h ↦ hr1 (Fin.ext h)
            omega
          have hterm (c : Fin m) :
              s (r, c) = (if c.val = r.val - 1 then t - 1 else 0) + (if c = cₘ then 1 else 0) := by
            rw [hs_apply, ite_eq_right (fun h ↦ hr0 h.1), ite_eq_right (fun h ↦ hr1 h.1),
              ite_eq_right (fun h ↦ hr1 h.1), ite_eq_left hr2]
            omega
          simp_rw [hterm, Finset.sum_add_distrib]
          have h1 : ∑ c : Fin m, (if c.val = r.val - 1 then t - 1 else 0) = t - 1 := by
            rw [Finset.sum_eq_single (⟨r.val - 1, by omega⟩ : Fin m)
              (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext h))
              (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
            simp
          have h2 : ∑ c : Fin m, (if c = cₘ then 1 else 0) = 1 := by
            rw [Finset.sum_ite_eq']
            simp
          rw [h1, h2]
          omega
        have hr10 : r₁ ∈ Finset.univ.erase r₀ :=
          Finset.mem_erase.mpr ⟨fun h ↦ by
            have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase Finset.univ (fun r ↦ ∑ c : Fin m, s (r, c))
            (Finset.mem_univ r₀),
          ← Finset.add_sum_erase (Finset.univ.erase r₀) (fun r ↦ ∑ c : Fin m, s (r, c)) hr10,
          hsum_r₀, hsum_r₁, Finset.sum_congr rfl hsum_tail, Finset.sum_const, smul_eq_mul,
          Finset.card_erase_of_mem hr10, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        have hm2' : m = (m - 2) + 2 := by omega
        have hm1 : 1 ≤ m - 1 := by omega
        calc
          (t - 1) + (t + 1 + (m - 1 - 1) * t) = (t + t) + (m - 2) * t := by
            rw [show m - 1 - 1 = m - 2 by omega]; omega
          _ = ((m - 2) + 2) * t := by ring
          _ = m * t := by rw [← hm2']
      rw [← coordVarDeg_univ s, coordVarDeg_eq_sum_fintype, Fintype.sum_prod_type]
      simpa using htot_row
    have hswap_mem (r : Fin m) :
        monomial (s - Finsupp.single (r₁, r) 1 + Finsupp.single (r₀, r) 1) (1 : k) ∈
          chessboardFacetIdeal k m m ^ t := by
      have hr1_pos : 1 ≤ s (r₁, r) := by
        rw [hs_r₁]
        split_ifs <;> omega
      have hle_single : Finsupp.single (r₁, r) 1 ≤ s := Finsupp.single_le_iff.mpr hr1_pos
      let s' : (Fin m × Fin m) →₀ ℕ := s - Finsupp.single (r₁, r) 1 + Finsupp.single (r₀, r) 1
      have hs'_deg : s'.sum (fun _ e ↦ e) = m * t := by
        dsimp only [s']
        rw [← coordVarDeg_univ (s - Finsupp.single (r₁, r) 1 + Finsupp.single (r₀, r) 1),
          coordVarDeg_add, coordVarDeg_tsub Set.univ hle_single, coordVarDeg_univ, hs_deg,
          coordVarDeg_single_of_mem (Set.mem_univ _), coordVarDeg_single_of_mem (Set.mem_univ _)]
        have hmt : 1 ≤ m * t := by nlinarith
        omega
      have hs'_apply (a b : Fin m) :
          s' (a, b) = (s (a, b) - if a = r₁ ∧ b = r then 1 else 0) +
            (if a = r₀ ∧ b = r then 1 else 0) := by
        dsimp only [s']
        rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.single_apply]
        simp [Prod.ext_iff, eq_comm]
      have hs_col (c : Fin m) : ∑ a : Fin m, s (a, c) = t := by
        have hsplit : ∑ a : Fin m, s (a, c) =
            s (r₀, c) + (s (r₁, c) + ∑ a ∈ tailRows, s (a, c)) := by
          have hr10 : r₁ ∈ Finset.univ.erase r₀ :=
            Finset.mem_erase.mpr ⟨fun h ↦ by
              have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase Finset.univ (fun a ↦ s (a, c)) (Finset.mem_univ r₀),
            ← Finset.add_sum_erase (Finset.univ.erase r₀) (fun a ↦ s (a, c)) hr10]
        have htail_c : ∑ a ∈ tailRows, s (a, c) =
            ∑ a ∈ tailRows,
              ((if c.val = a.val - 1 then t - 1 else 0) + (if c = cₘ then 1 else 0)) := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha0 : a ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          have ha1 : a ≠ r₁ := (Finset.mem_erase.mp ha).1
          have ha2 : 2 ≤ a.val := by
            have := a.isLt
            have hv0 : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
            have hv1 : a.val ≠ 1 := fun h ↦ ha1 (Fin.ext h)
            omega
          rw [hs_apply, ite_eq_right (fun h ↦ ha0 h.1), ite_eq_right (fun h ↦ ha1 h.1),
            ite_eq_right (fun h ↦ ha1 h.1), ite_eq_left ha2]
          omega
        rw [hsplit, hs_r₀, hs_r₁, htail_c, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        have htail_card : tailRows.card = m - 2 := by
          have hr10 : r₁ ∈ Finset.univ.erase r₀ :=
            Finset.mem_erase.mpr ⟨fun h ↦ by
              have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega, Finset.mem_univ _⟩
          rw [Finset.card_erase_of_mem hr10, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
          omega
        rw [htail_card]
        by_cases hc0 : c = c₀
        · subst hc0
          have hc0m : c₀ ≠ cₘ := fun h ↦ by
            have := congrArg Fin.val h; dsimp [c₀, cₘ] at this; omega
          have hsum_0 : ∑ a ∈ tailRows, (if c₀.val = a.val - 1 then t - 1 else 0) = 0 := by
            refine Finset.sum_eq_zero fun a ha ↦ ?_
            have ha0 : a ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            have ha1 : a ≠ r₁ := (Finset.mem_erase.mp ha).1
            have ha2 : 2 ≤ a.val := by
              have hv0 : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
              have hv1 : a.val ≠ 1 := fun h ↦ ha1 (Fin.ext h)
              omega
            rw [ite_eq_right (by dsimp [c₀]; omega)]
          rw [ite_eq_left rfl, ite_eq_right hc0m, ite_eq_right hc0m, hsum_0]
          omega
        · by_cases hcm : c = cₘ
          · subst hcm
            have hcm0 : cₘ ≠ c₀ := hc0
            have hsum_m : ∑ a ∈ tailRows, (if cₘ.val = a.val - 1 then t - 1 else 0) = 0 := by
              refine Finset.sum_eq_zero fun a ha ↦ ?_
              have halt := a.isLt
              rw [ite_eq_right (by dsimp [cₘ]; omega)]
            rw [ite_eq_right hcm0, ite_eq_left rfl, ite_eq_left rfl, hsum_m]
            omega
          · have hcm_val : c.val ≠ m - 1 := fun h ↦ hcm (Fin.ext h)
            have hc0_val : c.val ≠ 0 := fun h ↦ hc0 (Fin.ext h)
            have hclt := c.isLt
            have hmem_tail : (⟨c.val + 1, by omega⟩ : Fin m) ∈ tailRows := by
              refine Finset.mem_erase.mpr ⟨fun h ↦ by
                  have := congrArg Fin.val h; dsimp [r₁] at this; omega,
                Finset.mem_erase.mpr ⟨fun h ↦ by
                  have := congrArg Fin.val h; dsimp [r₀] at this; omega, Finset.mem_univ _⟩⟩
            have hsum_c : ∑ a ∈ tailRows, (if c.val = a.val - 1 then t - 1 else 0) = t - 1 := by
              rw [Finset.sum_eq_single (⟨c.val + 1, by omega⟩ : Fin m)
                (fun a ha_mem ha ↦ ite_eq_right fun h ↦ ha (Fin.ext (by
                  have ha0 : a ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_mem).2).1
                  have ha_nz : a.val ≠ 0 := fun h0 ↦ ha0 (Fin.ext h0)
                  dsimp only; omega)))
                (fun hnot ↦ False.elim (hnot hmem_tail))]
              simp
            rw [ite_eq_right hc0, ite_eq_right hcm, ite_eq_right hcm, hsum_c]
            omega
      have hs_row (a : Fin m) : ∑ c : Fin m, s (a, c) =
          if a = r₀ then t - 1 else if a = r₁ then t + 1 else t := by
        by_cases ha0 : a = r₀
        · subst ha0
          rw [ite_eq_left rfl, Finset.sum_congr rfl fun c _ ↦ hs_r₀ c, Finset.sum_ite_eq']
          simp
        · by_cases ha1 : a = r₁
          · subst ha1
            have ha10 : r₁ ≠ r₀ := ha0
            rw [ite_eq_right ha10, ite_eq_left rfl,
              Finset.sum_congr rfl fun c _ ↦ hs_r₁ c,
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cₘ)]
            have hcm : (if cₘ = cₘ then t + 2 - m else 1) = t + 2 - m := ite_eq_left rfl
            have hrest : ∑ c ∈ Finset.univ.erase cₘ, (if c = cₘ then t + 2 - m else 1) = m - 1 := by
              rw [Finset.sum_congr rfl fun c hc ↦ ite_eq_right (Finset.mem_erase.mp hc).1,
                Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            rw [hcm, hrest]
            omega
          · have ha2 : 2 ≤ a.val := by
              have hv0 : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
              have hv1 : a.val ≠ 1 := fun h ↦ ha1 (Fin.ext h)
              omega
            have hterm (c : Fin m) :
                s (a, c) =
                  (if c.val = a.val - 1 then t - 1 else 0) + (if c = cₘ then 1 else 0) := by
              rw [hs_apply, ite_eq_right (fun h ↦ ha0 h.1), ite_eq_right (fun h ↦ ha1 h.1),
                ite_eq_right (fun h ↦ ha1 h.1), ite_eq_left ha2]
              omega
            rw [ite_eq_right ha0, ite_eq_right ha1,
              Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_add_distrib]
            have h1 : ∑ c : Fin m, (if c.val = a.val - 1 then t - 1 else 0) = t - 1 := by
              have halt := a.isLt
              rw [Finset.sum_eq_single (⟨a.val - 1, by omega⟩ : Fin m)
                (fun c _ hc ↦ ite_eq_right fun h ↦ hc (Fin.ext h))
                (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
              simp
            have h2 : ∑ c : Fin m, (if c = cₘ then 1 else 0) = 1 := by
              rw [Finset.sum_ite_eq']
              simp
            rw [h1, h2]
            omega
      have hs'_col : ∀ c : Fin m, ∑ a : Fin m, s' (a, c) = t := by
        intro c
        have hsub_le (a : Fin m) :
            (if a = r₁ ∧ c = r then 1 else 0) ≤ s (a, c) := by
          split_ifs with hac
          · rcases hac with ⟨rfl, rfl⟩; exact hr1_pos
          · exact Nat.zero_le _
        have hadd_sum : ∑ a : Fin m, ((if a = r₁ ∧ c = r then 1 else 0) +
            (s (a, c) - if a = r₁ ∧ c = r then 1 else 0)) = ∑ a : Fin m, s (a, c) :=
          Finset.sum_congr rfl fun a _ ↦ Nat.add_sub_of_le (hsub_le a)
        rw [Finset.sum_congr rfl fun a _ ↦ hs'_apply a c, Finset.sum_add_distrib]
        have h1 : ∑ a : Fin m, (if a = r₀ ∧ c = r then 1 else 0) = if c = r then 1 else 0 := by
          rw [Finset.sum_eq_single r₀ (fun a _ ha ↦ ite_eq_right fun h ↦ ha h.1)
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        have h2 : ∑ a : Fin m, (if a = r₁ ∧ c = r then 1 else 0) = if c = r then 1 else 0 := by
          rw [Finset.sum_eq_single r₁ (fun a _ ha ↦ ite_eq_right fun h ↦ ha h.1)
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        have hsum_rem : ∑ a : Fin m, (s (a, c) - if a = r₁ ∧ c = r then 1 else 0) =
            (∑ a : Fin m, s (a, c)) - if c = r then 1 else 0 := by
          rw [Finset.sum_add_distrib, h2] at hadd_sum
          omega
        rw [hsum_rem, h1, hs_col c]
        by_cases hcr : c = r
        · rw [ite_eq_left hcr]; omega
        · rw [ite_eq_right hcr]; omega
      have hs'_row : ∀ a : Fin m, ∑ c : Fin m, s' (a, c) = t := by
        intro a
        have hsub_le (c : Fin m) :
            (if a = r₁ ∧ c = r then 1 else 0) ≤ s (a, c) := by
          split_ifs with hac
          · rcases hac with ⟨rfl, rfl⟩; exact hr1_pos
          · exact Nat.zero_le _
        have hadd_sum : ∑ c : Fin m, ((if a = r₁ ∧ c = r then 1 else 0) +
            (s (a, c) - if a = r₁ ∧ c = r then 1 else 0)) = ∑ c : Fin m, s (a, c) :=
          Finset.sum_congr rfl fun c _ ↦ Nat.add_sub_of_le (hsub_le c)
        rw [Finset.sum_congr rfl fun c _ ↦ hs'_apply a c, Finset.sum_add_distrib]
        have h1 : ∑ c : Fin m, (if a = r₀ ∧ c = r then 1 else 0) = if a = r₀ then 1 else 0 := by
          rw [Finset.sum_eq_single r (fun c _ hc ↦ ite_eq_right fun h ↦ hc h.2)
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        have h2 : ∑ c : Fin m, (if a = r₁ ∧ c = r then 1 else 0) = if a = r₁ then 1 else 0 := by
          rw [Finset.sum_eq_single r (fun c _ hc ↦ ite_eq_right fun h ↦ hc h.2)
            (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
          simp
        have hsum_rem : ∑ c : Fin m, (s (a, c) - if a = r₁ ∧ c = r then 1 else 0) =
            (∑ c : Fin m, s (a, c)) - if a = r₁ then 1 else 0 := by
          rw [Finset.sum_add_distrib, h2] at hadd_sum
          omega
        rw [hsum_rem, h1]
        have hsa := hs_row a
        have h01 : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
        by_cases ha0 : a = r₀
        · rw [ite_eq_left ha0, ite_eq_right (ha0 ▸ h01)]; rw [ite_eq_left ha0] at hsa; omega
        · by_cases ha1 : a = r₁
          · rw [ite_eq_left ha1, ite_eq_right ha0]; rw [ite_eq_right ha0, ite_eq_left ha1] at hsa
            omega
          · rw [ite_eq_right ha0, ite_eq_right ha1]; rw [ite_eq_right ha0, ite_eq_right ha1] at hsa
            omega
      exact (monomial_mem_chessboardFacetIdeal_square_pow_iff hs'_deg).mpr
        ⟨hs'_col, hs'_row⟩
    let P₀ : Ideal (MvPolynomial (Fin m × Fin m) k) :=
      coordVarIdeal k ((({r₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :
        Finset (Fin m × Fin m)) : Set (Fin m × Fin m))
    have hP₀_ass : P₀ ∈ (chessboardFacetIdeal k m m).associatedPrimes :=
      (mem_associatedPrimes_chessboardFacetIdeal_iff (le_rfl : m ≤ m)).mpr
        ⟨{r₀}, Finset.univ, by simp [Nat.add_comm], rfl⟩
    have hP₀_le : P₀ ≤ (chessboardFacetIdeal k m m ^ t).colon
        ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin m) k)) := by
      dsimp only [P₀]
      rw [coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨⟨a, r⟩, har, rfl⟩
      obtain ⟨ha0, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp har)
      rw [Finset.mem_singleton] at ha0
      subst ha0
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial,
        one_mul]
      have hr1_pos : 1 ≤ s (r₁, r) := by
        rw [hs_r₁]
        split_ifs <;> omega
      have hle_single : Finsupp.single (r₁, r) 1 ≤ s := Finsupp.single_le_iff.mpr hr1_pos
      have hadd_eq : Finsupp.single (r₀, r) 1 + s =
          Finsupp.single (r₁, r) 1 + (s - Finsupp.single (r₁, r) 1 + Finsupp.single (r₀, r) 1) := by
        ext x
        simp only [Finsupp.add_apply, Finsupp.tsub_apply]
        have hx := hle_single x
        omega
      rw [hadd_eq]
      have hmul : monomial (Finsupp.single (r₁, r) 1 +
          (s - Finsupp.single (r₁, r) 1 + Finsupp.single (r₀, r) 1)) (1 : k) =
          monomial (Finsupp.single (r₁, r) 1) 1 *
            monomial (s - Finsupp.single (r₁, r) 1 + Finsupp.single (r₀, r) 1) 1 := by
        rw [monomial_mul_monomial, one_mul]
      rw [hmul]
      exact (chessboardFacetIdeal k m m ^ t).mul_mem_left _ (hswap_mem r)
    have hdeg_P₀ : coordVarDeg ((({r₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) :
        Finset (Fin m × Fin m)) : Set (Fin m × Fin m)) s = t - 1 := by
      rw [coordVarDeg_product, Finset.sum_singleton, Finset.sum_congr rfl fun c _ ↦ hs_r₀ c,
        Finset.sum_ite_eq']
      simp
    have hcol_eq : (chessboardFacetIdeal k m m ^ t).colon
        ({monomial s (1 : k)} : Set (MvPolynomial (Fin m × Fin m) k)) = P₀ := by
      have hJ : IsSquarefreeMonomialIdeal (chessboardFacetIdeal k m m) :=
        isSquarefreeMonomialIdeal_chessboardFacetIdeal k m m
      have hJmon : IsMonomialIdeal (chessboardFacetIdeal k m m ^ t) :=
        (isMonomialIdeal_chessboardFacetIdeal k m m).pow t
      exact hJ.colon_monomial_eq_of_le_minimalSymbolicPow (by omega) hJmon
        (Ideal.pow_le_minimalSymbolicPow _ t) hP₀_ass rfl hdeg_P₀ hP₀_le
    have hP₀_pow : P₀ ∈ (chessboardFacetIdeal k m m ^ t).associatedPrimes :=
      (((isMonomialIdeal_chessboardFacetIdeal k m m).pow
        t).mem_associatedPrimes_iff_exists_monomial_colon _).mpr ⟨s, hcol_eq⟩
    exact (vNumber_le_of_isHomogeneous_colon_eq hP₀_pow
      (isHomogeneous_monomial 1 (by simp [Finsupp.degree_apply, Finsupp.sum]))
      hcol_eq).trans_eq hs_deg


end OrdinaryPowers

end Papers.arxiv_2609_37112
end
