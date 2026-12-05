module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan, Shubh Narayan Singh, Surbhi
   Kumari, Shidra Jamil, "On the Independence Number of the Prime-Coprime Graph of a Finite
   Group", arXiv:2604.18475, https://arxiv.org/abs/2604.18475. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.GroupTheory.OrderOfElement.PrimeCoprimeGraph
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.ErdosHajnal.Basic
import PaperLib.Combinatorics.SimpleGraph.Kneser
import Papers.arxiv_2604_18475.SplitGraph
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independence Number of Prime-Coprime Graphs of Small-Prime Cyclic Groups (`arXiv:2604.18475`)

Formalization of the substitution independence calculus and exact independence numbers of
`Group.primeCoprimeGraph (Multiplicative (ZMod n))` for $n = p^m$ ($m \ge 2$), $n = p q$
($p \ne q$), and $n = p_1 p_2 p_3$ ($p_1 < p_2 < p_3$), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_18475.indepNum_subst`,
  `Papers.arxiv_2604_18475.isoSubstOfPartition`,
  `Papers.arxiv_2604_18475.isoSubstOfTag`,
  `Papers.arxiv_2604_18475.isoSubstInduceOfTag`.
- `Papers.arxiv_2604_18475.indepNum_primeCoprimeGraph_zmod_primePow` ($n = p^m$, $m \ge 2$).
- `Papers.arxiv_2604_18475.indepNum_primeCoprimeGraph_zmod_mul_primes` ($n = p q$, $p \ne q$).
- `Papers.arxiv_2604_18475.cyclicThreePrimesQuotient`,
  `Papers.arxiv_2604_18475.threePrimesFiberSet`,
  `Papers.arxiv_2604_18475.threePrimesFiberGraph`,
  `Papers.arxiv_2604_18475.primeCoprimeGraph_zmod_threePrimes_isoSubst`,
  `Papers.arxiv_2604_18475.indepNum_primeCoprimeGraph_zmod_threePrimes` ($n = p_1 p_2 p_3$).
- Concrete witnesses for `ZMod 9`, `ZMod 27`, `ZMod 15`, and `ZMod 30`.

## Source correspondence

`p2-rr-sns-arxiv-version.tex` (lines 393–467 and Figure 1
`\label{graph-H-of-cyclic-pqr}`):
- Lines 395–401 (`n = p^m`): `indepNum_primeCoprimeGraph_zmod_primePow`.
- Lines 407–413 (`n = pq`): `indepNum_primeCoprimeGraph_zmod_mul_primes`.
- Lines 419–467 & Figure 1 (`n = p_1 p_2 p_3`): `cyclicThreePrimesQuotient`,
  `threePrimesFiberSet`, `threePrimesFiberGraph`,
  `primeCoprimeGraph_zmod_threePrimes_isoSubst`, `indepNum_primeCoprimeGraph_zmod_threePrimes`.

## Formalization Notes

None for lines 393–468.
-/

@[expose] public section

namespace Papers.arxiv_2604_18475

open PaperLib

/-! ### Substitution Independence Calculus and Partition-Tag Isomorphisms -/

section SubstitutionCalculus

/-- The independence number of a graph substitution `Q.subst F` on finite fibers equals the
maximum over all independent subsets `J` of `Q` of `∑ i ∈ J, (F i).indepNum`. -/
theorem indepNum_subst {ι : Type*} [Fintype ι] (Q : SimpleGraph ι)
    {W : ι → Type*} [∀ i, Finite (W i)] (F : ∀ i : ι, SimpleGraph (W i))
    [DecidablePred fun J : Finset ι ↦ Q.IsIndepSet (J : Set ι)] :
    (Q.subst F).indepNum =
      (Finset.univ.powerset.filter fun J : Finset ι ↦ Q.IsIndepSet (J : Set ι)).sup
        fun J ↦ ∑ i ∈ J, (F i).indepNum := by
  classical
  have : ∀ i, Fintype (W i) := fun i ↦ Fintype.ofFinite (W i)
  refine le_antisymm ?_ (Finset.sup_le fun J hJ ↦ ?_)
  · obtain ⟨S, hS⟩ := (Q.subst F).exists_isNIndepSet_indepNum
    let J : Finset ι := S.image Sigma.fst
    let fiber (i : ι) : Finset (W i) :=
      S.preimage (Sigma.mk i) (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    have hJ_ind : Q.IsIndepSet (J : Set ι) := by
      intro i hi j hj hij hadj
      obtain ⟨⟨i', u⟩, huS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
      obtain ⟨⟨j', v⟩, hvS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
      exact hS.isIndepSet huS hvS (fun h ↦ hij (congrArg Sigma.fst h))
        ((SimpleGraph.subst_adj_mk_of_ne hij).mpr hadj)
    have hJ_mem : J ∈ Finset.univ.powerset.filter fun K : Finset ι ↦ Q.IsIndepSet (K : Set ι) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ J), hJ_ind⟩
    have hfib_ind (i : ι) : (F i).IsIndepSet (fiber i : Set (W i)) := fun u hu v hv huv hadj ↦
      hS.isIndepSet (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)
        (fun h ↦ huv (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        (SimpleGraph.subst_adj_mk_same.mpr hadj)
    have hmap : S = J.biUnion fun i ↦
        (fiber i).map ⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ := by
      ext ⟨i, u⟩
      simp only [Finset.mem_biUnion, Finset.mem_map, J, fiber]
      exact ⟨fun h ↦ ⟨i, Finset.mem_image.mpr ⟨⟨i, u⟩, h, rfl⟩, u, Finset.mem_preimage.mpr h, rfl⟩,
        by rintro ⟨j, _, v, hv, h⟩; cases h; exact Finset.mem_preimage.mp hv⟩
    have hdisj : Set.PairwiseDisjoint (J : Set ι) (fun i ↦
        (fiber i).map ⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩) := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hxi
      obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hxj
      exact hij (congrArg Sigma.fst hv).symm
    have hcard : S.card = ∑ i ∈ J, (fiber i).card := by
      rw [hmap, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
    calc (Q.subst F).indepNum = S.card := hS.card_eq.symm
      _ = ∑ i ∈ J, (fiber i).card := hcard
      _ ≤ ∑ i ∈ J, (F i).indepNum := Finset.sum_le_sum fun i _ ↦ (hfib_ind i).card_le_indepNum
      _ ≤ _ := Finset.le_sup (f := fun K : Finset ι ↦ ∑ i ∈ K, (F i).indepNum) hJ_mem
  · have hJ_ind : Q.IsIndepSet (J : Set ι) := (Finset.mem_filter.mp hJ).2
    choose f hf using fun i : ι ↦ (F i).exists_isNIndepSet_indepNum
    let T : Finset (Σ i, W i) := J.sigma f
    have hT_ind : (Q.subst F).IsIndepSet (T : Set (Σ i, W i)) := by
      rintro ⟨i, u⟩ hu ⟨j, v⟩ hv hne hadj
      obtain ⟨hiJ, huf⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hu)
      obtain ⟨hjJ, hvf⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hv)
      rcases eq_or_ne i j with rfl | hij
      · exact (hf i).isIndepSet huf hvf (fun h ↦ hne (congrArg (Sigma.mk i) h))
          (SimpleGraph.subst_adj_mk_same.mp hadj)
      · exact hJ_ind hiJ hjJ hij ((SimpleGraph.subst_adj_mk_of_ne hij).mp hadj)
    have hcardT : T.card = ∑ i ∈ J, (F i).indepNum := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ (hf i).card_eq
    simpa [hcardT] using hT_ind.card_le_indepNum

section PartitionHelpers

variable {V ι : Type*} (G : SimpleGraph V) (Q : SimpleGraph ι)

/-- Construct `G ≃g Q.subst F` from a partition `P : ι → Set V` indexed by `τ : V → ι` when
within-fiber adjacency matches `F i` and cross-fiber adjacency matches `Q`. -/
def isoSubstOfPartition (P : ι → Set V) (τ : V → ι)
    (hmem : ∀ {i : ι} {v : V}, v ∈ P i ↔ τ v = i) (F : ∀ i : ι, SimpleGraph (P i))
    (hsame : ∀ {i : ι} (u v : P i), G.Adj u.1 v.1 ↔ (F i).Adj u v)
    (hne : ∀ {u v : V}, τ u ≠ τ v → (G.Adj u v ↔ Q.Adj (τ u) (τ v))) :
    G ≃g Q.subst F where
  toFun v := ⟨τ v, ⟨v, hmem.mpr rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := fun ⟨i, ⟨v, hv⟩⟩ ↦ by have hτ : τ v = i := hmem.mp hv; subst hτ; rfl
  map_rel_iff' {u v} := by
    change (Q.subst F).Adj ⟨τ u, ⟨u, hmem.mpr rfl⟩⟩ ⟨τ v, ⟨v, hmem.mpr rfl⟩⟩ ↔ G.Adj u v
    by_cases huv : τ u = τ v
    · have hcast : ∀ (j : ι) (hv : v ∈ P j) (heq : τ u = j),
          ((Q.subst F).Adj ⟨τ u, ⟨u, hmem.mpr rfl⟩⟩ ⟨j, ⟨v, hv⟩⟩ ↔
            (F (τ u)).Adj ⟨u, hmem.mpr rfl⟩ ⟨v, heq ▸ hv⟩) := by
        rintro _ hv rfl; exact SimpleGraph.subst_adj_mk_same
      rw [hcast (τ v) (hmem.mpr rfl) huv]
      exact (hsame ⟨u, hmem.mpr rfl⟩ ⟨v, huv ▸ hmem.mpr rfl⟩).symm
    · rw [SimpleGraph.subst_adj_mk_of_ne huv]; exact (hne huv).symm

@[simp, grind =]
theorem isoSubstOfPartition_apply (P : ι → Set V) (τ : V → ι)
    (hmem : ∀ {i : ι} {v : V}, v ∈ P i ↔ τ v = i) (F : ∀ i : ι, SimpleGraph (P i))
    (hsame : ∀ {i : ι} (u v : P i), G.Adj u.1 v.1 ↔ (F i).Adj u v)
    (hne : ∀ {u v : V}, τ u ≠ τ v → (G.Adj u v ↔ Q.Adj (τ u) (τ v))) (v : V) :
    isoSubstOfPartition G Q P τ hmem F hsame hne v = ⟨τ v, ⟨v, hmem.mpr rfl⟩⟩ := rfl

@[simp, grind =]
theorem isoSubstOfPartition_symm_apply (P : ι → Set V) (τ : V → ι)
    (hmem : ∀ {i : ι} {v : V}, v ∈ P i ↔ τ v = i) (F : ∀ i : ι, SimpleGraph (P i))
    (hsame : ∀ {i : ι} (u v : P i), G.Adj u.1 v.1 ↔ (F i).Adj u v)
    (hne : ∀ {u v : V}, τ u ≠ τ v → (G.Adj u v ↔ Q.Adj (τ u) (τ v))) (x : Σ i : ι, P i) :
    (isoSubstOfPartition G Q P τ hmem F hsame hne).symm x = x.2.1 := rfl

/-- Construct `G ≃g Q.subst F` directly from a tag map `τ : V → ι` onto `{v : V | τ v = i}`. -/
def isoSubstOfTag (τ : V → ι) (F : ∀ i : ι, SimpleGraph {v : V | τ v = i})
    (hsame : ∀ {i : ι} (u v : {v : V | τ v = i}), G.Adj u.1 v.1 ↔ (F i).Adj u v)
    (hne : ∀ {u v : V}, τ u ≠ τ v → (G.Adj u v ↔ Q.Adj (τ u) (τ v))) : G ≃g Q.subst F :=
  isoSubstOfPartition G Q (fun i ↦ {v : V | τ v = i}) τ Iff.rfl F hsame hne

@[simp, grind =]
theorem isoSubstOfTag_apply (τ : V → ι) (F : ∀ i : ι, SimpleGraph {v : V | τ v = i})
    (hsame : ∀ {i : ι} (u v : {v : V | τ v = i}), G.Adj u.1 v.1 ↔ (F i).Adj u v)
    (hne : ∀ {u v : V}, τ u ≠ τ v → (G.Adj u v ↔ Q.Adj (τ u) (τ v))) (v : V) :
    isoSubstOfTag G Q τ F hsame hne v = ⟨τ v, ⟨v, rfl⟩⟩ := rfl

@[simp, grind =]
theorem isoSubstOfTag_symm_apply (τ : V → ι) (F : ∀ i : ι, SimpleGraph {v : V | τ v = i})
    (hsame : ∀ {i : ι} (u v : {v : V | τ v = i}), G.Adj u.1 v.1 ↔ (F i).Adj u v)
    (hne : ∀ {u v : V}, τ u ≠ τ v → (G.Adj u v ↔ Q.Adj (τ u) (τ v)))
    (x : Σ i : ι, {v : V | τ v = i}) : (isoSubstOfTag G Q τ F hsame hne).symm x = x.2.1 := rfl

/-- Construct `G ≃g Q.subst (fun i ↦ G.induce {v : V | τ v = i})` from a tag map `τ : V → ι`
whose cross-fiber adjacency matches `Q`. -/
def isoSubstInduceOfTag (τ : V → ι)
    (hne : ∀ {u v : V}, τ u ≠ τ v → (G.Adj u v ↔ Q.Adj (τ u) (τ v))) :
    G ≃g Q.subst (fun i ↦ G.induce {v : V | τ v = i}) :=
  isoSubstOfTag G Q τ (fun i ↦ G.induce {v : V | τ v = i}) (fun _ _ ↦ Iff.rfl) hne

@[simp, grind =]
theorem isoSubstInduceOfTag_apply (τ : V → ι)
    (hne : ∀ {u v : V}, τ u ≠ τ v → (G.Adj u v ↔ Q.Adj (τ u) (τ v))) (v : V) :
    isoSubstInduceOfTag G Q τ hne v = ⟨τ v, ⟨v, rfl⟩⟩ := rfl

@[simp, grind =]
theorem isoSubstInduceOfTag_symm_apply (τ : V → ι)
    (hne : ∀ {u v : V}, τ u ≠ τ v → (G.Adj u v ↔ Q.Adj (τ u) (τ v)))
    (x : Σ i : ι, {v : V | τ v = i}) : (isoSubstInduceOfTag G Q τ hne).symm x = x.2.1 := rfl

end PartitionHelpers

end SubstitutionCalculus

/-! ### Cyclic Groups of Prime-Power Order and Product of Two Distinct Primes -/

section PrimePowerAndTwoPrimes

private lemma card_primeIdentitySet_cyclic {C : Type*} [Group C] [Fintype C] [IsCyclic C] :
    Nat.card (Group.primeIdentitySet C) =
      ∑ d ∈ (Fintype.card C).divisors with d = 1 ∨ d.Prime, Nat.totient d := by
  classical
  have heq : Nat.card (Group.primeIdentitySet C) =
      (Finset.univ.filter fun g : C ↦ orderOf g = 1 ∨ Nat.Prime (orderOf g)).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    refine congrArg Finset.card (Finset.ext fun g ↦ ?_)
    simp only [Set.mem_toFinset, Group.mem_primeIdentitySet_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [heq]
  exact IsCyclic.card_filter_orderOf_eq_sum_totient (α := C) (fun d ↦ d = 1 ∨ d.Prime)

private lemma one_zmod_not_mem_primeIdentitySet {n : ℕ} [NeZero n]
    (h1 : n ≠ 1) (hnp : ¬ n.Prime) :
    Set.univ \ Group.primeIdentitySet (Multiplicative (ZMod n)) ≠ ∅ := by
  intro hempty
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
    change addOrderOf (1 : ZMod n) = n
    rw [← Nat.cast_one, ZMod.addOrderOf_coe 1 (NeZero.ne n), Nat.gcd_one_right, Nat.div_one]
  have hmem : Multiplicative.ofAdd (1 : ZMod n) ∈
      Set.univ \ Group.primeIdentitySet (Multiplicative (ZMod n)) := by
    refine ⟨Set.mem_univ _, fun h ↦ ?_⟩
    rw [Group.mem_primeIdentitySet_iff, hord] at h
    exact h.elim h1 hnp
  rw [hempty] at hmem
  exact hmem

private lemma not_prime_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : ¬ (p ^ k).Prime := by
  intro hpk
  rcases hpk.eq_one_or_self_of_dvd p (dvd_pow_self p (by omega)) with h1 | hself
  · exact hp.ne_one h1
  · have hlt : p < p ^ k := calc
      p < p * p := lt_mul_of_one_lt_right hp.pos hp.one_lt
      _ = p ^ 2 := (sq p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    omega

/-- For any prime `p` and exponent `m ≥ 2`, the independence number of the prime-coprime graph
of $\mathbb{Z}_{p^m}$ is `p ^ m - p`. -/
theorem indepNum_primeCoprimeGraph_zmod_primePow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod (p ^ m)))).indepNum = p ^ m - p := by
  have hne0 : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
  have : NeZero (p ^ m) := ⟨hne0⟩
  have h1lt : 1 < p ^ m := one_lt_pow₀ hp.one_lt (by omega)
  have : Nontrivial (Multiplicative (ZMod (p ^ m))) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simpa [ZMod.card] using h1lt)
  have hsplit : (Group.primeCoprimeGraph (Multiplicative (ZMod (p ^ m)))).IsSplit := by
    rw [primeCoprimeGraph_simpleIsSplit_iff]
    refine Or.inr (Or.inl ⟨p, hp, fun g hg ↦ ?_⟩)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp
      (by simpa [ZMod.card] using orderOf_dvd_card (x := g))
    by_cases hk0 : k = 0
    · exact False.elim (hg (Group.mem_primeIdentitySet_iff.mpr (Or.inl (by simp [hk, hk0]))))
    · by_cases hk1 : k = 1
      · exact False.elim (hg (Group.mem_primeIdentitySet_iff.mpr (Or.inr (by simpa [hk, hk1]))))
      · exact ⟨k, by omega, hk⟩
  rw [indepNum_primeCoprimeGraph_of_isSplit hsplit]
  split_ifs with hempty
  · exact absurd hempty (one_zmod_not_mem_primeIdentitySet h1lt.ne' (not_prime_prime_pow hp hm))
  · have hcardG : Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ m := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hcardP : Nat.card (Group.primeIdentitySet (Multiplicative (ZMod (p ^ m)))) = p := by
      rw [card_primeIdentitySet_cyclic, Fintype.card_multiplicative, ZMod.card]
      have hfilt : {d ∈ (p ^ m).divisors | d = 1 ∨ d.Prime} = {1, p} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hd, _⟩, h1p⟩
          obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
          rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
          · exact Or.inl (pow_zero p)
          · exact Or.inr (pow_one p)
          · exact False.elim (h1p.elim (one_lt_pow₀ hp.one_lt (by omega)).ne'
              (not_prime_prime_pow hp hk2))
        · rintro (rfl | rfl)
          · exact ⟨⟨one_dvd _, hne0⟩, Or.inl rfl⟩
          · exact ⟨⟨dvd_pow_self _ (by omega), hne0⟩, Or.inr hp⟩
      rw [hfilt, Finset.sum_pair hp.ne_one.symm, Nat.totient_one, Nat.totient_prime hp]
      have := hp.pos; omega
    rw [hcardG, hcardP]

private lemma eq_one_or_eq_or_eq_or_eq_mul_of_dvd_mul_primes {p q d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hd : d ∣ p * q) :
    d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
    rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl <;> simp

/-- For distinct primes `p` and `q`, the independence number of the prime-coprime graph of
$\mathbb{Z}_{pq}$ is `(p - 1) * (q - 1)`. -/
theorem indepNum_primeCoprimeGraph_zmod_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod (p * q)))).indepNum = (p - 1) * (q - 1) := by
  have hne0 : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have : NeZero (p * q) := ⟨hne0⟩
  have h1lt : 1 < p * q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
  have : Nontrivial (Multiplicative (ZMod (p * q))) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simpa [ZMod.card] using h1lt)
  have hsplit : (Group.primeCoprimeGraph (Multiplicative (ZMod (p * q)))).IsSplit := by
    rw [primeCoprimeGraph_simpleIsSplit_iff]
    refine Or.inr (Or.inr ⟨p, q, hp, hq, hpq, fun g hg ↦ ?_⟩)
    have hdvd : orderOf g ∣ p * q := by simpa [ZMod.card] using orderOf_dvd_card (x := g)
    rcases eq_one_or_eq_or_eq_or_eq_mul_of_dvd_mul_primes hp hq hdvd with h | h | h | h
    · exact False.elim (hg (Group.mem_primeIdentitySet_iff.mpr (Or.inl h)))
    · exact False.elim (hg (Group.mem_primeIdentitySet_iff.mpr (Or.inr (h.symm ▸ hp))))
    · exact False.elim (hg (Group.mem_primeIdentitySet_iff.mpr (Or.inr (h.symm ▸ hq))))
    · exact h
  rw [indepNum_primeCoprimeGraph_of_isSplit hsplit]
  split_ifs with hempty
  · exact absurd hempty (one_zmod_not_mem_primeIdentitySet h1lt.ne'
      (Nat.not_prime_mul hp.ne_one hq.ne_one))
  · have hcardG : Nat.card (Multiplicative (ZMod (p * q))) = p * q := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hcardP : Nat.card (Group.primeIdentitySet (Multiplicative (ZMod (p * q)))) =
        p + q - 1 := by
      rw [card_primeIdentitySet_cyclic, Fintype.card_multiplicative, ZMod.card]
      have hfilt : {d ∈ (p * q).divisors | d = 1 ∨ d.Prime} = {1, p, q} := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hd, _⟩, h1p⟩
          rcases eq_one_or_eq_or_eq_or_eq_mul_of_dvd_mul_primes hp hq hd with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact False.elim (h1p.elim (h ▸ h1lt.ne')
              (h ▸ Nat.not_prime_mul hp.ne_one hq.ne_one))
        · rintro (rfl | rfl | rfl)
          · exact ⟨⟨one_dvd _, hne0⟩, Or.inl rfl⟩
          · exact ⟨⟨dvd_mul_right _ q, hne0⟩, Or.inr hp⟩
          · exact ⟨⟨dvd_mul_left _ p, hne0⟩, Or.inr hq⟩
      have h1not : (1 : ℕ) ∉ ({p, q} : Finset ℕ) := by
        simp [hp.ne_one.symm, hq.ne_one.symm]
      rw [hfilt, Finset.sum_insert h1not, Finset.sum_pair hpq, Nat.totient_one,
        Nat.totient_prime hp, Nat.totient_prime hq]
      have := hp.pos; have := hq.pos; omega
    rw [hcardG, hcardP]
    have hsum : (p - 1) * (q - 1) + (p + q - 1) = p * q := by
      zify [hp.pos, hq.pos, show 1 ≤ p + q by omega]; ring
    exact Nat.sub_eq_of_eq_add hsum.symm

end PrimePowerAndTwoPrimes

/-! ### Cyclic Groups of Order `p₁ * p₂ * p₃` -/

section ThreePrimes

/-- The `5`-vertex quotient graph $H$ for $\Theta(\mathbb{Z}_{p_1 p_2 p_3})$: vertex `0` (label
`1` in the paper) is dominating, `{0, 1, 2, 3}` induces $K_4$, and vertex `4` (label `5`) is
adjacent only to `0`. -/
def cyclicThreePrimesQuotient : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 4 ∧ j ≠ 4))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `cyclicThreePrimesQuotient`. -/
lemma cyclicThreePrimesQuotient_def :
    cyclicThreePrimesQuotient =
      { Adj := fun i j ↦ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 4 ∧ j ≠ 4))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Adjacency characterization of `cyclicThreePrimesQuotient`. -/
@[simp, grind =]
theorem cyclicThreePrimesQuotient_adj {i j : Fin 5} :
    cyclicThreePrimesQuotient.Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 4 ∧ j ≠ 4)) :=
  Iff.rfl

/-- Decidable adjacency instance for `cyclicThreePrimesQuotient`. -/
instance instDecidableRelCyclicThreePrimesQuotientAdj :
    DecidableRel cyclicThreePrimesQuotient.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 4 ∧ j ≠ 4))))

private lemma cyclicThreePrimesQuotient_isIndepSet_cases {J : Finset (Fin 5)}
    (hJ : cyclicThreePrimesQuotient.IsIndepSet (J : Set (Fin 5))) :
    J ⊆ {0} ∨ J ⊆ {1, 4} ∨ J ⊆ {2, 4} ∨ J ⊆ {3, 4} := by
  have no_adj : ∀ a b : Fin 5, a ∈ J → b ∈ J → cyclicThreePrimesQuotient.Adj a b → False :=
    fun a b ha hb hab ↦ hJ ha hb hab.ne hab
  by_cases h0 : (0 : Fin 5) ∈ J
  · refine Or.inl fun x hx ↦ ?_
    fin_cases x
    · simp
    · exact False.elim (no_adj 0 1 h0 hx (by decide))
    · exact False.elim (no_adj 0 2 h0 hx (by decide))
    · exact False.elim (no_adj 0 3 h0 hx (by decide))
    · exact False.elim (no_adj 0 4 h0 hx (by decide))
  · by_cases h1 : (1 : Fin 5) ∈ J
    · refine Or.inr (Or.inl fun x hx ↦ ?_)
      fin_cases x
      · exact absurd hx h0
      · simp
      · exact False.elim (no_adj 1 2 h1 hx (by decide))
      · exact False.elim (no_adj 1 3 h1 hx (by decide))
      · simp
    · by_cases h2 : (2 : Fin 5) ∈ J
      · refine Or.inr (Or.inr (Or.inl fun x hx ↦ ?_))
        fin_cases x
        · exact absurd hx h0
        · exact absurd hx h1
        · simp
        · exact False.elim (no_adj 2 3 h2 hx (by decide))
        · simp
      · refine Or.inr (Or.inr (Or.inr fun x hx ↦ ?_))
        fin_cases x
        · exact absurd hx h0
        · exact absurd hx h1
        · exact absurd hx h2
        · simp
        · simp

/-- The five order-class fibers of `Multiplicative (ZMod (p₁ * p₂ * p₃))`. -/
def threePrimesFiberSet (p₁ p₂ p₃ : ℕ) (i : Fin 5) :
    Set (Multiplicative (ZMod (p₁ * p₂ * p₃))) :=
  match i with
  | 0 => {g | orderOf g = 1 ∨ orderOf g = p₁ ∨ orderOf g = p₂ ∨ orderOf g = p₃}
  | 1 => {g | orderOf g = p₁ * p₂}
  | 2 => {g | orderOf g = p₂ * p₃}
  | 3 => {g | orderOf g = p₁ * p₃}
  | 4 => {g | orderOf g = p₁ * p₂ * p₃}

/-- Definitional expansion of `threePrimesFiberSet`. -/
lemma threePrimesFiberSet_def (p₁ p₂ p₃ : ℕ) (i : Fin 5) :
    threePrimesFiberSet p₁ p₂ p₃ i =
      match i with
      | 0 => {g | orderOf g = 1 ∨ orderOf g = p₁ ∨ orderOf g = p₂ ∨ orderOf g = p₃}
      | 1 => {g | orderOf g = p₁ * p₂}
      | 2 => {g | orderOf g = p₂ * p₃}
      | 3 => {g | orderOf g = p₁ * p₃}
      | 4 => {g | orderOf g = p₁ * p₂ * p₃} := rfl

@[simp, grind =] theorem mem_threePrimesFiberSet_zero {p₁ p₂ p₃ : ℕ}
    {g : Multiplicative (ZMod (p₁ * p₂ * p₃))} :
    g ∈ threePrimesFiberSet p₁ p₂ p₃ 0 ↔
      orderOf g = 1 ∨ orderOf g = p₁ ∨ orderOf g = p₂ ∨ orderOf g = p₃ := Iff.rfl

@[simp, grind =] theorem mem_threePrimesFiberSet_one {p₁ p₂ p₃ : ℕ}
    {g : Multiplicative (ZMod (p₁ * p₂ * p₃))} :
    g ∈ threePrimesFiberSet p₁ p₂ p₃ 1 ↔ orderOf g = p₁ * p₂ := Iff.rfl

@[simp, grind =] theorem mem_threePrimesFiberSet_two {p₁ p₂ p₃ : ℕ}
    {g : Multiplicative (ZMod (p₁ * p₂ * p₃))} :
    g ∈ threePrimesFiberSet p₁ p₂ p₃ 2 ↔ orderOf g = p₂ * p₃ := Iff.rfl

@[simp, grind =] theorem mem_threePrimesFiberSet_three {p₁ p₂ p₃ : ℕ}
    {g : Multiplicative (ZMod (p₁ * p₂ * p₃))} :
    g ∈ threePrimesFiberSet p₁ p₂ p₃ 3 ↔ orderOf g = p₁ * p₃ := Iff.rfl

@[simp, grind =] theorem mem_threePrimesFiberSet_four {p₁ p₂ p₃ : ℕ}
    {g : Multiplicative (ZMod (p₁ * p₂ * p₃))} :
    g ∈ threePrimesFiberSet p₁ p₂ p₃ 4 ↔ orderOf g = p₁ * p₂ * p₃ := Iff.rfl

/-- The fiber simple graphs on the five order classes of `Multiplicative (ZMod (p₁ * p₂ * p₃))`:
complete on fiber `0` (orders `1, p₁, p₂, p₃`) and edgeless on fibers `1, 2, 3, 4`. -/
def threePrimesFiberGraph (p₁ p₂ p₃ : ℕ) (i : Fin 5) :
    SimpleGraph (threePrimesFiberSet p₁ p₂ p₃ i) :=
  if i = 0 then ⊤ else ⊥

/-- Definitional expansion of `threePrimesFiberGraph`. -/
lemma threePrimesFiberGraph_def (p₁ p₂ p₃ : ℕ) (i : Fin 5) :
    threePrimesFiberGraph p₁ p₂ p₃ i = if i = 0 then ⊤ else ⊥ := rfl

@[simp, grind =] theorem threePrimesFiberGraph_zero (p₁ p₂ p₃ : ℕ) :
    threePrimesFiberGraph p₁ p₂ p₃ 0 = ⊤ := rfl

@[simp, grind =] theorem threePrimesFiberGraph_of_ne_zero {p₁ p₂ p₃ : ℕ} {i : Fin 5}
    (hi : i ≠ 0) : threePrimesFiberGraph p₁ p₂ p₃ i = ⊥ := by
  simp [threePrimesFiberGraph, hi]

/-- Graph isomorphism between the prime-coprime graph of $\mathbb{Z}_{p_1 p_2 p_3}$ and the
substitution of `threePrimesFiberGraph p₁ p₂ p₃` into `cyclicThreePrimesQuotient`. -/
noncomputable def primeCoprimeGraph_zmod_threePrimes_isoSubst {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃) :
    Group.primeCoprimeGraph (Multiplicative (ZMod (p₁ * p₂ * p₃))) ≃g
      cyclicThreePrimesQuotient.subst (threePrimesFiberGraph p₁ p₂ p₃) := by
  have : NeZero (p₁ * p₂ * p₃) :=
    ⟨mul_ne_zero (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero⟩
  have h1 : p₁ * p₂ < p₁ * p₃ := Nat.mul_lt_mul_of_pos_left h₂₃ hp₁.pos
  have h2 : p₁ * p₃ < p₂ * p₃ := Nat.mul_lt_mul_of_pos_right h₁₂ hp₃.pos
  have h3 : p₂ * p₃ < p₁ * p₂ * p₃ := by
    rw [mul_assoc]; exact lt_mul_of_one_lt_left (mul_pos hp₂.pos hp₃.pos) hp₁.one_lt
  have h4 : 1 < p₁ * p₂ := one_lt_mul_of_lt_of_le hp₁.one_lt hp₂.one_lt.le
  have hp1_12 : p₁ < p₁ * p₂ := lt_mul_of_one_lt_right hp₁.pos hp₂.one_lt
  have hp2_12 : p₂ < p₁ * p₂ := lt_mul_of_one_lt_left hp₂.pos hp₁.one_lt
  have hp3_13 : p₃ < p₁ * p₃ := lt_mul_of_one_lt_left hp₃.pos hp₁.one_lt
  have hnp12 : ¬ (p₁ * p₂).Prime := Nat.not_prime_mul hp₁.ne_one hp₂.ne_one
  have hnp23 : ¬ (p₂ * p₃).Prime := Nat.not_prime_mul hp₂.ne_one hp₃.ne_one
  have hnp13 : ¬ (p₁ * p₃).Prime := Nat.not_prime_mul hp₁.ne_one hp₃.ne_one
  have hnp123 : ¬ (p₁ * p₂ * p₃).Prime := Nat.not_prime_mul h4.ne' hp₃.ne_one
  have hdvd_cases : ∀ {d : ℕ}, d ∣ p₁ * p₂ * p₃ →
      d = 1 ∨ d = p₁ ∨ d = p₂ ∨ d = p₃ ∨
        d = p₁ * p₂ ∨ d = p₂ * p₃ ∨ d = p₁ * p₃ ∨ d = p₁ * p₂ * p₃ := by
    intro d hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := Nat.dvd_mul.mp ha
    rcases hp₁.eq_one_or_self_of_dvd a₁ ha₁ with rfl | rfl <;>
      rcases hp₂.eq_one_or_self_of_dvd a₂ ha₂ with rfl | rfl <;>
      rcases hp₃.eq_one_or_self_of_dvd b hb with rfl | rfl <;>
      simp only [one_mul, mul_one, mul_assoc] <;> tauto
  let tag : Multiplicative (ZMod (p₁ * p₂ * p₃)) → Fin 5 := fun g ↦
    if orderOf g = p₁ * p₂ then 1
    else if orderOf g = p₂ * p₃ then 2
    else if orderOf g = p₁ * p₃ then 3
    else if orderOf g = p₁ * p₂ * p₃ then 4
    else 0
  have hmem : ∀ {i : Fin 5} {g : Multiplicative (ZMod (p₁ * p₂ * p₃))},
      g ∈ threePrimesFiberSet p₁ p₂ p₃ i ↔ tag g = i := by
    intro i g
    have hdvd : orderOf g ∣ p₁ * p₂ * p₃ := by simpa [ZMod.card] using orderOf_dvd_card (x := g)
    have htag0 : ∀ {k : ℕ}, orderOf g = k → k ≠ p₁ * p₂ → k ≠ p₂ * p₃ → k ≠ p₁ * p₃ →
        k ≠ p₁ * p₂ * p₃ → tag g = 0 := fun hk ha hb hc hd ↦ by
      dsimp only [tag]; rw [hk]
      split_ifs <;> first | rfl | contradiction
    have hcases : (orderOf g = 1 ∨ orderOf g = p₁ ∨ orderOf g = p₂ ∨ orderOf g = p₃) ∧ tag g = 0 ∨
        (orderOf g = p₁ * p₂ ∧ tag g = 1) ∨ (orderOf g = p₂ * p₃ ∧ tag g = 2) ∨
        (orderOf g = p₁ * p₃ ∧ tag g = 3) ∨ (orderOf g = p₁ * p₂ * p₃ ∧ tag g = 4) := by
      rcases hdvd_cases hdvd with c | c | c | c | c | c | c | c
      · exact Or.inl ⟨Or.inl c, htag0 c (by omega) (by omega) (by omega) (by omega)⟩
      · exact Or.inl ⟨Or.inr (Or.inl c), htag0 c (by omega) (by omega) (by omega) (by omega)⟩
      · exact Or.inl ⟨Or.inr (Or.inr (Or.inl c)),
          htag0 c (by omega) (by omega) (by omega) (by omega)⟩
      · exact Or.inl ⟨Or.inr (Or.inr (Or.inr c)),
          htag0 c (fun e ↦ hnp12 (e ▸ hp₃)) (by omega) (by omega) (by omega)⟩
      · exact Or.inr (Or.inl ⟨c, by dsimp only [tag]; rw [c]; split_ifs <;> first | rfl | omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨c, by
          dsimp only [tag]; rw [c]; split_ifs <;> first | rfl | omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, by
          dsimp only [tag]; rw [c]; split_ifs <;> first | rfl | omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, by
          dsimp only [tag]; rw [c]; split_ifs <;> first | rfl | omega⟩)))
    have hnotP : ∀ {k : ℕ}, k = p₁ * p₂ ∨ k = p₂ * p₃ ∨ k = p₁ * p₃ ∨ k = p₁ * p₂ * p₃ →
        ¬ (k = 1 ∨ k = p₁ ∨ k = p₂ ∨ k = p₃) := by
      rintro k (rfl | rfl | rfl | rfl) (h | h | h | h) <;>
        first | omega | exact hnp12 (h.symm ▸ hp₃)
    rcases hcases with ⟨ho, ht⟩ | ⟨ho, ht⟩ | ⟨ho, ht⟩ | ⟨ho, ht⟩ | ⟨ho, ht⟩ <;> rw [ht] <;>
      fin_cases i <;>
      dsimp only [threePrimesFiberSet] <;>
      rw [Set.mem_ofPred_eq] <;>
      first
      | exact iff_of_true ho rfl
      | exact iff_of_false (fun h ↦ hnotP (Or.inl h) ho) (by decide)
      | exact iff_of_false (fun h ↦ hnotP (Or.inr (Or.inl h)) ho) (by decide)
      | exact iff_of_false (fun h ↦ hnotP (Or.inr (Or.inr (Or.inl h))) ho) (by decide)
      | exact iff_of_false (fun h ↦ hnotP (Or.inr (Or.inr (Or.inr h))) ho) (by decide)
      | exact iff_of_false (fun h ↦ hnotP (Or.inl ho) h) (by decide)
      | exact iff_of_false (fun h ↦ hnotP (Or.inr (Or.inl ho)) h) (by decide)
      | exact iff_of_false (fun h ↦ hnotP (Or.inr (Or.inr (Or.inl ho))) h) (by decide)
      | exact iff_of_false (fun h ↦ hnotP (Or.inr (Or.inr (Or.inr ho))) h) (by decide)
      | exact iff_of_false (fun h ↦ by rw [ho] at h; omega) (by decide)
  have hmemP : ∀ {g : Multiplicative (ZMod (p₁ * p₂ * p₃))},
      g ∈ threePrimesFiberSet p₁ p₂ p₃ 0 →
      g ∈ Group.primeIdentitySet (Multiplicative (ZMod (p₁ * p₂ * p₃))) := by
    rintro g (h | h | h | h)
    · exact Group.mem_primeIdentitySet_iff.mpr (Or.inl h)
    · exact Group.mem_primeIdentitySet_iff.mpr (Or.inr (h.symm ▸ hp₁))
    · exact Group.mem_primeIdentitySet_iff.mpr (Or.inr (h.symm ▸ hp₂))
    · exact Group.mem_primeIdentitySet_iff.mpr (Or.inr (h.symm ▸ hp₃))
  refine isoSubstOfPartition _ cyclicThreePrimesQuotient (threePrimesFiberSet p₁ p₂ p₃)
    tag hmem (threePrimesFiberGraph p₁ p₂ p₃) ?_ ?_
  · intro i u v
    have not_adj : ∀ {d : ℕ}, Nat.gcd (orderOf u.1) (orderOf v.1) = d → d ≠ 1 → ¬ d.Prime →
        ¬ (Group.primeCoprimeGraph (Multiplicative (ZMod (p₁ * p₂ * p₃)))).Adj u.1 v.1 :=
      fun hgcd hd1 hdnp hadj ↦ by
        rw [Group.primeCoprimeGraph_adj, hgcd] at hadj; exact hadj.2.elim hd1 hdnp
    match i, u, v with
    | 0, u, v =>
      rw [threePrimesFiberGraph_zero, SimpleGraph.top_adj]
      exact ⟨fun hadj ↦ Subtype.coe_ne_coe.mp hadj.ne,
        fun hne ↦ Group.isUniversal_of_mem_primeIdentitySet (hmemP u.2)
          (Subtype.coe_ne_coe.mpr hne)⟩
    | 1, u, v =>
      rw [threePrimesFiberGraph_of_ne_zero (by decide), SimpleGraph.bot_adj]
      exact iff_of_false (not_adj (by rw [u.2, v.2, Nat.gcd_self]) h4.ne' hnp12) id
    | 2, u, v =>
      rw [threePrimesFiberGraph_of_ne_zero (by decide), SimpleGraph.bot_adj]
      exact iff_of_false (not_adj (by rw [u.2, v.2, Nat.gcd_self]) (by omega) hnp23) id
    | 3, u, v =>
      rw [threePrimesFiberGraph_of_ne_zero (by decide), SimpleGraph.bot_adj]
      exact iff_of_false (not_adj (by rw [u.2, v.2, Nat.gcd_self]) (by omega) hnp13) id
    | 4, u, v =>
      rw [threePrimesFiberGraph_of_ne_zero (by decide), SimpleGraph.bot_adj]
      exact iff_of_false (not_adj (by rw [u.2, v.2, Nat.gcd_self]) (by omega) hnp123) id
  · intro u v huv
    wlog hlt : tag u < tag v generalizing u v
    · exact (SimpleGraph.adj_comm _ _ _).trans
        ((this huv.symm (lt_of_le_of_ne (not_lt.mp hlt) huv.symm)).trans
          (SimpleGraph.adj_comm _ _ _))
    have hne_uv : u ≠ v := fun h ↦ huv (congrArg tag h)
    have hc12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr h₁₂.ne
    have hc23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr h₂₃.ne
    have hc13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (h₁₂.trans h₂₃).ne
    have adj_prime : ∀ {d : ℕ}, d.Prime → Nat.gcd (orderOf u) (orderOf v) = d →
        (Group.primeCoprimeGraph (Multiplicative (ZMod (p₁ * p₂ * p₃)))).Adj u v :=
      fun hd hgcd ↦ Group.primeCoprimeGraph_adj.mpr ⟨hne_uv, Or.inr (hgcd ▸ hd)⟩
    have not_adj : ∀ {d : ℕ}, Nat.gcd (orderOf u) (orderOf v) = d → d ≠ 1 → ¬ d.Prime →
        ¬ (Group.primeCoprimeGraph (Multiplicative (ZMod (p₁ * p₂ * p₃)))).Adj u v :=
      fun hgcd hd1 hdnp hadj ↦ by
        rw [Group.primeCoprimeGraph_adj, hgcd] at hadj; exact hadj.2.elim hd1 hdnp
    by_cases hu0 : tag u = 0
    · rw [hu0]
      exact iff_of_true (Group.isUniversal_of_mem_primeIdentitySet
        (hmemP (hmem.mpr hu0)) hne_uv) ⟨by simpa [hu0] using huv, Or.inl rfl⟩
    · by_cases hv4 : tag v = 4
      · have hv_ord : orderOf v = p₁ * p₂ * p₃ := hmem.mpr hv4
        have hu_dvd : orderOf u ∣ orderOf v := by
          rw [hv_ord]; simpa [ZMod.card] using orderOf_dvd_card (x := u)
        have hcomp : orderOf u ≠ 1 ∧ ¬ (orderOf u).Prime := by
          rcases hdvd_cases (hv_ord ▸ hu_dvd) with c | c | c | c | c | c | c | c
          · exact absurd (hmem.mp (Or.inl c)) hu0
          · exact absurd (hmem.mp (Or.inr (Or.inl c))) hu0
          · exact absurd (hmem.mp (Or.inr (Or.inr (Or.inl c)))) hu0
          · exact absurd (hmem.mp (Or.inr (Or.inr (Or.inr c)))) hu0
          · exact ⟨by omega, c.symm ▸ hnp12⟩
          · exact ⟨by omega, c.symm ▸ hnp23⟩
          · exact ⟨by omega, c.symm ▸ hnp13⟩
          · exact ⟨by omega, c.symm ▸ hnp123⟩
        exact iff_of_false (not_adj (Nat.gcd_eq_left hu_dvd) hcomp.1 hcomp.2) fun hadj ↦ by
          rw [cyclicThreePrimesQuotient_adj, hv4] at hadj
          exact hadj.2.elim hu0 (Or.elim · (by decide) (·.2 rfl))
      · obtain ⟨i, hi⟩ : ∃ i, tag u = i := ⟨_, rfl⟩
        obtain ⟨j, hj⟩ : ∃ j, tag v = j := ⟨_, rfl⟩
        rw [hi] at hlt hu0 ⊢
        rw [hj] at hlt hv4 ⊢
        fin_cases i <;> fin_cases j <;> dsimp only at hlt hu0 hv4 ⊢ <;>
          try first | exact absurd rfl hu0 | exact absurd rfl hv4 | exact absurd hlt (by decide)
        · exact iff_of_true (adj_prime hp₂ (by
            rw [hmem.mpr hi, hmem.mpr hj, mul_comm p₁ p₂, Nat.gcd_mul_left, hc13.gcd_eq_one,
              mul_one])) (by decide)
        · exact iff_of_true (adj_prime hp₁ (by
            rw [hmem.mpr hi, hmem.mpr hj, Nat.gcd_mul_left, hc23.gcd_eq_one, mul_one]))
            (by decide)
        · exact iff_of_true (adj_prime hp₃ (by
            rw [hmem.mpr hi, hmem.mpr hj, mul_comm p₂ p₃, mul_comm p₁ p₃, Nat.gcd_mul_left,
              hc12.symm.gcd_eq_one, mul_one])) (by decide)

@[simp, grind =]
theorem primeCoprimeGraph_zmod_threePrimes_isoSubst_symm_apply {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃)
    (x : Σ i : Fin 5, threePrimesFiberSet p₁ p₂ p₃ i) :
    (primeCoprimeGraph_zmod_threePrimes_isoSubst hp₁ hp₂ hp₃ h₁₂ h₂₃).symm x = x.2.1 := rfl

private lemma natCard_orderOf_eq_zmod {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Nat.card {g : Multiplicative (ZMod n) | orderOf g = d} = Nat.totient d := by
  classical
  have hcard : Nat.card {g : Multiplicative (ZMod n) | orderOf g = d} =
      (Finset.univ.filter fun g : Multiplicative (ZMod n) ↦ orderOf g = d).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    exact congrArg Finset.card (Finset.ext fun g ↦ by simp)
  rw [hcard]
  exact IsCyclic.card_orderOf_eq_totient (α := Multiplicative (ZMod n))
    (by simpa [ZMod.card] using hd)

/-- For primes `p₁ < p₂ < p₃`, the independence number of the prime-coprime graph of
$\mathbb{Z}_{p_1 p_2 p_3}$ is `p₁ * (p₂ - 1) * (p₃ - 1)`. -/
theorem indepNum_primeCoprimeGraph_zmod_threePrimes {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (h₁₂ : p₁ < p₂) (h₂₃ : p₂ < p₃) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod (p₁ * p₂ * p₃)))).indepNum =
      p₁ * (p₂ - 1) * (p₃ - 1) := by
  classical
  have : NeZero (p₁ * p₂ * p₃) :=
    ⟨mul_ne_zero (mul_ne_zero hp₁.ne_zero hp₂.ne_zero) hp₃.ne_zero⟩
  rw [SimpleGraph.indepNum_congr
    (primeCoprimeGraph_zmod_threePrimes_isoSubst hp₁ hp₂ hp₃ h₁₂ h₂₃), indepNum_subst]
  have hc12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr h₁₂.ne
  have hc23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr h₂₃.ne
  have hc13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr (h₁₂.trans h₂₃).ne
  have h0_ne : Nonempty (threePrimesFiberSet p₁ p₂ p₃ 0) :=
    ⟨⟨1, mem_threePrimesFiberSet_zero.mpr (Or.inl orderOf_one)⟩⟩
  have hw0 : (threePrimesFiberGraph p₁ p₂ p₃ 0).indepNum = 1 := by
    rw [threePrimesFiberGraph_zero, SimpleGraph.indepNum_top_of_nonempty]
  have hw_bot : ∀ {i : Fin 5} {d : ℕ}, i ≠ 0 →
      threePrimesFiberSet p₁ p₂ p₃ i = {g | orderOf g = d} → d ∣ p₁ * p₂ * p₃ →
      (threePrimesFiberGraph p₁ p₂ p₃ i).indepNum = Nat.totient d := fun hi hset hd ↦ by
    rw [threePrimesFiberGraph_of_ne_zero hi, SimpleGraph.indepNum_bot, hset]
    exact natCard_orderOf_eq_zmod hd
  have hw1 : (threePrimesFiberGraph p₁ p₂ p₃ 1).indepNum = (p₁ - 1) * (p₂ - 1) := by
    rw [hw_bot (by decide) rfl (dvd_mul_right _ _), Nat.totient_mul hc12,
      Nat.totient_prime hp₁, Nat.totient_prime hp₂]
  have hw2 : (threePrimesFiberGraph p₁ p₂ p₃ 2).indepNum = (p₂ - 1) * (p₃ - 1) := by
    rw [hw_bot (by decide) rfl (by rw [mul_assoc]; exact dvd_mul_left _ _),
      Nat.totient_mul hc23, Nat.totient_prime hp₂, Nat.totient_prime hp₃]
  have hw3 : (threePrimesFiberGraph p₁ p₂ p₃ 3).indepNum = (p₁ - 1) * (p₃ - 1) := by
    rw [hw_bot (by decide) rfl (by rw [mul_right_comm]; exact dvd_mul_right _ _),
      Nat.totient_mul hc13, Nat.totient_prime hp₁, Nat.totient_prime hp₃]
  have hw4 : (threePrimesFiberGraph p₁ p₂ p₃ 4).indepNum =
      (p₁ - 1) * (p₂ - 1) * (p₃ - 1) := by
    rw [hw_bot (by decide) rfl dvd_rfl, Nat.totient_mul (hc13.mul_left hc23),
      Nat.totient_mul hc12, Nat.totient_prime hp₁, Nat.totient_prime hp₂, Nat.totient_prime hp₃]
  have h0_le : 1 ≤ p₁ * (p₂ - 1) * (p₃ - 1) := by
    have : 1 ≤ p₂ - 1 := by have := hp₂.two_le; omega
    have : 1 ≤ p₃ - 1 := by have := hp₃.two_le; omega
    nlinarith [hp₁.pos]
  have h13_le : (p₁ - 1) * p₃ ≤ p₁ * (p₃ - 1) := by
    zify [hp₁.pos, hp₃.pos]; nlinarith
  have h12_le : (p₁ - 1) * p₂ ≤ p₁ * (p₂ - 1) := by
    zify [hp₁.pos, hp₂.pos]; nlinarith
  have h14_le : (p₁ - 1) * (p₂ - 1) + (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ≤
      p₁ * (p₂ - 1) * (p₃ - 1) := by
    have hadd3 : 1 + (p₃ - 1) = p₃ := by have := hp₃.pos; omega
    calc (p₁ - 1) * (p₂ - 1) + (p₁ - 1) * (p₂ - 1) * (p₃ - 1)
        = (p₁ - 1) * (1 + (p₃ - 1)) * (p₂ - 1) := by ring
      _ = (p₁ - 1) * p₃ * (p₂ - 1) := by rw [hadd3]
      _ ≤ p₁ * (p₃ - 1) * (p₂ - 1) := Nat.mul_le_mul_right _ h13_le
      _ = p₁ * (p₂ - 1) * (p₃ - 1) := by ring
  have h24_eq : (p₂ - 1) * (p₃ - 1) + (p₁ - 1) * (p₂ - 1) * (p₃ - 1) =
      p₁ * (p₂ - 1) * (p₃ - 1) := by
    have hadd1 : 1 + (p₁ - 1) = p₁ := by have := hp₁.pos; omega
    calc (p₂ - 1) * (p₃ - 1) + (p₁ - 1) * (p₂ - 1) * (p₃ - 1)
        = (1 + (p₁ - 1)) * (p₂ - 1) * (p₃ - 1) := by ring
      _ = p₁ * (p₂ - 1) * (p₃ - 1) := by rw [hadd1]
  have h34_le : (p₁ - 1) * (p₃ - 1) + (p₁ - 1) * (p₂ - 1) * (p₃ - 1) ≤
      p₁ * (p₂ - 1) * (p₃ - 1) := by
    have hadd2 : 1 + (p₂ - 1) = p₂ := by have := hp₂.pos; omega
    calc (p₁ - 1) * (p₃ - 1) + (p₁ - 1) * (p₂ - 1) * (p₃ - 1)
        = (p₁ - 1) * (1 + (p₂ - 1)) * (p₃ - 1) := by ring
      _ = (p₁ - 1) * p₂ * (p₃ - 1) := by rw [hadd2]
      _ ≤ p₁ * (p₂ - 1) * (p₃ - 1) := Nat.mul_le_mul_right _ h12_le
  refine le_antisymm (Finset.sup_le fun J hJ ↦ ?_) ?_
  · have hJ_ind : cyclicThreePrimesQuotient.IsIndepSet (J : Set (Fin 5)) :=
      (Finset.mem_filter.mp hJ).2
    let w : Fin 5 → ℕ := fun i ↦ (threePrimesFiberGraph p₁ p₂ p₃ i).indepNum
    rcases cyclicThreePrimesQuotient_isIndepSet_cases hJ_ind with hsub | hsub | hsub | hsub
    · calc ∑ i ∈ J, w i ≤ ∑ i ∈ ({0} : Finset (Fin 5)), w i := Finset.sum_le_sum_of_subset hsub
        _ = 1 := by dsimp only [w]; rw [Finset.sum_singleton, hw0]
        _ ≤ p₁ * (p₂ - 1) * (p₃ - 1) := h0_le
    · calc ∑ i ∈ J, w i ≤ ∑ i ∈ ({1, 4} : Finset (Fin 5)), w i :=
          Finset.sum_le_sum_of_subset hsub
        _ = (p₁ - 1) * (p₂ - 1) + (p₁ - 1) * (p₂ - 1) * (p₃ - 1) := by
          dsimp only [w]; rw [Finset.sum_pair (by decide), hw1, hw4]
        _ ≤ p₁ * (p₂ - 1) * (p₃ - 1) := h14_le
    · calc ∑ i ∈ J, w i ≤ ∑ i ∈ ({2, 4} : Finset (Fin 5)), w i :=
          Finset.sum_le_sum_of_subset hsub
        _ = (p₂ - 1) * (p₃ - 1) + (p₁ - 1) * (p₂ - 1) * (p₃ - 1) := by
          dsimp only [w]; rw [Finset.sum_pair (by decide), hw2, hw4]
        _ = p₁ * (p₂ - 1) * (p₃ - 1) := h24_eq
    · calc ∑ i ∈ J, w i ≤ ∑ i ∈ ({3, 4} : Finset (Fin 5)), w i :=
          Finset.sum_le_sum_of_subset hsub
        _ = (p₁ - 1) * (p₃ - 1) + (p₁ - 1) * (p₂ - 1) * (p₃ - 1) := by
          dsimp only [w]; rw [Finset.sum_pair (by decide), hw3, hw4]
        _ ≤ p₁ * (p₂ - 1) * (p₃ - 1) := h34_le
  · have h24_ind :
        cyclicThreePrimesQuotient.IsIndepSet (({2, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro a ha b hb _ hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        exact absurd hadj (by decide)
    have h24_mem : ({2, 4} : Finset (Fin 5)) ∈
        Finset.univ.powerset.filter fun K : Finset (Fin 5) ↦
          cyclicThreePrimesQuotient.IsIndepSet (K : Set (Fin 5)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h24_ind⟩
    refine le_trans ?_ (Finset.le_sup
      (f := fun K : Finset (Fin 5) ↦ ∑ i ∈ K, (threePrimesFiberGraph p₁ p₂ p₃ i).indepNum)
      h24_mem)
    rw [Finset.sum_pair (by decide), hw2, hw4, h24_eq]

end ThreePrimes

/-! ### Non-Degenerate Witnesses -/

section Witnesses

/-- Witness for `n = 3^2`: `α(Θ(ℤ_9)) = 9 - 3 = 6`. -/
theorem indepNum_primeCoprimeGraph_zmod_nine :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 9))).indepNum = 6 := by
  simpa using indepNum_primeCoprimeGraph_zmod_primePow (p := 3) (m := 2) (by decide) le_rfl

/-- Witness for `n = 3^3`: `α(Θ(ℤ_27)) = 27 - 3 = 24`. -/
theorem indepNum_primeCoprimeGraph_zmod_twentySeven :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 27))).indepNum = 24 := by
  simpa using indepNum_primeCoprimeGraph_zmod_primePow (p := 3) (m := 3) (by decide) (by decide)

/-- Witness for `n = 3 * 5`: `α(Θ(ℤ_15)) = (3 - 1) * (5 - 1) = 8`. -/
theorem indepNum_primeCoprimeGraph_zmod_fifteen :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 15))).indepNum = 8 := by
  simpa using indepNum_primeCoprimeGraph_zmod_mul_primes (p := 3) (q := 5)
    (by decide) (by decide) (by decide)

/-- Witness for `n = 2 * 3 * 5`: `α(Θ(ℤ_30)) = 2 * (3 - 1) * (5 - 1) = 16`. -/
theorem indepNum_primeCoprimeGraph_zmod_thirty :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 30))).indepNum = 16 := by
  simpa using indepNum_primeCoprimeGraph_zmod_threePrimes (p₁ := 2) (p₂ := 3) (p₃ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Edge witnesses on `cyclicThreePrimesQuotient`: `0 ~ 4`, `1 ~ 2`, and `¬ 1 ~ 4`. -/
theorem cyclicThreePrimesQuotient_adj_witnesses :
    cyclicThreePrimesQuotient.Adj 0 4 ∧ cyclicThreePrimesQuotient.Adj 1 2 ∧
      ¬ cyclicThreePrimesQuotient.Adj 1 4 := by
  decide

end Witnesses

end Papers.arxiv_2604_18475
