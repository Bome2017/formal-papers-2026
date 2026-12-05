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
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.ErdosHajnal.Basic
import PaperLib.Combinatorics.SimpleGraph.Kneser
import Papers.arxiv_2604_18475.CyclicSmallPrimes
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independence Number of Prime-Coprime Graphs of Two-Prime Cyclic Groups (`arXiv:2604.18475`)

Exact independence numbers and modular substitution decompositions of
`Group.primeCoprimeGraph (Multiplicative (ZMod n))` for $n = p q^b$ ($p \ne q$, $b \ge 2$) and
$n = p^a q^b$ ($p \ne q$, $a, b \ge 2$), proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_18475.cyclicPrimePrimePowQuotient`, `primePrimePowFiberSet`,
  `primePrimePowFiberGraph`, `primeCoprimeGraph_zmod_primePrimePow_isoSubst`,
  `indepNum_primeCoprimeGraph_zmod_primePrimePow` ($n = p q^b$).
- `Papers.arxiv_2604_18475.cyclicTwoPrimePowsQuotient`, `twoPrimePowsFiberSet`,
  `twoPrimePowsFiberGraph`, `primeCoprimeGraph_zmod_twoPrimePows_isoSubst`,
  `indepNum_primeCoprimeGraph_zmod_twoPrimePows` ($n = p^a q^b$).
- Concrete witnesses for `ZMod 18`, `ZMod 20`, `ZMod 36`, `ZMod 72`, and quotient edges.

## Source correspondence

`p2-rr-sns-arxiv-version.tex` (lines 472–560, Figures 2 and 3):
- Lines 472–509 & Figure 2: $n = p q^b$.
- Lines 514–560 & Figure 3: $n = p^a q^b$.

## Formalization Notes

None for lines 472–560.
-/

public section

namespace Papers.arxiv_2604_18475

open PaperLib

/-! ### Shared Factorization, GCD, and Fiber-Cardinality Lemmas -/

section TwoPrimeArithmetic

private lemma factorization_prime_pow_mul_left {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (r s : ℕ) : (p ^ r * q ^ s).factorization p = r := by
  rw [Nat.factorization_mul (pow_ne_zero r hp.ne_zero) (pow_ne_zero s hq.ne_zero),
    Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, add_zero]

private lemma prime_pow_mul_eq_iff {p q r₁ s₁ r₂ s₂ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : p ^ r₁ * q ^ s₁ = p ^ r₂ * q ^ s₂ ↔ r₁ = r₂ ∧ s₁ = s₂ := by
  have hqr (r s : ℕ) : (p ^ r * q ^ s).factorization q = s :=
    mul_comm (p ^ r) (q ^ s) ▸ factorization_prime_pow_mul_left hq hp hpq.symm s r
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hr, hs⟩ ↦ by rw [hr, hs]⟩
  · simpa [factorization_prime_pow_mul_left hp hq hpq] using congrArg (·.factorization p) h
  · simpa [hqr] using congrArg (·.factorization q) h

private lemma eq_prime_pow_mul_of_dvd {p q a b d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hd : d ∣ p ^ a * q ^ b) :
    d.factorization p ≤ a ∧ d.factorization q ≤ b ∧
      d = p ^ (d.factorization p) * q ^ (d.factorization q) := by
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨r, hra, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
  obtain ⟨s, hsb, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd₂
  have hqr : (p ^ r * q ^ s).factorization q = s :=
    mul_comm (p ^ r) (q ^ s) ▸ factorization_prime_pow_mul_left hq hp hpq.symm s r
  rw [factorization_prime_pow_mul_left hp hq hpq, hqr]; exact ⟨hra, hsb, rfl⟩

private lemma gcd_prime_pow_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (r₁ s₁ r₂ s₂ : ℕ) :
    Nat.gcd (p ^ r₁ * q ^ s₁) (p ^ r₂ * q ^ s₂) = p ^ min r₁ r₂ * q ^ min s₁ s₂ := by
  have hnz (r s : ℕ) : p ^ r * q ^ s ≠ 0 :=
    mul_ne_zero (pow_ne_zero r hp.ne_zero) (pow_ne_zero s hq.ne_zero)
  refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left (hnz r₁ s₁)) (hnz _ _) fun k ↦ ?_
  have hfac (r s : ℕ) : (p ^ r * q ^ s).factorization k =
      (if p = k then r else 0) + (if q = k then s else 0) := by
    rw [Nat.factorization_mul (pow_ne_zero r hp.ne_zero) (pow_ne_zero s hq.ne_zero),
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply]
  rw [Nat.factorization_gcd (hnz r₁ s₁) (hnz r₂ s₂), Finsupp.inf_apply, hfac, hfac, hfac]
  by_cases hpk : p = k
  · subst hpk; simp [hpq.symm]
  · by_cases hqk : q = k
    · subst hqk; simp [hpq]
    · simp [hpk, hqk]

private lemma prime_pow_gt_self {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : p < p ^ k :=
  lt_of_lt_of_le (sq p ▸ lt_mul_of_one_lt_right hp.pos hp.one_lt) (Nat.pow_le_pow_right hp.pos hk)

private lemma prime_pow_mul_eq_one_or_prime_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (x y : ℕ) : (p ^ x * q ^ y = 1 ∨ (p ^ x * q ^ y).Prime) ↔ x + y ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hlt
    rcases (by omega : x ≥ 2 ∨ y ≥ 2 ∨ (x = 1 ∧ y = 1)) with hx | hy | ⟨rfl, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
      have hgt : 1 < p * (p ^ k * q ^ y) := lt_of_lt_of_le hp.one_lt
        (Nat.le_mul_of_pos_right _ (mul_pos (pow_pos hp.pos k) (pow_pos hq.pos y)))
      rw [show p ^ (k + 2) * q ^ y = p * (p * (p ^ k * q ^ y)) by ring] at h
      exact h.elim (one_lt_mul_of_lt_of_le hp.one_lt hgt.le).ne'
        (Nat.not_prime_mul hp.ne_one hgt.ne')
    · obtain ⟨k, rfl⟩ : ∃ k, y = k + 2 := ⟨y - 2, by omega⟩
      have hgt : 1 < q * (p ^ x * q ^ k) := lt_of_lt_of_le hq.one_lt
        (Nat.le_mul_of_pos_right _ (mul_pos (pow_pos hp.pos x) (pow_pos hq.pos k)))
      rw [show p ^ x * q ^ (k + 2) = q * (q * (p ^ x * q ^ k)) by ring] at h
      exact h.elim (one_lt_mul_of_lt_of_le hq.one_lt hgt.le).ne'
        (Nat.not_prime_mul hq.ne_one hgt.ne')
    · rw [pow_one, pow_one] at h
      exact h.elim (one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le).ne'
        (Nat.not_prime_mul hp.ne_one hq.ne_one)
  · rcases (by omega : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr (by simpa using hp)
    · exact Or.inr (by simpa using hq)

private def capTwo (k : ℕ) : Fin 3 := ⟨min 2 k, by omega⟩

private lemma capTwo_eq_iff (k : ℕ) :
    (capTwo k = 0 ↔ k = 0) ∧ (capTwo k = 1 ↔ k = 1) ∧ (capTwo k = 2 ↔ 2 ≤ k) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Fin.ext_iff] <;> change min 2 k = _ ↔ _ <;> omega

private lemma primeCoprimeGraph_zmod_adj_iff {n p q a b : ℕ} (hn : n = p ^ a * q ^ b)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (u v : Multiplicative (ZMod n)) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod n))).Adj u v ↔ u ≠ v ∧
      min (capTwo ((orderOf u).factorization p)).1 (capTwo ((orderOf v).factorization p)).1 +
        min (capTwo ((orderOf u).factorization q)).1
          (capTwo ((orderOf v).factorization q)).1 ≤ 1 := by
  have : NeZero n := ⟨hn ▸ mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)⟩
  have hu := eq_prime_pow_mul_of_dvd hp hq hpq
    (by simpa [ZMod.card, hn] using orderOf_dvd_card (x := u))
  have hv := eq_prime_pow_mul_of_dvd hp hq hpq
    (by simpa [ZMod.card, hn] using orderOf_dvd_card (x := v))
  rw [Group.primeCoprimeGraph_adj]; refine and_congr_right fun _ ↦ ?_
  conv_lhs => rw [hu.2.2, hv.2.2, gcd_prime_pow_mul hp hq hpq]
  rw [prime_pow_mul_eq_one_or_prime_iff hp hq]; simp only [capTwo]; omega

private lemma sum_Icc_totient_prime_pow {q b : ℕ} (hq : q.Prime) (hb : 1 ≤ b) :
    ∑ s ∈ Finset.Icc 2 b, Nat.totient (q ^ s) = q ^ b - q := by
  refine Nat.le_induction (by simp) (fun k hk ih ↦ ?_) b hb
  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih, Nat.totient_prime_pow_succ hq k]
  have hqk : q ≤ q ^ k := by simpa using Nat.pow_le_pow_right hq.pos hk
  have hqk1 : q ≤ q ^ (k + 1) := by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1 ≤ k + 1)
  zify [hqk, hqk1, hq.pos]; ring

private lemma natCard_orderOf_pow_mul_pow {n p q a b : ℕ} (hn : n = p ^ a * q ^ b)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (R S : Finset ℕ) (hR : ∀ r ∈ R, r ≤ a) (hS : ∀ s ∈ S, s ≤ b) :
    Nat.card {g : Multiplicative (ZMod n) | ∃ r ∈ R, ∃ s ∈ S, orderOf g = p ^ r * q ^ s} =
      (∑ r ∈ R, Nat.totient (p ^ r)) * (∑ s ∈ S, Nat.totient (q ^ s)) := by
  classical
  have hn0 : n ≠ 0 := hn ▸ mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)
  have : NeZero n := ⟨hn0⟩
  let pred : ℕ → Prop := fun d ↦ ∃ r ∈ R, ∃ s ∈ S, d = p ^ r * q ^ s
  have hcard : Nat.card {g : Multiplicative (ZMod n) |
        ∃ r ∈ R, ∃ s ∈ S, orderOf g = p ^ r * q ^ s} =
      (Finset.univ.filter fun g : Multiplicative (ZMod n) ↦ pred (orderOf g)).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    exact congrArg Finset.card (Finset.ext fun g ↦ by simp [pred])
  rw [hcard, IsCyclic.card_filter_orderOf_eq_sum_totient (α := Multiplicative (ZMod n)) pred,
    Fintype.card_multiplicative, ZMod.card]
  have hfilt : {d ∈ n.divisors | pred d} =
      (R ×ˢ S).image (fun rs : ℕ × ℕ ↦ p ^ rs.1 * q ^ rs.2) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_product, pred]
    refine ⟨fun ⟨_, r, hr, s, hs, hd⟩ ↦ ⟨(r, s), ⟨hr, hs⟩, hd.symm⟩, ?_⟩
    rintro ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
    exact ⟨⟨hn ▸ mul_dvd_mul (pow_dvd_pow p (hR r hr)) (pow_dvd_pow q (hS s hs)), hn0⟩,
      r, hr, s, hs, rfl⟩
  have hinj : Set.InjOn (fun rs : ℕ × ℕ ↦ p ^ rs.1 * q ^ rs.2) ↑(R ×ˢ S) :=
    fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦
      Prod.ext ((prime_pow_mul_eq_iff hp hq hpq).mp h).1 ((prime_pow_mul_eq_iff hp hq hpq).mp h).2
  rw [hfilt, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
    Nat.totient_mul (((Nat.coprime_primes hp hq).mpr hpq).pow r s)

private lemma mem_powerset_indepSet {n : ℕ} (Q : SimpleGraph (Fin n))
    [DecidablePred fun L : Finset (Fin n) ↦ Q.IsIndepSet (L : Set (Fin n))]
    (K : Finset (Fin n)) (h : ∀ x ∈ K, ∀ y ∈ K, ¬ Q.Adj x y) :
    K ∈ Finset.univ.powerset.filter fun L : Finset (Fin n) ↦ Q.IsIndepSet (L : Set (Fin n)) :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    fun x hx y hy _ hadj ↦ h x hx y hy hadj⟩

private lemma totient_sum_zero (p : ℕ) : ∑ r ∈ ({0} : Finset ℕ), Nat.totient (p ^ r) = 1 := by simp

private lemma totient_sum_one {p : ℕ} (hp : p.Prime) :
    ∑ r ∈ ({1} : Finset ℕ), Nat.totient (p ^ r) = p - 1 := by simp [Nat.totient_prime hp]

private noncomputable def isoSubst_of_capTwo {n p q a b k : ℕ} (hn : n = p ^ a * q ^ b)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (Q : SimpleGraph (Fin (k + 1)))
    (P : Fin (k + 1) → Set (Multiplicative (ZMod n)))
    (F : ∀ i : Fin (k + 1), SimpleGraph (P i))
    (hF0 : F 0 = ⊤) (hFne : ∀ {i : Fin (k + 1)}, i ≠ 0 → F i = ⊥)
    (f : Fin 3 → Fin 3 → Fin (k + 1))
    (hmem : ∀ {i : Fin (k + 1)} {g : Multiplicative (ZMod n)},
      g ∈ P i ↔
        f (capTwo ((orderOf g).factorization p)) (capTwo ((orderOf g).factorization q)) = i)
    (hsame : ∀ u₁ v₁ u₂ v₂ : Fin 3, (u₁.1 ≤ a → u₂.1 ≤ a → f u₁ v₁ = f u₂ v₂ →
      (min u₁.1 u₂.1 + min v₁.1 v₂.1 ≤ 1 ↔ f u₁ v₁ = 0)))
    (hne : ∀ u₁ v₁ u₂ v₂ : Fin 3, (u₁.1 ≤ a → u₂.1 ≤ a → f u₁ v₁ ≠ f u₂ v₂ →
      (min u₁.1 u₂.1 + min v₁.1 v₂.1 ≤ 1 ↔ Q.Adj (f u₁ v₁) (f u₂ v₂)))) :
    Group.primeCoprimeGraph (Multiplicative (ZMod n)) ≃g Q.subst F := by
  have : NeZero n := ⟨hn ▸ mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)⟩
  let tag : Multiplicative (ZMod n) → Fin (k + 1) := fun g ↦
    f (capTwo ((orderOf g).factorization p)) (capTwo ((orderOf g).factorization q))
  have hle (g : Multiplicative (ZMod n)) : (capTwo ((orderOf g).factorization p)).1 ≤ a := by
    have hr := (eq_prime_pow_mul_of_dvd hp hq hpq
      (by simpa [ZMod.card, hn] using orderOf_dvd_card (x := g))).1
    simp only [capTwo]; omega
  refine isoSubstOfPartition _ Q P tag hmem F (fun {i} u v ↦ ?_) (fun {u v} huv ↦ ?_)
  · rw [primeCoprimeGraph_zmod_adj_iff hn hp hq hpq]
    have htu : tag u.1 = i := hmem.mp u.2
    rw [hsame _ _ _ _ (hle u.1) (hle v.1) (htu.trans (hmem.mp v.2).symm)]
    change (u.1 ≠ v.1 ∧ tag u.1 = 0) ↔ (F i).Adj u v
    rw [htu]; by_cases hi : i = 0
    · subst hi; simp [hF0, Subtype.coe_ne_coe]
    · simp [hFne hi, hi]
  · rw [primeCoprimeGraph_zmod_adj_iff hn hp hq hpq, and_iff_right (fun h ↦ huv (congrArg tag h))]
    exact hne _ _ _ _ (hle u) (hle v) huv

end TwoPrimeArithmetic

/-! ### Cyclic Groups of Order `p * q ^ b` -/

section PrimePrimePow

/-- The `4`-vertex quotient graph for $\Theta(\mathbb{Z}_{p q^b})$ ($b \ge 2$): vertex `0` is
universal, `{0, 1, 2}` induces $K_3$, and vertex `3` is adjacent only to `0`. -/
def cyclicPrimePrimePowQuotient : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 3 ∧ j ≠ 3))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `cyclicPrimePrimePowQuotient`. -/
theorem cyclicPrimePrimePowQuotient_def : cyclicPrimePrimePowQuotient =
    { Adj := fun i j ↦ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 3 ∧ j ≠ 3))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

/-- Adjacency characterization of `cyclicPrimePrimePowQuotient`. -/
@[simp, grind =] theorem cyclicPrimePrimePowQuotient_adj {i j : Fin 4} :
    cyclicPrimePrimePowQuotient.Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i ≠ 3 ∧ j ≠ 3)) := by rfl

/-- Decidable adjacency instance for `cyclicPrimePrimePowQuotient`. -/
instance instDecidableRelCyclicPrimePrimePowQuotientAdj :
    DecidableRel cyclicPrimePrimePowQuotient.Adj :=
  fun _ _ ↦ decidable_of_iff' _ cyclicPrimePrimePowQuotient_adj

private lemma cyclicPrimePrimePowQuotient_isIndepSet_cases {J : Finset (Fin 4)}
    (hJ : cyclicPrimePrimePowQuotient.IsIndepSet (J : Set (Fin 4))) :
    J ⊆ {0} ∨ J ⊆ {1, 3} ∨ J ⊆ {2, 3} :=
  (by decide : ∀ J : Finset (Fin 4),
      (∀ x ∈ J, ∀ y ∈ J, ¬ cyclicPrimePrimePowQuotient.Adj x y) →
        J ⊆ {0} ∨ J ⊆ {1, 3} ∨ J ⊆ {2, 3}) J fun _ hx _ hy hadj ↦ hJ hx hy hadj.ne hadj

/-- The four order-class fibers of `Multiplicative (ZMod (p * q ^ b))`. -/
def primePrimePowFiberSet (p q b : ℕ) (i : Fin 4) : Set (Multiplicative (ZMod (p * q ^ b))) :=
  match i with
  | 0 => {g | orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = q}
  | 1 => {g | ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = q ^ s}
  | 2 => {g | orderOf g = p * q}
  | 3 => {g | ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = p * q ^ s}

/-- Definitional expansion of `primePrimePowFiberSet`. -/
theorem primePrimePowFiberSet_def (p q b : ℕ) (i : Fin 4) : primePrimePowFiberSet p q b i =
    match i with
    | 0 => {g | orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = q}
    | 1 => {g | ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = q ^ s}
    | 2 => {g | orderOf g = p * q}
    | 3 => {g | ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = p * q ^ s} := by rfl

/-- Membership characterization for fiber `0` of `primePrimePowFiberSet`. -/
@[simp, grind =] theorem mem_primePrimePowFiberSet_zero {p q b : ℕ}
    {g : Multiplicative (ZMod (p * q ^ b))} :
    g ∈ primePrimePowFiberSet p q b 0 ↔ orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = q := by rfl

/-- Membership characterization for fiber `1` of `primePrimePowFiberSet`. -/
@[simp, grind =] theorem mem_primePrimePowFiberSet_one {p q b : ℕ}
    {g : Multiplicative (ZMod (p * q ^ b))} :
    g ∈ primePrimePowFiberSet p q b 1 ↔ ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = q ^ s := by rfl

/-- Membership characterization for fiber `2` of `primePrimePowFiberSet`. -/
@[simp, grind =] theorem mem_primePrimePowFiberSet_two {p q b : ℕ}
    {g : Multiplicative (ZMod (p * q ^ b))} :
    g ∈ primePrimePowFiberSet p q b 2 ↔ orderOf g = p * q := by rfl

/-- Membership characterization for fiber `3` of `primePrimePowFiberSet`. -/
@[simp, grind =] theorem mem_primePrimePowFiberSet_three {p q b : ℕ}
    {g : Multiplicative (ZMod (p * q ^ b))} :
    g ∈ primePrimePowFiberSet p q b 3 ↔ ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = p * q ^ s := by rfl

/-- The fiber simple graphs on the four order classes of `Multiplicative (ZMod (p * q ^ b))`:
complete on fiber `0` and edgeless on fibers `1, 2, 3`. -/
def primePrimePowFiberGraph (p q b : ℕ) (i : Fin 4) :
    SimpleGraph (primePrimePowFiberSet p q b i) := if i = 0 then ⊤ else ⊥

/-- Definitional expansion of `primePrimePowFiberGraph`. -/
theorem primePrimePowFiberGraph_def (p q b : ℕ) (i : Fin 4) :
    primePrimePowFiberGraph p q b i = if i = 0 then ⊤ else ⊥ := by rfl

/-- Fiber `0` of `primePrimePowFiberGraph` is the complete graph. -/
@[simp, grind =] theorem primePrimePowFiberGraph_zero (p q b : ℕ) :
    primePrimePowFiberGraph p q b 0 = ⊤ := by rfl

/-- Every nonzero fiber of `primePrimePowFiberGraph` is the edgeless graph. -/
@[simp, grind =] theorem primePrimePowFiberGraph_of_ne_zero {p q b : ℕ} {i : Fin 4}
    (hi : i ≠ 0) : primePrimePowFiberGraph p q b i = ⊥ := by simp [primePrimePowFiberGraph, hi]

private def primePrimePowTagAux (u v : Fin 3) : Fin 4 :=
  match u, v with | 0, 2 => 1 | 1, 1 => 2 | 1, 2 => 3 | _, _ => 0

private lemma primePrimePowTagAux_eq_iff {r s : ℕ} (hr : r ≤ 1) (j : Fin 4) :
    primePrimePowTagAux (capTwo r) (capTwo s) = j ↔
      match j with
      | 0 => (r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1)
      | 1 => r = 0 ∧ 2 ≤ s | 2 => r = 1 ∧ s = 1 | 3 => r = 1 ∧ 2 ≤ s := by
  have hdec (u v : Fin 3) (hu : u.1 ≤ 1) (j : Fin 4) : primePrimePowTagAux u v = j ↔
      match j with
      | 0 => (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1)
      | 1 => u = 0 ∧ v = 2 | 2 => u = 1 ∧ v = 1 | 3 => u = 1 ∧ v = 2 := by
    fin_cases u <;> fin_cases v <;> fin_cases j <;> simp_all [primePrimePowTagAux]
  rw [hdec _ _ (by simp only [capTwo]; omega)]
  fin_cases j <;> simp [(capTwo_eq_iff _).1, (capTwo_eq_iff _).2.1, (capTwo_eq_iff _).2.2]

/-- Graph isomorphism between the prime-coprime graph of $\mathbb{Z}_{p q^b}$ and the
substitution of `primePrimePowFiberGraph p q b` into `cyclicPrimePrimePowQuotient`. -/
noncomputable def primeCoprimeGraph_zmod_primePrimePow_isoSubst {p q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Group.primeCoprimeGraph (Multiplicative (ZMod (p * q ^ b))) ≃g
      cyclicPrimePrimePowQuotient.subst (primePrimePowFiberGraph p q b) := by
  have hn : p * q ^ b = p ^ 1 * q ^ b := (pow_one p).symm ▸ rfl
  have : NeZero (p * q ^ b) := ⟨mul_ne_zero hp.ne_zero (pow_ne_zero b hq.ne_zero)⟩
  refine isoSubst_of_capTwo hn hp hq hpq cyclicPrimePrimePowQuotient (primePrimePowFiberSet p q b)
    (primePrimePowFiberGraph p q b) rfl (fun hi ↦ primePrimePowFiberGraph_of_ne_zero hi)
    primePrimePowTagAux (fun {i g} ↦ ?_) (by decide) (by decide)
  obtain ⟨hr, hs, hord⟩ := eq_prime_pow_mul_of_dvd hp hq hpq
    (by simpa [ZMod.card, hn] using orderOf_dvd_card (x := g))
  rw [primePrimePowTagAux_eq_iff hr i]
  generalize (orderOf g).factorization p = r, (orderOf g).factorization q = s at hr hs hord ⊢
  have heq (r' s' : ℕ) : orderOf g = p ^ r' * q ^ s' ↔ r = r' ∧ s = s' := by
    rw [hord, prime_pow_mul_eq_iff hp hq hpq]
  fin_cases i
  · change (orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = q) ↔ _
    rw [show (orderOf g = 1 ↔ r = 0 ∧ s = 0) by simpa using heq 0 0,
      show (orderOf g = p ↔ r = 1 ∧ s = 0) by simpa using heq 1 0,
      show (orderOf g = q ↔ r = 0 ∧ s = 1) by simpa using heq 0 1]
  · change (∃ s' : ℕ, 2 ≤ s' ∧ s' ≤ b ∧ orderOf g = q ^ s') ↔ r = 0 ∧ 2 ≤ s
    exact ⟨fun ⟨s', hs2, _, hqs⟩ ↦ let ⟨hr0, hs'⟩ := (heq 0 s').mp (by simpa using hqs);
      ⟨hr0, hs' ▸ hs2⟩, fun ⟨hr0, hs2⟩ ↦ ⟨s, hs2, hs, by simpa [hr0] using hord⟩⟩
  · change orderOf g = p * q ↔ r = 1 ∧ s = 1; simpa using heq 1 1
  · change (∃ s' : ℕ, 2 ≤ s' ∧ s' ≤ b ∧ orderOf g = p * q ^ s') ↔ r = 1 ∧ 2 ≤ s
    exact ⟨fun ⟨s', hs2, _, hpqs⟩ ↦ let ⟨hr1, hs'⟩ := (heq 1 s').mp (by simpa using hpqs);
      ⟨hr1, hs' ▸ hs2⟩, fun ⟨hr1, hs2⟩ ↦ ⟨s, hs2, hs, by simpa [hr1] using hord⟩⟩

/-- Unfolding the inverse of `primeCoprimeGraph_zmod_primePrimePow_isoSubst`. -/
@[simp, grind =] theorem primeCoprimeGraph_zmod_primePrimePow_isoSubst_symm_apply {p q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x : Σ i : Fin 4, primePrimePowFiberSet p q b i) :
    (primeCoprimeGraph_zmod_primePrimePow_isoSubst hp hq hpq).symm x = x.2.1 := by rfl

/-- For distinct primes `p ≠ q` and `b ≥ 2`, the independence number of the prime-coprime graph
of $\mathbb{Z}_{p q^b}$ is `p * q ^ b - min (p * q) (q ^ b + p - 1)`. -/
theorem indepNum_primeCoprimeGraph_zmod_primePrimePow {p q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 2 ≤ b) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod (p * q ^ b)))).indepNum =
      p * q ^ b - min (p * q) (q ^ b + p - 1) := by
  classical
  have hn : p * q ^ b = p ^ 1 * q ^ b := (pow_one p).symm ▸ rfl
  have : NeZero (p * q ^ b) := ⟨mul_ne_zero hp.ne_zero (pow_ne_zero b hq.ne_zero)⟩
  rw [SimpleGraph.indepNum_congr (primeCoprimeGraph_zmod_primePrimePow_isoSubst hp hq hpq),
    indepNum_subst]
  have h0_ne : Nonempty (primePrimePowFiberSet p q b 0) :=
    ⟨⟨1, mem_primePrimePowFiberSet_zero.mpr (Or.inl orderOf_one)⟩⟩
  have hw0 : (primePrimePowFiberGraph p q b 0).indepNum = 1 := by
    rw [primePrimePowFiberGraph_zero, SimpleGraph.indepNum_top_of_nonempty]
  have hrect (i : Fin 4) (R S : Finset ℕ) (hi : i ≠ 0) (hR : ∀ r ∈ R, r ≤ 1)
      (hS : ∀ s ∈ S, s ≤ b)
      (h : primePrimePowFiberSet p q b i = {g | ∃ r ∈ R, ∃ s ∈ S, orderOf g = p ^ r * q ^ s}) :
      (primePrimePowFiberGraph p q b i).indepNum =
        (∑ r ∈ R, Nat.totient (p ^ r)) * (∑ s ∈ S, Nat.totient (q ^ s)) := by
    rw [primePrimePowFiberGraph_of_ne_zero hi, SimpleGraph.indepNum_bot, h]
    exact natCard_orderOf_pow_mul_pow hn hp hq hpq R S hR hS
  have hIcc_b : ∀ s ∈ Finset.Icc 2 b, s ≤ b := fun _ hs ↦ (Finset.mem_Icc.mp hs).2
  have hw1 : (primePrimePowFiberGraph p q b 1).indepNum = q ^ b - q := by
    rw [hrect 1 {0} (Finset.Icc 2 b) (by decide) (by simp) hIcc_b (by ext; simp [Finset.mem_Icc,
      and_assoc]), totient_sum_zero, one_mul, sum_Icc_totient_prime_pow hq (by omega)]
  have hw2 : (primePrimePowFiberGraph p q b 2).indepNum = (p - 1) * (q - 1) := by
    rw [hrect 2 {1} {1} (by decide) (by simp) (by simp; omega) (by ext; simp),
      totient_sum_one hp, totient_sum_one hq]
  have hw3 : (primePrimePowFiberGraph p q b 3).indepNum = (p - 1) * (q ^ b - q) := by
    rw [hrect 3 {1} (Finset.Icc 2 b) (by decide) (by simp) hIcc_b (by ext; simp [Finset.mem_Icc,
      and_assoc]), totient_sum_one hp, sum_Icc_totient_prime_pow hq (by omega)]
  have hqb_gt : q < q ^ b := prime_pow_gt_self hq hb
  have hpq_le : p * q ≤ p * q ^ b := Nat.mul_le_mul_left p hqb_gt.le
  have hsum_le : q ^ b + p - 1 ≤ p * q ^ b := by
    have h1 : 2 * p ≤ p * q ^ b :=
      Nat.mul_comm 2 p ▸ Nat.mul_le_mul_left p (by linarith [hq.two_le, hqb_gt])
    have h2 : 2 * q ^ b ≤ p * q ^ b := Nat.mul_le_mul_right _ hp.two_le
    omega
  have h0_le : 1 ≤ p * q ^ b - min (p * q) (q ^ b + p - 1) := by
    have : p * q + 1 ≤ p * q ^ b := by nlinarith [hp.two_le, hqb_gt]
    exact (by omega : 1 ≤ p * q ^ b - p * q).trans (Nat.sub_le_sub_left (min_le_left _ _) _)
  let w : Fin 4 → ℕ := fun i ↦ (primePrimePowFiberGraph p q b i).indepNum
  have hw13 : ∑ i ∈ ({1, 3} : Finset (Fin 4)), w i = p * q ^ b - p * q := by
    dsimp only [w]; rw [Finset.sum_pair (by decide), hw1, hw3]
    zify [hqb_gt.le, hp.pos, hpq_le]; ring
  have hw23 : ∑ i ∈ ({2, 3} : Finset (Fin 4)), w i = p * q ^ b - (q ^ b + p - 1) := by
    dsimp only [w]; rw [Finset.sum_pair (by decide), hw2, hw3]
    zify [hp.pos, hq.pos, hqb_gt.le, show 1 ≤ q ^ b + p by omega, hsum_le]; ring
  refine le_antisymm (Finset.sup_le fun J hJ ↦ ?_) ?_
  · rcases cyclicPrimePrimePowQuotient_isIndepSet_cases (Finset.mem_filter.mp hJ).2 with h | h | h
    · exact (Finset.sum_le_sum_of_subset h).trans (by rw [Finset.sum_singleton]; exact hw0 ▸ h0_le)
    · exact (Finset.sum_le_sum_of_subset h).trans (hw13 ▸ Nat.sub_le_sub_left (min_le_left _ _) _)
    · exact (Finset.sum_le_sum_of_subset h).trans (hw23 ▸ Nat.sub_le_sub_left (min_le_right _ _) _)
  · rcases min_choice (p * q) (q ^ b + p - 1) with hmin | hmin
    · rw [hmin, ← hw13]
      exact Finset.le_sup (f := fun K : Finset (Fin 4) ↦ ∑ i ∈ K, w i)
        (mem_powerset_indepSet _ {1, 3} (by decide))
    · rw [hmin, ← hw23]
      exact Finset.le_sup (f := fun K : Finset (Fin 4) ↦ ∑ i ∈ K, w i)
        (mem_powerset_indepSet _ {2, 3} (by decide))

end PrimePrimePow

/-! ### Cyclic Groups of Order `p ^ a * q ^ b` -/

section TwoPrimePows

/-- The `7`-vertex quotient graph for $\Theta(\mathbb{Z}_{p^a q^b})$ ($a, b \ge 2$): vertex `0`
is universal, `{0, 1, 2, 3}` induces $K_4$, `4` is adjacent to `0, 2`, `5` is adjacent to `0, 1`,
and `6` is adjacent only to `0`. -/
def cyclicTwoPrimePowsQuotient : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i.1 ≤ 3 ∧ j.1 ≤ 3) ∨
    (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `cyclicTwoPrimePowsQuotient`. -/
theorem cyclicTwoPrimePowsQuotient_def : cyclicTwoPrimePowsQuotient =
    { Adj := fun i j ↦ i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i.1 ≤ 3 ∧ j.1 ≤ 3) ∨
        (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by rfl

/-- Adjacency characterization of `cyclicTwoPrimePowsQuotient`. -/
@[simp, grind =] theorem cyclicTwoPrimePowsQuotient_adj {i j : Fin 7} :
    cyclicTwoPrimePowsQuotient.Adj i j ↔
      i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i.1 ≤ 3 ∧ j.1 ≤ 3) ∨
        (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1)) := by rfl

/-- Decidable adjacency instance for `cyclicTwoPrimePowsQuotient`. -/
instance instDecidableRelCyclicTwoPrimePowsQuotientAdj :
    DecidableRel cyclicTwoPrimePowsQuotient.Adj :=
  fun _ _ ↦ decidable_of_iff' _ cyclicTwoPrimePowsQuotient_adj

private lemma cyclicTwoPrimePowsQuotient_isIndepSet_cases {J : Finset (Fin 7)}
    (hJ : cyclicTwoPrimePowsQuotient.IsIndepSet (J : Set (Fin 7))) :
    J ⊆ {0} ∨ J ⊆ {1, 4, 6} ∨ J ⊆ {2, 5, 6} ∨ J ⊆ {3, 4, 5, 6} := by
  have no_adj (a : Fin 7) (ha : a ∈ J) (x : Fin 7) (hx : x ∈ J)
      (hadj : cyclicTwoPrimePowsQuotient.Adj a x) : False := hJ ha hx hadj.ne hadj
  by_cases h0 : (0 : Fin 7) ∈ J
  · exact Or.inl fun x hx ↦ Finset.mem_singleton.mpr (by_contra fun hne ↦
      no_adj 0 h0 x hx ((by decide : ∀ x : Fin 7, x ≠ 0 → cyclicTwoPrimePowsQuotient.Adj 0 x)
        x hne))
  · by_cases h1 : (1 : Fin 7) ∈ J
    · refine Or.inr (Or.inl fun x hx ↦ by_contra fun hnot ↦ ?_)
      exact (eq_or_ne x 0).elim (fun e ↦ h0 (e ▸ hx)) fun hx0 ↦
        no_adj 1 h1 x hx ((by decide : ∀ x : Fin 7, x ≠ 0 → x ∉ ({1, 4, 6} : Finset (Fin 7)) →
          cyclicTwoPrimePowsQuotient.Adj 1 x) x hx0 hnot)
    · by_cases h2 : (2 : Fin 7) ∈ J
      · refine Or.inr (Or.inr (Or.inl fun x hx ↦ by_contra fun hnot ↦ ?_))
        exact (eq_or_ne x 0).elim (fun e ↦ h0 (e ▸ hx)) fun hx0 ↦
          (eq_or_ne x 1).elim (fun e ↦ h1 (e ▸ hx)) fun hx1 ↦
            no_adj 2 h2 x hx ((by decide : ∀ x : Fin 7, x ≠ 0 → x ≠ 1 →
              x ∉ ({2, 5, 6} : Finset (Fin 7)) → cyclicTwoPrimePowsQuotient.Adj 2 x)
              x hx0 hx1 hnot)
      · refine Or.inr (Or.inr (Or.inr fun x hx ↦ by_contra fun hnot ↦ ?_))
        exact (by decide : ∀ x : Fin 7, x ∉ ({3, 4, 5, 6} : Finset (Fin 7)) →
          x = 0 ∨ x = 1 ∨ x = 2) x hnot |>.elim (fun e ↦ h0 (e ▸ hx))
          (Or.elim · (fun e ↦ h1 (e ▸ hx)) (fun e ↦ h2 (e ▸ hx)))

/-- The seven order-class fibers of `Multiplicative (ZMod (p ^ a * q ^ b))`. -/
def twoPrimePowsFiberSet (p q a b : ℕ) (i : Fin 7) :
    Set (Multiplicative (ZMod (p ^ a * q ^ b))) :=
  match i with
  | 0 => {g | orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = q}
  | 1 => {g | ∃ r : ℕ, 2 ≤ r ∧ r ≤ a ∧ orderOf g = p ^ r}
  | 2 => {g | ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = q ^ s}
  | 3 => {g | orderOf g = p * q}
  | 4 => {g | ∃ r : ℕ, 2 ≤ r ∧ r ≤ a ∧ orderOf g = p ^ r * q}
  | 5 => {g | ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = p * q ^ s}
  | 6 => {g | ∃ r s : ℕ, 2 ≤ r ∧ r ≤ a ∧ 2 ≤ s ∧ s ≤ b ∧ orderOf g = p ^ r * q ^ s}

/-- Definitional expansion of `twoPrimePowsFiberSet`. -/
theorem twoPrimePowsFiberSet_def (p q a b : ℕ) (i : Fin 7) : twoPrimePowsFiberSet p q a b i =
    match i with
    | 0 => {g | orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = q}
    | 1 => {g | ∃ r : ℕ, 2 ≤ r ∧ r ≤ a ∧ orderOf g = p ^ r}
    | 2 => {g | ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = q ^ s}
    | 3 => {g | orderOf g = p * q}
    | 4 => {g | ∃ r : ℕ, 2 ≤ r ∧ r ≤ a ∧ orderOf g = p ^ r * q}
    | 5 => {g | ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = p * q ^ s}
    | 6 => {g | ∃ r s : ℕ, 2 ≤ r ∧ r ≤ a ∧ 2 ≤ s ∧ s ≤ b ∧ orderOf g = p ^ r * q ^ s} := by rfl

/-- Membership characterization for fiber `0` of `twoPrimePowsFiberSet`. -/
@[simp, grind =] theorem mem_twoPrimePowsFiberSet_zero {p q a b : ℕ}
    {g : Multiplicative (ZMod (p ^ a * q ^ b))} :
    g ∈ twoPrimePowsFiberSet p q a b 0 ↔ orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = q := by rfl

/-- Membership characterization for fiber `1` of `twoPrimePowsFiberSet`. -/
@[simp, grind =] theorem mem_twoPrimePowsFiberSet_one {p q a b : ℕ}
    {g : Multiplicative (ZMod (p ^ a * q ^ b))} :
    g ∈ twoPrimePowsFiberSet p q a b 1 ↔ ∃ r : ℕ, 2 ≤ r ∧ r ≤ a ∧ orderOf g = p ^ r := by rfl

/-- Membership characterization for fiber `2` of `twoPrimePowsFiberSet`. -/
@[simp, grind =] theorem mem_twoPrimePowsFiberSet_two {p q a b : ℕ}
    {g : Multiplicative (ZMod (p ^ a * q ^ b))} :
    g ∈ twoPrimePowsFiberSet p q a b 2 ↔ ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = q ^ s := by rfl

/-- Membership characterization for fiber `3` of `twoPrimePowsFiberSet`. -/
@[simp, grind =] theorem mem_twoPrimePowsFiberSet_three {p q a b : ℕ}
    {g : Multiplicative (ZMod (p ^ a * q ^ b))} :
    g ∈ twoPrimePowsFiberSet p q a b 3 ↔ orderOf g = p * q := by rfl

/-- Membership characterization for fiber `4` of `twoPrimePowsFiberSet`. -/
@[simp, grind =] theorem mem_twoPrimePowsFiberSet_four {p q a b : ℕ}
    {g : Multiplicative (ZMod (p ^ a * q ^ b))} :
    g ∈ twoPrimePowsFiberSet p q a b 4 ↔ ∃ r : ℕ, 2 ≤ r ∧ r ≤ a ∧ orderOf g = p ^ r * q := by rfl

/-- Membership characterization for fiber `5` of `twoPrimePowsFiberSet`. -/
@[simp, grind =] theorem mem_twoPrimePowsFiberSet_five {p q a b : ℕ}
    {g : Multiplicative (ZMod (p ^ a * q ^ b))} :
    g ∈ twoPrimePowsFiberSet p q a b 5 ↔ ∃ s : ℕ, 2 ≤ s ∧ s ≤ b ∧ orderOf g = p * q ^ s := by rfl

/-- Membership characterization for fiber `6` of `twoPrimePowsFiberSet`. -/
@[simp, grind =] theorem mem_twoPrimePowsFiberSet_six {p q a b : ℕ}
    {g : Multiplicative (ZMod (p ^ a * q ^ b))} :
    g ∈ twoPrimePowsFiberSet p q a b 6 ↔
      ∃ r s : ℕ, 2 ≤ r ∧ r ≤ a ∧ 2 ≤ s ∧ s ≤ b ∧ orderOf g = p ^ r * q ^ s := by rfl

/-- The fiber simple graphs on the seven order classes of
`Multiplicative (ZMod (p ^ a * q ^ b))`: complete on fiber `0` and edgeless elsewhere. -/
def twoPrimePowsFiberGraph (p q a b : ℕ) (i : Fin 7) :
    SimpleGraph (twoPrimePowsFiberSet p q a b i) := if i = 0 then ⊤ else ⊥

/-- Definitional expansion of `twoPrimePowsFiberGraph`. -/
theorem twoPrimePowsFiberGraph_def (p q a b : ℕ) (i : Fin 7) :
    twoPrimePowsFiberGraph p q a b i = if i = 0 then ⊤ else ⊥ := by rfl

/-- Fiber `0` of `twoPrimePowsFiberGraph` is the complete graph. -/
@[simp, grind =] theorem twoPrimePowsFiberGraph_zero (p q a b : ℕ) :
    twoPrimePowsFiberGraph p q a b 0 = ⊤ := by rfl

/-- Every nonzero fiber of `twoPrimePowsFiberGraph` is the edgeless graph. -/
@[simp, grind =] theorem twoPrimePowsFiberGraph_of_ne_zero {p q a b : ℕ} {i : Fin 7}
    (hi : i ≠ 0) : twoPrimePowsFiberGraph p q a b i = ⊥ := by simp [twoPrimePowsFiberGraph, hi]

private def twoPrimePowsTagAux (u v : Fin 3) : Fin 7 :=
  match u, v with
  | 0, 0 | 1, 0 | 0, 1 => 0 | 2, 0 => 1 | 0, 2 => 2 | 1, 1 => 3
  | 2, 1 => 4 | 1, 2 => 5 | 2, 2 => 6

private lemma twoPrimePowsTagAux_eq_iff (r s : ℕ) (j : Fin 7) :
    twoPrimePowsTagAux (capTwo r) (capTwo s) = j ↔
      match j with
      | 0 => (r = 0 ∧ s = 0) ∨ (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1)
      | 1 => 2 ≤ r ∧ s = 0 | 2 => r = 0 ∧ 2 ≤ s | 3 => r = 1 ∧ s = 1
      | 4 => 2 ≤ r ∧ s = 1 | 5 => r = 1 ∧ 2 ≤ s | 6 => 2 ≤ r ∧ 2 ≤ s := by
  have hdec (u v : Fin 3) (j : Fin 7) : twoPrimePowsTagAux u v = j ↔
      match j with
      | 0 => (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1)
      | 1 => u = 2 ∧ v = 0 | 2 => u = 0 ∧ v = 2 | 3 => u = 1 ∧ v = 1
      | 4 => u = 2 ∧ v = 1 | 5 => u = 1 ∧ v = 2 | 6 => u = 2 ∧ v = 2 := by
    fin_cases u <;> fin_cases v <;> fin_cases j <;> decide
  rw [hdec]
  fin_cases j <;> simp [(capTwo_eq_iff _).1, (capTwo_eq_iff _).2.1, (capTwo_eq_iff _).2.2]

/-- Graph isomorphism between the prime-coprime graph of $\mathbb{Z}_{p^a q^b}$ and the
substitution of `twoPrimePowsFiberGraph p q a b` into `cyclicTwoPrimePowsQuotient`. -/
noncomputable def primeCoprimeGraph_zmod_twoPrimePows_isoSubst {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Group.primeCoprimeGraph (Multiplicative (ZMod (p ^ a * q ^ b))) ≃g
      cyclicTwoPrimePowsQuotient.subst (twoPrimePowsFiberGraph p q a b) := by
  have : NeZero (p ^ a * q ^ b) :=
    ⟨mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)⟩
  refine isoSubst_of_capTwo rfl hp hq hpq cyclicTwoPrimePowsQuotient (twoPrimePowsFiberSet p q a b)
    (twoPrimePowsFiberGraph p q a b) rfl (fun hi ↦ twoPrimePowsFiberGraph_of_ne_zero hi)
    twoPrimePowsTagAux (fun {i g} ↦ ?_)
    (fun u₁ v₁ u₂ v₂ _ _ h ↦ (by decide : ∀ u₁ v₁ u₂ v₂ : Fin 3,
      twoPrimePowsTagAux u₁ v₁ = twoPrimePowsTagAux u₂ v₂ →
      (min u₁.1 u₂.1 + min v₁.1 v₂.1 ≤ 1 ↔ twoPrimePowsTagAux u₁ v₁ = 0)) u₁ v₁ u₂ v₂ h)
    (fun u₁ v₁ u₂ v₂ _ _ h ↦ (by decide : ∀ u₁ v₁ u₂ v₂ : Fin 3,
      twoPrimePowsTagAux u₁ v₁ ≠ twoPrimePowsTagAux u₂ v₂ →
      (min u₁.1 u₂.1 + min v₁.1 v₂.1 ≤ 1 ↔ cyclicTwoPrimePowsQuotient.Adj
        (twoPrimePowsTagAux u₁ v₁) (twoPrimePowsTagAux u₂ v₂))) u₁ v₁ u₂ v₂ h)
  obtain ⟨hr, hs, hord⟩ := eq_prime_pow_mul_of_dvd hp hq hpq
    (by simpa [ZMod.card] using orderOf_dvd_card (x := g))
  rw [twoPrimePowsTagAux_eq_iff _ _ i]
  generalize (orderOf g).factorization p = r, (orderOf g).factorization q = s at hr hs hord ⊢
  have heq (r' s' : ℕ) : orderOf g = p ^ r' * q ^ s' ↔ r = r' ∧ s = s' := by
    rw [hord, prime_pow_mul_eq_iff hp hq hpq]
  fin_cases i
  · change (orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = q) ↔ _
    rw [show (orderOf g = 1 ↔ r = 0 ∧ s = 0) by simpa using heq 0 0,
      show (orderOf g = p ↔ r = 1 ∧ s = 0) by simpa using heq 1 0,
      show (orderOf g = q ↔ r = 0 ∧ s = 1) by simpa using heq 0 1]
  · change (∃ r' : ℕ, 2 ≤ r' ∧ r' ≤ a ∧ orderOf g = p ^ r') ↔ 2 ≤ r ∧ s = 0
    exact ⟨fun ⟨r', hr2, _, hpr⟩ ↦ let ⟨hr', hs0⟩ := (heq r' 0).mp (by simpa using hpr);
      ⟨hr' ▸ hr2, hs0⟩, fun ⟨hr2, hs0⟩ ↦ ⟨r, hr2, hr, by simpa [hs0] using hord⟩⟩
  · change (∃ s' : ℕ, 2 ≤ s' ∧ s' ≤ b ∧ orderOf g = q ^ s') ↔ r = 0 ∧ 2 ≤ s
    exact ⟨fun ⟨s', hs2, _, hqs⟩ ↦ let ⟨hr0, hs'⟩ := (heq 0 s').mp (by simpa using hqs);
      ⟨hr0, hs' ▸ hs2⟩, fun ⟨hr0, hs2⟩ ↦ ⟨s, hs2, hs, by simpa [hr0] using hord⟩⟩
  · change orderOf g = p * q ↔ r = 1 ∧ s = 1; simpa using heq 1 1
  · change (∃ r' : ℕ, 2 ≤ r' ∧ r' ≤ a ∧ orderOf g = p ^ r' * q) ↔ 2 ≤ r ∧ s = 1
    exact ⟨fun ⟨r', hr2, _, hprq⟩ ↦ let ⟨hr', hs1⟩ := (heq r' 1).mp (by simpa using hprq);
      ⟨hr' ▸ hr2, hs1⟩, fun ⟨hr2, hs1⟩ ↦ ⟨r, hr2, hr, by simpa [hs1] using hord⟩⟩
  · change (∃ s' : ℕ, 2 ≤ s' ∧ s' ≤ b ∧ orderOf g = p * q ^ s') ↔ r = 1 ∧ 2 ≤ s
    exact ⟨fun ⟨s', hs2, _, hpqs⟩ ↦ let ⟨hr1, hs'⟩ := (heq 1 s').mp (by simpa using hpqs);
      ⟨hr1, hs' ▸ hs2⟩, fun ⟨hr1, hs2⟩ ↦ ⟨s, hs2, hs, by simpa [hr1] using hord⟩⟩
  · change (∃ r' s' : ℕ, 2 ≤ r' ∧ r' ≤ a ∧ 2 ≤ s' ∧ s' ≤ b ∧ orderOf g = p ^ r' * q ^ s') ↔
      2 ≤ r ∧ 2 ≤ s
    exact ⟨fun ⟨r', s', hr2, _, hs2, _, hpqs⟩ ↦ let ⟨hr', hs'⟩ := (heq r' s').mp hpqs;
      ⟨hr' ▸ hr2, hs' ▸ hs2⟩, fun ⟨hr2, hs2⟩ ↦ ⟨r, s, hr2, hr, hs2, hs, hord⟩⟩

/-- Unfolding the inverse of `primeCoprimeGraph_zmod_twoPrimePows_isoSubst`. -/
@[simp, grind =] theorem primeCoprimeGraph_zmod_twoPrimePows_isoSubst_symm_apply {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x : Σ i : Fin 7, twoPrimePowsFiberSet p q a b i) :
    (primeCoprimeGraph_zmod_twoPrimePows_isoSubst hp hq hpq).symm x = x.2.1 := by rfl

/-- For distinct primes `p ≠ q` and `a, b ≥ 2`, the independence number of the prime-coprime
graph of $\mathbb{Z}_{p^a q^b}$ is
`p ^ a * q ^ b - min (p ^ a * q) (min (p * q ^ b) (p ^ a + q ^ b - 1))`. -/
theorem indepNum_primeCoprimeGraph_zmod_twoPrimePows {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod (p ^ a * q ^ b)))).indepNum =
      p ^ a * q ^ b - min (p ^ a * q) (min (p * q ^ b) (p ^ a + q ^ b - 1)) := by
  classical
  have : NeZero (p ^ a * q ^ b) :=
    ⟨mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)⟩
  rw [SimpleGraph.indepNum_congr (primeCoprimeGraph_zmod_twoPrimePows_isoSubst hp hq hpq),
    indepNum_subst]
  have h0_ne : Nonempty (twoPrimePowsFiberSet p q a b 0) :=
    ⟨⟨1, mem_twoPrimePowsFiberSet_zero.mpr (Or.inl orderOf_one)⟩⟩
  have hw0 : (twoPrimePowsFiberGraph p q a b 0).indepNum = 1 := by
    rw [twoPrimePowsFiberGraph_zero, SimpleGraph.indepNum_top_of_nonempty]
  have hrect (i : Fin 7) (R S : Finset ℕ) (hi : i ≠ 0) (hR : ∀ r ∈ R, r ≤ a)
      (hS : ∀ s ∈ S, s ≤ b)
      (h : twoPrimePowsFiberSet p q a b i = {g | ∃ r ∈ R, ∃ s ∈ S, orderOf g = p ^ r * q ^ s}) :
      (twoPrimePowsFiberGraph p q a b i).indepNum =
        (∑ r ∈ R, Nat.totient (p ^ r)) * (∑ s ∈ S, Nat.totient (q ^ s)) := by
    rw [twoPrimePowsFiberGraph_of_ne_zero hi, SimpleGraph.indepNum_bot, h]
    exact natCard_orderOf_pow_mul_pow rfl hp hq hpq R S hR hS
  have hIcc_a : ∀ r ∈ Finset.Icc 2 a, r ≤ a := fun _ hr ↦ (Finset.mem_Icc.mp hr).2
  have hIcc_b : ∀ s ∈ Finset.Icc 2 b, s ≤ b := fun _ hs ↦ (Finset.mem_Icc.mp hs).2
  have hw1 : (twoPrimePowsFiberGraph p q a b 1).indepNum = p ^ a - p := by
    rw [hrect 1 (Finset.Icc 2 a) {0} (by decide) hIcc_a (by simp) (by ext; simp [Finset.mem_Icc,
      and_assoc]), totient_sum_zero, mul_one, sum_Icc_totient_prime_pow hp (by omega)]
  have hw2 : (twoPrimePowsFiberGraph p q a b 2).indepNum = q ^ b - q := by
    rw [hrect 2 {0} (Finset.Icc 2 b) (by decide) (by simp) hIcc_b (by ext; simp [Finset.mem_Icc,
      and_assoc]), totient_sum_zero, one_mul, sum_Icc_totient_prime_pow hq (by omega)]
  have hw3 : (twoPrimePowsFiberGraph p q a b 3).indepNum = (p - 1) * (q - 1) := by
    rw [hrect 3 {1} {1} (by decide) (by simp; omega) (by simp; omega) (by ext; simp),
      totient_sum_one hp, totient_sum_one hq]
  have hw4 : (twoPrimePowsFiberGraph p q a b 4).indepNum = (p ^ a - p) * (q - 1) := by
    rw [hrect 4 (Finset.Icc 2 a) {1} (by decide) hIcc_a (by simp; omega)
      (by ext; simp [Finset.mem_Icc, and_assoc]), totient_sum_one hq,
      sum_Icc_totient_prime_pow hp (by omega)]
  have hw5 : (twoPrimePowsFiberGraph p q a b 5).indepNum = (p - 1) * (q ^ b - q) := by
    rw [hrect 5 {1} (Finset.Icc 2 b) (by decide) (by simp; omega) hIcc_b
      (by ext; simp [Finset.mem_Icc, and_assoc]), totient_sum_one hp,
      sum_Icc_totient_prime_pow hq (by omega)]
  have hw6 : (twoPrimePowsFiberGraph p q a b 6).indepNum = (p ^ a - p) * (q ^ b - q) := by
    have hset6 : twoPrimePowsFiberSet p q a b 6 =
        {g | ∃ r ∈ Finset.Icc 2 a, ∃ s ∈ Finset.Icc 2 b, orderOf g = p ^ r * q ^ s} := by
      ext g; rw [mem_twoPrimePowsFiberSet_six, Set.mem_ofPred_eq]; simp only [Finset.mem_Icc]
      exact ⟨fun ⟨r, s, hr2, hra, hs2, hsb, h⟩ ↦ ⟨r, ⟨hr2, hra⟩, s, ⟨hs2, hsb⟩, h⟩,
        fun ⟨r, ⟨hr2, hra⟩, s, ⟨hs2, hsb⟩, h⟩ ↦ ⟨r, s, hr2, hra, hs2, hsb, h⟩⟩
    rw [hrect 6 (Finset.Icc 2 a) (Finset.Icc 2 b) (by decide) hIcc_a hIcc_b hset6,
      sum_Icc_totient_prime_pow hp (by omega), sum_Icc_totient_prime_pow hq (by omega)]
  have hpa_gt : p < p ^ a := prime_pow_gt_self hp ha
  have hqb_gt : q < q ^ b := prime_pow_gt_self hq hb
  have hpaq_le : p ^ a * q ≤ p ^ a * q ^ b := Nat.mul_le_mul_left _ hqb_gt.le
  have hpqb_le : p * q ^ b ≤ p ^ a * q ^ b := Nat.mul_le_mul_right _ hpa_gt.le
  have hsum_le : p ^ a + q ^ b - 1 ≤ p ^ a * q ^ b := by
    have h1 : 2 * p ^ a ≤ p ^ a * q ^ b :=
      Nat.mul_comm 2 (p ^ a) ▸ Nat.mul_le_mul_left (p ^ a) (by linarith [hq.two_le, hqb_gt])
    have h2 : 2 * q ^ b ≤ p ^ a * q ^ b :=
      Nat.mul_le_mul_right (q ^ b) (by linarith [hp.two_le, hpa_gt])
    omega
  set m := min (p ^ a * q) (min (p * q ^ b) (p ^ a + q ^ b - 1))
  have hm_paq : m ≤ p ^ a * q := min_le_left _ _
  have hm_pqb : m ≤ p * q ^ b := (min_le_right _ _).trans (min_le_left _ _)
  have hm_sum : m ≤ p ^ a + q ^ b - 1 := (min_le_right _ _).trans (min_le_right _ _)
  have h0_le : 1 ≤ p ^ a * q ^ b - m := by
    have : p ^ a * q + 1 ≤ p ^ a * q ^ b := by nlinarith [hp.two_le, hpa_gt, hqb_gt]
    exact (by omega : 1 ≤ p ^ a * q ^ b - p ^ a * q).trans (Nat.sub_le_sub_left hm_paq _)
  let w : Fin 7 → ℕ := fun i ↦ (twoPrimePowsFiberGraph p q a b i).indepNum
  have hw146 : ∑ i ∈ ({1, 4, 6} : Finset (Fin 7)), w i = p ^ a * q ^ b - p * q ^ b := by
    dsimp only [w]; rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hw1, hw4, hw6]
    zify [hpa_gt.le, hqb_gt.le, hq.pos, hpqb_le]; ring
  have hw256 : ∑ i ∈ ({2, 5, 6} : Finset (Fin 7)), w i = p ^ a * q ^ b - p ^ a * q := by
    dsimp only [w]; rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hw2, hw5, hw6]
    zify [hpa_gt.le, hqb_gt.le, hp.pos, hpaq_le]; ring
  have hw3456 : ∑ i ∈ ({3, 4, 5, 6} : Finset (Fin 7)), w i =
      p ^ a * q ^ b - (p ^ a + q ^ b - 1) := by
    dsimp only [w]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hw3, hw4, hw5, hw6]
    zify [hp.pos, hq.pos, hpa_gt.le, hqb_gt.le, show 1 ≤ p ^ a + q ^ b by omega, hsum_le]; ring
  refine le_antisymm (Finset.sup_le fun J hJ ↦ ?_) ?_
  · rcases cyclicTwoPrimePowsQuotient_isIndepSet_cases (Finset.mem_filter.mp hJ).2 with
      h | h | h | h
    · exact (Finset.sum_le_sum_of_subset h).trans (by rw [Finset.sum_singleton]; exact hw0 ▸ h0_le)
    · exact (Finset.sum_le_sum_of_subset h).trans (hw146 ▸ Nat.sub_le_sub_left hm_pqb _)
    · exact (Finset.sum_le_sum_of_subset h).trans (hw256 ▸ Nat.sub_le_sub_left hm_paq _)
    · exact (Finset.sum_le_sum_of_subset h).trans (hw3456 ▸ Nat.sub_le_sub_left hm_sum _)
  · rcases min_choice (p ^ a * q) (min (p * q ^ b) (p ^ a + q ^ b - 1)) with hmin | hmin
    · rw [show m = p ^ a * q from hmin, ← hw256]
      exact Finset.le_sup (f := fun K : Finset (Fin 7) ↦ ∑ i ∈ K, w i)
        (mem_powerset_indepSet _ {2, 5, 6} (by decide))
    · rcases min_choice (p * q ^ b) (p ^ a + q ^ b - 1) with hmin2 | hmin2
      · rw [show m = p * q ^ b from hmin.trans hmin2, ← hw146]
        exact Finset.le_sup (f := fun K : Finset (Fin 7) ↦ ∑ i ∈ K, w i)
          (mem_powerset_indepSet _ {1, 4, 6} (by decide))
      · rw [show m = p ^ a + q ^ b - 1 from hmin.trans hmin2, ← hw3456]
        exact Finset.le_sup (f := fun K : Finset (Fin 7) ↦ ∑ i ∈ K, w i)
          (mem_powerset_indepSet _ {3, 4, 5, 6} (by decide))

end TwoPrimePows

/-! ### Non-Degenerate Witnesses -/

section Witnesses

/-- Witness for `n = 2 * 3^2`: `α(Θ(ℤ_18)) = 18 - min 6 10 = 12`. -/
theorem indepNum_primeCoprimeGraph_zmod_eighteen :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 18))).indepNum = 12 := by
  simpa using indepNum_primeCoprimeGraph_zmod_primePrimePow (p := 2) (q := 3) (b := 2)
    (by decide) (by decide) (by decide) le_rfl

/-- Witness for `n = 5 * 2^2`: `α(Θ(ℤ_20)) = 20 - min 10 8 = 12`. -/
theorem indepNum_primeCoprimeGraph_zmod_twenty :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 20))).indepNum = 12 := by
  simpa using indepNum_primeCoprimeGraph_zmod_primePrimePow (p := 5) (q := 2) (b := 2)
    (by decide) (by decide) (by decide) le_rfl

/-- Witness for `n = 2^2 * 3^2`: `α(Θ(ℤ_36)) = 36 - min 12 (min 18 12) = 24`. -/
theorem indepNum_primeCoprimeGraph_zmod_thirtySix :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 36))).indepNum = 24 := by
  simpa using indepNum_primeCoprimeGraph_zmod_twoPrimePows (p := 2) (q := 3) (a := 2) (b := 2)
    (by decide) (by decide) (by decide) le_rfl le_rfl

/-- Witness for `n = 2^3 * 3^2`: `α(Θ(ℤ_72)) = 72 - min 24 (min 18 16) = 56`. -/
theorem indepNum_primeCoprimeGraph_zmod_seventyTwo :
    (Group.primeCoprimeGraph (Multiplicative (ZMod 72))).indepNum = 56 := by
  simpa using indepNum_primeCoprimeGraph_zmod_twoPrimePows (p := 2) (q := 3) (a := 3) (b := 2)
    (by decide) (by decide) (by decide) (by decide) le_rfl

/-- Edge witnesses on `cyclicPrimePrimePowQuotient`. -/
theorem cyclicPrimePrimePowQuotient_adj_witnesses :
    cyclicPrimePrimePowQuotient.Adj 0 3 ∧ cyclicPrimePrimePowQuotient.Adj 1 2 ∧
      ¬ cyclicPrimePrimePowQuotient.Adj 1 3 ∧ ¬ cyclicPrimePrimePowQuotient.Adj 2 3 := by decide

/-- Edge witnesses on `cyclicTwoPrimePowsQuotient`. -/
theorem cyclicTwoPrimePowsQuotient_adj_witnesses :
    cyclicTwoPrimePowsQuotient.Adj 0 6 ∧ cyclicTwoPrimePowsQuotient.Adj 2 4 ∧
      cyclicTwoPrimePowsQuotient.Adj 1 5 ∧ ¬ cyclicTwoPrimePowsQuotient.Adj 1 4 ∧
      ¬ cyclicTwoPrimePowsQuotient.Adj 2 5 ∧ ¬ cyclicTwoPrimePowsQuotient.Adj 4 5 := by decide

end Witnesses

end Papers.arxiv_2604_18475
