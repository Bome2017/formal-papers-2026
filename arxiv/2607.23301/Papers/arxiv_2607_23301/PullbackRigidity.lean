module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwita Bhowmik, Salvatore Tringali, "On the
   automorphisms of numerical power monoids", arXiv:2607.23301,
   https://arxiv.org/abs/2607.23301. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pullback Rigidity, Aperiodicity Disjointness, Order Preservation, and Rago's Cardinal Lemma

This module formalizes the first part of Section 2.2 of Bhowmik and Tringali (`arXiv:2607.23301`),
developing the foundational structural properties of monoid isomorphisms
$f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ between reduced
finitary power monoids and their additive counterparts
$\mathcal{P}_{\mathrm{fin}, 0}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}, 0}(K)$:

1. **Pullback rigidity** (Proposition 2.1): Every isomorphism
   $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ between
   reduced finitary power monoids of arbitrary monoids restricts to a unique bijection
   $g : H \simeq K$ (the *pullback* of $f$) satisfying $f(\{1_H, x\}) = \{1_K, g(x)\}$ for all
   $x \in H$.
2. **Aperiodicity disjointness** (Lemma 2.2): In a cancellative monoid $H$, if $a \in H$ has
   infinite order and $X \in \mathcal{P}_{\mathrm{fin}, 1}(H)$, then there exists $N \ge 1$ such
   that the translates $a^{in} X$ ($i \in \mathbb{N}$) are pairwise disjoint for every $n \ge N$.
3. **Preservation of infinite-order elements and their powers** (Lemma 2.3): The pullback $g$ of
   $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ sends any
   element $a \in H$ whose powers $n \mapsto a^n$ are pairwise distinct to an element $g(a) \in K$
   with the same property and satisfies $g(a^m) = g(a)^m$ for all $m \in \mathbb{N}$ (in particular,
   for cancellative monoids, $g$ preserves `¬ IsOfFinOrder` and commutes with powers of
   infinite-order elements).
4. **Rago's cardinal lemma** (Proposition 2.4): If $H$ and $K$ are cancellative monoids and $H$
   contains an element of infinite order, then every isomorphism
   $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ preserves set
   cardinalities: $|f(A)| = |A|$ for all $A \in \mathcal{P}_{\mathrm{fin}, 1}(H)$.

## Main declarations

- `Papers.arxiv_2607_23301.exists_pullback_mulEquiv`,
  `Papers.arxiv_2607_23301.exists_pullback_addEquiv`: existence of the pullback bijection
  $g : H \simeq K$ for any isomorphism between reduced finitary power monoids.
- `Papers.arxiv_2607_23301.pullback`, `Papers.arxiv_2607_23301.addPullback`: the canonical
  pullback equivalence $H \simeq K$, together with `pullback_pair`, `pullback_one`,
  `pullback_symm`, `pullback_refl`, and `pullback_trans` (and additive counterparts).
- `Papers.arxiv_2607_23301.exists_pow_mul_disjoint_of_not_isOfFinOrder`,
  `Papers.arxiv_2607_23301.exists_nsmul_vadd_disjoint_of_not_isOfFinAddOrder`: disjointness of
  translates $a^{in} X$ ($i \neq j$) for large $n$ in cancellative monoids.
- `Papers.arxiv_2607_23301.injective_pow_pullback`,
  `Papers.arxiv_2607_23301.pullback_pow_of_injective_pow`,
  `Papers.arxiv_2607_23301.not_isOfFinOrder_pullback`,
  `Papers.arxiv_2607_23301.not_isOfFinAddOrder_addPullback`,
  `Papers.arxiv_2607_23301.pullback_pow`,
  `Papers.arxiv_2607_23301.addPullback_nsmul`: preservation of infinite order and powers under
  the pullback.
- `Papers.arxiv_2607_23301.ncard_apply_eq`, `Papers.arxiv_2607_23301.ncard_addApply_eq`:
  Rago's cardinal lemma $|f(A)| = |A|$.

## Source correspondence

- Source file: `sec_02.tex` (Section 2.2, lines 25–204)
  - `\label{prop:two-to-two-lemma}` (Proposition 2.1): `exists_pullback_mulEquiv`,
    `exists_pullback_addEquiv`, `pullback`, `addPullback`, `pullback_pair`, `addPullback_pair`,
    `pullback_one`, `addPullback_zero`, `pullback_symm`, `addPullback_symm`, `pullback_refl`,
    `addPullback_refl`, `pullback_trans`, `addPullback_trans`.
  - `\label{lem:aperiodicity-implies-disjointness}` (Lemma 2.2):
    `exists_pow_mul_disjoint_of_not_isOfFinOrder`,
    `exists_nsmul_vadd_disjoint_of_not_isOfFinAddOrder`.
  - `\label{lem:order-is-preserved}` (Lemma 2.3): `injective_pow_pullback`,
    `pullback_pow_of_injective_pow`, `not_isOfFinOrder_pullback`,
    `not_isOfFinAddOrder_addPullback`, `pullback_pow`, `addPullback_nsmul` (noting that in
    Howie's semigroup terminology used in `sec_02.tex`, infinite order of $a$ means injectivity of
    $n \mapsto a^n$, which holds in arbitrary monoids and coincides with `¬ IsOfFinOrder a` in
    cancellative monoids).
  - `\label{prop:rago-cardinal-lemma}` (Proposition 2.4): `ncard_apply_eq`, `ncard_addApply_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23301

open scoped Pointwise
open ReducedFinPowerMonoid

section PullbackRigidity

private lemma bijOn_ncard_eq {α β : Type*} {f : α → β} {s : Set α} {t : Set β}
    (h : Set.BijOn f s t) : t.ncard = s.ncard := by
  rw [← h.image_eq, h.injOn.ncard_image]

@[to_additive addSdiffSingleton]
private def sdiffSingleton {M : Type*} [One M] (X : ReducedFinPowerMonoid M) (b : M)
    (hb : b ≠ 1) : ReducedFinPowerMonoid M :=
  ⟨(X : Set M) \ {b}, X.coe_finite.sdiff,
    ⟨X.one_mem, fun h ↦ hb (Set.mem_singleton_iff.mp h).symm⟩⟩

@[to_additive]
private lemma mem_pair_pow_iff {M : Type*} [Monoid M] (x : M) (n : ℕ) (z : M) :
    z ∈ ((pair x) ^ n : ReducedFinPowerMonoid M) ↔ ∃ i ≤ n, x ^ i = z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, mem_one_iff]
    exact ⟨fun hz ↦ ⟨0, le_rfl, by rw [pow_zero, hz]⟩, fun ⟨i, hi, hxi⟩ ↦ by
      rw [Nat.le_zero.mp hi, pow_zero] at hxi; exact hxi.symm⟩
  | succ n ih =>
    rw [pow_succ, mem_mul]; constructor
    · rintro ⟨u, hu, v, hv, rfl⟩; obtain ⟨i, hi, rfl⟩ := (ih u).mp hu
      rcases mem_pair_iff.mp hv with hv1 | hvx
      · exact ⟨i, Nat.le_succ_of_le hi, by rw [hv1, mul_one]⟩
      · exact ⟨i + 1, Nat.succ_le_succ hi, by rw [hvx, pow_succ]⟩
    · rintro ⟨i, hi, rfl⟩; rcases Nat.le_succ_iff.mp hi with hin | rfl
      · exact ⟨x ^ i, (ih _).mpr ⟨i, hin, rfl⟩, 1, mem_pair_iff.mpr (Or.inl rfl), mul_one _⟩
      · exact ⟨x ^ n, (ih _).mpr ⟨n, le_rfl, rfl⟩, x, mem_pair_iff.mpr (Or.inr rfl),
          (pow_succ x n).symm⟩

@[to_additive]
private lemma pair_pow_mul_self_of_eq_succ {M : Type*} [Monoid M] {A : ReducedFinPowerMonoid M}
    {m : ℕ} (hm : A ^ m = A ^ (m + 1)) : A ^ m * A ^ m = A ^ m := by
  have hadd : ∀ k : ℕ, A ^ (m + k) = A ^ m := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, ← hm]
  rw [← pow_add, hadd m]

@[to_additive ncard_addStabilizer_eq]
private lemma ncard_stabilizer_eq {M : Type*} [Monoid M] (E : ReducedFinPowerMonoid M)
    (hE : E * E = E) :
    {Y : ReducedFinPowerMonoid M | Y * E = E}.ncard = 2 ^ ((E : Set M).ncard - 1) := by
  have hset : {Y : ReducedFinPowerMonoid M | Y * E = E} =
      {Y : ReducedFinPowerMonoid M | (Y : Set M) ⊆ (E : Set M)} := by
    ext Y; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hY y hy ↦ hY ▸ mem_mul.mpr ⟨y, hy, 1, E.one_mem, mul_one y⟩,
      fun hsub ↦ le_antisymm ?_ fun z hz ↦ mem_mul.mpr ⟨1, Y.one_mem, z, hz, one_mul z⟩⟩
    intro z hz; obtain ⟨y, hy, w, hw, rfl⟩ := mem_mul.mp hz
    rw [← hE]; exact mem_mul.mpr ⟨y, hsub hy, w, hw, rfl⟩
  rw [hset]; let T : Set M := (E : Set M) \ {1}
  let φ : Set M → ReducedFinPowerMonoid M := fun V ↦
    ⟨insert 1 (V ∩ T), E.coe_finite.subset
      (Set.insert_subset E.one_mem (Set.inter_subset_right.trans Set.sdiff_subset)),
      Set.mem_insert 1 _⟩
  have hbij : Set.BijOn φ (𝒫 T) {Y : ReducedFinPowerMonoid M | (Y : Set M) ⊆ (E : Set M)} := by
    refine ⟨fun V hV z hz ↦ ?_, fun V₁ hV₁ V₂ hV₂ hEq ↦ ?_, fun Y hY ↦ ?_⟩
    · rcases Set.mem_insert_iff.mp hz with rfl | hzV
      exacts [E.one_mem, (hV hzV.1).1]
    · have h1V₁ : (1 : M) ∉ V₁ := fun h1 ↦ (hV₁ h1).2 rfl
      have h1V₂ : (1 : M) ∉ V₂ := fun h1 ↦ (hV₂ h1).2 rfl
      have hcoe : insert (1 : M) (V₁ ∩ T) = insert 1 (V₂ ∩ T) := congrArg Subtype.val hEq
      rw [Set.inter_eq_left.mpr hV₁, Set.inter_eq_left.mpr hV₂] at hcoe
      ext x; have hx := Set.ext_iff.mp hcoe x; simp only [Set.mem_insert_iff] at hx
      exact ⟨fun hx₁ ↦ (hx.mp (Or.inr hx₁)).resolve_left fun h ↦ h1V₁ (h ▸ hx₁),
        fun hx₂ ↦ (hx.mpr (Or.inr hx₂)).resolve_left fun h ↦ h1V₂ (h ▸ hx₂)⟩
    · have hsubT : (Y : Set M) \ {1} ⊆ T := fun x hx ↦ And.intro (hY hx.1) hx.2
      refine ⟨(Y : Set M) \ {1}, hsubT, SetLike.coe_injective ?_⟩
      change insert (1 : M) (((Y : Set M) \ {1}) ∩ T) = (Y : Set M)
      rw [Set.inter_eq_left.mpr hsubT, Set.insert_sdiff_singleton, Set.insert_eq_of_mem Y.one_mem]
  rw [bijOn_ncard_eq hbij, Set.ncard_powerset T E.coe_finite.sdiff,
    Set.ncard_sdiff (Set.singleton_subset_iff.mpr E.one_mem), Set.ncard_singleton]

@[to_additive]
private lemma ncard_pair_pow_le {M : Type*} [Monoid M] (x : M) (n : ℕ) :
    (((pair x) ^ n : ReducedFinPowerMonoid M) : Set M).ncard ≤ n + 1 := by
  have hsub : (((pair x) ^ n : ReducedFinPowerMonoid M) : Set M) ⊆
      (fun i : ℕ ↦ x ^ i) '' ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) := by
    rintro z hz; obtain ⟨i, hi, rfl⟩ := (mem_pair_pow_iff x n z).mp hz
    exact ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)), rfl⟩
  calc (((pair x) ^ n : ReducedFinPowerMonoid M) : Set M).ncard
      ≤ ((fun i : ℕ ↦ x ^ i) '' ((Finset.range (n + 1) : Finset ℕ) : Set ℕ)).ncard :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).image _)
    _ ≤ ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_image_le (Finset.finite_toSet _)
    _ = n + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

@[to_additive]
private lemma ncard_pow_chain_ge {M : Type*} [Monoid M] (Q : ReducedFinPowerMonoid M)
    {n : ℕ} (hstrict : ∀ k, 1 ≤ k → k < n → Q ^ k ≠ Q ^ (k + 1)) :
    ∀ k, 1 ≤ k → k ≤ n → ((Q ^ k : ReducedFinPowerMonoid M) : Set M).ncard ≥
      (Q : Set M).ncard + (k - 1) := by
  intro k hk1 hkn; induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hklt : k < n := Nat.lt_of_succ_le hkn
      have hsub : ((Q ^ k : ReducedFinPowerMonoid M) : Set M) ⊆
          ((Q ^ (k + 1) : ReducedFinPowerMonoid M) : Set M) := fun z hz ↦ by
        rw [pow_succ]; exact mem_mul.mpr ⟨z, hz, 1, Q.one_mem, mul_one z⟩
      have hssub : ((Q ^ k : ReducedFinPowerMonoid M) : Set M) ⊂
          ((Q ^ (k + 1) : ReducedFinPowerMonoid M) : Set M) :=
        ⟨hsub, fun hrev ↦ hstrict k hkpos hklt
          (SetLike.coe_injective (Set.Subset.antisymm hsub hrev))⟩
      have hlt := Set.ncard_lt_ncard hssub (Q ^ (k + 1)).coe_finite
      have hih := ih hkpos (Nat.le_of_lt hklt); omega

@[to_additive]
private lemma sdiff_sq_mul_sq_eq_pow_four {M : Type*} [Monoid M]
    (Q : ReducedFinPowerMonoid M) {b : M} (hbQ : b ∈ Q) (hb1 : b ≠ 1) :
    sdiffSingleton (Q ^ 2) b hb1 * Q ^ 2 = Q ^ 4 := by
  have h4 : Q ^ 4 = Q ^ 2 * Q ^ 2 := by rw [← pow_add]
  apply le_antisymm
  · rintro z hz; obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hz
    rw [h4]; exact mem_mul.mpr ⟨u, hu.1, v, hv, rfl⟩
  · intro z hz; rw [h4, mem_mul] at hz; obtain ⟨u, hu, v, hv, rfl⟩ := hz
    rcases eq_or_ne u b with rfl | hub
    · rw [sq, mem_mul] at hv; obtain ⟨q₃, hq₃, q₄, hq₄, rfl⟩ := hv
      rcases eq_or_ne (u * q₃) u with hbq₃ | hbq₃
      · refine mem_mul.mpr ⟨1, (sdiffSingleton (Q ^ 2) u hb1).one_mem, u * q₄, ?_, ?_⟩
        · rw [sq]; exact mem_mul.mpr ⟨u, hbQ, q₄, hq₄, rfl⟩
        · rw [one_mul, ← mul_assoc, hbq₃]
      · refine mem_mul.mpr ⟨u * q₃, ⟨?_, hbq₃⟩, q₄, ?_, mul_assoc u q₃ q₄⟩
        · rw [sq]; exact mem_mul.mpr ⟨u, hbQ, q₃, hq₃, rfl⟩
        · rw [sq]; exact mem_mul.mpr ⟨1, Q.one_mem, q₄, hq₄, one_mul q₄⟩
    · exact mem_mul.mpr ⟨u, ⟨hu, hub⟩, v, hv, rfl⟩

@[to_additive]
private lemma injective_pow_of_pair_pow_ne_succ {M : Type*} [Monoid M] {x : M} (hx1 : x ≠ 1)
    (hnever : ∀ n ≥ 1, (pair x) ^ n ≠ (pair x) ^ (n + 1)) :
    Function.Injective (fun i : ℕ ↦ x ^ i) := by
  have hall : ∀ n : ℕ, (pair x) ^ n ≠ (pair x) ^ (n + 1) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, zero_add, pow_one, ne_comm]; exact pair_eq_one_iff.not.mpr hx1
    · exact hnever n hn
  intro i j hij; wlog hlt : i < j generalizing i j
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    exacts [rfl, (this hij.symm hgt).symm]
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.sub_add_cancel (by omega : 1 ≤ j)).symm⟩
  apply False.elim; apply hall m; apply le_antisymm
  · intro z hz; rw [pow_succ]; exact mem_mul.mpr ⟨z, hz, 1, (pair x).one_mem, mul_one z⟩
  · intro z hz; obtain ⟨k, hk, rfl⟩ := (mem_pair_pow_iff x (m + 1) z).mp hz
    rcases Nat.le_succ_iff.mp hk with hkm | rfl
    · exact (mem_pair_pow_iff x m (x ^ k)).mpr ⟨k, hkm, rfl⟩
    · have hxi : x ^ (m + 1) = x ^ i := hij.symm
      rw [hxi]; exact (mem_pair_pow_iff x m (x ^ i)).mpr ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩

@[to_additive addPair_nsmul_solutions_subset_pair]
private lemma pair_sq_solutions_subset_pair {M : Type*} [Monoid M] {x : M}
    (hinj : Function.Injective (fun i : ℕ ↦ x ^ i)) :
    ∃ Y₁ Y₂ : ReducedFinPowerMonoid M,
      {Y : ReducedFinPowerMonoid M | Y * (pair x) ^ 2 = (pair x) ^ 4} ⊆ {Y₁, Y₂} := by
  let P := pair x
  refine ⟨⟨{1, x ^ 2}, (Set.finite_singleton _).insert 1, Set.mem_insert 1 _⟩, P ^ 2, ?_⟩
  intro Y hY; change Y * P ^ 2 = P ^ 4 at hY
  have hYP2 : ∀ y ∈ Y, y ∈ P ^ 2 := by
    intro y hy; have hy4 : y ∈ P ^ 4 := hY ▸ mem_mul.mpr ⟨y, hy, 1, (P ^ 2).one_mem, mul_one y⟩
    obtain ⟨i, hi4, rfl⟩ := (mem_pair_pow_iff x 4 y).mp hy4
    have hprod : x ^ i * x ^ 2 ∈ P ^ 4 := hY ▸ mem_mul.mpr
      ⟨x ^ i, hy, x ^ 2, (mem_pair_pow_iff x 2 (x ^ 2)).mpr ⟨2, le_rfl, rfl⟩, rfl⟩
    obtain ⟨j, hj4, hjeq⟩ := (mem_pair_pow_iff x 4 (x ^ i * x ^ 2)).mp hprod
    rw [← pow_add] at hjeq; have hij : j = i + 2 := hinj hjeq
    exact (mem_pair_pow_iff x 2 (x ^ i)).mpr ⟨i, by omega, rfl⟩
  have hx2Y : x ^ 2 ∈ Y := by
    have hx4 : x ^ 4 ∈ P ^ 4 := (mem_pair_pow_iff x 4 (x ^ 4)).mpr ⟨4, le_rfl, rfl⟩
    rw [← hY, mem_mul] at hx4; obtain ⟨y, hyY, z, hzP2, hyz⟩ := hx4
    obtain ⟨i, hi2, rfl⟩ := (mem_pair_pow_iff x 2 y).mp (hYP2 y hyY)
    obtain ⟨j, hj2, rfl⟩ := (mem_pair_pow_iff x 2 z).mp hzP2
    rw [← pow_add] at hyz; have hij4 : i + j = 4 := hinj hyz
    have hi2eq : i = 2 := by omega
    subst hi2eq; exact hyY
  by_cases hxY : x ∈ Y
  · apply Set.mem_insert_of_mem; rw [Set.mem_singleton_iff]; ext z
    refine ⟨hYP2 z, fun hz ↦ ?_⟩; obtain ⟨i, hi2, rfl⟩ := (mem_pair_pow_iff x 2 z).mp hz
    rcases i with _ | _ | i
    · exact (pow_zero x).symm ▸ Y.one_mem
    · simpa using hxY
    · have hi0 : i = 0 := by omega
      subst hi0; exact hx2Y
  · apply Set.mem_insert_iff.mpr; left; ext z; change z ∈ Y ↔ z ∈ ({1, x ^ 2} : Set M)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨i, hi2, rfl⟩ := (mem_pair_pow_iff x 2 z).mp (hYP2 z hz)
      rcases i with _ | _ | i
      · exact Or.inl (pow_zero x)
      · rw [pow_one] at hz; exact False.elim (hxY hz)
      · have hi0 : i = 0 := by omega
        subst hi0; exact Or.inr rfl
    · rintro (rfl | rfl); exacts [Y.one_mem, hx2Y]

@[to_additive]
private lemma ncard_apply_pair_of_ne_one {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) {x : H} (hx : x ≠ 1) :
    (f (pair x) : Set K).ncard = 2 := by
  let P := pair x; let Q := f P
  have hQne1 : Q ≠ 1 := fun hQ1 ↦
    hx (pair_eq_one_iff.mp (f.injective (hQ1.trans (map_one f).symm)))
  have hQge2 : 2 ≤ (Q : Set K).ncard := by
    have hpos : 0 < (Q : Set K).ncard := (Set.ncard_pos Q.coe_finite).mpr Q.coe_nonempty
    have hne1 : (Q : Set K).ncard ≠ 1 := by
      intro hc1; obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hc1
      have h1y : (1 : K) ∈ ({y} : Set K) := hy ▸ Q.one_mem
      rw [Set.mem_singleton_iff] at h1y; subst h1y; exact hQne1 (SetLike.coe_injective hy)
    omega
  suffices hle2 : (Q : Set K).ncard ≤ 2 by
    have hq : (f (pair x) : Set K).ncard = (Q : Set K).ncard := rfl; omega
  by_contra! hge3
  by_cases hstab : ∃ n ≥ 1, P ^ n = P ^ (n + 1)
  · classical
    let n₀ := Nat.find hstab; have hn₀_spec : 1 ≤ n₀ ∧ P ^ n₀ = P ^ (n₀ + 1) := Nat.find_spec hstab
    have hmin : ∀ k, 1 ≤ k → k < n₀ → P ^ k ≠ P ^ (k + 1) :=
      fun k hk1 hkn heq ↦ Nat.find_min hstab hkn ⟨hk1, heq⟩
    have hQstab : Q ^ n₀ = Q ^ (n₀ + 1) := by
      change (f P) ^ n₀ = (f P) ^ (n₀ + 1); rw [← map_pow, ← map_pow, hn₀_spec.2]
    have hQstrict : ∀ k, 1 ≤ k → k < n₀ → Q ^ k ≠ Q ^ (k + 1) := fun k hk1 hkn heq ↦
      hmin k hk1 hkn (f.injective (by rw [map_pow, map_pow]; exact heq))
    have hstab_card : ((P ^ n₀ : ReducedFinPowerMonoid H) : Set H).ncard =
        ((Q ^ n₀ : ReducedFinPowerMonoid K) : Set K).ncard := by
      have hbij : Set.BijOn f {Y : ReducedFinPowerMonoid H | Y * P ^ n₀ = P ^ n₀}
          {Z : ReducedFinPowerMonoid K | Z * Q ^ n₀ = Q ^ n₀} := by
        refine ⟨fun Y hY ↦ ?_, f.injective.injOn, fun Z hZ ↦ ⟨f.symm Z, ?_, f.apply_symm_apply Z⟩⟩
        · change Y * P ^ n₀ = P ^ n₀ at hY; change f Y * (f P) ^ n₀ = (f P) ^ n₀
          rw [← map_pow, ← map_mul, hY]
        · change f.symm Z * P ^ n₀ = P ^ n₀
          apply f.injective; rw [map_mul, map_pow, f.apply_symm_apply]; exact hZ
      have h1 := ncard_stabilizer_eq (P ^ n₀) (pair_pow_mul_self_of_eq_succ hn₀_spec.2)
      have h2 := ncard_stabilizer_eq (Q ^ n₀) (pair_pow_mul_self_of_eq_succ hQstab)
      have hpow : 2 ^ (((P ^ n₀ : ReducedFinPowerMonoid H) : Set H).ncard - 1) =
          2 ^ (((Q ^ n₀ : ReducedFinPowerMonoid K) : Set K).ncard - 1) :=
        h1.symm.trans ((bijOn_ncard_eq hbij).symm.trans h2)
      have hPpos : 1 ≤ ((P ^ n₀ : ReducedFinPowerMonoid H) : Set H).ncard :=
        (Set.ncard_pos (P ^ n₀).coe_finite).mpr (P ^ n₀).coe_nonempty
      have hQpos : 1 ≤ ((Q ^ n₀ : ReducedFinPowerMonoid K) : Set K).ncard :=
        (Set.ncard_pos (Q ^ n₀).coe_finite).mpr (Q ^ n₀).coe_nonempty
      have hexp := Nat.pow_right_injective (by decide : 1 < 2) hpow; omega
    have hPupper : ((P ^ n₀ : ReducedFinPowerMonoid H) : Set H).ncard ≤ n₀ + 1 :=
      ncard_pair_pow_le x n₀
    have hQlower := ncard_pow_chain_ge Q hQstrict n₀ hn₀_spec.1 le_rfl; omega
  · push Not at hstab
    obtain ⟨Y₁, Y₂, hHsub⟩ :=
      pair_sq_solutions_subset_pair (injective_pow_of_pair_pow_ne_succ hx hstab)
    have hKsub : {Z : ReducedFinPowerMonoid K | Z * Q ^ 2 = Q ^ 4} ⊆
        ({f Y₁, f Y₂} : Set (ReducedFinPowerMonoid K)) := by
      intro Z hZ; have hfZ : f.symm Z * P ^ 2 = P ^ 4 := by
        apply f.injective; rw [map_mul, map_pow, map_pow, f.apply_symm_apply]; exact hZ
      rcases hHsub hfZ with h1 | h2
      · exact Or.inl (by rw [← h1, f.apply_symm_apply])
      · rw [Set.mem_singleton_iff] at h2
        exact Or.inr (by rw [← h2, f.apply_symm_apply]; exact Set.mem_singleton Z)
    have hdiff_ge2 : 2 ≤ ((Q : Set K) \ {1}).ncard := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr Q.one_mem), Set.ncard_singleton]; omega
    obtain ⟨b, hb, c, hc, hbc⟩ := (Set.one_lt_ncard Q.coe_finite.sdiff).mp
      (by omega : 1 < ((Q : Set K) \ {1}).ncard)
    let Yb := sdiffSingleton (Q ^ 2) b hb.2; let Yc := sdiffSingleton (Q ^ 2) c hc.2
    have hbQ2 : b ∈ Q ^ 2 := by rw [sq]; exact mem_mul.mpr ⟨b, hb.1, 1, Q.one_mem, mul_one b⟩
    have hcQ2 : c ∈ Q ^ 2 := by rw [sq]; exact mem_mul.mpr ⟨c, hc.1, 1, Q.one_mem, mul_one c⟩
    have hYb_ne : Yb ≠ Q ^ 2 := fun h ↦ ((Set.ext_iff.mp (congrArg Subtype.val h) b).mpr hbQ2).2 rfl
    have hYc_ne : Yc ≠ Q ^ 2 := fun h ↦ ((Set.ext_iff.mp (congrArg Subtype.val h) c).mpr hcQ2).2 rfl
    have hYbc_ne : Yb ≠ Yc := fun h ↦
      ((Set.ext_iff.mp (congrArg Subtype.val h) c).mp ⟨hcQ2, hbc.symm⟩).2 rfl
    have h3sub : ({Q ^ 2, Yb, Yc} : Set (ReducedFinPowerMonoid K)) ⊆
        {Z : ReducedFinPowerMonoid K | Z * Q ^ 2 = Q ^ 4} := by
      rintro Z (rfl | rfl | rfl)
      · change Q ^ 2 * Q ^ 2 = Q ^ 4; rw [← pow_add]
      · exact sdiff_sq_mul_sq_eq_pow_four Q hb.1 hb.2
      · exact sdiff_sq_mul_sq_eq_pow_four Q hc.1 hc.2
    have h3card : ({Q ^ 2, Yb, Yc} : Set (ReducedFinPowerMonoid K)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · exact Set.mem_singleton_iff.not.mpr hYbc_ne
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        push Not; exact ⟨hYb_ne.symm, hYc_ne.symm⟩
    have h3le : 3 ≤ ({f Y₁, f Y₂} : Set (ReducedFinPowerMonoid K)).ncard :=
      h3card ▸ Set.ncard_le_ncard (h3sub.trans hKsub) ((Set.finite_singleton (f Y₂)).insert (f Y₁))
    have h2ge : ({f Y₁, f Y₂} : Set (ReducedFinPowerMonoid K)).ncard ≤ 2 :=
      (Set.ncard_insert_le (f Y₁) {f Y₂}).trans (by simp)
    omega

@[to_additive exists_addPair_apply]
private lemma exists_pair_apply {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) :
    ∃ y : K, f (pair x) = pair y := by
  by_cases hx : x = 1
  · subst hx; exact ⟨1, by simp⟩
  · obtain ⟨y, _, hy⟩ := ncard_eq_two_iff.mp (ncard_apply_pair_of_ne_one f hx); exact ⟨y, hy⟩

/-- **Proposition 2.1**: Every isomorphism
$f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ between the
reduced finitary power monoids of arbitrary monoids $H$ and $K$ induces a bijection $g : H \simeq K$
such that $f(\{1_H, x\}) = \{1_K, g(x)\}$ for every $x \in H$. -/
@[to_additive
/-- Additive counterpart of `exists_pullback_mulEquiv`: every
additive isomorphism
$f : \mathcal{P}_{\mathrm{fin}, 0}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}, 0}(K)$ induces a
bijection $g : H \simeq K$ such that $f(\{0_H, x\}) = \{0_K, g(x)\}$ for every $x \in H$. -/]
theorem exists_pullback_mulEquiv {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) :
    ∃ g : H ≃ K, ∀ x : H, f (pair x) = pair (g x) := by
  classical
  let toFun : H → K := fun x ↦ Classical.choose (exists_pair_apply f x)
  let invFun : K → H := fun y ↦ Classical.choose (exists_pair_apply f.symm y)
  have hto : ∀ x : H, f (pair x) = pair (toFun x) :=
    fun x ↦ Classical.choose_spec (exists_pair_apply f x)
  have hinv : ∀ y : K, f.symm (pair y) = pair (invFun y) :=
    fun y ↦ Classical.choose_spec (exists_pair_apply f.symm y)
  refine ⟨⟨toFun, invFun, fun x ↦ ?_, fun y ↦ ?_⟩, hto⟩
  · apply pair_inj.mp; rw [← hinv, ← hto, MulEquiv.symm_apply_apply]
  · apply pair_inj.mp; rw [← hto, ← hinv, MulEquiv.apply_symm_apply]

/-- The canonical pullback bijection $g : H \simeq K$ associated to an isomorphism
$f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$, uniquely
characterized by $f(\{1_H, x\}) = \{1_K, g(x)\}$. -/
@[to_additive addPullback
/-- The canonical additive pullback bijection $g : H \simeq K$ associated to an additive
isomorphism $f : \mathcal{P}_{\mathrm{fin}, 0}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}, 0}(K)$,
uniquely characterized by $f(\{0_H, x\}) = \{0_K, g(x)\}$. -/]
noncomputable def pullback {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) : H ≃ K :=
  Classical.choose (exists_pullback_mulEquiv f)

/-- Defining property of `pullback`: $f(\{1_H, x\}) = \{1_K, \mathrm{pullback}(f)(x)\}$. -/
@[to_additive (attr := simp, grind =) addPullback_pair
/-- Defining property of `addPullback`:
$f(\{0_H, x\}) = \{0_K, \mathrm{addPullback}(f)(x)\}$. -/]
theorem pullback_pair {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) :
    f (pair x) = pair (pullback f x) :=
  Classical.choose_spec (exists_pullback_mulEquiv f) x

/-- The pullback of any isomorphism sends $1_H$ to $1_K$. -/
@[to_additive (attr := simp, grind =) addPullback_zero
/-- The additive pullback of any additive isomorphism sends $0_H$ to $0_K$. -/]
theorem pullback_one {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) : pullback f 1 = 1 := by
  apply pair_inj.mp; rw [← pullback_pair, pair_one, map_one, pair_one]

/-- The pullback of the inverse isomorphism $f^{-1}$ is the inverse bijection
$\mathrm{pullback}(f)^{-1}$. -/
@[to_additive (attr := simp, grind =) addPullback_symm
/-- The additive pullback of the inverse additive isomorphism $f^{-1}$ is the inverse bijection
$\mathrm{addPullback}(f)^{-1}$. -/]
theorem pullback_symm {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) :
    pullback f.symm = (pullback f).symm := by
  ext y; apply pair_inj.mp
  have h1 := pullback_pair f.symm y; have h2 := pullback_pair f ((pullback f).symm y)
  rw [Equiv.apply_symm_apply] at h2; rw [← h1, ← h2, MulEquiv.symm_apply_apply]

/-- The pullback of the identity isomorphism is the identity bijection. -/
@[to_additive (attr := simp, grind =) addPullback_refl
/-- The additive pullback of the identity additive isomorphism is the identity bijection. -/]
theorem pullback_refl {H : Type*} [Monoid H] :
    pullback (MulEquiv.refl (ReducedFinPowerMonoid H)) = Equiv.refl H := by
  ext x; apply pair_inj.mp; rw [← pullback_pair, MulEquiv.refl_apply, Equiv.refl_apply]

/-- The pullback of a composition $f_1.\mathrm{trans}\, f_2$ is the composition of pullbacks. -/
@[to_additive (attr := simp, grind =) addPullback_trans
/-- The additive pullback of a composition $f_1.\mathrm{trans}\, f_2$ is the composition of
additive pullbacks. -/]
theorem pullback_trans {H K L : Type*} [Monoid H] [Monoid K] [Monoid L]
    (f₁ : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    (f₂ : ReducedFinPowerMonoid K ≃* ReducedFinPowerMonoid L) :
    pullback (f₁.trans f₂) = (pullback f₁).trans (pullback f₂) := by
  ext x; apply pair_inj.mp; simp only [← pullback_pair, MulEquiv.trans_apply, Equiv.trans_apply]

end PullbackRigidity

section AperiodicityDisjointness

@[to_additive]
private lemma injective_pow_of_not_isOfFinOrder {H : Type*} [CancelMonoid H] {a : H}
    (ha : ¬ IsOfFinOrder a) : Function.Injective (fun n : ℕ ↦ a ^ n) := by
  intro r s hrs; wlog hlt : r < s generalizing r s
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    exacts [rfl, (this hrs.symm hgt).symm]
  apply False.elim; apply ha; rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨s - r, Nat.sub_pos_of_lt hlt, ?_⟩
  apply mul_left_cancel (a := a ^ r); have hrs' : a ^ r = a ^ s := hrs
  rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hrs']

/-- **Lemma 2.2**: In a cancellative monoid $H$,
if $a \in H$ has infinite order and $X \in \mathcal{P}_{\mathrm{fin}, 1}(H)$, then there exists an
integer $N \ge 1$ such that $a^{in} X \cap a^{jn} X = \emptyset$ for all $n \ge N$ and all
distinct $i, j \in \mathbb{N}$. -/
@[to_additive exists_nsmul_vadd_disjoint_of_not_isOfFinAddOrder
/-- Additive counterpart of `exists_pow_mul_disjoint_of_not_isOfFinOrder`: in a cancellative
additive monoid $H$, if
$a \in H$ has infinite additive order and $X \in \mathcal{P}_{\mathrm{fin}, 0}(H)$, then there
exists $N \ge 1$ such that $(in \cdot a + X) \cap (jn \cdot a + X) = \emptyset$ for all
$n \ge N$ and all distinct $i, j \in \mathbb{N}$. -/]
theorem exists_pow_mul_disjoint_of_not_isOfFinOrder {H : Type*} [CancelMonoid H]
    {a : H} (ha : ¬ IsOfFinOrder a) (X : ReducedFinPowerMonoid H) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ i j : ℕ, i ≠ j →
      Disjoint ((fun x ↦ a ^ (i * n) * x) '' (X : Set H))
        ((fun x ↦ a ^ (j * n) * x) '' (X : Set H)) := by
  classical
  have hinj : Function.Injective (fun n : ℕ ↦ a ^ n) := injective_pow_of_not_isOfFinOrder ha
  let S : Set ℕ :=
    {n : ℕ | 1 ≤ n ∧ ¬ Disjoint (X : Set H) ((fun x ↦ a ^ n * x) '' (X : Set H))}
  have hSfin : S.Finite := by
    have hex : ∀ n ∈ S, ∃ p : H × H, p ∈ (X : Set H) ×ˢ (X : Set H) ∧ a ^ n * p.1 = p.2 := by
      rintro n ⟨_, hndisj⟩; obtain ⟨y, hyX, x, hxX, hyx⟩ := Set.not_disjoint_iff.mp hndisj
      exact ⟨(x, y), ⟨hxX, hyX⟩, hyx⟩
    let p : ℕ → H × H := fun n ↦ if h : n ∈ S then Classical.choose (hex n h) else (1, 1)
    have hp_spec : ∀ n ∈ S, p n ∈ (X : Set H) ×ˢ (X : Set H) ∧ a ^ n * (p n).1 = (p n).2 := by
      intro n hn; simp only [p, hn, ↓reduceDIte]; exact Classical.choose_spec (hex n hn)
    have hpinj : Set.InjOn p S := by
      intro r hr s hs hrs; have h1 := (hp_spec r hr).2; have h2 := (hp_spec s hs).2
      rw [hrs] at h1; exact hinj (mul_right_cancel (h1.trans h2.symm))
    exact ((X.coe_finite.prod X.coe_finite).subset (by
      rintro _ ⟨n, hn, rfl⟩; exact (hp_spec n hn).1)).of_finite_image hpinj
  let N : ℕ := hSfin.toFinset.sup id + 1
  refine ⟨N, Nat.le_add_left 1 _, fun n hn i j hij ↦ ?_⟩
  have hbase : ∀ m ≥ N, Disjoint (X : Set H) ((fun x ↦ a ^ m * x) '' (X : Set H)) := by
    intro m hm; by_contra hndisj
    have hmle : m ≤ hSfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hSfin.mem_toFinset.mpr ⟨by omega, hndisj⟩)
    omega
  wlog hlt : i < j generalizing i j
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    exacts [False.elim (hij rfl), (this j i hij.symm hgt).symm]
  rw [Set.disjoint_left]; rintro z ⟨u, huX, rfl⟩ ⟨v, hvX, heq⟩
  have heq' : a ^ (j * n) * v = a ^ (i * n) * u := heq
  have hmul : (j - i) * n + i * n = j * n := by rw [← Nat.add_mul, Nat.sub_add_cancel hlt.le]
  have hcancel : u = a ^ ((j - i) * n) * v := by
    apply mul_left_cancel (a := a ^ (i * n))
    rw [← mul_assoc, ← pow_add, add_comm (i * n), hmul, heq']
  have hgeN : N ≤ (j - i) * n := by have h1 : 1 ≤ j - i := Nat.sub_pos_of_lt hlt; nlinarith
  exact Set.disjoint_left.mp (hbase ((j - i) * n) hgeN) huX ⟨v, hvX, hcancel.symm⟩

end AperiodicityDisjointness

section OrderPreservation

/-- **Lemma 2.3 (first part, semigroup-order formulation)**:
In arbitrary monoids $H$ and $K$, if $a \in H$ has pairwise distinct powers $n \mapsto a^n$, then
its image $\mathrm{pullback}(f)(a) \in K$ also has pairwise distinct powers. -/
@[to_additive injective_nsmul_addPullback
/-- Additive counterpart of `injective_pow_pullback`: if
$n \mapsto n \cdot a$ is injective in $H$, then $n \mapsto n \cdot \mathrm{addPullback}(f)(a)$ is
injective in $K$. -/]
theorem injective_pow_pullback {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) {a : H}
    (ha : Function.Injective (fun n : ℕ ↦ a ^ n)) :
    Function.Injective (fun n : ℕ ↦ (pullback f a) ^ n) := by
  set b := pullback f a; intro r s hrs; wlog hlt : r < s generalizing r s
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    exacts [rfl, (this hrs.symm hgt).symm]
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, (Nat.sub_add_cancel (by omega : 1 ≤ s)).symm⟩
  have hrs' : b ^ r = b ^ (m + 1) := hrs
  have hpair_eq : (pair b) ^ (m + 1) = (pair b) ^ (m + 2) := by
    apply le_antisymm
    · intro z hz; rw [pow_succ]; exact mem_mul.mpr ⟨z, hz, 1, (pair b).one_mem, mul_one z⟩
    · intro z hz; obtain ⟨k, hk, rfl⟩ := (mem_pair_pow_iff b (m + 2) z).mp hz
      rcases Nat.le_succ_iff.mp hk with hkm1 | rfl
      · exact (mem_pair_pow_iff b (m + 1) (b ^ k)).mpr ⟨k, hkm1, rfl⟩
      · have hpow : b ^ (m + 2) = b ^ (r + 1) := by rw [pow_succ, ← hrs', ← pow_succ]
        rw [hpow]; exact (mem_pair_pow_iff b (m + 1) (b ^ (r + 1))).mpr ⟨r + 1, hlt, rfl⟩
  have hpair_a : (pair a) ^ (m + 1) = (pair a) ^ (m + 2) := by
    apply f.injective; rw [map_pow, map_pow, pullback_pair]; exact hpair_eq
  have hamem : a ^ (m + 2) ∈ (pair a) ^ (m + 1) :=
    hpair_a ▸ (mem_pair_pow_iff a (m + 2) (a ^ (m + 2))).mpr ⟨m + 2, le_rfl, rfl⟩
  obtain ⟨i, hi, hai⟩ := (mem_pair_pow_iff a (m + 1) (a ^ (m + 2))).mp hamem
  have heq : i = m + 2 := ha hai; omega

/-- **Lemma 2.3 (second part, semigroup-order formulation)**:
In arbitrary monoids $H$ and $K$, if $n \mapsto a^n$ is injective on $H$, then
$\mathrm{pullback}(f)(a^m) = \mathrm{pullback}(f)(a)^m$ for every $m \in \mathbb{N}$. -/
@[to_additive addPullback_nsmul_of_injective_nsmul
/-- Additive counterpart of `pullback_pow_of_injective_pow`: if
$n \mapsto n \cdot a$ is injective on $H$, then
$\mathrm{addPullback}(f)(m \cdot a) = m \cdot \mathrm{addPullback}(f)(a)$ for every
$m \in \mathbb{N}$. -/]
theorem pullback_pow_of_injective_pow {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) {a : H}
    (ha : Function.Injective (fun n : ℕ ↦ a ^ n)) (m : ℕ) :
    pullback f (a ^ m) = (pullback f a) ^ m := by
  set b := pullback f a
  have hb : Function.Injective (fun n : ℕ ↦ b ^ n) := injective_pow_pullback f ha
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · rw [pow_zero, pow_zero, pullback_one]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hmpos).symm⟩
  have hH : pair (a ^ (k + 1)) * (pair a) ^ k = (pair a) ^ (2 * k + 1) := by
    apply le_antisymm
    · intro z hz; obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hz
      obtain ⟨j, hj, rfl⟩ := (mem_pair_pow_iff a k v).mp hv
      rcases mem_pair_iff.mp hu with rfl | rfl
      · rw [one_mul]; exact (mem_pair_pow_iff a (2 * k + 1) (a ^ j)).mpr ⟨j, by omega, rfl⟩
      · rw [← pow_add]
        exact (mem_pair_pow_iff a (2 * k + 1) (a ^ (k + 1 + j))).mpr ⟨k + 1 + j, by omega, rfl⟩
    · intro z hz; obtain ⟨i, hi, rfl⟩ := (mem_pair_pow_iff a (2 * k + 1) z).mp hz
      by_cases hik : i ≤ k
      · exact mem_mul.mpr ⟨1, mem_pair_iff.mpr (Or.inl rfl),
          a ^ i, (mem_pair_pow_iff a k (a ^ i)).mpr ⟨i, hik, rfl⟩, one_mul _⟩
      · refine mem_mul.mpr ⟨a ^ (k + 1), mem_pair_iff.mpr (Or.inr rfl),
          a ^ (i - (k + 1)), (mem_pair_pow_iff a k _).mpr ⟨i - (k + 1), by omega, rfl⟩, ?_⟩
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hK : pair (pullback f (a ^ (k + 1))) * (pair b) ^ k = (pair b) ^ (2 * k + 1) := by
    have hf := congrArg f hH; simpa only [map_mul, map_pow, pullback_pair] using hf
  have hmem : pullback f (a ^ (k + 1)) ∈ (pair b) ^ (2 * k + 1) := by
    rw [← hK]; exact mem_mul.mpr ⟨pullback f (a ^ (k + 1)), mem_pair_iff.mpr (Or.inr rfl),
      1, ((pair b) ^ k).one_mem, mul_one _⟩
  obtain ⟨ℓ, _, hℓeq⟩ := (mem_pair_pow_iff b (2 * k + 1) _).mp hmem; rw [← hℓeq] at hK ⊢
  have hbound : ∀ t ≤ 2 * k + 1, ∃ j ≤ k, t = j ∨ t = ℓ + j := fun t ht ↦ by
    have htmem : b ^ t ∈ pair (b ^ ℓ) * (pair b) ^ k :=
      hK ▸ (mem_pair_pow_iff b (2 * k + 1) (b ^ t)).mpr ⟨t, ht, rfl⟩
    obtain ⟨u, hu, v, hv, heq⟩ := mem_mul.mp htmem
    obtain ⟨j, hj, rfl⟩ := (mem_pair_pow_iff b k v).mp hv
    rcases mem_pair_iff.mp hu with rfl | rfl
    · rw [one_mul] at heq; exact ⟨j, hj, Or.inl (hb heq.symm)⟩
    · rw [← pow_add] at heq; exact ⟨j, hj, Or.inr (hb heq.symm)⟩
  obtain ⟨j₁, hj₁, htop⟩ := hbound (2 * k + 1) le_rfl
  obtain ⟨j₂, hj₂, hmid⟩ := hbound (k + 1) (by omega)
  have hℓ : ℓ = k + 1 := by omega
  rw [hℓ]

/-- **Lemma 2.3 (first part)**: In cancellative monoids $H$ and
$K$, the pullback of an isomorphism $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$ maps elements of infinite order to elements of infinite order. -/
@[to_additive not_isOfFinAddOrder_addPullback
/-- Additive counterpart of `not_isOfFinOrder_pullback`: in
cancellative additive monoids $H$ and $K$, the additive pullback maps elements of infinite additive
order to elements of infinite additive order. -/]
theorem not_isOfFinOrder_pullback {H K : Type*} [CancelMonoid H] [CancelMonoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) {a : H} (ha : ¬ IsOfFinOrder a) :
    ¬ IsOfFinOrder (pullback f a) :=
  not_isOfFinOrder_of_injective_pow
    (injective_pow_pullback f (injective_pow_of_not_isOfFinOrder ha))

/-- **Lemma 2.3 (second part)**: In cancellative monoids $H$ and
$K$, if $a \in H$ has infinite order, then $\mathrm{pullback}(f)(a^m) = \mathrm{pullback}(f)(a)^m$
for all $m \in \mathbb{N}$. -/
@[to_additive addPullback_nsmul
/-- Additive counterpart of `pullback_pow`: in cancellative
additive monoids $H$ and $K$, if $a \in H$ has infinite additive order, then
$\mathrm{addPullback}(f)(m \cdot a) = m \cdot \mathrm{addPullback}(f)(a)$ for all
$m \in \mathbb{N}$. -/]
theorem pullback_pow {H K : Type*} [CancelMonoid H] [CancelMonoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) {a : H} (ha : ¬ IsOfFinOrder a)
    (m : ℕ) : pullback f (a ^ m) = (pullback f a) ^ m :=
  pullback_pow_of_injective_pow f (injective_pow_of_not_isOfFinOrder ha) m

end OrderPreservation

section RagoCardinalLemma

@[to_additive]
private lemma coe_pair_mul {M : Type*} [Monoid M] (c : M) (X : ReducedFinPowerMonoid M) :
    ((pair c * X : ReducedFinPowerMonoid M) : Set M) =
      (X : Set M) ∪ ((fun x ↦ c * x) '' (X : Set M)) := by
  ext z; simp only [coe_mul, coe_pair, Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_union, Set.mem_image]; constructor
  · rintro ⟨u, rfl | rfl, x, hx, rfl⟩
    exacts [Or.inl (by simpa using hx), Or.inr ⟨x, hx, rfl⟩]
  · rintro (hz | ⟨x, hx, rfl⟩)
    exacts [⟨1, Or.inl rfl, z, hz, one_mul z⟩, ⟨c, Or.inr rfl, x, hx, rfl⟩]

@[to_additive]
private lemma coe_pair_cube_mul {M : Type*} [Monoid M] (c : M) (A : ReducedFinPowerMonoid M) :
    (((pair c) ^ 3 * A : ReducedFinPowerMonoid M) : Set M) =
      (A : Set M) ∪ ((fun x ↦ c * x) '' (A : Set M)) ∪
        ((fun x ↦ c ^ 2 * x) '' (A : Set M)) ∪ ((fun x ↦ c ^ 3 * x) '' (A : Set M)) := by
  have h1 : (pair c) ^ 3 = pair c * (pair c * pair c) := by rw [← sq, ← pow_succ']
  have hc3 : c ^ 3 = c * (c * c) := by rw [← sq, ← pow_succ']
  rw [h1, mul_assoc, mul_assoc, coe_pair_mul, coe_pair_mul, coe_pair_mul]
  ext z; simp only [Set.mem_union, Set.mem_image]; constructor
  · rintro (h0 | ⟨x, h1, rfl⟩)
    · rcases h0 with (hA | ⟨x, hxA, rfl⟩) | ⟨x, hA | ⟨x, hxA, rfl⟩, rfl⟩
      exacts [Or.inl (Or.inl (Or.inl hA)), Or.inl (Or.inl (Or.inr ⟨x, hxA, rfl⟩)),
        Or.inl (Or.inl (Or.inr ⟨x, hA, rfl⟩)), Or.inl (Or.inr ⟨x, hxA, by rw [sq, mul_assoc]⟩)]
    · rcases h1 with (hA | ⟨x, hxA, rfl⟩) | ⟨x, hA | ⟨x, hxA, rfl⟩, rfl⟩
      exacts [Or.inl (Or.inl (Or.inr ⟨x, hA, rfl⟩)),
        Or.inl (Or.inr ⟨x, hxA, by rw [sq, mul_assoc]⟩),
        Or.inl (Or.inr ⟨x, hA, by rw [sq, mul_assoc]⟩),
        Or.inr ⟨x, hxA, by rw [hc3, mul_assoc, mul_assoc]⟩]
  · rintro (((hA | ⟨x, hxA, rfl⟩) | ⟨x, hxA, rfl⟩) | ⟨x, hxA, rfl⟩)
    exacts [Or.inl (Or.inl (Or.inl hA)), Or.inl (Or.inl (Or.inr ⟨x, hxA, rfl⟩)),
      Or.inl (Or.inr ⟨c * x, Or.inr ⟨x, hxA, rfl⟩, by rw [sq, mul_assoc]⟩),
      Or.inr ⟨c * (c * x), Or.inr ⟨c * x, Or.inr ⟨x, hxA, rfl⟩, rfl⟩,
        by rw [hc3, mul_assoc, mul_assoc]⟩]

@[to_additive ncard_addRago_solutions]
private lemma ncard_rago_solutions {M : Type*} [CancelMonoid M] {c : M}
    (A : ReducedFinPowerMonoid M)
    (hdisj : ∀ i j : ℕ, i < j → j ≤ 4 →
      Disjoint ((fun x ↦ c ^ i * x) '' (A : Set M)) ((fun x ↦ c ^ j * x) '' (A : Set M))) :
    {X : ReducedFinPowerMonoid M | pair c * X = (pair c) ^ 3 * A}.ncard =
      2 ^ (A : Set M).ncard := by
  let S₀ : Set M := (A : Set M); let S₁ : Set M := (fun x ↦ c * x) '' (A : Set M)
  let S₂ : Set M := (fun x ↦ c ^ 2 * x) '' (A : Set M)
  let S₃ : Set M := (fun x ↦ c ^ 3 * x) '' (A : Set M)
  let S₄ : Set M := (fun x ↦ c ^ 4 * x) '' (A : Set M)
  have hS₀ : S₀ = (fun x ↦ c ^ 0 * x) '' (A : Set M) := by simp [S₀]
  have hS₁ : S₁ = (fun x ↦ c ^ 1 * x) '' (A : Set M) := by simp [S₁]
  have hd01 : Disjoint S₀ S₁ := hS₀ ▸ hS₁ ▸ hdisj 0 1 (by omega) (by omega)
  have hd02 : Disjoint S₀ S₂ := hS₀ ▸ hdisj 0 2 (by omega) (by omega)
  have hd03 : Disjoint S₀ S₃ := hS₀ ▸ hdisj 0 3 (by omega) (by omega)
  have hd12 : Disjoint S₁ S₂ := hS₁ ▸ hdisj 1 2 (by omega) (by omega)
  have hd13 : Disjoint S₁ S₃ := hS₁ ▸ hdisj 1 3 (by omega) (by omega)
  have hd23 : Disjoint S₂ S₃ := hdisj 2 3 (by omega) (by omega)
  have hd04 : Disjoint S₀ S₄ := hS₀ ▸ hdisj 0 4 (by omega) (by omega)
  have hd14 : Disjoint S₁ S₄ := hS₁ ▸ hdisj 1 4 (by omega) (by omega)
  have hd24 : Disjoint S₂ S₄ := hdisj 2 4 (by omega) (by omega)
  have hd34 : Disjoint S₃ S₄ := hdisj 3 4 (by omega) (by omega)
  let φ : Set M → ReducedFinPowerMonoid M := fun V ↦
    ⟨S₀ ∪ S₂ ∪ (V ∩ S₁), ((A.coe_finite.union (A.coe_finite.image _)).union
      ((A.coe_finite.image _).subset Set.inter_subset_right)), Or.inl (Or.inl A.one_mem)⟩
  have hbij : Set.BijOn φ (𝒫 S₁)
      {X : ReducedFinPowerMonoid M | pair c * X = (pair c) ^ 3 * A} := by
    refine ⟨fun V hV ↦ ?_, fun V₁ hV₁ V₂ hV₂ hEq ↦ ?_, fun X hX ↦ ?_⟩
    · apply SetLike.coe_injective; rw [coe_pair_mul, coe_pair_cube_mul]
      change (S₀ ∪ S₂ ∪ (V ∩ S₁)) ∪ (fun x ↦ c * x) '' (S₀ ∪ S₂ ∪ (V ∩ S₁)) = S₀ ∪ S₁ ∪ S₂ ∪ S₃
      ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_image, S₀, S₁, S₂, S₃]
      constructor
      · rintro (((hz | ⟨x, hx, rfl⟩) | ⟨_, x, hx, rfl⟩) |
            ⟨y, (hy | ⟨x, hx, rfl⟩) | ⟨_, x, hx, rfl⟩, rfl⟩)
        exacts [Or.inl (Or.inl (Or.inl hz)), Or.inl (Or.inr ⟨x, hx, rfl⟩),
          Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)), Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)),
          Or.inr ⟨x, hx, by rw [← mul_assoc, ← pow_succ']⟩,
          Or.inl (Or.inr ⟨x, hx, by rw [← mul_assoc, ← sq]⟩)]
      · rintro (((hz | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
        exacts [Or.inl (Or.inl (Or.inl hz)), Or.inr ⟨x, Or.inl (Or.inl hx), rfl⟩,
          Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)),
          Or.inr ⟨c ^ 2 * x, Or.inl (Or.inr ⟨x, hx, rfl⟩), by rw [← mul_assoc, ← pow_succ']⟩]
    · have hcoe : S₀ ∪ S₂ ∪ V₁ = S₀ ∪ S₂ ∪ V₂ := by
        have h := congrArg Subtype.val hEq; change S₀ ∪ S₂ ∪ (V₁ ∩ S₁) = S₀ ∪ S₂ ∪ (V₂ ∩ S₁) at h
        rwa [Set.inter_eq_left.mpr hV₁, Set.inter_eq_left.mpr hV₂] at h
      ext x; refine ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
      · rcases (hcoe ▸ Or.inr hx₁ : x ∈ S₀ ∪ S₂ ∪ V₂) with (hx0 | hx2) | hx₂
        exacts [False.elim (Set.disjoint_left.mp hd01 hx0 (hV₁ hx₁)),
          False.elim (Set.disjoint_left.mp hd12 (hV₁ hx₁) hx2), hx₂]
      · rcases (hcoe.symm ▸ Or.inr hx₂ : x ∈ S₀ ∪ S₂ ∪ V₁) with (hx0 | hx2) | hx₁
        exacts [False.elim (Set.disjoint_left.mp hd01 hx0 (hV₂ hx₂)),
          False.elim (Set.disjoint_left.mp hd12 (hV₂ hx₂) hx2), hx₁]
    · change pair c * X = (pair c) ^ 3 * A at hX
      have hXeq : (X : Set M) ∪ ((fun x ↦ c * x) '' (X : Set M)) = S₀ ∪ S₁ ∪ S₂ ∪ S₃ := by
        have h := congrArg Subtype.val hX
        change ((pair c * X : ReducedFinPowerMonoid M) : Set M) =
          (((pair c) ^ 3 * A : ReducedFinPowerMonoid M) : Set M) at h
        rwa [coe_pair_mul, coe_pair_cube_mul] at h
      have hdXS₃ : Disjoint (X : Set M) S₃ := by
        rw [Set.disjoint_left]; rintro z hzX ⟨y, hyA, rfl⟩
        have hcz : c * (c ^ 3 * y) ∈ S₀ ∪ S₁ ∪ S₂ ∪ S₃ := hXeq ▸ Or.inr ⟨c ^ 3 * y, hzX, rfl⟩
        have hcz4 : c * (c ^ 3 * y) ∈ S₄ := ⟨y, hyA, by rw [← mul_assoc, ← pow_succ']⟩
        rcases hcz with ((h0 | h1) | h2) | h3
        exacts [Set.disjoint_left.mp hd04 h0 hcz4, Set.disjoint_left.mp hd14 h1 hcz4,
          Set.disjoint_left.mp hd24 h2 hcz4, Set.disjoint_left.mp hd34 h3 hcz4]
      have hXsub : (X : Set M) ⊆ S₀ ∪ S₁ ∪ S₂ := fun z hzX ↦
        (hXeq ▸ Or.inl hzX : z ∈ S₀ ∪ S₁ ∪ S₂ ∪ S₃).resolve_right fun hz3 ↦
          Set.disjoint_left.mp hdXS₃ hzX hz3
      have hcXsub : (fun x ↦ c * x) '' (X : Set M) ⊆ S₁ ∪ S₂ ∪ S₃ := by
        rintro _ ⟨z, hzX, rfl⟩; rcases hXsub hzX with (hzA | ⟨y, hyA, rfl⟩) | ⟨y, hyA, rfl⟩
        · exact Or.inl (Or.inl ⟨z, hzA, rfl⟩)
        · dsimp only; rw [← mul_assoc, ← sq]; exact Or.inl (Or.inr ⟨y, hyA, rfl⟩)
        · dsimp only; rw [← mul_assoc, ← pow_succ']; exact Or.inr ⟨y, hyA, rfl⟩
      have hS₀X : S₀ ⊆ (X : Set M) := fun z hz0 ↦
        (hXeq.symm ▸ Or.inl (Or.inl (Or.inl hz0)) :
          z ∈ (X : Set M) ∪ ((fun x ↦ c * x) '' (X : Set M))).resolve_right fun hzcX ↦ by
            rcases hcXsub hzcX with (hz1 | hz2) | hz3
            exacts [Set.disjoint_left.mp hd01 hz0 hz1, Set.disjoint_left.mp hd02 hz0 hz2,
              Set.disjoint_left.mp hd03 hz0 hz3]
      have hS₂X : S₂ ⊆ (X : Set M) := by
        rintro _ ⟨y, hyA, rfl⟩; have hz3 : c ^ 3 * y ∈ S₃ := ⟨y, hyA, rfl⟩
        rcases (hXeq.symm ▸ Or.inr hz3 :
            c ^ 3 * y ∈ (X : Set M) ∪ ((fun x ↦ c * x) '' (X : Set M))) with
          hzX | ⟨x, hxX, hcx⟩
        · exact False.elim (Set.disjoint_left.mp hdXS₃ hzX hz3)
        · have hcx' : c * (c ^ 2 * y) = c * x := by rw [← mul_assoc, ← pow_succ']; exact hcx.symm
          have hxeq : c ^ 2 * y = x := mul_left_cancel hcx'; dsimp only; rw [hxeq]; exact hxX
      refine ⟨(X : Set M) ∩ S₁, Set.inter_subset_right, SetLike.coe_injective ?_⟩
      change S₀ ∪ S₂ ∪ (((X : Set M) ∩ S₁) ∩ S₁) = (X : Set M)
      rw [Set.inter_assoc, Set.inter_self]; ext z; refine ⟨?_, fun hzX ↦ ?_⟩
      · rintro ((hz0 | hz2) | ⟨hzX, _⟩); exacts [hS₀X hz0, hS₂X hz2, hzX]
      · rcases hXsub hzX with (hz0 | hz1) | hz2
        exacts [Or.inl (Or.inl hz0), Or.inr ⟨hzX, hz1⟩, Or.inl (Or.inr hz2)]
  rw [bijOn_ncard_eq hbij, Set.ncard_powerset S₁ (A.coe_finite.image _)]
  congr 1; exact Set.ncard_image_of_injective _ (mul_right_injective c)

/-- **Proposition 2.4** (`\label{prop:rago-cardinal-lemma}`, Rago's cardinal lemma): If $H$ and
$K$ are cancellative monoids and $H$ contains at least one element of infinite order, then every
isomorphism $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ is
cardinality-preserving: $|f(A)| = |A|$ for all $A \in \mathcal{P}_{\mathrm{fin}, 1}(H)$. -/
@[to_additive ncard_addApply_eq
/-- Additive counterpart of `ncard_apply_eq` (`\label{prop:rago-cardinal-lemma}`, Rago's cardinal
lemma): if $H$ and $K$ are cancellative additive monoids and $H$ contains an element of infinite
additive order, then every additive isomorphism
$f : \mathcal{P}_{\mathrm{fin}, 0}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}, 0}(K)$ preserves set
cardinalities: $|f(A)| = |A|$ for all $A \in \mathcal{P}_{\mathrm{fin}, 0}(H)$. -/]
theorem ncard_apply_eq {H K : Type*} [CancelMonoid H] [CancelMonoid K]
    (hinf : ∃ a : H, ¬ IsOfFinOrder a) (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    (A : ReducedFinPowerMonoid H) : (f A : Set K).ncard = (A : Set H).ncard := by
  obtain ⟨a, ha⟩ := hinf; set b := pullback f a
  have hb : ¬ IsOfFinOrder b := not_isOfFinOrder_pullback f ha
  obtain ⟨N₁, _, hN₁⟩ := exists_pow_mul_disjoint_of_not_isOfFinOrder ha A
  obtain ⟨N₂, _, hN₂⟩ := exists_pow_mul_disjoint_of_not_isOfFinOrder hb (f A)
  let n : ℕ := max N₁ N₂
  have hdisjH : ∀ i j : ℕ, i < j → j ≤ 4 →
      Disjoint ((fun x ↦ (a ^ n) ^ i * x) '' (A : Set H))
        ((fun x ↦ (a ^ n) ^ j * x) '' (A : Set H)) := fun i j hij _ ↦ by
    simpa only [← pow_mul, mul_comm n] using hN₁ n (le_max_left N₁ N₂) i j hij.ne
  have hdisjK : ∀ i j : ℕ, i < j → j ≤ 4 →
      Disjoint ((fun y ↦ (b ^ n) ^ i * y) '' ((f A : ReducedFinPowerMonoid K) : Set K))
        ((fun y ↦ (b ^ n) ^ j * y) '' ((f A : ReducedFinPowerMonoid K) : Set K)) :=
    fun i j hij _ ↦ by
      simpa only [← pow_mul, mul_comm n] using hN₂ n (le_max_right N₁ N₂) i j hij.ne
  have hbij : Set.BijOn f
      {X : ReducedFinPowerMonoid H | pair (a ^ n) * X = (pair (a ^ n)) ^ 3 * A}
      {Y : ReducedFinPowerMonoid K | pair (b ^ n) * Y = (pair (b ^ n)) ^ 3 * f A} := by
    refine ⟨fun X hX ↦ ?_, f.injective.injOn, fun Y hY ↦ ⟨f.symm Y, ?_, f.apply_symm_apply Y⟩⟩
    · change pair (a ^ n) * X = (pair (a ^ n)) ^ 3 * A at hX
      change pair (b ^ n) * f X = (pair (b ^ n)) ^ 3 * f A
      rw [← pullback_pow f ha n, ← pullback_pair f (a ^ n), ← map_pow, ← map_mul, ← map_mul, hX]
    · change pair (a ^ n) * f.symm Y = (pair (a ^ n)) ^ 3 * A; apply f.injective
      rw [map_mul, map_mul, map_pow, pullback_pair, pullback_pow f ha n, f.apply_symm_apply]
      exact hY
  have hcardH := ncard_rago_solutions A hdisjH; have hcardK := ncard_rago_solutions (f A) hdisjK
  rw [bijOn_ncard_eq hbij] at hcardK
  exact Nat.pow_right_injective (by decide : 1 < 2) (hcardK.symm.trans hcardH)

end RagoCardinalLemma

end Papers.arxiv_2607_23301
