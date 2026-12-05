module

/- Source paper attribution (adapted work):
   Adapted from: Salvatore Tringali and Weihao Yan, "Torsion groups and the
   Bienvenu--Geroldinger conjecture", arXiv:2601.19592,
   https://arxiv.org/abs/2601.19592 (published in Bull. Lond. Math. Soc. 58 (2026),
   No. 7, e70439, DOI: 10.1112/blms.70439). Copyright (c) 2026 Salvatore Tringali
   and Weihao Yan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Data.Set.Finite.Powerset

/-!
# The Two-to-Two Property and Pullbacks of Power Monoid Isomorphisms

This module proves that every multiplicative isomorphism between reduced finitary power monoids
of arbitrary monoids maps $2$-element subsets to $2$-element subsets, and consequently induces a
unique bijection — the pullback — between the underlying monoids.

## Main declarations

- `Papers.arxiv_2601_19592.sdiff_pow_mul_eq_pow`: for $1 \in S \subseteq M$, $T \subseteq S$ with
  $1 \notin T$, and $n \ge 3$, $(S^{n-1} \setminus T) S = S^n$.
- `Papers.arxiv_2601_19592.card_solutions_mul_eq_pow_ge`: the equation $A S = S^n$ ($n \ge 3$)
  has at least $2^{|S \setminus \{1\}|}$ solutions $A$ in the reduced power monoid
  $\mathcal{P}_1(M)$ (i.e., $A \in \mathcal{P}(M)$ with $1 \in A$).
- `Papers.arxiv_2601_19592.reducedFin_sdiff_pow_mul_eq_pow`,
  `Papers.arxiv_2601_19592.finite_solutions_mul_eq_pow`,
  `Papers.arxiv_2601_19592.ncard_solutions_mul_eq_pow_ge`: finitary counterparts in
  $\mathcal{P}_{\mathrm{fin}, 1}(M)$.
- `Papers.arxiv_2601_19592.ncard_map_eq_two_of_ncard_eq_two`: every isomorphism
  $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ maps every
  $2$-element set to a $2$-element set.
- `Papers.arxiv_2601_19592.existsUnique_bijective_map_pair`: every isomorphism
  $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ induces a
  unique bijection $g : H \to K$ satisfying $f(\{1_H, x\}) = \{1_K, g(x)\}$ for all $x \in H$.
- `Papers.arxiv_2601_19592.pullback`: the pullback equivalence $H \simeq K$ of an isomorphism
  $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$, together with
  its functorial and evaluation API (`Papers.arxiv_2601_19592.map_pair_eq_pair_pullback`,
  `Papers.arxiv_2601_19592.pullback_one`, `Papers.arxiv_2601_19592.pullback_symm`,
  `Papers.arxiv_2601_19592.pullback_refl`, `Papers.arxiv_2601_19592.pullback_trans`,
  `Papers.arxiv_2601_19592.pullback_congr`, `Papers.arxiv_2601_19592.pullback_eq_iff`).

## Source correspondence

- Paper: S. Tringali and W. Yan, *Torsion groups and the Bienvenu–Geroldinger conjecture*,
  `arXiv:2601.19592` (`03_pullback.tex`, Section 3).
  - : `Papers.arxiv_2601_19592.sdiff_pow_mul_eq_pow`,
    `Papers.arxiv_2601_19592.card_solutions_mul_eq_pow_ge`,
    `Papers.arxiv_2601_19592.reducedFin_sdiff_pow_mul_eq_pow`,
    `Papers.arxiv_2601_19592.finite_solutions_mul_eq_pow`,
    `Papers.arxiv_2601_19592.ncard_solutions_mul_eq_pow_ge`.
  - :
    `Papers.arxiv_2601_19592.ncard_map_eq_two_of_ncard_eq_two`.
  - :
    `Papers.arxiv_2601_19592.existsUnique_bijective_map_pair`,
    `Papers.arxiv_2601_19592.pullback_one`.
  - : `Papers.arxiv_2601_19592.pullback`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19592

open ReducedFinPowerMonoid
open scoped Pointwise Cardinal

section RepresentationCount

private lemma subset_pow_mono_of_one_mem {M : Type*} [Monoid M] {S : Set M}
    (h1S : (1 : M) ∈ S) : Monotone (fun n : ℕ ↦ S ^ n) := by
  refine monotone_nat_of_le_succ fun n x hx ↦ ?_
  rw [pow_succ]
  exact ⟨x, hx, 1, h1S, mul_one x⟩

private lemma one_mem_pow_of_one_mem {M : Type*} [Monoid M] {S : Set M}
    (h1S : (1 : M) ∈ S) (n : ℕ) : (1 : M) ∈ S ^ n := by
  have h0 : (1 : M) ∈ S ^ 0 := by rw [pow_zero]; exact Set.mem_singleton 1
  exact subset_pow_mono_of_one_mem h1S (Nat.zero_le n) h0

private lemma subset_pow_of_one_mem {M : Type*} [Monoid M] {S : Set M}
    (h1S : (1 : M) ∈ S) {n : ℕ} (hn : 1 ≤ n) : S ⊆ S ^ n := by
  simpa only [pow_one] using subset_pow_mono_of_one_mem h1S hn

/-- For a monoid $M$, a subset $S \subseteq M$ containing $1$, any $T \subseteq S$ with
$1 \notin T$, and any integer $n \ge 3$, we have $(S^{n-1} \setminus T) S = S^n$. -/
lemma sdiff_pow_mul_eq_pow {M : Type*} [Monoid M] {S T : Set M}
    (h1S : (1 : M) ∈ S) (hTS : T ⊆ S) (h1T : (1 : M) ∉ T) {n : ℕ} (hn : 3 ≤ n) :
    (S ^ (n - 1) \ T) * S = S ^ n := by
  classical
  have hmono := subset_pow_mono_of_one_mem h1S
  have hsub_add : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  refine Set.Subset.antisymm ?_ ?_
  · calc (S ^ (n - 1) \ T) * S ⊆ S ^ (n - 1) * S := Set.mul_subset_mul_right Set.sdiff_subset
      _ = S ^ (n - 1 + 1) := (pow_succ S (n - 1)).symm
      _ = S ^ n := by rw [hsub_add]
  · intro z hz
    have hex : ∃ k : ℕ, z ∈ S ^ k := ⟨n, hz⟩
    let k := Nat.find hex
    have hk_mem : z ∈ S ^ k := Nat.find_spec hex
    have hk_min : ∀ i < k, z ∉ S ^ i := fun i hi ↦ Nat.find_min hex hi
    have hk_le : k ≤ n := Nat.find_min' hex hz
    by_cases hk1 : k ≤ 1
    · have hzS : z ∈ S := by simpa only [pow_one] using hmono hk1 hk_mem
      exact ⟨1, ⟨one_mem_pow_of_one_mem h1S (n - 1), h1T⟩, z, hzS, one_mul z⟩
    · by_cases hkn : k ≤ n - 1
      · have hzT : z ∉ T := fun hT ↦
          hk_min 1 (by omega) (by simpa only [pow_one] using hTS hT)
        exact ⟨z, ⟨hmono hkn hk_mem, hzT⟩, 1, h1S, mul_one z⟩
      · have hkeq : k = n := by omega
        have hzmul : z ∈ S ^ (n - 1) * S := by
          rwa [← pow_succ, hsub_add]
        obtain ⟨z', hz', s, hs, rfl⟩ := Set.mem_mul.mp hzmul
        have hz'T : z' ∉ T := fun hT ↦
          hk_min 2 (by omega) (by rw [sq]; exact ⟨z', hTS hT, s, hs, rfl⟩)
        exact ⟨z', ⟨hz', hz'T⟩, s, hs, rfl⟩

/-- For a monoid $M$, a subset $S \subseteq M$ containing $1$ (viewed as an element of
`ReducedPowerMonoid M`), and $n \ge 3$, the equation $A S = S^n$ has at least
$2^{|S \setminus \{1\}|}$ solutions $A$ in the reduced power monoid $\mathcal{P}_1(M)$
(i.e., $A \in \mathcal{P}(M)$ with $1 \in A$). -/
theorem card_solutions_mul_eq_pow_ge {M : Type*} [Monoid M] (S : ReducedPowerMonoid M)
    {n : ℕ} (hn : 3 ≤ n) :
    (2 : Cardinal) ^ (#((S : Set M) \ {1} : Set M)) ≤
      #{A : ReducedPowerMonoid M | A * S = S ^ n} := by
  let f : ↥(𝒫 ((S : Set M) \ {1})) →
      ↥{A : ReducedPowerMonoid M | A * S = S ^ n} :=
    fun T ↦
      let A : ReducedPowerMonoid M :=
        ⟨((S ^ (n - 1) : ReducedPowerMonoid M) : Set M) \ T.1,
          ⟨(S ^ (n - 1)).one_mem, fun h1 ↦ (T.2 h1).2 (Set.mem_singleton 1)⟩⟩
      ⟨A, SetLike.coe_injective (by
        change (((S ^ (n - 1) : ReducedPowerMonoid M) : Set M) \ T.1) * (S : Set M) =
          ((S ^ n : ReducedPowerMonoid M) : Set M)
        rw [ReducedPowerMonoid.coe_pow, ReducedPowerMonoid.coe_pow]
        exact sdiff_pow_mul_eq_pow S.one_mem (T.2.trans Set.sdiff_subset)
          (fun h1 ↦ (T.2 h1).2 (Set.mem_singleton 1)) hn)⟩
  have hf_inj : Function.Injective f := by
    intro T₁ T₂ hEq
    have hset : ((S ^ (n - 1) : ReducedPowerMonoid M) : Set M) \ T₁.1 =
        ((S ^ (n - 1) : ReducedPowerMonoid M) : Set M) \ T₂.1 :=
      congrArg (fun x ↦ (x.1 : Set M)) hEq
    have hsub : (S : Set M) ⊆ ((S ^ (n - 1) : ReducedPowerMonoid M) : Set M) := by
      rw [ReducedPowerMonoid.coe_pow]
      exact subset_pow_of_one_mem S.one_mem (by omega)
    have hT₁ : T₁.1 ⊆ ((S ^ (n - 1) : ReducedPowerMonoid M) : Set M) :=
      (T₁.2.trans Set.sdiff_subset).trans hsub
    have hT₂ : T₂.1 ⊆ ((S ^ (n - 1) : ReducedPowerMonoid M) : Set M) :=
      (T₂.2.trans Set.sdiff_subset).trans hsub
    apply Subtype.ext
    rw [← sdiff_sdiff_eq_self hT₁, ← sdiff_sdiff_eq_self hT₂, hset]
  rw [← Cardinal.mk_powerset]
  exact Cardinal.mk_le_of_injective hf_inj

private lemma left_subset_mul {M : Type*} [MulOneClass M] (X Y : ReducedFinPowerMonoid M) :
    (X : Set M) ⊆ (X * Y : ReducedFinPowerMonoid M) :=
  fun x hx ↦ mem_mul.mpr ⟨x, hx, 1, Y.one_mem, mul_one x⟩

private lemma subset_pow_mono {M : Type*} [Monoid M] (X : ReducedFinPowerMonoid M) :
    Monotone (fun n : ℕ ↦ ((X ^ n : ReducedFinPowerMonoid M) : Set M)) := by
  intro i j hij
  simpa only [coe_pow] using subset_pow_mono_of_one_mem X.one_mem hij

/-- Bundled finitary version of `Papers.arxiv_2601_19592.sdiff_pow_mul_eq_pow`: if
$S, Q \in \mathcal{P}_{\mathrm{fin}, 1}(M)$, $T \subseteq S$, $n \ge 3$, and
$Q = S^{n-1} \setminus T$, then $Q S = S^n$ in $\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
lemma reducedFin_sdiff_pow_mul_eq_pow {M : Type*} [Monoid M] {S Q : ReducedFinPowerMonoid M}
    {T : Set M} (hTS : T ⊆ (S : Set M)) {n : ℕ} (hn : 3 ≤ n)
    (hQ : (Q : Set M) = ((S ^ (n - 1) : ReducedFinPowerMonoid M) : Set M) \ T) :
    Q * S = S ^ n := by
  have h1T : (1 : M) ∉ T := fun h1 ↦ (hQ ▸ SetLike.mem_coe.mpr Q.one_mem).2 h1
  apply SetLike.coe_injective
  rw [coe_mul, hQ, coe_pow, coe_pow]
  exact sdiff_pow_mul_eq_pow S.one_mem hTS h1T hn

/-- For any $S \in \mathcal{P}_{\mathrm{fin}, 1}(M)$ and $n \in \mathbb{N}$, the solution set
$\{A \in \mathcal{P}_{\mathrm{fin}, 1}(M) \mid A S = S^n\}$ is finite. -/
lemma finite_solutions_mul_eq_pow {M : Type*} [Monoid M] (S : ReducedFinPowerMonoid M) (n : ℕ) :
    {A : ReducedFinPowerMonoid M | A * S = S ^ n}.Finite := by
  refine ((S ^ n).coe_finite.powerset.preimage SetLike.coe_injective.injOn).subset ?_
  intro A hA
  change A * S = S ^ n at hA
  change (A : Set M) ⊆ (S ^ n : ReducedFinPowerMonoid M)
  exact hA ▸ left_subset_mul A S

private def sdiffPowSet {M : Type*} [Monoid M] (S : ReducedFinPowerMonoid M) (m : ℕ) :
    Set (ReducedFinPowerMonoid M) :=
  {A | ∃ T ⊆ (S : Set M) \ {1},
    (A : Set M) = ((S ^ m : ReducedFinPowerMonoid M) : Set M) \ T}

private lemma ncard_sdiffPowSet {M : Type*} [Monoid M] (S : ReducedFinPowerMonoid M)
    {m : ℕ} (hm : 1 ≤ m) :
    (sdiffPowSet S m).ncard = 2 ^ ((S : Set M).ncard - 1) := by
  have himg : (Subtype.val '' sdiffPowSet S m : Set (Set M)) =
      (fun T ↦ ((S ^ m : ReducedFinPowerMonoid M) : Set M) \ T) ''
        𝒫 ((S : Set M) \ {1}) := by
    ext U
    constructor
    · rintro ⟨A, ⟨T, hT, hAT⟩, rfl⟩
      exact ⟨T, hT, hAT.symm⟩
    · rintro ⟨T, hT, rfl⟩
      have h1T : (1 : M) ∉ T := fun h1 ↦ (hT h1).2 (Set.mem_singleton 1)
      let A : ReducedFinPowerMonoid M :=
        ⟨((S ^ m : ReducedFinPowerMonoid M) : Set M) \ T,
          (S ^ m).coe_finite.sdiff, ⟨(S ^ m).one_mem, h1T⟩⟩
      exact ⟨A, ⟨T, hT, rfl⟩, rfl⟩
  have hinj : Set.InjOn (fun T ↦ ((S ^ m : ReducedFinPowerMonoid M) : Set M) \ T)
      (𝒫 ((S : Set M) \ {1})) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    have hsub : (S : Set M) ⊆ ((S ^ m : ReducedFinPowerMonoid M) : Set M) := by
      simpa only [pow_one] using subset_pow_mono S hm
    have h1 : T₁ ⊆ ((S ^ m : ReducedFinPowerMonoid M) : Set M) :=
      (hT₁.trans Set.sdiff_subset).trans hsub
    have h2 : T₂ ⊆ ((S ^ m : ReducedFinPowerMonoid M) : Set M) :=
      (hT₂.trans Set.sdiff_subset).trans hsub
    dsimp only at hEq
    rw [← sdiff_sdiff_eq_self h1, ← sdiff_sdiff_eq_self h2, hEq]
  have hfin : ((S : Set M) \ {1}).Finite := S.coe_finite.sdiff
  calc (sdiffPowSet S m).ncard
      = (Subtype.val '' sdiffPowSet S m : Set (Set M)).ncard :=
        (Set.ncard_image_of_injective _ SetLike.coe_injective).symm
    _ = ((fun T ↦ ((S ^ m : ReducedFinPowerMonoid M) : Set M) \ T) ''
          𝒫 ((S : Set M) \ {1})).ncard := by rw [himg]
    _ = (𝒫 ((S : Set M) \ {1})).ncard := hinj.ncard_image
    _ = 2 ^ ((S : Set M) \ {1}).ncard := Set.ncard_powerset _ hfin
    _ = 2 ^ ((S : Set M).ncard - 1) := by
        rw [Set.ncard_sdiff_singleton_of_mem S.one_mem]

private lemma sdiffPowSet_subset_solutions {M : Type*} [Monoid M]
    (S : ReducedFinPowerMonoid M) {n : ℕ} (hn : 3 ≤ n) :
    sdiffPowSet S (n - 1) ⊆ {A : ReducedFinPowerMonoid M | A * S = S ^ n} := by
  rintro A ⟨T, hT, hAT⟩
  exact reducedFin_sdiff_pow_mul_eq_pow (hT.trans Set.sdiff_subset) hn hAT

/-- For any $S \in \mathcal{P}_{\mathrm{fin}, 1}(M)$ and $n \ge 3$, the equation $A S = S^n$ has
at least $2^{|S| - 1}$ solutions $A$ in $\mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
theorem ncard_solutions_mul_eq_pow_ge {M : Type*} [Monoid M] (S : ReducedFinPowerMonoid M)
    {n : ℕ} (hn : 3 ≤ n) :
    2 ^ ((S : Set M).ncard - 1) ≤ {A : ReducedFinPowerMonoid M | A * S = S ^ n}.ncard := by
  rw [← ncard_sdiffPowSet S (m := n - 1) (by omega)]
  exact Set.ncard_le_ncard (sdiffPowSet_subset_solutions S hn) (finite_solutions_mul_eq_pow S n)

end RepresentationCount

section TwoToTwoProperty

private lemma ncard_pair_le_two {α : Type*} (a b : α) : ({a, b} : Set α).ncard ≤ 2 :=
  (Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton])

private lemma mem_pair_pow_iff {M : Type*} [Monoid M] {x y : M} {n : ℕ} :
    y ∈ (pair x) ^ n ↔ ∃ i ≤ n, x ^ i = y := by
  induction n generalizing y with
  | zero =>
    simp only [pow_zero, mem_one_iff, Nat.le_zero, exists_eq_left]
    exact eq_comm
  | succ n ih =>
    rw [pow_succ, mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨i, hi, rfl⟩ := ih.mp ha
      rcases mem_pair_iff.mp hb with hb1 | hbx
      · rw [hb1]
        exact ⟨i, Nat.le_succ_of_le hi, (mul_one _).symm⟩
      · rw [hbx]
        exact ⟨i + 1, Nat.succ_le_succ hi, pow_succ x i⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact ⟨x ^ n, ih.mpr ⟨n, le_rfl, rfl⟩, x, mem_pair_iff.mpr (Or.inr rfl),
          (pow_succ x n).symm⟩
      · exact ⟨x ^ i, ih.mpr ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩, 1,
          mem_pair_iff.mpr (Or.inl rfl), mul_one _⟩

private lemma coe_pair_sq {M : Type*} [Monoid M] (x : M) :
    ((pair x ^ 2 : ReducedFinPowerMonoid M) : Set M) = {1, x, x ^ 2} := by
  ext y
  change y ∈ pair x ^ 2 ↔ _
  rw [mem_pair_pow_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact Or.inl (pow_zero x)
    · exact Or.inr (Or.inl (pow_one x))
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, pow_zero x⟩
    · exact ⟨1, by omega, pow_one _⟩
    · exact ⟨2, le_rfl, rfl⟩

private lemma coe_pair_cube {M : Type*} [Monoid M] (x : M) :
    ((pair x ^ 3 : ReducedFinPowerMonoid M) : Set M) = {1, x, x ^ 2, x ^ 3} := by
  ext y
  change y ∈ pair x ^ 3 ↔ _
  rw [mem_pair_pow_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact Or.inl (pow_zero x)
    · exact Or.inr (Or.inl (pow_one x))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, pow_zero x⟩
    · exact ⟨1, by omega, pow_one _⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, le_rfl, rfl⟩

private lemma coe_pair_pow_four {M : Type*} [Monoid M] (x : M) :
    ((pair x ^ 4 : ReducedFinPowerMonoid M) : Set M) = {1, x, x ^ 2, x ^ 3, x ^ 4} := by
  ext y
  change y ∈ pair x ^ 4 ↔ _
  rw [mem_pair_pow_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (pow_zero x)
    · exact Or.inr (Or.inl (pow_one x))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, pow_zero x⟩
    · exact ⟨1, by omega, pow_one _⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, le_rfl, rfl⟩

private lemma ncard_solutions_pair_le_two_of_sq_mem {M : Type*} [Monoid M] {x : M}
    (h2 : x ^ 2 ∈ ({1, x} : Set M)) :
    {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3}.ncard ≤ 2 := by
  have hsq : pair x ^ 2 = pair x := SetLike.coe_injective <| by
    rw [coe_pair_sq, coe_pair]
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2 ⊢
    rcases h2 with h2 | h2 <;> simp only [h2] <;> tauto
  have hcube : pair x ^ 3 = pair x := by
    rw [pow_succ, hsq, ← sq, hsq]
  have hsub : {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3} ⊆ {1, pair x} := by
    intro A hA
    change A * pair x = pair x ^ 3 at hA
    have hAX : (A : Set M) ⊆ {1, x} := by
      simpa only [hA, hcube, coe_pair] using left_subset_mul A (pair x)
    by_cases hxA : x ∈ A
    · refine Or.inr (SetLike.coe_injective (Set.Subset.antisymm hAX ?_))
      intro y hy
      rcases hy with rfl | rfl
      exacts [A.one_mem, hxA]
    · refine Or.inl (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_))
      · intro y hy
        rcases hAX hy with rfl | rfl
        · exact Set.mem_singleton 1
        · exact False.elim (hxA hy)
      · exact Set.singleton_subset_iff.mpr A.one_mem
  calc {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3}.ncard
      ≤ ({1, pair x} : Set (ReducedFinPowerMonoid M)).ncard := Set.ncard_le_ncard hsub
    _ ≤ 2 := ncard_pair_le_two _ _

private lemma ncard_solutions_pair_le_three_of_cube_mem {M : Type*} [Monoid M] {x : M}
    (h2 : x ^ 2 ∉ ({1, x} : Set M)) (h3 : x ^ 3 ∈ ({1, x, x ^ 2} : Set M)) :
    {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3}.ncard ≤ 3 := by
  have hcube : pair x ^ 3 = pair x ^ 2 := SetLike.coe_injective <| by
    rw [coe_pair_cube, coe_pair_sq]
    ext y
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3 ⊢
    rcases h3 with h3 | h3 | h3 <;> simp only [h3] <;> tauto
  have hne : pair x ≠ pair x ^ 2 := fun h ↦
    h2 (by rw [← coe_pair, h, coe_pair_sq]; simp)
  have hsub : {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3} ⊆
      {pair x, pair (x ^ 2), pair x ^ 2} := by
    intro A hA
    change A * pair x = pair x ^ 3 at hA
    have hAX : (A : Set M) ⊆ {1, x, x ^ 2} := by
      simpa only [hA, hcube, coe_pair_sq] using left_subset_mul A (pair x)
    have hA1 : A ≠ 1 := by
      rintro rfl
      rw [one_mul, hcube] at hA
      exact hne hA
    by_cases hx : x ∈ A <;> by_cases hx2 : x ^ 2 ∈ A
    · refine Or.inr (Or.inr (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_)))
      · rwa [coe_pair_sq]
      · rw [coe_pair_sq]
        rintro y (rfl | rfl | rfl)
        exacts [A.one_mem, hx, hx2]
    · refine Or.inl (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_))
      · intro y hy
        rcases hAX hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hx2 hy)
      · rintro y (rfl | rfl)
        exacts [A.one_mem, hx]
    · refine Or.inr (Or.inl (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_)))
      · intro y hy
        rcases hAX hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hx hy)
        · exact Or.inr rfl
      · rintro y (rfl | rfl)
        exacts [A.one_mem, hx2]
    · exfalso
      apply hA1
      refine SetLike.coe_injective (Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr A.one_mem))
      intro y hy
      rcases hAX hy with rfl | rfl | rfl
      · exact Set.mem_singleton 1
      · exact False.elim (hx hy)
      · exact False.elim (hx2 hy)
  calc {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3}.ncard
      ≤ ({pair x, pair (x ^ 2), pair x ^ 2} : Set (ReducedFinPowerMonoid M)).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ ({pair (x ^ 2), pair x ^ 2} : Set (ReducedFinPowerMonoid M)).ncard + 1 :=
        Set.ncard_insert_le _ _
    _ ≤ 2 + 1 := Nat.add_le_add_right (ncard_pair_le_two _ _) 1

private lemma ncard_solutions_pair_le_seven_of_cube_notMem {M : Type*} [Monoid M] {x : M}
    (h3 : x ^ 3 ∉ ({1, x, x ^ 2} : Set M)) :
    {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3}.ncard ≤ 7 := by
  let g : ReducedFinPowerMonoid M → Set M := fun A ↦ (A : Set M) \ {1}
  have hg_inj : Function.Injective g := by
    intro A₁ A₂ hEq
    refine SetLike.coe_injective ?_
    ext y
    by_cases hy : y = 1
    · subst hy; exact ⟨fun _ ↦ A₂.one_mem, fun _ ↦ A₁.one_mem⟩
    · have hmem : y ∈ g A₁ ↔ y ∈ g A₂ := by rw [hEq]
      simpa only [g, Set.mem_sdiff, Set.mem_singleton_iff, hy, not_false_eq_true, and_true]
        using hmem
  have hsub : g '' {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3} ⊆
      𝒫 ({x, x ^ 2, x ^ 3} : Set M) \ {∅} := by
    rintro _ ⟨A, hA, rfl⟩
    change A * pair x = pair x ^ 3 at hA
    refine ⟨?_, ?_⟩
    · intro y ⟨hyA, hy1⟩
      have hAX : (A : Set M) ⊆ {1, x, x ^ 2, x ^ 3} := by
        simpa only [hA, coe_pair_cube] using left_subset_mul A (pair x)
      rcases hAX hyA with rfl | rfl | rfl | rfl
      · exact False.elim (hy1 (Set.mem_singleton 1))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · intro hEmp
      have hA1 : A = 1 := SetLike.coe_injective <| by
        ext y
        simp only [coe_one, Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ A.one_mem⟩
        by_contra hy1
        have : y ∈ (∅ : Set M) := hEmp ▸ ⟨hy, hy1⟩
        exact this
      rw [hA1, one_mul] at hA
      have hx3 : x ^ 3 ∈ pair x := hA ▸ (by rw [← SetLike.mem_coe, coe_pair_cube]; simp)
      have hx3' : x ^ 3 ∈ ({1, x, x ^ 2} : Set M) := by
        rcases mem_pair_iff.mp hx3 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      exact h3 hx3'
  have hfin3 : ({x, x ^ 2, x ^ 3} : Set M).Finite :=
    ((Set.finite_singleton _).insert _).insert _
  have hcard3 : ({x, x ^ 2, x ^ 3} : Set M).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_pair_le_two _ _) 1)
  calc {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3}.ncard
      = (g '' {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3}).ncard :=
        (Set.ncard_image_of_injective _ hg_inj).symm
    _ ≤ (𝒫 ({x, x ^ 2, x ^ 3} : Set M) \ {∅}).ncard :=
        Set.ncard_le_ncard hsub hfin3.powerset.sdiff
    _ = 2 ^ ({x, x ^ 2, x ^ 3} : Set M).ncard - 1 := by
        rw [Set.ncard_sdiff_singleton_of_mem (Set.empty_subset _), Set.ncard_powerset _ hfin3]
    _ ≤ 2 ^ 3 - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hcard3) 1

private lemma ncard_solutions_pair_le_two_of_pow_four_notMem {M : Type*} [Monoid M] {x : M}
    (h3 : x ^ 3 ∉ ({1, x, x ^ 2} : Set M))
    (h4 : x ^ 4 ∉ ({1, x, x ^ 2, x ^ 3} : Set M)) :
    {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3}.ncard ≤ 2 := by
  have hsub : {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3} ⊆
      {pair (x ^ 2), pair x ^ 2} := by
    intro A hA
    change A * pair x = pair x ^ 3 at hA
    have hAX : (A : Set M) ⊆ {1, x, x ^ 2, x ^ 3} := by
      simpa only [hA, coe_pair_cube] using left_subset_mul A (pair x)
    have hx3A : x ^ 3 ∉ A := fun hx3 ↦ by
      have hx4 : x ^ 4 ∈ A * pair x :=
        mem_mul.mpr ⟨x ^ 3, hx3, x, mem_pair_iff.mpr (Or.inr rfl), (pow_succ x 3).symm⟩
      rw [hA, ← SetLike.mem_coe, coe_pair_cube] at hx4
      exact h4 hx4
    have hAX2 : (A : Set M) ⊆ {1, x, x ^ 2} := fun y hy ↦ by
      rcases hAX hy with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hx3A hy)
    have hx2A : x ^ 2 ∈ A := by
      by_contra hx2
      have hAX1 : (A : Set M) ⊆ (pair x : Set M) := fun y hy ↦ by
        rcases hAX2 hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hx2 hy)
      have hmul : ((A * pair x : ReducedFinPowerMonoid M) : Set M) ⊆
          ((pair x ^ 2 : ReducedFinPowerMonoid M) : Set M) := by
        rw [coe_mul, sq, coe_mul]
        exact Set.mul_subset_mul_right hAX1
      rw [hA, coe_pair_cube, coe_pair_sq] at hmul
      exact h3 (hmul (Or.inr (Or.inr (Or.inr rfl))))
    by_cases hxA : x ∈ A
    · refine Or.inr (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_))
      · rwa [coe_pair_sq]
      · rw [coe_pair_sq]
        rintro y (rfl | rfl | rfl)
        exacts [A.one_mem, hxA, hx2A]
    · refine Or.inl (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_))
      · intro y hy
        rcases hAX2 hy with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hxA hy)
        · exact Or.inr rfl
      · rintro y (rfl | rfl)
        exacts [A.one_mem, hx2A]
  calc {A : ReducedFinPowerMonoid M | A * pair x = pair x ^ 3}.ncard
      ≤ ({pair (x ^ 2), pair x ^ 2} : Set (ReducedFinPowerMonoid M)).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ 2 := ncard_pair_le_two _ _

/-- If $H$ and $K$ are monoids and
$f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ is a
multiplicative isomorphism, then $f(X)$ has cardinality $2$ for every $2$-element subset
$X \in \mathcal{P}_{\mathrm{fin}, 1}(H)$. -/
theorem ncard_map_eq_two_of_ncard_eq_two {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    {X : ReducedFinPowerMonoid H} (hX : (X : Set H).ncard = 2) :
    (f X : Set K).ncard = 2 := by
  obtain ⟨x, hx1, rfl⟩ := ncard_eq_two_iff.mp hX
  set Y := f (pair x) with hY_def
  have hY_ne_one : Y ≠ 1 := fun h ↦
    hx1 (pair_eq_one_iff.mp (f.injective (h.trans (map_one f).symm)))
  have hY_ge_two : 2 ≤ (Y : Set K).ncard := by
    have hne : ∃ y ∈ Y, y ≠ 1 := by
      by_contra h
      push Not at h
      apply hY_ne_one
      refine SetLike.coe_injective (Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr Y.one_mem))
      intro y hy
      exact Set.mem_singleton_iff.mpr (h y hy)
    obtain ⟨y, hyY, hy1⟩ := hne
    have hsub : ({1, y} : Set K) ⊆ Y := by
      rintro z (rfl | rfl)
      exacts [Y.one_mem, hyY]
    simpa only [Set.ncard_pair hy1.symm] using Set.ncard_le_ncard hsub Y.coe_finite
  by_contra hY_ne_two
  have hk_ge_two : 2 ≤ (Y : Set K).ncard - 1 := by omega
  have hpow_ge_four : 4 ≤ 2 ^ ((Y : Set K).ncard - 1) :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ ((Y : Set K).ncard - 1) := Nat.pow_le_pow_right (by omega) hk_ge_two
  have himg : f '' {A : ReducedFinPowerMonoid H | A * pair x = pair x ^ 3} =
      {B : ReducedFinPowerMonoid K | B * Y = Y ^ 3} := by
    ext B
    constructor
    · rintro ⟨A, hA, rfl⟩
      change A * pair x = pair x ^ 3 at hA
      change f A * Y = Y ^ 3
      rw [hY_def, ← map_mul, hA, map_pow]
    · intro hB
      change B * Y = Y ^ 3 at hB
      refine ⟨f.symm B, ?_, f.apply_symm_apply B⟩
      change f.symm B * pair x = pair x ^ 3
      apply f.injective
      rw [map_mul, map_pow, f.apply_symm_apply, ← hY_def]
      exact hB
  have hcard_eq : {A : ReducedFinPowerMonoid H | A * pair x = pair x ^ 3}.ncard =
      {B : ReducedFinPowerMonoid K | B * Y = Y ^ 3}.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ f.injective]
  have hd_ge_four : 4 ≤ {A : ReducedFinPowerMonoid H | A * pair x = pair x ^ 3}.ncard := by
    rw [hcard_eq]
    exact hpow_ge_four.trans (ncard_solutions_mul_eq_pow_ge Y (by omega))
  by_cases h2 : x ^ 2 ∈ ({1, x} : Set H)
  · have := ncard_solutions_pair_le_two_of_sq_mem h2
    omega
  · by_cases h3 : x ^ 3 ∈ ({1, x, x ^ 2} : Set H)
    · have := ncard_solutions_pair_le_three_of_cube_mem h2 h3
      omega
    · by_cases h4 : x ^ 4 ∈ ({1, x, x ^ 2, x ^ 3} : Set H)
      · have hX34 : pair x ^ 4 = pair x ^ 3 := SetLike.coe_injective <| by
          rw [coe_pair_pow_four, coe_pair_cube]
          ext y
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h4 ⊢
          rcases h4 with h4 | h4 | h4 | h4 <;> simp only [h4] <;> tauto
        have hX23 : pair x ^ 2 ≠ pair x ^ 3 := fun h ↦
          h3 (by rw [← coe_pair_sq, h, coe_pair_cube]; simp)
        have hY34 : Y ^ 4 = Y ^ 3 := by
          rw [hY_def, ← map_pow, ← map_pow, hX34]
        have hY23 : Y ^ 2 ≠ Y ^ 3 := fun h ↦
          hX23 (f.injective (by rw [map_pow, map_pow, ← hY_def, h]))
        have hdisj : Disjoint (sdiffPowSet Y 2) (sdiffPowSet Y 3) := by
          have hne_sub : ∃ w ∈ ((Y ^ 3 : ReducedFinPowerMonoid K) : Set K),
              w ∉ ((Y ^ 2 : ReducedFinPowerMonoid K) : Set K) := by
            by_contra hall
            push Not at hall
            exact hY23 (SetLike.coe_injective
              (Set.Subset.antisymm (subset_pow_mono Y (by omega)) hall))
          obtain ⟨w, hw3, hw2⟩ := hne_sub
          have hwY : w ∉ (Y : Set K) := fun hw ↦
            hw2 (subset_pow_mono Y (show 1 ≤ 2 by omega) (by simpa only [pow_one] using hw))
          rw [Set.disjoint_iff]
          rintro B ⟨⟨T₁, _, hB1⟩, ⟨T₂, hT₂, hB2⟩⟩
          have hw_notB : w ∉ (B : Set K) := by
            rw [hB1]
            exact fun hw ↦ hw2 hw.1
          have hw_inB : w ∈ (B : Set K) := by
            rw [hB2]
            exact ⟨hw3, fun hwT ↦ hwY (hT₂ hwT).1⟩
          exact hw_notB hw_inB
        have hunion_sub : sdiffPowSet Y 2 ∪ sdiffPowSet Y 3 ⊆
            {B : ReducedFinPowerMonoid K | B * Y = Y ^ 3} := by
          refine Set.union_subset (sdiffPowSet_subset_solutions Y (n := 3) (by omega)) ?_
          have hsub4 := sdiffPowSet_subset_solutions Y (n := 4) (by omega)
          intro B hB
          change B * Y = Y ^ 3
          rw [← hY34]
          exact hsub4 hB
        have hfin2 : (sdiffPowSet Y 2).Finite :=
          (finite_solutions_mul_eq_pow Y 3).subset
            (sdiffPowSet_subset_solutions Y (n := 3) (by omega))
        have hfin3 : (sdiffPowSet Y 3).Finite :=
          (finite_solutions_mul_eq_pow Y 4).subset
            (sdiffPowSet_subset_solutions Y (n := 4) (by omega))
        have hd_ge_eight : 8 ≤ {A : ReducedFinPowerMonoid H | A * pair x = pair x ^ 3}.ncard := by
          rw [hcard_eq]
          calc 8 = 4 + 4 := rfl
            _ ≤ 2 ^ ((Y : Set K).ncard - 1) + 2 ^ ((Y : Set K).ncard - 1) :=
                Nat.add_le_add hpow_ge_four hpow_ge_four
            _ = (sdiffPowSet Y 2).ncard + (sdiffPowSet Y 3).ncard := by
                rw [ncard_sdiffPowSet Y (by omega), ncard_sdiffPowSet Y (by omega)]
            _ = (sdiffPowSet Y 2 ∪ sdiffPowSet Y 3).ncard :=
                (Set.ncard_union_eq hdisj hfin2 hfin3).symm
            _ ≤ {B : ReducedFinPowerMonoid K | B * Y = Y ^ 3}.ncard :=
                Set.ncard_le_ncard hunion_sub (finite_solutions_mul_eq_pow Y 3)
        have hd_le_seven := ncard_solutions_pair_le_seven_of_cube_notMem h3
        omega
      · have := ncard_solutions_pair_le_two_of_pow_four_notMem h3 h4
        omega

private lemma exists_map_pair {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) :
    ∃ y : K, f (pair x) = pair y := by
  by_cases hx : x = 1
  · subst hx
    exact ⟨1, by rw [pair_one, map_one, pair_one]⟩
  · have h2 : (f (pair x) : Set K).ncard = 2 :=
      ncard_map_eq_two_of_ncard_eq_two f (ncard_pair hx)
    obtain ⟨y, _, hy⟩ := ncard_eq_two_iff.mp h2
    exact ⟨y, hy⟩

/-- Every multiplicative isomorphism
$f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ between reduced
finitary power monoids of monoids $H$ and $K$ induces a unique bijection $g : H \to K$ such that
$f(\{1_H, x\}) = \{1_K, g(x)\}$ for all $x \in H$. -/
theorem existsUnique_bijective_map_pair {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) :
    ∃! g : H → K, Function.Bijective g ∧ ∀ x : H, f (pair x) = pair (g x) := by
  let g : H → K := fun x ↦ (exists_map_pair f x).choose
  have hg : ∀ x : H, f (pair x) = pair (g x) := fun x ↦ (exists_map_pair f x).choose_spec
  have hbij : Function.Bijective g := by
    refine ⟨fun u v huv ↦ ?_, fun y ↦ ?_⟩
    · apply pair_inj.mp
      apply f.injective
      rw [hg u, hg v, huv]
    · obtain ⟨x, hx⟩ := exists_map_pair f.symm y
      refine ⟨x, pair_inj.mp ?_⟩
      rw [← hg x, ← hx, f.apply_symm_apply]
  refine ⟨g, ⟨hbij, hg⟩, fun g' ⟨_, hg'⟩ ↦ ?_⟩
  funext x
  exact pair_inj.mp ((hg' x).symm.trans (hg x))

end TwoToTwoProperty

section Pullback

/-- The pullback $H \simeq K$ of a multiplicative isomorphism
$f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$, defined as the
unique bijection satisfying $f(\{1_H, x\}) = \{1_K, g(x)\}$ for all $x \in H$. -/
noncomputable def pullback {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) : H ≃ K :=
  Equiv.ofBijective (existsUnique_bijective_map_pair f).choose
    (existsUnique_bijective_map_pair f).choose_spec.1.1

/-- Definitional unfolding of `Papers.arxiv_2601_19592.pullback`. -/
lemma pullback_def {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) :
    pullback f = Equiv.ofBijective (existsUnique_bijective_map_pair f).choose
      (existsUnique_bijective_map_pair f).choose_spec.1.1 := by
  rw [pullback]

/-- Applying an isomorphism $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$ to an elementary pair $\{1_H, x\}$ yields
$\{1_K, \mathrm{pullback}(f)(x)\}$. -/
lemma map_pair_eq_pair_pullback {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) :
    f (pair x) = pair (pullback f x) :=
  (existsUnique_bijective_map_pair f).choose_spec.1.2 x

/-- The pullback of an isomorphism $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$ is bijective. -/
lemma pullback_bijective {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) :
    Function.Bijective (pullback f) :=
  (pullback f).bijective

/-- The pullback of an isomorphism $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$ sends $1_H$ to $1_K$. -/
@[simp, grind =]
lemma pullback_one {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) :
    pullback f 1 = 1 :=
  pair_inj.mp (by rw [← map_pair_eq_pair_pullback, pair_one, map_one, pair_one])

/-- A function $g : H \to K$ satisfies $f(\{1_H, x\}) = \{1_K, g(x)\}$ for all $x \in H$ if and
only if $g$ equals the pullback of $f$. -/
lemma pullback_eq_iff {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) {g : H → K} :
    (∀ x : H, f (pair x) = pair (g x)) ↔ g = pullback f := by
  constructor
  · intro hg
    funext x
    exact pair_inj.mp ((hg x).symm.trans (map_pair_eq_pair_pullback f x))
  · rintro rfl x
    exact map_pair_eq_pair_pullback f x

/-- The pullback of the inverse isomorphism $f^{-1}$ equals the inverse of the pullback of $f$. -/
@[simp, grind =]
lemma pullback_symm {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) :
    pullback f.symm = (pullback f).symm := by
  ext y
  apply pair_inj.mp
  rw [← map_pair_eq_pair_pullback]
  apply f.injective
  rw [f.apply_symm_apply, map_pair_eq_pair_pullback, Equiv.apply_symm_apply]

/-- The pullback of the identity isomorphism on $\mathcal{P}_{\mathrm{fin}, 1}(H)$ is the identity
equivalence on $H$. -/
@[simp, grind =]
lemma pullback_refl (H : Type*) [Monoid H] :
    pullback (MulEquiv.refl (ReducedFinPowerMonoid H)) = Equiv.refl H := by
  ext x
  exact pair_inj.mp (map_pair_eq_pair_pullback _ x).symm

/-- Taking pullbacks preserves composition of isomorphisms between reduced finitary power
monoids. -/
@[simp, grind =]
lemma pullback_trans {H K L : Type*} [Monoid H] [Monoid K] [Monoid L]
    (f₁ : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    (f₂ : ReducedFinPowerMonoid K ≃* ReducedFinPowerMonoid L) :
    pullback (f₁.trans f₂) = (pullback f₁).trans (pullback f₂) := by
  ext x
  apply pair_inj.mp
  rw [← map_pair_eq_pair_pullback, MulEquiv.trans_apply, map_pair_eq_pair_pullback,
    map_pair_eq_pair_pullback, Equiv.trans_apply]

/-- The pullback of the augmentation isomorphism `ReducedFinPowerMonoid.congr e` induced by
$e : H \simeq^* K$ recovers the underlying equivalence of $e$. -/
@[simp, grind =]
lemma pullback_congr {H K : Type*} [Monoid H] [Monoid K] (e : H ≃* K) :
    pullback (congr e) = e.toEquiv := by
  ext x
  apply pair_inj.mp
  rw [← map_pair_eq_pair_pullback, congr_pair]
  rfl

/-- Applying the inverse isomorphism $f^{-1}$ to $\{1_K, y\}$ yields
$\{1_H, \mathrm{pullback}(f)^{-1}(y)\}$. -/
lemma map_symm_pair_eq_pair_pullback_symm {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (y : K) :
    f.symm (pair y) = pair ((pullback f).symm y) := by
  rw [map_pair_eq_pair_pullback, pullback_symm]

/-- Applying $f$ to the $n$-th power of an elementary pair $\{1_H, x\}$ yields the $n$-th power
of $\{1_K, \mathrm{pullback}(f)(x)\}$. -/
lemma map_pair_pow {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) (n : ℕ) :
    f ((pair x) ^ n) = (pair (pullback f x)) ^ n := by
  rw [map_pow, map_pair_eq_pair_pullback]

end Pullback

end Papers.arxiv_2601_19592
