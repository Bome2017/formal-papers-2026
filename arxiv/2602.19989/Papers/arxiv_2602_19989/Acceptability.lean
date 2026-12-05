module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import PaperLib.Combinatorics.SubsetSequencing.Rectification
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2602_19989.Structure
public import Papers.arxiv_2602_19989.GreedyWalk
public import Papers.arxiv_2602_19989.Ordering

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.UniformSampling

/-!
# Block Acceptability and Anti-Concentration for Dissociated Subsets

Formalizes bounded-cardinality subset-sum sets, prefix-sum and balanced-splitting
anti-concentration for additively dissociated sets, and acceptability of endpoint block orderings
(`arXiv:2602.19989v1`):

1. **Bounded-cardinality subset sums (`subsetSumsLe`, `subsetSumsEq`)**: finsets of subset sums
   over subsets of size at most `M` or equal to `M`, together with membership characterizations and
   binomial/polynomial cardinality bounds (`card_subsetSumsEq_le`, `card_subsetSumsLe_le`,
   `card_subsetSumsLe_le_add_pow`).
2. **Anti-concentration under random permutations and balanced `4`-splittings (`inducedSubOrder`,
   `card_perm_prefix_sum_eq_le`, `splitting_prob_le`)**: for any additively dissociated set `D` of
   size `m`, any prefix of length `k' ≤ r ≤ m` of a uniformly random permutation of `D` hits any
   target value `x : G` with probability at most `(Nat.choose m k')⁻¹`, and any nonempty proper
   union of parts in a uniformly random balanced `4`-partition hits `x` with probability at most
   `(Nat.choose #D (#D * #I / 4))⁻¹ ≤ (Nat.choose #D (#D / 4))⁻¹`.
3. **Acceptability of endpoint blocks (`IsAcceptableHead`, `IsAcceptableTail`,
   `card_acceptableHead_ge`, `card_acceptableTail_ge`, `card_acceptableTail_fourthQuarter_ge`,
   `acceptableHead_uniformOn_ge`, `acceptableTail_uniformOn_ge`,
   `acceptableTail_fourthQuarter_uniformOn_ge`, `card_acceptableHead_and_tail_ge`,
   `acceptableHead_and_tail_uniformOn_ge`)**: when `K ≤ (1 / 2000) * m ^ (1 / 2)` with
   `4 * K ≤ m = 4 * q` and `p`, `n` satisfy the greedy target-intersection bounds against `Y_p`
   and `Y_n`, at least a `0.99` fraction of permutations induce acceptable head or tail orderings,
   and in the single-block `s = 1` regime at least a `49 / 50` (`0.98`) fraction simultaneously
   induce an acceptable head ordering on `[0, q)` and an acceptable reversed tail ordering on
   `[3 * q, 4 * q)`.

## Main declarations

* `Papers.arxiv_2602_19989.subsetSumsLe`, `Papers.arxiv_2602_19989.mem_subsetSumsLe_iff`,
  `Papers.arxiv_2602_19989.subsetSumsEq`, `Papers.arxiv_2602_19989.mem_subsetSumsEq_iff`,
  `Papers.arxiv_2602_19989.card_subsetSumsEq_le`,
  `Papers.arxiv_2602_19989.card_subsetSumsLe_le`,
  `Papers.arxiv_2602_19989.card_subsetSumsLe_le_add_pow`: bounded-size subset sums and their
  cardinality bounds.
* `Papers.arxiv_2602_19989.inducedSubOrder`,
  `Papers.arxiv_2602_19989.inducedSubOrder_injective`,
  `Papers.arxiv_2602_19989.inducedSubOrder_mem`,
  `Papers.arxiv_2602_19989.card_perm_prefix_sum_eq_le`,
  `Papers.arxiv_2602_19989.splitting_prob_le`: sub-orderings induced by permutations, uniform
  prefix-sum anti-concentration, and balanced `4`-splitting anti-concentration.
* `Papers.arxiv_2602_19989.IsAcceptableHead`,
  `Papers.arxiv_2602_19989.IsAcceptableTail`,
  `Papers.arxiv_2602_19989.card_acceptableHead_ge`,
  `Papers.arxiv_2602_19989.card_acceptableTail_ge`,
  `Papers.arxiv_2602_19989.card_acceptableTail_fourthQuarter_ge`,
  `Papers.arxiv_2602_19989.acceptableHead_uniformOn_ge`,
  `Papers.arxiv_2602_19989.acceptableTail_uniformOn_ge`,
  `Papers.arxiv_2602_19989.acceptableTail_fourthQuarter_uniformOn_ge`,
  `Papers.arxiv_2602_19989.card_acceptableHead_and_tail_ge`,
  `Papers.arxiv_2602_19989.acceptableHead_and_tail_uniformOn_ge`: acceptability predicates,
  `≥ 0.99` probability bounds for endpoint blocks, and `≥ 0.98` joint bound for a single block.

## Source correspondence

* Section 2.3 (`\label{splittinglemma}`, acceptability bounds) of
  `new.tex` (`arXiv:2602.19989v1`).

## Formalization Notes

* `IsAcceptableTail` formalizes the suffix-sum acceptability predicate on the terminal block
  `D_last` from Section 2.3; see item 3 of `Papers.arxiv_2602_19989.Errata` for the reversal
  interface when placing `D_last` before `n`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Bounded-Cardinality Subset Sums -/

/-- The finset of subset sums `∑ x ∈ S, x` over subsets `S ⊆ T` of cardinality at most `M`. -/
@[expose] def subsetSumsLe {G : Type*} [AddCommMonoid G] [DecidableEq G] (M : ℕ) (T : Finset G) :
    Finset G :=
  (T.powerset.filter (fun S ↦ #S ≤ M)).image (fun S ↦ ∑ x ∈ S, x)

/-- Definitional unfolding of `subsetSumsLe`. -/
theorem subsetSumsLe_def {G : Type*} [AddCommMonoid G] [DecidableEq G] (M : ℕ) (T : Finset G) :
    subsetSumsLe M T = (T.powerset.filter (fun S ↦ #S ≤ M)).image (fun S ↦ ∑ x ∈ S, x) :=
  rfl

@[simp, grind =]
theorem mem_subsetSumsLe_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] (M : ℕ)
    (T : Finset G) (y : G) :
    y ∈ subsetSumsLe M T ↔ ∃ S ⊆ T, #S ≤ M ∧ ∑ x ∈ S, x = y := by
  simp only [subsetSumsLe, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset, and_assoc]

/-- The finset of subset sums `∑ x ∈ S, x` over subsets `S ⊆ T` of cardinality equal to `M`. -/
@[expose] def subsetSumsEq {G : Type*} [AddCommMonoid G] [DecidableEq G] (M : ℕ) (T : Finset G) :
    Finset G :=
  (T.powersetCard M).image (fun S ↦ ∑ x ∈ S, x)

/-- Definitional unfolding of `subsetSumsEq`. -/
theorem subsetSumsEq_def {G : Type*} [AddCommMonoid G] [DecidableEq G] (M : ℕ) (T : Finset G) :
    subsetSumsEq M T = (T.powersetCard M).image (fun S ↦ ∑ x ∈ S, x) :=
  rfl

@[simp, grind =]
theorem mem_subsetSumsEq_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] (M : ℕ)
    (T : Finset G) (y : G) :
    y ∈ subsetSumsEq M T ↔ ∃ S ⊆ T, #S = M ∧ ∑ x ∈ S, x = y := by
  simp only [subsetSumsEq, Finset.mem_image, Finset.mem_powersetCard, and_assoc]

/-- The number of subset sums of `T` of exact size `M` is at most `Nat.choose #T M`. -/
theorem card_subsetSumsEq_le {G : Type*} [AddCommMonoid G] [DecidableEq G] (M : ℕ)
    (T : Finset G) :
    #(subsetSumsEq M T) ≤ Nat.choose #T M := by
  rw [subsetSumsEq]
  exact Finset.card_image_le.trans_eq (Finset.card_powersetCard M T)

/-- The number of subset sums of `T` of size at most `M` is at most
`∑ r ∈ Finset.range (M + 1), Nat.choose #T r`. -/
theorem card_subsetSumsLe_le {G : Type*} [AddCommMonoid G] [DecidableEq G] (M : ℕ)
    (T : Finset G) :
    #(subsetSumsLe M T) ≤ ∑ r ∈ Finset.range (M + 1), Nat.choose #T r := by
  have hsub : T.powerset.filter (fun S ↦ #S ≤ M) ⊆
      (Finset.range (M + 1)).biUnion T.powersetCard := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hST, hSM⟩
    exact Finset.mem_biUnion.mpr ⟨#S, Finset.mem_range.mpr (Nat.lt_succ_of_le hSM),
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hST, rfl⟩⟩
  calc
    #(subsetSumsLe M T)
      ≤ #(T.powerset.filter (fun S ↦ #S ≤ M)) := Finset.card_image_le
    _ ≤ #((Finset.range (M + 1)).biUnion T.powersetCard) := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.range (M + 1), #(T.powersetCard r) := Finset.card_biUnion_le
    _ = ∑ r ∈ Finset.range (M + 1), Nat.choose #T r := by
        simp_rw [Finset.card_powersetCard]

private lemma sum_choose_range_le_add_pow (n M : ℕ) :
    ∑ r ∈ Finset.range (M + 1), Nat.choose n r ≤ (n + 1) ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.choose_zero_right]
    have hterm : ∀ r ∈ Finset.range (k + 1), Nat.choose n (r + 1) ≤ n * Nat.choose n r := by
      intro r _
      have hsucc : (r + 1) * Nat.choose n (r + 1) = (n - r) * Nat.choose n r := by
        rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
      have hle1 : Nat.choose n (r + 1) ≤ (r + 1) * Nat.choose n (r + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
      have hle2 : (n - r) * Nat.choose n r ≤ n * Nat.choose n r :=
        Nat.mul_le_mul_right _ (Nat.sub_le n r)
      exact hle1.trans (hsucc ▸ hle2)
    have hsum_le : ∑ r ∈ Finset.range (k + 1), Nat.choose n (r + 1) ≤
        n * ∑ r ∈ Finset.range (k + 1), Nat.choose n r := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hpow_pos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
    calc
      (∑ r ∈ Finset.range (k + 1), Nat.choose n (r + 1)) + 1
        ≤ n * (∑ r ∈ Finset.range (k + 1), Nat.choose n r) + 1 := Nat.add_le_add_right hsum_le 1
      _ ≤ n * (n + 1) ^ k + (n + 1) ^ k :=
          Nat.add_le_add (Nat.mul_le_mul_left n ih) hpow_pos
      _ = (n + 1) ^ (k + 1) := by ring

/-- The number of subset sums of `T` of size at most `M` is at most `(#T + 1) ^ M`. -/
theorem card_subsetSumsLe_le_add_pow {G : Type*} [AddCommMonoid G] [DecidableEq G] (M : ℕ)
    (T : Finset G) :
    #(subsetSumsLe M T) ≤ (#T + 1) ^ M :=
  (card_subsetSumsLe_le M T).trans (sum_choose_range_le_add_pow #T M)

/-! ### 2. Induced Sub-Orderings and Prefix-Sum Anti-Concentration -/

/-- The length-`r` prefix sequence `i ↦ e (π i)` induced by a bijection `e : Fin m ≃ G` and
a permutation `π : Equiv.Perm (Fin m)`. -/
@[expose] def inducedSubOrder {G : Type*} {m r : ℕ} (hr : r ≤ m) (e : Fin m ≃ G)
    (π : Equiv.Perm (Fin m)) : Fin r → G :=
  fun i ↦ e (π ⟨i.1, lt_of_lt_of_le i.2 hr⟩)

/-- Definitional unfolding of `inducedSubOrder`. -/
theorem inducedSubOrder_def {G : Type*} {m r : ℕ} (hr : r ≤ m) (e : Fin m ≃ G)
    (π : Equiv.Perm (Fin m)) :
    inducedSubOrder hr e π = fun i ↦ e (π ⟨i.1, lt_of_lt_of_le i.2 hr⟩) :=
  rfl

@[simp, grind =]
theorem inducedSubOrder_apply {G : Type*} {m r : ℕ} (hr : r ≤ m) (e : Fin m ≃ G)
    (π : Equiv.Perm (Fin m)) (i : Fin r) :
    inducedSubOrder hr e π i = e (π ⟨i.1, lt_of_lt_of_le i.2 hr⟩) :=
  rfl

/-- Every induced sub-ordering `inducedSubOrder hr e π` is injective. -/
theorem inducedSubOrder_injective {G : Type*} {m r : ℕ} (hr : r ≤ m) (e : Fin m ≃ G)
    (π : Equiv.Perm (Fin m)) : Function.Injective (inducedSubOrder hr e π) := by
  intro i j hij
  have h1 : (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin m) = ⟨j.1, lt_of_lt_of_le j.2 hr⟩ :=
    π.injective (e.injective hij)
  exact Fin.ext (congrArg (Fin.val (n := m)) h1)

/-- Every entry of `inducedSubOrder hr e π` lies in `Set.range e`. -/
theorem inducedSubOrder_mem {G : Type*} {m r : ℕ} (hr : r ≤ m) (e : Fin m ≃ G)
    (π : Equiv.Perm (Fin m)) (i : Fin r) : inducedSubOrder hr e π i ∈ Set.range e :=
  ⟨π ⟨i.1, lt_of_lt_of_le i.2 hr⟩, rfl⟩

private lemma card_filter_val_lt {m k' : ℕ} (hk : k' ≤ m) :
    #(Finset.univ.filter (fun j : Fin m ↦ j.1 < k')) = k' := by
  refine Eq.trans ?_ (Finset.card_fin k')
  refine Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := k')) h))
    (fun t _ ↦ ⟨⟨t.1, lt_of_lt_of_le t.2 hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)

private lemma partialSum_inducedSubOrder_eq_sum {G : Type*} [AddCommGroup G] {m r : ℕ}
    (hr : r ≤ m) {D : Finset G} (e : Fin m ≃ D) (π : Equiv.Perm (Fin m))
    (k' : ℕ) (hk1 : 1 ≤ k') (hkr : k' ≤ r) :
    partialSum (fun i ↦ (inducedSubOrder hr e π i).1) ⟨k' - 1, by omega⟩ =
      ∑ j ∈ (Finset.univ.filter (fun j : Fin m ↦ j.1 < k')).image π, (e j).1 := by
  rw [partialSum_eq_sum_filter,
    Finset.sum_image (fun j₁ _ j₂ _ hj ↦ π.injective hj)]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.1, lt_of_lt_of_le i.2 hr⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h
    exact Fin.ext (congrArg (Fin.val (n := m)) h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, lt_of_lt_of_le hj hkr⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega

private lemma partialSum_inducedSubOrder_mem_subsetSumsEq {G : Type*} [AddCommGroup G]
    [DecidableEq G] {m r : ℕ} (hr : r ≤ m) {D : Finset G} (e : Fin m ≃ D)
    (π : Equiv.Perm (Fin m)) (k' : ℕ) (hk1 : 1 ≤ k') (hkr : k' ≤ r) :
    partialSum (fun i ↦ (inducedSubOrder hr e π i).1) ⟨k' - 1, by omega⟩ ∈
      subsetSumsEq k' D := by
  let I : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 < k')
  have hI_card : #I = k' := card_filter_val_lt (hkr.trans hr)
  let S : Finset G := (I.image π).image (fun j ↦ (e j).1)
  have hinj : Function.Injective (fun j : Fin m ↦ (e j).1) :=
    Subtype.coe_injective.comp e.injective
  have hS_sub : S ⊆ D := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact (e j).2
  have hS_card : #S = k' := by
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ π.injective, hI_card]
  have hS_sum : ∑ y ∈ S, y =
      partialSum (fun i ↦ (inducedSubOrder hr e π i).1) ⟨k' - 1, by omega⟩ := by
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h),
      partialSum_inducedSubOrder_eq_sum hr e π k' hk1 hkr]
  exact (mem_subsetSumsEq_iff k' D _).mpr ⟨S, hS_sub, hS_card, hS_sum⟩

private def restrictPermLeft {m : ℕ} (I S₀ : Finset (Fin m))
    (π : Equiv.Perm (Fin m)) (hπ : I.image π = S₀) : I ≃ S₀ where
  toFun x := ⟨π x.1, by rw [← hπ]; exact Finset.mem_image_of_mem π x.2⟩
  invFun y := ⟨π.symm y.1, by
    have hy : y.1 ∈ I.image π := by rw [hπ]; exact y.2
    rcases Finset.mem_image.mp hy with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (π.symm_apply_apply x.1)
  right_inv y := Subtype.ext (π.apply_symm_apply y.1)

private def restrictPermRight {m : ℕ} (I S₀ : Finset (Fin m))
    (π : Equiv.Perm (Fin m)) (hπ : I.image π = S₀) :
    (Iᶜ : Finset (Fin m)) ≃ (S₀ᶜ : Finset (Fin m)) where
  toFun x := ⟨π x.1, Finset.mem_compl.mpr fun hmem ↦ by
    have hx : x.1 ∈ I := by
      have hmem' : π x.1 ∈ I.image π := by rw [hπ]; exact hmem
      rcases Finset.mem_image.mp hmem' with ⟨z, hz, hzx⟩
      exact (π.injective hzx) ▸ hz
    exact (Finset.mem_compl.mp x.2) hx⟩
  invFun y := ⟨π.symm y.1, Finset.mem_compl.mpr fun hmem ↦ by
    have hy : y.1 ∈ I.image π :=
      Finset.mem_image.mpr ⟨π.symm y.1, hmem, π.apply_symm_apply y.1⟩
    rw [hπ] at hy
    exact (Finset.mem_compl.mp y.2) hy⟩
  left_inv x := Subtype.ext (π.symm_apply_apply x.1)
  right_inv y := Subtype.ext (π.apply_symm_apply y.1)

private lemma card_perm_image_eq_le {m : ℕ} (I S₀ : Finset (Fin m)) :
    #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ I.image π = S₀)) ≤
      Nat.factorial #I * Nat.factorial #(Iᶜ) := by
  let F := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ I.image π = S₀)
  by_cases hne : F.Nonempty
  · obtain ⟨π₀, hπ₀_mem⟩ := hne
    have hπ₀ : I.image π₀ = S₀ := (Finset.mem_filter.mp hπ₀_mem).2
    let eL := restrictPermLeft I S₀ π₀ hπ₀
    let eR := restrictPermRight I S₀ π₀ hπ₀
    let φ : Equiv.Perm (Fin m) → (I ≃ S₀) × ((Iᶜ : Finset (Fin m)) ≃ (S₀ᶜ : Finset (Fin m))) :=
      fun π ↦ if h : I.image π = S₀ then
        (restrictPermLeft I S₀ π h, restrictPermRight I S₀ π h) else (eL, eR)
    have hinj : Set.InjOn φ F := by
      intro π₁ h₁ π₂ h₂ hEq
      have hp₁ : I.image π₁ = S₀ := (Finset.mem_filter.mp h₁).2
      have hp₂ : I.image π₂ = S₀ := (Finset.mem_filter.mp h₂).2
      simp only [φ, hp₁, ↓reduceDIte, hp₂, Prod.mk.injEq] at hEq
      refine Equiv.ext fun j ↦ ?_
      by_cases hj : j ∈ I
      · exact congrArg Subtype.val (DFunLike.congr_fun hEq.1 ⟨j, hj⟩)
      · have hj' : j ∈ Iᶜ := Finset.mem_compl.mpr hj
        exact congrArg Subtype.val (DFunLike.congr_fun hEq.2 ⟨j, hj'⟩)
    have hle : #F ≤ #(Finset.univ :
        Finset ((I ≃ S₀) × ((Iᶜ : Finset (Fin m)) ≃ (S₀ᶜ : Finset (Fin m))))) :=
      Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_equiv eL, Fintype.card_equiv eR,
      Fintype.card_coe, Fintype.card_coe] at hle
    exact hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change #F ≤ _
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

/-- For an additively dissociated set `D : Finset G` of cardinality `m` with `e : Fin m ≃ D` and
`1 ≤ k' ≤ r ≤ m`, the number of permutations `π : Equiv.Perm (Fin m)` whose induced length-`k'`
prefix sum equals `x` is at most `Nat.factorial m / Nat.choose m k'` (written product-wise as
`#filter * Nat.choose m k' ≤ Nat.factorial m`). -/
theorem card_perm_prefix_sum_eq_le {G : Type*} [AddCommGroup G] [DecidableEq G] {m r : ℕ}
    (hr : r ≤ m) {D : Finset G} (hD : AddDissociated (D : Set G)) (e : Fin m ≃ D)
    (k' : ℕ) (hk1 : 1 ≤ k') (hkr : k' ≤ r) (x : G) :
    #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        partialSum (fun i ↦ (inducedSubOrder hr e π i).1) ⟨k' - 1, by omega⟩ = x)) *
      Nat.choose m k' ≤ Nat.factorial m := by
  let I : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.1 < k')
  have hI_card : #I = k' := card_filter_val_lt (hkr.trans hr)
  let F := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
    partialSum (fun i ↦ (inducedSubOrder hr e π i).1) ⟨k' - 1, by omega⟩ = x)
  by_cases hne : F.Nonempty
  · obtain ⟨π₀, hπ₀_mem⟩ := hne
    let S₀ : Finset (Fin m) := I.image π₀
    have hsum₀ : ∑ j ∈ S₀, (e j).1 = x := by
      have h1 := (Finset.mem_filter.mp hπ₀_mem).2
      rwa [partialSum_inducedSubOrder_eq_sum hr e π₀ k' hk1 hkr] at h1
    have hinj_e : Function.Injective (fun j : Fin m ↦ (e j).1) :=
      Subtype.coe_injective.comp e.injective
    have hF_sub : F ⊆ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ I.image π = S₀) := by
      intro π hπ
      have hsum : ∑ j ∈ I.image π, (e j).1 = ∑ j ∈ S₀, (e j).1 := by
        have h1 := (Finset.mem_filter.mp hπ).2
        rw [partialSum_inducedSubOrder_eq_sum hr e π k' hk1 hkr] at h1
        exact h1.trans hsum₀.symm
      have himg_eq : (I.image π).image (fun j ↦ (e j).1) = S₀.image (fun j ↦ (e j).1) := by
        refine hD (fun y hy ↦ ?_) (fun y hy ↦ ?_) ?_
        · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          exact (e j).2
        · rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          exact (e j).2
        · dsimp only
          rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj_e h),
            Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj_e h), hsum]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ π, Finset.image_injective hinj_e himg_eq⟩
    have hcard_le : #F ≤ Nat.factorial k' * Nat.factorial (m - k') := by
      have h1 := (Finset.card_le_card hF_sub).trans (card_perm_image_eq_le I S₀)
      have hcompl : #(Iᶜ) = m - k' := by
        rw [Finset.card_compl, Fintype.card_fin, hI_card]
      rwa [hI_card, hcompl] at h1
    calc
      #F * Nat.choose m k'
        ≤ Nat.factorial k' * Nat.factorial (m - k') * Nat.choose m k' :=
          Nat.mul_le_mul_right _ hcard_le
      _ = Nat.choose m k' * Nat.factorial k' * Nat.factorial (m - k') := by ring
      _ = Nat.factorial m := Nat.choose_mul_factorial_mul_factorial (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change #F * _ ≤ _
    rw [hne, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-- **Balanced `4`-splitting anti-concentration bound**: for an additively dissociated set
`D : Finset G` with `4 ∣ #D`, every nonempty proper subset `I ⊂ Fin 4`, and every `x : G`,
the fraction of balanced `4`-partitions whose `I`-parts sum to `x` is at most
`(Nat.choose #D (#D * #I / 4))⁻¹ ≤ (Nat.choose #D (#D / 4))⁻¹`. -/
theorem splitting_prob_le {G : Type*} [AddCommGroup G] [DecidableEq G] {D : Finset G}
    (hD : AddDissociated (D : Set G)) (hD4 : 4 ∣ #D) {I : Finset (Fin 4)}
    (hI_ne : I.Nonempty) (hI_univ : I ≠ Finset.univ) (x : G) :
    ((D.balancedQuadPartitions.filter fun f ↦
        ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.1 = x).card : ℝ) /
      (D.balancedQuadPartitions.card : ℝ) ≤ (Nat.choose #D (#D * #I / 4) : ℝ)⁻¹ ∧
    ((D.balancedQuadPartitions.filter fun f ↦
        ∑ i ∈ I, ∑ d ∈ D.attach.filter (fun d ↦ f d = i), d.1 = x).card : ℝ) /
      (D.balancedQuadPartitions.card : ℝ) ≤ (Nat.choose #D (#D / 4) : ℝ)⁻¹ :=
  ⟨Finset.addDissociated_splitting_prob_le hD hD4 I x,
    Finset.addDissociated_splitting_prob_le_quarter hD hD4 hI_ne hI_univ x⟩

/-! ### 3. Block Acceptability Predicates and Probability Bounds -/

/-- A sequence `t : Fin q → G` is an acceptable head ordering relative to `(p, n, δ, K)` if
none of its nonempty prefixes of length at most `min K q` has sum in
`(initialSegmentSums p).image (-·) ∪ (initialSegmentSums n).image (δ + ·)`. -/
@[expose] def IsAcceptableHead {G : Type*} [AddCommGroup G] [DecidableEq G] {m_p m_n q : ℕ}
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (t : Fin q → G) : Prop :=
  ∀ k' : ℕ, (hk1 : 1 ≤ k') → (hkq : k' ≤ min K q) →
    partialSum t ⟨k' - 1, by omega⟩ ∉
      (initialSegmentSums p).image (-·) ∪ (initialSegmentSums n).image (δ + ·)

/-- Definitional unfolding of `IsAcceptableHead`. -/
theorem isAcceptableHead_def {G : Type*} [AddCommGroup G] [DecidableEq G] {m_p m_n q : ℕ}
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (t : Fin q → G) :
    IsAcceptableHead p n δ K t ↔
      ∀ k' : ℕ, (hk1 : 1 ≤ k') → (hkq : k' ≤ min K q) →
        partialSum t ⟨k' - 1, by omega⟩ ∉
          (initialSegmentSums p).image (-·) ∪ (initialSegmentSums n).image (δ + ·) :=
  Iff.rfl

/-- Canonical decidability of `IsAcceptableHead` via bounded `Fin (min K q)` quantification. -/
instance instDecidableIsAcceptableHead {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m_p m_n q : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (t : Fin q → G) :
    Decidable (IsAcceptableHead p n δ K t) :=
  decidable_of_iff
    (∀ r : Fin (min K q),
      partialSum t ⟨r.1, lt_of_lt_of_le r.2 (min_le_right K q)⟩ ∉
        (initialSegmentSums p).image (-·) ∪ (initialSegmentSums n).image (δ + ·))
    ⟨fun h k' hk1 hkq ↦ h ⟨k' - 1, by omega⟩,
     fun h r ↦ h (r.1 + 1) (by omega) (by omega)⟩

@[simp, grind =]
theorem isAcceptableHead_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {m_p m_n q : ℕ}
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (t : Fin q → G) :
    IsAcceptableHead p n δ K t ↔
      ∀ k' : ℕ, (hk1 : 1 ≤ k') → (hkq : k' ≤ min K q) →
        (0 ≠ partialSum t ⟨k' - 1, by omega⟩ ∧
          ∀ i : Fin m_p, -partialSum p i ≠ partialSum t ⟨k' - 1, by omega⟩) ∧
        (δ ≠ partialSum t ⟨k' - 1, by omega⟩ ∧
          ∀ j : Fin m_n, δ + partialSum n j ≠ partialSum t ⟨k' - 1, by omega⟩) := by
  rw [IsAcceptableHead]
  refine forall_congr' fun k' ↦ forall_congr' fun hk1 ↦ forall_congr' fun hkq ↦ ?_
  set s := partialSum t ⟨k' - 1, by omega⟩
  simp only [Finset.mem_union, Finset.mem_image, mem_initialSegmentSums_iff, not_or, not_exists,
    not_and]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨⟨fun h0 ↦ hp 0 (Or.inl rfl) (by simpa [neg_zero] using h0),
      fun i hi ↦ hp (partialSum p i) (Or.inr ⟨i, rfl⟩) hi⟩,
      ⟨fun hδ ↦ hn 0 (Or.inl rfl) (by simpa using hδ),
      fun j hj ↦ hn (partialSum n j) (Or.inr ⟨j, rfl⟩) hj⟩⟩
  · rintro ⟨⟨h0, hp⟩, ⟨hδ, hn⟩⟩
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · rcases hu with rfl | ⟨i, rfl⟩
      · simpa [neg_zero] using h0
      · exact hp i
    · rcases hv with rfl | ⟨j, rfl⟩
      · simpa using hδ
      · exact hn j

/-- A sequence `t : Fin q → G` is an acceptable tail ordering relative to `(p, n, δ, K)` if
none of its nonempty prefixes of length at most `min K q` has sum in
`(initialSegmentSums n).image (-·) ∪ (initialSegmentSums p).image (δ + ·)`. -/
@[expose] def IsAcceptableTail {G : Type*} [AddCommGroup G] [DecidableEq G] {m_p m_n q : ℕ}
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (t : Fin q → G) : Prop :=
  ∀ k' : ℕ, (hk1 : 1 ≤ k') → (hkq : k' ≤ min K q) →
    partialSum t ⟨k' - 1, by omega⟩ ∉
      (initialSegmentSums n).image (-·) ∪ (initialSegmentSums p).image (δ + ·)

/-- Definitional unfolding of `IsAcceptableTail`. -/
theorem isAcceptableTail_def {G : Type*} [AddCommGroup G] [DecidableEq G] {m_p m_n q : ℕ}
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (t : Fin q → G) :
    IsAcceptableTail p n δ K t ↔
      ∀ k' : ℕ, (hk1 : 1 ≤ k') → (hkq : k' ≤ min K q) →
        partialSum t ⟨k' - 1, by omega⟩ ∉
          (initialSegmentSums n).image (-·) ∪ (initialSegmentSums p).image (δ + ·) :=
  Iff.rfl

/-- Canonical decidability of `IsAcceptableTail` via bounded `Fin (min K q)` quantification. -/
instance instDecidableIsAcceptableTail {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m_p m_n q : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (t : Fin q → G) :
    Decidable (IsAcceptableTail p n δ K t) :=
  decidable_of_iff (IsAcceptableHead n p δ K t) Iff.rfl

@[simp, grind =]
theorem isAcceptableTail_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {m_p m_n q : ℕ}
    (p : Fin m_p → G) (n : Fin m_n → G) (δ : G) (K : ℕ) (t : Fin q → G) :
    IsAcceptableTail p n δ K t ↔
      ∀ k' : ℕ, (hk1 : 1 ≤ k') → (hkq : k' ≤ min K q) →
        (0 ≠ partialSum t ⟨k' - 1, by omega⟩ ∧
          ∀ j : Fin m_n, -partialSum n j ≠ partialSum t ⟨k' - 1, by omega⟩) ∧
        (δ ≠ partialSum t ⟨k' - 1, by omega⟩ ∧
          ∀ i : Fin m_p, δ + partialSum p i ≠ partialSum t ⟨k' - 1, by omega⟩) :=
  isAcceptableHead_iff n p δ K t

private lemma three_mul_choose_le_succ {m K s : ℕ} (hKm : 4 * K ≤ m) (hs : s + 1 ≤ K) :
    3 * Nat.choose m s ≤ Nat.choose m (s + 1) := by
  have h1 : (s + 1) * Nat.choose m (s + 1) = (m - s) * Nat.choose m s := by
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  have h2 : (s + 1) * (3 * Nat.choose m s) ≤ (s + 1) * Nat.choose m (s + 1) := by
    rw [h1, show (s + 1) * (3 * Nat.choose m s) = 3 * (s + 1) * Nat.choose m s by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos s)

private lemma three_pow_mul_choose_le {m K a d : ℕ} (hKm : 4 * K ≤ m) (had : a + d ≤ K) :
    3 ^ d * Nat.choose m a ≤ Nat.choose m (a + d) := by
  induction d with
  | zero => simp
  | succ u ih =>
    have h1 : 3 * (3 ^ u * Nat.choose m a) ≤ 3 * Nat.choose m (a + u) :=
      Nat.mul_le_mul_left 3 (ih (by omega))
    have h2 : 3 * Nat.choose m (a + u) ≤ Nat.choose m (a + u + 1) :=
      three_mul_choose_le_succ hKm (by omega)
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact h1.trans h2

private lemma choose_le_choose_of_le {m K a b : ℕ} (hKm : 4 * K ≤ m) (hab : a ≤ b) (hb : b ≤ K) :
    Nat.choose m a ≤ Nat.choose m b := by
  have h1 := three_pow_mul_choose_le hKm (show a + (b - a) ≤ K by omega)
  have h2 : Nat.choose m a ≤ 3 ^ (b - a) * Nat.choose m a :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  rw [show a + (b - a) = b by omega] at h1
  exact h2.trans h1

private lemma two_mul_sum_choose_le {m K u : ℕ} (hKm : 4 * K ≤ m) (hu : u + 1 ≤ K) :
    2 * (∑ r ∈ Finset.range u, Nat.choose m (r + 1)) ≤ Nat.choose m (u + 1) := by
  induction u with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 := ih (by omega)
    have h2 := three_mul_choose_le_succ hKm hu
    omega

private lemma div_floor_add_one_add_self_le (y : ℝ) (hy : 0 ≤ y) :
    let L : ℕ := Nat.floor (Real.sqrt y) + 1
    y / (L : ℝ) + (L : ℝ) ≤ 2 * Real.sqrt y + 1 := by
  intro L
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hL_cast : (L : ℝ) = (Nat.floor (Real.sqrt y) : ℝ) + 1 := by
    simp [L]
  have hsqrt_lt : Real.sqrt y < (L : ℝ) := by
    rw [hL_cast]
    exact Nat.lt_floor_add_one (Real.sqrt y)
  have hdiv : y / (L : ℝ) ≤ Real.sqrt y := by
    rw [div_le_iff₀ hL_pos]
    calc
      y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy).symm
      _ ≤ Real.sqrt y * (L : ℝ) := mul_le_mul_of_nonneg_left hsqrt_lt.le (Real.sqrt_nonneg y)
  have hfloor : (L : ℝ) ≤ Real.sqrt y + 1 := by
    rw [hL_cast]
    linarith [Nat.floor_le (Real.sqrt_nonneg y)]
  linarith

private lemma card_targetSet_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (D₁ D₂ : Finset G) (δ : G) (k' : ℕ) :
    #((subsetSumsEq k' D₁).image (-·) ∪
        (subsetSumsEq k' D₂).image (fun z ↦ -δ + z)) ≤
      Nat.choose #D₁ k' + Nat.choose #D₂ k' := by
  calc
    #((subsetSumsEq k' D₁).image (-·) ∪ (subsetSumsEq k' D₂).image (fun z ↦ -δ + z))
      ≤ #((subsetSumsEq k' D₁).image (-·)) +
          #((subsetSumsEq k' D₂).image (fun z ↦ -δ + z)) :=
        Finset.card_union_le _ _
    _ ≤ #(subsetSumsEq k' D₁) + #(subsetSumsEq k' D₂) :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ Nat.choose #D₁ k' + Nat.choose #D₂ k' :=
        Nat.add_le_add (card_subsetSumsEq_le k' D₁) (card_subsetSumsEq_le k' D₂)

private lemma card_sum_prev_targetSet_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m K : ℕ} (hKm : 4 * K ≤ m) {D₁ D₂ : Finset G} (hD₁ : #D₁ = m) (hD₂ : #D₂ = m)
    (δ : G) (j : Fin K) :
    ∑ i ∈ Finset.univ.filter (· < j),
        #((subsetSumsEq (i.1 + 1) D₁).image (-·) ∪
            (subsetSumsEq (i.1 + 1) D₂).image (fun z ↦ -δ + z)) ≤
      3 * (if j.1 = 0 then 0 else Nat.choose m j.1) := by
  have hsum_eq : ∑ i ∈ Finset.univ.filter (· < j),
      #((subsetSumsEq (i.1 + 1) D₁).image (-·) ∪
          (subsetSumsEq (i.1 + 1) D₂).image (fun z ↦ -δ + z)) =
      ∑ r ∈ Finset.range j.1,
        #((subsetSumsEq (r + 1) D₁).image (-·) ∪
            (subsetSumsEq (r + 1) D₂).image (fun z ↦ -δ + z)) := by
    refine Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
      exact Finset.mem_range.mpr hi
    · have hrj : r < j.1 := Finset.mem_range.mp hr
      exact ⟨⟨r, lt_trans hrj j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hrj⟩, rfl⟩
  have hsum_le : ∑ r ∈ Finset.range j.1,
      #((subsetSumsEq (r + 1) D₁).image (-·) ∪
          (subsetSumsEq (r + 1) D₂).image (fun z ↦ -δ + z)) ≤
      2 * ∑ r ∈ Finset.range j.1, Nat.choose m (r + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h1 := card_targetSet_le D₁ D₂ δ (r + 1)
    rw [hD₁, hD₂] at h1
    omega
  rw [hsum_eq]
  split_ifs with hj0
  · simp [hj0]
  · obtain ⟨u, hu⟩ : ∃ u, j.1 = u + 1 := ⟨j.1 - 1, by omega⟩
    rw [hu] at hsum_le ⊢
    have hsum_rhs : 2 * ∑ r ∈ Finset.range (u + 1), Nat.choose m (r + 1) =
        2 * ∑ r ∈ Finset.range u, Nat.choose m (r + 1) + 2 * Nat.choose m (u + 1) := by
      rw [Finset.sum_range_succ, mul_add]
    have hprev := two_mul_sum_choose_le hKm (show u + 1 ≤ K by omega)
    omega

private lemma card_inter_targetSet_real_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m K : ℕ} (hKm : 4 * K ≤ m) {D₁ D₂ : Finset G} (hD₁ : #D₁ = m) (hD₂ : #D₂ = m)
    {m_s : ℕ} (s : Fin m_s → G) (δ : G) (j : Fin K)
    (hs : let Y : Fin K → Finset G := fun r ↦
        (subsetSumsEq (r.1 + 1) D₁).image (-·) ∪
          (subsetSumsEq (r.1 + 1) D₂).image (fun z ↦ -δ + z)
      ∀ (r : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums s ∩ Y r) : ℝ) ≤
          (#(Y r) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (r.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < r), (#(Y i) : ℝ)) :
    let Y_j : Finset G :=
      (subsetSumsEq (j.1 + 1) D₁).image (-·) ∪
        (subsetSumsEq (j.1 + 1) D₂).image (fun z ↦ -δ + z)
    (#(initialSegmentSums s ∩ Y_j) : ℝ) ≤
      3 * Real.sqrt (Nat.choose m (j.1 + 1) : ℝ) + 6 + 4 * (K : ℝ) +
        12 * ((if j.1 = 0 then 0 else Nat.choose m j.1 : ℕ) : ℝ) := by
  intro Y_j
  let L : ℕ := Nat.floor (Real.sqrt (#Y_j : ℝ)) + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have h1 := hs j L hL_pos
  have h2 := div_floor_add_one_add_self_le (#Y_j : ℝ) (Nat.cast_nonneg _)
  have hY_nat : #Y_j ≤ 2 * Nat.choose m (j.1 + 1) := by
    have h := card_targetSet_le D₁ D₂ δ (j.1 + 1)
    rw [hD₁, hD₂] at h
    dsimp only [Y_j]
    omega
  have hY_real : (#Y_j : ℝ) ≤ 2 * (Nat.choose m (j.1 + 1) : ℝ) := by exact_mod_cast hY_nat
  have hsqrt_le : 2 * Real.sqrt (#Y_j : ℝ) ≤ 3 * Real.sqrt (Nat.choose m (j.1 + 1) : ℝ) := by
    have hsq2 : 2 * Real.sqrt 2 ≤ 3 := by
      have hnonneg : 0 ≤ 2 * Real.sqrt 2 := by positivity
      have hsq_le : (2 * Real.sqrt 2) ^ 2 ≤ 3 ^ 2 := by
        calc
          (2 * Real.sqrt 2) ^ 2 = 4 * (Real.sqrt 2) ^ 2 := by ring
          _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ ≤ 3 ^ 2 := by norm_num
      nlinarith
    calc
      2 * Real.sqrt (#Y_j : ℝ)
        ≤ 2 * Real.sqrt (2 * (Nat.choose m (j.1 + 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY_real) (by norm_num)
      _ = (2 * Real.sqrt 2) * Real.sqrt (Nat.choose m (j.1 + 1) : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), mul_assoc]
      _ ≤ 3 * Real.sqrt (Nat.choose m (j.1 + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)
  have hprev_nat := card_sum_prev_targetSet_le hKm hD₁ hD₂ δ j
  have hprev_real :
      (∑ i ∈ Finset.univ.filter (· < j),
        (#((subsetSumsEq (i.1 + 1) D₁).image (-·) ∪
            (subsetSumsEq (i.1 + 1) D₂).image (fun z ↦ -δ + z)) : ℝ)) ≤
        3 * ((if j.1 = 0 then 0 else Nat.choose m j.1 : ℕ) : ℝ) := by
    exact_mod_cast hprev_nat
  have hjK : (j.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.2.le
  dsimp only at h1 h2
  linarith

private lemma badSet_div_choose_le {m K : ℕ} (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    (j : Fin K) (b : ℝ)
    (hb : b ≤ 6 * Real.sqrt (Nat.choose m (j.1 + 1) : ℝ) + 12 + 8 * (K : ℝ) +
      24 * ((if j.1 = 0 then 0 else Nat.choose m j.1 : ℕ) : ℝ)) :
    b / (Nat.choose m (j.1 + 1) : ℝ) ≤ (1 / 100 : ℝ) / (K : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_pos
  have hsqrt_m : 2000 * (K : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    linarith
  have hm_ge_K2 : 4000000 * (K : ℝ) ^ 2 ≤ (m : ℝ) := by
    calc
      4000000 * (K : ℝ) ^ 2 = (2000 * (K : ℝ)) ^ 2 := by ring
      _ ≤ (Real.sqrt (m : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hsqrt_m 2
      _ = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hm_ge_K : 4000000 * (K : ℝ) ≤ (m : ℝ) := by
    have hK_le_sq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    linarith
  set c : ℝ := (Nat.choose m (j.1 + 1) : ℝ)
  have hm_le_c : (m : ℝ) ≤ c := by
    have h2 : m ≤ Nat.choose m (j.1 + 1) := by
      simpa [Nat.choose_one_right] using
        @choose_le_choose_of_le m K 1 (j.1 + 1) hKm (by omega) j.2
    dsimp only [c]
    exact_mod_cast h2
  have hc_pos : 0 < c := hm_pos.trans_le hm_le_c
  have hterm1 : 6 * Real.sqrt c / c ≤ (3 / 1000 : ℝ) / (K : ℝ) := by
    have hsqrt_c_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    have hdiv_eq : 6 * Real.sqrt c / c = 6 / Real.sqrt c := by
      calc
        6 * Real.sqrt c / c = 6 * Real.sqrt c / (Real.sqrt c * Real.sqrt c) := by
            rw [Real.mul_self_sqrt hc_pos.le]
        _ = 6 / Real.sqrt c := by field_simp
    rw [hdiv_eq]
    have hle_sqrt : 2000 * (K : ℝ) ≤ Real.sqrt c :=
      hsqrt_m.trans (Real.sqrt_le_sqrt hm_le_c)
    calc
      6 / Real.sqrt c ≤ 6 / (2000 * (K : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hle_sqrt
      _ = (3 / 1000 : ℝ) / (K : ℝ) := by ring
  have hterm2 : 12 / c ≤ (12 / 4000000 : ℝ) / (K : ℝ) := by
    calc
      12 / c ≤ 12 / (4000000 * (K : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (hm_ge_K.trans hm_le_c)
      _ = (12 / 4000000 : ℝ) / (K : ℝ) := by ring
  have hterm3 : 8 * (K : ℝ) / c ≤ (1 / 500000 : ℝ) / (K : ℝ) := by
    calc
      8 * (K : ℝ) / c ≤ 8 * (K : ℝ) / (4000000 * (K : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hm_ge_K2.trans hm_le_c)
      _ = (1 / 500000 : ℝ) / (K : ℝ) := by field_simp; norm_num
  have hterm4 :
      24 * ((if j.1 = 0 then 0 else Nat.choose m j.1 : ℕ) : ℝ) / c ≤
        (96 / 12000000 : ℝ) / (K : ℝ) := by
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte, CharP.cast_eq_zero, mul_zero, zero_div]
      positivity
    · simp only [hj0, ↓reduceIte]
      have hsucc : (j.1 + 1) * Nat.choose m (j.1 + 1) = (m - j.1) * Nat.choose m j.1 := by
        rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
      have hnat : 3 * m * Nat.choose m j.1 ≤ 4 * K * Nat.choose m (j.1 + 1) := by
        have h1 : 3 * m ≤ 4 * (m - j.1) := by omega
        have h2 : 4 * (m - j.1) * Nat.choose m j.1 = 4 * (j.1 + 1) * Nat.choose m (j.1 + 1) := by
          calc
            4 * (m - j.1) * Nat.choose m j.1 = 4 * ((m - j.1) * Nat.choose m j.1) := by ring
            _ = 4 * ((j.1 + 1) * Nat.choose m (j.1 + 1)) := by rw [hsucc]
            _ = 4 * (j.1 + 1) * Nat.choose m (j.1 + 1) := by ring
        have h3 : 4 * (j.1 + 1) * Nat.choose m (j.1 + 1) ≤ 4 * K * Nat.choose m (j.1 + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        exact (Nat.mul_le_mul_right _ h1).trans (h2 ▸ h3)
      have hreal : 3 * (m : ℝ) * (Nat.choose m j.1 : ℝ) ≤ 4 * (K : ℝ) * c := by
        dsimp only [c]
        exact_mod_cast hnat
      have hprev_div : (Nat.choose m j.1 : ℝ) / c ≤ 4 * (K : ℝ) / (3 * (m : ℝ)) := by
        rw [div_le_div_iff₀ hc_pos (by positivity)]
        linarith
      calc
        24 * (Nat.choose m j.1 : ℝ) / c
          = 24 * ((Nat.choose m j.1 : ℝ) / c) := by ring
        _ ≤ 24 * (4 * (K : ℝ) / (3 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hprev_div (by norm_num)
        _ ≤ 24 * (4 * (K : ℝ) / (3 * (4000000 * (K : ℝ) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) (by norm_num)
            linarith
        _ = (96 / 12000000 : ℝ) / (K : ℝ) := by field_simp; norm_num
  calc
    b / c
      ≤ (6 * Real.sqrt c + 12 + 8 * (K : ℝ) +
          24 * ((if j.1 = 0 then 0 else Nat.choose m j.1 : ℕ) : ℝ)) / c :=
        div_le_div_of_nonneg_right hb hc_pos.le
    _ = 6 * Real.sqrt c / c + 12 / c + 8 * (K : ℝ) / c +
          24 * ((if j.1 = 0 then 0 else Nat.choose m j.1 : ℕ) : ℝ) / c := by ring
    _ ≤ (3 / 1000 : ℝ) / (K : ℝ) + (12 / 4000000 : ℝ) / (K : ℝ) +
          (1 / 500000 : ℝ) / (K : ℝ) + (96 / 12000000 : ℝ) / (K : ℝ) := by linarith
    _ = (3 / 1000 + 12 / 4000000 + 1 / 500000 + 96 / 12000000 : ℝ) / (K : ℝ) := by ring
    _ ≤ (1 / 100 : ℝ) / (K : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hK_real_pos.le

/-- **Acceptability cardinality bound for the first block `D₀`**: under the greedy
target-intersection hypotheses on `p` and `n`, at least a `0.99` fraction (and in particular at
least half, and at least one) of permutations of `D₀` induce an acceptable head ordering
`IsAcceptableHead p n δ K`. -/
theorem card_acceptableHead_ge {G : Type*} [AddCommGroup G] [DecidableEq G] {m q K : ℕ}
    (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D₀ D_last : Finset G} (hD₀ : AddDissociated (D₀ : Set G)) (e₀ : Fin m ≃ D₀)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D_last).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D_last).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ))
    (hD_last : #D_last = m) :
    100 * #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        ¬ IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1))) ≤
      Nat.factorial m ∧
    Nat.factorial m ≤ 2 * #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1))) ∧
    Finset.Nonempty (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1))) := by
  have hD₀_card : #D₀ = m := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e₀, Fintype.card_fin]
  let seq : Equiv.Perm (Fin m) → Fin q → G := fun π i ↦ (e₀ (π ⟨i.1, by omega⟩)).1
  let BadPerms :=
    Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ¬ IsAcceptableHead p n δ K (seq π))
  let GoodPerms :=
    Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ IsAcceptableHead p n δ K (seq π))
  let BadPermsAt : Fin K → Finset (Equiv.Perm (Fin m)) := fun j ↦
    Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
      partialSum (seq π) ⟨j.1, by omega⟩ ∈
        (initialSegmentSums p).image (-·) ∪ (initialSegmentSums n).image (δ + ·))
  have hcov : BadPerms ⊆ Finset.univ.biUnion BadPermsAt := by
    intro π hπ
    have hnot : ¬ IsAcceptableHead p n δ K (seq π) := (Finset.mem_filter.mp hπ).2
    rw [isAcceptableHead_def] at hnot
    push Not at hnot
    obtain ⟨k', hk1, hkq, hmem⟩ := hnot
    have hkK : k' ≤ K := hkq.trans (min_le_left K q)
    let j : Fin K := ⟨k' - 1, by omega⟩
    have hj_eq : (⟨j.1, by omega⟩ : Fin q) = ⟨k' - 1, by omega⟩ := Fin.ext rfl
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ π, hj_eq ▸ hmem⟩⟩
  have hBad_j : ∀ j : Fin K,
      (#(BadPermsAt j) : ℝ) ≤ ((1 / 100 : ℝ) / (K : ℝ)) * (Nat.factorial m : ℝ) := by
    intro j
    let Y_p_j : Finset G :=
      (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
        (subsetSumsEq (j.1 + 1) D_last).image (fun z ↦ -δ + z)
    let Y_n_j : Finset G :=
      (subsetSumsEq (j.1 + 1) D_last).image (-·) ∪
        (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
    let BadSet : Finset G :=
      (initialSegmentSums p ∩ Y_p_j).image (-·) ∪ (initialSegmentSums n ∩ Y_n_j).image (δ + ·)
    have hBad_sub : BadPermsAt j ⊆ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        partialSum (seq π) ⟨j.1, by omega⟩ ∈ BadSet) := by
      intro π hπ
      have hmem := (Finset.mem_filter.mp hπ).2
      have hsub_sum : partialSum (seq π) ⟨j.1, by omega⟩ ∈ subsetSumsEq (j.1 + 1) D₀ := by
        have h := partialSum_inducedSubOrder_mem_subsetSumsEq (by omega : q ≤ m) e₀ π
          (j.1 + 1) (by omega) (by omega)
        exact h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_⟩
      rcases Finset.mem_union.mp hmem with hp_mem | hn_mem
      · rcases Finset.mem_image.mp hp_mem with ⟨u, hu_p, hu_eq⟩
        have hu_Yp : u ∈ Y_p_j := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨partialSum (seq π) ⟨j.1, by omega⟩, hsub_sum,
            (neg_eq_iff_eq_neg.mp hu_eq).symm⟩)
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨hu_p, hu_Yp⟩, hu_eq⟩)
      · rcases Finset.mem_image.mp hn_mem with ⟨v, hv_n, hv_eq⟩
        have hv_Yn : v ∈ Y_n_j := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨partialSum (seq π) ⟨j.1, by omega⟩, hsub_sum,
            (eq_neg_add_of_add_eq hv_eq).symm⟩)
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr ⟨hv_n, hv_Yn⟩, hv_eq⟩)
    have hsub_bi : Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        partialSum (seq π) ⟨j.1, by omega⟩ ∈ BadSet) ⊆
        BadSet.biUnion (fun x ↦ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          partialSum (seq π) ⟨j.1, by omega⟩ = x)) := by
      intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hπ ⊢
      exact ⟨_, hπ, rfl⟩
    have hcard_mul : #(BadPermsAt j) * Nat.choose m (j.1 + 1) ≤ #BadSet * Nat.factorial m := by
      calc
        #(BadPermsAt j) * Nat.choose m (j.1 + 1)
          ≤ #(BadSet.biUnion (fun x ↦ Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
              partialSum (seq π) ⟨j.1, by omega⟩ = x))) * Nat.choose m (j.1 + 1) :=
            Nat.mul_le_mul_right _
              ((Finset.card_le_card hBad_sub).trans (Finset.card_le_card hsub_bi))
        _ ≤ (∑ x ∈ BadSet, #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
              partialSum (seq π) ⟨j.1, by omega⟩ = x))) * Nat.choose m (j.1 + 1) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ x ∈ BadSet, #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
              partialSum (seq π) ⟨j.1, by omega⟩ = x)) * Nat.choose m (j.1 + 1) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _x ∈ BadSet, Nat.factorial m :=
            Finset.sum_le_sum fun x _ ↦
              card_perm_prefix_sum_eq_le (by omega : q ≤ m) hD₀ e₀ (j.1 + 1) (by omega)
                (by omega) x
        _ = #BadSet * Nat.factorial m := by simp
    have hBadSet_nat :
        #BadSet ≤ #(initialSegmentSums p ∩ Y_p_j) + #(initialSegmentSums n ∩ Y_n_j) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hp_real := card_inter_targetSet_real_le hKm hD₀_card hD_last p δ j hp
    have hn_real := card_inter_targetSet_real_le hKm hD_last hD₀_card n δ j hn
    have hBadSet_real : (#BadSet : ℝ) ≤
        6 * Real.sqrt (Nat.choose m (j.1 + 1) : ℝ) + 12 + 8 * (K : ℝ) +
          24 * ((if j.1 = 0 then 0 else Nat.choose m j.1 : ℕ) : ℝ) := by
      have hcast : (#BadSet : ℝ) ≤
          (#(initialSegmentSums p ∩ Y_p_j) : ℝ) + (#(initialSegmentSums n ∩ Y_n_j) : ℝ) := by
        exact_mod_cast hBadSet_nat
      dsimp only at hp_real hn_real
      linarith
    have hdiv_le := badSet_div_choose_le hK_pos hKm hK_sqrt j (#BadSet : ℝ) hBadSet_real
    have hc_pos : (0 : ℝ) < (Nat.choose m (j.1 + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmul_real : (#(BadPermsAt j) : ℝ) * (Nat.choose m (j.1 + 1) : ℝ) ≤
        (#BadSet : ℝ) * (Nat.factorial m : ℝ) := by
      exact_mod_cast hcard_mul
    calc
      (#(BadPermsAt j) : ℝ)
        ≤ ((#BadSet : ℝ) * (Nat.factorial m : ℝ)) / (Nat.choose m (j.1 + 1) : ℝ) :=
          (le_div_iff₀ hc_pos).mpr hmul_real
      _ = ((#BadSet : ℝ) / (Nat.choose m (j.1 + 1) : ℝ)) * (Nat.factorial m : ℝ) := by ring
      _ ≤ ((1 / 100 : ℝ) / (K : ℝ)) * (Nat.factorial m : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)
  have hBad_nat_sum : #BadPerms ≤ ∑ j : Fin K, #(BadPermsAt j) :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hBad_real : (#BadPerms : ℝ) ≤ (1 / 100 : ℝ) * (Nat.factorial m : ℝ) := by
    have h1 : (#BadPerms : ℝ) ≤ ∑ j : Fin K, (#(BadPermsAt j) : ℝ) := by
      exact_mod_cast hBad_nat_sum
    have h2 : ∑ j : Fin K, (#(BadPermsAt j) : ℝ) ≤
        ∑ _j : Fin K, ((1 / 100 : ℝ) / (K : ℝ)) * (Nat.factorial m : ℝ) :=
      Finset.sum_le_sum fun j _ ↦ hBad_j j
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3 : (∑ _j : Fin K, ((1 / 100 : ℝ) / (K : ℝ)) * (Nat.factorial m : ℝ)) =
        (1 / 100 : ℝ) * (Nat.factorial m : ℝ) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp
    linarith
  have h100 : 100 * #BadPerms ≤ Nat.factorial m := by
    have h100R : (100 * #BadPerms : ℝ) ≤ (Nat.factorial m : ℝ) := by linarith
    exact_mod_cast h100R
  have hpart : #GoodPerms + #BadPerms = Nat.factorial m := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (p := fun π ↦ IsAcceptableHead p n δ K (seq π))
    simpa [GoodPerms, BadPerms, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
  have h2Good : Nat.factorial m ≤ 2 * #GoodPerms := by omega
  have hGood_ne : GoodPerms.Nonempty := by
    have hfact_pos : 0 < Nat.factorial m := Nat.factorial_pos m
    exact Finset.card_pos.mp (by omega)
  exact ⟨h100, h2Good, hGood_ne⟩

/-- **Acceptability cardinality bound for the terminal block `D_last`**: under the greedy
target-intersection hypotheses on `p` and `n`, at least a `0.99` fraction (and in particular at
least half, and at least one) of permutations of `D_last` induce an acceptable tail ordering
`IsAcceptableTail p n δ K`. -/
theorem card_acceptableTail_ge {G : Type*} [AddCommGroup G] [DecidableEq G] {m q K : ℕ}
    (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D₀ D_last : Finset G} (hD_last : AddDissociated (D_last : Set G)) (e_last : Fin m ≃ D_last)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D_last).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D_last).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ))
    (hD₀ : #D₀ = m) :
    100 * #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        ¬ IsAcceptableTail p n δ K (fun i : Fin q ↦ (e_last (π ⟨i.1, by omega⟩)).1))) ≤
      Nat.factorial m ∧
    Nat.factorial m ≤ 2 * #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableTail p n δ K (fun i : Fin q ↦ (e_last (π ⟨i.1, by omega⟩)).1))) ∧
    Finset.Nonempty (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableTail p n δ K (fun i : Fin q ↦ (e_last (π ⟨i.1, by omega⟩)).1))) :=
  card_acceptableHead_ge hq hK_pos hKm hK_sqrt hD_last e_last n p δ hn hp hD₀

/-- **Fourth-quarter terminal block acceptability bound**: under the greedy target-intersection
hypotheses on `p` and `n`, at least a `0.99` fraction (and in particular at least half, and at
least one) of permutations `π` of `D_last` induce an acceptable reversed fourth-quarter ordering
`IsAcceptableTail p n δ K ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev)`. -/
theorem card_acceptableTail_fourthQuarter_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q K : ℕ} (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D₀ D_last : Finset G} (hD_last : AddDissociated (D_last : Set G)) (e_last : Fin m ≃ D_last)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D_last).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D_last).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ))
    (hD₀ : #D₀ = m) :
    100 * #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        ¬ IsAcceptableTail p n δ K
          ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))) ≤
      Nat.factorial m ∧
    Nat.factorial m ≤ 2 * #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableTail p n δ K
          ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))) ∧
    Finset.Nonempty (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableTail p n δ K
          ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))) := by
  have hbase := card_acceptableTail_ge hq hK_pos hKm hK_sqrt hD_last e_last p n δ hp hn hD₀
  have hrev_eq : ∀ π : Equiv.Perm (Fin m),
      ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev) =
        fun i : Fin q ↦ (e_last ((Fin.revPerm.trans π) ⟨i.1, by omega⟩)).1 := by
    intro π
    ext i
    simp only [Function.comp_apply, Equiv.coe_trans, Fin.revPerm_apply]
    refine congrArg (fun x ↦ (e_last (π x)).1) (Fin.ext ?_)
    simp [Fin.val_rev]
    omega
  have hbad_eq :
      #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          ¬ IsAcceptableTail p n δ K
            ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))) =
        #(Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
          ¬ IsAcceptableTail p n δ K (fun i : Fin q ↦ (e_last (σ ⟨i.1, by omega⟩)).1))) := by
    refine Finset.card_bij (fun π _ ↦ Fin.revPerm.trans π) (fun π hπ ↦ ?_)
      (fun π₁ _ π₂ _ h ↦ ?_) (fun σ hσ ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [hrev_eq π] using (Finset.mem_filter.mp hπ).2
    · refine Equiv.ext fun i ↦ ?_
      simpa using DFunLike.congr_fun h i.rev
    · refine ⟨Fin.revPerm.trans σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hrev_eq]
        have hinv : Fin.revPerm.trans (Fin.revPerm.trans σ) = σ := by
          ext i
          simp
        rw [hinv]
        exact (Finset.mem_filter.mp hσ).2
      · ext i
        simp
  have hgood_eq :
      #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
          IsAcceptableTail p n δ K
            ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))) =
        #(Finset.univ.filter (fun σ : Equiv.Perm (Fin m) ↦
          IsAcceptableTail p n δ K (fun i : Fin q ↦ (e_last (σ ⟨i.1, by omega⟩)).1))) := by
    refine Finset.card_bij (fun π _ ↦ Fin.revPerm.trans π) (fun π hπ ↦ ?_)
      (fun π₁ _ π₂ _ h ↦ ?_) (fun σ hσ ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [hrev_eq π] using (Finset.mem_filter.mp hπ).2
    · refine Equiv.ext fun i ↦ ?_
      simpa using DFunLike.congr_fun h i.rev
    · refine ⟨Fin.revPerm.trans σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hrev_eq]
        have hinv : Fin.revPerm.trans (Fin.revPerm.trans σ) = σ := by
          ext i
          simp
        rw [hinv]
        exact (Finset.mem_filter.mp hσ).2
      · ext i
        simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hbad_eq]
    exact hbase.1
  · rw [hgood_eq]
    exact hbase.2.1
  · rw [← Finset.card_pos, hgood_eq, Finset.card_pos]
    exact hbase.2.2

/-- **Joint `s = 1` head-and-tail acceptability bound**: when `D₀ = D_last` (`s = 1`), at least a
`49 / 50` (`0.98`) fraction (and in particular at least half, and at least one) of permutations
`π` of `D₀` simultaneously make the first quarter acceptable as head and the reversed fourth
quarter acceptable as tail. -/
theorem card_acceptableHead_and_tail_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q K : ℕ} (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D₀ : Finset G} (hD₀ : AddDissociated (D₀ : Set G)) (e₀ : Fin m ≃ D₀)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ)) :
    50 * #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        ¬ (IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1) ∧
          IsAcceptableTail p n δ K
            ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev)))) ≤
      Nat.factorial m ∧
    Nat.factorial m ≤ 2 * #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1) ∧
          IsAcceptableTail p n δ K
            ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))) ∧
    Finset.Nonempty (Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
        IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1) ∧
          IsAcceptableTail p n δ K
            ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))) := by
  have hD₀_card : #D₀ = m := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e₀, Fintype.card_fin]
  have hHead := card_acceptableHead_ge hq hK_pos hKm hK_sqrt hD₀ e₀ p n δ hp hn hD₀_card
  have hTail := card_acceptableTail_fourthQuarter_ge hq hK_pos hKm hK_sqrt hD₀ e₀ p n δ
    hp hn hD₀_card
  let BadHead := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
    ¬ IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1))
  let BadTail := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
    ¬ IsAcceptableTail p n δ K
      ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))
  let BadBoth := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
    ¬ (IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1) ∧
      IsAcceptableTail p n δ K
        ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev)))
  let GoodBoth := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦
    IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1) ∧
      IsAcceptableTail p n δ K
        ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))
  have hsub : BadBoth ⊆ BadHead ∪ BadTail := by
    intro π hπ
    have hnot := (Finset.mem_filter.mp hπ).2
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ π, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ π, h2⟩)
  have hcard_le : #BadBoth ≤ #BadHead + #BadTail :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h50 : 50 * #BadBoth ≤ Nat.factorial m := by
    have h1 := hHead.1
    have h2 := hTail.1
    change 100 * #BadHead ≤ Nat.factorial m at h1
    change 100 * #BadTail ≤ Nat.factorial m at h2
    omega
  have hpart : #GoodBoth + #BadBoth = Nat.factorial m := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
      (p := fun π ↦
        IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1) ∧
          IsAcceptableTail p n δ K
            ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
    exact h
  have h2Good : Nat.factorial m ≤ 2 * #GoodBoth := by omega
  have hGood_ne : GoodBoth.Nonempty := by
    have hfact_pos : 0 < Nat.factorial m := Nat.factorial_pos m
    exact Finset.card_pos.mp (by omega)
  exact ⟨h50, h2Good, hGood_ne⟩

private lemma uniformOn_perm_ge_of_compl_mul {m : ℕ}
    (P : Equiv.Perm (Fin m) → Prop) [DecidablePred P] (C : ℕ) (hC : 0 < C)
    (hcompl : C * #(Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ¬ P π)) ≤ Nat.factorial m) :
    (1 : ℝ) - (1 : ℝ) / (C : ℝ) ≤
      (@ProbabilityTheory.uniformOn (Equiv.Perm (Fin m)) ⊤
        (Set.univ : Set (Equiv.Perm (Fin m))) {π | P π}).toReal := by
  let _ : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤
  rw [TauCeti.Probability.uniformOn_toReal]
  let Good := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ P π)
  let Bad := Finset.univ.filter (fun π : Equiv.Perm (Fin m) ↦ ¬ P π)
  have hpart : #Good + #Bad = Nat.factorial m := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Equiv.Perm (Fin m)))) (p := P)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h
    exact h
  have hnum : Nat.card {x : Equiv.Perm (Fin m) // x ∈ (Set.univ : Set (Equiv.Perm (Fin m))) ∩
      {π | P π}} = #Good := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card ?_
    ext π
    simp [Good]
  have hden : Nat.card {x : Equiv.Perm (Fin m) // x ∈ (Set.univ : Set (Equiv.Perm (Fin m)))} =
      Nat.factorial m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Fintype.card_perm, Fintype.card_fin]
  rw [hnum, hden]
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h1 : (#Bad : ℝ) * (C : ℝ) ≤ (Nat.factorial m : ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using hcompl)
  have hbad_div : (#Bad : ℝ) / (Nat.factorial m : ℝ) ≤ 1 / (C : ℝ) := by
    rw [div_le_div_iff₀ hfact_pos hC_pos]
    linarith
  have hsum_real : (#Good : ℝ) + (#Bad : ℝ) = (Nat.factorial m : ℝ) := by exact_mod_cast hpart
  have hgood_div : (#Good : ℝ) / (Nat.factorial m : ℝ) =
      1 - (#Bad : ℝ) / (Nat.factorial m : ℝ) := by
    field_simp
    linarith
  linarith

/-- **Uniform probability bound for head acceptability**: under the hypotheses of
`card_acceptableHead_ge`, the uniform probability that a permutation `π` of `D₀` induces an
acceptable head ordering is at least `99 / 100`. -/
theorem acceptableHead_uniformOn_ge {G : Type*} [AddCommGroup G] [DecidableEq G] {m q K : ℕ}
    (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D₀ D_last : Finset G} (hD₀ : AddDissociated (D₀ : Set G)) (e₀ : Fin m ≃ D₀)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D_last).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D_last).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ))
    (hD_last : #D_last = m) :
    (99 / 100 : ℝ) ≤ (@ProbabilityTheory.uniformOn (Equiv.Perm (Fin m)) ⊤
      (Set.univ : Set (Equiv.Perm (Fin m)))
      {π : Equiv.Perm (Fin m) |
        IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1)}).toReal := by
  have h := uniformOn_perm_ge_of_compl_mul
    (fun π : Equiv.Perm (Fin m) ↦
      IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1))
    100 (by decide) (card_acceptableHead_ge hq hK_pos hKm hK_sqrt hD₀ e₀ p n δ hp hn hD_last).1
  exact le_trans (by norm_num) h

/-- **Uniform probability bound for tail acceptability (first quarter)**: under the hypotheses of
`card_acceptableTail_ge`, the uniform probability that a permutation `π` of `D_last` induces an
acceptable tail ordering on `[0, q)` is at least `99 / 100`. -/
theorem acceptableTail_uniformOn_ge {G : Type*} [AddCommGroup G] [DecidableEq G] {m q K : ℕ}
    (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D₀ D_last : Finset G} (hD_last : AddDissociated (D_last : Set G)) (e_last : Fin m ≃ D_last)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D_last).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D_last).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ))
    (hD₀ : #D₀ = m) :
    (99 / 100 : ℝ) ≤ (@ProbabilityTheory.uniformOn (Equiv.Perm (Fin m)) ⊤
      (Set.univ : Set (Equiv.Perm (Fin m)))
      {π : Equiv.Perm (Fin m) |
        IsAcceptableTail p n δ K (fun i : Fin q ↦ (e_last (π ⟨i.1, by omega⟩)).1)}).toReal := by
  have h := uniformOn_perm_ge_of_compl_mul
    (fun π : Equiv.Perm (Fin m) ↦
      IsAcceptableTail p n δ K (fun i : Fin q ↦ (e_last (π ⟨i.1, by omega⟩)).1))
    100 (by decide) (card_acceptableTail_ge hq hK_pos hKm hK_sqrt hD_last e_last p n δ hp hn hD₀).1
  exact le_trans (by norm_num) h

/-- **Uniform probability bound for reversed fourth-quarter tail acceptability**: under the
hypotheses of `card_acceptableTail_fourthQuarter_ge`, the uniform probability that a permutation
`π` of `D_last` makes its reversed fourth quarter an acceptable tail ordering is at least
`99 / 100`. -/
theorem acceptableTail_fourthQuarter_uniformOn_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q K : ℕ}
    (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D₀ D_last : Finset G} (hD_last : AddDissociated (D_last : Set G)) (e_last : Fin m ≃ D_last)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D_last).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D_last).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ))
    (hD₀ : #D₀ = m) :
    (99 / 100 : ℝ) ≤ (@ProbabilityTheory.uniformOn (Equiv.Perm (Fin m)) ⊤
      (Set.univ : Set (Equiv.Perm (Fin m)))
      {π : Equiv.Perm (Fin m) |
        IsAcceptableTail p n δ K
          ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev)}).toReal := by
  have h := uniformOn_perm_ge_of_compl_mul
    (fun π : Equiv.Perm (Fin m) ↦
      IsAcceptableTail p n δ K
        ((fun r : Fin q ↦ (e_last (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))
    100 (by decide)
    (card_acceptableTail_fourthQuarter_ge hq hK_pos hKm hK_sqrt hD_last e_last p n δ
      hp hn hD₀).1
  exact le_trans (by norm_num) h

/-- **Uniform probability bound for joint `s = 1` head-and-tail acceptability**: when `D₀ = D_last`,
the uniform probability that a permutation `π` of `D₀` simultaneously makes `[0, q)` an acceptable
head ordering and the reversed `[3 * q, 4 * q)` slice an acceptable tail ordering is at least
`49 / 50`. -/
theorem acceptableHead_and_tail_uniformOn_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m q K : ℕ}
    (hq : m = 4 * q) (hK_pos : 1 ≤ K) (hKm : 4 * K ≤ m)
    (hK_sqrt : (K : ℝ) ≤ (1 / 2000 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))
    {D₀ : Finset G} (hD₀ : AddDissociated (D₀ : Set G)) (e₀ : Fin m ≃ D₀)
    {m_p m_n : ℕ} (p : Fin m_p → G) (n : Fin m_n → G) (δ : G)
    (hp : let Y_p : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums p ∩ Y_p j) : ℝ) ≤
          (#(Y_p j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_p i) : ℝ))
    (hn : let Y_n : Fin K → Finset G := fun j ↦
        (subsetSumsEq (j.1 + 1) D₀).image (-·) ∪
          (subsetSumsEq (j.1 + 1) D₀).image (fun z ↦ -δ + z)
      ∀ (j : Fin K) (L : ℕ), 0 < L →
        (#(initialSegmentSums n ∩ Y_n j) : ℝ) ≤
          (#(Y_n j) : ℝ) / (L : ℝ) + (L : ℝ) + 5 + 4 * (j.1 : ℝ) +
            4 * ∑ i ∈ Finset.univ.filter (· < j), (#(Y_n i) : ℝ)) :
    (49 / 50 : ℝ) ≤ (@ProbabilityTheory.uniformOn (Equiv.Perm (Fin m)) ⊤
      (Set.univ : Set (Equiv.Perm (Fin m)))
      {π : Equiv.Perm (Fin m) |
        IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1) ∧
          IsAcceptableTail p n δ K
            ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev)}).toReal := by
  have h := uniformOn_perm_ge_of_compl_mul
    (fun π : Equiv.Perm (Fin m) ↦
      IsAcceptableHead p n δ K (fun i : Fin q ↦ (e₀ (π ⟨i.1, by omega⟩)).1) ∧
        IsAcceptableTail p n δ K
          ((fun r : Fin q ↦ (e₀ (π ⟨3 * q + r.1, by omega⟩)).1) ∘ Fin.rev))
    50 (by decide) (card_acceptableHead_and_tail_ge hq hK_pos hKm hK_sqrt hD₀ e₀ p n δ hp hn).1
  exact le_trans (by norm_num) h

end Papers.arxiv_2602_19989

