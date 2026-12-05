module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "On the Number of
   Distinct Topological Bases of a Finite Set of Size $N$", arXiv:2609.14102,
   https://arxiv.org/abs/2609.14102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14102.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Prod

/-!
# Combinatorial Complexity, Bounds, and Asymptotics for Finite Topological Bases

Formalizes the discrete-fiber calculation, the Sharp–Stephen upper bound for non-discrete
topologies, the specialization-preorder topology bound, the doubly exponential sandwich, the
explicit relative-error bound, the dominance bound for `N ≥ 10`, and the asymptotic equivalence
`#(N) ~ 2 ^ (2 ^ N - N)` from Section 5 of Lars Warren Ericson, *On the Number of Distinct
Topological Bases of a Finite Set of Size $N$* (`arXiv:2609.14102`), verified under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2609_14102.opensOf_bot`, `Papers.arxiv_2609_14102.ncard_opensOf_bot`,
  `Papers.arxiv_2609_14102.minimalOpen_bot`, `Papers.arxiv_2609_14102.minimalBasis_bot`,
  `Papers.arxiv_2609_14102.ncard_minimalBasis_bot`, `Papers.arxiv_2609_14102.card_fiber_bot`,
  `Papers.arxiv_2609_14102.discrete_fiber_le_card_valid_bases`: exact count `2 ^ (2 ^ N - N)`
  of valid bases generating the discrete topology and the resulting lower bound.
- `Papers.arxiv_2609_14102.stephen_bound` and
  `Papers.arxiv_2609_14102.stephen_bound_real`: Sharp–Stephen upper bound
  `|opensOf t| ≤ (3 / 4) * 2 ^ N` for every non-discrete topology `t ≠ ⊥` on `N ≥ 2` points.
- `Papers.arxiv_2609_14102.card_topologicalSpace_le`: preorder upper bound
  `|TopologicalSpace α| ≤ 2 ^ (N * (N - 1))`.
- `Papers.arxiv_2609_14102.sum_nonDiscrete_fibers_le`: total contribution of all non-discrete
  fibers bounded by `2 ^ (N * (N - 1) + 3 * 2 ^ (N - 2))`.
- `Papers.arxiv_2609_14102.card_valid_bases_bounds`,
  `Papers.arxiv_2609_14102.card_valid_bases_bounds_real`,
  `Papers.arxiv_2609_14102.card_valid_bases_relError_le`,
  `Papers.arxiv_2609_14102.tendsto_relError_bound_zero`,
  `Papers.arxiv_2609_14102.card_valid_bases_dominated`: sandwich inequalities, explicit
  relative-error bound `2 ^ (N^2 - 2 ^ (N - 2)) → 0`, and `2 * 2 ^ (2 ^ N - N)` dominance for
  `N ≥ 10`.
- `Papers.arxiv_2609_14102.card_valid_bases_asymptotic` and
  `Papers.arxiv_2609_14102.card_valid_bases_asymptotic_family`: asymptotic equivalence
  `#(N) ~ 2 ^ (2 ^ N - N)` as `N → ∞`.

## Source correspondence

-  /
  (Section 5.1): preorder correspondence imported from `Papers.arxiv_2609_14102.Basic` and used
  for `card_topologicalSpace_le`.
-  (Section 5.2):
  - Item 1 (Discrete Fiber): `opensOf_bot`, `ncard_opensOf_bot`, `minimalOpen_bot`,
    `minimalBasis_bot`, `ncard_minimalBasis_bot`, `card_fiber_bot`,
    `discrete_fiber_le_card_valid_bases`.
  - Item 2 (Upper Bound on Non-Discrete Fibers): `stephen_bound`, `stephen_bound_real`,
    `card_topologicalSpace_le`, `sum_nonDiscrete_fibers_le`.
  - Item 3 (Asymptotic Behavior): `card_valid_bases_bounds`, `card_valid_bases_bounds_real`,
    `card_valid_bases_relError_le`, `tendsto_relError_bound_zero`, `card_valid_bases_dominated`,
    `card_valid_bases_asymptotic`, `card_valid_bases_asymptotic_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_14102

open Set TopologicalSpace Filter Asymptotics Topology
open scoped BigOperators Papers.arxiv_2609_14102

section DiscreteFiber

variable {α : Type*}

/-- The discrete topology `(⊥ : TopologicalSpace α)` has every subset of `α` open. -/
theorem opensOf_bot : opensOf (⊥ : TopologicalSpace α) = univ := by
  ext U
  simp only [mem_opensOf_iff, mem_univ, iff_true]
  let _ := (⊥ : TopologicalSpace α)
  have _ : DiscreteTopology α := discreteTopology_bot α
  exact isOpen_discrete U

/-- On a finite type of size `N`, the discrete topology has `2 ^ N` open sets. -/
theorem ncard_opensOf_bot [Fintype α] :
    (opensOf (⊥ : TopologicalSpace α)).ncard = 2 ^ Fintype.card α := by
  rw [opensOf_bot, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set]

/-- In the discrete topology, the minimal open neighborhood of any point `x` is `{x}`. -/
theorem minimalOpen_bot (x : α) : minimalOpen (⊥ : TopologicalSpace α) x = {x} := by
  apply Subset.antisymm
  · refine minimalOpen_subset_of_isOpen ⊥ ?_ (mem_singleton x)
    let _ := (⊥ : TopologicalSpace α)
    have _ : DiscreteTopology α := discreteTopology_bot α
    exact isOpen_discrete {x}
  · exact singleton_subset_iff.mpr (mem_minimalOpen_self ⊥ x)

/-- The canonical minimal basis of the discrete topology is the set of all singletons. -/
theorem minimalBasis_bot :
    minimalBasis (⊥ : TopologicalSpace α) = range (singleton : α → Set α) := by
  ext U
  simp only [mem_minimalBasis_iff, mem_range, minimalOpen_bot]

/-- On a finite type of size `N`, the minimal basis of the discrete topology has size `N`. -/
theorem ncard_minimalBasis_bot [Fintype α] :
    (minimalBasis (⊥ : TopologicalSpace α)).ncard = Fintype.card α := by
  rw [minimalBasis_bot, ncard_range_of_injective singleton_injective, Nat.card_eq_fintype_card]

/-- The discrete fiber over `(⊥ : TopologicalSpace α)` has cardinality `2 ^ (2 ^ N - N)`. -/
theorem card_fiber_bot [Fintype α] :
    Fintype.card (Fiber (⊥ : TopologicalSpace α)) =
      2 ^ (2 ^ Fintype.card α - Fintype.card α) := by
  rw [card_fiber, ncard_opensOf_bot, ncard_minimalBasis_bot]

/-- The total number of valid bases is at least the discrete fiber cardinality `2 ^ (2 ^ N - N)`.
-/
theorem discrete_fiber_le_card_valid_bases [Fintype α] :
    2 ^ (2 ^ Fintype.card α - Fintype.card α) ≤ Fintype.card (ValidBasis α) := by
  rw [card_valid_bases_sum_fiber, ← card_fiber_bot]
  exact Finset.single_le_sum (f := fun τ : TopologicalSpace α => Fintype.card (Fiber τ))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⊥ : TopologicalSpace α))

end DiscreteFiber

section Bounds

variable {α : Type*}

private theorem exists_not_isOpen_singleton_of_ne_bot {t : TopologicalSpace α}
    (ht : t ≠ ⊥) : ∃ x₀ : α, ¬ t.IsOpen {x₀} := by
  by_contra h_all
  push Not at h_all
  apply ht
  apply opensOf_injective
  rw [opensOf_bot]
  ext U
  simp only [mem_opensOf_iff, mem_univ, iff_true]
  have hU : U = ⋃ x ∈ U, ({x} : Set α) := by
    ext z
    simp
  rw [hU]
  let _ := t
  exact isOpen_biUnion fun x _ => h_all x

private theorem exists_distinct_mem_minimalOpen_of_ne_bot [Finite α] {t : TopologicalSpace α}
    (ht : t ≠ ⊥) : ∃ x₀ y : α, y ≠ x₀ ∧ y ∈ minimalOpen t x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_not_isOpen_singleton_of_ne_bot ht
  have hne : minimalOpen t x₀ ≠ {x₀} := by
    intro heq
    exact hx₀ (heq ▸ isOpen_minimalOpen t x₀)
  by_contra h_none
  push Not at h_none
  apply hne
  apply Subset.antisymm
  · intro z hz
    by_contra hzx
    exact h_none x₀ z hzx hz
  · exact singleton_subset_iff.mpr (mem_minimalOpen_self t x₀)

/-- Sharp–Stephen upper bound: every non-discrete topology on a finite set of size `N ≥ 2` has at
most `3 * 2 ^ (N - 2)` open sets. -/
theorem stephen_bound [Fintype α] (hN : 2 ≤ Fintype.card α) {t : TopologicalSpace α}
    (ht : t ≠ ⊥) : (opensOf t).ncard ≤ 3 * 2 ^ (Fintype.card α - 2) := by
  classical
  obtain ⟨x₀, y, hyx, hy_min⟩ := exists_distinct_mem_minimalOpen_of_ne_bot ht
  have h_imp : ∀ {U : Set α}, t.IsOpen U → x₀ ∈ U → y ∈ U := fun hU hxU =>
    minimalOpen_subset_of_isOpen t hU hxU hy_min
  let openFinset : Finset (Finset α) :=
    Finset.univ.filter fun s : Finset α => t.IsOpen (s : Set α)
  have h_bij : Set.BijOn (fun s : Finset α => (s : Set α))
      (openFinset : Set (Finset α)) (opensOf t) := by
    refine ⟨?_, Finset.coe_injective.injOn, ?_⟩
    · intro s hs
      simp only [Finset.mem_coe, openFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simpa [mem_opensOf_iff] using hs
    · intro U hU
      rw [mem_opensOf_iff] at hU
      let s : Finset α := Finset.univ.filter fun z => z ∈ U
      have hs_coe : (s : Set α) = U := by
        ext z
        simp [s]
      refine ⟨s, ?_, hs_coe⟩
      simp only [Finset.mem_coe, openFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hs_coe]
  have h_ncard : (opensOf t).ncard = openFinset.card := by
    rw [← h_bij.ncard_eq, Set.ncard_coe_finset]
  let bad : Finset (Finset α) :=
    Finset.univ.filter fun s : Finset α => x₀ ∈ s ∧ y ∉ s
  have h_disj : openFinset ⊆ Finset.univ \ bad := by
    intro s hs
    simp only [Finset.mem_sdiff, Finset.mem_univ, bad, Finset.mem_filter, true_and, not_and,
      not_not]
    intro hx₀
    simp only [openFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.mem_coe.mp (h_imp hs (Finset.mem_coe.mpr hx₀))
  let rest : Finset α := (Finset.univ.erase x₀).erase y
  have h_bad_sub : rest.powerset.card ≤ bad.card := by
    refine Finset.card_le_card_of_injOn (insert x₀) ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_powerset] at hA
      have hyA : y ∉ A := fun hy => (Finset.mem_erase.mp (hA hy)).1 rfl
      simp only [Finset.mem_coe, bad, Finset.mem_filter, Finset.mem_univ, Finset.mem_insert,
        true_or, hyx, false_or, hyA, not_false_eq_true, and_self]
    · intro A₁ hA₁ A₂ hA₂ heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hA₁ hA₂
      have hx₁ : x₀ ∉ A₁ :=
        fun hx => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hA₁ hx))).1 rfl
      have hx₂ : x₀ ∉ A₂ :=
        fun hx => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hA₂ hx))).1 rfl
      have heq' := congrArg (fun s => Finset.erase s x₀) heq
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using heq'
  have h_rest_card : rest.card = Fintype.card α - 2 := by
    have hy_mem : y ∈ Finset.univ.erase x₀ := Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
    rw [Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem (Finset.mem_univ x₀),
      Finset.card_univ, Nat.sub_sub]
  have h_bad_lb : 2 ^ (Fintype.card α - 2) ≤ bad.card := by
    rwa [Finset.card_powerset, h_rest_card] at h_bad_sub
  have h_open_le : openFinset.card ≤ 2 ^ Fintype.card α - 2 ^ (Fintype.card α - 2) := by
    calc openFinset.card
        ≤ (Finset.univ \ bad).card := Finset.card_le_card h_disj
      _ = (Finset.univ : Finset (Finset α)).card - bad.card := by
          rw [Finset.card_sdiff, Finset.inter_univ]
      _ = 2 ^ Fintype.card α - bad.card := by
          rw [Finset.card_univ, Fintype.card_finset]
      _ ≤ 2 ^ Fintype.card α - 2 ^ (Fintype.card α - 2) :=
          Nat.sub_le_sub_left h_bad_lb _
  have h_pow_split : 2 ^ Fintype.card α = 4 * 2 ^ (Fintype.card α - 2) := by
    nth_rw 1 [← Nat.sub_add_cancel hN]
    rw [pow_add]
    ring
  have h_pow_id : 2 ^ Fintype.card α - 2 ^ (Fintype.card α - 2) =
      3 * 2 ^ (Fintype.card α - 2) := by
    omega
  rw [h_ncard]
  exact h_open_le.trans_eq h_pow_id

/-- Real-valued Sharp–Stephen upper bound: every non-discrete topology on `N ≥ 2` points has at
most `(3 / 4) * 2 ^ N` open sets. -/
theorem stephen_bound_real [Fintype α] (hN : 2 ≤ Fintype.card α) {t : TopologicalSpace α}
    (ht : t ≠ ⊥) : ((opensOf t).ncard : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ Fintype.card α := by
  have hnat : ((opensOf t).ncard : ℝ) ≤ (3 : ℝ) * (2 : ℝ) ^ (Fintype.card α - 2) := by
    exact_mod_cast stephen_bound hN ht
  have hpow : (2 : ℝ) ^ Fintype.card α = (4 : ℝ) * (2 : ℝ) ^ (Fintype.card α - 2) := by
    nth_rw 1 [← Nat.sub_add_cancel hN]
    rw [pow_add]
    ring
  linarith

/-- On a finite type of size `N`, the number of topologies is at most `2 ^ (N * (N - 1))`, via
off-diagonal entries of the specialization preorder. -/
theorem card_topologicalSpace_le [Fintype α] :
    Fintype.card (TopologicalSpace α) ≤ 2 ^ (Fintype.card α * (Fintype.card α - 1)) := by
  classical
  let f : TopologicalSpace α → Set { p : α × α // p.1 ≠ p.2 } :=
    fun t => { p | @Specializes α t p.1.2 p.1.1 }
  have hf : Function.Injective f := by
    intro t₁ t₂ heq
    apply topologicalSpaceEquivPreorder.injective
    refine preorder_ext fun x y => ?_
    by_cases hxy : x = y
    · subst hxy
      exact iff_of_true ((topologicalSpaceEquivPreorder t₁).le_refl x)
        ((topologicalSpaceEquivPreorder t₂).le_refl x)
    · let q : { p : α × α // p.1 ≠ p.2 } := ⟨(x, y), hxy⟩
      have hmem : q ∈ f t₁ ↔ q ∈ f t₂ := by rw [heq]
      rw [topologicalSpaceEquivPreorder_le_iff t₁ x y,
        topologicalSpaceEquivPreorder_le_iff t₂ x y]
      simpa only [f, mem_ofPred_eq] using hmem
  have hcard_le :
      Fintype.card (TopologicalSpace α) ≤ 2 ^ Fintype.card { p : α × α // p.1 ≠ p.2 } := by
    simpa only [Fintype.card_set] using Fintype.card_le_of_injective f hf
  have heq_off : { p : α × α // p.1 ≠ p.2 } ≃ (Finset.univ : Finset α).offDiag :=
    { toFun := fun p => ⟨p.1, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, p.2⟩⟩
      invFun := fun p => ⟨p.1, (Finset.mem_offDiag.mp p.2).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_off :
      Fintype.card { p : α × α // p.1 ≠ p.2 } = Fintype.card α * (Fintype.card α - 1) := by
    rw [Fintype.card_congr heq_off, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ,
      Nat.mul_sub_left_distrib, Nat.mul_one]
  rwa [hcard_off] at hcard_le

/-- The sum of all non-discrete basis fibers on `N ≥ 2` points is bounded by
`2 ^ (N * (N - 1) + 3 * 2 ^ (N - 2))`. -/
theorem sum_nonDiscrete_fibers_le [Fintype α] (hN : 2 ≤ Fintype.card α) :
    (∑ τ ∈ Finset.univ.erase (⊥ : TopologicalSpace α), Fintype.card (Fiber τ)) ≤
      2 ^ (Fintype.card α * (Fintype.card α - 1) + 3 * 2 ^ (Fintype.card α - 2)) := by
  have h_term : ∀ τ ∈ Finset.univ.erase (⊥ : TopologicalSpace α),
      Fintype.card (Fiber τ) ≤ 2 ^ (3 * 2 ^ (Fintype.card α - 2)) := by
    intro τ hτ
    rw [card_fiber]
    exact Nat.pow_le_pow_right (by omega)
      ((Nat.sub_le _ _).trans (stephen_bound hN (Finset.ne_of_mem_erase hτ)))
  have h_sum :
      (∑ τ ∈ Finset.univ.erase (⊥ : TopologicalSpace α), Fintype.card (Fiber τ)) ≤
        (Finset.univ.erase (⊥ : TopologicalSpace α)).card *
          2 ^ (3 * 2 ^ (Fintype.card α - 2)) := by
    calc (∑ τ ∈ Finset.univ.erase (⊥ : TopologicalSpace α), Fintype.card (Fiber τ))
        ≤ ∑ _ ∈ Finset.univ.erase (⊥ : TopologicalSpace α),
            2 ^ (3 * 2 ^ (Fintype.card α - 2)) := Finset.sum_le_sum h_term
      _ = (Finset.univ.erase (⊥ : TopologicalSpace α)).card *
            2 ^ (3 * 2 ^ (Fintype.card α - 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have h_cnt :
      (Finset.univ.erase (⊥ : TopologicalSpace α)).card ≤
        2 ^ (Fintype.card α * (Fintype.card α - 1)) := by
    exact (Finset.card_erase_le.trans (by simpa only [Finset.card_univ] using le_rfl)).trans
      card_topologicalSpace_le
  calc (∑ τ ∈ Finset.univ.erase (⊥ : TopologicalSpace α), Fintype.card (Fiber τ))
      ≤ (Finset.univ.erase (⊥ : TopologicalSpace α)).card *
          2 ^ (3 * 2 ^ (Fintype.card α - 2)) := h_sum
    _ ≤ 2 ^ (Fintype.card α * (Fintype.card α - 1)) *
          2 ^ (3 * 2 ^ (Fintype.card α - 2)) := Nat.mul_le_mul_right _ h_cnt
    _ = 2 ^ (Fintype.card α * (Fintype.card α - 1) + 3 * 2 ^ (Fintype.card α - 2)) := by
        rw [← pow_add]

end Bounds

section Asymptotics

variable {α : Type*}

private theorem nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_le_two_pow n
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    omega

private theorem sq_le_two_pow_sub_two {n : ℕ} (hn : 10 ≤ n) : n ^ 2 ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    have hpow : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
      have hk_sub : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [hk_sub, pow_succ]
      ring
    rw [hpow]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private theorem sq_add_self_le_two_pow_sub_two {n : ℕ} (hn : 11 ≤ n) :
    n ^ 2 + n ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) ^ 2 + (k + 1) ≤ 2 * (k ^ 2 + k) := by nlinarith
    have hpow : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
      have hk_sub : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [hk_sub, pow_succ]
      ring
    rw [hpow]
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

/-- Discrete-dominance sandwich for `N ≥ 2`: the number of valid bases is bounded below by the
discrete fiber `2 ^ (2 ^ N - N)` and above by
`2 ^ (2 ^ N - N) + 2 ^ (N * (N - 1) + 3 * 2 ^ (N - 2))`. -/
theorem card_valid_bases_bounds [Fintype α] (hN : 2 ≤ Fintype.card α) :
    2 ^ (2 ^ Fintype.card α - Fintype.card α) ≤ Fintype.card (ValidBasis α) ∧
      Fintype.card (ValidBasis α) ≤
        2 ^ (2 ^ Fintype.card α - Fintype.card α) +
          2 ^ (Fintype.card α * (Fintype.card α - 1) + 3 * 2 ^ (Fintype.card α - 2)) := by
  refine ⟨discrete_fiber_le_card_valid_bases, ?_⟩
  rw [card_valid_bases_sum_fiber,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⊥ : TopologicalSpace α)), card_fiber_bot]
  exact Nat.add_le_add_left (sum_nonDiscrete_fibers_le hN) _

/-- Real-valued discrete-dominance sandwich with `(3 / 4) * 2 ^ N` in the error exponent. -/
theorem card_valid_bases_bounds_real [Fintype α] (hN : 2 ≤ Fintype.card α) :
    (2 : ℝ) ^ (2 ^ Fintype.card α - Fintype.card α) ≤ (Fintype.card (ValidBasis α) : ℝ) ∧
      (Fintype.card (ValidBasis α) : ℝ) ≤
        (2 : ℝ) ^ (2 ^ Fintype.card α - Fintype.card α) +
          (2 : ℝ) ^ ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) +
            (3 / 4 : ℝ) * (2 : ℝ) ^ Fintype.card α) := by
  have hnat := card_valid_bases_bounds (α := α) hN
  have hlow :
      (2 : ℝ) ^ (2 ^ Fintype.card α - Fintype.card α) ≤ (Fintype.card (ValidBasis α) : ℝ) := by
    exact_mod_cast hnat.1
  have hhigh_nat :
      (Fintype.card (ValidBasis α) : ℝ) ≤
        (2 : ℝ) ^ (2 ^ Fintype.card α - Fintype.card α) +
          (2 : ℝ) ^ (Fintype.card α * (Fintype.card α - 1) + 3 * 2 ^ (Fintype.card α - 2)) := by
    exact_mod_cast hnat.2
  have hexp :
      (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) +
          (3 / 4 : ℝ) * (2 : ℝ) ^ Fintype.card α =
        ((Fintype.card α * (Fintype.card α - 1) + 3 * 2 ^ (Fintype.card α - 2) : ℕ) : ℝ) := by
    have h1 : 1 ≤ Fintype.card α := by omega
    have hpow2 : (2 : ℝ) ^ Fintype.card α = (4 : ℝ) * (2 : ℝ) ^ (Fintype.card α - 2) := by
      nth_rw 1 [← Nat.sub_add_cancel hN]
      rw [pow_add]
      ring
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat, hpow2]
    ring
  refine ⟨hlow, hhigh_nat.trans_eq ?_⟩
  rw [hexp, Real.rpow_natCast]

/-- Explicit relative-error bound for `N ≥ 2`: the relative excess over the discrete fiber is at
most `2 ^ (N ^ 2 - 2 ^ (N - 2))`. -/
theorem card_valid_bases_relError_le [Fintype α] (hN : 2 ≤ Fintype.card α) :
    |(Fintype.card (ValidBasis α) : ℝ) / (2 : ℝ) ^ (2 ^ Fintype.card α - Fintype.card α) - 1| ≤
      (2 : ℝ) ^ ((Fintype.card α : ℤ) ^ 2 - (2 : ℤ) ^ (Fintype.card α - 2)) := by
  set N := Fintype.card α
  set D : ℝ := (2 : ℝ) ^ (2 ^ N - N)
  set E : ℝ := (2 : ℝ) ^ (N * (N - 1) + 3 * 2 ^ (N - 2))
  have hD_pos : 0 < D := by positivity
  have hnat := card_valid_bases_bounds (α := α) hN
  have hlow : D ≤ (Fintype.card (ValidBasis α) : ℝ) := by
    dsimp [D]
    exact_mod_cast hnat.1
  have hhigh : (Fintype.card (ValidBasis α) : ℝ) ≤ D + E := by
    dsimp [D, E]
    exact_mod_cast hnat.2
  have hratio_ge : 1 ≤ (Fintype.card (ValidBasis α) : ℝ) / D := by
    rw [one_le_div hD_pos]
    exact hlow
  have hratio_le : (Fintype.card (ValidBasis α) : ℝ) / D ≤ 1 + E / D := by
    have hdiv : (D + E) / D = 1 + E / D := by
      rw [add_div, div_self hD_pos.ne']
    exact (div_le_div_of_nonneg_right hhigh hD_pos.le).trans_eq hdiv
  have h_abs : |(Fintype.card (ValidBasis α) : ℝ) / D - 1| ≤ E / D := by
    rw [abs_of_nonneg (sub_nonneg.mpr hratio_ge)]
    linarith
  have hexp_eq :
      ((N * (N - 1) + 3 * 2 ^ (N - 2) : ℕ) : ℤ) - ((2 ^ N - N : ℕ) : ℤ) =
        (N : ℤ) ^ 2 - (2 : ℤ) ^ (N - 2) := by
    have h1 : 1 ≤ N := by omega
    have hle : N ≤ 2 ^ N := nat_le_two_pow N
    have hpow2 : (2 : ℤ) ^ N = 4 * (2 : ℤ) ^ (N - 2) := by
      nth_rw 1 [← Nat.sub_add_cancel hN]
      rw [pow_add]
      ring
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, hpow2]
    ring
  have hED : E / D = (2 : ℝ) ^ ((N : ℤ) ^ 2 - (2 : ℤ) ^ (N - 2)) := by
    dsimp [E, D]
    rw [← zpow_natCast (2 : ℝ) (N * (N - 1) + 3 * 2 ^ (N - 2)),
      ← zpow_natCast (2 : ℝ) (2 ^ N - N),
      ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), hexp_eq]
  exact h_abs.trans_eq hED

/-- Dominance bound: for `N ≥ 10`, the total number of valid bases is at most twice the discrete
fiber count `2 ^ (2 ^ N - N)`. -/
theorem card_valid_bases_dominated [Fintype α] (hN : 10 ≤ Fintype.card α) :
    Fintype.card (ValidBasis α) ≤ 2 * 2 ^ (2 ^ Fintype.card α - Fintype.card α) := by
  set N := Fintype.card α
  have h1 : 1 ≤ N := by omega
  have h2 : 2 ≤ N := by omega
  have hsq : N ^ 2 ≤ 2 ^ (N - 2) := sq_le_two_pow_sub_two hN
  have hpow2 : 2 ^ N = 4 * 2 ^ (N - 2) := by
    nth_rw 1 [← Nat.sub_add_cancel h2]
    rw [pow_add]
    ring
  have hexp_sum : N * (N - 1) + 3 * 2 ^ (N - 2) + N ≤ 2 ^ N := by
    have hmul : N * (N - 1) + N = N ^ 2 := by
      calc N * (N - 1) + N = N * (N - 1) + N * 1 := by ring
        _ = N * (N - 1 + 1) := by rw [← mul_add]
        _ = N * N := by rw [Nat.sub_add_cancel h1]
        _ = N ^ 2 := by ring
    omega
  have hexp_le : N * (N - 1) + 3 * 2 ^ (N - 2) ≤ 2 ^ N - N :=
    Nat.le_sub_of_add_le hexp_sum
  have hpow_le : 2 ^ (N * (N - 1) + 3 * 2 ^ (N - 2)) ≤ 2 ^ (2 ^ N - N) :=
    Nat.pow_le_pow_right (by omega) hexp_le
  have hupper := (card_valid_bases_bounds (α := α) h2).2
  calc Fintype.card (ValidBasis α)
      ≤ 2 ^ (2 ^ N - N) + 2 ^ (N * (N - 1) + 3 * 2 ^ (N - 2)) := hupper
    _ ≤ 2 ^ (2 ^ N - N) + 2 ^ (2 ^ N - N) := Nat.add_le_add_left hpow_le _
    _ = 2 * 2 ^ (2 ^ N - N) := (two_mul _).symm

/-- The relative-error upper bound `2 ^ (N ^ 2 - 2 ^ (N - 2))` converges to `0` as `N → ∞`. -/
theorem tendsto_relError_bound_zero :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ ((N : ℤ) ^ 2 - (2 : ℤ) ^ (N - 2))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))
  rw [eventually_atTop]
  refine ⟨11, fun N hN => ?_⟩
  have hnat_bound : N ^ 2 + N ≤ 2 ^ (N - 2) := sq_add_self_le_two_pow_sub_two hN
  have hint_bound : (N : ℤ) ^ 2 - (2 : ℤ) ^ (N - 2) ≤ -(N : ℤ) := by
    have hz : (N : ℤ) ^ 2 + (N : ℤ) ≤ (2 : ℤ) ^ (N - 2) := by exact_mod_cast hnat_bound
    omega
  calc (2 : ℝ) ^ ((N : ℤ) ^ 2 - (2 : ℤ) ^ (N - 2))
      ≤ (2 : ℝ) ^ (-(N : ℤ)) := zpow_le_zpow_right₀ (by norm_num) hint_bound
    _ = ((2 : ℝ) ^ (N : ℤ))⁻¹ := zpow_neg _ _
    _ = ((2 : ℝ) ^ N)⁻¹ := by rw [zpow_natCast]
    _ = (2 : ℝ)⁻¹ ^ N := (inv_pow _ _).symm
    _ = (1 / 2 : ℝ) ^ N := by rw [one_div]

/-- The number of valid topological bases on `Fin N` is asymptotically equivalent to the discrete
fiber count `2 ^ (2 ^ N - N)` as `N → ∞`. -/
theorem card_valid_bases_asymptotic :
    (fun N : ℕ => (Fintype.card (ValidBasis (Fin N)) : ℝ)) ~[atTop]
      (fun N : ℕ => (2 : ℝ) ^ (2 ^ N - N)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h_abs_tendsto :
      Tendsto
        (fun N : ℕ =>
          |(Fintype.card (ValidBasis (Fin N)) : ℝ) / (2 : ℝ) ^ (2 ^ N - N) - 1|)
        atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      tendsto_relError_bound_zero
    rw [eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    have hrel := card_valid_bases_relError_le (α := Fin N) (by simpa [Fintype.card_fin] using hN)
    simpa only [Fintype.card_fin] using hrel
  have h_sub :
      Tendsto
        (fun N : ℕ => (Fintype.card (ValidBasis (Fin N)) : ℝ) / (2 : ℝ) ^ (2 ^ N - N) - 1)
        atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h_abs_tendsto)
  have h_div :
      Tendsto
        (fun N : ℕ => (Fintype.card (ValidBasis (Fin N)) : ℝ) / (2 : ℝ) ^ (2 ^ N - N))
        atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using h_sub.add_const 1
  exact h_div

/-- Any family of finite types `α N` with `Fintype.card (α N) = N` has valid-basis count
asymptotically equivalent to `2 ^ (2 ^ N - N)` as `N → ∞`. -/
theorem card_valid_bases_asymptotic_family (α : ℕ → Type*) [∀ N, Fintype (α N)]
    (hcard : ∀ N, Fintype.card (α N) = N) :
    (fun N : ℕ => (Fintype.card (ValidBasis (α N)) : ℝ)) ~[atTop]
      (fun N : ℕ => (2 : ℝ) ^ (2 ^ N - N)) := by
  have heq :
      (fun N : ℕ => (Fintype.card (ValidBasis (α N)) : ℝ)) =
        (fun N : ℕ => (Fintype.card (ValidBasis (Fin N)) : ℝ)) := by
    funext N
    rw [card_valid_bases_eq_of_equiv (Fintype.equivFinOfCardEq (hcard N))]
  rw [heq]
  exact card_valid_bases_asymptotic

end Asymptotics

end Papers.arxiv_2609_14102
