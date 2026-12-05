module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Inagaki, Tanya Khovanova,
   and Austin Luo, "Chip-firing on the Lattice of Nonnegative Integer Points",
   arXiv:2601.09125, https://arxiv.org/abs/2601.09125. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   for Formal Papers; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2601_09125.Stabilization

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total Number of Firings, Intermediate Configuration Parity, Symmetry, and Pascal's Triangle

This module formalizes Section 3, Section 4, and Section 5 of
`arXiv:2601.09125v2`:

1. **Distance distribution and second raw moment** (`distDistrib`, `secondRawMoment`,
   `Proposition 3.1`, `Example 3`, `Example 4`): proves $\mu_2'(n) = 2 T(n)$
   (`proposition_3_1_second_moment`) by showing each single firing increases the second moment
   by `2`, and verifies $D_4$, $T(4) = 52$, and initial values of OEIS A389565.
2. **Intermediate firing configuration parity, last row, and symmetry** (`Example 5`,
   `Proposition 4.1`, `Proposition 4.2`, `Proposition 4.3`, `Proposition 4.4`, `Corollary 4.5`):
   proves the odd-characterization of `stableConfig`, agreement of the last nonzero row,
   reflection symmetry $F(x, y) = F(y, x)$, evenness of $F(x, x)$ for $n \ge 1$, and absence
   of stable chips on $y = x$ for $n \ge 1$.
3. **Scaled Pascal's triangle top section** (`Theorem 5.1`, `Corollary 5.2`): proves
   $F(x, i - x) = 2^{n - i} \binom{i}{x}$ for $0 \le i \le n$ and $0 \le x \le i$, and deduces
   that row $n$ is the closest row to the root containing chips in `stableConfig n`.

## Main declarations

- `Papers.arxiv_2601_09125.distDistrib`, `Papers.arxiv_2601_09125.secondRawMoment`
- `Papers.arxiv_2601_09125.proposition_3_1_second_moment`
- `Papers.arxiv_2601_09125.example_3_dist_distrib_four`
- `Papers.arxiv_2601_09125.example_4_total_firings_four`
- `Papers.arxiv_2601_09125.example_5_intermed_four`
- `Papers.arxiv_2601_09125.proposition_4_1_stable_is_odd`
- `Papers.arxiv_2601_09125.lastNonzeroRow`, `Papers.arxiv_2601_09125.proposition_4_2_last_row`
- `Papers.arxiv_2601_09125.proposition_4_3_symmetry`
- `Papers.arxiv_2601_09125.proposition_4_4_even_centre`
- `Papers.arxiv_2601_09125.corollary_4_5_no_chip_on_diagonal`
- `Papers.arxiv_2601_09125.theorem_5_1_pascal_triangle`
- `Papers.arxiv_2601_09125.corollary_5_2_closest_row`

## Source correspondence

- `5_Unlabeled_Chip_Firing_on_Grid.tex`:
  - `Example 3` (, L207-211): `example_3_dist_distrib_four`.
  - `Proposition 3.1` (L216-219): `proposition_3_1_second_moment`.
  - `Example 4` (L227-230): `example_4_total_firings_four`.
  - `Example 5` (, , L299-319): `example_5_intermed_four`.
  - `Proposition 4.1` (, L323-326): `proposition_4_1_stable_is_odd`.
  - `Proposition 4.2` (L332-334): `proposition_4_2_last_row`.
  - `Proposition 4.3` (, L346-349): `proposition_4_3_symmetry`.
  - `Proposition 4.4` (, L353-356): `proposition_4_4_even_centre`.
  - `Corollary 4.5` (L365-367): `corollary_4_5_no_chip_on_diagonal`.
  - `Theorem 5.1` (, L395-398): `theorem_5_1_pascal_triangle`.
  - `Corollary 5.2` (L418-420): `corollary_5_2_closest_row`.
-/

@[expose] public section

namespace Papers.arxiv_2601_09125

section DistanceAndSecondMoment

/-- The distance distribution $D_n(i)$ (`Section 3`, L205): total number of chips in
`stableConfig n` across all vertices `(x, y)` with `y - x = i`. -/
noncomputable def distDistrib (n : ℕ) (i : ℤ) : ℕ :=
  ∑ᶠ v : ℕ × ℕ, if (v.2 : ℤ) - (v.1 : ℤ) = i then stableConfig n v else 0

theorem distDistrib_def (n : ℕ) (i : ℤ) :
    distDistrib n i =
      ∑ᶠ v : ℕ × ℕ, if (v.2 : ℤ) - (v.1 : ℤ) = i then stableConfig n v else 0 :=
  rfl

/-- The second raw moment $\mu_2'(n) = \sum_i i^2 D_n(i)$ (`Section 3`, L213-214). -/
noncomputable def secondRawMoment (n : ℕ) : ℤ :=
  ∑ᶠ i : ℤ, i ^ 2 * (distDistrib n i : ℤ)

theorem secondRawMoment_def (n : ℕ) :
    secondRawMoment n = ∑ᶠ i : ℤ, i ^ 2 * (distDistrib n i : ℤ) :=
  rfl

theorem distDistrib_eq_sum_box {n N : ℕ} (hN : firstZeroRow n ≤ N) (i : ℤ) :
    distDistrib n i =
      ∑ v ∈ Finset.range N ×ˢ Finset.range N,
        if (v.2 : ℤ) - (v.1 : ℤ) = i then stableConfig n v else 0 := by
  unfold distDistrib
  refine finsum_eq_sum_of_support_subset _ ?_
  intro v hv
  rw [Function.mem_support] at hv
  have hpos : stableConfig n v ≠ 0 := by
    intro hz
    rw [hz] at hv
    split_ifs at hv
    · exact hv rfl
    · exact hv rfl
  have hlt : v.1 + v.2 < firstZeroRow n := by
    by_contra hge
    exact hpos (stableConfig_eq_zero_of_ge_firstZeroRow (by omega))
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
    Finset.mem_range, Finset.mem_range]
  rcases v with ⟨vx, vy⟩
  dsimp at hlt ⊢
  omega

theorem distDistrib_eq_zero_of_abs_ge {n N : ℕ} (hN : firstZeroRow n ≤ N) {i : ℤ}
    (hi : (N : ℤ) ≤ |i|) :
    distDistrib n i = 0 := by
  rw [distDistrib_eq_sum_box hN]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hv
  rcases v with ⟨vx, vy⟩
  dsimp at hv ⊢
  by_cases heq : (vy : ℤ) - (vx : ℤ) = i
  · subst heq
    have habs : |(vy : ℤ) - (vx : ℤ)| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    omega
  · simp [heq]

private noncomputable def configSecondMoment (c : ℕ × ℕ → ℕ) : ℤ :=
  ∑ᶠ v : ℕ × ℕ, ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 * (c v : ℤ)

private lemma configSecondMoment_eq_sum_box {c : ℕ × ℕ → ℕ} {M : ℕ}
    (hM : ∀ v : ℕ × ℕ, M ≤ v.1 + v.2 → c v = 0) :
    configSecondMoment c =
      ∑ v ∈ Finset.range M ×ˢ Finset.range M, ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 * (c v : ℤ) := by
  unfold configSecondMoment
  refine finsum_eq_sum_of_support_subset _ ?_
  intro v hv
  rw [Function.mem_support] at hv
  have hlt : v.1 + v.2 < M := by
    by_contra hge
    have hz := hM v (by omega)
    rw [hz] at hv
    simp at hv
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
    Finset.mem_range, Finset.mem_range]
  rcases v with ⟨vx, vy⟩
  dsimp at hlt ⊢
  omega

private lemma configSecondMoment_initialConfig (n : ℕ) :
    configSecondMoment (initialConfig n) = 0 := by
  have hM : ∀ v : ℕ × ℕ, 1 ≤ v.1 + v.2 → initialConfig n v = 0 := by
    intro v hv
    apply initialConfig_of_ne_root
    rintro rfl
    simp at hv
  rw [configSecondMoment_eq_sum_box hM]
  simp

private lemma fire_legal_support_bound {c : ℕ × ℕ → ℕ} {M : ℕ}
    (hM : ∀ v : ℕ × ℕ, M ≤ v.1 + v.2 → c v = 0) {u : ℕ × ℕ} (hu : 2 ≤ c u) :
    u.1 + u.2 < M ∧
      ∀ v : ℕ × ℕ, M + 1 ≤ v.1 + v.2 →
        quadrantDigraph.unlabeledFire quadrantOutFinite c u v = 0 := by
  have hu_lt : u.1 + u.2 < M := by
    by_contra hge
    have hz := hM u (by omega)
    omega
  refine ⟨hu_lt, fun v hv ↦ ?_⟩
  rw [quadrantFire_apply]
  have hcv : c v = 0 := hM v (by omega)
  have hvu : v ≠ u := by
    rintro rfl
    omega
  have hnot_adj : ¬ (v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) := by
    rintro (rfl | rfl)
    · dsimp at hv
      omega
    · dsimp at hv
      omega
  simp [hvu, hnot_adj, hcv]

private lemma configSecondMoment_fire {c : ℕ × ℕ → ℕ} {M : ℕ}
    (hM : ∀ v : ℕ × ℕ, M ≤ v.1 + v.2 → c v = 0) {u : ℕ × ℕ} (hu : 2 ≤ c u) :
    configSecondMoment (quadrantDigraph.unlabeledFire quadrantOutFinite c u) =
      configSecondMoment c + 2 := by
  obtain ⟨hu_lt, hM'⟩ := fire_legal_support_bound hM hu
  have hM_weak : ∀ v : ℕ × ℕ, M + 1 ≤ v.1 + v.2 → c v = 0 := fun v hv ↦ hM v (by omega)
  rw [configSecondMoment_eq_sum_box hM', configSecondMoment_eq_sum_box hM_weak]
  let S := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  let u₁ : ℕ × ℕ := (u.1 + 1, u.2)
  let u₂ : ℕ × ℕ := (u.1, u.2 + 1)
  have hdiff : ∑ v ∈ S,
        ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 *
          ((quadrantDigraph.unlabeledFire quadrantOutFinite c u v : ℤ) - (c v : ℤ)) =
      ∑ v ∈ S,
        ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 *
          (if v = u then (-2 : ℤ) else if v = u₁ ∨ v = u₂ then 1 else 0) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    rw [quadrantFire_apply]
    by_cases hvu : v = u
    · subst hvu
      simp only [↓reduceIte]
      omega
    · simp only [hvu, ↓reduceIte]
      by_cases hadj : v = u₁ ∨ v = u₂
      · have hadj' : v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1) := hadj
        simp only [hadj, hadj', ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · have hadj' : ¬ (v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) := hadj
        simp only [hadj, hadj', ↓reduceIte, sub_self]
  rcases u with ⟨ux, uy⟩
  dsimp at hu_lt
  have hu_mem : (ux, uy) ∈ S := by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega
  have hu₁_mem : u₁ ∈ S := by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp [u₁]
    omega
  have hu₂_mem : u₂ ∈ S := by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp [u₂]
    omega
  have hne_10 : u₁ ≠ (ux, uy) := by
    intro h
    have h1 := congrArg Prod.fst h
    dsimp [u₁] at h1
    omega
  have hne_20 : u₂ ≠ (ux, uy) := by
    intro h
    have h2 := congrArg Prod.snd h
    dsimp [u₂] at h2
    omega
  have hne_12 : u₁ ≠ u₂ := by
    intro h
    have h1 := congrArg Prod.fst h
    dsimp [u₁, u₂] at h1
    omega
  have hsplit : ∀ v ∈ S,
      ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 *
        (if v = (ux, uy) then (-2 : ℤ) else if v = u₁ ∨ v = u₂ then 1 else 0) =
      (if v = (ux, uy) then ((uy : ℤ) - (ux : ℤ)) ^ 2 * (-2) else 0) +
      (if v = u₁ then ((u₁.2 : ℤ) - (u₁.1 : ℤ)) ^ 2 else 0) +
      (if v = u₂ then ((u₂.2 : ℤ) - (u₂.1 : ℤ)) ^ 2 else 0) := by
    intro v _
    by_cases hv0 : v = (ux, uy)
    · subst hv0
      simp [hne_10.symm, hne_20.symm]
    · by_cases hv1 : v = u₁
      · subst hv1
        simp [hne_10, hne_12]
      · by_cases hv2 : v = u₂
        · subst hv2
          simp [hne_20, hne_12.symm]
        · simp [hv0, hv1, hv2]
  have hsum_eval : ∑ v ∈ S,
        ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 *
          ((quadrantDigraph.unlabeledFire quadrantOutFinite c (ux, uy) v : ℤ) - (c v : ℤ)) = 2 := by
    rw [hdiff, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', hu_mem, hu₁_mem, hu₂_mem, ↓reduceIte, u₁, u₂]
    push_cast
    ring
  have hlin : ∑ v ∈ S,
        ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 *
          (quadrantDigraph.unlabeledFire quadrantOutFinite c (ux, uy) v : ℤ) -
      ∑ v ∈ S, ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 * (c v : ℤ) =
      ∑ v ∈ S,
        ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 *
          ((quadrantDigraph.unlabeledFire quadrantOutFinite c (ux, uy) v : ℤ) - (c v : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  change ∑ v ∈ S,
      ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 *
        (quadrantDigraph.unlabeledFire quadrantOutFinite c (ux, uy) v : ℤ) =
    ∑ v ∈ S, ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 * (c v : ℤ) + 2
  linarith

private lemma configSecondMoment_fireSeq (L : List (ℕ × ℕ)) {c : ℕ × ℕ → ℕ} {M : ℕ}
    (hM : ∀ v : ℕ × ℕ, M ≤ v.1 + v.2 → c v = 0)
    (hL : quadrantDigraph.IsLegalUnlabeledFiringSeq quadrantOutFinite c L) :
    configSecondMoment (quadrantDigraph.unlabeledFireSeq quadrantOutFinite c L) =
      configSecondMoment c + 2 * (L.length : ℤ) := by
  induction L generalizing c M with
  | nil =>
    simp
  | cons u L ih =>
    rcases (quadrantDigraph.isLegalUnlabeledFiringSeq_cons quadrantOutFinite c u L).mp hL with
      ⟨hu_can, hL'⟩
    have hu : 2 ≤ c u := (quadrantCanFire_iff c u).mp hu_can
    obtain ⟨_, hM'⟩ := fire_legal_support_bound hM hu
    rw [quadrantDigraph.unlabeledFireSeq_cons, ih hM' hL', configSecondMoment_fire hM hu]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

private lemma secondRawMoment_eq_configSecondMoment (n : ℕ) :
    secondRawMoment n = configSecondMoment (stableConfig n) := by
  let N := firstZeroRow n
  have hM : ∀ v : ℕ × ℕ, N ≤ v.1 + v.2 → stableConfig n v = 0 :=
    fun _ hv ↦ stableConfig_eq_zero_of_ge_firstZeroRow hv
  rw [configSecondMoment_eq_sum_box hM]
  unfold secondRawMoment
  let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsupp : Function.support (fun i : ℤ ↦ i ^ 2 * (distDistrib n i : ℤ)) ⊆ (I : Set ℤ) := by
    intro i hi
    rw [Function.mem_support] at hi
    have hlt : |i| < (N : ℤ) := by
      by_contra hge
      push Not at hge
      rw [distDistrib_eq_zero_of_abs_ge le_rfl hge] at hi
      simp at hi
    rw [abs_lt] at hlt
    rw [Finset.mem_coe, Finset.mem_Icc]
    omega
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  let S := Finset.range N ×ˢ Finset.range N
  have hexpand : ∀ i ∈ I,
      i ^ 2 * (distDistrib n i : ℤ) =
        ∑ v ∈ S,
          if (v.2 : ℤ) - (v.1 : ℤ) = i then
            ((v.2 : ℤ) - (v.1 : ℤ)) ^ 2 * (stableConfig n v : ℤ)
          else 0 := by
    intro i _
    rw [distDistrib_eq_sum_box (n := n) (N := N) le_rfl i, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases heq : (v.2 : ℤ) - (v.1 : ℤ) = i
    · subst heq
      simp
    · simp [heq]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rcases v with ⟨vx, vy⟩
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hv
  have hv_mem : (vy : ℤ) - (vx : ℤ) ∈ I := by
    rw [Finset.mem_Icc]
    omega
  simp [hv_mem]

/-- Connection between the second raw moment and total firings (`Proposition 3.1`, L216-219):
$\mu_2'(n) = 2 T(n)$. -/
theorem proposition_3_1_second_moment (n : ℕ) :
    secondRawMoment n = 2 * (totalFirings n : ℤ) := by
  rw [secondRawMoment_eq_configSecondMoment]
  have hM0 : ∀ v : ℕ × ℕ, 1 ≤ v.1 + v.2 → initialConfig n v = 0 := by
    intro v hv
    apply initialConfig_of_ne_root
    rintro rfl
    simp at hv
  have hseq := configSecondMoment_fireSeq (stableFiringSeq n) hM0 (stableFiringSeq_legal n)
  rw [stableConfig_eq_fireSeq, configSecondMoment_initialConfig, zero_add] at hseq
  exact hseq

/-- Computable box evaluator for `distDistrib n i` when `firstZeroRow n ≤ N`. -/
def distDistribUpTo (n N : ℕ) (i : ℤ) : ℕ :=
  ((List.range N).map fun x : ℕ ↦
    ((List.range N).map fun y : ℕ ↦
      if (y : ℤ) - (x : ℤ) = i then (intermedRowList n (x + y)).getD y 0 % 2 else 0).sum).sum

private lemma sum_map_range_nat (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem distDistrib_eq_distDistribUpTo {n N : ℕ}
    (hz : ∀ v ∈ intermedRowList n N, v = 0) (i : ℤ) :
    distDistrib n i = distDistribUpTo n N i := by
  obtain ⟨hle, _⟩ := totalFirings_eq_totalFiringsUpTo hz
  rw [distDistrib_eq_sum_box hle, Finset.sum_product]
  unfold distDistribUpTo
  rw [sum_map_range_nat]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_map_range_nat]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hval : stableConfig n (x, y) = (intermedRowList n (x + y)).getD y 0 % 2 := by
    rw [stableConfig_apply]
    dsimp
    have hx : ((x : ℤ)) = (((x + y : ℕ) : ℤ) - y) := by omega
    rw [hx, intermedConfig_eq_intermedRowList]
  rw [hval]

/-- Concrete verification of `Example 3` (, L207-211): for $n = 4$, the distance
distribution $D_4(i)$ across $i \in \{-4, -3, -2, -1, 0, 1, 2, 3, 4\}$ is
`[2, 1, 2, 3, 0, 3, 2, 1, 2]`, and vanishes for $|i| \ge 5$. -/
theorem example_3_dist_distrib_four :
    ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (distDistrib 4) =
      [2, 1, 2, 3, 0, 3, 2, 1, 2] ∧
      ∀ i : ℤ, 5 ≤ |i| → distDistrib 4 i = 0 := by
  have hrow10 : ∀ v ∈ intermedRowList 4 10, v = 0 := by
    decide
  have hmap : ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (distDistrib 4) =
      ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ).map (distDistribUpTo 4 10) := by
    refine List.map_congr_left fun i _ ↦ ?_
    exact distDistrib_eq_distDistribUpTo hrow10 i
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [hmap]
    rfl
  · by_cases h10 : (10 : ℤ) ≤ |i|
    · obtain ⟨hle, _⟩ := totalFirings_eq_totalFiringsUpTo hrow10
      exact distDistrib_eq_zero_of_abs_ge hle h10
    · rw [distDistrib_eq_distDistribUpTo hrow10 i]
      have hbounds : -9 ≤ i ∧ i ≤ 9 ∧ (i ≤ -5 ∨ 5 ≤ i) := by
        rcases le_or_gt 0 i with hnn | hneg
        · rw [abs_of_nonneg hnn] at hi h10
          omega
        · rw [abs_of_neg hneg] at hi h10
          omega
      rcases hbounds with ⟨hlo, hhi, hmid⟩
      interval_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl

/-- Concrete verification of `Example 4` (L227-230) and initial OEIS A389565 values (L202):
$\mu_2'(4) = 104$, $T(4) = 52$, and $T(0..6) = [0, 1, 5, 15, 52, 163, 458]$. -/
theorem example_4_total_firings_four :
    secondRawMoment 4 = 104 ∧
      totalFirings 4 = 52 ∧
      ([0, 1, 2, 3, 4, 5, 6] : List ℕ).map totalFirings = [0, 1, 5, 15, 52, 163, 458] := by
  have hz0 : ∀ v ∈ intermedRowList 0 1, v = 0 := by decide
  have hz1 : ∀ v ∈ intermedRowList 1 2, v = 0 := by decide
  have hz2 : ∀ v ∈ intermedRowList 2 4, v = 0 := by decide
  have hz3 : ∀ v ∈ intermedRowList 3 6, v = 0 := by decide
  have hz4 : ∀ v ∈ intermedRowList 4 10, v = 0 := by decide
  have hz5 : ∀ v ∈ intermedRowList 5 16, v = 0 := by decide
  have hz6 : ∀ v ∈ intermedRowList 6 24, v = 0 := by decide
  have ht0 : totalFirings 0 = 0 := (totalFirings_eq_totalFiringsUpTo hz0).2
  have ht1 : totalFirings 1 = 1 := (totalFirings_eq_totalFiringsUpTo hz1).2
  have ht2 : totalFirings 2 = 5 := (totalFirings_eq_totalFiringsUpTo hz2).2
  have ht3 : totalFirings 3 = 15 := (totalFirings_eq_totalFiringsUpTo hz3).2
  have ht4 : totalFirings 4 = 52 := (totalFirings_eq_totalFiringsUpTo hz4).2
  have ht5 : totalFirings 5 = 163 := (totalFirings_eq_totalFiringsUpTo hz5).2
  have ht6 : totalFirings 6 = 458 := (totalFirings_eq_totalFiringsUpTo hz6).2
  have hm4 : secondRawMoment 4 = 104 := by
    rw [proposition_3_1_second_moment, ht4]
    norm_num
  refine ⟨hm4, ht4, ?_⟩
  simp [ht0, ht1, ht2, ht3, ht4, ht5, ht6]

end DistanceAndSecondMoment

section IntermediateParityAndSymmetry

/-- Nonzero entries of row `i` of `intermedConfig n`, read from left to right. -/
def nonzeroRowEntries (n i : ℕ) : List ℕ :=
  (intermedRowList n i).filter (· > 0)

theorem nonzeroRowEntries_def (n i : ℕ) :
    nonzeroRowEntries n i = (intermedRowList n i).filter (· > 0) :=
  rfl

/-- Concrete verification of `Example 5` (, , L299-319): for
$n = 4$, row `2` satisfies $F_4(2, 0) = F_4(0, 2) = 4$ and $F_4(1, 1) = 8$, the nonzero rows of
$F_4$ are rows `0` through `9` with entries matching the displayed table, and row `10` is the
first all-zero row (`firstZeroRow 4 = 10`). -/
theorem example_5_intermed_four :
    firstZeroRow 4 = 10 ∧
      intermedConfig 4 2 0 = 4 ∧
      intermedConfig 4 0 2 = 4 ∧
      intermedConfig 4 1 1 = 8 ∧
      (List.range 10).map (nonzeroRowEntries 4) =
        [[16],
         [8, 8],
         [4, 8, 4],
         [2, 6, 6, 2],
         [1, 4, 6, 4, 1],
         [2, 5, 5, 2],
         [1, 3, 4, 3, 1],
         [1, 3, 3, 1],
         [1, 2, 1],
         [1, 1]] := by
  have hz10 : ∀ v ∈ intermedRowList 4 10, v = 0 := by decide
  obtain ⟨hle10, _⟩ := totalFirings_eq_totalFiringsUpTo hz10
  have hgt9 : 9 < firstZeroRow 4 := by
    by_contra hle9
    have h0 := intermedConfig_eq_zero_of_ge_firstZeroRow
      (n := 4) (x := 5) (y := 4) (by omega)
    have hval : intermedConfig 4 ((9 : ℕ) - (4 : ℕ)) (4 : ℕ) = 1 := by
      rw [intermedConfig_eq_intermedRowList]
      rfl
    norm_num at hval
    omega
  have h20 : intermedConfig 4 2 0 = 4 := by
    have h := intermedConfig_eq_intermedRowList 4 2 0
    norm_num at h
    exact h.trans rfl
  have h02 : intermedConfig 4 0 2 = 4 := by
    have h := intermedConfig_eq_intermedRowList 4 2 2
    norm_num at h
    exact h.trans rfl
  have h11 : intermedConfig 4 1 1 = 8 := by
    have h := intermedConfig_eq_intermedRowList 4 2 1
    norm_num at h
    exact h.trans rfl
  exact ⟨by omega, h20, h02, h11, rfl⟩

/-- Parity characterization of the stable configuration (`Proposition 4.1`,
, L323-326): if $F(x, y)$ is odd, then in `stableConfig n` vertex
`(x, y)` has `1` chip; otherwise it has `0` chips. -/
theorem proposition_4_1_stable_is_odd (n x y : ℕ) :
    stableConfig n (x, y) = if Odd (intermedConfig n x y) then 1 else 0 := by
  by_cases hodd : Odd (intermedConfig n x y)
  · simp only [hodd, ↓reduceIte]
    rw [stableConfig_apply]
    dsimp
    exact Nat.odd_iff.mp hodd
  · simp only [hodd, ↓reduceIte]
    rw [stableConfig_apply]
    dsimp
    exact Nat.not_odd_iff.mp hodd

/-- Index of the last nonzero row in `intermedConfig n` (`firstZeroRow n - 1`). -/
noncomputable def lastNonzeroRow (n : ℕ) : ℕ :=
  firstZeroRow n - 1

theorem lastNonzeroRow_def (n : ℕ) : lastNonzeroRow n = firstZeroRow n - 1 :=
  rfl

/-- Agreement of the last nonzero row (`Proposition 4.2`, L332-334): `lastNonzeroRow n` is both
the last row containing nonzero entries in $F$ and the last row containing chips in
`stableConfig n`, and on `lastNonzeroRow n` the two configurations are identical vertex-by-vertex.
-/
theorem proposition_4_2_last_row (n : ℕ) :
    let L := lastNonzeroRow n
    (∃ x y : ℕ, x + y = L ∧ 0 < intermedConfig n x y) ∧
      (∃ x y : ℕ, x + y = L ∧ 0 < stableConfig n (x, y)) ∧
      (∀ x y : ℕ, L < x + y → intermedConfig n x y = 0 ∧ stableConfig n (x, y) = 0) ∧
      ∀ x y : ℕ, x + y = L → stableConfig n (x, y) = intermedConfig n x y := by
  intro L
  have hpos_fzr := firstZeroRow_pos n
  have hL_succ : L + 1 = firstZeroRow n := by
    dsimp [L, lastNonzeroRow]
    omega
  have hle_one : ∀ x y : ℕ, x + y = L → intermedConfig n x y ≤ 1 := by
    intro x y hxy
    by_contra hgt
    have hge2 : 2 ≤ intermedConfig n x y := by omega
    have hrec := intermedConfig_recurrence n (x := (x : ℤ) + 1) (y := y) (by omega)
    have hnext_zero : intermedConfig n ((x : ℤ) + 1) y = 0 :=
      intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)
    have hx_sub : ((x : ℤ) + 1 - 1) = x := by omega
    rw [hnext_zero, hx_sub] at hrec
    omega
  have hex_F : ∃ x y : ℕ, x + y = L ∧ 0 < intermedConfig n x y := by
    have hsum_pos : 0 < chipsEnteringRow n L :=
      chipsEnteringRow_pos_of_lt_firstZeroRow (by omega)
    rw [chipsEnteringRow_def] at hsum_pos
    obtain ⟨y, hy_mem, hy_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    have hyle : y ≤ L := by
      rw [Finset.mem_range] at hy_mem
      omega
    refine ⟨L - y, y, by omega, ?_⟩
    have hx_eq : (((L - y : ℕ) : ℤ)) = ((L : ℤ) - y) := by omega
    rw [hx_eq]
    omega
  have heq_row : ∀ x y : ℕ, x + y = L → stableConfig n (x, y) = intermedConfig n x y := by
    intro x y hxy
    have h1 := hle_one x y hxy
    rw [stableConfig_apply]
    dsimp
    omega
  obtain ⟨x₀, y₀, hxy₀, hpos₀⟩ := hex_F
  refine ⟨⟨x₀, y₀, hxy₀, hpos₀⟩, ⟨x₀, y₀, hxy₀, ?_⟩, fun x y hgt ↦ ?_, heq_row⟩
  · rw [heq_row x₀ y₀ hxy₀]
    exact hpos₀
  · refine ⟨intermedConfig_eq_zero_of_ge_firstZeroRow (by omega),
      stableConfig_eq_zero_of_ge_firstZeroRow (by omega)⟩

/-- Reflection symmetry of the intermediate firing configuration (`Proposition 4.3`,
, L346-349): $F(x, y) = F(y, x)$ for all $x, y \in \mathbb{Z}$. -/
theorem proposition_4_3_symmetry (n : ℕ) (x y : ℤ) :
    intermedConfig n x y = intermedConfig n y x := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      suffices hind : ∀ s : ℕ, ∀ u v : ℕ, u + v = s →
          intermedConfig n u v = intermedConfig n v u from hind (a + b) a b rfl
      intro s
      induction s with
      | zero =>
        intro u v huv
        have hu : u = 0 := by omega
        have hv : v = 0 := by omega
        subst hu hv
        rfl
      | succ s ih =>
        intro u v huv
        rw [intermedConfig_recurrence n (by omega : 1 ≤ (u : ℤ) + v),
          intermedConfig_recurrence n (by omega : 1 ≤ (v : ℤ) + u)]
        have h1 : intermedConfig n ((u : ℤ) - 1) v = intermedConfig n v ((u : ℤ) - 1) := by
          by_cases hu1 : 1 ≤ u
          · have hxu : ((u : ℤ) - 1) = ((u - 1 : ℕ) : ℤ) := by omega
            rw [hxu]
            exact ih (u - 1) v (by omega)
          · have hu0 : u = 0 := by omega
            subst hu0
            have hneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
            rw [intermedConfig_of_neg_left n hneg, intermedConfig_of_neg_right n _ hneg]
        have h2 : intermedConfig n u ((v : ℤ) - 1) = intermedConfig n ((v : ℤ) - 1) u := by
          by_cases hv1 : 1 ≤ v
          · have hyv : ((v : ℤ) - 1) = ((v - 1 : ℕ) : ℤ) := by omega
            rw [hyv]
            exact ih u (v - 1) (by omega)
          · have hv0 : v = 0 := by omega
            subst hv0
            have hneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
            rw [intermedConfig_of_neg_right n _ hneg, intermedConfig_of_neg_left n hneg]
        rw [h1, h2, Nat.add_comm]
    · push Not at hy
      rw [intermedConfig_of_neg_right n x hy, intermedConfig_of_neg_left n hy x]
  · push Not at hx
    rw [intermedConfig_of_neg_left n hx y, intermedConfig_of_neg_right n y hx]

/-- Reflection symmetry of `stableConfig n` across $y = x$. -/
theorem stableConfig_symm (n x y : ℕ) :
    stableConfig n (x, y) = stableConfig n (y, x) := by
  rw [stableConfig_apply, stableConfig_apply]
  dsimp
  rw [proposition_4_3_symmetry]

/-- Evenness of diagonal entries (`Proposition 4.4`, , L353-356):
for $x \ge 0$ and $n \ge 1$, $F(x, x)$ is even. -/
theorem proposition_4_4_even_centre {n : ℕ} {x : ℤ} (hn : 1 ≤ n) (hx : 0 ≤ x) :
    Even (intermedConfig n x x) := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [intermedConfig_zero_zero]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ']
    exact even_two_mul (2 ^ m)
  · have hsum : 1 ≤ x + x := by omega
    rw [intermedConfig_recurrence n hsum]
    rw [proposition_4_3_symmetry n (x - 1) x]
    exact ⟨intermedConfig n x (x - 1) / 2, rfl⟩

/-- Absence of stable chips on the symmetry line $y = x$ (`Corollary 4.5`, L365-367):
for $n \ge 1$, no chip in `stableConfig n` ends up on the line $y = x$. -/
theorem corollary_4_5_no_chip_on_diagonal {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    stableConfig n (x, x) = 0 := by
  rw [proposition_4_1_stable_is_odd]
  have hev : Even (intermedConfig n x x) :=
    proposition_4_4_even_centre hn (Nat.cast_nonneg x)
  have hnot_odd : ¬ Odd (intermedConfig n x x) := Nat.not_odd_iff_even.mpr hev
  simp only [hnot_odd, ↓reduceIte]

/-- Symmetry and zero center of the distance distribution $D_n(i)$ (`Section 3`, L213):
$D_n(-i) = D_n(i)$ for all $n$, and $D_n(0) = 0$ for $n \ge 1$. -/
theorem distDistrib_symm_and_zero (n : ℕ) (i : ℤ) :
    distDistrib n (-i) = distDistrib n i ∧ (1 ≤ n → distDistrib n 0 = 0) := by
  let N := firstZeroRow n
  refine ⟨?_, fun hn ↦ ?_⟩
  · rw [distDistrib_eq_sum_box (N := N) le_rfl (-i), distDistrib_eq_sum_box (N := N) le_rfl i]
    let S := Finset.range N ×ˢ Finset.range N
    refine Finset.sum_bij (fun v _ ↦ (v.2, v.1)) (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_)
      (fun v hv ↦ ?_) (fun v _ ↦ ?_)
    · rw [Finset.mem_product] at hv ⊢
      exact ⟨hv.2, hv.1⟩
    · rcases v₁ with ⟨a₁, b₁⟩
      rcases v₂ with ⟨a₂, b₂⟩
      injection h with h1 h2
      subst h1 h2
      rfl
    · rw [Finset.mem_product] at hv
      exact ⟨(v.2, v.1), Finset.mem_product.mpr ⟨hv.2, hv.1⟩, rfl⟩
    · rcases v with ⟨vx, vy⟩
      dsimp
      have hcond : ((vy : ℤ) - (vx : ℤ) = -i) ↔ ((vx : ℤ) - (vy : ℤ) = i) := by omega
      simp only [hcond, stableConfig_symm n vx vy]
  · rw [distDistrib_eq_sum_box (N := N) le_rfl 0]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rcases v with ⟨vx, vy⟩
    dsimp
    by_cases heq : (vy : ℤ) - (vx : ℤ) = 0
    · have hvxy : vx = vy := by omega
      subst hvxy
      rw [corollary_4_5_no_chip_on_diagonal hn vx]
      simp
    · simp [heq]

end IntermediateParityAndSymmetry

section PascalTriangleSection

/-- Scaled Pascal's triangle in the top $n + 1$ rows (`Theorem 5.1`,
, L395-398): when starting with $2^n$ chips at the root, for every
$i \in \{0, \dots, n\}$ and $x \in \{0, \dots, i\}$, $F(x, i - x) = 2^{n - i} \binom{i}{x}$. -/
theorem theorem_5_1_pascal_triangle {n i x : ℕ} (hi : i ≤ n) (hx : x ≤ i) :
    intermedConfig n x ((i : ℤ) - x) = 2 ^ (n - i) * i.choose x := by
  induction i generalizing x with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    simp
  | succ i ih =>
    have hi_le : i ≤ n := by omega
    have hpow_step : 2 ^ (n - i) = 2 * 2 ^ (n - (i + 1)) := by
      have hsub : n - i = (n - (i + 1)) + 1 := by omega
      rw [hsub, pow_succ']
    have hsum1 : 1 ≤ (x : ℤ) + (((i + 1 : ℕ) : ℤ) - x) := by omega
    rw [intermedConfig_recurrence n hsum1]
    by_cases hx0 : x = 0
    · subst hx0
      have hxneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
      rw [intermedConfig_of_neg_left n hxneg]
      have hy_eq : (((i + 1 : ℕ) : ℤ) - (0 : ℕ) - 1) = (i : ℤ) - (0 : ℕ) := by omega
      rw [hy_eq, ih hi_le (Nat.zero_le i), hpow_step]
      simp
    · by_cases hxi : x = i + 1
      · subst hxi
        have hyneg : (((i + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) - 1) < 0 := by omega
        rw [intermedConfig_of_neg_right n _ hyneg]
        have hx_eq : (((i + 1 : ℕ) : ℤ) - 1) = (i : ℤ) := by omega
        have hy0_eq : (((i + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ)) = (i : ℤ) - i := by omega
        rw [hx_eq, hy0_eq, ih hi_le le_rfl, hpow_step]
        simp
      · have hx_pos : 1 ≤ x := by omega
        have hx_lt : x ≤ i := by omega
        have hx1_eq : ((x : ℤ) - 1) = ((x - 1 : ℕ) : ℤ) := by omega
        have hy1_eq : (((i + 1 : ℕ) : ℤ) - x) = (i : ℤ) - ((x - 1 : ℕ) : ℤ) := by omega
        have hy2_eq : (((i + 1 : ℕ) : ℤ) - x - 1) = (i : ℤ) - x := by omega
        rw [hy2_eq, hx1_eq, hy1_eq, ih hi_le (by omega : x - 1 ≤ i), ih hi_le hx_lt]
        rw [hpow_step, mul_assoc, Nat.mul_div_cancel_left _ (by positivity : 0 < 2),
          mul_assoc, Nat.mul_div_cancel_left _ (by positivity : 0 < 2), ← Nat.mul_add]
        congr 1
        obtain ⟨x', rfl⟩ : ∃ x' : ℕ, x = x' + 1 := ⟨x - 1, by omega⟩
        simp [Nat.choose_succ_succ]

/-- Coordinatewise form of `Theorem 5.1` (L415): for $x + y \le n$,
$F(x, y) = 2^{n - x - y} \binom{x + y}{x}$. -/
theorem intermedConfig_pascal_xy {n x y : ℕ} (hxy : x + y ≤ n) :
    intermedConfig n x y = 2 ^ (n - (x + y)) * (x + y).choose x := by
  have hy_eq : (y : ℤ) = (((x + y : ℕ) : ℤ) - x) := by omega
  rw [hy_eq]
  exact theorem_5_1_pascal_triangle hxy (Nat.le_add_right x y)

/-- Closest row to the root in the stable configuration (`Corollary 5.2`, L418-420): every row
$m < n$ has `0` chips in `stableConfig n`, whereas row $n$ contains at least one chip (in
particular `stableConfig n (n, 0) = 1` and `stableConfig n (0, n) = 1`). -/
theorem corollary_5_2_closest_row (n : ℕ) :
    (∀ x y : ℕ, x + y < n → stableConfig n (x, y) = 0) ∧
      stableConfig n (n, 0) = 1 ∧
      stableConfig n (0, n) = 1 ∧
      ∃ x y : ℕ, x + y = n ∧ 0 < stableConfig n (x, y) := by
  refine ⟨fun x y hlt ↦ ?_, ?_, ?_, ⟨n, 0, by simp, ?_⟩⟩
  · rw [stableConfig_apply]
    dsimp
    rw [intermedConfig_pascal_xy hlt.le]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n - (x + y) = k + 1 := ⟨n - (x + y) - 1, by omega⟩
    rw [hk, pow_succ', mul_assoc]
    simp
  · rw [stableConfig_apply]
    dsimp
    have hval := intermedConfig_pascal_xy (n := n) (x := n) (y := 0) (by simp)
    push_cast at hval
    rw [hval]
    simp
  · rw [stableConfig_apply]
    dsimp
    have hval := intermedConfig_pascal_xy (n := n) (x := 0) (y := n) (by simp)
    push_cast at hval
    rw [hval]
    simp
  · rw [stableConfig_apply]
    dsimp
    have hval := intermedConfig_pascal_xy (n := n) (x := n) (y := 0) (by simp)
    push_cast at hval
    rw [hval]
    simp

end PascalTriangleSection

end Papers.arxiv_2601_09125
