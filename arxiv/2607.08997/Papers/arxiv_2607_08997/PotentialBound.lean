module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenghan Zang, "Improved lower bounds of
   the time complexity of shellsort", arXiv:2607.08997, https://arxiv.org/abs/2607.08997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08997.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Core Potential Lower Bound, Lemma 1, and Corollary 1

Formalizes Theorem 1 (and its stronger minimum swap-sequence length version), Lemma 1,
the potential-separation estimate, and Corollary 1 of Zhenghan Zang,
*Improved lower bounds of the time complexity of shellsort* (`arXiv:2607.08997`, Section 2).

## Main results

- `minSwapSortLen_ge_potential_bound_of_gt` / `minSwapSortLen_ge_potential_bound`:
  potential lower bound for `minSwapSortLen N σ L` (`t(N, σ, L)`).
- `theorem_one_of_gt` / `theorem_one`: Theorem 1 (`main.tex:55-61`).
- `lemma_one`: Lemma 1 (`main.tex:118-120`), proved unconditionally with `c₀ = 1 / 12`.
- `exists_perm_potential_diff_ge`: potential separation `|p(N, σ, z) - p(N, id, z)| ≥ C₀ N²`
  for `‖r‖ ≥ 1 / N` (`main.tex:140`), proved unconditionally with `C₀ = 3 / 32`.
- `corollary_one`: Corollary 1 (`main.tex:143-148`).
-/

public section

namespace Papers.arxiv_2607_08997

/-! ### Displacement and Potential Bounds Along Swap Sequences (Theorem 1) -/

private def dispSum {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℝ :=
  ∑ i : Fin N, |((σ i).1 : ℝ) - (i.1 : ℝ)|

private theorem dispSum_one (N : ℕ) : dispSum (1 : Equiv.Perm (Fin N)) = 0 := by
  simp [dispSum]

private theorem dispSum_le_swap_add {N : ℕ} (s : Swap N) (σ : Equiv.Perm (Fin N)) :
    dispSum σ ≤ dispSum (s.apply σ) + 2 * (s.dist : ℝ) := by
  have hsub : dispSum σ - dispSum (s.apply σ) =
      (|((σ s.i).1 : ℝ) - (s.i.1 : ℝ)| - |((σ s.i).1 : ℝ) - (s.j.1 : ℝ)|) +
      (|((σ s.j).1 : ℝ) - (s.j.1 : ℝ)| - |((σ s.j).1 : ℝ) - (s.i.1 : ℝ)|) := by
    simp only [dispSum, ← Finset.sum_sub_distrib]
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        k ∉ ({s.i, s.j} : Finset (Fin N)) →
        |((σ k).1 : ℝ) - (k.1 : ℝ)| - |((s.apply σ k).1 : ℝ) - (k.1 : ℝ)| = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [s.apply_of_ne σ hk.1 hk.2, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ {s.i, s.j}) hzero,
      Finset.sum_pair (ne_of_lt s.lt)]
    simp only [s.apply_i, s.apply_j]
    ring
  have hdist : (s.dist : ℝ) = (s.j.1 : ℝ) - (s.i.1 : ℝ) := s.dist_cast
  have h1 : |((σ s.i).1 : ℝ) - (s.i.1 : ℝ)| - |((σ s.i).1 : ℝ) - (s.j.1 : ℝ)| ≤
      (s.j.1 : ℝ) - (s.i.1 : ℝ) := by
    have htri := abs_sub_abs_le_abs_sub (((σ s.i).1 : ℝ) - (s.i.1 : ℝ))
      (((σ s.i).1 : ℝ) - (s.j.1 : ℝ))
    have hsimp : (((σ s.i).1 : ℝ) - (s.i.1 : ℝ)) - (((σ s.i).1 : ℝ) - (s.j.1 : ℝ)) =
        (s.j.1 : ℝ) - (s.i.1 : ℝ) := by ring
    rw [hsimp, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt s.lt)))] at htri
    exact htri
  have h2 : |((σ s.j).1 : ℝ) - (s.j.1 : ℝ)| - |((σ s.j).1 : ℝ) - (s.i.1 : ℝ)| ≤
      (s.j.1 : ℝ) - (s.i.1 : ℝ) := by
    have htri := abs_sub_abs_le_abs_sub (((σ s.j).1 : ℝ) - (s.j.1 : ℝ))
      (((σ s.j).1 : ℝ) - (s.i.1 : ℝ))
    have hsimp : (((σ s.j).1 : ℝ) - (s.j.1 : ℝ)) - (((σ s.j).1 : ℝ) - (s.i.1 : ℝ)) =
        -((s.j.1 : ℝ) - (s.i.1 : ℝ)) := by ring
    rw [hsimp, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt s.lt)))] at htri
    exact htri
  linarith

private theorem dispSum_le_of_swaps {N : ℕ} (x₀ : ℝ) :
    ∀ (sw : List (Swap N)) (σ : Equiv.Perm (Fin N)),
      applySwaps σ sw = 1 →
      (∀ s ∈ sw, (s.dist : ℝ) ≤ x₀) →
      dispSum σ ≤ 2 * (sw.length : ℝ) * x₀ := by
  intro sw
  induction sw with
  | nil =>
    intro σ hσ _
    simp only [applySwaps_nil] at hσ
    subst hσ
    simp [dispSum_one]
  | cons s sw ih =>
    intro σ hσ hle
    simp only [applySwaps_cons] at hσ
    have hs : (s.dist : ℝ) ≤ x₀ := hle s (List.mem_cons_self ..)
    have hrest := ih (s.apply σ) hσ (fun t ht ↦ hle t (List.mem_cons_of_mem _ ht))
    have hstep := dispSum_le_swap_add s σ
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem norm_permPotential_sub_one_le_dispSum {N : ℕ} (σ : Equiv.Perm (Fin N))
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖permPotential N σ z - permPotential N 1 z‖ ≤ dispSum σ :=
  norm_permPotential_sub_one_le N σ hz

private theorem norm_exp_two_pi_I (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * r * Complex.I)‖ = 1 := by
  have : (2 * Real.pi * r * Complex.I : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  simp only [this, Complex.norm_exp_ofReal_mul_I]

private theorem norm_permPotential_applySwaps_sub_le {N : ℕ} (r α : ℝ) :
    ∀ (sw : List (Swap N)) (σ : Equiv.Perm (Fin N)),
      (∀ s ∈ sw, distToInt ((s.dist : ℝ) * r) ≤ α) →
      ‖permPotential N (applySwaps σ sw) (Complex.exp (2 * Real.pi * r * Complex.I)) -
        permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I))‖ ≤
        2 * (sw.length : ℝ) * Real.pi * α * N := by
  set z : ℂ := Complex.exp (2 * Real.pi * r * Complex.I)
  have hz : ‖z‖ = 1 := norm_exp_two_pi_I r
  intro sw
  induction sw with
  | nil =>
    intro σ _
    simp
  | cons s sw ih =>
    intro σ hα
    simp only [applySwaps_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have htri : ‖permPotential N (applySwaps (s.apply σ) sw) z - permPotential N σ z‖ ≤
        ‖permPotential N (applySwaps (s.apply σ) sw) z - permPotential N (s.apply σ) z‖ +
        ‖permPotential N (s.apply σ) z - permPotential N σ z‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (permPotential N (applySwaps (s.apply σ) sw) z - permPotential N (s.apply σ) z)
          (permPotential N (s.apply σ) z - permPotential N σ z)
    have hrest := ih (s.apply σ) (fun t ht ↦ hα t (List.mem_cons_of_mem _ ht))
    have hstep := norm_permPotential_swap_sub_le s σ hz
    have hpow : z ^ s.dist =
        Complex.exp (2 * Real.pi * Complex.ofReal ((s.dist : ℝ) * r) * Complex.I) := by
      simp only [z, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
      congr 1
      ring
    have hchord : ‖z ^ s.dist - 1‖ ≤ 2 * Real.pi * α := by
      rw [hpow]
      exact le_trans (norm_exp_two_pi_I_sub_one_le ((s.dist : ℝ) * r))
        (mul_le_mul_of_nonneg_left (hα s (List.mem_cons_self ..)) (by positivity))
    have hone : ‖permPotential N (s.apply σ) z - permPotential N σ z‖ ≤
        2 * Real.pi * α * N := by
      calc ‖permPotential N (s.apply σ) z - permPotential N σ z‖
          ≤ (N : ℝ) * ‖z ^ s.dist - 1‖ := hstep
        _ ≤ (N : ℝ) * (2 * Real.pi * α) :=
            mul_le_mul_of_nonneg_left hchord (Nat.cast_nonneg N)
        _ = 2 * Real.pi * α * N := by ring
    linarith

/-- Core potential bound for the minimum valid swap-sequence length `t(N, σ, L)` under the
strict threshold condition `s > x₀ → ‖sr‖ ≤ α`. -/
public theorem minSwapSortLen_ge_potential_bound_of_gt {N : ℕ} {L : List ℕ}
    (hL : IsGapSeq L) (r x₀ α : ℝ) (hx₀ : 0 < x₀) (hα : 0 ≤ α)
    (happrox : ∀ s ∈ L, x₀ < (s : ℝ) → distToInt ((s : ℝ) * r) ≤ α)
    (σ : Equiv.Perm (Fin N)) :
    ‖permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I)) -
      permPotential N 1 (Complex.exp (2 * Real.pi * r * Complex.I))‖ /
        (2 * (x₀ + Real.pi * α * N)) ≤ (minSwapSortLen N σ L : ℝ) := by
  classical
  set z : ℂ := Complex.exp (2 * Real.pi * r * Complex.I)
  have hz : ‖z‖ = 1 := norm_exp_two_pi_I r
  obtain ⟨sw, hlen, hvalid⟩ := exists_minSwapSortLen_seq N σ hL
  have hsort := hvalid.applySwaps_eq_one
  have hpair := hvalid.pairwise_dist
  have hmem : ∀ s ∈ sw, s.dist ∈ L := fun s hs ↦ hvalid.mem_gaps hs
  set p : Swap N → Bool := fun s ↦ decide (x₀ < (s.dist : ℝ))
  set sw₁ := sw.takeWhile p
  set sw₂ := sw.dropWhile p
  have happ : sw₁ ++ sw₂ = sw := List.takeWhile_append_dropWhile
  set ω := applySwaps σ sw₁
  have hω_sort : applySwaps ω sw₂ = 1 := by
    rw [← applySwaps_append, happ, hsort]
  have htake : ∀ (l : List (Swap N)), ∀ s ∈ l.takeWhile p, p s = true := by
    intro l
    induction l with
    | nil => intro _ hs; simp at hs
    | cons a l ih =>
      intro s hs
      cases hpa : p a with
      | false => simp [List.takeWhile, hpa] at hs
      | true =>
        simp only [List.takeWhile, hpa, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · exact hpa
        · exact ih s hs'
  have hdrop_false : ∀ (l : List (Swap N)) (s₀ : Swap N) (rest : List (Swap N)),
      l.dropWhile p = s₀ :: rest → p s₀ = false := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons a l ih =>
      intro s₀ rest h
      cases hpa : p a with
      | false =>
        simp only [List.dropWhile, hpa, List.cons.injEq] at h
        rw [← h.1, hpa]
      | true =>
        simp only [List.dropWhile, hpa] at h
        exact ih s₀ rest h
  have hsw₁_bound : ∀ s ∈ sw₁, distToInt ((s.dist : ℝ) * r) ≤ α := by
    intro s hs
    have hgt : x₀ < (s.dist : ℝ) := of_decide_eq_true (htake sw s hs)
    have hsin : s ∈ sw := by
      rw [← happ]; exact List.mem_append_left _ hs
    exact happrox s.dist (hmem s hsin) hgt
  have hsw₂_bound : ∀ s ∈ sw₂, (s.dist : ℝ) ≤ x₀ := by
    cases hsw₂ : sw₂ with
    | nil => intro _ hs; simp at hs
    | cons s₀ rest =>
      have hfalse : p s₀ = false := hdrop_false sw s₀ rest hsw₂
      have hs₀_le : (s₀.dist : ℝ) ≤ x₀ := by
        have : ¬ (x₀ < (s₀.dist : ℝ)) := by
          intro hlt
          have : p s₀ = true := decide_eq_true hlt
          rw [hfalse] at this
          exact Bool.false_ne_true this
        exact not_lt.mp this
      have hpair_sw₂ : ((s₀ :: rest).map Swap.dist).Pairwise (· ≥ ·) := by
        rw [← hsw₂]
        have hpair' : (sw₁.map Swap.dist ++ sw₂.map Swap.dist).Pairwise (· ≥ ·) := by
          rw [← List.map_append, happ]; exact hpair
        exact (List.pairwise_append.mp hpair').2.1
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hrest
      · exact hs₀_le
      · have hle_nat : s₀.dist ≥ s.dist :=
          (List.pairwise_cons.mp hpair_sw₂).1 s.dist (List.mem_map_of_mem hrest)
        exact le_trans (Nat.cast_le.mpr hle_nat) hs₀_le
  have hpart1 : ‖permPotential N ω z - permPotential N σ z‖ ≤
      2 * (sw₁.length : ℝ) * Real.pi * α * N :=
    norm_permPotential_applySwaps_sub_le r α sw₁ σ hsw₁_bound
  have hpart2 : ‖permPotential N ω z - permPotential N 1 z‖ ≤ 2 * (sw₂.length : ℝ) * x₀ :=
    le_trans (norm_permPotential_sub_one_le_dispSum ω hz)
      (dispSum_le_of_swaps x₀ sw₂ ω hω_sort hsw₂_bound)
  have htri : ‖permPotential N σ z - permPotential N 1 z‖ ≤
      ‖permPotential N ω z - permPotential N σ z‖ +
      ‖permPotential N ω z - permPotential N 1 z‖ := by
    calc ‖permPotential N σ z - permPotential N 1 z‖
        = ‖-(permPotential N ω z - permPotential N σ z) +
            (permPotential N ω z - permPotential N 1 z)‖ := by congr 1; ring
      _ ≤ ‖-(permPotential N ω z - permPotential N σ z)‖ +
            ‖permPotential N ω z - permPotential N 1 z‖ := norm_add_le _ _
      _ = ‖permPotential N ω z - permPotential N σ z‖ +
            ‖permPotential N ω z - permPotential N 1 z‖ := by rw [norm_neg]
  have hlen1 : (sw₁.length : ℝ) ≤ (minSwapSortLen N σ L : ℝ) := by
    rw [← hlen]; exact_mod_cast (by rw [← happ, List.length_append]; omega : sw₁.length ≤ sw.length)
  have hlen2 : (sw₂.length : ℝ) ≤ (minSwapSortLen N σ L : ℝ) := by
    rw [← hlen]; exact_mod_cast (by rw [← happ, List.length_append]; omega : sw₂.length ≤ sw.length)
  have hdenom : 0 < 2 * (x₀ + Real.pi * α * N) := by positivity
  rw [div_le_iff₀ hdenom]
  have h1 : 2 * (sw₁.length : ℝ) * Real.pi * α * N ≤
      2 * (minSwapSortLen N σ L : ℝ) * Real.pi * α * N := by
    have : 0 ≤ 2 * Real.pi * α * N := by positivity
    nlinarith
  have h2 : 2 * (sw₂.length : ℝ) * x₀ ≤ 2 * (minSwapSortLen N σ L : ℝ) * x₀ := by
    nlinarith
  linarith

/-- Core potential bound for `minSwapSortLen N σ L` (`t(N, σ, L)`) with non-strict `s ≥ x₀`
(Section 2, proof of Theorem 1). -/
public theorem minSwapSortLen_ge_potential_bound {N : ℕ} {L : List ℕ}
    (hL : IsGapSeq L) (r x₀ α : ℝ) (hx₀ : 0 < x₀) (hα : 0 ≤ α)
    (happrox : ∀ s ∈ L, x₀ ≤ (s : ℝ) → distToInt ((s : ℝ) * r) ≤ α)
    (σ : Equiv.Perm (Fin N)) :
    ‖permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I)) -
      permPotential N 1 (Complex.exp (2 * Real.pi * r * Complex.I))‖ /
        (2 * (x₀ + Real.pi * α * N)) ≤ (minSwapSortLen N σ L : ℝ) :=
  minSwapSortLen_ge_potential_bound_of_gt hL r x₀ α hx₀ hα
    (fun s hs hgt ↦ happrox s hs (le_of_lt hgt)) σ

/-- **Theorem 1** (strict-threshold form): for any gap sequence `L` and reals `r`, `x₀ > 0`, `α ≥ 0`
satisfying `‖sr‖ ≤ α` for all `s ∈ L` with `s > x₀`, every permutation `σ` satisfies the potential
lower bound on `T(N, σ, L)`. -/
public theorem theorem_one_of_gt {N : ℕ} {L : List ℕ}
    (hL : IsGapSeq L) (r x₀ α : ℝ) (hx₀ : 0 < x₀) (hα : 0 ≤ α)
    (happrox : ∀ s ∈ L, x₀ < (s : ℝ) → distToInt ((s : ℝ) * r) ≤ α)
    (σ : Equiv.Perm (Fin N)) :
    ‖permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I)) -
      permPotential N 1 (Complex.exp (2 * Real.pi * r * Complex.I))‖ /
        (2 * (x₀ + Real.pi * α * N)) ≤ (shellsortSwaps N σ L : ℝ) :=
  le_trans (minSwapSortLen_ge_potential_bound_of_gt hL r x₀ α hx₀ hα happrox σ)
    (Nat.cast_le.mpr (minSwapSortLen_le_shellsortSwaps N σ hL))

/-- **Theorem 1** (`main.tex:55-61`): for any `N`, strictly decreasing gap sequence `L`, and real
numbers `r`, `x₀ > 0`, `α ≥ 0` such that `‖sr‖ ≤ α` for all `s ∈ L` with `s ≥ x₀`, every
permutation `σ` of `1, ..., N` satisfies
`T(N, σ, L) ≥ |p(N, σ, z) - p(N, id, z)| / (2 (x₀ + π α N))` where `z = exp (2π i r)`. -/
public theorem theorem_one {N : ℕ} {L : List ℕ}
    (hL : IsGapSeq L) (r x₀ α : ℝ) (hx₀ : 0 < x₀) (hα : 0 ≤ α)
    (happrox : ∀ s ∈ L, x₀ ≤ (s : ℝ) → distToInt ((s : ℝ) * r) ≤ α)
    (σ : Equiv.Perm (Fin N)) :
    ‖permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I)) -
      permPotential N 1 (Complex.exp (2 * Real.pi * r * Complex.I))‖ /
        (2 * (x₀ + Real.pi * α * N)) ≤ (shellsortSwaps N σ L : ℝ) :=
  theorem_one_of_gt hL r x₀ α hx₀ hα (fun s hs hgt ↦ happrox s hs (le_of_lt hgt)) σ

/-! ### Rearrangement Identity and Lemma 1 (`main.tex:118-120`) -/

private theorem two_mul_monotone_rearrangement_diff {n : ℕ} (b : Fin n → ℝ) (hb : Monotone b) :
    2 * (∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * b k -
      ∑ k : Fin n, ((n - k.1 : ℕ) : ℝ) * b k) =
      ∑ j : Fin n, ∑ k : Fin n, |b k - b j| := by
  have hpair : ∀ j k : Fin n, |b k - b j| =
      if j < k then b k - b j else if k < j then b j - b k else 0 := by
    intro j k
    split_ifs with h1 h2
    · exact abs_of_nonneg (sub_nonneg.mpr (hb (le_of_lt h1)))
    · rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (hb (le_of_lt h2)))
    · have : j = k := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst this; simp
  have hsum_split : ∑ j : Fin n, ∑ k : Fin n, |b k - b j| =
      ∑ j : Fin n, ∑ k : Fin n, (if j < k then b k - b j else 0) +
      ∑ j : Fin n, ∑ k : Fin n, (if k < j then b j - b k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [hpair]
    split_ifs with h1 h2
    · exfalso; exact lt_asymm h1 h2
    · ring
    · ring
    · ring
  have hsymm : ∑ j : Fin n, ∑ k : Fin n, (if k < j then b j - b k else 0) =
      ∑ j : Fin n, ∑ k : Fin n, (if j < k then b k - b j else 0) := by
    rw [Finset.sum_comm]
  rw [hsum_split, hsymm, ← two_mul]
  congr 1
  have h1 : ∑ j : Fin n, ∑ k : Fin n, (if j < k then b k - b j else 0) =
      ∑ j : Fin n, ∑ k : Fin n, (if j < k then b k else 0) -
      ∑ j : Fin n, ∑ k : Fin n, (if j < k then b j else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    split_ifs <;> ring
  rw [h1]
  have ha : ∑ j : Fin n, ∑ k : Fin n, (if j < k then b k else 0) =
      ∑ k : Fin n, (k.1 : ℝ) * b k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun j : Fin n ↦ j < k)).card = k.1 := by
      have : Finset.univ.filter (fun j : Fin n ↦ j < k) = Finset.Iio k := by
        ext j; simp
      rw [this, Fin.card_Iio]
    rw [hcard]
  have hb_sum : ∑ j : Fin n, ∑ k : Fin n, (if j < k then b j else 0) =
      ∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℝ) * b j := by
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun k : Fin n ↦ j < k)).card = n - 1 - j.1 := by
      have : Finset.univ.filter (fun k : Fin n ↦ j < k) = Finset.Ioi j := by
        ext k; simp
      rw [this, Fin.card_Ioi]
    rw [hcard]
  rw [ha, hb_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hk : k.1 < n := k.2
  have hcast1 : ((n - k.1 : ℕ) : ℝ) = (n : ℝ) - (k.1 : ℝ) := Nat.cast_sub (le_of_lt hk)
  have hcast2 : ((n - 1 - k.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (k.1 : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast1, hcast2]
  push_cast
  ring

private theorem exists_perm_real_weighted_sum_ge {n : ℕ} (a : Fin n → ℝ) :
    ∃ ω : Equiv.Perm (Fin n),
      (n : ℝ) * (∑ i : Fin n, |a i|) / 6 ≤ |∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℝ) * a i| := by
  set π : Equiv.Perm (Fin n) := Tuple.sort a
  set b : Fin n → ℝ := a ∘ π
  have hb : Monotone b := Tuple.monotone_sort a
  set ω₁ : Equiv.Perm (Fin n) := π⁻¹
  set ω₂ : Equiv.Perm (Fin n) := Fin.revPerm * π⁻¹
  set S₁ : ℝ := ∑ k : Fin n, ((k.1 + 1 : ℕ) : ℝ) * b k
  set S₂ : ℝ := ∑ k : Fin n, ((n - k.1 : ℕ) : ℝ) * b k
  have hS₁ : ∑ i : Fin n, (((ω₁ i).1 + 1 : ℕ) : ℝ) * a i = S₁ := by
    refine Fintype.sum_equiv π⁻¹ _ _ (fun i ↦ ?_)
    simp [ω₁, b, Function.comp_apply]
  have hS₂ : ∑ i : Fin n, (((ω₂ i).1 + 1 : ℕ) : ℝ) * a i = S₂ := by
    refine Fintype.sum_equiv π⁻¹ _ _ (fun i ↦ ?_)
    have hrev : ((ω₂ i).1 + 1 : ℕ) = n - (π⁻¹ i).1 := by
      simp only [ω₂, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
      have := (π⁻¹ i).2
      omega
    simp [hrev, b, Function.comp_apply]
  have hadd : S₁ + S₂ = ((n + 1 : ℕ) : ℝ) * ∑ k : Fin n, b k := by
    simp only [S₁, S₂, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hk : k.1 < n := k.2
    rw [Nat.cast_sub (le_of_lt hk)]
    push_cast
    ring
  have hdiff : 2 * (S₁ - S₂) = ∑ j : Fin n, ∑ k : Fin n, |b k - b j| :=
    two_mul_monotone_rearrangement_diff b hb
  have hpoint : ∀ j : Fin n,
      (n : ℝ) * |b j| ≤ |∑ k : Fin n, b k| + ∑ k : Fin n, |b k - b j| := by
    intro j
    have hid : (n : ℝ) * b j = (∑ k : Fin n, b k) - ∑ k : Fin n, (b k - b j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    calc (n : ℝ) * |b j| = |(n : ℝ) * b j| := by rw [abs_mul, Nat.abs_cast]
      _ = |(∑ k : Fin n, b k) - ∑ k : Fin n, (b k - b j)| := by rw [hid]
      _ ≤ |∑ k : Fin n, b k| + |∑ k : Fin n, (b k - b j)| := abs_sub _ _
      _ ≤ |∑ k : Fin n, b k| + ∑ k : Fin n, |b k - b j| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
  have htot : (n : ℝ) * ∑ j : Fin n, |b j| ≤ 3 * (|S₁| + |S₂|) := by
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) ↦ hpoint j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← hdiff] at hsum
    have hadd_le : (n : ℝ) * |∑ k : Fin n, b k| ≤ |S₁ + S₂| := by
      rw [hadd, abs_mul, Nat.abs_cast]
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have htri1 : |S₁ + S₂| ≤ |S₁| + |S₂| := abs_add_le S₁ S₂
    have htri2 : S₁ - S₂ ≤ |S₁| + |S₂| := le_trans (le_abs_self _) (abs_sub S₁ S₂)
    linarith
  have hsum_eq : ∑ j : Fin n, |b j| = ∑ i : Fin n, |a i| :=
    Fintype.sum_equiv π (fun j ↦ |b j|) (fun i ↦ |a i|) (fun _ ↦ rfl)
  rw [hsum_eq] at htot
  rcases le_total |S₁| |S₂| with hle | hle
  · refine ⟨ω₂, ?_⟩
    rw [hS₂]
    linarith
  · refine ⟨ω₁, ?_⟩
    rw [hS₁]
    linarith

/-- **Lemma 1** (`main.tex:118-120`): there exists an absolute constant `c₀ > 0` (explicitly
`c₀ = 1 / 12`) such that for any `n` unit complex numbers `z₁, ..., zₙ`, there exists a
permutation `ω` of `1, ..., n` with `|∑_{i=1}^n ω(i) zᵢ| ≥ c₀ n²`. -/
public theorem lemma_one :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n : ℕ) (z : Fin n → ℂ), (∀ i, ‖z i‖ = 1) →
      ∃ ω : Equiv.Perm (Fin n),
        c₀ * (n : ℝ) ^ 2 ≤ ‖∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℂ) * z i‖ := by
  refine ⟨1 / 12, by norm_num, fun n z hz ↦ ?_⟩
  have hre_im : ∀ i : Fin n, 1 ≤ |(z i).re| + |(z i).im| := by
    intro i
    have hsq : (z i).re ^ 2 + (z i).im ^ 2 = 1 := by
      have h1 := Complex.sq_norm (z i)
      rw [hz i, one_pow, Complex.normSq_apply] at h1
      linarith
    have hnonneg : 0 ≤ |(z i).re| + |(z i).im| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [sq_abs (z i).re, sq_abs (z i).im, abs_nonneg (z i).re, abs_nonneg (z i).im]
  have hsum : (n : ℝ) ≤ (∑ i : Fin n, |(z i).re|) + ∑ i : Fin n, |(z i).im| := by
    rw [← Finset.sum_add_distrib]
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin n, (|(z i).re| + |(z i).im|) := Finset.sum_le_sum (fun i _ ↦ hre_im i)
  by_cases hre : (n : ℝ) / 2 ≤ ∑ i : Fin n, |(z i).re|
  · obtain ⟨ω, hω⟩ := exists_perm_real_weighted_sum_ge (fun i ↦ (z i).re)
    refine ⟨ω, ?_⟩
    have hbound : |∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℝ) * (z i).re| ≤
        ‖∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℂ) * z i‖ := by
      have hre_sum : (∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℂ) * z i).re =
          ∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℝ) * (z i).re := by
        simp [Complex.re_sum, Complex.mul_re]
      rw [← hre_sum]
      exact Complex.abs_re_le_norm _
    have hsq : (1 / 12 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * (∑ i : Fin n, |(z i).re|) / 6 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    linarith
  · have him : (n : ℝ) / 2 ≤ ∑ i : Fin n, |(z i).im| := by linarith
    obtain ⟨ω, hω⟩ := exists_perm_real_weighted_sum_ge (fun i ↦ (z i).im)
    refine ⟨ω, ?_⟩
    have hbound : |∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℝ) * (z i).im| ≤
        ‖∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℂ) * z i‖ := by
      have him_sum : (∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℂ) * z i).im =
          ∑ i : Fin n, (((ω i).1 + 1 : ℕ) : ℝ) * (z i).im := by
        simp [Complex.im_sum, Complex.mul_im]
      rw [← him_sum]
      exact Complex.abs_im_le_norm _
    have hsq : (1 / 12 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * (∑ i : Fin n, |(z i).im|) / 6 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    linarith

/-! ### Potential Separation (`main.tex:140`) and Corollary 1 (`main.tex:143-148`) -/

private theorem double_sum_sq_norm_sub_eq {N : ℕ} (w : Fin N → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    ∑ i : Fin N, ∑ j : Fin N, ‖w i - w j‖ ^ 2 =
      2 * (N : ℝ) ^ 2 - 2 * ‖∑ i : Fin N, w i‖ ^ 2 := by
  have hterm : ∀ i j : Fin N, ‖w i - w j‖ ^ 2 =
      2 - 2 * ((w i).re * (w j).re + (w i).im * (w j).im) := by
    intro i j
    have hi : (w i).re ^ 2 + (w i).im ^ 2 = 1 := by
      have h1 := Complex.sq_norm (w i)
      rw [hw i, one_pow, Complex.normSq_apply] at h1
      linarith
    have hj : (w j).re ^ 2 + (w j).im ^ 2 = 1 := by
      have h1 := Complex.sq_norm (w j)
      rw [hw j, one_pow, Complex.normSq_apply] at h1
      linarith
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  simp_rw [hterm]
  have hre : (∑ i : Fin N, w i).re = ∑ i : Fin N, (w i).re := by simp [Complex.re_sum]
  have him : (∑ i : Fin N, w i).im = ∑ i : Fin N, (w i).im := by simp [Complex.im_sum]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib]
  ring

private theorem norm_geom_sum_le {N : ℕ} {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ‖∑ i : Fin N, z ^ (i.1 + 1)‖ ≤ 2 / ‖z - 1‖ := by
  have hgeom : (z - 1) * ∑ i : Fin N, z ^ (i.1 + 1) = z * (z ^ N - 1) := by
    have hfin : ∑ i : Fin N, z ^ (i.1 + 1) = z * ∑ k ∈ Finset.range N, z ^ k := by
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ z ^ (k + 1))]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [pow_succ']
    rw [hfin, mul_left_comm, mul_comm (z - 1), geom_sum_mul]
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
  rw [le_div_iff₀ hpos]
  calc ‖∑ i : Fin N, z ^ (i.1 + 1)‖ * ‖z - 1‖
      = ‖(z - 1) * ∑ i : Fin N, z ^ (i.1 + 1)‖ := by rw [norm_mul, mul_comm]
    _ = ‖z * (z ^ N - 1)‖ := by rw [hgeom]
    _ = ‖z‖ * ‖z ^ N - 1‖ := norm_mul _ _
    _ = ‖z ^ N - 1‖ := by rw [hz, one_mul]
    _ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

private theorem exists_perm_diff_of_real_spread {N : ℕ} (z : ℂ) (a : Fin N → ℝ)
    (hproj : ∀ (σ₁ σ₂ : Equiv.Perm (Fin N)),
      |∑ i : Fin N, (((σ₁ i).1 + 1 : ℕ) : ℝ) * a i -
        ∑ i : Fin N, (((σ₂ i).1 + 1 : ℕ) : ℝ) * a i| ≤
        ‖permPotential N σ₁ z - permPotential N σ₂ z‖) :
    ∃ σ : Equiv.Perm (Fin N),
      (∑ i : Fin N, ∑ j : Fin N, |a i - a j|) / 4 ≤
        ‖permPotential N σ z - permPotential N 1 z‖ := by
  set π : Equiv.Perm (Fin N) := Tuple.sort a
  set b : Fin N → ℝ := a ∘ π
  have hb : Monotone b := Tuple.monotone_sort a
  set ω₁ : Equiv.Perm (Fin N) := π⁻¹
  set ω₂ : Equiv.Perm (Fin N) := Fin.revPerm * π⁻¹
  have hS₁ : ∑ i : Fin N, (((ω₁ i).1 + 1 : ℕ) : ℝ) * a i =
      ∑ k : Fin N, ((k.1 + 1 : ℕ) : ℝ) * b k :=
    Fintype.sum_equiv π⁻¹ _ _ (fun i ↦ by simp [ω₁, b, Function.comp_apply])
  have hS₂ : ∑ i : Fin N, (((ω₂ i).1 + 1 : ℕ) : ℝ) * a i =
      ∑ k : Fin N, ((N - k.1 : ℕ) : ℝ) * b k := by
    refine Fintype.sum_equiv π⁻¹ _ _ (fun i ↦ ?_)
    have hrev : ((ω₂ i).1 + 1 : ℕ) = N - (π⁻¹ i).1 := by
      simp only [ω₂, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
      have := (π⁻¹ i).2
      omega
    simp [hrev, b, Function.comp_apply]
  have hdiff := two_mul_monotone_rearrangement_diff b hb
  have hspread_eq : ∑ j : Fin N, ∑ k : Fin N, |b k - b j| =
      ∑ i : Fin N, ∑ j : Fin N, |a i - a j| := by
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv π _ _ (fun k ↦ ?_)
    exact Fintype.sum_equiv π _ _ (fun j ↦ rfl)
  have hnonneg : 0 ≤ ∑ j : Fin N, ∑ k : Fin N, |b k - b j| :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
  have hgap : (∑ i : Fin N, ∑ j : Fin N, |a i - a j|) / 2 ≤
      ‖permPotential N ω₁ z - permPotential N ω₂ z‖ := by
    have h1 := hproj ω₁ ω₂
    rw [hS₁, hS₂] at h1
    have h2 : (∑ i : Fin N, ∑ j : Fin N, |a i - a j|) / 2 =
        ∑ k : Fin N, ((k.1 + 1 : ℕ) : ℝ) * b k - ∑ k : Fin N, ((N - k.1 : ℕ) : ℝ) * b k := by
      linarith [hdiff, hspread_eq]
    rw [h2]
    exact le_trans (le_abs_self _) h1
  have htri : ‖permPotential N ω₁ z - permPotential N ω₂ z‖ ≤
      ‖permPotential N ω₁ z - permPotential N 1 z‖ +
      ‖permPotential N ω₂ z - permPotential N 1 z‖ := by
    have heq : permPotential N ω₁ z - permPotential N ω₂ z =
        (permPotential N ω₁ z - permPotential N 1 z) -
        (permPotential N ω₂ z - permPotential N 1 z) := by ring
    rw [heq]
    exact norm_sub_le _ _
  rcases le_total ‖permPotential N ω₁ z - permPotential N 1 z‖
      ‖permPotential N ω₂ z - permPotential N 1 z‖ with hle | hle
  · exact ⟨ω₂, by linarith⟩
  · exact ⟨ω₁, by linarith⟩

/-- Potential-separation estimate (`main.tex:140`): for any `N > 1` and any real `r` with
`‖r‖ ≥ 1 / N`, letting `z = exp (2π i r)`, there exists a permutation `σ` of `Fin N` with
`|p(N, σ, z) - p(N, id, z)| ≥ (3 / 32) N²`. -/
public theorem exists_perm_potential_diff_ge {N : ℕ} (hN : 1 < N) {r : ℝ}
    (hr : (1 : ℝ) / N ≤ distToInt r) :
    ∃ σ : Equiv.Perm (Fin N),
      (3 / 32 : ℝ) * (N : ℝ) ^ 2 ≤
        ‖permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I)) -
          permPotential N 1 (Complex.exp (2 * Real.pi * r * Complex.I))‖ := by
  set z : ℂ := Complex.exp (2 * Real.pi * r * Complex.I)
  have hz : ‖z‖ = 1 := norm_exp_two_pi_I r
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hchord : 4 / (N : ℝ) ≤ ‖z - 1‖ := by
    have h4 := four_mul_distToInt_le_norm_exp_sub_one r
    have h1 : 4 / (N : ℝ) ≤ 4 * distToInt r := by
      calc 4 / (N : ℝ) = 4 * ((1 : ℝ) / N) := by ring
        _ ≤ 4 * distToInt r := mul_le_mul_of_nonneg_left hr (by norm_num)
    exact le_trans h1 h4
  have hz1 : z ≠ 1 := by
    intro heq
    rw [heq, sub_self, norm_zero] at hchord
    have : (0 : ℝ) < 4 / (N : ℝ) := by positivity
    linarith
  have hgeom : ‖∑ i : Fin N, z ^ (i.1 + 1)‖ ≤ (N : ℝ) / 2 := by
    have h1 := norm_geom_sum_le (N := N) hz hz1
    have h2 : 2 / ‖z - 1‖ ≤ (N : ℝ) / 2 := by
      have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
      rw [div_le_iff₀ hpos]
      have : 4 / (N : ℝ) * ((N : ℝ) / 2) = 2 := by field_simp [hNpos.ne']; ring
      nlinarith
    exact le_trans h1 h2
  set w : Fin N → ℂ := fun i ↦ z ^ (i.1 + 1)
  have hw : ∀ i, ‖w i‖ = 1 := fun i ↦ by simp [w, norm_pow, hz]
  have hsq_sum : (3 / 2 : ℝ) * (N : ℝ) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖w i - w j‖ ^ 2 := by
    rw [double_sum_sq_norm_sub_eq w hw]
    have hnorm_nonneg : 0 ≤ ‖∑ i : Fin N, w i‖ := norm_nonneg _
    nlinarith
  have hlin_sum : (3 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖w i - w j‖ := by
    have hle : ∑ i : Fin N, ∑ j : Fin N, ‖w i - w j‖ ^ 2 ≤
        2 * ∑ i : Fin N, ∑ j : Fin N, ‖w i - w j‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ ↦ ?_)
      have h2 : ‖w i - w j‖ ≤ 2 := by
        calc ‖w i - w j‖ ≤ ‖w i‖ + ‖w j‖ := norm_sub_le _ _
          _ = 2 := by rw [hw i, hw j]; norm_num
      nlinarith [norm_nonneg (w i - w j)]
    linarith
  have hre_im_sum : ∑ i : Fin N, ∑ j : Fin N, ‖w i - w j‖ ≤
      (∑ i : Fin N, ∑ j : Fin N, |(w i).re - (w j).re|) +
      (∑ i : Fin N, ∑ j : Fin N, |(w i).im - (w j).im|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ ↦ ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    have hsq : ‖w i - w j‖ ^ 2 ≤ (|(w i).re - (w j).re| + |(w i).im - (w j).im|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      nlinarith [sq_abs ((w i).re - (w j).re), sq_abs ((w i).im - (w j).im),
        abs_nonneg ((w i).re - (w j).re), abs_nonneg ((w i).im - (w j).im)]
    nlinarith [norm_nonneg (w i - w j),
      add_nonneg (abs_nonneg ((w i).re - (w j).re)) (abs_nonneg ((w i).im - (w j).im))]
  by_cases hre : (3 / 8 : ℝ) * (N : ℝ) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, |(w i).re - (w j).re|
  · obtain ⟨σ, hσ⟩ := exists_perm_diff_of_real_spread z (fun i ↦ (w i).re) (fun σ₁ σ₂ ↦ by
      have heq : (permPotential N σ₁ z - permPotential N σ₂ z).re =
          ∑ i : Fin N, (((σ₁ i).1 + 1 : ℕ) : ℝ) * (w i).re -
            ∑ i : Fin N, (((σ₂ i).1 + 1 : ℕ) : ℝ) * (w i).re := by
        rw [Complex.sub_re, permPotential_re, permPotential_re]
      rw [← heq]
      exact Complex.abs_re_le_norm _)
    exact ⟨σ, by linarith⟩
  · have him : (3 / 8 : ℝ) * (N : ℝ) ^ 2 ≤ ∑ i : Fin N, ∑ j : Fin N, |(w i).im - (w j).im| := by
      linarith
    obtain ⟨σ, hσ⟩ := exists_perm_diff_of_real_spread z (fun i ↦ (w i).im) (fun σ₁ σ₂ ↦ by
      have heq : (permPotential N σ₁ z - permPotential N σ₂ z).im =
          ∑ i : Fin N, (((σ₁ i).1 + 1 : ℕ) : ℝ) * (w i).im -
            ∑ i : Fin N, (((σ₂ i).1 + 1 : ℕ) : ℝ) * (w i).im := by
        rw [Complex.sub_im, permPotential_im, permPotential_im]
      rw [← heq]
      exact Complex.abs_im_le_norm _)
    exact ⟨σ, by linarith⟩

/-- **Corollary 1** (`main.tex:143-148`): there is a universal constant `C₀ > 0` (explicitly
`C₀ = 3 / 32`) such that for any `N > 1`, strictly decreasing gap sequence `L`, and real numbers
`r` with `‖r‖ ≥ 1 / N`, `x₀ > 0`, `α ≥ 0` satisfying `‖sr‖ ≤ α` for all `s ∈ L` with `s ≥ x₀`,
there exists a permutation `σ` of `1, ..., N` with
`T(N, σ, L) ≥ C₀ N² / (2 (x₀ + π α N))`. -/
public theorem corollary_one :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ), 1 < N → ∀ (L : List ℕ), IsGapSeq L →
      ∀ (r x₀ α : ℝ), (1 : ℝ) / N ≤ distToInt r → 0 < x₀ → 0 ≤ α →
        (∀ s ∈ L, x₀ ≤ (s : ℝ) → distToInt ((s : ℝ) * r) ≤ α) →
        ∃ σ : Equiv.Perm (Fin N),
          C₀ * (N : ℝ) ^ 2 / (2 * (x₀ + Real.pi * α * N)) ≤ (shellsortSwaps N σ L : ℝ) := by
  refine ⟨3 / 32, by norm_num, fun N hN L hL r x₀ α hr hx₀ hα happrox ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_perm_potential_diff_ge hN hr
  refine ⟨σ, ?_⟩
  have hthm := theorem_one hL r x₀ α hx₀ hα happrox σ
  have hdenom : 0 < 2 * (x₀ + Real.pi * α * N) := by positivity
  exact le_trans (div_le_div_of_nonneg_right hσ hdenom.le) hthm

end Papers.arxiv_2607_08997

end
