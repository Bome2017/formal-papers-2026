module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Prime-Exponent
   Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers",
   arXiv:2608.17045, https://arxiv.org/abs/2608.17045. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2608_17045.RecordBox
public import Papers.arxiv_2608_17045.Scheduling
public import Papers.arxiv_2608_17045.TwoDeletion

import Mathlib.Tactic.Linarith

/-!
# Compensated Deletion Matching for Support-Loss Transitions

This module formalizes the compensated deletion-matching theorem for consecutive highly composite
transitions of arbitrary deletion count from Subsection 6.4 of
Marco Mantovanelli, *Prime-Exponent Transition Geometry and Divisor Barriers Between Consecutive
Highly Composite Numbers* (`arXiv:2608.17045`), under standard Lean axioms.

## Main declarations

- `powPrimeList`, `CompensatedMatching`, `CompensatedMatching.stageInsertionChain`,
  `CompensatedMatching.buildMatchingTail`, `CompensatedMatching.schedule`,
  `CompensatedMatching.fullPath`.
- `compensated_deletion_matching`, `compensated_deletion_matching_unique_vanishing`,
  `compensated_deletion_matching_of_lt`.
- `exampleCompensatedMatching` (concrete `k = 2` intended-domain instantiation on the consecutive
  highly composite transition `64,250,746,560 → 73,329,656,400`).

## Source correspondence

Subsection 6.4 of
`hcn_transition_geometry.tex`:
- `\label{thm:compensated-matching}`, `\label{eq:matching-equality}`:
  `CompensatedMatching`, `CompensatedMatching.schedule`, `CompensatedMatching.fullPath`,
  `compensated_deletion_matching`, `compensated_deletion_matching_unique_vanishing`,
  `compensated_deletion_matching_of_lt`, `exampleCompensatedMatching`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### Prime-Power Insertion Chains -/

/-- The `k`-step prime-insertion chain `[u * q, u * q ^ 2, ..., u * q ^ k]` starting after `u`. -/
def powPrimeList : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | u, q, k + 1 => (u * q) :: powPrimeList (u * q) q k

/-- Base-case equation for `powPrimeList` at `k = 0`. -/
@[simp, grind =] theorem powPrimeList_zero (u q : ℕ) : powPrimeList u q 0 = [] := rfl

/-- Step equation for `powPrimeList` at `k + 1`. -/
@[simp, grind =] theorem powPrimeList_succ (u q k : ℕ) :
    powPrimeList u q (k + 1) = (u * q) :: powPrimeList (u * q) q k := rfl

private lemma powPrimeList_props {u q k : ℕ} (hu : 0 < u) (hq : q.Prime) :
    (powPrimeList u q k).length = k ∧
      (∀ z ∈ powPrimeList u q k, u < z ∧ z ≤ u * q ^ k ∧ u.divisors.card ≤ z.divisors.card) ∧
      (u :: powPrimeList u q k).IsChain IsPrimeStep ∧
      (u :: powPrimeList u q k).getLast (List.cons_ne_nil _ _) = u * q ^ k := by
  induction k generalizing u with
  | zero => simp [powPrimeList]
  | succ k ih =>
    have huq : 0 < u * q := mul_pos hu hq.pos
    have hu_lt_uq : u < u * q := lt_mul_of_one_lt_right hu hq.one_lt
    have hdiv_uq : u.divisors.card ≤ (u * q).divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd huq.ne' (dvd_mul_right u q))
    obtain ⟨hlen, hmem, hch, hlast⟩ := ih huq
    refine ⟨by simp [powPrimeList, hlen], fun z hz ↦ ?_, ?_, ?_⟩
    · simp only [powPrimeList, List.mem_cons] at hz
      rcases hz with rfl | hz_tl
      · refine ⟨hu_lt_uq, ?_, hdiv_uq⟩
        calc u * q = u * q ^ 1 := by ring
          _ ≤ u * q ^ (k + 1) :=
            Nat.mul_le_mul_left u (Nat.pow_le_pow_right hq.pos (by omega))
      · obtain ⟨hz1, hz2, hz3⟩ := hmem z hz_tl
        refine ⟨hu_lt_uq.trans hz1, ?_, hdiv_uq.trans hz3⟩
        calc z ≤ u * q * q ^ k := hz2
          _ = u * q ^ (k + 1) := by ring
    · simp only [powPrimeList]
      exact List.isChain_cons_cons.mpr ⟨⟨hu, huq, q, hq, Or.inl rfl⟩, hch⟩
    · simp only [powPrimeList]
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
      calc (u * q :: powPrimeList (u * q) q k).getLast _ = u * q * q ^ k := hlast
        _ = u * q ^ (k + 1) := by ring

private lemma dvd_and_card_divisors_mul_pow {u q k : ℕ} (hu : 0 < u) (hq : q.Prime) :
    u ∣ u * q ^ k ∧ (u * q ^ k).divisors.card =
      u.divisors.card * (u.factorization q + k + 1) / (u.factorization q + 1) ∧
      (u * q ^ k).divisors.card * (u.factorization q + 1) =
        u.divisors.card * (u.factorization q + k + 1) := by
  have hmul : (u * q ^ k).divisors.card * (u.factorization q + 1) =
      u.divisors.card * (u.factorization q + k + 1) := by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      have huq : 0 < u * q := mul_pos hu hq.pos
      have huq_f : (u * q).factorization q = u.factorization q + 1 := by
        rw [Nat.factorization_mul hu.ne' hq.ne_zero, hq.factorization, Finsupp.coe_add,
          Pi.add_apply, Finsupp.single_eq_same]
      have h1 := ih huq
      rw [huq_f] at h1
      have h2 := card_divisors_mul_prime hu.ne' hq
      have hmul_eq : u * q ^ (k + 1) = (u * q) * q ^ k := by ring
      rw [hmul_eq]
      have hpos_f : 0 < u.factorization q + 2 := Nat.succ_pos _
      apply Nat.eq_of_mul_eq_mul_right hpos_f
      calc (u * q * q ^ k).divisors.card * (u.factorization q + 1) * (u.factorization q + 2)
          = ((u * q * q ^ k).divisors.card * (u.factorization q + 1 + 1)) *
              (u.factorization q + 1) := by ring
        _ = (u * q).divisors.card * (u.factorization q + 1 + k + 1) *
              (u.factorization q + 1) := by rw [h1]
        _ = ((u * q).divisors.card * (u.factorization q + 1)) *
              (u.factorization q + (k + 1) + 1) := by ring
        _ = u.divisors.card * (u.factorization q + 2) * (u.factorization q + (k + 1) + 1) := by
          rw [h2]
        _ = u.divisors.card * (u.factorization q + (k + 1) + 1) * (u.factorization q + 2) := by
          ring
  refine ⟨dvd_mul_right u (q ^ k), ?_, hmul⟩
  rw [← hmul, Nat.mul_div_cancel _ (Nat.succ_pos _)]

private lemma geodesicLength_eq_add_of_between {m u n : ℕ}
    (hbetween : ∀ p : ℕ,
      (m.factorization p ≤ u.factorization p ∧ u.factorization p ≤ n.factorization p) ∨
      (n.factorization p ≤ u.factorization p ∧ u.factorization p ≤ m.factorization p)) :
    geodesicLength m u + geodesicLength u n = geodesicLength m n := by
  set S : Finset ℕ := m.primeFactors ∪ u.primeFactors ∪ n.primeFactors
  have hS_mu : m.primeFactors ∪ u.primeFactors ⊆ S := Finset.subset_union_left
  have hS_un : u.primeFactors ∪ n.primeFactors ⊆ S := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpu | hpn
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpu)
    · exact Finset.mem_union_right _ hpn
  have hS_mn : m.primeFactors ∪ n.primeFactors ⊆ S := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpm | hpn
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hpm)
    · exact Finset.mem_union_right _ hpn
  rw [geodesicLength_eq_sum_dist_of_subset hS_mu, geodesicLength_eq_sum_dist_of_subset hS_un,
    geodesicLength_eq_sum_dist_of_subset hS_mn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases hbetween p with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Nat.dist] <;> omega

/-! ### Compensated Deletion-Matching Schedule -/

/-- A compensated deletion-matching schedule for a support-loss transition `H → H'` losing the
exponent-one support prime `r` with `k` remaining required deletions:
- each stage `i : Fin k` deletes `(p i, A i)` and matches it injectively to `(q i, j i)`;
- `(p i, A i)` enumerates `(primeLayers H \ primeLayers H').erase (r, 1)` in stack-admissible
  order (`i₁ < i₂ → p i₁ = p i₂ → A i₂ < A i₁`);
- `(q i, j i)` lies in `primeLayers H' \ primeLayers H`;
- starting from `xSeq 0 = H / r`, each stage inserts prerequisite layers up to `(q i, j i)` to
  reach `ySeq i ≤ H` and deletes `p i` to reach `xSeq i.succ`, satisfying prerequisite
  disjointness and `j i ≤ A i`. -/
structure CompensatedMatching (H H' r k : ℕ) where
  /-- Prime deleted at stage `i`. -/
  p : Fin k → ℕ
  /-- Exponent level deleted at stage `i`. -/
  A : Fin k → ℕ
  /-- Compensating prime inserted at stage `i`. -/
  q : Fin k → ℕ
  /-- Target exponent level inserted at stage `i`. -/
  j : Fin k → ℕ
  /-- Each deleted coordinate `p i` is prime. -/
  hp_prime : ∀ i : Fin k, (p i).Prime
  /-- Each compensating coordinate `q i` is prime. -/
  hq_prime : ∀ i : Fin k, (q i).Prime
  /-- Each deleted level `A i` is at least `1`. -/
  hA_pos : ∀ i : Fin k, 1 ≤ A i
  /-- Deletions at the same prime occur in strictly decreasing exponent order. -/
  hA_stack : ∀ i₁ i₂ : Fin k, i₁ < i₂ → p i₁ = p i₂ → A i₂ < A i₁
  /-- The listed deletion layers are pairwise distinct. -/
  hdel_nodup : (List.ofFn fun i : Fin k ↦ (p i, A i)).Nodup
  /-- The listed deletion layers exhaust all required deletions except `(r, 1)`. -/
  hdel_set : (List.ofFn fun i : Fin k ↦ (p i, A i)).toFinset =
    (primeLayers H \ primeLayers H').erase (r, 1)
  /-- The matched insertion layers `(q i, j i)` are pairwise distinct. -/
  hins_inj : Function.Injective fun i : Fin k ↦ (q i, j i)
  /-- Every matched insertion layer `(q i, j i)` is a required target insertion layer. -/
  hins_req : ∀ i : Fin k, (q i, j i) ∈ primeLayers H' \ primeLayers H
  /-- Post-deletion stage states `x_0, x_1, ..., x_k`. -/
  xSeq : Fin (k + 1) → ℕ
  /-- Initial state `x_0 = H / r` after deleting `(r, 1)`. -/
  hx0 : xSeq 0 = H / r
  /-- Post-insertion stage states `y_0, ..., y_{k-1}`. -/
  ySeq : Fin k → ℕ
  /-- Stage insertion recurrence `y_i = x_{i-1} * q_i ^ (j_i - e_i)`. -/
  hy_eq : ∀ i : Fin k,
    ySeq i = xSeq i.castSucc * q i ^ (j i - (xSeq i.castSucc).factorization (q i))
  /-- Stage deletion recurrence `x_i = y_i / p_i`. -/
  hx_succ : ∀ i : Fin k, xSeq i.succ = ySeq i / p i
  /-- At stage `i`, the current `q_i`-exponent is strictly below `j_i`. -/
  he_lt : ∀ i : Fin k, (xSeq i.castSucc).factorization (q i) < j i
  /-- Prerequisite disjointness: no prerequisite layer of stage `i` is matched at a later stage. -/
  hprereq_disj : ∀ i h : Fin k, i < h →
    q i = q h → ¬ ((xSeq i.castSucc).factorization (q i) < j h ∧ j h < j i)
  /-- Ceiling admissibility of every post-insertion state `y_i ≤ H`. -/
  hy_le : ∀ i : Fin k, ySeq i ≤ H
  /-- Level domination `j_i ≤ A_i` ensuring divisor compensation at stage `i`. -/
  hj_le_A : ∀ i : Fin k, j i ≤ A i

private lemma CompensatedMatching.mem_del_layers {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) (i : Fin k) :
    (M.p i, M.A i) ∈ (primeLayers H \ primeLayers H').erase (r, 1) := by
  rw [← M.hdel_set, List.mem_toFinset, List.mem_ofFn]
  exact ⟨i, rfl⟩

private lemma CompensatedMatching.del_ne_r {H H' r k : ℕ}
    (hr_one : H.factorization r = 1) (M : CompensatedMatching H H' r k) (i : Fin k) :
    M.p i ≠ r := by
  intro hri
  have hi_mem := M.mem_del_layers i
  rw [Finset.mem_erase, Finset.mem_sdiff, mem_primeLayers_iff] at hi_mem
  dsimp only at hi_mem
  rw [hri] at hi_mem
  obtain ⟨hne, ⟨_, _, hA1, hA_le⟩, _⟩ := hi_mem
  have hA_eq1 : M.A i = 1 := by omega
  exact hne (Prod.ext rfl hA_eq1)

private lemma CompensatedMatching.del_factorization_lt {H H' r k : ℕ}
    (h : IsConsecutiveHCN H H') (M : CompensatedMatching H H' r k) (i : Fin k) :
    H'.factorization (M.p i) < M.A i ∧ M.A i ≤ H.factorization (M.p i) := by
  have hi_mem := M.mem_del_layers i
  rw [Finset.mem_erase, Finset.mem_sdiff, mem_primeLayers_iff, mem_primeLayers_iff] at hi_mem
  dsimp only at hi_mem
  refine ⟨?_, hi_mem.2.1.2.2.2⟩
  by_contra! hle
  exact hi_mem.2.2 ⟨h.ne_zero_right, M.hp_prime i, hi_mem.2.1.2.2.1, hle⟩

private lemma CompensatedMatching.ins_factorization_lt {H H' r k : ℕ}
    (h : IsConsecutiveHCN H H') (M : CompensatedMatching H H' r k) (i : Fin k) :
    H.factorization (M.q i) < M.j i ∧ M.j i ≤ H'.factorization (M.q i) := by
  have hi_mem := M.hins_req i
  rw [Finset.mem_sdiff, mem_primeLayers_iff, mem_primeLayers_iff] at hi_mem
  dsimp only at hi_mem
  refine ⟨?_, hi_mem.1.2.2.2⟩
  by_contra! hle
  exact hi_mem.2 ⟨h.ne_zero_left, M.hq_prime i, hi_mem.1.2.2.1, hle⟩

private lemma CompensatedMatching.ins_ne_del {H H' r k : ℕ}
    (h : IsConsecutiveHCN H H') (M : CompensatedMatching H H' r k) (i₁ i₂ : Fin k) :
    M.q i₁ ≠ M.p i₂ := by
  intro hqp
  have h1 := M.ins_factorization_lt h i₁
  have h2 := M.del_factorization_lt h i₂
  rw [hqp] at h1
  omega

private lemma CompensatedMatching.ins_ne_r {H H' r k : ℕ}
    (h : IsConsecutiveHCN H H') (hr_zero : H'.factorization r = 0)
    (M : CompensatedMatching H H' r k) (i : Fin k) : M.q i ≠ r := by
  intro hqr
  have h1 := M.ins_factorization_lt h i
  rw [hqr, hr_zero] at h1
  omega

private lemma CompensatedMatching.del_ne_of_le {H H' r k : ℕ}
    (h : IsConsecutiveHCN H H') (M : CompensatedMatching H H' r k) {p : ℕ}
    (hle : H.factorization p ≤ H'.factorization p) (i : Fin k) : M.p i ≠ p := by
  intro hpi
  have h2 := M.del_factorization_lt h i
  rw [hpi] at h2
  omega

private lemma stage_layer_invariants {H H' r k : ℕ} (h : IsConsecutiveHCN H H') (hr : r.Prime)
    (hr_one : H.factorization r = 1) (hr_zero : H'.factorization r = 0)
    (M : CompensatedMatching H H' r k) :
    ∀ t : ℕ, (ht : t ≤ k) →
      let x := M.xSeq ⟨t, Nat.lt_succ_of_le ht⟩
      0 < x ∧ x ≤ H ∧ H.divisors.card ≤ 2 * x.divisors.card ∧
        (∀ i : Fin k, i.1 < t → M.q i ≠ r) ∧
        (∀ p : ℕ, (p = r → x.factorization p = 0) ∧
          (p ≠ r →
            (H'.factorization p < H.factorization p →
              x.factorization p = H'.factorization p +
                ((Finset.univ.filter fun i : Fin k ↦ t ≤ i.1 ∧ M.p i = p).card)) ∧
            (H.factorization p ≤ H'.factorization p →
              H.factorization p ≤ x.factorization p ∧
                x.factorization p ≤ H'.factorization p))) := by
  have hdel_count : ∀ p : ℕ, p ≠ r → H'.factorization p < H.factorization p →
      (Finset.univ.filter fun i : Fin k ↦ M.p i = p).card =
        H.factorization p - H'.factorization p := by
    intro p hpr hlt
    have hbij : (Finset.univ.filter fun i : Fin k ↦ M.p i = p).image (fun i ↦ M.A i) =
        Finset.Icc (H'.factorization p + 1) (H.factorization p) := by
      ext a
      rw [Finset.mem_image, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, rfl⟩
        have hpi := (Finset.mem_filter.mp hi).2
        have hd := M.del_factorization_lt h i
        rw [hpi] at hd
        omega
      · rintro ⟨ha1, ha2⟩
        have hpa_mem : (p, a) ∈ (primeLayers H \ primeLayers H').erase (r, 1) := by
          rw [Finset.mem_erase, Finset.mem_sdiff, mem_primeLayers_iff, mem_primeLayers_iff]
          dsimp only
          have hp_prime : p.Prime := prime_of_factorization_lt hlt
          refine ⟨fun heq ↦ hpr (Prod.mk.inj heq).1,
            ⟨h.ne_zero_left, hp_prime, by omega, ha2⟩,
            fun ⟨_, _, _, hle⟩ ↦ by omega⟩
        rw [← M.hdel_set, List.mem_toFinset, List.mem_ofFn] at hpa_mem
        obtain ⟨i, hi_eq⟩ := hpa_mem
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Prod.mk.inj hi_eq).1⟩,
          (Prod.mk.inj hi_eq).2⟩
    have hinj : Set.InjOn M.A (Finset.univ.filter fun i : Fin k ↦ M.p i = p : Finset (Fin k)) := by
      intro i₁ hi₁ i₂ hi₂ hAeq
      by_contra hne
      have hp1 : M.p i₁ = p := (Finset.mem_filter.mp hi₁).2
      have hp2 : M.p i₂ = p := (Finset.mem_filter.mp hi₂).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hlt'
      · have := M.hA_stack i₁ i₂ hlt' (hp1.trans hp2.symm); omega
      · have := M.hA_stack i₂ i₁ hlt' (hp2.trans hp1.symm); omega
    rw [← Finset.card_image_of_injOn hinj, hbij, Nat.card_Icc]
    omega
  intro t ht
  induction t with
  | zero =>
    have hx0_eq : M.xSeq ⟨0, Nat.lt_succ_of_le ht⟩ = H / r := M.hx0
    have hr_dvd_H : r ∣ H := (hr.dvd_iff_one_le_factorization h.ne_zero_left).mpr (by omega)
    have hx0_mul : (H / r) * r = H := Nat.div_mul_cancel hr_dvd_H
    have hx0_pos : 0 < H / r :=
      Nat.pos_of_ne_zero fun h0 ↦ h.ne_zero_left (by rw [← hx0_mul, h0, zero_mul])
    have hx0_le : H / r ≤ H := Nat.div_le_self H r
    have hx0_r : (H / r).factorization r = 0 := by
      have hf := Nat.factorization_mul hx0_pos.ne' hr.ne_zero
      rw [hx0_mul, hr.factorization] at hf
      have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f r) hf
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hval
      omega
    have hx0_div : H.divisors.card = 2 * (H / r).divisors.card := by
      have hmul := card_divisors_mul_prime hx0_pos.ne' hr
      rw [hx0_mul, hx0_r] at hmul
      linarith
    have hx0_fac : ∀ p : ℕ, p ≠ r → (H / r).factorization p = H.factorization p := fun p hpr ↦ by
      have hf := Nat.factorization_mul hx0_pos.ne' hr.ne_zero
      rw [hx0_mul, hr.factorization] at hf
      have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f p) hf
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hpr, add_zero] at hval
      exact hval.symm
    refine ⟨?_, ?_, ?_, fun i hi ↦ absurd hi (by omega), fun p ↦ ?_⟩
    · exact hx0_eq ▸ hx0_pos
    · exact hx0_eq ▸ hx0_le
    · rw [hx0_eq]; omega
    · refine ⟨fun hpr ↦ ?_, fun hpr ↦ ?_⟩
      · rw [hx0_eq, hpr]; exact hx0_r
      · have hp_fac := hx0_fac p hpr
        refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
        · have hcard := hdel_count p hpr hlt
          have hfilt_eq : (Finset.univ.filter fun i : Fin k ↦ 0 ≤ i.1 ∧ M.p i = p) =
              Finset.univ.filter fun i : Fin k ↦ M.p i = p := by
            ext i; simp
          rw [hx0_eq, hp_fac, hfilt_eq, hcard]; omega
        · rw [hx0_eq, hp_fac]; exact ⟨le_rfl, hle⟩
  | succ t ih =>
    have ht_le : t ≤ k := by omega
    obtain ⟨hx_pos, hx_le, hhalf, hqr_prev, hfac_prev⟩ := ih ht_le
    set i : Fin k := ⟨t, by omega⟩
    have hcast_eq : i.castSucc = ⟨t, Nat.lt_succ_of_le ht_le⟩ := rfl
    have hsucc_eq : M.xSeq ⟨t + 1, Nat.lt_succ_of_le ht⟩ = M.xSeq i.succ := rfl
    have hxi_pos : 0 < M.xSeq i.castSucc := hx_pos
    have hyi_eq : M.ySeq i =
        M.xSeq i.castSucc * M.q i ^ (M.j i - (M.xSeq i.castSucc).factorization (M.q i)) :=
      M.hy_eq i
    have hxi1_eq : M.xSeq i.succ = M.ySeq i / M.p i := M.hx_succ i
    have hyi_pos : 0 < M.ySeq i := by
      rw [hyi_eq]
      exact mul_pos hxi_pos (pow_pos (M.hq_prime i).pos _)
    have hpi_ne_qi : M.p i ≠ M.q i := (M.ins_ne_del h i i).symm
    have hpi_ne_r : M.p i ≠ r := M.del_ne_r hr_one i
    have hpi_del_hlt : H'.factorization (M.p i) < H.factorization (M.p i) := by
      have hd := M.del_factorization_lt h i
      omega
    have hpi_cnt_pos : 1 ≤ (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = M.p i).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, rfl⟩⟩
    have hpi_fac_prev : (M.xSeq i.castSucc).factorization (M.p i) =
        H'.factorization (M.p i) +
          (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = M.p i).card :=
      hcast_eq ▸ ((hfac_prev (M.p i)).2 hpi_ne_r |>.1 hpi_del_hlt)
    have hpi_fac_y : (M.ySeq i).factorization (M.p i) =
        (M.xSeq i.castSucc).factorization (M.p i) := by
      conv_lhs => rw [hyi_eq]
      rw [Nat.factorization_mul hxi_pos.ne' (pow_ne_zero _ (M.hq_prime i).ne_zero),
        (M.hq_prime i).factorization_pow, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne hpi_ne_qi, add_zero]
    have hpi_dvd_y : M.p i ∣ M.ySeq i := by
      rw [(M.hp_prime i).dvd_iff_one_le_factorization hyi_pos.ne', hpi_fac_y, hpi_fac_prev]
      omega
    have hxi1_mul : M.xSeq i.succ * M.p i = M.ySeq i := by
      rw [hxi1_eq]
      exact Nat.div_mul_cancel hpi_dvd_y
    have hxi1_pos : 0 < M.xSeq i.succ :=
      Nat.pos_of_ne_zero fun h0 ↦ hyi_pos.ne' (by rw [← hxi1_mul, h0, zero_mul])
    have hxi1_le : M.xSeq i.succ ≤ H := by
      calc M.xSeq i.succ ≤ M.ySeq i := by rw [hxi1_eq]; exact Nat.div_le_self _ _
        _ ≤ H := M.hy_le i
    have hdiv_step : (M.xSeq i.castSucc).divisors.card ≤ (M.xSeq i.succ).divisors.card := by
      have hmul_q := (dvd_and_card_divisors_mul_pow
        (k := M.j i - (M.xSeq i.castSucc).factorization (M.q i)) hxi_pos (M.hq_prime i)).2.2
      rw [← hyi_eq] at hmul_q
      have he_lt := M.he_lt i
      have hsum_q : (M.xSeq i.castSucc).factorization (M.q i) +
          (M.j i - (M.xSeq i.castSucc).factorization (M.q i)) + 1 = M.j i + 1 := by omega
      rw [hsum_q] at hmul_q
      have hmul_p := card_divisors_mul_prime hxi1_pos.ne' (M.hp_prime i)
      rw [hxi1_mul] at hmul_p
      have hxi1_fp : (M.xSeq i.succ).factorization (M.p i) + 1 = M.A i := by
        have hf := Nat.factorization_mul hxi1_pos.ne' (M.hp_prime i).ne_zero
        rw [hxi1_mul, (M.hp_prime i).factorization] at hf
        have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f (M.p i)) hf
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hval
        have hbij : (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = M.p i).image M.A =
            Finset.Icc (H'.factorization (M.p i) + 1) (M.A i) := by
          ext a
          rw [Finset.mem_image, Finset.mem_Icc]
          refine ⟨?_, ?_⟩
          · rintro ⟨m, hm, rfl⟩
            obtain ⟨htm, hpm⟩ := (Finset.mem_filter.mp hm).2
            have hdm := M.del_factorization_lt h m
            rw [hpm] at hdm
            have hleA : M.A m ≤ M.A i := by
              rcases eq_or_lt_of_le htm with hm_eq | hm_gt
              · have hm_i : m = i := Fin.ext hm_eq.symm
                subst hm_i; exact le_rfl
              · exact (M.hA_stack i m hm_gt hpm.symm).le
            exact ⟨by omega, hleA⟩
          · rintro ⟨ha1, ha2⟩
            have hdi := M.del_factorization_lt h i
            have hpa_mem : (M.p i, a) ∈ (primeLayers H \ primeLayers H').erase (r, 1) := by
              rw [Finset.mem_erase, Finset.mem_sdiff, mem_primeLayers_iff, mem_primeLayers_iff]
              dsimp only
              refine ⟨fun heq ↦ hpi_ne_r (Prod.mk.inj heq).1,
                ⟨h.ne_zero_left, M.hp_prime i, by omega, ha2.trans hdi.2⟩,
                fun ⟨_, _, _, hle⟩ ↦ by omega⟩
            rw [← M.hdel_set, List.mem_toFinset, List.mem_ofFn] at hpa_mem
            obtain ⟨m, hm_eq⟩ := hpa_mem
            have hpm : M.p m = M.p i := (Prod.mk.inj hm_eq).1
            have hAm : M.A m = a := (Prod.mk.inj hm_eq).2
            have htm : t ≤ m.1 := by
              by_contra! hlt_m
              have := M.hA_stack m i hlt_m hpm
              omega
            exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, htm, hpm⟩, hAm⟩
        have hinj : Set.InjOn M.A
            (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = M.p i : Finset (Fin k)) := by
          intro m₁ hm₁ m₂ hm₂ hAeq
          by_contra hne
          have hp1 := (Finset.mem_filter.mp hm₁).2.2
          have hp2 := (Finset.mem_filter.mp hm₂).2.2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hlt'
          · have := M.hA_stack m₁ m₂ hlt' (hp1.trans hp2.symm); omega
          · have := M.hA_stack m₂ m₁ hlt' (hp2.trans hp1.symm); omega
        have hcard_eq : (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = M.p i).card =
            M.A i - H'.factorization (M.p i) := by
          rw [← Finset.card_image_of_injOn hinj, hbij, Nat.card_Icc]; omega
        have hAi_ge := (M.del_factorization_lt h i).1
        rw [hpi_fac_y, hpi_fac_prev, hcard_eq] at hval
        omega
      have hmul_p' : (M.ySeq i).divisors.card * M.A i =
          (M.xSeq i.succ).divisors.card * (M.A i + 1) := by
        rw [hxi1_fp] at hmul_p
        have h2 : M.A i + 1 = (M.xSeq i.succ).factorization (M.p i) + 2 := by omega
        rwa [h2]
      have hj_le := M.hj_le_A i
      have he1_le_j : (M.xSeq i.castSucc).factorization (M.q i) + 1 ≤ M.j i := by omega
      have hA_pos := M.hA_pos i
      have hprod_eq : (M.xSeq i.castSucc).divisors.card * (M.j i + 1) * M.A i =
          (M.xSeq i.succ).divisors.card * (M.A i + 1) *
            ((M.xSeq i.castSucc).factorization (M.q i) + 1) :=
        calc (M.xSeq i.castSucc).divisors.card * (M.j i + 1) * M.A i
            = (M.ySeq i).divisors.card * ((M.xSeq i.castSucc).factorization (M.q i) + 1) *
                M.A i := by rw [hmul_q]
          _ = ((M.ySeq i).divisors.card * M.A i) *
                ((M.xSeq i.castSucc).factorization (M.q i) + 1) := by ring
          _ = (M.xSeq i.succ).divisors.card * (M.A i + 1) *
                ((M.xSeq i.castSucc).factorization (M.q i) + 1) := by rw [hmul_p']
      have hmul_coeff_le : (M.A i + 1) * ((M.xSeq i.castSucc).factorization (M.q i) + 1) ≤
          (M.j i + 1) * M.A i := by nlinarith
      have hpos_rhs : 0 < (M.j i + 1) * M.A i := by positivity
      have hprod_le' : (M.xSeq i.castSucc).divisors.card * ((M.j i + 1) * M.A i) ≤
          (M.xSeq i.succ).divisors.card * ((M.j i + 1) * M.A i) :=
        calc (M.xSeq i.castSucc).divisors.card * ((M.j i + 1) * M.A i)
            = (M.xSeq i.castSucc).divisors.card * (M.j i + 1) * M.A i := by ring
          _ = (M.xSeq i.succ).divisors.card * (M.A i + 1) *
                ((M.xSeq i.castSucc).factorization (M.q i) + 1) := hprod_eq
          _ = (M.xSeq i.succ).divisors.card *
                ((M.A i + 1) * ((M.xSeq i.castSucc).factorization (M.q i) + 1)) := by ring
          _ ≤ (M.xSeq i.succ).divisors.card * ((M.j i + 1) * M.A i) :=
                Nat.mul_le_mul_left _ hmul_coeff_le
      exact Nat.le_of_mul_le_mul_right hprod_le' hpos_rhs
    have hhalf_succ : H.divisors.card ≤ 2 * (M.xSeq i.succ).divisors.card :=
      hhalf.trans (Nat.mul_le_mul_left 2 hdiv_step)
    have hyi_fac : ∀ p : ℕ, (M.ySeq i).factorization p =
        if p = M.q i then M.j i else (M.xSeq i.castSucc).factorization p := fun p ↦ by
      conv_lhs => rw [hyi_eq]
      rw [Nat.factorization_mul hxi_pos.ne' (pow_ne_zero _ (M.hq_prime i).ne_zero),
        (M.hq_prime i).factorization_pow, Finsupp.coe_add, Pi.add_apply]
      by_cases hpq : p = M.q i
      · subst hpq; simp only [Finsupp.single_eq_same, ↓reduceIte]; have := M.he_lt i; omega
      · simp [hpq, Finsupp.single_eq_of_ne hpq]
    have hxi1_fac : ∀ p : ℕ, (M.xSeq i.succ).factorization p =
        (if p = M.q i then M.j i else (M.xSeq i.castSucc).factorization p) -
          if p = M.p i then 1 else 0 := fun p ↦ by
      have hf := Nat.factorization_mul hxi1_pos.ne' (M.hp_prime i).ne_zero
      rw [hxi1_mul, (M.hp_prime i).factorization] at hf
      have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f p) hf
      simp only [Finsupp.coe_add, Pi.add_apply, hyi_fac p] at hval
      by_cases hpp : p = M.p i
      · subst hpp; simp [Finsupp.single_eq_same] at hval ⊢; omega
      · simp [hpp, Finsupp.single_eq_of_ne hpp] at hval ⊢; omega
    refine ⟨hxi1_pos, hxi1_le, hhalf_succ, fun m hm ↦ ?_, fun p ↦ ?_⟩
    · have hm_le : m.1 ≤ t := by omega
      rcases eq_or_lt_of_le hm_le with hm_eq | hm_lt
      · have hm_i : m = i := Fin.ext hm_eq
        exact hm_i ▸ M.ins_ne_r h hr_zero i
      · exact hqr_prev m hm_lt
    · refine ⟨fun hpr ↦ ?_, fun hpr ↦ ?_⟩
      · subst p
        have hr_prev := (hfac_prev r).1 rfl
        have hr_qi : r ≠ M.q i := (M.ins_ne_r h hr_zero i).symm
        have hr_pi : r ≠ M.p i := hpi_ne_r.symm
        rw [hsucc_eq, hxi1_fac r]
        simp only [hr_qi, hr_pi, ↓reduceIte, tsub_zero]
        exact hr_prev
      · refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
        · have hprev := hcast_eq ▸ (((hfac_prev p).2 hpr).1 hlt)
          have hp_qi : p ≠ M.q i := by
            intro hpq
            have h1 := M.ins_factorization_lt h i
            rw [← hpq] at h1
            omega
          have hfilt_split :
              (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = p) =
                (if M.p i = p then {i} else ∅) ∪
                  Finset.univ.filter fun m : Fin k ↦ t + 1 ≤ m.1 ∧ M.p m = p := by
            ext m
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with hpip
            · simp only [Finset.mem_singleton]
              constructor
              · rintro ⟨htm, hpm⟩
                rcases eq_or_lt_of_le htm with hmeq | hmlt
                · exact Or.inl (Fin.ext hmeq.symm)
                · exact Or.inr ⟨hmlt, hpm⟩
              · rintro (rfl | ⟨htm1, hpm⟩)
                · exact ⟨le_rfl, hpip⟩
                · exact ⟨by omega, hpm⟩
            · simp only [Finset.notMem_empty, false_or]
              refine ⟨fun ⟨htm, hpm⟩ ↦ ⟨?_, hpm⟩, fun ⟨htm1, hpm⟩ ↦ ⟨by omega, hpm⟩⟩
              rcases eq_or_lt_of_le htm with hmeq | hmlt
              · have : m = i := Fin.ext hmeq.symm; subst this; exact absurd hpm hpip
              · exact hmlt
          have hdisj : Disjoint (if M.p i = p then ({i} : Finset (Fin k)) else ∅)
              (Finset.univ.filter fun m : Fin k ↦ t + 1 ≤ m.1 ∧ M.p m = p) := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            split_ifs at hm1
            · rw [Finset.mem_singleton] at hm1; subst hm1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm2
              have hi_val : i.1 = t := rfl
              omega
            · simp at hm1
          have hcard_eq : (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = p).card =
              (if p = M.p i then 1 else 0) +
                (Finset.univ.filter fun m : Fin k ↦ t + 1 ≤ m.1 ∧ M.p m = p).card := by
            rw [hfilt_split, Finset.card_union_of_disjoint hdisj]
            congr 1
            split_ifs with h1 h2 h2
            · simp
            · exact absurd h1.symm h2
            · exact absurd h2.symm h1
            · simp
          rw [hsucc_eq, hxi1_fac p]
          simp only [hp_qi, ↓reduceIte]
          rw [hprev, hcard_eq]
          omega
        · obtain ⟨hprev1, hprev2⟩ := ((hfac_prev p).2 hpr).2 hle
          have hp_pi : p ≠ M.p i := (M.del_ne_of_le h hle i).symm
          rw [hsucc_eq, hxi1_fac p]
          simp only [hp_pi, ↓reduceIte, tsub_zero]
          by_cases hpq : p = M.q i
          · simp only [hpq, ↓reduceIte]
            have h1 := M.ins_factorization_lt h i
            have hj_le_H' : M.j i ≤ H'.factorization (M.q i) := h1.2
            have he_lt_i : (M.xSeq i.castSucc).factorization (M.q i) < M.j i := M.he_lt i
            rw [hpq] at hprev1
            exact ⟨(hcast_eq ▸ hprev1).trans he_lt_i.le, hj_le_H'⟩
          · simp only [hpq, ↓reduceIte]
            exact ⟨hprev1, hprev2⟩

/-- The insertion chain executed at stage `i` of a `CompensatedMatching`. -/
noncomputable def CompensatedMatching.stageInsertionChain {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) (i : Fin k) : List ℕ :=
  powPrimeList (M.xSeq i.castSucc) (M.q i) (M.j i - (M.xSeq i.castSucc).factorization (M.q i))

/-- Definitional unfolding of `CompensatedMatching.stageInsertionChain`. -/
theorem CompensatedMatching.stageInsertionChain_def {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) (i : Fin k) :
    M.stageInsertionChain i =
      powPrimeList (M.xSeq i.castSucc) (M.q i)
        (M.j i - (M.xSeq i.castSucc).factorization (M.q i)) := rfl

/-- Vertex tail constructed by the first `t` stages of a `CompensatedMatching` after `x_0 = H / r`.
-/
noncomputable def CompensatedMatching.buildMatchingTail {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) : ℕ → List ℕ
  | 0 => []
  | t + 1 =>
    if ht : t < k then
      M.buildMatchingTail t ++ M.stageInsertionChain ⟨t, ht⟩ ++ [M.xSeq ⟨t + 1, by omega⟩]
    else M.buildMatchingTail t

/-- Base-case equation for `CompensatedMatching.buildMatchingTail` at `0`. -/
@[simp, grind =] theorem CompensatedMatching.buildMatchingTail_zero {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) : M.buildMatchingTail 0 = [] := rfl

/-- Step equation for `CompensatedMatching.buildMatchingTail` at `t + 1`. -/
theorem CompensatedMatching.buildMatchingTail_succ {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) (t : ℕ) :
    M.buildMatchingTail (t + 1) =
      if ht : t < k then
        M.buildMatchingTail t ++ M.stageInsertionChain ⟨t, ht⟩ ++ [M.xSeq ⟨t + 1, by omega⟩]
      else M.buildMatchingTail t := rfl

/-- Complete vertex schedule of `CompensatedMatching` from `H` through stage `k`, followed by an
arbitrary stack-admissible completion geodesic `γ_rem` from `M.xSeq k` to `H'`. -/
noncomputable def CompensatedMatching.schedule {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) (γ_rem : List ℕ) : List ℕ :=
  H :: (M.xSeq 0 :: M.buildMatchingTail k) ++ γ_rem.tail

/-- Definitional unfolding of `CompensatedMatching.schedule`. -/
theorem CompensatedMatching.schedule_def {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) (γ_rem : List ℕ) :
    M.schedule γ_rem = H :: (M.xSeq 0 :: M.buildMatchingTail k) ++ γ_rem.tail := rfl

/-- Canonical vertex path of `CompensatedMatching` from `H` through stage `k`, completed to `H'`
via `gcdRouteGeodesic (M.xSeq k) H'`. -/
noncomputable def CompensatedMatching.fullPath {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) : List ℕ :=
  M.schedule (gcdRouteGeodesic (M.xSeq ⟨k, Nat.lt_succ_self k⟩) H')

/-- Definitional unfolding of `CompensatedMatching.fullPath`. -/
theorem CompensatedMatching.fullPath_def {H H' r k : ℕ}
    (M : CompensatedMatching H H' r k) :
    M.fullPath = M.schedule (gcdRouteGeodesic (M.xSeq ⟨k, Nat.lt_succ_self k⟩) H') := rfl

/-- Compensated deletion matching: if `H < H'` are consecutive highly composite numbers losing an
exponent-one support prime `r` (`H.factorization r = 1`, `H'.factorization r = 0`) and `M` is a
compensated deletion-matching schedule for the remaining `k` required deletions, then completing
the matching prefix after stage `k` by any stack-admissible geodesic `γ_rem` of remaining
insertions from `M.xSeq k` to `H'` yields an `H'`-admissible geodesic `M.schedule γ_rem` with
divisor count at least `H.divisors.card / 2` at every vertex (in particular `M.fullPath` satisfies
both), and `betaGeo H H' = 1 / 2`. -/
theorem compensated_deletion_matching {H H' r k : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime)
    (hr_one : H.factorization r = 1) (hr_zero : H'.factorization r = 0)
    (M : CompensatedMatching H H' r k) :
    (∀ γ_rem : List ℕ, IsExponentGeodesic (M.xSeq ⟨k, Nat.lt_succ_self k⟩) H' γ_rem →
        IsAdmissibleGeodesic H' H H' (M.schedule γ_rem) ∧
          ∀ z ∈ M.schedule γ_rem, (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ)) ∧
      (IsAdmissibleGeodesic H' H H' M.fullPath ∧
        ∀ z ∈ M.fullPath, (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ)) ∧
      betaGeo H H' = 1 / 2 := by
  have hinv := stage_layer_invariants h hr hr_one hr_zero M
  have hr_dvd_H : r ∣ H := (hr.dvd_iff_one_le_factorization h.ne_zero_left).mpr (by omega)
  have hx0_mul : M.xSeq 0 * r = H := by rw [M.hx0]; exact Nat.div_mul_cancel hr_dvd_H
  have hx0_pos : 0 < M.xSeq 0 := (hinv 0 (Nat.zero_le k)).1
  have hstep0 : IsPrimeStep H (M.xSeq 0) :=
    ⟨h.pos_left, hx0_pos, r, hr, Or.inr hx0_mul.symm⟩
  have hprefix_props : ∀ t : ℕ, (ht : t ≤ k) →
      let pref := M.xSeq 0 :: M.buildMatchingTail t
      pref.head? = some (M.xSeq 0) ∧
        pref.getLast (List.cons_ne_nil _ _) = M.xSeq ⟨t, Nat.lt_succ_of_le ht⟩ ∧
        pref.IsChain IsPrimeStep ∧
        (∀ z ∈ pref, 0 < z ∧ z ≤ H ∧ H.divisors.card ≤ 2 * z.divisors.card) ∧
        (∀ p : ℕ,
          (M.xSeq 0).factorization p ≤ (M.xSeq ⟨t, Nat.lt_succ_of_le ht⟩).factorization p ∧
            (M.xSeq ⟨t, Nat.lt_succ_of_le ht⟩).factorization p ≤ H'.factorization p ∨
          H'.factorization p ≤ (M.xSeq ⟨t, Nat.lt_succ_of_le ht⟩).factorization p ∧
            (M.xSeq ⟨t, Nat.lt_succ_of_le ht⟩).factorization p ≤ (M.xSeq 0).factorization p) := by
    intro t ht
    induction t with
    | zero =>
      obtain ⟨hx0_pos', hx0_le, hx0_half, _, hx0_fac⟩ := hinv 0 (Nat.zero_le k)
      refine ⟨rfl, rfl, List.isChain_singleton _, fun z hz ↦ ?_, fun p ↦ ?_⟩
      · simp only [CompensatedMatching.buildMatchingTail, List.mem_singleton] at hz
        subst hz
        exact ⟨hx0_pos', hx0_le, hx0_half⟩
      · have h0_eq : (⟨0, Nat.lt_succ_of_le ht⟩ : Fin (k + 1)) = 0 := rfl
        rw [h0_eq]
        by_cases hpr : p = r
        · subst p
          have hxr : (M.xSeq 0).factorization r = 0 := (hx0_fac r).1 rfl
          exact Or.inl ⟨le_rfl, by omega⟩
        · rcases lt_or_ge (H'.factorization p) (H.factorization p) with hlt | hle
          · have h0 : (M.xSeq 0).factorization p = H'.factorization p +
                (Finset.univ.filter fun i : Fin k ↦ 0 ≤ i.1 ∧ M.p i = p).card :=
              (hx0_fac p).2 hpr |>.1 hlt
            exact Or.inr ⟨by omega, le_rfl⟩
          · obtain ⟨_, h2⟩ := (hx0_fac p).2 hpr |>.2 hle
            exact Or.inl ⟨le_rfl, h2⟩
    | succ t ih =>
      have ht_le : t ≤ k := by omega
      obtain ⟨_, ih_last, ih_chain, ih_mem, _⟩ := ih ht_le
      have htk : t < k := ht
      set i : Fin k := ⟨t, htk⟩
      obtain ⟨hx_pos, _, hhalf, _, hfac⟩ := hinv t ht_le
      obtain ⟨hx1_pos, hx1_le, hx1_half, _, hfac1⟩ := hinv (t + 1) ht
      have hxi_pos : 0 < M.xSeq i.castSucc := hx_pos
      have hpow_props := powPrimeList_props (u := M.xSeq i.castSucc) (q := M.q i)
        (k := M.j i - (M.xSeq i.castSucc).factorization (M.q i)) hxi_pos (M.hq_prime i)
      obtain ⟨hpow_len, hpow_mem, hpow_ch, hpow_last⟩ := hpow_props
      have hpow_ne_nil : M.stageInsertionChain i ≠ [] := by
        have he_lt := M.he_lt i
        intro hnil
        rw [CompensatedMatching.stageInsertionChain] at hnil
        rw [hnil] at hpow_len
        simp at hpow_len
        omega
      have hpow_last_y : (M.xSeq i.castSucc :: M.stageInsertionChain i).getLast
          (List.cons_ne_nil _ _) = M.ySeq i := by
        rw [M.hy_eq i]; exact hpow_last
      have hxi1_mul : M.xSeq ⟨t + 1, Nat.lt_succ_of_le ht⟩ * M.p i = M.ySeq i := by
        have hy_pos : 0 < M.ySeq i := by
          rw [M.hy_eq i]; exact mul_pos hxi_pos (pow_pos (M.hq_prime i).pos _)
        have hpi_dvd_y : M.p i ∣ M.ySeq i := by
          rw [(M.hp_prime i).dvd_iff_one_le_factorization hy_pos.ne', M.hy_eq i,
            Nat.factorization_mul hxi_pos.ne' (pow_ne_zero _ (M.hq_prime i).ne_zero),
            (M.hq_prime i).factorization_pow, Finsupp.coe_add, Pi.add_apply]
          have hpi_ne_qi : M.p i ≠ M.q i := (M.ins_ne_del h i i).symm
          have hpi_ne_r : M.p i ≠ r := M.del_ne_r hr_one i
          have hpi_hlt : H'.factorization (M.p i) < H.factorization (M.p i) := by
            have hd := M.del_factorization_lt h i; omega
          have hfp := (hfac (M.p i)).2 hpi_ne_r |>.1 hpi_hlt
          have hcnt : 1 ≤ (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = M.p i).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, rfl⟩⟩
          change 1 ≤ (M.xSeq ⟨t, Nat.lt_succ_of_le ht_le⟩).factorization (M.p i) +
            Finsupp.single (M.q i) _ (M.p i)
          rw [Finsupp.single_eq_of_ne hpi_ne_qi, add_zero, hfp]
          omega
        change M.xSeq i.succ * M.p i = M.ySeq i
        rw [M.hx_succ i]
        exact Nat.div_mul_cancel hpi_dvd_y
      have hstep_yp : IsPrimeStep (M.ySeq i) (M.xSeq ⟨t + 1, Nat.lt_succ_of_le ht⟩) :=
        ⟨by rw [M.hy_eq i]; exact mul_pos hxi_pos (pow_pos (M.hq_prime i).pos _),
          hx1_pos, M.p i, M.hp_prime i, Or.inr hxi1_mul.symm⟩
      have hpref_eq : M.xSeq 0 :: M.buildMatchingTail (t + 1) =
          (M.xSeq 0 :: M.buildMatchingTail t) ++ M.stageInsertionChain i ++
            [M.xSeq ⟨t + 1, Nat.lt_succ_of_le ht⟩] := by
        simp only [CompensatedMatching.buildMatchingTail, htk, ↓reduceDIte, List.cons_append,
          List.append_assoc]
        rfl
      have hpref_hd : (M.xSeq 0 :: M.buildMatchingTail (t + 1)).head? = some (M.xSeq 0) := rfl
      have hpref_last : (M.xSeq 0 :: M.buildMatchingTail (t + 1)).getLast
          (List.cons_ne_nil _ _) = M.xSeq ⟨t + 1, Nat.lt_succ_of_le ht⟩ := by
        have hopt : (M.xSeq 0 :: M.buildMatchingTail (t + 1)).getLast? =
            some (M.xSeq ⟨t + 1, Nat.lt_succ_of_le ht⟩) := by
          rw [hpref_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hopt
        exact Option.some.inj hopt
      have hpref_ch : (M.xSeq 0 :: M.buildMatchingTail (t + 1)).IsChain IsPrimeStep := by
        rw [hpref_eq]
        have hch1 : ((M.xSeq 0 :: M.buildMatchingTail t) ++ M.stageInsertionChain i).IsChain
            IsPrimeStep := by
          have hsplit : M.xSeq 0 :: M.buildMatchingTail t =
              (M.xSeq 0 :: M.buildMatchingTail t).dropLast ++ [M.xSeq i.castSucc] := by
            change M.xSeq 0 :: M.buildMatchingTail t =
              (M.xSeq 0 :: M.buildMatchingTail t).dropLast ++ [M.xSeq ⟨t, Nat.lt_succ_of_le ht_le⟩]
            rw [← ih_last]
            exact (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
          rw [hsplit, List.append_assoc]
          exact List.isChain_split.mpr ⟨hsplit ▸ ih_chain, hpow_ch⟩
        have hlast1 : ((M.xSeq 0 :: M.buildMatchingTail t) ++ M.stageInsertionChain i).getLast
            (List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _) = M.ySeq i := by
          rw [List.getLast_append_of_ne_nil _ hpow_ne_nil]
          have hgl_tail := List.getLast_cons hpow_ne_nil (a := M.xSeq i.castSucc)
          rw [← hgl_tail]
          exact hpow_last_y
        have hsplit1 : (M.xSeq 0 :: M.buildMatchingTail t) ++ M.stageInsertionChain i =
            ((M.xSeq 0 :: M.buildMatchingTail t) ++ M.stageInsertionChain i).dropLast ++
              [M.ySeq i] := by
          rw [← hlast1]
          exact (List.dropLast_append_getLast _).symm
        rw [hsplit1, List.append_assoc]
        exact List.isChain_split.mpr
          ⟨hsplit1 ▸ hch1, List.isChain_cons_cons.mpr ⟨hstep_yp, List.isChain_singleton _⟩⟩
      refine ⟨hpref_hd, hpref_last, hpref_ch, fun z hz ↦ ?_, fun p ↦ ?_⟩
      · rw [hpref_eq, List.mem_append, List.mem_append] at hz
        rcases hz with (hz1 | hz2) | hz3
        · exact ih_mem z hz1
        · obtain ⟨hz_gt, hz_le_y, hz_div⟩ := hpow_mem z hz2
          rw [← M.hy_eq i] at hz_le_y
          exact ⟨hxi_pos.trans hz_gt, hz_le_y.trans (M.hy_le i),
            hhalf.trans (Nat.mul_le_mul_left 2 hz_div)⟩
        · rw [List.mem_singleton.mp hz3]
          exact ⟨hx1_pos, hx1_le, hx1_half⟩
      · by_cases hpr : p = r
        · subst p
          have hxr0 : (M.xSeq 0).factorization r = 0 := (hinv 0 (Nat.zero_le k)).2.2.2.2 r |>.1 rfl
          have hxr1 := (hfac1 r).1 rfl
          exact Or.inl ⟨by omega, by omega⟩
        · rcases lt_or_ge (H'.factorization p) (H.factorization p) with hlt | hle
          · have h0 : (M.xSeq 0).factorization p = H'.factorization p +
                (Finset.univ.filter fun m : Fin k ↦ 0 ≤ m.1 ∧ M.p m = p).card :=
              (hinv 0 (Nat.zero_le k)).2.2.2.2 p |>.2 hpr |>.1 hlt
            have h1 := (hfac1 p).2 hpr |>.1 hlt
            have hcnt_le : (Finset.univ.filter fun m : Fin k ↦ t + 1 ≤ m.1 ∧ M.p m = p).card ≤
                (Finset.univ.filter fun m : Fin k ↦ 0 ≤ m.1 ∧ M.p m = p).card :=
              Finset.card_le_card fun m hm ↦ by
                rw [Finset.mem_filter] at hm ⊢
                exact ⟨hm.1, Nat.zero_le _, hm.2.2⟩
            exact Or.inr ⟨by omega, by omega⟩
          · have h1 := (hfac1 p).2 hpr |>.2 hle
            have hx0_p : (M.xSeq 0).factorization p = H.factorization p := by
              have hf := Nat.factorization_mul hx0_pos.ne' hr.ne_zero
              rw [hx0_mul, hr.factorization] at hf
              have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f p) hf
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hpr,
                add_zero] at hval
              exact hval.symm
            exact Or.inl ⟨by omega, h1.2⟩
  obtain ⟨_, hpref_last, hpref_ch, hpref_mem, hbetween_x0_xk⟩ := hprefix_props k le_rfl
  set xk := M.xSeq ⟨k, Nat.lt_succ_self k⟩
  obtain ⟨hxk_pos, _, hxk_half, _, hfac_k⟩ := hinv k le_rfl
  have hxk_pos' : 0 < xk := hxk_pos
  have hxk_half' : H.divisors.card ≤ 2 * xk.divisors.card := hxk_half
  have hxk_dvd_H' : xk ∣ H' := by
    rw [← Nat.factorization_le_iff_dvd hxk_pos'.ne' h.ne_zero_right, Finsupp.le_def]
    intro p
    by_cases hpr : p = r
    · subst p; rw [(hfac_k r).1 rfl]; exact Nat.zero_le _
    · rcases lt_or_ge (H'.factorization p) (H.factorization p) with hlt | hle
      · have hk_eq := (hfac_k p).2 hpr |>.1 hlt
        have hfilt0 : (Finset.univ.filter fun i : Fin k ↦ k ≤ i.1 ∧ M.p i = p) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hik; exact absurd hik (not_le_of_gt i.isLt)
        rw [hk_eq, hfilt0, Finset.card_empty, add_zero]
      · exact ((hfac_k p).2 hpr |>.2 hle).2
  have hbetween_H_x0_H' : ∀ p : ℕ,
      (H.factorization p ≤ (M.xSeq 0).factorization p ∧
        (M.xSeq 0).factorization p ≤ H'.factorization p) ∨
      (H'.factorization p ≤ (M.xSeq 0).factorization p ∧
        (M.xSeq 0).factorization p ≤ H.factorization p) := by
    intro p
    by_cases hpr : p = r
    · subst p
      have hx0_r : (M.xSeq 0).factorization r = 0 := (hinv 0 (Nat.zero_le k)).2.2.2.2 r |>.1 rfl
      exact Or.inr ⟨by omega, by omega⟩
    · have hx0_p : (M.xSeq 0).factorization p = H.factorization p := by
        have hf := Nat.factorization_mul hx0_pos.ne' hr.ne_zero
        rw [hx0_mul, hr.factorization] at hf
        have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f p) hf
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hpr, add_zero] at hval
        exact hval.symm
      rw [hx0_p]
      rcases le_total (H.factorization p) (H'.factorization p) with hle | hle
      · exact Or.inl ⟨le_rfl, hle⟩
      · exact Or.inr ⟨hle, le_rfl⟩
  have hlen_add1 : geodesicLength H (M.xSeq 0) + geodesicLength (M.xSeq 0) H' =
      geodesicLength H H' :=
    geodesicLength_eq_add_of_between hbetween_H_x0_H'
  have hlen_add2 : geodesicLength (M.xSeq 0) xk + geodesicLength xk H' =
      geodesicLength (M.xSeq 0) H' :=
    geodesicLength_eq_add_of_between hbetween_x0_xk
  have hpref_len :
      (M.xSeq 0 :: M.buildMatchingTail k).length = geodesicLength (M.xSeq 0) xk + 1 := by
    have hstage_len : ∀ t : ℕ, (ht : t ≤ k) →
        (M.xSeq 0 :: M.buildMatchingTail t).length =
          geodesicLength (M.xSeq 0) (M.xSeq ⟨t, Nat.lt_succ_of_le ht⟩) + 1 := by
      intro t ht
      induction t with
      | zero => simp [CompensatedMatching.buildMatchingTail]
      | succ t ih =>
        have htk : t < k := ht
        set i : Fin k := ⟨t, htk⟩
        have hxi_pos : 0 < M.xSeq i.castSucc := (hinv t (by omega)).1
        have hxi1_pos : 0 < M.xSeq i.succ := (hinv (t + 1) ht).1
        have hlen_i : (M.stageInsertionChain i).length =
            M.j i - (M.xSeq i.castSucc).factorization (M.q i) :=
          (powPrimeList_props (u := M.xSeq i.castSucc) (q := M.q i)
            (k := M.j i - (M.xSeq i.castSucc).factorization (M.q i))
            hxi_pos (M.hq_prime i)).1
        have hpref_eq : M.xSeq 0 :: M.buildMatchingTail (t + 1) =
            (M.xSeq 0 :: M.buildMatchingTail t) ++ M.stageInsertionChain i ++
              [M.xSeq ⟨t + 1, Nat.lt_succ_of_le ht⟩] := by
          simp only [CompensatedMatching.buildMatchingTail, htk, ↓reduceDIte, List.cons_append,
            List.append_assoc]
          rfl
        have hadd_stage : geodesicLength (M.xSeq 0) (M.xSeq i.castSucc) +
            geodesicLength (M.xSeq i.castSucc) (M.xSeq i.succ) =
              geodesicLength (M.xSeq 0) (M.xSeq i.succ) := by
          have hyi_pos : 0 < M.ySeq i := by
            rw [M.hy_eq i]; exact mul_pos hxi_pos (pow_pos (M.hq_prime i).pos _)
          have hpi_ne_qi : M.p i ≠ M.q i := (M.ins_ne_del h i i).symm
          have hpi_ne_r : M.p i ≠ r := M.del_ne_r hr_one i
          have hpi_hlt : H'.factorization (M.p i) < H.factorization (M.p i) := by
            have hd := M.del_factorization_lt h i; omega
          have hfac := (hinv t (by omega)).2.2.2.2
          have hfac1 := (hinv (t + 1) ht).2.2.2.2
          have hxi1_mul : M.xSeq i.succ * M.p i = M.ySeq i := by
            have hfp := (hfac (M.p i)).2 hpi_ne_r |>.1 hpi_hlt
            have hpi_dvd_y : M.p i ∣ M.ySeq i := by
              rw [(M.hp_prime i).dvd_iff_one_le_factorization hyi_pos.ne', M.hy_eq i,
                Nat.factorization_mul hxi_pos.ne' (pow_ne_zero _ (M.hq_prime i).ne_zero),
                (M.hq_prime i).factorization_pow, Finsupp.coe_add, Pi.add_apply,
                Finsupp.single_eq_of_ne hpi_ne_qi, add_zero]
              change 1 ≤ (M.xSeq ⟨t, Nat.lt_succ_of_le (by omega)⟩).factorization (M.p i)
              rw [hfp]
              have hcnt : 1 ≤
                  (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = M.p i).card :=
                Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, rfl⟩⟩
              omega
            rw [M.hx_succ i]; exact Nat.div_mul_cancel hpi_dvd_y
          have hy_fac : ∀ p : ℕ, (M.ySeq i).factorization p =
              if p = M.q i then M.j i else (M.xSeq i.castSucc).factorization p := fun p ↦ by
            rw [M.hy_eq i,
              Nat.factorization_mul hxi_pos.ne' (pow_ne_zero _ (M.hq_prime i).ne_zero),
              (M.hq_prime i).factorization_pow, Finsupp.coe_add, Pi.add_apply]
            by_cases hpq : p = M.q i
            · subst hpq; simp only [Finsupp.single_eq_same, ↓reduceIte]; have := M.he_lt i; omega
            · simp [hpq, Finsupp.single_eq_of_ne hpq]
          have hxi1_fac : ∀ p : ℕ, (M.xSeq i.succ).factorization p =
              (if p = M.q i then M.j i else (M.xSeq i.castSucc).factorization p) -
                if p = M.p i then 1 else 0 := fun p ↦ by
            have hf := Nat.factorization_mul hxi1_pos.ne' (M.hp_prime i).ne_zero
            rw [hxi1_mul, (M.hp_prime i).factorization] at hf
            have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f p) hf
            simp only [Finsupp.coe_add, Pi.add_apply, hy_fac p] at hval
            by_cases hpp : p = M.p i
            · subst hpp; simp [Finsupp.single_eq_same] at hval ⊢; omega
            · simp [hpp, Finsupp.single_eq_of_ne hpp] at hval ⊢; omega
          have hbetween_stage : ∀ p : ℕ,
              ((M.xSeq 0).factorization p ≤ (M.xSeq i.castSucc).factorization p ∧
                (M.xSeq i.castSucc).factorization p ≤ (M.xSeq i.succ).factorization p) ∨
              ((M.xSeq i.succ).factorization p ≤ (M.xSeq i.castSucc).factorization p ∧
                (M.xSeq i.castSucc).factorization p ≤ (M.xSeq 0).factorization p) := by
            intro p
            by_cases hpr : p = r
            · subst p
              have hr0 : (M.xSeq 0).factorization r = 0 :=
                (hinv 0 (Nat.zero_le k)).2.2.2.2 r |>.1 rfl
              have hrt : (M.xSeq i.castSucc).factorization r = 0 := (hfac r).1 rfl
              have hrt1 : (M.xSeq i.succ).factorization r = 0 := (hfac1 r).1 rfl
              exact Or.inl ⟨by omega, by omega⟩
            · have hp_x0 : (M.xSeq 0).factorization p = H.factorization p := by
                have hf := Nat.factorization_mul hx0_pos.ne' hr.ne_zero
                rw [hx0_mul, hr.factorization] at hf
                have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f p) hf
                simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hpr,
                  add_zero] at hval
                exact hval.symm
              rcases lt_or_ge (H'.factorization p) (H.factorization p) with hlt | hle
              · have ht_eq := (hfac p).2 hpr |>.1 hlt
                have ht1_eq := (hfac1 p).2 hpr |>.1 hlt
                have hc1 : (Finset.univ.filter fun m : Fin k ↦ t + 1 ≤ m.1 ∧ M.p m = p).card ≤
                    (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = p).card :=
                  Finset.card_le_card fun m hm ↦ by
                    rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, by omega, hm.2.2⟩
                have hc0 : (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = p).card ≤
                    H.factorization p - H'.factorization p := by
                  have h0eq : (M.xSeq 0).factorization p = H'.factorization p +
                      (Finset.univ.filter fun m : Fin k ↦ 0 ≤ m.1 ∧ M.p m = p).card :=
                    (hinv 0 (Nat.zero_le k)).2.2.2.2 p |>.2 hpr |>.1 hlt
                  have hc_le : (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = p).card ≤
                      (Finset.univ.filter fun m : Fin k ↦ 0 ≤ m.1 ∧ M.p m = p).card :=
                    Finset.card_le_card fun m hm ↦ by
                      rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, Nat.zero_le _, hm.2.2⟩
                  omega
                change _ ∨ (M.xSeq ⟨t + 1, Nat.lt_succ_of_le ht⟩).factorization p ≤
                    (M.xSeq ⟨t, Nat.lt_succ_of_le (by omega)⟩).factorization p ∧
                  (M.xSeq ⟨t, Nat.lt_succ_of_le (by omega)⟩).factorization p ≤
                    (M.xSeq 0).factorization p
                rw [hp_x0, ht_eq, ht1_eq]; exact Or.inr ⟨by omega, by omega⟩
              · have ht_b := (hfac p).2 hpr |>.2 hle
                have hle_inc :
                    (M.xSeq i.castSucc).factorization p ≤ (M.xSeq i.succ).factorization p := by
                  rw [hxi1_fac p]
                  have hp_pi : p ≠ M.p i := (M.del_ne_of_le h hle i).symm
                  simp only [hp_pi, ↓reduceIte, tsub_zero]
                  split_ifs with hpq
                  · rw [hpq]; exact (M.he_lt i).le
                  · exact le_rfl
                exact Or.inl ⟨by rw [hp_x0]; exact ht_b.1, hle_inc⟩
          exact geodesicLength_eq_add_of_between hbetween_stage
        have hdist_step : geodesicLength (M.xSeq i.castSucc) (M.xSeq i.succ) =
            (M.j i - (M.xSeq i.castSucc).factorization (M.q i)) + 1 := by
          have hyi_pos : 0 < M.ySeq i := by
            rw [M.hy_eq i]; exact mul_pos hxi_pos (pow_pos (M.hq_prime i).pos _)
          have hpi_ne_qi : M.p i ≠ M.q i := (M.ins_ne_del h i i).symm
          have hpi_ne_r : M.p i ≠ r := M.del_ne_r hr_one i
          have hpi_hlt : H'.factorization (M.p i) < H.factorization (M.p i) := by
            have hd := M.del_factorization_lt h i; omega
          have hxi1_mul : M.xSeq i.succ * M.p i = M.ySeq i := by
            have hfp := (hinv t (by omega)).2.2.2.2 (M.p i) |>.2 hpi_ne_r |>.1 hpi_hlt
            have hpi_dvd_y : M.p i ∣ M.ySeq i := by
              rw [(M.hp_prime i).dvd_iff_one_le_factorization hyi_pos.ne', M.hy_eq i,
                Nat.factorization_mul hxi_pos.ne' (pow_ne_zero _ (M.hq_prime i).ne_zero),
                (M.hq_prime i).factorization_pow, Finsupp.coe_add, Pi.add_apply,
                Finsupp.single_eq_of_ne hpi_ne_qi, add_zero]
              change 1 ≤ (M.xSeq ⟨t, Nat.lt_succ_of_le (by omega)⟩).factorization (M.p i)
              rw [hfp]
              have hcnt : 1 ≤
                  (Finset.univ.filter fun m : Fin k ↦ t ≤ m.1 ∧ M.p m = M.p i).card :=
                Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl, rfl⟩⟩
              omega
            rw [M.hx_succ i]; exact Nat.div_mul_cancel hpi_dvd_y
          have hy_fac : ∀ p : ℕ, (M.ySeq i).factorization p =
              if p = M.q i then M.j i else (M.xSeq i.castSucc).factorization p := fun p ↦ by
            rw [M.hy_eq i,
              Nat.factorization_mul hxi_pos.ne' (pow_ne_zero _ (M.hq_prime i).ne_zero),
              (M.hq_prime i).factorization_pow, Finsupp.coe_add, Pi.add_apply]
            by_cases hpq : p = M.q i
            · subst hpq; simp only [Finsupp.single_eq_same, ↓reduceIte]; have := M.he_lt i; omega
            · simp [hpq, Finsupp.single_eq_of_ne hpq]
          have hxi1_fac : ∀ p : ℕ, (M.xSeq i.succ).factorization p =
              (if p = M.q i then M.j i else (M.xSeq i.castSucc).factorization p) -
                if p = M.p i then 1 else 0 := fun p ↦ by
            have hf := Nat.factorization_mul hxi1_pos.ne' (M.hp_prime i).ne_zero
            rw [hxi1_mul, (M.hp_prime i).factorization] at hf
            have hval := congr_arg (fun f : ℕ →₀ ℕ ↦ f p) hf
            simp only [Finsupp.coe_add, Pi.add_apply, hy_fac p] at hval
            by_cases hpp : p = M.p i
            · subst hpp; simp [Finsupp.single_eq_same] at hval ⊢; omega
            · simp [hpp, Finsupp.single_eq_of_ne hpp] at hval ⊢; omega
          set S := insert (M.p i) (insert (M.q i)
            ((M.xSeq i.castSucc).primeFactors ∪ (M.xSeq i.succ).primeFactors))
          have hsub : (M.xSeq i.castSucc).primeFactors ∪ (M.xSeq i.succ).primeFactors ⊆ S :=
            fun _ h_ ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h_)
          rw [geodesicLength_eq_sum_dist_of_subset hsub]
          have hpS : M.p i ∈ S := Finset.mem_insert_self _ _
          have hqS : M.q i ∈ S.erase (M.p i) := Finset.mem_erase.mpr
            ⟨hpi_ne_qi.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          have hrest0 : ∀ p ∈ (S.erase (M.p i)).erase (M.q i),
              Nat.dist ((M.xSeq i.castSucc).factorization p)
                ((M.xSeq i.succ).factorization p) = 0 := by
            intro p hp
            have hpq : p ≠ M.q i := (Finset.mem_erase.mp hp).1
            have hpp : p ≠ M.p i := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
            rw [hxi1_fac p]
            simp [hpq, hpp]
          rw [← Finset.sum_erase_add _ _ hpS, ← Finset.sum_erase_add _ _ hqS,
            Finset.sum_eq_zero hrest0, zero_add]
          have hpi_dist : Nat.dist ((M.xSeq i.castSucc).factorization (M.p i))
              ((M.xSeq i.succ).factorization (M.p i)) = 1 := by
            have hy_p : 1 ≤ (M.xSeq i.castSucc).factorization (M.p i) := by
              have hf := (M.hp_prime i).dvd_iff_one_le_factorization hyi_pos.ne' |>.mp
                ⟨M.xSeq i.succ, by rw [← hxi1_mul, mul_comm]⟩
              rw [hy_fac (M.p i)] at hf
              simpa [hpi_ne_qi] using hf
            rw [hxi1_fac (M.p i)]
            simp only [hpi_ne_qi, ↓reduceIte]
            unfold Nat.dist; omega
          have hqi_dist : Nat.dist ((M.xSeq i.castSucc).factorization (M.q i))
              ((M.xSeq i.succ).factorization (M.q i)) =
              M.j i - (M.xSeq i.castSucc).factorization (M.q i) := by
            rw [hxi1_fac (M.q i)]
            simp only [↓reduceIte, hpi_ne_qi.symm, tsub_zero]
            have := M.he_lt i
            unfold Nat.dist; omega
          rw [hpi_dist, hqi_dist]
        rw [hpref_eq, List.length_append, List.length_append, List.length_singleton,
          ih (by omega), hlen_i]
        change geodesicLength (M.xSeq 0) (M.xSeq i.castSucc) + 1 +
            (M.j i - (M.xSeq i.castSucc).factorization (M.q i)) + 1 =
          geodesicLength (M.xSeq 0) (M.xSeq i.succ) + 1
        omega
    exact hstage_len k le_rfl
  have hsched : ∀ γ_rem : List ℕ, IsExponentGeodesic xk H' γ_rem →
      IsAdmissibleGeodesic H' H H' (M.schedule γ_rem) ∧
        ∀ z ∈ M.schedule γ_rem, (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ) := by
    intro γ_rem hsuff_geo
    have hsuff_mem : ∀ z ∈ γ_rem, xk ∣ z ∧ z ∣ H' := fun z hz ↦ by
      have hg := hsuff_geo.gcd_dvd_and_dvd_lcm_of_mem hz
      rwa [Nat.gcd_eq_left hxk_dvd_H', Nat.lcm_eq_right hxk_dvd_H'] at hg
    have hsuff_div_half : ∀ z ∈ γ_rem, H.divisors.card ≤ 2 * z.divisors.card := fun z hz ↦
      hxk_half'.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card
        (Nat.divisors_subset_of_dvd (hsuff_geo.pos_of_mem hz).ne' (hsuff_mem z hz).1)))
    have hsuff_le_H' : ∀ z ∈ γ_rem, z ≤ H' := fun z hz ↦
      Nat.le_of_dvd h.pos_right (hsuff_mem z hz).2
    obtain ⟨suff_tl, hsuff_cons⟩ : ∃ tl, γ_rem = xk :: tl := by
      cases h_eq : γ_rem with
      | nil => exact absurd h_eq hsuff_geo.ne_nil
      | cons w tl =>
        have hwk : w = xk := Option.some.inj (by simpa [h_eq] using hsuff_geo.head?_eq)
        exact ⟨tl, hwk ▸ rfl⟩
    have htail_eq : γ_rem.tail = suff_tl := by rw [hsuff_cons]; rfl
    have hfull_eq : M.schedule γ_rem = H :: ((M.xSeq 0 :: M.buildMatchingTail k) ++ suff_tl) := by
      rw [CompensatedMatching.schedule_def, htail_eq]; rfl
    have hfull_hd : (M.schedule γ_rem).head? = some H := by rw [hfull_eq]; rfl
    have hfull_last : (M.schedule γ_rem).getLast? = some H' := by
      rw [hfull_eq]
      have hsplit_pref : M.xSeq 0 :: M.buildMatchingTail k =
          (M.xSeq 0 :: M.buildMatchingTail k).dropLast ++ [xk] := by
        rw [← hpref_last]; exact (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
      have hne_app : (M.xSeq 0 :: M.buildMatchingTail k) ++ suff_tl ≠ [] :=
        List.append_ne_nil_of_left_ne_nil (List.cons_ne_nil _ _) _
      rw [List.getLast?_cons_of_ne_nil hne_app, hsplit_pref, List.append_assoc]
      have hcons : [xk] ++ suff_tl = γ_rem := by simp [hsuff_cons]
      rw [hcons, List.getLast?_append_of_ne_nil _ hsuff_geo.ne_nil]
      exact hsuff_geo.getLast?_eq
    have hfull_ch : (M.schedule γ_rem).IsChain IsPrimeStep := by
      rw [hfull_eq]
      have hinner_ch : ((M.xSeq 0 :: M.buildMatchingTail k) ++ suff_tl).IsChain IsPrimeStep := by
        have hsplit_pref : M.xSeq 0 :: M.buildMatchingTail k =
            (M.xSeq 0 :: M.buildMatchingTail k).dropLast ++ [xk] := by
          rw [← hpref_last]; exact (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm
        rw [hsplit_pref, List.append_assoc]
        exact List.isChain_split.mpr
          ⟨hsplit_pref ▸ hpref_ch, hsuff_cons ▸ hsuff_geo.isChain_primeStep⟩
      exact List.isChain_cons_cons.mpr ⟨hstep0, hinner_ch⟩
    have hsuff_len : suff_tl.length = geodesicLength xk H' := by
      have := hsuff_geo.length_eq
      rw [hsuff_cons, List.length_cons] at this
      omega
    have hfull_len : (M.schedule γ_rem).length = geodesicLength H H' + 1 := by
      have hstep0_len : geodesicLength H (M.xSeq 0) = 1 := hstep0.geodesicLength_eq_one
      rw [hfull_eq, List.length_cons, List.length_append, hpref_len, hsuff_len]
      omega
    have hfull_geo : IsExponentGeodesic H H' (M.schedule γ_rem) :=
      ⟨h.pos_left, h.pos_right, hfull_hd, hfull_last, hfull_ch, hfull_len⟩
    have hfull_adm : IsAdmissibleGeodesic H' H H' (M.schedule γ_rem) := by
      refine ⟨hfull_geo, fun z hz ↦ ?_⟩
      rw [hfull_eq, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz_pref | hz_suff
      · exact h.lt.le
      · exact ((hpref_mem z hz_pref).2.1).trans h.lt.le
      · have hz_in : z ∈ γ_rem := by rw [hsuff_cons]; exact List.mem_cons_of_mem xk hz_suff
        exact hsuff_le_H' z hz_in
    have hfull_half : ∀ z ∈ M.schedule γ_rem,
        (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ) := by
      intro z hz
      have hnat : H.divisors.card ≤ 2 * z.divisors.card := by
        rw [hfull_eq, List.mem_cons, List.mem_append] at hz
        rcases hz with rfl | hz_pref | hz_suff
        · omega
        · exact (hpref_mem z hz_pref).2.2
        · have hz_in : z ∈ γ_rem := by rw [hsuff_cons]; exact List.mem_cons_of_mem xk hz_suff
          exact hsuff_div_half z hz_in
      rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm]
      exact_mod_cast hnat
    exact ⟨hfull_adm, hfull_half⟩
  obtain ⟨hfull_adm, hfull_half⟩ :
      IsAdmissibleGeodesic H' H H' M.fullPath ∧
        ∀ z ∈ M.fullPath, (H.divisors.card : ℚ) / 2 ≤ (z.divisors.card : ℚ) := by
    rw [CompensatedMatching.fullPath_def]
    exact hsched (gcdRouteGeodesic xk H')
      (gcdRouteGeodesic_of_dvd hxk_pos' h.pos_right hxk_dvd_H').1
  have hbeta_ge : (1 / 2 : ℚ) ≤ betaGeo H H' := by
    have hcap2 : H.divisors.card ≤ 2 * geodesicCap M.fullPath :=
      (le_two_mul_geodesicCap_iff_half_safe hfull_adm.1.ne_nil).mpr hfull_half
    have hopt2 : H.divisors.card ≤ 2 * optimalGeodesicCap H' H H' :=
      hcap2.trans (Nat.mul_le_mul_left 2 (geodesicCap_le_optimalGeodesicCap hfull_adm))
    have hdH_pos : (0 : ℚ) < (H.divisors.card : ℚ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr h.ne_zero_left⟩)
    rw [betaGeo_def, div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hdH_pos, one_mul, mul_comm]
    exact_mod_cast hopt2
  have hbeta_le : betaGeo H H' ≤ 1 / 2 :=
    betaGeo_le_one_half_of_support_loss h (by omega) hr_zero
  exact ⟨hsched, ⟨hfull_adm, hfull_half⟩, le_antisymm hbeta_le hbeta_ge⟩

/-- Whenever a compensated deletion matching exists for a disappearing exponent-one support prime
`r`, no other prime `p ≠ r` can disappear from the support of `H`. -/
theorem compensated_deletion_matching_unique_vanishing {H H' r k : ℕ}
    (h : IsConsecutiveHCN H H') (hr : r.Prime)
    (hr_one : H.factorization r = 1) (hr_zero : H'.factorization r = 0)
    (M : CompensatedMatching H H' r k) {p : ℕ} (hp : p.Prime) (hpr : p ≠ r)
    (hpH : 0 < H.factorization p) : 0 < H'.factorization p := by
  by_contra! hzero
  have hp_zero : H'.factorization p = 0 := Nat.eq_zero_of_le_zero hzero
  have hlt := betaGeo_lt_one_half_of_two_vanishing_primes h hr hp hpr.symm
    (by omega) hr_zero hpH hp_zero
  have heq := (compensated_deletion_matching h hr hr_one hr_zero M).2.2
  linarith

/-- Automatic level domination when `p i < q i`: target profile monotonicity
`H'.factorization (q i) ≤ H'.factorization (p i)` automatically implies `j i ≤ A i`. -/
theorem compensated_deletion_matching_of_lt {H H' r k : ℕ} (h : IsConsecutiveHCN H H')
    (p A q j : Fin k → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (hdel : (List.ofFn fun i : Fin k ↦ (p i, A i)).toFinset =
      (primeLayers H \ primeLayers H').erase (r, 1))
    (hins : ∀ i : Fin k, (q i, j i) ∈ primeLayers H' \ primeLayers H)
    {i : Fin k} (hpq : p i < q i) : j i ≤ A i := by
  have hi_ins := hins i
  rw [Finset.mem_sdiff, mem_primeLayers_iff, mem_primeLayers_iff] at hi_ins
  dsimp only at hi_ins
  have hj_le_bq : j i ≤ H'.factorization (q i) := hi_ins.1.2.2.2
  have hbq_le_bp : H'.factorization (q i) ≤ H'.factorization (p i) :=
    factorization_le_of_isHighlyComposite h.right (hp i) (hq i) hpq
  have hi_mem : (p i, A i) ∈ (List.ofFn fun u : Fin k ↦ (p u, A u)).toFinset := by
    rw [List.mem_toFinset, List.mem_ofFn]; exact ⟨i, rfl⟩
  rw [hdel, Finset.mem_erase, Finset.mem_sdiff, mem_primeLayers_iff, mem_primeLayers_iff] at hi_mem
  dsimp only at hi_mem
  have hbp_lt_A : H'.factorization (p i) < A i := by
    by_contra! hle
    exact hi_mem.2.2 ⟨h.ne_zero_right, hp i, hi_mem.2.1.2.2.1, hle⟩
  omega

/-! ### Concrete Intended-Domain Non-Vacuity Witness -/

private lemma example_H_eq :
    (64250746560 : ℕ) = 2 ^ 6 * 3 ^ 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 := by norm_num

private lemma example_H'_eq :
    (73329656400 : ℕ) = 2 ^ 4 * 3 ^ 4 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 := by norm_num

private lemma example_x0_eq :
    (2793510720 : ℕ) = 2 ^ 6 * 3 ^ 3 * 5 * 7 * 11 * 13 * 17 * 19 := by norm_num

private lemma example_x1_eq :
    (6983776800 : ℕ) = 2 ^ 5 * 3 ^ 3 * 5 ^ 2 * 7 * 11 * 13 * 17 * 19 := by norm_num

private lemma prime_5 : (5 : ℕ).Prime := by decide
private lemma prime_7 : (7 : ℕ).Prime := by decide
private lemma prime_11 : (11 : ℕ).Prime := by decide
private lemma prime_13 : (13 : ℕ).Prime := by decide
private lemma prime_17 : (17 : ℕ).Prime := by decide
private lemma prime_19 : (19 : ℕ).Prime := by decide
private lemma prime_23 : (23 : ℕ).Prime := by decide

private lemma example_fac_H (p : ℕ) :
    (64250746560 : ℕ).factorization p =
      if p = 2 then 6 else if p = 3 then 3 else
      if p ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ) then 1 else 0 := by
  rw [example_H_eq]
  repeat rw [Nat.factorization_mul (by norm_num) (by norm_num)]
  rw [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    prime_5.factorization, prime_7.factorization, prime_11.factorization, prime_13.factorization,
    prime_17.factorization, prime_19.factorization, prime_23.factorization]
  simp only [Finsupp.coe_add, Pi.add_apply]
  by_cases h2 : p = 2; · subst h2; simp
  by_cases h3 : p = 3; · subst h3; simp
  by_cases h5 : p = 5; · subst h5; simp
  by_cases h7 : p = 7; · subst h7; simp
  by_cases h11 : p = 11; · subst h11; simp
  by_cases h13 : p = 13; · subst h13; simp
  by_cases h17 : p = 17; · subst h17; simp
  by_cases h19 : p = 19; · subst h19; simp
  by_cases h23 : p = 23; · subst h23; simp
  simp [h2, h3, h5, h7, h11, h13, h17, h19, h23]

private lemma example_fac_H' (p : ℕ) :
    (73329656400 : ℕ).factorization p =
      if p = 2 then 4 else if p = 3 then 4 else if p = 5 then 2 else if p = 7 then 2 else
      if p ∈ ({11, 13, 17, 19} : Finset ℕ) then 1 else 0 := by
  rw [example_H'_eq]
  repeat rw [Nat.factorization_mul (by norm_num) (by norm_num)]
  rw [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    prime_5.factorization_pow, prime_7.factorization_pow, prime_11.factorization,
    prime_13.factorization, prime_17.factorization, prime_19.factorization]
  simp only [Finsupp.coe_add, Pi.add_apply]
  by_cases h2 : p = 2; · subst h2; simp
  by_cases h3 : p = 3; · subst h3; simp
  by_cases h5 : p = 5; · subst h5; simp
  by_cases h7 : p = 7; · subst h7; simp
  by_cases h11 : p = 11; · subst h11; simp
  by_cases h13 : p = 13; · subst h13; simp
  by_cases h17 : p = 17; · subst h17; simp
  by_cases h19 : p = 19; · subst h19; simp
  simp [h2, h3, h5, h7, h11, h13, h17, h19]

private lemma example_fac_x0_5 : (2793510720 : ℕ).factorization 5 = 1 := by
  rw [example_x0_eq]
  repeat rw [Nat.factorization_mul (by norm_num) (by norm_num)]
  rw [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    prime_5.factorization, prime_7.factorization, prime_11.factorization, prime_13.factorization,
    prime_17.factorization, prime_19.factorization]
  simp

private lemma example_fac_x1_7 : (6983776800 : ℕ).factorization 7 = 1 := by
  rw [example_x1_eq]
  repeat rw [Nat.factorization_mul (by norm_num) (by norm_num)]
  rw [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    prime_5.factorization_pow, prime_7.factorization, prime_11.factorization,
    prime_13.factorization, prime_17.factorization, prime_19.factorization]
  simp

/-- Concrete `k = 2` intended-domain instantiation of `CompensatedMatching` on the support-loss
consecutive highly composite transition
`64,250,746,560 → 73,329,656,400` (losing `r = 23`, matching `(2, 6) ↔ (5, 2)` and
`(2, 5) ↔ (7, 2)`). -/
def exampleCompensatedMatching : CompensatedMatching 64250746560 73329656400 23 2 where
  p := ![2, 2]
  A := ![6, 5]
  q := ![5, 7]
  j := ![2, 2]
  hp_prime := fun i ↦ by fin_cases i <;> decide
  hq_prime := fun i ↦ by fin_cases i <;> decide
  hA_pos := fun i ↦ by fin_cases i <;> decide
  hA_stack := fun i₁ i₂ hlt _ ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  hdel_nodup := by decide
  hdel_set := by
    ext ⟨p, a⟩
    rw [List.mem_toFinset, List.mem_ofFn, Finset.mem_erase, Finset.mem_sdiff,
      mem_primeLayers_iff, mem_primeLayers_iff]
    dsimp only
    rw [example_fac_H p, example_fac_H' p]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · cases hi
        refine ⟨by decide, ⟨by norm_num, by decide, by decide, by decide⟩, ?_⟩
        intro hmem; simp at hmem
      · cases hi
        refine ⟨by decide, ⟨by norm_num, by decide, by decide, by decide⟩, ?_⟩
        intro hmem; simp at hmem
    · rintro ⟨hne, ⟨_, hp, ha1, ha_le⟩, hnot⟩
      by_cases hp2 : p = 2
      · subst hp2
        have ha_gt4 : 4 < a := by
          by_contra! hle
          exact hnot ⟨by norm_num, hp, ha1, by simpa using hle⟩
        simp only [↓reduceIte] at ha_le
        have hcases : a = 6 ∨ a = 5 := by omega
        rcases hcases with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · by_cases hp3 : p = 3
        · subst hp3
          exfalso; apply hnot
          refine ⟨by norm_num, hp, ha1, ?_⟩
          simp at ha_le ⊢; omega
        · by_cases hp_in : p ∈ ({5, 7, 11, 13, 17, 19, 23} : Finset ℕ)
          · simp only [hp2, hp3, hp_in, ↓reduceIte] at ha_le
            have ha_eq1 : a = 1 := by omega
            subst ha_eq1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
            rcases hp_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exfalso; exact hnot ⟨by norm_num, hp, le_rfl, by decide⟩
            · exfalso; exact hnot ⟨by norm_num, hp, le_rfl, by decide⟩
            · exfalso; exact hnot ⟨by norm_num, hp, le_rfl, by decide⟩
            · exfalso; exact hnot ⟨by norm_num, hp, le_rfl, by decide⟩
            · exfalso; exact hnot ⟨by norm_num, hp, le_rfl, by decide⟩
            · exfalso; exact hnot ⟨by norm_num, hp, le_rfl, by decide⟩
            · exact absurd rfl hne
          · simp only [hp2, hp3, hp_in, ↓reduceIte] at ha_le
            omega
  hins_inj := fun i₁ i₂ heq ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  hins_req := fun i ↦ by
    fin_cases i
    · change (5, 2) ∈ primeLayers 73329656400 \ primeLayers 64250746560
      rw [Finset.mem_sdiff, mem_primeLayers_iff, mem_primeLayers_iff]
      dsimp only
      rw [example_fac_H 5, example_fac_H' 5]
      refine ⟨⟨by norm_num, by decide, by decide, by decide⟩, ?_⟩
      intro hmem; simp at hmem
    · change (7, 2) ∈ primeLayers 73329656400 \ primeLayers 64250746560
      rw [Finset.mem_sdiff, mem_primeLayers_iff, mem_primeLayers_iff]
      dsimp only
      rw [example_fac_H 7, example_fac_H' 7]
      refine ⟨⟨by norm_num, by decide, by decide, by decide⟩, ?_⟩
      intro hmem; simp at hmem
  xSeq := ![2793510720, 6983776800, 24443218800]
  hx0 := by norm_num
  ySeq := ![13967553600, 48886437600]
  hy_eq := fun i ↦ by
    fin_cases i
    · change 13967553600 = 2793510720 * 5 ^ (2 - (2793510720 : ℕ).factorization 5)
      rw [example_fac_x0_5]; norm_num
    · change 48886437600 = 6983776800 * 7 ^ (2 - (6983776800 : ℕ).factorization 7)
      rw [example_fac_x1_7]; norm_num
  hx_succ := fun i ↦ by fin_cases i <;> norm_num
  he_lt := fun i ↦ by
    fin_cases i
    · change (2793510720 : ℕ).factorization 5 < 2
      rw [example_fac_x0_5]; norm_num
    · change (6983776800 : ℕ).factorization 7 < 2
      rw [example_fac_x1_7]; norm_num
  hprereq_disj := fun i h hlt hq ↦ by fin_cases i <;> fin_cases h <;> simp_all
  hy_le := fun i ↦ by fin_cases i <;> norm_num
  hj_le_A := fun i ↦ by fin_cases i <;> norm_num

end Papers.arxiv_2608_17045
