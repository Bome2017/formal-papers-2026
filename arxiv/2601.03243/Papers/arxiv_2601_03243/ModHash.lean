module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.Defs
public import CslibFrontier.Computability.Circuit.Boolean.AC0
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Circuit.Boolean.Hastad
import CslibFrontier.Computability.Circuit.Boolean.ShallowSymmetric
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

/-!
# Modular Deterministic Hashing and the Characterization of $\mathsf{SymAC}^0$

This module formalizes two classical pillars used in Section 3 of `arXiv:2601.03243`:

1. **Fact `fct:mod_det_hash`** (Section 3.1 & Appendix A; Fagin–Klawe–Pippenger–Stockmeyer 1985):
   every subset `S ⊆ Fin n` can be hashed injectively modulo some `m` with
   `max 1 #S ≤ m ≤ 8 * (#S^2 + 1) * (Nat.log 2 n + 1)`.
2. **Theorem `thm:symAC0characterization`** (Section 3.2; Moran 1987, Brustmann–Wegener 1987):
   a symmetric language `L` lies in `AC0` if and only if each slice `L.slice n` is constant on the
   middle Hamming weights `[k(n), n - k(n)]` for some polylogarithmic cutoff
   `k(n) = O((log n)^c)`.

Both proofs are completely unconditional under standard Lean axioms.

## Main results

* `Papers.arxiv_2601_03243.fct_mod_det_hash`: modular deterministic hashing (`fct:mod_det_hash`).
* `Papers.arxiv_2601_03243.threshold_eq_or_mod_hash`: reduction of `Th_{≥ k}` to `OR` of
  small-input `Th_{≥ k}` over modular residue buckets
  (Eq. `eq:lem:polylog_ex_in_ac0_polylog_fanout_2`).
* `Papers.arxiv_2601_03243.thm_symAC0characterization`: exact characterization of `SymAC0`
  (`thm:symAC0characterization`).
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Finset

/-! ### Modular Deterministic Hashing (`fct:mod_det_hash`) -/

/-- **Fact `fct:mod_det_hash`** (`arXiv:2601.03243`, §3.1 & Appendix A;
Fagin–Klawe–Pippenger–Stockmeyer 1985, Lemma 1):
for every subset `S ⊆ Fin n`, there exists an integer `m` with
`1 ≤ m`, `#S ≤ m`, and `m ≤ 8 * (#S ^ 2 + 1) * (Nat.log 2 n + 1)` such that all distinct elements
`i, j ∈ S` are incongruent modulo `m`. -/
theorem fct_mod_det_hash {n : ℕ} (S : Finset (Fin n)) :
    ∃ m : ℕ, 1 ≤ m ∧ #S ≤ m ∧ m ≤ 8 * (#S ^ 2 + 1) * (Nat.log 2 n + 1) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.1 % m ≠ j.1 % m := by
  classical
  by_cases hS : #S ≤ 1
  · refine ⟨1, le_rfl, hS, ?_, fun i hi j hj hne => ?_⟩
    · have hpos : 1 ≤ (#S ^ 2 + 1) * (Nat.log 2 n + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      calc 1 ≤ 8 * ((#S ^ 2 + 1) * (Nat.log 2 n + 1)) := by omega
        _ = 8 * (#S ^ 2 + 1) * (Nat.log 2 n + 1) := by ring
    · exfalso
      have hcard : 2 ≤ #S := Finset.one_lt_card.mpr ⟨i, hi, j, hj, hne⟩
      omega
  · push Not at hS
    have hn_le : #S ≤ n := by
      simpa using (Finset.card_le_univ S)
    have hn2 : 2 ≤ n := by omega
    have hex : ∃ m : ℕ, 2 ≤ m ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.1 % m ≠ j.1 % m := by
      refine ⟨n, hn2, fun i _ j _ hne hmod => ?_⟩
      rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
      exact hne (Fin.ext hmod)
    let m : ℕ := Nat.find hex
    have hm_spec : 2 ≤ m ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.1 % m ≠ j.1 % m := Nat.find_spec hex
    have hm_min : ∀ k < m, ¬(2 ≤ k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.1 % k ≠ j.1 % k) :=
      fun k hk => Nat.find_min hex hk
    have hcard_le_m : #S ≤ m := by
      have hinj : Set.InjOn (fun i : Fin n => i.1 % m) S := by
        intro i hi j hj heq
        by_contra hne
        exact hm_spec.2 i hi j hj hne heq
      have hmaps : Set.MapsTo (fun i : Fin n => i.1 % m) S (Finset.range m) := fun i _ =>
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt i.1 (by omega)))
      simpa using Finset.card_le_card_of_injOn (fun i : Fin n => i.1 % m) hmaps hinj
    -- Product of pairwise distances `P = ∏_{(i, j) ∈ S.offDiag} dist(i, j)`.
    let P : ℕ := ∏ p ∈ S.offDiag, Nat.dist p.1.1 p.2.1
    have hP_pos : 0 < P := by
      refine Finset.prod_pos fun p hp => ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hne_val : p.1.1 ≠ p.2.1 := fun h => hne (Fin.ext h)
      rw [Nat.dist]; omega
    have hP_le : P ≤ 2 ^ ((Nat.log 2 n + 1) * #S ^ 2) := by
      have hfac : ∀ p ∈ S.offDiag, Nat.dist p.1.1 p.2.1 ≤ n := fun p _ => by
        rw [Nat.dist]; omega
      have hcard_off : #S.offDiag ≤ #S ^ 2 := by
        have hsub : S.offDiag ⊆ S ×ˢ S := fun p hp =>
          Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
        calc #S.offDiag ≤ #(S ×ˢ S) := Finset.card_le_card hsub
          _ = #S * #S := Finset.card_product S S
          _ = #S ^ 2 := (sq #S).symm
      have hn_pow : n ≤ 2 ^ (Nat.log 2 n + 1) :=
        (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
      calc P ≤ ∏ _p ∈ S.offDiag, n := Finset.prod_le_prod hfac
        _ = n ^ #S.offDiag := by simp
        _ ≤ n ^ (#S ^ 2) := Nat.pow_le_pow_right (by omega) hcard_off
        _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ (#S ^ 2) := Nat.pow_le_pow_left hn_pow _
        _ = 2 ^ ((Nat.log 2 n + 1) * #S ^ 2) := by rw [← pow_mul]
    -- Every `k ∈ [1, m - 1]` divides `P`, so `Nat.lcmUpto (m - 1) ∣ P`.
    have hlcm_dvd : Nat.lcmUpto (m - 1) ∣ P := by
      rw [Nat.lcmUpto]
      refine Finset.lcm_dvd fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      by_cases hk1 : k = 1
      · subst hk1; exact one_dvd P
      · have hk2 : 2 ≤ k := by omega
        have hnot := hm_min k (by omega)
        push Not at hnot
        obtain ⟨i, hi, j, hj, hne, hmod⟩ := hnot hk2
        have hdvd_dist : k ∣ Nat.dist i.1 j.1 := by
          rcases le_total i.1 j.1 with hle | hle
          · rw [Nat.dist_eq_sub_of_le hle]
            exact (Nat.modEq_iff_dvd' hle).mp hmod
          · rw [Nat.dist_eq_sub_of_le_right hle]
            exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
        exact hdvd_dist.trans
          (Finset.dvd_prod_of_mem (f := fun p : Fin n × Fin n => Nat.dist p.1.1 p.2.1)
            (a := (i, j)) (Finset.mem_offDiag.mpr ⟨hi, hj, hne⟩))
    have hlcm_le : Nat.lcmUpto (m - 1) ≤ P := Nat.le_of_dvd hP_pos hlcm_dvd
    have hm_bound : m ≤ 8 * (#S ^ 2 + 1) * (Nat.log 2 n + 1) := by
      by_cases hm7 : 7 ≤ m - 1
      · have h2 : 2 ^ (m - 1) ≤ Nat.lcmUpto (m - 1) := Chebyshev.two_pow_le_lcmUpto hm7
        have hpow : 2 ^ (m - 1) ≤ 2 ^ ((Nat.log 2 n + 1) * #S ^ 2) :=
          h2.trans (hlcm_le.trans hP_le)
        have hle : m - 1 ≤ (Nat.log 2 n + 1) * #S ^ 2 :=
          (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
        have hpos : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
        have hstep : (Nat.log 2 n + 1) * #S ^ 2 + 1 ≤ 8 * (#S ^ 2 + 1) * (Nat.log 2 n + 1) := by
          nlinarith
        omega
      · have hpos : 1 ≤ (#S ^ 2 + 1) * (Nat.log 2 n + 1) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        calc m ≤ 8 * 1 := by omega
          _ ≤ 8 * ((#S ^ 2 + 1) * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left 8 hpos
          _ = 8 * (#S ^ 2 + 1) * (Nat.log 2 n + 1) := by ring
    exact ⟨m, by omega, hcard_le_m, hm_bound, hm_spec.2⟩

/-- **Equation `(eq:lem:polylog_ex_in_ac0_polylog_fanout_2)`** (`arXiv:2601.03243`, §3.1):
for `1 ≤ k` and `8 * (k ^ 2 + 1) * (Nat.log 2 n + 1) ≤ L`, `Th_{≥ k}(x)` equals the disjunction
over moduli `k ≤ m ≤ L` of `Th_{≥ k}` applied to the `m` residue-class OR buckets
`OR(x | A^m_ℓ)`. -/
theorem threshold_eq_or_mod_hash {n k L : ℕ} (hk : 1 ≤ k)
    (hL : 8 * (k ^ 2 + 1) * (Nat.log 2 n + 1) ≤ L) (x : BitString n) :
    Cslib.threshold n k x =
      decide (∃ m : Fin (L + 1), k ≤ m.1 ∧
        Cslib.threshold m.1 k
          (fun ℓ : Fin m.1 => decide (∃ i : Fin n, i.1 % m.1 = ℓ.1 ∧ x i = true)) = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [Cslib.threshold_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro hwt
    have hcard : k ≤ #{i : Fin n | x i = true} := hwt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
    obtain ⟨m, hm1, hkm, hmL, hhash⟩ := fct_mod_det_hash S
    rw [hScard] at hkm hmL
    refine ⟨⟨m, by omega⟩, hkm, Cslib.threshold_eq_true_iff.mpr ?_⟩
    have hinj : Set.InjOn (fun i : Fin n => (⟨i.1 % m, Nat.mod_lt i.1 (by omega)⟩ : Fin m)) S := by
      intro i hi j hj heq
      by_contra hne
      exact hhash i hi j hj hne (congrArg Fin.val heq)
    have hmaps : Set.MapsTo (fun i : Fin n => (⟨i.1 % m, Nat.mod_lt i.1 (by omega)⟩ : Fin m)) S
        (Finset.univ.filter fun ℓ : Fin m =>
          decide (∃ i : Fin n, i.1 % m = ℓ.1 ∧ x i = true) = true) := by
      intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨i, rfl, (Finset.mem_filter.mp (hSsub hi)).2⟩
    have hle := Finset.card_le_card_of_injOn _ hmaps hinj
    rwa [hScard] at hle
  · rintro ⟨m, hkm, hmthr⟩
    rw [Cslib.threshold_eq_true_iff] at hmthr
    let B : Finset (Fin m.1) :=
      Finset.univ.filter fun ℓ : Fin m.1 =>
        decide (∃ i : Fin n, i.1 % m.1 = ℓ.1 ∧ x i = true) = true
    have hB : k ≤ #B := hmthr
    have hex_wit : ∀ ℓ ∈ B, ∃ i : Fin n, i.1 % m.1 = ℓ.1 ∧ x i = true := fun ℓ hℓ =>
      of_decide_eq_true (Finset.mem_filter.mp hℓ).2
    classical
    let wit (ℓ : Fin m.1) : Fin n :=
      if h : ∃ i : Fin n, i.1 % m.1 = ℓ.1 ∧ x i = true then h.choose else ⟨0, by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_pos.mp (by omega : 0 < #B)
        obtain ⟨i, _⟩ := hex_wit ℓ₀ hℓ₀
        exact Fin.elim0 i⟩
    have hinj : Set.InjOn wit B := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      have h1 := hex_wit ℓ₁ hℓ₁
      have h2 := hex_wit ℓ₂ hℓ₂
      have hw1 : (wit ℓ₁).1 % m.1 = ℓ₁.1 := by
        simp only [wit, h1, ↓reduceDIte]; exact h1.choose_spec.1
      have hw2 : (wit ℓ₂).1 % m.1 = ℓ₂.1 := by
        simp only [wit, h2, ↓reduceDIte]; exact h2.choose_spec.1
      exact Fin.ext (by rw [← hw1, heq, hw2])
    have hmaps : Set.MapsTo wit B (Finset.univ.filter fun i : Fin n => x i = true) := by
      intro ℓ hℓ
      have h1 := hex_wit ℓ hℓ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, wit, h1, ↓reduceDIte]
      exact h1.choose_spec.2
    exact hB.trans (Finset.card_le_card_of_injOn wit hmaps hinj)

/-! ### Variance Bound for Fixed Coordinates of Random Restrictions -/

/-- Exact second-moment identity on the hypercube `{0,1}^N` over any coordinate subset `S`:
`∑ z : BitString N, (2 · #{i ∈ S | z i = true} - #S)^2 = #S · 2^N`. -/
private theorem sum_sq_centered_weight_on {N : ℕ} (S : Finset (Fin N)) :
    ∑ z : BitString N, ((2 * (#(S.filter fun i => z i = true) : ℤ) - (#S : ℤ)) ^ 2) =
      (#S : ℤ) * (2 : ℤ) ^ N := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    have hsplit : ∀ z : BitString N,
        (2 * (#((insert a S).filter fun i => z i = true) : ℤ) - (#(insert a S) : ℤ)) =
          (2 * (#(S.filter fun i => z i = true) : ℤ) - (#S : ℤ)) +
            if z a = true then 1 else -1 := by
      intro z
      rw [Finset.filter_insert, Finset.card_insert_of_notMem ha]
      have hnot : a ∉ S.filter fun i => z i = true := fun h => ha (Finset.mem_filter.mp h).1
      cases hza : z a with
      | false => simp; ring
      | true =>
        simp only [↓reduceIte, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
        ring
    simp_rw [hsplit]
    have hcross : ∑ z : BitString N,
        (2 * (#(S.filter fun i => z i = true) : ℤ) - (#S : ℤ)) *
          (if z a = true then (1 : ℤ) else -1) = 0 := by
      -- Involution `flip z := Function.update z a (!z a)` negates every summand!
      let flip (z : BitString N) : BitString N := Function.update z a (!z a)
      have hflip_inv : Function.Involutive flip := fun z => by
        funext i; by_cases hi : i = a <;> simp [flip, hi]
      have hS_eq : ∀ z : BitString N,
          S.filter (fun i => flip z i = true) = S.filter (fun i => z i = true) := fun z => by
        ext i; simp only [Finset.mem_filter]
        refine and_congr_right fun hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [flip, Function.update_of_ne hne]
      have hneg : ∀ z : BitString N,
          (2 * (#(S.filter fun i => flip z i = true) : ℤ) - (#S : ℤ)) *
            (if flip z a = true then (1 : ℤ) else -1) =
          -((2 * (#(S.filter fun i => z i = true) : ℤ) - (#S : ℤ)) *
            (if z a = true then (1 : ℤ) else -1)) := fun z => by
        rw [hS_eq z]
        simp only [flip, Function.update_self]
        cases z a <;> simp
      have hsum_eq : ∑ z : BitString N,
          (2 * (#(S.filter fun i => z i = true) : ℤ) - (#S : ℤ)) *
            (if z a = true then (1 : ℤ) else -1) =
          ∑ z : BitString N,
            (2 * (#(S.filter fun i => flip z i = true) : ℤ) - (#S : ℤ)) *
              (if flip z a = true then (1 : ℤ) else -1) := by
        symm
        exact Fintype.sum_equiv hflip_inv.toPerm _ _ fun _ => rfl
      simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
      linarith
    have hones : ∑ z : BitString N, ((if z a = true then (1 : ℤ) else -1) ^ 2) = (2 : ℤ) ^ N := by
      have h1 : ∀ z : BitString N, ((if z a = true then (1 : ℤ) else -1) ^ 2) = 1 := fun z => by
        cases z a <;> norm_num
      simp_rw [h1]
      simp [Fintype.card_bool, Fintype.card_fin]
    have hexpand : ∑ z : BitString N,
        ((2 * (#(S.filter fun i => z i = true) : ℤ) - (#S : ℤ)) +
          if z a = true then 1 else -1) ^ 2 =
        (∑ z : BitString N, (2 * (#(S.filter fun i => z i = true) : ℤ) - (#S : ℤ)) ^ 2) +
        2 * (∑ z : BitString N, (2 * (#(S.filter fun i => z i = true) : ℤ) - (#S : ℤ)) *
          (if z a = true then 1 else -1)) +
        (∑ z : BitString N, (if z a = true then (1 : ℤ) else -1) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hexpand, ih, hcross, hones, Finset.card_insert_of_notMem ha]
    push_cast
    ring

/-- Number of fixed-`true` coordinates of a partial assignment `ρ`. -/
private def fixedTrueCount {N : ℕ} (ρ : PartialAssignment (Fin N)) : ℕ :=
  #{i : Fin N | ρ i = some true}

/-- Chebyshev bound on the number of restrictions `ρ ∈ withFree (Fin N) ℓ` whose fixed-`true`
count deviates from `(N - ℓ) / 2` by at least `ℓ / 2`: at most `(N / ℓ^2)` of all restrictions. -/
private theorem card_filter_fixedTrueCount_far_le (N ℓ : ℕ) (hℓ : ℓ ≤ N) :
    ℓ ^ 2 * #{ρ ∈ PartialAssignment.withFree (Fin N) ℓ |
        (ℓ : ℤ) ≤ |2 * (fixedTrueCount ρ : ℤ) - ((N - ℓ : ℕ) : ℤ)|} ≤
      N * #(PartialAssignment.withFree (Fin N) ℓ) := by
  let Q (ρ : PartialAssignment (Fin N)) : Prop :=
    (ℓ : ℤ) ≤ |2 * (fixedTrueCount ρ : ℤ) - ((N - ℓ : ℕ) : ℤ)|
  have houtside := PartialAssignment.sum_card_filter_outside (ι := Fin N) Q ℓ
  -- For every `J` of size `ℓ`, Markov's inequality on `sum_sq_centered_weight_on Jᶜ` bounds
  -- `ℓ^2 * #{z | Q (outside J z)} ≤ (N - ℓ) * 2^N ≤ N * 2^N`.
  have hperJ : ∀ J ∈ (Finset.univ : Finset (Fin N)).powersetCard ℓ,
      ℓ ^ 2 * #{z : BitString N | Q (PartialAssignment.outside J z)} ≤ N * 2 ^ N := by
    intro J hJ
    have hJc : #Jᶜ = N - ℓ := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hJ).2]
    have hft : ∀ z : BitString N,
        fixedTrueCount (PartialAssignment.outside J z) = #{i ∈ Jᶜ | z i = true} := fun z => by
      dsimp only [fixedTrueCount]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_compl, PartialAssignment.outside]
      by_cases hi : i ∈ J <;> simp [hi]
    have hmarkov : ((ℓ ^ 2 * #{z : BitString N | Q (PartialAssignment.outside J z)} : ℕ) : ℤ) ≤
        (#Jᶜ : ℤ) * (2 : ℤ) ^ N := by
      rw [← sum_sq_centered_weight_on Jᶜ]
      calc ((ℓ ^ 2 * #{z : BitString N | Q (PartialAssignment.outside J z)} : ℕ) : ℤ)
          = ∑ _z ∈ Finset.univ.filter (fun z : BitString N => Q (PartialAssignment.outside J z)),
              ((ℓ : ℤ) ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, mul_comm]
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : BitString N => Q (PartialAssignment.outside J z)),
              (2 * (#(Jᶜ.filter fun i => z i = true) : ℤ) - (#Jᶜ : ℤ)) ^ 2 := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hQz : (ℓ : ℤ) ≤ |2 * (#(Jᶜ.filter fun i => z i = true) : ℤ) - (#Jᶜ : ℤ)| := by
              have := (Finset.mem_filter.mp hz).2
              simpa only [Q, hft z, hJc] using this
            have hsq := mul_self_le_mul_self (Nat.cast_nonneg ℓ) hQz
            rw [sq, sq]
            exact hsq.trans (le_of_eq (abs_mul_abs_self _))
        _ ≤ ∑ z : BitString N, (2 * (#(Jᶜ.filter fun i => z i = true) : ℤ) - (#Jᶜ : ℤ)) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hnat : ℓ ^ 2 * #{z : BitString N | Q (PartialAssignment.outside J z)} ≤ #Jᶜ * 2 ^ N := by
      exact_mod_cast hmarkov
    exact hnat.trans (Nat.mul_le_mul_right _ (by omega))
  have hsum : ℓ ^ 2 * (2 ^ ℓ * #{ρ ∈ PartialAssignment.withFree (Fin N) ℓ | Q ρ}) ≤
      N.choose ℓ * (N * 2 ^ N) := by
    rw [← houtside, Finset.mul_sum]
    calc ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard ℓ,
          ℓ ^ 2 * #{z : BitString N | Q (PartialAssignment.outside J z)}
        ≤ ∑ _J ∈ (Finset.univ : Finset (Fin N)).powersetCard ℓ, N * 2 ^ N :=
          Finset.sum_le_sum hperJ
      _ = N.choose ℓ * (N * 2 ^ N) := by simp [Finset.card_powersetCard]
  have hcardW : #(PartialAssignment.withFree (Fin N) ℓ) = N.choose ℓ * 2 ^ (N - ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
  have h2pow : 2 ^ N = 2 ^ ℓ * 2 ^ (N - ℓ) := by
    rw [← pow_add, Nat.add_sub_cancel' hℓ]
  have hrhs : N.choose ℓ * (N * 2 ^ N) = 2 ^ ℓ * (N * #(PartialAssignment.withFree (Fin N) ℓ)) := by
    rw [hcardW, h2pow]; ring
  rw [hrhs, ← mul_assoc, mul_comm (ℓ ^ 2) (2 ^ ℓ), mul_assoc] at hsum
  exact Nat.le_of_mul_le_mul_left hsum (by positivity)

/-! ### Forward Direction of `thm:symAC0characterization` -/

/-- If `ρ` fixes `W` coordinates to `true` with `m + 1 - ℓ ≤ W ≤ m` (out of `N = 2m + 1` bits,
with `#ρ.free = ℓ`), and `f_sub` takes different values at Hamming weights `m` and `m + 1`, then
the restricted function `f_sub ∘ ρ.fill` has decision-tree complexity at least `(ℓ + 1) / 2`. -/
private theorem le_two_mul_complexity_of_weight_transition {m ℓ : ℕ}
    {f : BitString (2 * m + 1) → Bool}
    (hf : ∀ x y : BitString (2 * m + 1), weight x = m → weight y = m + 1 → f x ≠ f y)
    {ρ : PartialAssignment (Fin (2 * m + 1))} (hfree : #ρ.free = ℓ)
    (hlo : m + 1 ≤ fixedTrueCount ρ + ℓ) (hhi : fixedTrueCount ρ ≤ m) :
    ℓ + 1 ≤ 2 * DecisionTree.complexity (fun x => f (ρ.fill x)) := by
  let t : ℕ := m - fixedTrueCount ρ
  have ht_le : t + 1 ≤ ℓ := by omega
  have hwt_fill : ∀ x : BitString (2 * m + 1),
      weight (ρ.fill x) = fixedTrueCount ρ + #{i ∈ ρ.free | x i = true} := by
    intro x
    rw [weight, fixedTrueCount]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * m + 1) => ρ i = some true)
        (ρ.free.filter fun i => x i = true) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := PartialAssignment.mem_free.mp (Finset.mem_filter.mp h2).1
      rw [h1'] at h2'; cases h2'
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      PartialAssignment.mem_free]
    cases hρi : ρ i with
    | none => simp [PartialAssignment.fill_of_eq_none hρi]
    | some b => cases b <;> simp [PartialAssignment.fill_of_eq_some hρi]
  -- Pick subsets `A ⊆ ρ.free` of size `t` and `B ⊆ ρ.free` of size `t + 1`.
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (s := ρ.free) (by omega : t ≤ #ρ.free)
  obtain ⟨B, hBsub, hBcard⟩ :=
    Finset.exists_subset_card_eq (s := ρ.free) (by omega : t + 1 ≤ #ρ.free)
  -- Input `xA` has weight `m`, sensitive on all `ℓ - t` coordinates in `ρ.free \ A`!
  let xA : BitString (2 * m + 1) := fun i => decide (i ∈ A)
  have hxA_wt : weight (ρ.fill xA) = m := by
    rw [hwt_fill xA]
    have hfilt : ρ.free.filter (fun i => xA i = true) = A := by
      ext i; simp only [Finset.mem_filter, xA, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hAsub h, h⟩⟩
    rw [hfilt, hAcard]; omega
  have hsensA : #(ρ.free \ A) ≤ DecisionTree.complexity (fun x => f (ρ.fill x)) := by
    refine DecisionTree.card_le_complexity_of_forall_update_ne (x := xA) fun i hi => ?_
    obtain ⟨hifree, hiA⟩ := Finset.mem_sdiff.mp hi
    have hflip_wt : weight (ρ.fill (Function.update xA i (!xA i))) = m + 1 := by
      rw [hwt_fill]
      have hfilt : ρ.free.filter (fun j => Function.update xA i (!xA i) j = true) = insert i A := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hj : j = i
        · subst hj; simp [xA, hifree, hiA]
        · simp only [Function.update_of_ne hj, xA, decide_eq_true_eq, hj, false_or]
          exact ⟨fun h => h.2, fun h => ⟨hAsub h, h⟩⟩
      rw [hfilt, Finset.card_insert_of_notMem hiA, hAcard]; omega
    exact (hf _ _ hxA_wt hflip_wt).symm
  -- Input `xB` has weight `m + 1`, sensitive on all `t + 1` coordinates in `B`!
  let xB : BitString (2 * m + 1) := fun i => decide (i ∈ B)
  have hxB_wt : weight (ρ.fill xB) = m + 1 := by
    rw [hwt_fill xB]
    have hfilt : ρ.free.filter (fun i => xB i = true) = B := by
      ext i; simp only [Finset.mem_filter, xB, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hBsub h, h⟩⟩
    rw [hfilt, hBcard]; omega
  have hsensB : #B ≤ DecisionTree.complexity (fun x => f (ρ.fill x)) := by
    refine DecisionTree.card_le_complexity_of_forall_update_ne (x := xB) fun i hi => ?_
    have hifree : i ∈ ρ.free := hBsub hi
    have hflip_wt : weight (ρ.fill (Function.update xB i (!xB i))) = m := by
      rw [hwt_fill]
      have hfilt : ρ.free.filter (fun j => Function.update xB i (!xB i) j = true) = B.erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases hj : j = i
        · subst hj; simp [xB, hi]
        · simp only [Function.update_of_ne hj, xB, decide_eq_true_eq, hj, ne_eq, not_false_eq_true,
            true_and]
          exact ⟨fun h => h.2, fun h => ⟨hBsub h, h⟩⟩
      rw [hfilt, Finset.card_erase_of_mem hi, hBcard]; omega
    exact hf _ _ hflip_wt hxB_wt
  have hsdiff : #(ρ.free \ A) = ℓ - t := by
    rw [Finset.card_sdiff_of_subset hAsub, hfree, hAcard]
  rw [hsdiff] at hsensA
  rw [hBcard] at hsensB
  omega

/-- Hardwire the last `n - N` inputs of an `Unbounded` circuit to `t` ones followed by zeros. -/
private def padUnboundedCircuit (N n t : ℕ) (_hN : N ≤ n) (C : Circuit Unbounded.signature n 1) :
    Circuit Unbounded.signature N 1 :=
  let P : Circuit Unbounded.signature N n :=
    Circuit.pi fun i : Fin n =>
      if h : i.1 < N then
        Circuit.wiring Unbounded.signature (fun _ => ⟨i.1, h⟩)
      else
        Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) (decide (i.1 < N + t))
  C.comp P

private theorem padUnboundedCircuit_eval (N n t : ℕ) (_hN : N ≤ n)
    (C : Circuit Unbounded.signature n 1) (z : BitString N) :
    (padUnboundedCircuit N n t _hN C).eval Unbounded.interpretation z 0 =
      C.eval Unbounded.interpretation
        (fun i : Fin n => if h : i.1 < N then z ⟨i.1, h⟩ else decide (i.1 < N + t)) 0 := by
  simp only [padUnboundedCircuit, Circuit.eval_comp, Circuit.eval_pi]
  congr 1; funext i
  by_cases h : i.1 < N
  · simp [h, Circuit.eval_wiring]
  · simp [h]

private theorem padUnboundedCircuit_depth_le (N n t : ℕ) (hN : N ≤ n)
    (C : Circuit Unbounded.signature n 1) :
    (padUnboundedCircuit N n t hN C).depth ≤ C.depth + 1 := by
  dsimp only [padUnboundedCircuit]
  have hP : (Circuit.pi fun i : Fin n =>
      if h : i.1 < N then Circuit.wiring Unbounded.signature (fun _ => ⟨i.1, h⟩)
      else Unbounded.constCircuit (Signature.Hom.id Unbounded.signature)
        (decide (i.1 < N + t))).depth ≤ 1 := by
    refine Circuit.depth_pi_le _ fun i => ?_
    by_cases h : i.1 < N
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact Unbounded.depth_constCircuit_le _
  exact (Circuit.depth_comp_le _ _).trans (by omega)

private theorem padUnboundedCircuit_size_le (N n t : ℕ) (hN : N ≤ n)
    (C : Circuit Unbounded.signature n 1) :
    (padUnboundedCircuit N n t hN C).size ≤ C.size + n := by
  dsimp only [padUnboundedCircuit]
  rw [Circuit.size_comp, Circuit.size_pi]
  have hsum : (∑ i : Fin n,
      (if h : i.1 < N then Circuit.wiring Unbounded.signature (fun _ => ⟨i.1, h⟩)
        else Unbounded.constCircuit (Signature.Hom.id Unbounded.signature)
          (decide (i.1 < N + t))).size) ≤ n := by
    calc ∑ i : Fin n, _
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by
          by_cases h : i.1 < N <;> simp [h]
      _ = n := by simp
  omega

/-- Padding a bitstring `z : BitString N` to length `n ≥ N` with `t` ones followed by zeros. -/
private def padBitString (N n t : ℕ) (z : BitString N) : BitString n :=
  fun i : Fin n => if h : i.1 < N then z ⟨i.1, h⟩ else decide (i.1 < N + t)

private theorem weight_padBitString {N n t : ℕ} (hN : N ≤ n) (ht : t ≤ n - N) (z : BitString N) :
    weight (padBitString N n t z) = weight z + t := by
  rw [weight, weight]
  let S1 : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => i.1 < N ∧ padBitString N n t z i = true
  let S2 : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => ¬(i.1 < N) ∧ padBitString N n t z i = true
  have hunion : (Finset.univ.filter fun i : Fin n => padBitString N n t z i = true) = S1 ∪ S2 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2]
    tauto
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hS1 : #S1 = #{i : Fin N | z i = true} := by
    refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩)
      (fun i hi => by
        have h := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [padBitString, h.1] using h.2)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, by
        simp [padBitString, j.2, (Finset.mem_filter.mp hj).2]⟩, Fin.ext rfl⟩)
  have hS2 : #S2 = t := by
    refine (Finset.card_bij (fun i hi => (⟨i.1 - N, by
        have h := (Finset.mem_filter.mp hi).2
        have h2 := h.2
        simp only [padBitString, h.1, ↓reduceDIte, decide_eq_true_eq] at h2
        omega⟩ : Fin t))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => Fin.ext (by
        have ha1 := (Finset.mem_filter.mp ha).2.1
        have hb1 := (Finset.mem_filter.mp hb).2.1
        have := congrArg Fin.val h; dsimp at this; omega))
      (fun j _ => ⟨⟨N + j.1, by have := j.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by
          have hnot : ¬(N + j.1 < N) := by omega
          simp [padBitString, hnot, j.2]⟩, Fin.ext (by dsimp; omega)⟩)).trans
      (Fintype.card_fin t)
  rw [hS1, hS2]

/-- Forward direction of Moran / Brustmann–Wegener: every symmetric language in `AC0` is constant
on the middle Hamming weights `[k(n), n - k(n)]` for some polylogarithmic cutoff `k(n)`. -/
private theorem isMiddleConstant_of_mem_AC0 (L : Language Bool)
    (hsym : ∀ n, BooleanFunction.IsSymmetric (L.slice n)) (hL : L ∈ AC0) :
    ∃ c C : ℕ, ∀ n : ℕ,
      let k := C * (Nat.log 2 n + 1) ^ c
      ∀ (x y : BitString n),
        k ≤ weight x → weight x ≤ n - k →
        k ≤ weight y → weight y ≤ n - k →
        L.slice n x = L.slice n y := by
  obtain ⟨d, size, hsize, hC⟩ := ConstDepth.mem_iff.mp hL
  obtain ⟨A, B, hAB⟩ := polynomiallyBounded_iff_le.mp hsize
  -- Choose `s(n) = (A + B + 6) * (Nat.log 2 n + 1)` so `4 * (size n + n) < 2 ^ s(n)`.
  let E : ℕ := A + B + 6
  let c : ℕ := 2 * (d + 1)
  -- Choose `K_const = 64 * (16 * E + 1) ^ c` so that whenever `m ≥ K_const * (log n + 1)^c`,
  -- for `N = 2*m + 1` and `ℓ = N / (16 * s + 1)^(d' ≤ d + 1)`:
  -- both `4 * s ≤ ℓ` and `16 * N ≤ ℓ ^ 2` hold!
  let K_const : ℕ := 64 * (16 * E + 1) ^ c
  refine ⟨c, K_const, fun n => ?_⟩
  dsimp only
  let k : ℕ := K_const * (Nat.log 2 n + 1) ^ c
  -- It suffices to prove there is no weight transition `(w, w + 1)` with `k ≤ w`
  -- and `w + 1 ≤ n - k`.
  have hno_step : ∀ w : ℕ, k ≤ w → w + 1 ≤ n - k →
      ∀ (x y : BitString n), weight x = w → weight y = w + 1 → L.slice n x = L.slice n y := by
    intro w hkw hwn x₀ y₀ hx₀ hy₀
    by_contra hne_xy
    let m : ℕ := min w (n - 1 - w)
    have hkm : k ≤ m := by omega
    let N : ℕ := 2 * m + 1
    have hNn : N ≤ n := by omega
    let t : ℕ := w - m
    have ht_le : t ≤ n - N := by omega
    obtain ⟨Circ, hCirc_comp, hCirc_dep, hCirc_sz⟩ := hC n
    let C' : Circuit Unbounded.signature N 1 := padUnboundedCircuit N n t hNn Circ
    have hC'_dep : C'.depth ≤ d + 1 :=
      (padUnboundedCircuit_depth_le N n t hNn Circ).trans (by omega)
    have hC'_sz : C'.size ≤ size n + n :=
      (padUnboundedCircuit_size_le N n t hNn Circ).trans (by omega)
    let logn : ℕ := Nat.log 2 n + 1
    have hlogn : 1 ≤ logn := Nat.succ_pos _
    let s : ℕ := E * logn
    have hs2 : 2 ≤ s := by
      have hE6 : 6 ≤ E := by omega
      have hmul : 6 * 1 ≤ E * logn := Nat.mul_le_mul hE6 hlogn
      omega
    have h4sz : 4 * C'.size < 2 ^ s := by
      have hpow_n : n + 1 ≤ 2 ^ logn := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have hsz_le : size n + n ≤ (A + 1) * (n + 1) ^ (B + 1) := by
        have h1 := hAB n
        have h2 : (n + 1) ^ B ≤ (n + 1) ^ (B + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : n ≤ (n + 1) ^ (B + 1) :=
          le_trans (Nat.le_succ n) (Nat.le_self_pow (by omega) (n + 1))
        calc size n + n ≤ A * (n + 1) ^ B + n := Nat.add_le_add_right h1 n
          _ ≤ A * (n + 1) ^ (B + 1) + (n + 1) ^ (B + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left A h2) h3
          _ = (A + 1) * (n + 1) ^ (B + 1) := by ring
      have h4A : 4 * (A + 1) < 2 ^ (A + 4) := by
        have hgen : ∀ a : ℕ, 4 * (a + 1) < 2 ^ (a + 4) := fun a => by
          induction a with
          | zero => norm_num
          | succ a iha =>
            rw [show a + 1 + 4 = (a + 4) + 1 by omega, pow_succ]
            omega
        exact hgen A
      calc 4 * C'.size ≤ 4 * (size n + n) := Nat.mul_le_mul_left 4 hC'_sz
        _ ≤ 4 * (A + 1) * (n + 1) ^ (B + 1) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hsz_le
        _ < 2 ^ (A + 4) * (2 ^ logn) ^ (B + 1) := by
          have hpos : 0 < (2 ^ logn) ^ (B + 1) := by positivity
          calc 4 * (A + 1) * (n + 1) ^ (B + 1)
              ≤ 4 * (A + 1) * (2 ^ logn) ^ (B + 1) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow_n _)
            _ < 2 ^ (A + 4) * (2 ^ logn) ^ (B + 1) :=
                Nat.mul_lt_mul_of_pos_right h4A hpos
        _ = 2 ^ ((A + 4) + (B + 1) * logn) := by rw [← pow_mul, ← pow_add, mul_comm logn]
        _ ≤ 2 ^ s := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          dsimp only [s, E]
          nlinarith
    -- Check `s * (16 * s + 1) ^ C'.depth ≤ N`, `4 * s ≤ ℓ`, and `16 * N ≤ ℓ ^ 2`.
    let Q : ℕ := (16 * s + 1) ^ C'.depth
    have hQ_pos : 1 ≤ Q := Nat.pow_pos (by omega)
    have hQ_le : Q ≤ (16 * E + 1) ^ (d + 1) * logn ^ (d + 1) := by
      have h16 : 16 * s + 1 ≤ (16 * E + 1) * logn := by dsimp only [s]; nlinarith
      calc Q ≤ (16 * s + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hC'_dep
        _ ≤ ((16 * E + 1) * logn) ^ (d + 1) := Nat.pow_le_pow_left h16 _
        _ = (16 * E + 1) ^ (d + 1) * logn ^ (d + 1) := mul_pow _ _ _
    have hQ2_le : 64 * Q ^ 2 ≤ k := by
      have hsq : Q ^ 2 ≤ (16 * E + 1) ^ c * logn ^ c := by
        calc Q ^ 2 ≤ ((16 * E + 1) ^ (d + 1) * logn ^ (d + 1)) ^ 2 := Nat.pow_le_pow_left hQ_le 2
          _ = (16 * E + 1) ^ (2 * (d + 1)) * logn ^ (2 * (d + 1)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d + 1) 2]
      calc 64 * Q ^ 2 ≤ 64 * ((16 * E + 1) ^ c * logn ^ c) := Nat.mul_le_mul_left 64 hsq
        _ = k := by dsimp only [k, K_const]; ring
    have hQ2_N : 128 * Q ^ 2 ≤ N := by omega
    let ℓ : ℕ := N / Q
    have hℓ_le_N : ℓ ≤ N := Nat.div_le_self N Q
    have hℓ_mul : Q * ℓ ≤ N ∧ N < Q * (ℓ + 1) :=
      ⟨Nat.mul_div_le N Q, Nat.lt_mul_div_succ N hQ_pos⟩
    have h4s_le_ℓ : 4 * s ≤ ℓ := by
      have h4sQ : 4 * s * Q ≤ N := by
        have h4s_le : 4 * s ≤ 16 * s + 1 := by omega
        have h16_le : 16 * s + 1 ≤ (16 * E + 1) * logn := by dsimp only [s]; nlinarith
        have hpow_le : (16 * E + 1) * logn ≤ (16 * E + 1) ^ (d + 1) * logn ^ (d + 1) :=
          Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)
        have hQ_bound : 4 * s * Q ≤ ((16 * E + 1) ^ (d + 1) * logn ^ (d + 1)) ^ 2 := by
          calc 4 * s * Q ≤ ((16 * E + 1) ^ (d + 1) * logn ^ (d + 1)) *
                ((16 * E + 1) ^ (d + 1) * logn ^ (d + 1)) :=
                Nat.mul_le_mul (h4s_le.trans (h16_le.trans hpow_le)) hQ_le
            _ = ((16 * E + 1) ^ (d + 1) * logn ^ (d + 1)) ^ 2 := (sq _).symm
        have hsq_eq : ((16 * E + 1) ^ (d + 1) * logn ^ (d + 1)) ^ 2 =
            (16 * E + 1) ^ c * logn ^ c := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d + 1) 2]
        rw [hsq_eq] at hQ_bound
        have hk_eq : k = 64 * ((16 * E + 1) ^ c * logn ^ c) := by dsimp only [k, K_const]; ring
        omega
      exact (Nat.le_div_iff_mul_le hQ_pos).mpr h4sQ
    have hsn : s * Q ≤ N := by
      have : s * Q ≤ ℓ * Q := Nat.mul_le_mul_right Q (by omega)
      linarith [hℓ_mul.1, mul_comm Q ℓ]
    have h16N_le_ℓ2 : 16 * N ≤ ℓ ^ 2 := by
      -- Since `N < Q * (ℓ + 1)` and `ℓ ≥ 4 * s ≥ 8`, `Q * ℓ ≥ N / 2`, so `Q^2 * ℓ^2 ≥ N^2 / 4`,
      -- and `128 * Q^2 ≤ N` gives `32 * Q^2 * N ≤ N^2 / 4 ≤ Q^2 * ℓ^2`!
      have hℓ8 : 8 ≤ ℓ := by omega
      have hN_lt : N ≤ 2 * (Q * ℓ) := by
        have : Q * (ℓ + 1) ≤ 2 * (Q * ℓ) := by nlinarith
        omega
      have hsq1 : N ^ 2 ≤ 4 * Q ^ 2 * ℓ ^ 2 := by
        calc N ^ 2 ≤ (2 * (Q * ℓ)) ^ 2 := Nat.pow_le_pow_left hN_lt 2
          _ = 4 * Q ^ 2 * ℓ ^ 2 := by ring
      have hsq2 : 64 * Q ^ 2 * N ≤ N ^ 2 := by
        calc 64 * Q ^ 2 * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
          _ = N ^ 2 := (sq N).symm
      have hmul : 16 * N * (4 * Q ^ 2) ≤ ℓ ^ 2 * (4 * Q ^ 2) := by linarith
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    -- Count bad restrictions for Håstad (`< 1/4`) and imbalanced restrictions (`≤ 1/16`)!
    let W := PartialAssignment.withFree (Fin N) ℓ
    have hW_pos : 0 < #W := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact Nat.mul_pos (Nat.choose_pos hℓ_le_N) (by positivity)
    let badHastad : Finset (PartialAssignment (Fin N)) :=
      W.filter fun ρ => ∃ g : Fin C'.size, C'.program.depths g ≤ C'.depth ∧
        ¬ Shallow s ρ fun z => C'.program.eval Unbounded.interpretation z g
    let badWeight : Finset (PartialAssignment (Fin N)) :=
      W.filter fun ρ => (ℓ : ℤ) ≤ |2 * (fixedTrueCount ρ : ℤ) - ((N - ℓ : ℕ) : ℤ)|
    have hbad1 : 4 * #badHastad < #W := by
      have hh := Unbounded.two_pow_mul_card_filter_exists_not_shallow_le (p := C'.program) hs2 hsn
        C'.depth le_rfl
      have hfilter_le : #{g : Fin C'.size | C'.program.depths g ≤ C'.depth} ≤ C'.size := by
        simpa using Finset.card_filter_le Finset.univ
          (fun g : Fin C'.size => C'.program.depths g ≤ C'.depth)
      have h1 : 2 ^ s * #badHastad ≤ C'.size * #W :=
        hh.trans (Nat.mul_le_mul_right _ hfilter_le)
      have h2 : 4 * C'.size * #W < 2 ^ s * #W := Nat.mul_lt_mul_of_pos_right h4sz hW_pos
      have h3 : 2 ^ s * (4 * #badHastad) < 2 ^ s * #W := by
        calc 2 ^ s * (4 * #badHastad) = 4 * (2 ^ s * #badHastad) := by ring
          _ ≤ 4 * (C'.size * #W) := Nat.mul_le_mul_left 4 h1
          _ = 4 * C'.size * #W := by ring
          _ < 2 ^ s * #W := h2
      exact Nat.lt_of_mul_lt_mul_left h3
    have hbad2 : 16 * #badWeight ≤ #W := by
      have hch := card_filter_fixedTrueCount_far_le N ℓ hℓ_le_N
      have h1 : 16 * N * #badWeight ≤ N * #W := by
        calc 16 * N * #badWeight ≤ ℓ ^ 2 * #badWeight := Nat.mul_le_mul_right _ h16N_le_ℓ2
          _ ≤ N * #W := hch
      have hN_pos : 0 < N := by omega
      have h2 : N * (16 * #badWeight) ≤ N * #W := by
        rw [mul_comm 16 N, mul_assoc] at h1; exact h1
      exact Nat.le_of_mul_le_mul_left h2 hN_pos
    have hunion_lt : #(badHastad ∪ badWeight) < #W := by
      have hle := Finset.card_union_le badHastad badWeight
      omega
    obtain ⟨ρ, hρW, hρgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
    have hρnot1 : ρ ∉ badHastad := fun h => hρgood (Finset.mem_union_left _ h)
    have hρnot2 : ρ ∉ badWeight := fun h => hρgood (Finset.mem_union_right _ h)
    -- `ρ` makes `C'` `s`-shallow!
    have hsh : Shallow s ρ fun z => C'.program.trace Unbounded.interpretation z (C'.outputs 0) := by
      refine Unbounded.shallow_output hs2 fun g hg => ?_
      by_contra hdeep
      exact hρnot1 (Finset.mem_filter.mpr ⟨hρW, g, hg, hdeep⟩)
    -- Compute the function `f_sub` computed by `C'`.
    have hC'_fn : (fun z => C'.program.trace Unbounded.interpretation z (C'.outputs 0)) =
        fun z => L.slice n (padBitString N n t z) := by
      funext z
      change C'.eval Unbounded.interpretation z 0 = L.slice n (padBitString N n t z)
      rw [padUnboundedCircuit_eval]
      exact congrFun (hCirc_comp (padBitString N n t z)) 0
    rw [hC'_fn] at hsh
    have htrans : ∀ z₁ z₂ : BitString N, weight z₁ = m → weight z₂ = m + 1 →
        L.slice n (padBitString N n t z₁) ≠ L.slice n (padBitString N n t z₂) := by
      intro z₁ z₂ hz₁ hz₂
      have h1 : L.slice n (padBitString N n t z₁) = L.slice n x₀ :=
        hsym n _ _ (by rw [weight_padBitString hNn ht_le z₁, hz₁, hx₀]; omega)
      have h2 : L.slice n (padBitString N n t z₂) = L.slice n y₀ :=
        hsym n _ _ (by rw [weight_padBitString hNn ht_le z₂, hz₂, hy₀]; omega)
      rw [h1, h2]; exact hne_xy
    have hfree_eq : #ρ.free = ℓ := PartialAssignment.mem_withFree.mp hρW
    have hbal : |2 * (fixedTrueCount ρ : ℤ) - ((N - ℓ : ℕ) : ℤ)| < (ℓ : ℤ) := by
      by_contra hge; push Not at hge
      exact hρnot2 (Finset.mem_filter.mpr ⟨hρW, hge⟩)
    rw [abs_lt] at hbal
    have hlo : m + 1 ≤ fixedTrueCount ρ + ℓ := by omega
    have hhi : fixedTrueCount ρ ≤ m := by omega
    have hcomp_lb := le_two_mul_complexity_of_weight_transition htrans hfree_eq hlo hhi
    change ℓ + 1 ≤
      2 * DecisionTree.complexity (fun z => L.slice n (padBitString N n t (ρ.fill z))) at hcomp_lb
    have hcomp_ub :
        DecisionTree.complexity (fun z => L.slice n (padBitString N n t (ρ.fill z))) < s := hsh
    omega
  -- Now chain `hno_step` across any `x, y` with weights in `[k, n - k]`!
  intro x y hxk hxnk hyk hynk
  have hchain : ∀ (a b : ℕ), k ≤ a → a ≤ b → b ≤ n - k →
      ∀ (u v : BitString n), weight u = a → weight v = b → L.slice n u = L.slice n v := by
    intro a b hka hab hbn
    induction b generalizing a with
    | zero =>
      intro u v hu hv
      have : a = 0 := by omega
      subst this; exact hsym n _ _ (hu.trans hv.symm)
    | succ b ih =>
      intro u v hu hv
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact hsym n _ _ (hu.trans hv.symm)
      · -- Construct an auxiliary bitstring `z` of weight `b`!
        let z : BitString n := fun i => decide (i.1 < b)
        have hz : weight z = b := by
          rw [weight]
          have hcard : #{i : Fin n | decide (i.1 < b) = true} = b := by
            refine (Finset.card_bij
              (fun i hi => (⟨i.1, of_decide_eq_true (Finset.mem_filter.mp hi).2⟩ : Fin b))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true j.2⟩,
                Fin.ext rfl⟩)).trans (Fintype.card_fin b)
          exact hcard
        exact (ih a hka (by omega) (by omega) u z hu hz).trans
          (hno_step b (by omega) hbn z v hz hv)
  rcases le_total (weight x) (weight y) with hle | hle
  · exact hchain (weight x) (weight y) hxk hle hynk x y rfl rfl
  · exact (hchain (weight y) (weight x) hyk hle hxnk y x rfl rfl).symm

/-! ### Backward Direction of `thm:symAC0characterization` -/

/-- A single-gate `OR` circuit on the coordinates in `S : Finset (Fin n)`. -/
private noncomputable def orSubsetCircuit (n : ℕ) (S : Finset (Fin n)) :
    Circuit Unbounded.signature n 1 :=
  let L := S.toList
  Circuit.oneGate (Unbounded.Op.or L.length) (fun a => L[a.1])

private theorem orSubsetCircuit_eval (n : ℕ) (S : Finset (Fin n)) (x : BitString n) :
    (orSubsetCircuit n S).eval Unbounded.interpretation x 0 =
      decide (∃ i ∈ S, x i = true) := by
  simp only [orSubsetCircuit, Circuit.eval_oneGate, Unbounded.interpretation_or]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨S.toList[a.1], Finset.mem_toList.mp (List.getElem_mem a.2), ha⟩
  · rintro ⟨i, hiS, hxi⟩
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hiS)
    exact ⟨⟨idx, hidx⟩, by simpa [heq] using hxi⟩

/-- Every threshold function `Th_{≥ k}` with polylogarithmic cutoff `k ≤ C * (log n + 1)^c` has
uniform constant-depth polynomial-size `Unbounded` (`AC0`) circuits. -/
private theorem exists_unbounded_threshold_polylog (c C : ℕ) :
    ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ (n k : ℕ),
      k ≤ C * (Nat.log 2 n + 1) ^ c →
      ∃ Circ : Circuit Unbounded.signature n 1,
        Circ.Computes Unbounded.interpretation (single (Cslib.threshold n k)) ∧
        Circ.depth ≤ d ∧ Circ.size ≤ s n := by
  let D : ℕ := 2 * c + 2
  obtain ⟨Csym, hCsym⟩ := AltFormula.exists_of_isSymmetric_nat (d := D + 1) (by omega)
  let C' : ℕ := 8 * (C ^ 2 + 1)
  let M_const : ℕ := C' + 1
  -- Size bound: `1 + (L + 1) * (2 ^ (Csym * (M_const * logn + 1)) + 2 * L)` is
  -- polynomially bounded!
  let s (n : ℕ) : ℕ :=
    let logn := Nat.log 2 n + 1
    let L := C' * logn ^ (2 * c + 1)
    1 + (L + 1) * (2 ^ (Csym * (M_const * logn + 1)) + 2 * L)
  have hs_poly : PolynomiallyBounded s := by
    have hlog_poly : PolynomiallyBounded fun n => Nat.log 2 n + 1 :=
      polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n => by
        simp only [one_mul, pow_one]
        exact Nat.succ_le_succ (Nat.log_le_self 2 n)⟩
    have hL_poly : PolynomiallyBounded fun n => C' * (Nat.log 2 n + 1) ^ (2 * c + 1) := by
      have hpow : PolynomiallyBounded fun n => (Nat.log 2 n + 1) ^ (2 * c + 1) := by
        clear hCsym
        induction (2 * c + 1) with
        | zero => simp only [pow_zero]; exact PolynomiallyBounded.const 1
        | succ e ihe =>
          simp_rw [pow_succ]
          exact ihe.mul hlog_poly
      exact (PolynomiallyBounded.const C').mul hpow
    have hexp_poly : PolynomiallyBounded fun n =>
        2 ^ (Csym * (M_const * (Nat.log 2 n + 1) + 1)) := by
      have hbase := polynomiallyBounded_two_pow_mul_log (Csym * M_const)
      refine ((PolynomiallyBounded.const (2 ^ Csym)).mul hbase).mono
        (Filter.Eventually.of_forall fun n => ?_)
      have heq : Csym * (M_const * (Nat.log 2 n + 1) + 1) =
          Csym + Csym * M_const * (Nat.log 2 n + 1) := by ring
      dsimp only
      rw [heq, pow_add]
    exact (PolynomiallyBounded.const 1).add
      ((hL_poly.add (PolynomiallyBounded.const 1)).mul
        (hexp_poly.add ((PolynomiallyBounded.const 2).mul hL_poly)))
  refine ⟨D + 4, s, hs_poly, fun n k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) true,
      fun x => funext fun j => by simp [single],
      (Unbounded.depth_constCircuit_le _).trans (by omega), ?_⟩
    rw [Unbounded.size_constCircuit]; dsimp only [s]; omega
  · have hk1 : 1 ≤ k := by omega
    let logn : ℕ := Nat.log 2 n + 1
    have hlogn : 1 ≤ logn := Nat.succ_pos _
    let L : ℕ := C' * logn ^ (2 * c + 1)
    have hL_ge : 8 * (k ^ 2 + 1) * logn ≤ L := by
      have hk2 : k ^ 2 + 1 ≤ (C ^ 2 + 1) * logn ^ (2 * c) := by
        have h1 : k ^ 2 ≤ C ^ 2 * logn ^ (2 * c) := by
          calc k ^ 2 ≤ (C * logn ^ c) ^ 2 := Nat.pow_le_pow_left hk 2
            _ = C ^ 2 * logn ^ (2 * c) := by rw [mul_pow, ← pow_mul, mul_comm c 2]
        have h2 : 1 ≤ logn ^ (2 * c) := Nat.pow_pos hlogn
        nlinarith
      calc 8 * (k ^ 2 + 1) * logn
          ≤ 8 * ((C ^ 2 + 1) * logn ^ (2 * c)) * logn :=
            Nat.mul_le_mul_right logn (Nat.mul_le_mul_left 8 hk2)
        _ = C' * logn ^ (2 * c + 1) := by dsimp only [C']; rw [pow_succ]; ring
    -- For each `m ≤ L`, build a circuit `C_m` computing
    -- `Th_{≥ k}(OR(x|A^m_0), ..., OR(x|A^m_{m-1}))` (or constant `false` if `m < k`).
    have hbranch : ∀ m : Fin (L + 1),
        ∃ Cm : Circuit Unbounded.signature n 1,
          (∀ x : BitString n, Cm.eval Unbounded.interpretation x 0 =
            (decide (k ≤ m.1) && Cslib.threshold m.1 k
              (fun ℓ : Fin m.1 => decide (∃ i : Fin n, i.1 % m.1 = ℓ.1 ∧ x i = true)))) ∧
          Cm.depth ≤ D + 3 ∧ Cm.size ≤ 2 ^ (Csym * (M_const * logn + 1)) + 2 * L := by
      intro m
      by_cases hkm : k ≤ m.1
      · obtain ⟨g, hg_sz, hg_eval⟩ :=
          hCsym m.1 (Cslib.threshold m.1 k) (Cslib.isSymmetric_threshold k) .or
        obtain ⟨Cthr, hCthr_comp, _, hCthr_dep, hCthr_sz⟩ := AltFormula.exists_circuit .or g
        let Cor : Circuit Unbounded.signature n m.1 :=
          Circuit.pi fun ℓ : Fin m.1 =>
            orSubsetCircuit n (Finset.univ.filter fun i : Fin n => i.1 % m.1 = ℓ.1)
        refine ⟨Cthr.comp Cor, fun x => ?_, ?_, ?_⟩
        · rw [Circuit.eval_comp,
            show Cthr.eval Unbounded.interpretation (Cor.eval Unbounded.interpretation x) 0 =
              AltFormula.eval .or g (Cor.eval Unbounded.interpretation x) from
                congrFun (hCthr_comp _) 0,
            hg_eval, decide_eq_true hkm, Bool.true_and]
          congr 1; funext ℓ
          simp only [Cor, Circuit.eval_pi, orSubsetCircuit_eval]
          simp [Finset.mem_filter]
        · have hCor_dep : Cor.depth ≤ 1 :=
            Circuit.depth_pi_le _ fun _ => by simp [orSubsetCircuit]
          exact (Circuit.depth_comp_le _ _).trans (by omega)
        · have hroot_le : Nat.nthRoot D m.1 ≤ M_const * logn := by
            have hDpos : D ≠ 0 := by omega
            have hpow_le : (Nat.nthRoot D m.1) ^ D ≤ (M_const * logn) ^ D := by
              have h1 : (Nat.nthRoot D m.1) ^ D ≤ m.1 := Nat.pow_nthRoot_le_iff.mpr (Or.inl hDpos)
              have hmL : m.1 ≤ L := by omega
              have hL_le : L ≤ (M_const * logn) ^ D := by
                have hC'M : C' ≤ M_const ^ D :=
                  (Nat.le_succ C').trans (Nat.le_self_pow hDpos M_const)
                have hlogD : logn ^ (2 * c + 1) ≤ logn ^ D :=
                  Nat.pow_le_pow_right hlogn (by omega)
                calc L = C' * logn ^ (2 * c + 1) := rfl
                  _ ≤ M_const ^ D * logn ^ D := Nat.mul_le_mul hC'M hlogD
                  _ = (M_const * logn) ^ D := (mul_pow _ _ _).symm
              exact h1.trans (hmL.trans hL_le)
            by_contra hgt; push Not at hgt
            have : (M_const * logn) ^ D < (Nat.nthRoot D m.1) ^ D :=
              Nat.pow_lt_pow_left hgt hDpos
            omega
          have hCor_sz : Cor.size = m.1 := by simp [Cor, orSubsetCircuit]
          have hg_bound : g.size ≤ 2 ^ (Csym * (M_const * logn + 1)) :=
            hg_sz.trans (Nat.pow_le_pow_right (by norm_num)
              (Nat.mul_le_mul_left Csym (Nat.succ_le_succ hroot_le)))
          rw [Circuit.size_comp, hCthr_sz, hCor_sz]
          omega
      · refine ⟨Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false, fun x => by
          simp [hkm], (Unbounded.depth_constCircuit_le _).trans (by omega), ?_⟩
        rw [Unbounded.size_constCircuit]
        have : 1 ≤ 2 ^ (Csym * (M_const * logn + 1)) := Nat.one_le_two_pow
        omega
    choose Cm hCm_eval hCm_dep hCm_sz using hbranch
    let Ctop : Circuit Unbounded.signature n 1 :=
      (Circuit.oneGate (Unbounded.Op.or (L + 1)) id).comp (Circuit.pi Cm)
    refine ⟨Ctop, fun x => funext fun j => ?_, ?_, ?_⟩
    · rw [Subsingleton.elim j 0, single_apply]
      simp only [Ctop, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_or,
        Circuit.eval_pi, id_eq]
      simp_rw [hCm_eval _ x]
      rw [threshold_eq_or_mod_hash hk1 hL_ge x]
      apply Bool.eq_iff_iff.mpr
      simp
    · have hpi_dep : (Circuit.pi Cm).depth ≤ D + 3 := Circuit.depth_pi_le Cm hCm_dep
      exact (Circuit.depth_comp_le _ _).trans (by simp; omega)
    · rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
      have hsum : ∑ m : Fin (L + 1), (Cm m).size ≤
          (L + 1) * (2 ^ (Csym * (M_const * logn + 1)) + 2 * L) := by
        calc ∑ m : Fin (L + 1), (Cm m).size
            ≤ ∑ _m : Fin (L + 1), (2 ^ (Csym * (M_const * logn + 1)) + 2 * L) :=
              Finset.sum_le_sum fun m _ => hCm_sz m
          _ = (L + 1) * (2 ^ (Csym * (M_const * logn + 1)) + 2 * L) := by simp
      exact (Nat.add_comm _ 1).trans_le (Nat.add_le_add_left hsum 1)

/-- Negating all inputs of an `Unbounded` circuit adds `1` to depth and `n` to size. -/
private def negInputsCircuit {n : ℕ} (C : Circuit Unbounded.signature n 1) :
    Circuit Unbounded.signature n 1 :=
  C.comp (Circuit.pi fun i : Fin n => Circuit.oneGate .not fun _ => i)

private theorem negInputsCircuit_eval {n : ℕ} (C : Circuit Unbounded.signature n 1)
    (x : BitString n) :
    (negInputsCircuit C).eval Unbounded.interpretation x 0 =
      C.eval Unbounded.interpretation (fun i => !x i) 0 := by
  simp [negInputsCircuit]

/-- Backward direction of Moran / Brustmann–Wegener: every symmetric language that is constant on
`[k(n), n - k(n)]` for some polylogarithmic `k(n)` lies in `AC0`. -/
private theorem mem_AC0_of_isMiddleConstant (L : Language Bool)
    (hsym : ∀ n, BooleanFunction.IsSymmetric (L.slice n))
    (hmid : ∃ c C : ℕ, ∀ n : ℕ,
      let k := C * (Nat.log 2 n + 1) ^ c
      ∀ (x y : BitString n),
        k ≤ weight x → weight x ≤ n - k →
        k ≤ weight y → weight y ≤ n - k →
        L.slice n x = L.slice n y) :
    L ∈ AC0 := by
  obtain ⟨c, C, hC⟩ := hmid
  obtain ⟨dT, sT, hsT_poly, hT⟩ := exists_unbounded_threshold_polylog c (C + 2)
  -- First build `Th_{≥ k}` for both `k ≤ K + 1` and `k ≥ n - (K + 1)` where `K = C*(log n + 1)^c`.
  have hT_both : ∀ (n k : ℕ),
      let K := C * (Nat.log 2 n + 1) ^ c
      (k ≤ K + 1 ∨ n - K ≤ k) →
      ∃ Circ : Circuit Unbounded.signature n 1,
        Circ.Computes Unbounded.interpretation (single (Cslib.threshold n k)) ∧
        Circ.depth ≤ dT + 2 ∧ Circ.size ≤ sT n + n + 1 := by
    intro n k K hrange
    have hK_le : K + 1 ≤ (C + 2) * (Nat.log 2 n + 1) ^ c := by
      have hpos : 1 ≤ (Nat.log 2 n + 1) ^ c := Nat.pow_pos (Nat.succ_pos _)
      dsimp only [K]; nlinarith
    rcases hrange with hlo | hhi
    · obtain ⟨Circ, hc, hd, hs⟩ := hT n k (hlo.trans hK_le)
      exact ⟨Circ, hc, by omega, by omega⟩
    · by_cases hkn : n < k
      · refine ⟨Unbounded.constCircuit (Signature.Hom.id Unbounded.signature) false,
          fun x => funext fun j => ?_,
          (Unbounded.depth_constCircuit_le _).trans (by omega), ?_⟩
        · rw [Subsingleton.elim j 0, single_apply, Unbounded.eval_constCircuit]
          symm; rw [Cslib.threshold_apply, decide_eq_false_iff_not]
          have := weight_le_length x; omega
        · rw [Unbounded.size_constCircuit]; omega
      · -- `k = n - j` with `j = n - k ≤ K`, so `Th_{≥ k}(x) = !Th_{≥ j + 1}(!x)`!
        let j := n - k
        have hj1 : j + 1 ≤ (C + 2) * (Nat.log 2 n + 1) ^ c := by omega
        obtain ⟨Circ, hc, hd, hs⟩ := hT n (j + 1) hj1
        refine ⟨Unbounded.notCircuit (Signature.Hom.id Unbounded.signature) (negInputsCircuit Circ),
          fun x => funext fun o => ?_, ?_, ?_⟩
        · rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_notCircuit, negInputsCircuit_eval,
            show Circ.eval Unbounded.interpretation (fun i => !x i) 0 =
              Cslib.threshold n (j + 1) (fun i => !x i) from congrFun (hc _) 0]
          have hwt_not : weight (fun i => !x i) + weight x = n := by
            rw [weight, weight]
            have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => (!x i) = true)
                (Finset.univ.filter fun i : Fin n => x i = true) := by
              rw [Finset.disjoint_left]; intro i h1 h2
              have h1' := (Finset.mem_filter.mp h1).2
              have h2' := (Finset.mem_filter.mp h2).2
              simp [h2'] at h1'
            rw [← Finset.card_union_of_disjoint hdisj]
            have hun : (Finset.univ.filter fun i : Fin n => (!x i) = true) ∪
                (Finset.univ.filter fun i : Fin n => x i = true) = Finset.univ := by
              ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases x i <;> simp
            rw [hun, Finset.card_univ, Fintype.card_fin]
          rw [Cslib.threshold_apply, Cslib.threshold_apply]
          apply Bool.eq_iff_iff.mpr; simp only [Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq]; omega
        · have hneg_dep : (negInputsCircuit Circ).depth ≤ Circ.depth + 1 := by
            have hpi : (Circuit.pi fun i : Fin n =>
                Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not fun _ => i).depth ≤ 1 :=
              Circuit.depth_pi_le _ fun _ => by simp
            exact (Circuit.depth_comp_le _ _).trans (by omega)
          exact (Unbounded.depth_notCircuit_le _).trans (by omega)
        · have hneg_sz : (negInputsCircuit Circ).size = Circ.size + n := by
            simp [negInputsCircuit, add_comm]
          rw [Unbounded.size_notCircuit, hneg_sz]; omega
  -- Next build `EX_k` for all `k` with `k ≤ K` or `n - K ≤ k`!
  have hEX : ∀ (n k : ℕ),
      let K := C * (Nat.log 2 n + 1) ^ c
      (k ≤ K ∨ n - K ≤ k) →
      ∃ Circ : Circuit Unbounded.signature n 1,
        Circ.Computes Unbounded.interpretation (single (exactWeightFn n k)) ∧
        Circ.depth ≤ dT + 4 ∧ Circ.size ≤ 2 * (sT n + n + 1) + 2 := by
    intro n k K hrange
    have hr1 : k ≤ K + 1 ∨ n - K ≤ k := hrange.imp (by omega) id
    have hr2 : k + 1 ≤ K + 1 ∨ n - K ≤ k + 1 := hrange.imp (by omega) (by omega)
    obtain ⟨C1, hc1, hd1, hs1⟩ := hT_both n k hr1
    obtain ⟨C2, hc2, hd2, hs2⟩ := hT_both n (k + 1) hr2
    refine ⟨Unbounded.binCircuit (Signature.Hom.id Unbounded.signature) (.and 2) rfl C1
      (Unbounded.notCircuit (Signature.Hom.id Unbounded.signature) C2),
      fun x => funext fun o => ?_, ?_, ?_⟩
    · rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_binCircuit_and,
        Unbounded.eval_notCircuit,
        show C1.eval Unbounded.interpretation x 0 = Cslib.threshold n k x from congrFun (hc1 x) 0,
        show C2.eval Unbounded.interpretation x 0 = Cslib.threshold n (k + 1) x from
          congrFun (hc2 x) 0]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', Cslib.threshold_apply, decide_eq_true_eq,
        decide_eq_false_iff_not, exactWeightFn_eq_true_iff]
      omega
    · have hnot : (Unbounded.notCircuit (Signature.Hom.id Unbounded.signature) C2).depth ≤ dT + 3 :=
        (Unbounded.depth_notCircuit_le _).trans (by omega)
      exact (Unbounded.depth_binCircuit_le _ _ _ _).trans (by omega)
    · rw [Unbounded.size_binCircuit, Unbounded.size_notCircuit]; omega
  -- Finally assemble `L.slice n`!
  let sFull (n : ℕ) : ℕ :=
    (2 * (C * (Nat.log 2 n + 1) ^ c) + 2) * (2 * (sT n + n + 1) + 2) + 2
  have hsFull_poly : PolynomiallyBounded sFull := by
    have hlog_poly : PolynomiallyBounded fun n => Nat.log 2 n + 1 :=
      polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n => by
        simp only [one_mul, pow_one]
        exact Nat.succ_le_succ (Nat.log_le_self 2 n)⟩
    have hK_poly : PolynomiallyBounded fun n => C * (Nat.log 2 n + 1) ^ c := by
      have hpow : PolynomiallyBounded fun n => (Nat.log 2 n + 1) ^ c := by
        clear hC hT hT_both hEX
        induction c with
        | zero => simp only [pow_zero]; exact PolynomiallyBounded.const 1
        | succ e ihe => simp_rw [pow_succ]; exact ihe.mul hlog_poly
      exact (PolynomiallyBounded.const C).mul hpow
    have h1 := ((PolynomiallyBounded.const 2).mul hK_poly).add (PolynomiallyBounded.const 2)
    have h2 := ((PolynomiallyBounded.const 2).mul
      ((hsT_poly.add PolynomiallyBounded.id).add (PolynomiallyBounded.const 1))).add
        (PolynomiallyBounded.const 2)
    exact (h1.mul h2).add (PolynomiallyBounded.const 2)
  refine ConstDepth.mem_iff.mpr ⟨dT + 6, sFull, hsFull_poly, fun n => ?_⟩
  let K : ℕ := C * (Nat.log 2 n + 1) ^ c
  -- Determine the common value `v_mid` on `[K, n - K]` (or `false` if `n < 2 * K`).
  let stdStr (w : ℕ) : BitString n := fun i => decide (i.1 < w)
  have hstd_wt : ∀ w ≤ n, weight (stdStr w) = w := fun w hwn => by
    rw [weight]
    exact (Finset.card_bij
      (fun i hi => (⟨i.1, of_decide_eq_true (Finset.mem_filter.mp hi).2⟩ : Fin w))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true j.2⟩, Fin.ext rfl⟩)).trans
      (Fintype.card_fin w)
  let v_mid : Bool := if h : 2 * K ≤ n then L.slice n (stdStr K) else false
  -- Set of boundary weights `w ∈ [0, n]` where `L.slice n (stdStr w) ≠ v_mid`:
  let S : Finset ℕ :=
    ((Finset.range (min (K + 1) (n + 1))) ∪ (Finset.Icc (n - K) n)).filter fun w =>
      L.slice n (stdStr w) ≠ v_mid
  have hS_card : #S ≤ 2 * K + 2 := by
    calc #S ≤ #((Finset.range (min (K + 1) (n + 1))) ∪ (Finset.Icc (n - K) n)) :=
          Finset.card_filter_le _ _
      _ ≤ #(Finset.range (min (K + 1) (n + 1))) + #(Finset.Icc (n - K) n) :=
          Finset.card_union_le _ _
      _ ≤ (K + 1) + (K + 1) := by
          rw [Finset.card_range, Nat.card_Icc]; omega
      _ = 2 * K + 2 := by omega
  let Slist : List ℕ := S.toList
  have hSlist_len : Slist.length ≤ 2 * K + 2 := by
    simpa [Slist] using hS_card
  have hSlist_mem : ∀ j : Fin Slist.length,
      Slist[j.1] ≤ K ∨ n - K ≤ Slist[j.1] := fun j => by
    have hm := Finset.mem_toList.mp (List.getElem_mem j.2)
    have hu := (Finset.mem_filter.mp hm).1
    rcases Finset.mem_union.mp hu with h1 | h2
    · rw [Finset.mem_range] at h1; exact Or.inl (by omega)
    · rw [Finset.mem_Icc] at h2; exact Or.inr h2.1
  have hCex : ∀ j : Fin Slist.length,
      ∃ Cj : Circuit Unbounded.signature n 1,
        Cj.Computes Unbounded.interpretation (single (exactWeightFn n Slist[j.1])) ∧
        Cj.depth ≤ dT + 4 ∧ Cj.size ≤ 2 * (sT n + n + 1) + 2 :=
    fun j => hEX n Slist[j.1] (hSlist_mem j)
  choose Cj hCj_comp hCj_dep hCj_sz using hCex
  let Cor : Circuit Unbounded.signature n 1 :=
    (Circuit.oneGate (Unbounded.Op.or Slist.length) id).comp (Circuit.pi Cj)
  have hCor_eval : ∀ x : BitString n,
      Cor.eval Unbounded.interpretation x 0 = decide (L.slice n x ≠ v_mid) := by
    intro x
    simp only [Cor, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_or,
      Circuit.eval_pi, id_eq]
    have hval : ∀ j : Fin Slist.length,
        (Cj j).eval Unbounded.interpretation x 0 = exactWeightFn n Slist[j.1] x :=
      fun j => congrFun (hCj_comp j x) 0
    simp_rw [hval]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, exactWeightFn_eq_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      have hm := Finset.mem_toList.mp (List.getElem_mem j.2)
      have hne := (Finset.mem_filter.mp hm).2
      have hle_n : Slist[j.1] ≤ n := by rw [← hj]; exact weight_le_length x
      have heq : L.slice n x = L.slice n (stdStr Slist[j.1]) :=
        hsym n _ _ (hj.trans (hstd_wt Slist[j.1] hle_n).symm)
      rwa [heq]
    · intro hne
      have hwn : weight x ≤ n := weight_le_length x
      have hmem_range : weight x ∈ Finset.range (min (K + 1) (n + 1)) ∪ Finset.Icc (n - K) n := by
        by_cases hmid_x : K ≤ weight x ∧ weight x ≤ n - K
        · exfalso
          have h2K : 2 * K ≤ n := by omega
          have heq := hC n x (stdStr K) hmid_x.1 hmid_x.2
            (by rw [hstd_wt K (by omega)]) (by rw [hstd_wt K (by omega)]; omega)
          exact hne (by simpa [v_mid, h2K] using heq)
        · simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
          omega
      have hmemS : weight x ∈ S := by
        refine Finset.mem_filter.mpr ⟨hmem_range, ?_⟩
        rwa [hsym n _ _ (hstd_wt (weight x) hwn)]
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hmemS)
      exact ⟨⟨idx, hidx⟩, heq.symm⟩
  have hCor_dep : Cor.depth ≤ dT + 5 :=
    (Circuit.depth_comp_le _ _).trans (by
      have := Circuit.depth_pi_le Cj hCj_dep; simp; omega)
  have hCor_sz : Cor.size ≤ (2 * K + 2) * (2 * (sT n + n + 1) + 2) + 1 := by
    rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
    have hsum : ∑ j : Fin Slist.length, (Cj j).size ≤
        Slist.length * (2 * (sT n + n + 1) + 2) := by
      calc ∑ j : Fin Slist.length, (Cj j).size
          ≤ ∑ _j : Fin Slist.length, (2 * (sT n + n + 1) + 2) :=
            Finset.sum_le_sum fun j _ => hCj_sz j
        _ = Slist.length * (2 * (sT n + n + 1) + 2) := by simp
    have hmul : Slist.length * (2 * (sT n + n + 1) + 2) ≤
        (2 * K + 2) * (2 * (sT n + n + 1) + 2) := Nat.mul_le_mul_right _ hSlist_len
    exact Nat.add_le_add_right (hsum.trans hmul) 1
  cases hv : v_mid with
  | false =>
    refine ⟨Cor, fun x => funext fun o => ?_, by omega,
      by dsimp only [sFull, K] at hCor_sz ⊢; omega⟩
    rw [Subsingleton.elim o 0, single_apply, hCor_eval x, hv]
    cases L.slice n x <;> rfl
  | true =>
    refine ⟨Unbounded.notCircuit (Signature.Hom.id Unbounded.signature) Cor,
      fun x => funext fun o => ?_,
      (Unbounded.depth_notCircuit_le _).trans (by omega),
      by rw [Unbounded.size_notCircuit]; dsimp only [sFull, K] at hCor_sz ⊢; omega⟩
    rw [Subsingleton.elim o 0, single_apply, Unbounded.eval_notCircuit, hCor_eval x, hv]
    cases L.slice n x <;> rfl

/-! ### Characterization of $\mathsf{SymAC}^0$ (`thm:symAC0characterization`) -/

/-- **Theorem `thm:symAC0characterization`** (`arXiv:2601.03243`, §3.2; Moran 1987,
Brustmann–Wegener 1987): a symmetric language `L` lies in `AC0` if and only if each slice
`L.slice n` is constant on the middle Hamming weights `[k(n), n - k(n)]` for some polylogarithmic
cutoff `k(n) = C · (⌊log₂ n⌋ + 1)^c`. -/
theorem thm_symAC0characterization (L : Language Bool)
    (hsym : ∀ n, BooleanFunction.IsSymmetric (L.slice n)) :
    L ∈ AC0 ↔
      ∃ c C : ℕ, ∀ n : ℕ,
        let k := C * (Nat.log 2 n + 1) ^ c
        ∀ (x y : BitString n),
          k ≤ weight x → weight x ≤ n - k →
          k ≤ weight y → weight y ≤ n - k →
          L.slice n x = L.slice n y :=
  ⟨isMiddleConstant_of_mem_AC0 L hsym, mem_AC0_of_isMiddleConstant L hsym⟩

end Papers.arxiv_2601_03243
