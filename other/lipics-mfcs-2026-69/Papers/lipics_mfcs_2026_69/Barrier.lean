module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, "On the Tension Between
   Full-Rankness and Self-Reducibility for Set-Multilinear Polynomials", lipics-mfcs-2026-69, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2026.69. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2026_69.Definitions
public import Papers.lipics_mfcs_2026_69.Propagation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Barrier: Key Rank Inequality, Strong Barrier, Robust Barrier, and Programmatic Barrier

This module formalizes Section 3 and Appendix A:

* **Lemma 13** (`key_rank_inequality`, `key_rank_inequality_uniform`): for every balanced word `u`
  and every width-`w` `S`-decomposition of `g`, `w ≥ relrk_u(g) * 2 ^ |u_S|`.
* **Theorem 14** (`strong_barrier`, `strong_barrier_uniform`): every full-rank set-multilinear
  polynomial has `S`-decomposition width at least `n ^ min |S| (d - |S|)`.
* **Hypergeometric anti-concentration** (`card_balanced_inter_eq`, `card_balanced_inter_eq_le`,
  `card_balanced_small_imbalance_le`): elementary central-binomial bounds yielding
  `Pr[|u_S| < 2 γ k √d] ≤ 2 √2 γ / ε + √2 / (ε √d)`.
* **Counterexample to unguarded literal Theorem 15** (`theorem15_unguarded_counterexample`):
  at `d = 4`, `k = 1`, `n = 2`, `S = {0, 1}`, `α = 1`, `ρ = 2/3`, `ε = 1/2`, the rank-1 product
  `g = (x_{0,0} x_{1,0} + x_{0,1} x_{1,1})(x_{2,0} x_{3,0} + x_{2,1} x_{3,1})` has width `w = 1`
  yet satisfies `relrk_u(g) = 1` on `4 / 6 = 2 / 3` of all balanced words, violating
  `w ≥ α * n ^ (c * √d)` for every `c > 0`.
* **Theorem 15 (repaired)** (`robust_barrier`): for even `d` satisfying `32 / (ρ ε)^2 ≤ d`,
  `(α, ρ)`-approximate full-rankness forces `S`-decomposition width at least
  `α * n ^ (robustBarrierConst ρ ε * √d)` with `robustBarrierConst ρ ε = ρ ε / (4 √2) > 0`.
* **Corollary 16** (`programmatic_barrier`, `programmatic_barrier_poly_midpoint`): no polynomial
  family simultaneously achieves approximate full-rankness and `n ^ o(√d)` balanced
  `S`-decomposition width (in particular, polynomial-width midpoint decomposition).
-/

public section

open MvPolynomial Cslib.Circuits.Arithmetic

namespace Papers.lipics_mfcs_2026_69

/-! ### Lemma 13: Key rank inequality -/

section KeyInequality

variable {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}

/-- General uniform-block imbalance bound on a subset `S` for any bipartition `(A, Aᶜ)`. -/
private theorem relRank_le_pow_half_imbalance {blk : σ → Fin d} {n : ℕ} (hn : 1 ≤ n)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = n)
    (A S : Finset (Fin d)) (f : MvPolynomial σ K) :
    relRank blk (A ∩ S) (Aᶜ ∩ S) f ≤
      (n : ℝ) ^ (-(((A ∩ S).card : ℤ) - ((Aᶜ ∩ S).card : ℤ)).natAbs / (2 : ℝ)) := by
  set a := (A ∩ S).card
  set b := (Aᶜ ∩ S).card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcardA : (Fintype.card (BlockChoice blk (A ∩ S)) : ℝ) = (n : ℝ) ^ (a : ℝ) := by
    rw [card_blockChoice_uniform hblk]
    norm_cast
  have hcardB : (Fintype.card (BlockChoice blk (Aᶜ ∩ S)) : ℝ) = (n : ℝ) ^ (b : ℝ) := by
    rw [card_blockChoice_uniform hblk]
    norm_cast
  have habs : ((((a : ℤ) - (b : ℤ)).natAbs : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs, Int.cast_abs]
    push_cast
    rfl
  by_cases hab : a ≤ b
  · refine (relRank_le_sqrt_rows_div_cols blk _ _ f).trans_eq ?_
    rw [hcardA, hcardB, ← Real.rpow_sub hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    congr 1
    rw [habs, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hab))]
    ring
  · refine (relRank_le_sqrt_cols_div_rows blk _ _ f).trans_eq ?_
    rw [hcardA, hcardB, ← Real.rpow_sub hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    congr 1
    have hba : b ≤ a := Nat.le_of_not_le hab
    rw [habs, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba))]
    ring

/-- **Key rank inequality (general uniform block size `n ≥ 1`)**: for any balanced subset `A`
(`A.card = Aᶜ.card`) and any width-`w` `S`-decomposition of `g`,
`relRank blk A Aᶜ g * n ^ |(A ∩ S).card - (Aᶜ ∩ S).card| ≤ w`. -/
public theorem key_rank_inequality_uniform {blk : σ → Fin d} {n : ℕ} (hn : 1 ≤ n)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = n)
    {A S : Finset (Fin d)} (hbal : A.card = Aᶜ.card) {g : MvPolynomial σ K} {w : ℕ}
    (hdec : HasSDecomposition blk S g w) :
    relRank blk A Aᶜ g *
        (n : ℝ) ^ ((((A ∩ S).card : ℤ) - ((Aᶜ ∩ S).card : ℤ)).natAbs) ≤ (w : ℝ) := by
  classical
  rcases hdec with ⟨L, R, hL, hR, rfl⟩
  have hbal_diff : ((A ∩ Sᶜ).card : ℤ) - ((Aᶜ ∩ Sᶜ).card : ℤ) =
      -(((A ∩ S).card : ℤ) - ((Aᶜ ∩ S).card : ℤ)) := by
    have hA : (A ∩ S).card + (A ∩ Sᶜ).card = A.card := by
      have hdisj : Disjoint (A ∩ S) (A ∩ Sᶜ) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.disjoint_left.mp disjoint_compl_right (Finset.mem_inter.mp hx1).2
            (Finset.mem_inter.mp hx2).2
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ]
    have hAc : (Aᶜ ∩ S).card + (Aᶜ ∩ Sᶜ).card = Aᶜ.card := by
      have hdisj : Disjoint (Aᶜ ∩ S) (Aᶜ ∩ Sᶜ) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.disjoint_left.mp disjoint_compl_right (Finset.mem_inter.mp hx1).2
            (Finset.mem_inter.mp hx2).2
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ]
    omega
  set m : ℕ := (((A ∩ S).card : ℤ) - ((Aᶜ ∩ S).card : ℤ)).natAbs
  have hm_compl : (((A ∩ Sᶜ).card : ℤ) - ((Aᶜ ∩ Sᶜ).card : ℤ)).natAbs = m := by
    rw [hbal_diff, Int.natAbs_neg]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ j : Fin w, relRank blk A Aᶜ (L j * R j) ≤ (n : ℝ) ^ (-(m : ℝ)) := by
    intro j
    have hmul : relRank blk A Aᶜ (L j * R j) =
        relRank blk (A ∩ S) (Aᶜ ∩ S) (L j) * relRank blk (A ∩ Sᶜ) (Aᶜ ∩ Sᶜ) (R j) := by
      refine relRank_mul (hL j) (hR j) disjoint_compl_right ?_ ?_ <;>
        rw [Finset.union_compl] <;> exact Finset.subset_univ _
    rw [hmul]
    have h1 := relRank_le_pow_half_imbalance hn hblk A S (L j)
    have h2 := relRank_le_pow_half_imbalance hn hblk A Sᶜ (R j)
    rw [hm_compl] at h2
    calc relRank blk (A ∩ S) (Aᶜ ∩ S) (L j) * relRank blk (A ∩ Sᶜ) (Aᶜ ∩ Sᶜ) (R j)
        ≤ (n : ℝ) ^ (-(m : ℝ) / 2) * (n : ℝ) ^ (-(m : ℝ) / 2) :=
          mul_le_mul h1 h2 (relRank_nonneg _ _ _ _) (by positivity)
      _ = (n : ℝ) ^ (-(m : ℝ)) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
  have hsum_le : ∀ (t : Finset (Fin w)),
      relRank blk A Aᶜ (∑ j ∈ t, L j * R j) ≤ ∑ j ∈ t, relRank blk A Aᶜ (L j * R j) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (relRank_add_le blk A Aᶜ _ _).trans (add_le_add le_rfl ih)
  have hrel : relRank blk A Aᶜ (∑ j : Fin w, L j * R j) ≤ (w : ℝ) * (n : ℝ) ^ (-(m : ℝ)) := by
    calc relRank blk A Aᶜ (∑ j : Fin w, L j * R j)
        ≤ ∑ j : Fin w, relRank blk A Aᶜ (L j * R j) := hsum_le Finset.univ
      _ ≤ ∑ _j : Fin w, (n : ℝ) ^ (-(m : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
      _ = (w : ℝ) * (n : ℝ) ^ (-(m : ℝ)) := by simp
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  calc relRank blk A Aᶜ (∑ j : Fin w, L j * R j) * (n : ℝ) ^ m
      ≤ ((w : ℝ) * (n : ℝ) ^ (-(m : ℝ))) * (n : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hrel hpow_pos.le
    _ = (w : ℝ) * ((n : ℝ) ^ (-(m : ℝ)) * (n : ℝ) ^ (m : ℝ)) := by
        rw [Real.rpow_natCast, mul_assoc]
    _ = (w : ℝ) := by
        rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]

/-- **Lemma 13 (Key inequality)**: let `n = 2 ^ k` with `k ≥ 1`, let `g` be set-multilinear over
`d` blocks of size `n`, and suppose `g` admits an `S`-decomposition of width `w`. Then for every
balanced `{+k, -k}`-word `u`, `w ≥ relrk_u(g) * 2 ^ |u_S|`. -/
public theorem key_rank_inequality {blk : σ → Fin d} {k : ℕ} (hk : 1 ≤ k)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = 2 ^ k)
    {S : Finset (Fin d)} {g : MvPolynomial σ K} {w : ℕ}
    (hdec : HasSDecomposition blk S g w) {u : Fin d → ℤ}
    (hu : u ∈ balancedUniformWords d k) :
    relrk blk u g * (2 : ℝ) ^ (wordSum u S).natAbs ≤ (w : ℝ) := by
  obtain ⟨hunif, hbal⟩ := (mem_balancedUniformWords hk).mp hu
  have hbal_card : (wordPos u).card = (wordPos u)ᶜ.card := by
    rw [compl_wordPos]
    exact (isBalancedWord_iff_card_pos_eq_neg hk hunif).mp hbal
  have hn : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hkey := key_rank_inequality_uniform hn hblk hbal_card hdec
  rw [compl_wordPos] at hkey
  have hsum_eq : wordSum u S =
      (k : ℤ) * (((wordPos u ∩ S).card : ℤ) - ((wordNeg u ∩ S).card : ℤ)) :=
    wordSum_eq_mul_sub hk hunif S
  have hnatAbs : (wordSum u S).natAbs =
      k * (((wordPos u ∩ S).card : ℤ) - ((wordNeg u ∩ S).card : ℤ)).natAbs := by
    rw [hsum_eq, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hnatAbs, pow_mul]
  simpa [relrk_eq_relRank] using hkey

end KeyInequality

/-! ### Theorem 14: Strong barrier -/

section StrongBarrier

variable {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}

/-- **Theorem 14 (Strong barrier, arbitrary uniform block size `n ≥ 1`)**: if
`relRank blk A Aᶜ g = 1` for every balanced subset `A` of size `d / 2`, then every
`S`-decomposition of `g` has width at least `n ^ min |S| (d - |S|)`. -/
public theorem strong_barrier_uniform {blk : σ → Fin d} {n : ℕ} (hn : 1 ≤ n)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = n)
    (hd : Even d) {g : MvPolynomial σ K}
    (hfull : ∀ A : Finset (Fin d), A.card = d / 2 → relRank blk A Aᶜ g = 1)
    (S : Finset (Fin d)) {w : ℕ} (hdec : HasSDecomposition blk S g w) :
    n ^ min S.card (d - S.card) ≤ w := by
  have hhalf : ∀ T : Finset (Fin d), T.card ≤ d / 2 → HasSDecomposition blk T g w →
      n ^ T.card ≤ w := by
    intro T hT hTdec
    have hcompl_card : Tᶜ.card = d - T.card := by
      have := Finset.card_add_card_compl T
      rw [Fintype.card_fin] at this
      omega
    have hle : d / 2 - T.card ≤ Tᶜ.card := by
      rcases hd with ⟨m, rfl⟩
      omega
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hle
    have hdisj : Disjoint T U :=
      Finset.disjoint_left.mpr fun x hxT hxU =>
        Finset.mem_compl.mp (hUT hxU) hxT
    set A := T ∪ U
    have hAcard : A.card = d / 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      omega
    have hbal : A.card = Aᶜ.card := by
      have := Finset.card_add_card_compl A
      rw [Fintype.card_fin, hAcard] at this
      rcases hd with ⟨m, rfl⟩
      omega
    have hkey := key_rank_inequality_uniform hn hblk hbal hTdec
    rw [hfull A hAcard, one_mul] at hkey
    have hAT : A ∩ T = T := Finset.inter_eq_right.mpr Finset.subset_union_left
    have hAcT : Aᶜ ∩ T = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and]
      intro hxA hxT
      exact hxA (Finset.mem_union_left U hxT)
    rw [hAT, hAcT, Finset.card_empty] at hkey
    simp only [Nat.cast_zero, sub_zero, Int.natAbs_natCast] at hkey
    exact_mod_cast hkey
  by_cases hS : S.card ≤ d - S.card
  · have hmin : min S.card (d - S.card) = S.card := min_eq_left hS
    rw [hmin]
    refine hhalf S ?_ hdec
    rcases hd with ⟨m, rfl⟩
    omega
  · have hS' : d - S.card ≤ S.card := Nat.le_of_not_le hS
    have hmin : min S.card (d - S.card) = d - S.card := min_eq_right hS'
    have hSc : Sᶜ.card = d - S.card := by
      have := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at this
      omega
    rw [hmin, ← hSc]
    refine hhalf Sᶜ ?_ hdec.compl
    rcases hd with ⟨m, rfl⟩
    omega

/-- **Theorem 14 (Strong barrier)**: if `g` is full-rank over `d` blocks of size `n = 2 ^ k`
(`d` even, `k ≥ 1`), then every `S`-decomposition of `g` has width at least
`(2 ^ k) ^ min |S| (d - |S|)`. -/
public theorem strong_barrier {blk : σ → Fin d} {k : ℕ} (hk : 1 ≤ k)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = 2 ^ k)
    (hd : Even d) {g : MvPolynomial σ K} (hfull : IsFullRank blk k g)
    (S : Finset (Fin d)) {w : ℕ} (hdec : HasSDecomposition blk S g w) :
    (2 ^ k) ^ min S.card (d - S.card) ≤ w := by
  refine strong_barrier_uniform (Nat.one_le_pow k 2 (by norm_num)) hblk hd ?_ S hdec
  intro A hA
  have hu : signWordOfSubset k A ∈ balancedUniformWords d k := by
    rw [mem_balancedUniformWords hk]
    refine ⟨signWordOfSubset_isUniform k A, ?_⟩
    rw [isBalancedWord_iff_even_and_card_pos hk (signWordOfSubset_isUniform k A),
      wordPos_signWordOfSubset hk]
    exact ⟨hd, hA⟩
  have h1 := hfull (signWordOfSubset k A) hu
  rwa [relrk_eq_relRank, wordPos_signWordOfSubset hk, wordNeg_signWordOfSubset hk] at h1

/-- **Theorem 14** stated for `minSDecompWidth`. -/
public theorem strong_barrier_minWidth {blk : σ → Fin d} {k : ℕ} (hk : 1 ≤ k)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = 2 ^ k)
    (hd : Even d) {g : MvPolynomial σ K} (hg : IsSetMultilinear blk Finset.univ g)
    (hfull : IsFullRank blk k g) (S : Finset (Fin d)) :
    (2 ^ k) ^ min S.card (d - S.card) ≤ minSDecompWidth blk S g := by
  rw [minSDecompWidth_eq_rank_relMatrix S hg]
  exact strong_barrier hk hblk hd hfull S (hasSDecomposition_rank_relMatrix S hg)

end StrongBarrier

/-! ### Elementary central binomial bounds and hypergeometric anti-concentration -/

section HypergeometricAntiConcentration

/-- Central binomial recurrence `(2 * (r + 1)).choose (r + 1) * (r + 1) =
(4 * r + 2) * (2 * r).choose r`. -/
private theorem choose_two_mul_succ_mul (r : ℕ) :
    (2 * (r + 1)).choose (r + 1) * (r + 1) = (4 * r + 2) * (2 * r).choose r := by
  have h := Nat.succ_mul_centralBinom_succ r
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  linarith

/-- Elementary induction: `choose (2 r) r ^ 2 * (2 r + 1) ≤ (4 ^ r) ^ 2` for all `r ≥ 1`. -/
private theorem choose_two_mul_sq_mul_le (r : ℕ) (hr : 1 ≤ r) :
    (2 * r).choose r ^ 2 * (2 * r + 1) ≤ (4 ^ r) ^ 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0; decide
    · have ih' := ih (by omega)
      have hrec := choose_two_mul_succ_mul r
      have hpos : 0 < (r + 1) ^ 2 := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      have hlhs : (2 * (r + 1)).choose (r + 1) ^ 2 * (2 * (r + 1) + 1) * (r + 1) ^ 2 =
          ((4 * r + 2) ^ 2 * (2 * r + 3)) * (2 * r).choose r ^ 2 := by
        calc (2 * (r + 1)).choose (r + 1) ^ 2 * (2 * (r + 1) + 1) * (r + 1) ^ 2
            = ((2 * (r + 1)).choose (r + 1) * (r + 1)) ^ 2 * (2 * r + 3) := by ring
          _ = ((4 * r + 2) * (2 * r).choose r) ^ 2 * (2 * r + 3) := by rw [hrec]
          _ = ((4 * r + 2) ^ 2 * (2 * r + 3)) * (2 * r).choose r ^ 2 := by ring
      have hpoly : (4 * r + 2) ^ 2 * (2 * r + 3) ≤ 16 * (r + 1) ^ 2 * (2 * r + 1) := by
        nlinarith
      calc (2 * (r + 1)).choose (r + 1) ^ 2 * (2 * (r + 1) + 1) * (r + 1) ^ 2
          = ((4 * r + 2) ^ 2 * (2 * r + 3)) * (2 * r).choose r ^ 2 := hlhs
        _ ≤ (16 * (r + 1) ^ 2 * (2 * r + 1)) * (2 * r).choose r ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = 16 * (r + 1) ^ 2 * ((2 * r).choose r ^ 2 * (2 * r + 1)) := by ring
        _ ≤ 16 * (r + 1) ^ 2 * (4 ^ r) ^ 2 := Nat.mul_le_mul_left _ ih'
        _ = (4 ^ (r + 1)) ^ 2 * (r + 1) ^ 2 := by rw [pow_succ]; ring

/-- Elementary induction: `(4 ^ m) ^ 2 ≤ 4 * m * choose (2 m) m ^ 2` for all `m ≥ 1`. -/
private theorem four_pow_sq_le_mul_choose_sq (m : ℕ) (hm : 1 ≤ m) :
    (4 ^ m) ^ 2 ≤ 4 * m * (2 * m).choose m ^ 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; decide
    · have ih' := ih (by omega)
      have hrec := choose_two_mul_succ_mul m
      have hpos : 0 < (m + 1) ^ 2 := by positivity
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      have hrhs : 4 * (m + 1) * (2 * (m + 1)).choose (m + 1) ^ 2 * (m + 1) ^ 2 =
          4 * (m + 1) * (4 * m + 2) ^ 2 * (2 * m).choose m ^ 2 := by
        calc 4 * (m + 1) * (2 * (m + 1)).choose (m + 1) ^ 2 * (m + 1) ^ 2
            = 4 * (m + 1) * ((2 * (m + 1)).choose (m + 1) * (m + 1)) ^ 2 := by ring
          _ = 4 * (m + 1) * ((4 * m + 2) * (2 * m).choose m) ^ 2 := by rw [hrec]
          _ = 4 * (m + 1) * (4 * m + 2) ^ 2 * (2 * m).choose m ^ 2 := by ring
      have hpoly : 16 * m * (m + 1) ≤ (4 * m + 2) ^ 2 := by nlinarith
      calc (4 ^ (m + 1)) ^ 2 * (m + 1) ^ 2
          = 16 * (m + 1) ^ 2 * (4 ^ m) ^ 2 := by rw [pow_succ]; ring
        _ ≤ 16 * (m + 1) ^ 2 * (4 * m * (2 * m).choose m ^ 2) := Nat.mul_le_mul_left _ ih'
        _ = 4 * (m + 1) * (16 * m * (m + 1)) * (2 * m).choose m ^ 2 := by ring
        _ ≤ 4 * (m + 1) * (4 * m + 2) ^ 2 * (2 * m).choose m ^ 2 := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
        _ = 4 * (m + 1) * (2 * (m + 1)).choose (m + 1) ^ 2 * (m + 1) ^ 2 := hrhs.symm

/-- For every `a ≥ 1` and every `j`, `a.choose j ^ 2 * a ≤ (2 ^ a) ^ 2`. -/
private theorem choose_sq_mul_le_two_pow_sq {a : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    a.choose j ^ 2 * a ≤ (2 ^ a) ^ 2 := by
  have hmid : a.choose j ≤ a.choose (a / 2) := Nat.choose_le_middle j a
  refine (Nat.mul_le_mul_right a (Nat.pow_le_pow_left hmid 2)).trans ?_
  rcases Nat.even_or_odd a with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hr' : a = 2 * r := by omega
    subst hr'
    have hr1 : 1 ≤ r := by omega
    have hdiv : 2 * r / 2 = r := by omega
    rw [hdiv]
    calc (2 * r).choose r ^ 2 * (2 * r)
        ≤ (2 * r).choose r ^ 2 * (2 * r + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (4 ^ r) ^ 2 := choose_two_mul_sq_mul_le r hr1
      _ = (2 ^ (2 * r)) ^ 2 := by rw [pow_mul]; norm_num
  · subst hr
    have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    have hdouble : (2 * (r + 1)).choose (r + 1) = 2 * (2 * r + 1).choose r := by
      have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [h1, Nat.choose_succ_succ]
      have hsym : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [hsym]
      omega
    have hup := choose_two_mul_sq_mul_le (r + 1) (by omega)
    have h4 : (4 ^ (r + 1)) ^ 2 = 4 * (2 ^ (2 * r + 1)) ^ 2 := by
      have h2eq : 4 ^ (r + 1) = 2 * 2 ^ (2 * r + 1) := by
        calc 4 ^ (r + 1) = (2 ^ 2) ^ (r + 1) := by norm_num
          _ = 2 ^ (2 * (r + 1)) := by rw [← pow_mul]
          _ = 2 ^ ((2 * r + 1) + 1) := congrArg (2 ^ ·) (by omega)
          _ = 2 * 2 ^ (2 * r + 1) := by rw [pow_succ']
      rw [h2eq]
      ring
    have hstep : 4 * ((2 * r + 1).choose r ^ 2 * (2 * r + 1)) ≤
        4 * (2 ^ (2 * r + 1)) ^ 2 := by
      calc 4 * ((2 * r + 1).choose r ^ 2 * (2 * r + 1))
          = (2 * (2 * r + 1).choose r) ^ 2 * (2 * r + 1) := by ring
        _ = (2 * (r + 1)).choose (r + 1) ^ 2 * (2 * r + 1) := by rw [hdouble]
        _ ≤ (2 * (r + 1)).choose (r + 1) ^ 2 * (2 * (r + 1) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ (4 ^ (r + 1)) ^ 2 := hup
        _ = 4 * (2 ^ (2 * r + 1)) ^ 2 := h4
    omega

/-- Real upper bound: `a.choose j ≤ 2 ^ a / √a` for all `a ≥ 1`. -/
private theorem choose_le_two_pow_div_sqrt {a : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    (a.choose j : ℝ) ≤ (2 : ℝ) ^ a / Real.sqrt (a : ℝ) := by
  have ha_pos : (0 : ℝ) < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ha)
  rw [le_div_iff₀ ha_pos]
  have hsq : ((a.choose j : ℝ) * Real.sqrt (a : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ a) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
    exact_mod_cast choose_sq_mul_le_two_pow_sq ha j
  exact le_of_sq_le_sq hsq (by positivity)

/-- Real lower bound: `2 ^ (2 m) / √(4 m) ≤ (2 m).choose m` for all `m ≥ 1`. -/
private theorem two_pow_div_sqrt_le_choose_middle {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (2 * m) / Real.sqrt (4 * (m : ℝ)) ≤ ((2 * m).choose m : ℝ) := by
  have hm_pos : (0 : ℝ) < Real.sqrt (4 * (m : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hm_pos]
  have hsq : ((2 : ℝ) ^ (2 * m)) ^ 2 ≤ (((2 * m).choose m : ℝ) * Real.sqrt (4 * (m : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h4 : ((2 : ℝ) ^ (2 * m)) ^ 2 = ((4 : ℝ) ^ m) ^ 2 := by
      rw [pow_mul]; norm_num
    rw [h4]
    have hnat : (4 ^ m) ^ 2 ≤ (2 * m).choose m ^ 2 * (4 * m) := by
      simpa [mul_comm] using four_pow_sq_le_mul_choose_sq m hm
    exact_mod_cast hnat
  exact le_of_sq_le_sq hsq (by positivity)

/-- Exact hypergeometric count: for `j ≤ d / 2`, the number of balanced `{+k, -k}`-words `u` with
`|(wordPos u ∩ S)| = j` is `S.card.choose j * (d - S.card).choose (d / 2 - j)`. -/
public theorem card_balanced_inter_eq {d k : ℕ} (hk : 1 ≤ k) (hd : Even d)
    (S : Finset (Fin d)) {j : ℕ} (hj : j ≤ d / 2) :
    ((balancedUniformWords d k).filter (fun u => (wordPos u ∩ S).card = j)).card =
      S.card.choose j * (d - S.card).choose (d / 2 - j) := by
  classical
  have h1 : ((balancedUniformWords d k).filter (fun u => (wordPos u ∩ S).card = j)).card =
      ((Finset.univ.powersetCard (d / 2)).filter (fun A => (A ∩ S).card = j)).card := by
    refine Finset.card_bij (fun u _ => wordPos u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hu ⊢
      obtain ⟨hunif, hbal⟩ := (mem_balancedUniformWords hk).mp hu.1
      exact ⟨((isBalancedWord_iff_even_and_card_pos hk hunif).mp hbal).2, hu.2⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1' := ((mem_balancedUniformWords hk).mp (Finset.mem_filter.mp hu₁).1).1
      have h2' := ((mem_balancedUniformWords hk).mp (Finset.mem_filter.mp hu₂).1).1
      rw [← signWordOfSubset_wordPos h1', ← signWordOfSubset_wordPos h2', heq]
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
      refine ⟨signWordOfSubset k A, ?_, wordPos_signWordOfSubset hk A⟩
      simp only [Finset.mem_filter, mem_balancedUniformWords hk, wordPos_signWordOfSubset hk]
      refine ⟨⟨signWordOfSubset_isUniform k A, ?_⟩, hA.2⟩
      rw [isBalancedWord_iff_even_and_card_pos hk (signWordOfSubset_isUniform k A),
        wordPos_signWordOfSubset hk]
      exact ⟨hd, hA.1⟩
  rw [h1]
  have h2 : ((Finset.univ.powersetCard (d / 2)).filter (fun A => (A ∩ S).card = j)).card =
      (S.powersetCard j ×ˢ Sᶜ.powersetCard (d / 2 - j)).card := by
    refine Finset.card_bij (fun A _ => (A ∩ S, A ∩ Sᶜ)) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_product] at hA ⊢
      have hdisj : Disjoint (A ∩ S) (A ∩ Sᶜ) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.disjoint_left.mp disjoint_compl_right (Finset.mem_inter.mp hx1).2
            (Finset.mem_inter.mp hx2).2
      have hsum : (A ∩ S).card + (A ∩ Sᶜ).card = A.card := by
        rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
          Finset.union_compl, Finset.inter_univ]
      exact ⟨⟨Finset.inter_subset_right, hA.2⟩, ⟨Finset.inter_subset_right, by omega⟩⟩
    · intro A₁ _ A₂ _ heq
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
      calc A₁ = (A₁ ∩ S) ∪ (A₁ ∩ Sᶜ) := by
            rw [← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
        _ = (A₂ ∩ S) ∪ (A₂ ∩ Sᶜ) := by rw [hfst, hsnd]
        _ = A₂ := by
            rw [← Finset.inter_union_distrib_left, Finset.union_compl, Finset.inter_univ]
    · rintro ⟨P, Q⟩ hPQ
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hPQ
      have hdisj : Disjoint P Q :=
        Finset.disjoint_left.mpr fun x hxP hxQ =>
          Finset.disjoint_left.mp disjoint_compl_right (hPQ.1.1 hxP) (hPQ.2.1 hxQ)
      have hPinter : (P ∪ Q) ∩ S = P := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxQ, hxS⟩
          · exact hxP
          · exact absurd hxS (Finset.mem_compl.mp (hPQ.2.1 hxQ))
        · intro hxP
          exact ⟨Or.inl hxP, hPQ.1.1 hxP⟩
      have hQinter : (P ∪ Q) ∩ Sᶜ = Q := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxP | hxQ, hxSc⟩
          · exact absurd (hPQ.1.1 hxP) (Finset.mem_compl.mp hxSc)
          · exact hxQ
        · intro hxQ
          exact ⟨Or.inr hxQ, hPQ.2.1 hxQ⟩
      refine ⟨P ∪ Q, ?_, Prod.ext hPinter hQinter⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [Finset.card_union_of_disjoint hdisj, hPQ.1.2, hPQ.2.2, hPinter, hPQ.1.2]
      exact ⟨by omega, rfl⟩
  rw [h2, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  have hSc : Sᶜ.card = d - S.card := by
    have := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at this
    omega
  rw [hSc]

/-- For every `j : ℕ`, the number of balanced `{+k, -k}`-words with `|P_u ∩ S| = j` is at most
`S.card.choose j * (d - S.card).choose (d / 2 - j)`. -/
private theorem card_balanced_inter_le {d k : ℕ} (hk : 1 ≤ k) (hd : Even d)
    (S : Finset (Fin d)) (j : ℕ) :
    ((balancedUniformWords d k).filter (fun u => (wordPos u ∩ S).card = j)).card ≤
      S.card.choose j * (d - S.card).choose (d / 2 - j) := by
  by_cases hj : j ≤ d / 2
  · exact le_of_eq (card_balanced_inter_eq hk hd S hj)
  · have hempty : ((balancedUniformWords d k).filter (fun u => (wordPos u ∩ S).card = j)) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hu heq
      obtain ⟨hunif, hbal⟩ := (mem_balancedUniformWords hk).mp hu
      have hcard := ((isBalancedWord_iff_even_and_card_pos hk hunif).mp hbal).2
      have hle : (wordPos u ∩ S).card ≤ (wordPos u).card :=
        Finset.card_le_card Finset.inter_subset_left
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Point-mass anti-concentration bound for the hypergeometric count `|P_u ∩ S|`:
when `ε d ≤ |S| ≤ (1 - ε) d` (`ε > 0`, `d ≥ 2` even), every value `j` occurs on at most a
`√2 / (ε √d)` fraction of balanced `{+k, -k}`-words. -/
public theorem card_balanced_inter_eq_le {d k : ℕ} (hk : 1 ≤ k) (hd : Even d) (hd2 : 2 ≤ d)
    {ε : ℝ} (hε : 0 < ε) {S : Finset (Fin d)}
    (hSlo : ε * (d : ℝ) ≤ (S.card : ℝ)) (hShi : (S.card : ℝ) ≤ (1 - ε) * (d : ℝ)) (j : ℕ) :
    (((balancedUniformWords d k).filter (fun u => (wordPos u ∩ S).card = j)).card : ℝ) ≤
      (Real.sqrt 2 / (ε * Real.sqrt (d : ℝ))) * ((balancedUniformWords d k).card : ℝ) := by
  rcases hd with ⟨m, hm⟩
  have hm_eq : d = 2 * m := by omega
  have hm1 : 1 ≤ m := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hS_pos_real : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (mul_pos hε hd_pos) hSlo
  have hS_pos : 1 ≤ S.card := by
    have : 0 < S.card := by exact_mod_cast hS_pos_real
    omega
  have hdS_lo : ε * (d : ℝ) ≤ ((d - S.card : ℕ) : ℝ) := by
    have hSle : S.card ≤ d := by
      simpa using Finset.card_le_univ S
    rw [Nat.cast_sub hSle]
    linarith
  have hdS_pos_real : (0 : ℝ) < ((d - S.card : ℕ) : ℝ) :=
    lt_of_lt_of_le (mul_pos hε hd_pos) hdS_lo
  have hdS_pos : 1 ≤ d - S.card := by
    have : 0 < d - S.card := by exact_mod_cast hdS_pos_real
    omega
  have hle_nat : (((balancedUniformWords d k).filter
      (fun u => (wordPos u ∩ S).card = j)).card : ℝ) ≤
      (S.card.choose j : ℝ) * ((d - S.card).choose (d / 2 - j) : ℝ) := by
    exact_mod_cast card_balanced_inter_le hk ⟨m, hm⟩ S j
  have hc1 := choose_le_two_pow_div_sqrt hS_pos j
  have hc2 := choose_le_two_pow_div_sqrt hdS_pos (d / 2 - j)
  have hmid := two_pow_div_sqrt_le_choose_middle hm1
  have hcard : ((balancedUniformWords d k).card : ℝ) = ((2 * m).choose m : ℝ) := by
    rw [card_balancedUniformWords hk ⟨m, hm⟩, hm_eq]
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
  have h2pow : (2 : ℝ) ^ S.card * (2 : ℝ) ^ (d - S.card) = (2 : ℝ) ^ (2 * m) := by
    rw [← pow_add]
    have hSle : S.card ≤ d := by simpa using Finset.card_le_univ S
    have : S.card + (d - S.card) = 2 * m := by omega
    rw [this]
  have hsqrt_prod : ε * (d : ℝ) ≤ Real.sqrt (S.card : ℝ) * Real.sqrt ((d - S.card : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    have h1 : (ε * (d : ℝ)) ^ 2 ≤ (S.card : ℝ) * ((d - S.card : ℕ) : ℝ) := by
      rw [sq]
      exact mul_le_mul hSlo hdS_lo (by positivity) (Nat.cast_nonneg _)
    calc ε * (d : ℝ) = Real.sqrt ((ε * (d : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((S.card : ℝ) * ((d - S.card : ℕ) : ℝ)) := Real.sqrt_le_sqrt h1
  have h4m : Real.sqrt (4 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num), hm_eq]
    congr 1
    push_cast
    ring
  have hsqrt_pos : 0 < Real.sqrt (S.card : ℝ) * Real.sqrt ((d - S.card : ℕ) : ℝ) := by positivity
  have h2m_le : (2 : ℝ) ^ (2 * m) ≤ Real.sqrt 2 * Real.sqrt (d : ℝ) * ((2 * m).choose m : ℝ) := by
    have hpos4 : 0 < Real.sqrt (4 * (m : ℝ)) := by positivity
    have := (div_le_iff₀ hpos4).mp hmid
    rw [h4m] at this
    linarith
  calc (((balancedUniformWords d k).filter (fun u => (wordPos u ∩ S).card = j)).card : ℝ)
      ≤ (S.card.choose j : ℝ) * ((d - S.card).choose (d / 2 - j) : ℝ) := hle_nat
    _ ≤ ((2 : ℝ) ^ S.card / Real.sqrt (S.card : ℝ)) *
          ((2 : ℝ) ^ (d - S.card) / Real.sqrt ((d - S.card : ℕ) : ℝ)) :=
        mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (2 * m) / (Real.sqrt (S.card : ℝ) * Real.sqrt ((d - S.card : ℕ) : ℝ)) := by
        rw [div_mul_div_comm, h2pow]
    _ ≤ (2 : ℝ) ^ (2 * m) / (ε * (d : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_prod
    _ ≤ (Real.sqrt 2 * Real.sqrt (d : ℝ) * ((2 * m).choose m : ℝ)) / (ε * (d : ℝ)) :=
        div_le_div_of_nonneg_right h2m_le (by positivity)
    _ = (Real.sqrt 2 / (ε * Real.sqrt (d : ℝ))) * ((balancedUniformWords d k).card : ℝ) := by
        rw [hcard]
        have hsqd : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
          (Real.mul_self_sqrt hd_pos.le).symm
        have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
        have hε_ne : ε ≠ 0 := ne_of_gt hε
        field_simp [hsd_ne, hε_ne]
        rw [Real.sq_sqrt hd_pos.le]
        ring

/-- Small-ball anti-concentration bound: for any `γ ≥ 0`, the fraction of balanced `{+k, -k}`-words
with `|u_S| < 2 γ k √d` is at most `2 √2 γ / ε + √2 / (ε √d)`. -/
public theorem card_balanced_small_imbalance_le {d k : ℕ} (hk : 1 ≤ k) (hd : Even d) (hd2 : 2 ≤ d)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 ≤ γ) {S : Finset (Fin d)}
    (hSlo : ε * (d : ℝ) ≤ (S.card : ℝ)) (hShi : (S.card : ℝ) ≤ (1 - ε) * (d : ℝ)) :
    (((balancedUniformWords d k).filter
        (fun u => ((wordSum u S).natAbs : ℝ) < 2 * γ * (k : ℝ) * Real.sqrt (d : ℝ))).card : ℝ) ≤
      (2 * Real.sqrt 2 * γ / ε + Real.sqrt 2 / (ε * Real.sqrt (d : ℝ))) *
        ((balancedUniformWords d k).card : ℝ) := by
  classical
  set B := (balancedUniformWords d k).filter
    (fun u => ((wordSum u S).natAbs : ℝ) < 2 * γ * (k : ℝ) * Real.sqrt (d : ℝ))
  set J : Finset ℕ := (Finset.range (S.card + 1)).filter
    (fun j => |2 * (j : ℝ) - (S.card : ℝ)| < 2 * γ * Real.sqrt (d : ℝ))
  have hBsub : B ⊆ J.biUnion (fun j =>
      (balancedUniformWords d k).filter (fun u => (wordPos u ∩ S).card = j)) := by
    intro u hu
    simp only [B, Finset.mem_filter] at hu
    obtain ⟨hunif, _⟩ := (mem_balancedUniformWords hk).mp hu.1
    rw [Finset.mem_biUnion]
    refine ⟨(wordPos u ∩ S).card, ?_, ?_⟩
    · simp only [J, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right), ?_⟩
      have hsum := wordSum_eq_two_mul_inter_sub hk hunif S
      have habs : ((wordSum u S).natAbs : ℝ) =
          (k : ℝ) * |2 * ((wordPos u ∩ S).card : ℝ) - (S.card : ℝ)| := by
        have h1 : ((wordSum u S).natAbs : ℝ) = |(wordSum u S : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [h1, hsum]
        push_cast
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hlt : (k : ℝ) * |2 * ((wordPos u ∩ S).card : ℝ) - (S.card : ℝ)| <
          (k : ℝ) * (2 * γ * Real.sqrt (d : ℝ)) := by
        linarith [hu.2, habs]
      exact lt_of_mul_lt_mul_left hlt hk_pos.le
    · simp [hu.1]
  have hJcard : (J.card : ℝ) ≤ 2 * γ * Real.sqrt (d : ℝ) + 1 := by
    by_cases hJne : J.Nonempty
    · set jmin := J.min' hJne
      set jmax := J.max' hJne
      have hmin_mem : jmin ∈ J := Finset.min'_mem J hJne
      have hmax_mem : jmax ∈ J := Finset.max'_mem J hJne
      have hmin_lt : |2 * (jmin : ℝ) - (S.card : ℝ)| < 2 * γ * Real.sqrt (d : ℝ) :=
        (Finset.mem_filter.mp hmin_mem).2
      have hmax_lt : |2 * (jmax : ℝ) - (S.card : ℝ)| < 2 * γ * Real.sqrt (d : ℝ) :=
        (Finset.mem_filter.mp hmax_mem).2
      have hle_mm : jmin ≤ jmax := Finset.min'_le J jmax hmax_mem
      have hdiff : ((jmax : ℝ) - (jmin : ℝ)) < 2 * γ * Real.sqrt (d : ℝ) := by
        have h1 := (abs_lt.mp hmin_lt).1
        have h2 := (abs_lt.mp hmax_lt).2
        linarith
      have hsub : J ⊆ Finset.Icc jmin jmax := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le J j hj, Finset.le_max' J j hj⟩
      have hcard_nat : J.card ≤ jmax - jmin + 1 := by
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc] at this
        omega
      have hcard_real : (J.card : ℝ) ≤ (jmax : ℝ) - (jmin : ℝ) + 1 := by
        have : ((jmax - jmin + 1 : ℕ) : ℝ) = (jmax : ℝ) - (jmin : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hle_mm, Nat.cast_one]
        rw [← this]
        exact_mod_cast hcard_nat
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJne, Finset.card_empty, Nat.cast_zero]
      positivity
  have hBcard : (B.card : ℝ) ≤
      ∑ j ∈ J, (((balancedUniformWords d k).filter
        (fun u => (wordPos u ∩ S).card = j)).card : ℝ) := by
    have h1 : B.card ≤ ∑ j ∈ J,
        ((balancedUniformWords d k).filter (fun u => (wordPos u ∩ S).card = j)).card :=
      (Finset.card_le_card hBsub).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  calc (B.card : ℝ)
      ≤ ∑ j ∈ J, (((balancedUniformWords d k).filter
            (fun u => (wordPos u ∩ S).card = j)).card : ℝ) := hBcard
    _ ≤ ∑ _j ∈ J, (Real.sqrt 2 / (ε * Real.sqrt (d : ℝ))) *
          ((balancedUniformWords d k).card : ℝ) :=
        Finset.sum_le_sum fun j _ => card_balanced_inter_eq_le hk hd hd2 hε hSlo hShi j
    _ = (J.card : ℝ) * ((Real.sqrt 2 / (ε * Real.sqrt (d : ℝ))) *
          ((balancedUniformWords d k).card : ℝ)) := by simp
    _ ≤ (2 * γ * Real.sqrt (d : ℝ) + 1) * ((Real.sqrt 2 / (ε * Real.sqrt (d : ℝ))) *
          ((balancedUniformWords d k).card : ℝ)) :=
        mul_le_mul_of_nonneg_right hJcard (by positivity)
    _ = (2 * Real.sqrt 2 * γ / ε + Real.sqrt 2 / (ε * Real.sqrt (d : ℝ))) *
          ((balancedUniformWords d k).card : ℝ) := by
        field_simp [hsd_ne, hε_ne]

end HypergeometricAntiConcentration

/-! ### Theorem 15 (repaired) and Corollary 16 (Programmatic barrier) -/

section RobustAndProgrammaticBarrier

variable {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}

/-- Explicit positive exponent constant `c(ρ, ε) = ρ * ε / (4 * √2)` for Theorem 15. -/
@[expose] public noncomputable def robustBarrierConst (ρ ε : ℝ) : ℝ :=
  ρ * ε / (4 * Real.sqrt 2)

/-- `robustBarrierConst ρ ε > 0` whenever `ρ > 0` and `ε > 0`. -/
public theorem robustBarrierConst_pos {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    0 < robustBarrierConst ρ ε := by
  unfold robustBarrierConst
  positivity

/-- **Theorem 15 (Robust barrier, repaired with sharp threshold `32 / (ρ ε)^2 ≤ d`)**:
let `α ∈ ℝ`, `ρ ∈ (0, 1]`, and `ε ∈ (0, 1/2]`. Suppose `d` is even with `32 / (ρ ε)^2 ≤ d`, and
`g` is `(α, ρ)`-approximately full-rank over `d` blocks of size `n = 2 ^ k` (`k ≥ 1`). Then for
every `S ⊆ Fin d` with `ε d ≤ |S| ≤ (1 - ε) d`, every `S`-decomposition of `g` has width
`w ≥ α * (2 ^ k) ^ (robustBarrierConst ρ ε * √d)`. -/
public theorem robust_barrier {blk : σ → Fin d} {k : ℕ} (hk : 1 ≤ k)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = 2 ^ k)
    (hd : Even d) {α ρ ε : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hd_large : 32 / (ρ * ε) ^ 2 ≤ (d : ℝ))
    {g : MvPolynomial σ K} (happrox : IsApproxFullRank blk k α ρ g)
    {S : Finset (Fin d)} (hSlo : ε * (d : ℝ) ≤ (S.card : ℝ))
    (hShi : (S.card : ℝ) ≤ (1 - ε) * (d : ℝ))
    {w : ℕ} (hdec : HasSDecomposition blk S g w) :
    α * ((2 ^ k : ℝ) ^ (robustBarrierConst ρ ε * Real.sqrt (d : ℝ))) ≤ (w : ℝ) := by
  classical
  have hρε_pos : 0 < ρ * ε := mul_pos hρ hε
  have hρε_le : ρ * ε ≤ 1 / 2 := by nlinarith
  have hd_ge_128 : (128 : ℝ) ≤ (d : ℝ) := by
    have hsq : (ρ * ε) ^ 2 ≤ 1 / 4 := by nlinarith
    have hpos : 0 < (ρ * ε) ^ 2 := by positivity
    have : (128 : ℝ) ≤ 32 / (ρ * ε) ^ 2 := by
      rw [le_div_iff₀ hpos]
      linarith
    linarith
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hcard_pos : (0 : ℝ) < ((balancedUniformWords d k).card : ℝ) := by
    rw [card_balancedUniformWords hk hd]
    exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
  set γ : ℝ := ρ * ε / (8 * Real.sqrt 2)
  have hγ_nonneg : 0 ≤ γ := by positivity
  have hsmall := card_balanced_small_imbalance_le hk hd hd2 hε hγ_nonneg hSlo hShi
  have hterm1 : 2 * Real.sqrt 2 * γ / ε = ρ / 4 := by
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
    simp only [γ]
    field_simp [hε_ne, hsq2_ne]
    ring
  have hterm2 : Real.sqrt 2 / (ε * Real.sqrt (d : ℝ)) ≤ ρ / 4 := by
    have hsd_pos : 0 < Real.sqrt (d : ℝ) := by positivity
    have hεsd_pos : 0 < ε * Real.sqrt (d : ℝ) := by positivity
    rw [div_le_iff₀ hεsd_pos]
    have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (ρ * ε * Real.sqrt (d : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (Nat.cast_nonneg d)]
      have hpos : 0 < (ρ * ε) ^ 2 := by positivity
      have := (div_le_iff₀ hpos).mp hd_large
      nlinarith
    have hlin := le_of_sq_le_sq hsq (by positivity)
    linarith
  set Good := (balancedUniformWords d k).filter (fun u => α ≤ relrk blk u g)
  set Small := (balancedUniformWords d k).filter
    (fun u => ((wordSum u S).natAbs : ℝ) < 2 * γ * (k : ℝ) * Real.sqrt (d : ℝ))
  have hSmall_lt_Good : (Small.card : ℝ) < (Good.card : ℝ) := by
    have hSmall_le : (Small.card : ℝ) ≤ (ρ / 2) * ((balancedUniformWords d k).card : ℝ) := by
      refine hsmall.trans ?_
      have hcoef : 2 * Real.sqrt 2 * γ / ε + Real.sqrt 2 / (ε * Real.sqrt (d : ℝ)) ≤ ρ / 2 := by
        linarith
      exact mul_le_mul_of_nonneg_right hcoef hcard_pos.le
    have hlt : (ρ / 2) * ((balancedUniformWords d k).card : ℝ) <
        ρ * ((balancedUniformWords d k).card : ℝ) := by nlinarith
    exact lt_of_le_of_lt hSmall_le (lt_of_lt_of_le hlt happrox)
  have hex : ∃ u ∈ Good, u ∉ Small := by
    by_contra hnot
    push Not at hnot
    have hle : Good.card ≤ Small.card := Finset.card_le_card hnot
    have hle' : (Good.card : ℝ) ≤ (Small.card : ℝ) := by exact_mod_cast hle
    linarith
  obtain ⟨u, huGood, huNotSmall⟩ := hex
  have hu_mem : u ∈ balancedUniformWords d k := (Finset.mem_filter.mp huGood).1
  have hu_rel : α ≤ relrk blk u g := (Finset.mem_filter.mp huGood).2
  have hu_imb : 2 * γ * (k : ℝ) * Real.sqrt (d : ℝ) ≤ ((wordSum u S).natAbs : ℝ) := by
    by_contra hlt
    exact huNotSmall (Finset.mem_filter.mpr ⟨hu_mem, lt_of_not_ge hlt⟩)
  have hkey := key_rank_inequality hk hblk hdec hu_mem
  have hpow_eq : ((2 ^ k : ℝ) ^ (robustBarrierConst ρ ε * Real.sqrt (d : ℝ))) =
      (2 : ℝ) ^ (2 * γ * (k : ℝ) * Real.sqrt (d : ℝ)) := by
    rw [show (2 ^ k : ℝ) = (2 : ℝ) ^ (k : ℝ) from by norm_cast, ← Real.rpow_mul two_pos.le]
    congr 1
    simp only [robustBarrierConst, γ]
    ring
  have hpow_le : (2 : ℝ) ^ (2 * γ * (k : ℝ) * Real.sqrt (d : ℝ)) ≤
      (2 : ℝ) ^ ((wordSum u S).natAbs) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_imb
  calc α * ((2 ^ k : ℝ) ^ (robustBarrierConst ρ ε * Real.sqrt (d : ℝ)))
      = α * (2 : ℝ) ^ (2 * γ * (k : ℝ) * Real.sqrt (d : ℝ)) := by rw [hpow_eq]
    _ ≤ relrk blk u g * (2 : ℝ) ^ (wordSum u S).natAbs :=
        mul_le_mul hu_rel hpow_le (by positivity) (relRank_nonneg _ _ _ _)
    _ ≤ (w : ℝ) := hkey

/-- **Corollary 16 (Programmatic barrier)**: no family `{g_{k, d}}` of set-multilinear polynomials
(for `k ≥ 1`, even `d`) simultaneously achieves:
(i) `(α, ρ)`-approximate full-rankness for fixed constants `α, ρ > 0`, and
(ii) balanced `S`-decompositions (`ε d ≤ |S| ≤ (1 - ε) d`, fixed `ε ∈ (0, 1/2]`) of width
`w(k, d) = (2 ^ k) ^ o(√d)` as `d → ∞`. -/
public theorem programmatic_barrier
    {σ : ℕ → ℕ → Type*} [∀ k d, Fintype (σ k d)]
    (blk : ∀ k d, σ k d → Fin d)
    (hblk : ∀ k d, 1 ≤ k → ∀ i : Fin d, Fintype.card {x : σ k d // blk k d x = i} = 2 ^ k)
    (g : ∀ k d, MvPolynomial (σ k d) K)
    {α ρ ε : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (happrox : ∀ k d, 1 ≤ k → Even d → 2 ≤ d → IsApproxFullRank (blk k d) k α ρ (g k d))
    (w : ℕ → ℕ → ℕ)
    (hdecomp : ∀ k d, 1 ≤ k → Even d → 2 ≤ d →
      ∃ S : Finset (Fin d),
        ε * (d : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - ε) * (d : ℝ) ∧
        HasSDecomposition (blk k d) S (g k d) (w k d))
    (ho : ∀ k, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ D₀ : ℕ, ∀ d, D₀ ≤ d → Even d →
      (w k d : ℝ) ≤ ((2 ^ k : ℝ) ^ (η * Real.sqrt (d : ℝ)))) :
    False := by
  set c := robustBarrierConst ρ ε
  have hc : 0 < c := robustBarrierConst_pos hρ hε
  obtain ⟨D₀, hD₀⟩ := ho 1 le_rfl (c / 2) (by positivity)
  -- Choose `m` large enough that `d = 2 * m` exceeds `D₀`, `32 / (ρ * ε)^2`, and `(2/(c*α))^2`.
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (32 / (ρ * ε) ^ 2)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((2 / (c * α)) ^ 2)
  set m := max (max D₀ N₁) (max N₂ 1)
  set d := 2 * m
  have hd_even : Even d := ⟨m, by omega⟩
  have hd2 : 2 ≤ d := by
    have : 1 ≤ m := le_trans (le_max_right N₂ 1) (le_max_right _ _)
    omega
  have hd_D0 : D₀ ≤ d := by
    have : D₀ ≤ m := le_trans (le_max_left D₀ N₁) (le_max_left _ _)
    omega
  have hd_large : 32 / (ρ * ε) ^ 2 ≤ (d : ℝ) := by
    have hm_N1 : (N₁ : ℝ) ≤ (d : ℝ) := by
      have : N₁ ≤ m := le_trans (le_max_right D₀ N₁) (le_max_left _ _)
      exact_mod_cast (by omega : N₁ ≤ d)
    linarith
  obtain ⟨S, hSlo, hShi, hSdec⟩ := hdecomp 1 d le_rfl hd_even hd2
  have hlow := robust_barrier (k := 1) le_rfl (hblk 1 d le_rfl) hd_even hρ hρ1 hε hεhalf
    hd_large (happrox 1 d le_rfl hd_even hd2) hSlo hShi hSdec
  have hup := hD₀ d hd_D0 hd_even
  have hcomb : α * ((2 : ℝ) ^ (c * Real.sqrt (d : ℝ))) ≤
      (2 : ℝ) ^ (c / 2 * Real.sqrt (d : ℝ)) := by
    simpa only [pow_one] using hlow.trans hup
  -- Divide by `2 ^ (c / 2 * √d) > 0` to get `α * 2 ^ (c / 2 * √d) ≤ 1`.
  have hpos_half : (0 : ℝ) < (2 : ℝ) ^ (c / 2 * Real.sqrt (d : ℝ)) := by positivity
  have hsplit : (2 : ℝ) ^ (c * Real.sqrt (d : ℝ)) =
      (2 : ℝ) ^ (c / 2 * Real.sqrt (d : ℝ)) * (2 : ℝ) ^ (c / 2 * Real.sqrt (d : ℝ)) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hbound : α * (2 : ℝ) ^ (c / 2 * Real.sqrt (d : ℝ)) ≤ 1 := by
    rw [hsplit] at hcomb
    have : α * (2 : ℝ) ^ (c / 2 * Real.sqrt (d : ℝ)) * (2 : ℝ) ^ (c / 2 * Real.sqrt (d : ℝ)) ≤
        1 * (2 : ℝ) ^ (c / 2 * Real.sqrt (d : ℝ)) := by linarith
    exact le_of_mul_le_mul_right this hpos_half
  -- Yet `2 ^ t ≥ 1 + (1/2) t` (in fact `2 ^ t ≥ t / 2` for `t ≥ 0`), and `c / 2 * √d > 2 / α`!
  set t := c / 2 * Real.sqrt (d : ℝ)
  have ht_gt : 1 / α < t := by
    have hd_N2 : (2 / (c * α)) ^ 2 < (d : ℝ) := by
      have : (N₂ : ℝ) ≤ (d : ℝ) := by
        have hm2 : N₂ ≤ m := le_trans (le_max_left N₂ 1) (le_max_right _ _)
        exact_mod_cast (by omega : N₂ ≤ d)
      linarith
    have hsqrt_gt : 2 / (c * α) < Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / (c * α))]
      exact Real.sqrt_lt_sqrt (by positivity) hd_N2
    have hmul := mul_lt_mul_of_pos_left hsqrt_gt (by positivity : (0 : ℝ) < c / 2)
    have hsimp : c / 2 * (2 / (c * α)) = 1 / α := by
      field_simp [ne_of_gt hc, ne_of_gt hα]
    rw [hsimp] at hmul
    exact hmul
  have h2_ge_t : t ≤ (2 : ℝ) ^ t := by
    -- Elementary bound: for every `x ≥ 0`, `x ≤ 2 ^ x` (via `⌊x⌋ + 1 ≤ 2 ^ ⌊x⌋ ≤ 2 ^ x`).
    have ht_nn : 0 ≤ t := by positivity
    set q : ℕ := Nat.floor t
    have hq_le : (q : ℝ) ≤ t := Nat.floor_le ht_nn
    have ht_lt : t < (q : ℝ) + 1 := Nat.lt_floor_add_one t
    have hpow_nat : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
    have hpow_real : (q : ℝ) + 1 ≤ (2 : ℝ) ^ q := by exact_mod_cast hpow_nat
    have hmono : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ t := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le
    linarith
  have hcontra : 1 < α * (2 : ℝ) ^ t := by
    have h1 : 1 < α * t := by
      have := mul_lt_mul_of_pos_left ht_gt hα
      rwa [mul_one_div_cancel (ne_of_gt hα)] at this
    have h2 : α * t ≤ α * (2 : ℝ) ^ t := mul_le_mul_of_nonneg_left h2_ge_t hα.le
    linarith
  linarith

/-- **Corollary 16 (Polynomial-width midpoint specialization)**: no family `{g_{k, d}}`
simultaneously satisfies `(α, ρ)`-approximate full-rankness and a polynomial-width
(`C * (2 ^ k) ^ r`) midpoint decomposition. -/
public theorem programmatic_barrier_poly_midpoint
    {σ : ℕ → ℕ → Type*} [∀ k d, Fintype (σ k d)]
    (blk : ∀ k d, σ k d → Fin d)
    (hblk : ∀ k d, 1 ≤ k → ∀ i : Fin d, Fintype.card {x : σ k d // blk k d x = i} = 2 ^ k)
    (g : ∀ k d, MvPolynomial (σ k d) K)
    {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (happrox : ∀ k d, 1 ≤ k → Even d → 2 ≤ d → IsApproxFullRank (blk k d) k α ρ (g k d))
    (C r : ℕ)
    (hmid : ∀ k d, 1 ≤ k → Even d → 2 ≤ d →
      HasSDecomposition (blk k d) (midpointSet d) (g k d) (C * (2 ^ k) ^ r)) :
    False := by
  refine programmatic_barrier blk hblk g hα hρ hρ1 (ε := 1 / 2) (by norm_num) le_rfl happrox
    (fun k _ => C * (2 ^ k) ^ r) ?_ ?_
  · intro k d hk hd hd2
    refine ⟨midpointSet d, ?_, ?_, hmid k d hk hd hd2⟩
    · rw [card_midpointSet]
      rcases hd with ⟨m, hm⟩
      have : d / 2 = m := by omega
      rw [this, hm]
      push_cast
      linarith
    · rw [card_midpointSet]
      rcases hd with ⟨m, hm⟩
      have : d / 2 = m := by omega
      rw [this, hm]
      push_cast
      linarith
  · intro k hk η hη
    obtain ⟨D₀, hD₀⟩ := exists_nat_gt ((((C * (2 ^ k) ^ r : ℕ) : ℝ) / η) ^ 2)
    refine ⟨D₀, fun d hd _ => ?_⟩
    set B : ℝ := ((C * (2 ^ k) ^ r : ℕ) : ℝ)
    have hB_nn : 0 ≤ B := Nat.cast_nonneg _
    have hbase : (2 : ℝ) ≤ (2 ^ k : ℝ) := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    have hB_le_t : B ≤ η * Real.sqrt (d : ℝ) := by
      have hsq : (B / η) ^ 2 ≤ (d : ℝ) := by
        have h1 : (D₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hrt : B / η ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ B / η)]
        exact Real.sqrt_le_sqrt hsq
      linarith [(div_le_iff₀ hη).mp hrt]
    set t := η * Real.sqrt (d : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    set q : ℕ := Nat.floor t
    have hq_le : (q : ℝ) ≤ t := Nat.floor_le ht_nn
    have ht_lt : t < (q : ℝ) + 1 := Nat.lt_floor_add_one t
    have h2t : t ≤ (2 : ℝ) ^ t := by
      have h1 : (q : ℝ) + 1 ≤ (2 : ℝ) ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q))
      have h2 : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ t := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le
      linarith
    have hmono : (2 : ℝ) ^ t ≤ ((2 ^ k : ℝ) ^ t) :=
      Real.rpow_le_rpow (by norm_num) hbase ht_nn
    calc ((C * (2 ^ k) ^ r : ℕ) : ℝ) = B := rfl
      _ ≤ t := hB_le_t
      _ ≤ (2 : ℝ) ^ t := h2t
      _ ≤ (2 ^ k : ℝ) ^ t := hmono

end RobustAndProgrammaticBarrier

/-! ### Inner-product block helper and Counterexample to unguarded literal Theorem 15 -/

section Counterexample

variable {K : Type*} [Field K]

/-- The bilinear inner-product polynomial `X_a · X_b = ∑ i : Fin n, x_{a, i} * x_{b, i}` on two
blocks `a ≠ b`. -/
@[expose] public noncomputable def blockInnerProd (K : Type*) [CommSemiring K] {d n : ℕ}
    (a b : Fin d) : MvPolynomial (Fin d × Fin n) K :=
  ∑ i : Fin n, X (a, i) * X (b, i)

/-- `blockInnerProd` commutes with coefficient-ring homomorphisms. -/
public theorem map_blockInnerProd {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {d n : ℕ} (a b : Fin d) :
    MvPolynomial.map φ (blockInnerProd R (n := n) a b) = blockInnerProd S (n := n) a b := by
  simp [blockInnerProd, map_sum, map_mul, map_X]

/-- `blockInnerProd` is symmetric in the two block indices. -/
public theorem blockInnerProd_comm (K : Type*) [CommSemiring K] {d n : ℕ} (a b : Fin d) :
    blockInnerProd K (n := n) a b = blockInnerProd K (n := n) b a := by
  simp only [blockInnerProd]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `blockInnerProd K a b` is set-multilinear on `{a, b}` whenever `a ≠ b`. -/
public theorem isSetMultilinear_blockInnerProd {d n : ℕ} {a b : Fin d} (hab : a ≠ b) :
    IsSetMultilinear (Prod.fst : Fin d × Fin n → Fin d) ({a, b} : Finset (Fin d))
      (blockInnerProd K a b) := by
  refine IsSetMultilinear.sum Finset.univ fun i _ => ?_
  have h1 := isSetMultilinear_X (K := K) (Prod.fst : Fin d × Fin n → Fin d) (a, i)
  have h2 := isSetMultilinear_X (K := K) (Prod.fst : Fin d × Fin n → Fin d) (b, i)
  have hdisj : Disjoint ({a} : Finset (Fin d)) {b} := Finset.disjoint_singleton.mpr hab
  have hmul := h1.mul h2 hdisj
  rwa [Finset.singleton_union] at hmul

/-- On the single-block split `({a}, {b})` (`a ≠ b`, `n ≥ 1`), the relative rank of
`blockInnerProd K a b` equals `1` (its coefficient matrix is the `n × n` identity matrix). -/
public theorem relRank_blockInnerProd_eq_one {d n : ℕ} (hn : 1 ≤ n) {a b : Fin d} (hab : a ≠ b) :
    relRank (Prod.fst : Fin d × Fin n → Fin d) {a} {b} (blockInnerProd K a b) = 1 := by
  classical
  let eA : Fin n ≃ BlockChoice (Prod.fst : Fin d × Fin n → Fin d) {a} :=
    { toFun := fun i j => ⟨(a, i), (Finset.mem_singleton.mp j.2).symm⟩
      invFun := fun r => (r ⟨a, Finset.mem_singleton_self a⟩).1.2
      left_inv := fun i => rfl
      right_inv := fun r => by
        funext ⟨j, hj⟩
        have hja : j = a := Finset.mem_singleton.mp hj
        subst hja
        apply Subtype.ext
        exact Prod.ext (r ⟨j, hj⟩).2.symm rfl }
  let eB : Fin n ≃ BlockChoice (Prod.fst : Fin d × Fin n → Fin d) {b} :=
    { toFun := fun i j => ⟨(b, i), (Finset.mem_singleton.mp j.2).symm⟩
      invFun := fun r => (r ⟨b, Finset.mem_singleton_self b⟩).1.2
      left_inv := fun i => rfl
      right_inv := fun r => by
        funext ⟨j, hj⟩
        have hjb : j = b := Finset.mem_singleton.mp hj
        subst hjb
        apply Subtype.ext
        exact Prod.ext (r ⟨j, hj⟩).2.symm rfl }
  have hmat : (relMatrix (Prod.fst : Fin d × Fin n → Fin d) {a} {b}
      (blockInnerProd K a b)).submatrix eA eB = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp only [Matrix.submatrix_apply, relMatrix_apply, blockInnerProd, coeff_sum,
      Matrix.one_apply]
    have hmono : blockMonomial (Prod.fst : Fin d × Fin n → Fin d) {a} (eA i) +
        blockMonomial (Prod.fst : Fin d × Fin n → Fin d) {b} (eB j) =
        Finsupp.single (a, i) 1 + Finsupp.single (b, j) 1 := by
      simp [blockMonomial, eA, eB]
    rw [hmono]
    have hcoeff : ∀ l : Fin n,
        (X (a, l) * X (b, l) : MvPolynomial (Fin d × Fin n) K).coeff
          (Finsupp.single (a, i) 1 + Finsupp.single (b, j) 1) =
        if l = i ∧ l = j then (1 : K) else 0 := by
      intro l
      rw [X, X, monomial_mul_monomial, one_mul, coeff_monomial]
      have hiff : Finsupp.single (a, l) 1 + Finsupp.single (b, l) 1 =
          Finsupp.single (a, i) 1 + Finsupp.single (b, j) 1 ↔ l = i ∧ l = j := by
        constructor
        · intro heq
          have ha1 := DFunLike.congr_fun heq (a, l)
          have hb1 := DFunLike.congr_fun heq (b, l)
          simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, true_and,
            hab, hab.symm, false_and, ↓reduceIte, add_zero, zero_add] at ha1 hb1
          constructor
          · by_contra hli
            rw [ite_eq_right (Ne.symm hli)] at ha1
            omega
          · by_contra hlj
            rw [ite_eq_right (Ne.symm hlj)] at hb1
            omega
        · rintro ⟨rfl, rfl⟩; rfl
      by_cases h : l = i ∧ l = j
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
    simp_rw [hcoeff]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        exact ite_eq_right fun h => hli h.1
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun l _ => ite_eq_right ?_
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  have hrank : (relMatrix (Prod.fst : Fin d × Fin n → Fin d) {a} {b}
      (blockInnerProd K a b)).rank = n := by
    have h1 := congrArg Matrix.rank hmat
    rw [Matrix.rank_submatrix, Matrix.rank_one, Fintype.card_fin] at h1
    exact h1
  have hcA : Fintype.card (BlockChoice (Prod.fst : Fin d × Fin n → Fin d) {a}) = n := by
    rw [Fintype.card_congr eA.symm, Fintype.card_fin]
  have hcB : Fintype.card (BlockChoice (Prod.fst : Fin d × Fin n → Fin d) {b}) = n := by
    rw [Fintype.card_congr eB.symm, Fintype.card_fin]
  rw [relRank, hrank, hcA, hcB]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Nat.cast_mul, Real.sqrt_mul_self hn_pos.le, div_self (ne_of_gt hn_pos)]

/-- **Compiling counterexample to the unguarded literal statement of Theorem 15**:
At `d = 4`, `k = 1` (`n = 2`), `S = {0, 1}` (`ε = 1 / 2`), `α = 1`, `ρ = 2 / 3`, the polynomial
`g = (X_0 · X_1) * (X_2 · X_3)` is set-multilinear on `Fin 4`, admits an `S`-decomposition of
width `w = 1`, and satisfies `relrk_u(g) = 1 ≥ α` on `4 / 6 = 2 / 3 ≥ ρ` of all balanced words;
yet for every constant `c > 0`, `w = 1 < 1 * 2 ^ (c * √4)`. This demonstrates that a lower bound
`d ≥ d₀(ρ, ε)` (as in `robust_barrier`) is mathematically necessary. -/
public theorem theorem15_unguarded_counterexample :
    ∃ (g : MvPolynomial (Fin 4 × Fin 2) K) (S : Finset (Fin 4)),
      IsSetMultilinear (Prod.fst : Fin 4 × Fin 2 → Fin 4) Finset.univ g ∧
      ((1 / 2 : ℝ) * (4 : ℝ) ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ (1 - 1 / 2 : ℝ) * (4 : ℝ)) ∧
      IsApproxFullRank (Prod.fst : Fin 4 × Fin 2 → Fin 4) 1 1 (2 / 3) g ∧
      HasSDecomposition (Prod.fst : Fin 4 × Fin 2 → Fin 4) S g 1 ∧
      ∀ c : ℝ, 0 < c → (1 : ℝ) < 1 * ((2 ^ 1 : ℝ) ^ (c * Real.sqrt (4 : ℝ))) := by
  classical
  let L : MvPolynomial (Fin 4 × Fin 2) K := blockInnerProd K (0 : Fin 4) (1 : Fin 4)
  let R : MvPolynomial (Fin 4 × Fin 2) K := blockInnerProd K (2 : Fin 4) (3 : Fin 4)
  let S : Finset (Fin 4) := {0, 1}
  have hSc : Sᶜ = ({2, 3} : Finset (Fin 4)) := by decide
  have hL : IsSetMultilinear (Prod.fst : Fin 4 × Fin 2 → Fin 4) S L :=
    isSetMultilinear_blockInnerProd (by decide : (0 : Fin 4) ≠ 1)
  have hR : IsSetMultilinear (Prod.fst : Fin 4 × Fin 2 → Fin 4) Sᶜ R := by
    rw [hSc]
    exact isSetMultilinear_blockInnerProd (by decide : (2 : Fin 4) ≠ 3)
  refine ⟨L * R, S, ?_, ?_, ?_, ?_, ?_⟩
  · have hmul := hL.mul hR disjoint_compl_right
    rwa [Finset.union_compl] at hmul
  · have hcard : S.card = 2 := by decide
    rw [hcard]
    norm_num
  · -- Show `(2/3) * 6 ≤ |{u ∈ balancedUniformWords 4 1 | 1 ≤ relrk u (L * R)}|`.
    rw [isApproxFullRank_iff]
    have htot : (balancedUniformWords 4 1).card = 6 := by
      rw [card_balancedUniformWords le_rfl (by decide : Even 4)]
      decide
    have h4 : ((balancedUniformWords 4 1).filter (fun u => (wordPos u ∩ S).card = 1)).card = 4 := by
      rw [card_balanced_inter_eq le_rfl (by decide : Even 4) S (by omega)]
      have hScard : S.card = 2 := by decide
      rw [hScard]
      decide
    have hsub : (balancedUniformWords 4 1).filter (fun u => (wordPos u ∩ S).card = 1) ⊆
        (balancedUniformWords 4 1).filter (fun u => 1 ≤ relrk Prod.fst u (L * R)) := by
      intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, ?_⟩
      obtain ⟨hunif, hbal⟩ := (mem_balancedUniformWords le_rfl).mp hu.1
      have hPcard : (wordPos u).card = 2 :=
        ((isBalancedWord_iff_even_and_card_pos le_rfl hunif).mp hbal).2
      have hmul_rk : relrk (Prod.fst : Fin 4 × Fin 2 → Fin 4) u (L * R) =
          relRank Prod.fst (wordPos u ∩ S) (wordNeg u ∩ S) L *
          relRank Prod.fst (wordPos u ∩ Sᶜ) (wordNeg u ∩ Sᶜ) R := by
        refine relRank_mul hL hR disjoint_compl_right ?_ ?_ <;>
          rw [Finset.union_compl] <;> exact Finset.subset_univ _
      rw [hmul_rk]
      have hPS : (wordPos u ∩ S = {0} ∧ wordNeg u ∩ S = {1}) ∨
          (wordPos u ∩ S = {1} ∧ wordNeg u ∩ S = {0}) := by
        rw [← compl_wordPos]
        have hcard1 := hu.2
        have h0or1 : (0 : Fin 4) ∈ wordPos u ∨ (1 : Fin 4) ∈ wordPos u := by
          by_contra hnone
          push Not at hnone
          have : wordPos u ∩ S = ∅ := by
            ext x; simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro hx (rfl | rfl)
            · exact hnone.1 hx
            · exact hnone.2 hx
          rw [this, Finset.card_empty] at hcard1
          omega
        rcases h0or1 with h0 | h1
        · have h1not : (1 : Fin 4) ∉ wordPos u := by
            intro h1
            have : S ⊆ wordPos u ∩ S := by
              intro x hx
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [h0, h1, S]
            have := Finset.card_le_card this
            have hScard : S.card = 2 := by decide
            omega
          left
          constructor <;> (ext x; simp only [S, Finset.mem_inter, Finset.mem_compl,
            Finset.mem_insert, Finset.mem_singleton]; fin_cases x <;> simp [h0, h1not])
        · have h0not : (0 : Fin 4) ∉ wordPos u := by
            intro h0
            have : S ⊆ wordPos u ∩ S := by
              intro x hx
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [h0, h1, S]
            have := Finset.card_le_card this
            have hScard : S.card = 2 := by decide
            omega
          right
          constructor <;> (ext x; simp only [S, Finset.mem_inter, Finset.mem_compl,
            Finset.mem_insert, Finset.mem_singleton]; fin_cases x <;> simp [h0not, h1])
      have hPSc_card : (wordPos u ∩ Sᶜ).card = 1 := by
        have hdisj : Disjoint (wordPos u ∩ S) (wordPos u ∩ Sᶜ) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            Finset.disjoint_left.mp disjoint_compl_right (Finset.mem_inter.mp hx1).2
              (Finset.mem_inter.mp hx2).2
        have hsum : (wordPos u ∩ S).card + (wordPos u ∩ Sᶜ).card = (wordPos u).card := by
          rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
            Finset.union_compl, Finset.inter_univ]
        omega
      have hPSc : (wordPos u ∩ Sᶜ = {2} ∧ wordNeg u ∩ Sᶜ = {3}) ∨
          (wordPos u ∩ Sᶜ = {3} ∧ wordNeg u ∩ Sᶜ = {2}) := by
        rw [← compl_wordPos]
        have h2or3 : (2 : Fin 4) ∈ wordPos u ∨ (3 : Fin 4) ∈ wordPos u := by
          by_contra hnone
          push Not at hnone
          have : wordPos u ∩ Sᶜ = ∅ := by
            ext x; simp only [hSc, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro hx (rfl | rfl)
            · exact hnone.1 hx
            · exact hnone.2 hx
          rw [this, Finset.card_empty] at hPSc_card
          omega
        rcases h2or3 with h2 | h3
        · have h3not : (3 : Fin 4) ∉ wordPos u := by
            intro h3
            have : Sᶜ ⊆ wordPos u ∩ Sᶜ := by
              intro x hx
              rw [hSc] at hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [h2, h3, hSc]
            have := Finset.card_le_card this
            have hSccard : Sᶜ.card = 2 := by rw [hSc]; decide
            omega
          left
          constructor <;> (ext x; simp only [hSc, Finset.mem_inter, Finset.mem_compl,
            Finset.mem_insert, Finset.mem_singleton]; fin_cases x <;> simp [h2, h3not])
        · have h2not : (2 : Fin 4) ∉ wordPos u := by
            intro h2
            have : Sᶜ ⊆ wordPos u ∩ Sᶜ := by
              intro x hx
              rw [hSc] at hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [h2, h3, hSc]
            have := Finset.card_le_card this
            have hSccard : Sᶜ.card = 2 := by rw [hSc]; decide
            omega
          right
          constructor <;> (ext x; simp only [hSc, Finset.mem_inter, Finset.mem_compl,
            Finset.mem_insert, Finset.mem_singleton]; fin_cases x <;> simp [h2not, h3])
      have hL1 : relRank (Prod.fst : Fin 4 × Fin 2 → Fin 4)
          (wordPos u ∩ S) (wordNeg u ∩ S) L = 1 := by
        rcases hPS with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact relRank_blockInnerProd_eq_one (by norm_num) (by decide : (0 : Fin 4) ≠ 1)
        · rw [h1, h2]
          have hsym : L = blockInnerProd K (1 : Fin 4) (0 : Fin 4) := by
            simp only [L, blockInnerProd, mul_comm]
          rw [hsym]
          exact relRank_blockInnerProd_eq_one (by norm_num) (by decide : (1 : Fin 4) ≠ 0)
      have hR1 : relRank (Prod.fst : Fin 4 × Fin 2 → Fin 4)
          (wordPos u ∩ Sᶜ) (wordNeg u ∩ Sᶜ) R = 1 := by
        rcases hPSc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          exact relRank_blockInnerProd_eq_one (by norm_num) (by decide : (2 : Fin 4) ≠ 3)
        · rw [h1, h2]
          have hsym : R = blockInnerProd K (3 : Fin 4) (2 : Fin 4) := by
            simp only [R, blockInnerProd, mul_comm]
          rw [hsym]
          exact relRank_blockInnerProd_eq_one (by norm_num) (by decide : (3 : Fin 4) ≠ 2)
      rw [hL1, hR1, mul_one]
    have hcard_le : 4 ≤ ((balancedUniformWords 4 1).filter
        (fun u => 1 ≤ relrk Prod.fst u (L * R))).card :=
      h4.symm.trans_le (Finset.card_le_card hsub)
    rw [htot]
    have hcard_le_real : (4 : ℝ) ≤ (((balancedUniformWords 4 1).filter
        (fun u => 1 ≤ relrk Prod.fst u (L * R))).card : ℝ) := by exact_mod_cast hcard_le
    linarith
  · refine ⟨fun _ => L, fun _ => R, fun _ => hL, fun _ => hR, by simp⟩
  · intro c hc
    have hpos : 0 < c * Real.sqrt (4 : ℝ) := by positivity
    simpa only [pow_one, one_mul] using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos

end Counterexample

end Papers.lipics_mfcs_2026_69
