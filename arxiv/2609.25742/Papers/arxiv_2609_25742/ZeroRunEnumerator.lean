module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Zai-Ting Huang, Louis Kao,
   "Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes", arXiv:2609.25742v1,
   https://arxiv.org/abs/2609.25742v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Raney.ZeroRuns
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2609_25742.ZeroRuns

import Mathlib.Data.Finsupp.Basic

/-!
# Truncated Zero-Run Enumerators

This module defines and develops the truncated zero-run enumerator `zeroRunEnumerator f N`,
the generating polynomial $\sum_R y^{|R|} \in \mathbb{Z}[y]$ of maximal zero runs in the finite
prefix `(f 0, ..., f (N - 1))`.

## Main declarations

- `zeroRunEnumerator`, `zeroRunEnumerator_def`: truncated zero-run enumerator polynomial in
  `Polynomial ℤ`.
- `zeroRunEnumerator_eq_sum`, `zeroRunEnumerator_eq_sum_X_pow`, `zeroRunEnumerator_eq_sum_pairs`,
  `zeroRunEnumerator_eq_sum_Icc_of_ne_zero`: summation and `Icc`-indexed representations.
- `zeroRunEnumerator_coeff`, `zeroRunEnumerator_eval_one`, `numZeroRunsBefore_eq_eval_one`,
  `zeroRunEnumerator_derivative_eval_one`: coefficient and evaluation identities at `y = 1`.
- `zeroRunEnumerator_add_of_sep`, `zeroRunEnumerator_add_zeros_right_of_isPrefixMaxZeroRun`,
  `zeroRunEnumerator_step_of_ne_zero`: concatenation, terminal-extension, and step-recurrence
  lemmas used across Sections 3–6.

## Source correspondence

- Section 1.2 (`arXiv:2609.25742`): truncated zero-run
  enumerator $Z_{p,m}(y)$ and the relation between `Z(1)`, `Z'(1)`, and run-count / zero-count
  identities.
-/

@[expose] public section

namespace Papers.arxiv_2609_25742

open PaperLib

section ZeroRunEnumerator

variable {R R' : Type*} [Zero R] [Zero R']

/-- The truncated zero-run enumerator of `f : ℕ → R` on `[0, N)`, namely
$\sum_R y^{|R|} \in \mathbb{Z}[y]$ summed over all maximal zero runs $R$ in the finite word
`(f 0, ..., f (N - 1))`. -/
noncomputable def zeroRunEnumerator (f : ℕ → R) (N : ℕ) : Polynomial ℤ := by
  classical
  exact ∑ a ∈ (Finset.range N).filter (Combinatorics.IsZeroRunStart f),
    Polynomial.monomial (prefixZeroRunLen f N a) (1 : ℤ)

/-- Definitional unfolding of `zeroRunEnumerator`. -/
theorem zeroRunEnumerator_def (f : ℕ → R) (N : ℕ) :
    zeroRunEnumerator f N = by
      classical
      exact ∑ a ∈ (Finset.range N).filter (Combinatorics.IsZeroRunStart f),
        Polynomial.monomial (prefixZeroRunLen f N a) (1 : ℤ) :=
  rfl

/-- At `N = 0`, `zeroRunEnumerator f 0 = 0`. -/
@[simp]
theorem zeroRunEnumerator_zero (f : ℕ → R) : zeroRunEnumerator f 0 = 0 := by
  classical
  rw [zeroRunEnumerator_def]
  simp

/-- Monomial-sum expansion of `zeroRunEnumerator f N` under an arbitrary decidable instance. -/
theorem zeroRunEnumerator_eq_sum (f : ℕ → R) (N : ℕ)
    [DecidablePred (Combinatorics.IsZeroRunStart f)] :
    zeroRunEnumerator f N =
      ∑ a ∈ (Finset.range N).filter (Combinatorics.IsZeroRunStart f),
        Polynomial.monomial (prefixZeroRunLen f N a) (1 : ℤ) := by
  classical
  rw [zeroRunEnumerator_def]
  congr 1
  ext a
  simp

/-- Power-of-`X` sum expansion of `zeroRunEnumerator f N`. -/
theorem zeroRunEnumerator_eq_sum_X_pow (f : ℕ → R) (N : ℕ)
    [DecidablePred (Combinatorics.IsZeroRunStart f)] :
    zeroRunEnumerator f N =
      ∑ a ∈ (Finset.range N).filter (Combinatorics.IsZeroRunStart f),
        Polynomial.X ^ prefixZeroRunLen f N a := by
  rw [zeroRunEnumerator_eq_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (Polynomial.X_pow_eq_monomial _).symm

/-- Pair-indexed sum expansion over `IsPrefixMaxZeroRun f N p.1 p.2`. -/
theorem zeroRunEnumerator_eq_sum_pairs (f : ℕ → R) (N : ℕ)
    [DecidablePred fun p : ℕ × ℕ ↦ IsPrefixMaxZeroRun f N p.1 p.2] :
    zeroRunEnumerator f N =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ IsPrefixMaxZeroRun f N p.1 p.2),
        Polynomial.monomial (p.2 + 1 - p.1) (1 : ℤ) := by
  classical
  rw [zeroRunEnumerator_eq_sum]
  refine Finset.sum_nbij' (fun a ↦ (a, prefixZeroRunEnd f N a)) (fun p ↦ p.1)
    (fun a ha ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl) (fun p hp ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at ha
    have hrun := isPrefixMaxZeroRun_prefixZeroRunEnd ha.1 ha.2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨ha.1, hrun.lt⟩, hrun⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1.1, hp.2.isZeroRunStart⟩
  · simp only [Finset.mem_filter] at hp
    exact Prod.ext rfl (prefixZeroRunEnd_eq_of_isPrefixMaxZeroRun hp.2)
  · rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [prefixZeroRunLen_eq_sub_add_one ha.1 ha.2]

/-- `zeroRunEnumerator` depends only on the zero-vanishing pattern on `[0, N)`. -/
theorem zeroRunEnumerator_congr_zero {f : ℕ → R} {g : ℕ → R'} {N : ℕ}
    (h : ∀ n < N, f n = 0 ↔ g n = 0) :
    zeroRunEnumerator f N = zeroRunEnumerator g N := by
  classical
  rw [zeroRunEnumerator_eq_sum, zeroRunEnumerator_eq_sum]
  have hs : (Finset.range N).filter (Combinatorics.IsZeroRunStart f) =
      (Finset.range N).filter (Combinatorics.IsZeroRunStart g) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun haN ↦
      isZeroRunStart_congr_zero_le fun n hn ↦ h n (lt_of_le_of_lt hn haN)
  rw [hs]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [prefixZeroRunLen_congr_zero h a]

/-- `zeroRunEnumerator` agrees on sequences equal pointwise on `[0, N)`. -/
theorem zeroRunEnumerator_eq_of_eqOn {f g : ℕ → R} {N : ℕ} (h : ∀ n < N, f n = g n) :
    zeroRunEnumerator f N = zeroRunEnumerator g N :=
  zeroRunEnumerator_congr_zero fun n hn ↦ by rw [h n hn]

/-- The constant coefficient `(zeroRunEnumerator f N).coeff 0` is zero. -/
theorem zeroRunEnumerator_coeff_zero (f : ℕ → R) (N : ℕ) :
    (zeroRunEnumerator f N).coeff 0 = 0 := by
  classical
  rw [zeroRunEnumerator_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at ha
  have hpos : 0 < prefixZeroRunLen f N a := prefixZeroRunLen_pos ha.1 ha.2
  rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
  intro h0
  omega

/-- Coefficient `(zeroRunEnumerator f N).coeff k` counts prefix maximal zero runs of length `k`. -/
theorem zeroRunEnumerator_coeff (f : ℕ → R) (N k : ℕ)
    [DecidablePred fun a ↦ Combinatorics.IsZeroRunStart f a ∧ prefixZeroRunLen f N a = k] :
    (zeroRunEnumerator f N).coeff k =
      (((Finset.range N).filter fun a ↦
        Combinatorics.IsZeroRunStart f a ∧ prefixZeroRunLen f N a = k).card : ℤ) := by
  classical
  rw [zeroRunEnumerator_eq_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  have hfilter :
      ((Finset.range N).filter fun a ↦
        Combinatorics.IsZeroRunStart f a ∧ prefixZeroRunLen f N a = k) =
      ((Finset.range N).filter (Combinatorics.IsZeroRunStart f)).filter
        (fun a ↦ prefixZeroRunLen f N a = k) := by
    ext a; simp [and_assoc]
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finsupp.single_apply]; split_ifs <;> simp

/-- Evaluating `zeroRunEnumerator f N` at `1` counts maximal zero runs starting before `N`. -/
theorem zeroRunEnumerator_eval_one (f : ℕ → R) (N : ℕ)
    [DecidablePred (Combinatorics.IsZeroRunStart f)] :
    (zeroRunEnumerator f N).eval 1 =
      (((Finset.range N).filter (Combinatorics.IsZeroRunStart f)).card : ℤ) := by
  rw [zeroRunEnumerator_eq_sum, Polynomial.eval_finsetSum]
  simp

/-- `zeroRunEnumerator f N` evaluated at `1` equals `(numZeroRunsBefore f N : ℤ)`. -/
theorem numZeroRunsBefore_eq_eval_one (f : ℕ → R) (N : ℕ) :
    (zeroRunEnumerator f N).eval 1 = (numZeroRunsBefore f N : ℤ) := by
  classical
  rw [zeroRunEnumerator_eval_one, numZeroRunsBefore_eq_card_filter]

/-- Evaluating the derivative `(zeroRunEnumerator f N).derivative` at `1` counts zero entries in
`[0, N)`. -/
theorem zeroRunEnumerator_derivative_eval_one (f : ℕ → R) (N : ℕ)
    [DecidablePred fun n ↦ f n = 0] :
    (zeroRunEnumerator f N).derivative.eval 1 =
      (((Finset.range N).filter fun n ↦ f n = 0).card : ℤ) := by
  classical
  rw [zeroRunEnumerator_eq_sum, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
  have hsum :
      ∑ a ∈ (Finset.range N).filter (Combinatorics.IsZeroRunStart f),
        (Polynomial.derivative (Polynomial.monomial (prefixZeroRunLen f N a) (1 : ℤ))).eval 1 =
      ∑ a ∈ (Finset.range N).filter (Combinatorics.IsZeroRunStart f),
        (prefixZeroRunLen f N a : ℤ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    simp
  rw [hsum, ← Nat.cast_sum, ← card_filter_range_zero_eq_sum]

/-- Appending a nonzero entry `f N ≠ 0` leaves `zeroRunEnumerator` unchanged. -/
theorem zeroRunEnumerator_succ_of_ne_zero {f : ℕ → R} {N : ℕ} (hN : f N ≠ 0) :
    zeroRunEnumerator f (N + 1) = zeroRunEnumerator f N := by
  classical
  have hset : (Finset.range (N + 1)).filter (Combinatorics.IsZeroRunStart f) =
      (Finset.range N).filter (Combinatorics.IsZeroRunStart f) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hle, ha⟩
      rcases hle.eq_or_lt with rfl | hlt
      · exact False.elim (hN (isZeroRunStart_eq_zero ha))
      · exact ⟨hlt, ha⟩
    · rintro ⟨hlt, ha⟩; exact ⟨hlt.le, ha⟩
  rw [zeroRunEnumerator_eq_sum, zeroRunEnumerator_eq_sum, hset]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at ha
  have hrun := isPrefixMaxZeroRun_prefixZeroRunEnd ha.1 ha.2
  rw [prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrun,
    prefixZeroRunLen_eq_of_isPrefixMaxZeroRun ((isPrefixMaxZeroRun_succ_of_ne_zero hN).mpr hrun)]

/-- Extending across a range `[M, N)` of nonzero entries leaves `zeroRunEnumerator` unchanged. -/
theorem zeroRunEnumerator_eq_of_forall_ne_zero {f : ℕ → R} {M N : ℕ} (hMN : M ≤ N)
    (h : ∀ k ∈ Finset.Ico M N, f k ≠ 0) :
    zeroRunEnumerator f N = zeroRunEnumerator f M := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hMN
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← Nat.add_assoc, zeroRunEnumerator_succ_of_ne_zero
      (h (M + K) (Finset.mem_Ico.mpr ⟨Nat.le_add_right M K, by omega⟩))]
    exact ih (Nat.le_add_right M K) fun k hk ↦ h k (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hk).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩)

/-- `zeroRunEnumerator` of an all-zero prefix `[0, N)`. -/
theorem zeroRunEnumerator_of_all_zeros {f : ℕ → R} {N : ℕ} (h : ∀ k < N, f k = 0) :
    zeroRunEnumerator f N = if N = 0 then 0 else Polynomial.monomial N (1 : ℤ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hN h0)]
    classical
    have hset : (Finset.range N).filter (Combinatorics.IsZeroRunStart f) = {0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨haN, ha⟩
        by_contra ha0
        exact isZeroRunStart_pred_ne_zero ha (Nat.pos_of_ne_zero ha0) (h (a - 1) (by omega))
      · rintro rfl
        exact ⟨Nat.pos_of_ne_zero hN, (isZeroRunStart_zero f).mpr (h 0 (Nat.pos_of_ne_zero hN))⟩
    have hrun : IsPrefixMaxZeroRun f N 0 (N - 1) :=
      ⟨Nat.zero_le _, Nat.sub_lt (Nat.pos_of_ne_zero hN) Nat.one_pos, Or.inl rfl,
        fun k hk ↦ h k (by rw [Finset.mem_Icc] at hk; omega),
        Or.inl (Nat.sub_add_cancel (Nat.pos_of_ne_zero hN))⟩
    rw [zeroRunEnumerator_eq_sum, hset, Finset.sum_singleton,
      prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrun]
    have hsub : N - 1 + 1 - 0 = N := by omega
    rw [hsub]

/-- Splitting `[0, M + K)` at a separated boundary `M` where `M = 0 ∨ f (M - 1) ≠ 0 ∨ f M ≠ 0`. -/
theorem zeroRunEnumerator_add_of_sep {f : ℕ → R} {M K : ℕ}
    (hsep : M = 0 ∨ f (M - 1) ≠ 0 ∨ f M ≠ 0) :
    zeroRunEnumerator f (M + K) =
      zeroRunEnumerator f M + zeroRunEnumerator (fun k ↦ f (M + k)) K := by
  classical
  let g : ℕ → R := fun k ↦ f (M + k)
  have hstart_shift : ∀ k, Combinatorics.IsZeroRunStart f (M + k) ↔
      Combinatorics.IsZeroRunStart g k := by
    intro k
    rcases k with _ | k
    · rw [Nat.add_zero, isZeroRunStart_zero, Combinatorics.isZeroRunStart_iff]
      exact ⟨fun hf ↦ hf.1, fun hf ↦
        ⟨hf, hsep.elim Or.inl (fun h ↦ h.elim Or.inr (fun hM ↦ False.elim (hM hf)))⟩⟩
    · have : M + (k + 1) = M + k + 1 := by omega
      rw [this, isZeroRunStart_succ, isZeroRunStart_succ]
      rfl
  have hS_split :
      (Finset.range (M + K)).filter (Combinatorics.IsZeroRunStart f) =
        (Finset.range M).filter (Combinatorics.IsZeroRunStart f) ∪
          ((Finset.range K).filter (Combinatorics.IsZeroRunStart g)).image (M + ·) := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨haMK, ha⟩
      rcases lt_or_ge a M with haM | hMa
      · exact Or.inl ⟨haM, ha⟩
      · refine Or.inr ⟨a - M, ⟨by omega, (hstart_shift (a - M)).mp ?_⟩, by omega⟩
        have hsub : M + (a - M) = a := by omega
        rwa [hsub]
    · rintro (⟨haM, ha⟩ | ⟨k, ⟨hkK, hk⟩, rfl⟩)
      · exact ⟨by omega, ha⟩
      · exact ⟨by omega, (hstart_shift k).mpr hk⟩
  have hdisj : Disjoint ((Finset.range M).filter (Combinatorics.IsZeroRunStart f))
      (((Finset.range K).filter (Combinatorics.IsZeroRunStart g)).image (M + ·)) := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_filter, Finset.mem_range] at ha₁
    rw [Finset.mem_image] at ha₂
    rcases ha₂ with ⟨k, _, rfl⟩
    omega
  rw [zeroRunEnumerator_eq_sum, hS_split, Finset.sum_union hdisj]
  have hleft :
      ∑ a ∈ (Finset.range M).filter (Combinatorics.IsZeroRunStart f),
        Polynomial.monomial (prefixZeroRunLen f (M + K) a) (1 : ℤ) =
      zeroRunEnumerator f M := by
    rw [zeroRunEnumerator_eq_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have hrun := isPrefixMaxZeroRun_prefixZeroRunEnd ha.1 ha.2
    have hlt := hrun.lt
    have hrun' : IsPrefixMaxZeroRun f (M + K) a (prefixZeroRunEnd f M a) := by
      refine ⟨hrun.1, by omega, hrun.2.2.1, hrun.2.2.2.1, Or.inr ?_⟩
      rcases hrun.end_cond with heq | hne
      · have hMpos : M ≠ 0 := by omega
        have hfb : f (M - 1) = 0 := by
          have := hrun.eq_zero hrun.le le_rfl
          have hbM : prefixZeroRunEnd f M a = M - 1 := by omega
          rwa [hbM] at this
        rw [heq]
        exact hsep.elim (fun h0 ↦ False.elim (hMpos h0))
          (fun h ↦ h.elim (fun hprev ↦ False.elim (hprev hfb)) id)
      · exact hne
    rw [prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrun,
      prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrun']
  have hright :
      ∑ a ∈ ((Finset.range K).filter (Combinatorics.IsZeroRunStart g)).image (M + ·),
        Polynomial.monomial (prefixZeroRunLen f (M + K) a) (1 : ℤ) =
      zeroRunEnumerator g K := by
    rw [Finset.sum_image (by intro x _ y _ h; dsimp at h; omega), zeroRunEnumerator_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hrun := isPrefixMaxZeroRun_prefixZeroRunEnd hk.1 hk.2
    have hle := hrun.le
    have hlt := hrun.lt
    have hstart' : Combinatorics.IsZeroRunStart f (M + k) := (hstart_shift k).mpr hk.2
    have hrun' : IsPrefixMaxZeroRun f (M + K) (M + k) (M + prefixZeroRunEnd g K k) := by
      refine ⟨by omega, by omega, hstart'.2, fun m hm ↦ ?_, ?_⟩
      · rw [Finset.mem_Icc] at hm
        have hm' : m = M + (m - M) := by omega
        rw [hm']
        exact hrun.eq_zero (by omega) (by omega)
      · rcases hrun.end_cond with heq | hne
        · left; omega
        · right; simpa [g, Nat.add_assoc] using hne
    rw [prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrun,
      prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrun']
    have hlen : M + prefixZeroRunEnd g K k + 1 - (M + k) =
        prefixZeroRunEnd g K k + 1 - k := by omega
    rw [hlen]
  rw [hleft, hright]

/-- Extending a terminal zero run of `[0, M)` by `L` consecutive zeros in `[M, M + L)`. -/
theorem zeroRunEnumerator_add_zeros_right_of_isPrefixMaxZeroRun {f : ℕ → R} {M L a : ℕ}
    (hM : 0 < M) (hrun : IsPrefixMaxZeroRun f M a (M - 1))
    (hzeros : ∀ k < L, f (M + k) = 0) :
    zeroRunEnumerator f (M + L) =
      zeroRunEnumerator f M - Polynomial.monomial (M - a) (1 : ℤ) +
        Polynomial.monomial (M - a + L) (1 : ℤ) := by
  classical
  have haM : a < M := hrun.start_lt
  have hS : (Finset.range (M + L)).filter (Combinatorics.IsZeroRunStart f) =
      (Finset.range M).filter (Combinatorics.IsZeroRunStart f) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hxML, hx⟩
      refine ⟨?_, hx⟩
      by_contra hMx
      have hle : M ≤ x := le_of_not_gt hMx
      have hprev : f (x - 1) = 0 := by
        rcases hle.eq_or_lt with rfl | hlt
        · exact hrun.eq_zero hrun.le le_rfl
        · have hxM : x - 1 = M + (x - 1 - M) := by omega
          rw [hxM]
          exact hzeros (x - 1 - M) (by omega)
      exact isZeroRunStart_pred_ne_zero hx (lt_of_lt_of_le hM hle) hprev
    · rintro ⟨hxM, hx⟩; exact ⟨by omega, hx⟩
  have ha_mem : a ∈ (Finset.range M).filter (Combinatorics.IsZeroRunStart f) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haM, hrun.isZeroRunStart⟩
  have hrun_ext : IsPrefixMaxZeroRun f (M + L) a (M + L - 1) := by
    refine ⟨by omega, by omega, hrun.2.2.1, fun k hk ↦ ?_, Or.inl (by omega)⟩
    rw [Finset.mem_Icc] at hk
    rcases lt_or_ge k M with hkM | hMk
    · exact hrun.eq_zero hk.1 (by omega)
    · have hk' : k = M + (k - M) := by omega
      rw [hk']
      exact hzeros (k - M) (by omega)
  have hother : ∀ x ∈ ((Finset.range M).filter (Combinatorics.IsZeroRunStart f)).erase a,
      prefixZeroRunLen f (M + L) x = prefixZeroRunLen f M x := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hx
    have hrx := isPrefixMaxZeroRun_prefixZeroRunEnd hx.2.1 hx.2.2
    have hxle := hrx.le
    have hxa : x < a := by
      by_contra hax
      have := hrun.lt_of_lt_start hrx (lt_of_le_of_ne (le_of_not_gt hax) (Ne.symm hx.1))
      omega
    have hbx : prefixZeroRunEnd f M x + 1 < a := hrx.lt_of_lt_start hrun hxa
    have hrx' : IsPrefixMaxZeroRun f (M + L) x (prefixZeroRunEnd f M x) :=
      ⟨hxle, by omega, hrx.2.2.1, hrx.2.2.2.1, Or.inr (hrx.end_cond.resolve_left (by omega))⟩
    rw [prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrx,
      prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrx']
  have hZM : zeroRunEnumerator f M =
      Polynomial.monomial (M - a) (1 : ℤ) +
        ∑ x ∈ ((Finset.range M).filter (Combinatorics.IsZeroRunStart f)).erase a,
          Polynomial.monomial (prefixZeroRunLen f M x) (1 : ℤ) := by
    rw [zeroRunEnumerator_eq_sum, ← Finset.add_sum_erase _ _ ha_mem,
      prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrun]
    have hsub : M - 1 + 1 - a = M - a := by omega
    rw [hsub]
  have hZML : zeroRunEnumerator f (M + L) =
      Polynomial.monomial (M - a + L) (1 : ℤ) +
        ∑ x ∈ ((Finset.range M).filter (Combinatorics.IsZeroRunStart f)).erase a,
          Polynomial.monomial (prefixZeroRunLen f M x) (1 : ℤ) := by
    rw [zeroRunEnumerator_eq_sum, hS, ← Finset.add_sum_erase _ _ ha_mem,
      prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hrun_ext]
    have hsub : M + L - 1 + 1 - a = M - a + L := by omega
    rw [hsub]
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hother x hx]
  rw [hZML, hZM, add_sub_cancel_left, add_comm]

/-- Extending a zero-run enumerator across a block `(x, y]` of zeros terminated by a nonzero entry
`f y ≠ 0` when `f x ≠ 0`. -/
theorem zeroRunEnumerator_step_of_ne_zero {f : ℕ → R} {x y : ℕ} (hxy : x < y)
    (hx : f x ≠ 0) (hy : f y ≠ 0) (hzeros : ∀ k, x < k → k < y → f k = 0) :
    zeroRunEnumerator f (y + 1) =
      zeroRunEnumerator f (x + 1) +
        if y - x - 1 = 0 then 0 else Polynomial.monomial (y - x - 1) (1 : ℤ) := by
  have hsplit : y + 1 = (x + 1) + (y - x) := by omega
  rw [hsplit, zeroRunEnumerator_add_of_sep (Or.inr (Or.inl (by simpa using hx)))]
  congr 1
  have hy_sub : y - x = (y - x - 1) + 1 := by omega
  rw [hy_sub, zeroRunEnumerator_succ_of_ne_zero (by
    have heq : x + 1 + (y - x - 1) = y := by omega
    simpa [heq] using hy)]
  exact zeroRunEnumerator_of_all_zeros fun k hk ↦ hzeros (x + 1 + k) (by omega) (by omega)

/-- Sum representation of `zeroRunEnumerator f N` over `1`-based indices `i ∈ Icc 1` when
`f N ≠ 0`. -/
theorem zeroRunEnumerator_eq_sum_Icc_of_ne_zero {f : ℕ → R} {N : ℕ} (hN : f N ≠ 0) :
    zeroRunEnumerator f N =
      ∑ i ∈ Finset.Icc 1 (numZeroRunsBefore f N),
        Polynomial.monomial (Combinatorics.nthZeroRunLength f i) (1 : ℤ) := by
  classical
  rw [zeroRunEnumerator_eq_sum]
  refine Finset.sum_nbij' (fun a ↦ numZeroRunsBefore f a + 1)
    (fun i ↦ Combinatorics.nthZeroRunStart f i)
    (fun a ha ↦ ?_) (fun i hi ↦ ?_) (fun a ha ↦ ?_) (fun i hi ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_Icc, numZeroRunsBefore_eq_count, numZeroRunsBefore_eq_count]
    exact ⟨Nat.le_add_left 1 _, Nat.count_strict_mono ha.2 ha.1⟩
  · rw [Finset.mem_Icc] at hi
    have hinfo := hasZeroRun_of_le_numZeroRunsBefore_of_ne_zero hN hi.1 hi.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hinfo.2.1, isZeroRunStart_nthZeroRunStart hinfo.1⟩
  · rw [Finset.mem_filter, Finset.mem_range] at ha
    have hrun := (isPrefixMaxZeroRun_iff_isMaxZeroRun_of_ne_zero hN).mp
      (isPrefixMaxZeroRun_prefixZeroRunEnd ha.1 ha.2)
    exact nthZeroRunStart_of_isMaxZeroRun hrun.2
  · rw [Finset.mem_Icc] at hi
    exact numZeroRunsBefore_nthZeroRunStart
      (hasZeroRun_of_le_numZeroRunsBefore_of_ne_zero hN hi.1 hi.2).1
  · rw [Finset.mem_filter, Finset.mem_range] at ha
    have hpref := isPrefixMaxZeroRun_prefixZeroRunEnd ha.1 ha.2
    rw [prefixZeroRunLen_eq_of_isPrefixMaxZeroRun hpref,
      nthZeroRunLength_of_isMaxZeroRun (hpref.isMaxZeroRun_of_ne_zero hN)]

end ZeroRunEnumerator

end Papers.arxiv_2609_25742
