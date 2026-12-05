module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.DeBruijn
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Negative Orientable Sequences: Basic Definitions

Foundational definitions for negative orientable sequences over `ZMod k` from Mitchell and Wild,
*New upper bounds for the period of a negative orientable sequence* (`arXiv:2602.04433v3`).

## Main declarations

* `Papers.arxiv_2602_04433.two_mul_eq_zero_iff_zmod`,
  `Papers.arxiv_2602_04433.neg_eq_self_iff_zmod`
* `Papers.arxiv_2602_04433.negRevTuple`: negative reversal `-u^R` on `DeBruijnVertex (ZMod k) n`
* `Papers.arxiv_2602_04433.negRevSeq`: negative reversal `-S^R` on `ℤ → ZMod k`
* `Papers.arxiv_2602_04433.biSliceVertex`: sliding length-`n` window as a `DeBruijnVertex`
* `Papers.arxiv_2602_04433.IsNWindowSeq`: $k$-ary $n$-window sequence of period $m$
* `Papers.arxiv_2602_04433.IsNegOrientableSeq`: negative orientable sequence of order $n$ and
  period $m$

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  Preliminaries (basic definitions).

## Formalization notes

None for the definitions in this module.
-/

public section

namespace Papers.arxiv_2602_04433

section ZModParity

/-- In `ZMod k` for `0 < k`, `2 * x = 0` holds if and only if `x = 0` or `k` is even and
`x = ((k / 2 : ℕ) : ZMod k)`. -/
theorem two_mul_eq_zero_iff_zmod {k : ℕ} (hk : 0 < k) (x : ZMod k) :
    2 * x = 0 ↔ x = 0 ∨ (Even k ∧ x = ((k / 2 : ℕ) : ZMod k)) := by
  have : NeZero k := ⟨by omega⟩
  constructor
  · intro h
    have hval : (2 * x).val = 0 := by rw [h, ZMod.val_zero]
    rw [ZMod.val_mul, ZMod.val_two_eq_two_mod] at hval
    have hmod : (2 * x.val) % k = 0 := by
      simpa only [Nat.mod_mul_mod] using hval
    have hdvd : k ∣ 2 * x.val := Nat.dvd_of_mod_eq_zero hmod
    have hx_lt : x.val < k := x.val_lt
    have hle : 2 * x.val < 2 * k := by omega
    obtain ⟨q, hq⟩ := hdvd
    have hcases : 2 * x.val = 0 ∨ 2 * x.val = k := by
      have hq_lt : q < 2 := by nlinarith
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> [left; right] <;> omega
    rcases hcases with h0 | hk2
    · left
      rw [← ZMod.natCast_zmod_val x, show x.val = 0 by omega, Nat.cast_zero]
    · right
      refine ⟨⟨x.val, by omega⟩, ?_⟩
      rw [← ZMod.natCast_zmod_val x, show x.val = k / 2 by omega]
  · rintro (rfl | ⟨⟨r, rfl⟩, rfl⟩)
    · simp
    · rw [show (r + r) / 2 = r by omega]
      have hcast :
          ((2 : ℕ) : ZMod (r + r)) * (r : ZMod (r + r)) =
            ((r + r : ℕ) : ZMod (r + r)) := by
        push_cast
        ring
      simpa using hcast

/-- In `ZMod k` for `0 < k`, `-x = x` holds if and only if `x = 0` or `k` is even and
`x = ((k / 2 : ℕ) : ZMod k)`. -/
theorem neg_eq_self_iff_zmod {k : ℕ} (hk : 0 < k) (x : ZMod k) :
    -x = x ↔ x = 0 ∨ (Even k ∧ x = ((k / 2 : ℕ) : ZMod k)) := by
  have h2 : -x = x ↔ 2 * x = 0 := by
    constructor <;> intro h
    · calc
        (2 : ZMod k) * x = x + x := two_mul x
        _ = -x + x := by rw [h]
        _ = 0 := neg_add_cancel x
    · have hadd : x + x = 0 := by rwa [← two_mul x]
      exact (eq_neg_iff_add_eq_zero.mpr hadd).symm
  exact h2.trans (two_mul_eq_zero_iff_zmod hk x)

/-- Over an odd modulus `k`, `2 * x = 0` in `ZMod k` implies `x = 0`. -/
theorem eq_zero_of_two_mul_eq_zero_of_odd {k : ℕ} (hk : Odd k) {x : ZMod k}
    (hx : 2 * x = 0) : x = 0 := by
  rcases (two_mul_eq_zero_iff_zmod hk.pos x).mp hx with rfl | ⟨he, _⟩
  · rfl
  · exact absurd he (Nat.not_even_iff_odd.mpr hk)

/-- Over an odd modulus `k`, `-x = x` in `ZMod k` implies `x = 0`. -/
theorem eq_zero_of_neg_eq_self_of_odd {k : ℕ} (hk : Odd k) {x : ZMod k}
    (hx : -x = x) : x = 0 :=
  ((neg_eq_self_iff_zmod hk.pos x).mp hx).resolve_right fun ⟨he, _⟩ ↦
    Nat.not_even_iff_odd.mpr hk he

end ZModParity

section NegRevTuple

/-- Negative reversal `-(u)^R` of a $k$-ary $n$-tuple `u : DeBruijnVertex (ZMod k) n`. -/
@[expose] def negRevTuple {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) : DeBruijnVertex (ZMod k) n :=
  DeBruijnVertex.mk (u.val.reverse.map (-·)) (by simp)

/-- Definitional unfolding of `negRevTuple`. -/
theorem negRevTuple_def {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    negRevTuple u = DeBruijnVertex.mk (u.val.reverse.map (-·)) (by simp) :=
  rfl

/-- Underlying list of `negRevTuple u`. -/
@[simp, grind =]
theorem negRevTuple_val {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    (negRevTuple u).val = u.val.reverse.map (-·) :=
  rfl

/-- Entry `i` of `negRevTuple u` is `-u[n - 1 - i]`. -/
theorem negRevTuple_getElem {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) {i : ℕ} (hi : i < n) :
    (negRevTuple u).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) =
      -(u.val[n - 1 - i]'(by rw [u.length_val]; omega)) := by
  simp only [negRevTuple_val, List.getElem_map, List.getElem_reverse, u.length_val]

/-- Negative reversal is an involution on `DeBruijnVertex (ZMod k) n`. -/
@[simp, grind =]
theorem negRevTuple_negRevTuple {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    negRevTuple (negRevTuple u) = u := by
  ext1
  simp [negRevTuple_val, List.map_reverse, List.map_map]

/-- `negRevTuple` is involutive. -/
theorem negRevTuple_involutive {k n : ℕ} :
    Function.Involutive (negRevTuple (k := k) (n := n)) :=
  negRevTuple_negRevTuple

/-- `negRevTuple` is injective. -/
theorem negRevTuple_injective {k n : ℕ} :
    Function.Injective (negRevTuple (k := k) (n := n)) :=
  negRevTuple_involutive.injective

/-- Two $n$-tuples have equal negative reversals if and only if they are equal. -/
@[simp]
theorem negRevTuple_inj {k n : ℕ} {u v : DeBruijnVertex (ZMod k) n} :
    negRevTuple u = negRevTuple v ↔ u = v :=
  negRevTuple_injective.eq_iff

end NegRevTuple

section Sequences

/-- Negative reversal `-S^R` of a bi-infinite sequence `s : ℤ → ZMod k`, defined by
`i ↦ -s (-i)`. -/
@[expose] def negRevSeq {k : ℕ} (s : ℤ → ZMod k) : ℤ → ZMod k :=
  fun i ↦ -s (-i)

/-- Definitional unfolding of `negRevSeq`. -/
theorem negRevSeq_def {k : ℕ} (s : ℤ → ZMod k) : negRevSeq s = fun i ↦ -s (-i) :=
  rfl

/-- Evaluation of `negRevSeq s` at index `i`. -/
@[simp, grind =]
theorem negRevSeq_apply {k : ℕ} (s : ℤ → ZMod k) (i : ℤ) : negRevSeq s i = -s (-i) :=
  rfl

/-- `negRevSeq` is an involution on bi-infinite sequences. -/
@[simp, grind =]
theorem negRevSeq_negRevSeq {k : ℕ} (s : ℤ → ZMod k) : negRevSeq (negRevSeq s) = s := by
  funext i
  simp [negRevSeq]

/-- Sliding length-`n` window of a bi-infinite sequence `s : ℤ → ZMod k` starting at `i`,
packaged as a `DeBruijnVertex (ZMod k) n`. -/
@[expose] def biSliceVertex {k : ℕ} (s : ℤ → ZMod k) (i : ℤ) (n : ℕ) :
    DeBruijnVertex (ZMod k) n :=
  DeBruijnVertex.mk (List.ofFn fun j : Fin n ↦ s (i + (j.1 : ℤ))) List.length_ofFn

/-- Definitional unfolding of `biSliceVertex`. -/
theorem biSliceVertex_def {k : ℕ} (s : ℤ → ZMod k) (i : ℤ) (n : ℕ) :
    biSliceVertex s i n =
      DeBruijnVertex.mk (List.ofFn fun j : Fin n ↦ s (i + (j.1 : ℤ))) List.length_ofFn :=
  rfl

/-- Underlying list of `biSliceVertex s i n`. -/
@[simp, grind =]
theorem biSliceVertex_val {k : ℕ} (s : ℤ → ZMod k) (i : ℤ) (n : ℕ) :
    (biSliceVertex s i n).val = List.ofFn fun j : Fin n ↦ s (i + (j.1 : ℤ)) :=
  rfl

/-- Entry `j` of `biSliceVertex s i n` is `s (i + j)`. -/
theorem biSliceVertex_getElem {k : ℕ} (s : ℤ → ZMod k) (i : ℤ) {n j : ℕ} (hj : j < n) :
    (biSliceVertex s i n).val[j]'(by rw [DeBruijnVertex.length_val]; exact hj) = s (i + j) := by
  simp [biSliceVertex_val]

/-- The length-`n` window of `-S^R` at index `i` is the negative reversal of the length-`n` window
of `S` at index `-i - (n - 1)`. -/
theorem biSliceVertex_negRevSeq {k : ℕ} (s : ℤ → ZMod k) (i : ℤ) (n : ℕ) :
    biSliceVertex (negRevSeq s) i n =
      negRevTuple (biSliceVertex s (-i - ((n - 1 : ℕ) : ℤ)) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext1; simp [biSliceVertex_val, negRevTuple_val]
  · ext1
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [DeBruijnVertex.length_val] at hj
    rw [biSliceVertex_getElem _ _ hj, negRevTuple_getElem _ hj,
      biSliceVertex_getElem _ _ (by omega)]
    simp only [negRevSeq_apply]
    congr 2
    omega

/-- A $k$-ary $n$-window sequence $S = (s_i)$ of period $m$: a periodic sequence
over $\mathbb{Z}_k$ ($k > 1$, $n > 1$, $m > 0$) in which no $n$-tuple appears more than once in a
period, i.e., $\mathbf{s}_n(i) = \mathbf{s}_n(j)$ implies $i \equiv j \pmod m$. -/
@[expose] def IsNWindowSeq {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k) : Prop :=
  1 < k ∧ 1 < n ∧ 0 < m ∧ (∀ i : ℤ, s (i + m) = s i) ∧
    ∀ i j : ℤ, biSliceVertex s i n = biSliceVertex s j n → i ≡ j [ZMOD m]

/-- Definitional unfolding of `IsNWindowSeq`. -/
theorem isNWindowSeq_def {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k) :
    IsNWindowSeq n m s =
      (1 < k ∧ 1 < n ∧ 0 < m ∧ (∀ i : ℤ, s (i + m) = s i) ∧
        ∀ i j : ℤ, biSliceVertex s i n = biSliceVertex s j n → i ≡ j [ZMOD m]) :=
  rfl

/-- Logical characterization of `IsNWindowSeq`. -/
@[grind =]
theorem isNWindowSeq_iff {k : ℕ} {n m : ℕ} {s : ℤ → ZMod k} :
    IsNWindowSeq n m s ↔
      1 < k ∧ 1 < n ∧ 0 < m ∧ (∀ i : ℤ, s (i + m) = s i) ∧
        ∀ i j : ℤ, biSliceVertex s i n = biSliceVertex s j n → i ≡ j [ZMOD m] :=
  Iff.rfl

namespace IsNWindowSeq

variable {k n m : ℕ} {s : ℤ → ZMod k}

/-- Alphabet size exceeds `1`. -/
theorem one_lt_k (hs : IsNWindowSeq n m s) : 1 < k := hs.1
/-- Window length exceeds `1`. -/
theorem one_lt_n (hs : IsNWindowSeq n m s) : 1 < n := hs.2.1
/-- Period `m` is positive. -/
theorem period_pos (hs : IsNWindowSeq n m s) : 0 < m := hs.2.2.1
/-- Periodicity shift `s (i + m) = s i`. -/
theorem periodic (hs : IsNWindowSeq n m s) (i : ℤ) : s (i + m) = s i := hs.2.2.2.1 i

/-- Periodicity under arbitrary integer multiples of the period `m`. -/
theorem periodic_mul (hs : IsNWindowSeq n m s) (i : ℤ) (t : ℤ) : s (i + t * m) = s i := by
  have hnat : ∀ (c : ℕ) (x : ℤ), s (x + c * (m : ℤ)) = s x := by
    intro c x
    induction c generalizing x with
    | zero => simp
    | succ c ih =>
      rw [show x + ((c + 1 : ℕ) : ℤ) * m = (x + m) + (c : ℤ) * m by push_cast; ring]
      rw [ih (x + m), hs.periodic]
  rcases Int.eq_nat_or_neg t with ⟨c, rfl | rfl⟩
  · exact hnat c i
  · have h := hnat c (i + (-(c : ℤ)) * m)
    simpa [add_assoc, neg_mul] using h.symm

/-- Congruence modulo `m` implies equal sequence entries. -/
theorem eq_of_modEq (hs : IsNWindowSeq n m s) {i j : ℤ} (hij : i ≡ j [ZMOD m]) :
    s i = s j := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hij
  rw [ht, mul_comm (m : ℤ) t, hs.periodic_mul]

/-- Congruence modulo `m` implies equal `d`-windows. -/
theorem biSliceVertex_eq_of_modEq (hs : IsNWindowSeq n m s) {i j : ℤ} (hij : i ≡ j [ZMOD m])
    (d : ℕ) : biSliceVertex s i d = biSliceVertex s j d := by
  ext1
  refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
  rw [DeBruijnVertex.length_val] at hr
  simp only [biSliceVertex_getElem _ _ hr]
  exact hs.eq_of_modEq (hij.add_right r)

/-- Two `n`-windows of `s` coincide if and only if their start indices are congruent modulo `m`. -/
theorem biSliceVertex_eq_iff_modEq (hs : IsNWindowSeq n m s) {i j : ℤ} :
    biSliceVertex s i n = biSliceVertex s j n ↔ i ≡ j [ZMOD m] :=
  ⟨fun h ↦ hs.2.2.2.2 i j h, fun h ↦ hs.biSliceVertex_eq_of_modEq h n⟩

/-- Any integer shift `p` satisfying `∀ i, s (i + p) = s i` is divisible by `m`, so `m` is the
least positive period of `s`. -/
theorem dvd_of_forall_add_eq (hs : IsNWindowSeq n m s) {p : ℤ} (hp : ∀ i : ℤ, s (i + p) = s i) :
    (m : ℤ) ∣ p := by
  have hslice : biSliceVertex s p n = biSliceVertex s 0 n := by
    ext1
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [DeBruijnVertex.length_val] at hj
    rw [biSliceVertex_getElem _ _ hj, biSliceVertex_getElem _ _ hj, zero_add]
    rw [add_comm p (j : ℤ)]
    exact hp (j : ℤ)
  have hmod := (hs.biSliceVertex_eq_iff_modEq).mp hslice
  simpa using hmod.symm.dvd

/-- Negative reversal preserves the `n`-window property. -/
theorem negRevSeq (hs : IsNWindowSeq n m s) :
    IsNWindowSeq n m (Papers.arxiv_2602_04433.negRevSeq s) := by
  refine ⟨hs.one_lt_k, hs.one_lt_n, hs.period_pos, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [Papers.arxiv_2602_04433.negRevSeq_apply]
    congr 1
    exact (hs.eq_of_modEq (Int.modEq_iff_add_fac.mpr ⟨-1, by ring⟩)).symm
  · rw [biSliceVertex_negRevSeq, biSliceVertex_negRevSeq, negRevTuple_inj,
      hs.biSliceVertex_eq_iff_modEq] at hij
    obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hij
    exact Int.modEq_iff_add_fac.mpr ⟨-t, by linarith⟩

end IsNWindowSeq

/-- A $k$-ary negative orientable sequence of order $n$ and period $m$: an $n$-window sequence
$S = (s_i)$ such that $\mathbf{s}_n(i) \ne -{\mathbf{s}_n(j)}^R$ for all $i, j$. -/
@[expose] def IsNegOrientableSeq {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k) : Prop :=
  IsNWindowSeq n m s ∧ ∀ i j : ℤ, biSliceVertex s i n ≠ negRevTuple (biSliceVertex s j n)

/-- Definitional unfolding of `IsNegOrientableSeq`. -/
theorem isNegOrientableSeq_def {k : ℕ} (n m : ℕ) (s : ℤ → ZMod k) :
    IsNegOrientableSeq n m s =
      (IsNWindowSeq n m s ∧
        ∀ i j : ℤ, biSliceVertex s i n ≠ negRevTuple (biSliceVertex s j n)) :=
  rfl

/-- Logical characterization of `IsNegOrientableSeq`. -/
@[grind =]
theorem isNegOrientableSeq_iff {k : ℕ} {n m : ℕ} {s : ℤ → ZMod k} :
    IsNegOrientableSeq n m s ↔
      IsNWindowSeq n m s ∧ ∀ i j : ℤ, biSliceVertex s i n ≠ negRevTuple (biSliceVertex s j n) :=
  Iff.rfl

namespace IsNegOrientableSeq

variable {k n m : ℕ} {s : ℤ → ZMod k}

/-- Underlying `n`-window property of a negative orientable sequence. -/
theorem isNWindowSeq (hs : IsNegOrientableSeq n m s) : IsNWindowSeq n m s := hs.1

/-- Distinctness of all `n`-windows from negative reversals of `n`-windows of `s`. -/
theorem ne_negRevTuple (hs : IsNegOrientableSeq n m s) (i j : ℤ) :
    biSliceVertex s i n ≠ negRevTuple (biSliceVertex s j n) :=
  hs.2 i j

/-- Disjointness of `n`-windows occurring in `s` and in `-S^R`. -/
theorem biSliceVertex_ne_negRevSeq (hs : IsNegOrientableSeq n m s) (i j : ℤ) :
    biSliceVertex s i n ≠ biSliceVertex (Papers.arxiv_2602_04433.negRevSeq s) j n := by
  rw [biSliceVertex_negRevSeq]
  exact hs.ne_negRevTuple i _

/-- Negative reversal preserves the negative orientability property. -/
theorem negRevSeq (hs : IsNegOrientableSeq n m s) :
    IsNegOrientableSeq n m (Papers.arxiv_2602_04433.negRevSeq s) := by
  refine ⟨hs.isNWindowSeq.negRevSeq, fun i j h ↦ ?_⟩
  rw [biSliceVertex_negRevSeq, biSliceVertex_negRevSeq, negRevTuple_negRevTuple] at h
  exact (hs.ne_negRevTuple (-j - ((n - 1 : ℕ) : ℤ)) (-i - ((n - 1 : ℕ) : ℤ))) h.symm

end IsNegOrientableSeq

end Sequences

end Papers.arxiv_2602_04433
