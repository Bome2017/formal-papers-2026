module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Larry Ericksen, "Connections
   between colored restricted $b$-ary and ordinary partitions", arXiv:2609.03248,
   https://arxiv.org/abs/2609.03248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Papers.arxiv_2609_03248.Analytic

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic.Ring

/-!
# Non-Squashing and Colored Restricted $b$-ary Partitions (Sections 1–2)

Formalization of Sections 1–2 of Karl Dilcher and Larry Ericksen,
*"Connections between colored restricted $b$-ary and ordinary partitions"* (`arXiv:2609.03248`),
under standard Lean axioms.

## Main declarations
- **Helpers**: `bAryFactorSeries_congr_pos`, `extendZero_nat_recurrence_bridge`,
  `mul_prod_range_geom_base_pow`, `bAryFactorSeries_multInIcc`.
- **Sec. 1**: `IsNonSquashing`, `isNonSquashing_def`, `isNonSquashing_iff_ascending`,
  `nonSquashingCount`, `nonSquashingCount_def`, `nonSquashingCount_zero`, `nonSquashingCount_rec`,
  `coloredBAryCount_two_one_rec`, `nonSquashingCount_eq_coloredBAryCount`,
  `restrictedPowEquivColoredBAry`, `card_restricted_isPow_eq_coloredBAryCount`,
  `card_restricted_isPowTwo_eq_nonSquashing`, `hasProd_one_add_q_pow_two_pow_complex`,
  `tprod_one_add_q_pow_two_pow_complex`.
- **Sec. 2**: `IsRestrictedColorBounds`, `isRestrictedColorBounds_iff`, `restrictedBAryCount`,
  `restrictedBAryCount_def`, `restrictedBAryCount_zero`, `powerSeriesMk_restrictedBAryCount_eq`,
  `hasSum_restrictedBAryCount_complex`, `hasProd_restrictedBAryCount_complex`,
  `tsum_restrictedBAryCount_eq_tprod_complex`, `prod_range_geom_base_pow_complex`,
  `hasProd_geom_base_pow_complex`, `tprod_geom_base_pow_complex`,
  `bAryProductSeries_geom_eq_mk_one`, `restricted_le_equiv_card_parts_le`,
  `card_restricted_le_eq_card_parts_le`, `isColoredBAryMult_exactMult_iff`,
  `isColoredBAryMult_multInIcc_iff`, `powerSeriesMk_restricted_le_eq_prod_expand`,
  `hasSum_restricted_le_complex`, `tsum_restricted_le_eq_prod_complex`,
  `powerSeriesMk_restricted_le_eq_bAryProductSeries`, `hasProd_restricted_le_bAry_complex`,
  `tsum_restricted_le_eq_tprod_bAry_complex`, `card_restricted_le_eq_bAry_mult_in_Icc`,
  `card_restricted_le_eq_binary_exactMult`, `card_parts_le_eq_binary_exactMult`,
  `example_restricted_le_three_six`, `example_ternary_three_six`.

## Source correspondence
`connections8.tex`, lines 51–295:
- Sec. 1: `prop:1.1`, `\eqref{1.1}`.
- Sec. 2: `def:2.1`, `\eqref{2.1}`, `prop:2.4`/`(a')`, `ex:2.5`,
  `lem:2.6`/`\eqref{2.3}`–`\eqref{2.4}`, `prop:2.7`/`\eqref{2.5}`–`\eqref{2.6}`, `ex:2.8`.
  (`ex:2.2`/`\eqref{2.2}` is formalized in `Papers.arxiv_2609_03248.RestrictedPoly` alongside the
  recurrence relation.)

## Formalization Notes
None.
-/

@[expose] public section

open Filter
open scoped BigOperators Finset Polynomial PowerSeries PowerSeries.WithPiTopology Topology

namespace Papers.arxiv_2609_03248

private lemma lt_pow_of_two_le {b : ℕ} (hb : 2 ≤ b) (j : ℕ) : j < b ^ j :=
  (Nat.lt_pow_self (by omega : 1 < 2)).trans_le (Nat.pow_le_pow_left hb j)

/-- Two `bAryFactorSeries` coincide whenever their parameter sequences agree at all positive
indices `1 ≤ k`. -/
theorem bAryFactorSeries_congr_pos {R : Type*} [CommRing R] {f g : ℕ → R}
    (h : ∀ k, 1 ≤ k → f k = g k) : bAryFactorSeries f = bAryFactorSeries g := by
  ext n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [coeff_bAryFactorSeries_of_pos _ hn, coeff_bAryFactorSeries_of_pos _ hn, h n hn]

/-- Bridge translating an `Int.extendZero` integer recurrence into a truncated natural-number
recurrence. -/
theorem extendZero_nat_recurrence_bridge (m n M : ℕ) (f g : ℕ → ℕ)
    (h : (f m : ℤ) = ∑ k ∈ Finset.range M,
      (g k : ℤ) * Int.extendZero (fun r ↦ (f r : ℤ)) ((n : ℤ) - k)) :
    f m = ∑ k ∈ Finset.range M, g k * if k ≤ n then f (n - k) else 0 := by
  have hcast : (∑ k ∈ Finset.range M, (g k : ℤ) * Int.extendZero (fun r ↦ (f r : ℤ))
      ((n : ℤ) - k)) =
      ((∑ k ∈ Finset.range M, g k * if k ≤ n then f (n - k) else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Nat.cast_mul]; congr 1
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk, Int.extendZero_of_nonneg _ (by omega),
        show ((n : ℤ) - k).toNat = n - k by omega]
    · rw [ite_eq_right hk, Int.extendZero_of_neg _ (by omega), Nat.cast_zero]
  rw [hcast] at h; exact_mod_cast h

/-- Algebraic telescoping identity for finite base-`b` geometric products in a commutative ring. -/
theorem mul_prod_range_geom_base_pow {R : Type*} [CommRing R] (b k : ℕ) (q : R) :
    (1 - q) * ∏ j ∈ Finset.range (k + 1), ∑ t ∈ Finset.range b, q ^ (t * b ^ j) =
      1 - q ^ (b ^ (k + 1)) := by
  induction k with
  | zero =>
    simp only [zero_add, pow_zero, mul_one, Finset.prod_range_one, pow_one]
    exact mul_neg_geom_sum q b
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih]
    have hpow : ∑ t ∈ Finset.range b, q ^ (t * b ^ (k + 1)) =
        ∑ t ∈ Finset.range b, (q ^ (b ^ (k + 1))) ^ t :=
      Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm]
    rw [hpow, mul_neg_geom_sum (q ^ (b ^ (k + 1))) b, ← pow_mul, ← pow_succ]

private lemma multipliable_geom_base_pow_complex {b : ℕ} (hb : 2 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun j : ℕ ↦ ∑ t ∈ Finset.range b, q ^ (t * b ^ j) := by
  let z : Fin 1 → ℕ → ℂ := fun _ k ↦ if k ≤ b - 1 then 1 else 0
  have hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ (1 : ℝ) ^ k := fun i {k} _ ↦ by
    dsimp [z]; split_ifs <;> simp
  refine (multipliable_bAryProduct_complex hb (le_refl (1 : ℝ)) hz (by simpa using hq)).congr
    fun j ↦ ?_
  rw [Fin.prod_univ_one, evalAt_bAryFactorSeries_ite_le, Nat.sub_add_cancel (by omega : 1 ≤ b)]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm]

private lemma tprod_geom_base_pow_complex_core {b : ℕ} (hb : 2 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ ∑ t ∈ Finset.range b, q ^ (t * b ^ j)) ((1 - q)⁻¹) := by
  rw [(multipliable_geom_base_pow_complex hb hq).hasProd_iff_tendsto_nat]
  have h1q : 1 - q ≠ 0 := fun h0 ↦ by
    have : q = 1 := (sub_eq_zero.mp h0).symm; rw [this, norm_one] at hq; exact lt_irrefl _ hq
  have hev : ∀ᶠ N : ℕ in atTop,
      (∏ j ∈ Finset.range N, ∑ t ∈ Finset.range b, q ^ (t * b ^ j)) =
        (1 - q ^ (b ^ N)) / (1 - q) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [eq_div_iff h1q, mul_comm]; exact mul_prod_range_geom_base_pow b k q
  have hpow : Tendsto (fun N : ℕ ↦ q ^ (b ^ N)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_atTop_mono (fun N ↦ (lt_pow_of_two_le hb N).le) tendsto_id)
  have hlim : Tendsto (fun N : ℕ ↦ (1 - q ^ (b ^ N)) / (1 - q)) atTop (𝓝 ((1 - q)⁻¹)) := by
    simpa [sub_zero, one_div] using ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow).div_const (1 - q)
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### Section 1: Non-squashing partitions and Euler's binary product -/

/-- A partition `p` of `n` is **non-squashing** if, in non-increasing order
$l_0 \ge l_1 \ge \cdots \ge l_{k-1}$, each part is at least $\sum_{j > i} l_j$. -/
def IsNonSquashing {n : ℕ} (p : n.Partition) : Prop :=
  let l := p.parts.sort (· ≥ ·); ∀ (i : ℕ) (_hi : i < l.length), (l.drop (i + 1)).sum ≤ l[i]

/-- Definitional unfolding of `IsNonSquashing`. -/
theorem isNonSquashing_def {n : ℕ} (p : n.Partition) :
    IsNonSquashing p ↔ let l := p.parts.sort (· ≥ ·)
      ∀ (i : ℕ) (_hi : i < l.length), (l.drop (i + 1)).sum ≤ l[i] := Iff.rfl

private lemma sort_ge_eq_reverse_sort_le (s : Multiset ℕ) :
    s.sort (· ≥ ·) = (s.sort (· ≤ ·)).reverse :=
  (Multiset.coe_eq_coe.mp (by rw [Multiset.coe_reverse, Multiset.sort_eq, Multiset.sort_eq])
    ).eq_of_pairwise' (Multiset.pairwise_sort s (· ≥ ·))
    (List.pairwise_reverse.mpr (Multiset.pairwise_sort s (· ≤ ·)))

private lemma list_reverse_drop_eq_take_reverse {α : Type*} (m : List α) {k : ℕ}
    (hk : k ≤ m.length) : m.reverse.drop k = (m.take (m.length - k)).reverse := by
  rw [List.ext_getElem_iff]; refine ⟨by simp, fun i hi1 _ ↦ ?_⟩
  simp only [List.getElem_drop, List.getElem_reverse, List.getElem_take, List.length_take,
    Nat.min_eq_left (by omega : m.length - k ≤ m.length)]; congr 1; omega

/-- Ascending-order characterization of `IsNonSquashing`. -/
theorem isNonSquashing_iff_ascending {n : ℕ} (p : n.Partition) :
    IsNonSquashing p ↔ let m := p.parts.sort (· ≤ ·)
      ∀ (j : ℕ) (_hj : j + 1 < m.length), (m.take (j + 1)).sum ≤ m[j + 1] := by
  rw [isNonSquashing_def]; dsimp only
  set l := p.parts.sort (· ≥ ·); set m := p.parts.sort (· ≤ ·)
  have hl : l = m.reverse := sort_ge_eq_reverse_sort_le p.parts
  have hlen : l.length = m.length := by rw [hl, List.length_reverse]
  have hbridge : ∀ i j (_hi : i < l.length) (_hj : j + 1 < m.length), i + j + 2 = m.length →
      l[i] = m[j + 1] ∧ (l.drop (i + 1)).sum = (m.take (j + 1)).sum := fun i j hi hj hij ↦ by
    refine ⟨by simp only [l, hl, List.getElem_reverse]; congr 1; omega, ?_⟩
    rw [hl, list_reverse_drop_eq_take_reverse m (by omega), List.sum_reverse,
      show m.length - (i + 1) = j + 1 by omega]
  constructor
  · intro h j hj; have hb := hbridge (m.length - 2 - j) j (by omega) hj (by omega)
    have hhi := h (m.length - 2 - j) (by omega); omega
  · intro h i hi; by_cases hi1 : i + 1 = l.length
    · rw [List.drop_eq_nil_of_le (by omega : l.length ≤ i + 1)]; simp
    · have hb := hbridge i (m.length - 2 - i) hi (by omega) (by omega)
      have hhj := h (m.length - 2 - i) (by omega); omega

/-- Number of non-squashing partitions of `n`. -/
noncomputable def nonSquashingCount (n : ℕ) : ℕ := by
  classical exact (Finset.univ.filter (IsNonSquashing (n := n))).card

/-- Definitional unfolding of `nonSquashingCount`. -/
theorem nonSquashingCount_def (n : ℕ) [DecidablePred (IsNonSquashing (n := n))] :
    nonSquashingCount n = (Finset.univ.filter (IsNonSquashing (n := n))).card := by
  classical
  dsimp [nonSquashingCount]; congr 1; ext p; simp

/-- Base value `nonSquashingCount 0 = 1`. -/
@[simp] theorem nonSquashingCount_zero : nonSquashingCount 0 = 1 := by
  classical
  rw [nonSquashingCount_def]
  have hf : Finset.univ.filter (IsNonSquashing (n := 0)) = Finset.univ := by
    ext p; simp [isNonSquashing_def]
  rw [hf, Finset.card_univ, Fintype.card_unique]

private lemma sort_ge_of_pairwise {t : List ℕ} (ht : t.Pairwise (· ≥ ·)) :
    (t : Multiset ℕ).sort (· ≥ ·) = t :=
  (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise' (Multiset.pairwise_sort _ _) ht

private lemma sort_ge_ne_nil_of_pos {n : ℕ} (hn : 1 ≤ n) (p : n.Partition) :
    p.parts.sort (· ≥ ·) ≠ [] := fun hnil ↦ by
  have h0 : p.parts.sum = 0 := by rw [← Multiset.sort_eq p.parts (· ≥ ·), hnil]; simp
  have := p.parts_sum; omega

private lemma nonSquashing_cons_of_sort {s : List ℕ} {a : ℕ} {t : List ℕ} (hs : s = a :: t)
    (h : ∀ i (hi : i < s.length), (s.drop (i + 1)).sum ≤ s[i]) :
    ∀ i (hi : i < (a :: t).length), ((a :: t).drop (i + 1)).sum ≤ (a :: t)[i] := by
  subst hs; exact h

private lemma nonSquashing_sigma_ext {n : ℕ} {r₁ r₂ : Finset.range (n / 2 + 1)}
    {q₁ : r₁.1.Partition} {q₂ : r₂.1.Partition} {h₁ : IsNonSquashing q₁} {h₂ : IsNonSquashing q₂}
    (hr : r₁.1 = r₂.1) (hp : q₁.parts = q₂.parts) :
    (⟨r₁, ⟨q₁, h₁⟩⟩ : Σ r : Finset.range (n / 2 + 1), {q : r.1.Partition // IsNonSquashing q}) =
      ⟨r₂, ⟨q₂, h₂⟩⟩ := by
  have hreq : r₁ = r₂ := Subtype.ext hr; subst hreq; simp [Nat.Partition.ext hp]

private lemma nonSquashing_sigma_ext' {n : ℕ}
    (x : Σ r : Finset.range (n / 2 + 1), {q : r.1.Partition // IsNonSquashing q})
    {r₂ : Finset.range (n / 2 + 1)} {q₂ : r₂.1.Partition} {h₂ : IsNonSquashing q₂}
    (hr : x.1.1 = r₂.1) (hp : x.2.1.parts = q₂.parts) : x = ⟨r₂, ⟨q₂, h₂⟩⟩ := by
  rcases x with ⟨r₁, ⟨q₁, h₁⟩⟩; exact nonSquashing_sigma_ext hr hp

private def nonSquashingSuccEquiv {n : ℕ} (hn : 1 ≤ n) :
    {p : n.Partition // IsNonSquashing p} ≃
      Σ r : Finset.range (n / 2 + 1), {q : r.1.Partition // IsNonSquashing q} where
  toFun p := by
    set l := p.1.parts.sort (· ≥ ·); have hl_ne := sort_ge_ne_nil_of_pos hn p.1
    set a := l.head hl_ne; set t := l.tail
    have hsort : l = a :: t := (List.cons_head_tail hl_ne).symm
    have hparts_eq : p.1.parts = a ::ₘ (t : Multiset ℕ) := by
      rw [← Multiset.sort_eq p.1.parts (· ≥ ·)]; change (l : Multiset ℕ) = _; rw [hsort]; rfl
    have hsum_at : a + t.sum = n := by
      have h := p.1.parts_sum; rwa [hparts_eq, Multiset.sum_cons, Multiset.sum_coe] at h
    have hns_at := nonSquashing_cons_of_sort hsort p.2
    have hns0 : t.sum ≤ a := by simpa using hns_at 0 (Nat.succ_pos _)
    let q : t.sum.Partition :=
      { parts := t, parts_pos := fun hx ↦ p.1.parts_pos (hparts_eq ▸ Multiset.mem_cons_of_mem hx),
        parts_sum := by simp }
    have hq_ns : IsNonSquashing q := by
      have hp_pair : (a :: t).Pairwise (· ≥ ·) := by
        rw [← hsort]; exact Multiset.pairwise_sort _ _
      rw [isNonSquashing_def, sort_ge_of_pairwise (List.pairwise_cons.mp hp_pair).2]
      dsimp only; intro i hi
      have h' := hns_at (i + 1) (by rw [List.length_cons]; exact Nat.succ_lt_succ hi)
      rwa [List.drop_succ_cons, List.getElem_cons_succ] at h'
    exact ⟨⟨t.sum, Finset.mem_range.mpr (by omega)⟩, ⟨q, hq_ns⟩⟩
  invFun rq := by
    rcases rq with ⟨r, ⟨q, hq⟩⟩
    have hr_le : r.1 ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)
    have hle_a : ∀ x ∈ q.parts, x ≤ n - r.1 := fun x hx ↦ (q.le_of_mem_parts hx).trans (by omega)
    let p : n.Partition :=
      { parts := (n - r.1) ::ₘ q.parts
        parts_pos := fun hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ by omega) q.parts_pos
        parts_sum := by rw [Multiset.sum_cons, q.parts_sum]; omega }
    have hp_ns : IsNonSquashing p := by
      rw [isNonSquashing_def]
      change ∀ (i : ℕ) (_hi : i < (((n - r.1) ::ₘ q.parts).sort (· ≥ ·)).length), _
      rw [Multiset.sort_cons (n - r.1) q.parts (· ≥ ·) hle_a]; intro i hi; cases i with
      | zero =>
        simpa [← Multiset.sum_coe, Multiset.sort_eq, q.parts_sum] using (by omega : r.1 ≤ n - r.1)
      | succ i => simpa using hq i (by simpa using hi)
    exact ⟨p, hp_ns⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩; ext1; ext1; dsimp only
    set l := p.parts.sort (· ≥ ·); have hl_ne := sort_ge_ne_nil_of_pos hn p
    have hcons : l.head hl_ne :: l.tail = l := List.cons_head_tail hl_ne
    have hparts_eq : p.parts = l.head hl_ne ::ₘ (l.tail : Multiset ℕ) := by
      rw [← Multiset.sort_eq p.parts (· ≥ ·)]; exact congrArg (↑· : List ℕ → Multiset ℕ) hcons.symm
    have hsum_at : l.head hl_ne + l.tail.sum = n := by
      rw [← List.sum_cons, hcons, ← Multiset.sum_coe, Multiset.sort_eq]; exact p.parts_sum
    change (n - l.tail.sum) ::ₘ (l.tail : Multiset ℕ) = p.parts
    rw [show n - l.tail.sum = l.head hl_ne by omega, ← hparts_eq]
  right_inv rq := by
    rcases rq with ⟨r, ⟨q, hq⟩⟩
    have hr_le : r.1 ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp r.2)
    have hsort : ((n - r.1) ::ₘ q.parts).sort (· ≥ ·) = (n - r.1) :: q.parts.sort (· ≥ ·) :=
      Multiset.sort_cons _ q.parts (· ≥ ·) fun x hx ↦ (q.le_of_mem_parts hx).trans (by omega)
    have hsum_sort : (q.parts.sort (· ≥ ·)).sum = r.1 := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, q.parts_sum]
    exact nonSquashing_sigma_ext' _ (by dsimp only; rw [hsort, List.tail_cons, hsum_sort])
      (by dsimp only; rw [hsort, List.tail_cons]; exact Multiset.sort_eq _ _)

/-- Recurrence for `nonSquashingCount` (`1 ≤ n`). -/
theorem nonSquashingCount_rec {n : ℕ} (hn : 1 ≤ n) :
    nonSquashingCount n = ∑ r ∈ Finset.range (n / 2 + 1), nonSquashingCount r := by
  classical
  rw [nonSquashingCount_def, ← Fintype.card_subtype, Fintype.card_congr (nonSquashingSuccEquiv hn),
    Fintype.card_sigma, Finset.sum_coe_sort (Finset.range (n / 2 + 1))
      (fun r ↦ Fintype.card {q : r.Partition // IsNonSquashing q})]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Fintype.card_subtype, nonSquashingCount_def]

/-- Recurrence for unrestricted `1`-color binary partitions. -/
theorem coloredBAryCount_two_one_rec (m : ℕ) {j : ℕ} (hj : j < 2) :
    coloredBAryCount 2 1 (fun _ _ ↦ True) (2 * m + j) =
      ∑ r ∈ Finset.range (m + 1), coloredBAryCount 2 1 (fun _ _ ↦ True) r := by
  let f : Fin 1 → ℤ⟦X⟧ := fun _ ↦ bAryFactorSeries (fun _ ↦ (1 : ℤ))
  have hind : ∀ n, PowerSeries.coeff n (bAryProductSeries 2 (by omega) f) =
      (coloredBAryCount 2 1 (fun _ _ ↦ True) n : ℤ) := fun n ↦ by
    rw [← coeff_bAryProductSeries_indicator_eq_coloredBAryCount (b := 2) (by omega) 1 (R := ℤ)
      (fun _ _ ↦ True) (fun _ ↦ trivial) n]
    congr 2; funext i; exact bAryFactorSeries_congr_pos fun k _ ↦ by simp
  have hprod : (∏ i : Fin 1, f i) = PowerSeries.mk 1 := by
    rw [Fin.prod_univ_one]; exact bAryFactorSeries_const_one
  have hf : ∀ i, PowerSeries.constantCoeff (f i) = 1 := fun _ ↦ constantCoeff_bAryFactorSeries _
  have hrec := coeff_bAryProductSeries_recurrence (b := 2) (by omega) hf m hj
  rw [hind, hprod] at hrec
  have hz : (coloredBAryCount 2 1 (fun _ _ ↦ True) (2 * m + j) : ℤ) =
      (∑ r ∈ Finset.range (m + 1), coloredBAryCount 2 1 (fun _ _ ↦ True) r : ℤ) := by
    rw [hrec, ← Finset.sum_range_reflect
      (fun r ↦ (coloredBAryCount 2 1 (fun _ _ ↦ True) r : ℤ)) (m + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    rw [PowerSeries.coeff_mk, Pi.one_apply, one_mul, hind, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  exact_mod_cast hz

/-- Equality between non-squashing partitions of `n` and unrestricted binary partitions of `n`. -/
theorem nonSquashingCount_eq_coloredBAryCount (n : ℕ) :
    nonSquashingCount n = coloredBAryCount 2 1 (fun _ _ ↦ True) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [nonSquashingCount_zero, coloredBAryCount_zero _ _ (fun _ ↦ trivial)]
    · rw [nonSquashingCount_rec hn]; conv_rhs =>
        rw [(Nat.div_add_mod n 2).symm,
          coloredBAryCount_two_one_rec (n / 2) (Nat.mod_lt n (by omega))]
      exact Finset.sum_congr rfl fun r hr ↦ ih r (by rw [Finset.mem_range] at hr; omega)

/-- Canonical bijection between partitions into powers of `b` and `1`-color `b`-ary partitions. -/
noncomputable def restrictedPowEquivColoredBAry (b n : ℕ) :
    {p : n.Partition // ∀ m ∈ p.parts, ∃ j : ℕ, m = b ^ j} ≃
      Combinatorics.ColoredPartition (bAryColorWeight b 1) n where
  toFun p :=
    { parts := p.1.parts.map (·, 0)
      parts_pos := fun hp ↦ by obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hp; exact p.1.parts_pos hm
      parts_color := fun hp ↦ by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hp; obtain ⟨j, rfl⟩ := p.2 m hm
        rw [bAryColorWeight_pow]; exact zero_lt_one
      parts_sum := by simp [p.1.parts_sum] }
  invFun Λ :=
    ⟨{ parts := Λ.parts.map Prod.fst
       parts_pos := fun hm ↦ by obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hm; exact Λ.parts_pos hq
       parts_sum := Λ.parts_sum },
     fun m hm ↦ by
       obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hm; have hc := Λ.parts_color hq; by_contra hnot
       rw [bAryColorWeight_eq_zero_of_not_pow hnot] at hc; exact Nat.not_lt_zero _ hc⟩
  left_inv p := by
    ext1; ext1; change (p.1.parts.map (·, 0)).map Prod.fst = p.1.parts; rw [Multiset.map_map]; simp
  right_inv Λ := by
    ext1; change (Λ.parts.map Prod.fst).map (·, 0) = Λ.parts; rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' Λ.parts]
    refine Multiset.map_congr rfl fun q hq ↦ ?_
    have hc := Λ.parts_color hq; have hle := bAryColorWeight_le b 1 q.1
    exact Prod.ext rfl (by simp; omega)

/-- Counting equality between partitions into powers of `b` and `coloredBAryCount b 1 ...`. -/
theorem card_restricted_isPow_eq_coloredBAryCount (b n : ℕ)
    [DecidablePred fun m ↦ ∃ j : ℕ, m = b ^ j] :
    #(Nat.Partition.restricted n (fun m ↦ ∃ j : ℕ, m = b ^ j)) =
      coloredBAryCount b 1 (fun _ _ ↦ True) n := by
  classical
  have hsub : Nat.Partition.restricted n (fun m ↦ ∃ j : ℕ, m = b ^ j) =
      Finset.univ.filter (fun p : n.Partition ↦ ∀ m ∈ p.parts, ∃ j : ℕ, m = b ^ j) := by
    ext p; simp [Nat.Partition.restricted]
  rw [hsub, coloredBAryCount_true, Fintype.card_congr (restrictedPowEquivColoredBAry b n).symm,
    Fintype.card_subtype]

/-- Hirschhorn–Sellers theorem: for all `n : ℕ`, partitions into powers of `2` equal
non-squashing partitions. -/
theorem card_restricted_isPowTwo_eq_nonSquashing (n : ℕ)
    [DecidablePred fun m ↦ ∃ j : ℕ, m = 2 ^ j] :
    #(Nat.Partition.restricted n (fun m ↦ ∃ j : ℕ, m = 2 ^ j)) = nonSquashingCount n := by
  rw [card_restricted_isPow_eq_coloredBAryCount, nonSquashingCount_eq_coloredBAryCount]

/-- Euler's infinite binary product (`HasProd` form) on `‖q‖ < 1`. -/
theorem hasProd_one_add_q_pow_two_pow_complex {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ 1 + q ^ (2 ^ j)) ((1 - q)⁻¹) := by
  refine (tprod_geom_base_pow_complex_core (b := 2) (by omega) hq).congr_fun fun j ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Euler's infinite binary product (`tprod` form) on `‖q‖ < 1`. -/
theorem tprod_one_add_q_pow_two_pow_complex {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' j : ℕ, (1 + q ^ (2 ^ j)) = (1 - q)⁻¹ := (hasProd_one_add_q_pow_two_pow_complex hq).tprod_eq

/-! ### Section 2: Colored $b$-ary partition functions -/

/-- Monotone positive color-multiplicity bounds `1 ≤ Λ 0 ≤ Λ 1 ≤ ... ≤ Λ (ρ - 1)`. -/
def IsRestrictedColorBounds {ρ : ℕ} (Λ : Fin ρ → ℕ) : Prop := Monotone Λ ∧ ∀ r : Fin ρ, 1 ≤ Λ r

/-- Definitional unfolding of `IsRestrictedColorBounds`. -/
theorem isRestrictedColorBounds_iff {ρ : ℕ} (Λ : Fin ρ → ℕ) :
    IsRestrictedColorBounds Λ ↔ Monotone Λ ∧ ∀ r : Fin ρ, 1 ≤ Λ r := Iff.rfl

/-- Number of `Λ`-restricted `ρ`-color `b`-ary partitions of `n`. -/
noncomputable def restrictedBAryCount (b ρ : ℕ) (Λ : Fin ρ → ℕ) (n : ℕ) : ℕ :=
  coloredBAryCount b ρ (fun r m ↦ m ≤ Λ r) n

/-- Definitional unfolding of `restrictedBAryCount`. -/
theorem restrictedBAryCount_def (b ρ : ℕ) (Λ : Fin ρ → ℕ) (n : ℕ) :
    restrictedBAryCount b ρ Λ n = coloredBAryCount b ρ (fun r m ↦ m ≤ Λ r) n := rfl

/-- Base value `restrictedBAryCount b ρ Λ 0 = 1`. -/
@[simp] theorem restrictedBAryCount_zero (b ρ : ℕ) (Λ : Fin ρ → ℕ) :
    restrictedBAryCount b ρ Λ 0 = 1 := coloredBAryCount_zero b ρ (fun r ↦ Nat.zero_le (Λ r))

/-- Formal generating-function identity for `restrictedBAryCount b ρ Λ` (for `2 ≤ b` and any
`ρ : ℕ`, `Λ : Fin ρ → ℕ`). -/
theorem powerSeriesMk_restrictedBAryCount_eq (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ}
    (Λ : Fin ρ → ℕ) (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (restrictedBAryCount b ρ Λ n : R)) = bAryProductSeries b hb
      (fun r : Fin ρ ↦ ∑ k ∈ Finset.range (Λ r + 1), (PowerSeries.X : R⟦X⟧) ^ k) := by
  ext n; rw [PowerSeries.coeff_mk, restrictedBAryCount_def,
    ← coeff_bAryProductSeries_indicator_eq_coloredBAryCount hb ρ (fun r m ↦ m ≤ Λ r)
      (fun r ↦ Nat.zero_le (Λ r)) n]
  congr 2; funext r; rw [← bAryFactorSeries_ite_le (R := R) (Λ r)]
  exact bAryFactorSeries_congr_pos fun k _ ↦ by split_ifs <;> rfl

/-- Analytic generating-function identity (`HasSum`) for `restrictedBAryCount b ρ Λ` on `‖q‖ < 1`
(for `2 ≤ b` and any `ρ : ℕ`, `Λ : Fin ρ → ℕ`). -/
theorem hasSum_restrictedBAryCount_complex (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ}
    (Λ : Fin ρ → ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (restrictedBAryCount b ρ Λ n : ℂ) * q ^ n)
      ((bAryProductSeries b hb (fun r : Fin ρ ↦
        ∑ k ∈ Finset.range (Λ r + 1), (PowerSeries.X : ℂ⟦X⟧) ^ k)).evalAt q) := by
  let z : Fin ρ → ℕ → ℂ := fun r k ↦ if k ≤ Λ r then 1 else 0
  have hz : ∀ r {k : ℕ}, 1 ≤ k → ‖z r k‖ ≤ (1 : ℝ) ^ k := fun r {k} _ ↦ by
    dsimp [z]; split_ifs <;> simp
  have hfun : (fun r : Fin ρ ↦ ∑ k ∈ Finset.range (Λ r + 1), (PowerSeries.X : ℂ⟦X⟧) ^ k) =
      fun r ↦ bAryFactorSeries (z r) := funext fun r ↦ (bAryFactorSeries_ite_le (Λ r)).symm
  rw [hfun]
  refine (hasSum_bAryProductSeries_evalAt hb (le_refl (1 : ℝ)) hz
    (by simpa using hq)).congr_fun fun n ↦ ?_
  have hc := congrArg (PowerSeries.coeff n) (powerSeriesMk_restrictedBAryCount_eq b hb Λ ℂ)
  rw [PowerSeries.coeff_mk, hfun] at hc; rw [hc]

/-- Analytic infinite-product identity (`HasProd`) for `restrictedBAryCount b ρ Λ` on `‖q‖ < 1`
(for `2 ≤ b` and any `ρ : ℕ`, `Λ : Fin ρ → ℕ`). -/
theorem hasProd_restrictedBAryCount_complex (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ}
    (Λ : Fin ρ → ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ ∏ r : Fin ρ, ∑ k ∈ Finset.range (Λ r + 1), q ^ (k * b ^ j))
      (∑' n : ℕ, (restrictedBAryCount b ρ Λ n : ℂ) * q ^ n) := by
  let z : Fin ρ → ℕ → ℂ := fun r k ↦ if k ≤ Λ r then 1 else 0
  have hz : ∀ r {k : ℕ}, 1 ≤ k → ‖z r k‖ ≤ (1 : ℝ) ^ k := fun r {k} _ ↦ by
    dsimp [z]; split_ifs <;> simp
  have hfun : (fun r : Fin ρ ↦ ∑ k ∈ Finset.range (Λ r + 1), (PowerSeries.X : ℂ⟦X⟧) ^ k) =
      fun r ↦ bAryFactorSeries (z r) := funext fun r ↦ (bAryFactorSeries_ite_le (Λ r)).symm
  have hs := hasSum_restrictedBAryCount_complex b hb Λ hq; rw [hfun] at hs
  have hp := hasProd_bAryProduct_complex hb (le_refl (1 : ℝ)) hz (by simpa using hq)
  rw [← hs.tsum_eq] at hp
  refine hp.congr_fun fun j ↦ Finset.prod_congr rfl fun r _ ↦ ?_
  rw [evalAt_bAryFactorSeries_ite_le]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm]

/-- Analytic generating-function equality (`∑' n = ∏' j`) for `restrictedBAryCount b ρ Λ` on
`‖q‖ < 1` (for `2 ≤ b` and any `ρ : ℕ`, `Λ : Fin ρ → ℕ`). -/
theorem tsum_restrictedBAryCount_eq_tprod_complex (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ}
    (Λ : Fin ρ → ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (restrictedBAryCount b ρ Λ n : ℂ) * q ^ n =
      ∏' j : ℕ, ∏ r : Fin ρ, ∑ k ∈ Finset.range (Λ r + 1), q ^ (k * b ^ j) :=
  (hasProd_restrictedBAryCount_complex b hb Λ hq).tprod_eq.symm

/-- Finite telescoping product for base `b : ℕ` and `‖q‖ < 1` over `ℂ`. -/
theorem prod_range_geom_base_pow_complex {b : ℕ} (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∏ j ∈ Finset.range (k + 1), ∑ t ∈ Finset.range b, q ^ (t * b ^ j) =
      (1 - q ^ (b ^ (k + 1))) / (1 - q) := by
  have h1q : 1 - q ≠ 0 := fun h0 ↦ by
    have : q = 1 := (sub_eq_zero.mp h0).symm; rw [this, norm_one] at hq; exact lt_irrefl _ hq
  rw [eq_div_iff h1q, mul_comm]; exact mul_prod_range_geom_base_pow b k q

/-- Infinite base-`b` geometric product (`HasProd` form) on `‖q‖ < 1` for `2 ≤ b`. -/
theorem hasProd_geom_base_pow_complex {b : ℕ} (hb : 2 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ ∑ t ∈ Finset.range b, q ^ (t * b ^ j)) ((1 - q)⁻¹) :=
  tprod_geom_base_pow_complex_core hb hq

/-- Infinite base-`b` geometric product (`tprod` form) on `‖q‖ < 1` for `2 ≤ b`. -/
theorem tprod_geom_base_pow_complex {b : ℕ} (hb : 2 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    ∏' j : ℕ, ∑ t ∈ Finset.range b, q ^ (t * b ^ j) = (1 - q)⁻¹ :=
  (hasProd_geom_base_pow_complex hb hq).tprod_eq

private lemma coeff_zero_one_sub_X_mul {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X) * g) = PowerSeries.coeff 0 g := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]; simp

private lemma coeff_succ_one_sub_X_mul {R : Type*} [CommRing R] (g : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff (m + 1) ((1 - PowerSeries.X) * g) =
      PowerSeries.coeff (m + 1) g - PowerSeries.coeff m g := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ PowerSeries.coeff x (PowerSeries.X : R⟦X⟧) * PowerSeries.coeff y g),
    Finset.sum_eq_single 1]
  · simp
  · intro k _ hk1; rw [PowerSeries.coeff_X, ite_eq_right hk1, zero_mul]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma constantCoeff_sum_range_X_pow {R : Type*} [CommRing R] {b : ℕ} (hb : 1 ≤ b) :
    PowerSeries.constantCoeff (∑ t ∈ Finset.range b, (PowerSeries.X : R⟦X⟧) ^ t) = 1 := by
  rw [← Nat.sub_add_cancel hb, Finset.sum_range_succ' _ (b - 1), map_add, map_sum, pow_zero,
    map_one, Finset.sum_eq_zero (fun k _ ↦ by simp [pow_succ]), zero_add]

/-- Formal base-`b` geometric product identity in `R⟦X⟧` for `2 ≤ b`. -/
theorem bAryProductSeries_geom_eq_mk_one {b : ℕ} (hb : 2 ≤ b) (R : Type*) [CommRing R] :
    bAryProductSeries b hb (fun _ : Fin 1 ↦ ∑ t ∈ Finset.range b, (PowerSeries.X : R⟦X⟧) ^ t) =
      PowerSeries.mk 1 := by
  let g : R⟦X⟧ := ∑ t ∈ Finset.range b, (PowerSeries.X : R⟦X⟧) ^ t
  have hg0 : PowerSeries.constantCoeff g = 1 := constantCoeff_sum_range_X_pow (by omega)
  ext n; let P : R⟦X⟧ := ∏ j ∈ Finset.range (n + 1),
    PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (∏ _ : Fin 1, g)
  have hP_eq := coeff_bAryProductSeries_eq_coeff_prod hb (fun _ : Fin 1 ↦ hg0) (Nat.lt_succ_self n)
  have hP_prod : P = ∏ j ∈ Finset.range (n + 1),
      ∑ t ∈ Finset.range b, (PowerSeries.X : R⟦X⟧) ^ (t * b ^ j) :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [Fin.prod_univ_one, map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm]
  have hmul : (1 - (PowerSeries.X : R⟦X⟧)) * P = 1 - PowerSeries.X ^ (b ^ (n + 1)) := by
    rw [hP_prod]; exact mul_prod_range_geom_base_pow b n PowerSeries.X
  have hm_eq : ∀ m ≤ n, PowerSeries.coeff m P = 1 := fun m hm ↦ by
    induction m with
    | zero =>
      have hc0 := congrArg (PowerSeries.coeff 0) hmul
      rw [coeff_zero_one_sub_X_mul, map_sub, PowerSeries.coeff_one, ite_eq_left rfl,
        PowerSeries.coeff_X_pow, ite_eq_right (pow_ne_zero _ (by omega)).symm, sub_zero] at hc0
      exact hc0
    | succ m ih =>
      have hcm := congrArg (PowerSeries.coeff (m + 1)) hmul
      have hlt : m + 1 < b ^ (n + 1) := by have := lt_pow_of_two_le hb (n + 1); omega
      rw [coeff_succ_one_sub_X_mul, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero m), PowerSeries.coeff_X_pow,
        ite_eq_right (by omega : m + 1 ≠ b ^ (n + 1)), sub_zero] at hcm
      exact (sub_eq_zero.mp hcm).trans (ih (Nat.le_of_succ_le hm))
  rw [hP_eq, hm_eq n le_rfl, PowerSeries.coeff_mk, Pi.one_apply]

/-- Conjugation bijection between partitions of `n` with parts `≤ k` and at most `k` parts. -/
def restricted_le_equiv_card_parts_le (n k : ℕ) :
    {p : n.Partition // p ∈ Nat.Partition.restricted n (· ≤ k)} ≃
      {p : n.Partition // p.parts.card ≤ k} where
  toFun p := ⟨p.1.conjugate, by
    rw [Nat.Partition.card_conjugate_parts]; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (Finset.mem_filter.mp p.2).2 _ (Nat.Partition.largestPart_mem_parts hn p.1)⟩
  invFun q := ⟨q.1.conjugate, by
    rw [Nat.Partition.restricted, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a ha ↦ (Nat.Partition.le_largestPart_of_mem ha).trans ?_⟩
    rw [Nat.Partition.largestPart_conjugate]; exact q.2⟩
  left_inv p := Subtype.ext (Nat.Partition.conjugate_conjugate p.1)
  right_inv q := Subtype.ext (Nat.Partition.conjugate_conjugate q.1)

/-- Counting identity between partitions of `n` with parts `≤ k` and with at most `k` parts. -/
theorem card_restricted_le_eq_card_parts_le (n k : ℕ) :
    #(Nat.Partition.restricted n (· ≤ k)) = #{p : n.Partition | p.parts.card ≤ k} := by
  classical
  rw [← Fintype.card_coe (Nat.Partition.restricted n (· ≤ k)),
    Fintype.card_congr (restricted_le_equiv_card_parts_le n k), Fintype.card_subtype]

/-- Occurring-part equivalence for `k`-color binary partitions with exact multiplicity `i + 1`. -/
theorem isColoredBAryMult_exactMult_iff (k : ℕ) {n : ℕ}
    (Λ : Combinatorics.ColoredPartition (bAryColorWeight 2 k) n) :
    IsColoredBAryMult 2 k (fun i m ↦ m = 0 ∨ m = i.1 + 1) Λ ↔
      ∀ p ∈ Λ.parts, p.2 < k → Λ.parts.count p = p.2 + 1 := by
  rw [isColoredBAryMult_iff_forall_mem (fun _ ↦ Or.inl rfl)]
  refine forall₂_congr fun p hp ↦ forall_congr' fun hr ↦ ?_
  have hpos : 0 < Λ.parts.count p := Multiset.count_pos.mpr hp; dsimp only; omega

/-- Occurring-part equivalence for `k`-color `b`-ary partitions with multiplicity in
`{(i + 1), ..., (b - 1) * (i + 1)}`. -/
theorem isColoredBAryMult_multInIcc_iff (b k : ℕ) {n : ℕ}
    (Λ : Combinatorics.ColoredPartition (bAryColorWeight b k) n) :
    IsColoredBAryMult b k (fun i m ↦ m = 0 ∨ ∃ t ∈ Finset.Icc 1 (b - 1), m = t * (i.1 + 1)) Λ ↔
      ∀ p ∈ Λ.parts, p.2 < k → ∃ t ∈ Finset.Icc 1 (b - 1), Λ.parts.count p = t * (p.2 + 1) := by
  rw [isColoredBAryMult_iff_forall_mem (fun _ ↦ Or.inl rfl)]
  refine forall₂_congr fun p hp ↦ forall_congr' fun hr ↦ ?_
  have hpos : 0 < Λ.parts.count p := Multiset.count_pos.mpr hp; dsimp only
  exact ⟨fun h ↦ h.elim (fun h0 ↦ by omega) id, Or.inr⟩

private lemma hasSum_X_pow_mul {R : Type*} [CommRing R] [TopologicalSpace R]
    {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun j : ℕ ↦ (PowerSeries.X : R⟦X⟧) ^ (m * j))
      (PowerSeries.expand m (by omega) (PowerSeries.mk 1 : R⟦X⟧)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [PowerSeries.coeff_expand]
  by_cases hd : m ∣ n
  · obtain ⟨j₀, rfl⟩ := hd
    rw [ite_eq_left ⟨j₀, rfl⟩, Nat.mul_div_cancel_left j₀ hm, PowerSeries.coeff_mk, Pi.one_apply]
    convert hasSum_single j₀ fun j hj ↦ ?_
    · simp
    · rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ hj (Nat.mul_left_cancel hm h.symm))]
  · rw [ite_eq_right hd]
    exact hasSum_zero.congr_fun fun j ↦ by
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ hd ⟨j, h⟩)]

/-- Formal generating-function identity for partitions with parts at most `k`. -/
theorem powerSeriesMk_restricted_le_eq_prod_expand (k : ℕ) (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (· ≤ k)) : R)) = ∏ i : Fin k,
      PowerSeries.expand (i.1 + 1) (Nat.succ_pos i.1).ne' (PowerSeries.mk 1 : R⟦X⟧) := by
  let instTop : TopologicalSpace R := ⊥
  have instDisc : DiscreteTopology R := ⟨rfl⟩
  have hp := Nat.Partition.hasProd_powerSeriesMk_card_restricted R (· ≤ k)
  have hfin : (∏ i ∈ Finset.range k,
      if i + 1 ≤ k then ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j) else 1) =
      PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (· ≤ k)) : R)) := by
    rw [← hp.tprod_eq]; symm
    exact tprod_eq_prod fun i hi ↦ ite_eq_right (by rw [Finset.mem_range] at hi; omega)
  rw [← hfin, Finset.prod_range]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ite_eq_left (Nat.succ_le_of_lt i.isLt)]; exact (hasSum_X_pow_mul (Nat.succ_pos i.1)).tsum_eq

private lemma onOpenDisc_fin_prod_one {m : ℕ} (g : Fin m → ℂ⟦X⟧)
    (hg : ∀ i, (g i).OnOpenDisc 1) : (∏ i : Fin m, g i).OnOpenDisc 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.prod_univ_succ]; exact (hg 0).mul (ih (fun i ↦ g i.succ) fun i ↦ hg i.succ)

private lemma evalAt_fin_prod_onOpenDisc_one {m : ℕ} (g : Fin m → ℂ⟦X⟧)
    (hg : ∀ i, (g i).OnOpenDisc 1) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏ i : Fin m, g i).evalAt q = ∏ i : Fin m, (g i).evalAt q := by
  let sub : Fin m → PowerSeries.OnOpenDisc.subring ℂ 1 := fun i ↦
    ⟨g i, PowerSeries.OnOpenDisc.mem_subring.mpr (hg i)⟩
  have hprod : (∏ i : Fin m, g i) =
      ((∏ i : Fin m, sub i : PowerSeries.OnOpenDisc.subring ℂ 1) : ℂ⟦X⟧) := by push_cast; rfl
  rw [hprod, ← PowerSeries.OnOpenDisc.evalAtHom_apply hq, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ PowerSeries.OnOpenDisc.evalAtHom_apply (R := ℂ) hq _

/-- Analytic generating-function identity (`HasSum` form) for partitions with parts `≤ k` on
`‖q‖ < 1`. -/
theorem hasSum_restricted_le_complex (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (#(Nat.Partition.restricted n (· ≤ k)) : ℂ) * q ^ n)
      (∏ i : Fin k, (1 - q ^ (i.1 + 1))⁻¹) := by
  let g : Fin k → ℂ⟦X⟧ := fun i ↦
    PowerSeries.expand (i.1 + 1) (Nat.succ_pos i.1).ne' (PowerSeries.mk 1 : ℂ⟦X⟧)
  have h1 : (PowerSeries.mk 1 : ℂ⟦X⟧).OnOpenDisc 1 := by
    simpa [bAryFactorSeries_const_one] using
      onOpenDisc_bAryFactorSeries (le_refl (1 : ℝ)) (z := fun _ ↦ (1 : ℂ)) (fun _ ↦ by simp)
  have hg : ∀ i : Fin k, (g i).OnOpenDisc 1 := fun i ↦
    onOpenDisc_expand_of_le_one h1 (le_refl 1) (Nat.succ_pos i.1)
  have hsum := (onOpenDisc_fin_prod_one g hg).hasSum_evalAt hq
  have heval : (∏ i : Fin k, g i).evalAt q = ∏ i : Fin k, (1 - q ^ (i.1 + 1))⁻¹ := by
    rw [evalAt_fin_prod_onOpenDisc_one g hg hq]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [evalAt_expand _ (Nat.succ_pos i.1) q, ← bAryFactorSeries_const_one]
    exact evalAt_bAryFactorSeries_const_one
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero i.1))
  rw [heval] at hsum; refine hsum.congr_fun fun n ↦ ?_
  have hc := congrArg (PowerSeries.coeff n) (powerSeriesMk_restricted_le_eq_prod_expand k ℂ)
  rw [PowerSeries.coeff_mk] at hc; rw [smul_eq_mul, ← hc]

/-- Analytic generating-function equality (`tsum` form) for partitions with parts `≤ k` on
`‖q‖ < 1`. -/
theorem tsum_restricted_le_eq_prod_complex (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (#(Nat.Partition.restricted n (· ≤ k)) : ℂ) * q ^ n =
      ∏ i : Fin k, (1 - q ^ (i.1 + 1))⁻¹ := (hasSum_restricted_le_complex k hq).tsum_eq

/-- Factor series for multiplicities in `{0} ∪ {t * m | 1 ≤ t ≤ b - 1}` equals
`∑ t ∈ Finset.range b, X ^ (t * m)`. -/
theorem bAryFactorSeries_multInIcc {R : Type*} [CommRing R] {b m : ℕ} (hb : 2 ≤ b)
    (hm : 1 ≤ m) :
    bAryFactorSeries (fun k ↦ by
        classical exact if (k = 0 ∨ ∃ t ∈ Finset.Icc 1 (b - 1), k = t * m) then (1 : R) else 0) =
      ∑ t ∈ Finset.range b, (PowerSeries.X : R⟦X⟧) ^ (t * m) := by
  classical
  ext n; rw [map_sum]; simp_rw [PowerSeries.coeff_X_pow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_bAryFactorSeries_zero, Finset.sum_eq_single 0]
    · simp
    · intro t _ ht
      exact ite_eq_right (fun h ↦ ht ((Nat.mul_eq_zero.mp h.symm).resolve_right (by omega)))
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega : 0 < b)) h0
  · rw [coeff_bAryFactorSeries_of_pos _ hn]
    by_cases hex : ∃ t ∈ Finset.Icc 1 (b - 1), n = t * m
    · obtain ⟨t₀, ht₀, hnt⟩ := hex; rw [Finset.mem_Icc] at ht₀
      rw [ite_eq_left (Or.inr ⟨t₀, Finset.mem_Icc.mpr ht₀, hnt⟩), Finset.sum_eq_single t₀]
      · simp [hnt]
      · intro t _ ht; exact ite_eq_right (fun h ↦ ht (Nat.mul_right_cancel hm (hnt ▸ h).symm))
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right (fun h ↦ h.elim hn.ne' hex)]
      symm; refine Finset.sum_eq_zero fun t ht ↦ ?_; rw [Finset.mem_range] at ht
      refine ite_eq_right fun htm ↦ ?_; rcases Nat.eq_zero_or_pos t with rfl | htp
      · simp at htm; omega
      · exact hex ⟨t, Finset.mem_Icc.mpr ⟨htp, by omega⟩, htm⟩

private lemma expand_comm_pow {R : Type*} [CommRing R] {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0)
    (g : R⟦X⟧) :
    PowerSeries.expand a ha (PowerSeries.expand c hc g) =
      PowerSeries.expand c hc (PowerSeries.expand a ha g) := by
  ext s; simp only [PowerSeries.coeff_expand]
  by_cases ha_dvd : a ∣ s <;> by_cases hc_dvd : c ∣ s
  · have h1 : c ∣ s / a ↔ a ∣ s / c := by
      rw [Nat.dvd_div_iff_mul_dvd ha_dvd, Nat.dvd_div_iff_mul_dvd hc_dvd, mul_comm]
    by_cases hc' : c ∣ s / a
    · have ha' : a ∣ s / c := h1.mp hc'
      rw [ite_eq_left ha_dvd, ite_eq_left hc', ite_eq_left hc_dvd, ite_eq_left ha',
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm a c]
    · have ha' : ¬ a ∣ s / c := fun h ↦ hc' (h1.mpr h)
      rw [ite_eq_left ha_dvd, ite_eq_right hc', ite_eq_left hc_dvd, ite_eq_right ha']
  · rw [ite_eq_left ha_dvd, ite_eq_right (fun h ↦ hc_dvd (dvd_trans h (Nat.div_dvd_of_dvd ha_dvd))),
      ite_eq_right hc_dvd]
  · rw [ite_eq_right ha_dvd, ite_eq_left hc_dvd,
      ite_eq_right (fun h ↦ ha_dvd (dvd_trans h (Nat.div_dvd_of_dvd hc_dvd)))]
  · rw [ite_eq_right ha_dvd, ite_eq_right hc_dvd]

private lemma expand_bAryProductSeries_finOne {b : ℕ} (hb : 2 ≤ b) {R : Type*} [CommRing R]
    (g : R⟦X⟧) (hg : PowerSeries.constantCoeff g = 1) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.expand m (by omega) (bAryProductSeries b hb (fun _ : Fin 1 ↦ g)) =
      bAryProductSeries b hb (fun _ : Fin 1 ↦ PowerSeries.expand m (by omega) g) := by
  ext n; rw [PowerSeries.coeff_expand]
  have hf2 : ∀ _ : Fin 1, PowerSeries.constantCoeff (PowerSeries.expand m (by omega) g) = 1 :=
    fun _ ↦ by simp [hg]
  rw [coeff_bAryProductSeries_eq_coeff_prod hb hf2 (Nat.lt_succ_self n)]
  have hprod : (∏ j ∈ Finset.range (n + 1), PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega))
      (∏ _ : Fin 1, PowerSeries.expand m (by omega) g)) =
      PowerSeries.expand m (by omega) (∏ j ∈ Finset.range (n + 1),
        PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (∏ _ : Fin 1, g)) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_one, Fin.prod_univ_one]; exact expand_comm_pow _ _ g
  rw [hprod, PowerSeries.coeff_expand]; by_cases hd : m ∣ n
  · obtain ⟨k, hnk⟩ := hd; subst hnk
    have hk : k < m * k + 1 := by have := Nat.le_mul_of_pos_left k hm; omega
    rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left ⟨k, rfl⟩, Nat.mul_div_cancel_left k hm,
      coeff_bAryProductSeries_eq_coeff_prod hb (fun _ : Fin 1 ↦ hg) hk]
  · rw [ite_eq_right hd, ite_eq_right hd]

private lemma coeff_fin_prod_congr {ι R : Type*} [CommRing R] (s : Finset ι)
    {u v : ι → R⟦X⟧} {N : ℕ}
    (h : ∀ i ∈ s, ∀ m ≤ N, PowerSeries.coeff m (u i) = PowerSeries.coeff m (v i)) :
    ∀ m ≤ N, PowerSeries.coeff m (∏ i ∈ s, u i) = PowerSeries.coeff m (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m _; simp
  | insert a s ha ih =>
    intro m hm
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_; have := Finset.mem_antidiagonal.mp hpq
    rw [h a (Finset.mem_insert_self a s) pq.1 (by omega),
      ih (fun i hi m' hm' ↦ h i (Finset.mem_insert_of_mem hi) m' hm') pq.2 (by omega)]

/-- Formal generating-function identity linking partitions with parts `≤ k` to `k`-color `b`-ary
partitions. -/
theorem powerSeriesMk_restricted_le_eq_bAryProductSeries {b : ℕ} (hb : 2 ≤ b) (k : ℕ)
    (R : Type*) [CommRing R] :
    PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (· ≤ k)) : R)) = bAryProductSeries b hb
      (fun i : Fin k ↦ ∑ t ∈ Finset.range b, (PowerSeries.X : R⟦X⟧) ^ (t * (i.1 + 1))) := by
  let g : R⟦X⟧ := ∑ t ∈ Finset.range b, (PowerSeries.X : R⟦X⟧) ^ t
  have hg0 : PowerSeries.constantCoeff g = 1 := constantCoeff_sum_range_X_pow (by omega)
  let f : Fin k → R⟦X⟧ := fun i ↦ PowerSeries.expand (i.1 + 1) (Nat.succ_pos i.1).ne' g
  have hf : ∀ i, PowerSeries.constantCoeff (f i) = 1 := fun i ↦ by simp [f, hg0]
  have hf_eq : f = fun i : Fin k ↦
      ∑ t ∈ Finset.range b, (PowerSeries.X : R⟦X⟧) ^ (t * (i.1 + 1)) := by
    funext i; dsimp [f, g]; rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [map_pow, PowerSeries.expand_X, ← pow_mul, mul_comm]
  rw [← hf_eq, powerSeriesMk_restricted_le_eq_prod_expand k R]
  have hleft : (∏ i : Fin k, PowerSeries.expand (i.1 + 1) (Nat.succ_pos i.1).ne'
      (PowerSeries.mk 1 : R⟦X⟧)) = ∏ i : Fin k, bAryProductSeries b hb (fun _ : Fin 1 ↦ f i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [← bAryProductSeries_geom_eq_mk_one hb R]
      exact expand_bAryProductSeries_finOne hb g hg0 (Nat.succ_pos i.1)
  rw [hleft]; ext n; rw [coeff_bAryProductSeries_eq_coeff_prod hb hf (Nat.lt_succ_self n)]
  have h1 := coeff_fin_prod_congr (Finset.univ : Finset (Fin k))
    (u := fun i ↦ bAryProductSeries b hb (fun _ : Fin 1 ↦ f i))
    (v := fun i ↦ ∏ j ∈ Finset.range (n + 1),
      PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (f i))
    (fun i _ m hm ↦ by
      rw [coeff_bAryProductSeries_eq_coeff_prod hb (fun _ : Fin 1 ↦ hf i)
        (Nat.lt_of_le_of_lt hm (Nat.lt_succ_self n))]
      exact congrArg (PowerSeries.coeff m)
        (Finset.prod_congr rfl fun j _ ↦ by rw [Fin.prod_univ_one])) n le_rfl
  rw [h1]; congr 1; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ ↦
    (map_prod (PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega))) f Finset.univ).symm

/-- Analytic infinite-product identity (`HasProd` form) linking partitions with parts `≤ k` to
`k`-color `b`-ary partitions on `‖q‖ < 1`. -/
theorem hasProd_restricted_le_bAry_complex {b : ℕ} (hb : 2 ≤ b) (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ ∏ i : Fin k, ∑ t ∈ Finset.range b, q ^ (t * (i.1 + 1) * b ^ j))
      (∑' n : ℕ, (#(Nat.Partition.restricted n (· ≤ k)) : ℂ) * q ^ n) := by
  have hfactor : ∀ i : Fin k, HasProd
      (fun j : ℕ ↦ ∑ t ∈ Finset.range b, q ^ (t * (i.1 + 1) * b ^ j))
      ((1 - q ^ (i.1 + 1))⁻¹) := fun i ↦ by
    have hpow : ‖q ^ (i.1 + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero i.1)
    refine (hasProd_geom_base_pow_complex hb hpow).congr_fun fun j ↦
      Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul]; congr 1; ring
  have hprod : ∀ (m : ℕ) (u : Fin m → ℕ → ℂ) (v : Fin m → ℂ), (∀ i, HasProd (u i) (v i)) →
      HasProd (fun j : ℕ ↦ ∏ i : Fin m, u i j) (∏ i : Fin m, v i) := fun m u v huv ↦ by
    induction m with
    | zero => simp [hasProd_one]
    | succ m ih =>
      rw [Fin.prod_univ_succ]
      exact ((huv 0).mul (ih (fun i ↦ u i.succ) (fun i ↦ v i.succ) (fun i ↦ huv i.succ))).congr_fun
        fun j ↦ Fin.prod_univ_succ (fun i ↦ u i j)
  rw [tsum_restricted_le_eq_prod_complex k hq]; exact hprod k _ _ hfactor

/-- Analytic infinite-product equality (`∑' n = ∏' j`) linking partitions with parts `≤ k` to
`k`-color `b`-ary partitions on `‖q‖ < 1`. -/
theorem tsum_restricted_le_eq_tprod_bAry_complex {b : ℕ} (hb : 2 ≤ b) (k : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (#(Nat.Partition.restricted n (· ≤ k)) : ℂ) * q ^ n =
      ∏' j : ℕ, ∏ i : Fin k, ∑ t ∈ Finset.range b, q ^ (t * (i.1 + 1) * b ^ j) :=
  (hasProd_restricted_le_bAry_complex hb k hq).tprod_eq.symm

/-- Equality for all `k, n : ℕ` and base `b ≥ 2` between partitions of `n` with parts `≤ k` and
`k`-color `b`-ary partitions where occurring parts of color `i` have multiplicity in
`{i + 1, 2 * (i + 1), ..., (b - 1) * (i + 1)}`. -/
theorem card_restricted_le_eq_bAry_mult_in_Icc {b : ℕ} (hb : 2 ≤ b) (k n : ℕ) :
    #(Nat.Partition.restricted n (· ≤ k)) = coloredBAryCount b k
      (fun i m ↦ m = 0 ∨ ∃ t ∈ Finset.Icc 1 (b - 1), m = t * (i.1 + 1)) n := by
  have hs := congrArg (PowerSeries.coeff n)
    (powerSeriesMk_restricted_le_eq_bAryProductSeries hb k ℤ)
  rw [PowerSeries.coeff_mk] at hs
  have hs' : (#(Nat.Partition.restricted n (· ≤ k)) : ℤ) = (coloredBAryCount b k
      (fun i m ↦ m = 0 ∨ ∃ t ∈ Finset.Icc 1 (b - 1), m = t * (i.1 + 1)) n : ℤ) := by
    rw [hs, ← coeff_bAryProductSeries_indicator_eq_coloredBAryCount hb k
      (fun i m ↦ m = 0 ∨ ∃ t ∈ Finset.Icc 1 (b - 1), m = t * (i.1 + 1)) (fun _ ↦ Or.inl rfl) n]
    congr 2; funext i; rw [← bAryFactorSeries_multInIcc hb (Nat.succ_pos i.1)]
    exact bAryFactorSeries_congr_pos fun m _ ↦ by split_ifs <;> rfl
  exact_mod_cast hs'

/-- Equality for all `k, n : ℕ` between partitions of `n` with parts `≤ k` and `k`-color binary
partitions where occurring parts of color `i` have exact multiplicity `i + 1`. -/
theorem card_restricted_le_eq_binary_exactMult (k n : ℕ) :
    #(Nat.Partition.restricted n (· ≤ k)) =
      coloredBAryCount 2 k (fun i m ↦ m = 0 ∨ m = i.1 + 1) n := by
  rw [card_restricted_le_eq_bAry_mult_in_Icc (b := 2) (by omega) k n]
  exact coloredBAryCount_congr 2 k (fun i m ↦ by simp) n

/-- Equality for all `k, n : ℕ` between partitions of `n` with at most `k` parts and `k`-color
binary partitions where occurring parts of color `i` have exact multiplicity `i + 1`. -/
theorem card_parts_le_eq_binary_exactMult (k n : ℕ) :
    #{p : n.Partition | p.parts.card ≤ k} =
      coloredBAryCount 2 k (fun i m ↦ m = 0 ∨ m = i.1 + 1) n := by
  rw [← card_restricted_le_eq_card_parts_le, card_restricted_le_eq_binary_exactMult k n]

private lemma coeff_mul_eq_of_le {N : ℕ} {f₁ f₂ : ℤ⟦X⟧} {p₁ p₂ : ℤ[X]}
    (h₁ : ∀ m ≤ N, PowerSeries.coeff m f₁ = p₁.coeff m)
    (h₂ : ∀ m ≤ N, PowerSeries.coeff m f₂ = p₂.coeff m) :
    ∀ m ≤ N, PowerSeries.coeff m (f₁ * f₂) = (p₁ * p₂).coeff m := fun m hm ↦ by
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]; refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have := Finset.mem_antidiagonal.mp hpq; rw [h₁ pq.1 (by omega), h₂ pq.2 (by omega)]

private lemma coeff_six_restricted_le_three : #(Nat.Partition.restricted 6 (· ≤ 3)) = 7 := by
  have hs := congrArg (PowerSeries.coeff 6) (powerSeriesMk_restricted_le_eq_prod_expand 3 ℤ)
  rw [PowerSeries.coeff_mk, Fin.prod_univ_three] at hs
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hs
  let q1 : ℤ[X] := 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
    Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6
  let q2 : ℤ[X] := 1 + Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X ^ 6
  let q3 : ℤ[X] := 1 + Polynomial.X ^ 3 + Polynomial.X ^ 6
  have h1 : ∀ m ≤ 6, PowerSeries.coeff m
      (PowerSeries.expand 1 (by omega) (PowerSeries.mk 1 : ℤ⟦X⟧)) = q1.coeff m := fun m hm ↦ by
    rw [PowerSeries.coeff_expand]
    interval_cases m <;> simp [q1, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have h2 : ∀ m ≤ 6, PowerSeries.coeff m
      (PowerSeries.expand 2 (by omega) (PowerSeries.mk 1 : ℤ⟦X⟧)) = q2.coeff m := fun m hm ↦ by
    rw [PowerSeries.coeff_expand]
    interval_cases m <;> simp [q2, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  have h3 : ∀ m ≤ 6, PowerSeries.coeff m
      (PowerSeries.expand 3 (by omega) (PowerSeries.mk 1 : ℤ⟦X⟧)) = q3.coeff m := fun m hm ↦ by
    rw [PowerSeries.coeff_expand]
    interval_cases m <;> simp [q3, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  rw [coeff_mul_eq_of_le (coeff_mul_eq_of_le h1 h2) h3 6 le_rfl] at hs
  have hcoeff : (q1 * q2 * q3).coeff 6 = 7 := by
    have hmul : q1 * q2 * q3 = 1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
        4 * Polynomial.X ^ 4 + 5 * Polynomial.X ^ 5 + 7 * Polynomial.X ^ 6 + 7 * Polynomial.X ^ 7 +
        8 * Polynomial.X ^ 8 + 8 * Polynomial.X ^ 9 + 8 * Polynomial.X ^ 10 +
        7 * Polynomial.X ^ 11 + 7 * Polynomial.X ^ 12 + 5 * Polynomial.X ^ 13 +
        4 * Polynomial.X ^ 14 + 3 * Polynomial.X ^ 15 + 2 * Polynomial.X ^ 16 +
        Polynomial.X ^ 17 + Polynomial.X ^ 18 := by dsimp [q1, q2, q3]; ring
    rw [hmul]; simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  rw [hcoeff] at hs; exact_mod_cast hs

/-- Concrete numerical verification for `k = 3`, `n = 6` in base `b = 2`. -/
theorem example_restricted_le_three_six :
    #(Nat.Partition.restricted 6 (· ≤ 3)) = 7 ∧
      #{p : (6 : ℕ).Partition | p.parts.card ≤ 3} = 7 ∧
      coloredBAryCount 2 3 (fun i m ↦ m = 0 ∨ m = i.1 + 1) 6 = 7 := by
  have h := coeff_six_restricted_le_three; refine ⟨h, ?_, ?_⟩
  · rw [← card_restricted_le_eq_card_parts_le, h]
  · rw [← card_restricted_le_eq_binary_exactMult 3 6, h]

/-- Concrete numerical verification for `k = 3`, `b = 3`, `n = 6`. -/
theorem example_ternary_three_six :
    coloredBAryCount 3 3 (fun i m ↦ m = 0 ∨ ∃ t ∈ Finset.Icc 1 2, m = t * (i.1 + 1)) 6 = 7 := by
  have h := card_restricted_le_eq_bAry_mult_in_Icc (b := 3) (by omega) 3 6
  simp only [Nat.reduceSub] at h; rw [← h, coeff_six_restricted_le_three]

end Papers.arxiv_2609_03248
