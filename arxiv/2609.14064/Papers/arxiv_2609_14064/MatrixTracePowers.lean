module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kochrekar, A. S. Garge, "Matrices
   over non-commutative rings as sums of fifth and seventh powers", arXiv:2609.14064,
   https://arxiv.org/abs/2609.14064. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14064.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Section 1 Matrix Trace Powers, Cyclic Orbits, and Trace-Power Subgroups

Formalizes the Section 1 preliminaries of Kochrekar and Garge (*Matrices over non-commutative
rings as sums of fifth and seventh powers*, `arXiv:2609.14064`), together with shared cyclic-sum
and prime-power binomial helpers used in the `n ≥ p` and `n < p` sections.

## Main results
* `cyclicSum_eq_sum_commutators_add_nsmul`, `prop_p1` — `[KK, Proposition 2.1]`.
* `pow_apply_eq_sum_walks`, `trace_pow_eq_sum_fin_walks`, `thm_strthm` — Theorem `\label{strthm}`.
* `cor_orbcor`, `cor_orbit_card_dvd`, `cor_prime_orbit_size` — Corollary `\label{orbcor}` and
  the unlabelled prime-orbit corollary.
* `trace_pow_eq_diag_add_cyclicSums`, `prop_p3` — `[KK, Proposition 2.2]` and its
  unrestricted version valid for all `n` and prime `p`.
* `neg_trace_pow_mem_tracePowerSubmonoid`, `tracePowerSubgroup`, `lem_subgrouplem`,
  `cor_coprimecor` — repaired `\label{subgrouplem}` and `\label{coprimecor}` under
  `Odd p ∨ 2 ≤ n`.
* `cyclicSum_fin_sum_eq_finset_sum`, `cyclicSum_s52_sum_eq_finset_sum`, `pow_prime_add_eq`,
  `pow_odd_prime_add_eq`, `finset_sum_pow_prime_eq_single_pow`,
  `finset_sum_pow_five_eq_single_pow_mem_S52` — shared helpers for downstream sections.
-/

namespace Papers.arxiv_2609_14064

open scoped Matrix

public section

section CyclicCommutators

private theorem cyclicProd_eq_comm_mul {R : Type*} [Ring R] {k : ℕ} (a : Fin k → R)
    (j : Fin k) :
    have : NeZero k := ⟨Nat.ne_of_gt j.pos⟩
    ∃ x y : R, cyclicProd a 0 = x * y ∧ cyclicProd a j = y * x := by
  have : NeZero k := ⟨Nat.ne_of_gt j.pos⟩
  let lx : List R :=
    (List.finRange j.1).map fun i ↦ a ⟨i.1, Nat.lt_trans i.isLt j.isLt⟩
  let ly : List R :=
    (List.finRange (k - j.1)).map fun i ↦ a ⟨j.1 + i.1, by omega⟩
  refine ⟨lx.prod, ly.prod, ?_, ?_⟩
  · have h0 : (List.finRange k).map (fun i ↦ a (i + 0)) = lx ++ ly := by
      refine List.ext_getElem (by simp [lx, ly]) fun n hn1 _ ↦ ?_
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, add_zero,
        List.getElem_append, List.length_map, List.length_finRange, lx, ly]
      split_ifs with hlt
      · rfl
      · congr 1; exact Fin.ext (by dsimp; omega)
    rw [cyclicProd_def, h0, List.prod_append]
  · have hj : (List.finRange k).map (fun i ↦ a (i + j)) = ly ++ lx := by
      refine List.ext_getElem (by simp [lx, ly]) fun n hn1 _ ↦ ?_
      have hn_lt : n < k := by simpa only [List.length_map, List.length_finRange] using hn1
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_append,
        List.length_map, List.length_finRange, lx, ly]
      split_ifs with hlt
      · congr 1
        refine Fin.ext ?_
        simp only [Fin.val_add, Fin.val_cast]
        rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
      · congr 1
        refine Fin.ext ?_
        simp only [Fin.val_add, Fin.val_cast]
        have hlt_k : n - (k - j.1) < k := by omega
        have hsum : n + j.1 = k + (n - (k - j.1)) := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt_k]
    rw [cyclicProd_def, hj, List.prod_append]

/-- Proposition 2.1 (`[KK, Proposition 2.1]`): for any `k`-tuple `a : Fin k → R`,
the cyclic sum `cyclicSum a` equals a sum of commutators plus `k • (a 0 * ⋯ * a (k - 1))`. -/
theorem cyclicSum_eq_sum_commutators_add_nsmul {R : Type*} [Ring R] {k : ℕ} (a : Fin k → R) :
    ∃ c ∈ commutatorSubgroup R, cyclicSum a = c + k • ((List.finRange k).map a).prod := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, (commutatorSubgroup R).zero_mem, by simp⟩
  · have : NeZero k := ⟨hk.ne'⟩
    let p0 : R := ((List.finRange k).map a).prod
    have hp0 : ∀ j : Fin k, cyclicProd a j - p0 ∈ commutatorSubgroup R := by
      intro j
      rcases cyclicProd_eq_comm_mul a j with ⟨x, y, h0, hj⟩
      have hp0_eq : p0 = cyclicProd a 0 := by simp [p0, cyclicProd_def]
      rw [hj, hp0_eq, h0]
      exact commutator_mem_commutatorSubgroup y x
    refine ⟨∑ j : Fin k, (cyclicProd a j - p0),
      (commutatorSubgroup R).sum_mem fun j _ ↦ hp0 j, ?_⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← cyclicSum_def, sub_add_cancel]

/-- Proposition 2.1 (`[KK, Proposition 2.1]`): `cyclicSum a` is a sum of
commutators modulo `kR`. -/
theorem prop_p1 {R : Type*} [Ring R] {k : ℕ} (a : Fin k → R) :
    ∃ c ∈ commutatorSubgroup R, ∃ r : R, cyclicSum a = c + k • r := by
  rcases cyclicSum_eq_sum_commutators_add_nsmul a with ⟨c, hc, h⟩
  exact ⟨c, hc, ((List.finRange k).map a).prod, h⟩

end CyclicCommutators

section MatrixWalksAndOrbits

/-- Product of matrix entries along an `(r + 1)`-step walk from `i` to `j` with interior
vertices `w : Fin r → Fin n`. -/
def walkPathProd {R : Type*} [Semiring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) {r : ℕ} (w : Fin r → Fin n) : R :=
  ((List.finRange (r + 1)).map fun k ↦
    A ((@Fin.cons (r + 1) (fun _ ↦ Fin n) i (Fin.snoc w j)) k.castSucc)
      ((@Fin.cons (r + 1) (fun _ ↦ Fin n) i (Fin.snoc w j)) k.succ)).prod

theorem walkPathProd_def {R : Type*} [Semiring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) {r : ℕ} (w : Fin r → Fin n) :
    walkPathProd A i j w =
      ((List.finRange (r + 1)).map fun k ↦
        A ((@Fin.cons (r + 1) (fun _ ↦ Fin n) i (Fin.snoc w j)) k.castSucc)
          ((@Fin.cons (r + 1) (fun _ ↦ Fin n) i (Fin.snoc w j)) k.succ)).prod := by
  unfold walkPathProd
  rfl

@[simp]
theorem walkPathProd_zero {R : Type*} [Semiring R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) (w : Fin 0 → Fin n) : walkPathProd A i j w = A i j := by
  rw [walkPathProd_def, List.finRange_succ, List.finRange_zero]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Fin.castSucc_zero, Fin.cons_zero]
  rw [Fin.cons_succ, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]

private theorem walkPathProd_snoc {R : Type*} [Semiring R] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i x j : Fin n) (w : Fin r → Fin n) :
    walkPathProd A i j (Fin.snoc w x) = walkPathProd A i x w * A x j := by
  rw [walkPathProd_def, walkPathProd_def, List.finRange_succ_last, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton, List.map_map]
  have hcons : ∀ t : Fin (r + 2),
      (@Fin.cons (r + 2) (fun _ ↦ Fin n) i (Fin.snoc (Fin.snoc w x) j)) t.castSucc =
        (@Fin.cons (r + 1) (fun _ ↦ Fin n) i (Fin.snoc w x)) t := by
    intro t
    induction t using Fin.cases with
    | zero => simp
    | succ s => simp [Fin.snoc_castSucc]
  congr 1
  · congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [hcons k.castSucc, Fin.succ_castSucc, hcons k.succ]
  · have h1 : (@Fin.cons (r + 2) (fun _ ↦ Fin n) i (Fin.snoc (Fin.snoc w x) j))
        (Fin.last (r + 1)).castSucc = x := by
      rw [← Fin.succ_last r, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc,
        Fin.snoc_last]
    have h2 : (@Fin.cons (r + 2) (fun _ ↦ Fin n) i (Fin.snoc (Fin.snoc w x) j))
        (Fin.last (r + 1)).succ = j := by
      rw [Fin.cons_succ, Fin.snoc_last]
    rw [h1, h2]

private def snocPiEquiv {n r : ℕ} : (Fin r → Fin n) × Fin n ≃ (Fin (r + 1) → Fin n) where
  toFun p := Fin.snoc p.1 p.2
  invFun w := (Fin.init w, w (Fin.last r))
  left_inv p := by
    ext k
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv w := Fin.snoc_init_self w

private theorem pow_succ_apply_eq_sum_walks {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (r : ℕ) (i j : Fin n) :
    (A ^ (r + 1)) i j = ∑ w : Fin r → Fin n, walkPathProd A i j w := by
  induction r generalizing j with
  | zero =>
      rw [zero_add, pow_one]
      have huniq : Unique (Fin 0 → Fin n) :=
        ⟨⟨Fin.elim0⟩, fun _ ↦ funext fun k ↦ Fin.elim0 k⟩
      rw [Fintype.sum_unique]
      exact (walkPathProd_zero A i j Fin.elim0).symm
  | succ r ihr =>
      rw [pow_succ, Matrix.mul_apply]
      have hsum :
          (∑ x : Fin n, (A ^ (r + 1)) i x * A x j) =
            ∑ x : Fin n, ∑ w : Fin r → Fin n, walkPathProd A i j (Fin.snoc w x) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [ihr x, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ (walkPathProd_snoc A i x j w).symm
      rw [hsum, Finset.sum_comm, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv snocPiEquiv _ _ fun _ ↦ rfl

/-- Theorem `\label{strthm}` (entrywise form): for `m ≥ 1`, entry `(i, j)` of `A ^ m` is the
sum over all intermediate vertex tuples `w : Fin (m - 1) → Fin n` of the corresponding `m`-step
walk product. -/
theorem pow_apply_eq_sum_walks {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (hm : 1 ≤ m) (i j : Fin n) :
    (A ^ m) i j = ∑ w : Fin (m - 1) → Fin n, walkPathProd A i j w := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  exact pow_succ_apply_eq_sum_walks A r i j

/-- Product of matrix entries along a closed `m`-step walk `w : Fin m → Fin n`:
`A (w 0) (w 1) * A (w 1) (w 2) * ⋯ * A (w (m - 1)) (w 0)`. -/
def walkProd {R : Type*} [Semiring R] {n m : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (w : Fin m → Fin n) : R :=
  ((List.finRange m).map fun i ↦
    let next : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩
    A (w i) (w next)).prod

theorem walkProd_def {R : Type*} [Semiring R] {n m : ℕ} [NeZero m]
    (A : Matrix (Fin n) (Fin n) R) (w : Fin m → Fin n) :
    walkProd A w = ((List.finRange m).map fun i ↦ A (w i) (w (i + 1))).prod := by
  unfold walkProd
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  have hnext : (⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ : Fin m) = i + 1 := by
    ext
    simp [Fin.val_add]
  rw [hnext]

@[simp]
theorem walkProd_const {R : Type*} [Semiring R] {n m : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (j : Fin n) : walkProd A (fun _ : Fin m ↦ j) = A j j ^ m := by
  simp [walkProd]

theorem walkProd_shift {R : Type*} [Semiring R] {n m : ℕ} [NeZero m]
    (A : Matrix (Fin n) (Fin n) R) (w : Fin m → Fin n) (s : Fin m) :
    walkProd A (fun i ↦ w (i + s)) = cyclicProd (fun i ↦ A (w i) (w (i + 1))) s := by
  rw [walkProd_def, cyclicProd_def]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [add_right_comm i s 1]

private def consPiEquiv {n r : ℕ} : Fin n × (Fin r → Fin n) ≃ (Fin (r + 1) → Fin n) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv p := by
    ext k
    · rfl
    · simp
  right_inv w := Fin.cons_self_tail w

private theorem walkPathProd_diag_eq_walkProd_cons {R : Type*} [Semiring R] {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) (w : Fin r → Fin n) :
    walkPathProd A i i w = walkProd A (@Fin.cons r (fun _ ↦ Fin n) i w) := by
  rw [walkPathProd_def, walkProd_def]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  have hk1 :
      (@Fin.cons (r + 1) (fun _ ↦ Fin n) i (Fin.snoc w i)) k.castSucc =
        (@Fin.cons r (fun _ ↦ Fin n) i w) k := by
    induction k using Fin.cases with
    | zero => simp
    | succ s => simp [Fin.snoc_castSucc]
  have hk2 :
      (@Fin.cons (r + 1) (fun _ ↦ Fin n) i (Fin.snoc w i)) k.succ =
        (@Fin.cons r (fun _ ↦ Fin n) i w) (k + 1) := by
    rw [Fin.cons_succ]
    by_cases hkl : k.1 < r
    · have hkcast : k = Fin.castSucc ⟨k.1, hkl⟩ := Fin.ext rfl
      have hksucc : k + 1 = Fin.succ ⟨k.1, hkl⟩ := by
        ext
        simp only [Fin.val_add, Fin.coe_ofNat_eq_mod, Fin.val_succ]
        rw [Nat.mod_eq_of_lt (show 1 < r + 1 by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hksucc, Fin.cons_succ]
      conv_lhs => rw [hkcast, Fin.snoc_castSucc]
    · have hkeq : k = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hkeq
      have hlast1 : Fin.last r + 1 = (0 : Fin (r + 1)) := by
        ext
        simp only [Fin.val_add, Fin.val_last, Fin.coe_ofNat_eq_mod]
        rw [Nat.add_mod_mod, Nat.mod_self, Nat.zero_mod]
      rw [Fin.snoc_last, hlast1, Fin.cons_zero]
  rw [hk1, hk2]

/-- Theorem `\label{strthm}` (trace form): for `m ≥ 1`, `(A ^ m).trace` equals the sum of
`walkProd A w` over all closed `m`-step walks `w : Fin m → Fin n`. -/
theorem trace_pow_eq_sum_fin_walks {R : Type*} [Semiring R] {n m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin n) (Fin n) R) :
    (A ^ m).trace = ∑ w : Fin m → Fin n, walkProd A w := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have h1 :
      (∑ i : Fin n, (A ^ (r + 1)) i i) =
        ∑ i : Fin n, ∑ w : Fin r → Fin n, walkProd A (@Fin.cons r (fun _ ↦ Fin n) i w) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ_apply_eq_sum_walks]
    refine Finset.sum_congr rfl fun w _ ↦ walkPathProd_diag_eq_walkProd_cons A i w
  rw [h1, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv consPiEquiv _ _ fun _ ↦ rfl

private theorem domAddAct_vadd_eq_shift {α : Type*} {r : ℕ}
    (s : Fin r) (w : Fin r → α) :
    (DomAddAct.mk s +ᵥ w) = fun i ↦ w (i + s) := by
  have : NeZero r := ⟨Nat.ne_of_gt s.pos⟩
  funext i
  simp [DomAddAct.vadd_apply, vadd_eq_add, add_comm]

private theorem mem_orbitRel_domAddAct_iff {α : Type*} {r : ℕ} [NeZero r]
    (w w' : Fin r → α) :
    (AddAction.orbitRel (Fin r)ᵈᵃᵃ (Fin r → α)).r w' w ↔
      ∃ s : Fin r, w' = fun i ↦ w (i + s) := by
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨DomAddAct.mk.symm g, ?_⟩
    have hg : DomAddAct.mk (DomAddAct.mk.symm g) = g := DomAddAct.mk.apply_symm_apply g
    conv_lhs => rw [← hg, domAddAct_vadd_eq_shift]
  · rintro ⟨s, rfl⟩
    exact ⟨DomAddAct.mk s, domAddAct_vadd_eq_shift s w⟩

private theorem natCard_domAddAct_fin (r : ℕ) :
    Nat.card (Fin r)ᵈᵃᵃ = r := by
  rw [Nat.card_congr DomAddAct.mk.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Unlabelled Orbit Corollary (lines 165–172): for `1 ≤ r`, under the cyclic-shift action of
`(Fin r)ᵈᵃᵃ` on `Fin r → α`, the product of the orbit cardinality and stabilizer cardinality
equals `r`, and the orbit cardinality divides `r`. -/
theorem cor_orbit_card_dvd {α : Type*} {r : ℕ} (hr : 1 ≤ r) (w : Fin r → α) :
    have : NeZero r := ⟨by omega⟩
    Nat.card (AddAction.orbit (Fin r)ᵈᵃᵃ w) *
        Nat.card (AddAction.stabilizer (Fin r)ᵈᵃᵃ w) = r ∧
      Nat.card (AddAction.orbit (Fin r)ᵈᵃᵃ w) ∣ r := by
  have : NeZero r := ⟨by omega⟩
  have hmul :
      Nat.card (AddAction.orbit (Fin r)ᵈᵃᵃ w) *
        Nat.card (AddAction.stabilizer (Fin r)ᵈᵃᵃ w) = r := by
    rw [← Nat.card_prod,
      Nat.card_congr (AddAction.orbitProdStabilizerEquivAddGroup (Fin r)ᵈᵃᵃ w),
      natCard_domAddAct_fin]
  exact ⟨hmul, ⟨Nat.card (AddAction.stabilizer (Fin r)ᵈᵃᵃ w), hmul.symm⟩⟩

/-- `Fintype.card` version of `cor_orbit_card_dvd` for any `Fintype` instances on the orbit
and stabilizer. -/
theorem cor_orbit_card_dvd_fintype {α : Type*} {r : ℕ} (hr : 1 ≤ r) (w : Fin r → α)
    [NeZero r] [Fintype (AddAction.orbit (Fin r)ᵈᵃᵃ w)]
    [Fintype (AddAction.stabilizer (Fin r)ᵈᵃᵃ w)] :
    Fintype.card (AddAction.orbit (Fin r)ᵈᵃᵃ w) *
        Fintype.card (AddAction.stabilizer (Fin r)ᵈᵃᵃ w) = r ∧
      Fintype.card (AddAction.orbit (Fin r)ᵈᵃᵃ w) ∣ r := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact cor_orbit_card_dvd hr w

private theorem orbit_card_eq_one_iff_const {α : Type*} {r : ℕ} [NeZero r]
    (w : Fin r → α) :
    Nat.card (AddAction.orbit (Fin r)ᵈᵃᵃ w) = 1 ↔ ∀ i j : Fin r, w i = w j := by
  have : Finite (AddAction.orbit (Fin r)ᵈᵃᵃ w) := by
    refine Finite.of_surjective
      (fun s : Fin r ↦ ⟨DomAddAct.mk s +ᵥ w, ⟨DomAddAct.mk s, rfl⟩⟩) ?_
    rintro ⟨_, ⟨g, rfl⟩⟩
    exact ⟨DomAddAct.mk.symm g, by simp⟩
  have : Nonempty (AddAction.orbit (Fin r)ᵈᵃᵃ w) := ⟨⟨w, AddAction.mem_orbit_self w⟩⟩
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨_, _⟩ i j
    have hi : (⟨DomAddAct.mk i +ᵥ w, ⟨DomAddAct.mk i, rfl⟩⟩ :
        AddAction.orbit (Fin r)ᵈᵃᵃ w) = ⟨w, AddAction.mem_orbit_self w⟩ :=
      Subsingleton.elim _ _
    have hj : (⟨DomAddAct.mk j +ᵥ w, ⟨DomAddAct.mk j, rfl⟩⟩ :
        AddAction.orbit (Fin r)ᵈᵃᵃ w) = ⟨w, AddAction.mem_orbit_self w⟩ :=
      Subsingleton.elim _ _
    have hwi : w i = w 0 := by
      have h0 := congrFun (Subtype.ext_iff.mp hi) 0
      simpa [domAddAct_vadd_eq_shift] using h0
    have hwj : w j = w 0 := by
      have h0 := congrFun (Subtype.ext_iff.mp hj) 0
      simpa [domAddAct_vadd_eq_shift] using h0
    exact hwi.trans hwj.symm
  · intro hconst
    refine ⟨⟨fun a b ↦ ?_⟩, ⟨⟨w, AddAction.mem_orbit_self w⟩⟩⟩
    rcases a with ⟨x, ⟨g₁, rfl⟩⟩
    rcases b with ⟨y, ⟨g₂, rfl⟩⟩
    refine Subtype.ext (funext fun k ↦ ?_)
    change (g₁ +ᵥ w) k = (g₂ +ᵥ w) k
    have hg1 : DomAddAct.mk (DomAddAct.mk.symm g₁) = g₁ := DomAddAct.mk.apply_symm_apply g₁
    have hg2 : DomAddAct.mk (DomAddAct.mk.symm g₂) = g₂ := DomAddAct.mk.apply_symm_apply g₂
    rw [← hg1, ← hg2, domAddAct_vadd_eq_shift, domAddAct_vadd_eq_shift]
    exact hconst _ _

/-- Unlabelled Orbit Corollary (lines 165–172): for a prime `p`, the cyclic-shift orbit of
`w : Fin p → α` has size `1` (iff `w` is constant) or `p` (iff `w` has two distinct entries,
in which case the cyclic shifts `s ↦ (i ↦ w (i + s))` are pairwise distinct). -/
theorem cor_prime_orbit_size {α : Type*} {p : ℕ} (hp : Nat.Prime p) (w : Fin p → α) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (Nat.card (AddAction.orbit (Fin p)ᵈᵃᵃ w) = 1 ∨
        Nat.card (AddAction.orbit (Fin p)ᵈᵃᵃ w) = p) ∧
      (Nat.card (AddAction.orbit (Fin p)ᵈᵃᵃ w) = 1 ↔ ∀ i j : Fin p, w i = w j) ∧
      (Nat.card (AddAction.orbit (Fin p)ᵈᵃᵃ w) = p ↔ ∃ i j : Fin p, w i ≠ w j) ∧
      ((∃ i j : Fin p, w i ≠ w j) →
        Function.Injective (fun s : Fin p ↦ (fun i ↦ w (i + s)))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases cor_orbit_card_dvd hp.one_le w with ⟨hmul, hdvd⟩
  have h1p : Nat.card (AddAction.orbit (Fin p)ᵈᵃᵃ w) = 1 ∨
      Nat.card (AddAction.orbit (Fin p)ᵈᵃᵃ w) = p :=
    (Nat.dvd_prime hp).mp hdvd
  have h1 : Nat.card (AddAction.orbit (Fin p)ᵈᵃᵃ w) = 1 ↔ ∀ i j : Fin p, w i = w j :=
    orbit_card_eq_one_iff_const w
  have hp_ne : p ≠ 1 := hp.ne_one
  have hp_iff : Nat.card (AddAction.orbit (Fin p)ᵈᵃᵃ w) = p ↔ ∃ i j : Fin p, w i ≠ w j := by
    constructor
    · intro hcard
      by_contra hconst
      push Not at hconst
      rw [h1.mpr hconst] at hcard
      exact hp_ne hcard.symm
    · rintro ⟨i, j, hij⟩
      rcases h1p with hcard1 | hcardp
      · exact (hij (h1.mp hcard1 i j)).elim
      · exact hcardp
  refine ⟨h1p, h1, hp_iff, ?_⟩
  rintro ⟨i, j, hij⟩ s₁ s₂ hs
  have hcardp : Nat.card (AddAction.orbit (Fin p)ᵈᵃᵃ w) = p := hp_iff.mpr ⟨i, j, hij⟩
  rw [hcardp] at hmul
  have hstab1 : Nat.card (AddAction.stabilizer (Fin p)ᵈᵃᵃ w) = 1 :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hmul)
  have hmem : DomAddAct.mk (s₁ - s₂) ∈ AddAction.stabilizer (Fin p)ᵈᵃᵃ w := by
    rw [AddAction.mem_stabilizer_iff, domAddAct_vadd_eq_shift]
    funext k
    have hcon := congrFun hs (k - s₂)
    dsimp only at hcon
    have heq : k - s₂ + s₁ = k + (s₁ - s₂) := by abel
    rw [sub_add_cancel] at hcon
    rw [← heq]
    exact hcon
  have hsub : Subsingleton (AddAction.stabilizer (Fin p)ᵈᵃᵃ w) :=
    (Nat.card_eq_one_iff_unique.mp hstab1).1
  have heq0 :
      (⟨DomAddAct.mk (s₁ - s₂), hmem⟩ : AddAction.stabilizer (Fin p)ᵈᵃᵃ w) =
        ⟨0, (AddAction.stabilizer (Fin p)ᵈᵃᵃ w).zero_mem⟩ :=
    Subsingleton.elim _ _
  have hmk0 : DomAddAct.mk (s₁ - s₂) = 0 := congrArg Subtype.val heq0
  have hs0 : s₁ - s₂ = 0 := DomAddAct.mk.injective (hmk0.trans DomAddAct.mk_zero.symm)
  exact sub_eq_zero.mp hs0

/-- Corollary `\label{orbcor}`: every cyclic shift `w'` of a closed walk `w` has `walkProd A w'`
equal to `cyclicProd ... s`; summing over all `p` shifts gives `cyclicSum`; and when `p` is
prime and `w` is non-constant, summing `walkProd A` over the entire cyclic-shift orbit of `w`
equals `cyclicSum (fun i ↦ A (w i) (w (i + 1)))`. -/
theorem cor_orbcor {R : Type*} [Semiring R] {n p : ℕ} (hp : Nat.Prime p)
    (A : Matrix (Fin n) (Fin n) R) (w : Fin p → Fin n) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (∀ (w' : Fin p → Fin n) (s : Fin p), w' = (fun i ↦ w (i + s)) →
        walkProd A w' = cyclicProd (fun i ↦ A (w i) (w (i + 1))) s) ∧
      (∑ s : Fin p, walkProd A (fun i ↦ w (i + s))) =
        cyclicSum (fun i ↦ A (w i) (w (i + 1))) ∧
      ((∃ i j : Fin p, w i ≠ w j) →
        ∀ S : Finset (Fin p → Fin n),
          (∀ w', w' ∈ S ↔ w' ∈ AddAction.orbit (Fin p)ᵈᵃᵃ w) →
          (∑ w' ∈ S, walkProd A w') = cyclicSum (fun i ↦ A (w i) (w (i + 1)))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro w' s rfl
    exact walkProd_shift A w s
  · rw [cyclicSum_def]
    exact Finset.sum_congr rfl fun s _ ↦ walkProd_shift A w s
  · rintro hw S hS
    have hinj := (cor_prime_orbit_size hp w).2.2.2 hw
    have hmap : S = Finset.univ.image (fun s : Fin p ↦ fun i ↦ w (i + s)) := by
      ext w'
      rw [hS, Finset.mem_image, AddAction.mem_orbit_iff]
      constructor
      · rintro ⟨g, rfl⟩
        have hg : DomAddAct.mk (DomAddAct.mk.symm g) = g := DomAddAct.mk.apply_symm_apply g
        refine ⟨DomAddAct.mk.symm g, Finset.mem_univ _, ?_⟩
        conv_rhs => rw [← hg, domAddAct_vadd_eq_shift]
      · rintro ⟨s, _, rfl⟩
        exact ⟨DomAddAct.mk s, domAddAct_vadd_eq_shift s w⟩
    rw [hmap, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), cyclicSum_def]
    exact Finset.sum_congr rfl fun s _ ↦ walkProd_shift A w s

/-- Combine a finite indexed family of cyclic sums into a sum over a duplicate-free `Finset`
by grouping tuples sharing coordinates `1, …, k - 1` and summing coordinate `0`. -/
theorem cyclicSum_fin_sum_eq_finset_sum {R : Type*} [Semiring R] {k m : ℕ}
    (hk : 1 ≤ k) (f : Fin m → Fin k → R) :
    ∃ S : Finset (Fin k → R), (∑ i, cyclicSum (f i)) = ∑ t ∈ S, cyclicSum t := by
  classical
  have : NeZero k := ⟨by omega⟩
  let tail : (Fin k → R) → (Fin (k - 1) → R) := fun t i ↦ t ⟨i.1 + 1, by omega⟩
  let combine : (Fin (k - 1) → R) → R → (Fin k → R) :=
    fun u x i ↦ if hi : i.1 = 0 then x else u ⟨i.1 - 1, by omega⟩
  have hcombine_tail : ∀ u x, tail (combine u x) = u := by
    intro u x
    funext i
    simp [tail, combine]
  have hcombine_self : ∀ t : Fin k → R, combine (tail t) (t 0) = t := by
    intro t
    funext i
    by_cases hi : i.1 = 0
    · simp only [combine, hi, ↓reduceDIte]
      exact congrArg t (Fin.ext hi.symm)
    · simp only [combine, hi, ↓reduceDIte, tail]
      exact congrArg t (Fin.ext (by dsimp; omega))
  have hcombine_update : ∀ u x, combine u x = Function.update (combine u 0) 0 x := by
    intro u x
    funext i
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      simp [combine]
    · have hi0 : i ≠ 0 := fun h ↦ hi (congrArg Fin.val h)
      simp [combine, hi0]
  have hsum_combine : ∀ (u : Fin (k - 1) → R) (s : Finset (Fin m)) (g : Fin m → R),
      (∑ i ∈ s, cyclicSum (combine u (g i))) = cyclicSum (combine u (∑ i ∈ s, g i)) := by
    intro u s g
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        rw [hcombine_update u 0, cyclicSum_update_zero]
    | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, ih,
          hcombine_update u (g a + ∑ i ∈ s, g i), cyclicSum_update_add,
          ← hcombine_update u (g a), ← hcombine_update u (∑ i ∈ s, g i)]
  let U : Finset (Fin (k - 1) → R) := Finset.univ.image (fun i ↦ tail (f i))
  let rep : (Fin (k - 1) → R) → Fin k → R :=
    fun u ↦ combine u (∑ i ∈ Finset.univ.filter (fun i ↦ tail (f i) = u), f i 0)
  have hrep_inj : Function.Injective rep := by
    intro u₁ u₂ hu
    have ht := congrArg tail hu
    simpa [rep, hcombine_tail] using ht
  refine ⟨U.image rep, ?_⟩
  rw [Finset.sum_image (fun u₁ _ u₂ _ hu ↦ hrep_inj hu)]
  have hfiber :
      (∑ i : Fin m, cyclicSum (f i)) =
        ∑ u ∈ U, ∑ i ∈ Finset.univ.filter (fun i ↦ tail (f i) = u), cyclicSum (f i) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (fun i ↦ cyclicSum (f i))
  rw [hfiber]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcong :
      (∑ i ∈ Finset.univ.filter (fun i ↦ tail (f i) = u), cyclicSum (f i)) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ tail (f i) = u),
          cyclicSum (combine u (f i 0)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have htu : tail (f i) = u := (Finset.mem_filter.mp hi).2
    rw [← htu, hcombine_self]
  rw [hcong, hsum_combine]

/-- Variant of `cyclicSum_fin_sum_eq_finset_sum` summing two `Finset`s of cyclic sums into
a single `Finset`. -/
theorem cyclicSum_add_finset_eq_finset_sum {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k)
    (S₁ S₂ : Finset (Fin k → R)) :
    ∃ S : Finset (Fin k → R),
      (∑ t ∈ S₁, cyclicSum t) + (∑ t ∈ S₂, cyclicSum t) = ∑ t ∈ S, cyclicSum t := by
  let e₁ := S₁.equivFin
  let e₂ := S₂.equivFin
  let f : Fin (S₁.card + S₂.card) → Fin k → R :=
    Fin.append (fun i ↦ (e₁.symm i).1) (fun j ↦ (e₂.symm j).1)
  rcases cyclicSum_fin_sum_eq_finset_sum hk f with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  rw [← hS, Fin.sum_univ_add]
  congr 1
  · have h1 : (∑ x : Fin S₁.card, cyclicSum (f (Fin.castAdd S₂.card x))) =
        ∑ x : S₁, cyclicSum x.1 := by
      refine (Fintype.sum_equiv e₁ _ _ fun x ↦ ?_).symm
      simp [f, Fin.append_left]
    rw [h1, Finset.sum_coe_sort S₁]
  · have h2 : (∑ x : Fin S₂.card, cyclicSum (f (Fin.natAdd S₁.card x))) =
        ∑ x : S₂, cyclicSum x.1 := by
      refine (Fintype.sum_equiv e₂ _ _ fun x ↦ ?_).symm
      simp [f, Fin.append_right]
    rw [h2, Finset.sum_coe_sort S₂]

private theorem sum_fin_fun_split_orbits {α R : Type*} [Fintype α] [Semiring R]
    {p : ℕ} (hp : Nat.Prime p) (val : (Fin p → α) → Fin p → R)
    (hval : ∀ f (s : Fin p) i, val (fun j ↦ f (j + s)) i = val f (i + s)) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ∃ Q : Finset (Quotient (AddAction.orbitRel (Fin p)ᵈᵃᵃ (Fin p → α))),
      Q.card * p = (Fintype.card α) ^ p - Fintype.card α ∧
      (∀ q ∈ Q, ∃ i j : Fin p, q.out i ≠ q.out j) ∧
      (∑ f : Fin p → α, ((List.finRange p).map (val f)).prod) =
        (∑ a : α, ((List.finRange p).map fun _ ↦ val (fun _ ↦ a) 0).prod) +
          ∑ q ∈ Q, cyclicSum (val q.out) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let S := AddAction.orbitRel (Fin p)ᵈᵃᵃ (Fin p → α)
  let mkQ : (Fin p → α) → Quotient S := Quotient.mk S
  let nonconst : Finset (Fin p → α) := Finset.univ.filter (fun f ↦ ∃ i j : Fin p, f i ≠ f j)
  let Q : Finset (Quotient S) := nonconst.image mkQ
  have hQ_nc : ∀ q ∈ Q, ∃ i j : Fin p, q.out i ≠ q.out j := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨f, hf, rfl⟩
    rcases (Finset.mem_filter.mp hf).2 with ⟨i, j, hij⟩
    rcases (mem_orbitRel_domAddAct_iff f (mkQ f).out).mp
        (Quotient.exact (Quotient.out_eq (mkQ f))) with ⟨s, hs⟩
    refine ⟨i - s, j - s, fun heq ↦ hij ?_⟩
    have hi := congrFun hs (i - s)
    have hj := congrFun hs (j - s)
    rw [sub_add_cancel] at hi hj
    exact hi.symm.trans (heq.trans hj)
  have hfib :
      ∀ q ∈ Q, (nonconst.filter (fun f ↦ mkQ f = q)).card = p ∧
        (∑ f ∈ nonconst.filter (fun f ↦ mkQ f = q),
          ((List.finRange p).map (val f)).prod) = cyclicSum (val q.out) := by
    intro q hq
    have hnc := hQ_nc q hq
    have hinj := (cor_prime_orbit_size hp q.out).2.2.2 hnc
    have hfilt : nonconst.filter (fun f ↦ mkQ f = q) =
        Finset.univ.image (fun s : Fin p ↦ fun i ↦ q.out (i + s)) := by
      ext f
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨_, hf⟩
        rcases (mem_orbitRel_domAddAct_iff q.out f).mp
            (Quotient.exact (hf.trans (Quotient.out_eq q).symm)) with ⟨s, rfl⟩
        exact ⟨s, Finset.mem_univ s, rfl⟩
      · rintro ⟨s, _, rfl⟩
        rcases hnc with ⟨i, j, hij⟩
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨i - s, j - s, by simpa [sub_add_cancel] using hij⟩⟩, ?_⟩
        exact (Quotient.sound ((mem_orbitRel_domAddAct_iff q.out _).mpr ⟨s, rfl⟩)).trans
          (Quotient.out_eq q)
    refine ⟨?_, ?_⟩
    · rw [hfilt, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ hinj hab), cyclicSum_def]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [cyclicProd_def]
      congr 1
      exact List.map_congr_left fun i _ ↦ hval q.out s i
  have hconst_filt :
      Finset.univ.filter (fun f : Fin p → α ↦ ¬ ∃ i j : Fin p, f i ≠ f j) =
        Finset.univ.image (fun a : α ↦ fun _ : Fin p ↦ a) := by
    ext f
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hf⟩
      push Not at hf
      exact ⟨f 0, Finset.mem_univ _, funext fun i ↦ (hf i 0).symm⟩
    · rintro ⟨a, _, rfl⟩
      exact ⟨Finset.mem_univ _, fun ⟨_, _, h⟩ ↦ h rfl⟩
  have hconst_inj : Function.Injective (fun a : α ↦ fun _ : Fin p ↦ a) :=
    fun _ _ h ↦ congrFun h 0
  have hQ_card : Q.card * p = (Fintype.card α) ^ p - Fintype.card α := by
    have hcard_tot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin p → α))) (fun f ↦ ∃ i j : Fin p, f i ≠ f j)
    rw [hconst_filt, Finset.card_image_of_injective _ hconst_inj, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcard_tot
    have hnc_card : nonconst.card = Q.card * p := by
      rw [Finset.card_eq_sum_card_fiberwise (f := mkQ) (t := Q)
        (fun f hf ↦ Finset.mem_image_of_mem mkQ hf)]
      calc
        ∑ q ∈ Q, (nonconst.filter (fun f ↦ mkQ f = q)).card
          = ∑ _q ∈ Q, p := Finset.sum_congr rfl fun q hq ↦ (hfib q hq).1
        _ = Q.card * p := by rw [Finset.sum_const, smul_eq_mul]
    change nonconst.card + Fintype.card α = Fintype.card α ^ p at hcard_tot
    omega
  refine ⟨Q, hQ_card, hQ_nc, ?_⟩
  have hsum_tot := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin p → α)) (fun f ↦ ∃ i j : Fin p, f i ≠ f j)
    (fun f ↦ ((List.finRange p).map (val f)).prod)
  rw [← hsum_tot, add_comm]
  congr 1
  · rw [hconst_filt, Finset.sum_image (fun a₁ _ a₂ _ ha ↦ hconst_inj ha)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simpa [zero_add] using (hval (fun _ ↦ a) i 0).symm
  · change (∑ f ∈ nonconst, ((List.finRange p).map (val f)).prod) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := mkQ) (t := Q)
      (fun f hf ↦ Finset.mem_image_of_mem mkQ hf)]
    exact Finset.sum_congr rfl fun q hq ↦ (hfib q hq).2

/-- Theorem `\label{strthm}` (orbit-cyclic decomposition): for any prime `p` and `n × n`
matrix `A`, `(A ^ p).trace` decomposes into the sum of diagonal `p`-th powers plus a sum of
cyclic sums of non-constant closed walks in `Fin p → Fin n`. -/
theorem thm_strthm {R : Type*} [Semiring R] {n p : ℕ} (hp : Nat.Prime p)
    (A : Matrix (Fin n) (Fin n) R) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ∃ W : Finset (Fin p → Fin n),
      (∀ w ∈ W, ∃ i j : Fin p, w i ≠ w j) ∧
      (A ^ p).trace =
        (∑ i : Fin n, A i i ^ p) + ∑ w ∈ W, cyclicSum (fun i ↦ A (w i) (w (i + 1))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let val : (Fin p → Fin n) → Fin p → R := fun f i ↦ A (f i) (f (i + 1))
  have hval : ∀ f (s : Fin p) i, val (fun j ↦ f (j + s)) i = val f (i + s) := by
    intro f s i
    simp [val, add_right_comm]
  rcases sum_fin_fun_split_orbits hp val hval with ⟨Q, _, hQ_nc, hsum⟩
  refine ⟨Q.image Quotient.out, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨q, hq, rfl⟩
    exact hQ_nc q hq
  · rw [trace_pow_eq_sum_fin_walks hp.one_le A]
    have hleft : (∑ f : Fin p → Fin n, walkProd A f) =
        ∑ f : Fin p → Fin n, ((List.finRange p).map (val f)).prod :=
      Finset.sum_congr rfl fun f _ ↦ walkProd_def A f
    rw [hleft, hsum, Finset.sum_image (fun q₁ _ q₂ _ hq ↦ Quotient.out_injective hq)]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [val]

/-- Trace decomposition for prime powers `A ^ p` valid for ALL `n : ℕ` (including `n < p`)
and prime `p`: `(A ^ p).trace` is the sum of diagonal `p`-th powers plus a `Finset` sum of
cyclic sums. -/
theorem trace_pow_eq_diag_add_cyclicSums {R : Type*} [Semiring R] {n p : ℕ} (hp : Nat.Prime p)
    (A : Matrix (Fin n) (Fin n) R) :
    ∃ S : Finset (Fin p → R),
      (A ^ p).trace = (∑ i : Fin n, A i i ^ p) + ∑ t ∈ S, cyclicSum t := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases thm_strthm hp A with ⟨W, _, hW⟩
  let e := W.equivFin
  let f : Fin W.card → Fin p → R :=
    fun k i ↦ A ((e.symm k).1 i) ((e.symm k).1 (i + 1))
  rcases cyclicSum_fin_sum_eq_finset_sum hp.one_le f with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  rw [hW, ← hS]
  congr 1
  have hsum : (∑ w ∈ W, cyclicSum (fun i ↦ A (w i) (w (i + 1)))) =
      ∑ w : W, cyclicSum (fun i ↦ A (w.1 i) (w.1 (i + 1))) :=
    (Finset.sum_coe_sort W (fun w ↦ cyclicSum (fun i ↦ A (w i) (w (i + 1))))).symm
  rw [hsum]
  exact Fintype.sum_equiv e _ _ fun w ↦ by simp [f]

/-- Proposition 2.2 (`[KK, Proposition 2.2]`): `(A ^ p).trace` is the sum of
`p`-th powers of diagonal entries of `A` and cyclic sums (stated in `[KK]` for `n ≥ p ≥ 2` with
`p` prime, and valid for all `n : ℕ` and primes `p`). -/
theorem prop_p3 {R : Type*} [Semiring R] {n p : ℕ} (hp : Nat.Prime p)
    (A : Matrix (Fin n) (Fin n) R) :
    ∃ S : Finset (Fin p → R),
      (A ^ p).trace = (∑ i : Fin n, A i i ^ p) + ∑ t ∈ S, cyclicSum t :=
  trace_pow_eq_diag_add_cyclicSums hp A

end MatrixWalksAndOrbits

section TracePowerSubgroups

private theorem map_nonUnital_pow {A B : Type*} [Semiring A] [Semiring B] (f : A →ₙ+* B)
    (x : A) : ∀ k : ℕ, k ≠ 0 → f (x ^ k) = f x ^ k
  | 0, hk => (hk rfl).elim
  | 1, _ => by simp
  | k + 2, _ => by
      rw [pow_succ, map_mul, map_nonUnital_pow f x (k + 1) (Nat.succ_ne_zero k), ← pow_succ]

private theorem embedTopLeft_pow_trace {R : Type*} [Semiring R] {m n k : ℕ} (h : m ≤ n)
    (hk : k ≠ 0) (A : Matrix (Fin m) (Fin m) R) :
    ((embedTopLeft h A) ^ k).trace = (A ^ k).trace := by
  rw [← map_nonUnital_pow (embedTopLeft h) A k hk, embedTopLeft_trace]

private theorem neg_sq_mem_tracePowerSubmonoid_two {R : Type*} [Ring R] {n : ℕ} (hn : 2 ≤ n)
    (x : R) : -(x ^ 2) ∈ tracePowerSubmonoid R n 2 := by
  let A2 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![x, 1], ![-(x ^ 2), 0]]
  have htr : (A2 ^ 2).trace = -(x ^ 2) := by
    rw [pow_two, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, A2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    noncomm_ring
  rw [← htr, ← embedTopLeft_pow_trace hn (by decide : 2 ≠ 0) A2]
  exact trace_pow_mem_tracePowerSubmonoid n 2 (embedTopLeft hn A2)

private theorem neg_comm_add_mem_tracePowerSubmonoid_two {R : Type*} [Ring R] {n : ℕ}
    (hn : 2 ≤ n) (u v : R) : -(u * v + v * u) ∈ tracePowerSubmonoid R n 2 := by
  let B2 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, -u], ![v, 0]]
  have htr : (B2 ^ 2).trace = -(u * v + v * u) := by
    rw [pow_two, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, B2, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    noncomm_ring
  rw [← htr, ← embedTopLeft_pow_trace hn (by decide : 2 ≠ 0) B2]
  exact trace_pow_mem_tracePowerSubmonoid n 2 (embedTopLeft hn B2)

private theorem neg_trace_sq_eq_sum {R : Type*} [Ring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    -((M ^ 2).trace) =
      (∑ i : Fin n, -(M i i ^ 2)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          -(M p.1 p.2 * M p.2 p.1 + M p.2 p.1 * M p.1 p.2) := by
  let Slt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let Sgt : Finset (Fin n × Fin n) := Slt.image Prod.swap
  let Sdiag : Finset (Fin n × Fin n) := Finset.univ.image fun i : Fin n ↦ (i, i)
  have hdisj2 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
    exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq).2
  have hdisj1 : Disjoint Sdiag (Slt ∪ Sgt) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
    rcases Finset.mem_union.mp hp2 with h | h
    · exact lt_irrefl i (Finset.mem_filter.mp h).2
    · rcases Finset.mem_image.mp h with ⟨q, hq, hswap⟩
      have hq' := (Finset.mem_filter.mp hq).2
      have hfst : q.2 = i := congrArg Prod.fst hswap
      have hsnd : q.1 = i := congrArg Prod.snd hswap
      exact lt_irrefl i (by simp [hfst, hsnd] at hq')
  have huniv : Sdiag ∪ (Slt ∪ Sgt) = Finset.univ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, Prod.ext_iff, Sdiag, Slt, Sgt, iff_true]
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inr (Or.inl hab)
    · exact Or.inl ⟨a, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨(b, a), hba, rfl, rfl⟩)
  have htr : (M ^ 2).trace = ∑ p : Fin n × Fin n, M p.1 p.2 * M p.2 p.1 := by
    rw [pow_two, Matrix.trace, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mul_apply]
  have hsum_split :
      (∑ p : Fin n × Fin n, M p.1 p.2 * M p.2 p.1) =
        (∑ i : Fin n, M i i ^ 2) +
          ∑ p ∈ Slt, (M p.1 p.2 * M p.2 p.1 + M p.2 p.1 * M p.1 p.2) := by
    rw [← huniv, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    congr 1
    · rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.ext_iff.mp h).1)]
      exact Finset.sum_congr rfl fun i _ ↦ (pow_two (M i i)).symm
    · have hswap : (∑ p ∈ Sgt, M p.1 p.2 * M p.2 p.1) =
          ∑ p ∈ Slt, M p.2 p.1 * M p.1 p.2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ Prod.swap_injective h)]
        rfl
      rw [hswap, ← Finset.sum_add_distrib]
  rw [htr, hsum_split, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]

/-- Sharp repair of Lemma `\label{subgrouplem}` for trace negatives: `-(M ^ k).trace` lies in
`tracePowerSubmonoid R n k` whenever `Odd k` or `k = 2 ∧ 2 ≤ n`. (Note that this fails at
`k = 2, n = 1` over `ℤ`.) -/
theorem neg_trace_pow_mem_tracePowerSubmonoid {R : Type*} [Ring R] {n k : ℕ}
    (hk : Odd k ∨ (k = 2 ∧ 2 ≤ n)) (M : Matrix (Fin n) (Fin n) R) :
    -((M ^ k).trace) ∈ tracePowerSubmonoid R n k := by
  rcases hk with hk_odd | ⟨rfl, hn⟩
  · have hneg : ((-M) ^ k).trace = -((M ^ k).trace) := by
      rw [Odd.neg_pow hk_odd, Matrix.trace_neg]
    rw [← hneg]
    exact trace_pow_mem_tracePowerSubmonoid n k (-M)
  · rw [neg_trace_sq_eq_sum M]
    refine (tracePowerSubmonoid R n 2).add_mem ?_ ?_
    · exact (tracePowerSubmonoid R n 2).sum_mem fun i _ ↦
        neg_sq_mem_tracePowerSubmonoid_two hn (M i i)
    · exact (tracePowerSubmonoid R n 2).sum_mem fun p _ ↦
        neg_comm_add_mem_tracePowerSubmonoid_two hn (M p.1 p.2) (M p.2 p.1)

/-- Closure of `tracePowerSubmonoid R n k` under negation when `Odd k` or `k = 2 ∧ 2 ≤ n`. -/
theorem neg_mem_tracePowerSubmonoid {R : Type*} [Ring R] {n k : ℕ}
    (hk : Odd k ∨ (k = 2 ∧ 2 ≤ n)) {r : R} (hr : r ∈ tracePowerSubmonoid R n k) :
    -r ∈ tracePowerSubmonoid R n k := by
  have hk0 : k ≠ 0 := by
    rcases hk with ⟨m, rfl⟩ | ⟨rfl, _⟩
    · exact Nat.succ_ne_zero _
    · decide
  rcases (mem_tracePowerSubmonoid_iff_exists_sum hk0).mp hr with ⟨m, f, _, rfl⟩
  rw [← Finset.sum_neg_distrib]
  exact (tracePowerSubmonoid R n k).sum_mem fun i _ ↦
    neg_trace_pow_mem_tracePowerSubmonoid hk (f i)

/-- The additive subgroup `T_{k, n}` of `R` (valid whenever `Odd k` or `k = 2 ∧ 2 ≤ n`). -/
def tracePowerSubgroup (R : Type*) [Ring R] (n k : ℕ)
    (hk : Odd k ∨ (k = 2 ∧ 2 ≤ n)) : AddSubgroup R where
  toAddSubmonoid := tracePowerSubmonoid R n k
  neg_mem' := neg_mem_tracePowerSubmonoid hk

@[simp]
theorem mem_tracePowerSubgroup {R : Type*} [Ring R] (n k : ℕ)
    (hk : Odd k ∨ (k = 2 ∧ 2 ≤ n)) {r : R} :
    r ∈ tracePowerSubgroup R n k hk ↔ r ∈ tracePowerSubmonoid R n k :=
  Iff.rfl

/-- Lemma `\label{subgrouplem}` (repaired under `Odd p ∨ 2 ≤ n`): `T_{p, n}` is closed under
negation (forming an additive subgroup of `R`), and `T_{p, n} ≤ T_{p, n + 1}`. -/
theorem lem_subgrouplem {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p)
    (hnp : Odd p ∨ 2 ≤ n) :
    (∀ a ∈ tracePowerSubmonoid R n p, -a ∈ tracePowerSubmonoid R n p) ∧
      tracePowerSubmonoid R n p ≤ tracePowerSubmonoid R (n + 1) p := by
  have hp_or : Odd p ∨ (p = 2 ∧ 2 ≤ n) := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rcases hnp with h2 | hn
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, hn⟩
    · exact Or.inl hodd
  exact ⟨fun _ ha ↦ neg_mem_tracePowerSubmonoid hp_or ha,
    tracePowerSubmonoid_mono (Nat.le_succ n) hp.ne_zero⟩

/-- Corollary `\label{coprimecor}` (repaired under `Odd p ∨ 2 ≤ n`): if `u, v : ℤ` are
coprime and `u • a, v • a ∈ T_{p, n}`, then `a ∈ T_{p, n}`. -/
theorem cor_coprimecor {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p)
    (hnp : Odd p ∨ 2 ≤ n) {u v : ℤ} (huv : IsCoprime u v) {a : R}
    (hu : u • a ∈ tracePowerSubmonoid R n p) (hv : v • a ∈ tracePowerSubmonoid R n p) :
    a ∈ tracePowerSubmonoid R n p := by
  have hp_or : Odd p ∨ (p = 2 ∧ 2 ≤ n) := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · rcases hnp with h2 | hn
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, hn⟩
    · exact Or.inl hodd
  let H := tracePowerSubgroup R n p hp_or
  rcases huv with ⟨x, y, hxy⟩
  have hsum : x • (u • a) + y • (v • a) ∈ H := H.add_mem (H.zsmul_mem hu x) (H.zsmul_mem hv y)
  have ha : x • (u • a) + y • (v • a) = a := by
    rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, hxy, one_zsmul]
  rwa [← ha]

/-- Natural-number coprimality form of `cor_coprimecor`. -/
theorem cor_coprimecor_nat {R : Type*} [Ring R] {n p : ℕ} (hp : Nat.Prime p)
    (hnp : Odd p ∨ 2 ≤ n) {u v : ℕ} (huv : Nat.Coprime u v) {a : R}
    (hu : u • a ∈ tracePowerSubmonoid R n p) (hv : v • a ∈ tracePowerSubmonoid R n p) :
    a ∈ tracePowerSubmonoid R n p := by
  apply cor_coprimecor hp hnp (Nat.isCoprime_iff_coprime.mpr huv) (u := (u : ℤ)) (v := (v : ℤ))
  · simpa [natCast_zsmul] using hu
  · simpa [natCast_zsmul] using hv

end TracePowerSubgroups

section DownstreamHelpers

/-- Duplicate-free combination of cyclic sums of `S_{5, 2}` tuples preserving membership in
`S52 R`: rotates each tuple so that its repeated pair sits at `(0, 4)` or `(0, 2)`, then
groups by `(t 0, t 2, t 3, t 4)` and sums coordinate `1`. -/
theorem cyclicSum_s52_sum_eq_finset_sum {R : Type*} [Semiring R] {m : ℕ}
    (f : Fin m → Fin 5 → R) (hf : ∀ i, f i ∈ S52 R) :
    ∃ S : Finset (Fin 5 → R),
      (∀ t ∈ S, t ∈ S52 R) ∧ (∑ i, cyclicSum (f i)) = ∑ t ∈ S, cyclicSum t := by
  classical
  have hg_exists : ∀ i : Fin m,
      ∃ t : Fin 5 → R, cyclicSum t = cyclicSum (f i) ∧ (t 0 = t 4 ∨ t 0 = t 2) := by
    intro i
    have hnot : ¬ Function.Injective (f i) := (mem_S52_iff).mp (hf i)
    simp only [Function.Injective, not_forall] at hnot
    rcases hnot with ⟨a, b, hab_eq, hab_ne⟩
    have hrot : ∃ s : Fin 5,
        (fun k ↦ f i (k + s)) 0 = (fun k ↦ f i (k + s)) 4 ∨
          (fun k ↦ f i (k + s)) 0 = (fun k ↦ f i (k + s)) 2 := by
      obtain ⟨d, hd⟩ : ∃ d : Fin 5, b - a = d := ⟨b - a, rfl⟩
      have hd0 : d ≠ 0 := by rw [← hd]; exact sub_ne_zero.mpr (Ne.symm hab_ne)
      have hda : a + d = b := by rw [← hd, add_sub_cancel]
      fin_cases d
      · exact (hd0 rfl).elim
      · refine ⟨b, Or.inl ?_⟩
        have hb4 : 4 + b = a := by
          have : a + 1 = b := hda
          rw [← this, add_comm a 1, ← add_assoc, show (4 : Fin 5) + 1 = 0 from rfl, zero_add]
        simp [hb4, hab_eq]
      · refine ⟨a, Or.inr ?_⟩
        have ha2 : 2 + a = b := by rw [add_comm]; exact hda
        simp [ha2, hab_eq]
      · refine ⟨b, Or.inr ?_⟩
        have hb2 : 2 + b = a := by
          have : a + 3 = b := hda
          rw [← this, add_comm a 3, ← add_assoc, show (2 : Fin 5) + 3 = 0 from rfl, zero_add]
        simp [hb2, hab_eq]
      · refine ⟨a, Or.inl ?_⟩
        have ha4 : 4 + a = b := by rw [add_comm]; exact hda
        simp [ha4, hab_eq]
    rcases hrot with ⟨s, hs⟩
    exact ⟨fun k ↦ f i (k + s), cyclicSum_shift (f i) s, hs⟩
  let g : Fin m → Fin 5 → R := fun i ↦ Classical.choose (hg_exists i)
  have hg_sum : ∀ i, cyclicSum (g i) = cyclicSum (f i) :=
    fun i ↦ (Classical.choose_spec (hg_exists i)).1
  have hg_rep : ∀ i, g i 0 = g i 4 ∨ g i 0 = g i 2 :=
    fun i ↦ (Classical.choose_spec (hg_exists i)).2
  let proj : (Fin 5 → R) → (Fin 4 → R) := fun t ↦ ![t 0, t 2, t 3, t 4]
  let merge : (Fin 4 → R) → R → (Fin 5 → R) := fun u x ↦ ![u 0, x, u 1, u 2, u 3]
  have hmerge_proj : ∀ u x, proj (merge u x) = u := fun u x ↦ by
    ext k; fin_cases k <;> rfl
  have hmerge_self : ∀ t : Fin 5 → R, merge (proj t) (t 1) = t := fun t ↦ by
    ext k; fin_cases k <;> rfl
  have hmerge_update : ∀ u x, merge u x = Function.update (merge u 0) 1 x := fun u x ↦ by
    ext k; fin_cases k <;> rfl
  have hsum_merge : ∀ (u : Fin 4 → R) (s : Finset (Fin m)) (c : Fin m → R),
      (∑ i ∈ s, cyclicSum (merge u (c i))) = cyclicSum (merge u (∑ i ∈ s, c i)) := by
    intro u s c
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        rw [hmerge_update u 0, cyclicSum_update_zero]
    | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, ih,
          hmerge_update u (c a + ∑ i ∈ s, c i), cyclicSum_update_add,
          ← hmerge_update u (c a), ← hmerge_update u (∑ i ∈ s, c i)]
  let U : Finset (Fin 4 → R) := Finset.univ.image (fun i ↦ proj (g i))
  let rep : (Fin 4 → R) → Fin 5 → R :=
    fun u ↦ merge u (∑ i ∈ Finset.univ.filter (fun i ↦ proj (g i) = u), g i 1)
  have hrep_inj : Function.Injective rep := by
    intro u₁ u₂ hu
    have ht := congrArg proj hu
    simpa [rep, hmerge_proj] using ht
  refine ⟨U.image rep, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rw [mem_S52_iff]
    intro hinj
    rcases hg_rep i with h04 | h02
    · have : (0 : Fin 5) = 4 := hinj h04
      contradiction
    · have : (0 : Fin 5) = 2 := hinj h02
      contradiction
  · rw [Finset.sum_image (fun u₁ _ u₂ _ hu ↦ hrep_inj hu)]
    have hg_tot : (∑ i : Fin m, cyclicSum (f i)) = ∑ i : Fin m, cyclicSum (g i) :=
      Finset.sum_congr rfl fun i _ ↦ (hg_sum i).symm
    have hfib :
        (∑ i : Fin m, cyclicSum (g i)) =
          ∑ u ∈ U, ∑ i ∈ Finset.univ.filter (fun i ↦ proj (g i) = u), cyclicSum (g i) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to
        (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (fun i ↦ cyclicSum (g i))
    rw [hg_tot, hfib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcong :
        (∑ i ∈ Finset.univ.filter (fun i ↦ proj (g i) = u), cyclicSum (g i)) =
          ∑ i ∈ Finset.univ.filter (fun i ↦ proj (g i) = u),
            cyclicSum (merge u (g i 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hpu : proj (g i) = u := (Finset.mem_filter.mp hi).2
      rw [← hpu, hmerge_self]
    rw [hcong, hsum_merge]

private theorem pow_add_eq_sum_bool {R : Type*} [Semiring R] (a b : R) :
    ∀ m : ℕ,
      (a + b) ^ m =
        ∑ f : Fin m → Bool, ((List.finRange m).map fun i ↦ if f i then a else b).prod
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ', pow_add_eq_sum_bool a b m, add_mul, Finset.mul_sum]
      have hsplit :
          (∑ g : Fin (m + 1) → Bool,
              ((List.finRange (m + 1)).map fun i ↦ if g i then a else b).prod) =
            ∑ p : Bool × (Fin m → Bool),
              (if p.1 then a else b) *
                ((List.finRange m).map fun i ↦ if p.2 i then a else b).prod := by
        let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
          { toFun := fun p ↦ Fin.cons p.1 p.2
            invFun := fun g ↦ (g 0, Fin.tail g)
            left_inv := fun p ↦ Prod.ext rfl (by ext k; simp)
            right_inv := fun g ↦ Fin.cons_self_tail g }
        rw [← Fintype.sum_equiv e _ _ fun p ↦ ?_]
        simp [e, List.finRange_succ, Function.comp_def]
      rw [hsplit, Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Finset.mul_sum]

private theorem cyclicSum_bool_nonconst_orbits {R : Type*} [Semiring R] {p : ℕ}
    (hp : Nat.Prime p) (a b : R) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ∃ Q : Finset (Quotient (AddAction.orbitRel (Fin p)ᵈᵃᵃ (Fin p → Bool))),
      Q.card * p = 2 ^ p - 2 ∧
      ∃ rep : Quotient (AddAction.orbitRel (Fin p)ᵈᵃᵃ (Fin p → Bool)) → (Fin p → Bool),
        (∀ q ∈ Q, rep q 0 = false ∧ (∃ j : Fin p, rep q j = true) ∧
          Quotient.mk (AddAction.orbitRel (Fin p)ᵈᵃᵃ (Fin p → Bool)) (rep q) = q) ∧
        (a + b) ^ p =
          a ^ p + b ^ p + ∑ q ∈ Q, cyclicSum (fun i ↦ if rep q i then a else b) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let val : (Fin p → Bool) → Fin p → R := fun f i ↦ if f i then a else b
  have hval : ∀ f (s : Fin p) i, val (fun j ↦ f (j + s)) i = val f (i + s) := fun _ _ _ ↦ rfl
  rcases sum_fin_fun_split_orbits hp val hval with ⟨Q, hQ_card, hQ_nc, hsum⟩
  rw [Fintype.card_bool] at hQ_card
  have hrep : ∀ q ∈ Q, ∃ r : Fin p → Bool,
      r 0 = false ∧ (∃ j : Fin p, r j = true) ∧
        Quotient.mk (AddAction.orbitRel (Fin p)ᵈᵃᵃ (Fin p → Bool)) r = q := by
    intro q hq
    rcases hQ_nc q hq with ⟨i, j, hij⟩
    have hfalse : ∃ i₀ : Fin p, q.out i₀ = false := by
      rcases Bool.eq_false_or_eq_true (q.out i) with hi | hi
      · rcases Bool.eq_false_or_eq_true (q.out j) with hj | hj
        · exact (hij (hi.trans hj.symm)).elim
        · exact ⟨j, hj⟩
      · exact ⟨i, hi⟩
    rcases hfalse with ⟨i₀, hi₀⟩
    let r : Fin p → Bool := fun k ↦ q.out (k + i₀)
    have htrue : ∃ k : Fin p, r k = true := by
      rcases Bool.eq_false_or_eq_true (q.out i) with hi | hi
      · exact ⟨i - i₀, by simp [r, hi]⟩
      · refine ⟨j - i₀, ?_⟩
        simp only [r, sub_add_cancel]
        rcases Bool.eq_false_or_eq_true (q.out j) with hj | hj
        · exact hj
        · exact (hij (hi.trans hj.symm)).elim
    refine ⟨r, by simp [r, hi₀], htrue, ?_⟩
    exact (Quotient.sound ((mem_orbitRel_domAddAct_iff q.out r).mpr ⟨i₀, rfl⟩)).trans
      (Quotient.out_eq q)
  let rep : Quotient (AddAction.orbitRel (Fin p)ᵈᵃᵃ (Fin p → Bool)) → (Fin p → Bool) :=
    fun q ↦ if hq : q ∈ Q then Classical.choose (hrep q hq) else fun _ ↦ false
  refine ⟨Q, hQ_card, rep, fun q hq ↦ ?_, ?_⟩
  · simpa [rep, hq] using Classical.choose_spec (hrep q hq)
  · rw [pow_add_eq_sum_bool, hsum, Fintype.sum_bool]
    simp only [val, ↓reduceIte, Bool.false_eq_true, List.map_const', List.prod_replicate,
      List.length_finRange]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hspec : Quotient.mk (AddAction.orbitRel (Fin p)ᵈᵃᵃ (Fin p → Bool)) (rep q) = q := by
      simpa [rep, hq] using (Classical.choose_spec (hrep q hq)).2.2
    rcases (mem_orbitRel_domAddAct_iff q.out (rep q)).mp
        (Quotient.exact (hspec.trans (Quotient.out_eq q).symm)) with ⟨s, hs⟩
    have hfun : (fun i ↦ if rep q i then a else b) = fun i ↦ if q.out (i + s) then a else b :=
      funext fun i ↦ by rw [congrFun hs i]
    rw [hfun]
    exact (cyclicSum_shift (fun i ↦ if q.out i then a else b) s).symm

private theorem card_odd_false_bool_fin_ge {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    (Finset.univ.filter (fun u : Fin p → Bool ↦
      Odd (Finset.univ.filter (fun i ↦ u i = false)).card ∧ u ≠ fun _ ↦ false)).card =
        2 ^ (p - 1) - 1 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let cnt : (Fin p → Bool) → ℕ := fun u ↦ (Finset.univ.filter (fun i ↦ u i = false)).card
  let flip0 : (Fin p → Bool) → (Fin p → Bool) := fun u i ↦ if i = 0 then !u 0 else u i
  have hflip0_inv : Function.Involutive flip0 := fun u ↦ by
    funext i; by_cases hi : i = 0 <;> simp [flip0, hi]
  have hflip0_cnt : ∀ u, (cnt u + cnt (flip0 u)) % 2 = 1 := by
    intro u
    have hsum :
        cnt u + cnt (flip0 u) =
          ∑ i : Fin p, ((if u i = false then 1 else 0) +
            (if flip0 u i = false then 1 else 0)) := by
      simp only [cnt, Finset.card_filter, Finset.sum_add_distrib]
    rw [hsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p))]
    have h0 : (if u 0 = false then 1 else 0) + (if flip0 u 0 = false then 1 else 0) = 1 := by
      rcases Bool.eq_false_or_eq_true (u 0) with hu0 | hu0 <;> simp [flip0, hu0]
    have hrest :
        (∑ i ∈ Finset.univ.erase (0 : Fin p),
          ((if u i = false then 1 else 0) + (if flip0 u i = false then 1 else 0))) =
          2 * ∑ i ∈ Finset.univ.erase (0 : Fin p), (if u i = false then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      rcases Bool.eq_false_or_eq_true (u i) with hui | hui <;> simp [flip0, hi0, hui]
    rw [h0, hrest]
    omega
  let oddSet := Finset.univ.filter (fun u : Fin p → Bool ↦ Odd (cnt u))
  let evenSet := Finset.univ.filter (fun u : Fin p → Bool ↦ ¬ Odd (cnt u))
  have hbij : oddSet.card = evenSet.card := by
    refine Finset.card_bij (fun u _ ↦ flip0 u) ?_ ?_ ?_
    · intro u hu
      simp only [oddSet, evenSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hm := hflip0_cnt u
      rw [Nat.odd_iff] at hu ⊢
      omega
    · intro u₁ _ u₂ _ h
      have := congrArg flip0 h
      simpa [hflip0_inv u₁, hflip0_inv u₂] using this
    · intro v hv
      refine ⟨flip0 v, ?_, hflip0_inv v⟩
      simp only [oddSet, evenSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hm := hflip0_cnt v
      rw [Nat.odd_iff] at hv ⊢
      omega
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin p → Bool))) (fun u ↦ Odd (cnt u))
  have hcard_univ : (Finset.univ : Finset (Fin p → Bool)).card = 2 ^ p := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    conv_lhs => rw [hp1, pow_succ']
  have hodd_card : oddSet.card = 2 ^ (p - 1) := by
    change oddSet.card + evenSet.card = (Finset.univ : Finset (Fin p → Bool)).card at htot
    rw [← hbij, hcard_univ, h2p] at htot
    omega
  have hfalse_mem : (fun _ : Fin p ↦ false) ∈ oddSet := by
    simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, cnt]
    simpa using hp_odd
  have hsub :
      Finset.univ.filter (fun u : Fin p → Bool ↦ Odd (cnt u) ∧ u ≠ fun _ ↦ false) =
        oddSet.erase (fun _ ↦ false) := by
    ext u; simp [oddSet, and_comm]
  rw [hsub, Finset.card_erase_of_mem hfalse_mem, hodd_card]

private theorem list_bool_neg_prod {R : Type*} [Ring R] (a : R) :
    ∀ (k : ℕ) (g : Fin k → Bool),
      ((List.finRange k).map fun i ↦ if g i then a else -a).prod =
        (-1 : ℤ) ^ (Finset.univ.filter (fun i ↦ g i = false)).card • a ^ k
  | 0, g => by simp
  | k + 1, g => by
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      change (if g 0 then a else -a) *
          ((List.finRange k).map fun i ↦ if g i.succ then a else -a).prod = _
      rw [list_bool_neg_prod a k (fun i ↦ g i.succ), Finset.card_filter,
        Finset.card_filter, Fin.sum_univ_succ]
      cases hg0 : g 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [zsmul_eq_mul, zsmul_eq_mul, neg_mul, ← mul_assoc, ← Int.cast_comm, mul_assoc,
          ← pow_succ', Nat.add_comm 1, pow_succ (-1), Int.cast_mul, Int.cast_neg, Int.cast_one,
          mul_neg_one, neg_mul]
      · simp only [↓reduceIte, Bool.true_eq_false, zero_add]
        rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← Int.cast_comm, mul_assoc, ← pow_succ']

private theorem odd_false_cyclicSum_eq {R : Type*} [Ring R] {p : ℕ} (a : R)
    (u : Fin p → Bool) (hu : Odd (Finset.univ.filter (fun i : Fin p ↦ u i = false)).card) :
    cyclicSum (fun i ↦ if u i then a else -a) = -(p • a ^ p) := by
  have hprod : ∀ s : Fin p,
      cyclicProd (fun i ↦ if u i then a else -a) s = -(a ^ p) := by
    intro s
    have : NeZero p := ⟨Nat.ne_of_gt s.pos⟩
    have hshift :
        (Finset.univ.filter (fun i : Fin p ↦ u (i + s) = false)).card =
          (Finset.univ.filter (fun i : Fin p ↦ u i = false)).card :=
      Finset.card_equiv (Equiv.addRight s) fun i ↦ by simp
    rw [cyclicProd_def, list_bool_neg_prod a p (fun i ↦ u (i + s)), hshift]
    rcases hu with ⟨k, hk⟩
    rw [hk]
    simp [pow_add, pow_mul]
  rw [cyclicSum_def]
  simp_rw [hprod]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg]

/-- Odd-prime non-commutative binomial difference identity: for an odd prime `p` and `a, b : R`,
`a ^ p + b ^ p = (a + b) ^ p + ∑ t ∈ S, cyclicSum t` for a `Finset` `S` of non-constant
`p`-tuples taking values in `{a, b, -b}`. -/
theorem pow_odd_prime_add_eq {R : Type*} [Ring R] {p : ℕ} (hp : Nat.Prime p)
    (hp_odd : Odd p) (a b : R) :
    ∃ S : Finset (Fin p → R),
      (∀ t ∈ S, (∀ i, t i ∈ ({a, b, -b} : Set R)) ∧ ∃ i j, t i ≠ t j) ∧
        a ^ p + b ^ p = (a + b) ^ p + ∑ t ∈ S, cyclicSum t := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases cyclicSum_bool_nonconst_orbits hp a b with ⟨Q, hQ_card, rep, hrep, hbin⟩
  by_cases hab : a = b
  · subst hab
    by_cases ha2 : 2 • a = 0
    · refine ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
      have ha_add : a + a = 0 := two_nsmul a ▸ ha2
      rw [Finset.sum_empty, add_zero, ha_add, zero_pow hp.ne_zero, ← two_nsmul,
        ← Nat.sub_add_cancel hp.one_le, pow_succ', ← smul_mul_assoc, ha2, zero_mul]
    · have ha_ne : a ≠ -a := fun h ↦ ha2 (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h)
      let Uall := Finset.univ.filter (fun u : Fin p → Bool ↦
        Odd (Finset.univ.filter (fun i ↦ u i = false)).card ∧ u ≠ fun _ ↦ false)
      have hUall_card : Uall.card = 2 ^ (p - 1) - 1 := card_odd_false_bool_fin_ge hp hp_odd
      have hp3 : 3 ≤ p := by
        by_contra hlt
        have hp2 : p = 2 := by have := hp.two_le; omega
        subst hp2
        exact Nat.not_odd_iff_even.mpr (by decide) hp_odd
      have hQ_le : Q.card ≤ Uall.card := by
        rw [hUall_card]
        have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
          have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
          conv_lhs => rw [hp1, pow_succ']
        have hp_le : 3 * Q.card ≤ p * Q.card := Nat.mul_le_mul_right Q.card hp3
        have hp_eq : p * Q.card = 2 ^ p - 2 := by rw [mul_comm, hQ_card]
        have hpow_ge : 4 ≤ 2 ^ (p - 1) := by
          calc
            4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rcases Finset.exists_subset_card_eq hQ_le with ⟨U, hU_sub, hU_card⟩
      let mkT : (Fin p → Bool) → (Fin p → R) := fun u i ↦ if u i then a else -a
      have hmkT_inj : Function.Injective mkT := by
        intro u₁ u₂ hu
        funext i
        have hi := congrFun hu i
        rcases Bool.eq_false_or_eq_true (u₁ i) with h1 | h1 <;>
          rcases Bool.eq_false_or_eq_true (u₂ i) with h2 | h2
        · exact h1.trans h2.symm
        · simp only [mkT, h1, h2, ↓reduceIte, Bool.false_eq_true] at hi; exact (ha_ne hi).elim
        · simp only [mkT, h1, h2, Bool.false_eq_true, ↓reduceIte] at hi
          exact (ha_ne hi.symm).elim
        · exact h1.trans h2.symm
      refine ⟨U.image mkT, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
        have hu' := Finset.mem_filter.mp (hU_sub hu)
        refine ⟨fun i ↦ ?_, ?_⟩
        · cases hu1 : u i <;> simp [mkT, hu1]
        · have hfalse : ∃ i, u i = false := by
            by_contra hnone
            push Not at hnone
            have hcnt0 : (Finset.univ.filter (fun i : Fin p ↦ u i = false)).card = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _; exact hnone i
            rw [hcnt0] at hu'
            exact Nat.not_odd_zero hu'.2.1
          have htrue : ∃ j, u j = true := by
            by_contra hnone
            push Not at hnone
            apply hu'.2.2
            funext i
            exact Bool.eq_false_of_not_eq_true (hnone i)
          rcases hfalse with ⟨i, hi⟩
          rcases htrue with ⟨j, hj⟩
          exact ⟨i, j, by simp [mkT, hi, hj, ha_ne.symm]⟩
      · rw [Finset.sum_image (fun u₁ _ u₂ _ hu ↦ hmkT_inj hu)]
        have hsum_U : (∑ u ∈ U, cyclicSum (mkT u)) = -((Q.card * p) • (a ^ p)) := by
          have hterm : ∀ u ∈ U, cyclicSum (mkT u) = -(p • a ^ p) := fun u hu ↦
            odd_false_cyclicSum_eq a u (Finset.mem_filter.mp (hU_sub hu)).2.1
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hU_card, smul_neg, ← mul_nsmul,
            mul_comm p Q.card]
        rw [hsum_U, hQ_card]
        have h2a_pow : (a + a) ^ p = (2 ^ p) • (a ^ p) := by
          have h2a : a + a = ((2 : ℕ) : R) * a := by
            rw [← two_nsmul, nsmul_eq_mul]
          have hcomm : Commute ((2 : ℕ) : R) a := by
            rw [Nat.cast_ofNat, ← one_add_one_eq_two]
            exact (Commute.one_left a).add_left (Commute.one_left a)
          rw [h2a, hcomm.mul_pow, ← Nat.cast_pow, ← nsmul_eq_mul]
        have ha_add : a ^ p + a ^ p = 2 • (a ^ p) := (two_nsmul _).symm
        rw [h2a_pow, ha_add]
        have h2le : 2 ≤ 2 ^ p := by
          calc
            2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.one_le
        rw [← natCast_zsmul, ← natCast_zsmul, ← natCast_zsmul, ← neg_zsmul, ← add_zsmul]
        have hco : ((2 ^ p : ℕ) : ℤ) + -(2 ^ p - 2 : ℕ) = (2 : ℕ) := by omega
        rw [hco, natCast_zsmul]
  · by_cases hadd : a + b = 0
    · refine ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
      have hb : b = -a := eq_neg_of_add_eq_zero_right hadd
      rw [Finset.sum_empty, add_zero, hadd, zero_pow hp.ne_zero, hb, Odd.neg_pow hp_odd,
        add_neg_cancel]
    · have hnba : -b ≠ a := fun h ↦ hadd (by rw [← h, neg_add_cancel])
      let tupleOf : Quotient (AddAction.orbitRel (Fin p)ᵈᵃᵃ (Fin p → Bool)) → (Fin p → R) :=
        fun q ↦ Function.update (fun i ↦ if rep q i then a else b) 0 (-b)
      have htuple_inj : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, tupleOf q₁ = tupleOf q₂ → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ ht
        have hr₁ := hrep q₁ hq₁
        have hr₂ := hrep q₂ hq₂
        have hreq : rep q₁ = rep q₂ := by
          funext i
          by_cases hi : i = 0
          · subst hi; exact hr₁.1.trans hr₂.1.symm
          · have hti := congrFun ht i
            simp only [tupleOf, Function.update_of_ne hi] at hti
            rcases Bool.eq_false_or_eq_true (rep q₁ i) with h1 | h1 <;>
              rcases Bool.eq_false_or_eq_true (rep q₂ i) with h2 | h2
            · exact h1.trans h2.symm
            · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hti; exact (hab hti).elim
            · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hti
              exact (hab hti.symm).elim
            · exact h1.trans h2.symm
        exact hr₁.2.2.symm.trans (by rw [hreq]; exact hr₂.2.2)
      refine ⟨Q.image tupleOf, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_image.mp ht with ⟨q, hq, rfl⟩
        have hr := hrep q hq
        refine ⟨fun i ↦ ?_, ?_⟩
        · by_cases hi : i = 0
          · subst hi; simp [tupleOf]
          · simp only [tupleOf, Function.update_of_ne hi]
            cases rep q i <;> simp
        · rcases hr.2.1 with ⟨j, hj⟩
          have hj0 : j ≠ 0 := by intro heq; subst heq; rw [hr.1] at hj; contradiction
          refine ⟨0, j, ?_⟩
          simp [tupleOf, Function.update_of_ne hj0, hj, hnba]
      · rw [Finset.sum_image htuple_inj]
        have hneg_sum :
            (∑ q ∈ Q, cyclicSum (tupleOf q)) =
              -(∑ q ∈ Q, cyclicSum (fun i ↦ if rep q i then a else b)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have h0 : rep q 0 = false := (hrep q hq).1
          rw [neg_cyclicSum]
          simp [tupleOf, h0]
        rw [hneg_sum, hbin, add_assoc, add_neg_cancel, add_zero]

/-- Non-commutative binomial difference identity valid for EVERY prime `p` (`p = 2` or `Odd p`):
`a ^ p + b ^ p = (a + b) ^ p + ∑ t ∈ S, cyclicSum t` where every entry of every `t ∈ S` belongs
to `{a, b, -b}`. -/
theorem pow_prime_add_eq {R : Type*} [Ring R] {p : ℕ} (hp : Nat.Prime p) (a b : R) :
    ∃ S : Finset (Fin p → R),
      (∀ t ∈ S, ∀ i, t i ∈ ({a, b, -b} : Set R)) ∧
        a ^ p + b ^ p = (a + b) ^ p + ∑ t ∈ S, cyclicSum t := by
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · refine ⟨{![a, -b]}, ?_, ?_⟩
    · intro t ht i
      rw [Finset.mem_singleton] at ht
      subst ht
      fin_cases i <;> simp
    · rw [Finset.sum_singleton, cyclicSum_two, pow_two, pow_two, pow_two]
      noncomm_ring
  · rcases pow_odd_prime_add_eq hp hp_odd a b with ⟨S, hS1, hS2⟩
    exact ⟨S, fun t ht ↦ (hS1 t ht).1, hS2⟩

/-- Combining a finite sum of `p`-th powers into a single `p`-th power plus a `Finset` of
cyclic sums (for any prime `p` and `1 ≤ l`). -/
theorem finset_sum_pow_prime_eq_single_pow {R : Type*} [Ring R] {p l : ℕ} (hp : Nat.Prime p)
    (hl : 1 ≤ l) (c : Fin l → R) :
    ∃ S : Finset (Fin p → R),
      (∑ j, c j ^ p) = (∑ j, c j) ^ p + ∑ t ∈ S, cyclicSum t := by
  induction l with
  | zero => omega
  | succ l ih =>
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · refine ⟨∅, ?_⟩
        simp
      · rcases ih hl_pos (fun j ↦ c j.castSucc) with ⟨S₁, hS₁⟩
        let u : R := ∑ j : Fin l, c j.castSucc
        let v : R := c (Fin.last l)
        rcases pow_prime_add_eq hp u v with ⟨S₂, _, hS₂⟩
        rcases cyclicSum_add_finset_eq_finset_sum hp.one_le S₁ S₂ with ⟨S, hS⟩
        refine ⟨S, ?_⟩
        rw [Fin.sum_univ_castSucc, hS₁, Fin.sum_univ_castSucc]
        change (u ^ p + ∑ t ∈ S₁, cyclicSum t) + v ^ p = (u + v) ^ p + ∑ t ∈ S, cyclicSum t
        rw [add_right_comm, hS₂, add_assoc, ← hS, add_comm (∑ t ∈ S₂, cyclicSum t)]

/-- Combining a finite sum of fifth powers into a single fifth power plus a `Finset` of
cyclic sums strictly belonging to `S_{5, 2}` (used in `t52` and `t52final`). -/
theorem finset_sum_pow_five_eq_single_pow_mem_S52 {R : Type*} [Ring R] {l : ℕ}
    (hl : 1 ≤ l) (c : Fin l → R) :
    ∃ S : Finset (Fin 5 → R),
      (∀ t ∈ S, t ∈ S52 R) ∧ (∑ j, c j ^ 5) = (∑ j, c j) ^ 5 + ∑ t ∈ S, cyclicSum t := by
  classical
  induction l with
  | zero => omega
  | succ l ih =>
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · refine ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, ?_⟩
        simp
      · rcases ih hl_pos (fun j ↦ c j.castSucc) with ⟨S₁, hS₁_mem, hS₁⟩
        let u : R := ∑ j : Fin l, c j.castSucc
        let v : R := c (Fin.last l)
        rcases pow_prime_add_eq (by decide : Nat.Prime 5) u v with ⟨S₂, hS₂_mem, hS₂⟩
        have hS₂_s52 : ∀ t ∈ S₂, t ∈ S52 R := by
          intro t ht
          have ht_in : ∀ i : Fin 5, ∃ k : Fin 3, ![u, v, -v] k = t i := by
            intro i
            rcases hS₂_mem t ht i with h1 | h2 | h3
            · exact ⟨0, by simpa using h1.symm⟩
            · exact ⟨1, by simpa using h2.symm⟩
            · exact ⟨2, by simpa using h3.symm⟩
          let idx : Fin 5 → Fin 3 := fun i ↦ Classical.choose (ht_in i)
          have ht_eq : t = fun i ↦ ![u, v, -v] (idx i) :=
            funext fun i ↦ (Classical.choose_spec (ht_in i)).symm
          rw [ht_eq]
          exact mem_S52_of_card_le_four (by simp) ![u, v, -v] idx
        let e₁ := S₁.equivFin
        let e₂ := S₂.equivFin
        let f : Fin (S₁.card + S₂.card) → Fin 5 → R :=
          Fin.append (fun i ↦ (e₁.symm i).1) (fun j ↦ (e₂.symm j).1)
        have hf_s52 : ∀ k, f k ∈ S52 R := by
          intro k
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · simpa [f, Fin.append_left] using hS₁_mem _ (e₁.symm i).2
          · simpa [f, Fin.append_right] using hS₂_s52 _ (e₂.symm j).2
        rcases cyclicSum_s52_sum_eq_finset_sum f hf_s52 with ⟨S, hS_mem, hS⟩
        refine ⟨S, hS_mem, ?_⟩
        have hsum_combine :
            (∑ t ∈ S₁, cyclicSum t) + (∑ t ∈ S₂, cyclicSum t) = ∑ t ∈ S, cyclicSum t := by
          rw [← hS, Fin.sum_univ_add]
          congr 1
          · have h1 : (∑ x : Fin S₁.card, cyclicSum (f (Fin.castAdd S₂.card x))) =
                ∑ x : S₁, cyclicSum x.1 := by
              refine (Fintype.sum_equiv e₁ _ _ fun x ↦ ?_).symm
              simp [f, Fin.append_left]
            rw [h1, Finset.sum_coe_sort S₁]
          · have h2 : (∑ x : Fin S₂.card, cyclicSum (f (Fin.natAdd S₁.card x))) =
                ∑ x : S₂, cyclicSum x.1 := by
              refine (Fintype.sum_equiv e₂ _ _ fun x ↦ ?_).symm
              simp [f, Fin.append_right]
            rw [h2, Finset.sum_coe_sort S₂]
        rw [Fin.sum_univ_castSucc, hS₁, Fin.sum_univ_castSucc]
        change (u ^ 5 + ∑ t ∈ S₁, cyclicSum t) + v ^ 5 = (u + v) ^ 5 + ∑ t ∈ S, cyclicSum t
        rw [add_right_comm, hS₂, add_assoc, ← hsum_combine, add_comm (∑ t ∈ S₂, cyclicSum t)]

end DownstreamHelpers

end

end Papers.arxiv_2609_14064
