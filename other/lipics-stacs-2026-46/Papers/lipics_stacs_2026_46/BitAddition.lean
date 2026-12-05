module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Goncharov, Alexander S. Kulikov, and
   Georgie Levtsov, "Smaller Circuits for Bit Addition", lipics-stacs-2026-46, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2026.46. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Complexity
public import Cslib.Computability.Circuit.Full
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit Addition Functions and Full-Basis Circuit Complexity

Formalizes the Boolean bit-addition function `BA_n^s` over the full binary basis
(`Cslib.Circuits.fullSignature 2 Bool`, `Cslib.Circuits.fullInterpretation`), its active
output-significance positions `t_0 < ... < t_{m-1}`, uniqueness of `t`, the bound `m ≤ n`,
and its standard special cases (`SUM_n`, `ADD_n`, `MULT_n`, `INC_n`).
-/

public section

namespace Papers.lipics_stacs_2026_46

open Cslib Cslib.Circuits Finset

/-- The full binary basis on `Bool`, matching Section 2.2 of the paper (up to constant gates). -/
abbrev fullBoolInterpretation : Interpretation (fullSignature 2 Bool) Bool :=
  fullInterpretation (k := 2) (Carrier := Bool)

/-- The circuit size of a multi-output Boolean function over the full binary basis. -/
@[expose] noncomputable def fullCircuitSize {n m : ℕ} (f : BitString n → BitString m) : ℕ :=
  complexity fullBoolInterpretation f

/-- Weighted integer sum `∑_{i=0}^{n-1} 2^{s_i} x_i` of input bits `x` with significance
vector `s`. -/
@[expose] def weightedSum {n : ℕ} (s : Fin n → ℕ) (x : BitString n) : ℕ :=
  ∑ i : Fin n, (x i).toNat * 2 ^ s i

theorem weightedSum_le_sum_pow {n : ℕ} (s : Fin n → ℕ) (x : BitString n) :
    weightedSum s x ≤ ∑ i : Fin n, 2 ^ s i := by
  refine Finset.sum_le_sum fun i _ => ?_
  cases x i <;> simp

private theorem testBit_eq_div_testBit_zero (w k : ℕ) :
    w.testBit k = (w / 2 ^ k).testBit 0 := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Nat.testBit_succ, ih (w / 2), Nat.div_div_eq_div_mul, pow_succ']

private theorem testBit_add_two_pow_mul {a k q : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ (k + 1) * q).testBit k = false := by
  rw [testBit_eq_div_testBit_zero]
  have hdiv : (a + 2 ^ (k + 1) * q) / 2 ^ k = 2 * q := by
    rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ k) (2 * q),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hdiv, Nat.testBit_zero]
  simp

private theorem testBit_sum_lt_two_pow {n : ℕ} (s : Fin n → ℕ) (x : BitString n) {k : ℕ}
    (hk : ∑ i : Fin n, 2 ^ s i < 2 ^ k) :
    (weightedSum s x).testBit k = false :=
  Nat.testBit_eq_false_of_lt ((weightedSum_le_sum_pow s x).trans_lt hk)

/-- The finite set of bit positions `k` where bit `k` of `weightedSum s x` is not identically
zero. -/
def activePositions {n : ℕ} (s : Fin n → ℕ) : Finset ℕ :=
  (Finset.range (∑ i : Fin n, 2 ^ s i + 1)).filter fun k =>
    ∃ x : BitString n, (weightedSum s x).testBit k = true

theorem mem_activePositions_iff {n : ℕ} (s : Fin n → ℕ) (k : ℕ) :
    k ∈ activePositions s ↔ ∃ x : BitString n, (weightedSum s x).testBit k = true := by
  unfold activePositions
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨x, hx⟩
  by_contra hge
  have hk : ∑ i : Fin n, 2 ^ s i + 1 ≤ k := Nat.le_of_not_lt hge
  have hlt : ∑ i : Fin n, 2 ^ s i < 2 ^ k := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  rw [testBit_sum_lt_two_pow s x hlt] at hx
  cases hx

private theorem exists_sublist_sum_range {n : ℕ} (k : ℕ) :
    ∀ l : List (Fin n), ∀ s : Fin n → ℕ, (∀ i ∈ l, s i ≤ k) →
      2 ^ k ≤ (l.map fun i => 2 ^ s i).sum →
      ∃ l' : List (Fin n), l'.Sublist l ∧
        2 ^ k ≤ (l'.map fun i => 2 ^ s i).sum ∧
        (l'.map fun i => 2 ^ s i).sum < 2 ^ (k + 1)
  | [], _, _, hge => by
    simp only [List.map_nil, List.sum_nil] at hge
    exact absurd hge (not_le_of_gt (Nat.two_pow_pos k))
  | i :: rest, s, hle, hge => by
    have hi : s i ≤ k := hle i (by simp)
    have hpow : 2 ^ s i ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hi
    by_cases hrest : 2 ^ k ≤ (rest.map fun j => 2 ^ s j).sum
    · obtain ⟨l', hsub, h1, h2⟩ :=
        exists_sublist_sum_range k rest s (fun j hj => hle j (by simp [hj])) hrest
      exact ⟨l', hsub.cons i, h1, h2⟩
    · have hlt : (rest.map fun j => 2 ^ s j).sum < 2 ^ k := Nat.lt_of_not_ge hrest
      refine ⟨i :: rest, List.Sublist.refl _, hge, ?_⟩
      simp only [List.map_cons, List.sum_cons, pow_succ, Nat.mul_two]
      omega

private theorem testBit_eq_true_of_range {w k : ℕ} (h1 : 2 ^ k ≤ w) (h2 : w < 2 ^ (k + 1)) :
    w.testBit k = true := by
  rw [testBit_eq_div_testBit_zero]
  have hdiv : w / 2 ^ k = 1 := by
    rw [pow_succ, Nat.mul_two] at h2
    exact Nat.div_eq_of_lt_le (by simpa using h1) (by omega)
  rw [hdiv]
  rfl

/-- Bit `k` of `∑ 2^{s_i} x_i` is not identically zero if and only if `∑_{s_i ≤ k} 2^{s_i} ≥ 2^k`.
-/
theorem mem_activePositions_iff_sum_ge {n : ℕ} (s : Fin n → ℕ) (k : ℕ) :
    k ∈ activePositions s ↔
      2 ^ k ≤ ∑ i ∈ Finset.univ.filter (fun i => s i ≤ k), 2 ^ s i := by
  rw [mem_activePositions_iff]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hlt
    have hlt' : ∑ i ∈ Finset.univ.filter (fun i => s i ≤ k), 2 ^ s i < 2 ^ k :=
      Nat.lt_of_not_ge hlt
    have hsplit : weightedSum s x =
        (∑ i ∈ Finset.univ.filter (fun i => s i ≤ k), (x i).toNat * 2 ^ s i) +
        (∑ i ∈ Finset.univ.filter (fun i => ¬ s i ≤ k), (x i).toNat * 2 ^ s i) := by
      unfold weightedSum
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => s i ≤ k) _).symm
    have ha : ∑ i ∈ Finset.univ.filter (fun i => s i ≤ k), (x i).toNat * 2 ^ s i < 2 ^ k := by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) hlt'
      cases x i <;> simp
    have hdiv_hi : 2 ^ (k + 1) ∣
        ∑ i ∈ Finset.univ.filter (fun i => ¬ s i ≤ k), (x i).toNat * 2 ^ s i := by
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_filter] at hi
      have hge : k + 1 ≤ s i := by omega
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hge) _
    obtain ⟨q, hq⟩ := hdiv_hi
    rw [hsplit, hq, testBit_add_two_pow_mul ha] at hx
    cases hx
  · intro hge
    classical
    let F := Finset.univ.filter (fun i : Fin n => s i ≤ k)
    have hsum_list : (F.toList.map fun i => 2 ^ s i).sum = ∑ i ∈ F, 2 ^ s i := by
      simp [F]
    rw [← hsum_list] at hge
    obtain ⟨l', hsub, h1, h2⟩ := exists_sublist_sum_range k F.toList s
      (fun i hi => (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2) hge
    have hnd : l'.Nodup := hsub.nodup F.nodup_toList
    let S : Finset (Fin n) := l'.toFinset
    have hS_sum : ∑ i ∈ S, 2 ^ s i = (l'.map fun i => 2 ^ s i).sum :=
      List.sum_toFinset (fun i => 2 ^ s i) hnd
    let x : BitString n := fun i => decide (i ∈ S)
    have hwx : weightedSum s x = ∑ i ∈ S, 2 ^ s i := by
      unfold weightedSum
      calc ∑ i : Fin n, (x i).toNat * 2 ^ s i
          = ∑ i : Fin n, (if i ∈ S then 2 ^ s i else 0) :=
            Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [x, hi]
        _ = ∑ i ∈ S, 2 ^ s i := by simp
    refine ⟨x, testBit_eq_true_of_range (by rw [hwx, hS_sum]; exact h1)
      (by rw [hwx, hS_sum]; exact h2)⟩

/-- Number of active output bits `m` of `BA_n^s`. -/
@[expose] def outCount {n : ℕ} (s : Fin n → ℕ) : ℕ :=
  (activePositions s).card

/-- The strictly increasing significance vector `t : Fin m → ℕ` of `BA_n^s`'s outputs. -/
@[expose] def outSig {n : ℕ} (s : Fin n → ℕ) : Fin (outCount s) → ℕ :=
  (activePositions s).orderEmbOfFin rfl

theorem strictMono_outSig {n : ℕ} (s : Fin n → ℕ) : StrictMono (outSig s) :=
  ((activePositions s).orderEmbOfFin rfl).strictMono

theorem outSig_mem_activePositions {n : ℕ} (s : Fin n → ℕ) (j : Fin (outCount s)) :
    outSig s j ∈ activePositions s :=
  Finset.orderEmbOfFin_mem (activePositions s) rfl j

/-- The bit-addition function `BA_n^s : {0,1}^n → {0,1}^m` (Section 2.1). -/
@[expose] def bitAdd {n : ℕ} (s : Fin n → ℕ) (x : BitString n) : BitString (outCount s) :=
  fun j => (weightedSum s x).testBit (outSig s j)

theorem exists_bitAdd_eq_true {n : ℕ} (s : Fin n → ℕ) (j : Fin (outCount s)) :
    ∃ x : BitString n, bitAdd s x j = true :=
  (mem_activePositions_iff s (outSig s j)).mp (outSig_mem_activePositions s j)

private theorem nat_eq_range_testBit (w : ℕ) :
    w = ∑ k ∈ Finset.range (w + 1), (w.testBit k).toNat * 2 ^ k := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · have hlt : w / 2 < w := Nat.div_lt_self hw (by omega)
      have hih := ih (w / 2) hlt
      rw [Finset.sum_range_succ']
      have hsum :
          ∑ x ∈ Finset.range (w / 2 + 1), ((w / 2).testBit x).toNat * 2 ^ (x + 1) =
          2 * ∑ x ∈ Finset.range (w / 2 + 1), ((w / 2).testBit x).toNat * 2 ^ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pow_succ]; ring
      have hzero : ∀ k, w / 2 + 1 ≤ k → (w / 2).testBit k = false := fun k hk => by
        apply Nat.testBit_eq_false_of_lt
        exact lt_of_lt_of_le (by omega : w / 2 < k) Nat.lt_two_pow_self.le
      have hextra :
          ∑ x ∈ Finset.range w, (w.testBit (x + 1)).toNat * 2 ^ (x + 1) =
          ∑ x ∈ Finset.range (w / 2 + 1), ((w / 2).testBit x).toNat * 2 ^ (x + 1) := by
        have hsub : Finset.range (w / 2 + 1) ⊆ Finset.range w :=
          Finset.range_mono (by omega)
        have htb_succ (x : ℕ) : w.testBit (x + 1) = (w / 2).testBit x :=
          Nat.testBit_succ w x
        simp_rw [htb_succ]
        symm
        refine Finset.sum_subset hsub fun x _ hx2 => ?_
        rw [Finset.mem_range] at hx2
        simp [hzero x (by omega)]
      have htb0 : (w.testBit 0).toNat = w % 2 := by
        rw [Nat.testBit_zero]
        cases Nat.mod_two_eq_zero_or_one w with
        | inl h => simp [h]
        | inr h => simp [h]
      rw [hextra, hsum, ← hih, htb0, pow_zero, mul_one]
      omega

private theorem nat_eq_sum_filter_testBit (w : ℕ) (S : Finset ℕ)
    (hS : ∀ k, w.testBit k = true → k ∈ S) :
    w = ∑ k ∈ S, (w.testBit k).toNat * 2 ^ k := by
  have h1 := nat_eq_range_testBit w
  have hsub1 : S ∩ Finset.range (w + 1) ⊆ Finset.range (w + 1) := Finset.inter_subset_right
  have hsub2 : S ∩ Finset.range (w + 1) ⊆ S := Finset.inter_subset_left
  have eq1 : ∑ k ∈ Finset.range (w + 1), (w.testBit k).toNat * 2 ^ k =
      ∑ k ∈ S ∩ Finset.range (w + 1), (w.testBit k).toNat * 2 ^ k := by
    symm
    refine Finset.sum_subset hsub1 fun k hk1 hk2 => ?_
    have hf : w.testBit k = false := by
      by_contra ht
      have ht' : w.testBit k = true := Bool.eq_true_of_not_eq_false ht
      exact hk2 (Finset.mem_inter.mpr ⟨hS k ht', hk1⟩)
    simp [hf]
  have eq2 : ∑ k ∈ S, (w.testBit k).toNat * 2 ^ k =
      ∑ k ∈ S ∩ Finset.range (w + 1), (w.testBit k).toNat * 2 ^ k := by
    symm
    refine Finset.sum_subset hsub2 fun k _ hk2 => ?_
    rw [Finset.mem_inter, Finset.mem_range] at hk2
    have hf : w.testBit k = false := by
      apply Nat.testBit_eq_false_of_lt
      have : w + 1 ≤ k := by by_contra hlt; exact hk2 ⟨‹_›, by omega⟩
      exact lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
    simp [hf]
  exact h1.trans (eq1.trans eq2.symm)

/-- Correctness of `bitAdd`: `∑_{i} 2^{s_i} x_i = ∑_{j} 2^{t_j} (BA(x))_j`. -/
theorem weightedSum_eq_sum_bitAdd {n : ℕ} (s : Fin n → ℕ) (x : BitString n) :
    weightedSum s x = ∑ j : Fin (outCount s), (bitAdd s x j).toNat * 2 ^ outSig s j := by
  have h1 := nat_eq_sum_filter_testBit (weightedSum s x) (activePositions s)
    fun k hk => (mem_activePositions_iff s k).mpr ⟨x, hk⟩
  rw [h1]
  unfold bitAdd outSig
  symm
  refine Finset.sum_bij (fun (j : Fin (outCount s)) _ => (activePositions s).orderEmbOfFin rfl j)
    (fun j _ => Finset.orderEmbOfFin_mem (activePositions s) rfl j)
    (fun j₁ _ j₂ _ h => ((activePositions s).orderEmbOfFin rfl).injective h)
    (fun k hk => ?_) (fun j _ => rfl)
  let emb := (activePositions s).orderIsoOfFin rfl
  refine ⟨emb.symm ⟨k, hk⟩, Finset.mem_univ _, ?_⟩
  exact congrArg Subtype.val (emb.apply_symm_apply ⟨k, hk⟩)

private theorem testBit_sum_strictMono {m : ℕ} (t : Fin m → ℕ) (ht : StrictMono t)
    (y : BitString m) (k : ℕ) :
    (∑ j : Fin m, (y j).toNat * 2 ^ t j).testBit k =
      if h : ∃ j : Fin m, t j = k then y h.choose else false := by
  let S := Finset.univ.filter (fun j : Fin m => t j < k)
  let T := Finset.univ.filter (fun j : Fin m => k < t j)
  have hlow : ∑ j ∈ S, (y j).toNat * 2 ^ t j < 2 ^ k := by
    have hsub : ∑ j ∈ S, (y j).toNat * 2 ^ t j ≤ ∑ j ∈ S, 2 ^ t j :=
      Finset.sum_le_sum fun j _ => by cases y j <;> simp
    refine lt_of_le_of_lt hsub ?_
    have himg : ∑ j ∈ S, 2 ^ t j = ∑ a ∈ S.image t, 2 ^ a := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact ht.injective hab
    rw [himg]
    have hsub_rng : S.image t ⊆ Finset.range k := by
      intro a ha
      rw [Finset.mem_image] at ha
      rcases ha with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr hj.2
    refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub_rng) ?_
    clear hsub himg hsub_rng S T
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ, Nat.mul_two]
      omega
  have hhigh_dvd : 2 ^ (k + 1) ∣ ∑ j ∈ T, (y j).toNat * 2 ^ t j := by
    refine Finset.dvd_sum fun j hj => ?_
    rw [Finset.mem_filter] at hj
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ t j)) _
  obtain ⟨q, hq⟩ := hhigh_dvd
  split_ifs with hex
  · have hj₀_spec : t hex.choose = k := hex.choose_spec
    have hsplit : ∑ j : Fin m, (y j).toNat * 2 ^ t j =
        (y hex.choose).toNat * 2 ^ k +
        (∑ j ∈ S, (y j).toNat * 2 ^ t j) +
        (∑ j ∈ T, (y j).toNat * 2 ^ t j) := by
      have hdisj1 : Disjoint S T := Finset.disjoint_filter.mpr fun j _ h1 h2 => by omega
      have hdisj2 : Disjoint {hex.choose} (S ∪ T) := by
        rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_filter,
          Finset.mem_filter]
        omega
      have huniv : Finset.univ = insert hex.choose (S ∪ T) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_iff, S, T]
        rcases lt_trichotomy (t j) k with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨trivial, hlt⟩)
        · exact Or.inl (ht.injective (heq.trans hj₀_spec.symm))
        · exact Or.inr (Or.inr ⟨trivial, hgt⟩)
      rw [huniv, Finset.sum_insert (by simpa using hdisj2), Finset.sum_union hdisj1, hj₀_spec]
      ring
    rw [hsplit, add_assoc, hq, testBit_eq_div_testBit_zero]
    have hdiv : ((y hex.choose).toNat * 2 ^ k +
        ((∑ j ∈ S, (y j).toNat * 2 ^ t j) + 2 ^ (k + 1) * q)) / 2 ^ k =
        (y hex.choose).toNat + 2 * q := by
      have hkpos := Nat.two_pow_pos k
      have hrw : (y hex.choose).toNat * 2 ^ k +
          ((∑ j ∈ S, (y j).toNat * 2 ^ t j) + 2 ^ (k + 1) * q) =
          (∑ j ∈ S, (y j).toNat * 2 ^ t j) + (2 * q + (y hex.choose).toNat) * 2 ^ k := by
        rw [pow_succ]; ring
      rw [hrw, Nat.add_mul_div_right _ _ hkpos, Nat.div_eq_of_lt hlow, Nat.zero_add]
      ring
    rw [hdiv, Nat.testBit_zero]
    cases y hex.choose <;> simp
  · have huniv : Finset.univ = S ∪ T := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_iff, S, T]
      rcases lt_or_gt_of_ne (fun h => hex ⟨j, h⟩) with hlt | hgt
      · exact Or.inl ⟨trivial, hlt⟩
      · exact Or.inr ⟨trivial, hgt⟩
    have hdisj : Disjoint S T := Finset.disjoint_filter.mpr fun j _ h1 h2 => by omega
    rw [huniv, Finset.sum_union hdisj, hq]
    exact testBit_add_two_pow_mul hlow

/-- Uniqueness of the strictly increasing significance vector `t` and outputs `y` for `BA_n^s`
(Section 2.1). -/
theorem outSig_unique {n m : ℕ} (s : Fin n → ℕ) (t : Fin m → ℕ) (ht : StrictMono t)
    (y : BitString n → BitString m)
    (hsum : ∀ x, weightedSum s x = ∑ j : Fin m, (y x j).toNat * 2 ^ t j)
    (hactive : ∀ j : Fin m, ∃ x : BitString n, y x j = true) :
    Set.range t = (activePositions s : Set ℕ) ∧ m = outCount s := by
  have hrange : Set.range t = (activePositions s : Set ℕ) := by
    ext k
    simp only [Set.mem_range, Finset.mem_coe, mem_activePositions_iff]
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨x, hx⟩ := hactive j
      refine ⟨x, ?_⟩
      rw [hsum x, testBit_sum_strictMono t ht (y x) (t j)]
      split_ifs with hex
      · rw [ht.injective hex.choose_spec, hx]
      · exact absurd ⟨j, rfl⟩ hex
    · rintro ⟨x, hx⟩
      rw [hsum x, testBit_sum_strictMono t ht (y x) k] at hx
      split_ifs at hx with hex
      exact hex
  refine ⟨hrange, ?_⟩
  have hcard1 : (Finset.univ.image t).card = m := by
    rw [Finset.card_image_of_injective _ ht.injective, Finset.card_fin]
  have himg : Finset.univ.image t = activePositions s := by
    ext k
    simpa [Finset.mem_image] using Set.ext_iff.mp hrange k
  rw [← hcard1, himg]
  rfl

theorem activePositions_cons_lt {n : ℕ} (s₀ : ℕ) (s' : Fin n → ℕ)
    (hlt : ∀ i, s₀ < s' i) :
    activePositions (Fin.cons s₀ s' : Fin (n + 1) → ℕ) = insert s₀ (activePositions s') := by
  ext k
  rw [Finset.mem_insert, mem_activePositions_iff_sum_ge, mem_activePositions_iff_sum_ge]
  rcases lt_trichotomy k s₀ with hk | rfl | hk
  · have hzero : Finset.univ.filter
        (fun i : Fin (n + 1) => (Fin.cons s₀ s' : Fin (n + 1) → ℕ) i ≤ k) = ∅ := by
      ext i
      cases i using Fin.cases with
      | zero => simp; omega
      | succ i =>
        simp only [Finset.mem_filter, Finset.mem_univ, Fin.cons_succ, true_and,
          Finset.notMem_empty, iff_false, not_le]
        have := hlt i; omega
    rw [hzero, Finset.sum_empty]
    have hk' : k ≠ s₀ := ne_of_lt hk
    simp only [hk', false_or]
    have hzero2 : Finset.univ.filter (fun i : Fin n => s' i ≤ k) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      have := hlt i; omega
    rw [hzero2, Finset.sum_empty]
  · constructor
    · intro _; exact Or.inl rfl
    · intro _
      have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.filter
          (fun i : Fin (n + 1) => (Fin.cons k s' : Fin (n + 1) → ℕ) i ≤ k) := by simp
      calc 2 ^ k = 2 ^ (Fin.cons k s' : Fin (n + 1) → ℕ) 0 := by simp
        _ ≤ _ := Finset.single_le_sum (f := fun i => 2 ^ (Fin.cons k s' : Fin (n + 1) → ℕ) i)
          (fun _ _ => Nat.zero_le _) h0mem
  · have hk_ne : k ≠ s₀ := ne_of_gt hk
    simp only [hk_ne, false_or]
    let F := Finset.univ.filter (fun i : Fin n => s' i ≤ k)
    have hsplit : ∑ i ∈ Finset.univ.filter
          (fun i : Fin (n + 1) => (Fin.cons s₀ s' : Fin (n + 1) → ℕ) i ≤ k),
          2 ^ (Fin.cons s₀ s' : Fin (n + 1) → ℕ) i =
        2 ^ s₀ + ∑ i ∈ F, 2 ^ s' i := by
      have hsub : Finset.univ.filter
            (fun i : Fin (n + 1) => (Fin.cons s₀ s' : Fin (n + 1) → ℕ) i ≤ k) =
          insert 0 (F.map (Fin.succEmb n)) := by
        ext i
        cases i using Fin.cases with
        | zero => simp [hk.le]
        | succ i => simp [F]
      rw [hsub, Finset.sum_insert (by simp), Finset.sum_map]
      simp
    rw [hsplit]
    have hdvd1 : 2 ^ (s₀ + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega : s₀ + 1 ≤ k)
    have hdvd2 : 2 ^ (s₀ + 1) ∣ ∑ i ∈ F, 2 ^ s' i :=
      Finset.dvd_sum fun i _ => Nat.pow_dvd_pow 2 (hlt i)
    obtain ⟨q1, hq1⟩ := hdvd1
    obtain ⟨q2, hq2⟩ := hdvd2
    rw [hq1, hq2]
    have hpow : 2 ^ (s₀ + 1) = 2 * 2 ^ s₀ := by rw [pow_succ, Nat.mul_comm]
    rw [hpow]
    have hpos := Nat.two_pow_pos s₀
    constructor <;> intro h
    · by_contra hgt
      have hq : q2 + 1 ≤ q1 := by
        by_contra hle
        have hle' : q1 ≤ q2 := Nat.le_of_not_lt hle
        exact hgt (Nat.mul_le_mul_left _ hle')
      have := Nat.mul_le_mul_left (2 * 2 ^ s₀) hq
      nlinarith
    · exact le_trans h (Nat.le_add_left _ _)

theorem activePositions_pair_merge {n : ℕ} (s₀ : ℕ) (s' : Fin n → ℕ)
    (hle : ∀ i, s₀ ≤ s' i) :
    activePositions (Fin.cons s₀ (Fin.cons s₀ s' : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ) ⊆
      insert s₀ (activePositions (Fin.cons (s₀ + 1) s' : Fin (n + 1) → ℕ)) := by
  intro k hk
  rw [mem_activePositions_iff_sum_ge] at hk
  rw [Finset.mem_insert, mem_activePositions_iff_sum_ge]
  by_cases hks : k = s₀
  · exact Or.inl hks
  · by_cases hlt : k < s₀
    · have hzero : Finset.univ.filter (fun i : Fin (n + 2) =>
          (Fin.cons s₀ (Fin.cons s₀ s' : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ) i ≤ k) = ∅ := by
        ext i
        cases i using Fin.cases with
        | zero => simp; omega
        | succ i =>
          cases i using Fin.cases with
          | zero => simp; omega
          | succ i =>
            simp only [Finset.mem_filter, Finset.mem_univ, Fin.cons_succ, true_and,
              Finset.notMem_empty, iff_false, not_le]
            have := hle i; omega
      rw [hzero, Finset.sum_empty] at hk
      exact absurd hk (not_le_of_gt (Nat.two_pow_pos k))
    · right
      have hkge : s₀ + 1 ≤ k := by omega
      have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 2) =>
            (Fin.cons s₀ (Fin.cons s₀ s' : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ) i ≤ k),
            2 ^ (Fin.cons s₀ (Fin.cons s₀ s' : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ) i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
            (Fin.cons (s₀ + 1) s' : Fin (n + 1) → ℕ) i ≤ k),
            2 ^ (Fin.cons (s₀ + 1) s' : Fin (n + 1) → ℕ) i := by
        let F1 := Finset.univ.filter (fun i : Fin n => s' i ≤ k)
        have h1 : Finset.univ.filter (fun i : Fin (n + 2) =>
            (Fin.cons s₀ (Fin.cons s₀ s' : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ) i ≤ k) =
            insert 0 (insert 1 ((F1.map (Fin.succEmb n)).map (Fin.succEmb (n + 1)))) := by
          ext i
          cases i using Fin.cases with
          | zero => simp [show s₀ ≤ k by omega]
          | succ i =>
            cases i using Fin.cases with
            | zero => simp [show s₀ ≤ k by omega]
            | succ i =>
              simp only [Finset.mem_filter, Finset.mem_univ, Fin.cons_succ, true_and,
                Finset.mem_insert, Finset.mem_map, F1]
              constructor
              · intro h
                exact Or.inr (Or.inr ⟨i.succ, ⟨i, h, rfl⟩, rfl⟩)
              · rintro (h0 | h1 | ⟨j, ⟨m, hm, _⟩, h2⟩)
                · exact absurd (congrArg Fin.val h0) (by simp)
                · exact absurd (congrArg Fin.val h1) (by simp)
                · have hm_eq : m = i := Fin.ext (by
                    have hv := congrArg Fin.val h2
                    simp only [Fin.coe_succEmb, Fin.val_succ] at hv
                    have hm' : ((Fin.succEmb n) m).val = m.val + 1 := rfl
                    omega)
                  exact hm_eq ▸ hm
        have h2 : Finset.univ.filter (fun i : Fin (n + 1) =>
            (Fin.cons (s₀ + 1) s' : Fin (n + 1) → ℕ) i ≤ k) =
            insert 0 (F1.map (Fin.succEmb n)) := by
          ext i
          cases i using Fin.cases with
          | zero => simp [hkge]
          | succ i => simp [F1]
        have hnot1 : (1 : Fin (n + 2)) ∉
            (F1.map (Fin.succEmb n)).map (Fin.succEmb (n + 1)) := by
          simp only [Finset.mem_map]
          rintro ⟨j, ⟨m, _, rfl⟩, h⟩
          have hv := congrArg Fin.val h
          change m.val + 2 = 1 at hv
          omega
        rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert hnot1,
          Finset.sum_insert (by simp), Finset.sum_map, Finset.sum_map]
        simp [pow_succ, Nat.mul_two]
        ring
      rw [← heq]
      exact hk

/-- The number of active output bits `m` of `BA_n^s` never exceeds the number of inputs `n`
(Section 2.1). -/
theorem outCount_le {n : ℕ} (s : Fin n → ℕ) : outCount s ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · have hempty : activePositions s = ∅ := by
        ext k; simp [mem_activePositions_iff, weightedSum]
      simp [outCount, hempty]
    · have hsub : activePositions s ⊆ {s 0} := by
        intro k hk
        rw [mem_activePositions_iff_sum_ge] at hk
        rw [Finset.mem_singleton]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hf : Finset.univ.filter (fun i : Fin 1 => s i ≤ k) = ∅ := by
            ext i; rw [Fin.eq_zero i]; simp; omega
          rw [hf, Finset.sum_empty] at hk
          exact absurd hk (not_le_of_gt (Nat.two_pow_pos k))
        · have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin 1 => s i ≤ k), 2 ^ s i ≤ 2 ^ s 0 := by
            calc _ ≤ ∑ i : Fin 1, 2 ^ s i :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
              _ = 2 ^ s 0 := by simp
          have hpow : 2 ^ s 0 < 2 ^ k := Nat.pow_lt_pow_right (by omega) hgt
          exact absurd (hk.trans hle) (not_le_of_gt hpow)
      exact (Finset.card_le_card hsub).trans (by simp)
    · let i0 := Finset.univ.inf' Finset.univ_nonempty s
      have hex : ∃ j : Fin (n + 2), s j = i0 := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
        exact ⟨j, hj.symm⟩
      obtain ⟨j0, hj0⟩ := hex
      have hmin : ∀ i, i0 ≤ s i := fun i => Finset.inf'_le s (Finset.mem_univ i)
      let e0 : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap 0 j0
      have hsame : activePositions (s ∘ e0) = activePositions s := by
        ext k
        simp only [mem_activePositions_iff_sum_ge]
        have hsum : ∑ i ∈ Finset.univ.filter (fun i => (s ∘ e0) i ≤ k), 2 ^ (s ∘ e0) i =
            ∑ i ∈ Finset.univ.filter (fun i => s i ≤ k), 2 ^ s i := by
          rw [Finset.sum_filter, Finset.sum_filter]
          exact Fintype.sum_equiv e0 _ _ (fun i => by simp)
        rw [hsum]
      let s1 : Fin (n + 1) → ℕ := (s ∘ e0) ∘ Fin.succ
      have hs1_eq : (Fin.cons i0 s1 : Fin (n + 2) → ℕ) = s ∘ e0 := by
        ext i
        cases i using Fin.cases with
        | zero => simp [e0, hj0]
        | succ i => rfl
      by_cases huniq : ∀ i : Fin (n + 1), i0 < s1 i
      · have hact : activePositions (s ∘ e0) = insert i0 (activePositions s1) := by
          rw [← hs1_eq]
          exact activePositions_cons_lt i0 s1 huniq
        have hih := ih (n + 1) (by omega) s1
        unfold outCount at hih ⊢
        rw [← hsame, hact]
        exact (Finset.card_insert_le _ _).trans (by omega)
      · push Not at huniq
        obtain ⟨j1, hj1⟩ := huniq
        have hj1_eq : s1 j1 = i0 := le_antisymm hj1 (hmin (e0 j1.succ))
        let e1 : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 j1
        have hsame1 : activePositions (Fin.cons i0 (s1 ∘ e1) : Fin (n + 2) → ℕ) =
            activePositions s := by
          rw [← hsame]
          ext k
          simp only [mem_activePositions_iff_sum_ge]
          have hsum : ∑ i ∈ Finset.univ.filter
                (fun i => (Fin.cons i0 (s1 ∘ e1) : Fin (n + 2) → ℕ) i ≤ k),
                2 ^ (Fin.cons i0 (s1 ∘ e1) : Fin (n + 2) → ℕ) i =
              ∑ i ∈ Finset.univ.filter (fun i => (s ∘ e0) i ≤ k), 2 ^ (s ∘ e0) i := by
            rw [← hs1_eq, Finset.sum_filter, Finset.sum_filter]
            let eFin : Fin (n + 2) ≃ Fin (n + 2) :=
              { toFun := Fin.cases 0 (fun i => (e1 i).succ)
                invFun := Fin.cases 0 (fun i => (e1.symm i).succ)
                left_inv := fun i => by cases i using Fin.cases <;> simp
                right_inv := fun i => by cases i using Fin.cases <;> simp }
            exact Fintype.sum_equiv eFin _ _ fun i => by
              cases i using Fin.cases <;> simp [eFin]
          rw [hsum]
        let s2 : Fin n → ℕ := (s1 ∘ e1) ∘ Fin.succ
        have hs2_eq : (Fin.cons i0 (Fin.cons i0 s2 : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ) =
            Fin.cons i0 (s1 ∘ e1) := by
          ext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => simp [e1, hj1_eq]
            | succ i => rfl
        have hsub := activePositions_pair_merge i0 s2 (fun i => hmin _)
        have hih := ih (n + 1) (by omega) (Fin.cons (i0 + 1) s2 : Fin (n + 1) → ℕ)
        have hcard_le : (activePositions
            (Fin.cons i0 (Fin.cons i0 s2 : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ)).card ≤
            (activePositions (Fin.cons (i0 + 1) s2 : Fin (n + 1) → ℕ)).card + 1 :=
          (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        unfold outCount at hih ⊢
        rw [← hsame1, ← hs2_eq]
        exact hcard_le.trans (by omega)

/-! ### Special Cases: `SUM_n`, `ADD_n`, `MULT_n`, `INC_n`, and `BA^{0,0,1,...,n-1}` -/

/-- `SUM_n : {0,1}^n → {0,1}^{⌈log_2(n+1)⌉}` computes the binary representation of the Hamming
weight `∑ x_i`. -/
@[expose] def sumBits (n : ℕ) (x : BitString n) : BitString (Nat.clog 2 (n + 1)) :=
  fun j => (∑ i : Fin n, (x i).toNat).testBit j.val

/-- `ADD_n : {0,1}^{2n} → {0,1}^{n+1}` computes the binary representation of the sum of two
`n`-bit integers. -/
@[expose] def addBits (n : ℕ) (x : BitString (n + n)) : BitString (n + 1) :=
  fun j =>
    ((∑ i : Fin n, (x (Fin.castAdd n i)).toNat * 2 ^ i.val) +
     (∑ i : Fin n, (x (Fin.natAdd n i)).toNat * 2 ^ i.val)).testBit j.val

/-- `MULT_n : {0,1}^{2n} → {0,1}^{2n}` computes the binary representation of the product of two
`n`-bit integers. -/
@[expose] def multBits (n : ℕ) (x : BitString (n + n)) : BitString (n + n) :=
  fun j =>
    ((∑ i : Fin n, (x (Fin.castAdd n i)).toNat * 2 ^ i.val) *
     (∑ i : Fin n, (x (Fin.natAdd n i)).toNat * 2 ^ i.val)).testBit j.val

/-- `INC_n : {0,1}^n → {0,1}^{n+1}` computes the binary representation of
`1 + ∑_{i=0}^{n-1} 2^i x_i` (Section 4). -/
@[expose] def incBits (n : ℕ) (x : BitString n) : BitString (n + 1) :=
  fun j => (1 + ∑ i : Fin n, (x i).toNat * 2 ^ i.val).testBit j.val

/-- The significance vector `(0, 0, 1, ..., n - 1)` of length `n + 1` for adding one bit to an
`n`-bit integer (Section 4). -/
@[expose] def addBitSig (n : ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons 0 (fun i : Fin n => i.val)

private theorem sum_two_pow_fin (n : ℕ) : ∑ i : Fin n, 2 ^ i.val + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [pow_succ, Nat.mul_two]
    omega

theorem incBits_eq_sum_testBit (n : ℕ) (x : BitString n) :
    1 + ∑ i : Fin n, (x i).toNat * 2 ^ i.val =
      ∑ j : Fin (n + 1), (incBits n x j).toNat * 2 ^ j.val := by
  have hlt : 1 + ∑ i : Fin n, (x i).toNat * 2 ^ i.val < 2 ^ (n + 1) := by
    have hsum : ∑ i : Fin n, (x i).toNat * 2 ^ i.val ≤ ∑ i : Fin n, 2 ^ i.val :=
      Finset.sum_le_sum fun i _ => by cases x i <;> simp
    have hgeom := sum_two_pow_fin n
    have hpow : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
    omega
  let w := 1 + ∑ i : Fin n, (x i).toNat * 2 ^ i.val
  have h1 := nat_eq_sum_filter_testBit w (Finset.range (n + 1)) fun k hk => by
    rw [Finset.mem_range]
    by_contra hge
    have hge' : n + 1 ≤ k := Nat.le_of_not_lt hge
    have hlt' : w < 2 ^ k := hlt.trans_le (Nat.pow_le_pow_right (by omega) hge')
    rw [Nat.testBit_eq_false_of_lt hlt'] at hk
    cases hk
  change w = _
  rw [h1]
  symm
  exact Fin.sum_univ_eq_sum_range (fun k => (w.testBit k).toNat * 2 ^ k) (n + 1)

theorem incBits_injective (n : ℕ) : Function.Injective (incBits n) := by
  intro x y hxy
  have hsum : ∑ i : Fin n, (x i).toNat * 2 ^ i.val = ∑ i : Fin n, (y i).toNat * 2 ^ i.val := by
    have hx := incBits_eq_sum_testBit n x
    have hy := incBits_eq_sum_testBit n y
    rw [hxy] at hx
    omega
  funext i
  have htb : (∑ k : Fin n, (x k).toNat * 2 ^ k.val).testBit i.val =
      (∑ k : Fin n, (y k).toNat * 2 ^ k.val).testBit i.val := congrArg (·.testBit i.val) hsum
  rw [testBit_sum_strictMono (fun k : Fin n => k.val) (fun a b h => h) x i.val,
    testBit_sum_strictMono (fun k : Fin n => k.val) (fun a b h => h) y i.val] at htb
  split_ifs at htb with hex
  · exact (Fin.ext hex.choose_spec : hex.choose = i) ▸ htb
  · exact absurd ⟨i, rfl⟩ hex

theorem incBits_eq_xor_prefix (n : ℕ) (x : BitString n) :
    (∀ j : Fin n, incBits n x j.castSucc =
      (x j ^^ decide (∀ k : Fin n, k.val < j.val → x k = true))) ∧
    incBits n x (Fin.last n) = decide (∀ k : Fin n, x k = true) := by
  induction n with
  | zero =>
    refine ⟨fun j => j.elim0, by simp [incBits]⟩
  | succ n ih =>
    have hsplit (z : BitString (n + 1)) :
        1 + ∑ i : Fin (n + 1), (z i).toNat * 2 ^ i.val =
          (1 + ∑ i : Fin n, (z i.castSucc).toNat * 2 ^ i.val) +
            (z (Fin.last n)).toNat * 2 ^ n := by
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp [add_assoc]
    have hlt_init (z : BitString n) : 1 + ∑ i : Fin n, (z i).toNat * 2 ^ i.val ≤ 2 ^ n := by
      have hsum : ∑ i : Fin n, (z i).toNat * 2 ^ i.val ≤ ∑ i : Fin n, 2 ^ i.val :=
        Finset.sum_le_sum fun i _ => by cases z i <;> simp
      have hgeom := sum_two_pow_fin n
      omega
    have hall_iff (z : BitString n) :
        1 + ∑ i : Fin n, (z i).toNat * 2 ^ i.val = 2 ^ n ↔ ∀ k : Fin n, z k = true := by
      have hgeom := sum_two_pow_fin n
      constructor
      · intro heq k
        by_contra hne
        have hfk : z k = false := Bool.eq_false_iff.mpr hne
        have hdecomp : ∑ i : Fin n, (z i).toNat * 2 ^ i.val + 2 ^ k.val ≤
            ∑ i : Fin n, 2 ^ i.val := by
          have hmem : k ∈ Finset.univ := Finset.mem_univ k
          have h1 := Finset.add_sum_erase Finset.univ (fun i => (z i).toNat * 2 ^ i.val) hmem
          have h2 := Finset.add_sum_erase Finset.univ (fun i => 2 ^ i.val) hmem
          have hle2 : ∑ i ∈ Finset.univ.erase k, (z i).toNat * 2 ^ i.val ≤
              ∑ i ∈ Finset.univ.erase k, 2 ^ i.val :=
            Finset.sum_le_sum fun i _ => by cases z i <;> simp
          rw [hfk, Bool.toNat_false, zero_mul, zero_add] at h1
          linarith
        have hpos := Nat.two_pow_pos k.val
        omega
      · intro hall
        have hsum : ∑ i : Fin n, (z i).toNat * 2 ^ i.val = ∑ i : Fin n, 2 ^ i.val :=
          Finset.sum_congr rfl fun i _ => by simp [hall i]
        omega
    let x0 : BitString n := fun i => x i.castSucc
    obtain ⟨ih1, ih2⟩ := ih x0
    constructor
    · intro j
      cases j using Fin.lastCases with
      | last =>
        unfold incBits
        rw [hsplit x, Fin.val_castSucc, Fin.val_last]
        by_cases hall : ∀ k : Fin n, x0 k = true
        · have heq : 1 + ∑ i : Fin n, (x i.castSucc).toNat * 2 ^ i.val = 2 ^ n :=
            (hall_iff x0).mpr hall
          rw [heq]
          have hdec : decide (∀ k : Fin (n + 1), k.val < n → x k = true) = true := by
            rw [decide_eq_true_iff]
            intro k hk
            exact hall ⟨k.val, hk⟩
          rw [hdec, testBit_eq_div_testBit_zero]
          have hdiv : (2 ^ n + (x (Fin.last n)).toNat * 2 ^ n) / 2 ^ n =
              1 + (x (Fin.last n)).toNat := by
            rw [← one_add_mul, mul_comm (1 + (x (Fin.last n)).toNat) (2 ^ n),
              Nat.mul_div_cancel_left _ (Nat.two_pow_pos n)]
          rw [hdiv, Nat.testBit_zero]
          cases x (Fin.last n) <;> simp
        · have hlt : 1 + ∑ i : Fin n, (x i.castSucc).toNat * 2 ^ i.val < 2 ^ n := by
            have h1 := hlt_init x0
            have hne := (hall_iff x0).not.mpr hall
            dsimp only [x0] at h1 hne
            omega
          have hdec : decide (∀ k : Fin (n + 1), k.val < n → x k = true) = false := by
            rw [decide_eq_false_iff_not]
            intro h
            exact hall fun k => h k.castSucc k.isLt
          rw [hdec, Bool.xor_false, testBit_eq_div_testBit_zero]
          have hdiv : ((1 + ∑ i : Fin n, (x i.castSucc).toNat * 2 ^ i.val) +
              (x (Fin.last n)).toNat * 2 ^ n) / 2 ^ n = (x (Fin.last n)).toNat := by
            rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt, Nat.zero_add]
          rw [hdiv, Nat.testBit_zero]
          cases x (Fin.last n) <;> simp
      | cast j =>
        have htb : (1 + ∑ i : Fin (n + 1), (x i).toNat * 2 ^ i.val).testBit j.val =
            (1 + ∑ i : Fin n, (x0 i).toNat * 2 ^ i.val).testBit j.val := by
          have hrhs := testBit_eq_div_testBit_zero (1 + ∑ i : Fin n, (x0 i).toNat * 2 ^ i.val) j.val
          rw [hsplit x, testBit_eq_div_testBit_zero, hrhs]
          have hdvd : 2 ^ (j.val + 1) ∣ (x (Fin.last n)).toNat * 2 ^ n :=
            dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 j.isLt) _
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ j.val) (2 * q),
            Nat.add_mul_div_right _ _ (Nat.two_pow_pos j.val)]
          simp only [Nat.testBit_zero, Nat.add_mul_mod_self_left, x0]
        have heq := (ih1 j).symm.trans htb.symm
        change (1 + ∑ i : Fin (n + 1), (x i).toNat * 2 ^ i.val).testBit
          j.castSucc.castSucc.val = _
        rw [Fin.val_castSucc, Fin.val_castSucc, ← heq]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_iff]
        exact ⟨fun h k hk => h ⟨k.val, hk.trans j.isLt⟩ hk, fun h k hk => h k.castSucc hk⟩
    · unfold incBits
      rw [hsplit x, Fin.val_last]
      by_cases hall : ∀ k : Fin n, x0 k = true
      · have heq : 1 + ∑ i : Fin n, (x i.castSucc).toNat * 2 ^ i.val = 2 ^ n :=
          (hall_iff x0).mpr hall
        rw [heq]
        have hdec : decide (∀ k : Fin (n + 1), x k = true) = x (Fin.last n) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_iff]
          constructor
          · intro h; exact h (Fin.last n)
          · intro hx k
            cases k using Fin.lastCases with
            | last => exact hx
            | cast k => exact hall k
        rw [hdec, testBit_eq_div_testBit_zero]
        cases x (Fin.last n)
        · simp [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_succ_self n))]
        · have heq2 : 2 ^ n + 1 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_two]; omega
          rw [Bool.toNat_true, heq2, Nat.div_self (Nat.two_pow_pos (n + 1))]
          rfl
      · have hlt : 1 + ∑ i : Fin n, (x i.castSucc).toNat * 2 ^ i.val < 2 ^ n := by
          have h1 := hlt_init x0
          have hne := (hall_iff x0).not.mpr hall
          dsimp only [x0] at h1 hne
          omega
        have htot : (1 + ∑ i : Fin n, (x i.castSucc).toNat * 2 ^ i.val) +
            (x (Fin.last n)).toNat * 2 ^ n < 2 ^ (n + 1) := by
          rw [pow_succ, Nat.mul_two]
          cases x (Fin.last n) <;> simp <;> omega
        rw [Nat.testBit_eq_false_of_lt htot]
        symm
        rw [decide_eq_false_iff_not]
        intro h
        exact hall fun k => h k.castSucc

theorem incBits_insertNth_true {n : ℕ} (i : Fin (n + 1)) (x : BitString n) (j : Fin (n + 1)) :
    incBits (n + 1) (Fin.insertNth i true x) (i.castSucc.succAbove j) = incBits n x j := by
  have h1 := incBits_eq_xor_prefix (n + 1) (Fin.insertNth i true x)
  have h2 := incBits_eq_xor_prefix n x
  cases j using Fin.lastCases with
  | last =>
    have hsucc : i.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
      unfold Fin.succAbove
      split_ifs with h
      · exact Fin.ext (by simp [Fin.lt_def] at h; omega)
      · rfl
    rw [hsucc, h1.2, h2.2]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff]
    constructor
    · intro h k
      have hk := h (i.succAbove k)
      rwa [Fin.insertNth_apply_succAbove] at hk
    · intro h k
      cases k using Fin.succAboveCases i with
      | x => simp
      | p k => simpa using h k
  | cast j =>
    let j' : Fin (n + 1) := i.succAbove j
    have hsucc : i.castSucc.succAbove j.castSucc = j'.castSucc := by
      ext
      dsimp [j', Fin.succAbove]
      split_ifs <;> simp_all
    rw [hsucc, h1.1 j', h2.1 j]
    congr 1
    · simp [j']
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_iff]
      constructor
      · intro h k hk
        have hklt : (i.succAbove k).val < j'.val := by
          dsimp [j']
          rcases lt_or_ge k.val i.val with hki | hki
          · rw [Fin.succAbove_of_castSucc_lt i k (by simpa [Fin.lt_def] using hki)]
            rcases lt_or_ge j.val i.val with hji | hji
            · rw [Fin.succAbove_of_castSucc_lt i j (by simpa [Fin.lt_def] using hji)]
              exact hk
            · rw [Fin.succAbove_of_le_castSucc i j (by simpa [Fin.le_def] using hji)]
              simp; omega
          · rw [Fin.succAbove_of_le_castSucc i k (by simpa [Fin.le_def] using hki)]
            rcases lt_or_ge j.val i.val with hji | hji
            · omega
            · rw [Fin.succAbove_of_le_castSucc i j (by simpa [Fin.le_def] using hji)]
              simp; omega
        have := h (i.succAbove k) hklt
        simpa using this
      · intro h k hk
        cases k using Fin.succAboveCases i with
        | x => simp
        | p k =>
          have hklt : k.val < j.val := by
            dsimp [j'] at hk
            rcases lt_or_ge k.val i.val with hki | hki <;>
              rcases lt_or_ge j.val i.val with hji | hji
            · rw [Fin.succAbove_of_castSucc_lt i k (by simpa [Fin.lt_def] using hki),
                Fin.succAbove_of_castSucc_lt i j (by simpa [Fin.lt_def] using hji)] at hk
              exact hk
            · omega
            · rw [Fin.succAbove_of_le_castSucc i k (by simpa [Fin.le_def] using hki),
                Fin.succAbove_of_castSucc_lt i j (by simpa [Fin.lt_def] using hji)] at hk
              simp at hk; omega
            · rw [Fin.succAbove_of_le_castSucc i k (by simpa [Fin.le_def] using hki),
                Fin.succAbove_of_le_castSucc i j (by simpa [Fin.le_def] using hji)] at hk
              simp at hk; omega
          simpa using h k hklt

/-! ### Public Characterization Equations -/

theorem fullBoolInterpretation_fn (f : (Fin 2 → Bool) → Bool) (v : Fin 2 → Bool) :
    fullBoolInterpretation (.fn f) v = f v := rfl

theorem line_eval_fullBool_fn {n g : ℕ} (f : (Fin 2 → Bool) → Bool)
    (wires : Fin 2 → Wire n g) (inputs : Fin n → Bool) (gates : Fin g → Bool) :
    Line.eval (σ := fullSignature 2 Bool) ⟨.fn f, wires⟩ fullBoolInterpretation inputs gates =
      f (Wire.elim inputs gates ∘ wires) := rfl

theorem fullBoolInterpretation_con (b : Bool) (v : Fin 0 → Bool) :
    fullBoolInterpretation (.con b) v = b := rfl

theorem fullCircuitSize_eq {n m : ℕ} (f : BitString n → BitString m) :
    fullCircuitSize f = complexity fullBoolInterpretation f := rfl

theorem weightedSum_eq {n : ℕ} (s : Fin n → ℕ) (x : BitString n) :
    weightedSum s x = ∑ i : Fin n, (x i).toNat * 2 ^ s i := rfl

theorem outCount_eq {n : ℕ} (s : Fin n → ℕ) :
    outCount s = (activePositions s).card := rfl

theorem outSig_eq {n : ℕ} (s : Fin n → ℕ) :
    outSig s = (activePositions s).orderEmbOfFin rfl := rfl

theorem bitAdd_apply {n : ℕ} (s : Fin n → ℕ) (x : BitString n) (j : Fin (outCount s)) :
    bitAdd s x j = (weightedSum s x).testBit (outSig s j) := rfl

theorem sumBits_apply (n : ℕ) (x : BitString n) (j : Fin (Nat.clog 2 (n + 1))) :
    sumBits n x j = (∑ i : Fin n, (x i).toNat).testBit j.val := rfl

theorem addBits_apply (n : ℕ) (x : BitString (n + n)) (j : Fin (n + 1)) :
    addBits n x j =
      ((∑ i : Fin n, (x (Fin.castAdd n i)).toNat * 2 ^ i.val) +
       (∑ i : Fin n, (x (Fin.natAdd n i)).toNat * 2 ^ i.val)).testBit j.val := rfl

theorem multBits_apply (n : ℕ) (x : BitString (n + n)) (j : Fin (n + n)) :
    multBits n x j =
      ((∑ i : Fin n, (x (Fin.castAdd n i)).toNat * 2 ^ i.val) *
       (∑ i : Fin n, (x (Fin.natAdd n i)).toNat * 2 ^ i.val)).testBit j.val := rfl

theorem incBits_apply (n : ℕ) (x : BitString n) (j : Fin (n + 1)) :
    incBits n x j = (1 + ∑ i : Fin n, (x i).toNat * 2 ^ i.val).testBit j.val := rfl

theorem addBitSig_zero (n : ℕ) : addBitSig n 0 = 0 := rfl

theorem addBitSig_succ (n : ℕ) (i : Fin n) : addBitSig n i.succ = i.val := rfl

end Papers.lipics_stacs_2026_46
