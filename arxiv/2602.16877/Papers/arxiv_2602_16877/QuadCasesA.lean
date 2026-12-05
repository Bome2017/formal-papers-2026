module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16877.QuadReductions
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Bound Case Analysis: `(2, 2)`, `(3, 3)`, and `(2, 4)`

Formalizes Subsections 5.1, 5.2, and 5.3 of `sec/5_case.tex`: for any ordered non-overlapping
quadratic configuration `c : QuadConfig r` of rank $r \ge 48$ and positive dimension $\Delta > 0$,
none of the near-quotient pairs $(n_1, n_2) \in \{(2, 2), (3, 3), (2, 4)\}$ with $|c_i| \le n_i$
can satisfy $\Delta \le r/3 - 12$; in every case $3 \Delta > r - 36$.

## Main declarations

* `Papers.arxiv_2602_16877.quadCases_two_two`: Subsection 5.1, $(n_1, n_2) = (2, 2)$.
* `Papers.arxiv_2602_16877.quadCases_three_three`: Subsection 5.2, $(n_1, n_2) = (3, 3)$.
* `Papers.arxiv_2602_16877.quadCases_two_four`: Subsection 5.3, $(n_1, n_2) = (2, 4)$.

## Source correspondence

* `sec/5_case.tex` (Subsections 5.1, 5.2, 5.3, lines 1–214); formalized against
  `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None (minor intermediate arithmetic typos in the prose proofs of Section 5 do not affect any
theorem statement; exact achievable column dimensions are verified in Lean below).
-/

public section

namespace Papers.arxiv_2602_16877

/-! ### Private sorting, prefix-classification, and dominance-frontier helpers -/

private theorem sort_ge_eq_of_pairwise {s : Multiset ℕ} {l : List ℕ}
    (hl : l.Pairwise (· ≥ ·)) (hcoe : (l : Multiset ℕ) = s) : s.sort (· ≥ ·) = l :=
  (Multiset.coe_eq_coe.mp ((Multiset.sort_eq s (· ≥ ·)).trans hcoe.symm)).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) (Multiset.pairwise_sort s (· ≥ ·)) hl

private theorem list_sum_le_length_mul {l : List ℕ} {q : ℕ} (hl : ∀ x ∈ l, x ≤ q) :
    l.sum ≤ l.length * q := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht := ih fun x hx => hl x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem list_eq_replicate_of_sum_eq {q : ℕ} :
    ∀ (u : List ℕ), (∀ x ∈ u, x ≤ q) → u.sum = u.length * q →
      u = List.replicate u.length q
  | [], _, _ => rfl
  | a :: t, hle, hsum => by
    have ha : a ≤ q := hle a (by simp)
    have ht_le : ∀ x ∈ t, x ≤ q := fun x hx => hle x (by simp [hx])
    have ht_sum : t.sum ≤ t.length * q := list_sum_le_length_mul ht_le
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at hsum
    have ha_eq : a = q := by omega
    rw [ha_eq, List.length_cons, List.replicate_succ]
    exact congrArg (q :: ·) (list_eq_replicate_of_sum_eq t ht_le (by omega))

private theorem list_eq_replicate_append_sub_one {q : ℕ} (hq : 2 ≤ q) :
    ∀ (u : List ℕ), u.Pairwise (· ≥ ·) → (∀ x ∈ u, x ≤ q) →
      u.sum + 1 = u.length * q →
      u = List.replicate (u.length - 1) q ++ [q - 1]
  | [], _, _, hsum => by simp at hsum
  | [a], _, _, hsum => by
    simp only [List.sum_singleton, List.length_singleton, one_mul, Nat.sub_self,
      List.replicate_zero, List.nil_append] at hsum ⊢
    exact congrArg (fun x => [x]) (by omega)
  | a :: b :: t, hpw, hle, hsum => by
    have hpw_a := List.pairwise_cons.mp hpw
    have hab : b ≤ a := hpw_a.1 b (by simp)
    have ha : a ≤ q := hle a (by simp)
    have ht_le : ∀ x ∈ t, x ≤ q := fun x hx => hle x (by simp [hx])
    have ht_sum : t.sum ≤ t.length * q := list_sum_le_length_mul ht_le
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at hsum
    have ha_eq : a = q := by omega
    have hbt_sum : (b :: t).sum + 1 = (b :: t).length * q := by
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]; omega
    have hrec := list_eq_replicate_append_sub_one hq (b :: t) hpw_a.2
      (fun x hx => hle x (by simp [hx])) hbt_sum
    conv_lhs => rw [ha_eq, hrec]
    simp only [List.length_cons, Nat.add_sub_cancel, List.replicate_succ, List.cons_append]

private theorem list_eq_replicate_append_sub_two {q : ℕ} (hq : 3 ≤ q) :
    ∀ (u : List ℕ), 2 ≤ u.length → u.Pairwise (· ≥ ·) → (∀ x ∈ u, x ≤ q) →
      u.sum + 2 = u.length * q →
      u = List.replicate (u.length - 1) q ++ [q - 2] ∨
        u = List.replicate (u.length - 2) q ++ [q - 1, q - 1]
  | [], hlen, _, _, _ => by simp at hlen
  | [_], hlen, _, _, _ => by simp at hlen
  | [a, b], _, hpw, hle, hsum => by
    have hab : b ≤ a := (List.pairwise_cons.mp hpw).1 b (by simp)
    have ha : a ≤ q := hle a (by simp)
    have hb : b ≤ q := hle b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hsum
    rcases (by omega : (a = q ∧ b = q - 2) ∨ (a = q - 1 ∧ b = q - 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; simp
    · right; simp
  | a :: b :: c :: t, _, hpw, hle, hsum => by
    have hpw_a := List.pairwise_cons.mp hpw
    have hab : b ≤ a := hpw_a.1 b (by simp)
    have hac : c ≤ a := hpw_a.1 c (by simp)
    have ha : a ≤ q := hle a (by simp)
    have ht_le : ∀ x ∈ t, x ≤ q := fun x hx => hle x (by simp [hx])
    have ht_sum : t.sum ≤ t.length * q := list_sum_le_length_mul ht_le
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at hsum
    have ha_eq : a = q := by omega
    have hbct_sum : (b :: c :: t).sum + 2 = (b :: c :: t).length * q := by
      simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]; omega
    have hrec := list_eq_replicate_append_sub_two hq (b :: c :: t) (by simp) hpw_a.2
      (fun x hx => hle x (by simp [hx])) hbct_sum
    rcases hrec with h1 | h2
    · left
      conv_lhs => rw [ha_eq, h1]
      simp only [List.length_cons, Nat.add_sub_cancel, List.replicate_succ, List.cons_append]
    · right
      conv_lhs => rw [ha_eq, h2]
      have hlen : t.length + 1 + 1 + 1 - 2 = (t.length + 1 + 1 - 2) + 1 := by omega
      simp only [List.length_cons, hlen, List.replicate_succ, List.cons_append]

private theorem pos_list_sum_eq_zero {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 0) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a t => have := hpos a (by simp); simp at hsum; omega

private theorem pos_list_sum_eq_one {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 1) :
    l = [1] := by
  cases l with
  | nil => simp at hsum
  | cons a t =>
    have ha := hpos a (by simp)
    simp only [List.sum_cons] at hsum
    have ht := pos_list_sum_eq_zero (l := t) (fun x hx => hpos x (by simp [hx])) (by omega)
    subst ht; exact congrArg (fun x => [x]) (by omega)

private theorem pos_list_sum_eq_two {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 2) :
    l = [2] ∨ l = [1, 1] := by
  cases l with
  | nil => simp at hsum
  | cons a t =>
    have ha := hpos a (by simp)
    simp only [List.sum_cons] at hsum
    cases t with
    | nil =>
      simp only [List.sum_nil, add_zero] at hsum
      left; exact congrArg (fun x => [x]) (by omega)
    | cons b u =>
      have hb := hpos b (by simp)
      simp only [List.sum_cons] at hsum
      have hu := pos_list_sum_eq_zero (l := u) (fun x hx => hpos x (by simp [hx])) (by omega)
      subst hu; right; simp [show a = 1 by omega, show b = 1 by omega]

private theorem parts_eq_of_take_drop {r k : ℕ} {p : Nat.Partition r} {u v : List ℕ}
    (htk : (p.parts.sort (· ≥ ·)).take k = u) (hdr : (p.parts.sort (· ≥ ·)).drop k = v) :
    p.parts = (u : Multiset ℕ) + (v : Multiset ℕ) := by
  rw [← Multiset.sort_eq p.parts (· ≥ ·), ← List.take_append_drop k (p.parts.sort (· ≥ ·)),
    htk, hdr, Multiset.coe_add]

private theorem drop_parts_pos {r : ℕ} (p : Nat.Partition r) (k : ℕ) :
    ∀ x ∈ (p.parts.sort (· ≥ ·)).drop k, 0 < x :=
  fun _ hx => p.parts_pos ((Multiset.mem_sort _).mp (List.mem_of_mem_drop hx))

private theorem sort_take_sum_le {r q : ℕ} (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q)
    (k : ℕ) : ((p.parts.sort (· ≥ ·)).take k).sum ≤ k * q :=
  (list_sum_le_length_mul fun x hx => hp x ((Multiset.mem_sort _).mp (List.mem_of_mem_take hx)))
    |>.trans (Nat.mul_le_mul_right q (List.length_take_le k _))

private theorem sort_take_basics {r q : ℕ} (k : ℕ) (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) (hgt : k * q < ((p.parts.sort (· ≥ ·)).take k).sum + q) :
    ((p.parts.sort (· ≥ ·)).take k).length = k ∧
      ((p.parts.sort (· ≥ ·)).take k).Pairwise (· ≥ ·) ∧
      (∀ x ∈ (p.parts.sort (· ≥ ·)).take k, x ≤ q) ∧
      ((p.parts.sort (· ≥ ·)).drop k).sum = r - ((p.parts.sort (· ≥ ·)).take k).sum := by
  set l := p.parts.sort (· ≥ ·)
  have hmem : ∀ x ∈ l.take k, x ≤ q :=
    fun x hx => hp x ((Multiset.mem_sort _).mp (List.mem_of_mem_take hx))
  have htk_le : (l.take k).sum ≤ (l.take k).length * q := list_sum_le_length_mul hmem
  have hlen_le : (l.take k).length ≤ k := List.length_take_le k l
  have hlen_eq : (l.take k).length = k := by
    by_contra hne
    have : (l.take k).length + 1 ≤ k := by omega
    nlinarith
  have hpw : (l.take k).Pairwise (· ≥ ·) :=
    (Multiset.pairwise_sort p.parts (· ≥ ·)).sublist (List.take_sublist k l)
  have hdrop : (l.drop k).sum = r - (l.take k).sum := by
    have := congrArg List.sum (List.take_append_drop k l)
    rw [List.sum_append, Nat.Partition.sum_sort_parts p] at this; omega
  exact ⟨hlen_eq, hpw, hmem, hdrop⟩

private theorem sort_take_replicate_of_sum_ge {r q : ℕ} (k : ℕ) (hq : 0 < q) (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) (hge : k * q ≤ ((p.parts.sort (· ≥ ·)).take k).sum) :
    (p.parts.sort (· ≥ ·)).take k = List.replicate k q ∧
      ((p.parts.sort (· ≥ ·)).drop k).sum = r - k * q := by
  obtain ⟨hlen_eq, _, hmem, hdrop⟩ := sort_take_basics k p hp (by omega)
  have htk_sum : ((p.parts.sort (· ≥ ·)).take k).sum = k * q :=
    le_antisymm (sort_take_sum_le p hp k) hge
  have hrep := list_eq_replicate_of_sum_eq _ hmem (by rw [hlen_eq, htk_sum])
  rw [hlen_eq] at hrep
  exact ⟨hrep, by omega⟩

private theorem sort_take_sub_one_of_sum_eq {r q : ℕ} (k : ℕ) (hq : 2 ≤ q) (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) (hsum : ((p.parts.sort (· ≥ ·)).take k).sum + 1 = k * q) :
    (p.parts.sort (· ≥ ·)).take k = List.replicate (k - 1) q ++ [q - 1] ∧
      ((p.parts.sort (· ≥ ·)).drop k).sum = r - (k * q - 1) := by
  obtain ⟨hlen_eq, hpw, hmem, hdrop⟩ := sort_take_basics k p hp (by omega)
  have htk := list_eq_replicate_append_sub_one hq _ hpw hmem (by rw [hlen_eq]; exact hsum)
  rw [hlen_eq] at htk
  exact ⟨htk, by omega⟩

private theorem sort_take_sub_two_of_sum_eq {r q : ℕ} (k : ℕ) (hq : 3 ≤ q) (hk : 2 ≤ k)
    (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q)
    (hsum : ((p.parts.sort (· ≥ ·)).take k).sum + 2 = k * q) :
    ((p.parts.sort (· ≥ ·)).take k = List.replicate (k - 1) q ++ [q - 2] ∨
      (p.parts.sort (· ≥ ·)).take k = List.replicate (k - 2) q ++ [q - 1, q - 1]) ∧
      ((p.parts.sort (· ≥ ·)).drop k).sum = r - (k * q - 2) := by
  obtain ⟨hlen_eq, hpw, hmem, hdrop⟩ := sort_take_basics k p hp (by omega)
  have htk := list_eq_replicate_append_sub_two hq _ (by omega) hpw hmem
    (by rw [hlen_eq]; exact hsum)
  rw [hlen_eq] at htk
  exact ⟨htk, by omega⟩

private theorem achievableColDim_self {r : ℕ} (ε : ℤˣ) (q : ℕ) (col : QuadColumn r) :
    AchievableColDim ε q col.toPartition (col.dim ε q) :=
  (achievableColDim_iff ε q col.toPartition (col.dim ε q)).mpr ⟨col, rfl, rfl⟩

private theorem filter_replicate_append {k q : ℕ} (hq : 0 < q) (l : List ℕ)
    {s : Multiset ℕ} (hs : (l.filter (· ≠ 0) : Multiset ℕ) = s) :
    ((List.replicate k q ++ l).filter (· ≠ 0) : Multiset ℕ) = Multiset.replicate k q + s := by
  rw [List.filter_append, ← Multiset.coe_add,
    List.filter_eq_self.mpr fun x hx => by simpa [List.eq_of_mem_replicate hx] using hq.ne',
    Multiset.coe_replicate, hs]

private def frontierPart (r m q a b : ℕ) (hb0 : 0 < b) (hba : b ≤ a) (haq : a ≤ q)
    (hsum : m * q + a + b = r) : Nat.Partition r where
  parts := Multiset.replicate m q + {a, b}
  parts_pos := fun {x} hx => by
    rcases Multiset.mem_add.mp hx with h1 | h2
    · rw [(Multiset.mem_replicate.mp h1).2]; omega
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
      rcases h2 with rfl | rfl <;> omega
  parts_sum := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega

private theorem frontierPart_sort_parts (r m q a b : ℕ) (hb0 : 0 < b) (hba : b ≤ a) (haq : a ≤ q)
    (hsum : m * q + a + b = r) :
    (frontierPart r m q a b hb0 hba haq hsum).parts.sort (· ≥ ·) =
      List.replicate m q ++ [a, b] := by
  refine sort_ge_eq_of_pairwise ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), by simp [hba], fun x hx y hy => ?_⟩
    rw [(List.mem_replicate.mp hx).2]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> omega
  · change ((List.replicate m q ++ [a, b] : List ℕ) : Multiset ℕ) =
      Multiset.replicate m q + {a, b}
    rw [← Multiset.coe_add, Multiset.coe_replicate]; rfl

private theorem frontierPart_dominates {r m q a b : ℕ} (hb0 : 0 < b) (hba : b ≤ a) (haq : a ≤ q)
    (hsum : m * q + a + b = r) (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q)
    (htake : ((p.parts.sort (· ≥ ·)).take (m + 1)).sum ≤ m * q + a) :
    (frontierPart r m q a b hb0 hba haq hsum).Dominates p := by
  rw [Nat.Partition.dominates_iff]
  intro k
  rw [frontierPart_sort_parts]
  set l := p.parts.sort (· ≥ ·)
  have hl_sum : l.sum = r := Nat.Partition.sum_sort_parts p
  by_cases hk1 : k ≤ m
  · rw [List.take_append_of_le_length (by simp [hk1]), List.take_replicate, Nat.min_eq_left hk1,
      List.sum_replicate, smul_eq_mul]
    exact sort_take_sum_le p hp k
  · by_cases hk2 : m + 2 ≤ k
    · have hlen : (List.replicate m q ++ [a, b]).length ≤ k := by simp; omega
      rw [List.take_of_length_le hlen, List.sum_append, List.sum_replicate, smul_eq_mul]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      have : (l.take k).sum ≤ l.sum :=
        (List.take_sublist k l).sum_le_sum fun _ _ => Nat.zero_le _
      omega
    · have hkm : k = m + 1 := by omega
      subst hkm
      have htk : (List.replicate m q ++ [a, b]).take (m + 1) = List.replicate m q ++ [a] := by
        rw [List.take_append, List.length_replicate,
          List.take_of_length_le (by rw [List.length_replicate]; omega),
          show m + 1 - m = 1 by omega]
        rfl
      rw [htk, List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton]
      exact htake

private theorem colDim_ge_of_take_sum_le_odd {r q n a b : ℕ} {ε : ℤˣ} (col : QuadColumn r)
    (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) (hb0 : 0 < b) (hba : b ≤ a) (haq : a ≤ q)
    (hsum : (2 * n + 1) * q + a + b = r)
    (htake : ((col.toPartition.parts.sort (· ≥ ·)).take (2 * n + 2)).sum ≤
      (2 * n + 1) * q + a) :
    ((a * (q - a) + b * (q - b) : ℕ) : ℤ) - ((a : ℤ) - (b : ℤ)) ≤ col.dim ε q := by
  have hdom := frontierPart_dominates hb0 hba haq hsum col.toPartition hp htake
  obtain ⟨col', hcol', hle⟩ := exists_quadColumn_le_of_dominates (q := q) (ε := ε) hdom col rfl
  have hach : AchievableColDim ε q (frontierPart r (2 * n + 1) q a b hb0 hba haq hsum)
      (col'.dim ε q) := hcol' ▸ achievableColDim_self ε q col'
  rw [achievableColDim_odd_q_pair (n := n) hb0 hba haq rfl] at hach
  rcases hach with h | h <;> omega

/-! ### Non-negativity, minimal-column-dimension, and small-tail helpers -/

private theorem colDim_ge_of_even_nearQuot {r : ℕ} (c : QuadConfig r) (i : Fin 3)
    (hev : Even (nearQuot r (c.q i))) :
    |nearRem r (c.q i)| * ((c.q i : ℤ) - |nearRem r (c.q i)|) - (c.q i : ℤ) +
      |nearRem r (c.q i)| ≤ c.colDim i := by
  have h := quadMinColDim_le_colDim (c.q_pos i) c.eps (c.col i) (c.part_le i)
  rw [quadMinColDim_eq_nearRem (c.q_pos i), ite_eq_left_iff.mpr fun hn => (hn hev).elim,
    ← QuadConfig.colDim_def] at h
  exact h

private theorem colDim_ge_of_odd_nearQuot {r : ℕ} (c : QuadConfig r) (i : Fin 3)
    (hod : Odd (nearQuot r (c.q i))) :
    |nearRem r (c.q i)| * ((c.q i : ℤ) - |nearRem r (c.q i)|) - |nearRem r (c.q i)| ≤
      c.colDim i := by
  have h := quadMinColDim_le_colDim (c.q_pos i) c.eps (c.col i) (c.part_le i)
  rw [quadMinColDim_eq_nearRem (c.q_pos i),
    ite_eq_right_iff.mpr fun hn => (Nat.not_even_iff_odd.mpr hod hn).elim,
    ← QuadConfig.colDim_def] at h
  exact h

private theorem colDim_ge_of_even_div_mod {r : ℕ} (c : QuadConfig r) (i : Fin 3) {k m : ℕ}
    (hk : k % 2 = 0) (hm : m < c.q i) (h : r = k * c.q i + m) :
    (m : ℤ) * ((c.q i : ℤ) - (m : ℤ)) - (c.q i : ℤ) + (m : ℤ) ≤ c.colDim i := by
  have hq : 0 < c.q i := c.q_pos i
  have hdiv : r / c.q i = k := by
    conv_lhs => arg 1; rw [h]
    rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hm, add_zero]
  have hmod : r % c.q i = m := by
    conv_lhs => arg 1; rw [h]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hle := quadMinColDim_le_colDim hq c.eps (c.col i) (c.part_le i)
  rw [quadMinColDim_def, hdiv, hmod, hk, ite_eq_left_iff.mpr (fun hn => (hn rfl).elim),
    ← QuadConfig.colDim_def] at hle
  exact hle

private theorem colDim_nonneg_of_ne_even_mul {r q : ℕ} (hq : 0 < q) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q)
    (hne : ∀ u : ℕ, 2 * u * q ≠ r) : 0 ≤ col.dim ε q := by
  by_contra hlt
  obtain ⟨hdvd, ⟨u, hu⟩, _, _⟩ := neg_colDim_imp hq ε col hp (lt_of_not_ge hlt)
  exact hne u (by rw [show 2 * u = r / q by omega]; exact Nat.div_mul_cancel hdvd)

private theorem colDim_neg_four_mul {r : ℕ} (c : QuadConfig r) (i : Fin 3)
    (hlo : 2 * c.q i < r) (hhi : r < 6 * c.q i) (hneg : c.colDim i < 0) :
    4 * c.q i = r ∧ c.colDim i = -(c.q i : ℤ) := by
  rw [QuadConfig.colDim_def] at hneg ⊢
  obtain ⟨hdvd, ⟨u, hu⟩, _, hdim⟩ := neg_colDim_imp (c.q_pos i) c.eps (c.col i) (c.part_le i) hneg
  have hmul : 2 * u * c.q i = r := by
    rw [show 2 * u = r / c.q i by omega]; exact Nat.div_mul_cancel hdvd
  have hu2 : u = 2 := by
    by_contra hne
    rcases (by omega : u ≤ 1 ∨ 3 ≤ u) with h1 | h3
    · have : 2 * u * c.q i ≤ 2 * c.q i := Nat.mul_le_mul_right _ (by omega); omega
    · have : 6 * c.q i ≤ 2 * u * c.q i := Nat.mul_le_mul_right _ (by omega); omega
  subst hu2
  exact ⟨by linarith, hdim⟩

private theorem colDim_abs_le_one_of_q_one {r : ℕ} (ε : ℤˣ) (col : QuadColumn r)
    (hp : ∀ x ∈ col.toPartition.parts, x ≤ 1) :
    -1 ≤ col.dim ε 1 ∧ col.dim ε 1 ≤ 1 := by
  have hbox : col.boxDim 1 = 0 := by
    rw [col.boxDim_eq_columnBoxDim hp, columnBoxDim_eq_sum_mul_sub _ hp]
    have h0 : col.toPartition.parts.map (fun x => x * (1 - x)) =
        col.toPartition.parts.map (fun _ => 0) :=
      Multiset.map_congr rfl fun x hx => by
        have := col.toPartition.parts_pos hx; have := hp x hx
        rw [show x = 1 by omega]
    rw [h0]; simp
  have hlin := col.linCorr_bounds hp
  rw [QuadColumn.dim_def, hbox]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> omega

private theorem colDim_odd_q_only {r q n : ℕ} (hq : 0 < q) (ε : ℤˣ) (col : QuadColumn r)
    (hparts : col.toPartition.parts = Multiset.replicate (2 * n + 1) q) :
    col.dim ε q = 0 := by
  have hfl : ((List.replicate (2 * n + 1) q ++ []).filter (· ≠ 0) : Multiset ℕ) =
      col.toPartition.parts := by
    rw [filter_replicate_append (s := 0) hq [] (by simp), add_zero, hparts]
  have hbox := columnBoxDim_replicate_append (p := col.toPartition) (by simp) hfl
  have hach := achievableColDim_self ε q col
  rw [achievableColDim_odd_q (m := 0) (by simp) (by simp) rfl hfl, hbox] at hach
  obtain ⟨_, _, hd⟩ := hach
  simpa using hd

private theorem colDim_even_q_only {r q n : ℕ} (hn : 1 ≤ n) (hq : 0 < q) (ε : ℤˣ)
    (col : QuadColumn r) (hparts : col.toPartition.parts = Multiset.replicate (2 * n) q) :
    col.dim ε q = (q : ℤ) ∨ col.dim ε q = -(q : ℤ) := by
  have hfl : ((List.replicate (2 * n) q ++ [0]).filter (· ≠ 0) : Multiset ℕ) =
      col.toPartition.parts := by
    rw [filter_replicate_append (s := 0) hq [0] (by simp), add_zero, hparts]
  have hbox := columnBoxDim_replicate_append (p := col.toPartition) (by simp) hfl
  have hach := achievableColDim_self ε q col
  rw [achievableColDim_even_q (m := 0) hn (by simp) (by simp) rfl hfl, hbox] at hach
  obtain ⟨s0, _, hs0, _, hd⟩ := hach
  simp only [List.map_cons, List.map_nil, zero_mul, List.sum_cons, List.sum_nil, add_zero,
    Nat.cast_zero, List.getElem_cons_zero, sub_zero, Fin.sum_univ_zero] at hd
  rcases hs0 with rfl | rfl <;> [left; right] <;> linarith

private theorem colDim_odd_q_singleton {r q n a : ℕ} (ha0 : 0 < a) (haq : a ≤ q) (ε : ℤˣ)
    (col : QuadColumn r) (hparts : col.toPartition.parts = Multiset.replicate (2 * n + 1) q + {a}) :
    col.dim ε q = ((a * (q - a) : ℕ) : ℤ) + (a : ℤ) ∨
      col.dim ε q = ((a * (q - a) : ℕ) : ℤ) - (a : ℤ) := by
  have hfl : ((List.replicate (2 * n + 1) q ++ [a, 0]).filter (· ≠ 0) : Multiset ℕ) =
      col.toPartition.parts :=
    hparts ▸ filter_replicate_append (ha0.trans_le haq) [a, 0] (by simp [ha0.ne'])
  have hale : ∀ x ∈ ([a, 0] : List ℕ), x ≤ q := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hbox := columnBoxDim_replicate_append (p := col.toPartition) hale hfl
  have hach := achievableColDim_self ε q col
  rw [achievableColDim_odd_q (m := 1) (by simp) hale rfl hfl, hbox] at hach
  obtain ⟨s, hs, hd⟩ := hach
  simp only [List.map_cons, List.map_nil, zero_mul, List.sum_cons, List.sum_nil, add_zero,
    Fin.sum_univ_one, Fin.val_zero, mul_zero, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.cast_zero, sub_zero] at hd
  rcases hs 0 with h | h <;> rw [h] at hd <;> [left; right] <;> linarith

private theorem colDim_eq_zero_of_q_one_odd {r : ℕ} (hr : r % 2 = 1) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ 1) : col.dim ε 1 = 0 := by
  have hrep : col.toPartition.parts = Multiset.replicate (2 * (r / 2) + 1) 1 := by
    have hall : ∀ x ∈ col.toPartition.parts, x = 1 := fun x hx => by
      have := col.toPartition.parts_pos hx; have := hp x hx; omega
    have h1 := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
    have hsum := col.toPartition.parts_sum
    rw [h1, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    rw [hsum] at h1
    exact h1.trans (congrArg (fun m => Multiset.replicate m 1) (by omega))
  exact colDim_odd_q_only (by omega) ε col hrep

/-! ### Single-column dimension classifications for Section 5 -/

/-- For $r = (2n + 2) q + 1$ with $q \ge 3$, every column of width $q$ satisfies
$\Delta_i = 0$ or $\Delta_i \ge 2q - 2$. -/
private theorem colDim_even_mul_add_one {r q n : ℕ} (hq : 3 ≤ q)
    (hr : r = (2 * n + 2) * q + 1) (ε : ℤˣ) (col : QuadColumn r)
    (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q = 0 ∨ 2 * (q : ℤ) - 2 ≤ col.dim ε q := by
  have hk_mul : (2 * n + 1) * q + q = (2 * n + 2) * q := by ring
  by_cases htake :
      ((col.toPartition.parts.sort (· ≥ ·)).take (2 * n + 2)).sum ≤ (2 * n + 1) * q + (q - 1)
  · right
    have hbd := colDim_ge_of_take_sum_le_odd (n := n) (a := q - 1) (b := 2) (ε := ε) col hp
      (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 1) = 1 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] at hbd
    linarith
  · obtain ⟨htk, hdr_sum⟩ :=
      sort_take_replicate_of_sum_ge (2 * n + 2) (by omega) col.toPartition hp (by omega)
    have hdr := pos_list_sum_eq_one (drop_parts_pos col.toPartition (2 * n + 2)) (by omega)
    have hp_eq : col.toPartition.parts = Multiset.replicate (2 * (n + 1)) q + {1} := by
      rw [parts_eq_of_take_drop htk hdr, Multiset.coe_replicate, show 2 * n + 2 = 2 * (n + 1) by
        omega]; rfl
    have hach := achievableColDim_self ε q col
    rw [achievableColDim_even_q_singleton (n := n + 1) (k := 1) (by omega) (by omega)
      (by omega) hp_eq] at hach
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hach
    rcases hach with h | h <;> [right; left] <;> linarith

/-- For $r = (2n + 2) q - 1$ with $q \ge 3$, every column of width $q$ satisfies
$\Delta_i = 0$ or $\Delta_i \ge 2q - 2$. -/
private theorem colDim_even_mul_sub_one {r q n : ℕ} (hq : 3 ≤ q)
    (hr : r + 1 = (2 * n + 2) * q) (ε : ℤˣ) (col : QuadColumn r)
    (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q = 0 ∨ 2 * (q : ℤ) - 2 ≤ col.dim ε q := by
  have hk_mul : (2 * n + 1) * q + q = (2 * n + 2) * q := by ring
  by_cases htake :
      ((col.toPartition.parts.sort (· ≥ ·)).take (2 * n + 2)).sum ≤ (2 * n + 1) * q + (q - 2)
  · right
    have hbd := colDim_ge_of_take_sum_le_odd (n := n) (a := q - 2) (b := 1) (ε := ε) col hp
      (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 2) = 2 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] at hbd
    linarith
  · have htk_le_r : ((col.toPartition.parts.sort (· ≥ ·)).take (2 * n + 2)).sum ≤ r :=
      ((List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq
        (Nat.Partition.sum_sort_parts col.toPartition)
    obtain ⟨htk, hdr_sum⟩ :=
      sort_take_sub_one_of_sum_eq (2 * n + 2) (by omega) col.toPartition hp (by omega)
    have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition (2 * n + 2)) (by omega)
    have hp_eq : col.toPartition.parts = Multiset.replicate (2 * n + 1) q + {q - 1} := by
      rw [parts_eq_of_take_drop htk hdr, Multiset.coe_nil, add_zero, ← Multiset.coe_add,
        Multiset.coe_replicate, show 2 * n + 2 - 1 = 2 * n + 1 by omega]; rfl
    have hach := colDim_odd_q_singleton (n := n) (a := q - 1) (by omega) (by omega) ε col hp_eq
    rw [show q - (q - 1) = 1 by omega] at hach
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hach
    rcases hach with h | h <;> [right; left] <;> linarith

/-- For $r = (2n + 2) q + 2$ with $q \ge 4$, every column of width $q$ satisfies
$\Delta_i \le q$ or $\Delta_i \ge 3q - 6$. -/
private theorem colDim_even_mul_add_two {r q n : ℕ} (hq : 4 ≤ q)
    (hr : r = (2 * n + 2) * q + 2) (ε : ℤˣ) (col : QuadColumn r)
    (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q ≤ (q : ℤ) ∨ 3 * (q : ℤ) - 6 ≤ col.dim ε q := by
  have hk_mul : (2 * n + 1) * q + q = (2 * n + 2) * q := by ring
  by_cases htake :
      ((col.toPartition.parts.sort (· ≥ ·)).take (2 * n + 2)).sum ≤ (2 * n + 1) * q + (q - 1)
  · right
    have hbd := colDim_ge_of_take_sum_le_odd (n := n) (a := q - 1) (b := 3) (ε := ε) col hp
      (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 1) = 1 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 3 ≤ q)] at hbd
    linarith
  · obtain ⟨htk, hdr_sum⟩ :=
      sort_take_replicate_of_sum_ge (2 * n + 2) (by omega) col.toPartition hp (by omega)
    rcases pos_list_sum_eq_two (drop_parts_pos col.toPartition (2 * n + 2)) (by omega) with
      hdr | hdr
    · have hp_eq : col.toPartition.parts = Multiset.replicate (2 * (n + 1)) q + {2} := by
        rw [parts_eq_of_take_drop htk hdr, Multiset.coe_replicate, show 2 * n + 2 = 2 * (n + 1) by
          omega]; rfl
      have hach := achievableColDim_self ε q col
      rw [achievableColDim_even_q_singleton (n := n + 1) (k := 2) (by omega) (by omega)
        (by omega) hp_eq] at hach
      push_cast [Nat.cast_sub (by omega : 2 ≤ q)] at hach
      rcases hach with h | h <;> [right; left] <;> linarith
    · have hp_eq : col.toPartition.parts = Multiset.replicate (2 * (n + 1)) q + {1, 1} := by
        rw [parts_eq_of_take_drop htk hdr, Multiset.coe_replicate, show 2 * n + 2 = 2 * (n + 1) by
          omega]; rfl
      have hach := achievableColDim_self ε q col
      rw [achievableColDim_even_q_pair_zero (n := n + 1) (a := 1) (b := 1) (by omega) (by omega)
        le_rfl (by omega) hp_eq] at hach
      obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hd
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        [right; right; left; left] <;> linarith

/-- For $r = 4q - 2$ with $q \ge 4$, every column of width $q$ satisfies
$\Delta_i \le q$ or $\Delta_i \ge 3q - 6$. -/
private theorem colDim_four_mul_sub_two {r q : ℕ} (hq : 4 ≤ q) (hr : r + 2 = 4 * q) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q ≤ (q : ℤ) ∨ 3 * (q : ℤ) - 6 ≤ col.dim ε q := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 4).sum ≤ 3 * q + (q - 3)
  · right
    have hbd := colDim_ge_of_take_sum_le_odd (n := 1) (a := q - 3) (b := 1) (ε := ε) col hp
      (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 3) = 3 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 3 ≤ q)] at hbd
    linarith
  · have htk_le_r : ((col.toPartition.parts.sort (· ≥ ·)).take 4).sum ≤ r :=
      ((List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq
        (Nat.Partition.sum_sort_parts col.toPartition)
    obtain ⟨htk_cases, hdr_sum⟩ :=
      sort_take_sub_two_of_sum_eq 4 (by omega) (by omega) col.toPartition hp (by omega)
    have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition 4) (by omega)
    rcases htk_cases with h1 | h2
    · have hp_eq : col.toPartition.parts = Multiset.replicate 3 q + {q - 2} := by
        rw [parts_eq_of_take_drop h1 hdr, Multiset.coe_nil, add_zero, ← Multiset.coe_add,
          Multiset.coe_replicate]; rfl
      have hach := colDim_odd_q_singleton (n := 1) (a := q - 2) (by omega) (by omega) ε col hp_eq
      rw [show q - (q - 2) = 2 by omega] at hach
      push_cast [Nat.cast_sub (by omega : 2 ≤ q)] at hach
      rcases hach with h | h <;> [right; left] <;> linarith
    · have hp_eq : col.toPartition.parts = Multiset.replicate 2 q + {q - 1, q - 1} := by
        rw [parts_eq_of_take_drop h2 hdr, Multiset.coe_nil, add_zero, ← Multiset.coe_add,
          Multiset.coe_replicate]; rfl
      have hach := achievableColDim_self ε q col
      rw [achievableColDim_even_q_pair_zero (n := 1) (a := q - 1) (b := q - 1) (by omega)
        (by omega) le_rfl (by omega) hp_eq] at hach
      obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
      rw [show q - (q - 1) = 1 by omega] at hd
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hd
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        [right; left; right; left] <;> linarith

/-- For $r = 3q$ with $q \ge 2$, every column of width $q$ satisfies
$\Delta_i = 0$ or $\Delta_i \ge 2q - 4$. -/
private theorem colDim_three_mul {r q : ℕ} (hq : 2 ≤ q) (hr : r = 3 * q) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q = 0 ∨ 2 * (q : ℤ) - 4 ≤ col.dim ε q := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 3).sum ≤ 2 * q + (q - 1)
  · right
    have hdom := frontierPart_dominates (m := 2) (a := q - 1) (b := 1)
      (by omega) (by omega) (by omega) (by omega) col.toPartition hp htake
    obtain ⟨col', hcol', hle⟩ := exists_quadColumn_le_of_dominates (q := q) (ε := ε) hdom col rfl
    have hach : AchievableColDim ε q
        (frontierPart r 2 q (q - 1) 1 (by omega) (by omega) (by omega) (by omega))
        (col'.dim ε q) := hcol' ▸ achievableColDim_self ε q col'
    rw [achievableColDim_even_q_pair_zero (n := 1) (a := q - 1) (b := 1) (by omega) (by omega)
      (by omega) (by omega) rfl] at hach
    obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
    rw [show q - (q - 1) = 1 by omega] at hd
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hd
    rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> omega
  · left
    obtain ⟨htk, hdr_sum⟩ :=
      sort_take_replicate_of_sum_ge 3 (by omega) col.toPartition hp (by omega)
    have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition 3) (by omega)
    have hp_eq : col.toPartition.parts = Multiset.replicate 3 q := by
      rw [parts_eq_of_take_drop htk hdr, Multiset.coe_nil, add_zero, Multiset.coe_replicate]
    exact colDim_odd_q_only (n := 1) (by omega) ε col hp_eq

/-- For $r = 2q$ with $q \ge 4$, every column of width $q$ satisfies
$\Delta_i \in \{-q, q\}$ or $\Delta_i \ge 3q - 4$. -/
private theorem colDim_two_mul {r q : ℕ} (hq : 4 ≤ q) (hr : r = 2 * q) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q = -(q : ℤ) ∨ col.dim ε q = (q : ℤ) ∨ 3 * (q : ℤ) - 4 ≤ col.dim ε q := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 2).sum ≤ (2 * 0 + 1) * q + (q - 2)
  · right; right
    have hbd := colDim_ge_of_take_sum_le_odd (n := 0) (a := q - 2) (b := 2) (ε := ε) col hp
      (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 2) = 2 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 2 ≤ q)] at hbd
    linarith
  · have htk_ub := sort_take_sum_le col.toPartition hp 2
    rcases (by omega : ((col.toPartition.parts.sort (· ≥ ·)).take 2).sum = 2 * q ∨
        ((col.toPartition.parts.sort (· ≥ ·)).take 2).sum + 1 = 2 * q) with hsum0 | hsum1
    · obtain ⟨htk, hdr_sum⟩ :=
        sort_take_replicate_of_sum_ge 2 (by omega) col.toPartition hp (by omega)
      have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition 2) (by omega)
      have hp_eq : col.toPartition.parts = Multiset.replicate 2 q := by
        rw [parts_eq_of_take_drop htk hdr, Multiset.coe_nil, add_zero, Multiset.coe_replicate]
      rcases colDim_even_q_only (n := 1) le_rfl (by omega) ε col hp_eq with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · obtain ⟨htk, hdr_sum⟩ := sort_take_sub_one_of_sum_eq 2 (by omega) col.toPartition hp hsum1
      have hdr := pos_list_sum_eq_one (drop_parts_pos col.toPartition 2) (by omega)
      have hp_eq : col.toPartition.parts = Multiset.replicate 1 q + {q - 1, 1} := by
        rw [parts_eq_of_take_drop htk hdr, ← Multiset.coe_add, Multiset.coe_replicate, add_assoc]
        rfl
      -- (q, q - 1, 1) achieves {q, 3q - 4} (refining the prose expression at sec/5_case.tex:183).
      have hach := achievableColDim_self ε q col
      rw [achievableColDim_odd_q_pair (n := 0) (a := q - 1) (b := 1) (by omega) (by omega)
        (by omega) hp_eq] at hach
      rw [show q - (q - 1) = 1 by omega] at hach
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hach
      rcases hach with h | h
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))

private theorem colDim_four_mul_k2_b2 {r t : ℕ} (ht : 6 ≤ t) (ε : ℤˣ) (col : QuadColumn r)
    (hp_eq : col.toPartition.parts = Multiset.replicate 2 t + {t - 1, t - 1, 1, 1}) :
    (3 * (t : ℤ) - 4 ≤ col.dim ε t ∧ col.dim ε t ≤ 3 * (t : ℤ)) ∨
      5 * (t : ℤ) - 12 ≤ col.dim ε t := by
  have hfl : ((List.replicate 2 t ++ [t - 1, t - 1, 1, 1, 0]).filter (· ≠ 0) : Multiset ℕ) =
      col.toPartition.parts :=
    hp_eq ▸ filter_replicate_append (by omega) [t - 1, t - 1, 1, 1, 0]
      (by simp [show t - 1 ≠ 0 by omega]; rfl)
  have hale : ∀ x ∈ ([t - 1, t - 1, 1, 1, 0] : List ℕ), x ≤ t := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  have hpw : ([t - 1, t - 1, 1, 1, 0] : List ℕ).Pairwise (· ≥ ·) := by simp; omega
  have hbox := columnBoxDim_replicate_append (p := col.toPartition) hale hfl
  have hach := achievableColDim_self ε t col
  rw [achievableColDim_even_q (n := 1) (m := 2) le_rfl hpw hale rfl hfl, hbox] at hach
  obtain ⟨s0, s, hs0, hs, hd⟩ := hach
  simp only [List.map_cons, List.map_nil, zero_mul, List.sum_cons, List.sum_nil, add_zero,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one, mul_zero, mul_one, List.getElem_cons_zero,
    List.getElem_cons_succ, Nat.cast_zero, sub_zero, show t - (t - 1) = 1 by omega] at hd
  push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hd
  rcases hs0 with rfl | rfl <;> rcases hs 0 with h1 | h1 <;> rcases hs 1 with h2 | h2 <;>
    rw [h1, h2] at hd <;> [right; right; left; left; right; right; left; left] <;> omega

/-- For $r = 4t$ with $t \ge 6$, every column of width $t$ satisfies
$\Delta_i \in \{-t, t\} \cup [3t - 4, 3t] \cup [5t - 12, \infty)$. -/
private theorem colDim_four_mul {r t : ℕ} (ht : 6 ≤ t) (hr : r = 4 * t) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ t) :
    col.dim ε t = -(t : ℤ) ∨ col.dim ε t = (t : ℤ) ∨
      (3 * (t : ℤ) - 4 ≤ col.dim ε t ∧ col.dim ε t ≤ 3 * (t : ℤ)) ∨
      5 * (t : ℤ) - 12 ≤ col.dim ε t := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 4).sum ≤ 3 * t + (t - 3)
  · right; right; right
    have hbd := colDim_ge_of_take_sum_le_odd (n := 1) (a := t - 3) (b := 3) (ε := ε) col hp
      (by omega) (by omega) (by omega) (by omega) htake
    rw [show t - (t - 3) = 3 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 3 ≤ t)] at hbd
    linarith
  · have htk_ub := sort_take_sum_le col.toPartition hp 4
    rcases (by omega : ((col.toPartition.parts.sort (· ≥ ·)).take 4).sum = 4 * t ∨
        ((col.toPartition.parts.sort (· ≥ ·)).take 4).sum + 1 = 4 * t ∨
        ((col.toPartition.parts.sort (· ≥ ·)).take 4).sum + 2 = 4 * t) with hsum0 | hsum1 | hsum2
    · obtain ⟨htk, hdr_sum⟩ :=
        sort_take_replicate_of_sum_ge 4 (by omega) col.toPartition hp (by omega)
      have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition 4) (by omega)
      have hp_eq : col.toPartition.parts = Multiset.replicate 4 t := by
        rw [parts_eq_of_take_drop htk hdr, Multiset.coe_nil, add_zero, Multiset.coe_replicate]
      rcases colDim_even_q_only (n := 2) (by omega) (by omega) ε col hp_eq with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · obtain ⟨htk, hdr_sum⟩ := sort_take_sub_one_of_sum_eq 4 (by omega) col.toPartition hp hsum1
      have hdr := pos_list_sum_eq_one (drop_parts_pos col.toPartition 4) (by omega)
      have hp_eq : col.toPartition.parts = Multiset.replicate 3 t + {t - 1, 1} := by
        rw [parts_eq_of_take_drop htk hdr, ← Multiset.coe_add, Multiset.coe_replicate, add_assoc]
        rfl
      have hach := achievableColDim_self ε t col
      rw [achievableColDim_odd_q_pair (n := 1) (a := t - 1) (b := 1) (by omega) (by omega)
        (by omega) hp_eq] at hach
      rw [show t - (t - 1) = 1 by omega] at hach
      push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hach
      rcases hach with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inl (by linarith))
    · obtain ⟨htk_cases, hdr_sum⟩ :=
        sort_take_sub_two_of_sum_eq 4 (by omega) (by omega) col.toPartition hp hsum2
      have hdrop_cases := pos_list_sum_eq_two (drop_parts_pos col.toPartition 4) (by omega)
      rcases htk_cases with htk1 | htk2 <;> rcases hdrop_cases with hdr1 | hdr2
      · have hp_eq : col.toPartition.parts = Multiset.replicate 3 t + {t - 2, 2} := by
          rw [parts_eq_of_take_drop htk1 hdr1, ← Multiset.coe_add, Multiset.coe_replicate,
            add_assoc]; rfl
        have hach := achievableColDim_self ε t col
        rw [achievableColDim_odd_q_pair (n := 1) (a := t - 2) (b := 2) (by omega) (by omega)
          (by omega) hp_eq] at hach
        rw [show t - (t - 2) = 2 by omega] at hach
        push_cast [Nat.cast_sub (by omega : 2 ≤ t)] at hach
        rcases hach with h | h
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · have hp_eq : col.toPartition.parts = Multiset.replicate 3 t + {t - 2, 1, 1} := by
          rw [parts_eq_of_take_drop htk1 hdr2, ← Multiset.coe_add, Multiset.coe_replicate,
            add_assoc]; rfl
        -- (t, t, t, t - 2, 1, 1) achieves {3t - 4, 3t - 2, 5t - 10, 5t - 8}.
        have hach := achievableColDim_self ε t col
        rw [achievableColDim_odd_q_triple (n := 1) (a := t - 2) (b := 1) (c := 1) (by omega)
          le_rfl (by omega) (by omega) hp_eq] at hach
        obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
        rw [show t - (t - 2) = 2 by omega] at hd
        push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 2 ≤ t)] at hd
        rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · have hp_eq : col.toPartition.parts = Multiset.replicate 2 t + {t - 1, t - 1, 2} := by
          rw [parts_eq_of_take_drop htk2 hdr1, ← Multiset.coe_add, Multiset.coe_replicate,
            add_assoc]; rfl
        have hach := achievableColDim_self ε t col
        rw [achievableColDim_even_q_triple (n := 1) (a := t - 1) (b := t - 1) (c := 2) le_rfl
          (by omega) (by omega) le_rfl (by omega) hp_eq] at hach
        obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
        rw [show t - (t - 1) = 1 by omega] at hd
        push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 2 ≤ t)] at hd
        rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · have hp_eq : col.toPartition.parts = Multiset.replicate 2 t + {t - 1, t - 1, 1, 1} := by
          rw [parts_eq_of_take_drop htk2 hdr2, ← Multiset.coe_add, Multiset.coe_replicate,
            add_assoc]; rfl
        exact Or.inr (Or.inr (colDim_four_mul_k2_b2 ht ε col hp_eq))

private theorem quadConfig_setup {r n₁ n₂ : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hn1 : nearQuot r (c.q 0) = n₁) (hn2 : nearQuot r (c.q 1) = n₂) :
    0 < c.q 0 ∧ 0 < c.q 1 ∧ 0 < c.q 2 ∧ c.q 0 + c.q 1 + c.q 2 = r ∧
      c.q 1 ≤ c.q 0 ∧ c.q 2 ≤ c.q 1 ∧
      (n₁ : ℤ) * (c.q 0 : ℤ) + nearRem r (c.q 0) = (r : ℤ) ∧
      (n₂ : ℤ) * (c.q 1 : ℤ) + nearRem r (c.q 1) = (r : ℤ) ∧
      c.dim = c.colDim 0 + c.colDim 1 + c.colDim 2 := by
  rw [QuadConfig.isOrdered_iff] at hord
  have hf1 := nearQuot_mul_add_nearRem r (c.q 0); rw [hn1] at hf1
  have hf2 := nearQuot_mul_add_nearRem r (c.q 1); rw [hn2] at hf2
  exact ⟨c.q_pos 0, c.q_pos 1, c.q_pos 2, c.q_sum, hord.1, hord.2, hf1, hf2, c.dim_eq_sum_colDim⟩

/-! ### Subsection 5.1: `(n_1, n_2) = (2, 2)` -/

/-- For any ordered `QuadConfig r` with $r \ge 48$, $\Delta > 0$, $(n_1, n_2) = (2, 2)$, and
$|c_1|, |c_2| \le 2$, we have $\Delta > r/3 - 12$ (equivalently $3 \Delta > r - 36$). -/
theorem quadCases_two_two {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered) (hr : 48 ≤ r)
    (hpos : 0 < c.dim)
    (hn1 : nearQuot r (c.q 0) = 2) (hn2 : nearQuot r (c.q 1) = 2)
    (hc1 : |nearRem r (c.q 0)| ≤ 2) (hc2 : |nearRem r (c.q 1)| ≤ 2) :
    (r : ℤ) - 36 < 3 * c.dim := by
  obtain ⟨_, _, _, hqsum, h01, h12, hf1, hf2, hsum_dim⟩ := quadConfig_setup c hord hn1 hn2
  have hc1_b := abs_le.mp hc1; have hc2_b := abs_le.mp hc2
  rcases (by omega : (nearRem r (c.q 0) = 2 ∧ nearRem r (c.q 1) = 2) ∨
      (nearRem r (c.q 0) = 1 ∧ nearRem r (c.q 1) = 1) ∨
      (nearRem r (c.q 0) = 0 ∧ nearRem r (c.q 1) = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hq3_eq : c.q 2 = 2 := by omega
    have hmin0 := colDim_ge_of_even_nearQuot c 0 (by rw [hn1]; exact ⟨1, rfl⟩)
    have hmin1 := colDim_ge_of_even_nearQuot c 1 (by rw [hn2]; exact ⟨1, rfl⟩)
    rw [h1] at hmin0; rw [h2] at hmin1; norm_num at hmin0 hmin1
    have hmin2 : -2 ≤ c.colDim 2 := by
      have h := (c.col 2).boxDim_sub_le_dim c.eps (c.part_le 2)
      have hb : 0 ≤ (c.col 2).boxDim (c.q 2) := by
        rw [(c.col 2).boxDim_eq_columnBoxDim (c.part_le 2)]; exact Int.natCast_nonneg _
      rw [QuadConfig.colDim_def]; omega
    omega
  · have hq3_eq : c.q 2 = 1 := by omega
    have hd2 : c.colDim 2 = 0 := by
      rw [QuadConfig.colDim_def, hq3_eq]
      exact colDim_eq_zero_of_q_one_odd (by omega) c.eps (c.col 2) (hq3_eq ▸ c.part_le 2)
    have hd0 := colDim_even_mul_add_one (n := 0) (by omega : 3 ≤ c.q 0) (by omega) c.eps
      (c.col 0) (c.part_le 0)
    have hd1 := colDim_even_mul_add_one (n := 0) (by omega : 3 ≤ c.q 1) (by omega) c.eps
      (c.col 1) (c.part_le 1)
    rw [← QuadConfig.colDim_def] at hd0 hd1
    rcases hd0 with h0 | h0 <;> rcases hd1 with h1' | h1' <;> omega
  · have hq3_eq : c.q 2 = 1 := by omega
    have hd2_b : -1 ≤ c.colDim 2 ∧ c.colDim 2 ≤ 1 := by
      rw [QuadConfig.colDim_def, hq3_eq]
      exact colDim_abs_le_one_of_q_one c.eps (c.col 2) (hq3_eq ▸ c.part_le 2)
    by_cases hneg0 : c.colDim 0 < 0
    · obtain ⟨_, hcd0⟩ := ordered_col0_neg_colDim c hord hneg0
      have hd0 : c.colDim 0 = -(c.q 0 : ℤ) := by rw [hcd0, show r / 2 = c.q 0 by omega]
      have hd1 := colDim_even_mul_add_two (n := 0) (by omega : 4 ≤ c.q 1) (by omega) c.eps
        (c.col 1) (c.part_le 1)
      rw [← QuadConfig.colDim_def] at hd1
      rcases hd1 with h1' | h1' <;> omega
    · have hmin1 := colDim_ge_of_even_nearQuot c 1 (by rw [hn2]; exact ⟨1, rfl⟩)
      rw [h2] at hmin1; norm_num at hmin1; omega

/-! ### Subsection 5.2: `(n_1, n_2) = (3, 3)` -/

/-- For any ordered `QuadConfig r` with $r \ge 48$, $\Delta > 0$, $(n_1, n_2) = (3, 3)$, and
$|c_1|, |c_2| \le 3$, we have $\Delta > r/3 - 12$ (equivalently $3 \Delta > r - 36$). -/
theorem quadCases_three_three {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered) (hr : 48 ≤ r)
    (hpos : 0 < c.dim)
    (hn1 : nearQuot r (c.q 0) = 3) (hn2 : nearQuot r (c.q 1) = 3)
    (hc1 : |nearRem r (c.q 0)| ≤ 3) (hc2 : |nearRem r (c.q 1)| ≤ 3) :
    (r : ℤ) - 36 < 3 * c.dim := by
  obtain ⟨_, _, _, hqsum, h01, h12, hf1, hf2, hsum_dim⟩ := quadConfig_setup c hord hn1 hn2
  have hc1_b := abs_le.mp hc1; have hc2_b := abs_le.mp hc2
  have hnn (i : Fin 3) (hlo : 2 * c.q i < r) (hhi : r < 4 * c.q i) : 0 ≤ c.colDim i := by
    rw [QuadConfig.colDim_def]
    refine colDim_nonneg_of_ne_even_mul (c.q_pos i) c.eps (c.col i) (c.part_le i) fun u hu => ?_
    rcases (by omega : u ≤ 1 ∨ 2 ≤ u) with h1 | h2
    · have : 2 * u * c.q i ≤ 2 * c.q i := Nat.mul_le_mul_right _ (by omega); omega
    · have : 4 * c.q i ≤ 2 * u * c.q i := Nat.mul_le_mul_right _ (by omega); omega
  have hd0_nn : 0 ≤ c.colDim 0 := hnn 0 (by omega) (by omega)
  have hd1_nn : 0 ≤ c.colDim 1 := hnn 1 (by omega) (by omega)
  have hd2_nn : 0 ≤ c.colDim 2 := hnn 2 (by omega) (by omega)
  rcases (by omega : nearRem r (c.q 0) = -3 ∨ nearRem r (c.q 0) = -2 ∨
      nearRem r (c.q 0) = -1 ∨ nearRem r (c.q 0) = 0) with h1 | h1 | h1 | h1
  · have hmin0 := colDim_ge_of_odd_nearQuot c 0 (by rw [hn1]; exact ⟨1, rfl⟩)
    rw [h1] at hmin0; norm_num at hmin0; omega
  · have hmin0 := colDim_ge_of_odd_nearQuot c 0 (by rw [hn1]; exact ⟨1, rfl⟩)
    rw [h1] at hmin0; norm_num at hmin0; omega
  · have hmin0 := colDim_ge_of_odd_nearQuot c 0 (by rw [hn1]; exact ⟨1, rfl⟩)
    rw [h1] at hmin0; norm_num at hmin0; omega
  · have hd0 := colDim_three_mul (by omega : 2 ≤ c.q 0) (by omega) c.eps (c.col 0) (c.part_le 0)
    have hd1 := colDim_three_mul (by omega : 2 ≤ c.q 1) (by omega) c.eps (c.col 1) (c.part_le 1)
    have hd2 := colDim_three_mul (by omega : 2 ≤ c.q 2) (by omega) c.eps (c.col 2) (c.part_le 2)
    rw [← QuadConfig.colDim_def] at hd0 hd1 hd2
    rcases hd0 with h0 | h0 <;> rcases hd1 with h1' | h1' <;> rcases hd2 with h2' | h2' <;> omega

/-! ### Subsection 5.3: `(n_1, n_2) = (2, 4)` -/

private theorem quadCases_two_four_abs2 {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hr : 48 ≤ r) (hn1 : nearQuot r (c.q 0) = 2) (hn2 : nearQuot r (c.q 1) = 4)
    (hc2 : |nearRem r (c.q 1)| ≤ 4)
    (hc1 : nearRem r (c.q 0) = 2 ∨ nearRem r (c.q 0) = -2) :
    (r : ℤ) - 36 < 3 * c.dim := by
  obtain ⟨_, _, _, hqsum, h01, h12, hf1, hf2, hsum_dim⟩ := quadConfig_setup c hord hn1 hn2
  have hc2_b := abs_le.mp hc2
  have hd0_min : (c.q 0 : ℤ) - 2 ≤ c.colDim 0 := by
    have h := colDim_ge_of_even_nearQuot c 0 (by rw [hn1]; exact ⟨1, rfl⟩)
    rcases hc1 with h1 | h1 <;> rw [h1] at h <;> norm_num at h <;> linarith
  by_cases hneg1 : c.colDim 1 < 0
  · obtain ⟨h4q2, hd1⟩ := colDim_neg_four_mul c 1 (by omega) (by omega) hneg1
    have hd2_min := colDim_ge_of_even_div_mod c 2 (k := 4) (m := 4) rfl (by omega) (by omega)
    norm_num at hd2_min; omega
  · by_cases hneg2 : c.colDim 2 < 0
    · obtain ⟨h4q3, hd2⟩ := colDim_neg_four_mul c 2 (by omega) (by omega) hneg2
      have hd1_min := colDim_ge_of_even_nearQuot c 1 (by rw [hn2]; exact ⟨2, rfl⟩)
      rw [show nearRem r (c.q 1) = -4 by omega] at hd1_min
      norm_num at hd1_min; omega
    · omega

private theorem quadCases_two_four_abs1 {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hr : 48 ≤ r) (hpos : 0 < c.dim) (hn1 : nearQuot r (c.q 0) = 2)
    (hn2 : nearQuot r (c.q 1) = 4) (hc2 : |nearRem r (c.q 1)| ≤ 4)
    (hc1 : nearRem r (c.q 0) = 1 ∨ nearRem r (c.q 0) = -1) :
    (r : ℤ) - 36 < 3 * c.dim := by
  obtain ⟨_, _, _, hqsum, h01, h12, hf1, hf2, hsum_dim⟩ := quadConfig_setup c hord hn1 hn2
  have hc2_b := abs_le.mp hc2
  have hodd : r % 2 = 1 := by omega
  have hnn (i : Fin 3) : 0 ≤ c.colDim i := by
    rw [QuadConfig.colDim_def]
    refine colDim_nonneg_of_ne_even_mul (c.q_pos i) c.eps (c.col i) (c.part_le i) fun u hu => ?_
    have hev : (2 * u * c.q i) % 2 = 0 := by rw [mul_assoc]; simp
    omega
  have hd0_nn := hnn 0; have hd1_nn := hnn 1; have hd2_nn := hnn 2
  rcases (by omega : nearRem r (c.q 1) = 3 ∨ nearRem r (c.q 1) = -3 ∨
      nearRem r (c.q 1) = 1 ∨ nearRem r (c.q 1) = -1) with h2 | h2 | h2 | h2
  · have hmin1 := colDim_ge_of_even_nearQuot c 1 (by rw [hn2]; exact ⟨2, rfl⟩)
    rw [h2] at hmin1; norm_num at hmin1; omega
  · have hmin1 := colDim_ge_of_even_nearQuot c 1 (by rw [hn2]; exact ⟨2, rfl⟩)
    rw [h2] at hmin1; norm_num at hmin1; omega
  · have hd0 := colDim_even_mul_sub_one (n := 0) (by omega : 3 ≤ c.q 0) (by omega) c.eps
      (c.col 0) (c.part_le 0)
    have hd1 := colDim_even_mul_add_one (n := 1) (by omega : 3 ≤ c.q 1) (by omega) c.eps
      (c.col 1) (c.part_le 1)
    have hd2 := colDim_even_mul_add_one (n := 1) (by omega : 3 ≤ c.q 2) (by omega) c.eps
      (c.col 2) (c.part_le 2)
    rw [← QuadConfig.colDim_def] at hd0 hd1 hd2
    rcases hd0 with h0 | h0 <;> rcases hd1 with h1' | h1' <;> rcases hd2 with h2' | h2' <;> omega
  · rcases hc1 with h1 | h1
    · have hd0 := colDim_even_mul_add_one (n := 0) (by omega : 3 ≤ c.q 0) (by omega) c.eps
        (c.col 0) (c.part_le 0)
      have hd1 := colDim_even_mul_sub_one (n := 1) (by omega : 3 ≤ c.q 1) (by omega) c.eps
        (c.col 1) (c.part_le 1)
      have hd2 := colDim_even_mul_sub_one (n := 1) (by omega : 3 ≤ c.q 2) (by omega) c.eps
        (c.col 2) (c.part_le 2)
      rw [← QuadConfig.colDim_def] at hd0 hd1 hd2
      rcases hd0 with h0 | h0 <;> rcases hd1 with h1' | h1' <;> rcases hd2 with h2' | h2' <;> omega
    · have hd2_min := colDim_ge_of_even_div_mod c 2 (k := 4) (m := 3) rfl (by omega) (by omega)
      norm_num at hd2_min; omega

private theorem quadCases_two_four_zero {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hr : 48 ≤ r) (hpos : 0 < c.dim) (hn1 : nearQuot r (c.q 0) = 2)
    (hn2 : nearQuot r (c.q 1) = 4) (hc2 : |nearRem r (c.q 1)| ≤ 4)
    (hc1 : nearRem r (c.q 0) = 0) :
    (r : ℤ) - 36 < 3 * c.dim := by
  obtain ⟨_, _, _, hqsum, h01, h12, hf1, hf2, hsum_dim⟩ := quadConfig_setup c hord hn1 hn2
  have hc2_b := abs_le.mp hc2
  rcases (by omega : nearRem r (c.q 1) = -4 ∨ nearRem r (c.q 1) = -2 ∨
      nearRem r (c.q 1) = 0) with h2 | h2 | h2
  · have hd0_min := colDim_ge_of_even_div_mod c 0 (k := 2) (m := 0) rfl (by omega) (by omega)
    have hd1_min := colDim_ge_of_even_nearQuot c 1 (by rw [hn2]; exact ⟨2, rfl⟩)
    rw [h2] at hd1_min
    have hd2_min := colDim_ge_of_even_div_mod c 2 (k := 4) (m := 4) rfl (by omega) (by omega)
    norm_num at hd0_min hd1_min hd2_min; omega
  · have hd1_min := colDim_ge_of_even_nearQuot c 1 (by rw [hn2]; exact ⟨2, rfl⟩)
    rw [h2] at hd1_min
    have hd2_min := colDim_ge_of_even_div_mod c 2 (k := 4) (m := 2) rfl (by omega) (by omega)
    norm_num at hd1_min hd2_min
    by_cases hneg0 : c.colDim 0 < 0
    · obtain ⟨_, hcd0⟩ := ordered_col0_neg_colDim c hord hneg0
      have hd0 : c.colDim 0 = -(c.q 0 : ℤ) := by rw [hcd0, show r / 2 = c.q 0 by omega]
      have hd1 := colDim_four_mul_sub_two (by omega : 4 ≤ c.q 1) (by omega) c.eps (c.col 1)
        (c.part_le 1)
      have hd2 := colDim_even_mul_add_two (n := 1) (by omega : 4 ≤ c.q 2) (by omega) c.eps
        (c.col 2) (c.part_le 2)
      rw [← QuadConfig.colDim_def] at hd1 hd2
      rcases hd1 with h1' | h1' <;> rcases hd2 with h2' | h2' <;> omega
    · omega
  · have hd0 := colDim_two_mul (by omega : 4 ≤ c.q 0) (by omega) c.eps (c.col 0) (c.part_le 0)
    have hd1 := colDim_four_mul (by omega : 6 ≤ c.q 1) (by omega) c.eps (c.col 1) (c.part_le 1)
    have hd2 := colDim_four_mul (by omega : 6 ≤ c.q 2) (by omega) c.eps (c.col 2) (c.part_le 2)
    rw [← QuadConfig.colDim_def] at hd0 hd1 hd2
    rcases hd0 with h0 | h0 | h0 <;>
      rcases hd1 with h1' | h1' | ⟨h1a, h1b⟩ | h1' <;>
      rcases hd2 with h2' | h2' | ⟨h2a, h2b⟩ | h2' <;> omega

/-- For any ordered `QuadConfig r` with $r \ge 48$, $\Delta > 0$, $(n_1, n_2) = (2, 4)$,
$|c_1| \le 2$, and $|c_2| \le 4$, we have $\Delta > r/3 - 12$ (equivalently $3 \Delta > r - 36$). -/
theorem quadCases_two_four {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered) (hr : 48 ≤ r)
    (hpos : 0 < c.dim)
    (hn1 : nearQuot r (c.q 0) = 2) (hn2 : nearQuot r (c.q 1) = 4)
    (hc1 : |nearRem r (c.q 0)| ≤ 2) (hc2 : |nearRem r (c.q 1)| ≤ 4) :
    (r : ℤ) - 36 < 3 * c.dim := by
  have hc1_b := abs_le.mp hc1
  rcases (by omega : (nearRem r (c.q 0) = 2 ∨ nearRem r (c.q 0) = -2) ∨
      (nearRem r (c.q 0) = 1 ∨ nearRem r (c.q 0) = -1) ∨
      nearRem r (c.q 0) = 0) with h2 | h1 | h0
  · exact quadCases_two_four_abs2 c hord hr hn1 hn2 hc2 h2
  · exact quadCases_two_four_abs1 c hord hr hpos hn1 hn2 hc2 h1
  · exact quadCases_two_four_zero c hord hr hpos hn1 hn2 hc2 h0

end Papers.arxiv_2602_16877
