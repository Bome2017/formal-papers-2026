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

public import Papers.arxiv_2602_16877.QuadCasesA
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Bound Case Analysis `(2, 3)` and Main Combinatorial Bound

Formalizes Subsection 5.4 of `sec/5_case.tex` (the case $(n_1, n_2) = (2, 3)$, where the four
extremal families of Example `ex_mincases` arise) and concludes Theorem `thm_quadthm_config`
(Theorem `thm_quadthm_configsec2`) of `sec/4_quadbound.tex`: every non-overlapping quadratic
configuration of dimension $\Delta \ge 4$ satisfies $r \le 3 \Delta + 36$, with equality if and
only if its column-sorted form lies in `IsExMinCase`. In particular, for every $d \ge 2$ and
$\Delta = 2 d$, we have $r \le 6 d + 36$, and this bound is attained for both $\varepsilon = \pm 1$.

## Main declarations

* `Papers.arxiv_2602_16877.QuadConfig.sortCols`: canonical column-reordering of a `QuadConfig r`
  into non-increasing width order $q_1 \ge q_2 \ge q_3$.
* `Papers.arxiv_2602_16877.quadCases_two_three`: Subsection 5.4, $(n_1, n_2) = (2, 3)$, proving
  $r - 36 \le 3 \Delta$ with equality iff `IsExMinCase c`.
* `Papers.arxiv_2602_16877.quadConfig_rank_le_of_dim_ge_four` and
  `Papers.arxiv_2602_16877.quadConfig_rank_eq_iff_of_dim_ge_four`: general bound
  $r \le 3 \Delta + 36$ and equality classification for all configurations with $\Delta \ge 4$.
* `Papers.arxiv_2602_16877.thm_quadthm_config` and
  `Papers.arxiv_2602_16877.thm_quadthm_config_ordered`: Theorem 4.9 (`thm_quadthm_config`),
  proving $r \le 6 d + 36$ and the exact equality characterization for all $d \ge 2$ (requiring no
  parity hypothesis on $d$).
* `Papers.arxiv_2602_16877.exists_quadConfig_rank_eq`: sharpness of $r = 6 d + 36$ for every
  $d \ge 2$ and both signs $\varepsilon \in \{1, -1\}$.

## Source correspondence

* `sec/5_case.tex` (Subsection 5.4, lines 215–368; note the subsection heading prints
  `$(n_2,n_3)=(2,3)$` while the text fixes $(n_1, n_2) = (2, 3)$).
* `sec/4_quadbound.tex` (Theorem 4.9 `thm_quadthm_config`, lines 173–204).
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None (minor intermediate arithmetic typos in the prose of Subsection 5.4 and the displayed
`r = 3\Delta + 12 = 6d + 36` in Theorem 4.9 do not affect the theorem statements; exact
achievable column dimensions are verified in Lean below).
-/

public section

namespace Papers.arxiv_2602_16877

/-! ### Canonical column sorting for `QuadConfig` -/

private def sortPermFin3 (q : Fin 3 → ℕ) : Equiv.Perm (Fin 3) :=
  if q 1 ≤ q 0 ∧ q 2 ≤ q 1 then Equiv.refl _
  else if q 2 ≤ q 0 ∧ q 1 ≤ q 2 then Equiv.swap 1 2
  else if q 0 ≤ q 1 ∧ q 2 ≤ q 0 then Equiv.swap 0 1
  else if q 2 ≤ q 1 ∧ q 0 ≤ q 2 then (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  else if q 0 ≤ q 2 ∧ q 1 ≤ q 0 then (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  else Equiv.swap 0 2

private theorem sortPermFin3_ordered (q : Fin 3 → ℕ) :
    q (sortPermFin3 q 1) ≤ q (sortPermFin3 q 0) ∧
      q (sortPermFin3 q 2) ≤ q (sortPermFin3 q 1) := by
  unfold sortPermFin3
  split_ifs with h1 h2 h3 h4 h5
  · exact h1
  · simpa [Equiv.swap_apply_def] using h2
  · simpa [Equiv.swap_apply_def] using h3
  · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using h4
  · simpa [Equiv.trans_apply, Equiv.swap_apply_def] using h5
  · simp only [Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
    omega

/-- Canonical column-reordering of a `QuadConfig r` making its column widths non-increasing
($q_1 \ge q_2 \ge q_3$). Leaves already-ordered configurations unchanged. -/
def QuadConfig.sortCols {r : ℕ} (c : QuadConfig r) : QuadConfig r :=
  c.permute (sortPermFin3 c.q)

/-- `c.sortCols` is always ordered ($q_1 \ge q_2 \ge q_3$). -/
theorem QuadConfig.sortCols_isOrdered {r : ℕ} (c : QuadConfig r) : c.sortCols.IsOrdered := by
  simpa [QuadConfig.sortCols, QuadConfig.isOrdered_iff] using sortPermFin3_ordered c.q

@[simp]
theorem QuadConfig.sortCols_dim {r : ℕ} (c : QuadConfig r) : c.sortCols.dim = c.dim :=
  c.permute_dim _

@[simp]
theorem QuadConfig.sortCols_eps {r : ℕ} (c : QuadConfig r) : c.sortCols.eps = c.eps :=
  c.permute_eps _

/-- Already-ordered configurations are fixed by `QuadConfig.sortCols`. -/
theorem QuadConfig.sortCols_eq_self {r : ℕ} {c : QuadConfig r} (hord : c.IsOrdered) :
    c.sortCols = c := by
  rw [QuadConfig.isOrdered_iff] at hord
  have hperm : sortPermFin3 c.q = Equiv.refl _ := by simp [sortPermFin3, hord]
  ext <;> simp [QuadConfig.sortCols, hperm]

/-- `c.sortCols` lies in `IsExMinCase` if and only if some column permutation of `c` does. -/
theorem QuadConfig.isExMinCase_sortCols_iff {r : ℕ} (c : QuadConfig r) :
    IsExMinCase c.sortCols ↔ ∃ σ : Equiv.Perm (Fin 3), IsExMinCase (c.permute σ) := by
  refine ⟨fun h => ⟨sortPermFin3 c.q, h⟩, ?_⟩
  rintro ⟨σ, hσ⟩
  rw [isExMinCase_iff] at hσ
  have hq0 := hσ.2.2.2.1; have hq1 := hσ.2.2.2.2.1; have hq2 := hσ.2.2.2.2.2.1
  have hr24 := hσ.2.1
  simp only [QuadConfig.permute_q] at hq0 hq1 hq2
  have hstrict : ∀ a b : Fin 3, a < b → c.q (σ b) < c.q (σ a) := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all <;> omega
  set τ := sortPermFin3 c.q
  set π : Equiv.Perm (Fin 3) := τ.trans σ.symm
  have hordτ := sortPermFin3_ordered c.q
  have hle (i j : Fin 3) (h : c.q (τ j) ≤ c.q (τ i)) : π i ≤ π j := by
    by_contra hgt
    have hlt : π j < π i := lt_of_not_ge hgt
    have hq_lt := hstrict (π j) (π i) hlt
    simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply] at hq_lt
    omega
  have h01 : (π 0).val < (π 1).val :=
    lt_of_le_of_ne (hle 0 1 hordτ.1) (fun h => absurd (π.injective (Fin.ext h)) (by decide))
  have h12 : (π 1).val < (π 2).val :=
    lt_of_le_of_ne (hle 1 2 hordτ.2) (fun h => absurd (π.injective (Fin.ext h)) (by decide))
  have hτ_eq : τ = σ := Equiv.ext fun i => by
    have hπi : π i = i := by
      have := (π 2).isLt
      fin_cases i <;> exact Fin.ext (by dsimp; omega)
    simpa [π] using congrArg σ hπi
  rw [QuadConfig.sortCols]
  change IsExMinCase (c.permute τ)
  rw [hτ_eq, isExMinCase_iff]
  exact hσ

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
    have := hl a (by simp); have := ih fun x hx => hl x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]; omega

private theorem list_eq_replicate_of_sum_eq {q : ℕ} :
    ∀ (u : List ℕ), (∀ x ∈ u, x ≤ q) → u.sum = u.length * q → u = List.replicate u.length q
  | [], _, _ => rfl
  | a :: t, hle, hsum => by
    have ha := hle a (by simp); have ht_le : ∀ x ∈ t, x ≤ q := fun x hx => hle x (by simp [hx])
    have ht_sum := list_sum_le_length_mul ht_le
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at hsum
    rw [show a = q by omega, List.length_cons, List.replicate_succ]
    exact congrArg (q :: ·) (list_eq_replicate_of_sum_eq t ht_le (by omega))

private theorem list_eq_replicate_append_sub_one {q : ℕ} (hq : 2 ≤ q) :
    ∀ (u : List ℕ), u.Pairwise (· ≥ ·) → (∀ x ∈ u, x ≤ q) → u.sum + 1 = u.length * q →
      u = List.replicate (u.length - 1) q ++ [q - 1]
  | [], _, _, hsum => by simp at hsum
  | [a], _, _, hsum => by
    simp only [List.sum_singleton, List.length_singleton, one_mul, Nat.sub_self,
      List.replicate_zero, List.nil_append] at hsum ⊢
    exact congrArg (fun x => [x]) (by omega)
  | a :: b :: t, hpw, hle, hsum => by
    have hpw_a := List.pairwise_cons.mp hpw; have hab := hpw_a.1 b (by simp)
    have ha := hle a (by simp)
    have ht_sum := list_sum_le_length_mul (l := t) fun x hx => hle x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at hsum
    have hrec := list_eq_replicate_append_sub_one hq (b :: t) hpw_a.2
      (fun x hx => hle x (by simp [hx])) (by simp [Nat.add_mul]; omega)
    conv_lhs => rw [show a = q by omega, hrec]
    simp only [List.length_cons, Nat.add_sub_cancel, List.replicate_succ, List.cons_append]

private theorem list_eq_replicate_append_sub_two {q : ℕ} (hq : 3 ≤ q) :
    ∀ (u : List ℕ), 2 ≤ u.length → u.Pairwise (· ≥ ·) → (∀ x ∈ u, x ≤ q) →
      u.sum + 2 = u.length * q →
      u = List.replicate (u.length - 1) q ++ [q - 2] ∨
        u = List.replicate (u.length - 2) q ++ [q - 1, q - 1]
  | [], hlen, _, _, _ | [_], hlen, _, _, _ => by simp at hlen
  | [a, b], _, hpw, hle, hsum => by
    have hab := (List.pairwise_cons.mp hpw).1 b (by simp)
    have ha := hle a (by simp); have hb := hle b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil] at hsum
    rcases (by omega : (a = q ∧ b = q - 2) ∨ (a = q - 1 ∧ b = q - 1)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> simp
  | a :: b :: c :: t, _, hpw, hle, hsum => by
    have hpw_a := List.pairwise_cons.mp hpw; have hab := hpw_a.1 b (by simp)
    have hac := hpw_a.1 c (by simp); have ha := hle a (by simp)
    have ht_sum := list_sum_le_length_mul (l := t) fun x hx => hle x (by simp [hx])
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at hsum
    have hrec := list_eq_replicate_append_sub_two hq (b :: c :: t) (by simp) hpw_a.2
      (fun x hx => hle x (by simp [hx])) (by simp [Nat.add_mul]; omega)
    rcases hrec with h1 | h2
    · left; conv_lhs => rw [show a = q by omega, h1]
      simp only [List.length_cons, Nat.add_sub_cancel, List.replicate_succ, List.cons_append]
    · right; conv_lhs => rw [show a = q by omega, h2]
      have hlen : t.length + 1 + 1 + 1 - 2 = (t.length + 1 + 1 - 2) + 1 := by omega
      simp only [List.length_cons, hlen, List.replicate_succ, List.cons_append]

private theorem pos_list_sum_eq_zero {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 0) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons a _ => have := hpos a (by simp); simp at hsum; omega

private theorem pos_list_sum_eq_one {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 1) :
    l = [1] := by
  cases l with
  | nil => simp at hsum
  | cons a t =>
    have ha := hpos a (by simp); simp only [List.sum_cons] at hsum
    have ht := pos_list_sum_eq_zero (l := t) (fun x hx => hpos x (by simp [hx])) (by omega)
    subst ht; exact congrArg (fun x => [x]) (by omega)

private theorem pos_list_sum_eq_two {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 2) :
    l = [2] ∨ l = [1, 1] := by
  cases l with
  | nil => simp at hsum
  | cons a t =>
    have ha := hpos a (by simp); simp only [List.sum_cons] at hsum
    cases t with
    | nil =>
      simp only [List.sum_nil, add_zero] at hsum; left; exact congrArg (fun x => [x]) (by omega)
    | cons b u =>
      have hb := hpos b (by simp); simp only [List.sum_cons] at hsum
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
  have htk_le := list_sum_le_length_mul hmem; have hlen_le := List.length_take_le k l
  have hlen_eq : (l.take k).length = k := by
    by_contra hne
    have : (l.take k).length + 1 ≤ k := by omega
    nlinarith
  have hpw := (Multiset.pairwise_sort p.parts (· ≥ ·)).sublist (List.take_sublist k l)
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
  rw [hlen_eq] at hrep; exact ⟨hrep, by omega⟩

private theorem sort_take_sub_one_of_sum_eq {r q : ℕ} (k : ℕ) (hq : 2 ≤ q) (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q) (hsum : ((p.parts.sort (· ≥ ·)).take k).sum + 1 = k * q) :
    (p.parts.sort (· ≥ ·)).take k = List.replicate (k - 1) q ++ [q - 1] ∧
      ((p.parts.sort (· ≥ ·)).drop k).sum = r - (k * q - 1) := by
  obtain ⟨hlen_eq, hpw, hmem, hdrop⟩ := sort_take_basics k p hp (by omega)
  have htk := list_eq_replicate_append_sub_one hq _ hpw hmem (by rw [hlen_eq]; exact hsum)
  rw [hlen_eq] at htk; exact ⟨htk, by omega⟩

private theorem sort_take_sub_two_of_sum_eq {r q : ℕ} (k : ℕ) (hq : 3 ≤ q) (hk : 2 ≤ k)
    (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q)
    (hsum : ((p.parts.sort (· ≥ ·)).take k).sum + 2 = k * q) :
    ((p.parts.sort (· ≥ ·)).take k = List.replicate (k - 1) q ++ [q - 2] ∨
      (p.parts.sort (· ≥ ·)).take k = List.replicate (k - 2) q ++ [q - 1, q - 1]) ∧
      ((p.parts.sort (· ≥ ·)).drop k).sum = r - (k * q - 2) := by
  obtain ⟨hlen_eq, hpw, hmem, hdrop⟩ := sort_take_basics k p hp (by omega)
  have htk := list_eq_replicate_append_sub_two hq _ (by omega) hpw hmem
    (by rw [hlen_eq]; exact hsum)
  rw [hlen_eq] at htk; exact ⟨htk, by omega⟩

private theorem achievableColDim_self {r : ℕ} (ε : ℤˣ) (q : ℕ) (col : QuadColumn r) :
    AchievableColDim ε q col.toPartition (col.dim ε q) :=
  (achievableColDim_iff ε q col.toPartition (col.dim ε q)).mpr ⟨col, rfl, rfl⟩

private theorem filter_replicate_append {k q : ℕ} (hq : 0 < q) (l : List ℕ)
    {s : Multiset ℕ} (hs : (l.filter (· ≠ 0) : Multiset ℕ) = s) :
    ((List.replicate k q ++ l).filter (· ≠ 0) : Multiset ℕ) = Multiset.replicate k q + s := by
  rw [List.filter_append, ← Multiset.coe_add,
    List.filter_eq_self.mpr fun x hx => by simpa [List.eq_of_mem_replicate hx] using hq.ne',
    Multiset.coe_replicate, hs]

private def frontierPartList (r m q : ℕ) (tail : List ℕ) (hq : 0 < q)
    (htpos : ∀ x ∈ tail, 0 < x) (hsum : m * q + tail.sum = r) : Nat.Partition r where
  parts := Multiset.replicate m q + (tail : Multiset ℕ)
  parts_pos := fun {x} hx => (Multiset.mem_add.mp hx).elim
    (fun h => (Multiset.mem_replicate.mp h).2 ▸ hq) (fun h => htpos x (Multiset.mem_coe.mp h))
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, Multiset.sum_coe]; exact hsum

private theorem frontierPartList_dominates {r m q : ℕ} {tail : List ℕ} (hq : 0 < q)
    (htpos : ∀ x ∈ tail, 0 < x) (hpw : tail.Pairwise (· ≥ ·)) (hle : ∀ x ∈ tail, x ≤ q)
    (hsum : m * q + tail.sum = r) (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q)
    (hmid : ∀ j, 0 < j → j < tail.length →
      ((p.parts.sort (· ≥ ·)).take (m + j)).sum ≤ m * q + (tail.take j).sum) :
    (frontierPartList r m q tail hq htpos hsum).Dominates p := by
  have hsort : (frontierPartList r m q tail hq htpos hsum).parts.sort (· ≥ ·) =
      List.replicate m q ++ tail := by
    refine sort_ge_eq_of_pairwise ?_ ?_
    · rw [List.pairwise_append]
      exact ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), hpw,
        fun x hx y hy => by rw [(List.mem_replicate.mp hx).2]; exact hle y hy⟩
    · rw [← Multiset.coe_add, Multiset.coe_replicate]; rfl
  rw [Nat.Partition.dominates_iff]; intro k; rw [hsort]
  set l := p.parts.sort (· ≥ ·)
  have hl_sum : l.sum = r := Nat.Partition.sum_sort_parts p
  by_cases hk1 : k ≤ m
  · rw [List.take_append_of_le_length (by simp [hk1]), List.take_replicate, Nat.min_eq_left hk1,
      List.sum_replicate, smul_eq_mul]
    exact sort_take_sum_le p hp k
  · by_cases hk2 : m + tail.length ≤ k
    · have hlen : (List.replicate m q ++ tail).length ≤ k := by simp; omega
      rw [List.take_of_length_le hlen, List.sum_append, List.sum_replicate, smul_eq_mul]
      have := (List.take_sublist k l).sum_le_sum fun _ _ => Nat.zero_le _
      omega
    · have htk : (List.replicate m q ++ tail).take k = List.replicate m q ++ tail.take (k - m) := by
        rw [List.take_append, List.length_replicate,
          List.take_of_length_le (by rw [List.length_replicate]; omega)]
      rw [htk, List.sum_append, List.sum_replicate, smul_eq_mul]
      simpa [show m + (k - m) = k by omega] using hmid (k - m) (by omega) (by omega)

private def frontierPart (r m q a b : ℕ) (hb0 : 0 < b) (hba : b ≤ a) (haq : a ≤ q)
    (hsum : m * q + a + b = r) : Nat.Partition r :=
  frontierPartList r m q [a, b] (by omega) (by simp; omega) (by simp; omega)

private theorem frontierPart_dominates {r m q a b : ℕ} (hb0 : 0 < b) (hba : b ≤ a) (haq : a ≤ q)
    (hsum : m * q + a + b = r) (p : Nat.Partition r) (hp : ∀ x ∈ p.parts, x ≤ q)
    (htake : ((p.parts.sort (· ≥ ·)).take (m + 1)).sum ≤ m * q + a) :
    (frontierPart r m q a b hb0 hba haq hsum).Dominates p :=
  frontierPartList_dominates (by omega) (by simp; omega) (by simp [hba]) (by simp; omega)
    (by simp; omega) p hp fun j hj1 hj2 => by
      have hj : j = 1 := by simp at hj2; omega
      subst hj; simpa using htake

private def frontierPart3 (r m q a b c : ℕ) (hc0 : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (haq : a ≤ q) (hsum : m * q + a + b + c = r) : Nat.Partition r :=
  frontierPartList r m q [a, b, c] (by omega) (by simp; omega) (by simp; omega)

private theorem frontierPart3_dominates {r m q a b c : ℕ} (hc0 : 0 < c) (hcb : c ≤ b)
    (hba : b ≤ a) (haq : a ≤ q) (hsum : m * q + a + b + c = r) (p : Nat.Partition r)
    (hp : ∀ x ∈ p.parts, x ≤ q)
    (htake1 : ((p.parts.sort (· ≥ ·)).take (m + 1)).sum ≤ m * q + a)
    (htake2 : ((p.parts.sort (· ≥ ·)).take (m + 2)).sum ≤ m * q + a + b) :
    (frontierPart3 r m q a b c hc0 hcb hba haq hsum).Dominates p :=
  frontierPartList_dominates (by omega) (by simp; omega) (by simp [hba, hcb, hcb.trans hba])
    (by simp; omega) (by simp; omega) p hp fun j hj1 hj2 => by
      rcases (by simp at hj2; omega : j = 1 ∨ j = 2) with rfl | rfl
      · simpa using htake1
      · simpa [add_assoc] using htake2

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

private theorem colDim_ge_of_take_sum_le_even {r q n a b : ℕ} {ε : ℤˣ} (col : QuadColumn r)
    (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) (hn : 1 ≤ n) (hb0 : 0 < b) (hba : b ≤ a)
    (haq : a ≤ q) (hsum : (2 * n) * q + a + b = r)
    (htake : ((col.toPartition.parts.sort (· ≥ ·)).take (2 * n + 1)).sum ≤ (2 * n) * q + a) :
    ((a * (q - a) + b * (q - b) : ℕ) : ℤ) - ((q : ℤ) - (a : ℤ)) - (b : ℤ) ≤ col.dim ε q := by
  have hdom := frontierPart_dominates hb0 hba haq hsum col.toPartition hp htake
  obtain ⟨col', hcol', hle⟩ := exists_quadColumn_le_of_dominates (q := q) (ε := ε) hdom col rfl
  have hach : AchievableColDim ε q (frontierPart r (2 * n) q a b hb0 hba haq hsum)
      (col'.dim ε q) := hcol' ▸ achievableColDim_self ε q col'
  rw [achievableColDim_even_q_pair_zero (n := n) hn hb0 hba haq rfl] at hach
  obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
  rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> omega

/-! ### Non-negativity, minimal-column-dimension, and small-tail helpers -/

private theorem colDim_ge_of_even_nearQuot {r : ℕ} (c : QuadConfig r) (i : Fin 3)
    (hev : Even (nearQuot r (c.q i))) :
    |nearRem r (c.q i)| * ((c.q i : ℤ) - |nearRem r (c.q i)|) - (c.q i : ℤ) +
      |nearRem r (c.q i)| ≤ c.colDim i := by
  have h := quadMinColDim_le_colDim (c.q_pos i) c.eps (c.col i) (c.part_le i)
  rwa [quadMinColDim_eq_nearRem (c.q_pos i), ite_eq_left_iff.mpr fun hn => (hn hev).elim,
    ← QuadConfig.colDim_def] at h

private theorem colDim_ge_of_odd_nearQuot {r : ℕ} (c : QuadConfig r) (i : Fin 3)
    (hod : Odd (nearQuot r (c.q i))) :
    |nearRem r (c.q i)| * ((c.q i : ℤ) - |nearRem r (c.q i)|) - |nearRem r (c.q i)| ≤
      c.colDim i := by
  have h := quadMinColDim_le_colDim (c.q_pos i) c.eps (c.col i) (c.part_le i)
  rwa [quadMinColDim_eq_nearRem (c.q_pos i),
    ite_eq_right_iff.mpr fun hn => (Nat.not_even_iff_odd.mpr hod hn).elim,
    ← QuadConfig.colDim_def] at h

private theorem div_mod_of_eq {r q k m : ℕ} (hq : 0 < q) (hm : m < q) (h : r = k * q + m) :
    r / q = k ∧ r % q = m := by
  refine ⟨?_, ?_⟩
  · conv_lhs => arg 1; rw [h]
    rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hm, add_zero]
  · conv_lhs => arg 1; rw [h]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

private theorem colDim_ge_of_even_div_mod {r : ℕ} (c : QuadConfig r) (i : Fin 3) {k m : ℕ}
    (hk : k % 2 = 0) (hm : m < c.q i) (h : r = k * c.q i + m) :
    (m : ℤ) * ((c.q i : ℤ) - (m : ℤ)) - (c.q i : ℤ) + (m : ℤ) ≤ c.colDim i := by
  obtain ⟨hdiv, hmod⟩ := div_mod_of_eq (c.q_pos i) hm h
  have hle := quadMinColDim_le_colDim (c.q_pos i) c.eps (c.col i) (c.part_le i)
  rwa [quadMinColDim_def, hdiv, hmod, hk, ite_eq_left_iff.mpr (fun hn => (hn rfl).elim),
    ← QuadConfig.colDim_def] at hle

private theorem colDim_ge_of_odd_div_mod {r : ℕ} (c : QuadConfig r) (i : Fin 3) {k m : ℕ}
    (hk : k % 2 = 1) (hm : m < c.q i) (h : r = k * c.q i + m) :
    (m : ℤ) * ((c.q i : ℤ) - (m : ℤ)) - (m : ℤ) ≤ c.colDim i := by
  obtain ⟨hdiv, hmod⟩ := div_mod_of_eq (c.q_pos i) hm h
  have hle := quadMinColDim_le_colDim (c.q_pos i) c.eps (c.col i) (c.part_le i)
  rwa [quadMinColDim_def, hdiv, hmod, ite_eq_right_iff.mpr (by omega),
    ← QuadConfig.colDim_def] at hle

private theorem colDim_nonneg_of_ne_even_mul {r q : ℕ} (hq : 0 < q) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q)
    (hne : ∀ u : ℕ, 2 * u * q ≠ r) : 0 ≤ col.dim ε q := by
  by_contra hlt
  obtain ⟨hdvd, ⟨u, hu⟩, _, _⟩ := neg_colDim_imp hq ε col hp (lt_of_not_ge hlt)
  exact hne u (by rw [show 2 * u = r / q by omega]; exact Nat.div_mul_cancel hdvd)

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

private theorem quadConfig_setup_two_three {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hr : 48 ≤ r) (hn1 : nearQuot r (c.q 0) = 2) (hn2 : nearQuot r (c.q 1) = 3)
    (hc1 : |nearRem r (c.q 0)| ≤ 2) (hc2 : |nearRem r (c.q 1)| ≤ 3) :
    0 < c.q 0 ∧ 0 < c.q 1 ∧ 0 < c.q 2 ∧ c.q 0 + c.q 1 + c.q 2 = r ∧
      c.q 1 ≤ c.q 0 ∧ c.q 2 ≤ c.q 1 ∧
      2 * (c.q 0 : ℤ) + nearRem r (c.q 0) = (r : ℤ) ∧
      3 * (c.q 1 : ℤ) + nearRem r (c.q 1) = (r : ℤ) ∧
      c.dim = c.colDim 0 + c.colDim 1 + c.colDim 2 ∧
      0 ≤ c.colDim 1 ∧ -(r : ℤ) ≤ 6 * c.colDim 2 := by
  rw [QuadConfig.isOrdered_iff] at hord
  have hf1 := nearQuot_mul_add_nearRem r (c.q 0); rw [hn1] at hf1
  have hf2 := nearQuot_mul_add_nearRem r (c.q 1); rw [hn2] at hf2
  have hc1_b := abs_le.mp hc1; have hc2_b := abs_le.mp hc2
  have hsum := c.q_sum
  have hd1_nn : 0 ≤ c.colDim 1 := by
    rw [QuadConfig.colDim_def]
    refine colDim_nonneg_of_ne_even_mul (c.q_pos 1) c.eps (c.col 1) (c.part_le 1) fun u hu => ?_
    rcases (by omega : u ≤ 1 ∨ 2 ≤ u) with h1 | h2
    · have : 2 * u * c.q 1 ≤ 2 * c.q 1 := Nat.mul_le_mul_right _ (by omega); omega
    · have : 4 * c.q 1 ≤ 2 * u * c.q 1 := Nat.mul_le_mul_right _ (by omega); omega
  have hd2_lb : -(r : ℤ) ≤ 6 * c.colDim 2 := by
    by_cases hneg : c.colDim 2 < 0
    · rw [QuadConfig.colDim_def] at hneg ⊢
      obtain ⟨hdvd, ⟨u, hu⟩, _, hdim⟩ :=
        neg_colDim_imp (c.q_pos 2) c.eps (c.col 2) (c.part_le 2) hneg
      have hmul : 2 * u * c.q 2 = r := by
        rw [show 2 * u = r / c.q 2 by omega]; exact Nat.div_mul_cancel hdvd
      have hu3 : 3 ≤ u := by
        by_contra hlt
        have : 2 * u * c.q 2 ≤ 4 * c.q 2 := Nat.mul_le_mul_right _ (by omega)
        omega
      have h6q : 6 * c.q 2 ≤ r := by
        have : 6 * c.q 2 ≤ 2 * u * c.q 2 := Nat.mul_le_mul_right _ (by omega); omega
      rw [hdim]; omega
    · omega
  exact ⟨c.q_pos 0, c.q_pos 1, c.q_pos 2, hsum, hord.1, hord.2, hf1, hf2,
    c.dim_eq_sum_colDim, hd1_nn, hd2_lb⟩

/-! ### Single-column dimension classifications for Subsection 5.4 -/

/-- For $r = 3q + 1$ with $q \ge 4$, every column of width $q$ satisfies
$\Delta_i \le q$ or $\Delta_i \ge 3q - 8$. -/
private theorem colDim_three_mul_add_one {r q : ℕ} (hq : 4 ≤ q) (hr : r = 3 * q + 1) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q ≤ (q : ℤ) ∨ 3 * (q : ℤ) - 8 ≤ col.dim ε q := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 3).sum ≤ 2 * q + (q - 1)
  · right
    have hbd := colDim_ge_of_take_sum_le_even (n := 1) (a := q - 1) (b := 2) (ε := ε) col hp
      le_rfl (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 1) = 1 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] at hbd
    linarith
  · left
    obtain ⟨htk, hdr_sum⟩ :=
      sort_take_replicate_of_sum_ge 3 (by omega) col.toPartition hp (by omega)
    have hdr := pos_list_sum_eq_one (drop_parts_pos col.toPartition 3) (by omega)
    have hp_eq : col.toPartition.parts = Multiset.replicate 3 q + {1} := by
      rw [parts_eq_of_take_drop htk hdr, Multiset.coe_replicate]; rfl
    have hach := colDim_odd_q_singleton (n := 1) (a := 1) (by omega) (by omega) ε col hp_eq
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hach
    rcases hach with h | h <;> linarith

/-- For $r = 3q - 1$ with $q \ge 4$, every column of width $q$ satisfies
$\Delta_i \le q$ or $\Delta_i \ge 3q - 8$. -/
private theorem colDim_three_mul_sub_one {r q : ℕ} (hq : 4 ≤ q) (hr : r + 1 = 3 * q) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q ≤ (q : ℤ) ∨ 3 * (q : ℤ) - 8 ≤ col.dim ε q := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 3).sum ≤ 2 * q + (q - 2)
  · right
    have hbd := colDim_ge_of_take_sum_le_even (n := 1) (a := q - 2) (b := 1) (ε := ε) col hp
      le_rfl (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 2) = 2 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] at hbd
    linarith
  · left
    have htk_le_r : ((col.toPartition.parts.sort (· ≥ ·)).take 3).sum ≤ r :=
      ((List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq
        (Nat.Partition.sum_sort_parts col.toPartition)
    obtain ⟨htk, hdr_sum⟩ := sort_take_sub_one_of_sum_eq 3 (by omega) col.toPartition hp (by omega)
    have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition 3) (by omega)
    have hp_eq : col.toPartition.parts = Multiset.replicate 2 q + {q - 1} := by
      rw [parts_eq_of_take_drop htk hdr, Multiset.coe_nil, add_zero, ← Multiset.coe_add,
        Multiset.coe_replicate]; rfl
    have hach := achievableColDim_self ε q col
    rw [achievableColDim_even_q_singleton (n := 1) (k := q - 1) le_rfl (by omega) (by omega)
      hp_eq] at hach
    rw [show q - (q - 1) = 1 by omega] at hach
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hach
    rcases hach with h | h <;> linarith

/-- For $r = 6q - 2$ with $q \ge 4$, every column of width $q$ satisfies
$\Delta_i \le q$ or $\Delta_i \ge 3q - 6$. -/
private theorem colDim_six_mul_sub_two {r q : ℕ} (hq : 4 ≤ q) (hr : r + 2 = 6 * q) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q ≤ (q : ℤ) ∨ 3 * (q : ℤ) - 6 ≤ col.dim ε q := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 6).sum ≤ 5 * q + (q - 3)
  · right
    have hbd := colDim_ge_of_take_sum_le_odd (n := 2) (a := q - 3) (b := 1) (ε := ε) col hp
      (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 3) = 3 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 3 ≤ q)] at hbd
    linarith
  · have htk_le_r : ((col.toPartition.parts.sort (· ≥ ·)).take 6).sum ≤ r :=
      ((List.take_sublist _ _).sum_le_sum fun _ _ => Nat.zero_le _).trans_eq
        (Nat.Partition.sum_sort_parts col.toPartition)
    obtain ⟨htk_cases, hdr_sum⟩ :=
      sort_take_sub_two_of_sum_eq 6 (by omega) (by omega) col.toPartition hp (by omega)
    have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition 6) (by omega)
    rcases htk_cases with h1 | h2
    · have hp_eq : col.toPartition.parts = Multiset.replicate 5 q + {q - 2} := by
        rw [parts_eq_of_take_drop h1 hdr, Multiset.coe_nil, add_zero, ← Multiset.coe_add,
          Multiset.coe_replicate]; rfl
      have hach := colDim_odd_q_singleton (n := 2) (a := q - 2) (by omega) (by omega) ε col hp_eq
      rw [show q - (q - 2) = 2 by omega] at hach
      push_cast [Nat.cast_sub (by omega : 2 ≤ q)] at hach
      rcases hach with h | h <;> [right; left] <;> linarith
    · have hp_eq : col.toPartition.parts = Multiset.replicate 4 q + {q - 1, q - 1} := by
        rw [parts_eq_of_take_drop h2 hdr, Multiset.coe_nil, add_zero, ← Multiset.coe_add,
          Multiset.coe_replicate]; rfl
      have hach := achievableColDim_self ε q col
      rw [achievableColDim_even_q_pair_zero (n := 2) (a := q - 1) (b := q - 1) (by omega)
        (by omega) le_rfl (by omega) hp_eq] at hach
      obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
      rw [show q - (q - 1) = 1 by omega] at hd
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hd
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        [right; left; right; left] <;> linarith

/-- For $r = 6q + 2$ with $q \ge 4$, every column of width $q$ satisfies
$\Delta_i \le q$ or $\Delta_i \ge 3q - 6$. -/
private theorem colDim_six_mul_add_two {r q : ℕ} (hq : 4 ≤ q) (hr : r = 6 * q + 2) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    col.dim ε q ≤ (q : ℤ) ∨ 3 * (q : ℤ) - 6 ≤ col.dim ε q := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 6).sum ≤ 5 * q + (q - 1)
  · right
    have hbd := colDim_ge_of_take_sum_le_odd (n := 2) (a := q - 1) (b := 3) (ε := ε) col hp
      (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 1) = 1 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 3 ≤ q)] at hbd
    linarith
  · obtain ⟨htk, hdr_sum⟩ :=
      sort_take_replicate_of_sum_ge 6 (by omega) col.toPartition hp (by omega)
    rcases pos_list_sum_eq_two (drop_parts_pos col.toPartition 6) (by omega) with hdr | hdr
    · have hp_eq : col.toPartition.parts = Multiset.replicate 6 q + {2} := by
        rw [parts_eq_of_take_drop htk hdr, Multiset.coe_replicate]; rfl
      have hach := achievableColDim_self ε q col
      rw [achievableColDim_even_q_singleton (n := 3) (k := 2) (by omega) (by omega)
        (by omega) hp_eq] at hach
      push_cast [Nat.cast_sub (by omega : 2 ≤ q)] at hach
      rcases hach with h | h <;> [right; left] <;> linarith
    · have hp_eq : col.toPartition.parts = Multiset.replicate 6 q + {1, 1} := by
        rw [parts_eq_of_take_drop htk hdr, Multiset.coe_replicate]; rfl
      have hach := achievableColDim_self ε q col
      rw [achievableColDim_even_q_pair_zero (n := 3) (a := 1) (b := 1) (by omega) (by omega)
        le_rfl (by omega) hp_eq] at hach
      obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hd
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        [right; right; left; left] <;> linarith

/-- For $r = 2q$ with $q \ge 4$, either `col` has partition $(q, q)$ and $\Delta = -q$,
or $\Delta \ge q$. -/
private theorem colDim_two_mul_exact {r q : ℕ} (hq : 4 ≤ q) (hr : r = 2 * q) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    (col.toPartition.parts = {q, q} ∧ col.dim ε q = -(q : ℤ)) ∨ (q : ℤ) ≤ col.dim ε q := by
  by_cases hneg : col.dim ε q < 0
  · left
    obtain ⟨_, _, hparts, hdim⟩ := neg_colDim_imp (by omega) ε col hp hneg
    rw [show r / q = 2 by rw [hr, Nat.mul_div_cancel 2 (by omega)]] at hparts
    exact ⟨hparts, hdim⟩
  · right
    by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 2).sum ≤ (2 * 0 + 1) * q + (q - 1)
    · have hbd := colDim_ge_of_take_sum_le_odd (n := 0) (a := q - 1) (b := 1) (ε := ε) col hp
        (by omega) (by omega) (by omega) (by omega) htake
      rw [show q - (q - 1) = 1 by omega] at hbd
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hbd
      linarith
    · obtain ⟨htk, hdr_sum⟩ :=
        sort_take_replicate_of_sum_ge 2 (by omega) col.toPartition hp (by omega)
      have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition 2) (by omega)
      have hp_eq : col.toPartition.parts = Multiset.replicate 2 q := by
        rw [parts_eq_of_take_drop htk hdr, Multiset.coe_nil, add_zero, Multiset.coe_replicate]
      rcases colDim_even_q_only (n := 1) le_rfl (by omega) ε col hp_eq with h | h <;> omega

/-- For $r = 3q$ with $q \ge 4$, every column of width $q$ satisfies either:
(1) partition $(q, q, q)$ and $\Delta = 0$, (2) $2q - 4 \le \Delta \le 2q$, or
(3) $4q - 12 \le \Delta$. -/
private theorem colDim_three_mul_exact {r q : ℕ} (hq : 4 ≤ q) (hr : r = 3 * q) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ q) :
    (col.toPartition.parts = Multiset.replicate 3 q ∧ col.dim ε q = 0) ∨
      (2 * (q : ℤ) - 4 ≤ col.dim ε q ∧ col.dim ε q ≤ 2 * (q : ℤ)) ∨
      4 * (q : ℤ) - 12 ≤ col.dim ε q := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 3).sum ≤ 2 * q + (q - 2)
  · right; right
    have hbd := colDim_ge_of_take_sum_le_even (n := 1) (a := q - 2) (b := 2) (ε := ε) col hp
      le_rfl (by omega) (by omega) (by omega) (by omega) htake
    rw [show q - (q - 2) = 2 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 2 ≤ q)] at hbd
    linarith
  · have htk_ub := sort_take_sum_le col.toPartition hp 3
    rcases (by omega : ((col.toPartition.parts.sort (· ≥ ·)).take 3).sum = 3 * q ∨
        ((col.toPartition.parts.sort (· ≥ ·)).take 3).sum + 1 = 3 * q) with hsum0 | hsum1
    · left
      obtain ⟨htk, hdr_sum⟩ :=
        sort_take_replicate_of_sum_ge 3 (by omega) col.toPartition hp (by omega)
      have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition 3) (by omega)
      have hp_eq : col.toPartition.parts = Multiset.replicate 3 q := by
        rw [parts_eq_of_take_drop htk hdr, Multiset.coe_nil, add_zero, Multiset.coe_replicate]
      exact ⟨hp_eq, colDim_odd_q_only (n := 1) (by omega) ε col hp_eq⟩
    · right; left
      obtain ⟨htk, hdr_sum⟩ := sort_take_sub_one_of_sum_eq 3 (by omega) col.toPartition hp hsum1
      have hdr := pos_list_sum_eq_one (drop_parts_pos col.toPartition 3) (by omega)
      have hp_eq : col.toPartition.parts = Multiset.replicate 2 q + {q - 1, 1} := by
        rw [parts_eq_of_take_drop htk hdr, ← Multiset.coe_add, Multiset.coe_replicate, add_assoc]
        rfl
      have hach := achievableColDim_self ε q col
      rw [achievableColDim_even_q_pair_zero (n := 1) (a := q - 1) (b := 1) le_rfl (by omega)
        (by omega) (by omega) hp_eq] at hach
      obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
      rw [show q - (q - 1) = 1 by omega] at hd
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hd
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> omega

private theorem colDim_six_mul_k2_b2 {r t : ℕ} (ht : 8 ≤ t) (ε : ℤˣ) (col : QuadColumn r)
    (hp_eq : col.toPartition.parts = Multiset.replicate 4 t + {t - 1, t - 1, 1, 1}) :
    ((t : ℤ) ≤ col.dim ε t ∧ col.dim ε t ≤ 3 * (t : ℤ)) ∨
      5 * (t : ℤ) - 10 ≤ col.dim ε t := by
  have hfl : ((List.replicate 4 t ++ [t - 1, t - 1, 1, 1, 0]).filter (· ≠ 0) : Multiset ℕ) =
      col.toPartition.parts :=
    hp_eq ▸ filter_replicate_append (by omega) [t - 1, t - 1, 1, 1, 0]
      (by simp [show t - 1 ≠ 0 by omega]; rfl)
  have hale : ∀ x ∈ ([t - 1, t - 1, 1, 1, 0] : List ℕ), x ≤ t := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  have hpw : ([t - 1, t - 1, 1, 1, 0] : List ℕ).Pairwise (· ≥ ·) := by simp; omega
  have hbox := columnBoxDim_replicate_append (p := col.toPartition) hale hfl
  have hach := achievableColDim_self ε t col
  rw [achievableColDim_even_q (n := 2) (m := 2) (by omega) hpw hale rfl hfl, hbox] at hach
  obtain ⟨s0, s, hs0, hs, hd⟩ := hach
  simp only [List.map_cons, List.map_nil, zero_mul, List.sum_cons, List.sum_nil, add_zero,
    Fin.sum_univ_two, Fin.val_zero, Fin.val_one, mul_zero, mul_one, List.getElem_cons_zero,
    List.getElem_cons_succ, Nat.cast_zero, sub_zero, show t - (t - 1) = 1 by omega] at hd
  push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hd
  rcases hs0 with rfl | rfl <;> rcases hs 0 with h1 | h1 <;> rcases hs 1 with h2 | h2 <;>
    rw [h1, h2] at hd <;> [right; right; left; left; right; right; left; left] <;> omega

private theorem colDim_six_mul_sum_sub_three {r t : ℕ} (ht : 8 ≤ t) (hr : r = 6 * t) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ t)
    (hsum6 : ((col.toPartition.parts.sort (· ≥ ·)).take 6).sum + 3 = 6 * t) :
    (col.dim ε t = 5 * (t : ℤ) - 12 ∧
      col.toPartition.parts = Multiset.replicate 5 t + {t - 3, 3}) ∨
      5 * (t : ℤ) - 10 ≤ col.dim ε t := by
  set l := col.toPartition.parts.sort (· ≥ ·) with hl_def
  change (l.take 6).sum + 3 = 6 * t at hsum6
  by_cases h5 : (l.take 5).sum ≤ 4 * t + (t - 1)
  · right
    have hdom := frontierPart3_dominates (m := 4) (q := t) (a := t - 1) (b := t - 2) (c := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) col.toPartition hp
      (by rwa [← hl_def]) (by rw [← hl_def, show 4 + 2 = 6 by rfl]; omega)
    obtain ⟨col', hcol', hle⟩ := exists_quadColumn_le_of_dominates (q := t) (ε := ε) hdom col rfl
    have hach : AchievableColDim ε t
        (frontierPart3 r 4 t (t - 1) (t - 2) 3 (by omega) (by omega) (by omega) (by omega)
          (by omega)) (col'.dim ε t) := hcol' ▸ achievableColDim_self ε t col'
    rw [achievableColDim_even_q_triple (n := 2) (a := t - 1) (b := t - 2) (c := 3) (by omega)
      (by omega) (by omega) (by omega) (by omega) rfl] at hach
    obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
    rw [show t - (t - 1) = 1 by omega, show t - (t - 2) = 2 by omega] at hd
    push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 2 ≤ t),
      Nat.cast_sub (by omega : 3 ≤ t)] at hd
    rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> omega
  · by_cases h7 : (l.take 7).sum ≤ 5 * t + (t - 3) + 2
    · right
      have hdom := frontierPart3_dominates (m := 5) (q := t) (a := t - 3) (b := 2) (c := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) col.toPartition hp
        (by rw [← hl_def, show 5 + 1 = 6 by rfl]; omega) (by rwa [← hl_def])
      obtain ⟨col', hcol', hle⟩ := exists_quadColumn_le_of_dominates (q := t) (ε := ε) hdom col rfl
      have hach : AchievableColDim ε t
          (frontierPart3 r 5 t (t - 3) 2 1 (by omega) (by omega) (by omega) (by omega)
            (by omega)) (col'.dim ε t) := hcol' ▸ achievableColDim_self ε t col'
      rw [achievableColDim_odd_q_triple (n := 2) (a := t - 3) (b := 2) (c := 1) (by omega)
        (by omega) (by omega) (by omega) rfl] at hach
      obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
      rw [show t - (t - 3) = 3 by omega] at hd
      push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 2 ≤ t),
        Nat.cast_sub (by omega : 3 ≤ t)] at hd
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> omega
    · obtain ⟨htk5, hdr5_sum⟩ :=
        sort_take_replicate_of_sum_ge 5 (by omega) col.toPartition hp (by rw [← hl_def]; omega)
      have hl_sum : l.sum = r := Nat.Partition.sum_sort_parts col.toPartition
      have hdr5_pos : ∀ x ∈ l.drop 5, 0 < x := drop_parts_pos col.toPartition 5
      have hl_eq : l = List.replicate 5 t ++ l.drop 5 := by
        rw [← htk5, List.take_append_drop]
      cases hd5 : l.drop 5 with
      | nil => rw [hd5] at hdr5_sum; simp at hdr5_sum; omega
      | cons x rest =>
        have htk6 : l.take 6 = List.replicate 5 t ++ [x] := by
          rw [hl_eq, hd5, List.take_append, List.length_replicate,
            List.take_of_length_le (by rw [List.length_replicate]; omega),
            show 6 - 5 = 1 by omega]; rfl
        have hx_eq : x = t - 3 := by
          have := congrArg List.sum htk6
          rw [List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton] at this
          omega
        cases rest with
        | nil =>
          rw [hd5] at hdr5_sum; simp only [List.sum_singleton] at hdr5_sum; omega
        | cons y u =>
          have htk7 : l.take 7 = List.replicate 5 t ++ [x, y] := by
            rw [hl_eq, hd5, List.take_append, List.length_replicate,
              List.take_of_length_le (by rw [List.length_replicate]; omega),
              show 7 - 5 = 2 by omega]; rfl
          have htk7_sum : (l.take 7).sum = 5 * t + x + y := by
            rw [htk7, List.sum_append, List.sum_replicate, smul_eq_mul]
            simp only [List.sum_cons, List.sum_nil, add_zero]; omega
          have hsum_rest : x + y + u.sum = t := by
            rw [hd5] at hdr5_sum; simp only [List.sum_cons] at hdr5_sum; omega
          have hy_eq : y = 3 := by omega
          have hu_nil : u = [] := pos_list_sum_eq_zero
            (fun z hz => hdr5_pos z (by rw [hd5]; simp [hz])) (by omega)
          subst hu_nil
          have hp_eq : col.toPartition.parts = Multiset.replicate 5 t + {t - 3, 3} := by
            rw [← Multiset.sort_eq col.toPartition.parts (· ≥ ·)]
            change (l : Multiset ℕ) = _
            rw [hl_eq, hd5, hx_eq, hy_eq, ← Multiset.coe_add, Multiset.coe_replicate]; rfl
          have hach := achievableColDim_self ε t col
          rw [achievableColDim_odd_q_pair (n := 2) (a := t - 3) (b := 3) (by omega) (by omega)
            (by omega) hp_eq] at hach
          rw [show t - (t - 3) = 3 by omega] at hach
          push_cast [Nat.cast_sub (by omega : 3 ≤ t)] at hach
          rcases hach with h | h
          · exact Or.inr (by omega)
          · exact Or.inl ⟨by linarith, hp_eq⟩

/-- Full classification of column dimensions for $r = 6t$ ($t \ge 8$) and width $t$:
either $\Delta_3 = -t$, or $t \le \Delta_3 \le 3t$, or $\Delta_3 = 5t - 12$ on one of the two
extremal partitions of `ex_mincases`, or $\Delta_3 \ge 5t - 10$. -/
private theorem colDim_six_mul_exact {r t : ℕ} (ht : 8 ≤ t) (hr : r = 6 * t) (ε : ℤˣ)
    (col : QuadColumn r) (hp : ∀ x ∈ col.toPartition.parts, x ≤ t) :
    col.dim ε t = -(t : ℤ) ∨
      ((t : ℤ) ≤ col.dim ε t ∧ col.dim ε t ≤ 3 * (t : ℤ)) ∨
      (col.dim ε t = 5 * (t : ℤ) - 12 ∧
        (col.toPartition.parts = Multiset.replicate 5 t + {t - 2, 2} ∨
         col.toPartition.parts = Multiset.replicate 5 t + {t - 3, 3})) ∨
      5 * (t : ℤ) - 10 ≤ col.dim ε t := by
  by_cases htake : ((col.toPartition.parts.sort (· ≥ ·)).take 6).sum ≤ 5 * t + (t - 4)
  · right; right; right
    have hbd := colDim_ge_of_take_sum_le_odd (n := 2) (a := t - 4) (b := 4) (ε := ε) col hp
      (by omega) (by omega) (by omega) (by omega) htake
    rw [show t - (t - 4) = 4 by omega] at hbd
    push_cast [Nat.cast_sub (by omega : 4 ≤ t)] at hbd
    omega
  · have htk_ub := sort_take_sum_le col.toPartition hp 6
    rcases (by omega : ((col.toPartition.parts.sort (· ≥ ·)).take 6).sum = 6 * t ∨
        ((col.toPartition.parts.sort (· ≥ ·)).take 6).sum + 1 = 6 * t ∨
        ((col.toPartition.parts.sort (· ≥ ·)).take 6).sum + 2 = 6 * t ∨
        ((col.toPartition.parts.sort (· ≥ ·)).take 6).sum + 3 = 6 * t) with
      hsum0 | hsum1 | hsum2 | hsum3
    · obtain ⟨htk, hdr_sum⟩ :=
        sort_take_replicate_of_sum_ge 6 (by omega) col.toPartition hp (by omega)
      have hdr := pos_list_sum_eq_zero (drop_parts_pos col.toPartition 6) (by omega)
      have hp_eq : col.toPartition.parts = Multiset.replicate 6 t := by
        rw [parts_eq_of_take_drop htk hdr, Multiset.coe_nil, add_zero, Multiset.coe_replicate]
      rcases colDim_even_q_only (n := 3) (by omega) (by omega) ε col hp_eq with h | h
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inl h
    · obtain ⟨htk, hdr_sum⟩ := sort_take_sub_one_of_sum_eq 6 (by omega) col.toPartition hp hsum1
      have hdr := pos_list_sum_eq_one (drop_parts_pos col.toPartition 6) (by omega)
      have hp_eq : col.toPartition.parts = Multiset.replicate 5 t + {t - 1, 1} := by
        rw [parts_eq_of_take_drop htk hdr, ← Multiset.coe_add, Multiset.coe_replicate, add_assoc]
        rfl
      have hach := achievableColDim_self ε t col
      rw [achievableColDim_odd_q_pair (n := 2) (a := t - 1) (b := 1) (by omega) (by omega)
        (by omega) hp_eq] at hach
      rw [show t - (t - 1) = 1 by omega] at hach
      push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hach
      rcases hach with h | h <;> exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · obtain ⟨htk_cases, hdr_sum⟩ :=
        sort_take_sub_two_of_sum_eq 6 (by omega) (by omega) col.toPartition hp hsum2
      have hdrop_cases := pos_list_sum_eq_two (drop_parts_pos col.toPartition 6) (by omega)
      rcases htk_cases with htk1 | htk2 <;> rcases hdrop_cases with hdr1 | hdr2
      · have hp_eq : col.toPartition.parts = Multiset.replicate 5 t + {t - 2, 2} := by
          rw [parts_eq_of_take_drop htk1 hdr1, ← Multiset.coe_add, Multiset.coe_replicate,
            add_assoc]; rfl
        have hach := achievableColDim_self ε t col
        rw [achievableColDim_odd_q_pair (n := 2) (a := t - 2) (b := 2) (by omega) (by omega)
          (by omega) hp_eq] at hach
        rw [show t - (t - 2) = 2 by omega] at hach
        push_cast [Nat.cast_sub (by omega : 2 ≤ t)] at hach
        rcases hach with h | h
        · exact Or.inr (Or.inr (Or.inl ⟨by linarith, Or.inl hp_eq⟩))
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · have hp_eq : col.toPartition.parts = Multiset.replicate 5 t + {t - 2, 1, 1} := by
          rw [parts_eq_of_take_drop htk1 hdr2, ← Multiset.coe_add, Multiset.coe_replicate,
            add_assoc]; rfl
        have hach := achievableColDim_self ε t col
        rw [achievableColDim_odd_q_triple (n := 2) (a := t - 2) (b := 1) (c := 1) (by omega)
          le_rfl (by omega) (by omega) hp_eq] at hach
        obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
        rw [show t - (t - 2) = 2 by omega] at hd
        push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 2 ≤ t)] at hd
        rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · have hp_eq : col.toPartition.parts = Multiset.replicate 4 t + {t - 1, t - 1, 2} := by
          rw [parts_eq_of_take_drop htk2 hdr1, ← Multiset.coe_add, Multiset.coe_replicate,
            add_assoc]; rfl
        have hach := achievableColDim_self ε t col
        rw [achievableColDim_even_q_triple (n := 2) (a := t - 1) (b := t - 1) (c := 2) (by omega)
          (by omega) (by omega) le_rfl (by omega) hp_eq] at hach
        obtain ⟨s0, s1, hs0, hs1, hd⟩ := hach
        rw [show t - (t - 1) = 1 by omega] at hd
        push_cast [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub (by omega : 2 ≤ t)] at hd
        rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · have hp_eq : col.toPartition.parts = Multiset.replicate 4 t + {t - 1, t - 1, 1, 1} := by
          rw [parts_eq_of_take_drop htk2 hdr2, ← Multiset.coe_add, Multiset.coe_replicate,
            add_assoc]; rfl
        rcases colDim_six_mul_k2_b2 ht ε col hp_eq with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
    · rcases colDim_six_mul_sum_sub_three ht hr ε col hp hsum3 with ⟨hd, hp3⟩ | hge
      · exact Or.inr (Or.inr (Or.inl ⟨hd, Or.inr hp3⟩))
      · exact Or.inr (Or.inr (Or.inr hge))

/-! ### Subsection 5.4: `(n_1, n_2) = (2, 3)` -/

private theorem quadCases_two_three_abs2 {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hr : 48 ≤ r) (hn1 : nearQuot r (c.q 0) = 2) (hn2 : nearQuot r (c.q 1) = 3)
    (hc1 : |nearRem r (c.q 0)| ≤ 2) (hc2 : |nearRem r (c.q 1)| ≤ 3)
    (habs : nearRem r (c.q 0) = 2 ∨ nearRem r (c.q 0) = -2) :
    (r : ℤ) - 36 < 3 * c.dim := by
  obtain ⟨_, _, _, _, _, _, hf1, _, hsum_dim, hd1_nn, hd2_lb⟩ :=
    quadConfig_setup_two_three c hord hr hn1 hn2 hc1 hc2
  have hd0_min := colDim_ge_of_even_nearQuot c 0 (by rw [hn1]; exact ⟨1, rfl⟩)
  rcases habs with h1 | h1 <;> rw [h1] at hd0_min hf1 <;> norm_num at hd0_min <;> omega

private theorem quadCases_two_three_abs1 {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hr : 48 ≤ r) (hn1 : nearQuot r (c.q 0) = 2) (hn2 : nearQuot r (c.q 1) = 3)
    (hc1 : |nearRem r (c.q 0)| ≤ 2) (hc2 : |nearRem r (c.q 1)| ≤ 3)
    (habs : nearRem r (c.q 0) = 1 ∨ nearRem r (c.q 0) = -1) :
    (r : ℤ) - 36 < 3 * c.dim := by
  obtain ⟨_, _, _, hqsum, _, _, hf1, hf2, hsum_dim, hd1_nn, _⟩ :=
    quadConfig_setup_two_three c hord hr hn1 hn2 hc1 hc2
  have hc2_b := abs_le.mp hc2
  have hodd : r % 2 = 1 := by rcases habs with h1 | h1 <;> omega
  have hnn (i : Fin 3) : 0 ≤ c.colDim i := by
    rw [QuadConfig.colDim_def]
    refine colDim_nonneg_of_ne_even_mul (c.q_pos i) c.eps (c.col i) (c.part_le i) fun u hu => ?_
    have hev : (2 * u * c.q i) % 2 = 0 := by rw [mul_assoc]; simp
    omega
  have hd0_nn := hnn 0; have hd2_nn := hnn 2
  have hmin1 := colDim_ge_of_odd_nearQuot c 1 (by rw [hn2]; exact ⟨1, rfl⟩)
  by_cases h2z : nearRem r (c.q 1) = 0
  · rcases habs with h1 | h1
    · have hmin2 := colDim_ge_of_odd_div_mod c 2 (k := 5) (m := c.q 2 - 3) rfl
        (by omega) (by omega)
      push_cast [Nat.cast_sub (by omega : 3 ≤ c.q 2)] at hmin2; linarith
    · have hmin2 := colDim_ge_of_even_div_mod c 2 (k := 6) (m := 3) rfl (by omega) (by omega)
      norm_num at hmin2; omega
  · rcases (by omega : nearRem r (c.q 1) = 3 ∨ nearRem r (c.q 1) = -3 ∨
        nearRem r (c.q 1) = 2 ∨ nearRem r (c.q 1) = -2 ∨
        nearRem r (c.q 1) = 1 ∨ nearRem r (c.q 1) = -1) with h2 | h2 | h2 | h2 | h2 | h2 <;>
      · rw [h2] at hmin1 hf2; norm_num at hmin1; omega

private theorem quadCases_two_three_zero_nz {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hr : 48 ≤ r) (hpos : 0 < c.dim) (hn1 : nearQuot r (c.q 0) = 2)
    (hn2 : nearQuot r (c.q 1) = 3) (hc1 : |nearRem r (c.q 0)| ≤ 2)
    (hc2 : |nearRem r (c.q 1)| ≤ 3) (h1 : nearRem r (c.q 0) = 0)
    (h2ne : nearRem r (c.q 1) ≠ 0) :
    (r : ℤ) - 36 < 3 * c.dim := by
  obtain ⟨_, _, _, hqsum, _, _, hf1, hf2, hsum_dim, hd1_nn, _⟩ :=
    quadConfig_setup_two_three c hord hr hn1 hn2 hc1 hc2
  have hc2_b := abs_le.mp hc2
  have hd0_min := colDim_ge_of_even_div_mod c 0 (k := 2) (m := 0) rfl (by omega) (by omega)
  norm_num at hd0_min
  have hd2_nn : 0 ≤ c.colDim 2 := by
    rw [QuadConfig.colDim_def]
    refine colDim_nonneg_of_ne_even_mul (c.q_pos 2) c.eps (c.col 2) (c.part_le 2) fun u hu => ?_
    rcases (by omega : u ≤ 2 ∨ u = 3 ∨ 4 ≤ u) with hlo | rfl | hhi
    · have : 2 * u * c.q 2 ≤ 4 * c.q 2 := Nat.mul_le_mul_right _ (by omega); omega
    · omega
    · have : 8 * c.q 2 ≤ 2 * u * c.q 2 := Nat.mul_le_mul_right _ (by omega); omega
  have hmin1 := colDim_ge_of_odd_nearQuot c 1 (by rw [hn2]; exact ⟨1, rfl⟩)
  rcases (by omega : (nearRem r (c.q 1) = 3 ∨ nearRem r (c.q 1) = -3) ∨
      nearRem r (c.q 1) = 2 ∨ nearRem r (c.q 1) = -2 ∨
      nearRem r (c.q 1) = 1 ∨ nearRem r (c.q 1) = -1) with (h2 | h2) | h2 | h2 | h2 | h2
  · rw [h2] at hmin1 hf2; norm_num at hmin1; omega
  · rw [h2] at hmin1 hf2; norm_num at hmin1; omega
  · rw [h2] at hmin1 hf2; norm_num at hmin1
    have hmin2 := colDim_ge_of_odd_div_mod c 2 (k := 5) (m := c.q 2 - 4) rfl (by omega) (by omega)
    push_cast [Nat.cast_sub (by omega : 4 ≤ c.q 2)] at hmin2; linarith
  · rw [h2] at hmin1 hf2; norm_num at hmin1
    have hmin2 := colDim_ge_of_even_div_mod c 2 (k := 6) (m := 4) rfl (by omega) (by omega)
    norm_num at hmin2; omega
  · rw [h2] at hmin1 hf2; norm_num at hmin1
    have hmin2 := colDim_ge_of_odd_div_mod c 2 (k := 5) (m := c.q 2 - 2) rfl (by omega) (by omega)
    push_cast [Nat.cast_sub (by omega : 2 ≤ c.q 2)] at hmin2
    by_cases hneg0 : c.colDim 0 < 0
    · obtain ⟨_, hcd0⟩ := ordered_col0_neg_colDim c hord hneg0
      have hd0 : c.colDim 0 = -(c.q 0 : ℤ) := by rw [hcd0, show r / 2 = c.q 0 by omega]
      have hd1 := colDim_three_mul_add_one (by omega) (by omega) c.eps (c.col 1) (c.part_le 1)
      have hd2 := colDim_six_mul_sub_two (by omega) (by omega) c.eps (c.col 2) (c.part_le 2)
      rw [← QuadConfig.colDim_def] at hd1 hd2
      rcases hd1 with h1' | h1' <;> rcases hd2 with h2' | h2' <;> omega
    · omega
  · rw [h2] at hmin1 hf2; norm_num at hmin1
    have hmin2 := colDim_ge_of_even_div_mod c 2 (k := 6) (m := 2) rfl (by omega) (by omega)
    norm_num at hmin2
    by_cases hneg0 : c.colDim 0 < 0
    · obtain ⟨_, hcd0⟩ := ordered_col0_neg_colDim c hord hneg0
      have hd0 : c.colDim 0 = -(c.q 0 : ℤ) := by rw [hcd0, show r / 2 = c.q 0 by omega]
      have hd1 := colDim_three_mul_sub_one (by omega) (by omega) c.eps (c.col 1) (c.part_le 1)
      have hd2 := colDim_six_mul_add_two (by omega) (by omega) c.eps (c.col 2) (c.part_le 2)
      rw [← QuadConfig.colDim_def] at hd1 hd2
      rcases hd1 with h1' | h1' <;> rcases hd2 with h2' | h2' <;> omega
    · omega

private theorem quadCases_two_three_zero_zero {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hr : 48 ≤ r) (hpos : 0 < c.dim) (hn1 : nearQuot r (c.q 0) = 2)
    (hn2 : nearQuot r (c.q 1) = 3) (hc1 : |nearRem r (c.q 0)| ≤ 2)
    (hc2 : |nearRem r (c.q 1)| ≤ 3) (h1 : nearRem r (c.q 0) = 0)
    (h2 : nearRem r (c.q 1) = 0) :
    (r : ℤ) - 36 ≤ 3 * c.dim ∧ ((r : ℤ) - 36 = 3 * c.dim ↔ IsExMinCase c) := by
  obtain ⟨_, _, _, hqsum, _, _, hf1, hf2, hsum_dim, hd1_nn, hd2_lb⟩ :=
    quadConfig_setup_two_three c hord hr hn1 hn2 hc1 hc2
  set t := c.q 2
  obtain ⟨ht, hr6, hq0, hq1, hdiv2, hdiv3, hdiv6⟩ :
      8 ≤ t ∧ r = 6 * t ∧ c.q 0 = 3 * t ∧ c.q 1 = 2 * t ∧
        r / 2 = 3 * t ∧ r / 3 = 2 * t ∧ r / 6 = t := by omega
  have hcol0 := colDim_two_mul_exact (by omega) (by omega) c.eps (c.col 0) (c.part_le 0)
  have hcol1 := colDim_three_mul_exact (by omega) (by omega) c.eps (c.col 1) (c.part_le 1)
  have hcol2 := colDim_six_mul_exact ht hr6 c.eps (c.col 2) (c.part_le 2)
  rw [← QuadConfig.colDim_def] at hcol0 hcol1 hcol2
  have hmain : (r : ℤ) - 36 < 3 * c.dim ∨ IsExMinCase c := by
    rcases hcol0 with ⟨hp0, hd0⟩ | hd0
    · rcases hcol1 with ⟨hp1, hd1⟩ | ⟨hd1a, hd1b⟩ | hd1
      · rcases hcol2 with hd2 | ⟨_, hd2b⟩ | ⟨hd2, hp2⟩ | hd2
        · exfalso; omega
        · exfalso; omega
        · right; rw [isExMinCase_iff]
          refine ⟨⟨t, hr6⟩, by omega, hord, by omega, by omega, by omega,
            by rwa [hdiv2, ← hq0], by rwa [hdiv3, ← hq1], by rwa [hdiv6],
            by rw [hd0, hdiv2, hq0], hd1, by rw [hd2, hdiv6]⟩
        · left; omega
      · rcases hcol2 with hd2 | ⟨hd2a, _⟩ | ⟨hd2, _⟩ | hd2 <;> [exfalso; left; left; left] <;> omega
      · left; omega
    · left; omega
  rcases hmain with hlt | hex
  · exact ⟨hlt.le, ⟨fun heq => by omega, fun hex' => by have := hex'.dim_eq.1; omega⟩⟩
  · have hdim_eq := hex.dim_eq.1
    exact ⟨by omega, ⟨fun _ => hex, fun _ => hdim_eq.symm⟩⟩

/-- For any ordered `QuadConfig r` with $r \ge 48$, $\Delta > 0$, $(n_1, n_2) = (2, 3)$,
$|c_1| \le 2$, and $|c_2| \le 3$, we have $r - 36 \le 3 \Delta$, with equality if and only if
`IsExMinCase c`. -/
theorem quadCases_two_three {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered) (hr : 48 ≤ r)
    (hpos : 0 < c.dim)
    (hn1 : nearQuot r (c.q 0) = 2) (hn2 : nearQuot r (c.q 1) = 3)
    (hc1 : |nearRem r (c.q 0)| ≤ 2) (hc2 : |nearRem r (c.q 1)| ≤ 3) :
    (r : ℤ) - 36 ≤ 3 * c.dim ∧ ((r : ℤ) - 36 = 3 * c.dim ↔ IsExMinCase c) := by
  have hc1_b := abs_le.mp hc1
  have hstrict_imp (h : (r : ℤ) - 36 < 3 * c.dim) :
      (r : ℤ) - 36 ≤ 3 * c.dim ∧ ((r : ℤ) - 36 = 3 * c.dim ↔ IsExMinCase c) :=
    ⟨h.le, ⟨fun heq => by omega, fun hex => by have := hex.dim_eq.1; omega⟩⟩
  rcases (by omega : (nearRem r (c.q 0) = 2 ∨ nearRem r (c.q 0) = -2) ∨
      (nearRem r (c.q 0) = 1 ∨ nearRem r (c.q 0) = -1) ∨
      nearRem r (c.q 0) = 0) with h2 | h1 | h0
  · exact hstrict_imp (quadCases_two_three_abs2 c hord hr hn1 hn2 hc1 hc2 h2)
  · exact hstrict_imp (quadCases_two_three_abs1 c hord hr hn1 hn2 hc1 hc2 h1)
  · by_cases h2z : nearRem r (c.q 1) = 0
    · exact quadCases_two_three_zero_zero c hord hr hpos hn1 hn2 hc1 hc2 h0 h2z
    · exact hstrict_imp (quadCases_two_three_zero_nz c hord hr hpos hn1 hn2 hc1 hc2 h0 h2z)

/-! ### Main combinatorial quadratic bound theorems (Theorem 4.9 / Theorem 2.18) -/

private theorem ordered_quadConfig_bound_and_eq {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hdim : 4 ≤ c.dim) :
    (r : ℤ) ≤ 3 * c.dim + 36 ∧ ((r : ℤ) = 3 * c.dim + 36 ↔ IsExMinCase c) := by
  by_cases hr48 : 48 ≤ r
  · by_cases hle : 3 * c.dim ≤ (r : ℤ) - 36
    · obtain ⟨hpair, hc1, hc2⟩ := prop_nnpair c hord hr48 hle
      have hpos : 0 < c.dim := by omega
      rcases hpair with hp | hp | hp | hp
      · obtain ⟨hn1, hn2⟩ := Prod.mk.inj hp; rw [hn1] at hc1; rw [hn2] at hc2
        have := quadCases_two_two c hord hr48 hpos hn1 hn2 hc1 hc2; omega
      · obtain ⟨hn1, hn2⟩ := Prod.mk.inj hp; rw [hn1] at hc1; rw [hn2] at hc2
        have := quadCases_three_three c hord hr48 hpos hn1 hn2 hc1 hc2; omega
      · obtain ⟨hn1, hn2⟩ := Prod.mk.inj hp; rw [hn1] at hc1; rw [hn2] at hc2
        have := quadCases_two_four c hord hr48 hpos hn1 hn2 hc1 hc2; omega
      · obtain ⟨hn1, hn2⟩ := Prod.mk.inj hp; rw [hn1] at hc1; rw [hn2] at hc2
        obtain ⟨hge, hiff⟩ := quadCases_two_three c hord hr48 hpos hn1 hn2 hc1 hc2
        exact ⟨by omega, by rw [← hiff]; constructor <;> intro h <;> omega⟩
    · refine ⟨by omega, ⟨fun h => by omega, fun hex => by have := hex.dim_eq.1; omega⟩⟩
  · refine ⟨by omega, ⟨fun h => by omega, fun hex => by have := hex.dim_eq.1; omega⟩⟩

/-- Every non-overlapping quadratic configuration of dimension $\Delta \ge 4$ satisfies
$r \le 3 \Delta + 36$. -/
theorem quadConfig_rank_le_of_dim_ge_four {r : ℕ} (c : QuadConfig r) (hdim : 4 ≤ c.dim) :
    (r : ℤ) ≤ 3 * c.dim + 36 := by
  simpa using (ordered_quadConfig_bound_and_eq c.sortCols c.sortCols_isOrdered
    (by simpa using hdim)).1

/-- Equality characterization in the combinatorial quadratic rank bound: an ordered configuration
with $\Delta \ge 4$ satisfies $r = 3 \Delta + 36$ if and only if `IsExMinCase c`. -/
theorem quadConfig_rank_eq_iff_of_dim_ge_four {r : ℕ} (c : QuadConfig r) (hord : c.IsOrdered)
    (hdim : 4 ≤ c.dim) :
    (r : ℤ) = 3 * c.dim + 36 ↔ IsExMinCase c :=
  (ordered_quadConfig_bound_and_eq c hord hdim).2

/-- Sharp rank bound for non-overlapping quadratic configurations: for any $d \ge 2$ (even or odd)
and any non-overlapping quadratic configuration `c : QuadConfig r` of dimension $\Delta = 2 d$, we
have $r \le 6 d + 36$, with equality if and only if `IsExMinCase c.sortCols`. -/
theorem thm_quadthm_config {r d : ℕ} (hd : 2 ≤ d) (c : QuadConfig r)
    (hdim : c.dim = 2 * (d : ℤ)) :
    r ≤ 6 * d + 36 ∧ (r = 6 * d + 36 ↔ IsExMinCase c.sortCols) := by
  have h4 : 4 ≤ c.sortCols.dim := by rw [QuadConfig.sortCols_dim, hdim]; omega
  obtain ⟨hle, heq⟩ := ordered_quadConfig_bound_and_eq c.sortCols c.sortCols_isOrdered h4
  rw [QuadConfig.sortCols_dim, hdim] at hle heq
  exact ⟨by omega, by rw [← heq]; constructor <;> intro h <;> omega⟩

/-- Ordered version of `thm_quadthm_config`: for any ordered `c : QuadConfig r` of dimension
$\Delta = 2 d$ ($d \ge 2$), $r \le 6 d + 36$, and $r = 6 d + 36 \iff$ `IsExMinCase c`. -/
theorem thm_quadthm_config_ordered {r d : ℕ} (hd : 2 ≤ d) (c : QuadConfig r) (hord : c.IsOrdered)
    (hdim : c.dim = 2 * (d : ℤ)) :
    r ≤ 6 * d + 36 ∧ (r = 6 * d + 36 ↔ IsExMinCase c) := by
  simpa [QuadConfig.sortCols_eq_self hord] using thm_quadthm_config hd c hdim

/-- Sharpness of the non-overlapping quadratic rank bound: for every $d \ge 2$ and every sign
$\varepsilon \in \{1, -1\}$, there exists an extremal configuration of rank $r = 6 d + 36$
and dimension $\Delta = 2 d$ satisfying `IsExMinCase`. -/
theorem exists_quadConfig_rank_eq {d : ℕ} (hd : 2 ≤ d) (ε : ℤˣ) :
    ∃ c : QuadConfig (6 * d + 36), c.eps = ε ∧ c.dim = 2 * (d : ℤ) ∧ IsExMinCase c := by
  rw [show 6 * d + 36 = 6 * (d + 6) by omega]
  set t := d + 6; have ht : 8 ≤ t := by omega
  have hq0_div : 6 * t / (3 * t) = 2 := by
    rw [show 6 * t = 2 * (3 * t) by omega, Nat.mul_div_cancel 2 (by omega)]
  have hq1_div : 6 * t / (2 * t) = 3 := by
    rw [show 6 * t = 3 * (2 * t) by omega, Nat.mul_div_cancel 3 (by omega)]
  have hq1_mod : 6 * t % (2 * t) = 0 := by
    rw [show 6 * t = 3 * (2 * t) by omega, Nat.mul_mod_left]
  obtain ⟨col0, hle0, hparts0, hdim0⟩ := exists_quadColumn_neg_colDim (r := 6 * t) (q := 3 * t)
    (by omega) (by omega) ⟨2, by omega⟩ ⟨1, by rw [hq0_div]⟩ ε
  obtain ⟨col1, hparts1, hdim1⟩ := exists_quadColumn_dim_eq_quadMinColDim (r := 6 * t) (q := 2 * t)
    (by omega) (by omega) ε
  rw [hq0_div] at hparts0
  rw [hq1_div, hq1_mod] at hparts1; simp only [↓reduceIte, add_zero] at hparts1
  have hdim1_eq : col1.dim ε (2 * t) = 0 := by
    rw [hdim1, quadMinColDim_def, hq1_div, hq1_mod]; simp
  let p2 := frontierPart (6 * t) 5 t (t - 2) 2 (by omega) (by omega) (by omega) (by omega)
  have hp2_parts : p2.parts = Multiset.replicate 5 t + {t - 2, 2} := rfl
  have hach2 : AchievableColDim ε t p2 (5 * (t : ℤ) - 12) := by
    rw [achievableColDim_odd_q_pair (n := 2) (a := t - 2) (b := 2) (by omega) (by omega)
      (by omega) hp2_parts]
    left; rw [show t - (t - 2) = 2 by omega]; push_cast [Nat.cast_sub (by omega : 2 ≤ t)]; ring
  obtain ⟨col2, hcol2, hdim2⟩ := (achievableColDim_iff _ _ _ _).mp hach2
  have hparts2 : col2.toPartition.parts = Multiset.replicate 5 t + {t - 2, 2} := by
    rw [hcol2, hp2_parts]
  let c : QuadConfig (6 * t) :=
    { eps := ε, q := ![3 * t, 2 * t, t], col := ![col0, col1, col2]
      q_pos := fun i => by fin_cases i <;> dsimp <;> omega
      q_sum := by dsimp; omega
      part_le := fun i x hx => by
        fin_cases i
        · exact hle0 x hx
        · dsimp at hx ⊢; rw [hparts1] at hx; exact (Multiset.eq_of_mem_replicate hx).le
        · dsimp at hx ⊢; rw [hparts2] at hx
          rcases Multiset.mem_add.mp hx with h1 | h2
          · exact (Multiset.eq_of_mem_replicate h1).le
          · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
            rcases h2 with rfl | rfl <;> omega }
  have hex : IsExMinCase c := by
    rw [isExMinCase_iff]
    refine ⟨⟨t, rfl⟩, by omega,
      (QuadConfig.isOrdered_iff _).mpr ⟨by dsimp [c]; omega, by dsimp [c]; omega⟩,
      by dsimp [c]; omega, by dsimp [c]; omega, by dsimp [c]; omega,
      by simpa [c, show 6 * t / 2 = 3 * t by omega] using hparts0,
      by simpa [c, show 6 * t / 3 = 2 * t by omega] using hparts1,
      Or.inl (by simpa [c, show 6 * t / 6 = t by omega] using hparts2),
      by rw [QuadConfig.colDim_def]; dsimp [c]; rw [hdim0]; omega,
      by rw [QuadConfig.colDim_def]; dsimp [c]; exact hdim1_eq,
      by rw [QuadConfig.colDim_def]; dsimp [c]; rw [hdim2]; omega⟩
  exact ⟨c, rfl, by
    have hd_eq := hex.dim_eq.2
    rw [show 6 * t / 6 = t by omega] at hd_eq; push_cast [t] at hd_eq; omega, hex⟩

end Papers.arxiv_2602_16877
