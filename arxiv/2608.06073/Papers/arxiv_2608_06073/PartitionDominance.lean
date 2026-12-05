module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yongxin Lan, "Improved Bounds
   for Unavoidable Claws in Tournaments", arXiv:2608.06073, https://arxiv.org/abs/2608.06073.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06073.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.BoxMove

/-!
# Balanced Partitions and Lower-Bound Dominance (`arXiv:2608.06073`)

Balanced $k$-part partitions of $N$, their uniqueness and dominance extremity, and the dominance
bridge for shallow partitions with parts in
$\{1, 2, 3\}$ in the $2/5$ degree regime, formalized from Jiangdong Ai and Yongxin Lan, *Improved
Bounds for Unavoidable Claws in Tournaments* (`final3__2_.tex`,
`arXiv:2608.06073`).

## Main declarations

- `Papers.arxiv_2608_06073.balancedPartition`: balanced $k$-part partition of $N$ for
  $1 \le k \le N$, with `balancedPartition_def`, `balancedPartition_parts`,
  `@[simp] card_parts_balancedPartition`, `balancedPartition_parts_diff_le_one`,
  `eq_balancedPartition_of_parts_diff_le_one`, and
  `balancedPartition_parts_of_two_mul_le_of_lt_three_mul`.
- `Papers.arxiv_2608_06073.dominates_balancedPartition`: every $k$-part partition of $N$
  dominates the balanced $k$-part partition of $N$.
- `Papers.arxiv_2608_06073.balancedPartition_dominates_of_parts_le_three`,
  `Papers.arxiv_2608_06073.balancedPartition_dominates_two_fifths`: dominance of the balanced
  partition over shallow partitions with parts at most $3$.

## Source correspondence

- `final3__2_.tex`:
  - Section 2 (, , lines 90–99): `balancedPartition`,
    `balancedPartition_parts_diff_le_one`, `eq_balancedPartition_of_parts_diff_le_one`,
    `dominates_balancedPartition`.
  - Section 4 (, lines 209–216):
    `balancedPartition_parts_of_two_mul_le_of_lt_three_mul`,
    `balancedPartition_dominates_of_parts_le_three`, `balancedPartition_dominates_two_fifths`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_06073

/-- The balanced `k`-part partition of `N` (for `1 ≤ k ≤ N`), consisting of `N % k` parts equal
to `N / k + 1` and `k - N % k` parts equal to `N / k`. -/
def balancedPartition (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) : Nat.Partition N where
  parts := Multiset.replicate (N % k) (N / k + 1) + Multiset.replicate (k - N % k) (N / k)
  parts_pos := by
    intro i hi
    have hq : 0 < N / k := Nat.div_pos hkN hk1
    rcases Multiset.mem_add.mp hi with h | h
    · rw [(Multiset.mem_replicate.mp h).2]
      exact Nat.succ_pos _
    · rw [(Multiset.mem_replicate.mp h).2]
      exact hq
  parts_sum := by
    have hr : N % k < k := Nat.mod_lt N hk1
    have hdm : k * (N / k) + N % k = N := Nat.div_add_mod N k
    have hsub : (k - N % k) * (N / k) + N % k * (N / k) = k * (N / k) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hr.le]
    have hmul : N % k * (N / k + 1) = N % k * (N / k) + N % k := by
      rw [Nat.mul_add, mul_one]
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    omega

/-- Definitional unfolding of `balancedPartition`. -/
lemma balancedPartition_def (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    balancedPartition N k hk1 hkN =
      ⟨Multiset.replicate (N % k) (N / k + 1) + Multiset.replicate (k - N % k) (N / k),
        (balancedPartition N k hk1 hkN).parts_pos,
        (balancedPartition N k hk1 hkN).parts_sum⟩ :=
  rfl

-- Not `@[simp]`: `card_parts_balancedPartition` already reduces
-- `(balancedPartition ...).parts.card` directly in `simp`.
/-- The multiset of parts of `balancedPartition N k hk1 hkN`. -/
theorem balancedPartition_parts (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (balancedPartition N k hk1 hkN).parts =
      Multiset.replicate (N % k) (N / k + 1) + Multiset.replicate (k - N % k) (N / k) :=
  rfl

/-- `balancedPartition N k hk1 hkN` has `k` parts. -/
@[simp]
theorem card_parts_balancedPartition (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (balancedPartition N k hk1 hkN).parts.card = k := by
  have hr : N % k < k := Nat.mod_lt N hk1
  rw [balancedPartition_parts, Multiset.card_add, Multiset.card_replicate,
    Multiset.card_replicate]
  omega

private theorem balancedPartition_ge_div {N k x : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hx : x ∈ (balancedPartition N k hk1 hkN).parts) : N / k ≤ x := by
  rw [balancedPartition_parts] at hx
  rcases Multiset.mem_add.mp hx with h | h
  · rw [(Multiset.mem_replicate.mp h).2]
    exact Nat.le_succ _
  · rw [(Multiset.mem_replicate.mp h).2]

private theorem balancedPartition_le_div_add_one {N k x : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hx : x ∈ (balancedPartition N k hk1 hkN).parts) : x ≤ N / k + 1 := by
  rw [balancedPartition_parts] at hx
  rcases Multiset.mem_add.mp hx with h | h
  · rw [(Multiset.mem_replicate.mp h).2]
  · rw [(Multiset.mem_replicate.mp h).2]
    exact Nat.le_succ _

/-- Any two parts of `balancedPartition N k hk1 hkN` differ by at most `1`. -/
theorem balancedPartition_parts_diff_le_one (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∀ x ∈ (balancedPartition N k hk1 hkN).parts,
      ∀ y ∈ (balancedPartition N k hk1 hkN).parts, x ≤ y + 1 := by
  intro x hx y hy
  have hx' := balancedPartition_le_div_add_one hk1 hkN hx
  have hy' := balancedPartition_ge_div hk1 hkN hy
  omega

private theorem filter_eq_replicate_count (m : Multiset ℕ) (a : ℕ) :
    m.filter (· = a) = Multiset.replicate (m.count a) a := by
  apply Multiset.ext.mpr
  intro z
  rw [Multiset.count_filter, Multiset.count_replicate]
  split_ifs with h1 h2 <;> simp_all

/-- A `k`-part partition of `N` whose parts pairwise differ by at most `1` is equal to
`balancedPartition N k hk1 hkN`. -/
theorem eq_balancedPartition_of_parts_diff_le_one {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {lam : Nat.Partition N} (hcard : lam.parts.card = k)
    (hdiff : ∀ x ∈ lam.parts, ∀ y ∈ lam.parts, x ≤ y + 1) :
    lam = balancedPartition N k hk1 hkN := by
  have hr : N % k < k := Nat.mod_lt N hk1
  have hdm : k * (N / k) + N % k = N := Nat.div_add_mod N k
  have hge : ∀ x ∈ lam.parts, N / k ≤ x := by
    intro x hx
    by_contra! hlt
    have hsplit := congrArg Multiset.sum (Multiset.cons_erase hx)
    have hcard_er : (lam.parts.erase x).card = k - 1 := by
      rw [Multiset.card_erase_of_mem hx, hcard, Nat.pred_eq_sub_one]
    have hsum_er : (lam.parts.erase x).sum ≤ (k - 1) * (N / k) := by
      calc (lam.parts.erase x).sum
        _ ≤ (lam.parts.erase x).card • (N / k) :=
            Multiset.sum_le_card_nsmul _ _ fun y hy ↦ by
              have hyl := hdiff y (lam.parts.erase_subset x hy) x hx
              omega
        _ = (k - 1) * (N / k) := by rw [hcard_er, smul_eq_mul]
    have hmul : (N / k) + (k - 1) * (N / k) = k * (N / k) := by
      calc (N / k) + (k - 1) * (N / k)
        _ = 1 * (N / k) + (k - 1) * (N / k) := by rw [one_mul]
        _ = (1 + (k - 1)) * (N / k) := by rw [← Nat.add_mul]
        _ = k * (N / k) := by rw [Nat.add_sub_of_le hk1]
    rw [Multiset.sum_cons, lam.parts_sum] at hsplit
    omega
  have hle : ∀ x ∈ lam.parts, x ≤ N / k + 1 := by
    intro x hx
    by_contra! hgt
    have hsplit := congrArg Multiset.sum (Multiset.cons_erase hx)
    have hcard_er : (lam.parts.erase x).card = k - 1 := by
      rw [Multiset.card_erase_of_mem hx, hcard, Nat.pred_eq_sub_one]
    have hsum_er : (k - 1) * (N / k + 1) ≤ (lam.parts.erase x).sum := by
      calc (k - 1) * (N / k + 1)
        _ = (lam.parts.erase x).card • (N / k + 1) := by rw [hcard_er, smul_eq_mul]
        _ ≤ (lam.parts.erase x).sum :=
            Multiset.card_nsmul_le_sum fun y hy ↦ by
              have hxy := hdiff x hx y (lam.parts.erase_subset x hy)
              omega
    have hmul : (N / k + 1) + (k - 1) * (N / k + 1) = k * (N / k) + k := by
      calc (N / k + 1) + (k - 1) * (N / k + 1)
        _ = 1 * (N / k + 1) + (k - 1) * (N / k + 1) := by rw [one_mul]
        _ = (1 + (k - 1)) * (N / k + 1) := by rw [← Nat.add_mul]
        _ = k * (N / k + 1) := by rw [Nat.add_sub_of_le hk1]
        _ = k * (N / k) + k := by rw [Nat.mul_add, mul_one]
    rw [Multiset.sum_cons, lam.parts_sum] at hsplit
    omega
  have hparts_eq : lam.parts =
      Multiset.replicate (lam.parts.count (N / k + 1)) (N / k + 1) +
        Multiset.replicate (lam.parts.count (N / k)) (N / k) := by
    have hfilt : lam.parts.filter (· ≠ N / k + 1) = lam.parts.filter (· = N / k) := by
      refine Multiset.filter_congr fun x hx ↦ ?_
      have h1 := hge x hx
      have h2 := hle x hx
      omega
    conv_lhs => rw [← Multiset.filter_add_not (· = N / k + 1) lam.parts]
    rw [hfilt, filter_eq_replicate_count, filter_eq_replicate_count]
  have hcd : lam.parts.count (N / k + 1) + lam.parts.count (N / k) = k := by
    have hc := congrArg Multiset.card hparts_eq
    simpa [hcard] using hc.symm
  have hsum_cd :
      lam.parts.count (N / k + 1) * (N / k + 1) + lam.parts.count (N / k) * (N / k) = N := by
    have hs := congrArg Multiset.sum hparts_eq
    simpa [lam.parts_sum, smul_eq_mul] using hs.symm
  rw [Nat.mul_add, mul_one] at hsum_cd
  have hmul_cd :
      lam.parts.count (N / k + 1) * (N / k) + lam.parts.count (N / k) * (N / k) =
        k * (N / k) := by
    rw [← Nat.add_mul, hcd]
  have hc_eq : lam.parts.count (N / k + 1) = N % k := by omega
  have hd_eq : lam.parts.count (N / k) = k - N % k := by omega
  apply Nat.Partition.ext
  rw [hparts_eq, hc_eq, hd_eq, balancedPartition_parts]

/-- When `2 * k ≤ N < 3 * k`, the parts of `balancedPartition N k hk1 hkN` consist of `N - 2 * k`
copies of `3` and `3 * k - N` copies of `2`. -/
theorem balancedPartition_parts_of_two_mul_le_of_lt_three_mul {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) (hlo : 2 * k ≤ N) (hhi : N < 3 * k) :
    (balancedPartition N k hk1 hkN).parts =
      Multiset.replicate (N - 2 * k) 3 + Multiset.replicate (3 * k - N) 2 := by
  have hr : N % k < k := Nat.mod_lt N hk1
  have hdm : k * (N / k) + N % k = N := Nat.div_add_mod N k
  have hq : N / k = 2 := by
    have hq_lo : 2 ≤ N / k := (Nat.le_div_iff_mul_le hk1).mpr (by linarith)
    have hq_hi : N / k < 3 := (Nat.div_lt_iff_lt_mul hk1).mpr (by linarith)
    omega
  have hq1 : N / k + 1 = 3 := by omega
  have hrem : N % k = N - 2 * k := by rw [hq] at hdm; omega
  have hcomp : k - (N - 2 * k) = 3 * k - N := by omega
  rw [balancedPartition_parts, hq1, hq, hrem, hcomp]

private theorem sum_map_min_eq_card_mul {m : Multiset ℕ} {c : ℕ} (hc : ∀ x ∈ m, c ≤ x) :
    (m.map (min c)).sum = m.card * c := by
  have hmap : m.map (min c) = m.map fun _ ↦ c :=
    Multiset.map_congr rfl fun x hx ↦ min_eq_left (hc x hx)
  rw [hmap, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]

private theorem sum_map_min_eq_sum {m : Multiset ℕ} {c : ℕ} (hc : ∀ x ∈ m, x ≤ c) :
    (m.map (min c)).sum = m.sum := by
  have hmap : m.map (min c) = m.map id :=
    Multiset.map_congr rfl fun x hx ↦ min_eq_right (hc x hx)
  rw [hmap, Multiset.map_id]

private theorem sum_map_min_le_sum {m : Multiset ℕ} {c : ℕ} :
    (m.map (min c)).sum ≤ m.sum := by
  calc (m.map (min c)).sum
    _ ≤ (m.map id).sum := Multiset.sum_map_le_sum_map _ _ fun x _ ↦ min_le_right c x
    _ = m.sum := by rw [Multiset.map_id]

private theorem sum_map_min_le_card_mul {m : Multiset ℕ} {c : ℕ} :
    (m.map (min c)).sum ≤ m.card * c := by
  calc (m.map (min c)).sum
    _ ≤ (m.map fun _ ↦ c).sum := Multiset.sum_map_le_sum_map _ _ fun x _ ↦ min_le_left c x
    _ = m.card * c := by rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul]

/-- Every `k`-part partition of `N` dominates the balanced `k`-part partition of `N`. -/
theorem dominates_balancedPartition {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (lam : Nat.Partition N) (hcard : lam.parts.card = k) :
    lam.Dominates (balancedPartition N k hk1 hkN) := by
  rw [Nat.Partition.dominates_iff_forall_sum_map_min_le]
  intro c
  set β := balancedPartition N k hk1 hkN
  rcases le_or_gt c (N / k) with hc | hc
  · have hβ : (β.parts.map (min c)).sum = k * c := by
      rw [sum_map_min_eq_card_mul fun x hx ↦ hc.trans (balancedPartition_ge_div hk1 hkN hx),
        card_parts_balancedPartition]
    have hlam : (lam.parts.map (min c)).sum ≤ k * c := by
      simpa [hcard] using sum_map_min_le_card_mul (m := lam.parts) (c := c)
    omega
  · have hβ : (β.parts.map (min c)).sum = N := by
      rw [sum_map_min_eq_sum fun x hx ↦ (balancedPartition_le_div_add_one hk1 hkN hx).trans hc,
        β.parts_sum]
    have hlam : (lam.parts.map (min c)).sum ≤ N := by
      simpa [lam.parts_sum] using sum_map_min_le_sum (m := lam.parts) (c := c)
    omega

private theorem sum_map_min_two_add_count_three (m : Multiset ℕ)
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    (m.map (min 2)).sum + m.count 3 = m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    have hxpos := hpos x (Multiset.mem_cons_self x m)
    have hxle := hle3 x (Multiset.mem_cons_self x m)
    have ih' := ih (fun y hy ↦ hpos y (Multiset.mem_cons_of_mem hy))
      (fun y hy ↦ hle3 y (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons]
    split_ifs <;> omega

private theorem three_mul_count_three_le_sum (m : Multiset ℕ) : 3 * m.count 3 ≤ m.sum := by
  have hle : Multiset.replicate (m.count 3) 3 ≤ m := Multiset.le_count_iff_replicate_le.mp le_rfl
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
  have hs := congrArg Multiset.sum ht
  simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
  omega

/-- If `mu` is a partition of `N` with all parts at most `3` and at least `k` parts, and either
`3 * k ≤ N` or `2 * k ≤ N` with `mu.parts.count 3 ≤ N - 2 * k`, then `balancedPartition N k hk1 hkN`
dominates `mu`. -/
theorem balancedPartition_dominates_of_parts_le_three {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {mu : Nat.Partition N} (hle3 : ∀ x ∈ mu.parts, x ≤ 3) (hcard : k ≤ mu.parts.card)
    (hcrit : 3 * k ≤ N ∨ (2 * k ≤ N ∧ mu.parts.count 3 ≤ N - 2 * k)) :
    (balancedPartition N k hk1 hkN).Dominates mu := by
  rw [Nat.Partition.dominates_iff_forall_sum_map_min_le]
  intro c
  set β := balancedPartition N k hk1 hkN
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | rfl | hc3
  · simp
  · have hβ : (β.parts.map (min 1)).sum = k := by
      rw [sum_map_min_eq_card_mul fun x hx ↦ β.parts_pos hx, card_parts_balancedPartition]
      omega
    have hmu : (mu.parts.map (min 1)).sum = mu.parts.card := by
      rw [sum_map_min_eq_card_mul fun x hx ↦ mu.parts_pos hx]
      omega
    omega
  · have h2k : 2 * k ≤ N := by rcases hcrit with h | ⟨h, _⟩ <;> omega
    have hdiv2 : 2 ≤ N / k := (Nat.le_div_iff_mul_le hk1).mpr (by linarith)
    have hβ : (β.parts.map (min 2)).sum = 2 * k := by
      rw [sum_map_min_eq_card_mul fun x hx ↦ hdiv2.trans (balancedPartition_ge_div hk1 hkN hx),
        card_parts_balancedPartition, mul_comm]
    have hmu : (mu.parts.map (min 2)).sum + mu.parts.count 3 = N := by
      simpa [mu.parts_sum] using sum_map_min_two_add_count_three mu.parts
        (fun _ hx ↦ mu.parts_pos hx) hle3
    have hcount3 : 3 * mu.parts.count 3 ≤ N := by
      simpa [mu.parts_sum] using three_mul_count_three_le_sum mu.parts
    rcases hcrit with h3k | ⟨_, hcnt⟩ <;> omega
  · have hβ : (β.parts.map (min c)).sum ≤ N := by
      simpa [β.parts_sum] using sum_map_min_le_sum (m := β.parts) (c := c)
    have hmu : (mu.parts.map (min c)).sum = N := by
      rw [sum_map_min_eq_sum fun x hx ↦ (hle3 x hx).trans hc3, mu.parts_sum]
    omega

/-- In the `2 / 5` regime (`4 ≤ N`, `1 ≤ k ≤ ⌊2(N + 1)/5⌋`), `balancedPartition` dominates every
partition `mu` of `N` with all parts at most `3`, at most `⌊N / 5⌋` parts equal to `3`, and at
least `⌊2(N + 1)/5⌋` parts. -/
theorem balancedPartition_dominates_two_fifths {N k : ℕ} (hN : 4 ≤ N) (hk1 : 1 ≤ k)
    (hk_bound : k ≤ (2 * (N + 1)) / 5) {mu : Nat.Partition N} (hle3 : ∀ x ∈ mu.parts, x ≤ 3)
    (hcount3 : mu.parts.count 3 ≤ N / 5) (hcard : (2 * (N + 1)) / 5 ≤ mu.parts.card) :
    (balancedPartition N k hk1 (by omega)).Dominates mu := by
  have hk25 : 5 * k ≤ 2 * N + 2 := by omega
  have h45 : 4 * N + 4 ≤ 5 * N := by omega
  refine balancedPartition_dominates_of_parts_le_three hk1 (by omega) hle3
    (hk_bound.trans hcard) ?_
  by_cases h3k : 3 * k ≤ N
  · exact .inl h3k
  · exact .inr ⟨by omega, by omega⟩

end Papers.arxiv_2608_06073
