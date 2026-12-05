module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Relations
   for partitions with distinct even parts except the largest part which is even",
   arXiv:2602.15454, https://arxiv.org/abs/2602.15454. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15454.PartitionDefs

/-!
# Explicit Combinatorial Bijections and Definition Discrepancy Witnesses

Explicit bijections shifting the largest part of a partition by $\pm 1$ across `k` copies, proving
all combinatorial shift identities in Sections 3 and 4 of Bardhan--Saikia (`arXiv:2602.15454`),
together with explicit witnesses separating the prose and generating-function variants of
Definitions `\ref{d3}` and `\ref{d5}`.

## Main declarations

- `deEkCount_add_eq_deGeCount`: $DE_{ek}(n + k) = DE_{\ge k}(n)$ for $1 \le k$ (Section 4).
- `deEkCount_one_succ_eq_deGeCount_one`: $DE_{e1}(n + 1) = DE_{\ge 1}(n)$ (`\eqref{pt6e1}`).
- `deEGeCount_eq_deEqCount_add`: $DE_{e\ge k}(n) = DE_k(n + k)$ for $1 \le k$ (Section 4).
- `deEGeCount_sub_eq_deEqCount`: $DE_{e\ge k}(n - k) = DE_k(n)$ for $1 \le k \le n$ (Section 4).
- `deECount_eq_deEqCount_one_succ`: $DE_e(n) = DE_1(n + 1)$ (`\eqref{pt5e1}`).
- `deEGeCount_two_sub_two_add_deGeCount_three`: $DE_{e\ge 2}(n - 2) + DE_{\ge 3}(n) = DE_{\ge 2}(n)$
  for $n \ge 2$ (`\eqref{pt7e2}`).
- `witness_deE_six_mem_sdiff`, `deECount_six_lt_deEUnrestrictedCount_six`,
  `deEGeCount_two_eight_lt_unrestricted`: witnesses separating Definitions `\ref{d3}` and `\ref{d5}`
  from `\eqref{d3e}` and `\eqref{d5e}`.
-/

@[expose] public section

namespace Papers.arxiv_2602_15454

private lemma replicate_le_of_le_count {α : Type*} [DecidableEq α] {s : Multiset α}
    {k : ℕ} {m : α} (h : k ≤ s.count m) : Multiset.replicate k m ≤ s :=
  Multiset.le_iff_count.mpr fun a ↦ by
    rw [Multiset.count_replicate]
    split_ifs with ha
    · subst ha; exact h
    · exact Nat.zero_le _

private lemma mem_of_mem_sub {α : Type*} [DecidableEq α] {s t : Multiset α} {a : α}
    (ha : a ∈ s - t) : a ∈ s :=
  Multiset.subset_of_le (Multiset.sub_le_self s t) ha

private lemma sum_sub_replicate_add {n : ℕ} (p : n.Partition) (k m : ℕ)
    (h : Multiset.replicate k m ≤ p.parts) :
    (p.parts - Multiset.replicate k m).sum + k * m = n := by
  have hs := congrArg Multiset.sum (Multiset.sub_add_cancel h)
  simpa [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum] using hs

private lemma sub_mul_add_mul_succ {n k m : ℕ} (h : k * m ≤ n) :
    n - k * m + k * (m + 1) = n + k := by
  rw [show k * (m + 1) = k * m + k by ring, ← add_assoc, Nat.sub_add_cancel h]

private lemma sub_mul_add_mul_pred {n k m : ℕ} (hm : 1 ≤ m) (h : k * m ≤ n + k) :
    n + k - k * m + k * (m - 1) = n := by
  have hkm : k * m = k * (m - 1) + k := by
    calc k * m = k * ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm]
      _ = k * (m - 1) + k := by ring
  omega

private def shiftPart {n n' : ℕ} (k : ℕ) (p : n.Partition) (m₁ m₂ : ℕ)
    (hm2 : 0 < m₂) (hcnt : k ≤ p.parts.count m₁)
    (hn' : n - k * m₁ + k * m₂ = n') : n'.Partition where
  parts := (p.parts - Multiset.replicate k m₁) + Multiset.replicate k m₂
  parts_pos hx := by
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact p.parts_pos (mem_of_mem_sub hx)
    · rw [(Multiset.mem_replicate.mp hx).2]; exact hm2
  parts_sum := by
    have hsub := replicate_le_of_le_count hcnt
    have hsum := sum_sub_replicate_add p k m₁ hsub
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
    omega

private lemma shiftPart_count {n n' : ℕ} (k : ℕ) (p : n.Partition) (m₁ m₂ : ℕ)
    (hm2 : 0 < m₂) (hcnt : k ≤ p.parts.count m₁)
    (hn' : n - k * m₁ + k * m₂ = n') (a : ℕ) :
    (shiftPart k p m₁ m₂ hm2 hcnt hn').parts.count a =
      (p.parts.count a - if m₁ = a then k else 0) + (if m₂ = a then k else 0) := by
  simp [shiftPart, Multiset.count_add, Multiset.count_sub, Multiset.count_replicate]

private lemma shiftPart_up_largestPart {n k : ℕ} (hk : 1 ≤ k) (p : n.Partition)
    (hcnt : k ≤ p.parts.count p.largestPart) :
    (shiftPart k p p.largestPart (p.largestPart + 1) (Nat.succ_pos _) hcnt
      (sub_mul_add_mul_succ (by
        have := sum_sub_replicate_add p k p.largestPart (replicate_le_of_le_count hcnt)
        omega))).largestPart = p.largestPart + 1 := by
  rw [Nat.Partition.largestPart_eq_iff (Nat.succ_pos _)]
  constructor
  · apply Multiset.mem_add.mpr; right
    exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · exact (p.le_largestPart_of_mem (mem_of_mem_sub ha)).trans (Nat.le_succ _)
    · rw [(Multiset.mem_replicate.mp ha).2]

private lemma shiftPart_down_largestPart {n k : ℕ} (hk : 1 ≤ k) (q : (n + k).Partition)
    (hM : 2 ≤ q.largestPart) (hcnt : q.parts.count q.largestPart = k) :
    (shiftPart k q q.largestPart (q.largestPart - 1) (by omega) hcnt.ge
      (sub_mul_add_mul_pred (by omega) (by
        have := sum_sub_replicate_add q k q.largestPart (replicate_le_of_le_count hcnt.ge)
        omega))).largestPart = q.largestPart - 1 := by
  rw [Nat.Partition.largestPart_eq_iff (by omega)]
  constructor
  · apply Multiset.mem_add.mpr; right
    exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  · intro a ha
    rcases Multiset.mem_add.mp ha with ha | ha
    · have ha_q : a ∈ q.parts := mem_of_mem_sub ha
      have hle := q.le_largestPart_of_mem ha_q
      have hne : a ≠ q.largestPart := by
        intro heq
        have h0 : (q.parts - Multiset.replicate k q.largestPart).count q.largestPart = 0 := by
          simp [Multiset.count_sub, hcnt]
        exact absurd (Multiset.count_pos.mpr (heq ▸ ha)) (by omega)
      omega
    · rw [(Multiset.mem_replicate.mp ha).2]

private lemma eq_replicate_of_largestPart_one {m k : ℕ} {q : m.Partition}
    (hM1 : q.largestPart = 1) (hcnt : q.parts.count q.largestPart = k) :
    m = k := by
  have hrep : q.parts = Multiset.replicate k 1 := by
    refine Multiset.eq_replicate.mpr ⟨?_, fun b hb ↦ by
      have := q.parts_pos hb
      have := q.le_largestPart_of_mem hb
      omega⟩
    have h1 : q.parts.count 1 = k := hM1 ▸ hcnt
    have hsub := replicate_le_of_le_count h1.ge
    have hle : q.parts ≤ Multiset.replicate k 1 :=
      Multiset.le_iff_count.mpr fun a ↦ by
        rw [Multiset.count_replicate]
        split_ifs with ha
        · subst ha; exact h1.le
        · suffices a ∉ q.parts by rw [Multiset.count_eq_zero.mpr this]
          intro hmem
          have := q.parts_pos hmem
          have := q.le_largestPart_of_mem hmem
          omega
    have hc := congrArg Multiset.card (le_antisymm hle hsub)
    simpa using hc
  have hsum := congrArg Multiset.sum hrep
  simpa [q.parts_sum] using hsum

/-! ### Bijection `DE_{ek}(n + k) = DE_{\ge k}(n)` -/

private def shiftLargestUp {n k : ℕ} (p : n.Partition) (hp : p ∈ deGeFinset k n) :
    (n + k).Partition :=
  have hp' := mem_deGeFinset.mp hp
  shiftPart k p p.largestPart (p.largestPart + 1) (Nat.succ_pos _) hp'.2.2.2
    (sub_mul_add_mul_succ (by
      have := sum_sub_replicate_add p k p.largestPart (replicate_le_of_le_count hp'.2.2.2)
      omega))

private lemma shiftLargestUp_largestPart {n k : ℕ} (hk : 1 ≤ k) {p : n.Partition}
    (hp : p ∈ deGeFinset k n) :
    (shiftLargestUp p hp).largestPart = p.largestPart + 1 :=
  shiftPart_up_largestPart hk p (mem_deGeFinset.mp hp).2.2.2

private lemma shiftLargestUp_mem {n k : ℕ} (hk : 1 ≤ k) {p : n.Partition}
    (hp : p ∈ deGeFinset k n) :
    shiftLargestUp p hp ∈ deEkFinset k (n + k) := by
  have hp' := mem_deGeFinset.mp hp
  have hL := shiftLargestUp_largestPart hk hp
  rw [mem_deEkFinset]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro a ha _ halt
    rw [hL] at halt
    have hnot : a ≠ p.largestPart + 1 := by omega
    have ha_p : a ∈ p.parts := by
      rcases Multiset.mem_add.mp ha with h1 | h2
      · exact mem_of_mem_sub h1
      · exact absurd (Multiset.mem_replicate.mp h2).2 hnot
    have hle : a ≤ p.largestPart := p.le_largestPart_of_mem ha_p
    have hne : a ≠ p.largestPart := by
      intro heq; subst heq; exact (Nat.not_even_iff_odd.mpr hp'.2.2.1) ‹Even _›
    have hcnt : (shiftLargestUp p hp).parts.count a = p.parts.count a := by
      rw [shiftLargestUp, shiftPart_count]
      split_ifs <;> omega
    rw [hcnt]
    exact hp'.2.1 a ha_p ‹Even a›
  · rw [hL]; exact hp'.2.2.1.add_odd odd_one
  · rw [hL, shiftLargestUp, shiftPart_count]
    have hne : p.largestPart + 1 ∉ p.parts := fun hmem ↦
      Nat.not_succ_le_self p.largestPart (p.le_largestPart_of_mem hmem)
    have h0 : p.parts.count (p.largestPart + 1) = 0 := Multiset.count_eq_zero.mpr hne
    have hcnt := hp'.2.2.2
    split_ifs <;> omega

private def shiftLargestDown {n k : ℕ} (q : (n + k).Partition)
    (hq : q ∈ deEkFinset k (n + k)) : n.Partition :=
  have hq' := mem_deEkFinset.mp hq
  have hMge2 : 2 ≤ q.largestPart := by
    obtain ⟨m, hm⟩ := hq'.2.2.1; have := q.largestPart_pos hq'.1; omega
  shiftPart k q q.largestPart (q.largestPart - 1) (by omega) hq'.2.2.2.ge
    (sub_mul_add_mul_pred (by omega) (by
      have := sum_sub_replicate_add q k q.largestPart (replicate_le_of_le_count hq'.2.2.2.ge)
      omega))

private lemma shiftLargestDown_largestPart {n k : ℕ} (hk : 1 ≤ k) {q : (n + k).Partition}
    (hq : q ∈ deEkFinset k (n + k)) :
    (shiftLargestDown q hq).largestPart = q.largestPart - 1 :=
  have hq' := mem_deEkFinset.mp hq
  shiftPart_down_largestPart hk q
    (by obtain ⟨m, _⟩ := hq'.2.2.1; have := q.largestPart_pos hq'.1; omega)
    hq'.2.2.2

private lemma shiftLargestDown_mem {n k : ℕ} (hk : 1 ≤ k) {q : (n + k).Partition}
    (hq : q ∈ deEkFinset k (n + k)) :
    shiftLargestDown q hq ∈ deGeFinset k n := by
  have hq' := mem_deEkFinset.mp hq
  have hMge2 : 2 ≤ q.largestPart := by
    obtain ⟨m, _⟩ := hq'.2.2.1; have := q.largestPart_pos hq'.1; omega
  have hL := shiftLargestDown_largestPart hk hq
  have hn_pos : 0 < n := by
    have hmem : q.largestPart - 1 ∈ (shiftLargestDown q hq).parts := by
      apply Multiset.mem_add.mpr; right
      exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    exact lt_of_lt_of_le (by omega) ((shiftLargestDown q hq).le_of_mem_parts hmem)
  rw [mem_deGeFinset]
  refine ⟨hn_pos, ?_, ?_, ?_⟩
  · intro a ha hae
    have ha_lt : a < q.largestPart := by
      have hle := (shiftLargestDown q hq).le_largestPart_of_mem ha
      rw [hL] at hle; omega
    have hne1 : a ≠ q.largestPart := by omega
    have hne2 : a ≠ q.largestPart - 1 := by
      intro heq; rw [heq] at hae; obtain ⟨m, hm⟩ := hq'.2.2.1; obtain ⟨r, hr⟩ := hae; omega
    have ha_q : a ∈ q.parts := by
      rcases Multiset.mem_add.mp ha with h1 | h2
      · exact mem_of_mem_sub h1
      · exact absurd (Multiset.mem_replicate.mp h2).2 hne2
    have hcnt : (shiftLargestDown q hq).parts.count a = q.parts.count a := by
      rw [shiftLargestDown, shiftPart_count]; split_ifs <;> omega
    rw [hcnt]
    exact hq'.2.1 a ha_q hae ha_lt
  · rw [hL]; obtain ⟨m, hm⟩ := hq'.2.2.1; exact ⟨m - 1, by omega⟩
  · rw [hL, shiftLargestDown, shiftPart_count]
    have hcnt := hq'.2.2.2
    split_ifs <;> omega

/-- **Section 4 relation (`DE_{ek}(n + k) = DE_{\ge k}(n)`)**: for `1 ≤ k` and all `n : ℕ`,
reducing each of the `k` copies of the largest even part by `1` gives a bijection between
`deEkFinset k (n + k)` and `deGeFinset k n`. -/
theorem deEkCount_add_eq_deGeCount {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    deEkCount k (n + k) = deGeCount k n := by
  rw [deEkCount_def, deGeCount_def]
  symm
  refine Finset.card_bij' (fun p hp ↦ shiftLargestUp p hp)
    (fun q hq ↦ shiftLargestDown q hq)
    (fun p hp ↦ shiftLargestUp_mem hk hp)
    (fun q hq ↦ shiftLargestDown_mem hk hq) ?_ ?_
  · intro p hp
    ext a
    have hL := shiftLargestUp_largestPart hk hp
    have hp' := mem_deGeFinset.mp hp
    have hcnt := hp'.2.2.2
    have hne : p.largestPart + 1 ∉ p.parts := fun hmem ↦
      Nat.not_succ_le_self p.largestPart (p.le_largestPart_of_mem hmem)
    have h0 : p.parts.count (p.largestPart + 1) = 0 := Multiset.count_eq_zero.mpr hne
    rw [shiftLargestDown, shiftPart_count, hL, Nat.add_sub_cancel, shiftLargestUp, shiftPart_count]
    split_ifs with h1 <;> (try subst h1) <;> simp <;> omega
  · intro q hq
    ext a
    have hL := shiftLargestDown_largestPart hk hq
    have hq' := mem_deEkFinset.mp hq
    have hMpos : 0 < q.largestPart := q.largestPart_pos hq'.1
    have hcnt := hq'.2.2.2
    rw [shiftLargestUp, shiftPart_count, hL, Nat.sub_add_cancel hMpos, shiftLargestDown,
      shiftPart_count]
    split_ifs with h1 <;> (try subst h1) <;> simp <;> omega

/-- Equation `\eqref{pt6e1}`: for all `n : ℕ`, `DE_{e1}(n + 1) = DE_{\ge 1}(n)`. -/
theorem deEkCount_one_succ_eq_deGeCount_one (n : ℕ) :
    deEkCount 1 (n + 1) = deGeCount 1 n :=
  deEkCount_add_eq_deGeCount le_rfl n

/-! ### Bijection `DE_{e\ge k}(n) = DE_k(n + k)` -/

private def deEGeToDeEq {n k : ℕ} (p : n.Partition) (hp : p ∈ deEGeFinset k n) :
    (n + k).Partition :=
  have hp' := mem_deEGeFinset.mp hp
  have hge : k ≤ p.parts.count p.largestPart := by rcases hp'.2.2.2 with h | h <;> omega
  shiftPart k p p.largestPart (p.largestPart + 1) (Nat.succ_pos _) hge
    (sub_mul_add_mul_succ (by
      have := sum_sub_replicate_add p k p.largestPart (replicate_le_of_le_count hge)
      omega))

private lemma deEGeToDeEq_largestPart {n k : ℕ} (hk : 1 ≤ k) {p : n.Partition}
    (hp : p ∈ deEGeFinset k n) :
    (deEGeToDeEq p hp).largestPart = p.largestPart + 1 :=
  shiftPart_up_largestPart hk p (by rcases (mem_deEGeFinset.mp hp).2.2.2 with h | h <;> omega)

private lemma deEGeToDeEq_mem {n k : ℕ} (hk : 1 ≤ k) {p : n.Partition}
    (hp : p ∈ deEGeFinset k n) :
    deEGeToDeEq p hp ∈ deEqFinset k (n + k) := by
  have hp' := mem_deEGeFinset.mp hp
  have hL := deEGeToDeEq_largestPart hk hp
  rw [mem_deEqFinset]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro a ha hae
    have ha_le : a ≤ p.largestPart + 1 := by
      have := (deEGeToDeEq p hp).le_largestPart_of_mem ha; rwa [hL] at this
    have hne1 : a ≠ p.largestPart + 1 := by
      intro heq; rw [heq] at hae
      exact (Nat.not_even_iff_odd.mpr (hp'.2.2.1.add_odd odd_one)) hae
    by_cases ha0 : a = p.largestPart
    · subst ha0
      have hcnt : (deEGeToDeEq p hp).parts.count p.largestPart =
          p.parts.count p.largestPart - k := by
        rw [deEGeToDeEq, shiftPart_count]; split_ifs <;> omega
      rw [hcnt]
      rcases hp'.2.2.2 with h | h <;> omega
    · have ha_p : a ∈ p.parts := by
        rcases Multiset.mem_add.mp ha with h1 | h2
        · exact mem_of_mem_sub h1
        · exact absurd (Multiset.mem_replicate.mp h2).2 hne1
      have ha_lt : a < p.largestPart := by have := p.le_largestPart_of_mem ha_p; omega
      have hcnt : (deEGeToDeEq p hp).parts.count a = p.parts.count a := by
        rw [deEGeToDeEq, shiftPart_count]; split_ifs <;> omega
      rw [hcnt]
      exact hp'.2.1 a ha_p hae ha_lt
  · rw [hL]; exact hp'.2.2.1.add_odd odd_one
  · rw [hL, deEGeToDeEq, shiftPart_count]
    have hne : p.largestPart + 1 ∉ p.parts := fun hmem ↦
      Nat.not_succ_le_self p.largestPart (p.le_largestPart_of_mem hmem)
    have h0 : p.parts.count (p.largestPart + 1) = 0 := Multiset.count_eq_zero.mpr hne
    have hge : k ≤ p.parts.count p.largestPart := by rcases hp'.2.2.2 with h | h <;> omega
    split_ifs <;> omega

private def deEqToDeEGe {n k : ℕ} (hn : 0 < n) (q : (n + k).Partition)
    (hq : q ∈ deEqFinset k (n + k)) : n.Partition :=
  have hq' := mem_deEqFinset.mp hq
  have hMgt1 : 1 < q.largestPart := by
    by_contra! hle
    have hM1 : q.largestPart = 1 := by have := q.largestPart_pos hq'.1; omega
    have heq := eq_replicate_of_largestPart_one hM1 hq'.2.2.2
    omega
  shiftPart k q q.largestPart (q.largestPart - 1) (by omega) hq'.2.2.2.ge
    (sub_mul_add_mul_pred (by omega) (by
      have := sum_sub_replicate_add q k q.largestPart (replicate_le_of_le_count hq'.2.2.2.ge)
      omega))

private lemma deEqToDeEGe_largestPart {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {q : (n + k).Partition}
    (hq : q ∈ deEqFinset k (n + k)) :
    (deEqToDeEGe hn q hq).largestPart = q.largestPart - 1 := by
  have hq' := mem_deEqFinset.mp hq
  have hMgt1 : 1 < q.largestPart := by
    by_contra! hle
    have hM1 : q.largestPart = 1 := by have := q.largestPart_pos hq'.1; omega
    have heq := eq_replicate_of_largestPart_one hM1 hq'.2.2.2
    omega
  exact shiftPart_down_largestPart hk q (by obtain ⟨m, _⟩ := hq'.2.2.1; omega) hq'.2.2.2

private lemma deEqToDeEGe_mem {n k : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {q : (n + k).Partition}
    (hq : q ∈ deEqFinset k (n + k)) :
    deEqToDeEGe hn q hq ∈ deEGeFinset k n := by
  have hq' := mem_deEqFinset.mp hq
  have hL := deEqToDeEGe_largestPart hk hn hq
  rw [mem_deEGeFinset]
  have hMeven : Even (q.largestPart - 1) := by
    obtain ⟨m, hm⟩ := hq'.2.2.1; exact ⟨m, by omega⟩
  refine ⟨hn, ?_, hL ▸ hMeven, ?_⟩
  · intro a ha hae halt
    rw [hL] at halt
    have hne1 : a ≠ q.largestPart := by omega
    have hne2 : a ≠ q.largestPart - 1 := by omega
    have ha_q : a ∈ q.parts := by
      rcases Multiset.mem_add.mp ha with h1 | h2
      · exact mem_of_mem_sub h1
      · exact absurd (Multiset.mem_replicate.mp h2).2 hne2
    have hcnt : (deEqToDeEGe hn q hq).parts.count a = q.parts.count a := by
      rw [deEqToDeEGe, shiftPart_count]; split_ifs <;> omega
    rw [hcnt]
    exact hq'.2.1 a ha_q hae
  · rw [hL]
    have hne : q.largestPart - 1 ≠ q.largestPart := by have := q.largestPart_pos hq'.1; omega
    have hcnt_q : q.parts.count (q.largestPart - 1) ≤ 1 := by
      by_cases hmem : q.largestPart - 1 ∈ q.parts
      · exact hq'.2.1 _ hmem hMeven
      · rw [Multiset.count_eq_zero.mpr hmem]; omega
    have hcnt : (deEqToDeEGe hn q hq).parts.count (q.largestPart - 1) =
        q.parts.count (q.largestPart - 1) + k := by
      rw [deEqToDeEGe, shiftPart_count]; split_ifs <;> omega
    omega

/-- **Section 4 relation (`DE_{e\ge k}(n) = DE_k(n + k)`)**: for `1 ≤ k` and all `n : ℕ`,
the generating-function-faithful `deEGeCount k n` equals `deEqCount k (n + k)`. -/
theorem deEGeCount_eq_deEqCount_add {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    deEGeCount k n = deEqCount k (n + k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [deEGeCount_zero_right, zero_add, deEqCount_def]
    symm
    rw [Finset.card_eq_one]
    refine ⟨TauCeti.Nat.Partition.ones k, ?_⟩
    ext q
    simp only [Finset.mem_singleton, mem_deEqFinset]
    constructor
    · intro hq
      have hM1 : q.largestPart = 1 := by
        have hpos := q.largestPart_pos hq.1
        have hcnt := hq.2.2.2
        have hsub := replicate_le_of_le_count hcnt.ge
        have hsum := sum_sub_replicate_add q k q.largestPart hsub
        by_contra! hne
        have hlt : 1 < q.largestPart := by omega
        have hmul : 1 * k < q.largestPart * k := Nat.mul_lt_mul_of_pos_right hlt hk
        have hcomm : k * q.largestPart = q.largestPart * k := Nat.mul_comm k q.largestPart
        omega
      have hparts : q.parts = Multiset.replicate k 1 := by
        have h1 : q.parts.count 1 = k := hM1 ▸ hq.2.2.2
        have hge := replicate_le_of_le_count h1.ge
        refine le_antisymm (Multiset.le_iff_count.mpr fun a ↦ ?_) hge
        rw [Multiset.count_replicate]
        split_ifs with ha
        · subst ha; exact h1.le
        · suffices a ∉ q.parts by rw [Multiset.count_eq_zero.mpr this]
          intro hmem
          have := q.parts_pos hmem
          have := q.le_largestPart_of_mem hmem
          omega
      ext1
      rw [hparts, TauCeti.Nat.Partition.ones_parts]
    · rintro rfl
      refine ⟨by omega, fun a ha hae ↦ ?_, ?_, ?_⟩
      · rw [TauCeti.Nat.Partition.ones_parts] at ha
        rw [(Multiset.mem_replicate.mp ha).2] at hae
        exact absurd hae (by decide)
      · rw [Nat.Partition.largestPart_ones (by omega)]
        exact odd_one
      · rw [Nat.Partition.largestPart_ones (by omega), TauCeti.Nat.Partition.ones_parts,
          Multiset.count_replicate, ite_eq_left rfl]
  · rw [deEGeCount_pos_eq hn, deEqCount_def]
    refine Finset.card_bij' (fun p hp ↦ deEGeToDeEq p hp)
      (fun q hq ↦ deEqToDeEGe hn q hq)
      (fun p hp ↦ deEGeToDeEq_mem hk hp)
      (fun q hq ↦ deEqToDeEGe_mem hk hn hq) ?_ ?_
    · intro p hp
      ext a
      have hL := deEGeToDeEq_largestPart hk hp
      have hp' := mem_deEGeFinset.mp hp
      have hne : p.largestPart + 1 ∉ p.parts := fun hmem ↦
        Nat.not_succ_le_self p.largestPart (p.le_largestPart_of_mem hmem)
      have h0 : p.parts.count (p.largestPart + 1) = 0 := Multiset.count_eq_zero.mpr hne
      have hge : k ≤ p.parts.count p.largestPart := by rcases hp'.2.2.2 with h | h <;> omega
      rw [deEqToDeEGe, shiftPart_count, hL, Nat.add_sub_cancel, deEGeToDeEq, shiftPart_count]
      split_ifs with h1 <;> (try subst h1) <;> simp <;> omega
    · intro q hq
      ext a
      have hL := deEqToDeEGe_largestPart hk hn hq
      have hq' := mem_deEqFinset.mp hq
      have hMpos : 0 < q.largestPart := q.largestPart_pos hq'.1
      have hcnt := hq'.2.2.2
      rw [deEGeToDeEq, shiftPart_count, hL, Nat.sub_add_cancel hMpos, deEqToDeEGe, shiftPart_count]
      split_ifs with h1 <;> (try subst h1) <;> simp <;> omega

/-- **Section 4 relation (`DE_{e\ge k}(n - k) = DE_k(n)`)**: for `1 ≤ k ≤ n`,
`deEGeCount k (n - k) = deEqCount k n`. -/
theorem deEGeCount_sub_eq_deEqCount {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    deEGeCount k (n - k) = deEqCount k n := by
  have := deEGeCount_eq_deEqCount_add hk (n - k)
  rwa [Nat.sub_add_cancel hkn] at this

/-- Equation `\eqref{pt5e1}`: for all `n : ℕ`, `DE_e(n) = DE_1(n + 1)`. -/
theorem deECount_eq_deEqCount_one_succ (n : ℕ) :
    deECount n = deEqCount 1 (n + 1) := by
  rw [← deEGeCount_one_eq, deEGeCount_eq_deEqCount_add le_rfl n]

/-- Combinatorial relation `\eqref{pt7e2}`: for all `n ≥ 2`,
`deEGeCount 2 (n - 2) + deGeCount 3 n = deGeCount 2 n`. -/
theorem deEGeCount_two_sub_two_add_deGeCount_three {n : ℕ} (hn : 2 ≤ n) :
    deEGeCount 2 (n - 2) + deGeCount 3 n = deGeCount 2 n := by
  rw [deEGeCount_sub_eq_deEqCount (by omega) hn]
  exact (deGeCount_eq_deEqCount_add_deGeCount_succ 2 n).symm

/-! ### Explicit Discrepancy Witnesses for Definitions 3 and 5 -/

/-- The partition `2 + 2 + 2` of `6` satisfies the literal prose of Definition `\ref{d3}` (`DE_e`),
yet is excluded from the generating-function-faithful finset `deEFinset 6` because `2` occurs `3`
times. -/
theorem witness_deE_six_mem_sdiff :
    ∃ p : (6 : ℕ).Partition, p ∈ deEUnrestrictedFinset 6 ∧ p ∉ deEFinset 6 := by
  set p : (6 : ℕ).Partition := Nat.Partition.ofSums 6 {2, 2, 2} (by decide)
  have hparts : p.parts = {2, 2, 2} := by
    simp [p, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have hL : p.largestPart = 2 := by
    rw [Nat.Partition.largestPart_eq_iff (by omega), hparts]
    simp
  refine ⟨p, ?_, ?_⟩
  · rw [mem_deEUnrestrictedFinset]
    refine ⟨by omega, fun a ha _ halt ↦ ?_, ?_⟩
    · rw [hparts] at ha
      rw [hL] at halt
      simp at ha
      omega
    · rw [hL]; exact even_two
  · rw [mem_deEFinset]
    intro h
    have hcnt := h.2.2.2
    rw [hL, hparts] at hcnt
    simp at hcnt

/-- Every partition in `deEFinset 6` belongs to `deEUnrestrictedFinset 6`, and `2 + 2 + 2` witnesses
strict inequality `deECount 6 < deEUnrestrictedCount 6`. -/
theorem deECount_six_lt_deEUnrestrictedCount_six :
    deECount 6 < deEUnrestrictedCount 6 := by
  rw [deECount_pos_eq (by omega), deEUnrestrictedCount_def]
  obtain ⟨p, hp_unr, hp_not⟩ := witness_deE_six_mem_sdiff
  exact Finset.card_lt_card
    ⟨fun q hq ↦ mem_deEUnrestrictedFinset.mpr
      ⟨(mem_deEFinset.mp hq).1, (mem_deEFinset.mp hq).2.1, (mem_deEFinset.mp hq).2.2.1⟩,
     fun hsub ↦ hp_not (hsub hp_unr)⟩

/-- The partition `2 + 2 + 2 + 2` of `8` witnesses `deEGeCount 2 8 < deEGeUnrestrictedCount 2 8`. -/
theorem deEGeCount_two_eight_lt_unrestricted :
    deEGeCount 2 8 < deEGeUnrestrictedCount 2 8 := by
  rw [deEGeCount_pos_eq (by omega), deEGeUnrestrictedCount_def]
  set p : (8 : ℕ).Partition := Nat.Partition.ofSums 8 {2, 2, 2, 2} (by decide)
  have hparts : p.parts = {2, 2, 2, 2} := by
    simp [p, Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
  have hL : p.largestPart = 2 := by
    rw [Nat.Partition.largestPart_eq_iff (by omega), hparts]
    simp
  have hp_unr : p ∈ deEGeUnrestrictedFinset 2 8 := by
    rw [mem_deEGeUnrestrictedFinset]
    refine ⟨by omega, fun a ha _ halt ↦ ?_, ?_, ?_⟩
    · rw [hparts] at ha
      rw [hL] at halt
      simp at ha
      omega
    · rw [hL]; exact even_two
    · rw [hL, hparts]; decide
  have hp_not : p ∉ deEGeFinset 2 8 := by
    rw [mem_deEGeFinset]
    intro h
    have hcnt := h.2.2.2
    rw [hL, hparts] at hcnt
    norm_num at hcnt
  exact Finset.card_lt_card
    ⟨fun q hq ↦ mem_deEGeUnrestrictedFinset.mpr
      ⟨(mem_deEGeFinset.mp hq).1, (mem_deEGeFinset.mp hq).2.1,
       (mem_deEGeFinset.mp hq).2.2.1, by rcases (mem_deEGeFinset.mp hq).2.2.2 with h | h <;> omega⟩,
     fun hsub ↦ hp_not (hsub hp_unr)⟩

end Papers.arxiv_2602_15454
