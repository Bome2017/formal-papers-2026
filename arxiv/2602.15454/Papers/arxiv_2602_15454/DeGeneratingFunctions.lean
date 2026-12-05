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

public import Papers.arxiv_2602_15454.GeneratingFunctions

/-!
# Generating Functions for `DE_k`, `DE_{\ge k}`, `DE_e`, `DE_{ek}`, and `DE_{e\ge k}`

Formal power series generating functions in `R⟦X⟧` (for any commutative ring `R`) for the
restricted distinct-even-part partition functions in Sections 1 and 2 of Bardhan--Saikia
(`arXiv:2602.15454`).

## Main declarations

- `deEqSeries_eq_tsum`: `\eqref{s2e2}`, generating series of $DE_k(n)$ for $k \ge 1$.
- `deGeSeries_eq_tsum`: `\eqref{s2e1}`, generating series of $DE_{\ge k}(n)$ for $k \ge 1$.
- `deESeries_eq_tsum`: `\eqref{d3e}`, generating series of $DE_e(n)$.
- `deEkSeries_eq_tsum`: `\eqref{d4e}`, generating series of $DE_{ek}(n)$ for $k \ge 1$.
- `deEGeSeries_eq_tsum`: `\eqref{d5e}`, generating series of $DE_{e\ge k}(n)$ for $k \ge 1$.
- `de1Series_eq_tsum`, `de2Series_eq_tsum`, `de3Series_eq_tsum`: Andrews--Bachraoui generating
  functions `\eqref{ie7}`, `\eqref{ie8}`, and `\eqref{ie9}`.
-/

@[expose] public section

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Papers.arxiv_2602_15454

/-! ### Power-Series Cutoff Summation Helper -/

private lemma hasSum_of_X_pow_dvd {R : Type*} [CommRing R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} (hf : ∀ n m : ℕ, n < m → (X : R⟦X⟧) ^ (n + 1) ∣ f m) :
    HasSum f (PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), coeff n (f m)) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (n + 1)) fun s hs ↦ ?_
  rw [coeff_mk, map_sum, ← Finset.sum_subset hs]
  intro m _ hm
  have hlt : n < m := by
    rw [Finset.mem_range] at hm
    omega
  exact (X_pow_dvd_iff.mp (hf n m hlt)) n (Nat.lt_succ_self n)

/-! ### Bounded Even-Distinct / Odd-Part Combinatorial Decompositions -/

/-- Finset of partitions of `r` whose even parts are distinct and `≤ 2 * m`, and whose odd parts
are `< 2 * m + 1`. -/
noncomputable def oddMaxBoundedFinset (m r : ℕ) : Finset r.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    (∀ a ∈ p.parts, (Even a → a ≤ 2 * m) ∧ (Odd a → a < 2 * m + 1)) ∧ HasDistinctEvenParts p

@[simp, grind =]
theorem mem_oddMaxBoundedFinset {m r : ℕ} {p : r.Partition} :
    p ∈ oddMaxBoundedFinset m r ↔
      (∀ a ∈ p.parts, (Even a → a ≤ 2 * m) ∧ (Odd a → a < 2 * m + 1)) ∧
        HasDistinctEvenParts p := by
  classical
  simp [oddMaxBoundedFinset]

/-- Finset of partitions of `r` whose even parts are distinct and `≤ 2 * m`, and whose odd parts
are `< 2 * (m + 1) + 1`. -/
noncomputable def oddMaxSuccBoundedFinset (m r : ℕ) : Finset r.Partition := by
  classical
  exact Finset.univ.filter fun p ↦
    (∀ a ∈ p.parts, (Even a → a ≤ 2 * m) ∧ (Odd a → a < 2 * (m + 1) + 1)) ∧
      HasDistinctEvenParts p

private lemma sigma_part_pair_eq {a b a' b' : ℕ}
    {p1 : a.Partition} {p2 : b.Partition} {q1 : a'.Partition} {q2 : b'.Partition}
    (h1 : p1.parts = q1.parts) (h2 : p2.parts = q2.parts) :
    (⟨(a, b), (p1, p2)⟩ : Σ ij : ℕ × ℕ, ij.1.Partition × ij.2.Partition) =
      ⟨(a', b'), (q1, q2)⟩ := by
  have ha : a = a' := by rw [← p1.parts_sum, h1, q1.parts_sum]
  have hb : b = b' := by rw [← p2.parts_sum, h2, q2.parts_sum]
  subst ha hb
  simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and]
  exact ⟨by ext1; exact h1, by ext1; exact h2⟩

/-- Coefficient of `X^r` in `evenDistinctPoly R m * oddLeSeries R m`. -/
theorem coeff_evenDistinctPoly_mul_oddLeSeries (R : Type*) [CommRing R] (m r : ℕ) :
    coeff r (evenDistinctPoly R m * oddLeSeries R m) =
      ((oddMaxBoundedFinset m r).card : R) := by
  classical
  rw [coeff_mul]
  have hsum :
      (∑ ij ∈ Finset.antidiagonal r,
        coeff ij.1 (evenDistinctPoly R m) * coeff ij.2 (oddLeSeries R m)) =
        ((∑ ij ∈ Finset.antidiagonal r,
          (evenDistinctBoundedFinset m ij.1 ×ˢ oddBoundedFinset m ij.2).card : ℕ) : R) := by
    push_cast
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [coeff_evenDistinctPoly, coeff_oddLeSeries, Finset.card_product, Nat.cast_mul]
  rw [hsum, ← Finset.card_sigma]
  congr 1
  refine Finset.card_bij'
    (fun s _ ↦
      { parts := s.2.1.parts + s.2.2.parts
        parts_pos := fun ha ↦ (Multiset.mem_add.mp ha).elim s.2.1.parts_pos s.2.2.parts_pos
        parts_sum := by
          have had := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp ‹s ∈ _›).1
          rw [Multiset.sum_add, s.2.1.parts_sum, s.2.2.parts_sum]; omega })
    (fun p _ ↦
      let ev := p.parts.filter Even
      let od := p.parts.filter (fun a ↦ ¬ Even a)
      ⟨(ev.sum, od.sum),
        ⟨{ parts := ev
           parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
           parts_sum := rfl },
         { parts := od
           parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
           parts_sum := rfl }⟩⟩)
    (fun s hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_evenDistinctBoundedFinset, mem_oddBoundedFinset] at hs
      simp only [mem_oddMaxBoundedFinset]
      refine ⟨fun a ha ↦ ?_, fun a ha hae ↦ ?_⟩
      · rcases Multiset.mem_add.mp ha with h1 | h2
        · refine ⟨fun _ ↦ (hs.2.1.1 a h1).2, fun ho ↦ ?_⟩
          exact absurd (hs.2.1.1 a h1).1 (Nat.not_even_iff_odd.mpr ho)
        · refine ⟨fun he ↦ ?_, fun _ ↦ (hs.2.2 a h2).2⟩
          exact absurd he (Nat.not_even_iff_odd.mpr (hs.2.2 a h2).1)
      · rw [Multiset.count_add]
        have hnot : a ∉ s.2.2.parts := fun hm ↦
          (Nat.not_even_iff_odd.mpr (hs.2.2 a hm).1) hae
        rw [Multiset.count_eq_zero.mpr hnot, add_zero]
        rcases Multiset.mem_add.mp ha with h1 | h2
        · exact hs.2.1.2 a h1 hae
        · exact absurd h2 hnot)
    (fun p hp ↦ by
      simp only [mem_oddMaxBoundedFinset] at hp
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_evenDistinctBoundedFinset, mem_oddBoundedFinset]
      have hsum := Multiset.sum_filter_add_sum_filter_not Even (s := p.parts)
      rw [p.parts_sum] at hsum
      refine ⟨hsum, ⟨fun a ha ↦ ?_, fun a ha hae ↦ ?_⟩, fun a ha ↦ ?_⟩
      · obtain ⟨ha_p, hae⟩ := Multiset.mem_filter.mp ha
        exact ⟨hae, (hp.1 a ha_p).1 hae⟩
      · obtain ⟨ha_p, _⟩ := Multiset.mem_filter.mp ha
        calc (p.parts.filter Even).count a ≤ p.parts.count a :=
              Multiset.count_le_of_le a (Multiset.filter_le Even p.parts)
          _ ≤ 1 := hp.2 a ha_p hae
      · obtain ⟨ha_p, hne⟩ := Multiset.mem_filter.mp ha
        have hodd := Nat.not_even_iff_odd.mp hne
        exact ⟨hodd, (hp.1 a ha_p).2 hodd⟩)
    (fun s hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_evenDistinctBoundedFinset, mem_oddBoundedFinset] at hs
      have hfev : (s.2.1.parts + s.2.2.parts).filter Even = s.2.1.parts := by
        rw [Multiset.filter_add,
          Multiset.filter_eq_self.mpr (fun a ha ↦ (hs.2.1.1 a ha).1),
          Multiset.filter_eq_nil.mpr (fun a ha ↦ Nat.not_even_iff_odd.mpr (hs.2.2 a ha).1),
          add_zero]
      have hfod : (s.2.1.parts + s.2.2.parts).filter (fun a ↦ ¬ Even a) = s.2.2.parts := by
        rw [Multiset.filter_add,
          Multiset.filter_eq_nil.mpr (fun a ha not_ev ↦ not_ev (hs.2.1.1 a ha).1),
          Multiset.filter_eq_self.mpr (fun a ha ↦ Nat.not_even_iff_odd.mpr (hs.2.2 a ha).1),
          zero_add]
      exact sigma_part_pair_eq hfev hfod)
    (fun p _ ↦ by ext1; exact Multiset.filter_add_not Even p.parts)

/-- Coefficient of `X^r` in `evenDistinctPoly R m * oddLeSeries R (m + 1)` counts
`oddMaxSuccBoundedFinset m r`. -/
theorem coeff_evenDistinctPoly_mul_oddLeSeries_succ (R : Type*) [CommRing R] (m r : ℕ) :
    coeff r (evenDistinctPoly R m * oddLeSeries R (m + 1)) =
      ((oddMaxSuccBoundedFinset m r).card : R) := by
  classical
  rw [coeff_mul]
  have hsum :
      (∑ ij ∈ Finset.antidiagonal r,
        coeff ij.1 (evenDistinctPoly R m) * coeff ij.2 (oddLeSeries R (m + 1))) =
        ((∑ ij ∈ Finset.antidiagonal r,
          (evenDistinctBoundedFinset m ij.1 ×ˢ oddBoundedFinset (m + 1) ij.2).card : ℕ) : R) := by
    push_cast
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [coeff_evenDistinctPoly, coeff_oddLeSeries, Finset.card_product, Nat.cast_mul]
  rw [hsum, ← Finset.card_sigma]
  congr 1
  refine Finset.card_bij'
    (fun s _ ↦
      { parts := s.2.1.parts + s.2.2.parts
        parts_pos := fun ha ↦ (Multiset.mem_add.mp ha).elim s.2.1.parts_pos s.2.2.parts_pos
        parts_sum := by
          have had := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp ‹s ∈ _›).1
          rw [Multiset.sum_add, s.2.1.parts_sum, s.2.2.parts_sum]; omega })
    (fun p _ ↦
      let ev := p.parts.filter Even
      let od := p.parts.filter (fun a ↦ ¬ Even a)
      ⟨(ev.sum, od.sum),
        ⟨{ parts := ev
           parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
           parts_sum := rfl },
         { parts := od
           parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
           parts_sum := rfl }⟩⟩)
    (fun s hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_evenDistinctBoundedFinset, mem_oddBoundedFinset] at hs
      simp only [oddMaxSuccBoundedFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun a ha ↦ ?_, fun a ha hae ↦ ?_⟩
      · rcases Multiset.mem_add.mp ha with h1 | h2
        · refine ⟨fun _ ↦ (hs.2.1.1 a h1).2, fun ho ↦ ?_⟩
          exact absurd (hs.2.1.1 a h1).1 (Nat.not_even_iff_odd.mpr ho)
        · refine ⟨fun he ↦ ?_, fun _ ↦ (hs.2.2 a h2).2⟩
          exact absurd he (Nat.not_even_iff_odd.mpr (hs.2.2 a h2).1)
      · rw [Multiset.count_add]
        have hnot : a ∉ s.2.2.parts := fun hm ↦
          (Nat.not_even_iff_odd.mpr (hs.2.2 a hm).1) hae
        rw [Multiset.count_eq_zero.mpr hnot, add_zero]
        rcases Multiset.mem_add.mp ha with h1 | h2
        · exact hs.2.1.2 a h1 hae
        · exact absurd h2 hnot)
    (fun p hp ↦ by
      simp only [oddMaxSuccBoundedFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_evenDistinctBoundedFinset, mem_oddBoundedFinset]
      have hsum := Multiset.sum_filter_add_sum_filter_not Even (s := p.parts)
      rw [p.parts_sum] at hsum
      refine ⟨hsum, ⟨fun a ha ↦ ?_, fun a ha hae ↦ ?_⟩, fun a ha ↦ ?_⟩
      · obtain ⟨ha_p, hae⟩ := Multiset.mem_filter.mp ha
        exact ⟨hae, (hp.1 a ha_p).1 hae⟩
      · obtain ⟨ha_p, _⟩ := Multiset.mem_filter.mp ha
        calc (p.parts.filter Even).count a ≤ p.parts.count a :=
              Multiset.count_le_of_le a (Multiset.filter_le Even p.parts)
          _ ≤ 1 := hp.2 a ha_p hae
      · obtain ⟨ha_p, hne⟩ := Multiset.mem_filter.mp ha
        have hodd := Nat.not_even_iff_odd.mp hne
        exact ⟨hodd, (hp.1 a ha_p).2 hodd⟩)
    (fun s hs ↦ by
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        mem_evenDistinctBoundedFinset, mem_oddBoundedFinset] at hs
      have hfev : (s.2.1.parts + s.2.2.parts).filter Even = s.2.1.parts := by
        rw [Multiset.filter_add,
          Multiset.filter_eq_self.mpr (fun a ha ↦ (hs.2.1.1 a ha).1),
          Multiset.filter_eq_nil.mpr (fun a ha ↦ Nat.not_even_iff_odd.mpr (hs.2.2 a ha).1),
          add_zero]
      have hfod : (s.2.1.parts + s.2.2.parts).filter (fun a ↦ ¬ Even a) = s.2.2.parts := by
        rw [Multiset.filter_add,
          Multiset.filter_eq_nil.mpr (fun a ha not_ev ↦ not_ev (hs.2.1.1 a ha).1),
          Multiset.filter_eq_self.mpr (fun a ha ↦ Nat.not_even_iff_odd.mpr (hs.2.2 a ha).1),
          zero_add]
      exact sigma_part_pair_eq hfev hfod)
    (fun p _ ↦ by ext1; exact Multiset.filter_add_not Even p.parts)

private lemma replicate_le_count {α : Type*} [DecidableEq α] {s : Multiset α}
    {k : ℕ} {m : α} (h : k ≤ s.count m) : Multiset.replicate k m ≤ s :=
  Multiset.le_iff_count.mpr fun a ↦ by
    rw [Multiset.count_replicate]
    split_ifs with ha
    · subst ha; exact h
    · exact Nat.zero_le _

private lemma card_deEqFinset_filter_largestPart {k : ℕ} (hk : 1 ≤ k) (m r : ℕ) :
    ((deEqFinset k r).filter fun p ↦ p.largestPart = 2 * m + 1).card =
      if (2 * m + 1) * k ≤ r then (oddMaxBoundedFinset m (r - (2 * m + 1) * k)).card else 0 := by
  classical
  have hcomm : k * (2 * m + 1) = (2 * m + 1) * k := Nat.mul_comm _ _
  have hpos_mul : 0 < (2 * m + 1) * k := Nat.mul_pos (by omega) hk
  split_ifs with hle
  · refine Finset.card_bij'
      (fun p hp ↦
        { parts := p.parts - Multiset.replicate k (2 * m + 1)
          parts_pos := fun ha ↦ p.parts_pos (Multiset.subset_of_le (Multiset.sub_le_self _ _) ha)
          parts_sum := by
            have hmem := Finset.mem_filter.mp hp
            have hcnt : k ≤ p.parts.count (2 * m + 1) := by
              have hc := (mem_deEqFinset.mp hmem.1).2.2.2
              rw [hmem.2] at hc; exact hc.ge
            have hsub := replicate_le_count hcnt
            have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hsub)
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum, hcomm] at hs
            omega })
      (fun q _ ↦
        { parts := q.parts + Multiset.replicate k (2 * m + 1)
          parts_pos := fun ha ↦ by
            rcases Multiset.mem_add.mp ha with ha | ha
            · exact q.parts_pos ha
            · rw [(Multiset.mem_replicate.mp ha).2]; omega
          parts_sum := by
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum, hcomm]
            omega })
      (fun p hp ↦ by
        simp only [Finset.mem_filter, mem_deEqFinset, oddMaxBoundedFinset, Finset.mem_univ,
          true_and] at hp ⊢
        obtain ⟨⟨_, hdist, _, hcnt_eq⟩, hM⟩ := hp
        rw [hM] at hcnt_eq
        refine ⟨fun a ha ↦ ?_, fun a ha hae ↦ ?_⟩
        · have ha_p := Multiset.subset_of_le (Multiset.sub_le_self _ _) ha
          have hle_M := p.le_largestPart_of_mem ha_p
          rw [hM] at hle_M
          refine ⟨fun he ↦ ?_, fun _ ↦ ?_⟩
          · have hne : a ≠ 2 * m + 1 := by
              intro heq; subst heq; exact Nat.not_even_iff_odd.mpr ⟨m, rfl⟩ he
            omega
          · have hne : a ≠ 2 * m + 1 := by
              intro heq; subst heq
              have hc0 : (p.parts - Multiset.replicate k (2 * m + 1)).count (2 * m + 1) = 0 := by
                rw [Multiset.count_sub, Multiset.count_replicate_self, hcnt_eq]; omega
              exact absurd (Multiset.count_pos.mpr ha) (by omega)
            omega
        · have ha_p := Multiset.subset_of_le (Multiset.sub_le_self _ _) ha
          calc (p.parts - Multiset.replicate k (2 * m + 1)).count a ≤ p.parts.count a :=
                Multiset.count_le_of_le a (Multiset.sub_le_self _ _)
            _ ≤ 1 := hdist a ha_p hae)
      (fun q hq ↦ by
        simp only [oddMaxBoundedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_deEqFinset] at hq ⊢
        have hM : ({ parts := q.parts + Multiset.replicate k (2 * m + 1)
                     parts_pos := fun ha ↦ by
                       rcases Multiset.mem_add.mp ha with ha | ha
                       · exact q.parts_pos ha
                       · rw [(Multiset.mem_replicate.mp ha).2]; omega
                     parts_sum := by
                       rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
                         q.parts_sum, hcomm]; omega } : r.Partition).largestPart = 2 * m + 1 := by
          rw [Nat.Partition.largestPart_eq_iff (by omega)]
          refine ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)), ?_⟩
          intro a ha
          rcases Multiset.mem_add.mp ha with ha_q | ha_r
          · rcases Nat.even_or_odd a with he | ho
            · have := (hq.1 a ha_q).1 he; omega
            · have := (hq.1 a ha_q).2 ho; omega
          · rw [(Multiset.mem_replicate.mp ha_r).2]
        refine ⟨⟨by omega, fun a ha hae ↦ ?_, ⟨m, hM⟩, ?_⟩, hM⟩
        · rw [Multiset.count_add, Multiset.count_replicate]
          split_ifs with heq
          · subst heq; exact absurd (⟨m, rfl⟩ : Odd (2 * m + 1)) (Nat.not_odd_iff_even.mpr hae)
          · rw [add_zero]
            rcases Multiset.mem_add.mp ha with ha_q | ha_r
            · exact hq.2 a ha_q hae
            · exact absurd (Multiset.mem_replicate.mp ha_r).2.symm heq
        · rw [hM, Multiset.count_add, Multiset.count_replicate_self]
          have hnot : 2 * m + 1 ∉ q.parts := fun hm ↦ by
            have := (hq.1 _ hm).2 ⟨m, rfl⟩; omega
          rw [Multiset.count_eq_zero.mpr hnot, zero_add])
      (fun p hp ↦ by
        ext1
        have hmem := Finset.mem_filter.mp hp
        have hcnt : k ≤ p.parts.count (2 * m + 1) := by
          have hc := (mem_deEqFinset.mp hmem.1).2.2.2
          rw [hmem.2] at hc; exact hc.ge
        exact Multiset.sub_add_cancel (replicate_le_count hcnt))
      (fun q _ ↦ by ext1; exact Multiset.add_sub_cancel_right)
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hcnt : k ≤ p.parts.count (2 * m + 1) := by
      have hc := (mem_deEqFinset.mp hmem.1).2.2.2
      rw [hmem.2] at hc; exact hc.ge
    have hsub := replicate_le_count hcnt
    have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hsub)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum, hcomm] at hs
    omega

private lemma card_deGeFinset_filter_largestPart {k : ℕ} (hk : 1 ≤ k) (m r : ℕ) :
    ((deGeFinset k r).filter fun p ↦ p.largestPart = 2 * m + 1).card =
      if (2 * m + 1) * k ≤ r then
        (oddMaxSuccBoundedFinset m (r - (2 * m + 1) * k)).card
      else 0 := by
  classical
  have hcomm : k * (2 * m + 1) = (2 * m + 1) * k := Nat.mul_comm _ _
  have hpos_mul : 0 < (2 * m + 1) * k := Nat.mul_pos (by omega) hk
  split_ifs with hle
  · refine Finset.card_bij'
      (fun p hp ↦
        { parts := p.parts - Multiset.replicate k (2 * m + 1)
          parts_pos := fun ha ↦ p.parts_pos (Multiset.subset_of_le (Multiset.sub_le_self _ _) ha)
          parts_sum := by
            have hmem := Finset.mem_filter.mp hp
            have hcnt : k ≤ p.parts.count (2 * m + 1) := by
              have hc := (mem_deGeFinset.mp hmem.1).2.2.2
              rw [hmem.2] at hc; exact hc
            have hsub := replicate_le_count hcnt
            have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hsub)
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum, hcomm] at hs
            omega })
      (fun q _ ↦
        { parts := q.parts + Multiset.replicate k (2 * m + 1)
          parts_pos := fun ha ↦ by
            rcases Multiset.mem_add.mp ha with ha | ha
            · exact q.parts_pos ha
            · rw [(Multiset.mem_replicate.mp ha).2]; omega
          parts_sum := by
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, q.parts_sum, hcomm]
            omega })
      (fun p hp ↦ by
        simp only [Finset.mem_filter, mem_deGeFinset, oddMaxSuccBoundedFinset, Finset.mem_univ,
          true_and] at hp ⊢
        obtain ⟨⟨_, hdist, _, _⟩, hM⟩ := hp
        refine ⟨fun a ha ↦ ?_, fun a ha hae ↦ ?_⟩
        · have ha_p := Multiset.subset_of_le (Multiset.sub_le_self _ _) ha
          have hle_M := p.le_largestPart_of_mem ha_p
          rw [hM] at hle_M
          refine ⟨fun he ↦ ?_, fun _ ↦ by omega⟩
          have hne : a ≠ 2 * m + 1 := by
            intro heq; subst heq; exact Nat.not_even_iff_odd.mpr ⟨m, rfl⟩ he
          omega
        · have ha_p := Multiset.subset_of_le (Multiset.sub_le_self _ _) ha
          calc (p.parts - Multiset.replicate k (2 * m + 1)).count a ≤ p.parts.count a :=
                Multiset.count_le_of_le a (Multiset.sub_le_self _ _)
            _ ≤ 1 := hdist a ha_p hae)
      (fun q hq ↦ by
        simp only [oddMaxSuccBoundedFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_deGeFinset] at hq ⊢
        have hM : ({ parts := q.parts + Multiset.replicate k (2 * m + 1)
                     parts_pos := fun ha ↦ by
                       rcases Multiset.mem_add.mp ha with ha | ha
                       · exact q.parts_pos ha
                       · rw [(Multiset.mem_replicate.mp ha).2]; omega
                     parts_sum := by
                       rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
                         q.parts_sum, hcomm]; omega } : r.Partition).largestPart = 2 * m + 1 := by
          rw [Nat.Partition.largestPart_eq_iff (by omega)]
          refine ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)), ?_⟩
          intro a ha
          rcases Multiset.mem_add.mp ha with ha_q | ha_r
          · rcases Nat.even_or_odd a with he | ho
            · have := (hq.1 a ha_q).1 he; omega
            · have := (hq.1 a ha_q).2 ho; rcases ho with ⟨j, rfl⟩; omega
          · rw [(Multiset.mem_replicate.mp ha_r).2]
        refine ⟨⟨by omega, fun a ha hae ↦ ?_, ⟨m, hM⟩, ?_⟩, hM⟩
        · rw [Multiset.count_add, Multiset.count_replicate]
          split_ifs with heq
          · subst heq; exact absurd (⟨m, rfl⟩ : Odd (2 * m + 1)) (Nat.not_odd_iff_even.mpr hae)
          · rw [add_zero]
            rcases Multiset.mem_add.mp ha with ha_q | ha_r
            · exact hq.2 a ha_q hae
            · exact absurd (Multiset.mem_replicate.mp ha_r).2.symm heq
        · rw [hM, Multiset.count_add, Multiset.count_replicate_self]; nlinarith)
      (fun p hp ↦ by
        ext1
        have hmem := Finset.mem_filter.mp hp
        have hcnt : k ≤ p.parts.count (2 * m + 1) := by
          have hc := (mem_deGeFinset.mp hmem.1).2.2.2
          rw [hmem.2] at hc; exact hc
        exact Multiset.sub_add_cancel (replicate_le_count hcnt))
      (fun q _ ↦ by ext1; exact Multiset.add_sub_cancel_right)
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hcnt : k ≤ p.parts.count (2 * m + 1) := by
      have hc := (mem_deGeFinset.mp hmem.1).2.2.2
      rw [hmem.2] at hc; exact hc
    have hsub := replicate_le_count hcnt
    have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hsub)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum, hcomm] at hs
    omega

/-! ### Generating Functions `\eqref{s2e2}`, `\eqref{s2e1}`, `\eqref{d3e}`--`\eqref{d5e}` -/

/-- **Equation `\eqref{s2e2}`**: for `1 ≤ k`,
$\sum_{n \ge 0} DE_k(n) X^n = \sum_{m \ge 0} \frac{(-X^2; X^2)_m}{(X; X^2)_m} X^{(2m+1)k}$
in `R⟦X⟧`. -/
theorem deEqSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    deEqSeries R k =
      ∑' m : ℕ, evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ ((2 * m + 1) * k) := by
  have hsum := hasSum_of_X_pow_dvd
    (f := fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ ((2 * m + 1) * k))
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _
  rw [hsum.tsum_eq]
  ext r
  rw [coeff_deEqSeries, coeff_mk, deEqCount_def]
  have hpart : (deEqFinset k r).card =
      ∑ m ∈ Finset.range (r + 1),
        ((deEqFinset k r).filter fun p ↦ p.largestPart = 2 * m + 1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hp ↦ ?_, fun ⟨m, _, hp, _⟩ ↦ hp⟩
      obtain ⟨hpos, _, ⟨m, hm⟩, _⟩ := mem_deEqFinset.mp hp
      refine ⟨m, ?_, hp, hm⟩
      have hmem_M : p.largestPart ∈ p.parts :=
        ((Nat.Partition.largestPart_eq_iff (Nat.Partition.largestPart_pos hpos p)).mp rfl).1
      have hle_r := p.le_of_mem_parts hmem_M
      omega
    · intro m₁ _ m₂ _ hne
      exact Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ hne (by omega)
  rw [hpart, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [card_deEqFinset_filter_largestPart hk m r, coeff_mul_X_pow']
  split_ifs with hle
  · rw [coeff_evenDistinctPoly_mul_oddLeSeries]
  · simp

/-- **Equation `\eqref{s2e1}`**: for `1 ≤ k`,
$\sum_{n \ge 0} DE_{\ge k}(n) X^n = \sum_{m \ge 0} \frac{(-X^2; X^2)_m}{(X; X^2)_{m+1}} X^{(2m+1)k}$
in `R⟦X⟧`. -/
theorem deGeSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    deGeSeries R k =
      ∑' m : ℕ, evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ ((2 * m + 1) * k) := by
  have hsum := hasSum_of_X_pow_dvd
    (f := fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ ((2 * m + 1) * k))
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _
  rw [hsum.tsum_eq]
  ext r
  rw [coeff_deGeSeries, coeff_mk, deGeCount_def]
  have hpart : (deGeFinset k r).card =
      ∑ m ∈ Finset.range (r + 1),
        ((deGeFinset k r).filter fun p ↦ p.largestPart = 2 * m + 1).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hp ↦ ?_, fun ⟨m, _, hp, _⟩ ↦ hp⟩
      obtain ⟨hpos, _, ⟨m, hm⟩, _⟩ := mem_deGeFinset.mp hp
      refine ⟨m, ?_, hp, hm⟩
      have hmem_M : p.largestPart ∈ p.parts :=
        ((Nat.Partition.largestPart_eq_iff (Nat.Partition.largestPart_pos hpos p)).mp rfl).1
      have hle_r := p.le_of_mem_parts hmem_M
      omega
    · intro m₁ _ m₂ _ hne
      exact Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ hne (by omega)
  rw [hpart, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [card_deGeFinset_filter_largestPart hk m r, coeff_mul_X_pow']
  split_ifs with hle
  · rw [coeff_evenDistinctPoly_mul_oddLeSeries_succ]
  · simp

/-- **Equation `\eqref{d3e}`**:
$\sum_{n \ge 0} DE_e(n) X^n = \sum_{m \ge 0} \frac{(-X^2; X^2)_m}{(X; X^2)_m} X^{2m}$ in `R⟦X⟧`. -/
theorem deESeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    deESeries R =
      ∑' m : ℕ, evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ (2 * m) := by
  have hsum := hasSum_of_X_pow_dvd
    (f := fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ (2 * m))
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _
  rw [hsum.tsum_eq]
  have h1 := deEqSeries_eq_tsum R (k := 1) le_rfl
  have hsum1 := hasSum_of_X_pow_dvd
    (f := fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ ((2 * m + 1) * 1))
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by omega)) _
  rw [hsum1.tsum_eq] at h1
  ext r
  have hr := congrArg (coeff (r + 1)) h1
  rw [coeff_deEqSeries, ← deECount_eq_deEqCount_one_succ, coeff_mk] at hr
  rw [coeff_deESeries, coeff_mk, hr,
    ← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ r + 1 + 1))]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h1' : 2 * m ≤ r
    · have h2' : 2 * m + 1 ≤ r + 1 := by omega
      simp only [coeff_mul_X_pow', mul_one, h1', h2', ↓reduceIte, Nat.add_sub_add_right]
    · have h2' : ¬ 2 * m + 1 ≤ r + 1 := by omega
      simp only [coeff_mul_X_pow', mul_one, h1', h2', ↓reduceIte]
  · intro m _ hm
    rw [Finset.mem_range, not_lt] at hm
    rw [coeff_mul_X_pow', ite_eq_right (by omega)]

/-- **Equation `\eqref{d4e}`**: for `1 ≤ k`,
$\sum_{n \ge 0} DE_{ek}(n) X^n = \sum_{m \ge 0} \frac{(-X^2; X^2)_m}{(X; X^2)_{m+1}} X^{(2m+2)k}$
in `R⟦X⟧`. -/
theorem deEkSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    deEkSeries R k =
      ∑' m : ℕ, evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ ((2 * m + 2) * k) := by
  have hsum := hasSum_of_X_pow_dvd
    (f := fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ ((2 * m + 2) * k))
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _
  rw [hsum.tsum_eq]
  have hge := deGeSeries_eq_tsum R hk
  have hsum_ge := hasSum_of_X_pow_dvd
    (f := fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ ((2 * m + 1) * k))
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _
  rw [hsum_ge.tsum_eq] at hge
  ext r
  rw [coeff_deEkSeries, coeff_mk]
  by_cases hr : r < k
  · have h0 : deEkCount k r = 0 := by
      rw [deEkCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hpos, _, _, hM⟩ := mem_deEkFinset.mp hp
      have hle : p.largestPart * k ≤ r := by
        have hrep : Multiset.replicate k p.largestPart ≤ p.parts := replicate_le_count hM.ge
        have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hrep)
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum,
          Nat.mul_comm k p.largestPart] at hs
        omega
      have hMpos : 1 ≤ p.largestPart := by
        have hmem_M : p.largestPart ∈ p.parts :=
          ((Nat.Partition.largestPart_eq_iff (Nat.Partition.largestPart_pos hpos p)).mp rfl).1
        exact p.parts_pos hmem_M
      nlinarith
    rw [h0, Nat.cast_zero, eq_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [coeff_mul_X_pow', ite_eq_right (by nlinarith)]
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + k := ⟨r - k, by omega⟩
    rw [deEkCount_add_eq_deGeCount hk]
    have hn := congrArg (coeff n) hge
    rw [coeff_deGeSeries, coeff_mk] at hn
    rw [hn, ← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ n + k + 1))]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      have heq : (2 * m + 2) * k = (2 * m + 1) * k + k := by ring
      by_cases h1' : (2 * m + 1) * k ≤ n
      · have h2' : (2 * m + 2) * k ≤ n + k := by omega
        rw [heq] at h2'
        simp only [coeff_mul_X_pow', h1', h2', ↓reduceIte, heq, Nat.add_sub_add_right]
      · have h2' : ¬ (2 * m + 2) * k ≤ n + k := by omega
        simp only [coeff_mul_X_pow', h1', h2', ↓reduceIte]
    · intro m _ hm
      rw [Finset.mem_range, not_lt] at hm
      rw [coeff_mul_X_pow', ite_eq_right (by nlinarith)]

/-- **Equation `\eqref{d5e}`**: for `1 ≤ k`,
$\sum_{n \ge 0} DE_{e\ge k}(n) X^n = \sum_{m \ge 0} \frac{(-X^2; X^2)_m}{(X; X^2)_m} X^{2mk}$
in `R⟦X⟧`. -/
theorem deEGeSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {k : ℕ} (hk : 1 ≤ k) :
    deEGeSeries R k =
      ∑' m : ℕ, evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ (2 * m * k) := by
  have hsum := hasSum_of_X_pow_dvd
    (f := fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ (2 * m * k))
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _
  rw [hsum.tsum_eq]
  have heq := deEqSeries_eq_tsum R hk
  have hsum_eq := hasSum_of_X_pow_dvd
    (f := fun m : ℕ ↦ evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ ((2 * m + 1) * k))
    fun d m hm ↦ dvd_mul_of_dvd_right (pow_dvd_pow (X : R⟦X⟧) (by nlinarith)) _
  rw [hsum_eq.tsum_eq] at heq
  ext r
  have hr := congrArg (coeff (r + k)) heq
  rw [coeff_deEqSeries, ← deEGeCount_eq_deEqCount_add hk, coeff_mk] at hr
  rw [coeff_deEGeSeries, coeff_mk, hr,
    ← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ r + k + 1))]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hidx : (2 * m + 1) * k = 2 * m * k + k := by ring
    by_cases h1' : 2 * m * k ≤ r
    · have h2' : (2 * m + 1) * k ≤ r + k := by omega
      rw [hidx] at h2'
      simp only [coeff_mul_X_pow', h1', h2', ↓reduceIte, hidx, Nat.add_sub_add_right]
    · have h2' : ¬ (2 * m + 1) * k ≤ r + k := by omega
      simp only [coeff_mul_X_pow', h1', h2', ↓reduceIte]
  · intro m _ hm
    rw [Finset.mem_range, not_lt] at hm
    rw [coeff_mul_X_pow', ite_eq_right (by nlinarith)]

/-- **Equation `\eqref{ie7}`**: generating series of `DE1(n) = DE_{\ge 1}(n)`. -/
theorem de1Series_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    deGeSeries R 1 =
      ∑' m : ℕ, evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ (2 * m + 1) := by
  simpa using deGeSeries_eq_tsum R (k := 1) le_rfl

/-- **Equation `\eqref{ie8}`**: generating series of `DE2(n) = DE_{\ge 2}(n)`. -/
theorem de2Series_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    deGeSeries R 2 =
      ∑' m : ℕ, evenDistinctPoly R m * oddLeSeries R (m + 1) * (X : R⟦X⟧) ^ (4 * m + 2) := by
  convert deGeSeries_eq_tsum R (k := 2) (by decide) using 3 with m
  ring

/-- **Equation `\eqref{ie9}`**: generating series of `DE3(n) = DE_1(n)`. -/
theorem de3Series_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    deEqSeries R 1 =
      ∑' m : ℕ, evenDistinctPoly R m * oddLeSeries R m * (X : R⟦X⟧) ^ (2 * m + 1) := by
  simpa using deEqSeries_eq_tsum R (k := 1) le_rfl

end Papers.arxiv_2602_15454
