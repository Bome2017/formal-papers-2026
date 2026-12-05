module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Malik, Rishabh Sarma, "Overpartitions
   with repeated smallest non-overlined part", arXiv:2601.15601 (v2),
   https://arxiv.org/abs/2601.15601. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15601.Defs

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic-Progression Overpartition Generating Functions

This module develops a unified analytic generating-function engine for signed distinct partitions,
signed unrestricted partitions, and signed overpartitions whose parts lie in arithmetic progressions
over any complete normed field `𝕜` with `‖q‖ < 1`, and specializes it to the six overpartition
classes appearing in Malik and Sarma's paper *"Overpartitions with repeated smallest non-overlined
part"* (`arXiv:2601.15601v2`).

## Main declarations

- Arithmetic-progression restricted signed partitions and overpartitions:
  `distinctAP`, `distinctAPSigned`, `unrestrictedAP`, `unrestrictedAPSigned`,
  `overpartitionAP`, `overpartitionAPSigned`.
- Generating functions and summability (`HasSum` and `tsum` forms):
  `summable_norm_distinctAPSigned`, `hasSum_distinctAPSigned`, `tsum_distinctAPSigned`,
  `summable_norm_unrestrictedAPSigned`, `hasSum_unrestrictedAPSigned`, `tsum_unrestrictedAPSigned`,
  `overpartitionAPSigned_eq_antidiagonal`, `summable_norm_overpartitionAPSigned`,
  `hasSum_overpartitionAPSigned`, `tsum_overpartitionAPSigned`,
  `norm_overpartitionAPSigned_le`, `norm_qPochhammerInf_div_le`.
- Specializations for the six Section 4 overpartition classes:
  `hasSum_overpartitionCount`, `tsum_overpartitionCount`,
  `hasSum_evenOverpartitionCount`, `tsum_evenOverpartitionCount`,
  `hasSum_oddOverpartitionCount`, `tsum_oddOverpartitionCount`,
  `hasSum_noNonOverlinedOneOverpartitionCount`, `tsum_noNonOverlinedOneOverpartitionCount`,
  `hasSum_oddNoNonOverlinedOneCount`, `tsum_oddNoNonOverlinedOneCount`,
  `hasSum_oddNoNonOverlinedOneDiffCount`, `tsum_oddNoNonOverlinedOneDiffCount`.
-/

public section

namespace Papers.arxiv_2601_15601

/-! ### Part 1: Arithmetic-Progression Partition and Overpartition Classes -/

private theorem mem_restricted_iff {n : ℕ} {p : ℕ → Prop} [DecidablePred p]
    {x : Nat.Partition n} :
    x ∈ Nat.Partition.restricted n p ↔ ∀ i ∈ x.parts, p i := by
  simp [Nat.Partition.restricted]

private theorem mem_distincts_iff {n : ℕ} {c : Nat.Partition n} :
    c ∈ Nat.Partition.distincts n ↔ c.parts.Nodup := by
  simp [Nat.Partition.distincts]

private theorem mem_odds_iff {n : ℕ} {x : Nat.Partition n} :
    x ∈ Nat.Partition.odds n ↔ ∀ i ∈ x.parts, Odd i := by
  simp [Nat.Partition.odds, Nat.Partition.restricted, Nat.not_even_iff_odd]

/-- Distinct partitions of `n` whose parts all lie in the arithmetic progression
`{a₀ + d * j | j : ℕ}`. -/
def distinctAP (a₀ d n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.distincts n).filter fun p ↦ ∀ a ∈ p.parts, a₀ ≤ a ∧ (a - a₀) % d = 0

theorem distinctAP_def (a₀ d n : ℕ) :
    distinctAP a₀ d n =
      (Nat.Partition.distincts n).filter fun p ↦ ∀ a ∈ p.parts, a₀ ≤ a ∧ (a - a₀) % d = 0 := by
  unfold distinctAP; rfl

@[simp, grind =]
theorem mem_distinctAP {a₀ d n : ℕ} {p : Nat.Partition n} :
    p ∈ distinctAP a₀ d n ↔
      p ∈ Nat.Partition.distincts n ∧ ∀ a ∈ p.parts, a₀ ≤ a ∧ (a - a₀) % d = 0 := by
  rw [distinctAP_def, Finset.mem_filter]

/-- Signed count of distinct partitions of `n` into parts in `{a₀ + d * j | j : ℕ}`, weighted by
`ε ^ p.parts.card`. -/
def distinctAPSigned (a₀ d : ℕ) (ε : ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ distinctAP a₀ d n, ε ^ p.parts.card

theorem distinctAPSigned_def (a₀ d : ℕ) (ε : ℤ) (n : ℕ) :
    distinctAPSigned a₀ d ε n = ∑ p ∈ distinctAP a₀ d n, ε ^ p.parts.card := by
  unfold distinctAPSigned; rfl

/-- Unrestricted partitions of `n` whose parts all lie in the arithmetic progression
`{b₀ + d * j | j : ℕ}`. -/
def unrestrictedAP (b₀ d n : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n fun a ↦ b₀ ≤ a ∧ (a - b₀) % d = 0

theorem unrestrictedAP_def (b₀ d n : ℕ) :
    unrestrictedAP b₀ d n =
      Nat.Partition.restricted n fun a ↦ b₀ ≤ a ∧ (a - b₀) % d = 0 := by
  unfold unrestrictedAP; rfl

@[simp, grind =]
theorem mem_unrestrictedAP {b₀ d n : ℕ} {p : Nat.Partition n} :
    p ∈ unrestrictedAP b₀ d n ↔ ∀ a ∈ p.parts, b₀ ≤ a ∧ (a - b₀) % d = 0 := by
  rw [unrestrictedAP_def, mem_restricted_iff]

/-- Signed count of unrestricted partitions of `n` into parts in `{b₀ + d * j | j : ℕ}`, weighted
by `ε ^ p.parts.card`. -/
def unrestrictedAPSigned (b₀ d : ℕ) (ε : ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ unrestrictedAP b₀ d n, ε ^ p.parts.card

theorem unrestrictedAPSigned_def (b₀ d : ℕ) (ε : ℤ) (n : ℕ) :
    unrestrictedAPSigned b₀ d ε n = ∑ p ∈ unrestrictedAP b₀ d n, ε ^ p.parts.card := by
  unfold unrestrictedAPSigned; rfl

/-- Overpartitions `(p, S)` of `n` whose overlined parts all lie in `{a₀ + d * j | j : ℕ}` and
whose non-overlined parts all lie in `{b₀ + d * j | j : ℕ}`. -/
def overpartitionAP (a₀ b₀ d n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter fun x ↦
    (∀ a ∈ x.2, a₀ ≤ a ∧ (a - a₀) % d = 0) ∧
      ∀ b ∈ nonOverlinedParts x, b₀ ≤ b ∧ (b - b₀) % d = 0

theorem overpartitionAP_def (a₀ b₀ d n : ℕ) :
    overpartitionAP a₀ b₀ d n =
      (Nat.Partition.overpartitions n).filter fun x ↦
        (∀ a ∈ x.2, a₀ ≤ a ∧ (a - a₀) % d = 0) ∧
          ∀ b ∈ nonOverlinedParts x, b₀ ≤ b ∧ (b - b₀) % d = 0 := by
  unfold overpartitionAP; rfl

@[simp, grind =]
theorem mem_overpartitionAP {a₀ b₀ d n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ overpartitionAP a₀ b₀ d n ↔
      Nat.Partition.IsOverpartition x.1 x.2 ∧
        (∀ a ∈ x.2, a₀ ≤ a ∧ (a - a₀) % d = 0) ∧
        ∀ b ∈ nonOverlinedParts x, b₀ ≤ b ∧ (b - b₀) % d = 0 := by
  rw [overpartitionAP_def, Finset.mem_filter, Nat.Partition.mem_overpartitions]

/-- Signed count of overpartitions of `n` in `overpartitionAP a₀ b₀ d n`, weighted by
`ε ^ x.1.parts.card`. -/
def overpartitionAPSigned (a₀ b₀ d : ℕ) (ε : ℤ) (n : ℕ) : ℤ :=
  ∑ x ∈ overpartitionAP a₀ b₀ d n, ε ^ x.1.parts.card

theorem overpartitionAPSigned_def (a₀ b₀ d : ℕ) (ε : ℤ) (n : ℕ) :
    overpartitionAPSigned a₀ b₀ d ε n = ∑ x ∈ overpartitionAP a₀ b₀ d n, ε ^ x.1.parts.card := by
  unfold overpartitionAPSigned; rfl

/-! ### Private Analytic and Combinatorial Helpers -/

/-- General tail-approximation criterion for `HasSum`: if `fN N` agrees with `f` on `n < N`,
both are dominated by a summable nonnegative `g`, and `HasSum (fN N) (L N)` with `L N → Linf`,
then `HasSum f Linf`. -/
private theorem hasSum_of_approx {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {g : ℕ → ℝ} (hg : Summable g)
    {f : ℕ → 𝕜} (hf_bound : ∀ n, ‖f n‖ ≤ g n)
    {fN : ℕ → ℕ → 𝕜} (hfN_bound : ∀ N n, ‖fN N n‖ ≤ g n)
    (hfN_eq : ∀ N n, n < N → fN N n = f n)
    {L : ℕ → 𝕜} (hL : ∀ N, HasSum (fN N) (L N))
    {Linf : 𝕜} (hLinf : Filter.Tendsto L Filter.atTop (nhds Linf)) :
    HasSum f Linf := by
  have hf_norm : Summable fun n ↦ ‖f n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_bound hg
  have hf : Summable f := hf_norm.of_norm
  suffices h : ∑' n, f n = Linf by rw [← h]; exact hf.hasSum
  refine tendsto_nhds_unique ?_ hLinf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ N, ‖L N - ∑' n, f n‖ ≤ 2 * ∑' n, g (n + N) := by
    intro N
    have hsub_has : HasSum (fun n ↦ fN N n - f n) (L N - ∑' n, f n) := (hL N).sub hf.hasSum
    have hsub_le : ∀ n, ‖fN N n - f n‖ ≤ 2 * g n := fun n ↦ by
      calc ‖fN N n - f n‖ ≤ ‖fN N n‖ + ‖f n‖ := norm_sub_le _ _
        _ ≤ g n + g n := add_le_add (hfN_bound N n) (hf_bound n)
        _ = 2 * g n := (two_mul _).symm
    have hsub_norm : Summable fun n ↦ ‖fN N n - f n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hsub_le (hg.mul_left 2)
    have htail_le : ∑' n, ‖fN N (n + N) - f (n + N)‖ ≤ ∑' n, 2 * g (n + N) := by
      refine Summable.tsum_le_tsum (fun n ↦ hsub_le (n + N)) ?_ ?_
      · exact hsub_norm.comp_injective (add_left_injective N)
      · exact (hg.mul_left 2).comp_injective (add_left_injective N)
    have hzero : ∑ n ∈ Finset.range N, ‖fN N n - f n‖ = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [hfN_eq N n (Finset.mem_range.mp hn), sub_self, norm_zero]
    calc ‖L N - ∑' n, f n‖
        = ‖∑' n, (fN N n - f n)‖ := by rw [hsub_has.tsum_eq]
      _ ≤ ∑' n, ‖fN N n - f n‖ := norm_tsum_le_tsum_norm hsub_norm
      _ = ∑ n ∈ Finset.range N, ‖fN N n - f n‖ + ∑' n, ‖fN N (n + N) - f (n + N)‖ :=
          (hsub_norm.sum_add_tsum_nat_add N).symm
      _ = ∑' n, ‖fN N (n + N) - f (n + N)‖ := by rw [hzero, zero_add]
      _ ≤ ∑' n, 2 * g (n + N) := htail_le
      _ = 2 * ∑' n, g (n + N) := tsum_mul_left
  have htend : Filter.Tendsto (fun N ↦ 2 * ∑' n, g (n + N)) Filter.atTop (nhds 0) := by
    have heq : (fun N ↦ 2 * ∑' n, g (n + N)) =
        fun N ↦ 2 * ((∑' n, g n) - ∑ n ∈ Finset.range N, g n) := by
      ext N
      have h := hg.sum_add_tsum_nat_add N
      linarith
    rw [heq]
    have h1 := hg.hasSum.tendsto_sum_nat
    have h2 : Filter.Tendsto (fun N ↦ 2 * ((∑' n, g n) - ∑ n ∈ Finset.range N, g n))
        Filter.atTop (nhds (2 * ((∑' n, g n) - ∑' n, g n))) :=
      (tendsto_const_nhds.sub h1).const_mul 2
    simpa only [sub_self, mul_zero] using h2
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend

private theorem norm_sum_pow_le_card {𝕜 : Type*} [NormedField 𝕜] {α : Type*}
    (s : Finset α) (w : α → ℕ) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1) :
    ‖((∑ x ∈ s, ε ^ w x : ℤ) : 𝕜)‖ ≤ (s.card : ℝ) := by
  push_cast
  calc ‖∑ x ∈ s, (ε : 𝕜) ^ w x‖
      ≤ ∑ x ∈ s, ‖(ε : 𝕜) ^ w x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hε
    _ = (s.card : ℝ) := by simp

private theorem norm_pow_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

/-! ### Bounded Distinct AP Partitions and Generating Function -/

private def distinctAPBound (a₀ d N n : ℕ) : Finset (Nat.Partition n) :=
  (distinctAP a₀ d n).filter fun p ↦ ∀ a ∈ p.parts, a < a₀ + d * N

private def distinctAPBoundSigned (a₀ d N : ℕ) (ε : ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ distinctAPBound a₀ d N n, ε ^ p.parts.card

private theorem distinctAPBound_eq_of_lt {a₀ d N n : ℕ} (ha₀ : 1 ≤ a₀) (hd : 1 ≤ d)
    (hn : n < N) : distinctAPBound a₀ d N n = distinctAP a₀ d n := by
  ext p
  simp only [distinctAPBound, Finset.mem_filter, and_iff_left_iff_imp]
  intro hp a ha
  have hle : a ≤ n := by
    have := Multiset.le_sum_of_mem ha
    rwa [p.parts_sum] at this
  have hN : N ≤ d * N := Nat.le_mul_of_pos_left N hd
  omega

private theorem partition_zero_parts (p : Nat.Partition 0) : p.parts = 0 := by
  by_contra hne
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hpos := p.parts_pos ha
  have hle : a ≤ 0 := p.parts_sum ▸ Multiset.le_sum_of_mem ha
  omega

private theorem ap_lt_of_lt_succ_of_ne {a₀ d N a : ℕ} (hd : 1 ≤ d)
    (hge : a₀ ≤ a) (hmod : (a - a₀) % d = 0) (hlt : a < a₀ + d * (N + 1))
    (hne : a ≠ a₀ + d * N) : a < a₀ + d * N := by
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hlt' : a₀ + d * j < a₀ + d * (N + 1) := by omega
  have hj_lt : j < N + 1 := by nlinarith
  have hj_ne : j ≠ N := by rintro rfl; exact hne (by omega)
  have hdj : d * j < d * N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

private theorem distinctAPBound_zero (a₀ d n : ℕ) :
    distinctAPBound a₀ d 0 n = if n = 0 then Finset.univ else ∅ := by
  split_ifs with hn
  · subst hn
    ext p
    simp only [distinctAPBound, Finset.mem_filter, mem_distinctAP, mem_distincts_iff,
      Finset.mem_univ, iff_true]
    rw [partition_zero_parts p]
    simp
  · ext p
    simp only [distinctAPBound, Finset.mem_filter, mem_distinctAP, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, hAP⟩, hlt⟩
    have hne : p.parts ≠ 0 := fun h0 ↦ hn (by rw [← p.parts_sum, h0, Multiset.sum_zero])
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 := (hAP a ha).1
    have h2 := hlt a ha
    omega

private theorem distinctAPBoundSigned_zero (a₀ d : ℕ) (ε : ℤ) (n : ℕ) :
    distinctAPBoundSigned a₀ d 0 ε n = if n = 0 then 1 else 0 := by
  unfold distinctAPBoundSigned
  rw [distinctAPBound_zero]
  split_ifs with hn
  · subst hn
    have hcard : (Finset.univ : Finset (Nat.Partition 0)).card = 1 := Fintype.card_unique
    obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp hcard
    rw [hp0, Finset.sum_singleton, partition_zero_parts p0, Multiset.card_zero, pow_zero]
  · simp

private theorem distinctAPBoundSigned_succ {a₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hd : 1 ≤ d)
    (N : ℕ) (ε : ℤ) (n : ℕ) :
    distinctAPBoundSigned a₀ d (N + 1) ε n =
      distinctAPBoundSigned a₀ d N ε n +
        if a₀ + d * N ≤ n then ε * distinctAPBoundSigned a₀ d N ε (n - (a₀ + d * N)) else 0 := by
  set c := a₀ + d * N
  have hc_pos : 0 < c := by omega
  unfold distinctAPBoundSigned
  rw [← Finset.sum_filter_add_sum_filter_not (distinctAPBound a₀ d (N + 1) n)
    (fun p ↦ c ∉ p.parts)]
  congr 1
  · congr 1
    ext p
    simp only [distinctAPBound, Finset.mem_filter, mem_distinctAP]
    constructor
    · rintro ⟨⟨⟨hdist, hAP⟩, hlt⟩, hnc⟩
      refine ⟨⟨hdist, hAP⟩, fun a ha ↦ ?_⟩
      exact ap_lt_of_lt_succ_of_ne hd (hAP a ha).1 (hAP a ha).2 (hlt a ha)
        (fun h ↦ by change a = c at h; exact hnc (h ▸ ha))
    · rintro ⟨⟨hdist, hAP⟩, hlt⟩
      refine ⟨⟨⟨hdist, hAP⟩, fun a ha ↦ ?_⟩, fun hc ↦ lt_irrefl c (hlt c hc)⟩
      have := hlt a ha
      nlinarith
  · split_ifs with hcn
    · rw [Finset.mul_sum]
      refine Finset.sum_nbij'
        (fun p ↦ if hc : c ∈ p.parts then
            ⟨p.parts.erase c,
              fun ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha),
              by
                have hsum := congrArg Multiset.sum (Multiset.cons_erase hc)
                rw [Multiset.sum_cons, p.parts_sum] at hsum
                omega⟩
          else default)
        (fun p' ↦ ⟨c ::ₘ p'.parts,
          fun {a} ha ↦ by
            rcases Multiset.mem_cons.mp ha with rfl | ha'
            · exact hc_pos
            · exact p'.parts_pos ha',
          by rw [Multiset.sum_cons, p'.parts_sum]; omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, not_not, distinctAPBound, mem_distinctAP,
          mem_distincts_iff] at hp ⊢
        obtain ⟨⟨⟨hnodup, hAP⟩, hlt⟩, hc⟩ := hp
        simp only [hc, ↓reduceDIte]
        refine ⟨⟨hnodup.erase c, fun a ha ↦ hAP a (Multiset.mem_of_mem_erase ha)⟩, fun a ha ↦ ?_⟩
        have hne : a ≠ c := fun h ↦ (Multiset.Nodup.notMem_erase hnodup) (h ▸ ha)
        have h1 := hAP a (Multiset.mem_of_mem_erase ha)
        exact ap_lt_of_lt_succ_of_ne hd h1.1 h1.2 (hlt a (Multiset.mem_of_mem_erase ha)) hne
      · intro p' hp'
        simp only [distinctAPBound, Finset.mem_filter, mem_distinctAP,
          mem_distincts_iff, not_not] at hp' ⊢
        obtain ⟨⟨hnodup, hAP⟩, hlt⟩ := hp'
        refine ⟨⟨⟨Multiset.nodup_cons.mpr ⟨fun hc ↦ lt_irrefl c (hlt c hc), hnodup⟩,
          fun a ha ↦ ?_⟩, fun a ha ↦ ?_⟩, Multiset.mem_cons_self c _⟩
        · rcases Multiset.mem_cons.mp ha with rfl | ha'
          · refine ⟨by omega, ?_⟩
            have : c - a₀ = d * N := by omega
            rw [this, Nat.mul_mod_right]
          · exact hAP a ha'
        · rcases Multiset.mem_cons.mp ha with rfl | ha'
          · dsimp only [c]; nlinarith
          · have := hlt a ha'; nlinarith
      · intro p hp
        simp only [Finset.mem_filter, not_not] at hp
        simp only [hp.2, ↓reduceDIte]
        ext1
        exact Multiset.cons_erase hp.2
      · intro p' _
        have hc_mem : c ∈ c ::ₘ p'.parts := Multiset.mem_cons_self c _
        simp only [hc_mem, ↓reduceDIte]
        ext1
        exact Multiset.erase_cons_head c p'.parts
      · intro p hp
        simp only [Finset.mem_filter, not_not] at hp
        simp only [hp.2, ↓reduceDIte]
        have hcard : p.parts.card = (p.parts.erase c).card + 1 := by
          have := Multiset.card_erase_add_one hp.2
          omega
        rw [hcard, pow_succ']
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_filter, not_not] at hp
      have hle : c ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem hp.2
      omega

private theorem hasSum_distinctAPBoundSigned {𝕜 : Type*} [NormedField 𝕜]
    {a₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hd : 1 ≤ d) (N : ℕ) {ε : ℤ} {q : 𝕜} :
    Summable (fun n ↦ ‖(distinctAPBoundSigned a₀ d N ε n : 𝕜) * q ^ n‖) ∧
      HasSum (fun n ↦ (distinctAPBoundSigned a₀ d N ε n : 𝕜) * q ^ n)
        (TauCeti.qPochhammer (-(ε : 𝕜) * q ^ a₀) (q ^ d) N) := by
  induction N with
  | zero =>
    have hfun : (fun n ↦ (distinctAPBoundSigned a₀ d 0 ε n : 𝕜) * q ^ n) =
        fun n ↦ if n = 0 then (1 : 𝕜) else 0 := by
      ext n
      rw [distinctAPBoundSigned_zero]
      split_ifs with hn <;> simp [hn]
    refine ⟨?_, ?_⟩
    · rw [show (fun n ↦ ‖(distinctAPBoundSigned a₀ d 0 ε n : 𝕜) * q ^ n‖) =
          fun n ↦ if n = 0 then (1 : ℝ) else 0 by
        ext n; rw [congrFun hfun n]; split_ifs <;> simp]
      exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn
        simp [hn]
    · rw [hfun, TauCeti.qPochhammer_zero]
      exact hasSum_ite_eq 0 (1 : 𝕜)
  | succ N ih =>
    obtain ⟨ih_norm, ih_has⟩ := ih
    set c := a₀ + d * N
    set f : ℕ → 𝕜 := fun n ↦ (distinctAPBoundSigned a₀ d N ε n : 𝕜) * q ^ n
    set g : ℕ → 𝕜 := fun n ↦
      if c ≤ n then ((ε : 𝕜) * q ^ c) * f (n - c) else 0
    have hstep : (fun n ↦ (distinctAPBoundSigned a₀ d (N + 1) ε n : 𝕜) * q ^ n) =
        fun n ↦ f n + g n := by
      ext n
      rw [distinctAPBoundSigned_succ ha₀ hd N ε n]
      change ((distinctAPBoundSigned a₀ d N ε n +
        if c ≤ n then ε * distinctAPBoundSigned a₀ d N ε (n - c) else 0 : ℤ) : 𝕜) * q ^ n =
        f n + g n
      split_ifs with hcn
      · simp only [Int.cast_add, Int.cast_mul, f, g, hcn, ↓reduceIte]
        have hpow : q ^ n = q ^ c * q ^ (n - c) := by
          rw [← pow_add, Nat.add_sub_of_le hcn]
        rw [hpow]
        ring
      · simp [f, g, hcn]
    have hg_norm : Summable fun n ↦ ‖g n‖ := by
      have hcomp : Summable fun m ↦ ‖g (m + c)‖ := by
        have : (fun m ↦ ‖g (m + c)‖) = fun m ↦ ‖(ε : 𝕜) * q ^ c‖ * ‖f m‖ := by
          ext m
          simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, norm_mul]
        rw [this]
        exact ih_norm.mul_left _
      exact (summable_nat_add_iff c).mp hcomp
    have hg_has : HasSum g (((ε : 𝕜) * q ^ c) *
        TauCeti.qPochhammer (-(ε : 𝕜) * q ^ a₀) (q ^ d) N) := by
      rw [← hasSum_nat_add_iff' c]
      have hzero : ∑ n ∈ Finset.range c, g n = 0 := Finset.sum_eq_zero fun n hn ↦ by
        simp only [g, ite_eq_right_iff]
        intro hle; have := Finset.mem_range.mp hn; omega
      rw [hzero, sub_zero]
      have heq : (fun m ↦ g (m + c)) = fun m ↦ ((ε : 𝕜) * q ^ c) * f m := by
        ext m; simp [g]
      rw [heq]
      exact ih_has.mul_left _
    refine ⟨?_, ?_⟩
    · simp_rw [congrFun hstep]
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_add_le (f n) (g n)) (ih_norm.add hg_norm)
    · rw [hstep, TauCeti.qPochhammer_succ]
      have hval : TauCeti.qPochhammer (-(ε : 𝕜) * q ^ a₀) (q ^ d) N +
          (ε : 𝕜) * q ^ c * TauCeti.qPochhammer (-(ε : 𝕜) * q ^ a₀) (q ^ d) N =
          TauCeti.qPochhammer (-(ε : 𝕜) * q ^ a₀) (q ^ d) N *
            (1 - -(ε : 𝕜) * q ^ a₀ * (q ^ d) ^ N) := by
        have hpow : q ^ c = q ^ a₀ * (q ^ d) ^ N := by
          simp only [c, pow_add, pow_mul]
        rw [hpow]; ring
      rw [← hval]
      exact ih_has.add hg_has

private theorem summable_distinctAP_card {a₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hd : 1 ≤ d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((distinctAP a₀ d n).card : ℝ) * r ^ n := by
  have hrd_lt : ‖r ^ d‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 d)]
    exact pow_lt_one₀ hr0 hr1 (by omega)
  have hmono : Monotone fun M ↦ TauCeti.qPochhammer (-(r ^ a₀)) (r ^ d) M := by
    refine monotone_nat_of_le_succ fun M ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hpos : 0 ≤ TauCeti.qPochhammer (-(r ^ a₀)) (r ^ d) M := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_nonneg fun k _ ↦ ?_
      have : 0 ≤ r ^ a₀ * (r ^ d) ^ k :=
        mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (pow_nonneg hr0 _) _)
      linarith
    have hge1 : 1 ≤ 1 - -(r ^ a₀) * (r ^ d) ^ M := by
      have : 0 ≤ r ^ a₀ * (r ^ d) ^ M :=
        mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (pow_nonneg hr0 _) _)
      linarith
    exact le_mul_of_one_le_right hpos hge1
  have htend := TauCeti.tendsto_qPochhammer hrd_lt (-(r ^ a₀))
  refine summable_of_sum_range_le
    (c := TauCeti.qPochhammerInf (-(r ^ a₀)) (r ^ d))
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) fun M ↦ ?_
  have hbound := (hasSum_distinctAPBoundSigned (𝕜 := ℝ) ha₀ hd M (ε := 1) (q := r)).2
  have hcard_eq : ∀ n, ((distinctAPBoundSigned a₀ d M 1 n : ℤ) : ℝ) =
      ((distinctAPBound a₀ d M n).card : ℝ) := fun n ↦ by
    unfold distinctAPBoundSigned
    simp
  have hhas_card : HasSum (fun n ↦ ((distinctAPBound a₀ d M n).card : ℝ) * r ^ n)
      (TauCeti.qPochhammer (-(r ^ a₀)) (r ^ d) M) := by
    simpa only [hcard_eq, Int.cast_one, neg_mul, one_mul] using hbound
  calc ∑ n ∈ Finset.range M, ((distinctAP a₀ d n).card : ℝ) * r ^ n
      = ∑ n ∈ Finset.range M, ((distinctAPBound a₀ d M n).card : ℝ) * r ^ n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [distinctAPBound_eq_of_lt ha₀ hd (Finset.mem_range.mp hn)]
    _ ≤ ∑' n, ((distinctAPBound a₀ d M n).card : ℝ) * r ^ n :=
        hhas_card.summable.sum_le_tsum (Finset.range M) fun n _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)
    _ = TauCeti.qPochhammer (-(r ^ a₀)) (r ^ d) M := hhas_card.tsum_eq
    _ ≤ TauCeti.qPochhammerInf (-(r ^ a₀)) (r ^ d) := hmono.ge_of_tendsto htend M

/-- Absolute summability of the signed distinct arithmetic-progression partition generating
series. -/
theorem summable_norm_distinctAPSigned {𝕜 : Type*} [NormedField 𝕜]
    {a₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hd : 1 ≤ d) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(distinctAPSigned a₀ d ε n : 𝕜) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_distinctAP_card ha₀ hd (norm_nonneg q) hq)
  rw [norm_mul, norm_pow, distinctAPSigned_def]
  exact mul_le_mul_of_nonneg_right (norm_sum_pow_le_card _ _ hε) (pow_nonneg (norm_nonneg q) n)

/-- Generating function (`HasSum` form) for signed distinct partitions into parts in
`{a₀ + d * j | j : ℕ}`. -/
theorem hasSum_distinctAPSigned {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hd : 1 ≤ d) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (distinctAPSigned a₀ d ε n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-(ε : 𝕜) * q ^ a₀) (q ^ d)) := by
  have hqd : ‖q ^ d‖ < 1 := norm_pow_lt_one hq hd
  refine hasSum_of_approx
    (g := fun n ↦ ((distinctAP a₀ d n).card : ℝ) * ‖q‖ ^ n)
    (summable_distinctAP_card ha₀ hd (norm_nonneg q) hq)
    (fun n ↦ by
      rw [norm_mul, norm_pow, distinctAPSigned_def]
      exact mul_le_mul_of_nonneg_right (norm_sum_pow_le_card _ _ hε) (pow_nonneg (norm_nonneg q) n))
    (fN := fun N n ↦ (distinctAPBoundSigned a₀ d N ε n : 𝕜) * q ^ n)
    (fun N n ↦ by
      rw [norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
      calc ‖(distinctAPBoundSigned a₀ d N ε n : 𝕜)‖
          ≤ ((distinctAPBound a₀ d N n).card : ℝ) := norm_sum_pow_le_card _ _ hε
        _ ≤ ((distinctAP a₀ d n).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
    (fun N n hn ↦ by
      simp only [distinctAPBoundSigned, distinctAPSigned_def, distinctAPBound_eq_of_lt ha₀ hd hn])
    (fun N ↦ (hasSum_distinctAPBoundSigned ha₀ hd N).2)
    (TauCeti.tendsto_qPochhammer hqd (-(ε : 𝕜) * q ^ a₀))

/-- Generating function (`tsum` form) for signed distinct partitions into parts in
`{a₀ + d * j | j : ℕ}`. -/
theorem tsum_distinctAPSigned {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hd : 1 ≤ d) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (distinctAPSigned a₀ d ε n : 𝕜) * q ^ n =
      TauCeti.qPochhammerInf (-(ε : 𝕜) * q ^ a₀) (q ^ d) :=
  (hasSum_distinctAPSigned ha₀ hd hε hq).tsum_eq

/-! ### Bounded Unrestricted AP Partitions and Generating Function -/

private def unrestrictedAPBound (b₀ d N n : ℕ) : Finset (Nat.Partition n) :=
  (unrestrictedAP b₀ d n).filter fun p ↦ ∀ a ∈ p.parts, a < b₀ + d * N

private def unrestrictedAPBoundSigned (b₀ d N : ℕ) (ε : ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ unrestrictedAPBound b₀ d N n, ε ^ p.parts.card

private theorem unrestrictedAPBound_eq_of_lt {b₀ d N n : ℕ} (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d)
    (hn : n < N) : unrestrictedAPBound b₀ d N n = unrestrictedAP b₀ d n := by
  ext p
  simp only [unrestrictedAPBound, Finset.mem_filter, and_iff_left_iff_imp]
  intro _ a ha
  have hle : a ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem ha
  have hN : N ≤ d * N := Nat.le_mul_of_pos_left N hd
  omega

private theorem unrestrictedAPBound_zero (b₀ d n : ℕ) :
    unrestrictedAPBound b₀ d 0 n = if n = 0 then Finset.univ else ∅ := by
  split_ifs with hn
  · subst hn
    ext p
    simp only [unrestrictedAPBound, Finset.mem_filter, mem_unrestrictedAP, Finset.mem_univ,
      iff_true]
    rw [partition_zero_parts p]
    simp
  · ext p
    simp only [unrestrictedAPBound, Finset.mem_filter, mem_unrestrictedAP, Finset.notMem_empty,
      iff_false]
    rintro ⟨hAP, hlt⟩
    have hne : p.parts ≠ 0 := fun h0 ↦ hn (by rw [← p.parts_sum, h0, Multiset.sum_zero])
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 := (hAP a ha).1
    have h2 := hlt a ha
    omega

private theorem unrestrictedAPBoundSigned_zero (b₀ d : ℕ) (ε : ℤ) (n : ℕ) :
    unrestrictedAPBoundSigned b₀ d 0 ε n = if n = 0 then 1 else 0 := by
  unfold unrestrictedAPBoundSigned
  rw [unrestrictedAPBound_zero]
  split_ifs with hn
  · subst hn
    have hcard : (Finset.univ : Finset (Nat.Partition 0)).card = 1 := Fintype.card_unique
    obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp hcard
    rw [hp0, Finset.sum_singleton, partition_zero_parts p0, Multiset.card_zero, pow_zero]
  · simp

private theorem multiset_filter_eq_replicate {s : Multiset ℕ} (c : ℕ) :
    s.filter (· = c) = Multiset.replicate (s.count c) c := by
  ext a
  rw [Multiset.count_filter, Multiset.count_replicate]
  split_ifs with h1 h2 h2
  · rw [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

private theorem unrestrictedAPBoundSigned_succ {b₀ d : ℕ} (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d)
    (N : ℕ) (ε : ℤ) (n : ℕ) :
    unrestrictedAPBoundSigned b₀ d (N + 1) ε n =
      ∑ ab ∈ Finset.antidiagonal n,
        unrestrictedAPBoundSigned b₀ d N ε ab.1 *
          (if b₀ + d * N ∣ ab.2 then ε ^ (ab.2 / (b₀ + d * N)) else 0) := by
  set c := b₀ + d * N
  have hc_pos : 0 < c := by omega
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ unrestrictedAPBoundSigned b₀ d N ε i * (if c ∣ j then ε ^ (j / c) else 0))]
  have hrhs :
      ∑ k ∈ Finset.range (n + 1),
        unrestrictedAPBoundSigned b₀ d N ε k * (if c ∣ n - k then ε ^ ((n - k) / c) else 0) =
      ∑ x ∈ ((Finset.range (n + 1)).filter (fun k ↦ c ∣ n - k)).sigma
        (fun k ↦ unrestrictedAPBound b₀ d N k),
        ε ^ (x.2.parts.card + (n - x.1) / c) := by
    rw [Finset.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hdiv
    · unfold unrestrictedAPBoundSigned
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p' _ ↦ (pow_add ε _ _).symm
    · simp
  rw [hrhs]
  unfold unrestrictedAPBoundSigned
  refine Finset.sum_nbij'
    (fun p ↦ ⟨(p.parts.filter (· ≠ c)).sum,
      ⟨p.parts.filter (· ≠ c),
        fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha), rfl⟩⟩)
    (fun x ↦ if hx : x.1 ≤ n ∧ c ∣ n - x.1 then
        ⟨x.2.parts + Multiset.replicate ((n - x.1) / c) c,
          fun {a} ha ↦ by
            rcases Multiset.mem_add.mp ha with ha' | ha'
            · exact x.2.parts_pos ha'
            · rw [(Multiset.mem_replicate.mp ha').2]; exact hc_pos,
          by
            rw [Multiset.sum_add, x.2.parts_sum, Multiset.sum_replicate, smul_eq_mul,
              Nat.div_mul_cancel hx.2]
            omega⟩
      else default)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [unrestrictedAPBound, Finset.mem_filter, mem_unrestrictedAP, Finset.mem_sigma,
      Finset.mem_range] at hp ⊢
    obtain ⟨hAP, hlt⟩ := hp
    have hsplit : p.parts = p.parts.filter (· ≠ c) + p.parts.filter (· = c) := by
      simpa only [not_not] using (Multiset.filter_add_not (· ≠ c) p.parts).symm
    have hsum_eq : (p.parts.filter (· ≠ c)).sum + p.parts.count c * c = n := by
      have h1 := congrArg Multiset.sum hsplit
      rw [p.parts_sum, Multiset.sum_add, multiset_filter_eq_replicate, Multiset.sum_replicate,
        smul_eq_mul] at h1
      exact h1.symm
    refine ⟨⟨by omega, ⟨p.parts.count c, by rw [mul_comm]; omega⟩⟩,
      fun a ha ↦ hAP a (Multiset.mem_of_mem_filter ha), fun a ha ↦ ?_⟩
    have ha_mem := Multiset.mem_of_mem_filter ha
    have ha_ne : a ≠ c := (Multiset.mem_filter.mp ha).2
    have h1 := hAP a ha_mem
    exact ap_lt_of_lt_succ_of_ne hd h1.1 h1.2 (hlt a ha_mem) ha_ne
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, unrestrictedAPBound,
      mem_unrestrictedAP] at hx ⊢
    obtain ⟨⟨hxle, hdiv⟩, hAP, hlt⟩ := hx
    have hx' : x.1 ≤ n ∧ c ∣ n - x.1 := ⟨by omega, hdiv⟩
    rw [dite_eq_left_of_eq_true (eq_true hx')]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rcases Multiset.mem_add.mp ha with ha' | ha'
      · exact hAP a ha'
      · rw [(Multiset.mem_replicate.mp ha').2]
        refine ⟨by omega, ?_⟩
        have : c - b₀ = d * N := by omega
        rw [this, Nat.mul_mod_right]
    · rcases Multiset.mem_add.mp ha with ha' | ha'
      · have := hlt a ha'; nlinarith
      · rw [(Multiset.mem_replicate.mp ha').2]; dsimp only [c]; nlinarith
  · intro p _
    have hsplit : p.parts = p.parts.filter (· ≠ c) + p.parts.filter (· = c) := by
      simpa only [not_not] using (Multiset.filter_add_not (· ≠ c) p.parts).symm
    have hsum_eq : (p.parts.filter (· ≠ c)).sum + p.parts.count c * c = n := by
      have h1 := congrArg Multiset.sum hsplit
      rw [p.parts_sum, Multiset.sum_add, multiset_filter_eq_replicate, Multiset.sum_replicate,
        smul_eq_mul] at h1
      exact h1.symm
    have hx' : (p.parts.filter (· ≠ c)).sum ≤ n ∧ c ∣ n - (p.parts.filter (· ≠ c)).sum :=
      ⟨by omega, ⟨p.parts.count c, by rw [mul_comm]; omega⟩⟩
    have hdiv : (n - (p.parts.filter (· ≠ c)).sum) / c = p.parts.count c := by
      have : n - (p.parts.filter (· ≠ c)).sum = p.parts.count c * c := by omega
      rw [this, Nat.mul_div_cancel _ hc_pos]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hx')]
    ext1
    dsimp only
    rw [hdiv, ← multiset_filter_eq_replicate]
    exact hsplit.symm
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, unrestrictedAPBound,
      mem_unrestrictedAP] at hx
    obtain ⟨⟨hxle, hdiv⟩, _, hlt⟩ := hx
    have hx' : x.1 ≤ n ∧ c ∣ n - x.1 := ⟨by omega, hdiv⟩
    rw [dite_eq_left_of_eq_true (eq_true hx')]
    have hfilt : (x.2.parts + Multiset.replicate ((n - x.1) / c) c).filter (· ≠ c) = x.2.parts := by
      rw [Multiset.filter_add, Multiset.filter_eq_self.mpr (fun a ha ↦ (hlt a ha).ne),
        Multiset.filter_eq_nil.mpr (fun a ha ↦ by simp [(Multiset.mem_replicate.mp ha).2]),
        add_zero]
    have hsum : ((x.2.parts + Multiset.replicate ((n - x.1) / c) c).filter (· ≠ c)).sum = x.1 := by
      rw [hfilt, x.2.parts_sum]
    cases x with
    | mk k p' =>
      dsimp only at hfilt hsum ⊢
      have hheq : ∀ {m₁ m₂ : ℕ} (q₁ : Nat.Partition m₁) (q₂ : Nat.Partition m₂),
          q₁.parts = q₂.parts → HEq q₁ q₂ := by
        intro m₁ m₂ q₁ q₂ hq
        have hm : m₁ = m₂ := by rw [← q₁.parts_sum, ← q₂.parts_sum, hq]
        subst hm
        exact heq_of_eq (Nat.Partition.ext hq)
      exact Sigma.ext hsum (hheq _ _ hfilt)
  · intro p _
    have hsplit : p.parts = p.parts.filter (· ≠ c) + p.parts.filter (· = c) := by
      simpa only [not_not] using (Multiset.filter_add_not (· ≠ c) p.parts).symm
    have hsum_eq : (p.parts.filter (· ≠ c)).sum + p.parts.count c * c = n := by
      have h1 := congrArg Multiset.sum hsplit
      rw [p.parts_sum, Multiset.sum_add, multiset_filter_eq_replicate, Multiset.sum_replicate,
        smul_eq_mul] at h1
      exact h1.symm
    have hdiv : (n - (p.parts.filter (· ≠ c)).sum) / c = p.parts.count c := by
      have : n - (p.parts.filter (· ≠ c)).sum = p.parts.count c * c := by omega
      rw [this, Nat.mul_div_cancel _ hc_pos]
    have hcard : p.parts.card = (p.parts.filter (· ≠ c)).card + p.parts.count c := by
      have h1 := congrArg Multiset.card hsplit
      rw [Multiset.card_add, multiset_filter_eq_replicate, Multiset.card_replicate] at h1
      exact h1
    dsimp only
    rw [hdiv, hcard]

private theorem hasSum_geometric_step {𝕜 : Type*} [NormedField 𝕜]
    {c : ℕ} (hc : 1 ≤ c) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ ‖(if c ∣ k then (ε : 𝕜) ^ (k / c) else 0) * q ^ k‖) ∧
      HasSum (fun k : ℕ ↦ (if c ∣ k then (ε : 𝕜) ^ (k / c) else 0) * q ^ k)
        (1 - (ε : 𝕜) * q ^ c)⁻¹ := by
  have hc_pos : 0 < c := by omega
  have hnorm : ‖(ε : 𝕜) * q ^ c‖ < 1 := by
    rw [norm_mul]
    calc ‖(ε : 𝕜)‖ * ‖q ^ c‖ ≤ 1 * ‖q ^ c‖ :=
          mul_le_mul_of_nonneg_right hε (norm_nonneg _)
      _ = ‖q ^ c‖ := one_mul _
      _ < 1 := norm_pow_lt_one hq hc
  set g : ℕ → 𝕜 := fun k ↦ (if c ∣ k then (ε : 𝕜) ^ (k / c) else 0) * q ^ k
  have hinj : Function.Injective (fun m : ℕ ↦ m * c) :=
    fun m₁ m₂ h ↦ Nat.eq_of_mul_eq_mul_right hc_pos h
  have hcomp : ∀ m : ℕ, g (m * c) = ((ε : 𝕜) * q ^ c) ^ m := fun m ↦ by
    simp only [g, dvd_mul_left, ↓reduceIte, Nat.mul_div_cancel _ hc_pos, mul_pow, pow_mul']
  have hsupp : ∀ k : ℕ, k ∉ Set.range (fun m : ℕ ↦ m * c) → g k = 0 := fun k hk ↦ by
    simp only [g, ite_mul, zero_mul, ite_eq_right_iff]
    intro hdiv
    obtain ⟨m, rfl⟩ := hdiv
    exact absurd ⟨m, mul_comm m c⟩ hk
  have hhas : HasSum g (1 - (ε : 𝕜) * q ^ c)⁻¹ := by
    rw [← Function.Injective.hasSum_iff hinj hsupp]
    simpa only [Function.comp_def, hcomp] using hasSum_geometric_of_norm_lt_one hnorm
  have hnorm_summ : Summable fun k ↦ ‖g k‖ := by
    rw [← Function.Injective.summable_iff hinj (fun k hk ↦ by rw [hsupp k hk, norm_zero])]
    change Summable fun m ↦ ‖g (m * c)‖
    have : (fun m ↦ ‖g (m * c)‖) = fun m ↦ ‖(ε : 𝕜) * q ^ c‖ ^ m := by
      ext m; rw [hcomp m, norm_pow]
    rw [this]
    exact summable_geometric_of_norm_lt_one
      (by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
  exact ⟨hnorm_summ, hhas⟩

private theorem hasSum_unrestrictedAPBoundSigned {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {b₀ d : ℕ} (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d) (N : ℕ) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n ↦ ‖(unrestrictedAPBoundSigned b₀ d N ε n : 𝕜) * q ^ n‖) ∧
      HasSum (fun n ↦ (unrestrictedAPBoundSigned b₀ d N ε n : 𝕜) * q ^ n)
        (TauCeti.qPochhammer ((ε : 𝕜) * q ^ b₀) (q ^ d) N)⁻¹ := by
  induction N with
  | zero =>
    have hfun : (fun n ↦ (unrestrictedAPBoundSigned b₀ d 0 ε n : 𝕜) * q ^ n) =
        fun n ↦ if n = 0 then (1 : 𝕜) else 0 := by
      ext n
      rw [unrestrictedAPBoundSigned_zero]
      split_ifs with hn <;> simp [hn]
    refine ⟨?_, ?_⟩
    · rw [show (fun n ↦ ‖(unrestrictedAPBoundSigned b₀ d 0 ε n : 𝕜) * q ^ n‖) =
          fun n ↦ if n = 0 then (1 : ℝ) else 0 by
        ext n; rw [congrFun hfun n]; split_ifs <;> simp]
      exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn
        simp [hn]
    · rw [hfun, TauCeti.qPochhammer_zero, inv_one]
      exact hasSum_ite_eq 0 (1 : 𝕜)
  | succ N ih =>
    obtain ⟨ih_norm, ih_has⟩ := ih
    set c := b₀ + d * N
    have hc : 1 ≤ c := by omega
    obtain ⟨hg_norm, hg_has⟩ := hasSum_geometric_step hc hε hq
    set f : ℕ → 𝕜 := fun n ↦ (unrestrictedAPBoundSigned b₀ d N ε n : 𝕜) * q ^ n
    set g : ℕ → 𝕜 := fun k ↦ (if c ∣ k then (ε : 𝕜) ^ (k / c) else 0) * q ^ k
    have hconv : (fun n ↦ (unrestrictedAPBoundSigned b₀ d (N + 1) ε n : 𝕜) * q ^ n) =
        fun n ↦ ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2 := by
      ext n
      rw [unrestrictedAPBoundSigned_succ hb₀ hd N ε n]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hpow : q ^ n = q ^ ab.1 * q ^ ab.2 := by
        rw [← pow_add, Finset.mem_antidiagonal.mp hab]
      rw [hpow]
      simp only [f, g]
      split_ifs <;> ring
    have hnorm_conv : Summable fun n ↦ ‖∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2‖ :=
      summable_norm_sum_mul_antidiagonal_of_summable_norm ih_norm hg_norm
    refine ⟨by simp_rw [congrFun hconv]; exact hnorm_conv, ?_⟩
    rw [hconv]
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih_norm hg_norm
    rw [ih_has.tsum_eq, hg_has.tsum_eq] at htsum
    have hprod : (TauCeti.qPochhammer ((ε : 𝕜) * q ^ b₀) (q ^ d) N)⁻¹ *
        (1 - (ε : 𝕜) * q ^ c)⁻¹ =
        (TauCeti.qPochhammer ((ε : 𝕜) * q ^ b₀) (q ^ d) (N + 1))⁻¹ := by
      rw [TauCeti.qPochhammer_succ, mul_inv]
      congr 2
      have hpow : q ^ c = q ^ b₀ * (q ^ d) ^ N := by simp only [c, pow_add, pow_mul]
      rw [hpow]; ring
    rw [← hprod, htsum]
    exact hnorm_conv.of_norm.hasSum

private theorem summable_unrestrictedAP_card {b₀ d : ℕ} (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((unrestrictedAP b₀ d n).card : ℝ) * r ^ n := by
  have hrb_lt : ‖r ^ b₀‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 b₀)]
    exact pow_lt_one₀ hr0 hr1 (by omega)
  have hrd_lt : ‖r ^ d‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 d)]
    exact pow_lt_one₀ hr0 hr1 (by omega)
  have hpos_M : ∀ M, 0 < TauCeti.qPochhammer (r ^ b₀) (r ^ d) M := fun M ↦
    TauCeti.qPochhammer_pos (pow_lt_one₀ hr0 hr1 (by omega)) (pow_nonneg hr0 d)
      (pow_le_one₀ hr0 hr1.le) M
  have hanti : Antitone fun M ↦ TauCeti.qPochhammer (r ^ b₀) (r ^ d) M := by
    refine antitone_nat_of_succ_le fun M ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hle1 : 1 - r ^ b₀ * (r ^ d) ^ M ≤ 1 := by
      have : 0 ≤ r ^ b₀ * (r ^ d) ^ M :=
        mul_nonneg (pow_nonneg hr0 _) (pow_nonneg (pow_nonneg hr0 _) _)
      linarith
    exact mul_le_of_le_one_right (hpos_M M).le hle1
  have htend := TauCeti.tendsto_qPochhammer hrd_lt (r ^ b₀)
  have hinf_ne : TauCeti.qPochhammerInf (r ^ b₀) (r ^ d) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hrd_lt hrb_lt
  have hinf_nonneg : 0 ≤ TauCeti.qPochhammerInf (r ^ b₀) (r ^ d) :=
    ge_of_tendsto' htend fun M ↦ (hpos_M M).le
  have hinf_pos : 0 < TauCeti.qPochhammerInf (r ^ b₀) (r ^ d) :=
    lt_of_le_of_ne hinf_nonneg hinf_ne.symm
  refine summable_of_sum_range_le
    (c := (TauCeti.qPochhammerInf (r ^ b₀) (r ^ d))⁻¹)
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) fun M ↦ ?_
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hbound := (hasSum_unrestrictedAPBoundSigned (𝕜 := ℝ) hb₀ hd M
    (ε := 1) (by simp) hr_norm).2
  have hcard_eq : ∀ n, ((unrestrictedAPBoundSigned b₀ d M 1 n : ℤ) : ℝ) =
      ((unrestrictedAPBound b₀ d M n).card : ℝ) := fun n ↦ by
    unfold unrestrictedAPBoundSigned; simp
  have hhas_card : HasSum (fun n ↦ ((unrestrictedAPBound b₀ d M n).card : ℝ) * r ^ n)
      (TauCeti.qPochhammer (r ^ b₀) (r ^ d) M)⁻¹ := by
    simpa only [hcard_eq, Int.cast_one, one_mul] using hbound
  have hinf_le : TauCeti.qPochhammerInf (r ^ b₀) (r ^ d) ≤
      TauCeti.qPochhammer (r ^ b₀) (r ^ d) M := hanti.le_of_tendsto htend M
  calc ∑ n ∈ Finset.range M, ((unrestrictedAP b₀ d n).card : ℝ) * r ^ n
      = ∑ n ∈ Finset.range M, ((unrestrictedAPBound b₀ d M n).card : ℝ) * r ^ n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [unrestrictedAPBound_eq_of_lt hb₀ hd (Finset.mem_range.mp hn)]
    _ ≤ ∑' n, ((unrestrictedAPBound b₀ d M n).card : ℝ) * r ^ n :=
        hhas_card.summable.sum_le_tsum (Finset.range M) fun n _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)
    _ = (TauCeti.qPochhammer (r ^ b₀) (r ^ d) M)⁻¹ := hhas_card.tsum_eq
    _ ≤ (TauCeti.qPochhammerInf (r ^ b₀) (r ^ d))⁻¹ :=
        inv_anti₀ hinf_pos hinf_le

/-- Absolute summability of the signed unrestricted arithmetic-progression partition generating
series. -/
theorem summable_norm_unrestrictedAPSigned {𝕜 : Type*} [NormedField 𝕜]
    {b₀ d : ℕ} (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(unrestrictedAPSigned b₀ d ε n : 𝕜) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_unrestrictedAP_card hb₀ hd (norm_nonneg q) hq)
  rw [norm_mul, norm_pow, unrestrictedAPSigned_def]
  exact mul_le_mul_of_nonneg_right (norm_sum_pow_le_card _ _ hε) (pow_nonneg (norm_nonneg q) n)

/-- Generating function (`HasSum` form) for signed unrestricted partitions into parts in
`{b₀ + d * j | j : ℕ}`. -/
theorem hasSum_unrestrictedAPSigned {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {b₀ d : ℕ} (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (unrestrictedAPSigned b₀ d ε n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q ^ b₀) (q ^ d))⁻¹ := by
  have hqd : ‖q ^ d‖ < 1 := norm_pow_lt_one hq hd
  have ha_lt : ‖(ε : 𝕜) * q ^ b₀‖ < 1 := by
    rw [norm_mul]
    calc ‖(ε : 𝕜)‖ * ‖q ^ b₀‖ ≤ 1 * ‖q ^ b₀‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)
      _ = ‖q ^ b₀‖ := one_mul _
      _ < 1 := norm_pow_lt_one hq hb₀
  have hne : TauCeti.qPochhammerInf ((ε : 𝕜) * q ^ b₀) (q ^ d) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqd ha_lt
  refine hasSum_of_approx
    (g := fun n ↦ ((unrestrictedAP b₀ d n).card : ℝ) * ‖q‖ ^ n)
    (summable_unrestrictedAP_card hb₀ hd (norm_nonneg q) hq)
    (fun n ↦ by
      rw [norm_mul, norm_pow, unrestrictedAPSigned_def]
      exact mul_le_mul_of_nonneg_right (norm_sum_pow_le_card _ _ hε) (pow_nonneg (norm_nonneg q) n))
    (fN := fun N n ↦ (unrestrictedAPBoundSigned b₀ d N ε n : 𝕜) * q ^ n)
    (fun N n ↦ by
      rw [norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
      calc ‖(unrestrictedAPBoundSigned b₀ d N ε n : 𝕜)‖
          ≤ ((unrestrictedAPBound b₀ d N n).card : ℝ) := norm_sum_pow_le_card _ _ hε
        _ ≤ ((unrestrictedAP b₀ d n).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
    (fun N n hn ↦ by
      simp only [unrestrictedAPBoundSigned, unrestrictedAPSigned_def,
        unrestrictedAPBound_eq_of_lt hb₀ hd hn])
    (fun N ↦ (hasSum_unrestrictedAPBoundSigned hb₀ hd N hε hq).2)
    ((TauCeti.tendsto_qPochhammer hqd ((ε : 𝕜) * q ^ b₀)).inv₀ hne)

/-- Generating function (`tsum` form) for signed unrestricted partitions into parts in
`{b₀ + d * j | j : ℕ}`. -/
theorem tsum_unrestrictedAPSigned {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {b₀ d : ℕ} (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (unrestrictedAPSigned b₀ d ε n : 𝕜) * q ^ n =
      (TauCeti.qPochhammerInf ((ε : 𝕜) * q ^ b₀) (q ^ d))⁻¹ :=
  (hasSum_unrestrictedAPSigned hb₀ hd hε hq).tsum_eq

/-! ### Overpartition AP Convolution Identity and Generating Function -/

/-- Exact Cauchy-product convolution decomposing `overpartitionAPSigned` into distinct overlined
parts and unrestricted non-overlined parts. -/
theorem overpartitionAPSigned_eq_antidiagonal (a₀ b₀ d : ℕ) (ε : ℤ) (n : ℕ) :
    overpartitionAPSigned a₀ b₀ d ε n =
      ∑ ab ∈ Finset.antidiagonal n,
        distinctAPSigned a₀ d ε ab.1 * unrestrictedAPSigned b₀ d ε ab.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ distinctAPSigned a₀ d ε i * unrestrictedAPSigned b₀ d ε j),
    ← Fin.sum_univ_eq_sum_range]
  have hrhs :
      ∑ k : Fin (n + 1), distinctAPSigned a₀ d ε k.1 * unrestrictedAPSigned b₀ d ε (n - k.1) =
      ∑ y ∈ (Finset.univ : Finset (Fin (n + 1))).sigma
        (fun k ↦ distinctAP a₀ d k.1 ×ˢ unrestrictedAP b₀ d (n - k.1)),
        ε ^ (y.2.1.parts.card + y.2.2.parts.card) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [distinctAPSigned_def, unrestrictedAPSigned_def, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun pq _ ↦ (pow_add ε _ _).symm
  rw [hrhs, overpartitionAPSigned_def]
  let e := Nat.Partition.overpartitionsEquiv n
  refine Finset.sum_bij'
    (fun x hx ↦
      let y := e ⟨x, Nat.Partition.mem_overpartitions.mpr (mem_overpartitionAP.mp hx).1⟩
      ⟨y.1, (y.2.1.1, y.2.2)⟩)
    (fun y hy ↦
      have hdist : y.2.1 ∈ Nat.Partition.distincts y.1.1 := by
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
          mem_distinctAP] at hy
        exact hy.1.1
      (e.symm ⟨y.1, (⟨y.2.1, hdist⟩, y.2.2)⟩).1)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hxov : x ∈ Nat.Partition.overpartitions n :=
      Nat.Partition.mem_overpartitions.mpr (mem_overpartitionAP.mp hx).1
    obtain ⟨_, hov, hnov⟩ := mem_overpartitionAP.mp hx
    set y := e ⟨x, hxov⟩
    have h1 : y.2.1.1.parts = x.2.val :=
      Nat.Partition.overpartitionsEquiv_apply_snd_fst_parts n ⟨x, hxov⟩
    have h2 : y.2.2.parts = x.1.parts - x.2.val :=
      Nat.Partition.overpartitionsEquiv_apply_snd_snd_parts n ⟨x, hxov⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, mem_distinctAP,
      mem_unrestrictedAP]
    refine ⟨⟨y.2.1.2, fun a ha ↦ hov a (Finset.mem_val.mp (h1 ▸ ha))⟩, fun b hb ↦ hnov b ?_⟩
    rw [nonOverlinedParts_def, ← h2]; exact hb
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, mem_distinctAP,
      mem_unrestrictedAP] at hy
    obtain ⟨⟨hdist, hAP1⟩, hAP2⟩ := hy
    set z := e.symm ⟨y.1, (⟨y.2.1, hdist⟩, y.2.2)⟩
    have hz1 : z.1.1.parts = y.2.1.parts + y.2.2.parts :=
      Nat.Partition.overpartitionsEquiv_symm_apply_fst_parts n ⟨y.1, (⟨y.2.1, hdist⟩, y.2.2)⟩
    have hz2 : z.1.2 = y.2.1.parts.toFinset :=
      Nat.Partition.overpartitionsEquiv_symm_apply_snd n ⟨y.1, (⟨y.2.1, hdist⟩, y.2.2)⟩
    have hnodup : y.2.1.parts.Nodup := mem_distincts_iff.mp hdist
    have hz2_val : z.1.2.val = y.2.1.parts := by
      rw [hz2, Multiset.toFinset_val, hnodup.dedup]
    rw [mem_overpartitionAP]
    refine ⟨Nat.Partition.mem_overpartitions.mp z.2, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [hz2, Multiset.mem_toFinset] at ha
      exact hAP1 a ha
    · rw [nonOverlinedParts_def, hz1, hz2_val, add_tsub_cancel_left] at hb
      exact hAP2 b hb
  · intro x hx
    have hxov : x ∈ Nat.Partition.overpartitions n :=
      Nat.Partition.mem_overpartitions.mpr (mem_overpartitionAP.mp hx).1
    exact congrArg Subtype.val (Equiv.symm_apply_apply e ⟨x, hxov⟩)
  · intro y hy
    have hdist : y.2.1 ∈ Nat.Partition.distincts y.1.1 := by
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        mem_distinctAP] at hy
      exact hy.1.1
    set z := e.symm ⟨y.1, (⟨y.2.1, hdist⟩, y.2.2)⟩
    have hinv : e z = ⟨y.1, (⟨y.2.1, hdist⟩, y.2.2)⟩ := Equiv.apply_symm_apply e _
    cases y with
    | mk k pq =>
      cases pq with
      | mk p r =>
        dsimp only at hinv ⊢
        rw [hinv]
  · intro x hx
    have hxov : x ∈ Nat.Partition.overpartitions n :=
      Nat.Partition.mem_overpartitions.mpr (mem_overpartitionAP.mp hx).1
    set y := e ⟨x, hxov⟩
    have hparts : x.1.parts = y.2.1.1.parts + y.2.2.parts := by
      have hsymm := Nat.Partition.overpartitionsEquiv_symm_apply_fst_parts n y
      have hback : (e.symm y).1 = x := congrArg Subtype.val (Equiv.symm_apply_apply e ⟨x, hxov⟩)
      rw [hback] at hsymm
      exact hsymm
    dsimp only
    rw [hparts, Multiset.card_add]

/-- Absolute summability of the signed arithmetic-progression overpartition generating series. -/
theorem summable_norm_overpartitionAPSigned {𝕜 : Type*} [NormedField 𝕜]
    {a₀ b₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d)
    {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(overpartitionAPSigned a₀ b₀ d ε n : 𝕜) * q ^ n‖ := by
  have hf := summable_norm_distinctAPSigned ha₀ hd hε hq
  have hg := summable_norm_unrestrictedAPSigned hb₀ hd hε hq
  have hconv : ∀ n : ℕ, (overpartitionAPSigned a₀ b₀ d ε n : 𝕜) * q ^ n =
      ∑ ab ∈ Finset.antidiagonal n,
        ((distinctAPSigned a₀ d ε ab.1 : 𝕜) * q ^ ab.1) *
          ((unrestrictedAPSigned b₀ d ε ab.2 : 𝕜) * q ^ ab.2) := by
    intro n
    rw [overpartitionAPSigned_eq_antidiagonal]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hpow : q ^ n = q ^ ab.1 * q ^ ab.2 := by
      rw [← pow_add, Finset.mem_antidiagonal.mp hab]
    rw [hpow]; ring
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr fun n ↦
    congrArg norm (hconv n).symm

/-- Generating function (`HasSum` form) for signed overpartitions with overlined parts in
`{a₀ + d * j}` and non-overlined parts in `{b₀ + d * j}`. -/
theorem hasSum_overpartitionAPSigned {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a₀ b₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d)
    {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (overpartitionAPSigned a₀ b₀ d ε n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-(ε : 𝕜) * q ^ a₀) (q ^ d) /
        TauCeti.qPochhammerInf ((ε : 𝕜) * q ^ b₀) (q ^ d)) := by
  have hf_norm := summable_norm_distinctAPSigned ha₀ hd hε hq
  have hg_norm := summable_norm_unrestrictedAPSigned hb₀ hd hε hq
  have hf_has := hasSum_distinctAPSigned ha₀ hd hε hq
  have hg_has := hasSum_unrestrictedAPSigned hb₀ hd hε hq
  have hconv : (fun n : ℕ ↦ (overpartitionAPSigned a₀ b₀ d ε n : 𝕜) * q ^ n) =
      fun n ↦ ∑ ab ∈ Finset.antidiagonal n,
        ((distinctAPSigned a₀ d ε ab.1 : 𝕜) * q ^ ab.1) *
          ((unrestrictedAPSigned b₀ d ε ab.2 : 𝕜) * q ^ ab.2) := by
    ext n
    rw [overpartitionAPSigned_eq_antidiagonal]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hpow : q ^ n = q ^ ab.1 * q ^ ab.2 := by
      rw [← pow_add, Finset.mem_antidiagonal.mp hab]
    rw [hpow]; ring
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  rw [hf_has.tsum_eq, hg_has.tsum_eq, ← div_eq_mul_inv] at htsum
  rw [hconv, htsum]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf_norm hg_norm).of_norm.hasSum

/-- Generating function (`tsum` form) for signed overpartitions with overlined parts in
`{a₀ + d * j}` and non-overlined parts in `{b₀ + d * j}`. -/
theorem tsum_overpartitionAPSigned {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a₀ b₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d)
    {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1) {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (overpartitionAPSigned a₀ b₀ d ε n : 𝕜) * q ^ n =
      TauCeti.qPochhammerInf (-(ε : 𝕜) * q ^ a₀) (q ^ d) /
        TauCeti.qPochhammerInf ((ε : 𝕜) * q ^ b₀) (q ^ d) :=
  (hasSum_overpartitionAPSigned ha₀ hb₀ hd hε hq).tsum_eq

/-- Uniform coefficient norm bound for `overpartitionAPSigned`: independent of `a₀, b₀, d, ε`. -/
theorem norm_overpartitionAPSigned_le {𝕜 : Type*} [NormedField 𝕜]
    (a₀ b₀ d : ℕ) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1) (n : ℕ) :
    ‖(overpartitionAPSigned a₀ b₀ d ε n : 𝕜)‖ ≤ (Nat.Partition.overpartitionCount n : ℝ) := by
  rw [overpartitionAPSigned_def, Nat.Partition.overpartitionCount_def]
  calc ‖((∑ x ∈ overpartitionAP a₀ b₀ d n, ε ^ x.1.parts.card : ℤ) : 𝕜)‖
      ≤ ((overpartitionAP a₀ b₀ d n).card : ℝ) := norm_sum_pow_le_card _ _ hε
    _ ≤ ((Nat.Partition.overpartitions n).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-! ### Part 2: Specializations for the Six Section 4 Overpartition Classes -/

private theorem overpartitionAP_one_one_one (n : ℕ) :
    overpartitionAP 1 1 1 n = Nat.Partition.overpartitions n := by
  ext x
  simp only [mem_overpartitionAP, Nat.Partition.mem_overpartitions, and_iff_left_iff_imp]
  intro hov
  refine ⟨fun a ha ↦ ⟨?_, Nat.mod_one _⟩, fun b hb ↦ ⟨?_, Nat.mod_one _⟩⟩
  · have hmem : a ∈ x.1.parts :=
      Multiset.mem_toFinset.mp ((Nat.Partition.isOverpartition_iff.mp hov) ha)
    exact x.1.parts_pos hmem
  · rw [nonOverlinedParts_def] at hb
    exact x.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hb)

private theorem overpartition_parts_eq_add {n : ℕ} {x : Nat.Partition n × Finset ℕ}
    (hov : Nat.Partition.IsOverpartition x.1 x.2) :
    x.1.parts = x.2.val + nonOverlinedParts x := by
  have hsub : x.2.val ≤ x.1.parts := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ x.2
    · rw [Multiset.count_eq_one_of_mem x.2.nodup ha]
      exact Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp ((Nat.Partition.isOverpartition_iff.mp hov) ha))
    · rw [Multiset.count_eq_zero_of_notMem ha]
      exact Nat.zero_le _
  rw [nonOverlinedParts_def, add_comm, Multiset.sub_add_cancel hsub]

private theorem overpartitionAP_two_two_two (n : ℕ) :
    overpartitionAP 2 2 2 n = evenOverpartitions n := by
  ext x
  simp only [mem_overpartitionAP, mem_evenOverpartitions, and_congr_right_iff]
  intro hov
  have hparts := overpartition_parts_eq_add hov
  constructor
  · rintro ⟨h1, h2⟩ a ha
    rw [hparts, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · obtain ⟨hle, hmod⟩ := h1 a ha
      rw [Nat.even_iff]; omega
    · obtain ⟨hle, hmod⟩ := h2 a ha
      rw [Nat.even_iff]; omega
  · intro heven
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hmem : a ∈ x.1.parts := by rw [hparts, Multiset.mem_add]; exact Or.inl ha
      have hpos := x.1.parts_pos hmem
      have hev := Nat.even_iff.mp (heven a hmem)
      omega
    · have hmem : b ∈ x.1.parts := by rw [hparts, Multiset.mem_add]; exact Or.inr hb
      have hpos := x.1.parts_pos hmem
      have hev := Nat.even_iff.mp (heven b hmem)
      omega

private theorem overpartitionAP_one_one_two (n : ℕ) :
    overpartitionAP 1 1 2 n = Nat.Partition.oddOverpartitions n := by
  ext x
  simp only [mem_overpartitionAP, Nat.Partition.mem_oddOverpartitions,
    Nat.Partition.isOddOverpartition_iff, mem_odds_iff]
  constructor
  · rintro ⟨hov, h1, h2⟩
    have hparts := overpartition_parts_eq_add hov
    refine ⟨fun a ha ↦ ?_, hov⟩
    rw [hparts, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · obtain ⟨hle, hmod⟩ := h1 a ha
      rw [Nat.odd_iff]; omega
    · obtain ⟨hle, hmod⟩ := h2 a ha
      rw [Nat.odd_iff]; omega
  · rintro ⟨hodd, hov⟩
    have hparts := overpartition_parts_eq_add hov
    refine ⟨hov, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hmem : a ∈ x.1.parts := by rw [hparts, Multiset.mem_add]; exact Or.inl ha
      have hpos := x.1.parts_pos hmem
      have ho := Nat.odd_iff.mp (hodd a hmem)
      omega
    · have hmem : b ∈ x.1.parts := by rw [hparts, Multiset.mem_add]; exact Or.inr hb
      have hpos := x.1.parts_pos hmem
      have ho := Nat.odd_iff.mp (hodd b hmem)
      omega

private theorem overpartitionAP_one_two_one (n : ℕ) :
    overpartitionAP 1 2 1 n = noNonOverlinedOneOverpartitions n := by
  ext x
  simp only [mem_overpartitionAP, mem_noNonOverlinedOneOverpartitions, and_congr_right_iff]
  intro hov
  constructor
  · rintro ⟨_, h2⟩ h1
    have := (h2 1 h1).1; omega
  · intro h1
    refine ⟨fun a ha ↦ ⟨?_, Nat.mod_one _⟩, fun b hb ↦ ⟨?_, Nat.mod_one _⟩⟩
    · have hmem : a ∈ x.1.parts :=
        Multiset.mem_toFinset.mp ((Nat.Partition.isOverpartition_iff.mp hov) ha)
      exact x.1.parts_pos hmem
    · have hmem : b ∈ x.1.parts :=
        Multiset.mem_of_le (Multiset.sub_le_self _ _) (nonOverlinedParts_def x ▸ hb)
      have hpos := x.1.parts_pos hmem
      have hne : b ≠ 1 := fun h ↦ h1 (h ▸ hb)
      omega

private theorem overpartitionAP_one_three_two (n : ℕ) :
    overpartitionAP 1 3 2 n = oddNoNonOverlinedOneOverpartitions n := by
  ext x
  simp only [mem_overpartitionAP, mem_oddNoNonOverlinedOneOverpartitions,
    Nat.Partition.isOddOverpartition_iff, mem_odds_iff]
  constructor
  · rintro ⟨hov, h1, h2⟩
    have hparts := overpartition_parts_eq_add hov
    refine ⟨⟨fun a ha ↦ ?_, hov⟩, fun h1m ↦ by have := (h2 1 h1m).1; omega⟩
    rw [hparts, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · obtain ⟨hle, hmod⟩ := h1 a ha
      rw [Nat.odd_iff]; omega
    · obtain ⟨hle, hmod⟩ := h2 a ha
      rw [Nat.odd_iff]; omega
  · rintro ⟨⟨hodd, hov⟩, h1⟩
    have hparts := overpartition_parts_eq_add hov
    refine ⟨hov, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hmem : a ∈ x.1.parts := by rw [hparts, Multiset.mem_add]; exact Or.inl ha
      have hpos := x.1.parts_pos hmem
      have ho := Nat.odd_iff.mp (hodd a hmem)
      omega
    · have hmem : b ∈ x.1.parts := by rw [hparts, Multiset.mem_add]; exact Or.inr hb
      have hpos := x.1.parts_pos hmem
      have ho := Nat.odd_iff.mp (hodd b hmem)
      have hne : b ≠ 1 := fun h ↦ h1 (h ▸ hb)
      omega

private theorem overpartitionAPSigned_one_three_two_neg_one (n : ℕ) :
    overpartitionAPSigned 1 3 2 (-1) n = oddNoNonOverlinedOneDiffCount n := by
  rw [overpartitionAPSigned_def, overpartitionAP_one_three_two, oddNoNonOverlinedOneDiffCount_def,
    oddNoNonOverlinedOneEvenSet_def, oddNoNonOverlinedOneOddSet_def]
  rw [← Finset.sum_filter_add_sum_filter_not (oddNoNonOverlinedOneOverpartitions n)
    (fun x ↦ Even x.1.parts.card)]
  have hodd_filt : (oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ ¬ Even x.1.parts.card) =
      (oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ Odd x.1.parts.card) := by
    ext x
    simp only [Finset.mem_filter, Nat.not_even_iff_odd]
  rw [hodd_filt]
  have hev : ∑ x ∈ (oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ Even x.1.parts.card),
      (-1 : ℤ) ^ x.1.parts.card =
      (((oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ Even x.1.parts.card)).card : ℤ) := by
    calc ∑ x ∈ (oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ Even x.1.parts.card),
          (-1 : ℤ) ^ x.1.parts.card
        = ∑ _x ∈ (oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ Even x.1.parts.card),
            (1 : ℤ) :=
          Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow
      _ = _ := by simp
  have hod : ∑ x ∈ (oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ Odd x.1.parts.card),
      (-1 : ℤ) ^ x.1.parts.card =
      -(((oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ Odd x.1.parts.card)).card : ℤ) := by
    calc ∑ x ∈ (oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ Odd x.1.parts.card),
          (-1 : ℤ) ^ x.1.parts.card
        = ∑ _x ∈ (oddNoNonOverlinedOneOverpartitions n).filter (fun x ↦ Odd x.1.parts.card),
            (-1 : ℤ) :=
          Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow
      _ = _ := by simp
  rw [hev, hod, sub_eq_add_neg]

/-- Generating function (`HasSum` form) for overpartitions `\overline{p}(n)`. -/
theorem hasSum_overpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.Partition.overpartitionCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q) := by
  have h := hasSum_overpartitionAPSigned (𝕜 := 𝕜) (a₀ := 1) (b₀ := 1) (d := 1)
    le_rfl le_rfl le_rfl (ε := 1) (by simp) hq
  have heq : ∀ n, (overpartitionAPSigned 1 1 1 1 n : 𝕜) =
      (Nat.Partition.overpartitionCount n : 𝕜) := fun n ↦ by
    rw [overpartitionAPSigned_def, overpartitionAP_one_one_one,
      Nat.Partition.overpartitionCount_def]
    simp
  simpa only [heq, Int.cast_one, neg_mul, one_mul, pow_one] using h

/-- Generating function (`tsum` form) for overpartitions `\overline{p}(n)`. -/
theorem tsum_overpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (Nat.Partition.overpartitionCount n : 𝕜) * q ^ n =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf q q :=
  (hasSum_overpartitionCount hq).tsum_eq

/-- Uniform norm bound on the AP overpartition generating-function quotient
`(-ε q^{a₀}; q^d)_∞ / (ε q^{b₀}; q^d)_∞`, independent of `a₀, b₀, d ≥ 1` and `‖ε‖ ≤ 1`. -/
theorem norm_qPochhammerInf_div_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a₀ b₀ d : ℕ} (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀) (hd : 1 ≤ d)
    {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1) {q : 𝕜} (hq : ‖q‖ < 1) :
    ‖TauCeti.qPochhammerInf (-(ε : 𝕜) * q ^ a₀) (q ^ d) /
        TauCeti.qPochhammerInf ((ε : 𝕜) * q ^ b₀) (q ^ d)‖ ≤
      TauCeti.qPochhammerInf (-‖q‖) ‖q‖ / TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
  have hhas := hasSum_overpartitionAPSigned ha₀ hb₀ hd hε hq
  have hnorm := summable_norm_overpartitionAPSigned ha₀ hb₀ hd hε hq
  have hr : ‖‖q‖‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]
  have hreal := hasSum_overpartitionCount (𝕜 := ℝ) hr
  rw [← hhas.tsum_eq, ← hreal.tsum_eq]
  calc ‖∑' n : ℕ, (overpartitionAPSigned a₀ b₀ d ε n : 𝕜) * q ^ n‖
      ≤ ∑' n : ℕ, ‖(overpartitionAPSigned a₀ b₀ d ε n : 𝕜) * q ^ n‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (Nat.Partition.overpartitionCount n : ℝ) * ‖q‖ ^ n := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) hnorm hreal.summable
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_overpartitionAPSigned_le a₀ b₀ d hε n)
          (pow_nonneg (norm_nonneg q) n)

/-- Generating function (`HasSum` form) for overpartitions into even parts
`\overline{p}_e(n)`. -/
theorem hasSum_evenOverpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (evenOverpartitionCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by
  have h := hasSum_overpartitionAPSigned (𝕜 := 𝕜) (a₀ := 2) (b₀ := 2) (d := 2)
    (by omega) (by omega) (by omega) (ε := 1) (by simp) hq
  have heq : ∀ n, (overpartitionAPSigned 2 2 2 1 n : 𝕜) =
      (evenOverpartitionCount n : 𝕜) := fun n ↦ by
    rw [overpartitionAPSigned_def, overpartitionAP_two_two_two, evenOverpartitionCount_def]
    simp
  simpa only [heq, Int.cast_one, neg_mul, one_mul] using h

/-- Generating function (`tsum` form) for overpartitions into even parts `\overline{p}_e(n)`. -/
theorem tsum_evenOverpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (evenOverpartitionCount n : 𝕜) * q ^ n =
      TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  (hasSum_evenOverpartitionCount hq).tsum_eq

/-- Generating function (`HasSum` form) for overpartitions into odd parts `\overline{p}_o(n)`. -/
theorem hasSum_oddOverpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.Partition.oddOverpartitionCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) := by
  have h := hasSum_overpartitionAPSigned (𝕜 := 𝕜) (a₀ := 1) (b₀ := 1) (d := 2)
    le_rfl le_rfl (by omega) (ε := 1) (by simp) hq
  have heq : ∀ n, (overpartitionAPSigned 1 1 2 1 n : 𝕜) =
      (Nat.Partition.oddOverpartitionCount n : 𝕜) := fun n ↦ by
    rw [overpartitionAPSigned_def, overpartitionAP_one_one_two,
      Nat.Partition.oddOverpartitionCount_def]
    simp
  simpa only [heq, Int.cast_one, neg_mul, one_mul, pow_one] using h

/-- Generating function (`tsum` form) for overpartitions into odd parts `\overline{p}_o(n)`. -/
theorem tsum_oddOverpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (Nat.Partition.oddOverpartitionCount n : 𝕜) * q ^ n =
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) :=
  (hasSum_oddOverpartitionCount hq).tsum_eq

/-- Generating function (`HasSum` form) for overpartitions with no non-overlined `1`'s. -/
theorem hasSum_noNonOverlinedOneOverpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (noNonOverlinedOneOverpartitionCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q) := by
  have h := hasSum_overpartitionAPSigned (𝕜 := 𝕜) (a₀ := 1) (b₀ := 2) (d := 1)
    le_rfl (by omega) le_rfl (ε := 1) (by simp) hq
  have heq : ∀ n, (overpartitionAPSigned 1 2 1 1 n : 𝕜) =
      (noNonOverlinedOneOverpartitionCount n : 𝕜) := fun n ↦ by
    rw [overpartitionAPSigned_def, overpartitionAP_one_two_one,
      noNonOverlinedOneOverpartitionCount_def]
    simp
  simpa only [heq, Int.cast_one, neg_mul, one_mul, pow_one] using h

/-- Generating function (`tsum` form) for overpartitions with no non-overlined `1`'s. -/
theorem tsum_noNonOverlinedOneOverpartitionCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (noNonOverlinedOneOverpartitionCount n : 𝕜) * q ^ n =
      TauCeti.qPochhammerInf (-q) q / TauCeti.qPochhammerInf (q ^ 2) q :=
  (hasSum_noNonOverlinedOneOverpartitionCount hq).tsum_eq

/-- Generating function (`HasSum` form) for overpartitions into odd parts with no non-overlined
`1`'s (`\overline{p}_{ou}(n)`). -/
theorem hasSum_oddNoNonOverlinedOneCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (oddNoNonOverlinedOneCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) := by
  have h := hasSum_overpartitionAPSigned (𝕜 := 𝕜) (a₀ := 1) (b₀ := 3) (d := 2)
    le_rfl (by omega) (by omega) (ε := 1) (by simp) hq
  have heq : ∀ n, (overpartitionAPSigned 1 3 2 1 n : 𝕜) =
      (oddNoNonOverlinedOneCount n : 𝕜) := fun n ↦ by
    rw [overpartitionAPSigned_def, overpartitionAP_one_three_two, oddNoNonOverlinedOneCount_def]
    simp
  simpa only [heq, Int.cast_one, neg_mul, one_mul, pow_one] using h

/-- Generating function (`tsum` form) for overpartitions into odd parts with no non-overlined
`1`'s (`\overline{p}_{ou}(n)`). -/
theorem tsum_oddNoNonOverlinedOneCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (oddNoNonOverlinedOneCount n : 𝕜) * q ^ n =
      TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) :=
  (hasSum_oddNoNonOverlinedOneCount hq).tsum_eq

/-- Generating function (`HasSum` form) for the signed difference `\overline{p}_{ou}'(n)` of
overpartitions into odd parts with no non-overlined `1`'s. -/
theorem hasSum_oddNoNonOverlinedOneDiffCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (oddNoNonOverlinedOneDiffCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2)) := by
  have h := hasSum_overpartitionAPSigned (𝕜 := 𝕜) (a₀ := 1) (b₀ := 3) (d := 2)
    le_rfl (by omega) (by omega) (ε := -1) (by simp) hq
  have heq : ∀ n, (overpartitionAPSigned 1 3 2 (-1) n : 𝕜) =
      (oddNoNonOverlinedOneDiffCount n : 𝕜) := fun n ↦ by
    rw [overpartitionAPSigned_one_three_two_neg_one]
  simpa only [heq, Int.cast_neg, Int.cast_one, neg_neg, one_mul, neg_mul, pow_one] using h

/-- Generating function (`tsum` form) for the signed difference `\overline{p}_{ou}'(n)`. -/
theorem tsum_oddNoNonOverlinedOneDiffCount {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (oddNoNonOverlinedOneDiffCount n : 𝕜) * q ^ n =
      TauCeti.qPochhammerInf q (q ^ 2) / TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 2) :=
  (hasSum_oddNoNonOverlinedOneDiffCount hq).tsum_eq

/-! ### Values at `n = 0` for the Section 4 Overpartition Classes -/

private theorem overpartitionAP_zero (a₀ b₀ d : ℕ) :
    overpartitionAP a₀ b₀ d 0 = Nat.Partition.overpartitions 0 := by
  ext x
  simp only [mem_overpartitionAP, Nat.Partition.mem_overpartitions, and_iff_left_iff_imp]
  intro hov
  have hparts : x.1.parts = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := x.1.parts_pos ha
    have hle : a ≤ 0 := x.1.parts_sum ▸ Multiset.le_sum_of_mem ha
    omega
  have hS : x.2 = ∅ := by
    have hsub := Nat.Partition.isOverpartition_iff.mp hov
    rw [hparts, Multiset.toFinset_zero] at hsub
    exact Finset.subset_empty.mp hsub
  simp [hS, nonOverlinedParts_def]

@[simp]
theorem evenOverpartitionCount_zero : evenOverpartitionCount 0 = 1 := by
  rw [evenOverpartitionCount_def, ← overpartitionAP_two_two_two, overpartitionAP_zero,
    ← Nat.Partition.overpartitionCount_def, Nat.Partition.overpartitionCount_zero]

@[simp]
theorem noNonOverlinedOneOverpartitionCount_zero : noNonOverlinedOneOverpartitionCount 0 = 1 := by
  rw [noNonOverlinedOneOverpartitionCount_def, ← overpartitionAP_one_two_one, overpartitionAP_zero,
    ← Nat.Partition.overpartitionCount_def, Nat.Partition.overpartitionCount_zero]

@[simp]
theorem oddNoNonOverlinedOneCount_zero : oddNoNonOverlinedOneCount 0 = 1 := by
  rw [oddNoNonOverlinedOneCount_def, ← overpartitionAP_one_three_two, overpartitionAP_zero,
    ← Nat.Partition.overpartitionCount_def, Nat.Partition.overpartitionCount_zero]

@[simp]
theorem oddNoNonOverlinedOneDiffCount_zero : oddNoNonOverlinedOneDiffCount 0 = 1 := by
  rw [← overpartitionAPSigned_one_three_two_neg_one, overpartitionAPSigned_def,
    overpartitionAP_zero]
  have hcard : (Nat.Partition.overpartitions 0).card = 1 := by
    rw [← Nat.Partition.overpartitionCount_def, Nat.Partition.overpartitionCount_zero]
  obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hcard
  have hparts : x0.1.parts = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := x0.1.parts_pos ha
    have hle : a ≤ 0 := x0.1.parts_sum ▸ Multiset.le_sum_of_mem ha
    omega
  rw [hx0, Finset.sum_singleton, hparts, Multiset.card_zero, pow_zero]

end Papers.arxiv_2601_15601
