module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, "Constant-factor approximation
   of maximum distance-2 independent set in graphs of bounded merge-width", arXiv:2606.31369,
   https://arxiv.org/abs/2606.31369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_31369.Defs
public import Papers.arxiv_2606_31369.MergeWidth
public import Papers.arxiv_2606_31369.NbdComplexity

import CslibFrontier.Foundations.Combinatorics.Hoeffding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round Randomized Halving and Dominating-Set Integrality Gaps

Formalizes the hitting-set / set-cover rounding argument via multi-round randomized halving and
derives the dominating-set integrality gaps from Section 2 of Maël Dumas, *"Constant-factor
approximation of maximum distance-2 independent set in graphs of bounded merge-width"*
(`arXiv:2606.31369`), proved completely from first principles on standard Lean axioms reusing
`Cslib.BitString.card_filter_le_card_filter_sub_half_le` (Hoeffding's inequality):

- Multi-round randomized halving (`halvingHittingSet`, `halvingHittingSet_hits`,
  `sum_card_halvingHittingSet_le`) on any weighted set system with linear trace complexity `c`,
  achieving expected hitting-set size `≤ 5 · K_0(c) · (N_0 / t_0) = O(log(c + 2) · N_0 / t_0)`
  (and reused directly in `MDSApprox.lean` for the randomized polynomial-time algorithm of
  Theorem 2.6).
- **Theorem 2.6 (integrality gap)** (`dominationNum_le_of_neighborhoodComplexity`, `thm:approx_mds`,
  `main.tex:397-400`): `\gamma(G) ≤ O(\log(f(|V|) + 3) · \gamma^*(G))` whenever
  `\pi_G(m) ≤ m · f(m)` for all `m ≥ 1`.
- **Theorem 2.7** (`dominationNum_le_of_mergeWidth_two`, `thm:mds_gap`, `main.tex:405-408`):
  `\gamma(G) ≤ 35840 · k · \gamma^*(G) = O(k · \gamma^*(G))` for any graph `G` with `\mw_2(G) ≤ k`.
-/

public section

namespace Papers.arxiv_2606_31369

open SimpleGraph

/-! ### 1. Multi-Round Randomized Halving Schedule and Analysis -/

section Halving

/-- Base threshold scale `K₀(c) = 1024 · (⌈log₂(c + 2)⌉ + 2)` for linear trace complexity `c`. -/
@[expose] def halvingK0 (c : ℕ) : ℕ :=
  1024 * (Nat.clog 2 (c + 2) + 2)

/-- Number of halving rounds `L` for trace complexity `c` and coverage threshold `t₀`. -/
@[expose] def halvingRounds (c t₀ : ℕ) : ℕ :=
  if t₀ < 4 * halvingK0 c then 0 else Nat.log 2 (t₀ / (2 * halvingK0 c))

/-- Relative slack `δ_r = (1/8) · (3/4)^r` with `r` remaining rounds after the current round. -/
@[expose] noncomputable def halvingDelta (r : ℕ) : ℝ :=
  (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ r

/-- Cumulative survival factor `∏_{s < i} (1 - δ_{L - 1 - s})` after `i` halving rounds. -/
@[expose] noncomputable def halvingProd (L i : ℕ) : ℝ :=
  ∏ s ∈ Finset.range i, (1 - halvingDelta (L - 1 - s))

/-- Active-trace size threshold after `i` halving rounds. -/
@[expose] noncomputable def halvingThresh (L t₀ i : ℕ) : ℝ :=
  (t₀ : ℝ) / (2 : ℝ) ^ i * halvingProd L i

/-- Surviving ground elements after `i` rounds of coin flips `ω : Fin L → ι → Bool`. -/
@[expose] def halvingSurvive {ι : Type*} [Fintype ι] {L : ℕ}
    (ω : Fin L → ι → Bool) (i : ℕ) : Finset ι :=
  Finset.univ.filter fun e ↦ ∀ j : Fin L, j.val < i → ω j e = true

/-- Active traces at round `i` (size at least `halvingThresh L t₀ i`). -/
noncomputable def halvingActiveTraces {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (R : α → Finset ι) {L : ℕ} (t₀ : ℕ) (ω : Fin L → ι → Bool) (i : Fin L) : Finset (Finset ι) := by
  classical
  exact ((Finset.univ : Finset α).image fun x ↦ R x ∩ halvingSurvive ω i.val).filter fun T ↦
    halvingThresh L t₀ i.val ≤ (T.card : ℝ)

/-- Bad active traces at round `i`: fewer than `halvingThresh L t₀ (i + 1)` survivors. -/
noncomputable def halvingBadTraces {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (R : α → Finset ι) {L : ℕ} (t₀ : ℕ) (ω : Fin L → ι → Bool) (i : Fin L) : Finset (Finset ι) := by
  classical
  exact (halvingActiveTraces R t₀ ω i).filter fun T ↦
    ((T.filter fun e ↦ ω i e = true).card : ℝ) < halvingThresh L t₀ (i.val + 1)

/-- Membership characterization of `halvingSurvive`. -/
theorem mem_halvingSurvive {ι : Type*} [Fintype ι] {L i : ℕ} {ω : Fin L → ι → Bool} {e : ι} :
    e ∈ halvingSurvive ω i ↔ ∀ j : Fin L, j.val < i → ω j e = true := by
  simp [halvingSurvive]

/-- Before round `0`, all elements survive. -/
theorem halvingSurvive_zero {ι : Type*} [Fintype ι] {L : ℕ} (ω : Fin L → ι → Bool) :
    halvingSurvive ω 0 = Finset.univ := by
  ext e; simp [halvingSurvive]

/-- Empty-product base case `halvingProd L 0 = 1`. -/
theorem halvingProd_zero (L : ℕ) : halvingProd L 0 = 1 := by
  simp [halvingProd]

/-- One-step recurrence for `halvingProd`. -/
theorem halvingProd_succ (L i : ℕ) :
    halvingProd L (i + 1) = halvingProd L i * (1 - (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ (L - 1 - i)) := by
  simp [halvingProd, halvingDelta, Finset.prod_range_succ]

/-- Initial threshold `halvingThresh L t₀ 0 = t₀`. -/
theorem halvingThresh_zero (L t₀ : ℕ) : halvingThresh L t₀ 0 = (t₀ : ℝ) := by
  simp [halvingThresh, halvingProd]

/-- Factored threshold form `halvingThresh L t₀ i = t₀ · (halvingProd L i / 2^i)`. -/
theorem halvingThresh_eq_mul_div (L t₀ i : ℕ) :
    halvingThresh L t₀ i = (t₀ : ℝ) * (halvingProd L i / (2 : ℝ) ^ i) := by
  rw [halvingThresh]; ring

/-- Round count bound `halvingRounds c t₀ ≤ t₀.size`. -/
theorem halvingRounds_le_size (c t₀ : ℕ) : halvingRounds c t₀ ≤ t₀.size := by
  unfold halvingRounds
  split_ifs with hsmall
  · exact Nat.zero_le _
  · have hK0_pos : 0 < halvingK0 c := by unfold halvingK0; positivity
    have hpow : 2 ^ Nat.log 2 (t₀ / (2 * halvingK0 c)) ≤ t₀ := by
      calc 2 ^ Nat.log 2 (t₀ / (2 * halvingK0 c))
          ≤ t₀ / (2 * halvingK0 c) := Nat.pow_log_le_self 2 (by
            have : 4 * halvingK0 c ≤ t₀ := Nat.le_of_not_lt hsmall
            exact Nat.ne_of_gt (Nat.div_pos (by omega) (by omega)))
        _ ≤ t₀ := Nat.div_le_self _ _
    have hlt : t₀ < 2 ^ t₀.size := Nat.lt_size_self t₀
    exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (hpow.trans_lt hlt)).le

/-- Logarithmic upper bound on `halvingK0 (v + 1)`. -/
theorem halvingK0_le_log (v : ℕ) :
    (halvingK0 (v + 1) : ℝ) ≤ 2048 * (Real.log ((v : ℝ) + 3) + 2) := by
  have hclog_le : (Nat.clog 2 (v + 3) : ℝ) ≤ 2 * Real.log ((v + 3 : ℕ) : ℝ) + 1 := by
    have h1 : Nat.clog 2 (v + 3) ≤ Nat.log 2 (v + 3) + 1 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact (Nat.lt_pow_succ_log_self (by norm_num) (v + 3)).le
    have h2 : (2 : ℝ) ^ Nat.log 2 (v + 3) ≤ ((v + 3 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : v + 3 ≠ 0)
    have hlog2 : (Nat.log 2 (v + 3) : ℝ) * Real.log 2 ≤ Real.log ((v + 3 : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity) h2
      simpa [Real.log_pow] using h
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_le : (Nat.log 2 (v + 3) : ℝ) ≤ 2 * Real.log ((v + 3 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ Nat.log 2 (v + 3) := Nat.cast_nonneg _
      nlinarith
    have h1R : (Nat.clog 2 (v + 3) : ℝ) ≤ (Nat.log 2 (v + 3) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hc2 : ((v + 3 : ℕ) : ℝ) = (v : ℝ) + 3 := by push_cast; ring
  rw [← hc2]
  unfold halvingK0
  push_cast at hclog_le ⊢
  linarith

/-- Linear upper bound on `halvingK0` for merge-width-`2` trace complexity `k · 2^(k + 2) + 1`. -/
theorem halvingK0_le_mergeWidth_two {k : ℕ} (hk1 : 1 ≤ k) :
    halvingK0 (k * 2 ^ (k + 2) + 1) ≤ 7168 * k := by
  have hclog : Nat.clog 2 (k * 2 ^ (k + 2) + 1 + 2) ≤ 2 * k + 3 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have hk2 : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
    have h1 : k * 2 ^ (k + 2) ≤ 2 ^ (2 * k + 2) := by
      calc k * 2 ^ (k + 2) ≤ 2 ^ k * 2 ^ (k + 2) := Nat.mul_le_mul_right _ hk2
        _ = 2 ^ (2 * k + 2) := by rw [← pow_add]; congr 1; omega
    have h3 : 3 ≤ 2 ^ (2 * k + 2) := by
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 2 ^ (2 * k + 3) = 2 ^ (2 * k + 2) + 2 ^ (2 * k + 2) := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]; ring
    omega
  unfold halvingK0
  omega

/-- Membership characterization of `halvingActiveTraces`. -/
theorem mem_halvingActiveTraces {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {R : α → Finset ι} {L : ℕ} {t₀ : ℕ} {ω : Fin L → ι → Bool} {i : Fin L} {T : Finset ι} :
    T ∈ halvingActiveTraces R t₀ ω i ↔
      (∃ x : α, R x ∩ halvingSurvive ω i.val = T) ∧ halvingThresh L t₀ i.val ≤ (T.card : ℝ) := by
  classical
  simp [halvingActiveTraces]

/-- Membership characterization of `halvingBadTraces`. -/
theorem mem_halvingBadTraces {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {R : α → Finset ι} {L : ℕ} {t₀ : ℕ} {ω : Fin L → ι → Bool} {i : Fin L} {T : Finset ι} :
    T ∈ halvingBadTraces R t₀ ω i ↔
      T ∈ halvingActiveTraces R t₀ ω i ∧
        ((T.filter fun e ↦ ω i e = true).card : ℝ) < halvingThresh L t₀ (i.val + 1) := by
  classical
  simp [halvingBadTraces]

/-- Arbitrary deterministic representative of a nonempty finset (fallback `e₀` on `∅`). -/
private noncomputable def pickElem {ι : Type*} (e₀ : ι) (T : Finset ι) : ι := by
  classical exact if h : T.Nonempty then h.choose else e₀

private theorem pickElem_mem {ι : Type*} (e₀ : ι) {T : Finset ι} (hT : T.Nonempty) :
    pickElem e₀ T ∈ T := by
  classical
  simp only [pickElem, hT, ↓reduceDIte]
  exact hT.choose_spec

/-- Patch set added at round `i`: one element per bad active trace. -/
noncomputable def halvingRoundPatch {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (e₀ : ι) (R : α → Finset ι) {L : ℕ} (t₀ : ℕ) (ω : Fin L → ι → Bool) (i : Fin L) : Finset ι :=
  (halvingBadTraces R t₀ ω i).image (pickElem e₀)

/-- Output hitting set of the multi-round randomized halving procedure. -/
noncomputable def halvingHittingSet {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (e₀ : ι) (R : α → Finset ι) (c t₀ : ℕ) (ω : Fin (halvingRounds c t₀) → ι → Bool) :
    Finset ι :=
  halvingSurvive ω (halvingRounds c t₀) ∪
    Finset.univ.biUnion (halvingRoundPatch e₀ R t₀ ω)

/-- Bernoulli inequality for products of `1 - g s` with `g s ∈ [0, 1]`. -/
private theorem one_sub_sum_le_prod_one_sub (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ s ∈ S, 0 ≤ g s ∧ g s ≤ 1) :
    1 - ∑ s ∈ S, g s ≤ ∏ s ∈ S, (1 - g s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := (hg a (Finset.mem_insert_self a s)).1
    have ha1 := (hg a (Finset.mem_insert_self a s)).2
    have hih := ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    have hsum0 : 0 ≤ ∑ x ∈ s, g x := Finset.sum_nonneg fun x hx ↦
      (hg x (Finset.mem_insert_of_mem hx)).1
    nlinarith

/-- Geometric sum identity `∑_{s < m} (3/4)^s + 4 * (3/4)^m = 4`. -/
private theorem sum_three_quarters_pow (m : ℕ) :
    (∑ s ∈ Finset.range m, (3 / 4 : ℝ) ^ s) + 4 * (3 / 4 : ℝ) ^ m = 4 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [show 4 * (3 / 4 : ℝ) ^ (k + 1) = 3 * (3 / 4 : ℝ) ^ k by ring]

/-- Geometric sum bound `∑_{s < m} (1/2)^s ≤ 2`. -/
private theorem sum_half_pow_le_two (m : ℕ) :
    ∑ s ∈ Finset.range m, (1 / 2 : ℝ) ^ s ≤ 2 := by
  have hid : (∑ s ∈ Finset.range m, (1 / 2 : ℝ) ^ s) + 2 * (1 / 2 : ℝ) ^ m = 2 := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [show 2 * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k by ring]
  have hpos : 0 ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
  linarith

/-- Bernoulli bound `(9/8)^r ≥ 1 + r/8`. -/
private theorem one_add_div_eight_le_nine_eighths_pow (r : ℕ) :
    1 + (r : ℝ) / 8 ≤ (9 / 8 : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpow : (9 / 8 : ℝ) ^ (k + 1) = (9 / 8 : ℝ) ^ k * (9 / 8) := pow_succ _ _
    nlinarith

/-- `0 ≤ halvingDelta r ≤ 1/8`. -/
private theorem halvingDelta_bounds (r : ℕ) :
    0 ≤ halvingDelta r ∧ halvingDelta r ≤ 1 / 8 := by
  unfold halvingDelta
  constructor
  · positivity
  · have hle : (3 / 4 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-- `1/2 ≤ halvingProd L i` for every `i ≤ L`. -/
private theorem half_le_halvingProd {L i : ℕ} (hi : i ≤ L) :
    (1 / 2 : ℝ) ≤ halvingProd L i := by
  unfold halvingProd
  have hbern := one_sub_sum_le_prod_one_sub (Finset.range i) (fun s ↦ halvingDelta (L - 1 - s))
    fun s _ ↦ ⟨(halvingDelta_bounds _).1, (halvingDelta_bounds _).2.trans (by norm_num)⟩
  have hsum_le : ∑ s ∈ Finset.range i, halvingDelta (L - 1 - s) ≤
      ∑ r ∈ Finset.range L, halvingDelta r := by
    have hinj : Set.InjOn (fun s ↦ L - 1 - s) (Finset.range i : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hs₁)
      have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hs₂)
      dsimp only at hEq
      omega
    have hsub : (Finset.range i).image (fun s ↦ L - 1 - s) ⊆ Finset.range L := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
      have hs' := Finset.mem_range.mp hs
      exact Finset.mem_range.mpr (by omega)
    calc ∑ s ∈ Finset.range i, halvingDelta (L - 1 - s)
        = ∑ r ∈ (Finset.range i).image (fun s ↦ L - 1 - s), halvingDelta r :=
          (Finset.sum_image fun a ha b hb h ↦ hinj ha hb h).symm
      _ ≤ ∑ r ∈ Finset.range L, halvingDelta r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ (halvingDelta_bounds r).1
  have hgeom : ∑ r ∈ Finset.range L, halvingDelta r ≤ 1 / 2 := by
    simp only [halvingDelta, ← Finset.mul_sum]
    have h := sum_three_quarters_pow L
    have hpos : 0 ≤ 4 * (3 / 4 : ℝ) ^ L := by positivity
    linarith
  linarith

/-- Recurrence `halvingThresh L t₀ (i + 1) =
halvingThresh L t₀ i * (1 - halvingDelta (L - 1 - i)) / 2`. -/
private theorem halvingThresh_succ (L t₀ i : ℕ) :
    halvingThresh L t₀ (i + 1) =
      halvingThresh L t₀ i * (1 - halvingDelta (L - 1 - i)) / 2 := by
  simp only [halvingThresh, halvingProd, Finset.prod_range_succ, pow_succ]
  ring

/-- `halvingThresh L t₀ i > 0` whenever `1 ≤ t₀` and `i ≤ L`. -/
private theorem halvingThresh_pos {L t₀ i : ℕ} (ht₀ : 1 ≤ t₀) (hi : i ≤ L) :
    0 < halvingThresh L t₀ i := by
  unfold halvingThresh
  have htpos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hprod : (0 : ℝ) < halvingProd L i := by linarith [half_le_halvingProd hi]
  positivity

/-- Deterministic hitting guarantee: for EVERY coin-flip sequence `ω`, `halvingHittingSet` hits
every range `R x` of size at least `t₀`. -/
theorem halvingHittingSet_hits {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (e₀ : ι) (R : α → Finset ι) {c t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hcov : ∀ x : α, t₀ ≤ (R x).card)
    (ω : Fin (halvingRounds c t₀) → ι → Bool) (x : α) :
    (R x ∩ halvingHittingSet e₀ R c t₀ ω).Nonempty := by
  classical
  let L := halvingRounds c t₀
  by_cases hL : (R x ∩ halvingSurvive ω L).Nonempty
  · obtain ⟨e, he⟩ := hL
    rw [Finset.mem_inter] at he
    exact ⟨e, Finset.mem_inter.mpr ⟨he.1, Finset.mem_union_left _ he.2⟩⟩
  · -- `R x ∩ survive ω L = ∅`, whereas `|R x ∩ survive ω 0| = |R x| ≥ t₀ = halvingThresh L t₀ 0`.
    let goodIdx : Finset ℕ := (Finset.range (L + 1)).filter fun i ↦
      halvingThresh L t₀ i ≤ ((R x ∩ halvingSurvive ω i).card : ℝ)
    have h0mem : 0 ∈ goodIdx := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos L), ?_⟩
      have hsurv0 : halvingSurvive ω 0 = Finset.univ := by
        ext e; simp [halvingSurvive]
      simp only [halvingThresh, halvingProd, pow_zero, div_one, Finset.range_zero,
        Finset.prod_empty, mul_one, hsurv0, Finset.inter_univ]
      exact_mod_cast hcov x
    let i := goodIdx.max' ⟨0, h0mem⟩
    have hi_mem : i ∈ goodIdx := Finset.max'_mem goodIdx ⟨0, h0mem⟩
    have hi_le : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
    have hi_ge : halvingThresh L t₀ i ≤ ((R x ∩ halvingSurvive ω i).card : ℝ) :=
      (Finset.mem_filter.mp hi_mem).2
    have hi_ne_L : i ≠ L := by
      intro hEq
      have hemp : R x ∩ halvingSurvive ω L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
      rw [hEq, hemp, Finset.card_empty, Nat.cast_zero] at hi_ge
      linarith [halvingThresh_pos (L := L) ht₀ le_rfl]
    have hi_lt : i < L := lt_of_le_of_ne hi_le hi_ne_L
    have hi1_lt : ((R x ∩ halvingSurvive ω (i + 1)).card : ℝ) < halvingThresh L t₀ (i + 1) := by
      by_contra hge
      push Not at hge
      have hmem : i + 1 ∈ goodIdx :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
      have := Finset.le_max' goodIdx (i + 1) hmem
      omega
    let iFin : Fin L := ⟨i, hi_lt⟩
    let T := R x ∩ halvingSurvive ω i
    have hTact : T ∈ halvingActiveTraces R t₀ ω iFin := by
      simp only [halvingActiveTraces, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact ⟨⟨x, rfl⟩, hi_ge⟩
    have hTfilt : T.filter (fun e ↦ ω iFin e = true) = R x ∩ halvingSurvive ω (i + 1) := by
      ext e
      simp only [T, halvingSurvive, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨heR, hpre⟩, hcur⟩
        refine ⟨heR, fun j hj ↦ ?_⟩
        by_cases hjlt : j.val < i
        · exact hpre j hjlt
        · have hjEq : j = iFin := Fin.ext (by change j.val = i; omega)
          exact hjEq ▸ hcur
      · rintro ⟨heR, hall⟩
        exact ⟨⟨heR, fun j hj ↦ hall j (by omega)⟩, hall iFin (by change i < i + 1; omega)⟩
    have hTbad : T ∈ halvingBadTraces R t₀ ω iFin := by
      simp only [halvingBadTraces, Finset.mem_filter]
      exact ⟨hTact, hTfilt.symm ▸ hi1_lt⟩
    have hTne : T.Nonempty := by
      have hpos : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (halvingThresh_pos ht₀ hi_le) hi_ge
      have hcard : 0 < T.card := by exact_mod_cast hpos
      exact Finset.card_pos.mp hcard
    have hrep_mem : pickElem e₀ T ∈ T := pickElem_mem e₀ hTne
    refine ⟨pickElem e₀ T, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hrep_mem).1, ?_⟩⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨iFin, Finset.mem_univ iFin, Finset.mem_image.mpr ⟨T, hTbad, rfl⟩⟩)

/-- Exact sum of survivor counts over all coin-flip tables:
`2 ^ k * ∑ ω : Fin k → ι → Bool, (survive ω k).card = |ι| * 2 ^ (k * |ι|)`. -/
private theorem sum_card_halvingSurvive_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (2 : ℝ) ^ k * ∑ ω : Fin k → ι → Bool, ((halvingSurvive ω k).card : ℝ) =
      (Fintype.card ι : ℝ) * (2 : ℝ) ^ (k * Fintype.card ι) := by
  classical
  have hnat : 2 ^ k * ∑ ω : Fin k → ι → Bool, (halvingSurvive ω k).card =
      Fintype.card ι * 2 ^ (k * Fintype.card ι) := by
    have hswap : ∑ ω : Fin k → ι → Bool, (halvingSurvive ω k).card =
        ∑ e : ι, (Finset.univ.filter fun ω : Fin k → ι → Bool ↦
          ∀ j : Fin k, ω j e = true).card := by
      simp only [halvingSurvive, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
      simp
    rw [hswap, Finset.mul_sum]
    have heach : ∀ e : ι,
        2 ^ k * (Finset.univ.filter fun ω : Fin k → ι → Bool ↦
          ∀ j : Fin k, ω j e = true).card = 2 ^ (k * Fintype.card ι) := by
      intro e
      let rest := Fin k → {u : ι // u ≠ e} → Bool
      let φ : (Fin k → ι → Bool) → (Fin k → Bool) × rest :=
        fun ω ↦ (fun j ↦ ω j e, fun j u ↦ ω j u.1)
      have hbij : Function.Bijective φ := by
        refine ⟨?_, ?_⟩
        · intro ω₁ ω₂ hEq
          have h1 := congrArg Prod.fst hEq
          have h2 := congrArg Prod.snd hEq
          funext j u
          by_cases hu : u = e
          · exact hu ▸ congrFun h1 j
          · exact congrFun (congrFun h2 j) ⟨u, hu⟩
        · rintro ⟨a, b⟩
          refine ⟨fun j u ↦ if h : u = e then a j else b j ⟨u, h⟩, ?_⟩
          refine Prod.ext (by funext j; simp [φ]) (by funext j u; simp [φ, u.2])
      let S := Finset.univ.filter fun ω : Fin k → ι → Bool ↦ ∀ j : Fin k, ω j e = true
      have hcard_S : S.card = Fintype.card rest := by
        refine Finset.card_bij (fun ω _ ↦ (φ ω).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro ω₁ h₁ ω₂ h₂ hEq
          have ha₁ : (φ ω₁).1 = fun _ ↦ true := funext (Finset.mem_filter.mp h₁).2
          have ha₂ : (φ ω₂).1 = fun _ ↦ true := funext (Finset.mem_filter.mp h₂).2
          exact hbij.1 (Prod.ext (ha₁.trans ha₂.symm) hEq)
        · intro b _
          obtain ⟨ω, hω⟩ := hbij.2 (fun _ ↦ true, b)
          have hωS : ω ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦
            congrFun (congrArg Prod.fst hω) j⟩
          exact ⟨ω, hωS, congrArg Prod.snd hω⟩
      have hcard_all : Fintype.card (Fin k → ι → Bool) = 2 ^ k * Fintype.card rest := by
        rw [Fintype.card_congr (Equiv.ofBijective φ hbij), Fintype.card_prod]
        simp
      have hcard_lhs : Fintype.card (Fin k → ι → Bool) = 2 ^ (k * Fintype.card ι) := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
      rw [hcard_S, ← hcard_all, hcard_lhs]
    simp [heach]
  exact_mod_cast hnat

/-- Single-trace Hoeffding tail bound at round `i` of multi-round halving. -/
private theorem card_bad_coin_flips_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c t₀ L i : ℕ} (hc : 1 ≤ c) (hi : i < L) (hL : 2 * halvingK0 c * 2 ^ L ≤ t₀)
    {T : Finset ι} (hT : halvingThresh L t₀ i ≤ (T.card : ℝ)) :
    ((Finset.univ.filter fun b : ι → Bool ↦
      ((T.filter fun e ↦ b e = true).card : ℝ) < halvingThresh L t₀ (i + 1)).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι / (16 * (c : ℝ) * (4 : ℝ) ^ (L - 1 - i)) := by
  let r := L - 1 - i
  let δ := halvingDelta r
  have hδpos : 0 < δ := by unfold δ halvingDelta; positivity
  have hT_ge : 2 * (halvingK0 c : ℝ) * (2 : ℝ) ^ r ≤ (T.card : ℝ) := by
    have ht₀_ge : 2 * (halvingK0 c : ℝ) * (2 : ℝ) ^ L ≤ (t₀ : ℝ) := by exact_mod_cast hL
    have hprod := half_le_halvingProd (L := L) (i := i) (by omega)
    have hpow_eq : (2 : ℝ) ^ L / (2 : ℝ) ^ i = 2 * (2 : ℝ) ^ r := by
      have : L = i + (r + 1) := by omega
      rw [this, pow_add, pow_succ]
      field_simp
    calc 2 * (halvingK0 c : ℝ) * (2 : ℝ) ^ r
        = (2 * (halvingK0 c : ℝ) * (2 : ℝ) ^ L / (2 : ℝ) ^ i) * (1 / 2) := by
          rw [mul_div_assoc, hpow_eq]; ring
      _ ≤ ((t₀ : ℝ) / (2 : ℝ) ^ i) * halvingProd L i := by
          gcongr
      _ = halvingThresh L t₀ i := rfl
      _ ≤ (T.card : ℝ) := hT
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by
    have hk0 : (0 : ℝ) < halvingK0 c := by unfold halvingK0; positivity
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    linarith [show (0 : ℝ) < 2 * (halvingK0 c : ℝ) * (2 : ℝ) ^ r by positivity]
  let t : ℝ := (δ / 2) * (T.card : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have hsub : (Finset.univ.filter fun b : ι → Bool ↦
      ((T.filter fun e ↦ b e = true).card : ℝ) < halvingThresh L t₀ (i + 1)) ⊆
      Finset.univ.filter fun b : ι → Bool ↦
        t ≤ ((T.filter fun e ↦ b e = false).card : ℝ) - (T.card : ℝ) / 2 := by
    intro b hb
    have hlt := (Finset.mem_filter.mp hb).2
    rw [halvingThresh_succ] at hlt
    have hδ1 : 0 ≤ 1 - δ := by linarith [(halvingDelta_bounds r).2]
    have hlt2 : ((T.filter fun e ↦ b e = true).card : ℝ) < (T.card : ℝ) * (1 - δ) / 2 := by
      have : halvingThresh L t₀ i * (1 - δ) / 2 ≤ (T.card : ℝ) * (1 - δ) / 2 := by gcongr
      linarith
    have hpart : (T.filter fun e ↦ b e = true).card + (T.filter fun e ↦ b e = false).card =
        T.card := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      calc ∑ e ∈ T, ((if b e = true then 1 else 0) + (if b e = false then 1 else 0))
          = ∑ _e ∈ T, 1 := Finset.sum_congr rfl fun e _ ↦ by cases b e <;> simp
        _ = T.card := by simp
    have hpartR : ((T.filter fun e ↦ b e = true).card : ℝ) +
        ((T.filter fun e ↦ b e = false).card : ℝ) = (T.card : ℝ) := by exact_mod_cast hpart
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
    dsimp only [t]
    linarith
  have hhoeff := Cslib.BitString.card_filter_le_card_filter_sub_half_le T false ht0
  have hexp_arg : (Nat.clog 2 (c + 2) + 4 + 2 * r : ℕ) ≤ 2 * t ^ 2 / (T.card : ℝ) := by
    have h2t : 2 * t ^ 2 / (T.card : ℝ) = δ ^ 2 * (T.card : ℝ) / 2 := by
      dsimp only [t]; field_simp
    rw [h2t]
    have hδsq : δ ^ 2 = (1 / 64 : ℝ) * (9 / 16 : ℝ) ^ r := by
      unfold δ halvingDelta
      rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]
      norm_num
    have hprod_pow : (9 / 16 : ℝ) ^ r * (2 : ℝ) ^ r = (9 / 8 : ℝ) ^ r := by
      rw [← mul_pow]; norm_num
    have hbern := one_add_div_eight_le_nine_eighths_pow r
    have hK0_eq : (halvingK0 c : ℝ) = 1024 * ((Nat.clog 2 (c + 2) : ℝ) + 2) := by
      unfold halvingK0; push_cast; ring
    have hclog0 : (0 : ℝ) ≤ Nat.clog 2 (c + 2) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    calc ((Nat.clog 2 (c + 2) + 4 + 2 * r : ℕ) : ℝ)
        = (Nat.clog 2 (c + 2) : ℝ) + 4 + 2 * (r : ℝ) := by push_cast; ring
      _ ≤ 16 * ((Nat.clog 2 (c + 2) : ℝ) + 2) * (1 + (r : ℝ) / 8) := by nlinarith
      _ ≤ 16 * ((Nat.clog 2 (c + 2) : ℝ) + 2) * (9 / 8 : ℝ) ^ r := by gcongr
      _ = ((halvingK0 c : ℝ) / 64) * ((9 / 16 : ℝ) ^ r * (2 : ℝ) ^ r) := by
          rw [hK0_eq, hprod_pow]; ring
      _ = δ ^ 2 * (2 * (halvingK0 c : ℝ) * (2 : ℝ) ^ r) / 2 := by rw [hδsq]; ring
      _ ≤ δ ^ 2 * (T.card : ℝ) / 2 := by gcongr
  have hexp_le : Real.exp (-(2 * t ^ 2 / (T.card : ℝ))) ≤
      1 / (16 * (c : ℝ) * (4 : ℝ) ^ r) := by
    let E := Nat.clog 2 (c + 2) + 4 + 2 * r
    have h2_le_exp : (2 : ℝ) ^ E ≤ Real.exp (2 * t ^ 2 / (T.card : ℝ)) := by
      calc (2 : ℝ) ^ E ≤ (Real.exp 1) ^ E :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) E
        _ = Real.exp (E : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ Real.exp (2 * t ^ 2 / (T.card : ℝ)) := Real.exp_le_exp.mpr hexp_arg
    have hdenom : 16 * (c : ℝ) * (4 : ℝ) ^ r ≤ (2 : ℝ) ^ E := by
      have hclog : c + 2 ≤ 2 ^ Nat.clog 2 (c + 2) := Nat.le_pow_clog (by norm_num) (c + 2)
      have hclogR : (c : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (c + 2) := by
        have : (c + 2 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (c + 2) := by exact_mod_cast hclog
        linarith
      have h4eq : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      calc 16 * (c : ℝ) * (4 : ℝ) ^ r
          ≤ 16 * (2 : ℝ) ^ Nat.clog 2 (c + 2) * (2 : ℝ) ^ (2 * r) := by rw [h4eq]; gcongr
        _ = (2 : ℝ) ^ (Nat.clog 2 (c + 2) + 4 + 2 * r) := by
            rw [pow_add, pow_add]; norm_num; ring
    have hpos_d : (0 : ℝ) < 16 * (c : ℝ) * (4 : ℝ) ^ r := by
      have : (0 : ℝ) < c := by exact_mod_cast hc
      positivity
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hpos_d (hdenom.trans h2_le_exp)
  calc ((Finset.univ.filter fun b : ι → Bool ↦
          ((T.filter fun e ↦ b e = true).card : ℝ) < halvingThresh L t₀ (i + 1)).card : ℝ)
      ≤ ((Finset.univ.filter fun b : ι → Bool ↦
          t ≤ ((T.filter fun e ↦ b e = false).card : ℝ) - (T.card : ℝ) / 2).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (2 : ℝ) ^ Fintype.card ι * Real.exp (-(2 * t ^ 2 / (T.card : ℝ))) := hhoeff
    _ ≤ (2 : ℝ) ^ Fintype.card ι * (1 / (16 * (c : ℝ) * (4 : ℝ) ^ r)) := by gcongr
    _ = (2 : ℝ) ^ Fintype.card ι / (16 * (c : ℝ) * (4 : ℝ) ^ r) := by ring

/-- Exact expectation upper bound for surviving elements plus bad active traces over uniform coin
flips `ω : Fin (halvingRounds c t₀) → ι → Bool`:
`E_ω[|halvingSurvive ω L| + ∑_i |halvingBadTraces R t₀ ω i|] ≤ 5 · K₀(c) · |ι| / t₀`. -/
theorem sum_card_halvingSurvive_add_badTraces_le {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] (R : α → Finset ι) {c t₀ : ℕ} (hc : 1 ≤ c) (ht₀ : 1 ≤ t₀)
    (htrace : ∀ Y : Finset ι, Y.Nonempty →
      ((Finset.univ : Finset α).image fun x ↦ R x ∩ Y).card ≤ c * Y.card) :
    ∑ ω : Fin (halvingRounds c t₀) → ι → Bool,
        (((halvingSurvive ω (halvingRounds c t₀)).card +
          ∑ i : Fin (halvingRounds c t₀), (halvingBadTraces R t₀ ω i).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (halvingRounds c t₀ * Fintype.card ι) *
        (5 * (halvingK0 c : ℝ) * ((Fintype.card ι : ℝ) / (t₀ : ℝ))) := by
  classical
  let L := halvingRounds c t₀
  let K0 := halvingK0 c
  let N := Fintype.card ι
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  by_cases hsmall : t₀ < 4 * K0
  · -- Zero halving rounds (`L = 0`): `survive ω 0` has size `≤ N ≤ 5 K0 * (N / t₀)`.
    have hL0 : L = 0 := by simp [L, halvingRounds, K0, hsmall]
    have hcard_le : ∀ ω : Fin L → ι → Bool,
        (((halvingSurvive ω L).card + ∑ i : Fin L, (halvingBadTraces R t₀ ω i).card : ℕ) : ℝ) ≤
          N := fun ω ↦ by
      have hsum0 : ∑ i : Fin L, (halvingBadTraces R t₀ ω i).card = 0 :=
        Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by omega)
      rw [hsum0, Nat.add_zero]
      exact_mod_cast Finset.card_le_univ (halvingSurvive ω L)
    have hbase : (N : ℝ) ≤ 5 * (K0 : ℝ) * ((N : ℝ) / (t₀ : ℝ)) := by
      have ht_le : (t₀ : ℝ) ≤ 4 * (K0 : ℝ) := by exact_mod_cast hsmall.le
      rw [mul_div_assoc', le_div_iff₀ ht₀_pos]
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hK0 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg K0
      nlinarith
    have hcard_dom : Fintype.card (Fin L → ι → Bool) = 1 := by simp [hL0]
    calc ∑ ω : Fin L → ι → Bool,
            (((halvingSurvive ω L).card + ∑ i : Fin L, (halvingBadTraces R t₀ ω i).card : ℕ) : ℝ)
        ≤ ∑ _ω : Fin L → ι → Bool, (N : ℝ) := Finset.sum_le_sum fun ω _ ↦ hcard_le ω
      _ = (Fintype.card (Fin L → ι → Bool) : ℝ) * (N : ℝ) := by simp
      _ = (N : ℝ) := by rw [hcard_dom]; simp
      _ ≤ 5 * (K0 : ℝ) * ((N : ℝ) / (t₀ : ℝ)) := hbase
      _ = (2 : ℝ) ^ (L * N) * (5 * (K0 : ℝ) * ((N : ℝ) / (t₀ : ℝ))) := by rw [hL0]; simp
  · -- Positive number of halving rounds: `2 K0 · 2^L ≤ t₀ < 4 K0 · 2^L`.
    have hge : 4 * K0 ≤ t₀ := Nat.le_of_not_lt hsmall
    have hK0_pos : 0 < K0 := by unfold K0 halvingK0; positivity
    have hq_ge : 2 ≤ t₀ / (2 * K0) := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have hL_eq : L = Nat.log 2 (t₀ / (2 * K0)) := by simp [L, halvingRounds, K0, hsmall]
    have h2L_le : 2 * K0 * 2 ^ L ≤ t₀ := by
      have h1 : 2 ^ L ≤ t₀ / (2 * K0) := by rw [hL_eq]; exact Nat.pow_log_le_self 2 (by omega)
      calc 2 * K0 * 2 ^ L ≤ 2 * K0 * (t₀ / (2 * K0)) := Nat.mul_le_mul_left _ h1
        _ ≤ t₀ := Nat.mul_div_le t₀ (2 * K0)
    have ht₀_lt : t₀ < 4 * K0 * 2 ^ L := by
      have h1 : t₀ / (2 * K0) < 2 ^ (L + 1) := by
        rw [hL_eq]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : t₀ < 2 * K0 * 2 ^ (L + 1) := by
        have := (Nat.div_lt_iff_lt_mul (show 0 < 2 * K0 by omega)).mp h1
        linarith
      have : 2 * K0 * 2 ^ (L + 1) = 4 * K0 * 2 ^ L := by ring
      omega
    -- Step 1: Split sum into `survive ω L` and `∑ i, badTraces ω i`.
    have hsplit : ∑ ω : Fin L → ι → Bool,
          (((halvingSurvive ω L).card + ∑ i : Fin L, (halvingBadTraces R t₀ ω i).card : ℕ) : ℝ) =
        (∑ ω : Fin L → ι → Bool, ((halvingSurvive ω L).card : ℝ)) +
        ∑ i : Fin L, ∑ ω : Fin L → ι → Bool, ((halvingBadTraces R t₀ ω i).card : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_sum, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
    -- Step 2: Bound the final survivor sum `∑ ω, |survive ω L| = 2^(L * N) * (N / 2^L)`.
    have hterm_last : ∑ ω : Fin L → ι → Bool, ((halvingSurvive ω L).card : ℝ) =
        (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) := by
      have h := sum_card_halvingSurvive_eq (ι := ι) L
      have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      field_simp at h ⊢
      linarith
    -- Step 3: For each round `i : Fin L`, factor `ω` into `(ω_pre, ω_cur, ω_post)` and apply
    -- `card_bad_coin_flips_le`!
    have hterm_round : ∀ i : Fin L,
        ∑ ω : Fin L → ι → Bool, ((halvingBadTraces R t₀ ω i).card : ℝ) ≤
          (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) *
            ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (L - 1 - i.val)) := by
      intro i
      let Pre := Fin i.val → ι → Bool
      let Post := {j : Fin L // i.val < j.val} → ι → Bool
      let splitEquiv : (Fin L → ι → Bool) ≃ Pre × (ι → Bool) × Post :=
        { toFun := fun ω ↦
            (fun j ↦ ω ⟨j.val, lt_trans j.2 i.2⟩, ω i, fun j ↦ ω j.1)
          invFun := fun ⟨ωp, ωc, ωq⟩ j ↦
            if hlt : j.val < i.val then ωp ⟨j.val, hlt⟩
            else if heq : j.val = i.val then ωc
            else ωq ⟨j, by omega⟩
          left_inv := fun ω ↦ by
            funext j
            by_cases hlt : j.val < i.val
            · simp only [hlt, ↓reduceDIte]
            · by_cases heq : j.val = i.val
              · have hij : j = i := Fin.ext heq
                subst hij
                simp
              · simp only [hlt, heq, ↓reduceDIte]
          right_inv := fun ⟨ωp, ωc, ωq⟩ ↦ by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · funext j; simp [j.2]
            · simp
            · funext j
              have hgt : i.val < j.1.val := j.2
              have h1 : ¬ j.1.val < i.val := by omega
              have h2 : ¬ j.1.val = i.val := by omega
              simp [h1, h2] }
      have hsurv_eq : ∀ (ωp : Pre) (ωc : ι → Bool) (ωq : Post),
          halvingSurvive (splitEquiv.symm (ωp, ωc, ωq)) i.val = halvingSurvive ωp i.val := by
        intro ωp ωc ωq
        ext e
        simp only [halvingSurvive, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h j _
          have h1 := h ⟨j.val, lt_trans j.2 i.2⟩ j.2
          simp only [splitEquiv, Equiv.coe_fn_symm_mk, j.2, ↓reduceDIte] at h1
          exact h1
        · intro h j hj
          have h1 := h ⟨j.val, hj⟩ hj
          simp only [splitEquiv, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]
          exact h1
      -- Active traces depend only on `ωp`.
      let actPre (ωp : Pre) : Finset (Finset ι) :=
        ((Finset.univ : Finset α).image fun x ↦ R x ∩ halvingSurvive ωp i.val).filter fun T ↦
          halvingThresh L t₀ i.val ≤ (T.card : ℝ)
      have hact_eq : ∀ (ωp : Pre) (ωc : ι → Bool) (ωq : Post),
          halvingActiveTraces R t₀ (splitEquiv.symm (ωp, ωc, ωq)) i = actPre ωp := by
        intro ωp ωc ωq
        simp only [halvingActiveTraces, actPre, hsurv_eq]
      have hcur_eq : ∀ (ωp : Pre) (ωc : ι → Bool) (ωq : Post),
          splitEquiv.symm (ωp, ωc, ωq) i = ωc := by
        intro ωp ωc ωq; simp [splitEquiv]
      have hpatch_le : ∀ (ωp : Pre) (ωc : ι → Bool) (ωq : Post),
          ((halvingBadTraces R t₀ (splitEquiv.symm (ωp, ωc, ωq)) i).card : ℝ) ≤
            ((actPre ωp).filter fun T ↦
              ((T.filter fun e ↦ ωc e = true).card : ℝ) < halvingThresh L t₀ (i.val + 1)).card := by
        intro ωp ωc ωq
        simp only [halvingBadTraces, hact_eq, hcur_eq]
        exact le_rfl
      -- Inner sum over `ωc : ι → Bool` for fixed `ωp`.
      have hinner : ∀ ωp : Pre,
          ∑ ωc : ι → Bool, (((actPre ωp).filter fun T ↦
              ((T.filter fun e ↦ ωc e = true).card : ℝ) <
                halvingThresh L t₀ (i.val + 1)).card : ℝ) ≤
            ((2 : ℝ) ^ N / (16 * (4 : ℝ) ^ (L - 1 - i.val))) *
              ((halvingSurvive ωp i.val).card : ℝ) := by
        intro ωp
        have hswap : ∑ ωc : ι → Bool, (((actPre ωp).filter fun T ↦
              ((T.filter fun e ↦ ωc e = true).card : ℝ) <
                halvingThresh L t₀ (i.val + 1)).card : ℝ) =
            ∑ T ∈ actPre ωp, ((Finset.univ.filter fun ωc : ι → Bool ↦
              ((T.filter fun e ↦ ωc e = true).card : ℝ) <
                halvingThresh L t₀ (i.val + 1)).card : ℝ) := by
          simp only [Finset.card_filter, Nat.cast_sum]
          rw [Finset.sum_comm]
        rw [hswap]
        have hact_card : ((actPre ωp).card : ℝ) ≤
          (c : ℝ) * ((halvingSurvive ωp i.val).card : ℝ) := by
          by_cases hY : (halvingSurvive ωp i.val).Nonempty
          · exact_mod_cast (Finset.card_filter_le _ _).trans (htrace _ hY)
          · have hY0 : halvingSurvive ωp i.val = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
            have hact0 : actPre ωp = ∅ := by
              ext T
              simp only [actPre, hY0, Finset.inter_empty, Finset.mem_filter, Finset.mem_image,
                Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨⟨_, rfl⟩, hge⟩
              simp only [Finset.card_empty, Nat.cast_zero] at hge
              linarith [halvingThresh_pos (L := L) ht₀ (Nat.le_of_lt i.2)]
            simp [hact0, hY0]
        calc ∑ T ∈ actPre ωp, ((Finset.univ.filter fun ωc : ι → Bool ↦
                ((T.filter fun e ↦ ωc e = true).card : ℝ) <
                  halvingThresh L t₀ (i.val + 1)).card : ℝ)
            ≤ ∑ _T ∈ actPre ωp,
                ((2 : ℝ) ^ N / (16 * (c : ℝ) * (4 : ℝ) ^ (L - 1 - i.val))) :=
              Finset.sum_le_sum fun T hT ↦
                card_bad_coin_flips_le hc i.2 h2L_le (Finset.mem_filter.mp hT).2
          _ = ((actPre ωp).card : ℝ) *
                ((2 : ℝ) ^ N / (16 * (c : ℝ) * (4 : ℝ) ^ (L - 1 - i.val))) := by simp
          _ ≤ ((c : ℝ) * ((halvingSurvive ωp i.val).card : ℝ)) *
                ((2 : ℝ) ^ N / (16 * (c : ℝ) * (4 : ℝ) ^ (L - 1 - i.val))) := by gcongr
          _ = ((2 : ℝ) ^ N / (16 * (4 : ℝ) ^ (L - 1 - i.val))) *
                ((halvingSurvive ωp i.val).card : ℝ) := by
              have hcpos : (c : ℝ) ≠ 0 := by positivity
              field_simp
      -- Combine sums over `ωp, ωc, ωq` via `splitEquiv`.
      have hcard_post : Fintype.card Post = 2 ^ ((L - 1 - i.val) * N) := by
        have hsub_card : Fintype.card {j : Fin L // i.val < j.val} = L - 1 - i.val := by
          rw [Fintype.card_subtype]
          have hfilt : (Finset.univ.filter fun j : Fin L ↦ i.val < j.val) =
              ((Finset.range (L - 1 - i.val)).attach.image fun ⟨k, hk⟩ ↦
                (⟨i.val + 1 + k, by have := Finset.mem_range.mp hk; omega⟩ : Fin L)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hgt
              refine ⟨j.val - (i.val + 1), by omega, Fin.ext (by dsimp; omega)⟩
            · rintro ⟨k, hk, rfl⟩; dsimp; omega
          rw [hfilt, Finset.card_image_of_injective]
          · simp
          · intro ⟨a, ha⟩ ⟨b, hb⟩ hEq
            have hval : i.val + 1 + a = i.val + 1 + b := congrArg Fin.val hEq
            exact Subtype.ext (Nat.add_left_cancel hval)
        simp only [Post, Fintype.card_fun, Fintype.card_bool, hsub_card, N, ← pow_mul]
        rw [mul_comm]
      have hsurv_i : ∑ ωp : Pre, ((halvingSurvive ωp i.val).card : ℝ) =
          (2 : ℝ) ^ (i.val * N) * ((N : ℝ) / (2 : ℝ) ^ i.val) := by
        have h := sum_card_halvingSurvive_eq (ι := ι) i.val
        have h2i : (0 : ℝ) < (2 : ℝ) ^ i.val := by positivity
        field_simp at h ⊢
        linarith
      rw [← Equiv.sum_comp splitEquiv.symm]
      simp only [Fintype.sum_prod_type]
      calc ∑ ωp : Pre, ∑ ωc : ι → Bool, ∑ ωq : Post,
            ((halvingBadTraces R t₀ (splitEquiv.symm (ωp, ωc, ωq)) i).card : ℝ)
          ≤ ∑ ωp : Pre, ∑ ωc : ι → Bool, ∑ _ωq : Post,
              (((actPre ωp).filter fun T ↦
                ((T.filter fun e ↦ ωc e = true).card : ℝ) <
                  halvingThresh L t₀ (i.val + 1)).card : ℝ) :=
            Finset.sum_le_sum fun ωp _ ↦ Finset.sum_le_sum fun ωc _ ↦
              Finset.sum_le_sum fun ωq _ ↦ hpatch_le ωp ωc ωq
        _ = (Fintype.card Post : ℝ) * ∑ ωp : Pre, ∑ ωc : ι → Bool,
              (((actPre ωp).filter fun T ↦
                ((T.filter fun e ↦ ωc e = true).card : ℝ) <
                  halvingThresh L t₀ (i.val + 1)).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ωp _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ωc _ ↦ ?_
            simp [mul_comm]
        _ ≤ (Fintype.card Post : ℝ) * ∑ ωp : Pre,
              (((2 : ℝ) ^ N / (16 * (4 : ℝ) ^ (L - 1 - i.val))) *
                ((halvingSurvive ωp i.val).card : ℝ)) := by
            gcongr with ωp
            exact hinner ωp
        _ = (2 : ℝ) ^ ((L - 1 - i.val) * N) *
              ((2 : ℝ) ^ N / (16 * (4 : ℝ) ^ (L - 1 - i.val))) *
              ((2 : ℝ) ^ (i.val * N) * ((N : ℝ) / (2 : ℝ) ^ i.val)) := by
            rw [← Finset.mul_sum, hsurv_i, hcard_post]
            push_cast
            ring
        _ = (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) *
              ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (L - 1 - i.val)) := by
            have hLN : (L - 1 - i.val) * N + N + i.val * N = L * N := by
              have : L = (L - 1 - i.val) + 1 + i.val := by omega
              calc (L - 1 - i.val) * N + N + i.val * N
                  = ((L - 1 - i.val) + 1 + i.val) * N := by ring
                _ = L * N := by rw [← this]
            have hpowN : (2 : ℝ) ^ ((L - 1 - i.val) * N) * (2 : ℝ) ^ N * (2 : ℝ) ^ (i.val * N) =
                (2 : ℝ) ^ (L * N) := by
              rw [← pow_add, ← pow_add, hLN]
            have hpowL : (2 : ℝ) ^ i.val * (4 : ℝ) ^ (L - 1 - i.val) =
                (2 : ℝ) ^ L * (2 : ℝ) ^ (L - 1 - i.val) / 2 := by
              have h4 : (4 : ℝ) ^ (L - 1 - i.val) =
                  (2 : ℝ) ^ (L - 1 - i.val) * (2 : ℝ) ^ (L - 1 - i.val) := by
                rw [← mul_pow]; norm_num
              have hL1 : i.val + (L - 1 - i.val) + 1 = L := by omega
              rw [h4]
              have h2L : (2 : ℝ) ^ L = (2 : ℝ) ^ i.val * (2 : ℝ) ^ (L - 1 - i.val) * 2 := by
                rw [← pow_add, ← pow_succ, hL1]
              rw [h2L]; ring
            have hinv : (1 / 2 : ℝ) ^ (L - 1 - i.val) = 1 / (2 : ℝ) ^ (L - 1 - i.val) := by
              rw [one_div_pow]
            rw [hinv]
            have hpos1 : (0 : ℝ) < (2 : ℝ) ^ i.val := by positivity
            have hpos2 : (0 : ℝ) < (4 : ℝ) ^ (L - 1 - i.val) := by positivity
            have hpos3 : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
            have hpos4 : (0 : ℝ) < (2 : ℝ) ^ (L - 1 - i.val) := by positivity
            calc (2 : ℝ) ^ ((L - 1 - i.val) * N) *
                  ((2 : ℝ) ^ N / (16 * (4 : ℝ) ^ (L - 1 - i.val))) *
                  ((2 : ℝ) ^ (i.val * N) * ((N : ℝ) / (2 : ℝ) ^ i.val))
                = ((2 : ℝ) ^ ((L - 1 - i.val) * N) * (2 : ℝ) ^ N * (2 : ℝ) ^ (i.val * N)) *
                    (N : ℝ) / (16 * ((2 : ℝ) ^ i.val * (4 : ℝ) ^ (L - 1 - i.val))) := by ring
              _ = (2 : ℝ) ^ (L * N) * (N : ℝ) /
                    (16 * ((2 : ℝ) ^ L * (2 : ℝ) ^ (L - 1 - i.val) / 2)) := by
                  rw [hpowN, hpowL]
              _ = (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) *
                    ((1 / 8 : ℝ) * (1 / (2 : ℝ) ^ (L - 1 - i.val))) := by ring
    -- Step 4: Sum over `i : Fin L` and combine with `hterm_last` and `t₀ < 4 K0 · 2^L`!
    have hsum_rounds : ∑ i : Fin L,
        ∑ ω : Fin L → ι → Bool, ((halvingBadTraces R t₀ ω i).card : ℝ) ≤
        (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) * (1 / 4 : ℝ) := by
      have hgeom_fin : ∑ i : Fin L, (1 / 2 : ℝ) ^ (L - 1 - i.val) ≤ 2 := by
        have heq : ∑ i : Fin L, (1 / 2 : ℝ) ^ (L - 1 - i.val) =
            ∑ r ∈ Finset.range L, (1 / 2 : ℝ) ^ r := by
          refine Finset.sum_bij (fun i _ ↦ L - 1 - i.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro i _; exact Finset.mem_range.mpr (by omega)
          · intro i₁ _ i₂ _ hEq; exact Fin.ext (by omega)
          · intro r hr
            have hr' := Finset.mem_range.mp hr
            exact ⟨⟨L - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        rw [heq]
        exact sum_half_pow_le_two L
      calc ∑ i : Fin L, ∑ ω : Fin L → ι → Bool, ((halvingBadTraces R t₀ ω i).card : ℝ)
          ≤ ∑ i : Fin L, ((2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) *
              ((1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (L - 1 - i.val))) :=
            Finset.sum_le_sum fun i _ ↦ hterm_round i
        _ = (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) * (1 / 8) *
              ∑ i : Fin L, (1 / 2 : ℝ) ^ (L - 1 - i.val) := by
            simp only [Finset.mul_sum, mul_assoc]
        _ ≤ (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) * (1 / 8) * 2 := by gcongr
        _ = (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) * (1 / 4) := by ring
    have h4K0 : (N : ℝ) / (2 : ℝ) ^ L ≤ 4 * (K0 : ℝ) * ((N : ℝ) / (t₀ : ℝ)) := by
      have ht_le : (t₀ : ℝ) ≤ 4 * (K0 : ℝ) * (2 : ℝ) ^ L := by exact_mod_cast ht₀_lt.le
      have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      rw [div_le_iff₀ h2L]
      calc (N : ℝ) = (N : ℝ) * ((t₀ : ℝ) / (t₀ : ℝ)) := by field_simp
        _ ≤ (N : ℝ) * ((4 * (K0 : ℝ) * (2 : ℝ) ^ L) / (t₀ : ℝ)) := by gcongr
        _ = 4 * (K0 : ℝ) * ((N : ℝ) / (t₀ : ℝ)) * (2 : ℝ) ^ L := by ring
    calc ∑ ω : Fin L → ι → Bool,
            (((halvingSurvive ω L).card + ∑ i : Fin L, (halvingBadTraces R t₀ ω i).card : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) +
            (2 : ℝ) ^ (L * N) * ((N : ℝ) / (2 : ℝ) ^ L) * (1 / 4) := by
          linarith [hsplit, hterm_last, hsum_rounds]
      _ = (2 : ℝ) ^ (L * N) * ((5 / 4 : ℝ) * ((N : ℝ) / (2 : ℝ) ^ L)) := by ring
      _ ≤ (2 : ℝ) ^ (L * N) * ((5 / 4 : ℝ) * (4 * (K0 : ℝ) * ((N : ℝ) / (t₀ : ℝ)))) := by gcongr
      _ = (2 : ℝ) ^ (L * N) * (5 * (K0 : ℝ) * ((N : ℝ) / (t₀ : ℝ))) := by ring

/-- Exact expectation upper bound for `halvingHittingSet` over uniform coin flips
`ω : Fin (halvingRounds c t₀) → ι → Bool`:
`E_ω[|halvingHittingSet ω|] ≤ 5 · K₀(c) · |ι| / t₀`. -/
theorem sum_card_halvingHittingSet_le {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (e₀ : ι) (R : α → Finset ι) {c t₀ : ℕ} (hc : 1 ≤ c) (ht₀ : 1 ≤ t₀)
    (htrace : ∀ Y : Finset ι, Y.Nonempty →
      ((Finset.univ : Finset α).image fun x ↦ R x ∩ Y).card ≤ c * Y.card) :
    ∑ ω : Fin (halvingRounds c t₀) → ι → Bool, ((halvingHittingSet e₀ R c t₀ ω).card : ℝ) ≤
      (2 : ℝ) ^ (halvingRounds c t₀ * Fintype.card ι) *
        (5 * (halvingK0 c : ℝ) * ((Fintype.card ι : ℝ) / (t₀ : ℝ))) := by
  classical
  refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans
    (sum_card_halvingSurvive_add_badTraces_le R hc ht₀ htrace)
  have hnat : (halvingHittingSet e₀ R c t₀ ω).card ≤
      (halvingSurvive ω (halvingRounds c t₀)).card +
        ∑ i : Fin (halvingRounds c t₀), (halvingBadTraces R t₀ ω i).card := by
    calc (halvingHittingSet e₀ R c t₀ ω).card
        ≤ (halvingSurvive ω (halvingRounds c t₀)).card +
            (Finset.univ.biUnion (halvingRoundPatch e₀ R t₀ ω)).card := Finset.card_union_le _ _
      _ ≤ (halvingSurvive ω (halvingRounds c t₀)).card +
            ∑ i : Fin (halvingRounds c t₀), (halvingRoundPatch e₀ R t₀ ω i).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (halvingSurvive ω (halvingRounds c t₀)).card +
            ∑ i : Fin (halvingRounds c t₀), (halvingBadTraces R t₀ ω i).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ Finset.card_image_le) _
  exact_mod_cast hnat

/-- Deterministic hitting-set existence corollary by averaging over `ω`. -/
theorem exists_hittingSet_of_linear_trace {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (R : α → Finset ι) {c t₀ : ℕ} (hc : 1 ≤ c) (ht₀ : 1 ≤ t₀)
    (hcov : ∀ x : α, t₀ ≤ (R x).card)
    (htrace : ∀ Y : Finset ι, Y.Nonempty →
      ((Finset.univ : Finset α).image fun x ↦ R x ∩ Y).card ≤ c * Y.card) :
    ∃ H : Finset ι, (∀ x : α, (R x ∩ H).Nonempty) ∧
      (H.card : ℝ) ≤ 5 * (halvingK0 c : ℝ) * ((Fintype.card ι : ℝ) / (t₀ : ℝ)) := by
  obtain ⟨e₀⟩ := ‹Nonempty ι›
  let L := halvingRounds c t₀
  let B := 5 * (halvingK0 c : ℝ) * ((Fintype.card ι : ℝ) / (t₀ : ℝ))
  have hsum := sum_card_halvingHittingSet_le e₀ R hc ht₀ htrace
  have hex : ∃ ω : Fin L → ι → Bool, ((halvingHittingSet e₀ R c t₀ ω).card : ℝ) ≤ B := by
    by_contra hall
    push Not at hall
    have hgt : (2 : ℝ) ^ (L * Fintype.card ι) * B <
        ∑ ω : Fin L → ι → Bool, ((halvingHittingSet e₀ R c t₀ ω).card : ℝ) := by
      have hcard : (Fintype.card (Fin L → ι → Bool) : ℝ) = (2 : ℝ) ^ (L * Fintype.card ι) := by
        simp [pow_mul, mul_comm]
      calc (2 : ℝ) ^ (L * Fintype.card ι) * B
          = ∑ _ω : Fin L → ι → Bool, B := by rw [← hcard]; simp
        _ < ∑ ω : Fin L → ι → Bool, ((halvingHittingSet e₀ R c t₀ ω).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ ↦ hall ω
    linarith
  obtain ⟨ω, hω⟩ := hex
  exact ⟨halvingHittingSet e₀ R c t₀ ω, halvingHittingSet_hits e₀ R ht₀ hcov ω, hω⟩

end Halving

/-! ### 2. Dominating-Set Integrality Gaps (Theorems 2.6 and 2.7, `main.tex:397-408`) -/

section IntegralityGaps

variable {V : Type*}

/-- Core integrality-gap reduction from a rational optimal fractional dominating set to
`exists_hittingSet_of_linear_trace` for any closed-neighborhood linear trace bound `c`. -/
theorem dominationNum_le_of_closed_trace_bound [Fintype V] (G : SimpleGraph V) {c : ℕ}
    (hc : 1 ≤ c)
    (htrace : ∀ A : Finset V, A.Nonempty → (closedNeighborhoodTrace G A).card ≤ c * A.card) :
    (dominationNum G : ℝ) ≤ 5 * (halvingK0 c : ℝ) * fracDomNum G := by
  classical
  by_cases hV : IsEmpty V
  · have hD0 : dominationNum G = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (dominationNum_le_card (D := ∅) ?_).trans (by simp)
      rw [SimpleGraph.isDominatingSet_iff]
      intro v; exact False.elim (hV.false v)
    rw [hD0, Nat.cast_zero]
    have hK0 : (0 : ℝ) ≤ halvingK0 c := Nat.cast_nonneg _
    have hfd : 0 ≤ fracDomNum G := by
      rw [fracDomNum_eq_fracDist2IndepNum]; exact fracDist2IndepNum_nonneg G
    positivity
  have : Nonempty V := not_isEmpty_iff.mp hV
  obtain ⟨_, y, _, _, _, _, hy0, hy1, _, hysum, _, hyval, _⟩ :=
    exists_rat_opt_fracDist2Indep_and_fracDom G
  -- Clear denominators of the rational optimal fractional dominating set `y : V → ℚ`.
  let D : ℕ := ∏ v : V, (y v).den
  have hDpos : 0 < D := Finset.prod_pos fun v _ ↦ (y v).pos
  let mult : V → ℕ := fun v ↦ (y v).num.toNat * (D / (y v).den)
  have hmult_eq : ∀ v : V, (mult v : ℝ) = (D : ℝ) * (y v : ℝ) := by
    intro v
    have hdvd : (y v).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have hnum_nn : 0 ≤ (y v).num := Rat.num_nonneg.mpr (hy0 v)
    have hmul_den : ((y v).num : ℝ) = (y v : ℝ) * ((y v).den : ℝ) := by
      have hq : (y v : ℝ) = ((y v).num : ℝ) / ((y v).den : ℝ) := Rat.cast_def (y v)
      have hden0 : ((y v).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (y v).den_nz
      rw [hq, div_mul_cancel₀ _ hden0]
    have htoNat : ((y v).num.toNat : ℝ) = ((y v).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nn
    have hdiv : ((D / (y v).den : ℕ) : ℝ) * ((y v).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc (mult v : ℝ) = ((y v).num.toNat : ℝ) * ((D / (y v).den : ℕ) : ℝ) := by
          simp [mult]
      _ = ((y v : ℝ) * ((y v).den : ℝ)) * ((D / (y v).den : ℕ) : ℝ) := by rw [htoNat, hmul_den]
      _ = (y v : ℝ) * (((D / (y v).den : ℕ) : ℝ) * ((y v).den : ℝ)) := by ring
      _ = (D : ℝ) * (y v : ℝ) := by rw [hdiv]; ring
  let ι := Σ v : V, Fin (mult v)
  let R : V → Finset ι := fun x ↦ Finset.univ.filter fun p : ι ↦ p.1 ∈ closedNeighborFinset G x
  have hR_card : ∀ x : V, D ≤ (R x).card := by
    intro x
    have hsum_mult : (R x).card = ∑ v ∈ closedNeighborFinset G x, mult v := by
      have hbij : (R x).card =
        (closedNeighborFinset G x).sum fun v ↦ (Finset.univ : Finset (Fin (mult v))).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_
        · intro p hp
          exact Finset.mem_sigma.mpr ⟨(Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩
        · intro p hp
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp hp).1⟩, rfl⟩
      simpa using hbij
    have hgeR : (D : ℝ) ≤ ((R x).card : ℝ) := by
      rw [hsum_mult, Nat.cast_sum]
      simp_rw [hmult_eq]
      rw [← Finset.mul_sum]
      have h1R : (1 : ℝ) ≤ ∑ v ∈ closedNeighborFinset G x, (y v : ℝ) := by
        have h1q := hysum x
        have hcast : ((∑ v ∈ closedNeighborFinset G x, y v : ℚ) : ℝ) =
            ∑ v ∈ closedNeighborFinset G x, (y v : ℝ) := map_sum (Rat.castHom ℝ) _ _
        rw [← hcast]
        exact_mod_cast h1q
      nlinarith [show (0 : ℝ) < D by exact_mod_cast hDpos]
    exact_mod_cast hgeR
  have hι_ne : Nonempty ι := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hpos : 0 < (R v₀).card := lt_of_lt_of_le hDpos (hR_card v₀)
    obtain ⟨p, _⟩ := Finset.card_pos.mp hpos
    exact ⟨p⟩
  have hι_card : (Fintype.card ι : ℝ) = (D : ℝ) * fracDomNum G := by
    have hcard : Fintype.card ι = ∑ v : V, mult v := by simp [ι]
    rw [hcard, Nat.cast_sum]
    simp_rw [hmult_eq]
    rw [← Finset.mul_sum, hyval]
  have hlin : ∀ Y : Finset ι, Y.Nonempty →
      ((Finset.univ : Finset V).image fun x ↦ R x ∩ Y).card ≤ c * Y.card := by
    intro Y hYne
    let A : Finset V := Y.image Sigma.fst
    have hAne : A.Nonempty := hYne.image _
    have hAc : A.card ≤ Y.card := Finset.card_image_le
    -- Each trace `R x ∩ Y` is uniquely determined by `closedNeighborFinset G x ∩ A`!
    let φ : Finset V → Finset ι := fun S ↦ Y.filter fun p ↦ p.1 ∈ S
    have hsub : ((Finset.univ : Finset V).image fun x ↦ R x ∩ Y) ⊆
        (closedNeighborhoodTrace G A).image φ := by
      intro T hT
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hT
      refine Finset.mem_image.mpr ⟨A.filter fun a ↦ a ∈ closedNeighborFinset G x, ?_, ?_⟩
      · exact mem_closedNeighborhoodTrace.mpr ⟨x, fun a ↦ by simp⟩
      · ext p
        simp only [φ, R, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hpY, hpA, hpx⟩; exact ⟨hpx, hpY⟩
        · rintro ⟨hpx, hpY⟩
          exact ⟨hpY, Finset.mem_image.mpr ⟨p, hpY, rfl⟩, hpx⟩
    calc ((Finset.univ : Finset V).image fun x ↦ R x ∩ Y).card
        ≤ ((closedNeighborhoodTrace G A).image φ).card := Finset.card_le_card hsub
      _ ≤ (closedNeighborhoodTrace G A).card := Finset.card_image_le
      _ ≤ c * A.card := htrace A hAne
      _ ≤ c * Y.card := Nat.mul_le_mul_left c hAc
  obtain ⟨H, hHhit, hHcard⟩ := exists_hittingSet_of_linear_trace R hc hDpos hR_card hlin
  let Dom : Finset V := H.image Sigma.fst
  have hDom : G.IsDominatingSet (Dom : Set V) := by
    rw [SimpleGraph.isDominatingSet_iff]
    intro x
    obtain ⟨p, hp⟩ := hHhit x
    rw [Finset.mem_inter] at hp
    have hpx : p.1 ∈ closedNeighborFinset G x := (Finset.mem_filter.mp hp.1).2
    have hpDom : p.1 ∈ Dom := Finset.mem_image.mpr ⟨p, hp.2, rfl⟩
    rcases mem_closedNeighborFinset.mp hpx with rfl | hadj
    · exact Or.inl hpDom
    · exact Or.inr ⟨p.1, hpDom, hadj⟩
  have hDposR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
  calc (dominationNum G : ℝ)
      ≤ (Dom.card : ℝ) := by exact_mod_cast dominationNum_le_card hDom
    _ ≤ (H.card : ℝ) := by exact_mod_cast (Finset.card_image_le : Dom.card ≤ H.card)
    _ ≤ 5 * (halvingK0 c : ℝ) * ((Fintype.card ι : ℝ) / (D : ℝ)) := hHcard
    _ = 5 * (halvingK0 c : ℝ) * fracDomNum G := by
        rw [hι_card, mul_div_cancel_left₀ _ hDposR]

/-- **Theorem 2.6 (integrality gap)** (`thm:approx_mds`, `main.tex:397-400`):
if `f : ℕ → ℕ` is non-decreasing and `\pi_G(m) ≤ m · f(m)` for all `m ≥ 1`, then
`\gamma(G) ≤ 10240 · (\log(f(|V|) + 3) + 2) · \gamma^*(G) = O(\log f(|V|) · \gamma^*(G))`. -/
theorem dominationNum_le_of_neighborhoodComplexity [Fintype V] (G : SimpleGraph V)
    (f : ℕ → ℕ) (hf_mono : Monotone f)
    (hG : ∀ m, 1 ≤ m → neighborhoodComplexity G m ≤ m * f m) :
    (dominationNum G : ℝ) ≤
      10240 * (Real.log ((f (Fintype.card V) : ℝ) + 3) + 2) * fracDomNum G := by
  let c := f (Fintype.card V) + 1
  have hc : 1 ≤ c := Nat.succ_le_succ (Nat.zero_le _)
  have htrace : ∀ A : Finset V, A.Nonempty → (closedNeighborhoodTrace G A).card ≤ c * A.card := by
    intro A hAne
    have hA1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
    have hAle : A.card ≤ Fintype.card V := Finset.card_le_univ A
    calc (closedNeighborhoodTrace G A).card
        ≤ (openNeighborhoodTrace G A).card + A.card := card_closedNeighborhoodTrace_le G A
      _ ≤ neighborhoodComplexity G A.card + A.card :=
          Nat.add_le_add_right (card_openNeighborhoodTrace_le_neighborhoodComplexity G le_rfl) _
      _ ≤ A.card * f A.card + A.card := Nat.add_le_add_right (hG A.card hA1) _
      _ ≤ A.card * f (Fintype.card V) + A.card :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (hf_mono hAle)) _
      _ = c * A.card := by dsimp [c]; ring
  have hgap := dominationNum_le_of_closed_trace_bound G hc htrace
  -- Bound `5 * halvingK0 c ≤ 10240 * (log(f(|V|) + 3) + 2)`.
  have hclog_le : (Nat.clog 2 (c + 2) : ℝ) ≤ 2 * Real.log ((c + 2 : ℕ) : ℝ) + 1 := by
    have h1 : Nat.clog 2 (c + 2) ≤ Nat.log 2 (c + 2) + 1 := by
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      exact (Nat.lt_pow_succ_log_self (by norm_num) (c + 2)).le
    have h2 : (2 : ℝ) ^ Nat.log 2 (c + 2) ≤ ((c + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : c + 2 ≠ 0)
    have hlog2 : (Nat.log 2 (c + 2) : ℝ) * Real.log 2 ≤ Real.log ((c + 2 : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity) h2
      simpa [Real.log_pow] using h
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_le : (Nat.log 2 (c + 2) : ℝ) ≤ 2 * Real.log ((c + 2 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ Nat.log 2 (c + 2) := Nat.cast_nonneg _
      nlinarith
    have h1R : (Nat.clog 2 (c + 2) : ℝ) ≤ (Nat.log 2 (c + 2) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hc2 : ((c + 2 : ℕ) : ℝ) = (f (Fintype.card V) : ℝ) + 3 := by
    dsimp [c]; push_cast; ring
  have hconst : 5 * (halvingK0 c : ℝ) ≤
      10240 * (Real.log ((f (Fintype.card V) : ℝ) + 3) + 2) := by
    rw [← hc2]
    unfold halvingK0
    push_cast at hclog_le ⊢
    linarith
  have hfd : 0 ≤ fracDomNum G := by
    rw [fracDomNum_eq_fracDist2IndepNum]; exact fracDist2IndepNum_nonneg G
  exact hgap.trans (mul_le_mul_of_nonneg_right hconst hfd)

/-- **Theorem 2.7** (`thm:mds_gap`, `main.tex:405-408`):
for every finite graph `G` with `\mw_2(G) ≤ k`,
`\gamma(G) ≤ 35840 · k · \gamma^*(G) = O(k · \gamma^*(G))`. -/
theorem dominationNum_le_of_mergeWidth_two [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hG : mergeWidth G 2 ≤ k) :
    (dominationNum G : ℝ) ≤ 35840 * (k : ℝ) * fracDomNum G := by
  by_cases hV : IsEmpty V
  · have hD0 : dominationNum G = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (dominationNum_le_card (D := ∅) ?_).trans (by simp)
      rw [SimpleGraph.isDominatingSet_iff]
      intro v; exact False.elim (hV.false v)
    rw [hD0, Nat.cast_zero]
    have hfd : 0 ≤ fracDomNum G := by
      rw [fracDomNum_eq_fracDist2IndepNum]; exact fracDist2IndepNum_nonneg G
    positivity
  have : Nonempty V := not_isEmpty_iff.mp hV
  have hk1 : 1 ≤ k := (one_le_mergeWidth G 2).trans hG
  let c := k * 2 ^ (k + 2) + 1
  have hc : 1 ≤ c := Nat.succ_le_succ (Nat.zero_le _)
  have htrace : ∀ A : Finset V, A.Nonempty → (closedNeighborhoodTrace G A).card ≤ c * A.card := by
    intro A hAne
    have hA1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
    calc (closedNeighborhoodTrace G A).card
        ≤ (openNeighborhoodTrace G A).card + A.card := card_closedNeighborhoodTrace_le G A
      _ ≤ neighborhoodComplexity G A.card + A.card :=
          Nat.add_le_add_right (card_openNeighborhoodTrace_le_neighborhoodComplexity G le_rfl) _
      _ ≤ k * 2 ^ (k + 2) * A.card + A.card :=
          Nat.add_le_add_right (neighborhoodComplexity_le_of_mergeWidth_two hA1 hG) _
      _ = c * A.card := by dsimp [c]; ring
  have hgap := dominationNum_le_of_closed_trace_bound G hc htrace
  have hclog : Nat.clog 2 (c + 2) ≤ 2 * k + 3 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have hk2 : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
    have h1 : k * 2 ^ (k + 2) ≤ 2 ^ (2 * k + 2) := by
      calc k * 2 ^ (k + 2) ≤ 2 ^ k * 2 ^ (k + 2) := Nat.mul_le_mul_right _ hk2
        _ = 2 ^ (2 * k + 2) := by rw [← pow_add]; congr 1; omega
    have h3 : 3 ≤ 2 ^ (2 * k + 2) := by
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 2 ^ (2 * k + 3) = 2 ^ (2 * k + 2) + 2 ^ (2 * k + 2) := by
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]; ring
    dsimp [c]
    omega
  have hconst : 5 * (halvingK0 c : ℝ) ≤ 35840 * (k : ℝ) := by
    have hnat : 5 * halvingK0 c ≤ 35840 * k := by
      unfold halvingK0
      omega
    exact_mod_cast hnat
  have hfd : 0 ≤ fracDomNum G := by
    rw [fracDomNum_eq_fracDist2IndepNum]; exact fracDist2IndepNum_nonneg G
  exact hgap.trans (mul_le_mul_of_nonneg_right hconst hfd)

end IntegralityGaps

end Papers.arxiv_2606_31369
