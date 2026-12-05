module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Online
   Coloring for Graphs of Large Odd Girth", arXiv:2604.27690, https://arxiv.org/abs/2604.27690.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27690.SpecialCase

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Layer Algorithm, `O(n^ε)` Coloring, and `O(log n)` Coloring (Section 5)

This module formalizes Section 5 and the main theorem of H. Yoneda and M. Yoneda,
*Online Coloring for Graphs of Large Odd Girth* (`arXiv:2604.27690`, `main.tex:117-119`, `493-560`),
together with concrete non-degenerate joint non-vacuity witnesses for all main results.

## Main definitions

* `diamRec`: the recurrence `a_0 = 2`, `a_{k+1} = 5 * a_k + 14` (`main.tex:538`).
* `oddGirthBound`: `a_k + 5 = (11 * 5^k + 3) / 2` (`main.tex:542`).
* `kLayerSub`: the `k`-layer Part B recursion (`main.tex:538`).
* `kLayerOnlineColoringKnown`: the known-`n` `k`-layer online coloring algorithm
  (`main.tex:536-542`).

## Main results

* `thm_generalize_2`: Theorem `thm:generalize-2` (`main.tex:531-533`) for all `k ≥ 0` with the
  sharp `O((k + 1) * n^(2 / (k + 4)))` bound (unknown `n`).
* `thm_generalize_2_pos`: literal `O(k * n^(2 / (k + 4)))` bound for all `k ≥ 1` (unknown `n`).
* `thm_generalize_2_zero_counterexample`: disproof witness showing that the literal `k * ...`
  factor vanishes at `k = 0` on a nonempty graph (`n = 1`).
* `thm_generalize_1`: Theorem `thm:generalize-1` (`main.tex:117-119`, `545`).
* `cor_generalize_3_known`, `cor_generalize_3`: Corollary `cor:generalize-3` (`main.tex:551-557`),
  for both known `n` and unknown `n` (via squaring phases `2^(2^j)`).
* Concrete non-vacuity witnesses on odd cycles `cycleGraph m`, valid group coloring instances, and
  valid subroutine inputs.
-/

public section

namespace Papers.arxiv_2604_27690

open SimpleGraph

/-! ### 1. Diameter Recurrence and Odd-Girth Threshold -/

/-- The even-diameter recurrence `a_0 = 2`, `a_{k+1} = 5 * a_k + 14` (`main.tex:538`). -/
def diamRec : ℕ → ℕ
  | 0 => 2
  | k + 1 => 5 * diamRec k + 14

/-- Base value `diamRec 0 = 2`. -/
@[simp]
theorem diamRec_zero : diamRec 0 = 2 := by
  simp [diamRec]

/-- Recurrence step `diamRec (k + 1) = 5 * diamRec k + 14`. -/
@[simp]
theorem diamRec_succ (k : ℕ) : diamRec (k + 1) = 5 * diamRec k + 14 := by
  simp [diamRec]

/-- `diamRec` is monotone. -/
theorem diamRec_mono : Monotone diamRec := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [diamRec_succ]
  omega

/-- Closed-form identity `2 * a_k + 7 = 11 * 5 ^ k` (`main.tex:542`). -/
theorem two_mul_diamRec (k : ℕ) : 2 * diamRec k + 7 = 11 * 5 ^ k := by
  induction k with
  | zero => simp [diamRec]
  | succ k ih =>
    rw [diamRec_succ, pow_succ]
    omega

/-- The odd-girth threshold `g_k = a_k + 5 = (11 / 2) * 5 ^ k + 3 / 2` (`main.tex:532`, `542`). -/
def oddGirthBound (k : ℕ) : ℕ :=
  diamRec k + 5

/-- Definition identity `oddGirthBound k = diamRec k + 5`. -/
theorem oddGirthBound_eq (k : ℕ) : oddGirthBound k = diamRec k + 5 := by
  simp [oddGirthBound]

/-- Closed-form identity `2 * oddGirthBound k = 11 * 5 ^ k + 3`. -/
theorem two_mul_oddGirthBound (k : ℕ) : 2 * oddGirthBound k = 11 * 5 ^ k + 3 := by
  have h := two_mul_diamRec k
  rw [oddGirthBound_eq]
  omega

/-- Real-valued closed form `(oddGirthBound k : ℝ) = (11 / 2) * 5 ^ k + 3 / 2`. -/
theorem oddGirthBound_real (k : ℕ) :
    (oddGirthBound k : ℝ) = (11 / 2 : ℝ) * (5 : ℝ) ^ k + 3 / 2 := by
  have h : (2 * oddGirthBound k : ℝ) = (11 * 5 ^ k + 3 : ℝ) := by
    exact_mod_cast two_mul_oddGirthBound k
  linarith

/-- Every threshold `oddGirthBound k` is an odd integer. -/
theorem odd_oddGirthBound (k : ℕ) : Odd (oddGirthBound k) := by
  have h5 : 5 ^ k % 4 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have h2 := two_mul_oddGirthBound k
  have hmod : oddGirthBound k % 2 = 1 := by omega
  exact Nat.odd_iff.mpr hmod

/-- `oddGirthBound k ≥ 7` for all `k`. -/
theorem seven_le_oddGirthBound (k : ℕ) : 7 ≤ oddGirthBound k := by
  rw [oddGirthBound_eq]
  have h2 : 2 ≤ diamRec k := diamRec_mono (Nat.zero_le k)
  omega

/-- Concrete values `oddGirthBound 0 = 7` (Kierstead) and `oddGirthBound 1 = 29` (Section 4). -/
theorem oddGirthBound_zero : oddGirthBound 0 = 7 := by
  simp [oddGirthBound, diamRec]

/-- Value at `k = 1`: `oddGirthBound 1 = 29`. -/
theorem oddGirthBound_one : oddGirthBound 1 = 29 := by
  simp [oddGirthBound, diamRec]

/-! ### 2. Multi-Layer Algorithm and Theorem `thm:generalize-2` -/

/-- The `m`-layer Part B subroutine recursion (`main.tex:538`), for total layer count `k` and
vertex count `n`, using `Δ = 6 * n^(1 / (k + 4))`. -/
noncomputable def kLayerSub (k n : ℕ) : ℕ → SubroutineAlg (Fin n)
  | 0 => subroutineDirectAlg (Fin n)
  | m + 1 =>
    partBAlg (6 * (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 4))) (kLayerSub k n m) groupColorAlg

private theorem kLayerSub_spec (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∀ m : ℕ, m ≤ k →
      ∀ (G : SimpleGraph (Fin n)) (es : List (SubroutineEvent (Fin n))),
        ((oddGirthBound k : ℕ) : ℕ∞) ≤ G.eoddGirth →
        ValidSubroutineInput G
          ((n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / ((k : ℝ) + 4))) (diamRec (k - m)) es →
        (kLayerSub k n m).ValidOn G es ∧
          ((kLayerSub k n m).numColors G es : ℝ) ≤
            (38 * (m : ℝ) + 1) * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk4_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have h2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) :=
    Real.one_le_rpow hn1_real (by positivity)
  intro m
  induction m with
  | zero =>
    intro _ G es hg hvalid
    simp only [Nat.sub_zero, Nat.zero_add, Nat.cast_ofNat] at hvalid
    have hg' : ((diamRec k + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth := by
      rwa [← oddGirthBound_eq]
    have ⟨hv, hc⟩ := lem_general_c hg' hvalid
    refine ⟨hv, ?_⟩
    simpa [kLayerSub] using hc
  | succ m ih =>
    intro hmk G es hg hvalid
    let Δ : ℝ := 6 * (n : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 4))
    have hΔ_pos : 0 < Δ := by
      have := Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / ((k : ℝ) + 4))
      positivity
    have hg_step : ((diamRec (k - (m + 1)) + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth := by
      have hle : diamRec (k - (m + 1)) + 5 ≤ oddGirthBound k := by
        rw [oddGirthBound_eq]
        exact Nat.add_le_add_right (diamRec_mono (Nat.sub_le k (m + 1))) 5
      exact (ENat.natCast_le_natCast.mpr hle).trans hg
    have ⟨hgc_valid, hsub_valid⟩ :=
      partB_inputs_valid hΔ_pos (kLayerSub k n m) groupColorAlg hg_step hvalid
    have hsub_eq_d : 5 * diamRec (k - (m + 1)) + 14 = diamRec (k - m) := by
      have hsub_succ : k - m = (k - (m + 1)) + 1 := by omega
      rw [hsub_succ, diamRec_succ]
    have hsub_eq_r :
        6 * (n : ℝ) ^ (((m + 1 + 2 : ℕ) : ℝ) / ((k : ℝ) + 4)) / Δ =
          (n : ℝ) ^ (((m + 2 : ℕ) : ℝ) / ((k : ℝ) + 4)) := by
      dsimp only [Δ]
      rw [mul_div_mul_left _ _ (by norm_num : (6 : ℝ) ≠ 0)]
      rw [← Real.rpow_sub hn_pos]
      congr 1
      have hk4_ne : (k : ℝ) + 4 ≠ 0 := ne_of_gt hk4_pos
      push_cast
      field_simp [hk4_ne]
      ring
    rw [hsub_eq_d, hsub_eq_r] at hsub_valid
    have ⟨hS₁_valid, hS₁_cols⟩ := ih (Nat.le_of_succ_le hmk) G _ hg hsub_valid
    have hGC_valid := groupColorAlg_valid (le_of_lt hΔ_pos) hgc_valid
    have hGC_cols := groupColorAlg_numColors_le (le_of_lt hΔ_pos) hgc_valid
    have ⟨hvalid_out, hcols_out⟩ :=
      partBAlg_spec Δ (kLayerSub k n m) groupColorAlg hg_step hvalid hS₁_valid hGC_valid
    refine ⟨hvalid_out, ?_⟩
    have hΔ_sq : Δ ^ 2 = 36 * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) := by
      dsimp only [Δ]
      rw [mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num]
      congr 1
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hn_pos)]
      congr 1
      ring
    have hcast : ((kLayerSub k n (m + 1)).numColors G es : ℝ) ≤
        ((kLayerSub k n m).numColors G
          (partBRun Δ (kLayerSub k n m) groupColorAlg G es).subEvents : ℝ) +
        (groupColorAlg.numColors
          (gcGraph (partBRun Δ (kLayerSub k n m) groupColorAlg G es).gcList G)
          (gcGrp (partBRun Δ (kLayerSub k n m) groupColorAlg G es).gcList) : ℝ) := by
      exact_mod_cast hcols_out
    push_cast
    nlinarith

/-- The known-`n` deterministic `k`-layer online coloring algorithm (`main.tex:536-542`). -/
noncomputable def kLayerOnlineColoringKnown (k n : ℕ) : OnlineColoringAlg :=
  if n = 0 then firstFitAlg
  else partAReduceAlg n ⌈(n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4))⌉₊ (kLayerSub k n k)

/-- Correctness and exact color bound for `kLayerOnlineColoringKnown`: for every `k, n : ℕ` and
graph `G : SimpleGraph (Fin n)` with odd girth at least `oddGirthBound k`, it produces a proper
coloring using at most `(38 * k + 3) * n^(2 / (k + 4))` colors. -/
theorem kLayerOnlineColoringKnown_spec (k n : ℕ) (G : SimpleGraph (Fin n))
    (hg : ((oddGirthBound k : ℕ) : ℕ∞) ≤ G.eoddGirth) :
    (kLayerOnlineColoringKnown k n).ValidOn G ∧
      ((kLayerOnlineColoringKnown k n).numColors G : ℝ) ≤
        (38 * (k : ℝ) + 3) * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨OnlineColoringAlg.validOn_zero _ G, ?_⟩
    have hpow : (0 : ℝ) ≤ (0 : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) := Real.rpow_nonneg le_rfl _
    rw [OnlineColoringAlg.numColors_zero]
    simp only [Nat.cast_zero]
    positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hk4_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) :=
      Real.one_le_rpow hn1_real (by positivity)
    set c : ℕ := ⌈(n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4))⌉₊
    have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hle : (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) ≤ (c : ℝ) := Nat.le_ceil _
      rw [h0] at hle
      norm_num at hle
      linarith
    have hc_ge : (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) ≤ (c : ℝ) := Nat.le_ceil _
    have hc_real_pos : (0 : ℝ) < (c : ℝ) := lt_of_lt_of_le (by linarith) hc_ge
    have hdiv_le : (n : ℝ) / (c : ℝ) ≤ (n : ℝ) ^ (((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 4)) := by
      rw [div_le_iff₀ hc_real_pos]
      have hexp : (((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 4)) + ((2 : ℝ) / ((k : ℝ) + 4)) = 1 := by
        have hk4_ne : (k : ℝ) + 4 ≠ 0 := ne_of_gt hk4_pos
        push_cast
        field_simp [hk4_ne]
        ring
      calc (n : ℝ)
          = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (n : ℝ) ^ ((((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 4)) + ((2 : ℝ) / ((k : ℝ) + 4))) := by
            rw [hexp]
        _ = (n : ℝ) ^ (((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 4)) *
              (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) := Real.rpow_add hn_pos _ _
        _ ≤ (n : ℝ) ^ (((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 4)) * (c : ℝ) :=
            mul_le_mul_of_nonneg_left hc_ge (Real.rpow_nonneg (le_of_lt hn_pos) _)
    obtain ⟨hvalid_es, hred⟩ := partAReduceAlg_spec hc_pos (kLayerSub k n k) G
    have hvalid_sub : ValidSubroutineInput G
        ((n : ℝ) ^ (((k + 2 : ℕ) : ℝ) / ((k : ℝ) + 4))) (diamRec (k - k))
        (partAStateAt n c (kLayerSub k n k) G n le_rfl).subEvents := by
      simp only [Nat.sub_self, diamRec_zero]
      exact
        { baseCount_le := hvalid_es.baseCount_le.trans hdiv_le
          base_evenDiam := hvalid_es.base_evenDiam
          queried_nodup := hvalid_es.queried_nodup
          query_adj := hvalid_es.query_adj }
    obtain ⟨hS_valid, hS_cols⟩ := kLayerSub_spec k hn1 k le_rfl G _ hg hvalid_sub
    obtain ⟨hA_valid, hA_cols⟩ := hred hS_valid
    have halg_eq : kLayerOnlineColoringKnown k n = partAReduceAlg n c (kLayerSub k n k) := by
      simp [kLayerOnlineColoringKnown, hn, c]
    rw [halg_eq]
    refine ⟨hA_valid, ?_⟩
    have hc_lt : (c : ℝ) < (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (le_of_lt hn_pos) _)
    have hcast : ((partAReduceAlg n c (kLayerSub k n k)).numColors G : ℝ) ≤
        (c : ℝ) + ((kLayerSub k n k).numColors G
          (partAStateAt n c (kLayerSub k n k) G n le_rfl).subEvents : ℝ) := by
      exact_mod_cast hA_cols
    linarith

private theorem rpow_two_div_unbdd (k : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ M : ℝ, ∃ n : ℕ, M < C * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) := by
  intro M
  let m : ℕ := ⌈max 1 (M / C + 1)⌉₊
  refine ⟨m ^ (k + 4), ?_⟩
  have hm_ge : max 1 (M / C + 1) ≤ (m : ℝ) := Nat.le_ceil _
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := (le_max_left _ _).trans hm_ge
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by linarith
  have hk4_ne : (k : ℝ) + 4 ≠ 0 := by positivity
  have hpow : ((m ^ (k + 4) : ℕ) : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) = (m : ℝ) ^ 2 := by
    push_cast
    rw [← Real.rpow_natCast (m : ℝ) (k + 4), ← Real.rpow_mul hm0]
    have hexp : ((k + 4 : ℕ) : ℝ) * ((2 : ℝ) / ((k : ℝ) + 4)) = (2 : ℝ) := by
      push_cast; field_simp [hk4_ne]
    rw [hexp, Real.rpow_two]
  rw [hpow]
  have hMC : M / C + 1 ≤ (m : ℝ) := (le_max_right _ _).trans hm_ge
  have hlt : M / C < (m : ℝ) ^ 2 := by nlinarith
  have hmul := mul_lt_mul_of_pos_left hlt hC
  rwa [mul_div_cancel₀ _ (ne_of_gt hC)] at hmul

/-- Theorem `thm:generalize-2` (`main.tex:531-533`), sharpened uniformly for all `k ≥ 0`: for every
integer `k ≥ 0`, there exists a deterministic online coloring algorithm (not knowing `n` in
advance) coloring all graphs of odd girth at least `(11 / 2) * 5 ^ k + 3 / 2` using at most
`152 * (k + 1) * n ^ (2 / (k + 4))` colors. -/
theorem thm_generalize_2 (k : ℕ) :
    ∃ A : OnlineColoringAlg,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        oddGirthGeReal G ((11 / 2 : ℝ) * (5 : ℝ) ^ k + 3 / 2) →
        A.ValidOn G ∧
          (A.numColors G : ℝ) ≤
            152 * ((k : ℝ) + 1) * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) := by
  let g := oddGirthBound k
  let f : ℕ → ℝ := fun n ↦ (38 * (k : ℝ) + 3) * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4))
  have hC_pos : (0 : ℝ) < 38 * (k : ℝ) + 3 := by positivity
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ by
    have := Real.rpow_nonneg (Nat.cast_nonneg n) ((2 : ℝ) / ((k : ℝ) + 4))
    positivity
  have hf_mono : Monotone f := fun a b hab ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) (by positivity))
      (le_of_lt hC_pos)
  have hf_unbdd : ∀ M : ℝ, ∃ n : ℕ, M < f n := rpow_two_div_unbdd k _ hC_pos
  obtain ⟨A, hA⟩ := lem_n_is_known (oddGirthClass g) (oddGirthClass_isHereditary g)
    (oddGirthClass_closedUnderIsolatedPad g) f hf_nonneg hf_mono hf_unbdd
    (kLayerOnlineColoringKnown k)
    (fun n G hG ↦ kLayerOnlineColoringKnown_spec k n G ((oddGirthClass_iff g n G).mp hG))
  refine ⟨A, fun n G hG ↦ ?_⟩
  rw [← oddGirthBound_real k, oddGirthGeReal_nat_iff] at hG
  have ⟨hv, hc⟩ := hA n G ((oddGirthClass_iff g n G).mpr hG)
  refine ⟨hv, ?_⟩
  have hpow0 : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  dsimp only [f] at hc
  nlinarith

/-- Literal `O(k * n ^ (2 / (k + 4)))` form of Theorem `thm:generalize-2` (`main.tex:531-533`)
for all `k ≥ 1`, with uniform constant `164` independent of `k` and `n`. -/
theorem thm_generalize_2_pos {k : ℕ} (hk : 1 ≤ k) :
    ∃ A : OnlineColoringAlg,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        oddGirthGeReal G ((11 / 2 : ℝ) * (5 : ℝ) ^ k + 3 / 2) →
        A.ValidOn G ∧
          (A.numColors G : ℝ) ≤ 164 * (k : ℝ) * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) := by
  let g := oddGirthBound k
  let f : ℕ → ℝ := fun n ↦ (38 * (k : ℝ) + 3) * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4))
  have hC_pos : (0 : ℝ) < 38 * (k : ℝ) + 3 := by positivity
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ by
    have := Real.rpow_nonneg (Nat.cast_nonneg n) ((2 : ℝ) / ((k : ℝ) + 4))
    positivity
  have hf_mono : Monotone f := fun a b hab ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) (by positivity))
      (le_of_lt hC_pos)
  obtain ⟨A, hA⟩ := lem_n_is_known (oddGirthClass g) (oddGirthClass_isHereditary g)
    (oddGirthClass_closedUnderIsolatedPad g) f hf_nonneg hf_mono (rpow_two_div_unbdd k _ hC_pos)
    (kLayerOnlineColoringKnown k)
    (fun n G hG ↦ kLayerOnlineColoringKnown_spec k n G ((oddGirthClass_iff g n G).mp hG))
  refine ⟨A, fun n G hG ↦ ?_⟩
  rw [← oddGirthBound_real k, oddGirthGeReal_nat_iff] at hG
  have ⟨hv, hc⟩ := hA n G ((oddGirthClass_iff g n G).mpr hG)
  refine ⟨hv, ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow0 : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  dsimp only [f] at hc
  nlinarith

/-- Boundary witness for Theorem `thm:generalize-2` (`main.tex:531-533`) at `k = 0`: on the
1-vertex graph `⊥ : SimpleGraph (Fin 1)` (which has `eoddGirth = ⊤ ≥ 7 = (11/2)*5^0 + 3/2`),
no online coloring algorithm uses at most `C * 0 * 1^(2/4) = 0` colors, since any coloring of a
nonempty graph uses at least `1` color. -/
theorem thm_generalize_2_zero_counterexample :
    oddGirthGeReal (⊥ : SimpleGraph (Fin 1)) ((11 / 2 : ℝ) * (5 : ℝ) ^ 0 + 3 / 2) ∧
      ∀ (C : ℝ) (A : OnlineColoringAlg),
        ¬ ((A.numColors (⊥ : SimpleGraph (Fin 1)) : ℝ) ≤
          C * (0 : ℝ) * (1 : ℝ) ^ ((2 : ℝ) / ((0 : ℝ) + 4))) := by
  constructor
  · rw [← oddGirthBound_real 0, oddGirthGeReal_nat_iff]
    simp
  · intro C A hle
    have h1 : 1 ≤ A.numColors (⊥ : SimpleGraph (Fin 1)) :=
      OnlineColoringAlg.one_le_numColors A (by omega : 0 < 1) (⊥ : SimpleGraph (Fin 1))
    norm_num at hle
    omega

/-! ### 3. Main Theorem (`thm:generalize-1`) -/

/-- Theorem `thm:generalize-1` (`main.tex:117-119`, `545`): for every real `ε > 0`, there exists an
odd integer `g' ≥ 3` and a deterministic online coloring algorithm (not knowing `n` in advance)
that colors all graphs of odd girth at least `g'` using `O(n^ε)` colors. -/
theorem thm_generalize_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ g' : ℕ, Odd g' ∧ 3 ≤ g' ∧
      ∃ (A : OnlineColoringAlg) (C : ℝ), 0 < C ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
          (g' : ℕ∞) ≤ G.eoddGirth →
          A.ValidOn G ∧ (A.numColors G : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let k : ℕ := ⌈2 / ε⌉₊
  obtain ⟨A, hA⟩ := thm_generalize_2 k
  refine ⟨oddGirthBound k, odd_oddGirthBound k, by have := seven_le_oddGirthBound k; omega,
    A, 152 * ((k : ℝ) + 1), by positivity, fun n G hG ↦ ?_⟩
  have hG_real : oddGirthGeReal G ((11 / 2 : ℝ) * (5 : ℝ) ^ k + 3 / 2) := by
    rw [← oddGirthBound_real k, oddGirthGeReal_nat_iff]
    exact hG
  have ⟨hv, hc⟩ := hA n G hG_real
  refine ⟨hv, ?_⟩
  by_cases hn : n = 0
  · subst hn
    rw [OnlineColoringAlg.numColors_zero]
    simp only [Nat.cast_zero]
    have := Real.rpow_nonneg (le_refl (0 : ℝ)) ε
    positivity
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hk_ge : 2 / ε ≤ (k : ℝ) := Nat.le_ceil _
    have hk4_pos : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    have hexp_le : (2 : ℝ) / ((k : ℝ) + 4) ≤ ε := by
      rw [div_le_iff₀ hk4_pos]
      have h2le : 2 ≤ (k : ℝ) * ε := by
        have := mul_le_mul_of_nonneg_right hk_ge (le_of_lt hε)
        rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at this
      nlinarith
    have hpow_le : (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) ≤ (n : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
    exact hc.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))

/-! ### 4. Non-Constant Odd Girth and Corollary `cor:generalize-3` -/

/-- Squaring phase capacities `M_j = 2 ^ (2 ^ j)`. -/
private def sqCap (j : ℕ) : ℕ := 2 ^ (2 ^ j)

private theorem sqCap_succ (j : ℕ) : sqCap (j + 1) = sqCap j * sqCap j := by
  simp only [sqCap, pow_succ, mul_two, pow_add]

private theorem sqCap_gt (t : ℕ) : ∃ j : ℕ, t < sqCap j := by
  refine ⟨t, ?_⟩
  calc t < 2 ^ t := Nat.lt_two_pow_self
    _ ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by omega) (le_of_lt Nat.lt_two_pow_self)

private theorem sqCap_mono : Monotone sqCap := fun a b hab ↦
  Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hab)

private theorem two_le_sqCap (j : ℕ) : 2 ≤ sqCap j := by
  have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  simpa [sqCap] using Nat.pow_le_pow_right (by omega : 0 < 2) this

/-- Phase index `sqPhase t`: smallest `j` with `t < 2 ^ (2 ^ j)`. -/
private noncomputable def sqPhase (t : ℕ) : ℕ := by
  classical
  exact Nat.find (sqCap_gt t)

private theorem lt_sqCap_sqPhase (t : ℕ) : t < sqCap (sqPhase t) := by
  classical
  exact Nat.find_spec (sqCap_gt t)

private theorem sqCap_pred_le_of_sqPhase_pos {t : ℕ} (hpos : 0 < sqPhase t) :
    sqCap (sqPhase t - 1) ≤ t := by
  classical
  have hlt : sqPhase t - 1 < sqPhase t := Nat.sub_lt hpos Nat.zero_lt_one
  exact Nat.le_of_not_lt (Nat.find_min (sqCap_gt t) hlt)

private theorem sqPhase_mono : Monotone sqPhase := by
  classical
  intro a b hab
  exact Nat.find_min' (sqCap_gt a) (lt_of_le_of_lt hab (lt_sqCap_sqPhase b))

private theorem sqCap_real_log (j : ℕ) :
    Real.log (sqCap j : ℝ) = (2 ^ j : ℝ) * Real.log 2 := by
  simp only [sqCap]
  push_cast
  rw [Real.log_pow]
  push_cast
  rfl

/-- Squaring-phase deterministic unknown-`n` online coloring step function for Corollary
`cor:generalize-3`: early phases `j < j₀` use distinct vertex colors; each phase `j ≥ j₀` runs
`kLayerOnlineColoringKnown (kOf j) (sqCap j)` on the induced phase-`j` subgraph. -/
private noncomputable def sqPhaseColor (j₀ : ℕ) (kOf : ℕ → ℕ) :
    ∀ t : ℕ, SimpleGraph (Fin (t + 1)) → ℕ := by
  classical
  intro t H
  let j := sqPhase t
  if j < j₀ then
    exact Nat.pair 0 t
  else
    let B : Finset (Fin (t + 1)) := Finset.univ.filter (fun s ↦ sqPhase s.1 = j)
    let e : Fin B.card ↪o Fin (t + 1) := B.orderEmbOfFin rfl
    let H_B : SimpleGraph (Fin B.card) := H.comap e.toEmbedding
    have hcard_pos : 0 < B.card := Finset.card_pos.mpr
      ⟨Fin.last t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hcard_eq : B.card - 1 + 1 = B.card := Nat.sub_add_cancel hcard_pos
    let H' : SimpleGraph (Fin (B.card - 1 + 1)) := H_B.comap (finCongr hcard_eq).toEmbedding
    exact Nat.pair (j + 1) ((kLayerOnlineColoringKnown (kOf j) (sqCap j)).color (B.card - 1) H')

/-- Helper: on every graph `G : SimpleGraph (Fin n)`, running `sqPhaseAlg` on phase `j ≥ j₀`
agrees with running `kLayerOnlineColoringKnown (kOf j) (sqCap j)` on the isolated-padded induced
subgraph of phase-`j` vertices. -/
private theorem sqPhaseAlg_run_ge (j₀ : ℕ) (kOf : ℕ → ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    (j : ℕ) (hj : j₀ ≤ j) :
    let Vj : Finset (Fin n) := Finset.univ.filter (fun v ↦ sqPhase v.1 = j)
    have hle : Vj.card ≤ sqCap j := by
      have himg : Vj.image Fin.val ⊆ Finset.range (sqCap j) := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        have hvj : sqPhase v.1 = j := (Finset.mem_filter.mp hv).2
        exact Finset.mem_range.mpr (hvj ▸ lt_sqCap_sqPhase v.1)
      have hinj : Function.Injective (Fin.val : Fin n → ℕ) := Fin.val_injective
      calc Vj.card = (Vj.image Fin.val).card := (Finset.card_image_of_injective Vj hinj).symm
        _ ≤ (Finset.range (sqCap j)).card := Finset.card_le_card himg
        _ = sqCap j := Finset.card_range _
    let ej : Fin Vj.card ↪o Fin n := Vj.orderEmbOfFin rfl
    let Gj : SimpleGraph (Fin (sqCap j)) := isolatedPad hle (G.comap ej.toEmbedding)
    ∀ r : Fin Vj.card,
      (⟨sqPhaseColor j₀ kOf⟩ : OnlineColoringAlg).run G (ej r) =
        Nat.pair (j + 1)
          ((kLayerOnlineColoringKnown (kOf j) (sqCap j)).run Gj (Fin.castLE hle r)) := by
  classical
  intro Vj hle ej Gj r
  set v : Fin n := ej r
  have hv_mem : v ∈ Vj := Finset.orderEmbOfFin_mem Vj rfl r
  have hv_j : sqPhase v.1 = j := (Finset.mem_filter.mp hv_mem).2
  have hnotlt : ¬ sqPhase v.1 < j₀ := by omega
  let B : Finset (Fin (v.1 + 1)) := Finset.univ.filter (fun s ↦ sqPhase s.1 = sqPhase v.1)
  let eB : Fin B.card ↪o Fin (v.1 + 1) := B.orderEmbOfFin rfl
  have hmem_B : ∀ s : Fin (v.1 + 1), s ∈ B ↔ sqPhase s.1 = j := fun s ↦ by simp [B, hv_j]
  have hB_card : B.card = r.1 + 1 := by
    let g : Fin (r.1 + 1) → Fin (v.1 + 1) := fun a ↦
      ⟨(ej ⟨a.1, lt_of_lt_of_le a.2 r.2⟩).1,
        Nat.lt_succ_of_le (ej.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp a.2)))⟩
    have hbij : B = Finset.univ.image g := by
      ext s
      rw [hmem_B, Finset.mem_image]
      constructor
      · intro hs
        let u : Fin n := ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt v.2)⟩
        have hu_mem : u ∈ (Vj : Set (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        rw [← Finset.range_orderEmbOfFin Vj rfl] at hu_mem
        obtain ⟨a, ha⟩ := hu_mem
        have har : a ≤ r := ej.le_iff_le.mp (ha.symm ▸ (Nat.lt_succ_iff.mp s.2 : u ≤ v))
        refine ⟨⟨a.1, Nat.lt_succ_of_le har⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change (ej ⟨a.1, _⟩).1 = s.1
        have ha_eta : (⟨a.1, by omega⟩ : Fin Vj.card) = a := Fin.eta a _
        rw [ha_eta]
        exact congrArg Fin.val ha
      · rintro ⟨a, -, rfl⟩
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Vj rfl ⟨a.1, by omega⟩)).2
    have hginj : Function.Injective g := by
      intro a₁ a₂ heq
      have h1 : (g a₁).1 = (g a₂).1 := congrArg Fin.val heq
      have hval : ej ⟨a₁.1, by omega⟩ = ej ⟨a₂.1, by omega⟩ := Fin.ext h1
      have hidx : (⟨a₁.1, by omega⟩ : Fin Vj.card) = ⟨a₂.1, by omega⟩ := ej.injective hval
      exact Fin.ext (congrArg (fun x : Fin Vj.card ↦ x.1) hidx)
    rw [hbij, Finset.card_image_of_injective _ hginj]
    simp
  have heB_val : ∀ a : Fin B.card, (eB a).1 = (ej ⟨a.1, by omega⟩).1 := by
    let f_emb : Fin B.card ↪o Fin (v.1 + 1) :=
      OrderEmbedding.ofStrictMono
        (fun a ↦ ⟨(ej ⟨a.1, by omega⟩).1,
          Nat.lt_succ_of_le (ej.monotone (Fin.mk_le_mk.mpr (by omega)))⟩)
        (fun a b hab ↦ ej.strictMono (Fin.mk_lt_mk.mpr hab))
    have hrange : Set.range f_emb = (B : Set (Fin (v.1 + 1))) := by
      ext s
      simp only [Set.mem_range, Finset.mem_coe, hmem_B]
      constructor
      · rintro ⟨a, rfl⟩
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Vj rfl ⟨a.1, by omega⟩)).2
      · intro hs
        let u : Fin n := ⟨s.1, lt_of_lt_of_le s.2 (Nat.succ_le_of_lt v.2)⟩
        have hu_mem : u ∈ (Vj : Set (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        rw [← Finset.range_orderEmbOfFin Vj rfl] at hu_mem
        obtain ⟨a, ha⟩ := hu_mem
        have har : a ≤ r := ej.le_iff_le.mp (ha.symm ▸ (Nat.lt_succ_iff.mp s.2 : u ≤ v))
        refine ⟨⟨a.1, by omega⟩, ?_⟩
        apply Fin.ext
        change (ej ⟨a.1, _⟩).1 = s.1
        have ha_eta : (⟨a.1, by omega⟩ : Fin Vj.card) = a := Fin.eta a _
        rw [ha_eta]
        exact congrArg Fin.val ha
    have heq_emb : eB = f_emb := by
      apply RelEmbedding.ext
      intro a
      have h1 := OrderEmbedding.range_inj_of_wellFoundedLT.mp
        (by rw [Finset.range_orderEmbOfFin B rfl, hrange] : Set.range eB = Set.range f_emb)
      exact congrFun (congrArg DFunLike.coe h1) a
    intro a
    rw [heq_emb]
    rfl
  rw [OnlineColoringAlg.run_isolatedPad, OnlineColoringAlg.run_apply, OnlineColoringAlg.run_apply]
  dsimp only [sqPhaseColor]
  simp only [hnotlt, ↓reduceDIte]
  have hEqPair : ∀ (j₁ j₂ t₁ t₂ : ℕ) (hj : j₁ = j₂) (ht : t₁ = t₂)
      (H₁ : SimpleGraph (Fin (t₁ + 1))) (H₂ : SimpleGraph (Fin (t₂ + 1))),
      (∀ (x y : Fin (t₁ + 1)), H₁.Adj x y ↔ H₂.Adj ⟨x.1, by omega⟩ ⟨y.1, by omega⟩) →
      Nat.pair (j₁ + 1) ((kLayerOnlineColoringKnown (kOf j₁) (sqCap j₁)).color t₁ H₁) =
        Nat.pair (j₂ + 1) ((kLayerOnlineColoringKnown (kOf j₂) (sqCap j₂)).color t₂ H₂) := by
    intro j₁ j₂ t₁ t₂ hj ht H₁ H₂ hadj
    subst hj; subst ht
    congr 2
    ext x y
    exact hadj x y
  apply hEqPair (sqPhase v.1) j (B.card - 1) r.1 hv_j (by omega)
  intro x y
  simp only [comap_adj, prefixGraph_adj]
  have hx := heB_val ⟨x.1, by omega⟩
  have hy := heB_val ⟨y.1, by omega⟩
  have hx' : (⟨(eB ⟨x.1, by omega⟩).1,
      lt_of_lt_of_le (eB ⟨x.1, by omega⟩).2 (Nat.succ_le_of_lt v.2)⟩ : Fin n) =
      ej ⟨x.1, by omega⟩ := Fin.ext hx
  have hy' : (⟨(eB ⟨y.1, by omega⟩).1,
      lt_of_lt_of_le (eB ⟨y.1, by omega⟩).2 (Nat.succ_le_of_lt v.2)⟩ : Fin n) =
      ej ⟨y.1, by omega⟩ := Fin.ext hy
  change G.Adj ⟨(eB ⟨x.1, by omega⟩).1, _⟩ ⟨(eB ⟨y.1, by omega⟩).1, _⟩ ↔
    G.Adj (ej ⟨x.1, by omega⟩) (ej ⟨y.1, by omega⟩)
  rw [hx', hy']

/-- Corollary `cor:generalize-3` (`main.tex:551-557`), known-`n` version: for `0 < c < 1` and
`α > 0`, there is a constant `C > 0` and for each `n ≥ 2` a deterministic online coloring algorithm
coloring all `n`-vertex graphs with odd girth at least `α * n ^ c` using at most `C * log n`
colors. -/
theorem cor_generalize_3_known {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ A : OnlineColoringAlg, ∀ G : SimpleGraph (Fin n),
        oddGirthGeReal G (α * (n : ℝ) ^ c) →
        A.ValidOn G ∧ (A.numColors G : ℝ) ≤ C * Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  -- Choose `n₀` so that for all `n ≥ n₀`, `7 ≤ α * n^(c / 2)`
  let n₀ : ℕ := max 2 ⌈(7 / α) ^ (2 / c)⌉₊
  let K : ℝ := Real.exp (4 * Real.log 5 / c)
  have hK_pos : 0 < K := Real.exp_pos _
  let C : ℝ := max ((n₀ : ℝ) / Real.log 2) ((38 * (c / (2 * Real.log 5)) + 3 / Real.log 2) * K)
  have hC_pos : 0 < C := by
    have : 0 < (n₀ : ℝ) / Real.log 2 := by
      have : (2 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast le_max_left 2 _
      positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  by_cases hsmall : n < n₀
  · -- Small `n < n₀`: trivial unique-color algorithm `fun t _ ↦ t`
    refine ⟨⟨fun t _ ↦ t⟩, fun G _ ↦ ?_⟩
    constructor
    · rw [OnlineColoringAlg.validOn_iff]
      intro u v huv heq
      simp only [OnlineColoringAlg.run_apply] at heq
      exact G.ne_of_adj huv (Fin.ext heq)
    · have hcard : (⟨fun t _ ↦ t⟩ : OnlineColoringAlg).numColors G ≤ n := by
        rw [OnlineColoringAlg.numColors_eq]
        exact (Finset.card_image_le).trans (by simp)
      have hle_n0 : (n : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast le_of_lt hsmall
      have hC_ge : (n₀ : ℝ) / Real.log 2 ≤ C := le_max_left _ _
      calc ((⟨fun t _ ↦ t⟩ : OnlineColoringAlg).numColors G : ℝ)
          ≤ (n : ℝ) := by exact_mod_cast hcard
        _ ≤ (n₀ : ℝ) := hle_n0
        _ = ((n₀ : ℝ) / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ (ne_of_gt hlog2_pos)).symm
        _ ≤ C * Real.log (n : ℝ) :=
            mul_le_mul hC_ge hlogn_ge (le_of_lt hlog2_pos) (le_of_lt hC_pos)
  · have hn_ge : n₀ ≤ n := Nat.le_of_not_lt hsmall
    let k : ℕ := ⌊(c / 2) * (Real.log (n : ℝ) / Real.log 5)⌋₊
    refine ⟨kLayerOnlineColoringKnown k n, fun G hG ↦ ?_⟩
    have hk_le : (k : ℝ) ≤ (c / 2) * (Real.log (n : ℝ) / Real.log 5) :=
      Nat.floor_le (by positivity)
    have h5k_le : (5 : ℝ) ^ k ≤ (n : ℝ) ^ (c / 2) := by
      have h5k_eq : (5 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 5) := by
        rw [← Real.rpow_natCast (5 : ℝ) k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5),
          mul_comm]
      have hnc_eq : (n : ℝ) ^ (c / 2) = Real.exp ((c / 2) * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      rw [h5k_eq, hnc_eq]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt hlog5_pos)
      rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlog5_pos)] at hmul
    have hnc2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (c / 2) := Real.one_le_rpow (by linarith) (by positivity)
    have h7_le : (7 : ℝ) ≤ α * (n : ℝ) ^ (c / 2) := by
      have hceil_le : (7 / α) ^ (2 / c) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn_ge)
      have hpow := Real.rpow_le_rpow (by positivity) hceil_le (by positivity : (0 : ℝ) ≤ c / 2)
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 7 / α)] at hpow
      have hexp : (2 / c) * (c / 2) = 1 := by field_simp [ne_of_gt hc0]
      rw [hexp, Real.rpow_one] at hpow
      have := mul_le_mul_of_nonneg_left hpow (le_of_lt hα)
      rwa [mul_div_cancel₀ _ (ne_of_gt hα)] at this
    have hog_le : (oddGirthBound k : ℝ) ≤ α * (n : ℝ) ^ c := by
      rw [oddGirthBound_real k]
      have hprod : (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (c / 2) = (n : ℝ) ^ c := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      nlinarith
    have hg : ((oddGirthBound k : ℕ) : ℕ∞) ≤ G.eoddGirth :=
      (oddGirthGeReal_nat_iff G (oddGirthBound k)).mp (hG.mono hog_le)
    have ⟨hv, hc⟩ := kLayerOnlineColoringKnown_spec k n G hg
    refine ⟨hv, ?_⟩
    have hnpow_le : (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) ≤ K := by
      have hk_gt : (c / 2) * (Real.log (n : ℝ) / Real.log 5) < (k : ℝ) + 4 := by
        have := Nat.lt_floor_add_one ((c / 2) * (Real.log (n : ℝ) / Real.log 5))
        linarith
      have hlhs_pos : 0 < (c / 2) * (Real.log (n : ℝ) / Real.log 5) := by positivity
      rw [Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      have hdiv : (2 : ℝ) / ((k : ℝ) + 4) ≤ 2 / ((c / 2) * (Real.log (n : ℝ) / Real.log 5)) :=
        div_le_div_of_nonneg_left (by norm_num) hlhs_pos (le_of_lt hk_gt)
      have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hlogn_pos)
      have hsimp : Real.log (n : ℝ) * (2 / ((c / 2) * (Real.log (n : ℝ) / Real.log 5))) =
          4 * Real.log 5 / c := by
        field_simp [ne_of_gt hc0, ne_of_gt hlogn_pos, ne_of_gt hlog5_pos]
        ring
      rwa [hsimp] at hmul
    have hcoeff_le : 38 * (k : ℝ) + 3 ≤
        (38 * (c / (2 * Real.log 5)) + 3 / Real.log 2) * Real.log (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (3 / Real.log 2) * Real.log (n : ℝ) := by
        calc (3 : ℝ) = (3 / Real.log 2) * Real.log 2 :=
              (div_mul_cancel₀ _ (ne_of_gt hlog2_pos)).symm
          _ ≤ (3 / Real.log 2) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_left hlogn_ge (by positivity)
      have h38 : 38 * (k : ℝ) ≤ 38 * (c / (2 * Real.log 5)) * Real.log (n : ℝ) := by
        have hrew : (c / 2) * (Real.log (n : ℝ) / Real.log 5) =
            (c / (2 * Real.log 5)) * Real.log (n : ℝ) := by ring
        rw [hrew] at hk_le
        linarith
      linarith
    have hC_ge2 : (38 * (c / (2 * Real.log 5)) + 3 / Real.log 2) * K ≤ C := le_max_right _ _
    have hlin : (38 * (k : ℝ) + 3) * (n : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 4)) ≤
        ((38 * (c / (2 * Real.log 5)) + 3 / Real.log 2) * Real.log (n : ℝ)) * K :=
      mul_le_mul hcoeff_le hnpow_le (Real.rpow_nonneg (le_of_lt hn_pos) _) (by positivity)
    have hlin2 : ((38 * (c / (2 * Real.log 5)) + 3 / Real.log 2) * K) * Real.log (n : ℝ) ≤
        C * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hC_ge2 (le_of_lt hlogn_pos)
    have _ := hc1
    linarith

/-- Corollary `cor:generalize-3` (`main.tex:551-557`), full unknown-`n` version: for any constant
`0 < c < 1` and `α > 0`, there exists a single deterministic online coloring algorithm (not knowing
`n` in advance) and a constant `C > 0` such that for every `n ≥ 2` and every `n`-vertex graph `G`
with odd girth at least `α * n ^ c`, `A` properly colors `G` using at most `C * log n` colors. -/
theorem cor_generalize_3 {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα : 0 < α) :
    ∃ (A : OnlineColoringAlg) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n →
        oddGirthGeReal G (α * (n : ℝ) ^ c) →
        A.ValidOn G ∧ (A.numColors G : ℝ) ≤ C * Real.log (n : ℝ) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  -- Pick `j₀ ≥ 1` so `7 ≤ α * (sqCap j₀)^(c / 4)`
  obtain ⟨j₀', hj₀'⟩ := sqCap_gt ⌈(7 / α) ^ (4 / c)⌉₊
  let j₀ : ℕ := max 1 j₀'
  have hj₀_pos : 1 ≤ j₀ := le_max_left 1 j₀'
  let kOf : ℕ → ℕ := fun j ↦ ⌊(c / 4) * (Real.log (sqCap j : ℝ) / Real.log 5)⌋₊
  let A : OnlineColoringAlg := ⟨sqPhaseColor j₀ kOf⟩
  let K : ℝ := Real.exp (8 * Real.log 5 / c)
  have hK_pos : 0 < K := Real.exp_pos _
  let B₁ : ℝ := (38 * (c / 4) * (Real.log 2 / Real.log 5) + 3) * K
  have hB₁_pos : 0 < B₁ := by positivity
  let C : ℝ := ((sqCap j₀ : ℝ) + 4 * B₁) / Real.log 2
  have hC_pos : 0 < C := by positivity
  -- Verify for every `j ≥ j₀`: `oddGirthBound (kOf j) ≤ α * (sqCap j)^(c / 2)`
  have hog_phase : ∀ j : ℕ, j₀ ≤ j →
      (oddGirthBound (kOf j) : ℝ) ≤ α * (sqCap j : ℝ) ^ (c / 2) := by
    intro j hj
    have hM2 : (2 : ℝ) ≤ (sqCap j : ℝ) := by exact_mod_cast two_le_sqCap j
    have hM_pos : (0 : ℝ) < (sqCap j : ℝ) := by linarith
    have hk_le : (kOf j : ℝ) ≤ (c / 4) * (Real.log (sqCap j : ℝ) / Real.log 5) :=
      Nat.floor_le (by
        have : 0 ≤ Real.log (sqCap j : ℝ) := Real.log_nonneg (by linarith)
        positivity)
    have h5k_le : (5 : ℝ) ^ (kOf j) ≤ (sqCap j : ℝ) ^ (c / 4) := by
      have h5k_eq : (5 : ℝ) ^ (kOf j) = Real.exp ((kOf j : ℝ) * Real.log 5) := by
        rw [← Real.rpow_natCast (5 : ℝ) (kOf j), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5),
          mul_comm]
      have hMc_eq : (sqCap j : ℝ) ^ (c / 4) = Real.exp ((c / 4) * Real.log (sqCap j : ℝ)) := by
        rw [Real.rpow_def_of_pos hM_pos, mul_comm]
      rw [h5k_eq, hMc_eq]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hk_le (le_of_lt hlog5_pos)
      rwa [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlog5_pos)] at hmul
    have hMc4_ge1 : (1 : ℝ) ≤ (sqCap j : ℝ) ^ (c / 4) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h7_le : (7 : ℝ) ≤ α * (sqCap j : ℝ) ^ (c / 4) := by
      have hceil_le : (7 / α) ^ (4 / c) ≤ (sqCap j : ℝ) := by
        have h1 : ⌈(7 / α) ^ (4 / c)⌉₊ ≤ sqCap j :=
          (le_of_lt hj₀').trans (sqCap_mono ((le_max_right 1 j₀').trans hj))
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hpow := Real.rpow_le_rpow (by positivity) hceil_le (by positivity : (0 : ℝ) ≤ c / 4)
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 7 / α)] at hpow
      have hexp : (4 / c) * (c / 4) = 1 := by field_simp [ne_of_gt hc0]
      rw [hexp, Real.rpow_one] at hpow
      have := mul_le_mul_of_nonneg_left hpow (le_of_lt hα)
      rwa [mul_div_cancel₀ _ (ne_of_gt hα)] at this
    rw [oddGirthBound_real (kOf j)]
    have hprod : (sqCap j : ℝ) ^ (c / 4) * (sqCap j : ℝ) ^ (c / 4) = (sqCap j : ℝ) ^ (c / 2) := by
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    nlinarith
  -- Verify phase `j ≥ j₀` color bound: `(38 * kOf j + 3) * (sqCap j)^(2 / (kOf j + 4)) ≤ B₁ * 2^j`
  have hphase_cols : ∀ j : ℕ, j₀ ≤ j →
      (38 * (kOf j : ℝ) + 3) * (sqCap j : ℝ) ^ ((2 : ℝ) / ((kOf j : ℝ) + 4)) ≤
        B₁ * (2 ^ j : ℝ) := by
    intro j _
    have hM2 : (2 : ℝ) ≤ (sqCap j : ℝ) := by exact_mod_cast two_le_sqCap j
    have hM_pos : (0 : ℝ) < (sqCap j : ℝ) := by linarith
    have hlogM_pos : 0 < Real.log (sqCap j : ℝ) := Real.log_pos (by linarith)
    have hpow_le : (sqCap j : ℝ) ^ ((2 : ℝ) / ((kOf j : ℝ) + 4)) ≤ K := by
      have hk_gt : (c / 4) * (Real.log (sqCap j : ℝ) / Real.log 5) < (kOf j : ℝ) + 4 := by
        have := Nat.lt_floor_add_one ((c / 4) * (Real.log (sqCap j : ℝ) / Real.log 5))
        linarith
      have hlhs_pos : 0 < (c / 4) * (Real.log (sqCap j : ℝ) / Real.log 5) := by positivity
      rw [Real.rpow_def_of_pos hM_pos]
      apply Real.exp_le_exp.mpr
      have hdiv : (2 : ℝ) / ((kOf j : ℝ) + 4) ≤
          2 / ((c / 4) * (Real.log (sqCap j : ℝ) / Real.log 5)) :=
        div_le_div_of_nonneg_left (by norm_num) hlhs_pos (le_of_lt hk_gt)
      have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hlogM_pos)
      have hsimp : Real.log (sqCap j : ℝ) *
          (2 / ((c / 4) * (Real.log (sqCap j : ℝ) / Real.log 5))) = 8 * Real.log 5 / c := by
        field_simp [ne_of_gt hc0, ne_of_gt hlogM_pos, ne_of_gt hlog5_pos]
        ring
      rwa [hsimp] at hmul
    have hk_le : (kOf j : ℝ) ≤ (c / 4) * ((2 ^ j : ℝ) * Real.log 2 / Real.log 5) := by
      rw [← sqCap_real_log j]
      exact Nat.floor_le (by positivity)
    have h2j_ge1 : (1 : ℝ) ≤ (2 ^ j : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ j)
    have hcoeff : 38 * (kOf j : ℝ) + 3 ≤
        (38 * (c / 4) * (Real.log 2 / Real.log 5) + 3) * (2 ^ j : ℝ) := by
      have hrew : (c / 4) * ((2 ^ j : ℝ) * Real.log 2 / Real.log 5) =
          ((c / 4) * (Real.log 2 / Real.log 5)) * (2 ^ j : ℝ) := by ring
      rw [hrew] at hk_le
      nlinarith
    calc (38 * (kOf j : ℝ) + 3) * (sqCap j : ℝ) ^ ((2 : ℝ) / ((kOf j : ℝ) + 4))
        ≤ ((38 * (c / 4) * (Real.log 2 / Real.log 5) + 3) * (2 ^ j : ℝ)) * K :=
          mul_le_mul hcoeff hpow_le (Real.rpow_nonneg (le_of_lt hM_pos) _) (by positivity)
      _ = B₁ * (2 ^ j : ℝ) := by dsimp only [B₁]; ring
  refine ⟨A, C, hC_pos, fun n G hn2 hG ↦ ?_⟩
  let Vj (j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v ↦ sqPhase v.1 = j)
  have hle_cap : ∀ j : ℕ, (Vj j).card ≤ sqCap j := fun j ↦ by
    have himg : (Vj j).image Fin.val ⊆ Finset.range (sqCap j) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr ((Finset.mem_filter.mp hv).2 ▸ lt_sqCap_sqPhase v.1)
    calc (Vj j).card = ((Vj j).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range (sqCap j)).card := Finset.card_le_card himg
      _ = sqCap j := Finset.card_range _
  -- For any nonempty phase `j ≥ j₀`, `Gj` has odd girth at least `oddGirthBound (kOf j)`
  have hphase_og : ∀ j : ℕ, j₀ ≤ j → (Vj j).Nonempty →
      let ej : Fin (Vj j).card ↪o Fin n := (Vj j).orderEmbOfFin rfl
      let Gj : SimpleGraph (Fin (sqCap j)) := isolatedPad (hle_cap j) (G.comap ej.toEmbedding)
      ((oddGirthBound (kOf j) : ℕ) : ℕ∞) ≤ Gj.eoddGirth := by
    intro j hj ⟨v, hv⟩ ej Gj
    have hvj : sqPhase v.1 = j := (Finset.mem_filter.mp hv).2
    have hj_pos : 0 < sqPhase v.1 := by omega
    have hpred_lt : sqCap (j - 1) < n :=
      lt_of_le_of_lt (hvj ▸ sqCap_pred_le_of_sqPhase_pos hj_pos) v.2
    have hM_sq : (sqCap j : ℝ) = (sqCap (j - 1) : ℝ) ^ 2 := by
      have hsucc : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hsucc, sqCap_succ]
      push_cast; ring
    have hM_half : (sqCap j : ℝ) ^ (c / 2) ≤ (n : ℝ) ^ c := by
      have hlt_real : (sqCap (j - 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hpred_lt
      have hbase_nn : (0 : ℝ) ≤ (sqCap (j - 1) : ℝ) := Nat.cast_nonneg _
      have hsq_rpow : (sqCap j : ℝ) ^ (c / 2) = (sqCap (j - 1) : ℝ) ^ c := by
        rw [hM_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase_nn]
        congr 1; ring
      rw [hsq_rpow]
      exact Real.rpow_le_rpow hbase_nn hlt_real (le_of_lt hc0)
    have hG_og : ((oddGirthBound (kOf j) : ℕ) : ℕ∞) ≤ G.eoddGirth := by
      rw [← oddGirthGeReal_nat_iff]
      exact hG.mono ((hog_phase j hj).trans (mul_le_mul_of_nonneg_left hM_half (le_of_lt hα)))
    have hcont : G.comap ej.toEmbedding ⊑ G := ⟨⟨⟨ej.toEmbedding, fun {_ _} h ↦ h⟩, ej.injective⟩⟩
    have hGj_ge : G.eoddGirth ≤ Gj.eoddGirth := by
      rw [eoddGirth_isolatedPad]
      exact hcont.eoddGirth_le
    exact hG_og.trans hGj_ge
  -- Prove properness and color bound
  constructor
  · rw [OnlineColoringAlg.validOn_iff]
    intro u v huv heq
    by_cases hju : sqPhase u.1 < j₀
    · by_cases hjv : sqPhase v.1 < j₀
      · rw [OnlineColoringAlg.run_apply, OnlineColoringAlg.run_apply] at heq
        simp only [A, sqPhaseColor, hju, hjv, ↓reduceDIte] at heq
        have hval : u.1 = v.1 := (Nat.pair_eq_pair.mp heq).2
        exact G.ne_of_adj huv (Fin.ext hval)
      · rw [OnlineColoringAlg.run_apply, OnlineColoringAlg.run_apply] at heq
        simp only [A, sqPhaseColor, hju, hjv, ↓reduceDIte] at heq
        have h0 := (Nat.pair_eq_pair.mp heq).1
        omega
    · by_cases hjv : sqPhase v.1 < j₀
      · rw [OnlineColoringAlg.run_apply, OnlineColoringAlg.run_apply] at heq
        simp only [A, sqPhaseColor, hju, hjv, ↓reduceDIte] at heq
        have h0 := (Nat.pair_eq_pair.mp heq).1
        omega
      · have hju_ge : j₀ ≤ sqPhase u.1 := Nat.le_of_not_lt hju
        have hjv_ge : j₀ ≤ sqPhase v.1 := Nat.le_of_not_lt hjv
        have hpair : sqPhase u.1 = sqPhase v.1 := by
          rw [OnlineColoringAlg.run_apply, OnlineColoringAlg.run_apply] at heq
          simp only [A, sqPhaseColor, hju, hjv, ↓reduceDIte] at heq
          have := (Nat.pair_eq_pair.mp heq).1
          omega
        set j := sqPhase u.1
        have hu_mem : u ∈ (Vj j : Set (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hv_mem : v ∈ (Vj j : Set (Fin n)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpair.symm⟩
        let ej := (Vj j).orderEmbOfFin rfl
        rw [← Finset.range_orderEmbOfFin (Vj j) rfl] at hu_mem hv_mem
        obtain ⟨ru, hru⟩ := hu_mem
        obtain ⟨rv, hrv⟩ := hv_mem
        have hrun_u := sqPhaseAlg_run_ge j₀ kOf G j hju_ge ru
        have hrun_v := sqPhaseAlg_run_ge j₀ kOf G j hju_ge rv
        change ej ru = u at hru
        change ej rv = v at hrv
        rw [← hru, ← hrv, hrun_u, hrun_v] at heq
        have hcol_eq := (Nat.pair_eq_pair.mp heq).2
        let Gj := isolatedPad (hle_cap j) (G.comap ej.toEmbedding)
        have hval_j := (kLayerOnlineColoringKnown_spec (kOf j) (sqCap j) Gj
          (hphase_og j hju_ge ⟨ej ru, Finset.orderEmbOfFin_mem (Vj j) rfl ru⟩)).1
        have hadj_Gj : Gj.Adj (Fin.castLE (hle_cap j) ru) (Fin.castLE (hle_cap j) rv) := by
          rw [isolatedPad_adj]
          refine ⟨ru.2, rv.2, ?_⟩
          simp only [comap_adj, RelEmbedding.coe_toEmbedding]
          change G.Adj (ej ru) (ej rv)
          rw [hru, hrv]
          exact huv
        exact (OnlineColoringAlg.validOn_iff _ _).mp hval_j _ _ hadj_Gj hcol_eq
  · -- Color bound: decompose into early palette `0` and phase palettes `j + 1` (`j₀ ≤ j ≤ J`)
    let J : ℕ := sqPhase (n - 1)
    let earlyCols : Finset ℕ := (Finset.range (sqCap j₀)).image (Nat.pair 0)
    let phaseCols (j : ℕ) : Finset ℕ := (Vj j).image (A.run G)
    have hsub : Finset.univ.image (A.run G) ⊆
        earlyCols ∪ ((Finset.range (J + 1)).filter (j₀ ≤ ·)).biUnion phaseCols := by
      intro col hcol
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hcol
      rw [Finset.mem_union]
      by_cases hj : sqPhase v.1 < j₀
      · left
        rw [OnlineColoringAlg.run_apply]
        simp only [A, sqPhaseColor, hj, ↓reduceDIte]
        have hv_lt : v.1 < sqCap j₀ :=
          lt_of_lt_of_le (lt_sqCap_sqPhase v.1) (sqCap_mono (le_of_lt hj))
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hv_lt)
      · right
        rw [Finset.mem_biUnion]
        refine ⟨sqPhase v.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.le_of_not_lt hj⟩,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩
        have hleJ : sqPhase v.1 ≤ J := sqPhase_mono (Nat.le_sub_one_of_lt v.2)
        omega
    have hphase_card : ∀ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·),
        ((phaseCols j).card : ℝ) ≤ B₁ * (2 ^ j : ℝ) := by
      intro j hj_mem
      have hj_ge : j₀ ≤ j := (Finset.mem_filter.mp hj_mem).2
      by_cases hne : (Vj j).Nonempty
      · let ej := (Vj j).orderEmbOfFin rfl
        let Gj := isolatedPad (hle_cap j) (G.comap ej.toEmbedding)
        have hspec := kLayerOnlineColoringKnown_spec (kOf j) (sqCap j) Gj (hphase_og j hj_ge hne)
        have hsub_j : phaseCols j ⊆
            (Finset.univ.image ((kLayerOnlineColoringKnown (kOf j) (sqCap j)).run Gj)).image
              (Nat.pair (j + 1)) := by
          intro col hcol
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hcol
          have hv_s : v ∈ (Vj j : Set (Fin n)) := hv
          rw [← Finset.range_orderEmbOfFin (Vj j) rfl] at hv_s
          obtain ⟨r, rfl⟩ := hv_s
          rw [sqPhaseAlg_run_ge j₀ kOf G j hj_ge r]
          exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hcard_j : (phaseCols j).card ≤
            (kLayerOnlineColoringKnown (kOf j) (sqCap j)).numColors Gj := by
          rw [OnlineColoringAlg.numColors_eq]
          exact (Finset.card_le_card hsub_j).trans Finset.card_image_le
        exact ((Nat.cast_le.mpr hcard_j).trans hspec.2).trans (hphase_cols j hj_ge)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [phaseCols, hne, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
        positivity
    have hcard_nat : A.numColors G ≤
        sqCap j₀ + ∑ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·), (phaseCols j).card := by
      rw [OnlineColoringAlg.numColors_eq]
      calc (Finset.univ.image (A.run G)).card
          ≤ (earlyCols ∪ ((Finset.range (J + 1)).filter (j₀ ≤ ·)).biUnion phaseCols).card :=
            Finset.card_le_card hsub
        _ ≤ earlyCols.card +
              (((Finset.range (J + 1)).filter (j₀ ≤ ·)).biUnion phaseCols).card :=
            Finset.card_union_le _ _
        _ ≤ sqCap j₀ + ∑ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·), (phaseCols j).card :=
            Nat.add_le_add ((Finset.card_image_le).trans (by simp)) Finset.card_biUnion_le
    have hsum_le :
        ∑ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·), ((phaseCols j).card : ℝ) ≤
          2 * B₁ * (2 ^ J : ℝ) := by
      have h1 : ∑ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·), ((phaseCols j).card : ℝ) ≤
          ∑ j ∈ Finset.range (J + 1), B₁ * (2 ^ j : ℝ) := by
        calc ∑ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·), ((phaseCols j).card : ℝ)
            ≤ ∑ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·), B₁ * (2 ^ j : ℝ) :=
              Finset.sum_le_sum hphase_card
          _ ≤ ∑ j ∈ Finset.range (J + 1), B₁ * (2 ^ j : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ by positivity)
      have hgeom : ∑ j ∈ Finset.range (J + 1), (2 ^ j : ℝ) ≤ 2 * (2 ^ J : ℝ) := by
        have hnat : ∑ j ∈ Finset.range (J + 1), 2 ^ j + 1 = 2 ^ (J + 1) := by
          induction J with
          | zero => norm_num
          | succ m ihm =>
            rw [Finset.sum_range_succ, pow_succ]
            omega
        have hreal : (∑ j ∈ Finset.range (J + 1), (2 ^ j : ℝ)) + 1 = 2 * (2 ^ J : ℝ) := by
          have : ((∑ j ∈ Finset.range (J + 1), 2 ^ j + 1 : ℕ) : ℝ) = ((2 ^ (J + 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at this
          rw [pow_succ] at this
          linarith
        linarith
      calc ∑ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·), ((phaseCols j).card : ℝ)
          ≤ ∑ j ∈ Finset.range (J + 1), B₁ * (2 ^ j : ℝ) := h1
        _ = B₁ * ∑ j ∈ Finset.range (J + 1), (2 ^ j : ℝ) := (Finset.mul_sum ..).symm
        _ ≤ B₁ * (2 * (2 ^ J : ℝ)) := mul_le_mul_of_nonneg_left hgeom (le_of_lt hB₁_pos)
        _ = 2 * B₁ * (2 ^ J : ℝ) := by ring
    have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have h2J_le : (2 ^ J : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
      by_cases hJ : J = 0
      · rw [hJ, pow_zero]
        have h1 : (1 : ℝ) ≤ (2 / Real.log 2) * Real.log 2 := by
          rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]; norm_num
        exact h1.trans (mul_le_mul_of_nonneg_left hlogn_ge (by positivity))
      · have hJ_pos : 0 < J := Nat.pos_of_ne_zero hJ
        have hpred_le : sqCap (J - 1) ≤ n :=
          (sqCap_pred_le_of_sqPhase_pos hJ_pos).trans (Nat.sub_le n 1)
        have hlog_ge : Real.log (sqCap (J - 1) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by have := two_le_sqCap (J - 1); positivity) (by exact_mod_cast hpred_le)
        rw [sqCap_real_log (J - 1)] at hlog_ge
        have h2pow : (2 ^ J : ℝ) = 2 * (2 ^ (J - 1) : ℝ) := by
          have : J = (J - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        rw [h2pow, div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
        linarith
    have hcast_total : (A.numColors G : ℝ) ≤
        (sqCap j₀ : ℝ) +
          ∑ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·), ((phaseCols j).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hsq0_le : (sqCap j₀ : ℝ) ≤ ((sqCap j₀ : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
      calc (sqCap j₀ : ℝ) = ((sqCap j₀ : ℝ) / Real.log 2) * Real.log 2 :=
            (div_mul_cancel₀ _ (ne_of_gt hlog2_pos)).symm
        _ ≤ ((sqCap j₀ : ℝ) / Real.log 2) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlogn_ge (by positivity)
    have hB_bound : 2 * B₁ * (2 ^ J : ℝ) ≤ (4 * B₁ / Real.log 2) * Real.log (n : ℝ) := by
      calc 2 * B₁ * (2 ^ J : ℝ)
          ≤ 2 * B₁ * ((2 / Real.log 2) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h2J_le (by positivity)
        _ = (4 * B₁ / Real.log 2) * Real.log (n : ℝ) := by ring
    have _ := hc1
    calc (A.numColors G : ℝ)
        ≤ (sqCap j₀ : ℝ) +
            ∑ j ∈ (Finset.range (J + 1)).filter (j₀ ≤ ·), ((phaseCols j).card : ℝ) := hcast_total
      _ ≤ ((sqCap j₀ : ℝ) / Real.log 2) * Real.log (n : ℝ) +
            (4 * B₁ / Real.log 2) * Real.log (n : ℝ) := by linarith
      _ = C * Real.log (n : ℝ) := by dsimp only [C]; ring

/-! ### 5. Concrete Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Winding-number lift for walks in `cycleGraph m` (`m ≥ 3`): every walk `w` from `a` to `b`
accumulates a signed step count `s : ℤ` with `|s| ≤ w.length`, `s ≡ w.length (mod 2)`, and
`m ∣ (b - a - s)`. -/
private theorem cycleGraph_walk_winding {m : ℕ} {a b : Fin m}
    (w : (cycleGraph m).Walk a b) :
    ∃ s : ℤ, |s| ≤ (w.length : ℤ) ∧ s % 2 = (w.length : ℤ) % 2 ∧
      (m : ℤ) ∣ ((b.1 : ℤ) - (a.1 : ℤ) - s) := by
  induction w with
  | nil =>
    exact ⟨0, by simp, by simp, by simp⟩
  | @cons u v b hadj rest ih =>
    obtain ⟨s, hs_abs, hs_par, hs_dvd⟩ := ih
    rw [cycleGraph_adj'] at hadj
    have hstep : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ (m : ℤ) ∣ ((v.1 : ℤ) - (u.1 : ℤ) - d) := by
      rcases hadj with h1 | h2
      · refine ⟨-1, Or.inr rfl, ?_⟩
        have hsub : (u - v).val = (m - v.val + u.val) % m := rfl
        rw [hsub] at h1
        set q := (m - v.val + u.val) / m
        have hdiv : m * q + 1 = m - v.val + u.val := by
          have := Nat.div_add_mod (m - v.val + u.val) m
          rwa [h1] at this
        refine ⟨1 - (q : ℤ), ?_⟩
        have hv : v.val < m := v.2
        have hdiv_z : (m : ℤ) * (q : ℤ) + 1 = (m : ℤ) - (v.1 : ℤ) + (u.1 : ℤ) := by
          have : ((m * q + 1 : ℕ) : ℤ) = ((m - v.val + u.val : ℕ) : ℤ) := by exact_mod_cast hdiv
          push_cast [Nat.cast_sub (le_of_lt hv)] at this
          exact this
        linarith
      · refine ⟨1, Or.inl rfl, ?_⟩
        have hsub : (v - u).val = (m - u.val + v.val) % m := rfl
        rw [hsub] at h2
        set q := (m - u.val + v.val) / m
        have hdiv : m * q + 1 = m - u.val + v.val := by
          have := Nat.div_add_mod (m - u.val + v.val) m
          rwa [h2] at this
        refine ⟨(q : ℤ) - 1, ?_⟩
        have hu : u.val < m := u.2
        have hdiv_z : (m : ℤ) * (q : ℤ) + 1 = (m : ℤ) - (u.1 : ℤ) + (v.1 : ℤ) := by
          have : ((m * q + 1 : ℕ) : ℤ) = ((m - u.val + v.val : ℕ) : ℤ) := by exact_mod_cast hdiv
          push_cast [Nat.cast_sub (le_of_lt hu)] at this
          exact this
        linarith
    obtain ⟨d, hd, hd_dvd⟩ := hstep
    refine ⟨s + d, ?_, ?_, ?_⟩
    · rw [Walk.length_cons]
      have hd_abs : |d| = 1 := by rcases hd with rfl | rfl <;> norm_num
      have htri : |s + d| ≤ |s| + |d| := abs_add_le s d
      omega
    · rw [Walk.length_cons]
      rcases hd with rfl | rfl <;> omega
    · have heq : (b.1 : ℤ) - (u.1 : ℤ) - (s + d) =
          ((b.1 : ℤ) - (v.1 : ℤ) - s) + ((v.1 : ℤ) - (u.1 : ℤ) - d) := by ring
      rw [heq]
      exact dvd_add hs_dvd hd_dvd

/-- For every `m : ℕ`, the cycle graph `cycleGraph m` has extended odd girth at least `m`. -/
theorem cycleGraph_eoddGirth_ge (m : ℕ) :
    (m : ℕ∞) ≤ (cycleGraph m).eoddGirth := by
  rw [le_eoddGirth]
  intro a w _ hodd
  obtain ⟨s, hs_abs, hs_par, hs_dvd⟩ := cycleGraph_walk_winding w
  have hm_dvd_s : (m : ℤ) ∣ s := by
    have h0 : (a.1 : ℤ) - (a.1 : ℤ) - s = -s := by ring
    rw [h0] at hs_dvd
    exact dvd_neg.mp hs_dvd
  have hs_ne : s ≠ 0 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hm_le_abs : (m : ℤ) ≤ |s| := by
    rcases le_or_gt 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0]
      exact Int.le_of_dvd (lt_of_le_of_ne hs0 hs_ne.symm) hm_dvd_s
    · rw [abs_of_neg hs0]
      exact Int.le_of_dvd (neg_pos.mpr hs0) (dvd_neg.mpr hm_dvd_s)
  exact ENat.natCast_le_natCast.mpr (by omega)

/-- For every odd `m ≥ 3`, the cycle graph `cycleGraph m` is a non-bipartite finite simple graph
with exact extended odd girth `m`. -/
theorem cycleGraph_eoddGirth_eq_of_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    (cycleGraph m).eoddGirth = (m : ℕ∞) := by
  refine le_antisymm ?_ (cycleGraph_eoddGirth_ge m)
  obtain ⟨r, rfl⟩ := hodd
  have hr : 1 ≤ r := by omega
  have hstep : ∀ k : ℕ, (cycleGraph (2 * r + 1)).Adj
      (Fin.ofNat (2 * r + 1) k) (Fin.ofNat (2 * r + 1) (k + 1)) := by
    intro k
    rw [cycleGraph_adj']
    right
    change ((2 * r + 1 - k % (2 * r + 1) + (k + 1) % (2 * r + 1)) % (2 * r + 1)) = 1
    have hlt : k % (2 * r + 1) < 2 * r + 1 := Nat.mod_lt k (by omega)
    by_cases hwrap : k % (2 * r + 1) + 1 < 2 * r + 1
    · have hmod : (k + 1) % (2 * r + 1) = k % (2 * r + 1) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * r + 1), Nat.mod_eq_of_lt hwrap]
      rw [hmod]
      have hsum : 2 * r + 1 - k % (2 * r + 1) + (k % (2 * r + 1) + 1) = (2 * r + 1) + 1 := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have heq : k % (2 * r + 1) + 1 = 2 * r + 1 := by omega
      have hmod : (k + 1) % (2 * r + 1) = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * r + 1), heq, Nat.mod_self]
      rw [hmod]
      have hsum : 2 * r + 1 - k % (2 * r + 1) + 0 = 1 := by omega
      rw [hsum, Nat.mod_eq_of_lt (by omega)]
  let mkWalk : ∀ t : ℕ,
      (cycleGraph (2 * r + 1)).Walk (Fin.ofNat (2 * r + 1) 0) (Fin.ofNat (2 * r + 1) t) :=
    fun t ↦ Nat.recOn t .nil fun k w ↦ w.append (.cons (hstep k) .nil)
  have hlen : ∀ t : ℕ, (mkWalk t).length = t := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      change ((mkWalk k).append (.cons (hstep k) .nil)).length = k + 1
      simp [ih]
  have hend : Fin.ofNat (2 * r + 1) (2 * r + 1) = Fin.ofNat (2 * r + 1) 0 := by
    apply Fin.ext
    change (2 * r + 1) % (2 * r + 1) = 0 % (2 * r + 1)
    simp
  let cw : (cycleGraph (2 * r + 1)).Walk (Fin.ofNat (2 * r + 1) 0) (Fin.ofNat (2 * r + 1) 0) :=
    (mkWalk (2 * r + 1)).copy rfl hend
  have hcw_len : cw.length = 2 * r + 1 := by
    simp [cw, hlen]
  have hodd_cw : Odd cw.length := by rw [hcw_len]; exact ⟨r, rfl⟩
  have hle := cw.eoddGirth_le_length_of_odd hodd_cw
  simpa [hcw_len] using hle

/-- Joint non-vacuity witness for `thm_kierstead`, `thm_main_1`, `thm_generalize_2`, and
`thm_generalize_1`: for every `k : ℕ`, `cycleGraph (oddGirthBound k)` is a non-empty, non-complete,
non-bipartite finite graph with exact extended odd girth `(11 / 2) * 5 ^ k + 3 / 2`. -/
theorem witness_oddGirthBound (k : ℕ) :
    let m := oddGirthBound k
    (cycleGraph m).eoddGirth = (m : ℕ∞) ∧
      oddGirthGeReal (cycleGraph m) ((11 / 2 : ℝ) * (5 : ℝ) ^ k + 3 / 2) ∧
      cycleGraph m ≠ ⊥ ∧ cycleGraph m ≠ ⊤ := by
  set m := oddGirthBound k
  have hm7 : 7 ≤ m := seven_le_oddGirthBound k
  have heq : (cycleGraph m).eoddGirth = (m : ℕ∞) :=
    cycleGraph_eoddGirth_eq_of_odd (by omega) (odd_oddGirthBound k)
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [← oddGirthBound_real k, oddGirthGeReal_nat_iff, heq]
  · intro hbot
    have : (cycleGraph m).eoddGirth = ⊤ := by rw [hbot, eoddGirth_bot]
    rw [heq] at this
    exact ENat.natCast_ne_top m this
  · intro htop
    have : (cycleGraph m).eoddGirth = 3 := by
      rw [htop]
      exact eoddGirth_top (by simp; omega)
    rw [heq] at this
    have hnat : m = 3 := by exact_mod_cast this
    omega

/-- Joint non-vacuity witness for `prop_girth_ff`: the 5-cycle `cycleGraph 5` is non-acyclic,
non-empty, non-complete, and satisfies `(5 : ℕ∞) ≤ (cycleGraph 5).egirth`. -/
theorem witness_cycleGraph_five_egirth :
    (5 : ℕ∞) ≤ (cycleGraph 5).egirth ∧ cycleGraph 5 ≠ ⊥ ∧ cycleGraph 5 ≠ ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [le_egirth]
    intro a w hw
    by_contra hlt
    have hw_lt : w.length < 5 := by
      have : ¬ (5 ≤ w.length) := fun h ↦ hlt (ENat.natCast_le_natCast.mpr h)
      omega
    have hw_ge : 3 ≤ w.length := hw.three_le_length
    have hne3 : w.length ≠ 3 := by
      intro h3
      have hle : (cycleGraph 5).eoddGirth ≤ ((3 : ℕ) : ℕ∞) := by
        simpa [h3] using hw.eoddGirth_le_length (h3 ▸ (by decide : Odd 3))
      have h5 : ((5 : ℕ) : ℕ∞) ≤ (cycleGraph 5).eoddGirth := cycleGraph_eoddGirth_ge 5
      have h53 : 5 ≤ 3 := ENat.natCast_le_natCast.mp (h5.trans hle)
      omega
    have h4 : w.length = 4 := by omega
    have hno4 : ∀ a b c d : Fin 5, (cycleGraph 5).Adj a b → (cycleGraph 5).Adj b c →
        (cycleGraph 5).Adj c d → (cycleGraph 5).Adj d a →
        b ≠ c → b ≠ d → b ≠ a → c ≠ d → c ≠ a → d ≠ a → False := by decide
    rcases w with _ | ⟨hab, _ | ⟨hbc, _ | ⟨hcd, _ | ⟨hda, _ | _⟩⟩⟩⟩
    · simp at h4
    · simp at h4
    · simp at h4
    · simp at h4
    · have hnd := hw.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases hnd with ⟨⟨hbc_ne, hbd_ne, hba_ne⟩, ⟨hcd_ne, hca_ne⟩, hda_ne, _⟩
      exact hno4 _ _ _ _ hab hbc hcd hda hbc_ne hbd_ne hba_ne hcd_ne hca_ne hda_ne
    · simp at h4
  · intro hbot
    have h01 : (cycleGraph 5).Adj 0 1 := by rw [cycleGraph_adj']; decide
    rw [hbot] at h01
    exact h01
  · intro htop
    have h02 : ¬ (cycleGraph 5).Adj 0 2 := by rw [cycleGraph_adj']; decide
    rw [htop] at h02
    exact h02 (by decide)

/-- Joint non-vacuity witness for `ValidGroupInstance` (`thm_group_coloring_1`): a 3-vertex path
`0 — 1 — 2` with two groups (`0, 2` in group `0` and `1` in group `1`) is a nontrivial valid
online group coloring instance with parameter `Δ = 1`. -/
theorem witness_validGroupInstance :
    let G : SimpleGraph (Fin 3) :=
      { Adj := fun u v ↦ (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
          (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1)
        symm := ⟨fun _ _ h ↦ by omega⟩
        loopless := ⟨fun _ h ↦ by omega⟩ }
    let grp : Fin 3 → ℕ := fun v ↦ v.1 % 2
    ValidGroupInstance G grp 1 ∧ G ≠ ⊥ ∧ G ≠ ⊤ := by
  intro G grp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v huv
    change (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
      (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) at huv
    simp only [grp]
    omega
  · intro t
    have hsub : groupNeighborsAt G grp t ⊆ {1 - t.1 % 2} := by
      intro j hj
      rw [mem_groupNeighborsAt] at hj
      obtain ⟨u, v, -, -, hgv, hgu, hadj⟩ := hj
      simp only [Finset.mem_singleton]
      simp only [grp] at hgv hgu
      change (v.1 = 0 ∧ u.1 = 1) ∨ (v.1 = 1 ∧ u.1 = 0) ∨
        (v.1 = 1 ∧ u.1 = 2) ∨ (v.1 = 2 ∧ u.1 = 1) at hadj
      omega
    have hcard : (groupNeighborsAt G grp t).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hcard
  · intro hbot
    have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    rw [hbot] at h01
    exact h01
  · intro htop
    have h02 : ¬ G.Adj 0 2 := by
      intro h
      change (0 = 0 ∧ 2 = 1) ∨ (0 = 1 ∧ 2 = 0) ∨ (0 = 1 ∧ 2 = 2) ∨ (0 = 2 ∧ 2 = 1) at h
      omega
    rw [htop] at h02
    exact h02 (by decide)

/-- Joint non-vacuity witness for `ValidSubroutineInput` (`lem_general_b`, `lem_general_c`): on the
non-bipartite 7-cycle `cycleGraph 7`, adding the 2-vertex base `{0, 2}` (which has even-diameter
`2`) followed by two distinct queries `(1, 0)` and `(3, 0)` forms a valid `(1, 2)`-subroutine input
on a graph with odd girth `7 = 2 + 5`. -/
theorem witness_validSubroutineInput :
    let G := cycleGraph 7
    let es : List (SubroutineEvent (Fin 7)) :=
      [.baseAdd {0, 2}, .query 1 0, .query 3 0]
    ((2 + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth ∧ ValidSubroutineInput G 1 2 es := by
  intro G es
  refine ⟨cycleGraph_eoddGirth_ge 7, ?_⟩
  have h01 : G.Adj 0 1 := by rw [cycleGraph_adj']; decide
  have h12 : G.Adj 1 2 := by rw [cycleGraph_adj']; decide
  have h23 : G.Adj 2 3 := by rw [cycleGraph_adj']; decide
  refine
    { baseCount_le := by simp [es]
      base_evenDiam := by
        intro X hX
        simp only [es, basesOf_cons_baseAdd, basesOf_cons_query, basesOf_nil,
          List.mem_singleton] at hX
        subst hX
        rw [evenDiam_le_nat_iff]
        intro s hs t ht
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hs ht
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · exact ⟨.nil, by simp, by simp⟩
        · exact ⟨.cons h01 (.cons h12 .nil), ⟨1, rfl⟩, by simp⟩
        · exact ⟨.cons h12.symm (.cons h01.symm .nil), ⟨1, rfl⟩, by simp⟩
        · exact ⟨.nil, by simp, by simp⟩
      queried_nodup := by
        simp [es]
      query_adj := by
        intro k hk v idx heq
        have hk3 : k < 3 := by simpa [es] using hk
        interval_cases k
        · simp [es] at heq
        · simp only [es, List.getElem_cons_succ, List.getElem_cons_zero,
            SubroutineEvent.query.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          refine ⟨by simp [es], 0, by simp [es], h01.symm⟩
        · simp only [es, List.getElem_cons_succ, List.getElem_cons_zero,
            SubroutineEvent.query.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          refine ⟨by simp [es], 2, by simp [es], h23.symm⟩ }

end Papers.arxiv_2604_27690
