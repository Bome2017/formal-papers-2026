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

public import Papers.arxiv_2604_27690.PartB
public import Papers.arxiv_2604_27690.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `O(n^(2/5))`-Color Algorithm for Odd Girth at Least 29 (Section 4)

This module formalizes Section 4 of H. Yoneda and M. Yoneda,
*Online Coloring for Graphs of Large Odd Girth* (`arXiv:2604.27690`, `main.tex:298-491`), proving
that graphs of odd girth at least `29` can be deterministically colored online with `O(n^(2/5))`
colors (Theorem `thm:main-1`).

## Main definitions

* `algMain04`: Algorithm `alg:main-0.4` (`main.tex:389-409`), the Part B instantiation with
  `Δ = 6 * n^(1/5)`, `S₁ = subroutineDirectAlg`, and `GC = groupColorAlg`.

## Main results

* `lem_special_base_case`: Lemma `lem:special-base-case` (`main.tex:310-312`).
* `lem_special_part_b`: Lemma `lem:special-part-b` (`main.tex:348-350`).
* `lem_x2_diameter`: Lemma `lem:x2-diameter` (`main.tex:421-423`).
* `lem_x2_dist3`: Lemma `lem:x2-dist3` (`main.tex:447-449`).
* `lem_x2_size`: Lemma `lem:x2-size` (`main.tex:459-461`).
* `lem_special_valid`: Lemma `lem:special-valid` (`main.tex:467-469`).
* `lem_special_part_a`: Lemma `lem:special-part-a` (`main.tex:477-479`).
* `thm_main_1`: Theorem `thm:main-1` (`main.tex:485-487`).
-/

public section

namespace Papers.arxiv_2604_27690

open SimpleGraph

/-! ### 1. Arithmetic Helpers for Fifth-Root Powers -/

private theorem rpow_three_fifths_div_one_fifth {n : ℕ} (hn : 1 ≤ n) :
    6 * (n : ℝ) ^ ((3 : ℝ) / 5) / (6 * (n : ℝ) ^ ((1 : ℝ) / 5)) = (n : ℝ) ^ ((2 : ℝ) / 5) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hn_pos _
  rw [mul_div_mul_left _ _ (by norm_num : (6 : ℝ) ≠ 0)]
  rw [← Real.rpow_sub hn_pos]
  norm_num

private theorem rpow_one_fifth_sq {n : ℕ} :
    (6 * (n : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 = 36 * (n : ℝ) ^ ((2 : ℝ) / 5) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [mul_pow, show (6 : ℝ) ^ 2 = 36 by norm_num]
  congr 1
  rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 5)) 2, ← Real.rpow_mul hn0]
  norm_num

private theorem rpow_two_fifths_ge_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.one_le_rpow h1 (by norm_num)

private theorem div_ceil_rpow_two_fifths_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 5) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h25_pos : (0 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hn_pos _
  have hceil_ge : (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hceil_pos : (0 : ℝ) < (⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ : ℝ) := lt_of_lt_of_le h25_pos hceil_ge
  rw [div_le_iff₀ hceil_pos]
  calc (n : ℝ)
      = (n : ℝ) ^ ((3 : ℝ) / 5 + (2 : ℝ) / 5) := by norm_num
    _ = (n : ℝ) ^ ((3 : ℝ) / 5) * (n : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_add hn_pos _ _
    _ ≤ (n : ℝ) ^ ((3 : ℝ) / 5) * (⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_left hceil_ge (le_of_lt (Real.rpow_pos_of_pos hn_pos _))

private theorem rpow_two_fifths_unbdd (C : ℝ) (hC : 0 < C) :
    ∀ M : ℝ, ∃ n : ℕ, M < C * (n : ℝ) ^ ((2 : ℝ) / 5) := by
  intro M
  let k : ℕ := ⌈max 1 (M / C + 1)⌉₊
  refine ⟨k ^ 5, ?_⟩
  have hk_ge : max 1 (M / C + 1) ≤ (k : ℝ) := Nat.le_ceil _
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := (le_max_left _ _).trans hk_ge
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have hpow : ((k ^ 5 : ℕ) : ℝ) ^ ((2 : ℝ) / 5) = (k : ℝ) ^ 2 := by
    push_cast
    rw [← Real.rpow_natCast (k : ℝ) 5, ← Real.rpow_mul hk0]
    norm_num
  rw [hpow]
  have hMC : M / C + 1 ≤ (k : ℝ) := (le_max_right _ _).trans hk_ge
  have hlt : M / C < (k : ℝ) ^ 2 := by nlinarith
  have hmul := mul_lt_mul_of_pos_left hlt hC
  rwa [mul_div_cancel₀ _ (ne_of_gt hC)] at hmul

/-! ### 2. Part A and Part C Specializations -/

/-- Lemma `lem:special-base-case` (`main.tex:310-312`): for graphs with odd girth at least `29`,
if there exists a family of deterministic algorithms solving the `(n^(3/5), 2)`-subroutine with
`O(n^(2/5))` colors, then there exists a deterministic online coloring algorithm (not knowing `n`
in advance) using `O(n^(2/5))` colors. -/
theorem lem_special_base_case {C : ℝ} (hC : 0 < C)
    (S : ∀ n : ℕ, SubroutineAlg (Fin n))
    (hS : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (SubroutineEvent (Fin n))),
      (29 : ℕ∞) ≤ G.eoddGirth →
      ValidSubroutineInput G ((n : ℝ) ^ ((3 : ℝ) / 5)) 2 es →
      (S n).ValidOn G es ∧ ((S n).numColors G es : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 5)) :
    ∃ (A : OnlineColoringAlg) (C' : ℝ), 0 < C' ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (29 : ℕ∞) ≤ G.eoddGirth →
        A.ValidOn G ∧ (A.numColors G : ℝ) ≤ C' * (n : ℝ) ^ ((2 : ℝ) / 5) := by
  let algFor : ℕ → OnlineColoringAlg := fun n ↦
    if n = 0 then firstFitAlg
    else partAReduceAlg n ⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ (S n)
  let f : ℕ → ℝ := fun n ↦ (C + 2) * (n : ℝ) ^ ((2 : ℝ) / 5)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ by
    have : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have : 0 ≤ C + 2 := by linarith
    positivity
  have hf_mono : Monotone f := by
    intro a b hab
    dsimp only [f]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) (by norm_num)
  have hf_unbdd : ∀ M : ℝ, ∃ n : ℕ, M < f n := rpow_two_fifths_unbdd (C + 2) (by linarith)
  have halg : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), oddGirthClass 29 n G →
      (algFor n).ValidOn G ∧ ((algFor n).numColors G : ℝ) ≤ f n := by
    intro n G hG
    rw [oddGirthClass_iff] at hG
    by_cases hn : n = 0
    · subst hn
      refine ⟨OnlineColoringAlg.validOn_zero _ G, ?_⟩
      simp [f, OnlineColoringAlg.numColors_zero]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hceil_pos : 1 ≤ ⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := rpow_two_fifths_ge_one hn1
        exact Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          have := Nat.le_ceil ((n : ℝ) ^ ((2 : ℝ) / 5))
          rw [h0] at this
          norm_num at this
          linarith)
      obtain ⟨hvalid_es, hred⟩ := partAReduceAlg_spec hceil_pos (S n) G
      have hvalid_sub : ValidSubroutineInput G ((n : ℝ) ^ ((3 : ℝ) / 5)) 2
          (partAStateAt n ⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ (S n) G n le_rfl).subEvents :=
        { baseCount_le := hvalid_es.baseCount_le.trans (div_ceil_rpow_two_fifths_le hn1)
          base_evenDiam := hvalid_es.base_evenDiam
          queried_nodup := hvalid_es.queried_nodup
          query_adj := hvalid_es.query_adj }
      obtain ⟨hS_valid, hS_cols⟩ := hS n G _ hG hvalid_sub
      obtain ⟨hvalid_out, hcols_out⟩ := hred hS_valid
      have halg_eq : algFor n = partAReduceAlg n ⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ (S n) := by
        simp [algFor, hn]
      rw [halg_eq]
      refine ⟨hvalid_out, ?_⟩
      have hceil_lt : (⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 5) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := rpow_two_fifths_ge_one hn1
      have hcast : ((partAReduceAlg n ⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ (S n)).numColors G : ℝ) ≤
          (⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ : ℝ) +
            ((S n).numColors G
              (partAStateAt n ⌈(n : ℝ) ^ ((2 : ℝ) / 5)⌉₊ (S n) G n le_rfl).subEvents : ℝ) := by
        exact_mod_cast hcols_out
      dsimp only [f]
      linarith
  obtain ⟨A, hA⟩ := lem_n_is_known (oddGirthClass 29) (oddGirthClass_isHereditary 29)
    (oddGirthClass_closedUnderIsolatedPad 29) f hf_nonneg hf_mono hf_unbdd algFor halg
  refine ⟨A, 4 * (C + 2), by linarith, fun n G hG ↦ ?_⟩
  have ⟨hv, hc⟩ := hA n G (by rwa [oddGirthClass_iff])
  refine ⟨hv, ?_⟩
  dsimp only [f] at hc
  linarith

/-- Lemma `lem:special-part-b` (`main.tex:348-350`): for graphs with odd girth at least `29`,
`subroutineDirectAlg` deterministically solves the `(n^(2/5), 24)`-subroutine using at most
`n^(2/5)` colors. -/
theorem lem_special_part_b (n : ℕ) :
    ∃ S : SubroutineAlg (Fin n),
      ∀ (G : SimpleGraph (Fin n)) (es : List (SubroutineEvent (Fin n))),
        (29 : ℕ∞) ≤ G.eoddGirth →
        ValidSubroutineInput G ((n : ℝ) ^ ((2 : ℝ) / 5)) 24 es →
        S.ValidOn G es ∧ (S.numColors G es : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) :=
  ⟨subroutineDirectAlg (Fin n), fun _ _ hg hvalid ↦ lem_general_c hg hvalid⟩

/-! ### 3. Algorithm `alg:main-0.4` and Section 4.5 Correctness Lemmas -/

/-- Algorithm `alg:main-0.4` (`main.tex:389-409`): deterministic solver for the
`(n^(3/5), 2)`-subroutine using `Δ = 6 * n^(1/5)`, the direct solver for the
`(n^(2/5), 24)`-subroutine `S₁`, and `groupColorAlg` for online group coloring. -/
noncomputable def algMain04 (n : ℕ) : SubroutineAlg (Fin n) :=
  partBAlg (6 * (n : ℝ) ^ ((1 : ℝ) / 5)) (subroutineDirectAlg (Fin n)) groupColorAlg

/-- Helper: execution state of `algMain04 n` on event sequence `es`. -/
noncomputable def algMain04Run (n : ℕ) (G : SimpleGraph (Fin n))
    (es : List (SubroutineEvent (Fin n))) : PartBState (Fin n) :=
  partBRun (6 * (n : ℝ) ^ ((1 : ℝ) / 5)) (subroutineDirectAlg (Fin n)) groupColorAlg G es

/-- Lemma `lem:x2-diameter` (`main.tex:421-423`): every base added to the `(n^(2/5), 24)`-subroutine
`S₁` by `algMain04 n` has even-diameter at most `24`. -/
theorem lem_x2_diameter {n : ℕ} {G : SimpleGraph (Fin n)}
    (hg : (29 : ℕ∞) ≤ G.eoddGirth) {es : List (SubroutineEvent (Fin n))}
    (hvalid : ValidSubroutineInput G ((n : ℝ) ^ ((3 : ℝ) / 5)) 2 es)
    {B : Finset (Fin n)} (hB : B ∈ basesOf (algMain04Run n G es).subEvents) :
    evenDiam G (B : Set (Fin n)) ≤ (24 : ℕ∞) := by
  have hg7 : ((2 + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth :=
    (ENat.natCast_le_natCast.mpr (by omega : 2 + 5 ≤ 29)).trans hg
  exact partB_bases_evenDiam_le _ _ _ hg7 hvalid hB

/-- Lemma `lem:x2-dist3` (`main.tex:447-449`): any two distinct centers `z_a, z_b` logged in
Step 2-b of `algMain04 n` are at distance at least `3` apart in the final graph `H⁺`. -/
theorem lem_x2_dist3 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hg : (29 : ℕ∞) ≤ G.eoddGirth) {es : List (SubroutineEvent (Fin n))}
    (hvalid : ValidSubroutineInput G ((n : ℝ) ^ ((3 : ℝ) / 5)) 2 es)
    {a b : ℕ} (ha : a < (algMain04Run n G es).step2bLog.length)
    (hb : b < (algMain04Run n G es).step2bLog.length) (hab : a ≠ b) :
    let st := algMain04Run n G es
    let H := HPlus st.bases.length st.yPrime G
    let za := (st.step2bLog[a]).1
    let zb := (st.step2bLog[b]).1
    za ≠ zb ∧ ¬ H.Adj za zb ∧ ∀ m : ℕ, ¬ (H.Adj za m ∧ H.Adj m zb) := by
  have hg7 : ((2 + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth :=
    (ENat.natCast_le_natCast.mpr (by omega : 2 + 5 ≤ 29)).trans hg
  exact partB_centers_dist_ge_three _ _ _ hg7 hvalid ha hb hab

/-- Lemma `lem:x2-size` (`main.tex:459-461`): for `n ≥ 1`, at most `n^(2/5)` bases are added to
the `(n^(2/5), 24)`-subroutine `S₁` by `algMain04 n`. -/
theorem lem_x2_size {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (hg : (29 : ℕ∞) ≤ G.eoddGirth) {es : List (SubroutineEvent (Fin n))}
    (hvalid : ValidSubroutineInput G ((n : ℝ) ^ ((3 : ℝ) / 5)) 2 es) :
    ((basesOf (algMain04Run n G es).subEvents).length : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := by
  have hg7 : ((2 + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth :=
    (ENat.natCast_le_natCast.mpr (by omega : 2 + 5 ≤ 29)).trans hg
  have hΔ : 0 < 6 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have := Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 5)
    positivity
  have hle := partB_baseCount_le hΔ (subroutineDirectAlg (Fin n)) groupColorAlg hg7 hvalid
  rwa [rpow_three_fifths_div_one_fifth hn] at hle

/-- Lemma `lem:special-valid` (`main.tex:467-469`): for `n ≥ 1` and graphs with odd girth at least
`29`, both the online group coloring instance (parameter `Δ = 6 * n^(1/5)`) and the
`(n^(2/5), 24)`-subroutine input generated by `algMain04 n` are valid. -/
theorem lem_special_valid {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin n)}
    (hg : (29 : ℕ∞) ≤ G.eoddGirth) {es : List (SubroutineEvent (Fin n))}
    (hvalid : ValidSubroutineInput G ((n : ℝ) ^ ((3 : ℝ) / 5)) 2 es) :
    let st := algMain04Run n G es
    ValidGroupInstance (gcGraph st.gcList G) (gcGrp st.gcList) (6 * (n : ℝ) ^ ((1 : ℝ) / 5)) ∧
      ValidSubroutineInput G ((n : ℝ) ^ ((2 : ℝ) / 5)) 24 st.subEvents := by
  have hg7 : ((2 + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth :=
    (ENat.natCast_le_natCast.mpr (by omega : 2 + 5 ≤ 29)).trans hg
  have hΔ : 0 < 6 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have := Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 5)
    positivity
  have hv := partB_inputs_valid hΔ (subroutineDirectAlg (Fin n)) groupColorAlg hg7 hvalid
  rw [rpow_three_fifths_div_one_fifth hn] at hv
  exact hv

/-- Lemma `lem:special-part-a` (`main.tex:477-479`): for graphs with odd girth at least `29`,
`algMain04 n` deterministically solves the `(n^(3/5), 2)`-subroutine using at most `39 * n^(2/5)`
colors. -/
theorem lem_special_part_a (n : ℕ) (G : SimpleGraph (Fin n))
    (es : List (SubroutineEvent (Fin n))) (hg : (29 : ℕ∞) ≤ G.eoddGirth)
    (hvalid : ValidSubroutineInput G ((n : ℝ) ^ ((3 : ℝ) / 5)) 2 es) :
    (algMain04 n).ValidOn G es ∧
      ((algMain04 n).numColors G es : ℝ) ≤ 39 * (n : ℝ) ^ ((2 : ℝ) / 5) := by
  by_cases hn : n = 0
  · subst hn
    constructor
    · rw [SubroutineAlg.validOn_iff]
      intro _ _ _ _ v₁
      exact Fin.elim0 v₁
    · have hempty : (algMain04 0).usedColorSet G es = ∅ := by
        ext c
        simp only [SubroutineAlg.mem_usedColorSet, Finset.notMem_empty, iff_false]
        rintro ⟨_, _, v, _⟩
        exact Fin.elim0 v
      rw [SubroutineAlg.numColors_eq, hempty]
      simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hg7 : ((2 + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth :=
      (ENat.natCast_le_natCast.mpr (by omega : 2 + 5 ≤ 29)).trans hg
    have hΔ_pos : 0 < 6 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have := Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 5)
      positivity
    have ⟨hgc_valid, hsub_valid⟩ := lem_special_valid hn1 hg hvalid
    have ⟨hS₁_valid, hS₁_cols⟩ := lem_general_c hg hsub_valid
    have hGC_valid := groupColorAlg_valid (le_of_lt hΔ_pos) hgc_valid
    have hGC_cols := groupColorAlg_numColors_le (le_of_lt hΔ_pos) hgc_valid
    have ⟨hvalid_out, hcols_out⟩ := partBAlg_spec (6 * (n : ℝ) ^ ((1 : ℝ) / 5))
      (subroutineDirectAlg (Fin n)) groupColorAlg hg7 hvalid hS₁_valid hGC_valid
    refine ⟨hvalid_out, ?_⟩
    have hcast : ((algMain04 n).numColors G es : ℝ) ≤
        ((subroutineDirectAlg (Fin n)).numColors G (algMain04Run n G es).subEvents : ℝ) +
          (groupColorAlg.numColors (gcGraph (algMain04Run n G es).gcList G)
            (gcGrp (algMain04Run n G es).gcList) : ℝ) := by
      exact_mod_cast hcols_out
    have hsq := rpow_one_fifth_sq (n := n)
    have hge1 := rpow_two_fifths_ge_one hn1
    linarith

/-- Theorem `thm:main-1` (`main.tex:485-487`): for graphs with odd girth at least `29`, there
exists a deterministic online coloring algorithm (not knowing `n` in advance) that uses
`O(n^(2/5))` colors. -/
theorem thm_main_1 :
    ∃ (A : OnlineColoringAlg) (C : ℝ), 0 < C ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (29 : ℕ∞) ≤ G.eoddGirth →
        A.ValidOn G ∧ (A.numColors G : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 5) :=
  lem_special_base_case (C := 39) (by norm_num) algMain04
    (fun n G es hg hvalid ↦ lem_special_part_a n G es hg hvalid)

end Papers.arxiv_2604_27690
