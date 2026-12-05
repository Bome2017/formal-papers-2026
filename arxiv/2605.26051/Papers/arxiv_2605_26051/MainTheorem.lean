module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Combinatorics.SetFamily.PermIntersecting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2605_26051.LargeTRegime
import Papers.arxiv_2605_26051.SmallTRegime

/-!
# Main Extremal, Stability, and Conjecture-Range Theorems

Combines the small-`t` (`t ≤ n ^ 0.99`) and large-`t` (`n ^ 0.99 < t < n - n ^ (5 / 7 + ε)`)
regimes to establish Theorem `\label{thm:not_too_close}`, deduce the asymptotic resolution of
`Equiv.Perm.PermTIntersectingConjecture` for all `t < n - n ^ (5 / 7 + ε)`,
and verify non-vacuity and joint satisfiability across the equality and non-contained stability
regimes on concrete intended-domain families.

## Main declarations

- `Papers.arxiv_2605_26051.thm_not_too_close`: full statement of `\label{thm:not_too_close}` for
  every `ε > 0`, asserting an explicit `o : ℕ → ℝ` tending to `0` such that for all sufficiently
  large `n` and every `t : ℕ` with `(t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε)`, any
  `t`-intersecting permutation family `ℱ ⊆ S_n` satisfies (a) `#ℱ ≤ Equiv.Perm.maxAkCard n t` and
  (b) if `ℱ` is not contained in any `σ * akPermFamily n t k * τ` (`k ≤ (n - t) / 2`), then
  `(#ℱ : ℝ) ≤ (1 - Real.exp (-1) + o n) * Equiv.Perm.maxAkCard n t`.
- `Papers.arxiv_2605_26051.permTIntersectingConjecture_of_lt`: for every `ε > 0`, all
  sufficiently large `n`, and every `t : ℕ` with `(t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε)`,
  `Equiv.Perm.PermTIntersectingConjecture n t` holds unconditionally.
- `Papers.arxiv_2605_26051.exists_extremal_and_stability_witnesses`: concrete intended-domain
  joint-satisfiability witnesses for both parts (a) and (b) on `Equiv.Perm (Fin 4)` (`t = 2`,
  extremal translate `akPermFamily 4 2 0` and non-contained family `{1, Equiv.swap 0 1}`) and for
  arbitrary `(n, t)` (`1 ≤ t < n`, `2 * k ≤ n - t`).

## Source correspondence

From `permutations_paper_57.tex` (`arXiv:2605.26051v1`):
- `\label{conj:main}` (`L163–170`): `Equiv.Perm.PermTIntersectingConjecture` (from
  `PaperLib.Combinatorics.SetFamily.PermIntersecting`), resolved unconditionally for
  `t < n - n ^ (5 / 7 + ε)` by `permTIntersectingConjecture_of_lt`.
- `\label{thm:not_too_close}` (`L187–203`, proved in `L2294–2508`): `thm_not_too_close`.

## Formalization Notes

None for `\label{thm:not_too_close}` and `\label{conj:main}`. (In part (b) of
`\label{thm:not_too_close}`, the text writes "not contained in $\sigma \mathcal{A}_k \tau$ for any
$\sigma, \tau \in \Sigma_n$" with implicit range $0 \le k \le \lfloor (n - t) / 2 \rfloor$ as fixed
in `\label{subsec:bound_A_k}`; this is explicitly carried as `k ≤ (n - t) / 2`.)
-/

public section

namespace Papers.arxiv_2605_26051

open Equiv.Perm Finset Filter
open scoped Topology

section MainTheorem

/-- **Main Theorem**: for any `ε > 0`, there exists `o : ℕ → ℝ`
tending to `0` as `n → ∞` such that for all sufficiently large `n` and every `t : ℕ` satisfying
`(t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε)`, every `t`-intersecting permutation family
`ℱ : Finset (Equiv.Perm (Fin n))` satisfies:
1. `ℱ.card ≤ Equiv.Perm.maxAkCard n t`;
2. if `ℱ` is not contained in `Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)`
   for any `k ≤ (n - t) / 2` and `σ τ : Equiv.Perm (Fin n)`, then
   `(ℱ.card : ℝ) ≤ (1 - Real.exp (-1) + o n) * (Equiv.Perm.maxAkCard n t : ℝ)`. -/
theorem thm_not_too_close {ε : ℝ} (hε : 0 < ε) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
        (t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε) →
        ∀ ℱ : Finset (Equiv.Perm (Fin n)), Equiv.Perm.IsPermTIntersecting t ℱ →
          ℱ.card ≤ Equiv.Perm.maxAkCard n t ∧
          ((¬ ∃ (k : ℕ) (σ τ : Equiv.Perm (Fin n)), k ≤ (n - t) / 2 ∧
              ℱ ⊆ Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)) →
            (ℱ.card : ℝ) ≤ (1 - Real.exp (-1) + o n) * (Equiv.Perm.maxAkCard n t : ℝ)) := by
  obtain ⟨o₁, ho₁_tend, ho₁_ev⟩ := small_t_not_too_close
  set ε' : ℝ := min ε (1 / 4 : ℝ)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_lt : ε' < 1 / 2 := (min_le_right ε (1 / 4 : ℝ)).trans_lt (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left ε (1 / 4 : ℝ)
  obtain ⟨o₂, ho₂_tend, ho₂_ev⟩ := large_t_not_too_close hε'_pos hε'_lt
  let o : ℕ → ℝ := fun n ↦ max (o₁ n) (o₂ n)
  have ho_tend : Tendsto o atTop (𝓝 0) := by
    simpa [o, max_self] using ho₁_tend.max ho₂_tend
  refine ⟨o, ho_tend, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ho₁_ev, ho₂_ev] with n hn1 hn_small hn_large
  intro t ht_ub ℱ hℱ
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have ht_ub' : (t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε') := by
    have hpow : (n : ℝ) ^ (5 / 7 + ε') ≤ (n : ℝ) ^ (5 / 7 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith)
    linarith
  have ho₁_le : o₁ n ≤ o n := le_max_left _ _
  have ho₂_le : o₂ n ≤ o n := le_max_right _ _
  have hM_nonneg : (0 : ℝ) ≤ (Equiv.Perm.maxAkCard n t : ℝ) := Nat.cast_nonneg _
  by_cases hts : (t : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ)
  · obtain ⟨hcard, hstab⟩ := hn_small t hts ℱ hℱ
    refine ⟨hcard, fun hnot ↦ (hstab hnot).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
  · have ht_lb : (n : ℝ) ^ (99 / 100 : ℝ) < (t : ℝ) := by
      have h099 : (0.99 : ℝ) = 99 / 100 := by norm_num
      linarith [lt_of_not_ge hts, h099]
    obtain ⟨hcard, hstab⟩ := hn_large t ht_lb ht_ub' ℱ hℱ
    refine ⟨hcard, fun hnot ↦ (hstab hnot).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) hM_nonneg

/-- **Asymptotic resolution of the Deza–Frankl conjecture for
`t < n - n ^ (5 / 7 + ε)`**: for every `ε > 0`, for all sufficiently large `n` and every `t : ℕ`
with `(t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε)`, `Equiv.Perm.PermTIntersectingConjecture n t`
holds unconditionally (both the extremal bound `#ℱ ≤ maxAkCard n t` and the uniqueness assertion
that equality forces `ℱ = translateFamily σ τ (akPermFamily n t k)` for some
`k ≤ (n - t) / 2`). -/
theorem permTIntersectingConjecture_of_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ,
      (t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε) →
      Equiv.Perm.PermTIntersectingConjecture n t := by
  obtain ⟨o, ho_tend, ho_ev⟩ := thm_not_too_close hε
  filter_upwards [eventually_ge_atTop 1,
    ho_tend.eventually (eventually_lt_nhds (Real.exp_pos (-1))),
    ho_ev] with n hn1 ho_exp hmain
  intro t ht_ub
  rw [Equiv.Perm.permTIntersectingConjecture_iff]
  intro ℱ hℱ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have htn : t ≤ n := by
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (5 / 7 + ε) := Real.rpow_pos_of_pos hn_pos _
    exact_mod_cast (by linarith : (t : ℝ) ≤ (n : ℝ))
  obtain ⟨hcard, hstab⟩ := hmain t ht_ub ℱ hℱ
  refine ⟨hcard, fun heq ↦ ?_⟩
  have hM_pos : 0 < Equiv.Perm.maxAkCard n t :=
    lt_of_lt_of_le (Nat.factorial_pos (n - t)) (Equiv.Perm.factorial_sub_le_maxAkCard htn)
  have hM_pos_r : (0 : ℝ) < (Equiv.Perm.maxAkCard n t : ℝ) := by exact_mod_cast hM_pos
  have hex : ∃ (k : ℕ) (σ τ : Equiv.Perm (Fin n)), k ≤ (n - t) / 2 ∧
      ℱ ⊆ Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k) := by
    by_contra hnot
    have hlt_one : 1 - Real.exp (-1) + o n < 1 := by linarith [ho_exp]
    have hstrict : (1 - Real.exp (-1) + o n) * (Equiv.Perm.maxAkCard n t : ℝ) <
        (Equiv.Perm.maxAkCard n t : ℝ) :=
      (mul_lt_mul_of_pos_right hlt_one hM_pos_r).trans_eq (one_mul _)
    have hℱ_lt : (ℱ.card : ℝ) < (Equiv.Perm.maxAkCard n t : ℝ) :=
      (hstab hnot).trans_lt hstrict
    have heq_r : (ℱ.card : ℝ) = (Equiv.Perm.maxAkCard n t : ℝ) := by exact_mod_cast heq
    linarith
  obtain ⟨k, σ, τ, hk, hsub⟩ := hex
  have hcard_le : (Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)).card ≤
      ℱ.card := by
    calc (Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily n t k)).card
        = (Equiv.Perm.akPermFamily n t k).card := Equiv.Perm.card_translateFamily σ τ _
      _ ≤ Equiv.Perm.maxAkCard n t := Equiv.Perm.card_akPermFamily_le_maxAkCard hk
      _ = ℱ.card := heq.symm
  exact ⟨k, hk, σ, τ, Finset.eq_of_subset_of_card_le hsub hcard_le⟩

private lemma fin5_witness_helper :
    let π₀ : Equiv.Perm (Fin 5) := Equiv.addRight (1 : Fin 5)
    let π₁ : Equiv.Perm (Fin 5) := Equiv.swap 3 4
    let π₂ : Equiv.Perm (Fin 5) := Equiv.swap 2 3
    let π₃ : Equiv.Perm (Fin 5) := Equiv.swap 1 2
    let ℱ : Finset (Equiv.Perm (Fin 5)) := {π₀, π₁, π₂, π₃}
    ℱ.card = 4 ∧
    Equiv.Perm.IsPermTIntersecting 1 ℱ ∧
    (∀ (k : ℕ) (σ τ : Equiv.Perm (Fin 5)), k ≤ (5 - 1) / 2 →
      ¬ ℱ ⊆ Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily 5 1 k)) := by
  intro π₀ π₁ π₂ π₃ ℱ
  have hne01 : π₀ ≠ π₁ := fun h ↦
    absurd (DFunLike.congr_fun h 0) (by dsimp [π₀, π₁]; decide)
  have hne02 : π₀ ≠ π₂ := fun h ↦
    absurd (DFunLike.congr_fun h 0) (by dsimp [π₀, π₂]; decide)
  have hne03 : π₀ ≠ π₃ := fun h ↦
    absurd (DFunLike.congr_fun h 0) (by dsimp [π₀, π₃]; decide)
  have hne12 : π₁ ≠ π₂ := fun h ↦
    absurd (DFunLike.congr_fun h 4) (by dsimp [π₁, π₂]; decide)
  have hne13 : π₁ ≠ π₃ := fun h ↦
    absurd (DFunLike.congr_fun h 4) (by dsimp [π₁, π₃]; decide)
  have hne23 : π₂ ≠ π₃ := fun h ↦
    absurd (DFunLike.congr_fun h 1) (by dsimp [π₂, π₃]; decide)
  have hcard : ℱ.card = 4 := by
    dsimp [ℱ]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · exact mem_singleton.not.mpr hne23
    · simp [hne12, hne13]
    · simp [hne01, hne02, hne03]
  have hint : Equiv.Perm.IsPermTIntersecting 1 ℱ := by
    rw [Equiv.Perm.isPermTIntersecting_iff]
    intro a ha b hb
    dsimp [ℱ] at ha hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · exact card_pos.mpr ⟨3, mem_filter.mpr ⟨mem_univ _, by dsimp [π₀, π₁]; decide⟩⟩
    · exact card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, by dsimp [π₀, π₂]; decide⟩⟩
    · exact card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, by dsimp [π₀, π₃]; decide⟩⟩
    · exact card_pos.mpr ⟨3, mem_filter.mpr ⟨mem_univ _, by dsimp [π₀, π₁]; decide⟩⟩
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by dsimp [π₁, π₂]; decide⟩⟩
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by dsimp [π₁, π₃]; decide⟩⟩
    · exact card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _, by dsimp [π₀, π₂]; decide⟩⟩
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by dsimp [π₁, π₂]; decide⟩⟩
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by dsimp [π₂, π₃]; decide⟩⟩
    · exact card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, by dsimp [π₀, π₃]; decide⟩⟩
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by dsimp [π₁, π₃]; decide⟩⟩
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by dsimp [π₂, π₃]; decide⟩⟩
    · exact card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine ⟨hcard, hint, fun k σ τ hk hsub ↦ ?_⟩
  let T : Finset (Fin 5 × Fin 5) :=
    (Finset.univ.filter fun i : Fin 5 ↦ (i : ℕ) < 1 + 2 * k).image
      fun i ↦ (τ⁻¹ i, σ i)
  have hmem_T : ∀ π ∈ ℱ, 1 + k ≤ (BooleanFunction.permGraph 5 π ∩ T).card := fun π hπ ↦ by
    have hπA := Equiv.Perm.mem_translateFamily_iff.mp (hsub hπ)
    rw [Equiv.Perm.mem_akPermFamily_iff] at hπA
    set F : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦
      (i : ℕ) < 1 + 2 * k ∧ (σ⁻¹ * π * τ⁻¹) i = i
    have hinj : Function.Injective (fun i : Fin 5 ↦ (τ⁻¹ i, σ i)) := fun i₁ i₂ hEq ↦
      σ.injective (Prod.mk.inj hEq).2
    have hsub_inter : F.image (fun i : Fin 5 ↦ (τ⁻¹ i, σ i)) ⊆
        BooleanFunction.permGraph 5 π ∩ T := fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      have hiF := (mem_filter.mp hi).2
      have hfix : π (τ⁻¹ i) = σ i := by
        have hmul := congrArg σ hiF.2
        simpa [Equiv.Perm.mul_apply] using hmul
      exact mem_inter.mpr
        ⟨BooleanFunction.mem_permGraph_iff.mpr hfix,
          mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hiF.1⟩, rfl⟩⟩
    calc 1 + k ≤ F.card := hπA
      _ = (F.image (fun i : Fin 5 ↦ (τ⁻¹ i, σ i))).card :=
          (card_image_of_injective F hinj).symm
      _ ≤ (BooleanFunction.permGraph 5 π ∩ T).card := card_le_card hsub_inter
  have hT_card : T.card ≤ 1 + 2 * k := by
    have h1 : (Finset.univ.filter fun i : Fin 5 ↦ (i : ℕ) < 1 + 2 * k).card ≤ 1 + 2 * k := by
      have hinj : Set.InjOn Fin.val ((Finset.univ.filter fun i : Fin 5 ↦
          (i : ℕ) < 1 + 2 * k : Finset (Fin 5)) : Set (Fin 5)) := fun _ _ _ _ h ↦ Fin.ext h
      calc (Finset.univ.filter fun i : Fin 5 ↦ (i : ℕ) < 1 + 2 * k).card
          = ((Finset.univ.filter fun i : Fin 5 ↦ (i : ℕ) < 1 + 2 * k).image Fin.val).card :=
            (card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (1 + 2 * k)).card := card_le_card fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
            exact mem_range.mpr (mem_filter.mp hi).2
        _ = 1 + 2 * k := card_range _
    exact card_image_le.trans h1
  set G₀ : Finset (Fin 5 × Fin 5) := BooleanFunction.permGraph 5 π₀
  set G₁ : Finset (Fin 5 × Fin 5) := BooleanFunction.permGraph 5 π₁
  set G₂ : Finset (Fin 5 × Fin 5) := BooleanFunction.permGraph 5 π₂
  set G₃ : Finset (Fin 5 × Fin 5) := BooleanFunction.permGraph 5 π₃
  have hG₀T : 1 + k ≤ (G₀ ∩ T).card := hmem_T π₀ (by simp [ℱ])
  have hG₁T : 1 + k ≤ (G₁ ∩ T).card := hmem_T π₁ (by simp [ℱ])
  have hG₂T : 1 + k ≤ (G₂ ∩ T).card := hmem_T π₂ (by simp [ℱ])
  have hG₃T : 1 + k ≤ (G₃ ∩ T).card := hmem_T π₃ (by simp [ℱ])
  have h01_eq : ∀ a b : Fin 5, π₀ a = b → π₁ a = b → a = 3 ∧ b = 4 := by
    dsimp [π₀, π₁]; decide
  have h02_eq : ∀ a b : Fin 5, π₀ a = b → π₂ a = b → a = 2 ∧ b = 3 := by
    dsimp [π₀, π₂]; decide
  have h03_eq : ∀ a b : Fin 5, π₀ a = b → π₃ a = b → a = 1 ∧ b = 2 := by
    dsimp [π₀, π₃]; decide
  have h123_eq : ∀ a b : Fin 5, π₁ a = b → π₂ a = b → π₃ a = b → a = 0 ∧ b = 0 := by
    dsimp [π₁, π₂, π₃]; decide
  have hG₀₁ : G₀ ∩ G₁ ⊆ {(3, 4)} := fun p hp ↦ by
    obtain ⟨h0, h1⟩ := mem_inter.mp hp
    rw [BooleanFunction.mem_permGraph_iff] at h0 h1
    have hp' := h01_eq p.1 p.2 h0 h1
    exact mem_singleton.mpr (Prod.ext hp'.1 hp'.2)
  have hG₀₂ : G₀ ∩ G₂ ⊆ {(2, 3)} := fun p hp ↦ by
    obtain ⟨h0, h2⟩ := mem_inter.mp hp
    rw [BooleanFunction.mem_permGraph_iff] at h0 h2
    have hp' := h02_eq p.1 p.2 h0 h2
    exact mem_singleton.mpr (Prod.ext hp'.1 hp'.2)
  have hG₀₃ : G₀ ∩ G₃ ⊆ {(1, 2)} := fun p hp ↦ by
    obtain ⟨h0, h3⟩ := mem_inter.mp hp
    rw [BooleanFunction.mem_permGraph_iff] at h0 h3
    have hp' := h03_eq p.1 p.2 h0 h3
    exact mem_singleton.mpr (Prod.ext hp'.1 hp'.2)
  have hdisj : ∀ p : Fin 5 × Fin 5, ¬ (p ∈ G₀ ∩ G₁ ∧ p ∈ G₀ ∩ G₂) := fun p ⟨h1, h2⟩ ↦ by
    have ha := mem_singleton.mp (hG₀₁ h1)
    have hb := mem_singleton.mp (hG₀₂ h2)
    exact absurd (ha.symm.trans hb) (by decide)
  have hdisj13 : ∀ p : Fin 5 × Fin 5, ¬ (p ∈ G₀ ∩ G₁ ∧ p ∈ G₀ ∩ G₃) := fun p ⟨h1, h3⟩ ↦ by
    have ha := mem_singleton.mp (hG₀₁ h1)
    have hb := mem_singleton.mp (hG₀₃ h3)
    exact absurd (ha.symm.trans hb) (by decide)
  have hdisj23 : ∀ p : Fin 5 × Fin 5, ¬ (p ∈ G₀ ∩ G₂ ∧ p ∈ G₀ ∩ G₃) := fun p ⟨h2, h3⟩ ↦ by
    have ha := mem_singleton.mp (hG₀₂ h2)
    have hb := mem_singleton.mp (hG₀₃ h3)
    exact absurd (ha.symm.trans hb) (by decide)
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hT1 : T.card = 1 := le_antisymm hT_card (hG₀T.trans (card_le_card inter_subset_right))
    have h01 : 1 ≤ ((G₀ ∩ T) ∩ (G₁ ∩ T)).card := by
      have hu := (card_le_card (union_subset (inter_subset_right (s₁ := G₀) (s₂ := T))
        (inter_subset_right (s₁ := G₁) (s₂ := T)))).trans_eq hT1
      have hid := card_inter_add_card_union (G₀ ∩ T) (G₁ ∩ T)
      omega
    have h02 : 1 ≤ ((G₀ ∩ T) ∩ (G₂ ∩ T)).card := by
      have hu := (card_le_card (union_subset (inter_subset_right (s₁ := G₀) (s₂ := T))
        (inter_subset_right (s₁ := G₂) (s₂ := T)))).trans_eq hT1
      have hid := card_inter_add_card_union (G₀ ∩ T) (G₂ ∩ T)
      omega
    obtain ⟨x, hx⟩ := card_pos.mp h01
    obtain ⟨y, hy⟩ := card_pos.mp h02
    have hx34 : x = (3, 4) := mem_singleton.mp (hG₀₁ (mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩))
    have hy23 : y = (2, 3) := mem_singleton.mp (hG₀₂ (mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hy).1).1, (mem_inter.mp (mem_inter.mp hy).2).1⟩))
    have hsub : {(3, 4), (2, 3)} ⊆ T := insert_subset_iff.mpr
      ⟨hx34 ▸ (mem_inter.mp (mem_inter.mp hx).1).2,
        singleton_subset_iff.mpr (hy23 ▸ (mem_inter.mp (mem_inter.mp hy).1).2)⟩
    have h2 : 2 ≤ T.card := by
      calc 2 = ({(3, 4), (2, 3)} : Finset (Fin 5 × Fin 5)).card := (card_pair (by decide)).symm
        _ ≤ T.card := card_le_card hsub
    omega
  · have h_nonG0_union_le : ∀ {Gi : Finset (Fin 5 × Fin 5)},
        2 ≤ (Gi ∩ T).card → (G₀ ∩ Gi ∩ T).card + (T \ G₀).card ≥ 2 := by
      intro Gi hGiT
      have h1 : Gi ∩ T ⊆ G₀ ∩ Gi ∩ T ∪ (T \ G₀) := fun p hp ↦ by
        obtain ⟨hpi, hpT⟩ := mem_inter.mp hp
        by_cases hp0 : p ∈ G₀
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨hp0, hpi⟩, hpT⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hpT, hp0⟩)
      exact (hGiT.trans (card_le_card h1)).trans (card_union_le _ _)
    have hG1_G0_le : (G₀ ∩ G₁ ∩ T).card ≤ 1 :=
      (card_le_card (inter_subset_left.trans hG₀₁)).trans (by simp)
    have hG2_G0_le : (G₀ ∩ G₂ ∩ T).card ≤ 1 :=
      (card_le_card (inter_subset_left.trans hG₀₂)).trans (by simp)
    have hG3_G0_le : (G₀ ∩ G₃ ∩ T).card ≤ 1 :=
      (card_le_card (inter_subset_left.trans hG₀₃)).trans (by simp)
    have hTG0 : (T \ G₀).card ≤ 1 := by
      have hs := card_sdiff_add_card_inter T G₀
      rw [inter_comm] at hs
      omega
    have hc1 := h_nonG0_union_le hG₁T
    have hc2 := h_nonG0_union_le hG₂T
    have hc3 := h_nonG0_union_le hG₃T
    have hcard_TG0 : (T \ G₀).card = 1 := by omega
    have hT3 : T.card = 3 := by
      have hs := card_sdiff_add_card_inter T G₀
      rw [inter_comm] at hs
      omega
    have hG0T_2 : (G₀ ∩ T).card = 2 := by
      have hs := card_sdiff_add_card_inter T G₀
      rw [inter_comm] at hs
      omega
    have h12 : (G₀ ∩ G₁ ∩ T).card = 1 := by omega
    have h22 : (G₀ ∩ G₂ ∩ T).card = 1 := by omega
    have h32 : (G₀ ∩ G₃ ∩ T).card = 1 := by omega
    obtain ⟨x1, hx1⟩ := card_pos.mp (by omega : 0 < (G₀ ∩ G₁ ∩ T).card)
    obtain ⟨x2, hx2⟩ := card_pos.mp (by omega : 0 < (G₀ ∩ G₂ ∩ T).card)
    obtain ⟨x3, hx3⟩ := card_pos.mp (by omega : 0 < (G₀ ∩ G₃ ∩ T).card)
    have hsub3 : {x1, x2, x3} ⊆ G₀ ∩ T := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx1).1).1, (mem_inter.mp hx1).2⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx2).1).1, (mem_inter.mp hx2).2⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx3).1).1, (mem_inter.mp hx3).2⟩
    have hx12 : x1 ≠ x2 := fun h ↦ hdisj x1 ⟨(mem_inter.mp hx1).1, h ▸ (mem_inter.mp hx2).1⟩
    have hx13 : x1 ≠ x3 := fun h ↦ hdisj13 x1 ⟨(mem_inter.mp hx1).1, h ▸ (mem_inter.mp hx3).1⟩
    have hx23 : x2 ≠ x3 := fun h ↦ hdisj23 x2 ⟨(mem_inter.mp hx2).1, h ▸ (mem_inter.mp hx3).1⟩
    have hcard3 : ({x1, x2, x3} : Finset (Fin 5 × Fin 5)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23]
    have h3le := hcard3 ▸ card_le_card hsub3
    omega
  · have hTG0 : (T \ G₀).card ≤ 2 := by
      have hs := card_sdiff_add_card_inter T G₀
      rw [inter_comm] at hs
      omega
    have hG_sdiff_ge : ∀ {Gi : Finset (Fin 5 × Fin 5)},
        3 ≤ (Gi ∩ T).card → (G₀ ∩ Gi ∩ T).card ≤ 1 → 2 ≤ (Gi ∩ (T \ G₀)).card := by
      intro Gi hGiT hG0i
      have h1 : Gi ∩ T ⊆ G₀ ∩ Gi ∩ T ∪ (Gi ∩ (T \ G₀)) := fun p hp ↦ by
        obtain ⟨hpi, hpT⟩ := mem_inter.mp hp
        by_cases hp0 : p ∈ G₀
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨hp0, hpi⟩, hpT⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hpi, mem_sdiff.mpr ⟨hpT, hp0⟩⟩)
      have h2 := (hGiT.trans (card_le_card h1)).trans (card_union_le _ _)
      omega
    have hG1_0 : (G₀ ∩ G₁ ∩ T).card ≤ 1 :=
      (card_le_card (inter_subset_left.trans hG₀₁)).trans (by simp)
    have hG2_0 : (G₀ ∩ G₂ ∩ T).card ≤ 1 :=
      (card_le_card (inter_subset_left.trans hG₀₂)).trans (by simp)
    have hG3_0 : (G₀ ∩ G₃ ∩ T).card ≤ 1 :=
      (card_le_card (inter_subset_left.trans hG₀₃)).trans (by simp)
    have hG1_sd : 2 ≤ (G₁ ∩ (T \ G₀)).card := hG_sdiff_ge hG₁T hG1_0
    have hG2_sd : 2 ≤ (G₂ ∩ (T \ G₀)).card := hG_sdiff_ge hG₂T hG2_0
    have hG3_sd : 2 ≤ (G₃ ∩ (T \ G₀)).card := hG_sdiff_ge hG₃T hG3_0
    have hsub_le1 : (G₁ ∩ (T \ G₀)).card ≤ (T \ G₀).card := card_le_card inter_subset_right
    have hsub_le2 : (G₂ ∩ (T \ G₀)).card ≤ (T \ G₀).card := card_le_card inter_subset_right
    have hsub_le3 : (G₃ ∩ (T \ G₀)).card ≤ (T \ G₀).card := card_le_card inter_subset_right
    have h_eq1 : G₁ ∩ (T \ G₀) = T \ G₀ := eq_of_subset_of_card_le inter_subset_right (by omega)
    have h_eq2 : G₂ ∩ (T \ G₀) = T \ G₀ := eq_of_subset_of_card_le inter_subset_right (by omega)
    have h_eq3 : G₃ ∩ (T \ G₀) = T \ G₀ := eq_of_subset_of_card_le inter_subset_right (by omega)
    have hsub_all : T \ G₀ ⊆ G₁ ∩ (G₂ ∩ G₃) := fun p hp ↦ by
      have hp1 : p ∈ G₁ := (mem_inter.mp (h_eq1.symm ▸ hp)).1
      have hp2 : p ∈ G₂ := (mem_inter.mp (h_eq2.symm ▸ hp)).1
      have hp3 : p ∈ G₃ := (mem_inter.mp (h_eq3.symm ▸ hp)).1
      exact mem_inter.mpr ⟨hp1, mem_inter.mpr ⟨hp2, hp3⟩⟩
    have h012 : G₁ ∩ (G₂ ∩ G₃) ⊆ {(0, 0)} := fun p hp ↦ by
      obtain ⟨h1, h2⟩ := mem_inter.mp hp
      obtain ⟨h2, h3⟩ := mem_inter.mp h2
      rw [BooleanFunction.mem_permGraph_iff] at h1 h2 h3
      have hp' := h123_eq p.1 p.2 h1 h2 h3
      exact mem_singleton.mpr (Prod.ext hp'.1 hp'.2)
    have hle1 : (T \ G₀).card ≤ 1 := (card_le_card (hsub_all.trans h012)).trans (by simp)
    omega

/-- **Intended-domain joint-satisfiability and non-vacuity checks**:
1. On `Equiv.Perm (Fin 4)` at `t = 2`, `akPermFamily 4 2 0` is `2`-intersecting and achieves the
   exact Ahlswede–Khachatrian maximum `card = maxAkCard 4 2 = 2`.
2. On `Equiv.Perm (Fin 5)` at `t = 1`, there exists a `4`-element `1`-intersecting family not
   contained in any two-sided translate `translateFamily σ τ (akPermFamily 5 1 k)` for
   `k ≤ (5 - 1) / 2`, witnessing non-vacuity of the stability hypothesis in part (b) of
   `thm_not_too_close`.
3. For every `ε ∈ (0, 2 / 7)`, for all sufficiently large `n`, there exists `t : ℕ` with both
   `(n : ℝ) ^ (99 / 100 : ℝ) < (t : ℝ)` and `(t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε)`,
   showing that the threshold range of `thm_not_too_close` and `permTIntersectingConjecture_of_lt`
   is jointly inhabited. -/
theorem exists_extremal_and_stability_witnesses :
    (Equiv.Perm.IsPermTIntersecting 2 (Equiv.Perm.akPermFamily 4 2 0) ∧
      (Equiv.Perm.akPermFamily 4 2 0).card = Equiv.Perm.maxAkCard 4 2 ∧
      Equiv.Perm.maxAkCard 4 2 = 2) ∧
    (∃ ℱ : Finset (Equiv.Perm (Fin 5)), ℱ.card = 4 ∧
      Equiv.Perm.IsPermTIntersecting 1 ℱ ∧
      ∀ (k : ℕ) (σ τ : Equiv.Perm (Fin 5)), k ≤ (5 - 1) / 2 →
        ¬ ℱ ⊆ Equiv.Perm.translateFamily σ τ (Equiv.Perm.akPermFamily 5 1 k)) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 2 / 7 → ∀ᶠ n : ℕ in atTop,
      ∃ t : ℕ, (n : ℝ) ^ (99 / 100 : ℝ) < (t : ℝ) ∧
        (t : ℝ) < (n : ℝ) - (n : ℝ) ^ (5 / 7 + ε)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hA1_le : (Equiv.Perm.akPermFamily 4 2 1).card ≤ 1 := by
      have hsub : Equiv.Perm.akPermFamily 4 2 1 ⊆ ({1} : Finset (Equiv.Perm (Fin 4))) := by
        intro σ hσ
        rw [Equiv.Perm.mem_akPermFamily_iff] at hσ
        rw [mem_singleton]
        by_contra hne
        have hex : ∃ i₀ : Fin 4, σ i₀ ≠ i₀ := by
          by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have hσi₀ : σ (σ i₀) ≠ σ i₀ := fun heq ↦ hi₀ (σ.injective heq)
        have hsub_fix : (Finset.univ.filter fun i : Fin 4 ↦ (i : ℕ) < 2 + 2 * 1 ∧ σ i = i) ⊆
            (Finset.univ.erase i₀).erase (σ i₀) := fun i hi ↦ by
          have hfix := (mem_filter.mp hi).2.2
          refine mem_erase.mpr ⟨fun h ↦ hσi₀ (h ▸ hfix),
            mem_erase.mpr ⟨fun h ↦ hi₀ (h ▸ hfix), mem_univ i⟩⟩
        have hcard_er : ((Finset.univ.erase i₀).erase (σ i₀)).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hi₀, mem_univ _⟩),
            card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
        have h3le := hσ.trans ((card_le_card hsub_fix).trans_eq hcard_er)
        omega
      exact (card_le_card hsub).trans (card_singleton _).le
    have hmax : Equiv.Perm.maxAkCard 4 2 = 2 := by
      refine le_antisymm (Equiv.Perm.maxAkCard_le_iff.mpr fun k hk ↦ ?_) ?_
      · have hk_cases : k = 0 ∨ k = 1 := by omega
        rcases hk_cases with rfl | rfl
        · rw [Equiv.Perm.card_akPermFamily_zero (by omega)]; decide
        · exact hA1_le.trans (by norm_num)
      · exact (by rw [Equiv.Perm.card_akPermFamily_zero (by omega)]; decide :
          2 ≤ (Equiv.Perm.akPermFamily 4 2 0).card).trans
          (Equiv.Perm.card_akPermFamily_le_maxAkCard (Nat.zero_le _))
    refine ⟨Equiv.Perm.isPermTIntersecting_akPermFamily 4 2 0, ?_, hmax⟩
    rw [Equiv.Perm.card_akPermFamily_zero (by omega), hmax]; decide
  · exact ⟨{Equiv.addRight (1 : Fin 5), Equiv.swap 3 4, Equiv.swap 2 3, Equiv.swap 1 2},
      fin5_witness_helper⟩
  · intro ε hε0 hε1
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - (5 / 7 + ε))) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    have hpow99 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 99 / 100 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 4, hpow.eventually_ge_atTop 4,
      hpow99.eventually_ge_atTop 4] with n hn4 h1 h99
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h_gap : 2 ≤ ((n : ℝ) - (n : ℝ) ^ (5 / 7 + ε)) - (n : ℝ) ^ (99 / 100 : ℝ) := by
      have ha : (n : ℝ) ^ (5 / 7 + ε) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hn_pos (5 / 7 + ε)).le
        have heq : (n : ℝ) ^ (5 / 7 + ε) * (n : ℝ) ^ (1 - (5 / 7 + ε)) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; ring_nf; exact Real.rpow_one _
        linarith
      have hb : (n : ℝ) ^ (99 / 100 : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h99 (Real.rpow_pos_of_pos hn_pos (99 / 100 : ℝ)).le
        have heq : (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 - 99 / 100 : ℝ) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; ring_nf; exact Real.rpow_one _
        linarith
      have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    set t : ℕ := Nat.floor ((n : ℝ) ^ (99 / 100 : ℝ)) + 1
    refine ⟨t, ?_, ?_⟩
    · dsimp [t]; push_cast
      exact Nat.lt_floor_add_one ((n : ℝ) ^ (99 / 100 : ℝ))
    · have ht_le : (t : ℝ) ≤ (n : ℝ) ^ (99 / 100 : ℝ) + 1 := by
        push_cast [t]
        linarith [Nat.floor_le (Real.rpow_nonneg hn_pos.le (99 / 100 : ℝ))]
      linarith

end MainTheorem

end Papers.arxiv_2605_26051

end
