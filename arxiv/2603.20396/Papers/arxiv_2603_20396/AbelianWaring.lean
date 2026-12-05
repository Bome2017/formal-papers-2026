module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Aksenov, Eve Bodnia, Michael H.
   Freedman, Michael Mulligan, "Compression is all you need: Modeling Mathematics",
   arXiv:2603.20396 (v1), https://arxiv.org/abs/2603.20396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.WeylSum.HilbertWaring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2603_20396.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power Macro Sets and Waring Expansion in the Free Abelian Monoid

This module formalizes Theorem 3, Remark 1, and Section 3.5.2
(`arxiv_version.tex:496-532, 1065-1075`) of *Compression is all you need: Modeling Mathematics*
(`arXiv:2603.20396v1`), proving unconditionally under standard Lean axioms that in the free
abelian monoid `A_n = Fin n →₀ ℕ`, the `k`-th power macro set
`M = {m ^ k • a_i : i : Fin n, 1 ≤ m}` for `k ≥ 2`:

1. Has exact ball count `|(M ∩ B_G(r))| = n * ⌊r ^ (1 / k)⌋₊` and polynomial density
   `|(M ∩ B_G(r))| ≤ n * r ^ (1 / k)` for all `r : ℕ`.
2. Achieves infinite expansion `f_{G'}(s) = ⊤` for all `s ≥ n * Nat.waringNumber k` via
   Hilbert's Waring theorem (`Nat.exists_sum_pow_waringNumber`).
3. For `k = 2`, specializes via `Nat.waringNumber_two = 4` to
   `|(M ∩ B_G(r))| ≤ n * √r` and `f_{G'}(s) = ⊤` for all `s ≥ 4 * n`.
4. Satisfies `abelianAugLength n M w ≤ n * Nat.waringNumber k` for every `w ∈ A_n` (and hence
   `abelianWrappedLength 1 M u ≤ Nat.waringNumber k` for every generic element `u ∉ M` in `A_1`).

## Main declarations

- `Papers.arxiv_2603_20396.powerMacroSet`: the `k`-th power macro set in `A_n`.
- `Papers.arxiv_2603_20396.powerMacroSet_ncard_inter_abelianBall`: exact ball count.
- `Papers.arxiv_2603_20396.powerMacroSet_card_le`: polynomial density bound.
- `Papers.arxiv_2603_20396.abelian_waring_expansion`: unconditional Theorem 3 for all `k ≥ 2`.
- `Papers.arxiv_2603_20396.abelian_squares_infinite_expansion`: `k = 2` specialization.
- `Papers.arxiv_2603_20396.abelianAugLength_powerMacro`: uniform augmented length bound.
- `Papers.arxiv_2603_20396.abelianWrappedLength_powerMacro_generic`: generic wrapped length bound.
- `Papers.arxiv_2603_20396.abelianWrappedLength_powerMacro_le_succ`: macro wrapped length bound.
- `Papers.arxiv_2603_20396.not_sum_strictly_smaller_pow_one`: `m = 1` counterexample.

## Source correspondence

- Theorem 3 (`\label{thm:abelian-waring}`, `arxiv_version.tex:496-528`):
  `powerMacroSet`, `powerMacroSet_ncard_inter_abelianBall`, `powerMacroSet_card_le`,
  `abelian_waring_expansion`.
- Remark 1 (`arxiv_version.tex:530-532`): `abelian_squares_infinite_expansion`.
- Section 3.5.2 (`\label{sec:regime-discrimination}`, `arxiv_version.tex:1065-1075`):
  `abelianAugLength_powerMacro`, `abelianWrappedLength_powerMacro_generic`,
  `abelianWrappedLength_powerMacro_le_succ`, and `not_sum_strictly_smaller_pow_one`.

## Formalization Notes

- Section 3.5.2 (`arxiv_version.tex:1069`): claims `m^k` is a sum of at most `g(k)` `k`-th powers
  of strictly smaller integers (false at `m = 1`: `not_sum_strictly_smaller_pow_one`; Waring gives
  `abelianWrappedLength 1 (powerMacroSet 1 k) (m^k • a_0) ≤ g(k) + 1` for `m ≥ 2`).
- Remark 5 (`arxiv_version.tex:812-816, 1105`) claims `|M ∩ S_r| / |S_r| ~ 2 / log r`
  for `M = P ∪ R`; proved in `FreeProbabilistic.lean` to satisfy `~ 1 / log r` almost surely.
-/

public section

namespace Papers.arxiv_2603_20396

/-- The `k`-th power macro set `M = {m ^ k • a_i : i : Fin n, 1 ≤ m}` in `A_n`. -/
noncomputable def powerMacroSet (n k : ℕ) : Set (Fin n →₀ ℕ) :=
  {w | ∃ (i : Fin n) (m : ℕ), 1 ≤ m ∧ w = m ^ k • abelianGen i}

/-- Definitional unfolding of `powerMacroSet`. -/
theorem powerMacroSet_def (n k : ℕ) :
    powerMacroSet n k = {w | ∃ (i : Fin n) (m : ℕ), 1 ≤ m ∧ w = m ^ k • abelianGen i} := by
  unfold powerMacroSet
  rfl

/-- Membership characterization for `powerMacroSet`. -/
@[simp, grind =]
theorem mem_powerMacroSet_iff {n k : ℕ} {w : Fin n →₀ ℕ} :
    w ∈ powerMacroSet n k ↔ ∃ (i : Fin n) (m : ℕ), 1 ≤ m ∧ w = m ^ k • abelianGen i := by
  unfold powerMacroSet
  rfl

/-- Exact macro count in `B_G(r)` for the `k`-th power macro set: for `2 ≤ k`,
`|(powerMacroSet n k ∩ B_G(r))| = n * ⌊r ^ (1 / k)⌋₊`. -/
theorem powerMacroSet_ncard_inter_abelianBall {n k r : ℕ} (hk : 2 ≤ k) :
    (powerMacroSet n k ∩ abelianBall n r).ncard = n * ⌊(r : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hk)
  let M : ℕ := ⌊(r : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊
  let f : Fin n × ℕ → (Fin n →₀ ℕ) := fun p ↦ p.2 ^ k • abelianGen p.1
  let S : Finset (Fin n →₀ ℕ) := (Finset.univ ×ˢ Finset.Icc 1 M).image f
  have hf_inj :
      Set.InjOn f ((Finset.univ ×ˢ Finset.Icc 1 M : Finset (Fin n × ℕ)) : Set (Fin n × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
    have heval := congrFun (congrArg DFunLike.coe h) p₁.1
    simp only [f, Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one] at heval
    have hp_fst : p₂.1 = p₁.1 := by
      by_contra hne
      simp only [hne, ↓reduceIte, mul_zero] at heval
      have hpos : 0 < p₁.2 ^ k := pow_pos (by omega : 0 < p₁.2) k
      omega
    simp only [hp_fst, ↓reduceIte, mul_one] at heval
    exact Prod.ext hp_fst.symm
      (Nat.pow_left_injective (by omega : k ≠ 0) heval)
  have heq : powerMacroSet n k ∩ abelianBall n r = (S : Set (Fin n →₀ ℕ)) := by
    ext w
    constructor
    · rintro ⟨⟨i, m, hm1, rfl⟩, hball⟩
      have hlen : m ^ k ≤ r := by
        simpa [mem_abelianBall_iff] using hball
      have hpow_le : (m : ℝ) ^ (k : ℝ) ≤ (r : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hlen
      have hm_le_rpow : (m : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [one_div]
        exact (Real.le_rpow_inv_iff_of_pos m.cast_nonneg r.cast_nonneg hk_pos).mpr hpow_le
      rw [Finset.mem_coe]
      exact Finset.mem_image.mpr
        ⟨(i, m), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_Icc.mpr
          ⟨hm1, Nat.le_floor hm_le_rpow⟩⟩, rfl⟩
    · intro hw
      rw [Finset.mem_coe, Finset.mem_image] at hw
      obtain ⟨⟨i, m⟩, hp, rfl⟩ := hw
      rw [Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨⟨i, m, hp.2.1, rfl⟩, ?_⟩
      have hM_le : (M : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
        Nat.floor_le (Real.rpow_nonneg r.cast_nonneg _)
      have hm_le_rpow : (m : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
        (Nat.cast_le.mpr hp.2.2).trans hM_le
      have hpow_le : (m : ℝ) ^ (k : ℝ) ≤ (r : ℝ) := by
        rw [one_div] at hm_le_rpow
        exact (Real.le_rpow_inv_iff_of_pos m.cast_nonneg r.cast_nonneg hk_pos).mp hm_le_rpow
      rw [Real.rpow_natCast] at hpow_le
      have hlen : m ^ k ≤ r := by exact_mod_cast hpow_le
      simpa [f, mem_abelianBall_iff] using hlen
  rw [heq, Set.ncard_coe_finset]
  dsimp only [S]
  rw [Finset.card_image_of_injOn hf_inj, Finset.card_product]
  simp [Nat.card_Icc, M]

/-- Polynomial density bound for the `k`-th power macro set:
for `2 ≤ k`, at most `n * r ^ (1 / k)` macros have `G`-length at most `r`. -/
theorem powerMacroSet_card_le {n k r : ℕ} (hk : 2 ≤ k) :
    ((powerMacroSet n k ∩ abelianBall n r).ncard : ℝ) ≤
      (n : ℝ) * (r : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  rw [powerMacroSet_ncard_inter_abelianBall hk, Nat.cast_mul]
  gcongr
  exact Nat.floor_le (Real.rpow_nonneg r.cast_nonneg _)

/-- Every element `w ∈ A_n` can be written using at most `n * g` elements of
`powerMacroSet n k` whenever every natural number is a sum of `g` `k`-th powers (`1 ≤ k`). -/
private theorem abelianAugLength_powerMacro_of_bound {n k g : ℕ} (hk : 1 ≤ k)
    (hwaring : ∀ x : ℕ, ∃ m : Fin g → ℕ, ∑ j, (m j) ^ k = x) (w : Fin n →₀ ℕ) :
    abelianAugLength n (powerMacroSet n k) w ≤ n * g := by
  classical
  choose m hm using fun i : Fin n ↦ hwaring (w i)
  let active (i : Fin n) : Finset (Fin g) :=
    Finset.univ.filter (fun j : Fin g ↦ 1 ≤ m i j)
  let repList (i : Fin n) : List (Fin n →₀ ℕ) :=
    (active i).toList.map (fun j ↦ (m i j) ^ k • abelianGen i)
  refine (abelianAugLength_le_of_rep (l := (List.finRange n).flatMap repList) ?_ ?_).trans ?_
  · intro y hy
    obtain ⟨i, _, hyi⟩ := List.mem_flatMap.mp hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hyi
    have hj1 : 1 ≤ m i j := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    exact Or.inr ⟨i, m i j, hj1, rfl⟩
  · have hsum_aux : ∀ L : List (Fin n),
        (L.flatMap repList).sum = (L.map (fun i ↦ (repList i).sum)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih => simp [ih]
    have hrep_sum : ∀ i : Fin n, (repList i).sum = w i • abelianGen i := by
      intro i
      have hlist_sum : (repList i).sum = ∑ j ∈ active i, (m i j) ^ k • abelianGen i := by
        simp [repList]
      rw [hlist_sum]
      have hfilter : ∑ j ∈ active i, (m i j) ^ k • abelianGen i =
          ∑ j : Fin g, (m i j) ^ k • abelianGen i := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro j _ hj_not
        have hm0 : m i j = 0 := by
          have : ¬ (1 ≤ m i j) := fun h1 ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
          omega
        rw [hm0, Nat.zero_pow (by omega : 0 < k), zero_smul]
      rw [hfilter, ← Finset.sum_smul, hm i]
    rw [hsum_aux]
    simp only [hrep_sum]
    have hfin : ((List.finRange n).map (fun i : Fin n ↦ w i • abelianGen i)).sum =
        ∑ i : Fin n, w i • abelianGen i := by
      rw [← Fin.sum_univ_def]
    rw [hfin, ← eq_sum_smul_abelianGen]
  · have hlen_aux : ∀ L : List (Fin n),
        (L.flatMap repList).length = (L.map (fun i ↦ (repList i).length)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih => simp [ih]
    rw [hlen_aux]
    have hfin : ((List.finRange n).map (fun i : Fin n ↦ (repList i).length)).sum =
        ∑ i : Fin n, (repList i).length := by
      rw [← Fin.sum_univ_def]
    rw [hfin]
    calc
      ∑ i : Fin n, (repList i).length ≤ ∑ _i : Fin n, g := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [repList, List.length_map, Finset.length_toList]
        exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin g)
      _ = n * g := by simp

/-- Infinite expansion of `A_n` augmented with `k`-th power macros:
whenever every natural number is a sum of at most `g` `k`-th powers (`2 ≤ k`),
`f_{G'}(s) = ⊤` for all `s ≥ n * g`. -/
theorem abelian_waring_expansion_of_waring_bound {n k g : ℕ} (hk : 2 ≤ k)
    (hwaring : ∀ x : ℕ, ∃ (t : ℕ) (m : Fin t → ℕ), t ≤ g ∧ x = ∑ j, (m j) ^ k) :
    ∀ s ≥ n * g, abelianExpansion n (powerMacroSet n k) s = ⊤ := by
  intro s hs
  rw [abelianExpansion_eq_top_iff]
  intro r w _
  have hwaring' : ∀ x : ℕ, ∃ m : Fin g → ℕ, ∑ j, (m j) ^ k = x := by
    intro x
    obtain ⟨t, m, htg, hx⟩ := hwaring x
    refine ⟨fun j ↦ if h : j.1 < t then m ⟨j.1, h⟩ else 0, ?_⟩
    rw [hx, Fin.sum_univ_def]
    have hsplit : (List.finRange g).map (fun j : Fin g ↦
        (if h : j.1 < t then m ⟨j.1, h⟩ else 0) ^ k) =
        (List.finRange t).map (fun j : Fin t ↦ (m j) ^ k) ++
          List.replicate (g - t) 0 := by
      apply List.ext_getElem
      · simp [htg]
      · intro i hi₁ hi₂
        simp only [List.length_map, List.length_finRange] at hi₁
        by_cases hit : i < t
        · have hi_map : i < ((List.finRange t).map (fun j : Fin t ↦ (m j) ^ k)).length := by
            simp [hit]
          rw [List.getElem_append_left hi_map]
          simp [hit]
        · have hle : ((List.finRange t).map (fun j : Fin t ↦ (m j) ^ k)).length ≤ i := by
            simpa using Nat.not_lt.mp hit
          rw [List.getElem_append_right hle]
          simp [hit, Nat.zero_pow (by omega : 0 < k)]
    rw [hsplit, List.sum_append, List.sum_replicate, smul_zero, add_zero, Fin.sum_univ_def]
  rw [mem_abelianAugBall_iff_abelianAugLength_le]
  exact (abelianAugLength_powerMacro_of_bound (by omega : 1 ≤ k) hwaring' w).trans hs

/-- Uniform augmented length bound in the Waring regime: for `2 ≤ k`, every `w ∈ A_n` has
`abelianAugLength n (powerMacroSet n k) w ≤ n * Nat.waringNumber k`. -/
theorem abelianAugLength_powerMacro {n k : ℕ} (hk : 2 ≤ k) (w : Fin n →₀ ℕ) :
    abelianAugLength n (powerMacroSet n k) w ≤ n * Nat.waringNumber k :=
  abelianAugLength_powerMacro_of_bound (by omega : 1 ≤ k)
    (fun x ↦ Nat.exists_sum_pow_waringNumber (by omega : 1 ≤ k) x) w

/-- Wrapped length bound for generic elements in `A_1`: for `2 ≤ k` and any
`u ∉ powerMacroSet 1 k`, `abelianWrappedLength 1 (powerMacroSet 1 k) u ≤ Nat.waringNumber k`. -/
theorem abelianWrappedLength_powerMacro_generic {k : ℕ} (hk : 2 ≤ k) {u : Fin 1 →₀ ℕ}
    (hu : u ∉ powerMacroSet 1 k) :
    abelianWrappedLength 1 (powerMacroSet 1 k) u ≤ Nat.waringNumber k := by
  rw [abelianWrappedLength_def, Set.sdiff_singleton_eq_self hu]
  simpa using abelianAugLength_powerMacro (n := 1) hk u

/-- Counterexample at `m = 1` for the strictly-smaller-integer decomposition claim in the
Waring regime: for every `k ≥ 1`, `1 ^ k = 1` is not a sum of `k`-th powers of natural numbers
strictly less than `1` (since `0 ^ k = 0`), even though `1 = abelianGen 0 ∈ G` still has wrapped
length `1 ≤ Nat.waringNumber k`. -/
theorem not_sum_strictly_smaller_pow_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ (t : ℕ) (a : Fin t → ℕ), (∀ j, a j < 1) ∧ ∑ j, (a j) ^ k = 1 := by
  rintro ⟨t, a, ha, hsum⟩
  have hzero : ∀ j : Fin t, (a j) ^ k = 0 := fun j ↦ by
    have haj : a j = 0 := by have := ha j; omega
    rw [haj, Nat.zero_pow (by omega : 0 < k)]
  simp [hzero] at hsum

/-- For `m = 1` and `k ≥ 2`, `1 ^ k • abelianGen 0 = abelianGen 0` is primitive in `A_1`, so its
wrapped length is `1` (and at most `Nat.waringNumber k`). -/
theorem abelianWrappedLength_powerMacro_one {k : ℕ} (hk : 2 ≤ k) :
    abelianWrappedLength 1 (powerMacroSet 1 k) (1 ^ k • abelianGen 0) = 1 ∧
      abelianWrappedLength 1 (powerMacroSet 1 k) (1 ^ k • abelianGen 0) ≤
        Nat.waringNumber k := by
  rw [one_pow, one_smul, abelianWrappedLength_def]
  have hle1 : abelianAugLength 1 (powerMacroSet 1 k \ {abelianGen 0}) (abelianGen 0) ≤ 1 := by
    simpa using abelianAugLength_le_of_rep (n := 1)
      (M := powerMacroSet 1 k \ {abelianGen 0}) (w := abelianGen 0)
      (l := [abelianGen 0]) (fun y hy ↦ by
        rcases List.mem_singleton.mp hy with rfl
        exact Or.inl ⟨0, rfl⟩)
      (by simp)
  have hge1 : 1 ≤ abelianAugLength 1 (powerMacroSet 1 k \ {abelianGen 0}) (abelianGen 0) := by
    obtain ⟨l, _, hsum, hlen⟩ :=
      abelianAugLength_spec 1 (powerMacroSet 1 k \ {abelianGen 0}) (abelianGen 0)
    rw [← hlen]
    by_contra hlt
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have h0 : abelianLength (abelianGen (0 : Fin 1)) = abelianLength (0 : Fin 1 →₀ ℕ) := by
      simpa using congrArg abelianLength hsum.symm
    simp at h0
  have heq : abelianAugLength 1 (powerMacroSet 1 k \ {abelianGen 0}) (abelianGen 0) = 1 :=
    le_antisymm hle1 hge1
  exact ⟨heq, heq.symm ▸ Nat.one_le_waringNumber (by omega : 1 ≤ k)⟩

/-- Uniform wrapped length bound for power macros `m ^ k • abelianGen 0` (`m ≥ 1, k ≥ 2`) in
`A_1`: decomposing `m ^ k - 1` into at most `Nat.waringNumber k` strictly smaller `k`-th powers
together with `1 = abelianGen 0` shows `abelianWrappedLength 1 (powerMacroSet 1 k)
(m ^ k • abelianGen 0) ≤ Nat.waringNumber k + 1` (and `1 ≤ Nat.waringNumber k` at `m = 1`). -/
theorem abelianWrappedLength_powerMacro_le_succ {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    abelianWrappedLength 1 (powerMacroSet 1 k) (m ^ k • abelianGen 0) ≤
      Nat.waringNumber k + 1 := by
  classical
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exact (abelianWrappedLength_powerMacro_one hk).2.trans (Nat.le_succ _)
  · obtain ⟨c, hc⟩ := Nat.exists_sum_pow_waringNumber (by omega : 1 ≤ k) (m ^ k - 1)
    let active : Finset (Fin (Nat.waringNumber k)) := Finset.univ.filter fun j ↦ 1 ≤ c j
    let l : List (Fin 1 →₀ ℕ) :=
      abelianGen 0 :: active.toList.map (fun j ↦ (c j) ^ k • abelianGen 0)
    have hmk_pos : 1 ≤ m ^ k := Nat.one_le_pow k m hm
    have hc_lt : ∀ j : Fin (Nat.waringNumber k), (c j) ^ k < m ^ k := fun j ↦ by
      have hle : (c j) ^ k ≤ m ^ k - 1 :=
        (Finset.single_le_sum (f := fun i ↦ (c i) ^ k) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)).trans_eq hc
      omega
    have hrep_mem : ∀ y ∈ l, y ∈ abelianAugSet 1 (powerMacroSet 1 k \ {m ^ k • abelianGen 0}) := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy_map
      · exact Or.inl ⟨0, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy_map
        have hj1 : 1 ≤ c j := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
        refine Or.inr ⟨⟨0, c j, hj1, rfl⟩, ?_⟩
        intro heq
        have hev := congrArg (fun w : Fin 1 →₀ ℕ ↦ w 0) heq
        simp only [Finsupp.smul_apply, smul_eq_mul, abelianGen_apply, ↓reduceIte, mul_one] at hev
        exact (hc_lt j).ne hev
    have hrep_sum : l.sum = m ^ k • abelianGen 0 := by
      have hfilter : ∑ j ∈ active, (c j) ^ k • abelianGen (0 : Fin 1) =
          ∑ j : Fin (Nat.waringNumber k), (c j) ^ k • abelianGen (0 : Fin 1) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro j _ hj_not
        have hc0 : c j = 0 := by
          have : ¬ (1 ≤ c j) := fun h1 ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
          omega
        rw [hc0, Nat.zero_pow (by omega : 0 < k), zero_smul]
      have hlist_sum : (active.toList.map (fun j ↦ (c j) ^ k • abelianGen (0 : Fin 1))).sum =
          ∑ j ∈ active, (c j) ^ k • abelianGen (0 : Fin 1) := by simp
      rw [show l = abelianGen 0 :: active.toList.map (fun j ↦ (c j) ^ k • abelianGen 0) from rfl,
        List.sum_cons, hlist_sum, hfilter, ← Finset.sum_smul, hc]
      conv_lhs => lhs; rw [← one_smul ℕ (abelianGen (0 : Fin 1))]
      rw [← add_smul, add_comm, Nat.sub_add_cancel hmk_pos]
    have hrep_len : l.length ≤ Nat.waringNumber k + 1 := by
      simp only [l, List.length_cons, List.length_map, Finset.length_toList]
      exact Nat.add_le_add_right
        ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin (Nat.waringNumber k))) 1
    rw [abelianWrappedLength_def]
    exact (abelianAugLength_le_of_rep hrep_mem hrep_sum).trans hrep_len

/-- For any integer `k ≥ 2`, the `k`-th power macro set `M = powerMacroSet n k` in `A_n` has
polynomial macro density `|(M ∩ B_G(r))| ≤ n * r ^ (1 / k)` for all `r : ℕ` and achieves infinite
expansion `f_{G'}(s) = ⊤` for all `s ≥ n * Nat.waringNumber k`. -/
theorem abelian_waring_expansion (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (∀ r : ℕ, ((powerMacroSet n k ∩ abelianBall n r).ncard : ℝ) ≤
      (n : ℝ) * (r : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ∧
    (∀ s ≥ n * Nat.waringNumber k, abelianExpansion n (powerMacroSet n k) s = ⊤) := by
  refine ⟨fun _ ↦ powerMacroSet_card_le hk, fun s hs ↦ ?_⟩
  rw [abelianExpansion_eq_top_iff]
  intro r w _
  rw [mem_abelianAugBall_iff_abelianAugLength_le]
  exact (abelianAugLength_powerMacro hk w).trans hs

/-- Unconditional `k = 2` square-macro density and infinite expansion in `A_n` via Lagrange's
four-square theorem: for every `r : ℕ`, `|(M ∩ B_G(r))| ≤ n * √r`, and `f_{G'}(s) = ⊤` for all
`s ≥ 4 * n`. -/
theorem abelian_squares_infinite_expansion (n : ℕ) :
    (∀ r : ℕ,
      ((powerMacroSet n 2 ∩ abelianBall n r).ncard : ℝ) ≤ (n : ℝ) * Real.sqrt r) ∧
    (∀ s ≥ 4 * n, abelianExpansion n (powerMacroSet n 2) s = ⊤) := by
  obtain ⟨hdens, hexp⟩ := abelian_waring_expansion n (le_refl 2)
  refine ⟨fun r ↦ ?_, fun s hs ↦ hexp s ?_⟩
  · rw [Real.sqrt_eq_rpow]
    simpa using hdens r
  · rw [Nat.waringNumber_two]
    omega

end Papers.arxiv_2603_20396
