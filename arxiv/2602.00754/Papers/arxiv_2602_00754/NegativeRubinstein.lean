module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandrima Kayal, Rajat Mittal, Sai Soumya
   Nalli, Manaswi Paraashar, Karthikeya Polisetty, Jayalal Sarma, Nitin Saurabh, "Bounds for
   Hardness Condensation in the Query Model", arXiv:2602.00754,
   https://arxiv.org/abs/2602.00754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Threshold
public import Papers.arxiv_2602_00754.Measures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative Results I: Block Sensitivity, Fractional Block Sensitivity, and Certificate Complexity

This module formalizes Section 3 (`sec:negative-I`) and Definitions `defi:Rubinstein-function` and
`defi:modified-rubinstein` of arXiv:2602.00754 ("Bounds for Hardness Condensation in the Query
Model").

## Main definitions

* `Papers.arxiv_2602_00754.rubinsteinInner` and `Papers.arxiv_2602_00754.rubinstein`:
  Rubinstein's function `RUB = OR_k ∘ g` (`defi:Rubinstein-function`).
* `Papers.arxiv_2602_00754.modRubinsteinInner` and `Papers.arxiv_2602_00754.modRubinstein`:
  the modified Rubinstein function `f_m = OR_{m²} ∘ g_m` on `m⁴ = (m²)²` bits
  (`defi:modified-rubinstein`, where `k = m²` and `√k = m`).

## Main results

* `Papers.arxiv_2602_00754.bounds_modRubinstein`: `C₀(f_m) = m³`, `bs₀(f_m) = m³`,
  `bs₁(f_m) = m²`, and `C₁(f_m) = m²` (`lem:bounds-mod-rub`).
* `Papers.arxiv_2602_00754.certificateComplexity_modRubinstein_comp_fill_le`: for every
  restriction `ρ`, `C(f_m|_ρ) ≤ 3 m² + |ρ.free| / m`; in particular `|ρ.free| ≤ c m³` implies
  `C(f_m|_ρ) ≤ (3 + c) m²` (`lem:bounds-restricted`).
* `Papers.arxiv_2602_00754.bs_cert_condensation` and
  `Papers.arxiv_2602_00754.bs_cert_condensation_intro`: `bs(f_m) = fbs(f_m) = C(f_m) = m³` while
  every restriction leaving at most `c m³` free variables collapses `bs`, `fbs`, and `C` to at most
  `(3 + c) m²` (`thm:bs-cert-condensation`, `thm:bs-cert-condensation-intro`).
-/

public section

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2602_00754

/-! ### Rubinstein's function and the modified Rubinstein function -/

/-- The inner block function `g : {0,1}^k → {0,1}` of Rubinstein's function
(`defi:Rubinstein-function`): `g(y) = 1` iff `y` consists of two consecutive ones and zeroes
elsewhere. -/
@[expose] def rubinsteinInner (k : ℕ) (y : BitString k) : Bool :=
  decide (∃ a : Fin (k + 1), a.val + 2 ≤ k ∧
    ∀ j : Fin k, y j = decide (a.val ≤ j.val ∧ j.val < a.val + 2))

/-- Rubinstein's function `RUB = OR_k ∘ g` on `k²` variables (`defi:Rubinstein-function`). -/
@[expose] def rubinstein (k : ℕ) : BooleanFunction (k * k) :=
  compose (threshold k 1) (rubinsteinInner k)

/-- The inner block function `g_m : {0,1}^{m²} → {0,1}` of the modified Rubinstein function
(`defi:modified-rubinstein`, with `k = m²` and `√k = m`): `g_m(y) = 1` iff `y` consists of `m`
consecutive ones and zeroes elsewhere. -/
@[expose] def modRubinsteinInner (m : ℕ) (y : BitString (m * m)) : Bool :=
  decide (∃ a : Fin (m * m + 1), a.val + m ≤ m * m ∧
    ∀ j : Fin (m * m), y j = decide (a.val ≤ j.val ∧ j.val < a.val + m))

/-- The modified Rubinstein function `f_m = OR_{m²} ∘ g_m` on `(m²)²` variables
(`defi:modified-rubinstein`). -/
@[expose] def modRubinstein (m : ℕ) : BooleanFunction ((m * m) * (m * m)) :=
  compose (threshold (m * m) 1) (modRubinsteinInner m)

/-- Characterization of `modRubinsteinInner m y = true`. -/
theorem modRubinsteinInner_eq_true_iff {m : ℕ} {y : BitString (m * m)} :
    modRubinsteinInner m y = true ↔
      ∃ a : ℕ, a + m ≤ m * m ∧ ∀ j : Fin (m * m), y j = decide (a ≤ j.val ∧ j.val < a + m) := by
  simp only [modRubinsteinInner, decide_eq_true_eq]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a.val, ha, h⟩, fun ⟨a, ha, h⟩ ↦ ⟨⟨a, by omega⟩, ha, h⟩⟩

/-- Characterization of `modRubinstein m x = true`: some block satisfies `modRubinsteinInner m`. -/
theorem modRubinstein_eq_true_iff {m : ℕ} {x : BitString ((m * m) * (m * m))} :
    modRubinstein m x = true ↔ ∃ i : Fin (m * m), modRubinsteinInner m (blockSlice x i) = true := by
  simp only [modRubinstein, compose_apply, threshold_apply, decide_eq_true_eq, weight,
    Finset.one_le_card, Finset.Nonempty, mem_filter, mem_univ, true_and]

/-- Characterization of `modRubinstein m x = false`: every block satisfies
`modRubinsteinInner m = false`. -/
theorem modRubinstein_eq_false_iff {m : ℕ} {x : BitString ((m * m) * (m * m))} :
    modRubinstein m x = false ↔
      ∀ i : Fin (m * m), modRubinsteinInner m (blockSlice x i) = false := by
  constructor
  · intro hx i
    by_contra h
    have ht : modRubinsteinInner m (blockSlice x i) = true := Bool.eq_true_of_not_eq_false h
    exact Bool.false_ne_true (hx.symm.trans (modRubinstein_eq_true_iff.mpr ⟨i, ht⟩))
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ := modRubinstein_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne)
    exact Bool.false_ne_true ((h i).symm.trans hi)

/-! ### Inner block complexity helpers -/

section InnerBounds

/-- Every `1`-input of `modRubinsteinInner m` has Hamming weight `m`. -/
private theorem weight_of_modRubinsteinInner_eq_true {m : ℕ} {y : BitString (m * m)}
    (hy : modRubinsteinInner m y = true) : weight y = m := by
  obtain ⟨a, ha, hy⟩ := modRubinsteinInner_eq_true_iff.mp hy
  unfold weight
  have hbij : #(univ.filter fun j : Fin (m * m) ↦ y j = true) = #(Finset.Ico a (a + m)) := by
    refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
    · intro j hj
      have h1 := (mem_filter.mp hj).2
      rw [hy j, decide_eq_true_eq] at h1
      exact Finset.mem_Ico.mpr h1
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
      refine ⟨⟨t, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [hy ⟨t, by omega⟩, decide_eq_true_eq]
      exact ⟨ht1, ht2⟩
  rw [hbij, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Every coordinate is sensitive at every `1`-input of `modRubinsteinInner m`. -/
private theorem isSensitiveCoord_modRubinsteinInner_of_true {m : ℕ} {y : BitString (m * m)}
    (hy : modRubinsteinInner m y = true) (j : Fin (m * m)) :
    IsSensitiveCoord (modRubinsteinInner m) y j := by
  change modRubinsteinInner m (Function.update y j (!y j)) ≠ modRubinsteinInner m y
  rw [hy]
  intro hflip
  have hw1 := weight_of_modRubinsteinInner_eq_true hy
  have hw2 := weight_of_modRubinsteinInner_eq_true hflip
  cases hyj : y j with
  | true =>
    rw [hyj, Bool.not_true] at hw2
    have hwf := weight_update_false hyj
    omega
  | false =>
    rw [hyj, Bool.not_false] at hw2
    have hwt := weight_update_true hyj
    omega

/-- The `1`-input of `modRubinsteinInner m` with ones in positions `t * m, ..., t * m + m - 1`. -/
private def blockOneInput {m : ℕ} (t : Fin m) : BitString (m * m) :=
  fun j ↦ decide (t.val * m ≤ j.val ∧ j.val < t.val * m + m)

/-- `modRubinsteinInner m (blockOneInput t) = true`. -/
private theorem modRubinsteinInner_blockOneInput {m : ℕ} (t : Fin m) :
    modRubinsteinInner m (blockOneInput t) = true := by
  rw [modRubinsteinInner_eq_true_iff]
  refine ⟨t.val * m, ?_, fun j ↦ rfl⟩
  have h1 : (t.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt t.isLt)
  linarith

/-- Length of the contiguous run of elements of `F ⊆ Fin N` ending at `k - 1`. -/
private def runLen {N : ℕ} (F : Finset (Fin N)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < N then if (⟨k, h⟩ : Fin N) ∈ F then runLen F k + 1 else 0 else 0

/-- If `runLen F k ≥ t`, then every index in `[k - t, k)` lies in `F` and `runLen` decreases by
`1` per step backwards. -/
private theorem runLen_sub_and_mem {N : ℕ} (F : Finset (Fin N)) :
    ∀ k t : ℕ, t ≤ runLen F k →
      runLen F (k - t) = runLen F k - t ∧
        ∀ s : ℕ, s < t → ∃ h : k - 1 - s < N, (⟨k - 1 - s, h⟩ : Fin N) ∈ F := by
  intro k t
  induction t generalizing k with
  | zero =>
    intro _
    exact ⟨by simp, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro hle
    cases k with
    | zero =>
      simp [runLen] at hle
    | succ k =>
      have hklt : k < N := by
        by_contra hnot
        simp only [runLen, hnot, ↓reduceDIte] at hle
        omega
      have hkmem : (⟨k, hklt⟩ : Fin N) ∈ F := by
        by_contra hnot
        simp only [runLen, hklt, ↓reduceDIte, hnot, ↓reduceIte] at hle
        omega
      have hrl : runLen F (k + 1) = runLen F k + 1 := by
        simp only [runLen, hklt, ↓reduceDIte, hkmem, ↓reduceIte]
      have hle' : t ≤ runLen F k := by omega
      obtain ⟨hsub, hmem⟩ := ih k hle'
      refine ⟨?_, ?_⟩
      · have heq : k + 1 - (t + 1) = k - t := by omega
        rw [heq, hsub, hrl]
        omega
      · intro s hs
        cases s with
        | zero =>
          exact ⟨hklt, hkmem⟩
        | succ s =>
          have hs' : s < t := by omega
          obtain ⟨hlt, hm⟩ := hmem s hs'
          have heq : k + 1 - 1 - (s + 1) = k - 1 - s := by omega
          exact ⟨by omega, by convert hm using 2⟩

/-- Along any contiguous block `[a, a + t) ⊆ F`, `runLen F (a + t) = runLen F a + t`. -/
private theorem runLen_add_of_block {N : ℕ} (F : Finset (Fin N)) (a : ℕ) :
    ∀ t : ℕ, (∀ s < t, ∃ h : a + s < N, (⟨a + s, h⟩ : Fin N) ∈ F) →
      runLen F (a + t) = runLen F a + t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro hall
    have hprev := ih fun s hs ↦ hall s (Nat.lt_succ_of_lt hs)
    obtain ⟨hlt, hmem⟩ := hall t (Nat.lt_succ_self t)
    have hstep : runLen F (a + t + 1) = runLen F (a + t) + 1 := by
      simp only [runLen, hlt, ↓reduceDIte, hmem, ↓reduceIte]
    rw [← Nat.add_assoc, hstep, hprev]
    omega

/-- Hitting set of every contiguous length-`m` block inside `F`: indices `j ∈ F` whose run length
ending at `j` is a positive multiple of `m`. Its size is at most `#F / m`. -/
private def runHitSet {N : ℕ} (m : ℕ) (F : Finset (Fin N)) : Finset (Fin N) :=
  F.filter fun j ↦ runLen F (j.val + 1) % m = 0

/-- `#(runHitSet m F) ≤ #F / m` for every `m ≥ 1`. -/
private theorem card_runHitSet_le {N m : ℕ} (hm : 1 ≤ m) (F : Finset (Fin N)) :
    #(runHitSet m F) ≤ #F / m := by
  rw [Nat.le_div_iff_mul_le hm]
  have hmul : #(runHitSet m F) * m = #(runHitSet m F ×ˢ (univ : Finset (Fin m))) := by
    rw [card_product, card_univ, Fintype.card_fin]
  rw [hmul]
  have hrl_ge {j : Fin N} (hj : j ∈ runHitSet m F) : m ≤ runLen F (j.val + 1) := by
    have hjF : j ∈ F := (mem_filter.mp hj).1
    have hmod : runLen F (j.val + 1) % m = 0 := (mem_filter.mp hj).2
    have hpos : 1 ≤ runLen F (j.val + 1) := by
      have : runLen F (j.val + 1) = runLen F j.val + 1 := by
        simp only [runLen, j.isLt, ↓reduceDIte, hjF, ↓reduceIte]
      omega
    have hdvd : m ∣ runLen F (j.val + 1) := Nat.dvd_of_mod_eq_zero hmod
    exact Nat.le_of_dvd hpos hdvd
  refine Finset.card_le_card_of_injOn (fun p : Fin N × Fin m ↦ ⟨p.1.val - p.2.val, by omega⟩)
    ?_ ?_
  · intro ⟨j, t⟩ hp
    have hj : j ∈ runHitSet m F := (mem_product.mp (mem_coe.mp hp)).1
    have hge := hrl_ge hj
    have hlt : t.val < runLen F (j.val + 1) := lt_of_lt_of_le t.isLt hge
    obtain ⟨_, hmem⟩ := runLen_sub_and_mem F (j.val + 1) (t.val + 1) (by omega)
    obtain ⟨_, hjmem⟩ := hmem t.val (Nat.lt_succ_self _)
    have heq : j.val - t.val = j.val + 1 - 1 - t.val := by omega
    exact mem_coe.mpr (by convert hjmem using 2)
  · intro ⟨j₁, t₁⟩ hp₁ ⟨j₂, t₂⟩ hp₂ heq
    have hj₁ : j₁ ∈ runHitSet m F := (mem_product.mp (mem_coe.mp hp₁)).1
    have hj₂ : j₂ ∈ runHitSet m F := (mem_product.mp (mem_coe.mp hp₂)).1
    have hmod₁ : runLen F (j₁.val + 1) % m = 0 := (mem_filter.mp hj₁).2
    have hmod₂ : runLen F (j₂.val + 1) % m = 0 := (mem_filter.mp hj₂).2
    have hge₁ := hrl_ge hj₁
    have hge₂ := hrl_ge hj₂
    have hval : j₁.val - t₁.val = j₂.val - t₂.val := congrArg Fin.val heq
    have hrl_le : ∀ k, runLen F k ≤ k := fun k ↦ by
      induction k with
      | zero => simp [runLen]
      | succ k ih =>
        simp only [runLen]
        split_ifs <;> omega
    have hle₁ : t₁.val ≤ j₁.val := by have := hrl_le (j₁.val + 1); omega
    have hle₂ : t₂.val ≤ j₂.val := by have := hrl_le (j₂.val + 1); omega
    have hsub₁ := (runLen_sub_and_mem F (j₁.val + 1) t₁.val (by omega)).1
    have hsub₂ := (runLen_sub_and_mem F (j₂.val + 1) t₂.val (by omega)).1
    have hidx : j₁.val + 1 - t₁.val = j₂.val + 1 - t₂.val := by omega
    have hrleq : runLen F (j₁.val + 1) - t₁.val = runLen F (j₂.val + 1) - t₂.val := by
      rw [← hsub₁, hidx, hsub₂]
    have ht_eq : t₁.val = t₂.val := by
      obtain ⟨q₁, hq₁⟩ := Nat.dvd_of_mod_eq_zero hmod₁
      obtain ⟨q₂, hq₂⟩ := Nat.dvd_of_mod_eq_zero hmod₂
      have ht1 := t₁.isLt
      have ht2 := t₂.isLt
      rw [hq₁] at hrleq hge₁
      rw [hq₂] at hrleq hge₂
      have hdiff : m * q₁ + t₂.val = m * q₂ + t₁.val := by omega
      have hmod_eq := congrArg (· % m) hdiff
      simp only [Nat.mul_add_mod] at hmod_eq
      rw [Nat.mod_eq_of_lt ht2, Nat.mod_eq_of_lt ht1] at hmod_eq
      exact hmod_eq.symm
    have hj_eq : j₁ = j₂ := Fin.ext (by omega)
    exact Prod.ext hj_eq (Fin.ext ht_eq)

/-- Every contiguous block `[a, a + m) ⊆ F` contains an element of `runHitSet m F`. -/
private theorem exists_mem_runHitSet_of_block {N m : ℕ} (hm : 1 ≤ m) (F : Finset (Fin N))
    (a : ℕ) (ha : a + m ≤ N) (hsub : ∀ j : Fin N, a ≤ j.val → j.val < a + m → j ∈ F) :
    ∃ j ∈ runHitSet m F, a ≤ j.val ∧ j.val < a + m := by
  set t := m - runLen F a % m
  have ht_pos : 1 ≤ t := by
    have : runLen F a % m < m := Nat.mod_lt _ hm
    omega
  have ht_le : t ≤ m := Nat.sub_le m _
  let j : Fin N := ⟨a + t - 1, by omega⟩
  have hj_lo : a ≤ j.val := by dsimp [j]; omega
  have hj_hi : j.val < a + m := by dsimp [j]; omega
  have hjF : j ∈ F := hsub j hj_lo hj_hi
  have hrl : runLen F (j.val + 1) = runLen F a + t := by
    have heq : j.val + 1 = a + t := by dsimp [j]; omega
    rw [heq]
    refine runLen_add_of_block F a t fun s hs ↦ ?_
    exact ⟨by omega, hsub ⟨a + s, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
  have hmod : runLen F (j.val + 1) % m = 0 := by
    rw [hrl]
    have hlt : runLen F a % m < m := Nat.mod_lt _ hm
    have hdiv := Nat.div_add_mod (runLen F a) m
    have heq : runLen F a + t = m * (runLen F a / m + 1) := by
      dsimp [t]
      rw [Nat.mul_add, mul_one]
      omega
    rw [heq, Nat.mul_mod_right]
  exact ⟨j, mem_filter.mpr ⟨hjF, hmod⟩, hj_lo, hj_hi⟩

/-- For any non-all-zero `0`-input `y` of `modRubinsteinInner m` (`m ≥ 1`), `C(g_m, y) ≤ 3`
(covering Types T1, T2, and T3 from `lem:bounds-mod-rub`), and `C(g₂, y) ≤ 2` when `m = 2`. -/
private theorem certificateComplexityAt_modRubinsteinInner_of_exists_true {m : ℕ} (hm : 1 ≤ m)
    {y : BitString (m * m)} (hy0 : modRubinsteinInner m y = false)
    (htrue : ∃ j : Fin (m * m), y j = true) :
    certificateComplexityAt (modRubinsteinInner m) y ≤ if m = 2 then 2 else 3 := by
  classical
  let T : Finset (Fin (m * m)) := univ.filter fun j ↦ y j = true
  have hTne : T.Nonempty := by
    obtain ⟨j, hj⟩ := htrue
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let iMin : Fin (m * m) := T.min' hTne
  let iMax : Fin (m * m) := T.max' hTne
  have hiMin_t : y iMin = true := (mem_filter.mp (T.min'_mem hTne)).2
  have hiMax_t : y iMax = true := (mem_filter.mp (T.max'_mem hTne)).2
  have hiMin_le (j : Fin (m * m)) (hj : y j = true) : iMin ≤ j :=
    T.min'_le j (mem_filter.mpr ⟨mem_univ j, hj⟩)
  have hle_iMax (j : Fin (m * m)) (hj : y j = true) : j ≤ iMax :=
    T.le_max' j (mem_filter.mpr ⟨mem_univ j, hj⟩)
  have hminmax : iMin.val ≤ iMax.val := hiMin_le iMax hiMax_t
  -- Helper: any 2-element certificate closes both `m = 2` and `m ≠ 2` cases.
  have hle2_goal : 2 ≤ if m = 2 then 2 else 3 := by split_ifs <;> omega
  -- Type T1: `iMax - iMin ≥ m` gives a 2-bit certificate `{iMin, iMax}`.
  by_cases hT1 : m ≤ iMax.val - iMin.val
  · have hcert : IsCertificate (modRubinsteinInner m) y {iMin, iMax} := by
      intro z hz
      rw [hy0]
      by_contra hzt
      obtain ⟨a, _, ha⟩ := modRubinsteinInner_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hzt)
      have hz1 : z iMin = true := (hz iMin (by simp)).trans hiMin_t
      have hz2 : z iMax = true := (hz iMax (by simp)).trans hiMax_t
      have h1 := decide_eq_true_eq.mp ((ha iMin).symm.trans hz1)
      have h2 := decide_eq_true_eq.mp ((ha iMax).symm.trans hz2)
      omega
    have hcard : #({iMin, iMax} : Finset (Fin (m * m))) ≤ 2 := card_le_two
    exact (certificateComplexityAt_le hcert).trans (hcard.trans hle2_goal)
  -- Type T2: some `j` strictly between `iMin` and `iMax` has `y j = false`.
  by_cases hT2 : ∃ j : Fin (m * m), iMin.val < j.val ∧ j.val < iMax.val ∧ y j = false
  · obtain ⟨j, hj1, hj2, hj0⟩ := hT2
    -- Notice this requires `iMax - iMin ≥ 2`, so `m ≥ 3` (since `iMax - iMin < m`).
    have hm3 : m ≠ 2 := by omega
    have hcert : IsCertificate (modRubinsteinInner m) y {iMin, j, iMax} := by
      intro z hz
      rw [hy0]
      by_contra hzt
      obtain ⟨a, _, ha⟩ := modRubinsteinInner_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hzt)
      have hz1 : z iMin = true := (hz iMin (by simp)).trans hiMin_t
      have hz2 : z j = false := (hz j (by simp)).trans hj0
      have hz3 : z iMax = true := (hz iMax (by simp)).trans hiMax_t
      have h1 := decide_eq_true_eq.mp ((ha iMin).symm.trans hz1)
      have h3 := decide_eq_true_eq.mp ((ha iMax).symm.trans hz3)
      have h2 : z j = true := (ha j).trans (decide_eq_true ⟨by omega, by omega⟩)
      exact Bool.false_ne_true (hz2.symm.trans h2)
    have hcard : #({iMin, j, iMax} : Finset (Fin (m * m))) ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
    exact (certificateComplexityAt_le hcert).trans (by simp only [hm3, ↓reduceIte]; exact hcard)
  -- Type T3: `y` is a contiguous run of `1 ≤ ℓ < m` true bits `[iMin, iMax]`.
  push Not at hT1 hT2
  have hrun_len : iMax.val - iMin.val + 1 < m := by
    by_contra hge
    have heq : iMax.val - iMin.val + 1 = m := by omega
    have htrue_y : modRubinsteinInner m y = true := by
      rw [modRubinsteinInner_eq_true_iff]
      refine ⟨iMin.val, by omega, fun j ↦ ?_⟩
      by_cases hmem : iMin.val ≤ j.val ∧ j.val < iMin.val + m
      · rw [decide_eq_true hmem]
        by_cases h1 : j = iMin
        · exact h1 ▸ hiMin_t
        · by_cases h2 : j = iMax
          · exact h2 ▸ hiMax_t
          · exact Bool.eq_true_of_not_eq_false (hT2 j (by omega) (by omega))
      · rw [decide_eq_false hmem]
        by_contra hne
        have hjt : y j = true := Bool.eq_true_of_not_eq_false hne
        have hlo := hiMin_le j hjt
        have hhi := hle_iMax j hjt
        exact hmem ⟨hlo, by omega⟩
    exact Bool.false_ne_true (hy0.symm.trans htrue_y)
  -- Subcase T3(ii) left boundary: `iMin = 0`.
  have hm_le_sq : m ≤ m * m := Nat.le_mul_self m
  have hiMin_lt : iMin.val < m * m := iMin.isLt
  have hiMax_lt : iMax.val < m * m := iMax.isLt
  by_cases hleft : iMin.val = 0
  · let r : Fin (m * m) := ⟨iMax.val + 1, by omega⟩
    have hr_val : r.val = iMax.val + 1 := rfl
    have hr0 : y r = false := by
      by_contra hne
      have hle := hle_iMax r (Bool.eq_true_of_not_eq_false hne)
      omega
    have hcert : IsCertificate (modRubinsteinInner m) y {iMin, r} := by
      intro z hz
      rw [hy0]
      by_contra hzt
      obtain ⟨a, _, ha⟩ := modRubinsteinInner_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hzt)
      have hz1 : z iMin = true := (hz iMin (by simp)).trans hiMin_t
      have hz2 : z r = false := (hz r (by simp)).trans hr0
      have h1 := decide_eq_true_eq.mp ((ha iMin).symm.trans hz1)
      have ha0 : a = 0 := by omega
      have h2 : z r = true := (ha r).trans (decide_eq_true ⟨by omega, by omega⟩)
      exact Bool.false_ne_true (hz2.symm.trans h2)
    exact (certificateComplexityAt_le hcert).trans (card_le_two.trans hle2_goal)
  -- Subcase T3(ii) right boundary: `iMax + 1 = m * m`.
  by_cases hright : iMax.val + 1 = m * m
  · let l : Fin (m * m) := ⟨iMin.val - 1, by omega⟩
    have hl_val : l.val = iMin.val - 1 := rfl
    have hl0 : y l = false := by
      by_contra hne
      have hle := hiMin_le l (Bool.eq_true_of_not_eq_false hne)
      omega
    have hcert : IsCertificate (modRubinsteinInner m) y {l, iMax} := by
      intro z hz
      rw [hy0]
      by_contra hzt
      obtain ⟨a, ha_le, ha⟩ := modRubinsteinInner_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hzt)
      have hz1 : z l = false := (hz l (by simp)).trans hl0
      have hz2 : z iMax = true := (hz iMax (by simp)).trans hiMax_t
      have h2 := decide_eq_true_eq.mp ((ha iMax).symm.trans hz2)
      have hl_val : l.val = iMin.val - 1 := rfl
      have hl_true : z l = true :=
        (ha l).trans (decide_eq_true ⟨by omega, by omega⟩)
      exact Bool.false_ne_true (hz1.symm.trans hl_true)
    exact (certificateComplexityAt_le hcert).trans (card_le_two.trans hle2_goal)
  -- Subcase T3(i) interior run `0 1^ℓ 0`: `l = iMin - 1` and `r = iMax + 1` both exist and are `0`.
  let l : Fin (m * m) := ⟨iMin.val - 1, by omega⟩
  let r : Fin (m * m) := ⟨iMax.val + 1, by omega⟩
  have hl_val : l.val = iMin.val - 1 := rfl
  have hr_val : r.val = iMax.val + 1 := rfl
  have hl0 : y l = false := by
    by_contra hne
    have hle := hiMin_le l (Bool.eq_true_of_not_eq_false hne)
    omega
  have hr0 : y r = false := by
    by_contra hne
    have hle := hle_iMax r (Bool.eq_true_of_not_eq_false hne)
    omega
  by_cases hm2 : m = 2
  · -- For `m = 2`, `l` and `r` alone (at distance `2 = m`) hit every length-2 interval in `Fin 4`!
    have hcert : IsCertificate (modRubinsteinInner m) y {l, r} := by
      intro z hz
      rw [hy0]
      by_contra hzt
      obtain ⟨a, ha_le, ha⟩ := modRubinsteinInner_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hzt)
      have hzl : z l = false := (hz l (by simp)).trans hl0
      have hzr : z r = false := (hz r (by simp)).trans hr0
      have hnotl : ¬(a ≤ l.val ∧ l.val < a + m) := fun h ↦
        Bool.false_ne_true (hzl.symm.trans ((ha l).trans (decide_eq_true h)))
      have hnotr : ¬(a ≤ r.val ∧ r.val < a + m) := fun h ↦
        Bool.false_ne_true (hzr.symm.trans ((ha r).trans (decide_eq_true h)))
      have hsq : m * m = 4 := by rw [hm2]
      omega
    exact (certificateComplexityAt_le hcert).trans
      (by simp only [hm2, ↓reduceIte]; exact card_le_two)
  · -- For `m ≥ 3`, `{l, iMin, r}` has size `≤ 3`.
    have hcert : IsCertificate (modRubinsteinInner m) y {l, iMin, r} := by
      intro z hz
      rw [hy0]
      by_contra hzt
      obtain ⟨a, _, ha⟩ := modRubinsteinInner_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hzt)
      have hzl : z l = false := (hz l (by simp)).trans hl0
      have hzi : z iMin = true := (hz iMin (by simp)).trans hiMin_t
      have hzr : z r = false := (hz r (by simp)).trans hr0
      have hi := decide_eq_true_eq.mp ((ha iMin).symm.trans hzi)
      have hnotl : ¬(a ≤ l.val ∧ l.val < a + m) := fun h ↦
        Bool.false_ne_true (hzl.symm.trans ((ha l).trans (decide_eq_true h)))
      have hnotr : ¬(a ≤ r.val ∧ r.val < a + m) := fun h ↦
        Bool.false_ne_true (hzr.symm.trans ((ha r).trans (decide_eq_true h)))
      omega
    have hcard : #({l, iMin, r} : Finset (Fin (m * m))) ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
    exact (certificateComplexityAt_le hcert).trans (by simp only [hm2, ↓reduceIte]; exact hcard)

/-- `0`-certificate complexity of the restricted inner block `g_m|_σ` is at most
`max (if m = 2 then 2 else 3) (#σ.free / m)` for every `m ≥ 1` and restriction `σ`. -/
private theorem certificateComplexityAt_modRubinsteinInner_comp_fill_le {m : ℕ} (hm : 1 ≤ m)
    (σ : BitString.PartialAssignment (Fin (m * m))) (z : BitString (m * m))
    (hz : modRubinsteinInner m (σ.fill z) = false) :
    certificateComplexityAt (modRubinsteinInner m ∘ σ.fill) z ≤
      max (if m = 2 then 2 else 3) (#σ.free / m) := by
  by_cases htrue : ∃ j : Fin (m * m), σ.fill z j = true
  · -- Restricting a certificate of `g_m` at `σ.fill z` gives size `≤ 3` (or `≤ 2` for `m = 2`).
    have hbase := certificateComplexityAt_modRubinsteinInner_of_exists_true hm hz htrue
    obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq (modRubinsteinInner m) (σ.fill z)
    have hcert : IsCertificate (modRubinsteinInner m ∘ σ.fill) z S := fun w hw ↦
      hS (σ.fill w) fun j hj ↦ by
        cases hσ : σ j with
        | none =>
          rw [PartialAssignment.fill_of_eq_none hσ, PartialAssignment.fill_of_eq_none hσ]
          exact hw j hj
        | some b =>
          rw [PartialAssignment.fill_of_eq_some hσ, PartialAssignment.fill_of_eq_some hσ]
    exact (certificateComplexityAt_le hcert).trans
      ((hScard.trans_le hbase).trans (le_max_left _ _))
  · -- All-zero case `σ.fill z = 0^{m²}`: use `runHitSet m σ.free` of size `≤ #σ.free / m`.
    push Not at htrue
    have hzero : ∀ j : Fin (m * m), σ.fill z j = false := fun j ↦
      Bool.eq_false_iff.mpr (htrue j)
    have hno_one : ∀ j : Fin (m * m), σ j ≠ some true := fun j hj ↦ by
      have := hzero j
      rw [PartialAssignment.fill_of_eq_some hj] at this
      exact Bool.false_ne_true this.symm
    have hcert : IsCertificate (modRubinsteinInner m ∘ σ.fill) z (runHitSet m σ.free) := by
      intro w hw
      change modRubinsteinInner m (σ.fill w) = modRubinsteinInner m (σ.fill z)
      rw [hz]
      by_contra hwt
      obtain ⟨a, ha, hwa⟩ := modRubinsteinInner_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hwt)
      have hsub : ∀ j : Fin (m * m), a ≤ j.val → j.val < a + m → j ∈ σ.free := fun j h1 h2 ↦ by
        rw [PartialAssignment.mem_free]
        cases hσ : σ j with
        | none => rfl
        | some b =>
          cases b with
          | true => exact absurd hσ (hno_one j)
          | false =>
            have h1' : σ.fill w j = true := (hwa j).trans (decide_eq_true ⟨h1, h2⟩)
            rw [PartialAssignment.fill_of_eq_some hσ] at h1'
            exact absurd h1' Bool.false_ne_true
      obtain ⟨j, hj, h1, h2⟩ := exists_mem_runHitSet_of_block hm σ.free a ha hsub
      have hjfree : j ∈ σ.free := (mem_filter.mp hj).1
      have hnone : σ j = none := PartialAssignment.mem_free.mp hjfree
      have hwf : σ.fill w j = false := by
        have hzj : z j = false := by
          have := hzero j
          rwa [PartialAssignment.fill_of_eq_none hnone] at this
        rw [PartialAssignment.fill_of_eq_none hnone, hw j hj, hzj]
      have hwt' : σ.fill w j = true := (hwa j).trans (decide_eq_true ⟨h1, h2⟩)
      exact Bool.false_ne_true (hwf.symm.trans hwt')
    exact (certificateComplexityAt_le hcert).trans
      ((card_runHitSet_le hm σ.free).trans (le_max_right _ _))

/-- `C₀(g_m) ≤ m` for all `m ≥ 1`. -/
private theorem certificateComplexityAt_modRubinsteinInner_zero_le {m : ℕ} (hm : 1 ≤ m)
    {y : BitString (m * m)} (hy : modRubinsteinInner m y = false) :
    certificateComplexityAt (modRubinsteinInner m) y ≤ m := by
  by_cases hm1 : m = 1
  · subst hm1
    exact (certificateComplexityAt_le_card _ _).trans_eq (by simp)
  · let ρ₀ : BitString.PartialAssignment (Fin (m * m)) := BitString.PartialAssignment.empty
    have h1 := certificateComplexityAt_modRubinsteinInner_comp_fill_le hm ρ₀ y
      (by simpa [ρ₀] using hy)
    have hfree : #ρ₀.free = m * m := by
      simp [ρ₀, BitString.PartialAssignment.free]
    have hdiv : m * m / m = m := Nat.mul_div_cancel m hm
    have hmax : max (if m = 2 then 2 else 3) (m * m / m) ≤ m := by
      rw [hdiv]
      by_cases hm2 : m = 2
      · subst hm2; simp
      · simp only [hm2, ↓reduceIte]
        exact max_le (by omega) le_rfl
    have heq : (modRubinsteinInner m ∘ ρ₀.fill) = modRubinsteinInner m := by
      funext x; simp [ρ₀]
    rw [heq, hfree] at h1
    exact h1.trans hmax

end InnerBounds

/-! ### Main lemmas and theorems of Section 3 -/

/-- **Lemma `lem:bounds-mod-rub`**: For `f_m = modRubinstein m` (`m ≥ 1`, `k = m²`, `k^{1.5} = m³`),
`C₀(f_m) = m³`, `bs₀(f_m) = m³`, `bs₁(f_m) = m²`, and `C₁(f_m) = m²`. -/
theorem bounds_modRubinstein {m : ℕ} (hm : 1 ≤ m) :
    certificateComplexityFor (modRubinstein m) false = m ^ 3 ∧
      blockSensitivityFor (modRubinstein m) false = m ^ 3 ∧
      blockSensitivityFor (modRubinstein m) true = m ^ 2 ∧
      certificateComplexityFor (modRubinstein m) true = m ^ 2 := by
  have hm2_pos : 0 < m * m := Nat.mul_pos hm hm
  -- 1. `C₁(f_m) ≤ m²`: a single block `i` where `g_m(x_i) = true` certifies `f_m(x) = true`.
  have hC1_le : certificateComplexityFor (modRubinstein m) true ≤ m ^ 2 := by
    refine Finset.sup_le fun x hx ↦ ?_
    obtain ⟨i, hi⟩ := modRubinstein_eq_true_iff.mp (mem_filter.mp hx).2
    let S : Finset (Fin ((m * m) * (m * m))) :=
      univ.image fun j : Fin (m * m) ↦ finProdFinEquiv (i, j)
    have hcert : IsCertificate (modRubinstein m) x S := fun y hy ↦ by
      rw [(mem_filter.mp hx).2, modRubinstein_eq_true_iff]
      refine ⟨i, ?_⟩
      have hslice : blockSlice y i = blockSlice x i :=
        funext fun j ↦ hy (finProdFinEquiv (i, j)) (mem_image.mpr ⟨j, mem_univ j, rfl⟩)
      rw [hslice, hi]
    have hcard : #S ≤ m ^ 2 := by
      calc #S ≤ #(univ : Finset (Fin (m * m))) := card_image_le
        _ = m * m := by simp
        _ = m ^ 2 := (sq m).symm
    exact (certificateComplexityAt_le hcert).trans hcard
  -- 2. `m² ≤ bs₁(f_m)`: at the input with block `0` equal to `blockOneInput 0` and other blocks 0,
  -- all `m²` coordinates of block `0` are sensitive!
  have hbs1_ge : m ^ 2 ≤ blockSensitivityFor (modRubinstein m) true := by
    let i₀ : Fin (m * m) := ⟨0, hm2_pos⟩
    let t₀ : Fin m := ⟨0, hm⟩
    let x₁ : BitString ((m * m) * (m * m)) := fun p ↦
      let q := finProdFinEquiv.symm p
      if q.1 = i₀ then blockOneInput t₀ q.2 else false
    have hslice0 : blockSlice x₁ i₀ = blockOneInput t₀ := by
      funext j
      rw [blockSlice_apply]
      simp only [x₁, Equiv.symm_apply_apply, ↓reduceIte]
    have hslice_ne {i : Fin (m * m)} (hi : i ≠ i₀) : blockSlice x₁ i = fun _ ↦ false := by
      funext j
      rw [blockSlice_apply]
      simp only [x₁, Equiv.symm_apply_apply, hi, ↓reduceIte]
    have hx₁ : modRubinstein m x₁ = true :=
      modRubinstein_eq_true_iff.mpr ⟨i₀, hslice0 ▸ modRubinsteinInner_blockOneInput t₀⟩
    have hsens : ∀ j : Fin (m * m),
        IsSensitiveCoord (modRubinstein m) x₁ (finProdFinEquiv (i₀, j)) := fun j ↦ by
      change modRubinstein m (Function.update x₁ (finProdFinEquiv (i₀, j))
        (!x₁ (finProdFinEquiv (i₀, j)))) ≠ modRubinstein m x₁
      rw [hx₁]
      intro hflip
      obtain ⟨i, hi⟩ := modRubinstein_eq_true_iff.mp hflip
      by_cases hii : i = i₀
      · subst hii
        rw [blockSlice_update_self, hslice0] at hi
        have hx1j : x₁ (finProdFinEquiv (i₀, j)) = blockOneInput t₀ j := congrFun hslice0 j
        rw [hx1j] at hi
        have hnot : modRubinsteinInner m
            (Function.update (blockOneInput t₀) j (!(blockOneInput t₀ j))) ≠
            modRubinsteinInner m (blockOneInput t₀) :=
          isSensitiveCoord_modRubinsteinInner_of_true
            (modRubinsteinInner_blockOneInput t₀) j
        rw [modRubinsteinInner_blockOneInput t₀] at hnot
        exact hnot hi
      · rw [blockSlice_update_ne x₁ hii, hslice_ne hii] at hi
        have hw := weight_of_modRubinsteinInner_eq_true hi
        have hw0 : weight (fun _ : Fin (m * m) ↦ false) = 0 := by simp [weight]
        omega
    have hsub : (univ.image fun j : Fin (m * m) ↦ finProdFinEquiv (i₀, j)) ⊆
        sensitiveCoords (modRubinstein m) x₁ := fun p hp ↦ by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hp
      exact mem_sensitiveCoords.mpr (hsens j)
    have hcard : #(univ.image fun j : Fin (m * m) ↦ finProdFinEquiv (i₀, j)) = m ^ 2 := by
      rw [card_image_of_injective _ (fun j₁ j₂ h ↦ congrArg Prod.snd (finProdFinEquiv.injective h)),
        card_univ, Fintype.card_fin, sq]
    calc
      m ^ 2 = #(univ.image fun j : Fin (m * m) ↦ finProdFinEquiv (i₀, j)) := hcard.symm
      _ ≤ sensitivityAt (modRubinstein m) x₁ := card_le_card hsub
      _ ≤ blockSensitivityAt (modRubinstein m) x₁ := sensitivityAt_le_blockSensitivityAt _ _
      _ ≤ blockSensitivityFor (modRubinstein m) true :=
          blockSensitivityAt_le_blockSensitivityFor hx₁
  -- 3. `C₀(f_m) ≤ m³`: combine `m²` inner `0`-certificates of size `≤ m`.
  have hC0_le : certificateComplexityFor (modRubinstein m) false ≤ m ^ 3 := by
    refine Finset.sup_le fun x hx ↦ ?_
    have hx0 := modRubinstein_eq_false_iff.mp (mem_filter.mp hx).2
    have hex : ∀ i : Fin (m * m), ∃ S : Finset (Fin (m * m)),
        IsCertificate (modRubinsteinInner m) (blockSlice x i) S ∧ #S ≤ m := fun i ↦ by
      obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq (modRubinsteinInner m) (blockSlice x i)
      exact ⟨S, hS, hScard.trans_le (certificateComplexityAt_modRubinsteinInner_zero_le hm (hx0 i))⟩
    choose S hS hScard using hex
    let Stot : Finset (Fin ((m * m) * (m * m))) :=
      univ.biUnion fun i : Fin (m * m) ↦ (S i).image fun j ↦ finProdFinEquiv (i, j)
    have hcert : IsCertificate (modRubinstein m) x Stot := fun y hy ↦ by
      rw [(mem_filter.mp hx).2, modRubinstein_eq_false_iff]
      intro i
      rw [← hx0 i]
      exact hS i (blockSlice y i) fun j hj ↦
        hy (finProdFinEquiv (i, j))
          (mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨j, hj, rfl⟩⟩)
    have hcard : #Stot ≤ m ^ 3 := by
      calc
        #Stot ≤ ∑ i : Fin (m * m), #((S i).image fun j ↦ finProdFinEquiv (i, j)) :=
            card_biUnion_le
        _ ≤ ∑ i : Fin (m * m), #(S i) := sum_le_sum fun i _ ↦ card_image_le
        _ ≤ ∑ _i : Fin (m * m), m := sum_le_sum fun i _ ↦ hScard i
        _ = (m * m) * m := by simp
        _ = m ^ 3 := by ring
    exact (certificateComplexityAt_le hcert).trans hcard
  -- 4. `m³ ≤ bs₀(f_m)`: at `0^{m⁴}`, the `m³` disjoint length-`m` blocks
  -- `B(i, t) = { (i, t*m + s) | s ∈ Fin m }` are pairwise disjoint and sensitive!
  have hbs0_ge : m ^ 3 ≤ blockSensitivityFor (modRubinstein m) false := by
    let x₀ : BitString ((m * m) * (m * m)) := fun _ ↦ false
    have hx₀ : modRubinstein m x₀ = false := by
      rw [modRubinstein_eq_false_iff]
      intro i
      by_contra h
      have hw := weight_of_modRubinsteinInner_eq_true (Bool.eq_true_of_not_eq_false h)
      have hw0 : weight (blockSlice x₀ i) = 0 := by simp [weight, blockSlice_apply, x₀]
      omega
    let mkBlock (p : Fin (m * m) × Fin m) : Block ((m * m) * (m * m)) :=
      univ.image fun s : Fin m ↦
        finProdFinEquiv (p.1, ⟨p.2.val * m + s.val, by
          have h1 : (p.2.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt p.2.isLt)
          linarith [s.isLt]⟩)
    have hsens_blk (p : Fin (m * m) × Fin m) :
        IsSensitiveBlock (modRubinstein m) x₀ (mkBlock p) := by
      change modRubinstein m (flipBlock (mkBlock p) x₀) ≠ modRubinstein m x₀
      rw [hx₀]
      have htrue : modRubinstein m (flipBlock (mkBlock p) x₀) = true := by
        rw [modRubinstein_eq_true_iff]
        refine ⟨p.1, ?_⟩
        have heq : blockSlice (flipBlock (mkBlock p) x₀) p.1 = blockOneInput p.2 := by
          funext j
          rw [blockSlice_apply]
          simp only [flipBlock, x₀, Bool.not_false, blockOneInput]
          by_cases hmem : finProdFinEquiv (p.1, j) ∈ mkBlock p
          · simp only [hmem, ↓reduceIte]
            obtain ⟨s, -, hs⟩ := mem_image.mp hmem
            have hj := congrArg (fun q : Fin (m * m) × Fin (m * m) ↦ q.2.val)
              (finProdFinEquiv.injective hs)
            dsimp at hj
            symm
            exact decide_eq_true ⟨by omega, by have := s.isLt; omega⟩
          · simp only [hmem, ↓reduceIte]
            symm
            refine decide_eq_false fun ⟨h1, h2⟩ ↦ hmem ?_
            refine mem_image.mpr ⟨⟨j.val - p.2.val * m, by omega⟩, mem_univ _, ?_⟩
            congr 1
            exact Prod.ext rfl (Fin.ext (by dsimp; omega))
        rw [heq]
        exact modRubinsteinInner_blockOneInput p.2
      rw [htrue]
      exact Bool.false_ne_true.symm
    have hdisj : ∀ p₁ p₂ : Fin (m * m) × Fin m, p₁ ≠ p₂ → Disjoint (mkBlock p₁) (mkBlock p₂) := by
      intro p₁ p₂ hne
      rw [disjoint_left]
      intro idx h1 h2
      obtain ⟨s₁, -, hs₁⟩ := mem_image.mp h1
      obtain ⟨s₂, -, hs₂⟩ := mem_image.mp h2
      have hpair := finProdFinEquiv.injective (hs₁.trans hs₂.symm)
      have hfst : p₁.1 = p₂.1 := (Prod.mk.inj hpair).1
      have hsnd : p₁.2.val * m + s₁.val = p₂.2.val * m + s₂.val :=
        congrArg Fin.val (Prod.mk.inj hpair).2
      have ht_eq : p₁.2 = p₂.2 := by
        have h1lt := s₁.isLt
        have h2lt := s₂.isLt
        have hsnd' : m * p₁.2.val + s₁.val = m * p₂.2.val + s₂.val := by linarith
        have hdiv : (m * p₁.2.val + s₁.val) / m = (m * p₂.2.val + s₂.val) / m :=
          congrArg (· / m) hsnd'
        rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt h1lt, Nat.div_eq_of_lt h2lt]
          at hdiv
        exact Fin.ext (by omega)
      exact hne (Prod.ext hfst ht_eq)
    have hinj : Function.Injective mkBlock := fun p₁ p₂ heq ↦ by
      by_contra hne
      have hnon : (mkBlock p₁).Nonempty :=
        (univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩).image _
      obtain ⟨u, hu⟩ := hnon
      exact disjoint_left.mp (hdisj p₁ p₂ hne) hu (heq ▸ hu)
    let F : Finset (Block ((m * m) * (m * m))) := univ.image mkBlock
    have hF : IsSensitiveFamily (modRubinstein m) x₀ F := by
      refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_⟩
      · obtain ⟨p, -, rfl⟩ := mem_image.mp hB
        exact hsens_blk p
      · obtain ⟨p₁, -, rfl⟩ := mem_image.mp (mem_coe.mp hB₁)
        obtain ⟨p₂, -, rfl⟩ := mem_image.mp (mem_coe.mp hB₂)
        exact hdisj p₁ p₂ fun h ↦ hne (congrArg mkBlock h)
    have hFcard : #F = m ^ 3 := by
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin]
      ring
    calc
      m ^ 3 = #F := hFcard.symm
      _ ≤ blockSensitivityAt (modRubinstein m) x₀ := card_le_blockSensitivityAt hF
      _ ≤ blockSensitivityFor (modRubinstein m) false :=
          blockSensitivityAt_le_blockSensitivityFor hx₀
  have hbs0_le_C0 : blockSensitivityFor (modRubinstein m) false ≤
      certificateComplexityFor (modRubinstein m) false :=
    Finset.sup_le fun x hx ↦
      (blockSensitivityAt_le_certificateComplexityAt _ _).trans
        (certificateComplexityAt_le_certificateComplexityFor (mem_filter.mp hx).2)
  have hbs1_le_C1 : blockSensitivityFor (modRubinstein m) true ≤
      certificateComplexityFor (modRubinstein m) true :=
    Finset.sup_le fun x hx ↦
      (blockSensitivityAt_le_certificateComplexityAt _ _).trans
        (certificateComplexityAt_le_certificateComplexityFor (mem_filter.mp hx).2)
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Lemma `lem:bounds-restricted`** (explicit form): for every `m ≥ 1` and every partial
assignment `ρ` on `(m²)²` variables, `C(f_m|_ρ) ≤ 3 m² + |ρ.free| / m`. -/
theorem certificateComplexity_modRubinstein_comp_fill_le {m : ℕ} (hm : 1 ≤ m)
    (ρ : BitString.PartialAssignment (Fin ((m * m) * (m * m)))) :
    certificateComplexity (modRubinstein m ∘ ρ.fill) ≤ 3 * m ^ 2 + #ρ.free / m := by
  have hC1 : certificateComplexityFor (modRubinstein m) true = m ^ 2 :=
    (bounds_modRubinstein hm).2.2.2
  refine Finset.sup_le fun z _ ↦ ?_
  cases hz : modRubinstein m (ρ.fill z) with
  | true =>
    obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq (modRubinstein m) (ρ.fill z)
    have hcert : IsCertificate (modRubinstein m ∘ ρ.fill) z S := fun w hw ↦
      hS (ρ.fill w) fun p hp ↦ by
        cases hρ : ρ p with
        | none =>
          rw [PartialAssignment.fill_of_eq_none hρ, PartialAssignment.fill_of_eq_none hρ]
          exact hw p hp
        | some b =>
          rw [PartialAssignment.fill_of_eq_some hρ, PartialAssignment.fill_of_eq_some hρ]
    have hle1 : #S ≤ m ^ 2 :=
      hScard.trans_le ((certificateComplexityAt_le_certificateComplexityFor hz).trans hC1.le)
    have hle3m : m ^ 2 ≤ 3 * m ^ 2 := by omega
    exact (certificateComplexityAt_le hcert).trans
      (hle1.trans (hle3m.trans (Nat.le_add_right _ _)))
  | false =>
    have hz_all := modRubinstein_eq_false_iff.mp hz
    have hex : ∀ i : Fin (m * m), ∃ S : Finset (Fin (m * m)),
        IsCertificate (modRubinsteinInner m ∘ (partialSlice ρ i).fill) (blockSlice z i) S ∧
          #S ≤ 3 + #(partialSlice ρ i).free / m := fun i ↦ by
      have hi : modRubinsteinInner m ((partialSlice ρ i).fill (blockSlice z i)) = false := by
        rw [← blockSlice_fill]; exact hz_all i
      obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq
        (modRubinsteinInner m ∘ (partialSlice ρ i).fill) (blockSlice z i)
      have hbound := certificateComplexityAt_modRubinsteinInner_comp_fill_le hm
        (partialSlice ρ i) (blockSlice z i) hi
      have hite3 : (if m = 2 then 2 else 3) ≤ 3 := by split_ifs <;> omega
      have hle3 : max (if m = 2 then 2 else 3) (#(partialSlice ρ i).free / m) ≤
          3 + #(partialSlice ρ i).free / m :=
        max_le (hite3.trans (Nat.le_add_right 3 _)) (Nat.le_add_left _ 3)
      exact ⟨S, hS, hScard.trans_le (hbound.trans hle3)⟩
    choose S hS hScard using hex
    let Stot : Finset (Fin ((m * m) * (m * m))) :=
      univ.biUnion fun i : Fin (m * m) ↦ (S i).image fun j ↦ finProdFinEquiv (i, j)
    have hcert : IsCertificate (modRubinstein m ∘ ρ.fill) z Stot := fun w hw ↦ by
      change modRubinstein m (ρ.fill w) = modRubinstein m (ρ.fill z)
      rw [hz, modRubinstein_eq_false_iff]
      intro i
      rw [blockSlice_fill, ← hz_all i, blockSlice_fill]
      exact hS i (blockSlice w i) fun j hj ↦
        hw (finProdFinEquiv (i, j))
          (mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨j, hj, rfl⟩⟩)
    have hdiv_sum :
        ∑ i : Fin (m * m), #(partialSlice ρ i).free / m ≤ #ρ.free / m := by
      rw [Nat.le_div_iff_mul_le hm, Finset.sum_mul, ← sum_card_free_partialSlice ρ]
      exact sum_le_sum fun i _ ↦ Nat.div_mul_le_self _ m
    have hcard : #Stot ≤ 3 * m ^ 2 + #ρ.free / m := by
      calc
        #Stot ≤ ∑ i : Fin (m * m), #((S i).image fun j ↦ finProdFinEquiv (i, j)) :=
            card_biUnion_le
        _ ≤ ∑ i : Fin (m * m), #(S i) := sum_le_sum fun i _ ↦ card_image_le
        _ ≤ ∑ i : Fin (m * m), (3 + #(partialSlice ρ i).free / m) :=
            sum_le_sum fun i _ ↦ hScard i
        _ = (∑ _i : Fin (m * m), 3) + ∑ i : Fin (m * m), #(partialSlice ρ i).free / m :=
            sum_add_distrib
        _ ≤ 3 * m ^ 2 + #ρ.free / m := by
            have h1 : (∑ _i : Fin (m * m), 3) = 3 * m ^ 2 := by simp; ring
            omega
    exact (certificateComplexityAt_le hcert).trans hcard

/-- **Theorem `thm:bs-cert-condensation`** (explicit constants): for every `m ≥ 1` (with
`k = m²`, `n = k² = m⁴`), `f_m = modRubinstein m` satisfies `bs(f_m) = fbs(f_m) = C(f_m) = m³`,
and for every `c : ℕ` and restriction `ρ` with `|ρ.free| ≤ c * m³`,
`bs(f_m|_ρ) ≤ fbs(f_m|_ρ) ≤ C(f_m|_ρ) ≤ (3 + c) * m²`. -/
theorem bs_cert_condensation {m : ℕ} (hm : 1 ≤ m) :
    blockSensitivity (modRubinstein m) = m ^ 3 ∧
      fractionalBlockSensitivity (modRubinstein m) = (m ^ 3 : ℝ) ∧
      certificateComplexity (modRubinstein m) = m ^ 3 ∧
      ∀ (c : ℕ) (ρ : BitString.PartialAssignment (Fin ((m * m) * (m * m)))),
        #ρ.free ≤ c * m ^ 3 →
        (blockSensitivity (modRubinstein m ∘ ρ.fill) : ℝ) ≤
          fractionalBlockSensitivity (modRubinstein m ∘ ρ.fill) ∧
        fractionalBlockSensitivity (modRubinstein m ∘ ρ.fill) ≤
          (certificateComplexity (modRubinstein m ∘ ρ.fill) : ℝ) ∧
        certificateComplexity (modRubinstein m ∘ ρ.fill) ≤ (3 + c) * m ^ 2 := by
  obtain ⟨hC0, hbs0, hbs1, hC1⟩ := bounds_modRubinstein hm
  have hm2_le_m3 : m ^ 2 ≤ m ^ 3 := by
    calc m ^ 2 = m ^ 2 * 1 := (mul_one _).symm
      _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hm
      _ = m ^ 3 := by ring
  have hC : certificateComplexity (modRubinstein m) = m ^ 3 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun x _ ↦ ?_
      cases hfx : modRubinstein m x with
      | false =>
        exact (certificateComplexityAt_le_certificateComplexityFor hfx).trans hC0.le
      | true =>
        exact (certificateComplexityAt_le_certificateComplexityFor hfx).trans
          (hC1.le.trans hm2_le_m3)
    · rw [← hC0]
      exact Finset.sup_le fun x _ ↦ certificateComplexityAt_le_certificateComplexity _ x
  have hbs : blockSensitivity (modRubinstein m) = m ^ 3 := by
    have hle : blockSensitivity (modRubinstein m) ≤ m ^ 3 :=
      (blockSensitivity_le_certificateComplexity _).trans hC.le
    have hge : m ^ 3 ≤ blockSensitivity (modRubinstein m) := by
      rw [← hbs0]
      exact Finset.sup_le fun x _ ↦ blockSensitivityAt_le_blockSensitivity _ x
    omega
  have hfbs : fractionalBlockSensitivity (modRubinstein m) = (m ^ 3 : ℝ) := by
    have h1 : (m ^ 3 : ℝ) ≤ fractionalBlockSensitivity (modRubinstein m) := by
      have := blockSensitivity_le_fractionalBlockSensitivity (modRubinstein m)
      rwa [hbs, Nat.cast_pow] at this
    have h2 : fractionalBlockSensitivity (modRubinstein m) ≤ (m ^ 3 : ℝ) := by
      have := fractionalBlockSensitivity_le_certificateComplexity (modRubinstein m)
      rwa [hC, Nat.cast_pow] at this
    linarith
  refine ⟨hbs, hfbs, hC, fun c ρ hfree ↦ ?_⟩
  refine ⟨blockSensitivity_le_fractionalBlockSensitivity _,
    fractionalBlockSensitivity_le_certificateComplexity _, ?_⟩
  have h1 := certificateComplexity_modRubinstein_comp_fill_le hm ρ
  have hdiv : #ρ.free / m ≤ c * m ^ 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred hm]
    have hmul : c * m ^ 3 = m * (c * m ^ 2) := by ring
    omega
  calc
    certificateComplexity (modRubinstein m ∘ ρ.fill) ≤ 3 * m ^ 2 + #ρ.free / m := h1
    _ ≤ 3 * m ^ 2 + c * m ^ 2 := Nat.add_le_add_left hdiv _
    _ = (3 + c) * m ^ 2 := by ring

/-- **Theorem `thm:bs-cert-condensation-intro`**: for every `m ≥ 1`, there exists an `n`-variate
Boolean function (`n = m⁴`) with `bs(f) = fbs(f) = C(f) = m³` (`= n^{3/4}`) whose restriction to
any `≤ c * m³` free variables satisfies `bs(f|_ρ) ≤ fbs(f|_ρ) ≤ C(f|_ρ) ≤ (3 + c) * m²`
(`= O(M(f)^{2/3}) = O(n^{1/2})`). -/
theorem bs_cert_condensation_intro {m : ℕ} (hm : 1 ≤ m) :
    ∃ (f : BooleanFunction ((m * m) * (m * m))),
      blockSensitivity f = m ^ 3 ∧
      fractionalBlockSensitivity f = (m ^ 3 : ℝ) ∧
      certificateComplexity f = m ^ 3 ∧
      ∀ (c : ℕ) (ρ : BitString.PartialAssignment (Fin ((m * m) * (m * m)))),
        #ρ.free ≤ c * m ^ 3 →
        (blockSensitivity (f ∘ ρ.fill) : ℝ) ≤ fractionalBlockSensitivity (f ∘ ρ.fill) ∧
        fractionalBlockSensitivity (f ∘ ρ.fill) ≤ (certificateComplexity (f ∘ ρ.fill) : ℝ) ∧
        certificateComplexity (f ∘ ρ.fill) ≤ (3 + c) * m ^ 2 :=
  ⟨modRubinstein m, bs_cert_condensation hm⟩

end Papers.arxiv_2602_00754
