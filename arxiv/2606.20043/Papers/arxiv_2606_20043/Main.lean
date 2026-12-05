module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Feng, Zejun Huang, Qifan Wang,
   Yongjiang Wu, "Improved bound on symmetric differences of intersecting families",
   arXiv:2606.20043, https://arxiv.org/abs/2606.20043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.LovaszShadow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2606_20043.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2606_20043.LargeRangeLem1
import Papers.arxiv_2606_20043.LargeRangeLem2
import Papers.arxiv_2606_20043.LogRangeLem4

/-!
# Main Theorem: Symmetric Differences of Intersecting Families

This module combines the large-range theorem (`n ≥ 60 k^(3/2)`) from
`Papers.arxiv_2606_20043.LargeRangeLem2` and the logarithmic-range theorem
(`100 k ln k ≤ n < 60 k^(3/2)`) from `Papers.arxiv_2606_20043.LogRangeLem4` to establish
Theorem 1.2 (`\ref{M1}`, `wqf1.tex:119-125`) of L. Feng, Z. Huang, Q. Wang, and Y. Wu,
*Improved bound on symmetric differences of intersecting families* (`arXiv:2606.20043`),
together with intended-domain non-vacuity witnesses for both regimes.

## Main declarations

- `theorem_M1`: Theorem 1.2 (`\ref{M1}`), upper bound and equality characterization for
  `|𝒮𝒟(ℱ)|` when `k ≥ 50` and `n ≥ 100 k ln k`.
- `theorem_M1_nonvacuous_star`: concrete full-star witness achieving equality in `theorem_M1`.
- `theorem_M1_nonvacuous_log_nonstar`: concrete non-star intersecting witness in the logarithmic
  range `100 k ln k ≤ n < 60 k^(3/2)`.
- `theorem_M1_nonvacuous_large_nonstar`: concrete non-star intersecting witness in the large
  range `n ≥ 60 k^(3/2)`.
- `claim_cl2_full_counterexample`: full-carrier boundary counterexample to the literal
  real-binomial inequality of Claim 3.2 (`wqf1.tex:367-372`).
-/

namespace Papers.arxiv_2606_20043

open Finset

public section

/-! ### Theorem 1.2 (`\ref{M1}`, `wqf1.tex:119-125`) -/

private lemma nat_ge_300_mul {n k : ℕ} (hk : 50 ≤ k)
    (hn : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ)) : 300 * k ≤ n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog : (3 : ℝ) < Real.log (k : ℝ) := by
    have h50 : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hexp3 : Real.exp 3 < 50 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc
        (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        _ < 50 := by norm_num
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (lt_of_lt_of_le hexp3 h50)
  have hreal : 300 * (k : ℝ) ≤ (n : ℝ) := by nlinarith
  exact_mod_cast hreal

/-- For every intersecting `k`-uniform family `ℱ ⊆ ([n] choose k)` with `k ≥ 50` and
`n ≥ 100 k ln k`, `|𝒮𝒟(ℱ)| ≤ ∑_{ℓ=0}^{k-1} C(n - 1, 2ℓ)`, with equality if and only if
`ℱ ⊆ 𝒮_x` and `|𝒮𝒟(ℱ)| = |𝒮𝒟(𝒮_x)|` for some `x : Fin n`. -/
theorem theorem_M1 {n k : ℕ} (hk : 50 ≤ k)
    (hn : 100 * (k : ℝ) * Real.log k ≤ (n : ℝ))
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hInt : (ℱ : Set (Finset (Fin n))).Intersecting) :
    #(symmDiffSet ℱ) ≤ ∑ l ∈ range k, (n - 1).choose (2 * l) ∧
      (#(symmDiffSet ℱ) = ∑ l ∈ range k, (n - 1).choose (2 * l) ↔
        ∃ x : Fin n, ℱ ⊆ fullStar k x ∧
          #(symmDiffSet ℱ) = #(symmDiffSet (fullStar k x))) := by
  by_cases hbig : 60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ)
  · exact theorem_M1_large hk hbig hℱ hInt
  · push Not at hbig
    have hn300 : 300 * k ≤ n := nat_ge_300_mul hk hn
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    have hle : #(symmDiffSet ℱ) ≤ ∑ l ∈ range k, (n - 1).choose (2 * l) := by
      by_cases hdiv : ℱ.diversity = 0
      · have hstar := Finset.isStarFamily_of_diversity_eq_zero hdiv
        simpa [Fintype.card_fin] using
          card_symmDiffSet_le_of_isStarFamily (by omega) (by rw [Fintype.card_fin]; omega)
            hℱ hstar
      · exact (theorem_M1_log hk hn hbig hℱ hInt (Nat.pos_of_ne_zero hdiv)).le
    refine ⟨hle, ?_⟩
    constructor
    · intro heq
      have hdiv : ℱ.diversity = 0 := by
        by_contra hne
        have hlt := theorem_M1_log hk hn hbig hℱ hInt (Nat.pos_of_ne_zero hne)
        omega
      obtain ⟨x, hx⟩ := Set.isStarFamily_iff.mp (Finset.isStarFamily_of_diversity_eq_zero hdiv)
      refine ⟨x, fun F hF ↦ mem_fullStar.mpr ⟨hℱ hF, hx hF⟩, ?_⟩
      rw [heq]
      simpa [Fintype.card_fin] using
        (card_symmDiffSet_fullStar (α := Fin n) (by omega) (by rw [Fintype.card_fin]; omega)
          x).symm
    · rintro ⟨x, _, heq⟩
      rw [heq]
      simpa [Fintype.card_fin] using
        card_symmDiffSet_fullStar (α := Fin n) (by omega) (by rw [Fintype.card_fin]; omega) x

/-! ### Intended-Domain Non-Vacuity Witnesses -/

private lemma log_50_lt_four : Real.log (50 : ℝ) < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  calc
    (50 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
    _ < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)

private lemma exists_nonstar_intersecting_50 {n : ℕ} (hn : 150 ≤ n) :
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized 50 ∧
      (ℱ : Set (Finset (Fin n))).Intersecting ∧
      1 ≤ ℱ.diversity := by
  classical
  let e : ℕ → Fin n := fun i ↦ ⟨i % n, Nat.mod_lt i (by omega)⟩
  have he_inj : ∀ a b : ℕ, a < n → b < n → e a = e b → a = b := by
    intro a b ha hb h
    have hval := congrArg Fin.val h
    dsimp [e] at hval
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval
  let F₁ : Finset (Fin n) := (range 50).image e
  let F₂ : Finset (Fin n) := insert (e 0) ((Ico 50 99).image e)
  let F₃ : Finset (Fin n) := insert (e 1) (insert (e 50) ((Ico 99 147).image e))
  have hcard_img : ∀ s : Finset ℕ, (∀ a ∈ s, a < n) → #(s.image e) = #s := by
    intro s hs
    exact Finset.card_image_of_injOn fun a ha b hb h ↦ he_inj a b (hs a ha) (hs b hb) h
  have hF₁c : #F₁ = 50 := by
    rw [hcard_img _ (fun a ha ↦ by have := mem_range.mp ha; omega), Finset.card_range]
  have h0_not_F₂tail : e 0 ∉ (Ico 50 99).image e := by
    intro h
    rcases mem_image.mp h with ⟨a, ha, hae⟩
    have ha_bounds := mem_Ico.mp ha
    have := he_inj a 0 (by omega) (by omega) hae
    omega
  have hF₂c : #F₂ = 50 := by
    rw [Finset.card_insert_of_notMem h0_not_F₂tail,
      hcard_img _ (fun a ha ↦ by have := mem_Ico.mp ha; omega), Nat.card_Ico]
  have h50_not_F₃tail : e 50 ∉ (Ico 99 147).image e := by
    intro h
    rcases mem_image.mp h with ⟨a, ha, hae⟩
    have ha_bounds := mem_Ico.mp ha
    have := he_inj a 50 (by omega) (by omega) hae
    omega
  have h1_not_F₃rest : e 1 ∉ insert (e 50) ((Ico 99 147).image e) := by
    intro h
    rcases mem_insert.mp h with h150 | htail
    · have := he_inj 1 50 (by omega) (by omega) h150; omega
    · rcases mem_image.mp htail with ⟨a, ha, hae⟩
      have ha_bounds := mem_Ico.mp ha
      have := he_inj a 1 (by omega) (by omega) hae
      omega
  have hF₃c : #F₃ = 50 := by
    rw [Finset.card_insert_of_notMem h1_not_F₃rest,
      Finset.card_insert_of_notMem h50_not_F₃tail,
      hcard_img _ (fun a ha ↦ by have := mem_Ico.mp ha; omega), Nat.card_Ico]
  have h0_F₁ : e 0 ∈ F₁ := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
  have h1_F₁ : e 1 ∈ F₁ := mem_image.mpr ⟨1, mem_range.mpr (by omega), rfl⟩
  have h0_F₂ : e 0 ∈ F₂ := mem_insert_self _ _
  have h50_F₂ : e 50 ∈ F₂ :=
    mem_insert_of_mem (mem_image.mpr ⟨50, mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
  have h1_F₃ : e 1 ∈ F₃ := mem_insert_self _ _
  have h50_F₃ : e 50 ∈ F₃ := mem_insert_of_mem (mem_insert_self _ _)
  refine ⟨{F₁, F₂, F₃}, ?_, ?_, ?_⟩
  · intro A hA
    simp only [mem_coe, mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact hF₁c
    · exact hF₂c
    · exact hF₃c
  · intro A hA B hB hdisj
    simp only [mem_coe, mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hdisj h0_F₁ h0_F₁
    · exact Finset.disjoint_left.mp hdisj h0_F₁ h0_F₂
    · exact Finset.disjoint_left.mp hdisj h1_F₁ h1_F₃
    · exact Finset.disjoint_left.mp hdisj h0_F₂ h0_F₁
    · exact Finset.disjoint_left.mp hdisj h0_F₂ h0_F₂
    · exact Finset.disjoint_left.mp hdisj h50_F₂ h50_F₃
    · exact Finset.disjoint_left.mp hdisj h1_F₃ h1_F₁
    · exact Finset.disjoint_left.mp hdisj h50_F₃ h50_F₂
    · exact Finset.disjoint_left.mp hdisj h1_F₃ h1_F₃
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    by_contra hdiv
    have h0 : ({F₁, F₂, F₃} : Finset (Finset (Fin n))).diversity = 0 := by omega
    obtain ⟨x, hx⟩ := Set.isStarFamily_iff.mp (Finset.isStarFamily_of_diversity_eq_zero h0)
    have hx₁ : x ∈ F₁ := hx (by simp)
    have hx₂ : x ∈ F₂ := hx (by simp)
    have hx₃ : x ∈ F₃ := hx (by simp)
    rcases mem_image.mp hx₁ with ⟨a, ha, rfl⟩
    have ha50 : a < 50 := mem_range.mp ha
    rcases mem_insert.mp hx₂ with h0eq | h2tail
    · have ha0 : a = 0 := he_inj a 0 (by omega) (by omega) h0eq
      subst ha0
      rcases mem_insert.mp hx₃ with h01 | h3rest
      · have := he_inj 0 1 (by omega) (by omega) h01; omega
      · rcases mem_insert.mp h3rest with h050 | h3tail
        · have := he_inj 0 50 (by omega) (by omega) h050; omega
        · rcases mem_image.mp h3tail with ⟨b, hb, hbe⟩
          have hb_b := mem_Ico.mp hb
          have := he_inj b 0 (by omega) (by omega) hbe
          omega
    · rcases mem_image.mp h2tail with ⟨b, hb, hbe⟩
      have hb_b := mem_Ico.mp hb
      have := he_inj b a (by omega) (by omega) hbe
      omega

/-- Intended-domain non-vacuity witness for the equality case of `theorem_M1`:
a full `50`-uniform star on `Fin 25000` satisfies all hypotheses and attains the upper bound. -/
theorem theorem_M1_nonvacuous_star :
    let k : ℕ := 50
    let n : ℕ := 25000
    let x : Fin n := ⟨0, by omega⟩
    let ℱ : Finset (Finset (Fin n)) := fullStar k x
    50 ≤ k ∧
    100 * (k : ℝ) * Real.log k ≤ (n : ℝ) ∧
    (ℱ : Set (Finset (Fin n))).Sized k ∧
    (ℱ : Set (Finset (Fin n))).Intersecting ∧
    #(symmDiffSet ℱ) = ∑ l ∈ range k, (n - 1).choose (2 * l) := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · have hlog := log_50_lt_four
    push_cast
    linarith
  · intro F hF
    exact (mem_fullStar.mp hF).1
  · intro F hF G hG hdisj
    exact Finset.disjoint_left.mp hdisj (mem_fullStar.mp hF).2 (mem_fullStar.mp hG).2
  · simpa [Fintype.card_fin] using
      card_symmDiffSet_fullStar (α := Fin 25000) (k := 50) (by omega)
        (by rw [Fintype.card_fin]; omega) ⟨0, by omega⟩

/-- Intended-domain non-vacuity witness for the logarithmic range (`100 k ln k ≤ n < 60 k^(3/2)`):
at `k = 50, n = 20000`, there exists a non-star intersecting `50`-uniform family satisfying all
hypotheses of `theorem_M1`, `theorem_M1_log`, and strictly below the full-star bound. -/
theorem theorem_M1_nonvacuous_log_nonstar :
    let k : ℕ := 50
    let n : ℕ := 20000
    50 ≤ k ∧
    100 * (k : ℝ) * Real.log k ≤ (n : ℝ) ∧
    (n : ℝ) < 60 * (k : ℝ) * Real.sqrt k ∧
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized k ∧
      (ℱ : Set (Finset (Fin n))).Intersecting ∧
      1 ≤ ℱ.diversity ∧
      #(symmDiffSet ℱ) < ∑ l ∈ range k, (n - 1).choose (2 * l) := by
  have hlo : 100 * ((50 : ℕ) : ℝ) * Real.log (50 : ℕ) ≤ ((20000 : ℕ) : ℝ) := by
    have hlog := log_50_lt_four
    push_cast
    linarith
  have hhi : ((20000 : ℕ) : ℝ) < 60 * ((50 : ℕ) : ℝ) * Real.sqrt (50 : ℕ) := by
    have hsqrt : (7 : ℝ) < Real.sqrt (50 : ℝ) := by
      calc
        (7 : ℝ) = Real.sqrt (7 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (50 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    push_cast
    linarith
  obtain ⟨ℱ, hℱ, hInt, hdiv⟩ := exists_nonstar_intersecting_50 (n := 20000) (by omega)
  exact ⟨le_rfl, hlo, hhi, ℱ, hℱ, hInt, hdiv, theorem_M1_log le_rfl hlo hhi hℱ hInt hdiv⟩

/-- Intended-domain non-vacuity witness for the large range (`n ≥ 60 k^(3/2)`):
at `k = 50, n = 25000`, there exists a non-star intersecting `50`-uniform family satisfying all
hypotheses of `theorem_M1` and `theorem_M1_large`, and strictly below the full-star bound. -/
theorem theorem_M1_nonvacuous_large_nonstar :
    let k : ℕ := 50
    let n : ℕ := 25000
    50 ≤ k ∧
    60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ) ∧
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized k ∧
      (ℱ : Set (Finset (Fin n))).Intersecting ∧
      1 ≤ ℱ.diversity ∧
      #(symmDiffSet ℱ) < ∑ l ∈ range k, (n - 1).choose (2 * l) := by
  have hbig : 60 * ((50 : ℕ) : ℝ) * Real.sqrt (50 : ℕ) ≤ ((25000 : ℕ) : ℝ) := by
    have hsqrt : Real.sqrt (50 : ℝ) ≤ 8 := by
      calc
        Real.sqrt (50 : ℝ) ≤ Real.sqrt (8 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 8 := Real.sqrt_sq (by norm_num)
    push_cast
    linarith
  obtain ⟨ℱ, hℱ, hInt, hdiv⟩ := exists_nonstar_intersecting_50 (n := 25000) (by omega)
  exact ⟨le_rfl, hbig, ℱ, hℱ, hInt, hdiv,
    card_symmDiffSet_lt_of_diversity_pos_large le_rfl hbig hℱ hInt hdiv⟩

/-- Full-carrier boundary counterexample to the literal real-binomial section inequality:
on `Fin 24000` with `k = 50`, `m = n - 2k + 1`, and `ℱ = fullStar 50 0`, all hypotheses of the
large-range shade and cross-intersecting partition setup hold, yet there exists `A ⊆ F' \ {i}`
with `#A = 93` for which `|ℱ'(A, F')| ≤ Ring.choose (m - √k) (m - 2k + 1 + |A|)` fails. -/
theorem claim_cl2_full_counterexample :
    let k : ℕ := 50
    let n : ℕ := 24000
    let m : ℕ := n - 2 * k + 1
    let ℱ : Finset (Finset (Fin n)) := fullStar k ⟨0, by omega⟩
    50 ≤ k ∧
    60 * (k : ℝ) * Real.sqrt k ≤ (n : ℝ) ∧
    (ℱ : Set (Finset (Fin n))).Sized k ∧
    (ℱ : Set (Finset (Fin n))).Intersecting ∧
    ∑ l ∈ range k, (n - 1).choose (2 * l) ≤ #(symmDiffSet ℱ) ∧
    ∃ (F' : Finset (Fin n)) (i : Fin n) (ℰi : Finset (Finset (Fin n))) (A : Finset (Fin n)),
      F' ∈ shade (2 * k - 1) ℱ ∧
      i ∈ F' ∧
      (∀ S ∈ ℰi, Disjoint S F') ∧
      (ℰi : Set (Finset (Fin n))).Sized (2 * k - 2) ∧
      (∀ S ∈ ℰi, insert i S ∈ shade (2 * k - 1) ℱ) ∧
      ((m.choose (2 * k - 2) : ℝ) - Ring.choose ((m : ℝ) - Real.sqrt k) (2 * k - 2)) < (#ℰi : ℝ) ∧
      A ⊆ F' ∧
      i ∉ A ∧
      ¬ ((#(sectionFamily (shade (2 * k - 1) ℱ) A F') : ℝ) ≤
        Ring.choose ((m : ℝ) - Real.sqrt k) (m - 2 * k + 1 + #A)) := by
  intro k n m ℱ
  obtain ⟨hk, hn, _, hneg⟩ := claim_cl2_literal_counterexample
  have hℱ : (ℱ : Set (Finset (Fin n))).Sized k := fun F hF ↦ (mem_fullStar.mp hF).1
  have hInt : (ℱ : Set (Finset (Fin n))).Intersecting := fun F hF G hG hdisj ↦
    Finset.disjoint_left.mp hdisj (mem_fullStar.mp hF).2 (mem_fullStar.mp hG).2
  have hSD : ∑ l ∈ range k, (n - 1).choose (2 * l) ≤ #(symmDiffSet ℱ) := by
    have heq := card_symmDiffSet_fullStar (α := Fin n) (k := k) (by omega)
      (by rw [Fintype.card_fin]; omega) ⟨0, by omega⟩
    rw [Fintype.card_fin] at heq
    exact heq.ge
  obtain ⟨F', hF', hlarge⟩ := exists_shade_avoidFamily_large hk hn hℱ hInt hSD
  obtain ⟨ℰ, hsub, hshade, hpart, hdisj, hcross⟩ :=
    exists_partition_avoidFamily (by omega) hℱ hInt hF'
  obtain ⟨i, hiF', hi_gt⟩ := claim_cl1 hk hn hF' hsub hpart hdisj hcross hlarge
  have hF'card : #(F'.erase i) = 98 := by
    rw [card_erase_of_mem hiF', (mem_shade.mp hF').1]
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (s := F'.erase i) (n := 93) (by omega)
  have hAF' : A ⊆ F' := hAsub.trans (erase_subset i F')
  have hiA : i ∉ A := fun hi ↦ (mem_erase.mp (hAsub hi)).1 rfl
  refine ⟨hk, hn, hℱ, hInt, hSD, F', i, ℰ i, A, hF', hiF',
    fun S hS ↦ (mem_avoidFamily.mp (hsub i hiF' hS)).2,
    fun S hS ↦ (mem_levelSlice.mp (mem_avoidFamily.mp (hsub i hiF' (mem_coe.mp hS))).1).2,
    hshade i hiF', hi_gt, hAF', hiA, ?_⟩
  rw [hAcard]
  have hnn : (0 : ℝ) ≤ (#(sectionFamily (shade (2 * k - 1) ℱ) A F') : ℝ) := Nat.cast_nonneg _
  linarith

end

end Papers.arxiv_2606_20043
