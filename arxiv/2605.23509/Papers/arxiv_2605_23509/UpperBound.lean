module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2605_23509.Defs
public import Papers.arxiv_2605_23509.UpperBoundCut
public import Papers.arxiv_2605_23509.UpperBoundLocalPart
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Partition Oracle Theorems (`thm:main:huge-label`, `thm:main`)

This module assembles the complete `(ε, poly(d/ε), poly(d/ε) · log N)`-partition oracle for any
proper minor-closed bounded-degree graph family `P` in the `General-Label-Model` and deduces the
standard Goldreich–Ron `[n]`-labeled model corollary (`arXiv:2605.23509`, Sections 1 and 3–5):

- `ubQueryDepth`, `ubSeedMult`, `ubSeedLen`: explicit `poly_r(d/ε)` query depth and seed-length
  multiplier (with `ub_queryDepth_and_seedMult_poly`).
- `ubOracleAlg` and `ubOracle_isPartitionOracleOn`: full local `OnlyDiscovered` `QueryTree` oracle
  handling `d = 0` (isolated vertices), small graphs `n < ubMinN r ε` (`smallGraphBFSTree`), and
  large graphs `ubMinN r ε ≤ n` (`globpartTree` coupled with `globpart_cut_bound_two_thirds`).
- `theorem_main_huge_label`: Theorem `thm:main:huge-label` (`main.tex:883-885`).
- `theorem_main`: Theorem `thm:main` (`main.tex:523-525`).
- `nonvacuity_minor_closed_oracle`: concrete non-vacuity witness on bounded-degree Wagner-planar
  graphs (inhabited by `cycleGraph 4`).
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph

public section

/-! ### 1. Seed-Length Packing and Polynomial Growth Bounds -/

/-- Total raw random bit length used by the structured seed space `UbSeed r N ε`. -/
noncomputable def ubSeedBits (r N : ℕ) (ε : ℝ) : ℕ :=
  ubHBar r ε * (ubBwise r ε * ubFieldH r N ε + ubBwise r ε * ubFieldT r N ε +
    ubSamples r ε * ubSampleBits r N ε)

/-- `N`-independent polynomial-in-`1/ε` seed-length multiplier `C(r, ε)` such that
`ubSeedBits r N ε ≤ ubSeedMult r ε * Nat.clog 2 (max N 2)`. -/
noncomputable def ubSeedMult (r : ℕ) (ε : ℝ) : ℕ :=
  ubHBar r ε * (ubBwise r ε * (ubDeltaExp r ε + 1) + ubBwise r ε * (ubStepsExp r ε + 1) +
    ubSamples r ε * (ubSampleExtraBits r ε + 1))

/-- Packed seed length `ubSeedMult r ε * Nat.clog 2 (max N 2)` (`O_{r,ε}(log N)`). -/
noncomputable def ubSeedLen (r N : ℕ) (ε : ℝ) : ℕ :=
  ubSeedMult r ε * Nat.clog 2 (max N 2)

/-- Uniform query depth `T(r, d, ε)` (independent of `n` and `N`), dominating the query depth of
`globpartTree`, `smallGraphBFSTree`, and the component-size caps in all regimes. -/
noncomputable def ubQueryDepth (r d : ℕ) (ε : ℝ) : ℕ :=
  max (globpartTreeDepth d (2 ^ ubRhoExp r ε) (2 ^ ubFindIBRhoExp r ε) (ubSteps r ε)
      (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε))
    (max (smallBFSDepth d (ubMinN r ε))
      (max (2 * 2 ^ ubRhoExp r ε) (max (ubMinN r ε) 1)))

private theorem card_ubSeed_eq (r N : ℕ) (ε : ℝ) :
    Fintype.card (UbSeed r N ε) = 2 ^ ubSeedBits r N ε := by
  unfold ubSeedBits
  exact card_ubSeed_eq_pow r N ε

private theorem ubSeedBits_le_ubSeedLen (r N : ℕ) (ε : ℝ) :
    ubSeedBits r N ε ≤ ubSeedLen r N ε := by
  set L := Nat.clog 2 (max N 2)
  have hH : ubFieldH r N ε ≤ (ubDeltaExp r ε + 1) * L := ubFieldH_le_mul_clog r N ε
  have hT : ubFieldT r N ε ≤ (ubStepsExp r ε + 1) * L := ubFieldT_le_mul_clog r N ε
  have hS : ubSampleBits r N ε ≤ (ubSampleExtraBits r ε + 1) * L :=
    ubSampleBits_le_mul_clog r N ε
  unfold ubSeedBits ubSeedLen ubSeedMult
  calc
    ubHBar r ε * (ubBwise r ε * ubFieldH r N ε + ubBwise r ε * ubFieldT r N ε +
        ubSamples r ε * ubSampleBits r N ε)
        ≤ ubHBar r ε * (ubBwise r ε * ((ubDeltaExp r ε + 1) * L) +
            ubBwise r ε * ((ubStepsExp r ε + 1) * L) +
            ubSamples r ε * ((ubSampleExtraBits r ε + 1) * L)) := by
          apply Nat.mul_le_mul_left
          exact Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul_left _ hH) (Nat.mul_le_mul_left _ hT))
            (Nat.mul_le_mul_left _ hS)
    _ = ubHBar r ε * (ubBwise r ε * (ubDeltaExp r ε + 1) +
            ubBwise r ε * (ubStepsExp r ε + 1) +
            ubSamples r ε * (ubSampleExtraBits r ε + 1)) * L := by ring

/-- Explicit bijection between `Fin (ubSeedLen r N ε) → Bool` and `UbSeed r N ε` paired with
unused padding bits. -/
private noncomputable def ubSeedEquiv (r N : ℕ) (ε : ℝ) :
    (Fin (ubSeedLen r N ε) → Bool) ≃
      UbSeed r N ε × (Fin (ubSeedLen r N ε - ubSeedBits r N ε) → Bool) :=
  Fintype.equivOfCardEq <| by
    have hle := ubSeedBits_le_ubSeedLen r N ε
    rw [Fintype.card_prod, card_ubSeed_eq, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_of_le hle]

private theorem card_filter_ubSeedEquiv (r N : ℕ) (ε : ℝ) (P : UbSeed r N ε → Prop)
    [DecidablePred P] [DecidablePred (fun s => P (ubSeedEquiv r N ε s).1)] :
    #((univ : Finset (Fin (ubSeedLen r N ε) → Bool)).filter fun s =>
        P (ubSeedEquiv r N ε s).1) =
      #((univ : Finset (UbSeed r N ε)).filter P) *
        2 ^ (ubSeedLen r N ε - ubSeedBits r N ε) := by
  let e := ubSeedEquiv r N ε
  have hcard : #((univ : Finset (Fin (ubSeedLen r N ε) → Bool)).filter fun s =>
      P (e s).1) = #(((univ : Finset (UbSeed r N ε)).filter P) ×ˢ
        (univ : Finset (Fin (ubSeedLen r N ε - ubSeedBits r N ε) → Bool))) := by
    refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true] at hs ⊢
      exact hs
    · intro s₁ _ s₂ _ h; exact e.injective h
    · rintro ⟨u, v⟩ huv
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at huv
      exact ⟨e.symm (u, v), by simp [huv], e.apply_symm_apply (u, v)⟩
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Polynomial-in-`(max d 1 / ε)` upper bounds for both `ubQueryDepth r d ε` and `ubSeedMult r ε`,
with constants and exponent depending only on `r`. -/
theorem ub_queryDepth_and_seedMult_poly (r : ℕ) :
    ∃ (A E : ℕ), ∀ (d : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      (ubQueryDepth r d ε : ℝ) ≤ (A : ℝ) * (((max d 1 : ℕ) : ℝ) / ε) ^ E ∧
      (ubSeedMult r ε : ℝ) ≤ (A : ℝ) * (((max d 1 : ℕ) : ℝ) / ε) ^ E := by
  obtain ⟨A₀, E₀, hA₀1, hpar⟩ := ub_params_poly_bound r
  refine ⟨22 * A₀ ^ 10, 10 * E₀ + 1, fun d {ε} hε0 hε1 => ?_⟩
  obtain ⟨hℓ, hM, hM', hLk, hhBar, hmSamp, hb, hdExp, hsExp, hxBits, hMinN⟩ := hpar hε0 hε1
  set B : ℝ := (A₀ : ℝ) * (1 / ε) ^ E₀
  set D : ℝ := ((max d 1 : ℕ) : ℝ)
  have hge1_eps : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1
  have hB1 : (1 : ℝ) ≤ B := by
    have hA1R : (1 : ℝ) ≤ (A₀ : ℝ) := by exact_mod_cast hA₀1
    have hp1 : (1 : ℝ) ≤ (1 / ε) ^ E₀ := one_le_pow₀ hge1_eps
    nlinarith only [hA1R, hp1]
  have hD1 : (1 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast (le_max_right d 1)
  have hd_le_D : (d : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast (le_max_left d 1)
  have hB_pow : ∀ {i j : ℕ}, i ≤ j → B ^ i ≤ B ^ j := fun hij => pow_le_pow_right₀ hB1 hij
  have hB2 : B ≤ B ^ 2 := by simpa using hB_pow (by omega : 1 ≤ 2)
  have hB3_5 : B ^ 3 ≤ B ^ 5 := hB_pow (by omega)
  have hB2_6 : B ^ 2 ≤ B ^ 6 := hB_pow (by omega)
  -- Bound each depth component by `22 * B ^ 10 * D`
  set M := 2 ^ ubRhoExp r ε
  set M' := 2 ^ ubFindIBRhoExp r ε
  set ℓ := ubSteps r ε
  set Lk := ubRhoExp r ε
  set hBar := ubHBar r ε
  set mSamp := ubSamples r ε
  have hclust : (clusterDepth d M ℓ : ℝ) ≤ 2 * B ^ 2 * D := by
    rw [clusterDepth_cast]
    have h1 : (ℓ : ℝ) * ((M : ℝ) * (d : ℝ)) ≤ B * (B * D) :=
      mul_le_mul hℓ (mul_le_mul hM hd_le_D (Nat.cast_nonneg _) (by positivity))
        (by positivity) (by positivity)
    have h2 : (M : ℝ) * (d : ℝ) ≤ B * D :=
      mul_le_mul hM hd_le_D (Nat.cast_nonneg _) (by positivity)
    have h3 : B * D ≤ B ^ 2 * D := mul_le_mul_of_nonneg_right hB2 (by positivity)
    nlinarith only [h1, h2, h3]
  have hfindIB : (findIBDepth d M' ℓ : ℝ) ≤ 2 * B ^ 3 * D := by
    rw [findIBDepth_cast]
    have hℓ1 : (ℓ : ℝ) + 1 ≤ 2 * B := by linarith only [hℓ, hB1]
    have h1 : (ℓ : ℝ) * ((M' : ℝ) * (d : ℝ)) ≤ B * (B * D) :=
      mul_le_mul hℓ (mul_le_mul hM' hd_le_D (Nat.cast_nonneg _) (by positivity))
        (by positivity) (by positivity)
    have h2 := mul_le_mul hℓ1 h1 (by positivity) (by positivity)
    linarith only [h2]
  have hfree : (freeBeforeKeyDepth d M M' ℓ hBar : ℝ) ≤ 6 * B ^ 5 * D := by
    rw [freeBeforeKeyDepth_cast]
    have h1 : ((ℓ : ℝ) + 1) * (M' : ℝ) ≤ 2 * B ^ 2 := by
      have hℓ1 : (ℓ : ℝ) + 1 ≤ 2 * B := by linarith only [hℓ, hB1]
      have hm := mul_le_mul hℓ1 hM' (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have h2 : (hBar : ℝ) * (clusterDepth d M ℓ : ℝ) ≤ 2 * B ^ 3 * D := by
      have hm := mul_le_mul hhBar hclust (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have h3 : ((ℓ : ℝ) + 1) * (M' : ℝ) * ((hBar : ℝ) * (clusterDepth d M ℓ : ℝ)) ≤
        4 * B ^ 5 * D := by
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith only [hm]
    have h4 : B ^ 3 * D ≤ B ^ 5 * D := mul_le_mul_of_nonneg_right hB3_5 (by positivity)
    linarith only [hfindIB, h3, h4]
  have hviab : (viableCheckDepth d M M' ℓ hBar : ℝ) ≤ 8 * B ^ 7 * D := by
    rw [viableCheckDepth_cast]
    have h1 : (M : ℝ) * (freeBeforeKeyDepth d M M' ℓ hBar : ℝ) ≤ 6 * B ^ 6 * D := by
      have hm := mul_le_mul hM hfree (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have h2 : (clusterDepth d M ℓ : ℝ) + (M : ℝ) * (freeBeforeKeyDepth d M M' ℓ hBar : ℝ) ≤
        8 * B ^ 6 * D := by
      have hle : B ^ 2 * D ≤ B ^ 6 * D := mul_le_mul_of_nonneg_right hB2_6 (by positivity)
      linarith only [hclust, h1, hle]
    have hm := mul_le_mul hℓ h2 (by positivity) (by positivity)
    linarith only [hm]
  have hfindr : (findrPhaseDepth d M M' ℓ Lk hBar mSamp : ℝ) ≤ 9 * B ^ 9 * D := by
    rw [findrPhaseDepth_cast]
    have h1 : 1 + (viableCheckDepth d M M' ℓ hBar : ℝ) ≤ 9 * B ^ 7 * D := by
      have h1le : (1 : ℝ) ≤ B ^ 7 * D := by
        have hbp : (1 : ℝ) ≤ B ^ 7 := one_le_pow₀ hB1
        nlinarith only [hbp, hD1]
      linarith only [hviab, h1le]
    have h2 : (mSamp : ℝ) * (1 + (viableCheckDepth d M M' ℓ hBar : ℝ)) ≤ 9 * B ^ 8 * D := by
      have hm := mul_le_mul hmSamp h1 (by positivity) (by positivity)
      linarith only [hm]
    have hm := mul_le_mul hLk h2 (by positivity) (by positivity)
    linarith only [hm]
  have hglob : (globpartTreeDepth d M M' ℓ Lk hBar mSamp : ℝ) ≤ 22 * B ^ 10 * D := by
    rw [globpartTreeDepth_cast]
    have h1 : (hBar : ℝ) * (findrPhaseDepth d M M' ℓ Lk hBar mSamp : ℝ) ≤ 9 * B ^ 10 * D := by
      have hm := mul_le_mul hhBar hfindr (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have h2 : ((ℓ : ℝ) + 1) * (M' : ℝ) * ((hBar : ℝ) * (clusterDepth d M ℓ : ℝ)) ≤
        4 * B ^ 5 * D := by
      have hℓ1 : (ℓ : ℝ) + 1 ≤ 2 * B := by linarith only [hℓ, hB1]
      have ha := mul_le_mul hℓ1 hM' (Nat.cast_nonneg _) (by positivity)
      have hb' := mul_le_mul hhBar hclust (Nat.cast_nonneg _) (by positivity)
      have hc := mul_le_mul ha hb' (by positivity) (by positivity)
      linarith only [hc]
    have h3 : (M : ℝ) * (freeBeforeKeyDepth d M M' ℓ hBar : ℝ) ≤ 6 * B ^ 6 * D := by
      have hm := mul_le_mul hM hfree (Nat.cast_nonneg _) (by positivity)
      linarith only [hm]
    have h4 : (M : ℝ) * (d : ℝ) ≤ B * D :=
      mul_le_mul hM hd_le_D (Nat.cast_nonneg _) (by positivity)
    have hle1 : B * D ≤ B ^ 10 * D :=
      mul_le_mul_of_nonneg_right (by simpa using hB_pow (by omega : 1 ≤ 10)) (by positivity)
    have hle3 : B ^ 3 * D ≤ B ^ 10 * D :=
      mul_le_mul_of_nonneg_right (hB_pow (by omega : 3 ≤ 10)) (by positivity)
    have hle5 : B ^ 5 * D ≤ B ^ 10 * D :=
      mul_le_mul_of_nonneg_right (hB_pow (by omega : 5 ≤ 10)) (by positivity)
    have hle6 : B ^ 6 * D ≤ B ^ 10 * D :=
      mul_le_mul_of_nonneg_right (hB_pow (by omega : 6 ≤ 10)) (by positivity)
    linarith only [h1, hfindIB, h2, h3, h4, hle1, hle3, hle5, hle6]
  have hsmall : (smallBFSDepth d (ubMinN r ε) : ℝ) ≤ 22 * B ^ 10 * D := by
    rw [smallBFSDepth_cast]
    have h1 : (ubMinN r ε : ℝ) * ((ubMinN r ε : ℝ) * (d : ℝ)) ≤ B * (B * D) :=
      mul_le_mul hMinN (mul_le_mul hMinN hd_le_D (Nat.cast_nonneg _) (by positivity))
        (by positivity) (by positivity)
    have h2 : B ^ 2 * D ≤ B ^ 10 * D :=
      mul_le_mul_of_nonneg_right (hB_pow (by omega : 2 ≤ 10)) (by positivity)
    nlinarith only [h1, h2, hD1, hB1]
  have htop : 22 * B ^ 10 * D ≤
      ((22 * A₀ ^ 10 : ℕ) : ℝ) * (D / ε) ^ (10 * E₀ + 1) := by
    have hB10_eq : B ^ 10 = (A₀ : ℝ) ^ 10 * (1 / ε) ^ (10 * E₀) := by
      dsimp only [B]; rw [mul_pow, ← pow_mul, mul_comm E₀ 10]
    have hDe : D * (1 / ε) ^ (10 * E₀) ≤ (D / ε) ^ (10 * E₀ + 1) := by
      have heq : (D / ε) ^ (10 * E₀ + 1) = D ^ (10 * E₀ + 1) * (1 / ε) ^ (10 * E₀ + 1) := by
        rw [div_eq_mul_one_div, mul_pow]
      rw [heq]
      have hDpow : D ≤ D ^ (10 * E₀ + 1) := by
        simpa using pow_le_pow_right₀ hD1 (by omega : 1 ≤ 10 * E₀ + 1)
      have hepow : (1 / ε) ^ (10 * E₀) ≤ (1 / ε) ^ (10 * E₀ + 1) :=
        pow_le_pow_right₀ hge1_eps (Nat.le_succ _)
      exact mul_le_mul hDpow hepow (by positivity) (by positivity)
    push_cast
    rw [hB10_eq]
    have hmul := mul_le_mul_of_nonneg_left hDe (by positivity : (0 : ℝ) ≤ 22 * (A₀ : ℝ) ^ 10)
    linarith only [hmul]
  have hQ_le : (ubQueryDepth r d ε : ℝ) ≤ 22 * B ^ 10 * D := by
    unfold ubQueryDepth
    have h1le : (1 : ℝ) ≤ B ^ 10 * D := by
      have hp := one_le_pow₀ hB1 (n := 10); nlinarith only [hp, hD1]
    have hBle : B ≤ B ^ 10 * D := by
      have hp : B ≤ B ^ 10 := by simpa using hB_pow (by omega : 1 ≤ 10)
      exact hp.trans (le_mul_of_one_le_right (by positivity) hD1)
    simp only [Nat.cast_max]
    refine max_le hglob (max_le hsmall (max_le ?_ (max_le ?_ ?_)))
    · have hM2 : ((2 * 2 ^ ubRhoExp r ε : ℕ) : ℝ) = 2 * (M : ℝ) := by
        dsimp only [M]; push_cast; ring
      rw [hM2]; linarith only [hM, hBle, h1le]
    · linarith only [hMinN, hBle, h1le]
    · push_cast; linarith only [h1le]
  have hS_le : (ubSeedMult r ε : ℝ) ≤ 22 * B ^ 10 * D := by
    unfold ubSeedMult; push_cast
    have h1 : (ubBwise r ε : ℝ) * ((ubDeltaExp r ε : ℝ) + 1) ≤ 2 * B ^ 2 := by
      have hm := mul_le_mul hb (by linarith only [hdExp, hB1] : (ubDeltaExp r ε : ℝ) + 1 ≤ 2 * B)
        (by positivity) (by positivity)
      linarith only [hm]
    have h2 : (ubBwise r ε : ℝ) * ((ubStepsExp r ε : ℝ) + 1) ≤ 2 * B ^ 2 := by
      have hm := mul_le_mul hb (by linarith only [hsExp, hB1] : (ubStepsExp r ε : ℝ) + 1 ≤ 2 * B)
        (by positivity) (by positivity)
      linarith only [hm]
    have h3 : (ubSamples r ε : ℝ) * ((ubSampleExtraBits r ε : ℝ) + 1) ≤ 2 * B ^ 2 := by
      have hm := mul_le_mul hmSamp
        (by linarith only [hxBits, hB1] : (ubSampleExtraBits r ε : ℝ) + 1 ≤ 2 * B)
        (by positivity) (by positivity)
      linarith only [hm]
    have hsum : (ubBwise r ε : ℝ) * ((ubDeltaExp r ε : ℝ) + 1) +
        (ubBwise r ε : ℝ) * ((ubStepsExp r ε : ℝ) + 1) +
        (ubSamples r ε : ℝ) * ((ubSampleExtraBits r ε : ℝ) + 1) ≤ 6 * B ^ 2 := by
      linarith only [h1, h2, h3]
    have hprod := mul_le_mul hhBar hsum (by positivity) (by positivity)
    have h3to10 : B ^ 3 ≤ B ^ 10 * D :=
      (hB_pow (by omega : 3 ≤ 10)).trans (le_mul_of_one_le_right (by positivity) hD1)
    have hB10D_nonneg : (0 : ℝ) ≤ B ^ 10 * D := by positivity
    linarith only [hprod, h3to10, hB10D_nonneg]
  exact ⟨hQ_le.trans htop, hS_le.trans htop⟩

/-! ### 2. Full Local Partition Oracle Assembly -/

private theorem globpartTreeDepth_le_ubQueryDepth (r d : ℕ) (ε : ℝ) :
    globpartTreeDepth d (2 ^ ubRhoExp r ε) (2 ^ ubFindIBRhoExp r ε) (ubSteps r ε)
      (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε) ≤ ubQueryDepth r d ε :=
  le_max_left _ _

/-- The complete `(ε, ubQueryDepth r d ε, ubSeedLen r N ε)` local partition oracle algorithm in the
`General-Label-Model` for `K_r`-minor-free graphs of maximum degree `d`. -/
noncomputable def ubOracleAlg (r : ℕ) (ε : ℝ) {n d N : ℕ} (_hnN : n ≤ N) :
    (Fin (ubSeedLen r N ε) → Bool) → Fin N →
      QueryTree n d N (Finset (Fin N)) (ubQueryDepth r d ε) :=
  fun s x =>
    if hd : d = 0 then
      .ret {x}
    else if hn : n < ubMinN r ε then
      (smallGraphBFSTree (ubMinN r ε) x (ubMinN r ε)).weaken
        (le_trans (le_max_left _ _) (le_max_right _ _))
    else
      (globpartTree (ubRho r ε) (ubFindIBRho r ε) (ubPhi r ε)
        (2 ^ ubRhoExp r ε) (2 ^ ubFindIBRhoExp r ε) (ubSteps r ε) (ubRhoExp r ε)
        (ubHBar r ε) (ubSamples r ε) (ubCt r ε) (ubCf r ε) (ubCv r ε)
        (ubDecodeH r N ε (ubSeedEquiv r N ε s).1.1)
        (ubDecodeT r N ε (ubSeedEquiv r N ε s).1.2.1)
        (ubDecodeS2 r N ε (by have := ubMinN_ge_two r ε; omega) (ubSeedEquiv r N ε s).1.2.2)
        x).weaken (globpartTreeDepth_le_ubQueryDepth r d ε)

private theorem crossingEdgeCount_eq_zero_of_adj_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (P : Fin n → Finset (Fin n))
    (h : ∀ u v, G.Adj u v → P u = P v) :
    crossingEdgeCount G P = 0 := by
  classical
  have h2 := two_mul_crossingEdgeCount G P
  have hempty : ((univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2 ∧ P p.1 ≠ P p.2) =
      ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ hp
    have ⟨hadj, hne⟩ := (mem_filter.mp hp).2
    exact hne (h u v hadj)
  rw [hempty, Finset.card_empty] at h2
  omega

/-- Correctness of `ubOracleAlg` on every `K_r`-minor-free `GeneralLabelInstance n d N` with
`n ≤ N` and `0 < ε ≤ 1`. -/
theorem ubOracle_isPartitionOracleOn {n d N r : ℕ} (hnN : n ≤ N)
    (inst : GeneralLabelInstance n d N)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) inst.graph)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsPartitionOracleOn ε inst (ubOracleAlg r ε hnN) := by
  classical
  have hdeg : ∀ v : Fin n, inst.graph.degree v ≤ d := fun v => inst.degree_le v
  by_cases hd : d = 0
  · -- Regime 1: `d = 0` (edgeless graph; every singleton `{v}` is an exact connected component)
    have hpb : ∀ (s : Fin (ubSeedLen r N ε) → Bool) (v : Fin n),
        pullBackLabels inst ((ubOracleAlg r ε hnN s (inst.label v)).eval inst) = {v} := by
      intro s v
      ext u
      simp [ubOracleAlg, hd, QueryTree.eval_ret, inst.label.injective.eq_iff]
    refine
      { onlyDiscovered := fun s x => by simp [ubOracleAlg, hd, QueryTree.onlyDiscovered_ret]
        subset_labels := fun s v => by
          simp only [ubOracleAlg, hd, ↓reduceDIte, QueryTree.eval_ret, singleton_subset_iff,
            mem_image, mem_univ, true_and]
          exact ⟨v, rfl⟩
        mem_self := fun s v => by rw [hpb s v]; exact mem_singleton_self v
        consistent := fun s v u hu => by
          rw [hpb s v, mem_singleton] at hu; subst hu; rfl
        connected := fun s v => by
          rw [hpb s v]
          have : Nonempty (({v} : Finset (Fin n)) : Set (Fin n)) := ⟨⟨v, mem_singleton_self v⟩⟩
          refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
          have ha' : a = v := mem_singleton.mp ha
          have hb' : b = v := mem_singleton.mp hb
          subst ha' hb'; exact .refl _
        card_le := fun s v => by
          rw [hpb s v, Finset.card_singleton]
          exact le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        cut_bound := ?_ }
    intro good
    have hzero : ∀ s, crossingEdgeCount inst.graph
        (fun v => pullBackLabels inst ((ubOracleAlg r ε hnN s (inst.label v)).eval inst)) = 0 := by
      intro s
      apply crossingEdgeCount_eq_zero_of_adj_eq
      intro u v hadj
      have hdeg0 : inst.graph.degree u = 0 := Nat.eq_zero_of_le_zero (hd ▸ hdeg u)
      have hv_in : v ∈ inst.graph.neighborFinset u :=
        (SimpleGraph.mem_neighborFinset inst.graph u v).mpr hadj
      have hpos : 0 < inst.graph.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, hv_in⟩
      omega
    have hgood : good = univ := by
      ext s
      simp only [good, mem_filter, mem_univ, true_and, iff_true, hzero s, Nat.cast_zero]
      positivity
    rw [hgood, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ ubSeedLen r N ε := by positivity
    linarith only [hpow]
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    by_cases hn : n < ubMinN r ε
    · -- Regime 2: `1 ≤ d` and `n < ubMinN r ε` (`smallGraphBFSTree` returns exact components)
      have heval_iff : ∀ (s : Fin (ubSeedLen r N ε) → Bool) (v : Fin n) (y : Fin N),
          y ∈ (ubOracleAlg r ε hnN s (inst.label v)).eval inst ↔
            ∃ w : Fin n, inst.graph.Reachable w v ∧ inst.label w = y := by
        intro s v y
        simp only [ubOracleAlg, hd, hn, ↓reduceDIte, QueryTree.eval_weaken]
        exact smallGraphBFSTree_mem_eval_iff inst (ubMinN r ε) (le_of_lt hn) v y
      have hpb : ∀ (s : Fin (ubSeedLen r N ε) → Bool) (v : Fin n),
          pullBackLabels inst ((ubOracleAlg r ε hnN s (inst.label v)).eval inst) =
            univ.filter fun w => inst.graph.Reachable w v := by
        intro s v
        ext u
        rw [mem_pullBackLabels, heval_iff s v (inst.label u), mem_filter]
        simp only [mem_univ, true_and, inst.label.injective.eq_iff, exists_eq_right]
      refine
        { onlyDiscovered := fun s x => by
            simp only [ubOracleAlg, hd, hn, ↓reduceDIte]
            exact QueryTree.onlyDiscovered_weaken _
              (smallGraphBFSTree_onlyDiscovered (ubMinN r ε) x (ubMinN r ε))
          subset_labels := fun s v y hy => by
            rcases (heval_iff s v y).mp hy with ⟨w, _, rfl⟩
            exact mem_image.mpr ⟨w, mem_univ w, rfl⟩
          mem_self := fun s v => by
            rw [hpb s v, mem_filter]
            exact ⟨mem_univ v, SimpleGraph.Reachable.refl v⟩
          consistent := fun s v u hu => by
            rw [hpb s v, mem_filter] at hu
            rw [hpb s u, hpb s v]
            ext w
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun hwu => hwu.trans hu.2, fun hwv => hwv.trans hu.2.symm⟩
          connected := fun s v => by
            rw [hpb s v]
            set C : Finset (Fin n) := univ.filter fun w => inst.graph.Reachable w v
            have hvC : v ∈ C := mem_filter.mpr ⟨mem_univ v, .refl v⟩
            have : Nonempty (C : Set (Fin n)) := ⟨⟨v, hvC⟩⟩
            have hto_v : ∀ x : (C : Set (Fin n)),
                (inst.graph.induce (C : Set (Fin n))).Reachable x ⟨v, hvC⟩ := by
              rintro ⟨w, hw⟩
              obtain ⟨q⟩ := (mem_filter.mp hw).2
              have hlift : ∀ {a b : Fin n} (p : inst.graph.Walk a b)
                  (hp : ∀ z ∈ p.support, z ∈ C),
                  (inst.graph.induce (C : Set (Fin n))).Walk
                    ⟨a, hp a p.start_mem_support⟩
                    ⟨b, hp b p.end_mem_support⟩ := by
                intro a b p
                induction p with
                | nil => intro _; exact .nil
                | @cons a c b hadj p' ih =>
                    intro hp
                    have hadj' : (inst.graph.induce (C : Set (Fin n))).Adj
                        ⟨a, hp a (List.mem_cons_self ..)⟩
                        ⟨c, hp c (List.mem_cons_of_mem _ p'.start_mem_support)⟩ := hadj
                    exact .cons hadj' (ih fun z hz => hp z (List.mem_cons_of_mem _ hz))
              exact ⟨hlift q fun z hz =>
                mem_filter.mpr ⟨mem_univ z, ⟨q.dropUntil z hz⟩⟩⟩
            exact ⟨fun a b => (hto_v a).trans (hto_v b).symm⟩
          card_le := fun s v => by
            have hle_n : #(pullBackLabels inst ((ubOracleAlg r ε hnN s (inst.label v)).eval inst)) ≤
                n := by
              have := Finset.card_le_univ
                (pullBackLabels inst ((ubOracleAlg r ε hnN s (inst.label v)).eval inst))
              rwa [Fintype.card_fin] at this
            exact hle_n.trans ((le_of_lt hn).trans
              (le_trans (le_max_left _ _)
                (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
          cut_bound := ?_ }
      intro good
      have hzero : ∀ s, crossingEdgeCount inst.graph
          (fun v => pullBackLabels inst ((ubOracleAlg r ε hnN s (inst.label v)).eval inst)) =
            0 := by
        intro s
        apply crossingEdgeCount_eq_zero_of_adj_eq
        intro u v hadj
        rw [hpb s u, hpb s v]
        ext w
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun hwu => hwu.trans hadj.reachable, fun hwv => hwv.trans hadj.symm.reachable⟩
      have hgood : good = univ := by
        ext s
        simp only [good, mem_filter, mem_univ, true_and, iff_true, hzero s, Nat.cast_zero]
        positivity
      rw [hgood, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast
      have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ ubSeedLen r N ε := by positivity
      linarith only [hpow]
    · -- Regime 3: `1 ≤ d` and `ubMinN r ε ≤ n` (`globpartTree` matches `globpartPart`)
      have hn_ge : ubMinN r ε ≤ n := Nat.le_of_not_lt hn
      have hn1 : 1 ≤ n := by have := ubMinN_ge_two r ε; omega
      have hM : 1 ≤ 2 ^ ubRhoExp r ε := Nat.one_le_pow _ 2 (by omega)
      have hM' : 1 ≤ 2 ^ ubFindIBRhoExp r ε := Nat.one_le_pow _ 2 (by omega)
      have hM_rho : (1 : ℝ) / ubRho r ε ≤ ((2 ^ ubRhoExp r ε : ℕ) : ℝ) := by
        rw [ubRho_eq, one_div_one_div]; push_cast; exact le_rfl
      have hM'_rho : (1 : ℝ) / ubFindIBRho r ε ≤ ((2 ^ ubFindIBRhoExp r ε : ℕ) : ℝ) := by
        rw [ubFindIBRho_eq, one_div_one_div]; push_cast; exact le_rfl
      have heval : ∀ (s : Fin (ubSeedLen r N ε) → Bool) (v : Fin n),
          (ubOracleAlg r ε hnN s (inst.label v)).eval inst =
            (globpartPart inst.graph d (ubRho r ε) (ubPhi r ε) inst.label
              (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε)
              (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε (ubSeedEquiv r N ε s).1.1)
              (ubDecodeT r N ε (ubSeedEquiv r N ε s).1.2.1)
              (ubDecodeS2 r N ε hn1 (ubSeedEquiv r N ε s).1.2.2) v).image inst.label := by
        intro s v
        simp only [ubOracleAlg, hd, hn, ↓reduceDIte]
        rw [QueryTree.eval_weaken]
        exact globpartTree_eval inst hd1 (ubRho_pos r ε) (ubRho_lt_half r ε)
          (ubFindIBRho_pos r ε) (le_of_lt (ubPhi_pos r ε))
          (2 ^ ubRhoExp r ε) (2 ^ ubFindIBRhoExp r ε) hM hM_rho hM' hM'_rho
          (ubSteps_pos r ε) (ubFindIBRho_le_bound r ε)
          (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubRhoExp r ε) (ubHBar r ε) (ubSamples r ε)
          (ubDecodeH r N ε (ubSeedEquiv r N ε s).1.1)
          (ubDecodeT r N ε (ubSeedEquiv r N ε s).1.2.1)
          (ubDecodeS2 r N ε hn1 (ubSeedEquiv r N ε s).1.2.2) v
      have hpb : ∀ (s : Fin (ubSeedLen r N ε) → Bool) (v : Fin n),
          pullBackLabels inst ((ubOracleAlg r ε hnN s (inst.label v)).eval inst) =
            globpartPart inst.graph d (ubRho r ε) (ubPhi r ε) inst.label
              (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε)
              (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε (ubSeedEquiv r N ε s).1.1)
              (ubDecodeT r N ε (ubSeedEquiv r N ε s).1.2.1)
              (ubDecodeS2 r N ε hn1 (ubSeedEquiv r N ε s).1.2.2) v := by
        intro s v
        ext u
        rw [mem_pullBackLabels, heval s v, mem_image]
        simp [inst.label.injective.eq_iff]
      refine
        { onlyDiscovered := fun s x => by
            simp only [ubOracleAlg, hd, hn, ↓reduceDIte]
            exact QueryTree.onlyDiscovered_weaken _ (globpartTree_onlyDiscovered ..)
          subset_labels := fun s v => by
            rw [heval s v]
            exact Finset.image_subset_image (subset_univ _)
          mem_self := fun s v => by
            rw [hpb s v]
            exact globpartPart_mem_self ..
          consistent := fun s v u hu => by
            rw [hpb s v] at hu
            rw [hpb s u, hpb s v]
            exact globpartPart_consistent inst.graph d _ _ inst.label _ _ _ _ _ _ _ _ _ _ v u hu
          connected := fun s v => by
            rw [hpb s v]
            exact globpartPart_connected ..
          card_le := fun s v => by
            rw [hpb s v]
            exact (globpartPart_card_le inst.graph hd1 (le_of_lt (ubRho_pos r ε))
              (le_of_lt (ubPhi_pos r ε)) inst.label _ _ _ _ _ _ _ _ _ _ v).trans
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
          cut_bound := ?_ }
      intro good
      have htwo := globpart_cut_bound_two_thirds hd1 hnN inst.graph hdeg hfree inst.label
        hε0 hε1 hn_ge
      dsimp only at htwo
      let Pseed : UbSeed r N ε → Prop := fun seed =>
        (crossingEdgeCount inst.graph
          (globpartPart inst.graph d (ubRho r ε) (ubPhi r ε) inst.label
            (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε)
            (ubHBar r ε) (ubSamples r ε)
            (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
            (ubDecodeS2 r N ε hn1 seed.2.2)) : ℝ) ≤ ε * (d : ℝ) * (n : ℝ)
      have hgood_eq : good = univ.filter fun s => Pseed (ubSeedEquiv r N ε s).1 := by
        ext s
        simp only [good, Pseed, mem_filter, mem_univ, true_and]
        have hfun :
            (fun v => pullBackLabels inst ((ubOracleAlg r ε hnN s (inst.label v)).eval inst)) =
            globpartPart inst.graph d (ubRho r ε) (ubPhi r ε) inst.label
              (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε)
              (ubHBar r ε) (ubSamples r ε)
              (ubDecodeH r N ε (ubSeedEquiv r N ε s).1.1)
              (ubDecodeT r N ε (ubSeedEquiv r N ε s).1.2.1)
              (ubDecodeS2 r N ε hn1 (ubSeedEquiv r N ε s).1.2.2) :=
          funext fun v => hpb s v
        rw [hfun]
      rw [hgood_eq, card_filter_ubSeedEquiv]
      have hcard_Pseed : #((univ : Finset (UbSeed r N ε)).filter Pseed) =
          #((univ : Finset (UbSeed r N ε)).filter fun seed =>
            (crossingEdgeCount inst.graph
              (globpartPart inst.graph d (ubRho r ε) (ubPhi r ε) inst.label
                (ubCt r ε) (ubCf r ε) (ubCv r ε) (ubSteps r ε) (ubRhoExp r ε)
                (ubHBar r ε) (ubSamples r ε)
                (ubDecodeH r N ε seed.1) (ubDecodeT r N ε seed.2.1)
                (ubDecodeS2 r N ε (by have := ubMinN_ge_two r ε; omega) seed.2.2)) : ℝ) ≤
              ε * (d : ℝ) * (n : ℝ)) := by
        congr 1
      rw [hcard_Pseed]
      push_cast
      have hmul := mul_le_mul_of_nonneg_right htwo
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (ubSeedLen r N ε - ubSeedBits r N ε))
      have hcard_eq : (Fintype.card (UbSeed r N ε) : ℝ) *
          (2 : ℝ) ^ (ubSeedLen r N ε - ubSeedBits r N ε) =
          (2 : ℝ) ^ ubSeedLen r N ε := by
        rw [card_ubSeed_eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          Nat.add_sub_of_le (ubSeedBits_le_ubSeedLen r N ε)]
      linarith only [hmul, hcard_eq]

/-! ### 3. Main Theorems (`thm:main:huge-label`, `thm:main`) and Non-Vacuity Witness -/

/-- **Theorem `thm:main:huge-label` (`main.tex:883-885`)**:
for every `d`-bounded-degree proper minor-closed graph family `P`, there exist query-complexity
function `T(d, ε) = poly(d / ε)` and seed-length multiplier `C(d, ε) = poly(d / ε)` (with degree
and constant depending only on the excluded minor of `P`) such that for every `0 < ε ≤ 1`,
`P` admits an `(ε, T(d, ε), C(d, ε) · ⌈log₂(max N 2)⌉)`-partition oracle in the
`General-Label-Model`. -/
theorem theorem_main_huge_label (d : ℕ)
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (hP : IsProperMinorClosedFamily d P) :
    ∃ (T C : ℕ → ℝ → ℕ) (A E : ℕ),
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        (T d ε : ℝ) ≤ (A : ℝ) * (((max d 1 : ℕ) : ℝ) / ε) ^ E ∧
        (C d ε : ℝ) ≤ (A : ℝ) * (((max d 1 : ℕ) : ℝ) / ε) ^ E ∧
        IsGeneralLabelPartitionOracle d P ε T
          (fun _ N d' ε' => C d' ε' * Nat.clog 2 (max N 2)) := by
  obtain ⟨r, hr⟩ := hP.excludes_clique_minor
  obtain ⟨A, E, hpoly⟩ := ub_queryDepth_and_seedMult_poly r
  refine ⟨fun d' ε' => ubQueryDepth r d' ε', fun _ ε' => ubSeedMult r ε', A, E,
    fun {ε} hε0 hε1 => ?_⟩
  obtain ⟨hT, hC⟩ := hpoly d hε0 hε1
  refine ⟨hT, hC, fun n N hnN => ⟨ubOracleAlg r ε hnN, fun inst hinst => ?_⟩⟩
  exact ubOracle_isPartitionOracleOn hnN inst (hr inst.graph hinst) hε0 hε1

/-- **Theorem `thm:main` (`main.tex:523-525`)**:
for every `d`-bounded-degree proper minor-closed graph family `P`, there exist query-complexity
function `T(d, ε) = poly(d / ε)` and seed-length multiplier `C(d, ε) = poly(d / ε)` such that for
every `0 < ε ≤ 1`, `P` admits an `(ε, T(d, ε), C(d, ε) · ⌈log₂(max n 2)⌉)`-partition oracle in the
standard `[n]`-labeled Goldreich–Ron model. -/
theorem theorem_main (d : ℕ)
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (hP : IsProperMinorClosedFamily d P) :
    ∃ (T C : ℕ → ℝ → ℕ) (A E : ℕ),
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        (T d ε : ℝ) ≤ (A : ℝ) * (((max d 1 : ℕ) : ℝ) / ε) ^ E ∧
        (C d ε : ℝ) ≤ (A : ℝ) * (((max d 1 : ℕ) : ℝ) / ε) ^ E ∧
        IsStandardPartitionOracle d P ε T
          (fun n d' ε' => C d' ε' * Nat.clog 2 (max n 2)) := by
  obtain ⟨T, C, A, E, hmain⟩ := theorem_main_huge_label d P hP
  refine ⟨T, C, A, E, fun {ε} hε0 hε1 => ?_⟩
  obtain ⟨hT, hC, hor⟩ := hmain hε0 hε1
  exact ⟨hT, hC, isStandardPartitionOracle_of_generalLabel hor⟩

/-- Concrete non-vacuity witness for `IsProperMinorClosedFamily`, `theorem_main_huge_label`, and
`theorem_main`: the family of Wagner-planar graphs of maximum degree at most `3` is proper
minor-closed (excluding `K_5`), contains the genuine `4`-cycle `cycleGraph 4` (4 vertices, 4
edges), and admits both general-label and standard-model `(1/2, poly, poly · log)`-partition
oracles. -/
theorem nonvacuity_minor_closed_oracle :
    let P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop := fun G =>
      (∀ [DecidableRel G.Adj] (v : Fin _), G.degree v ≤ 3) ∧ G.IsWagnerPlanar
    IsProperMinorClosedFamily 3 P ∧
    P (cycleGraph 4) ∧
    (∃ (T C : ℕ → ℝ → ℕ) (A E : ℕ),
      (T 3 (1 / 2) : ℝ) ≤ (A : ℝ) * ((3 : ℝ) / (1 / 2)) ^ E ∧
      (C 3 (1 / 2) : ℝ) ≤ (A : ℝ) * ((3 : ℝ) / (1 / 2)) ^ E ∧
      IsGeneralLabelPartitionOracle 3 P (1 / 2) T
        (fun _ N d' ε' => C d' ε' * Nat.clog 2 (max N 2)) ∧
      IsStandardPartitionOracle 3 P (1 / 2) T
        (fun n d' ε' => C d' ε' * Nat.clog 2 (max n 2))) := by
  intro P
  have hP : IsProperMinorClosedFamily 3 P :=
    { degree_le := fun G _ hG v => hG.1 v
      excludes_clique_minor := ⟨5, fun G hG => hG.2.not_isMinor_completeGraph_fin5⟩ }
  have hC4 : P (cycleGraph 4) := by
    refine ⟨fun v => ?_, SimpleGraph.isWagnerPlanar_of_card_le_four (cycleGraph 4) (by simp)⟩
    have hdeg_le : (cycleGraph 4).degree v ≤ Fintype.card (Fin 4) - 1 := by
      have hcard := (cycleGraph 4).degree_lt_card_verts v
      omega
    simpa using hdeg_le
  obtain ⟨T, C, A, E, hmain⟩ := theorem_main_huge_label 3 P hP
  obtain ⟨hT, hC, hgen⟩ := hmain (ε := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨hP, hC4, T, C, A, E, ?_, ?_, hgen, isStandardPartitionOracle_of_generalLabel hgen⟩
  · simpa using hT
  · simpa using hC

end

end Papers.arxiv_2605_23509
