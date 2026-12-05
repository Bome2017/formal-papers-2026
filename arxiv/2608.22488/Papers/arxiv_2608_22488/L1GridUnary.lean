module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_22488.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Grids, Unary Embeddings, and Key Binary Search in $\ell_1^m$ (Supporting Theorem 3.2)

Geometric and algorithmic primitives underlying `L1FixedScaleNNS` and `DetNNS`:
1. global approximation parameters `detNNSApproxBase`, `detNNSFactor`;
2. $m + 1$ Chan shifted grids in $\ell_1^m$ (`l1GridCell`, `exists_l1GridCell_eq_of_dist_le`);
3. cell-local unary encoding into `HammingCube (8 m^2 (m + 1))` with $\pm m$ additive distortion
   (`cellUnary`, `cellUnary_hammingDist_le`, `dist_le_of_cellUnary_hammingDist`);
4. exact sorted-array binary search over integer keys (`keyLexLE`, `keyBinSearch`); and
5. `L1FixedScaleANN` and timed candidate selection `argminTimedL1`.

## Main definitions

- `detNNSApproxBase`, `detNNSFactor`: global approximation parameters.
- `l1GridCell`, `cellUnary`: shifted grid cells and unary Hamming embeddings.
- `keyLexLE`, `keyBinSearch`: lexicographic key order and $O(m \log n)$ binary search.
- `L1FixedScaleANN`, `argminTimedL1`: fixed-scale ANN interface and timed argmin helper.

## Main results

- `exists_l1GridCell_eq_of_dist_le`: Chan shifted-grid pigeonhole in $\ell_1^m$.
- `cellUnary_hammingDist_le`, `dist_le_of_cellUnary_hammingDist`: two-sided unary distortion.
- `keyBinSearch_spec`, `keyBinSearch_steps_le`: correctness and step bound for key lookup.
-/

public section

namespace Papers.arxiv_2608_22488

open scoped BigOperators

/-! ### Global approximation factor -/

/-- Base Hamming approximation target
$\min(48000\,\epsilon^{-2}\log_2\log_2 n,\; 48000\,(\log_2 n)^2)$. -/
noncomputable def detNNSApproxBase (n : ℕ) (ε : ℝ) : ℝ :=
  min (48000 * ε⁻¹ ^ 2 * Real.logb 2 (Real.logb 2 n)) (48000 * (Real.logb 2 n) ^ 2)

/-- Lower-bound introduction lemma for `detNNSApproxBase`. -/
theorem le_detNNSApproxBase {n : ℕ} {ε c : ℝ}
    (h1 : c ≤ 48000 * ε⁻¹ ^ 2 * Real.logb 2 (Real.logb 2 n))
    (h2 : c ≤ 48000 * (Real.logb 2 n) ^ 2) :
    c ≤ detNNSApproxBase n ε := by
  unfold detNNSApproxBase
  exact le_min h1 h2

/-- Integer dimension-reduction gap factor $K = \max(32, \lceil 32 \cdot c_0 \rceil)$. -/
noncomputable def detNNSFactor (n : ℕ) (ε : ℝ) : ℕ :=
  max 32 (Nat.ceil (32 * detNNSApproxBase n ε))

theorem detNNSFactor_ge_32 (n : ℕ) (ε : ℝ) : 32 ≤ detNNSFactor n ε :=
  le_max_left _ _

theorem le_detNNSFactor (n : ℕ) (ε : ℝ) :
    32 * detNNSApproxBase n ε ≤ (detNNSFactor n ε : ℝ) := by
  have h1 : 32 * detNNSApproxBase n ε ≤ (Nat.ceil (32 * detNNSApproxBase n ε) : ℝ) :=
    Nat.le_ceil _
  have h2 : (Nat.ceil (32 * detNNSApproxBase n ε) : ℝ) ≤ (detNNSFactor n ε : ℝ) := by
    exact_mod_cast le_max_right 32 (Nat.ceil (32 * detNNSApproxBase n ε))
  exact h1.trans h2

theorem detNNSFactor_le_eps {n : ℕ} (hn : 16 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (detNNSFactor n ε : ℝ) ≤
      1600000 * ε⁻¹ ^ 2 * Real.logb 2 (Real.logb 2 n) := by
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hn
  have hlogLogN_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
    norm_num; exact hlogN_ge4
  have hεinv_gt1 : 1 < ε⁻¹ := one_lt_inv_iff₀.2 ⟨hε0, hε1⟩
  have hbase_nn : 0 ≤ detNNSApproxBase n ε :=
    le_min (by positivity) (by positivity)
  have hbase_le : detNNSApproxBase n ε ≤ 48000 * ε⁻¹ ^ 2 * Real.logb 2 (Real.logb 2 n) :=
    min_le_left _ _
  have hceil : (Nat.ceil (32 * detNNSApproxBase n ε) : ℝ) ≤
      32 * detNNSApproxBase n ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hterm : (2 : ℝ) ≤ ε⁻¹ ^ 2 * Real.logb 2 (Real.logb 2 n) := by nlinarith
  have hmax : (detNNSFactor n ε : ℝ) = max (32 : ℝ) (Nat.ceil (32 * detNNSApproxBase n ε) : ℝ) := by
    unfold detNNSFactor; push_cast; rfl
  rw [hmax]
  refine max_le (by linarith) ?_
  linarith

theorem detNNSFactor_le_logSq {n : ℕ} (hn : 16 ≤ n) {ε : ℝ} (hε0 : 0 < ε) :
    (detNNSFactor n ε : ℝ) ≤ 1600000 * (Real.logb 2 n) ^ 2 := by
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hn
  have hlogLogN_ge2 : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
    norm_num; exact hlogN_ge4
  have hbase_nn : 0 ≤ detNNSApproxBase n ε :=
    le_min (by positivity) (by positivity)
  have hbase_le : detNNSApproxBase n ε ≤ 48000 * (Real.logb 2 n) ^ 2 := min_le_right _ _
  have hceil : (Nat.ceil (32 * detNNSApproxBase n ε) : ℝ) ≤
      32 * detNNSApproxBase n ε + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hsq : (16 : ℝ) ≤ (Real.logb 2 n) ^ 2 := by nlinarith
  have hmax : (detNNSFactor n ε : ℝ) = max (32 : ℝ) (Nat.ceil (32 * detNNSApproxBase n ε) : ℝ) := by
    unfold detNNSFactor; push_cast; rfl
  rw [hmax]
  refine max_le (by linarith) ?_
  linarith

/-! ### Chan shifted grids in $\ell_1^m$ -/

/-- Shifted grid side length $L = 2(m + 1)R$ for $\ell_1^m$ at scale $R$. -/
def l1GridSide (m : ℕ) (R : ℝ) : ℝ :=
  2 * ((m : ℝ) + 1) * R

/-- Integer grid-cell key of `x : L1 m` under shift index `j : Fin (m + 1)` at scale `R`. -/
noncomputable def l1GridCell (m : ℕ) (R : ℝ) (j : Fin (m + 1)) (x : L1 m) : Fin m → ℤ :=
  let L := l1GridSide m R
  fun i => ⌊(x i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L) / L⌋

/-- Shifted-grid pigeonhole in $\ell_1^m$: any pair `x, y : L1 m` with `dist x y ≤ R` (`R > 0`)
falls into the same grid cell for at least one shift `j : Fin (m + 1)`. -/
theorem exists_l1GridCell_eq_of_dist_le {m : ℕ} {R : ℝ} (hR : 0 < R) {x y : L1 m}
    (hxy : dist x y ≤ R) :
    ∃ j : Fin (m + 1), l1GridCell m R j x = l1GridCell m R j y := by
  set L : ℝ := l1GridSide m R
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hL_pos : 0 < L := by unfold L l1GridSide; positivity
  -- Each coordinate `i` has at most one bad shift `j` where `⌊·⌋` differs.
  have hbad_at_most_one : ∀ i : Fin m,
      (Finset.univ.filter (fun j : Fin (m + 1) =>
        l1GridCell m R j x i ≠ l1GridCell m R j y i)).card ≤ 1 := by
    intro i
    have hcoord_le : |x i - y i| ≤ R := by
      have h1 : |x i - y i| ≤ ∑ k : Fin m, |x k - y k| :=
        Finset.single_le_sum (f := fun k => |x k - y k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
      rw [← dist_l1_eq_sum] at h1
      exact h1.trans hxy
    have hdiff_lt : |x i - y i| / L < 1 / (2 * ((m : ℝ) + 1)) + 1 / (4 * ((m : ℝ) + 1)) := by
      have h1 : |x i - y i| / L ≤ R / L := div_le_div_of_nonneg_right hcoord_le hL_pos.le
      have h2 : R / L = 1 / (2 * ((m : ℝ) + 1)) := by
        unfold L l1GridSide; field_simp [hR.ne', hm1_pos.ne']
      have h3 : (0 : ℝ) < 1 / (4 * ((m : ℝ) + 1)) := by positivity
      linarith
    have hgap : |x i / L - y i / L| ≤ 1 / (2 * ((m : ℝ) + 1)) := by
      rw [← sub_div, abs_div, abs_of_pos hL_pos]
      have h1 : |x i - y i| / L ≤ R / L := div_le_div_of_nonneg_right hcoord_le hL_pos.le
      have h2 : R / L = 1 / (2 * ((m : ℝ) + 1)) := by
        unfold L l1GridSide; field_simp [hR.ne', hm1_pos.ne']
      linarith
    -- If `j₁ < j₂` are both bad, their fractional parts differ by `≥ 1/(m+1)` while
    -- `|x_i/L - y_i/L| ≤ 1/(2(m+1))`, impossible.
    refine Finset.card_le_one.2 (fun j₁ hj₁ j₂ hj₂ => ?_)
    have hne₁ := (Finset.mem_filter.1 hj₁).2
    have hne₂ := (Finset.mem_filter.1 hj₂).2
    by_contra hne
    have hsym : ∀ a b : Fin (m + 1), a.val < b.val →
        l1GridCell m R a x i ≠ l1GridCell m R a y i →
        l1GridCell m R b x i ≠ l1GridCell m R b y i → False := by
      intro a b hab ha hb
      set u : ℝ := x i / L
      set v : ℝ := y i / L
      set sa : ℝ := (a.val : ℝ) / ((m : ℝ) + 1)
      set sb : ℝ := (b.val : ℝ) / ((m : ℝ) + 1)
      have hcell_eq : ∀ (j : Fin (m + 1)) (z : L1 m),
          l1GridCell m R j z i = ⌊z i / L + (j.val : ℝ) / ((m : ℝ) + 1)⌋ := fun j z => by
        unfold l1GridCell
        congr 1
        rw [add_div, mul_div_cancel_right₀ _ hL_pos.ne']
      rw [hcell_eq a x, hcell_eq a y] at ha
      rw [hcell_eq b x, hcell_eq b y] at hb
      -- Between `min u v + s` and `max u v + s` lies an integer for both `sa` and `sb`.
      have hex_int : ∀ s : ℝ, ⌊u + s⌋ ≠ ⌊v + s⌋ →
          ∃ k : ℤ, min u v + s < k ∧ (k : ℝ) ≤ max u v + s := by
        intro s hne_fl
        rcases le_or_gt u v with huv | hvu
        · have hlt : ⌊u + s⌋ < ⌊v + s⌋ :=
            lt_of_le_of_ne (Int.floor_mono (by linarith)) hne_fl
          refine ⟨⌊v + s⌋, ?_, ?_⟩
          · rw [min_eq_left huv]
            have h1 : (⌊u + s⌋ + 1 : ℤ) ≤ ⌊v + s⌋ := hlt
            have h2 : (⌊u + s⌋ : ℝ) + 1 ≤ (⌊v + s⌋ : ℝ) := by exact_mod_cast h1
            linarith [Int.lt_floor_add_one (u + s)]
          · rw [max_eq_right huv]; exact Int.floor_le (v + s)
        · have hlt : ⌊v + s⌋ < ⌊u + s⌋ :=
            lt_of_le_of_ne (Int.floor_mono (by linarith)) hne_fl.symm
          refine ⟨⌊u + s⌋, ?_, ?_⟩
          · rw [min_eq_right hvu.le]
            have h1 : (⌊v + s⌋ + 1 : ℤ) ≤ ⌊u + s⌋ := hlt
            have h2 : (⌊v + s⌋ : ℝ) + 1 ≤ (⌊u + s⌋ : ℝ) := by exact_mod_cast h1
            linarith [Int.lt_floor_add_one (v + s)]
          · rw [max_eq_left hvu.le]; exact Int.floor_le (u + s)
      obtain ⟨ka, hka_lo, hka_hi⟩ := hex_int sa ha
      obtain ⟨kb, hkb_lo, hkb_hi⟩ := hex_int sb hb
      have hspan : max u v - min u v ≤ 1 / (2 * ((m : ℝ) + 1)) := by
        rcases le_or_gt u v with huv | hvu
        · rw [max_eq_right huv, min_eq_left huv]
          have : |u - v| = v - u := by rw [abs_of_nonpos (by linarith)]; ring
          linarith
        · rw [max_eq_left hvu.le, min_eq_right hvu.le]
          have : |u - v| = u - v := abs_of_pos (by linarith)
          linarith
      have hdiff_s_lo : 1 / ((m : ℝ) + 1) ≤ sb - sa := by
        simp only [sa, sb, ← sub_div]
        have h1 : (1 : ℝ) ≤ (b.val : ℝ) - (a.val : ℝ) := by
          have : a.val + 1 ≤ b.val := hab
          have h2 : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast this
          linarith
        exact div_le_div_of_nonneg_right h1 hm1_pos.le
      have hdiff_s_hi : sb - sa ≤ (m : ℝ) / ((m : ℝ) + 1) := by
        simp only [sa, sb, ← sub_div]
        have h1 : (b.val : ℝ) - (a.val : ℝ) ≤ (m : ℝ) := by
          have hb_le : b.val ≤ m := Nat.lt_succ_iff.1 b.isLt
          have hbr : (b.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast hb_le
          linarith [Nat.cast_nonneg (α := ℝ) a.val]
        exact div_le_div_of_nonneg_right h1 hm1_pos.le
      have hk_lo : (0 : ℝ) < (kb : ℝ) - (ka : ℝ) := by
        have h1 : 1 / (2 * ((m : ℝ) + 1)) < sb - sa := by
          have : 1 / (2 * ((m : ℝ) + 1)) < 1 / ((m : ℝ) + 1) := by
            rw [div_lt_div_iff₀ (by positivity) hm1_pos]; linarith
          linarith
        linarith
      have hk_hi : (kb : ℝ) - (ka : ℝ) < 1 := by
        have h1 : (m : ℝ) / ((m : ℝ) + 1) + 1 / (2 * ((m : ℝ) + 1)) < 1 := by
          have h2 : (m : ℝ) / ((m : ℝ) + 1) + 1 / (2 * ((m : ℝ) + 1)) =
              (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) := by
            field_simp [hm1_pos.ne']
          rw [h2, div_lt_one (by positivity)]
          linarith
        linarith
      have hkb_gt : ka < kb := by
        have : (ka : ℝ) < (kb : ℝ) := by linarith
        exact_mod_cast this
      have hkb_ge : (ka : ℝ) + 1 ≤ (kb : ℝ) := by exact_mod_cast (show ka + 1 ≤ kb by omega)
      linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hsym j₁ j₂ hlt hne₁ hne₂
    · exact hsym j₂ j₁ hgt hne₂ hne₁
  -- Total number of bad shifts across all `m` coordinates is at most `m < m + 1`.
  set Bad : Finset (Fin (m + 1)) :=
    Finset.univ.biUnion (fun i : Fin m =>
      Finset.univ.filter (fun j : Fin (m + 1) => l1GridCell m R j x i ≠ l1GridCell m R j y i))
  have hBad_card : Bad.card ≤ m := by
    calc Bad.card
        ≤ ∑ i : Fin m, (Finset.univ.filter (fun j : Fin (m + 1) =>
            l1GridCell m R j x i ≠ l1GridCell m R j y i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum (fun i _ => hbad_at_most_one i)
      _ = m := by simp
  have hne_good : (Finset.univ \ Bad).Nonempty := by
    refine Finset.card_pos.1 ?_
    have hsub : Bad ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj⟩ := hne_good
  refine ⟨j, funext (fun i => ?_)⟩
  by_contra hne_i
  exact (Finset.mem_sdiff.1 hj).2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
    Finset.mem_filter.2 ⟨Finset.mem_univ j, hne_i⟩⟩)

/-! ### Cell-local unary encoding into `HammingCube (8 m² (m + 1))` -/

/-- Number of unary bits per coordinate inside an $\ell_1^m$ grid cell: $B = 8 m (m + 1)$. -/
def cellUnaryBuckets (m : ℕ) : ℕ :=
  8 * m * (m + 1)

/-- Total unary Hamming dimension inside an $\ell_1^m$ grid cell: $D = 8 m^2 (m + 1)$. -/
def cellUnaryDim (m : ℕ) : ℕ :=
  m * cellUnaryBuckets m

/-- Positivity of `cellUnaryDim m` for `m ≥ 1`. -/
theorem cellUnaryDim_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ cellUnaryDim m := by
  unfold cellUnaryDim cellUnaryBuckets
  exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))

/-- Cubic upper bound `cellUnaryDim m ≤ 16 * m^3` for `m ≥ 1`. -/
theorem cellUnaryDim_le {m : ℕ} (hm : 1 ≤ m) : (cellUnaryDim m : ℝ) ≤ 16 * (m : ℝ) ^ 3 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
  unfold cellUnaryDim cellUnaryBuckets
  push_cast
  calc (m : ℝ) * (8 * (m : ℝ) * ((m : ℝ) + 1))
      = 8 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) := by ring
    _ ≤ 8 * (m : ℝ) ^ 2 * (2 * (m : ℝ)) := by nlinarith
    _ = 16 * (m : ℝ) ^ 3 := by ring

/-- Coordinate bucket `⌊(u_i + shift - key_i · L) / (R / (4 m))⌋` clipped to `[0, B]`. -/
noncomputable def cellBucket (m : ℕ) (R : ℝ) (j : Fin (m + 1)) (key : Fin m → ℤ)
    (u : L1 m) (i : Fin m) : ℕ :=
  let L := l1GridSide m R
  let δ := R / (4 * (m : ℝ))
  let t := u i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L - (key i : ℝ) * L
  min (cellUnaryBuckets m) (Nat.floor (t / δ))

/-- Cell-local unary encoding of `u : L1 m` relative to cell `key` at shift `j`, scale `R`. -/
noncomputable def cellUnary (m : ℕ) (R : ℝ) (j : Fin (m + 1)) (key : Fin m → ℤ) (u : L1 m) :
    HammingCube (cellUnaryDim m) :=
  Hamming.toHamming (fun idx : Fin (cellUnaryDim m) =>
    let p := finProdFinEquiv.symm idx
    decide (p.2.val < cellBucket m R j key u p.1))

private theorem card_unary_xor {B a b : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    (Finset.univ.filter (fun t : Fin B => decide (t.val < a) ≠ decide (t.val < b))).card =
      Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  have hsym : ∀ x y : ℕ, x ≤ y → y ≤ B →
      (Finset.univ.filter (fun t : Fin B => decide (t.val < x) ≠ decide (t.val < y))).card =
        y - x := by
    intro x y hxy hyB
    have hpred : ∀ t : Fin B, (decide (t.val < x) ≠ decide (t.val < y)) ↔
        (x ≤ t.val ∧ t.val < y) := by
      intro t
      by_cases h1 : t.val < x <;> by_cases h2 : t.val < y <;> simp [h1, h2] <;> omega
    have hfilt : Finset.univ.filter (fun t : Fin B => decide (t.val < x) ≠ decide (t.val < y)) =
        Finset.univ.filter (fun t : Fin B => x ≤ t.val ∧ t.val < y) :=
      Finset.filter_congr (fun t _ => hpred t)
    rw [hfilt]
    have hbij : (Finset.univ.filter (fun t : Fin B => x ≤ t.val ∧ t.val < y)).card =
        (Finset.univ : Finset (Fin (y - x))).card := by
      refine Finset.card_bij (fun t ht => ⟨t.val - x, by
          have := (Finset.mem_filter.1 ht).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t₁ ht₁ t₂ ht₂ heq => by
          have h1 := (Finset.mem_filter.1 ht₁).2
          have h2 := (Finset.mem_filter.1 ht₂).2
          have hv : t₁.val - x = t₂.val - x := congrArg (Fin.val (n := y - x)) heq
          exact Fin.ext (by omega))
        (fun k _ => ⟨⟨x + k.val, by omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp only; omega, by simp only; omega⟩,
          Fin.ext (by simp)⟩)
    simpa using hbij
  rcases le_or_gt a b with hab | hba
  · rw [hsym a b hab hb]
    omega
  · have hcomm : Finset.univ.filter (fun t : Fin B => decide (t.val < a) ≠ decide (t.val < b)) =
        Finset.univ.filter (fun t : Fin B => decide (t.val < b) ≠ decide (t.val < a)) :=
      Finset.filter_congr (fun _ _ => ne_comm)
    rw [hcomm, hsym b a hba.le ha]
    omega

/-- Exact Hamming distance of `cellUnary`: sum of coordinate bucket differences. -/
theorem hammingDist_cellUnary (m : ℕ) (R : ℝ) (j : Fin (m + 1)) (key : Fin m → ℤ)
    (u v : L1 m) :
    hammingDist (Hamming.ofHamming (cellUnary m R j key u))
      (Hamming.ofHamming (cellUnary m R j key v)) =
    ∑ i : Fin m, Int.natAbs ((cellBucket m R j key u i : ℤ) - (cellBucket m R j key v i : ℤ)) := by
  unfold hammingDist
  set B := cellUnaryBuckets m
  have hfilt : Finset.univ.filter (fun idx : Fin (cellUnaryDim m) =>
        Hamming.ofHamming (cellUnary m R j key u) idx ≠
          Hamming.ofHamming (cellUnary m R j key v) idx) =
      Finset.univ.filter (fun idx : Fin (cellUnaryDim m) =>
        decide ((finProdFinEquiv.symm idx).2.val < cellBucket m R j key u
          (finProdFinEquiv.symm idx).1) ≠
        decide ((finProdFinEquiv.symm idx).2.val < cellBucket m R j key v
          (finProdFinEquiv.symm idx).1)) :=
    Finset.filter_congr (fun idx _ => by simp only [cellUnary, Hamming.ofHamming_toHamming])
  rw [hfilt]
  have hbij : (Finset.univ.filter (fun idx : Fin (cellUnaryDim m) =>
        decide ((finProdFinEquiv.symm idx).2.val < cellBucket m R j key u
          (finProdFinEquiv.symm idx).1) ≠
        decide ((finProdFinEquiv.symm idx).2.val < cellBucket m R j key v
          (finProdFinEquiv.symm idx).1))).card =
      ((Finset.univ : Finset (Fin m × Fin B)).filter (fun p =>
        decide (p.2.val < cellBucket m R j key u p.1) ≠
        decide (p.2.val < cellBucket m R j key v p.1))).card := by
    refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx)
      (fun idx hidx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hidx).2⟩)
      (fun _ _ _ _ h => finProdFinEquiv.symm.injective h)
      (fun p hp => ⟨finProdFinEquiv p, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.1 hp).2⟩, by simp⟩)
  rw [hbij]
  have hsplit : ((Finset.univ : Finset (Fin m × Fin B)).filter (fun p =>
        decide (p.2.val < cellBucket m R j key u p.1) ≠
        decide (p.2.val < cellBucket m R j key v p.1))).card =
      ∑ i : Fin m, (Finset.univ.filter (fun t : Fin B =>
        decide (t.val < cellBucket m R j key u i) ≠
        decide (t.val < cellBucket m R j key v i))).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.card_filter]
  rw [hsplit]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact card_unary_xor (min_le_left _ _) (min_le_left _ _)

private theorem cellBucket_approx {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (j : Fin (m + 1))
    {key : Fin m → ℤ} {u : L1 m} (hu : l1GridCell m R j u = key) (i : Fin m) :
    let L := l1GridSide m R
    let δ := R / (4 * (m : ℝ))
    let t := u i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L - (key i : ℝ) * L
    0 ≤ t - (cellBucket m R j key u i : ℝ) * δ ∧
      t - (cellBucket m R j key u i : ℝ) * δ < δ := by
  set L : ℝ := l1GridSide m R
  set δ : ℝ := R / (4 * (m : ℝ))
  set t : ℝ := u i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L - (key i : ℝ) * L
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hL_pos : 0 < L := by unfold L l1GridSide; positivity
  have hδ_pos : 0 < δ := by positivity
  have hkey_i : ⌊(u i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L) / L⌋ = key i := congrFun hu i
  have ht_lo : 0 ≤ t := by
    have h1 := Int.floor_le ((u i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L) / L)
    rw [hkey_i, le_div_iff₀ hL_pos] at h1
    linarith
  have ht_hi : t < L := by
    have h1 := Int.lt_floor_add_one ((u i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L) / L)
    rw [hkey_i, div_lt_iff₀ hL_pos] at h1
    linarith
  have hBδ : (cellUnaryBuckets m : ℝ) * δ = L := by
    unfold cellUnaryBuckets L l1GridSide δ
    push_cast
    field_simp [hm_pos.ne']
    ring
  have ht_div_lt : t / δ < (cellUnaryBuckets m : ℝ) := by
    rw [div_lt_iff₀ hδ_pos, hBδ]; exact ht_hi
  have hfl_le : Nat.floor (t / δ) ≤ cellUnaryBuckets m := by
    exact_mod_cast (Nat.floor_le (div_nonneg ht_lo hδ_pos.le)).trans ht_div_lt.le
  have hbuck : cellBucket m R j key u i = Nat.floor (t / δ) := min_eq_right hfl_le
  rw [hbuck]
  constructor
  · have h1 := (Nat.floor_le (div_nonneg ht_lo hδ_pos.le))
    have h2 := (le_div_iff₀ hδ_pos).1 h1
    linarith
  · have h1 := Nat.lt_floor_add_one (t / δ)
    have h2 := (div_lt_iff₀ hδ_pos).1 h1
    linarith

/-- Upper distortion bound for `cellUnary`: if `u, v` share cell `key` and `dist u v ≤ R`, then
their unary Hamming distance is at most `5 * m`. -/
theorem cellUnary_hammingDist_le {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) (j : Fin (m + 1))
    {key : Fin m → ℤ} {u v : L1 m} (hu : l1GridCell m R j u = key)
    (hv : l1GridCell m R j v = key) (huv : dist u v ≤ R) :
    hammingDist (Hamming.ofHamming (cellUnary m R j key u))
      (Hamming.ofHamming (cellUnary m R j key v)) ≤ 5 * m := by
  set L : ℝ := l1GridSide m R
  set δ : ℝ := R / (4 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hδ_pos : 0 < δ := by positivity
  have hcoord : ∀ i : Fin m,
      ((Int.natAbs ((cellBucket m R j key u i : ℤ) - (cellBucket m R j key v i : ℤ)) : ℕ) : ℝ) *
        δ ≤ |u i - v i| + δ := by
    intro i
    have hbu := cellBucket_approx hm hR j hu i
    have hbv := cellBucket_approx hm hR j hv i
    have habs : ((Int.natAbs ((cellBucket m R j key u i : ℤ) -
        (cellBucket m R j key v i : ℤ)) : ℕ) : ℝ) =
        |(cellBucket m R j key u i : ℝ) - (cellBucket m R j key v i : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      push_cast
      rfl
    rw [habs, ← abs_of_pos hδ_pos, ← abs_mul, abs_of_pos hδ_pos]
    have hdiff_t : (u i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L - (key i : ℝ) * L) -
        (v i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L - (key i : ℝ) * L) = u i - v i := by ring
    rw [abs_le]
    have h1 := le_abs_self (u i - v i)
    have h2 := neg_le_abs (u i - v i)
    constructor <;> linarith [hbu.1, hbu.2, hbv.1, hbv.2, hdiff_t]
  have hsum_r : ((hammingDist (Hamming.ofHamming (cellUnary m R j key u))
      (Hamming.ofHamming (cellUnary m R j key v)) : ℕ) : ℝ) * δ ≤ dist u v + (m : ℝ) * δ := by
    rw [hammingDist_cellUnary, Nat.cast_sum, Finset.sum_mul, dist_l1_eq_sum]
    calc ∑ i : Fin m, ((Int.natAbs ((cellBucket m R j key u i : ℤ) -
            (cellBucket m R j key v i : ℤ)) : ℕ) : ℝ) * δ
        ≤ ∑ i : Fin m, (|u i - v i| + δ) := Finset.sum_le_sum (fun i _ => hcoord i)
      _ = (∑ i : Fin m, |u i - v i|) + (m : ℝ) * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hR_eq : R = 4 * (m : ℝ) * δ := by unfold δ; field_simp [hm_pos.ne']
  have hbound : ((hammingDist (Hamming.ofHamming (cellUnary m R j key u))
      (Hamming.ofHamming (cellUnary m R j key v)) : ℕ) : ℝ) * δ ≤ (5 * (m : ℝ)) * δ := by
    linarith
  have hdiv : ((hammingDist (Hamming.ofHamming (cellUnary m R j key u))
      (Hamming.ofHamming (cellUnary m R j key v)) : ℕ) : ℝ) ≤ ((5 * m : ℕ) : ℝ) := by
    have h := le_of_mul_le_mul_right hbound hδ_pos
    simpa [Nat.cast_mul] using h
  exact_mod_cast hdiv

/-- Lower distortion bound for `cellUnary`: if `u, v` share cell `key` and their unary Hamming
distance is at most `H`, then `dist u v ≤ (H + m) * R / (4 m)`. -/
theorem dist_le_of_cellUnary_hammingDist {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (j : Fin (m + 1)) {key : Fin m → ℤ} {u v : L1 m}
    (hu : l1GridCell m R j u = key) (hv : l1GridCell m R j v = key) {H : ℕ}
    (hH : hammingDist (Hamming.ofHamming (cellUnary m R j key u))
      (Hamming.ofHamming (cellUnary m R j key v)) ≤ H) :
    dist u v ≤ ((H : ℝ) + (m : ℝ)) * (R / (4 * (m : ℝ))) := by
  set L : ℝ := l1GridSide m R
  set δ : ℝ := R / (4 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hδ_pos : 0 < δ := by positivity
  have hcoord : ∀ i : Fin m, |u i - v i| ≤
      ((Int.natAbs ((cellBucket m R j key u i : ℤ) - (cellBucket m R j key v i : ℤ)) : ℕ) : ℝ) *
        δ + δ := by
    intro i
    have hbu := cellBucket_approx hm hR j hu i
    have hbv := cellBucket_approx hm hR j hv i
    have habs : ((Int.natAbs ((cellBucket m R j key u i : ℤ) -
        (cellBucket m R j key v i : ℤ)) : ℕ) : ℝ) =
        |(cellBucket m R j key u i : ℝ) - (cellBucket m R j key v i : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      push_cast
      rfl
    rw [habs, abs_le]
    have h1 := le_abs_self ((cellBucket m R j key u i : ℝ) - (cellBucket m R j key v i : ℝ))
    have h2 := neg_le_abs ((cellBucket m R j key u i : ℝ) - (cellBucket m R j key v i : ℝ))
    have hdiff_t : (u i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L - (key i : ℝ) * L) -
        (v i + ((j.val : ℝ) / ((m : ℝ) + 1)) * L - (key i : ℝ) * L) = u i - v i := by ring
    have hm1 := mul_le_mul_of_nonneg_right h1 hδ_pos.le
    have hm2 := mul_le_mul_of_nonneg_right h2 hδ_pos.le
    constructor <;> linarith [hbu.1, hbu.2, hbv.1, hbv.2, hdiff_t]
  rw [dist_l1_eq_sum]
  calc ∑ i : Fin m, |u i - v i|
      ≤ ∑ i : Fin m, (((Int.natAbs ((cellBucket m R j key u i : ℤ) -
          (cellBucket m R j key v i : ℤ)) : ℕ) : ℝ) * δ + δ) :=
        Finset.sum_le_sum (fun i _ => hcoord i)
    _ = ((hammingDist (Hamming.ofHamming (cellUnary m R j key u))
          (Hamming.ofHamming (cellUnary m R j key v)) : ℕ) : ℝ) * δ + (m : ℝ) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hammingDist_cellUnary, Nat.cast_sum]
    _ ≤ (H : ℝ) * δ + (m : ℝ) * δ := by
        have hHr : ((hammingDist (Hamming.ofHamming (cellUnary m R j key u))
            (Hamming.ofHamming (cellUnary m R j key v)) : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
        nlinarith
    _ = ((H : ℝ) + (m : ℝ)) * δ := by ring

/-! ### Exact sorted-array binary search over grid-cell keys -/

/-- Lexicographic order on integer grid keys `Fin m → ℤ`. -/
def keyLexLE {m : ℕ} (a b : Fin m → ℤ) : Prop :=
  a = b ∨ ∃ i : Fin m, (∀ k : Fin m, k < i → a k = b k) ∧ a i < b i

theorem keyLexLE_refl {m : ℕ} (a : Fin m → ℤ) : keyLexLE a a := Or.inl rfl

theorem keyLexLE_trans {m : ℕ} {a b c : Fin m → ℤ}
    (hab : keyLexLE a b) (hbc : keyLexLE b c) : keyLexLE a c := by
  rcases hab with rfl | ⟨i₁, h₁eq, h₁lt⟩
  · exact hbc
  · rcases hbc with rfl | ⟨i₂, h₂eq, h₂lt⟩
    · exact Or.inr ⟨i₁, h₁eq, h₁lt⟩
    · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact Or.inr ⟨i₁, fun k hk => (h₁eq k hk).trans (h₂eq k (hk.trans hlt)),
          by rw [← h₂eq i₁ hlt]; exact h₁lt⟩
      · exact Or.inr ⟨i₁, fun k hk => (h₁eq k hk).trans (h₂eq k hk), h₁lt.trans h₂lt⟩
      · exact Or.inr ⟨i₂, fun k hk => (h₁eq k (hk.trans hgt)).trans (h₂eq k hk),
          by rw [h₁eq i₂ hgt]; exact h₂lt⟩

theorem keyLexLE_antisymm {m : ℕ} {a b : Fin m → ℤ}
    (hab : keyLexLE a b) (hba : keyLexLE b a) : a = b := by
  rcases hab with rfl | ⟨i₁, h₁eq, h₁lt⟩
  · rfl
  · rcases hba with rfl | ⟨i₂, h₂eq, h₂lt⟩
    · rfl
    · exfalso
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have := h₂eq i₁ hlt; linarith
      · linarith
      · have := h₁eq i₂ hgt; linarith

theorem keyLexLE_total {m : ℕ} (a b : Fin m → ℤ) : keyLexLE a b ∨ keyLexLE b a := by
  by_cases hab : a = b
  · exact Or.inl (Or.inl hab)
  · have hne : (Finset.univ.filter (fun i : Fin m => a i ≠ b i)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hab
      ext i
      by_contra h
      have hmem : i ∈ Finset.univ.filter (fun k : Fin m => a k ≠ b k) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty _ hmem
    set i := (Finset.univ.filter (fun k : Fin m => a k ≠ b k)).min' hne
    have hi_ne : a i ≠ b i := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    have hprev : ∀ k : Fin m, k < i → a k = b k := by
      intro k hk
      by_contra hne_k
      have hmem : k ∈ Finset.univ.filter (fun t : Fin m => a t ≠ b t) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ k, hne_k⟩
      have hle := Finset.min'_le _ k hmem
      exact not_le_of_gt hk hle
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · exact Or.inl (Or.inr ⟨i, hprev, hlt⟩)
    · exact Or.inr (Or.inr ⟨i, fun k hk => (hprev k hk).symm, hgt⟩)

/-- Binary search loop on a sorted list `keys` of integer vectors in `Fin m → ℤ` over index range
`[lo, hi]`, charging `m + 1` steps per key comparison. -/
noncomputable def keyBinSearch {m : ℕ} (keys : List (Fin m → ℤ)) (q : Fin m → ℤ)
    (lo hi : ℕ) (hhi : hi < keys.length) : Timed (Option (Fin keys.length)) :=
  if hle : lo ≤ hi then
    let mid := (lo + hi) / 2
    have hmid : mid < keys.length := by omega
    if keys[mid] = q then
      Timed.tick (m + 1) (some ⟨mid, hmid⟩)
    else @ite _ (keyLexLE keys[mid] q) (Classical.propDecidable _)
      (Timed.bind (Timed.tick (m + 1) ()) (fun _ =>
        keyBinSearch keys q (mid + 1) hi hhi))
      (if hmid0 : mid = 0 then
        Timed.tick (m + 1) none
      else
        Timed.bind (Timed.tick (m + 1) ()) (fun _ =>
          keyBinSearch keys q lo (mid - 1) (by omega)))
  else
    Timed.tick 1 none
termination_by hi + 1 - lo

theorem keyBinSearch_steps_le {m : ℕ} (keys : List (Fin m → ℤ)) (q : Fin m → ℤ)
    (lo hi : ℕ) (hhi : hi < keys.length) :
    (keyBinSearch keys q lo hi hhi).steps ≤ (Nat.log 2 (hi + 1 - lo) + 2) * (m + 1) := by
  classical
  rw [keyBinSearch]
  by_cases hle : lo ≤ hi
  · rw [dite_eq_left_of_eq_true (eq_true hle)]
    dsimp only
    by_cases heq : keys[(lo + hi) / 2]'(by omega) = q
    · rw [ite_eq_left_iff.2 (fun h => absurd heq h)]
      simp only [Timed.tick_steps]
      exact Nat.le_mul_of_pos_left (m + 1) (by omega)
    · rw [ite_eq_right_iff.2 (fun h => absurd h heq)]
      by_cases hlex : keyLexLE (keys[(lo + hi) / 2]'(by omega)) q
      · rw [ite_eq_left_iff.2 (fun h => absurd hlex h)]
        simp only [Timed.bind_steps, Timed.tick_steps]
        set mid := (lo + hi) / 2
        have ih := keyBinSearch_steps_le keys q (mid + 1) hi hhi
        by_cases hrem : mid + 1 ≤ hi
        · have hlog : Nat.log 2 (hi + 1 - (mid + 1)) + 1 ≤ Nat.log 2 (hi + 1 - lo) := by
            have hpos : 0 < hi + 1 - (mid + 1) := by omega
            have h2 : (hi + 1 - (mid + 1)) * 2 ≤ hi + 1 - lo := by omega
            calc Nat.log 2 (hi + 1 - (mid + 1)) + 1
                = Nat.log 2 ((hi + 1 - (mid + 1)) * 2) :=
                  (Nat.log_mul_base (by norm_num : 1 < 2) hpos.ne').symm
              _ ≤ Nat.log 2 (hi + 1 - lo) := Nat.log_mono_right h2
          have hmul : (m + 1) + (Nat.log 2 (hi + 1 - (mid + 1)) + 2) * (m + 1) ≤
              (Nat.log 2 (hi + 1 - lo) + 2) * (m + 1) := by nlinarith
          exact le_trans (Nat.add_le_add_left ih (m + 1)) hmul
        · have hzero : (keyBinSearch keys q (mid + 1) hi hhi).steps = 1 := by
            rw [keyBinSearch, dite_eq_right_of_eq_false (eq_false hrem)]
            rfl
          rw [hzero]
          nlinarith
      · rw [ite_eq_right_iff.2 (fun h => absurd h hlex)]
        by_cases hmid0 : (lo + hi) / 2 = 0
        · rw [dite_eq_left_of_eq_true (eq_true hmid0)]
          simp only [Timed.tick_steps]
          exact Nat.le_mul_of_pos_left (m + 1) (by omega)
        · rw [dite_eq_right_of_eq_false (eq_false hmid0)]
          simp only [Timed.bind_steps, Timed.tick_steps]
          set mid := (lo + hi) / 2
          have ih := keyBinSearch_steps_le keys q lo (mid - 1) (by omega)
          by_cases hrem : lo ≤ mid - 1
          · have hlog : Nat.log 2 ((mid - 1) + 1 - lo) + 1 ≤ Nat.log 2 (hi + 1 - lo) := by
              have hpos : 0 < (mid - 1) + 1 - lo := by omega
              have h2 : ((mid - 1) + 1 - lo) * 2 ≤ hi + 1 - lo := by omega
              calc Nat.log 2 ((mid - 1) + 1 - lo) + 1
                  = Nat.log 2 (((mid - 1) + 1 - lo) * 2) :=
                    (Nat.log_mul_base (by norm_num : 1 < 2) hpos.ne').symm
                _ ≤ Nat.log 2 (hi + 1 - lo) := Nat.log_mono_right h2
            have hmul : (m + 1) + (Nat.log 2 ((mid - 1) + 1 - lo) + 2) * (m + 1) ≤
                (Nat.log 2 (hi + 1 - lo) + 2) * (m + 1) := by nlinarith
            exact le_trans (Nat.add_le_add_left ih (m + 1)) hmul
          · have hzero : (keyBinSearch keys q lo (mid - 1) (by omega)).steps = 1 := by
              rw [keyBinSearch, dite_eq_right_of_eq_false (eq_false hrem)]
              rfl
            rw [hzero]
            nlinarith
  · rw [dite_eq_right_of_eq_false (eq_false hle)]
    simp only [Timed.tick_steps]
    nlinarith
termination_by hi + 1 - lo

theorem keyBinSearch_spec {m : ℕ} (keys : List (Fin m → ℤ))
    (hsort : keys.Pairwise keyLexLE) (q : Fin m → ℤ)
    (lo hi : ℕ) (hhi : hi < keys.length) :
    (∀ idx : Fin keys.length, (keyBinSearch keys q lo hi hhi).val = some idx → keys[idx] = q) ∧
    (∀ i : Fin keys.length, lo ≤ i.val → i.val ≤ hi → keys[i] = q →
      ∃ idx : Fin keys.length, (keyBinSearch keys q lo hi hhi).val = some idx) := by
  classical
  have hmono : ∀ a b : ℕ, (ha : a < keys.length) → (hb : b < keys.length) → a < b →
      keyLexLE keys[a] keys[b] := fun a b ha hb hab =>
    List.pairwise_iff_getElem.1 hsort a b ha hb hab
  rw [keyBinSearch]
  by_cases hle : lo ≤ hi
  · rw [dite_eq_left_of_eq_true (eq_true hle)]
    dsimp only
    by_cases heq : keys[(lo + hi) / 2]'(by omega) = q
    · rw [ite_eq_left_iff.2 (fun h => absurd heq h)]
      simp only [Timed.tick_val, Option.some.injEq]
      refine ⟨fun idx hidx => ?_, fun _ _ _ _ => ⟨⟨(lo + hi) / 2, by omega⟩, rfl⟩⟩
      rw [← hidx]
      exact heq
    · rw [ite_eq_right_iff.2 (fun h => absurd h heq)]
      by_cases hlex : keyLexLE (keys[(lo + hi) / 2]'(by omega)) q
      · rw [ite_eq_left_iff.2 (fun h => absurd hlex h)]
        simp only [Timed.bind_val]
        set mid := (lo + hi) / 2
        have ih := keyBinSearch_spec keys hsort q (mid + 1) hi hhi
        refine ⟨ih.1, fun i hlo_i hi_hi hqi => ?_⟩
        by_cases hge : mid + 1 ≤ i.val
        · exact ih.2 i hge hi_hi hqi
        · exfalso
          have hile : i.val ≤ mid := by omega
          rcases eq_or_lt_of_le hile with heq_i | hlt_i
          · have hk : keys[(lo + hi) / 2]'(by omega) = keys[i] := by
              simp only [Fin.getElem_fin]; congr 1; exact heq_i.symm
            exact heq (hk.trans hqi)
          · have hle_iq : keyLexLE keys[i] (keys[mid]'(by omega)) :=
              hmono i.val mid i.isLt (by omega) hlt_i
            rw [hqi] at hle_iq
            exact heq (keyLexLE_antisymm hlex hle_iq)
      · rw [ite_eq_right_iff.2 (fun h => absurd h hlex)]
        by_cases hmid0 : (lo + hi) / 2 = 0
        · rw [dite_eq_left_of_eq_true (eq_true hmid0)]
          simp only [Timed.tick_val]
          refine ⟨fun _ h => (by cases h), fun i hlo_i hi_hi hqi => ?_⟩
          exfalso
          set mid := (lo + hi) / 2
          rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
          · have hk : keys[(lo + hi) / 2]'(by omega) = keys[i] := by
              simp only [Fin.getElem_fin]; congr 1; omega
            exact heq (hk.trans hqi)
          · have hle_mid_i : keyLexLE (keys[mid]'(by omega)) keys[i] :=
              hmono mid i.val (by omega) i.isLt (by omega)
            rw [hqi] at hle_mid_i
            exact hlex hle_mid_i
        · rw [dite_eq_right_of_eq_false (eq_false hmid0)]
          simp only [Timed.bind_val]
          set mid := (lo + hi) / 2
          have ih := keyBinSearch_spec keys hsort q lo (mid - 1) (by omega)
          refine ⟨ih.1, fun i hlo_i hi_hi hqi => ?_⟩
          by_cases hile : i.val ≤ mid - 1
          · exact ih.2 i hlo_i hile hqi
          · exfalso
            have hge : mid ≤ i.val := by omega
            rcases eq_or_lt_of_le hge with heq_i | hgt_i
            · have hk : keys[(lo + hi) / 2]'(by omega) = keys[i] := by
                simp only [Fin.getElem_fin]; congr 1
              exact heq (hk.trans hqi)
            · have hle_mid_i : keyLexLE (keys[mid]'(by omega)) keys[i] :=
                hmono mid i.val (by omega) i.isLt hgt_i
              rw [hqi] at hle_mid_i
              exact hlex hle_mid_i
  · rw [dite_eq_right_of_eq_false (eq_false hle)]
    simp only [Timed.tick_val]
    exact ⟨fun _ h => (by cases h), fun i hlo_i hi_hi _ => by omega⟩
termination_by hi + 1 - lo

/-! ### Fixed-scale ANN structure in $\ell_1^m$ -/

/-- Deterministic fixed-scale approximate near-neighbor data structure on a finite dataset
`S : Finset (L1 m)` at distance threshold `R`. -/
structure L1FixedScaleANN {m : ℕ} (S : Finset (L1 m)) where
  /-- Memory usage in machine words. -/
  space : ℕ
  /-- Deterministic preprocessing time in real-RAM steps. -/
  prepSteps : ℕ
  /-- Deterministic timed query algorithm returning a point of `S`. -/
  query : L1 m → Timed (L1 m)
  /-- Every query returns a point belonging to `S`. -/
  query_mem : ∀ q : L1 m, (query q).val ∈ S

/-- Fixed-scale `(c, R)`-ANN soundness predicate: whenever `q` has a point of `S` within distance
`R`, the query returns a point of `S` within distance `c * R`. -/
@[expose] def L1FixedScaleANN.IsSound {m : ℕ} {S : Finset (L1 m)} (ds : L1FixedScaleANN S)
    (c R : ℝ) : Prop :=
  ∀ q : L1 m, ∀ x ∈ S, dist q x ≤ R → dist q (ds.query q).val ≤ c * R

/-- Pick the best candidate from a nonempty list of timed `L1 m` queries, charging `m` steps per
distance evaluation. -/
noncomputable def argminTimedL1 {m : ℕ} (q : L1 m) :
    (xs : List (Timed (L1 m))) → xs ≠ [] → Timed (L1 m)
  | [a], _ => a
  | a :: b :: rest, _ =>
    Timed.bind a (fun pa =>
      Timed.bind (argminTimedL1 q (b :: rest) (List.cons_ne_nil _ _)) (fun pb =>
        if dist q pa ≤ dist q pb then Timed.tick (2 * m + 1) pa else Timed.tick (2 * m + 1) pb))

theorem argminTimedL1_mem {m : ℕ} (q : L1 m) (S : Finset (L1 m)) :
    ∀ (xs : List (Timed (L1 m))) (hne : xs ≠ []),
      (∀ t ∈ xs, t.val ∈ S) → (argminTimedL1 q xs hne).val ∈ S
  | [a], _, hmem => hmem a List.mem_cons_self
  | a :: b :: rest, _, hmem => by
    simp only [argminTimedL1, Timed.bind_val]
    split_ifs
    · simpa using hmem a List.mem_cons_self
    · simpa using argminTimedL1_mem q S (b :: rest) (List.cons_ne_nil _ _)
        (fun t ht => hmem t (List.mem_cons_of_mem _ ht))

theorem argminTimedL1_le {m : ℕ} (q : L1 m) :
    ∀ (xs : List (Timed (L1 m))) (hne : xs ≠ []) (t : Timed (L1 m)),
      t ∈ xs → dist q (argminTimedL1 q xs hne).val ≤ dist q t.val
  | [a], _, t, ht => by
    rw [List.mem_singleton.1 ht]; exact le_rfl
  | a :: b :: rest, _, t, ht => by
    simp only [argminTimedL1, Timed.bind_val]
    have ih := argminTimedL1_le q (b :: rest) (List.cons_ne_nil _ _)
    rcases List.mem_cons.1 ht with rfl | ht'
    · split_ifs with hle
      · simp
      · simp only [Timed.tick_val]; linarith
    · have hih := ih t ht'
      split_ifs with hle
      · simp only [Timed.tick_val]; linarith
      · simp only [Timed.tick_val]; exact hih

theorem argminTimedL1_steps_le {m : ℕ} (q : L1 m) (B : ℕ) :
    ∀ (xs : List (Timed (L1 m))) (hne : xs ≠ []),
      (∀ t ∈ xs, t.steps ≤ B) →
      (argminTimedL1 q xs hne).steps ≤ xs.length * (B + 2 * m + 1)
  | [a], _, hst => by
    have h := hst a List.mem_cons_self
    simp only [argminTimedL1, List.length_singleton, one_mul]
    omega
  | a :: b :: rest, _, hst => by
    have ha := hst a List.mem_cons_self
    have ih := argminTimedL1_steps_le q B (b :: rest) (List.cons_ne_nil _ _)
      (fun t ht => hst t (List.mem_cons_of_mem _ ht))
    simp only [argminTimedL1, Timed.bind_steps, List.length_cons] at ih ⊢
    split_ifs <;> simp only [Timed.tick_steps] <;> nlinarith


end Papers.arxiv_2608_22488
