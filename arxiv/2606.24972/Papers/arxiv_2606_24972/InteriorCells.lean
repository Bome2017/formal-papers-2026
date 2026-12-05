module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24972.Coalescence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Interior Error Threshold, Denominator Clearing, and Canonical Cells

This module defines the explicit interior-window error function `interiorErrorBound` and proves
its right-hand limit as $\delta_0 \downarrow 0$, establishes prefix-determined $b$-primary
denominator clearing for interior windows, defines the canonical cell decomposition
(`clearedDenBand`, `windowZBand`, `windowRetainedFinset`, `cellCarryGraph`, `pairCell`,
`pairSourceOffset`, `pairEndPt`), and proves the canonical interior-window specification
`interiorWindow_canonical_spec` and source-map endpoint cardinality bound
`card_subPairs_le_mul_endPts` in `arXiv:2606.24972v4` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_24972.hfBandThreshold`, `sixteen_le_hfBandThreshold`,
  `blockEntropyExp_hfBandThreshold_le`.
- `Papers.arxiv_2606_24972.interiorErrorBound`, `interiorErrorBound_def`,
  `tendsto_interiorErrorBound_nhdsGT_zero`.
- `Papers.arxiv_2606_24972.clearedDenBand`, `windowZBand`, `windowRetainedFinset`,
  `cellCarryGraph`, `pairCell`, `pairCell_def`, `pairSourceOffset`, `pairEndPt`.
- `Papers.arxiv_2606_24972.interiorWindow_canonical_spec`, `card_subPairs_le_mul_endPts`.

## Source correspondence

- `EP260_v5.tex`, Section 3, lines 613–682 and 819–877
  (`arXiv:2606.24972v4`).
-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### Explicit interior-window error function and right-hand limit -/

/-- Explicit high-frequency threshold $Z_0(b, d) \ge 16$ ensuring
$\tau(Z_0) \le \sigma / 2 = \frac{1}{2 s}$. -/
noncomputable def hfBandThreshold (b d : ℕ) : ℕ :=
  max 16 (Nat.ceil (((544 * (triangularDim d : ℝ)) / Real.log (b : ℝ)) ^ 2) + 1)

/-- Unfolding identity for `hfBandThreshold`. -/
theorem hfBandThreshold_def (b d : ℕ) :
    hfBandThreshold b d =
      max 16 (Nat.ceil (((544 * (triangularDim d : ℝ)) / Real.log (b : ℝ)) ^ 2) + 1) := by
  rfl

/-- Lower bound $16 \le Z_0(b, d)$. -/
theorem sixteen_le_hfBandThreshold (b d : ℕ) : 16 ≤ hfBandThreshold b d :=
  le_max_left _ _

/-- Entropy-exponent upper bound $\tau(Z_0) \le \frac{1}{2 s}$ for $b \ge 2$ and $d \ge 1$. -/
theorem blockEntropyExp_hfBandThreshold_le {b d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) :
    blockEntropyExp b (hfBandThreshold b d) ≤ (1 : ℝ) / (2 * (triangularDim d : ℝ)) := by
  set Z₀ := hfBandThreshold b d
  set s := triangularDim d
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hs_pos_nat : 1 ≤ s := by
    dsimp [s]; rw [triangularDim_def]; exact Nat.div_pos (by nlinarith) (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos_nat
  have hZ₀_ge16 : (16 : ℝ) ≤ (Z₀ : ℝ) := by exact_mod_cast sixteen_le_hfBandThreshold b d
  set u : ℝ := Real.sqrt (2 * (Z₀ : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u ^ 2 = 2 * (Z₀ : ℝ) := Real.sq_sqrt (by linarith)
  have htarget_sq : ((544 * (s : ℝ)) / Real.log (b : ℝ)) ^ 2 ≤ u ^ 2 := by
    have h1 : ((544 * (s : ℝ)) / Real.log (b : ℝ)) ^ 2 ≤ (Z₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_succ_le (le_max_right 16 _)))
    linarith
  have htarget_u : (544 * (s : ℝ)) / Real.log (b : ℝ) ≤ u := by
    nlinarith [sq_nonneg (u - (544 * (s : ℝ)) / Real.log (b : ℝ)),
      div_pos (by positivity : 0 < 544 * (s : ℝ)) hlogb_pos]
  have hlog_le : Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ) ≤ 4 / u := by
    have hlog2Z : Real.log (2 * (Z₀ : ℝ)) ≤ 2 * u := by
      rw [← hu_sq, Real.log_pow]
      have := Real.log_le_sub_one_of_pos hu_pos
      push_cast; linarith
    have hZ_eq : (Z₀ : ℝ) = u ^ 2 / 2 := by linarith
    calc
      Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ)
        ≤ (2 * u) / (Z₀ : ℝ) := div_le_div_of_nonneg_right hlog2Z (by linarith)
      _ = 4 / u := by rw [hZ_eq]; field_simp [hu_pos.ne']; ring
  rw [blockEntropyExp_def]
  calc
    (68 / Real.log (b : ℝ)) * (Real.log (2 * (Z₀ : ℝ)) / (Z₀ : ℝ))
      ≤ (68 / Real.log (b : ℝ)) * (4 / u) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = (272 / Real.log (b : ℝ)) / u := by ring
    _ ≤ (1 : ℝ) / (2 * (s : ℝ)) := by
        rw [div_le_div_iff₀ hu_pos (by positivity)]
        have heq : 272 / Real.log (b : ℝ) * (2 * (s : ℝ)) =
            (544 * (s : ℝ)) / Real.log (b : ℝ) := by ring
        linarith

/-- Explicit interior-window density error function $\varepsilon_{\mathrm{int}}(\delta_0)$ from
Proposition 3.5, depending only on $(b, Q, d, C_0, w, \delta_0)$. -/
noncomputable def interiorErrorBound (b Q d : ℕ) (C₀ : ℝ) (w : ℚ[X]) (δ₀ : ℝ) : ℝ :=
  let σ : ℝ := (1 : ℝ) / (triangularDim d : ℝ)
  let r_D : ℝ := (2 : ℝ) ^ (-σ / 2)
  let r_Z : ℝ := (b : ℝ) ^ (-σ / 2)
  let A_abs : ℝ := ((topNormFactor Q d w).natAbs : ℝ)
  let C_hf : ℝ :=
    512 * (d : ℝ) * A_abs ^ σ * (8 : ℝ) ^ (σ / 2) / ((1 - r_D) * (1 - r_Z))
  max C_hf (2 / r_Z ^ hfBandThreshold b d) * r_Z ^ Nat.floor (C₀ / (16 * Real.sqrt δ₀))

/-- Unfolding identity for `interiorErrorBound`. -/
theorem interiorErrorBound_def (b Q d : ℕ) (C₀ : ℝ) (w : ℚ[X]) (δ₀ : ℝ) :
    interiorErrorBound b Q d C₀ w δ₀ =
      let σ : ℝ := (1 : ℝ) / (triangularDim d : ℝ)
      let r_D : ℝ := (2 : ℝ) ^ (-σ / 2)
      let r_Z : ℝ := (b : ℝ) ^ (-σ / 2)
      let A_abs : ℝ := ((topNormFactor Q d w).natAbs : ℝ)
      let C_hf : ℝ :=
        512 * (d : ℝ) * A_abs ^ σ * (8 : ℝ) ^ (σ / 2) / ((1 - r_D) * (1 - r_Z))
      max C_hf (2 / r_Z ^ hfBandThreshold b d) * r_Z ^ Nat.floor (C₀ / (16 * Real.sqrt δ₀)) := by
  rfl

/-- Right-hand limit $\varepsilon_{\mathrm{int}}(\delta_0) \to 0$ as $\delta_0 \downarrow 0$. -/
theorem tendsto_interiorErrorBound_nhdsGT_zero {b Q d : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d)
    (C₀ : ℝ) (hC₀ : 0 < C₀) (w : ℚ[X]) :
    Filter.Tendsto (interiorErrorBound b Q d C₀ w) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set σ : ℝ := (1 : ℝ) / (triangularDim d : ℝ)
  set r_D : ℝ := (2 : ℝ) ^ (-σ / 2)
  set r_Z : ℝ := (b : ℝ) ^ (-σ / 2)
  set A_abs : ℝ := ((topNormFactor Q d w).natAbs : ℝ)
  set C_hf : ℝ := 512 * (d : ℝ) * A_abs ^ σ * (8 : ℝ) ^ (σ / 2) / ((1 - r_D) * (1 - r_Z))
  set K_int : ℝ := max C_hf (2 / r_Z ^ hfBandThreshold b d)
  have hs_pos : (0 : ℝ) < (triangularDim d : ℝ) := by
    have : 1 ≤ triangularDim d := by
      rw [triangularDim_def]; exact Nat.div_pos (by nlinarith) (by omega)
    exact_mod_cast this
  have hσ_pos : 0 < σ := div_pos one_pos hs_pos
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hrZ_pos : 0 < r_Z := Real.rpow_pos_of_pos (by positivity) _
  have hrZ_lt1 : r_Z < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  have hpow_zero : Filter.Tendsto (fun n : ℕ ↦ K_int * r_Z ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hrZ_pos.le hrZ_lt1).const_mul K_int
  have hfloor_atTop :
      Filter.Tendsto (fun δ₀ : ℝ ↦ Nat.floor (C₀ / (16 * Real.sqrt δ₀)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let δ_M : ℝ := (C₀ / (16 * ((M : ℝ) + 1))) ^ 2
    have hδM_pos : 0 < δ_M := by dsimp [δ_M]; positivity
    rw [Filter.Eventually, mem_nhdsWithin]
    refine ⟨Set.Iio δ_M, isOpen_Iio, hδM_pos, fun δ₀ ⟨hδ_hi, hδ_lo⟩ ↦ ?_⟩
    rw [Set.mem_Iio] at hδ_hi
    rw [Set.mem_Ioi] at hδ_lo
    have hsqrt_pos : 0 < Real.sqrt δ₀ := Real.sqrt_pos.mpr hδ_lo
    have hsqrt_lt : Real.sqrt δ₀ < C₀ / (16 * ((M : ℝ) + 1)) := by
      have h1 := Real.sqrt_lt_sqrt hδ_lo.le hδ_hi
      rwa [Real.sqrt_sq (by positivity)] at h1
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    have hm := mul_lt_mul_of_pos_left hsqrt_lt (by positivity : (0 : ℝ) < 16 * ((M : ℝ) + 1))
    have hrhs : 16 * ((M : ℝ) + 1) * (C₀ / (16 * ((M : ℝ) + 1))) = C₀ := by
      field_simp [(by positivity : (0 : ℝ) < 16 * ((M : ℝ) + 1)).ne']
    rw [hrhs] at hm
    nlinarith
  exact hpow_zero.comp hfloor_atTop

/-! ### Prefix-determined clearing, canonical cells, and source-map injectivity -/

private theorem list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℕ) :
    ((l.map f).sum : ℝ) = ∑ x ∈ l.toFinset, (f x : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hl.1),
      List.map_cons, List.sum_cons, Nat.cast_add, ih hl.2]

private noncomputable def prefixClearTarget (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W : ℕ) (p : List ℕ) : ℕ :=
  Nat.log 2 (Nat.radicalPart b (lockedPrefixMu b Q d w C₀ S N W p).den)

private noncomputable def canonClearWord (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W : ℕ) (p : List ℕ) : List ℕ :=
  (spanSplit (prefixClearTarget b Q d w C₀ S N W p)
    (canonicalInteriorWalk b (lockedPrefixMu b Q d w C₀ S N W p) (windowWordLen b S N W))).1

/-- Post-clearing canonical interior walk determined solely by the prefix `p`. -/
noncomputable def canonPostClear (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W : ℕ) (p : List ℕ) : List ℕ :=
  (spanSplit (prefixClearTarget b Q d w C₀ S N W p)
    (canonicalInteriorWalk b (lockedPrefixMu b Q d w C₀ S N W p) (windowWordLen b S N W))).2

private noncomputable def clearedPrefixMu (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W : ℕ) (p : List ℕ) : ℚ :=
  stateWalk b (lockedPrefixMu b Q d w C₀ S N W p) (canonClearWord b Q d w C₀ S N W p)

/-- Dyadic denominator band $D_p$ of the cleared interior state associated to prefix `p`. -/
noncomputable def clearedDenBand (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W : ℕ) (p : List ℕ) : ℕ :=
  natDyadicFloor (clearedPrefixMu b Q d w C₀ S N W p).den

/-- Post-clearing interior segment of the window starting at $a_k$. -/
noncomputable def windowPostClear (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W k : ℕ) : List ℕ :=
  let p := windowPrefix d b S N W k
  (spanSplit (prefixClearTarget b Q d w C₀ S N W p)
    (interiorPrefix b (lockedPrefixMu b Q d w C₀ S N W p) (windowPostPrefix d b S N W k))).2

/-- Dyadic mean-gap band $Z_k$ of the post-clearing interior segment of window $k$. -/
noncomputable def windowZBand (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W k : ℕ) : ℕ :=
  let pc := windowPostClear b Q d w C₀ S N W k
  dyadicFloor ((wordSpan pc : ℝ) / (pc.length : ℝ))

/-- Finset of retained greedy interior blocks within window $k$. -/
noncomputable def windowRetainedFinset (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W k : ℕ) : Finset BlockSegment := by
  classical
  let p := windowPrefix d b S N W k
  let ellD := blockScale b (clearedDenBand b Q d w C₀ S N W p)
  exact (retainedBlocks ellD (interiorContReq d (logScale b N))
    (windowZBand b Q d w C₀ S N W k : ℝ) (windowPostClear b Q d w C₀ S N W k)).toFinset

/-- Exact block-end carry graph determined by the prefix `p` and block endpoint offset `e`. -/
noncomputable def cellCarryGraph (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W : ℕ) (p : List ℕ) (e : ℕ) : ℚ[X] :=
  graphWalk b Q w (lockedPrefixGraph b Q d w C₀ S N W p)
    (canonClearWord b Q d w C₀ S N W p ++ (canonPostClear b Q d w C₀ S N W p).take e)

/-- Canonical cell key `(p, e, Z)` indexing a window-block pair `(k, blk)`. -/
noncomputable def pairCell (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ)
    (pair : ℕ × BlockSegment) : List ℕ × ℕ × ℕ :=
  (windowPrefix d b S N W pair.1, pair.2.endIdx, windowZBand b Q d w C₀ S N W pair.1)

/-- Unfolding identity for `pairCell`. -/
theorem pairCell_def (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ) (N W : ℕ)
    (pair : ℕ × BlockSegment) :
    pairCell b Q d w C₀ S N W pair =
      (windowPrefix d b S N W pair.1, pair.2.endIdx, windowZBand b Q d w C₀ S N W pair.1) := by
  rfl

/-- Gap-index offset $j = |p| + |\mathrm{cw}| + \mathrm{endIdx}$ from window start $k$ to the
endpoint of `pair`. -/
noncomputable def pairSourceOffset (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W : ℕ) (pair : ℕ × BlockSegment) : ℕ :=
  let p := windowPrefix d b S N W pair.1
  p.length + (canonClearWord b Q d w C₀ S N W p).length + pair.2.endIdx

/-- Support endpoint $a_{k + j}$ of a window-block pair `(k, blk)`. -/
noncomputable def pairEndPt (b Q d : ℕ) (w : ℚ[X]) (C₀ : ℝ) (S : Set ℕ)
    (N W : ℕ) (pair : ℕ × BlockSegment) : ℕ :=
  supportEnum S (pair.1 + pairSourceOffset b Q d w C₀ S N W pair)

private theorem interiorWindow_clearing_props {b Q d N W k : ℕ} (hb : 2 ≤ b) (hQ : 1 ≤ Q)
    {w : ℚ[X]} (hw_int : w ∈ Polynomial.intValuedInt) (hw_deg : w.natDegree ≤ d)
    (hw_top : 1 ≤ newtonCoeff w d) {S : Set ℕ} {C₀ : ℝ}
    (hC₀ : minLongSpanConst b Q d w ≤ C₀) (hN1 : 1 ≤ N) (hL1 : 1 ≤ logScale b N)
    (hW1 : 1 ≤ W) (hWN : W ≤ N)
    (hk_int : k ∈ interiorWindowSet b Q d w C₀ S N W)
    (hcat : windowPrefix d b S N W k ++ windowPostPrefix d b S N W k =
      windowWord S k (windowWordLen b S N W))
    (hrem_gaps : ∀ g ∈ windowPostPrefix d b S N W k,
      1 ≤ g ∧ (g : ℝ) ≤ (d : ℝ) * (logScale b N : ℝ) + localGapConst b Q w d)
    (hPp_deg : (lockedPrefixGraph b Q d w C₀ S N W (windowPrefix d b S N W k)).natDegree ≤ d)
    (hTp : ∃ T_p : ℤ, 1 ≤ T_p ∧ T_p ≤ (W : ℤ) ^ triangularDim d ∧
      (T_p : ℚ) • lockedPrefixGraph b Q d w C₀ S N W (windowPrefix d b S N W k) ∈
        Polynomial.intValuedInt) :
    let L := logScale b N
    let m := windowWordLen b S N W
    let p := windowPrefix d b S N W k
    let rem := windowPostPrefix d b S N W k
    let μ_p := lockedPrefixMu b Q d w C₀ S N W p
    let intSeg := interiorPrefix b μ_p rem
    let cw := canonClearWord b Q d w C₀ S N W p
    let pc := windowPostClear b Q d w C₀ S N W k
    let μ'_p := clearedPrefixMu b Q d w C₀ S N W p
    let D_p := clearedDenBand b Q d w C₀ S N W p
    let C_ell : ℝ :=
      (triangularDim d : ℝ) +
        max 0 (Real.logb (b : ℝ) (4 * (((topNormFactor Q d w).natAbs + 1 : ℕ) : ℝ))) + 1
    cw ++ pc = intSeg ∧
      pc <+: canonPostClear b Q d w C₀ S N W p ∧
      (windowSpan S k m : ℝ) / 8 ≤ (wordSpan pc : ℝ) ∧
      1 ≤ pc.length ∧
      pc.length ≤ m ∧
      IsInteriorWalk b μ'_p pc ∧
      Nat.Coprime μ'_p.den b ∧
      1 ≤ D_p ∧
      (∃ u : ℕ, D_p = 2 ^ u) ∧
      D_p ≤ μ'_p.den ∧
      μ'_p.den < 2 * D_p ∧
      (blockScale b D_p : ℝ) ≤ C_ell * (L : ℝ) ∧
      (∀ g ∈ pc, 1 ≤ g ∧ g ≤ blockScale b D_p) ∧
      (b : ℝ) ^ ((wordSpan pc : ℝ) / (pc.length : ℝ)) ≤ 2 * (μ'_p.den : ℝ) := by
  intro L m p rem μ_p intSeg cw pc μ'_p D_p C_ell
  set A := topNormFactor Q d w
  obtain ⟨hA_pos, _⟩ := topNormFactor_pos_and_cast hQ hw_int hw_deg hw_top
  rcases hTp with ⟨T_p, hTp_pos, hTp_le, hTp_int⟩
  set s := triangularDim d
  set A_nat : ℕ := A.natAbs + 1
  have hbounds_C₀ := minLongSpanConst_bounds hC₀
  have hC₀_ge32 : 32 ≤ C₀ := hbounds_C₀.1
  let C_clear : ℝ := Real.logb 2 (A_nat : ℝ) + (s : ℝ) * Real.logb 2 (b : ℝ) + 1
  have hC₀_clear : 8 * (C_clear + (d : ℝ) + localGapConst b Q w d + 1) ≤ C₀ :=
    hbounds_C₀.2.2.2.2.1
  obtain ⟨hk_nonrare, hint_span⟩ := mem_interiorWindowSet_iff.mp hk_int
  change (1 / 4 : ℝ) * (windowSpan S k m : ℝ) ≤ (wordSpan intSeg : ℝ) at hint_span
  have hVk_gt : C₀ * (L : ℝ) < (windowSpan S k m : ℝ) :=
    (mem_longWindowSet_iff.mp (mem_nonrareLongWindowSet_iff.mp hk_nonrare).1).2
  change C₀ * (L : ℝ) < (windowSpan S k m : ℝ) at hVk_gt
  have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hTp_nat : T_p.natAbs ≤ W ^ s := by
    have : (T_p.natAbs : ℤ) = T_p := Int.natAbs_of_nonneg (by omega)
    exact_mod_cast (this.symm ▸ hTp_le)
  have hden_p : μ_p.den ≤ A_nat * W ^ s := by
    have h1 := den_topState_le_mul hA_pos hTp_pos hPp_deg hTp_int
    rw [← lockedPrefixMu_def] at h1
    exact h1.trans ((Nat.mul_le_mul_left A.natAbs hTp_nat).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have hqb_le : (Nat.radicalPart b μ_p.den : ℝ) ≤ (A_nat : ℝ) * ((b : ℝ) ^ L) ^ s := by
    have h1 : Nat.radicalPart b μ_p.den ≤ μ_p.den :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero μ_p.den_nz) (Nat.radicalPart_dvd b μ_p.den)
    have h2 : μ_p.den ≤ A_nat * N ^ s :=
      hden_p.trans (Nat.mul_le_mul_left A_nat (Nat.pow_le_pow_left hWN s))
    have h3 : (Nat.radicalPart b μ_p.den : ℝ) ≤ (A_nat : ℝ) * (N : ℝ) ^ s := by
      exact_mod_cast h1.trans h2
    exact h3.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg N) (le_pow_logScale hb hN1) s) (Nat.cast_nonneg _))
  set t_p := prefixClearTarget b Q d w C₀ S N W p
  obtain ⟨hdvd_tp, htp_log⟩ := radicalPart_dvd_pow_log2 b μ_p.den
  have htp_le_clear : (t_p : ℝ) ≤ C_clear * (L : ℝ) := by
    have hqb_pos : (0 : ℝ) < (Nat.radicalPart b μ_p.den : ℝ) :=
      by exact_mod_cast Nat.radicalPart_pos b μ_p.den
    have hlog := htp_log.trans (Real.logb_le_logb_of_le (by norm_num) hqb_pos hqb_le)
    have hAnat_pos : (0 : ℝ) < (A_nat : ℝ) := by dsimp [A_nat]; positivity
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    rw [Real.logb_mul hAnat_pos.ne' (pow_pos (pow_pos hb_pos L) s).ne',
      Real.logb_pow, Real.logb_pow] at hlog
    have hAnat_nn : 0 ≤ Real.logb 2 (A_nat : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by dsimp [A_nat]; omega : 1 ≤ A_nat))
    have hlog2b_nn : 0 ≤ Real.logb 2 (b : ℝ) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (by omega : 1 ≤ b))
    dsimp [t_p, prefixClearTarget, C_clear]
    nlinarith
  have htp_lt_intSeg : (t_p : ℝ) < (wordSpan intSeg : ℝ) := by
    have := localGapConst_pos b Q w d
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have htp_le_intSeg : t_p ≤ wordSpan intSeg := Nat.le_of_lt (Nat.cast_lt.mp htp_lt_intSeg)
  have hintSeg_ne : intSeg ≠ [] := fun hemp ↦ by
    have htp_nn : (0 : ℝ) ≤ (t_p : ℝ) := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < (wordSpan intSeg : ℝ) := lt_of_le_of_lt htp_nn htp_lt_intSeg
    rw [hemp, wordSpan_nil, Nat.cast_zero] at hpos; exact lt_irrefl 0 hpos
  have hwalk_intSeg : IsInteriorWalk b μ_p intSeg := isInteriorWalk_interiorPrefix hintSeg_ne
  change p ++ rem = windowWord S k m at hcat
  have hrem_len : rem.length ≤ m := by
    have h := congrArg List.length hcat
    rw [List.length_append, length_windowWord] at h; omega
  rcases interiorPrefix_prefix_canonicalInteriorWalk hb μ_p hrem_len with ⟨extra, hextra⟩
  obtain ⟨hcw_eq, hpc_ext⟩ := spanSplit_eq_of_prefix (extra := extra) htp_le_intSeg
  have hcw_eq' : (spanSplit t_p intSeg).1 = cw := by
    dsimp [cw, canonClearWord]; rw [← hextra]; exact hcw_eq.symm
  have hpc_pref : pc <+: canonPostClear b Q d w C₀ S N W p := by
    refine ⟨extra, ?_⟩
    dsimp [pc, windowPostClear, canonPostClear]
    rw [← hextra, hpc_ext]
  have hcat_clear : cw ++ pc = intSeg := by
    rw [← hcw_eq']; exact spanSplit_append t_p intSeg
  set B_gap : ℝ := (d : ℝ) * (L : ℝ) + localGapConst b Q w d
  have hB_gap_nn : 0 ≤ B_gap := by
    dsimp [B_gap]; have := localGapConst_pos b Q w d; positivity
  have hintSeg_gaps : ∀ g ∈ intSeg, 1 ≤ g ∧ g ≤ Nat.floor B_gap := fun g hg ↦ by
    have hmem : g ∈ rem := by
      change g ∈ interiorPrefix b μ_p rem at hg
      rw [← interiorPrefix_append_postInteriorTail b μ_p rem]
      exact List.mem_append_left _ hg
    exact ⟨(hrem_gaps g hmem).1, Nat.le_floor (hrem_gaps g hmem).2⟩
  have hcw_span_le : (wordSpan cw : ℝ) ≤ (windowSpan S k m : ℝ) / 8 := by
    have hnat : wordSpan cw ≤ t_p + Nat.floor B_gap := by
      rw [← hcw_eq']; exact wordSpan_spanSplit_fst_le fun g hg ↦ (hintSeg_gaps g hg).2
    have hcast : (wordSpan cw : ℝ) ≤ (t_p : ℝ) + B_gap :=
      (by exact_mod_cast hnat : (wordSpan cw : ℝ) ≤ (t_p : ℝ) + (Nat.floor B_gap : ℝ)).trans
        (by linarith [Nat.floor_le hB_gap_nn])
    dsimp [B_gap] at hcast
    have hlg_L : localGapConst b Q w d ≤ localGapConst b Q w d * (L : ℝ) :=
      le_mul_of_one_le_right (localGapConst_pos b Q w d).le hL1R
    have hC0_L : 8 * (C_clear + (d : ℝ) + localGapConst b Q w d + 1) * (L : ℝ) ≤ C₀ * (L : ℝ) :=
      mul_le_mul_of_nonneg_right hC₀_clear (Nat.cast_nonneg L)
    linarith
  have hpc_span_ge : (windowSpan S k m : ℝ) / 8 ≤ (wordSpan pc : ℝ) := by
    have hsum : (wordSpan cw : ℝ) + (wordSpan pc : ℝ) = (wordSpan intSeg : ℝ) := by
      have h := congrArg wordSpan hcat_clear
      rw [wordSpan_append] at h; exact_mod_cast h
    linarith
  have hpc_len_pos : 1 ≤ pc.length := List.length_pos_iff.mpr fun hemp ↦ by
    rw [hemp, wordSpan_nil, Nat.cast_zero] at hpc_span_ge
    nlinarith
  have hpc_len_le : pc.length ≤ m := by
    have h1 := congrArg List.length hcat_clear
    have h2 := congrArg List.length (interiorPrefix_append_postInteriorTail b μ_p rem)
    rw [List.length_append] at h1 h2
    change intSeg.length + (postInteriorTail b μ_p rem).length = rem.length at h2
    omega
  have hwalk_pc : IsInteriorWalk b μ'_p pc :=
    ((isInteriorWalk_append_iff b μ_p cw pc).mp (hcat_clear ▸ hwalk_intSeg)).2
  have hcw_span_ge : t_p ≤ wordSpan cw := by
    rw [← hcw_eq']; exact le_wordSpan_spanSplit_fst htp_le_intSeg
  have hden_cleared : μ'_p.den = Nat.radicalCoprimePart b μ_p.den :=
    coprime_den_after_clearing b μ_p cw (dvd_trans hdvd_tp (Nat.pow_dvd_pow b hcw_span_ge))
  have hcop_p : Nat.Coprime μ'_p.den b := by
    rw [hden_cleared]; exact Nat.coprime_radicalCoprimePart b μ_p.den
  have hqp_pos : 1 ≤ μ'_p.den := Nat.one_le_iff_ne_zero.mpr μ'_p.den_nz
  obtain ⟨hDp_le, hqp_lt_2Dp⟩ := natDyadicFloor_le_and_lt_two_mul hqp_pos
  have hDp_pos : 1 ≤ D_p := by
    dsimp [D_p, clearedDenBand]; rw [natDyadicFloor_def]; exact Nat.one_le_two_pow
  have hDp_Ws : (D_p : ℝ) ≤ (A_nat : ℝ) * (W : ℝ) ^ s := by
    have hqp_le : μ'_p.den ≤ μ_p.den := by
      rw [hden_cleared]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero μ_p.den_nz) (Nat.radicalCoprimePart_dvd b μ_p.den)
    exact_mod_cast (hDp_le.trans (hqp_le.trans hden_p))
  have hℓD_le : (blockScale b D_p : ℝ) ≤ C_ell * (L : ℝ) := by
    have h1 := blockScale_le_mul_ceil_add hb hDp_pos hW1 hWN hDp_Ws
    rw [← logScale_def] at h1
    dsimp [C_ell]
    have hm := le_max_right 0 (Real.logb (b : ℝ) (4 * (A_nat : ℝ)))
    have hnn := le_max_left 0 (Real.logb (b : ℝ) (4 * (A_nat : ℝ)))
    nlinarith
  obtain ⟨hpow_gaps, hbz_le⟩ :=
    interior_walk_pow_mean_le_two_mul_den hb hcop_p hwalk_pc hpc_len_pos
  have hpc_gaps : ∀ g ∈ pc, 1 ≤ g ∧ g ≤ blockScale b D_p := fun g hg ↦
    ⟨(hintSeg_gaps g (hcat_clear ▸ List.mem_append_right _ hg)).1,
      le_blockScale_of_pow_lt_two_mul hb hDp_pos (hpow_gaps g hg) hqp_lt_2Dp⟩
  exact ⟨hcat_clear, hpc_pref, hpc_span_ge, hpc_len_pos, hpc_len_le, hwalk_pc, hcop_p,
    hDp_pos, ⟨Nat.log 2 μ'_p.den, natDyadicFloor_def _⟩, hDp_le, hqp_lt_2Dp, hℓD_le,
    hpc_gaps, hbz_le⟩

private theorem length_le_sum_map_of_pos {α : Type*} {l : List α} {f : α → ℕ}
    (hf : ∀ x ∈ l, 1 ≤ f x) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.map_cons, List.sum_cons]
    have ha := hf a List.mem_cons_self
    have hl := ih fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)
    omega

/-- Canonical cell and block-end carry-graph specification for every interior window
$k \in \mathrm{interiorWindowSet}$. -/
theorem interiorWindow_canonical_spec {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_top : 1 ≤ newtonCoeff w d) (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ))
    {S : Set ℕ} (hS_inf : S.Infinite) {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {C₀ δ₀ : ℝ}
    (hC₀ : minLongSpanConst b (Nat.radicalCoprimePart b Q_full) d w ≤ C₀)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4) :
    let Q := Nat.radicalCoprimePart b Q_full
    let C_ell : ℝ :=
      (triangularDim d : ℝ) +
        max 0 (Real.logb (b : ℝ) (4 * (((topNormFactor Q d w).natAbs + 1 : ℕ) : ℝ))) + 1
    ∃ N_can : ℕ, ∀ N ≥ N_can, ∀ W : ℕ, 1 ≤ W → W ≤ N → windowDensity S N W ≤ δ₀ →
      ∀ k ∈ interiorWindowSet b Q d w C₀ S N W,
        let L := logScale b N
        let m := windowWordLen b S N W
        let p := windowPrefix d b S N W k
        let D_p := clearedDenBand b Q d w C₀ S N W p
        let Z_k := windowZBand b Q d w C₀ S N W k
        p ∈ positiveWords m ((lockConst d + (d : ℝ) + 1) * (L : ℝ)) ∧
          1 ≤ D_p ∧ (∃ u : ℕ, D_p = 2 ^ u) ∧ (blockScale b D_p : ℝ) ≤ C_ell * (L : ℝ) ∧
          Nat.floor (C₀ / (16 * Real.sqrt δ₀)) ≤ Z_k ∧
          (∃ e < Nat.floor (C_ell * (L : ℝ)) + 1, Z_k = 2 ^ e) ∧
          (b : ℝ) ^ Z_k ≤ 4 * (D_p : ℝ) ∧
          (windowSpan S k m : ℝ) ≤
            16 * ∑ blk ∈ windowRetainedFinset b Q d w C₀ S N W k, (wordSpan blk.word : ℝ) ∧
          ∀ blk ∈ windowRetainedFinset b Q d w C₀ S N W k,
            let C_c := cellCarryGraph b Q d w C₀ S N W p blk.endIdx
            let x := pairEndPt b Q d w C₀ S N W (k, blk)
            blk ∈ greedyBlocks (3 * blockScale b D_p) (windowPostClear b Q d w C₀ S N W k) ∧
              blk.endIdx ∈ Finset.Icc 1 m ∧
              pairSourceOffset b Q d w C₀ S N W (k, blk) ≤ m ∧
              (∃ b_p ∈ greedyBlocks (3 * blockScale b D_p) (canonPostClear b Q d w C₀ S N W p),
                b_p.word = blk.word ∧ b_p.endIdx = blk.endIdx) ∧
              blk.word ∈ retainedBlockWordSet b D_p Z_k ∧
              3 * blockScale b D_p ≤ wordSpan blk.word ∧
              wordSpan blk.word ≤ 4 * blockScale b D_p ∧
              C_c.natDegree ≤ d ∧
              (∃ T_p : ℤ, 1 ≤ T_p ∧ T_p ≤ (W : ℤ) ^ triangularDim d ∧
                (T_p : ℚ) • C_c ∈ Polynomial.intValuedInt) ∧
              (∃ μ_start : ℚ, D_p ≤ μ_start.den ∧ μ_start.den < 2 * D_p ∧
                Nat.Coprime μ_start.den b ∧
                topState (topNormFactor Q d w) d C_c = stateWalk b μ_start blk.word ∧
                IsInteriorState b (topState (topNormFactor Q d w) d C_c)) ∧
              (N : ℝ) ≤ (x : ℝ) ∧
              (x : ℝ) ≤ (N + W : ℝ) + windowDispConst b Q w d * (L : ℝ) ^ 2 ∧
              x ≤ 3 * N ∧
              carrySeq b Q w S x = Rat.cast (C_c.eval (x : ℚ)) ∧
              ∃ k_x u_x : ℕ, x = supportEnum S k_x ∧
                IsInteriorWalk b (topState (topNormFactor Q d w) d C_c) (windowWord S k_x u_x) ∧
                interiorContReq d L ≤ (wordSpan (windowWord S k_x u_x) : ℝ) := by
  intro Q C_ell
  have hQ : 1 ≤ Q := Nat.succ_le_of_lt (Nat.radicalCoprimePart_pos b Q_full)
  obtain ⟨hA_pos, hA_cast⟩ := topNormFactor_pos_and_cast hQ hw_int hw_deg hw_top
  rcases windowPrefix_bounds hb hw_int hw_deg hw_pos hS_inf hQ_full hser hC₀ with ⟨N_pref, hN_pref⟩
  rcases lockedPrefixGraph_spec hb hw_int hw_deg hw_pos hS_inf hQ_full hser hC₀
    with ⟨N_lock, hN_lock⟩
  rcases supportEnum_le_three_mul_and_window_disp hb hw_int hw_deg hw_pos hS_inf hQ_full hser
    with ⟨N_disp, hN_disp⟩
  refine ⟨max b (max N_pref (max N_lock N_disp)),
    fun N hN W hW1 hWN hδ k hk_int ↦ ?_⟩
  have hNb : b ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ logScale b N := logScale_ge_of_pow_le hb (by simpa using hNb)
  have hL1R : (1 : ℝ) ≤ (logScale b N : ℝ) := by exact_mod_cast hL1
  have hNp : N_pref ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNl : N_lock ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hNd : N_disp ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  set L := logScale b N
  set m := windowWordLen b S N W
  set p := windowPrefix d b S N W k
  set rem := windowPostPrefix d b S N W k
  obtain ⟨hk_nonrare, _⟩ := mem_interiorWindowSet_iff.mp hk_int
  obtain ⟨hk_long, hp_nonrare⟩ := mem_nonrareLongWindowSet_iff.mp hk_nonrare
  obtain ⟨hk_win, hVk_gt⟩ := mem_longWindowSet_iff.mp hk_long
  change C₀ * (L : ℝ) < (windowSpan S k m : ℝ) at hVk_gt
  have hk_Ioc := (mem_windowIndexSet_iff hS_inf).mp hk_win
  obtain ⟨hcat, hp_word, _, _, _, hp_mem, _, hrem_gaps⟩ := hN_pref N hNp W hWN k hk_long
  obtain ⟨hPp_deg, hPp_eval_all, T_p, hTp_pos, hTp_le, hTp_int⟩ :=
    hN_lock N hNl W hWN p hp_nonrare
  have hPp_eval := hPp_eval_all k (mem_prefixOccSet_iff.mpr ⟨hk_long, rfl⟩)
  have hdisp_k := (hN_disp N hNd W hWN k hk_Ioc).1
  obtain ⟨hcat_clear, hpc_pref, hpc_span_ge, hpc_len_pos, hpc_len_le, hwalk_pc, hcop_p,
    hDp_pos, hDp_dyad, hDp_le, hqp_lt_2Dp, hℓD_le, hpc_gaps, hbz_le⟩ :=
    interiorWindow_clearing_props hb hQ hw_int hw_deg hw_top hC₀ hN1 hL1 hW1 hWN hk_int hcat
      hrem_gaps hPp_deg ⟨T_p, hTp_pos, hTp_le, hTp_int⟩
  set cw := canonClearWord b Q d w C₀ S N W p
  set pc := windowPostClear b Q d w C₀ S N W k
  set cpc := canonPostClear b Q d w C₀ S N W p
  set μ'_p := clearedPrefixMu b Q d w C₀ S N W p
  set D_p := clearedDenBand b Q d w C₀ S N W p
  set Z_k := windowZBand b Q d w C₀ S N W k
  set z_k : ℝ := (wordSpan pc : ℝ) / (pc.length : ℝ)
  have hbounds_C₀ := minLongSpanConst_bounds hC₀
  have hC₀_ge32 : 32 ≤ C₀ := hbounds_C₀.1
  have hC₀_ret := hbounds_C₀.2.2.2.2.2
  have hm_le : (m : ℝ) ≤ (L : ℝ) * Real.sqrt δ₀ := by
    have hfl : (m : ℝ) ≤ (L : ℝ) * Real.sqrt (windowDensity S N W) := by
      dsimp only [m, L]; rw [windowWordLen_def]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    exact hfl.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) (Nat.cast_nonneg L))
  have hsqrt_pos : 0 < Real.sqrt δ₀ := Real.sqrt_pos.mpr hδ₀_pos
  have hsqrt_half : Real.sqrt δ₀ ≤ 1 / 2 := by
    have h := Real.sqrt_le_sqrt hδ₀_le
    rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hpc_len_posR : (0 : ℝ) < (pc.length : ℝ) := by exact_mod_cast hpc_len_pos
  have hzk_ge : C₀ / (8 * Real.sqrt δ₀) ≤ z_k := by
    have hnum : C₀ * (L : ℝ) / 8 ≤ (wordSpan pc : ℝ) := by linarith
    have hden : (pc.length : ℝ) ≤ (L : ℝ) * Real.sqrt δ₀ :=
      (by exact_mod_cast hpc_len_le : (pc.length : ℝ) ≤ (m : ℝ)).trans hm_le
    calc
      C₀ / (8 * Real.sqrt δ₀)
        = (C₀ * (L : ℝ) / 8) / ((L : ℝ) * Real.sqrt δ₀) := by
            have hL_ne : (L : ℝ) ≠ 0 := by linarith
            field_simp [hL_ne, hsqrt_pos.ne']
      _ ≤ (wordSpan pc : ℝ) / (pc.length : ℝ) :=
          div_le_div₀ (by positivity) hnum hpc_len_posR hden
  have hzk_ge1 : 1 ≤ z_k := by
    have h8 : 8 ≤ C₀ / (8 * Real.sqrt δ₀) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  obtain ⟨hZk_le, hzk_lt⟩ := dyadicFloor_le_and_lt_two_mul hzk_ge1
  change (Z_k : ℝ) ≤ z_k at hZk_le
  change z_k < 2 * (Z_k : ℝ) at hzk_lt
  have hZmin_le : Nat.floor (C₀ / (16 * Real.sqrt δ₀)) ≤ Z_k := by
    have hdiv2 : C₀ / (16 * Real.sqrt δ₀) = (C₀ / (8 * Real.sqrt δ₀)) / 2 := by ring
    exact Nat.floor_le_of_le (by linarith)
  have hbZ_le : (b : ℝ) ^ Z_k ≤ 4 * (D_p : ℝ) :=
    pow_band_le_four_mul_dyadic hb hqp_lt_2Dp hZk_le hbz_le
  obtain ⟨hℓD_pos, h4D_pow⟩ := blockScale_pos_and_four_mul_le_pow hb hDp_pos
  have hex_exp : ∃ e < Nat.floor (C_ell * (L : ℝ)) + 1, Z_k = 2 ^ e := by
    set e := Nat.floor (Real.logb 2 z_k)
    have hZk_eq : Z_k = 2 ^ e := dyadicFloor_def _
    have hZk_le_ell : Z_k ≤ blockScale b D_p := by
      have hpowR : (b : ℝ) ^ Z_k ≤ (b : ℝ) ^ blockScale b D_p :=
        hbZ_le.trans (by exact_mod_cast h4D_pow)
      by_contra hgt
      linarith [pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < b) : (1 : ℝ) < (b : ℝ))
        (by omega : blockScale b D_p < Z_k)]
    have hell_fl : blockScale b D_p ≤ Nat.floor (C_ell * (L : ℝ)) := Nat.le_floor hℓD_le
    have he_lt : e < Z_k := by rw [hZk_eq]; exact Nat.lt_two_pow_self
    exact ⟨e, by omega, hZk_eq⟩
  have hloss :
      3 * (blockScale b D_p : ℝ) + (interiorContReq d L + 4 * (blockScale b D_p : ℝ)) ≤
        (wordSpan pc : ℝ) / 4 := by
    rw [interiorContReq_def]
    nlinarith
  have hZk_posR : (0 : ℝ) < (Z_k : ℝ) := by
    dsimp [Z_k, windowZBand]; rw [dyadicFloor_def]; positivity
  have hcover_list := span_le_sixteen_mul_sum_retainedBlocks hpc_len_pos hpc_gaps hZk_posR
    hZk_le (interiorContReq_nonneg d L) hloss hpc_span_ge
  have hcover_finset :
      (windowSpan S k m : ℝ) ≤
        16 * ∑ blk ∈ windowRetainedFinset b Q d w C₀ S N W k, (wordSpan blk.word : ℝ) := by
    classical
    have hnodup := nodup_retainedBlocks (blockScale b D_p) (interiorContReq d L) (Z_k : ℝ) pc
    rw [list_sum_map_eq_finset_sum hnodup] at hcover_list
    simpa [windowRetainedFinset, p, D_p, Z_k, pc, L] using hcover_list
  refine ⟨hp_mem, hDp_pos, hDp_dyad, hℓD_le, hZmin_le, hex_exp, hbZ_le, hcover_finset,
    fun blk hblk_fin ↦ ?_⟩
  have hblk_ret_mem :
      blk ∈ retainedBlocks (blockScale b D_p) (interiorContReq d L) (Z_k : ℝ) pc := by
    classical exact List.mem_toFinset.mp hblk_fin
  obtain ⟨hblk_greedy, hblk_ret⟩ := (mem_retainedBlocks_iff _ _ _ _ _).mp hblk_ret_mem
  have hw_word_set := word_mem_retainedBlockWordSet hpc_gaps hblk_ret_mem
  obtain ⟨_, h3_span, h4_span, _⟩ :=
    (mem_retainedBlockWordSet_iff b D_p Z_k blk.word).mp hw_word_set
  obtain ⟨_, hend_eq, hw_len_pos, hend_le_pc, hslice_pc, hrem_span, _⟩ :=
    mem_greedyBlocks_props hblk_greedy
  have hend_Icc : blk.endIdx ∈ Finset.Icc 1 m :=
    Finset.mem_Icc.mpr ⟨by omega, hend_le_pc.trans hpc_len_le⟩
  rcases hpc_pref with ⟨extra, hextra⟩
  have htake_cpc : cpc.take blk.endIdx = pc.take blk.endIdx := by
    rw [← hextra, List.take_append_of_le_length hend_le_pc]
  have hmatch_canon :
      ∃ b_p ∈ greedyBlocks (3 * blockScale b D_p) cpc,
        b_p.word = blk.word ∧ b_p.endIdx = blk.endIdx := by
    obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hblk_greedy
    obtain ⟨hle_g, hmatch_g⟩ :=
      greedyBlocks_prefix_match (target := 3 * blockScale b D_p) (by omega) (u := pc)
        (extra := extra)
    have hsub := hmatch_g r hr
    let b_p := (greedyBlocks (3 * blockScale b D_p) (pc ++ extra))[r]'(lt_of_lt_of_le hr hle_g)
    refine ⟨b_p, hextra ▸ List.getElem_mem _, ?_, ?_⟩
    · rw [← hr_eq]; exact hsub.1.symm
    · rw [← hr_eq]; exact hsub.2.2.symm
  have htake_pc_split : pc.take blk.endIdx = pc.take blk.startIdx ++ blk.word := by
    have hlen_pre : (pc.take blk.startIdx ++ blk.word).length = blk.endIdx := by
      rw [List.length_append, List.length_take_of_le (by omega)]; omega
    conv_lhs => rw [← hslice_pc]
    exact List.take_left' hlen_pre
  set C_c := cellCarryGraph b Q d w C₀ S N W p blk.endIdx
  set A := topNormFactor Q d w
  have hCc_deg : C_c.natDegree ≤ d :=
    natDegree_graphWalk_le b Q hw_deg hPp_deg _
  have hCc_int : (T_p : ℚ) • C_c ∈ Polynomial.intValuedInt :=
    intValuedInt_smul_graphWalk b Q hw_int hTp_int _
  let μ_start := stateWalk b μ'_p (pc.take blk.startIdx)
  have hμs_den : μ_start.den = μ'_p.den := coprime_den_preserved_walk hcop_p _
  have htop_Cc : topState A d C_c = stateWalk b μ_start blk.word := by
    dsimp [C_c, cellCarryGraph, μ_start, μ'_p, clearedPrefixMu]
    rw [topState_graphWalk (by omega : A ≠ 0) hA_cast hw_deg hPp_deg, ← lockedPrefixMu_def,
      htake_cpc, htake_pc_split, stateWalk_append, stateWalk_append]
  have hwalk_split := (isInteriorWalk_append_iff b μ'_p (pc.take blk.endIdx)
    (pc.drop blk.endIdx)).mp (by rwa [List.take_append_drop])
  have htop_eq_end : topState A d C_c = stateWalk b μ'_p (pc.take blk.endIdx) := by
    rw [htop_Cc, htake_pc_split, stateWalk_append]
  have hCc_int_state : IsInteriorState b (topState A d C_c) := by
    rw [htop_eq_end]; exact hwalk_split.1.stateWalk_end
  set j := pairSourceOffset b Q d w C₀ S N W (k, blk)
  set mid := cw ++ pc.take blk.endIdx
  set suf := pc.drop blk.endIdx
  set tail := postInteriorTail b (lockedPrefixMu b Q d w C₀ S N W p) rem
  have hfull_cat : p ++ mid ++ suf ++ tail = windowWord S k m := by
    have h1 : mid ++ suf = interiorPrefix b (lockedPrefixMu b Q d w C₀ S N W p) rem := by
      dsimp [mid, suf]; rw [List.append_assoc, List.take_append_drop]; exact hcat_clear
    have h2 : (mid ++ suf) ++ tail = rem := by
      rw [h1]; exact interiorPrefix_append_postInteriorTail _ _ _
    rw [List.append_assoc p mid suf, List.append_assoc p (mid ++ suf) tail, h2, hcat]
  have hmid_len : mid.length = cw.length + blk.endIdx := by
    dsimp [mid]; rw [List.length_append, List.length_take_of_le hend_le_pc]
  have hp_mid_len : (p ++ mid).length = j := by
    rw [List.length_append, hmid_len]; dsimp [j, pairSourceOffset, p, cw]; omega
  have hj_suf_le : j + suf.length ≤ m := by
    have h := congrArg List.length hfull_cat
    rw [List.length_append, List.length_append, hp_mid_len, length_windowWord] at h; omega
  have hj_le_m : j ≤ m := by omega
  have hp_mid_suf_eq : p ++ mid ++ suf = windowWord S k (j + suf.length) := by
    rw [← take_windowWord S k hj_suf_le, ← hfull_cat]
    exact (List.take_left' (by rw [List.length_append, hp_mid_len])).symm
  have hsplit_ju := (hp_mid_suf_eq.trans (windowWord_eq_append S k j suf.length)).symm
  obtain ⟨hpm_eq, hsuf_eq⟩ :=
    List.append_inj hsplit_ju ((length_windowWord S k j).trans hp_mid_len.symm)
  have hmid_eq : windowWord S (k + p.length) mid.length = mid := by
    have hj_eq : p.length + mid.length = j := by rw [← List.length_append, hp_mid_len]
    have h1 : windowWord S k p.length ++ windowWord S (k + p.length) mid.length = p ++ mid := by
      rw [← windowWord_eq_append, hj_eq]; exact hpm_eq
    exact (List.append_inj h1 (length_windowWord S k p.length)).2
  have hx_eq_mid :
      supportEnum S (k + p.length) + wordSpan (windowWord S (k + p.length) mid.length) =
        pairEndPt b Q d w C₀ S N W (k, blk) := by
    rw [supportEnum_add_wordSpan_windowWord hS_inf, hmid_len]
    dsimp [pairEndPt, pairSourceOffset, p, cw]
    rw [Nat.add_assoc, Nat.add_assoc]
  have hkp_carry :
      carrySeq b Q w S (supportEnum S (k + p.length)) =
        Rat.cast ((lockedPrefixGraph b Q d w C₀ S N W p).eval
          ((supportEnum S (k + p.length) : ℕ) : ℚ)) := by
    change windowWord S k p.length = p at hp_word
    have hspan_p : supportEnum S k + wordSpan p = supportEnum S (k + p.length) := by
      conv_lhs => rw [← hp_word]
      exact supportEnum_add_wordSpan_windowWord hS_inf k p.length
    rwa [hspan_p] at hPp_eval
  have hx_carry :
      carrySeq b Q w S (pairEndPt b Q d w C₀ S N W (k, blk)) =
        Rat.cast (C_c.eval ((pairEndPt b Q d w C₀ S N W (k, blk) : ℕ) : ℚ)) := by
    have hwalk_c :=
      carrySeq_eq_eval_graphWalk hb Q w (lockedPrefixGraph b Q d w C₀ S N W p) hS_inf
        (k + p.length) mid.length hkp_carry
    rw [hx_eq_mid, hmid_eq] at hwalk_c
    dsimp [C_c, cellCarryGraph]; dsimp [mid] at hwalk_c; rw [htake_cpc]; exact hwalk_c
  have hx_lo : (N : ℝ) ≤ (pairEndPt b Q d w C₀ S N W (k, blk) : ℝ) := by
    have hmono := (supportEnum_strictMono hS_inf).monotone (Nat.le_add_right k j)
    have hN_lt := hk_Ioc.1
    have hx_def : pairEndPt b Q d w C₀ S N W (k, blk) = supportEnum S (k + j) := by
      dsimp [pairEndPt, j, pairSourceOffset, p, cw]
    rw [hx_def]
    exact_mod_cast (by omega : N ≤ supportEnum S (k + j))
  obtain ⟨hx_3N, hx_disp⟩ := hdisp_k j hj_le_m
  refine ⟨hblk_greedy, hend_Icc, hj_le_m, hmatch_canon, hw_word_set, h3_span, h4_span,
    hCc_deg, ⟨T_p, hTp_pos, hTp_le, hCc_int⟩,
    ⟨μ_start, hμs_den ▸ hDp_le, hμs_den ▸ hqp_lt_2Dp, hμs_den ▸ hcop_p, htop_Cc, hCc_int_state⟩,
    hx_lo, hx_disp, hx_3N, hx_carry, k + j, suf.length, rfl, ?_, ?_⟩
  · rw [hsuf_eq, htop_eq_end]; exact hwalk_split.2
  · rw [hsuf_eq, ← hrem_span]; exact (isRetainedBlock_iff _ _ _).mp hblk_ret |>.1

/-- Source-map endpoint cardinality bound: each support endpoint in `Sub.image pairEndPt` has at
most $m + 1 \le 2 m$ preimages in any subcollection `Sub` of valid window-block pairs. -/
theorem card_subPairs_le_mul_endPts {b Q d N W : ℕ} {w : ℚ[X]} {C₀ : ℝ}
    {S : Set ℕ} (hS_inf : S.Infinite) (hm1 : 1 ≤ windowWordLen b S N W)
    {Sub : Finset (ℕ × BlockSegment)}
    (hSub : ∀ pair ∈ Sub,
      pair.2 ∈ greedyBlocks
        (3 * blockScale b (clearedDenBand b Q d w C₀ S N W (windowPrefix d b S N W pair.1)))
        (windowPostClear b Q d w C₀ S N W pair.1) ∧
      pairSourceOffset b Q d w C₀ S N W pair ≤ windowWordLen b S N W) :
    (Sub.card : ℝ) ≤
      2 * (windowWordLen b S N W : ℝ) *
        ((Sub.image (pairEndPt b Q d w C₀ S N W)).card : ℝ) := by
  set m := windowWordLen b S N W
  let src : ℕ × BlockSegment → ℕ × ℕ := fun pair ↦
    (pairEndPt b Q d w C₀ S N W pair, pairSourceOffset b Q d w C₀ S N W pair)
  let E := Sub.image (pairEndPt b Q d w C₀ S N W)
  have hmaps : ∀ pair ∈ Sub, src pair ∈ E ×ˢ Finset.range (m + 1) := fun pair hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hSub pair hp).2)⟩
  have hinj : Set.InjOn src (Sub : Set (ℕ × BlockSegment)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have h1 : p₁.1 + pairSourceOffset b Q d w C₀ S N W p₁ =
        p₂.1 + pairSourceOffset b Q d w C₀ S N W p₂ :=
      (supportEnum_strictMono hS_inf).injective (congrArg Prod.fst heq)
    have h2 : pairSourceOffset b Q d w C₀ S N W p₁ = pairSourceOffset b Q d w C₀ S N W p₂ :=
      congrArg Prod.snd heq
    have hk_eq : p₁.1 = p₂.1 := by omega
    rcases p₁ with ⟨k₁, b₁⟩
    rcases p₂ with ⟨k₂, b₂⟩
    dsimp only at hk_eq
    subst hk_eq
    dsimp [pairSourceOffset] at h2
    have hend_eq : b₁.endIdx = b₂.endIdx := by omega
    have hblk_eq := eq_of_mem_greedyBlocks_of_endIdx_eq (hSub (k₁, b₁) hp₁).1
      (hSub (k₁, b₂) hp₂).1 hend_eq
    exact Prod.ext rfl hblk_eq
  have hcard_nat : Sub.card ≤ E.card * (m + 1) := by
    have h := Finset.card_le_card_of_injOn src hmaps hinj
    rwa [Finset.card_product, Finset.card_range] at h
  have hcardR : (Sub.card : ℝ) ≤ (E.card : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
  have hm1R : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    push_cast; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) E.card]

end Papers.arxiv_2606_24972
