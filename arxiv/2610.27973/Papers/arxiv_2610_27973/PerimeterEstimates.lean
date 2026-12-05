module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Julin, Giampiero Palatucci, "A
   counterexample to the fractional Michael-Simon inequality", arXiv:2610.27973,
   https://arxiv.org/abs/2610.27973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27973.MaximizerGeometry

/-!
# Fractional and Classical Perimeter Growth Estimates for Radial Maximizers

This module formalizes under standard Lean axioms Step 1 of the proof of Theorem 2.1 in Julin
and Palatucci: construction of the explicit multi-layer competitor `starConfig N R`, the sharp
two-sided energy scaling `c_* N^s R^{n-s} ≤ P_s(A_{N,R}) ≤ C_* N^s R^{n-s}` across the concentric
annular family and its maximizers, and the resulting linear-in-`N` classical perimeter growth
`c_P N R^{n-1} ≤ P(A_{N,R}) ≤ n ω_n N R^{n-1}`.

## Main declarations

* `Papers.arxiv_2610_27973.starStep`, `Papers.arxiv_2610_27973.starConfig`,
  `Papers.arxiv_2610_27973.starConfig_mem_radialSimplex`: the equally spaced multi-layer
  competitor `r_i^* = R / 2 + i h` (`h = R / (2 (N - 1))`) in `radialSimplex N R`.
* `Papers.arxiv_2610_27973.exists_lower_bound_fractionalPerimeter_starConfig`: lower bound
  `c_* N^s R^{n-s} ≤ P_s(A(r^*))` for `2 ≤ n`, `0 < s < 1`, `4 ≤ N`, `Even N`, `0 < R`.
* `Papers.arxiv_2610_27973.exists_upper_bound_fractionalPerimeter_annularSet`: uniform upper
  bound `P_s(A(r)) ≤ C_* N^s R^{n-s}` for every `r ∈ radialSimplex N R` (`2 ≤ N`, `Even N`).
* `Papers.arxiv_2610_27973.exists_maximizer_fractional_and_classical_perimeter_bounds`: two-sided
  growth bounds on both the fractional perimeter and the classical perimeter of any maximizer
  representative `openSmoothRep r` (`4 ≤ N`, `Even N`, `0 < R`).

## Source correspondence

* `Julin-Palatucci_MS-fractional.tex`:
  * `\label{eq_en_growth}` (lines 352--366)
  * Competitor $A^*$ lower bound (lines 368--426)
  * `\label{ps-r-est-unif}` (lines 428--436)
  * `\label{eq_per-growth}` (lines 438--445)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27973

open Bornology Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Topology

section PerimeterEstimates

/-! ### Explicit Multi-Layer Competitor `starConfig N R` -/

/-- Radial grid spacing `h = R / (2 * (N - 1))` for the explicit multi-layer competitor. -/
def starStep (N : ℕ) (R : ℝ) : ℝ :=
  R / (2 * ((N : ℝ) - 1))

/-- Unfolding identity for `starStep`. -/
theorem starStep_def (N : ℕ) (R : ℝ) :
    starStep N R = R / (2 * ((N : ℝ) - 1)) :=
  rfl

/-- Explicit multi-layer radial configuration `r_i^* = R / 2 + i * h` (`0 ≤ i < N`). -/
def starConfig (N : ℕ) (R : ℝ) (i : Fin N) : ℝ :=
  R / 2 + (i.1 : ℝ) * starStep N R

/-- Unfolding identity for `starConfig`. -/
theorem starConfig_def (N : ℕ) (R : ℝ) :
    starConfig N R = fun i ↦ R / 2 + (i.1 : ℝ) * starStep N R :=
  rfl

@[simp]
theorem starConfig_apply (N : ℕ) (R : ℝ) (i : Fin N) :
    starConfig N R i = R / 2 + (i.1 : ℝ) * starStep N R :=
  rfl

/-- Positivity of `starStep N R` for `2 ≤ N` and `0 < R`. -/
theorem starStep_pos {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R) :
    0 < starStep N R := by
  rw [starStep_def]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos hR (by linarith)

/-- Nonnegativity of `starStep N R` for `2 ≤ N` and `0 ≤ R`. -/
theorem starStep_nonneg {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ starStep N R := by
  rw [starStep_def]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_nonneg hR (by linarith)

private theorem starStep_ge_div_two_mul {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 ≤ R) :
    R / (2 * (N : ℝ)) ≤ starStep N R := by
  rw [starStep_def]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_le_div_of_nonneg_left hR (by linarith) (by linarith)

/-- For `2 ≤ N` and `0 ≤ R`, `starConfig N R` belongs to `radialSimplex N R`. -/
theorem starConfig_mem_radialSimplex {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 ≤ R) :
    starConfig N R ∈ radialSimplex N R := by
  have hh0 : 0 ≤ starStep N R := starStep_nonneg hN hR
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun hNpos ↦ ?_⟩
  · simp only [starConfig_apply]
    exact add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) hh0)
  · simp only [starConfig_apply]
    have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
    exact add_le_add_right (mul_le_mul_of_nonneg_right hij' hh0) _
  · simp only [starConfig_apply, starStep_def]
    have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hne : (N : ℝ) - 1 ≠ 0 := by linarith
    rw [hsub]
    field_simp [hne]
    ring

/-! ### Fractional Perimeter Lower Bound for `starConfig N R` -/

section CompetitorLowerBound

variable {n : ℕ}

private theorem nontrivial_euclid_est (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
  simp at this

private theorem unitBall_volumeReal_pos :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := ⟨0, by simp⟩
  have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isOpen_ball.measure_pos volume hne
  exact ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne

private def starInnerShell {N : ℕ} (R : ℝ) (k : Fin (N / 2 - 1)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  let h := starStep N R
  let q := R / 2 + 2 * (k.1 : ℝ) * h
  Metric.ball 0 (q + 3 * h / 4) \ Metric.closedBall 0 (q + h / 4)

private theorem starInnerShell_subset_annularSet {N : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    {R : ℝ} (hR : 0 < R) (k : Fin (N / 2 - 1)) :
    starInnerShell (n := n) R k ⊆ annularSet (n := n) (starConfig N R) := by
  have h2div : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even hEven
  have hh : 0 < starStep N R := starStep_pos (by omega) hR
  intro x hx
  simp only [starInnerShell, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
    not_le] at hx
  refine mem_annularSet_iff.mpr ⟨⟨k.1, by omega⟩, ?_, ?_⟩
  · simp only [starConfig_apply, Nat.cast_mul, Nat.cast_ofNat]
    linarith [hx.2]
  · simp only [starConfig_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith [hx.1]

private theorem starInnerShell_pairwise_disjoint {N : ℕ} {R : ℝ} (hR : 0 < R) (hN : 4 ≤ N) :
    Pairwise (Function.onFun Disjoint (starInnerShell (n := n) (N := N) R)) := by
  have hh : 0 < starStep N R := starStep_pos (by omega) hR
  suffices hlt : ∀ k₁ k₂ : Fin (N / 2 - 1), k₁.1 < k₂.1 →
      Disjoint (starInnerShell (n := n) R k₁) (starInnerShell (n := n) R k₂) by
    intro k₁ k₂ hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h12 | h21
    · exact hlt k₁ k₂ h12
    · exact (hlt k₂ k₁ h21).symm
  intro k₁ k₂ h12
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [starInnerShell, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
    not_le] at hx1 hx2
  have hk_le : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast h12
  linarith [hx1.1, hx2.2, mul_le_mul_of_nonneg_right hk_le hh.le]

private theorem volumeReal_starInnerShell_ge (hn : 2 ≤ n) {N : ℕ} (hN : 4 ≤ N)
    {R : ℝ} (hR : 0 < R) (k : Fin (N / 2 - 1)) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ) ^ n *
        R ^ (n - 1) * starStep N R ≤
      volume.real (starInnerShell (n := n) R k) := by
  let E := EuclideanSpace ℝ (Fin n)
  let h := starStep N R
  let q := R / 2 + 2 * (k.1 : ℝ) * h
  let a := q + h / 4
  let b := q + 3 * h / 4
  have hh : 0 < h := starStep_pos (by omega) hR
  have hq : R / 2 ≤ q := by
    dsimp [q]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k.1)) hh.le]
  have ha_ge : R / 2 ≤ a := by dsimp [a]; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hR) ha_ge
  have hab : a < b := by dsimp [a, b]; linarith
  have hsub : Metric.closedBall (0 : E) a ⊆ Metric.ball (0 : E) b :=
    Metric.closedBall_subset_ball hab
  have hvol_eq : volume.real (starInnerShell (n := n) R k) =
      volume.real (Metric.ball (0 : E) 1) * (b ^ n - a ^ n) := by
    change volume.real (Metric.ball (0 : E) b \ Metric.closedBall 0 a) = _
    rw [measureReal_sdiff hsub measurableSet_closedBall measure_ball_lt_top.ne]
    have hcl_real : volume.real (Metric.closedBall (0 : E) a) =
        a ^ n * volume.real (Metric.ball (0 : E) 1) := by
      rw [Measure.real, (volume : Measure E).addHaar_closedBall 0 ha_pos.le,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg ha_pos.le n)]
      rfl
    rw [hcl_real, volume_real_ball_of_nonneg (by omega) (ha_pos.trans hab).le]
    ring
  have hdiff : (h / 2) * (R / 2) ^ (n - 1) ≤ b ^ n - a ^ n := by
    have hgeom : (b - a) * ∑ m ∈ Finset.range n, b ^ m * a ^ (n - 1 - m) = b ^ n - a ^ n := by
      rw [mul_comm]
      exact geom_sum₂_mul b a n
    have hsum_ge : a ^ (n - 1) ≤ ∑ m ∈ Finset.range n, b ^ m * a ^ (n - 1 - m) := by
      have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      calc
        a ^ (n - 1) = b ^ 0 * a ^ (n - 1 - 0) := by simp
        _ ≤ ∑ m ∈ Finset.range n, b ^ m * a ^ (n - 1 - m) :=
          Finset.single_le_sum (f := fun m ↦ b ^ m * a ^ (n - 1 - m))
            (fun m _ ↦ by positivity) h0
    have hba : b - a = h / 2 := by dsimp [a, b]; ring
    calc
      (h / 2) * (R / 2) ^ (n - 1)
        ≤ (b - a) * a ^ (n - 1) := by
          rw [hba]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hR).le ha_ge _) (by linarith)
      _ ≤ (b - a) * ∑ m ∈ Finset.range n, b ^ m * a ^ (n - 1 - m) :=
          mul_le_mul_of_nonneg_left hsum_ge (by linarith)
      _ = b ^ n - a ^ n := hgeom
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [hvol_eq]
  have hω : 0 ≤ volume.real (Metric.ball (0 : E) 1) := measureReal_nonneg
  calc
    volume.real (Metric.ball (0 : E) 1) / (2 : ℝ) ^ n * R ^ (n - 1) * h
      = volume.real (Metric.ball (0 : E) 1) * ((h / 2) * (R / 2) ^ (n - 1)) := by
        rw [div_pow, ← hpow2]
        field_simp
    _ ≤ volume.real (Metric.ball (0 : E) 1) * (b ^ n - a ^ n) :=
        mul_le_mul_of_nonneg_left hdiff hω

private def starGapBall (N : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  let h := starStep N R
  Metric.ball (x + (h / ‖x‖) • x) (h / 10)

private theorem starGapBall_subset_compl_and_dist {N : ℕ} (hN : 4 ≤ N) (hEven : Even N)
    {R : ℝ} (hR : 0 < R) (k : Fin (N / 2 - 1)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ starInnerShell (n := n) R k) :
    starGapBall (n := n) N R x ⊆ (annularSet (n := n) (starConfig N R))ᶜ ∧
      ∀ y ∈ starGapBall (n := n) N R x, ‖y - x‖ ≤ 2 * starStep N R := by
  have h2div : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even hEven
  let h := starStep N R
  let q := R / 2 + 2 * (k.1 : ℝ) * h
  have hh : 0 < h := starStep_pos (by omega) hR
  simp only [starInnerShell, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff,
    not_le] at hx
  change ‖x‖ < q + 3 * h / 4 ∧ q + h / 4 < ‖x‖ at hx
  have hq : R / 2 ≤ q := by
    dsimp [q]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k.1)) hh.le]
  have hx_pos : 0 < ‖x‖ := by linarith [hx.2, half_pos hR]
  let c : EuclideanSpace ℝ (Fin n) := x + (h / ‖x‖) • x
  have hc_sub : c - x = (h / ‖x‖) • x := by dsimp [c]; abel
  have hc_sub_norm : ‖c - x‖ = h := by
    rw [hc_sub, norm_smul, Real.norm_of_nonneg (div_nonneg hh.le hx_pos.le),
      div_mul_cancel₀ _ hx_pos.ne']
  have hc_norm : ‖c‖ = ‖x‖ + h := by
    have hc_eq : c = (1 + h / ‖x‖) • x := by
      dsimp [c]
      rw [add_smul, one_smul]
    rw [hc_eq, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hx_pos.ne']
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · change y ∈ Metric.ball c (h / 10) at hy
    rw [mem_ball_iff_norm] at hy
    have hy_lo : q + h < ‖y‖ := by
      have htri : ‖c‖ ≤ ‖y‖ + ‖y - c‖ := by
        simpa [norm_sub_rev] using norm_add_le y (c - y)
      linarith [hx.2, hc_norm, hy]
    have hy_hi : ‖y‖ < q + 2 * h := by
      have htri : ‖y‖ ≤ ‖c‖ + ‖y - c‖ := by
        simpa using norm_add_le c (y - c)
      linarith [hx.1, hc_norm, hy]
    dsimp [q, h] at hy_lo hy_hi
    intro hyA
    rcases mem_annularSet_iff.mp hyA with ⟨j, hj1, hj2⟩
    simp only [starConfig_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      at hj1 hj2
    by_cases hjk : j.1 ≤ k.1
    · have hjk' : (j.1 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_le.mpr hjk
      linarith [mul_le_mul_of_nonneg_right hjk' hh.le]
    · have hkj : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (show k.1 + 1 ≤ j.1 by omega)
      linarith [mul_le_mul_of_nonneg_right hkj hh.le]
  · change y ∈ Metric.ball c (h / 10) at hy
    rw [mem_ball_iff_norm] at hy
    have htri : ‖y - x‖ ≤ ‖y - c‖ + ‖c - x‖ := by
      simpa using norm_add_le (y - c) (c - x)
    linarith [hc_sub_norm, hy]

private theorem volume_starGapBall_eq (hn : 1 ≤ n) {N : ℕ} (hN : 4 ≤ N) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin n)) :
    volume (starGapBall (n := n) N R x) =
      ENNReal.ofReal ((starStep N R / 10) ^ n *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have := nontrivial_euclid_est hn
  have hh : 0 < starStep N R := starStep_pos (by omega) hR
  change volume (Metric.ball (x + (starStep N R / ‖x‖) • x) (starStep N R / 10)) = _
  rw [(volume : Measure E).addHaar_ball (x + (starStep N R / ‖x‖) • x) (by linarith),
    finrank_euclideanSpace_fin,
    ← ofReal_measureReal measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul (pow_nonneg (by linarith) n)]

/-- Explicit fractional perimeter lower bound for `starConfig N R`: there exists `c_* > 0`
depending only on `n` and `s` such that `c_* N^s R^{n-s} ≤ P_s(A(r^*))` for all `4 ≤ N` even
and `0 < R`. -/
theorem exists_lower_bound_fractionalPerimeter_starConfig (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {N : ℕ}, 4 ≤ N → Even N → ∀ {R : ℝ}, 0 < R →
      c * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) ≤
        (MeasureTheory.nonlocalInteraction s
          (annularSet (n := n) (starConfig N R))
          (annularSet (starConfig N R))ᶜ).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  let ω : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω := unitBall_volumeReal_pos
  let α : ℝ := (n : ℝ) + s
  have hα_pos : 0 < α := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let c : ℝ :=
    (1 / 4) * (2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) * (2 : ℝ) ^ (-(1 - s))
  refine ⟨c, by dsimp [c]; positivity, fun {N} hN hEven {R} hR ↦ ?_⟩
  let h := starStep N R
  let r := starConfig N R
  have hh : 0 < h := starStep_pos (by omega) hR
  have hr_mem : r ∈ radialSimplex N R := starConfig_mem_radialSimplex (by omega) hR.le
  let M := N / 2 - 1
  let vGap : ℝ := (h / 10) ^ n * ω
  have hvGap_pos : 0 < vGap := by dsimp [vGap]; positivity
  let kConst : ℝ≥0∞ := (ENNReal.ofReal (2 * h))⁻¹ ^ α
  have hinner_shell : ∀ k : Fin M,
      kConst * ENNReal.ofReal vGap * volume (starInnerShell (n := n) R k) ≤
        ∫⁻ x in starInnerShell (n := n) R k,
          ∫⁻ y in (annularSet (n := n) r)ᶜ, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ α := by
    intro k
    have hpt : ∀ x ∈ starInnerShell (n := n) R k,
        kConst * ENNReal.ofReal vGap ≤
          ∫⁻ y in (annularSet (n := n) r)ᶜ, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ α := by
      intro x hx
      obtain ⟨hY_sub, hY_dist⟩ := starGapBall_subset_compl_and_dist hN hEven hR k hx
      have hker_le : ∀ y ∈ starGapBall (n := n) N R x,
          kConst ≤ (ENNReal.ofReal ‖y - x‖)⁻¹ ^ α := by
        intro y hy
        dsimp [kConst]
        refine ENNReal.rpow_le_rpow ?_ hα_pos.le
        rw [ENNReal.inv_le_inv]
        exact ENNReal.ofReal_le_ofReal (hY_dist y hy)
      calc
        kConst * ENNReal.ofReal vGap
          = kConst * volume (starGapBall (n := n) N R x) := by
            rw [volume_starGapBall_eq (by omega) hN hR x]
        _ = ∫⁻ _ in starGapBall (n := n) N R x, kConst := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ y in starGapBall (n := n) N R x, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ α :=
            setLIntegral_mono' measurableSet_ball hker_le
        _ ≤ ∫⁻ y in (annularSet (n := n) r)ᶜ, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ α :=
            lintegral_mono_set hY_sub
    calc
      kConst * ENNReal.ofReal vGap * volume (starInnerShell (n := n) R k)
        = ∫⁻ _ in starInnerShell (n := n) R k, kConst * ENNReal.ofReal vGap := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in starInnerShell (n := n) R k,
            ∫⁻ y in (annularSet (n := n) r)ᶜ, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ α :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_closedBall) hpt
  have hsum_le :
      (∑ k : Fin M, kConst * ENNReal.ofReal vGap * volume (starInnerShell (n := n) R k)) ≤
        MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ := by
    rw [MeasureTheory.nonlocalInteraction_comm, MeasureTheory.nonlocalInteraction_def,
      finrank_euclideanSpace_fin]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)) : Set (Fin M))
        (starInnerShell (n := n) R) :=
      fun _ _ _ _ hne ↦ starInnerShell_pairwise_disjoint hR hN hne
    have hmeas : ∀ k ∈ (Finset.univ : Finset (Fin M)),
        MeasurableSet (starInnerShell (n := n) R k) :=
      fun _ _ ↦ measurableSet_ball.diff measurableSet_closedBall
    have hunion_sub : (⋃ k ∈ (Finset.univ : Finset (Fin M)), starInnerShell (n := n) R k) ⊆
        annularSet (n := n) r := by
      intro x hx
      rcases mem_iUnion₂.mp hx with ⟨k, _, hxk⟩
      exact starInnerShell_subset_annularSet hN hEven hR k hxk
    calc
      (∑ k : Fin M, kConst * ENNReal.ofReal vGap * volume (starInnerShell (n := n) R k))
        ≤ ∑ k ∈ (Finset.univ : Finset (Fin M)),
            ∫⁻ x in starInnerShell (n := n) R k,
              ∫⁻ y in (annularSet (n := n) r)ᶜ, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ α :=
          Finset.sum_le_sum fun k _ ↦ hinner_shell k
      _ = ∫⁻ x in (⋃ k ∈ (Finset.univ : Finset (Fin M)), starInnerShell (n := n) R k),
            ∫⁻ y in (annularSet (n := n) r)ᶜ, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ α :=
          (lintegral_biUnion_finset hdisj hmeas _).symm
      _ ≤ ∫⁻ x in annularSet (n := n) r,
            ∫⁻ y in (annularSet (n := n) r)ᶜ, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ α :=
          lintegral_mono_set hunion_sub
  have hE_lt_top :
      MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ < ⊤ :=
    MeasureTheory.nonlocalInteraction_compl_lt_top_of_perimeter_lt_top
      (by rw [finrank_euclideanSpace_fin]; exact hn) hs0 hs1
      (measurableSet_annularSet r).nullMeasurableSet
      (perimeter_annularSet_lt_top (by omega) hEven hR.le hr_mem)
  have hsum_ne_top :
      (∑ k : Fin M, kConst * ENNReal.ofReal vGap * volume (starInnerShell (n := n) R k)) ≠ ⊤ :=
    (hsum_le.trans_lt hE_lt_top).ne
  have hreal_sum :
      (∑ k : Fin M,
        ((2 * h)⁻¹ ^ α * vGap * volume.real (starInnerShell (n := n) R k))) ≤
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal := by
    have hbd := ENNReal.toReal_mono hE_lt_top.ne hsum_le
    rw [ENNReal.toReal_sum fun k _ ↦ by
      refine ne_top_of_le_ne_top hsum_ne_top ?_
      exact Finset.single_le_sum
        (f := fun k : Fin M ↦ kConst * ENNReal.ofReal vGap * volume (starInnerShell (n := n) R k))
        (fun _ _ ↦ bot_le) (Finset.mem_univ k)] at hbd
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hbd
    have hvol_fin : volume (starInnerShell (n := n) R k) ≠ ⊤ :=
      measure_ne_top_of_subset
        ((starInnerShell_subset_annularSet hN hEven hR k).trans (annularSet_subset_ball hr_mem))
        measure_ball_lt_top.ne
    have hk_eq : kConst.toReal = (2 * h)⁻¹ ^ α := by
      dsimp [kConst]
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hk_eq, ENNReal.toReal_ofReal hvGap_pos.le,
      ← measureReal_def]
  have hshell_term : ∀ k : Fin M,
      (2 * h)⁻¹ ^ α * vGap * (ω / (2 : ℝ) ^ n * R ^ (n - 1) * h) ≤
        (2 * h)⁻¹ ^ α * vGap * volume.real (starInnerShell (n := n) R k) := by
    intro k
    exact mul_le_mul_of_nonneg_left (volumeReal_starInnerShell_ge hn hN hR k) (by positivity)
  have hM_ge : (N : ℝ) / 4 ≤ (M : ℝ) := by
    have h2div : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even hEven
    have hM2 : 2 * M + 2 = N := by dsimp [M]; omega
    have hM2' : 2 * (M : ℝ) + 2 = (N : ℝ) := by exact_mod_cast hM2
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hh_pow : (2 * h)⁻¹ ^ α * vGap * (ω / (2 : ℝ) ^ n * R ^ (n - 1) * h) =
      (2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) * R ^ (n - 1) * h ^ (1 - s) := by
    have h1 : (2 * h)⁻¹ ^ α = (2 : ℝ) ^ (-α) * h ^ (-α) := by
      rw [mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_neg_one, ← Real.rpow_mul hh.le]
      simp
    have h2 : (h / 10) ^ n = ((10 : ℝ)⁻¹ ^ n) * h ^ (n : ℝ) := by
      rw [div_eq_mul_inv, mul_pow, mul_comm, Real.rpow_natCast]
    have h3 : h ^ (-α) * h ^ (n : ℝ) * h = h ^ (1 - s) := by
      rw [show h ^ (-α) * h ^ (n : ℝ) * h = h ^ (-α) * h ^ (n : ℝ) * h ^ (1 : ℝ) by
            rw [Real.rpow_one],
        ← Real.rpow_add hh, ← Real.rpow_add hh]
      congr 1
      dsimp [α]
      ring
    dsimp [vGap]
    rw [h1, h2]
    calc
      (2 : ℝ) ^ (-α) * h ^ (-α) * (((10 : ℝ)⁻¹ ^ n) * h ^ (n : ℝ) * ω) *
          (ω / (2 : ℝ) ^ n * R ^ (n - 1) * h)
        = (2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) * R ^ (n - 1) *
            (h ^ (-α) * h ^ (n : ℝ) * h) := by ring
      _ = (2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) * R ^ (n - 1) *
            h ^ (1 - s) := by rw [h3]
  have hh_ge : (R / (2 * (N : ℝ))) ^ (1 - s) ≤ h ^ (1 - s) :=
    Real.rpow_le_rpow (by positivity) (starStep_ge_div_two_mul (by omega) hR.le) (by linarith)
  have hNR_eq :
      ((N : ℝ) / 4) * ((2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) *
        R ^ (n - 1) * (R / (2 * (N : ℝ))) ^ (1 - s)) =
      c * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hbase : (R / (2 * (N : ℝ))) ^ (1 - s) =
        R ^ (1 - s) * (2 : ℝ) ^ (-(1 - s)) * (N : ℝ) ^ (-(1 - s)) := by
      rw [div_eq_mul_inv, mul_inv, Real.mul_rpow hR.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_neg_one, ← Real.rpow_mul hNpos.le]
      simp [mul_assoc]
    have hN_pow : (N : ℝ) * (N : ℝ) ^ (-(1 - s)) = (N : ℝ) ^ s := by
      rw [show (N : ℝ) * (N : ℝ) ^ (-(1 - s)) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 - s)) by
            rw [Real.rpow_one],
        ← Real.rpow_add hNpos]
      congr 1
      ring
    have hR_pow : R ^ (n - 1) * R ^ (1 - s) = R ^ ((n : ℝ) - s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR, Nat.cast_sub (by omega), Nat.cast_one]
      congr 1
      ring
    rw [hbase]
    dsimp [c]
    calc
      ((N : ℝ) / 4) * ((2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) *
          R ^ (n - 1) * (R ^ (1 - s) * (2 : ℝ) ^ (-(1 - s)) * (N : ℝ) ^ (-(1 - s))))
        = ((1 / 4) * (2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) *
            (2 : ℝ) ^ (-(1 - s))) * ((N : ℝ) * (N : ℝ) ^ (-(1 - s))) *
            (R ^ (n - 1) * R ^ (1 - s)) := by ring
      _ = ((1 / 4) * (2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) *
            (2 : ℝ) ^ (-(1 - s))) * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) := by
          rw [hN_pow, hR_pow]
  calc
    c * (N : ℝ) ^ s * R ^ ((n : ℝ) - s)
      = ((N : ℝ) / 4) * ((2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) *
          R ^ (n - 1) * (R / (2 * (N : ℝ))) ^ (1 - s)) := hNR_eq.symm
    _ ≤ (M : ℝ) * ((2 : ℝ) ^ (-α) * ((10 : ℝ)⁻¹ ^ n) * ω * (ω / (2 : ℝ) ^ n) *
          R ^ (n - 1) * h ^ (1 - s)) := by
        refine mul_le_mul hM_ge ?_ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hh_ge (by positivity)
    _ = ∑ _ : Fin M, ((2 * h)⁻¹ ^ α * vGap * (ω / (2 : ℝ) ^ n * R ^ (n - 1) * h)) := by
        rw [← hh_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ k : Fin M, ((2 * h)⁻¹ ^ α * vGap * volume.real (starInnerShell (n := n) R k)) :=
        Finset.sum_le_sum fun k _ ↦ hshell_term k
    _ ≤ (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal :=
        hreal_sum

/-! ### Uniform Fractional Perimeter Upper Bound Across `radialSimplex N R` -/

private theorem toReal_nonlocalInteraction_annularSet_le_const_mul_perimeter_rpow
    (hn : 2 ≤ n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hEven : Even N)
    {R : ℝ} (hR : 0 < R) {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal ≤
      (MeasureTheory.bvGagliardoConst n s / 2 *
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 - s)) *
        R ^ ((n : ℝ) * (1 - s)) *
        (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal ^ s := by
  let E := EuclideanSpace ℝ (Fin n)
  let ω : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hvol_lt : volume (annularSet (n := n) r) < ⊤ :=
    (measure_mono (annularSet_subset_ball hr)).trans_lt measure_ball_lt_top
  have hper_lt : TauCeti.perimeter volume ⊤ (annularSet (n := n) r) < ⊤ :=
    perimeter_annularSet_lt_top (by omega) hEven hR.le hr
  have hinterp := toReal_fractionalPerimeter_le_volume_rpow_mul_perimeter_rpow
    (by omega : 1 ≤ n) hs0 hs1 (measurableSet_annularSet r).nullMeasurableSet hvol_lt hper_lt
  have hvol_le : volume.real (annularSet (n := n) r) ≤ ω * R ^ n := by
    calc
      volume.real (annularSet (n := n) r)
        ≤ volume.real (Metric.ball (0 : E) R) :=
          measureReal_mono (annularSet_subset_ball hr) measure_ball_lt_top.ne
      _ = ω * R ^ n := by
          rw [volume_real_ball_of_nonneg (by omega) hR.le, mul_comm]
  have hvol_rpow : (volume.real (annularSet (n := n) r)) ^ (1 - s) ≤
      ω ^ (1 - s) * R ^ ((n : ℝ) * (1 - s)) := by
    calc
      (volume.real (annularSet (n := n) r)) ^ (1 - s)
        ≤ (ω * R ^ n) ^ (1 - s) :=
          Real.rpow_le_rpow measureReal_nonneg hvol_le (by linarith)
      _ = ω ^ (1 - s) * (R ^ (n : ℝ)) ^ (1 - s) := by
          rw [Real.mul_rpow measureReal_nonneg (pow_nonneg hR.le _), Real.rpow_natCast]
      _ = ω ^ (1 - s) * R ^ ((n : ℝ) * (1 - s)) := by
          rw [← Real.rpow_mul hR.le]
  calc
    (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal
      ≤ MeasureTheory.bvGagliardoConst n s / 2 *
          (volume.real (annularSet (n := n) r)) ^ (1 - s) *
          (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal ^ s := hinterp
    _ ≤ MeasureTheory.bvGagliardoConst n s / 2 *
          (ω ^ (1 - s) * R ^ ((n : ℝ) * (1 - s))) *
          (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal ^ s := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        exact mul_le_mul_of_nonneg_left hvol_rpow
          (half_pos (MeasureTheory.bvGagliardoConst_pos (by omega : 1 ≤ n) hs0 hs1)).le
    _ = (MeasureTheory.bvGagliardoConst n s / 2 * ω ^ (1 - s)) *
          R ^ ((n : ℝ) * (1 - s)) *
          (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal ^ s := by
        ring

/-- Uniform fractional perimeter upper bound across `radialSimplex N R`: there exists `C_* > 0`
depending only on `n` and `s` such that `P_s(A(r)) ≤ C_* N^s R^{n-s}` for every
`r ∈ radialSimplex N R` (`2 ≤ n`, `0 < s < 1`, `2 ≤ N`, `Even N`, `0 < R`). -/
theorem exists_upper_bound_fractionalPerimeter_annularSet (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → Even N → ∀ {R : ℝ}, 0 < R →
      ∀ {r : Fin N → ℝ}, r ∈ radialSimplex N R →
      (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal ≤
        C * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ω : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω := unitBall_volumeReal_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let C : ℝ := (MeasureTheory.bvGagliardoConst n s / 2 * ω ^ (1 - s)) * ((n : ℝ) * ω) ^ s
  refine ⟨C, ?_, fun {N} _hN hEven {R} hR {r} hr ↦ ?_⟩
  · have hbg := MeasureTheory.bvGagliardoConst_pos (by omega : 1 ≤ n) hs0 hs1
    dsimp [C]
    positivity
  · have hper_le := toReal_perimeter_annularSet_le (by omega : 1 ≤ n) hEven hR.le hr
    have hper_rpow :
        (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal ^ s ≤
          ((n : ℝ) * ω) ^ s * (N : ℝ) ^ s * R ^ (((n - 1 : ℕ) : ℝ) * s) := by
      calc
        (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal ^ s
          ≤ ((n : ℝ) * ω * (N : ℝ) * R ^ (n - 1)) ^ s :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg hper_le hs0.le
        _ = ((n : ℝ) * ω * (N : ℝ)) ^ s * (R ^ ((n - 1 : ℕ) : ℝ)) ^ s := by
            rw [Real.mul_rpow (by positivity) (pow_nonneg hR.le _), Real.rpow_natCast]
        _ = ((n : ℝ) * ω) ^ s * (N : ℝ) ^ s * R ^ (((n - 1 : ℕ) : ℝ) * s) := by
            rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg N), ← Real.rpow_mul hR.le]
    have hR_pow :
        R ^ ((n : ℝ) * (1 - s)) * R ^ (((n - 1 : ℕ) : ℝ) * s) = R ^ ((n : ℝ) - s) := by
      rw [← Real.rpow_add hR, Nat.cast_sub (by omega), Nat.cast_one]
      congr 1
      ring
    calc
      (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal
        ≤ (MeasureTheory.bvGagliardoConst n s / 2 * ω ^ (1 - s)) *
            R ^ ((n : ℝ) * (1 - s)) *
            (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal ^ s :=
          toReal_nonlocalInteraction_annularSet_le_const_mul_perimeter_rpow hn hs0 hs1 hEven hR hr
      _ ≤ (MeasureTheory.bvGagliardoConst n s / 2 * ω ^ (1 - s)) *
            R ^ ((n : ℝ) * (1 - s)) *
            (((n : ℝ) * ω) ^ s * (N : ℝ) ^ s * R ^ (((n - 1 : ℕ) : ℝ) * s)) := by
          refine mul_le_mul_of_nonneg_left hper_rpow ?_
          have hbg := MeasureTheory.bvGagliardoConst_pos (by omega : 1 ≤ n) hs0 hs1
          positivity
      _ = C * (N : ℝ) ^ s * (R ^ ((n : ℝ) * (1 - s)) * R ^ (((n - 1 : ℕ) : ℝ) * s)) := by
          dsimp [C]; ring
      _ = C * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) := by rw [hR_pow]

/-! ### Two-Sided Fractional and Classical Perimeter Growth for Maximizers -/

/-- Two-sided fractional and classical perimeter growth bounds for any maximizer representative
`openSmoothRep r` (`2 ≤ n`, `0 < s < 1`, `4 ≤ N`, `Even N`, `0 < R`):
`c_E N^s R^{n-s} ≤ P_s(openSmoothRep r) ≤ C_E N^s R^{n-s}` and
`c_P N R^{n-1} ≤ P(openSmoothRep r) ≤ n ω_n N R^{n-1}`. -/
theorem exists_maximizer_fractional_and_classical_perimeter_bounds (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ c_E C_E c_P : ℝ, 0 < c_E ∧ 0 < C_E ∧ 0 < c_P ∧
      ∀ {N : ℕ}, 4 ≤ N → Even N → ∀ {R : ℝ}, 0 < R →
        ∀ {r : Fin N → ℝ}, r ∈ radialSimplex N R →
        IsMaxOn
          (fun t : Fin N → ℝ ↦
            (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
          (radialSimplex N R) r →
        c_E * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) ≤
          (MeasureTheory.nonlocalInteraction s (openSmoothRep (n := n) r)
            (openSmoothRep r)ᶜ).toReal ∧
        (MeasureTheory.nonlocalInteraction s (openSmoothRep (n := n) r)
          (openSmoothRep r)ᶜ).toReal ≤
          C_E * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) ∧
        c_P * (N : ℝ) * R ^ (n - 1) ≤
          (TauCeti.perimeter volume ⊤ (openSmoothRep (n := n) r)).toReal ∧
        (TauCeti.perimeter volume ⊤ (openSmoothRep (n := n) r)).toReal ≤
          (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
            (N : ℝ) * R ^ (n - 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ω : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hω_pos : 0 < ω := unitBall_volumeReal_pos
  have hbg_pos : 0 < MeasureTheory.bvGagliardoConst n s :=
    MeasureTheory.bvGagliardoConst_pos (by omega : 1 ≤ n) hs0 hs1
  obtain ⟨c_E, hcE_pos, hstar⟩ := exists_lower_bound_fractionalPerimeter_starConfig hn hs0 hs1
  obtain ⟨C_E, hCE_pos, hunif⟩ := exists_upper_bound_fractionalPerimeter_annularSet hn hs0 hs1
  let K : ℝ := MeasureTheory.bvGagliardoConst n s / 2 * ω ^ (1 - s)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let c_P : ℝ := (c_E / K) ^ (1 / s)
  have hcP_pos : 0 < c_P := by dsimp [c_P]; positivity
  refine ⟨c_E, C_E, c_P, hcE_pos, hCE_pos, hcP_pos, fun {N} hN hEven {R} hR {r} hr hmax ↦ ?_⟩
  have heq_E :
      (MeasureTheory.nonlocalInteraction s (openSmoothRep (n := n) r)
        (openSmoothRep r)ᶜ).toReal =
      (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal :=
    congrArg ENNReal.toReal (nonlocalInteraction_openSmoothRep_eq (by omega) s hr)
  have heq_P :
      (TauCeti.perimeter volume ⊤ (openSmoothRep (n := n) r)).toReal =
      (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal :=
    congrArg ENNReal.toReal (perimeter_openSmoothRep_eq (by omega) hr)
  have hE_lo : c_E * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) ≤
      (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal :=
    (hstar hN hEven hR).trans (hmax (starConfig_mem_radialSimplex (by omega) hR.le))
  have hE_hi :
      (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal ≤
        C_E * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) :=
    hunif (by omega) hEven hR hr
  let P : ℝ := (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal
  have hP_nonneg : 0 ≤ P := ENNReal.toReal_nonneg
  have hP_s : (c_P * (N : ℝ) * R ^ (n - 1)) ^ s ≤ P ^ s := by
    have hR_split : R ^ ((n : ℝ) - s) = R ^ ((n : ℝ) * (1 - s)) * (R ^ (n - 1)) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR,
        Nat.cast_sub (by omega), Nat.cast_one]
      congr 1
      ring
    have hcP_s : c_P ^ s = c_E / K := by
      dsimp [c_P]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
    have hK_mul : (K * R ^ ((n : ℝ) * (1 - s))) * (c_P * (N : ℝ) * R ^ (n - 1)) ^ s ≤
        (K * R ^ ((n : ℝ) * (1 - s))) * P ^ s := by
      calc
        (K * R ^ ((n : ℝ) * (1 - s))) * (c_P * (N : ℝ) * R ^ (n - 1)) ^ s
          = (K * R ^ ((n : ℝ) * (1 - s))) *
              (c_P ^ s * (N : ℝ) ^ s * (R ^ (n - 1)) ^ s) := by
              rw [Real.mul_rpow (by positivity) (pow_nonneg hR.le _),
                Real.mul_rpow hcP_pos.le (Nat.cast_nonneg N)]
        _ = (K * c_P ^ s) * (N : ℝ) ^ s * (R ^ ((n : ℝ) * (1 - s)) * (R ^ (n - 1)) ^ s) := by
              ring
        _ = c_E * (N : ℝ) ^ s * R ^ ((n : ℝ) - s) := by
              rw [hcP_s, mul_div_cancel₀ _ hK_pos.ne', hR_split]
        _ ≤ (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r)
              (annularSet r)ᶜ).toReal := hE_lo
        _ ≤ (K * R ^ ((n : ℝ) * (1 - s))) * P ^ s := by
              simpa [K, P, mul_assoc] using
                toReal_nonlocalInteraction_annularSet_le_const_mul_perimeter_rpow
                  hn hs0 hs1 hEven hR hr
    exact le_of_mul_le_mul_left hK_mul (by positivity)
  have hP_lo : c_P * (N : ℝ) * R ^ (n - 1) ≤ P := by
    have h1 := Real.rpow_le_rpow (by positivity) hP_s (one_div_nonneg.mpr hs0.le)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hP_nonneg,
      mul_one_div_cancel hs0.ne', Real.rpow_one, Real.rpow_one] at h1
    exact h1
  refine ⟨heq_E ▸ hE_lo, heq_E ▸ hE_hi, heq_P ▸ hP_lo, ?_⟩
  rw [heq_P]
  exact toReal_perimeter_annularSet_le (by omega : 1 ≤ n) hEven hR.le hr

end CompetitorLowerBound

end PerimeterEstimates

end arxiv_2610_27973

end Papers
