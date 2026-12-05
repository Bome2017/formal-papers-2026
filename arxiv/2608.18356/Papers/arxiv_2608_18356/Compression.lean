module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_18356.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.MeanInequalitiesPow
import Papers.arxiv_2608_18356.CountingIntegral

/-!
# Subinterval Grids, Symmetric Taylor Expansion, and First-Level Compression

Establishes the subinterval grid covering API, two-sided Taylor expansion of $x^\theta$ with
translation-invariant power-difference identities, Hölder argmax subinterval compression,
Poulias's first-level $X^{1/2}$ compression step, and the general degree-slicing step used in
`Papers.«arxiv-2608.18356».MeanValue` for Ataleshvara Bhargava, *Mean Value Estimates for a
Real-Exponent Analogue of Waring's Problem* (`arXiv:2608.18356`,
`MeanValEstimates.tex`).

## Main declarations

- **Subinterval grids & non-degeneracy**: `Papers.«arxiv-2608.18356».subintervalGrid_exists`,
  `Papers.«arxiv-2608.18356».exists_subinterval_integral_ge`.
- **Two-sided Taylor expansion & shift invariance**:
  `Papers.«arxiv-2608.18356».taylor_pair_symm_bound`,
  `Papers.«arxiv-2608.18356».sum_pow_sub_shift_invariant`.
- **Hölder argmax, first-level compression & degree slicing**:
  `Papers.«arxiv-2608.18356».holder_argmax_mixed_integral`,
  `Papers.«arxiv-2608.18356».poulias_first_level_compression`,
  `Papers.«arxiv-2608.18356».mixedMomentDiagCount_slice_succ`.

## Source correspondence

Corresponds to the subinterval-grid, Taylor-slicing, and first-level compression steps in
Section 3 (lines 339--391, 474--491, 557--573) of
`MeanValEstimates.tex` (`arXiv:2608.18356`).

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2608_18356

open CircleMethod

/-! ### 1. Subinterval grid covers and non-degenerate integral lower bounds -/

/-- Partition of `intFinsetIoc A B` (`A ≤ B`, `B - A ≤ L`, `0 < ℓ`) into `1 ≤ m ≤ ⌊L / ℓ⌋₊ + 1`
pairwise disjoint integer subintervals `intFinsetIoc (a q) (b q)` with `a q = A + q * ℓ`,
`A ≤ a q ≤ b q ≤ B`, and `b q - a q ≤ ℓ`. -/
theorem subintervalGrid_exists {A B L ℓ : ℝ} (hAB : A ≤ B) (hL : B - A ≤ L) (hℓ : 0 < ℓ) :
    ∃ (m : ℕ) (a b : Fin m → ℝ),
      1 ≤ m ∧ m ≤ ⌊L / ℓ⌋₊ + 1 ∧
      (∀ q : Fin m, a q = A + (q.val : ℝ) * ℓ ∧ b q = min (a q + ℓ) B ∧
        A ≤ a q ∧ a q ≤ b q ∧ b q ≤ B ∧ b q - a q ≤ ℓ) ∧
      Pairwise (fun j k ↦ Disjoint (intFinsetIoc (a j) (b j)) (intFinsetIoc (a k) (b k))) ∧
      intFinsetIoc A B = Finset.univ.biUnion fun q : Fin m ↦ intFinsetIoc (a q) (b q) := by
  let m : ℕ := ⌊(B - A) / ℓ⌋₊ + 1
  let a : Fin m → ℝ := fun q ↦ A + (q.val : ℝ) * ℓ
  let b : Fin m → ℝ := fun q ↦ min (A + ((q.val + 1 : ℕ) : ℝ) * ℓ) B
  refine ⟨m, a, b, Nat.succ_pos _,
    Nat.succ_le_succ (Nat.floor_mono (div_le_div_of_nonneg_right hL hℓ.le)), fun q ↦ ?_, ?_, ?_⟩
  · have hq_real : (q.val : ℝ) ≤ (B - A) / ℓ :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ q.isLt)).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hAB) hℓ.le))
    have haq_le_B : a q ≤ B := by
      have h1 := (le_div_iff₀ hℓ).mp hq_real
      dsimp [a]; linarith
    have hA_le_aq : A ≤ a q := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) q.val]
    have haq_step : a q ≤ A + ((q.val + 1 : ℕ) : ℝ) * ℓ := by
      dsimp [a]; push_cast; nlinarith
    have hb_eq : b q = min (a q + ℓ) B := by
      dsimp [a, b]; congr 1; push_cast; ring
    have hmin := min_le_left (A + ((q.val + 1 : ℕ) : ℝ) * ℓ) B
    dsimp [a, b] at hmin ⊢; push_cast at hmin
    exact ⟨rfl, hb_eq, hA_le_aq, le_min haq_step haq_le_B, min_le_right _ _, by push_cast; linarith⟩
  · have hlt : ∀ {j k : Fin m}, j < k →
        Disjoint (intFinsetIoc (a j) (b j)) (intFinsetIoc (a k) (b k)) := fun {j k} hjk ↦ by
      refine disjoint_intFinsetIoc_of_le ?_
      have hmin := min_le_left (A + ((j.val + 1 : ℕ) : ℝ) * ℓ) B
      have hjkR : ((j.val + 1 : ℕ) : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hjk
      dsimp [a, b] at hmin ⊢; nlinarith
    intro j k hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact hlt hjk
    · exact (hlt hkj).symm
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_intFinsetIoc]
    refine ⟨fun ⟨hAx, hxB⟩ ↦ ?_, fun ⟨q, hax, hxb⟩ ↦ ?_⟩
    · set t : ℝ := ((x : ℝ) - A) / ℓ
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hAx) hℓ
      have ht_le : t ≤ (B - A) / ℓ := div_le_div_of_nonneg_right (sub_le_sub_right hxB A) hℓ.le
      have hceil_pos : 1 ≤ ⌈t⌉₊ := Nat.one_le_ceil_iff.mpr ht_pos
      set j : ℕ := ⌈t⌉₊ - 1
      have hj_lt_t : (j : ℝ) < t := by
        by_contra hnot; push Not at hnot; have : ⌈t⌉₊ ≤ j := Nat.ceil_le.mpr hnot; omega
      have ht_le_j1 : t ≤ ((j + 1 : ℕ) : ℝ) := by
        rw [show j + 1 = ⌈t⌉₊ by omega]; exact Nat.le_ceil t
      have htl : t * ℓ = (x : ℝ) - A := div_mul_cancel₀ _ hℓ.ne'
      have hj_lt_m : j < m := Nat.lt_succ_of_le (Nat.le_floor (hj_lt_t.trans_le ht_le).le)
      exact ⟨⟨j, hj_lt_m⟩, by dsimp [a]; linarith [mul_lt_mul_of_pos_right hj_lt_t hℓ],
        le_min (by linarith [mul_le_mul_of_nonneg_right ht_le_j1 hℓ.le]) hxB⟩
    · have hA_le_aq : A ≤ a q := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) q.val]
      exact ⟨lt_of_le_of_lt hA_le_aq hax, le_trans hxb (min_le_right _ _)⟩

/-- For `1 ≤ X`, the initial clipped subinterval `(X, min (X + X ^ (n⁻¹)) (2 * X)]` contains
`⌊X⌋ + 1`, so its mixed exponential mean value of any even exponent `2 * m` is at least `4 / π²`. -/
theorem exists_subinterval_integral_ge {θ X : ℝ} (hX : 1 ≤ X) (m n : ℕ) :
    ∃ a b : ℝ, X ≤ a ∧ a ≤ b ∧ b ≤ 2 * X ∧ b - a ≤ X ^ ((n : ℝ)⁻¹) ∧
      4 / Real.pi ^ 2 ≤
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ (n - 1) (intFinsetIoc a b) α β‖ ^ (2 * m) := by
  let a : ℝ := X
  let b : ℝ := min (X + X ^ ((n : ℝ)⁻¹)) (2 * X)
  let I₀ : Finset ℤ := intFinsetIoc a b
  have hX_pow_ge1 : 1 ≤ X ^ ((n : ℝ)⁻¹) := Real.one_le_rpow hX (by positivity)
  have hle_ab : a ≤ b := le_min
    (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ X) ((n : ℝ)⁻¹)]) (by linarith)
  have hb_le : b ≤ 2 * X := min_le_right _ _
  have hba_le : b - a ≤ X ^ ((n : ℝ)⁻¹) := by
    linarith [min_le_left (X + X ^ ((n : ℝ)⁻¹)) (2 * X)]
  let x₀ : ℤ := ⌊X⌋ + 1
  have hx₀_mem : x₀ ∈ I₀ := by
    rw [mem_intFinsetIoc]
    have hx₀_gt : X < (x₀ : ℝ) := by dsimp [x₀]; push_cast; exact Int.lt_floor_add_one X
    have hx₀_le1 : (x₀ : ℝ) ≤ X + 1 := by dsimp [x₀]; push_cast; linarith [Int.floor_le X]
    exact ⟨hx₀_gt, le_min (by linarith) (by linarith)⟩
  have hdiag_ge1 : 1 ≤ mixedMomentDiagCount θ m (n - 1) I₀ (1 / 2) 0 := by
    rw [mixedMomentDiagCount_def, mixedMomentIntervalCount_def, mixedMomentCount_def]
    refine Finset.card_pos.mpr ⟨(fun _ ↦ x₀, fun _ ↦ x₀), ?_⟩
    rw [mem_mixedMomentSolFinset_of_le le_rfl]
    refine ⟨?_, fun i hi ↦ absurd i.isLt (not_lt.mpr hi), by simp,
      fun _ ↦ ⟨by simp, fun _ _ ↦ by simp⟩⟩
    simp [Finset.mem_product, Fintype.mem_piFinset, hx₀_mem]
  have hint_bd := mixedMomentDiagCount_half_le_integral θ m (n - 1) I₀ 0
  have hge : 4 / Real.pi ^ 2 ≤
      ∫ α in Set.Icc (-1 : ℝ) 1,
        ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
          ‖mixedExpPoly θ (n - 1) I₀ α β‖ ^ (2 * m) := by
    have h1 : (1 : ℝ) ≤ (Real.pi ^ 2 / 4) *
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ (n - 1) I₀ α β‖ ^ (2 * m) :=
      (by exact_mod_cast hdiag_ge1 : (1 : ℝ) ≤ _).trans hint_bd
    have hpi_pos : 0 < Real.pi ^ 2 / 4 := by positivity
    calc 4 / Real.pi ^ 2
        = (Real.pi ^ 2 / 4)⁻¹ * 1 := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi ^ 2 / 4)⁻¹ * ((Real.pi ^ 2 / 4) *
            ∫ α in Set.Icc (-1 : ℝ) 1,
              ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
                ‖mixedExpPoly θ (n - 1) I₀ α β‖ ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpi_pos.le)
      _ = _ := by field_simp [Real.pi_ne_zero]
  exact ⟨a, b, le_rfl, hle_ab, hb_le, hba_le, hge⟩

/-! ### 2. Two-sided Taylor expansion and shift-invariant power differences -/

private lemma rpow_bound_on_half_two {q T X : ℝ} (hX : 2 ≤ X) (hlo : X / 2 ≤ T) :
    ∀ ξ ∈ Set.Icc T (2 * X), ξ ^ q ≤ max (2 ^ (-q)) (2 ^ q) * X ^ q := by
  intro ξ hξ
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := by linarith
  have hξ_lo : X / 2 ≤ ξ := hlo.trans hξ.1
  have hξ_pos : 0 < ξ := lt_of_lt_of_le hT_pos hξ.1
  rcases le_or_gt 0 q with hq | hq
  · calc ξ ^ q ≤ (2 * X) ^ q := Real.rpow_le_rpow hξ_pos.le hξ.2 hq
      _ = 2 ^ q * X ^ q := Real.mul_rpow zero_le_two hX_pos.le
      _ ≤ max (2 ^ (-q)) (2 ^ q) * X ^ q :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hX_pos.le _)
  · calc ξ ^ q ≤ (X / 2) ^ q := Real.rpow_le_rpow_of_nonpos (by positivity) hξ_lo hq.le
      _ = (2⁻¹ * X) ^ q := by ring_nf
      _ = (2⁻¹ : ℝ) ^ q * X ^ q := Real.mul_rpow (by positivity) hX_pos.le
      _ = 2 ^ (-q) * X ^ q := by
          rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      _ ≤ max (2 ^ (-q)) (2 ^ q) * X ^ q :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX_pos.le _)

private lemma taylorWithinEval_rpow_eq_right {θ T x : ℝ} (hT : 0 < T) (htx : T ≤ x) (k : ℕ) :
    taylorWithinEval (fun t : ℝ ↦ t ^ θ) k (Set.Icc T x) T x =
      T ^ θ + ∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
        (x - T) ^ (j.val + 1) := by
  rcases eq_or_lt_of_le htx with rfl | hTx
  · rw [taylorWithinEval_self]; simp
  · rw [taylor_within_apply, Finset.sum_range_succ']
    have h0 : (((0 : ℕ).factorial : ℝ)⁻¹ * (x - T) ^ 0) •
        iteratedDerivWithin 0 (fun t : ℝ ↦ t ^ θ) (Set.Icc T x) T = T ^ θ := by simp
    rw [h0, add_comm, ← Fin.sum_univ_eq_sum_range]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcont : ContDiffAt ℝ (j.val + 1) (fun t : ℝ ↦ t ^ θ) T :=
      Real.contDiffAt_rpow_const_of_ne hT.ne'
    have hderiv : iteratedDerivWithin (j.val + 1) (fun t : ℝ ↦ t ^ θ) (Set.Icc T x) T =
        ((j.val + 1).factorial : ℝ) * realBinom θ (j.val + 1) *
          T ^ (θ - ((j.val + 1 : ℕ) : ℝ)) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hTx) hcont
        (Set.left_mem_Icc.mpr hTx.le), iteratedDeriv_rpow_eq_factorial_mul_realBinom hT]
    rw [hderiv, smul_eq_mul]
    have hfac : (((j.val + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast; field_simp [hfac]

private lemma iteratedDeriv_sub_const_rpow {θ T : ℝ} :
    ∀ (i : ℕ) {s : ℝ}, s < T →
      iteratedDeriv i (fun u : ℝ ↦ (T - u) ^ θ) s =
        (-1 : ℝ) ^ i * ((i.factorial : ℝ) * realBinom θ i * (T - s) ^ (θ - (i : ℝ)))
  | 0, s, _ => by simp [realBinom_zero]
  | i + 1, s, hs => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv i (fun u : ℝ ↦ (T - u) ^ θ) =ᶠ[nhds s]
        fun u : ℝ ↦ ((-1 : ℝ) ^ i * (i.factorial : ℝ) * realBinom θ i) *
          (T - u) ^ (θ - (i : ℝ)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hs] with u hu
      rw [iteratedDeriv_sub_const_rpow i hu]; ring
    rw [hev.deriv_eq]
    have hbase : HasDerivAt (fun u : ℝ ↦ T - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub T
    have hpow := (Real.hasDerivAt_rpow_const (p := θ - (i : ℝ))
      (Or.inl (sub_pos.mpr hs).ne')).comp s hbase
    have hmul := hpow.const_mul ((-1 : ℝ) ^ i * (i.factorial : ℝ) * realBinom θ i)
    have hfun :
        (((-1 : ℝ) ^ i * (i.factorial : ℝ) * realBinom θ i) * ·) ∘
          ((fun x : ℝ ↦ x ^ (θ - (i : ℝ))) ∘ fun u : ℝ ↦ T - u) =
        fun u : ℝ ↦ ((-1 : ℝ) ^ i * (i.factorial : ℝ) * realBinom θ i) *
          (T - u) ^ (θ - (i : ℝ)) := rfl
    have hderiv_val : deriv (fun u : ℝ ↦ ((-1 : ℝ) ^ i * (i.factorial : ℝ) * realBinom θ i) *
          (T - u) ^ (θ - (i : ℝ))) s =
        ((-1 : ℝ) ^ i * (i.factorial : ℝ) * realBinom θ i) *
          ((θ - (i : ℝ)) * (T - s) ^ (θ - (i : ℝ) - 1) * -1) := by
      rw [← hfun]; exact hmul.deriv
    rw [hderiv_val, realBinom_succ, Nat.factorial_succ, pow_succ]
    have hi1 : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; rw [show θ - ((i : ℝ) + 1) = θ - (i : ℝ) - 1 by ring]
    field_simp [hi1]

private lemma taylor_rpow_symm_bound {θ X T x Y : ℝ} (k : ℕ) (hX : 2 ≤ X)
    (hT_lo : X / 2 ≤ T) (hT_hi : T ≤ 2 * X)
    (hx_lo : X / 2 ≤ x) (hx_hi : x ≤ 2 * X) (hx_TY : |x - T| ≤ Y) :
    ∃ R : ℝ,
      x ^ θ = T ^ θ +
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          (x - T) ^ (j.val + 1)) + R ∧
      |R| ≤ ((k + 1 : ℝ) * |realBinom θ (k + 1)| *
        max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))) *
        X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1) := by
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < T := by linarith
  have hY_nn : 0 ≤ Y := (abs_nonneg _).trans hx_TY
  let Crem : ℝ := (k + 1 : ℝ) * |realBinom θ (k + 1)| *
    max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))
  let M : ℝ := ((k + 1).factorial : ℝ) * |realBinom θ (k + 1)| *
    max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ))) * X ^ (θ - (k + 1 : ℝ))
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hM_eq : M / (k.factorial : ℝ) = Crem * X ^ (θ - (k + 1 : ℝ)) := by
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    dsimp [M, Crem]; rw [Nat.factorial_succ]; push_cast; field_simp [hfac]
  rcases le_or_gt T x with hTx | hxT
  · let R : ℝ := x ^ θ - taylorWithinEval (fun t : ℝ ↦ t ^ θ) k (Set.Icc T x) T x
    refine ⟨R, ?_, ?_⟩
    · dsimp [R]; rw [taylorWithinEval_rpow_eq_right hT_pos hTx k]; ring
    · rcases eq_or_lt_of_le hTx with rfl | hTx_lt
      · dsimp [R]; rw [taylorWithinEval_self, sub_self, abs_zero]; positivity
      · have hcd : ContDiffOn ℝ (k + 1) (fun t : ℝ ↦ t ^ θ) (Set.Icc T x) := fun y hy ↦
          (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hT_pos hy.1).ne').contDiffWithinAt
        have hderiv_bd : ∀ y ∈ Set.Icc T x,
            ‖iteratedDerivWithin (k + 1) (fun t : ℝ ↦ t ^ θ) (Set.Icc T x) y‖ ≤ M := by
          intro y hy
          have hy_pos : 0 < y := lt_of_lt_of_le hT_pos hy.1
          have hcont_y : ContDiffAt ℝ (k + 1) (fun t : ℝ ↦ t ^ θ) y :=
            Real.contDiffAt_rpow_const_of_ne hy_pos.ne'
          rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hTx_lt) hcont_y hy,
            iteratedDeriv_rpow_eq_factorial_mul_realBinom hy_pos, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
          have hrpow := rpow_bound_on_half_two (q := θ - ((k + 1 : ℕ) : ℝ)) hX hT_lo y
            ⟨hy.1, hy.2.trans hx_hi⟩
          dsimp [M]; push_cast at hrpow ⊢
          calc (((k + 1).factorial : ℝ) * |realBinom θ (k + 1)|) * y ^ (θ - ((k : ℝ) + 1))
              ≤ (((k + 1).factorial : ℝ) * |realBinom θ (k + 1)|) *
                  (max (2 ^ (-(θ - ((k : ℝ) + 1)))) (2 ^ (θ - ((k : ℝ) + 1))) *
                    X ^ (θ - ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hrpow (by positivity)
            _ = _ := by ring
        have htaylor := taylor_mean_remainder_bound hcd ⟨hTx, le_rfl⟩ hderiv_bd
        rw [Real.norm_eq_abs] at htaylor
        have hsub_le : (x - T) ^ (k + 1) ≤ Y ^ (k + 1) :=
          pow_le_pow_left₀ (by linarith) ((le_abs_self _).trans hx_TY) (k + 1)
        calc |R| ≤ M * (x - T) ^ (k + 1) / (k.factorial : ℝ) := htaylor
          _ ≤ M * Y ^ (k + 1) / (k.factorial : ℝ) := by gcongr
          _ = Crem * X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1) := by
              rw [mul_div_right_comm, hM_eq]
  · let s₁ : ℝ := T - x
    have hs₁_pos : 0 < s₁ := sub_pos.mpr hxT
    let h : ℝ → ℝ := fun s ↦ (T - s) ^ θ
    let R : ℝ := h s₁ - taylorWithinEval h k (Set.Icc 0 s₁) 0 s₁
    have htaylor_eq : taylorWithinEval h k (Set.Icc 0 s₁) 0 s₁ =
        T ^ θ + ∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          (x - T) ^ (j.val + 1) := by
      rw [taylor_within_apply, Finset.sum_range_succ']
      have h0 : (((0 : ℕ).factorial : ℝ)⁻¹ * (s₁ - 0) ^ 0) •
          iteratedDerivWithin 0 h (Set.Icc 0 s₁) 0 = T ^ θ := by simp [h]
      rw [h0, add_comm, ← Fin.sum_univ_eq_sum_range]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcont : ContDiffAt ℝ (j.val + 1) h 0 := by
        have hlin : ContDiffAt ℝ (j.val + 1) (fun s : ℝ ↦ T - s) 0 :=
          contDiffAt_const.sub contDiffAt_id
        exact (Real.contDiffAt_rpow_const_of_ne (by simpa using hT_pos.ne')).comp 0 hlin
      have hderiv : iteratedDerivWithin (j.val + 1) h (Set.Icc 0 s₁) 0 =
          (-1 : ℝ) ^ (j.val + 1) * (((j.val + 1).factorial : ℝ) * realBinom θ (j.val + 1) *
            T ^ (θ - ((j.val + 1 : ℕ) : ℝ))) := by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs₁_pos) hcont
          (Set.left_mem_Icc.mpr hs₁_pos.le), iteratedDeriv_sub_const_rpow (j.val + 1) hT_pos,
          sub_zero]
      rw [hderiv, smul_eq_mul, sub_zero]
      have hpow_neg : (-1 : ℝ) ^ (j.val + 1) * s₁ ^ (j.val + 1) = (x - T) ^ (j.val + 1) := by
        rw [← mul_pow]; congr 1; dsimp [s₁]; ring
      have hfac : (((j.val + 1).factorial : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      calc (((j.val + 1).factorial : ℝ)⁻¹ * s₁ ^ (j.val + 1)) *
            ((-1 : ℝ) ^ (j.val + 1) *
              (((j.val + 1).factorial : ℝ) * realBinom θ (j.val + 1) *
                T ^ (θ - ((j.val + 1 : ℕ) : ℝ))))
          = (((j.val + 1).factorial : ℝ)⁻¹ * ((j.val + 1).factorial : ℝ)) *
              realBinom θ (j.val + 1) * T ^ (θ - ((j.val + 1 : ℕ) : ℝ)) *
              ((-1 : ℝ) ^ (j.val + 1) * s₁ ^ (j.val + 1)) := by ring
        _ = realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) * (x - T) ^ (j.val + 1) := by
              rw [inv_mul_cancel₀ hfac, one_mul, hpow_neg]; push_cast; rfl
    refine ⟨R, ?_, ?_⟩
    · have hh_eq : h s₁ = x ^ θ := by dsimp [h, s₁]; ring_nf
      dsimp [R]; rw [hh_eq, htaylor_eq]; ring
    · have hcd : ContDiffOn ℝ (k + 1) h (Set.Icc 0 s₁) := fun s hs ↦ by
        have hs_lt : s < T := by
          have : s ≤ T - x := hs.2
          have hx_pos : 0 < x := by linarith
          linarith
        have hlin : ContDiffAt ℝ (k + 1) (fun u : ℝ ↦ T - u) s :=
          contDiffAt_const.sub contDiffAt_id
        exact ((Real.contDiffAt_rpow_const_of_ne
          (sub_pos.mpr hs_lt).ne').comp s hlin).contDiffWithinAt
      have hderiv_bd : ∀ s ∈ Set.Icc 0 s₁,
          ‖iteratedDerivWithin (k + 1) h (Set.Icc 0 s₁) s‖ ≤ M := by
        intro s hs
        have hs_lt : s < T := by
          have : s ≤ T - x := hs.2
          have hx_pos : 0 < x := by linarith
          linarith
        have hlin : ContDiffAt ℝ (k + 1) (fun u : ℝ ↦ T - u) s :=
          contDiffAt_const.sub contDiffAt_id
        have hcont_s : ContDiffAt ℝ (k + 1) h s :=
          (Real.contDiffAt_rpow_const_of_ne (sub_pos.mpr hs_lt).ne').comp s hlin
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs₁_pos) hcont_s hs,
          iteratedDeriv_sub_const_rpow (k + 1) hs_lt, Real.norm_eq_abs, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs_lt) _)]
        have hIcc : T - s ∈ Set.Icc x (2 * X) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hrpow := rpow_bound_on_half_two (q := θ - ((k + 1 : ℕ) : ℝ)) hX hx_lo (T - s) hIcc
        dsimp [M]; push_cast at hrpow ⊢
        calc (((k + 1).factorial : ℝ) * |realBinom θ (k + 1)|) * (T - s) ^ (θ - ((k : ℝ) + 1))
            ≤ (((k + 1).factorial : ℝ) * |realBinom θ (k + 1)|) *
                (max (2 ^ (-(θ - ((k : ℝ) + 1)))) (2 ^ (θ - ((k : ℝ) + 1))) *
                  X ^ (θ - ((k : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ = _ := by ring
      have htaylor := taylor_mean_remainder_bound hcd ⟨hs₁_pos.le, le_rfl⟩ hderiv_bd
      rw [Real.norm_eq_abs, sub_zero] at htaylor
      have hs₁_le_Y : s₁ ≤ Y := by
        dsimp [s₁]; rw [← neg_sub x T]; exact (neg_le_abs _).trans hx_TY
      have hsub_le : s₁ ^ (k + 1) ≤ Y ^ (k + 1) := pow_le_pow_left₀ hs₁_pos.le hs₁_le_Y (k + 1)
      calc |R| ≤ M * s₁ ^ (k + 1) / (k.factorial : ℝ) := htaylor
        _ ≤ M * Y ^ (k + 1) / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub_le hM_nn)
              (Nat.cast_nonneg _)
        _ = Crem * X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1) := by
            rw [mul_div_right_comm, hM_eq]

/-- **Two-sided paired Taylor expansion of $\sum_i (x_i^\theta - y_i^\theta)$** around
`T ∈ [X/2, 2X]` when `x_i, y_i ∈ [X/2, 2X]` satisfy `|x_i - T|, |y_i - T| ≤ Y`. -/
theorem taylor_pair_symm_bound {θ X T Y : ℝ} {r₀ : ℕ} (k : ℕ) (hX : 2 ≤ X)
    (hT_lo : X / 2 ≤ T) (hT_hi : T ≤ 2 * X) {x y : Fin r₀ → ℤ}
    (hx_lo : ∀ i, X / 2 ≤ (x i : ℝ)) (hx_hi : ∀ i, (x i : ℝ) ≤ 2 * X)
    (hx_TY : ∀ i, |(x i : ℝ) - T| ≤ Y)
    (hy_lo : ∀ i, X / 2 ≤ (y i : ℝ)) (hy_hi : ∀ i, (y i : ℝ) ≤ 2 * X)
    (hy_TY : ∀ i, |(y i : ℝ) - T| ≤ Y) :
    ∃ E : ℝ,
      (∑ i : Fin r₀, ((x i : ℝ) ^ θ - (y i : ℝ) ^ θ)) =
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          ∑ i : Fin r₀, (((x i : ℝ) - T) ^ (j.val + 1) - ((y i : ℝ) - T) ^ (j.val + 1))) + E ∧
      |E| ≤ 2 * (r₀ : ℝ) *
        (((k + 1 : ℝ) * |realBinom θ (k + 1)| *
          max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))) *
          X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1)) := by
  let B : ℝ := ((k + 1 : ℝ) * |realBinom θ (k + 1)| *
    max (2 ^ (-(θ - (k + 1 : ℝ)))) (2 ^ (θ - (k + 1 : ℝ)))) *
    X ^ (θ - (k + 1 : ℝ)) * Y ^ (k + 1)
  have hx_rem : ∀ i : Fin r₀, ∃ Rx : ℝ,
      (x i : ℝ) ^ θ = T ^ θ +
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          ((x i : ℝ) - T) ^ (j.val + 1)) + Rx ∧ |Rx| ≤ B :=
    fun i ↦ taylor_rpow_symm_bound k hX hT_lo hT_hi (hx_lo i) (hx_hi i) (hx_TY i)
  have hy_rem : ∀ i : Fin r₀, ∃ Ry : ℝ,
      (y i : ℝ) ^ θ = T ^ θ +
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          ((y i : ℝ) - T) ^ (j.val + 1)) + Ry ∧ |Ry| ≤ B :=
    fun i ↦ taylor_rpow_symm_bound k hX hT_lo hT_hi (hy_lo i) (hy_hi i) (hy_TY i)
  choose Rx hRx_eq hRx_bd using hx_rem
  choose Ry hRy_eq hRy_bd using hy_rem
  refine ⟨∑ i : Fin r₀, (Rx i - Ry i), ?_, ?_⟩
  · have hterm : ∀ i : Fin r₀, ((x i : ℝ) ^ θ - (y i : ℝ) ^ θ) =
        (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
          (((x i : ℝ) - T) ^ (j.val + 1) - ((y i : ℝ) - T) ^ (j.val + 1))) + (Rx i - Ry i) := by
      intro i; rw [hRx_eq i, hRy_eq i]
      have hsub : (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
            ((x i : ℝ) - T) ^ (j.val + 1)) -
          (∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
            ((y i : ℝ) - T) ^ (j.val + 1)) =
          ∑ j : Fin k, realBinom θ (j.val + 1) * T ^ (θ - (j.val + 1 : ℝ)) *
            (((x i : ℝ) - T) ^ (j.val + 1) - ((y i : ℝ) - T) ^ (j.val + 1)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  · calc |∑ i : Fin r₀, (Rx i - Ry i)|
        ≤ ∑ i : Fin r₀, |Rx i - Ry i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin r₀, (2 * B) := Finset.sum_le_sum fun i _ ↦ by
          linarith [abs_sub (Rx i) (Ry i), hRx_bd i, hRy_bd i]
      _ = 2 * (r₀ : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma sum_pow_shift_invariant {r : ℕ} (x y : Fin r → ℤ) (T : ℤ) {d : ℕ}
    (hprev : ∀ j ∈ Finset.Ico 1 d, ∑ i : Fin r, (x i ^ j - y i ^ j) = 0) :
    (∀ j ∈ Finset.Ico 1 d, ∑ i : Fin r, ((x i + T) ^ j - (y i + T) ^ j) = 0) ∧
      ∑ i : Fin r, ((x i + T) ^ d - (y i + T) ^ d) = ∑ i : Fin r, (x i ^ d - y i ^ d) := by
  have hexp : ∀ k ≤ d,
      ∑ i : Fin r, ((x i + T) ^ k - (y i + T) ^ k) =
        ∑ m ∈ Finset.range (k + 1),
          (T ^ (k - m) * (Nat.choose k m : ℤ)) * ∑ i : Fin r, (x i ^ m - y i ^ m) := by
    intro k _
    have hterm : ∀ i : Fin r, (x i + T) ^ k - (y i + T) ^ k =
        ∑ m ∈ Finset.range (k + 1),
          (T ^ (k - m) * (Nat.choose k m : ℤ)) * (x i ^ m - y i ^ m) := by
      intro i; rw [add_pow, add_pow, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [Finset.mem_Ico] at hj
    rw [hexp j hj.2.le]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp
    · rw [hprev m (Finset.mem_Ico.mpr ⟨hm1, by omega⟩), mul_zero]
  · rw [hexp d le_rfl, Finset.sum_range_succ]
    have hlow : ∑ m ∈ Finset.range d,
        (T ^ (d - m) * (Nat.choose d m : ℤ)) * ∑ i : Fin r, (x i ^ m - y i ^ m) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp
      · rw [hprev m (Finset.mem_Ico.mpr ⟨hm1, hm⟩), mul_zero]
    rw [hlow, zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_mul]

/-- Translation invariance of power-difference sums: if $\sum_i (x_i^j - y_i^j) = 0$ for
$1 \le j < d$, then shifting by `-T` preserves zero lower power differences and leaves the
degree-`d` power difference unchanged. -/
theorem sum_pow_sub_shift_invariant {r : ℕ} (x y : Fin r → ℤ) (T : ℤ) {d : ℕ}
    (hprev : ∀ j ∈ Finset.Ico 1 d, ∑ i : Fin r, (x i ^ j - y i ^ j) = 0) :
    (∀ j ∈ Finset.Ico 1 d, ∑ i : Fin r, ((x i - T) ^ j - (y i - T) ^ j) = 0) ∧
      ∑ i : Fin r, ((x i - T) ^ d - (y i - T) ^ d) = ∑ i : Fin r, (x i ^ d - y i ^ d) := by
  simpa [sub_eq_add_neg] using sum_pow_shift_invariant x y (-T) hprev

/-! ### 3. Hölder argmax subinterval compression -/

/-- **Hölder argmax subinterval inequality**: if `I₂ : Fin m → Finset ℤ` (`1 ≤ m`) are pairwise
disjoint, there exists `q₀ : Fin m` such that the mixed integral with `(Finset.univ.biUnion I₂)` in
the `(2 * d)`-th power slot is at most `m ^ (2 * d)` times that at `I₂ q₀`. -/
theorem holder_argmax_mixed_integral {θ : ℝ} {m h d n : ℕ} (hm : 1 ≤ m) (I₁ : Finset ℤ)
    (I₂ : Fin m → Finset ℤ) (hdisj : Pairwise fun j k ↦ Disjoint (I₂ j) (I₂ k)) :
    ∃ q₀ : Fin m,
      ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) *
              ‖mixedExpPoly θ n (Finset.univ.biUnion I₂) α β‖ ^ (2 * d) ≤
        (m : ℝ) ^ (2 * d) *
          ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n (I₂ q₀) α β‖ ^ (2 * d) := by
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let Iβ : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  let Iα : Set ℝ := Set.Icc (-1 : ℝ) 1
  let J : Fin m → ℝ := fun q ↦
    ∫ α in Iα, ∫ β in Iβ,
      ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n (I₂ q) α β‖ ^ (2 * d)
  obtain ⟨q₀, -, hq₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) J huniv_ne
  refine ⟨q₀, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp only [mul_zero, pow_zero, mul_one, one_mul]; exact le_rfl
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hp_ge1 : 1 ≤ 2 * d := by omega
    have hpt : ∀ (α : ℝ) (β : Fin n → ℝ),
        ‖mixedExpPoly θ n (Finset.univ.biUnion I₂) α β‖ ^ (2 * d) ≤
          (m : ℝ) ^ (2 * d - 1) * ∑ q : Fin m, ‖mixedExpPoly θ n (I₂ q) α β‖ ^ (2 * d) := by
      intro α β
      have hbi : mixedExpPoly θ n (Finset.univ.biUnion I₂) α β =
          ∑ q : Fin m, mixedExpPoly θ n (I₂ q) α β :=
        mixedExpPoly_biUnion θ n Finset.univ I₂ (fun j _ k _ hjk ↦ hdisj hjk) α β
      have htri : ‖mixedExpPoly θ n (Finset.univ.biUnion I₂) α β‖ ≤
          ∑ q : Fin m, ‖mixedExpPoly θ n (I₂ q) α β‖ := hbi ▸ norm_sum_le _ _
      have hjens := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (Fin m))
        (fun _ ↦ (m : ℝ)⁻¹) (fun q ↦ ‖mixedExpPoly θ n (I₂ q) α β‖)
        (fun _ _ ↦ by positivity)
        (by simp [Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hm_pos.ne'])
        (fun _ _ ↦ norm_nonneg _) (2 * d)
      simp_rw [← Finset.mul_sum] at hjens
      rw [mul_pow, inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul,
        div_le_div_iff₀ (pow_pos hm_pos _) hm_pos] at hjens
      have hpow_le : (∑ q : Fin m, ‖mixedExpPoly θ n (I₂ q) α β‖) ^ (2 * d) ≤
          (m : ℝ) ^ (2 * d - 1) * ∑ q : Fin m, ‖mixedExpPoly θ n (I₂ q) α β‖ ^ (2 * d) := by
        have hsplit : (m : ℝ) ^ (2 * d) = (m : ℝ) ^ (2 * d - 1) * (m : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hp_ge1]
        rw [hsplit] at hjens
        have hmul : (∑ q : Fin m, ‖mixedExpPoly θ n (I₂ q) α β‖) ^ (2 * d) * (m : ℝ) ≤
            ((m : ℝ) ^ (2 * d - 1) * ∑ q : Fin m, ‖mixedExpPoly θ n (I₂ q) α β‖ ^ (2 * d)) *
              (m : ℝ) := by linarith
        exact le_of_mul_le_mul_right hmul hm_pos
      exact (pow_le_pow_left₀ (norm_nonneg _) htri _).trans hpow_le
    have hint_β : ∀ (K : Finset ℤ) (α : ℝ),
        IntegrableOn (fun β : Fin n → ℝ ↦
          ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n K α β‖ ^ (2 * d)) Iβ := by
      intro K α
      have hcont : Continuous (fun β : Fin n → ℝ ↦
          ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n K α β‖ ^ (2 * d)) :=
        (((continuous_mixedExpPoly θ n I₁).comp (continuous_const.prodMk continuous_id)).norm.pow
          _).mul
          (((continuous_mixedExpPoly θ n K).comp (continuous_const.prodMk continuous_id)).norm.pow
            _)
      exact hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hint_α : ∀ K : Finset ℤ,
        IntegrableOn (fun α : ℝ ↦ ∫ β in Iβ,
          ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n K α β‖ ^ (2 * d)) Iα := by
      intro K
      let F : ℝ → (Fin n → ℝ) → ℝ := fun α β ↦
        ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n K α β‖ ^ (2 * d)
      have hF_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) :=
        ((continuous_mixedExpPoly θ n I₁).norm.pow _).mul
          ((continuous_mixedExpPoly θ n K).norm.pow _)
      have hF_bd : ∀ α β, ‖F α β‖ ≤ (I₁.card : ℝ) ^ (2 * h) * (K.card : ℝ) ^ (2 * d) := by
        intro α β
        have hF_nn : 0 ≤ F α β := by dsimp [F]; positivity
        rw [Real.norm_of_nonneg hF_nn]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_mixedExpPoly_le θ n I₁ α β) _)
          (pow_le_pow_left₀ (norm_nonneg _) (norm_mixedExpPoly_le θ n K α β) _)
          (by positivity) (by positivity)
      have hIβ_fin : (volume Iβ) < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
      have : IsFiniteMeasure (volume.restrict Iβ) := ⟨by simpa using hIβ_fin⟩
      have hg_cont : Continuous (fun α : ℝ ↦ ∫ β in Iβ, F α β) :=
        continuous_of_dominated (bound := fun _ ↦ (I₁.card : ℝ) ^ (2 * h) * (K.card : ℝ) ^ (2 * d))
          (fun α ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun α ↦ .of_forall fun β ↦ hF_bd α β) (integrable_const _)
          (.of_forall fun β ↦ hF_cont.comp (continuous_id.prodMk continuous_const))
      exact hg_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hmono_α : ∫ α in Iα, ∫ β in Iβ,
          ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) *
            ‖mixedExpPoly θ n (Finset.univ.biUnion I₂) α β‖ ^ (2 * d) ≤
        ∫ α in Iα, ((m : ℝ) ^ (2 * d - 1) * ∑ q : Fin m, ∫ β in Iβ,
          ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n (I₂ q) α β‖ ^ (2 * d)) := by
      refine setIntegral_mono_on (hint_α _)
        ((integrable_finsetSum Finset.univ fun q _ ↦ hint_α (I₂ q)).const_mul _)
        measurableSet_Icc fun α _ ↦ ?_
      have hmono_β : ∫ β in Iβ, ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) *
            ‖mixedExpPoly θ n (Finset.univ.biUnion I₂) α β‖ ^ (2 * d) ≤
          ∫ β in Iβ, ∑ q : Fin m, (m : ℝ) ^ (2 * d - 1) *
            (‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n (I₂ q) α β‖ ^ (2 * d)) := by
        refine setIntegral_mono_on (hint_β _ α)
          (integrable_finsetSum Finset.univ fun q _ ↦ (hint_β (I₂ q) α).const_mul _)
          (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun β _ ↦ ?_
        have h1 := mul_le_mul_of_nonneg_left (hpt α β) (by positivity :
          0 ≤ ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h))
        refine h1.trans_eq ?_
        rw [← mul_assoc, mul_comm (‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h)), mul_assoc,
          Finset.mul_sum, Finset.mul_sum]
      refine hmono_β.trans_eq ?_
      rw [integral_finsetSum Finset.univ fun q _ ↦ (hint_β (I₂ q) α).const_mul _,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
    rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ hint_α (I₂ q)] at hmono_α
    calc ∫ α in Iα, ∫ β in Iβ,
            ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) *
              ‖mixedExpPoly θ n (Finset.univ.biUnion I₂) α β‖ ^ (2 * d)
        ≤ (m : ℝ) ^ (2 * d - 1) * ∑ q : Fin m, J q := hmono_α
      _ ≤ (m : ℝ) ^ (2 * d - 1) * ∑ _q : Fin m, J q₀ := by
          gcongr with q _; exact hq₀_max q (Finset.mem_univ q)
      _ = (m : ℝ) ^ (2 * d) * J q₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, mul_comm ((m : ℝ) ^ (2 * d - 1)), ← pow_succ',
            Nat.sub_add_cancel hp_ge1]

/-! ### 4. Poulias first-level compression and general degree-slicing step -/

private lemma poulias_rpow_mvt_diff {θ X u v : ℝ} (hθ : 1 < θ) (hX : 1 ≤ X)
    (huX : X ≤ u) (hu2X : u ≤ 2 * X) (hvX : X ≤ v) (hv2X : v ≤ 2 * X) :
    θ * X ^ (θ - 1) * |u - v| ≤ |u ^ θ - v ^ θ| ∧
      |u ^ θ - v ^ θ| ≤ θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1) * |u - v| := by
  have hX_pos : 0 < X := by linarith
  wlog huv : v ≤ u generalizing u v
  · have h := this hvX hv2X huX hu2X (le_of_not_ge huv)
    rwa [abs_sub_comm v u, abs_sub_comm (v ^ θ) (u ^ θ)] at h
  rcases eq_or_lt_of_le huv with rfl | hvu
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ θ) (Set.Icc v u) :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo v u, HasDerivAt (fun x : ℝ ↦ x ^ θ) (θ * t ^ (θ - 1)) t :=
      fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le (lt_of_lt_of_le hX_pos hvX)
        ht.1.le).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ θ)
      (fun t ↦ θ * t ^ (θ - 1)) hvu hcont hderiv
    have hξ_lo : X ≤ ξ := hvX.trans hξ.1.le
    have hξ_hi : ξ ≤ 2 * X := hξ.2.le.trans hu2X
    have hξ_pow_lo : X ^ (θ - 1) ≤ ξ ^ (θ - 1) :=
      Real.rpow_le_rpow hX_pos.le hξ_lo (by linarith)
    have hξ_pow_hi : ξ ^ (θ - 1) ≤ (2 * X) ^ (θ - 1) :=
      Real.rpow_le_rpow (lt_of_lt_of_le hX_pos hξ_lo).le hξ_hi (by linarith)
    have h2X : (2 * X) ^ (θ - 1) = (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1) :=
      Real.mul_rpow zero_le_two hX_pos.le
    have hdiff_eq : u ^ θ - v ^ θ = θ * ξ ^ (θ - 1) * (u - v) := by
      rw [eq_div_iff (sub_ne_zero.mpr hvu.ne')] at hslope
      linarith
    have habs_eq : |u ^ θ - v ^ θ| = θ * ξ ^ (θ - 1) * |u - v| := by
      rw [hdiff_eq, abs_mul, abs_of_pos (mul_pos (by linarith)
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hX_pos hξ_lo) _))]
    rw [habs_eq]
    refine ⟨by gcongr, ?_⟩
    calc θ * ξ ^ (θ - 1) * |u - v|
        ≤ θ * (2 * X) ^ (θ - 1) * |u - v| := by gcongr
      _ = θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1) * |u - v| := by rw [h2X]; ring

private lemma am_gm_three_pow {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {r : ℕ} (hr : 1 ≤ r) :
    a * b * c ^ (2 * r - 2) ≤ a ^ (2 * r) + b ^ (2 * r) + c ^ (2 * r) := by
  let M : ℝ := max a (max b c)
  have hM_nn : 0 ≤ M := le_trans ha (le_max_left _ _)
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hcM : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hpow : M * M * M ^ (2 * r - 2) = M ^ (2 * r) := by
    calc M * M * M ^ (2 * r - 2) = M ^ 2 * M ^ (2 * r - 2) := by ring
      _ = M ^ (2 + (2 * r - 2)) := (pow_add M 2 (2 * r - 2)).symm
      _ = M ^ (2 * r) := by congr 1; omega
  have hM_le : M ^ (2 * r) ≤ a ^ (2 * r) + b ^ (2 * r) + c ^ (2 * r) := by
    rcases le_total a (max b c) with h1 | h1
    · have hM_eq : M = max b c := max_eq_right h1
      rcases le_total b c with h2 | h2
      · have : M = c := by rw [hM_eq, max_eq_right h2]
        rw [this]; linarith [pow_nonneg ha (2 * r), pow_nonneg hb (2 * r)]
      · have : M = b := by rw [hM_eq, max_eq_left h2]
        rw [this]; linarith [pow_nonneg ha (2 * r), pow_nonneg hc (2 * r)]
    · have : M = a := max_eq_left h1
      rw [this]; linarith [pow_nonneg hb (2 * r), pow_nonneg hc (2 * r)]
  calc a * b * c ^ (2 * r - 2)
      ≤ M * M * M ^ (2 * r - 2) := by gcongr
    _ = M ^ (2 * r) := hpow
    _ ≤ a ^ (2 * r) + b ^ (2 * r) + c ^ (2 * r) := hM_le

/-- **Poulias's first-level subinterval compression**: for `θ > 1` and `r ≥ 1`, there exists `C > 0`
such that for every `X ≥ 1` there is a subinterval `(X + q₁ X^{1/2}, min (X + (q₁ + 1) X^{1/2}) 2X]`
(`0 ≤ q₁ ≤ ⌊X^{1/2}⌋₊`) satisfying
$$\int_{-\kappa}^{\kappa} |g(\alpha; X)|^{2r}\,\mathrm{d}\alpha
  \le C \kappa X^{r - 1/2} \int_{-1}^{1} |g(\alpha; I_1)|^{2r}\,\mathrm{d}\alpha$$
for all `κ ≥ 1`. -/
theorem poulias_first_level_compression {θ : ℝ} (hθ : 1 < θ) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
      ∃ q₁ : ℕ, q₁ ≤ ⌊X ^ (1 / 2 : ℝ)⌋₊ ∧
        let a := X + (q₁ : ℝ) * X ^ (1 / 2 : ℝ)
        let b := min (a + X ^ (1 / 2 : ℝ)) (2 * X)
        X ≤ a ∧ a ≤ b ∧ b ≤ 2 * X ∧ b - a ≤ X ^ (1 / 2 : ℝ) ∧
        (∀ κ : ℝ, 1 ≤ κ →
          ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
            C * κ * X ^ ((r : ℝ) - 1 / 2) *
              ∫ α in Set.Icc (-1 : ℝ) 1,
                ‖realExpSumOn θ (intFinsetIoc a b) α‖ ^ (2 * r)) := by
  let i₀ : Fin r := ⟨0, hr⟩
  let z0 : Fin 1 := ⟨0, zero_lt_one⟩
  let C₀ : ℝ := (1 / 2 + (r : ℝ) * θ * (2 : ℝ) ^ (θ - 1)) / θ
  let K₀ : ℕ := ⌈C₀⌉₊ + 1
  let K_tot : ℝ :=
    (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (2 : ℝ) ^ (2 * (r - 1)) *
      (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (2 * (K₀ : ℝ) + 1) * 2 * 3
  refine ⟨K_tot, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hX_half_pos : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX_pos _
  have hX_half_ge1 : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hdiv : X / X ^ (1 / 2 : ℝ) = X ^ (1 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one X]
    rw [← Real.rpow_sub hX_pos]; norm_num
  obtain ⟨m, a, b, hm1, hm_le, hab_props, hdisj, hunion⟩ :=
    subintervalGrid_exists (A := X) (B := 2 * X) (L := X) (ℓ := X ^ (1 / 2 : ℝ))
      (by linarith) (by linarith) hX_half_pos
  have hm_real_le : (m : ℝ) ≤ 2 * X ^ (1 / 2 : ℝ) := by
    have h1 : (m : ℝ) ≤ (⌊X / X ^ (1 / 2 : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hm_le
    rw [hdiv] at h1
    linarith [Nat.floor_le (by positivity : 0 ≤ X ^ (1 / 2 : ℝ))]
  let I : Finset ℤ := intFinsetIoc X (2 * X)
  let J : Fin m → Finset ℤ := fun q ↦ intFinsetIoc (a q) (b q)
  have hI_eq : I = Finset.univ.biUnion J := hunion
  have hstep1 : ∃ q₀ : Fin m,
      (mixedMomentDiagCount θ r 0 I (1 / 2) 0 : ℝ) ≤
        (Real.pi ^ 2 / 4) * (Real.pi ^ 2 / 2) * (m : ℝ) ^ (2 * (r - 1)) *
          (mixedMomentIntervalCount θ r 1 0 I (J q₀) (1 / 2) 0 : ℝ) := by
    rw [← mixedMomentIntervalCount_self_eq_diag θ hr I (1 / 2) 0]
    have hint1 :=
      mixedMomentIntervalCount_zero_deg_le_integral θ hr I I (by norm_num : (0 : ℝ) < 1 / 2) 0
    rw [show (2 * (1 / 2 : ℝ))⁻¹ = 1 by norm_num] at hint1
    have hhold : ∃ q₀ : Fin m,
        ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I α‖ ^ (2 * 1) *
            ‖realExpSumOn θ I α‖ ^ (2 * (r - 1)) ≤
          (m : ℝ) ^ (2 * (r - 1)) *
            ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I α‖ ^ (2 * 1) *
              ‖realExpSumOn θ (J q₀) α‖ ^ (2 * (r - 1)) := by
      obtain ⟨q₀, hq₀⟩ := holder_argmax_mixed_integral (θ := θ) (h := 1) (d := r - 1) (n := 0)
        hm1 I J hdisj
      refine ⟨q₀, ?_⟩
      have heq1 : ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I α‖ ^ (2 * 1) *
            ‖realExpSumOn θ I α‖ ^ (2 * (r - 1)) =
          ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ _β in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ 0 I α _β‖ ^ (2 * 1) *
                ‖mixedExpPoly θ 0 (Finset.univ.biUnion J) α _β‖ ^ (2 * (r - 1)) := by
        refine setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_
        have hvol : (volume : Measure (Fin 0 → ℝ)).real
            (Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1)) = 1 := by
          rw [measureReal_def, volume_pi, Measure.pi_pi]; simp
        have hconst : (fun β : Fin 0 → ℝ ↦ ‖mixedExpPoly θ 0 I α β‖ ^ (2 * 1) *
              ‖mixedExpPoly θ 0 (Finset.univ.biUnion J) α β‖ ^ (2 * (r - 1))) =
            fun _ ↦ ‖realExpSumOn θ I α‖ ^ (2 * 1) * ‖realExpSumOn θ I α‖ ^ (2 * (r - 1)) := by
          ext β; rw [mixedExpPoly_zero_deg, mixedExpPoly_zero_deg, ← hI_eq]
        rw [hconst, setIntegral_const, hvol, one_smul]
      have heq2 : ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I α‖ ^ (2 * 1) *
            ‖realExpSumOn θ (J q₀) α‖ ^ (2 * (r - 1)) =
          ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ _β in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ 0 I α _β‖ ^ (2 * 1) *
                ‖mixedExpPoly θ 0 (J q₀) α _β‖ ^ (2 * (r - 1)) := by
        refine setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_
        have hvol : (volume : Measure (Fin 0 → ℝ)).real
            (Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1)) = 1 := by
          rw [measureReal_def, volume_pi, Measure.pi_pi]; simp
        have hconst : (fun β : Fin 0 → ℝ ↦ ‖mixedExpPoly θ 0 I α β‖ ^ (2 * 1) *
              ‖mixedExpPoly θ 0 (J q₀) α β‖ ^ (2 * (r - 1))) =
            fun _ ↦ ‖realExpSumOn θ I α‖ ^ (2 * 1) * ‖realExpSumOn θ (J q₀) α‖ ^ (2 * (r - 1)) := by
          ext β; rw [mixedExpPoly_zero_deg, mixedExpPoly_zero_deg]
        rw [hconst, setIntegral_const, hvol, one_smul]
      rw [heq1, heq2]; exact hq₀
    obtain ⟨q₀, hq₀⟩ := hhold
    have hint2 := integral_le_mixedMomentIntervalCount_zero_deg θ hr I (J q₀)
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (2 * (1 / 2 : ℝ))⁻¹ = 1 by norm_num] at hint2
    have hcnt2 : ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I α‖ ^ (2 * 1) *
          ‖realExpSumOn θ (J q₀) α‖ ^ (2 * (r - 1)) ≤
        (Real.pi ^ 2 / 2) * (mixedMomentIntervalCount θ r 1 0 I (J q₀) (1 / 2) 0 : ℝ) := by
      linarith
    refine ⟨q₀, ?_⟩
    calc (mixedMomentIntervalCount θ r 1 0 I I (1 / 2) 0 : ℝ)
        ≤ (Real.pi ^ 2 / 4) * ∫ α in Set.Icc (-1 : ℝ) 1,
            ‖realExpSumOn θ I α‖ ^ (2 * 1) * ‖realExpSumOn θ I α‖ ^ (2 * (r - 1)) := by
          linarith
      _ ≤ (Real.pi ^ 2 / 4) * ((m : ℝ) ^ (2 * (r - 1)) *
            ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I α‖ ^ (2 * 1) *
              ‖realExpSumOn θ (J q₀) α‖ ^ (2 * (r - 1))) := by gcongr
      _ ≤ (Real.pi ^ 2 / 4) * ((m : ℝ) ^ (2 * (r - 1)) *
            ((Real.pi ^ 2 / 2) * (mixedMomentIntervalCount θ r 1 0 I (J q₀) (1 / 2) 0 : ℝ))) := by
          gcongr
      _ = (Real.pi ^ 2 / 4) * (Real.pi ^ 2 / 2) * (m : ℝ) ^ (2 * (r - 1)) *
            (mixedMomentIntervalCount θ r 1 0 I (J q₀) (1 / 2) 0 : ℝ) := by ring
  obtain ⟨q₀, hq₀_step⟩ := hstep1
  let Sol := mixedMomentSolFinset θ r 1 0
    ((Fintype.piFinset fun _ : Fin 1 ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin 1 ↦ I))
    (J q₀) (1 / 2) 0
  have hclose : ∀ p ∈ Sol, |(p.1 i₀ : ℝ) - (p.2 i₀ : ℝ)| ≤ C₀ * X ^ (1 / 2 : ℝ) := by
    intro p hp
    rw [mem_mixedMomentSolFinset_of_le hr] at hp
    rcases hp with ⟨hpI, hpJ, hδ, -⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hpI
    have hx0 : X ≤ (p.1 i₀ : ℝ) ∧ (p.1 i₀ : ℝ) ≤ 2 * X := by
      have h := mem_intFinsetIoc.mp (hpI.1 z0); exact ⟨h.1.le, h.2⟩
    have hy0 : X ≤ (p.2 i₀ : ℝ) ∧ (p.2 i₀ : ℝ) ≤ 2 * X := by
      have h := mem_intFinsetIoc.mp (hpI.2 z0); exact ⟨h.1.le, h.2⟩
    have htail_bd : ∀ i : Fin r, 1 ≤ i.val →
        |(p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ| ≤ θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1 / 2 : ℝ) := by
      intro i hi
      have hxi_mem := mem_intFinsetIoc.mp (hpJ i hi).1
      have hyi_mem := mem_intFinsetIoc.mp (hpJ i hi).2
      have hprop := hab_props q₀
      have hxiX : X ≤ (p.1 i : ℝ) ∧ (p.1 i : ℝ) ≤ 2 * X :=
        ⟨hprop.2.2.1.trans hxi_mem.1.le, hxi_mem.2.trans hprop.2.2.2.2.1⟩
      have hyiX : X ≤ (p.2 i : ℝ) ∧ (p.2 i : ℝ) ≤ 2 * X :=
        ⟨hprop.2.2.1.trans hyi_mem.1.le, hyi_mem.2.trans hprop.2.2.2.2.1⟩
      have hmvt := (poulias_rpow_mvt_diff hθ hX hxiX.1 hxiX.2 hyiX.1 hyiX.2).2
      have hdiff_le : |(p.1 i : ℝ) - (p.2 i : ℝ)| ≤ X ^ (1 / 2 : ℝ) := by
        rw [abs_le]; exact ⟨by linarith [hprop.2.2.2.2.2], by linarith [hprop.2.2.2.2.2]⟩
      have hexp_eq : X ^ (θ - 1) * X ^ (1 / 2 : ℝ) = X ^ (θ - 1 / 2 : ℝ) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      calc |(p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ|
          ≤ θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1) * |(p.1 i : ℝ) - (p.2 i : ℝ)| := hmvt
        _ ≤ θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1) * X ^ (1 / 2 : ℝ) := by gcongr
        _ = θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1 / 2 : ℝ) := by rw [mul_assoc, hexp_eq]
    let tailSet : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ 1 ≤ i.val
    have hsplit0 : ∑ i : Fin r, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) =
        ((p.1 i₀ : ℝ) ^ θ - (p.2 i₀ : ℝ) ^ θ) +
          ∑ i ∈ tailSet, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) := by
      have h0_not : i₀ ∉ tailSet := by simp [tailSet, i₀]
      have huniv : (Finset.univ : Finset (Fin r)) = insert i₀ tailSet := by
        ext i; simp only [tailSet, i₀, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
          true_and, Fin.ext_iff]
        refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
        rcases Nat.eq_zero_or_pos i.val with h0 | h1
        · exact Or.inl h0
        · exact Or.inr h1
      conv_lhs => rw [huniv, Finset.sum_insert h0_not]
    have hcard_tail : (tailSet.card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
    have h0_diff : |(p.1 i₀ : ℝ) ^ θ - (p.2 i₀ : ℝ) ^ θ| ≤
        (1 / 2 + (r : ℝ) * θ * (2 : ℝ) ^ (θ - 1)) * X ^ (θ - 1 / 2 : ℝ) := by
      have htail_sum : |∑ i ∈ tailSet, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)| ≤
          (r : ℝ) * θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1 / 2 : ℝ) := by
        calc |∑ i ∈ tailSet, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)|
            ≤ ∑ i ∈ tailSet, |(p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ tailSet, θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1 / 2 : ℝ) :=
              Finset.sum_le_sum fun i hi ↦ htail_bd i (Finset.mem_filter.mp hi).2
          _ = (tailSet.card : ℝ) * (θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1 / 2 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (r : ℝ) * (θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_tail (by positivity)
          _ = (r : ℝ) * θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1 / 2 : ℝ) := by ring
      have hX_th_ge1 : 1 ≤ X ^ (θ - 1 / 2 : ℝ) := Real.one_le_rpow hX (by linarith)
      have htri : |(p.1 i₀ : ℝ) ^ θ - (p.2 i₀ : ℝ) ^ θ| ≤
          |∑ i : Fin r, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)| +
            |∑ i ∈ tailSet, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)| := by
        have hsub : (p.1 i₀ : ℝ) ^ θ - (p.2 i₀ : ℝ) ^ θ =
            (∑ i : Fin r, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)) -
              ∑ i ∈ tailSet, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) := by linarith [hsplit0]
        rw [hsub]; exact abs_sub _ _
      calc |(p.1 i₀ : ℝ) ^ θ - (p.2 i₀ : ℝ) ^ θ|
          ≤ 1 / 2 * X ^ (θ - 1 / 2 : ℝ) +
              (r : ℝ) * θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1 / 2 : ℝ) := by
            nlinarith [hδ.le, htail_sum]
        _ = (1 / 2 + (r : ℝ) * θ * (2 : ℝ) ^ (θ - 1)) * X ^ (θ - 1 / 2 : ℝ) := by ring
    have hlow_mvt := (poulias_rpow_mvt_diff hθ hX hx0.1 hx0.2 hy0.1 hy0.2).1
    have hden_pos : 0 < θ * X ^ (θ - 1) := by positivity
    calc |(p.1 i₀ : ℝ) - (p.2 i₀ : ℝ)|
        ≤ |((p.1 i₀ : ℝ) ^ θ - (p.2 i₀ : ℝ) ^ θ)| / (θ * X ^ (θ - 1)) :=
          (le_div_iff₀' hden_pos).mpr hlow_mvt
      _ ≤ ((1 / 2 + (r : ℝ) * θ * (2 : ℝ) ^ (θ - 1)) * X ^ (θ - 1 / 2 : ℝ)) /
            (θ * X ^ (θ - 1)) := by gcongr
      _ = C₀ * X ^ (1 / 2 : ℝ) := by
          have hexp : X ^ (θ - 1 / 2 : ℝ) / X ^ (θ - 1) = X ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_sub hX_pos]; congr 1; ring
          rw [mul_div_mul_comm, hexp]
  let P_close : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun qq ↦ |(qq.1.val : ℤ) - (qq.2.val : ℤ)| ≤ (K₀ : ℤ)
  let S_pair : Fin m × Fin m → Finset ((Fin 1 → ℤ) × (Fin 1 → ℤ)) := fun qq ↦
    (Fintype.piFinset fun _ : Fin 1 ↦ J qq.1) ×ˢ (Fintype.piFinset fun _ : Fin 1 ↦ J qq.2)
  have hSol_sub : Sol ⊆ P_close.biUnion fun qq ↦
      mixedMomentSolFinset θ r 1 0 (S_pair qq) (J q₀) (1 / 2) 0 := by
    intro p hp
    have hcl := hclose p hp
    rw [mem_mixedMomentSolFinset_of_le hr] at hp
    rcases hp with ⟨hpI, hpJ, hδ, hn⟩
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hpI
    have hx_u : p.1 i₀ ∈ Finset.univ.biUnion J := hI_eq ▸ hpI.1 z0
    have hy_u : p.2 i₀ ∈ Finset.univ.biUnion J := hI_eq ▸ hpI.2 z0
    rcases Finset.mem_biUnion.mp hx_u with ⟨q₁, -, hxq₁⟩
    rcases Finset.mem_biUnion.mp hy_u with ⟨q₂, -, hyq₂⟩
    have hmem1 := mem_intFinsetIoc.mp hxq₁
    have hmem2 := mem_intFinsetIoc.mp hyq₂
    have ha1 := (hab_props q₁).1
    have hb1 := (hab_props q₁).2.2.2.2.2
    have ha2 := (hab_props q₂).1
    have hb2 := (hab_props q₂).2.2.2.2.2
    have hqq_dist : |(q₁.val : ℝ) - (q₂.val : ℝ)| ≤ C₀ + 1 := by
      have hxlo : X + (q₁.val : ℝ) * X ^ (1 / 2 : ℝ) < (p.1 i₀ : ℝ) := ha1 ▸ hmem1.1
      have hyhi : (p.2 i₀ : ℝ) ≤ X + (q₂.val : ℝ) * X ^ (1 / 2 : ℝ) + X ^ (1 / 2 : ℝ) := by
        linarith
      have hxhi : (p.1 i₀ : ℝ) ≤ X + (q₁.val : ℝ) * X ^ (1 / 2 : ℝ) + X ^ (1 / 2 : ℝ) := by
        linarith
      have hylo : X + (q₂.val : ℝ) * X ^ (1 / 2 : ℝ) < (p.2 i₀ : ℝ) := ha2 ▸ hmem2.1
      have h1 :
          ((q₁.val : ℝ) - (q₂.val : ℝ) - 1) * X ^ (1 / 2 : ℝ) < (p.1 i₀ : ℝ) - (p.2 i₀ : ℝ) := by
        nlinarith
      have h2 :
          (p.1 i₀ : ℝ) - (p.2 i₀ : ℝ) < ((q₁.val : ℝ) - (q₂.val : ℝ) + 1) * X ^ (1 / 2 : ℝ) := by
        nlinarith
      have hcl_pair := abs_le.mp hcl
      have hdiv1 : (q₁.val : ℝ) - (q₂.val : ℝ) - 1 ≤ C₀ := by
        have hmul : ((q₁.val : ℝ) - (q₂.val : ℝ) - 1) * X ^ (1 / 2 : ℝ) ≤
            C₀ * X ^ (1 / 2 : ℝ) := by linarith [hcl_pair.2]
        exact le_of_mul_le_mul_right hmul hX_half_pos
      have hdiv2 : -((q₁.val : ℝ) - (q₂.val : ℝ)) - 1 ≤ C₀ := by
        have hmul : (-((q₁.val : ℝ) - (q₂.val : ℝ)) - 1) * X ^ (1 / 2 : ℝ) ≤
            C₀ * X ^ (1 / 2 : ℝ) := by nlinarith [hcl_pair.1]
        exact le_of_mul_le_mul_right hmul hX_half_pos
      rw [abs_le]; constructor <;> linarith
    have hqq_int : |(q₁.val : ℤ) - (q₂.val : ℤ)| ≤ (K₀ : ℤ) := by
      have hleR : (|(q₁.val : ℤ) - (q₂.val : ℤ)| : ℝ) ≤ (K₀ : ℝ) := by
        push_cast
        have hC0_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
        have hceil := Nat.le_ceil C₀
        dsimp [K₀]; push_cast; linarith
      exact_mod_cast hleR
    refine Finset.mem_biUnion.mpr ⟨(q₁, q₂),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqq_int⟩, ?_⟩
    rw [mem_mixedMomentSolFinset_of_le hr]
    refine ⟨?_, hpJ, hδ, hn⟩
    simp only [S_pair, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨fun i ↦ by fin_cases i; exact hxq₁, fun i ↦ by fin_cases i; exact hyq₂⟩
  have hP_close_card : (P_close.card : ℝ) ≤ (2 * (K₀ : ℝ) + 1) * (m : ℝ) := by
    have hsub : P_close ⊆ (Finset.univ : Finset (Fin m)).biUnion fun q₁ ↦
        (Finset.Icc ((q₁.val : ℤ) - K₀) ((q₁.val : ℤ) + K₀)).image fun z ↦
          if hz : 0 ≤ z ∧ z.toNat < m then (q₁, ⟨z.toNat, hz.2⟩) else (q₁, q₁) := by
      rintro ⟨q₁, q₂⟩ hqq
      rw [Finset.mem_filter] at hqq
      have hqq_pair := abs_le.mp hqq.2
      refine Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨(q₂.val : ℤ), Finset.mem_Icc.mpr ⟨by linarith [hqq_pair.2], by linarith [hqq_pair.1]⟩,
          ?_⟩⟩
      simp [Int.toNat_natCast, q₂.isLt]
    have hcard_le : P_close.card ≤ ∑ _q₁ : Fin m, (2 * K₀ + 1) := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun q₁ _ ↦ (Finset.card_image_le.trans ?_)
      rw [Int.card_Icc]; omega
    have hcast : (P_close.card : ℝ) ≤ (m : ℝ) * (2 * (K₀ : ℝ) + 1) := by
      exact_mod_cast hcard_le.trans_eq (by simp [Finset.card_univ, Fintype.card_fin])
    linarith
  let Iα : Set ℝ := Set.Icc (-1 : ℝ) 1
  let K_int : Fin m → ℝ := fun q ↦ ∫ α in Iα, ‖realExpSumOn θ (J q) α‖ ^ (2 * r)
  obtain ⟨q₁, -, hq₁_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m)) K_int
    ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
  have hpair_bd : ∀ qq : Fin m × Fin m,
      (mixedMomentCount θ r 1 0 (S_pair qq) (J q₀) (1 / 2) 0 : ℝ) ≤
        (Real.pi ^ 2 / 4) * (3 * K_int q₁) := by
    intro qq
    have hint := mixedMomentCount_zero_deg_le_integral θ hr (S_pair qq) (J q₀)
      (by norm_num : (0 : ℝ) < 1 / 2) 0
    rw [show (2 * (1 / 2 : ℝ))⁻¹ = 1 by norm_num] at hint
    have hpoly_eq : ∀ α : ℝ,
        ‖mixedExpPolySet θ 1 0 (S_pair qq) α Fin.elim0‖ =
          ‖realExpSumOn θ (J qq.1) α‖ * ‖realExpSumOn θ (J qq.2) α‖ := by
      intro α
      rw [mixedExpPolySet_def]
      let eqv : ((Fin 1 → ℤ) × (Fin 1 → ℤ)) ≃ (ℤ × ℤ) :=
        { toFun := fun p ↦ (p.1 z0, p.2 z0)
          invFun := fun uv ↦ (fun _ ↦ uv.1, fun _ ↦ uv.2)
          left_inv := fun p ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
            (funext fun i ↦ by fin_cases i; rfl)
          right_inv := fun uv ↦ Prod.ext rfl rfl }
      have heq_sum : ∑ p ∈ S_pair qq,
            stdExp (α * ∑ i : Fin 1, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) +
              ∑ j : Fin 0, Fin.elim0 j * ∑ i : Fin 1,
                ((p.1 i : ℝ) ^ (j.val + 1) - (p.2 i : ℝ) ^ (j.val + 1))) =
          realExpSumOn θ (J qq.1) α * star (realExpSumOn θ (J qq.2) α) := by
        rw [realExpSumOn_def, realExpSumOn_def, star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_equiv eqv ?_ ?_
        · intro p
          simp only [S_pair, eqv, Equiv.coe_fn_mk, Finset.mem_product, Fintype.mem_piFinset]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 z0, h2 z0⟩,
            fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by fin_cases i; exact h1, fun i ↦ by fin_cases i; exact h2⟩⟩
        · intro p _
          simp only [eqv, z0, Equiv.coe_fn_mk, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
            Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
          rw [mul_sub, stdExp_sub, div_eq_mul_inv, ← stdExp_neg, ← star_stdExp]
          rfl
      rw [heq_sum, norm_mul, norm_star]
    have hi_term :
        ∀ q : Fin m, IntegrableOn (fun α : ℝ ↦ ‖realExpSumOn θ (J q) α‖ ^ (2 * r)) Iα :=
      fun q ↦ ((continuous_realExpSumOn θ (J q)).norm.pow _).continuousOn.integrableOn_compact
        isCompact_Icc
    have hmono : ∫ α in Iα, ‖mixedExpPolySet θ 1 0 (S_pair qq) α Fin.elim0‖ *
          ‖realExpSumOn θ (J q₀) α‖ ^ (2 * (r - 1)) ≤
        K_int qq.1 + K_int qq.2 + K_int q₀ := by
      have hi1 : IntegrableOn (fun α : ℝ ↦ ‖mixedExpPolySet θ 1 0 (S_pair qq) α Fin.elim0‖ *
            ‖realExpSumOn θ (J q₀) α‖ ^ (2 * (r - 1))) Iα :=
        (((continuous_mixedExpPolySet θ 1 0 (S_pair qq)).comp
          (continuous_id.prodMk continuous_const)).norm.mul
          ((continuous_realExpSumOn θ (J q₀)).norm.pow _)).continuousOn.integrableOn_compact
          isCompact_Icc
      have h1 : ∫ α in Iα, ‖mixedExpPolySet θ 1 0 (S_pair qq) α Fin.elim0‖ *
            ‖realExpSumOn θ (J q₀) α‖ ^ (2 * (r - 1)) ≤
          ∫ α in Iα, ((‖realExpSumOn θ (J qq.1) α‖ ^ (2 * r) +
            ‖realExpSumOn θ (J qq.2) α‖ ^ (2 * r)) + ‖realExpSumOn θ (J q₀) α‖ ^ (2 * r)) := by
        refine setIntegral_mono_on hi1 (((hi_term qq.1).add (hi_term qq.2)).add (hi_term q₀))
          measurableSet_Icc fun α _ ↦ ?_
        rw [hpoly_eq α, show 2 * (r - 1) = 2 * r - 2 by omega]
        exact am_gm_three_pow (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hr
      refine h1.trans_eq ?_
      have hadd1 := integral_add (μ := volume.restrict Iα)
        ((hi_term qq.1).add (hi_term qq.2)) (hi_term q₀)
      have hadd2 := integral_add (μ := volume.restrict Iα) (hi_term qq.1) (hi_term qq.2)
      dsimp only [Pi.add_apply] at hadd1 hadd2
      rw [hadd1, hadd2]
    have hsum_le : K_int qq.1 + K_int qq.2 + K_int q₀ ≤ 3 * K_int q₁ := by
      have h1 := hq₁_max qq.1 (Finset.mem_univ _)
      have h2 := hq₁_max qq.2 (Finset.mem_univ _)
      have h3 := hq₁_max q₀ (Finset.mem_univ _)
      dsimp [K_int] at h1 h2 h3 ⊢; linarith
    calc (mixedMomentCount θ r 1 0 (S_pair qq) (J q₀) (1 / 2) 0 : ℝ)
        ≤ (Real.pi ^ 2 / 4) * ∫ α in Iα, ‖mixedExpPolySet θ 1 0 (S_pair qq) α Fin.elim0‖ *
            ‖realExpSumOn θ (J q₀) α‖ ^ (2 * (r - 1)) := by linarith
      _ ≤ (Real.pi ^ 2 / 4) * (K_int qq.1 + K_int qq.2 + K_int q₀) := by
          gcongr
      _ ≤ (Real.pi ^ 2 / 4) * (3 * K_int q₁) := by gcongr
  have hSol_card : (mixedMomentIntervalCount θ r 1 0 I (J q₀) (1 / 2) 0 : ℝ) ≤
      (2 * (K₀ : ℝ) + 1) * (m : ℝ) * ((Real.pi ^ 2 / 4) * (3 * K_int q₁)) := by
    have hnat : mixedMomentIntervalCount θ r 1 0 I (J q₀) (1 / 2) 0 ≤
        ∑ qq ∈ P_close, mixedMomentCount θ r 1 0 (S_pair qq) (J q₀) (1 / 2) 0 := by
      rw [mixedMomentIntervalCount_def, mixedMomentCount_def]
      change Sol.card ≤ _
      exact (Finset.card_le_card hSol_sub).trans Finset.card_biUnion_le
    have hreal : (mixedMomentIntervalCount θ r 1 0 I (J q₀) (1 / 2) 0 : ℝ) ≤
        ∑ qq ∈ P_close, (mixedMomentCount θ r 1 0 (S_pair qq) (J q₀) (1 / 2) 0 : ℝ) := by
      exact_mod_cast hnat
    have hK_nn : 0 ≤ (Real.pi ^ 2 / 4) * (3 * K_int q₁) :=
      mul_nonneg (by positivity)
        (mul_nonneg zero_le_three (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity))
    calc (mixedMomentIntervalCount θ r 1 0 I (J q₀) (1 / 2) 0 : ℝ)
        ≤ ∑ _qq ∈ P_close, ((Real.pi ^ 2 / 4) * (3 * K_int q₁)) :=
          hreal.trans (Finset.sum_le_sum fun qq _ ↦ hpair_bd qq)
      _ = (P_close.card : ℝ) * ((Real.pi ^ 2 / 4) * (3 * K_int q₁)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (K₀ : ℝ) + 1) * (m : ℝ) * ((Real.pi ^ 2 / 4) * (3 * K_int q₁)) :=
          mul_le_mul_of_nonneg_right hP_close_card hK_nn
  have hm_pow_bd : (m : ℝ) ^ (2 * (r - 1)) * (m : ℝ) ≤
      (2 : ℝ) ^ (2 * (r - 1)) * 2 * X ^ ((r : ℝ) - 1 / 2) := by
    have hm_pow1 : (m : ℝ) ^ (2 * (r - 1)) ≤ (2 * X ^ (1 / 2 : ℝ)) ^ (2 * (r - 1)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm_real_le _
    have hX_pow_eq : (X ^ (1 / 2 : ℝ)) ^ (2 * (r - 1)) * X ^ (1 / 2 : ℝ) =
        X ^ ((r : ℝ) - 1 / 2) := by
      rw [← Real.rpow_natCast (X ^ (1 / 2 : ℝ)) (2 * (r - 1)), ← Real.rpow_mul hX_pos.le,
        ← Real.rpow_add hX_pos]
      congr 1
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        exact_mod_cast (by omega : (r - 1 : ℤ) = r - 1)
      push_cast; rw [hcast]; ring
    calc (m : ℝ) ^ (2 * (r - 1)) * (m : ℝ)
        ≤ (2 * X ^ (1 / 2 : ℝ)) ^ (2 * (r - 1)) * (2 * X ^ (1 / 2 : ℝ)) :=
          mul_le_mul hm_pow1 hm_real_le (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (2 * (r - 1)) * 2 *
            ((X ^ (1 / 2 : ℝ)) ^ (2 * (r - 1)) * X ^ (1 / 2 : ℝ)) := by
          rw [mul_pow]; ring
      _ = (2 : ℝ) ^ (2 * (r - 1)) * 2 * X ^ ((r : ℝ) - 1 / 2) := by rw [hX_pow_eq]
  have hprop1 := hab_props q₁
  have hq₁_le : q₁.val ≤ ⌊X ^ (1 / 2 : ℝ)⌋₊ := by
    have hlt : q₁.val < ⌊X / X ^ (1 / 2 : ℝ)⌋₊ + 1 := q₁.isLt.trans_le hm_le
    rw [hdiv] at hlt; omega
  refine ⟨q₁.val, hq₁_le, ?_⟩
  dsimp only
  rw [← hprop1.1, ← hprop1.2.1]
  refine ⟨hprop1.2.2.1, hprop1.2.2.2.1, hprop1.2.2.2.2.1, hprop1.2.2.2.2.2, fun κ hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hint_κ := integral_Icc_realExpSum_le_mixedMomentDiagCount θ X r hκ_pos
  have hdiag_mono :
      mixedMomentDiagCount θ r 0 I (2 * κ)⁻¹ 0 ≤ mixedMomentDiagCount θ r 0 I (1 / 2) 0 :=
    mixedMomentDiagCount_mono Finset.Subset.rfl
      (by rw [one_div]; exact (inv_le_inv₀ (by positivity) two_pos).mpr (by linarith))
  have hint_half : ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
      (Real.pi ^ 2 / 2) * κ * (mixedMomentDiagCount θ r 0 I (1 / 2) 0 : ℝ) :=
    hint_κ.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hdiag_mono) (by positivity))
  have hK_int_nn : 0 ≤ K_int q₁ := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity
  calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
      ≤ (Real.pi ^ 2 / 2) * κ * (mixedMomentDiagCount θ r 0 I (1 / 2) 0 : ℝ) := hint_half
    _ ≤ (Real.pi ^ 2 / 2) * κ *
          ((Real.pi ^ 2 / 4) * (Real.pi ^ 2 / 2) * (m : ℝ) ^ (2 * (r - 1)) *
            ((2 * (K₀ : ℝ) + 1) * (m : ℝ) * ((Real.pi ^ 2 / 4) * (3 * K_int q₁)))) := by
          gcongr
          exact hq₀_step.trans (mul_le_mul_of_nonneg_left hSol_card (by positivity))
    _ = (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) *
          (2 * (K₀ : ℝ) + 1) * 3 * κ * ((m : ℝ) ^ (2 * (r - 1)) * (m : ℝ)) * K_int q₁ := by ring
    _ ≤ (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) *
          (2 * (K₀ : ℝ) + 1) * 3 * κ *
          ((2 : ℝ) ^ (2 * (r - 1)) * 2 * X ^ ((r : ℝ) - 1 / 2)) * K_int q₁ := by gcongr
    _ = K_tot * κ * X ^ ((r : ℝ) - 1 / 2) * K_int q₁ := by dsimp [K_tot]; ring

/-- **Degree-slicing bound on short subintervals**: when `1 ≤ d`, `(d : ℝ) ≤ θ`, `1 ≤ r₀`, `2 ≤ X`,
and `(a, b] ⊆ [X, 2X]` has width `b - a ≤ X ^ ((d + 1)⁻¹)`, Taylor expansion of degree `d` bounds
$|\sum_{i=1}^{r_0} (x_i^d - y_i^d)| \le M = O_{\theta,d,r_0}(1)$ on solutions in
`mixedMomentDiagCount θ r₀ (d - 1) (intFinsetIoc a b) (1 / 2) 0`, upgrading the mixed polynomial
degree from `d - 1` to `d`. -/
theorem mixedMomentDiagCount_slice_succ {θ : ℝ} {d r₀ : ℕ}
    (hd1 : 1 ≤ d) (hdθ : (d : ℝ) ≤ θ) :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X → ∀ a b : ℝ, X ≤ a → a ≤ b → b ≤ 2 * X →
      b - a ≤ X ^ ((d + 1 : ℝ)⁻¹) →
      (mixedMomentDiagCount θ r₀ (d - 1) (intFinsetIoc a b) (1 / 2) 0 : ℝ) ≤
        C * ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ d (intFinsetIoc a b) α β‖ ^ (2 * r₀) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hbin_pos : 0 < realBinom θ d := realBinom_pos_of_lt (by linarith)
  let Crem : ℝ := (d + 1 : ℝ) * |realBinom θ (d + 1)| *
    max (2 ^ (-(θ - (d + 1 : ℝ)))) (2 ^ (θ - (d + 1 : ℝ)))
  let B_rem : ℝ := 2 * (r₀ : ℝ) * Crem * (2 : ℝ) ^ (d + 1)
  let B_all : ℝ := (1 / 2 + B_rem) * (2 : ℝ) ^ (θ - (d : ℝ)) / realBinom θ d
  let M : ℕ := ⌈B_all⌉₊
  refine ⟨(2 * (M : ℝ) + 1) * (Real.pi ^ 2 / 4), by positivity,
    fun X hX a b haX hab hb2X hlen ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hM_bound : ∀ p ∈ mixedMomentSolFinset θ r₀ r₀ (d - 1)
      ((Fintype.piFinset fun _ : Fin r₀ ↦ intFinsetIoc a b) ×ˢ
        (Fintype.piFinset fun _ : Fin r₀ ↦ intFinsetIoc a b))
      (intFinsetIoc a b) (1 / 2) 0,
      |∑ i : Fin r₀, (p.1 i ^ d - p.2 i ^ d)| ≤ (M : ℤ) := by
    intro p hp
    rw [mem_mixedMomentSolFinset_of_le le_rfl] at hp
    rcases hp with ⟨hpI, -, hδ, hpoly⟩
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hpI
    let T : ℤ := ⌊a⌋
    have hT_le_a : (T : ℝ) ≤ a := Int.floor_le a
    have ha_lt_T1 : a < (T : ℝ) + 1 := Int.lt_floor_add_one a
    have hT_lo : X / 2 ≤ (T : ℝ) := by linarith
    have hT_hi : (T : ℝ) ≤ 2 * X := by linarith
    let Y : ℝ := 2 * X ^ ((d + 1 : ℝ)⁻¹)
    have hX_inv_ge1 : 1 ≤ X ^ ((d + 1 : ℝ)⁻¹) := Real.one_le_rpow hX1 (by positivity)
    have hcoord : ∀ z ∈ intFinsetIoc a b,
        X / 2 ≤ (z : ℝ) ∧ (z : ℝ) ≤ 2 * X ∧ |(z : ℝ) - (T : ℝ)| ≤ Y := by
      intro z hz
      rcases mem_intFinsetIoc.mp hz with ⟨haz, hzb⟩
      have hz_gt_T : (T : ℝ) < (z : ℝ) := lt_of_le_of_lt hT_le_a haz
      have hz_sub : (z : ℝ) - (T : ℝ) ≤ Y := by
        have h1 : (z : ℝ) - (T : ℝ) ≤ b - a + 1 := by linarith
        dsimp [Y]; linarith
      refine ⟨by linarith, hzb.trans hb2X, abs_le.mpr ⟨by linarith, hz_sub⟩⟩
    obtain ⟨E, hdecomp, hE_bd⟩ := taylor_pair_symm_bound (θ := θ) (X := X) (T := (T : ℝ))
      (Y := Y) d hX hT_lo hT_hi
      (fun i ↦ (hcoord _ (hpI.1 i)).1) (fun i ↦ (hcoord _ (hpI.1 i)).2.1)
      (fun i ↦ (hcoord _ (hpI.1 i)).2.2)
      (fun i ↦ (hcoord _ (hpI.2 i)).1) (fun i ↦ (hcoord _ (hpI.2 i)).2.1)
      (fun i ↦ (hcoord _ (hpI.2 i)).2.2)
    have hprev_int : ∀ j ∈ Finset.Ico 1 d, ∑ i : Fin r₀, (p.1 i ^ j - p.2 i ^ j) = 0 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rcases Nat.eq_or_lt_of_le (by omega : j ≤ d - 1) with rfl | hj_lt
      · exact (hpoly (by omega)).1
      · exact (hpoly (by omega)).2 j (Finset.mem_Ico.mpr ⟨hj.1, hj_lt⟩)
    obtain ⟨hshift_zero, hshift_top⟩ := sum_pow_sub_shift_invariant p.1 p.2 T hprev_int
    have hsum_tail_eq :
        ∑ j : Fin d, realBinom θ (j.val + 1) * (T : ℝ) ^ (θ - (j.val + 1 : ℝ)) *
          ∑ i : Fin r₀, (((p.1 i : ℝ) - (T : ℝ)) ^ (j.val + 1) -
            ((p.2 i : ℝ) - (T : ℝ)) ^ (j.val + 1)) =
        realBinom θ d * (T : ℝ) ^ (θ - (d : ℝ)) *
          ((∑ i : Fin r₀, (p.1 i ^ d - p.2 i ^ d) : ℤ) : ℝ) := by
      let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd1 zero_lt_one⟩
      rw [Finset.sum_eq_single lastIdx]
      · have hlast_val : lastIdx.val + 1 = d := Nat.sub_add_cancel hd1
        have hlastR : ((lastIdx.val : ℝ) + 1) = (d : ℝ) := by exact_mod_cast hlast_val
        have hcast : ((∑ i : Fin r₀, (p.1 i ^ d - p.2 i ^ d) : ℤ) : ℝ) =
            ∑ i : Fin r₀, (((p.1 i : ℝ) - (T : ℝ)) ^ d - ((p.2 i : ℝ) - (T : ℝ)) ^ d) := by
          rw [← hshift_top]; push_cast; rfl
        rw [hlastR, hlast_val, ← hcast]
      · intro j _ hne
        have hj_lt : j.val + 1 < d := by
          have : j.val ≠ d - 1 := fun h ↦ hne (Fin.ext h)
          omega
        have hz_int := hshift_zero (j.val + 1) (Finset.mem_Ico.mpr ⟨Nat.succ_pos _, hj_lt⟩)
        have hz_real : ∑ i : Fin r₀, (((p.1 i : ℝ) - (T : ℝ)) ^ (j.val + 1) -
            ((p.2 i : ℝ) - (T : ℝ)) ^ (j.val + 1)) = 0 := by exact_mod_cast hz_int
        rw [hz_real, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ lastIdx) hmem
    have hpow_rem : X ^ (θ - (d + 1 : ℝ)) * Y ^ (d + 1) =
        (2 : ℝ) ^ (d + 1) * X ^ (θ - (d : ℝ)) := by
      dsimp [Y]
      rw [mul_pow, ← Real.rpow_natCast (X ^ ((d + 1 : ℝ)⁻¹)) (d + 1),
        ← Real.rpow_mul hX_pos.le]
      have hinv : (d + 1 : ℝ)⁻¹ * ((d + 1 : ℕ) : ℝ) = 1 := by
        push_cast; exact inv_mul_cancel₀ (by positivity)
      rw [hinv, Real.rpow_one, show θ - (d : ℝ) = θ - (d + 1 : ℝ) + 1 by ring,
        Real.rpow_add hX_pos, Real.rpow_one]; ring
    have hE_le : |E| ≤ B_rem * X ^ (θ - (d : ℝ)) := by
      have h1 : 2 * (r₀ : ℝ) * (Crem * X ^ (θ - (d + 1 : ℝ)) * Y ^ (d + 1)) =
          B_rem * X ^ (θ - (d : ℝ)) := by
        rw [mul_assoc Crem, hpow_rem]; dsimp [B_rem]; ring
      exact hE_bd.trans_eq h1
    have hX_θd_ge1 : 1 ≤ X ^ (θ - (d : ℝ)) := Real.one_le_rpow hX1 (by linarith)
    have hT_pow_lo : (2 : ℝ) ^ (-(θ - (d : ℝ))) * X ^ (θ - (d : ℝ)) ≤
        (T : ℝ) ^ (θ - (d : ℝ)) := by
      have h1 : (2 : ℝ) ^ (-(θ - (d : ℝ))) * X ^ (θ - (d : ℝ)) = (X / 2) ^ (θ - (d : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow hX_pos.le (by norm_num),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
      rw [h1]
      exact Real.rpow_le_rpow (by linarith) hT_lo (by linarith)
    have hT_pos : 0 < (T : ℝ) := by linarith
    have hden_pos : 0 < realBinom θ d * (T : ℝ) ^ (θ - (d : ℝ)) :=
      mul_pos hbin_pos (Real.rpow_pos_of_pos hT_pos _)
    have hmain_abs : |realBinom θ d * (T : ℝ) ^ (θ - (d : ℝ)) *
        ((∑ i : Fin r₀, (p.1 i ^ d - p.2 i ^ d) : ℤ) : ℝ)| ≤
        (1 / 2 + B_rem) * X ^ (θ - (d : ℝ)) := by
      have h1 : ∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) =
          realBinom θ d * (T : ℝ) ^ (θ - (d : ℝ)) *
            ((∑ i : Fin r₀, (p.1 i ^ d - p.2 i ^ d) : ℤ) : ℝ) + E := by
        rw [hdecomp, hsum_tail_eq]
      have htri : |realBinom θ d * (T : ℝ) ^ (θ - (d : ℝ)) *
            ((∑ i : Fin r₀, (p.1 i ^ d - p.2 i ^ d) : ℤ) : ℝ)| ≤
          |∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)| + |E| := by
        have hsub : realBinom θ d * (T : ℝ) ^ (θ - (d : ℝ)) *
              ((∑ i : Fin r₀, (p.1 i ^ d - p.2 i ^ d) : ℤ) : ℝ) =
            (∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)) - E := by linarith [h1]
        rw [hsub]; exact abs_sub _ _
      nlinarith [hδ.le, hE_le, hX_θd_ge1]
    rw [abs_mul, abs_of_pos hden_pos] at hmain_abs
    have hR : (|((∑ i : Fin r₀, (p.1 i ^ d - p.2 i ^ d) : ℤ) : ℝ)|) ≤ (M : ℝ) := by
      have h1 : |((∑ i : Fin r₀, (p.1 i ^ d - p.2 i ^ d) : ℤ) : ℝ)| ≤
          ((1 / 2 + B_rem) * X ^ (θ - (d : ℝ))) / (realBinom θ d * (T : ℝ) ^ (θ - (d : ℝ))) :=
        (le_div_iff₀' hden_pos).mpr hmain_abs
      have hden_lo : realBinom θ d * ((2 : ℝ) ^ (-(θ - (d : ℝ))) * X ^ (θ - (d : ℝ))) ≤
          realBinom θ d * (T : ℝ) ^ (θ - (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hT_pow_lo hbin_pos.le
      have hden_lo_pos : 0 < realBinom θ d * ((2 : ℝ) ^ (-(θ - (d : ℝ))) * X ^ (θ - (d : ℝ))) :=
        by positivity
      have h2 := h1.trans (div_le_div_of_nonneg_left (by positivity) hden_lo_pos hden_lo)
      have hsimp : ((1 / 2 + B_rem) * X ^ (θ - (d : ℝ))) /
          (realBinom θ d * ((2 : ℝ) ^ (-(θ - (d : ℝ))) * X ^ (θ - (d : ℝ)))) = B_all := by
        have hX_ne : X ^ (θ - (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
        have h2_ne : (2 : ℝ) ^ (-(θ - (d : ℝ))) ≠ 0 := by positivity
        have h2_inv : ((2 : ℝ) ^ (-(θ - (d : ℝ))))⁻¹ = (2 : ℝ) ^ (θ - (d : ℝ)) := by
          rw [← Real.rpow_neg zero_le_two, neg_neg]
        calc ((1 / 2 + B_rem) * X ^ (θ - (d : ℝ))) /
              (realBinom θ d * ((2 : ℝ) ^ (-(θ - (d : ℝ))) * X ^ (θ - (d : ℝ))))
            = (1 / 2 + B_rem) * ((2 : ℝ) ^ (-(θ - (d : ℝ))))⁻¹ / realBinom θ d := by
                field_simp [hX_ne, hbin_pos.ne', h2_ne]
          _ = B_all := by dsimp [B_all]; rw [h2_inv]
      exact (h2.trans_eq hsimp).trans (Nat.le_ceil B_all)
    exact_mod_cast hR
  have hslice := mixedMomentDiagCount_eq_sum_target hd1 hM_bound
  have hterm_le : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (mixedMomentDiagCount θ r₀ d (intFinsetIoc a b) (1 / 2) m : ℝ) ≤
        (Real.pi ^ 2 / 4) * ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ d (intFinsetIoc a b) α β‖ ^ (2 * r₀) := fun m _ ↦
    mixedMomentDiagCount_half_le_integral θ r₀ d (intFinsetIoc a b) m
  have hcast : (mixedMomentDiagCount θ r₀ (d - 1) (intFinsetIoc a b) (1 / 2) 0 : ℝ) ≤
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((Real.pi ^ 2 / 4) * ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ d (intFinsetIoc a b) α β‖ ^ (2 * r₀)) := by
    rw [hslice, Nat.cast_sum]; exact Finset.sum_le_sum hterm_le
  refine hcast.trans_eq ?_
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul,
    show (((M : ℤ) + 1 - -(M : ℤ)).toNat : ℕ) = 2 * M + 1 by omega]
  push_cast; ring

end Papers.arxiv_2608_18356
