module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Karaliolios, "A note on cocycles
   in $\mathbb{T}\times SO(3)$", arXiv:2602.08514v1, https://arxiv.org/abs/2602.08514v1. Original
   paper copyright (c) 2026 Nikolaos Karaliolios, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.GaussMap.RecurrentDiophantine
public import PaperLib.Dynamics.Torus.CompactCocycle.Basic
public import PaperLib.Algebra.ContinuedFractions.Evaluation
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Counterexamples and Repairs for `arXiv:2602.08514`

Concrete counterexamples to claims in `article.tex` (`arXiv:2602.08514`) and sharp repairs:
1. Half-shifted DC (`article.tex` lines 215-223): `1 / 3`, non-existence of an irrational
   `IsHalfShiftedDC 4 1` parameter, and an irrational `IsHalfShiftedDC 8 1` witness.
2. Half-shifted RDC (`article.tex` lines 226-229, 469-474): an irrational `IsHalfShiftedRDC 16 1`
   witness whose doubled Gauss-map iterates eventually fail `IsDiophantineDC`.
3. Corollary 1.3 second iterate (`article.tex` lines 281-288) before and after `SO(3)` conjugation.
4. Sharp repair verification on `Real.sqrt 2` via `IsDualDC` and `IsDualRDC`.
-/

public section

namespace Papers.arxiv_2602_08514

open PaperLib

/-! ### 1. Continued-Fraction and Half-Shifted Diophantine Helpers -/

private lemma isHalfShiftedDC_one_iff_nat {γ α : ℝ} (hγ : 0 < γ) :
    Dynamics.IsHalfShiftedDC γ 1 α ↔
      ∀ K : ℕ, 1 ≤ K → γ⁻¹ * (K : ℝ)⁻¹ ≤ Dynamics.intDist ((K : ℝ) * α - 1 / 2) := by
  rw [Dynamics.isHalfShiftedDC_iff]
  refine ⟨fun ⟨_, _, h⟩ K hK ↦ ?_, fun h ↦ ⟨hγ, le_rfl, fun k hk ↦ ?_⟩⟩
  · simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K), Real.rpow_neg_one] using
      h (K : ℤ) (Int.natCast_ne_zero.mpr (by omega))
  · obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, k = m ∨ k = -(m : ℤ) := ⟨k.natAbs, Int.natAbs_eq k⟩
    · have hm : 1 ≤ m := by omega
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), Real.rpow_neg_one] using h m hm
    · have hm : 1 ≤ m := by omega
      have hsub : ((-(m : ℤ) : ℤ) : ℝ) * α - 1 / 2 = -((m : ℝ) * α - 1 / 2) - ((1 : ℤ) : ℝ) := by
        push_cast; ring
      have habs : |(((-(m : ℤ) : ℤ) : ℝ))| = (m : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs, Real.rpow_neg_one, hsub, Dynamics.intDist_sub_int, Dynamics.intDist_neg]
      exact h m hm

private lemma isHalfShiftedDC_of_rat_approx {γ : ℝ} (hγ : 0 < γ) (α : ℝ)
    (h : ∀ K : ℕ, 1 ≤ K → ∀ r : ℚ, Even r.den → r.den ≤ 2 * K →
      1 / (γ * (K : ℝ) ^ 2) ≤ |α - (r : ℝ)|) :
    Dynamics.IsHalfShiftedDC γ 1 α := by
  rw [isHalfShiftedDC_one_iff_nat hγ]; intro K hK
  let m : ℤ := round ((K : ℝ) * α - 1 / 2)
  let r : ℚ := ((2 * m + 1 : ℤ) : ℚ) / ((2 * K : ℕ) : ℚ)
  have hZ : r.num * (2 * (K : ℤ)) = (2 * m + 1) * (r.den : ℤ) := by
    have hq : (r.num : ℚ) / (r.den : ℚ) * ((2 * K : ℕ) : ℚ) = ((2 * m + 1 : ℤ) : ℚ) := by
      rw [Rat.num_div_den]; exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
    have hm := congrArg (· * (r.den : ℚ)) hq
    field_simp [Nat.cast_ne_zero.mpr r.den_nz] at hm
    exact_mod_cast show ((r.num * (2 * (K : ℤ)) : ℤ) : ℚ) =
        (((2 * m + 1) * (r.den : ℤ) : ℤ) : ℚ) by push_cast at hm ⊢; linarith
  have hr_even : Even r.den := Nat.even_iff.mpr (by
    have : 2 * (r.num * (K : ℤ)) = 2 * (m * (r.den : ℤ)) + (r.den : ℤ) := by linear_combination hZ
    omega)
  have hr_le : r.den ≤ 2 * K := by
    have habs := congrArg Int.natAbs hZ
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    change r.num.natAbs * (2 * K) = (2 * m + 1).natAbs * r.den at habs
    exact Nat.le_of_dvd (by omega)
      (r.reduced.symm.dvd_of_dvd_mul_left ⟨(2 * m + 1).natAbs, by linarith⟩)
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (K : ℝ) * (α - (r : ℝ)) = (K : ℝ) * α - 1 / 2 - (m : ℝ) := by
    dsimp only [r]; push_cast; field_simp [hK0]; ring
  rw [Dynamics.intDist_def, ← heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  calc γ⁻¹ * (K : ℝ)⁻¹ = (K : ℝ) * (1 / (γ * (K : ℝ) ^ 2)) := by field_simp [hγ.ne', hK0]
    _ ≤ (K : ℝ) * |α - (r : ℝ)| :=
        mul_le_mul_of_nonneg_left (h K hK r hr_even hr_le) (Nat.cast_nonneg _)

private lemma cfDenSeq_eq_convergent_den {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    ((GenContFract.infEvalInt 0 a).convergent n).den = GenContFract.cfDenSeq a n := by
  have hmem : GenContFract.infEvalInt 0 a ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(GenContFract.infEvalInt_zero_pos ha).le, GenContFract.infEvalInt_zero_lt_one ha⟩
  rw [Dynamics.den_convergent_eq_convDen (GenContFract.irrational_infEvalInt 0 ha) n,
    ← GenContFract.cfDenSeq_cfDigit_eq_convDen hmem n]
  exact GenContFract.cfDenSeq_congr fun j hj1 _ ↦ GenContFract.cfDigit_infEvalInt_zero ha hj1

private lemma intDist_two_mul_cfDenSeq_lt {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i) (n : ℕ) :
    Dynamics.intDist ((GenContFract.cfDenSeq a n : ℤ) * (2 * GenContFract.infEvalInt 0 a)) <
      2 / (GenContFract.cfDenSeq a (n + 1) : ℝ) := by
  set α := GenContFract.infEvalInt 0 a
  set q := GenContFract.cfDenSeq a n; set q' := GenContFract.cfDenSeq a (n + 1)
  set p := GenContFract.cfNumSeqInt 0 a n
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hq' : (0 : ℝ) < q' := Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hq0 : (GenContFract.cfDenSeq a n : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have habs : ((q : ℤ) : ℝ) * (2 * α) - ((2 * p : ℤ) : ℝ) =
      2 * (q : ℝ) * (α - GenContFract.finEvalInt 0 a n) := by
    rw [GenContFract.finEvalInt_eq_div 0 (a := a) (n := n) fun j hj _ ↦ ha j hj]
    dsimp only [p, q]; field_simp [hq0]; push_cast; ring
  calc Dynamics.intDist ((q : ℤ) * (2 * α))
      ≤ |((q : ℤ) : ℝ) * (2 * α) - ((2 * p : ℤ) : ℝ)| := Dynamics.intDist_le_abs_sub _ (2 * p)
    _ = 2 * (q : ℝ) * |α - GenContFract.finEvalInt 0 a n| := by
        rw [habs, abs_mul, abs_of_nonneg (by positivity)]
    _ < 2 * (q : ℝ) * (1 / ((q : ℝ) * (q' : ℝ))) := mul_lt_mul_of_pos_left
        (GenContFract.abs_infEvalInt_sub_finEvalInt_lt 0 ha n) (by positivity)
    _ = 2 / (q' : ℝ) := by field_simp [hq.ne', hq'.ne']

/-! ### 2. Counterexamples to the Literal `\widetilde{DC}` Claim (`article.tex` lines 215-223) -/

/-- Rational counterexample to `α ∈ \widetilde{DC}(γ, τ) → 2α ∈ DC(γ/2, τ)`: `1 / 3` satisfies
`IsHalfShiftedDC 6 1`, while `2 * (1 / 3)` fails `IsDiophantineDC γ' τ'` for all `γ', τ'`. -/
theorem erratum_halfShiftedDC_one_third_counterexample :
    Dynamics.IsHalfShiftedDC 6 1 (1 / 3) ∧
      ∀ γ' τ' : ℝ, ¬ Dynamics.IsDiophantineDC γ' τ' (2 * (1 / 3)) :=
  ⟨Dynamics.isHalfShiftedDC_one_third, Dynamics.not_isDiophantineDC_two_thirds⟩

/-- No irrational real number satisfies `IsHalfShiftedDC 4 1`: inhomogeneous approximation at
`k = 1`, `n = ⌊1 / (2 * x)⌋`, and `n + 1` yields a contradiction. Hence `γ = 8, τ = 1` is sharp
for odd-denominator Legendre bounds. -/
theorem not_isHalfShiftedDC_four_of_irrational {α : ℝ} (hα : Irrational α) :
    ¬ Dynamics.IsHalfShiftedDC 4 1 α := by
  intro h
  have hy_dc := Dynamics.isHalfShiftedDC_fract.mpr h
  let x : ℝ := if Int.fract α < 1 / 2 then Int.fract α else 1 - Int.fract α
  have hx_dc : Dynamics.IsHalfShiftedDC 4 1 x := by
    dsimp only [x]; split_ifs
    · exact hy_dc
    · rw [show 1 - Int.fract α = -Int.fract α + ((1 : ℤ) : ℝ) by push_cast; ring]
      exact (Dynamics.isHalfShiftedDC_add_int 1).mpr (Dynamics.isHalfShiftedDC_neg.mpr hy_dc)
  have h0 : 0 < Int.fract α := lt_of_le_of_ne (Int.fract_nonneg α) fun hz ↦ by
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp hz.symm; exact hα ⟨m, by simpa using hm⟩
  have hx0 : 0 < x := by have := Int.fract_lt_one α; dsimp only [x]; split_ifs <;> linarith
  have hx_half : x < 1 / 2 := by
    have hy_half : Int.fract α ≠ 1 / 2 := fun hh ↦
      hα ⟨(⌊α⌋ : ℚ) + 1 / 2, by push_cast; linarith [Int.fract_add_floor α]⟩
    dsimp only [x]; split_ifs with hlt
    · exact hlt
    · linarith [lt_of_le_of_ne (not_lt.mp hlt) hy_half.symm]
  have hx_all := (Dynamics.isHalfShiftedDC_iff.mp hx_dc).2.2
  have hx1_bd := hx_all 1 one_ne_zero
  have hx1_le : Dynamics.intDist (x - 1 / 2) ≤ 1 / 2 - x :=
    (Dynamics.intDist_le_abs_sub _ 0).trans_eq
      (by rw [Int.cast_zero, sub_zero, abs_of_neg (by linarith)]; ring)
  norm_num at hx1_bd
  let n : ℕ := ⌊1 / (2 * x)⌋.toNat
  have hn_int : (n : ℤ) = ⌊1 / (2 * x)⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
  have hn2 : 2 ≤ n := by
    have : (2 : ℤ) ≤ ⌊1 / (2 * x)⌋ :=
      Int.le_floor.mpr (by exact_mod_cast (le_div_iff₀ (by positivity)).mpr (by linarith))
    omega
  have hnx_le : (n : ℝ) * x ≤ 1 / 2 := by
    have hfl : (n : ℝ) ≤ 1 / (2 * x) := by rw [← Int.cast_natCast, hn_int]; exact Int.floor_le _
    linarith [(le_div_iff₀ (by positivity)).mp hfl]
  have hn1x_gt : 1 / 2 < ((n : ℝ) + 1) * x := by
    have hfl : 1 / (2 * x) < (n : ℝ) + 1 := by
      rw [← Int.cast_natCast, hn_int]; exact Int.lt_floor_add_one _
    linarith [(div_lt_iff₀ (by positivity)).mp hfl]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hle_n : (4 : ℝ)⁻¹ * (n : ℝ)⁻¹ ≤ 1 / 2 - (n : ℝ) * x := by
    have hk := hx_all (n : ℤ) (Int.natCast_ne_zero.mpr (by omega))
    rw [Real.rpow_neg_one, Int.cast_natCast, abs_of_pos hn_pos] at hk
    exact hk.trans ((Dynamics.intDist_le_abs_sub _ 0).trans_eq
      (by rw [Int.cast_zero, sub_zero, abs_of_nonpos (by linarith)]; ring))
  have hle_n1 : (4 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1) * x - 1 / 2 := by
    have hk := hx_all ((n + 1 : ℕ) : ℤ) (Int.natCast_ne_zero.mpr (by omega))
    have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg_one, Int.cast_natCast, abs_of_pos hpos1, Nat.cast_add, Nat.cast_one] at hk
    exact hk.trans ((Dynamics.intDist_le_abs_sub _ 0).trans_eq
      (by push_cast; rw [sub_zero, abs_of_pos (by linarith)]))
  have hmul1 : 2 * (n : ℝ) + 1 ≤ 4 * (n : ℝ) * ((n : ℝ) + 1) * x := by
    have := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ)⁻¹ * (n : ℝ)⁻¹ +
      (4 : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹ ≤ x) (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) * ((n : ℝ) + 1))
    field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)] at this; linarith
  have hmul2 : 4 * (n : ℝ) ^ 2 * x ≤ 2 * (n : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_left hle_n (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
    field_simp [hn_pos.ne'] at this; linarith
  nlinarith

private def liouvilleState : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 1)
  | n + 1 =>
    let s := liouvilleState n
    (s.2.1, 2 * (s.2.1 ^ (n + 2)) * s.2.1 + s.1, 2 * (s.2.1 ^ (n + 2)))

private def liouvilleSeq : ℕ → ℕ
  | 0 => 0
  | k + 1 => (liouvilleState k).2.2

private lemma liouvilleState_eq_cfDenSeq (n : ℕ) :
    (liouvilleState n).1 = GenContFract.cfDenSeq liouvilleSeq n ∧
      (liouvilleState n).2.1 = GenContFract.cfDenSeq liouvilleSeq (n + 1) := by
  induction n with
  | zero => simp [liouvilleState, liouvilleSeq]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change 2 * (liouvilleState n).2.1 ^ (n + 2) * (liouvilleState n).2.1 + (liouvilleState n).1 =
      GenContFract.cfDenSeq liouvilleSeq (n + 2)
    rw [GenContFract.cfDenSeq_add_two, ← ih.1, ← ih.2]; rfl

private lemma liouvilleSeq_pos (i : ℕ) (hi : 1 ≤ i) : 1 ≤ liouvilleSeq i := by
  induction i using Nat.strong_induction_on with | ind i ih =>
  rcases i with _ | _ | n
  · omega
  · simp [liouvilleSeq, liouvilleState]
  · change 1 ≤ 2 * ((liouvilleState n).2.1 ^ (n + 2))
    rw [(liouvilleState_eq_cfDenSeq n).2]
    have hq := GenContFract.one_le_cfDenSeq (a := liouvilleSeq) (n := n + 1)
      fun j hj1 _ ↦ ih j (by omega) hj1
    have hpow := Nat.one_le_pow (n + 2) _ hq; omega

private lemma liouvilleSeq_cfDenSeq_odd (n : ℕ) : Odd (GenContFract.cfDenSeq liouvilleSeq n) := by
  have hpair : ∀ k : ℕ, Odd (liouvilleState k).1 ∧ Odd (liouvilleState k).2.1 := fun k ↦ by
    induction k with
    | zero => exact ⟨odd_one, odd_one⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      dsimp only [liouvilleState]; rw [Nat.odd_iff] at ih ⊢; rw [mul_assoc]; omega
  exact (liouvilleState_eq_cfDenSeq n).1 ▸ (hpair n).1

/-- Irrational counterexample to `α ∈ \widetilde{DC}(γ, τ) → 2α ∈ DC(γ/2, τ)`: the continued
fraction `[0; liouvilleSeq]` has all convergent denominators odd (hence satisfies
`IsHalfShiftedDC 8 1 α` via Legendre's theorem), while `2 * α` fails `IsDiophantineDC γ' τ'` for
all `γ', τ'`. -/
theorem erratum_halfShiftedDC_irrational_counterexample :
    ∃ α : ℝ, Irrational α ∧ 0 < α ∧ α < 1 ∧ Dynamics.IsHalfShiftedDC 8 1 α ∧
      ∀ γ' τ' : ℝ, ¬ Dynamics.IsDiophantineDC γ' τ' (2 * α) := by
  let a := liouvilleSeq
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := liouvilleSeq_pos
  let α : ℝ := GenContFract.infEvalInt 0 a
  refine ⟨α, GenContFract.irrational_infEvalInt 0 ha, GenContFract.infEvalInt_zero_pos ha,
    GenContFract.infEvalInt_zero_lt_one ha, ?_, ?_⟩
  · refine isHalfShiftedDC_of_rat_approx (by norm_num) α fun K hK r hr_even hr_le ↦ ?_
    have hge : 1 / (2 * (r.den : ℝ) ^ 2) ≤ |α - (r : ℝ)| := by
      by_contra! hlt
      obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat hlt
      rw [Real.convs_eq_convergent, Rat.cast_inj] at hn
      exact Nat.not_odd_iff_even.mpr hr_even
        ((show r.den = GenContFract.cfDenSeq a n by rw [← hn, cfDenSeq_eq_convergent_den ha n]) ▸
          liouvilleSeq_cfDenSeq_odd n)
    have hden_le : (r.den : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hr_le
    have hr_pos_real : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    exact (one_div_le_one_div_of_le (by positivity)
      (by nlinarith : 2 * (r.den : ℝ) ^ 2 ≤ 8 * (K : ℝ) ^ 2)).trans hge
  · intro γ' τ' hdc
    obtain ⟨hγ', hτ', hdc_all⟩ := Dynamics.isDiophantineDC_iff.mp hdc
    obtain ⟨N, hN⟩ := exists_nat_gt (max γ' (max τ' 1))
    let n : ℕ := N + 1; set q := GenContFract.cfDenSeq a n
    have hq_ge : N + 1 ≤ q := GenContFract.le_cfDenSeq (a := a) (n := n) fun j hj _ ↦ ha j hj
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hq_gt_gamma : γ' < (q : ℝ) :=
      ((le_max_left _ _).trans_lt hN).trans_le (by exact_mod_cast (by omega : N ≤ q))
    have hN_gt_tau : τ' < (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
    have hq_next_gt : 2 * q ^ (N + 3) < GenContFract.cfDenSeq a (n + 1) := by
      have haN : a (N + 2) = 2 * q ^ (N + 2) := by
        change 2 * ((liouvilleState N).2.1 ^ (N + 2)) = _; rw [(liouvilleState_eq_cfDenSeq N).2]
      have hmul : 2 * q ^ (N + 2) * q = 2 * q ^ (N + 3) := by rw [pow_succ]; ring
      have hrec := GenContFract.cfDenSeq_add_two a N
      have hq_def : GenContFract.cfDenSeq a (N + 1) = q := rfl
      rw [show N + 1 + 1 = N + 2 by omega, hq_def, haN, hmul] at hrec
      have hqN := GenContFract.one_le_cfDenSeq (a := a) (n := N) fun j hj _ ↦ ha j hj
      change 2 * q ^ (N + 3) < GenContFract.cfDenSeq a (N + 2); omega
    have hbd := intDist_two_mul_cfDenSeq_lt ha n
    have hdc_q := hdc_all (q : ℤ) (Int.natCast_ne_zero.mpr (by omega))
    rw [Int.cast_natCast, abs_of_nonneg hq_pos.le] at hdc_q; rw [Int.cast_natCast] at hbd
    have hlt_rpow : 2 / (GenContFract.cfDenSeq a (n + 1) : ℝ) <
        (q : ℝ)⁻¹ * (q : ℝ) ^ (-τ') := by
      have hcast : 2 * (q : ℝ) ^ (N + 3) < (GenContFract.cfDenSeq a (n + 1) : ℝ) := by
        exact_mod_cast hq_next_gt
      have h1 : 2 / (GenContFract.cfDenSeq a (n + 1) : ℝ) < (q : ℝ) ^ (-((N + 3 : ℕ) : ℝ)) := by
        refine (div_lt_div_of_pos_left two_pos (by positivity) hcast).trans_eq ?_
        rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast]; field_simp [hq_pos.ne']
      refine h1.trans_le (le_trans (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ q)) (show -((N + 3 : ℕ) : ℝ) ≤ -1 + -τ' by
          push_cast; linarith)) ?_)
      rw [Real.rpow_add hq_pos, Real.rpow_neg_one]
    have hinv_lt := mul_lt_mul_of_pos_right (inv_strictAnti₀ hγ' hq_gt_gamma)
      (Real.rpow_pos_of_pos hq_pos (-τ'))
    linarith

/-! ### 3. Counterexample to the Literal `\widetilde{RDC}` Claim (`article.tex` lines 226-229) -/

private def rdcCounterSeq : ℕ → ℕ
  | 0 => 0
  | j + 1 => if j % 5 = 3 then 2 ^ (j / 5 + 5) else 1

private def rdcTail (k i : ℕ) : ℕ := rdcCounterSeq (5 * k + i)

private lemma rdcCounterSeq_pos (i : ℕ) (hi : 1 ≤ i) : 1 ≤ rdcCounterSeq i := by
  rcases i with _ | j
  · omega
  · dsimp only [rdcCounterSeq]; split_ifs
    · exact Nat.one_le_pow _ 2 (by norm_num)
    · exact le_rfl

private lemma rdcCounterSeq_step (j r : ℕ) (hr : r < 5) :
    rdcCounterSeq (5 * j + r + 1) = if r = 3 then 2 ^ (j + 5) else 1 := by
  rw [rdcCounterSeq, show (5 * j + r) % 5 = r by omega, show (5 * j + r) / 5 = j by omega]

private lemma rdcTail_step (k j r : ℕ) (hr : r < 5) :
    rdcTail k (5 * j + r + 1) = if r = 3 then 2 ^ (k + j + 5) else 1 := by
  rw [rdcTail, show 5 * k + (5 * j + r + 1) = 5 * (k + j) + r + 1 by omega,
    rdcCounterSeq_step _ r hr]

private lemma rdcTail_cfDenSeq_mod_two (k m : ℕ) :
    GenContFract.cfDenSeq (rdcTail k) m % 2 = if m % 5 = 2 ∨ m % 5 = 4 then 0 else 1 := by
  set f := GenContFract.cfDenSeq (rdcTail k)
  have hrec (n : ℕ) : f (n + 2) = rdcTail k (n + 2) * f (n + 1) + f n :=
    GenContFract.cfDenSeq_add_two _ n
  have hev (j : ℕ) : rdcTail k (5 * j + 4) % 2 = 0 := by
    have h := rdcTail_step k j 3 (by omega); simp only [↓reduceIte] at h
    rw [show 5 * j + 3 + 1 = 5 * j + 4 by omega] at h
    rw [h, show k + j + 5 = (k + j + 4) + 1 by omega, pow_succ]; omega
  have hblock : ∀ j : ℕ, f (5 * j) % 2 = 1 ∧ f (5 * j + 1) % 2 = 1 ∧
      f (5 * j + 2) % 2 = 0 ∧ f (5 * j + 3) % 2 = 1 ∧ f (5 * j + 4) % 2 = 0 := by
    intro j; induction j with
    | zero =>
      have h0 : f 0 = 1 := GenContFract.cfDenSeq_zero _
      have h1 : f 1 = 1 := by
        dsimp only [f]; rw [GenContFract.cfDenSeq_one]; simpa using rdcTail_step k 0 0 (by omega)
      have h2 : f 2 = 2 := by
        rw [hrec 0, h1, h0, show rdcTail k 2 = 1 by simpa using rdcTail_step k 0 1 (by omega)]
      have h3 : f 3 = 3 := by
        rw [hrec 1, h2, h1, show rdcTail k 3 = 1 by simpa using rdcTail_step k 0 2 (by omega)]
      have h4 : f 4 % 2 = 0 := by
        rw [show 4 = 2 + 2 by omega, hrec 2, Nat.add_mod, Nat.mul_mod, hev 0]
        simp only [Nat.zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod, h2]
      refine ⟨by rw [Nat.mul_zero, h0], by rw [Nat.mul_zero, Nat.zero_add, h1],
        by rw [Nat.mul_zero, Nat.zero_add, h2], by rw [Nat.mul_zero, Nat.zero_add, h3],
        by rwa [Nat.zero_add]⟩
    | succ j ih =>
      have ha (r : ℕ) (hr : r < 5) (h3 : r ≠ 3) : rdcTail k (5 * (j + 1) + r + 1) = 1 := by
        rw [rdcTail_step k (j + 1) r hr]; simp [h3]
      have h5 : f (5 * (j + 1)) = f (5 * j + 4) + f (5 * j + 3) := by
        rw [show 5 * (j + 1) = (5 * j + 3) + 2 by omega, hrec,
          show 5 * j + 3 + 2 = 5 * j + 4 + 1 by omega, rdcTail_step k j 4 (by omega)]
        simp [show 5 * j + 3 + 1 = 5 * j + 4 by omega]
      have h6 : f (5 * (j + 1) + 1) = f (5 * (j + 1)) + f (5 * j + 4) := by
        rw [show 5 * (j + 1) + 1 = (5 * j + 4) + 2 by omega, hrec,
          show 5 * j + 4 + 2 = 5 * (j + 1) + 0 + 1 by omega, ha 0 (by omega) (by omega), one_mul,
          show 5 * j + 4 + 1 = 5 * (j + 1) by omega]
      have h7 : f (5 * (j + 1) + 2) = f (5 * (j + 1) + 1) + f (5 * (j + 1)) := by
        rw [hrec (5 * (j + 1)), ha 1 (by omega) (by omega), one_mul]
      have h8 : f (5 * (j + 1) + 3) = f (5 * (j + 1) + 2) + f (5 * (j + 1) + 1) := by
        rw [show 5 * (j + 1) + 3 = (5 * (j + 1) + 1) + 2 by omega, hrec,
          ha 2 (by omega) (by omega), one_mul]
      have h9 : f (5 * (j + 1) + 4) % 2 = f (5 * (j + 1) + 2) % 2 := by
        rw [show 5 * (j + 1) + 4 = (5 * (j + 1) + 2) + 2 by omega, hrec, Nat.add_mod, Nat.mul_mod,
          show 5 * (j + 1) + 2 + 2 = 5 * (j + 1) + 4 by omega, hev (j + 1)]
        simp only [Nat.zero_mul, Nat.zero_mod, zero_add, Nat.mod_mod]
      omega
  rcases hblock (m / 5) with ⟨h0, h1, h2, h3, h4⟩
  rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with
    hm | hm | hm | hm | hm <;>
    (rw [show m = 5 * (m / 5) + m % 5 from (Nat.div_add_mod m 5).symm, hm]; split_ifs <;>
      omega)

private lemma rdcTail_isHalfShiftedDC (k : ℕ) :
    Dynamics.IsHalfShiftedDC 16 1 (GenContFract.infEvalInt 0 (rdcTail k)) := by
  have ha : ∀ i, 1 ≤ i → 1 ≤ rdcTail k i := fun i hi ↦ rdcCounterSeq_pos (5 * k + i) (by omega)
  let β := GenContFract.infEvalInt 0 (rdcTail k)
  refine isHalfShiftedDC_of_rat_approx (by norm_num) β fun K hK r hr_even hr_le ↦ ?_
  by_contra! hlt
  have hr_le_real : (r.den : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hr_le
  have hr_pos_real : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat <| hlt.trans
    (one_div_lt_one_div_of_lt (by positivity)
      (by nlinarith : 2 * (r.den : ℝ) ^ 2 < 16 * (K : ℝ) ^ 2))
  rw [Real.convs_eq_convergent, Rat.cast_inj] at hn
  have hden_eq : r.den = GenContFract.cfDenSeq (rdcTail k) n := by
    rw [← hn, cfDenSeq_eq_convergent_den ha n]
  have hmod := rdcTail_cfDenSeq_mod_two k n
  rw [← hden_eq, Nat.even_iff.mp hr_even] at hmod
  have h24 : n % 5 = 2 ∨ n % 5 = 4 := by
    by_contra hnot; simp only [hnot, ↓reduceIte] at hmod; omega
  have ha_next : rdcTail k (n + 1) = 1 := by
    have hstep := rdcTail_step k (n / 5) (n % 5) (Nat.mod_lt n (by omega))
    rw [show 5 * (n / 5) + n % 5 = n by omega] at hstep
    rcases h24 with h24 | h24 <;> rw [hstep] <;> simp [h24]
  have hq_succ_le : GenContFract.cfDenSeq (rdcTail k) (n + 1) ≤
      2 * GenContFract.cfDenSeq (rdcTail k) n := by
    have hrec := GenContFract.cfDenSeq_add_two (rdcTail k) (n - 1)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega, ha_next, one_mul] at hrec
    have := GenContFract.cfDenSeq_mono (a := rdcTail k) (n := n) (m := n - 1)
      (fun j hj _ ↦ ha j hj) (by omega)
    omega
  have hq_pos : (0 : ℝ) < GenContFract.cfDenSeq (rdcTail k) n :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos fun j hj _ ↦ ha j hj)
  have hlow := Real.one_div_lt_abs_sub_convergent (GenContFract.irrational_infEvalInt 0 ha) n
  rw [hn, cfDenSeq_eq_convergent_den ha (n + 1), hden_eq] at hlow
  have hq_le : (GenContFract.cfDenSeq (rdcTail k) n : ℝ) ≤ 2 * (K : ℝ) := hden_eq ▸ hr_le_real
  have hq_succ_real : (GenContFract.cfDenSeq (rdcTail k) (n + 1) : ℝ) ≤
      2 * (GenContFract.cfDenSeq (rdcTail k) n : ℝ) := by exact_mod_cast hq_succ_le
  have h16 := one_div_le_one_div_of_le (by positivity)
    (by nlinarith : (GenContFract.cfDenSeq (rdcTail k) n : ℝ) *
      ((GenContFract.cfDenSeq (rdcTail k) n : ℝ) +
        (GenContFract.cfDenSeq (rdcTail k) (n + 1) : ℝ)) ≤ 16 * (K : ℝ) ^ 2)
  linarith

private lemma rdc_shift_small_den (n : ℕ) :
    let c : ℕ → ℕ := fun i ↦ rdcCounterSeq (n + i)
    ∃ s : ℕ, 1 ≤ GenContFract.cfDenSeq c s ∧ GenContFract.cfDenSeq c s ≤ 5 ∧
      2 ^ (n / 5 + 5) ≤ GenContFract.cfDenSeq c (s + 1) := by
  intro c; let k := n / 5; let r := n % 5; let s : ℕ := if r = 4 then 4 else 3 - r
  have hn_eq : n = 5 * k + r := (Nat.div_add_mod n 5).symm
  have hr_lt : r < 5 := Nat.mod_lt n (by omega)
  have hs_le4 : s ≤ 4 := by dsimp only [s]; split_ifs <;> omega
  have hc_pos : ∀ i, 1 ≤ i → 1 ≤ c i := fun i hi ↦ rdcCounterSeq_pos (n + i) (by omega)
  have hc_ones : ∀ i, 1 ≤ i → i ≤ s → c i = 1 := by
    intro i hi his
    have hmod3 : (r + i - 1) % 5 ≠ 3 := by dsimp only [s] at his; split_ifs at his <;> omega
    dsimp only [c]; rw [hn_eq, show 5 * k + r + i = 5 * k + (r + i - 1) + 1 by omega, rdcCounterSeq]
    split_ifs with h
    · exfalso; exact hmod3 (by omega)
    · rfl
  have hq_ones : ∀ m ≤ 4, (∀ i, 1 ≤ i → i ≤ m → c i = 1) → GenContFract.cfDenSeq c m ≤ 5 := by
    intro m hm h1
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp [h1 1 (by omega) (by omega)]
    · simp [h1 1 (by omega) (by omega), h1 2 (by omega) (by omega)]
    · simp [h1 1 (by omega) (by omega), h1 2 (by omega) (by omega), h1 3 (by omega) (by omega)]
    · simp [h1 1 (by omega) (by omega), h1 2 (by omega) (by omega), h1 3 (by omega) (by omega),
        h1 4 (by omega) (by omega)]
  have hcs1 : 2 ^ (k + 5) ≤ c (s + 1) := by
    dsimp only [c]; rw [hn_eq, show 5 * k + r + (s + 1) = 5 * k + (r + s) + 1 by omega]
    by_cases hr4 : r = 4
    · have hs4 : s = 4 := by simp [s, hr4]
      rw [hr4, hs4, show 5 * k + (4 + 4) + 1 = 5 * (k + 1) + 3 + 1 by omega,
        rdcCounterSeq_step _ 3 (by omega)]
      simp only [↓reduceIte]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · have hrs : r + s = 3 := by dsimp only [s]; split_ifs; omega
      rw [hrs, rdcCounterSeq_step _ 3 (by omega)]; simp
  refine ⟨s, GenContFract.one_le_cfDenSeq fun j hj _ ↦ hc_pos j hj, hq_ones s hs_le4 hc_ones, ?_⟩
  cases hs : s with
  | zero => simpa [hs] using hcs1
  | succ m =>
    have hqm1 := GenContFract.one_le_cfDenSeq (a := c) (n := m + 1) fun j hj _ ↦ hc_pos j hj
    have hcs1' : 2 ^ (k + 5) ≤ c (m + 2) := by simpa [hs] using hcs1
    rw [show m + 1 + 1 = m + 2 by omega, GenContFract.cfDenSeq_add_two]; nlinarith

/-- Counterexample to `α ∈ \widetilde{RDC}(γ, τ) → 2αₙ ∈ DC(γ/2, τ)` infinitely often
(`article.tex` lines 226-229, 469-474): `[1, 1, 1, 2^(k+5), 1]` blocks satisfy
`IsHalfShiftedRDC 16 1 α`, while `2 * gaussMap^[n] (Int.fract α)` eventually fails
`IsDiophantineDC γ' τ'` at a denominator `q ≤ 5`. -/
theorem erratum_halfShiftedRDC_counterexample :
    ∃ α : ℝ, Irrational α ∧ 0 < α ∧ α < 1 ∧ Dynamics.IsHalfShiftedRDC 16 1 α ∧
      ∀ γ' τ' : ℝ, ∃ N : ℕ, ∀ n ≥ N,
        ¬ Dynamics.IsDiophantineDC γ' τ' (2 * GenContFract.gaussMap^[n] (Int.fract α)) := by
  let a := rdcCounterSeq; have ha : ∀ i, 1 ≤ i → 1 ≤ a i := rdcCounterSeq_pos
  let α : ℝ := GenContFract.infEvalInt 0 a
  have hirr : Irrational α := GenContFract.irrational_infEvalInt 0 ha
  have hfract : Int.fract α = α := Int.fract_eq_self.mpr
    ⟨(GenContFract.infEvalInt_zero_pos ha).le, GenContFract.infEvalInt_zero_lt_one ha⟩
  refine ⟨α, hirr, GenContFract.infEvalInt_zero_pos ha, GenContFract.infEvalInt_zero_lt_one ha,
    Dynamics.isHalfShiftedRDC_iff.mpr ⟨hirr, ?_⟩, ?_⟩
  · rw [Filter.frequently_atTop]
    exact fun N ↦ ⟨5 * N, Nat.le_mul_of_pos_left N (by omega), by
      rw [hfract, GenContFract.iterate_gaussMap_infEvalInt_zero ha (5 * N)]
      exact rdcTail_isHalfShiftedDC N⟩
  · intro γ' τ'
    by_cases hpar : 0 < γ' ∧ 1 ≤ τ'
    · rcases hpar with ⟨hγ', hτ'⟩
      obtain ⟨K, hK⟩ := exists_nat_gt (γ' * (5 : ℝ) ^ τ')
      refine ⟨5 * K, fun n hn hdc ↦ ?_⟩
      obtain ⟨_, _, hdc_all⟩ := Dynamics.isDiophantineDC_iff.mp hdc
      rw [hfract, GenContFract.iterate_gaussMap_infEvalInt_zero ha n] at hdc_all
      let c : ℕ → ℕ := fun i ↦ a (n + i)
      have hc : ∀ i, 1 ≤ i → 1 ≤ c i := fun i hi ↦ ha (n + i) (by omega)
      obtain ⟨s, hqs_ge, hqs_le, hqs1_ge⟩ := rdc_shift_small_den n
      have hdc_s := hdc_all (GenContFract.cfDenSeq c s : ℤ)
        (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hqs_ge))
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)] at hdc_s
      have hlow : γ'⁻¹ * (5 : ℝ) ^ (-τ') < 2 / (GenContFract.cfDenSeq c (s + 1) : ℝ) :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hqs_ge)
          (by exact_mod_cast hqs_le) (by linarith)) (inv_nonneg.mpr hγ'.le)).trans_lt
          (hdc_s.trans_lt (intDist_two_mul_cfDenSeq_lt hc s))
      have hup : 2 / (GenContFract.cfDenSeq c (s + 1) : ℝ) ≤ (2 ^ (n / 5 + 4) : ℝ)⁻¹ := by
        refine (div_le_div_of_nonneg_left two_pos.le (by positivity)
          (by exact_mod_cast hqs1_ge : (2 : ℝ) ^ (n / 5 + 5) ≤ _)).trans_eq ?_
        rw [pow_succ]; field_simp
      have hlin_pow : ∀ m : ℕ, (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m + 4) := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ]; push_cast at ih ⊢; linarith
      have hk_ge : K ≤ n / 5 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hgt_pow : γ' * (5 : ℝ) ^ τ' < (2 ^ (n / 5 + 4) : ℝ) := hK.trans_le
        ((by exact_mod_cast (by omega : K ≤ n / 5 + 1) : (K : ℝ) ≤ _).trans (hlin_pow (n / 5)))
      have hinv_cmp : (2 ^ (n / 5 + 4) : ℝ)⁻¹ < γ'⁻¹ * (5 : ℝ) ^ (-τ') := by
        rw [Real.rpow_neg (by norm_num), ← mul_inv]
        exact inv_strictAnti₀ (mul_pos hγ' (Real.rpow_pos_of_pos (by norm_num) _)) hgt_pow
      linarith
    · exact ⟨0, fun n _ hdc ↦ let ⟨h1, h2, _⟩ := Dynamics.isDiophantineDC_iff.mp hdc; hpar ⟨h1, h2⟩⟩

/-! ### 4. Exact Second Iterate Formulas for Corollary 1.3 (`article.tex` lines 281-288) -/

private lemma su2Geodesic_half_one_coe :
    (Dynamics.su2Geodesic (1 / 2) 1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  simpa using Dynamics.su2Geodesic_add_one_half 0

private lemma su2AntiDiag_mul_su2AntiDiag_eq :
    Dynamics.su2AntiDiag * Dynamics.su2AntiDiag = Dynamics.su2Geodesic (1 / 2) 1 :=
  Subtype.ext <| by rw [Submonoid.coe_mul, ← sq, Dynamics.su2AntiDiag_sq, su2Geodesic_half_one_coe]

private lemma su2Geodesic_half_one_mul_comm (g : TauCeti.SU2) :
    Dynamics.su2Geodesic (1 / 2) 1 * g = g * Dynamics.su2Geodesic (1 / 2) 1 :=
  Subtype.ext <| by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, su2Geodesic_half_one_coe, neg_one_mul, mul_neg_one]

private lemma su2AntiDiag_mul_su2Geodesic (r y : ℝ) :
    Dynamics.su2AntiDiag * Dynamics.su2Geodesic r y =
      Dynamics.su2Geodesic r (-y) * Dynamics.su2AntiDiag := by
  have h := congrArg (· * Dynamics.su2AntiDiag) (Dynamics.su2AntiDiag_conj_su2Geodesic r y)
  rwa [mul_assoc, inv_mul_cancel, mul_one] at h

private lemma su2Exp_zero_mul_su2AntiDiag (z : ℂ) :
    Dynamics.su2Exp 0 z * Dynamics.su2AntiDiag =
      Dynamics.su2AntiDiag * Dynamics.su2Exp 0 (starRingEnd ℂ z) := by
  have h := congrArg (· * Dynamics.su2AntiDiag)
    (Dynamics.su2AntiDiag_conj_su2Exp 0 (starRingEnd ℂ z))
  rw [mul_assoc, inv_mul_cancel, mul_one, neg_zero, Complex.conj_conj] at h
  exact h.symm

/-- Exact raw second iterate of `y ↦ su2AntiDiag * su2Geodesic (1 / 2) y * su2Exp 0 z`. -/
theorem erratum_cor1_raw_second_iterate (α x : ℝ) (z : ℂ) :
    Dynamics.cocycleIterate α
        (fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y * Dynamics.su2Exp 0 z) 2 x =
      Dynamics.su2Geodesic (1 / 2) 1 * Dynamics.su2Geodesic (1 / 2) (-(x + α)) *
        Dynamics.su2Exp 0 (starRingEnd ℂ z) * Dynamics.su2Geodesic (1 / 2) x *
        Dynamics.su2Exp 0 z := by
  rw [show (2 : ℤ) = ((1 + 1 : ℕ) : ℤ) by rfl, Dynamics.cocycleIterate_succ_natCast]
  simp only [Nat.cast_one, Dynamics.cocycleIterate_one, one_mul]
  have hswap : Dynamics.su2Geodesic (1 / 2) (x + α) * Dynamics.su2AntiDiag =
      Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) (-(x + α)) := by
    have := su2AntiDiag_mul_su2Geodesic (1 / 2) (-(x + α)); rw [neg_neg] at this; exact this.symm
  have hre : (Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) (x + α) * Dynamics.su2Exp 0 z) *
      (Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) x * Dynamics.su2Exp 0 z) =
      Dynamics.su2AntiDiag * (Dynamics.su2Geodesic (1 / 2) (x + α) *
        (Dynamics.su2Exp 0 z * Dynamics.su2AntiDiag)) *
        Dynamics.su2Geodesic (1 / 2) x * Dynamics.su2Exp 0 z := by simp only [mul_assoc]
  rw [hre, su2Exp_zero_mul_su2AntiDiag, ← mul_assoc (Dynamics.su2Geodesic (1 / 2) (x + α)), hswap,
    ← mul_assoc Dynamics.su2AntiDiag, ← mul_assoc Dynamics.su2AntiDiag Dynamics.su2AntiDiag,
    su2AntiDiag_mul_su2AntiDiag_eq]

/-- Exact raw second iterate of the `SU(2)` normal form at `z = 0`:
`su2Geodesic (1 / 2) 1 * su2Geodesic (1 / 2) (-α)`, i.e., `-su2Geodesic (1 / 2) (-α)`. -/
theorem erratum_cor1_raw_second_iterate_at_zero (α x : ℝ) :
    Dynamics.cocycleIterate α (fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y) 2 x =
      Dynamics.su2Geodesic (1 / 2) 1 * Dynamics.su2Geodesic (1 / 2) (-α) := by
  have h := erratum_cor1_raw_second_iterate α x 0
  simp only [Dynamics.su2Exp_zero, mul_one, map_zero] at h
  rw [h, mul_assoc, ← Dynamics.su2Geodesic_add]; congr 2; ring

/-- Matrix-level sign of the raw second iterate at `z = 0`: `-(su2Geodesic (1 / 2) (-α))`. -/
theorem erratum_cor1_raw_second_iterate_at_zero_coe (α x : ℝ) :
    (↑(Dynamics.cocycleIterate α
        (fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y) 2 x) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      -(Dynamics.su2Geodesic (1 / 2) (-α) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [erratum_cor1_raw_second_iterate_at_zero, Submonoid.coe_mul, su2Geodesic_half_one_coe,
    neg_one_mul]

/-- Projection of the raw second iterate at `z = 0` to `SO(3)`: it equals `Dynamics.so3RotZ α`. -/
theorem erratum_cor1_raw_second_iterate_at_zero_toSO3 (α x : ℝ) :
    TauCeti.SU2.toSO3
        (Dynamics.cocycleIterate α
          (fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y) 2 x) =
      Dynamics.so3RotZ α := by
  have hker : TauCeti.SU2.toSO3 (Dynamics.su2Geodesic (1 / 2) 1) = 1 :=
    (TauCeti.SU2.toSO3_eq_one_iff _).mpr (Or.inr su2Geodesic_half_one_coe)
  have hgeo : Dynamics.su2Geodesic (1 / 2) (-α) = Dynamics.su2Geodesic (-1 / 2) α := by
    simp only [Dynamics.su2Geodesic_def]; congr 1; ring
  rw [erratum_cor1_raw_second_iterate_at_zero, map_mul, hker, one_mul, hgeo,
    Dynamics.toSO3_su2Geodesic_neg_half]

/-- Conjugating the second iterate of the normal form over `2 * α` by `su2Geodesic (1 / 2)`
recovers the Corollary 1.3 formula with `+α` instead of `-α`. -/
theorem erratum_cor1_conjugated_second_iterate (α x : ℝ) (z : ℂ) :
    Dynamics.conjugateCocycle (2 * α) (Dynamics.su2Geodesic (1 / 2))
        (Dynamics.cocycleIterate α
          (fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y *
            Dynamics.su2Exp 0 z) 2) x =
      Dynamics.su2Geodesic (1 / 2) 1 * Dynamics.su2Geodesic (1 / 2) α *
        Dynamics.su2Exp 0 (starRingEnd ℂ z) *
        Dynamics.su2Exp 0 (Complex.exp (2 * Real.pi * x * Complex.I) * z) := by
  rw [Dynamics.conjugateCocycle_apply, erratum_cor1_raw_second_iterate, ← Dynamics.su2Geodesic_neg]
  have hconj : Dynamics.su2Geodesic (1 / 2) x * Dynamics.su2Exp 0 z *
      Dynamics.su2Geodesic (1 / 2) (-x) =
      Dynamics.su2Exp 0 (Complex.exp (2 * Real.pi * x * Complex.I) * z) := by
    rw [Dynamics.su2Geodesic_neg, Dynamics.su2Geodesic_conj_su2Exp]; congr 2; push_cast; ring
  simp only [mul_assoc]
  rw [← mul_assoc (Dynamics.su2Geodesic (1 / 2) (x + 2 * α)) (Dynamics.su2Geodesic (1 / 2) 1),
    ← su2Geodesic_half_one_mul_comm (Dynamics.su2Geodesic (1 / 2) (x + 2 * α))]
  simp only [mul_assoc]
  rw [← mul_assoc (Dynamics.su2Geodesic (1 / 2) (x + 2 * α)), ← Dynamics.su2Geodesic_add,
    show x + 2 * α + -(x + α) = α by ring,
    ← mul_assoc (Dynamics.su2Geodesic (1 / 2) x) (Dynamics.su2Exp 0 z), hconj]
  simp only [mul_assoc]

/-- At `z = 0`, conjugating the second iterate by `su2Geodesic (1 / 2)` flips `-α` to `+α`. -/
theorem erratum_cor1_conjugated_second_iterate_at_zero (α x : ℝ) :
    Dynamics.conjugateCocycle (2 * α) (Dynamics.su2Geodesic (1 / 2))
        (Dynamics.cocycleIterate α
          (fun y ↦ Dynamics.su2AntiDiag * Dynamics.su2Geodesic (1 / 2) y) 2) x =
      Dynamics.su2Geodesic (1 / 2) 1 * Dynamics.su2Geodesic (1 / 2) α := by
  simpa using erratum_cor1_conjugated_second_iterate α x 0

/-- The conjugator `su2Geodesic (1 / 2)` projects via `TauCeti.SU2.toSO3` to a `C^∞` `1`-periodic
`SO(3)` loop (`x ↦ so3RotZ (-x)`). -/
theorem erratum_cor1_conjugator_isSmoothPeriodicSO3 :
    Dynamics.IsSmoothPeriodicSO3 1 (TauCeti.SU2.toSO3 ∘ Dynamics.su2Geodesic (1 / 2)) := by
  have hfun : TauCeti.SU2.toSO3 ∘ Dynamics.su2Geodesic (1 / 2) = fun x ↦ Dynamics.so3RotZ (-x) := by
    ext1 x
    have hgeo : Dynamics.su2Geodesic (1 / 2) x = Dynamics.su2Geodesic (-1 / 2) (-x) := by
      simp only [Dynamics.su2Geodesic_def]; congr 1; ring
    exact (congrArg TauCeti.SU2.toSO3 hgeo).trans (Dynamics.toSO3_su2Geodesic_neg_half (-x))
  rw [hfun]
  simpa only [Dynamics.so3RotZ_neg] using Dynamics.isSmoothPeriodicSO3_so3RotZ.inv

/-! ### 5. Sharp Repair Verification on `Real.sqrt 2` -/

/-- Sharp repair verification on `Real.sqrt 2`: `IsDualDC` matches `IsDiophantineDC` for
`2 * α`, and `IsDualRDC 16 1 (Real.sqrt 2)` gives infinitely many `n` with
`IsDiophantineDC 8 1 (2 * gaussMap^[n] (Int.fract √2))`. -/
theorem sharp_repair_sqrt_two :
    Irrational (Real.sqrt 2) ∧
      Dynamics.IsDualDC 16 1 (Real.sqrt 2) ∧
      Dynamics.IsDiophantineDC 8 1 (2 * Real.sqrt 2) ∧
      Dynamics.IsDualRDC 16 1 (Real.sqrt 2) ∧
      ∃ᶠ n in Filter.atTop,
        Dynamics.IsDiophantineDC 8 1 (2 * GenContFract.gaussMap^[n] (Int.fract (Real.sqrt 2))) := by
  refine ⟨irrational_sqrt_two, Dynamics.isDualDC_sqrt_two, ?_, Dynamics.isDualRDC_sqrt_two, ?_⟩
  · have h := (Dynamics.isDualDC_iff_two_mul (γ := 16) (τ := 1) (α := Real.sqrt 2)
      (by norm_num) le_rfl).mp Dynamics.isDualDC_sqrt_two
    rwa [show (16 : ℝ) / 2 = 8 by norm_num] at h
  · have h := Dynamics.isDualRDC_sqrt_two.two_mul_isDiophantineDC_frequently
    rwa [show (16 : ℝ) / 2 = 8 by norm_num] at h

end Papers.arxiv_2602_08514

end
