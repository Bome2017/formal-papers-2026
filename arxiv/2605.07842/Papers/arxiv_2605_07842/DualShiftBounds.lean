module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Cheng, Baixiang Wu, Jun Xian, "Stable
   phase retrieval from short-time linear canonical transforms of signals in Gaussian
   shift-invariant spaces", arXiv:2605.07842, https://arxiv.org/abs/2605.07842. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07842.GaussianDualDecay

/-!
# Geometric Shift-Sum Bounds and Uniform Dual Shift Constants

This module establishes the geometric shift-sum bounds (Eq. (20) and Eq. (22)) and the tail
shift-sum estimate used in the sampling/truncation analysis of `arXiv:2605.07842`.

## Main declarations

* `summable_and_tsum_exp_neg_abs_sub_mul_le`, `tsum_tail_exp_neg_abs_sub_mul_le`
* `dualShiftConst`, `dualShiftConst_pos`
* `summable_and_tsum_norm_translate_dualTensorGaussian_le`,
  `summable_and_tsum_norm_translate_dualGaussian_le`

## Source correspondence

Corresponds to Section 4 (Eq. (20), Eq. (22)) and Section 5.2 (tail decay estimate) of
`stlct_pr_arXiv.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07842

private lemma geom_one_div_one_sub_exp_le {u : ℝ} (hu : 0 < u) :
    (∑' n : ℕ, (Real.exp (-u)) ^ n) ≤ 1 + 1 / u := by
  have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt]
  have h1 : 0 < 1 - Real.exp (-u) := sub_pos.mpr hlt
  have hexp := Real.add_one_le_exp u
  have hprod : 1 = Real.exp u * Real.exp (-u) := by rw [← Real.exp_add]; simp
  have hu_exp : (u + 1) * Real.exp (-u) ≤ 1 := by
    calc (u + 1) * Real.exp (-u)
        ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-u)).le
      _ = 1 := hprod.symm
  have hnum : u ≤ (u + 1) * (1 - Real.exp (-u)) := by nlinarith
  have hdiv : 1 ≤ (1 + 1 / u) * (1 - Real.exp (-u)) := by
    rw [one_add_div hu.ne', div_mul_eq_mul_div, one_le_div hu]
    exact hnum
  calc (1 - Real.exp (-u))⁻¹ = 1 * (1 - Real.exp (-u))⁻¹ := (one_mul _).symm
    _ ≤ ((1 + 1 / u) * (1 - Real.exp (-u))) * (1 - Real.exp (-u))⁻¹ :=
        mul_le_mul_of_nonneg_right hdiv (inv_pos.mpr h1).le
    _ = 1 + 1 / u := mul_inv_cancel_right₀ h1.ne' _

private lemma exp_neg_mul_geom_le {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) * (∑' n : ℕ, (Real.exp (-u)) ^ n) ≤ 1 / u := by
  have hlt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) hlt]
  have h1 : 0 < 1 - Real.exp (-u) := sub_pos.mpr hlt
  have hexp := Real.add_one_le_exp u
  have hprod : 1 = Real.exp u * Real.exp (-u) := by rw [← Real.exp_add]; simp
  have hu_exp : (u + 1) * Real.exp (-u) ≤ 1 := by
    calc (u + 1) * Real.exp (-u)
        ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-u)).le
      _ = 1 := hprod.symm
  have hnum : u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by linarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ h1 hu]
  linarith

private lemma tsum_int_eq_add_negSucc {f : ℤ → ℝ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' m : ℕ, f m) + (∑' m : ℕ, f (Int.negSucc m)) := by
  have h1 : Summable ((fun c ↦ f (Equiv.intEquivNatSumNat.symm c)) ∘ Sum.inl) :=
    (summable_int_iff_summable_nat_and_neg.mp hf).1
  have h2 : Summable ((fun c ↦ f (Equiv.intEquivNatSumNat.symm c)) ∘ Sum.inr) :=
    hf.comp_injective fun _ _ h ↦ Int.negSucc.inj h
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq, h1.tsum_sum h2]
  rfl

/-- Geometric shift-sum bound: for all `ν > 0`, `δ > 0`, and `x : ℝ`,
`∑' n : ℤ, exp(-ν |x - δ n|) ≤ 2 (1 + 1 / (ν δ))`. -/
theorem summable_and_tsum_exp_neg_abs_sub_mul_le {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) (x : ℝ) :
    Summable (fun n : ℤ ↦ Real.exp (-ν * |x - δ * n|)) ∧
      (∑' n : ℤ, Real.exp (-ν * |x - δ * n|)) ≤ 2 * (1 + 1 / (ν * δ)) := by
  let k : ℤ := ⌊x / δ⌋
  have hlo : (k : ℝ) * δ ≤ x := (le_div_iff₀ hδ).mp (Int.floor_le (x / δ))
  have hhi : x < ((k : ℝ) + 1) * δ := by
    simpa only [Int.cast_add, Int.cast_one] using
      (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x / δ))
  have hge1_branch (m : ℕ) :
      Real.exp (-ν * |x - δ * ((k + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)|) ≤
        (Real.exp (-(ν * δ))) ^ m := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hcast : ((k + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) = (k : ℝ) + (m : ℝ) + 1 := by
      push_cast; ring
    have habs : (m : ℝ) * δ ≤ |x - δ * ((k + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)| := by
      rw [hcast, ← abs_neg (x - δ * ((k : ℝ) + (m : ℝ) + 1)), neg_sub]
      exact (by nlinarith : (m : ℝ) * δ ≤ δ * ((k : ℝ) + (m : ℝ) + 1) - x).trans (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left habs hν.le]
  have hnonpos_branch (m : ℕ) :
      Real.exp (-ν * |x - δ * ((k - (m : ℤ) : ℤ) : ℝ)|) ≤
        (Real.exp (-(ν * δ))) ^ m := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hcast : ((k - (m : ℤ) : ℤ) : ℝ) = (k : ℝ) - (m : ℝ) := by push_cast; ring
    have habs : (m : ℝ) * δ ≤ |x - δ * ((k - (m : ℤ) : ℤ) : ℝ)| := by
      rw [hcast]
      exact (by nlinarith : (m : ℝ) * δ ≤ x - δ * ((k : ℝ) - (m : ℝ))).trans (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_left habs hν.le]
  have hgeom : Summable fun m : ℕ ↦ (Real.exp (-(ν * δ))) ^ m :=
    summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hν hδ)))
  have hs_ge1 := Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hge1_branch hgeom
  have hs_nonpos := Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hnonpos_branch hgeom
  have hs_shift : Summable fun j : ℤ ↦ Real.exp (-ν * |x - δ * ((k + j : ℤ) : ℝ)|) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · rw [← summable_nat_add_iff 1]; simpa only [Nat.cast_add, Nat.cast_one] using hs_ge1
    · refine hs_nonpos.congr fun m ↦ ?_; congr 3
  have hs_orig : Summable fun n : ℤ ↦ Real.exp (-ν * |x - δ * n|) :=
    (Equiv.addLeft k).summable_iff.mp hs_shift
  refine ⟨hs_orig, ?_⟩
  rw [← (Equiv.addLeft k).tsum_eq]
  simp only [Equiv.coe_addLeft]
  have hs_neg_shift : Summable fun j : ℤ ↦ Real.exp (-ν * |x - δ * ((k - j : ℤ) : ℝ)|) :=
    (Equiv.neg ℤ).summable_iff.mp
      (hs_shift.congr fun j ↦ by simp [sub_eq_add_neg])
  have hneg_tsum :
      (∑' j : ℤ, Real.exp (-ν * |x - δ * ((k + j : ℤ) : ℝ)|)) =
        ∑' j : ℤ, Real.exp (-ν * |x - δ * ((k - j : ℤ) : ℝ)|) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun j ↦ by rw [Equiv.neg_apply, Int.sub_eq_add_neg]
  rw [hneg_tsum, tsum_int_eq_add_negSucc hs_neg_shift]
  have h1 := (hs_nonpos.tsum_le_tsum hnonpos_branch hgeom).trans
    (geom_one_div_one_sub_exp_le (mul_pos hν hδ))
  have h2 : (∑' m : ℕ, Real.exp (-ν * |x - δ * ((k - (Int.negSucc m : ℤ) : ℤ) : ℝ)|)) ≤
      1 + 1 / (ν * δ) := by
    have heq :
        (fun m : ℕ ↦ Real.exp (-ν * |x - δ * ((k - (Int.negSucc m : ℤ) : ℤ) : ℝ)|)) =
          fun m : ℕ ↦ Real.exp (-ν * |x - δ * ((k + ((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)|) := by
      funext m; congr 3
    rw [heq]; exact (hs_ge1.tsum_le_tsum hge1_branch hgeom).trans
      (geom_one_div_one_sub_exp_le (mul_pos hν hδ))
  linarith

/-- Sharp geometric tail shift-sum bound valid for all `N : ℕ` and `|x| ≤ B`:
with `m : ℤ := (N : ℤ) - ⌈B / δ⌉`,
`∑' n : ℤ, (if (N : ℝ) < |(n : ℝ)| then exp(-ν |x - δ n|) else 0) ≤ (2 / (ν δ)) exp(-ν δ m)`. -/
theorem tsum_tail_exp_neg_abs_sub_mul_le {ν δ B : ℝ} (hν : 0 < ν) (hδ : 0 < δ) {x : ℝ}
    (hx : |x| ≤ B) (N : ℕ) :
    (∑' n : ℤ, if (N : ℝ) < |(n : ℝ)| then Real.exp (-ν * |x - δ * n|) else 0) ≤
      (2 / (ν * δ)) * Real.exp (-ν * δ * ((N : ℤ) - ⌈B / δ⌉ : ℝ)) := by
  let m : ℤ := (N : ℤ) - ⌈B / δ⌉
  have hs_all := (summable_and_tsum_exp_neg_abs_sub_mul_le hν hδ x).1
  let f : ℤ → ℝ := fun n ↦ if (N : ℝ) < |(n : ℝ)| then Real.exp (-ν * |x - δ * n|) else 0
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun n ↦ by dsimp only [f]; split_ifs <;> positivity)
      (fun n ↦ by dsimp only [f]; split_ifs; exacts [le_rfl, Real.exp_nonneg _]) hs_all
  change (∑' n : ℤ, f n) ≤ _
  by_cases hm : 0 ≤ m
  · have hBδ : B ≤ δ * (⌈B / δ⌉ : ℝ) := by
      calc B = δ * (B / δ) := by field_simp [hδ.ne']
        _ ≤ δ * (⌈B / δ⌉ : ℝ) := mul_le_mul_of_nonneg_left (Int.le_ceil _) hδ.le
    have hxN : |x| + δ * (m : ℝ) ≤ δ * (N : ℝ) := by
      have hm_eq : (m : ℝ) = (N : ℝ) - (⌈B / δ⌉ : ℝ) := by dsimp only [m]; push_cast; ring
      rw [hm_eq]; linarith
    have hgeom : Summable fun k : ℕ ↦ (Real.exp (-(ν * δ))) ^ k :=
      summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hν hδ)))
    have hpos_term (k : ℕ) :
        Real.exp (-ν * |x - δ * (((N + 1 + k : ℕ) : ℤ) : ℝ)|) ≤
          Real.exp (-ν * δ * (m : ℝ)) * Real.exp (-(ν * δ)) * (Real.exp (-(ν * δ))) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hcast : (((N + 1 + k : ℕ) : ℤ) : ℝ) = (N : ℝ) + 1 + (k : ℝ) := by push_cast; ring
      have hdiff : δ * (m : ℝ) + δ + δ * (k : ℝ) ≤ δ * ((N : ℝ) + 1 + (k : ℝ)) - x := by
        linarith [le_abs_self x]
      have habs : δ * (m : ℝ) + δ + δ * (k : ℝ) ≤
          |x - δ * (((N + 1 + k : ℕ) : ℤ) : ℝ)| := by
        rw [hcast, ← abs_neg (x - δ * ((N : ℝ) + 1 + (k : ℝ))), neg_sub]
        exact hdiff.trans (le_abs_self _)
      linarith [mul_le_mul_of_nonneg_left habs hν.le]
    have hneg_term (k : ℕ) :
        Real.exp (-ν * |x - δ * (Int.negSucc (N + k) : ℝ)|) ≤
          Real.exp (-ν * δ * (m : ℝ)) * Real.exp (-(ν * δ)) * (Real.exp (-(ν * δ))) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hcast : (Int.negSucc (N + k) : ℝ) = -((N : ℝ) + 1 + (k : ℝ)) := by push_cast; ring
      have hdiff : δ * (m : ℝ) + δ + δ * (k : ℝ) ≤ x + δ * ((N : ℝ) + 1 + (k : ℝ)) := by
        linarith [neg_abs_le x]
      have habs : δ * (m : ℝ) + δ + δ * (k : ℝ) ≤
          |x - δ * (Int.negSucc (N + k) : ℝ)| := by
        rw [hcast,
          show x - δ * -((N : ℝ) + 1 + (k : ℝ)) = x + δ * ((N : ℝ) + 1 + (k : ℝ)) by ring]
        exact hdiff.trans (le_abs_self _)
      linarith [mul_le_mul_of_nonneg_left habs hν.le]
    rw [tsum_int_eq_add_negSucc hf_sum]
    have hf_nat := (summable_int_iff_summable_nat_and_neg.mp hf_sum).1
    have hf_neg : Summable fun j : ℕ ↦ f (Int.negSucc j) :=
      hf_sum.comp_injective fun _ _ h ↦ by omega
    rw [← hf_nat.sum_add_tsum_nat_add (N + 1), ← hf_neg.sum_add_tsum_nat_add N]
    have hz1 : (∑ j ∈ Finset.range (N + 1), f j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hle : |((j : ℤ) : ℝ)| ≤ (N : ℝ) := by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : j ≤ N)
      dsimp only [f]; rw [ite_eq_right (fun hlt ↦ absurd hlt (not_lt.mpr hle))]
    have hz2 : (∑ j ∈ Finset.range N, f (Int.negSucc j)) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hle : |(Int.negSucc j : ℝ)| ≤ (N : ℝ) := by
        have hcast : (Int.negSucc j : ℝ) = -((j + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : j + 1 ≤ N)
      dsimp only [f]; rw [ite_eq_right (fun hlt ↦ absurd hlt (not_lt.mpr hle))]
    rw [hz1, hz2, zero_add, zero_add]
    have htail1 :
        (∑' k : ℕ, f ((k + (N + 1) : ℕ) : ℤ)) ≤
          (1 / (ν * δ)) * Real.exp (-ν * δ * (m : ℝ)) := by
      have hfn : (fun k : ℕ ↦ f ((k + (N + 1) : ℕ) : ℤ)) =
          fun k : ℕ ↦ Real.exp (-ν * |x - δ * (((N + 1 + k : ℕ) : ℤ) : ℝ)|) := by
        funext k; dsimp only [f]
        have hgt : (N : ℝ) < |(((k + (N + 1) : ℕ) : ℤ) : ℝ)| := by
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : N < k + (N + 1))
        split_ifs
        rw [add_comm k (N + 1)]
      rw [hfn]
      have hs1 :=
        Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hpos_term (hgeom.mul_left _)
      calc (∑' k : ℕ, Real.exp (-ν * |x - δ * (((N + 1 + k : ℕ) : ℤ) : ℝ)|))
          ≤ ∑' k : ℕ, Real.exp (-ν * δ * (m : ℝ)) * Real.exp (-(ν * δ)) *
              (Real.exp (-(ν * δ))) ^ k :=
            hs1.tsum_le_tsum hpos_term (hgeom.mul_left _)
        _ = Real.exp (-ν * δ * (m : ℝ)) *
              (Real.exp (-(ν * δ)) * ∑' k : ℕ, (Real.exp (-(ν * δ))) ^ k) := by
            rw [tsum_mul_left, mul_assoc]
        _ ≤ Real.exp (-ν * δ * (m : ℝ)) * (1 / (ν * δ)) :=
            mul_le_mul_of_nonneg_left (exp_neg_mul_geom_le (mul_pos hν hδ)) (Real.exp_nonneg _)
        _ = (1 / (ν * δ)) * Real.exp (-ν * δ * (m : ℝ)) := mul_comm _ _
    have htail2 :
        (∑' k : ℕ, f (Int.negSucc (k + N))) ≤ (1 / (ν * δ)) * Real.exp (-ν * δ * (m : ℝ)) := by
      have hfn : (fun k : ℕ ↦ f (Int.negSucc (k + N))) =
          fun k : ℕ ↦ Real.exp (-ν * |x - δ * (Int.negSucc (N + k) : ℝ)|) := by
        funext k; dsimp only [f]
        have hgt : (N : ℝ) < |(Int.negSucc (k + N) : ℝ)| := by
          have hcast : (Int.negSucc (k + N) : ℝ) = -(((N + 1 + k : ℕ) : ℝ)) := by
            push_cast; ring
          rw [hcast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (by omega : N < N + 1 + k)
        split_ifs
        rw [add_comm k N]
      rw [hfn]
      have hs2 :=
        Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hneg_term (hgeom.mul_left _)
      calc (∑' k : ℕ, Real.exp (-ν * |x - δ * (Int.negSucc (N + k) : ℝ)|))
          ≤ ∑' k : ℕ, Real.exp (-ν * δ * (m : ℝ)) * Real.exp (-(ν * δ)) *
              (Real.exp (-(ν * δ))) ^ k :=
            hs2.tsum_le_tsum hneg_term (hgeom.mul_left _)
        _ = Real.exp (-ν * δ * (m : ℝ)) *
              (Real.exp (-(ν * δ)) * ∑' k : ℕ, (Real.exp (-(ν * δ))) ^ k) := by
            rw [tsum_mul_left, mul_assoc]
        _ ≤ Real.exp (-ν * δ * (m : ℝ)) * (1 / (ν * δ)) :=
            mul_le_mul_of_nonneg_left (exp_neg_mul_geom_le (mul_pos hν hδ)) (Real.exp_nonneg _)
        _ = (1 / (ν * δ)) * Real.exp (-ν * δ * (m : ℝ)) := mul_comm _ _
    calc (∑' k : ℕ, f ((k + (N + 1) : ℕ) : ℤ)) + ∑' k : ℕ, f (Int.negSucc (k + N))
        ≤ (1 / (ν * δ)) * Real.exp (-ν * δ * (m : ℝ)) +
            (1 / (ν * δ)) * Real.exp (-ν * δ * (m : ℝ)) := add_le_add htail1 htail2
      _ = (2 / (ν * δ)) * Real.exp (-ν * δ * ((N : ℤ) - ⌈B / δ⌉ : ℝ)) := by
          dsimp only [m]; push_cast; ring
  · have hm_neg : 1 ≤ (-m : ℤ) := by omega
    have hm_r : (1 : ℝ) ≤ -(((N : ℤ) - ⌈B / δ⌉ : ℤ) : ℝ) := by exact_mod_cast hm_neg
    have hle_all : (∑' n : ℤ, f n) ≤ ∑' n : ℤ, Real.exp (-ν * |x - δ * n|) :=
      hf_sum.tsum_le_tsum (fun n ↦ by dsimp only [f]; split_ifs; exacts [le_rfl, Real.exp_nonneg _])
        hs_all
    have hsum_all := (summable_and_tsum_exp_neg_abs_sub_mul_le hν hδ x).2
    have hexp_u : ν * δ + 1 ≤ Real.exp (ν * δ) := Real.add_one_le_exp (ν * δ)
    have hexp_m : Real.exp (ν * δ) ≤ Real.exp (-ν * δ * ((N : ℤ) - ⌈B / δ⌉ : ℝ)) := by
      push_cast at hm_r ⊢
      exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hν hδ])
    have hu_pos : 0 < ν * δ := mul_pos hν hδ
    calc (∑' n : ℤ, f n)
        ≤ 2 * (1 + 1 / (ν * δ)) := hle_all.trans hsum_all
      _ = (2 / (ν * δ)) * (ν * δ + 1) := by field_simp [hu_pos.ne']
      _ ≤ (2 / (ν * δ)) * Real.exp (-ν * δ * ((N : ℤ) - ⌈B / δ⌉ : ℝ)) :=
          mul_le_mul_of_nonneg_left (hexp_u.trans hexp_m) (by positivity)

/-- Dual stability constant `C(σ, β)` upper bound (Eq. (20) & Eq. (22)):
`2 K(σ, β) (1 + 2 / (ν(σ, β) β))`. -/
def dualShiftConst (σ β : ℝ) : ℝ :=
  2 * dualDecayConst σ β * (1 + 2 / (dualDecayRate σ β * β))

theorem dualShiftConst_def (σ β : ℝ) :
    dualShiftConst σ β = 2 * dualDecayConst σ β * (1 + 2 / (dualDecayRate σ β * β)) := by rfl

/-- Strict positivity of `dualShiftConst σ β` for `σ > 0` and `β > 0`. -/
theorem dualShiftConst_pos {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    0 < dualShiftConst σ β := by
  have hK := dualDecayConst_pos hσ hβ
  have hν := dualDecayRate_pos hσ hβ
  rw [dualShiftConst_def]
  positivity

/-- Uniform dual shift-sum bound (Eq. (20) & Eq. (22)): for all `σ > 0`, `β > 0`, and `ξ t : ℝ`,
`∑' n : ℤ, ‖φ̃_ξ(t - (β / 2) n)‖ ≤ √2 exp(ξ² / (4 σ²)) dualShiftConst σ β`. -/
theorem summable_and_tsum_norm_translate_dualTensorGaussian_le {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (ξ t : ℝ) :
    Summable (fun n : ℤ ↦ ‖dualTensorGaussian σ β ξ (t - (β / 2) * n)‖) ∧
      (∑' n : ℤ, ‖dualTensorGaussian σ β ξ (t - (β / 2) * n)‖) ≤
        Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) * dualShiftConst σ β := by
  have hν := dualDecayRate_pos hσ hβ
  have hK := dualDecayConst_pos hσ hβ
  obtain ⟨hs_exp, hsum_exp⟩ :=
    summable_and_tsum_exp_neg_abs_sub_mul_le hν (half_pos hβ) (t - ξ / 2)
  let pre : ℝ := Real.sqrt 2 * dualDecayConst σ β * Real.exp (ξ ^ 2 / (4 * σ ^ 2))
  have hterm (n : ℤ) :
      ‖dualTensorGaussian σ β ξ (t - (β / 2) * n)‖ ≤
        pre * Real.exp (-dualDecayRate σ β * |(t - ξ / 2) - (β / 2) * n|) := by
    have h := norm_dualTensorGaussian_le hσ hβ ξ (t - (β / 2) * n)
    rwa [show t - (β / 2) * (n : ℝ) - ξ / 2 = (t - ξ / 2) - (β / 2) * (n : ℝ) by ring] at h
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hs_exp.mul_left pre)
  refine ⟨hs, ?_⟩
  refine (hs.tsum_le_tsum hterm (hs_exp.mul_left pre)).trans ?_
  rw [tsum_mul_left]
  calc pre * (∑' n : ℤ, Real.exp (-dualDecayRate σ β * |(t - ξ / 2) - (β / 2) * n|))
      ≤ pre * (2 * (1 + 1 / (dualDecayRate σ β * (β / 2)))) :=
        mul_le_mul_of_nonneg_left hsum_exp (by positivity)
    _ = Real.sqrt 2 * Real.exp (ξ ^ 2 / (4 * σ ^ 2)) * dualShiftConst σ β := by
        dsimp only [pre]; rw [dualShiftConst_def]; field_simp [hβ.ne']

/-- Uniform dual shift-sum bound for `dualGaussian`: for all `σ > 0`, `β > 0`, and `t : ℝ`,
`∑' n : ℤ, ‖φ̃(t - β n)‖ ≤ √2 dualShiftConst (√2 σ) (2 β)`. -/
theorem summable_and_tsum_norm_translate_dualGaussian_le {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β)
    (t : ℝ) :
    Summable (fun n : ℤ ↦ ‖dualGaussian σ β (t - β * n)‖) ∧
      (∑' n : ℤ, ‖dualGaussian σ β (t - β * n)‖) ≤
        Real.sqrt 2 * dualShiftConst (Real.sqrt 2 * σ) (2 * β) := by
  have h := summable_and_tsum_norm_translate_dualTensorGaussian_le
    (by positivity : 0 < Real.sqrt 2 * σ) (by positivity : 0 < 2 * β) 0 t
  simpa [dualGaussian_apply] using h

end Papers.arxiv_2605_07842
