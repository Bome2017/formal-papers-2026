module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07088.SixMultPolygon

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Edge Directions and Diameter Characterization of the $6k$-Gon

This module proves the edge-direction bijection (`clm:directions`) modulo $\pi$ for the
equilateral $6k$-gon $Y$, derives the exact diameter $\mathrm{diam}(Y) = \cos(\pi/(2n))$
(`lem:diamY`), verifies diameter-$2$ feasibility and exact diameter $\mathrm{diam}(P) = 2$ for
the rescaled polygon $P$, and expresses $\overline{\Delta}(P)$ in terms of
$\Delta(Y)/\Delta(X)$.

## Main declarations

- `Papers.arxiv_2603_07088.sixMultDirIdx_mod_bijective`: exact direction set modulo $\pi$
  (`clm:directions`)
- `Papers.arxiv_2603_07088.exists_sign_sixMultEdgeY_eq`: signed edge-vector representation for
  signed chord differences
- `Papers.arxiv_2603_07088.diam_sixMultY_eq`,
  `Papers.arxiv_2603_07088.isDiamTwoFeasible_sixMultPoly`,
  `Papers.arxiv_2603_07088.diam_sixMultPoly_eq`: diameter characterization (`lem:diamY`) and
  diameter-$2$ feasibility of $P$
- `Papers.arxiv_2603_07088.discProd_sixMultPoly`,
  `Papers.arxiv_2603_07088.normalizedDiscProd_sixMultPoly_eq`: $\Delta(P)$ and
  $\overline{\Delta}(P)$ in terms of $\Delta(Y)/\Delta(X)$

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 4: `lem:diamY` and rescaling $P$
  - Appendix B: `clm:directions` and upper bound proof of `lem:diamY`

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### Edge Directions (`clm:directions`) and Diameter of `Y` (`lem:diamY`) -/

private def dirMod (k : ℕ) (r : Fin (6 * k)) : Fin (6 * k) :=
  ⟨sixMultDirIdx k r.val % (6 * k), Nat.mod_lt _ (by have := r.isLt; omega)⟩

private def dirRecover (k m : ℕ) : ℕ :=
  if m % 2 = 0 then
    if m < 2 * k then m / 2 else if m < 4 * k then (m + 6 * k) / 2 else m / 2
  else
    if m < 2 * k - 1 then (m + 1 + 6 * k) / 2
    else if m < 4 * k - 1 then (m + 1) / 2
    else if m < 6 * k - 1 then (m + 1 + 6 * k) / 2 else 3 * k

private lemma dirRecover_dirMod {k : ℕ} (hk : 1 ≤ k) (r : Fin (6 * k)) :
    dirRecover k (dirMod k r).val = r.val := by
  have hr := r.isLt; have hd_lt : r.val / k < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hrem : k * (r.val / k) + r.val % k = r.val := Nat.div_add_mod r.val k
  have hm_lt : r.val % k < k := Nat.mod_lt r.val (by omega)
  dsimp [dirMod]; rw [sixMultDirIdx_def]
  have step (q : ℕ) (hqlt : q < 6) (hq : r.val / k = q) : dirRecover k
      ((if (r.val / k) % 2 = 0 then 2 * r.val else 2 * r.val - 1) % (6 * k)) = r.val := by
    rw [hq] at hrem ⊢
    rcases q with _ | _ | _ | _ | _ | _ | n <;> norm_num
    · rw [Nat.mod_eq_of_lt (by omega)]; dsimp [dirRecover]; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]; dsimp [dirRecover]; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]; dsimp [dirRecover]; split_ifs <;> omega
    · by_cases hr3 : r.val = 3 * k
      · rw [Nat.mod_eq_of_lt (by omega)]; dsimp [dirRecover]; split_ifs <;> omega
      · rw [Nat.mod_eq_sub_mod (by omega : 6 * k ≤ 2 * r.val - 1),
          Nat.mod_eq_of_lt (by omega)]; dsimp [dirRecover]; split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega : 6 * k ≤ 2 * r.val),
        Nat.mod_eq_of_lt (by omega)]; dsimp [dirRecover]; split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod (by omega : 6 * k ≤ 2 * r.val - 1),
        Nat.mod_eq_of_lt (by omega)]; dsimp [dirRecover]; split_ifs <;> omega
    · omega
  exact step (r.val / k) hd_lt rfl

/-- Claim: the map `r ↦ sixMultDirIdx k r % (6 * k)` is a bijection on
`Fin (6 * k)`, so every direction `m * δ (mod π)` occurs on a unique edge of $Y$. -/
theorem sixMultDirIdx_mod_bijective {k : ℕ} (hk : 1 ≤ k) :
    Function.Bijective (fun r : Fin (6 * k) ↦
      (⟨sixMultDirIdx k r.val % (6 * k), Nat.mod_lt _ (by omega)⟩ : Fin (6 * k))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r s hrs ↦ ?_, rfl⟩
  have hr := dirRecover_dirMod hk r; have hs := dirRecover_dirMod hk s
  have hm := congr_arg Fin.val hrs; dsimp only [dirMod] at hr hs hm
  exact Fin.ext (by rw [← hr, ← hs, hm])

theorem exists_sign_sixMultEdgeY_eq {k : ℕ} (hk : 1 ≤ k) (I : Finset (Fin (6 * k))) :
    ∃ ε : Fin (6 * k) → ℝ, (∀ m, ε m = 1 ∨ ε m = -1) ∧
      (∑ r ∈ I, sixMultEdgeY k r - ∑ r ∈ Finset.univ \ I, sixMultEdgeY k r) =
        ∑ m : Fin (6 * k), (ε m : ℂ) * (sixMultEdgeLen k : ℂ) *
          Complex.exp (Complex.I * ((m.val : ℝ) * sixMultDelta k)) := by
  let f : Fin (6 * k) → Fin (6 * k) := fun r ↦
    ⟨sixMultDirIdx k r.val % (6 * k), Nat.mod_lt _ (by omega)⟩
  let e : Fin (6 * k) ≃ Fin (6 * k) := Equiv.ofBijective f (sixMultDirIdx_mod_bijective hk)
  let σ : Fin (6 * k) → ℝ := fun r ↦
    (if r ∈ I then 1 else -1) * (-1 : ℝ) ^ (sixMultDirIdx k r.val / (6 * k))
  refine ⟨fun m ↦ σ (e.symm m), fun m ↦ ?_, ?_⟩
  · dsimp [σ]; rcases neg_one_pow_eq_or (R := ℝ)
      (sixMultDirIdx k (e.symm m).val / (6 * k)) with h | h <;> split_ifs <;> simp [h]
  · have hedge (r : Fin (6 * k)) : sixMultEdgeY k r =
        (((-1 : ℝ) ^ (sixMultDirIdx k r.val / (6 * k)) : ℝ) : ℂ) * (sixMultEdgeLen k : ℂ) *
          Complex.exp (Complex.I * (((e r).val : ℝ) * sixMultDelta k)) := by
      rw [sixMultEdgeY_def, sixMultEdgeYNat_def]
      set q := sixMultDirIdx k r.val / (6 * k); set m := sixMultDirIdx k r.val % (6 * k)
      have hcast : ((sixMultDirIdx k r.val : ℝ) : ℂ) = 6 * (k : ℂ) * (q : ℂ) + (m : ℂ) := by
        exact_mod_cast (Nat.div_add_mod (sixMultDirIdx k r.val) (6 * k)).symm
      rw [show (e r).val = m from rfl,
        show Complex.I * (((sixMultDirIdx k r.val : ℝ) : ℂ) * (sixMultDelta k : ℂ)) =
          (q : ℂ) * (Complex.I * (6 * (k : ℂ) * (sixMultDelta k : ℂ))) +
            Complex.I * ((m : ℝ) * sixMultDelta k) by rw [hcast]; push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul, exp_six_mul_sixMultDelta hk]; push_cast; ring
    have hsplit : ∑ r ∈ I, sixMultEdgeY k r - ∑ r ∈ Finset.univ \ I, sixMultEdgeY k r =
        ∑ r : Fin (6 * k), (σ r : ℂ) * (sixMultEdgeLen k : ℂ) *
          Complex.exp (Complex.I * (((e r).val : ℝ) * sixMultDelta k)) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ I), sub_eq_add_neg, ← Finset.sum_neg_distrib,
        add_comm (∑ r ∈ I, sixMultEdgeY k r)]
      congr 1
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hedge r]; dsimp [σ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hr).2]
        push_cast; ring
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hedge r]; dsimp [σ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]; push_cast; ring
    rw [hsplit]; exact Fintype.sum_equiv e _ _ fun _ ↦ by simp only [Equiv.symm_apply_apply]

private lemma sum_abs_cos_mul_delta_le {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    Real.sin (sixMultDelta k / 2) *
        ∑ m ∈ Finset.range (6 * k), |Real.cos (t - (m : ℝ) * sixMultDelta k)| ≤ 1 := by
  set δ := sixMultDelta k; have hδpos := sixMultDelta_pos hk
  have h6 := six_mul_cast_mul_sixMultDelta hk
  let q : ℤ := Int.floor ((t + Real.pi / 2) / Real.pi); let t₀ : ℝ := t - (q : ℝ) * Real.pi
  have ht₀_lo : -(Real.pi / 2) ≤ t₀ := by
    have h := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((t + Real.pi / 2) / Real.pi))
    dsimp [t₀]; linarith
  have ht₀_hi : t₀ < Real.pi / 2 := by
    have h := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one ((t + Real.pi / 2) / Real.pi))
    dsimp [t₀]; linarith
  have hcos_shift (m : ℕ) : |Real.cos (t - (m : ℝ) * δ)| = |Real.cos (t₀ - (m : ℝ) * δ)| := by
    rw [show t - (m : ℝ) * δ = (t₀ - (m : ℝ) * δ) + (q : ℝ) * Real.pi by dsimp [t₀]; ring,
      Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  simp_rw [hcos_shift]
  let M : ℕ := Nat.floor ((t₀ + Real.pi / 2) / δ)
  have hM_lt : M < 6 * k := (Nat.floor_lt (div_nonneg (by linarith) hδpos.le)).mpr <| by
    rw [div_lt_iff₀ hδpos]; push_cast; linarith
  have hM_le : (M : ℝ) * δ ≤ t₀ + Real.pi / 2 :=
    (le_div_iff₀ hδpos).mp (Nat.floor_le (div_nonneg (by linarith) hδpos.le))
  have hM_hi : t₀ + Real.pi / 2 < ((M : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδpos).mp (Nat.lt_floor_add_one _)
  let z : ℂ := Complex.exp (-Complex.I * δ)
  let W : ℂ := ∑ m ∈ Finset.range (M + 1), z ^ m - ∑ m ∈ Finset.Ico (M + 1) (6 * k), z ^ m
  have hz_pow (m : ℕ) : Complex.exp (-Complex.I * ((m : ℝ) * δ)) = z ^ m := by
    dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hS_eq : ∑ m ∈ Finset.range (6 * k), |Real.cos (t₀ - (m : ℝ) * δ)| =
      (Complex.exp (Complex.I * t₀) * W).re := by
    have hpos : ∑ m ∈ Finset.range (M + 1), |Real.cos (t₀ - (m : ℝ) * δ)| =
        ∑ m ∈ Finset.range (M + 1), Real.cos (t₀ - (m : ℝ) * δ) :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hm' : (m : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have h0 : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg m) hδpos.le
        have hmM : (m : ℝ) * δ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hm' hδpos.le
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    have hneg : ∑ m ∈ Finset.Ico (M + 1) (6 * k), |Real.cos (t₀ - (m : ℝ) * δ)| =
        -∑ m ∈ Finset.Ico (M + 1) (6 * k), Real.cos (t₀ - (m : ℝ) * δ) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
      have hlo' : ((M : ℝ) + 1) * δ ≤ (m : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hδpos.le
      have hhi' : (m : ℝ) * δ ≤ 6 * (k : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hhi.le) hδpos.le
      have hnn := Real.cos_nonneg_of_mem_Icc (x := t₀ - (m : ℝ) * δ + Real.pi)
        ⟨by linarith, by linarith⟩
      have hpi := Real.cos_add_pi (t₀ - (m : ℝ) * δ); exact abs_of_nonpos (by linarith)
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : M + 1 ≤ 6 * k), hpos, hneg,
      ← sub_eq_add_neg]; dsimp [W]; simp_rw [← hz_pow]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Complex.sub_re, Complex.re_sum, Complex.re_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_ <;>
      rw [← Complex.exp_add, show Complex.I * (t₀ : ℂ) + -Complex.I * (((m : ℝ) : ℂ) * δ) =
          ((t₀ - (m : ℝ) * δ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
  have h1mzW : (1 - z) * W = -2 * z ^ (M + 1) := by
    have hW2 : W = 2 * ∑ m ∈ Finset.range (M + 1), z ^ m - ∑ m ∈ Finset.range (6 * k), z ^ m := by
      dsimp [W]; linear_combination -(Finset.sum_range_add_sum_Ico (fun m ↦ z ^ m)
        (by omega : M + 1 ≤ 6 * k))
    have hz6 : z ^ (6 * k) = -1 := by
      dsimp [z]; rw [← Complex.exp_nat_mul, show ((6 * k : ℕ) : ℂ) * (-Complex.I * δ) =
          -(Complex.I * (6 * (k : ℂ) * δ)) by push_cast; ring,
        Complex.exp_neg, exp_six_mul_sixMultDelta hk]; norm_num
    have hgeom (L : ℕ) : (1 - z) * ∑ m ∈ Finset.range L, z ^ m = 1 - z ^ L := by
      linear_combination -mul_geom_sum z L
    rw [hW2, mul_sub, mul_left_comm (1 - z) 2 _, hgeom (M + 1), hgeom (6 * k), hz6]; ring
  have h1mz : 1 - z =
      Complex.exp (-Complex.I * (δ / 2)) * (2 * Complex.I * (Real.sin (δ / 2) : ℂ)) := by
    dsimp [z]; rw [ofReal_sin_eq, mul_div_cancel₀ _ (by norm_num : (2 * Complex.I : ℂ) ≠ 0),
      mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -Complex.I * ((δ : ℂ) / 2) + Complex.I * ((δ / 2 : ℝ) : ℂ) = 0 by push_cast; ring,
      show -Complex.I * ((δ : ℂ) / 2) + -Complex.I * ((δ / 2 : ℝ) : ℂ) = -Complex.I * δ by
        push_cast; ring, Complex.exp_zero]
  set θ : ℝ := t₀ - ((M : ℝ) + 1 / 2) * δ
  have hsin_prod : (Real.sin (δ / 2) : ℂ) * (Complex.exp (Complex.I * t₀) * W) =
      Complex.I * Complex.exp ((θ : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ (by norm_num : (2 * Complex.I : ℂ) ≠ 0)
    have hlhs : 2 * Complex.I * ((Real.sin (δ / 2) : ℂ) * (Complex.exp (Complex.I * t₀) * W)) =
        Complex.exp (Complex.I * (t₀ + δ / 2)) * ((1 - z) * W) := by
      rw [h1mz, show Complex.exp (Complex.I * (t₀ + δ / 2)) *
          (Complex.exp (-Complex.I * (δ / 2)) * (2 * Complex.I * (Real.sin (δ / 2) : ℂ)) * W) =
          (Complex.exp (Complex.I * (t₀ + δ / 2)) * Complex.exp (-Complex.I * (δ / 2))) *
            (2 * Complex.I * (Real.sin (δ / 2) : ℂ) * W) by ring, ← Complex.exp_add,
        show Complex.I * (t₀ + (δ : ℂ) / 2) + -Complex.I * (δ / 2) = Complex.I * t₀ by ring]; ring
    rw [hlhs, h1mzW, ← hz_pow (M + 1), mul_left_comm (Complex.exp _) (-2 : ℂ), ← Complex.exp_add,
      show Complex.I * (t₀ + (δ : ℂ) / 2) + -Complex.I * (((M + 1 : ℕ) : ℝ) * δ) =
        (θ : ℂ) * Complex.I by dsimp [θ]; push_cast; ring]
    linear_combination (-2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I_sq
  have hre := congr_arg Complex.re hsin_prod
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hS_eq, hre]
  calc (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)).re
      ≤ ‖Complex.I * Complex.exp ((θ : ℂ) * Complex.I)‖ := Complex.re_le_norm _
    _ = 1 := by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem sixMultYNat_sub_block_eq {k : ℕ} (hk : 1 ≤ k) {b a m : ℕ}
    (ha : b * k ≤ a) (hm : a + m ≤ (b + 1) * k) :
    sixMultYNat k (a + m) - sixMultYNat k a =
      (Real.sin ((m : ℝ) * sixMultDelta k) : ℂ) * Complex.exp (Complex.I *
        ((2 * (a : ℝ) + (m : ℝ) - (if b % 2 = 0 then 1 else 2)) * sixMultDelta k)) := by
  rw [sixMultYNat_sub_within_block hk ha hm, sixMultXNat_sub_eq k a m hk]
  split_ifs
  · rw [one_mul]
  · rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring

theorem sixMultYNat_block_chord {k : ℕ} (hk : 1 ≤ k) (b : ℕ) :
    sixMultYNat k ((b + 1) * k) - sixMultYNat k (b * k) =
      (1 / 2 : ℂ) * Complex.exp (Complex.I *
        ((2 * (b : ℝ) + 1) * Real.pi / 6 - (if b % 2 = 0 then 1 else 2) * sixMultDelta k)) := by
  have h := sixMultYNat_sub_block_eq hk (b := b) (a := b * k) (m := k) (le_refl _) (by nlinarith)
  rw [show b * k + k = (b + 1) * k by ring] at h
  have hkδ : (k : ℝ) * sixMultDelta k = Real.pi / 6 := by
    linarith [six_mul_cast_mul_sixMultDelta hk]
  rw [h, hkδ, Real.sin_pi_div_six]; congr 1
  · norm_num
  · congr 1; have hkc : (k : ℂ) * sixMultDelta k = Real.pi / 6 := by exact_mod_cast hkδ
    push_cast; linear_combination (2 * (b : ℂ) + 1) * Complex.I * hkc

theorem sixMultYNat_four_k_sub_k {k : ℕ} (hk : 1 ≤ k) :
    sixMultYNat k (4 * k) - sixMultYNat k k =
      (Real.cos (sixMultDelta k / 2) : ℂ) *
        Complex.exp (Complex.I * (5 * Real.pi / 6 - 3 * sixMultDelta k / 2)) := by
  set δ := sixMultDelta k; set eθ := Complex.exp (Complex.I * (5 * Real.pi / 6 - 3 * (δ : ℂ) / 2))
  have hb (b : ℕ) (φ : ℂ) (hφ : Complex.I * ((2 * (b : ℝ) + 1) * Real.pi / 6 -
      (if b % 2 = 0 then (1 : ℂ) else 2) * (δ : ℂ)) =
      Complex.I * (5 * Real.pi / 6 - 3 * (δ : ℂ) / 2) + φ) :
      sixMultYNat k ((b + 1) * k) - sixMultYNat k (b * k) =
        (1 / 2 : ℂ) * eθ * Complex.exp φ := by
    rw [sixMultYNat_block_chord hk b, hφ, Complex.exp_add]; dsimp [eθ]; ring
  have h12 := hb 1 (-Complex.I * (Real.pi / 3) + -Complex.I * (δ / 2)) (by norm_num; ring)
  have h23 := hb 2 (Complex.I * (δ / 2)) (by norm_num; ring)
  have h34 := hb 3 (Complex.I * (Real.pi / 3) + -Complex.I * (δ / 2)) (by norm_num; ring)
  rw [show (1 + 1) * k = 2 * k by ring, one_mul] at h12
  rw [show (2 + 1) * k = 3 * k by ring] at h23
  rw [show (3 + 1) * k = 4 * k by ring] at h34
  have hcos_pi3 : Complex.exp (-Complex.I * (Real.pi / 3)) +
      Complex.exp (Complex.I * (Real.pi / 3)) = 1 := by
    rw [show -Complex.I * (Real.pi / 3 : ℂ) = (-(Real.pi / 3 : ℂ)) * Complex.I by ring,
      show Complex.I * (Real.pi / 3 : ℂ) = (Real.pi / 3 : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      show Complex.cos (Real.pi / 3 : ℂ) = 1 / 2 from by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
          Real.cos_pi_div_three]; norm_num]
    ring
  have hcos_half : (Real.cos (δ / 2) : ℂ) =
      (Complex.exp (Complex.I * (δ / 2)) + Complex.exp (-Complex.I * (δ / 2))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos,
      show ((δ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((δ : ℂ) / 2) by push_cast; ring,
      show -((δ / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((δ : ℂ) / 2) by push_cast; ring]
  rw [show sixMultYNat k (4 * k) - sixMultYNat k k = (sixMultYNat k (2 * k) - sixMultYNat k k) +
      (sixMultYNat k (3 * k) - sixMultYNat k (2 * k)) +
      (sixMultYNat k (4 * k) - sixMultYNat k (3 * k)) by ring, h12, h23, h34, hcos_half,
    Complex.exp_add, Complex.exp_add]
  linear_combination (1 / 2 : ℂ) * eθ * Complex.exp (-Complex.I * (δ / 2)) * hcos_pi3

theorem norm_sixMultY_k_sub_four_k {k : ℕ} (hk : 1 ≤ k) :
    ‖sixMultY k ⟨k, by omega⟩ - sixMultY k ⟨4 * k, by omega⟩‖ = Real.cos (sixMultDelta k / 2) := by
  rw [norm_sub_rev, sixMultY_def, sixMultY_def, sixMultYNat_four_k_sub_k hk, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (cos_sixMultDelta_div_two_pos hk).le,
    show Complex.I * (5 * Real.pi / 6 - 3 * (sixMultDelta k : ℂ) / 2) =
      ((5 * Real.pi / 6 - 3 * sixMultDelta k / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_sixMultY_sub_le {k : ℕ} (hk : 1 ≤ k) (r s : Fin (6 * k)) :
    ‖sixMultY k r - sixMultY k s‖ ≤ Real.cos (sixMultDelta k / 2) := by
  wlog hrs : r ≤ s generalizing r s
  · rw [norm_sub_rev]; exact this s r (le_of_not_ge hrs)
  rw [norm_sub_rev]
  let I : Finset (Fin (6 * k)) := Finset.univ.filter (fun t : Fin (6 * k) ↦ r ≤ t ∧ t < s)
  have hdiff : sixMultY k s - sixMultY k r = ∑ t ∈ I, sixMultEdgeY k t := by
    rw [sixMultY_sub_eq_sum_Ico r s hrs]; symm
    refine Finset.sum_bij (fun t _ ↦ t.val)
      (fun t ht ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, lt_trans (Finset.mem_Ico.mp hj).2 s.isLt⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2⟩, rfl⟩)
      (fun t _ ↦ by rw [sixMultEdgeY_def])
  have hsplit : ∑ t ∈ I, sixMultEdgeY k t + ∑ t ∈ Finset.univ \ I, sixMultEdgeY k t = 0 := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ I), sum_sixMultEdgeY_eq_zero]
  have hhalf : sixMultY k s - sixMultY k r =
      (1 / 2 : ℂ) * (∑ t ∈ I, sixMultEdgeY k t - ∑ t ∈ Finset.univ \ I, sixMultEdgeY k t) := by
    rw [hdiff]; linear_combination (1 / 2 : ℂ) * hsplit
  obtain ⟨ε, hε, hsum_ε⟩ := exists_sign_sixMultEdgeY_eq hk I
  rw [hhalf, hsum_ε]
  set Z : ℂ := ∑ m : Fin (6 * k), (ε m : ℂ) * (sixMultEdgeLen k : ℂ) *
    Complex.exp (Complex.I * ((m.val : ℝ) * sixMultDelta k))
  have hZ_bound : ‖Z‖ ≤ sixMultEdgeLen k *
      ∑ m ∈ Finset.range (6 * k), |Real.cos (Z.arg - (m : ℝ) * sixMultDelta k)| := by
    have harg : (Z * Complex.exp (-Complex.I * Z.arg)).re = ‖Z‖ := by
      have heq : Z * Complex.exp (-Complex.I * Z.arg) = (‖Z‖ : ℂ) := by
        rw [← Complex.norm_mul_exp_arg_mul_I Z, mul_assoc, ← Complex.exp_add]
        simp [mul_comm Complex.I]
      rw [heq, Complex.ofReal_re]
    rw [← harg, ← Fin.sum_univ_eq_sum_range
        (fun m : ℕ ↦ |Real.cos (Z.arg - (m : ℝ) * sixMultDelta k)|), Finset.mul_sum]
    conv_lhs => arg 1; arg 1; dsimp [Z]
    rw [Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [mul_assoc ((ε m : ℂ) * (sixMultEdgeLen k : ℂ)), ← Complex.exp_add,
      show Complex.I * ((m.val : ℂ) * (sixMultDelta k : ℂ)) + -Complex.I * (Z.arg : ℂ) =
        ((-(Z.arg - (m.val : ℝ) * sixMultDelta k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show ((ε m : ℂ) * (sixMultEdgeLen k : ℂ)) =
        ((ε m * sixMultEdgeLen k : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hlen := (sixMultEdgeLen_pos hk).le
    rcases hε m with hm | hm <;> rw [hm]
    · rw [one_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hlen
    · rw [neg_one_mul, neg_mul, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hlen
  have hsin_eq : sixMultEdgeLen k =
      2 * Real.sin (sixMultDelta k / 2) * Real.cos (sixMultDelta k / 2) := by
    rw [sixMultEdgeLen_def, ← Real.sin_two_mul]; congr 1; ring
  rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * ‖Z‖
      ≤ (1 / 2 : ℝ) * (sixMultEdgeLen k *
          ∑ m ∈ Finset.range (6 * k), |Real.cos (Z.arg - (m : ℝ) * sixMultDelta k)|) :=
        mul_le_mul_of_nonneg_left hZ_bound (by norm_num)
    _ = Real.cos (sixMultDelta k / 2) * (Real.sin (sixMultDelta k / 2) *
          ∑ m ∈ Finset.range (6 * k), |Real.cos (Z.arg - (m : ℝ) * sixMultDelta k)|) := by
        rw [hsin_eq]; ring
    _ ≤ Real.cos (sixMultDelta k / 2) := (mul_le_mul_of_nonneg_left
        (sum_abs_cos_mul_delta_le hk Z.arg) (cos_sixMultDelta_div_two_pos hk).le).trans_eq
        (mul_one _)

/-- Lemma: $\mathrm{diam}(Y) = \cos(\pi / (2n))$ for $n = 6k$. -/
theorem diam_sixMultY_eq {k : ℕ} (hk : 1 ≤ k) :
    Metric.diam (Set.range (sixMultY k)) = Real.cos (sixMultDelta k / 2) := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (cos_sixMultDelta_div_two_pos hk).le fun _ ⟨r, hr⟩ _ ⟨s, hs⟩ ↦
      by subst hr hs; rw [dist_eq_norm]; exact norm_sixMultY_sub_le hk r s) ?_
  rw [← norm_sixMultY_k_sub_four_k hk, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
    (Set.mem_range_self (⟨k, by omega⟩ : Fin (6 * k)))
    (Set.mem_range_self (⟨4 * k, by omega⟩ : Fin (6 * k)))

/-- The rescaled polygon $P = \frac{2}{\cos(\pi/(2n))} Y$ is diameter-$2$ feasible. -/
theorem isDiamTwoFeasible_sixMultPoly {k : ℕ} (hk : 1 ≤ k) :
    IsDiamTwoFeasible (sixMultPoly k) := by
  rw [isDiamTwoFeasible_iff]; intro r s
  have hcos := cos_sixMultDelta_div_two_pos hk
  rw [sixMultPoly_def, sixMultPoly_def, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (by norm_num) hcos.le)]
  calc 2 / Real.cos (sixMultDelta k / 2) * ‖sixMultY k r - sixMultY k s‖
      ≤ 2 / Real.cos (sixMultDelta k / 2) * Real.cos (sixMultDelta k / 2) :=
        mul_le_mul_of_nonneg_left (norm_sixMultY_sub_le hk r s) (div_nonneg (by norm_num) hcos.le)
    _ = 2 := div_mul_cancel₀ 2 hcos.ne'

/-- Exact diameter of the rescaled $6k$-gon: $\mathrm{diam}(P) = 2$. -/
theorem diam_sixMultPoly_eq {k : ℕ} (hk : 1 ≤ k) :
    Metric.diam (Set.range (sixMultPoly k)) = 2 := by
  have hcos := cos_sixMultDelta_div_two_pos hk
  refine le_antisymm
    ((isDiamTwoFeasible_iff_diam_range_le _).mp (isDiamTwoFeasible_sixMultPoly hk)) ?_
  have hdist : dist (sixMultPoly k ⟨k, by omega⟩) (sixMultPoly k ⟨4 * k, by omega⟩) = 2 := by
    rw [dist_eq_norm, sixMultPoly_def, sixMultPoly_def, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by norm_num) hcos.le), norm_sixMultY_k_sub_four_k hk,
      div_mul_cancel₀ 2 hcos.ne']
  rw [← hdist]
  exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
    (Set.mem_range_self (⟨k, by omega⟩ : Fin (6 * k)))
    (Set.mem_range_self (⟨4 * k, by omega⟩ : Fin (6 * k)))

theorem discProd_sixMultPoly {k : ℕ} (hk : 1 ≤ k) :
    discProd (sixMultPoly k) =
      (2 / Real.cos (sixMultDelta k / 2)) ^ (6 * k * (6 * k - 1)) * discProd (sixMultY k) := by
  have hcos := cos_sixMultDelta_div_two_pos hk
  have hfn : (sixMultPoly k : Fin (6 * k) → ℂ) =
      fun r ↦ ((2 / Real.cos (sixMultDelta k / 2) : ℝ) : ℂ) * sixMultY k r := by
    ext r; rw [sixMultPoly_def]
  rw [hfn, discProd_real_smul, abs_of_pos (div_pos (by norm_num) hcos)]

theorem normalizedDiscProd_sixMultPoly_eq {k : ℕ} (hk : 1 ≤ k) :
    normalizedDiscProd (sixMultPoly k) =
      (Real.cos (Real.pi / (2 * (6 * k : ℝ))))⁻¹ ^ (6 * k * (6 * k - 1)) *
        (discProd (sixMultY k) / discProd (sixMultX k)) := by
  have hcos := cos_sixMultDelta_div_two_pos hk
  have hδ : sixMultDelta k / 2 = Real.pi / (2 * (6 * k : ℝ)) := by rw [sixMultDelta_def]; ring
  rw [normalizedDiscProd_def, discProd_sixMultPoly hk, discProd_sixMultX k, hδ]
  have hpow0 : (1 / 2 : ℝ) ^ (6 * k * (6 * k - 1)) ≠ 0 := by positivity
  have hpowN : ((6 * k : ℕ) : ℝ) ^ (6 * k) ≠ 0 := by positivity
  have hcos0 : Real.cos (Real.pi / (2 * (6 * k : ℝ))) ^ (6 * k * (6 * k - 1)) ≠ 0 := by
    rw [← hδ]; positivity
  rw [div_pow, one_div, inv_pow, inv_pow]; field_simp [hpow0, hpowN, hcos0]

end Papers.arxiv_2603_07088
