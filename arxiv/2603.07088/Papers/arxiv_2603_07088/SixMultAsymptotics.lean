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

public import Papers.arxiv_2603_07088.Defs
public import Papers.arxiv_2603_07088.SixMultPolygon
public import Papers.arxiv_2603_07088.SixMultDiameter
public import Papers.arxiv_2603_07088.SixMultIntegrals
public import Papers.arxiv_2603_07088.SixMultRiemann
public import Papers.arxiv_2603_07088.SixMultRegimeLimits
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Asymptotics of the $6k$-Gon and Subsampled Lower Bound (`thr:6mult`)

This module combines the block factorization (`discProd_sixMult_Y_div_X`) and Regime 1--3 limits
(`SixMultRegimeLimits`) to prove Theorem `\label{thr:6mult}` of `arXiv:2603.07088` under standard
Lean axioms:

1. Along $n = 6k$, `sixMultPoly k` (`sixMultPolyDiv6 n` for $6 \mid n$) satisfies
   $\overline{\Delta}(P) \to C_*$.
2. Taking every third vertex of the $6k$-gon gives an even-$n$ (`n = 2 * k`) diameter-$2$
   configuration `sixMultPolySub k` whose block factorization reduces to step-$3$ modular subgrids
   and satisfies $\overline{\Delta}(\widehat{P}) \to C_*^{1/9}$.
3. Combining the subsampled even-$n$ configurations with `regularOddDiamTwo` for odd $n$ yields
   $\liminf_{n \to \infty} \overline{\Delta}_{\max}(n) \ge C_*^{1/9} > 1$.

## Main declarations

- `Papers.arxiv_2603_07088.tendsto_normalizedDiscProd_sixMultPoly`: convergence along $n = 6k$
- `Papers.arxiv_2603_07088.sixMultPolyDiv6`, `exists_sixMult_tendsto`: first part of
  `thr:6mult` for all $6 \mid n$
- `Papers.arxiv_2603_07088.sixMultXSub`, `sixMultYSub`, `sixMultPolySub`: subsampled $2k$-gon
- `Papers.arxiv_2603_07088.tendsto_normalizedDiscProd_sixMultPolySub`:
  $\overline{\Delta}(\widehat{P}) \to C_*^{1/9}$
- `Papers.arxiv_2603_07088.liminf_normalizedDeltaMax_ge`, `thr_6mult`: full Theorem `thr:6mult`

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 1 / Section 4: $6k$-gon limit $C_*$ and subsampled lower bound
    $C_*^{1/9} > 1$

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Asymptotic Limit Along `n = 6 * k` (`thr:6mult`) -/

/-- Convergence of `sixMultRegime3Prod k ^ 3` to $C_3^{3/2}$. -/
theorem sixMultRegime3Prod_cube_tendsto :
    Tendsto (fun k : ℕ ↦ sixMultRegime3Prod k ^ 3) atTop
      (𝓝 (sixMultC3 ^ ((3 : ℝ) / 2))) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((3 : ℝ) / 2)) sixMultC3 :=
    Real.continuousAt_rpow_const _ _ (Or.inl sixMultC3_pos.ne')
  have hpow := hcont.tendsto.comp tendsto_sixMultRegime3Prod_sq
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hpos := (sixMultRegime3Prod_pos hk).le
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_natCast (sixMultRegime3Prod k) 2, ← Real.rpow_mul hpos,
    show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- Convergence of $\Delta(Y)/\Delta(X)$ to $C_1^3 C_2^3 C_3^{3/2}$. -/
theorem discProd_sixMult_Y_div_X_tendsto :
    Tendsto (fun k : ℕ ↦ discProd (sixMultY k) / discProd (sixMultX k)) atTop
      (𝓝 (sixMultC1 ^ 3 * sixMultC2 ^ 3 * sixMultC3 ^ ((3 : ℝ) / 2))) := by
  have h1 := tendsto_sixMultRegime1Prod.pow 3
  have h2 := (tendsto_sixMultRegime2Prod.div tendsto_sixMultRegime2BdyProd
    (by norm_num)).pow 3
  have hlim := (h1.mul h2).mul sixMultRegime3Prod_cube_tendsto
  simp only [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [discProd_sixMult_Y_div_X hk, mul_pow, mul_pow]
  rfl

/-- Convergence of $\overline{\Delta}(P_k)$ to $C_*$ as $k \to \infty$. -/
theorem tendsto_normalizedDiscProd_sixMultPoly :
    Tendsto (fun k : ℕ ↦ normalizedDiscProd (sixMultPoly k)) atTop (𝓝 sixMultLimit) := by
  have h6k : Tendsto (fun k : ℕ ↦ 6 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have hcos := tendsto_inv_cos_pi_div_two_mul_pow.comp h6k
  have hprod := hcos.mul discProd_sixMult_Y_div_X_tendsto
  rw [show Real.exp (Real.pi ^ 2 / 8) *
      (sixMultC1 ^ 3 * sixMultC2 ^ 3 * sixMultC3 ^ ((3 : ℝ) / 2)) =
      Real.exp (Real.pi ^ 2 / 8) * sixMultC1 ^ 3 * sixMultC2 ^ 3 * sixMultC3 ^ ((3 : ℝ) / 2)
      by ring, sixMultLimit_eq_prod] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [normalizedDiscProd_sixMultPoly_eq hk, Function.comp_apply, inv_pow, Nat.cast_mul,
    Nat.cast_ofNat]

/-- Positivity of `discProd (sixMultPoly k)` for `1 ≤ k`. -/
theorem discProd_sixMultPoly_pos {k : ℕ} (hk : 1 ≤ k) : 0 < discProd (sixMultPoly k) := by
  have hcos := cos_sixMultDelta_div_two_pos hk
  have hratio : 0 < discProd (sixMultY k) / discProd (sixMultX k) := by
    rw [discProd_sixMult_Y_div_X hk]
    exact pow_pos (mul_pos (mul_pos (sixMultRegime1Prod_pos hk)
      (div_pos (sixMultRegime2Prod_pos hk) (sixMultRegime2BdyProd_pos hk)))
      (sixMultRegime3Prod_pos hk)) 3
  have hy : 0 < discProd (sixMultY k) :=
    (div_pos_iff_of_pos_right (discProd_sixMultX_pos k)).mp hratio
  rw [discProd_sixMultPoly hk]
  exact mul_pos (pow_pos (div_pos (by norm_num) hcos) _) hy

/-- Injectivity of the $6k$-gon vertices `sixMultPoly k` for `1 ≤ k`. -/
theorem sixMultPoly_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (sixMultPoly k) :=
  (discProd_pos_iff_injective (sixMultPoly k)).mp (discProd_sixMultPoly_pos hk)

/-- The $6k$-gon configuration packaged over all $n \in \mathbb{N}$ divisible by $6$. -/
noncomputable def sixMultPolyDiv6 (n : ℕ) (i : Fin n) : ℂ :=
  if h : n = 6 * (n / 6) then sixMultPoly (n / 6) (i.cast h) else 0

theorem sixMultPolyDiv6_def (n : ℕ) (i : Fin n) :
    sixMultPolyDiv6 n i =
      if h : n = 6 * (n / 6) then sixMultPoly (n / 6) (i.cast h) else 0 := by rfl

private lemma sixMultPolyDiv6_eq_of_dvd {n : ℕ} (hn : 6 ∣ n) (i : Fin n) :
    sixMultPolyDiv6 n i = sixMultPoly (n / 6) (i.cast (Nat.mul_div_cancel' hn).symm) := by
  rw [sixMultPolyDiv6_def]
  split_ifs with h
  · rfl
  · exact absurd (Nat.mul_div_cancel' hn).symm h

theorem isDiamTwoFeasible_sixMultPolyDiv6 {n : ℕ} (hn : 6 ∣ n) :
    IsDiamTwoFeasible (sixMultPolyDiv6 n) := by
  rw [isDiamTwoFeasible_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · intro i; exact Fin.elim0 i
  · have hk : 1 ≤ n / 6 := Nat.div_pos (Nat.le_of_dvd hn0 hn) (by norm_num)
    intro i j
    rw [sixMultPolyDiv6_eq_of_dvd hn i, sixMultPolyDiv6_eq_of_dvd hn j]
    exact (isDiamTwoFeasible_iff _).mp (isDiamTwoFeasible_sixMultPoly hk) _ _

theorem sixMultPolyDiv6_injective {n : ℕ} (hn : 6 ∣ n) (hn0 : 0 < n) :
    Function.Injective (sixMultPolyDiv6 n) := by
  have hk : 1 ≤ n / 6 := Nat.div_pos (Nat.le_of_dvd hn0 hn) (by norm_num)
  intro i j hij
  rw [sixMultPolyDiv6_eq_of_dvd hn i, sixMultPolyDiv6_eq_of_dvd hn j] at hij
  exact Fin.ext (by simpa using congr_arg Fin.val (sixMultPoly_injective hk hij))

theorem diam_sixMultPolyDiv6_eq {n : ℕ} (hn : 6 ∣ n) (hn0 : 0 < n) :
    Metric.diam (Set.range (sixMultPolyDiv6 n)) = 2 := by
  have h6 : n = 6 * (n / 6) := (Nat.mul_div_cancel' hn).symm
  have hk : 1 ≤ n / 6 := Nat.div_pos (Nat.le_of_dvd hn0 hn) (by norm_num)
  have hrange : Set.range (sixMultPolyDiv6 n) = Set.range (sixMultPoly (n / 6)) := by
    ext z; constructor
    · rintro ⟨i, rfl⟩
      rw [sixMultPolyDiv6_eq_of_dvd hn i]
      exact ⟨i.cast h6, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨j.cast h6.symm, ?_⟩
      rw [sixMultPolyDiv6_eq_of_dvd hn]
      rfl
  rw [hrange]; exact diam_sixMultPoly_eq hk

theorem normalizedDiscProd_sixMultPolyDiv6_eq {n : ℕ} (hn : 6 ∣ n) :
    normalizedDiscProd (sixMultPolyDiv6 n) = normalizedDiscProd (sixMultPoly (n / 6)) := by
  have h6 : n = 6 * (n / 6) := (Nat.mul_div_cancel' hn).symm
  rw [normalizedDiscProd_def, normalizedDiscProd_def, discProd_def, discProd_def]
  have hdisc : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
        ‖sixMultPolyDiv6 n i - sixMultPolyDiv6 n j‖) =
      ∏ i : Fin (6 * (n / 6)), ∏ j ∈ Finset.univ.erase i,
        ‖sixMultPoly (n / 6) i - sixMultPoly (n / 6) j‖ := by
    refine Fintype.prod_equiv (finCongr h6) _ _ fun i ↦ ?_
    refine Finset.prod_bij (fun j _ ↦ j.cast h6) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa using congr_arg Fin.val h)),
          Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro j' hj'
      refine ⟨j'.cast h6.symm, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj').1 ?_,
        Finset.mem_univ _⟩, rfl⟩
      exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro j _
      rw [sixMultPolyDiv6_eq_of_dvd hn i, sixMultPolyDiv6_eq_of_dvd hn j]
      rfl
  have hden : (n : ℝ) ^ n = ((6 * (n / 6) : ℕ) : ℝ) ^ (6 * (n / 6)) := by rw [← h6]
  rw [hdisc, hden]

/-- Convergence of `normalizedDiscProd (sixMultPolyDiv6 n)` to $C_*$ along $6 \mid n$. -/
theorem tendsto_normalizedDiscProd_sixMultPolyDiv6 :
    Tendsto (fun n : ℕ ↦ normalizedDiscProd (sixMultPolyDiv6 n))
      (atTop ⊓ Filter.principal {n : ℕ | 6 ∣ n}) (𝓝 sixMultLimit) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp tendsto_normalizedDiscProd_sixMultPoly ε hε
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (6 * K)] with n hn h6
  have hK' : K ≤ n / 6 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  rw [normalizedDiscProd_sixMultPolyDiv6_eq h6]
  exact hK (n / 6) hK'

/-- First assertion of Theorem `\label{thr:6mult}`: for every $n$ divisible by $6$, there is a
diameter-$2$ configuration $P_n$ whose normalized discriminant converges to $C_*$ as $n \to \infty$
along multiples of $6$. -/
theorem exists_sixMult_tendsto :
    ∃ P : (n : ℕ) → Fin n → ℂ,
      (∀ n : ℕ, 6 ∣ n → IsDiamTwoFeasible (P n) ∧
        (0 < n → Function.Injective (P n) ∧ Metric.diam (Set.range (P n)) = 2)) ∧
      Tendsto (fun n : ℕ ↦ normalizedDiscProd (P n))
        (atTop ⊓ Filter.principal {n : ℕ | 6 ∣ n}) (𝓝 sixMultLimit) :=
  ⟨sixMultPolyDiv6, fun _ h6 ↦ ⟨isDiamTwoFeasible_sixMultPolyDiv6 h6,
    fun hn0 ↦ ⟨sixMultPolyDiv6_injective h6 hn0, diam_sixMultPolyDiv6_eq h6 hn0⟩⟩,
    tendsto_normalizedDiscProd_sixMultPolyDiv6⟩

/-! ### 2. Subsampled $2k$-Gon $\widehat{P}$ and Convergence to $C_*^{1/9}$ -/

/-- Subsampled regular unit-diameter configuration $A_{3t}$ for $n = 2k$. -/
noncomputable def sixMultXSub (k : ℕ) (t : Fin (2 * k)) : ℂ :=
  sixMultX k ⟨3 * t.val, by have := t.isLt; omega⟩

theorem sixMultXSub_def (k : ℕ) (t : Fin (2 * k)) :
    sixMultXSub k t = sixMultX k ⟨3 * t.val, by have := t.isLt; omega⟩ := by rfl

/-- Subsampled equilateral polygon $B_{3t}$ for $n = 2k$. -/
noncomputable def sixMultYSub (k : ℕ) (t : Fin (2 * k)) : ℂ :=
  sixMultY k ⟨3 * t.val, by have := t.isLt; omega⟩

theorem sixMultYSub_def (k : ℕ) (t : Fin (2 * k)) :
    sixMultYSub k t = sixMultY k ⟨3 * t.val, by have := t.isLt; omega⟩ := by rfl

/-- Subsampled diameter-$2$ configuration $\widehat{P}_t = P_{3t}$ with $n = 2k$ vertices
(`thr:6mult`). -/
noncomputable def sixMultPolySub (k : ℕ) (t : Fin (2 * k)) : ℂ :=
  sixMultPoly k ⟨3 * t.val, by have := t.isLt; omega⟩

theorem sixMultPolySub_def (k : ℕ) (t : Fin (2 * k)) :
    sixMultPolySub k t = sixMultPoly k ⟨3 * t.val, by have := t.isLt; omega⟩ := by rfl

theorem isDiamTwoFeasible_sixMultPolySub {k : ℕ} (hk : 1 ≤ k) :
    IsDiamTwoFeasible (sixMultPolySub k) := by
  rw [isDiamTwoFeasible_iff]
  intro t₁ t₂
  exact (isDiamTwoFeasible_iff _).mp (isDiamTwoFeasible_sixMultPoly hk)
    ⟨3 * t₁.val, by have := t₁.isLt; omega⟩ ⟨3 * t₂.val, by have := t₂.isLt; omega⟩

theorem sixMultXSub_eq_rootsOfUnity (k : ℕ) (t : Fin (2 * k)) :
    sixMultXSub k t = (1 / 2 : ℂ) *
      Complex.exp (-Complex.I * ((Real.pi / 2 + sixMultDelta k : ℝ) : ℂ)) *
      rootsOfUnity (2 * k) t := by
  have hkpos : 0 < k := by have := t.isLt; omega
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  rw [sixMultXSub_def, sixMultX_eq_rootsOfUnity, rootsOfUnity_def, rootsOfUnity_def]
  congr 1; congr 1; push_cast; field_simp [hk0]; ring

theorem sixMultXSub_injective (k : ℕ) : Function.Injective (sixMultXSub k) := by
  intro r s hrs
  rw [sixMultXSub_eq_rootsOfUnity, sixMultXSub_eq_rootsOfUnity] at hrs
  exact rootsOfUnity_injective (2 * k)
    (mul_left_cancel₀ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) hrs)

theorem discProd_sixMultXSub (k : ℕ) :
    discProd (sixMultXSub k) =
      (1 / 2 : ℝ) ^ (2 * k * (2 * k - 1)) * ((2 * k : ℕ) : ℝ) ^ (2 * k) := by
  have hnorm : ‖Complex.exp (-Complex.I * ((Real.pi / 2 + sixMultDelta k : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((Real.pi / 2 + sixMultDelta k : ℝ) : ℂ) =
        ((-(Real.pi / 2 + sixMultDelta k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hfn : (sixMultXSub k : Fin (2 * k) → ℂ) = fun r ↦ ((1 / 2 : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * ((Real.pi / 2 + sixMultDelta k : ℝ) : ℂ)) *
        rootsOfUnity (2 * k) r) := by
    ext r; rw [sixMultXSub_eq_rootsOfUnity]; push_cast; ring
  rw [hfn, discProd_real_smul, discProd_mul_unit hnorm, discProd_rootsOfUnity,
    abs_of_nonneg (by norm_num)]

theorem discProd_sixMultXSub_pos (k : ℕ) : 0 < discProd (sixMultXSub k) :=
  (discProd_pos_iff_injective (sixMultXSub k)).mpr (sixMultXSub_injective k)

theorem discProd_sixMultPolySub {k : ℕ} (hk : 1 ≤ k) :
    discProd (sixMultPolySub k) =
      (2 / Real.cos (sixMultDelta k / 2)) ^ (2 * k * (2 * k - 1)) * discProd (sixMultYSub k) := by
  have hcos := cos_sixMultDelta_div_two_pos hk
  have hfn : (sixMultPolySub k : Fin (2 * k) → ℂ) =
      fun r ↦ ((2 / Real.cos (sixMultDelta k / 2) : ℝ) : ℂ) * sixMultYSub k r := by
    ext r; rw [sixMultPolySub_def, sixMultPoly_def, sixMultYSub_def]
  rw [hfn, discProd_real_smul, abs_of_pos (div_pos (by norm_num) hcos)]

theorem normalizedDiscProd_sixMultPolySub_eq {k : ℕ} (hk : 1 ≤ k) :
    normalizedDiscProd (sixMultPolySub k) =
      (Real.cos (Real.pi / (2 * (6 * k : ℝ))))⁻¹ ^ (2 * k * (2 * k - 1)) *
        (discProd (sixMultYSub k) / discProd (sixMultXSub k)) := by
  have hcos := cos_sixMultDelta_div_two_pos hk
  have hδ : sixMultDelta k / 2 = Real.pi / (2 * (6 * k : ℝ)) := by rw [sixMultDelta_def]; ring
  rw [normalizedDiscProd_def, discProd_sixMultPolySub hk, discProd_sixMultXSub k, hδ]
  have hpow0 : (1 / 2 : ℝ) ^ (2 * k * (2 * k - 1)) ≠ 0 := by positivity
  have hpowN : ((2 * k : ℕ) : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have hcos0 : Real.cos (Real.pi / (2 * (6 * k : ℝ))) ^ (2 * k * (2 * k - 1)) ≠ 0 := by
    rw [← hδ]; positivity
  rw [div_pow, one_div, inv_pow, inv_pow]; field_simp [hpow0, hpowN, hcos0]

private lemma tendsto_sub_inv_cos_pow :
    Tendsto (fun k : ℕ ↦ (Real.cos (Real.pi / (2 * (6 * k : ℝ))))⁻¹ ^ (2 * k * (2 * k - 1)))
      atTop (𝓝 (Real.exp (Real.pi ^ 2 / 8) ^ ((1 : ℝ) / 9))) := by
  have h6k : Tendsto (fun k : ℕ ↦ 6 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have hlog6k : Tendsto (fun k : ℕ ↦
      Real.log ((Real.cos (Real.pi / (2 * (6 * k : ℝ))))⁻¹ ^ (6 * k * (6 * k - 1))))
      atTop (𝓝 (Real.pi ^ 2 / 8)) := by
    have hc := (Real.continuousAt_log (Real.exp_pos (Real.pi ^ 2 / 8)).ne').tendsto.comp
      (tendsto_inv_cos_pi_div_two_mul_pow.comp h6k)
    rw [Real.log_exp] at hc
    refine hc.congr fun k ↦ ?_
    simp only [Function.comp_apply, inv_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hratio : Tendsto (fun k : ℕ ↦
      ((2 * k * (2 * k - 1) : ℕ) : ℝ) / ((6 * k * (6 * k - 1) : ℕ) : ℝ))
      atTop (𝓝 ((1 : ℝ) / 9)) := by
    have hnum : Tendsto (fun k : ℕ ↦ (2 : ℝ) * (2 - 1 / (k : ℝ))) atTop (𝓝 4) := by
      have := ((tendsto_const_nhds (x := (2 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0))).const_mul (2 : ℝ)
      simpa [show (2 : ℝ) * 2 = 4 by norm_num] using this
    have hden : Tendsto (fun k : ℕ ↦ (6 : ℝ) * (6 - 1 / (k : ℝ))) atTop (𝓝 36) := by
      have := ((tendsto_const_nhds (x := (6 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0))).const_mul (6 : ℝ)
      simpa [show (6 : ℝ) * 6 = 36 by norm_num] using this
    have hq := hnum.div hden (by norm_num)
    rw [show (4 : ℝ) / 36 = 1 / 9 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : 1 ≤ 2 * k := by omega
    have h2 : 1 ≤ 6 * k := by omega
    simp only [Pi.div_apply, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_sub h2,
      Nat.cast_one]
    field_simp [hk0]
  have hexp_lim : Tendsto (fun k : ℕ ↦
      Real.exp (((2 * k * (2 * k - 1) : ℕ) : ℝ) / ((6 * k * (6 * k - 1) : ℕ) : ℝ) *
        Real.log ((Real.cos (Real.pi / (2 * (6 * k : ℝ))))⁻¹ ^ (6 * k * (6 * k - 1)))))
      atTop (𝓝 (Real.exp (Real.pi ^ 2 / 8) ^ ((1 : ℝ) / 9))) := by
    have h := (Real.continuous_exp.tendsto _).comp (hratio.mul hlog6k)
    rwa [show Real.exp ((1 : ℝ) / 9 * (Real.pi ^ 2 / 8)) =
        Real.exp (Real.pi ^ 2 / 8) ^ ((1 : ℝ) / 9) by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]] at h
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (6 * k : ℝ))) := by
    have h := cos_sixMultDelta_div_two_pos hk
    rwa [sixMultDelta_def, show Real.pi / (6 * (k : ℝ)) / 2 =
      Real.pi / (2 * (6 * (k : ℝ))) by ring] at h
  have hinv_pos : 0 < (Real.cos (Real.pi / (2 * (6 * k : ℝ))))⁻¹ := inv_pos.mpr hcos_pos
  have hden_ne : ((6 * k * (6 * k - 1) : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < 6 * k * (6 * k - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [Real.log_pow, ← mul_assoc, div_mul_cancel₀ _ hden_ne, ← Real.log_pow,
    Real.exp_log (pow_pos hinv_pos _)]

/-! ### 3. Block Factorization of `discProd (sixMultYSub k) / discProd (sixMultXSub k)` -/

private def subBlockEquiv (k : ℕ) (hk : 1 ≤ k) : Fin 6 × Fin k ≃ Fin (6 * k) where
  toFun p := ⟨p.1.val * k + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  invFun r := (⟨r.val / k, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨r.val % k, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    ext <;> dsimp only
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt p.2.isLt,
        Nat.zero_add]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv r := by ext; dsimp only; rw [mul_comm]; exact Nat.div_add_mod r.val k

private lemma subBlockEquiv_lt_iff {k : ℕ} (hk : 1 ≤ k) (p q : Fin 6 × Fin k) :
    subBlockEquiv k hk p < subBlockEquiv k hk q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  have hp2 := p.2.isLt; have hq2 := q.2.isLt
  simp only [Fin.lt_def, subBlockEquiv, Equiv.coe_fn_mk, Fin.ext_iff]
  rcases lt_trichotomy p.1.val q.1.val with hlt | heq | hgt
  · exact ⟨fun _ ↦ Or.inl hlt, fun _ ↦ by nlinarith⟩
  · refine ⟨fun h ↦ Or.inr ⟨heq, by rw [heq] at h; omega⟩, ?_⟩
    rintro (h | ⟨_, h2⟩) <;> [omega; (rw [heq]; omega)]
  · exact ⟨fun h ↦ absurd h (by nlinarith), by rintro (h | ⟨h1, _⟩) <;> omega⟩

private lemma sixMultNatRatio_shift2k {k r s : ℕ} (_hk : 1 ≤ k) (hr : r < 6 * k)
    (hs : s < 6 * k) :
    sixMultNatRatio k ((r + 2 * k) % (6 * k)) ((s + 2 * k) % (6 * k)) =
      sixMultNatRatio k r s := by
  have hY := norm_sixMultY_shift2k k ⟨r, hr⟩ ⟨s, hs⟩
  have hX := norm_sixMultX_shift2k k ⟨r, hr⟩ ⟨s, hs⟩
  simp only [sixMultY_def, sixMultX_def] at hY hX
  rw [sixMultNatRatio_def, sixMultNatRatio_def, hY, hX]

private lemma sixMultNatRatio_comm (k r s : ℕ) :
    sixMultNatRatio k r s = sixMultNatRatio k s r := by
  rw [sixMultNatRatio_def, sixMultNatRatio_def, norm_sub_rev (sixMultYNat k r),
    norm_sub_rev (sixMultXNat k r)]

private noncomputable def modBlockProd (k : ℕ) (_hk : 1 ≤ k) (b₁ b₂ : Fin 6) (c₁ c₂ : ℕ) : ℝ :=
  ∏ t₁ ∈ Finset.univ.filter (fun t : Fin k ↦ (b₁.val * k + t.val) % 3 = c₁ % 3),
  ∏ t₂ ∈ Finset.univ.filter (fun t : Fin k ↦ (b₂.val * k + t.val) % 3 = c₂ % 3),
    sixMultNatRatio k (b₁.val * k + t₁.val) (b₂.val * k + t₂.val)

private lemma modBlockProd_symm (k : ℕ) (hk : 1 ≤ k) (b₁ b₂ : Fin 6) (c₁ c₂ : ℕ) :
    modBlockProd k hk b₁ b₂ c₁ c₂ = modBlockProd k hk b₂ b₁ c₂ c₁ := by
  dsimp [modBlockProd]; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦
    sixMultNatRatio_comm k _ _

private lemma block_add_two_val (b : Fin 6) (k : ℕ) (t : Fin k) :
    ((b + 2).val * k + t.val = (b.val * k + t.val + 2 * k) % (6 * k)) ∧
      ((b + 2).val * k + t.val) % 3 = (b.val * k + t.val + 2 * k) % 3 := by
  have hb := b.isLt; have ht := t.isLt
  have hval : (b + 2).val = (b.val + 2) % 6 := rfl
  rcases Nat.lt_or_ge (b.val + 2) 6 with hlt | hge
  · have heq : (b + 2).val * k + t.val = b.val * k + t.val + 2 * k := by
      rw [hval, Nat.mod_eq_of_lt hlt]; ring
    rw [heq, Nat.mod_eq_of_lt (by nlinarith)]
    exact ⟨rfl, rfl⟩
  · rcases (show b.val = 4 ∨ b.val = 5 by omega) with hb4 | hb5
    · rw [hval, hb4, show (4 + 2) % 6 = 0 by norm_num, zero_mul, zero_add]
      refine ⟨?_, by omega⟩
      symm
      rw [show 4 * k + t.val + 2 * k = t.val + 1 * (6 * k) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [hval, hb5, show (5 + 2) % 6 = 1 by norm_num, one_mul]
      refine ⟨?_, by omega⟩
      symm
      rw [show 5 * k + t.val + 2 * k = (k + t.val) + 1 * (6 * k) by ring,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma modBlockProd_shift2 (k : ℕ) (hk : 1 ≤ k) (b₁ b₂ : Fin 6) (c₁ c₂ : ℕ) :
    modBlockProd k hk (b₁ + 2) (b₂ + 2) (c₁ + 2 * k) (c₂ + 2 * k) =
      modBlockProd k hk b₁ b₂ c₁ c₂ := by
  dsimp [modBlockProd]
  have hf1 : Finset.univ.filter (fun t : Fin k ↦ ((b₁ + 2).val * k + t.val) % 3 =
        (c₁ + 2 * k) % 3) =
      Finset.univ.filter (fun t : Fin k ↦ (b₁.val * k + t.val) % 3 = c₁ % 3) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(block_add_two_val b₁ k t).2]; omega
  have hf2 : Finset.univ.filter (fun t : Fin k ↦ ((b₂ + 2).val * k + t.val) % 3 =
        (c₂ + 2 * k) % 3) =
      Finset.univ.filter (fun t : Fin k ↦ (b₂.val * k + t.val) % 3 = c₂ % 3) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(block_add_two_val b₂ k t).2]; omega
  rw [hf1, hf2]
  refine Finset.prod_congr rfl fun t₁ _ ↦ Finset.prod_congr rfl fun t₂ _ ↦ ?_
  rw [(block_add_two_val b₁ k t₁).1, (block_add_two_val b₂ k t₂).1]
  have h1 : b₁.val * k + t₁.val < 6 * k := by have := b₁.isLt; have := t₁.isLt; nlinarith
  have h2 : b₂.val * k + t₂.val < 6 * k := by have := b₂.isLt; have := t₂.isLt; nlinarith
  exact sixMultNatRatio_shift2k hk h1 h2

private lemma modBlockProd_congr_c (k : ℕ) (hk : 1 ≤ k) (b₁ b₂ : Fin 6) {c₁ c₁' c₂ c₂' : ℕ}
    (hc1 : c₁ % 3 = c₁' % 3) (hc2 : c₂ % 3 = c₂' % 3) :
    modBlockProd k hk b₁ b₂ c₁ c₂ = modBlockProd k hk b₁ b₂ c₁' c₂' := by
  dsimp [modBlockProd]; rw [hc1, hc2]

private lemma modBlockProd_fin6_prod (k : ℕ) (hk : 1 ≤ k) :
    discProd (sixMultYSub k) / discProd (sixMultXSub k) =
      ∏ b ∈ Finset.univ.filter (fun b : Fin 6 × Fin 6 ↦ b.1 < b.2),
        modBlockProd k hk b.1 b.2 0 0 := by
  rw [discProd_eq_prod_lt_sq, discProd_eq_prod_lt_sq, ← Finset.prod_div_distrib]
  let S_sub := Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) ↦
    (p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2)) ∧
      (p.1.1.val * k + p.1.2.val) % 3 = 0 ∧ (p.2.1.val * k + p.2.2.val) % 3 = 0)
  let S_off := Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) ↦
    p.1.1 < p.2.1 ∧ (p.1.1.val * k + p.1.2.val) % 3 = 0 ∧
      (p.2.1.val * k + p.2.2.val) % 3 = 0)
  let S_diag := Finset.univ.filter (fun p : (Fin 6 × Fin k) × (Fin 6 × Fin k) ↦
    (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2) ∧
      (p.1.1.val * k + p.1.2.val) % 3 = 0 ∧ (p.2.1.val * k + p.2.2.val) % 3 = 0)
  have hbij :
      (∏ p ∈ Finset.univ.filter (fun p : Fin (2 * k) × Fin (2 * k) ↦ p.1 < p.2),
          ‖sixMultYSub k p.1 - sixMultYSub k p.2‖ ^ 2 /
            ‖sixMultXSub k p.1 - sixMultXSub k p.2‖ ^ 2) =
        ∏ p ∈ S_sub,
          sixMultNatRatio k (subBlockEquiv k hk p.1).val (subBlockEquiv k hk p.2).val := by
    refine Finset.prod_bij (fun p _ ↦
        ((subBlockEquiv k hk).symm ⟨3 * p.1.val, by have := p.1.isLt; omega⟩,
         (subBlockEquiv k hk).symm ⟨3 * p.2.val, by have := p.2.isLt; omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hp1 : 3 * p.1.val < 6 * k := by have := p.1.isLt; omega
      have hp2 : 3 * p.2.val < 6 * k := by have := p.2.isLt; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [← subBlockEquiv_lt_iff hk]; simp [hp_lt]
      · have h1 := congr_arg Fin.val
          ((subBlockEquiv k hk).apply_symm_apply ⟨3 * p.1.val, hp1⟩)
        change ((subBlockEquiv k hk).symm ⟨3 * p.1.val, hp1⟩).1.val * k +
            ((subBlockEquiv k hk).symm ⟨3 * p.1.val, hp1⟩).2.val = 3 * p.1.val at h1
        rw [h1]; omega
      · have h2 := congr_arg Fin.val
          ((subBlockEquiv k hk).apply_symm_apply ⟨3 * p.2.val, hp2⟩)
        change ((subBlockEquiv k hk).symm ⟨3 * p.2.val, hp2⟩).1.val * k +
            ((subBlockEquiv k hk).symm ⟨3 * p.2.val, hp2⟩).2.val = 3 * p.2.val at h2
        rw [h2]; omega
    · intro p₁ _ p₂ _ heq
      have h1 := congr_arg (fun x ↦ (subBlockEquiv k hk x.1).val) heq
      have h2 := congr_arg (fun x ↦ (subBlockEquiv k hk x.2).val) heq
      simp only [Equiv.apply_symm_apply] at h1 h2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro q hq
      obtain ⟨hq_lt, hq1, hq2⟩ := (Finset.mem_filter.mp hq).2
      have hq1_lt : (subBlockEquiv k hk q.1).val < 6 * k := (subBlockEquiv k hk q.1).isLt
      have hq2_lt : (subBlockEquiv k hk q.2).val < 6 * k := (subBlockEquiv k hk q.2).isLt
      have hq1m : (subBlockEquiv k hk q.1).val % 3 = 0 := hq1
      have hq2m : (subBlockEquiv k hk q.2).val % 3 = 0 := hq2
      refine ⟨(⟨(subBlockEquiv k hk q.1).val / 3, by omega⟩,
          ⟨(subBlockEquiv k hk q.2).val / 3, by omega⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt := (subBlockEquiv_lt_iff hk q.1 q.2).mpr hq_lt
        rw [Fin.lt_def] at hlt ⊢; dsimp only; omega
      · refine Prod.ext ((subBlockEquiv k hk).injective ?_) ((subBlockEquiv k hk).injective ?_)
        · rw [Equiv.apply_symm_apply]; ext; dsimp only; omega
        · rw [Equiv.apply_symm_apply]; ext; dsimp only; omega
    · intro p _
      simp only [sixMultYSub_def, sixMultXSub_def, sixMultY_def, sixMultX_def, sixMultNatRatio_def,
        Equiv.apply_symm_apply]
  have hsplit : S_sub = S_off ∪ S_diag := by
    ext p
    simp only [S_sub, S_off, S_diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hdisj : Disjoint S_off S_diag := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact absurd h2.1.1 (ne_of_lt h1.1)
  have hdiag : ∏ p ∈ S_diag,
      sixMultNatRatio k (subBlockEquiv k hk p.1).val (subBlockEquiv k hk p.2).val = 1 := by
    refine Finset.prod_eq_one fun p hp ↦ ?_
    obtain ⟨⟨hb, ht⟩, _, _⟩ := (Finset.mem_filter.mp hp).2
    have hnorm := norm_sixMultYNat_eq_norm_sixMultXNat_of_same_block hk (b := p.1.1.val)
      (r := (subBlockEquiv k hk p.1).val) (s := (subBlockEquiv k hk p.2).val)
      (by simp [subBlockEquiv]) (by simp [subBlockEquiv]; have := p.1.2.isLt; nlinarith)
      (by simp [subBlockEquiv, hb]) (by simp [subBlockEquiv, hb]; have := p.2.2.isLt; nlinarith)
    have hpos := norm_sq_sixMultXNat_pos (subBlockEquiv k hk p.1).isLt
      (subBlockEquiv k hk p.2).isLt (by
        dsimp only [subBlockEquiv, Equiv.coe_fn_mk]; rw [hb]
        exact ne_of_lt (Nat.add_lt_add_left ht _))
    rw [sixMultNatRatio_def, hnorm, div_self hpos.ne']
  rw [hbij, hsplit, Finset.prod_union hdisj, hdiag, mul_one]
  let B := Finset.univ.filter (fun b : Fin 6 × Fin 6 ↦ b.1 < b.2)
  have hfiber : (∏ p ∈ S_off,
        sixMultNatRatio k (subBlockEquiv k hk p.1).val (subBlockEquiv k hk p.2).val) =
      ∏ b ∈ B, ∏ t₁ ∈ Finset.univ.filter (fun t : Fin k ↦ (b.1.val * k + t.val) % 3 = 0),
        ∏ t₂ ∈ Finset.univ.filter (fun t : Fin k ↦ (b.2.val * k + t.val) % 3 = 0),
          sixMultNatRatio k (b.1.val * k + t₁.val) (b.2.val * k + t₂.val) := by
    let T := B.sigma fun b ↦
      (Finset.univ.filter (fun t : Fin k ↦ (b.1.val * k + t.val) % 3 = 0)) ×ˢ
        (Finset.univ.filter (fun t : Fin k ↦ (b.2.val * k + t.val) % 3 = 0))
    have hsig : (∏ b ∈ B,
          ∏ t₁ ∈ Finset.univ.filter (fun t : Fin k ↦ (b.1.val * k + t.val) % 3 = 0),
          ∏ t₂ ∈ Finset.univ.filter (fun t : Fin k ↦ (b.2.val * k + t.val) % 3 = 0),
            sixMultNatRatio k (b.1.val * k + t₁.val) (b.2.val * k + t₂.val)) =
        ∏ q ∈ T, sixMultNatRatio k (q.1.1.val * k + q.2.1.val) (q.1.2.val * k + q.2.2.val) := by
      dsimp [T]; rw [Finset.prod_sigma]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [Finset.prod_product]
    rw [hsig]; symm
    refine Finset.prod_bij (fun q _ ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_ ?_
    · rintro ⟨⟨b₁, b₂⟩, ⟨t₁, t₂⟩⟩ hq
      simp only [T, B, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1, hq.2.1, hq.2.2⟩
    · rintro ⟨⟨b₁, b₂⟩, ⟨t₁, t₂⟩⟩ _ ⟨⟨b₁', b₂'⟩, ⟨t₁', t₂'⟩⟩ _ h
      cases h; rfl
    · intro p hp
      obtain ⟨hb, hm1, hm2⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩, ?_, rfl⟩
      simp only [T, B, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hb, hm1, hm2⟩
    · intro q _; rfl
  exact hfiber.trans (Finset.prod_congr rfl fun b _ ↦ rfl)

private lemma modBlockProd_01_mul_12 (k : ℕ) (hk : 1 ≤ k) (c : ℕ) :
    modBlockProd k hk 0 1 c c * modBlockProd k hk 1 2 (c + k) (c + k) =
      regime1ProdGrid (modGrid k 3 (k + 2 * c)) (modGridLt k 3 (2 * k + c)) k := by
  let S₁ := modGrid k 3 (k + 2 * c)
  let S₂ := modGridLt k 3 (2 * k + c)
  let S₂' := (Finset.Icc 0 (k - 1)).filter (fun j ↦ j % 3 = (2 * k + c) % 3)
  have hre1 : modBlockProd k hk 0 1 c c =
      ∏ i ∈ S₁, ∏ j ∈ S₂', sixMultNatRatio k (k - i) (k + j) := by
    dsimp [modBlockProd]
    refine Finset.prod_bij (fun t₁ _ ↦ k - t₁.val)
      (fun t₁ ht₁ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
        simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc]
        have := t₁.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega))
      (fun i hi ↦ by
        simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi
        refine ⟨⟨k - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; omega⟩, by dsimp only; omega⟩)
      (fun t₁ _ ↦ by
        refine Finset.prod_bij (fun t₂ _ ↦ t₂.val)
          (fun t₂ ht₂ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₂
            simp only [S₂', Finset.mem_filter, Finset.mem_Icc]
            have := t₂.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ by
            simp only [S₂', Finset.mem_filter, Finset.mem_Icc] at hj
            exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; omega⟩, rfl⟩)
          (fun t₂ _ ↦ by
            have := t₁.isLt
            rw [show 0 * k + t₁.val = k - (k - t₁.val) by omega,
              show 1 * k + t₂.val = k + t₂.val by omega]))
  have hre2 : modBlockProd k hk 1 2 (c + k) (c + k) =
      ∏ i ∈ S₁, ∏ j ∈ S₂', sixMultNatRatio k (2 * k - i) (2 * k + j) := by
    dsimp [modBlockProd]
    refine Finset.prod_bij (fun t₁ _ ↦ k - t₁.val)
      (fun t₁ ht₁ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
        simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc]
        have := t₁.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega))
      (fun i hi ↦ by
        simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi
        refine ⟨⟨k - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; omega⟩, by dsimp only; omega⟩)
      (fun t₁ _ ↦ by
        refine Finset.prod_bij (fun t₂ _ ↦ t₂.val)
          (fun t₂ ht₂ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₂
            simp only [S₂', Finset.mem_filter, Finset.mem_Icc]
            have := t₂.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ by
            simp only [S₂', Finset.mem_filter, Finset.mem_Icc] at hj
            exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; omega⟩, rfl⟩)
          (fun t₂ _ ↦ by
            have := t₁.isLt
            rw [show 1 * k + t₁.val = 2 * k - (k - t₁.val) by omega]))
  have hS₂_sub : S₂ ⊆ S₂' := by
    intro j hj
    simp only [S₂, S₂', modGridLt_def, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by omega, hj.1.2⟩, hj.2⟩
  have hS₂_diff : ∀ j ∈ S₂' \ S₂, j = 0 := by
    intro j hj
    simp only [Finset.mem_sdiff, S₂', S₂, modGridLt_def, Finset.mem_filter, Finset.mem_Icc] at hj
    omega
  have hsame0 : ∀ i ∈ S₁, sixMultNatRatio k (k - i) (k + 0) = 1 := by
    intro i hi
    simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := hi.1.1
    have hik : i ≤ k := hi.1.2
    have hnorm := norm_sixMultYNat_eq_norm_sixMultXNat_of_same_block hk (b := 0)
      (r := k - i) (s := k) (by omega) (by omega) (by omega) (by omega)
    have hpos := norm_sq_sixMultXNat_pos (k := k) (r := k - i) (s := k) (by omega) (by omega)
      (by omega)
    rw [add_zero, sixMultNatRatio_def, hnorm, div_self hpos.ne']
  have hsame1 : ∀ i ∈ S₁, sixMultNatRatio k (2 * k - i) (2 * k + 0) = 1 := by
    intro i hi
    simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi
    have hi1 : 1 ≤ i := hi.1.1
    have hik : i ≤ k := hi.1.2
    have hnorm := norm_sixMultYNat_eq_norm_sixMultXNat_of_same_block hk (b := 1)
      (r := 2 * k - i) (s := 2 * k) (by omega) (by omega) (by omega) (by omega)
    have hpos := norm_sq_sixMultXNat_pos (k := k) (r := 2 * k - i) (s := 2 * k)
      (by omega) (by omega) (by omega)
    rw [add_zero, sixMultNatRatio_def, hnorm, div_self hpos.ne']
  have hr1 : (∏ i ∈ S₁, ∏ j ∈ S₂', sixMultNatRatio k (k - i) (k + j)) =
      ∏ i ∈ S₁, ∏ j ∈ S₂, sixMultNatRatio k (k - i) (k + j) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Finset.prod_sdiff hS₂_sub,
      Finset.prod_eq_one (fun j hj ↦ by rw [hS₂_diff j hj, hsame0 i hi]), one_mul]
  have hr2 : (∏ i ∈ S₁, ∏ j ∈ S₂', sixMultNatRatio k (2 * k - i) (2 * k + j)) =
      ∏ i ∈ S₁, ∏ j ∈ S₂, sixMultNatRatio k (2 * k - i) (2 * k + j) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← Finset.prod_sdiff hS₂_sub,
      Finset.prod_eq_one (fun j hj ↦ by rw [hS₂_diff j hj, hsame1 i hi]), one_mul]
  rw [hre1, hre2, hr1, hr2, ← Finset.prod_mul_distrib, regime1ProdGrid_def]
  exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_mul_distrib).symm

private lemma modBlockProd_02_mul_13 (k : ℕ) (hk : 1 ≤ k) (c : ℕ) :
    modBlockProd k hk 0 2 c c * modBlockProd k hk 1 3 (c + k) (c + k) =
      regime2Row0Prod (if (k + c) % 3 = 0 then modGrid k 3 (k + 2 * c) else ∅) k *
        regime2ProdGrid (modGrid k 3 (k + 2 * c)) (modGridLt k 3 (k + c)) k := by
  let S₁ := modGrid k 3 (k + 2 * c)
  let S₂ := modGridLt k 3 (k + c)
  let S₂' := (Finset.Icc 0 (k - 1)).filter (fun j ↦ j % 3 = (k + c) % 3)
  have hre1 : modBlockProd k hk 0 2 c c =
      ∏ i ∈ S₁, ∏ j ∈ S₂', sixMultNatRatio k (k - i) (2 * k + j) := by
    dsimp [modBlockProd]
    refine Finset.prod_bij (fun t₁ _ ↦ k - t₁.val)
      (fun t₁ ht₁ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
        simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc]
        have := t₁.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega))
      (fun i hi ↦ by
        simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi
        refine ⟨⟨k - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; omega⟩, by dsimp only; omega⟩)
      (fun t₁ _ ↦ by
        refine Finset.prod_bij (fun t₂ _ ↦ t₂.val)
          (fun t₂ ht₂ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₂
            simp only [S₂', Finset.mem_filter, Finset.mem_Icc]
            have := t₂.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ by
            simp only [S₂', Finset.mem_filter, Finset.mem_Icc] at hj
            exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; omega⟩, rfl⟩)
          (fun t₂ _ ↦ by
            have := t₁.isLt
            rw [show 0 * k + t₁.val = k - (k - t₁.val) by omega]))
  have hre2 : modBlockProd k hk 1 3 (c + k) (c + k) =
      ∏ i ∈ S₁, ∏ j ∈ S₂', sixMultNatRatio k (2 * k - i) (3 * k + j) := by
    dsimp [modBlockProd]
    refine Finset.prod_bij (fun t₁ _ ↦ k - t₁.val)
      (fun t₁ ht₁ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
        simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc]
        have := t₁.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
      (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega))
      (fun i hi ↦ by
        simp only [S₁, modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi
        refine ⟨⟨k - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; omega⟩, by dsimp only; omega⟩)
      (fun t₁ _ ↦ by
        refine Finset.prod_bij (fun t₂ _ ↦ t₂.val)
          (fun t₂ ht₂ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₂
            simp only [S₂', Finset.mem_filter, Finset.mem_Icc]
            have := t₂.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun j hj ↦ by
            simp only [S₂', Finset.mem_filter, Finset.mem_Icc] at hj
            exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only; omega⟩, rfl⟩)
          (fun t₂ _ ↦ by
            have := t₁.isLt
            rw [show 1 * k + t₁.val = 2 * k - (k - t₁.val) by omega]))
  rw [hre1, hre2]
  by_cases h0 : (k + c) % 3 = 0
  · have hsplit : S₂' = insert 0 S₂ := by
      ext j
      simp only [S₂', S₂, modGridLt_def, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      omega
    have hnot : 0 ∉ S₂ := by
      simp [S₂, modGridLt_def]
    simp only [h0, ↓reduceIte]
    simp_rw [hsplit, Finset.prod_insert hnot, Finset.prod_mul_distrib, add_zero]
    rw [regime2Row0Prod_def, regime2ProdGrid_def]
    have hmul : (∏ i ∈ S₁, sixMultNatRatio k (k - i) (2 * k) *
          sixMultNatRatio k (2 * k - i) (3 * k)) =
        (∏ i ∈ S₁, sixMultNatRatio k (k - i) (2 * k)) *
          ∏ i ∈ S₁, sixMultNatRatio k (2 * k - i) (3 * k) := Finset.prod_mul_distrib
    have hprod : (∏ i ∈ S₁, ∏ j ∈ S₂,
          sixMultNatRatio k (k - i) (2 * k + j) * sixMultNatRatio k (2 * k - i) (3 * k + j)) =
        (∏ i ∈ S₁, ∏ j ∈ S₂, sixMultNatRatio k (k - i) (2 * k + j)) *
          ∏ i ∈ S₁, ∏ j ∈ S₂, sixMultNatRatio k (2 * k - i) (3 * k + j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib
    rw [hmul, hprod]; ring
  · have heq : S₂' = S₂ := by
      ext j
      simp only [S₂', S₂, modGridLt_def, Finset.mem_filter, Finset.mem_Icc]
      omega
    simp only [h0, ↓reduceIte, regime2Row0Prod_def, Finset.prod_empty, one_mul]
    simp_rw [heq]
    rw [← Finset.prod_mul_distrib, regime2ProdGrid_def]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_mul_distrib).symm

private lemma modBlockProd_03 (k : ℕ) (hk : 1 ≤ k) (c : ℕ) :
    modBlockProd k hk 0 3 c c = regime3ProdGrid (modGrid k 3 (k + 2 * c)) k := by
  rw [regime3ProdGrid_def]
  dsimp [modBlockProd]
  refine Finset.prod_bij (fun t₁ _ ↦ k - t₁.val)
    (fun t₁ ht₁ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
      simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc]
      have := t₁.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
    (fun t₁ _ t₂ _ h ↦ Fin.ext (by have := t₁.isLt; have := t₂.isLt; omega))
    (fun i hi ↦ by
      simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hi
      refine ⟨⟨k - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only; omega⟩, by dsimp only; omega⟩)
    (fun t₁ _ ↦ by
      refine Finset.prod_bij (fun t₂ _ ↦ k - t₂.val)
        (fun t₂ ht₂ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₂
          simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc]
          have := t₂.isLt; exact ⟨⟨by omega, by omega⟩, by omega⟩)
        (fun t₂ _ t₂' _ h ↦ Fin.ext (by have := t₂.isLt; have := t₂'.isLt; omega))
        (fun j hj ↦ by
          simp only [modGrid_def, Finset.mem_filter, Finset.mem_Icc] at hj
          refine ⟨⟨k - j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only; omega⟩, by dsimp only; omega⟩)
        (fun t₂ _ ↦ by
          have := t₁.isLt; have := t₂.isLt
          rw [show 0 * k + t₁.val = k - (k - t₁.val) by omega,
            show 3 * k + t₂.val = 4 * k - (k - t₂.val) by omega]))

private lemma discProd_sixMult_YSub_div_XSub {k : ℕ} (hk : 1 ≤ k) :
    discProd (sixMultYSub k) / discProd (sixMultXSub k) =
      (regime1ProdGrid (modGrid k 3 k) (modGridLt k 3 (2 * k)) k *
       regime1ProdGrid (modGrid k 3 0) (modGridLt k 3 0) k *
       regime1ProdGrid (modGrid k 3 (2 * k)) (modGridLt k 3 k) k) *
      ((regime2Row0Prod (if k % 3 = 0 then modGrid k 3 k else ∅) k *
        regime2ProdGrid (modGrid k 3 k) (modGridLt k 3 k) k) *
       (regime2Row0Prod (if (2 * k) % 3 = 0 then modGrid k 3 0 else ∅) k *
        regime2ProdGrid (modGrid k 3 0) (modGridLt k 3 (2 * k)) k) *
       (regime2Row0Prod (modGrid k 3 (2 * k)) k *
        regime2ProdGrid (modGrid k 3 (2 * k)) (modGridLt k 3 0) k)) *
      (regime3ProdGrid (modGrid k 3 k) k *
       regime3ProdGrid (modGrid k 3 0) k *
       regime3ProdGrid (modGrid k 3 (2 * k)) k) := by
  rw [modBlockProd_fin6_prod k hk]
  rw [show Finset.univ.filter (fun b : Fin 6 × Fin 6 ↦ b.1 < b.2) =
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5),
        (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)} by decide]
  simp only [Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Nat.reduceEqDiff, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, and_false, false_and, or_self, not_false_eq_true]
  let P := fun (b₁ b₂ : Fin 6) (c : ℕ) ↦ modBlockProd k hk b₁ b₂ c c
  have hsh (b₁ b₂ : Fin 6) (c : ℕ) :
      P (b₁ + 2) (b₂ + 2) (c + 2 * k) = P b₁ b₂ c := modBlockProd_shift2 k hk b₁ b₂ c c
  have h34 : modBlockProd k hk 3 4 0 0 = P 1 2 k := by
    rw [← hsh 1 2 k, show (1 + 2 : Fin 6) = 3 by decide, show (2 + 2 : Fin 6) = 4 by decide]
    exact modBlockProd_congr_c k hk 3 4 (by omega) (by omega)
  have h23 : modBlockProd k hk 2 3 0 0 = P 0 1 k := by
    rw [← hsh 0 1 k, show (0 + 2 : Fin 6) = 2 by decide, show (1 + 2 : Fin 6) = 3 by decide]
    exact modBlockProd_congr_c k hk 2 3 (by omega) (by omega)
  have h05 : modBlockProd k hk 0 5 0 0 = P 1 2 (2 * k) := by
    rw [modBlockProd_symm k hk 0 5]
    have h := hsh 5 0 0
    rw [show (5 + 2 : Fin 6) = 1 by decide, show (0 + 2 : Fin 6) = 2 by decide, zero_add] at h
    exact h.symm
  have h45 : modBlockProd k hk 4 5 0 0 = P 0 1 (2 * k) := by
    have h45' : modBlockProd k hk 4 5 0 0 = P 2 3 (4 * k) := by
      rw [← hsh 2 3 (4 * k), show (2 + 2 : Fin 6) = 4 by decide, show (3 + 2 : Fin 6) = 5 by decide]
      exact modBlockProd_congr_c k hk 4 5 (by omega) (by omega)
    rw [h45', ← hsh 0 1 (2 * k), show (0 + 2 : Fin 6) = 2 by decide,
      show (1 + 2 : Fin 6) = 3 by decide]
    exact modBlockProd_congr_c k hk 2 3 (by omega) (by omega)
  have h35 : modBlockProd k hk 3 5 0 0 = P 1 3 k := by
    rw [← hsh 1 3 k, show (1 + 2 : Fin 6) = 3 by decide, show (3 + 2 : Fin 6) = 5 by decide]
    exact modBlockProd_congr_c k hk 3 5 (by omega) (by omega)
  have h24 : modBlockProd k hk 2 4 0 0 = P 0 2 k := by
    rw [← hsh 0 2 k, show (0 + 2 : Fin 6) = 2 by decide, show (2 + 2 : Fin 6) = 4 by decide]
    exact modBlockProd_congr_c k hk 2 4 (by omega) (by omega)
  have h15 : modBlockProd k hk 1 5 0 0 = P 1 3 (2 * k) := by
    rw [modBlockProd_symm k hk 1 5]
    have h := hsh 5 1 0
    rw [show (5 + 2 : Fin 6) = 1 by decide, show (1 + 2 : Fin 6) = 3 by decide, zero_add] at h
    exact h.symm
  have h04 : modBlockProd k hk 0 4 0 0 = P 0 2 (2 * k) := by
    rw [modBlockProd_symm k hk 0 4]
    have h := hsh 4 0 0
    rw [show (4 + 2 : Fin 6) = 0 by decide, show (0 + 2 : Fin 6) = 2 by decide, zero_add] at h
    exact h.symm
  have h25 : modBlockProd k hk 2 5 0 0 = P 0 3 k := by
    rw [← hsh 0 3 k, show (0 + 2 : Fin 6) = 2 by decide, show (3 + 2 : Fin 6) = 5 by decide]
    exact modBlockProd_congr_c k hk 2 5 (by omega) (by omega)
  have h14 : modBlockProd k hk 1 4 0 0 = P 0 3 (2 * k) := by
    rw [modBlockProd_symm k hk 1 4]
    have h := hsh 4 1 0
    rw [show (4 + 2 : Fin 6) = 0 by decide, show (1 + 2 : Fin 6) = 3 by decide, zero_add] at h
    exact h.symm
  have h01 : modBlockProd k hk 0 1 0 0 = P 0 1 0 := rfl
  have h12 : modBlockProd k hk 1 2 0 0 = P 1 2 (2 * k + k) :=
    modBlockProd_congr_c k hk 1 2 (by omega) (by omega)
  have h02 : modBlockProd k hk 0 2 0 0 = P 0 2 0 := rfl
  have h13 : modBlockProd k hk 1 3 0 0 = P 1 3 (2 * k + k) :=
    modBlockProd_congr_c k hk 1 3 (by omega) (by omega)
  have h03 : modBlockProd k hk 0 3 0 0 = P 0 3 0 := rfl
  have hr1_0 := modBlockProd_01_mul_12 k hk 0
  have hr1_k := modBlockProd_01_mul_12 k hk k
  have hr1_2k := modBlockProd_01_mul_12 k hk (2 * k)
  have hr2_0 := modBlockProd_02_mul_13 k hk 0
  have hr2_k := modBlockProd_02_mul_13 k hk k
  have hr2_2k := modBlockProd_02_mul_13 k hk (2 * k)
  have hr3_0 := modBlockProd_03 k hk 0
  have hr3_k := modBlockProd_03 k hk k
  have hr3_2k := modBlockProd_03 k hk (2 * k)
  have hc_grid1_0 : modGrid k 3 (k + 2 * k) = modGrid k 3 0 := by
    ext i; simp only [modGrid_def, Finset.mem_filter]; refine and_congr_right fun _ ↦ by omega
  have hc_grid1_2k : modGrid k 3 (k + 2 * (2 * k)) = modGrid k 3 (2 * k) := by
    ext i; simp only [modGrid_def, Finset.mem_filter]; refine and_congr_right fun _ ↦ by omega
  have hc_lt_0 : modGridLt k 3 (2 * k + k) = modGridLt k 3 0 := by
    ext j; simp only [modGridLt_def, Finset.mem_filter]; refine and_congr_right fun _ ↦ by omega
  have hc_lt_k : modGridLt k 3 (2 * k + 2 * k) = modGridLt k 3 k := by
    ext j; simp only [modGridLt_def, Finset.mem_filter]; refine and_congr_right fun _ ↦ by omega
  have hc_lt2_k : modGridLt k 3 (k + k) = modGridLt k 3 (2 * k) := by
    ext j; simp only [modGridLt_def, Finset.mem_filter]; refine and_congr_right fun _ ↦ by omega
  have hc_lt2_0 : modGridLt k 3 (k + 2 * k) = modGridLt k 3 0 := by
    ext j; simp only [modGridLt_def, Finset.mem_filter]; refine and_congr_right fun _ ↦ by omega
  have hrow0_k : (if (k + k) % 3 = 0 then modGrid k 3 (k + 2 * k) else ∅) =
      if (2 * k) % 3 = 0 then modGrid k 3 0 else ∅ := by
    rw [show k + k = 2 * k by ring, hc_grid1_0]
  have hrow0_2k : (if (k + 2 * k) % 3 = 0 then modGrid k 3 (k + 2 * (2 * k)) else ∅) =
      modGrid k 3 (2 * k) := by
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (show (k + 2 * k) % 3 = 0 by omega) h), hc_grid1_2k]
  simp only [mul_zero, add_zero] at hr1_0 hr2_0 hr3_0
  rw [hrow0_k] at hr2_k
  rw [hrow0_2k] at hr2_2k
  rw [hc_grid1_0, hc_lt_0] at hr1_k
  rw [hc_grid1_2k, hc_lt_k] at hr1_2k
  rw [hc_grid1_0, hc_lt2_k] at hr2_k
  rw [hc_grid1_2k, hc_lt2_0] at hr2_2k
  rw [hc_grid1_0] at hr3_k
  rw [hc_grid1_2k] at hr3_2k
  dsimp [P] at h01 h12 h02 h13 h03 h34 h23 h05 h45 h35 h24 h15 h04 h25 h14
  rw [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  calc _ = (modBlockProd k hk 0 1 0 0 * modBlockProd k hk 1 2 (0 + k) (0 + k)) *
          (modBlockProd k hk 0 1 k k * modBlockProd k hk 1 2 (k + k) (k + k)) *
          (modBlockProd k hk 0 1 (2 * k) (2 * k) *
            modBlockProd k hk 1 2 (2 * k + k) (2 * k + k)) *
          ((modBlockProd k hk 0 2 0 0 * modBlockProd k hk 1 3 (0 + k) (0 + k)) *
            (modBlockProd k hk 0 2 k k * modBlockProd k hk 1 3 (k + k) (k + k)) *
            (modBlockProd k hk 0 2 (2 * k) (2 * k) *
              modBlockProd k hk 1 3 (2 * k + k) (2 * k + k))) *
          (modBlockProd k hk 0 3 0 0 * modBlockProd k hk 0 3 k k *
            modBlockProd k hk 0 3 (2 * k) (2 * k)) := by
          simp only [zero_add]
          ring
    _ = _ := by rw [hr1_0, hr1_k, hr1_2k, hr2_0, hr2_k, hr2_2k, hr3_0, hr3_k, hr3_2k]

private lemma tendsto_discProd_sixMult_YSub_div_XSub :
    Tendsto (fun k : ℕ ↦ discProd (sixMultYSub k) / discProd (sixMultXSub k)) atTop
      (𝓝 ((sixMultC1 ^ 3 * sixMultC2 ^ 3 * sixMultC3 ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 9))) := by
  have h1a := tendsto_regime1ProdGrid_modGridLt (s := 3) (by norm_num) (fun k ↦ k) (fun k ↦ 2 * k)
  have h1b := tendsto_regime1ProdGrid_modGridLt (s := 3) (by norm_num) (fun _ ↦ 0) (fun _ ↦ 0)
  have h1c := tendsto_regime1ProdGrid_modGridLt (s := 3) (by norm_num) (fun k ↦ 2 * k) (fun k ↦ k)
  have hr2a_row := tendsto_regime2Row0Prod
    (fun k ↦ if k % 3 = 0 then modGrid k 3 k else ∅) fun k i hi ↦ by
      split_ifs at hi with h
      · rw [modGrid_def] at hi; exact (Finset.mem_filter.mp hi).1
      · exact absurd hi (Finset.notMem_empty i)
  have hr2b_row := tendsto_regime2Row0Prod
    (fun k ↦ if (2 * k) % 3 = 0 then modGrid k 3 0 else ∅) fun k i hi ↦ by
      split_ifs at hi with h
      · rw [modGrid_def] at hi; exact (Finset.mem_filter.mp hi).1
      · exact absurd hi (Finset.notMem_empty i)
  have hr2c_row := tendsto_regime2Row0Prod (fun k ↦ modGrid k 3 (2 * k))
    fun k i hi ↦ by rw [modGrid_def] at hi; exact (Finset.mem_filter.mp hi).1
  have h2a := hr2a_row.mul (tendsto_regime2ProdGrid_modGridLt (s := 3) (by norm_num)
    (fun k ↦ k) (fun k ↦ k))
  have h2b := hr2b_row.mul (tendsto_regime2ProdGrid_modGridLt (s := 3) (by norm_num)
    (fun _ ↦ 0) (fun k ↦ 2 * k))
  have h2c := hr2c_row.mul (tendsto_regime2ProdGrid_modGridLt (s := 3) (by norm_num)
    (fun k ↦ 2 * k) (fun _ ↦ 0))
  have h3a := tendsto_regime3ProdGrid_modGrid (s := 3) (by norm_num) (fun k ↦ k)
  have h3b := tendsto_regime3ProdGrid_modGrid (s := 3) (by norm_num) (fun _ ↦ 0)
  have h3c := tendsto_regime3ProdGrid_modGrid (s := 3) (by norm_num) (fun k ↦ 2 * k)
  have hr1 := (h1a.mul h1b).mul h1c
  have hr2 := (h2a.mul h2b).mul h2c
  have hr3 := (h3a.mul h3b).mul h3c
  have htot := (hr1.mul hr2).mul hr3
  simp only [Nat.cast_ofNat] at htot
  have hc3_half : Real.exp (-Real.log (4 / 3) / 4) = sixMultC3 ^ ((1 : ℝ) / 2) := by
    rw [sixMultC3_def]
    have h43 : -Real.log (4 / 3) / 4 = 1 / 2 * Real.log (Real.sqrt 3 / 2) := by
      rw [Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by positivity) (by norm_num),
        Real.log_sqrt (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [h43, Real.rpow_def_of_pos (by positivity), mul_comm]
  have hlim_eq :
      ((sixMultC1 ^ ((1 : ℝ) / 3 ^ 2) * sixMultC1 ^ ((1 : ℝ) / 3 ^ 2) *
          sixMultC1 ^ ((1 : ℝ) / 3 ^ 2)) *
        ((1 * sixMultC2 ^ ((1 : ℝ) / 3 ^ 2)) * (1 * sixMultC2 ^ ((1 : ℝ) / 3 ^ 2)) *
          (1 * sixMultC2 ^ ((1 : ℝ) / 3 ^ 2))) *
        (Real.exp (-Real.log (4 / 3) / 4) ^ ((1 : ℝ) / 3 ^ 2) *
          Real.exp (-Real.log (4 / 3) / 4) ^ ((1 : ℝ) / 3 ^ 2) *
          Real.exp (-Real.log (4 / 3) / 4) ^ ((1 : ℝ) / 3 ^ 2))) =
      (sixMultC1 ^ 3 * sixMultC2 ^ 3 * sixMultC3 ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 9) := by
    have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
    rw [hc3_half, h9]
    have h1 : sixMultC1 ^ ((1 : ℝ) / 9) * sixMultC1 ^ ((1 : ℝ) / 9) * sixMultC1 ^ ((1 : ℝ) / 9) =
        (sixMultC1 ^ 3) ^ ((1 : ℝ) / 9) := by
      rw [← Real.rpow_add sixMultC1_pos, ← Real.rpow_add sixMultC1_pos,
        ← Real.rpow_natCast sixMultC1 3, ← Real.rpow_mul sixMultC1_pos.le]
      congr 1; norm_num
    have h2 : sixMultC2 ^ ((1 : ℝ) / 9) * sixMultC2 ^ ((1 : ℝ) / 9) * sixMultC2 ^ ((1 : ℝ) / 9) =
        (sixMultC2 ^ 3) ^ ((1 : ℝ) / 9) := by
      rw [← Real.rpow_add sixMultC2_pos, ← Real.rpow_add sixMultC2_pos,
        ← Real.rpow_natCast sixMultC2 3, ← Real.rpow_mul sixMultC2_pos.le]
      congr 1; norm_num
    have h3 : (sixMultC3 ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 9) *
          (sixMultC3 ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 9) *
          (sixMultC3 ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 9) =
        (sixMultC3 ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 9) := by
      rw [← Real.rpow_mul sixMultC3_pos.le, ← Real.rpow_add sixMultC3_pos,
        ← Real.rpow_add sixMultC3_pos, ← Real.rpow_mul sixMultC3_pos.le]
      congr 1; norm_num
    simp only [one_mul] at h1 h2 h3 ⊢
    rw [h1, h2, h3, ← Real.mul_rpow (pow_pos sixMultC1_pos 3).le (pow_pos sixMultC2_pos 3).le,
      ← Real.mul_rpow (mul_pos (pow_pos sixMultC1_pos 3) (pow_pos sixMultC2_pos 3)).le
        (Real.rpow_pos_of_pos sixMultC3_pos _).le]
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (discProd_sixMult_YSub_div_XSub hk).symm

/-- Convergence of the subsampled $2k$-gon discriminant $\overline{\Delta}(\widehat{P}_k)$ to
$C_*^{1/9}$ (`thr:6mult`). -/
theorem tendsto_normalizedDiscProd_sixMultPolySub :
    Tendsto (fun k : ℕ ↦ normalizedDiscProd (sixMultPolySub k)) atTop
      (𝓝 (sixMultLimit ^ ((1 : ℝ) / 9))) := by
  have hprod := tendsto_sub_inv_cos_pow.mul tendsto_discProd_sixMult_YSub_div_XSub
  have hlim_eq :
      Real.exp (Real.pi ^ 2 / 8) ^ ((1 : ℝ) / 9) *
          (sixMultC1 ^ 3 * sixMultC2 ^ 3 * sixMultC3 ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 9) =
        sixMultLimit ^ ((1 : ℝ) / 9) := by
    rw [← Real.mul_rpow (Real.exp_pos _).le (by
        have := sixMultC1_pos; have := sixMultC2_pos; have := sixMultC3_pos; positivity),
      show Real.exp (Real.pi ^ 2 / 8) *
          (sixMultC1 ^ 3 * sixMultC2 ^ 3 * sixMultC3 ^ ((3 : ℝ) / 2)) =
        Real.exp (Real.pi ^ 2 / 8) * sixMultC1 ^ 3 * sixMultC2 ^ 3 * sixMultC3 ^ ((3 : ℝ) / 2)
        by ring, sixMultLimit_eq_prod]
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (normalizedDiscProd_sixMultPolySub_eq hk).symm

/-! ### 4. Lower Bound $\liminf_{n \to \infty} \overline{\Delta}_{\max}(n) \ge C_*^{1/9} > 1$ -/

private lemma sixMultLimit_rpow_ninth_lt_exp_pi_sq_div_eight :
    sixMultLimit ^ ((1 : ℝ) / 9) < Real.exp (Real.pi ^ 2 / 8) := by
  have h39 : ((3 : ℝ) ^ (9 : ℕ)) < 16 ^ (4 : ℕ) := by norm_num
  have h3_rpow : (3 : ℝ) ^ ((9 : ℝ) / 4) < 16 := by
    rw [← Real.rpow_natCast (3 : ℝ) 9] at h39
    have h1 := Real.rpow_lt_rpow (by positivity) h39 (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast (16 : ℝ) 4,
      ← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  have h94 : (3 : ℝ) ^ ((9 : ℝ) / 4) / 8 < 2 := by linarith
  have hsq3 : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hexp_arg : (1 : ℝ) < Real.sqrt 3 * Real.pi / 4 := by nlinarith
  have hexp_gt : (2 : ℝ) < Real.exp (Real.sqrt 3 * Real.pi / 4) := by
    linarith [Real.add_one_le_exp (Real.sqrt 3 * Real.pi / 4)]
  have hsplit : Real.exp ((Real.pi ^ 2 - 2 * Real.sqrt 3 * Real.pi) / 8) =
      Real.exp (Real.pi ^ 2 / 8) / Real.exp (Real.sqrt 3 * Real.pi / 4) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hlim_lt : sixMultLimit < Real.exp (Real.pi ^ 2 / 8) := by
    rw [sixMultLimit_def, hsplit, mul_div_assoc', div_lt_iff₀ (Real.exp_pos _)]
    have h1 : (3 : ℝ) ^ ((9 : ℝ) / 4) / 8 * Real.exp (Real.pi ^ 2 / 8) <
        2 * Real.exp (Real.pi ^ 2 / 8) :=
      mul_lt_mul_of_pos_right h94 (Real.exp_pos _)
    have h2 : 2 * Real.exp (Real.pi ^ 2 / 8) <
        Real.exp (Real.pi ^ 2 / 8) * Real.exp (Real.sqrt 3 * Real.pi / 4) := by
      rw [mul_comm (Real.exp (Real.pi ^ 2 / 8))]
      exact mul_lt_mul_of_pos_right hexp_gt (Real.exp_pos _)
    exact h1.trans h2
  have hone_lt : 1 < sixMultLimit := by
    have h := one_lt_sixMultLimit_rpow_ninth
    by_contra hle; push Not at hle
    exact absurd (Real.rpow_le_one sixMultLimit_pos.le hle (by norm_num)) (not_le.mpr h)
  have hrpow_lt : sixMultLimit ^ ((1 : ℝ) / 9) < sixMultLimit := by
    conv_rhs => rw [← Real.rpow_one sixMultLimit]
    exact Real.rpow_lt_rpow_of_exponent_lt hone_lt (by norm_num)
  exact hrpow_lt.trans hlim_lt

/-- Second assertion of Theorem `\label{thr:6mult}`:
$\liminf_{n \to \infty} \overline{\Delta}_{\max}(n) \ge C_*^{1/9}$. -/
theorem liminf_normalizedDeltaMax_ge :
    ((sixMultLimit ^ ((1 : ℝ) / 9) : ℝ) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (normalizedDeltaMax n : EReal)) Filter.atTop := by
  let L : ℝ := sixMultLimit ^ ((1 : ℝ) / 9)
  let seq : ℕ → ℝ := fun n ↦
    if Even n then normalizedDiscProd (sixMultPolySub (n / 2))
    else normalizedDiscProd (regularOddDiamTwo n)
  let lb : ℕ → ℝ := fun n ↦ min (seq n) L
  have hseq_even : Tendsto (fun k : ℕ ↦ seq (2 * k)) atTop (𝓝 L) := by
    refine tendsto_normalizedDiscProd_sixMultPolySub.congr fun k ↦ ?_
    dsimp only [seq]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul k) h), show 2 * k / 2 = k by omega]
  have hseq_odd : Tendsto (fun k : ℕ ↦ seq (2 * k + 1)) atTop
      (𝓝 (Real.exp (Real.pi ^ 2 / 8))) := by
    have hodd_atTop : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
    have h := tendsto_inv_cos_pi_div_two_mul_pow.comp hodd_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hnot_even : ¬ Even (2 * k + 1) := by simp
    dsimp [seq]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_even),
      normalizedDiscProd_regularOddDiamTwo (by omega),
      show (2 * k + 1) - 1 = 2 * k by omega]
  have hlb_odd : ∀ᶠ k in atTop, L ≤ seq (2 * k + 1) := by
    have hlt := sixMultLimit_rpow_ninth_lt_exp_pi_sq_div_eight
    exact (hseq_odd.eventually (lt_mem_nhds hlt)).mono fun _ h ↦ h.le
  have hlb_tend : Tendsto lb atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hseq_even ε hε
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hlb_odd
    refine ⟨max (2 * K₁) (2 * K₂ + 1), fun n hn ↦ ?_⟩
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_eq : n = 2 * m := by omega
      have hmK : K₁ ≤ m := by omega
      have h1 := hK₁ m hmK
      rw [Real.dist_eq] at h1 ⊢
      have hmin : |min (seq n) L - L| ≤ |seq n - L| := by
        rcases le_total (seq n) L with hle | hle
        · rw [min_eq_left hle]
        · rw [min_eq_right hle, sub_self, abs_zero]; exact abs_nonneg _
      rw [hm_eq] at hmin ⊢
      exact hmin.trans_lt h1
    · have hm_eq : n = 2 * m + 1 := hm
      have hmK : K₂ ≤ m := by omega
      have hge := hK₂ m hmK
      rw [hm_eq, show lb (2 * m + 1) = L from min_eq_right hge, dist_self]
      exact hε
  have hlb_le : ∀ᶠ n in atTop, (lb n : EReal) ≤ (normalizedDeltaMax n : EReal) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [EReal.coe_le_coe_iff]
    refine (min_le_left _ _).trans ?_
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · have hev : Even n := ⟨m, hm⟩
      dsimp [seq]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
      have hfeas : IsDiamTwoFeasible (fun t : Fin n ↦ sixMultPolySub (n / 2)
          (t.cast (by omega : n = 2 * (n / 2)))) := by
        rw [isDiamTwoFeasible_iff]
        intro t₁ t₂
        exact (isDiamTwoFeasible_iff _).mp
          (isDiamTwoFeasible_sixMultPolySub (by omega : 1 ≤ n / 2)) _ _
      have heq_disc : normalizedDiscProd (sixMultPolySub (n / 2)) =
          normalizedDiscProd (fun t : Fin n ↦ sixMultPolySub (n / 2)
            (t.cast (by omega : n = 2 * (n / 2)))) := by
        rw [normalizedDiscProd_def, normalizedDiscProd_def, discProd_def, discProd_def]
        have hdisc : (∏ i : Fin (2 * (n / 2)), ∏ j ∈ Finset.univ.erase i,
              ‖sixMultPolySub (n / 2) i - sixMultPolySub (n / 2) j‖) =
            ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i,
              ‖sixMultPolySub (n / 2) (i.cast (by omega : n = 2 * (n / 2))) -
                sixMultPolySub (n / 2) (j.cast (by omega : n = 2 * (n / 2)))‖ := by
          refine Fintype.prod_equiv (finCongr (by omega : 2 * (n / 2) = n)) _ _ fun i ↦ ?_
          refine Finset.prod_bij (fun j _ ↦ j.cast (by omega : 2 * (n / 2) = n)) ?_ ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1
              (Fin.ext (by simpa using congr_arg Fin.val h)), Finset.mem_univ _⟩
          · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
          · intro j' hj'
            refine ⟨j'.cast (by omega : n = 2 * (n / 2)),
              Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj').1
                (Fin.ext (by simpa using congr_arg Fin.val h)), Finset.mem_univ _⟩, rfl⟩
          · intro j _
            dsimp only [finCongr, Equiv.coe_fn_mk]
            rfl
        have hn2 : 2 * (n / 2) = n := by omega
        have hden : ((2 * (n / 2) : ℕ) : ℝ) ^ (2 * (n / 2)) = (n : ℝ) ^ n := by rw [hn2]
        rw [hdisc, hden]
      rw [heq_disc]
      exact normalizedDiscProd_le_normalizedDeltaMax hfeas
    · have hnot_even : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
      dsimp [seq]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_even)]
      exact normalizedDiscProd_le_normalizedDeltaMax (isDiamTwoFeasible_regularOddDiamTwo hodd hn)
  have hlb_ereal : Tendsto (fun n : ℕ ↦ (lb n : EReal)) atTop (𝓝 (L : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hlb_tend
  rw [← hlb_ereal.liminf_eq]
  exact Filter.liminf_le_liminf hlb_le

/-- Complete statement of Theorem `\label{thr:6mult}` combining the $6 \mid n$ sequence
convergence to $C_*$, the uniform asymptotic lower bound $\liminf_{n \to \infty}
\overline{\Delta}_{\max}(n) \ge C_*^{1/9}$, and strict inequality $C_*^{1/9} > 1$. -/
theorem thr_6mult :
    (∃ P : (n : ℕ) → Fin n → ℂ,
      (∀ n : ℕ, 6 ∣ n → IsDiamTwoFeasible (P n) ∧
        (0 < n → Function.Injective (P n) ∧ Metric.diam (Set.range (P n)) = 2)) ∧
      Tendsto (fun n : ℕ ↦ normalizedDiscProd (P n))
        (atTop ⊓ Filter.principal {n : ℕ | 6 ∣ n}) (𝓝 sixMultLimit)) ∧
    ((sixMultLimit ^ ((1 : ℝ) / 9) : ℝ) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (normalizedDeltaMax n : EReal)) Filter.atTop ∧
    1 < sixMultLimit ^ ((1 : ℝ) / 9) :=
  ⟨exists_sixMult_tendsto, liminf_normalizedDeltaMax_ge, one_lt_sixMultLimit_rpow_ninth⟩

end Papers.arxiv_2603_07088
