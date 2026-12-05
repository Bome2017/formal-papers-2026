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

public import Papers.arxiv_2606_24972.InteriorCells
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Interior-Window Contribution

This module formalizes Proposition 3.5 (`\label{prop:interior}`) of `arXiv:2606.24972v4` under
standard Lean axioms: combining the canonical cell decomposition (`InteriorCells`), high-frequency
carry-graph coalescence (`Coalescence`), Vandermonde integral-fibre bounds (`DichotomySampling`),
and the dyadic double geometric sum yields the uniform bound
$\sum_{k \in \mathrm{interior}} V_k \le (\varepsilon_{\mathrm{int}}(\delta_0) + \varepsilon) m W$
across all admissible scales $N^\theta \le W \le N$.

## Main declarations

- `Papers.arxiv_2606_24972.sum_interiorWindowSet_le`.

## Source correspondence

- `EP260_v5.tex`, Section 3, lines 819–892
  (`arXiv:2606.24972v4`), covering `\label{prop:interior}` (`\label{eq:cellcount}`,
  `\label{eq:sourcemap}`).
-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### Finite geometric tail bounds, leading-denominator bound, and total-span fallback -/

private theorem sum_pow_ge_le_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {u₀ : ℕ}
    {U : Finset ℕ} (hU : ∀ u ∈ U, u₀ ≤ u) :
    ∑ u ∈ U, r ^ u ≤ r ^ u₀ / (1 - r) := by
  have hshift : ∑ u ∈ U, r ^ u = r ^ u₀ * ∑ u ∈ U, r ^ (u - u₀) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← pow_add, Nat.add_sub_of_le (hU u hu)]
  let S_shift : Finset ℕ := U.image (· - u₀)
  have hinj : Set.InjOn (· - u₀) (U : Set ℕ) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    dsimp only at heq
    have h1 := hU u₁ hu₁; have h2 := hU u₂ hu₂; omega
  have himg : ∑ u ∈ U, r ^ (u - u₀) = ∑ n ∈ S_shift, r ^ n :=
    (Finset.sum_image hinj).symm
  let K : ℕ := S_shift.sup id + 1
  have hsub : S_shift ⊆ Finset.range K := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hgeom : ∑ n ∈ Finset.range K, r ^ n ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne K]
    have hpos : 0 < 1 - r := sub_pos.mpr hr1
    have hrew : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      field_simp [hne, hpos.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 K]) hpos.le
  have hsum_le : ∑ u ∈ U, r ^ (u - u₀) ≤ 1 / (1 - r) :=
    (himg.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _)).trans
      hgeom
  rw [hshift]
  exact (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hr0 u₀)).trans_eq (mul_one_div _ _)

private theorem sum_dyadic_rpow_neg_le {b d Z : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hZ16 : 16 ≤ Z)
    {D_set : Finset ℕ}
    (hD_dyad : ∀ D ∈ D_set, ∃ u : ℕ, D = 2 ^ u ∧ (b : ℝ) ^ Z ≤ 4 * (D : ℝ)) :
    let σ : ℝ := (1 : ℝ) / (triangularDim d : ℝ)
    let r_D : ℝ := (2 : ℝ) ^ (-σ / 2)
    let r_Z : ℝ := (b : ℝ) ^ (-σ / 2)
    ∑ D ∈ D_set, (D : ℝ) ^ (-σ / 2) ≤ ((8 : ℝ) ^ (σ / 2) / (1 - r_D)) * r_Z ^ Z := by
  intro σ r_D r_Z
  have hs_pos : (0 : ℝ) < (triangularDim d : ℝ) := by
    have : 1 ≤ triangularDim d := by
      rw [triangularDim_def]; exact Nat.div_pos (by nlinarith) (by omega)
    exact_mod_cast this
  have hσ_pos : 0 < σ := div_pos one_pos hs_pos
  have hrD_pos : 0 < r_D := Real.rpow_pos_of_pos (by norm_num) _
  have hrD_lt1 : r_D < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hinj_log : Set.InjOn (Nat.log 2) (D_set : Set ℕ) := fun D₁ hD₁ D₂ hD₂ heq ↦ by
    rcases hD_dyad D₁ hD₁ with ⟨u₁, rfl, _⟩
    rcases hD_dyad D₂ hD₂ with ⟨u₂, rfl, _⟩
    rw [Nat.log_pow (by norm_num) u₁, Nat.log_pow (by norm_num) u₂] at heq
    rw [heq]
  have hterm_eq : ∀ D ∈ D_set, (D : ℝ) ^ (-σ / 2) = r_D ^ Nat.log 2 D := fun D hD ↦ by
    rcases hD_dyad D hD with ⟨u, rfl, _⟩
    rw [Nat.log_pow (by norm_num) u]
    dsimp [r_D]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) u,
      ← Real.rpow_mul (by norm_num), mul_comm (u : ℝ) (-σ / 2),
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  let U : Finset ℕ := D_set.image (Nat.log 2)
  have hsum_U : ∑ D ∈ D_set, (D : ℝ) ^ (-σ / 2) = ∑ u ∈ U, r_D ^ u :=
    (Finset.sum_congr rfl hterm_eq).trans (Finset.sum_image hinj_log).symm
  set x_Z : ℝ := (b : ℝ) ^ Z / 4
  have hx_ge1 : 1 ≤ x_Z := by
    have h65 : (65536 : ℝ) ≤ (b : ℝ) ^ Z :=
      (by norm_num : (65536 : ℝ) ≤ (2 : ℝ) ^ 16).trans <|
        (pow_le_pow_right₀ (by norm_num) hZ16).trans
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) Z)
    dsimp [x_Z]; linarith
  set u₀ : ℕ := Nat.floor (Real.logb 2 x_Z)
  have hU_ge : ∀ u ∈ U, u₀ ≤ u := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨D, hD, rfl⟩
    rcases hD_dyad D hD with ⟨v, rfl, hbZ⟩
    rw [Nat.log_pow (by norm_num) v]
    have hx_le : x_Z ≤ (2 : ℝ) ^ v := by
      dsimp [x_Z]; push_cast at hbZ; linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hx_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    exact Nat.floor_le_of_le hlog
  have hgeom := sum_pow_ge_le_div_one_sub hrD_pos.le hrD_lt1 hU_ge
  have hx_lt : x_Z < 2 * (2 : ℝ) ^ u₀ := by
    have hlt := Nat.lt_floor_add_one (Real.logb 2 x_Z)
    calc
      x_Z = (2 : ℝ) ^ Real.logb 2 x_Z :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
      _ < (2 : ℝ) ^ ((u₀ : ℝ) + 1) := (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr hlt
      _ = 2 * (2 : ℝ) ^ u₀ := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast]; ring
  have hbZ_div8 : (b : ℝ) ^ Z / 8 ≤ (2 : ℝ) ^ u₀ := by dsimp [x_Z] at hx_lt; linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hrD_u₀ : r_D ^ u₀ ≤ (8 : ℝ) ^ (σ / 2) * r_Z ^ Z := by
    have hpos1 : 0 < (b : ℝ) ^ Z / 8 := div_pos (pow_pos hb_pos Z) (by norm_num)
    have hrpow_pos := Real.rpow_le_rpow hpos1.le hbZ_div8 (by positivity : 0 ≤ σ / 2)
    have hlhs : ((b : ℝ) ^ Z / 8) ^ (σ / 2) =
        (((b : ℝ) ^ (σ / 2)) ^ Z) / (8 : ℝ) ^ (σ / 2) := by
      rw [Real.div_rpow (pow_nonneg hb_pos.le Z) (by norm_num) (σ / 2),
        ← Real.rpow_natCast (b : ℝ) Z, ← Real.rpow_mul hb_pos.le, mul_comm (Z : ℝ),
        Real.rpow_mul hb_pos.le, Real.rpow_natCast]
    have hrhs : ((2 : ℝ) ^ u₀) ^ (σ / 2) = ((2 : ℝ) ^ (σ / 2)) ^ u₀ := by
      rw [← Real.rpow_natCast (2 : ℝ) u₀, ← Real.rpow_mul (by norm_num), mul_comm (u₀ : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hlhs, hrhs] at hrpow_pos
    have hrD_inv : r_D ^ u₀ = (((2 : ℝ) ^ (σ / 2)) ^ u₀)⁻¹ := by
      dsimp [r_D]
      rw [show -σ / 2 = -(σ / 2) by ring, Real.rpow_neg (by norm_num), inv_pow]
    have hrZ_inv : r_Z ^ Z = (((b : ℝ) ^ (σ / 2)) ^ Z)⁻¹ := by
      dsimp [r_Z]
      rw [show -σ / 2 = -(σ / 2) by ring, Real.rpow_neg hb_pos.le, inv_pow]
    rw [hrD_inv, hrZ_inv]
    have hbZ_pos : 0 < ((b : ℝ) ^ (σ / 2)) ^ Z := pow_pos (Real.rpow_pos_of_pos hb_pos _) Z
    have h2u_pos : 0 < ((2 : ℝ) ^ (σ / 2)) ^ u₀ := pow_pos (Real.rpow_pos_of_pos (by norm_num) _) u₀
    have h8_pos : 0 < (8 : ℝ) ^ (σ / 2) := Real.rpow_pos_of_pos (by norm_num) _
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, le_div_iff₀ hbZ_pos, div_mul_eq_mul_div,
      one_mul, div_le_iff₀ h2u_pos]
    simpa [mul_comm] using (div_le_iff₀ h8_pos).mp hrpow_pos
  rw [hsum_U]
  calc
    ∑ u ∈ U, r_D ^ u ≤ r_D ^ u₀ / (1 - r_D) := hgeom
    _ ≤ ((8 : ℝ) ^ (σ / 2) * r_Z ^ Z) / (1 - r_D) :=
        div_le_div_of_nonneg_right hrD_u₀ (sub_pos.mpr hrD_lt1).le
    _ = ((8 : ℝ) ^ (σ / 2) / (1 - r_D)) * r_Z ^ Z := by ring

private theorem natDegree_eq_and_den_leadingCoeff_ge {b d D : ℕ} (hb : 2 ≤ b) {A : ℤ}
    (hA_pos : 1 ≤ A) {P : ℚ[X]} (hP_deg : P.natDegree ≤ d)
    (hint : IsInteriorState b (topState A d P)) (hD : D ≤ (topState A d P).den) :
    P.natDegree = d ∧ D ≤ A.natAbs * P.leadingCoeff.den := by
  set μ := topState A d P
  have hbm1 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
  have hμ_pos : 0 < μ := pos_of_mul_pos_right ((isInteriorState_iff b μ).mp hint).1 hbm1.le
  have hA_ne : (A : ℚ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
  have hnewt : newtonCoeff P d = (A : ℚ) * μ := by
    dsimp [μ]; rw [topState_def, mul_div_cancel₀ _ hA_ne]
  have hfac_eq := newtonCoeff_top_eq_factorial_mul_coeff hP_deg
  have hcoeff_ne : P.coeff d ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, hnewt] at hfac_eq
    exact absurd hfac_eq (mul_ne_zero hA_ne hμ_pos.ne')
  have hdeg_eq : P.natDegree = d :=
    le_antisymm hP_deg (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  have hlc_eq : P.leadingCoeff = P.coeff d := by rw [Polynomial.leadingCoeff, hdeg_eq]
  refine ⟨hdeg_eq, ?_⟩
  set q₀ := P.leadingCoeff.den
  have hrel : (d.factorial : ℚ) * P.leadingCoeff = (A : ℚ) * μ := by
    rw [hlc_eq, ← hfac_eq, hnewt]
  have hrat :
      ((d.factorial : ℤ) * P.leadingCoeff.num * (μ.den : ℤ) : ℚ) =
        (A * μ.num * (q₀ : ℤ) : ℚ) := by
    have h1 := Rat.mul_den_eq_num P.leadingCoeff
    have h2 := Rat.mul_den_eq_num μ
    push_cast
    calc
      (d.factorial : ℚ) * (P.leadingCoeff.num : ℚ) * (μ.den : ℚ)
        = ((d.factorial : ℚ) * P.leadingCoeff) * (q₀ : ℚ) * (μ.den : ℚ) := by rw [← h1]; ring
      _ = ((A : ℚ) * μ) * (q₀ : ℚ) * (μ.den : ℚ) := by rw [hrel]
      _ = (A : ℚ) * (μ * (μ.den : ℚ)) * (q₀ : ℚ) := by ring
      _ = (A : ℚ) * (μ.num : ℚ) * (q₀ : ℚ) := by rw [h2]
  have hint_eq : (d.factorial : ℤ) * P.leadingCoeff.num * (μ.den : ℤ) = A * μ.num * (q₀ : ℤ) := by
    exact_mod_cast hrat
  have hdvdZ : (μ.den : ℤ) ∣ (A * (q₀ : ℤ)) * μ.num :=
    ⟨(d.factorial : ℤ) * P.leadingCoeff.num, by linarith⟩
  have hcopZ : IsCoprime (μ.den : ℤ) μ.num :=
    Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact μ.reduced.symm)
  have hdvdN : μ.den ∣ (A * (q₀ : ℤ)).natAbs :=
    Int.ofNat_dvd_left.mp (hcopZ.dvd_of_dvd_mul_right hdvdZ)
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvdN
  have hpos : 0 < A.natAbs * q₀ :=
    Nat.mul_pos (by omega) (Nat.pos_of_ne_zero P.leadingCoeff.den_nz)
  exact hD.trans (Nat.le_of_dvd hpos hdvdN)

private theorem sum_windowIndexSet_le_two_mul {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hw_deg : w.natDegree ≤ d)
    (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ)) {S : Set ℕ} (hS_inf : S.Infinite)
    {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {θ : ℝ} (hθ_pos : 0 < θ) :
    ∃ N_fb : ℕ, ∀ N ≥ N_fb, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      ∑ k ∈ windowIndexSet S N W, (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
        2 * (windowWordLen b S N W : ℝ) * (W : ℝ) := by
  rcases supportEnum_le_add_mul_width hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos
    zero_lt_one with ⟨N_fb, hN_fb⟩
  refine ⟨N_fb, fun N hN W hW_lo hWN ↦ ?_⟩
  set m := windowWordLen b S N W
  set I := windowIndexSet S N W
  by_cases hI : I.Nonempty
  · have hspan_sum : ∀ (k len : ℕ),
        (windowSpan S k len : ℝ) = ∑ r ∈ Finset.range len, (supportGap S (k + r) : ℝ) := by
      intro k len; induction len with
      | zero => rw [windowSpan_def]; simp
      | succ len ih =>
        have hmono := (supportEnum_strictMono hS_inf).monotone
        have h1 := hmono (show k ≤ k + len by omega)
        have h2 := hmono (show k + len ≤ k + len + 1 by omega)
        have hstep : windowSpan S k (len + 1) = windowSpan S k len + supportGap S (k + len) := by
          rw [windowSpan_def, windowSpan_def, supportGap_def,
            show k + (len + 1) = k + len + 1 by omega]
          omega
        rw [hstep, Nat.cast_add, ih, Finset.sum_range_succ]
    simp_rw [hspan_sum]
    rw [Finset.sum_comm]
    let k_min := I.min' hI
    let k_max := I.max' hI
    have hsub : I ⊆ Finset.Ico k_min (k_max + 1) := fun k hk ↦
      Finset.mem_Ico.mpr ⟨I.min'_le k hk, Nat.lt_succ_of_le (I.le_max' k hk)⟩
    have hk_min_Ioc := (mem_windowIndexSet_iff hS_inf).mp (I.min'_mem hI)
    have hk_max_Ioc := (mem_windowIndexSet_iff hS_inf).mp (I.max'_mem hI)
    have hinner : ∀ r ∈ Finset.range m, ∑ k ∈ I, (supportGap S (k + r) : ℝ) ≤ 2 * (W : ℝ) := by
      intro r hr
      have hr_lt : r < m := Finset.mem_range.mp hr
      have h1 : ∑ k ∈ I, (supportGap S (k + r) : ℝ) ≤
          ∑ k ∈ Finset.Ico k_min (k_max + 1), (supportGap S (k + r) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      have htel : ∑ k ∈ Finset.Ico k_min (k_max + 1), (supportGap S (k + r) : ℝ) =
          (supportEnum S (k_max + (r + 1)) : ℝ) - (supportEnum S (k_min + r) : ℝ) := by
        have hle_mm : k_min ≤ k_max + 1 := Nat.le_succ_of_le (I.min'_le k_max (I.max'_mem hI))
        rw [Finset.sum_Ico_eq_sum_range]
        have hterm : ∀ x : ℕ, (supportGap S (k_min + x + r) : ℝ) =
            (supportEnum S (k_min + r + (x + 1)) : ℝ) - (supportEnum S (k_min + r + x) : ℝ) := by
          intro x
          have hm := (supportEnum_strictMono hS_inf).monotone
            (show k_min + r + x ≤ k_min + r + (x + 1) by omega)
          rw [show k_min + x + r = k_min + r + x by omega, supportGap_def,
            show k_min + r + x + 1 = k_min + r + (x + 1) by omega, Nat.cast_sub hm]
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun x ↦ (supportEnum S (k_min + r + x) : ℝ))]
        simp only [Nat.add_zero]
        rw [show k_min + r + (k_max + 1 - k_min) = k_max + (r + 1) by omega]
      have hhi := hN_fb N hN W hW_lo hWN k_max hk_max_Ioc (r + 1) (by omega)
      have hlo : (N : ℝ) ≤ (supportEnum S (k_min + r) : ℝ) := by
        have hm_mono := (supportEnum_strictMono hS_inf).monotone (Nat.le_add_right k_min r)
        have hk_lo : N < supportEnum S (I.min' hI) := hk_min_Ioc.1
        have hlo_nat : N ≤ supportEnum S (k_min + r) :=
          le_trans hk_lo.le (by simpa [k_min] using hm_mono)
        exact_mod_cast hlo_nat
      linarith only [hhi, hlo, h1, htel]
    calc
      ∑ r ∈ Finset.range m, ∑ k ∈ I, (supportGap S (k + r) : ℝ)
        ≤ ∑ _r ∈ Finset.range m, (2 * (W : ℝ)) := Finset.sum_le_sum hinner
      _ = 2 * (m : ℝ) * (W : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, Finset.sum_empty]
    positivity

private theorem hfDZB_sum_le {b d D N W m : ℕ} {A : ℤ} {C₀_graph : ℚ[X]}
    {E : Finset ℕ} {sub : Finset (ℕ × BlockSegment)} {B : List ℕ}
    (hb : 2 ≤ b) (hd : 1 ≤ d) (hA_pos : 1 ≤ A) (hD1 : 1 ≤ D)
    (hC₀_deg : C₀_graph.natDegree ≤ d)
    (hμ : ∃ μ_s : ℚ, D ≤ μ_s.den ∧ μ_s.den < 2 * D ∧ Nat.Coprime μ_s.den b ∧
      topState A d C₀_graph = stateWalk b μ_s B ∧ IsInteriorState b (topState A d C₀_graph))
    (h2d_W : ((2 * d : ℕ) : ℝ) ≤ (W : ℝ) ^ (1 / 2 : ℝ))
    (hE_ge_Whalf : (W : ℝ) ^ (1 / 2 : ℝ) ≤ (E.card : ℝ))
    (hE_mem : ∀ x ∈ E, (N : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (N : ℝ) + 2 * (W : ℝ) ∧
      ∃ R_x : ℤ, C₀_graph.eval (x : ℚ) = (R_x : ℚ))
    (hsub_card : (sub.card : ℝ) ≤ 2 * (m : ℝ) * (E.card : ℝ))
    (hspan_B : ∀ pair ∈ sub, (wordSpan pair.2.word : ℝ) ≤ 4 * (blockScale b D : ℝ)) :
    let σ : ℝ := (1 : ℝ) / (triangularDim d : ℝ)
    ∑ pair ∈ sub, (wordSpan pair.2.word : ℝ) ≤
      32 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (m : ℝ) * (W : ℝ) *
        (blockScale b D : ℝ) * (D : ℝ) ^ (-σ) := by
  intro σ
  have hs_pos : (0 : ℝ) < (triangularDim d : ℝ) := by
    have : 1 ≤ triangularDim d := by
      rw [triangularDim_def]; exact Nat.div_pos (by nlinarith) (by omega)
    exact_mod_cast this
  have hσ_pos : 0 < σ := div_pos one_pos hs_pos
  rcases hμ with ⟨μ_s₀, hμs₀_lo, _, hμs₀_cop, hμs₀_walk, hμs₀_int⟩
  have hq_end₀ : (topState A d C₀_graph).den = μ_s₀.den := by
    rw [hμs₀_walk]; exact coprime_den_preserved_walk hμs₀_cop B
  obtain ⟨hC₀_deg_eq, hDq₀⟩ :=
    natDegree_eq_and_den_leadingCoeff_ge hb hA_pos hC₀_deg hμs₀_int (hq_end₀ ▸ hμs₀_lo)
  have hab_fib : (N : ℝ) ≤ (N : ℝ) + 2 * (W : ℝ) := by
    linarith only [Nat.cast_nonneg (α := ℝ) W]
  obtain ⟨hF_fin, hF_card⟩ := card_int_fibre_le hd hab_fib hC₀_deg_eq
  let F_set : Set ℤ :=
    {z : ℤ | (z : ℝ) ∈ Set.Icc (N : ℝ) ((N : ℝ) + 2 * (W : ℝ)) ∧
      ∃ m_z : ℤ, C₀_graph.eval (z : ℚ) = (m_z : ℚ)}
  have hE_maps : ∀ x ∈ E, (x : ℤ) ∈ F_set := fun x hx ↦ by
    obtain ⟨hx_lo, hx_hi, R_x, hRx⟩ := hE_mem x hx
    exact ⟨⟨by exact_mod_cast hx_lo, by exact_mod_cast hx_hi⟩, R_x, hRx⟩
  have hE_le_F : (E.card : ℝ) ≤ (F_set.ncard : ℝ) := by
    have himg_sub : (E.image (Nat.cast : ℕ → ℤ) : Set ℤ) ⊆ F_set := fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact hE_maps x hx
    have hc_eq : (E.image (Nat.cast : ℕ → ℤ)).card = E.card :=
      Finset.card_image_of_injective _ Nat.cast_injective
    have hnc := Set.ncard_le_ncard himg_sub hF_fin
    rw [Set.ncard_coe_finset, hc_eq] at hnc
    exact_mod_cast hnc
  set q₀ := C₀_graph.leadingCoeff.den
  have hE_le_q₀ : (E.card : ℝ) ≤ 4 * (d : ℝ) * (W : ℝ) * (q₀ : ℝ) ^ (-σ) := by
    have h1 : (E.card : ℝ) ≤ (d : ℝ) + 2 * (d : ℝ) * (W : ℝ) * (q₀ : ℝ) ^ (-σ) := by
      refine hE_le_F.trans (hF_card.trans_eq ?_)
      rw [neg_div]; ring
    have h2 : 2 * (d : ℝ) ≤ (E.card : ℝ) := by
      have hcast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
      linarith only [h2d_W, hE_ge_Whalf, hcast]
    linarith only [h1, h2]
  have hq₀_rpow : (q₀ : ℝ) ^ (-σ) ≤ ((A.natAbs : ℝ) ^ σ) * (D : ℝ) ^ (-σ) := by
    have hA_nat_pos : (0 : ℝ) < (A.natAbs : ℝ) := by exact_mod_cast (by omega : 0 < A.natAbs)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero C₀_graph.leadingCoeff.den_nz
    have hdiv_le : (D : ℝ) / (A.natAbs : ℝ) ≤ (q₀ : ℝ) :=
      (div_le_iff₀ hA_nat_pos).mpr (by exact_mod_cast (Nat.mul_comm _ _ ▸ hDq₀))
    have hrp := Real.rpow_le_rpow (by positivity) hdiv_le hσ_pos.le
    rw [Real.div_rpow hD_pos.le hA_nat_pos.le σ] at hrp
    rw [Real.rpow_neg hq₀_pos.le, Real.rpow_neg hD_pos.le, inv_eq_one_div, inv_eq_one_div,
      mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hq₀_pos _)
        (Real.rpow_pos_of_pos hD_pos _), one_mul]
    simpa [mul_comm] using (div_le_iff₀ (Real.rpow_pos_of_pos hA_nat_pos _)).mp hrp
  have hE_final :
      (E.card : ℝ) ≤ 4 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (W : ℝ) * (D : ℝ) ^ (-σ) := by
    calc
      (E.card : ℝ) ≤ 4 * (d : ℝ) * (W : ℝ) * (q₀ : ℝ) ^ (-σ) := hE_le_q₀
      _ ≤ 4 * (d : ℝ) * (W : ℝ) * (((A.natAbs : ℝ) ^ σ) * (D : ℝ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left hq₀_rpow (by positivity)
      _ = 4 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (W : ℝ) * (D : ℝ) ^ (-σ) := by ring
  have hsub_le :
      (sub.card : ℝ) ≤
        8 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (m : ℝ) * (W : ℝ) * (D : ℝ) ^ (-σ) :=
    hsub_card.trans ((mul_le_mul_of_nonneg_left hE_final (by positivity)).trans_eq (by ring))
  calc
    ∑ pair ∈ sub, (wordSpan pair.2.word : ℝ)
      ≤ ∑ _pair ∈ sub, (4 * (blockScale b D : ℝ)) := Finset.sum_le_sum hspan_B
    _ = (sub.card : ℝ) * (4 * (blockScale b D : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (8 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (m : ℝ) * (W : ℝ) * (D : ℝ) ^ (-σ)) *
          (4 * (blockScale b D : ℝ)) := mul_le_mul_of_nonneg_right hsub_le (by positivity)
    _ = 32 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (m : ℝ) * (W : ℝ) *
          (blockScale b D : ℝ) * (D : ℝ) ^ (-σ) := by ring

/-! ### Proposition 3.5: Uniform bound on the total span of interior windows -/

/-- Uniform $(\varepsilon_{\mathrm{int}}(\delta_0) + \varepsilon) m W$ upper bound on the total
span of all interior windows across admissible scales $N^\theta \le W \le N$ with window density
$\delta \le \delta_0 \le 1 / 4$ whenever
$\omega_{\Lambda_{\mathrm{lock}} + d + 1}(\sqrt{\delta_0}) < \theta / 2$. -/
theorem sum_interiorWindowSet_le {b : ℕ} (hb : 2 ≤ b) {w : ℚ[X]}
    (hw_int : w ∈ Polynomial.intValuedInt) {d N_pos : ℕ} (hd : 1 ≤ d) (hw_deg : w.natDegree ≤ d)
    (hw_top : 1 ≤ newtonCoeff w d) (hw_pos : ∀ n > N_pos, 1 ≤ w.eval (n : ℚ))
    {S : Set ℕ} (hS_inf : S.Infinite) {P_num : ℤ} {Q_full : ℕ} (hQ_full : 1 ≤ Q_full)
    (hser : (P_num : ℝ) / (Q_full : ℝ) = weightedSeries b w S) {C₀ : ℝ}
    (hC₀ : minLongSpanConst b (Nat.radicalCoprimePart b Q_full) d w ≤ C₀)
    {θ δ₀ ε : ℝ} (hθ_pos : 0 < θ) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4)
    (hent : wordEntropyExp b (lockConst d + (d : ℝ) + 1) (Real.sqrt δ₀) < θ / 2)
    (hε_pos : 0 < ε) :
    ∃ N_ε : ℕ, ∀ N ≥ N_ε, ∀ W : ℕ, (N : ℝ) ^ θ ≤ (W : ℝ) → W ≤ N →
      windowDensity S N W ≤ δ₀ →
      ∑ k ∈ interiorWindowSet b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W,
          (windowSpan S k (windowWordLen b S N W) : ℝ) ≤
        (interiorErrorBound b (Nat.radicalCoprimePart b Q_full) d C₀ w δ₀ + ε) *
          (windowWordLen b S N W : ℝ) * (W : ℝ) := by
  classical
  set Q := Nat.radicalCoprimePart b Q_full
  have hQ : 1 ≤ Q := Nat.succ_le_of_lt (Nat.radicalCoprimePart_pos b Q_full)
  obtain ⟨hA_pos, _⟩ := topNormFactor_pos_and_cast hQ hw_int hw_deg hw_top
  set A := topNormFactor Q d w
  set s := triangularDim d
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : 1 ≤ s := by
      dsimp [s]; rw [triangularDim_def]; exact Nat.div_pos (by nlinarith) (by omega)
    exact_mod_cast this
  set σ : ℝ := (1 : ℝ) / (s : ℝ)
  have hσ_pos : 0 < σ := div_pos one_pos hs_pos
  set r_D : ℝ := (2 : ℝ) ^ (-σ / 2)
  set r_Z : ℝ := (b : ℝ) ^ (-σ / 2)
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hrD_pos : 0 < r_D := Real.rpow_pos_of_pos (by norm_num) _
  have hrD_lt1 : r_D < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hrZ_pos : 0 < r_Z := Real.rpow_pos_of_pos (by positivity) _
  have hrZ_lt1 : r_Z < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  set C₁ : ℝ := lockConst d + (d : ℝ) + 1
  set ρ₀ : ℝ := Real.sqrt δ₀
  set ε_p : ℝ := wordEntropyExp b C₁ ρ₀
  have hC₁_ge3 : 3 ≤ C₁ := by
    dsimp [C₁]; rw [lockConst_def]
    linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) s]
  have hC₁_pos : 0 < C₁ := by linarith
  have hρ_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hδ₀_pos
  have hρ_half : ρ₀ ≤ 1 / 2 := by
    have h := Real.sqrt_le_sqrt hδ₀_le
    rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hρ_le : ρ₀ ≤ min (1 / 2 : ℝ) (C₁ / 2) := le_min hρ_half (by linarith)
  let C_ell : ℝ :=
    (s : ℝ) + max 0 (Real.logb (b : ℝ) (4 * ((A.natAbs + 1 : ℕ) : ℝ))) + 1
  have hCell_pos : 0 < C_ell := by
    dsimp [C_ell]; linarith [le_max_left 0 (Real.logb (b : ℝ) (4 * ((A.natAbs + 1 : ℕ) : ℝ)))]
  rcases exists_dvd_pow_radicalPart b Q_full with ⟨N_star, hdvd_star⟩
  rcases sum_windowIndexSet_le_two_mul hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos
    with ⟨N_fb, hN_fb⟩
  rcases interiorWindow_canonical_spec hb hw_int hw_deg hw_top hw_pos hS_inf hQ_full hser hC₀
    hδ₀_pos hδ₀_le with ⟨N_can, hN_can⟩
  rcases windowWordLen_tendsto_unif hb hw_int hw_deg hw_pos hS_inf hQ_full hser hθ_pos 1
    with ⟨N_m, hN_m⟩
  rcases high_frequency_coalescence hb hQ hw_int hw_deg hw_top hS_inf hθ_pos
    (windowDispConst_pos b Q w d).le with ⟨N_coal, hN_coal⟩
  rcases exists_mul_logScale_pow_le_rpow hb 2 (C := windowDispConst b Q w d) hθ_pos
    with ⟨N_dispW, hN_dispW⟩
  let K_low : ℝ := 128 * wordCountConst b C₁ ρ₀ * (C_ell + 1) * C_ell
  rcases exists_mul_logScale_pow_le_rpow hb 3 (C := K_low / ε) (sub_pos.mpr hent)
    with ⟨N_low, hN_low⟩
  let N_2d : ℕ := Nat.ceil (((2 * d : ℕ) : ℝ) ^ (2 / θ)) + 1
  refine ⟨max b (max N_star (max N_fb (max N_can
      (max N_m (max N_coal (max N_dispW (max N_low N_2d))))))),
    fun N hN W hW_lo hWN hδ ↦ ?_⟩
  have hNb : b ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := hb.trans hNb
  have hN_st : N_star ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_fb' : N_fb ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN_can' : N_can ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))).trans hN
  have hN_m' : N_m ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))).trans hN
  have hN_coal' : N_coal ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))).trans hN
  have hN_dW : N_dispW ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))))).trans hN
  have hN_lo : N_low ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hN
  have hN_2d' : N_2d ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))).trans hN
  set L := logScale b N
  set m := windowWordLen b S N W
  set Z_min : ℕ := Nat.floor (C₀ / (16 * ρ₀))
  set Z₀ : ℕ := hfBandThreshold b d
  by_cases hZ_small : Z_min < Z₀
  · -- Fallback when δ₀ is not yet small enough for Z_min ≥ Z₀: interiorErrorBound ≥ 2.
    have hsub_win : interiorWindowSet b Q d w C₀ S N W ⊆ windowIndexSet S N W := fun k hk ↦
      (mem_longWindowSet_iff.mp
        (mem_nonrareLongWindowSet_iff.mp (mem_interiorWindowSet_iff.mp hk).1).1).1
    have hsum_all := (Finset.sum_le_sum_of_subset_of_nonneg hsub_win
      fun _ _ _ ↦ Nat.cast_nonneg _).trans (hN_fb N hN_fb' W hW_lo hWN)
    have herr_ge2 : 2 ≤ interiorErrorBound b Q d C₀ w δ₀ := by
      rw [interiorErrorBound_def]
      have hpow_ge : r_Z ^ Z₀ ≤ r_Z ^ Z_min :=
        pow_le_pow_of_le_one hrZ_pos.le hrZ_lt1.le hZ_small.le
      have hmax_ge : 2 / r_Z ^ Z₀ ≤
          max (512 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (8 : ℝ) ^ (σ / 2) /
            ((1 - r_D) * (1 - r_Z))) (2 / r_Z ^ Z₀) := le_max_right _ _
      have hrZ0_pos : 0 < r_Z ^ Z₀ := pow_pos hrZ_pos Z₀
      calc
        (2 : ℝ) = (2 / r_Z ^ Z₀) * r_Z ^ Z₀ := by field_simp [hrZ0_pos.ne']
        _ ≤ max (512 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (8 : ℝ) ^ (σ / 2) /
              ((1 - r_D) * (1 - r_Z))) (2 / r_Z ^ Z₀) * r_Z ^ Z_min :=
            mul_le_mul hmax_ge hpow_ge hrZ0_pos.le (by positivity)
    exact hsum_all.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)) (Nat.cast_nonneg W))
  · -- Main regime: Z₀ ≤ Z_min.
    have hZ₀_le_min : Z₀ ≤ Z_min := not_lt.mp hZ_small
    have hm1 : 1 ≤ m := hN_m N hN_m' W hW_lo hWN
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hL1 : 1 ≤ L := logScale_ge_of_pow_le hb (by simpa using hNb)
    have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hW1 : 1 ≤ W := by
      have : (1 : ℝ) ≤ (W : ℝ) :=
        (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hθ_pos.le).trans hW_lo
      exact_mod_cast this
    have hcan := fun k hk ↦ hN_can N hN_can' W hW1 hWN hδ k hk
    set IntWin := interiorWindowSet b Q d w C₀ S N W
    let Pairs : Finset (ℕ × BlockSegment) :=
      IntWin.biUnion (fun k ↦ (windowRetainedFinset b Q d w C₀ S N W k).map
        ⟨fun blk ↦ (k, blk), fun _ _ h ↦ (Prod.mk.inj h).2⟩)
    have hmem_Pairs : ∀ {pair : ℕ × BlockSegment}, pair ∈ Pairs ↔
        pair.1 ∈ IntWin ∧ pair.2 ∈ windowRetainedFinset b Q d w C₀ S N W pair.1 := by
      intro ⟨k, blk⟩
      dsimp only [Pairs]
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨k', hk', hmem⟩
        rcases Finset.mem_map.mp hmem with ⟨blk', hblk', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hk', hblk'⟩
      · rintro ⟨hk, hblk⟩
        exact ⟨k, hk, Finset.mem_map.mpr ⟨blk, hblk, rfl⟩⟩
    have hcover_total :
        ∑ k ∈ IntWin, (windowSpan S k m : ℝ) ≤
          16 * ∑ pair ∈ Pairs, (wordSpan pair.2.word : ℝ) := by
      have hsum_le : ∑ k ∈ IntWin, (windowSpan S k m : ℝ) ≤
          ∑ k ∈ IntWin,
            16 * ∑ blk ∈ windowRetainedFinset b Q d w C₀ S N W k, (wordSpan blk.word : ℝ) :=
        Finset.sum_le_sum fun k hk ↦ (hcan k hk).2.2.2.2.2.2.2.1
      rw [← Finset.mul_sum] at hsum_le
      refine hsum_le.trans_eq (congrArg (16 * ·) ?_)
      have hdisj : (IntWin : Set ℕ).PairwiseDisjoint
          (fun k ↦ (windowRetainedFinset b Q d w C₀ S N W k).map
            ⟨fun blk ↦ (k, blk), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := fun k₁ _ k₂ _ hne ↦
        Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp hx₂ with ⟨_, _, h2⟩
          exact hne (Prod.mk.inj h2).1.symm
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_map]
      rfl
    -- Partition Pairs by cell into low-frequency and high-frequency cells.
    let cellFn := pairCell b Q d w C₀ S N W
    let endFn := pairEndPt b Q d w C₀ S N W
    let RealizedCells : Finset (List ℕ × ℕ × ℕ) := Pairs.image cellFn
    let cellPairs : List ℕ × ℕ × ℕ → Finset (ℕ × BlockSegment) :=
      fun c ↦ Pairs.filter (fun pair ↦ cellFn pair = c)
    let cellEndPts : List ℕ × ℕ × ℕ → Finset ℕ := fun c ↦ (cellPairs c).image endFn
    let lowCells := RealizedCells.filter (fun c ↦ ((cellEndPts c).card : ℝ) < (W : ℝ) ^ (1 / 2 : ℝ))
    let highCells :=
      RealizedCells.filter (fun c ↦ ¬ (((cellEndPts c).card : ℝ) < (W : ℝ) ^ (1 / 2 : ℝ)))
    have hsplit_cells :
        ∑ pair ∈ Pairs, (wordSpan pair.2.word : ℝ) =
          (∑ c ∈ lowCells, ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ)) +
            ∑ c ∈ highCells, ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ) := by
      have hbi : Pairs = RealizedCells.biUnion cellPairs := by
        refine Finset.ext fun pair ↦ ⟨fun hp ↦ Finset.mem_biUnion.mpr
          ⟨cellFn pair, Finset.mem_image_of_mem _ hp, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩,
          fun h ↦ ?_⟩
        rcases Finset.mem_biUnion.mp h with ⟨_, _, hp⟩
        exact (Finset.mem_filter.mp hp).1
      have hdisj : (RealizedCells : Set _).PairwiseDisjoint cellPairs := fun c₁ _ c₂ _ hne ↦
        Finset.disjoint_left.mpr fun pair hp₁ hp₂ ↦
          hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      conv_lhs => rw [hbi, Finset.sum_biUnion hdisj]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hPair_sub : ∀ {Sub : Finset (ℕ × BlockSegment)}, Sub ⊆ Pairs →
        (Sub.card : ℝ) ≤ 2 * (m : ℝ) * ((Sub.image endFn).card : ℝ) := fun {Sub} hsub ↦
      card_subPairs_le_mul_endPts hS_inf hm1 fun pair hp ↦ by
        obtain ⟨hk, hblk⟩ := hmem_Pairs.mp (hsub hp)
        have hb_spec := (hcan pair.1 hk).2.2.2.2.2.2.2.2 pair.2 hblk
        exact ⟨hb_spec.1, hb_spec.2.2.1⟩
    -- 1. Low-frequency cells bound: ≤ (ε / 16) * m * W.
    have hlow_bound :
        ∑ c ∈ lowCells, ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ) ≤
          (ε / 16) * (m : ℝ) * (W : ℝ) := by
      let P_words := positiveWords m (C₁ * (L : ℝ))
      let Z_vals := (Finset.range (Nat.floor (C_ell * (L : ℝ)) + 1)).image (2 ^ ·)
      have hlow_sub : lowCells ⊆ P_words ×ˢ (Finset.Icc 1 m ×ˢ Z_vals) := fun c hc ↦ by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hc).1 with ⟨pair, hp, rfl⟩
        obtain ⟨hk, hblk⟩ := hmem_Pairs.mp hp
        have hc_k := hcan pair.1 hk
        have hb_spec := hc_k.2.2.2.2.2.2.2.2 pair.2 hblk
        rcases hc_k.2.2.2.2.2.1 with ⟨e, he_lt, he_eq⟩
        dsimp only [cellFn]; rw [pairCell_def]
        exact Finset.mem_product.mpr ⟨hc_k.1, Finset.mem_product.mpr ⟨hb_spec.2.1,
          Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he_lt, he_eq.symm⟩⟩⟩
      have hm_le_ρL : (m : ℝ) ≤ ρ₀ * (L : ℝ) := by
        have hfl : (m : ℝ) ≤ (L : ℝ) * Real.sqrt (windowDensity S N W) := by
          dsimp only [m, L]; rw [windowWordLen_def]
          exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
        exact hfl.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ)
          (Nat.cast_nonneg L)).trans_eq (mul_comm _ _))
      have hm_le_L : (m : ℝ) ≤ (L : ℝ) :=
        hm_le_ρL.trans (mul_le_of_le_one_left (Nat.cast_nonneg L)
          (hρ_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)))
      have hP_card : (P_words.card : ℝ) ≤ wordCountConst b C₁ ρ₀ * (N : ℝ) ^ ε_p :=
        card_positiveWords_le hb hC₁_pos hρ_pos hρ_le hN2 hm_le_ρL
      have hZ_card : (Z_vals.card : ℝ) ≤ (C_ell + 1) * (L : ℝ) := by
        have h1 : Z_vals.card ≤ Nat.floor (C_ell * (L : ℝ)) + 1 :=
          Finset.card_image_le.trans_eq (Finset.card_range _)
        have h2 : (Nat.floor (C_ell * (L : ℝ)) : ℝ) ≤ C_ell * (L : ℝ) :=
          Nat.floor_le (by positivity)
        have h1R : (Z_vals.card : ℝ) ≤ (Nat.floor (C_ell * (L : ℝ)) : ℝ) + 1 := by
          exact_mod_cast h1
        linarith only [h1R, h2, hL1R]
      have hlow_card :
          (lowCells.card : ℝ) ≤
            wordCountConst b C₁ ρ₀ * (C_ell + 1) * (L : ℝ) * (N : ℝ) ^ ε_p * (m : ℝ) := by
        have hc1 : (lowCells.card : ℝ) ≤
            (P_words.card : ℝ) * ((m : ℝ) * (Z_vals.card : ℝ)) := by
          have hn : lowCells.card ≤ P_words.card * (m * Z_vals.card) := by
            simpa only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] using
              Finset.card_le_card hlow_sub
          exact_mod_cast hn
        have hprod : (P_words.card : ℝ) * ((m : ℝ) * (Z_vals.card : ℝ)) ≤
            (wordCountConst b C₁ ρ₀ * (N : ℝ) ^ ε_p) * ((m : ℝ) * ((C_ell + 1) * (L : ℝ))) :=
          mul_le_mul hP_card (mul_le_mul_of_nonneg_left hZ_card (Nat.cast_nonneg m))
            (by positivity) (by
              have := one_le_wordCountConst hb hC₁_pos hρ_pos hρ_le
              positivity)
        exact (hc1.trans hprod).trans_eq (by ring)
      have hcell_sum_le : ∀ c ∈ lowCells,
          ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ) ≤
            8 * C_ell * (L : ℝ) ^ 2 * (W : ℝ) ^ (1 / 2 : ℝ) := fun c hc ↦ by
        have hlt_W : ((cellEndPts c).card : ℝ) ≤ (W : ℝ) ^ (1 / 2 : ℝ) :=
          (Finset.mem_filter.mp hc).2.le
        have hcp_card : ((cellPairs c).card : ℝ) ≤ 2 * (L : ℝ) * (W : ℝ) ^ (1 / 2 : ℝ) :=
          (hPair_sub (Finset.filter_subset _ _)).trans <|
            (mul_le_mul_of_nonneg_left hlt_W (by positivity)).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm_le_L (by norm_num)) (by positivity))
        have hspan_each : ∀ pair ∈ cellPairs c,
            (wordSpan pair.2.word : ℝ) ≤ 4 * C_ell * (L : ℝ) := fun pair hp ↦ by
          obtain ⟨hk, hblk⟩ := hmem_Pairs.mp (Finset.mem_filter.mp hp).1
          have hc_k := hcan pair.1 hk
          have h4 := (hc_k.2.2.2.2.2.2.2.2 pair.2 hblk).2.2.2.2.2.2.1
          have h4R : (wordSpan pair.2.word : ℝ) ≤
              4 * (blockScale b (clearedDenBand b Q d w C₀ S N W
                (windowPrefix d b S N W pair.1)) : ℝ) := by exact_mod_cast h4
          have hbsc := hc_k.2.2.2.1
          linarith only [h4R, hbsc]
        calc
          ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ)
            ≤ ∑ _pair ∈ cellPairs c, (4 * C_ell * (L : ℝ)) := Finset.sum_le_sum hspan_each
          _ = ((cellPairs c).card : ℝ) * (4 * C_ell * (L : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (L : ℝ) * (W : ℝ) ^ (1 / 2 : ℝ)) * (4 * C_ell * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hcp_card (by positivity)
          _ = 8 * C_ell * (L : ℝ) ^ 2 * (W : ℝ) ^ (1 / 2 : ℝ) := by ring
      have hraw :
          ∑ c ∈ lowCells, ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ) ≤
            (K_low / 16) * (L : ℝ) ^ 3 * (N : ℝ) ^ ε_p * (W : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) := by
        calc
          ∑ c ∈ lowCells, ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ)
            ≤ ∑ _c ∈ lowCells, (8 * C_ell * (L : ℝ) ^ 2 * (W : ℝ) ^ (1 / 2 : ℝ)) :=
              Finset.sum_le_sum hcell_sum_le
          _ = (lowCells.card : ℝ) * (8 * C_ell * (L : ℝ) ^ 2 * (W : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (wordCountConst b C₁ ρ₀ * (C_ell + 1) * (L : ℝ) * (N : ℝ) ^ ε_p * (m : ℝ)) *
                (8 * C_ell * (L : ℝ) ^ 2 * (W : ℝ) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hlow_card (by positivity)
          _ = (K_low / 16) * (L : ℝ) ^ 3 * (N : ℝ) ^ ε_p * (W : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) := by
              dsimp [K_low]; ring
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hKL_le : (K_low / 16) * (L : ℝ) ^ 3 ≤ (ε / 16) * (N : ℝ) ^ (θ / 2 - ε_p) := by
        have hm_a := mul_le_mul_of_nonneg_left (hN_low N hN_lo) (by positivity : 0 ≤ ε / 16)
        have hs_eq : (ε / 16) * ((K_low / ε) * (L : ℝ) ^ 3) = (K_low / 16) * (L : ℝ) ^ 3 := by
          field_simp [hε_pos.ne']
        linarith only [hm_a, hs_eq]
      have hWhalf_lo : (N : ℝ) ^ (θ / 2) ≤ (W : ℝ) ^ (1 / 2 : ℝ) := by
        have hrw : (N : ℝ) ^ (θ / 2) = ((N : ℝ) ^ θ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
        exact hrw ▸ Real.rpow_le_rpow (by positivity) hW_lo (by norm_num)
      have hW_sq_half : (W : ℝ) ^ (1 / 2 : ℝ) * (W : ℝ) ^ (1 / 2 : ℝ) = (W : ℝ) := by
        rw [← Real.rpow_add (by exact_mod_cast hW1 : (0 : ℝ) < (W : ℝ))]; norm_num
      have hfactor_W :
          (K_low / 16) * (L : ℝ) ^ 3 * (N : ℝ) ^ ε_p * (W : ℝ) ^ (1 / 2 : ℝ) ≤
            (ε / 16) * (W : ℝ) := by
        calc
          (K_low / 16) * (L : ℝ) ^ 3 * (N : ℝ) ^ ε_p * (W : ℝ) ^ (1 / 2 : ℝ)
            ≤ ((ε / 16) * (N : ℝ) ^ (θ / 2 - ε_p)) * (N : ℝ) ^ ε_p * (W : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hKL_le (Real.rpow_nonneg hN_pos.le _)) (by positivity)
          _ = (ε / 16) * (((N : ℝ) ^ (θ / 2 - ε_p) * (N : ℝ) ^ ε_p) * (W : ℝ) ^ (1 / 2 : ℝ)) := by
              ring
          _ = (ε / 16) * ((N : ℝ) ^ (θ / 2) * (W : ℝ) ^ (1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hN_pos, sub_add_cancel]
          _ ≤ (ε / 16) * ((W : ℝ) ^ (1 / 2 : ℝ) * (W : ℝ) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hWhalf_lo (by positivity)) (by positivity)
          _ = (ε / 16) * (W : ℝ) := by rw [hW_sq_half]
      exact hraw.trans
        ((mul_le_mul_of_nonneg_right hfactor_W (Nat.cast_nonneg m)).trans_eq (by ring))
    -- 2. High-frequency cells bound via coalescence, Vandermonde fibres, and geometric sums.
    let hfPairs := highCells.biUnion cellPairs
    have hhf_sum_eq :
        ∑ c ∈ highCells, ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ) =
          ∑ pair ∈ hfPairs, (wordSpan pair.2.word : ℝ) := by
      have hdisj : (highCells : Set _).PairwiseDisjoint cellPairs := fun c₁ _ c₂ _ hne ↦
        Finset.disjoint_left.mpr fun pair hp₁ hp₂ ↦
          hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      exact (Finset.sum_biUnion hdisj).symm
    have hhf_sub_Pairs : hfPairs ⊆ Pairs := fun pair hp ↦ by
      rcases Finset.mem_biUnion.mp hp with ⟨c, _, hpc⟩
      exact (Finset.mem_filter.mp hpc).1
    -- Word constancy within each cell:
    have hcell_word_eq : ∀ {p₁ p₂ : ℕ × BlockSegment},
        p₁ ∈ Pairs → p₂ ∈ Pairs → cellFn p₁ = cellFn p₂ → p₁.2.word = p₂.2.word := by
      intro p₁ p₂ hp₁ hp₂ hceq
      obtain ⟨hk₁, hb₁⟩ := hmem_Pairs.mp hp₁
      obtain ⟨hk₂, hb₂⟩ := hmem_Pairs.mp hp₂
      rcases (hcan p₁.1 hk₁).2.2.2.2.2.2.2.2 p₁.2 hb₁ with
        ⟨_, _, _, ⟨bp₁, hbp₁_mem, hbp₁_w, hbp₁_e⟩, _⟩
      rcases (hcan p₂.1 hk₂).2.2.2.2.2.2.2.2 p₂.2 hb₂ with
        ⟨_, _, _, ⟨bp₂, hbp₂_mem, hbp₂_w, hbp₂_e⟩, _⟩
      dsimp only [cellFn] at hceq
      rw [pairCell_def, pairCell_def] at hceq
      have hp_eq : windowPrefix d b S N W p₁.1 = windowPrefix d b S N W p₂.1 :=
        congrArg Prod.fst hceq
      have he_eq : p₁.2.endIdx = p₂.2.endIdx := congrArg (Prod.fst ∘ Prod.snd) hceq
      rw [hp_eq] at hbp₁_mem
      have hbp_eq := eq_of_mem_greedyBlocks_of_endIdx_eq hbp₁_mem hbp₂_mem
        (hbp₁_e.trans (he_eq.trans hbp₂_e.symm))
      rw [← hbp₁_w, ← hbp₂_w, hbp_eq]
    let bandWord : ℕ × BlockSegment → ℕ × ℕ × List ℕ := fun pair ↦
      (clearedDenBand b Q d w C₀ S N W (windowPrefix d b S N W pair.1),
        windowZBand b Q d w C₀ S N W pair.1, pair.2.word)
    have hdisp_W : windowDispConst b Q w d * (L : ℝ) ^ 2 ≤ (W : ℝ) :=
      (hN_dispW N hN_dW).trans hW_lo
    have h2d_W : ((2 * d : ℕ) : ℝ) ≤ (W : ℝ) ^ (1 / 2 : ℝ) := by
      by_cases hd0 : 2 * d = 0
      · omega
      · have hbase_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
        have hN_ge : ((2 * d : ℕ) : ℝ) ^ (2 / θ) ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hN_2d')
        have hr := Real.rpow_le_rpow (by positivity) hN_ge (by positivity : 0 ≤ θ / 2)
        rw [← Real.rpow_mul hbase_pos.le, show (2 / θ) * (θ / 2) = 1 by field_simp [hθ_pos.ne'],
          Real.rpow_one] at hr
        have hW_half : (N : ℝ) ^ (θ / 2) ≤ (W : ℝ) ^ (1 / 2 : ℝ) := by
          have hrw : (N : ℝ) ^ (θ / 2) = ((N : ℝ) ^ θ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg N)]; congr 1; ring
          exact hrw ▸ Real.rpow_le_rpow (by positivity) hW_lo (by norm_num)
        exact hr.trans hW_half
    -- Helper: every highCell c has full coalescence hypothesis package.
    have hhigh_cell_spec : ∀ c ∈ highCells, ∀ pair₀ ∈ cellPairs c,
        let D := clearedDenBand b Q d w C₀ S N W c.1
        let B := pair₀.2.word
        let C_c := cellCarryGraph b Q d w C₀ S N W c.1 c.2.1
        1 ≤ D ∧ 3 * blockScale b D ≤ wordSpan B ∧ C_c.natDegree ≤ d ∧
          (∃ T_p : ℤ, 1 ≤ T_p ∧ T_p ≤ (W : ℤ) ^ s ∧ (T_p : ℚ) • C_c ∈ Polynomial.intValuedInt) ∧
          (∃ μ_s : ℚ, D ≤ μ_s.den ∧ μ_s.den < 2 * D ∧ Nat.Coprime μ_s.den b ∧
            topState A d C_c = stateWalk b μ_s B ∧ IsInteriorState b (topState A d C_c)) ∧
          (W : ℝ) ^ (1 / 2 : ℝ) ≤ ((cellEndPts c).card : ℝ) ∧
          ∀ x ∈ cellEndPts c,
            (N : ℝ) ≤ (x : ℝ) ∧
            (x : ℝ) ≤ (N + W : ℝ) + windowDispConst b Q w d * (L : ℝ) ^ 2 ∧
            x ≤ 3 * N ∧
            carrySeq b Q w S x = Rat.cast (C_c.eval (x : ℚ)) ∧
            ∃ k_x u_x : ℕ, x = supportEnum S k_x ∧
              IsInteriorWalk b (topState A d C_c) (windowWord S k_x u_x) ∧
              interiorContReq d L ≤ (wordSpan (windowWord S k_x u_x) : ℝ) := by
      intro c hc pair₀ hp₀
      have hc_ge : (W : ℝ) ^ (1 / 2 : ℝ) ≤ ((cellEndPts c).card : ℝ) :=
        not_lt.mp (Finset.mem_filter.mp hc).2
      obtain ⟨hp₀_Pairs, hp₀_cell⟩ := Finset.mem_filter.mp hp₀
      obtain ⟨hk₀, hb₀⟩ := hmem_Pairs.mp hp₀_Pairs
      have hc_k₀ := hcan pair₀.1 hk₀
      have hb_s₀ := hc_k₀.2.2.2.2.2.2.2.2 pair₀.2 hb₀
      dsimp only [cellFn] at hp₀_cell; rw [pairCell_def] at hp₀_cell
      have hp_eq₀ : windowPrefix d b S N W pair₀.1 = c.1 := congrArg Prod.fst hp₀_cell
      have he_eq₀ : pair₀.2.endIdx = c.2.1 := congrArg (Prod.fst ∘ Prod.snd) hp₀_cell
      rw [hp_eq₀] at hc_k₀ hb_s₀
      rw [he_eq₀] at hb_s₀
      refine ⟨hc_k₀.2.1, hb_s₀.2.2.2.2.2.1, hb_s₀.2.2.2.2.2.2.2.1,
        hb_s₀.2.2.2.2.2.2.2.2.1, hb_s₀.2.2.2.2.2.2.2.2.2.1, hc_ge, fun x hx ↦ ?_⟩
      rcases Finset.mem_image.mp hx with ⟨pair, hp_c, rfl⟩
      obtain ⟨hp_Pairs, hp_cell⟩ := Finset.mem_filter.mp hp_c
      obtain ⟨hk, hb_mem⟩ := hmem_Pairs.mp hp_Pairs
      have hb_s := (hcan pair.1 hk).2.2.2.2.2.2.2.2 pair.2 hb_mem
      dsimp only [cellFn] at hp_cell; rw [pairCell_def] at hp_cell
      have hp_eq : windowPrefix d b S N W pair.1 = c.1 := congrArg Prod.fst hp_cell
      have he_eq : pair.2.endIdx = c.2.1 := congrArg (Prod.fst ∘ Prod.snd) hp_cell
      rw [hp_eq, he_eq] at hb_s
      exact hb_s.2.2.2.2.2.2.2.2.2.2
    -- Single (D, Z, B) bound:
    let DZB_set := hfPairs.image bandWord
    let hfDZB : ℕ × ℕ × List ℕ → Finset (ℕ × BlockSegment) :=
      fun dzb ↦ hfPairs.filter (fun pair ↦ bandWord pair = dzb)
    have hDZB_bound : ∀ dzb ∈ DZB_set,
        ∑ pair ∈ hfDZB dzb, (wordSpan pair.2.word : ℝ) ≤
          32 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (m : ℝ) * (W : ℝ) *
            (blockScale b dzb.1 : ℝ) * (dzb.1 : ℝ) ^ (-σ) := by
      intro ⟨D, Z, B⟩ hdzb
      rcases Finset.mem_image.mp hdzb with ⟨pair₀, hp₀_hf, hbw₀⟩
      rcases Finset.mem_biUnion.mp hp₀_hf with ⟨c₀, hc₀_high, hp₀_c₀⟩
      have hbw₀_D : clearedDenBand b Q d w C₀ S N W c₀.1 = D := by
        have hcel₀ := (Finset.mem_filter.mp hp₀_c₀).2
        dsimp only [cellFn] at hcel₀; rw [pairCell_def] at hcel₀
        have hp_eq : windowPrefix d b S N W pair₀.1 = c₀.1 := congrArg Prod.fst hcel₀
        rw [← hp_eq]; exact congrArg Prod.fst hbw₀
      have hbw₀_B : pair₀.2.word = B := congrArg (Prod.snd ∘ Prod.snd) hbw₀
      have hspec₀ := hhigh_cell_spec c₀ hc₀_high pair₀ hp₀_c₀
      dsimp only at hspec₀
      rw [hbw₀_D, hbw₀_B] at hspec₀
      set C₀_graph := cellCarryGraph b Q d w C₀ S N W c₀.1 c₀.2.1
      obtain ⟨hD1, hB3, hC₀_deg, hC₀_T, hμ_exist, hc₀_card, hc₀_pts⟩ := hspec₀
      let E_dzb := (hfDZB (D, Z, B)).image endFn
      have hc₀_sub_E : cellEndPts c₀ ⊆ E_dzb := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨pair, hp_c₀, rfl⟩
        refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · exact Finset.mem_biUnion.mpr ⟨c₀, hc₀_high, hp_c₀⟩
        · have hce : cellFn pair = cellFn pair₀ :=
            (Finset.mem_filter.mp hp_c₀).2.trans (Finset.mem_filter.mp hp₀_c₀).2.symm
          have hw_eq := hcell_word_eq (Finset.mem_filter.mp hp_c₀).1
            (Finset.mem_filter.mp hp₀_c₀).1 hce
          dsimp only [cellFn] at hce; rw [pairCell_def, pairCell_def] at hce
          have hp_eq : windowPrefix d b S N W pair.1 = windowPrefix d b S N W pair₀.1 :=
            congrArg Prod.fst hce
          have hz_eq : windowZBand b Q d w C₀ S N W pair.1 =
              windowZBand b Q d w C₀ S N W pair₀.1 := congrArg (Prod.snd ∘ Prod.snd) hce
          dsimp [bandWord]; rw [hp_eq, hz_eq, hw_eq]; exact hbw₀
      have hE_ge_Whalf : (W : ℝ) ^ (1 / 2 : ℝ) ≤ (E_dzb.card : ℝ) :=
        hc₀_card.trans (by exact_mod_cast Finset.card_le_card hc₀_sub_E)
      have hE_mem : ∀ x ∈ E_dzb, (N : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (N : ℝ) + 2 * (W : ℝ) ∧
          ∃ R_x : ℤ, C₀_graph.eval (x : ℚ) = (R_x : ℚ) := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨pair, hp_dzb, rfl⟩
        obtain ⟨hp_hf, hbw⟩ := Finset.mem_filter.mp hp_dzb
        rcases Finset.mem_biUnion.mp hp_hf with ⟨c, hc_high, hp_c⟩
        have hspec_c := hhigh_cell_spec c hc_high pair hp_c
        dsimp only at hspec_c
        have hcel := (Finset.mem_filter.mp hp_c).2
        dsimp only [cellFn] at hcel; rw [pairCell_def] at hcel
        have hp_eq_c : windowPrefix d b S N W pair.1 = c.1 := congrArg Prod.fst hcel
        have hD_c : clearedDenBand b Q d w C₀ S N W c.1 = D := by
          rw [← hp_eq_c]; exact congrArg Prod.fst hbw
        have hB_c : pair.2.word = B := congrArg (Prod.snd ∘ Prod.snd) hbw
        rw [hD_c, hB_c] at hspec_c
        have hcoal_eq : cellCarryGraph b Q d w C₀ S N W c.1 c.2.1 = C₀_graph :=
          hN_coal N hN_coal' W hW_lo hWN hD1 hB3 hspec_c.2.2.1 hspec_c.2.2.2.1
            hspec_c.2.2.2.2.1 hspec_c.2.2.2.2.2.1 hspec_c.2.2.2.2.2.2
            hC₀_deg hC₀_T hμ_exist hc₀_card hc₀_pts
        have hx_pt := hspec_c.2.2.2.2.2.2 (endFn pair) (Finset.mem_image_of_mem _ hp_c)
        rw [hcoal_eq] at hx_pt
        have hx_N_star : N_star ≤ endFn pair := by
          have : N ≤ endFn pair := Nat.cast_le.mp hx_pt.1
          omega
        rcases carrySeq_mem_int hb hw_int hQ_full hser hdvd_star hx_N_star with ⟨R_x, hRx⟩
        have heval_int : C₀_graph.eval ((endFn pair : ℕ) : ℚ) = (R_x : ℚ) := by
          have h1 : (Rat.cast (C₀_graph.eval ((endFn pair : ℕ) : ℚ)) : ℝ) = ((R_x : ℚ) : ℝ) := by
            rw [← hx_pt.2.2.2.1, ← hRx]; norm_cast
          exact Rat.cast_injective h1
        refine ⟨hx_pt.1, ?_, R_x, heval_int⟩
        linarith only [hx_pt.2.1, hdisp_W]
      have hsub_card :
          ((hfDZB (D, Z, B)).card : ℝ) ≤ 2 * (m : ℝ) * (E_dzb.card : ℝ) :=
        hPair_sub ((Finset.filter_subset _ _).trans hhf_sub_Pairs)
      have hspan_B : ∀ pair ∈ hfDZB (D, Z, B),
          (wordSpan pair.2.word : ℝ) ≤ 4 * (blockScale b D : ℝ) := fun pair hp ↦ by
        obtain ⟨hp_hf, hbw⟩ := Finset.mem_filter.mp hp
        obtain ⟨hk, hb_m⟩ := hmem_Pairs.mp (hhf_sub_Pairs hp_hf)
        have h4 := ((hcan pair.1 hk).2.2.2.2.2.2.2.2 pair.2 hb_m).2.2.2.2.2.2.1
        have hD_eq : clearedDenBand b Q d w C₀ S N W (windowPrefix d b S N W pair.1) = D :=
          congrArg Prod.fst hbw
        rw [hD_eq] at h4
        exact_mod_cast h4
      exact hfDZB_sum_le hb hd hA_pos hD1 hC₀_deg hμ_exist h2d_W hE_ge_Whalf hE_mem
        hsub_card hspan_B
    -- Sum over B ∈ retainedBlockWordSet b D Z, then dyadic D, then Z ≥ Z_min:
    let bandDZ : ℕ × BlockSegment → ℕ × ℕ := fun pair ↦
      (clearedDenBand b Q d w C₀ S N W (windowPrefix d b S N W pair.1),
        windowZBand b Q d w C₀ S N W pair.1)
    let DZ_set := hfPairs.image bandDZ
    have hhf_DZB_split :
        ∑ pair ∈ hfPairs, (wordSpan pair.2.word : ℝ) =
          ∑ dzb ∈ DZB_set, ∑ pair ∈ hfDZB dzb, (wordSpan pair.2.word : ℝ) := by
      have hbi : hfPairs = DZB_set.biUnion hfDZB := by
        refine Finset.ext fun pair ↦ ⟨fun hp ↦ Finset.mem_biUnion.mpr
          ⟨bandWord pair, Finset.mem_image_of_mem _ hp, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩,
          fun h ↦ ?_⟩
        rcases Finset.mem_biUnion.mp h with ⟨_, _, hp⟩
        exact (Finset.mem_filter.mp hp).1
      have hdisj : (DZB_set : Set _).PairwiseDisjoint hfDZB := fun x _ y _ hne ↦
        Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      conv_lhs => rw [hbi, Finset.sum_biUnion hdisj]
    let wordsOfDZ : ℕ × ℕ → Finset (ℕ × ℕ × List ℕ) :=
      fun dz ↦ DZB_set.filter (fun dzb ↦ (dzb.1, dzb.2.1) = dz)
    have hDZB_by_DZ :
        ∑ dzb ∈ DZB_set, ∑ pair ∈ hfDZB dzb, (wordSpan pair.2.word : ℝ) =
          ∑ dz ∈ DZ_set, ∑ dzb ∈ wordsOfDZ dz, ∑ pair ∈ hfDZB dzb, (wordSpan pair.2.word : ℝ) := by
      have himg_eq : DZ_set = DZB_set.image (fun dzb ↦ (dzb.1, dzb.2.1)) := by
        ext ⟨D, Z⟩
        simp only [DZ_set, DZB_set, Finset.mem_image]
        constructor
        · rintro ⟨pair, hp, hbdz⟩
          exact ⟨bandWord pair, ⟨pair, hp, rfl⟩,
            Prod.ext (congrArg Prod.fst hbdz) (congrArg Prod.snd hbdz)⟩
        · rintro ⟨dzb, ⟨pair, hp, rfl⟩, hdz⟩
          exact ⟨pair, hp, hdz⟩
      have hbi : DZB_set = DZ_set.biUnion wordsOfDZ := by
        ext dzb
        rw [Finset.mem_biUnion]
        refine ⟨fun hdzb ↦ ⟨(dzb.1, dzb.2.1), ?_, Finset.mem_filter.mpr ⟨hdzb, rfl⟩⟩,
          fun ⟨_, _, h⟩ ↦ (Finset.mem_filter.mp h).1⟩
        rw [himg_eq]; exact Finset.mem_image_of_mem _ hdzb
      have hdisj : (DZ_set : Set _).PairwiseDisjoint wordsOfDZ := fun x _ y _ hne ↦
        Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      conv_lhs => rw [hbi, Finset.sum_biUnion hdisj]
    have hDZ_props : ∀ dz ∈ DZ_set,
        1 ≤ dz.1 ∧ (∃ u : ℕ, dz.1 = 2 ^ u) ∧ Z_min ≤ dz.2 ∧ (b : ℝ) ^ dz.2 ≤ 4 * (dz.1 : ℝ) := by
      intro ⟨D, Z⟩ hdz
      rcases Finset.mem_image.mp hdz with ⟨pair, hp_hf, hbdz⟩
      obtain ⟨hk, _⟩ := hmem_Pairs.mp (hhf_sub_Pairs hp_hf)
      have hc_k := hcan pair.1 hk
      have hD_eq :
          clearedDenBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W
              (windowPrefix d b S N W pair.1) = D :=
        congrArg Prod.fst hbdz
      have hZ_eq : windowZBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W pair.1 = Z :=
        congrArg Prod.snd hbdz
      have hc₁ : 1 ≤ clearedDenBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W
          (windowPrefix d b S N W pair.1) := hc_k.2.1
      have hc₂ : ∃ u : ℕ, clearedDenBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W
          (windowPrefix d b S N W pair.1) = 2 ^ u := hc_k.2.2.1
      have hc₃ : Z_min ≤ windowZBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W pair.1 :=
        hc_k.2.2.2.2.1
      have hc₄ : (b : ℝ) ^ windowZBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W pair.1 ≤
          4 * (clearedDenBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W
            (windowPrefix d b S N W pair.1) : ℝ) := hc_k.2.2.2.2.2.2.1
      exact ⟨hD_eq ▸ hc₁, hD_eq ▸ hc₂, hZ_eq ▸ hc₃, hD_eq ▸ hZ_eq ▸ hc₄⟩
    have hDZ_sum_bound : ∀ dz ∈ DZ_set,
        ∑ dzb ∈ wordsOfDZ dz, ∑ pair ∈ hfDZB dzb, (wordSpan pair.2.word : ℝ) ≤
          32 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (m : ℝ) * (W : ℝ) * (dz.1 : ℝ) ^ (-σ / 2) := by
      intro ⟨D, Z⟩ hdz
      obtain ⟨hD1, _, hZ_ge_min, hbZ⟩ := hDZ_props (D, Z) hdz
      have hZ_ge_Z₀ : Z₀ ≤ Z := hZ₀_le_min.trans hZ_ge_min
      have hwords_card :
          ((wordsOfDZ (D, Z)).card : ℝ) ≤ ((retainedBlockWordSet b D Z).card : ℝ) := by
        have hinj_B :
            Set.InjOn (fun dzb : ℕ × ℕ × List ℕ ↦ dzb.2.2) (wordsOfDZ (D, Z) : Set _) :=
          fun ⟨D₁, Z₁, B₁⟩ h₁ ⟨D₂, Z₂, B₂⟩ h₂ heq ↦ by
            have e1 := (Finset.mem_filter.mp h₁).2
            have e2 := (Finset.mem_filter.mp h₂).2
            dsimp only at e1 e2 heq
            rcases Prod.mk.inj e1 with ⟨rfl, rfl⟩
            rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩
            rw [heq]
        have hmaps_B : ∀ dzb ∈ wordsOfDZ (D, Z), dzb.2.2 ∈ retainedBlockWordSet b D Z := by
          intro ⟨D', Z', B'⟩ hmem
          obtain ⟨hmem_DZB, heq_dz⟩ := Finset.mem_filter.mp hmem
          obtain ⟨hD'_eq, hZ'_eq⟩ := Prod.mk.inj heq_dz
          dsimp only at hD'_eq hZ'_eq
          rcases Finset.mem_image.mp hmem_DZB with ⟨pair, hp_hf, hbw⟩
          obtain ⟨hk, hb_m⟩ := hmem_Pairs.mp (hhf_sub_Pairs hp_hf)
          have hw_in :
              pair.2.word ∈
                retainedBlockWordSet b
                  (clearedDenBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W
                    (windowPrefix d b S N W pair.1))
                  (windowZBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W pair.1) :=
            ((hcan pair.1 hk).2.2.2.2.2.2.2.2 pair.2 hb_m).2.2.2.2.1
          have hD_e :
              clearedDenBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W
                (windowPrefix d b S N W pair.1) = D :=
            (congrArg Prod.fst hbw).trans hD'_eq
          have hZ_e :
              windowZBand b (Nat.radicalCoprimePart b Q_full) d w C₀ S N W pair.1 = Z :=
            (congrArg (Prod.fst ∘ Prod.snd) hbw).trans hZ'_eq
          have hB_e : pair.2.word = B' := congrArg (Prod.snd ∘ Prod.snd) hbw
          rwa [hD_e, hZ_e, hB_e] at hw_in
        exact_mod_cast
          Finset.card_le_card_of_injOn (fun dzb : ℕ × ℕ × List ℕ ↦ dzb.2.2) hmaps_B hinj_B
      have hent_blk := card_retainedBlockWordSet_mul_blockScale_le_explicit hb
        (sixteen_le_hfBandThreshold b d) hZ_ge_Z₀ hD1 hbZ
      have htau_le : blockEntropyExp b Z₀ - σ ≤ -σ / 2 := by
        have h := blockEntropyExp_hfBandThreshold_le hb hd
        change blockEntropyExp b Z₀ ≤ (1 : ℝ) / (2 * (s : ℝ)) at h
        have hhalf : (1 : ℝ) / (2 * (s : ℝ)) = σ / 2 := by dsimp [σ]; ring
        linarith only [h, hhalf]
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
      have hDrpow :
          ((wordsOfDZ (D, Z)).card : ℝ) * (blockScale b D : ℝ) * (D : ℝ) ^ (-σ) ≤
            (D : ℝ) ^ (-σ / 2) := by
        calc
          ((wordsOfDZ (D, Z)).card : ℝ) * (blockScale b D : ℝ) * (D : ℝ) ^ (-σ)
            ≤ ((retainedBlockWordSet b D Z).card : ℝ) * (blockScale b D : ℝ) * (D : ℝ) ^ (-σ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hwords_card (Nat.cast_nonneg _)) (by positivity)
          _ ≤ (D : ℝ) ^ blockEntropyExp b Z₀ * (D : ℝ) ^ (-σ) :=
              mul_le_mul_of_nonneg_right hent_blk (by positivity)
          _ = (D : ℝ) ^ (blockEntropyExp b Z₀ - σ) := by
              rw [← Real.rpow_add hD_pos, sub_eq_add_neg]
          _ ≤ (D : ℝ) ^ (-σ / 2) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD1) htau_le
      let K_mW : ℝ := 32 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (m : ℝ) * (W : ℝ)
      calc
        ∑ dzb ∈ wordsOfDZ (D, Z), ∑ pair ∈ hfDZB dzb, (wordSpan pair.2.word : ℝ)
          ≤ ∑ dzb ∈ wordsOfDZ (D, Z), (K_mW * (blockScale b D : ℝ) * (D : ℝ) ^ (-σ)) := by
            refine Finset.sum_le_sum fun dzb hdzb ↦ ?_
            obtain ⟨hmem_DZB, heq_dz⟩ := Finset.mem_filter.mp hdzb
            have hD_e : dzb.1 = D := congrArg Prod.fst heq_dz
            simpa only [hD_e, K_mW] using hDZB_bound dzb hmem_DZB
        _ = K_mW * (((wordsOfDZ (D, Z)).card : ℝ) * (blockScale b D : ℝ) * (D : ℝ) ^ (-σ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ K_mW * (D : ℝ) ^ (-σ / 2) :=
            mul_le_mul_of_nonneg_left hDrpow (by dsimp [K_mW]; positivity)
    -- Double geometric sum over D and Z:
    let Z_set := DZ_set.image Prod.snd
    let D_of_Z : ℕ → Finset ℕ := fun Z ↦ (DZ_set.filter (fun dz ↦ dz.2 = Z)).image Prod.fst
    have hDZ_sum_Z :
        ∑ dz ∈ DZ_set, (dz.1 : ℝ) ^ (-σ / 2) =
          ∑ Z ∈ Z_set, ∑ D ∈ D_of_Z Z, (D : ℝ) ^ (-σ / 2) := by
      let fibZ : ℕ → Finset (ℕ × ℕ) := fun Z ↦ DZ_set.filter (fun dz ↦ dz.2 = Z)
      have hbi : DZ_set = Z_set.biUnion fibZ := by
        ext dz
        rw [Finset.mem_biUnion]
        exact ⟨fun hdz ↦ ⟨dz.2, Finset.mem_image_of_mem _ hdz,
          Finset.mem_filter.mpr ⟨hdz, rfl⟩⟩, fun ⟨_, _, hp⟩ ↦ (Finset.mem_filter.mp hp).1⟩
      have hdisj : (Z_set : Set ℕ).PairwiseDisjoint fibZ := fun z₁ _ z₂ _ hne ↦
        Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      conv_lhs => rw [hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun Z _ ↦ ?_
      have hinj_fst : Set.InjOn Prod.fst (fibZ Z : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ heq ↦
        Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
      dsimp only [D_of_Z, fibZ]
      exact (Finset.sum_image (f := fun D : ℕ ↦ (D : ℝ) ^ (-σ / 2)) hinj_fst).symm
    have hZ_set_ge : ∀ Z ∈ Z_set, Z_min ≤ Z := fun Z hZ ↦ by
      rcases Finset.mem_image.mp hZ with ⟨dz, hdz, rfl⟩
      exact (hDZ_props dz hdz).2.2.1
    have hdouble_geom :
        ∑ dz ∈ DZ_set, (dz.1 : ℝ) ^ (-σ / 2) ≤
          ((8 : ℝ) ^ (σ / 2) / ((1 - r_D) * (1 - r_Z))) * r_Z ^ Z_min := by
      rw [hDZ_sum_Z]
      have hinner_D : ∀ Z ∈ Z_set,
          ∑ D ∈ D_of_Z Z, (D : ℝ) ^ (-σ / 2) ≤
            ((8 : ℝ) ^ (σ / 2) / (1 - r_D)) * r_Z ^ Z := fun Z hZ ↦ by
        have hZ16 : 16 ≤ Z :=
          (sixteen_le_hfBandThreshold b d).trans (hZ₀_le_min.trans (hZ_set_ge Z hZ))
        refine sum_dyadic_rpow_neg_le hb hd hZ16 fun D hD ↦ ?_
        rcases Finset.mem_image.mp hD with ⟨⟨D', Z'⟩, hfilt, rfl⟩
        obtain ⟨hdz_mem, rfl⟩ := Finset.mem_filter.mp hfilt
        obtain ⟨_, ⟨u, hu⟩, _, hbZ⟩ := hDZ_props (D', Z') hdz_mem
        exact ⟨u, hu, hbZ⟩
      have houter_Z := sum_pow_ge_le_div_one_sub hrZ_pos.le hrZ_lt1 hZ_set_ge
      calc
        ∑ Z ∈ Z_set, ∑ D ∈ D_of_Z Z, (D : ℝ) ^ (-σ / 2)
          ≤ ∑ Z ∈ Z_set, (((8 : ℝ) ^ (σ / 2) / (1 - r_D)) * r_Z ^ Z) :=
            Finset.sum_le_sum hinner_D
        _ = ((8 : ℝ) ^ (σ / 2) / (1 - r_D)) * ∑ Z ∈ Z_set, r_Z ^ Z :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((8 : ℝ) ^ (σ / 2) / (1 - r_D)) * (r_Z ^ Z_min / (1 - r_Z)) :=
            mul_le_mul_of_nonneg_left houter_Z (div_nonneg (by positivity) (sub_pos.mpr hrD_lt1).le)
        _ = ((8 : ℝ) ^ (σ / 2) / ((1 - r_D) * (1 - r_Z))) * r_Z ^ Z_min := by
            field_simp [(sub_pos.mpr hrD_lt1).ne', (sub_pos.mpr hrZ_lt1).ne']
    set C_hf : ℝ :=
      512 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (8 : ℝ) ^ (σ / 2) / ((1 - r_D) * (1 - r_Z))
    have hhf_bound :
        ∑ c ∈ highCells, ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ) ≤
          (C_hf / 16) * r_Z ^ Z_min * (m : ℝ) * (W : ℝ) := by
      rw [hhf_sum_eq, hhf_DZB_split, hDZB_by_DZ]
      let K_mW : ℝ := 32 * (d : ℝ) * ((A.natAbs : ℝ) ^ σ) * (m : ℝ) * (W : ℝ)
      calc
        ∑ dz ∈ DZ_set, ∑ dzb ∈ wordsOfDZ dz, ∑ pair ∈ hfDZB dzb, (wordSpan pair.2.word : ℝ)
          ≤ ∑ dz ∈ DZ_set, (K_mW * (dz.1 : ℝ) ^ (-σ / 2)) := Finset.sum_le_sum hDZ_sum_bound
        _ = K_mW * ∑ dz ∈ DZ_set, (dz.1 : ℝ) ^ (-σ / 2) := (Finset.mul_sum _ _ _).symm
        _ ≤ K_mW * (((8 : ℝ) ^ (σ / 2) / ((1 - r_D) * (1 - r_Z))) * r_Z ^ Z_min) :=
            mul_le_mul_of_nonneg_left hdouble_geom (by dsimp [K_mW]; positivity)
        _ = (C_hf / 16) * r_Z ^ Z_min * (m : ℝ) * (W : ℝ) := by dsimp [K_mW, C_hf]; ring
    have hChf_le_err : C_hf * r_Z ^ Z_min ≤ interiorErrorBound b Q d C₀ w δ₀ := by
      rw [interiorErrorBound_def]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hrZ_pos.le _)
    calc
      ∑ k ∈ IntWin, (windowSpan S k m : ℝ)
        ≤ 16 * ((∑ c ∈ lowCells, ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ)) +
            ∑ c ∈ highCells, ∑ pair ∈ cellPairs c, (wordSpan pair.2.word : ℝ)) := by
          rwa [← hsplit_cells]
      _ ≤ 16 * ((ε / 16) * (m : ℝ) * (W : ℝ) +
            (C_hf / 16) * r_Z ^ Z_min * (m : ℝ) * (W : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hlow_bound hhf_bound) (by norm_num)
      _ = (C_hf * r_Z ^ Z_min + ε) * (m : ℝ) * (W : ℝ) := by ring
      _ ≤ (interiorErrorBound b Q d C₀ w δ₀ + ε) * (m : ℝ) * (W : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)) (Nat.cast_nonneg W)

end Papers.arxiv_2606_24972
