module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Ho Lau, Taige Wang, "Periodic solution
   and its stability of a damped BBM equation posed on $\mathbb{T}$", arXiv:2607.23431,
   https://arxiv.org/abs/2607.23431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23431.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicSobolev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.Circle.Algebra
import TauCeti.Analysis.Sobolev.Circle.Lp

/-!
# Periodic Sobolev Banach Algebra, Fractional Embedding, and Asymmetric Products

Algebraic, embedding, and product estimates on the unit torus $\mathbb{T} = \mathbb{R}/\mathbb{Z}$
for the damped Benjamin–Bona–Mahony equation and its generalized power nonlinearity, proved under
standard Lean axioms.

## Main declarations

* `hPerOne`, `hPerMul`, `hPerAlgebraConst`, `hPerPow`, `hPerFinProd`: Banach-algebra product,
  powers, and finite products on `HPer ℓ` for $\ell > 1/2$.
* `hPerToL2`, `hPer_memLp_and_eLpNorm_le`: isometric $L^2(\mathbb{T})$ bridge and unconditional
  critical periodic fractional Sobolev embedding $H^{1/2 - 1/q}(\mathbb{T}) \hookrightarrow
  L^q(\mathbb{T})$ for all $q \ge 2$.
* `hPerMulRight`, `deriv_hPerMul`: asymmetric product $H^s \times H^t \to H^t$ for $s > 1/2$ and
  $0 \le t \le s$, together with the Leibniz product rule for $\ell \ge 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23431

open Complex Filter MeasureTheory Real Set Topology
open scoped ENNReal

/-! ### Section 1: $H^\ell$ Banach algebra for $\ell > 1/2$, powers, and finite products -/

section BanachAlgebra

/-- Constant unit function $1 \in H^\ell_{\mathrm{per}}(\mathbb{T})$. -/
def hPerOne {ℓ : ℝ} : HPer ℓ :=
  PeriodicSobolev.single (L := bbmScale) (s := ℓ) 0 1

@[simp, grind =] theorem coeff_hPerOne {ℓ : ℝ} (k : ℤ) :
    (hPerOne (ℓ := ℓ)).coeff k = if k = 0 then 1 else 0 := by
  rw [hPerOne, PeriodicSobolev.coeff_single]
  by_cases hk : k = 0 <;> simp [hk]

theorem norm_hPerOne {ℓ : ℝ} : ‖(hPerOne (ℓ := ℓ))‖ = 1 := by
  rw [hPerOne, HPer.norm_single]; simp

theorem hPerOne_isReal {ℓ : ℝ} : (hPerOne (ℓ := ℓ)).IsRealValued :=
  PeriodicSobolev.isRealValued_single_zero_one

/-- Explicit algebra constant $C_\ell \ge 1$ for the Banach-algebra product on `HPer ℓ`
($\ell > 1/2$). -/
def hPerAlgebraConst {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) : ℝ :=
  max (‖(hPer_equivCircleSobolev ℓ).symm.toContinuousLinearMap‖ *
    ‖TauCeti.CircleSobolev.convolution hℓ (ContinuousLinearMap.mul ℂ ℂ)‖ *
    ‖(hPer_equivCircleSobolev ℓ).toContinuousLinearMap‖ ^ 2) 1

theorem one_le_hPerAlgebraConst {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) : 1 ≤ hPerAlgebraConst hℓ :=
  le_max_right _ _

theorem hPerAlgebraConst_pos {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) : 0 < hPerAlgebraConst hℓ :=
  zero_lt_one.trans_le (one_le_hPerAlgebraConst hℓ)

private def hPerMulAux {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u v : HPer ℓ) : HPer ℓ :=
  (hPer_equivCircleSobolev ℓ).symm
    (TauCeti.CircleSobolev.convolution hℓ (ContinuousLinearMap.mul ℂ ℂ)
      (hPer_equivCircleSobolev ℓ u) (hPer_equivCircleSobolev ℓ v))

private theorem norm_hPerMulAux_le {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u v : HPer ℓ) :
    ‖hPerMulAux hℓ u v‖ ≤ hPerAlgebraConst hℓ * ‖u‖ * ‖v‖ := by
  let Φ := hPer_equivCircleSobolev ℓ
  let B := TauCeti.CircleSobolev.convolution hℓ (ContinuousLinearMap.mul ℂ ℂ)
  have h1 : ‖Φ.symm (B (Φ u) (Φ v))‖ ≤ ‖Φ.symm.toContinuousLinearMap‖ * ‖B (Φ u) (Φ v)‖ :=
    Φ.symm.toContinuousLinearMap.le_opNorm _
  have h2 : ‖B (Φ u) (Φ v)‖ ≤ ‖B‖ * ‖Φ u‖ * ‖Φ v‖ := B.le_opNorm₂ (Φ u) (Φ v)
  have h3 : ‖Φ u‖ ≤ ‖Φ.toContinuousLinearMap‖ * ‖u‖ := Φ.toContinuousLinearMap.le_opNorm u
  have h4 : ‖Φ v‖ ≤ ‖Φ.toContinuousLinearMap‖ * ‖v‖ := Φ.toContinuousLinearMap.le_opNorm v
  have hB : ‖B (Φ u) (Φ v)‖ ≤ ‖B‖ * ‖Φ.toContinuousLinearMap‖ ^ 2 * ‖u‖ * ‖v‖ := by
    calc ‖B (Φ u) (Φ v)‖
        ≤ ‖B‖ * ‖Φ u‖ * ‖Φ v‖ := h2
      _ ≤ ‖B‖ * (‖Φ.toContinuousLinearMap‖ * ‖u‖) * (‖Φ.toContinuousLinearMap‖ * ‖v‖) := by
          gcongr
      _ = ‖B‖ * ‖Φ.toContinuousLinearMap‖ ^ 2 * ‖u‖ * ‖v‖ := by ring
  calc ‖hPerMulAux hℓ u v‖
      ≤ ‖Φ.symm.toContinuousLinearMap‖ * (‖B‖ * ‖Φ.toContinuousLinearMap‖ ^ 2 * ‖u‖ * ‖v‖) :=
        h1.trans (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
    _ = (‖Φ.symm.toContinuousLinearMap‖ * ‖B‖ * ‖Φ.toContinuousLinearMap‖ ^ 2) * ‖u‖ * ‖v‖ := by
        ring
    _ ≤ hPerAlgebraConst hℓ * ‖u‖ * ‖v‖ := by
        gcongr
        exact le_max_left _ _

/-- Continuous bilinear Banach-algebra product $H^\ell \times H^\ell \to H^\ell$ for $\ell > 1/2$,
realized on Fourier coefficients by discrete convolution. -/
def hPerMul {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) : HPer ℓ →L[ℂ] HPer ℓ →L[ℂ] HPer ℓ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (hPerMulAux hℓ)
      (fun u₁ u₂ v ↦ by simp [hPerMulAux, map_add])
      (fun c u v ↦ by simp [hPerMulAux, map_smul])
      (fun u v₁ v₂ ↦ by simp [hPerMulAux, map_add])
      (fun c u v ↦ by simp [hPerMulAux, map_smul]))
    (hPerAlgebraConst hℓ) (norm_hPerMulAux_le hℓ)

/-- Fourier coefficients of `hPerMul hℓ u v` are given by discrete convolution
$\sum_{m \in \mathbb{Z}} \hat u(m)\,\hat v(k - m)$. -/
theorem coeff_hPerMul {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u v : HPer ℓ) (k : ℤ) :
    (hPerMul hℓ u v).coeff k = ∑' m : ℤ, u.coeff m * v.coeff (k - m) := by
  change ((hPer_equivCircleSobolev ℓ).symm
    (TauCeti.CircleSobolev.convolution hℓ (ContinuousLinearMap.mul ℂ ℂ)
      (hPer_equivCircleSobolev ℓ u) (hPer_equivCircleSobolev ℓ v))).coeff k = _
  rw [coeff_hPer_equivCircleSobolev_symm, TauCeti.CircleSobolev.coeff_convolution_apply]
  simp only [ContinuousLinearMap.mul_apply', coeff_hPer_equivCircleSobolev]
  exact ((Equiv.subLeft k).tsum_eq fun m ↦ u.coeff (k - m) * v.coeff m).symm.trans
    (tsum_congr fun m ↦ by simp)

/-- Algebra product norm estimate $\|uv\|_{H^\ell} \le C_\ell \|u\|_{H^\ell}\|v\|_{H^\ell}$. -/
theorem norm_hPerMul_le {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u v : HPer ℓ) :
    ‖hPerMul hℓ u v‖ ≤ hPerAlgebraConst hℓ * ‖u‖ * ‖v‖ :=
  norm_hPerMulAux_le hℓ u v

theorem opNorm_hPerMul_le {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) :
    ‖hPerMul hℓ‖ ≤ hPerAlgebraConst hℓ :=
  LinearMap.mkContinuous₂_norm_le _ (hPerAlgebraConst_pos hℓ).le _

theorem hPerMul_comm {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u v : HPer ℓ) :
    hPerMul hℓ u v = hPerMul hℓ v u := by
  refine PeriodicSobolev.ext (funext fun k ↦ ?_)
  rw [coeff_hPerMul, coeff_hPerMul]
  exact ((Equiv.subLeft k).tsum_eq fun m ↦ u.coeff m * v.coeff (k - m)).symm.trans
    (tsum_congr fun m ↦ by simp [mul_comm])

theorem hPerMul_assoc {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u v w : HPer ℓ) :
    hPerMul hℓ (hPerMul hℓ u v) w = hPerMul hℓ u (hPerMul hℓ v w) := by
  let _ : Fact (1 / 2 < ℓ) := ⟨hℓ⟩
  change hPerMulAux hℓ (hPerMulAux hℓ u v) w = hPerMulAux hℓ u (hPerMulAux hℓ v w)
  simp only [hPerMulAux, ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  change (hPer_equivCircleSobolev ℓ u * hPer_equivCircleSobolev ℓ v) *
      hPer_equivCircleSobolev ℓ w =
    hPer_equivCircleSobolev ℓ u *
      (hPer_equivCircleSobolev ℓ v * hPer_equivCircleSobolev ℓ w)
  exact mul_assoc _ _ _

theorem hPerMul_one_left {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) :
    hPerMul hℓ hPerOne u = u := by
  refine PeriodicSobolev.ext (funext fun k ↦ ?_)
  rw [coeff_hPerMul, tsum_eq_single 0 fun m hm ↦ by simp [hm]]
  simp

theorem hPerMul_one_right {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) :
    hPerMul hℓ u hPerOne = u := by
  rw [hPerMul_comm, hPerMul_one_left]

theorem hPerMul_isReal {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) {u v : HPer ℓ}
    (hu : u.IsRealValued) (hv : v.IsRealValued) : (hPerMul hℓ u v).IsRealValued := by
  rw [PeriodicSobolev.isRealValued_iff] at hu hv ⊢
  intro k
  rw [coeff_hPerMul, coeff_hPerMul, ← freqConv_bbmScale_apply, ← freqConv_bbmScale_apply]
  exact PeriodicSobolev.freqConv_isRealValued bbmScale hu hv k

theorem evalPeriodic_hPerMul {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u v : HPer ℓ) (x : ℝ) :
    PeriodicSobolev.evalPeriodic bbmScale (hPerMul hℓ u v) x =
      PeriodicSobolev.evalPeriodic bbmScale u x * PeriodicSobolev.evalPeriodic bbmScale v x := by
  rw [PeriodicSobolev.evalPeriodic_mul_eq hℓ u v x, PeriodicSobolev.evalPeriodic_apply]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [coeff_hPerMul, freqConv_bbmScale_apply]

theorem hPerMul_inclusion {s t : ℝ} (ht : 1 / 2 < t) (hts : t ≤ s) (u v : HPer s) :
    hPerMul ht (PeriodicSobolev.inclusion hts u) (PeriodicSobolev.inclusion hts v) =
      PeriodicSobolev.inclusion hts (hPerMul (ht.trans_le hts) u v) := by
  refine PeriodicSobolev.ext (funext fun k ↦ ?_)
  simp [coeff_hPerMul]

/-- Natural-number power $u^n$ in the Banach algebra `HPer ℓ` ($\ell > 1/2$). -/
def hPerPow {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) : ℕ → HPer ℓ
  | 0 => hPerOne
  | n + 1 => hPerMul hℓ (hPerPow hℓ u n) u

@[simp, grind =] theorem hPerPow_zero {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) :
    hPerPow hℓ u 0 = hPerOne := by rfl

@[simp, grind =] theorem hPerPow_succ {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) (n : ℕ) :
    hPerPow hℓ u (n + 1) = hPerMul hℓ (hPerPow hℓ u n) u := by rfl

@[grind =] theorem hPerPow_one {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) :
    hPerPow hℓ u 1 = u := by
  rw [hPerPow_succ, hPerPow_zero, hPerMul_one_left]

theorem hPerPow_add {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) (m n : ℕ) :
    hPerPow hℓ u (m + n) = hPerMul hℓ (hPerPow hℓ u m) (hPerPow hℓ u n) := by
  induction n with
  | zero => rw [add_zero, hPerPow_zero, hPerMul_one_right]
  | succ n ih => rw [← add_assoc, hPerPow_succ, hPerPow_succ, ih, hPerMul_assoc]

theorem norm_hPerPow_le {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) (n : ℕ) :
    ‖hPerPow hℓ u n‖ ≤ hPerAlgebraConst hℓ ^ (n - 1) * ‖u‖ ^ n := by
  induction n with
  | zero => simp [norm_hPerOne]
  | succ n ih =>
    cases n with
    | zero => rw [hPerPow_one]; simp
    | succ m =>
      calc ‖hPerPow hℓ u (m + 2)‖
          = ‖hPerMul hℓ (hPerPow hℓ u (m + 1)) u‖ := by rw [hPerPow_succ]
        _ ≤ hPerAlgebraConst hℓ * ‖hPerPow hℓ u (m + 1)‖ * ‖u‖ := norm_hPerMul_le hℓ _ _
        _ ≤ hPerAlgebraConst hℓ * (hPerAlgebraConst hℓ ^ m * ‖u‖ ^ (m + 1)) * ‖u‖ := by
            have hC : 0 ≤ hPerAlgebraConst hℓ := (hPerAlgebraConst_pos hℓ).le
            simpa only [Nat.add_sub_cancel] using
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih hC) (norm_nonneg u)
        _ = hPerAlgebraConst hℓ ^ (m + 1) * ‖u‖ ^ (m + 2) := by ring

theorem hPerPow_isReal {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) {u : HPer ℓ} (hu : u.IsRealValued) (n : ℕ) :
    (hPerPow hℓ u n).IsRealValued := by
  induction n with
  | zero => exact hPerOne_isReal
  | succ n ih => exact hPerMul_isReal hℓ ih hu

theorem continuous_hPerPow {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (n : ℕ) :
    Continuous (fun u : HPer ℓ ↦ hPerPow hℓ u n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun u : HPer ℓ ↦ hPerMul hℓ (hPerPow hℓ u n) u) :=
      (hPerMul hℓ).continuous₂.comp (ih.prodMk continuous_id)
    simpa only [hPerPow_succ] using hc

theorem evalPeriodic_hPerPow {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u : HPer ℓ) (n : ℕ) (x : ℝ) :
    PeriodicSobolev.evalPeriodic bbmScale (hPerPow hℓ u n) x =
      PeriodicSobolev.evalPeriodic bbmScale u x ^ n := by
  induction n with
  | zero =>
    rw [hPerPow_zero, pow_zero, evalPeriodic_bbmScale_apply]
    rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]
    simp
  | succ n ih =>
    rw [hPerPow_succ, evalPeriodic_hPerMul, ih, pow_succ]

/-- Finite product $\prod_{j : \mathrm{Fin}\,p} f_j$ in the Banach algebra `HPer ℓ`
($\ell > 1/2$). -/
def hPerFinProd {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) {p : ℕ} (fs : Fin p → HPer ℓ) : HPer ℓ := by
  let _ : Fact (1 / 2 < ℓ) := ⟨hℓ⟩
  exact (hPer_equivCircleSobolev ℓ).symm (∏ j : Fin p, hPer_equivCircleSobolev ℓ (fs j))

theorem exists_norm_hPerFinProd_le {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (p : ℕ) :
    ∃ C > 0, ∀ fs : Fin p → HPer ℓ, ‖hPerFinProd hℓ fs‖ ≤ C * ∏ j : Fin p, ‖fs j‖ := by
  let _ : Fact (1 / 2 < ℓ) := ⟨hℓ⟩
  let Φ := hPer_equivCircleSobolev ℓ
  let C := ‖Φ.symm.toContinuousLinearMap‖ * TauCeti.CircleSobolev.mulConst ℓ ^ (p - 1) *
    ‖Φ.toContinuousLinearMap‖ ^ p + 1
  have hmc : 0 ≤ TauCeti.CircleSobolev.mulConst ℓ ^ (p - 1) :=
    pow_nonneg (zero_le_one.trans (TauCeti.CircleSobolev.one_le_mulConst (s := ℓ))) _
  refine ⟨C, by positivity, fun fs ↦ ?_⟩
  have hprod : ∏ j : Fin p, Φ (fs j) = ((List.finRange p).map (fun j ↦ Φ (fs j))).prod := by
    rw [← List.prod_toFinset _ (List.nodup_finRange p)]
    congr 1; ext j; simp
  have hcs : ‖∏ j : Fin p, Φ (fs j)‖ ≤
      TauCeti.CircleSobolev.mulConst ℓ ^ (p - 1) * ∏ j : Fin p, ‖Φ (fs j)‖ := by
    rw [hprod]
    have h1 := TauCeti.CircleSobolev.norm_list_prod_le ((List.finRange p).map (fun j ↦ Φ (fs j)))
    rw [List.length_map, List.length_finRange, List.map_map] at h1
    refine h1.trans_eq ?_
    congr 1
  have hΦ : ∏ j : Fin p, ‖Φ (fs j)‖ ≤
      ‖Φ.toContinuousLinearMap‖ ^ p * ∏ j : Fin p, ‖fs j‖ := by
    calc ∏ j : Fin p, ‖Φ (fs j)‖
        ≤ ∏ j : Fin p, (‖Φ.toContinuousLinearMap‖ * ‖fs j‖) := by
          gcongr with j _
          exact Φ.toContinuousLinearMap.le_opNorm (fs j)
      _ = ‖Φ.toContinuousLinearMap‖ ^ p * ∏ j : Fin p, ‖fs j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_nn : 0 ≤ ∏ j : Fin p, ‖fs j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc ‖hPerFinProd hℓ fs‖
      ≤ ‖Φ.symm.toContinuousLinearMap‖ * ‖∏ j : Fin p, Φ (fs j)‖ :=
        Φ.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖Φ.symm.toContinuousLinearMap‖ *
          (TauCeti.CircleSobolev.mulConst ℓ ^ (p - 1) *
            (‖Φ.toContinuousLinearMap‖ ^ p * ∏ j : Fin p, ‖fs j‖)) :=
        mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul_of_nonneg_left hΦ hmc)) (norm_nonneg _)
    _ = (‖Φ.symm.toContinuousLinearMap‖ * TauCeti.CircleSobolev.mulConst ℓ ^ (p - 1) *
          ‖Φ.toContinuousLinearMap‖ ^ p) * ∏ j : Fin p, ‖fs j‖ := by ring
    _ ≤ C * ∏ j : Fin p, ‖fs j‖ :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hprod_nn

end BanachAlgebra

/-! ### Section 2: $L^2(\mathbb{T})$ bridge and critical fractional Sobolev embedding -/

section FractionalEmbedding

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- Continuous linear map identifying `HPer ℓ` ($\ell \ge 0$) with its $L^2(\mathbb{T})$
representative on `UnitAddCircle` equipped with normalized Haar measure. -/
def hPerToL2 {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    HPer ℓ →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  (TauCeti.CircleSobolev.toLpₗᵢ (1 : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((hPer_equivCircleSobolev 0).toContinuousLinearMap.comp
      (PeriodicSobolev.inclusion hℓ))

@[simp, grind =] theorem fourierCoeff_hPerToL2 {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (f : HPer ℓ) (k : ℤ) :
    fourierCoeff (hPerToL2 hℓ f : UnitAddCircle → ℂ) k = f.coeff k := by
  change fourierCoeff
    (TauCeti.CircleSobolev.toLpₗᵢ (1 : ℝ)
      (hPer_equivCircleSobolev 0 (PeriodicSobolev.inclusion hℓ f))) k = f.coeff k
  rw [TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ, coeff_hPer_equivCircleSobolev,
    PeriodicSobolev.coeff_inclusion]

theorem norm_hPerToL2_zero (f : HPer 0) : ‖hPerToL2 le_rfl f‖ = ‖f‖ := by
  change ‖TauCeti.CircleSobolev.toLpₗᵢ (1 : ℝ)
    (hPer_equivCircleSobolev 0 (PeriodicSobolev.inclusion le_rfl f))‖ = ‖f‖
  rw [(TauCeti.CircleSobolev.toLpₗᵢ (1 : ℝ)).norm_map]
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  refine (TauCeti.CircleSobolev.hasSum_norm_sq _).unique ?_
  convert hPer_hasSum_norm_sq_bessel f using 2 with k
  simp [TauCeti.CircleSobolev.weight_zero_left]

theorem norm_hPerToL2_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (f : HPer ℓ) : ‖hPerToL2 hℓ f‖ ≤ ‖f‖ := by
  have heq : hPerToL2 hℓ f = hPerToL2 le_rfl (PeriodicSobolev.inclusion hℓ f) := by
    refine (fourierBasis (T := 1)).repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_hPerToL2, fourierCoeff_hPerToL2,
      PeriodicSobolev.coeff_inclusion]
  rw [heq, norm_hPerToL2_zero]
  exact PeriodicSobolev.norm_inclusion_le hℓ f

theorem hPerToL2_inclusion {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (f : HPer s) :
    hPerToL2 ht (PeriodicSobolev.inclusion hts f) = hPerToL2 (ht.trans hts) f := by
  refine (fourierBasis (T := 1)).repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_hPerToL2, fourierCoeff_hPerToL2,
    PeriodicSobolev.coeff_inclusion]

theorem hPerToL2_single {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (k : ℤ) (c : ℂ) :
    hPerToL2 hℓ (PeriodicSobolev.single (L := bbmScale) (s := ℓ) k c) =
      c • fourierLp (T := 1) 2 k := by
  refine (fourierBasis (T := 1)).repr.injective (lp.ext (funext fun m ↦ ?_))
  rw [fourierBasis_repr, fourierCoeff_hPerToL2, PeriodicSobolev.coeff_single, map_smul,
    ← coe_fourierBasis, HilbertBasis.repr_self]
  rcases eq_or_ne m k with rfl | hmk
  · simp
  · simp [hmk]

private theorem hPerToL2_ae_eq_toContinuousMap {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (f : HPer ℓ) :
    (hPerToL2 (by linarith) f : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      TauCeti.CircleSobolev.toContinuousMap (1 : ℝ) hℓ (hPer_equivCircleSobolev ℓ f) := by
  have heq : hPerToL2 (by linarith) f =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
        (TauCeti.CircleSobolev.toContinuousMap (1 : ℝ) hℓ (hPer_equivCircleSobolev ℓ f)) := by
    have hinc : hPer_equivCircleSobolev 0 (PeriodicSobolev.inclusion (by linarith) f) =
        TauCeti.CircleSobolev.inclusion (by linarith : (0 : ℝ) ≤ ℓ)
          (hPer_equivCircleSobolev ℓ f) :=
      TauCeti.CircleSobolev.ext (by simp)
    change TauCeti.CircleSobolev.toLpₗᵢ (1 : ℝ)
        (hPer_equivCircleSobolev 0 (PeriodicSobolev.inclusion (by linarith) f)) = _
    rw [hinc]
    exact TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (1 : ℝ) hℓ _
  rw [heq]
  exact ContinuousMap.coeFn_toLp AddCircle.haarAddCircle _

theorem hPerToL2_hPerMul_ae {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) (u v : HPer ℓ) :
    (hPerToL2 (by linarith) (hPerMul hℓ u v) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ (hPerToL2 (by linarith) u : UnitAddCircle → ℂ) x *
        (hPerToL2 (by linarith) v : UnitAddCircle → ℂ) x := by
  filter_upwards [hPerToL2_ae_eq_toContinuousMap hℓ (hPerMul hℓ u v),
    hPerToL2_ae_eq_toContinuousMap hℓ u, hPerToL2_ae_eq_toContinuousMap hℓ v] with x hmul hu hv
  rw [hmul, hu, hv]
  change TauCeti.CircleSobolev.toContinuousMap (1 : ℝ) hℓ
    (hPer_equivCircleSobolev ℓ (hPerMulAux hℓ u v)) x = _
  simp only [hPerMulAux, ContinuousLinearEquiv.apply_symm_apply]
  simp [TauCeti.CircleSobolev.toContinuousMap_convolution_apply]

theorem hPerToL2_hPerFinProd_ae {ℓ : ℝ} (hℓ : 1 / 2 < ℓ) {p : ℕ} (fs : Fin p → HPer ℓ) :
    (hPerToL2 (by linarith) (hPerFinProd hℓ fs) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x ↦ ∏ j : Fin p, (hPerToL2 (by linarith) (fs j) : UnitAddCircle → ℂ) x := by
  let _ : Fact (1 / 2 < ℓ) := ⟨hℓ⟩
  have hall : ∀ᵐ x ∂AddCircle.haarAddCircle, ∀ j : Fin p,
      (hPerToL2 (by linarith) (fs j) : UnitAddCircle → ℂ) x =
        TauCeti.CircleSobolev.toContinuousMap (1 : ℝ) hℓ (hPer_equivCircleSobolev ℓ (fs j)) x :=
    ae_all_iff.2 fun j ↦ hPerToL2_ae_eq_toContinuousMap hℓ (fs j)
  filter_upwards [hPerToL2_ae_eq_toContinuousMap hℓ (hPerFinProd hℓ fs), hall] with x hfp hj
  rw [hfp]
  simp_rw [hj]
  have h1 : hPer_equivCircleSobolev ℓ (hPerFinProd hℓ fs) =
      ∏ j : Fin p, hPer_equivCircleSobolev ℓ (fs j) := by
    simp [hPerFinProd]
  rw [h1]
  have halg := congrArg (fun F : C(UnitAddCircle, ℂ) ↦ F x)
    (map_prod (TauCeti.CircleSobolev.toContinuousMapAlgHom (s := ℓ) (A := ℂ) (1 : ℝ))
      (fun j : Fin p ↦ hPer_equivCircleSobolev ℓ (fs j)) Finset.univ)
  simpa only [TauCeti.CircleSobolev.coe_toContinuousMapAlgHom, ContinuousMap.coe_prod,
    Finset.prod_apply] using halg

theorem hPerToL2_star_ae_of_isReal {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {f : HPer ℓ} (hf : f.IsRealValued) :
    (fun x : UnitAddCircle ↦ star ((hPerToL2 hℓ f : UnitAddCircle → ℂ) x))
      =ᵐ[AddCircle.haarAddCircle] (hPerToL2 hℓ f : UnitAddCircle → ℂ) := by
  let g := hPerToL2 hℓ f
  have hconj : MemLp (fun x : UnitAddCircle ↦ star (g x)) 2 AddCircle.haarAddCircle :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp g)
  have heq : hconj.toLp _ = g := by
    refine (fourierBasis (T := 1)).repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_congr_ae hconj.coeFn_toLp]
    have hsc : fourierCoeff (fun x : UnitAddCircle ↦ star (g x)) k =
        star (fourierCoeff (g : UnitAddCircle → ℂ) (-k)) := by
      simp only [fourierCoeff, neg_neg, smul_eq_mul, Complex.star_def, ← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
    rw [hsc, fourierCoeff_hPerToL2, fourierCoeff_hPerToL2,
      (PeriodicSobolev.isRealValued_iff f).1 hf k, star_star]
  exact hconj.coeFn_toLp.symm.trans (by rw [heq])

/-- Parseval convolution identity for $L^2(\mathbb{T})$ products: for $u, v \in H^0$, the $k$-th
Fourier coefficient of $u \cdot v$ is $\sum_{m \in \mathbb{Z}} \hat u(m)\,\hat v(k - m)$. -/
theorem fourierCoeff_mul_hPerToL2 (u v : HPer 0) (k : ℤ) :
    fourierCoeff (fun x : UnitAddCircle ↦
        (hPerToL2 le_rfl u : UnitAddCircle → ℂ) x *
          (hPerToL2 le_rfl v : UnitAddCircle → ℂ) x) k =
      ∑' m : ℤ, u.coeff m * v.coeff (k - m) := by
  let U := hPerToL2 le_rfl u
  let V := hPerToL2 le_rfl v
  have hsum_w : Summable (fun m : ℤ ↦ besselWeight m ^ (0 : ℝ) * ‖star (u.coeff (k - m))‖ ^ 2) := by
    simp only [Real.rpow_zero, one_mul, norm_star]
    have hu := (hPer_hasSum_norm_sq_bessel u).summable
    simp only [Real.rpow_zero, one_mul] at hu
    exact (Equiv.subLeft k).summable_iff.2 hu
  let w : HPer 0 := HPer.mkOfCoeff (fun m ↦ star (u.coeff (k - m))) hsum_w
  let W := hPerToL2 le_rfl w
  have hmem_f : MemLp (fun x : UnitAddCircle ↦ (fourier (T := 1) k x : ℂ) * star (U x)) 2
      AddCircle.haarAddCircle :=
    (Lp.memLp U).mono
      ((by fun_prop : Continuous fun x : UnitAddCircle ↦
        (fourier (T := 1) k x : ℂ)).aestronglyMeasurable.mul
        (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp U)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by simp [fourier_apply])
  have hW_eq : hmem_f.toLp _ = W := by
    refine (fourierBasis (T := 1)).repr.injective (lp.ext (funext fun m ↦ ?_))
    rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_congr_ae hmem_f.coeFn_toLp,
      fourierCoeff_hPerToL2, HPer.coeff_mkOfCoeff, ← fourierCoeff_hPerToL2 le_rfl u (k - m)]
    simp only [fourierCoeff, smul_eq_mul, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_mul, ← mul_assoc]
    congr 1
    have h1 : (fourier (T := 1) (-m) x : ℂ) * (fourier (T := 1) k x : ℂ) =
        (fourier (T := 1) (k - m) x : ℂ) := by
      rw [← fourier_add, show (-m : ℤ) + k = k - m by omega]
    have h2 : (starRingEnd ℂ) (fourier (T := 1) (-(k - m)) x : ℂ) =
        (fourier (T := 1) (k - m) x : ℂ) := by
      rw [fourier_neg, starRingEnd_self_apply]
    rw [h1, h2]
  have hW_ae : (W : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x : UnitAddCircle ↦ (fourier (T := 1) k x : ℂ) * star (U x) :=
    hW_eq ▸ hmem_f.coeFn_toLp
  have hinner_L2 : inner ℂ W V = fourierCoeff (fun x : UnitAddCircle ↦ U x * V x) k := by
    rw [L2.inner_def, fourierCoeff]
    refine integral_congr_ae ?_
    filter_upwards [hW_ae] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, smul_eq_mul, map_mul, Complex.star_def, starRingEnd_self_apply,
      fourier_neg]
    ring
  have hinc0 (x : HPer 0) : PeriodicSobolev.inclusion le_rfl x = x :=
    PeriodicSobolev.ext (PeriodicSobolev.coeff_inclusion le_rfl x)
  have hinner_H0 : inner ℂ W V = inner ℂ w v := by
    change inner ℂ
        (TauCeti.CircleSobolev.toLpₗᵢ (1 : ℝ)
          (hPer_equivCircleSobolev 0 (PeriodicSobolev.inclusion le_rfl w)))
        (TauCeti.CircleSobolev.toLpₗᵢ (1 : ℝ)
          (hPer_equivCircleSobolev 0 (PeriodicSobolev.inclusion le_rfl v))) = inner ℂ w v
    rw [hinc0, hinc0, (TauCeti.CircleSobolev.toLpₗᵢ (1 : ℝ)).inner_map_map,
      TauCeti.CircleSobolev.inner_eq_tsum, hPer_inner_eq_tsum]
    refine tsum_congr fun m ↦ ?_
    simp [TauCeti.CircleSobolev.weight_zero_left]
  rw [← hinner_L2, hinner_H0, hPer_inner_eq_tsum]
  have hsimp : (∑' m : ℤ, (((1 + (2 * Real.pi * (m : ℝ)) ^ 2) ^ (0 : ℝ) : ℝ) : ℂ) *
      inner ℂ (w.coeff m) (v.coeff m)) = ∑' m : ℤ, u.coeff (k - m) * v.coeff m := by
    refine tsum_congr fun m ↦ ?_
    simp only [Real.rpow_zero, Complex.ofReal_one, one_mul, w, HPer.coeff_mkOfCoeff,
      RCLike.inner_apply, Complex.star_def, starRingEnd_self_apply]
    ring
  rw [hsimp]
  exact ((Equiv.subLeft k).tsum_eq fun m ↦ u.coeff (k - m) * v.coeff m).symm.trans
    (tsum_congr fun m ↦ by simp)

private theorem norm_hPer_sub_mean_le {s : ℝ} (f : HPer s) :
    ‖f - PeriodicSobolev.single (L := bbmScale) (s := s) 0 (f.coeff 0)‖ ≤ ‖f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg f) two_ne_zero).1 ?_
  refine hasSum_le (fun k ↦ ?_) (hPer_hasSum_norm_sq_bessel _) (hPer_hasSum_norm_sq_bessel f)
  by_cases hk : k = 0
  · subst hk
    simp only [PeriodicSobolev.coeff_sub, Pi.sub_apply, PeriodicSobolev.coeff_single,
      Pi.single_eq_same, sub_self, norm_zero, sq, mul_zero]
    exact mul_nonneg (besselWeight_rpow_nonneg 0 s) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · simp [PeriodicSobolev.coeff_sub, PeriodicSobolev.coeff_single, Pi.single_eq_of_ne hk]

private theorem circleFourierCoeff_re_im_sq_le {s : ℝ} (hs : 0 ≤ s) (g : HPer s) (k : ℤ) :
    ‖FractionalPrimitiveEquations.circleFourierCoeff
        (fun x : UnitAddCircle ↦ ((hPerToL2 hs g : UnitAddCircle → ℂ) x).re) k‖ ^ 2 ≤
      (‖g.coeff k‖ ^ 2 + ‖g.coeff (-k)‖ ^ 2) / 2 ∧
    ‖FractionalPrimitiveEquations.circleFourierCoeff
        (fun x : UnitAddCircle ↦ ((hPerToL2 hs g : UnitAddCircle → ℂ) x).im) k‖ ^ 2 ≤
      (‖g.coeff k‖ ^ 2 + ‖g.coeff (-k)‖ ^ 2) / 2 := by
  let G := hPerToL2 hs g
  have hGint : Integrable (G : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
    (Lp.memLp G).integrable one_le_two
  have hGc_int : Integrable (fun x : UnitAddCircle ↦ star (G x)) AddCircle.haarAddCircle :=
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp G)).integrable one_le_two
  have hstar_coeff : fourierCoeff (fun x : UnitAddCircle ↦ star (G x)) k = star (g.coeff (-k)) := by
    simp only [fourierCoeff, smul_eq_mul, Complex.star_def]
    have h1 : ∫ x : UnitAddCircle, (fourier (T := 1) (-k) x : ℂ) * (starRingEnd ℂ) (G x)
        ∂AddCircle.haarAddCircle =
        (starRingEnd ℂ) (∫ x : UnitAddCircle, (fourier (T := 1) k x : ℂ) * G x
          ∂AddCircle.haarAddCircle) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp
    rw [h1]
    have h2 : fourierCoeff (G : UnitAddCircle → ℂ) (-k) = g.coeff (-k) :=
      fourierCoeff_hPerToL2 hs g (-k)
    simpa only [fourierCoeff, neg_neg, smul_eq_mul] using congrArg (starRingEnd ℂ) h2
  have hre_eq : FractionalPrimitiveEquations.circleFourierCoeff (fun x ↦ (G x).re) k =
      (g.coeff k + star (g.coeff (-k))) / 2 := by
    rw [FractionalPrimitiveEquations.circleFourierCoeff_def]
    have hfun : (fun x : UnitAddCircle ↦ ((G x).re : ℂ)) =
        fun x ↦ (2⁻¹ : ℂ) * ((G : UnitAddCircle → ℂ) + fun y ↦ star (G y)) x := by
      ext x; simp only [Pi.add_apply, Complex.re_eq_add_conj, Complex.star_def]; ring
    rw [hfun, fourierCoeff.const_mul, congr_fun (fourierCoeff.add hGint hGc_int) k, Pi.add_apply,
      fourierCoeff_hPerToL2, hstar_coeff]
    ring
  have him_eq : FractionalPrimitiveEquations.circleFourierCoeff (fun x ↦ (G x).im) k =
      (g.coeff k - star (g.coeff (-k))) / (2 * Complex.I) := by
    rw [FractionalPrimitiveEquations.circleFourierCoeff_def]
    have hfun : (fun x : UnitAddCircle ↦ ((G x).im : ℂ)) =
        fun x ↦ ((2 * Complex.I)⁻¹ : ℂ) *
          ((G : UnitAddCircle → ℂ) + -(fun y ↦ star (G y))) x := by
      ext x; simp only [Pi.add_apply, Pi.neg_apply, Complex.im_eq_sub_conj, Complex.star_def]; ring
    have hneg_coeff : fourierCoeff (-(fun y : UnitAddCircle ↦ star (G y))) k =
        -star (g.coeff (-k)) := by
      have hfn : (-(fun y : UnitAddCircle ↦ star (G y))) = fun y ↦ (-1 : ℂ) * star (G y) := by
        ext y; simp
      rw [hfn, fourierCoeff.const_mul, hstar_coeff]; ring
    rw [hfun, fourierCoeff.const_mul, congr_fun (fourierCoeff.add hGint hGc_int.neg) k,
      Pi.add_apply, fourierCoeff_hPerToL2, hneg_coeff]
    ring
  have hsq_bound (z w : ℂ) : (‖z + w‖ / 2) ^ 2 ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
    have h1 : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le z w
    have h2 : ‖z + w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  refine ⟨?_, ?_⟩
  · rw [hre_eq, norm_div, Complex.norm_ofNat]
    simpa only [norm_star] using hsq_bound (g.coeff k) (star (g.coeff (-k)))
  · rw [him_eq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, sub_eq_add_neg]
    simpa only [norm_neg, norm_star] using hsq_bound (g.coeff k) (-star (g.coeff (-k)))

private theorem fracLaplacianSymbol_sq_le_besselWeight {s : ℝ} (hs : 0 ≤ s) (k : ℤ) :
    FractionalPrimitiveEquations.fracLaplacianSymbol s k ^ 2 ≤ besselWeight k ^ s := by
  rw [FractionalPrimitiveEquations.fracLaplacianSymbol_apply,
    ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * |(k : ℝ)|),
    mul_comm s 2,
    Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * |(k : ℝ)|),
    Real.rpow_two]
  refine Real.rpow_le_rpow (sq_nonneg _) ?_ hs
  rw [besselWeight_apply, mul_pow, mul_pow, sq_abs]; linarith

/-- For $q \ge 2$, the critical Sobolev exponent $1/2 - 1/q$ is nonnegative. -/
theorem sub_inv_nonneg_of_two_le {q : ℝ} (hq : 2 ≤ q) : 0 ≤ 1 / 2 - 1 / q := by
  have : 1 / q ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hq
  linarith

/-- Unconditional critical 1D periodic fractional Sobolev embedding
$H^{1/2 - 1/q}(\mathbb{T}) \hookrightarrow L^q(\mathbb{T})$ for all real $q \ge 2$, proved by
splitting into constant mean plus real and imaginary zero-mean parts and applying
`FractionalPrimitiveEquations.hardyLittlewood_periodicFractionalSobolevEmbeddingAt`. -/
theorem hPer_memLp_and_eLpNorm_le {q : ℝ} (hq : 2 ≤ q) :
    ∃ C > 0, ∀ f : HPer (1 / 2 - 1 / q),
      MemLp (hPerToL2 (sub_inv_nonneg_of_two_le hq) f : UnitAddCircle → ℂ)
          (ENNReal.ofReal q) (AddCircle.haarAddCircle (T := 1)) ∧
      (eLpNorm (hPerToL2 (sub_inv_nonneg_of_two_le hq) f : UnitAddCircle → ℂ)
          (ENNReal.ofReal q) (AddCircle.haarAddCircle (T := 1))).toReal ≤ C * ‖f‖ := by
  set s : ℝ := 1 / 2 - 1 / q
  have hs0 : 0 ≤ s := sub_inv_nonneg_of_two_le hq
  obtain ⟨C₀, hC₀pos, hEmb⟩ :=
    (FractionalPrimitiveEquations.periodicFractionalSobolevEmbeddingAt_iff Set.univ q).1
      (FractionalPrimitiveEquations.hardyLittlewood_periodicFractionalSobolevEmbeddingAt hq)
  refine ⟨2 * C₀ + 1, by linarith, fun f ↦ ?_⟩
  let g : HPer s := f - PeriodicSobolev.single (L := bbmScale) (s := s) 0 (f.coeff 0)
  have hg_norm : ‖g‖ ≤ ‖f‖ := norm_hPer_sub_mean_le f
  have hmean_g : g.coeff 0 = 0 := by simp [g]
  let G := hPerToL2 hs0 g
  let g_re : UnitAddCircle → ℝ := fun x ↦ (G x).re
  let g_im : UnitAddCircle → ℝ := fun x ↦ (G x).im
  have hG_mem2 : MemLp (G : UnitAddCircle → ℂ) 2 volume := by
    rw [volume_unitAddCircle_eq_haar]; exact Lp.memLp G
  have hG_int : Integrable (G : UnitAddCircle → ℂ) volume := hG_mem2.integrable one_le_two
  have hG_mean : (∫ x : UnitAddCircle, G x) = 0 := by
    rw [volume_unitAddCircle_eq_haar]
    have h0 := fourierCoeff_hPerToL2 hs0 g 0
    simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h0
    rw [h0, hmean_g]
  have hre_mean : (∫ x : UnitAddCircle, g_re x) = 0 := by
    have := Complex.reCLM.integral_comp_comm hG_int
    simpa [g_re, hG_mean] using this
  have him_mean : (∫ x : UnitAddCircle, g_im x) = 0 := by
    have := Complex.imCLM.integral_comp_comm hG_int
    simpa [g_im, hG_mean] using this
  have hdom_and_bd : ∀ (u : UnitAddCircle → ℝ),
      (∀ k : ℤ, ‖FractionalPrimitiveEquations.circleFourierCoeff u k‖ ^ 2 ≤
        (‖g.coeff k‖ ^ 2 + ‖g.coeff (-k)‖ ^ 2) / 2) →
      FractionalPrimitiveEquations.MemCircleMultiplierDomain
        (fun k ↦ (FractionalPrimitiveEquations.fracLaplacianSymbol s k : ℂ)) u ∧
      lpNorm (FractionalPrimitiveEquations.circleFracLaplacian s u) 2 volume ≤ ‖g‖ := by
    intro u hu
    have hterm (k : ℤ) :
        ‖(FractionalPrimitiveEquations.fracLaplacianSymbol s k : ℂ) *
            FractionalPrimitiveEquations.circleFourierCoeff u k‖ ^ 2 ≤
          (besselWeight k ^ s * ‖g.coeff k‖ ^ 2 +
            besselWeight (-k) ^ s * ‖g.coeff (-k)‖ ^ 2) / 2 := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (FractionalPrimitiveEquations.fracLaplacianSymbol_nonneg s k),
        mul_pow, besselWeight_neg]
      calc FractionalPrimitiveEquations.fracLaplacianSymbol s k ^ 2 *
              ‖FractionalPrimitiveEquations.circleFourierCoeff u k‖ ^ 2
          ≤ besselWeight k ^ s * ((‖g.coeff k‖ ^ 2 + ‖g.coeff (-k)‖ ^ 2) / 2) :=
            mul_le_mul (fracLaplacianSymbol_sq_le_besselWeight hs0 k) (hu k) (sq_nonneg _)
              (besselWeight_rpow_nonneg k s)
        _ = _ := by ring
    have hsum_rhs : HasSum (fun k : ℤ ↦
        (besselWeight k ^ s * ‖g.coeff k‖ ^ 2 +
          besselWeight (-k) ^ s * ‖g.coeff (-k)‖ ^ 2) / 2) (‖g‖ ^ 2) := by
      have h1 := hPer_hasSum_norm_sq_bessel g
      have h2 : HasSum (fun k : ℤ ↦ besselWeight (-k) ^ s * ‖g.coeff (-k)‖ ^ 2) (‖g‖ ^ 2) :=
        (Equiv.neg ℤ).hasSum_iff.2 h1
      simpa [add_halves] using (h1.add h2).div_const 2
    have hsum_lhs : Summable (fun k : ℤ ↦
        ‖(FractionalPrimitiveEquations.fracLaplacianSymbol s k : ℂ) *
          FractionalPrimitiveEquations.circleFourierCoeff u k‖ ^ 2) :=
      hsum_rhs.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm
    have hdom : FractionalPrimitiveEquations.MemCircleMultiplierDomain
        (fun k ↦ (FractionalPrimitiveEquations.fracLaplacianSymbol s k : ℂ)) u := by
      rw [FractionalPrimitiveEquations.memCircleMultiplierDomain_iff,
        memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum_lhs
    refine ⟨hdom, ?_⟩
    have hsq : lpNorm (FractionalPrimitiveEquations.circleFracLaplacian s u) 2 volume ^ 2 ≤
        ‖g‖ ^ 2 := by
      rw [FractionalPrimitiveEquations.circleFracLaplacian_def,
        FractionalPrimitiveEquations.lpNorm_circleMultiplier_two_sq
          (FractionalPrimitiveEquations.fracLaplacianSymbol_conj_symm s) hdom]
      have hterm' (k : ℤ) :
          ‖(FractionalPrimitiveEquations.fracLaplacianSymbol s k : ℂ)‖ ^ 2 *
            ‖FractionalPrimitiveEquations.circleFourierCoeff u k‖ ^ 2 =
          ‖(FractionalPrimitiveEquations.fracLaplacianSymbol s k : ℂ) *
            FractionalPrimitiveEquations.circleFourierCoeff u k‖ ^ 2 := by
        rw [norm_mul, mul_pow]
      simp_rw [hterm']
      exact hasSum_le hterm hsum_lhs.hasSum hsum_rhs
    exact (pow_le_pow_iff_left₀ lpNorm_nonneg (norm_nonneg g) two_ne_zero).1 hsq
  have hre_dom := hdom_and_bd g_re fun k ↦ (circleFourierCoeff_re_im_sq_le hs0 g k).1
  have him_dom := hdom_and_bd g_im fun k ↦ (circleFourierCoeff_re_im_sq_le hs0 g k).2
  have hre_emb := hEmb g_re (mem_univ _) hre_mean hG_mem2.re hre_dom.1
  have him_emb := hEmb g_im (mem_univ _) him_mean hG_mem2.im him_dom.1
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hre_C : MemLp (fun x : UnitAddCircle ↦ (g_re x : ℂ)) (ENNReal.ofReal q) volume :=
    Complex.ofRealCLM.comp_memLp' hre_emb.1
  have him_C : MemLp (fun x : UnitAddCircle ↦ Complex.I * (g_im x : ℂ))
      (ENNReal.ofReal q) volume :=
    (Complex.ofRealCLM.comp_memLp' him_emb.1).const_mul Complex.I
  have hG_eq : (G : UnitAddCircle → ℂ) =
      (fun x ↦ (g_re x : ℂ)) + fun x ↦ Complex.I * (g_im x : ℂ) := by
    ext x; simp [g_re, g_im, mul_comm Complex.I, Complex.re_add_im]
  have hG_memq : MemLp (G : UnitAddCircle → ℂ) (ENNReal.ofReal q) volume := by
    rw [hG_eq]; exact hre_C.add him_C
  have hconst_memq : MemLp (fun _ : UnitAddCircle ↦ f.coeff 0) (ENNReal.ofReal q) volume :=
    memLp_const (f.coeff 0)
  have hF_ae : (hPerToL2 hs0 f : UnitAddCircle → ℂ) =ᵐ[volume]
      (G : UnitAddCircle → ℂ) + fun _ : UnitAddCircle ↦ f.coeff 0 := by
    have hsplit : hPerToL2 hs0 f = G + f.coeff 0 • fourierLp (T := 1) 2 0 := by
      have hf : f = g + PeriodicSobolev.single (L := bbmScale) (s := s) 0 (f.coeff 0) := by
        simp [g]
      conv_lhs => rw [hf]
      rw [map_add, hPerToL2_single]
    have hae_haar : (hPerToL2 hs0 f : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
        (G : UnitAddCircle → ℂ) + fun _ : UnitAddCircle ↦ f.coeff 0 := by
      have h1 : (hPerToL2 hs0 f : UnitAddCircle → ℂ) =
          ((G + f.coeff 0 • fourierLp (T := 1) 2 0 :
            Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) := by
        rw [hsplit]
      rw [h1]
      filter_upwards [Lp.coeFn_add G (f.coeff 0 • fourierLp (T := 1) 2 0),
        Lp.coeFn_smul (f.coeff 0) (fourierLp (T := 1) 2 0),
        coeFn_fourierLp (T := 1) (p := 2) 0] with x hadd hsmul hf0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fourier_zero] at hadd hsmul hf0 ⊢
      rw [hadd, hsmul, hf0, mul_one]
    rwa [volume_unitAddCircle_eq_haar]
  have hF_memq : MemLp (hPerToL2 hs0 f : UnitAddCircle → ℂ) (ENNReal.ofReal q) volume :=
    (hG_memq.add hconst_memq).ae_eq hF_ae.symm
  have hF_memq_haar : MemLp (hPerToL2 hs0 f : UnitAddCircle → ℂ) (ENNReal.ofReal q)
      (AddCircle.haarAddCircle (T := 1)) := by
    have h := hF_memq
    rw [volume_unitAddCircle_eq_haar] at h
    exact h
  have heLp_eq_vol :
      (eLpNorm (hPerToL2 hs0 f : UnitAddCircle → ℂ) (ENNReal.ofReal q)
          (AddCircle.haarAddCircle (T := 1))).toReal =
        lpNorm (hPerToL2 hs0 f : UnitAddCircle → ℂ) (ENNReal.ofReal q) volume := by
    rw [volume_unitAddCircle_eq_haar, toReal_eLpNorm]
  refine ⟨hF_memq_haar, ?_⟩
  rw [heLp_eq_vol]
  have hlp_eq : lpNorm (hPerToL2 hs0 f : UnitAddCircle → ℂ) (ENNReal.ofReal q) volume =
      lpNorm ((G : UnitAddCircle → ℂ) + fun _ : UnitAddCircle ↦ f.coeff 0)
        (ENNReal.ofReal q) volume := by
    simp only [← toReal_eLpNorm, eLpNorm_congr_ae hF_ae]
  have hlp_re : lpNorm (fun x : UnitAddCircle ↦ (g_re x : ℂ)) (ENNReal.ofReal q) volume =
      lpNorm g_re (ENNReal.ofReal q) volume := by
    rw [← lpNorm_norm hre_C.aestronglyMeasurable, ← lpNorm_norm hre_emb.1.aestronglyMeasurable]
    congr 1; ext x; exact Complex.norm_real (g_re x)
  have hlp_im : lpNorm (fun x : UnitAddCircle ↦ Complex.I * (g_im x : ℂ))
      (ENNReal.ofReal q) volume = lpNorm g_im (ENNReal.ofReal q) volume := by
    rw [← lpNorm_norm him_C.aestronglyMeasurable, ← lpNorm_norm him_emb.1.aestronglyMeasurable]
    congr 1; ext x; simp
  have hlp_c0 : lpNorm (fun _ : UnitAddCircle ↦ f.coeff 0) (ENNReal.ofReal q) volume =
      ‖f.coeff 0‖ := by
    rw [lpNorm_const' hq0 ENNReal.ofReal_ne_top]
    have hvol : (volume : Measure UnitAddCircle).real Set.univ = 1 := by
      rw [volume_unitAddCircle_eq_haar, Measure.real_def, measure_univ, ENNReal.toReal_one]
    rw [hvol, Real.one_rpow, mul_one]
  have hc0_le : ‖f.coeff 0‖ ≤ ‖f‖ := by
    simpa [besselWeight_zero] using HPer.norm_coeff_le f 0
  calc lpNorm (hPerToL2 hs0 f : UnitAddCircle → ℂ) (ENNReal.ofReal q) volume
      = lpNorm ((G : UnitAddCircle → ℂ) + fun _ ↦ f.coeff 0) (ENNReal.ofReal q) volume := hlp_eq
    _ ≤ lpNorm (G : UnitAddCircle → ℂ) (ENNReal.ofReal q) volume +
          lpNorm (fun _ : UnitAddCircle ↦ f.coeff 0) (ENNReal.ofReal q) volume :=
        lpNorm_add_le hG_memq hq1
    _ ≤ (lpNorm (fun x : UnitAddCircle ↦ (g_re x : ℂ)) (ENNReal.ofReal q) volume +
          lpNorm (fun x : UnitAddCircle ↦ Complex.I * (g_im x : ℂ)) (ENNReal.ofReal q) volume) +
          ‖f.coeff 0‖ := by
        rw [hG_eq, hlp_c0]; gcongr; exact lpNorm_add_le hre_C hq1
    _ = lpNorm g_re (ENNReal.ofReal q) volume + lpNorm g_im (ENNReal.ofReal q) volume +
          ‖f.coeff 0‖ := by rw [hlp_re, hlp_im]
    _ ≤ C₀ * lpNorm (FractionalPrimitiveEquations.circleFracLaplacian s g_re) 2 volume +
          C₀ * lpNorm (FractionalPrimitiveEquations.circleFracLaplacian s g_im) 2 volume + ‖f‖ := by
        linarith [hre_emb.2, him_emb.2, hc0_le]
    _ ≤ C₀ * ‖g‖ + C₀ * ‖g‖ + ‖f‖ := by
        nlinarith [hre_dom.2, him_dom.2, hC₀pos]
    _ ≤ (2 * C₀ + 1) * ‖f‖ := by nlinarith [hg_norm, hC₀pos]

private theorem besselWeight_half_sq (k : ℤ) (r : ℝ) :
    (besselWeight k ^ (r / 2)) ^ 2 = besselWeight k ^ r := by
  rw [← Real.rpow_natCast (besselWeight k ^ (r / 2)) 2, Nat.cast_ofNat,
    ← Real.rpow_mul (besselWeight_nonneg k), div_mul_cancel₀ r two_ne_zero]

private theorem besselWeight_add_rpow_le {t : ℝ} (ht0 : 0 ≤ t) (m n : ℤ) :
    besselWeight (m + n) ^ (t / 2) ≤
      2 ^ t * (besselWeight m ^ (t / 2) + besselWeight n ^ (t / 2)) := by
  have h1 : besselWeight (m + n) ≤ 4 * max (besselWeight m) (besselWeight n) := by
    simp only [besselWeight_apply, Int.cast_add]
    have h2 : (2 * Real.pi * ((m : ℝ) + (n : ℝ))) ^ 2 ≤
        2 * (2 * Real.pi * (m : ℝ)) ^ 2 + 2 * (2 * Real.pi * (n : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (2 * Real.pi * (m : ℝ) - 2 * Real.pi * (n : ℝ))]
    have hm := le_max_left (1 + (2 * Real.pi * (m : ℝ)) ^ 2) (1 + (2 * Real.pi * (n : ℝ)) ^ 2)
    have hn := le_max_right (1 + (2 * Real.pi * (m : ℝ)) ^ 2) (1 + (2 * Real.pi * (n : ℝ)) ^ 2)
    linarith
  have h4 : (4 : ℝ) ^ (t / 2) = 2 ^ t := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; ring_nf
  have hmax : (max (besselWeight m) (besselWeight n)) ^ (t / 2) ≤
      besselWeight m ^ (t / 2) + besselWeight n ^ (t / 2) := by
    rcases le_total (besselWeight m) (besselWeight n) with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (besselWeight_rpow_nonneg m _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (besselWeight_rpow_nonneg n _)
  calc besselWeight (m + n) ^ (t / 2)
      ≤ (4 * max (besselWeight m) (besselWeight n)) ^ (t / 2) :=
        Real.rpow_le_rpow (besselWeight_nonneg _) h1 (by linarith)
    _ = 2 ^ t * max (besselWeight m) (besselWeight n) ^ (t / 2) := by
        rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (besselWeight_nonneg m)), h4]
    _ ≤ 2 ^ t * (besselWeight m ^ (t / 2) + besselWeight n ^ (t / 2)) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)

private theorem tsum_sq_conv_of_L2_prod {u v : HPer 0} {M : ℝ}
    (hmem : MemLp (fun x : UnitAddCircle ↦
        (hPerToL2 le_rfl u : UnitAddCircle → ℂ) x *
          (hPerToL2 le_rfl v : UnitAddCircle → ℂ) x) 2 (AddCircle.haarAddCircle (T := 1)))
    (hbd : (eLpNorm (fun x : UnitAddCircle ↦
        (hPerToL2 le_rfl u : UnitAddCircle → ℂ) x *
          (hPerToL2 le_rfl v : UnitAddCircle → ℂ) x) 2 (AddCircle.haarAddCircle (T := 1))).toReal ≤
        M) :
    Summable (fun k : ℤ ↦ ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2) ∧
      ∑' k : ℤ, ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2 ≤ M ^ 2 := by
  have hP := hasSum_sq_fourierCoeff (hmem.toLp _)
  have hcoeff (k : ℤ) :
      fourierCoeff (hmem.toLp _ : UnitAddCircle → ℂ) k = ∑' m : ℤ, u.coeff m * v.coeff (k - m) := by
    rw [fourierCoeff_congr_ae hmem.coeFn_toLp, fourierCoeff_mul_hPerToL2]
  simp_rw [hcoeff] at hP
  refine ⟨hP.summable, ?_⟩
  rw [hP.tsum_eq]
  have hL2sq : ∫ x : UnitAddCircle, ‖(hmem.toLp _) x‖ ^ 2 ∂AddCircle.haarAddCircle =
      (eLpNorm (fun x : UnitAddCircle ↦
        (hPerToL2 le_rfl u : UnitAddCircle → ℂ) x *
          (hPerToL2 le_rfl v : UnitAddCircle → ℂ) x) 2 AddCircle.haarAddCircle).toReal ^ 2 := by
    rw [toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
        hmem.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← Real.rpow_natCast _ 2, Nat.cast_ofNat,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ two_ne_zero,
      Real.rpow_one]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with x hx; rw [hx, Real.rpow_two]
  rw [hL2sq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hbd 2

private theorem tsum_sq_conv_of_hPer_L2 {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C > 0, ∀ (u : HPer s) (v : HPer 0),
      Summable (fun k : ℤ ↦ ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2) ∧
      ∑' k : ℤ, ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2 ≤ (C * ‖u‖ * ‖v‖) ^ 2 := by
  let Φ := hPer_equivCircleSobolev s
  let T := TauCeti.CircleSobolev.toContinuousMap (s := s) (E := ℂ) (1 : ℝ) hs
  let C := ‖T‖ * ‖Φ.toContinuousLinearMap‖ + 1
  refine ⟨C, by positivity, fun u v ↦ ?_⟩
  let u₀ := PeriodicSobolev.inclusion (by linarith : (0 : ℝ) ≤ s) u
  have hU_ae : (hPerToL2 le_rfl u₀ : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] T (Φ u) := by
    rw [hPerToL2_inclusion le_rfl (by linarith) u]; exact hPerToL2_ae_eq_toContinuousMap hs u
  have hU_bd : ∀ᵐ x ∂AddCircle.haarAddCircle,
      ‖(hPerToL2 le_rfl u₀ : UnitAddCircle → ℂ) x‖ ≤ C * ‖u‖ := by
    filter_upwards [hU_ae] with x hx
    rw [hx]
    have h1 := ((T (Φ u)).norm_coe_le_norm x).trans (T.le_opNorm (Φ u))
    have h2 := mul_le_mul_of_nonneg_left (Φ.toContinuousLinearMap.le_opNorm u) (norm_nonneg T)
    have h3 : ‖T‖ * ‖Φ.toContinuousLinearMap‖ * ‖u‖ ≤ C * ‖u‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg u)
    exact (h1.trans h2).trans (by simpa only [mul_assoc] using h3)
  have hmeas : AEStronglyMeasurable
      (fun x : UnitAddCircle ↦ (hPerToL2 le_rfl u₀ : UnitAddCircle → ℂ) x *
        (hPerToL2 le_rfl v : UnitAddCircle → ℂ) x) AddCircle.haarAddCircle :=
    (Lp.memLp _).aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable
  have hpt_bd : ∀ᵐ x ∂AddCircle.haarAddCircle,
      ‖(hPerToL2 le_rfl u₀ : UnitAddCircle → ℂ) x * (hPerToL2 le_rfl v : UnitAddCircle → ℂ) x‖ ≤
        (C * ‖u‖) * ‖(hPerToL2 le_rfl v : UnitAddCircle → ℂ) x‖ := by
    filter_upwards [hU_bd] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hmem : MemLp (fun x : UnitAddCircle ↦ (hPerToL2 le_rfl u₀ : UnitAddCircle → ℂ) x *
      (hPerToL2 le_rfl v : UnitAddCircle → ℂ) x) 2 AddCircle.haarAddCircle :=
    ((Lp.memLp (hPerToL2 le_rfl v)).norm.const_mul (C * ‖u‖)).mono' hmeas hpt_bd
  have hbd : (eLpNorm (fun x : UnitAddCircle ↦ (hPerToL2 le_rfl u₀ : UnitAddCircle → ℂ) x *
      (hPerToL2 le_rfl v : UnitAddCircle → ℂ) x) 2 AddCircle.haarAddCircle).toReal ≤
      C * ‖u‖ * ‖v‖ := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (hPerToL2 le_rfl v)).eLpNorm_ne_top)
      (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hpt_bd 2)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def,
      norm_hPerToL2_zero] at h1
  simpa only [u₀, PeriodicSobolev.coeff_inclusion] using tsum_sq_conv_of_L2_prod hmem hbd

private theorem summable_conv_of_hPer {s t : ℝ} (hs : 1 / 2 < s) (ht0 : 0 ≤ t)
    (u : HPer s) (v : HPer t) (k : ℤ) :
    Summable (fun m : ℤ ↦ u.coeff m * v.coeff (k - m)) := by
  have hv_bd (n : ℤ) : ‖v.coeff n‖ ≤ ‖v‖ :=
    (HPer.norm_coeff_le v n).trans (mul_le_of_le_one_left (norm_nonneg v)
      (Real.rpow_le_one_of_one_le_of_nonpos (one_le_besselWeight n) (by linarith)))
  exact ((PeriodicSobolev.summable_norm_coeff hs u).mul_right ‖v‖).of_norm_bounded fun m ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hv_bd (k - m)) (norm_nonneg _)

private def mkWeightLift {s : ℝ} (f : HPer s) (r α : ℝ) (h : r + 2 * α ≤ s) : HPer r :=
  HPer.mkOfCoeff (fun m ↦ ((besselWeight m ^ α * ‖f.coeff m‖ : ℝ) : ℂ)) <|
    (hPer_hasSum_norm_sq_bessel f).summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (besselWeight_rpow_nonneg m r) (sq_nonneg _)) fun m ↦ by
        rw [Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (besselWeight_rpow_nonneg m α) (norm_nonneg _)),
          mul_pow, ← Real.rpow_natCast (besselWeight m ^ α) 2, Nat.cast_ofNat,
          ← Real.rpow_mul (besselWeight_nonneg m), ← mul_assoc,
          ← Real.rpow_add (besselWeight_pos m)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (one_le_besselWeight m) (by linarith)) (sq_nonneg _)

private lemma coeff_mkWeightLift {s : ℝ} (f : HPer s) (r α : ℝ) (h : r + 2 * α ≤ s) (m : ℤ) :
    (mkWeightLift f r α h).coeff m = ((besselWeight m ^ α * ‖f.coeff m‖ : ℝ) : ℂ) := by
  change (HPer.mkOfCoeff _ _).coeff m = _; rw [HPer.coeff_mkOfCoeff]

private lemma norm_mkWeightLift_le {s : ℝ} (f : HPer s) (r α : ℝ) (h : r + 2 * α ≤ s) :
    ‖mkWeightLift f r α h‖ ≤ ‖f‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg f) two_ne_zero).1 <|
    hasSum_le (fun m ↦ by
      rw [coeff_mkWeightLift, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (besselWeight_rpow_nonneg m α) (norm_nonneg _)),
        mul_pow, ← Real.rpow_natCast (besselWeight m ^ α) 2, Nat.cast_ofNat,
        ← Real.rpow_mul (besselWeight_nonneg m), ← mul_assoc,
        ← Real.rpow_add (besselWeight_pos m)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (one_le_besselWeight m) (by linarith)) (sq_nonneg _))
      (hPer_hasSum_norm_sq_bessel _) (hPer_hasSum_norm_sq_bessel f)

private lemma norm_tsum_ofReal_nonneg {a : ℤ → ℝ} (ha : ∀ m, 0 ≤ a m) :
    ‖∑' m : ℤ, (a m : ℂ)‖ = ∑' m : ℤ, a m := by
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg ha)]

private theorem hPerMulRight_mid_T1 {s t a : ℝ}
    (ha_pos : 0 < a) (ha_lt_half : a < 1 / 2) (ha_le_st : a ≤ s - t)
    (hhalf_a_le_t : 1 / 2 - a ≤ t) :
    ∃ C₁₂ > 0, ∀ (u : HPer s) (v : HPer t),
      Summable (fun k : ℤ ↦
          (∑' m : ℤ, (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖) ^ 2) ∧
        ∑' k : ℤ, (∑' m : ℤ, (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖) ^ 2 ≤
          (C₁₂ * ‖u‖ * ‖v‖) ^ 2 := by
  set q₁ : ℝ := (1 / 2 - a)⁻¹
  set q₂ : ℝ := a⁻¹
  have hq₁_ge : 2 ≤ q₁ := by dsimp only [q₁]; rw [le_inv_comm₀ two_pos (by linarith)]; linarith
  have hq₂_ge : 2 ≤ q₂ := by dsimp only [q₂]; rw [le_inv_comm₀ two_pos ha_pos]; linarith
  have ha_eq : 1 / 2 - 1 / q₁ = a := by dsimp only [q₁]; rw [div_inv_eq_mul, one_mul]; ring
  have hb_eq : 1 / 2 - 1 / q₂ = 1 / 2 - a := by dsimp only [q₂]; rw [div_inv_eq_mul, one_mul]
  obtain ⟨C₁, hC₁pos, hE₁⟩ := hPer_memLp_and_eLpNorm_le hq₁_ge
  obtain ⟨C₂, hC₂pos, hE₂⟩ := hPer_memLp_and_eLpNorm_le hq₂_ge
  refine ⟨C₁ * C₂, by positivity, fun u v ↦ ?_⟩
  let Ut := mkWeightLift u (1 / 2 - 1 / q₁) (t / 2) (by linarith)
  let Vt := mkWeightLift v (1 / 2 - 1 / q₂) 0 (by linarith)
  have hU_emb := hE₁ Ut; have hV_emb := hE₂ Vt
  have hHT : ENNReal.HolderTriple (ENNReal.ofReal q₁) (ENNReal.ofReal q₂) 2 := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show q₁⁻¹ + q₂⁻¹ = (2 : ℝ)⁻¹ by dsimp only [q₁, q₂]; rw [inv_inv, inv_inv]; ring,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]⟩
  have hprod_mem : MemLp (fun x : UnitAddCircle ↦
      (hPerToL2 le_rfl (PeriodicSobolev.inclusion (sub_inv_nonneg_of_two_le hq₁_ge) Ut) :
        UnitAddCircle → ℂ) x *
      (hPerToL2 le_rfl (PeriodicSobolev.inclusion (sub_inv_nonneg_of_two_le hq₂_ge) Vt) :
        UnitAddCircle → ℂ) x) 2 (AddCircle.haarAddCircle (T := 1)) := by
    simp only [hPerToL2_inclusion]
    exact hU_emb.1.mul hV_emb.1 (hpqr := hHT)
  have hprod_bd : (eLpNorm (fun x : UnitAddCircle ↦
      (hPerToL2 le_rfl (PeriodicSobolev.inclusion (sub_inv_nonneg_of_two_le hq₁_ge) Ut) :
        UnitAddCircle → ℂ) x *
      (hPerToL2 le_rfl (PeriodicSobolev.inclusion (sub_inv_nonneg_of_two_le hq₂_ge) Vt) :
        UnitAddCircle → ℂ) x) 2 (AddCircle.haarAddCircle (T := 1))).toReal ≤
      C₁ * C₂ * ‖u‖ * ‖v‖ := by
    simp only [hPerToL2_inclusion]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hU_emb.1.eLpNorm_ne_top hV_emb.1.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hU_emb.1.aestronglyMeasurable hV_emb.1.aestronglyMeasurable
        (hpqr := hHT))
    rw [ENNReal.toReal_mul] at h1
    have hUt_n := norm_mkWeightLift_le u (1 / 2 - 1 / q₁) (t / 2) (by linarith)
    have hVt_n := norm_mkWeightLift_le v (1 / 2 - 1 / q₂) 0 (by linarith)
    calc _ ≤ (C₁ * ‖Ut‖) * (C₂ * ‖Vt‖) :=
          h1.trans (mul_le_mul hU_emb.2 hV_emb.2 ENNReal.toReal_nonneg (by positivity))
      _ ≤ (C₁ * ‖u‖) * (C₂ * ‖v‖) := by gcongr
      _ = C₁ * C₂ * ‖u‖ * ‖v‖ := by ring
  have hT₁_raw := tsum_sq_conv_of_L2_prod hprod_mem hprod_bd
  have hT₁_eq (k : ℤ) :
      ‖∑' m : ℤ, (PeriodicSobolev.inclusion (sub_inv_nonneg_of_two_le hq₁_ge) Ut).coeff m *
          (PeriodicSobolev.inclusion (sub_inv_nonneg_of_two_le hq₂_ge) Vt).coeff (k - m)‖ =
        ∑' m : ℤ, (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖ := by
    simp only [PeriodicSobolev.coeff_inclusion, Ut, Vt, coeff_mkWeightLift, Real.rpow_zero,
      one_mul, ← Complex.ofReal_mul]
    exact norm_tsum_ofReal_nonneg fun m ↦
      mul_nonneg (mul_nonneg (besselWeight_rpow_nonneg m _) (norm_nonneg _)) (norm_nonneg _)
  simpa only [hT₁_eq] using hT₁_raw

private theorem hPerMulRight_energy_bound {s t : ℝ} (hs : 1 / 2 < s) (ht0 : 0 ≤ t) (hts : t ≤ s) :
    ∃ C > 0, ∀ (u : HPer s) (v : HPer t),
      Summable (fun k : ℤ ↦ besselWeight k ^ t * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2) ∧
      ∑' k : ℤ, besselWeight k ^ t * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2 ≤
        (C * ‖u‖ * ‖v‖) ^ 2 := by
  by_cases ht_half : 1 / 2 < t
  · refine ⟨hPerAlgebraConst ht_half, hPerAlgebraConst_pos ht_half, fun u v ↦ ?_⟩
    let w := hPerMul ht_half (PeriodicSobolev.inclusion hts u) v
    have hsum := hPer_hasSum_norm_sq_bessel w
    simp_rw [show ∀ k, w.coeff k = ∑' m : ℤ, u.coeff m * v.coeff (k - m) from
      fun k ↦ by simp [w, coeff_hPerMul]] at hsum
    refine ⟨hsum.summable, ?_⟩
    rw [hsum.tsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_hPerMul_le ht_half _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (PeriodicSobolev.norm_inclusion_le hts u)
          (hPerAlgebraConst_pos ht_half).le) (norm_nonneg v))) 2
  · push Not at ht_half
    rcases ht0.eq_or_lt with rfl | ht_pos
    · simpa only [Real.rpow_zero, one_mul] using tsum_sq_conv_of_hPer_L2 hs
    · set a : ℝ := ((1 / 2 - t) + min (s - t) (1 / 2)) / 2
      have hmin_gt : 1 / 2 - t < min (s - t) (1 / 2) := lt_min (by linarith) (by linarith)
      have ha_lt_min : a < min (s - t) (1 / 2) := by dsimp only [a]; linarith
      have ha_pos : 0 < a := by dsimp only [a]; linarith
      have ha_lt_half : a < 1 / 2 := ha_lt_min.trans_le (min_le_right _ _)
      have ha_le_st : a ≤ s - t := (ha_lt_min.trans_le (min_le_left _ _)).le
      have hhalf_a_le_t : 1 / 2 - a ≤ t := by dsimp only [a]; linarith
      obtain ⟨C₁₂, hC₁₂pos, hT₁⟩ :=
        hPerMulRight_mid_T1 ha_pos ha_lt_half ha_le_st hhalf_a_le_t
      obtain ⟨C₃, hC₃pos, hL2⟩ := tsum_sq_conv_of_hPer_L2 hs
      let C := Real.sqrt 2 * 2 ^ t * (C₁₂ + C₃)
      refine ⟨C, by positivity, fun u v ↦ ?_⟩
      have hT₁_raw := hT₁ u v
      let Uabs := mkWeightLift u s 0 (by linarith)
      let Vw := mkWeightLift v 0 (t / 2) (by linarith)
      have hT₂_raw := hL2 Uabs Vw
      have hT₂_eq (k : ℤ) :
          ‖∑' m : ℤ, Uabs.coeff m * Vw.coeff (k - m)‖ =
            ∑' m : ℤ, ‖u.coeff m‖ * (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖) := by
        simp only [Uabs, Vw, coeff_mkWeightLift, Real.rpow_zero, one_mul, ← Complex.ofReal_mul]
        exact norm_tsum_ofReal_nonneg fun m ↦
          mul_nonneg (norm_nonneg _) (mul_nonneg (besselWeight_rpow_nonneg _ _) (norm_nonneg _))
      simp_rw [hT₂_eq] at hT₂_raw
      have hT₂_bd : ∑' k : ℤ, (∑' m : ℤ, ‖u.coeff m‖ *
            (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)) ^ 2 ≤
          (C₃ * ‖u‖ * ‖v‖) ^ 2 := by
        have hUa := norm_mkWeightLift_le u s 0 (by linarith)
        have hVw := norm_mkWeightLift_le v 0 (t / 2) (by linarith)
        exact hT₂_raw.2.trans (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (mul_le_mul_of_nonneg_left hUa hC₃pos.le) hVw (norm_nonneg _)
            (by positivity)) 2)
      have hpt (k : ℤ) :
          besselWeight k ^ t * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2 ≤
            2 * (2 ^ t) ^ 2 *
              ((∑' m : ℤ, (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖) ^ 2 +
                (∑' m : ℤ, ‖u.coeff m‖ *
                  (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)) ^ 2) := by
        have hsn : Summable (fun m : ℤ ↦ ‖u.coeff m * v.coeff (k - m)‖) :=
          (summable_conv_of_hPer hs ht_pos.le u v k).norm
        have hS1 : Summable (fun m : ℤ ↦
            (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖) := by
          have h1 : Summable (fun m : ℤ ↦ (besselWeight m ^ (t / 2) * ‖u.coeff m‖) ^ 2) :=
            (hPer_hasSum_norm_sq_bessel u).summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun m ↦ by
              rw [mul_pow, besselWeight_half_sq]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (one_le_besselWeight m) hts) (sq_nonneg _)
          have h2 : Summable (fun m : ℤ ↦ ‖v.coeff (k - m)‖ ^ 2) := by
            have hv0 :=
              (hPer_hasSum_norm_sq_bessel (PeriodicSobolev.inclusion ht_pos.le v)).summable
            simp only [Real.rpow_zero, one_mul, PeriodicSobolev.coeff_inclusion] at hv0
            exact (Equiv.subLeft k).summable_iff.2 hv0
          exact (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
            (fun m ↦ mul_nonneg (besselWeight_rpow_nonneg m _) (norm_nonneg _))
            (fun _ ↦ norm_nonneg _) (by simpa only [Real.rpow_two] using h1)
            (by simpa only [Real.rpow_two] using h2)).1
        have hS2 : Summable (fun m : ℤ ↦
            ‖u.coeff m‖ * (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)) := by
          have hv_bd2 (n : ℤ) : besselWeight n ^ (t / 2) * ‖v.coeff n‖ ≤ ‖v‖ := by
            have h1 := mul_le_mul_of_nonneg_left (HPer.norm_coeff_le v n)
              (besselWeight_rpow_nonneg n (t / 2))
            rwa [← mul_assoc, ← Real.rpow_add (besselWeight_pos n),
              show t / 2 + -t / 2 = 0 by ring, Real.rpow_zero, one_mul] at h1
          exact ((PeriodicSobolev.summable_norm_coeff hs u).mul_right ‖v‖).of_nonneg_of_le
            (fun _ ↦ mul_nonneg (norm_nonneg _) (mul_nonneg (besselWeight_rpow_nonneg _ _)
              (norm_nonneg _)))
            (fun m ↦ mul_le_mul_of_nonneg_left (hv_bd2 (k - m)) (norm_nonneg _))
        have hS12 : Summable (fun m : ℤ ↦
            (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖ +
              ‖u.coeff m‖ * (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)) := hS1.add hS2
        have hlin : besselWeight k ^ (t / 2) * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ≤
            2 ^ t * ((∑' m : ℤ, (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖) +
              ∑' m : ℤ, ‖u.coeff m‖ * (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)) := by
          calc besselWeight k ^ (t / 2) * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖
              ≤ besselWeight k ^ (t / 2) * ∑' m : ℤ, ‖u.coeff m * v.coeff (k - m)‖ :=
                mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsn)
                  (besselWeight_rpow_nonneg k _)
            _ = ∑' m : ℤ, besselWeight k ^ (t / 2) * ‖u.coeff m * v.coeff (k - m)‖ :=
                tsum_mul_left.symm
            _ ≤ ∑' m : ℤ, 2 ^ t * ((besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖ +
                  ‖u.coeff m‖ * (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)) :=
                (hsn.mul_left _).tsum_mono (hS12.mul_left (2 ^ t)) fun m ↦ by
                  dsimp only; rw [norm_mul]
                  have hbw : besselWeight k ^ (t / 2) ≤
                      2 ^ t * (besselWeight m ^ (t / 2) + besselWeight (k - m) ^ (t / 2)) := by
                    simpa [add_sub_cancel] using besselWeight_add_rpow_le ht_pos.le m (k - m)
                  nlinarith [mul_nonneg (norm_nonneg (u.coeff m)) (norm_nonneg (v.coeff (k - m)))]
            _ = _ := by rw [tsum_mul_left, ← hS1.tsum_add hS2]
        have hsq := pow_le_pow_left₀
          (mul_nonneg (besselWeight_rpow_nonneg k _) (norm_nonneg _)) hlin 2
        rw [mul_pow, besselWeight_half_sq] at hsq
        refine hsq.trans ?_
        rw [mul_pow]
        set S₁ := ∑' m : ℤ, (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖
        set S₂ := ∑' m : ℤ, ‖u.coeff m‖ * (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)
        nlinarith [sq_nonneg (S₁ - S₂), sq_nonneg ((2 : ℝ) ^ t)]
      have hsum_add : Summable (fun k : ℤ ↦
          (∑' m : ℤ, (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖) ^ 2 +
            (∑' m : ℤ, ‖u.coeff m‖ * (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)) ^ 2) :=
        hT₁_raw.1.add hT₂_raw.1
      have hsum_rhs := hsum_add.mul_left (2 * (2 ^ t) ^ 2)
      have hsum_lhs : Summable (fun k : ℤ ↦
          besselWeight k ^ t * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2) :=
        hsum_rhs.of_nonneg_of_le
          (fun k ↦ mul_nonneg (besselWeight_rpow_nonneg k t) (sq_nonneg _)) hpt
      refine ⟨hsum_lhs, ?_⟩
      have hsum_le : ∑' k : ℤ, besselWeight k ^ t * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2 ≤
          2 * (2 ^ t) ^ 2 * ((C₁₂ * ‖u‖ * ‖v‖) ^ 2 + (C₃ * ‖u‖ * ‖v‖) ^ 2) := by
        calc ∑' k : ℤ, besselWeight k ^ t * ‖∑' m : ℤ, u.coeff m * v.coeff (k - m)‖ ^ 2
            ≤ ∑' k : ℤ, 2 * (2 ^ t) ^ 2 *
                ((∑' m : ℤ, (besselWeight m ^ (t / 2) * ‖u.coeff m‖) * ‖v.coeff (k - m)‖) ^ 2 +
                  (∑' m : ℤ, ‖u.coeff m‖ *
                    (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)) ^ 2) :=
              hsum_lhs.tsum_mono hsum_rhs hpt
          _ = 2 * (2 ^ t) ^ 2 *
                ((∑' k : ℤ, (∑' m : ℤ, (besselWeight m ^ (t / 2) * ‖u.coeff m‖) *
                    ‖v.coeff (k - m)‖) ^ 2) +
                  ∑' k : ℤ, (∑' m : ℤ, ‖u.coeff m‖ *
                    (besselWeight (k - m) ^ (t / 2) * ‖v.coeff (k - m)‖)) ^ 2) := by
              rw [tsum_mul_left, ← hT₁_raw.1.tsum_add hT₂_raw.1]
          _ ≤ 2 * (2 ^ t) ^ 2 * ((C₁₂ * ‖u‖ * ‖v‖) ^ 2 + (C₃ * ‖u‖ * ‖v‖) ^ 2) :=
              mul_le_mul_of_nonneg_left (add_le_add hT₁_raw.2 hT₂_bd) (by positivity)
      refine hsum_le.trans ?_
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have h2t : 0 ≤ ((2 : ℝ) ^ t) ^ 2 := sq_nonneg _
      have hcross : 0 ≤ C₁₂ * C₃ * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by positivity
      have hrhs : (C * ‖u‖ * ‖v‖) ^ 2 =
          2 * (2 ^ t) ^ 2 * ((C₁₂ * ‖u‖ * ‖v‖) ^ 2 + (C₃ * ‖u‖ * ‖v‖) ^ 2 +
            2 * (C₁₂ * C₃ * ‖u‖ ^ 2 * ‖v‖ ^ 2)) := by
        dsimp only [C]; rw [mul_pow, mul_pow, mul_pow, mul_pow, hsq2]; ring
      rw [hrhs]; nlinarith

private def hPerMulRightAux {s t : ℝ} (hs : 1 / 2 < s) (ht0 : 0 ≤ t) (hts : t ≤ s)
    (u : HPer s) (v : HPer t) : HPer t :=
  HPer.mkOfCoeff (fun k ↦ ∑' m : ℤ, u.coeff m * v.coeff (k - m))
    ((hPerMulRight_energy_bound hs ht0 hts).choose_spec.2 u v).1

private lemma coeff_hPerMulRightAux {s t : ℝ} (hs : 1 / 2 < s) (ht0 : 0 ≤ t) (hts : t ≤ s)
    (u : HPer s) (v : HPer t) (k : ℤ) :
    (hPerMulRightAux hs ht0 hts u v).coeff k = ∑' m : ℤ, u.coeff m * v.coeff (k - m) := by
  change (HPer.mkOfCoeff _ _).coeff k = _; rw [HPer.coeff_mkOfCoeff]

private lemma norm_hPerMulRightAux_le {s t : ℝ} (hs : 1 / 2 < s) (ht0 : 0 ≤ t) (hts : t ≤ s)
    (u : HPer s) (v : HPer t) :
    ‖hPerMulRightAux hs ht0 hts u v‖ ≤
      (hPerMulRight_energy_bound hs ht0 hts).choose * ‖u‖ * ‖v‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (hPerMulRight_energy_bound hs ht0 hts).choose_spec.1.le
      (norm_nonneg u)) (norm_nonneg v)) two_ne_zero).1 ?_
  rw [← (hPer_hasSum_norm_sq_bessel _).tsum_eq]
  simp_rw [coeff_hPerMulRightAux]
  exact ((hPerMulRight_energy_bound hs ht0 hts).choose_spec.2 u v).2

/-- Continuous bilinear asymmetric product $H^s \times H^t \to H^t$ for $s > 1/2$ and
$0 \le t \le s$, realized on Fourier coefficients by discrete convolution. -/
def hPerMulRight {s t : ℝ} (hs : 1 / 2 < s) (ht0 : 0 ≤ t) (hts : t ≤ s) :
    HPer s →L[ℂ] HPer t →L[ℂ] HPer t :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (hPerMulRightAux hs ht0 hts)
      (fun u₁ u₂ v ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [coeff_hPerMulRightAux, PeriodicSobolev.coeff_add, Pi.add_apply]
        simpa [add_mul] using
          (summable_conv_of_hPer hs ht0 u₁ v k).tsum_add (summable_conv_of_hPer hs ht0 u₂ v k)))
      (fun c u v ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [coeff_hPerMulRightAux, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
          mul_assoc, tsum_mul_left]))
      (fun u v₁ v₂ ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [coeff_hPerMulRightAux, PeriodicSobolev.coeff_add, Pi.add_apply]
        simpa [mul_add] using
          (summable_conv_of_hPer hs ht0 u v₁ k).tsum_add (summable_conv_of_hPer hs ht0 u v₂ k)))
      (fun c u v ↦ PeriodicSobolev.ext (funext fun k ↦ by
        simp only [coeff_hPerMulRightAux, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
          mul_left_comm, tsum_mul_left])))
    (hPerMulRight_energy_bound hs ht0 hts).choose (norm_hPerMulRightAux_le hs ht0 hts)

theorem coeff_hPerMulRight {s t : ℝ} (hs : 1 / 2 < s) (ht0 : 0 ≤ t) (hts : t ≤ s)
    (u : HPer s) (v : HPer t) (k : ℤ) :
    (hPerMulRight hs ht0 hts u v).coeff k = ∑' m : ℤ, u.coeff m * v.coeff (k - m) :=
  coeff_hPerMulRightAux hs ht0 hts u v k

theorem hPerMulRight_isReal {s t : ℝ} (hs : 1 / 2 < s) (ht0 : 0 ≤ t) (hts : t ≤ s)
    {u : HPer s} {v : HPer t} (hu : u.IsRealValued) (hv : v.IsRealValued) :
    (hPerMulRight hs ht0 hts u v).IsRealValued := by
  rw [PeriodicSobolev.isRealValued_iff] at hu hv ⊢
  intro k
  rw [coeff_hPerMulRight, coeff_hPerMulRight, ← freqConv_bbmScale_apply, ← freqConv_bbmScale_apply]
  exact PeriodicSobolev.freqConv_isRealValued bbmScale hu hv k

theorem hPerMulRight_eq_hPerMul {s t : ℝ} (hs : 1 / 2 < s) (ht : 1 / 2 < t) (hts : t ≤ s)
    (u : HPer s) (v : HPer t) :
    hPerMulRight hs (by linarith) hts u v = hPerMul ht (PeriodicSobolev.inclusion hts u) v := by
  refine PeriodicSobolev.ext (funext fun k ↦ ?_)
  simp [coeff_hPerMulRight, coeff_hPerMul]

/-- Product rule $\partial_x(u v) = u \partial_x v + v \partial_x u$ in $H^{\ell - 1}$ for
$\ell \ge 1$. -/
theorem deriv_hPerMul {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (u v : HPer ℓ) :
    PeriodicSobolev.deriv (hPerMul (by linarith) u v) =
      hPerMulRight (by linarith) (by linarith : 0 ≤ ℓ - 1) (by linarith) u
          (PeriodicSobolev.deriv v) +
        hPerMulRight (by linarith) (by linarith : 0 ≤ ℓ - 1) (by linarith) v
          (PeriodicSobolev.deriv u) := by
  have hℓhalf : (1 / 2 : ℝ) < ℓ := by linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ - 1 := by linarith
  have hℓle : ℓ - 1 ≤ ℓ := by linarith
  refine PeriodicSobolev.ext (funext fun k ↦ ?_)
  rw [PeriodicSobolev.coeff_deriv, PeriodicSobolev.coeff_add, Pi.add_apply,
    coeff_hPerMul hℓhalf u v k,
    coeff_hPerMulRight hℓhalf hℓ0 hℓle u (PeriodicSobolev.deriv v) k,
    coeff_hPerMulRight hℓhalf hℓ0 hℓle v (PeriodicSobolev.deriv u) k,
    scaledFreq_bbmScale]
  have h1 := summable_conv_of_hPer hℓhalf hℓ0 u (PeriodicSobolev.deriv v) k
  have h2 := summable_conv_of_hPer hℓhalf hℓ0 v (PeriodicSobolev.deriv u) k
  have h2' : Summable (fun m : ℤ ↦ v.coeff (k - m) * (PeriodicSobolev.deriv u).coeff m) := by
    have hsub := (Equiv.subLeft k).summable_iff.2 h2
    refine hsub.congr fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]
  have h2_eq : (∑' m : ℤ, v.coeff m * (PeriodicSobolev.deriv u).coeff (k - m)) =
      ∑' m : ℤ, v.coeff (k - m) * (PeriodicSobolev.deriv u).coeff m := by
    rw [← (Equiv.subLeft k).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [h2_eq, ← tsum_mul_left, ← h1.tsum_add h2']
  refine tsum_congr fun m ↦ ?_
  rw [PeriodicSobolev.coeff_deriv, PeriodicSobolev.coeff_deriv,
    scaledFreq_bbmScale, scaledFreq_bbmScale]
  have hkr : ((2 * Real.pi * ((k - m : ℤ) : ℝ) : ℝ) : ℂ) =
      ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
    rw [Int.cast_sub]; push_cast; ring
  rw [hkr]; ring

end FractionalEmbedding

end Papers.arxiv_2607_23431
