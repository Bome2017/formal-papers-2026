module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.ZeroModeFlux
public import Papers.arxiv_2610_07598.ModeEnergyCoercivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Zero-Mode Convective Estimates `\eqref{3.2}`–`\eqref{3.9}`

Zero-mode convective estimates `\eqref{3.6}`, `\eqref{3.7}`, and `\eqref{3.9}` and the unified
zero-mode scalar energy balance on `D ∈ {ℝ, [0, ∞), [-1, 1]}` for Nangao Zhang, *Stability threshold
of the Poiseuille flow in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`,
`arXiv:2610.07598v1`), under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 3 (`\eqref{3.2}`–`\eqref{3.9}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

private theorem rpow_sq_two_mul {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : (x ^ s) ^ 2 = x ^ (2 * s) := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hx, mul_comm]

private theorem abs_int_ge_one {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  exact_mod_cast Int.one_le_abs hk

private theorem sqrt_le_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (hsq : a ^ 2 ≤ b) :
    a ≤ Real.sqrt b :=
  (Real.sqrt_sq ha).symm ▸ Real.sqrt_le_sqrt hsq

private theorem rpow_quarter_cancel {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

private theorem abs_ySupNorm_dyFun_le_Dω {D : VerticalDomain} {ν : ℝ} (l : {l : ℤ // l ≠ 0})
    {φk ωk : ℤ → ℝ → ℂ} (hν : 0 < ν) (regφ : ModeProfileRegular D (φk l.1))
    (hlap : ∀ y ∈ D.domainSet, modeLap l.1 (φk l.1) y = ωk l.1 y) :
    |(l.1 : ℝ)| * ySupNorm D (dyFun (φk l.1)) ≤
      Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ) *
        Real.sqrt (modeOmegaDissipation D ν l.1 (ωk l.1) (φk l.1)) := by
  have hl_pos : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
  have hyn := yNorm_le_sqrt_rpow (D := D) (E := ℂ) hν hl_pos zero_le_one
    (modeOmegaDissipation_nonneg hν.le l.1 (ωk l.1) (φk l.1)) (p := (1 / 4 : ℝ))
    (q := (1 / 4 : ℝ)) (g := ωk l.1) (by
      rw [show (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, one_mul]
      exact modeOmegaDissipation_lower_yNormSq hν.le (ωk l.1) (φk l.1))
  rw [Real.sqrt_one, one_mul] at hyn
  have hl_eq : |(l.1 : ℝ)| ^ (1 / 2 : ℝ) * |(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) =
      |(l.1 : ℝ)| ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hl_pos]; norm_num
  calc |(l.1 : ℝ)| * ySupNorm D (dyFun (φk l.1))
      ≤ Real.sqrt 2 * |(l.1 : ℝ)| ^ (1 / 2 : ℝ) * yNorm D (ωk l.1) :=
        abs_mul_ySupNorm_dyFun_le_sqrt_abs_mul_yNorm l.2 regφ hlap
    _ ≤ Real.sqrt 2 * |(l.1 : ℝ)| ^ (1 / 2 : ℝ) * (ν ^ (-(1 / 4 : ℝ)) *
          |(l.1 : ℝ)| ^ (-(1 / 4 : ℝ)) *
          Real.sqrt (modeOmegaDissipation D ν l.1 (ωk l.1) (φk l.1))) := by gcongr
    _ = _ := by rw [← hl_eq]; ring

private theorem abs_ySupNorm_φ_le_Eω {D : VerticalDomain} {ν : ℝ} (l : {l : ℤ // l ≠ 0})
    {φk ωk : ℤ → ℝ → ℂ} (hν : 0 < ν) (regω : ModeProfileDecay D (ωk l.1))
    (regφ : ModeProfileRegular D (φk l.1)) :
    |(l.1 : ℝ)| * ySupNorm D (φk l.1) ≤
      (1 / 10 : ℝ) * ν ^ (1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ) *
        Real.sqrt (modeOmegaEnergy D ν l.1 (ωk l.1) (φk l.1)) := by
  have hl_pos : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
  have hgrad := modeGradSq_le_modeOmegaEnergy hν l.2 regω (φ := φk l.1)
  have hfactor : |(l.1 : ℝ)| = (ν ^ (1 / 2 : ℝ) * |(l.1 : ℝ)| ^ (1 / 2 : ℝ)) *
      (ν ^ (-(1 / 2 : ℝ)) * |(l.1 : ℝ)| ^ (1 / 2 : ℝ)) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add hν, ← Real.rpow_add hl_pos]; norm_num
  have hsq : |(l.1 : ℝ)| * modeGradSq D l.1 (φk l.1) ≤
      ((1 / 10 : ℝ) * ν ^ (1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) ^ 2 *
        modeOmegaEnergy D ν l.1 (ωk l.1) (φk l.1) := by
    calc |(l.1 : ℝ)| * modeGradSq D l.1 (φk l.1)
        = (ν ^ (1 / 2 : ℝ) * |(l.1 : ℝ)| ^ (1 / 2 : ℝ)) *
            (ν ^ (-(1 / 2 : ℝ)) * |(l.1 : ℝ)| ^ (1 / 2 : ℝ) * modeGradSq D l.1 (φk l.1)) := by
          conv_lhs => lhs; rw [hfactor]
          ring
      _ ≤ (ν ^ (1 / 2 : ℝ) * |(l.1 : ℝ)| ^ (1 / 2 : ℝ)) *
            ((1 / 100 : ℝ) * modeOmegaEnergy D ν l.1 (ωk l.1) (φk l.1)) :=
          mul_le_mul_of_nonneg_left hgrad (by positivity)
      _ = ((1 / 10 : ℝ) * ν ^ (1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ)) ^ 2 *
            modeOmegaEnergy D ν l.1 (ωk l.1) (φk l.1) := by
          rw [mul_pow, mul_pow, rpow_sq_two_mul hν.le, rpow_sq_two_mul hl_pos.le]; norm_num; ring
  refine (abs_mul_ySupNorm_le_sqrt_modeGradSq l.2 regφ).trans ((Real.sqrt_le_sqrt hsq).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private theorem abs_ySupNorm_φ_le_Dω {D : VerticalDomain} {ν : ℝ} (hν : 0 ≤ ν)
    (l : {l : ℤ // l ≠ 0}) {φk ωk : ℤ → ℝ → ℂ} (regφ : ModeProfileRegular D (φk l.1)) :
    |(l.1 : ℝ)| * ySupNorm D (φk l.1) ≤
      Real.sqrt (modeOmegaDissipation D ν l.1 (ωk l.1) (φk l.1)) :=
  (abs_mul_ySupNorm_le_sqrt_modeGradSq l.2 regφ).trans
    (Real.sqrt_le_sqrt (modeOmegaDissipation_lower_phi hν (ωk l.1) (φk l.1)))

private def negNZEquiv : {l : ℤ // l ≠ 0} ≃ {l : ℤ // l ≠ 0} where
  toFun l := ⟨-l.1, neg_ne_zero.mpr l.2⟩
  invFun l := ⟨-l.1, neg_ne_zero.mpr l.2⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)

private theorem summable_neg_and_tsum_eq {m : ℝ} {G : ℤ → ℝ}
    (hG : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * G k.1) :
    Summable (fun l : {l : ℤ // l ≠ 0} ↦ |(l.1 : ℝ)| ^ (2 * m) * G (-l.1)) ∧
      ∑' l : {l : ℤ // l ≠ 0}, |(l.1 : ℝ)| ^ (2 * m) * G (-l.1) =
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * G k.1 := by
  have hcomp : (fun l : {l : ℤ // l ≠ 0} ↦ |(l.1 : ℝ)| ^ (2 * m) * G (-l.1)) =
      (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * G k.1) ∘ negNZEquiv := by
    ext l; rw [Function.comp_apply]; simp [negNZEquiv]
  rw [hcomp]
  exact ⟨negNZEquiv.summable_iff.mpr hG,
    negNZEquiv.tsum_eq fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * G k.1⟩

private theorem flux_sqrt_2m_step {m r c X Y u v : ℝ} (l : {l : ℤ // l ≠ 0})
    (hc : 0 ≤ c) (hrm : r ≤ 2 * m)
    (huv : u * v ≤ c * |(l.1 : ℝ)| ^ r * (Real.sqrt X * Real.sqrt Y)) :
    u * v ≤ (c * Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * X)) *
      Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * Y) := by
  have hm : 0 ≤ |(l.1 : ℝ)| ^ (2 * m) := Real.rpow_nonneg (abs_nonneg _) _
  have hprod : Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * X) * Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * Y) =
      |(l.1 : ℝ)| ^ (2 * m) * (Real.sqrt X * Real.sqrt Y) := by
    rw [Real.sqrt_mul hm, Real.sqrt_mul hm, mul_mul_mul_comm, Real.mul_self_sqrt hm]
  have hl : |(l.1 : ℝ)| ^ r ≤ |(l.1 : ℝ)| ^ (2 * m) :=
    Real.rpow_le_rpow_of_exponent_le (abs_int_ge_one l.2) hrm
  have hsqrt : 0 ≤ Real.sqrt X * Real.sqrt Y := mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg Y)
  calc u * v ≤ c * |(l.1 : ℝ)| ^ r * (Real.sqrt X * Real.sqrt Y) := huv
    _ ≤ c * |(l.1 : ℝ)| ^ (2 * m) * (Real.sqrt X * Real.sqrt Y) := by gcongr
    _ = (c * Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * X)) * Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * Y) := by
      rw [mul_assoc, ← hprod]; ring

private theorem summable_const_mul_sqrt_sq {c : ℝ} {G : {l : ℤ // l ≠ 0} → ℝ}
    (hc : 0 ≤ c) (hG_nn : ∀ l, 0 ≤ G l) (hG_sum : Summable G) :
    Summable (fun l ↦ (c * Real.sqrt (G l)) ^ 2) ∧
      Real.sqrt (∑' l, (c * Real.sqrt (G l)) ^ 2) = c * Real.sqrt (∑' l, G l) := by
  have heq : (fun l ↦ (c * Real.sqrt (G l)) ^ 2) = fun l ↦ c ^ 2 * G l := funext fun l ↦ by
    rw [mul_pow, Real.sq_sqrt (hG_nn l)]
  rw [heq, tsum_mul_left, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  exact ⟨hG_sum.mul_left _, rfl⟩

private theorem yNorm_le_zeroD0 {D : VerticalDomain} {α p : ℝ} (hα : 0 < α) (g : ℝ → ℝ)
    {h : ℝ → ℝ} (hle : α ^ (2 * p) * yNormSq D h ≤ zeroOmegaDissipation D α g) :
    yNorm D h ≤ α ^ (-p) * Real.sqrt (zeroOmegaDissipation D α g) := by
  simpa using yNorm_le_sqrt_rpow hα zero_lt_one zero_le_one
    (zeroOmegaDissipation_nonneg_of_nonneg hα.le g) (p := p) (q := 0) (by simpa using hle)

private theorem yNorm_dyFun_le_D0 {D : VerticalDomain} {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) :
    yNorm D (dyFun g) ≤ α ^ (-(1 / 2 : ℝ)) * Real.sqrt (zeroOmegaDissipation D α g) :=
  yNorm_le_zeroD0 hα g (by
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, zeroOmegaDissipation_def]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl
      (mul_nonneg hα.le (yNormSq_nonneg D (fun y ↦ y * dyyFun g y))))
      (mul_nonneg (Real.rpow_nonneg hα.le _) (yNormSq_nonneg D (dyyFun g))))

private theorem yNorm_dyyFun_le_D0 {D : VerticalDomain} {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) :
    yNorm D (dyyFun g) ≤ α ^ (-(3 / 4 : ℝ)) * Real.sqrt (zeroOmegaDissipation D α g) :=
  yNorm_le_zeroD0 hα g (by
    rw [show (2 : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num, zeroOmegaDissipation_def]
    exact le_add_of_nonneg_of_le (add_nonneg (mul_nonneg hα.le (yNormSq_nonneg D (dyFun g)))
      (mul_nonneg hα.le (yNormSq_nonneg D (fun y ↦ y * dyyFun g y)))) le_rfl)

private theorem yNorm_y_dyyFun_le_D0 {D : VerticalDomain} {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) :
    yNorm D (fun y ↦ y * dyyFun g y) ≤
      α ^ (-(1 / 2 : ℝ)) * Real.sqrt (zeroOmegaDissipation D α g) :=
  yNorm_le_zeroD0 hα g (by
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, zeroOmegaDissipation_def]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
      (mul_nonneg hα.le (yNormSq_nonneg D (dyFun g))) le_rfl)
      (mul_nonneg (Real.rpow_nonneg hα.le _) (yNormSq_nonneg D (dyyFun g))))

private theorem convective_36_bound {D : VerticalDomain} {ν α m : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hm : 1 / 2 < m) {g : ℝ → ℝ} (reg_g : ZeroModeRegular D g)
    {φk ωk fk : ℤ → ℝ → ℂ} (hflux : ZeroFluxRegular D φk fk)
    (reg_φ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (φk k))
    (reg_f : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (fk k))
    (hbdry_φ : ∀ l : ℤ, l ≠ 0 → ∀ y ∈ D.boundarySet, φk l y = 0)
    {F_E : ℤ → ℝ} (hFE_nn : ∀ k : ℤ, k ≠ 0 → 0 ≤ F_E k)
    (hFE_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * F_E k.1)
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hFE_yNorm : ∀ k : ℤ, k ≠ 0 → yNormSq D (fk k) ≤ 2 * F_E k) :
    |∫ y, g y * (modeAdvect φk fk 0 y).re ∂D.measure| ≤
      Real.sqrt 2 * α ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) *
        Real.sqrt (zeroOmegaDissipation D α g) *
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) := by
  have hFE_neg := summable_neg_and_tsum_eq hFE_sum
  let A : {l : ℤ // l ≠ 0} → ℝ := fun l ↦
    Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν l.1 (ωk l.1) (φk l.1))
  let B : {l : ℤ // l ≠ 0} → ℝ := fun l ↦
    Real.sqrt 2 * Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * F_E (-l.1))
  have hA1 := summable_const_mul_sqrt_sq zero_le_one
    (fun l : {l : ℤ // l ≠ 0} ↦
      mul_nonneg (by positivity) (modeOmegaDissipation_nonneg hν.le l.1 (ωk l.1) (φk l.1)))
    hsum_Dω
  simp only [one_mul] at hA1
  have hB1 := summable_const_mul_sqrt_sq (Real.sqrt_nonneg 2)
    (fun l : {l : ℤ // l ≠ 0} ↦ mul_nonneg (by positivity) (hFE_nn _ (neg_ne_zero.mpr l.2)))
    hFE_neg.1
  rw [yInner_modeAdvect_zero hflux reg_g.diff_g reg_g.memLp_g reg_g.memLp_dy hbdry_φ, abs_neg]
  have hcs := tsum_flux_single_bound reg_g.memLp_dy
    (fun l ↦ memLp_top_of_memLp_dy (reg_φ l.1 l.2).diff_g (reg_φ l.1 l.2).memLp_g
      (reg_φ l.1 l.2).memLp_dy)
    (fun l ↦ (reg_f (-l.1) (neg_ne_zero.mpr l.2)).memLp_g) (summable_zeroFluxTerm hflux)
    (A := A) (B := B)
    (fun l ↦ by
      have hfk : yNorm D (fk (-l.1)) ≤ Real.sqrt 2 * Real.sqrt (F_E (-l.1)) := by
        simpa using yNorm_neg_le_sqrt_rpow (p := 0) (q := 0) hα zero_le_two hFE_nn l
          fun k hk ↦ by simpa using hFE_yNorm k hk
      have huv := mul_le_mul (abs_ySupNorm_φ_le_Dω (ωk := ωk) hν.le l (reg_φ l.1 l.2)) hfk
        (yNorm_nonneg D _) (Real.sqrt_nonneg _)
      simpa [A, B, mul_assoc, mul_left_comm] using flux_sqrt_2m_step (m := m) (r := 0) l
        (Real.sqrt_nonneg 2) (by linarith) (huv.trans_eq (by rw [Real.rpow_zero, mul_one]; ring)))
    (fun _ ↦ by dsimp [A]; positivity) (fun _ ↦ by dsimp [B]; positivity) hA1.1 hB1.1
  rw [hA1.2, hB1.2, hFE_neg.2] at hcs
  simp only [zeroFluxPrim_def]
  exact (hcs.trans (mul_le_mul_of_nonneg_right (yNorm_dyFun_le_D0 hα g) (by positivity))).trans_eq
    (by ring)

private theorem convective_37_bound {D : VerticalDomain} {ν α m : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hm : 1 / 2 < m) {g : ℝ → ℝ}
    (hdyy_mem : MemLp (dyyFun g) 2 D.measure)
    {φk ωk fk : ℤ → ℝ → ℂ} (hflux : ZeroFluxRegular D φk fk)
    (reg_φ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (φk k))
    (reg_f : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (fk k))
    (hlap : ∀ k : ℤ, k ≠ 0 → ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    {F_E : ℤ → ℝ} (hFE_nn : ∀ k : ℤ, k ≠ 0 → 0 ≤ F_E k)
    (hFE_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * F_E k.1)
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hFE_yNorm : ∀ k : ℤ, k ≠ 0 → yNormSq D (fk k) ≤ 2 * F_E k)
    (hFE_dyFun : ∀ k : ℤ, k ≠ 0 →
      α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun (fk k)) ≤ 512 * F_E k) :
    α ^ (1 / 2 : ℝ) * |∫ y, dyyFun g y * (modeAdvect φk fk 0 y).re ∂D.measure| ≤
      (2 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) + Real.sqrt 512 * α ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) *
        Real.sqrt (zeroOmegaDissipation D α g) *
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) := by
  have htsum_d := modeAdvect_zero_eq_tsum_deriv hflux
  have hcongr : ∫ y, dyyFun g y * (modeAdvect φk fk 0 y).re ∂D.measure =
      ∫ y, dyyFun g y * (∑' l : {l : ℤ // l ≠ 0},
        zeroFluxDerivTerm φk fk l y).re ∂D.measure := by
    congr 1; ext y; rw [(htsum_d y).1]
  let Dω : ℤ → ℝ := fun k ↦ modeOmegaDissipation D ν k (ωk k) (φk k)
  have hcs := tsum_flux_pair_scaled (m := m) (c₁ := 2 * ν ^ (-(1 / 4 : ℝ)))
    (c₂ := Real.sqrt 512 * α ^ (-(1 / 4 : ℝ))) hdyy_mem (by positivity) (by positivity)
    (fun l ↦ memLp_top_of_memLp_dy (reg_φ l.1 l.2).diff_dy (reg_φ l.1 l.2).memLp_dy
      (dyFun_dyFun (φk l.1) ▸ (reg_φ l.1 l.2).memLp_dyy))
    (fun l ↦ memLp_top_of_memLp_dy (reg_φ l.1 l.2).diff_g (reg_φ l.1 l.2).memLp_g
      (reg_φ l.1 l.2).memLp_dy)
    (fun l ↦ (reg_f (-l.1) (neg_ne_zero.mpr l.2)).memLp_g)
    (fun l ↦ (reg_f (-l.1) (neg_ne_zero.mpr l.2)).memLp_dy)
    (fun y ↦ by
      simpa only [zeroFluxDerivTerm_def] using (htsum_d y).2)
    Dω F_E Dω F_E
    (fun k _ ↦ modeOmegaDissipation_nonneg hν.le k (ωk k) (φk k)) hFE_nn
    (fun k _ ↦ modeOmegaDissipation_nonneg hν.le k (ωk k) (φk k)) hFE_nn
    hsum_Dω hFE_sum hsum_Dω hFE_sum
    (fun l ↦ by
      have hfk : yNorm D (fk (-l.1)) ≤ Real.sqrt 2 * Real.sqrt (F_E (-l.1)) := by
        simpa using yNorm_neg_le_sqrt_rpow (p := 0) (q := 0) hα zero_le_two hFE_nn l
          fun k hk ↦ by simpa using hFE_yNorm k hk
      have huv := mul_le_mul (abs_ySupNorm_dyFun_le_Dω l hν (reg_φ l.1 l.2) (hlap l.1 l.2))
        hfk (yNorm_nonneg D _) (by positivity)
      refine flux_sqrt_2m_step (m := m) (r := 1 / 4) l (by positivity) (by linarith)
        (huv.trans_eq ?_)
      calc _ = (Real.sqrt 2 * Real.sqrt 2) * ν ^ (-(1 / 4 : ℝ)) * |(l.1 : ℝ)| ^ (1 / 4 : ℝ) *
            (Real.sqrt (Dω l.1) * Real.sqrt (F_E (-l.1))) := by dsimp [Dω]; ring
        _ = _ := by rw [Real.mul_self_sqrt zero_le_two])
    (fun l ↦ by
      have hp1 : (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
      have hp2 : (2 : ℝ) * (-(1 / 4 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
      have hdy_fk := yNorm_neg_le_sqrt_rpow (p := (1 / 4 : ℝ)) (q := (-(1 / 4 : ℝ))) hα
        (by norm_num : (0 : ℝ) ≤ 512) hFE_nn l (g := fun k ↦ dyFun (fk k)) fun k hk ↦ by
          rw [hp1, hp2]; exact hFE_dyFun k hk
      rw [show -(-(1 / 4 : ℝ)) = 1 / 4 by norm_num] at hdy_fk
      have huv := mul_le_mul (abs_ySupNorm_φ_le_Dω (ωk := ωk) hν.le l (reg_φ l.1 l.2)) hdy_fk
        (yNorm_nonneg D _) (by positivity)
      exact flux_sqrt_2m_step (m := m) (r := 1 / 4) l (by positivity) (by linarith)
        (huv.trans_eq (by dsimp only [Dω]; ring)))
  have ha1 : α ^ (1 / 2 : ℝ) * α ^ (-(3 / 4 : ℝ)) = α ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hα]; norm_num
  have ha2 : α ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) = α ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hα]; norm_num
  rw [hcongr]
  simp only [zeroFluxDerivTerm_def]
  refine (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right
    (yNorm_dyyFun_le_D0 hα g) (by positivity))) (Real.rpow_nonneg hα.le _)).trans_eq ?_
  calc α ^ (1 / 2 : ℝ) * ((α ^ (-(3 / 4 : ℝ)) * Real.sqrt (zeroOmegaDissipation D α g)) * _)
      = (2 * ν ^ (-(1 / 4 : ℝ)) * (α ^ (1 / 2 : ℝ) * α ^ (-(3 / 4 : ℝ))) +
          Real.sqrt 512 * ((α ^ (1 / 2 : ℝ) * α ^ (-(3 / 4 : ℝ))) * α ^ (-(1 / 4 : ℝ)))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) *
          Real.sqrt (zeroOmegaDissipation D α g) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * Dω k.1) := by ring
    _ = _ := by rw [ha1, ha2]

private theorem convective_39_bound {D : VerticalDomain} {ν α m : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hm : 1 / 2 < m) {g : ℝ → ℝ} (reg_g : ZeroModeRegular D g)
    {φk ωk fk : ℤ → ℝ → ℂ} (hflux : ZeroFluxRegular D φk fk)
    (reg_ω : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (reg_φ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (φk k))
    (reg_f : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (fk k))
    (hlap : ∀ k : ℤ, k ≠ 0 → ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hbdry_φ : ∀ l : ℤ, l ≠ 0 → ∀ y ∈ D.boundarySet, φk l y = 0)
    (hbdry_f : ∀ l : ℤ, l ≠ 0 → ∀ y ∈ D.boundarySet, fk l y = 0)
    {F_E F_D : ℤ → ℝ} (hFE_nn : ∀ k : ℤ, k ≠ 0 → 0 ≤ F_E k)
    (hFD_nn : ∀ k : ℤ, k ≠ 0 → 0 ≤ F_D k)
    (hFE_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * F_E k.1)
    (hFD_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * F_D k.1)
    (hsum_Eω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1))
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hFE_y_mul : ∀ k : ℤ, k ≠ 0 →
      α ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y : ℝ ↦ (y : ℂ) * fk k y) ≤ 2048 * F_E k)
    (hFD_y_dy : ∀ k : ℤ, k ≠ 0 →
      α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk k) y) ≤ F_D k)
    (hint_y2 : Integrable (fun y ↦
      y ^ 2 * dyFun g y * dyFun (fun y' ↦ (modeAdvect φk fk 0 y').re) y) D.measure) :
    (1 / 2 : ℝ) * |∫ y, (y ^ 2 * dyFun g y) *
        dyFun (fun y' ↦ (modeAdvect φk fk 0 y').re) y ∂D.measure| ≤
      96 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) *
          Real.sqrt (zeroOmegaDissipation D α g) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) +
        ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) *
          Real.sqrt (zeroOmegaDissipation D α g) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1) := by
  have htsum_d := modeAdvect_zero_eq_tsum_deriv hflux
  let D₀ := zeroOmegaDissipation D α g
  let h : ℝ → ℝ := fun y ↦ 2 * dyFun g y + y * dyyFun g y
  have hh_mem : MemLp h 2 D.measure := (reg_g.memLp_dy.const_mul 2).add reg_g.memLp_y_dyy
  have hh_norm : yNorm D h ≤ 3 * α ^ (-(1 / 2 : ℝ)) * Real.sqrt D₀ := by
    have h2y : yNorm D (fun y ↦ 2 * dyFun g y) = 2 * yNorm D (dyFun g) := by
      rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
      have hf : (fun y ↦ ‖2 * dyFun g y‖ ^ 2) = fun y ↦ 2 ^ 2 * ‖dyFun g y‖ ^ 2 := funext fun y ↦ by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num), mul_pow]
      rw [hf, integral_const_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    calc yNorm D h ≤ yNorm D (fun y ↦ 2 * dyFun g y) + yNorm D (fun y ↦ y * dyyFun g y) :=
          yNorm_add_le_real (reg_g.memLp_dy.const_mul 2) reg_g.memLp_y_dyy
      _ = 2 * yNorm D (dyFun g) + yNorm D (fun y ↦ y * dyyFun g y) := by rw [h2y]
      _ ≤ 2 * (α ^ (-(1 / 2 : ℝ)) * Real.sqrt D₀) + α ^ (-(1 / 2 : ℝ)) * Real.sqrt D₀ :=
          add_le_add (mul_le_mul_of_nonneg_left (yNorm_dyFun_le_D0 hα g) zero_le_two)
            (yNorm_y_dyyFun_le_D0 (D := D) hα g)
      _ = 3 * α ^ (-(1 / 2 : ℝ)) * Real.sqrt D₀ := by ring
  rw [← abs_neg, integral_y2_dy_dyAdvect_eq hflux reg_g.toZeroModeDecay reg_g.diff_dy hbdry_φ
    hbdry_f hint_y2]
  have hcongr : ∫ y, (2 * dyFun g y + y * dyyFun g y) * (y * (modeAdvect φk fk 0 y).re) ∂D.measure =
      ∫ y, h y * (∑' l : {l : ℤ // l ≠ 0},
        (Complex.I * (l.1 : ℂ) * dyFun (φk l.1) y * ((y : ℂ) * fk (-l.1) y) +
          Complex.I * (l.1 : ℂ) * φk l.1 y * ((y : ℂ) * dyFun (fk (-l.1)) y))).re ∂D.measure := by
    congr 1; ext y
    have hy_sum : y * (modeAdvect φk fk 0 y).re = (∑' l : {l : ℤ // l ≠ 0},
        (Complex.I * (l.1 : ℂ) * dyFun (φk l.1) y * ((y : ℂ) * fk (-l.1) y) +
          Complex.I * (l.1 : ℂ) * φk l.1 y * ((y : ℂ) * dyFun (fk (-l.1)) y))).re := by
      rw [(htsum_d y).1, ← Complex.re_ofReal_mul, ← tsum_mul_left (a := (y : ℂ))]
      congr 1; congr 1; ext l; rw [zeroFluxDerivTerm_def]; ring
    rw [hy_sum]
  let Dω : ℤ → ℝ := fun k ↦ modeOmegaDissipation D ν k (ωk k) (φk k)
  let Eω : ℤ → ℝ := fun k ↦ modeOmegaEnergy D ν k (ωk k) (φk k)
  have hcs := tsum_flux_pair_scaled (m := m) (c₁ := 64 * ν ^ (-(1 / 4 : ℝ)) * α ^ (1 / 4 : ℝ))
    (c₂ := (1 / 10 : ℝ) * ν ^ (1 / 4 : ℝ) * α ^ (-(1 / 4 : ℝ))) hh_mem
    (by positivity) (by positivity)
    (fun l ↦ memLp_top_of_memLp_dy (reg_φ l.1 l.2).diff_dy (reg_φ l.1 l.2).memLp_dy
      (dyFun_dyFun (φk l.1) ▸ (reg_φ l.1 l.2).memLp_dyy))
    (fun l ↦ memLp_top_of_memLp_dy (reg_φ l.1 l.2).diff_g (reg_φ l.1 l.2).memLp_g
      (reg_φ l.1 l.2).memLp_dy)
    (fun l ↦ (reg_f (-l.1) (neg_ne_zero.mpr l.2)).memLp_y_g)
    (fun l ↦ (reg_f (-l.1) (neg_ne_zero.mpr l.2)).memLp_y_dy)
    (fun y ↦ ((htsum_d y).2.mul_left (y : ℂ)).congr fun l ↦ by
      rw [zeroFluxDerivTerm_def]; ring)
    Dω F_E Eω F_D (fun k _ ↦ modeOmegaDissipation_nonneg hν.le k (ωk k) (φk k)) hFE_nn
    (fun k hk ↦ modeOmegaEnergy_nonneg hν hk (reg_ω k hk).memLp_y_g (reg_ω k hk).memLp_dy) hFD_nn
    hsum_Dω hFE_sum hsum_Eω hFD_sum
    (fun l ↦ by
      have hl_pos : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
      have hp1 : (2 : ℝ) * (-(1 / 4 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
      have hp2 : (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
      have h_yfk := yNorm_neg_le_sqrt_rpow (p := (-(1 / 4 : ℝ))) (q := (1 / 4 : ℝ)) hα
        (by norm_num : (0 : ℝ) ≤ 2048) hFE_nn l (g := fun k y ↦ (y : ℂ) * fk k y) fun k hk ↦ by
          rw [hp1, hp2]; exact hFE_y_mul k hk
      rw [show -(-(1 / 4 : ℝ)) = 1 / 4 by norm_num] at h_yfk
      have huv := mul_le_mul (abs_ySupNorm_dyFun_le_Dω l hν (reg_φ l.1 l.2) (hlap l.1 l.2))
        h_yfk (yNorm_nonneg D _) (by positivity)
      have h64 : Real.sqrt 2 * Real.sqrt 2048 = 64 := by
        rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 2048 = 64 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      refine flux_sqrt_2m_step (m := m) (r := 0) l (by positivity) (by linarith) ?_
      rw [Real.rpow_zero, mul_one]
      exact huv.trans_eq (by
        calc _ = (Real.sqrt 2 * Real.sqrt 2048) * ν ^ (-(1 / 4 : ℝ)) * α ^ (1 / 4 : ℝ) *
                (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (-(1 / 4 : ℝ))) *
                (Real.sqrt (Dω l.1) * Real.sqrt (F_E (-l.1))) := by dsimp [Dω]; ring
          _ = _ := by rw [h64, rpow_quarter_cancel hl_pos, mul_one]))
    (fun l ↦ by
      have hl_pos : 0 < |(l.1 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr l.2)
      have hp : (2 : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
      have h_ydyfk := yNorm_neg_le_sqrt_rpow (p := (1 / 4 : ℝ)) (q := (1 / 4 : ℝ)) hα
        zero_le_one hFD_nn l (g := fun k y ↦ (y : ℂ) * dyFun (fk k) y) fun k hk ↦ by
          rw [hp, one_mul]; exact hFD_y_dy k hk
      rw [Real.sqrt_one, one_mul] at h_ydyfk
      have huv := mul_le_mul (abs_ySupNorm_φ_le_Eω l hν (reg_ω l.1 l.2).toModeProfileDecay
        (reg_φ l.1 l.2)) h_ydyfk (yNorm_nonneg D _) (by positivity)
      refine flux_sqrt_2m_step (m := m) (r := 0) l (by positivity) (by linarith) ?_
      rw [Real.rpow_zero, mul_one]
      exact huv.trans_eq (by
        calc _ = (1 / 10 : ℝ) * ν ^ (1 / 4 : ℝ) * α ^ (-(1 / 4 : ℝ)) *
                (|(l.1 : ℝ)| ^ (1 / 4 : ℝ) * |(l.1 : ℝ)| ^ (-(1 / 4 : ℝ))) *
                (Real.sqrt (Eω l.1) * Real.sqrt (F_D (-l.1))) := by dsimp [Eω]; ring
          _ = _ := by rw [rpow_quarter_cancel hl_pos, mul_one]))
  have ha1 : α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 4 : ℝ) = α ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hα]; norm_num
  have ha2 : α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 4 : ℝ)) = α ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hα]; norm_num
  rw [hcongr]
  have hstep : (1 / 2 : ℝ) * |∫ y, h y * (∑' l : {l : ℤ // l ≠ 0},
        (Complex.I * (l.1 : ℂ) * dyFun (φk l.1) y * ((y : ℂ) * fk (-l.1) y) +
          Complex.I * (l.1 : ℂ) * φk l.1 y * ((y : ℂ) * dyFun (fk (-l.1)) y))).re ∂D.measure| ≤
      96 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) * Real.sqrt D₀ *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * Dω k.1) +
        (3 / 20 : ℝ) * ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * Eω k.1) * Real.sqrt D₀ *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1) := by
    calc (1 / 2 : ℝ) * |∫ y, h y * (∑' l : {l : ℤ // l ≠ 0},
            (Complex.I * (l.1 : ℂ) * dyFun (φk l.1) y * ((y : ℂ) * fk (-l.1) y) +
              Complex.I * (l.1 : ℂ) * φk l.1 y *
                ((y : ℂ) * dyFun (fk (-l.1)) y))).re ∂D.measure|
        ≤ (1 / 2 : ℝ) * ((3 * α ^ (-(1 / 2 : ℝ)) * Real.sqrt D₀) *
            (64 * ν ^ (-(1 / 4 : ℝ)) * α ^ (1 / 4 : ℝ) *
                Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * Dω k.1) *
                Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) +
              (1 / 10 : ℝ) * ν ^ (1 / 4 : ℝ) * α ^ (-(1 / 4 : ℝ)) *
                Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * Eω k.1) *
                Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1))) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hh_norm (by positivity)))
            (by norm_num)
      _ = 96 * ν ^ (-(1 / 4 : ℝ)) * (α ^ (-(1 / 2 : ℝ)) * α ^ (1 / 4 : ℝ)) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) * Real.sqrt D₀ *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * Dω k.1) +
          (3 / 20 : ℝ) * ν ^ (1 / 4 : ℝ) * (α ^ (-(1 / 2 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * Eω k.1) * Real.sqrt D₀ *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1) := by ring
      _ = _ := by rw [ha1, ha2]
  dsimp only [D₀, Dω, Eω] at hstep
  have hle3 : (3 / 20 : ℝ) * ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) *
      Real.sqrt (zeroOmegaDissipation D α g) *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1) ≤
      ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) *
      Real.sqrt (zeroOmegaDissipation D α g) *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1) := by
    have hmul : (3 / 20 : ℝ) * (ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) *
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) *
        Real.sqrt (zeroOmegaDissipation D α g) *
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1)) ≤
        1 * (ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) *
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) *
        Real.sqrt (zeroOmegaDissipation D α g) *
        Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (by ring_nf at hmul ⊢; exact hmul)
  exact hstep.trans (add_le_add le_rfl hle3)

theorem zeroMode_scalar_balance {D : VerticalDomain} {ν α m : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hm : 1 / 2 < m)
    {f₀ : ℝ → ℝ → ℝ} {φk ωk fk : ℤ → ℝ → ℂ}
    (ht_f₀ : TimeDiffL2Real D f₀)
    (ht_dy_f₀ : TimeDiffL2Real D (fun s ↦ dyFun (f₀ s)))
    (ht_y_dy_f₀ : TimeDiffL2Real D (fun s y ↦ y * dyFun (f₀ s) y))
    {t : ℝ} (ht : 0 ≤ t) (hreg_f₀ : ZeroModeRegular D (f₀ t))
    (hdiff_dt : Differentiable ℝ (fun y ↦ deriv (fun s ↦ f₀ s y) t))
    (hdt_dy : ∀ y : ℝ,
      deriv (fun s ↦ dyFun (f₀ s) y) t = dyFun (fun y' ↦ deriv (fun s ↦ f₀ s y') t) y)
    (hf₀_eq : ∀ y ∈ D.domainSet,
      deriv (fun s ↦ f₀ s y) t - α * dyyFun (f₀ t) y = -(modeAdvect φk fk 0 y).re)
    (hflux : ZeroFluxRegular D φk fk)
    (reg_ω : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (ωk k))
    (reg_φ : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (φk k))
    (reg_f : ∀ k : ℤ, k ≠ 0 → ModeProfileRegular D (fk k))
    (hlap : ∀ k : ℤ, k ≠ 0 → ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y)
    (hbdry_φ : ∀ l : ℤ, l ≠ 0 → ∀ y ∈ D.boundarySet, φk l y = 0)
    (hbdry_f : ∀ l : ℤ, l ≠ 0 → ∀ y ∈ D.boundarySet, fk l y = 0)
    {F_E F_D : ℤ → ℝ} (hFE_nn : ∀ k : ℤ, k ≠ 0 → 0 ≤ F_E k)
    (hFD_nn : ∀ k : ℤ, k ≠ 0 → 0 ≤ F_D k)
    (hFE_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * F_E k.1)
    (hFD_sum : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * F_D k.1)
    (hsum_Eω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1))
    (hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1))
    (hFE_yNorm : ∀ k : ℤ, k ≠ 0 → yNormSq D (fk k) ≤ 2 * F_E k)
    (hFE_dyFun : ∀ k : ℤ, k ≠ 0 →
      α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(1 / 2 : ℝ)) * yNormSq D (dyFun (fk k)) ≤ 512 * F_E k)
    (hFE_y_mul : ∀ k : ℤ, k ≠ 0 →
      α ^ (-(1 / 2 : ℝ)) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y : ℝ ↦ (y : ℂ) * fk k y) ≤ 2048 * F_E k)
    (hFD_y_dy : ∀ k : ℤ, k ≠ 0 →
      α ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (1 / 2 : ℝ) *
        yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun (fk k) y) ≤ F_D k)
    (hint_y2 : Integrable (fun y ↦
      y ^ 2 * dyFun (f₀ t) y * dyFun (fun y' ↦ (modeAdvect φk fk 0 y').re) y) D.measure) :
    ∃ S₀ : ℝ,
      HasDerivWithinAt (fun s ↦ zeroOmegaEnergy D α (f₀ s)) S₀ (Set.Ici 0) t ∧
      S₀ + (1 / 2 : ℝ) * zeroOmegaDissipation D α (f₀ t) ≤
        (25 * α ^ (-(1 / 2 : ℝ)) + 98 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) *
            Real.sqrt (zeroOmegaDissipation D α (f₀ t)) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
              |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) +
          ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
              |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) *
            Real.sqrt (zeroOmegaDissipation D α (f₀ t)) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1) := by
  let g : ℝ → ℝ := f₀ t
  let A : ℝ → ℝ := fun y ↦ (modeAdvect φk fk 0 y).re
  let dt_g : ℝ → ℝ := fun y ↦ deriv (fun s ↦ f₀ s y) t
  have hdt_info := timeDiffL2Real_deriv_re ht_f₀ ht
  have htdy_info := timeDiffL2Real_deriv_re ht_dy_f₀ ht
  have hdE := (((ht_f₀.hasDerivWithinAt_yNormSq ht).const_mul 2).add
    (ht_y_dy_f₀.hasDerivWithinAt_yNormSq ht)).add
    ((ht_dy_f₀.hasDerivWithinAt_yNormSq ht).const_mul (2 * α ^ (1 / 2 : ℝ))) |>.const_mul
    (1 / 4 : ℝ)
  refine ⟨_, hdE.congr (fun s _ ↦ by simp only [Pi.add_apply, zeroOmegaEnergy_def])
    (by simp only [Pi.add_apply, zeroOmegaEnergy_def]), ?_⟩
  have hdt_eq : ∀ y ∈ D.domainSet, dt_g y = α * dyyFun g y - A y := fun y hy ↦ by
    have h := hf₀_eq y hy; dsimp only [dt_g, g, A] at h ⊢; linarith
  have hI1 : ∫ y, g y * dt_g y ∂D.measure =
      -α * yNormSq D (dyFun g) - ∫ y, g y * A y ∂D.measure := by
    have hc : ∫ y, g y * dt_g y ∂D.measure =
        ∫ y, (α * (g y * dyyFun g y) - g y * A y) ∂D.measure := by
      rw [VerticalDomain.measure_def]
      exact setIntegral_congr_fun D.measurableSet_domainSet fun y hy ↦ by rw [hdt_eq y hy]; ring
    have hibp := integral_dyFun_mul_eq_neg hreg_f₀.diff_g hreg_f₀.diff_dy hreg_f₀.memLp_g
      hreg_f₀.memLp_dy hreg_f₀.memLp_dy (dyFun_dyFun g ▸ hreg_f₀.memLp_dyy)
      fun y hy ↦ Or.inl (hreg_f₀.bdry_zero y hy)
    have hsq : ∫ y, dyFun g y * dyFun g y ∂D.measure = yNormSq D (dyFun g) := by
      rw [yNormSq_def]; congr 1; ext y; rw [Real.norm_eq_abs, sq_abs, sq]
    rw [dyFun_dyFun] at hibp
    rw [hc, integral_sub
        ((integrable_mul_of_memLp_real hreg_f₀.memLp_g hreg_f₀.memLp_dyy).const_mul α)
        (integrable_mul_of_memLp_real hreg_f₀.memLp_g hflux.memLp_advect),
      integral_const_mul,
      (by linarith : ∫ y, g y * dyyFun g y ∂D.measure = -yNormSq D (dyFun g))]; ring
  have hdt_dy_fn : (fun y ↦ deriv (fun s ↦ dyFun (f₀ s) y) t) = dyFun dt_g := funext hdt_dy
  have hI2 : α ^ (1 / 2 : ℝ) * ∫ y, dyFun g y * deriv (fun s ↦ dyFun (f₀ s) y) t ∂D.measure =
      -(α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g)) +
        α ^ (1 / 2 : ℝ) * ∫ y, dyyFun g y * A y ∂D.measure := by
    have hibp : ∫ y, dyyFun g y * dt_g y ∂D.measure =
        -∫ y, dyFun g y * dyFun dt_g y ∂D.measure := by
      have h0 := integral_dyFun_mul_eq_neg hreg_f₀.diff_dy hdiff_dt hreg_f₀.memLp_dy hdt_info.1
        (dyFun_dyFun g ▸ hreg_f₀.memLp_dyy) (hdt_dy_fn ▸ htdy_info.1) fun y hy ↦ Or.inr (by
          change dt_g y = 0
          rw [hdt_eq y (D.boundarySet_subset_domainSet hy), hreg_f₀.bdry_dyy_zero y hy,
            show A y = (modeAdvect φk fk 0 y).re from rfl,
            modeAdvect_zero_bdry_zero hbdry_φ hbdry_f hy, mul_zero, sub_zero])
      simpa only [dyFun_dyFun] using h0
    have hibp' : ∫ y, dyFun g y * dyFun dt_g y ∂D.measure =
        -∫ y, dyyFun g y * dt_g y ∂D.measure := by
      linarith [hibp]
    have hsq : ∫ y, dyyFun g y * dyyFun g y ∂D.measure = yNormSq D (dyyFun g) := by
      rw [yNormSq_def]; congr 1; ext y; rw [Real.norm_eq_abs, sq_abs, sq]
    have hcon : ∫ y, dyyFun g y * dt_g y ∂D.measure =
        ∫ y, (α * (dyyFun g y * dyyFun g y) - dyyFun g y * A y) ∂D.measure := by
      rw [VerticalDomain.measure_def]
      exact setIntegral_congr_fun D.measurableSet_domainSet fun y hy ↦ by rw [hdt_eq y hy]; ring
    have hc : ∫ y, dyyFun g y * dt_g y ∂D.measure =
        α * yNormSq D (dyyFun g) - ∫ y, dyyFun g y * A y ∂D.measure := by
      rw [hcon, integral_sub
          ((integrable_mul_of_memLp_real hreg_f₀.memLp_dyy hreg_f₀.memLp_dyy).const_mul α)
          (integrable_mul_of_memLp_real hreg_f₀.memLp_dyy hflux.memLp_advect),
        integral_const_mul, hsq]
    have hα32 : α ^ (1 / 2 : ℝ) * α = α ^ (3 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one α]
      rw [← Real.rpow_add hα]; norm_num
    simp_rw [hdt_dy]; change α ^ (1 / 2 : ℝ) * ∫ y, dyFun g y * dyFun dt_g y ∂D.measure = _
    rw [hibp', hc, mul_neg, mul_sub, ← mul_assoc, hα32]; ring
  have hI3 : ∫ y, (y * dyFun g y) * deriv (fun s ↦ y * dyFun (f₀ s) y) t ∂D.measure ≤
      -α * yNormSq D (fun y ↦ y * dyyFun g y) + α * yNormSq D (dyFun g) -
        ∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure := by
    have hd_ymul : ∀ y : ℝ, deriv (fun s ↦ y * dyFun (f₀ s) y) t = y * dyFun dt_g y := fun y ↦ by
      rw [← hdt_dy y]; exact ((htdy_info.2 y).hasDerivAt.const_mul y).deriv
    have hdy_dt_dom : ∀ y ∈ D.domainSet, dyFun dt_g y = α * dyFun (dyyFun g) y - dyFun A y :=
      fun y hy ↦ by
        rw [dyFun_apply, deriv_eq_of_eqOn_domainSet_real D hdiff_dt
          ((hreg_f₀.diff_dyy.const_mul α).sub hflux.diff_advect) hdt_eq hy]
        exact (((hreg_f₀.diff_dyy y).hasDerivAt.const_mul α).sub
          (hflux.diff_advect y).hasDerivAt).congr_deriv
          (by rw [← dyFun_apply, ← dyFun_apply]) |>.deriv
    have hcon' : ∫ y, (y * dyFun g y) * deriv (fun s ↦ y * dyFun (f₀ s) y) t ∂D.measure =
        ∫ y, (α * ((y ^ 2 * dyFun g y) * dyFun (dyyFun g) y) -
          (y ^ 2 * dyFun g y) * dyFun A y) ∂D.measure := by
      rw [VerticalDomain.measure_def]
      exact setIntegral_congr_fun D.measurableSet_domainSet fun y hy ↦ by
        rw [hd_ymul y, hdy_dt_dom y hy]; ring
    rw [hcon', integral_sub (hreg_f₀.integrable_y2_dy_dyyy.const_mul α) hint_y2,
      integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left (integral_y_sq_dyFun_mul_dyyy_le hreg_f₀) hα.le]
  have hb36 := convective_36_bound hν hα hm hreg_f₀ hflux reg_φ reg_f hbdry_φ hFE_nn hFE_sum
    hsum_Dω hFE_yNorm
  have hb37 := convective_37_bound hν hα hm hreg_f₀.memLp_dyy hflux reg_φ reg_f hlap hFE_nn
    hFE_sum hsum_Dω hFE_yNorm hFE_dyFun
  have hb39 := convective_39_bound hν hα hm hreg_f₀ hflux reg_ω reg_φ reg_f hlap hbdry_φ hbdry_f
    hFE_nn hFD_nn hFE_sum hFD_sum hsum_Eω hsum_Dω hFE_y_mul hFD_y_dy hint_y2
  have hc25 : Real.sqrt 2 + Real.sqrt 512 ≤ 25 := by
    have hmul : Real.sqrt 2 * Real.sqrt 512 = 32 := by
      rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 512 = 32 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    nlinarith [Real.sq_sqrt zero_le_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 512),
      Real.sqrt_nonneg 2, Real.sqrt_nonneg 512]
  have hcoef : Real.sqrt 2 * α ^ (-(1 / 2 : ℝ)) +
      (2 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) + Real.sqrt 512 * α ^ (-(1 / 2 : ℝ))) +
      96 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) ≤
      25 * α ^ (-(1 / 2 : ℝ)) + 98 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) := by
    have ha25 := mul_le_mul_of_nonneg_right hc25 (Real.rpow_nonneg hα.le (-(1 / 2 : ℝ)))
    calc Real.sqrt 2 * α ^ (-(1 / 2 : ℝ)) +
          (2 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) + Real.sqrt 512 * α ^ (-(1 / 2 : ℝ))) +
          96 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))
        = (Real.sqrt 2 + Real.sqrt 512) * α ^ (-(1 / 2 : ℝ)) +
            98 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ 25 * α ^ (-(1 / 2 : ℝ)) + 98 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) :=
          add_le_add ha25 le_rfl
  have hterm : 0 ≤ Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) *
      Real.sqrt (zeroOmegaDissipation D α g) *
      Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
        |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) := by positivity
  have hα32_nn : 0 ≤ (1 / 2 : ℝ) * (α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g)) :=
    mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hα.le _) (yNormSq_nonneg D _))
  have hcomb : (1 / 4 : ℝ) * (2 * (2 * ∫ y, g y * dt_g y ∂D.measure) +
        2 * ∫ y, (y * dyFun g y) * deriv (fun s ↦ y * dyFun (f₀ s) y) t ∂D.measure +
        2 * α ^ (1 / 2 : ℝ) * (2 * ∫ y, dyFun g y * deriv (fun s ↦ dyFun (f₀ s) y) t ∂D.measure)) =
      ∫ y, g y * dt_g y ∂D.measure +
        (1 / 2 : ℝ) * ∫ y, (y * dyFun g y) * deriv (fun s ↦ y * dyFun (f₀ s) y) t ∂D.measure +
        α ^ (1 / 2 : ℝ) * ∫ y, dyFun g y * deriv (fun s ↦ dyFun (f₀ s) y) t ∂D.measure := by ring
  have h1_abs : -(∫ y, g y * A y ∂D.measure) ≤ |∫ y, g y * A y ∂D.measure| := neg_le_abs _
  have h2_abs : α ^ (1 / 2 : ℝ) * ∫ y, dyyFun g y * A y ∂D.measure ≤
      α ^ (1 / 2 : ℝ) * |∫ y, dyyFun g y * A y ∂D.measure| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hα.le _)
  have h3_abs : (1 / 2 : ℝ) * (-(∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure)) ≤
      (1 / 2 : ℝ) * |∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure| :=
    mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
  have hsum_le : (1 / 4 : ℝ) * (2 * (2 * ∫ y, g y * dt_g y ∂D.measure) +
        2 * ∫ y, (y * dyFun g y) * deriv (fun s ↦ y * dyFun (f₀ s) y) t ∂D.measure +
        2 * α ^ (1 / 2 : ℝ) * (2 * ∫ y, dyFun g y * deriv (fun s ↦ dyFun (f₀ s) y) t ∂D.measure)) +
      (1 / 2 : ℝ) * zeroOmegaDissipation D α g ≤
      |∫ y, g y * A y ∂D.measure| + α ^ (1 / 2 : ℝ) * |∫ y, dyyFun g y * A y ∂D.measure| +
        (1 / 2 : ℝ) * |∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure| := by
    rw [hcomb, hI1, hI2, zeroOmegaDissipation_def]
    have hI3' := mul_le_mul_of_nonneg_left hI3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have heq1 : (-α * yNormSq D (dyFun g) - ∫ y, g y * A y ∂D.measure) +
          (1 / 2 : ℝ) * (-α * yNormSq D (fun y ↦ y * dyyFun g y) + α * yNormSq D (dyFun g) -
            ∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure) +
          (-(α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g)) +
            α ^ (1 / 2 : ℝ) * ∫ y, dyyFun g y * A y ∂D.measure) +
          (1 / 2 : ℝ) * (α * yNormSq D (dyFun g) + α * yNormSq D (fun y ↦ y * dyyFun g y) +
            α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g)) =
        (-(∫ y, g y * A y ∂D.measure) + α ^ (1 / 2 : ℝ) * ∫ y, dyyFun g y * A y ∂D.measure +
            (1 / 2 : ℝ) * (-(∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure))) -
          (1 / 2 : ℝ) * (α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g)) := by ring
    calc (-α * yNormSq D (dyFun g) - ∫ y, g y * A y ∂D.measure) +
          (1 / 2 : ℝ) * ∫ y, (y * dyFun g y) * deriv (fun s ↦ y * dyFun (f₀ s) y) t ∂D.measure +
          (-(α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g)) +
            α ^ (1 / 2 : ℝ) * ∫ y, dyyFun g y * A y ∂D.measure) +
          (1 / 2 : ℝ) * (α * yNormSq D (dyFun g) + α * yNormSq D (fun y ↦ y * dyyFun g y) +
            α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g))
        ≤ (-α * yNormSq D (dyFun g) - ∫ y, g y * A y ∂D.measure) +
            (1 / 2 : ℝ) * (-α * yNormSq D (fun y ↦ y * dyyFun g y) + α * yNormSq D (dyFun g) -
              ∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure) +
            (-(α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g)) +
              α ^ (1 / 2 : ℝ) * ∫ y, dyyFun g y * A y ∂D.measure) +
            (1 / 2 : ℝ) * (α * yNormSq D (dyFun g) + α * yNormSq D (fun y ↦ y * dyyFun g y) +
              α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g)) :=
          add_le_add (add_le_add (add_le_add le_rfl hI3') le_rfl) le_rfl
      _ = (-(∫ y, g y * A y ∂D.measure) + α ^ (1 / 2 : ℝ) * ∫ y, dyyFun g y * A y ∂D.measure +
              (1 / 2 : ℝ) * (-(∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure))) -
            (1 / 2 : ℝ) * (α ^ (3 / 2 : ℝ) * yNormSq D (dyyFun g)) := heq1
      _ ≤ -(∫ y, g y * A y ∂D.measure) + α ^ (1 / 2 : ℝ) * ∫ y, dyyFun g y * A y ∂D.measure +
            (1 / 2 : ℝ) * (-(∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure)) :=
          sub_le_self _ hα32_nn
      _ ≤ |∫ y, g y * A y ∂D.measure| + α ^ (1 / 2 : ℝ) * |∫ y, dyyFun g y * A y ∂D.measure| +
            (1 / 2 : ℝ) * |∫ y, (y ^ 2 * dyFun g y) * dyFun A y ∂D.measure| :=
          add_le_add (add_le_add h1_abs h2_abs) h3_abs
  dsimp only [g, A] at hsum_le ⊢
  calc (1 / 4 : ℝ) * (2 * (2 * ∫ y, f₀ t y * dt_g y ∂D.measure) +
          2 * ∫ y, (y * dyFun (f₀ t) y) * deriv (fun s ↦ y * dyFun (f₀ s) y) t ∂D.measure +
          2 * α ^ (1 / 2 : ℝ) * (2 * ∫ y, dyFun (f₀ t) y *
            deriv (fun s ↦ dyFun (f₀ s) y) t ∂D.measure)) +
        (1 / 2 : ℝ) * zeroOmegaDissipation D α (f₀ t)
      ≤ |∫ y, f₀ t y * (modeAdvect φk fk 0 y).re ∂D.measure| +
          α ^ (1 / 2 : ℝ) * |∫ y, dyyFun (f₀ t) y * (modeAdvect φk fk 0 y).re ∂D.measure| +
          (1 / 2 : ℝ) * |∫ y, (y ^ 2 * dyFun (f₀ t) y) *
            dyFun (fun y' ↦ (modeAdvect φk fk 0 y').re) y ∂D.measure| := hsum_le
    _ ≤ (Real.sqrt 2 * α ^ (-(1 / 2 : ℝ)) +
            (2 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ)) + Real.sqrt 512 * α ^ (-(1 / 2 : ℝ))) +
            96 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) *
          Real.sqrt (zeroOmegaDissipation D α (f₀ t)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) +
          ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) *
          Real.sqrt (zeroOmegaDissipation D α (f₀ t)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1) :=
        (add_le_add (add_le_add hb36 hb37) hb39).trans_eq (by ring)
    _ ≤ (25 * α ^ (-(1 / 2 : ℝ)) + 98 * ν ^ (-(1 / 4 : ℝ)) * α ^ (-(1 / 4 : ℝ))) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_E k.1) *
          Real.sqrt (zeroOmegaDissipation D α (f₀ t)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1)) +
          ν ^ (1 / 4 : ℝ) * α ^ (-(3 / 4 : ℝ)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0},
            |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) *
          Real.sqrt (zeroOmegaDissipation D α (f₀ t)) *
          Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * F_D k.1) := by
        refine add_le_add ?_ le_rfl
        have hstep := mul_le_mul_of_nonneg_right hcoef hterm
        dsimp only [g] at hstep
        simpa only [mul_assoc] using hstep

end Papers.arxiv_2610_07598
