module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_28186.CommonTheta
public import Papers.arxiv_2610_28186.OneFactorBoundary
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Quartic Slices and Duplication Identities

Formalization of Section 7.2 (`lem:quartic-slices`) and the elementary duplication identities
(`eq:l1-classical-identities`, `eq:l1-hadamard-table`, `eq:quartic-fixed-sum`,
`eq:l2-duplication`) of `arXiv:2610.28186`.

## Main declarations

- `phiSeries`, `phiNegSeries`, `thetaT0`, `scalarA`, `scalarB`, `scalarAlpha`, `scalarBeta`,
  `scalarK`, `scalarL`, `scalarK2`, `scalarL2`, `scalarV`, `scalarG`, `scalarQ2`, `scalarQ3`,
  `halfP3AddM3`, `halfP3SubM3`: common scalar theta and Euler series.
- `psiSeries_sq_eq`, `phiSeries_sq_eq`, `eulerE_mul_psiSeries`, `phiSeries_eq_alpha_add`,
  `phiNegSeries_eq_alpha_sub`, `scalarA_sq_eq`, `scalarB_sq_eq`, `two_mul_thetaT0_sq_eq`:
  classical theta and duplication identities.
- `coeffU_thetaS_pow_four_odd`, `coeffU_thetaS_pow_four_even`, `coeffU_zero_thetaU_4_0`,
  `coeffU_zero_thetaU_4_2`, `coeffU_zero_thetaU_4_4`, `coeffU_one_thetaU_4_0`,
  `coeffU_one_thetaU_4_2`, `coeffU_one_thetaU_4_4`, `coeffU_neg_one_thetaU_4_0`,
  `coeffU_neg_one_thetaU_4_2`, `coeffU_neg_one_thetaU_4_4`:
  Lemma `lem:quartic-slices` and Hadamard table (`eq:l1-hadamard-table`).

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 7:
  Lemma `lem:quartic-slices` and Equation `eq:l2-duplication`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Section 7.2: Classical quartic slices and duplication identities -/

/-- Ramanujan's theta series $\phi(x) = \sum_{r \in \mathbb{Z}} x^{r^2}$. -/
noncomputable def phiSeries : SeriesZ := ramanujanPhi ℤ
/-- Definitional formula for `phiSeries`. -/
lemma phiSeries_def : phiSeries = ramanujanPhi ℤ := by rfl

/-- Alternating theta series $\phi(-x) = \sum_{r \in \mathbb{Z}} (-x)^{r^2}$. -/
noncomputable def phiNegSeries : SeriesZ :=
  PowerSeries.mk fun n ↦ (-1 : ℤ) ^ n * phiSeries.coeff n
/-- Definitional formula for `phiNegSeries`. -/
lemma phiNegSeries_def :
    phiNegSeries = PowerSeries.mk fun n ↦ (-1 : ℤ) ^ n * phiSeries.coeff n := by rfl

/-- Dilated triangular theta series $T_0(x) = \psi(x^2)$. -/
noncomputable def thetaT0 : SeriesZ := expand 2 (NeZero.ne 2) psiSeries
/-- Definitional formula for `thetaT0`. -/
lemma thetaT0_def : thetaT0 = expand 2 (NeZero.ne 2) psiSeries := by rfl

/-- Common scalar theta series $a(x) = \phi(x^2) = \vartheta_0(x)$. -/
noncomputable def scalarA : SeriesZ := theta0
/-- Definitional formula for `scalarA`. -/
lemma scalarA_def : scalarA = theta0 := by rfl

/-- Common scalar theta series $b(x) = 2\psi(x^4) = \vartheta_1(x)$. -/
noncomputable def scalarB : SeriesZ := theta1
/-- Definitional formula for `scalarB`. -/
lemma scalarB_def : scalarB = theta1 := by rfl

/-- Common scalar theta series $\alpha(x) = A_0(x) = \phi(x^4)$. -/
noncomputable def scalarAlpha : SeriesZ := expand 4 (NeZero.ne 4) phiSeries
/-- Definitional formula for `scalarAlpha`. -/
lemma scalarAlpha_def : scalarAlpha = expand 4 (NeZero.ne 4) phiSeries := by rfl

/-- Common scalar theta series $\beta(x) = B_0(x) = 2\psi(x^8)$. -/
noncomputable def scalarBeta : SeriesZ := 2 * expand 8 (NeZero.ne 8) psiSeries
/-- Definitional formula for `scalarBeta`. -/
lemma scalarBeta_def : scalarBeta = 2 * expand 8 (NeZero.ne 8) psiSeries := by rfl

/-- Theta difference $K(x) = a(x) - x b(x)$. -/
noncomputable def scalarK : SeriesZ := scalarA - X * scalarB
/-- Definitional formula for `scalarK`. -/
lemma scalarK_def : scalarK = scalarA - X * scalarB := by rfl

/-- Theta difference $L(x) = b(x) - a(x)$. -/
noncomputable def scalarL : SeriesZ := scalarB - scalarA
/-- Definitional formula for `scalarL`. -/
lemma scalarL_def : scalarL = scalarB - scalarA := by rfl

/-- Dilated theta difference $K_2(x) = \alpha(x) - x^2 \beta(x)$. -/
noncomputable def scalarK2 : SeriesZ := scalarAlpha - X ^ 2 * scalarBeta
/-- Definitional formula for `scalarK2`. -/
lemma scalarK2_def : scalarK2 = scalarAlpha - X ^ 2 * scalarBeta := by rfl

/-- Dilated theta difference $L_2(x) = \beta(x) - \alpha(x)$. -/
noncomputable def scalarL2 : SeriesZ := scalarBeta - scalarAlpha
/-- Definitional formula for `scalarL2`. -/
lemma scalarL2_def : scalarL2 = scalarBeta - scalarAlpha := by rfl

/-- Compensated Euler quotient $V(x) = K(x) / E(x) + x$. -/
noncomputable def scalarV : SeriesZ := scalarK * eulerEInv + X
/-- Definitional formula for `scalarV`. -/
lemma scalarV_def : scalarV = scalarK * eulerEInv + X := by rfl

/-- Euler quotient $G(x) = L(x) / E(x)$. -/
noncomputable def scalarG : SeriesZ := scalarL * eulerEInv
/-- Definitional formula for `scalarG`. -/
lemma scalarG_def : scalarG = scalarL * eulerEInv := by rfl

/-- Tail Euler product $Q_2(x) = \prod_{n \ge 2} (1 - x^n)^{-1}$. -/
noncomputable def scalarQ2 : SeriesZ := eulerProd (fun k ↦ if 2 ≤ k then 1 else 0)
/-- Definitional formula for `scalarQ2`. -/
lemma scalarQ2_def : scalarQ2 = eulerProd (fun k ↦ if 2 ≤ k then 1 else 0) := by rfl

/-- Tail Euler product $Q_3(x) = \prod_{n \ge 3} (1 - x^n)^{-1}$. -/
noncomputable def scalarQ3 : SeriesZ := eulerProd (fun k ↦ if 3 ≤ k then 1 else 0)
/-- Definitional formula for `scalarQ3`. -/
lemma scalarQ3_def : scalarQ3 = eulerProd (fun k ↦ if 3 ≤ k then 1 else 0) := by rfl

/-- Exact integer series $(P^3 + M^3)/2 = \alpha(\alpha^2 + 3x^2\beta^2)$ in $\mathbb{Z}[[x]]$. -/
noncomputable def halfP3AddM3 : SeriesZ :=
  scalarAlpha * (scalarAlpha ^ 2 + 3 * X ^ 2 * scalarBeta ^ 2)
/-- Definitional formula for `halfP3AddM3`. -/
lemma halfP3AddM3_def :
    halfP3AddM3 = scalarAlpha * (scalarAlpha ^ 2 + 3 * X ^ 2 * scalarBeta ^ 2) := by rfl

/-- Exact integer series $(P^3 - M^3)/2 = x\beta(3\alpha^2 + x^2\beta^2)$ in $\mathbb{Z}[[x]]$. -/
noncomputable def halfP3SubM3 : SeriesZ :=
  X * scalarBeta * (3 * scalarAlpha ^ 2 + X ^ 2 * scalarBeta ^ 2)
/-- Definitional formula for `halfP3SubM3`. -/
lemma halfP3SubM3_def :
    halfP3SubM3 = X * scalarBeta * (3 * scalarAlpha ^ 2 + X ^ 2 * scalarBeta ^ 2) := by rfl

lemma isNonnegZ_phiSeries : IsNonnegZ phiSeries :=
  isNonnegZ_iff.mpr fun n ↦ by rw [phiSeries_def, coeff_ramanujanPhi]; split_ifs <;> norm_num

lemma isNonnegZ_thetaT0 : IsNonnegZ thetaT0 := by
  rw [thetaT0_def]; exact isNonnegZ_expand (NeZero.ne 2) isNonnegZ_psiSeries

lemma isNonnegZ_scalarA : IsNonnegZ scalarA := by rw [scalarA_def]; exact isNonnegZ_theta0

lemma isNonnegZ_scalarB : IsNonnegZ scalarB := by rw [scalarB_def]; exact isNonnegZ_theta1

lemma isNonnegZ_scalarAlpha : IsNonnegZ scalarAlpha := by
  rw [scalarAlpha_def]; exact isNonnegZ_expand (NeZero.ne 4) isNonnegZ_phiSeries

lemma isNonnegZ_scalarBeta : IsNonnegZ scalarBeta := by
  rw [scalarBeta_def]
  exact isNonnegZ_mul (isNonnegZ_natCast 2) (isNonnegZ_expand (NeZero.ne 8) isNonnegZ_psiSeries)

lemma isNonnegZ_scalarQ2 : IsNonnegZ scalarQ2 := by
  rw [scalarQ2_def]; exact isNonnegZ_eulerProd _

lemma isNonnegZ_scalarQ3 : IsNonnegZ scalarQ3 := by
  rw [scalarQ3_def]; exact isNonnegZ_eulerProd _

private lemma expand_expand_Z {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (f : SeriesZ) :
    expand p hp (expand q hq f) = expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_expand_mul, mul_assoc, coeff_expand_mul, coeff_expand_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ h]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [coeff_expand_mul]
      exact coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact coeff_expand_of_not_dvd p hp _ hp'

private lemma phiNegSeries_eq_rescale : phiNegSeries = rescale (-1) phiSeries := by
  ext n; rw [phiNegSeries_def, PowerSeries.coeff_mk, coeff_rescale]

/-- Two-core Euler product identity (`eq:l1-classical-identities`):
$E(x) \psi(x) = E(x^2)^2$. -/
theorem eulerE_mul_psiSeries : eulerE * psiSeries = eulerD ^ 2 := by
  rw [eulerE_def, psiSeries_def, eulerD_def, eulerE_def]
  exact pentagonalSeries_mul_ramanujanPsi (R := ℤ)

/-- Duplication identity (`eq:l1-classical-identities`): $\psi(x)^2 = \phi(x) \psi(x^2)$. -/
theorem psiSeries_sq_eq : psiSeries ^ 2 = phiSeries * thetaT0 := by
  have h1 : eulerE * psiSeries = eulerD ^ 2 := eulerE_mul_psiSeries
  have h2 : eulerD * thetaT0 = expand 4 (NeZero.ne 4) eulerE ^ 2 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) h1
    rw [map_mul, map_pow, ← thetaT0_def] at h
    simpa only [eulerD_def, expand_expand_Z] using h
  have h3 : phiSeries * eulerE ^ 2 * expand 4 (NeZero.ne 4) eulerE ^ 2 = eulerD ^ 5 := by
    rw [phiSeries_def, eulerE_def, eulerD_def, eulerE_def]
    exact ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ℤ)
  have hmul : (eulerE ^ 2 * eulerD) * psiSeries ^ 2 =
      (eulerE ^ 2 * eulerD) * (phiSeries * thetaT0) := by
    calc (eulerE ^ 2 * eulerD) * psiSeries ^ 2
        = (eulerE * psiSeries) ^ 2 * eulerD := by ring
      _ = eulerD ^ 5 := by rw [h1]; ring
      _ = phiSeries * eulerE ^ 2 * expand 4 (NeZero.ne 4) eulerE ^ 2 := h3.symm
      _ = phiSeries * eulerE ^ 2 * (eulerD * thetaT0) := by rw [h2]
      _ = (eulerE ^ 2 * eulerD) * (phiSeries * thetaT0) := by ring
  calc psiSeries ^ 2
      = ((eulerEInv ^ 2 * eulerDInv) * (eulerE ^ 2 * eulerD)) * psiSeries ^ 2 := by
        rw [show (eulerEInv ^ 2 * eulerDInv) * (eulerE ^ 2 * eulerD) =
            (eulerEInv * eulerE) ^ 2 * (eulerDInv * eulerD) by ring,
          eulerEInv_mul_eulerE, eulerDInv_mul_eulerD]; ring
    _ = (eulerEInv ^ 2 * eulerDInv) * ((eulerE ^ 2 * eulerD) * (phiSeries * thetaT0)) := by
        rw [mul_assoc, hmul]
    _ = ((eulerEInv * eulerE) ^ 2 * (eulerDInv * eulerD)) * (phiSeries * thetaT0) := by ring
    _ = phiSeries * thetaT0 := by rw [eulerEInv_mul_eulerE, eulerDInv_mul_eulerD]; ring

/-- $2$-dissection of $\phi(x)$ (`eq:l2-duplication`): $\phi(x) = \alpha(x) + x \beta(x)$. -/
theorem phiSeries_eq_alpha_add : phiSeries = scalarAlpha + X * scalarBeta := by
  conv_lhs => rw [phiSeries_def, ramanujanPhi_eq_expand_four_add (R := ℤ)]
  rw [scalarAlpha_def, scalarBeta_def, phiSeries_def, psiSeries_def, two_nsmul]; ring

/-- Signed $2$-dissection (`eq:l2-duplication`): $\phi(-x) = \alpha(x) - x \beta(x)$. -/
theorem phiNegSeries_eq_alpha_sub : phiNegSeries = scalarAlpha - X * scalarBeta := by
  have hres_even : ∀ {m : ℕ} (hm : m ≠ 0) (f : SeriesZ), Even m →
      rescale (-1) (expand m hm f) = expand m hm f := fun {m} hm f hev ↦ by
    ext n; rw [coeff_rescale]; by_cases hd : m ∣ n
    · obtain ⟨k, rfl⟩ := hd; rw [(hev.mul_right k).neg_one_pow, one_mul]
    · rw [coeff_expand_of_not_dvd m hm f hd, mul_zero]
  rw [phiNegSeries_eq_rescale, phiSeries_eq_alpha_add, map_add, map_mul, rescale_X,
    scalarAlpha_def, scalarBeta_def, map_mul, map_ofNat,
    hres_even (NeZero.ne 4) _ ⟨2, rfl⟩, hres_even (NeZero.ne 8) _ ⟨4, rfl⟩]
  simp [sub_eq_add_neg]

/-- Exact integer relation $2 \cdot \mathrm{halfP3AddM3} = \phi(x)^3 + \phi(-x)^3$. -/
theorem two_mul_halfP3AddM3 : 2 * halfP3AddM3 = phiSeries ^ 3 + phiNegSeries ^ 3 := by
  rw [halfP3AddM3_def, phiSeries_eq_alpha_add, phiNegSeries_eq_alpha_sub]; ring

/-- Exact integer relation $2 \cdot \mathrm{halfP3SubM3} = \phi(x)^3 - \phi(-x)^3$. -/
theorem two_mul_halfP3SubM3 : 2 * halfP3SubM3 = phiSeries ^ 3 - phiNegSeries ^ 3 := by
  rw [halfP3SubM3_def, phiSeries_eq_alpha_add, phiNegSeries_eq_alpha_sub]; ring

private lemma coeff_phiSeries_eq_sum_int (n : ℕ) :
    phiSeries.coeff n =
      ∑ r ∈ Icc (-(n : ℤ)) (n : ℤ), if r ^ 2 = (n : ℤ) then (1 : ℤ) else 0 := by
  have h := coeff_theta0_eq_sum_int (2 * n)
  rw [theta0_def, coeff_expand_mul] at h; rw [phiSeries_def, h]
  refine (sum_subset (Icc_subset_Icc (by omega : -((2 * n : ℕ) : ℤ) ≤ -(n : ℤ))
    (by omega : (n : ℤ) ≤ ((2 * n : ℕ) : ℤ))) fun r _ hr ↦
    ite_eq_right_iff.mpr fun heq ↦ False.elim (by
      apply hr; rw [mem_Icc]; push_cast at heq; constructor <;> nlinarith)).symm.trans ?_
  exact sum_congr rfl fun r _ ↦ by
    simp only [show 2 * r ^ 2 = ((2 * n : ℕ) : ℤ) ↔ r ^ 2 = (n : ℤ) by push_cast; omega]

private lemma coeff_sq_of_indicator {f : SeriesZ} {L : ℕ → ℤ} {val : ℤ → ℤ}
    (hf : ∀ m, f.coeff m = ∑ r ∈ Icc (L m) (m : ℤ), if val r = (m : ℤ) then (1 : ℤ) else 0)
    (hLanti : ∀ {m n : ℕ}, m ≤ n → L n ≤ L m)
    (hP : ∀ (m : ℕ) (r : ℤ), val r = (m : ℤ) → L m ≤ r ∧ r ≤ (m : ℤ))
    (hnn : ∀ r, 0 ≤ val r) (n : ℕ) :
    (f ^ 2).coeff n =
      ∑ p ∈ Icc (L n) (n : ℤ) ×ˢ Icc (L n) (n : ℤ),
        if val p.1 + val p.2 = (n : ℤ) then (1 : ℤ) else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  have hsub : ∀ {m : ℕ}, m ≤ n → f.coeff m =
      ∑ r ∈ Icc (L n) (n : ℤ), if val r = (m : ℤ) then (1 : ℤ) else 0 := fun {m} hm ↦ by
    rw [hf m]
    exact sum_subset (Icc_subset_Icc (hLanti hm) (by omega)) fun r _ hr ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hr (mem_Icc.mpr (hP m r h)))
  have h1 : ∑ x ∈ antidiagonal n, f.coeff x.1 * f.coeff x.2 =
      ∑ x ∈ antidiagonal n, ∑ p ∈ Icc (L n) (n : ℤ) ×ˢ Icc (L n) (n : ℤ),
        if val p.1 = (x.1 : ℤ) ∧ val p.2 = (x.2 : ℤ) then (1 : ℤ) else 0 :=
    sum_congr rfl fun x hx ↦ by
      have := mem_antidiagonal.mp hx
      rw [hsub (by omega : x.1 ≤ n), hsub (by omega : x.2 ≤ n), sum_mul_sum, ← sum_product']
      exact sum_congr rfl fun p _ ↦ by
        by_cases h1' : val p.1 = x.1 <;> by_cases h2' : val p.2 = x.2 <;> simp [h1', h2']
  rw [h1, sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  have h1nn := hnn p.1; have h2nn := hnn p.2
  by_cases h : val p.1 + val p.2 = (n : ℤ)
  · simp only [h, ↓reduceIte]
    rw [sum_eq_single ((val p.1).toNat, (val p.2).toNat)
      (fun x _ hne ↦ ite_eq_right_iff.mpr fun ⟨_, _⟩ ↦
        False.elim (hne (Prod.ext (by omega) (by omega))))
      (fun hnot ↦ False.elim (hnot (mem_antidiagonal.mpr (by omega))))]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨by omega, by omega⟩)
  · simp only [h, ↓reduceIte]
    exact sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun ⟨_, _⟩ ↦
      False.elim (by have := mem_antidiagonal.mp hx; omega)

/-- Classical addition identity (`eq:l1-classical-identities`):
$\phi(x)^2 = \phi(x^2)^2 + 4x \psi(x^4)^2 = a^2 + x b^2$. -/
theorem phiSeries_sq_eq : phiSeries ^ 2 = scalarA ^ 2 + X * scalarB ^ 2 := by
  ext n
  have hnnB : ∀ r : ℤ, 0 ≤ 2 * r * (r + 1) := fun r ↦ by
    rcases le_or_gt r (-1) with h | h <;> nlinarith
  have hlhs := coeff_sq_of_indicator (f := phiSeries) (L := fun m ↦ -(m : ℤ))
    (val := fun r ↦ r ^ 2) coeff_phiSeries_eq_sum_int (fun hm ↦ by omega)
    (fun _ _ _ ↦ ⟨by nlinarith, by nlinarith⟩) sq_nonneg n
  have hA : (scalarA ^ 2).coeff n =
      ∑ q ∈ Icc (-(n : ℤ)) (n : ℤ) ×ˢ Icc (-(n : ℤ)) (n : ℤ),
        if 2 * q.1 ^ 2 + 2 * q.2 ^ 2 = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [scalarA_def]
    exact coeff_sq_of_indicator (f := theta0) (L := fun m ↦ -(m : ℤ))
      (val := fun r ↦ 2 * r ^ 2) coeff_theta0_eq_sum_int (fun hm ↦ by omega)
      (fun _ _ _ ↦ ⟨by nlinarith, by nlinarith⟩) (fun _ ↦ by nlinarith) n
  have hB : (X * scalarB ^ 2).coeff n =
      ∑ q ∈ Icc (-(n : ℤ) - 1) (n : ℤ) ×ˢ Icc (-(n : ℤ) - 1) (n : ℤ),
        if 2 * q.1 * (q.1 + 1) + 2 * q.2 * (q.2 + 1) + 1 = (n : ℤ) then (1 : ℤ) else 0 := by
    rw [scalarB_def, ← pow_one (X : SeriesZ), coeff_X_pow_mul']
    by_cases hn1 : 1 ≤ n
    · simp only [hn1, ↓reduceIte]
      rw [coeff_sq_of_indicator (f := theta1) (L := fun m ↦ -(m : ℤ) - 1)
        (val := fun r ↦ 2 * r * (r + 1)) coeff_theta1_eq_sum_int (fun hm ↦ by omega)
        (fun _ _ _ ↦ ⟨by nlinarith, by nlinarith⟩) hnnB (n - 1)]
      refine (sum_subset (product_subset_product
          (Icc_subset_Icc (by omega : -(n : ℤ) - 1 ≤ -((n - 1 : ℕ) : ℤ) - 1)
            (by omega : ((n - 1 : ℕ) : ℤ) ≤ (n : ℤ)))
          (Icc_subset_Icc (by omega : -(n : ℤ) - 1 ≤ -((n - 1 : ℕ) : ℤ) - 1)
            (by omega : ((n - 1 : ℕ) : ℤ) ≤ (n : ℤ)))) fun q _ hq ↦ ite_eq_right_iff.mpr fun h ↦
          False.elim (by
            apply hq; rw [mem_product, mem_Icc, mem_Icc]
            have := hnnB q.1; have := hnnB q.2
            exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩)).trans ?_
      exact sum_congr rfl fun q _ ↦ by
        simp only [show (2 * q.1 * (q.1 + 1) + 2 * q.2 * (q.2 + 1) = ((n - 1 : ℕ) : ℤ)) ↔
          (2 * q.1 * (q.1 + 1) + 2 * q.2 * (q.2 + 1) + 1 = (n : ℤ)) by omega]
    · simp only [hn1, ↓reduceIte]; symm
      exact sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun _ ↦ False.elim (by
        have := hnnB q.1; have := hnnB q.2; omega)
  rw [map_add, hlhs, hA, hB,
    ← sum_filter_add_sum_filter_not (s := Icc (-(n : ℤ)) (n : ℤ) ×ˢ Icc (-(n : ℤ)) (n : ℤ))
      (p := fun p : ℤ × ℤ ↦ Even (p.1 + p.2))]
  congr 1
  · refine sum_bij_ne_zero (fun p _ _ ↦ ((p.1 + p.2) / 2, (p.1 - p.2) / 2)) ?_ ?_ ?_ ?_
    · intro p hp hne
      have h1 : p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) := by by_contra h; exact hne (by simp [h])
      obtain ⟨k, hk⟩ := (mem_filter.mp hp).2
      have hsq : 2 * k ^ 2 + 2 * (p.1 - k) ^ 2 = (n : ℤ) := by
        rw [show p.2 = 2 * k - p.1 by omega] at h1; linarith
      rw [mem_product, mem_Icc, mem_Icc, show (p.1 + p.2) / 2 = k by omega,
        show (p.1 - p.2) / 2 = p.1 - k by omega]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · intro p₁ hp₁ _ p₂ hp₂ _ heq
      obtain ⟨k₁, _⟩ := (mem_filter.mp hp₁).2; obtain ⟨k₂, _⟩ := (mem_filter.mp hp₂).2
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2; exact Prod.ext (by omega) (by omega)
    · intro q _ hqne
      have hq : 2 * q.1 ^ 2 + 2 * q.2 ^ 2 = (n : ℤ) := by by_contra h; exact hqne (by simp [h])
      have hp : (q.1 + q.2) ^ 2 + (q.1 - q.2) ^ 2 = (n : ℤ) := by linarith
      exact ⟨(q.1 + q.2, q.1 - q.2), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
        ⟨by nlinarith, by nlinarith⟩, mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩, ⟨q.1, by ring⟩⟩,
        by simp [hp], Prod.ext (by omega) (by omega)⟩
    · intro p hp hne
      have h1 : p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) := by by_contra h; exact hne (by simp [h])
      obtain ⟨k, _⟩ := (mem_filter.mp hp).2
      have h2 : 2 * ((p.1 + p.2) / 2) ^ 2 + 2 * ((p.1 - p.2) / 2) ^ 2 = (n : ℤ) := by
        rw [show (p.1 + p.2) / 2 = k by omega, show (p.1 - p.2) / 2 = p.1 - k by omega]
        rw [show p.2 = 2 * k - p.1 by omega] at h1; linarith
      simp [h1, h2]
  · refine sum_bij_ne_zero (fun p _ _ ↦ ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)) ?_ ?_ ?_ ?_
    · intro p hp hne
      have h1 : p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) := by by_contra h; exact hne (by simp [h])
      obtain ⟨k, _⟩ := Int.not_even_iff_odd.mp (mem_filter.mp hp).2
      have hsq : 2 * k * (k + 1) + 2 * (p.1 - k - 1) * ((p.1 - k - 1) + 1) + 1 = (n : ℤ) := by
        rw [show p.2 = 2 * k + 1 - p.1 by omega] at h1; linarith
      have := hnnB k; have := hnnB (p.1 - k - 1)
      rw [mem_product, mem_Icc, mem_Icc, show (p.1 + p.2 - 1) / 2 = k by omega,
        show (p.1 - p.2 - 1) / 2 = p.1 - k - 1 by omega]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    · intro p₁ hp₁ _ p₂ hp₂ _ heq
      obtain ⟨k₁, _⟩ := Int.not_even_iff_odd.mp (mem_filter.mp hp₁).2
      obtain ⟨k₂, _⟩ := Int.not_even_iff_odd.mp (mem_filter.mp hp₂).2
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2; exact Prod.ext (by omega) (by omega)
    · intro q _ hqne
      have hq : 2 * q.1 * (q.1 + 1) + 2 * q.2 * (q.2 + 1) + 1 = (n : ℤ) := by
        by_contra h; exact hqne (by simp [h])
      have hp : (q.1 + q.2 + 1) ^ 2 + (q.1 - q.2) ^ 2 = (n : ℤ) := by linarith
      exact ⟨(q.1 + q.2 + 1, q.1 - q.2), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
        ⟨by nlinarith, by nlinarith⟩, mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩⟩,
        Int.not_even_iff_odd.mpr ⟨q.1, by ring⟩⟩,
        by simp [hp], Prod.ext (by omega) (by omega)⟩
    · intro p hp hne
      have h1 : p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) := by by_contra h; exact hne (by simp [h])
      obtain ⟨k, _⟩ := Int.not_even_iff_odd.mp (mem_filter.mp hp).2
      have h2 : 2 * ((p.1 + p.2 - 1) / 2) * (((p.1 + p.2 - 1) / 2) + 1) +
          2 * ((p.1 - p.2 - 1) / 2) * (((p.1 - p.2 - 1) / 2) + 1) + 1 = (n : ℤ) := by
        rw [show (p.1 + p.2 - 1) / 2 = k by omega, show (p.1 - p.2 - 1) / 2 = p.1 - k - 1 by omega]
        rw [show p.2 = 2 * k + 1 - p.1 by omega] at h1; linarith
      simp [h1, h2]

/-- Duplication identity (`eq:l2-duplication`): $a^2 = \alpha^2 + x^2 \beta^2$. -/
theorem scalarA_sq_eq : scalarA ^ 2 = scalarAlpha ^ 2 + X ^ 2 * scalarBeta ^ 2 := by
  have h := congrArg (expand 2 (NeZero.ne 2)) phiSeries_sq_eq
  rw [map_pow, map_add, map_pow, map_mul, map_pow, expand_X] at h
  have hA : expand 2 (NeZero.ne 2) phiSeries = scalarA := by
    rw [scalarA_def, theta0_def, phiSeries_def]
  have hAA : expand 2 (NeZero.ne 2) scalarA = scalarAlpha := by
    rw [scalarA_def, theta0_def, scalarAlpha_def, phiSeries_def, expand_expand_Z]
  have hBB : expand 2 (NeZero.ne 2) scalarB = scalarBeta := by
    rw [scalarB_def, theta1_def, scalarBeta_def, psiSeries_def, map_mul, map_ofNat, expand_expand_Z]
  rw [hA, hAA, hBB] at h; exact h

/-- Duplication identity (`eq:l2-duplication`): $b^2 = 2 \alpha \beta$. -/
theorem scalarB_sq_eq : scalarB ^ 2 = 2 * scalarAlpha * scalarBeta := by
  have h := congrArg (expand 4 (NeZero.ne 4)) psiSeries_sq_eq
  rw [map_pow, map_mul, thetaT0_def, expand_expand_Z] at h
  rw [scalarB_def, theta1_def, scalarAlpha_def, scalarBeta_def, ← psiSeries_def]
  linear_combination 4 * h

/-- Duplication identity (`eq:l2-duplication`): $2 T_0^2 = a b$. -/
theorem two_mul_thetaT0_sq_eq : 2 * thetaT0 ^ 2 = scalarA * scalarB := by
  have h := congrArg (expand 2 (NeZero.ne 2)) psiSeries_sq_eq
  rw [map_pow, map_mul, thetaT0_def, expand_expand_Z] at h
  rw [thetaT0_def, scalarA_def, theta0_def, scalarB_def, theta1_def, ← phiSeries_def,
    ← psiSeries_def]
  linear_combination 2 * h

/-! #### Quartic fixed-sum formula and Hadamard table -/

private lemma coeff_psiSeries_eq_sum_int (m : ℕ) :
    psiSeries.coeff m =
      ∑ k ∈ Icc (-(m : ℤ)) (m : ℤ), if k * (2 * k - 1) = (m : ℤ) then (1 : ℤ) else 0 := by
  have huniq : ∀ k₁ k₂ : ℤ, k₁ * (2 * k₁ - 1) = (m : ℤ) → k₂ * (2 * k₂ - 1) = (m : ℤ) →
      k₁ = k₂ := fun k₁ k₂ h1 h2 ↦ by
    rcases mul_eq_zero.mp (show (k₁ - k₂) * (2 * k₁ + 2 * k₂ - 1) = 0 by linarith) with h | h <;>
      omega
  rw [psiSeries_def]; by_cases hex : ∃ r : ℕ, r * (r + 1) / 2 = m
  · obtain ⟨r, rfl⟩ := hex; rw [coeff_ramanujanPsi_tri]
    have h2tZ : 2 * ((r * (r + 1) / 2 : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k * (2 * k - 1) = ((r * (r + 1) / 2 : ℕ) : ℤ) := by
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hR : ((t + t : ℕ) : ℤ) = 2 * (t : ℤ) := by omega
        rw [hR] at h2tZ; exact ⟨-(t : ℤ), by linarith⟩
      · have hR : ((2 * t + 1 : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by omega
        rw [hR] at h2tZ; exact ⟨(t : ℤ) + 1, by linarith⟩
    symm
    rw [sum_eq_single k (fun j _ hjk ↦ ite_eq_right_iff.mpr fun h ↦
          False.elim (hjk (huniq j k h hk)))
      (fun hnot ↦ False.elim (hnot (mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩)))]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hk)
  · rw [coeff_ramanujanPsi_eq_zero ℤ fun r hr ↦ hex ⟨r, hr⟩]; symm
    refine sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦ False.elim ?_
    rcases le_or_gt k 0 with h | h
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, -k = (t : ℤ) := ⟨(-k).toNat, by omega⟩
      have h2tZ : 2 * (((2 * t) * (2 * t + 1) / 2 : ℕ) : ℤ) = (2 * t : ℤ) * (2 * t + 1) := by
        exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (2 * t)))
      exact hex ⟨2 * t, by
        exact_mod_cast (by nlinarith : (((2 * t) * (2 * t + 1) / 2 : ℕ) : ℤ) = m)⟩
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, k - 1 = (t : ℤ) := ⟨(k - 1).toNat, by omega⟩
      have h2tZ : 2 * (((2 * t + 1) * (2 * t + 1 + 1) / 2 : ℕ) : ℤ) =
          (2 * t + 1 : ℤ) * (2 * t + 2) := by
        exact_mod_cast
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (2 * t + 1)))
      exact hex ⟨2 * t + 1, by
        exact_mod_cast (by nlinarith : (((2 * t + 1) * (2 * t + 1 + 1) / 2 : ℕ) : ℤ) = m)⟩

private lemma coeff_expand_of_indicator {c : ℕ} (hc : c ≠ 0) {f : SeriesZ} {L : ℕ → ℤ}
    {val : ℤ → ℤ}
    (hf : ∀ m, f.coeff m = ∑ k ∈ Icc (L m) (m : ℤ), if val k = (m : ℤ) then (1 : ℤ) else 0)
    (hLanti : ∀ {m n : ℕ}, m ≤ n → L n ≤ L m) (hnn : ∀ k, 0 ≤ val k)
    (hbd : ∀ (m : ℕ) (k : ℤ), val k = (m : ℤ) → L m ≤ k ∧ k ≤ (m : ℤ)) {m N : ℕ} (hm : m ≤ N) :
    (expand c hc f).coeff m =
      ∑ k ∈ Icc (L N) (N : ℤ), if (c : ℤ) * val k = (m : ℤ) then (1 : ℤ) else 0 := by
  by_cases hd : c ∣ m
  · obtain ⟨r, rfl⟩ := hd; rw [coeff_expand_mul, hf r]
    have hrN : r ≤ N := le_trans (Nat.le_mul_of_pos_left r (Nat.pos_of_ne_zero hc)) hm
    refine (sum_subset (Icc_subset_Icc (hLanti hrN) (by omega : (r : ℤ) ≤ (N : ℤ))) fun k _ hk ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hk (mem_Icc.mpr (hbd r k h)))).trans ?_
    exact sum_congr rfl fun k _ ↦ by
      simp only [show val k = (r : ℤ) ↔ (c : ℤ) * val k = ((c * r : ℕ) : ℤ) by
        push_cast; exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ (by omega) h⟩]
  · rw [coeff_expand_of_not_dvd c hc f hd]; symm
    exact sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by
      have hk := hnn k
      have hmul : (c : ℤ) * ((val k).toNat : ℤ) = (m : ℤ) := by
        rw [Int.toNat_of_nonneg hk]; exact h
      exact hd ⟨(val k).toNat, by exact_mod_cast hmul.symm⟩)

private lemma thetaS_sq_support_le {n N : ℕ} (hn : n ≤ N) {J : ℤ}
    (hJ : ((thetaS ^ 2).coeff n).coeff J ≠ 0) : J ∈ Icc (-(N : ℤ) - 1) ((N : ℤ) + 1) := by
  rw [← coeff_coeffU, coeffU_thetaS_sq] at hJ
  have hnn : 0 ≤ J ^ 2 - J := by rcases le_or_gt J 0 with h | h <;> nlinarith
  split_ifs at hJ <;> rw [coeff_X_pow_mul'] at hJ
  · have hle : (J ^ 2 - J).toNat ≤ n := by by_contra h; exact hJ (by simp [h])
    have : J ^ 2 - J ≤ (N : ℤ) := by omega
    rw [mem_Icc]; constructor <;> nlinarith
  · have hle : (J ^ 2 - J).toNat + 1 ≤ n := by by_contra h; exact hJ (by simp [h])
    have : J ^ 2 - J + 1 ≤ (N : ℤ) := by omega
    rw [mem_Icc]; constructor <;> nlinarith

private lemma sum_Icc_X_pow_mul_eq {A B : ℤ} {g h : SeriesZ} {f : ℤ → ℕ} {N : ℕ}
    (hh : ∀ m ≤ N, h.coeff m = ∑ k ∈ Icc A B, if (f k : ℤ) = (m : ℤ) then (1 : ℤ) else 0) :
    (∑ k ∈ Icc A B, (X ^ f k * g).coeff N) = (h * g).coeff N := by
  rw [PowerSeries.coeff_mul]
  have h1 : ∑ x ∈ antidiagonal N, h.coeff x.1 * g.coeff x.2 =
      ∑ x ∈ antidiagonal N, ∑ k ∈ Icc A B, if (f k : ℤ) = (x.1 : ℤ) then g.coeff x.2 else 0 :=
    sum_congr rfl fun x hx ↦ by
      have := mem_antidiagonal.mp hx
      rw [hh x.1 (by omega), sum_mul]; exact sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  rw [h1, sum_comm]; refine sum_congr rfl fun k _ ↦ ?_; rw [coeff_X_pow_mul']
  by_cases hle : f k ≤ N
  · simp only [hle, ↓reduceIte]
    rw [sum_eq_single (f k, N - f k)
      (fun x hx hne ↦ ite_eq_right_iff.mpr fun _ ↦
        False.elim (by have := mem_antidiagonal.mp hx; exact hne (Prod.ext (by omega) (by omega))))
      (fun hnot ↦ False.elim (hnot (mem_antidiagonal.mpr (by omega))))]; simp
  · simp only [hle, ↓reduceIte]; symm
    exact sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun _ ↦
      False.elim (by have := mem_antidiagonal.mp hx; omega)

private lemma sum_thetaS_sq_parity_eq {S N d : ℕ} {p : ℤ → Prop} [DecidablePred p]
    {A B : ℤ} {g h : SeriesZ} {q : ℤ → ℤ} (hqnn : ∀ k, 0 ≤ q k)
    (toK fromK : ℤ → ℤ) (hleft : ∀ J, p J → fromK (toK J) = J)
    (hright : ∀ k, toK (fromK k) = k) (hp_from : ∀ k, p (fromK k))
    (hprod : ∀ k, coeffU (fromK k) (thetaS ^ 2) * coeffU ((S : ℤ) - fromK k) (thetaS ^ 2) =
      X ^ (q k + (d : ℤ)).toNat * g)
    (hbdK : ∀ k, q k + (d : ℤ) ≤ (N : ℤ) → A ≤ k ∧ k ≤ B)
    (hbdJ : ∀ k, q k + (d : ℤ) ≤ (N : ℤ) → -(N : ℤ) - 1 ≤ fromK k ∧ fromK k ≤ (N : ℤ) + 1)
    (hh : ∀ m ≤ N, h.coeff m = ∑ k ∈ Icc A B, if q k = (m : ℤ) then (1 : ℤ) else 0) :
    (∑ J ∈ (Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)).filter p,
        (coeffU J (thetaS ^ 2) * coeffU ((S : ℤ) - J) (thetaS ^ 2)).coeff N) =
      (X ^ d * h * g).coeff N := by
  have hbij : (∑ J ∈ (Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)).filter p,
      (coeffU J (thetaS ^ 2) * coeffU ((S : ℤ) - J) (thetaS ^ 2)).coeff N) =
      ∑ k ∈ Icc A B, ((X : SeriesZ) ^ (q k + (d : ℤ)).toNat * g).coeff N := by
    refine sum_bij_ne_zero (fun J _ _ ↦ toK J) ?_ ?_ ?_ ?_
    · intro J hJ hne
      rw [← hleft J (mem_filter.mp hJ).2, hprod, coeff_X_pow_mul'] at hne
      have hle : (q (toK J) + (d : ℤ)).toNat ≤ N := by by_contra hc; exact hne (by simp [hc])
      have := hqnn (toK J); exact mem_Icc.mpr (hbdK (toK J) (by omega))
    · intro J₁ hJ₁ _ J₂ hJ₂ _ heq
      rw [← hleft J₁ (mem_filter.mp hJ₁).2, ← hleft J₂ (mem_filter.mp hJ₂).2, heq]
    · intro k _ hkne; rw [coeff_X_pow_mul'] at hkne
      have hle : (q k + (d : ℤ)).toNat ≤ N := by by_contra hc; exact hkne (by simp [hc])
      have := hqnn k
      refine ⟨fromK k, mem_filter.mpr ⟨mem_Icc.mpr (hbdJ k (by omega)), hp_from k⟩, ?_, hright k⟩
      rw [hprod k, coeff_X_pow_mul']; exact hkne
    · intro J hJ _; conv_lhs => rw [← hleft J (mem_filter.mp hJ).2, hprod]
  rw [hbij]; refine sum_Icc_X_pow_mul_eq fun m hm ↦ ?_; rw [coeff_X_pow_mul']
  by_cases hdm : d ≤ m
  · simp only [hdm, ↓reduceIte, hh (m - d) (by omega)]
    exact sum_congr rfl fun k _ ↦ by
      have := hqnn k
      simp only [show q k = ((m - d : ℕ) : ℤ) ↔ (((q k + (d : ℤ)).toNat : ℕ) : ℤ) = (m : ℤ) by
        omega]
  · simp only [hdm, ↓reduceIte]; symm
    exact sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun _ ↦
      False.elim (by have := hqnn k; omega)

private lemma mul_X_pow_expand_eq {a b c : ℕ} {f g : SeriesZ} (h : a + b = c) :
    (X : SeriesZ) ^ a * f * (X ^ b * g) = X ^ c * (f * g) := by rw [← h, pow_add]; ring

private lemma mul_X_pow_sq_eq {a b c : ℕ} {f : SeriesZ} (h : a + b = c) :
    (X : SeriesZ) ^ a * f * (X ^ b * f) = X ^ c * f ^ 2 := by rw [← h, pow_add]; ring

private lemma coeff_expand2_alpha_Icc {m N : ℕ} (hm : m ≤ N) :
    (expand 2 (NeZero.ne 2) scalarAlpha).coeff m =
      ∑ k ∈ Icc (-(N : ℤ)) (N : ℤ), if 8 * k ^ 2 = (m : ℤ) then (1 : ℤ) else 0 := by
  rw [scalarAlpha_def, expand_expand_Z]
  exact coeff_expand_of_indicator (c := 8) (NeZero.ne 8) (L := fun n ↦ -(n : ℤ))
    (val := fun k ↦ k ^ 2) coeff_phiSeries_eq_sum_int (fun h ↦ by omega) sq_nonneg
    (fun _ _ _ ↦ ⟨by nlinarith, by nlinarith⟩) hm

private lemma coeff_expand2_beta_Icc {m N : ℕ} (hm : m ≤ N) :
    (expand 2 (NeZero.ne 2) scalarBeta).coeff m =
      ∑ k ∈ Icc (-(N : ℤ) - 1) (N : ℤ), if 8 * k * (k + 1) = (m : ℤ) then (1 : ℤ) else 0 := by
  rw [show expand 2 (NeZero.ne 2) scalarBeta = expand 4 (NeZero.ne 4) theta1 by
    rw [scalarBeta_def, theta1_def, map_mul, map_ofNat, map_mul, map_ofNat, psiSeries_def,
      expand_expand_Z, expand_expand_Z]]
  have h := coeff_expand_of_indicator (c := 4) (NeZero.ne 4) (L := fun n ↦ -(n : ℤ) - 1)
    (val := fun k ↦ 2 * k * (k + 1)) coeff_theta1_eq_sum_int (fun h ↦ by omega)
    (fun k ↦ by rcases le_or_gt k (-1) with h' | h' <;> nlinarith)
    (fun _ _ _ ↦ ⟨by nlinarith, by nlinarith⟩) hm
  simpa only [show ∀ k : ℤ, ((4 : ℕ) : ℤ) * (2 * k * (k + 1)) = 8 * k * (k + 1) by intro k; ring]
    using h

private lemma coeffU_zero_thetaS_pow_four :
    coeffU 0 (thetaS ^ 4) = expand 2 (NeZero.ne 2) halfP3AddM3 := by
  ext N
  rw [show (thetaS : SeriesUQ) ^ 4 = thetaS ^ 2 * thetaS ^ 2 by ring,
    coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_sq_support_le hn hh) 0,
    ← sum_filter_add_sum_filter_not (s := Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)) (p := Even)]
  have hEven := sum_thetaS_sq_parity_eq (S := 0) (N := N) (d := 0) (p := Even)
    (A := -(N : ℤ)) (B := (N : ℤ)) (g := expand 2 (NeZero.ne 2) (scalarA ^ 2))
    (h := expand 2 (NeZero.ne 2) scalarAlpha) (q := fun k ↦ 8 * k ^ 2)
    (fun _ ↦ by nlinarith) (fun J ↦ J / 2) (fun k ↦ 2 * k)
    (fun J ⟨_, _⟩ ↦ by omega) (fun _ ↦ by omega) (fun k ↦ ⟨k, by ring⟩)
    (fun k ↦ by
      rw [show ((0 : ℕ) : ℤ) = 0 by rfl, coeffU_thetaS_sq_even ⟨k, by ring⟩,
        coeffU_thetaS_sq_even ⟨-k, by ring⟩, scalarA_def, map_pow]
      refine mul_X_pow_sq_eq ?_
      have : 0 ≤ (2 * k) ^ 2 - 2 * k := by nlinarith
      have : 0 ≤ (0 - 2 * k) ^ 2 - (0 - 2 * k) := by nlinarith
      have : ((2 * k) ^ 2 - 2 * k) + ((0 - 2 * k) ^ 2 - (0 - 2 * k)) = 8 * k ^ 2 + 0 := by ring
      omega)
    (fun _ _ ↦ ⟨by nlinarith, by nlinarith⟩) (fun _ _ ↦ ⟨by nlinarith, by nlinarith⟩)
    (fun _ hm ↦ coeff_expand2_alpha_Icc hm)
  have hOdd := sum_thetaS_sq_parity_eq (S := 0) (N := N) (d := 4) (p := fun J ↦ ¬ Even J)
    (A := -(N : ℤ) - 1) (B := (N : ℤ)) (g := expand 2 (NeZero.ne 2) (scalarB ^ 2))
    (h := expand 2 (NeZero.ne 2) scalarBeta) (q := fun k ↦ 8 * k * (k + 1))
    (fun k ↦ by rcases le_or_gt k (-1) with h | h <;> nlinarith)
    (fun J ↦ (J - 1) / 2) (fun k ↦ 2 * k + 1)
    (fun J hJ ↦ by obtain ⟨_, _⟩ := Int.not_even_iff_odd.mp hJ; omega) (fun _ ↦ by omega)
    (fun k ↦ Int.not_even_iff_odd.mpr ⟨k, rfl⟩)
    (fun k ↦ by
      rw [show ((0 : ℕ) : ℤ) = 0 by rfl, coeffU_thetaS_sq_odd ⟨k, rfl⟩,
        coeffU_thetaS_sq_odd ⟨-k - 1, by ring⟩, scalarB_def, map_pow]
      refine mul_X_pow_sq_eq ?_
      have : 0 ≤ (2 * k + 1) ^ 2 - (2 * k + 1) := by nlinarith
      have : 0 ≤ (0 - (2 * k + 1)) ^ 2 - (0 - (2 * k + 1)) := by nlinarith
      have : ((2 * k + 1) ^ 2 - (2 * k + 1)) + 1 +
          (((0 - (2 * k + 1)) ^ 2 - (0 - (2 * k + 1))) + 1) = 8 * k * (k + 1) + 4 := by ring
      omega)
    (fun _ _ ↦ ⟨by nlinarith, by nlinarith⟩) (fun _ _ ↦ ⟨by nlinarith, by nlinarith⟩)
    (fun _ hm ↦ coeff_expand2_beta_Icc hm)
  simp only [Nat.cast_zero, pow_zero, one_mul] at hEven hOdd
  rw [hEven, hOdd, ← map_add]; congr 1
  have halg : scalarAlpha * scalarA ^ 2 + X ^ 2 * scalarBeta * scalarB ^ 2 = halfP3AddM3 := by
    rw [scalarA_sq_eq, scalarB_sq_eq, halfP3AddM3_def]; ring
  rw [← halg, map_add, map_mul, map_mul, map_mul,
    show expand 2 (NeZero.ne 2) ((X : SeriesZ) ^ 2) = X ^ 4 by rw [map_pow, expand_X, ← pow_mul]]

private lemma coeffU_two_thetaS_pow_four :
    coeffU 2 (thetaS ^ 4) = expand 2 (NeZero.ne 2) halfP3SubM3 := by
  ext N
  rw [show (thetaS : SeriesUQ) ^ 4 = thetaS ^ 2 * thetaS ^ 2 by ring,
    coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_sq_support_le hn hh) 2,
    ← sum_filter_add_sum_filter_not (s := Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)) (p := Even)]
  have hEven := sum_thetaS_sq_parity_eq (S := 2) (N := N) (d := 2) (p := Even)
    (A := -(N : ℤ) - 1) (B := (N : ℤ)) (g := expand 2 (NeZero.ne 2) (scalarA ^ 2))
    (h := expand 2 (NeZero.ne 2) scalarBeta) (q := fun k ↦ 8 * k * (k + 1))
    (fun k ↦ by rcases le_or_gt k (-1) with h | h <;> nlinarith)
    (fun J ↦ J / 2 - 1) (fun k ↦ 2 * k + 2)
    (fun J ⟨_, _⟩ ↦ by omega) (fun _ ↦ by omega) (fun k ↦ ⟨k + 1, by ring⟩)
    (fun k ↦ by
      rw [show ((2 : ℕ) : ℤ) = 2 by rfl, coeffU_thetaS_sq_even ⟨k + 1, by ring⟩,
        coeffU_thetaS_sq_even ⟨-k, by ring⟩, scalarA_def, map_pow]
      refine mul_X_pow_sq_eq ?_
      have : 0 ≤ (2 * k + 2) ^ 2 - (2 * k + 2) := by nlinarith
      have : 0 ≤ (2 - (2 * k + 2)) ^ 2 - (2 - (2 * k + 2)) := by nlinarith
      have : ((2 * k + 2) ^ 2 - (2 * k + 2)) + ((2 - (2 * k + 2)) ^ 2 - (2 - (2 * k + 2))) =
          8 * k * (k + 1) + 2 := by ring
      omega)
    (fun _ _ ↦ ⟨by nlinarith, by nlinarith⟩)
    (fun k hk ↦ ⟨by nlinarith, by
      have hk' : 8 * k * (k + 1) + 2 ≤ (N : ℤ) := by simpa using hk
      have : 0 ≤ 8 * k * (k + 1) := by rcases le_or_gt k (-1) with h | h <;> nlinarith
      rcases le_or_gt k 0 with h | h <;> nlinarith⟩)
    (fun _ hm ↦ coeff_expand2_beta_Icc hm)
  have hOdd := sum_thetaS_sq_parity_eq (S := 2) (N := N) (d := 2) (p := fun J ↦ ¬ Even J)
    (A := -(N : ℤ)) (B := (N : ℤ)) (g := expand 2 (NeZero.ne 2) (scalarB ^ 2))
    (h := expand 2 (NeZero.ne 2) scalarAlpha) (q := fun k ↦ 8 * k ^ 2)
    (fun _ ↦ by nlinarith) (fun J ↦ (J - 1) / 2) (fun k ↦ 2 * k + 1)
    (fun J hJ ↦ by obtain ⟨_, _⟩ := Int.not_even_iff_odd.mp hJ; omega) (fun _ ↦ by omega)
    (fun k ↦ Int.not_even_iff_odd.mpr ⟨k, rfl⟩)
    (fun k ↦ by
      rw [show ((2 : ℕ) : ℤ) = 2 by rfl, coeffU_thetaS_sq_odd ⟨k, rfl⟩,
        coeffU_thetaS_sq_odd ⟨-k, by ring⟩, scalarB_def, map_pow]
      refine mul_X_pow_sq_eq ?_
      have : 0 ≤ (2 * k + 1) ^ 2 - (2 * k + 1) := by nlinarith
      have : 0 ≤ (2 - (2 * k + 1)) ^ 2 - (2 - (2 * k + 1)) := by nlinarith
      have : ((2 * k + 1) ^ 2 - (2 * k + 1)) + 1 +
          (((2 - (2 * k + 1)) ^ 2 - (2 - (2 * k + 1))) + 1) = 8 * k ^ 2 + 2 := by ring
      omega)
    (fun _ _ ↦ ⟨by nlinarith, by nlinarith⟩) (fun _ _ ↦ ⟨by nlinarith, by nlinarith⟩)
    (fun _ hm ↦ coeff_expand2_alpha_Icc hm)
  simp only [Nat.cast_ofNat] at hEven hOdd
  rw [hEven, hOdd, ← map_add]; congr 1
  have halg : X * scalarBeta * scalarA ^ 2 + X * scalarAlpha * scalarB ^ 2 = halfP3SubM3 := by
    rw [scalarA_sq_eq, scalarB_sq_eq, halfP3SubM3_def]; ring
  rw [← halg, map_add, map_mul, map_mul, map_mul, map_mul, expand_X]

private lemma coeffU_one_thetaS_pow_four :
    coeffU 1 (thetaS ^ 4) = 4 * X * expand 2 (NeZero.ne 2) (thetaT0 ^ 3) := by
  ext N
  rw [show (thetaS : SeriesUQ) ^ 4 = thetaS ^ 2 * thetaS ^ 2 by ring,
    coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_sq_support_le hn hh) 1,
    ← sum_filter_add_sum_filter_not (s := Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)) (p := Even)]
  have hEven := sum_thetaS_sq_parity_eq (S := 1) (N := N) (d := 1) (p := Even)
    (A := -(N : ℤ)) (B := (N : ℤ)) (g := expand 2 (NeZero.ne 2) (scalarA * scalarB))
    (h := expand 2 (NeZero.ne 2) thetaT0) (q := fun k ↦ 4 * k * (2 * k - 1))
    (fun k ↦ by have := quad_nonneg_2h k; linarith) (fun J ↦ J / 2) (fun k ↦ 2 * k)
    (fun J ⟨_, _⟩ ↦ by omega) (fun _ ↦ by omega) (fun k ↦ ⟨k, by ring⟩)
    (fun k ↦ by
      rw [show ((1 : ℕ) : ℤ) = 1 by rfl, coeffU_thetaS_sq_even ⟨k, by ring⟩,
        coeffU_thetaS_sq_odd ⟨-k, by ring⟩, scalarA_def, scalarB_def, map_mul]
      refine mul_X_pow_expand_eq ?_
      have : 0 ≤ (2 * k) ^ 2 - 2 * k := by nlinarith
      have : 0 ≤ (1 - 2 * k) ^ 2 - (1 - 2 * k) := by nlinarith
      have : ((2 * k) ^ 2 - 2 * k) + (((1 - 2 * k) ^ 2 - (1 - 2 * k)) + 1) =
          4 * k * (2 * k - 1) + 1 := by ring
      omega)
    (fun _ _ ↦ ⟨by nlinarith, by nlinarith⟩) (fun _ _ ↦ ⟨by nlinarith, by nlinarith⟩)
    (fun m hm ↦ by
      rw [show expand 2 (NeZero.ne 2) thetaT0 = expand 4 (NeZero.ne 4) psiSeries by
        rw [thetaT0_def, expand_expand_Z]]
      have h := coeff_expand_of_indicator (c := 4) (NeZero.ne 4) (L := fun n ↦ -(n : ℤ))
        (val := fun k ↦ k * (2 * k - 1)) coeff_psiSeries_eq_sum_int (fun h ↦ by omega)
        quad_nonneg_2h (fun _ _ _ ↦ ⟨by nlinarith, by nlinarith⟩) hm
      simpa only [show ∀ k : ℤ, ((4 : ℕ) : ℤ) * (k * (2 * k - 1)) = 4 * k * (2 * k - 1) by
        intro k; ring] using h)
  have hOdd : ∑ J ∈ (Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)).filter (fun J ↦ ¬ Even J),
      (coeffU J (thetaS ^ 2) * coeffU (1 - J) (thetaS ^ 2)).coeff N =
      ∑ J ∈ (Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)).filter Even,
        (coeffU J (thetaS ^ 2) * coeffU (1 - J) (thetaS ^ 2)).coeff N := by
    refine sum_bij_ne_zero (fun J _ _ ↦ 1 - J) ?_ (fun _ _ _ _ _ _ h ↦ by omega) ?_
      fun J _ _ ↦ by rw [show 1 - (1 - J) = J by ring, mul_comm]
    · intro J hJ hne
      obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp (mem_filter.mp hJ).2
      rw [PowerSeries.coeff_mul] at hne; obtain ⟨x, hx, hxne⟩ := exists_ne_zero_of_sum_ne_zero hne
      have := mem_antidiagonal.mp hx
      have hx2 : (coeffU (1 - (2 * k + 1)) (thetaS ^ 2)).coeff x.2 ≠ 0 := right_ne_zero_of_mul hxne
      rw [coeff_coeffU] at hx2
      exact mem_filter.mpr ⟨thetaS_sq_support_le (by omega) hx2, ⟨-k, by ring⟩⟩
    · intro J hJ hne
      obtain ⟨k, rfl⟩ := (mem_filter.mp hJ).2
      have hne' := hne
      rw [PowerSeries.coeff_mul] at hne'; obtain ⟨x, hx, hxne⟩ := exists_ne_zero_of_sum_ne_zero hne'
      have := mem_antidiagonal.mp hx
      have hx2 : (coeffU (1 - (k + k)) (thetaS ^ 2)).coeff x.2 ≠ 0 := right_ne_zero_of_mul hxne
      rw [coeff_coeffU] at hx2
      refine ⟨1 - (k + k), mem_filter.mpr ⟨thetaS_sq_support_le (by omega) hx2,
        Int.not_even_iff_odd.mpr ⟨-k, by ring⟩⟩, ?_, by ring⟩
      rw [show 1 - (1 - (k + k)) = k + k by ring, mul_comm]; exact hne
  simp only [Nat.cast_one, pow_one] at hEven
  rw [hOdd, hEven, ← map_add]; congr 1
  have halg : 2 * (thetaT0 * (scalarA * scalarB)) = 4 * thetaT0 ^ 3 := by
    rw [← two_mul_thetaT0_sq_eq]; ring
  calc X * expand 2 (NeZero.ne 2) thetaT0 * expand 2 (NeZero.ne 2) (scalarA * scalarB) +
        X * expand 2 (NeZero.ne 2) thetaT0 * expand 2 (NeZero.ne 2) (scalarA * scalarB)
      = X * expand 2 (NeZero.ne 2) (2 * (thetaT0 * (scalarA * scalarB))) := by
        conv_rhs => rw [map_mul, map_mul, map_ofNat]
        ring
    _ = 4 * X * expand 2 (NeZero.ne 2) (thetaT0 ^ 3) := by rw [halg, map_mul, map_ofNat]; ring

private lemma coeffU_thetaU_4_0_eq (s : ℤ) :
    coeffU s (thetaU 4 0) = coeffU (s + 1) (thetaS ^ 4) := by
  rw [thetaU_def, show ((0 : ℕ) : ℤ) / 2 - 1 = -1 by decide, pow_zero, mul_one,
    coeffU_C_T_mul, show s - (-1) = s + 1 by ring]

private lemma invertU_thetaU_4_0 : invertU (thetaU 4 0) = thetaU 4 4 := by
  rw [thetaU_def, thetaU_def]
  simp only [show ((0 : ℕ) : ℤ) / 2 - 1 = -1 by decide,
    show ((4 : ℕ) : ℤ) / 2 - 1 = 1 by decide, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one,
    map_mul, map_pow, invertU_C_T, neg_neg, thetaSInv_def]

/-- **Lemma `lem:quartic-slices`** (`eq:quartic-fixed-sum`, odd case):
for odd $m \in \mathbb{Z}$,
$[u^m] S(u, q)^4 = 4 q^{(m^2 - 2m + 3)/2} \psi(q^4)^3 = 4 q^{(m^2 - 2m + 3)/2} T_0(q^2)^3$. -/
theorem coeffU_thetaS_pow_four_odd {m : ℤ} (hm : Odd m) :
    coeffU m (thetaS ^ 4) =
      4 * X ^ ((m ^ 2 - 2 * m + 3) / 2).toNat * expand 2 (NeZero.ne 2) (thetaT0 ^ 3) := by
  obtain ⟨k, rfl⟩ := hm
  have h := coeffU_quartic_comb_even 1 0 0 (s := 2 * k) ⟨k, by ring⟩
  dsimp only at h; simp only [map_one, map_zero, one_mul, zero_mul, add_zero] at h
  rw [coeffU_thetaU_4_0_eq, coeffU_thetaU_4_0_eq, zero_add, coeffU_one_thetaS_pow_four] at h
  have hexpZ : ((2 * k + 1) ^ 2 - 2 * (2 * k + 1) + 3) / 2 = (2 * k) ^ 2 / 2 + 1 := by
    rw [show (2 * k + 1) ^ 2 - 2 * (2 * k + 1) + 3 = 2 * (2 * k ^ 2 + 1) by ring,
      show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero]
  have hnn : 0 ≤ (2 * k) ^ 2 / 2 := by
    rw [show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    nlinarith
  have hexp : (((2 * k + 1) ^ 2 - 2 * (2 * k + 1) + 3) / 2).toNat = ((2 * k) ^ 2 / 2).toNat + 1 :=
    by omega
  rw [h, hexp, pow_succ]; ring

/-- **Lemma `lem:quartic-slices`** (`eq:quartic-fixed-sum`, even case):
for $m = 2r$, $[u^{2r}] S(u, q)^4 = q^{2r^2 - 2r} (P^3 + (-1)^r M^3)/2$. -/
theorem coeffU_thetaS_pow_four_even (r : ℤ) :
    coeffU (2 * r) (thetaS ^ 4) =
      X ^ (2 * r ^ 2 - 2 * r).toNat *
        expand 2 (NeZero.ne 2) (if Even r then halfP3AddM3 else halfP3SubM3) := by
  rcases Int.even_or_odd r with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hstep := coeffU_quartic_comb_neg_one_mod_four 1 0 0 h; dsimp only at hstep
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero] at hstep
    rw [coeffU_thetaU_4_0_eq, coeffU_thetaU_4_0_eq, show -1 + 4 * h + 1 = 2 * (h + h) by ring,
      show (-1 : ℤ) + 1 = 0 by ring, coeffU_zero_thetaS_pow_four,
      show ((-1 + 4 * h) ^ 2 - 1) / 2 = 2 * (h + h) ^ 2 - 2 * (h + h) by
        rw [show (-1 + 4 * h) ^ 2 - 1 = 2 * (2 * (h + h) ^ 2 - 2 * (h + h)) by ring,
          Int.mul_ediv_cancel_left _ two_ne_zero]] at hstep
    simp only [show Even (h + h) from ⟨h, rfl⟩, ↓reduceIte]; exact hstep
  · have hstep := coeffU_quartic_comb_one_mod_four 1 0 0 h; dsimp only at hstep
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero] at hstep
    rw [coeffU_thetaU_4_0_eq, coeffU_thetaU_4_0_eq, show 1 + 4 * h + 1 = 2 * (2 * h + 1) by ring,
      show (1 : ℤ) + 1 = 2 by ring, coeffU_two_thetaS_pow_four,
      show ((1 + 4 * h) ^ 2 - 1) / 2 = 2 * (2 * h + 1) ^ 2 - 2 * (2 * h + 1) by
        rw [show (1 + 4 * h) ^ 2 - 1 = 2 * (2 * (2 * h + 1) ^ 2 - 2 * (2 * h + 1)) by ring,
          Int.mul_ediv_cancel_left _ two_ne_zero]] at hstep
    simp only [show ¬ Even (2 * h + 1) from Int.not_even_iff_odd.mpr ⟨h, rfl⟩, ↓reduceIte]
    exact hstep

/-- Doubled form of the even case of `eq:quartic-fixed-sum`:
$2 [u^{2r}] S(u, q)^4 = q^{2r^2 - 2r} (P^3 + (-1)^r M^3)$. -/
theorem two_mul_coeffU_thetaS_pow_four_even (r : ℤ) :
    2 * coeffU (2 * r) (thetaS ^ 4) =
      X ^ (2 * r ^ 2 - 2 * r).toNat *
        expand 2 (NeZero.ne 2) (phiSeries ^ 3 + (-1) ^ r.natAbs * phiNegSeries ^ 3) := by
  rw [coeffU_thetaS_pow_four_even]; by_cases hr : Even r
  · have hpar : Even r.natAbs := by
      obtain ⟨k, rfl⟩ := hr; rw [show k + k = 2 * k by ring, Int.natAbs_mul]
      exact ⟨k.natAbs, by ring⟩
    simp only [hr, ↓reduceIte, hpar.neg_one_pow, one_mul]
    rw [← two_mul_halfP3AddM3, map_mul, map_ofNat]; ring
  · have hpar : Odd r.natAbs := by
      obtain ⟨k, rfl⟩ := Int.not_even_iff_odd.mp hr; rw [Nat.odd_iff]; omega
    simp only [hr, ↓reduceIte, hpar.neg_one_pow, neg_one_mul, ← sub_eq_add_neg]
    rw [← two_mul_halfP3SubM3, map_mul, map_ofNat]; ring

private lemma thetaT_support_le {n N : ℕ} (hn : n ≤ N) {k : ℤ}
    (hk : (thetaT.coeff n).coeff k ≠ 0) : k ∈ Icc (-(N : ℤ)) (N : ℤ) := by
  rw [coeff_coeff_thetaT] at hk
  have : k ^ 2 = (n : ℤ) := by by_contra h; exact hk (by simp [h])
  rw [mem_Icc]; constructor <;> nlinarith

private lemma coeffU_zero_thetaT_sq :
    coeffU 0 (thetaT ^ 2) = expand 2 (NeZero.ne 2) phiSeries := by
  ext N; rw [sq, coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaT_support_le hn hh) 0]
  have hterm : ∀ k ∈ Icc (-(N : ℤ)) (N : ℤ),
      (coeffU k thetaT * coeffU (0 - k) thetaT).coeff N =
        if 2 * k ^ 2 = (N : ℤ) then (1 : ℤ) else 0 := fun k _ ↦ by
    rw [coeffU_thetaT, coeffU_thetaT, ← pow_add, coeff_X_pow]
    have := sq_nonneg k; rw [show (0 - k) ^ 2 = k ^ 2 by ring]
    simp [show N = (k ^ 2).toNat + (k ^ 2).toNat ↔ 2 * k ^ 2 = (N : ℤ) by omega]
  rw [sum_congr rfl hterm, phiSeries_def, ← theta0_def, coeff_theta0_eq_sum_int]

private lemma coeffU_one_thetaT_sq :
    coeffU 1 (thetaT ^ 2) = 2 * X * expand 2 (NeZero.ne 2) thetaT0 := by
  ext N; rw [sq, coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaT_support_le hn hh) 1]
  have hterm : ∀ k ∈ Icc (-(N : ℤ)) (N : ℤ),
      (coeffU k thetaT * coeffU (1 - k) thetaT).coeff N =
        if 2 * (k - 1) * k + 1 = (N : ℤ) then (1 : ℤ) else 0 := fun k _ ↦ by
    rw [coeffU_thetaT, coeffU_thetaT, ← pow_add, coeff_X_pow]
    have := sq_nonneg k; have := sq_nonneg (1 - k)
    have : k ^ 2 + (1 - k) ^ 2 = 2 * (k - 1) * k + 1 := by ring
    simp [show N = (k ^ 2).toNat + ((1 - k) ^ 2).toNat ↔ 2 * (k - 1) * k + 1 = (N : ℤ) by omega]
  rw [sum_congr rfl hterm, show 2 * X * expand 2 (NeZero.ne 2) thetaT0 = X * theta1 by
      rw [thetaT0_def, expand_expand_Z, theta1_def, psiSeries_def]; ring,
    ← pow_one (X : SeriesZ), coeff_X_pow_mul']
  by_cases h1 : 1 ≤ N
  · simp only [h1, ↓reduceIte, coeff_theta1_eq_sum_int]
    have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    refine sum_bij_ne_zero (fun k _ _ ↦ k - 1) ?_ (fun _ _ _ _ _ _ h ↦ by omega) ?_ ?_
    · intro k _ hkne
      have : 2 * (k - 1) * k + 1 = (N : ℤ) := by by_contra h; exact hkne (by simp [h])
      rw [mem_Icc, hN1]; constructor <;> nlinarith
    · intro r _ hrne
      have : 2 * r * (r + 1) = ((N - 1 : ℕ) : ℤ) := by by_contra h; exact hrne (by simp [h])
      have hEq' : 2 * (r + 1 - 1) * (r + 1) + 1 = (N : ℤ) := by linarith
      exact ⟨r + 1, mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩,
        by rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq')]; norm_num, by ring⟩
    · intro k _ hkne
      have hEq : 2 * (k - 1) * k + 1 = (N : ℤ) := by by_contra h; exact hkne (by simp [h])
      have hEq2 : 2 * (k - 1) * (k - 1 + 1) = ((N - 1 : ℕ) : ℤ) := by linarith
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hEq2)]
  · simp only [h1, ↓reduceIte]
    exact sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun _ ↦ False.elim (by
      have : 0 ≤ 2 * (k - 1) * k := by rcases le_or_gt k 0 with h' | h' <;> nlinarith
      omega)

private lemma thetaU_4_2_eq :
    thetaU 4 2 = liftZToUQ (expand 2 (NeZero.ne 2) (psiSeries ^ 2)) * thetaT ^ 2 := by
  rw [thetaU_def, show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, T_zero, map_one, one_mul,
    show (4 : ℕ) - 2 = 2 by rfl, show thetaS ^ 2 * thetaSInv ^ 2 = (thetaS * thetaSInv) ^ 2 by ring,
    mixed_theta_addition, mul_pow, ← map_pow, ← map_pow]

/-- Hadamard table entry (`eq:l1-hadamard-table`): $[u^0] U_{4, 0} = 4 q T_0(q^2)^3$. -/
theorem coeffU_zero_thetaU_4_0 :
    coeffU 0 (thetaU 4 0) = 4 * X * expand 2 (NeZero.ne 2) (thetaT0 ^ 3) := by
  rw [coeffU_thetaU_4_0_eq, zero_add, coeffU_one_thetaS_pow_four]

/-- Hadamard table entry (`eq:l1-hadamard-table`): $[u^0] U_{4, 2} = P^2 T_0$. -/
theorem coeffU_zero_thetaU_4_2 :
    coeffU 0 (thetaU 4 2) = expand 2 (NeZero.ne 2) (phiSeries ^ 2 * thetaT0) := by
  rw [thetaU_4_2_eq, coeffU_liftZToUQ_mul, coeffU_zero_thetaT_sq, ← map_mul, psiSeries_sq_eq]
  congr 1; ring

/-- Hadamard table entry (`eq:l1-hadamard-table`): $[u^0] U_{4, 4} = 4 q T_0(q^2)^3$. -/
theorem coeffU_zero_thetaU_4_4 :
    coeffU 0 (thetaU 4 4) = 4 * X * expand 2 (NeZero.ne 2) (thetaT0 ^ 3) := by
  rw [← invertU_thetaU_4_0, coeffU_invertU, neg_zero, coeffU_zero_thetaU_4_0]

/-- Hadamard table entry (`eq:l1-hadamard-table`): $[u^1] U_{4, 0} = (P^3 - M^3)/2$. -/
theorem coeffU_one_thetaU_4_0 :
    coeffU 1 (thetaU 4 0) = expand 2 (NeZero.ne 2) halfP3SubM3 := by
  rw [coeffU_thetaU_4_0_eq, show (1 : ℤ) + 1 = 2 by ring, coeffU_two_thetaS_pow_four]

/-- Hadamard table entry (`eq:l1-hadamard-table`): $[u^1] U_{4, 2} = 2 q P T_0^2$. -/
theorem coeffU_one_thetaU_4_2 :
    coeffU 1 (thetaU 4 2) = 2 * X * expand 2 (NeZero.ne 2) (phiSeries * thetaT0 ^ 2) := by
  rw [thetaU_4_2_eq, coeffU_liftZToUQ_mul, coeffU_one_thetaT_sq, psiSeries_sq_eq,
    show expand 2 (NeZero.ne 2) (phiSeries * thetaT0) * (2 * X * expand 2 (NeZero.ne 2) thetaT0) =
      2 * X * (expand 2 (NeZero.ne 2) (phiSeries * thetaT0) * expand 2 (NeZero.ne 2) thetaT0) by
      ring, ← map_mul]
  congr 2; ring

/-- Hadamard table entry (`eq:l1-hadamard-table`): $[u^1] U_{4, 4} = (P^3 + M^3)/2$. -/
theorem coeffU_one_thetaU_4_4 :
    coeffU 1 (thetaU 4 4) = expand 2 (NeZero.ne 2) halfP3AddM3 := by
  rw [← invertU_thetaU_4_0, coeffU_invertU, coeffU_thetaU_4_0_eq, show (-1 : ℤ) + 1 = 0 by ring,
    coeffU_zero_thetaS_pow_four]

/-- Hadamard table entry (`eq:l1-hadamard-table`): $[u^{-1}] U_{4, 0} = (P^3 + M^3)/2$. -/
theorem coeffU_neg_one_thetaU_4_0 :
    coeffU (-1) (thetaU 4 0) = expand 2 (NeZero.ne 2) halfP3AddM3 := by
  rw [coeffU_thetaU_4_0_eq, show (-1 : ℤ) + 1 = 0 by ring, coeffU_zero_thetaS_pow_four]

/-- Hadamard table entry (`eq:l1-hadamard-table`): $[u^{-1}] U_{4, 2} = 2 q P T_0^2$. -/
theorem coeffU_neg_one_thetaU_4_2 :
    coeffU (-1) (thetaU 4 2) = 2 * X * expand 2 (NeZero.ne 2) (phiSeries * thetaT0 ^ 2) := by
  have hinv : invertU (thetaU 4 2) = thetaU 4 2 := by
    rw [thetaU_def, show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, T_zero, map_one, one_mul,
      show (4 : ℕ) - 2 = 2 by rfl, map_mul, map_pow, map_pow, thetaSInv_def, invertU_invertU,
      mul_comm]
  rw [← hinv, coeffU_invertU, neg_neg, coeffU_one_thetaU_4_2]

/-- Hadamard table entry (`eq:l1-hadamard-table`): $[u^{-1}] U_{4, 4} = (P^3 - M^3)/2$. -/
theorem coeffU_neg_one_thetaU_4_4 :
    coeffU (-1) (thetaU 4 4) = expand 2 (NeZero.ne 2) halfP3SubM3 := by
  rw [← invertU_thetaU_4_0, coeffU_invertU, neg_neg, coeffU_one_thetaU_4_0]


end Papers.arxiv_2610_28186
