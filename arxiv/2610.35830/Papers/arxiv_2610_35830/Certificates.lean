module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Zubrilina,
   "Improved lattice-packing bounds in small dimensions", arXiv:2610.35830 (v1),
   https://arxiv.org/abs/2610.35830. Original paper copyright (c) 2026 Nina Zubrilina,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.CohnElkies.RadialLaguerre
public import Papers.arxiv_2610_35830.Defs
public import Papers.arxiv_2610_35830.MachinPi

import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Exact Rational Polynomial Certificates for Lattice Sphere-Packing Bounds

Exact rational certificate structure, rational coherence and class-budget arithmetic from squared
partition points, rescaled Laguerre–Gaussian Schwartz auxiliary functions, polynomial-majorant
verification bridges, and an explicit non-degenerate valid certificate family in every dimension
$n \ge 2$ for Nina Zubrilina, *Improved lattice-packing bounds in small dimensions*
(`arXiv:2610.35830v1`, Section 3):

1. **Exact rational pair-counting bounds from squared partition points**: rational coherences
   `ratCosetCoherence`, `ratShortCoherenceSq`, and `ratProjCoherence`, integer pair bounds
   `ratUncondPairBound` and `ratCondPairBound` evaluated on squared radii $S = s^2$ and
   $A_{\mathrm{sq}} = a^2$ in $\mathbb{Q}$, exact agreement with `uncondPairBound` and
   `condPairBound`, and `sqrt_cast_lt_cosetRadiusLimit_iff`.
2. **Rational Laguerre certificate data and derived objects**: `LaguerreCertificate` bundling
   $(K, c, \tau_0, M, J, E, \Gamma)$ over $\mathbb{Q}$, primal/dual generalized Laguerre polynomials
   (`primalPoly`, `dualPoly`, `primalPolyReal`, `dualPolyReal`), rescaled nodes $\tau_b$,
   degree-$512$ truncated-exponential height majorants `rawHeight` ($R_b$) and backward-monotone
   heights `stepHeight` ($g_b$), rational budgets (`ratEmptyBudget`, `ratShortBudget`, `ratBudget`),
   normalized ratio `ρPlus` ($\rho_+$), induced `StepWeight` (`toStepWeight`), and canonical and
   rescaled radial Laguerre–Gaussian Schwartz functions (`canonicalSchwartz`, `rescaledSchwartz`).
3. **Certificate validity predicate and verification bridges**: `LaguerreCertificate.IsValid`
   encoding the partition-point conditions and polynomial sign checks, proving that any valid
   certificate induces an admissible `StepWeight` with `(C.ratBudget : ℝ) = C.toStepWeight.budget`
   and a rescaled Schwartz function with strictly positive real Fourier transform everywhere,
   step-weight majorization on $[1, e_M)$, and strict negativity on $[e_M, \infty)$.
4. **Inhabited non-degenerate certificate family for all $n \ge 2$**: `linearLaguerreCertificate`,
   valid for every $n \ge 2$, strictly positive on the spherical shell
   $1 \le \|x\| < \sqrt{1 + 1 / n}$, and having strictly positive rational class budget.

## Main declarations

- **Rational coherence and pair-counting bounds (`Papers.arxiv_2610_35830`)**:
  `ratCosetCoherence`, `cast_ratCosetCoherence`, `ratUncondPairBound`, `ratShortCoherenceSq`,
  `cast_ratShortCoherenceSq`, `ratProjCoherence`, `cast_ratProjCoherence`, `ratCondPairBound`,
  `ratUncondPairBound_eq_uncondPairBound`, `ratCondPairBound_eq_condPairBound`,
  `sqrt_cast_lt_cosetRadiusLimit_iff`.
- **Laguerre certificate structure and derived operations (`Papers.arxiv_2610_35830`)**:
  `LaguerreCertificate`, `LaguerreCertificate.primalPoly`, `LaguerreCertificate.dualPoly`,
  `LaguerreCertificate.primalPolyReal`, `LaguerreCertificate.map_primalPoly`,
  `LaguerreCertificate.eval_primalPolyReal_cast`, `LaguerreCertificate.dualPolyReal`,
  `LaguerreCertificate.map_dualPoly`, `LaguerreCertificate.eval_dualPolyReal_cast`,
  `LaguerreCertificate.partSq`, `LaguerreCertificate.τ`, `LaguerreCertificate.rawHeight`,
  `LaguerreCertificate.stepHeight`, `LaguerreCertificate.rawHeight_le_stepHeight`,
  `LaguerreCertificate.stepHeight_antitone_of_J_le`, `LaguerreCertificate.stepHeightExt`,
  `LaguerreCertificate.ratEmptyBudget`, `LaguerreCertificate.ratShortBudget`,
  `LaguerreCertificate.ratBudget`, `LaguerreCertificate.ρPlus`, `LaguerreCertificate.toStepWeight`,
  `LaguerreCertificate.canonicalSchwartz`, `LaguerreCertificate.fourier_canonicalSchwartz`,
  `LaguerreCertificate.rescaledSchwartz`,
  `LaguerreCertificate.rescaledSchwartz_apply_eq_canonicalSchwartz`,
  `LaguerreCertificate.fourier_rescaledSchwartz_eq_canonicalSchwartz`.
- **Certificate validity and verification bridges (`LaguerreCertificate`)**:
  `LaguerreCertificate.IsValid`, `LaguerreCertificate.isValid_def`,
  `LaguerreCertificate.isValid_iff`, `LaguerreCertificate.IsValid.two_le_dim`,
  `LaguerreCertificate.IsValid.τ₀_pos`, `LaguerreCertificate.IsValid.isAdmissible_toStepWeight`,
  `LaguerreCertificate.IsValid.cast_ratBudget_eq_budget`,
  `LaguerreCertificate.IsValid.dualPoly_eval_zero_pos`,
  `LaguerreCertificate.IsValid.fourier_rescaledSchwartz_eq`,
  `LaguerreCertificate.IsValid.fourier_rescaledSchwartz_re_pos`,
  `LaguerreCertificate.IsValid.fourier_rescaledSchwartz_complexOrder_nonneg`,
  `LaguerreCertificate.IsValid.fourier_rescaledSchwartz_zero_re`,
  `LaguerreCertificate.IsValid.rescaledSchwartz_zero`,
  `LaguerreCertificate.IsValid.rescaledSchwartz_le_toStepWeight`,
  `LaguerreCertificate.IsValid.rescaledSchwartz_neg_of_ge`,
  `LaguerreCertificate.IsValid.rescaledSchwartz_nonpos_of_ge`,
  `LaguerreCertificate.IsValid.rescaledSchwartz_bound_eq_rpow_mul_ρPlus`,
  `LaguerreCertificate.IsValid.unitBallVolume_div_two_pow_mul_rpow_ρPlus`.
- **Linear Laguerre certificate family in all dimensions $n \ge 2$ (`Papers.arxiv_2610_35830`)**:
  `linearLaguerreCertificate`, `primalPoly_linearLaguerreCertificate`,
  `dualPoly_linearLaguerreCertificate`, `primalPolyReal_linearLaguerreCertificate`,
  `dualPolyReal_linearLaguerreCertificate`, `isValid_linearLaguerreCertificate`,
  `rescaledSchwartz_linearLaguerreCertificate_pos_on_shell`,
  `exists_norm_gt_one_rescaledSchwartz_linearLaguerreCertificate_pos`,
  `ratBudget_linearLaguerreCertificate_pos`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.35830v1`, Section 3
`\label{sec:certificates}`):
- Rational evaluation of $B(s)$ and $A(a, s)$ from squared partition points $E_b = e_b^2$:
  `ratCosetCoherence`, `ratUncondPairBound`, `ratShortCoherenceSq`, `ratProjCoherence`,
  `ratCondPairBound`, `ratUncondPairBound_eq_uncondPairBound`,
  `ratCondPairBound_eq_condPairBound`, `sqrt_cast_lt_cosetRadiusLimit_iff`.
- Laguerre combinations, rescaled Schwartz auxiliary functions, and Fourier scaling:
  `LaguerreCertificate`, `LaguerreCertificate.primalPoly`, `LaguerreCertificate.dualPoly`,
  `LaguerreCertificate.canonicalSchwartz`, `LaguerreCertificate.rescaledSchwartz`,
  `LaguerreCertificate.rescaledSchwartz_apply_eq_canonicalSchwartz`,
  `LaguerreCertificate.fourier_rescaledSchwartz_eq_canonicalSchwartz`.
- `\label{eq:checks}`, truncated-exponential step heights $R_b, g_b$, rational budget $\kappa$, and
  $\rho_+$: `LaguerreCertificate.rawHeight`, `LaguerreCertificate.stepHeight`,
  `LaguerreCertificate.ratBudget`, `LaguerreCertificate.ρPlus`, `LaguerreCertificate.IsValid`,
  `LaguerreCertificate.IsValid.isAdmissible_toStepWeight`,
  `LaguerreCertificate.IsValid.cast_ratBudget_eq_budget`,
  `LaguerreCertificate.IsValid.rescaledSchwartz_le_toStepWeight`,
  `LaguerreCertificate.IsValid.rescaledSchwartz_neg_of_ge`,
  `LaguerreCertificate.IsValid.rescaledSchwartz_bound_eq_rpow_mul_ρPlus`,
  `LaguerreCertificate.IsValid.unitBallVolume_div_two_pow_mul_rpow_ρPlus`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35830

open EuclideanGeometry
open scoped FourierTransform Polynomial SchwartzMap

/-! ### 1. Exact rational evaluation of $B(s)$ and $A(a, s)$ from squared partition points -/

section RationalCountingBounds

/-- Rational unconditional coset coherence $1 - 2 / S$ evaluated at a squared radius $S = s^2$. -/
def ratCosetCoherence (S : ℚ) : ℚ := 1 - 2 / S

/-- Definitional unfolding of `ratCosetCoherence`. -/
theorem ratCosetCoherence_def (S : ℚ) : ratCosetCoherence S = 1 - 2 / S := rfl

/-- For `0 ≤ S`, casting `ratCosetCoherence S` to `ℝ` agrees with `cosetCoherence √S`. -/
theorem cast_ratCosetCoherence {S : ℚ} (hS : 0 ≤ S) :
    (ratCosetCoherence S : ℝ) = cosetCoherence (Real.sqrt (S : ℝ)) := by
  rw [ratCosetCoherence_def, cosetCoherence_def, Real.sq_sqrt (Rat.cast_nonneg.mpr hS)]
  push_cast; rfl

/-- Rational unconditional pair-counting bound $\lfloor n (1 - c^2) / (1 - n c^2) \rfloor$
evaluated from a squared radius $S = s^2 \in \mathbb{Q}$. -/
def ratUncondPairBound (n : ℕ) (S : ℚ) : ℤ :=
  ⌊(n : ℚ) * (1 - ratCosetCoherence S ^ 2) / (1 - (n : ℚ) * ratCosetCoherence S ^ 2)⌋

/-- Definitional unfolding of `ratUncondPairBound`. -/
theorem ratUncondPairBound_def (n : ℕ) (S : ℚ) :
    ratUncondPairBound n S =
      ⌊(n : ℚ) * (1 - ratCosetCoherence S ^ 2) / (1 - (n : ℚ) * ratCosetCoherence S ^ 2)⌋ := rfl

/-- Squared cross-coherence $(A_{\mathrm{sq}} + S - 4)^2 / (4 A_{\mathrm{sq}} S)$ evaluated from
squared radii $A_{\mathrm{sq}} = a^2$ and $S = s^2$ in $\mathbb{Q}$. -/
def ratShortCoherenceSq (A_sq S : ℚ) : ℚ := (A_sq + S - 4) ^ 2 / (4 * A_sq * S)

/-- Definitional unfolding of `ratShortCoherenceSq`. -/
theorem ratShortCoherenceSq_def (A_sq S : ℚ) :
    ratShortCoherenceSq A_sq S = (A_sq + S - 4) ^ 2 / (4 * A_sq * S) := rfl

/-- For `0 ≤ A_sq` and `0 ≤ S`, casting `ratShortCoherenceSq A_sq S` to `ℝ` equals the square of
`shortCoherence √A_sq √S`. -/
theorem cast_ratShortCoherenceSq {A_sq S : ℚ} (hA : 0 ≤ A_sq) (hS : 0 ≤ S) :
    (ratShortCoherenceSq A_sq S : ℝ) =
      shortCoherence (Real.sqrt (A_sq : ℝ)) (Real.sqrt (S : ℝ)) ^ 2 := by
  rw [ratShortCoherenceSq_def, shortCoherence_def, div_pow,
    show (2 * Real.sqrt (A_sq : ℝ) * Real.sqrt (S : ℝ)) ^ 2 =
      4 * Real.sqrt (A_sq : ℝ) ^ 2 * Real.sqrt (S : ℝ) ^ 2 by ring,
    Real.sq_sqrt (Rat.cast_nonneg.mpr hA), Real.sq_sqrt (Rat.cast_nonneg.mpr hS)]
  push_cast; rfl

/-- Rational projected coherence $(c(S) + c_a^2) / (1 - c_a^2)$ evaluated from squared radii
$A_{\mathrm{sq}} = a^2$ and $S = s^2$ in $\mathbb{Q}$. -/
def ratProjCoherence (A_sq S : ℚ) : ℚ :=
  (ratCosetCoherence S + ratShortCoherenceSq A_sq S) / (1 - ratShortCoherenceSq A_sq S)

/-- Definitional unfolding of `ratProjCoherence`. -/
theorem ratProjCoherence_def (A_sq S : ℚ) :
    ratProjCoherence A_sq S =
      (ratCosetCoherence S + ratShortCoherenceSq A_sq S) / (1 - ratShortCoherenceSq A_sq S) := rfl

/-- For `0 ≤ A_sq` and `0 ≤ S`, casting `ratProjCoherence A_sq S` to `ℝ` agrees with
`projCoherence √A_sq √S`. -/
theorem cast_ratProjCoherence {A_sq S : ℚ} (hA : 0 ≤ A_sq) (hS : 0 ≤ S) :
    (ratProjCoherence A_sq S : ℝ) =
      projCoherence (Real.sqrt (A_sq : ℝ)) (Real.sqrt (S : ℝ)) := by
  rw [ratProjCoherence_def, projCoherence_def]
  push_cast
  rw [cast_ratCosetCoherence hS, cast_ratShortCoherenceSq hA hS]

/-- Rational conditional pair-counting bound $A(a, s)$ evaluated directly from squared partition
points $A_{\mathrm{sq}} = a^2$ and $S = s^2$ in $\mathbb{Q}$. -/
def ratCondPairBound (n : ℕ) (A_sq S : ℚ) : ℤ :=
  if A_sq + S ≤ 4 then 0
  else if ((n - 1 : ℕ) : ℚ) * ratProjCoherence A_sq S ^ 2 < 1 then
    min (ratUncondPairBound n S - 1)
      ⌊((n - 1 : ℕ) : ℚ) * (1 - ratProjCoherence A_sq S ^ 2) /
        (1 - ((n - 1 : ℕ) : ℚ) * ratProjCoherence A_sq S ^ 2)⌋
  else ratUncondPairBound n S - 1

/-- Definitional unfolding of `ratCondPairBound`. -/
theorem ratCondPairBound_def (n : ℕ) (A_sq S : ℚ) :
    ratCondPairBound n A_sq S =
      if A_sq + S ≤ 4 then 0
      else if ((n - 1 : ℕ) : ℚ) * ratProjCoherence A_sq S ^ 2 < 1 then
        min (ratUncondPairBound n S - 1)
          ⌊((n - 1 : ℕ) : ℚ) * (1 - ratProjCoherence A_sq S ^ 2) /
            (1 - ((n - 1 : ℕ) : ℚ) * ratProjCoherence A_sq S ^ 2)⌋
      else ratUncondPairBound n S - 1 := rfl

private lemma floor_rat_eq_floor_cast (q : ℚ) : ⌊q⌋ = ⌊(q : ℝ)⌋ :=
  (Int.floor_eq_iff.mpr ⟨by exact_mod_cast Int.floor_le q,
    by exact_mod_cast Int.lt_floor_add_one q⟩).symm

/-- Exact agreement between `ratUncondPairBound n S` over `ℚ` and `uncondPairBound n √S` over `ℝ`
for `0 ≤ S`. -/
theorem ratUncondPairBound_eq_uncondPairBound (n : ℕ) {S : ℚ} (hS : 0 ≤ S) :
    ratUncondPairBound n S = uncondPairBound n (Real.sqrt (S : ℝ)) := by
  rw [ratUncondPairBound_def, uncondPairBound_def, floor_rat_eq_floor_cast]
  congr 1; push_cast
  rw [cast_ratCosetCoherence hS]

/-- Exact agreement between `ratCondPairBound n A_sq S` over `ℚ` and `condPairBound n √A_sq √S`
over `ℝ` for `0 < A_sq` and `0 < S`. -/
theorem ratCondPairBound_eq_condPairBound (n : ℕ) {A_sq S : ℚ} (hA : 0 < A_sq) (hS : 0 < S) :
    ratCondPairBound n A_sq S =
      condPairBound n (Real.sqrt (A_sq : ℝ)) (Real.sqrt (S : ℝ)) := by
  have hA_real : (0 : ℝ) ≤ (A_sq : ℝ) := (Rat.cast_pos.mpr hA).le
  have hS_real : (0 : ℝ) ≤ (S : ℝ) := (Rat.cast_pos.mpr hS).le
  have hsum_iff : A_sq + S ≤ 4 ↔ Real.sqrt (A_sq : ℝ) ^ 2 + Real.sqrt (S : ℝ) ^ 2 ≤ 4 := by
    rw [Real.sq_sqrt hA_real, Real.sq_sqrt hS_real]; exact_mod_cast Iff.rfl
  have hproj_iff : ((n - 1 : ℕ) : ℚ) * ratProjCoherence A_sq S ^ 2 < 1 ↔
      ((n - 1 : ℕ) : ℝ) * projCoherence (Real.sqrt (A_sq : ℝ)) (Real.sqrt (S : ℝ)) ^ 2 < 1 := by
    rw [← cast_ratProjCoherence hA.le hS.le]; exact_mod_cast Iff.rfl
  rw [ratCondPairBound_def, condPairBound_def, ratUncondPairBound_eq_uncondPairBound n hS.le]
  by_cases h4 : A_sq + S ≤ 4
  · rw [ite_eq_left h4, ite_eq_left (hsum_iff.mp h4)]
  · rw [ite_eq_right h4, ite_eq_right (mt hsum_iff.mpr h4)]
    by_cases hp : ((n - 1 : ℕ) : ℚ) * ratProjCoherence A_sq S ^ 2 < 1
    · rw [ite_eq_left hp, ite_eq_left (hproj_iff.mp hp), floor_rat_eq_floor_cast]
      congr 2; push_cast
      rw [cast_ratProjCoherence hA.le hS.le]
    · rw [ite_eq_right hp, ite_eq_right (mt hproj_iff.mpr hp)]

/-- Rational characterization of the upper partition-point threshold: for $n \ge 2$ and rational
$S \ge 2$, $\sqrt{S} < \mathrm{cosetRadiusLimit}(n)$ holds if and only if $S < 4$ and
$n \cdot \mathrm{ratCosetCoherence}(S)^2 < 1$. -/
theorem sqrt_cast_lt_cosetRadiusLimit_iff {n : ℕ} (hn : 2 ≤ n) {S : ℚ} (hS : 2 ≤ S) :
    Real.sqrt (S : ℝ) < cosetRadiusLimit n ↔
      S < 4 ∧ (n : ℚ) * ratCosetCoherence S ^ 2 < 1 := by
  have hS_ge_two : (2 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by linarith
  have hs_lo : Real.sqrt 2 ≤ Real.sqrt (S : ℝ) := Real.sqrt_le_sqrt hS_ge_two
  constructor
  · intro hlt
    refine ⟨?_, ?_⟩
    · have hsq : Real.sqrt (S : ℝ) ^ 2 < (2 : ℝ) ^ 2 :=
        sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_two |>.mpr (hlt.trans_le (cosetRadiusLimit_le_two n))
      rw [Real.sq_sqrt hS_pos.le] at hsq
      exact_mod_cast (by norm_num at hsq; exact hsq : (S : ℝ) < (4 : ℚ))
    · have hcoh := mul_cosetCoherence_sq_lt_one hn hs_lo hlt
      rw [← cast_ratCosetCoherence (zero_le_two.trans hS)] at hcoh
      exact_mod_cast hcoh
  · rintro ⟨hS4, hcoh⟩
    rw [cosetRadiusLimit_def, lt_min_iff]
    refine ⟨?_, ?_⟩
    · have hS4_real : (S : ℝ) < (2 : ℝ) ^ 2 := by
        have : (S : ℝ) < 4 := by exact_mod_cast hS4
        linarith
      simpa only [Real.sqrt_sq zero_le_two] using Real.sqrt_lt_sqrt hS_pos.le hS4_real
    · have hn_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt_one
      have hsqrt_gt_one : 1 < Real.sqrt (n : ℝ) := by
        simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hn_gt_one
      have hden_pos : 0 < 1 - (Real.sqrt (n : ℝ))⁻¹ :=
        sub_pos.mpr (inv_lt_one_of_one_lt₀ hsqrt_gt_one)
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
      refine Real.sqrt_lt_sqrt hS_pos.le ?_
      have hcoh_real : (n : ℝ) * (1 - 2 / (S : ℝ)) ^ 2 < 1 := by
        have hcast : ((n : ℚ) * ratCosetCoherence S ^ 2 : ℝ) < 1 := by exact_mod_cast hcoh
        rwa [ratCosetCoherence_def, Rat.cast_sub, Rat.cast_one, Rat.cast_div,
          Rat.cast_ofNat] at hcast
      have hsq_lt : (1 - 2 / (S : ℝ)) ^ 2 < ((Real.sqrt (n : ℝ))⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt hn_pos.le, ← one_div]
        exact (lt_div_iff₀' hn_pos).mpr hcoh_real
      have hc_nn : 0 ≤ 1 - 2 / (S : ℝ) := sub_nonneg.mpr ((div_le_one hS_pos).mpr hS_ge_two)
      have hc_lt : 1 - 2 / (S : ℝ) < (Real.sqrt (n : ℝ))⁻¹ :=
        (sq_lt_sq₀ hc_nn (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp hsq_lt
      have hdiv_gt : 1 - (Real.sqrt (n : ℝ))⁻¹ < 2 / (S : ℝ) := by linarith
      have hmul_lt : (S : ℝ) * (1 - (Real.sqrt (n : ℝ))⁻¹) < 2 := by
        linarith [(lt_div_iff₀ hS_pos).mp hdiv_gt]
      exact (lt_div_iff₀ hden_pos).mpr hmul_lt

end RationalCountingBounds

/-! ### 2. Rational Laguerre certificate structure and derived operations -/

/-- Exact rational certificate data for an upper bound on Euclidean lattice packing density in
dimension `n`, specifying a generalized Laguerre polynomial degree `K`, rational coefficients `c`,
a Gaussian scale parameter `τ₀`, a partition interval count `M` with $\sqrt{2}$-index `J`, squared
partition points `E` ($E_b = e_b^2$), and rational polynomial-majorant heights `Γ`. -/
@[ext]
structure LaguerreCertificate (n : ℕ) where
  /-- Degree upper bound `K` of the generalized Laguerre expansion. -/
  K : ℕ
  /-- Rational coefficients $c_0, \dots, c_K$ of the generalized Laguerre combination. -/
  c : Fin (K + 1) → ℚ
  /-- Rational Gaussian rescaling parameter $\tau_0$. -/
  τ₀ : ℚ
  /-- Number of radial partition intervals $[e_b, e_{b + 1})$. -/
  M : ℕ
  /-- Partition index at which $E_J = 2$ ($e_J = \sqrt{2}$). -/
  J : ℕ
  /-- Squared partition endpoints $E_0, \dots, E_M \in \mathbb{Q}$. -/
  E : Fin (M + 1) → ℚ
  /-- Rational annulus majorant parameters $\Gamma_0, \dots, \Gamma_{M - 1} \in \mathbb{Q}$. -/
  Γ : Fin M → ℚ

namespace LaguerreCertificate

variable {n : ℕ}

/-- Primal generalized Laguerre polynomial combination
$p(t) = \sum_{k = 0}^K c_k L_k^{(n / 2 - 1)}(t) \in \mathbb{Q}[X]$. -/
noncomputable def primalPoly (C : LaguerreCertificate n) : ℚ[X] :=
  Polynomial.laguerreCombo ℚ ((n : ℚ) / 2 - 1) C.K C.c

/-- Definitional unfolding of `LaguerreCertificate.primalPoly`. -/
theorem primalPoly_def (C : LaguerreCertificate n) :
    C.primalPoly = Polynomial.laguerreCombo ℚ ((n : ℚ) / 2 - 1) C.K C.c := rfl

/-- Sign-twisted dual generalized Laguerre polynomial combination
$q(t) = \sum_{k = 0}^K (-1)^k c_k L_k^{(n / 2 - 1)}(t) \in \mathbb{Q}[X]$. -/
noncomputable def dualPoly (C : LaguerreCertificate n) : ℚ[X] :=
  Polynomial.laguerreDualCombo ℚ ((n : ℚ) / 2 - 1) C.K C.c

/-- Definitional unfolding of `LaguerreCertificate.dualPoly`. -/
theorem dualPoly_def (C : LaguerreCertificate n) :
    C.dualPoly = Polynomial.laguerreDualCombo ℚ ((n : ℚ) / 2 - 1) C.K C.c := rfl

/-- Real-coefficient primal generalized Laguerre polynomial combination in $\mathbb{R}[X]$. -/
noncomputable def primalPolyReal (C : LaguerreCertificate n) : ℝ[X] :=
  Polynomial.laguerreCombo ℝ ((n : ℝ) / 2 - 1) C.K (fun k ↦ (C.c k : ℝ))

/-- Definitional unfolding of `LaguerreCertificate.primalPolyReal`. -/
theorem primalPolyReal_def (C : LaguerreCertificate n) :
    C.primalPolyReal = Polynomial.laguerreCombo ℝ ((n : ℝ) / 2 - 1) C.K (fun k ↦ (C.c k : ℝ)) := rfl

/-- Mapping `C.primalPoly` from `ℚ[X]` to `ℝ[X]` yields `C.primalPolyReal`. -/
@[simp]
theorem map_primalPoly (C : LaguerreCertificate n) :
    C.primalPoly.map (algebraMap ℚ ℝ) = C.primalPolyReal := by
  rw [primalPoly_def, primalPolyReal_def, Polynomial.map_laguerreCombo]; simp

/-- Evaluating `C.primalPolyReal` at `(q : ℝ)` equals the real cast of `C.primalPoly.eval q`. -/
@[simp, grind =]
theorem eval_primalPolyReal_cast (C : LaguerreCertificate n) (q : ℚ) :
    C.primalPolyReal.eval (q : ℝ) = ((C.primalPoly.eval q : ℚ) : ℝ) := by
  have h := Polynomial.eval₂_hom (algebraMap ℚ ℝ) q (p := C.primalPoly)
  rwa [← Polynomial.eval_map, C.map_primalPoly, eq_ratCast, eq_ratCast] at h

/-- Real-coefficient dual generalized Laguerre polynomial combination in $\mathbb{R}[X]$. -/
noncomputable def dualPolyReal (C : LaguerreCertificate n) : ℝ[X] :=
  Polynomial.laguerreDualCombo ℝ ((n : ℝ) / 2 - 1) C.K (fun k ↦ (C.c k : ℝ))

/-- Definitional unfolding of `LaguerreCertificate.dualPolyReal`. -/
theorem dualPolyReal_def (C : LaguerreCertificate n) :
    C.dualPolyReal =
      Polynomial.laguerreDualCombo ℝ ((n : ℝ) / 2 - 1) C.K (fun k ↦ (C.c k : ℝ)) := rfl

/-- Mapping `C.dualPoly` from `ℚ[X]` to `ℝ[X]` yields `C.dualPolyReal`. -/
@[simp]
theorem map_dualPoly (C : LaguerreCertificate n) :
    C.dualPoly.map (algebraMap ℚ ℝ) = C.dualPolyReal := by
  rw [dualPoly_def, dualPolyReal_def, Polynomial.map_laguerreDualCombo]; simp

/-- Evaluating `C.dualPolyReal` at `(q : ℝ)` equals the real cast of `C.dualPoly.eval q`. -/
@[simp, grind =]
theorem eval_dualPolyReal_cast (C : LaguerreCertificate n) (q : ℚ) :
    C.dualPolyReal.eval (q : ℝ) = ((C.dualPoly.eval q : ℚ) : ℝ) := by
  have h := Polynomial.eval₂_hom (algebraMap ℚ ℝ) q (p := C.dualPoly)
  rwa [← Polynomial.eval_map, C.map_dualPoly, eq_ratCast, eq_ratCast] at h

/-- Totalized squared partition-point accessor returning `C.E ⟨k, hk⟩` for `k < C.M + 1` and `0`
otherwise. -/
def partSq (C : LaguerreCertificate n) (k : ℕ) : ℚ :=
  if hk : k < C.M + 1 then C.E ⟨k, hk⟩ else 0

/-- Definitional unfolding of `LaguerreCertificate.partSq`. -/
theorem partSq_def (C : LaguerreCertificate n) (k : ℕ) :
    C.partSq k = if hk : k < C.M + 1 then C.E ⟨k, hk⟩ else 0 := rfl

/-- Evaluation of `C.partSq` at a coerced `Fin (C.M + 1)` index. -/
@[simp, grind =]
theorem partSq_coe (C : LaguerreCertificate n) (k : Fin (C.M + 1)) :
    C.partSq k = C.E k := dite_eq_left k.isLt

/-- Evaluation of `C.partSq k` when `k < C.M + 1`. -/
theorem partSq_of_lt (C : LaguerreCertificate n) {k : ℕ} (hk : k < C.M + 1) :
    C.partSq k = C.E ⟨k, hk⟩ := dite_eq_left hk

/-- Vanishing of `C.partSq k` for `C.M + 1 ≤ k`. -/
@[simp, grind =]
theorem partSq_of_ge (C : LaguerreCertificate n) {k : ℕ} (hk : C.M + 1 ≤ k) :
    C.partSq k = 0 := dite_eq_right (not_lt.mpr hk)

/-- Rescaled squared partition node $\tau_b = \tau_0 E_b \in \mathbb{Q}$. -/
def τ (C : LaguerreCertificate n) (b : Fin (C.M + 1)) : ℚ := C.τ₀ * C.E b

/-- Definitional unfolding of `LaguerreCertificate.τ`. -/
theorem τ_def (C : LaguerreCertificate n) (b : Fin (C.M + 1)) : C.τ b = C.τ₀ * C.E b := rfl

/-- Raw rational step-height bound
$R_b = \Gamma_b \left(\sum_{j = 0}^{512} (\tau_b / 2)^j / j!\right)^{-1}$. -/
def rawHeight (C : LaguerreCertificate n) (b : Fin C.M) : ℚ :=
  C.Γ b * (ratExpTruncSum 512 (C.τ b.castSucc / 2))⁻¹

/-- Definitional unfolding of `LaguerreCertificate.rawHeight`. -/
theorem rawHeight_def (C : LaguerreCertificate n) (b : Fin C.M) :
    C.rawHeight b = C.Γ b * (ratExpTruncSum 512 (C.τ b.castSucc / 2))⁻¹ := rfl

/-- Backward-monotonized rational step height $g_b$: equal to $R_b$ for $b < J$ and to
$\max_{b \le \ell < M} R_\ell$ for $b \ge J$. -/
def stepHeight (C : LaguerreCertificate n) (b : Fin C.M) : ℚ :=
  if b.1 < C.J then C.rawHeight b
  else
    ((Finset.univ.filter (fun ℓ : Fin C.M ↦ b ≤ ℓ)).image C.rawHeight).max'
      ⟨C.rawHeight b,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl⟩)⟩

/-- Definitional unfolding of `LaguerreCertificate.stepHeight`. -/
theorem stepHeight_def (C : LaguerreCertificate n) (b : Fin C.M) :
    C.stepHeight b =
      if b.1 < C.J then C.rawHeight b
      else
        ((Finset.univ.filter (fun ℓ : Fin C.M ↦ b ≤ ℓ)).image C.rawHeight).max'
          ⟨C.rawHeight b,
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl⟩)⟩ := rfl

/-- Below `C.J`, `C.stepHeight b` equals `C.rawHeight b`. -/
theorem stepHeight_of_lt_J (C : LaguerreCertificate n) {b : Fin C.M} (hb : b.1 < C.J) :
    C.stepHeight b = C.rawHeight b := by rw [stepHeight_def, ite_eq_left hb]

/-- At or above `C.J`, `C.stepHeight b` is the suffix maximum of `C.rawHeight`. -/
theorem stepHeight_of_J_le (C : LaguerreCertificate n) {b : Fin C.M} (hb : C.J ≤ b.1) :
    C.stepHeight b =
      ((Finset.univ.filter (fun ℓ : Fin C.M ↦ b ≤ ℓ)).image C.rawHeight).max'
        ⟨C.rawHeight b,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl⟩)⟩ := by
  rw [stepHeight_def, ite_eq_right (not_lt.mpr hb)]

/-- Backward maximization never decreases any step height (`R_b ≤ g_b`). -/
theorem rawHeight_le_stepHeight (C : LaguerreCertificate n) (b : Fin C.M) :
    C.rawHeight b ≤ C.stepHeight b := by
  rw [stepHeight_def]
  split_ifs with hb
  · exact le_rfl
  · exact Finset.le_max' _ _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl⟩))

/-- Above `C.J`, the rational step heights `C.stepHeight` are antitone (`g_{b_2} ≤ g_{b_1}` for
`J ≤ b₁ ≤ b₂`). -/
theorem stepHeight_antitone_of_J_le (C : LaguerreCertificate n) {b₁ b₂ : Fin C.M}
    (hb₁ : C.J ≤ b₁.1) (hle : b₁ ≤ b₂) :
    C.stepHeight b₂ ≤ C.stepHeight b₁ := by
  rw [C.stepHeight_of_J_le (hb₁.trans hle), C.stepHeight_of_J_le hb₁]
  refine Finset.max'_subset _ (Finset.image_subset_image fun ℓ hℓ ↦ ?_)
  rw [Finset.mem_filter] at hℓ ⊢
  exact ⟨hℓ.1, hle.trans hℓ.2⟩

/-- Totalized rational step-height accessor returning `C.stepHeight ⟨b, hb⟩` for `b < C.M` and `0`
for `b ≥ C.M` (encoding $g_M = 0$). -/
def stepHeightExt (C : LaguerreCertificate n) (b : ℕ) : ℚ :=
  if hb : b < C.M then C.stepHeight ⟨b, hb⟩ else 0

/-- Definitional unfolding of `LaguerreCertificate.stepHeightExt`. -/
theorem stepHeightExt_def (C : LaguerreCertificate n) (b : ℕ) :
    C.stepHeightExt b = if hb : b < C.M then C.stepHeight ⟨b, hb⟩ else 0 := rfl

/-- Evaluation of `C.stepHeightExt` at a coerced `Fin C.M` index. -/
@[simp, grind =]
theorem stepHeightExt_coe (C : LaguerreCertificate n) (b : Fin C.M) :
    C.stepHeightExt b = C.stepHeight b := dite_eq_left b.isLt

/-- Evaluation of `C.stepHeightExt b` when `b < C.M`. -/
theorem stepHeightExt_of_lt (C : LaguerreCertificate n) {b : ℕ} (hb : b < C.M) :
    C.stepHeightExt b = C.stepHeight ⟨b, hb⟩ := dite_eq_left hb

/-- Vanishing of `C.stepHeightExt b` for `C.M ≤ b`. -/
@[simp, grind =]
theorem stepHeightExt_of_ge (C : LaguerreCertificate n) {b : ℕ} (hb : C.M ≤ b) :
    C.stepHeightExt b = 0 := dite_eq_right (not_lt.mpr hb)

/-- Rational empty-short-pair class budget
$\kappa_\emptyset = \sum_{b = J}^{M - 1} (g_b - g_{b + 1}) B(e_{b + 1}) \in \mathbb{Q}$. -/
def ratEmptyBudget (C : LaguerreCertificate n) : ℚ :=
  ∑ b ∈ Finset.Ico C.J C.M,
    (C.stepHeightExt b - C.stepHeightExt (b + 1)) * (ratUncondPairBound n (C.partSq (b + 1)) : ℚ)

/-- Definitional unfolding of `LaguerreCertificate.ratEmptyBudget`. -/
theorem ratEmptyBudget_def (C : LaguerreCertificate n) :
    C.ratEmptyBudget =
      ∑ b ∈ Finset.Ico C.J C.M,
        (C.stepHeightExt b - C.stepHeightExt (b + 1)) *
          (ratUncondPairBound n (C.partSq (b + 1)) : ℚ) := rfl

/-- Rational conditional class budget
$\kappa_j = g_j + \sum_{b = J}^{M - 1} (g_b - g_{b + 1}) A(e_{j + 1}, e_{b + 1}) \in \mathbb{Q}$
for a class whose unique short pair lies in $[e_j, e_{j + 1})$. -/
def ratShortBudget (C : LaguerreCertificate n) (j : ℕ) : ℚ :=
  C.stepHeightExt j +
    ∑ b ∈ Finset.Ico C.J C.M,
      (C.stepHeightExt b - C.stepHeightExt (b + 1)) *
        (ratCondPairBound n (C.partSq (j + 1)) (C.partSq (b + 1)) : ℚ)

/-- Definitional unfolding of `LaguerreCertificate.ratShortBudget`. -/
theorem ratShortBudget_def (C : LaguerreCertificate n) (j : ℕ) :
    C.ratShortBudget j =
      C.stepHeightExt j +
        ∑ b ∈ Finset.Ico C.J C.M,
          (C.stepHeightExt b - C.stepHeightExt (b + 1)) *
            (ratCondPairBound n (C.partSq (j + 1)) (C.partSq (b + 1)) : ℚ) := rfl

/-- Overall rational class budget
$\kappa = \max\{\kappa_\emptyset, \kappa_0, \dots, \kappa_{J - 1}\} \in \mathbb{Q}$. -/
def ratBudget (C : LaguerreCertificate n) : ℚ :=
  (insert C.ratEmptyBudget ((Finset.range C.J).image C.ratShortBudget)).max'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `LaguerreCertificate.ratBudget`. -/
theorem ratBudget_def (C : LaguerreCertificate n) :
    C.ratBudget =
      (insert C.ratEmptyBudget ((Finset.range C.J).image C.ratShortBudget)).max'
        (Finset.insert_nonempty _ _) := rfl

/-- `C.ratEmptyBudget` is bounded above by `C.ratBudget`. -/
theorem le_ratBudget_ratEmptyBudget (C : LaguerreCertificate n) :
    C.ratEmptyBudget ≤ C.ratBudget := Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- For `j < C.J`, `C.ratShortBudget j` is bounded above by `C.ratBudget`. -/
theorem le_ratBudget_ratShortBudget (C : LaguerreCertificate n) {j : ℕ} (hj : j < C.J) :
    C.ratShortBudget j ≤ C.ratBudget :=
  Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))

/-- Universal least-upper-bound characterization of `C.ratBudget`. -/
theorem ratBudget_le_iff (C : LaguerreCertificate n) {B : ℚ} :
    C.ratBudget ≤ B ↔ C.ratEmptyBudget ≤ B ∧ ∀ j < C.J, C.ratShortBudget j ≤ B := by
  rw [ratBudget_def, Finset.max'_le_iff]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), fun j hj ↦ h _ (Or.inr ⟨j, hj, rfl⟩)⟩,
    by rintro ⟨h0, hj⟩ _ (rfl | ⟨j, hlt, rfl⟩); exacts [h0, hj j hlt]⟩

/-- Rational normalized covolume bound ratio
$\rho_+ = (p(0) + 2(2^n - 1)\kappa) / q(0) \in \mathbb{Q}$. -/
noncomputable def ρPlus (C : LaguerreCertificate n) : ℚ :=
  (C.primalPoly.eval 0 + 2 * ((2 : ℚ) ^ n - 1) * C.ratBudget) / C.dualPoly.eval 0

/-- Definitional unfolding of `LaguerreCertificate.ρPlus`. -/
theorem ρPlus_def (C : LaguerreCertificate n) :
    C.ρPlus =
      (C.primalPoly.eval 0 + 2 * ((2 : ℚ) ^ n - 1) * C.ratBudget) / C.dualPoly.eval 0 := rfl

/-- Real `StepWeight n` induced by a `LaguerreCertificate n`, with partition points
$e_b = \sqrt{E_b}$ and step heights $g_b = \mathrm{stepHeight}(b)$. -/
noncomputable def toStepWeight (C : LaguerreCertificate n) : StepWeight n where
  M := C.M
  J := C.J
  e := fun b ↦ Real.sqrt (C.E b : ℝ)
  g := fun b ↦ (C.stepHeight b : ℝ)

/-- Definitional unfolding of `LaguerreCertificate.toStepWeight`. -/
theorem toStepWeight_def (C : LaguerreCertificate n) :
    C.toStepWeight = ⟨C.M, C.J, fun b ↦ Real.sqrt (C.E b : ℝ), fun b ↦ (C.stepHeight b : ℝ)⟩ := rfl

/-- Interval count of `C.toStepWeight`. -/
@[simp, grind =] theorem toStepWeight_M (C : LaguerreCertificate n) : C.toStepWeight.M = C.M := rfl

/-- Partition marker index `J` of `C.toStepWeight`. -/
@[simp, grind =] theorem toStepWeight_J (C : LaguerreCertificate n) : C.toStepWeight.J = C.J := rfl

/-- Partition endpoint `C.toStepWeight.e b` equals `√(C.E b)`. -/
@[simp, grind =]
theorem toStepWeight_e (C : LaguerreCertificate n) (b : Fin (C.M + 1)) :
    C.toStepWeight.e b = Real.sqrt (C.E b : ℝ) := rfl

/-- Step height `C.toStepWeight.g b` equals `(C.stepHeight b : ℝ)`. -/
@[simp, grind =]
theorem toStepWeight_g (C : LaguerreCertificate n) (b : Fin C.M) :
    C.toStepWeight.g b = (C.stepHeight b : ℝ) := rfl

/-- Totalized partition point `C.toStepWeight.partPt k` equals `√(C.partSq k)`. -/
@[simp, grind =]
theorem toStepWeight_partPt (C : LaguerreCertificate n) (k : ℕ) :
    C.toStepWeight.partPt k = Real.sqrt (C.partSq k : ℝ) := by
  by_cases hk : k < C.M + 1
  · have hk' : k < C.toStepWeight.M + 1 := hk
    rw [C.toStepWeight.partPt_of_lt hk', C.partSq_of_lt hk]
    rfl
  · have hk' : C.toStepWeight.M + 1 ≤ k := not_lt.mp hk
    rw [C.toStepWeight.partPt_of_ge hk', C.partSq_of_ge (not_lt.mp hk),
      Rat.cast_zero, Real.sqrt_zero]

/-- Totalized step height `C.toStepWeight.heightExt b` equals `(C.stepHeightExt b : ℝ)`. -/
@[simp, grind =]
theorem toStepWeight_heightExt (C : LaguerreCertificate n) (b : ℕ) :
    C.toStepWeight.heightExt b = (C.stepHeightExt b : ℝ) := by
  by_cases hb : b < C.M
  · have hb' : b < C.toStepWeight.M := hb
    rw [C.toStepWeight.heightExt_of_lt hb', C.stepHeightExt_of_lt hb]
    rfl
  · have hb' : C.toStepWeight.M ≤ b := not_lt.mp hb
    rw [C.toStepWeight.heightExt_of_ge hb', C.stepHeightExt_of_ge (not_lt.mp hb), Rat.cast_zero]

/-- Canonical-scale radial Laguerre–Gaussian Schwartz function
$f(x) = p(2\pi \|x\|^2) e^{-\pi \|x\|^2}$ on $\mathbb{R}^n$. -/
noncomputable def canonicalSchwartz (C : LaguerreCertificate n) :
    𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  SchwartzMap.radialPolyGaussian C.primalPolyReal (2 * Real.pi) Real.pi_pos

/-- Definitional unfolding of `LaguerreCertificate.canonicalSchwartz`. -/
theorem canonicalSchwartz_def (C : LaguerreCertificate n) :
    C.canonicalSchwartz =
      SchwartzMap.radialPolyGaussian C.primalPolyReal (2 * Real.pi) Real.pi_pos := rfl

/-- Pointwise evaluation of `C.canonicalSchwartz`. -/
@[simp, grind =]
theorem canonicalSchwartz_apply (C : LaguerreCertificate n) (x : EuclideanSpace ℝ (Fin n)) :
    C.canonicalSchwartz x =
      C.primalPolyReal.eval (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  rw [canonicalSchwartz_def, SchwartzMap.radialPolyGaussian_apply]

/-- Fourier transform of `C.canonicalSchwartz` in dimension $n \ge 1$:
$\widehat f(y) = q(2\pi \|y\|^2) e^{-\pi \|y\|^2}$. -/
theorem fourier_canonicalSchwartz (C : LaguerreCertificate n) (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 (C.canonicalSchwartz.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y =
      ((C.dualPolyReal.eval (2 * Real.pi * ‖y‖ ^ 2) * Real.exp (-Real.pi * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  rw [SchwartzMap.ofRealSchwartz_def, canonicalSchwartz_def, primalPolyReal_def,
    SchwartzMap.fourier_radialPolyGaussian_laguerreCombo hn C.K (fun k ↦ (C.c k : ℝ)) y,
    ← dualPolyReal_def]

/-- Scale-$\tau_0$ rescaled radial Laguerre–Gaussian Schwartz function
$h(x) = p(\tau_0 \|x\|^2) e^{-\tau_0 \|x\|^2 / 2}$ on $\mathbb{R}^n$ for $\tau_0 > 0$. -/
noncomputable def rescaledSchwartz (C : LaguerreCertificate n) (hτ₀ : 0 < C.τ₀) :
    𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  SchwartzMap.radialPolyGaussian C.primalPolyReal (C.τ₀ : ℝ) (half_pos (Rat.cast_pos.mpr hτ₀))

/-- Definitional unfolding of `LaguerreCertificate.rescaledSchwartz`. -/
theorem rescaledSchwartz_def (C : LaguerreCertificate n) (hτ₀ : 0 < C.τ₀) :
    C.rescaledSchwartz hτ₀ =
      SchwartzMap.radialPolyGaussian C.primalPolyReal (C.τ₀ : ℝ)
        (half_pos (Rat.cast_pos.mpr hτ₀)) := rfl

/-- Pointwise evaluation of `C.rescaledSchwartz`. -/
@[simp, grind =]
theorem rescaledSchwartz_apply (C : LaguerreCertificate n) (hτ₀ : 0 < C.τ₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    C.rescaledSchwartz hτ₀ x =
      C.primalPolyReal.eval ((C.τ₀ : ℝ) * ‖x‖ ^ 2) *
        Real.exp (-((C.τ₀ : ℝ) / 2) * ‖x‖ ^ 2) := by
  rw [rescaledSchwartz_def, SchwartzMap.radialPolyGaussian_apply]

/-- Spatial rescaling relation $h(x) = f(\sqrt{\tau_0 / (2\pi)} \, x)$ between
`rescaledSchwartz` and `canonicalSchwartz`. -/
theorem rescaledSchwartz_apply_eq_canonicalSchwartz (C : LaguerreCertificate n) (hτ₀ : 0 < C.τ₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    C.rescaledSchwartz hτ₀ x =
      C.canonicalSchwartz (Real.sqrt ((C.τ₀ : ℝ) / (2 * Real.pi)) • x) := by
  have hτ_real : (0 : ℝ) < (C.τ₀ : ℝ) := Rat.cast_pos.mpr hτ₀
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [rescaledSchwartz_apply, canonicalSchwartz_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (div_pos hτ_real h2pi_pos).le]
  have h1 : 2 * Real.pi * ((C.τ₀ : ℝ) / (2 * Real.pi) * ‖x‖ ^ 2) = (C.τ₀ : ℝ) * ‖x‖ ^ 2 := by
    field_simp [h2pi_pos.ne']
  have h2 : -Real.pi * ((C.τ₀ : ℝ) / (2 * Real.pi) * ‖x‖ ^ 2) =
      -((C.τ₀ : ℝ) / 2) * ‖x‖ ^ 2 := by field_simp [Real.pi_ne_zero]
  rw [h1, h2]

/-- Fourier scaling relation $\widehat h(y) = (2\pi / \tau_0)^{n / 2}
\widehat f(\sqrt{2\pi / \tau_0} \, y)$ between `rescaledSchwartz` and `canonicalSchwartz`. -/
theorem fourier_rescaledSchwartz_eq_canonicalSchwartz (C : LaguerreCertificate n)
    (hτ₀ : 0 < C.τ₀) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((C.rescaledSchwartz hτ₀).ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((2 * Real.pi / (C.τ₀ : ℝ)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        𝓕 (C.canonicalSchwartz.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ)
          (Real.sqrt (2 * Real.pi / (C.τ₀ : ℝ)) • y) := by
  have hτ_real : (0 : ℝ) < (C.τ₀ : ℝ) := Rat.cast_pos.mpr hτ₀
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  set lam : ℝ := Real.sqrt ((C.τ₀ : ℝ) / (2 * Real.pi))
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (div_pos hτ_real h2pi_pos)
  have hdil : ((C.rescaledSchwartz hτ₀).ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) =
      fun x ↦ (C.canonicalSchwartz.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) (lam • x) := by
    ext x
    simp only [SchwartzMap.ofRealSchwartz_apply, C.rescaledSchwartz_apply_eq_canonicalSchwartz hτ₀]
    rfl
  rw [hdil,
    TauCeti.fourier_comp_smul
      (C.canonicalSchwartz.ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) lam y,
    finrank_euclideanSpace_fin]
  have hinv_lam : lam⁻¹ = Real.sqrt (2 * Real.pi / (C.τ₀ : ℝ)) := by
    dsimp only [lam]; rw [Real.sqrt_div hτ_real.le, inv_div, ← Real.sqrt_div h2pi_pos.le]
  have hscale : |lam ^ n|⁻¹ = (2 * Real.pi / (C.τ₀ : ℝ)) ^ ((n : ℝ) / 2) := by
    rw [abs_of_pos (pow_pos hlam_pos n), ← inv_pow, hinv_lam, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ n, ← Real.rpow_mul (div_pos h2pi_pos hτ_real).le,
      show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]
  rw [hscale, hinv_lam, Complex.real_smul]

/-! ### 3. Certificate validity predicate and analytic/combinatorial bridges -/

/-- Exact validity predicate for a `LaguerreCertificate n`, combining the dimension and
partition-point conditions on $(J, M, E_b, \Gamma_b)$ with strict positivity of the dual polynomial
$q$ on $[0, \infty)$, quadratic Taylor majorization of $p$ on each rescaled interval
$[\tau_b, \tau_{b + 1}]$, and strict negativity of $p$ on $[\tau_M, \infty)$. -/
def IsValid (C : LaguerreCertificate n) : Prop :=
  2 ≤ n ∧ 0 < C.τ₀ ∧ 0 < C.J ∧ C.J < C.M ∧
    C.E 0 = 1 ∧ StrictMono C.E ∧ C.partSq C.J = 2 ∧
    C.E (Fin.last C.M) < 4 ∧ (n : ℚ) * ratCosetCoherence (C.E (Fin.last C.M)) ^ 2 < 1 ∧
    (∀ b : Fin C.M, 0 ≤ C.Γ b) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < C.dualPolyReal.eval t) ∧
    (∀ (b : Fin C.M) (t : ℝ), (C.τ b.castSucc : ℝ) ≤ t → t ≤ (C.τ b.succ : ℝ) →
      0 ≤ (C.Γ b : ℝ) *
        (1 + (t - (C.τ b.castSucc : ℝ)) / 2 + (t - (C.τ b.castSucc : ℝ)) ^ 2 / 8) -
        C.primalPolyReal.eval t) ∧
    (∀ t : ℝ, (C.τ (Fin.last C.M) : ℝ) ≤ t → C.primalPolyReal.eval t < 0)

/-- Definitional unfolding of `LaguerreCertificate.IsValid`. -/
theorem isValid_def (C : LaguerreCertificate n) :
    C.IsValid =
      (2 ≤ n ∧ 0 < C.τ₀ ∧ 0 < C.J ∧ C.J < C.M ∧
        C.E 0 = 1 ∧ StrictMono C.E ∧ C.partSq C.J = 2 ∧
        C.E (Fin.last C.M) < 4 ∧ (n : ℚ) * ratCosetCoherence (C.E (Fin.last C.M)) ^ 2 < 1 ∧
        (∀ b : Fin C.M, 0 ≤ C.Γ b) ∧
        (∀ t : ℝ, 0 ≤ t → 0 < C.dualPolyReal.eval t) ∧
        (∀ (b : Fin C.M) (t : ℝ), (C.τ b.castSucc : ℝ) ≤ t → t ≤ (C.τ b.succ : ℝ) →
          0 ≤ (C.Γ b : ℝ) *
            (1 + (t - (C.τ b.castSucc : ℝ)) / 2 + (t - (C.τ b.castSucc : ℝ)) ^ 2 / 8) -
            C.primalPolyReal.eval t) ∧
        (∀ t : ℝ, (C.τ (Fin.last C.M) : ℝ) ≤ t → C.primalPolyReal.eval t < 0)) := rfl

/-- Equivalence unfolding `LaguerreCertificate.IsValid` into its explicit conjuncts. -/
@[simp, grind =]
theorem isValid_iff {C : LaguerreCertificate n} :
    C.IsValid ↔
      2 ≤ n ∧ 0 < C.τ₀ ∧ 0 < C.J ∧ C.J < C.M ∧
        C.E 0 = 1 ∧ StrictMono C.E ∧ C.partSq C.J = 2 ∧
        C.E (Fin.last C.M) < 4 ∧ (n : ℚ) * ratCosetCoherence (C.E (Fin.last C.M)) ^ 2 < 1 ∧
        (∀ b : Fin C.M, 0 ≤ C.Γ b) ∧
        (∀ t : ℝ, 0 ≤ t → 0 < C.dualPolyReal.eval t) ∧
        (∀ (b : Fin C.M) (t : ℝ), (C.τ b.castSucc : ℝ) ≤ t → t ≤ (C.τ b.succ : ℝ) →
          0 ≤ (C.Γ b : ℝ) *
            (1 + (t - (C.τ b.castSucc : ℝ)) / 2 + (t - (C.τ b.castSucc : ℝ)) ^ 2 / 8) -
            C.primalPolyReal.eval t) ∧
        (∀ t : ℝ, (C.τ (Fin.last C.M) : ℝ) ≤ t → C.primalPolyReal.eval t < 0) := Iff.rfl

namespace IsValid

variable {C : LaguerreCertificate n}

/-- A valid `LaguerreCertificate n` requires dimension `2 ≤ n`. -/
theorem two_le_dim (hC : C.IsValid) : 2 ≤ n := hC.1

/-- A valid `LaguerreCertificate n` satisfies `1 ≤ n`. -/
theorem one_le_dim (hC : C.IsValid) : 1 ≤ n := Nat.one_le_of_lt hC.two_le_dim

/-- A valid certificate has strictly positive Gaussian scale `0 < C.τ₀`. -/
theorem τ₀_pos (hC : C.IsValid) : 0 < C.τ₀ := hC.2.1

/-- A valid certificate satisfies `0 < C.J`. -/
theorem J_pos (hC : C.IsValid) : 0 < C.J := hC.2.2.1

/-- A valid certificate satisfies `C.J < C.M`. -/
theorem J_lt_M (hC : C.IsValid) : C.J < C.M := hC.2.2.2.1

/-- A valid certificate starts at squared radius `C.E 0 = 1`. -/
theorem E_zero (hC : C.IsValid) : C.E 0 = 1 := hC.2.2.2.2.1

/-- A valid certificate has strictly increasing squared partition points `C.E`. -/
theorem strictMono_E (hC : C.IsValid) : StrictMono C.E := hC.2.2.2.2.2.1

/-- A valid certificate marks `C.partSq C.J = 2`. -/
theorem partSq_J (hC : C.IsValid) : C.partSq C.J = 2 := hC.2.2.2.2.2.2.1

/-- A valid certificate satisfies `C.E (Fin.last C.M) < 4`. -/
theorem E_last_lt_four (hC : C.IsValid) : C.E (Fin.last C.M) < 4 := hC.2.2.2.2.2.2.2.1

/-- A valid certificate satisfies `n * ratCosetCoherence (C.E (Fin.last C.M)) ^ 2 < 1`. -/
theorem mul_ratCosetCoherence_last_sq_lt_one (hC : C.IsValid) :
    (n : ℚ) * ratCosetCoherence (C.E (Fin.last C.M)) ^ 2 < 1 := hC.2.2.2.2.2.2.2.2.1

/-- Every annulus majorant coefficient `C.Γ b` of a valid certificate is nonnegative. -/
theorem Γ_nonneg (hC : C.IsValid) (b : Fin C.M) : 0 ≤ C.Γ b := hC.2.2.2.2.2.2.2.2.2.1 b

/-- The dual polynomial `C.dualPolyReal` of a valid certificate is strictly positive on `[0, ∞)`.
-/
theorem dualPolyReal_eval_pos (hC : C.IsValid) {t : ℝ} (ht : 0 ≤ t) :
    0 < C.dualPolyReal.eval t := hC.2.2.2.2.2.2.2.2.2.2.1 t ht

/-- Quadratic Taylor majorant inequality on `[τ_b, τ_{b + 1}]` for a valid certificate. -/
theorem quad_check (hC : C.IsValid) (b : Fin C.M) {t : ℝ}
    (hlo : (C.τ b.castSucc : ℝ) ≤ t) (hhi : t ≤ (C.τ b.succ : ℝ)) :
    0 ≤ (C.Γ b : ℝ) *
      (1 + (t - (C.τ b.castSucc : ℝ)) / 2 + (t - (C.τ b.castSucc : ℝ)) ^ 2 / 8) -
      C.primalPolyReal.eval t := hC.2.2.2.2.2.2.2.2.2.2.2.1 b t hlo hhi

/-- The primal polynomial `C.primalPolyReal` of a valid certificate is strictly negative on
`[τ_M, ∞)`. -/
theorem primalPolyReal_eval_neg (hC : C.IsValid) {t : ℝ} (ht : (C.τ (Fin.last C.M) : ℝ) ≤ t) :
    C.primalPolyReal.eval t < 0 := hC.2.2.2.2.2.2.2.2.2.2.2.2 t ht

/-- Every squared partition point `C.E b` of a valid certificate is strictly positive. -/
theorem E_pos (hC : C.IsValid) (b : Fin (C.M + 1)) : 0 < C.E b :=
  zero_lt_one.trans_le (hC.E_zero ▸ hC.strictMono_E.monotone (Fin.zero_le b))

/-- For `k < C.M + 1`, `0 < C.partSq k` for any valid certificate. -/
theorem partSq_pos (hC : C.IsValid) {k : ℕ} (hk : k < C.M + 1) : 0 < C.partSq k := by
  rw [C.partSq_of_lt hk]; exact hC.E_pos ⟨k, hk⟩

/-- The final squared partition point `C.E (Fin.last C.M)` of a valid certificate is at least `2`.
-/
theorem two_le_E_last (hC : C.IsValid) : 2 ≤ C.E (Fin.last C.M) := by
  have hJM : C.J < C.M + 1 := Nat.lt_succ_of_lt hC.J_lt_M
  have hEJ : C.E ⟨C.J, hJM⟩ = 2 := (C.partSq_of_lt hJM).symm.trans hC.partSq_J
  exact hEJ ▸ hC.strictMono_E.monotone (Fin.le_last ⟨C.J, hJM⟩)

/-- Every rescaled node `C.τ b` of a valid certificate is strictly positive. -/
theorem τ_pos (hC : C.IsValid) (b : Fin (C.M + 1)) : 0 < C.τ b := by
  rw [C.τ_def]; exact mul_pos hC.τ₀_pos (hC.E_pos b)

/-- Every backward-monotonized rational height `C.stepHeight b` of a valid certificate is
nonnegative. -/
theorem stepHeight_nonneg (hC : C.IsValid) (b : Fin C.M) : 0 ≤ C.stepHeight b := by
  refine (?_ : 0 ≤ C.rawHeight b).trans (C.rawHeight_le_stepHeight b)
  rw [C.rawHeight_def]
  exact mul_nonneg (hC.Γ_nonneg b)
    (inv_nonneg.mpr (ratExpTruncSum_pos (half_pos (hC.τ_pos b.castSucc)).le).le)

/-- Every valid `LaguerreCertificate n` induces an admissible `StepWeight n`. -/
theorem isAdmissible_toStepWeight (hC : C.IsValid) : C.toStepWeight.IsAdmissible := by
  rw [StepWeight.isAdmissible_iff]
  refine ⟨hC.J_pos, hC.J_lt_M, ?_, ?_, ?_, ?_, fun b ↦ Rat.cast_nonneg.mpr (hC.stepHeight_nonneg b),
    fun b₁ b₂ hb₁ hle ↦ Rat.cast_le.mpr (C.stepHeight_antitone_of_J_le hb₁ hle)⟩
  · change Real.sqrt (C.E 0 : ℝ) = 1
    rw [hC.E_zero, Rat.cast_one, Real.sqrt_one]
  · intro b₁ b₂ hlt
    exact Real.sqrt_lt_sqrt (Rat.cast_nonneg.mpr (hC.E_pos b₁).le)
      (Rat.cast_lt.mpr (hC.strictMono_E hlt))
  · rw [C.toStepWeight_J, C.toStepWeight_partPt, hC.partSq_J, Rat.cast_ofNat]
  · exact (sqrt_cast_lt_cosetRadiusLimit_iff hC.two_le_dim hC.two_le_E_last).mpr
      ⟨hC.E_last_lt_four, hC.mul_ratCosetCoherence_last_sq_lt_one⟩

/-- Casting `C.ratEmptyBudget` to `ℝ` agrees with `C.toStepWeight.emptyBudget`. -/
theorem cast_ratEmptyBudget_eq_emptyBudget (hC : C.IsValid) :
    (C.ratEmptyBudget : ℝ) = C.toStepWeight.emptyBudget := by
  rw [C.ratEmptyBudget_def, StepWeight.emptyBudget_def, C.toStepWeight_J, C.toStepWeight_M]
  push_cast
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb1 : b + 1 < C.M + 1 := Nat.succ_lt_succ (Finset.mem_Ico.mp hb).2
  rw [C.toStepWeight_heightExt, C.toStepWeight_heightExt, C.toStepWeight_partPt,
    ratUncondPairBound_eq_uncondPairBound n (hC.partSq_pos hb1).le]

/-- For `j < C.J`, casting `C.ratShortBudget j` to `ℝ` agrees with `C.toStepWeight.shortBudget j`.
-/
theorem cast_ratShortBudget_eq_shortBudget (hC : C.IsValid) {j : ℕ} (hj : j < C.J) :
    (C.ratShortBudget j : ℝ) = C.toStepWeight.shortBudget j := by
  have hj1 : j + 1 < C.M + 1 := Nat.succ_lt_succ (hj.trans hC.J_lt_M)
  rw [C.ratShortBudget_def, StepWeight.shortBudget_def, C.toStepWeight_J, C.toStepWeight_M,
    C.toStepWeight_heightExt]
  push_cast; congr 1
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb1 : b + 1 < C.M + 1 := Nat.succ_lt_succ (Finset.mem_Ico.mp hb).2
  rw [C.toStepWeight_heightExt, C.toStepWeight_heightExt, C.toStepWeight_partPt,
    C.toStepWeight_partPt,
    ratCondPairBound_eq_condPairBound n (hC.partSq_pos hj1) (hC.partSq_pos hb1)]

/-- Casting the rational certificate budget `C.ratBudget` to `ℝ` equals `C.toStepWeight.budget`. -/
theorem cast_ratBudget_eq_budget (hC : C.IsValid) :
    (C.ratBudget : ℝ) = C.toStepWeight.budget := by
  refine le_antisymm ?_ ?_
  · have hmem := Finset.max'_mem
      (insert C.ratEmptyBudget ((Finset.range C.J).image C.ratShortBudget))
      (Finset.insert_nonempty _ _)
    rw [← C.ratBudget_def, Finset.mem_insert] at hmem
    rcases hmem with h0 | hmem'
    · rw [h0, hC.cast_ratEmptyBudget_eq_emptyBudget]; exact C.toStepWeight.le_budget_emptyBudget
    · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hmem'
      have hj_lt : j < C.J := Finset.mem_range.mp hj
      rw [← hj_eq, hC.cast_ratShortBudget_eq_shortBudget hj_lt]
      exact C.toStepWeight.le_budget_shortBudget hj_lt
  · rw [StepWeight.budget_le_iff, C.toStepWeight_J]
    exact ⟨hC.cast_ratEmptyBudget_eq_emptyBudget ▸ Rat.cast_le.mpr C.le_ratBudget_ratEmptyBudget,
      fun j hj ↦ hC.cast_ratShortBudget_eq_shortBudget hj ▸
        Rat.cast_le.mpr (C.le_ratBudget_ratShortBudget hj)⟩

/-- For any valid certificate, the rational dual polynomial satisfies `0 < C.dualPoly.eval 0`. -/
theorem dualPoly_eval_zero_pos (hC : C.IsValid) : 0 < C.dualPoly.eval 0 := by
  have h0 : 0 < C.dualPolyReal.eval ((0 : ℚ) : ℝ) := hC.dualPolyReal_eval_pos (by norm_num)
  rw [C.eval_dualPolyReal_cast] at h0
  exact Rat.cast_pos.mp h0

/-- Explicit formula for the Fourier transform of `C.rescaledSchwartz hC.τ₀_pos` in terms of
`C.dualPolyReal`. -/
theorem fourier_rescaledSchwartz_eq (hC : C.IsValid) (y : EuclideanSpace ℝ (Fin n)) :
    𝓕 ((C.rescaledSchwartz hC.τ₀_pos).ofRealSchwartz : EuclideanSpace ℝ (Fin n) → ℂ) y =
      (((2 * Real.pi / (C.τ₀ : ℝ)) ^ ((n : ℝ) / 2) *
        C.dualPolyReal.eval (4 * Real.pi ^ 2 / (C.τ₀ : ℝ) * ‖y‖ ^ 2) *
        Real.exp (-2 * Real.pi ^ 2 / (C.τ₀ : ℝ) * ‖y‖ ^ 2) : ℝ) : ℂ) := by
  rw [SchwartzMap.ofRealSchwartz_def, C.rescaledSchwartz_def, C.primalPolyReal_def,
    SchwartzMap.fourier_radialPolyGaussian_laguerreCombo_rescaled hC.one_le_dim C.K
      (fun k ↦ (C.c k : ℝ)) (Rat.cast_pos.mpr hC.τ₀_pos) y,
    ← C.dualPolyReal_def]

/-- For any valid certificate, the real part of the Fourier transform of `C.rescaledSchwartz` is
strictly positive everywhere on $\mathbb{R}^n$. -/
theorem fourier_rescaledSchwartz_re_pos (hC : C.IsValid) (y : EuclideanSpace ℝ (Fin n)) :
    0 < (𝓕 ((C.rescaledSchwartz hC.τ₀_pos).ofRealSchwartz :
      EuclideanSpace ℝ (Fin n) → ℂ) y).re := by
  have hτ_real : (0 : ℝ) < (C.τ₀ : ℝ) := Rat.cast_pos.mpr hC.τ₀_pos
  have hscale_pos : 0 < (2 * Real.pi / (C.τ₀ : ℝ)) ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos (div_pos (by positivity) hτ_real) _
  rw [hC.fourier_rescaledSchwartz_eq y, Complex.ofReal_re]
  exact mul_pos (mul_pos hscale_pos (hC.dualPolyReal_eval_pos (by positivity))) (Real.exp_pos _)

open scoped ComplexOrder in
/-- For any valid certificate, the Fourier transform of `C.rescaledSchwartz` is nonnegative in
`ComplexOrder` everywhere on $\mathbb{R}^n$. -/
theorem fourier_rescaledSchwartz_complexOrder_nonneg (hC : C.IsValid)
    (y : EuclideanSpace ℝ (Fin n)) :
    (0 : ℂ) ≤ 𝓕 ((C.rescaledSchwartz hC.τ₀_pos).ofRealSchwartz :
      EuclideanSpace ℝ (Fin n) → ℂ) y := by
  have hre := hC.fourier_rescaledSchwartz_re_pos y
  rw [hC.fourier_rescaledSchwartz_eq y] at hre ⊢
  rw [Complex.ofReal_re] at hre
  exact Complex.zero_le_real.mpr hre.le

/-- Zero-frequency evaluation $\widehat h(0) = (2\pi / \tau_0)^{n / 2} q(0)$ for any valid
certificate. -/
theorem fourier_rescaledSchwartz_zero_re (hC : C.IsValid) :
    (𝓕 ((C.rescaledSchwartz hC.τ₀_pos).ofRealSchwartz :
      EuclideanSpace ℝ (Fin n) → ℂ) 0).re =
      (2 * Real.pi / (C.τ₀ : ℝ)) ^ ((n : ℝ) / 2) * ((C.dualPoly.eval 0 : ℚ) : ℝ) := by
  rw [hC.fourier_rescaledSchwartz_eq 0, Complex.ofReal_re]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one]
  rw [← Rat.cast_zero, C.eval_dualPolyReal_cast]

/-- Origin evaluation $h(0) = p(0)$ of `C.rescaledSchwartz` for any valid certificate. -/
theorem rescaledSchwartz_zero (hC : C.IsValid) :
    C.rescaledSchwartz hC.τ₀_pos 0 = ((C.primalPoly.eval 0 : ℚ) : ℝ) := by
  rw [C.rescaledSchwartz_apply]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, mul_one]
  rw [← Rat.cast_zero, C.eval_primalPolyReal_cast]

/-- Pointwise step-weight majorization: for any valid certificate and $1 \le \|x\| < e_M$,
`C.rescaledSchwartz hC.τ₀_pos x ≤ C.toStepWeight.eval ‖x‖`. -/
theorem rescaledSchwartz_le_toStepWeight (hC : C.IsValid) {x : EuclideanSpace ℝ (Fin n)}
    (hx_lo : 1 ≤ ‖x‖) (hx_hi : ‖x‖ < C.toStepWeight.e (Fin.last C.M)) :
    C.rescaledSchwartz hC.τ₀_pos x ≤ C.toStepWeight.eval ‖x‖ := by
  have hAdm : C.toStepWeight.IsAdmissible := hC.isAdmissible_toStepWeight
  have hpt0 : C.toStepWeight.partPt 0 ≤ ‖x‖ := by
    rw [C.toStepWeight_partPt, C.partSq_of_lt (Nat.succ_pos _)]
    have h0 : C.E ⟨0, Nat.succ_pos _⟩ = 1 := hC.E_zero
    rwa [h0, Rat.cast_one, Real.sqrt_one]
  have hptM : ‖x‖ < C.toStepWeight.partPt C.toStepWeight.M := by
    rw [C.toStepWeight_M, C.toStepWeight_partPt, C.partSq_of_lt (Nat.lt_succ_self _)]; exact hx_hi
  obtain ⟨b₀, -, -, hlo_x, hhi_x⟩ :=
    C.toStepWeight.exists_mem_Ico_of_partPt (Nat.lt_succ_self _) hpt0 hptM (Nat.zero_le _)
  rw [C.toStepWeight.eval_of_mem_Ico hAdm.strictMono_e b₀ ⟨hlo_x, hhi_x⟩]
  let b : Fin C.M := b₀
  change C.rescaledSchwartz hC.τ₀_pos x ≤ (C.stepHeight b : ℝ)
  have hlo_b : Real.sqrt (C.E b.castSucc : ℝ) ≤ ‖x‖ := hlo_x
  have hhi_b : ‖x‖ < Real.sqrt (C.E b.succ : ℝ) := hhi_x
  have hsq_lo : (C.E b.castSucc : ℝ) ≤ ‖x‖ ^ 2 := by
    have hsq := sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x) |>.mpr hlo_b
    rwa [Real.sq_sqrt (Rat.cast_nonneg.mpr (hC.E_pos b.castSucc).le)] at hsq
  have hsq_hi : ‖x‖ ^ 2 ≤ (C.E b.succ : ℝ) := by
    have hsq := sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _) |>.mpr hhi_b.le
    rwa [Real.sq_sqrt (Rat.cast_nonneg.mpr (hC.E_pos b.succ).le)] at hsq
  have hτ0_pos : (0 : ℝ) < (C.τ₀ : ℝ) := Rat.cast_pos.mpr hC.τ₀_pos
  set t : ℝ := (C.τ₀ : ℝ) * ‖x‖ ^ 2
  have ht_lo : (C.τ b.castSucc : ℝ) ≤ t := by
    rw [C.τ_def, Rat.cast_mul]; exact mul_le_mul_of_nonneg_left hsq_lo hτ0_pos.le
  have ht_hi : t ≤ (C.τ b.succ : ℝ) := by
    rw [C.τ_def, Rat.cast_mul]; exact mul_le_mul_of_nonneg_left hsq_hi hτ0_pos.le
  have hquad := poly_mul_exp_neg_half_le_of_quad_check
    (Rat.cast_nonneg.mpr (hC.Γ_nonneg b)) ht_lo (hC.quad_check b ht_lo ht_hi)
  have hlhs : C.rescaledSchwartz hC.τ₀_pos x = C.primalPolyReal.eval t * Real.exp (-t / 2) := by
    rw [C.rescaledSchwartz_apply]; congr 2; dsimp only [t]; ring
  have hraw : (C.Γ b : ℝ) * Real.exp (-(C.τ b.castSucc : ℝ) / 2) ≤ (C.rawHeight b : ℝ) := by
    rw [C.rawHeight_def]
    exact mul_exp_neg_half_le_div_ratExpTruncSum_512 (hC.Γ_nonneg b)
      (hC.τ_pos b.castSucc).le
  exact (hlhs ▸ hquad).trans (hraw.trans (Rat.cast_le.mpr (C.rawHeight_le_stepHeight b)))

/-- Tail strict negativity: for any valid certificate and $\|x\| \ge e_M$,
`C.rescaledSchwartz hC.τ₀_pos x < 0`. -/
theorem rescaledSchwartz_neg_of_ge (hC : C.IsValid) {x : EuclideanSpace ℝ (Fin n)}
    (hx : C.toStepWeight.e (Fin.last C.M) ≤ ‖x‖) :
    C.rescaledSchwartz hC.τ₀_pos x < 0 := by
  rw [C.toStepWeight_e] at hx
  have hsq : (C.E (Fin.last C.M) : ℝ) ≤ ‖x‖ ^ 2 := by
    have h := sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x) |>.mpr hx
    rwa [Real.sq_sqrt (Rat.cast_nonneg.mpr (hC.E_pos (Fin.last C.M)).le)] at h
  have hτ_le : (C.τ (Fin.last C.M) : ℝ) ≤ (C.τ₀ : ℝ) * ‖x‖ ^ 2 := by
    rw [C.τ_def, Rat.cast_mul]; exact mul_le_mul_of_nonneg_left hsq (Rat.cast_pos.mpr hC.τ₀_pos).le
  rw [C.rescaledSchwartz_apply]
  exact mul_neg_of_neg_of_pos (hC.primalPolyReal_eval_neg hτ_le) (Real.exp_pos _)

/-- Tail nonpositivity: for any valid certificate and $\|x\| \ge e_M$,
`C.rescaledSchwartz hC.τ₀_pos x ≤ 0`. -/
theorem rescaledSchwartz_nonpos_of_ge (hC : C.IsValid) {x : EuclideanSpace ℝ (Fin n)}
    (hx : C.toStepWeight.e (Fin.last C.M) ≤ ‖x‖) :
    C.rescaledSchwartz hC.τ₀_pos x ≤ 0 :=
  (hC.rescaledSchwartz_neg_of_ge hx).le

/-- Exact algebraic reduction of the modified linear-programming covolume ratio
$(h(0) + 2(2^n - 1)\kappa(G)) / \widehat h(0)$ to $(\tau_0 / (2\pi))^{n / 2} \rho_+$. -/
theorem rescaledSchwartz_bound_eq_rpow_mul_ρPlus (hC : C.IsValid) :
    (C.rescaledSchwartz hC.τ₀_pos 0 + 2 * ((2 : ℝ) ^ n - 1) * C.toStepWeight.budget) /
        (𝓕 ((C.rescaledSchwartz hC.τ₀_pos).ofRealSchwartz :
          EuclideanSpace ℝ (Fin n) → ℂ) 0).re =
      ((C.τ₀ : ℝ) / (2 * Real.pi)) ^ ((n : ℝ) / 2) * (C.ρPlus : ℝ) := by
  have hτ_real : (0 : ℝ) < (C.τ₀ : ℝ) := Rat.cast_pos.mpr hC.τ₀_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [hC.rescaledSchwartz_zero, ← hC.cast_ratBudget_eq_budget, hC.fourier_rescaledSchwartz_zero_re,
    C.ρPlus_def]
  have hinv_rpow : ((2 * Real.pi / (C.τ₀ : ℝ)) ^ ((n : ℝ) / 2))⁻¹ =
      ((C.τ₀ : ℝ) / (2 * Real.pi)) ^ ((n : ℝ) / 2) := by
    rw [← Real.inv_rpow (div_pos h2pi_pos hτ_real).le, inv_div]
  push_cast
  rw [div_mul_eq_div_div, div_eq_mul_inv _ ((2 * Real.pi / (C.τ₀ : ℝ)) ^ ((n : ℝ) / 2)),
    hinv_rpow]
  ring

/-- Exact algebraic reduction of $v_n 2^{-n} (\tau_0 / (2\pi))^{n / 2} \rho_+$ to the certificate
sphere-packing density formula $\tau_0^{n / 2} \rho_+ / (8^{n / 2} \Gamma(n / 2 + 1))$. -/
theorem unitBallVolume_div_two_pow_mul_rpow_ρPlus (hC : C.IsValid) :
    unitBallVolume n / (2 : ℝ) ^ n *
        (((C.τ₀ : ℝ) / (2 * Real.pi)) ^ ((n : ℝ) / 2) * (C.ρPlus : ℝ)) =
      (C.τ₀ : ℝ) ^ ((n : ℝ) / 2) * (C.ρPlus : ℝ) /
        ((8 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2 + 1)) := by
  have hτ_real : (0 : ℝ) < (C.τ₀ : ℝ) := Rat.cast_pos.mpr hC.τ₀_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h4_pow : (2 : ℝ) ^ n = (4 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      show (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
  have h8_rpow :
      (4 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) = (8 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) zero_le_two]; norm_num
  have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2_ne : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h4_ne : (4 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hΓ_ne : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [unitBallVolume_def, h4_pow, Real.div_rpow hτ_real.le h2pi_pos.le,
    Real.mul_rpow zero_le_two Real.pi_pos.le, ← h8_rpow]
  field_simp

end IsValid

end LaguerreCertificate

/-! ### 4. Concrete non-degenerate valid certificate family in every dimension $n \ge 2$ -/

section LinearCertificateFamily

/-- Explicit degree-`1` Laguerre certificate in dimension `n`, with $K = 1$,
$c = (n / 2 + 1, 1)$, $\tau_0 = n$, $M = 2$, $J = 1$, $E = (1, 2, 2 + 1 / (2n))$, and
$\Gamma = (1, 0)$, giving primal polynomial $p(t) = (n + 1) - t$ and dual polynomial
$q(t) = 1 + t$. -/
def linearLaguerreCertificate (n : ℕ) : LaguerreCertificate n where
  K := 1
  c := ![(n : ℚ) / 2 + 1, 1]
  τ₀ := (n : ℚ)
  M := 2
  J := 1
  E := ![1, 2, 2 + 1 / (2 * (n : ℚ))]
  Γ := ![1, 0]

/-- Definitional unfolding of `linearLaguerreCertificate`. -/
theorem linearLaguerreCertificate_def (n : ℕ) :
    linearLaguerreCertificate n =
      ⟨1, ![(n : ℚ) / 2 + 1, 1], (n : ℚ), 2, 1, ![1, 2, 2 + 1 / (2 * (n : ℚ))], ![1, 0]⟩ := rfl

/-- Primal polynomial of `linearLaguerreCertificate n` over `ℚ`: $p(X) = (n + 1) - X$. -/
theorem primalPoly_linearLaguerreCertificate (n : ℕ) :
    (linearLaguerreCertificate n).primalPoly = Polynomial.C ((n : ℚ) + 1) - Polynomial.X := by
  rw [LaguerreCertificate.primalPoly_def, linearLaguerreCertificate_def,
    Polynomial.laguerreCombo_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Fin.val_zero, Polynomial.genLaguerre_zero, mul_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_one, Polynomial.genLaguerre_one,
    map_one, one_mul, show (n : ℚ) / 2 - 1 + 1 = (n : ℚ) / 2 by ring]
  have hc : Polynomial.C ((n : ℚ) + 1) =
      Polynomial.C ((n : ℚ) / 2 + 1) + Polynomial.C ((n : ℚ) / 2) := by
    rw [← map_add]; congr 1; ring
  rw [hc]
  ring

/-- Dual polynomial of `linearLaguerreCertificate n` over `ℚ`: $q(X) = 1 + X$. -/
theorem dualPoly_linearLaguerreCertificate (n : ℕ) :
    (linearLaguerreCertificate n).dualPoly = 1 + Polynomial.X := by
  rw [LaguerreCertificate.dualPoly_def, linearLaguerreCertificate_def,
    Polynomial.laguerreDualCombo_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, Matrix.cons_val_zero, one_mul, Polynomial.genLaguerre_zero,
    mul_one, Fin.val_one, pow_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Polynomial.genLaguerre_one, map_neg, map_one, neg_one_mul,
    show (n : ℚ) / 2 - 1 + 1 = (n : ℚ) / 2 by ring]
  rw [neg_sub, sub_eq_neg_add, ← add_assoc]
  congr 1
  rw [← sub_eq_add_neg, ← map_sub, show (n : ℚ) / 2 + 1 - (n : ℚ) / 2 = 1 by ring, map_one]

/-- Real primal polynomial of `linearLaguerreCertificate n`: $p(X) = (n + 1) - X$. -/
theorem primalPolyReal_linearLaguerreCertificate (n : ℕ) :
    (linearLaguerreCertificate n).primalPolyReal = Polynomial.C ((n : ℝ) + 1) - Polynomial.X := by
  rw [← (linearLaguerreCertificate n).map_primalPoly, primalPoly_linearLaguerreCertificate]; simp

/-- Real dual polynomial of `linearLaguerreCertificate n`: $q(X) = 1 + X$. -/
theorem dualPolyReal_linearLaguerreCertificate (n : ℕ) :
    (linearLaguerreCertificate n).dualPolyReal = 1 + Polynomial.X := by
  rw [← (linearLaguerreCertificate n).map_dualPoly, dualPoly_linearLaguerreCertificate]; simp

/-- For every dimension $n \ge 2$, `linearLaguerreCertificate n` satisfies
`LaguerreCertificate.IsValid`. -/
theorem isValid_linearLaguerreCertificate {n : ℕ} (hn : 2 ≤ n) :
    (linearLaguerreCertificate n).IsValid := by
  have hn_q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos_q : (0 : ℚ) < (n : ℚ) := by linarith
  have h2n_pos_q : (0 : ℚ) < 2 * (n : ℚ) := by positivity
  have hinv_pos : (0 : ℚ) < 1 / (2 * (n : ℚ)) := by positivity
  have hinv_lt_two : 1 / (2 * (n : ℚ)) < 2 := (div_lt_iff₀ h2n_pos_q).mpr (by linarith)
  rw [LaguerreCertificate.isValid_iff]
  refine ⟨hn, hn_pos_q, zero_lt_one, one_lt_two, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change StrictMono (![1, 2, 2 + 1 / (2 * (n : ℚ))] : Fin 3 → ℚ)
    intro i j hij
    rw [Fin.lt_def] at hij
    fin_cases i <;> fin_cases j
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hij ⊢
    all_goals first | omega | linarith
  · simp [linearLaguerreCertificate, LaguerreCertificate.partSq]
  · change 2 + 1 / (2 * (n : ℚ)) < 4; linarith
  · change (n : ℚ) * ratCosetCoherence (2 + 1 / (2 * (n : ℚ))) ^ 2 < 1
    have h4n1_pos : (0 : ℚ) < 4 * (n : ℚ) + 1 := by positivity
    have hcoh_eq : ratCosetCoherence (2 + 1 / (2 * (n : ℚ))) = 1 / (4 * (n : ℚ) + 1) := by
      rw [ratCosetCoherence_def]; field_simp; ring
    rw [hcoh_eq, div_pow, one_pow, mul_one_div, div_lt_one (sq_pos_of_pos h4n1_pos)]
    nlinarith
  · change ∀ b : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℚ) b
    intro b; fin_cases b <;> norm_num
  · intro t ht
    rw [dualPolyReal_linearLaguerreCertificate]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]; linarith
  · rw [primalPolyReal_linearLaguerreCertificate]
    dsimp only [linearLaguerreCertificate, LaguerreCertificate.τ]
    intro b t hlo _
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, Fin.castSucc_zero, Matrix.cons_val_zero, mul_one,
        Rat.cast_natCast, Rat.cast_one] at hlo ⊢
      nlinarith [sq_nonneg (t - (n : ℝ))]
    · simp only [Fin.mk_one, Fin.isValue, Fin.reduceCastSucc, Matrix.cons_val_one,
        Matrix.cons_val_zero, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat,
        Rat.cast_zero] at hlo ⊢
      linarith
  · rw [primalPolyReal_linearLaguerreCertificate]
    dsimp only [linearLaguerreCertificate, LaguerreCertificate.τ]
    intro t ht
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    have hτ2 : (((n : ℚ) * (![1, 2, 2 + 1 / (2 * (n : ℚ))] : Fin 3 → ℚ) (Fin.last 2) : ℚ) : ℝ) =
        2 * (n : ℝ) + 1 / 2 := by
      have hne : (n : ℚ) ≠ 0 := hn_pos_q.ne'
      have hq : (n : ℚ) * (![1, 2, 2 + 1 / (2 * (n : ℚ))] : Fin 3 → ℚ) (Fin.last 2) =
          2 * (n : ℚ) + 1 / 2 := by
        change (n : ℚ) * (2 + 1 / (2 * (n : ℚ))) = 2 * (n : ℚ) + 1 / 2; field_simp
      rw [hq]; push_cast; ring
    rw [hτ2] at ht; linarith

/-- On the spherical shell $1 \le \|x\| < \sqrt{1 + 1 / n}$ in dimension $n \ge 2$, the rescaled
Schwartz auxiliary function of `linearLaguerreCertificate n` is strictly positive, demonstrating
genuine support strictly outside the classical Cohn–Elkies nonpositivity region $\|x\| \ge 1$. -/
theorem rescaledSchwartz_linearLaguerreCertificate_pos_on_shell {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx1 : 1 ≤ ‖x‖) (hx2 : ‖x‖ ^ 2 < 1 + 1 / (n : ℝ)) :
    0 < (linearLaguerreCertificate n).rescaledSchwartz
      (isValid_linearLaguerreCertificate hn).τ₀_pos x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hn)
  have hx_ge : (1 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
  have hprod_lt : (n : ℝ) * ‖x‖ ^ 2 < (n : ℝ) + 1 := by
    have h := mul_lt_mul_of_pos_left hx2 hn_pos
    rwa [mul_add, mul_one, mul_one_div_cancel hn_pos.ne'] at h
  rw [(linearLaguerreCertificate n).rescaledSchwartz_apply,
    primalPolyReal_linearLaguerreCertificate]
  simp only [linearLaguerreCertificate_def, Rat.cast_natCast, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  exact mul_pos (by linarith [hx_ge]) (Real.exp_pos _)

/-- In every dimension $n \ge 2$, there exists a vector $x \in \mathbb{R}^n$ with $\|x\| > 1$ at
which `(linearLaguerreCertificate n).rescaledSchwartz` is strictly positive. -/
theorem exists_norm_gt_one_rescaledSchwartz_linearLaguerreCertificate_pos {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : EuclideanSpace ℝ (Fin n), 1 < ‖x‖ ∧
      0 < (linearLaguerreCertificate n).rescaledSchwartz
        (isValid_linearLaguerreCertificate hn).τ₀_pos x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hn)
  let r : ℝ := Real.sqrt (1 + 1 / (2 * (n : ℝ)))
  have hr_sq : r ^ 2 = 1 + 1 / (2 * (n : ℝ)) := Real.sq_sqrt (by positivity)
  have hr_gt_one : 1 < r := (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp
    (by rw [hr_sq]; linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity])
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hr_norm : ‖r • e₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), he₀_norm, mul_one]
  refine ⟨r • e₀, hr_norm.symm ▸ hr_gt_one,
    rescaledSchwartz_linearLaguerreCertificate_pos_on_shell hn (hr_norm.symm ▸ hr_gt_one.le) ?_⟩
  rw [hr_norm, hr_sq]
  linarith [div_lt_div_of_pos_left zero_lt_one hn_pos (show (n : ℝ) < 2 * (n : ℝ) by linarith)]

/-- For every dimension $n \ge 2$, `linearLaguerreCertificate n` has a strictly positive rational
class budget (`0 < (linearLaguerreCertificate n).ratBudget`). -/
theorem ratBudget_linearLaguerreCertificate_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < (linearLaguerreCertificate n).ratBudget := by
  let C := linearLaguerreCertificate n
  have hC : C.IsValid := isValid_linearLaguerreCertificate hn
  have hR0_pos : 0 < C.rawHeight ⟨0, zero_lt_two⟩ := by
    rw [C.rawHeight_def]
    have hΓ0 : C.Γ ⟨0, zero_lt_two⟩ = 1 := rfl
    rw [hΓ0, one_mul]
    exact inv_pos.mpr (ratExpTruncSum_pos (half_pos (hC.τ_pos _)).le)
  have hg0 : C.stepHeightExt 0 = C.rawHeight ⟨0, zero_lt_two⟩ := by
    rw [C.stepHeightExt_of_lt zero_lt_two, C.stepHeight_of_lt_J zero_lt_one]
  have hg1 : C.stepHeightExt 1 = 0 := by
    let b₁ : Fin C.M := ⟨1, one_lt_two⟩
    rw [C.stepHeightExt_of_lt one_lt_two]
    change C.stepHeight b₁ = 0
    refine le_antisymm ?_ (hC.stepHeight_nonneg b₁)
    rw [C.stepHeight_of_J_le (show C.J ≤ b₁.1 from le_rfl)]
    apply Finset.max'_le
    intro y hy
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hy
    have hℓ_ge : b₁ ≤ ℓ := (Finset.mem_filter.mp hℓ).2
    have hℓ_eq : ℓ = b₁ := by
      ext
      have hb₁_val : b₁.1 = 1 := rfl
      have hlt : ℓ.1 < 2 := ℓ.2
      have hge : 1 ≤ ℓ.1 := hℓ_ge
      omega
    rw [hℓ_eq, C.rawHeight_def]
    have hΓ1 : C.Γ b₁ = 0 := rfl
    rw [hΓ1, zero_mul]
  have hg2 : C.stepHeightExt 2 = 0 := C.stepHeightExt_of_ge le_rfl
  have hshort0 : C.ratShortBudget 0 = C.rawHeight ⟨0, zero_lt_two⟩ := by
    rw [C.ratShortBudget_def]
    have hIco : Finset.Ico C.J C.M = {1} := rfl
    rw [hIco, Finset.sum_singleton, hg0, hg1, hg2, sub_self, zero_mul, add_zero]
  exact (hshort0 ▸ hR0_pos).trans_le (C.le_ratBudget_ratShortBudget zero_lt_one)

end LinearCertificateFamily

end Papers.arxiv_2610_35830
