module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19427.VectorForms

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.Analysis.Complex.Sqrt

/-!
# Vanishing of Dual Weight-$7/2$ Cusp Forms and Negative-Weight Weil Forms

Section 4 vanishing theorems of Alex Shvets, *Integral magneticity of the level-two K3 packet:
CM theta lifts and a 2-isogeny trace contraction* (`arXiv:2607.19427v1`), proved under standard
Lean axioms:

1. Vanishing of the dual Weil cusp space $S_{7/2}(\rho_2^*) = 0$
   (`IsDualWeilCuspFormSevenHalves`, `eq_zero_of_isDualWeilCuspFormSevenHalves`).
2. Vanishing of bounded holomorphic vector-valued modular forms of negative weight $-3/2$ for
   $\rho_2$ (`eq_zero_of_negThreeHalves_weil_bounded`).

## Main declarations
- `IsDualWeilCuspFormSevenHalves`, `isDualWeilCuspFormSevenHalves_def`,
  `isDualWeilCuspFormSevenHalves_iff`: predicate characterizing $S_{7/2}(\rho_2^*)$.
- `eq_zero_of_isDualWeilCuspFormSevenHalves`: $S_{7/2}(\rho_2^*) = 0$.
- `eq_zero_of_negThreeHalves_weil_bounded`: every bounded holomorphic weight-$-3/2$ vector form
  for $\rho_2$ vanishes identically.

## Source correspondence
- `arXiv:2607.19427v1`: `\label{prop:Pexplicit}`, `\label{eq:P-identification}`,
  `\label{eq:shadow-zero}`.

## Formalization notes
None.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset Real Set Topology UpperHalfPlane
open ModularForm ModularGroup Matrix.SpecialLinearGroup
open scoped BigOperators Manifold Matrix MatrixGroups ModularForm

public noncomputable section

/-! ### 1. Vanishing of the Dual Weil Cusp Space $S_{7/2}(\rho_2^*) = 0$ -/

/-- Predicate characterizing elements $g \in S_{7/2}(\rho_2^*)$: holomorphic vector-valued
functions on $\mathbb{H}$ transforming with weight $7/2 = 3 + 1/2$ under the conjugate Weil
representation $\overline{\rho_2}$ and vanishing at $i\infty$. -/
@[expose] def IsDualWeilCuspFormSevenHalves (g : ZMod 4 → ℍ → ℂ) : Prop :=
  (∀ r, MDiff (g r)) ∧
  (∀ (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ),
    g r (γ • τ) = denom γ τ ^ (3 : ℤ) * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, starRingEnd ℂ (weilMatrix γ r s) * g s τ) ∧
  (∀ r, IsZeroAtImInfty (g r))

/-- Explicit unfolding of `IsDualWeilCuspFormSevenHalves`. -/
theorem isDualWeilCuspFormSevenHalves_def (g : ZMod 4 → ℍ → ℂ) :
    IsDualWeilCuspFormSevenHalves g =
      ((∀ r, MDiff (g r)) ∧
       (∀ (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ),
         g r (γ • τ) = denom γ τ ^ (3 : ℤ) * Complex.sqrt (denom γ τ) *
           ∑ s : ZMod 4, starRingEnd ℂ (weilMatrix γ r s) * g s τ) ∧
       (∀ r, IsZeroAtImInfty (g r))) := rfl

/-- Equivalence form of `IsDualWeilCuspFormSevenHalves`. -/
@[simp] theorem isDualWeilCuspFormSevenHalves_iff (g : ZMod 4 → ℍ → ℂ) :
    IsDualWeilCuspFormSevenHalves g ↔
      (∀ r, MDiff (g r)) ∧
      (∀ (γ : SL(2, ℤ)) (r : ZMod 4) (τ : ℍ),
        g r (γ • τ) = denom γ τ ^ (3 : ℤ) * Complex.sqrt (denom γ τ) *
          ∑ s : ZMod 4, starRingEnd ℂ (weilMatrix γ r s) * g s τ) ∧
      (∀ r, IsZeroAtImInfty (g r)) := Iff.rfl

private lemma sqrt_mul_self_complex (w : ℂ) : Complex.sqrt w * Complex.sqrt w = w := by
  simpa [sq] using Complex.sq_sqrt w

private lemma neg_one_smul_uhp (τ : ℍ) : (-1 : SL(2, ℤ)) • τ = τ := by
  ext; rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp

private lemma denom_neg_one_uhp (τ : ℍ) : denom (-1 : SL(2, ℤ)) τ = -1 := by
  rw [ModularGroup.denom_apply]; simp

private lemma isDualWeilCuspFormSevenHalves_neg {g : ZMod 4 → ℍ → ℂ}
    (hg : IsDualWeilCuspFormSevenHalves g) (r : ZMod 4) (τ : ℍ) :
    g (-r) τ = g r τ := by
  have h := hg.2.1 (-1) r τ
  rw [neg_one_smul_uhp, denom_neg_one_uhp, show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num,
    Complex.sqrt_neg_one, neg_one_mul] at h
  simp only [weilMatrix_neg_one, apply_ite (starRingEnd ℂ), map_neg, Complex.conj_I, map_zero,
    ite_mul, zero_mul] at h
  rw [Finset.sum_eq_single (-r) (fun s _ hs ↦ by
      have : r ≠ -s := fun h' ↦ hs (by rw [h', neg_neg]); simp [this]) (by simp)] at h
  simp only [neg_neg, ↓reduceIte] at h
  rw [h, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

private lemma isZeroAtImInfty_mul_isBoundedAtImInfty {f b : ℍ → ℂ}
    (hf : IsZeroAtImInfty f) (hb : IsBoundedAtImInfty b) :
    IsZeroAtImInfty (fun τ ↦ f τ * b τ) := by
  rw [UpperHalfPlane.isZeroAtImInfty_iff] at hf ⊢
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hb
  obtain ⟨M, A₁, hM⟩ := hb
  have hM' : 0 < max M 1 := lt_max_of_lt_right one_pos
  intro ε hε
  obtain ⟨A₂, hA₂⟩ := hf (ε / max M 1) (div_pos hε hM')
  refine ⟨max A₁ A₂, fun z hz ↦ ?_⟩
  rw [Complex.norm_mul]
  calc ‖f z‖ * ‖b z‖ ≤ (ε / max M 1) * max M 1 :=
        mul_le_mul (hA₂ z ((le_max_right _ _).trans hz))
          ((hM z ((le_max_left _ _).trans hz)).trans (le_max_left _ _))
          (norm_nonneg _) (div_pos hε hM').le
    _ = ε := div_mul_cancel₀ ε hM'.ne'

private lemma cuspForm_levelOne_eq_zero_of_lt_twelve {k : ℤ} (hk : k < 12)
    (F : CuspForm 𝒮ℒ k) (τ : ℍ) : F τ = 0 := by
  have hsub : k - 12 < 0 := by omega
  have h0 := ModularFormClass.levelOne_neg_weight_eq_zero hsub (CuspForm.discriminantEquiv F)
  have hm := ModularForm.discriminant_mul_discriminantEquiv_apply F τ
  rw [h0, Pi.zero_apply, mul_zero] at hm
  exact hm.symm

private lemma dual_pairing_eq_zero {g B : ZMod 4 → ℍ → ℂ} (hg : IsDualWeilCuspFormSevenHalves g)
    {m : ℤ} (hm : m < 8) (hB_hol : ∀ r, MDiff (B r))
    (hB_tr : ∀ (γ : SL(2, ℤ)) r τ, B r (γ • τ) = denom γ τ ^ m * Complex.sqrt (denom γ τ) *
      ∑ s : ZMod 4, weilMatrix γ r s * B s τ)
    (hB_bdd : ∀ r, IsBoundedAtImInfty (B r)) (τ : ℍ) :
    ∑ r : ZMod 4, g r τ * B r τ = 0 := by
  let Φ : ℍ → ℂ := ∑ r : ZMod 4, g r * B r
  have hΦ_apply (z : ℍ) : Φ z = ∑ r : ZMod 4, g r z * B r z := by simp [Φ]
  have hΦ_hol : MDiff Φ := MDifferentiable.sum fun r _ ↦ (hg.1 r).mul (hB_hol r)
  have hΦ_zero : IsZeroAtImInfty Φ := by
    rw [UpperHalfPlane.isZeroAtImInfty_iff]
    intro ε hε
    have hterm : ∀ r : ZMod 4, ∃ A : ℝ, ∀ z : ℍ, A ≤ z.im → ‖g r z * B r z‖ ≤ ε / 4 := fun r ↦
      UpperHalfPlane.isZeroAtImInfty_iff.mp
        (isZeroAtImInfty_mul_isBoundedAtImInfty (hg.2.2 r) (hB_bdd r)) (ε / 4) (by linarith)
    choose A hA using hterm
    refine ⟨Finset.univ.sup' Finset.univ_nonempty A, fun z hz ↦ ?_⟩
    rw [hΦ_apply]
    calc ‖∑ r : ZMod 4, g r z * B r z‖ ≤ ∑ r : ZMod 4, ‖g r z * B r z‖ := norm_sum_le _ _
      _ ≤ ∑ _r : ZMod 4, (ε / 4) := Finset.sum_le_sum fun r _ ↦
          hA r z ((Finset.le_sup' A (Finset.mem_univ r)).trans hz)
      _ = ε := by simp; ring
  have hΦ_slash : ∀ γ ∈ 𝒮ℒ, Φ ∣[4 + m] γ = Φ := by
    rintro _ ⟨γ, rfl⟩; ext z
    have hsmul : (mapGL ℝ γ) • z = γ • z := rfl
    have hden : denom (mapGL ℝ γ) z = denom γ z := rfl
    have hdet : |(mapGL ℝ γ).det.val| = 1 := by simp
    rw [ModularForm.slash_apply, hsmul, hden]
    have hσ : UpperHalfPlane.σ (mapGL ℝ γ) (Φ (γ • z)) = Φ (γ • z) := by
      simp [UpperHalfPlane.σ]
    rw [hσ, hdet, Complex.ofReal_one, one_zpow, mul_one]
    set w : ℂ := denom γ z
    have hw0 : w ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
    have hpair : Φ (γ • z) = w ^ (4 + m) * Φ z := by
      rw [hΦ_apply, hΦ_apply]
      simp_rw [hg.2.1 γ _ z, hB_tr γ _ z]
      have hfactor : ∀ r : ZMod 4,
          (w ^ (3 : ℤ) * Complex.sqrt w * ∑ s, starRingEnd ℂ (weilMatrix γ r s) * g s z) *
          (w ^ m * Complex.sqrt w * ∑ t, weilMatrix γ r t * B t z) =
          w ^ (4 + m) * ∑ s, ∑ t,
            (starRingEnd ℂ (weilMatrix γ r s) * weilMatrix γ r t) * (g s z * B t z) := by
        intro r
        have hw_pow : w ^ (3 : ℤ) * w ^ m * (Complex.sqrt w * Complex.sqrt w) = w ^ (4 + m) := by
          rw [sqrt_mul_self_complex, show (4 : ℤ) + m = (3 + m) + 1 by omega,
            zpow_add₀ hw0 (3 + m) 1, zpow_add₀ hw0 3 m, zpow_one]
        calc _ = (w ^ (3 : ℤ) * w ^ m * (Complex.sqrt w * Complex.sqrt w)) *
                ((∑ s, starRingEnd ℂ (weilMatrix γ r s) * g s z) *
                  ∑ t, weilMatrix γ r t * B t z) := by ring
          _ = w ^ (4 + m) * ∑ s, ∑ t,
                (starRingEnd ℂ (weilMatrix γ r s) * g s z) * (weilMatrix γ r t * B t z) := by
              rw [hw_pow, Finset.sum_mul]; simp_rw [Finset.mul_sum]
          _ = _ := by
              congr 1; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              ring
      rw [Finset.sum_congr rfl fun r _ ↦ hfactor r, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, weilMatrix_unitary_col, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq Finset.univ s, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ s) h]
    calc Φ (γ • z) * w ^ (-(4 + m))
        = Φ z * (w ^ (4 + m) * w ^ (-(4 + m))) := by rw [hpair]; ring
      _ = Φ z := by rw [← zpow_add₀ hw0, add_neg_cancel, zpow_zero, mul_one]
  let M : ModularForm 𝒮ℒ (4 + m) :=
    { toFun := Φ
      slash_action_eq' := hΦ_slash
      holo' := hΦ_hol
      bdd_at_cusps' := by
        intro c hc
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro δ _
        have hinv : Φ ∣[4 + m] δ = Φ := hΦ_slash (mapGL ℝ δ) ⟨δ, rfl⟩
        rw [hinv]
        exact hΦ_zero.isBoundedAtImInfty }
  have hc0 : (qExpansion 1 M).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero M one_pos one_mem_strictPeriods_SL)
      (SlashInvariantFormClass.periodic_comp_ofComplex M one_mem_strictPeriods_SL)]
    exact hΦ_zero.valueAtInfty_eq_zero
  have hzero := cuspForm_levelOne_eq_zero_of_lt_twelve (by omega)
    (ModularForm.toCuspForm M hc0) τ
  rwa [ModularForm.toCuspForm_apply, show M τ = Φ τ from rfl, hΦ_apply] at hzero

private def basisB : Fin 3 → ZMod 4 → ℍ → ℂ
  | 0 => thetaComp
  | 1 => serreHalf (1 / 2) thetaComp
  | 2 => serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp)
private def basisSeriesRat : Fin 3 → ZMod 4 → PowerSeries ℚ
  | 0, r => thetaSeriesRat r
  | 1, r => serreHalfSeriesRat (1 / 2) (thetaSeriesRat r)
  | 2, r => serreHalfSeriesRat (5 / 2) (serreHalfSeriesRat (1 / 2) (thetaSeriesRat r))

private lemma basisB_properties :
    (∀ j r, MDiff (basisB j r)) ∧ (∀ j r τ, basisB j (-r) τ = basisB j r τ) ∧
    (∀ j r, IsBoundedAtImInfty (basisB j r)) ∧
    (∀ (j : Fin 3) (γ : SL(2, ℤ)) r τ, basisB j r (γ • τ) =
      denom γ τ ^ (2 * (j.val : ℤ)) * Complex.sqrt (denom γ τ) *
        ∑ s : ZMod 4, weilMatrix γ r s * basisB j s τ) ∧
    (∀ j r τ, HasSum (fun m : ℕ ↦ ((basisSeriesRat j r).coeff m : ℂ) * q8 τ ^ m)
      (basisB j r τ)) := by
  have hhol1 := mdifferentiable_serreHalf (1 / 2) mdifferentiable_thetaComp
  have hhol2 := mdifferentiable_serreHalf (5 / 2) hhol1
  have hneg1 := serreHalf_neg (1 / 2) thetaComp_neg
  have hneg2 := serreHalf_neg (5 / 2) hneg1
  have htr0 : ∀ (γ : SL(2, ℤ)) r τ, thetaComp r (γ • τ) =
      denom γ τ ^ (0 : ℤ) * Complex.sqrt (denom γ τ) * ∑ s, weilMatrix γ r s * thetaComp s τ :=
    fun γ r τ ↦ by simpa using thetaComp_transform γ r τ
  have htr1 : ∀ (γ : SL(2, ℤ)) r τ, serreHalf (1 / 2) thetaComp r (γ • τ) =
      denom γ τ ^ (2 : ℤ) * Complex.sqrt (denom γ τ) *
        ∑ s, weilMatrix γ r s * serreHalf (1 / 2) thetaComp s τ :=
    fun γ r τ ↦ by simpa using serreHalf_transform mdifferentiable_thetaComp (htr0 γ) r τ
  have htr2 : ∀ (γ : SL(2, ℤ)) r τ, serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) r (γ • τ) =
      denom γ τ ^ (4 : ℤ) * Complex.sqrt (denom γ τ) *
        ∑ s, weilMatrix γ r s * serreHalf (5 / 2) (serreHalf (1 / 2) thetaComp) s τ :=
    fun γ r τ ↦ by
      have h := serreHalf_transform hhol1 (htr1 γ) r τ
      rwa [show ((2 : ℤ) : ℂ) + 1 / 2 = 5 / 2 by norm_num, show (2 : ℤ) + 2 = 4 from rfl] at h
  refine ⟨fun j r ↦ ?_, fun j r τ ↦ ?_, fun j r ↦ ?_, fun j γ r τ ↦ ?_, fun j r τ ↦ ?_⟩
  · fin_cases j <;> [exact mdifferentiable_thetaComp r; exact hhol1 r; exact hhol2 r]
  · fin_cases j <;> [exact thetaComp_neg r τ; exact hneg1 r τ; exact hneg2 r τ]
  · fin_cases j <;> [exact isBoundedAtImInfty_thetaComp r;
      exact (hasSum_q8_serreHalf_thetaComp r).1; exact (hasSum_q8_serreHalf_thetaComp r).2.1]
  · fin_cases j <;> [exact htr0 γ r τ; exact htr1 γ r τ; exact htr2 γ r τ]
  · fin_cases j
    · refine (hasSum_thetaComp_q8 r τ).congr_fun fun m ↦ ?_
      dsimp [basisSeriesRat]; congr 1
      rw [thetaSeriesRat_def, PowerSeries.coeff_mk, thetaCoeff_def]; split_ifs <;> norm_num
    · exact (hasSum_q8_serreHalf_thetaComp r).2.2.1 τ
    · exact (hasSum_q8_serreHalf_thetaComp r).2.2.2 τ

private def basisMat (τ : ℍ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j k : Fin 3 ↦ match k with
    | 0 => basisB j 0 τ | 1 => basisB j 1 τ | 2 => basisB j 2 τ
private def rescaledBasisMat (τ : ℍ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j k : Fin 3 ↦ match k with
    | 0 => basisB j 0 τ | 1 => (q8 τ)⁻¹ * basisB j 1 τ | 2 => (q8 τ ^ 4)⁻¹ * basisB j 2 τ
private def limitBasisMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 : ℂ), 1, 2; -1 / 24, 1 / 12, 11 / 12; 5 / 576, -1 / 144, 77 / 288]

private lemma det_limitBasisMat : limitBasisMat.det = (3 / 64 : ℂ) := by
  rw [Matrix.det_fin_three]
  simp only [limitBasisMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; norm_num

private lemma tendsto_shifted_q8_series {a : ℕ → ℂ} {f : ℍ → ℂ} (k : ℕ)
    (hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ a m * q8 τ ^ m) (f τ)) (hzero : ∀ m < k, a m = 0) :
    Tendsto (fun τ : ℍ ↦ (q8 τ ^ k)⁻¹ * f τ) atImInfty (𝓝 (a k)) := by
  have h := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion (by norm_num : (0 : ℝ) < 8)
    (c := fun m ↦ a (m + k)) (f := fun τ ↦ (q8 τ ^ k)⁻¹ * f τ) fun τ ↦ by
      have hs := (hasSum_nat_add_iff' k (f := fun m : ℕ ↦ a m * q8 τ ^ m)).mpr (hsum τ)
      rw [Finset.sum_eq_zero (fun m hm ↦ by rw [hzero m (Finset.mem_range.mp hm), zero_mul]),
        sub_zero] at hs
      have hq8 : q8 τ ≠ 0 := by rw [q8_def]; exact Function.Periodic.qParam_ne_zero _
      refine (hs.mul_left (q8 τ ^ k)⁻¹).congr_fun fun m ↦ ?_
      rw [smul_eq_mul, pow_add, ← q8_def]; field_simp [hq8]
  rwa [Nat.zero_add] at h

private lemma basisSeriesRat_leading (j : Fin 3) :
    ((basisSeriesRat j 0).coeff 0 : ℂ) = limitBasisMat j 0 ∧
    ((basisSeriesRat j 1).coeff 1 : ℂ) = limitBasisMat j 1 ∧
    (∀ m < 1, ((basisSeriesRat j 1).coeff m : ℂ) = 0) ∧
    ((basisSeriesRat j 2).coeff 4 : ℂ) = limitBasisMat j 2 ∧
    (∀ m < 4, ((basisSeriesRat j 2).coeff m : ℂ) = 0) := by
  have ht0 := thetaSeriesRat_coeff_leading 0; have ht1 := thetaSeriesRat_coeff_leading 1
  have ht2 := thetaSeriesRat_coeff_leading 2
  have hs0_0 := serreHalf_thetaSeriesRat_coeff_of_lt_eight 0 (m := 0) (by decide)
  have hs1_1 := serreHalf_thetaSeriesRat_coeff_of_lt_eight 1 (m := 1) (by decide)
  have hs2_4 := serreHalf_thetaSeriesRat_coeff_of_lt_eight 2 (m := 4) (by decide)
  have h1_zero : ∀ m < 1, (basisSeriesRat j 1).coeff m = 0 := by
    intro m hm; obtain rfl : m = 0 := by omega
    have hc0 : (thetaSeriesRat 1).coeff 0 = 0 := by
      rw [ht1.1]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have hs := serreHalf_thetaSeriesRat_coeff_of_lt_eight 1 (m := 0) (by decide)
    fin_cases j <;> [exact hc0; (dsimp [basisSeriesRat]; rw [hs.1, hc0, mul_zero]);
      (dsimp [basisSeriesRat]; rw [hs.2, hc0, mul_zero])]
  have h2_zero : ∀ m < 4, (basisSeriesRat j 2).coeff m = 0 := by
    intro m hm
    have hc : (thetaSeriesRat 2).coeff m = 0 := by
      interval_cases m
      · rw [ht2.1]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      · rw [ht2.2.1]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
      · exact ht2.2.2.2 2 (by decide) (by decide) (by decide) (by decide)
      · exact ht2.2.2.2 3 (by decide) (by decide) (by decide) (by decide)
    have hs := serreHalf_thetaSeriesRat_coeff_of_lt_eight 2 (m := m) (by omega)
    fin_cases j <;> [exact hc; (dsimp [basisSeriesRat]; rw [hs.1, hc, mul_zero]);
      (dsimp [basisSeriesRat]; rw [hs.2, hc, mul_zero])]
  refine ⟨?_, ?_, fun m hm ↦ by exact_mod_cast h1_zero m hm, ?_,
    fun m hm ↦ by exact_mod_cast h2_zero m hm⟩
  · fin_cases j <;> dsimp [basisSeriesRat, limitBasisMat]
    · rw [ht0.1]; norm_num
    · rw [hs0_0.1, ht0.1]; norm_num
    · rw [hs0_0.2, ht0.1]; norm_num
  · have hc1 : (thetaSeriesRat 1).coeff 1 = 1 := by rw [ht1.2.1]; simp
    fin_cases j <;> dsimp [basisSeriesRat, limitBasisMat]
    · rw [hc1]; norm_num
    · rw [hs1_1.1, hc1]; norm_num
    · rw [hs1_1.2, hc1]; norm_num
  · have hc4 : (thetaSeriesRat 2).coeff 4 = 2 := by rw [ht2.2.2.1]; simp
    fin_cases j <;> dsimp [basisSeriesRat, limitBasisMat]
    · rw [hc4]; norm_num
    · rw [hs2_4.1, hc4]; norm_num
    · rw [hs2_4.2, hc4]; norm_num

private lemma exists_im_det_basisMat_ne_zero :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ τ : ℍ, Y₀ ≤ τ.im → (basisMat τ).det ≠ 0 := by
  obtain ⟨_, _, _, _, hsum⟩ := basisB_properties
  have hentry : ∀ j k : Fin 3, Tendsto (fun τ : ℍ ↦ rescaledBasisMat τ j k)
      atImInfty (𝓝 (limitBasisMat j k)) := fun j k ↦ by
    fin_cases k
    · have h := tendsto_shifted_q8_series 0 (hsum j 0) (fun _ hm ↦ by omega)
      rw [(basisSeriesRat_leading j).1] at h; exact h.congr fun τ ↦ by simp [rescaledBasisMat]
    · have h := tendsto_shifted_q8_series 1 (hsum j 1) (basisSeriesRat_leading j).2.2.1
      rw [(basisSeriesRat_leading j).2.1] at h; exact h.congr fun τ ↦ by simp [rescaledBasisMat]
    · have h := tendsto_shifted_q8_series 4 (hsum j 2) (basisSeriesRat_leading j).2.2.2.2
      rw [(basisSeriesRat_leading j).2.2.2.1] at h; exact h.congr fun τ ↦ by simp [rescaledBasisMat]
  have hdet_tendsto : Tendsto (fun τ : ℍ ↦ (rescaledBasisMat τ).det)
      atImInfty (𝓝 limitBasisMat.det) := by
    simp_rw [Matrix.det_fin_three]
    exact (((((hentry 0 0).mul (hentry 1 1)).mul (hentry 2 2)).sub
      (((hentry 0 0).mul (hentry 1 2)).mul (hentry 2 1))).sub
      (((hentry 0 1).mul (hentry 1 0)).mul (hentry 2 2))).add
      (((hentry 0 1).mul (hentry 1 2)).mul (hentry 2 0)) |>.add
      (((hentry 0 2).mul (hentry 1 0)).mul (hentry 2 1)) |>.sub
      (((hentry 0 2).mul (hentry 1 1)).mul (hentry 2 0))
  have hev : ∀ᶠ τ : ℍ in atImInfty, (rescaledBasisMat τ).det ≠ 0 :=
    hdet_tendsto.eventually_ne (by rw [det_limitBasisMat]; norm_num)
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hev
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max Y₁ 1, lt_max_of_lt_right one_pos, fun τ hτ h0 ↦ ?_⟩
  have hq8 : q8 τ ≠ 0 := by rw [q8_def]; exact Function.Periodic.qParam_ne_zero _
  have hrel : (rescaledBasisMat τ).det = (q8 τ ^ 5)⁻¹ * (basisMat τ).det := by
    simp only [Matrix.det_fin_three, rescaledBasisMat, basisMat, Matrix.of_apply]; field_simp [hq8]
  exact hY₁ τ.im ((le_max_left Y₁ 1).trans hτ) τ rfl (by rw [hrel, h0, mul_zero])

private lemma isPreconnected_upperHalf : IsPreconnected {w : ℂ | 0 < w.im} := by
  refine Convex.isPreconnected fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hz₁ hz₂ ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp [hz₂]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hz₁) (mul_nonneg hb hz₂.le)

private lemma eq_zero_of_mdiff_of_im_ge {f : ℍ → ℂ} (hf : MDiff f) {Y₀ : ℝ} (hY₀ : 0 < Y₀)
    (hvan : ∀ τ : ℍ, Y₀ ≤ τ.im → f τ = 0) : f = 0 := by
  set U : Set ℂ := {w : ℂ | 0 < w.im}
  have hdiff : DifferentiableOn ℂ (f ∘ ofComplex) U :=
    fun w hw ↦ (UpperHalfPlane.mdifferentiableAt_iff.mp (hf ⟨w, hw⟩)).differentiableWithinAt
  have han : AnalyticOnNhd ℂ (f ∘ ofComplex) U :=
    hdiff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  set z₀ : ℂ := ((Y₀ + 1 : ℝ) : ℂ) * Complex.I
  have hev0 : (f ∘ ofComplex) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
      (by simp [z₀] : Y₀ < z₀.im)] with w hw
    simp only [Function.comp_apply, Pi.zero_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans hw)]
    exact hvan ⟨w, hY₀.trans hw⟩ hw.le
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_upperHalf (by simp [U, z₀]; linarith) hev0
  ext τ; simpa [UpperHalfPlane.ofComplex_apply] using hzero τ.im_pos

/-- The dual Weil cusp space $S_{7/2}(\rho_2^*)$ vanishes identically (`eq:shadow-zero`). -/
theorem eq_zero_of_isDualWeilCuspFormSevenHalves {g : ZMod 4 → ℍ → ℂ}
    (hg : IsDualWeilCuspFormSevenHalves g) : g = 0 := by
  obtain ⟨hB_hol, hB_neg, hB_bdd, hB_tr, _⟩ := basisB_properties
  obtain ⟨Y₀, hY₀, hdet⟩ := exists_im_det_basisMat_ne_zero
  have hg3 : ∀ τ, g 3 τ = g 1 τ := fun τ ↦ by
    simpa [show -(1 : ZMod 4) = 3 by decide] using isDualWeilCuspFormSevenHalves_neg hg 1 τ
  have hB3 : ∀ j τ, basisB j 3 τ = basisB j 1 τ := fun j τ ↦ by
    simpa [show -(1 : ZMod 4) = 3 by decide] using hB_neg j 1 τ
  have hvec0 : ∀ τ : ℍ, Y₀ ≤ τ.im → ∀ r : ZMod 4, g r τ = 0 := fun τ hτ ↦ by
    let v : Fin 3 → ℂ := ![g 0 τ, 2 * g 1 τ, g 2 τ]
    have hmul : basisMat τ *ᵥ v = 0 := by
      ext j
      have hp := dual_pairing_eq_zero hg (by have := j.isLt; omega : 2 * (j.val : ℤ) < 8)
        (hB_hol j) (hB_tr j) (hB_bdd j) τ
      have hsum4 : ∑ r : ZMod 4, g r τ * basisB j r τ =
          g 0 τ * basisB j 0 τ + g 1 τ * basisB j 1 τ +
          g 2 τ * basisB j 2 τ + g 3 τ * basisB j 3 τ := by
        change ∑ r : Fin 4, g r τ * basisB j r τ = _
        rw [Fin.sum_univ_four]; rfl
      rw [hsum4, hg3 τ, hB3 j τ] at hp
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, basisMat, Matrix.of_apply, v,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
      linear_combination hp
    have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero (hdet τ hτ) hmul
    have hg1 : g 1 τ = 0 := (mul_eq_zero.mp (congrFun hv0 1)).resolve_left two_ne_zero
    intro r
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by revert r; decide) with rfl | rfl | rfl | rfl
    · exact congrFun hv0 0
    · exact hg1
    · exact congrFun hv0 2
    · rw [hg3 τ]; exact hg1
  ext r τ; exact congrFun (eq_zero_of_mdiff_of_im_ge (hg.1 r) hY₀ fun z hz ↦ hvec0 z hz r) τ

/-! ### 2. Vanishing of Bounded Holomorphic Weight-$-3/2$ Vector Forms for $\rho_2$ -/

private lemma norm_sqrt_complex (w : ℂ) : ‖Complex.sqrt w‖ = Real.sqrt ‖w‖ := by
  have hsq : ‖Complex.sqrt w‖ ^ 2 = ‖w‖ := by
    rw [← Complex.norm_pow, Complex.sq_sqrt]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma weil_periodic_eight {h : ZMod 4 → ℍ → ℂ}
    (htr : ∀ (γ : SL(2, ℤ)) r τ, h r (γ • τ) =
      denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) * ∑ s : ZMod 4, weilMatrix γ r s * h s τ)
    (r : ZMod 4) : Function.Periodic (h r ∘ ofComplex) 8 := by
  set ζ : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 / 4)
  have hT : ∀ z : ℍ, h r (ModularGroup.T • z) = ζ * h r z := fun z ↦ by
    rw [htr ModularGroup.T r z, show denom ModularGroup.T z = 1 by
        rw [ModularGroup.denom_apply]; simp [ModularGroup.T],
      one_zpow, Complex.sqrt_one, mul_one, one_mul]
    simp only [weilMatrix_T, ite_mul, zero_mul]
    rw [Finset.sum_eq_single r (fun s _ hs ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm hs)
      (by simp), ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
  have hT_iter : ∀ (n : ℕ) (z : ℍ), h r ((ModularGroup.T ^ n) • z) = ζ ^ n * h r z := by
    intro n; induction n with
    | zero => intro z; simp
    | succ k ih => intro z; rw [pow_succ', mul_smul, hT, ih, pow_succ', mul_assoc]
  exact UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    change h r (((8 : ℕ) : ℝ) +ᵥ τ) = h r τ
    rw [show (((8 : ℕ) : ℝ) +ᵥ τ : ℍ) = (ModularGroup.T ^ (8 : ℕ)) • τ by
      simpa using (UpperHalfPlane.modular_T_zpow_smul τ 8).symm, hT_iter 8 τ]
    have hζ8 : ζ ^ 8 = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul,
        show (8 : ℕ) * ((Real.pi : ℂ) * Complex.I * (r.val : ℂ) ^ 2 / 4) =
          (((r.val ^ 2 : ℕ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hζ8, one_mul]

private lemma exists_bound_im_ge_half {f : ℍ → ℂ} (hhol : MDiff f)
    (hper : Function.Periodic (f ∘ ofComplex) 8) (hbdd : IsBoundedAtImInfty f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℍ, 1 / 2 ≤ w.im → ‖f w‖ ≤ M := by
  obtain ⟨M₁, A₁, hM₁⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hbdd
  set Y₁ : ℝ := max A₁ 1
  let K : Set ℂ := Metric.closedBall 0 (8 + Y₁) ∩ {z : ℂ | 1 / 2 ≤ z.im}
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) (8 + Y₁)).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖(f ∘ ofComplex) z‖) K :=
    continuous_norm.comp_continuousOn fun z hz ↦ (UpperHalfPlane.mdifferentiableAt_iff.mp
      (hhol ⟨z, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz.2⟩)
      ).continuousAt.continuousWithinAt
  have hK_ne : K.Nonempty := ⟨Complex.I, Metric.mem_closedBall.mpr <| by
    rw [dist_zero_right, Complex.norm_I]; linarith [le_max_right A₁ 1], by norm_num⟩
  obtain ⟨z₀, _, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  set M : ℝ := max (max M₁ 0) ‖(f ∘ ofComplex) z₀‖
  refine ⟨M, le_trans (le_max_right M₁ 0) (le_max_left _ _), fun w hw ↦ ?_⟩
  by_cases hwY : Y₁ ≤ w.im
  · exact (hM₁ w ((le_max_left A₁ 1).trans hwY)).trans
      ((le_max_left M₁ 0).trans (le_max_left _ _))
  · push Not at hwY
    set k : ℤ := ⌊w.re / 8⌋
    have hk1 := Int.floor_le (w.re / 8); have hk2 := Int.lt_floor_add_one (w.re / 8)
    set z : ℂ := (w : ℂ) - (k : ℂ) * 8
    have hz_im : z.im = w.im := by simp [z]
    have hz_re_lo : 0 ≤ z.re := by simp [z]; linarith
    have hz_re_hi : z.re ≤ 8 := by simp [z]; linarith
    have hzK : z ∈ K := ⟨Metric.mem_closedBall.mpr <| by
      rw [dist_zero_right]
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ = z.re + w.im := by rw [abs_of_nonneg hz_re_lo, hz_im, abs_of_pos w.im_pos]
        _ ≤ 8 + Y₁ := by linarith, show 1 / 2 ≤ z.im from hz_im ▸ hw⟩
    have hper_eq : (f ∘ ofComplex) z = f w := by
      have hp : (f ∘ ofComplex) (z + (k : ℂ) * 8) = (f ∘ ofComplex) z := by
        simpa using hper.int_mul k z
      rw [← show (f ∘ ofComplex) (w : ℂ) = f w by simp [UpperHalfPlane.ofComplex_apply],
        show (w : ℂ) = z + (k : ℂ) * 8 by simp [z], hp]
    exact (by rw [hper_eq] : ‖f w‖ = ‖(f ∘ ofComplex) z‖).trans_le
      ((hmax hzK).trans (le_max_right _ _))

/-- Every bounded holomorphic vector-valued modular form of negative weight $-3/2$ for $\rho_2$
vanishes identically. -/
theorem eq_zero_of_negThreeHalves_weil_bounded {h : ZMod 4 → ℍ → ℂ} (hhol : ∀ r, MDiff (h r))
    (htr : ∀ (γ : SL(2, ℤ)) r τ, h r (γ • τ) =
      denom γ τ ^ (-2 : ℤ) * Complex.sqrt (denom γ τ) * ∑ s : ZMod 4, weilMatrix γ r s * h s τ)
    (hbdd : ∀ r, IsBoundedAtImInfty (h r)) : h = 0 := by
  have hper : ∀ r, Function.Periodic (h r ∘ ofComplex) 8 := weil_periodic_eight htr
  choose M _ hM using fun r ↦ exists_bound_im_ge_half (hhol r) (hper r) (hbdd r)
  set S : ℝ := ∑ r : ZMod 4, M r ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ sq_nonneg (M r)
  have hsum_fd : ∀ w : ℍ, 1 / 2 ≤ w.im → ∑ r : ZMod 4, ‖h r w‖ ^ 2 ≤ S := fun w hw ↦
    Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hM r w hw) 2
  have hdecay : ∀ z : ℍ, ∀ r : ZMod 4, ‖h r z‖ ≤ Real.sqrt (8 * S) * z.im ^ (3 / 4 : ℝ) := by
    intro z r
    obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z
    set w : ℍ := γ • z; set γ' : SL(2, ℤ) := γ⁻¹
    have hw_im : 1 / 2 ≤ w.im := by
      nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hγ, w.im_pos]
    have hz_eq : z = γ' • w := by dsimp only [γ', w]; rw [← mul_smul, inv_mul_cancel, one_smul]
    set d : ℝ := ‖denom γ' w‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ' w)
    have him_eq : z.im = w.im / d ^ 2 := by
      have him := ModularGroup.im_smul_eq_div_normSq (g := γ') (z := w)
      rwa [← hz_eq, Complex.normSq_eq_norm_sq] at him
    have hfactor : ∀ s : ZMod 4,
        ‖h s z‖ ^ 2 = (d ^ 3)⁻¹ * ‖∑ t : ZMod 4, weilMatrix γ' s t * h t w‖ ^ 2 := fun s ↦ by
      conv_lhs => rw [hz_eq, htr γ' s w]
      rw [Complex.norm_mul, Complex.norm_mul, norm_zpow, norm_sqrt_complex, mul_pow, mul_pow]
      congr 1; change (d ^ (-2 : ℤ)) ^ 2 * Real.sqrt d ^ 2 = (d ^ 3)⁻¹
      rw [Real.sq_sqrt hd_pos.le, zpow_neg, zpow_two]; field_simp [hd_pos.ne']
    have hd_inv_le : (d ^ 2)⁻¹ ≤ 2 * z.im := by
      have h1 : d ^ 2 * z.im = w.im := by rw [him_eq]; field_simp [hd_pos.ne']
      exact (inv_le_iff_one_le_mul₀' (pow_pos hd_pos 2)).mpr (by linarith)
    have hd3_le : (d ^ 3)⁻¹ ≤ 8 * z.im ^ (3 / 2 : ℝ) := by
      rw [show (d ^ 3)⁻¹ = ((d ^ 2)⁻¹) ^ (3 / 2 : ℝ) by
        rw [inv_rpow (pow_nonneg hd_pos.le 2), ← Real.rpow_natCast d 2, ← Real.rpow_mul hd_pos.le,
          show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]]
      calc ((d ^ 2)⁻¹) ^ (3 / 2 : ℝ) ≤ (2 * z.im) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (inv_nonneg.mpr (pow_nonneg hd_pos.le 2)) hd_inv_le (by norm_num)
        _ = 2 ^ (3 / 2 : ℝ) * z.im ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) z.im_pos.le
        _ ≤ 8 * z.im ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 3)).trans
              (by norm_num)) (Real.rpow_nonneg z.im_pos.le _)
    have hnorm_sq : ‖h r z‖ ^ 2 ≤ 8 * S * z.im ^ (3 / 2 : ℝ) := by
      calc ‖h r z‖ ^ 2 ≤ ∑ s : ZMod 4, ‖h s z‖ ^ 2 :=
            Finset.single_le_sum (f := fun s ↦ ‖h s z‖ ^ 2)
              (fun s _ ↦ sq_nonneg _) (Finset.mem_univ r)
        _ = (d ^ 3)⁻¹ * ∑ s : ZMod 4, ‖h s w‖ ^ 2 := by
            simp_rw [hfactor, ← Finset.mul_sum, sum_norm_sq_weilMatrix_mul]
        _ ≤ (8 * z.im ^ (3 / 2 : ℝ)) * S := mul_le_mul hd3_le (hsum_fd w hw_im)
            (Finset.sum_nonneg fun s _ ↦ sq_nonneg _) (by positivity)
        _ = 8 * S * z.im ^ (3 / 2 : ℝ) := by ring
    calc ‖h r z‖ = Real.sqrt (‖h r z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (8 * S * z.im ^ (3 / 2 : ℝ)) := Real.sqrt_le_sqrt hnorm_sq
      _ = Real.sqrt (8 * S) * Real.sqrt (z.im ^ (3 / 2 : ℝ)) := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (8 * S) * z.im ^ (3 / 4 : ℝ) := by
          congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul z.im_pos.le]; norm_num
  ext r τ
  let F : ℂ → ℂ := UpperHalfPlane.cuspFunction 8 (h r)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    UpperHalfPlane.differentiableOn_cuspFunction_ball (by norm_num : (0 : ℝ) < 8)
      (hper r) (hhol r) (hbdd r)
  have hF_sphere : ∀ {t : ℝ} (ht : 0 < t) {q : ℂ},
      ‖q‖ = Real.exp (-2 * Real.pi * t / 8) → ‖F q‖ ≤ Real.sqrt (8 * S) * t ^ (3 / 4 : ℝ) := by
    intro t ht q hq
    have hq_ne : q ≠ 0 := fun h0 ↦ (Real.exp_pos _).ne' (by rw [h0, norm_zero] at hq; exact hq.symm)
    set zc : ℂ := Function.Periodic.invQParam 8 q
    have hzc_im : zc.im = t := by
      rw [Function.Periodic.im_invQParam, hq, Real.log_exp]; field_simp [Real.pi_ne_zero]
    let z : ℍ := ⟨zc, hzc_im ▸ ht⟩
    have hFz : F q = h r z := by
      have heq := UpperHalfPlane.eq_cuspFunction z (by norm_num : (8 : ℝ) ≠ 0) (hper r)
      rwa [show (z : ℂ) = Function.Periodic.invQParam 8 q from rfl,
        Function.Periodic.qParam_right_inv (by norm_num) hq_ne] at heq
    rw [hFz]; simpa [z, hzc_im] using hdecay z r
  have hF_le : ∀ {t : ℝ} (ht : 0 < t),
      ‖F (Function.Periodic.qParam 8 τ)‖ ≤ Real.sqrt (8 * S) * t ^ (3 / 4 : ℝ) := by
    intro t ht
    set t' : ℝ := min t (τ.im / 2)
    have ht'_pos : 0 < t' := lt_min ht (half_pos τ.im_pos)
    set ρ : ℝ := Real.exp (-2 * Real.pi * t' / 8)
    have hρ_pos : 0 < ρ := Real.exp_pos _
    have hρ_lt1 : ρ < 1 := by rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]
    have hdcc : DiffContOnCl ℂ F (Metric.ball 0 ρ) :=
      hF_diff.diffContOnCl_ball (Metric.closedBall_subset_ball hρ_lt1)
    have hq_mem : Function.Periodic.qParam 8 (τ : ℂ) ∈ closure (Metric.ball (0 : ℂ) ρ) :=
      subset_closure <| Metric.mem_ball.mpr <| by
        rw [dist_zero_right, Function.Periodic.norm_qParam_lt_iff (by norm_num)]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self τ.im_pos)
    exact (Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdcc
      (fun q hq ↦ by
        rw [frontier_ball (0 : ℂ) hρ_pos.ne', Metric.mem_sphere, dist_zero_right] at hq
        exact hF_sphere ht'_pos hq) hq_mem).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht'_pos.le (min_le_left _ _) (by norm_num))
        (Real.sqrt_nonneg _))
  have hFq_zero : F (Function.Periodic.qParam 8 τ) = 0 := by
    by_contra hne
    have hpos : 0 < ‖F (Function.Periodic.qParam 8 τ)‖ := norm_pos_iff.mpr hne
    set B : ℝ := ‖F (Function.Periodic.qParam 8 τ)‖ / (Real.sqrt (8 * S) + 1)
    have hB_pos : 0 < B := div_pos hpos (by positivity)
    have hle := hF_le (Real.rpow_pos_of_pos (half_pos hB_pos) (4 / 3 : ℝ))
    rw [← Real.rpow_mul (half_pos hB_pos).le, show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num,
      Real.rpow_one] at hle
    have h1 : (Real.sqrt (8 * S) + 1) * B = ‖F (Function.Periodic.qParam 8 τ)‖ :=
      mul_div_cancel₀ _ (by positivity)
    nlinarith [Real.sqrt_nonneg (8 * S)]
  rw [← UpperHalfPlane.eq_cuspFunction τ (by norm_num : (8 : ℝ) ≠ 0) (hper r)]
  exact hFq_zero

end

end Papers.arxiv_2607_19427
