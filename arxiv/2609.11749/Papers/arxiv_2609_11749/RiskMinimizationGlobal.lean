module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Akkaya, Emre Can Yayla, Buse Şen,
   Mustafa Ç. Pınar, "Sparsity Regularized and Robust Mean Variance Portfolio Selection Under
   Ellipsoidal Uncertainty", arXiv:2609.11749, https://arxiv.org/abs/2609.11749. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2609_11749.RiskMinimizationSubproblem
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Global Minimizers of `(𝒫¹)`: Bounds, Existence, and Penalty Thresholds

This module formalizes Section 3.3 (`\label{theory1}`, lines 382–550) of *Sparsity Regularized
and Robust Mean Variance Portfolio Selection Under Ellipsoidal Uncertainty* (`arXiv:2609.11749`).

## Main declarations

* `Papers.arxiv_2609_11749.IsGlobalMinP1`: global minimizer predicate for `(𝒫¹)` over `𝒳`.
* `Papers.arxiv_2609_11749.etaP1`, `Papers.arxiv_2609_11749.globalMin_matNormSq_le_etaP1`,
  `Papers.arxiv_2609_11749.globalMin_linfty_bound_P1`: Proposition 5,
  establishing the variance upper bound `‖x̂‖_D² ≤ η` and box bound `‖x̂‖_∞ ≤ √(η / s_N(D))`.
* `Papers.arxiv_2609_11749.rhoEntryP1`,
  `globalMin_component_lower_bound_P1`: Theorem 1, proving the strict positive lower bound on
  nonzero coordinates of
  any global minimizer `x̂`.
* `Papers.arxiv_2609_11749.isClosed_feasibleSetP1`,
  `Papers.arxiv_2609_11749.nonempty_feasibleSetP1`,
  `Papers.arxiv_2609_11749.objP1_coercive`,
  `Papers.arxiv_2609_11749.l0Norm_lowerSemicontinuous`,
  `Papers.arxiv_2609_11749.exists_globalMin_P1`: Lemma 4 and Theorem 2
  (lines 502–515), establishing coercivity, lower semicontinuity, and existence of global
  minimizers.
* `Papers.arxiv_2609_11749.exists_penalty_threshold_P1`: Proposition 6,
  showing that sufficiently large `β > β_k` forces every global minimizer to satisfy `‖x̂‖₀ ≤ k`.
* `Papers.arxiv_2609_11749.card_localMins_le_P1`: Remark 7, bounding the
  number of distinct local minimizers of `(𝒫¹)` by `2^N - 1`.

## Source correspondence

* Section 3.3 (lines 382–550) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11749

open Matrix Finset Filter
open scoped Topology

section GlobalBounds

variable {N : ℕ}

private lemma objP1_eq (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (x : Fin N → ℝ) :
    objP1 D β x = dotProduct x (D *ᵥ x) + β * l0Norm x := rfl

private lemma real_sign_mul_self_eq_abs (t : ℝ) : Real.sign t * t = |t| := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]
    ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]

private lemma real_sign_mul_abs_eq_self (t : ℝ) : Real.sign t * |t| = t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]
    ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]

private lemma abs_real_sign_of_ne_zero {t : ℝ} (ht : t ≠ 0) : |Real.sign t| = 1 := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_neg, abs_one]
  · exact absurd rfl ht
  · rw [Real.sign_of_pos hgt, abs_one]

private lemma real_sign_sq_of_ne_zero {t : ℝ} (ht : t ≠ 0) : Real.sign t ^ 2 = 1 := by
  rw [← sq_abs, abs_real_sign_of_ne_zero ht, one_pow]

private lemma real_sign_mem_pair {t : ℝ} (ht : t ≠ 0) :
    Real.sign t ∈ ({-1, 1} : Finset ℝ) := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · simp [Real.sign_of_neg hlt]
  · exact absurd rfl ht
  · simp [Real.sign_of_pos hgt]

/-- Predicate asserting that `xHat` is a global minimizer of `(𝒫¹)` over `𝒳`. -/
def IsGlobalMinP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (xHat : Fin N → ℝ) : Prop :=
  xHat ∈ feasibleSetP1 D rBar rC rHat γ ∧
    ∀ x ∈ feasibleSetP1 D rBar rC rHat γ, objP1 D β xHat ≤ objP1 D β x

@[simp]
lemma isGlobalMinP1_iff {D : Matrix (Fin N) (Fin N) ℝ} {rBar rC : ℝ} {rHat : Fin N → ℝ}
    {γ β : ℝ} {xHat : Fin N → ℝ} :
    IsGlobalMinP1 D rBar rC rHat γ β xHat ↔
      xHat ∈ feasibleSetP1 D rBar rC rHat γ ∧
        ∀ x ∈ feasibleSetP1 D rBar rC rHat γ, objP1 D β xHat ≤ objP1 D β x :=
  Iff.rfl

/-- Variance upper bound `η := min_{i ∈ 𝕀_N} (𝔯̄² D[i,i]) / (|𝔯[i]| - γ √(D[i,i]))²` attained
over singleton portfolios in dimension `N ≥ 1`. -/
noncomputable def etaP1 [NeZero N] (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin N ↦
    (excessTarget rBar rC ^ 2 * D i i) /
      (|excessReturn rHat rC i| - γ * Real.sqrt (D i i)) ^ 2

lemma etaP1_def [NeZero N] (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) :
    etaP1 D rBar rC rHat γ =
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin N ↦
        (excessTarget rBar rC ^ 2 * D i i) /
          (|excessReturn rHat rC i| - γ * Real.sqrt (D i i)) ^ 2 := by
  simp [etaP1]

lemma etaP1_pos [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) :
    0 < etaP1 D rBar rC rHat γ := by
  rw [etaP1_def, Finset.lt_inf'_iff]
  intro i _
  have hnum : 0 < excessTarget rBar rC ^ 2 * D i i :=
    mul_pos (sq_pos_of_pos htw.excessTarget_pos) hD.diag_pos
  have hden : 0 < (|excessReturn rHat rC i| - γ * Real.sqrt (D i i)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (hfeas.gamma_mul_sqrt_lt hD i))
  exact div_pos hnum hden

/-- Closed-form singleton padded minimizer `Ξ({i}) = (𝔯̄ sign(𝔯[i]) / (|𝔯[i]| - γ √(D[i,i]))) e_i`
under positive-definite `D` and `FeasibilityAssumption`. -/
theorem xiPadded_singleton_eq {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rBar rC : ℝ) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (i : Fin N) :
    xiPadded D rBar rC rHat γ {i} =
      Pi.single i ((excessTarget rBar rC * Real.sign (excessReturn rHat rC i)) /
        (|excessReturn rHat rC i| - γ * Real.sqrt (D i i))) := by
  classical
  have hD1 : (submat ({i} : Finset (Fin N)) D).PosDef := posDef_submat hD {i}
  have : Invertible (submat ({i} : Finset (Fin N)) D) := hD1.isUnit.invertible
  let k0 : Fin ({i} : Finset (Fin N)).card := ⟨0, by simp⟩
  have hk0_eq : ∀ k : Fin ({i} : Finset (Fin N)).card, k = k0 := by
    intro k
    ext
    have hlt : (k : ℕ) < 1 := by simpa using k.isLt
    change (k : ℕ) = 0
    omega
  have hemb0 : supportEmb ({i} : Finset (Fin N)) k0 = i := by
    have hmem : supportEmb ({i} : Finset (Fin N)) k0 ∈ ({i} : Finset (Fin N)) :=
      mem_range_supportEmb.mp ⟨k0, rfl⟩
    exact Finset.mem_singleton.mp hmem
  let u0 := (submat ({i} : Finset (Fin N)) D)⁻¹ *ᵥ
    subvec ({i} : Finset (Fin N)) (excessReturn rHat rC)
  have hmul0 : (submat ({i} : Finset (Fin N)) D *ᵥ u0) k0 =
      subvec ({i} : Finset (Fin N)) (excessReturn rHat rC) k0 := by
    dsimp only [u0]
    rw [Matrix.mulVec_mulVec, mul_inv_of_invertible, one_mulVec]
  have hlhs0 : (submat ({i} : Finset (Fin N)) D *ᵥ u0) k0 = D i i * u0 k0 := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single k0]
    · simp only [submat_apply, hemb0]
    · intro k _ hk
      exact absurd (hk0_eq k) hk
    · intro hk
      exact absurd (Finset.mem_univ k0) hk
  have hrhs0 :
      subvec ({i} : Finset (Fin N)) (excessReturn rHat rC) k0 = excessReturn rHat rC i := by
    simp [subvec_apply, hemb0]
  have hdiag : 0 < D i i := hD.diag_pos
  have hu0_val : u0 k0 = excessReturn rHat rC i / D i i := by
    have heq : D i i * u0 k0 = excessReturn rHat rC i := by linarith
    exact (eq_div_iff hdiag.ne').mpr (mul_comm (u0 k0) (D i i) ▸ heq)
  have hri_ne : excessReturn rHat rC i ≠ 0 := hfeas.excessReturn_ne_zero hD i
  have habs_pos : 0 < |excessReturn rHat rC i| := abs_pos.mpr hri_ne
  have hsqrt_pos : 0 < Real.sqrt (D i i) := Real.sqrt_pos.mpr hdiag
  have hden_pos : 0 < |excessReturn rHat rC i| - γ * Real.sqrt (D i i) :=
    sub_pos.mpr (hfeas.gamma_mul_sqrt_lt hD i)
  have hxi0 : xiSubproblem D rBar rC rHat γ {i} k0 =
      (excessTarget rBar rC * Real.sign (excessReturn rHat rC i)) /
        (|excessReturn rHat rC i| - γ * Real.sqrt (D i i)) := by
    rw [xiSubproblem_apply, subproblemSharpeRatio_singleton hD rC rHat i]
    change (excessTarget rBar rC /
      ((|excessReturn rHat rC i| / Real.sqrt (D i i)) *
        (|excessReturn rHat rC i| / Real.sqrt (D i i) - γ))) * u0 k0 = _
    rw [hu0_val]
    have hsq : Real.sqrt (D i i) ^ 2 = D i i := Real.sq_sqrt hdiag.le
    have hsign : excessReturn rHat rC i =
        Real.sign (excessReturn rHat rC i) * |excessReturn rHat rC i| :=
      (real_sign_mul_abs_eq_self _).symm
    field_simp [hsqrt_pos.ne', hdiag.ne', habs_pos.ne', hden_pos.ne']
    congr 1
    linear_combination excessTarget rBar rC * D i i * hsign +
      excessTarget rBar rC * excessReturn rHat rC i * hsq
  ext j
  by_cases hji : j = i
  · have hpad : xiPadded D rBar rC rHat γ {i} (supportEmb ({i} : Finset (Fin N)) k0) =
        (excessTarget rBar rC * Real.sign (excessReturn rHat rC i)) /
          (|excessReturn rHat rC i| - γ * Real.sqrt (D i i)) := by
      rw [xiPadded_apply_emb, hxi0]
    rw [hemb0] at hpad
    rw [hji, hpad, Pi.single_eq_same]
  · have hnot : j ∉ ({i} : Finset (Fin N)) := Finset.notMem_singleton.mpr hji
    rw [xiPadded_apply_of_notMem D rBar rC rHat γ hnot, Pi.single_eq_of_ne hji]

/-- Quadratic variance `Ξ({i})ᵀ D Ξ({i}) = 𝔯̄² D[i,i] / (|𝔯[i]| - γ √(D[i,i]))²` of the singleton
padded portfolio `Ξ({i})`. -/
theorem xiPadded_singleton_dotProduct {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rBar rC : ℝ) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (i : Fin N) :
    dotProduct (xiPadded D rBar rC rHat γ {i}) (D *ᵥ xiPadded D rBar rC rHat γ {i}) =
      (excessTarget rBar rC ^ 2 * D i i) /
        (|excessReturn rHat rC i| - γ * Real.sqrt (D i i)) ^ 2 := by
  classical
  rw [xiPadded_singleton_eq hD rBar rC hfeas i]
  set c : ℝ := (excessTarget rBar rC * Real.sign (excessReturn rHat rC i)) /
    (|excessReturn rHat rC i| - γ * Real.sqrt (D i i))
  have hquad : dotProduct (Pi.single i c) (D *ᵥ Pi.single i c) = c ^ 2 * D i i := by
    simp only [dotProduct, mulVec, Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hquad]
  have hsign_sq : Real.sign (excessReturn rHat rC i) ^ 2 = 1 :=
    real_sign_sq_of_ne_zero (hfeas.excessReturn_ne_zero hD i)
  have hden_ne : |excessReturn rHat rC i| - γ * Real.sqrt (D i i) ≠ 0 :=
    (sub_pos.mpr (hfeas.gamma_mul_sqrt_lt hD i)).ne'
  dsimp only [c]
  field_simp [hden_ne]
  linear_combination excessTarget rBar rC ^ 2 * D i i * hsign_sq

/-- Global variance upper bound: every global minimizer `x̂` of `(𝒫¹)` satisfies `‖x̂‖_D² ≤ η`. -/
theorem globalMin_matNormSq_le_etaP1 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 < β) {xHat : Fin N → ℝ}
    (hxHat : IsGlobalMinP1 D rBar rC rHat γ β xHat) :
    matNorm D xHat ^ 2 ≤ etaP1 D rBar rC rHat γ := by
  rw [etaP1_def, Finset.le_inf'_iff]
  intro i _
  have hΞ_mem :=
    (xiPadded_mem_feasibleSetP1_inter_supportSubspace hD htw hfeas (Finset.singleton_nonempty i)).1
  have hobj_le : objP1 D β xHat ≤ objP1 D β (xiPadded D rBar rC rHat γ {i}) :=
    hxHat.2 _ hΞ_mem
  have hxHat_ne : xHat ≠ 0 := ne_zero_of_mem_feasibleSetP1 D htw rHat γ hxHat.1
  have hl0_ge : 1 ≤ l0Norm xHat := one_le_l0Norm_of_ne_zero hxHat_ne
  have hl0_le : l0Norm (xiPadded D rBar rC rHat γ {i}) ≤ 1 := by
    rw [l0Norm_def, xiPadded_def]
    have hsub : support (zeroPad {i} (xiSubproblem D rBar rC rHat γ {i})) ⊆ {i} :=
      support_zeroPad_subset {i} _
    have hcard : (support (zeroPad {i} (xiSubproblem D rBar rC rHat γ {i}))).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hcard
  have hquad_le : dotProduct xHat (D *ᵥ xHat) ≤
      dotProduct (xiPadded D rBar rC rHat γ {i}) (D *ᵥ xiPadded D rBar rC rHat γ {i}) := by
    rw [objP1_eq, objP1_eq] at hobj_le
    nlinarith
  rw [← matNorm_sq hD xHat, xiPadded_singleton_dotProduct hD rBar rC hfeas i] at hquad_le
  exact hquad_le

/-- Global `ℓ_∞` bounding box: every global minimizer `x̂` of `(𝒫¹)` satisfies
`‖x̂‖_∞ ≤ √(η / s_N(D))`. -/
theorem globalMin_linfty_bound_P1 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 < β) {xHat : Fin N → ℝ}
    (hxHat : IsGlobalMinP1 D rBar rC rHat γ β xHat) :
    ‖xHat‖ ≤ Real.sqrt (etaP1 D rBar rC rHat γ / minSingVal hD) := by
  have hs_pos : 0 < minSingVal hD := minSingVal_pos hD
  have h1 : minSingVal hD * ‖xHat‖ ^ 2 ≤ minSingVal hD * (∑ i : Fin N, (xHat i) ^ 2) :=
    mul_le_mul_of_nonneg_left (sq_norm_le_l2Sq xHat) hs_pos.le
  have h2 : minSingVal hD * (∑ i : Fin N, (xHat i) ^ 2) ≤ dotProduct xHat (D *ᵥ xHat) :=
    minSingVal_mul_l2Sq_le_dotProduct hD xHat
  have h3 : dotProduct xHat (D *ᵥ xHat) ≤ etaP1 D rBar rC rHat γ := by
    rw [← matNorm_sq hD xHat]
    exact globalMin_matNormSq_le_etaP1 hD htw hfeas hβ hxHat
  have hsq : ‖xHat‖ ^ 2 ≤ etaP1 D rBar rC rHat γ / minSingVal hD :=
    (le_div_iff₀' hs_pos).mpr (le_trans (le_trans h1 h2) h3)
  rw [← Real.sqrt_sq (norm_nonneg xHat)]
  exact Real.sqrt_le_sqrt hsq

/-- Pairwise perturbation sensitivity factor
`ρ_i := max_{s ∈ {-1, 1}, j ≠ i} ‖e_i + s δ_{ij} e_j‖_D` for asset `i`. -/
noncomputable def rhoEntryP1 (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ : ℝ) (i : Fin N) : ℝ := by
  classical
  exact NNReal.toReal (((Finset.univ.erase i) ×ˢ ({-1, 1} : Finset ℝ)).sup fun p ↦
    Real.toNNReal (matNorm D (Pi.single i 1 +
      p.2 • (((|excessReturn rHat rC i| + γ * Real.sqrt (D i i)) /
        (|excessReturn rHat rC p.1| - γ * Real.sqrt (D p.1 p.1))) •
          Pi.single p.1 1))))

lemma rhoEntryP1_def (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ : ℝ) (i : Fin N) :
    rhoEntryP1 D rC rHat γ i = by
      classical
      exact NNReal.toReal (((Finset.univ.erase i) ×ˢ ({-1, 1} : Finset ℝ)).sup fun p ↦
        Real.toNNReal (matNorm D (Pi.single i 1 +
          p.2 • (((|excessReturn rHat rC i| + γ * Real.sqrt (D i i)) /
            (|excessReturn rHat rC p.1| - γ * Real.sqrt (D p.1 p.1))) •
              Pi.single p.1 1)))) := by
  classical
  simp [rhoEntryP1]

lemma rhoEntryP1_nonneg (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ : ℝ) (i : Fin N) :
    0 ≤ rhoEntryP1 D rC rHat γ i := by
  rw [rhoEntryP1_def]
  exact NNReal.coe_nonneg _

lemma le_rhoEntryP1 (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ : ℝ) {i j : Fin N} (hji : j ≠ i) {s : ℝ} (hs : s ∈ ({-1, 1} : Finset ℝ)) :
    matNorm D (Pi.single i 1 +
      s • (((|excessReturn rHat rC i| + γ * Real.sqrt (D i i)) /
        (|excessReturn rHat rC j| - γ * Real.sqrt (D j j))) •
          Pi.single j 1)) ≤
      rhoEntryP1 D rC rHat γ i := by
  classical
  have hmem : (j, s) ∈ (Finset.univ.erase i) ×ˢ ({-1, 1} : Finset ℝ) :=
    Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hs⟩
  let g : Fin N × ℝ → NNReal := fun p ↦
    Real.toNNReal (matNorm D (Pi.single i 1 +
      p.2 • (((|excessReturn rHat rC i| + γ * Real.sqrt (D i i)) /
        (|excessReturn rHat rC p.1| - γ * Real.sqrt (D p.1 p.1))) •
          Pi.single p.1 1)))
  have hle : g (j, s) ≤ ((Finset.univ.erase i) ×ˢ ({-1, 1} : Finset ℝ)).sup g :=
    Finset.le_sup (f := g) hmem
  have hcoe : NNReal.toReal (g (j, s)) ≤ rhoEntryP1 D rC rHat γ i := by
    rw [rhoEntryP1_def]
    exact NNReal.coe_le_coe.mpr hle
  dsimp only [g] at hcoe
  rwa [Real.coe_toNNReal _ (matNorm_nonneg _ _)] at hcoe

lemma rhoEntryP1_pos {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) (rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) (hN : 2 ≤ N) (i : Fin N) :
    0 < rhoEntryP1 D rC rHat γ i := by
  classical
  have herase : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  obtain ⟨j, hj⟩ := herase
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  let δ : ℝ := (|excessReturn rHat rC i| + γ * Real.sqrt (D i i)) /
    (|excessReturn rHat rC j| - γ * Real.sqrt (D j j))
  let v : Fin N → ℝ := Pi.single i 1 + (1 : ℝ) • (δ • Pi.single j 1)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hvi := congrFun h0 i
    simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hji.symm] at hvi
  have hv_pos : 0 < matNorm D v := matNorm_pos hD hv_ne
  exact lt_of_lt_of_le hv_pos (le_rhoEntryP1 D rC rHat γ hji (by simp))

private lemma globalMin_constraint_active {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 < β) {xHat : Fin N → ℝ}
    (hxHat : IsGlobalMinP1 D rBar rC rHat γ β xHat) :
    dotProduct (excessReturn rHat rC) xHat - γ * matNorm D xHat = excessTarget rBar rC := by
  have hloc : IsLocalMinOn (objP1 D β) (feasibleSetP1 D rBar rC rHat γ) xHat := by
    rw [IsLocalMinOn, IsMinFilter]
    exact Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hxHat.2 x hx
  have hxeq := localMin_eq_xiPadded_support hD htw hfeas hβ hxHat.1 hloc
  have hxne : xHat ≠ 0 := ne_zero_of_mem_feasibleSetP1 D htw rHat γ hxHat.1
  have hσ : (support xHat).Nonempty := support_nonempty_iff.mpr hxne
  have hact := xiSubproblem_constraint_active hD htw hfeas hσ
  rw [dotProduct_subvec_zeroPad, ← matNorm_zeroPad] at hact
  rw [← xiPadded_def, ← hxeq] at hact
  exact hact

private lemma dotProduct_single_one (r : Fin N → ℝ) (i : Fin N) :
    dotProduct r (Pi.single i 1) = r i := by
  classical
  simp [dotProduct, Pi.single_apply]

/-- Singleton-support lower bound: when `σ(x̂) = {i}` for a global minimizer `x̂` of `(𝒫¹)`, the
entry magnitude `|x̂[i]|` equals `𝔯̄ / (|𝔯[i]| - γ √(D[i,i]))`, covering the `N = 1` case cleanly
without dividing by `ρ_i = 0`. -/
theorem globalMin_component_lower_bound_P1_singleton {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.PosDef) {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC)
    {rHat : Fin N → ℝ} {γ β : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    (hβ : 0 < β) {xHat : Fin N → ℝ} (hxHat : IsGlobalMinP1 D rBar rC rHat γ β xHat)
    {i : Fin N} (hi : i ∈ support xHat) (hcard1 : (support xHat).card = 1) :
    |xHat i| = excessTarget rBar rC / (|excessReturn rHat rC i| - γ * Real.sqrt (D i i)) := by
  have hsupp : support xHat = {i} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj ↦
      (Finset.card_eq_one.mp hcard1).elim fun a ha ↦ by
        rw [ha, Finset.mem_singleton] at hi hj
        exact hj.trans hi.symm⟩
  have hloc : IsLocalMinOn (objP1 D β) (feasibleSetP1 D rBar rC rHat γ) xHat := by
    rw [IsLocalMinOn, IsMinFilter]
    exact Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ hxHat.2 x hx
  have hxeq : xHat = xiPadded D rBar rC rHat γ {i} := by
    rw [← hsupp]
    exact localMin_eq_xiPadded_support hD htw hfeas hβ hxHat.1 hloc
  rw [hxeq, xiPadded_singleton_eq hD rBar rC hfeas i, Pi.single_eq_same]
  have hden_pos : 0 < |excessReturn rHat rC i| - γ * Real.sqrt (D i i) :=
    sub_pos.mpr (hfeas.gamma_mul_sqrt_lt hD i)
  have hsign_abs : |Real.sign (excessReturn rHat rC i)| = 1 :=
    abs_real_sign_of_ne_zero (hfeas.excessReturn_ne_zero hD i)
  rw [abs_div, abs_mul, hsign_abs, mul_one, abs_of_pos htw.excessTarget_pos,
    abs_of_pos hden_pos]

/-- Strict positive lower bound on every active component `|x̂[i]|` (`i ∈ σ(x̂)`) of a global
minimizer `x̂` of `(𝒫¹)` for `2 ≤ N` (ensuring `0 < ρ_i`):
`|x̂[i]| ≥ min { (√(η + β) - √η) / ρ_i, 𝔯̄ / (|𝔯[i]| - γ √(D[i,i])) }`. -/
theorem globalMin_component_lower_bound_P1 [NeZero N] (hN : 2 ≤ N)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef) {rBar rC : ℝ}
    (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 < β) {xHat : Fin N → ℝ}
    (hxHat : IsGlobalMinP1 D rBar rC rHat γ β xHat) {i : Fin N} (hi : i ∈ support xHat) :
    min ((Real.sqrt (etaP1 D rBar rC rHat γ + β) -
            Real.sqrt (etaP1 D rBar rC rHat γ)) / rhoEntryP1 D rC rHat γ i)
        (excessTarget rBar rC / (|excessReturn rHat rC i| - γ * Real.sqrt (D i i))) ≤
      |xHat i| := by
  classical
  have hrhoEntry_pos : 0 < rhoEntryP1 D rC rHat γ i := rhoEntryP1_pos hD rC rHat γ hN i
  by_cases hcard1 : (support xHat).card = 1
  · rw [globalMin_component_lower_bound_P1_singleton hD htw hfeas hβ hxHat hi hcard1]
    exact min_le_right _ _
  · have hcard_ge1 : 1 ≤ (support xHat).card := Finset.one_le_card.mpr ⟨i, hi⟩
    have hcard_ge2 : 2 ≤ (support xHat).card := by omega
    have herase_ne : ((support xHat).erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
      omega
    obtain ⟨j, hj_erase⟩ := herase_ne
    have hji : j ≠ i := (Finset.mem_erase.mp hj_erase).1
    have hj_supp : j ∈ support xHat := (Finset.mem_erase.mp hj_erase).2
    let δ : ℝ := (|excessReturn rHat rC i| + γ * Real.sqrt (D i i)) /
      (|excessReturn rHat rC j| - γ * Real.sqrt (D j j))
    have hden_j : 0 < |excessReturn rHat rC j| - γ * Real.sqrt (D j j) :=
      sub_pos.mpr (hfeas.gamma_mul_sqrt_lt hD j)
    have hnum_i : 0 < |excessReturn rHat rC i| + γ * Real.sqrt (D i i) := by
      have h1 : 0 < |excessReturn rHat rC i| :=
        abs_pos.mpr (hfeas.excessReturn_ne_zero hD i)
      have h2 : 0 ≤ γ * Real.sqrt (D i i) :=
        mul_nonneg hfeas.gamma_pos.le (Real.sqrt_nonneg _)
      linarith
    have hδ_pos : 0 < δ := div_pos hnum_i hden_j
    let w : Fin N → ℝ := -(xHat i • Pi.single i 1) +
      (Real.sign (excessReturn rHat rC j) * |xHat i| * δ) • Pi.single j 1
    let v : Fin N → ℝ := xHat + w
    have hsign_j_abs : |Real.sign (excessReturn rHat rC j)| = 1 :=
      abs_real_sign_of_ne_zero (hfeas.excessReturn_ne_zero hD j)
    have hnorm_w_le : matNorm D w ≤
        |xHat i| * Real.sqrt (D i i) + |xHat i| * δ * Real.sqrt (D j j) := by
      calc
        matNorm D w ≤ matNorm D (-(xHat i • Pi.single i 1)) +
            matNorm D ((Real.sign (excessReturn rHat rC j) * |xHat i| * δ) • Pi.single j 1) :=
          matNorm_add_le hD _ _
        _ = |xHat i| * Real.sqrt (D i i) +
            |Real.sign (excessReturn rHat rC j) * |xHat i| * δ| * Real.sqrt (D j j) := by
          rw [matNorm_neg, matNorm_smul, matNorm_smul, matNorm_single, matNorm_single]
        _ = |xHat i| * Real.sqrt (D i i) + |xHat i| * δ * Real.sqrt (D j j) := by
          rw [abs_mul, abs_mul, hsign_j_abs, one_mul, abs_abs, abs_of_pos hδ_pos]
    have hdot_w : dotProduct (excessReturn rHat rC) w =
        -xHat i * excessReturn rHat rC i +
          |xHat i| * δ * |excessReturn rHat rC j| := by
      dsimp only [w]
      rw [dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, dotProduct_single_one, dotProduct_single_one]
      have hsr : Real.sign (excessReturn rHat rC j) * excessReturn rHat rC j =
          |excessReturn rHat rC j| := real_sign_mul_self_eq_abs _
      calc
        -(xHat i * excessReturn rHat rC i) +
            Real.sign (excessReturn rHat rC j) * |xHat i| * δ * excessReturn rHat rC j =
          -xHat i * excessReturn rHat rC i +
            |xHat i| * δ * (Real.sign (excessReturn rHat rC j) * excessReturn rHat rC j) := by ring
        _ = -xHat i * excessReturn rHat rC i +
              |xHat i| * δ * |excessReturn rHat rC j| := by rw [hsr]
    have hv_feas : v ∈ feasibleSetP1 D rBar rC rHat γ := by
      rw [mem_feasibleSetP1_iff]
      have hact := globalMin_constraint_active hD htw hfeas hβ hxHat
      have hdot_v : dotProduct (excessReturn rHat rC) v =
          dotProduct (excessReturn rHat rC) xHat + dotProduct (excessReturn rHat rC) w :=
        dotProduct_add _ _ _
      have hnorm_v : matNorm D v ≤ matNorm D xHat + matNorm D w :=
        matNorm_add_le hD xHat w
      have hxi_ri : -(xHat i * excessReturn rHat rC i) ≥
          -(|xHat i| * |excessReturn rHat rC i|) := by
        have hle : xHat i * excessReturn rHat rC i ≤ |xHat i| * |excessReturn rHat rC i| := by
          rw [← abs_mul]
          exact le_abs_self _
        linarith
      have hδ_id : δ * (|excessReturn rHat rC j| - γ * Real.sqrt (D j j)) =
          |excessReturn rHat rC i| + γ * Real.sqrt (D i i) := by
        dsimp only [δ]
        exact div_mul_cancel₀ _ hden_j.ne'
      have hγ_nonneg : 0 ≤ γ := hfeas.gamma_pos.le
      have hmul_norm : γ * matNorm D v ≤ γ * (matNorm D xHat + matNorm D w) :=
        mul_le_mul_of_nonneg_left hnorm_v hγ_nonneg
      have hmul_w : γ * matNorm D w ≤
          γ * (|xHat i| * Real.sqrt (D i i) + |xHat i| * δ * Real.sqrt (D j j)) :=
        mul_le_mul_of_nonneg_left hnorm_w_le hγ_nonneg
      have hbal :
          -(|xHat i| * |excessReturn rHat rC i|) + |xHat i| * δ * |excessReturn rHat rC j| -
            γ * (|xHat i| * Real.sqrt (D i i) + |xHat i| * δ * Real.sqrt (D j j)) =
          |xHat i| * (δ * (|excessReturn rHat rC j| - γ * Real.sqrt (D j j)) -
            (|excessReturn rHat rC i| + γ * Real.sqrt (D i i))) := by ring
      rw [hδ_id, sub_self, mul_zero] at hbal
      linarith
    have hv_supp : support v ⊆ (support xHat).erase i := by
      intro k hk
      rw [mem_support_iff] at hk
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hki
        have hvi : v k = 0 := by
          rw [hki]
          simp [v, w, hji]
        exact hk hvi
      · rw [mem_support_iff]
        by_cases hkj : k = j
        · rw [hkj]
          exact mem_support_iff.mp hj_supp
        · have hki : k ≠ i := by
            intro hki'
            have hvi : v k = 0 := by
              rw [hki']
              simp [v, w, hji]
            exact hk hvi
          have hvk : v k = xHat k := by
            simp [v, w, hki, hkj]
          rwa [hvk] at hk
    have hl0_v : l0Norm v ≤ l0Norm xHat - 1 := by
      rw [l0Norm_def, l0Norm_def]
      have hcard_le : (support v).card ≤ (support xHat).card - 1 := by
        rw [← Finset.card_erase_of_mem hi]
        exact Finset.card_le_card hv_supp
      have hcast : ((support v).card : ℝ) ≤ (((support xHat).card - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_le
      rwa [Nat.cast_sub hcard_ge1, Nat.cast_one] at hcast
    have hobj_le : objP1 D β xHat ≤ objP1 D β v := hxHat.2 v hv_feas
    have hquad_diff : β ≤ dotProduct v (D *ᵥ v) - dotProduct xHat (D *ᵥ xHat) := by
      rw [objP1_eq, objP1_eq] at hobj_le
      nlinarith
    let s : ℝ := -Real.sign (xHat i) * Real.sign (excessReturn rHat rC j)
    have hs_mem : s ∈ ({-1, 1} : Finset ℝ) := by
      have hs1 := real_sign_mem_pair (mem_support_iff.mp hi)
      have hs2 := real_sign_mem_pair (hfeas.excessReturn_ne_zero hD j)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2 ⊢
      rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> simp [s, h1, h2]
    have hw_factor : w = (-Real.sign (xHat i) * |xHat i|) •
        (Pi.single i 1 + s • (δ • Pi.single j 1)) := by
      ext k
      simp only [w, s, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : Real.sign (xHat i) * |xHat i| = xHat i := real_sign_mul_abs_eq_self (xHat i)
      have h2 : Real.sign (xHat i) ^ 2 = 1 := real_sign_sq_of_ne_zero (mem_support_iff.mp hi)
      by_cases hki : k = i
      · rw [hki]
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hji.symm]
        linear_combination h1
      · by_cases hkj : k = j
        · rw [hkj]
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hji]
          linear_combination -Real.sign (excessReturn rHat rC j) * |xHat i| * δ * h2
        · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    have hnorm_w_rho : matNorm D w ≤ |xHat i| * rhoEntryP1 D rC rHat γ i := by
      rw [hw_factor, matNorm_smul, abs_mul, abs_neg,
        abs_real_sign_of_ne_zero (mem_support_iff.mp hi), one_mul, abs_abs]
      exact mul_le_mul_of_nonneg_left (le_rhoEntryP1 D rC rHat γ hji hs_mem) (abs_nonneg _)
    have hdiff_cs : dotProduct v (D *ᵥ v) - dotProduct xHat (D *ᵥ xHat) ≤
        (2 * matNorm D xHat + matNorm D w) * matNorm D w := by
      have hexp : dotProduct v (D *ᵥ v) - dotProduct xHat (D *ᵥ xHat) =
          dotProduct ((2 : ℝ) • xHat + w) (D *ᵥ w) := by
        calc
          dotProduct v (D *ᵥ v) - dotProduct xHat (D *ᵥ xHat) =
              (dotProduct xHat (D *ᵥ xHat) + 2 * dotProduct xHat (D *ᵥ w) +
                dotProduct w (D *ᵥ w)) - dotProduct xHat (D *ᵥ xHat) := by
            rw [show v = xHat + w from rfl, dotProduct_mulVec_expand hD xHat w]
          _ = 2 * dotProduct xHat (D *ᵥ w) + dotProduct w (D *ᵥ w) := by ring
          _ = dotProduct ((2 : ℝ) • xHat + w) (D *ᵥ w) := by
            rw [add_dotProduct ((2 : ℝ) • xHat) w (D *ᵥ w), smul_dotProduct, smul_eq_mul]
      rw [hexp]
      have hcs : dotProduct ((2 : ℝ) • xHat + w) (D *ᵥ w) ≤
          matNorm D ((2 : ℝ) • xHat + w) * matNorm D w :=
        (abs_le.mp (abs_dotProduct_mulVec_le_matNorm hD _ _)).2
      have htri : matNorm D ((2 : ℝ) • xHat + w) ≤ 2 * matNorm D xHat + matNorm D w := by
        calc
          matNorm D ((2 : ℝ) • xHat + w) ≤ matNorm D ((2 : ℝ) • xHat) + matNorm D w :=
            matNorm_add_le hD _ _
          _ = 2 * matNorm D xHat + matNorm D w := by
            rw [matNorm_smul, abs_of_pos zero_lt_two]
      exact le_trans hcs (mul_le_mul_of_nonneg_right htri (matNorm_nonneg D w))
    let η : ℝ := etaP1 D rBar rC rHat γ
    have hη_pos : 0 < η := etaP1_pos hD htw hfeas
    have hnorm_x_le : matNorm D xHat ≤ Real.sqrt η := by
      rw [← Real.sqrt_sq (matNorm_nonneg D xHat)]
      exact Real.sqrt_le_sqrt (globalMin_matNormSq_le_etaP1 hD htw hfeas hβ hxHat)
    let u : ℝ := |xHat i| * rhoEntryP1 D rC rHat γ i
    have hquad_u : β ≤ (2 * Real.sqrt η + u) * u := by
      have h1 : (2 * matNorm D xHat + matNorm D w) * matNorm D w ≤
          (2 * Real.sqrt η + u) * u := by
        refine mul_le_mul ?_ hnorm_w_rho (matNorm_nonneg D w) ?_
        · linarith
        · linarith [Real.sqrt_nonneg η, mul_nonneg (abs_nonneg (xHat i)) hrhoEntry_pos.le]
      exact le_trans hquad_diff (le_trans hdiff_cs h1)
    have hsq_u : η + β ≤ (u + Real.sqrt η) ^ 2 := by
      have hsqrt_sq : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη_pos.le
      nlinarith
    have hsqrt_le : Real.sqrt (η + β) ≤ u + Real.sqrt η := by
      have hnn : 0 ≤ u + Real.sqrt η :=
        add_nonneg (mul_nonneg (abs_nonneg (xHat i)) hrhoEntry_pos.le) (Real.sqrt_nonneg η)
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hsq_u
    have hdiv_le : (Real.sqrt (η + β) - Real.sqrt η) / rhoEntryP1 D rC rHat γ i ≤ |xHat i| := by
      rw [div_le_iff₀ hrhoEntry_pos]
      change Real.sqrt (η + β) - Real.sqrt η ≤ u
      linarith
    exact le_trans (min_le_left _ _) hdiv_le

end GlobalBounds

section ExistenceAndThresholds

variable {N : ℕ}

private lemma objP1_eq' (D : Matrix (Fin N) (Fin N) ℝ) (β : ℝ) (x : Fin N → ℝ) :
    objP1 D β x = dotProduct x (D *ᵥ x) + β * l0Norm x := rfl

private lemma continuous_sum_fin {ι : Type*} (s : Finset ι) {f : ι → (Fin N → ℝ) → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : Fin N → ℝ ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous fun x : Fin N → ℝ ↦ ∑ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma continuous_quadForm (D : Matrix (Fin N) (Fin N) ℝ) :
    Continuous fun x : Fin N → ℝ ↦ dotProduct x (D *ᵥ x) := by
  simp only [dotProduct, mulVec]
  refine continuous_sum_fin Finset.univ fun i _ ↦ ?_
  refine (continuous_apply i).mul ?_
  refine continuous_sum_fin Finset.univ fun j _ ↦ ?_
  exact continuous_const.mul (continuous_apply j)

/-- Closedness of the deterministic feasible set `𝒳 = {x ∈ ℝ^N : 𝔯ᵀ x - γ ‖x‖_D ≥ 𝔯̄}` in `ℝ^N`. -/
theorem isClosed_feasibleSetP1 (D : Matrix (Fin N) (Fin N) ℝ) (rBar rC : ℝ)
    (rHat : Fin N → ℝ) (γ : ℝ) :
    IsClosed (feasibleSetP1 D rBar rC rHat γ) := by
  have hlin : Continuous fun x : Fin N → ℝ ↦ dotProduct (excessReturn rHat rC) x := by
    simp only [dotProduct]
    refine continuous_sum_fin Finset.univ fun i _ ↦ ?_
    exact continuous_const.mul (continuous_apply i)
  have hnorm : Continuous fun x : Fin N → ℝ ↦ matNorm D x :=
    (continuous_quadForm D).sqrt
  have hcont : Continuous fun x : Fin N → ℝ ↦
      dotProduct (excessReturn rHat rC) x - γ * matNorm D x :=
    hlin.sub (continuous_const.mul hnorm)
  exact isClosed_Ici.preimage hcont

/-- Nonemptiness of the deterministic feasible set `𝒳` under positive-definite `D` and
Assumptions 1–2 in dimension `N ≥ 1`. -/
theorem nonempty_feasibleSetP1 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) :
    (feasibleSetP1 D rBar rC rHat γ).Nonempty :=
  ⟨xiPadded D rBar rC rHat γ {0},
    (xiPadded_mem_feasibleSetP1_inter_supportSubspace hD htw hfeas (Finset.singleton_nonempty 0)).1⟩

/-- Coercivity of `objP1`: for positive-definite `D` and `β ≥ 0`, `ℱ_β(x) ≥ s_N(D) ‖x‖₂²` and
`ℱ_β(x) → +∞` along the cocompact filter on `ℝ^N`. -/
theorem objP1_coercive [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {β : ℝ} (hβ : 0 ≤ β) :
    (∀ x : Fin N → ℝ, minSingVal hD * (∑ i : Fin N, (x i) ^ 2) ≤ objP1 D β x) ∧
      Filter.Tendsto (objP1 D β) (Filter.cocompact (Fin N → ℝ)) Filter.atTop := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [objP1_eq']
    have h1 := minSingVal_mul_l2Sq_le_dotProduct hD x
    have h2 : 0 ≤ β * l0Norm x := mul_nonneg hβ (l0Norm_nonneg x)
    linarith
  · have hs_pos : 0 < minSingVal hD := minSingVal_pos hD
    rw [Filter.tendsto_atTop]
    intro b
    let R : ℝ := Real.sqrt (max b 0 / minSingVal hD)
    refine Filter.eventually_of_mem (isCompact_closedBall (0 : Fin N → ℝ) R).compl_mem_cocompact
      fun x hx ↦ ?_
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : max b 0 / minSingVal hD ≤ R ^ 2 :=
      (Real.sq_sqrt (div_nonneg (le_max_right b 0) hs_pos.le)).ge
    have hR_lt : R ^ 2 < ‖x‖ ^ 2 := by nlinarith
    have hb_le : b ≤ minSingVal hD * ‖x‖ ^ 2 := by
      have h1 : max b 0 ≤ minSingVal hD * R ^ 2 := (div_le_iff₀' hs_pos).mp hR_sq
      have h2 : minSingVal hD * R ^ 2 < minSingVal hD * ‖x‖ ^ 2 :=
        mul_lt_mul_of_pos_left hR_lt hs_pos
      exact le_trans (le_max_left b 0) (le_trans h1 h2.le)
    have h1 : minSingVal hD * ‖x‖ ^ 2 ≤ minSingVal hD * (∑ i : Fin N, (x i) ^ 2) :=
      mul_le_mul_of_nonneg_left (sq_norm_le_l2Sq x) hs_pos.le
    have h2 : minSingVal hD * (∑ i : Fin N, (x i) ^ 2) ≤ dotProduct x (D *ᵥ x) :=
      minSingVal_mul_l2Sq_le_dotProduct hD x
    have h3 : 0 ≤ β * l0Norm x := mul_nonneg hβ (l0Norm_nonneg x)
    rw [objP1_eq']
    linarith

/-- Lower semicontinuity of the `ℓ₀` pseudonorm `x ↦ ‖x‖₀` on `ℝ^N`. -/
theorem l0Norm_lowerSemicontinuous : LowerSemicontinuous (l0Norm (N := N)) := by
  intro x y hy
  by_cases hne : (support x).Nonempty
  · let r : ℝ := (support x).inf' hne fun i ↦ |x i|
    have hr_pos : 0 < r := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact abs_pos.mpr (mem_support_iff.mp hi)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hr_pos) fun x' hx' ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have hsub : support x ⊆ support x' := by
      intro i hi_mem
      have hri : r ≤ |x i| := Finset.inf'_le _ hi_mem
      have hdiff : |x' i - x i| < |x i| :=
        lt_of_le_of_lt (norm_le_pi_norm (x' - x) i) (lt_of_lt_of_le hx' hri)
      rw [mem_support_iff]
      intro hx'i
      rw [hx'i, zero_sub, abs_neg] at hdiff
      exact lt_irrefl _ hdiff
    have hle : l0Norm x ≤ l0Norm x' := by
      rw [l0Norm_def, l0Norm_def]
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact lt_of_lt_of_le hy hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hl0 : l0Norm x = 0 := by simp [l0Norm_def, hne]
    rw [hl0] at hy
    exact Filter.Eventually.of_forall fun x' ↦ lt_of_lt_of_le hy (l0Norm_nonneg x')

/-- Attainment of global minima for `objP1` over `feasibleSetP1` whenever `β > 0`, `D` is
positive definite, and Assumptions 1–2 hold in dimension `N ≥ 1`. -/
theorem exists_globalMin_P1 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ β : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) (hβ : 0 < β) :
    ∃ xHat : Fin N → ℝ, IsGlobalMinP1 D rBar rC rHat γ β xHat := by
  obtain ⟨x₀, hx₀⟩ := nonempty_feasibleSetP1 hD htw hfeas
  have hs_pos : 0 < minSingVal hD := minSingVal_pos hD
  have hcoer := (objP1_coercive hD hβ.le).1
  let R : ℝ := Real.sqrt (objP1 D β x₀ / minSingVal hD)
  let K : Set (Fin N → ℝ) := feasibleSetP1 D rBar rC rHat γ ∩ Metric.closedBall 0 R
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : Fin N → ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : minSingVal hD * ‖x₀‖ ^ 2 ≤ minSingVal hD * (∑ i : Fin N, (x₀ i) ^ 2) :=
      mul_le_mul_of_nonneg_left (sq_norm_le_l2Sq x₀) hs_pos.le
    have hsq : ‖x₀‖ ^ 2 ≤ objP1 D β x₀ / minSingVal hD :=
      (le_div_iff₀' hs_pos).mpr (le_trans h1 (hcoer x₀))
    rw [← Real.sqrt_sq (norm_nonneg x₀)]
    exact Real.sqrt_le_sqrt hsq
  have hK_ne : K.Nonempty := ⟨x₀, hx₀, hx₀_ball⟩
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : Fin N → ℝ) R).inter_left (isClosed_feasibleSetP1 D rBar rC rHat γ)
  have hobj_lsc : LowerSemicontinuous (objP1 D β) := by
    have hquad_lsc : LowerSemicontinuous fun x : Fin N → ℝ ↦ dotProduct x (D *ᵥ x) :=
      (continuous_quadForm D).lowerSemicontinuous
    have hpen_lsc : LowerSemicontinuous fun x : Fin N → ℝ ↦ β * l0Norm x := by
      intro x y hy
      have hy' : y / β < l0Norm x := (div_lt_iff₀' hβ).mpr hy
      filter_upwards [l0Norm_lowerSemicontinuous x (y / β) hy'] with x' hx'
      exact (div_lt_iff₀' hβ).mp hx'
    exact hquad_lsc.add hpen_lsc
  obtain ⟨xHat, hxHat_K, hxHat_min⟩ :=
    (hobj_lsc.lowerSemicontinuousOn K).exists_isMinOn hK_ne hK_comp
  refine ⟨xHat, hxHat_K.1, fun x hx ↦ ?_⟩
  by_cases hx_ball : x ∈ Metric.closedBall (0 : Fin N → ℝ) R
  · exact hxHat_min ⟨hx, hx_ball⟩
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx_ball
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : objP1 D β x₀ / minSingVal hD ≤ R ^ 2 := by
      have h0 : 0 ≤ objP1 D β x₀ := by
        have h1 : 0 ≤ minSingVal hD * (∑ i : Fin N, (x₀ i) ^ 2) :=
          mul_nonneg hs_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        exact le_trans h1 (hcoer x₀)
      exact (Real.sq_sqrt (div_nonneg h0 hs_pos.le)).ge
    have hR_lt_norm : R ^ 2 < ‖x‖ ^ 2 := by nlinarith
    have hx₀_lt_x : objP1 D β x₀ ≤ objP1 D β x := by
      have h1 : objP1 D β x₀ ≤ minSingVal hD * R ^ 2 :=
        (div_le_iff₀' hs_pos).mp hR_sq
      have h2 : minSingVal hD * R ^ 2 < minSingVal hD * ‖x‖ ^ 2 :=
        mul_lt_mul_of_pos_left hR_lt_norm hs_pos
      have h3 : minSingVal hD * ‖x‖ ^ 2 ≤ minSingVal hD * (∑ i : Fin N, (x i) ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_norm_le_l2Sq x) hs_pos.le
      linarith [hcoer x]
    exact le_trans (hxHat_min ⟨hx₀, hx₀_ball⟩) hx₀_lt_x

/-- Sparsity penalty threshold for `(𝒫¹)`: for every `1 ≤ k ≤ N - 1`, there exists `β_k > 0`
such that whenever `β > β_k`, every global minimizer `x̂` of `(𝒫¹)` satisfies `‖x̂‖₀ ≤ k`. -/
theorem exists_penalty_threshold_P1 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {k : ℕ} (hk1 : 1 ≤ k) (_hkN : k ≤ N - 1) :
    ∃ β_k > 0, ∀ {β : ℝ}, β_k < β → ∀ {xHat : Fin N → ℝ},
      IsGlobalMinP1 D rBar rC rHat γ β xHat → l0Norm xHat ≤ (k : ℝ) := by
  let Ξ₀ := xiPadded D rBar rC rHat γ ({0} : Finset (Fin N))
  have hΞ₀_mem :=
    (xiPadded_mem_feasibleSetP1_inter_supportSubspace hD htw hfeas
      (Finset.singleton_nonempty (0 : Fin N))).1
  have hl0_Ξ₀ : l0Norm Ξ₀ ≤ (k : ℝ) := by
    rw [l0Norm_def]
    dsimp only [Ξ₀]
    rw [xiPadded_def]
    have hsub : support (zeroPad ({0} : Finset (Fin N))
        (xiSubproblem D rBar rC rHat γ ({0} : Finset (Fin N)))) ⊆ ({0} : Finset (Fin N)) :=
      support_zeroPad_subset ({0} : Finset (Fin N)) _
    have hcard : (support (zeroPad ({0} : Finset (Fin N))
        (xiSubproblem D rBar rC rHat γ ({0} : Finset (Fin N))))).card ≤ k :=
      (Finset.card_le_card hsub).trans (by simpa using hk1)
    exact Nat.cast_le.mpr hcard
  let β_k : ℝ := dotProduct Ξ₀ (D *ᵥ Ξ₀) + 1
  have hβ_k_pos : 0 < β_k := by
    have hnn := hD.posSemidef.dotProduct_mulVec_nonneg Ξ₀
    rw [star_trivial] at hnn
    dsimp only [β_k]
    linarith
  refine ⟨β_k, hβ_k_pos, fun {β} hβ {xHat} hxHat ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hβ_pos : 0 < β := lt_trans hβ_k_pos hβ
  have hcard_gt : k < (support xHat).card := by
    rw [l0Norm_def] at hgt
    exact_mod_cast hgt
  have hl0_ge : (k : ℝ) + 1 ≤ l0Norm xHat := by
    rw [l0Norm_def]
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((support xHat).card : ℝ) :=
      Nat.cast_le.mpr hcard_gt
    simpa [Nat.cast_add] using hcast
  have hobj_xHat : β * ((k : ℝ) + 1) ≤ objP1 D β xHat := by
    rw [objP1_eq']
    have hnn := hD.posSemidef.dotProduct_mulVec_nonneg xHat
    rw [star_trivial] at hnn
    nlinarith
  have hobj_Ξ₀ : objP1 D β Ξ₀ < β * ((k : ℝ) + 1) := by
    rw [objP1_eq']
    have h1 : dotProduct Ξ₀ (D *ᵥ Ξ₀) < β := by
      dsimp only [β_k] at hβ
      linarith
    have h2 : β * l0Norm Ξ₀ ≤ β * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hl0_Ξ₀ hβ_pos.le
    linarith
  have hle := hxHat.2 Ξ₀ hΞ₀_mem
  linarith

/-- Finiteness and `2^N - 1` cardinality upper bound on local minimizers of `objP1` over
`feasibleSetP1` for any `β > 0`. -/
theorem card_localMins_le_P1 {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rBar rC : ℝ} (htw : TargetWealthAssumption rBar rC) {rHat : Fin N → ℝ} {γ : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {β : ℝ} (hβ : 0 < β) :
    let locMins := {x ∈ feasibleSetP1 D rBar rC rHat γ |
      IsLocalMinOn (objP1 D β) (feasibleSetP1 D rBar rC rHat γ) x}
    locMins ⊆ Set.range (fun ω : {ω : Finset (Fin N) // ω.Nonempty} ↦
      xiPadded D rBar rC rHat γ ω.1) ∧
      locMins.Finite ∧
      Nat.card locMins ≤ 2 ^ N - 1 := by
  classical
  intro locMins
  let f : {ω : Finset (Fin N) // ω.Nonempty} → (Fin N → ℝ) :=
    fun ω ↦ xiPadded D rBar rC rHat γ ω.1
  have hsub : locMins ⊆ Set.range f := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_zero_of_mem_feasibleSetP1 D htw rHat γ hx.1
    have hσ : (support x).Nonempty := support_nonempty_iff.mpr hx_ne
    refine ⟨⟨support x, hσ⟩, ?_⟩
    exact (localMin_eq_xiPadded_support hD htw hfeas hβ hx.1 hx.2).symm
  let img : Finset (Fin N → ℝ) := Finset.univ.image f
  have hsub_img : locMins ⊆ (img : Set (Fin N → ℝ)) := by
    intro x hx
    obtain ⟨ω, rfl⟩ := hsub hx
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ ω))
  have hfin : locMins.Finite := img.finite_toSet.subset hsub_img
  have hcard1 : Nat.card locMins ≤ Nat.card (img : Set (Fin N → ℝ)) :=
    Nat.card_mono img.finite_toSet hsub_img
  have hcard2 : Nat.card (img : Set (Fin N → ℝ)) = img.card :=
    (Nat.card_coe_set_eq (img : Set (Fin N → ℝ))).trans (Set.ncard_coe_finset img)
  have hcard3 : img.card ≤ Fintype.card {ω : Finset (Fin N) // ω.Nonempty} :=
    (Finset.card_image_le).trans (by simp)
  have hcard_sub : Fintype.card {ω : Finset (Fin N) // ω.Nonempty} = 2 ^ N - 1 := by
    have hsum := Fintype.card_subtype_compl (fun ω : Finset (Fin N) ↦ ω.Nonempty)
    have hempty : Fintype.card {ω : Finset (Fin N) // ¬ ω.Nonempty} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨∅, by simp⟩, fun ⟨ω, hω⟩ ↦ ?_⟩
      ext1
      exact Finset.not_nonempty_iff_eq_empty.mp hω
    rw [hempty, Fintype.card_finset, Fintype.card_fin] at hsum
    omega
  exact ⟨hsub, hfin, by omega⟩

end ExistenceAndThresholds

end Papers.arxiv_2609_11749
