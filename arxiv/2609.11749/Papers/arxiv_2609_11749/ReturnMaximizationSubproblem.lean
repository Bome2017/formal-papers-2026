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

public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2609_11749.SpectralAndAssumptions

/-!
# Return-Maximization Subproblems and Local Minimizers of `(𝒫²)`

This module formalizes Section 4 preamble, Section 4.1, and Section 4.2 (`\label{theory2}`,
lines 552–659) of *Sparsity Regularized and Robust Mean Variance Portfolio Selection Under
Ellipsoidal Uncertainty* (`arXiv:2609.11749`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_11749.ReturnMaxRiskAssumption`,
  `Papers.arxiv_2609_11749.ReturnMaxRiskAssumption.T_pos`,
  `Papers.arxiv_2609_11749.exists_neg_objP2`: Assumption 3 and Remark 8
  ruling out `x = 0` as a global minimizer of `(𝒫²)`.
* `Papers.arxiv_2609_11749.piSubproblem`, `Papers.arxiv_2609_11749.piPadded`: closed-form
  subproblem optimal portfolio `π(ω) = (T / H_ω) (D_ω)⁻¹ 𝔯_ω` and zero-padded portfolio `Π(ω)`.
* `Papers.arxiv_2609_11749.piSubproblem_mem_reducedFeasibleSetP2`,
  `Papers.arxiv_2609_11749.piSubproblem_isUniqueMin`: Proposition 7.
* `Papers.arxiv_2609_11749.piSubproblem_constraint_active`,
  `Papers.arxiv_2609_11749.piSubproblem_lagrange_multiplier`: Proposition 8.
* `Papers.arxiv_2609_11749.subproblemP2_equiv`,
  `Papers.arxiv_2609_11749.piPadded_isUniqueMin`: Lemma 5 and Remark 10.
* `Papers.arxiv_2609_11749.rhoP2`, `Papers.arxiv_2609_11749.local_support_indicator_P2`,
  `Papers.arxiv_2609_11749.local_off_support_obj_ge_P2`: Proposition 9.
* `Papers.arxiv_2609_11749.piPadded_isLocalMin_P2`,
  `Papers.arxiv_2609_11749.nonzero_localMin_eq_piPadded_support`: Proposition 10.

## Source correspondence

* Section 4 preamble, Section 4.1, and Section 4.2, lines 552–659 of
  `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11749

open Matrix Finset

section PrivateHelpers

private lemma objP2_eq {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (x : Fin N → ℝ) :
    objP2 D rC rHat γ β x =
      γ * matNorm D x - dotProduct (excessReturn rHat rC) x + β * l0Norm x := rfl

private lemma subproblemSharpeRatio_eq {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ)
    (rHat : Fin N → ℝ) (ω : Finset (Fin N)) :
    subproblemSharpeRatio D rC rHat ω =
      matNorm (submat ω D)⁻¹ (subvec ω (excessReturn rHat rC)) := rfl

end PrivateHelpers

section Assumption3AndNontriviality

/-- Risk-budget feasibility assumption: `FeasibilityAssumption` together with the variance-budget
lower bound `T > min_{i ∈ 𝕀_N} √(D[i,i]) β / (|𝔯[i]| - √(D[i,i]) γ)`. -/
@[expose] def ReturnMaxRiskAssumption {N : ℕ} [NeZero N] (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ)
    (rHat : Fin N → ℝ) (γ β T : ℝ) : Prop :=
  FeasibilityAssumption D rC rHat γ ∧
    Finset.inf' Finset.univ Finset.univ_nonempty
      (fun i : Fin N ↦ Real.sqrt (D i i) * β / (|excessReturn rHat rC i| - Real.sqrt (D i i) * γ)) <
      T

lemma returnMaxRiskAssumption_def {N : ℕ} [NeZero N] (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ)
    (rHat : Fin N → ℝ) (γ β T : ℝ) :
    ReturnMaxRiskAssumption D rC rHat γ β T ↔
      FeasibilityAssumption D rC rHat γ ∧
        Finset.inf' Finset.univ Finset.univ_nonempty
          (fun i : Fin N ↦
            Real.sqrt (D i i) * β / (|excessReturn rHat rC i| - Real.sqrt (D i i) * γ)) < T :=
  Iff.rfl

/-- Strict positivity of the variance budget `T` under `ReturnMaxRiskAssumption`, positive-definite
`D`, and `β > 0`. -/
lemma ReturnMaxRiskAssumption.T_pos {N : ℕ} [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.PosDef) {rC : ℝ} {rHat : Fin N → ℝ} {γ β T : ℝ} (hβ : 0 < β)
    (h : ReturnMaxRiskAssumption D rC rHat γ β T) : 0 < T := by
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin N ↦ Real.sqrt (D i i) * β / (|excessReturn rHat rC i| - Real.sqrt (D i i) * γ))
  have hsqrt : 0 < Real.sqrt (D i₀ i₀) := Real.sqrt_pos.mpr hD.diag_pos
  have hlt : γ * Real.sqrt (D i₀ i₀) < |excessReturn rHat rC i₀| :=
    h.1.gamma_mul_sqrt_lt hD i₀
  have hden : 0 < |excessReturn rHat rC i₀| - Real.sqrt (D i₀ i₀) * γ := by linarith
  have hpos : 0 < Real.sqrt (D i₀ i₀) * β / (|excessReturn rHat rC i₀| - Real.sqrt (D i₀ i₀) * γ) :=
    div_pos (mul_pos hsqrt hβ) hden
  linarith [h.2]

@[simp]
lemma objP2_zero {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ) (γ β : ℝ) :
    objP2 D rC rHat γ β 0 = 0 := by
  simp [objP2_eq]

/-- Existence of a feasible portfolio `x ∈ 𝒴` achieving strictly negative objective
`𝒢_β(x) < 0 = 𝒢_β(0)` under `ReturnMaxRiskAssumption`, positive-definite `D`, and `β > 0`. -/
theorem exists_neg_objP2 {N : ℕ} [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ β T : ℝ} (hβ : 0 < β)
    (h : ReturnMaxRiskAssumption D rC rHat γ β T) :
    ∃ x ∈ feasibleSetP2 D T, objP2 D rC rHat γ β x < 0 := by
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin N ↦ Real.sqrt (D i i) * β / (|excessReturn rHat rC i| - Real.sqrt (D i i) * γ))
  have hT : 0 < T := h.T_pos hD hβ
  have hsqrt : 0 < Real.sqrt (D i₀ i₀) := Real.sqrt_pos.mpr hD.diag_pos
  have hlt : γ * Real.sqrt (D i₀ i₀) < |excessReturn rHat rC i₀| :=
    h.1.gamma_mul_sqrt_lt hD i₀
  have hden : 0 < |excessReturn rHat rC i₀| - Real.sqrt (D i₀ i₀) * γ := by linarith
  let s : ℝ := if 0 ≤ excessReturn rHat rC i₀ then 1 else -1
  have hs_abs : |s| = 1 := by
    dsimp only [s]
    split_ifs <;> norm_num
  have hs_mul : s * excessReturn rHat rC i₀ = |excessReturn rHat rC i₀| := by
    dsimp only [s]
    split_ifs with hnonneg
    · rw [one_mul, abs_of_nonneg hnonneg]
    · push Not at hnonneg
      rw [neg_one_mul, abs_of_neg hnonneg]
  let c : ℝ := T * s / Real.sqrt (D i₀ i₀)
  have hc_ne : c ≠ 0 := by
    have hs_ne : s ≠ 0 := by
      intro hs0
      rw [hs0, abs_zero] at hs_abs
      norm_num at hs_abs
    exact div_ne_zero (mul_ne_zero hT.ne' hs_ne) hsqrt.ne'
  let x : Fin N → ℝ := Pi.single i₀ c
  have hx_smul : x = c • Pi.single i₀ 1 := by
    ext i
    classical
    simp [x, Pi.single_apply]
  have hnorm_x : matNorm D x = T := by
    rw [hx_smul, matNorm_smul, matNorm_single]
    have hc_abs : |c| = T / Real.sqrt (D i₀ i₀) := by
      dsimp only [c]
      rw [abs_div, abs_mul, abs_of_pos hT, hs_abs, mul_one, abs_of_pos hsqrt]
    rw [hc_abs, div_mul_cancel₀ _ hsqrt.ne']
  have hsupp_x : support x = {i₀} := by
    ext i
    classical
    simp only [mem_support_iff, x, Pi.single_apply, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      simp [hne] at hi
    · rintro rfl
      simpa using hc_ne
  have hl0_x : l0Norm x = 1 := by
    rw [l0Norm_def, hsupp_x, Finset.card_singleton, Nat.cast_one]
  have hdot_x : dotProduct (excessReturn rHat rC) x =
      T * |excessReturn rHat rC i₀| / Real.sqrt (D i₀ i₀) := by
    classical
    have hdot : dotProduct (excessReturn rHat rC) x = excessReturn rHat rC i₀ * c := by
      simp [x, dotProduct, Pi.single_apply]
    rw [hdot]
    dsimp only [c]
    calc
      excessReturn rHat rC i₀ * (T * s / Real.sqrt (D i₀ i₀))
        = T * (s * excessReturn rHat rC i₀) / Real.sqrt (D i₀ i₀) := by ring
      _ = T * |excessReturn rHat rC i₀| / Real.sqrt (D i₀ i₀) := by rw [hs_mul]
  refine ⟨x, ?_, ?_⟩
  · rw [mem_feasibleSetP2_iff, hnorm_x]
  · rw [objP2_eq, hnorm_x, hdot_x, hl0_x, mul_one]
    have hstrict : Real.sqrt (D i₀ i₀) * β /
        (|excessReturn rHat rC i₀| - Real.sqrt (D i₀ i₀) * γ) < T := by
      linarith [h.2]
    have hmul1 : Real.sqrt (D i₀ i₀) * β <
        T * (|excessReturn rHat rC i₀| - Real.sqrt (D i₀ i₀) * γ) :=
      (div_lt_iff₀ hden).mp hstrict
    have hid : Real.sqrt (D i₀ i₀) * (γ * T - T * |excessReturn rHat rC i₀| /
        Real.sqrt (D i₀ i₀) + β) =
        Real.sqrt (D i₀ i₀) * β - T * (|excessReturn rHat rC i₀| - Real.sqrt (D i₀ i₀) * γ) := by
      field_simp [hsqrt.ne']
      ring
    nlinarith

end Assumption3AndNontriviality

section SubproblemP2

variable {N : ℕ}

/-- Subproblem optimal portfolio `π(ω) := (T / H_ω) (D_ω)⁻¹ 𝔯_ω` on support `ω`. -/
@[expose] noncomputable def piSubproblem (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (T : ℝ) (ω : Finset (Fin N)) : Fin ω.card → ℝ :=
  (T / subproblemSharpeRatio D rC rHat ω) •
    ((submat ω D)⁻¹ *ᵥ subvec ω (excessReturn rHat rC))

lemma piSubproblem_def (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (T : ℝ) (ω : Finset (Fin N)) :
    piSubproblem D rC rHat T ω =
      (T / subproblemSharpeRatio D rC rHat ω) •
        ((submat ω D)⁻¹ *ᵥ subvec ω (excessReturn rHat rC)) := rfl

@[simp]
lemma piSubproblem_apply (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (T : ℝ) (ω : Finset (Fin N)) (k : Fin ω.card) :
    piSubproblem D rC rHat T ω k =
      (T / subproblemSharpeRatio D rC rHat ω) *
        ((submat ω D)⁻¹ *ᵥ subvec ω (excessReturn rHat rC)) k := rfl

/-- Zero-padded return-maximization subproblem optimal portfolio `Π(ω) := Z_ω(π(ω)) ∈ ℝ^N`. -/
@[expose] noncomputable def piPadded (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (T : ℝ) (ω : Finset (Fin N)) : Fin N → ℝ :=
  zeroPad ω (piSubproblem D rC rHat T ω)

lemma piPadded_def (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (T : ℝ) (ω : Finset (Fin N)) :
    piPadded D rC rHat T ω = zeroPad ω (piSubproblem D rC rHat T ω) := rfl

@[simp]
lemma subvec_piPadded (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (T : ℝ) (ω : Finset (Fin N)) :
    subvec ω (piPadded D rC rHat T ω) = piSubproblem D rC rHat T ω :=
  subvec_zeroPad ω _

lemma piPadded_mem_supportSubspace (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (T : ℝ) (ω : Finset (Fin N)) :
    piPadded D rC rHat T ω ∈ supportSubspace ω :=
  zeroPad_mem_supportSubspace ω _

lemma support_piPadded_subset (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (T : ℝ) (ω : Finset (Fin N)) :
    support (piPadded D rC rHat T ω) ⊆ ω :=
  support_zeroPad_subset ω _

private lemma matNorm_inv_mulVec_eq {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.PosDef)
    (v : Fin M → ℝ) :
    matNorm A (A⁻¹ *ᵥ v) = matNorm A⁻¹ v := by
  have : Invertible A := hA.isUnit.invertible
  rw [matNorm_def, matNorm_def, Matrix.mulVec_mulVec, mul_inv_of_invertible, one_mulVec,
    dotProduct_comm]

/-- Active variance-budget constraint `‖π(ω)‖_{D_ω} = T` for nonempty `ω`, `T > 0`,
positive-definite `D`, and `FeasibilityAssumption`. -/
theorem piSubproblem_constraint_active {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ T : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    {ω : Finset (Fin N)} (hω : ω.Nonempty) (hT : 0 < T) :
    matNorm (submat ω D) (piSubproblem D rC rHat T ω) = T := by
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  have hH : 0 < subproblemSharpeRatio D rC rHat ω :=
    lt_trans hfeas.gamma_pos (subproblemSharpeRatio_gt_gamma hD hfeas hω)
  rw [piSubproblem_def, matNorm_smul, abs_of_pos (div_pos hT hH),
    matNorm_inv_mulVec_eq hDω, ← subproblemSharpeRatio_eq, div_mul_cancel₀ _ hH.ne']

/-- Membership of `π(ω)` in the reduced variance-budget feasible set `𝒴_ω`. -/
theorem piSubproblem_mem_reducedFeasibleSetP2 {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ T : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    {ω : Finset (Fin N)} (hω : ω.Nonempty) (hT : 0 < T) :
    piSubproblem D rC rHat T ω ∈ reducedFeasibleSetP2 D T ω := by
  rw [mem_reducedFeasibleSetP2_iff, piSubproblem_constraint_active hD hfeas hω hT]

lemma piSubproblem_obj_eq {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ T : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    {ω : Finset (Fin N)} (hω : ω.Nonempty) (hT : 0 < T) :
    γ * matNorm (submat ω D) (piSubproblem D rC rHat T ω) -
      dotProduct (subvec ω (excessReturn rHat rC)) (piSubproblem D rC rHat T ω) =
      -(subproblemSharpeRatio D rC rHat ω - γ) * T := by
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  have hH : 0 < subproblemSharpeRatio D rC rHat ω :=
    lt_trans hfeas.gamma_pos (subproblemSharpeRatio_gt_gamma hD hfeas hω)
  have hact := piSubproblem_constraint_active hD hfeas hω hT
  have hdot : dotProduct (subvec ω (excessReturn rHat rC)) (piSubproblem D rC rHat T ω) =
      T * subproblemSharpeRatio D rC rHat ω := by
    rw [piSubproblem_def, dotProduct_smul, smul_eq_mul,
      ← matNorm_sq (posDef_inv hDω) (subvec ω (excessReturn rHat rC)), ← subproblemSharpeRatio_eq]
    field_simp [hH.ne']
  rw [hact, hdot]
  ring

/-- Unique optimality of `π(ω)` for `u ↦ γ ‖u‖_{D_ω} - 𝔯_ωᵀ u` over `𝒴_ω` for nonempty `ω`,
`T > 0`, positive-definite `D`, and `FeasibilityAssumption`. -/
theorem piSubproblem_isUniqueMin {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ T : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    {ω : Finset (Fin N)} (hω : ω.Nonempty) (hT : 0 < T)
    {u : Fin ω.card → ℝ} (hu : u ∈ reducedFeasibleSetP2 D T ω) :
    (γ * matNorm (submat ω D) (piSubproblem D rC rHat T ω) -
        dotProduct (subvec ω (excessReturn rHat rC)) (piSubproblem D rC rHat T ω) ≤
      γ * matNorm (submat ω D) u - dotProduct (subvec ω (excessReturn rHat rC)) u) ∧
    (γ * matNorm (submat ω D) (piSubproblem D rC rHat T ω) -
        dotProduct (subvec ω (excessReturn rHat rC)) (piSubproblem D rC rHat T ω) =
      γ * matNorm (submat ω D) u - dotProduct (subvec ω (excessReturn rHat rC)) u ↔
      u = piSubproblem D rC rHat T ω) := by
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  have : Invertible (submat ω D) := hDω.isUnit.invertible
  let Hω := subproblemSharpeRatio D rC rHat ω
  let rω := subvec ω (excessReturn rHat rC)
  have hHgt : γ < Hω := subproblemSharpeRatio_gt_gamma hD hfeas hω
  have hHpos : 0 < Hω := lt_trans hfeas.gamma_pos hHgt
  have hgap : 0 < Hω - γ := sub_pos.mpr hHgt
  have hval : γ * matNorm (submat ω D) (piSubproblem D rC rHat T ω) -
      dotProduct rω (piSubproblem D rC rHat T ω) = -(Hω - γ) * T :=
    piSubproblem_obj_eq hD hfeas hω hT
  have hcs : dotProduct rω u ≤ Hω * matNorm (submat ω D) u := by
    have h1 := (abs_le.mp (abs_dotProduct_le_matNorm_inv_mul_matNorm hDω rω u)).2
    simpa [Hω, subproblemSharpeRatio_eq] using h1
  have hu_le : matNorm (submat ω D) u ≤ T := mem_reducedFeasibleSetP2_iff.mp hu
  have hlow1 : -(Hω - γ) * T ≤ -(Hω - γ) * matNorm (submat ω D) u := by nlinarith
  have hlow2 : -(Hω - γ) * matNorm (submat ω D) u ≤
      γ * matNorm (submat ω D) u - dotProduct rω u := by linarith
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    dsimp only [Hω, rω] at hval hcs hlow1 hlow2
    have heq1 : -(Hω - γ) * T = -(Hω - γ) * matNorm (submat ω D) u := by linarith
    have hnorm_u : matNorm (submat ω D) u = T := by nlinarith
    have hdot_u : dotProduct rω u = Hω * T := by
      dsimp only [Hω, rω]
      rw [hnorm_u] at hcs hlow2
      nlinarith
    have hmul_pi : submat ω D *ᵥ piSubproblem D rC rHat T ω = (T / Hω) • rω := by
      rw [piSubproblem_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_inv_of_invertible,
        one_mulVec]
    have hcross : dotProduct u (submat ω D *ᵥ piSubproblem D rC rHat T ω) = T ^ 2 := by
      rw [hmul_pi, dotProduct_smul, smul_eq_mul, dotProduct_comm, hdot_u]
      field_simp [hHpos.ne']
    have hpi_quad : dotProduct (piSubproblem D rC rHat T ω)
        (submat ω D *ᵥ piSubproblem D rC rHat T ω) = T ^ 2 := by
      rw [← matNorm_sq hDω, piSubproblem_constraint_active hD hfeas hω hT]
    have hsq_diff : matNorm (submat ω D) (u - piSubproblem D rC rHat T ω) ^ 2 = 0 := by
      rw [matNorm_sq hDω, sub_eq_add_neg, dotProduct_mulVec_expand hDω, Matrix.mulVec_neg,
        neg_dotProduct, dotProduct_neg, dotProduct_neg, hcross, hpi_quad, ← matNorm_sq hDω,
        hnorm_u]
      ring
    have hnorm_zero : matNorm (submat ω D) (u - piSubproblem D rC rHat T ω) = 0 :=
      sq_eq_zero_iff.mp hsq_diff
    exact sub_eq_zero.mp ((matNorm_eq_zero_iff hDω _).mp hnorm_zero)
  · rintro rfl; rfl

/-- Strict positivity, KKT stationarity, complementary slackness, and Lagrangian saddle-point
inequalities at `π(ω)` with multiplier `μ* = H_ω - γ > 0`. -/
theorem piSubproblem_lagrange_multiplier {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ T : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    {ω : Finset (Fin N)} (hω : ω.Nonempty) (hT : 0 < T) :
    let μStar := subproblemSharpeRatio D rC rHat ω - γ
    let π := piSubproblem D rC rHat T ω
    0 < μStar ∧
      subvec ω (excessReturn rHat rC) =
        ((γ + μStar) / matNorm (submat ω D) π) • (submat ω D *ᵥ π) ∧
      μStar * (matNorm (submat ω D) π - T) = 0 ∧
      (∀ μ : ℝ, 0 ≤ μ →
        (γ * matNorm (submat ω D) π - dotProduct (subvec ω (excessReturn rHat rC)) π) +
            μ * (matNorm (submat ω D) π - T) ≤
          (γ * matNorm (submat ω D) π - dotProduct (subvec ω (excessReturn rHat rC)) π) +
            μStar * (matNorm (submat ω D) π - T)) ∧
      (∀ u : Fin ω.card → ℝ,
        (γ * matNorm (submat ω D) π - dotProduct (subvec ω (excessReturn rHat rC)) π) +
            μStar * (matNorm (submat ω D) π - T) ≤
          (γ * matNorm (submat ω D) u - dotProduct (subvec ω (excessReturn rHat rC)) u) +
            μStar * (matNorm (submat ω D) u - T)) := by
  dsimp only
  have hDω : (submat ω D).PosDef := posDef_submat hD ω
  have : Invertible (submat ω D) := hDω.isUnit.invertible
  let Hω := subproblemSharpeRatio D rC rHat ω
  let rω := subvec ω (excessReturn rHat rC)
  let π := piSubproblem D rC rHat T ω
  have hHgt : γ < Hω := subproblemSharpeRatio_gt_gamma hD hfeas hω
  have hHpos : 0 < Hω := lt_trans hfeas.gamma_pos hHgt
  have hact : matNorm (submat ω D) π = T := piSubproblem_constraint_active hD hfeas hω hT
  refine ⟨sub_pos.mpr hHgt, ?_, ?_, ?_, ?_⟩
  · have hmul_pi : submat ω D *ᵥ π = (T / Hω) • rω := by
      dsimp only [π]
      rw [piSubproblem_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_inv_of_invertible,
        one_mulVec]
    rw [hact, hmul_pi, smul_smul]
    have hcoeff : (γ + (Hω - γ)) / T * (T / Hω) = 1 := by
      field_simp [hT.ne', hHpos.ne']; ring
    rw [hcoeff, one_smul]
  · rw [hact, sub_self, mul_zero]
  · intro μ _; rw [hact, sub_self, mul_zero, mul_zero]
  · intro u
    rw [piSubproblem_obj_eq hD hfeas hω hT, hact, sub_self, mul_zero, add_zero]
    have hcs : dotProduct rω u ≤ Hω * matNorm (submat ω D) u := by
      have h1 := (abs_le.mp (abs_dotProduct_le_matNorm_inv_mul_matNorm hDω rω u)).2
      simpa [Hω, subproblemSharpeRatio_eq] using h1
    linarith

/-- Bijection induced by `zeroPad ω` between the reduced variance-budget set `𝒴_ω` and `𝒴 ∩ K_ω`.
-/
@[expose] noncomputable def subproblemP2_equiv (D : Matrix (Fin N) (Fin N) ℝ) (T : ℝ)
    (ω : Finset (Fin N)) :
    reducedFeasibleSetP2 D T ω ≃ (feasibleSetP2 D T ∩ supportSubspace ω : Set (Fin N → ℝ)) where
  toFun u :=
    ⟨zeroPad ω u.1,
      ⟨by rw [mem_feasibleSetP2_iff, matNorm_zeroPad]; exact mem_reducedFeasibleSetP2_iff.mp u.2,
        zeroPad_mem_supportSubspace ω u.1⟩⟩
  invFun x :=
    ⟨subvec ω x.1, by
      rw [mem_reducedFeasibleSetP2_iff,
        matNorm_submat_subvec (mem_supportSubspace_iff_support_subset.mp x.2.2)]
      exact mem_feasibleSetP2_iff.mp x.2.1⟩
  left_inv u := Subtype.ext (subvec_zeroPad ω u.1)
  right_inv x := Subtype.ext (zeroPad_subvec_eq_of_mem_supportSubspace x.2.2)

@[simp]
lemma subproblemP2_equiv_apply (D : Matrix (Fin N) (Fin N) ℝ) (T : ℝ) (ω : Finset (Fin N))
    (u : reducedFeasibleSetP2 D T ω) :
    (subproblemP2_equiv D T ω u : Fin N → ℝ) = zeroPad ω u.1 := rfl

@[simp]
lemma subproblemP2_equiv_symm_apply (D : Matrix (Fin N) (Fin N) ℝ) (T : ℝ) (ω : Finset (Fin N))
    (x : (feasibleSetP2 D T ∩ supportSubspace ω : Set (Fin N → ℝ))) :
    ((subproblemP2_equiv D T ω).symm x : Fin ω.card → ℝ) = subvec ω x.1 := rfl

lemma subproblemP2_equiv_obj (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ : ℝ) (ω : Finset (Fin N)) (u : Fin ω.card → ℝ) :
    γ * matNorm D (zeroPad ω u) - dotProduct (excessReturn rHat rC) (zeroPad ω u) =
      γ * matNorm (submat ω D) u - dotProduct (subvec ω (excessReturn rHat rC)) u := by
  rw [matNorm_zeroPad, dotProduct_subvec_zeroPad]

lemma piPadded_mem_feasibleSetP2_inter_supportSubspace {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.PosDef) {rC : ℝ} {rHat : Fin N → ℝ} {γ T : ℝ}
    (hfeas : FeasibilityAssumption D rC rHat γ) {ω : Finset (Fin N)} (hω : ω.Nonempty)
    (hT : 0 < T) :
    piPadded D rC rHat T ω ∈ feasibleSetP2 D T ∩ supportSubspace ω :=
  (subproblemP2_equiv D T ω
    ⟨piSubproblem D rC rHat T ω, piSubproblem_mem_reducedFeasibleSetP2 hD hfeas hω hT⟩).2

/-- Unique optimality of `Π(ω) = Z_ω(π(ω))` for `x ↦ γ ‖x‖_D - 𝔯ᵀ x` over `𝒴 ∩ K_ω` for
nonempty `ω`, `T > 0`, positive-definite `D`, and `FeasibilityAssumption`. -/
theorem piPadded_isUniqueMin {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ T : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    {ω : Finset (Fin N)} (hω : ω.Nonempty) (hT : 0 < T)
    {x : Fin N → ℝ} (hx : x ∈ feasibleSetP2 D T ∩ supportSubspace ω) :
    (γ * matNorm D (piPadded D rC rHat T ω) -
        dotProduct (excessReturn rHat rC) (piPadded D rC rHat T ω) ≤
      γ * matNorm D x - dotProduct (excessReturn rHat rC) x) ∧
    (γ * matNorm D (piPadded D rC rHat T ω) -
        dotProduct (excessReturn rHat rC) (piPadded D rC rHat T ω) =
      γ * matNorm D x - dotProduct (excessReturn rHat rC) x ↔
      x = piPadded D rC rHat T ω) := by
  have hx_eq : x = zeroPad ω (subvec ω x) :=
    (zeroPad_subvec_eq_of_mem_supportSubspace hx.2).symm
  have hu_mem : subvec ω x ∈ reducedFeasibleSetP2 D T ω := by
    rw [mem_reducedFeasibleSetP2_iff,
      matNorm_submat_subvec (mem_supportSubspace_iff_support_subset.mp hx.2)]
    exact mem_feasibleSetP2_iff.mp hx.1
  have hsub := piSubproblem_isUniqueMin hD hfeas hω hT hu_mem
  rw [piPadded_def, subproblemP2_equiv_obj]
  conv_lhs => rw [hx_eq, subproblemP2_equiv_obj]
  conv_rhs => rw [hx_eq, subproblemP2_equiv_obj]
  exact ⟨hsub.1, hsub.2.trans ⟨congrArg (zeroPad ω), fun h ↦ zeroPad_injective ω h⟩⟩

end SubproblemP2

section LocalMinimizersP2

/-- Support-preservation and penalty-domination radius `ρ > 0` at a nonzero portfolio `x̂`. -/
noncomputable def rhoP2 {N : ℕ} [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) (γ β : ℝ) (xHat : Fin N → ℝ) (hx : xHat ≠ 0) : ℝ :=
  min ((support xHat).inf' (support_nonempty_iff.mpr hx) (fun i ↦ |xHat i|))
    (β / (l1Norm (excessReturn rHat rC) + γ * Real.sqrt ((N : ℝ) * spectralNorm hD) + 1))

lemma rhoP2_pos {N : ℕ} [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β)
    (xHat : Fin N → ℝ) (hx : xHat ≠ 0) :
    0 < rhoP2 hD rC rHat γ β xHat hx := by
  rw [rhoP2, lt_min_iff]
  constructor
  · obtain ⟨i₀, hi₀, hmin⟩ :=
      Finset.exists_mem_eq_inf' (support_nonempty_iff.mpr hx) (fun i ↦ |xHat i|)
    rw [hmin]
    exact abs_pos.mpr (mem_support_iff.mp hi₀)
  · have hden :
        0 < l1Norm (excessReturn rHat rC) + γ * Real.sqrt ((N : ℝ) * spectralNorm hD) + 1 := by
      have h1 := l1Norm_nonneg (excessReturn rHat rC)
      have h2 := mul_nonneg hγ (Real.sqrt_nonneg ((N : ℝ) * spectralNorm hD))
      linarith
    exact div_pos hβ hden

/-- Within `‖y‖ < ρ`, perturbing `x̂` preserves all nonzero entries on `σ(x̂)` and decomposes
`‖x̂ + y‖₀ = ‖x̂‖₀ + ∑_{i ∉ σ(x̂)} φ(y[i])`. -/
theorem local_support_indicator_P2 {N : ℕ} [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) (γ β : ℝ) (xHat : Fin N → ℝ) (hx : xHat ≠ 0)
    {y : Fin N → ℝ} (hy : ‖y‖ < rhoP2 hD rC rHat γ β xHat hx) :
    l0Norm (xHat + y) = l0Norm xHat + ∑ i ∈ (support xHat)ᶜ, indicator (y i) := by
  have hy_inf : ‖y‖ < (support xHat).inf' (support_nonempty_iff.mpr hx) (fun i ↦ |xHat i|) :=
    lt_of_lt_of_le hy (min_le_left _ _)
  rw [l0Norm_eq_sum_indicator, l0Norm_eq_sum_indicator,
    ← Finset.sum_add_sum_compl (support xHat), ← Finset.sum_add_sum_compl (support xHat)]
  have hcompl0 : ∑ i ∈ (support xHat)ᶜ, indicator (xHat i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hxi : xHat i = 0 := by
      by_contra hne; exact Finset.mem_compl.mp hi (mem_support_iff.mpr hne)
    simp [hxi]
  rw [hcompl0, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : xHat i ≠ 0 := mem_support_iff.mp hi
    have hyi : |y i| ≤ ‖y‖ := by simpa using norm_le_pi_norm y i
    have hlt_abs : |y i| < |xHat i| :=
      lt_of_le_of_lt hyi (lt_of_lt_of_le hy_inf (Finset.inf'_le _ hi))
    have hsum_ne : xHat i + y i ≠ 0 := by
      intro hzero
      have heq : y i = -xHat i := eq_neg_of_add_eq_zero_right hzero
      rw [heq, abs_neg] at hlt_abs
      exact lt_irrefl _ hlt_abs
    rw [Pi.add_apply, indicator_of_ne_zero hsum_ne, indicator_of_ne_zero hxi]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : xHat i = 0 := by
      by_contra hne; exact Finset.mem_compl.mp hi (mem_support_iff.mpr hne)
    simp [hxi]

/-- Activating any entry outside `σ(x̂)` within `‖y‖ < ρ` cannot decrease `𝒢_β`, and strictly
increases `𝒢_β` whenever `σ(x̂)^c ≠ ∅`. -/
theorem local_off_support_obj_ge_P2 {N : ℕ} [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ}
    (hD : D.PosDef) (rC : ℝ) (rHat : Fin N → ℝ) {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 < β)
    (xHat : Fin N → ℝ) (hx : xHat ≠ 0) {y : Fin N → ℝ}
    (hy : ‖y‖ < rhoP2 hD rC rHat γ β xHat hx) (hy_off : y ∉ supportSubspace (support xHat)) :
    objP2 D rC rHat γ β xHat ≤ objP2 D rC rHat γ β (xHat + y) ∧
      ((support xHat)ᶜ.Nonempty → objP2 D rC rHat γ β xHat < objP2 D rC rHat γ β (xHat + y)) := by
  have hy_pen : ‖y‖ <
      β / (l1Norm (excessReturn rHat rC) + γ * Real.sqrt ((N : ℝ) * spectralNorm hD) + 1) :=
    lt_of_lt_of_le hy (min_le_right _ _)
  have hsupp := local_support_indicator_P2 hD rC rHat γ β xHat hx hy
  have hnorm_diff : -matNorm D y ≤ matNorm D (xHat + y) - matNorm D xHat := by
    have h1 := matNorm_add_le hD (xHat + y) (-y)
    rw [add_neg_cancel_right, matNorm_neg] at h1
    linarith
  have hnorm_y : matNorm D y ≤ Real.sqrt ((N : ℝ) * spectralNorm hD) * ‖y‖ := by
    have hsq1 := dotProduct_le_spectralNorm_mul_l2Sq hD y
    have hsq2 := l2Sq_le_card_mul_sq_norm y
    have hsp_nn : 0 ≤ spectralNorm hD := (spectralNorm_pos hD).le
    have hsq3 : dotProduct y (D *ᵥ y) ≤
        (Real.sqrt ((N : ℝ) * spectralNorm hD) * ‖y‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg N) hsp_nn)]
      nlinarith [sq_nonneg ‖y‖]
    calc
      matNorm D y = Real.sqrt (dotProduct y (D *ᵥ y)) := matNorm_def D y
      _ ≤ Real.sqrt ((Real.sqrt ((N : ℝ) * spectralNorm hD) * ‖y‖) ^ 2) :=
          Real.sqrt_le_sqrt hsq3
      _ = Real.sqrt ((N : ℝ) * spectralNorm hD) * ‖y‖ :=
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))
  have hdot_y : dotProduct (excessReturn rHat rC) y ≤ ‖y‖ * l1Norm (excessReturn rHat rC) := by
    rw [dotProduct_comm]
    exact (abs_le.mp (abs_dotProduct_le_norm_mul_l1Norm y (excessReturn rHat rC))).2
  have hpen_ge : 1 ≤ ∑ i ∈ (support xHat)ᶜ, indicator (y i) := by
    rw [mem_supportSubspace_iff] at hy_off
    push Not at hy_off
    obtain ⟨i₀, hi₀_not, hyi₀⟩ := hy_off
    calc
      (1 : ℝ) = indicator (y i₀) := (indicator_of_ne_zero hyi₀).symm
      _ ≤ ∑ i ∈ (support xHat)ᶜ, indicator (y i) :=
          Finset.single_le_sum (fun i _ ↦ indicator_nonneg (y i)) (Finset.mem_compl.mpr hi₀_not)
  let M := l1Norm (excessReturn rHat rC) + γ * Real.sqrt ((N : ℝ) * spectralNorm hD)
  have hden_pos : 0 < M + 1 := by
    have h1 := l1Norm_nonneg (excessReturn rHat rC)
    have h2 := mul_nonneg hγ (Real.sqrt_nonneg ((N : ℝ) * spectralNorm hD))
    dsimp only [M]; linarith
  have hstrict_pen : ‖y‖ * M < β := by
    have hmul : ‖y‖ * (M + 1) < β := (lt_div_iff₀ hden_pos).mp hy_pen
    nlinarith [norm_nonneg y]
  have hdiff_pos : 0 < objP2 D rC rHat γ β (xHat + y) - objP2 D rC rHat γ β xHat := by
    rw [objP2_eq, objP2_eq, hsupp, dotProduct_add]
    have hgam : -γ * (Real.sqrt ((N : ℝ) * spectralNorm hD) * ‖y‖) ≤
        γ * (matNorm D (xHat + y) - matNorm D xHat) := by nlinarith
    have hbeta : β ≤ β * ∑ i ∈ (support xHat)ᶜ, indicator (y i) := by nlinarith
    dsimp only [M] at hstrict_pen
    linarith
  exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- For any nonempty `ω ⊆ 𝕀_N`, `T > 0`, `β > 0`, and `FeasibilityAssumption`, `Π(ω)` is a
local minimizer of `(𝒫²)` with `1 ≤ |σ(Π(ω))|` and `σ(Π(ω)) ⊆ ω`. -/
theorem piPadded_isLocalMin_P2 {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ β T : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    (hβ : 0 < β) (hT : 0 < T) {ω : Finset (Fin N)} (hω : ω.Nonempty) :
    IsLocalMinOn (objP2 D rC rHat γ β) (feasibleSetP2 D T) (piPadded D rC rHat T ω) ∧
      1 ≤ (support (piPadded D rC rHat T ω)).card ∧
      support (piPadded D rC rHat T ω) ⊆ ω := by
  have : NeZero N := ⟨fun h ↦ by subst h; obtain ⟨i, _⟩ := hω; exact Fin.elim0 i⟩
  let xHat := piPadded D rC rHat T ω
  have hxHat_ne : xHat ≠ 0 := by
    intro hzero
    have hnorm : matNorm D xHat = T := by
      dsimp only [xHat]
      rw [piPadded_def, matNorm_zeroPad, piSubproblem_constraint_active hD hfeas hω hT]
    rw [hzero, matNorm_zero] at hnorm
    linarith
  have hcard : 1 ≤ (support xHat).card := Finset.one_le_card.mpr (support_nonempty_iff.mpr hxHat_ne)
  have hsub : support xHat ⊆ ω := support_piPadded_subset D rC rHat T ω
  refine ⟨?_, hcard, hsub⟩
  change ∀ᶠ z in nhdsWithin xHat (feasibleSetP2 D T),
    objP2 D rC rHat γ β xHat ≤ objP2 D rC rHat γ β z
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  let r := rhoP2 hD rC rHat γ β xHat hxHat_ne
  refine ⟨r, rhoP2_pos hD rC rHat hfeas.gamma_pos.le hβ xHat hxHat_ne, ?_⟩
  intro z hz_dist hz_feas
  let y := z - xHat
  have hy_norm : ‖y‖ < r := by simpa [y, dist_eq_norm] using hz_dist
  have hz_eq : z = xHat + y := (add_sub_cancel xHat z).symm
  rw [hz_eq]
  by_cases hy_off : y ∈ supportSubspace (support xHat)
  · have hy_ω : y ∈ supportSubspace ω :=
      mem_supportSubspace_iff_support_subset.mpr
        (Subset.trans (mem_supportSubspace_iff_support_subset.mp hy_off) hsub)
    have hx_ω : xHat ∈ supportSubspace ω := piPadded_mem_supportSubspace D rC rHat T ω
    have hxy_ω : xHat + y ∈ supportSubspace ω := fun i hi ↦ by simp [hx_ω i hi, hy_ω i hi]
    have hxy_feas : xHat + y ∈ feasibleSetP2 D T := by simpa [hz_eq] using hz_feas
    have hmin_cont := (piPadded_isUniqueMin hD hfeas hω hT ⟨hxy_feas, hxy_ω⟩).1
    have hl0_eq : l0Norm (xHat + y) = l0Norm xHat := by
      rw [local_support_indicator_P2 hD rC rHat γ β xHat hxHat_ne hy_norm]
      have hsum0 : ∑ i ∈ (support xHat)ᶜ, indicator (y i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hy_off i (Finset.mem_compl.mp hi), indicator_zero]
      rw [hsum0, add_zero]
    rw [objP2_eq, objP2_eq, hl0_eq]; linarith
  · exact (local_off_support_obj_ge_P2 hD rC rHat hfeas.gamma_pos.le hβ xHat hxHat_ne
      hy_norm hy_off).1

/-- Any nonzero local minimizer `x̂ ∈ 𝒴` of `(𝒫²)` satisfies `x̂ = Π(σ(x̂))`. -/
theorem nonzero_localMin_eq_piPadded_support {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ β T : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    (hβ : 0 < β) (hT : 0 < T) {xHat : Fin N → ℝ} (hx_feas : xHat ∈ feasibleSetP2 D T)
    (hx : xHat ≠ 0) (hloc : IsLocalMinOn (objP2 D rC rHat γ β) (feasibleSetP2 D T) xHat) :
    xHat = piPadded D rC rHat T (support xHat) := by
  by_contra hne
  let ω := support xHat
  have hω : ω.Nonempty := support_nonempty_iff.mpr hx
  let xStar := piPadded D rC rHat T ω
  have hx_mem : xHat ∈ feasibleSetP2 D T ∩ supportSubspace ω :=
    ⟨hx_feas, mem_supportSubspace_iff_support_subset.mpr Subset.rfl⟩
  have huniq := piPadded_isUniqueMin hD hfeas hω hT hx_mem
  have hstrict_f0 :
      γ * matNorm D xStar - dotProduct (excessReturn rHat rC) xStar <
        γ * matNorm D xHat - dotProduct (excessReturn rHat rC) xHat :=
    lt_of_le_of_ne huniq.1 fun heq ↦ hne (huniq.2.mp heq)
  change ∀ᶠ z in nhdsWithin xHat (feasibleSetP2 D T),
    objP2 D rC rHat γ β xHat ≤ objP2 D rC rHat γ β z at hloc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
  obtain ⟨δ, hδ_pos, hball⟩ := hloc
  let d := xStar - xHat
  let t : ℝ := min (1 / 2) (δ / (2 * (‖d‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by linarith [norm_nonneg d]))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
  let z : Fin N → ℝ := (1 - t) • xHat + t • xStar
  have hz_eq : z = xHat + t • d := by
    ext i; simp only [z, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hxStar_mem := piPadded_mem_feasibleSetP2_inter_supportSubspace hD hfeas hω hT
  have hnorm_z : matNorm D z ≤ (1 - t) * matNorm D xHat + t * matNorm D xStar := by
    calc
      matNorm D z ≤ matNorm D ((1 - t) • xHat) + matNorm D (t • xStar) := matNorm_add_le hD _ _
      _ = (1 - t) * matNorm D xHat + t * matNorm D xStar := by
          rw [matNorm_smul, matNorm_smul, abs_of_pos h1t_pos, abs_of_pos ht_pos]
  have hz_feas : z ∈ feasibleSetP2 D T := by
    rw [mem_feasibleSetP2_iff]
    nlinarith [mem_feasibleSetP2_iff.mp hx_feas, mem_feasibleSetP2_iff.mp hxStar_mem.1]
  have hz_dist : dist z xHat < δ := by
    rw [dist_eq_norm, hz_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ δ / (2 * (‖d‖ + 1)) := min_le_right _ _
    have hmul : t * (2 * (‖d‖ + 1)) ≤ δ :=
      (le_div_iff₀ (by linarith [norm_nonneg d])).mp ht_le
    nlinarith [norm_nonneg d]
  have hsupp_z : support z ⊆ support xHat := by
    intro i hi
    by_contra hi_not
    have hxi : xHat i = 0 := by by_contra h0; exact hi_not (mem_support_iff.mpr h0)
    have hxStari : xStar i = 0 := hxStar_mem.2 i hi_not
    exact mem_support_iff.mp hi (by simp [z, hxi, hxStari])
  have hl0_z : l0Norm z ≤ l0Norm xHat := by
    rw [l0Norm_def, l0Norm_def]; exact_mod_cast Finset.card_le_card hsupp_z
  have hf0_z :
      γ * matNorm D z - dotProduct (excessReturn rHat rC) z <
        γ * matNorm D xHat - dotProduct (excessReturn rHat rC) xHat := by
    have hdot_z : dotProduct (excessReturn rHat rC) z =
        (1 - t) * dotProduct (excessReturn rHat rC) xHat +
          t * dotProduct (excessReturn rHat rC) xStar := by
      simp only [z, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hgam_z : γ * matNorm D z ≤
        (1 - t) * (γ * matNorm D xHat) + t * (γ * matNorm D xStar) := by
      nlinarith [hfeas.gamma_pos]
    nlinarith
  have hobj_lt : objP2 D rC rHat γ β z < objP2 D rC rHat γ β xHat := by
    rw [objP2_eq, objP2_eq]; nlinarith
  have hobj_ge : objP2 D rC rHat γ β xHat ≤ objP2 D rC rHat γ β z := hball hz_dist hz_feas
  linarith

end LocalMinimizersP2

end Papers.arxiv_2609_11749
