module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Göbel, Matthew Jenssen, Marcus
   Michelen, Marcus Pappik, Will Perkins, Leon Schiller, "A simple proof of rapid mixing on
   random regular graphs beyond uniqueness", arXiv:2606.27545, https://arxiv.org/abs/2606.27545v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27545.DownwardClosedGlauber

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Discrete-Time Glauber Dynamics, Dirichlet Comparison, and Mixing Time

Discrete-time Glauber transition matrix $P_{\mathrm{GD}}$ on a downward-closed configuration family
$\mathcal{X} \subseteq \mathcal{P}(V)$, row-stochasticity, detailed balance, nonnegativity of the
$\ell^2(\mu)$ quadratic form $\langle f, P_{\mathrm{GD}} f \rangle_\mu \ge 0$, Dirichlet energy
comparison against the continuous-time generator $L$, spectral-gap comparison, primitivity, the
strict TV mixing time `strictMixingTime`, and mixing-time bounds.

## Main declarations

* `Papers.arxiv_2606_27545`: `glauberDiscreteOff`, `glauberDiscrete`,
  `isStochasticMatrix_glauberDiscrete`, `isReversibleMeasure_glauberDiscrete`,
  `isPrimitive_glauberDiscrete`, `l2Inner_mulVec_glauberDiscrete_nonneg`,
  `dirichletEnergy_glauberDiscrete_eq_sum`, `dirichletEnergy_glauberDiscrete_ge`,
  `spectralGap_glauberDiscrete_ge`, `spectralGap_glauberDiscrete_le_one`,
  `absSpectralGap_glauberDiscrete_eq_spectralGap`, `absSpectralGap_glauberDiscrete_ge`,
  `maxTvDist_glauberDiscrete_le`, `strictMixingTime`, `strictMixingTime_eq_sup'_sInf`,
  `mixingTime_le_strictMixingTime`, `strictMixingTime_quarter_glauberDiscrete_le`,
  `strictMixingTime_quarter_glauberDiscrete_le_of_posSemidef`,
  `mixingTime_quarter_glauberDiscrete_le`, `mixingTime_quarter_glauberDiscrete_le_of_posSemidef`.

## Source correspondence

`main.tex` (`arXiv:2606.27545v1`):
* Equation (1) (`eq:Glauber`): `glauberDiscrete`, `isStochasticMatrix_glauberDiscrete`,
  `isReversibleMeasure_glauberDiscrete`.
* Display after Theorem 1.2 and Equation (4) (`eq:gapcomp`):
  `dirichletEnergy_glauberDiscrete_eq_sum`, `dirichletEnergy_glauberDiscrete_ge`,
  `spectralGap_glauberDiscrete_ge`, `absSpectralGap_glauberDiscrete_eq_spectralGap`,
  `absSpectralGap_glauberDiscrete_ge`.
* Mixing-time definition (`T_{\mathrm{mix}}(P_{\mathrm{GD}})`) and mixing-time bound in the proof
  of Theorem 1.1: `strictMixingTime`, `strictMixingTime_eq_sup'_sInf`,
  `strictMixingTime_quarter_glauberDiscrete_le`,
  `strictMixingTime_quarter_glauberDiscrete_le_of_posSemidef`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2606_27545

/-! ### 1. Discrete-time Glauber transition matrix -/

section DiscreteGlauberDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Off-diagonal discrete-time Glauber transition probability from configuration $\sigma$ to
distinct configuration $\tau$ on `↥X`. -/
noncomputable def glauberDiscreteOff (X : Finset (Finset V)) (μ : Finset V → ℝ)
    (σ τ : ↥X) : ℝ :=
  ∑ v : V, if (v ∉ σ.1 ∧ insert v σ.1 = τ.1) ∨ (v ∈ σ.1 ∧ σ.1.erase v = τ.1) then
    (1 / (Fintype.card V : ℝ)) * (μ τ.1 / (μ σ.1 + μ τ.1)) else 0

lemma glauberDiscreteOff_def (X : Finset (Finset V)) (μ : Finset V → ℝ) (σ τ : ↥X) :
    glauberDiscreteOff X μ σ τ =
      ∑ v : V, if (v ∉ σ.1 ∧ insert v σ.1 = τ.1) ∨ (v ∈ σ.1 ∧ σ.1.erase v = τ.1) then
        (1 / (Fintype.card V : ℝ)) * (μ τ.1 / (μ σ.1 + μ τ.1)) else 0 := rfl

/-- Discrete-time Glauber dynamics transition matrix $P_{\mathrm{GD}}$ on `↥X`: for
$\sigma \ne \tau$ differing by a single vertex $v$, $P_{\mathrm{GD}}(\sigma, \tau) =
\frac{1}{|V|}\frac{\mu(\tau)}{\mu(\sigma) + \mu(\tau)}$; $0$ otherwise off the diagonal; and
$1 - \sum_{\rho \ne \sigma} P_{\mathrm{GD}}(\sigma, \rho)$ on the diagonal. -/
noncomputable def glauberDiscrete (X : Finset (Finset V)) (μ : Finset V → ℝ) : Matrix ↥X ↥X ℝ :=
  Matrix.of fun σ τ ↦
    if σ = τ then 1 - ∑ ρ ∈ Finset.univ.erase σ, glauberDiscreteOff X μ σ ρ
    else glauberDiscreteOff X μ σ τ

lemma glauberDiscrete_def (X : Finset (Finset V)) (μ : Finset V → ℝ) :
    glauberDiscrete X μ = Matrix.of fun σ τ ↦
      if σ = τ then 1 - ∑ ρ ∈ Finset.univ.erase σ, glauberDiscreteOff X μ σ ρ
      else glauberDiscreteOff X μ σ τ := rfl

@[simp, grind =]
lemma glauberDiscrete_apply (X : Finset (Finset V)) (μ : Finset V → ℝ) (σ τ : ↥X) :
    glauberDiscrete X μ σ τ =
      if σ = τ then 1 - ∑ ρ ∈ Finset.univ.erase σ, glauberDiscreteOff X μ σ ρ
      else glauberDiscreteOff X μ σ τ := rfl

private lemma glauberDiscreteOff_nonneg {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) (σ τ : ↥X) : 0 ≤ glauberDiscreteOff X μ σ τ := by
  refine sum_nonneg fun v _ ↦ ?_; split_ifs
  · exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
      (div_nonneg (hμ.nonneg _) (add_nonneg (hμ.nonneg _) (hμ.nonneg _)))
  · exact le_rfl

private lemma glauberDiscreteOff_eq_add_delete {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (σ τ : ↥X) :
    glauberDiscreteOff X μ σ τ =
      ∑ v : V,
        ((if v ∉ σ.1 ∧ insert v σ.1 = τ.1 then
            (1 / (Fintype.card V : ℝ)) * (μ τ.1 / (μ σ.1 + μ τ.1)) else 0) +
          (if v ∈ σ.1 ∧ σ.1.erase v = τ.1 then
            (1 / (Fintype.card V : ℝ)) * (μ τ.1 / (μ σ.1 + μ τ.1)) else 0)) := by
  rw [glauberDiscreteOff_def]; refine sum_congr rfl fun v _ ↦ ?_
  by_cases h1 : v ∉ σ.1 ∧ insert v σ.1 = τ.1 <;> by_cases h2 : v ∈ σ.1 ∧ σ.1.erase v = τ.1
  · exact absurd h2.1 h1.1
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

private lemma sum_erase_glauberDiscreteOff_mul {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (σ : ↥X) (w : Finset V → ℝ) :
    ∑ τ ∈ Finset.univ.erase σ, glauberDiscreteOff X μ σ τ * w τ.1 =
      ∑ v : V, (1 / (Fintype.card V : ℝ)) *
        ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
            (μ (insert v σ.1) / (μ σ.1 + μ (insert v σ.1))) * w (insert v σ.1) else 0) +
         (if v ∈ σ.1 then
            (μ (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v))) * w (σ.1.erase v) else 0)) := by
  have h1 : ∑ τ ∈ Finset.univ.erase σ, glauberDiscreteOff X μ σ τ * w τ.1 =
      ∑ τ ∈ Finset.univ.erase σ, ∑ v : V,
        ((if v ∉ σ.1 ∧ insert v σ.1 = τ.1 then
            (1 / (Fintype.card V : ℝ)) * ((μ τ.1 / (μ σ.1 + μ τ.1)) * w τ.1) else 0) +
          (if v ∈ σ.1 ∧ σ.1.erase v = τ.1 then
            (1 / (Fintype.card V : ℝ)) * ((μ τ.1 / (μ σ.1 + μ τ.1)) * w τ.1) else 0)) := by
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [glauberDiscreteOff_eq_add_delete σ τ, Finset.sum_mul]
    exact sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [h1, Finset.sum_comm]; refine sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_add_distrib, mul_add]; congr 1
  · by_cases hv : v ∉ σ.1 ∧ insert v σ.1 ∈ X
    · have hmem : (⟨insert v σ.1, hv.2⟩ : ↥X) ∈ Finset.univ.erase σ :=
        Finset.mem_erase.mpr
          ⟨fun h ↦ hv.1 (congrArg Subtype.val h ▸ Finset.mem_insert_self v _), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨insert v σ.1, hv.2⟩]
      · simp only [hv.1, hv.2, not_false_eq_true, true_and, ↓reduceIte]
      · intro τ _ hτ
        have hne : insert v σ.1 ≠ τ.1 := fun h ↦ hτ (Subtype.ext h.symm)
        simp [hne]
      · exact fun h ↦ absurd hmem h
    · rw [Finset.sum_eq_zero fun τ _ ↦ by
        split_ifs with h
        · exact absurd ⟨h.1, h.2 ▸ τ.2⟩ hv
        · rfl]
      simp [hv]
  · by_cases hv : v ∈ σ.1
    · have her : σ.1.erase v ∈ X := hX (Finset.erase_subset v σ.1) σ.2
      have hmem : (⟨σ.1.erase v, her⟩ : ↥X) ∈ Finset.univ.erase σ :=
        Finset.mem_erase.mpr ⟨fun h ↦ Finset.notMem_erase v σ.1
          ((congrArg (v ∈ ·) (congrArg Subtype.val h)).mpr hv), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨σ.1.erase v, her⟩]
      · simp [hv]
      · intro τ _ hτ
        have hne : σ.1.erase v ≠ τ.1 := fun h ↦ hτ (Subtype.ext h.symm)
        simp [hne]
      · exact fun h ↦ absurd hmem h
    · rw [Finset.sum_eq_zero fun τ _ ↦ by
        split_ifs with h
        · exact absurd h.1 hv
        · rfl]
      simp [hv]

private lemma sum_glauberDiscreteOff_eq {X : Finset (Finset V)} (μ : Finset V → ℝ)
    (hX : IsDownwardClosed X) (σ : ↥X) :
    ∑ τ ∈ Finset.univ.erase σ, glauberDiscreteOff X μ σ τ =
      ∑ v : V, (1 / (Fintype.card V : ℝ)) *
        ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then μ (insert v σ.1) / (μ σ.1 + μ (insert v σ.1))
            else 0) +
          (if v ∈ σ.1 then μ (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v)) else 0)) := by
  simpa only [mul_one] using sum_erase_glauberDiscreteOff_mul (μ := μ) hX σ (fun _ ↦ 1)

private lemma sum_glauberDiscreteOff_le_one {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (σ : ↥X) :
    ∑ τ ∈ Finset.univ.erase σ, glauberDiscreteOff X μ σ τ ≤ 1 := by
  rw [sum_glauberDiscreteOff_eq μ hX σ]
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
    have hterm (v : V) :
        (1 / (Fintype.card V : ℝ)) *
          ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then μ (insert v σ.1) / (μ σ.1 + μ (insert v σ.1))
              else 0) +
            (if v ∈ σ.1 then μ (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v)) else 0)) ≤
          1 / (Fintype.card V : ℝ) := by
      refine mul_le_of_le_one_right (div_nonneg zero_le_one hV_pos.le) ?_
      by_cases hv : v ∈ σ.1
      · simp only [hv, not_true_eq_false, false_and, ↓reduceIte, zero_add]
        exact div_le_one_of_le₀ (le_add_of_nonneg_left (hμ.nonneg _))
          (add_nonneg (hμ.nonneg _) (hμ.nonneg _))
      · simp only [hv, not_false_eq_true, true_and, ↓reduceIte, add_zero]
        split_ifs
        · exact div_le_one_of_le₀ (le_add_of_nonneg_left (hμ.nonneg _))
            (add_nonneg (hμ.nonneg _) (hμ.nonneg _))
        · exact zero_le_one
    calc ∑ v : V, (1 / (Fintype.card V : ℝ)) * _
        ≤ ∑ _v : V, (1 / (Fintype.card V : ℝ)) := sum_le_sum fun v _ ↦ hterm v
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hV_pos.ne']

/-- Exact diagonal entry formula for `glauberDiscrete` when `V` is nonempty. -/
lemma glauberDiscrete_apply_self {X : Finset (Finset V)} {μ : Finset V → ℝ} [Nonempty V]
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (σ : ↥X) :
    glauberDiscrete X μ σ σ =
      ∑ v : V, (1 / (Fintype.card V : ℝ)) *
        ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then μ σ.1 / (μ σ.1 + μ (insert v σ.1))
          else if v ∉ σ.1 then 1 else 0) +
         (if v ∈ σ.1 then μ σ.1 / (μ σ.1 + μ (σ.1.erase v)) else 0)) := by
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (1 : ℝ) = ∑ _v : V, (1 / (Fintype.card V : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hV_pos.ne']
  rw [glauberDiscrete_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    sum_glauberDiscreteOff_eq μ hX σ]
  conv_lhs => arg 1; rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun v _ ↦ ?_
  have hsub (a b : ℝ) : a - a * b = a * (1 - b) := by ring
  rw [hsub]; congr 1
  by_cases hv : v ∈ σ.1
  · have her : σ.1.erase v ∈ X := hX (Finset.erase_subset v σ.1) σ.2
    have hsum_pos : 0 < μ σ.1 + μ (σ.1.erase v) := add_pos (hμ.pos σ.2) (hμ.pos her)
    simp only [hv, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    field_simp [hsum_pos.ne']; ring
  · simp only [hv, not_false_eq_true, true_and, ↓reduceIte, add_zero]
    by_cases hins : insert v σ.1 ∈ X
    · have hsum_pos : 0 < μ σ.1 + μ (insert v σ.1) := add_pos (hμ.pos σ.2) (hμ.pos hins)
      simp only [hins, ↓reduceIte]; field_simp [hsum_pos.ne']; ring
    · simp [hins]

/-- `glauberDiscrete X μ` is a row-stochastic transition matrix on `↥X`. -/
theorem isStochasticMatrix_glauberDiscrete {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) :
    IsStochasticMatrix (glauberDiscrete X μ) := by
  refine ⟨fun σ τ ↦ ?_, fun σ ↦ ?_⟩
  · rw [glauberDiscrete_apply]; split_ifs
    · exact sub_nonneg.mpr (sum_glauberDiscreteOff_le_one hX hμ σ)
    · exact glauberDiscreteOff_nonneg hμ σ τ
  · rw [← Finset.add_sum_erase Finset.univ (fun τ ↦ glauberDiscrete X μ σ τ) (Finset.mem_univ σ),
      glauberDiscrete_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hoff : ∑ τ ∈ Finset.univ.erase σ, glauberDiscrete X μ σ τ =
        ∑ τ ∈ Finset.univ.erase σ, glauberDiscreteOff X μ σ τ :=
      sum_congr rfl fun τ hτ ↦ by simp [glauberDiscrete_apply, (Finset.ne_of_mem_erase hτ).symm]
    rw [hoff]; ring

/-- Detailed balance of `glauberDiscrete X μ` for $\mu$ on `↥X`. -/
theorem isReversibleMeasure_glauberDiscrete {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hμ : IsFullSupportOn X μ) :
    IsReversibleMeasure (glauberDiscrete X μ) (fun σ : ↥X ↦ μ σ.1) := by
  intro σ τ
  by_cases hστ : σ = τ
  · subst hστ; rfl
  · simp only [glauberDiscrete_apply, hστ, Ne.symm hστ, ↓reduceIte, glauberDiscreteOff_def,
      Finset.mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    have heqv : ((v ∉ σ.1 ∧ insert v σ.1 = τ.1) ∨ (v ∈ σ.1 ∧ σ.1.erase v = τ.1)) ↔
        ((v ∉ τ.1 ∧ insert v τ.1 = σ.1) ∨ (v ∈ τ.1 ∧ τ.1.erase v = σ.1)) := by
      constructor
      · rintro (⟨hv, heq⟩ | ⟨hv, heq⟩)
        · exact Or.inr ⟨heq ▸ Finset.mem_insert_self v _, by rw [← heq, Finset.erase_insert hv]⟩
        · exact Or.inl ⟨heq ▸ Finset.notMem_erase v _, by rw [← heq, Finset.insert_erase hv]⟩
      · rintro (⟨hv, heq⟩ | ⟨hv, heq⟩)
        · exact Or.inr ⟨heq ▸ Finset.mem_insert_self v _, by rw [← heq, Finset.erase_insert hv]⟩
        · exact Or.inl ⟨heq ▸ Finset.notMem_erase v _, by rw [← heq, Finset.insert_erase hv]⟩
    by_cases h1 : (v ∉ σ.1 ∧ insert v σ.1 = τ.1) ∨ (v ∈ σ.1 ∧ σ.1.erase v = τ.1)
    · have h2 := heqv.mp h1
      have hsum_pos : 0 < μ σ.1 + μ τ.1 := add_pos (hμ.pos σ.2) (hμ.pos τ.2)
      simp only [h1, h2, ↓reduceIte]
      rw [add_comm (μ τ.1) (μ σ.1)]; field_simp [hsum_pos.ne']
    · have h2 : ¬((v ∉ τ.1 ∧ insert v τ.1 = σ.1) ∨ (v ∈ τ.1 ∧ τ.1.erase v = σ.1)) :=
        fun h ↦ h1 (heqv.mpr h)
      simp [h1, h2]

end DiscreteGlauberDef

/-! ### 2. Positivity of the discrete Glauber quadratic form -/

section PositiveSemidefinite

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma l2Inner_mulVec_glauberDiscrete_nonneg_aux {X : Finset (Finset V)} {μ : Finset V → ℝ}
    [Nonempty V] (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (f : Finset V → ℝ) :
    0 ≤ l2Inner (fun σ : ↥X ↦ μ σ.1) (fun σ : ↥X ↦ f σ.1)
      (glauberDiscrete X μ *ᵥ (fun σ : ↥X ↦ f σ.1)) := by
  have hmulVec (σ : ↥X) : (glauberDiscrete X μ *ᵥ (fun τ : ↥X ↦ f τ.1)) σ =
      ∑ v : V, (1 / (Fintype.card V : ℝ)) *
        ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
            (μ σ.1 * f σ.1 + μ (insert v σ.1) * f (insert v σ.1)) / (μ σ.1 + μ (insert v σ.1))
          else if v ∉ σ.1 then f σ.1 else 0) +
         (if v ∈ σ.1 then
            (μ σ.1 * f σ.1 + μ (σ.1.erase v) * f (σ.1.erase v)) / (μ σ.1 + μ (σ.1.erase v))
          else 0)) := by
    rw [Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ (fun τ ↦ glauberDiscrete X μ σ τ * f τ.1)
        (Finset.mem_univ σ),
      glauberDiscrete_apply_self hX hμ σ, Finset.sum_mul]
    have hoff : ∑ τ ∈ Finset.univ.erase σ, glauberDiscrete X μ σ τ * f τ.1 =
        ∑ v : V, (1 / (Fintype.card V : ℝ)) *
          ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
              μ (insert v σ.1) * f (insert v σ.1) / (μ σ.1 + μ (insert v σ.1)) else 0) +
            (if v ∈ σ.1 then
              μ (σ.1.erase v) * f (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v)) else 0)) := by
      have h1 : ∑ τ ∈ Finset.univ.erase σ, glauberDiscrete X μ σ τ * f τ.1 =
          ∑ τ ∈ Finset.univ.erase σ, glauberDiscreteOff X μ σ τ * f τ.1 :=
        sum_congr rfl fun τ hτ ↦ by
          rw [glauberDiscrete_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hτ)]
      rw [h1, sum_erase_glauberDiscreteOff_mul hX σ f]
      refine sum_congr rfl fun v _ ↦ ?_
      congr 1; congr 1 <;> split_ifs <;> ring
    rw [hoff, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    have hmul_f : (1 / (Fintype.card V : ℝ)) *
          ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then μ σ.1 / (μ σ.1 + μ (insert v σ.1))
            else if v ∉ σ.1 then 1 else 0) +
           (if v ∈ σ.1 then μ σ.1 / (μ σ.1 + μ (σ.1.erase v)) else 0)) * f σ.1 +
        (1 / (Fintype.card V : ℝ)) *
          ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
              μ (insert v σ.1) * f (insert v σ.1) / (μ σ.1 + μ (insert v σ.1)) else 0) +
            (if v ∈ σ.1 then
              μ (σ.1.erase v) * f (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v)) else 0)) =
        (1 / (Fintype.card V : ℝ)) *
          (((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then μ σ.1 / (μ σ.1 + μ (insert v σ.1))
              else if v ∉ σ.1 then 1 else 0) +
             (if v ∈ σ.1 then μ σ.1 / (μ σ.1 + μ (σ.1.erase v)) else 0)) * f σ.1 +
           ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
              μ (insert v σ.1) * f (insert v σ.1) / (μ σ.1 + μ (insert v σ.1)) else 0) +
            (if v ∈ σ.1 then
              μ (σ.1.erase v) * f (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v)) else 0))) := by ring
    rw [hmul_f]; congr 1
    by_cases hv : v ∈ σ.1
    · simp only [hv, not_true_eq_false, false_and, ↓reduceIte, zero_add]; ring
    · by_cases hins : insert v σ.1 ∈ X
      · simp only [hv, not_false_eq_true, hins, and_self, ↓reduceIte, add_zero]; ring
      · simp only [hv, hins, not_false_eq_true, and_false, ↓reduceIte, add_zero]; ring
  rw [l2Inner_def]
  simp_rw [hmulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_nonneg fun v _ ↦ ?_
  have hpull : ∑ σ : ↥X, μ σ.1 * (f σ.1 * ((1 / (Fintype.card V : ℝ)) *
      ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
          (μ σ.1 * f σ.1 + μ (insert v σ.1) * f (insert v σ.1)) / (μ σ.1 + μ (insert v σ.1))
        else if v ∉ σ.1 then f σ.1 else 0) +
       (if v ∈ σ.1 then
          (μ σ.1 * f σ.1 + μ (σ.1.erase v) * f (σ.1.erase v)) / (μ σ.1 + μ (σ.1.erase v))
        else 0)))) =
      (1 / (Fintype.card V : ℝ)) * ∑ σ : ↥X, μ σ.1 * (f σ.1 *
      ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
          (μ σ.1 * f σ.1 + μ (insert v σ.1) * f (insert v σ.1)) / (μ σ.1 + μ (insert v σ.1))
        else if v ∉ σ.1 then f σ.1 else 0) +
       (if v ∈ σ.1 then
          (μ σ.1 * f σ.1 + μ (σ.1.erase v) * f (σ.1.erase v)) / (μ σ.1 + μ (σ.1.erase v))
        else 0))) := by
    rw [Finset.mul_sum]; refine sum_congr rfl fun σ _ ↦ by ring
  rw [hpull]
  refine mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) ?_
  have hcoe : ∑ σ : ↥X, μ σ.1 * (f σ.1 *
      ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
          (μ σ.1 * f σ.1 + μ (insert v σ.1) * f (insert v σ.1)) / (μ σ.1 + μ (insert v σ.1))
        else if v ∉ σ.1 then f σ.1 else 0) +
       (if v ∈ σ.1 then
          (μ σ.1 * f σ.1 + μ (σ.1.erase v) * f (σ.1.erase v)) / (μ σ.1 + μ (σ.1.erase v))
        else 0))) =
      ∑ σ ∈ X, μ σ * (f σ *
      ((if v ∉ σ ∧ insert v σ ∈ X then
          (μ σ * f σ + μ (insert v σ) * f (insert v σ)) / (μ σ + μ (insert v σ))
        else if v ∉ σ then f σ else 0) +
       (if v ∈ σ then (μ σ * f σ + μ (σ.erase v) * f (σ.erase v)) / (μ σ + μ (σ.erase v))
        else 0))) :=
    Finset.sum_coe_sort X (fun σ : Finset V ↦ μ σ * (f σ *
      ((if v ∉ σ ∧ insert v σ ∈ X then
          (μ σ * f σ + μ (insert v σ) * f (insert v σ)) / (μ σ + μ (insert v σ))
        else if v ∉ σ then f σ else 0) +
       (if v ∈ σ then (μ σ * f σ + μ (σ.erase v) * f (σ.erase v)) / (μ σ + μ (σ.erase v))
        else 0))))
  rw [hcoe]
  have hsplit : ∑ σ ∈ X, μ σ * (f σ *
      ((if v ∉ σ ∧ insert v σ ∈ X then
          (μ σ * f σ + μ (insert v σ) * f (insert v σ)) / (μ σ + μ (insert v σ))
        else if v ∉ σ then f σ else 0) +
       (if v ∈ σ then (μ σ * f σ + μ (σ.erase v) * f (σ.erase v)) / (μ σ + μ (σ.erase v))
        else 0))) =
      ∑ σ ∈ X.filter (v ∉ ·),
        (if insert v σ ∈ X then
          (μ σ * f σ + μ (insert v σ) * f (insert v σ)) ^ 2 / (μ σ + μ (insert v σ))
        else μ σ * f σ ^ 2) := by
    have hsep : ∑ σ ∈ X, μ σ * (f σ *
        ((if v ∉ σ ∧ insert v σ ∈ X then
            (μ σ * f σ + μ (insert v σ) * f (insert v σ)) / (μ σ + μ (insert v σ))
          else if v ∉ σ then f σ else 0) +
         (if v ∈ σ then (μ σ * f σ + μ (σ.erase v) * f (σ.erase v)) / (μ σ + μ (σ.erase v))
          else 0))) =
        (∑ σ ∈ X.filter (v ∉ ·), μ σ * (f σ *
          if insert v σ ∈ X then
            (μ σ * f σ + μ (insert v σ) * f (insert v σ)) / (μ σ + μ (insert v σ))
          else f σ)) +
        ∑ σ ∈ X.filter (v ∈ ·), μ σ * (f σ *
          ((μ σ * f σ + μ (σ.erase v) * f (σ.erase v)) / (μ σ + μ (σ.erase v)))) := by
      rw [← Finset.sum_filter_add_sum_filter_not X (v ∉ ·)]
      congr 1
      · refine sum_congr rfl fun σ hσ ↦ ?_
        have hv : v ∉ σ := (Finset.mem_filter.mp hσ).2
        simp only [hv, not_false_eq_true, true_and, ↓reduceIte, add_zero]
      · refine sum_congr (by ext σ; simp) fun σ hσ ↦ ?_
        have hv : v ∈ σ := (Finset.mem_filter.mp hσ).2
        simp only [hv, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    have hbij : ∑ σ ∈ X.filter (v ∈ ·), μ σ * (f σ *
          ((μ σ * f σ + μ (σ.erase v) * f (σ.erase v)) / (μ σ + μ (σ.erase v)))) =
        ∑ τ ∈ X.filter (fun τ ↦ v ∉ τ ∧ insert v τ ∈ X),
          μ (insert v τ) * (f (insert v τ) *
            ((μ (insert v τ) * f (insert v τ) + μ τ * f τ) / (μ (insert v τ) + μ τ))) := by
      symm
      refine Finset.sum_bij (fun τ _ ↦ insert v τ)
        (fun τ hτ ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).2.2, Finset.mem_insert_self v τ⟩)
        (fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ by
          have h := congrArg (fun s ↦ Finset.erase s v) heq
          simpa [Finset.erase_insert (Finset.mem_filter.mp hτ₁).2.1,
            Finset.erase_insert (Finset.mem_filter.mp hτ₂).2.1] using h)
        (fun σ hσ ↦ by
          obtain ⟨hσX, hvσ⟩ := Finset.mem_filter.mp hσ
          exact ⟨σ.erase v, Finset.mem_filter.mpr ⟨hX (Finset.erase_subset v σ) hσX,
            Finset.notMem_erase v σ, by simpa [Finset.insert_erase hvσ] using hσX⟩,
            Finset.insert_erase hvσ⟩)
        (fun τ hτ ↦ by
          have hvτ : v ∉ τ := (Finset.mem_filter.mp hτ).2.1
          simp [Finset.erase_insert hvτ])
    rw [hsep, hbij]
    have hp := Finset.sum_filter_add_sum_filter_not (X.filter (v ∉ ·)) (fun σ ↦ insert v σ ∈ X)
      (fun σ ↦ μ σ * (f σ * if insert v σ ∈ X then
        (μ σ * f σ + μ (insert v σ) * f (insert v σ)) / (μ σ + μ (insert v σ)) else f σ))
    have hp2 := Finset.sum_filter_add_sum_filter_not (X.filter (v ∉ ·)) (fun σ ↦ insert v σ ∈ X)
      (fun σ ↦ if insert v σ ∈ X then
        (μ σ * f σ + μ (insert v σ) * f (insert v σ)) ^ 2 / (μ σ + μ (insert v σ))
      else μ σ * f σ ^ 2)
    simp only [Finset.filter_filter] at hp hp2
    rw [← hp, ← hp2]
    have hpart_in :
        (∑ σ ∈ X.filter (fun σ ↦ v ∉ σ ∧ insert v σ ∈ X),
          μ σ * (f σ * if insert v σ ∈ X then
            (μ σ * f σ + μ (insert v σ) * f (insert v σ)) / (μ σ + μ (insert v σ)) else f σ)) +
        (∑ τ ∈ X.filter (fun τ ↦ v ∉ τ ∧ insert v τ ∈ X),
          μ (insert v τ) * (f (insert v τ) *
            ((μ (insert v τ) * f (insert v τ) + μ τ * f τ) / (μ (insert v τ) + μ τ)))) =
        ∑ σ ∈ X.filter (fun σ ↦ v ∉ σ ∧ insert v σ ∈ X),
          if insert v σ ∈ X then
            (μ σ * f σ + μ (insert v σ) * f (insert v σ)) ^ 2 / (μ σ + μ (insert v σ))
          else μ σ * f σ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun σ hσ ↦ ?_
      obtain ⟨hσX, _, hins⟩ := Finset.mem_filter.mp hσ
      have hpos : 0 < μ σ + μ (insert v σ) := add_pos (hμ.pos hσX) (hμ.pos hins)
      simp only [hins, ↓reduceIte]
      rw [add_comm (μ (insert v σ)) (μ σ)]
      field_simp [hpos.ne']; ring
    have hpart_out :
        ∑ σ ∈ X.filter (fun σ ↦ v ∉ σ ∧ insert v σ ∉ X),
          μ σ * (f σ * if insert v σ ∈ X then
            (μ σ * f σ + μ (insert v σ) * f (insert v σ)) / (μ σ + μ (insert v σ)) else f σ) =
        ∑ σ ∈ X.filter (fun σ ↦ v ∉ σ ∧ insert v σ ∉ X),
          if insert v σ ∈ X then
            (μ σ * f σ + μ (insert v σ) * f (insert v σ)) ^ 2 / (μ σ + μ (insert v σ))
          else μ σ * f σ ^ 2 := by
      refine sum_congr rfl fun σ hσ ↦ ?_
      have hnot : insert v σ ∉ X := (Finset.mem_filter.mp hσ).2.2
      simp only [hnot, ↓reduceIte]; ring
    linarith
  rw [hsplit]
  refine sum_nonneg fun σ _ ↦ ?_
  split_ifs
  · exact div_nonneg (sq_nonneg _) (add_nonneg (hμ.nonneg σ) (hμ.nonneg _))
  · exact mul_nonneg (hμ.nonneg σ) (sq_nonneg _)

/-- Positive semidefiniteness of `glauberDiscrete X μ` in $\ell^2(\mu)$:
$\langle g, P_{\mathrm{GD}} g \rangle_\mu \ge 0$ for all $g : \mathcal{X} \to \mathbb{R}$. -/
theorem l2Inner_mulVec_glauberDiscrete_nonneg {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (g : ↥X → ℝ) :
    0 ≤ l2Inner (fun σ : ↥X ↦ μ σ.1) g (glauberDiscrete X μ *ᵥ g) := by
  by_cases hV : Nonempty V
  · let f : Finset V → ℝ := fun σ ↦ if h : σ ∈ X then g ⟨σ, h⟩ else 0
    have hres : (fun σ : ↥X ↦ f σ.1) = g := by ext σ; simp [f, σ.2]
    simpa only [hres] using l2Inner_mulVec_glauberDiscrete_nonneg_aux hX hμ f
  · have hE := not_nonempty_iff.mp hV
    have hP1 : glauberDiscrete X μ = 1 := by
      ext σ τ
      have hst : σ = τ := Subtype.ext (Finset.eq_empty_of_isEmpty σ.1 ▸
        Finset.eq_empty_of_isEmpty τ.1 ▸ rfl)
      subst hst
      simp [glauberDiscrete_apply, glauberDiscreteOff_def]
    rw [hP1, Matrix.one_mulVec, l2Inner_def]
    exact sum_nonneg fun σ _ ↦ mul_nonneg (hμ.nonneg σ.1) (mul_self_nonneg (g σ))

end PositiveSemidefinite

/-! ### 3. Dirichlet energy comparison and spectral-gap comparison -/

section Comparison

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma nonempty_of_nontrivial_finset_subtype {X : Finset (Finset V)} [Nontrivial ↥X] :
    Nonempty V := by
  by_contra h
  have hE := not_nonempty_iff.mp h
  have hsub : Subsingleton ↥X :=
    ⟨fun σ τ ↦ Subtype.ext (Finset.eq_empty_of_isEmpty σ.1 ▸
      Finset.eq_empty_of_isEmpty τ.1 ▸ rfl)⟩
  exact false_of_nontrivial_of_subsingleton ↥X

/-- Exact Dirichlet energy formula for `glauberDiscrete X μ`:
$\mathcal{E}_{P_{\mathrm{GD}},\mu}(f) = \frac{1}{|V|} \sum_{v \in V}
\mathbb{E}_\mu\!\left[\frac{r_v(\sigma)}{1 + r_v(\sigma)} (D_v^+ f(\sigma))^2\right]$. -/
theorem dirichletEnergy_glauberDiscrete_eq_sum {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (f : Finset V → ℝ) :
    (glauberDiscrete X μ).dirichletEnergy (fun σ : ↥X ↦ μ σ.1) (fun σ : ↥X ↦ f σ.1) =
      (1 / (Fintype.card V : ℝ)) * ∑ v : V,
        expectMu X μ (fun σ ↦
          (birthRate X μ v σ / (1 + birthRate X μ v σ)) * diffPlus v f σ ^ 2) := by
  have hP := isStochasticMatrix_glauberDiscrete hX hμ
  have hrev := isReversibleMeasure_glauberDiscrete hμ
  rw [Matrix.dirichletEnergy_eq_half_sum_sq_sub hP (hrev.isStationaryMeasure hP)]
  have hsub : ∑ σ : ↥X, ∑ τ : ↥X, μ σ.1 * glauberDiscrete X μ σ τ * (f σ.1 - f τ.1) ^ 2 =
      ∑ σ : ↥X, ∑ τ ∈ Finset.univ.erase σ,
        μ σ.1 * glauberDiscreteOff X μ σ τ * (f σ.1 - f τ.1) ^ 2 := by
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ
      (fun τ ↦ μ σ.1 * glauberDiscrete X μ σ τ * (f σ.1 - f τ.1) ^ 2) (Finset.mem_univ σ),
      sub_self, zero_pow two_ne_zero, mul_zero, zero_add]
    exact sum_congr rfl fun τ hτ ↦ by
      rw [glauberDiscrete_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hτ)]
  rw [hsub]
  have hexp : ∑ σ : ↥X, ∑ τ ∈ Finset.univ.erase σ,
        μ σ.1 * glauberDiscreteOff X μ σ τ * (f σ.1 - f τ.1) ^ 2 =
      2 * (1 / (Fintype.card V : ℝ)) * ∑ v : V,
        expectMu X μ (fun σ ↦
          (birthRate X μ v σ / (1 + birthRate X μ v σ)) * diffPlus v f σ ^ 2) := by
    have hstep1 : ∑ σ : ↥X, ∑ τ ∈ Finset.univ.erase σ,
          μ σ.1 * glauberDiscreteOff X μ σ τ * (f σ.1 - f τ.1) ^ 2 =
        ∑ σ : ↥X, ∑ v : V, (1 / (Fintype.card V : ℝ)) *
          ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
              μ σ.1 * (μ (insert v σ.1) / (μ σ.1 + μ (insert v σ.1))) *
                (f σ.1 - f (insert v σ.1)) ^ 2 else 0) +
            (if v ∈ σ.1 then
              μ σ.1 * (μ (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v))) *
                (f σ.1 - f (σ.1.erase v)) ^ 2 else 0)) := by
      refine sum_congr rfl fun σ _ ↦ ?_
      have hre : ∑ τ ∈ Finset.univ.erase σ,
            μ σ.1 * glauberDiscreteOff X μ σ τ * (f σ.1 - f τ.1) ^ 2 =
          ∑ τ ∈ Finset.univ.erase σ,
            glauberDiscreteOff X μ σ τ * (μ σ.1 * (f σ.1 - f τ.1) ^ 2) :=
        sum_congr rfl fun _ _ ↦ by ring
      rw [hre, sum_erase_glauberDiscreteOff_mul hX σ (fun τ ↦ μ σ.1 * (f σ.1 - f τ) ^ 2)]
      refine sum_congr rfl fun v _ ↦ by
        congr 1; congr 1 <;> split_ifs <;> ring
    rw [hstep1, Finset.sum_comm]
    have hfactor : ∑ v : V, ∑ σ : ↥X, (1 / (Fintype.card V : ℝ)) *
          ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
              μ σ.1 * (μ (insert v σ.1) / (μ σ.1 + μ (insert v σ.1))) *
                (f σ.1 - f (insert v σ.1)) ^ 2 else 0) +
            (if v ∈ σ.1 then
              μ σ.1 * (μ (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v))) *
                (f σ.1 - f (σ.1.erase v)) ^ 2 else 0)) =
        (1 / (Fintype.card V : ℝ)) * ∑ v : V, ∑ σ : ↥X,
          ((if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
              μ σ.1 * (μ (insert v σ.1) / (μ σ.1 + μ (insert v σ.1))) *
                (f σ.1 - f (insert v σ.1)) ^ 2 else 0) +
            (if v ∈ σ.1 then
              μ σ.1 * (μ (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v))) *
                (f σ.1 - f (σ.1.erase v)) ^ 2 else 0)) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun v _ ↦ (Finset.mul_sum ..).symm
    have hcomm : 2 * (1 / (Fintype.card V : ℝ)) * ∑ v : V, expectMu X μ (fun σ ↦
          (birthRate X μ v σ / (1 + birthRate X μ v σ)) * diffPlus v f σ ^ 2) =
        (1 / (Fintype.card V : ℝ)) * (2 * ∑ v : V, expectMu X μ (fun σ ↦
          (birthRate X μ v σ / (1 + birthRate X μ v σ)) * diffPlus v f σ ^ 2)) := by ring
    rw [hfactor, hcomm]; congr 1
    have htwo : 2 * ∑ v : V, expectMu X μ (fun σ ↦
          (birthRate X μ v σ / (1 + birthRate X μ v σ)) * diffPlus v f σ ^ 2) =
        ∑ v : V, (2 * expectMu X μ (fun σ ↦
          (birthRate X μ v σ / (1 + birthRate X μ v σ)) * diffPlus v f σ ^ 2)) :=
      Finset.mul_sum Finset.univ _ 2
    rw [htwo]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_add_distrib, expectMu_def]
    have hcoe1 : ∑ σ : ↥X, (if v ∉ σ.1 ∧ insert v σ.1 ∈ X then
          μ σ.1 * (μ (insert v σ.1) / (μ σ.1 + μ (insert v σ.1))) * (f σ.1 - f (insert v σ.1)) ^ 2
        else 0) =
        ∑ σ ∈ X, (if v ∉ σ ∧ insert v σ ∈ X then
          μ σ * (μ (insert v σ) / (μ σ + μ (insert v σ))) * (f σ - f (insert v σ)) ^ 2
        else 0) :=
      Finset.sum_coe_sort X (fun σ : Finset V ↦ if v ∉ σ ∧ insert v σ ∈ X then
        μ σ * (μ (insert v σ) / (μ σ + μ (insert v σ))) * (f σ - f (insert v σ)) ^ 2 else 0)
    have hcoe2 : ∑ σ : ↥X, (if v ∈ σ.1 then
          μ σ.1 * (μ (σ.1.erase v) / (μ σ.1 + μ (σ.1.erase v))) * (f σ.1 - f (σ.1.erase v)) ^ 2
        else 0) =
        ∑ σ ∈ X, (if v ∈ σ then
          μ σ * (μ (σ.erase v) / (μ σ + μ (σ.erase v))) * (f σ - f (σ.erase v)) ^ 2
        else 0) :=
      Finset.sum_coe_sort X (fun σ : Finset V ↦ if v ∈ σ then
        μ σ * (μ (σ.erase v) / (μ σ + μ (σ.erase v))) * (f σ - f (σ.erase v)) ^ 2 else 0)
    rw [hcoe1, hcoe2]
    have hleft :
        ∑ σ ∈ X, (if v ∉ σ ∧ insert v σ ∈ X then
            μ σ * (μ (insert v σ) / (μ σ + μ (insert v σ))) * (f σ - f (insert v σ)) ^ 2 else 0) =
          ∑ σ ∈ X, μ σ * ((birthRate X μ v σ / (1 + birthRate X μ v σ)) * diffPlus v f σ ^ 2) := by
      refine sum_congr rfl fun σ hσ ↦ ?_
      by_cases hv : v ∉ σ ∧ insert v σ ∈ X
      · have hμσ : 0 < μ σ := hμ.pos hσ
        have hμins : 0 < μ (insert v σ) := hμ.pos hv.2
        have hsum_pos : 0 < μ σ + μ (insert v σ) := add_pos hμσ hμins
        have hbr : birthRate X μ v σ = μ (insert v σ) / μ σ := by
          simp only [birthRate_def, hv.1, hv.2, not_false_eq_true, and_self, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, hbr, diffPlus_apply]
        field_simp [hμσ.ne', hsum_pos.ne']; ring
      · have hbr0 : birthRate X μ v σ = 0 := by
          by_cases hv1 : v ∈ σ
          · exact birthRate_eq_zero_of_mem hv1
          · exact birthRate_eq_zero_of_not_mem_insert fun h2 ↦ hv ⟨hv1, h2⟩
        simp [hv, hbr0]
    have hright :
        ∑ σ ∈ X, (if v ∈ σ then
            μ σ * (μ (σ.erase v) / (μ σ + μ (σ.erase v))) * (f σ - f (σ.erase v)) ^ 2 else 0) =
          ∑ σ ∈ X, μ σ * ((birthRate X μ v σ / (1 + birthRate X μ v σ)) * diffPlus v f σ ^ 2) := by
      rw [← hleft, ← Finset.sum_filter, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun τ _ ↦ insert v τ)
        (fun τ hτ ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hτ).2.2, Finset.mem_insert_self v τ⟩)
        (fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ by
          have h := congrArg (fun s ↦ Finset.erase s v) heq
          simpa [Finset.erase_insert (Finset.mem_filter.mp hτ₁).2.1,
            Finset.erase_insert (Finset.mem_filter.mp hτ₂).2.1] using h)
        (fun σ hσ ↦ by
          obtain ⟨hσX, hvσ⟩ := Finset.mem_filter.mp hσ
          exact ⟨σ.erase v, Finset.mem_filter.mpr ⟨hX (Finset.erase_subset v σ) hσX,
            Finset.notMem_erase v σ, by simpa [Finset.insert_erase hvσ] using hσX⟩,
            Finset.insert_erase hvσ⟩)
        (fun τ hτ ↦ by
          have hvτ : v ∉ τ := (Finset.mem_filter.mp hτ).2.1
          simp only [Finset.erase_insert hvτ]
          have hμτ : 0 < μ τ := hμ.pos (Finset.mem_filter.mp hτ).1
          have hμins : 0 < μ (insert v τ) := hμ.pos (Finset.mem_filter.mp hτ).2.2
          have hsum_pos : 0 < μ τ + μ (insert v τ) := add_pos hμτ hμins
          field_simp [hsum_pos.ne']; ring)
    linarith
  rw [hexp]; ring

/-- Dirichlet comparison inequality: for any upper bound $r_{\max} \ge r_v(\sigma)$ across
$\sigma \in \mathcal{X}, v \in V$, we have
$\mathcal{E}_{P_{\mathrm{GD}},\mu}(f) \ge \frac{1}{(1 + r_{\max}) |V|} \langle f, -L f \rangle_\mu$.
-/
theorem dirichletEnergy_glauberDiscrete_ge {X : Finset (Finset V)} {μ : Finset V → ℝ} [Nonempty V]
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) {rmax : ℝ} (hrmax_nn : 0 ≤ rmax)
    (hrmax : ∀ σ ∈ X, ∀ v : V, birthRate X μ v σ ≤ rmax) (f : Finset V → ℝ) :
    (1 / ((1 + rmax) * (Fintype.card V : ℝ))) * innerMu X μ f (-glauberGen X μ f) ≤
      (glauberDiscrete X μ).dirichletEnergy (fun σ : ↥X ↦ μ σ.1) (fun σ : ↥X ↦ f σ.1) := by
  rw [dirichletEnergy_glauberDiscrete_eq_sum hX hμ f, innerMu_neg_glauberGen hX hμ f f]
  have h1r : 0 < 1 + rmax := by linarith
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : 1 / ((1 + rmax) * (Fintype.card V : ℝ)) =
      (1 / (Fintype.card V : ℝ)) * (1 / (1 + rmax)) := by field_simp [h1r.ne', hV_pos.ne']
  rw [hdiv, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hV_pos.le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun v _ ↦ ?_
  rw [expectMu_def, expectMu_def, Finset.mul_sum]
  refine sum_le_sum fun σ hσ ↦ ?_
  have hbr_nn : 0 ≤ birthRate X μ v σ := birthRate_nonneg hμ v σ
  have h1b : 0 < 1 + birthRate X μ v σ := by linarith
  have hle : 1 / (1 + rmax) ≤ 1 / (1 + birthRate X μ v σ) :=
    one_div_le_one_div_of_le h1b (by linarith [hrmax σ hσ v])
  calc (1 / (1 + rmax)) * (μ σ * (birthRate X μ v σ * diffPlus v f σ * diffPlus v f σ))
      = (μ σ * birthRate X μ v σ * diffPlus v f σ ^ 2) * (1 / (1 + rmax)) := by ring
    _ ≤ (μ σ * birthRate X μ v σ * diffPlus v f σ ^ 2) * (1 / (1 + birthRate X μ v σ)) :=
        mul_le_mul_of_nonneg_left hle
          (mul_nonneg (mul_nonneg (hμ.nonneg σ) hbr_nn) (sq_nonneg _))
    _ = μ σ * (birthRate X μ v σ / (1 + birthRate X μ v σ) * diffPlus v f σ ^ 2) := by ring

/-- Spectral-gap comparison
$\gamma(P_{\mathrm{GD}}) \ge \frac{1}{(1 + r_{\max}) |V|}\,\gamma(L)$ on nontrivial
downward-closed configuration spaces. -/
theorem spectralGap_glauberDiscrete_ge {X : Finset (Finset V)} [Nontrivial ↥X]
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ)
    {rmax : ℝ} (hrmax_nn : 0 ≤ rmax) (hrmax : ∀ σ ∈ X, ∀ v : V, birthRate X μ v σ ≤ rmax) :
    (1 / ((1 + rmax) * (Fintype.card V : ℝ))) * glauberSpectralGap X μ ≤
      (glauberDiscrete X μ).spectralGap := by
  have : Nonempty V := nonempty_of_nontrivial_finset_subtype (X := X)
  have hP := isStochasticMatrix_glauberDiscrete hX hμ
  have hrev := isReversibleMeasure_glauberDiscrete hμ
  have hπ_prob := hμ.isProbDist_subtype
  have hπ_pos : ∀ σ : ↥X, 0 < μ σ.1 := fun σ ↦ hμ.pos σ.2
  rw [Matrix.le_spectralGap_iff_forall_mul_l2Var_le hP hrev hπ_prob hπ_pos]
  intro g
  let f : Finset V → ℝ := fun σ ↦ if h : σ ∈ X then g ⟨σ, h⟩ else 0
  have hres : (fun σ : ↥X ↦ f σ.1) = g := by ext σ; simp [f, σ.2]
  rw [← hres, ← varMu_eq_l2Var]
  have hc_nn : 0 ≤ 1 / ((1 + rmax) * (Fintype.card V : ℝ)) := by positivity
  have hgap : glauberSpectralGap X μ * varMu X μ f ≤ innerMu X μ f (-glauberGen X μ f) := by
    by_cases hvar : varMu X μ f = 0
    · rw [hvar, mul_zero]; exact innerMu_neg_glauberGen_self_nonneg hX hμ f
    · have hvar_pos : 0 < varMu X μ f := lt_of_le_of_ne (varMu_nonneg hμ f) (Ne.symm hvar)
      refine (le_div_iff₀ hvar_pos).mp ?_
      rw [glauberSpectralGap_def]
      refine csInf_le ?_ ⟨f, hvar_pos, rfl⟩
      exact ⟨(0 : ℝ), fun x hx ↦ by
        obtain ⟨h, hpos, rfl⟩ := hx
        exact div_nonneg (innerMu_neg_glauberGen_self_nonneg hX hμ h) hpos.le⟩
  calc ((1 / ((1 + rmax) * (Fintype.card V : ℝ))) * glauberSpectralGap X μ) * varMu X μ f
      = (1 / ((1 + rmax) * (Fintype.card V : ℝ))) * (glauberSpectralGap X μ * varMu X μ f) := by
          ring
    _ ≤ (1 / ((1 + rmax) * (Fintype.card V : ℝ))) * innerMu X μ f (-glauberGen X μ f) :=
          mul_le_mul_of_nonneg_left hgap hc_nn
    _ ≤ (glauberDiscrete X μ).dirichletEnergy (fun σ : ↥X ↦ μ σ.1)
          (fun σ : ↥X ↦ f σ.1) :=
          dirichletEnergy_glauberDiscrete_ge hX hμ hrmax_nn hrmax f

/-- Since $\langle g, P_{\mathrm{GD}} g \rangle_\mu \ge 0$, the algebraic spectral gap of
`glauberDiscrete X μ` is at most $1$. -/
theorem spectralGap_glauberDiscrete_le_one {X : Finset (Finset V)} [Nontrivial ↥X]
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) :
    (glauberDiscrete X μ).spectralGap ≤ 1 := by
  have hP := isStochasticMatrix_glauberDiscrete hX hμ
  have hrev := isReversibleMeasure_glauberDiscrete hμ
  have hπ_prob := hμ.isProbDist_subtype
  have hπ_pos : ∀ σ : ↥X, 0 < μ σ.1 := fun σ ↦ hμ.pos σ.2
  obtain ⟨f₀, hvar₀, hdir₀⟩ :=
    Matrix.exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap hP hrev hπ_prob hπ_pos
  let π : ↥X → ℝ := fun σ ↦ μ σ.1
  let c : ℝ := ∑ σ : ↥X, π σ * f₀ σ
  let g : ↥X → ℝ := fun σ ↦ f₀ σ - c
  have hdir_g : (glauberDiscrete X μ).dirichletEnergy π g = (glauberDiscrete X μ).spectralGap := by
    rw [← hdir₀]
    exact Matrix.dirichletEnergy_sub_const hP (hrev.isStationaryMeasure hP) f₀ c
  have hmean : ∑ σ : ↥X, π σ * g σ = 0 := by
    have hsum1 : ∑ σ : ↥X, π σ = 1 := hπ_prob.sum_eq_one
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, c, sub_self]
  have hl2_g : l2Inner π g g = 1 := by
    have hv := l2Var_sub_const hπ_prob f₀ c
    have hvg : l2Var π g = 1 := by simpa [g] using hv.trans hvar₀
    have hl2_one : l2Inner π g (fun _ ↦ 1) = 0 := by
      simpa [l2Inner_def, mul_one] using hmean
    rw [l2Var_def, hl2_one, zero_pow two_ne_zero, sub_zero] at hvg
    exact hvg
  rw [← hdir_g, Matrix.dirichletEnergy_def, Matrix.dirichletForm_def,
    show l2Inner π g (g - glauberDiscrete X μ *ᵥ g) =
        l2Inner π g g - l2Inner π g (glauberDiscrete X μ *ᵥ g) by
      simp only [l2Inner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]]
  linarith [l2Inner_mulVec_glauberDiscrete_nonneg hX hμ g]

/-- Since $\langle g, P_{\mathrm{GD}} g \rangle_\mu \ge 0$, the absolute spectral gap of
`glauberDiscrete X μ` equals its algebraic spectral gap. -/
theorem absSpectralGap_glauberDiscrete_eq_spectralGap {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) :
    (glauberDiscrete X μ).absSpectralGap = (glauberDiscrete X μ).spectralGap :=
  Matrix.absSpectralGap_eq_spectralGap_of_l2Inner_nonneg
    (isStochasticMatrix_glauberDiscrete hX hμ) (isReversibleMeasure_glauberDiscrete hμ)
    hμ.isProbDist_subtype (fun σ ↦ hμ.pos σ.2) (l2Inner_mulVec_glauberDiscrete_nonneg hX hμ)

/-- Lower bound on the absolute spectral gap of `glauberDiscrete X μ`. -/
theorem absSpectralGap_glauberDiscrete_ge {X : Finset (Finset V)} [Nontrivial ↥X]
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ)
    {rmax : ℝ} (hrmax_nn : 0 ≤ rmax) (hrmax : ∀ σ ∈ X, ∀ v : V, birthRate X μ v σ ≤ rmax) :
    (1 / ((1 + rmax) * (Fintype.card V : ℝ))) * glauberSpectralGap X μ ≤
      (glauberDiscrete X μ).absSpectralGap := by
  rw [absSpectralGap_glauberDiscrete_eq_spectralGap hX hμ]
  exact spectralGap_glauberDiscrete_ge hX hμ hrmax_nn hrmax

end Comparison

/-! ### 4. Primitivity and mixing-time bounds -/

section MixingTime

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma glauberDiscrete_pow_pos_empty_of_subset {X : Finset (Finset V)} {μ : Finset V → ℝ}
    [Nonempty V] (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (σ : ↥X) :
    ∀ k : ℕ, σ.1.card ≤ k →
      0 < (glauberDiscrete X μ ^ k) σ ⟨∅, empty_mem_of_isDownwardClosed hX hμ.nonempty⟩ := by
  have hP := isStochasticMatrix_glauberDiscrete hX hμ
  have hself (τ : ↥X) : 0 < glauberDiscrete X μ τ τ := by
    rw [glauberDiscrete_apply_self hX hμ τ]
    have hsum_pos : 0 < ∑ v : V, (1 / (Fintype.card V : ℝ)) *
        ((if v ∉ τ.1 ∧ insert v τ.1 ∈ X then μ τ.1 / (μ τ.1 + μ (insert v τ.1))
          else if v ∉ τ.1 then 1 else 0) +
         (if v ∈ τ.1 then μ τ.1 / (μ τ.1 + μ (τ.1.erase v)) else 0)) := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
      have hterm_nn (v : V) : 0 ≤ (1 / (Fintype.card V : ℝ)) *
          ((if v ∉ τ.1 ∧ insert v τ.1 ∈ X then μ τ.1 / (μ τ.1 + μ (insert v τ.1))
            else if v ∉ τ.1 then 1 else 0) +
           (if v ∈ τ.1 then μ τ.1 / (μ τ.1 + μ (τ.1.erase v)) else 0)) := by
        refine mul_nonneg (div_nonneg zero_le_one hV_pos.le) (add_nonneg ?_ ?_)
        · by_cases hv : v ∈ τ.1
          · simp [hv]
          · by_cases hins : insert v τ.1 ∈ X
            · simp only [hv, not_false_eq_true, hins, and_self, ↓reduceIte]
              exact div_nonneg (hμ.nonneg _) (add_nonneg (hμ.nonneg _) (hμ.nonneg _))
            · simp [hv, hins]
        · by_cases hv : v ∈ τ.1
          · simp only [hv, ↓reduceIte]
            exact div_nonneg (hμ.nonneg _) (add_nonneg (hμ.nonneg _) (hμ.nonneg _))
          · simp [hv]
      have hv0_pos : 0 < (1 / (Fintype.card V : ℝ)) *
          ((if v₀ ∉ τ.1 ∧ insert v₀ τ.1 ∈ X then μ τ.1 / (μ τ.1 + μ (insert v₀ τ.1))
            else if v₀ ∉ τ.1 then 1 else 0) +
           (if v₀ ∈ τ.1 then μ τ.1 / (μ τ.1 + μ (τ.1.erase v₀)) else 0)) := by
        refine mul_pos (div_pos zero_lt_one hV_pos) ?_
        by_cases hv : v₀ ∈ τ.1
        · have her : τ.1.erase v₀ ∈ X := hX (Finset.erase_subset v₀ τ.1) τ.2
          simp only [hv, not_true_eq_false, false_and, ↓reduceIte, zero_add]
          exact div_pos (hμ.pos τ.2) (add_pos (hμ.pos τ.2) (hμ.pos her))
        · simp only [hv, not_false_eq_true, true_and, ↓reduceIte, add_zero]
          split_ifs with hins
          · exact div_pos (hμ.pos τ.2) (add_pos (hμ.pos τ.2) (hμ.pos hins))
          · exact zero_lt_one
      exact lt_of_lt_of_le hv0_pos
        (Finset.single_le_sum (fun v _ ↦ hterm_nn v) (Finset.mem_univ v₀))
    exact hsum_pos
  have hpow_nn (k : ℕ) (x y : ↥X) : 0 ≤ (glauberDiscrete X μ ^ k) x y :=
    (hP.pow k).nonneg x y
  let e : ↥X := ⟨∅, empty_mem_of_isDownwardClosed hX hμ.nonempty⟩
  intro k hk
  induction k generalizing σ with
  | zero =>
    have hcard0 : σ.1.card = 0 := Nat.le_zero.mp hk
    have hσ_eq : σ = ⟨∅, empty_mem_of_isDownwardClosed hX hμ.nonempty⟩ :=
      Subtype.ext (Finset.card_eq_zero.mp hcard0)
    rw [hσ_eq]; simp
  | succ k ih =>
    by_cases h0 : σ.1.card = 0
    · have hσ_eq : σ = e := Subtype.ext (Finset.card_eq_zero.mp h0)
      subst hσ_eq
      rw [pow_succ, Matrix.mul_apply]
      have hterm_nn : ∀ ρ : ↥X, 0 ≤ (glauberDiscrete X μ ^ k) e ρ * glauberDiscrete X μ ρ e :=
        fun ρ ↦ mul_nonneg (hpow_nn k e ρ) (hP.nonneg ρ e)
      have hself_pos :
          0 < (glauberDiscrete X μ ^ k) e e * glauberDiscrete X μ e e :=
        mul_pos (ih e (show e.1.card ≤ k by simp [e])) (hself e)
      exact lt_of_lt_of_le hself_pos (Finset.single_le_sum (fun ρ _ ↦ hterm_nn ρ)
        (Finset.mem_univ e))
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      let τ : ↥X := ⟨σ.1.erase v, hX (Finset.erase_subset v σ.1) σ.2⟩
      have hτ_card : τ.1.card ≤ k := by
        have hc := Finset.card_erase_lt_of_mem hv
        change (σ.1.erase v).card ≤ k; omega
      have hstep_pos : 0 < glauberDiscrete X μ σ τ := by
        by_cases hστ : σ = τ
        · have hv' : v ∈ τ.1 := hστ ▸ hv
          exact absurd hv' (Finset.notMem_erase v σ.1)
        · rw [glauberDiscrete_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hστ,
            glauberDiscreteOff_def]
          have hterm_nn (u : V) : 0 ≤ (if (u ∉ σ.1 ∧ insert u σ.1 = τ.1) ∨
              (u ∈ σ.1 ∧ σ.1.erase u = τ.1) then
              (1 / (Fintype.card V : ℝ)) * (μ τ.1 / (μ σ.1 + μ τ.1)) else 0) := by
            split_ifs
            · exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
                (div_nonneg (hμ.nonneg _) (add_pos (hμ.pos σ.2) (hμ.pos τ.2)).le)
            · exact (le_refl (0 : ℝ))
          have hv_pos : 0 < (1 / (Fintype.card V : ℝ)) * (μ τ.1 / (μ σ.1 + μ τ.1)) :=
            mul_pos (div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos))
              (div_pos (hμ.pos τ.2) (add_pos (hμ.pos σ.2) (hμ.pos τ.2)))
          have hv_cond : (v ∉ σ.1 ∧ insert v σ.1 = τ.1) ∨ (v ∈ σ.1 ∧ σ.1.erase v = τ.1) :=
            Or.inr ⟨hv, rfl⟩
          exact lt_of_lt_of_le (by simpa [hv_cond] using hv_pos)
            (Finset.single_le_sum (fun u _ ↦ hterm_nn u) (Finset.mem_univ v))
      rw [pow_succ', Matrix.mul_apply]
      have hterm_nn (ρ : ↥X) :
          0 ≤ glauberDiscrete X μ σ ρ *
            (glauberDiscrete X μ ^ k) ρ ⟨∅, empty_mem_of_isDownwardClosed hX hμ.nonempty⟩ :=
        mul_nonneg (hP.nonneg σ ρ) (hpow_nn k ρ _)
      exact lt_of_lt_of_le (mul_pos hstep_pos (ih τ hτ_card))
        (Finset.single_le_sum (fun ρ _ ↦ hterm_nn ρ) (Finset.mem_univ τ))

/-- On a nonempty downward-closed family, `glauberDiscrete X μ` is primitive (every entry of
`(glauberDiscrete X μ) ^ (2 * |V| + 1)` is strictly positive). -/
theorem isPrimitive_glauberDiscrete {X : Finset (Finset V)} {μ : Finset V → ℝ}
    (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) :
    (glauberDiscrete X μ).IsPrimitive := by
  have hP := isStochasticMatrix_glauberDiscrete hX hμ
  have hrev := isReversibleMeasure_glauberDiscrete hμ
  by_cases hV : Nonempty V
  · refine ⟨hP.nonneg, 2 * Fintype.card V + 1, Nat.succ_pos _, fun σ τ ↦ ?_⟩
    let e : ↥X := ⟨∅, empty_mem_of_isDownwardClosed hX hμ.nonempty⟩
    have hσ_le : σ.1.card ≤ Fintype.card V := Finset.card_le_univ σ.1
    have hτ_le : τ.1.card ≤ Fintype.card V := Finset.card_le_univ τ.1
    have h1 : 0 < (glauberDiscrete X μ ^ Fintype.card V) σ e :=
      glauberDiscrete_pow_pos_empty_of_subset hX hμ σ (Fintype.card V) hσ_le
    have h2 : 0 < (glauberDiscrete X μ ^ (Fintype.card V + 1)) e τ := by
      have hrev_k := hrev.pow (Fintype.card V + 1) τ e
      have hτe : 0 < (glauberDiscrete X μ ^ (Fintype.card V + 1)) τ e :=
        glauberDiscrete_pow_pos_empty_of_subset hX hμ τ (Fintype.card V + 1) (by omega)
      have hmul : 0 < μ τ.1 * (glauberDiscrete X μ ^ (Fintype.card V + 1)) τ e :=
        mul_pos (hμ.pos τ.2) hτe
      rw [hrev_k] at hmul
      exact pos_of_mul_pos_right hmul (hμ.pos e.2).le
    rw [show 2 * Fintype.card V + 1 = Fintype.card V + (Fintype.card V + 1) by omega,
      pow_add, Matrix.mul_apply]
    have hterm_nn (ρ : ↥X) :
        0 ≤ (glauberDiscrete X μ ^ Fintype.card V) σ ρ *
          (glauberDiscrete X μ ^ (Fintype.card V + 1)) ρ τ :=
      mul_nonneg ((hP.pow _).nonneg σ ρ) ((hP.pow _).nonneg ρ τ)
    exact lt_of_lt_of_le (mul_pos h1 h2)
      (Finset.single_le_sum (fun ρ _ ↦ hterm_nn ρ) (Finset.mem_univ e))
  · have hE := not_nonempty_iff.mp hV
    refine ⟨hP.nonneg, 1, one_pos, fun σ τ ↦ ?_⟩
    have hst : σ = τ := Subtype.ext (Finset.eq_empty_of_isEmpty σ.1 ▸
      Finset.eq_empty_of_isEmpty τ.1 ▸ rfl)
    subst hst
    have hP1 : glauberDiscrete X μ = 1 := by
      ext ρ₁ ρ₂
      have hr : ρ₁ = ρ₂ := Subtype.ext (Finset.eq_empty_of_isEmpty ρ₁.1 ▸
        Finset.eq_empty_of_isEmpty ρ₂.1 ▸ rfl)
      subst hr
      simp [glauberDiscrete_apply, glauberDiscreteOff_def]
    simp [hP1]

/-- Worst-case TV distance bound for discrete-time Glauber dynamics in terms of its spectral gap
and $\mu_{\min} = \min_{\sigma \in \mathcal{X}} \mu(\sigma)$:
$d_{\mathrm{TV}}(P_{\mathrm{GD}}^t(\sigma, \cdot), \mu) \le \frac{1}{2}
\sqrt{1 / \mu_{\min}}\,\exp(-t\,\gamma(P_{\mathrm{GD}}))$. -/
theorem maxTvDist_glauberDiscrete_le {X : Finset (Finset V)} [Nontrivial ↥X]
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) (t : ℕ) :
    (glauberDiscrete X μ).maxTvDist (fun σ : ↥X ↦ μ σ.1) t ≤
      (1 / 2 : ℝ) * √(1 / (Finset.univ.inf' Finset.univ_nonempty (fun σ : ↥X ↦ μ σ.1))) *
        Real.exp (-((t : ℝ) * (glauberDiscrete X μ).spectralGap)) := by
  have hP := isStochasticMatrix_glauberDiscrete hX hμ
  have hrev := isReversibleMeasure_glauberDiscrete hμ
  have hπ_prob := hμ.isProbDist_subtype
  have hπ_pos : ∀ σ : ↥X, 0 < μ σ.1 := fun σ ↦ hμ.pos σ.2
  have hgap : (glauberDiscrete X μ).absSpectralGap = (glauberDiscrete X μ).spectralGap :=
    absSpectralGap_glauberDiscrete_eq_spectralGap hX hμ
  have hle := Matrix.maxTvDist_le_half_sqrt_inv_inf'_mul_exp hP hrev hπ_prob hπ_pos t
  rwa [hgap] at hle

/-- Strict total-variation mixing time matching the paper convention:
$T_{\mathrm{mix}}^{\mathrm{strict}}(P, \pi, \varepsilon) =
\min \{t \ge 0 \mid d_{\mathrm{TV}}(P^t(\sigma, \cdot), \pi) < \varepsilon \text{ for all }
\sigma\}$. -/
noncomputable def strictMixingTime {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | P.maxTvDist π t < ε}

lemma strictMixingTime_def {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    strictMixingTime P π ε = sInf {t : ℕ | P.maxTvDist π t < ε} := rfl

/-- On a nonempty state space with a primitive stationary stochastic matrix,
`strictMixingTime P π ε` equals $\max_{\sigma} \min \{t \ge 0 \mid
d_{\mathrm{TV}}(P^t(\sigma, \cdot), \pi) < \varepsilon\}$. -/
theorem strictMixingTime_eq_sup'_sInf {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    strictMixingTime P π ε =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : S ↦ sInf {t : ℕ | tvDistVec ((P ^ t) x) π < ε}) := by
  have hex : ∃ t : ℕ, P.maxTvDist π t < ε := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hPrim.tendsto_maxTvDist hP hπ hπ_prob) ε hε
    have hNt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.maxTvDist_nonneg P π N)] at hNt
    exact ⟨N, hNt⟩
  have hrow_anti (x : S) : Antitone (fun t : ℕ ↦ tvDistVec ((P ^ t) x) π) := by
    intro s t hst
    have h1 := hP.tvDistVec_vecMul_pow_antitone hπ (Pi.single x (1 : ℝ)) hst
    simpa [show Pi.single x (1 : ℝ) ᵥ* P ^ s = (P ^ s) x by
        ext y; simp [vecMul, dotProduct, Pi.single_apply],
      show Pi.single x (1 : ℝ) ᵥ* P ^ t = (P ^ t) x by
        ext y; simp [vecMul, dotProduct, Pi.single_apply]] using h1
  have hrow_ex (x : S) : ∃ t : ℕ, tvDistVec ((P ^ t) x) π < ε := by
    obtain ⟨t, ht⟩ := hex
    rw [Matrix.maxTvDist_eq_sup'] at ht
    exact ⟨t, (Finset.sup'_lt_iff Finset.univ_nonempty).mp ht x (Finset.mem_univ x)⟩
  set M : ℕ := Finset.univ.sup' Finset.univ_nonempty
    (fun x : S ↦ sInf {t : ℕ | tvDistVec ((P ^ t) x) π < ε})
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ?_
    change P.maxTvDist π M < ε
    rw [Matrix.maxTvDist_eq_sup', Finset.sup'_lt_iff Finset.univ_nonempty]
    intro x _
    have hle : sInf {t : ℕ | tvDistVec ((P ^ t) x) π < ε} ≤ M :=
      Finset.le_sup' (fun y : S ↦ sInf {t : ℕ | tvDistVec ((P ^ t) y) π < ε}) (Finset.mem_univ x)
    exact lt_of_le_of_lt (hrow_anti x hle)
      (Nat.sInf_mem (s := {t : ℕ | tvDistVec ((P ^ t) x) π < ε}) (hrow_ex x))
  · refine Finset.sup'_le Finset.univ_nonempty _ fun x _ ↦ ?_
    refine Nat.sInf_le ?_
    have hm : P.maxTvDist π (strictMixingTime P π ε) < ε :=
      Nat.sInf_mem (s := {t : ℕ | P.maxTvDist π t < ε}) hex
    rw [Matrix.maxTvDist_eq_sup', Finset.sup'_lt_iff Finset.univ_nonempty] at hm
    exact hm x (Finset.mem_univ x)

/-- `P.mixingTime π ε ≤ strictMixingTime P π ε` whenever a finite time reaches `< ε`. -/
theorem mixingTime_le_strictMixingTime {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) (hex : ∃ t : ℕ, P.maxTvDist π t < ε) :
    P.mixingTime π ε ≤ strictMixingTime P π ε :=
  Matrix.mixingTime_le_of_le
    (Nat.sInf_mem (s := {t : ℕ | P.maxTvDist π t < ε}) hex).le

private lemma glauberDiscrete_exists_maxTvDist_lt_quarter {X : Finset (Finset V)}
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) :
    ∃ t : ℕ, (glauberDiscrete X μ).maxTvDist (fun σ : ↥X ↦ μ σ.1) t < 1 / 4 := by
  have hP := isStochasticMatrix_glauberDiscrete hX hμ
  have hrev := isReversibleMeasure_glauberDiscrete hμ
  have hPrim := isPrimitive_glauberDiscrete hX hμ
  have hπ_prob := hμ.isProbDist_subtype
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hPrim.tendsto_maxTvDist hP (hrev.isStationaryMeasure hP) hπ_prob) (1 / 4 : ℝ) (by norm_num)
  have hNt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.maxTvDist_nonneg _ _ N)] at hNt
  exact ⟨N, hNt⟩

/-- Strict mixing-time bound for discrete-time Glauber dynamics with $\varepsilon = 1/4$:
$T_{\mathrm{mix}}^{\mathrm{strict}}(P_{\mathrm{GD}}) \le
\gamma(P_{\mathrm{GD}})^{-1} \log(4 / \mu_{\min})$. -/
theorem strictMixingTime_quarter_glauberDiscrete_le {X : Finset (Finset V)} [Nontrivial ↥X]
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) :
    (strictMixingTime (glauberDiscrete X μ) (fun σ : ↥X ↦ μ σ.1) (1 / 4 : ℝ) : ℝ) ≤
      (1 / (glauberDiscrete X μ).spectralGap) *
        Real.log (4 / Finset.univ.inf' Finset.univ_nonempty (fun σ : ↥X ↦ μ σ.1)) := by
  have hP := isStochasticMatrix_glauberDiscrete hX hμ
  have hPrim := isPrimitive_glauberDiscrete hX hμ
  have hπ_prob := hμ.isProbDist_subtype
  have hgap_pos : 0 < (glauberDiscrete X μ).spectralGap :=
    Matrix.spectralGap_pos_of_isPrimitive hP hPrim
  have hgap_le1 : (glauberDiscrete X μ).spectralGap ≤ 1 :=
    spectralGap_glauberDiscrete_le_one hX hμ
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun σ : ↥X ↦ μ σ.1)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ hμ.pos σ.2
  have hm_half : m ≤ 1 / 2 := hπ_prob.inf'_le_half
  have hlog_half : 1 ≤ Real.log (2 / √m) := by
    have hsqrt_pos : 0 < √m := Real.sqrt_pos.mpr hm_pos
    have h8_le : (8 : ℝ) ≤ (2 / √m) ^ 2 := by
      have hsq : (2 / √m) ^ 2 = 4 / m := by
        rw [div_pow, Real.sq_sqrt hm_pos.le]; norm_num
      rw [hsq]
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    have hexp2_lt : Real.exp 2 < 8 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_pos 1]
    have hexp2_le : Real.exp 2 ≤ (2 / √m) ^ 2 := hexp2_lt.le.trans h8_le
    have hexp1_le : Real.exp 1 ≤ 2 / √m := by
      have hsq : (Real.exp 1) ^ 2 ≤ (2 / √m) ^ 2 := by
        rwa [← Real.exp_nat_mul, show (2 : ℕ) * (1 : ℝ) = 2 by norm_num]
      nlinarith [Real.exp_pos 1, div_pos (by norm_num : (0 : ℝ) < 2) hsqrt_pos]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 / √m) := Real.log_le_log (Real.exp_pos 1) hexp1_le
  have hlog_eq : Real.log (4 / m) = Real.log (2 / √m) + Real.log (2 / √m) := by
    have hsqrt_pos : 0 < √m := Real.sqrt_pos.mpr hm_pos
    rw [← Real.log_mul (div_pos (by norm_num) hsqrt_pos).ne'
      (div_pos (by norm_num) hsqrt_pos).ne']
    congr 1
    rw [← sq, div_pow, Real.sq_sqrt hm_pos.le]; norm_num
  set T : ℕ := strictMixingTime (glauberDiscrete X μ) (fun σ : ↥X ↦ μ σ.1) (1 / 4 : ℝ)
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · rw [hT0, Nat.cast_zero]
    exact mul_nonneg (div_nonneg zero_le_one hgap_pos.le) (by linarith)
  · have hpred_lt : T - 1 < T := Nat.sub_lt hTpos one_pos
    have hge_quarter :
        (1 / 4 : ℝ) ≤ (glauberDiscrete X μ).maxTvDist (fun σ : ↥X ↦ μ σ.1) (T - 1) := by
      by_contra hlt
      push Not at hlt
      exact absurd (Nat.sInf_le (s := {t : ℕ | (glauberDiscrete X μ).maxTvDist
        (fun σ : ↥X ↦ μ σ.1) t < 1 / 4}) hlt) (not_le.mpr hpred_lt)
    have htv_le := maxTvDist_glauberDiscrete_le hX hμ (T - 1)
    have hcomb : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * √(1 / m) *
        Real.exp (-(((T - 1 : ℕ) : ℝ) * (glauberDiscrete X μ).spectralGap)) :=
      hge_quarter.trans htv_le
    have hsqrt_inv : √(1 / m) = 1 / √m := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hsqrt_inv] at hcomb
    have hsqrt_pos : 0 < √m := Real.sqrt_pos.mpr hm_pos
    have hexp_le : Real.exp (((T - 1 : ℕ) : ℝ) * (glauberDiscrete X μ).spectralGap) ≤ 2 / √m := by
      rw [Real.exp_neg] at hcomb
      have hexp_pos : 0 < Real.exp (((T - 1 : ℕ) : ℝ) * (glauberDiscrete X μ).spectralGap) :=
        Real.exp_pos _
      rw [le_div_iff₀ hsqrt_pos]
      have hmul : (1 / 4 : ℝ) * (Real.exp (((T - 1 : ℕ) : ℝ) *
          (glauberDiscrete X μ).spectralGap) * √m) ≤
          (1 / 2 * (1 / √m) * (Real.exp (((T - 1 : ℕ) : ℝ) *
            (glauberDiscrete X μ).spectralGap))⁻¹) *
          (Real.exp (((T - 1 : ℕ) : ℝ) * (glauberDiscrete X μ).spectralGap) * √m) :=
        mul_le_mul_of_nonneg_right hcomb (mul_nonneg hexp_pos.le hsqrt_pos.le)
      have hid : (1 / 2 * (1 / √m) * (Real.exp (((T - 1 : ℕ) : ℝ) *
            (glauberDiscrete X μ).spectralGap))⁻¹) *
          (Real.exp (((T - 1 : ℕ) : ℝ) * (glauberDiscrete X μ).spectralGap) * √m) = 1 / 2 := by
        field_simp [hsqrt_pos.ne', hexp_pos.ne']
      linarith
    have hpred_mul_le :
        ((T - 1 : ℕ) : ℝ) * (glauberDiscrete X μ).spectralGap ≤ Real.log (2 / √m) := by
      calc ((T - 1 : ℕ) : ℝ) * (glauberDiscrete X μ).spectralGap
          = Real.log (Real.exp (((T - 1 : ℕ) : ℝ) * (glauberDiscrete X μ).spectralGap)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log (2 / √m) := Real.log_le_log (Real.exp_pos _) hexp_le
    have hT_cast : (T : ℝ) = ((T - 1 : ℕ) : ℝ) + 1 := by
      have h := Nat.sub_add_cancel hTpos
      exact_mod_cast h.symm
    have hT_mul : (T : ℝ) * (glauberDiscrete X μ).spectralGap ≤ Real.log (4 / m) := by
      rw [hT_cast, add_mul, one_mul, hlog_eq]
      exact add_le_add hpred_mul_le (hgap_le1.trans hlog_half)
    calc (T : ℝ) = (1 / (glauberDiscrete X μ).spectralGap) *
            ((T : ℝ) * (glauberDiscrete X μ).spectralGap) := by
          field_simp [hgap_pos.ne']
      _ ≤ (1 / (glauberDiscrete X μ).spectralGap) * Real.log (4 / m) :=
          mul_le_mul_of_nonneg_left hT_mul (div_nonneg zero_le_one hgap_pos.le)

/-- Mixing-time bound for discrete-time Glauber dynamics with $\varepsilon = 1/4$:
$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le \gamma(P_{\mathrm{GD}})^{-1} \log(4 / \mu_{\min})$. -/
theorem mixingTime_quarter_glauberDiscrete_le {X : Finset (Finset V)} [Nontrivial ↥X]
    {μ : Finset V → ℝ} (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ) :
    ((glauberDiscrete X μ).mixingTime (fun σ : ↥X ↦ μ σ.1) (1 / 4 : ℝ) : ℝ) ≤
      (1 / (glauberDiscrete X μ).spectralGap) *
        Real.log (4 / Finset.univ.inf' Finset.univ_nonempty (fun σ : ↥X ↦ μ σ.1)) := by
  have hle : ((glauberDiscrete X μ).mixingTime (fun σ : ↥X ↦ μ σ.1) (1 / 4 : ℝ) : ℝ) ≤
      (strictMixingTime (glauberDiscrete X μ) (fun σ : ↥X ↦ μ σ.1) (1 / 4 : ℝ) : ℝ) := by
    exact_mod_cast mixingTime_le_strictMixingTime _ _ _
      (glauberDiscrete_exists_maxTvDist_lt_quarter hX hμ)
  exact hle.trans (strictMixingTime_quarter_glauberDiscrete_le hX hμ)

/-- Strict mixing-time bound combining the Bochner local curvature criterion and the Dirichlet
comparison inequality: if $M_\sigma(\delta)$ is positive semidefinite for all
$\sigma \in \mathcal{X}$ ($0 < \delta$) and $r_v(\sigma) \le r_{\max}$, then
$T_{\mathrm{mix}}^{\mathrm{strict}}(P_{\mathrm{GD}}) \le
\frac{(1 + r_{\max}) |V|}{\delta} \log(4 / \mu_{\min})$. -/
theorem strictMixingTime_quarter_glauberDiscrete_le_of_posSemidef {X : Finset (Finset V)}
    [Nontrivial ↥X] {μ : Finset V → ℝ} {δ rmax : ℝ}
    (hδ₀ : 0 < δ) (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ)
    (hpos : ∀ σ ∈ X, (curvatureMatrix X μ δ σ).PosSemidef)
    (hrmax_nn : 0 ≤ rmax) (hrmax : ∀ σ ∈ X, ∀ v : V, birthRate X μ v σ ≤ rmax) :
    (strictMixingTime (glauberDiscrete X μ) (fun σ : ↥X ↦ μ σ.1) (1 / 4 : ℝ) : ℝ) ≤
      (((1 + rmax) * (Fintype.card V : ℝ)) / δ) *
        Real.log (4 / Finset.univ.inf' Finset.univ_nonempty (fun σ : ↥X ↦ μ σ.1)) := by
  have : Nonempty V := nonempty_of_nontrivial_finset_subtype (X := X)
  have hπ_prob := hμ.isProbDist_subtype
  have hgap_ge : δ / ((1 + rmax) * (Fintype.card V : ℝ)) ≤ (glauberDiscrete X μ).spectralGap := by
    calc δ / ((1 + rmax) * (Fintype.card V : ℝ))
        = (1 / ((1 + rmax) * (Fintype.card V : ℝ))) * δ := by ring
      _ ≤ (1 / ((1 + rmax) * (Fintype.card V : ℝ))) * glauberSpectralGap X μ :=
          mul_le_mul_of_nonneg_left
            (le_glauberSpectralGap_of_posSemidef hX hμ hpos) (by positivity)
      _ ≤ (glauberDiscrete X μ).spectralGap :=
          spectralGap_glauberDiscrete_ge hX hμ hrmax_nn hrmax
  have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1r : 0 < 1 + rmax := by linarith
  have hinv_le : 1 / (glauberDiscrete X μ).spectralGap ≤
      ((1 + rmax) * (Fintype.card V : ℝ)) / δ := by
    rw [one_div]
    calc ((glauberDiscrete X μ).spectralGap)⁻¹
        ≤ (δ / ((1 + rmax) * (Fintype.card V : ℝ)))⁻¹ :=
          inv_anti₀ (div_pos hδ₀ (mul_pos h1r hV_pos)) hgap_ge
      _ = ((1 + rmax) * (Fintype.card V : ℝ)) / δ := by rw [inv_div]
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun σ : ↥X ↦ μ σ.1) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun σ _ ↦ hμ.pos σ.2
  have hmin_le : Finset.univ.inf' Finset.univ_nonempty (fun σ : ↥X ↦ μ σ.1) ≤ 1 / 2 :=
    hπ_prob.inf'_le_half
  have hlog_nn : 0 ≤ Real.log (4 / Finset.univ.inf' Finset.univ_nonempty (fun σ : ↥X ↦ μ σ.1)) :=
    Real.log_nonneg ((one_le_div hmin_pos).mpr (by linarith))
  exact (strictMixingTime_quarter_glauberDiscrete_le hX hμ).trans
    (mul_le_mul_of_nonneg_right hinv_le hlog_nn)

/-- Mixing-time bound combining the Bochner local curvature criterion and the Dirichlet comparison
inequality: if $M_\sigma(\delta)$ is positive semidefinite for all $\sigma \in \mathcal{X}$
($0 < \delta$) and $r_v(\sigma) \le r_{\max}$, then
$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le
\frac{(1 + r_{\max}) |V|}{\delta} \log(4 / \mu_{\min})$. -/
theorem mixingTime_quarter_glauberDiscrete_le_of_posSemidef {X : Finset (Finset V)}
    [Nontrivial ↥X] {μ : Finset V → ℝ} {δ rmax : ℝ}
    (hδ₀ : 0 < δ) (hX : IsDownwardClosed X) (hμ : IsFullSupportOn X μ)
    (hpos : ∀ σ ∈ X, (curvatureMatrix X μ δ σ).PosSemidef)
    (hrmax_nn : 0 ≤ rmax) (hrmax : ∀ σ ∈ X, ∀ v : V, birthRate X μ v σ ≤ rmax) :
    ((glauberDiscrete X μ).mixingTime (fun σ : ↥X ↦ μ σ.1) (1 / 4 : ℝ) : ℝ) ≤
      (((1 + rmax) * (Fintype.card V : ℝ)) / δ) *
        Real.log (4 / Finset.univ.inf' Finset.univ_nonempty (fun σ : ↥X ↦ μ σ.1)) := by
  have hle : ((glauberDiscrete X μ).mixingTime (fun σ : ↥X ↦ μ σ.1) (1 / 4 : ℝ) : ℝ) ≤
      (strictMixingTime (glauberDiscrete X μ) (fun σ : ↥X ↦ μ σ.1) (1 / 4 : ℝ) : ℝ) := by
    exact_mod_cast mixingTime_le_strictMixingTime _ _ _
      (glauberDiscrete_exists_maxTvDist_lt_quarter hX hμ)
  exact hle.trans
    (strictMixingTime_quarter_glauberDiscrete_le_of_posSemidef hδ₀ hX hμ hpos hrmax_nn hrmax)

end MixingTime

end Papers.arxiv_2606_27545
