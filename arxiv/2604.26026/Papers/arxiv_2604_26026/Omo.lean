module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic Ordering of Dependent Systems under Transformation Models and
   Archimedean Copulas", arXiv:2604.26026, https://arxiv.org/abs/2604.26026. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Archimedean.AmhMultivariate
public import PaperLib.Probability.Copula.Archimedean.Clayton
public import PaperLib.Probability.Copula.Archimedean.FrankMultivariate
public import PaperLib.Probability.Copula.Archimedean.Gumbel
public import Papers.arxiv_2604_26026.KOutOfN
public import Papers.arxiv_2604_26026.ParallelAndSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Composition

/-!
# Section 4.3: Odds-Marshall-Olkin (oMO) Stochastic Dominance Results

Formalization of Section 4.3 (`omo.tex:1-284`) of Arab, Hadjikyriakou, and Oliveira
(`arXiv:2604.26026`): parallel coordinatewise and majorization stochastic dominance (`prop:parallel`
for Clayton, Frank, Independence, Gumbel, and AMH), the repaired Bernstein–Gumbel example
(`sqrtDriftGen`) and Gumbel–AMH sharp characterization (`gumbel_amh_superadditive_iff`), series
coordinatewise and Clayton majorization dominance (`prop:seriesoMO`), and `(n - k)`-out-of-`n`
coordinatewise dominance (`omo_kOutOfN_stochDom_of_le`).
-/

public section

namespace Papers.arxiv_2604_26026

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Shared oMO Regularity Helpers and Parallel Coordinatewise Dominance -/

section ParallelCoordinatewise

private lemma cdf_trichotomy (μ₀ : Measure ℝ) (x : ℝ) :
    ProbabilityTheory.cdf μ₀ x = 0 ∨ ProbabilityTheory.cdf μ₀ x = 1 ∨
      ProbabilityTheory.cdf μ₀ x ∈ Ioo (0 : ℝ) 1 := by
  rcases (ProbabilityTheory.cdf_nonneg μ₀ x).eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  · rcases (ProbabilityTheory.cdf_le_one μ₀ x).eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨h0, h1⟩)

private lemma omo_parallel_reg {θ : ℝ} (hθ : 0 < θ) (μ₀ : Measure ℝ) (ψ : ℝ → ℝ)
    (hV : ∀ x, ProbabilityTheory.cdf μ₀ x ∈ Ioo (0 : ℝ) 1 →
      MonotoneOn (parallelV ψ (omoTransform θ) (ProbabilityTheory.cdf μ₀) x) (Ioi 0))
    (x : ℝ) :
    (∀ a ∈ Ioi (0 : ℝ), omoTransform θ a (ProbabilityTheory.cdf μ₀) x = 0) ∨
      (∀ a ∈ Ioi (0 : ℝ), omoTransform θ a (ProbabilityTheory.cdf μ₀) x = 1) ∨
      ((∀ a ∈ Ioi (0 : ℝ), omoTransform θ a (ProbabilityTheory.cdf μ₀) x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ Ioi (0 : ℝ),
          DifferentiableAt ℝ (fun b ↦ omoTransform θ b (ProbabilityTheory.cdf μ₀) x) a) ∧
        MonotoneOn (parallelV ψ (omoTransform θ) (ProbabilityTheory.cdf μ₀) x) (Ioi 0)) := by
  rcases cdf_trichotomy μ₀ x with h0 | h1 | hmem
  · exact Or.inl fun _ _ ↦ omoTransform_zero hθ h0
  · exact Or.inr (Or.inl fun a ha ↦ omoTransform_one hθ (mem_Ioi.mp ha) h1)
  · exact Or.inr (Or.inr
      ⟨fun a ha ↦ omoTransform_mem_Ioo (mem_Ioi.mp ha) hmem,
       fun a ha ↦ (hasDerivAt_omoTransform_div (mem_Ioi.mp ha) hmem).differentiableAt,
       hV x hmem⟩)

private lemma omo_series_reg {θ : ℝ} (hθ : 0 < θ) (μ₀ : Measure ℝ) (ψ : ℝ → ℝ)
    (hV : ∀ x, ProbabilityTheory.cdf μ₀ x ∈ Ioo (0 : ℝ) 1 →
      AntitoneOn (seriesV ψ (omoTransform θ) (ProbabilityTheory.cdf μ₀) x) (Ioi 0))
    (x : ℝ) :
    (∀ a ∈ Ioi (0 : ℝ), 1 - omoTransform θ a (ProbabilityTheory.cdf μ₀) x = 0) ∨
      (∀ a ∈ Ioi (0 : ℝ), 1 - omoTransform θ a (ProbabilityTheory.cdf μ₀) x = 1) ∨
      ((∀ a ∈ Ioi (0 : ℝ),
          1 - omoTransform θ a (ProbabilityTheory.cdf μ₀) x ∈ Ioo (0 : ℝ) 1) ∧
        (∀ a ∈ Ioi (0 : ℝ),
          DifferentiableAt ℝ (fun b ↦ omoTransform θ b (ProbabilityTheory.cdf μ₀) x) a) ∧
        AntitoneOn (seriesV ψ (omoTransform θ) (ProbabilityTheory.cdf μ₀) x) (Ioi 0)) := by
  rcases cdf_trichotomy μ₀ x with h0 | h1 | hmem
  · exact Or.inr (Or.inl fun _ _ ↦ by rw [omoTransform_zero hθ h0, sub_zero])
  · exact Or.inl fun a ha ↦ by rw [omoTransform_one hθ (mem_Ioi.mp ha) h1, sub_self]
  · refine Or.inr (Or.inr ⟨fun a ha ↦ ?_,
      fun a ha ↦ (hasDerivAt_omoTransform_div (mem_Ioi.mp ha) hmem).differentiableAt,
      hV x hmem⟩)
    rw [one_sub_omoTransform (mem_Ioi.mp ha) ⟨hmem.1.le, hmem.2.le⟩]
    exact omoSurvival_mem_Ioo (mem_Ioi.mp ha) hmem

/-- **Proposition (`omo.tex:15-17`, Parallel coordinatewise oMO)**: with oMO marginals sharing
`θ > 0`, parameters `0 < α_i ≤ β_i`, and Archimedean copula generators satisfying super-additivity
of `φ₂ ∘ ψ₁`, the parallel system satisfies `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem omo_parallel_stochDom_of_le {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ ψ₁))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hαβ : ∀ i, α i ≤ β i) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw ψ₂ hψ₂ (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  parallel_stochDom_of_le_of_monotone hψ₁ hψ₂ hα hβ hαβ
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (fun x ↦ monotoneOn_omoTransform θ
      ⟨ProbabilityTheory.cdf_nonneg μ₀ x, ProbabilityTheory.cdf_le_one μ₀ x⟩)
    hsup

end ParallelCoordinatewise

/-! ### 2. Proposition `prop:parallel`: Parallel Majorization Dominance for oMO -/

section ParallelMajorization

private lemma parallelV_clayton_omo {γ₂ θ β : ℝ} {F : ℝ → ℝ} {x : ℝ} (hγ₂ : 0 < γ₂)
    (hβ : 0 < β) (hF : F x ∈ Ioo (0 : ℝ) 1) :
    parallelV (claytonGen γ₂) (omoTransform θ) F x β =
      -(((1 - F x) / F x) ^ θ * ((omoTransform θ β F x) ^ (1 - γ₂) / β ^ 2)) := by
  have hT_mem := omoTransform_mem_Ioo (θ := θ) hβ hF
  rw [parallelV_apply, (hasDerivAt_omoTransform hβ hF).deriv,
    deriv_claytonGen_archimedeanInv hγ₂ hT_mem]
  have hpow : (omoTransform θ β F x) ^ 2 / (omoTransform θ β F x) ^ (γ₂ + 1) =
      (omoTransform θ β F x) ^ (1 - γ₂) := by
    rw [← Real.rpow_two (omoTransform θ β F x), ← Real.rpow_sub hT_mem.1]; congr 1; ring
  have hden : (omoTransform θ β F x) ^ (γ₂ + 1) ≠ 0 := (Real.rpow_pos_of_pos hT_mem.1 _).ne'
  rw [← hpow]; field_simp [hβ.ne', hden]

private lemma monotoneOn_parallelV_clayton_omo {γ₂ θ : ℝ} {F : ℝ → ℝ} {x : ℝ} (hγ₂ : 0 < γ₂)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (parallelV (claytonGen γ₂) (omoTransform θ) F x) (Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  have hβ₁_pos : 0 < β₁ := mem_Ioi.mp hβ₁
  have hβ₂_pos : 0 < β₂ := mem_Ioi.mp hβ₂
  rw [parallelV_clayton_omo hγ₂ hβ₁_pos hF, parallelV_clayton_omo hγ₂ hβ₂_pos hF]
  refine neg_le_neg (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (div_nonneg (by linarith [hF.2]) hF.1.le) θ))
  rcases le_total γ₂ 1 with hγ_le | hγ_ge
  · have ha : 0 < (F x) ^ θ := Real.rpow_pos_of_pos hF.1 θ
    have hb : 0 < (1 - F x) ^ θ := Real.rpow_pos_of_pos (by linarith [hF.2]) θ
    have hrew : ∀ b : ℝ, 0 < b →
        (omoTransform θ b F x) ^ (1 - γ₂) / b ^ 2 =
          ((F x) ^ θ) ^ (1 - γ₂) /
            (b ^ (1 + γ₂) * (b * (F x) ^ θ + (1 - F x) ^ θ) ^ (1 - γ₂)) := fun b hb_pos ↦ by
      have hD : 0 < b * (F x) ^ θ + (1 - F x) ^ θ := by positivity
      have hb_pow : b ^ (1 - γ₂) / b ^ 2 = (b ^ (1 + γ₂))⁻¹ := by
        rw [← Real.rpow_two b, ← Real.rpow_sub hb_pos, ← Real.rpow_neg hb_pos.le]; congr 1; ring
      rw [omoTransform_apply, Real.div_rpow (mul_pos hb_pos ha).le hD.le,
        Real.mul_rpow hb_pos.le ha.le, div_right_comm, mul_div_right_comm, hb_pow]
      have h1 : (b * (F x) ^ θ + (1 - F x) ^ θ) ^ (1 - γ₂) ≠ 0 :=
        (Real.rpow_pos_of_pos hD _).ne'
      have h2 : b ^ (1 + γ₂) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
      field_simp [h1, h2]
    rw [hrew β₁ hβ₁_pos, hrew β₂ hβ₂_pos]
    have hD₁ : 0 < β₁ * (F x) ^ θ + (1 - F x) ^ θ := by positivity
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg ha.le _)
      (mul_pos (Real.rpow_pos_of_pos hβ₁_pos _) (Real.rpow_pos_of_pos hD₁ _))
      (mul_le_mul (Real.rpow_le_rpow hβ₁_pos.le hle (by linarith))
        (Real.rpow_le_rpow hD₁.le (by nlinarith) (by linarith))
        (Real.rpow_nonneg hD₁.le _) (Real.rpow_nonneg hβ₂_pos.le _))
  · have hT₁ := omoTransform_mem_Ioo (θ := θ) hβ₁_pos hF
    have hT_le := monotoneOn_omoTransform θ ⟨hF.1.le, hF.2.le⟩ hβ₁ hβ₂ hle
    exact div_le_div₀ (Real.rpow_nonneg hT₁.1.le _)
      (Real.rpow_le_rpow_of_nonpos hT₁.1 hT_le (by linarith))
      (sq_pos_of_pos hβ₁_pos) (by nlinarith)

/-- **Proposition `prop:parallel` (part 1, `omo.tex:19-24`, Clayton)**: for oMO marginals sharing
`θ > 0`, majorization `β ≺ α` (`α ⪰^m β`), `ψ₂ = claytonGen γ₂` with `γ₂ > 0` (generalizing the
source's `γ₂ ≥ 1`), and `φ₂ ∘ ψ₁` super-additive, we have `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem omo_parallel_clayton_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv (claytonGen γ₂) ∘ ψ₁))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (claytonGen γ₂) (isArchimedeanGenerator_claytonGen hψ₁.two_le hγ₂)
        (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  parallel_stochDom_of_majorizedBy hψ₁ (isArchimedeanGenerator_claytonGen hψ₁.two_le hγ₂)
    (d := 3) le_rfl
    (isDMonotoneOn_Ioi_of_isCompletelyMonotoneOnIoi (by omega)
      (isContinuousCompletelyMonotoneOnIoi_claytonGen hγ₂).isCompletelyMonotoneOnIoi)
    hsup (convex_Ioi 0) hα hβ hmaj
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (omo_parallel_reg hθ μ₀ (claytonGen γ₂) fun _ hF ↦ monotoneOn_parallelV_clayton_omo hγ₂ hF)

private lemma monotoneOn_parallelV_frank_omo {γ₂ θ : ℝ} {F : ℝ → ℝ} {x : ℝ} (hγ₂ : 0 < γ₂)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (parallelV (frankGen γ₂) (omoTransform θ) F x) (Ioi 0) := by
  have ha : 0 < (F x) ^ θ := Real.rpow_pos_of_pos hF.1 θ
  have hb : 0 < (1 - F x) ^ θ := Real.rpow_pos_of_pos (by linarith [hF.2]) θ
  have hV : ∀ b : ℝ, 0 < b →
      parallelV (frankGen γ₂) (omoTransform θ) F x b =
        -(γ₂ * (F x) ^ θ * (1 - F x) ^ θ /
          ((Real.exp (γ₂ * omoTransform θ b F x) - 1) *
            (b * (F x) ^ θ + (1 - F x) ^ θ) ^ 2)) := fun b hb_pos ↦ by
    have hT_mem := omoTransform_mem_Ioo (θ := θ) hb_pos hF
    rw [parallelV_apply, (hasDerivAt_omoTransform_div hb_pos hF).deriv,
      deriv_frankGen_archimedeanInv hγ₂.ne' (isArchimedeanGenerator_frankGen le_rfl hγ₂) hT_mem]
    have hexp_gt : 1 < Real.exp (γ₂ * omoTransform θ b F x) :=
      Real.one_lt_exp_iff.mpr (mul_pos hγ₂ hT_mem.1)
    have hD : b * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 := by positivity
    rw [show 1 - Real.exp (γ₂ * omoTransform θ b F x) =
      -(Real.exp (γ₂ * omoTransform θ b F x) - 1) by ring]
    field_simp [hγ₂.ne', (by linarith : Real.exp (γ₂ * omoTransform θ b F x) - 1 ≠ 0), hD]
  intro β₁ hβ₁ β₂ hβ₂ hle
  have hβ₁_pos : 0 < β₁ := mem_Ioi.mp hβ₁
  have hβ₂_pos : 0 < β₂ := mem_Ioi.mp hβ₂
  rw [hV β₁ hβ₁_pos, hV β₂ hβ₂_pos]
  have hT₁ := omoTransform_mem_Ioo (θ := θ) hβ₁_pos hF
  have hT_le := monotoneOn_omoTransform θ ⟨hF.1.le, hF.2.le⟩ hβ₁ hβ₂ hle
  have he₁ : 0 < Real.exp (γ₂ * omoTransform θ β₁ F x) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hγ₂ hT₁.1))
  have he_le : Real.exp (γ₂ * omoTransform θ β₁ F x) - 1 ≤
      Real.exp (γ₂ * omoTransform θ β₂ F x) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT_le hγ₂.le)) 1
  have hD₁ : 0 < β₁ * (F x) ^ θ + (1 - F x) ^ θ := by positivity
  have hD_le : (β₁ * (F x) ^ θ + (1 - F x) ^ θ) ^ 2 ≤
      (β₂ * (F x) ^ θ + (1 - F x) ^ θ) ^ 2 :=
    pow_le_pow_left₀ hD₁.le (by nlinarith) 2
  exact neg_le_neg (div_le_div_of_nonneg_left (by positivity)
    (mul_pos he₁ (sq_pos_of_pos hD₁))
    (mul_le_mul he_le hD_le (sq_nonneg _) (he₁.le.trans he_le)))

/-- **Proposition `prop:parallel` (part 2, `omo.tex:19-26`, Frank `γ₂ > 0`)**: for oMO marginals
sharing `θ > 0`, majorization `β ≺ α` (`α ⪰^m β`), `ψ₂ = frankGen γ₂` with `γ₂ > 0`, and `φ₂ ∘ ψ₁`
super-additive, we have `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem omo_parallel_frank_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : 0 < γ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv (frankGen γ₂) ∘ ψ₁))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (frankGen γ₂) (isArchimedeanGenerator_frankGen hψ₁.two_le hγ₂)
        (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  parallel_stochDom_of_majorizedBy hψ₁ (isArchimedeanGenerator_frankGen hψ₁.two_le hγ₂)
    (d := 3) le_rfl (isDMonotoneOn_frankGen (by omega) hγ₂)
    hsup (convex_Ioi 0) hα hβ hmaj
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (omo_parallel_reg hθ μ₀ (frankGen γ₂) fun _ hF ↦ monotoneOn_parallelV_frank_omo hγ₂ hF)

private lemma monotoneOn_parallelV_indep_omo {θ : ℝ} {F : ℝ → ℝ} {x : ℝ}
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (parallelV expLaplaceGen (omoTransform θ) F x) (Ioi 0) := by
  have ha : 0 < (F x) ^ θ := Real.rpow_pos_of_pos hF.1 θ
  have hb : 0 < (1 - F x) ^ θ := Real.rpow_pos_of_pos (by linarith [hF.2]) θ
  have hV : ∀ b : ℝ, 0 < b →
      parallelV expLaplaceGen (omoTransform θ) F x b =
        -((1 - F x) ^ θ / (b * (b * (F x) ^ θ + (1 - F x) ^ θ))) := fun b hb_pos ↦ by
    rw [parallelV_apply, (hasDerivAt_omoTransform_div hb_pos hF).deriv,
      deriv_expLaplaceGen_archimedeanInv (omoTransform_mem_Ioo hb_pos hF), omoTransform_apply]
    have hD : b * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 := by positivity
    field_simp [hb_pos.ne', ha.ne', hD]
  intro β₁ hβ₁ β₂ hβ₂ hle
  have hβ₁_pos : 0 < β₁ := mem_Ioi.mp hβ₁
  have hβ₂_pos : 0 < β₂ := mem_Ioi.mp hβ₂
  rw [hV β₁ hβ₁_pos, hV β₂ hβ₂_pos]
  exact neg_le_neg (div_le_div_of_nonneg_left hb.le (by positivity)
    (mul_le_mul hle (by nlinarith) (by positivity) hβ₂_pos.le))

/-- **Proposition `prop:parallel` (part 2, `γ₂ = 0` Independence limit, `omo.tex:19-26`)**: for oMO
marginals sharing `θ > 0`, majorization `β ≺ α` (`α ⪰^m β`), `ψ₂ = expLaplaceGen`, and `φ₂ ∘ ψ₁`
super-additive, we have `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem omo_parallel_indep_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁)
    (hsup : IsSuperadditiveOnIci (archimedeanInv expLaplaceGen ∘ ψ₁))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hψ₁.two_le)
        (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  parallel_stochDom_of_majorizedBy hψ₁ (isArchimedeanGenerator_expLaplaceGen hψ₁.two_le)
    (d := 3) le_rfl (isArchimedeanGenerator_expLaplaceGen (d := 3) (by omega)).isDMonotoneOn
    hsup (convex_Ioi 0) hα hβ hmaj
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (omo_parallel_reg hθ μ₀ expLaplaceGen fun _ hF ↦ monotoneOn_parallelV_indep_omo hF)

private lemma monotoneOn_parallelV_gumbel_omo {γ₂ θ : ℝ} {F : ℝ → ℝ} {x : ℝ} (hγ₂ : 1 ≤ γ₂)
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (parallelV (gumbelGen γ₂) (omoTransform θ) F x) (Ioi 0) := by
  have hγ₂_pos : 0 < γ₂ := by linarith
  have ha : 0 < (F x) ^ θ := Real.rpow_pos_of_pos hF.1 θ
  have hb : 0 < (1 - F x) ^ θ := Real.rpow_pos_of_pos (by linarith [hF.2]) θ
  have hV : ∀ b : ℝ, 0 < b →
      parallelV (gumbelGen γ₂) (omoTransform θ) F x b =
        -(γ₂ * ((1 - F x) / F x) ^ θ *
          (((F x) ^ θ / (b * (b * (F x) ^ θ + (1 - F x) ^ θ))) *
            (-Real.log (omoTransform θ b F x)) ^ (γ₂ - 1))) := fun b hb_pos ↦ by
    have hT_mem := omoTransform_mem_Ioo (θ := θ) hb_pos hF
    have hlog_pos : 0 < -Real.log (omoTransform θ b F x) :=
      neg_pos.mpr (Real.log_neg hT_mem.1 hT_mem.2)
    have hinv : ((-Real.log (omoTransform θ b F x)) ^ (1 - γ₂))⁻¹ =
        (-Real.log (omoTransform θ b F x)) ^ (γ₂ - 1) := by
      rw [← Real.rpow_neg hlog_pos.le]; congr 1; ring
    have hfac1 : omoTransform θ b F x / b ^ 2 =
        (F x) ^ θ / (b * (b * (F x) ^ θ + (1 - F x) ^ θ)) := by
      have hD : b * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 := by positivity
      rw [omoTransform_apply]; field_simp [hb_pos.ne', hD]
    rw [parallelV_apply, (hasDerivAt_omoTransform hb_pos hF).deriv,
      deriv_gumbelGen_archimedeanInv hγ₂ hT_mem, ← hfac1, ← hinv]
    have hp_ne : (-Real.log (omoTransform θ b F x)) ^ (1 - γ₂) ≠ 0 :=
      (Real.rpow_pos_of_pos hlog_pos _).ne'
    field_simp [hγ₂_pos.ne', hb_pos.ne', hT_mem.1.ne', hp_ne]
  intro β₁ hβ₁ β₂ hβ₂ hle
  have hβ₁_pos : 0 < β₁ := mem_Ioi.mp hβ₁
  have hβ₂_pos : 0 < β₂ := mem_Ioi.mp hβ₂
  rw [hV β₁ hβ₁_pos, hV β₂ hβ₂_pos]
  refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hγ₂_pos.le
    (Real.rpow_nonneg (div_nonneg (by linarith [hF.2]) hF.1.le) θ)))
  have hT₁ := omoTransform_mem_Ioo (θ := θ) hβ₁_pos hF
  have hT₂ := omoTransform_mem_Ioo (θ := θ) hβ₂_pos hF
  have hlog₂_pos : 0 < -Real.log (omoTransform θ β₂ F x) :=
    neg_pos.mpr (Real.log_neg hT₂.1 hT₂.2)
  have hfac1 : (F x) ^ θ / (β₂ * (β₂ * (F x) ^ θ + (1 - F x) ^ θ)) ≤
      (F x) ^ θ / (β₁ * (β₁ * (F x) ^ θ + (1 - F x) ^ θ)) :=
    div_le_div_of_nonneg_left ha.le (by positivity)
      (mul_le_mul hle (by nlinarith) (by positivity) hβ₂_pos.le)
  have hfac2 : (-Real.log (omoTransform θ β₂ F x)) ^ (γ₂ - 1) ≤
      (-Real.log (omoTransform θ β₁ F x)) ^ (γ₂ - 1) :=
    Real.rpow_le_rpow hlog₂_pos.le
      (neg_le_neg (Real.log_le_log hT₁.1 (monotoneOn_omoTransform θ ⟨hF.1.le, hF.2.le⟩
        hβ₁ hβ₂ hle))) (by linarith)
  exact mul_le_mul hfac1 hfac2 (Real.rpow_nonneg hlog₂_pos.le _) (by positivity)

/-- **Proposition `prop:parallel` (part 3, `omo.tex:19-28`, Gumbel)**: for oMO marginals sharing
`θ > 0`, majorization `β ≺ α` (`α ⪰^m β`), `ψ₂ = gumbelGen γ₂` with `γ₂ ≥ 1`, and `φ₂ ∘ ψ₁`
super-additive, we have `Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem omo_parallel_gumbel_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : 1 ≤ γ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv (gumbelGen γ₂) ∘ ψ₁))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (gumbelGen γ₂) (isArchimedeanGenerator_gumbelGen hψ₁.two_le hγ₂)
        (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  parallel_stochDom_of_majorizedBy hψ₁ (isArchimedeanGenerator_gumbelGen hψ₁.two_le hγ₂)
    (d := 3) le_rfl (isDMonotoneOn_gumbelGen (by omega) hγ₂)
    hsup (convex_Ioi 0) hα hβ hmaj
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (omo_parallel_reg hθ μ₀ (gumbelGen γ₂) fun _ hF ↦ monotoneOn_parallelV_gumbel_omo hγ₂ hF)

private lemma monotoneOn_parallelV_amh_omo {n : ℕ} {γ₂ θ : ℝ} {F : ℝ → ℝ} {x : ℝ}
    (hγ₂ : γ₂ ∈ Ioo (-1 : ℝ) 1) (hψ₂ : IsArchimedeanGenerator n (amhGen γ₂))
    (hF : F x ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (parallelV (amhGen γ₂) (omoTransform θ) F x) (Ioi 0) := by
  have ha : 0 < (F x) ^ θ := Real.rpow_pos_of_pos hF.1 θ
  have hb : 0 < (1 - F x) ^ θ := Real.rpow_pos_of_pos (by linarith [hF.2]) θ
  have h1g : 0 < 1 - γ₂ := sub_pos.mpr hγ₂.2
  have hV : ∀ b : ℝ, 0 < b →
      parallelV (amhGen γ₂) (omoTransform θ) F x b =
        -((1 - γ₂) * (1 - F x) ^ θ /
          (b * (b * (F x) ^ θ + (1 - γ₂) * (1 - F x) ^ θ))) := fun b hb_pos ↦ by
    rw [parallelV_apply, (hasDerivAt_omoTransform_div hb_pos hF).deriv,
      deriv_amhGen_archimedeanInv hγ₂ hψ₂ (omoTransform_mem_Ioo hb_pos hF), omoTransform_apply]
    have hD : b * (F x) ^ θ + (1 - F x) ^ θ ≠ 0 := by positivity
    have hD2 : b * (F x) ^ θ + (1 - γ₂) * (1 - F x) ^ θ ≠ 0 := by positivity
    have hmid : 1 - γ₂ + γ₂ * (b * (F x) ^ θ / (b * (F x) ^ θ + (1 - F x) ^ θ)) =
        (b * (F x) ^ θ + (1 - γ₂) * (1 - F x) ^ θ) / (b * (F x) ^ θ + (1 - F x) ^ θ) := by
      field_simp [hD]; ring
    rw [hmid]; field_simp [hb_pos.ne', ha.ne', h1g.ne', hD, hD2]
  intro β₁ hβ₁ β₂ hβ₂ hle
  have hβ₁_pos : 0 < β₁ := mem_Ioi.mp hβ₁
  have hβ₂_pos : 0 < β₂ := mem_Ioi.mp hβ₂
  rw [hV β₁ hβ₁_pos, hV β₂ hβ₂_pos]
  exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul hle (by nlinarith) (by positivity) hβ₂_pos.le))

/-- **Proposition `prop:parallel` (part 4, `omo.tex:19-31`, AMH on `(-1, 1)`)**: for oMO marginals
sharing `θ > 0`, majorization `β ≺ α` (`α ⪰^m β`), `ψ₂ = amhGen γ₂` with `γ₂ ∈ (-1, 1)` generating
an `n`-copula and `d`-monotone (`d ≥ 3`), and `φ₂ ∘ ψ₁` super-additive, we have
`Y_{n:n}(β) ≤_{st} X_{n:n}(α)`. -/
theorem omo_parallel_amh_stochDom_of_majorizedBy {n d : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂ : γ₂ ∈ Ioo (-1 : ℝ) 1)
    (hψ₂ : IsArchimedeanGenerator n (amhGen γ₂)) (hd : 3 ≤ d)
    (hψ₂_d : IsDMonotoneOn d (Ioi 0) (amhGen γ₂))
    (hsup : IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ ψ₁))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (amhGen γ₂) hψ₂ (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  parallel_stochDom_of_majorizedBy hψ₁ hψ₂ hd hψ₂_d hsup (convex_Ioi 0) hα hβ hmaj
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (omo_parallel_reg hθ μ₀ (amhGen γ₂) fun _ hF ↦ monotoneOn_parallelV_amh_omo hγ₂ hψ₂ hF)

/-- Specialization of `omo_parallel_amh_stochDom_of_majorizedBy` to the completely monotone AMH
regime `0 ≤ γ₂ < 1`, where `n`-dimensional generation and `3`-monotonicity hold automatically. -/
theorem omo_parallel_amh_nonneg_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₁ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) {γ₂ : ℝ} (hγ₂0 : 0 ≤ γ₂) (hγ₂1 : γ₂ < 1)
    (hsup : IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ ψ₁))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (amhGen γ₂) (isArchimedeanGenerator_amhGen hψ₁.two_le hγ₂0 hγ₂1)
        (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (parallelSystemLaw ψ₁ hψ₁ (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  omo_parallel_amh_stochDom_of_majorizedBy hψ₁ ⟨by linarith, hγ₂1⟩
    (isArchimedeanGenerator_amhGen hψ₁.two_le hγ₂0 hγ₂1) (d := 3) le_rfl
    (isDMonotoneOn_amhGen (by omega) hγ₂0 hγ₂1) hsup hθ hα hβ hmaj

end ParallelMajorization

/-! ### 3. Repaired Non-Gumbel Example (`omo.tex:129-135`, Bernstein Generator) -/

section RepairedSqrtDriftExample

/-- Completely monotone Bernstein-generated Archimedean generator
`ψ₁(t) = exp (-t - c * t^(1/2))` (`c > 0`), repairing the non-completely-monotone quadratic
exponent `exp (-t - c * t^2)` in `omo.tex:129-135`. -/
noncomputable def sqrtDriftGen (c t : ℝ) : ℝ :=
  Real.exp (-t - c * t ^ ((1 : ℝ) / 2))

/-- Definitional unfolding of `sqrtDriftGen`. -/
theorem sqrtDriftGen_def (c : ℝ) :
    sqrtDriftGen c = fun t ↦ Real.exp (-t - c * t ^ ((1 : ℝ) / 2)) := by rfl

/-- Pointwise evaluation of `sqrtDriftGen`. -/
@[simp]
theorem sqrtDriftGen_apply (c t : ℝ) :
    sqrtDriftGen c t = Real.exp (-t - c * t ^ ((1 : ℝ) / 2)) := by rfl

/-- Boundary normalization `sqrtDriftGen c 0 = 1`. -/
theorem sqrtDriftGen_zero (c : ℝ) : sqrtDriftGen c 0 = 1 := by
  simp [sqrtDriftGen_apply]

/-- Decay `sqrtDriftGen c t → 0` as `t → ∞` for `c ≥ 0`. -/
theorem tendsto_sqrtDriftGen_atTop {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (sqrtDriftGen c) atTop (𝓝 0) := by
  have hsum : Tendsto (fun t : ℝ ↦ t + c * t ^ ((1 : ℝ) / 2)) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, fun t ht ↦
      le_add_of_nonneg_right (mul_nonneg hc (Real.rpow_nonneg ht _))⟩) tendsto_id
  have hneg : Tendsto (fun t : ℝ ↦ -t - c * t ^ ((1 : ℝ) / 2)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hsum).congr fun t ↦ by dsimp only [Function.comp_apply]; ring
  rw [sqrtDriftGen_def]
  exact Real.tendsto_exp_atBot.comp hneg

/-- For every `c > 0`, `sqrtDriftGen c` is continuous on `[0, ∞)` and completely monotone on
`(0, ∞)`, since `t ↦ t + c * t^(1/2)` is a Bernstein function. -/
theorem isContinuousCompletelyMonotoneOnIoi_sqrtDriftGen {c : ℝ} (hc : 0 < c) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (sqrtDriftGen c) := by
  have hB : TauCeti.IsBernsteinFunction (fun t : ℝ ↦ t + c * t ^ ((1 : ℝ) / 2)) :=
    TauCeti.isBernsteinFunction_id.add
      ((TauCeti.isBernsteinFunction_rpow (by norm_num) (by norm_num)).smul hc.le)
  have heq : sqrtDriftGen c = fun t : ℝ ↦ Real.exp (-1 * (t + c * t ^ ((1 : ℝ) / 2))) := by
    ext t; rw [sqrtDriftGen_apply]; congr 1; ring
  rw [heq]
  exact hB.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul zero_le_one

/-- For every `d ≥ 2` and `c > 0`, `sqrtDriftGen c` is a valid `d`-dimensional Archimedean
generator. -/
theorem isArchimedeanGenerator_sqrtDriftGen {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    IsArchimedeanGenerator d (sqrtDriftGen c) :=
  isArchimedeanGenerator_of_isContinuousCompletelyMonotoneOnIoi hd (sqrtDriftGen_zero c)
    (tendsto_sqrtDriftGen_atTop hc.le) (isContinuousCompletelyMonotoneOnIoi_sqrtDriftGen hc)

/-- Closed-form composition `(φ_{Gu(γ₂)} ∘ sqrtDriftGen c)(t) = (t + c * t^(1/2)) ^ γ₂` for
`c > 0`, `γ₂ ≥ 1`, and `t ≥ 0`. -/
theorem gumbelInv_comp_sqrtDriftGen_eq {c γ₂ t : ℝ} (hc : 0 < c) (hγ₂ : 1 ≤ γ₂) (ht : 0 ≤ t) :
    (archimedeanInv (gumbelGen γ₂) ∘ sqrtDriftGen c) t =
      (t + c * t ^ ((1 : ℝ) / 2)) ^ γ₂ := by
  have hle : -t - c * t ^ ((1 : ℝ) / 2) ≤ 0 := by
    have hnn : 0 ≤ c * t ^ ((1 : ℝ) / 2) := mul_nonneg hc.le (Real.rpow_nonneg ht _)
    linarith
  have hmem : sqrtDriftGen c t ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr hle⟩
  rw [Function.comp_apply, archimedeanInv_gumbelGen hγ₂ hmem, sqrtDriftGen_apply, Real.log_exp]
  congr 1; ring

/-- **Repaired Example (`omo.tex:129-135`)**: for `c > 0` and `γ₂ ≥ 2`, the composite
`archimedeanInv (gumbelGen γ₂) ∘ sqrtDriftGen c` is super-additive on `[0, ∞)`. -/
theorem isSuperadditiveOnIci_gumbelInv_comp_sqrtDriftGen {c γ₂ : ℝ} (hc : 0 < c) (hγ₂ : 2 ≤ γ₂) :
    IsSuperadditiveOnIci (archimedeanInv (gumbelGen γ₂) ∘ sqrtDriftGen c) := by
  let h : ℝ → ℝ := fun t ↦ (t + c * t ^ ((1 : ℝ) / 2)) ^ γ₂
  have hh0 : h 0 = 0 := by simp [h, Real.zero_rpow (by linarith : γ₂ ≠ 0)]
  have hh_cont : ContinuousOn h (Ici 0) :=
    ((continuous_id.add (continuous_const.mul
      (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))).rpow_const
      fun _ ↦ Or.inr (by linarith)).continuousOn
  have hh_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt h (γ₂ * ((t ^ ((1 : ℝ) / 2)) ^ (γ₂ - 2) *
        ((t ^ ((1 : ℝ) / 2) + c) ^ (γ₂ - 1) * (t ^ ((1 : ℝ) / 2) + c / 2)))) t := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    set s : ℝ := t ^ ((1 : ℝ) / 2)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
    have hs_sq : s * s = t := by dsimp only [s]; rw [← Real.rpow_add ht_pos]; norm_num
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2))
        (((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2 - 1)) t := by
      simpa using (hasDerivAt_id t).rpow_const (p := (1 : ℝ) / 2) (Or.inl ht_pos.ne')
    have hinner := (hasDerivAt_id t).add (hpow.const_mul c)
    have hcomp := hinner.rpow_const (p := γ₂) (Or.inl (by positivity : t + c * s ≠ 0))
    refine hcomp.congr_deriv ?_
    dsimp only [Pi.add_apply, id_eq]
    have hinv_s : t ^ ((1 : ℝ) / 2 - 1) = s⁻¹ := by
      dsimp only [s]; rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num,
        Real.rpow_neg ht_pos.le]
    have hbase_eq : t + c * s = s * (s + c) := by rw [← hs_sq]; ring
    have hs_pow : s ^ (γ₂ - 1) * s⁻¹ = s ^ (γ₂ - 2) := by
      rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]; congr 1; ring
    rw [hinv_s, hbase_eq, Real.mul_rpow hs_pos.le (by linarith), ← hs_pow]
    field_simp [hs_pos.ne']
  have hconv : ConvexOn ℝ (Ici 0) h := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hh_cont
      (by
        rw [interior_Ici]
        exact fun t ht ↦ (hh_deriv t ht).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro t₁ ht₁ t₂ ht₂ hle
    rw [(hh_deriv t₁ ht₁).deriv, (hh_deriv t₂ ht₂).deriv]
    set s₁ : ℝ := t₁ ^ ((1 : ℝ) / 2)
    set s₂ : ℝ := t₂ ^ ((1 : ℝ) / 2)
    have hs₁_pos : 0 < s₁ := Real.rpow_pos_of_pos (mem_Ioi.mp ht₁) _
    have hs_le : s₁ ≤ s₂ := Real.rpow_le_rpow (mem_Ioi.mp ht₁).le hle (by norm_num)
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (Real.rpow_le_rpow hs₁_pos.le hs_le (by linarith))
      (mul_le_mul (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) (by linarith)
        (by linarith) (Real.rpow_nonneg (by linarith) _))
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))
      (Real.rpow_nonneg (hs₁_pos.le.trans hs_le) _)) (by linarith)
  have hsup_h := isSuperadditiveOnIci_of_convexOn hconv hh0.le
  rw [isSuperadditiveOnIci_iff]
  intro x y hx hy
  rw [gumbelInv_comp_sqrtDriftGen_eq hc (by linarith) hx,
    gumbelInv_comp_sqrtDriftGen_eq hc (by linarith) hy,
    gumbelInv_comp_sqrtDriftGen_eq hc (by linarith) (add_nonneg hx hy)]
  exact isSuperadditiveOnIci_iff.mp hsup_h hx hy

/-- End-to-end parallel majorization comparison for the repaired Bernstein generator
`ψ₁ = sqrtDriftGen c` (`c > 0`) against the Gumbel copula `ψ₂ = gumbelGen γ₂` (`γ₂ ≥ 2`). -/
theorem omo_parallel_sqrtDrift_gumbel_stochDom {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {c γ₂ : ℝ} (hc : 0 < c) (hγ₂ : 2 ≤ γ₂)
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy β α) :
    ProbabilityTheory.IsStochasticallyDominated
      (parallelSystemLaw (gumbelGen γ₂)
        (isArchimedeanGenerator_gumbelGen hn (by linarith))
        (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (parallelSystemLaw (sqrtDriftGen c)
        (isArchimedeanGenerator_sqrtDriftGen hn hc)
        (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  omo_parallel_gumbel_stochDom_of_majorizedBy
    (isArchimedeanGenerator_sqrtDriftGen hn hc) (by linarith)
    (isSuperadditiveOnIci_gumbelInv_comp_sqrtDriftGen hc hγ₂) hθ hα hβ hmaj

end RepairedSqrtDriftExample

/-! ### 4. Repaired Gumbel–AMH Example (`omo.tex:150-188`) -/

section RepairedGumbelAmhExample

/-- Closed-form composition
`(φ_{AMH(γ₂)} ∘ ψ_{Gu(α)})(t) = log ((1 - γ₂) * exp (t^(1/α)) + γ₂)`
for `γ₂ ∈ (0, 1)` and `t ≥ 0` (`omo.tex:154-157`). -/
theorem gumbel_amh_comp_eq {α γ₂ t : ℝ} (hγ₂ : γ₂ ∈ Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    (archimedeanInv (amhGen γ₂) ∘ gumbelGen α) t =
      Real.log ((1 - γ₂) * Real.exp (t ^ (1 / α)) + γ₂) := by
  have hgen := isArchimedeanGenerator_amhGen (d := 2) le_rfl hγ₂.1.le hγ₂.2
  have hmem : gumbelGen α t ∈ Ioc (0 : ℝ) 1 := by
    rw [gumbelGen_apply]
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg ht _))⟩
  rw [Function.comp_apply, archimedeanInv_amhGen ⟨by linarith [hγ₂.1], hγ₂.2⟩ hgen hmem,
    gumbelGen_apply]
  congr 1
  have hexp_ne : Real.exp (-(t ^ (1 / α))) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : Real.exp (t ^ (1 / α)) * Real.exp (-(t ^ (1 / α))) = 1 := by
    rw [← Real.exp_add]; simp
  field_simp [hexp_ne]
  linear_combination -(1 - γ₂) * hmul

/-- **Repaired Example (`omo.tex:150-188`)**: for `α ≥ 1` and `γ₂ ∈ (0, 1)`, the composite
`archimedeanInv (amhGen γ₂) ∘ gumbelGen α` is super-additive on `[0, ∞)` if and only if
`α = 1` (the independence case). -/
theorem gumbel_amh_superadditive_iff {α γ₂ : ℝ} (hα : 1 ≤ α) (hγ₂ : γ₂ ∈ Ioo (0 : ℝ) 1) :
    IsSuperadditiveOnIci (archimedeanInv (amhGen γ₂) ∘ gumbelGen α) ↔ α = 1 := by
  constructor
  · intro hsup
    by_contra hne
    have hα_gt : 1 < α := lt_of_le_of_ne hα (Ne.symm hne)
    set r : ℝ := 1 / α
    have hr_pos : 0 < r := one_div_pos.mpr (by linarith)
    have hr_lt : r < 1 := (div_lt_one (by linarith)).mpr hα_gt
    have h2r_gt : 1 < (2 : ℝ) ^ r := Real.one_lt_rpow one_lt_two hr_pos
    have h2r_lt : (2 : ℝ) ^ r < 2 := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr_lt
    set a : ℝ := 1 - γ₂
    have ha_pos : 0 < a := sub_pos.mpr hγ₂.2
    set s : ℝ := (max (Real.log (1 / a)) 0 + 1) / (2 - (2 : ℝ) ^ r)
    have hs_pos : 0 < s := div_pos (by linarith [le_max_right (Real.log (1 / a)) 0]) (by linarith)
    set x : ℝ := s ^ α
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hs_pos α
    have hxr : x ^ r = s := by
      dsimp only [x, r]
      rw [← Real.rpow_mul hs_pos.le, mul_one_div_cancel (by linarith : α ≠ 0), Real.rpow_one]
    have h2xr : (x + x) ^ r = (2 : ℝ) ^ r * s := by
      rw [← two_mul, Real.mul_rpow zero_le_two hx_pos.le, hxr]
    have hle := isSuperadditiveOnIci_iff.mp hsup hx_pos.le hx_pos.le
    rw [gumbel_amh_comp_eq hγ₂ hx_pos.le,
      gumbel_amh_comp_eq hγ₂ (add_nonneg hx_pos.le hx_pos.le), hxr, h2xr] at hle
    have harg1 : 0 < a * Real.exp s + γ₂ := by nlinarith [hγ₂.1, Real.exp_pos s]
    have harg2 : 0 < a * Real.exp ((2 : ℝ) ^ r * s) + γ₂ := by
      nlinarith [hγ₂.1, Real.exp_pos ((2 : ℝ) ^ r * s)]
    rw [← Real.log_mul harg1.ne' harg1.ne', Real.log_le_log_iff (mul_pos harg1 harg1) harg2] at hle
    have hmul_s : (2 - (2 : ℝ) ^ r) * s = max (Real.log (1 / a)) 0 + 1 := by
      dsimp only [s]; field_simp [(by linarith : 2 - (2 : ℝ) ^ r ≠ 0)]
    have hexp_diff : 1 / a < Real.exp ((2 - (2 : ℝ) ^ r) * s) := by
      rw [← Real.exp_log (one_div_pos.mpr ha_pos)]
      exact Real.exp_lt_exp.mpr (by rw [hmul_s]; linarith [le_max_left (Real.log (1 / a)) 0])
    have hexp_s : 1 / a < Real.exp s :=
      hexp_diff.trans (Real.exp_lt_exp.mpr (by nlinarith))
    have hterm1 : a * Real.exp ((2 : ℝ) ^ r * s) < a ^ 2 * Real.exp (2 * s) := by
      have h1 := mul_lt_mul_of_pos_left hexp_diff
        (mul_pos (sq_pos_of_pos ha_pos) (Real.exp_pos ((2 : ℝ) ^ r * s)))
      have hlhs : a ^ 2 * Real.exp ((2 : ℝ) ^ r * s) * (1 / a) =
          a * Real.exp ((2 : ℝ) ^ r * s) := by field_simp [ha_pos.ne']
      have hrhs : a ^ 2 * Real.exp ((2 : ℝ) ^ r * s) * Real.exp ((2 - (2 : ℝ) ^ r) * s) =
          a ^ 2 * Real.exp (2 * s) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rwa [hlhs, hrhs] at h1
    have h1_lt : 1 < a * Real.exp s := by
      have h1 := mul_lt_mul_of_pos_left hexp_s ha_pos
      rwa [mul_one_div_cancel ha_pos.ne'] at h1
    have hsq_exp : a ^ 2 * Real.exp (2 * s) = (a * Real.exp s) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
    nlinarith [hγ₂.1, sq_nonneg γ₂]
  · rintro rfl
    rw [gumbelGen_one_eq_expLaplaceGen]
    exact isSuperadditiveOnIci_archimedeanInv_amhGen_comp_expLaplaceGen hγ₂.1.le hγ₂.2

end RepairedGumbelAmhExample

/-! ### 5. Series Systems for oMO (`omo.tex:206-248`) -/

section SeriesSystems

/-- **Repaired Proposition (`omo.tex:206-208`, Series coordinatewise oMO)**: with oMO marginals
sharing `θ > 0`, parameters `0 < α_i ≤ β_i`, and Archimedean copula generators satisfying
super-additivity of `φ₁ ∘ ψ₂` (repaired from `φ₂ ∘ ψ₁`), we have
`Y_{1:n}(β) ≤_{st} X_{1:n}(α)`. -/
theorem omo_series_stochDom_of_le {n : ℕ} [NeZero n] {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IsArchimedeanGenerator n ψ₁) (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₁ ∘ ψ₂))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hαβ : ∀ i, α i ≤ β i) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (seriesSystemLaw ψ₁ hψ₁ (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  series_stochDom_of_le_of_monotone hψ₁ hψ₂ hα hβ hαβ
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (fun x ↦ monotoneOn_omoTransform θ
      ⟨ProbabilityTheory.cdf_nonneg μ₀ x, ProbabilityTheory.cdf_le_one μ₀ x⟩)
    hsup

private lemma antitoneOn_seriesV_of_deriv_neg_rpow {ψ : ℝ → ℝ} {γ₁ θ : ℝ} {F : ℝ → ℝ} {x : ℝ}
    (hγ₁_le : γ₁ ≤ 1) (hF : F x ∈ Ioo (0 : ℝ) 1)
    (hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, deriv ψ (archimedeanInv ψ u) = -(u ^ (γ₁ + 1))) :
    AntitoneOn (seriesV ψ (omoTransform θ) F x) (Ioi 0) := by
  have hV : ∀ b : ℝ, 0 < b →
      seriesV ψ (omoTransform θ) F x b =
        (omoSurvival θ b F x) ^ (1 - γ₁) * (F x / (1 - F x)) ^ θ := fun b hb_pos ↦ by
    have hS_mem := omoSurvival_mem_Ioo (θ := θ) hb_pos hF
    have hev : (fun t ↦ 1 - omoTransform θ t F x) =ᶠ[𝓝 b] fun t ↦ omoSurvival θ t F x :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hb_pos) fun t ht ↦
        one_sub_omoTransform ht ⟨hF.1.le, hF.2.le⟩
    rw [seriesV_apply, hev.deriv_eq, (hasDerivAt_omoSurvival hb_pos hF).deriv,
      one_sub_omoTransform hb_pos ⟨hF.1.le, hF.2.le⟩, hderiv _ hS_mem, neg_div_neg_eq,
      mul_div_right_comm, ← Real.rpow_two (omoSurvival θ b F x), ← Real.rpow_sub hS_mem.1]
    congr 2; ring
  intro β₁ hβ₁ β₂ hβ₂ hle
  rw [hV β₁ (mem_Ioi.mp hβ₁), hV β₂ (mem_Ioi.mp hβ₂)]
  have hS₂ := omoSurvival_mem_Ioo (θ := θ) (mem_Ioi.mp hβ₂) hF
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hS₂.1.le (antitoneOn_omoSurvival θ ⟨hF.1.le, hF.2.le⟩ hβ₁ hβ₂ hle)
      (by linarith))
    (Real.rpow_nonneg (div_nonneg hF.1.le (by linarith [hF.2])) θ)

/-- **Proposition `prop:seriesoMO` (`omo.tex:211-226`, positive Clayton `0 < γ₁ ≤ 1`)**: for oMO
marginals sharing `θ > 0`, majorization `α ≺ β` (`β ⪰^m α`), `ψ₁ = claytonGen γ₁` with
`0 < γ₁ ≤ 1`, and `φ₂ ∘ ψ₁` super-additive, we have `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem omo_series_clayton_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {γ₁ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₁_le : γ₁ ≤ 1) {ψ₂ : ℝ → ℝ} (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ claytonGen γ₁))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy α β) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw (claytonGen γ₁) (isArchimedeanGenerator_claytonGen hψ₂.two_le hγ₁)
        (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀)) :=
  series_stochDom_of_majorizedBy (isArchimedeanGenerator_claytonGen hψ₂.two_le hγ₁) hψ₂
    (d := 3) le_rfl
    (isDMonotoneOn_Ioi_of_isCompletelyMonotoneOnIoi (by omega)
      (isContinuousCompletelyMonotoneOnIoi_claytonGen hγ₁).isCompletelyMonotoneOnIoi)
    hsup (convex_Ioi 0) hα hβ hmaj
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (omo_series_reg hθ μ₀ (claytonGen γ₁) fun _ hF ↦
      antitoneOn_seriesV_of_deriv_neg_rpow hγ₁_le hF fun _ hu ↦
        deriv_claytonGen_archimedeanInv hγ₁ hu)

/-- **Proposition `prop:seriesoMO` (`omo.tex:211-226`, full `d`-monotone multivariate Clayton
range)**: for `3 ≤ d`, `n ≤ d`, nonzero `γ₁ ∈ [-1 / (d - 1), 1]`, `ψ₁ = claytonMultivariateGen γ₁`,
`φ₂ ∘ ψ₁` super-additive on the positive support `{x, y ≥ 0 | 0 < ψ₁ (x + y)}`, and `α ≺ β`
(`β ⪰^m α`), we have `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem omo_series_claytonMultivariate_stochDom_of_majorizedBy {n d : ℕ} [NeZero n]
    (hd : 3 ≤ d) (hnd : n ≤ d) {γ₁ : ℝ} (hγ₁_ne : γ₁ ≠ 0)
    (hγ₁_ge : -(1 / ((d : ℝ) - 1)) ≤ γ₁) (hγ₁_le : γ₁ ≤ 1)
    {ψ₂ : ℝ → ℝ} (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hsup : ∀ ⦃x y : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 < claytonMultivariateGen γ₁ (x + y) →
      archimedeanInv ψ₂ (claytonMultivariateGen γ₁ x) +
        archimedeanInv ψ₂ (claytonMultivariateGen γ₁ y) ≤
        archimedeanInv ψ₂ (claytonMultivariateGen γ₁ (x + y)))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy α β) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw (claytonMultivariateGen γ₁)
        ((isArchimedeanGenerator_claytonMultivariateGen (d := d) (by omega) hγ₁_ne
          hγ₁_ge).mono_order hψ₂.two_le hnd)
        (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hγ₁_ge_neg1 : -1 ≤ γ₁ := by
    have hdiv : 1 / ((d : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr hd1
    linarith
  exact series_stochDom_of_majorizedBy_on_pos
    ((isArchimedeanGenerator_claytonMultivariateGen (d := d) (by omega) hγ₁_ne
      hγ₁_ge).mono_order hψ₂.two_le hnd)
    hψ₂ hd (isDMonotoneOn_claytonMultivariateGen (by omega) hγ₁_ne hγ₁_ge)
    hsup (convex_Ioi 0) hα hβ hmaj
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (omo_series_reg hθ μ₀ (claytonMultivariateGen γ₁) fun _ hF ↦
      antitoneOn_seriesV_of_deriv_neg_rpow hγ₁_le hF fun _ hu ↦
        deriv_claytonMultivariateGen_archimedeanInv hγ₁_ne hγ₁_ge_neg1 hu)

/-- **Proposition `prop:seriesoMO` (`γ₁ = 0` Independence limit, `omo.tex:211-226`)**: for oMO
marginals sharing `θ > 0`, majorization `α ≺ β` (`β ⪰^m α`), `ψ₁ = expLaplaceGen`, and `φ₂ ∘ ψ₁`
super-additive, we have `X_{1:n}(α) ≤_{st} Y_{1:n}(β)`. -/
theorem omo_series_indep_stochDom_of_majorizedBy {n : ℕ} [NeZero n] {ψ₂ : ℝ → ℝ}
    (hψ₂ : IsArchimedeanGenerator n ψ₂)
    (hsup : IsSuperadditiveOnIci (archimedeanInv ψ₂ ∘ expLaplaceGen))
    {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ) {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hmaj : TauCeti.MajorizedBy α β) :
    ProbabilityTheory.IsStochasticallyDominated
      (seriesSystemLaw expLaplaceGen (isArchimedeanGenerator_expLaplaceGen hψ₂.two_le)
        (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀))
      (seriesSystemLaw ψ₂ hψ₂ (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀)) :=
  series_stochDom_of_majorizedBy (isArchimedeanGenerator_expLaplaceGen hψ₂.two_le) hψ₂
    (d := 3) le_rfl (isArchimedeanGenerator_expLaplaceGen (d := 3) (by omega)).isDMonotoneOn
    hsup (convex_Ioi 0) hα hβ hmaj
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (omo_series_reg hθ μ₀ expLaplaceGen fun _ hF ↦
      antitoneOn_seriesV_of_deriv_neg_rpow (γ₁ := 0) zero_le_one hF fun _ hu ↦ by
        rw [zero_add, Real.rpow_one, deriv_expLaplaceGen_archimedeanInv hu])

end SeriesSystems

/-! ### 6. `(n - k)`-out-of-`n` Systems for oMO (`omo.tex:280-282`) -/

section KOutOfNSystems

/-- **Proposition (`omo.tex:280-282`, `(n - k)`-out-of-`n` oMO)**: for `1 ≤ k ≤ n - 1`, oMO
marginals sharing `θ > 0`, parameters `0 < α_i ≤ β_i`, and a `d`-monotone `n`-dimensional
Archimedean generator `ψ` with `k + 3 ≤ d`, we have `X_{n-k:n}(β) ≤_{st} X_{n-k:n}(α)`. -/
theorem omo_kOutOfN_stochDom_of_le {n k d : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {ψ : ℝ → ℝ} (hψ : IsArchimedeanGenerator n ψ) (hd : k + 3 ≤ d)
    (hψ_d : IsDMonotoneOn d (Ioi 0) ψ) {μ₀ : Measure ℝ} {θ : ℝ} (hθ : 0 < θ)
    {α β : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (hαβ : ∀ i, α i ≤ β i) :
    ProbabilityTheory.IsStochasticallyDominated
      (kOutOfNSystemLaw k hk1 hkn ψ hψ (fun i ↦ omoLaw θ (β i) hθ (hβ i) μ₀))
      (kOutOfNSystemLaw k hk1 hkn ψ hψ (fun i ↦ omoLaw θ (α i) hθ (hα i) μ₀)) :=
  kOutOfN_stochDom_of_le_of_monotone hk1 hkn hψ hd hψ_d (convex_Ioi 0) hα hβ hαβ
    (fun i x ↦ cdf_omoLaw θ (α i) hθ (hα i) μ₀ x)
    (fun i x ↦ cdf_omoLaw θ (β i) hθ (hβ i) μ₀ x)
    (fun x ↦ monotoneOn_omoTransform θ
      ⟨ProbabilityTheory.cdf_nonneg μ₀ x, ProbabilityTheory.cdf_le_one μ₀ x⟩)
    fun x ↦ by
      rcases cdf_trichotomy μ₀ x with h0 | h1 | hmem
      · exact Or.inl fun _ _ ↦ omoTransform_zero hθ h0
      · exact Or.inr (Or.inl fun a ha ↦ omoTransform_one hθ (mem_Ioi.mp ha) h1)
      · exact Or.inr (Or.inr
          ⟨fun a ha ↦ omoTransform_mem_Ioo (mem_Ioi.mp ha) hmem,
           fun a ha ↦ (hasDerivAt_omoTransform_div (mem_Ioi.mp ha) hmem).differentiableAt⟩)

end KOutOfNSystems

end Papers.arxiv_2604_26026
