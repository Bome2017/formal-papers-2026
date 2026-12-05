module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Matthias Voigt, "Global
   $\mathcal{O}\left(k^{-2}\right)$ Convergence of Multilevel Gradient-Regularized Newton
   Methods", arXiv:2610.35195, https://arxiv.org/abs/2610.35195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2610_35195.Multilevel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multilevel Gradient-Regularized Newton Method: Conditional Rate and Finite Coarse Steps

Formalization under standard Lean axioms of the conditional global $\mathcal{O}(k^{-2})$
convergence rate of the multilevel gradient-regularized Newton method (MLRN) under an asymptotic
fine-iteration frequency lower bound, finiteness of the set of coarse iterations, and the
resulting global $\mathcal{O}(k^{-2})$ convergence rate for general restriction operators:

1. **Conditional $\mathcal{O}(k^{-2})$ rate under fine-iteration frequency**: three-regime
   multiplicative full-gradient bound `norm_grad_multilevelSeq_le_of_counts`, non-vacuity of the
   admissible frequency interval `frequencyThreshold_lt_one`, and `multilevel_conditional_rate`
   establishing $f(x_k) - f(x^*) = \mathcal{O}(k^{-2})$ whenever
   $|\mathcal{F}^{(\ell), k}| \ge a k$ eventually.
2. **Finiteness of coarse iterations and asymptotic rate**: zero-gradient emptiness
   `multilevelAllCoarse_eq_empty_of_gradSup_eq_zero` and
   `multilevelAllCoarseFinset_eq_empty_of_gradSup_eq_zero`, strict positivity of the uniform
   coarse objective decrease and cardinality bound `card_multilevelAllCoarseFinset_le`, finiteness
   `multilevel_finite_coarse` of $\mathcal{C}^{(\ell)}$, eventual fine-iteration frequency
   `eventually_fine_frequency_of_finite_coarse`, and `multilevel_unconditional_rate` for general
   restriction operators.

## Main declarations

- `Papers.arxiv_2610_35195.norm_grad_multilevelSeq_le_of_counts`: multiplicative full-gradient
  product bound across coarse, non-contractive fine, and contractive fine steps.
- `Papers.arxiv_2610_35195.frequencyThreshold_lt_one`: strict upper bound $< 1$ on the critical
  fine-iteration frequency threshold for $\theta < 2 / 3$.
- `Papers.arxiv_2610_35195.multilevel_conditional_rate`: conditional global
  $\mathcal{O}(k^{-2})$ convergence rate under $|\mathcal{F}^{(\ell), k}| \ge a k$ eventually.
- `Papers.arxiv_2610_35195.multilevelAllCoarse_eq_empty_of_gradSup_eq_zero`: emptiness of
  $\mathcal{C}^{(\ell)}$ when the sublevel gradient supremum vanishes and $\varepsilon > 0$.
- `Papers.arxiv_2610_35195.card_multilevelAllCoarseFinset_le`: strict positivity of $\delta$ and
  explicit upper bound $|\mathcal{C}^{(\ell), k}| \le (f(x_0) - f(x^*)) / \delta$ when
  $\mathrm{gradSup}\, f\, x_0 > 0$.
- `Papers.arxiv_2610_35195.multilevel_finite_coarse`: finiteness of the set
  $\mathcal{C}^{(\ell)}$ of coarse iterations.
- `Papers.arxiv_2610_35195.multilevel_unconditional_rate`: global $\mathcal{O}(k^{-2})$
  convergence rate for general restriction operators deduced from finite coarse iterations and
  `multilevel_conditional_rate`.

## Source correspondence

Anchored to `main_article.tex` (`arXiv:2610.35195`):
- Section 3.1, Theorem 3.3:
  `norm_grad_multilevelSeq_le_of_counts`, `frequencyThreshold_lt_one`,
  `multilevel_conditional_rate`, `eventually_fine_frequency_of_finite_coarse`,
  `multilevel_unconditional_rate`.
- Appendix A, Lemma A.2:
  `multilevelAllCoarse_eq_empty_of_gradSup_eq_zero`,
  `multilevelAllCoarseFinset_eq_empty_of_gradSup_eq_zero`,
  `card_multilevelAllCoarseFinset_le`, `multilevel_finite_coarse`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_35195

open Filter InnerProductSpace Matrix Optimization Set
open scoped Gradient Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Conditional rate under fine-iteration frequency -/

section ConditionalRate

variable {ℓ n : ℕ} {d : Fin ℓ → ℕ}

private lemma filter_range_succ_of_mem {P : ℕ → Prop} {m : ℕ} (hP : P m) :
    @Finset.filter ℕ P (Classical.decPred P) (Finset.range (m + 1)) =
      insert m (@Finset.filter ℕ P (Classical.decPred P) (Finset.range m)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨hlt | rfl, hj⟩
    · exact Or.inr ⟨hlt, hj⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hlt, hj⟩)
    · exact ⟨Or.inr rfl, hP⟩
    · exact ⟨Or.inl hlt, hj⟩

private lemma filter_range_succ_of_notMem {P : ℕ → Prop} {m : ℕ} (hP : ¬ P m) :
    @Finset.filter ℕ P (Classical.decPred P) (Finset.range (m + 1)) =
      @Finset.filter ℕ P (Classical.decPred P) (Finset.range m) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
  refine ⟨fun ⟨h, hj⟩ ↦ ⟨h.resolve_right ?_, hj⟩, fun ⟨hlt, hj⟩ ↦ ⟨Or.inl hlt, hj⟩⟩
  rintro rfl
  exact hP hj

/-- Multiplicative full-gradient bound along the multilevel iterate sequence over coarse steps,
non-contractive fine steps, and contractive fine steps:
$\|\nabla f(x_m)\| \le M_{\mathcal{C}^{(\ell)}}^{|\mathcal{C}^{(\ell), m}|}
2^{|\mathcal{I}_{\mathcal{F}^{(\ell)}}^m(1/4)|}
(1/4)^{|\mathcal{F}^{(\ell), m}| - |\mathcal{I}_{\mathcal{F}^{(\ell)}}^m(1/4)|}
\|\nabla f(x_0)\|$. -/
theorem norm_grad_multilevelSeq_le_of_counts {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ‖∇ f (multilevelSeq f L R σ ε x₀ m)‖ ≤
      (multilevelGradBound hℓ f x₀ L ε R) ^
          (multilevelAllCoarseFinset f (multilevelSeq f L R σ ε x₀) R σ ε m).card *
        (2 : ℝ) ^
          (nonContractFineFinset f (multilevelSeq f L R σ ε x₀) R σ ε (1 / 4) m).card *
        (1 / 4 : ℝ) ^
          ((multilevelFineFinset f (multilevelSeq f L R σ ε x₀) R σ ε m).card -
            (nonContractFineFinset f (multilevelSeq f L R σ ε x₀) R σ ε (1 / 4) m).card) *
        ‖∇ f x₀‖ := by
  set x := multilevelSeq f L R σ ε x₀
  set M := multilevelGradBound hℓ f x₀ L ε R
  induction m with
  | zero =>
    simp [multilevelAllCoarseFinset_def, multilevelFineFinset_def, nonContractFineFinset_def, x]
  | succ m ih =>
    have hM_nn : 0 ≤ M := zero_le_one.trans (one_le_multilevelGradBound hℓ f x₀ L ε R)
    have hI_le_F : (nonContractFineFinset f x R σ ε (1 / 4) m).card ≤
        (multilevelFineFinset f x R σ ε m).card :=
      Finset.card_le_card (by rw [nonContractFineFinset_def]; exact Finset.filter_subset _ _)
    by_cases hm_coarse : m ∈ multilevelAllCoarse f x R σ ε
    · have hm_not_fine : m ∉ multilevelFineSet f x R σ ε := not_not.mpr hm_coarse
      have hC_succ : multilevelAllCoarseFinset f x R σ ε (m + 1) =
          insert m (multilevelAllCoarseFinset f x R σ ε m) := by
        rw [multilevelAllCoarseFinset_def, multilevelAllCoarseFinset_def]
        exact filter_range_succ_of_mem hm_coarse
      have hF_succ : multilevelFineFinset f x R σ ε (m + 1) =
          multilevelFineFinset f x R σ ε m := by
        rw [multilevelFineFinset_def, multilevelFineFinset_def]
        exact filter_range_succ_of_notMem hm_not_fine
      have hIF_succ : nonContractFineFinset f x R σ ε (1 / 4) (m + 1) =
          nonContractFineFinset f x R σ ε (1 / 4) m := by
        simp only [nonContractFineFinset_def, hF_succ]
      have hm_not_C : m ∉ multilevelAllCoarseFinset f x R σ ε m := by simp
      rw [hC_succ, Finset.card_insert_of_notMem hm_not_C, hF_succ, hIF_succ]
      have hstep := norm_grad_succ_le_multilevelGradBound hℓ hf hconv hbd hL hlip hε hm_coarse
      calc ‖∇ f (x (m + 1))‖ ≤ M * ‖∇ f (x m)‖ := hstep
        _ ≤ M * (M ^ (multilevelAllCoarseFinset f x R σ ε m).card *
              (2 : ℝ) ^ (nonContractFineFinset f x R σ ε (1 / 4) m).card *
              (1 / 4 : ℝ) ^ ((multilevelFineFinset f x R σ ε m).card -
                (nonContractFineFinset f x R σ ε (1 / 4) m).card) * ‖∇ f x₀‖) :=
            mul_le_mul_of_nonneg_left ih hM_nn
        _ = _ := by rw [pow_succ']; ring
    · have hm_fine : m ∈ multilevelFineSet f x R σ ε := hm_coarse
      have hC_succ : multilevelAllCoarseFinset f x R σ ε (m + 1) =
          multilevelAllCoarseFinset f x R σ ε m := by
        rw [multilevelAllCoarseFinset_def, multilevelAllCoarseFinset_def]
        exact filter_range_succ_of_notMem hm_coarse
      have hF_succ : multilevelFineFinset f x R σ ε (m + 1) =
          insert m (multilevelFineFinset f x R σ ε m) := by
        rw [multilevelFineFinset_def, multilevelFineFinset_def]
        exact filter_range_succ_of_mem hm_fine
      have hm_not_F : m ∉ multilevelFineFinset f x R σ ε m := by simp
      by_cases hm_nc : (1 / 4 : ℝ) * ‖∇ f (x m)‖ < ‖∇ f (x (m + 1))‖
      · have hIF_succ : nonContractFineFinset f x R σ ε (1 / 4) (m + 1) =
            insert m (nonContractFineFinset f x R σ ε (1 / 4) m) := by
          ext j
          simp only [mem_nonContractFineFinset_iff, Finset.mem_insert, hF_succ]
          constructor
          · rintro ⟨rfl | hj, hlt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hj, hlt⟩
          · rintro (rfl | ⟨hj, hlt⟩)
            · exact ⟨Or.inl rfl, hm_nc⟩
            · exact ⟨Or.inr hj, hlt⟩
        have hm_not_IF : m ∉ nonContractFineFinset f x R σ ε (1 / 4) m := by simp
        rw [hC_succ, hF_succ, Finset.card_insert_of_notMem hm_not_F,
          hIF_succ, Finset.card_insert_of_notMem hm_not_IF, Nat.add_sub_add_right]
        have hstep := multilevel_fine_grad_le hf hconv hL hlip hm_fine
        calc ‖∇ f (x (m + 1))‖ ≤ 2 * ‖∇ f (x m)‖ := hstep
          _ ≤ 2 * (M ^ (multilevelAllCoarseFinset f x R σ ε m).card *
                (2 : ℝ) ^ (nonContractFineFinset f x R σ ε (1 / 4) m).card *
                (1 / 4 : ℝ) ^ ((multilevelFineFinset f x R σ ε m).card -
                  (nonContractFineFinset f x R σ ε (1 / 4) m).card) * ‖∇ f x₀‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = _ := by rw [pow_succ']; ring
      · have hIF_succ : nonContractFineFinset f x R σ ε (1 / 4) (m + 1) =
            nonContractFineFinset f x R σ ε (1 / 4) m := by
          ext j
          simp only [mem_nonContractFineFinset_iff, hF_succ, Finset.mem_insert]
          refine ⟨fun ⟨hj, hlt⟩ ↦ ⟨hj.resolve_left ?_, hlt⟩, fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩
          rintro rfl; exact hm_nc hlt
        push Not at hm_nc
        rw [hC_succ, hF_succ, Finset.card_insert_of_notMem hm_not_F, hIF_succ,
          Nat.sub_add_comm hI_le_F]
        calc ‖∇ f (x (m + 1))‖ ≤ (1 / 4 : ℝ) * ‖∇ f (x m)‖ := hm_nc
          _ ≤ (1 / 4 : ℝ) * (M ^ (multilevelAllCoarseFinset f x R σ ε m).card *
                (2 : ℝ) ^ (nonContractFineFinset f x R σ ε (1 / 4) m).card *
                (1 / 4 : ℝ) ^ ((multilevelFineFinset f x R σ ε m).card -
                  (nonContractFineFinset f x R σ ε (1 / 4) m).card) * ‖∇ f x₀‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = _ := by rw [pow_succ']; ring

/-- Under the standing smoothness, bounded-sublevel, and positive parameter assumptions, for every
$\theta < 2 / 3$ the critical fine-iteration frequency threshold $\frac{h + 3\theta}{h + 2}$ with
$h = \log(M_{\mathcal{C}^{(\ell)}}) / \log 2$ is strictly less than $1$, so the admissible interval
$\left(\frac{h + 3\theta}{h + 2}, 1\right)$ is nonempty. -/
theorem frequencyThreshold_lt_one (hℓ : 0 < ℓ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : Bornology.IsBounded (sublevelSet f x₀)) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) {θ : ℝ} (hθ : θ < 2 / 3) :
    (Real.log (multilevelGradBound hℓ f x₀ L ε R) / Real.log 2 + 3 * θ) /
      (Real.log (multilevelGradBound hℓ f x₀ L ε R) / Real.log 2 + 2) < 1 := by
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  have hH_nn : 0 ≤ hessianSup f x₀ :=
    (norm_nonneg _).trans (norm_hessianMatrix_le_hessianSup hf hbd (self_mem_sublevelSet f x₀))
  have hden_pos : 0 < Real.sqrt (L * ε) := Real.sqrt_pos.mpr (mul_pos hL hε)
  have h1_le_i₀ : 1 ≤ coarseGradBound f x₀ L ε (R i₀) := by
    rw [coarseGradBound_def]
    linarith [div_nonneg (mul_nonneg hH_nn (Real.sqrt_nonneg (2 * ‖R i₀‖))) hden_pos.le]
  have hM_ge1 : 1 ≤ multilevelGradBound hℓ f x₀ L ε R :=
    h1_le_i₀.trans (le_multilevelGradBound hℓ f x₀ L ε R i₀)
  set h := Real.log (multilevelGradBound hℓ f x₀ L ε R) / Real.log 2
  have hh_nn : 0 ≤ h := div_nonneg (Real.log_nonneg hM_ge1) (Real.log_pos one_lt_two).le
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Conditional global $\mathcal{O}(k^{-2})$ convergence rate for the multilevel
gradient-regularized Newton method under the asymptotic fine-iteration frequency condition
$|\mathcal{F}^{(\ell), k}| \ge a k$. -/
theorem multilevel_conditional_rate {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε : ℝ} (hσ0 : 0 < σ) (hσω : ∀ i : Fin ℓ, σ < ‖R i‖) (hε : 0 < ε)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_min : IsMinOn f Set.univ x_star)
    {θ a : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 / 3))
    (ha : a ∈ Set.Ioo
      ((Real.log (multilevelGradBound hℓ f x₀ L ε R) / Real.log 2 + 3 * θ) /
        (Real.log (multilevelGradBound hℓ f x₀ L ε R) / Real.log 2 + 2)) 1)
    (hfreq : ∀ᶠ k : ℕ in Filter.atTop,
      a * (k : ℝ) ≤ (multilevelFineFinset f (multilevelSeq f L R σ ε x₀) R σ ε k).card) :
    (fun k ↦ f (multilevelSeq f L R σ ε x₀ k) - f x_star) =O[Filter.atTop]
      fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 := by
  set x := multilevelSeq f L R σ ε x₀
  set M := multilevelGradBound hℓ f x₀ L ε R
  set h := Real.log M / Real.log 2
  have hθ0 : 0 < θ := hθ.1
  have ha_low : (h + 3 * θ) / (h + 2) < a := ha.1
  have hM_ge1 : 1 ≤ M := one_le_multilevelGradBound hℓ f x₀ L ε R
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hh_nn : 0 ≤ h := div_nonneg (Real.log_nonneg hM_ge1) hlog2_pos.le
  set β := M ^ (1 - a) * (2 : ℝ) ^ (-2 * a + 3 * θ)
  have hβ_pos : 0 < β := mul_pos (Real.rpow_pos_of_pos hM_pos _) (Real.rpow_pos_of_pos two_pos _)
  have hβ_lt1 : β < 1 := by
    rw [← Real.log_neg_iff hβ_pos, Real.log_mul (Real.rpow_pos_of_pos hM_pos _).ne'
      (Real.rpow_pos_of_pos two_pos _).ne', Real.log_rpow hM_pos, Real.log_rpow two_pos]
    have hlogM_eq : Real.log M = h * Real.log 2 := (div_eq_iff hlog2_pos.ne').mp rfl
    rw [hlogM_eq, show (1 - a) * (h * Real.log 2) + (-2 * a + 3 * θ) * Real.log 2 =
      (h + 3 * θ - a * (h + 2)) * Real.log 2 by ring]
    have hmul_lt : h + 3 * θ < a * (h + 2) := (div_lt_iff₀ (by linarith)).mp ha_low
    exact mul_neg_of_neg_of_pos (by linarith) hlog2_pos
  obtain ⟨K_geom, _, hgeom⟩ := geom_le_inv_sq hβ_pos.le hβ_lt1
  set ζ := maxOpNorm hℓ R
  set D := sublevelRadius f x₀ x_star
  have hζ_pos : 0 < ζ := maxOpNorm_pos hℓ R hσ0 hσω
  have hD_nn : 0 ≤ D := sublevelRadius_nonneg f x₀ x_star
  set K₁ : ℝ := 4 * (32 * L * ζ ^ 3 * D ^ 3) / ((1 / 4 : ℝ) ^ 4 * σ ^ 3 * θ ^ 2)
  have hK₁_nn : 0 ≤ K₁ := by positivity
  set K : ℝ := max K₁ (D * ‖∇ f x₀‖ * K_geom)
  have hK_nn : 0 ≤ K := le_max_of_le_left hK₁_nn
  refine isBigO_inv_sq_of_le K (fun k ↦ sub_nonneg.mpr (hx_min (Set.mem_univ _))) ?_
  filter_upwards [hfreq, Filter.eventually_ge_atTop 1] with k hfk hk1
  have hk_mem := multilevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ k
  have hgap := sub_le_sublevelRadius_mul_norm_gradient hf hconv hbd x_star hk_mem
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · have h0 : f (x k) - f x_star ≤ 0 := by simpa [D, ← hD0] using hgap
    exact h0.trans (div_nonneg hK_nn (sq_nonneg _))
  · by_cases hcase : θ * (k : ℝ) < (nonContractAllFinset f x R σ ε (1 / 4) k).card
    · obtain ⟨hC_pos, hII⟩ := multilevel_case_II hℓ hf hconv hbd hL hlip hσ0 hσω
        (by norm_num : (0 : ℝ) < 1 / 4) hθ0 hx_min hcase
      set C_l := Real.sqrt ((1 / 4 : ℝ) ^ 4 * σ ^ 3 / (32 * L * ζ ^ 3 * D ^ 3))
      change f (x k) - f x_star ≤ 1 / (C_l ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2) at hII
      have hK₁_eq : 4 / (C_l ^ 2 * θ ^ 2) = K₁ := by
        dsimp only [C_l, K₁]
        rw [Real.sq_sqrt (by positivity)]
        field_simp
      have hden_ge : C_l ^ 2 * θ ^ 2 / 4 * (k : ℝ) ^ 2 ≤
          C_l ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2 := by
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h2 : (θ * (k : ℝ) / 2) ^ 2 ≤ (1 + θ * (k : ℝ) / 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        calc C_l ^ 2 * θ ^ 2 / 4 * (k : ℝ) ^ 2 = C_l ^ 2 * (θ * (k : ℝ) / 2) ^ 2 := by ring
          _ ≤ C_l ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (sq_nonneg C_l)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hinv_le : 1 / (C_l ^ 2 * (1 + θ * (k : ℝ) / 2) ^ 2) ≤ K₁ / (k : ℝ) ^ 2 := by
        refine (one_div_le_one_div_of_le (by positivity) hden_ge).trans_eq ?_
        rw [← hK₁_eq]
        field_simp
      exact hII.trans
        (hinv_le.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    · push Not at hcase
      set C_k := (multilevelAllCoarseFinset f x R σ ε k).card
      set F_k := (multilevelFineFinset f x R σ ε k).card
      set I_Fk := (nonContractFineFinset f x R σ ε (1 / 4) k).card
      have hgrad_k := norm_grad_multilevelSeq_le_of_counts hℓ hf hconv hbd hL hlip R σ hε k
      have hpart : C_k + F_k = k := card_allCoarseFinset_add_fineFinset f x R σ ε k
      have hI_le_F : I_Fk ≤ F_k :=
        Finset.card_le_card (by rw [nonContractFineFinset_def]; exact Finset.filter_subset _ _)
      have hI_le_all : I_Fk ≤ (nonContractAllFinset f x R σ ε (1 / 4) k).card :=
        Finset.card_le_card fun m hm ↦
          (mem_nonContractAllFinset_iff f x R σ ε (1 / 4) k m).mpr (Or.inr hm)
      have hIF_real : (I_Fk : ℝ) ≤ θ * (k : ℝ) := (Nat.cast_le.mpr hI_le_all).trans hcase
      have hC_real : (C_k : ℝ) ≤ (1 - a) * (k : ℝ) := by
        have hsum : (C_k : ℝ) + (F_k : ℝ) = (k : ℝ) := by exact_mod_cast hpart
        linarith
      have hM_pow : M ^ C_k ≤ (M ^ (1 - a)) ^ k := by
        rw [← Real.rpow_natCast M C_k, ← Real.rpow_natCast (M ^ (1 - a)) k,
          ← Real.rpow_mul hM_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hM_ge1 hC_real
      have htwo_pow : (2 : ℝ) ^ I_Fk * (1 / 4 : ℝ) ^ (F_k - I_Fk) ≤
          ((2 : ℝ) ^ (-2 * a + 3 * θ)) ^ k := by
        have hsub_cast : ((F_k - I_Fk : ℕ) : ℝ) = (F_k : ℝ) - (I_Fk : ℝ) := Nat.cast_sub hI_le_F
        have hquarter : (1 / 4 : ℝ) ^ (F_k - I_Fk) =
            (2 : ℝ) ^ (-2 * ((F_k : ℝ) - (I_Fk : ℝ))) := by
          rw [← Real.rpow_natCast (1 / 4 : ℝ) (F_k - I_Fk), hsub_cast,
            show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
        rw [← Real.rpow_natCast (2 : ℝ) I_Fk, hquarter, ← Real.rpow_add two_pos,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-2 * a + 3 * θ)) k, ← Real.rpow_mul two_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hprod_le : M ^ C_k * (2 : ℝ) ^ I_Fk * (1 / 4 : ℝ) ^ (F_k - I_Fk) ≤ β ^ k := by
        have h2_nn : 0 ≤ (2 : ℝ) ^ I_Fk * (1 / 4 : ℝ) ^ (F_k - I_Fk) := by positivity
        calc M ^ C_k * (2 : ℝ) ^ I_Fk * (1 / 4 : ℝ) ^ (F_k - I_Fk)
            = M ^ C_k * ((2 : ℝ) ^ I_Fk * (1 / 4 : ℝ) ^ (F_k - I_Fk)) := by ring
          _ ≤ (M ^ (1 - a)) ^ k * ((2 : ℝ) ^ (-2 * a + 3 * θ)) ^ k :=
              mul_le_mul hM_pow htwo_pow h2_nn (by positivity)
          _ = β ^ k := (mul_pow _ _ k).symm
      have hgrad_β : ‖∇ f (x k)‖ ≤ β ^ k * ‖∇ f x₀‖ :=
        hgrad_k.trans (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _))
      have hgeom_k := hgeom k hk1
      calc f (x k) - f x_star ≤ D * ‖∇ f (x k)‖ := hgap
        _ ≤ D * (β ^ k * ‖∇ f x₀‖) := mul_le_mul_of_nonneg_left hgrad_β hD_pos.le
        _ ≤ D * ((K_geom / (k : ℝ) ^ 2) * ‖∇ f x₀‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hgeom_k (norm_nonneg _)) hD_pos.le
        _ = (D * ‖∇ f x₀‖ * K_geom) / (k : ℝ) ^ 2 := by ring
        _ ≤ K / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end ConditionalRate

/-! ### Finiteness of coarse iterations and asymptotic rate for general restrictions -/

section FiniteCoarse

variable {ℓ n : ℕ} {d : Fin ℓ → ℕ}

/-- When the sublevel gradient supremum vanishes (`gradSup f x₀ = 0`) and `0 < ε`, no coarse
iteration can satisfy the eligibility threshold `ε ≤ ‖R_i ∇ f(x_k)‖`, so `multilevelAllCoarse`
is empty. -/
theorem multilevelAllCoarse_eq_empty_of_gradSup_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hG0 : gradSup f x₀ = 0) :
    multilevelAllCoarse f (multilevelSeq f L R σ ε x₀) R σ ε = ∅ := by
  ext m
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hm
  obtain ⟨i, hi⟩ := (mem_multilevelAllCoarse_iff_exists_eligible _ _ _ _ _ _).mp hm
  have hRε : ε ≤ ‖(R i).toEuclideanLin (∇ f (multilevelSeq f L R σ ε x₀ m))‖ :=
    ((isLevelEligible_iff _ _ _ _ _ _).mp hi).2
  have hm_mem := multilevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ m
  have hg_le := norm_gradient_le_gradSup hf hbd hm_mem
  rw [hG0] at hg_le
  have hg0 : ∇ f (multilevelSeq f L R σ ε x₀ m) = 0 :=
    norm_eq_zero.mp (le_antisymm hg_le (norm_nonneg _))
  rw [hg0, map_zero, norm_zero] at hRε
  linarith

/-- When `gradSup f x₀ = 0` and `0 < ε`, every finite coarse-iteration prefix
`multilevelAllCoarseFinset` is empty. -/
theorem multilevelAllCoarseFinset_eq_empty_of_gradSup_eq_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    (R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hG0 : gradSup f x₀ = 0) (k : ℕ) :
    multilevelAllCoarseFinset f (multilevelSeq f L R σ ε x₀) R σ ε k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have hm_coarse := ((mem_multilevelAllCoarseFinset_iff _ _ _ _ _ _ _).mp hm).2
  rw [multilevelAllCoarse_eq_empty_of_gradSup_eq_zero hf hconv hbd hL hlip R σ hε hG0]
    at hm_coarse
  exact hm_coarse

private lemma coarse_drop_ge_of_isLowestEligible {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    (hG : 0 < gradSup f x₀) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ} {σ ε : ℝ} {i : Fin ℓ}
    (hRi_pos : 0 < ‖R i‖) (hε : 0 < ε) {m : ℕ}
    (hlow : isLowestEligible f R σ ε i (multilevelSeq f L R σ ε x₀ m)) :
    (1 / 2 : ℝ) * Real.sqrt (‖R i‖ ^ 3 * L * ε / 2) *
        (ε / (‖R i‖ ^ 2 * hessianSup f x₀ +
          ‖R i‖ ^ 2 * Real.sqrt (L * gradSup f x₀ / 2))) ^ 2 ≤
      f (multilevelSeq f L R σ ε x₀ m) - f (multilevelSeq f L R σ ε x₀ (m + 1)) := by
  set x := multilevelSeq f L R σ ε x₀
  set G := gradSup f x₀
  set H := hessianSup f x₀
  have hRε := ((isLevelEligible_iff f R σ ε i (x m)).mp hlow.1).2
  have hm_mem := multilevelSeq_mem_sublevelSet hf hconv hL hlip R σ ε x₀ m
  set gR := (R i).toEuclideanLin (∇ f (x m))
  set α := coarseRegParam L ‖R i‖ gR
  set dir := coarseDir f L (R i) (x m)
  have hgR_pos : 0 < ‖gR‖ := hε.trans_le hRε
  have hα_pos : 0 < α := coarseRegParam_pos hL hRi_pos (norm_pos_iff.mp hgR_pos)
  have hα_ge : Real.sqrt (‖R i‖ ^ 3 * L * ε / 2) ≤ α := by
    dsimp [α]; rw [coarseRegParam_def]
    exact Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRε (by positivity)) (by norm_num))
  have hgR_le : ‖gR‖ ≤ ‖R i‖ * G :=
    ((R i).l2_opNorm_mulVec (∇ f (x m))).trans
      (mul_le_mul_of_nonneg_left (norm_gradient_le_gradSup hf hbd hm_mem) hRi_pos.le)
  have hα_le : α ≤ ‖R i‖ ^ 2 * Real.sqrt (L * G / 2) := by
    have hsq : α ^ 2 ≤ (‖R i‖ ^ 2 * Real.sqrt (L * G / 2)) ^ 2 := by
      dsimp [α]
      rw [coarseRegParam_def, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      calc ‖R i‖ ^ 3 * L * ‖gR‖ / 2 ≤ ‖R i‖ ^ 3 * L * (‖R i‖ * G) / 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgR_le (by positivity)) (by norm_num)
        _ = (‖R i‖ ^ 2) ^ 2 * (L * G / 2) := by ring
    exact (sq_le_sq₀ hα_pos.le (by positivity)).mp hsq
  have hH_psd := posSemidef_hessianMatrix hf hconv (x m)
  have hRHR_psd : (R i * hessianMatrix f (x m) * (R i)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH_psd.mul_mul_conjTranspose_same (R i)
  set A : Matrix (Fin (d i)) (Fin (d i)) ℝ :=
    R i * hessianMatrix f (x m) * (R i)ᵀ + α • (1 : Matrix (Fin (d i)) (Fin (d i)) ℝ)
  have hA : A.PosDef := posDef_add_smul_one hRHR_psd hα_pos
  have hAd : A.toEuclideanLin dir = -gR := by
    ext j
    simp only [Matrix.toLpLin_apply, PiLp.neg_apply, dir, coarseDir_def]
    change (A *ᵥ (-((A⁻¹ *ᵥ gR.ofLp)))) j = -(gR.ofLp j)
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit, Matrix.one_mulVec, Pi.neg_apply]
  have hA_eq : A.toEuclideanLin dir =
      (R i * hessianMatrix f (x m) * (R i)ᵀ).toEuclideanLin dir + α • dir := by
    ext j; simp [A]
  have hRHR_norm : ‖R i * hessianMatrix f (x m) * (R i)ᵀ‖ ≤ ‖R i‖ ^ 2 * H := by
    have h1 := Matrix.l2_opNorm_mul (R i * hessianMatrix f (x m)) (R i)ᵀ
    have h2 := Matrix.l2_opNorm_mul (R i) (hessianMatrix f (x m))
    have hRt : ‖(R i)ᵀ‖ = ‖R i‖ := Matrix.l2_opNorm_conjTranspose (R i)
    have hHm := norm_hessianMatrix_le_hessianSup hf hbd hm_mem
    calc ‖R i * hessianMatrix f (x m) * (R i)ᵀ‖
        ≤ (‖R i‖ * ‖hessianMatrix f (x m)‖) * ‖(R i)ᵀ‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      _ ≤ (‖R i‖ * H) * ‖R i‖ := by
          rw [hRt]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHm hRi_pos.le) hRi_pos.le
      _ = ‖R i‖ ^ 2 * H := by ring
  have hgR_upper : ε ≤ (‖R i‖ ^ 2 * H + ‖R i‖ ^ 2 * Real.sqrt (L * G / 2)) * ‖dir‖ := by
    calc ε ≤ ‖gR‖ := hRε
      _ = ‖-gR‖ := (norm_neg gR).symm
      _ = ‖(R i * hessianMatrix f (x m) * (R i)ᵀ).toEuclideanLin dir + α • dir‖ := by
          rw [← hAd, hA_eq]
      _ ≤ ‖(R i * hessianMatrix f (x m) * (R i)ᵀ).toEuclideanLin dir‖ + ‖α • dir‖ :=
          norm_add_le _ _
      _ ≤ ‖R i * hessianMatrix f (x m) * (R i)ᵀ‖ * ‖dir‖ + α * ‖dir‖ := by
          rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
          exact add_le_add ((R i * hessianMatrix f (x m) * (R i)ᵀ).l2_opNorm_mulVec dir) le_rfl
      _ ≤ (‖R i‖ ^ 2 * H) * ‖dir‖ + (‖R i‖ ^ 2 * Real.sqrt (L * G / 2)) * ‖dir‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hRHR_norm (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hα_le (norm_nonneg _))
      _ = (‖R i‖ ^ 2 * H + ‖R i‖ ^ 2 * Real.sqrt (L * G / 2)) * ‖dir‖ := by ring
  have hH_nn := hessianSup_nonneg f x₀
  have hden_pos : 0 < ‖R i‖ ^ 2 * H + ‖R i‖ ^ 2 * Real.sqrt (L * G / 2) := by
    have h2 : 0 < ‖R i‖ ^ 2 * Real.sqrt (L * G / 2) := by positivity
    nlinarith [mul_nonneg (sq_nonneg ‖R i‖) hH_nn]
  have hdir_ge : ε / (‖R i‖ ^ 2 * H + ‖R i‖ ^ 2 * Real.sqrt (L * G / 2)) ≤ ‖dir‖ :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  have hdesc := coarseStep_sub_ge_half_alpha_mul_norm_dir_sq hf hconv hL hlip (R i) (x m)
  rw [← multilevelStep_eq_coarseStep hlow, ← multilevelSeq_succ] at hdesc
  have hsq := pow_le_pow_left₀ (by positivity) hdir_ge 2
  have hδi_le : (1 / 2 : ℝ) * Real.sqrt (‖R i‖ ^ 3 * L * ε / 2) *
      (ε / (‖R i‖ ^ 2 * H + ‖R i‖ ^ 2 * Real.sqrt (L * G / 2))) ^ 2 ≤ (α / 2) * ‖dir‖ ^ 2 := by
    calc (1 / 2 : ℝ) * Real.sqrt (‖R i‖ ^ 3 * L * ε / 2) *
          (ε / (‖R i‖ ^ 2 * H + ‖R i‖ ^ 2 * Real.sqrt (L * G / 2))) ^ 2
        ≤ (1 / 2 : ℝ) * α * ‖dir‖ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_ge (by norm_num)) hsq
            (by positivity) (by positivity)
      _ = (α / 2) * ‖dir‖ ^ 2 := by ring
  exact hδi_le.trans hdesc

/-- Strict positivity of the minimum per-step coarse objective decrease $\delta$ and explicit
uniform upper bound $|\mathcal{C}^{(\ell), k}| \le \frac{f(x_0) - f(x^*)}{\delta}$ whenever
`0 < gradSup f x₀`, where
$\delta = \min_{i \in \mathcal{J}} \frac{1}{2} \sqrt{\frac{\|R_i\|^3 L \varepsilon}{2}}
\left(\frac{\varepsilon}{\|R_i\|^2 H + \|R_i\|^2 \sqrt{L G / 2}}\right)^2$. -/
theorem card_multilevelAllCoarseFinset_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    (hG : 0 < gradSup f x₀) {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε : ℝ} (hσ0 : 0 < σ) (hσω : ∀ i : Fin ℓ, σ < ‖R i‖) (hε : 0 < ε)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_min : IsMinOn f Set.univ x_star) (k : ℕ) :
    let G := gradSup f x₀
    let H := hessianSup f x₀
    let δ : Fin ℓ → ℝ := fun i ↦
      (1 / 2 : ℝ) * Real.sqrt (‖R i‖ ^ 3 * L * ε / 2) *
        (ε / (‖R i‖ ^ 2 * H + ‖R i‖ ^ 2 * Real.sqrt (L * G / 2))) ^ 2
    let δ_min := (Finset.univ : Finset (Fin ℓ)).inf' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ δ
    0 < δ_min ∧
      ((multilevelAllCoarseFinset f (multilevelSeq f L R σ ε x₀) R σ ε k).card : ℝ) ≤
        (f x₀ - f x_star) / δ_min := by
  intro G H δ δ_min
  set x := multilevelSeq f L R σ ε x₀
  have hδ_pos : 0 < δ_min := by
    refine (Finset.lt_inf'_iff _).mpr fun i _ ↦ ?_
    have hRi_pos : 0 < ‖R i‖ := hσ0.trans (hσω i)
    have hH_nn := hessianSup_nonneg f x₀
    have hden_pos : 0 < ‖R i‖ ^ 2 * H + ‖R i‖ ^ 2 * Real.sqrt (L * G / 2) := by
      have h2 : 0 < ‖R i‖ ^ 2 * Real.sqrt (L * G / 2) := by positivity
      nlinarith [mul_nonneg (sq_nonneg ‖R i‖) hH_nn]
    dsimp [δ]; positivity
  refine ⟨hδ_pos, ?_⟩
  have hm_drop : ∀ m ∈ multilevelAllCoarseFinset f x R σ ε k,
      δ_min ≤ f (x m) - f (x (m + 1)) := by
    intro m hm
    obtain ⟨_, i, hi⟩ := by
      simpa [mem_multilevelAllCoarseFinset_iff, mem_multilevelAllCoarse_iff] using hm
    exact (Finset.inf'_le δ (Finset.mem_univ i)).trans
      (coarse_drop_ge_of_isLowestEligible hf hconv hbd hG hL hlip (hσ0.trans (hσω i)) hε hi)
  have hsum_le :
      ((multilevelAllCoarseFinset f x R σ ε k).card : ℝ) * δ_min ≤ f x₀ - f x_star := by
    have h1 : ((multilevelAllCoarseFinset f x R σ ε k).card : ℝ) * δ_min =
        ∑ _m ∈ multilevelAllCoarseFinset f x R σ ε k, δ_min := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 := Finset.sum_le_sum hm_drop
    have hsub : multilevelAllCoarseFinset f x R σ ε k ⊆ Finset.range k := fun m hm ↦
      Finset.mem_range.mpr ((mem_multilevelAllCoarseFinset_iff f x R σ ε k m).mp hm).1
    have h3 : ∑ m ∈ multilevelAllCoarseFinset f x R σ ε k, (f (x m) - f (x (m + 1))) ≤
        ∑ m ∈ Finset.range k, (f (x m) - f (x (m + 1))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦
        sub_nonneg.mpr (multilevelSeq_monotone hf hconv hL hlip R σ ε x₀ m)
    have h4 := Finset.sum_range_sub' (fun m ↦ f (x m)) k
    have h5 : f (x 0) - f (x k) ≤ f x₀ - f x_star :=
      sub_le_sub_left (hx_min (Set.mem_univ (x k))) (f x₀)
    exact h1.trans_le (h2.trans (h3.trans (h4.trans_le h5)))
  exact (le_div_iff₀ hδ_pos).mpr hsum_le

/-- Finiteness of the set $\mathcal{C}^{(\ell)}$ of coarse iterations performed by the multilevel
gradient-regularized Newton algorithm. -/
theorem multilevel_finite_coarse {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε : ℝ} (hσ0 : 0 < σ) (hσω : ∀ i : Fin ℓ, σ < ‖R i‖) (hε : 0 < ε) :
    (multilevelAllCoarse f (multilevelSeq f L R σ ε x₀) R σ ε).Finite := by
  rcases eq_or_lt_of_le (gradSup_nonneg f x₀) with hG0 | hG_pos
  · rw [multilevelAllCoarse_eq_empty_of_gradSup_eq_zero hf hconv hbd hL hlip R σ hε hG0.symm]
    exact Set.finite_empty
  · obtain ⟨x_star, _, hx_min⟩ := exists_globalMin_of_bounded_sublevel hf.continuous hbd
    let δ : Fin ℓ → ℝ := fun i ↦ (1 / 2 : ℝ) * Real.sqrt (‖R i‖ ^ 3 * L * ε / 2) *
      (ε / (‖R i‖ ^ 2 * hessianSup f x₀ + ‖R i‖ ^ 2 * Real.sqrt (L * gradSup f x₀ / 2))) ^ 2
    let δ_min := (Finset.univ : Finset (Fin ℓ)).inf' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ δ
    let N : ℕ := Nat.floor ((f x₀ - f x_star) / δ_min)
    have hbound : ∀ k : ℕ,
        (multilevelAllCoarseFinset f (multilevelSeq f L R σ ε x₀) R σ ε k).card ≤ N :=
      fun k ↦ Nat.le_floor
        (card_multilevelAllCoarseFinset_le hℓ hf hconv hbd hG_pos hL hlip hσ0 hσω hε hx_min k).2
    by_contra hinf
    obtain ⟨T, hT_sub, hT_card⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have hT_finset :
        T ⊆ multilevelAllCoarseFinset f (multilevelSeq f L R σ ε x₀) R σ ε (T.sup id + 1) :=
      fun m hm ↦ (mem_multilevelAllCoarseFinset_iff _ _ _ _ _ _ _).mpr
        ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hm), hT_sub hm⟩
    have hle_N := (Finset.card_le_card hT_finset).trans (hbound (T.sup id + 1))
    omega

/-- Whenever the set $\mathcal{C}^{(\ell)}$ of coarse iterations is finite, every target fine-step
proportion $a < 1$ is eventually satisfied: $|\mathcal{F}^{(\ell), k}| \ge a k$ for all
sufficiently large $k$. -/
theorem eventually_fine_frequency_of_finite_coarse {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε : ℝ} (hfin : (multilevelAllCoarse f x R σ ε).Finite) {a : ℝ} (ha : a < 1) :
    ∀ᶠ k : ℕ in Filter.atTop, a * (k : ℝ) ≤ (multilevelFineFinset f x R σ ε k).card := by
  set N := hfin.toFinset.card
  have hC_le : ∀ k : ℕ, (multilevelAllCoarseFinset f x R σ ε k).card ≤ N := fun k ↦
    Finset.card_le_card fun m hm ↦ (Set.Finite.mem_toFinset hfin).mpr
      ((mem_multilevelAllCoarseFinset_iff f x R σ ε k m).mp hm).2
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha
  set K₀ : ℕ := Nat.ceil ((N : ℝ) / (1 - a)) + N
  filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
  have hkN : N ≤ k := le_trans (Nat.le_add_left N _) hk
  have hN_le : (N : ℝ) ≤ (1 - a) * (k : ℝ) := by
    linarith [(div_le_iff₀ h1a_pos).mp (Nat.ceil_le.mp (le_trans (Nat.le_add_right _ N) hk))]
  have hpart := card_allCoarseFinset_add_fineFinset f x R σ ε k
  have hF_real : (k : ℝ) - (N : ℝ) ≤ ((multilevelFineFinset f x R σ ε k).card : ℝ) := by
    rw [← Nat.cast_sub hkN]
    exact Nat.cast_le.mpr (by have := hC_le k; omega)
  linarith

/-- Global $\mathcal{O}(k^{-2})$ convergence rate for the multilevel gradient-regularized Newton
method with general restriction operators, deduced from finiteness of coarse iterations and the
conditional convergence rate. -/
theorem multilevel_unconditional_rate {f : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : 0 < ℓ)
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ Set.univ f)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hbd : Bornology.IsBounded (sublevelSet f x₀))
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y, ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖)
    {R : ∀ i : Fin ℓ, Matrix (Fin (d i)) (Fin n) ℝ}
    {σ ε : ℝ} (hσ0 : 0 < σ) (hσω : ∀ i : Fin ℓ, σ < ‖R i‖) (hε : 0 < ε)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_min : IsMinOn f Set.univ x_star) :
    (fun k ↦ f (multilevelSeq f L R σ ε x₀ k) - f x_star) =O[Filter.atTop]
      fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2 := by
  have hfin := multilevel_finite_coarse hℓ hf hconv hbd hL hlip hσ0 hσω hε
  set θ : ℝ := 1 / 3
  have hθ : θ ∈ Set.Ioo (0 : ℝ) (2 / 3) := ⟨by norm_num, by norm_num⟩
  let a₀ : ℝ :=
    (Real.log (multilevelGradBound hℓ f x₀ L ε R) / Real.log 2 + 3 * θ) /
      (Real.log (multilevelGradBound hℓ f x₀ L ε R) / Real.log 2 + 2)
  have ha₀_lt1 : a₀ < 1 := frequencyThreshold_lt_one hℓ hf hbd hL hε R hθ.2
  let a : ℝ := (a₀ + 1) / 2
  have ha : a ∈ Set.Ioo a₀ 1 := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hfreq := eventually_fine_frequency_of_finite_coarse hfin ha.2
  exact multilevel_conditional_rate hℓ hf hconv hbd hL hlip hσ0 hσω hε hx_min hθ ha hfreq

end FiniteCoarse

end Papers.arxiv_2610_35195
