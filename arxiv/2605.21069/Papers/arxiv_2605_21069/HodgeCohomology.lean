module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bartmann, Matthias Keller, "The
   complex property of the boundary operator on simplicial complexes", arXiv:2605.21069,
   https://arxiv.org/abs/2605.21069v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21069.IdealBoundaryConditions

/-!
# Degree-Wise $L^2$ Hodge Cohomology Isomorphism (Corollary 5.3)

This module formalizes the second assertion of Corollary 5.3 in Section 5.2 of Bartmann and Keller,
*The complex property of the boundary operator on simplicial complexes* (`arXiv:2605.21069`):

- **Degree-`k` `L²` forms (`l2FormDegree`)**: Closed subspace `ℓ²_k(Σ, m)` of `L²` forms supported
  on `k`-dimensional simplices (`simplexDim σ.1 = k`).
- **Degree-`k` Hodge isomorphism (`hodge_cohomology_iso`)**: When all connected components of
  every link graph `b_ρ` over `lk(ρ)` are recurrent, for every `k : ℕ`,
  $$\ker(\delta_{D,k}) / \overline{\mathrm{range}(\delta_{D,k-1})} \cong \ker \Delta_k,$$
  where $\ell^2_{-1}(\Sigma, m) = \mathrm{span}\{1_\emptyset\}$ when $\emptyset \in \Sigma$
  (finite vertex mass) and $\{0\}$ otherwise.

## Main declarations

- `Papers.arxiv_2605_21069.l2FormDegree`, `Papers.arxiv_2605_21069.l2FormPreDegree`: closed
  subspaces of `k`-forms and `(k - 1)`-forms in `ℓ²(Σ, m)`.
- `Papers.arxiv_2605_21069.truncDegree`, `Papers.arxiv_2605_21069.truncPreDegree`:
  orthogonal truncations onto `k`-forms and `(k - 1)`-forms.
- `Papers.arxiv_2605_21069.kerDeltaDDegree`,
  `Papers.arxiv_2605_21069.prevExactClosureForms`,
  `Papers.arxiv_2605_21069.kerDeltaDegree`.
- `Papers.arxiv_2605_21069.hodge_cohomology_iso` (Corollary 5.3, degree-`k` isomorphism).

## Source correspondence

- `Recurrence_26_05_19.tex`, Section 5.2 (lines 389–401), Corollary 5.3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace ComplexConjugate LinearPMap

namespace Papers.arxiv_2605_21069

open scoped Papers.arxiv_2605_21069

section DegreeForms

variable {X : Type*} {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K)

/-- Closed subspace `ℓ²_k(Σ, m)` of `L²` forms supported on `k`-dimensional simplices. -/
def l2FormDegree (k : ℕ) : Submodule ℂ (L2Form W) where
  carrier := {f : L2Form W | ∀ σ : W.Simplex, simplexDim σ.1 ≠ k → (f : W.Simplex → ℂ) σ = 0}
  zero_mem' σ _ := lpForm_zero_apply W σ
  add_mem' {f g} hf hg σ hσ := by
    rw [lpForm_add_apply, hf σ hσ, hg σ hσ, add_zero]
  smul_mem' c {f} hf σ hσ := by
    rw [lpForm_smul_apply, hf σ hσ, mul_zero]

private theorem norm_pointwise_le_div_sqrt_weight (f : L2Form W) (σ : W.Simplex) :
    ‖(f : W.Simplex → ℂ) σ‖ ≤ (Real.sqrt (W.weight σ.1))⁻¹ * ‖f‖ := by
  have hw_pos : 0 < W.weight σ.1 := W.weight_pos_simplex σ
  have hterm : W.weight σ.1 * ‖(f : W.Simplex → ℂ) σ‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_l2Form_eq_tsum]
    exact Summable.le_tsum (summable_l2Form W f) σ fun _ _ ↦
      mul_nonneg (W.weight_pos_simplex _).le (sq_nonneg _)
  have hsq : ‖(f : W.Simplex → ℂ) σ‖ ^ 2 ≤ ((Real.sqrt (W.weight σ.1))⁻¹ * ‖f‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hw_pos.le]
    calc
      ‖(f : W.Simplex → ℂ) σ‖ ^ 2 =
          (W.weight σ.1)⁻¹ * (W.weight σ.1 * ‖(f : W.Simplex → ℂ) σ‖ ^ 2) := by
        field_simp [hw_pos.ne']
      _ ≤ (W.weight σ.1)⁻¹ * ‖f‖ ^ 2 := by gcongr
  have hnonneg : 0 ≤ (Real.sqrt (W.weight σ.1))⁻¹ * ‖f‖ := by positivity
  nlinarith [norm_nonneg ((f : W.Simplex → ℂ) σ)]

/-- `l2FormDegree W k` is closed in `L2Form W`. -/
theorem isClosed_l2FormDegree (k : ℕ) :
    IsClosed ((l2FormDegree W k : Submodule ℂ (L2Form W)) : Set (L2Form W)) := by
  rw [isClosed_iff_nhds]
  intro f hf σ hσ
  by_contra hne
  have hpos : 0 < ‖(f : W.Simplex → ℂ) σ‖ := norm_pos_iff.mpr hne
  have hw_sqrt : 0 < Real.sqrt (W.weight σ.1) := Real.sqrt_pos.mpr (W.weight_pos_simplex σ)
  let ε : ℝ := Real.sqrt (W.weight σ.1) * ‖(f : W.Simplex → ℂ) σ‖ / 2
  obtain ⟨g, hg_ball, hg_mem⟩ := hf (Metric.ball f ε) (Metric.ball_mem_nhds f (by positivity))
  have hgσ : (g : W.Simplex → ℂ) σ = 0 := hg_mem σ hσ
  have hdiff_eq : ((f - g : L2Form W) : W.Simplex → ℂ) σ = (f : W.Simplex → ℂ) σ := by
    rw [lpForm_sub_apply, hgσ, sub_zero]
  have hle := norm_pointwise_le_div_sqrt_weight W (f - g) σ
  rw [hdiff_eq, ← dist_eq_norm, dist_comm] at hle
  have hdist : dist g f < ε := Metric.mem_ball.mp hg_ball
  have hlt : ‖(f : W.Simplex → ℂ) σ‖ < ‖(f : W.Simplex → ℂ) σ‖ := by
    calc
      ‖(f : W.Simplex → ℂ) σ‖ ≤ (Real.sqrt (W.weight σ.1))⁻¹ * dist g f := hle
      _ < (Real.sqrt (W.weight σ.1))⁻¹ * ε := by gcongr
      _ = ‖(f : W.Simplex → ℂ) σ‖ / 2 := by
        dsimp [ε]
        field_simp [hw_sqrt.ne']
      _ < ‖(f : W.Simplex → ℂ) σ‖ := by linarith
  exact lt_irrefl _ hlt

/-- Summability of degree-`k` truncation of an `L²` form. -/
theorem summable_truncDegree (k : ℕ) (f : L2Form W) :
    Summable (fun σ : W.Simplex ↦
      W.weight σ.1 * ‖(if simplexDim σ.1 = k then (f : W.Simplex → ℂ) σ else 0)‖ ^ 2) := by
  refine (summable_l2Form W f).of_nonneg_of_le (fun σ ↦ ?_) (fun σ ↦ ?_)
  · by_cases hσ : simplexDim σ.1 = k
    · simp only [hσ, ↓reduceIte]
      exact mul_nonneg (W.weight_pos_simplex σ).le (sq_nonneg _)
    · simp only [hσ, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, le_refl]
  · by_cases hσ : simplexDim σ.1 = k
    · simp only [hσ, ↓reduceIte, le_refl]
    · simp only [hσ, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonneg (W.weight_pos_simplex σ).le (sq_nonneg _)

/-- Degree-`k` truncation operator on `ℓ²(Σ, m)`. -/
def truncDegree (k : ℕ) : L2Form W →ₗ[ℂ] L2Form W where
  toFun f := toL2Form W (fun σ ↦ if simplexDim σ.1 = k then (f : W.Simplex → ℂ) σ else 0)
    (summable_truncDegree W k f)
  map_add' f g := by
    rw [lpForm_ext_iff]
    intro σ
    rw [toL2Form_apply, lpForm_add_apply, lpForm_add_apply, toL2Form_apply, toL2Form_apply]
    split_ifs <;> simp
  map_smul' c f := by
    rw [lpForm_ext_iff]
    intro σ
    simp only [RingHom.id_apply]
    rw [toL2Form_apply, lpForm_smul_apply, lpForm_smul_apply, toL2Form_apply]
    split_ifs <;> simp

@[simp]
theorem truncDegree_apply (k : ℕ) (f : L2Form W) (σ : W.Simplex) :
    (truncDegree W k f : W.Simplex → ℂ) σ =
      if simplexDim σ.1 = k then (f : W.Simplex → ℂ) σ else 0 :=
  toL2Form_apply W _ (summable_truncDegree W k f) σ

theorem truncDegree_mem_l2FormDegree (k : ℕ) (f : L2Form W) :
    truncDegree W k f ∈ l2FormDegree W k := by
  intro σ hσ
  simp [truncDegree_apply, hσ]

theorem truncDegree_eq_self_of_mem {k : ℕ} {f : L2Form W} (hf : f ∈ l2FormDegree W k) :
    truncDegree W k f = f := by
  rw [lpForm_ext_iff]
  intro σ
  rw [truncDegree_apply]
  split_ifs with hσ
  · rfl
  · exact (hf σ hσ).symm

theorem norm_truncDegree_le (k : ℕ) (f : L2Form W) :
    ‖truncDegree W k f‖ ≤ ‖f‖ := by
  have hsq : ‖truncDegree W k f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_l2Form_eq_tsum, norm_sq_l2Form_eq_tsum]
    refine (summable_l2Form W (truncDegree W k f)).tsum_le_tsum (fun σ ↦ ?_) (summable_l2Form W f)
    rw [truncDegree_apply]
    by_cases hσ : simplexDim σ.1 = k
    · simp only [hσ, ↓reduceIte, le_refl]
    · simp only [hσ, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonneg (W.weight_pos_simplex σ).le (sq_nonneg _)
  nlinarith [norm_nonneg (truncDegree W k f), norm_nonneg f]

theorem inner_truncDegree_eq {k : ℕ} {h : L2Form W} (hh : h ∈ l2FormDegree W k) (g : L2Form W) :
    ⟪h, truncDegree W k g⟫_ℂ = ⟪h, g⟫_ℂ := by
  rw [inner_l2Form_eq_tsum, inner_l2Form_eq_tsum]
  refine tsum_congr fun σ ↦ ?_
  rw [truncDegree_apply]
  by_cases hσ : simplexDim σ.1 = k
  · simp [hσ]
  · simp [hσ, hh σ hσ]

/-- Closed subspace `ℓ²_{k-1}(Σ, m)` of `L²` forms supported on simplices of dimension `k - 1`
(equal to `ℓ²_{-1}(Σ, m) = span{1_∅}` for `k = 0` when `∅ ∈ Σ`, and `{0}` when `∅ ∉ Σ`). -/
def l2FormPreDegree (k : ℕ) : Submodule ℂ (L2Form W) where
  carrier := {f : L2Form W |
    ∀ σ : W.Simplex, simplexDim σ.1 + 1 ≠ (k : ℤ) → (f : W.Simplex → ℂ) σ = 0}
  zero_mem' σ _ := lpForm_zero_apply W σ
  add_mem' {f g} hf hg σ hσ := by
    rw [lpForm_add_apply, hf σ hσ, hg σ hσ, add_zero]
  smul_mem' c {f} hf σ hσ := by
    rw [lpForm_smul_apply, hf σ hσ, mul_zero]

/-- Summability of degree-`(k - 1)` truncation of an `L²` form. -/
theorem summable_truncPreDegree (k : ℕ) (f : L2Form W) :
    Summable (fun σ : W.Simplex ↦
      W.weight σ.1 *
        ‖(if simplexDim σ.1 + 1 = (k : ℤ) then (f : W.Simplex → ℂ) σ else 0)‖ ^ 2) := by
  refine (summable_l2Form W f).of_nonneg_of_le (fun σ ↦ ?_) (fun σ ↦ ?_)
  · by_cases hσ : simplexDim σ.1 + 1 = (k : ℤ)
    · simp only [hσ, ↓reduceIte]
      exact mul_nonneg (W.weight_pos_simplex σ).le (sq_nonneg _)
    · simp only [hσ, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, le_refl]
  · by_cases hσ : simplexDim σ.1 + 1 = (k : ℤ)
    · simp only [hσ, ↓reduceIte, le_refl]
    · simp only [hσ, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonneg (W.weight_pos_simplex σ).le (sq_nonneg _)

/-- Degree-`(k - 1)` truncation operator on `ℓ²(Σ, m)`. -/
def truncPreDegree (k : ℕ) : L2Form W →ₗ[ℂ] L2Form W where
  toFun f := toL2Form W
    (fun σ ↦ if simplexDim σ.1 + 1 = (k : ℤ) then (f : W.Simplex → ℂ) σ else 0)
    (summable_truncPreDegree W k f)
  map_add' f g := by
    rw [lpForm_ext_iff]
    intro σ
    rw [toL2Form_apply, lpForm_add_apply, lpForm_add_apply, toL2Form_apply, toL2Form_apply]
    split_ifs <;> simp
  map_smul' c f := by
    rw [lpForm_ext_iff]
    intro σ
    simp only [RingHom.id_apply]
    rw [toL2Form_apply, lpForm_smul_apply, lpForm_smul_apply, toL2Form_apply]
    split_ifs <;> simp

@[simp]
theorem truncPreDegree_apply (k : ℕ) (f : L2Form W) (σ : W.Simplex) :
    (truncPreDegree W k f : W.Simplex → ℂ) σ =
      if simplexDim σ.1 + 1 = (k : ℤ) then (f : W.Simplex → ℂ) σ else 0 :=
  toL2Form_apply W _ (summable_truncPreDegree W k f) σ

theorem truncPreDegree_mem_l2FormPreDegree (k : ℕ) (f : L2Form W) :
    truncPreDegree W k f ∈ l2FormPreDegree W k := by
  intro σ hσ
  simp [truncPreDegree_apply, hσ]

theorem truncPreDegree_eq_self_of_mem {k : ℕ} {f : L2Form W}
    (hf : f ∈ l2FormPreDegree W k) :
    truncPreDegree W k f = f := by
  rw [lpForm_ext_iff]
  intro σ
  rw [truncPreDegree_apply]
  split_ifs with hσ
  · rfl
  · exact (hf σ hσ).symm

theorem norm_truncPreDegree_le (k : ℕ) (f : L2Form W) :
    ‖truncPreDegree W k f‖ ≤ ‖f‖ := by
  have hsq : ‖truncPreDegree W k f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_l2Form_eq_tsum, norm_sq_l2Form_eq_tsum]
    refine (summable_l2Form W (truncPreDegree W k f)).tsum_le_tsum
      (fun σ ↦ ?_) (summable_l2Form W f)
    rw [truncPreDegree_apply]
    by_cases hσ : simplexDim σ.1 + 1 = (k : ℤ)
    · simp only [hσ, ↓reduceIte, le_refl]
    · simp only [hσ, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonneg (W.weight_pos_simplex σ).le (sq_nonneg _)
  nlinarith [norm_nonneg (truncPreDegree W k f), norm_nonneg f]

private theorem truncPreDegree_finsupp (k : ℕ) (φ : W.Simplex →₀ ℂ) :
    truncPreDegree W k (finsuppToL2 W φ) =
      finsuppToL2 W
        (by classical exact φ.filter fun σ ↦ simplexDim σ.1 + 1 = (k : ℤ)) := by
  classical
  rw [lpForm_ext_iff]
  intro σ
  rw [truncPreDegree_apply, finsuppToL2_apply, finsuppToL2_apply, Finsupp.filter_apply]

end DegreeForms

section HodgeCohomology

variable {X : Type*} {K : PreAbstractSimplicialComplex X}
  (W : WeightedSimplicialComplex K) (δ : CoboundaryOperator W)

private theorem coboundary_truncPreDegree_apply (k : ℕ) (u : W.Simplex → ℂ) (τ : W.Simplex) :
    δ.toLinearMap (fun ρ ↦ if simplexDim ρ.1 + 1 = (k : ℤ) then u ρ else 0) τ =
      if simplexDim τ.1 = k then δ.toLinearMap u τ else 0 := by
  rw [CoboundaryOperator.apply_eq_tsum, CoboundaryOperator.apply_eq_tsum]
  by_cases hτ : simplexDim τ.1 = k
  · simp only [hτ, ↓reduceIte]
    refine tsum_congr fun ρ ↦ ?_
    by_cases hf : IsFace ρ.1 τ.1
    · have hρ : simplexDim ρ.1 + 1 = (k : ℤ) := by
        have := hf.card_eq
        rw [simplexDim_def] at hτ ⊢
        omega
      simp [hρ]
    · simp [δ.sign_eq_zero_of_not_isFace hf]
  · simp only [hτ, ↓reduceIte]
    have hzero : ∀ ρ : W.Simplex,
        (δ.sign ρ τ : ℂ) * (if simplexDim ρ.1 + 1 = (k : ℤ) then u ρ else 0) = 0 := by
      intro ρ
      by_cases hf : IsFace ρ.1 τ.1
      · have hρ : simplexDim ρ.1 + 1 ≠ (k : ℤ) := by
          have := hf.card_eq
          rw [simplexDim_def] at hτ ⊢
          omega
        simp [hρ]
      · simp [δ.sign_eq_zero_of_not_isFace hf]
    simp_rw [hzero, tsum_zero]

private theorem truncPreDegree_mem_domPlusN (k : ℕ) {f : L2Form W} (hf : f ∈ domPlusN W δ) :
    truncPreDegree W k f ∈ domPlusN W δ := by
  have hf' : energyPlus W δ (f : W.Simplex → ℂ) < ⊤ := hf
  change energyPlus W δ (truncPreDegree W k f : W.Simplex → ℂ) < ⊤
  rw [energyPlus_lt_top_iff] at hf' ⊢
  have hfn : (truncPreDegree W k f : W.Simplex → ℂ) =
      fun ρ ↦ if simplexDim ρ.1 + 1 = (k : ℤ) then (f : W.Simplex → ℂ) ρ else 0 :=
    funext (truncPreDegree_apply W k f)
  rw [hfn]
  simp_rw [coboundary_truncPreDegree_apply]
  refine hf'.of_nonneg_of_le (fun τ ↦ ?_) (fun τ ↦ ?_)
  · by_cases hτ : simplexDim τ.1 = k
    · simp only [hτ, ↓reduceIte]
      exact mul_nonneg (W.weight_pos_simplex τ).le (sq_nonneg _)
    · simp only [hτ, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, le_refl]
  · by_cases hτ : simplexDim τ.1 = k
    · simp only [hτ, ↓reduceIte, le_refl]
    · simp only [hτ, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      exact mul_nonneg (W.weight_pos_simplex τ).le (sq_nonneg _)

private theorem deltaN_truncPreDegree (k : ℕ) {f : L2Form W} (hf : f ∈ domPlusN W δ) :
    deltaN W δ ⟨truncPreDegree W k f, truncPreDegree_mem_domPlusN W δ k hf⟩ =
      truncDegree W k (deltaN W δ ⟨f, hf⟩) := by
  rw [lpForm_ext_iff]
  intro τ
  have hs1 := (energyPlus_lt_top_iff W δ _).mp (truncPreDegree_mem_domPlusN W δ k hf)
  have hs2 := (energyPlus_lt_top_iff W δ _).mp hf
  have hval1 : ((deltaN W δ ⟨truncPreDegree W k f, truncPreDegree_mem_domPlusN W δ k hf⟩ :
      L2Form W) : W.Simplex → ℂ) τ =
      toL2Form W (δ.toLinearMap (truncPreDegree W k f : W.Simplex → ℂ)) hs1 τ := rfl
  have hval2 : ((deltaN W δ ⟨f, hf⟩ : L2Form W) : W.Simplex → ℂ) τ =
      toL2Form W (δ.toLinearMap (f : W.Simplex → ℂ)) hs2 τ := rfl
  have hfn : (truncPreDegree W k f : W.Simplex → ℂ) =
      fun ρ ↦ if simplexDim ρ.1 + 1 = (k : ℤ) then (f : W.Simplex → ℂ) ρ else 0 :=
    funext (truncPreDegree_apply W k f)
  rw [hval1, toL2Form_apply, hfn, coboundary_truncPreDegree_apply, truncDegree_apply, hval2,
    toL2Form_apply]

private theorem truncPreDegree_mem_deltaD_domain (k : ℕ) {a : (deltaD W δ).domain} :
    truncPreDegree W k a.1 ∈ (deltaD W δ).domain := by
  classical
  rcases a.2.1 with ⟨hfN, u, hu1, hu2⟩
  refine ⟨⟨truncPreDegree_mem_domPlusN W δ k hfN,
    fun n ↦ (u n).filter fun σ ↦ simplexDim σ.1 + 1 = (k : ℤ), ?_, ?_⟩,
    truncPreDegree_mem_domPlusN W δ k a.2.2⟩
  · have hstep : ∀ n, finsuppToL2 W ((u n).filter fun σ ↦ simplexDim σ.1 + 1 = (k : ℤ)) =
        truncPreDegree W k (finsuppToL2 W (u n)) :=
      fun n ↦ (truncPreDegree_finsupp W k (u n)).symm
    simp_rw [hstep]
    have hcont : Continuous (truncPreDegree W k) :=
      (truncPreDegree W k).mkContinuous 1
        (fun f ↦ by simpa using norm_truncPreDegree_le W k f) |>.continuous
    exact (hcont.tendsto a.1).comp hu1
  · have hstep : ∀ n,
        deltaN W δ ⟨finsuppToL2 W ((u n).filter fun σ ↦ simplexDim σ.1 + 1 = (k : ℤ)),
          finsupp_mem_domPlusN W δ _⟩ =
        truncDegree W k
          (deltaN W δ ⟨finsuppToL2 W (u n), finsupp_mem_domPlusN W δ (u n)⟩) := by
      intro n
      have hsub : (⟨finsuppToL2 W ((u n).filter fun σ ↦ simplexDim σ.1 + 1 = (k : ℤ)),
            finsupp_mem_domPlusN W δ _⟩ : (deltaN W δ).domain) =
          ⟨truncPreDegree W k (finsuppToL2 W (u n)),
            truncPreDegree_mem_domPlusN W δ k (finsupp_mem_domPlusN W δ (u n))⟩ := by
        apply Subtype.ext
        exact (truncPreDegree_finsupp W k (u n)).symm
      rw [hsub, deltaN_truncPreDegree]
    simp_rw [hstep]
    have hcont : Continuous (truncDegree W k) :=
      (truncDegree W k).mkContinuous 1
        (fun f ↦ by simpa using norm_truncDegree_le W k f) |>.continuous
    have hlim := (hcont.tendsto (deltaN W δ ⟨a.1, hfN⟩)).comp hu2
    rwa [← deltaN_truncPreDegree W δ k hfN] at hlim

private theorem deltaD_truncPreDegree (k : ℕ) (a : (deltaD W δ).domain) :
    deltaD W δ ⟨truncPreDegree W k a.1, truncPreDegree_mem_deltaD_domain W δ k⟩ =
      truncDegree W k (deltaD W δ a) :=
  deltaN_truncPreDegree W δ k a.2.2

/-- Degree-`k` kernel `ker(δ_{D,k}) = {x ∈ D(δ_D) ∩ ℓ²_k(Σ, m) | δ_D x = 0}`. -/
def kerDeltaDDegree (k : ℕ) : Submodule ℂ (L2Form W) where
  carrier := {x : L2Form W | x ∈ l2FormDegree W k ∧
    ∃ hx : x ∈ (deltaD W δ).domain, deltaD W δ ⟨x, hx⟩ = 0}
  zero_mem' := ⟨zero_mem _, zero_mem _, LinearPMap.map_zero _⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨hxk, hxD, hdx⟩
    rcases hy with ⟨hyk, hyD, hdy⟩
    refine ⟨add_mem hxk hyk, add_mem hxD hyD, ?_⟩
    have hsub : (⟨x + y, add_mem hxD hyD⟩ : (deltaD W δ).domain) = ⟨x, hxD⟩ + ⟨y, hyD⟩ :=
      Subtype.ext rfl
    rw [hsub, LinearPMap.map_add, hdx, hdy, add_zero]
  smul_mem' c {x} hx := by
    rcases hx with ⟨hxk, hxD, hdx⟩
    refine ⟨Submodule.smul_mem _ c hxk, Submodule.smul_mem _ c hxD, ?_⟩
    have hsub : (⟨c • x, Submodule.smul_mem _ c hxD⟩ : (deltaD W δ).domain) = c • ⟨x, hxD⟩ :=
      Subtype.ext rfl
    rw [hsub, LinearPMap.map_smul, hdx, smul_zero]

/-- Closure `\overline{range(δ_{D,k-1})}` in `ℓ²(Σ, m)`. -/
def prevExactClosureForms (k : ℕ) : Submodule ℂ (L2Form W) :=
  (Submodule.map (deltaD W δ).toFun
    (Submodule.comap (deltaD W δ).domain.subtype (l2FormPreDegree W k))).topologicalClosure

/-- Degree-`k` harmonic forms `ker Δ_k = ker Δ ∩ ℓ²_k(Σ, m)`. -/
def kerDeltaDegree (k : ℕ) : Submodule ℂ (L2Form W) :=
  harmonicForms W δ ⊓ l2FormDegree W k

private theorem prevExactClosureForms_le_exactClosureForms (k : ℕ) :
    prevExactClosureForms W δ k ≤ exactClosureForms W δ := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨a, _, rfl⟩
  exact LinearMap.mem_range.mpr ⟨a, rfl⟩

private theorem isClosed_kerDeltaDDegree (k : ℕ) :
    IsClosed ((kerDeltaDDegree W δ k : Submodule ℂ (L2Form W)) : Set (L2Form W)) := by
  have hclosed_op : (deltaD W δ).IsClosed := by
    rw [← boundaryN_adjoint_eq_deltaD W δ]
    exact (boundaryN W δ).adjoint_isClosed (dense_domMinusN W δ)
  have hgraph_closed : IsClosed ((deltaD W δ).graph : Set (L2Form W × L2Form W)) := hclosed_op
  have hzero_slice_closed : IsClosed {y : L2Form W | (y, (0 : L2Form W)) ∈ (deltaD W δ).graph} :=
    hgraph_closed.preimage (continuous_id.prodMk continuous_const)
  rw [isClosed_iff_nhds]
  intro x hx
  have hmem_deg : x ∈ l2FormDegree W k := by
    by_contra hnot
    obtain ⟨y, hy_compl, hy_ker⟩ := hx _ ((isClosed_l2FormDegree W k).isOpen_compl.mem_nhds hnot)
    exact hy_compl hy_ker.1
  have hmem_graph : (x, (0 : L2Form W)) ∈ (deltaD W δ).graph := by
    by_contra hnot
    obtain ⟨y, hy_compl, hy_ker⟩ := hx _ (hzero_slice_closed.isOpen_compl.mem_nhds hnot)
    rcases hy_ker with ⟨_, hyD, hdy⟩
    exact hy_compl ((deltaD W δ).mem_graph_iff.mpr ⟨⟨y, hyD⟩, rfl, hdy⟩)
  rw [(deltaD W δ).mem_graph_iff] at hmem_graph
  rcases hmem_graph with ⟨a, hax, hda0⟩
  have hax' : a.1 = x := hax
  have hxD : x ∈ (deltaD W δ).domain := hax' ▸ a.2
  have hsub : (⟨x, hxD⟩ : (deltaD W δ).domain) = a := Subtype.ext hax'.symm
  exact ⟨hmem_deg, hxD, by rw [hsub, hda0]⟩

/-- `\overline{range(δ_{D,k-1})} ≤ ker(δ_{D,k})`. -/
theorem prevExactClosureForms_le_kerDeltaDDegree [DecidableEq X]
    (hrec : ∀ (ρ : W.Simplex) (C : Set (LinkVertex W ρ)),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C)
    (k : ℕ) :
    prevExactClosureForms W δ k ≤ kerDeltaDDegree W δ k := by
  have hideal := isIdealBoundaryCondition_deltaD_of_link_recurrent W δ hrec
  have hsub : ((Submodule.map (deltaD W δ).toFun
      (Submodule.comap (deltaD W δ).domain.subtype (l2FormPreDegree W k)) :
      Submodule ℂ (L2Form W)) : Set (L2Form W)) ⊆
      ((kerDeltaDDegree W δ k : Submodule ℂ (L2Form W)) : Set (L2Form W)) := by
    rintro _ ⟨a, ha_deg, rfl⟩
    have hdeg : deltaD W δ a ∈ l2FormDegree W k := by
      have ha_eq : a = ⟨truncPreDegree W k a.1, truncPreDegree_mem_deltaD_domain W δ k⟩ :=
        Subtype.ext (truncPreDegree_eq_self_of_mem W ha_deg).symm
      rw [ha_eq, deltaD_truncPreDegree]
      exact truncDegree_mem_l2FormDegree W k _
    have ha_dom : deltaD W δ a ∈ (deltaD W δ).domain := hideal.2.2.2 a
    have ha_domN : deltaD W δ a ∈ (deltaN W δ).domain := ha_dom.2
    have hdd0 : deltaD W δ ⟨deltaD W δ a, ha_dom⟩ = 0 := by
      rw [lpForm_ext_iff]
      intro τ
      have hval2 : (deltaD W δ a : W.Simplex → ℂ) =
          δ.toLinearMap (a.1 : W.Simplex → ℂ) := by
        ext σ
        have hs := (energyPlus_lt_top_iff W δ _).mp a.2.2
        change toL2Form W (δ.toLinearMap (a.1 : W.Simplex → ℂ)) hs σ = _
        rw [toL2Form_apply]
      have hs := (energyPlus_lt_top_iff W δ _).mp ha_domN
      have hval1 : ((deltaD W δ ⟨deltaD W δ a, ha_dom⟩ : L2Form W) : W.Simplex → ℂ) τ =
          toL2Form W (δ.toLinearMap (deltaD W δ a : W.Simplex → ℂ)) hs τ := rfl
      rw [hval1, toL2Form_apply, hval2, lpForm_zero_apply]
      exact congrFun (δ.comp_eq_zero _) τ
    exact ⟨hdeg, ha_dom, hdd0⟩
  intro z hz
  have hz' : z ∈ closure ((Submodule.map (deltaD W δ).toFun
      (Submodule.comap (deltaD W δ).domain.subtype (l2FormPreDegree W k)) :
      Submodule ℂ (L2Form W)) : Set (L2Form W)) := hz
  exact (isClosed_kerDeltaDDegree W δ k).closure_subset_iff.mpr hsub hz'

/-- `ker Δ_k ≤ ker(δ_{D,k})`. -/
theorem kerDeltaDegree_le_kerDeltaDDegree (k : ℕ) :
    kerDeltaDegree W δ k ≤ kerDeltaDDegree W δ k := by
  rintro x ⟨hxH, hxk⟩
  rcases hxH with ⟨y, hy0, rfl⟩
  change (hodgeLaplacianOp W δ).toFun y = 0 at hy0
  let hy_dom : y.1 ∈ domHodgeLaplacianOp W δ := y.2
  let yB : (boundaryN W δ).domain := ⟨y.1, domHodgeLaplacianOpMemB W δ hy_dom⟩
  let yD : (deltaD W δ).domain := ⟨y.1, domHodgeLaplacianOpMemD W δ hy_dom⟩
  let byD : (deltaD W δ).domain :=
    ⟨boundaryN W δ yB, domHodgeLaplacianOpMemBD W δ hy_dom⟩
  let dyB : (boundaryN W δ).domain :=
    ⟨deltaD W δ yD, domHodgeLaplacianOpMemDB W δ hy_dom⟩
  have hval : (hodgeLaplacianOp W δ).toFun y = deltaD W δ byD + boundaryN W δ dyB := rfl
  have hinner0 : ⟪y.1, deltaD W δ byD + boundaryN W δ dyB⟫_ℂ = 0 := by
    rw [← hval, hy0, inner_zero_right]
  have hadj1 : ⟪deltaD W δ byD, y.1⟫_ℂ = ⟪boundaryN W δ yB, boundaryN W δ yB⟫_ℂ :=
    (deltaD_isFormalAdjoint_boundaryN W δ) byD yB
  have hadj2 : ⟪deltaD W δ yD, deltaD W δ yD⟫_ℂ = ⟪y.1, boundaryN W δ dyB⟫_ℂ :=
    (deltaD_isFormalAdjoint_boundaryN W δ) yD dyB
  have hconj : RCLike.re ⟪y.1, deltaD W δ byD⟫_ℂ = RCLike.re ⟪deltaD W δ byD, y.1⟫_ℂ := by
    rw [← inner_conj_symm]
    exact Complex.conj_re _
  have hre : RCLike.re ⟪y.1, deltaD W δ byD + boundaryN W δ dyB⟫_ℂ = 0 := by
    rw [hinner0, map_zero]
  rw [inner_add_right, map_add, hconj, hadj1, ← hadj2,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
  norm_cast at hre
  have hd0 : deltaD W δ yD = 0 := by
    have h2 : ‖deltaD W δ yD‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖boundaryN W δ yB‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  exact ⟨hxk, domHodgeLaplacianOpMemD W δ hy_dom, hd0⟩

/-- `ker Δ_k ⊓ \overline{range(δ_{D,k-1})} = ⊥`. -/
theorem kerDeltaDegree_disjoint_prevExact [DecidableEq X]
    (hrec : ∀ (ρ : W.Simplex) (C : Set (LinkVertex W ρ)),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C)
    (k : ℕ) :
    kerDeltaDegree W δ k ⊓ prevExactClosureForms W δ k = ⊥ := by
  have horth := (weak_hodge_decomposition W δ hrec).1
  rw [eq_bot_iff]
  rintro x ⟨⟨hxH, _⟩, hxP⟩
  rw [Submodule.mem_bot]
  have hxE : x ∈ exactClosureForms W δ := prevExactClosureForms_le_exactClosureForms W δ k hxP
  have hself : ⟪x, x⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).mp (horth hxH) x hxE
  exact inner_self_eq_zero.mp hself

/-- `\overline{range(δ_{D,k-1})}` is closed in `L2Form W`. -/
theorem isClosed_prevExactClosureForms (k : ℕ) :
    IsClosed ((prevExactClosureForms W δ k : Submodule ℂ (L2Form W)) : Set (L2Form W)) :=
  Submodule.isClosed_topologicalClosure _

/-- Orthogonal decomposition `ker(δ_{D,k}) = ker Δ_k ⊔ \overline{range(δ_{D,k-1})}`. -/
theorem kerDeltaDegree_sup_prevExact [DecidableEq X]
    (hrec : ∀ (ρ : W.Simplex) (C : Set (LinkVertex W ρ)),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C)
    (k : ℕ) :
    kerDeltaDegree W δ k ⊔ prevExactClosureForms W δ k = kerDeltaDDegree W δ k := by
  apply le_antisymm
  · exact sup_le (kerDeltaDegree_le_kerDeltaDDegree W δ k)
      (prevExactClosureForms_le_kerDeltaDDegree W δ hrec k)
  · intro x hx
    let P := prevExactClosureForms W δ k
    have _ : P.HasOrthogonalProjection :=
      @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ _
        (isClosed_prevExactClosureForms W δ k).completeSpace_coe
    let p : L2Form W := P.starProjection x
    have hp_mem : p ∈ P := Submodule.coe_mem (P.orthogonalProjectionOnto x)
    let h : L2Form W := x - p
    have hh_kerD : h ∈ kerDeltaDDegree W δ k :=
      Submodule.sub_mem _ hx (prevExactClosureForms_le_kerDeltaDDegree W δ hrec k hp_mem)
    rcases hh_kerD with ⟨hh_deg, hhD, hdh0⟩
    have hh_orth_P : h ∈ Pᗮ := P.sub_starProjection_mem_orthogonal x
    have hh_orth_E : h ∈ (exactClosureForms W δ)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      have hu' : u ∈ closure ((LinearMap.range (deltaD W δ).toFun :
          Submodule ℂ (L2Form W)) : Set (L2Form W)) := hu
      refine isClosed_eq ((continuous_const : Continuous fun _ : L2Form W ↦ h).inner continuous_id)
        continuous_const |>.closure_subset_iff.mpr ?_ hu'
      rintro _ ⟨a, rfl⟩
      change ⟪h, deltaD W δ a⟫_ℂ = 0
      rw [← inner_truncDegree_eq W hh_deg (deltaD W δ a), ← deltaD_truncPreDegree]
      have hmemP :
          deltaD W δ ⟨truncPreDegree W k a.1, truncPreDegree_mem_deltaD_domain W δ k⟩ ∈ P :=
        Submodule.le_topologicalClosure _
          ⟨⟨truncPreDegree W k a.1, truncPreDegree_mem_deltaD_domain W δ k⟩,
            truncPreDegree_mem_l2FormPreDegree W k a.1, rfl⟩
      exact (Submodule.mem_orthogonal' _ _).mp hh_orth_P _ hmemP
    have hh_orth_B : h ∈ (coexactClosureForms W δ)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro v hv
      have hv' : v ∈ closure ((LinearMap.range (boundaryN W δ).toFun :
          Submodule ℂ (L2Form W)) : Set (L2Form W)) := hv
      refine isClosed_eq ((continuous_const : Continuous fun _ : L2Form W ↦ h).inner continuous_id)
        continuous_const |>.closure_subset_iff.mpr ?_ hv'
      rintro _ ⟨b, rfl⟩
      change ⟪h, boundaryN W δ b⟫_ℂ = 0
      have hadj := (deltaD_isFormalAdjoint_boundaryN W δ) ⟨h, hhD⟩ b
      rw [hdh0, inner_zero_left] at hadj
      exact hadj.symm
    have hh_orth_sup : h ∈ (exactClosureForms W δ ⊔ coexactClosureForms W δ)ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro z hz
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      rw [inner_add_right, (Submodule.mem_orthogonal' _ _).mp hh_orth_E z₁ hz₁,
        (Submodule.mem_orthogonal' _ _).mp hh_orth_B z₂ hz₂, add_zero]
    have hh_harm : h ∈ kerDeltaDegree W δ k := by
      refine ⟨?_, hh_deg⟩
      rw [harmonicForms_eq_orth_sup]
      exact hh_orth_sup
    have hx_eq : x = h + p := (sub_add_cancel x p).symm
    rw [hx_eq]
    exact Submodule.add_mem_sup hh_harm hp_mem

/-- **Corollary 5.3 (Degree-`k` Hodge cohomology isomorphism)**: If for all `ρ ∈ Σ`, all connected
components of `b_ρ` over `lk(ρ)` are recurrent, then for every `k : ℕ`,
`ker(δ_{D,k}) / \overline{range(δ_{D,k-1})} ≃ₗ[ℂ] ker Δ_k`. -/
def hodge_cohomology_iso [DecidableEq X]
    (hrec : ∀ (ρ : W.Simplex) (C : Set (LinkVertex W ρ)),
      (linkGraph W ρ).IsConnectedComponent C → (linkGraph W ρ).IsRecurrentComponent C)
    (k : ℕ) :
    (kerDeltaDDegree W δ k ⧸
      (prevExactClosureForms W δ k).comap (kerDeltaDDegree W δ k).subtype) ≃ₗ[ℂ]
      kerDeltaDegree W δ k :=
  let K_k := kerDeltaDegree W δ k
  let P_k := prevExactClosureForms W δ k
  let D_k := kerDeltaDDegree W δ k
  have _ : P_k.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ _
      (isClosed_prevExactClosureForms W δ k).completeSpace_coe
  have hstar_zero_of_mem_K : ∀ u : L2Form W, u ∈ K_k → P_k.starProjection u = 0 := by
    intro u huK
    have horth_u : u ∈ P_kᗮ :=
      Submodule.orthogonal_le (prevExactClosureForms_le_exactClosureForms W δ k)
        ((weak_hodge_decomposition W δ hrec).1 huK.1)
    have hsub_orth : u - P_k.starProjection u ∈ P_kᗮ :=
      P_k.sub_starProjection_mem_orthogonal u
    have hp_orth : P_k.starProjection u ∈ P_kᗮ := by
      have heq : P_k.starProjection u = u - (u - P_k.starProjection u) := by abel
      rw [heq]
      exact Submodule.sub_mem _ horth_u hsub_orth
    have hp_mem : P_k.starProjection u ∈ P_k :=
      Submodule.coe_mem (P_k.orthogonalProjectionOnto u)
    have hself : ⟪P_k.starProjection u, P_k.starProjection u⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hp_orth _ hp_mem
    exact inner_self_eq_zero.mp hself
  let projK : D_k →ₗ[ℂ] K_k :=
    { toFun := fun x ↦ ⟨x.1 - P_k.starProjection x.1, by
        have hx_sup : x.1 ∈ K_k ⊔ P_k :=
          (kerDeltaDegree_sup_prevExact W δ hrec k).symm ▸ x.2
        rw [Submodule.mem_sup] at hx_sup
        rcases hx_sup with ⟨h, hhK, p, hpP, hhp_eq⟩
        rw [← hhp_eq, map_add, hstar_zero_of_mem_K h hhK, zero_add,
          P_k.starProjection_eq_self_iff.mpr hpP, add_sub_cancel_right]
        exact hhK⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [sub_add_sub_comm])
      map_smul' := fun c x ↦ Subtype.ext (by
        simp only [Submodule.coe_smul, RingHom.id_apply, map_smul, smul_sub]) }
  have hker_le : P_k.comap D_k.subtype ≤ LinearMap.ker projK := by
    intro x hx
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change x.1 - P_k.starProjection x.1 = 0
    have hx' : x.1 ∈ P_k := hx
    rw [P_k.starProjection_eq_self_iff.mpr hx', sub_self]
  let Φ : (D_k ⧸ P_k.comap D_k.subtype) →ₗ[ℂ] K_k :=
    Submodule.liftQ (P_k.comap D_k.subtype) projK hker_le
  LinearEquiv.ofBijective Φ
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, eq_bot_iff]
      rintro _ ⟨x, hx_ker, rfl⟩
      change projK x = 0 at hx_ker
      have hx0 : x.1 - P_k.starProjection x.1 = 0 := congrArg Subtype.val hx_ker
      have hxP : x.1 ∈ P_k := by
        rw [sub_eq_zero.mp hx0]
        exact Submodule.coe_mem (P_k.orthogonalProjectionOnto x.1)
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hxP,
     fun y ↦ ⟨Submodule.Quotient.mk ⟨y.1, kerDeltaDegree_le_kerDeltaDDegree W δ k y.2⟩, by
      apply Subtype.ext
      change y.1 - P_k.starProjection y.1 = y.1
      rw [hstar_zero_of_mem_K y.1 y.2, sub_zero]⟩⟩

end HodgeCohomology

end Papers.arxiv_2605_21069
