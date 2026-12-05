module

public import PaperLib.Geometry.BoundedSymmetricDomain.ShilovBoundary

/-!
# Semipositive Interior Image and Boundary Analytic Discs

Interior positivity preservation and radial Shilov-boundary analytic discs for Yun Gao,
*A High-Rank Gap Theorem for Type-I Bounded Symmetric Domains* (`arXiv:2609.06348`):

1. **Positive points map to semipositive points**: if `r ≤ s` and a holomorphic matrix map
   `F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ` on a neighborhood `U` of
   `closure (Matrix.typeIDomain r s)` carries `Matrix.shilovBoundary r s` into
   `Matrix.shilovBoundary r' s'`, then pairing `F Z` against arbitrary row and column vectors and
   applying the Shilov boundary maximum modulus principle shows `1 - F Z * (F Z)ᴴ` is positive
   semidefinite throughout `closure (Matrix.typeIDomain r s)` and `Matrix.typeIDomain r s`.
2. **Shilov-boundary analytic discs and radial defect limit**: for an interior point
   `Z ∈ Matrix.typeIDomain r s` and a Shilov boundary point `Z₀ ∈ Matrix.shilovBoundary r s`,
   conjugating the linear disc `ζ ↦ ζ • Φ_Z(Z₀)` by the involutive Potapov–Hua automorphism
   `Φ_Z = Matrix.typeIMobius r s Z` yields a holomorphic disc
   `γ = shilovAnalyticDisc r s Z Z₀` extending past the closed unit disc with `γ 0 = Z`,
   `γ 1 = Z₀`, `γ(Δ) ⊆ Matrix.typeIDomain r s`, and strictly positive definite radial boundary
   defect slope `lim_{t → 1⁻} (1 - t)⁻¹ • (1 - γ t * (γ t)ᴴ) = shilovDiscDefect r s Z Z₀`.

## Main declarations

* `Papers.arxiv_2609_06348.mapsTo_closure_typeIDomain_of_mapsTo_shilovBoundary`: a holomorphic map
  on a neighborhood of `closure (Matrix.typeIDomain r s)` (`r ≤ s`) sending
  `Matrix.shilovBoundary r s` into `Matrix.shilovBoundary r' s'` maps
  `closure (Matrix.typeIDomain r s)` into `closure (Matrix.typeIDomain r' s')`.
* `Papers.arxiv_2609_06348.posSemidef_one_sub_mul_conjTranspose_of_mapsTo_shilovBoundary`: target
  defect semipositivity `(1 - F Z * (F Z)ᴴ).PosSemidef` for every `Z ∈ Matrix.typeIDomain r s`.
* `Papers.arxiv_2609_06348.mapsTo_typeIDomain_closure_of_mapsTo_shilovBoundary`: interior points
  of `Matrix.typeIDomain r s` map into `closure (Matrix.typeIDomain r' s')`.
* `Papers.arxiv_2609_06348.shilovAnalyticDisc`: Potapov–Hua analytic disc connecting `Z` at `0`
  to `Z₀` at `1`.
* `Papers.arxiv_2609_06348.shilovDiscDefect`: radial boundary defect matrix
  `2 • (L_Z(Φ_Z(Z₀)) * L_Z(Φ_Z(Z₀))ᴴ)` of `shilovAnalyticDisc`.
* `Papers.arxiv_2609_06348.exists_open_superset_closedBall_shilovAnalyticDisc`: holomorphic
  extension of `shilovAnalyticDisc` to an open neighborhood of the closed unit disc mapping into
  `U`.
* `Papers.arxiv_2609_06348.posDef_shilovDiscDefect`: positive definiteness of `shilovDiscDefect`.
* `Papers.arxiv_2609_06348.tendsto_one_sub_shilovAnalyticDisc_div`: radial boundary limit
  `(1 - t)⁻¹ • (1 - γ t * (γ t)ᴴ) → shilovDiscDefect r s Z Z₀` as `t → 1⁻`.

## Source correspondence

* Section 3, Theorem and `\eqref{eq:target-defect-positive}`:
  `mapsTo_typeIDomain_closure_of_mapsTo_shilovBoundary`,
  `mapsTo_closure_typeIDomain_of_mapsTo_shilovBoundary`,
  `posSemidef_one_sub_mul_conjTranspose_of_mapsTo_shilovBoundary`.
* Section 5, analytic disc construction and `\eqref{eq:disc-defect}` in the proof of
  Proposition: `shilovAnalyticDisc`, `shilovDiscDefect`,
  `shilovAnalyticDisc_zero`, `shilovAnalyticDisc_one`,
  `shilovAnalyticDisc_mem_typeIDomain`, `shilovAnalyticDisc_mem_closure_typeIDomain`,
  `shilovAnalyticDisc_mem_shilovBoundary`,
  `exists_open_superset_closedBall_shilovAnalyticDisc`,
  `posDef_shilovDiscDefect`, `tendsto_one_sub_shilovAnalyticDisc_div`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Matrix
open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.Frobenius MatrixOrder Topology

namespace Papers.arxiv_2609_06348

/-! ### Part 1: Positive Points Map to Semipositive Points -/

section PositiveImage

private lemma inner_toEuclideanLin_eq_conjTranspose {r' s' : ℕ}
    (M : Matrix (Fin r') (Fin s') ℂ) (a : EuclideanSpace ℂ (Fin r'))
    (b : EuclideanSpace ℂ (Fin s')) :
    inner ℂ a (M.toEuclideanLin b) = inner ℂ (Mᴴ.toEuclideanLin a) b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm _ (star a.ofLp)]
  simp only [toLpLin_apply, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  exact dotProduct_comm _ _

private lemma norm_sq_sub_conjTranspose_toEuclideanLin_sq {r' s' : ℕ}
    (M : Matrix (Fin r') (Fin s') ℂ) (a : EuclideanSpace ℂ (Fin r')) :
    ‖a‖ ^ 2 - ‖Mᴴ.toEuclideanLin a‖ ^ 2 =
      (star a.ofLp ⬝ᵥ ((1 - M * Mᴴ) *ᵥ a.ofLp)).re := by
  have ha : ‖a‖ ^ 2 = (star a.ofLp ⬝ᵥ a.ofLp).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) a, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    rfl
  have hMa : ‖Mᴴ.toEuclideanLin a‖ ^ 2 = (star a.ofLp ⬝ᵥ ((M * Mᴴ) *ᵥ a.ofLp)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (Mᴴ.toEuclideanLin a),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [toLpLin_apply, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  rw [ha, hMa, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re]

private noncomputable def evalEntryCLM (r' s' : ℕ) (i : Fin r') (j : Fin s') :
    Matrix (Fin r') (Fin s') ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_frobenius_norm M i j)

private noncomputable def innerToEuclideanLinCLM {r' s' : ℕ}
    (a : EuclideanSpace ℂ (Fin r')) (b : EuclideanSpace ℂ (Fin s')) :
    Matrix (Fin r') (Fin s') ℂ →L[ℂ] ℂ :=
  ∑ i : Fin r', ∑ j : Fin s', (conj (a.ofLp i) * b.ofLp j) • evalEntryCLM r' s' i j

private lemma differentiableOn_inner_toEuclideanLin {r s r' s' : ℕ}
    {U : Set (Matrix (Fin r) (Fin s) ℂ)}
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U) (a : EuclideanSpace ℂ (Fin r'))
    (b : EuclideanSpace ℂ (Fin s')) :
    DifferentiableOn ℂ (fun Z ↦ inner ℂ a ((F Z).toEuclideanLin b)) U := by
  have heq : (fun Z ↦ inner ℂ a ((F Z).toEuclideanLin b)) =
      fun Z ↦ innerToEuclideanLinCLM a b (F Z) := by
    ext Z
    rw [PiLp.inner_apply, innerToEuclideanLinCLM, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.sum_apply]
    simp only [RCLike.inner_apply, toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      _root_.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change F Z i j * b.ofLp j * conj (a.ofLp i) = (conj (a.ofLp i) * b.ofLp j) * F Z i j
      ring
  rw [heq]
  exact (innerToEuclideanLinCLM a b).differentiable.comp_differentiableOn hF

/-- If `r ≤ s` and `F` is complex differentiable on a set `U` containing
`closure (Matrix.typeIDomain r s)` and maps `Matrix.shilovBoundary r s` into
`Matrix.shilovBoundary r' s'`, then `F` maps `closure (Matrix.typeIDomain r s)` into
`closure (Matrix.typeIDomain r' s')`. -/
theorem mapsTo_closure_typeIDomain_of_mapsTo_shilovBoundary
    {r s r' s' : ℕ} (hrs : r ≤ s) {U : Set (Matrix (Fin r) (Fin s) ℂ)}
    (hU : closure (typeIDomain r s) ⊆ U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hS : Set.MapsTo F (shilovBoundary r s) (shilovBoundary r' s')) :
    Set.MapsTo F (closure (typeIDomain r s)) (closure (typeIDomain r' s')) := by
  intro Z hZ
  rw [mem_closure_typeIDomain_iff]
  have hH : (1 - F Z * (F Z)ᴴ).IsHermitian :=
    isHermitian_one.sub (isHermitian_mul_conjTranspose_self (F Z))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  let a : EuclideanSpace ℂ (Fin r') := WithLp.toLp 2 v
  let w : EuclideanSpace ℂ (Fin s') := (F Z)ᴴ.toEuclideanLin a
  have hbd : ∀ W ∈ shilovBoundary r s, ‖inner ℂ a ((F W).toEuclideanLin w)‖ ≤ ‖a‖ * ‖w‖ := by
    intro W hW
    have hFW : F W * (F W)ᴴ = 1 := mem_shilovBoundary_iff.mp (hS hW)
    have hnorm_eq : ‖a‖ ^ 2 - ‖(F W)ᴴ.toEuclideanLin a‖ ^ 2 = 0 := by
      rw [norm_sq_sub_conjTranspose_toEuclideanLin_sq, hFW, sub_self, zero_mulVec,
        dotProduct_zero, Complex.zero_re]
    have hnorm_le : ‖(F W)ᴴ.toEuclideanLin a‖ ≤ ‖a‖ := by
      nlinarith [norm_nonneg ((F W)ᴴ.toEuclideanLin a), norm_nonneg a]
    calc ‖inner ℂ a ((F W).toEuclideanLin w)‖
        = ‖inner ℂ ((F W)ᴴ.toEuclideanLin a) w‖ := by
          rw [inner_toEuclideanLin_eq_conjTranspose]
      _ ≤ ‖(F W)ᴴ.toEuclideanLin a‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ ‖a‖ * ‖w‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg w)
  have hZ_le : ‖inner ℂ a ((F Z).toEuclideanLin w)‖ ≤ ‖a‖ * ‖w‖ :=
    norm_le_of_forall_mem_shilovBoundary_of_differentiableOn hrs hU
      (differentiableOn_inner_toEuclideanLin hF a w) hbd hZ
  have hw_sq : ‖w‖ ^ 2 ≤ ‖a‖ * ‖w‖ := by
    have hself : ‖inner ℂ a ((F Z).toEuclideanLin w)‖ = ‖w‖ ^ 2 := by
      rw [inner_toEuclideanLin_eq_conjTranspose, show (F Z)ᴴ.toEuclideanLin a = w from rfl,
        inner_self_eq_norm_sq_to_K]
      simp [norm_pow]
    rwa [hself] at hZ_le
  have hw_le : ‖w‖ ≤ ‖a‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
    · rw [← hw0]; exact norm_nonneg a
    · exact le_of_mul_le_mul_right (by simpa only [sq] using hw_sq) hw_pos
  have hre : 0 ≤ (star v ⬝ᵥ ((1 - F Z * (F Z)ᴴ) *ᵥ v)).re := by
    have hdiff : 0 ≤ ‖a‖ ^ 2 - ‖w‖ ^ 2 := by
      nlinarith [norm_nonneg w, norm_nonneg a]
    simpa only [a, w, norm_sq_sub_conjTranspose_toEuclideanLin_sq] using hdiff
  have him : (star v ⬝ᵥ ((1 - F Z * (F Z)ᴴ) *ᵥ v)).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hH.star_dotProduct_mulVec_comm v v)
  exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

/-- If `r ≤ s` and `F` is complex differentiable on a set `U` containing
`closure (Matrix.typeIDomain r s)` and maps `Matrix.shilovBoundary r s` into
`Matrix.shilovBoundary r' s'`, then `1 - F Z * (F Z)ᴴ` is positive semidefinite for every
`Z ∈ Matrix.typeIDomain r s`. -/
theorem posSemidef_one_sub_mul_conjTranspose_of_mapsTo_shilovBoundary
    {r s r' s' : ℕ} (hrs : r ≤ s) {U : Set (Matrix (Fin r) (Fin s) ℂ)}
    (hU : closure (typeIDomain r s) ⊆ U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hS : Set.MapsTo F (shilovBoundary r s) (shilovBoundary r' s'))
    {Z : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ typeIDomain r s) :
    (1 - F Z * (F Z)ᴴ).PosSemidef :=
  mem_closure_typeIDomain_iff.mp
    (mapsTo_closure_typeIDomain_of_mapsTo_shilovBoundary hrs hU hF hS (subset_closure hZ))

/-- If `r ≤ s` and `F` is complex differentiable on a set `U` containing
`closure (Matrix.typeIDomain r s)` and maps `Matrix.shilovBoundary r s` into
`Matrix.shilovBoundary r' s'`, then `F` maps `Matrix.typeIDomain r s` into
`closure (Matrix.typeIDomain r' s')`. -/
theorem mapsTo_typeIDomain_closure_of_mapsTo_shilovBoundary
    {r s r' s' : ℕ} (hrs : r ≤ s) {U : Set (Matrix (Fin r) (Fin s) ℂ)}
    (hU : closure (typeIDomain r s) ⊆ U)
    {F : Matrix (Fin r) (Fin s) ℂ → Matrix (Fin r') (Fin s') ℂ}
    (hF : DifferentiableOn ℂ F U)
    (hS : Set.MapsTo F (shilovBoundary r s) (shilovBoundary r' s')) :
    Set.MapsTo F (typeIDomain r s) (closure (typeIDomain r' s')) :=
  (mapsTo_closure_typeIDomain_of_mapsTo_shilovBoundary hrs hU hF hS).mono_left subset_closure

end PositiveImage

/-! ### Part 2: Shilov-Boundary Analytic Disc and Radial Defect Limit -/

section ShilovAnalyticDisc

/-- Potapov–Hua analytic disc `ζ ↦ Φ_Z(ζ • Φ_Z(Z₀))` connecting an interior point `Z` (at `ζ = 0`)
to a Shilov boundary point `Z₀` (at `ζ = 1`) in `Matrix (Fin r) (Fin s) ℂ`. -/
noncomputable def shilovAnalyticDisc (r s : ℕ) (Z Z₀ : Matrix (Fin r) (Fin s) ℂ) (ζ : ℂ) :
    Matrix (Fin r) (Fin s) ℂ :=
  typeIMobius r s Z (ζ • typeIMobius r s Z Z₀)

/-- Definitional unfolding of `shilovAnalyticDisc`. -/
theorem shilovAnalyticDisc_def (r s : ℕ) (Z Z₀ : Matrix (Fin r) (Fin s) ℂ) (ζ : ℂ) :
    shilovAnalyticDisc r s Z Z₀ ζ = typeIMobius r s Z (ζ • typeIMobius r s Z Z₀) := by rfl

/-- Radial boundary defect matrix `2 • (L_Z(Φ_Z(Z₀)) * L_Z(Φ_Z(Z₀))ᴴ)` of
`shilovAnalyticDisc r s Z Z₀` at `ζ = 1`. -/
noncomputable def shilovDiscDefect (r s : ℕ) (Z Z₀ : Matrix (Fin r) (Fin s) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  (2 : ℝ) •
    (typeIMobiusDefectFactor r s Z (typeIMobius r s Z Z₀) *
      (typeIMobiusDefectFactor r s Z (typeIMobius r s Z Z₀))ᴴ)

/-- Definitional unfolding of `shilovDiscDefect`. -/
theorem shilovDiscDefect_def (r s : ℕ) (Z Z₀ : Matrix (Fin r) (Fin s) ℂ) :
    shilovDiscDefect r s Z Z₀ =
      (2 : ℝ) •
        (typeIMobiusDefectFactor r s Z (typeIMobius r s Z Z₀) *
          (typeIMobiusDefectFactor r s Z (typeIMobius r s Z Z₀))ᴴ) := by rfl

private lemma one_sub_smul_mul_conjTranspose_of_mem_shilovBoundary {r s : ℕ}
    {W₀ : Matrix (Fin r) (Fin s) ℂ} (hW₀ : W₀ ∈ shilovBoundary r s) (ζ : ℂ) :
    1 - (ζ • W₀) * (ζ • W₀)ᴴ = (1 - ‖ζ‖ ^ 2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  have hmul : (ζ • W₀) * (ζ • W₀)ᴴ = (‖ζ‖ ^ 2 : ℝ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, mem_shilovBoundary_iff.mp hW₀,
      smul_smul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  rw [hmul, sub_smul, one_smul]

/-- For `Z ∈ Matrix.typeIDomain r s`, `shilovAnalyticDisc r s Z Z₀` evaluates to `Z` at
`0`. -/
@[simp]
theorem shilovAnalyticDisc_zero {r s : ℕ} {Z Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIDomain r s) :
    shilovAnalyticDisc r s Z Z₀ 0 = Z := by
  rw [shilovAnalyticDisc_def, zero_smul, typeIMobius_zero_right hZ]

/-- For `Z ∈ Matrix.typeIDomain r s` and `Z₀ ∈ Matrix.shilovBoundary r s`,
`shilovAnalyticDisc r s Z Z₀` evaluates to `Z₀` at `1`. -/
@[simp]
theorem shilovAnalyticDisc_one {r s : ℕ} {Z Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIDomain r s) (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    shilovAnalyticDisc r s Z Z₀ 1 = Z₀ := by
  rw [shilovAnalyticDisc_def, one_smul]
  exact typeIMobius_involutive_on_closure hZ (shilovBoundary_subset_closure_typeIDomain r s hZ₀)

/-- For `Z ∈ Matrix.typeIDomain r s`, `Z₀ ∈ Matrix.shilovBoundary r s`, and `‖ζ‖ < 1`,
`shilovAnalyticDisc r s Z Z₀ ζ` lies in `Matrix.typeIDomain r s`. -/
theorem shilovAnalyticDisc_mem_typeIDomain {r s : ℕ} {Z Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIDomain r s) (hZ₀ : Z₀ ∈ shilovBoundary r s) {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    shilovAnalyticDisc r s Z Z₀ ζ ∈ typeIDomain r s := by
  have hW₀ : typeIMobius r s Z Z₀ ∈ shilovBoundary r s := mapsTo_typeIMobius_shilovBoundary hZ hZ₀
  have hζW₀ : ζ • typeIMobius r s Z Z₀ ∈ typeIDomain r s := by
    rw [mem_typeIDomain_iff, one_sub_smul_mul_conjTranspose_of_mem_shilovBoundary hW₀]
    exact Matrix.PosDef.one.smul (by nlinarith [norm_nonneg ζ])
  exact mapsTo_typeIMobius_typeIDomain hZ hζW₀

/-- For `Z ∈ Matrix.typeIDomain r s`, `Z₀ ∈ Matrix.shilovBoundary r s`, and `‖ζ‖ ≤ 1`,
`shilovAnalyticDisc r s Z Z₀ ζ` lies in `closure (Matrix.typeIDomain r s)`. -/
theorem shilovAnalyticDisc_mem_closure_typeIDomain {r s : ℕ} {Z Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIDomain r s) (hZ₀ : Z₀ ∈ shilovBoundary r s) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    shilovAnalyticDisc r s Z Z₀ ζ ∈ closure (typeIDomain r s) := by
  have hW₀ : typeIMobius r s Z Z₀ ∈ shilovBoundary r s := mapsTo_typeIMobius_shilovBoundary hZ hZ₀
  have hζW₀ : ζ • typeIMobius r s Z Z₀ ∈ closure (typeIDomain r s) := by
    rw [mem_closure_typeIDomain_iff, one_sub_smul_mul_conjTranspose_of_mem_shilovBoundary hW₀]
    exact Matrix.PosSemidef.one.smul (by nlinarith [norm_nonneg ζ])
  exact mapsTo_typeIMobius_closure_typeIDomain hZ hζW₀

/-- For `Z ∈ Matrix.typeIDomain r s`, `Z₀ ∈ Matrix.shilovBoundary r s`, and `‖ζ‖ = 1`,
`shilovAnalyticDisc r s Z Z₀ ζ` lies in `Matrix.shilovBoundary r s`. -/
theorem shilovAnalyticDisc_mem_shilovBoundary {r s : ℕ} {Z Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIDomain r s) (hZ₀ : Z₀ ∈ shilovBoundary r s) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    shilovAnalyticDisc r s Z Z₀ ζ ∈ shilovBoundary r s := by
  have hW₀ : typeIMobius r s Z Z₀ ∈ shilovBoundary r s := mapsTo_typeIMobius_shilovBoundary hZ hZ₀
  have hζW₀ : ζ • typeIMobius r s Z Z₀ ∈ shilovBoundary r s := by
    have h0 : 1 - (ζ • typeIMobius r s Z Z₀) * (ζ • typeIMobius r s Z Z₀)ᴴ = 0 := by
      rw [one_sub_smul_mul_conjTranspose_of_mem_shilovBoundary hW₀, hζ]
      simp
    exact mem_shilovBoundary_iff.mpr (sub_eq_zero.mp h0).symm
  exact mapsTo_typeIMobius_shilovBoundary hZ hζW₀

/-- For `Z ∈ Matrix.typeIDomain r s`, `Z₀ ∈ Matrix.shilovBoundary r s`, and any open neighborhood
`U` of `closure (Matrix.typeIDomain r s)`, `shilovAnalyticDisc r s Z Z₀` is complex
differentiable on an open neighborhood `W` of `Metric.closedBall (0 : ℂ) 1` mapping `W` into `U`. -/
theorem exists_open_superset_closedBall_shilovAnalyticDisc {r s : ℕ}
    {Z Z₀ : Matrix (Fin r) (Fin s) ℂ} (hZ : Z ∈ typeIDomain r s)
    (hZ₀ : Z₀ ∈ shilovBoundary r s) {U : Set (Matrix (Fin r) (Fin s) ℂ)}
    (hU_open : IsOpen U) (hU_sub : closure (typeIDomain r s) ⊆ U) :
    ∃ W : Set ℂ, IsOpen W ∧ Metric.closedBall (0 : ℂ) 1 ⊆ W ∧
      DifferentiableOn ℂ (shilovAnalyticDisc r s Z Z₀) W ∧
      Set.MapsTo (shilovAnalyticDisc r s Z Z₀) W U := by
  let W₀ := typeIMobius r s Z Z₀
  have hW₀ : W₀ ∈ shilovBoundary r s := mapsTo_typeIMobius_shilovBoundary hZ hZ₀
  let g : ℂ → Matrix (Fin r) (Fin s) ℂ := fun ζ ↦ ζ • W₀
  have hg_diff : Differentiable ℂ g := differentiable_id.smul_const W₀
  let W₁ : Set ℂ := g ⁻¹' typeIMobiusDomain r s Z
  have hW₁_open : IsOpen W₁ := (isOpen_typeIMobiusDomain r s Z).preimage hg_diff.continuous
  have hγ_diff : DifferentiableOn ℂ (shilovAnalyticDisc r s Z Z₀) W₁ :=
    (differentiableOn_typeIMobius r s Z).comp hg_diff.differentiableOn
      (mapsTo_preimage g (typeIMobiusDomain r s Z))
  refine ⟨W₁ ∩ shilovAnalyticDisc r s Z Z₀ ⁻¹' U,
    hγ_diff.continuousOn.isOpen_inter_preimage hW₁_open hU_open, fun ζ hζ ↦ ⟨?_, ?_⟩,
    hγ_diff.mono inter_subset_left, fun _ h ↦ h.2⟩
  · have hle : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
    have hcl : g ζ ∈ closure (typeIDomain r s) := by
      rw [mem_closure_typeIDomain_iff, one_sub_smul_mul_conjTranspose_of_mem_shilovBoundary hW₀]
      exact Matrix.PosSemidef.one.smul (by nlinarith [norm_nonneg ζ])
    exact closure_typeIDomain_subset_typeIMobiusDomain hZ hcl
  · exact hU_sub (shilovAnalyticDisc_mem_closure_typeIDomain hZ hZ₀ (mem_closedBall_zero_iff.mp hζ))

/-- For `Z ∈ Matrix.typeIDomain r s` and `Z₀ ∈ Matrix.shilovBoundary r s`, the radial boundary
defect `shilovDiscDefect r s Z Z₀` is positive definite. -/
theorem posDef_shilovDiscDefect {r s : ℕ} {Z Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIDomain r s) (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    (shilovDiscDefect r s Z Z₀).PosDef := by
  have hW₀_dom : typeIMobius r s Z Z₀ ∈ typeIMobiusDomain r s Z :=
    closure_typeIDomain_subset_typeIMobiusDomain hZ
      (shilovBoundary_subset_closure_typeIDomain r s
        (mapsTo_typeIMobius_shilovBoundary hZ hZ₀))
  rw [shilovDiscDefect_def]
  exact (posDef_typeIMobiusDefectFactor_mul_conjTranspose hZ hW₀_dom).smul two_pos

/-- Radial boundary defect limit for `shilovAnalyticDisc`: for `Z ∈ Matrix.typeIDomain r s`
and `Z₀ ∈ Matrix.shilovBoundary r s`,
`((1 - t)⁻¹ : ℝ) • (1 - γ t * (γ t)ᴴ) → shilovDiscDefect r s Z Z₀` as `t → 1⁻`. -/
theorem tendsto_one_sub_shilovAnalyticDisc_div {r s : ℕ} {Z Z₀ : Matrix (Fin r) (Fin s) ℂ}
    (hZ : Z ∈ typeIDomain r s) (hZ₀ : Z₀ ∈ shilovBoundary r s) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ((1 - t)⁻¹ : ℝ) •
          (1 - shilovAnalyticDisc r s Z Z₀ t * (shilovAnalyticDisc r s Z Z₀ t)ᴴ))
      (𝓝[<] 1) (𝓝 (shilovDiscDefect r s Z Z₀)) := by
  let W₀ := typeIMobius r s Z Z₀
  have hW₀ : W₀ ∈ shilovBoundary r s := mapsTo_typeIMobius_shilovBoundary hZ hZ₀
  have hW₀_dom : W₀ ∈ typeIMobiusDomain r s Z :=
    closure_typeIDomain_subset_typeIMobiusDomain hZ
      (shilovBoundary_subset_closure_typeIDomain r s hW₀)
  let R : ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun t ↦ typeIMobiusDefectFactor r s Z ((t : ℂ) • W₀)
  have hR_one : R 1 = typeIMobiusDefectFactor r s Z W₀ := by
    simp [R]
  have hR_cont : ContinuousAt R 1 := by
    let g : ℝ → Matrix (Fin r) (Fin s) ℂ := fun t ↦ (t : ℂ) • W₀
    have hL_at : ContinuousAt (typeIMobiusDefectFactor r s Z) (g 1) := by
      change ContinuousAt (typeIMobiusDefectFactor r s Z) (((1 : ℝ) : ℂ) • W₀)
      rw [Complex.ofReal_one, one_smul]
      exact ((isOpen_typeIMobiusDomain r s Z).continuousOn_iff.mp
        (continuousOn_typeIMobiusDefectFactor r s Z)) hW₀_dom
    have hg_cont : Continuous g := Complex.continuous_ofReal.smul continuous_const
    exact ContinuousAt.comp (f := g) (x := 1) hL_at hg_cont.continuousAt
  have hprod_cont : ContinuousAt (fun t : ℝ ↦ (1 + t : ℝ) • (R t * (R t)ᴴ)) 1 := by
    have hmul : ContinuousAt (fun t : ℝ ↦ R t * (R t)ᴴ) 1 :=
      (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).continuousAt.comp hR_cont
    exact (continuous_const.add continuous_id).continuousAt.smul hmul
  have htarget : (1 + (1 : ℝ) : ℝ) • (R 1 * (R 1)ᴴ) = shilovDiscDefect r s Z Z₀ := by
    rw [show (1 + (1 : ℝ) : ℝ) = 2 by norm_num, hR_one, shilovDiscDefect_def]
  have hlim_rhs : Filter.Tendsto (fun t : ℝ ↦ (1 + t : ℝ) • (R t * (R t)ᴴ))
      (𝓝[<] 1) (𝓝 (shilovDiscDefect r s Z Z₀)) :=
    htarget ▸ hprod_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim_rhs.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  have ht_norm : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨ht.1, ht.2⟩
  have ht_dom : (t : ℂ) • W₀ ∈ typeIMobiusDomain r s Z := by
    have ht_cl : (t : ℂ) • W₀ ∈ closure (typeIDomain r s) := by
      rw [mem_closure_typeIDomain_iff, one_sub_smul_mul_conjTranspose_of_mem_shilovBoundary hW₀]
      exact Matrix.PosSemidef.one.smul (by nlinarith [norm_nonneg (t : ℂ)])
    exact closure_typeIDomain_subset_typeIMobiusDomain hZ ht_cl
  have hsq : ‖(t : ℂ)‖ ^ 2 = t ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdef : 1 - shilovAnalyticDisc r s Z Z₀ t * (shilovAnalyticDisc r s Z Z₀ t)ᴴ =
      (1 - t ^ 2 : ℝ) • (R t * (R t)ᴴ) := by
    rw [shilovAnalyticDisc_def, one_sub_typeIMobius_mul_conjTranspose hZ ht_dom,
      one_sub_smul_mul_conjTranspose_of_mem_shilovBoundary hW₀, hsq, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul]
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  have hscalar : (1 - t)⁻¹ * (1 - t ^ 2) = 1 + t := by
    have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hdef, smul_smul, hscalar]

end ShilovAnalyticDisc

end Papers.arxiv_2609_06348
