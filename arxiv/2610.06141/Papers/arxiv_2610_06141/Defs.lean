module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beata Deregowska, Barbara Lewandowska, "Projection Constants and Banach-Mazur Distance in
Codimension Two", arXiv:2610.06141, https://arxiv.org/abs/2610.06141. Original paper copyright (c)
2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.InftyProjection

/-!
# Shared Definitions for Codimension-Two Projection Constants and Banach--Mazur Bounds

This module defines the shared finite-dimensional $\ell_1^N$ / $\ell_\infty^N$ duality interface,
codimension-two annihilator kernels, determinant-difference vectors $\Delta_i$ and entries
$\Delta_{ij}$, good coordinate sets, the column-block condition `\eqref{colcomb}`, and the
higher-codimension counterexample subspaces $V \subseteq \ell_\infty^5(\mathbb{R})$ and
$W_n \subseteq \ell_\infty^{2n}(\mathbb{R})$ from Beata Deregowska and Barbara Lewandowska,
*Projection Constants and Banach-Mazur Distance in Codimension Two* (`arXiv:2610.06141`).

## Main declarations

- **Dual pairing $(\ell_\infty^N(\mathbb{R}))^* \cong \ell_1^N(\mathbb{R})$**:
  - `Papers.arxiv_2610_06141.l1Pairing`, `Papers.arxiv_2610_06141.l1Pairing_def`,
    `Papers.arxiv_2610_06141.l1Pairing_apply`,
    `Papers.arxiv_2610_06141.l1Pairing_add`, `Papers.arxiv_2610_06141.l1Pairing_smul`,
    `Papers.arxiv_2610_06141.l1Pairing_neg`,
    `Papers.arxiv_2610_06141.l1Pairing_sub`, `Papers.arxiv_2610_06141.l1Pairing_zero`,
    `Papers.arxiv_2610_06141.l1Pairing_single`:
    canonical pairing of $\ell_1^N(\mathbb{R})$ with $\ell_\infty^N(\mathbb{R})$.
  - `Papers.arxiv_2610_06141.norm_l1Pairing_eq`, `Papers.arxiv_2610_06141.l1StrongDualEquiv`,
    `Papers.arxiv_2610_06141.l1StrongDualEquiv_apply`,
    `Papers.arxiv_2610_06141.l1StrongDualEquiv_symm_apply`,
    `Papers.arxiv_2610_06141.l1StrongDualEquiv_symm_eq`:
    exact operator norm equality and linear isometric equivalence.
- **Annihilator kernels and codimension-one / codimension-two subspaces**:
  - `Papers.arxiv_2610_06141.dualAnnihilatorKer`,
    `Papers.arxiv_2610_06141.dualAnnihilatorKer_def`,
    `Papers.arxiv_2610_06141.mem_dualAnnihilatorKer_iff`,
    `Papers.arxiv_2610_06141.finrank_dualAnnihilatorKer_of_linearIndependent`,
    `Papers.arxiv_2610_06141.exists_linearIndependent_dualAnnihilatorKer_eq`,
    `Papers.arxiv_2610_06141.exists_nonzero_l1_ker_eq_of_codim_one`.
- **Determinant-difference vectors $\Delta_i$ and entries $\Delta_{ij}$**:
  - `Papers.arxiv_2610_06141.deltaVec`, `Papers.arxiv_2610_06141.deltaVec_def`,
    `Papers.arxiv_2610_06141.deltaVec_apply`,
    `Papers.arxiv_2610_06141.deltaVec_mem_span`, `Papers.arxiv_2610_06141.l1Pairing_deltaVec`,
    `Papers.arxiv_2610_06141.l1Pairing_deltaVec_eq_zero_of_mem`.
  - `Papers.arxiv_2610_06141.deltaEntry`, `Papers.arxiv_2610_06141.deltaEntry_def`,
    `Papers.arxiv_2610_06141.deltaEntry_eq_deltaVec_apply`,
    `Papers.arxiv_2610_06141.deltaEntry_self`, `Papers.arxiv_2610_06141.deltaEntry_skew`,
    `Papers.arxiv_2610_06141.norm_deltaVec_eq_sum`.
- **Good coordinate sets and column-block condition**:
  - `Papers.arxiv_2610_06141.IsGoodSet`, `Papers.arxiv_2610_06141.isGoodSet_def`,
    `Papers.arxiv_2610_06141.isGoodSet_iff`,
    `Papers.arxiv_2610_06141.IsGoodSet.exists_index_abs_eq_one`,
    `Papers.arxiv_2610_06141.IsGoodSet.nonempty`,
    `Papers.arxiv_2610_06141.IsGoodSet.mono`.
  - `Papers.arxiv_2610_06141.HasColumnBlockBound`,
    `Papers.arxiv_2610_06141.hasColumnBlockBound_def`,
    `Papers.arxiv_2610_06141.hasColumnBlockBound_iff`.
- **Higher-codimension counterexample spaces ($u, v, V, W_n$)**:
  - `Papers.arxiv_2610_06141.counterU`, `Papers.arxiv_2610_06141.counterU_def`,
    `Papers.arxiv_2610_06141.counterU_apply`,
    `Papers.arxiv_2610_06141.counterV`, `Papers.arxiv_2610_06141.counterV_def`,
    `Papers.arxiv_2610_06141.counterV_apply`,
    `Papers.arxiv_2610_06141.counterSpaceV`, `Papers.arxiv_2610_06141.counterSpaceV_def`,
    `Papers.arxiv_2610_06141.mem_counterSpaceV_iff`,
    `Papers.arxiv_2610_06141.counterU_mem_counterSpaceV`,
    `Papers.arxiv_2610_06141.counterV_mem_counterSpaceV`,
    `Papers.arxiv_2610_06141.linearIndependent_counterU_counterV`,
    `Papers.arxiv_2610_06141.finrank_counterSpaceV`.
  - `Papers.arxiv_2610_06141.counterEmbed`,
    `Papers.arxiv_2610_06141.counterEmbed_apply_lt_five`,
    `Papers.arxiv_2610_06141.counterEmbed_apply_five`,
    `Papers.arxiv_2610_06141.counterEmbed_apply_eq_five`,
    `Papers.arxiv_2610_06141.counterEmbed_apply_pair_left`,
    `Papers.arxiv_2610_06141.counterEmbed_apply_pair_right`,
    `Papers.arxiv_2610_06141.counterEmbed_apply_ge_six`,
    `Papers.arxiv_2610_06141.counterEmbed_injective`,
    `Papers.arxiv_2610_06141.counterEmbed_mem_counterSpaceW`.
  - `Papers.arxiv_2610_06141.counterSpaceW`, `Papers.arxiv_2610_06141.counterSpaceW_def`,
    `Papers.arxiv_2610_06141.finrank_counterSpaceW`,
    `Papers.arxiv_2610_06141.mem_counterSpaceW_iff`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`Notation`): `Papers.arxiv_2610_06141.l1Pairing`,
  `Papers.arxiv_2610_06141.l1StrongDualEquiv`,
  `Papers.arxiv_2610_06141.dualAnnihilatorKer`, `Papers.arxiv_2610_06141.deltaVec`,
  `Papers.arxiv_2610_06141.deltaEntry`.
- Section 2: `Papers.arxiv_2610_06141.IsGoodSet`.
- Section 3:
  `Papers.arxiv_2610_06141.HasColumnBlockBound`, `Papers.arxiv_2610_06141.counterU`,
  `Papers.arxiv_2610_06141.counterV`,
  `Papers.arxiv_2610_06141.counterSpaceV`, `Papers.arxiv_2610_06141.counterEmbed`,
  `Papers.arxiv_2610_06141.counterSpaceW`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_06141

open Module
open scoped ENNReal

/-! ### Dual pairing between $\ell_1^N(\mathbb{R})$ and $\ell_\infty^N(\mathbb{R})$ -/

section DualPairing

/-- The canonical continuous linear functional on `PiLp ∞ (fun _ : Fin N ↦ ℝ)` induced by
`f : PiLp 1 (fun _ : Fin N ↦ ℝ)` via the coordinate pairing `x ↦ ∑ i : Fin N, f i * x i`. -/
noncomputable def l1Pairing {N : ℕ} (f : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑ i : Fin N, f i * x i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
    ‖f‖
    fun x ↦ by
      rw [Real.norm_eq_abs, PiLp.norm_eq_of_L1]
      calc |∑ i : Fin N, f i * x i|
          ≤ ∑ i : Fin N, |f i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin N, |f i| * |x i| := by simp_rw [abs_mul]
        _ ≤ ∑ i : Fin N, |f i| * ‖x‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (abs_nonneg _)
        _ = (∑ i : Fin N, ‖f i‖) * ‖x‖ := by
            rw [← Finset.sum_mul]
            simp_rw [Real.norm_eq_abs]

/-- Defining formula for `Papers.arxiv_2610_06141.l1Pairing`. -/
theorem l1Pairing_def {N : ℕ} (f : PiLp 1 (fun _ : Fin N ↦ ℝ))
    (x : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    l1Pairing f x = ∑ i : Fin N, f i * x i :=
  (rfl)

/-- Coordinate sum evaluation of `Papers.arxiv_2610_06141.l1Pairing`. -/
@[simp, grind =]
theorem l1Pairing_apply {N : ℕ} (f : PiLp 1 (fun _ : Fin N ↦ ℝ))
    (x : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    l1Pairing f x = ∑ i : Fin N, f i * x i :=
  (rfl)

/-- Vanishing of `Papers.arxiv_2610_06141.l1Pairing` at `0`. -/
theorem l1Pairing_zero {N : ℕ} :
    l1Pairing (0 : PiLp 1 (fun _ : Fin N ↦ ℝ)) = 0 := by
  ext x
  simp

/-- Additivity of `Papers.arxiv_2610_06141.l1Pairing` in its `ℓ_1^N` argument. -/
theorem l1Pairing_add {N : ℕ} (f g : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    l1Pairing (f + g) = l1Pairing f + l1Pairing g := by
  ext x
  simp [add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `Papers.arxiv_2610_06141.l1Pairing` in its `ℓ_1^N` argument. -/
theorem l1Pairing_smul {N : ℕ} (c : ℝ) (f : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    l1Pairing (c • f) = c • l1Pairing f := by
  ext x
  simp [Finset.mul_sum, mul_assoc]

/-- Negation compatibility of `Papers.arxiv_2610_06141.l1Pairing` in its `ℓ_1^N` argument. -/
theorem l1Pairing_neg {N : ℕ} (f : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    l1Pairing (-f) = -l1Pairing f := by
  ext x
  simp [Finset.sum_neg_distrib]

/-- Subtraction compatibility of `Papers.arxiv_2610_06141.l1Pairing` in its `ℓ_1^N` argument. -/
theorem l1Pairing_sub {N : ℕ} (f g : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    l1Pairing (f - g) = l1Pairing f - l1Pairing g := by
  ext x
  simp [sub_mul, Finset.sum_sub_distrib]

/-- Evaluation of `Papers.arxiv_2610_06141.l1Pairing` on a single coordinate vector. -/
theorem l1Pairing_single {N : ℕ} (f : PiLp 1 (fun _ : Fin N ↦ ℝ)) (i : Fin N) (a : ℝ) :
    l1Pairing f (PiLp.single ∞ i a) = f i * a := by
  simp [PiLp.single_apply]

/-- The operator norm of `Papers.arxiv_2610_06141.l1Pairing f` on `ℓ_∞^N(ℝ)` equals the `ℓ_1^N`
norm of `f`. -/
theorem norm_l1Pairing_eq {N : ℕ} (f : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    ‖l1Pairing f‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _
  · let x : PiLp ∞ (fun _ : Fin N ↦ ℝ) :=
      WithLp.toLp ∞ fun i ↦ if 0 ≤ f i then 1 else -1
    have hx_norm : ‖x‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]
      rcases isEmpty_or_nonempty (Fin N) with hN | hN
      · simp
      · refine ciSup_le fun i ↦ ?_
        change |(if 0 ≤ f i then (1 : ℝ) else -1)| ≤ 1
        split_ifs <;> norm_num
    have hfx : l1Pairing f x = ‖f‖ := by
      rw [l1Pairing_apply, PiLp.norm_eq_of_L1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change f i * (if 0 ≤ f i then 1 else -1) = |f i|
      split_ifs with hi
      · simp [abs_of_nonneg hi]
      · simp [abs_of_neg (not_le.1 hi)]
    calc ‖f‖ = l1Pairing f x := hfx.symm
      _ ≤ ‖l1Pairing f x‖ := Real.le_norm_self _
      _ ≤ ‖l1Pairing f‖ * ‖x‖ := (l1Pairing f).le_opNorm x
      _ ≤ ‖l1Pairing f‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
      _ = ‖l1Pairing f‖ := mul_one _

/-- Isometric linear equivalence
`PiLp 1 (fun _ : Fin N ↦ ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))`. -/
noncomputable def l1StrongDualEquiv (N : ℕ) :
    PiLp 1 (fun _ : Fin N ↦ ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) where
  toFun := l1Pairing
  invFun φ := WithLp.toLp 1 fun i ↦ φ (PiLp.single ∞ i 1)
  left_inv f := by
    ext i
    rw [PiLp.toLp_apply, l1Pairing_single, mul_one]
  right_inv φ := by
    ext x
    have hx : x = ∑ i : Fin N, x i • PiLp.single ∞ i (1 : ℝ) := by
      ext j
      change PiLp.projₗ (𝕜 := ℝ) ∞ (fun _ : Fin N ↦ ℝ) j x =
        PiLp.projₗ (𝕜 := ℝ) ∞ (fun _ : Fin N ↦ ℝ) j (∑ i : Fin N, x i • PiLp.single ∞ i (1 : ℝ))
      rw [map_sum]
      simp [PiLp.single_apply]
    conv_rhs => rw [hx]
    simp [map_sum, mul_comm]
  map_add' := l1Pairing_add
  map_smul' := l1Pairing_smul
  norm_map' := norm_l1Pairing_eq

/-- Forward evaluation of `Papers.arxiv_2610_06141.l1StrongDualEquiv`. -/
@[simp]
theorem l1StrongDualEquiv_apply (N : ℕ) (f : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    l1StrongDualEquiv N f = l1Pairing f :=
  (rfl)

/-- Coordinate evaluation of `(Papers.arxiv_2610_06141.l1StrongDualEquiv N).symm`. -/
@[simp]
theorem l1StrongDualEquiv_symm_apply (N : ℕ)
    (φ : StrongDual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (i : Fin N) :
    (l1StrongDualEquiv N).symm φ i = φ (PiLp.single ∞ i 1) :=
  (rfl)

/-- Unapplied formula for `(Papers.arxiv_2610_06141.l1StrongDualEquiv N).symm`. -/
theorem l1StrongDualEquiv_symm_eq (N : ℕ)
    (φ : StrongDual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) :
    (l1StrongDualEquiv N).symm φ = WithLp.toLp 1 (fun i ↦ φ (PiLp.single ∞ i 1)) :=
  (rfl)

end DualPairing

/-! ### Annihilator kernels and codimension-one / codimension-two subspaces -/

section Annihilators

/-- Joint kernel in `ℓ_∞^4(ℝ)` of two functionals represented by `f, g : ℓ_1^4(ℝ)`. -/
noncomputable def dualAnnihilatorKer (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) :
    Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) :=
  LinearMap.ker (l1Pairing f).toLinearMap ⊓ LinearMap.ker (l1Pairing g).toLinearMap

/-- Defining formula for `Papers.arxiv_2610_06141.dualAnnihilatorKer`. -/
theorem dualAnnihilatorKer_def (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) :
    dualAnnihilatorKer f g =
      LinearMap.ker (l1Pairing f).toLinearMap ⊓ LinearMap.ker (l1Pairing g).toLinearMap :=
  (rfl)

/-- Membership criterion for `Papers.arxiv_2610_06141.dualAnnihilatorKer`. -/
theorem mem_dualAnnihilatorKer_iff (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ))
    (x : PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) :
    x ∈ dualAnnihilatorKer f g ↔ l1Pairing f x = 0 ∧ l1Pairing g x = 0 := by
  simp [dualAnnihilatorKer_def]

private theorem finrank_piLp_top_fin (N : ℕ) :
    Module.finrank ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) = N := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv ∞ ℝ (Fin N → ℝ)), Module.finrank_fin_fun]

private noncomputable def l1ToModuleDualEquiv (N : ℕ) :
    PiLp 1 (fun _ : Fin N ↦ ℝ) ≃ₗ[ℝ] Module.Dual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) where
  toFun f := (l1Pairing f).toLinearMap
  invFun φ := WithLp.toLp 1 fun i ↦ φ (PiLp.single ∞ i 1)
  left_inv f := by
    ext i
    change l1Pairing f (PiLp.single ∞ i 1) = f i
    rw [l1Pairing_single, mul_one]
  right_inv φ := by
    ext x
    have hx : x = ∑ i : Fin N, x i • PiLp.single ∞ i (1 : ℝ) := by
      ext j
      change PiLp.projₗ (𝕜 := ℝ) ∞ (fun _ : Fin N ↦ ℝ) j x =
        PiLp.projₗ (𝕜 := ℝ) ∞ (fun _ : Fin N ↦ ℝ) j (∑ i : Fin N, x i • PiLp.single ∞ i (1 : ℝ))
      rw [map_sum]
      simp [PiLp.single_apply]
    change l1Pairing (WithLp.toLp 1 fun i ↦ φ (PiLp.single ∞ i 1)) x = φ x
    conv_rhs => rw [hx]
    rw [l1Pairing_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.toLp_apply, map_smul, smul_eq_mul, mul_comm]
  map_add' f g := congrArg ContinuousLinearMap.toLinearMap (l1Pairing_add f g)
  map_smul' c f := congrArg ContinuousLinearMap.toLinearMap (l1Pairing_smul c f)

/-- If `f, g : ℓ_1^4(ℝ)` are linearly independent, then their joint annihilator kernel in
`ℓ_∞^4(ℝ)` has dimension `2`. -/
theorem finrank_dualAnnihilatorKer_of_linearIndependent
    {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)} (hfg : LinearIndependent ℝ ![f, g]) :
    Module.finrank ℝ (dualAnnihilatorKer f g) = 2 := by
  let ι := (l1ToModuleDualEquiv 4).toLinearMap
  have hlin : LinearIndependent ℝ (ι ∘ ![f, g]) :=
    hfg.map' ι (LinearMap.ker_eq_bot.2 (l1ToModuleDualEquiv 4).injective)
  let Φ : Subspace ℝ (Module.Dual ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))) :=
    Submodule.span ℝ (Set.range (ι ∘ ![f, g]))
  have hΦ_dim : Module.finrank ℝ Φ = 2 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  have hco : Φ.dualCoannihilator = dualAnnihilatorKer f g := by
    ext x
    rw [Submodule.mem_dualCoannihilator, mem_dualAnnihilatorKer_iff]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · exact hx (ι (![f, g] 0)) (Submodule.subset_span ⟨0, rfl⟩)
      · exact hx (ι (![f, g] 1)) (Submodule.subset_span ⟨1, rfl⟩)
    · intro hx φ hφ
      have hspan : Φ ≤ LinearMap.ker (Module.Dual.eval ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) x) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hx.1
        · exact hx.2
      exact hspan hφ
  have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  rw [hΦ_dim, hco, finrank_piLp_top_fin 4] at hsum
  omega

/-- Every `2`-dimensional subspace `V` of `ℓ_∞^4(ℝ)` is the joint annihilator kernel of two
linearly independent functionals `f, g : ℓ_1^4(ℝ)`. -/
theorem exists_linearIndependent_dualAnnihilatorKer_eq
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))) (hV : Module.finrank ℝ V = 2) :
    ∃ f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ),
      LinearIndependent ℝ ![f, g] ∧ V = dualAnnihilatorKer f g := by
  let E := PiLp ∞ (fun _ : Fin 4 ↦ ℝ)
  have hquot_dim : Module.finrank ℝ (E ⧸ V) = 2 := by
    have hsum : Module.finrank ℝ (E ⧸ V) + Module.finrank ℝ V = Module.finrank ℝ E :=
      V.finrank_quotient_add_finrank
    rw [hV, finrank_piLp_top_fin 4] at hsum
    omega
  have hann_dim : Module.finrank ℝ V.dualAnnihilator = 2 := by
    rw [← (Subspace.quotEquivAnnihilator V).finrank_eq, hquot_dim]
  let A : Submodule ℝ (PiLp 1 (fun _ : Fin 4 ↦ ℝ)) :=
    V.dualAnnihilator.comap (l1ToModuleDualEquiv 4).toLinearMap
  have hA_equiv : A ≃ₗ[ℝ] V.dualAnnihilator :=
    ((l1ToModuleDualEquiv 4).submoduleMap A).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective
        (l1ToModuleDualEquiv 4).surjective V.dualAnnihilator))
  have hA_dim : Module.finrank ℝ A = 2 := by
    rw [hA_equiv.finrank_eq, hann_dim]
  have hA_ne_bot : A ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hA_dim
    omega
  obtain ⟨f, hfA, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA_ne_bot
  have hspan_f_le : Submodule.span ℝ {f} ≤ A := Submodule.span_le.2 (Set.singleton_subset_iff.2 hfA)
  have hspan_f_ne : Submodule.span ℝ {f} ≠ A := by
    intro heq
    have h1 : Module.finrank ℝ (Submodule.span ℝ {f}) = 1 := finrank_span_singleton hf_ne
    rw [heq, hA_dim] at h1
    omega
  obtain ⟨g, hgA, hg_not_mem⟩ : ∃ g ∈ A, g ∉ Submodule.span ℝ {f} := by
    by_contra hnone
    push Not at hnone
    exact hspan_f_ne (le_antisymm hspan_f_le fun x hx ↦ hnone x hx)
  have hfg_lin : LinearIndependent ℝ ![f, g] := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have hc' : c 0 • f + c 1 • g = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hmem : g ∈ Submodule.span ℝ {f} := by
        rw [Submodule.mem_span_singleton]
        refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
        have hmul : c 1 • g = -(c 0 • f) := eq_neg_of_add_eq_zero_right hc'
        calc (-(c 1)⁻¹ * c 0) • f
            = (c 1)⁻¹ • (-(c 0 • f)) := by rw [neg_mul, neg_smul, smul_neg, smul_smul]
          _ = (c 1)⁻¹ • (c 1 • g) := by rw [hmul]
          _ = g := inv_smul_smul₀ h1 g
      exact hg_not_mem hmem
    have hc0 : c 0 = 0 := by
      have hc0' : c 0 • f = 0 := by simpa [hc1] using hc'
      exact (smul_eq_zero.1 hc0').resolve_right hf_ne
    fin_cases i
    · exact hc0
    · exact hc1
  have hspan_fg_le : Submodule.span ℝ {f, g} ≤ A := by
    refine Submodule.span_le.2 ?_
    rintro y (rfl | rfl)
    · exact hfA
    · exact hgA
  have hspan_fg_eq : Submodule.span ℝ {f, g} = A := by
    have hrange : Set.range ![f, g] = {f, g} := by
      ext y
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    refine Submodule.eq_of_le_of_finrank_eq hspan_fg_le ?_
    rw [← hrange, finrank_span_eq_card hfg_lin, Fintype.card_fin, hA_dim]
  refine ⟨f, g, hfg_lin, ?_⟩
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V)]
  ext x
  rw [Submodule.mem_dualCoannihilator, mem_dualAnnihilatorKer_iff]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · change (l1ToModuleDualEquiv 4 f) x = 0
      exact hx _ hfA
    · change (l1ToModuleDualEquiv 4 g) x = 0
      exact hx _ hgA
  · rintro ⟨hx0, hx1⟩ φ hφ
    have hmemA : (l1ToModuleDualEquiv 4).symm φ ∈ A := by
      change l1ToModuleDualEquiv 4 ((l1ToModuleDualEquiv 4).symm φ) ∈ V.dualAnnihilator
      simpa using hφ
    rw [← hspan_fg_eq] at hmemA
    obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.1 hmemA
    have hφ_eq : φ = c₀ • l1ToModuleDualEquiv 4 f + c₁ • l1ToModuleDualEquiv 4 g := by
      have hmap := congrArg (l1ToModuleDualEquiv 4) hc
      rw [(l1ToModuleDualEquiv 4).apply_symm_apply, map_add, map_smul, map_smul] at hmap
      exact hmap.symm
    rw [hφ_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    change c₀ * l1Pairing f x + c₁ * l1Pairing g x = 0
    rw [hx0, hx1]
    ring

/-- Every codimension-one subspace `V` of `ℓ_∞^N(ℝ)` is the kernel of a nonzero functional
`f : ℓ_1^N(ℝ)`. -/
theorem exists_nonzero_l1_ker_eq_of_codim_one
    {N : ℕ} (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hV : Module.finrank ℝ V + 1 = N) :
    ∃ f : PiLp 1 (fun _ : Fin N ↦ ℝ), f ≠ 0 ∧ V = LinearMap.ker (l1Pairing f).toLinearMap := by
  have hann_dim : Module.finrank ℝ V.dualAnnihilator = 1 := by
    have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    rw [finrank_piLp_top_fin N] at hsum
    omega
  let A : Submodule ℝ (PiLp 1 (fun _ : Fin N ↦ ℝ)) :=
    V.dualAnnihilator.comap (l1ToModuleDualEquiv N).toLinearMap
  have hA_equiv : A ≃ₗ[ℝ] V.dualAnnihilator :=
    ((l1ToModuleDualEquiv N).submoduleMap A).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective
        (l1ToModuleDualEquiv N).surjective V.dualAnnihilator))
  have hA_dim : Module.finrank ℝ A = 1 := by
    rw [hA_equiv.finrank_eq, hann_dim]
  have hA_ne_bot : A ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hA_dim
    omega
  obtain ⟨f, hfA, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA_ne_bot
  have hspan_f_le : Submodule.span ℝ {f} ≤ A := Submodule.span_le.2 (Set.singleton_subset_iff.2 hfA)
  have hspan_f_eq : Submodule.span ℝ {f} = A := by
    refine Submodule.eq_of_le_of_finrank_eq hspan_f_le ?_
    rw [finrank_span_singleton hf_ne, hA_dim]
  refine ⟨f, hf_ne, ?_⟩
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V)]
  ext x
  rw [Submodule.mem_dualCoannihilator, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx
    change (l1ToModuleDualEquiv N f) x = 0
    exact hx _ hfA
  · intro hfx φ hφ
    have hmemA : (l1ToModuleDualEquiv N).symm φ ∈ A := by
      change l1ToModuleDualEquiv N ((l1ToModuleDualEquiv N).symm φ) ∈ V.dualAnnihilator
      simpa using hφ
    rw [← hspan_f_eq] at hmemA
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmemA
    have hφ_eq : φ = c • l1ToModuleDualEquiv N f := by
      have hmap := congrArg (l1ToModuleDualEquiv N) hc
      rw [(l1ToModuleDualEquiv N).apply_symm_apply, map_smul] at hmap
      exact hmap.symm
    rw [hφ_eq, LinearMap.smul_apply, smul_eq_mul]
    change c * l1Pairing f x = 0
    rw [hfx, mul_zero]

end Annihilators

/-! ### Determinant-difference vectors $\Delta_i$ and entries $\Delta_{ij}$ -/

section Delta

/-- Determinant-difference functional `Δ_i = f_i g - g_i f` in `ℓ_1^4(ℝ)`. -/
noncomputable def deltaVec (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i : Fin 4) :
    PiLp 1 (fun _ : Fin 4 ↦ ℝ) :=
  f i • g - g i • f

/-- Defining formula for `Papers.arxiv_2610_06141.deltaVec`. -/
theorem deltaVec_def (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i : Fin 4) :
    deltaVec f g i = f i • g - g i • f :=
  (rfl)

/-- Coordinate evaluation of `Papers.arxiv_2610_06141.deltaVec`. -/
@[simp, grind =]
theorem deltaVec_apply (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i j : Fin 4) :
    deltaVec f g i j = f i * g j - g i * f j := by
  simp [deltaVec_def, smul_eq_mul]

/-- Every `Papers.arxiv_2610_06141.deltaVec f g i` belongs to `Submodule.span ℝ {f, g}`. -/
theorem deltaVec_mem_span (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i : Fin 4) :
    deltaVec f g i ∈ Submodule.span ℝ {f, g} := by
  rw [deltaVec_def]
  refine Submodule.sub_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))

/-- Pairing `Papers.arxiv_2610_06141.deltaVec f g i` against `x` expands in terms of
`l1Pairing f x` and
`l1Pairing g x`. -/
theorem l1Pairing_deltaVec (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i : Fin 4)
    (x : PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) :
    l1Pairing (deltaVec f g i) x = f i * l1Pairing g x - g i * l1Pairing f x := by
  rw [deltaVec_def, l1Pairing_sub, l1Pairing_smul, l1Pairing_smul]
  simp

/-- Every `x ∈ dualAnnihilatorKer f g` is annihilated by `deltaVec f g i`. -/
theorem l1Pairing_deltaVec_eq_zero_of_mem {f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)}
    {x : PiLp ∞ (fun _ : Fin 4 ↦ ℝ)} (hx : x ∈ dualAnnihilatorKer f g) (i : Fin 4) :
    l1Pairing (deltaVec f g i) x = 0 := by
  obtain ⟨hf, hg⟩ := (mem_dualAnnihilatorKer_iff f g x).1 hx
  rw [l1Pairing_deltaVec, hf, hg, mul_zero, mul_zero, sub_self]

/-- Determinant-difference entry `Δ_{ij} = f_i g_j - g_i f_j` for `f, g : ℓ_1^4(ℝ)`. -/
noncomputable def deltaEntry (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i j : Fin 4) : ℝ :=
  f i * g j - g i * f j

/-- Defining formula for `Papers.arxiv_2610_06141.deltaEntry`. -/
theorem deltaEntry_def (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i j : Fin 4) :
    deltaEntry f g i j = f i * g j - g i * f j :=
  (rfl)

/-- Identification of `Papers.arxiv_2610_06141.deltaEntry f g i j` with the `j`-th coordinate of
`Papers.arxiv_2610_06141.deltaVec f g i`. -/
@[simp, grind =]
theorem deltaEntry_eq_deltaVec_apply (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i j : Fin 4) :
    deltaEntry f g i j = deltaVec f g i j := by
  simp [deltaEntry_def]

/-- Diagonal vanishing `Δ_{ii} = 0`. -/
@[simp high]
theorem deltaEntry_self (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i : Fin 4) :
    deltaEntry f g i i = 0 := by
  rw [deltaEntry_def]
  ring

/-- Skew-symmetry `Δ_{ji} = -Δ_{ij}`. -/
theorem deltaEntry_skew (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i j : Fin 4) :
    deltaEntry f g j i = -deltaEntry f g i j := by
  rw [deltaEntry_def, deltaEntry_def]
  ring

/-- The `ℓ_1^4` norm of `Papers.arxiv_2610_06141.deltaVec f g i` equals
`∑ j, |Papers.arxiv_2610_06141.deltaEntry f g i j|`. -/
theorem norm_deltaVec_eq_sum (f g : PiLp 1 (fun _ : Fin 4 ↦ ℝ)) (i : Fin 4) :
    ‖deltaVec f g i‖ = ∑ j : Fin 4, |deltaEntry f g i j| := by
  rw [PiLp.norm_eq_of_L1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, deltaEntry_eq_deltaVec_apply]

end Delta

/-! ### Good coordinate sets and the column-block condition -/

section GoodSetsAndColComb

/-- A subset `I ⊆ Fin 4` is good for a subspace `V ⊆ ℓ_∞^4(ℝ)` if there exists a unit vector
`v ∈ V` whose coordinates outside `I` have absolute value at most `1 / 2`. -/
def IsGoodSet (V : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))) (I : Finset (Fin 4)) : Prop :=
  ∃ v ∈ V, ‖v‖ = 1 ∧ ∀ i ∉ I, |v i| ≤ 1 / 2

/-- Definitional equality for `Papers.arxiv_2610_06141.IsGoodSet`. -/
theorem isGoodSet_def (V : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))) (I : Finset (Fin 4)) :
    IsGoodSet V I = (∃ v ∈ V, ‖v‖ = 1 ∧ ∀ i ∉ I, |v i| ≤ 1 / 2) :=
  (rfl)

/-- Unfolding characterization for `Papers.arxiv_2610_06141.IsGoodSet`. -/
theorem isGoodSet_iff (V : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))) (I : Finset (Fin 4)) :
    IsGoodSet V I ↔ ∃ v ∈ V, ‖v‖ = 1 ∧ ∀ i ∉ I, |v i| ≤ 1 / 2 :=
  Iff.rfl

/-- Any unit vector witnessing `Papers.arxiv_2610_06141.IsGoodSet V I` attains norm `1` at some
index in `I`. -/
theorem IsGoodSet.exists_index_abs_eq_one {I : Finset (Fin 4)}
    {v : PiLp ∞ (fun _ : Fin 4 ↦ ℝ)} (hv_norm : ‖v‖ = 1) (hv_out : ∀ i ∉ I, |v i| ≤ 1 / 2) :
    ∃ i ∈ I, |v i| = 1 := by
  have hex : ∃ i : Fin 4, ‖v i‖ = ‖v‖ := by
    rw [PiLp.norm_eq_ciSup]
    exact exists_eq_ciSup_of_finite
  obtain ⟨i, hi⟩ := hex
  have hvi : |v i| = 1 := by rw [← Real.norm_eq_abs, hi, hv_norm]
  refine ⟨i, ?_, hvi⟩
  by_contra hiI
  linarith [hv_out i hiI]

/-- Every good set is nonempty. -/
theorem IsGoodSet.nonempty {V : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))} {I : Finset (Fin 4)}
    (hI : IsGoodSet V I) : I.Nonempty := by
  obtain ⟨v, _, hv_norm, hv_out⟩ := (isGoodSet_iff V I).1 hI
  obtain ⟨i, hiI, _⟩ := IsGoodSet.exists_index_abs_eq_one hv_norm hv_out
  exact ⟨i, hiI⟩

/-- Good sets are upward-closed under subset inclusion. -/
theorem IsGoodSet.mono {V : Submodule ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ))}
    {I J : Finset (Fin 4)} (hI : IsGoodSet V I) (hIJ : I ⊆ J) : IsGoodSet V J := by
  obtain ⟨v, hv_mem, hv_norm, hv_out⟩ := (isGoodSet_iff V I).1 hI
  exact (isGoodSet_iff V J).2 ⟨v, hv_mem, hv_norm, fun i hiJ ↦ hv_out i fun hiI ↦ hiJ (hIJ hiI)⟩

/-- Column-block condition for an operator `P : ℓ_∞^N(ℝ) →L[ℝ] ℓ_∞^N(ℝ)` with `n` pairwise
disjoint nonempty column blocks `A_i` and representative row indices `k_i ∈ A_i` satisfying
`∑ j ∈ A_i, |p_{k_i, j}| ≥ 1 - ε`. -/
def HasColumnBlockBound {N : ℕ}
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (A : Fin n → Finset (Fin N)) (k : Fin n → Fin N),
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i, (A i).Nonempty ∧ k i ∈ A i) ∧
      (∀ i, 1 - ε ≤ ∑ j ∈ A i, |P.toPiLpTopMatrix (k i) j|)

/-- Definitional equality for `Papers.arxiv_2610_06141.HasColumnBlockBound`. -/
theorem hasColumnBlockBound_def {N : ℕ}
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (n : ℕ) (ε : ℝ) :
    HasColumnBlockBound P n ε =
      (∃ (A : Fin n → Finset (Fin N)) (k : Fin n → Fin N),
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (∀ i, (A i).Nonempty ∧ k i ∈ A i) ∧
          (∀ i, 1 - ε ≤ ∑ j ∈ A i, |P.toPiLpTopMatrix (k i) j|)) :=
  (rfl)

/-- Unfolding characterization for `Papers.arxiv_2610_06141.HasColumnBlockBound`. -/
theorem hasColumnBlockBound_iff {N : ℕ}
    (P : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ] PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (n : ℕ) (ε : ℝ) :
    HasColumnBlockBound P n ε ↔
      ∃ (A : Fin n → Finset (Fin N)) (k : Fin n → Fin N),
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (∀ i, (A i).Nonempty ∧ k i ∈ A i) ∧
          (∀ i, 1 - ε ≤ ∑ j ∈ A i, |P.toPiLpTopMatrix (k i) j|) :=
  Iff.rfl

end GoodSetsAndColComb

/-! ### Higher-codimension counterexample spaces ($u, v, V, W_n$) -/

section CounterexampleSpaces

/-- First basis vector `u = (1, 4/5, 1/4, -1/4, -4/5)` of the `2`-dimensional subspace
`Papers.arxiv_2610_06141.counterSpaceV ⊆ ℓ_∞^5(ℝ)`. -/
noncomputable def counterU : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) :=
  WithLp.toLp ∞ ![1, 4 / 5, 1 / 4, -1 / 4, -4 / 5]

/-- Defining formula for `Papers.arxiv_2610_06141.counterU`. -/
theorem counterU_def :
    counterU = WithLp.toLp ∞ ![1, 4 / 5, 1 / 4, -1 / 4, -4 / 5] :=
  (rfl)

/-- Coordinate evaluation of `Papers.arxiv_2610_06141.counterU`. -/
@[simp]
theorem counterU_apply (i : Fin 5) :
    counterU i = ![1, 4 / 5, 1 / 4, -1 / 4, -4 / 5] i :=
  (rfl)

/-- Second basis vector `v = (0, 3/5, 1, 1, 3/5)` of the `2`-dimensional subspace
`Papers.arxiv_2610_06141.counterSpaceV ⊆ ℓ_∞^5(ℝ)`. -/
noncomputable def counterV : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) :=
  WithLp.toLp ∞ ![0, 3 / 5, 1, 1, 3 / 5]

/-- Defining formula for `Papers.arxiv_2610_06141.counterV`. -/
theorem counterV_def :
    counterV = WithLp.toLp ∞ ![0, 3 / 5, 1, 1, 3 / 5] :=
  (rfl)

/-- Coordinate evaluation of `Papers.arxiv_2610_06141.counterV`. -/
@[simp]
theorem counterV_apply (i : Fin 5) :
    counterV i = ![0, 3 / 5, 1, 1, 3 / 5] i :=
  (rfl)

/-- Two-dimensional counterexample subspace `V = span {u, v} ⊆ ℓ_∞^5(ℝ)`. -/
noncomputable def counterSpaceV : Submodule ℝ (PiLp ∞ (fun _ : Fin 5 ↦ ℝ)) :=
  Submodule.span ℝ {counterU, counterV}

/-- Defining formula for `Papers.arxiv_2610_06141.counterSpaceV`. -/
theorem counterSpaceV_def :
    counterSpaceV = Submodule.span ℝ {counterU, counterV} :=
  (rfl)

/-- Membership characterization for `Papers.arxiv_2610_06141.counterSpaceV`. -/
theorem mem_counterSpaceV_iff (x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ)) :
    x ∈ counterSpaceV ↔ ∃ a b : ℝ, a • counterU + b • counterV = x :=
  Submodule.mem_span_pair

/-- `Papers.arxiv_2610_06141.counterU` belongs to `Papers.arxiv_2610_06141.counterSpaceV`. -/
theorem counterU_mem_counterSpaceV : counterU ∈ counterSpaceV :=
  Submodule.subset_span (Set.mem_insert _ _)

/-- `Papers.arxiv_2610_06141.counterV` belongs to `Papers.arxiv_2610_06141.counterSpaceV`. -/
theorem counterV_mem_counterSpaceV : counterV ∈ counterSpaceV :=
  Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- Linear independence of `Papers.arxiv_2610_06141.counterU` and
`Papers.arxiv_2610_06141.counterV`. -/
theorem linearIndependent_counterU_counterV :
    LinearIndependent ℝ ![counterU, counterV] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc0 := congrArg (fun x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) ↦ x 0) hc
  have hc2 := congrArg (fun x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) ↦ x 2) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterU_apply, counterV_apply,
    PiLp.zero_apply] at hc0 hc2
  norm_num at hc0 hc2
  have hc1 : c 1 = 0 := by linarith
  fin_cases i
  · exact hc0
  · exact hc1

/-- Dimension of `Papers.arxiv_2610_06141.counterSpaceV` is `2`. -/
theorem finrank_counterSpaceV : Module.finrank ℝ counterSpaceV = 2 := by
  have hrange : Set.range ![counterU, counterV] = {counterU, counterV} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [counterSpaceV_def, ← hrange, finrank_span_eq_card linearIndependent_counterU_counterV,
    Fintype.card_fin]

/-- Linear embedding of `(Fin 2 → ℝ) × ℝ × (Fin (n - 3) → ℝ)` into `ℓ_∞^{2n}(ℝ)` sending
`(a, s, t)` to `(a 0 • counterU + a 1 • counterV, s, t_0, t_0, ..., t_{n-4}, t_{n-4})`. -/
noncomputable def counterEmbed (n : ℕ) :
    (Fin 2 → ℝ) × ℝ × (Fin (n - 3) → ℝ) →ₗ[ℝ] PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) where
  toFun p :=
    WithLp.toLp ∞ fun k : Fin (2 * n) ↦
      if h5 : k.1 < 5 then (p.1 0 • counterU + p.1 1 • counterV) ⟨k.1, h5⟩
      else if h6 : k.1 = 5 then p.2.1
      else p.2.2 ⟨(k.1 - 6) / 2, by omega⟩
  map_add' p q := by
    ext k
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, PiLp.add_apply]
    split_ifs with h5 h6
    · simp [add_smul]
      ring
    · rfl
    · rfl
  map_smul' c p := by
    ext k
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply,
      RingHom.id_apply]
    split_ifs with h5 h6
    · simp
      ring
    · rfl
    · rfl

/-- Evaluation of `Papers.arxiv_2610_06141.counterEmbed` at indices `k < 5`. -/
theorem counterEmbed_apply_lt_five {n : ℕ} (a : Fin 2 → ℝ) (s : ℝ) (t : Fin (n - 3) → ℝ)
    {k : Fin (2 * n)} (hk : k.1 < 5) :
    counterEmbed n (a, s, t) k = (a 0 • counterU + a 1 • counterV) ⟨k.1, hk⟩ := by
  change (if h5 : k.1 < 5 then (a 0 • counterU + a 1 • counterV) ⟨k.1, h5⟩
    else if h6 : k.1 = 5 then s else t ⟨(k.1 - 6) / 2, by omega⟩) = _
  split_ifs
  rfl

/-- Evaluation of `Papers.arxiv_2610_06141.counterEmbed` at index `5` when `3 ≤ n`. -/
theorem counterEmbed_apply_five {n : ℕ} (hn : 3 ≤ n) (a : Fin 2 → ℝ) (s : ℝ)
    (t : Fin (n - 3) → ℝ) :
    counterEmbed n (a, s, t) ⟨5, by omega⟩ = s := by
  change (if h5 : 5 < 5 then (a 0 • counterU + a 1 • counterV) ⟨5, h5⟩
    else if h6 : (5 : ℕ) = 5 then s else t ⟨(5 - 6) / 2, by omega⟩) = s
  split_ifs <;> first | omega | rfl

/-- Evaluation of `Papers.arxiv_2610_06141.counterEmbed` at any index `k` with `k.1 = 5`. -/
theorem counterEmbed_apply_eq_five {n : ℕ} (a : Fin 2 → ℝ) (s : ℝ) (t : Fin (n - 3) → ℝ)
    {k : Fin (2 * n)} (hk : k.1 = 5) :
    counterEmbed n (a, s, t) k = s := by
  have hk' : k = ⟨5, by omega⟩ := Fin.ext hk
  rw [hk']
  exact counterEmbed_apply_five (by omega) a s t

/-- Evaluation of `Papers.arxiv_2610_06141.counterEmbed` at the left index `2 * j + 6` of the
`j`-th
repeated pair. -/
theorem counterEmbed_apply_pair_left {n : ℕ} (a : Fin 2 → ℝ) (s : ℝ) (t : Fin (n - 3) → ℝ)
    (j : Fin (n - 3)) :
    counterEmbed n (a, s, t) ⟨2 * j.1 + 6, by omega⟩ = t j := by
  change (if h5 : 2 * j.1 + 6 < 5 then (a 0 • counterU + a 1 • counterV) ⟨2 * j.1 + 6, h5⟩
    else if h6 : 2 * j.1 + 6 = 5 then s
    else t ⟨(2 * j.1 + 6 - 6) / 2, by omega⟩) = t j
  split_ifs
  · omega
  · omega
  · exact congrArg t (Fin.ext (by dsimp only; omega))

/-- Evaluation of `Papers.arxiv_2610_06141.counterEmbed` at the right index `2 * j + 7` of the
`j`-th
repeated pair. -/
theorem counterEmbed_apply_pair_right {n : ℕ} (a : Fin 2 → ℝ) (s : ℝ) (t : Fin (n - 3) → ℝ)
    (j : Fin (n - 3)) :
    counterEmbed n (a, s, t) ⟨2 * j.1 + 7, by omega⟩ = t j := by
  change (if h5 : 2 * j.1 + 7 < 5 then (a 0 • counterU + a 1 • counterV) ⟨2 * j.1 + 7, h5⟩
    else if h6 : 2 * j.1 + 7 = 5 then s
    else t ⟨(2 * j.1 + 7 - 6) / 2, by omega⟩) = t j
  split_ifs
  · omega
  · omega
  · exact congrArg t (Fin.ext (by dsimp only; omega))

/-- Evaluation of `Papers.arxiv_2610_06141.counterEmbed` at indices `6 ≤ k`. -/
theorem counterEmbed_apply_ge_six {n : ℕ} (a : Fin 2 → ℝ) (s : ℝ) (t : Fin (n - 3) → ℝ)
    {k : Fin (2 * n)} (hk : 6 ≤ k.1) :
    counterEmbed n (a, s, t) k = t ⟨(k.1 - 6) / 2, by omega⟩ := by
  change (if h5 : k.1 < 5 then (a 0 • counterU + a 1 • counterV) ⟨k.1, h5⟩
    else if h6 : k.1 = 5 then s
    else t ⟨(k.1 - 6) / 2, by omega⟩) = _
  split_ifs
  · omega
  · omega
  · rfl

/-- Injectivity of `Papers.arxiv_2610_06141.counterEmbed n` for `3 ≤ n`. -/
theorem counterEmbed_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (counterEmbed n) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, s, t⟩ hp
  have hs : s = 0 := by
    have h5 := congrArg (fun w : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) ↦ w ⟨5, by omega⟩) hp
    simpa [counterEmbed_apply_five hn] using h5
  have ht : t = 0 := by
    ext j
    have hj := congrArg (fun w : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) ↦ w ⟨2 * j.1 + 6, by omega⟩) hp
    simpa [counterEmbed_apply_pair_left] using hj
  have ha_vec : a 0 • counterU + a 1 • counterV = 0 := by
    ext i
    have hi := congrArg (fun w : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ) ↦ w ⟨i.1, by omega⟩) hp
    rw [counterEmbed_apply_lt_five a s t i.isLt] at hi
    simpa using hi
  have ha : a = 0 := by
    have hsum : ∑ i : Fin 2, a i • ![counterU, counterV] i = 0 := by
      simpa [Fin.sum_univ_two] using ha_vec
    ext i
    exact (Fintype.linearIndependent_iff.1 linearIndependent_counterU_counterV) a hsum i
  ext <;> simp [ha, hs, ht]

/-- Higher-codimension counterexample subspace `W_n ⊆ ℓ_∞^{2n}(ℝ)`. -/
noncomputable def counterSpaceW (n : ℕ) : Submodule ℝ (PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) :=
  LinearMap.range (counterEmbed n)

/-- Defining formula for `Papers.arxiv_2610_06141.counterSpaceW`. -/
theorem counterSpaceW_def (n : ℕ) :
    counterSpaceW n = LinearMap.range (counterEmbed n) :=
  (rfl)

/-- Dimension of `Papers.arxiv_2610_06141.counterSpaceW n` is `n` for all `3 ≤ n`. -/
theorem finrank_counterSpaceW {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ (counterSpaceW n) = n := by
  rw [counterSpaceW_def, LinearMap.finrank_range_of_inj (counterEmbed_injective hn),
    Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
    Module.finrank_fin_fun]
  omega

/-- Exact coordinatewise membership criterion for `Papers.arxiv_2610_06141.counterSpaceW n`
(`3 ≤ n`). -/
theorem mem_counterSpaceW_iff {n : ℕ} (hn : 3 ≤ n)
    (w : PiLp ∞ (fun _ : Fin (2 * n) ↦ ℝ)) :
    w ∈ counterSpaceW n ↔
      (WithLp.toLp ∞ (fun i : Fin 5 ↦ w ⟨i.1, by omega⟩) ∈ counterSpaceV) ∧
        ∀ j : Fin (n - 3), w ⟨2 * j.1 + 6, by omega⟩ = w ⟨2 * j.1 + 7, by omega⟩ := by
  constructor
  · rintro ⟨⟨a, s, t⟩, rfl⟩
    refine ⟨?_, fun j ↦ ?_⟩
    · have hvec : WithLp.toLp ∞ (fun i : Fin 5 ↦ counterEmbed n (a, s, t) ⟨i.1, by omega⟩) =
          a 0 • counterU + a 1 • counterV := by
        ext i
        rw [PiLp.toLp_apply, counterEmbed_apply_lt_five a s t i.isLt]
      rw [hvec]
      exact (mem_counterSpaceV_iff _).2 ⟨a 0, a 1, rfl⟩
    · rw [counterEmbed_apply_pair_left, counterEmbed_apply_pair_right]
  · rintro ⟨hwV, hpair⟩
    obtain ⟨c₀, c₁, hc⟩ := (mem_counterSpaceV_iff _).1 hwV
    refine ⟨(![c₀, c₁], w ⟨5, by omega⟩, fun j ↦ w ⟨2 * j.1 + 6, by omega⟩), ?_⟩
    ext k
    by_cases hk5 : k.1 < 5
    · rw [counterEmbed_apply_lt_five _ _ _ hk5]
      have hsub := congrArg (fun x : PiLp ∞ (fun _ : Fin 5 ↦ ℝ) ↦ x ⟨k.1, hk5⟩) hc
      simpa using hsub
    · by_cases hk6 : k.1 = 5
      · rw [counterEmbed_apply_eq_five _ _ _ hk6]
        exact congrArg w (Fin.ext hk6.symm)
      · rw [counterEmbed_apply_ge_six _ _ _ (by omega)]
        dsimp only
        by_cases hpar : (k.1 - 6) % 2 = 0
        · exact congrArg w (Fin.ext (by dsimp only; omega))
        · rw [hpair ⟨(k.1 - 6) / 2, by omega⟩]
          exact congrArg w (Fin.ext (by dsimp only; omega))

/-- Every image of `Papers.arxiv_2610_06141.counterEmbed n` belongs to
`Papers.arxiv_2610_06141.counterSpaceW n`. -/
theorem counterEmbed_mem_counterSpaceW (n : ℕ)
    (p : (Fin 2 → ℝ) × ℝ × (Fin (n - 3) → ℝ)) :
    counterEmbed n p ∈ counterSpaceW n :=
  LinearMap.mem_range_self (counterEmbed n) p

end CounterexampleSpaces

end Papers.arxiv_2610_06141
