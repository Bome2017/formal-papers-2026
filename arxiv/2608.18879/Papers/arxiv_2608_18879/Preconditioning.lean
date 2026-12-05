module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar,
"Adaptive resolution frames: A multilevel framework in Hilbert spaces",
arXiv:2608.18879 (v1), https://arxiv.org/abs/2608.18879.
Original paper copyright (c) 2026 Jahangir Cheshmavar, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_18879/README.md.
-/

public import Papers.arxiv_2608_18879.MultiLevel

/-!
# Block-Diagonal Preconditioning and Iterative Error Estimates

Boundedness, self-adjointness, operator identities, and Loewner bounds for the inverse-scaled
block-diagonal preconditioner `P_α = ⊕_k α_k S_k⁻¹`, together with geometric iterative error bounds
for `x_{n+1} = x_n + P (y - S x_n)`, inside `namespace Papers.«arxiv-2608.18879»`. (The
scalar-per-level preconditioner `D_α = ⊕_k α_k I_{H_k}`, minimax optimality, and Note 2
counterexamples live in `Papers.«arxiv-2608.18879».ScalarPreconditioning`.)

## Main declarations

- **Inverse-scaled block preconditioner `P_α`**:
  `Papers.«arxiv-2608.18879».arBlockPrecond`,
  `Papers.«arxiv-2608.18879».conj_arHilbertSumEquiv_arBlockPrecond`,
  `Papers.«arxiv-2608.18879».norm_arBlockPrecond_le`,
  `Papers.«arxiv-2608.18879».isSelfAdjoint_arBlockPrecond`,
  `Papers.«arxiv-2608.18879».arBlockPrecond_comp_arFrameCLM`,
  `Papers.«arxiv-2608.18879».conj_arHilbertSumEquiv_arBlockPrecond_comp_arFrameCLM`,
  `Papers.«arxiv-2608.18879».smul_one_le_arBlockPrecond_comp_arFrameCLM`,
  `Papers.«arxiv-2608.18879».arBlockPrecond_comp_arFrameCLM_le_smul_one`,
  `Papers.«arxiv-2608.18879».norm_one_sub_arBlockPrecond_comp_arFrameCLM`,
  `Papers.«arxiv-2608.18879».norm_one_sub_arBlockPrecond_comp_arFrameCLM_one`.
- **Preconditioned iteration**:
  `Papers.«arxiv-2608.18879».arPrecondSeq`,
  `Papers.«arxiv-2608.18879».sub_arPrecondSeq_succ`,
  `Papers.«arxiv-2608.18879».sub_arPrecondSeq`,
  `Papers.«arxiv-2608.18879».norm_sub_arPrecondSeq_le`.

## Source correspondence

Corresponds to Proposition 2.3(i) and the first part of Proposition 2.3(ii) (`\label{Prop.22}`,
`\label{eqn-91}`, `\label{eqn-92}`, `\label{eqn-93}`, lines 493--586) of `AR-Frames.tex`
(`arXiv:2608.18879v1`):
- Part (i), boundedness of `P_α`, `P_α S = ⊕_k α_k I_{H_k}` (`\label{eqn-93}`), and
  `α_- I ≤ P_α S ≤ α_+ I`:
  `arBlockPrecond`, `norm_arBlockPrecond_le`, `arBlockPrecond_comp_arFrameCLM`,
  `smul_one_le_arBlockPrecond_comp_arFrameCLM`, `arBlockPrecond_comp_arFrameCLM_le_smul_one`.
- Part (ii), iterative error bound `‖x - x_n‖ ≤ ‖I - P_α S‖^n ‖x - x_0‖` (`\label{eqn-92}`):
  `arPrecondSeq`, `sub_arPrecondSeq`, `norm_sub_arPrecondSeq_le`,
  `norm_one_sub_arBlockPrecond_comp_arFrameCLM`.
- See `README.md#formalization-notes` (Note 2) and `ScalarPreconditioning.lean` for the
  scalar-per-level preconditioner `D_α = ⊕_k α_k I_{H_k}` and spectral endpoint tightness.
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

section Helpers

private lemma lp_norm_sq_eq_tsum_precond {α : Type*} {E : α → Type*}
    [∀ a, NormedAddCommGroup (E a)] (x : lp E 2) :
    ‖x‖ ^ 2 = ∑' a, ‖x a‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Conjugation by a linear isometry equivalence preserves the operator norm. -/
theorem conj_hilbertEquiv_norm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (U : E ≃ₗᵢ[𝕜] F) (M : F →L[𝕜] F) :
    ‖(U.symm : F →L[𝕜] E) ∘L M ∘L (U : E →L[𝕜] F)‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    change ‖U.symm (M (U x))‖ ≤ ‖M‖ * ‖x‖
    rw [U.symm.norm_map]
    exact (M.le_opNorm (U x)).trans_eq (by rw [U.norm_map])
  · refine opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    have hy : ‖M y‖ = ‖((U.symm : F →L[𝕜] E) ∘L M ∘L (U : E →L[𝕜] F)) (U.symm y)‖ := by
      change ‖M y‖ = ‖U.symm (M (U (U.symm y)))‖
      rw [U.symm.norm_map, U.apply_symm_apply]
    rw [hy]
    exact (((U.symm : F →L[𝕜] E) ∘L M ∘L (U : E →L[𝕜] F)).le_opNorm (U.symm y)).trans_eq
      (by rw [U.symm.norm_map])

end Helpers

/-! ### 1. Inverse-Scaled Block Preconditioner `P_α = ⊕_k α_k S_k⁻¹` -/

section InverseScaledPreconditioner

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

private lemma norm_arLevelFrameEquiv_symm_le_of_smul_one_le
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    (k : ℕ) {a : ℝ} (ha : 0 < a)
    (hlow : (a : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k) :
    ‖((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k))‖ ≤ a⁻¹ := by
  refine norm_symm_le_of_coercive (arLevelFrameEquiv hf hO k) ha fun u ↦ ?_
  rw [arLevelFrameEquiv_apply]
  exact (lowerFormBoundOn_iff _ ⊤ a).mp ((ofReal_smul_one_le_iff_lowerFormBoundOn
    (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part k)).mp hlow) u Submodule.mem_top

/-- Uniform operator-norm bound `‖(α k : 𝕜) • S_k⁻¹‖ ≤ ⨆ j, α j / A_k j`. -/
theorem norm_smul_arLevelFrameEquiv_symm_le
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k α : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) (k : ℕ) :
    ‖(α k : 𝕜) • ((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k))‖ ≤
      ⨆ j : ℕ, α j / A_k j := by
  have hk_le : ‖(α k : 𝕜) • ((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k))‖ ≤
      α k / A_k k := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hα k), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (norm_arLevelFrameEquiv_symm_le_of_smul_one_le hf hO k (hAk k) (hlow k)) (hα k).le
  exact hk_le.trans (le_ciSup hα_bdd k)

/-- Inverse-scaled block-diagonal preconditioner `P_α = U⁻¹ ∘L (⊕_k α_k S_k⁻¹) ∘L U : H →L[𝕜] H`.
-/
def arBlockPrecond (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) :
    H →L[𝕜] H :=
  ((arHilbertSumEquiv hf hO).symm : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) ∘L
    lp.mapCLM 2 (fun k ↦ (α k : 𝕜) • ((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)))
      (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le)
      (norm_smul_arLevelFrameEquiv_symm_le hf hO hAk hlow hα hα_bdd) ∘L
    (arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2)

/-- Definitional equation for `arBlockPrecond`. -/
theorem arBlockPrecond_def (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) :
    arBlockPrecond hf hO hAk hlow hα hα_bdd =
      ((arHilbertSumEquiv hf hO).symm : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) ∘L
        lp.mapCLM 2 (fun k ↦ (α k : 𝕜) • ((arLevelFrameEquiv hf hO k).symm :
          ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)))
          (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le)
          (norm_smul_arLevelFrameEquiv_symm_le hf hO hAk hlow hα hα_bdd) ∘L
        (arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) := by
  rfl

/-- Block-diagonalization `U ∘L P_α ∘L U⁻¹ = ⊕_k α_k S_k⁻¹`. -/
theorem conj_arHilbertSumEquiv_arBlockPrecond (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) :
    (arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) ∘L
        arBlockPrecond hf hO hAk hlow hα hα_bdd ∘L
        ((arHilbertSumEquiv hf hO).symm :
          lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) =
      lp.mapCLM 2 (fun k ↦ (α k : 𝕜) • ((arLevelFrameEquiv hf hO k).symm :
          ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)))
        (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le)
        (norm_smul_arLevelFrameEquiv_symm_le hf hO hAk hlow hα hα_bdd) := by
  ext v k
  simp [arBlockPrecond_def]

/-- Operator norm bound `‖P_α‖ ≤ ⨆ k, α k / A_k k`. -/
theorem norm_arBlockPrecond_le (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) :
    ‖arBlockPrecond hf hO hAk hlow hα hα_bdd‖ ≤ ⨆ k : ℕ, α k / A_k k := by
  rw [arBlockPrecond_def, conj_hilbertEquiv_norm (arHilbertSumEquiv hf hO)]
  exact lp.norm_mapCLM_le 2 _ _ _

/-- Self-adjointness of `P_α`. -/
theorem isSelfAdjoint_arBlockPrecond (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) :
    IsSelfAdjoint (arBlockPrecond hf hO hAk hlow hα hα_bdd) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  let U := arHilbertSumEquiv hf hO
  let P := lp.mapCLM 2
    (fun k ↦ (α k : 𝕜) • ((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)))
    (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le)
    (norm_smul_arLevelFrameEquiv_symm_le hf hO hAk hlow hα hα_bdd)
  have hblk : ∀ k, IsSelfAdjoint ((α k : 𝕜) • ((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k))) := fun k ↦ by
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal,
      (isSelfAdjoint_arLevelFrameEquiv_symm hf hO k).star_eq]
  have hM := (lp.isSelfAdjoint_mapCLM_iff
    (fun k ↦ (α k : 𝕜) • ((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)))
    (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le)
    (norm_smul_arLevelFrameEquiv_symm_le hf hO hAk hlow hα hα_bdd)).mpr hblk
  change ⟪U.symm (P (U x)), y⟫_𝕜 = ⟪x, U.symm (P (U y))⟫_𝕜
  calc ⟪U.symm (P (U x)), y⟫_𝕜
      = ⟪P (U x), U y⟫_𝕜 := by
        rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪U x, P (U y)⟫_𝕜 := hM.isSymmetric _ _
    _ = ⟪x, U.symm (P (U y))⟫_𝕜 := by
        rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

/-- Uniform operator-norm bound `‖(α k : 𝕜) • id_{H_k}‖ ≤ (⨆ j, α j / A_k j) * B`. -/
theorem norm_smul_id_le_of_div_le (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k α : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) (k : ℕ) :
    ‖(α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖ ≤
      (⨆ j : ℕ, α j / A_k j) * B := by
  have hM0 : 0 ≤ ⨆ j : ℕ, α j / A_k j :=
    Real.iSup_nonneg fun j ↦ div_nonneg (hα j).le (hAk j).le
  rcases subsingleton_or_nontrivial ↥(arLevelSubspace 𝕜 f I_part k) with hsub | hnt
  · rw [Subsingleton.elim ((α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)) 0,
      norm_zero]
    exact mul_nonneg hM0 hf.upper_pos.le
  · obtain ⟨u, hu⟩ := exists_ne (0 : ↥(arLevelSubspace 𝕜 f I_part k))
    have hlo_u := (lowerFormBoundOn_iff _ ⊤ (A_k k)).mp ((ofReal_smul_one_le_iff_lowerFormBoundOn
      (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part k)).mp (hlow k)) u Submodule.mem_top
    have hhi_u := (upperFormBoundOn_iff _ ⊤ B).mp ((le_ofReal_smul_one_iff_upperFormBoundOn
      (isSelfAdjoint_arLevelFrameCLM hf.isWeightedBessel I_part k)).mp
      (arLevelFrameCLM_le_smul_one hf hO k)) u Submodule.mem_top
    have hAB : A_k k ≤ B := le_of_mul_le_mul_right (hlo_u.trans hhi_u)
      (sq_pos_of_pos (norm_pos_iff.mpr hu))
    have hα_le : α k ≤ (⨆ j : ℕ, α j / A_k j) * B := by
      calc α k = (α k / A_k k) * A_k k := by field_simp [(hAk k).ne']
        _ ≤ (⨆ j : ℕ, α j / A_k j) * B :=
            mul_le_mul (le_ciSup hα_bdd k) hAB (hAk k).le hM0
    refine (opNorm_smul_le _ _).trans ?_
    rw [RCLike.norm_ofReal, abs_of_pos (hα k)]
    exact (mul_le_of_le_one_right (hα k).le norm_id_le).trans hα_le

/-- Block-diagonal product `P_α ∘L S = U⁻¹ ∘L (⊕_k α_k I_{H_k}) ∘L U`. -/
theorem arBlockPrecond_comp_arFrameCLM (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) :
    arBlockPrecond hf hO hAk hlow hα hα_bdd ∘L arFrameCLM hf.isWeightedBessel =
      ((arHilbertSumEquiv hf hO).symm : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) ∘L
        lp.mapCLM 2
          (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
          (mul_nonneg (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le) hf.upper_pos.le)
          (norm_smul_id_le_of_div_le hf hO hAk hlow hα hα_bdd) ∘L
        (arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) := by
  let U := arHilbertSumEquiv hf hO
  have hS : arFrameCLM hf.isWeightedBessel =
      ((U.symm : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) ∘L
        lp.mapCLM 2 (fun k ↦ arLevelFrameCLM hf.isWeightedBessel I_part k) hf.upper_pos.le
          (fun k ↦ norm_arLevelFrameCLM_le hf.isWeightedBesselWithBound I_part k) ∘L
        (U : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2)) := by
    ext x
    have hconj := congrArg (fun M ↦ ((U.symm : lp _ 2 →L[𝕜] H) ∘L M ∘L (U : H →L[𝕜] lp _ 2)) x)
      (conj_arHilbertSumEquiv_arFrameCLM hf hO)
    exact (by simpa [U] using hconj :
      arFrameCLM hf.isWeightedBessel x =
        (U.symm : lp _ 2 →L[𝕜] H) ((lp.mapCLM 2 (fun k ↦ arLevelFrameCLM hf.isWeightedBessel
          I_part k) hf.upper_pos.le
          (fun k ↦ norm_arLevelFrameCLM_le hf.isWeightedBesselWithBound I_part k)) (U x)))
  let P := lp.mapCLM 2 (fun k ↦ (α k : 𝕜) • ((arLevelFrameEquiv hf hO k).symm :
      ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] ↥(arLevelSubspace 𝕜 f I_part k)))
    (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le)
    (norm_smul_arLevelFrameEquiv_symm_le hf hO hAk hlow hα hα_bdd)
  let Sblk := lp.mapCLM 2 (fun k ↦ arLevelFrameCLM hf.isWeightedBessel I_part k) hf.upper_pos.le
    (fun k ↦ norm_arLevelFrameCLM_le hf.isWeightedBesselWithBound I_part k)
  let Prod := lp.mapCLM 2
    (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
    (mul_nonneg (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le) hf.upper_pos.le)
    (norm_smul_id_le_of_div_le hf hO hAk hlow hα hα_bdd)
  have hPS : P ∘L Sblk = Prod := by
    refine ContinuousLinearMap.ext fun v ↦ Subtype.ext (funext fun k ↦ ?_)
    dsimp only [P, Sblk, Prod]
    change (α k : 𝕜) • (arLevelFrameEquiv hf hO k).symm
      (arLevelFrameCLM hf.isWeightedBessel I_part k (v k)) = (α k : 𝕜) • v k
    rw [← arLevelFrameEquiv_apply hf hO k (v k), (arLevelFrameEquiv hf hO k).symm_apply_apply]
  rw [arBlockPrecond_def, hS]
  ext x
  change U.symm (P (U (U.symm (Sblk (U x))))) = U.symm (Prod (U x))
  rw [U.apply_symm_apply, ← ContinuousLinearMap.comp_apply, hPS]

/-- Conjugated form `U ∘L P_α ∘L S ∘L U⁻¹ = ⊕_k α_k I_{H_k}`. -/
theorem conj_arHilbertSumEquiv_arBlockPrecond_comp_arFrameCLM
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) :
    (arHilbertSumEquiv hf hO : H →L[𝕜] lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) ∘L
        (arBlockPrecond hf hO hAk hlow hα hα_bdd ∘L arFrameCLM hf.isWeightedBessel) ∘L
        ((arHilbertSumEquiv hf hO).symm :
          lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2 →L[𝕜] H) =
      lp.mapCLM 2
        (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
        (mul_nonneg (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le) hf.upper_pos.le)
        (norm_smul_id_le_of_div_le hf hO hAk hlow hα hα_bdd) := by
  rw [arBlockPrecond_comp_arFrameCLM]
  ext v k
  simp

private lemma isSelfAdjoint_arBlockPrecond_comp_arFrameCLM
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) :
    IsSelfAdjoint (arBlockPrecond hf hO hAk hlow hα hα_bdd ∘L arFrameCLM hf.isWeightedBessel) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  let U := arHilbertSumEquiv hf hO
  let P := lp.mapCLM 2
    (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
    (mul_nonneg (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le) hf.upper_pos.le)
    (norm_smul_id_le_of_div_le hf hO hAk hlow hα hα_bdd)
  have hblk : ∀ k, IsSelfAdjoint
      ((α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)) := fun k ↦ by
    change IsSelfAdjoint ((α k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜] _))
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]
  have hM := (lp.isSelfAdjoint_mapCLM_iff
    (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
    (mul_nonneg (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le) hf.upper_pos.le)
    (norm_smul_id_le_of_div_le hf hO hAk hlow hα hα_bdd)).mpr hblk
  rw [arBlockPrecond_comp_arFrameCLM]
  change ⟪U.symm (P (U x)), y⟫_𝕜 = ⟪x, U.symm (P (U y))⟫_𝕜
  calc ⟪U.symm (P (U x)), y⟫_𝕜
      = ⟪P (U x), U y⟫_𝕜 := by
        rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪U x, P (U y)⟫_𝕜 := hM.isSymmetric _ _
    _ = ⟪x, U.symm (P (U y))⟫_𝕜 := by
        rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

private lemma re_inner_arBlockPrecond_comp_arFrameCLM_self
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k))
    (x : H) :
    RCLike.re ⟪(arBlockPrecond hf hO hAk hlow hα hα_bdd ∘L arFrameCLM hf.isWeightedBessel) x, x⟫_𝕜 =
      ∑' k : ℕ, α k * ‖arHilbertSumEquiv hf hO x k‖ ^ 2 := by
  let U := arHilbertSumEquiv hf hO
  let P := lp.mapCLM 2
    (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
    (mul_nonneg (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le) hf.upper_pos.le)
    (norm_smul_id_le_of_div_le hf hO hAk hlow hα hα_bdd)
  rw [arBlockPrecond_comp_arFrameCLM]
  have hhas : HasSum (fun k : ℕ ↦ ((α k * ‖U x k‖ ^ 2 : ℝ) : 𝕜))
      ⟪U.symm (P (U x)), x⟫_𝕜 := by
    have hs : HasSum (fun k : ℕ ↦ ((α k * ‖U x k‖ ^ 2 : ℝ) : 𝕜)) ⟪P (U x), U x⟫_𝕜 := by
      refine (lp.hasSum_inner (𝕜 := 𝕜) (P (U x)) (U x)).congr_fun fun k ↦ ?_
      have hk : ((P (U x) : lp (fun k ↦ ↥(arLevelSubspace 𝕜 f I_part k)) 2) k) =
          (α k : 𝕜) • U x k := rfl
      rw [hk, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
    have heq : ⟪P (U x), U x⟫_𝕜 = ⟪U.symm (P (U x)), x⟫_𝕜 := by
      rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    exact heq ▸ hs
  have hre := (hhas.map RCLike.reCLM.toLinearMap RCLike.reCLM.continuous).tsum_eq.symm
  refine hre.trans ?_
  congr 1; ext k
  dsimp only [Function.comp_def]
  rw [ContinuousLinearMap.coe_coe, RCLike.reCLM_apply, RCLike.ofReal_re]

/-- Lower Loewner bound `(α_min : 𝕜) • 1 ≤ P_α ∘L S` when `∀ k, α_min ≤ α k`. -/
theorem smul_one_le_arBlockPrecond_comp_arFrameCLM (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k))
    {α_min : ℝ} (hmin : ∀ k, α_min ≤ α k) :
    (α_min : 𝕜) • (1 : H →L[𝕜] H) ≤ arBlockPrecond hf hO hAk hlow hα hα_bdd ∘L
      arFrameCLM hf.isWeightedBessel := by
  rw [ofReal_smul_one_le_iff_lowerFormBoundOn
      (isSelfAdjoint_arBlockPrecond_comp_arFrameCLM hf hO hAk hlow hα hα_bdd),
    ContinuousLinearMap.lowerFormBoundOn_iff]
  intro x _
  rw [re_inner_arBlockPrecond_comp_arFrameCLM_self]
  let U := arHilbertSumEquiv hf hO
  have hsum_norm : Summable (fun k : ℕ ↦ ‖U x k‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa only [h2, Real.rpow_two] using (lp.memℓp (U x)).summable (by norm_num)
  have htsum_norm : (∑' k : ℕ, ‖U x k‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [← lp_norm_sq_eq_tsum_precond (U x), U.norm_map]
  have hsum_α : Summable (fun k : ℕ ↦ α k * ‖U x k‖ ^ 2) := by
    obtain ⟨M, hM⟩ := hα_bdd
    have hdom := hsum_norm.mul_left ((⨆ j : ℕ, α j / A_k j) * B)
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hα k).le (sq_nonneg _)) (fun k ↦ ?_)
      hdom
    have hA_le : ‖(α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖ ≤
        (⨆ j : ℕ, α j / A_k j) * B :=
      norm_smul_id_le_of_div_le hf hO hAk hlow hα ⟨M, hM⟩ k
    rcases eq_or_ne (U x k) 0 with h0 | hne
    · simp [h0]
    · let : Nontrivial ↥(arLevelSubspace 𝕜 f I_part k) := ⟨⟨U x k, 0, hne⟩⟩
      have h1 : ‖ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖ = 1 :=
        ContinuousLinearMap.norm_id
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hα k), h1, mul_one] at hA_le
      exact mul_le_mul_of_nonneg_right hA_le (sq_nonneg _)
  calc α_min * ‖x‖ ^ 2 = ∑' k : ℕ, α_min * ‖U x k‖ ^ 2 := by rw [← htsum_norm, tsum_mul_left]
    _ ≤ ∑' k : ℕ, α k * ‖U x k‖ ^ 2 := (hsum_norm.mul_left α_min).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (hmin k) (sq_nonneg _)) hsum_α

/-- Upper Loewner bound `P_α ∘L S ≤ (α_max : 𝕜) • 1` when `∀ k, α k ≤ α_max`. -/
theorem arBlockPrecond_comp_arFrameCLM_le_smul_one (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k))
    {α_max : ℝ} (hmax : ∀ k, α k ≤ α_max) :
    arBlockPrecond hf hO hAk hlow hα hα_bdd ∘L arFrameCLM hf.isWeightedBessel ≤
      (α_max : 𝕜) • (1 : H →L[𝕜] H) := by
  rw [le_ofReal_smul_one_iff_upperFormBoundOn
      (isSelfAdjoint_arBlockPrecond_comp_arFrameCLM hf hO hAk hlow hα hα_bdd),
    ContinuousLinearMap.upperFormBoundOn_iff]
  intro x _
  rw [re_inner_arBlockPrecond_comp_arFrameCLM_self]
  let U := arHilbertSumEquiv hf hO
  have hsum_norm : Summable (fun k : ℕ ↦ ‖U x k‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simpa only [h2, Real.rpow_two] using (lp.memℓp (U x)).summable (by norm_num)
  have htsum_norm : (∑' k : ℕ, ‖U x k‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [← lp_norm_sq_eq_tsum_precond (U x), U.norm_map]
  have hsum_α : Summable (fun k : ℕ ↦ α k * ‖U x k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hα k).le (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (hmax k) (sq_nonneg _)) (hsum_norm.mul_left α_max)
  calc ∑' k : ℕ, α k * ‖U x k‖ ^ 2
      ≤ ∑' k : ℕ, α_max * ‖U x k‖ ^ 2 :=
        hsum_α.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (hmax k) (sq_nonneg _))
          (hsum_norm.mul_left α_max)
    _ = α_max * ‖x‖ ^ 2 := by rw [tsum_mul_left, htsum_norm]

/-- Exact norm formula `‖1 - P_α ∘L S‖ = ⨆ k, ‖(1 - α k : 𝕜) • id_{H_k}‖`. -/
theorem norm_one_sub_arBlockPrecond_comp_arFrameCLM
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    {α : ℕ → ℝ} (hα : ∀ k, 0 < α k) (hα_bdd : BddAbove (Set.range fun k ↦ α k / A_k k)) :
    ‖1 - arBlockPrecond hf hO hAk hlow hα hα_bdd ∘L arFrameCLM hf.isWeightedBessel‖ =
      ⨆ k : ℕ, ‖((1 - α k : ℝ) : 𝕜) •
        ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖ := by
  let U := arHilbertSumEquiv hf hO
  let M : ℝ := (⨆ j : ℕ, α j / A_k j) * B
  have hM0 : 0 ≤ M :=
    mul_nonneg (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le) hf.upper_pos.le
  have hsub_le : ∀ k : ℕ, ‖((1 - α k : ℝ) : 𝕜) •
      ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖ ≤ 1 + M := fun k ↦ by
    calc ‖((1 - α k : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖
        = ‖ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k) -
            (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖ := by
          congr 1; simp [sub_smul]
      _ ≤ ‖ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖ +
            ‖(α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + M := add_le_add norm_id_le (norm_smul_id_le_of_div_le hf hO hAk hlow hα hα_bdd k)
  let Prod := lp.mapCLM 2
    (fun k ↦ (α k : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
    (mul_nonneg (Real.iSup_nonneg fun k ↦ div_nonneg (hα k).le (hAk k).le) hf.upper_pos.le)
    (norm_smul_id_le_of_div_le hf hO hAk hlow hα hα_bdd)
  let IdBlk := lp.mapCLM 2
    (fun k ↦ ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
    zero_le_one fun _ ↦ norm_id_le
  let ErrBlk := lp.mapCLM 2
    (fun k ↦ ((1 - α k : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 ↥(arLevelSubspace 𝕜 f I_part k))
    (by positivity) hsub_le
  have hErrBlk : IdBlk - Prod = ErrBlk := by
    ext v k
    simp [IdBlk, Prod, ErrBlk, sub_smul]
  have hconj : 1 - arBlockPrecond hf hO hAk hlow hα hα_bdd ∘L arFrameCLM hf.isWeightedBessel =
      ((U.symm : lp _ 2 →L[𝕜] H) ∘L ErrBlk ∘L (U : H →L[𝕜] lp _ 2)) := by
    rw [arBlockPrecond_comp_arFrameCLM]
    ext x
    change x - (U.symm : lp _ 2 →L[𝕜] H) (Prod (U x)) =
      (U.symm : lp _ 2 →L[𝕜] H) (ErrBlk (U x))
    have hx : x = U.symm (IdBlk (U x)) := by
      have hid : IdBlk (U x) = U x := by
        ext k
        simp [IdBlk]
      rw [hid, U.symm_apply_apply]
    nth_rw 1 [hx]
    change U.symm (IdBlk (U x)) - U.symm (Prod (U x)) = U.symm (ErrBlk (U x))
    rw [← map_sub, ← sub_apply, hErrBlk]
  rw [hconj, conj_hilbertEquiv_norm U, lp.norm_mapCLM]

/-- At unit weights `α = 1`, `P_1 = S⁻¹` annihilates the iteration error: `‖1 - P_1 ∘L S‖ = 0`.
-/
theorem norm_one_sub_arBlockPrecond_comp_arFrameCLM_one
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (hO : IsOrthogonalLevelDecomp 𝕜 f I_part)
    {A_k : ℕ → ℝ} (hAk : ∀ k, 0 < A_k k)
    (hlow : ∀ k, (A_k k : 𝕜) • (1 : ↥(arLevelSubspace 𝕜 f I_part k) →L[𝕜]
      ↥(arLevelSubspace 𝕜 f I_part k)) ≤ arLevelFrameCLM hf.isWeightedBessel I_part k)
    (hα_bdd : BddAbove (Set.range fun k ↦ (1 : ℝ) / A_k k)) :
    ‖1 - arBlockPrecond hf hO hAk hlow (α := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hα_bdd ∘L
        arFrameCLM hf.isWeightedBessel‖ = 0 := by
  rw [norm_one_sub_arBlockPrecond_comp_arFrameCLM]
  simp

end InverseScaledPreconditioner

/-! ### 2. Preconditioned Iterative Reconstruction Sequence -/

section PrecondIteration

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Preconditioned iterative reconstruction sequence `x_{n+1} = x_n + P (y - S x_n)`. -/
def arPrecondSeq (P S : H →L[𝕜] H) (y x₀ : H) : ℕ → H
  | 0 => x₀
  | n + 1 => arPrecondSeq P S y x₀ n + P (y - S (arPrecondSeq P S y x₀ n))

@[simp, grind =] theorem arPrecondSeq_zero (P S : H →L[𝕜] H) (y x₀ : H) :
    arPrecondSeq P S y x₀ 0 = x₀ := by
  rfl

@[simp, grind =] theorem arPrecondSeq_succ (P S : H →L[𝕜] H) (y x₀ : H) (n : ℕ) :
    arPrecondSeq P S y x₀ (n + 1) =
      arPrecondSeq P S y x₀ n + P (y - S (arPrecondSeq P S y x₀ n)) := by
  rfl

/-- One-step error propagation `x - x_{n+1} = (1 - P ∘L S) (x - x_n)` for `y = S x`. -/
theorem sub_arPrecondSeq_succ (P S : H →L[𝕜] H) (x x₀ : H) (n : ℕ) :
    x - arPrecondSeq P S (S x) x₀ (n + 1) =
      (1 - P ∘L S) (x - arPrecondSeq P S (S x) x₀ n) := by
  rw [arPrecondSeq_succ, sub_apply, one_apply_eq_self,
    ContinuousLinearMap.comp_apply, ← map_sub S x (arPrecondSeq P S (S x) x₀ n)]
  abel

/-- Iterated error identity `x - x_n = (1 - P ∘L S)^n (x - x_0)`. -/
theorem sub_arPrecondSeq (P S : H →L[𝕜] H) (x x₀ : H) (n : ℕ) :
    x - arPrecondSeq P S (S x) x₀ n = ((1 - P ∘L S) ^ n) (x - x₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sub_arPrecondSeq_succ, ih, pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]

/-- Geometric error estimate `‖x - x_n‖ ≤ ‖1 - P ∘L S‖^n * ‖x - x_0‖`. -/
theorem norm_sub_arPrecondSeq_le (P S : H →L[𝕜] H) (x x₀ : H) (n : ℕ) :
    ‖x - arPrecondSeq P S (S x) x₀ n‖ ≤ ‖1 - P ∘L S‖ ^ n * ‖x - x₀‖ := by
  rw [sub_arPrecondSeq]
  refine (((1 - P ∘L S) ^ n).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  cases n with
  | zero => rw [pow_zero, ContinuousLinearMap.one_def]; exact norm_id_le
  | succ n => exact norm_pow_le' _ (Nat.succ_pos n)

end PrecondIteration

end Papers.arxiv_2608_18879
