module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boxiao Chen, Jiashuo Jiang, Stefanus Jasin,
   "Decentralized Multi-product Pricing: Diagonal Dominance, Nash Equilibrium, and Price of
   Anarchy", arXiv:2601.18117 (v2), https://arxiv.org/abs/2601.18117. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18117.NonlinearEquilibrium
public import Papers.arxiv_2601_18117.WorstCaseBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Curvature-Adjusted Nonlinear Price of Anarchy

Formalizes Section 6.4 (`subsec:nl-curvature`, `prop:nl-curvature`) and Appendix F.6 of
`paper.tex` (`arXiv:2601.18117v2`, Chen–Jiang–Jasin):
- Curvature-adjusted matrix bounds (`H_η = H - η D`, Loewner lower bound, positive definiteness,
  inverse comparison, and `C H_η⁻¹ Cᵀ ≤ (μ^2 / (1 - μ - η)) D`);
- Per-equilibrium and global Price of Anarchy bounds (`prop:nl-curvature`) replacing joint demand
  concavity with own-revenue concavity (`eq:nl-own-revenue-concavity`) and tangent-remainder
  control (`eq:nl-remainder-control`);
- Sufficient Hessian condition via `nlOwnPriceMinDiag` (`D_under`) and Taylor's integral
  remainder along feasible segments (`taylor_integral_remainder_line`).

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2601_18117

section CurvatureHelpers

private lemma pi_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

private lemma hasDerivAt_line {ι : Type*} [Finite ι] (x Δ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • Δ) Δ t := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa using ((hasDerivAt_id t).smul_const Δ).const_add x

private lemma convex_line_mem_priceBox {ι : Type*} {pBar : ι → ℝ} {x p : ι → ℝ}
    (hx : x ∈ priceBox pBar) (hp : p ∈ priceBox pBar) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • (p - x) ∈ priceBox pBar := by
  rw [show x + t • (p - x) = (1 - t) • x + t • p by module]
  exact convex_priceBox pBar hx hp (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma loewner_congr {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℝ} (T : Matrix ι ι ℝ)
    (hT : T.IsSymm) (hAC : A ≤ C) : T * A * T ≤ T * C * T := by
  rw [Matrix.le_iff, show T * C * T - T * A * T = Tᴴ * (C - A) * T by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hT.eq, Matrix.mul_sub, Matrix.sub_mul]]
  exact (Matrix.le_iff.mp hAC).conjTranspose_mul_mul_same T

private lemma dotProduct_mulVec_le_of_loewner {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℝ}
    (hAC : A ≤ C) (x : ι → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (C *ᵥ x) := by
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using
    (Matrix.le_iff.mp hAC).dotProduct_mulVec_nonneg x

private lemma loewner_le_of_dotProduct_mulVec {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℝ}
    (hA : A.IsSymm) (hC : C.IsSymm) (h : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (C *ᵥ x)) :
    A ≤ C := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hC.sub hA)) fun x ↦ ?_
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using h x

private lemma dotProduct_conj_transpose_mulVec {ι : Type*} [Fintype ι] (C M : Matrix ι ι ℝ)
    (v : ι → ℝ) : v ⬝ᵥ ((C * M * Cᵀ) *ᵥ v) = (Cᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Cᵀ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

private lemma posDef_smul {n : Type*} [Finite n] {c : ℝ} (hc : 0 < c) {A : Matrix n n ℝ}
    (hA : A.PosDef) : (c • A).PosDef := by
  let _ : Fintype n := Fintype.ofFinite n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).smul c))
    fun x hx ↦ by
      simpa only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        mul_pos hc (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx)

private lemma inv_smul_of_isUnit {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    {A : Matrix n n ℝ} (hA : IsUnit A) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA)]

private lemma posDef_inv_le_inv_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact (Subsingleton.elim B⁻¹ A⁻¹).le
  set S : Matrix n n ℝ := CFC.sqrt A⁻¹
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hT_det : IsUnit (CFC.sqrt A).det := isUnit_iff_ne_zero.mpr fun h0 ↦
    ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero (by
      rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.det_mul, h0, zero_mul])
  have hS_eq : S = (CFC.sqrt A)⁻¹ := hA.posSemidef.inv_sqrt.symm
  have hTS : CFC.sqrt A * S = 1 := hS_eq ▸ Matrix.mul_nonsing_inv _ hT_det
  have hST : S * CFC.sqrt A = 1 := hS_eq ▸ Matrix.nonsing_inv_mul _ hT_det
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ⟨⟨S, CFC.sqrt A, hST, hTS⟩, rfl⟩
  have hSAS : S * A * S = 1 := by
    rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg,
      show S * (CFC.sqrt A * CFC.sqrt A) * S = (S * CFC.sqrt A) * (CFC.sqrt A * S) by
        simp only [Matrix.mul_assoc], hST, hTS, Matrix.mul_one]
  set M : Matrix n n ℝ := S * B * S
  have h1M : (1 : Matrix n n ℝ) ≤ M := hSAS ▸ loewner_congr S hS_symm hAB
  have hM_symm : M.IsSymm := by
    dsimp only [M]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.eq,
      (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).eq, ← Matrix.mul_assoc]
  have hM_pd : M.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hM_symm) fun x hx ↦ by
      have hx1 : 0 < x ⬝ᵥ x := by
        simpa only [star_trivial,
          Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
      have hle := dotProduct_mulVec_le_of_loewner h1M x; rw [Matrix.one_mulVec] at hle
      simpa only [star_trivial] using hx1.trans_le hle
  have hM_min : 1 ≤ hM_pd.isHermitian.minEigenvalue := by
    obtain ⟨i, hi⟩ := hM_pd.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    set v : n → ℝ := (hM_pd.isHermitian.eigenvectorBasis i).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hsq : ‖hM_pd.isHermitian.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖v j‖ ^ 2 = v j * v j; rw [Real.norm_eq_abs, sq_abs, sq]
      rw [← hsq, hM_pd.isHermitian.eigenvectorBasis.norm_eq_one i, one_pow]
    have hle := dotProduct_mulVec_le_of_loewner h1M v
    rw [Matrix.one_mulVec, hM_pd.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul,
      smul_eq_mul, hv_norm, mul_one] at hle
    exact hi ▸ hle
  have hMinv_le : M⁻¹ ≤ 1 := loewner_le_of_dotProduct_mulVec
    (Matrix.isHermitian_iff_isSymm.mp hM_pd.inv.isHermitian) Matrix.isSymm_one fun x ↦ by
      have hxx : 0 ≤ x ⬝ᵥ x := by
        simpa only [star_trivial, Matrix.one_mulVec] using
          Matrix.PosSemidef.one.dotProduct_mulVec_nonneg x
      rw [Matrix.one_mulVec]
      exact (hM_pd.inv_dotProduct_bounds x).2.trans
        ((mul_le_mul_of_nonneg_right (inv_anti₀ zero_lt_one hM_min) hxx).trans_eq (by simp))
  have hMinv_eq : S * M⁻¹ * S = B⁻¹ := by
    dsimp only [M]; rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      show S * (S⁻¹ * (B⁻¹ * S⁻¹)) * S = (S * S⁻¹) * B⁻¹ * (S⁻¹ * S) by
        simp only [Matrix.mul_assoc],
      Matrix.mul_nonsing_inv _ hS_det, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul,
      Matrix.mul_one]
  calc B⁻¹ = S * M⁻¹ * S := hMinv_eq.symm
    _ ≤ S * 1 * S := loewner_congr S hS_symm hMinv_le
    _ = A⁻¹ := by rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg]

end CurvatureHelpers

/-! ### Curvature-Adjusted PoA Bound (`prop:nl-curvature`, Appendix F.6) -/

section CurvaturePoA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pointwise shifted Loewner lower bound `(1 - μ - η) D(x) ≤ H(x) - η D(x)`. -/
theorem nlPosH_sub_eta_diag_loewner {F : ι → (ι → ℝ) → ℝ} {x : ι → ℝ} {μ η : ℝ}
    (hB_neg : ∀ i, nlJacobian F x i i < 0)
    (hDom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F x i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F x j i|) ≤ μ * |nlJacobian F x i i|) :
    (1 - μ - η) • nlOwnPriceDiag F x ≤ nlPosH F x - η • nlOwnPriceDiag F x := by
  have h1 : (1 - μ) • nlOwnPriceDiag F x ≤ nlPosH F x := by
    simpa only [nlOwnPriceDiag_def, nlPosH_def, demandPosH_def] using
      (neg_symmPart_loewner_bounds hB_neg hDom).1
  rw [sub_smul]; exact sub_le_sub_right h1 _

/-- Positive definiteness of the curvature-adjusted matrix `H_η(x) = H(x) - η D(x)` for
`η < 1 - μ`. -/
theorem nlPosH_sub_eta_diag_posDef {F : ι → (ι → ℝ) → ℝ} {x : ι → ℝ} {μ η : ℝ}
    (hB_neg : ∀ i, nlJacobian F x i i < 0)
    (hDom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F x i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F x j i|) ≤ μ * |nlJacobian F x i i|)
    (hη : η < 1 - μ) : (nlPosH F x - η • nlOwnPriceDiag F x).PosDef := by
  have hH_symm : (nlPosH F x).IsSymm := by
    rw [nlPosH_def, demandPosH_def]; exact (isSymm_symmPart _).neg
  have hD_symm : (nlOwnPriceDiag F x).IsSymm := by
    rw [nlOwnPriceDiag_def, ownPriceDiag_def]; exact Matrix.isSymm_diagonal _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (hH_symm.sub (hD_symm.smul η))) fun v hv ↦ ?_
  have hD_pos : 0 < v ⬝ᵥ (nlOwnPriceDiag F x *ᵥ v) := by
    simpa only [star_trivial] using (nlOwnPriceDiag_posDef hB_neg).dotProduct_mulVec_pos hv
  have hlo := dotProduct_mulVec_le_of_loewner (nlPosH_sub_eta_diag_loewner (η := η) hB_neg hDom) v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hlo
  simpa only [star_trivial] using (mul_pos (sub_pos.mpr hη) hD_pos).trans_le hlo

/-- Loewner inverse upper bound `(H(x) - η D(x))⁻¹ ≤ (1 - μ - η)⁻¹ D(x)⁻¹` for `η < 1 - μ`. -/
theorem nlPosH_sub_eta_diag_inv_le {F : ι → (ι → ℝ) → ℝ} {x : ι → ℝ} {μ η : ℝ}
    (hB_neg : ∀ i, nlJacobian F x i i < 0)
    (hDom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F x i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F x j i|) ≤ μ * |nlJacobian F x i i|)
    (hη : η < 1 - μ) :
    (nlPosH F x - η • nlOwnPriceDiag F x)⁻¹ ≤ (1 - μ - η)⁻¹ • (nlOwnPriceDiag F x)⁻¹ := by
  have hD_pd : (nlOwnPriceDiag F x).PosDef := nlOwnPriceDiag_posDef hB_neg
  have hc : 0 < 1 - μ - η := sub_pos.mpr hη
  have hinv := posDef_inv_le_inv_of_le (posDef_smul hc hD_pd)
    (nlPosH_sub_eta_diag_posDef hB_neg hDom hη) (nlPosH_sub_eta_diag_loewner hB_neg hDom)
  rwa [inv_smul_of_isUnit hc.ne' hD_pd.isUnit] at hinv

/-- Curvature-adjusted interaction bound
`C(x) (H(x) - η D(x))⁻¹ C(x)ᵀ ≤ (μ^2 / (1 - μ - η)) D(x)` (`prop:nl-curvature`). -/
theorem nlOffDiag_conj_eta_le {F : ι → (ι → ℝ) → ℝ} {x : ι → ℝ} {μ η : ℝ}
    (hB_neg : ∀ i, nlJacobian F x i i < 0)
    (hDom : ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F x i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F x j i|) ≤ μ * |nlJacobian F x i i|)
    (hη : η < 1 - μ) :
    nlOffDiag F x * (nlPosH F x - η • nlOwnPriceDiag F x)⁻¹ * (nlOffDiag F x)ᵀ ≤
      (μ ^ 2 / (1 - μ - η)) • nlOwnPriceDiag F x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (Subsingleton.elim _ _).le
  have hμ0 : 0 ≤ μ := nonneg_of_twoSided_diagDom hB_neg hDom
  have hHη_pd := nlPosH_sub_eta_diag_posDef hB_neg hDom hη
  have hLHS_symm :
      (nlOffDiag F x * (nlPosH F x - η • nlOwnPriceDiag F x)⁻¹ * (nlOffDiag F x)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hHη_pd.inv.isHermitian).eq, Matrix.mul_assoc]
  have hRHS_symm : ((μ ^ 2 / (1 - μ - η)) • nlOwnPriceDiag F x).IsSymm := by
    rw [nlOwnPriceDiag_def, ownPriceDiag_def]; exact (Matrix.isSymm_diagonal _).smul _
  refine loewner_le_of_dotProduct_mulVec hLHS_symm hRHS_symm fun v ↦ ?_
  rw [dotProduct_conj_transpose_mulVec]
  have h1 := dotProduct_mulVec_le_of_loewner (nlPosH_sub_eta_diag_inv_le hB_neg hDom hη)
    ((nlOffDiag F x)ᵀ *ᵥ v)
  have h2 : v ⬝ᵥ ((nlOffDiag F x * (nlOwnPriceDiag F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ v) ≤
      μ ^ 2 * (v ⬝ᵥ (nlOwnPriceDiag F x *ᵥ v)) := by
    simpa only [nlOffDiag_def, nlOwnPriceDiag_def, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul] using
      dotProduct_mulVec_le_of_loewner (offDiagPart_conj_inv_diag_le hB_neg hμ0 hDom) v
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← dotProduct_conj_transpose_mulVec (nlOffDiag F x) (nlOwnPriceDiag F x)⁻¹ v] at h1
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sub_pos.mpr hη).le))).trans_eq
    (by ring)

/-- **Curvature-adjusted per-equilibrium revenue bound** (`prop:nl-curvature`,
`eq:nl-curvature-poa`): at a Nash equilibrium `x` satisfying the tangent-remainder bound with
constant `η < 1 - μ` (which holds in particular whenever `μ < 1` and `η ∈ [0, 1 - μ)`),
`0 < nlRevenue F x` and
`4(1 - μ - η) / (4(1 - μ - η) + μ^2) ≤ nlRevenue F x / nlCentralOptimalRevenue pBar F`. -/
theorem prop_nl_curvature_at [Nonempty ι] {pBar : ι → ℝ} (hpBar : ∀ i, 0 < pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hF_nonneg : ∀ p ∈ priceBox pBar, ∀ i, 0 ≤ F i p)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0)
    {μ η : ℝ}
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    {x : ι → ℝ} (hx_eq : IsNLPricingNashEquilibrium pBar F x) (hη : η < 1 - μ)
    (hRem : ∀ p ∈ priceBox pBar,
      nlTangentRemainder F x p ≤ η * ((p - x) ⬝ᵥ (nlOwnPriceDiag F x *ᵥ (p - x)))) :
    0 < nlRevenue F x ∧
      4 * (1 - μ - η) / (4 * (1 - μ - η) + μ ^ 2) ≤
        nlRevenue F x / nlCentralOptimalRevenue pBar F := by
  have hx := (isNLPricingNashEquilibrium_iff.mp hx_eq).1
  have hFd_on : ∀ i, DifferentiableOn ℝ (F i) U :=
    fun i ↦ (hF_smooth i).differentiableOn two_ne_zero
  have hFd_x : ∀ i, DifferentiableAt ℝ (F i) x :=
    fun i ↦ ((hF_smooth i).contDiffAt (hU.mem_nhds (hPU hx))).differentiableAt two_ne_zero
  have hR_star_pos : 0 < nlCentralOptimalRevenue pBar F :=
    nlCentralOptimalRevenue_pos hpBar hU hPU hFd_on hF_nonneg hB_neg
  obtain ⟨pStar, hpStar, hpStar_max⟩ := (isCompact_priceBox pBar).exists_isMaxOn
    (nonempty_priceBox fun i ↦ (hpBar i).le) (continuousOn_nlRevenue hPU hFd_on)
  have hRstar : nlCentralOptimalRevenue pBar F = nlRevenue F pStar :=
    le_antisymm (nlCentralOptimalRevenue_def pBar F ▸ csSup_le (Set.Nonempty.image _
      (nonempty_priceBox fun i ↦ (hpBar i).le)) (by rintro _ ⟨q, hq, rfl⟩; exact hpStar_max hq))
      (nlRevenue_le_nlCentralOptimalRevenue hPU hFd_on hpStar)
  set Hη := nlPosH F x - η • nlOwnPriceDiag F x; set C := nlOffDiag F x
  set e := Cᵀ *ᵥ x; set Δ := pStar - x
  have htan : nlRevenue F pStar - nlRevenue F x ≤ e ⬝ᵥ Δ - Δ ⬝ᵥ (Hη *ᵥ Δ) := by
    have hvi := nlMarginalRevenue_dot_sub_nonpos_of_eq hFd_x hx_eq pStar hpStar
    have hrem := hRem pStar hpStar
    have hHη_quad : Δ ⬝ᵥ (Hη *ᵥ Δ) =
        Δ ⬝ᵥ (nlPosH F x *ᵥ Δ) - η * (Δ ⬝ᵥ (nlOwnPriceDiag F x *ᵥ Δ)) := by
      dsimp only [Hη]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change _ ≤ _ at hvi hrem; linarith [nlRevenue_sub_eq F x pStar, hHη_quad]
  have hHη_pd : Hη.PosDef := nlPosH_sub_eta_diag_posDef (hB_neg x hx) (hDom x hx) hη
  let _ : Invertible Hη := hHη_pd.isUnit.invertible
  have hHη_symm : Hη.IsSymm := Matrix.isHermitian_iff_isSymm.mp hHη_pd.isHermitian
  set u := Δ - (1 / 2 : ℝ) • (Hη⁻¹ *ᵥ e)
  have hu_nn : 0 ≤ u ⬝ᵥ (Hη *ᵥ u) := by
    simpa only [star_trivial] using hHη_pd.posSemidef.dotProduct_mulVec_nonneg u
  have hHinv : Hη *ᵥ (Hη⁻¹ *ᵥ e) = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hsym1 : (Hη⁻¹ *ᵥ e) ⬝ᵥ (Hη *ᵥ Δ) = e ⬝ᵥ Δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHη_symm.eq, hHinv, dotProduct_comm]
  have hquad : u ⬝ᵥ (Hη *ᵥ u) =
      Δ ⬝ᵥ (Hη *ᵥ Δ) - e ⬝ᵥ Δ + (1 / 4 : ℝ) * ((Hη⁻¹ *ᵥ e) ⬝ᵥ e) := by
    dsimp only [u]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hHinv, sub_dotProduct,
      dotProduct_sub,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hsym1,
      dotProduct_comm Δ e, smul_eq_mul]; ring
  have he_eq : (Hη⁻¹ *ᵥ e) ⬝ᵥ e = x ⬝ᵥ ((C * Hη⁻¹ * Cᵀ) *ᵥ x) := by
    rw [dotProduct_comm, dotProduct_conj_transpose_mulVec]
  have hgap : nlCentralOptimalRevenue pBar F - nlRevenue F x ≤
      (1 / 4 : ℝ) * (x ⬝ᵥ ((C * Hη⁻¹ * Cᵀ) *ᵥ x)) := by rw [hRstar]; linarith
  have hconj := dotProduct_mulVec_le_of_loewner
    (nlOffDiag_conj_eta_le (hB_neg x hx) (hDom x hx) hη) x
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hconj
  have h1μ_pos : 0 < 1 - μ - η := sub_pos.mpr hη
  have hR_le : nlCentralOptimalRevenue pBar F ≤
      (1 + (1 / 4 : ℝ) * (μ ^ 2 / (1 - μ - η))) * nlRevenue F x := by
    have hD_le : x ⬝ᵥ ((C * Hη⁻¹ * Cᵀ) *ᵥ x) ≤ (μ ^ 2 / (1 - μ - η)) * nlRevenue F x :=
      hconj.trans (mul_le_mul_of_nonneg_left (nlRevenue_ge_ownPriceDiag_of_eq hFd_x hx_eq)
        (div_nonneg (sq_nonneg _) h1μ_pos.le))
    linarith
  have hmult_pos : 0 < 1 + (1 / 4 : ℝ) * (μ ^ 2 / (1 - μ - η)) := by positivity
  refine ⟨pos_of_mul_pos_right (hR_star_pos.trans_le hR_le) hmult_pos.le, ?_⟩
  have hden_pos : 0 < 4 * (1 - μ - η) + μ ^ 2 := by positivity
  have hmult_eq : 1 + (1 / 4 : ℝ) * (μ ^ 2 / (1 - μ - η)) =
      (4 * (1 - μ - η) + μ ^ 2) / (4 * (1 - μ - η)) := by field_simp [h1μ_pos.ne']
  rw [hmult_eq] at hR_le
  rw [div_le_div_iff₀ hden_pos hR_star_pos]
  have htmp := mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ 4 * (1 - μ - η))
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : 4 * (1 - μ - η) ≠ 0)] at htmp
  linarith

/-- **Curvature-adjusted nonlinear Price of Anarchy bound** (`prop:nl-curvature`): if a uniform
constant `η < 1 - μ` (in particular whenever `μ < 1` and `η ∈ [0, 1 - μ)`) bounds
`nlTangentRemainder F x p` at every equilibrium `x ∈ nlNashEquilibria pBar F`, then
`4(1 - μ - η) / (4(1 - μ - η) + μ^2) ≤ nlPriceOfAnarchy pBar F`. -/
theorem prop_nl_curvature [Nonempty ι] {pBar : ι → ℝ} (hpBar : ∀ i, 0 < pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hF_nonneg : ∀ p ∈ priceBox pBar, ∀ i, 0 ≤ F i p)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0)
    {μ η : ℝ}
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0)
    (hη : η < 1 - μ)
    (hRem : ∀ x ∈ nlNashEquilibria pBar F, ∀ p ∈ priceBox pBar,
      nlTangentRemainder F x p ≤ η * ((p - x) ⬝ᵥ (nlOwnPriceDiag F x *ᵥ (p - x)))) :
    4 * (1 - μ - η) / (4 * (1 - μ - η) + μ ^ 2) ≤ nlPriceOfAnarchy pBar F := by
  obtain ⟨x₀, _, hx₀_eq⟩ := exists_isNLPricingNashEquilibrium_of_ownRevConcavity
    (fun i ↦ (hpBar i).le) hU hPU hF_smooth hOwnRev
  rw [nlNashEquilibria_def] at hRem
  rw [nlPriceOfAnarchy_def, nlNashEquilibria_def]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ hx₀_eq⟩ ?_
  rintro _ ⟨x, hx_eq, rfl⟩
  exact (prop_nl_curvature_at hpBar hU hPU hF_smooth hF_nonneg hB_neg hDom hx_eq hη
    (hRem x hx_eq)).2

/-- When `η = 0`, the curvature-adjusted PoA formula reduces to `poaBoundFun μ` (`thm:nl-poa`). -/
theorem curvaturePoABound_zero_eq (μ : ℝ) :
    4 * (1 - μ - 0) / (4 * (1 - μ - 0) + μ ^ 2) = poaBoundFun μ := by
  rw [poaBoundFun_def]; congr 1 <;> ring

end CurvaturePoA

/-! ### Sufficient Hessian Condition (`paper.tex:2499-2515`, Appendix F.6 `lines 4088-4115`) -/

section SufficientHessianCondition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Continuity of `-b_{ii}(p) = -nlJacobian F p i i` on `priceBox pBar` when `F i` is `C^2` on an
open neighborhood `U ⊇ priceBox pBar`. -/
theorem continuousOn_nlJacobian_diag {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hPU : priceBox pBar ⊆ U) {i : ι} (hFi : ContDiffOn ℝ 2 (F i) U) :
    ContinuousOn (fun p ↦ -nlJacobian F p i i) (priceBox pBar) := by
  have hf_cont : ContinuousOn (fderiv ℝ (F i)) U :=
    hFi.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have happ : Continuous (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : ι → ℝ)) :=
    ContinuousLinearMap.continuous _
  have hfun : (fun p ↦ -nlJacobian F p i i) =
      -(fun p ↦ ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)) (fderiv ℝ (F i) p)) := by
    ext p; simp [nlJacobian_apply]
  rw [hfun]; exact (happ.comp_continuousOn hf_cont).neg.mono hPU

/-- Strict positivity of every diagonal entry of `nlOwnPriceMinDiag pBar F`. -/
theorem nlOwnPriceMinDiag_pos {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) (i : ι) :
    0 < (nlOwnPriceMinDiag pBar F) i i := by
  have himg_comp : IsCompact ((fun p ↦ -nlJacobian F p i i) '' priceBox pBar) :=
    (isCompact_priceBox pBar).image_of_continuousOn
      (continuousOn_nlJacobian_diag hU hPU (hF_smooth i))
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := himg_comp.sInf_mem ((nonempty_priceBox hpBar).image _)
  rw [nlOwnPriceMinDiag_def, Matrix.diagonal_apply_eq, ← hp₀_eq]
  exact neg_pos.mpr (hB_neg p₀ hp₀ i)

/-- Positive definiteness of `nlOwnPriceMinDiag pBar F` (`D_under ≻ 0`). -/
theorem nlOwnPriceMinDiag_posDef {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) :
    (nlOwnPriceMinDiag pBar F).PosDef := by
  rw [nlOwnPriceMinDiag_def, Matrix.posDef_diagonal_iff]; intro i
  simpa only [nlOwnPriceMinDiag_def, Matrix.diagonal_apply_eq] using
    nlOwnPriceMinDiag_pos hpBar hU hPU hF_smooth hB_neg i

/-- Pointwise Loewner lower bound `nlOwnPriceMinDiag pBar F ≤ nlOwnPriceDiag F x` for every
`x ∈ priceBox pBar`. -/
theorem nlOwnPriceMinDiag_le {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hPU : priceBox pBar ⊆ U) (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    {x : ι → ℝ} (hx : x ∈ priceBox pBar) :
    nlOwnPriceMinDiag pBar F ≤ nlOwnPriceDiag F x := by
  rw [Matrix.le_iff, nlOwnPriceDiag_def, ownPriceDiag_def, nlOwnPriceMinDiag_def]
  have hsub : Matrix.diagonal (fun i ↦ -nlJacobian F x i i) -
      Matrix.diagonal (fun i ↦ sInf ((fun p ↦ -nlJacobian F p i i) '' priceBox pBar)) =
      Matrix.diagonal (fun i ↦ -nlJacobian F x i i -
        sInf ((fun p ↦ -nlJacobian F p i i) '' priceBox pBar)) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  rw [hsub, Matrix.posSemidef_diagonal_iff]; intro i
  have himg_comp : IsCompact ((fun p ↦ -nlJacobian F p i i) '' priceBox pBar) :=
    (isCompact_priceBox pBar).image_of_continuousOn
      (continuousOn_nlJacobian_diag hU hPU (hF_smooth i))
  exact sub_nonneg.mpr (csInf_le himg_comp.bddBelow (Set.mem_image_of_mem _ hx))

private lemma coordHessian_quadForm_eq_sndFDeriv {f : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) p) (v : ι → ℝ) :
    v ⬝ᵥ (ConvexAnalysis.coordHessian f p *ᵥ v) = fderiv ℝ (fderiv ℝ f) p v v := by
  have hentry : ∀ i j : ι, ConvexAnalysis.coordHessian f p i j =
      fderiv ℝ (fderiv ℝ f) p (Pi.single i 1) (Pi.single j 1) := fun i j ↦ by
    have ha := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp p hf2.hasFDerivAt
    rw [ConvexAnalysis.coordHessian_apply]
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ f) p
      (Pi.single i 1) = _
    rw [ha.fderiv]; rfl
  let B := fderiv ℝ (fderiv ℝ f) p; have hv := pi_eq_sum_single v
  have hB : B v v = ∑ i : ι, ∑ j : ι, v i * (B (Pi.single i 1) (Pi.single j 1) * v j) :=
    calc B v v = B (∑ i, v i • Pi.single i 1) (∑ j, v j • Pi.single j 1) := by
          conv_lhs => rw [hv]
      _ = ∑ j, v j * ∑ i, v i * B (Pi.single i 1) (Pi.single j 1) := by simp [map_sum, smul_eq_mul]
      _ = _ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hB]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hentry]; rfl

private lemma hasDerivAt_fderiv_line_apply {f : (ι → ℝ) → ℝ} {x Δ : ι → ℝ} {t : ℝ}
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) (x + t • Δ)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • Δ) Δ)
      (Δ ⬝ᵥ (ConvexAnalysis.coordHessian f (x + t • Δ) *ᵥ Δ)) t := by
  rw [coordHessian_quadForm_eq_sndFDeriv hf2 Δ]
  exact (ContinuousLinearMap.apply ℝ ℝ Δ).hasFDerivAt.comp_hasDerivAt t
    (hf2.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x Δ t))

private lemma continuousOn_line_coordHessian_quadForm {pBar : ι → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hPU : priceBox pBar ⊆ U) {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f U)
    {x p : ι → ℝ} (hx : x ∈ priceBox pBar) (hp : p ∈ priceBox pBar) :
    ContinuousOn
      (fun t : ℝ ↦ (p - x) ⬝ᵥ (ConvexAnalysis.coordHessian f (x + t • (p - x)) *ᵥ (p - x)))
      (Set.uIcc (0 : ℝ) 1) := by
  set Δ := p - x
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, x + t • Δ ∈ priceBox pBar := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact convex_line_mem_priceBox hx hp ht
  have hf'_c1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := fun y hy ↦
    ((hf.contDiffAt (hU.mem_nhds hy)).fderiv_right le_rfl).contDiffWithinAt
  have hf''_cont : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    hf'_c1.continuousOn_fderiv_of_isOpen hU le_rfl
  have happ : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ f) (x + t • Δ) Δ Δ)
      (Set.uIcc (0 : ℝ) 1) :=
    ((hf''_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ x + t • Δ).continuousOn
      fun t ht ↦ hPU (hseg t ht)).clm_apply continuousOn_const).clm_apply continuousOn_const
  refine happ.congr fun t ht ↦ coordHessian_quadForm_eq_sndFDeriv ?_ Δ
  exact ((hf.contDiffAt (hU.mem_nhds (hPU (hseg t ht)))).fderiv_right le_rfl).differentiableAt
    one_ne_zero

/-- **Taylor's integral remainder formula along feasible segments** (Appendix F.6):
`f p - f x - fderiv ℝ f x (p - x)` equals
`∫ t in 0..1, (1 - t) * ((p - x)ᵀ H_f(x + t(p - x)) (p - x))`. -/
theorem taylor_integral_remainder_line {pBar : ι → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hPU : priceBox pBar ⊆ U) {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f U) {x p : ι → ℝ}
    (hx : x ∈ priceBox pBar) (hp : p ∈ priceBox pBar) :
    f p - f x - fderiv ℝ f x (p - x) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        ((p - x) ⬝ᵥ (ConvexAnalysis.coordHessian f (x + t • (p - x)) *ᵥ (p - x))) := by
  set Δ := p - x
  have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, x + t • Δ ∈ priceBox pBar := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; exact convex_line_mem_priceBox hx hp ht
  let u : ℝ → ℝ := fun t ↦ 1 - t; let u' : ℝ → ℝ := fun _ ↦ -1
  let v : ℝ → ℝ := fun t ↦ fderiv ℝ f (x + t • Δ) Δ
  let v' : ℝ → ℝ := fun t ↦ Δ ⬝ᵥ (ConvexAnalysis.coordHessian f (x + t • Δ) *ᵥ Δ)
  have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ ↦
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t ht ↦
    hasDerivAt_fderiv_line_apply (((hf.contDiffAt (hU.mem_nhds
      (hPU (hseg t ht)))).fderiv_right le_rfl).differentiableAt one_ne_zero)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv intervalIntegrable_const
    (continuousOn_line_coordHessian_quadForm hU hPU hf hx hp).intervalIntegrable
  have hline_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (x + s • Δ)) (v t) t := fun t ht ↦
    ((hf.contDiffAt (hU.mem_nhds (hPU (hseg t ht)))).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x Δ t)
  have hftc : ∫ t in (0 : ℝ)..1, v t = f p - f x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hline_deriv
      (ContinuousOn.intervalIntegrable fun t ht ↦ (hv t ht).continuousAt.continuousWithinAt)]
    rw [show x + (1 : ℝ) • Δ = p by dsimp only [Δ]; module, show x + (0 : ℝ) • Δ = x by simp]
  have hu'v : ∫ t in (0 : ℝ)..1, u' t * v t = -(∫ t in (0 : ℝ)..1, v t) := by
    simp only [u', neg_one_mul, intervalIntegral.integral_neg]
  change _ = ∫ t in (0 : ℝ)..1, u t * v' t
  rw [hibp, hu'v, hftc]
  simp only [u, v, sub_self, zero_mul, sub_zero, zero_smul, add_zero, sub_neg_eq_add]; ring

/-- **Sufficient Hessian control for the tangent remainder** (`paper.tex:2505-2512`,
Appendix F.6 `lines 4093-4115`): if `0 ≤ L i` and
`coordHessian (F i) p ≤ L i • nlOwnPriceMinDiag pBar F` throughout `priceBox pBar`, then
`nlTangentRemainder F x p ≤ ((1 / 2) * ∑ i, pBar i * L i) * ((p - x)ᵀ D(x) (p - x))`
for all `x, p ∈ priceBox pBar`. -/
theorem nlTangentRemainder_le_of_hessian_bound {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0)
    {L : ι → ℝ} (hL0 : ∀ i, 0 ≤ L i)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i,
      ConvexAnalysis.coordHessian (F i) p ≤ L i • nlOwnPriceMinDiag pBar F)
    {x p : ι → ℝ} (hx : x ∈ priceBox pBar) (hp : p ∈ priceBox pBar) :
    nlTangentRemainder F x p ≤
      ((1 / 2 : ℝ) * ∑ i, pBar i * L i) * ((p - x) ⬝ᵥ (nlOwnPriceDiag F x *ᵥ (p - x))) := by
  set Δ := p - x
  have hpBar : ∀ i, 0 ≤ pBar i :=
    fun i ↦ (mem_priceBox_iff.mp hx i).1.trans (mem_priceBox_iff.mp hx i).2
  have hDmin_nn : 0 ≤ Δ ⬝ᵥ (nlOwnPriceMinDiag pBar F *ᵥ Δ) := by
    simpa only [star_trivial] using
      (nlOwnPriceMinDiag_posDef hpBar hU hPU hF_smooth hB_neg).posSemidef.dotProduct_mulVec_nonneg
        Δ
  have hhalf : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s - s * s / 2) (1 - t) t := fun t _ ↦
      ((hasDerivAt_id t).sub (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)).congr_deriv
        (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]; norm_num
  have hrem_i : ∀ i : ι,
      F i p - F i x - ∑ j, nlJacobian F x i j * (p j - x j) ≤
        (1 / 2 : ℝ) * (L i * (Δ ⬝ᵥ (nlOwnPriceMinDiag pBar F *ᵥ Δ))) := fun i ↦ by
    have hjac : ∑ j, nlJacobian F x i j * (p j - x j) = fderiv ℝ (F i) x Δ :=
      (fderiv_eq_sum_nlJacobian F x i Δ).symm
    rw [hjac, taylor_integral_remainder_line hU hPU (hF_smooth i) hx hp]
    set g : ℝ → ℝ := fun t ↦
      (1 - t) * (Δ ⬝ᵥ (ConvexAnalysis.coordHessian (F i) (x + t • Δ) *ᵥ Δ))
    set h : ℝ → ℝ := fun t ↦ (1 - t) * (L i * (Δ ⬝ᵥ (nlOwnPriceMinDiag pBar F *ᵥ Δ)))
    have hg_int : IntervalIntegrable g MeasureTheory.volume 0 1 :=
      ((continuousOn_const.sub continuousOn_id).mul
        (continuousOn_line_coordHessian_quadForm hU hPU (hF_smooth i) hx hp)).intervalIntegrable
    have hh_int : IntervalIntegrable h MeasureTheory.volume 0 1 :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
    have hmono : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ h t := fun t ht ↦ by
      have hquad := dotProduct_mulVec_le_of_loewner
        (hHess (x + t • Δ) (convex_line_mem_priceBox hx hp ht) i) Δ
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hquad
      exact mul_le_mul_of_nonneg_left hquad (sub_nonneg.mpr ht.2)
    have hint_le := intervalIntegral.integral_mono_on zero_le_one hg_int hh_int hmono
    dsimp only [h] at hint_le; rw [intervalIntegral.integral_mul_const, hhalf] at hint_le
    exact hint_le
  have hsum_le : nlTangentRemainder F x p ≤
      ((1 / 2 : ℝ) * ∑ i, pBar i * L i) * (Δ ⬝ᵥ (nlOwnPriceMinDiag pBar F *ᵥ Δ)) := by
    rw [nlTangentRemainder_def]
    calc ∑ i, p i * (F i p - F i x - ∑ j, nlJacobian F x i j * (p j - x j))
        ≤ ∑ i, p i * ((1 / 2 : ℝ) * (L i * (Δ ⬝ᵥ (nlOwnPriceMinDiag pBar F *ᵥ Δ)))) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hrem_i i) (mem_priceBox_iff.mp hp i).1
      _ ≤ ∑ i, pBar i * ((1 / 2 : ℝ) * (L i * (Δ ⬝ᵥ (nlOwnPriceMinDiag pBar F *ᵥ Δ)))) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (mem_priceBox_iff.mp hp i).2
              (mul_nonneg (by positivity) (mul_nonneg (hL0 i) hDmin_nn))
      _ = ((1 / 2 : ℝ) * ∑ i, pBar i * L i) * (Δ ⬝ᵥ (nlOwnPriceMinDiag pBar F *ᵥ Δ)) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hc_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i, pBar i * L i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpBar i) (hL0 i))
  exact hsum_le.trans (mul_le_mul_of_nonneg_left
    (dotProduct_mulVec_le_of_loewner (nlOwnPriceMinDiag_le hU hPU hF_smooth hx) Δ) hc_nn)

/-- **Curvature-adjusted PoA bound from uniform Hessian upper bounds** (`paper.tex:2505-2514`,
Appendix F.6): if `coordHessian (F i) p ≤ L i • nlOwnPriceMinDiag pBar F` on `priceBox pBar` with
`0 ≤ L i` and `η = (1 / 2) * ∑ i, pBar i * L i < 1 - μ` (which implies `μ < 1`), then
`4(1 - μ - η) / (4(1 - μ - η) + μ^2) ≤ nlPriceOfAnarchy pBar F`. -/
theorem prop_nl_curvature_of_hessian_bound [Nonempty ι] {pBar : ι → ℝ} (hpBar : ∀ i, 0 < pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hF_nonneg : ∀ p ∈ priceBox pBar, ∀ i, 0 ≤ F i p)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0)
    {μ : ℝ}
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0)
    {L : ι → ℝ} (hL0 : ∀ i, 0 ≤ L i)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i,
      ConvexAnalysis.coordHessian (F i) p ≤ L i • nlOwnPriceMinDiag pBar F)
    (hη : (1 / 2 : ℝ) * ∑ i, pBar i * L i < 1 - μ) :
    4 * (1 - μ - (1 / 2 : ℝ) * ∑ i, pBar i * L i) /
        (4 * (1 - μ - (1 / 2 : ℝ) * ∑ i, pBar i * L i) + μ ^ 2) ≤
      nlPriceOfAnarchy pBar F := by
  refine prop_nl_curvature hpBar hU hPU hF_smooth hF_nonneg hB_neg hDom hOwnRev hη
    fun x hx_eq p hp ↦ ?_
  rw [nlNashEquilibria_def] at hx_eq
  exact nlTangentRemainder_le_of_hessian_bound hU hPU hF_smooth hB_neg hL0 hHess
    (isNLPricingNashEquilibrium_iff.mp hx_eq).1 hp

end SufficientHessianCondition

end Papers.arxiv_2601_18117
