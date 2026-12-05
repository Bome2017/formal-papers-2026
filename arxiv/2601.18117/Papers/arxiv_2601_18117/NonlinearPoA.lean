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
public import Papers.arxiv_2601_18117.ExactSpectralAndExamples

/-!
# Nonlinear Price of Anarchy and Tangent Comparison

Formalizes Sections 6.2–6.3 (`lem:nl-tangent` and `thm:nl-poa`) and Appendices F.2–F.3 of
`paper.tex` (`arXiv:2601.18117v2`, Chen–Jiang–Jasin):
- Joint concavity tangent inequality and revenue-gap comparison (`lem:nl-tangent`);
- Nonlinear Price of Anarchy guarantee `PoA(F, 𝒫) ≥ 4(1 - μ)/(2 - μ)^2` and spectral chain
  (`thm:nl-poa`, `eq:nl-poa-chain`).

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder Topology

namespace Papers.arxiv_2601_18117

section Helpers

private lemma hasDerivAt_line {ι : Type*} [Finite ι] (x Δ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • Δ) Δ t := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa using ((hasDerivAt_id t).smul_const Δ).const_add x

private lemma convex_line_mem_priceBox {ι : Type*} {pBar : ι → ℝ} {x p : ι → ℝ}
    (hx : x ∈ priceBox pBar) (hp : p ∈ priceBox pBar) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x + t • (p - x) ∈ priceBox pBar := by
  rw [show x + t • (p - x) = (1 - t) • x + t • p by module]
  exact convex_priceBox pBar hx hp (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma dotProduct_conj_transpose_mulVec {ι : Type*} [Fintype ι] (C M : Matrix ι ι ℝ)
    (v : ι → ℝ) : v ⬝ᵥ ((C * M * Cᵀ) *ᵥ v) = (Cᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Cᵀ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

private lemma dotProduct_mulVec_le_of_loewner {ι : Type*} [Fintype ι] {A C : Matrix ι ι ℝ}
    (hAC : A ≤ C) (x : ι → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (C *ᵥ x) := by
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using
    (Matrix.le_iff.mp hAC).dotProduct_mulVec_nonneg x

end Helpers

/-! ### Tangent Demand Inequality and Revenue Comparison (`lem:nl-tangent`) -/

section TangentComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Joint demand concavity (`coordHessian (F i) ≤ 0` on `priceBox pBar`) implies that `F i`
lies below its tangent hyperplane at every `x ∈ priceBox pBar`. -/
theorem nlDemand_le_tangent_of_hessian_nonpos {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U) {i : ι}
    (hFi : ContDiffOn ℝ 2 (F i) U)
    (hHess : ∀ q ∈ priceBox pBar, ConvexAnalysis.coordHessian (F i) q ≤ 0)
    {x p : ι → ℝ} (hx : x ∈ priceBox pBar) (hp : p ∈ priceBox pBar) :
    F i p - F i x - ∑ j, nlJacobian F x i j * (p j - x j) ≤ 0 := by
  set Δ := p - x; let φ : ℝ → ℝ := fun t ↦ F i (x + t • Δ)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • Δ ∈ priceBox pBar :=
    fun t ht ↦ convex_line_mem_priceBox hx hp ht
  have hline_cont : Continuous fun t : ℝ ↦ x + t • Δ := by fun_prop
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    hFi.continuousOn.comp hline_cont.continuousOn fun t ht ↦ hPU (hseg t ht)
  have hφ_d1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (fderiv ℝ (F i) (x + t • Δ) Δ) t :=
    fun t ht ↦ ((hFi.contDiffAt (hU.mem_nhds (hPU (hseg t ht)))).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x Δ t)
  have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) 1)) := fun t ht ↦
    (hφ_d1 t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hφ'_diff : DifferentiableOn ℝ (deriv φ) (interior (Set.Icc (0 : ℝ) 1)) := by
    intro t ht
    have hV : (fun s : ℝ ↦ x + s • Δ) ⁻¹' U ∈ 𝓝 t :=
      (hU.preimage hline_cont).mem_nhds (hPU (hseg t (interior_subset ht)))
    have hev : deriv φ =ᶠ[𝓝 t] fun s ↦ fderiv ℝ (F i) (x + s • Δ) Δ := by
      filter_upwards [hV] with s hs
      exact (((hFi.contDiffAt (hU.mem_nhds hs)).differentiableAt
        two_ne_zero).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line x Δ s)).deriv
    have hf2 : DifferentiableAt ℝ (fderiv ℝ (F i)) (x + t • Δ) :=
      ((hFi.contDiffAt (hU.mem_nhds (hPU (hseg t (interior_subset ht))))).fderiv_right
        le_rfl).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (F i) (x + s • Δ) Δ) t :=
      ((ContinuousLinearMap.apply ℝ ℝ Δ).differentiableAt.comp _
        (hf2.comp t (hasDerivAt_line x Δ t).differentiableAt))
    exact (hd2.congr_of_eventuallyEq hev).differentiableWithinAt
  have hφ_d2 : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv^[2] φ t ≤ 0 := fun t ht ↦ by
    have ht_box := hseg t (interior_subset ht)
    rw [secondDeriv_line_eq_coordHessian hU hFi (hPU ht_box)]
    have hpsd : (-ConvexAnalysis.coordHessian (F i) (x + t • Δ)).PosSemidef := by
      simpa only [Matrix.le_iff, zero_sub] using hHess _ ht_box
    simpa only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg] using
      hpsd.dotProduct_mulVec_nonneg Δ
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
    concaveOn_of_deriv2_nonpos (convex_Icc (0 : ℝ) 1) hφ_cont hφ_diff hφ'_diff hφ_d2
  have hsl := hconc.slope_le_of_hasDerivAt (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one (hφ_d1 0 (Set.left_mem_Icc.mpr zero_le_one))
  rw [slope_def_field, sub_zero, div_one] at hsl
  have h1 : x + (1 : ℝ) • Δ = p := by dsimp only [Δ]; module
  have h0 : x + (0 : ℝ) • Δ = x := by simp
  dsimp only [φ] at hsl; rw [h1, h0] at hsl
  simpa only [fderiv_eq_sum_nlJacobian, Δ, Pi.sub_apply, sub_nonpos] using hsl

/-- Under joint demand concavity on `priceBox pBar`, `nlTangentRemainder F x p ≤ 0`. -/
theorem nlTangentRemainder_nonpos {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hPU : priceBox pBar ⊆ U) (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hHess : ∀ q ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) q ≤ 0)
    {x p : ι → ℝ} (hx : x ∈ priceBox pBar) (hp : p ∈ priceBox pBar) :
    nlTangentRemainder F x p ≤ 0 := by
  rw [nlTangentRemainder_def]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (mem_priceBox_iff.mp hp i).1
    (nlDemand_le_tangent_of_hessian_nonpos hU hPU (hF_smooth i) (fun q hq ↦ hHess q hq i) hx hp)

/-- **Tangent-demand revenue comparison** (`lem:nl-tangent`): at any Nash equilibrium `x` and
feasible `p ∈ priceBox pBar`, `R(p) - R(x) ≤ (C(x)ᵀ x)ᵀ (p - x) - (p - x)ᵀ H(x) (p - x)`. -/
theorem lem_nl_tangent {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hPU : priceBox pBar ⊆ U) (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hHess : ∀ q ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) q ≤ 0)
    {x p : ι → ℝ} (hx_eq : IsNLPricingNashEquilibrium pBar F x) (hp : p ∈ priceBox pBar) :
    nlRevenue F p - nlRevenue F x ≤
      ((nlOffDiag F x)ᵀ *ᵥ x) ⬝ᵥ (p - x) - (p - x) ⬝ᵥ (nlPosH F x *ᵥ (p - x)) := by
  have hx := (isNLPricingNashEquilibrium_iff.mp hx_eq).1
  have hFd : ∀ i, DifferentiableAt ℝ (F i) x :=
    fun i ↦ ((hF_smooth i).contDiffAt (hU.mem_nhds (hPU hx))).differentiableAt two_ne_zero
  have hvi := nlMarginalRevenue_dot_sub_nonpos_of_eq hFd hx_eq p hp
  have hrem := nlTangentRemainder_nonpos hU hPU hF_smooth hHess hx hp
  linarith [nlRevenue_sub_eq F x p]

end TangentComparison

/-! ### Nonlinear Price of Anarchy Guarantee (`thm:nl-poa`) -/

section NonlinearPoAGuarantee

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Centralized-to-Nash revenue gap certificate** (`eq:nl-gap-certificate`):
`R* - R(x) ≤ (1 / 4) xᵀ C(x) H(x)⁻¹ C(x)ᵀ x` at any Nash equilibrium `x`. -/
theorem nlCentralOptimalRevenue_sub_le {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) {μ : ℝ} (hμ1 : μ < 1)
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0)
    {x : ι → ℝ} (hx_eq : IsNLPricingNashEquilibrium pBar F x) :
    nlCentralOptimalRevenue pBar F - nlRevenue F x ≤
      (1 / 4 : ℝ) * (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) := by
  have hx := (isNLPricingNashEquilibrium_iff.mp hx_eq).1
  have hpBar : ∀ i, 0 ≤ pBar i := fun i ↦ (mem_priceBox_iff.mp hx i).1.trans
    (mem_priceBox_iff.mp hx i).2
  have hFd_on : ∀ i, DifferentiableOn ℝ (F i) U :=
    fun i ↦ (hF_smooth i).differentiableOn two_ne_zero
  obtain ⟨pStar, hpStar, hpStar_max⟩ := (isCompact_priceBox pBar).exists_isMaxOn
    (nonempty_priceBox hpBar) (continuousOn_nlRevenue hPU hFd_on)
  have hRstar : nlCentralOptimalRevenue pBar F = nlRevenue F pStar :=
    le_antisymm (nlCentralOptimalRevenue_def pBar F ▸ csSup_le (Set.Nonempty.image _
      (nonempty_priceBox hpBar)) (by rintro _ ⟨q, hq, rfl⟩; exact hpStar_max hq))
      (nlRevenue_le_nlCentralOptimalRevenue hPU hFd_on hpStar)
  have htan := lem_nl_tangent hU hPU hF_smooth hHess hx_eq hpStar
  set H := nlPosH F x; set C := nlOffDiag F x; set e := Cᵀ *ᵥ x; set Δ := pStar - x
  have hH_pd : H.PosDef := nlPosH_posDef hB_neg hμ1 hDom hx
  let _ : Invertible H := hH_pd.isUnit.invertible
  have hH_symm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH_pd.isHermitian
  set u := Δ - (1 / 2 : ℝ) • (H⁻¹ *ᵥ e)
  have hu_nn : 0 ≤ u ⬝ᵥ (H *ᵥ u) := by
    simpa only [star_trivial] using hH_pd.posSemidef.dotProduct_mulVec_nonneg u
  have hHinv : H *ᵥ (H⁻¹ *ᵥ e) = e := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hsym1 : (H⁻¹ *ᵥ e) ⬝ᵥ (H *ᵥ Δ) = e ⬝ᵥ Δ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH_symm.eq, hHinv, dotProduct_comm]
  have hquad : u ⬝ᵥ (H *ᵥ u) =
      Δ ⬝ᵥ (H *ᵥ Δ) - e ⬝ᵥ Δ + (1 / 4 : ℝ) * ((H⁻¹ *ᵥ e) ⬝ᵥ e) := by
    dsimp only [u]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hHinv, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hsym1,
      dotProduct_comm Δ e, smul_eq_mul]
    ring
  have he_eq : (H⁻¹ *ᵥ e) ⬝ᵥ e = x ⬝ᵥ ((C * H⁻¹ * Cᵀ) *ᵥ x) := by
    rw [dotProduct_comm, dotProduct_conj_transpose_mulVec]
  rw [hRstar]; linarith

/-- **Nonlinear Price of Anarchy theorem** (`thm:nl-poa`, `eq:nl-poa-chain`): every Nash
equilibrium `x` has `R(x) > 0`, satisfies the gap certificate, and satisfies the spectral
Price-of-Anarchy inequality chain down to `4(1 - μ)/(2 - μ)^2`. -/
theorem thm_nl_poa [Nonempty ι] {pBar : ι → ℝ} (hpBar : ∀ i, 0 < pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hF_nonneg : ∀ p ∈ priceBox pBar, ∀ i, 0 ≤ F i p)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) {μ : ℝ} (hμ1 : μ < 1)
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0)
    {x : ι → ℝ} (hx_eq : IsNLPricingNashEquilibrium pBar F x) :
    0 < nlRevenue F x ∧
      nlCentralOptimalRevenue pBar F - nlRevenue F x ≤
        (1 / 4 : ℝ) * (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) ∧
      poaBoundFun μ ≤ poaBoundFun (nlSpectralInteractionParam F x) ∧
      poaBoundFun (nlSpectralInteractionParam F x) ≤
        4 / (4 + (isHermitian_externalityMatrix (nlJacobian F x)).maxEigenvalue) ∧
      4 / (4 + (isHermitian_externalityMatrix (nlJacobian F x)).maxEigenvalue) ≤
        (1 + (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) /
          (4 * nlRevenue F x))⁻¹ ∧
      (1 + (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) /
          (4 * nlRevenue F x))⁻¹ ≤
        nlRevenue F x / nlCentralOptimalRevenue pBar F := by
  have hx := (isNLPricingNashEquilibrium_iff.mp hx_eq).1
  set B := nlJacobian F x
  have hBx := hB_neg x hx; have hDx := hDom x hx
  have hμ0 : 0 ≤ μ := nonneg_of_twoSided_diagDom hBx hDx
  have hμs1 := (spectralInteractionParam_nonneg_and_lt_one hBx hμ1 hDx).2.2.2
  have hspec := poaBoundFun_spectral_le_minPriceOfAnarchy hBx hμ1 hDx
  have hmin_eq := (minPriceOfAnarchy_eq_externality_maxEigenvalue hBx hμ1 hDx).1
  set hQ := isHermitian_externalityMatrix B
  have hQ_psd := externalityMatrix_posSemidef hBx hμ1 hDx
  have hQ_eig_nn : 0 ≤ hQ.maxEigenvalue :=
    (hQ.posSemidef_iff_minEigenvalue_nonneg.mp hQ_psd).trans hQ.minEigenvalue_le_maxEigenvalue
  have h4_eq : (1 + (1 / 4 : ℝ) * hQ.maxEigenvalue)⁻¹ = 4 / (4 + hQ.maxEigenvalue) := by
    have h4 : 4 + hQ.maxEigenvalue ≠ 0 := by linarith
    field_simp
  have hgap := nlCentralOptimalRevenue_sub_le hU hPU hF_smooth hB_neg hμ1 hDom hHess hx_eq
  have hFd_on : ∀ i, DifferentiableOn ℝ (F i) U :=
    fun i ↦ (hF_smooth i).differentiableOn two_ne_zero
  have hFd_x : ∀ i, DifferentiableAt ℝ (F i) x :=
    fun i ↦ ((hF_smooth i).contDiffAt (hU.mem_nhds (hPU hx))).differentiableAt two_ne_zero
  have hR_en : x ⬝ᵥ (ownPriceDiag B *ᵥ x) ≤ nlRevenue F x :=
    nlOwnPriceDiag_def F x ▸ nlRevenue_ge_ownPriceDiag_of_eq hFd_x hx_eq
  set z := CFC.sqrt (ownPriceDiag B) *ᵥ x
  have hS_symm : (CFC.sqrt (ownPriceDiag B)).IsSymm := by
    rw [sqrt_ownPriceDiag_eq_diagonal hBx]; exact Matrix.isSymm_diagonal _
  have hzz_eq : z ⬝ᵥ z = x ⬝ᵥ (ownPriceDiag B *ᵥ x) := by
    symm
    rw [← CFC.sqrt_mul_sqrt_self (ownPriceDiag B) (ownPriceDiag_posDef hBx).posSemidef.nonneg,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm.eq]
  have hcong : x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x) =
      z ⬝ᵥ (externalityMatrix B *ᵥ z) := by
    have hc := dotProduct_conj_transpose_mulVec (CFC.sqrt (ownPriceDiag B)) (externalityMatrix B) x
    rw [hS_symm.eq] at hc
    rw [nlOffDiag_def, nlPosH_def, show nlJacobian F x = B from rfl,
      offDiagPart_conj_demandPosH_inv_eq_externalityMatrix hBx hμs1, hc]
  have hQz_nn : 0 ≤ z ⬝ᵥ (externalityMatrix B *ᵥ z) := by
    simpa only [star_trivial] using hQ_psd.dotProduct_mulVec_nonneg z
  have hR_star_pos : 0 < nlCentralOptimalRevenue pBar F :=
    nlCentralOptimalRevenue_pos hpBar hU hPU hFd_on hF_nonneg hB_neg
  have hbound_μ : x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x) ≤
      (μ ^ 2 / (1 - μ)) * (x ⬝ᵥ (ownPriceDiag B *ᵥ x)) := by
    simpa only [nlOffDiag_def, nlPosH_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      dotProduct_mulVec_le_of_loewner (interaction_norm_bounds hBx hμ0 hμ1 hDx).2 x
  have hRx_pos : 0 < nlRevenue F x := by
    have hD_nn : 0 ≤ x ⬝ᵥ (ownPriceDiag B *ᵥ x) := by
      simpa only [star_trivial] using
        (ownPriceDiag_posDef hBx).posSemidef.dotProduct_mulVec_nonneg x
    have hcoeff : 0 ≤ μ ^ 2 / (1 - μ) := div_nonneg (sq_nonneg _) (sub_pos.mpr hμ1).le
    have h1 : nlCentralOptimalRevenue pBar F ≤
        (1 + (1 / 4 : ℝ) * (μ ^ 2 / (1 - μ))) * nlRevenue F x := by nlinarith
    have hcoeff_pos : 0 < 1 + (1 / 4 : ℝ) * (μ ^ 2 / (1 - μ)) := by linarith
    exact pos_of_mul_pos_right (hR_star_pos.trans_le h1) hcoeff_pos.le
  have hQz_le : z ⬝ᵥ (externalityMatrix B *ᵥ z) ≤ hQ.maxEigenvalue * nlRevenue F x := by
    have hray := hQ.dotProduct_le_maxEigenvalue_mul z; rw [hzz_eq] at hray
    exact hray.trans (mul_le_mul_of_nonneg_left hR_en hQ_eig_nn)
  have hden_pos : 0 < 1 + (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) /
      (4 * nlRevenue F x) := by
    have hnn : 0 ≤ x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x) := by
      rw [hcong]; exact hQz_nn
    positivity
  have hchain3 : 4 / (4 + hQ.maxEigenvalue) ≤
      (1 + (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) /
        (4 * nlRevenue F x))⁻¹ := by
    rw [← h4_eq]
    have hdiv_le : (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) /
        (4 * nlRevenue F x) ≤ (1 / 4 : ℝ) * hQ.maxEigenvalue := by
      rw [hcong, div_le_iff₀ (by positivity)]; linarith
    exact inv_anti₀ hden_pos (by linarith)
  have hchain4 : (1 + (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) /
      (4 * nlRevenue F x))⁻¹ ≤ nlRevenue F x / nlCentralOptimalRevenue pBar F := by
    have hmul : nlCentralOptimalRevenue pBar F ≤ nlRevenue F x *
        (1 + (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) /
          (4 * nlRevenue F x)) := by
      have hne : nlRevenue F x ≠ 0 := hRx_pos.ne'
      calc nlCentralOptimalRevenue pBar F
          ≤ nlRevenue F x + (1 / 4 : ℝ) *
              (x ⬝ᵥ ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) := by linarith
        _ = nlRevenue F x * (1 + (x ⬝ᵥ
              ((nlOffDiag F x * (nlPosH F x)⁻¹ * (nlOffDiag F x)ᵀ) *ᵥ x)) /
                (4 * nlRevenue F x)) := by field_simp [hne]
    rw [← one_div, div_le_div_iff₀ hden_pos hR_star_pos]; linarith
  refine ⟨hRx_pos, hgap, ?_, ?_, hchain3, hchain4⟩
  · simpa only [nlSpectralInteractionParam_def] using hspec.1
  · simpa only [nlSpectralInteractionParam_def, hmin_eq, h4_eq] using hspec.2

/-- **Nonlinear Price of Anarchy lower bound** (`thm:nl-poa`):
`4(1 - μ)/(2 - μ)^2 ≤ nlPriceOfAnarchy pBar F`. -/
theorem nl_poa_ge_poaBoundFun [Nonempty ι] {pBar : ι → ℝ} (hpBar : ∀ i, 0 < pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hF_nonneg : ∀ p ∈ priceBox pBar, ∀ i, 0 ≤ F i p)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) {μ : ℝ} (hμ1 : μ < 1)
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0) :
    poaBoundFun μ ≤ nlPriceOfAnarchy pBar F := by
  obtain ⟨x₀, _, hx₀_eq⟩ := exists_isNLPricingNashEquilibrium
    (fun i ↦ (hpBar i).le) hU hPU hF_smooth hB_neg hHess
  rw [nlPriceOfAnarchy_def, nlNashEquilibria_def]
  refine le_csInf ⟨_, Set.mem_image_of_mem _ hx₀_eq⟩ ?_
  rintro _ ⟨x, hx_eq, rfl⟩
  obtain ⟨_, _, h1, h2, h3, h4⟩ :=
    thm_nl_poa hpBar hU hPU hF_smooth hF_nonneg hB_neg hμ1 hDom hHess hx_eq
  exact h1.trans (h2.trans (h3.trans h4))

end NonlinearPoAGuarantee

end Papers.arxiv_2601_18117
