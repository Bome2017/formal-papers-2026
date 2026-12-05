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

public import Papers.arxiv_2601_18117.NonlinearDefs
public import Papers.arxiv_2601_18117.CentralizedAndNash

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Algebra.Monoid
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Nonlinear Demand Equilibrium and Revenue Concavity

Formalizes Section 6.1 and Appendix F.1 (`prop:nl-equilibrium`) of
`paper.tex` (`arXiv:2601.18117v2`, Chen–Jiang–Jasin):
box geometry, Jacobian/Hessian calculus, pointwise Loewner bounds and positivity for `nlPosH`,
strict concavity and unique centralized optimality with `R* > 0`, own-revenue concavity,
best-response continuity and Brouwer Nash equilibrium existence, VI characterization,
energy bound `R(x) ≥ xᵀ D(x) x`, and interior marginal-revenue vanishing.

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder Topology

namespace Papers.arxiv_2601_18117

/-! ### Price Box Geometry, Jacobian Calculus, and `nlPosH` Bounds -/

section BoxAndCalculus

variable {ι : Type*}

/-- The price box `priceBox pBar = ∏_i [0, p̄_i]` is compact. -/
theorem isCompact_priceBox (pBar : ι → ℝ) : IsCompact (priceBox pBar) :=
  priceBox_def pBar ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The price box `priceBox pBar` is convex. -/
theorem convex_priceBox (pBar : ι → ℝ) : Convex ℝ (priceBox pBar) :=
  priceBox_def pBar ▸ convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) _

/-- Zero belongs to `priceBox pBar` whenever all upper bounds satisfy `0 ≤ pBar i`. -/
theorem zero_mem_priceBox {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i) :
    (0 : ι → ℝ) ∈ priceBox pBar := mem_priceBox_iff.mpr fun i ↦ ⟨le_rfl, hpBar i⟩

/-- The price box `priceBox pBar` is nonempty whenever `∀ i, 0 ≤ pBar i`. -/
theorem nonempty_priceBox {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i) :
    (priceBox pBar).Nonempty := ⟨0, zero_mem_priceBox hpBar⟩

/-- When all diagonal Jacobian entries at `p` are negative, `nlOwnPriceDiag F p` is pos. def. -/
theorem nlOwnPriceDiag_posDef [DecidableEq ι] {F : ι → (ι → ℝ) → ℝ} {p : ι → ℝ}
    (hB_neg : ∀ i, nlJacobian F p i i < 0) : (nlOwnPriceDiag F p).PosDef := by
  rw [nlOwnPriceDiag_def, ownPriceDiag_def, Matrix.posDef_diagonal_iff]
  exact fun i ↦ neg_pos.mpr (hB_neg i)

private lemma pi_eq_sum_single [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

private lemma hasDerivAt_line [Finite ι] (x Δ : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • Δ) Δ t := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa using ((hasDerivAt_id t).smul_const Δ).const_add x

section FiniteCalc

variable [Fintype ι] [DecidableEq ι]

/-- Coordinate sum formula for the Fréchet derivative of `F i` via `nlJacobian`. -/
theorem fderiv_eq_sum_nlJacobian (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) (i : ι) (v : ι → ℝ) :
    fderiv ℝ (F i) p v = ∑ j, nlJacobian F p i j * v j := by
  conv_lhs => rw [pi_eq_sum_single v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, nlJacobian_apply, mul_comm]

/-- Matrix-vector formula `fderiv ℝ (F i) p v = (nlJacobian F p *ᵥ v) i`. -/
theorem fderiv_eq_nlJacobian_mulVec (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) (i : ι) (v : ι → ℝ) :
    fderiv ℝ (F i) p v = (nlJacobian F p *ᵥ v) i := by rw [fderiv_eq_sum_nlJacobian F p i v]; rfl

/-- Pointwise Loewner bounds `(1 - μ) D(p) ≤ H(p) ≤ (1 + μ) D(p)` on `priceBox pBar`. -/
theorem nlPosH_loewner_bounds {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {μ : ℝ}
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0)
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    {p : ι → ℝ} (hp : p ∈ priceBox pBar) :
    (1 - μ) • nlOwnPriceDiag F p ≤ nlPosH F p ∧ nlPosH F p ≤ (1 + μ) • nlOwnPriceDiag F p := by
  simpa only [nlOwnPriceDiag_def, nlPosH_def, demandPosH_def] using
    neg_symmPart_loewner_bounds (hB_neg p hp) (hDom p hp)

/-- Pointwise positive definiteness of `nlPosH F p` on `priceBox pBar` under `μ < 1`. -/
theorem nlPosH_posDef {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {μ : ℝ}
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) (hμ1 : μ < 1)
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    {p : ι → ℝ} (hp : p ∈ priceBox pBar) : (nlPosH F p).PosDef := by
  simpa only [nlPosH_def, demandPosH_def] using neg_symmPart_posDef (hB_neg p hp) hμ1 (hDom p hp)

end FiniteCalc

section HessianCalculus

private lemma coordHessian_entry_eq_sndFDeriv [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {p : ι → ℝ} (hf2 : DifferentiableAt ℝ (fderiv ℝ f) p) (i j : ι) :
    ConvexAnalysis.coordHessian f p i j =
      fderiv ℝ (fderiv ℝ f) p (Pi.single i 1) (Pi.single j 1) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have ha := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp p hf2.hasFDerivAt
  rw [ConvexAnalysis.coordHessian_apply]
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ f) p
    (Pi.single i 1) = _
  rw [ha.fderiv]; rfl

variable [Fintype ι] [DecidableEq ι]

/-- Symmetry of the coordinate Hessian `ConvexAnalysis.coordHessian f p` for a `C^2` function. -/
theorem coordHessian_isSymm_of_contDiffAt {f : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f p) : (ConvexAnalysis.coordHessian f p).IsSymm := by
  have hf2 := (hf.fderiv_right le_rfl).differentiableAt one_ne_zero; ext i j
  rw [Matrix.transpose_apply, coordHessian_entry_eq_sndFDeriv hf2 j i,
    coordHessian_entry_eq_sndFDeriv hf2 i j]
  exact hf.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single i 1)

private lemma coordHessian_quadForm_eq_sndFDeriv {f : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) p) (v : ι → ℝ) :
    v ⬝ᵥ (ConvexAnalysis.coordHessian f p *ᵥ v) = fderiv ℝ (fderiv ℝ f) p v v := by
  let B := fderiv ℝ (fderiv ℝ f) p; have hv := pi_eq_sum_single v
  have hB : B v v = ∑ i : ι, ∑ j : ι, v i * (B (Pi.single i 1) (Pi.single j 1) * v j) :=
    calc B v v = B (∑ i, v i • Pi.single i 1) (∑ j, v j • Pi.single j 1) := by
          conv_lhs => rw [hv]
      _ = ∑ j, v j * ∑ i, v i * B (Pi.single i 1) (Pi.single j 1) := by simp [map_sum, smul_eq_mul]
      _ = _ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hB]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum,
    coordHessian_entry_eq_sndFDeriv hf2]; rfl

private lemma hasDerivAt_fderiv_line_apply {f : (ι → ℝ) → ℝ} {x Δ : ι → ℝ} {t : ℝ}
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) (x + t • Δ)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • Δ) Δ)
      (Δ ⬝ᵥ (ConvexAnalysis.coordHessian f (x + t • Δ) *ᵥ Δ)) t := by
  rw [coordHessian_quadForm_eq_sndFDeriv hf2 Δ]
  exact (ContinuousLinearMap.apply ℝ ℝ Δ).hasFDerivAt.comp_hasDerivAt t
    (hf2.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x Δ t))

/-- Second derivative along `t ↦ f (x + t • Δ)` equals `Δ ⬝ᵥ (coordHessian f (x + t • Δ) *ᵥ Δ)`.
-/
theorem secondDeriv_line_eq_coordHessian {U : Set (ι → ℝ)} (hU : IsOpen U)
    {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f U) {x Δ : ι → ℝ} {t : ℝ} (ht : x + t • Δ ∈ U) :
    deriv^[2] (fun s : ℝ ↦ f (x + s • Δ)) t =
      Δ ⬝ᵥ (ConvexAnalysis.coordHessian f (x + t • Δ) *ᵥ Δ) := by
  have hev : deriv (fun s : ℝ ↦ f (x + s • Δ)) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ f (x + s • Δ) Δ := by
    filter_upwards [(hU.preimage (by fun_prop : Continuous fun s : ℝ ↦ x + s • Δ)).mem_nhds ht]
      with s hs
    exact (((hf.contDiffAt (hU.mem_nhds hs)).differentiableAt two_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt s (hasDerivAt_line x Δ s)).deriv
  change deriv (deriv (fun s : ℝ ↦ f (x + s • Δ))) t = _; rw [hev.deriv_eq]
  exact (hasDerivAt_fderiv_line_apply
    ((hf.contDiffAt (hU.mem_nhds ht)).fderiv_right le_rfl |>.differentiableAt one_ne_zero)).deriv

end HessianCalculus

end BoxAndCalculus

/-! ### Centralized Revenue Strict Concavity, Uniqueness, and Positivity -/

section CentralizedRevenue

variable {ι : Type*} [Fintype ι]

/-- Continuity of `nlRevenue F` on `priceBox pBar`. -/
theorem continuousOn_nlRevenue {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hPU : priceBox pBar ⊆ U) (hF_diff : ∀ i, DifferentiableOn ℝ (F i) U) :
    ContinuousOn (nlRevenue F) (priceBox pBar) := by
  rw [show nlRevenue F = fun p ↦ ∑ i, p i * F i p from funext fun p ↦ nlRevenue_def F p]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).continuousOn.mul ((hF_diff i).continuousOn.mono hPU)

/-- The image of `priceBox pBar` under `nlRevenue F` is bounded above. -/
theorem bddAbove_nlRevenue_priceBox {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}
    (hPU : priceBox pBar ⊆ U) (hF_diff : ∀ i, DifferentiableOn ℝ (F i) U) :
    BddAbove (nlRevenue F '' priceBox pBar) :=
  ((isCompact_priceBox pBar).image_of_continuousOn (continuousOn_nlRevenue hPU hF_diff)).bddAbove

/-- Any feasible price vector has revenue at most `nlCentralOptimalRevenue pBar F`. -/
theorem nlRevenue_le_nlCentralOptimalRevenue {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hPU : priceBox pBar ⊆ U) (hF_diff : ∀ i, DifferentiableOn ℝ (F i) U)
    {p : ι → ℝ} (hp : p ∈ priceBox pBar) : nlRevenue F p ≤ nlCentralOptimalRevenue pBar F :=
  nlCentralOptimalRevenue_def pBar F ▸
    le_csSup (bddAbove_nlRevenue_priceBox hPU hF_diff) (Set.mem_image_of_mem _ hp)

section CentralizedDecidable

variable [DecidableEq ι]

/-- Directional second derivative upper bound for centralized nonlinear revenue along a line segment
inside `priceBox pBar` (`prop:nl-equilibrium`, Appendix F.1). -/
theorem nlRevenue_secondDeriv_line_le {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0)
    {μ : ℝ} (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0)
    {x Δ : ι → ℝ} {t : ℝ} (ht : x + t • Δ ∈ priceBox pBar) :
    deriv^[2] (fun s ↦ nlRevenue F (x + s • Δ)) t ≤
      -2 * (1 - μ) * (Δ ⬝ᵥ (nlOwnPriceDiag F (x + t • Δ) *ᵥ Δ)) := by
  let g : ℝ → ℝ := fun s ↦
    ∑ i, (Δ i * F i (x + s • Δ) + (x i + s * Δ i) * fderiv ℝ (F i) (x + s • Δ) Δ)
  have hu (i : ι) (s : ℝ) : HasDerivAt (fun r : ℝ ↦ x i + r * Δ i) (Δ i) s := by
    simpa using ((hasDerivAt_id s).mul_const (Δ i)).const_add (x i)
  have hev : deriv (fun s ↦ nlRevenue F (x + s • Δ)) =ᶠ[𝓝 t] g := by
    filter_upwards [(hU.preimage (by fun_prop : Continuous fun s : ℝ ↦ x + s • Δ)).mem_nhds
      (hPU ht)] with s hs
    rw [show (fun r ↦ nlRevenue F (x + r • Δ)) = fun r ↦ ∑ i, (x i + r * Δ i) * F i (x + r • Δ)
      from funext fun r ↦ by simp [nlRevenue_def]]
    exact (HasDerivAt.fun_sum fun i _ ↦ (hu i s).fun_mul (((hF_smooth i).contDiffAt
      (hU.mem_nhds hs)).differentiableAt two_ne_zero |>.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_line x Δ s))).deriv
  have hd2 : HasDerivAt g (∑ i, (2 * Δ i * fderiv ℝ (F i) (x + t • Δ) Δ +
      (x i + t * Δ i) * (Δ ⬝ᵥ (ConvexAnalysis.coordHessian (F i) (x + t • Δ) *ᵥ Δ)))) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      have hct := (hF_smooth i).contDiffAt (hU.mem_nhds (hPU ht))
      exact ((((hct.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_line x Δ t)).const_mul (Δ i)).fun_add ((hu i t).fun_mul
        (hasDerivAt_fderiv_line_apply ((hct.fderiv_right le_rfl).differentiableAt
          one_ne_zero)))).congr_deriv (by ring)
  change deriv (deriv (fun s ↦ nlRevenue F (x + s • Δ))) t ≤ _
  rw [hev.deriv_eq, hd2.deriv]; set p := x + t • Δ
  have hjac : ∑ i, 2 * Δ i * fderiv ℝ (F i) p Δ = 2 * (Δ ⬝ᵥ (nlJacobian F p *ᵥ Δ)) := by
    simp_rw [fderiv_eq_nlJacobian_mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hhess : ∑ i, p i * (Δ ⬝ᵥ (ConvexAnalysis.coordHessian (F i) p *ᵥ Δ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (mem_priceBox_iff.mp ht i).1 <| by
      have hpsd : (-ConvexAnalysis.coordHessian (F i) p).PosSemidef := by
        simpa only [Matrix.le_iff, zero_sub] using hHess p ht i
      simpa only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_nonneg] using
        hpsd.dotProduct_mulVec_nonneg Δ
  have hlo : (1 - μ) * (Δ ⬝ᵥ (nlOwnPriceDiag F p *ᵥ Δ)) ≤ Δ ⬝ᵥ (nlPosH F p *ᵥ Δ) := by
    have hm := (nlPosH_loewner_bounds hB_neg hDom ht).1; rw [Matrix.le_iff] at hm
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using hm.dotProduct_mulVec_nonneg Δ
  have hHeq : Δ ⬝ᵥ (nlJacobian F p *ᵥ Δ) = -(Δ ⬝ᵥ (nlPosH F p *ᵥ Δ)) := by
    rw [nlPosH_def, demandPosH_def, Matrix.neg_mulVec, dotProduct_neg, dotProduct_symmPart_mulVec,
      neg_neg]
  simp_rw [show ∀ i, x i + t * Δ i = p i from fun _ ↦ rfl]
  rw [Finset.sum_add_distrib, hjac, hHeq]; linarith

/-- Strict negativity of the second derivative of `nlRevenue` along any nonzero segment. -/
theorem nlRevenue_secondDeriv_line_neg {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) {μ : ℝ} (hμ1 : μ < 1)
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0)
    {x Δ : ι → ℝ} {t : ℝ} (ht : x + t • Δ ∈ priceBox pBar) (hΔ : Δ ≠ 0) :
    deriv^[2] (fun s ↦ nlRevenue F (x + s • Δ)) t < 0 := by
  have hle := nlRevenue_secondDeriv_line_le hU hPU hF_smooth hB_neg hDom hHess ht
  have hD : 0 < Δ ⬝ᵥ (nlOwnPriceDiag F (x + t • Δ) *ᵥ Δ) := by
    simpa only [star_trivial] using (nlOwnPriceDiag_posDef (hB_neg _ ht)).dotProduct_mulVec_pos hΔ
  nlinarith [sub_pos.mpr hμ1]

/-- **Strict concavity of centralized nonlinear revenue** (`prop:nl-equilibrium` part 1). -/
theorem nlRevenue_strictConcaveOn {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) {μ : ℝ} (hμ1 : μ < 1)
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0) :
    StrictConcaveOn ℝ (priceBox pBar) (nlRevenue F) := by
  refine ⟨convex_priceBox pBar, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  set Δ := y - x; have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hxy.symm
  let φ : ℝ → ℝ := fun t ↦ nlRevenue F (x + t • Δ)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • Δ ∈ priceBox pBar := fun t ht ↦ by
    rw [show x + t • Δ = (1 - t) • x + t • y by simp only [Δ]; module]
    exact convex_priceBox pBar hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_nlRevenue hPU fun i ↦ (hF_smooth i).differentiableOn (by norm_num)).comp
      (by fun_prop : Continuous fun t : ℝ ↦ x + t • Δ).continuousOn hseg
  have hφ_conc := strictConcaveOn_of_deriv2_neg' (convex_Icc 0 1) hφ_cont fun t ht ↦
    nlRevenue_secondDeriv_line_neg hU hPU hF_smooth hB_neg hμ1 hDom hHess (hseg t ht) hΔ
  have ha1 : a • x + b • y = x + (a • (0 : ℝ) + b • 1) • Δ := by
    have : a = 1 - b := by linarith
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Δ, this]; module
  simpa only [φ, smul_eq_mul, show φ 0 = nlRevenue F x by simp [φ],
    show φ 1 = nlRevenue F y by simp [φ, Δ], ha1] using hφ_conc.2
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_ne_one ha hb hab

/-- **Existence and uniqueness of the centralized revenue maximizer** (`prop:nl-equilibrium` 1). -/
theorem nlRevenue_existsUnique_maxOn {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) {μ : ℝ} (hμ1 : μ < 1)
    (hDom : ∀ p ∈ priceBox pBar, ∀ i, max (∑ j ∈ Finset.univ.erase i, |nlJacobian F p i j|)
      (∑ j ∈ Finset.univ.erase i, |nlJacobian F p j i|) ≤ μ * |nlJacobian F p i i|)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0) :
    ∃! pStar ∈ priceBox pBar, IsMaxOn (nlRevenue F) (priceBox pBar) pStar := by
  obtain ⟨pStar, hpStar, hmax⟩ := (isCompact_priceBox pBar).exists_isMaxOn (nonempty_priceBox hpBar)
    (continuousOn_nlRevenue hPU fun i ↦ (hF_smooth i).differentiableOn (by norm_num))
  have hconc := nlRevenue_strictConcaveOn hU hPU hF_smooth hB_neg hμ1 hDom hHess
  exact ⟨pStar, ⟨hpStar, hmax⟩, fun q ⟨hq, hqmax⟩ ↦ hconc.eq_of_isMaxOn hqmax hmax hq hpStar⟩

/-- **Positivity of centralized optimal revenue** `R* > 0`. -/
theorem nlCentralOptimalRevenue_pos [Nonempty ι] {pBar : ι → ℝ} (hpBar : ∀ i, 0 < pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_diff : ∀ i, DifferentiableOn ℝ (F i) U)
    (hF_nonneg : ∀ p ∈ priceBox pBar, ∀ i, 0 ≤ F i p)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0) :
    0 < nlCentralOptimalRevenue pBar F := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let q : ι → ℝ := Pi.single i₀ (pBar i₀ / 2)
  have hseg : ∀ t ∈ Set.Icc (pBar i₀ / 2) (pBar i₀), Pi.single i₀ t ∈ priceBox pBar :=
    fun t ht ↦ mem_priceBox_iff.mpr fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp only [Pi.single_eq_same]; exact ⟨by linarith [hpBar j, ht.1], ht.2⟩
      · simp only [Pi.single_eq_of_ne hj]; exact ⟨le_rfl, (hpBar j).le⟩
  have hq_mem : q ∈ priceBox pBar := hseg (pBar i₀ / 2) ⟨le_rfl, by linarith [hpBar i₀]⟩
  let ψ : ℝ → ℝ := fun t ↦ F i₀ (Pi.single i₀ t)
  have hsingle : (fun s : ℝ ↦ (Pi.single i₀ s : ι → ℝ)) = fun s ↦ 0 + s • Pi.single i₀ 1 :=
    funext fun s ↦ funext fun j ↦ by by_cases hj : j = i₀ <;> simp [hj]
  have hψ_d : ∀ t ∈ Set.Icc (pBar i₀ / 2) (pBar i₀),
      HasDerivAt ψ (nlJacobian F (Pi.single i₀ t) i₀ i₀) t := fun t ht ↦ by
    have hpt := hPU (hseg t ht)
    have hl : HasDerivAt (fun s : ℝ ↦ (Pi.single i₀ s : ι → ℝ)) (Pi.single i₀ 1) t := by
      rw [hsingle]; exact hasDerivAt_line 0 (Pi.single i₀ 1) t
    simpa only [ψ, Function.comp_def, nlJacobian_apply] using
      ((hF_diff i₀ _ hpt).differentiableAt (hU.mem_nhds hpt)).hasFDerivAt.comp_hasDerivAt t hl
  have hlt : pBar i₀ / 2 < pBar i₀ := by linarith [hpBar i₀]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ
    (fun t ↦ nlJacobian F (Pi.single i₀ t) i₀ i₀) hlt
    (fun t ht ↦ (hψ_d t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ hψ_d t (Set.Ioo_subset_Icc_self ht)
  have hdiff : (ψ (pBar i₀) - ψ (pBar i₀ / 2)) / (pBar i₀ - pBar i₀ / 2) < 0 :=
    hc_eq ▸ hB_neg _ (hseg c (Set.Ioo_subset_Icc_self hc_mem)) i₀
  have hnum := ((div_neg_iff.mp hdiff).resolve_left fun h ↦ (sub_pos.mpr hlt).not_gt h.2).1
  have hFr := hF_nonneg _ (hseg (pBar i₀) ⟨by linarith [hpBar i₀], le_rfl⟩) i₀
  change F i₀ (Pi.single i₀ (pBar i₀)) - F i₀ q < 0 at hnum
  have hrev_q : nlRevenue F q = (pBar i₀ / 2) * F i₀ q := by
    rw [nlRevenue_def, Finset.sum_eq_single i₀] <;> simp +contextual [q]
  exact (hrev_q ▸ mul_pos (half_pos (hpBar i₀)) (by linarith)).trans_le
    (nlRevenue_le_nlCentralOptimalRevenue hPU hF_diff hq_mem)

end CentralizedDecidable

end CentralizedRevenue

/-! ### Own-Revenue Concavity, Best-Response Continuity, and Nash Equilibrium -/

section NonlinearNash

variable {ι : Type*} [DecidableEq ι]

/-- Joint demand concavity (`b_{ii} < 0` and `coordHessian (F i) p ≤ 0`) implies the own-revenue
concavity condition `2 b_{ii}(p) + p_i ∂_i b_{ii}(p) < 0` (`eq:nl-own-revenue-concavity`). -/
theorem ownRevenueConcavity_of_nlConcavity {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0) :
    ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0 := by
  intro p hp i
  have hpsd : (-ConvexAnalysis.coordHessian (F i) p).PosSemidef := by
    simpa only [Matrix.le_iff, zero_sub] using hHess p hp i
  have hdiag : ConvexAnalysis.coordHessian (F i) p i i ≤ 0 := by
    simpa only [Matrix.neg_apply, neg_nonneg] using hpsd.diag_nonneg (i := i)
  rw [show fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) =
    ConvexAnalysis.coordHessian (F i) p i i from by
    rw [show (fun q ↦ nlJacobian F q i i) = fun q ↦ fderiv ℝ (F i) q (Pi.single i 1) from
      funext fun q ↦ nlJacobian_apply F q i i, ConvexAnalysis.coordHessian_apply]]
  nlinarith [hB_neg p hp i, mul_nonpos_of_nonneg_of_nonpos (mem_priceBox_iff.mp hp i).1 hdiag]

private lemma update_mem_priceBox {pBar p : ι → ℝ} (hp : p ∈ priceBox pBar) {i : ι} {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (pBar i)) : Function.update p i q ∈ priceBox pBar :=
  mem_priceBox_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Function.update_self, Set.mem_Icc] using hq
    · simpa only [Function.update_of_ne hj] using mem_priceBox_iff.mp hp j

private lemma hasDerivAt_update [Finite ι] (p : ι → ℝ) (i : ι) (q : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Function.update p i r) (Pi.single i (1 : ℝ)) q := by
  rw [show (fun r : ℝ ↦ Function.update p i r) =
    fun r : ℝ ↦ Function.update p i 0 + r • Pi.single i (1 : ℝ) from
    funext fun r ↦ funext fun j ↦ by by_cases hj : j = i <;> simp [hj]]
  exact hasDerivAt_line (Function.update p i 0) (Pi.single i 1) q

private lemma continuousOn_nlPricingPayoff_prod {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hPU : priceBox pBar ⊆ U) (hF_cont : ∀ i, ContinuousOn (F i) U) (i : ι) :
    ContinuousOn (fun x : (ι → ℝ) × ℝ ↦ nlPricingPayoff F i (Function.update x.1 i x.2))
      (priceBox pBar ×ˢ Set.Icc (0 : ℝ) (pBar i)) := by
  have hupd : Continuous (fun x : (ι → ℝ) × ℝ ↦ Function.update x.1 i x.2) := by fun_prop
  rw [show (fun x : (ι → ℝ) × ℝ ↦ nlPricingPayoff F i (Function.update x.1 i x.2)) =
    fun x ↦ x.2 * F i (Function.update x.1 i x.2) from
    funext fun x ↦ by rw [nlPricingPayoff_def, Function.update_self]]
  exact continuous_snd.continuousOn.mul ((hF_cont i).comp hupd.continuousOn
    fun _ hx ↦ hPU (update_mem_priceBox hx.1 hx.2))

/-- First derivative of a player's unilateral payoff slice equals marginal revenue. -/
theorem hasDerivAt_nlPricingPayoff_update [Finite ι] {F : ι → (ι → ℝ) → ℝ} {p : ι → ℝ}
    {i : ι} {q : ℝ} (hf : DifferentiableAt ℝ (F i) (Function.update p i q)) :
    HasDerivAt (fun r ↦ nlPricingPayoff F i (Function.update p i r))
      (nlMarginalRevenue F (Function.update p i q) i) q := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hF_d : HasDerivAt (fun r ↦ F i (Function.update p i r))
      (nlJacobian F (Function.update p i q) i i) q := by
    simpa only [Function.comp_def, nlJacobian_apply] using
      hf.hasFDerivAt.comp_hasDerivAt q (hasDerivAt_update p i q)
  rw [show (fun r ↦ nlPricingPayoff F i (Function.update p i r)) =
    fun r ↦ r * F i (Function.update p i r) from
    funext fun r ↦ by rw [nlPricingPayoff_def, Function.update_self]]
  simpa only [id_eq, one_mul, nlMarginalRevenue_def, Function.update_self] using
    (hasDerivAt_id q).fun_mul hF_d

private lemma hasDerivAt_nlPricingPayoff_self [Finite ι] {F : ι → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF_diff : ∀ i, DifferentiableAt ℝ (F i) x) (i : ι) :
    HasDerivAt (fun r ↦ nlPricingPayoff F i (Function.update x i r))
      (nlMarginalRevenue F x i) (x i) := by
  simpa only [Function.update_eq_self] using hasDerivAt_nlPricingPayoff_update (p := x) (i := i)
    (q := x i) (by simpa only [Function.update_eq_self] using hF_diff i)

/-- Strict concavity of player `i`'s payoff in its own price on `[0, p̄_i]` under
`eq:nl-own-revenue-concavity`. -/
theorem nlPricingPayoff_strictConcaveOn_update [Fintype ι] {pBar : ι → ℝ}
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0)
    {p : ι → ℝ} (hp : p ∈ priceBox pBar) (i : ι) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (pBar i))
      (fun q ↦ nlPricingPayoff F i (Function.update p i q)) := by
  let ψ : ℝ → ℝ := fun q ↦ nlPricingPayoff F i (Function.update p i q)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) (pBar i)) :=
    (continuousOn_nlPricingPayoff_prod hPU (fun j ↦ (hF_smooth j).continuousOn) i).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hr ↦ ⟨hp, hr⟩
  have hψ_d2 : ∀ q ∈ Set.Icc (0 : ℝ) (pBar i), deriv^[2] ψ q < 0 := fun q hq ↦ by
    have hq_box := update_mem_priceBox hp hq
    have hupd_c : Continuous fun r : ℝ ↦ Function.update p i r := by fun_prop
    have hev : deriv ψ =ᶠ[𝓝 q]
        fun r ↦ F i (Function.update p i r) + r * nlJacobian F (Function.update p i r) i i := by
      filter_upwards [(hU.preimage hupd_c).mem_nhds (hPU hq_box)] with r hr
      have hf := ((hF_smooth i).contDiffAt (hU.mem_nhds hr)).differentiableAt two_ne_zero
      dsimp only [ψ]
      rw [(hasDerivAt_nlPricingPayoff_update hf).deriv, nlMarginalRevenue_def, Function.update_self]
    have hct := (hF_smooth i).contDiffAt (hU.mem_nhds (hPU hq_box))
    have hjac : DifferentiableAt ℝ (fun y ↦ nlJacobian F y i i) (Function.update p i q) := by
      rw [show (fun y ↦ nlJacobian F y i i) =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : ι → ℝ)) ∘ fderiv ℝ (F i) from
        funext fun y ↦ by simp [nlJacobian_apply]]
      exact (ContinuousLinearMap.apply ℝ ℝ _).differentiableAt.comp _
        ((hct.fderiv_right le_rfl).differentiableAt one_ne_zero)
    have ht1 : HasDerivAt (fun r ↦ F i (Function.update p i r))
        (nlJacobian F (Function.update p i q) i i) q := by
      simpa only [Function.comp_def, nlJacobian_apply] using
        (hct.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt q (hasDerivAt_update p i q)
    have ht2 : HasDerivAt (fun r ↦ r * nlJacobian F (Function.update p i r) i i)
        (nlJacobian F (Function.update p i q) i i +
          q * fderiv ℝ (fun y ↦ nlJacobian F y i i) (Function.update p i q) (Pi.single i 1)) q := by
      simpa only [id_eq, Function.comp_def, one_mul] using
        (hasDerivAt_id q).fun_mul (hjac.hasFDerivAt.comp_hasDerivAt q (hasDerivAt_update p i q))
    change deriv (deriv ψ) q < 0; rw [hev.deriv_eq, (ht1.fun_add ht2).deriv]
    have hlt := hOwnRev (Function.update p i q) hq_box i; rw [Function.update_self] at hlt; linarith
  exact strictConcaveOn_of_deriv2_neg' (convex_Icc 0 (pBar i)) hψ_cont hψ_d2

/-- Best response of player `i` to price profile `p` on `[0, p̄_i]`. -/
noncomputable def nlBestResponse (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  Classical.epsilon fun q ↦ q ∈ Set.Icc (0 : ℝ) (pBar i) ∧
    IsMaxOn (fun r ↦ nlPricingPayoff F i (Function.update p i r)) (Set.Icc 0 (pBar i)) q

/-- Unfolding lemma for `nlBestResponse`. -/
theorem nlBestResponse_def (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) (p : ι → ℝ) (i : ι) :
    nlBestResponse pBar F p i = Classical.epsilon fun q ↦ q ∈ Set.Icc (0 : ℝ) (pBar i) ∧
      IsMaxOn (fun r ↦ nlPricingPayoff F i (Function.update p i r))
        (Set.Icc 0 (pBar i)) q := by rfl

/-- Best response depends only on the opponents' prices `p_{-i}`. -/
theorem nlBestResponse_congr_of_eq_ne (pBar : ι → ℝ) (F : ι → (ι → ℝ) → ℝ) {p q : ι → ℝ} {i : ι}
    (hpq : ∀ j ≠ i, p j = q j) : nlBestResponse pBar F p i = nlBestResponse pBar F q i := by
  rw [nlBestResponse_def, nlBestResponse_def, show Function.update p i = Function.update q i from
    funext fun r ↦ funext fun j ↦ by by_cases hj : j = i <;> simp [hj, hpq]]

private lemma nlBestResponse_spec {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hPU : priceBox pBar ⊆ U)
    (hF_cont : ∀ i, ContinuousOn (F i) U) {p : ι → ℝ} (hp : p ∈ priceBox pBar) (i : ι) :
    nlBestResponse pBar F p i ∈ Set.Icc (0 : ℝ) (pBar i) ∧
      IsMaxOn (fun r ↦ nlPricingPayoff F i (Function.update p i r))
        (Set.Icc 0 (pBar i)) (nlBestResponse pBar F p i) :=
  Classical.epsilon_spec <| isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (hpBar i))
    ((continuousOn_nlPricingPayoff_prod hPU hF_cont i).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hr ↦ ⟨hp, hr⟩)

/-- `nlBestResponse pBar F p i` lies in `[0, p̄_i]`. -/
theorem nlBestResponse_mem_Icc {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hPU : priceBox pBar ⊆ U)
    (hF_cont : ∀ i, ContinuousOn (F i) U) {p : ι → ℝ} (hp : p ∈ priceBox pBar) (i : ι) :
    nlBestResponse pBar F p i ∈ Set.Icc (0 : ℝ) (pBar i) :=
  (nlBestResponse_spec hpBar hPU hF_cont hp i).1

/-- The simultaneous best-response profile `nlBestResponse pBar F p` lies in `priceBox pBar`. -/
theorem nlBestResponse_mem_priceBox {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hPU : priceBox pBar ⊆ U)
    (hF_cont : ∀ i, ContinuousOn (F i) U) {p : ι → ℝ} (hp : p ∈ priceBox pBar) :
    nlBestResponse pBar F p ∈ priceBox pBar :=
  mem_priceBox_iff.mpr fun i ↦ nlBestResponse_mem_Icc hpBar hPU hF_cont hp i

/-- `nlBestResponse pBar F p i` maximizes player `i`'s payoff on `[0, p̄_i]`. -/
theorem nlBestResponse_isMaxOn {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hPU : priceBox pBar ⊆ U)
    (hF_cont : ∀ i, ContinuousOn (F i) U) {p : ι → ℝ} (hp : p ∈ priceBox pBar) (i : ι) :
    IsMaxOn (fun r ↦ nlPricingPayoff F i (Function.update p i r)) (Set.Icc 0 (pBar i))
      (nlBestResponse pBar F p i) :=
  (nlBestResponse_spec hpBar hPU hF_cont hp i).2

/-- Uniqueness of the player's best-response maximizer on `[0, p̄_i]`. -/
theorem nlBestResponse_uniqueMax [Fintype ι] {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0)
    {p : ι → ℝ} (hp : p ∈ priceBox pBar) {i : ι} {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) (pBar i))
    (hq_max : IsMaxOn (fun r ↦ nlPricingPayoff F i (Function.update p i r))
      (Set.Icc 0 (pBar i)) q) : q = nlBestResponse pBar F p i := by
  have hpB : ∀ j, 0 ≤ pBar j := fun j ↦ (mem_priceBox_iff.mp hp j).1.trans
    (mem_priceBox_iff.mp hp j).2
  have hFc : ∀ j, ContinuousOn (F j) U := fun j ↦ (hF_smooth j).continuousOn
  exact (nlPricingPayoff_strictConcaveOn_update hU hPU hF_smooth hOwnRev hp i).eq_of_isMaxOn
    hq_max (nlBestResponse_isMaxOn hpB hPU hFc hp i) hq (nlBestResponse_mem_Icc hpB hPU hFc hp i)

/-- A profile `x` is a Nash equilibrium iff `x ∈ priceBox pBar` and `nlBestResponse pBar F x = x`.
-/
theorem isNLPricingNashEquilibrium_iff_nlBestResponse [Fintype ι] {pBar : ι → ℝ}
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0) {x : ι → ℝ} :
    IsNLPricingNashEquilibrium pBar F x ↔ x ∈ priceBox pBar ∧ nlBestResponse pBar F x = x := by
  rw [isNLPricingNashEquilibrium_iff]
  refine ⟨fun ⟨hx, hmax⟩ ↦ ⟨hx, funext fun i ↦ (nlBestResponse_uniqueMax hU hPU hF_smooth hOwnRev
      hx (mem_priceBox_iff.mp hx i) fun r hr ↦ by
        dsimp only; rw [Function.update_eq_self]; exact hmax i r hr).symm⟩, fun ⟨hx, hfix⟩ ↦ ?_⟩
  refine ⟨hx, fun i q hq ↦ ?_⟩
  have hbr := nlBestResponse_isMaxOn (fun j ↦ (mem_priceBox_iff.mp hx j).1.trans
    (mem_priceBox_iff.mp hx j).2) hPU (fun j ↦ (hF_smooth j).continuousOn) hx i hq
  dsimp only at hbr; rw [congrFun hfix i, Function.update_eq_self] at hbr; exact hbr

/-- **Continuity of the simultaneous best-response map** `nlBestResponse pBar F` on `priceBox pBar`
(Appendix F.1). -/
theorem continuousOn_nlBestResponse [Fintype ι] {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0) :
    ContinuousOn (nlBestResponse pBar F) (priceBox pBar) := by
  rw [continuousOn_pi]; intro i
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro pSeq pLim hpTend; refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let t : ℕ → ℝ := fun n ↦ nlBestResponse pBar F (pSeq (ns n)).1 i
  have hFc : ∀ j, ContinuousOn (F j) U := fun j ↦ (hF_smooth j).continuousOn
  have ht_m : ∀ n, t n ∈ Set.Icc (0 : ℝ) (pBar i) :=
    fun n ↦ nlBestResponse_mem_Icc hpBar hPU hFc (pSeq (ns n)).2 i
  obtain ⟨tLim, htLim, ms, hms, htSub⟩ := isCompact_Icc.tendsto_subseq ht_m
  have hpSub := continuous_subtype_val.continuousAt.tendsto.comp
    (hpTend.comp (hns.comp hms.tendsto_atTop))
  have hpay := continuousOn_nlPricingPayoff_prod hPU hFc i
  have htLim_max : IsMaxOn (fun r ↦ nlPricingPayoff F i (Function.update pLim.1 i r))
      (Set.Icc (0 : ℝ) (pBar i)) tLim := fun q hq ↦ by
    have htend {u : ℕ → ℝ} {uL : ℝ} (hm : ∀ n, u n ∈ Set.Icc (0 : ℝ) (pBar i))
        (hL : uL ∈ Set.Icc (0 : ℝ) (pBar i)) (hu : Filter.Tendsto u Filter.atTop (𝓝 uL)) :=
      (hpay (pLim.1, uL) ⟨pLim.2, hL⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hpSub.prodMk_nhds hu)
          (Filter.Eventually.of_forall fun n ↦ ⟨(pSeq (ns (ms n))).2, hm n⟩))
    exact le_of_tendsto_of_tendsto' (htend (fun _ ↦ hq) hq tendsto_const_nhds)
      (htend (fun n ↦ ht_m (ms n)) htLim htSub)
      fun n ↦ nlBestResponse_isMaxOn hpBar hPU hFc (pSeq (ns (ms n))).2 i hq
  have huniq := nlBestResponse_uniqueMax hU hPU hF_smooth hOwnRev pLim.2 htLim htLim_max
  exact ⟨ms, show Filter.Tendsto (fun n ↦ nlBestResponse pBar F (pSeq (ns (ms n))).1 i)
    Filter.atTop (𝓝 (nlBestResponse pBar F pLim.1 i)) from huniq ▸ htSub⟩

/-- **Existence of a pure-strategy Nash equilibrium** via Brouwer's fixed-point theorem under the
weaker own-revenue concavity condition (`eq:nl-own-revenue-concavity`, Appendix F.1 & F.6). -/
theorem exists_isNLPricingNashEquilibrium_of_ownRevConcavity [Fintype ι] {pBar : ι → ℝ}
    (hpBar : ∀ i, 0 ≤ pBar i) {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hPU : priceBox pBar ⊆ U) (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0) :
    ∃ x ∈ priceBox pBar, IsNLPricingNashEquilibrium pBar F x := by
  obtain ⟨x, hx, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_priceBox pBar) (convex_priceBox pBar) (nonempty_priceBox hpBar)
    (continuousOn_nlBestResponse hpBar hU hPU hF_smooth hOwnRev)
    (fun p hp ↦ nlBestResponse_mem_priceBox hpBar hPU (fun i ↦ (hF_smooth i).continuousOn) hp)
  exact ⟨x, hx, (isNLPricingNashEquilibrium_iff_nlBestResponse hU hPU hF_smooth hOwnRev).mpr
    ⟨hx, hfix⟩⟩

/-- **Existence of a pure-strategy Nash equilibrium** under `assump:nl-concavity`
(`prop:nl-equilibrium` part 2). -/
theorem exists_isNLPricingNashEquilibrium [Fintype ι] {pBar : ι → ℝ} (hpBar : ∀ i, 0 ≤ pBar i)
    {F : ι → (ι → ℝ) → ℝ} {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hB_neg : ∀ p ∈ priceBox pBar, ∀ i, nlJacobian F p i i < 0)
    (hHess : ∀ p ∈ priceBox pBar, ∀ i, ConvexAnalysis.coordHessian (F i) p ≤ 0) :
    ∃ x ∈ priceBox pBar, IsNLPricingNashEquilibrium pBar F x :=
  exists_isNLPricingNashEquilibrium_of_ownRevConcavity hpBar hU hPU hF_smooth
    (ownRevenueConcavity_of_nlConcavity hB_neg hHess)

private lemma mul_sub_nonpos_of_isMaxOn_Icc {ψ : ℝ → ℝ} {g a b x p : ℝ} (hd : HasDerivAt ψ g x)
    (hx : x ∈ Set.Icc a b) (hp : p ∈ Set.Icc a b) (hmax : ∀ r ∈ Set.Icc a b, ψ r ≤ ψ x) :
    g * (p - x) ≤ 0 := by
  rcases lt_trichotomy x p with hlt | heq | hgt
  · have hs : ∀ᶠ r in nhdsWithin x (Set.Ioi x), slope ψ x r ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hlt)]
        with r (hxr : x < r) (hrp : r < p)
      exact slope_def_field ψ x r ▸ div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmax r ⟨hx.1.trans hxr.le, hrp.le.trans hp.2⟩)) (sub_pos.mpr hxr).le
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_tendsto (hd.tendsto_slope.mono_left
      (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)) hs) (sub_nonneg.mpr hlt.le)
  · rw [heq, sub_self, mul_zero]
  · have hs : ∀ᶠ r in nhdsWithin x (Set.Iio x), 0 ≤ slope ψ x r := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hgt)]
        with r (hrx : r < x) (hpr : p < r)
      exact slope_def_field ψ x r ▸ div_nonneg_of_nonpos
        (sub_nonpos.mpr (hmax r ⟨hp.1.trans hpr.le, hrx.le.trans hx.2⟩)) (sub_neg.mpr hrx).le
    exact mul_nonpos_of_nonneg_of_nonpos (ge_of_tendsto (hd.tendsto_slope.mono_left
      (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)) hs) (sub_nonpos.mpr hgt.le)

section VariationalAndEnergy

variable [Fintype ι]

private lemma dotProduct_update_sub (g x : ι → ℝ) (i : ι) (r : ℝ) :
    g ⬝ᵥ (Function.update x i r - x) = g i * (r - x i) := by
  rw [dotProduct, Finset.sum_eq_single i] <;> simp +contextual

/-- Necessary variational inequality for any Nash equilibrium with differentiable demand. -/
theorem nlMarginalRevenue_dot_sub_nonpos_of_eq {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {x : ι → ℝ} (hF_diff : ∀ i, DifferentiableAt ℝ (F i) x)
    (hx_eq : IsNLPricingNashEquilibrium pBar F x) :
    ∀ p ∈ priceBox pBar, nlMarginalRevenue F x ⬝ᵥ (p - x) ≤ 0 := by
  rw [isNLPricingNashEquilibrium_iff] at hx_eq; intro p hp
  simpa only [dotProduct, Pi.sub_apply] using Finset.sum_nonpos fun i _ ↦
    mul_sub_nonpos_of_isMaxOn_Icc (hasDerivAt_nlPricingPayoff_self hF_diff i)
      (mem_priceBox_iff.mp hx_eq.1 i) (mem_priceBox_iff.mp hp i) fun r hr ↦ by
        simpa only [Function.update_eq_self] using hx_eq.2 i r hr

/-- **Variational inequality characterization of Nash equilibrium** (`prop:nl-equilibrium`,
`eq:nl-equilibrium-vi`). -/
theorem isNLPricingNashEquilibrium_iff_vi {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hPU : priceBox pBar ⊆ U)
    (hF_smooth : ∀ i, ContDiffOn ℝ 2 (F i) U)
    (hOwnRev : ∀ p ∈ priceBox pBar, ∀ i, 2 * nlJacobian F p i i +
      p i * fderiv ℝ (fun q ↦ nlJacobian F q i i) p (Pi.single i 1) < 0)
    {x : ι → ℝ} (hx : x ∈ priceBox pBar) :
    IsNLPricingNashEquilibrium pBar F x ↔
      ∀ p ∈ priceBox pBar, nlMarginalRevenue F x ⬝ᵥ (p - x) ≤ 0 := by
  have hFd : ∀ i, DifferentiableAt ℝ (F i) x :=
    fun i ↦ ((hF_smooth i).contDiffAt (hU.mem_nhds (hPU hx))).differentiableAt two_ne_zero
  refine ⟨nlMarginalRevenue_dot_sub_nonpos_of_eq hFd, fun hvi ↦ ?_⟩
  rw [isNLPricingNashEquilibrium_iff]; refine ⟨hx, fun i q hq ↦ ?_⟩
  have hcoord : nlMarginalRevenue F x i * (q - x i) ≤ 0 := by
    simpa only [dotProduct_update_sub] using hvi _ (update_mem_priceBox hx hq)
  let ψ : ℝ → ℝ := fun r ↦ nlPricingPayoff F i (Function.update x i r)
  have hconc := (nlPricingPayoff_strictConcaveOn_update hU hPU hF_smooth hOwnRev hx i).concaveOn
  have hd := hasDerivAt_nlPricingPayoff_self hFd i
  have hxi : x i ∈ Set.Icc (0 : ℝ) (pBar i) := mem_priceBox_iff.mp hx i
  rcases lt_trichotomy (x i) q with hlt | heq | hgt
  · have hsl := hconc.slope_le_of_hasDerivAt hxi hq hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl
    simpa only [ψ, Function.update_eq_self, sub_nonpos] using hsl.trans hcoord
  · simp [← heq]
  · have hsl := hconc.le_slope_of_hasDerivAt hq hxi hgt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl
    simpa only [ψ, Function.update_eq_self, sub_nonneg] using
      (show 0 ≤ nlMarginalRevenue F x i * (x i - q) by linarith).trans hsl

/-- Algebraic identity `R(x) = xᵀ D(x) x + xᵀ g(x)`. -/
theorem nlRevenue_eq_ownPriceDiag_add_marginalRevenue (F : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    nlRevenue F x = x ⬝ᵥ (nlOwnPriceDiag F x *ᵥ x) + x ⬝ᵥ nlMarginalRevenue F x := by
  simp only [nlRevenue_def, dotProduct, nlOwnPriceDiag_def, ownPriceDiag_def,
    Matrix.mulVec_diagonal, nlMarginalRevenue_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Revenue energy lower bound from VI** (`prop:nl-equilibrium`, `eq:nl-revenue-energy`). -/
theorem nlRevenue_ge_ownPriceDiag_of_vi {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hx : x ∈ priceBox pBar) (hvi : ∀ p ∈ priceBox pBar, nlMarginalRevenue F x ⬝ᵥ (p - x) ≤ 0) :
    x ⬝ᵥ (nlOwnPriceDiag F x *ᵥ x) ≤ nlRevenue F x := by
  have hneg : -(x ⬝ᵥ nlMarginalRevenue F x) ≤ 0 := by
    simpa only [zero_sub, dotProduct_neg, dotProduct_comm] using hvi 0
      (zero_mem_priceBox fun i ↦ (mem_priceBox_iff.mp hx i).1.trans (mem_priceBox_iff.mp hx i).2)
  rw [nlRevenue_eq_ownPriceDiag_add_marginalRevenue]; linarith

/-- **Revenue energy lower bound at any Nash equilibrium** (`prop:nl-equilibrium`). -/
theorem nlRevenue_ge_ownPriceDiag_of_eq {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hF_diff : ∀ i, DifferentiableAt ℝ (F i) x) (hx_eq : IsNLPricingNashEquilibrium pBar F x) :
    x ⬝ᵥ (nlOwnPriceDiag F x *ᵥ x) ≤ nlRevenue F x :=
  nlRevenue_ge_ownPriceDiag_of_vi (isNLPricingNashEquilibrium_iff.mp hx_eq).1
    (nlMarginalRevenue_dot_sub_nonpos_of_eq hF_diff hx_eq)

end VariationalAndEnergy

/-- At an interior Nash equilibrium (`0 < x i < p̄_i`), marginal revenue vanishes identically
(`g(x) = 0`, `prop:nl-equilibrium`). -/
theorem nlMarginalRevenue_eq_zero_of_interior_eq [Finite ι] {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {x : ι → ℝ} (hF_diff : ∀ i, DifferentiableAt ℝ (F i) x)
    (hx_eq : IsNLPricingNashEquilibrium pBar F x) (hx_int : ∀ i, 0 < x i ∧ x i < pBar i) :
    ∀ i, nlMarginalRevenue F x i = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hvi := nlMarginalRevenue_dot_sub_nonpos_of_eq hF_diff hx_eq
  have hx := (isNLPricingNashEquilibrium_iff.mp hx_eq).1; intro i
  have hle := (hx_int i).1.le.trans (hx_int i).2.le
  have hlo := dotProduct_update_sub (nlMarginalRevenue F x) x i 0 ▸
    hvi _ (update_mem_priceBox hx ⟨le_rfl, hle⟩)
  have hhi := dotProduct_update_sub (nlMarginalRevenue F x) x i (pBar i) ▸
    hvi _ (update_mem_priceBox hx ⟨hle, le_rfl⟩)
  exact le_antisymm (nonpos_of_mul_nonpos_left hhi (sub_pos.mpr (hx_int i).2))
    (nonneg_of_mul_nonneg_left (by linarith) (hx_int i).1)

/-- At an interior Nash equilibrium, `R(x) = xᵀ D(x) x` (`prop:nl-equilibrium`). -/
theorem nlRevenue_eq_ownPriceDiag_of_interior_eq [Fintype ι] {pBar : ι → ℝ} {F : ι → (ι → ℝ) → ℝ}
    {x : ι → ℝ} (hF_diff : ∀ i, DifferentiableAt ℝ (F i) x)
    (hx_eq : IsNLPricingNashEquilibrium pBar F x) (hx_int : ∀ i, 0 < x i ∧ x i < pBar i) :
    nlRevenue F x = x ⬝ᵥ (nlOwnPriceDiag F x *ᵥ x) := by
  have hg0 := nlMarginalRevenue_eq_zero_of_interior_eq hF_diff hx_eq hx_int
  rw [nlRevenue_eq_ownPriceDiag_add_marginalRevenue]
  simp only [dotProduct, hg0, mul_zero, Finset.sum_const_zero, add_zero]

end NonlinearNash

end Papers.arxiv_2601_18117
