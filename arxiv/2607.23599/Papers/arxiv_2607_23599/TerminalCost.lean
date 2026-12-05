module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, "Existence of stable
   Lur'e systems for which the O'Shea-Zames-Falb stability test fails", arXiv:2607.23599,
   https://arxiv.org/abs/2607.23599. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23599/README.md.
-/

public import Papers.arxiv_2607_23599.HardIQC

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Terminal-Cost Hard IQCs (Section 4 Remark)

Formalization of the Section 4 remark in `counterexample.tex`
(`arXiv:2607.23599`) extending hard IQC stability to terminal-cost multipliers
$\sum_{t=0}^{T-1} z_t^\top \Pi z_t + (\xi_T^\Psi)^\top Z \xi_T^\Psi \geq 0$ together with the
coupling constraint $\mathcal{X} - \mathrm{diag}(Z, 0) \geq 0$.

## Main declarations

* `Papers.arxiv_2607_23599.SatisfiesTerminalCostIQC`: terminal-cost hard IQC predicate
  (`\eqref{eq:IQCTerminalCost}`).
* `Papers.arxiv_2607_23599.satisfiesTerminalCostIQC_zero`: specialization at `Z = 0`.
* `Papers.arxiv_2607_23599.stabilityHard_terminalCost_gain`: uniform finite-horizon $\ell^2$-gain
  bound over relations satisfying a terminal-cost hard IQC.
* `Papers.arxiv_2607_23599.stabilityHard_terminalCost`: robust stability theorem for static
  nonlinearity classes via terminal-cost hard IQCs.

## Source correspondence

Corresponds to the Terminal-Cost Remark in Section 4 of
`counterexample.tex` (`arXiv:2607.23599`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Matrix InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2607_23599

section TerminalCostIQC

/-- Terminal-cost hard IQC predicate: every signal pair `(x, y)` in `Δ` satisfies
`0 ≤ ∑ t ∈ Finset.range T, z_t ⬝ᵥ (P *ᵥ z_t) + (ξ_T^Ψ) ⬝ᵥ (Z *ᵥ ξ_T^Ψ)` for all horizons `T`. -/
def SatisfiesTerminalCostIQC {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (P : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin nPsi) (Fin nPsi) ℝ)
    (Δ : Seq → Seq → Prop) : Prop :=
  ∀ x y : Seq, Δ x y → ∀ T : ℕ,
    0 ≤ (∑ t ∈ Finset.range T,
        Ψ.filterOut (pairVec x y) t ⬝ᵥ (P *ᵥ Ψ.filterOut (pairVec x y) t)) +
      Ψ.filterState (pairVec x y) T ⬝ᵥ (Z *ᵥ Ψ.filterState (pairVec x y) T)

/-- Definitional unfolding of `SatisfiesTerminalCostIQC`. -/
theorem satisfiesTerminalCostIQC_def {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (P : Matrix (Fin p) (Fin p) ℝ) (Z : Matrix (Fin nPsi) (Fin nPsi) ℝ)
    (Δ : Seq → Seq → Prop) :
    SatisfiesTerminalCostIQC Ψ P Z Δ =
      (∀ x y : Seq, Δ x y → ∀ T : ℕ,
        0 ≤ (∑ t ∈ Finset.range T,
            Ψ.filterOut (pairVec x y) t ⬝ᵥ (P *ᵥ Ψ.filterOut (pairVec x y) t)) +
          Ψ.filterState (pairVec x y) T ⬝ᵥ (Z *ᵥ Ψ.filterState (pairVec x y) T)) := rfl

/-- Characterization of `SatisfiesTerminalCostIQC`. -/
theorem satisfiesTerminalCostIQC_iff {nPsi p : ℕ} {Ψ : FilterSS nPsi p}
    {P : Matrix (Fin p) (Fin p) ℝ} {Z : Matrix (Fin nPsi) (Fin nPsi) ℝ}
    {Δ : Seq → Seq → Prop} :
    SatisfiesTerminalCostIQC Ψ P Z Δ ↔
      ∀ x y : Seq, Δ x y → ∀ T : ℕ,
        0 ≤ (∑ t ∈ Finset.range T,
            Ψ.filterOut (pairVec x y) t ⬝ᵥ (P *ᵥ Ψ.filterOut (pairVec x y) t)) +
          Ψ.filterState (pairVec x y) T ⬝ᵥ (Z *ᵥ Ψ.filterState (pairVec x y) T) := Iff.rfl

/-- At `Z = 0`, `SatisfiesTerminalCostIQC` reduces to `SatisfiesHardIQC`. -/
@[simp]
theorem satisfiesTerminalCostIQC_zero {nPsi p : ℕ} (Ψ : FilterSS nPsi p)
    (P : Matrix (Fin p) (Fin p) ℝ) (Δ : Seq → Seq → Prop) :
    SatisfiesTerminalCostIQC Ψ P 0 Δ ↔ SatisfiesHardIQC Ψ P Δ := by
  simp [satisfiesTerminalCostIQC_iff, satisfiesHardIQC_iff]

private lemma dotProduct_le_young_tc {ι : Type*} [Fintype ι] (ε : ℝ) (hε : 0 < ε) (a b : ι → ℝ) :
    2 * (a ⬝ᵥ b) ≤ ε * (a ⬝ᵥ a) + ε⁻¹ * (b ⬝ᵥ b) := by
  have hnn : 0 ≤ (√ε • a - (√ε)⁻¹ • b) ⬝ᵥ (√ε • a - (√ε)⁻¹ • b) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm b a] at hnn
  have h1 : √ε * (√ε * (a ⬝ᵥ a)) = ε * (a ⬝ᵥ a) := by
    rw [← mul_assoc, Real.mul_self_sqrt hε.le]
  have h2 : (√ε)⁻¹ * ((√ε)⁻¹ * (b ⬝ᵥ b)) = ε⁻¹ * (b ⬝ᵥ b) := by
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hε.le]
  have h3 : √ε * ((√ε)⁻¹ * (a ⬝ᵥ b)) = a ⬝ᵥ b := by
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul]
  have h4 : (√ε)⁻¹ * (√ε * (a ⬝ᵥ b)) = a ⬝ᵥ b := by
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_mul]
  linarith [h1, h2, h3, h4, hnn]

private lemma mulVec_dotProduct_self_le_tc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (∑ i : ι, ∑ j : κ, (M i j) ^ 2) * (x ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec]; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (M i) x

private lemma add_dotProduct_self_le_tc {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ 2 * (a ⬝ᵥ a) + 2 * (b ⬝ᵥ b) := by
  have hnn : 0 ≤ (a - b) ⬝ᵥ (a - b) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    dotProduct_comm b a] at hnn ⊢
  linarith

private lemma quadForm_perturb_le_tc {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : M.IsSymm)
    (a δ : ι → ℝ) :
    (a + δ) ⬝ᵥ (M *ᵥ (a + δ)) = a ⬝ᵥ (M *ᵥ a) + 2 * (a ⬝ᵥ (M *ᵥ δ)) + δ ⬝ᵥ (M *ᵥ δ) := by
  have hcross : δ ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ δ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcross]; ring

private lemma mulVec_add_smul_dotProduct_self_le_tc {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (b : ι → ℝ) (η : κ → ℝ) (v : ℝ) :
    (M *ᵥ η + v • b) ⬝ᵥ (M *ᵥ η + v • b) ≤
      (2 * (∑ i : ι, ∑ j : κ, (M i j) ^ 2) + 2 * (b ⬝ᵥ b) + 1) * (η ⬝ᵥ η + v ^ 2) := by
  have h1 := add_dotProduct_self_le_tc (M *ᵥ η) (v • b)
  have h2 := mulVec_dotProduct_self_le_tc M η
  have h3 : (v • b) ⬝ᵥ (v • b) = v ^ 2 * (b ⬝ᵥ b) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hM_nn : 0 ≤ ∑ i : ι, ∑ j : κ, (M i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hη_nn : 0 ≤ η ⬝ᵥ η := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  set C := 2 * (∑ i : ι, ∑ j : κ, (M i j) ^ 2) + 2 * (b ⬝ᵥ b) + 1
  nlinarith [h1, h2, h3, mul_le_mul_of_nonneg_right (show 2 * (∑ i, ∑ j, (M i j) ^ 2) ≤ C by
      dsimp [C]; linarith) hη_nn,
    mul_le_mul_of_nonneg_right (show 2 * (b ⬝ᵥ b) ≤ C by dsimp [C]; linarith) (sq_nonneg v)]

private lemma smul_add_smul_dotProduct_self_le_tc {ι : Type*} [Fintype ι]
    (u v : ι → ℝ) (a b : ℝ) :
    (a • u + b • v) ⬝ᵥ (a • u + b • v) ≤
      (2 * (u ⬝ᵥ u) + 2 * (v ⬝ᵥ v)) * (a ^ 2 + b ^ 2) := by
  have h1 := add_dotProduct_self_le_tc (a • u) (b • v)
  have h2 : (a • u) ⬝ᵥ (a • u) = a ^ 2 * (u ⬝ᵥ u) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have h3 : (b • v) ⬝ᵥ (b • v) = b ^ 2 * (v ⬝ᵥ v) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  nlinarith [h1, h2, h3, sq_nonneg a, sq_nonneg b]

/-- Uniform finite-horizon $\ell^2$-gain bound via hard IQCs with terminal cost `Z`:
assuming `(-hardIQCLMI Ψ G P 𝒳).PosDef`, `Z.IsSymm`, and `(𝒳 - diag(Z, 0)).PosSemidef`,
there exists a gain `γ ≥ 0` uniform over all `Δ` satisfying `SatisfiesTerminalCostIQC Ψ P Z Δ`. -/
theorem stabilityHard_terminalCost_gain {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (hA : G.A.IsSchurStable) (P : Matrix (Fin p) (Fin p) ℝ) (hP : P.IsSymm)
    (Z : Matrix (Fin nPsi) (Fin nPsi) ℝ) (hZ : Z.IsSymm)
    (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ)
    (hlmi : (-hardIQCLMI Ψ G P 𝒳).PosDef)
    (h𝒳Z : (𝒳 - Matrix.fromBlocks Z 0 0 0).PosSemidef) :
    ∃ γ ≥ 0, ∀ (Δ : Seq → Seq → Prop), SatisfiesTerminalCostIQC Ψ P Z Δ →
      ∀ u₁ u₂ e₁ e₂ : Seq, RelLureSolution (G.toCausalL2System hA) Δ u₁ u₂ e₁ e₂ →
        ∀ T : ℕ,
          √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
            γ * √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2) := by
  have h𝒳_symm : 𝒳.IsSymm := by
    have hdiff_symm : (𝒳 - Matrix.fromBlocks Z 0 0 0).IsSymm := by
      ext i j
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h𝒳Z.isHermitian i) j
    have hZdiag_symm : (Matrix.fromBlocks Z (0 : Matrix _ (Fin n) ℝ) 0 0).IsSymm := by
      simp only [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hZ.eq]
    simpa only [sub_add_cancel] using hdiff_symm.add hZdiag_symm
  have hnorm_sq :
      ∀ x : ((Fin nPsi ⊕ Fin n) ⊕ Unit) → ℝ,
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ((Fin nPsi ⊕ Fin n) ⊕ Unit))‖ ^ 2 = x ⬝ᵥ x :=
    fun x ↦ by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  obtain ⟨μ, _, hμ_pos, _, hLMI_bds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds
      (X := Unit) (fun _ ↦ -hardIQCLMI Ψ G P 𝒳) continuous_const fun _ ↦ hlmi
  have hμ_vec : ∀ ζ : ((Fin nPsi ⊕ Fin n) ⊕ Unit) → ℝ,
      μ * (ζ ⬝ᵥ ζ) ≤ ζ ⬝ᵥ ((-hardIQCLMI Ψ G P 𝒳) *ᵥ ζ) := fun ζ ↦ by
    have h := (hLMI_bds () (WithLp.toLp 2 ζ)).1
    rwa [hnorm_sq, Matrix.toQuadraticForm'_apply] at h
  have hμ : ∀ η (v : ℝ),
      (prodA Ψ G *ᵥ η + v • prodB Ψ G) ⬝ᵥ (𝒳 *ᵥ (prodA Ψ G *ᵥ η + v • prodB Ψ G)) -
          η ⬝ᵥ (𝒳 *ᵥ η) +
          (prodC Ψ G *ᵥ η + v • prodD Ψ G) ⬝ᵥ (P *ᵥ (prodC Ψ G *ᵥ η + v • prodD Ψ G)) ≤
        -μ * (η ⬝ᵥ η + v ^ 2) := by
    intro η v
    have hbd := hμ_vec (Sum.elim η (fun _ ↦ v))
    rw [Matrix.neg_mulVec, dotProduct_neg, hardIQCLMI_quadForm] at hbd
    have hdot : Sum.elim η (fun _ : Unit ↦ v) ⬝ᵥ Sum.elim η (fun _ : Unit ↦ v) =
        η ⬝ᵥ η + v ^ 2 := by
      simp [dotProduct, sq]
    rw [hdot] at hbd
    linarith only [hbd]
  let C_AB : ℝ :=
    2 * (∑ i, ∑ j, (prodA Ψ G i j) ^ 2) + 2 * (prodB Ψ G ⬝ᵥ prodB Ψ G) + 1
  let C_CD : ℝ :=
    2 * (∑ i, ∑ j, (prodC Ψ G i j) ^ 2) + 2 * (prodD Ψ G ⬝ᵥ prodD Ψ G) + 1
  have hCAB_pos : 0 < C_AB := by
    have h1 : 0 ≤ ∑ i, ∑ j, (prodA Ψ G i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ prodB Ψ G ⬝ᵥ prodB Ψ G := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    dsimp [C_AB]; linarith only [h1, h2]
  have hCCD_pos : 0 < C_CD := by
    have h1 : 0 ≤ ∑ i, ∑ j, (prodC Ψ G i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ prodD Ψ G ⬝ᵥ prodD Ψ G := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    dsimp [C_CD]; linarith only [h1, h2]
  let ε₁ : ℝ := μ / (4 * C_AB)
  let ε₂ : ℝ := μ / (4 * C_CD)
  have hε₁_pos : 0 < ε₁ := div_pos hμ_pos (mul_pos (by norm_num) hCAB_pos)
  have hε₂_pos : 0 < ε₂ := div_pos hμ_pos (mul_pos (by norm_num) hCCD_pos)
  let C_X2 : ℝ := ∑ i, ∑ j, (𝒳 i j) ^ 2
  let C_P2 : ℝ := ∑ i, ∑ j, (P i j) ^ 2
  have hCX2_nn : 0 ≤ C_X2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hCP2_nn : 0 ≤ C_P2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let δ₁ : Fin nPsi ⊕ Fin n → ℝ := Sum.elim (G.D • fun i ↦ Ψ.B i 0) G.B
  let δ₂ : Fin nPsi ⊕ Fin n → ℝ := Sum.elim (fun i ↦ Ψ.B i 0) 0
  let r₁ : Fin p → ℝ := G.D • fun k ↦ Ψ.D k 0
  let r₂ : Fin p → ℝ := fun k ↦ Ψ.D k 0
  let C_δ : ℝ := 2 * (δ₁ ⬝ᵥ δ₁) + 2 * (δ₂ ⬝ᵥ δ₂)
  let C_r : ℝ := 2 * (r₁ ⬝ᵥ r₁) + 2 * (r₂ ⬝ᵥ r₂)
  have hCδ_nn : 0 ≤ C_δ := by
    have h1 : 0 ≤ δ₁ ⬝ᵥ δ₁ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ δ₂ ⬝ᵥ δ₂ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    dsimp [C_δ]; linarith only [h1, h2]
  have hCr_nn : 0 ≤ C_r := by
    have h1 : 0 ≤ r₁ ⬝ᵥ r₁ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ r₂ ⬝ᵥ r₂ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    dsimp [C_r]; linarith only [h1, h2]
  let C_u : ℝ := (ε₁⁻¹ * C_X2 + (1 + C_X2) / 2) * C_δ + (ε₂⁻¹ * C_P2 + (1 + C_P2) / 2) * C_r
  have hCu_nn : 0 ≤ C_u := by positivity
  let Cy : ℝ := √(2 * C_u / μ)
  have hCy_nn : 0 ≤ Cy := Real.sqrt_nonneg _
  let γ1 : ℝ := Cy + 1
  let γ2 : ℝ := ‖(G.toCausalL2System hA).op‖ * γ1 + 1
  let γ : ℝ := γ1 + γ2
  have hγ1_nn : 0 ≤ γ1 := by positivity
  have hγ2_nn : 0 ≤ γ2 := by positivity
  have hγ_nn : 0 ≤ γ := by positivity
  refine ⟨γ, hγ_nn, fun Δ hΔ u₁ u₂ e₁ e₂ hsol T ↦ ?_⟩
  rcases hsol with ⟨he₂_ext, hrel⟩
  have he₂ : e₂ = G.outSeq e₁ + u₂ := by
    rwa [G.toCausalL2System_ext_eq hA] at he₂_ext
  let y : Seq := e₁ - u₁
  let ξG := G.stateSeq e₁
  let ξPsi := Ψ.filterState (pairVec e₂ y)
  let η : ℕ → Fin nPsi ⊕ Fin n → ℝ := fun t ↦ Sum.elim (ξPsi t) (ξG t)
  let z := Ψ.filterOut (pairVec e₂ y)
  have hstep_ineq : ∀ t : ℕ,
      η (t + 1) ⬝ᵥ (𝒳 *ᵥ η (t + 1)) - η t ⬝ᵥ (𝒳 *ᵥ η t) + z t ⬝ᵥ (P *ᵥ z t) ≤
        -(μ / 2) * (η t ⬝ᵥ η t + (y t) ^ 2) + C_u * ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by
    intro t
    let ηt := prodA Ψ G *ᵥ η t + y t • prodB Ψ G
    let zt := prodC Ψ G *ᵥ η t + y t • prodD Ψ G
    let δη : Fin nPsi ⊕ Fin n → ℝ := u₁ t • δ₁ + u₂ t • δ₂
    let δz : Fin p → ℝ := u₁ t • r₁ + u₂ t • r₂
    have he2_t : e₂ t = G.C ⬝ᵥ ξG t + G.D * y t + (G.D * u₁ t + u₂ t) := by
      have hy_t : e₁ t = y t + u₁ t := by simp [y]
      rw [he₂, Pi.add_apply, SisoSS.outSeq_apply]
      change G.C ⬝ᵥ ξG t + G.D * e₁ t + u₂ t = _
      rw [hy_t]; ring
    have hw_t : pairVec e₂ y t =
        (cLift G *ᵥ ξG t + y t • dLift G) +
          (G.D * u₁ t + u₂ t) • (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0) := by
      ext a; fin_cases a <;> simp [cLift_apply, dLift_apply, Matrix.mulVec, dotProduct, he2_t]; ring
    have hη_succ : η (t + 1) = ηt + δη := by
      ext s
      have he1_t : e₁ t = y t + u₁ t := by simp [y]
      have hBcol : Ψ.B *ᵥ (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0) = fun i ↦ Ψ.B i 0 := by
        ext i; simp [Matrix.mulVec, dotProduct]
      cases s with
      | inl i =>
        have hA_inl : (prodA Ψ G *ᵥ η t) (Sum.inl i) =
            (Ψ.A *ᵥ ξPsi t) i + (Ψ.B *ᵥ (cLift G *ᵥ ξG t)) i := by
          simp only [η, prodA_def, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
            Sum.elim_comp_inr, Pi.add_apply, Matrix.mulVec_mulVec]
        simp only [η, Sum.elim_inl, ξPsi, FilterSS.filterState_succ, hw_t, Matrix.mulVec_add,
          Matrix.mulVec_smul, hBcol, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ηt, prodB_def, δη,
          δ₁, δ₂, hA_inl]
        ring
      | inr j =>
        simp only [η, Sum.elim_inr, ξG, SisoSS.stateSeq_succ, he1_t, ηt, prodA_def,
          Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_comp_inr, prodB_def,
          Sum.elim_inr, δη, δ₁, δ₂, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        ring
    have hz_t : z t = zt + δz := by
      have hDcol : Ψ.D *ᵥ (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0) = fun k ↦ Ψ.D k 0 := by
        ext k; simp [Matrix.mulVec, dotProduct]
      have hC_eval : prodC Ψ G *ᵥ η t = Ψ.C *ᵥ ξPsi t + Ψ.D *ᵥ (cLift G *ᵥ ξG t) := by
        simpa [η, Matrix.mulVec_mulVec] using prodC_mulVec Ψ G (ξPsi t) (ξG t)
      ext k
      simp only [z, FilterSS.filterOut_apply, hw_t, Matrix.mulVec_add, Matrix.mulVec_smul, hDcol,
        zt, hC_eval, prodD_def, δz, r₁, r₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hηt_norm : ηt ⬝ᵥ ηt ≤ C_AB * (η t ⬝ᵥ η t + (y t) ^ 2) :=
      mulVec_add_smul_dotProduct_self_le_tc (prodA Ψ G) (prodB Ψ G) (η t) (y t)
    have hzt_norm : zt ⬝ᵥ zt ≤ C_CD * (η t ⬝ᵥ η t + (y t) ^ 2) :=
      mulVec_add_smul_dotProduct_self_le_tc (prodC Ψ G) (prodD Ψ G) (η t) (y t)
    have hδη_norm : δη ⬝ᵥ δη ≤ C_δ * ((u₁ t) ^ 2 + (u₂ t) ^ 2) :=
      smul_add_smul_dotProduct_self_le_tc δ₁ δ₂ (u₁ t) (u₂ t)
    have hδz_norm : δz ⬝ᵥ δz ≤ C_r * ((u₁ t) ^ 2 + (u₂ t) ^ 2) :=
      smul_add_smul_dotProduct_self_le_tc r₁ r₂ (u₁ t) (u₂ t)
    have hXmv : (𝒳 *ᵥ δη) ⬝ᵥ (𝒳 *ᵥ δη) ≤ C_X2 * (δη ⬝ᵥ δη) :=
      mulVec_dotProduct_self_le_tc 𝒳 δη
    have hc1 : 2 * (ηt ⬝ᵥ (𝒳 *ᵥ δη)) ≤
        (μ / 4) * (η t ⬝ᵥ η t + (y t) ^ 2) + ε₁⁻¹ * C_X2 * (δη ⬝ᵥ δη) := by
      have hy := (dotProduct_le_young_tc ε₁ hε₁_pos ηt (𝒳 *ᵥ δη)).trans
        (add_le_add
          (mul_le_mul_of_nonneg_left hηt_norm hε₁_pos.le)
          (mul_le_mul_of_nonneg_left hXmv (inv_nonneg.mpr hε₁_pos.le)))
      have hε1_eq : ε₁ * C_AB = μ / 4 := by dsimp [ε₁]; field_simp [hCAB_pos.ne']
      rwa [← mul_assoc, hε1_eq, ← mul_assoc] at hy
    have hc2 : 2 * (zt ⬝ᵥ (P *ᵥ δz)) ≤
        (μ / 4) * (η t ⬝ᵥ η t + (y t) ^ 2) + ε₂⁻¹ * C_P2 * (δz ⬝ᵥ δz) := by
      have hy := (dotProduct_le_young_tc ε₂ hε₂_pos zt (P *ᵥ δz)).trans
        (add_le_add
          (mul_le_mul_of_nonneg_left hzt_norm hε₂_pos.le)
          (mul_le_mul_of_nonneg_left (mulVec_dotProduct_self_le_tc P δz)
            (inv_nonneg.mpr hε₂_pos.le)))
      have hε2_eq : ε₂ * C_CD = μ / 4 := by dsimp [ε₂]; field_simp [hCCD_pos.ne']
      rwa [← mul_assoc, hε2_eq, ← mul_assoc] at hy
    have hq1 : δη ⬝ᵥ (𝒳 *ᵥ δη) ≤ ((1 + C_X2) / 2) * (δη ⬝ᵥ δη) := by
      have hy := dotProduct_le_young_tc 1 zero_lt_one δη (𝒳 *ᵥ δη)
      linarith only [hy, hXmv]
    have hq2 : δz ⬝ᵥ (P *ᵥ δz) ≤ ((1 + C_P2) / 2) * (δz ⬝ᵥ δz) := by
      have hy := dotProduct_le_young_tc 1 zero_lt_one δz (P *ᵥ δz)
      have hmv := mulVec_dotProduct_self_le_tc P δz
      linarith only [hy, hmv]
    rw [hη_succ, hz_t, quadForm_perturb_le_tc 𝒳 h𝒳_symm ηt δη,
      quadForm_perturb_le_tc P hP zt δz]
    have hbase : ηt ⬝ᵥ (𝒳 *ᵥ ηt) - η t ⬝ᵥ (𝒳 *ᵥ η t) + zt ⬝ᵥ (P *ᵥ zt) ≤
        -μ * (η t ⬝ᵥ η t + (y t) ^ 2) := hμ (η t) (y t)
    have hδη_tot : ε₁⁻¹ * C_X2 * (δη ⬝ᵥ δη) + ((1 + C_X2) / 2) * (δη ⬝ᵥ δη) ≤
        (ε₁⁻¹ * C_X2 + (1 + C_X2) / 2) * (C_δ * ((u₁ t) ^ 2 + (u₂ t) ^ 2)) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left hδη_norm (by positivity)
    have hδz_tot : ε₂⁻¹ * C_P2 * (δz ⬝ᵥ δz) + ((1 + C_P2) / 2) * (δz ⬝ᵥ δz) ≤
        (ε₂⁻¹ * C_P2 + (1 + C_P2) / 2) * (C_r * ((u₁ t) ^ 2 + (u₂ t) ^ 2)) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_left hδz_norm (by positivity)
    calc ηt ⬝ᵥ (𝒳 *ᵥ ηt) + 2 * (ηt ⬝ᵥ (𝒳 *ᵥ δη)) + δη ⬝ᵥ (𝒳 *ᵥ δη) - η t ⬝ᵥ (𝒳 *ᵥ η t) +
          (zt ⬝ᵥ (P *ᵥ zt) + 2 * (zt ⬝ᵥ (P *ᵥ δz)) + δz ⬝ᵥ (P *ᵥ δz))
        = (ηt ⬝ᵥ (𝒳 *ᵥ ηt) - η t ⬝ᵥ (𝒳 *ᵥ η t) + zt ⬝ᵥ (P *ᵥ zt)) +
            (2 * (ηt ⬝ᵥ (𝒳 *ᵥ δη)) + δη ⬝ᵥ (𝒳 *ᵥ δη)) +
            (2 * (zt ⬝ᵥ (P *ᵥ δz)) + δz ⬝ᵥ (P *ᵥ δz)) := by ring
      _ ≤ -μ * (η t ⬝ᵥ η t + (y t) ^ 2) +
            ((μ / 4) * (η t ⬝ᵥ η t + (y t) ^ 2) +
              (ε₁⁻¹ * C_X2 * (δη ⬝ᵥ δη) + ((1 + C_X2) / 2) * (δη ⬝ᵥ δη))) +
            ((μ / 4) * (η t ⬝ᵥ η t + (y t) ^ 2) +
              (ε₂⁻¹ * C_P2 * (δz ⬝ᵥ δz) + ((1 + C_P2) / 2) * (δz ⬝ᵥ δz))) := by
          linarith only [hbase, hc1, hc2, hq1, hq2]
      _ ≤ -(μ / 2) * (η t ⬝ᵥ η t + (y t) ^ 2) +
            ((ε₁⁻¹ * C_X2 + (1 + C_X2) / 2) * (C_δ * ((u₁ t) ^ 2 + (u₂ t) ^ 2)) +
              (ε₂⁻¹ * C_P2 + (1 + C_P2) / 2) * (C_r * ((u₁ t) ^ 2 + (u₂ t) ^ 2))) := by
          linarith only [hδη_tot, hδz_tot]
      _ = -(μ / 2) * (η t ⬝ᵥ η t + (y t) ^ 2) + C_u * ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by
          dsimp [C_u]; ring
  have hsum_ineq :
      (∑ t ∈ Finset.range T, (η (t + 1) ⬝ᵥ (𝒳 *ᵥ η (t + 1)) - η t ⬝ᵥ (𝒳 *ᵥ η t))) +
          ∑ t ∈ Finset.range T, z t ⬝ᵥ (P *ᵥ z t) ≤
        -(μ / 2) * ∑ t ∈ Finset.range T, (η t ⬝ᵥ η t + (y t) ^ 2) +
          C_u * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    simpa [mul_add] using hstep_ineq t
  have htele : (∑ t ∈ Finset.range T, (η (t + 1) ⬝ᵥ (𝒳 *ᵥ η (t + 1)) - η t ⬝ᵥ (𝒳 *ᵥ η t))) =
      η T ⬝ᵥ (𝒳 *ᵥ η T) := by
    rw [Finset.sum_range_sub (fun t ↦ η t ⬝ᵥ (𝒳 *ᵥ η t)) T]
    have hη0 : η 0 = 0 := by ext s; cases s <;> rfl
    simp [hη0]
  have hdiagZ : η T ⬝ᵥ ((Matrix.fromBlocks Z (0 : Matrix _ (Fin n) ℝ) 0 0) *ᵥ η T) =
      ξPsi T ⬝ᵥ (Z *ᵥ ξPsi T) := by
    simp [η, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  have hterm_nonneg :
      0 ≤ η T ⬝ᵥ (𝒳 *ᵥ η T) + ∑ t ∈ Finset.range T, z t ⬝ᵥ (P *ᵥ z t) := by
    have hcoup : 0 ≤ η T ⬝ᵥ ((𝒳 - Matrix.fromBlocks Z 0 0 0) *ᵥ η T) := by
      simpa only [star_trivial] using h𝒳Z.dotProduct_mulVec_nonneg (η T)
    rw [Matrix.sub_mulVec, dotProduct_sub, hdiagZ] at hcoup
    have hiqc := hΔ e₂ y hrel T
    linarith only [hcoup, hiqc]
  have hy_sum_le : ∑ t ∈ Finset.range T, (y t) ^ 2 ≤
      (2 * C_u / μ) * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by
    have hpos : (μ / 2) * ∑ t ∈ Finset.range T, (y t) ^ 2 ≤
        (μ / 2) * ∑ t ∈ Finset.range T, (η t ⬝ᵥ η t + (y t) ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    rw [htele] at hsum_ineq
    have hmul : (μ / 2) * ∑ t ∈ Finset.range T, (y t) ^ 2 ≤
        C_u * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / μ)
    have hleft : (2 / μ) * ((μ / 2) * ∑ t ∈ Finset.range T, (y t) ^ 2) =
        ∑ t ∈ Finset.range T, (y t) ^ 2 := by field_simp [hμ_pos.ne']
    have hright : (2 / μ) * (C_u * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2)) =
        (2 * C_u / μ) * ∑ t ∈ Finset.range T, ((u₁ t) ^ 2 + (u₂ t) ^ 2) := by ring
    rwa [hleft, hright] at hdiv
  rw [← norm_sq_truncL2 T y, Finset.sum_add_distrib, ← norm_sq_truncL2 T u₁,
    ← norm_sq_truncL2 T u₂] at hy_sum_le
  set uNorm : ℝ := √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2)
  have huNorm_nn : 0 ≤ uNorm := Real.sqrt_nonneg _
  have hu1_le : ‖truncL2 T u₁‖ ≤ uNorm :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hu2_le : ‖truncL2 T u₂‖ ≤ uNorm :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hy_le : ‖truncL2 T y‖ ≤ Cy * uNorm := by
    have hsq : ‖truncL2 T y‖ ^ 2 ≤ (Cy * uNorm) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      exact hy_sum_le
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hCy_nn huNorm_nn)]
    exact Real.sqrt_le_sqrt hsq
  have he1_le : ‖truncL2 T e₁‖ ≤ γ1 * uNorm := by
    have hdecomp : truncL2 T e₁ = truncL2 T y + truncL2 T u₁ := by
      ext t; by_cases ht : t < T <;> simp [ht, y]
    calc ‖truncL2 T e₁‖ = ‖truncL2 T y + truncL2 T u₁‖ := by rw [hdecomp]
      _ ≤ ‖truncL2 T y‖ + ‖truncL2 T u₁‖ := norm_add_le _ _
      _ ≤ Cy * uNorm + uNorm := add_le_add hy_le hu1_le
      _ = γ1 * uNorm := by dsimp [γ1]; ring
  have he2_le : ‖truncL2 T e₂‖ ≤ γ2 * uNorm := by
    have hdecomp : truncL2 T e₂ = truncL2 T ((G.toCausalL2System hA).ext e₁) + truncL2 T u₂ := by
      rw [← truncL2_add, ← he₂_ext]
    calc ‖truncL2 T e₂‖
        = ‖truncL2 T ((G.toCausalL2System hA).ext e₁) + truncL2 T u₂‖ := by rw [hdecomp]
      _ ≤ ‖truncL2 T ((G.toCausalL2System hA).ext e₁)‖ + ‖truncL2 T u₂‖ := norm_add_le _ _
      _ ≤ ‖(G.toCausalL2System hA).op‖ * ‖truncL2 T e₁‖ + ‖truncL2 T u₂‖ :=
          add_le_add ((G.toCausalL2System hA).norm_truncL2_ext_le T e₁) le_rfl
      _ ≤ ‖(G.toCausalL2System hA).op‖ * (γ1 * uNorm) + uNorm :=
          add_le_add (mul_le_mul_of_nonneg_left he1_le (norm_nonneg _)) hu2_le
      _ = γ2 * uNorm := by dsimp [γ2]; ring
  have hsum_sqrt : √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤
      ‖truncL2 T e₁‖ + ‖truncL2 T e₂‖ := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
    nlinarith [norm_nonneg (truncL2 T e₁), norm_nonneg (truncL2 T e₂)]
  exact hsum_sqrt.trans ((add_le_add he1_le he2_le).trans_eq (by dsimp [γ]; ring))

/-- Robust stability theorem for static nonlinearity classes `ΔClass` via terminal-cost hard
IQCs (`SatisfiesTerminalCostIQC` with coupling constraint `(𝒳 - diag(Z, 0)).PosSemidef`). -/
theorem stabilityHard_terminalCost {nPsi p n : ℕ} (Ψ : FilterSS nPsi p) (G : SisoSS n)
    (hA : G.A.IsSchurStable) (P : Matrix (Fin p) (Fin p) ℝ) (hP : P.IsSymm)
    (Z : Matrix (Fin nPsi) (Fin nPsi) ℝ) (hZ : Z.IsSymm)
    {ΔClass : Set (ℝ → Set ℝ)}
    (hwp : ∀ φ ∈ ΔClass, IsWellPosedFor (G.toCausalL2System hA) φ)
    (hIQC : ∀ φ ∈ ΔClass, SatisfiesTerminalCostIQC Ψ P Z (staticRel φ))
    (𝒳 : Matrix (Fin nPsi ⊕ Fin n) (Fin nPsi ⊕ Fin n) ℝ)
    (hlmi : (-hardIQCLMI Ψ G P 𝒳).PosDef)
    (h𝒳Z : (𝒳 - Matrix.fromBlocks Z 0 0 0).PosSemidef) :
    IsRobustlyStable (G.toCausalL2System hA) ΔClass := by
  obtain ⟨γ, hγ, hbound⟩ := stabilityHard_terminalCost_gain Ψ G hA P hP Z hZ 𝒳 hlmi h𝒳Z
  refine ⟨hwp, γ, hγ, 0, le_rfl, fun φ hφ u₁ u₂ e₁ e₂ hsol T ↦ ?_⟩
  simpa using hbound (staticRel φ) (hIQC φ hφ) u₁ u₂ e₁ e₂ hsol T

end TerminalCostIQC

end Papers.arxiv_2607_23599
