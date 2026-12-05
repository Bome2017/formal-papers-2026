module

public import Papers.arxiv_2603_00419.EigenstructureEven
public import Papers.arxiv_2603_00419.EigenstructureOdd
public import Papers.arxiv_2603_00419.MinpolyTermination
public import Papers.arxiv_2603_00419.PreconditionerChoice

/-!
# End-to-End Shifted-Gram Synthesis and Intended-Domain Master Witness

This module synthesizes the convergence, eigenstructure, spectral conditioning, minimal-polynomial,
and exact-arithmetic GMRES termination theories for the regularized shifted-Gram preconditioner
`ibsShiftedGram α A₁ = α • 1 + A₁ᵀ * A₁`, formalizes the rectangular identity matrix `rectIdentity`
used in the numerical experiments, and establishes an explicit non-degenerate intended-domain
master witness:

1. **Shifted-Gram unit-eigenspace geometric multiplicities**:
   `ker (ibsShiftedGram α A₁ - A₁ᵀ * A₁) = ⊥` for `α > 0`, giving exact unit-eigenspace
   multiplicities `card ι₁ + card ι₃ - A₂.rank` for `IBS1` and `IBS3` (no extra kernel contribution
   when `α > 0`) and `card ι₁ + card ι₃` for `IBS2` and `IBS4`.
2. **End-to-end pipeline theorems**:
   `ibsShiftedGram_full_guarantees` (general `α > 0`), `ibsShiftedGram_l1OpNorm_sq_full_guarantees`
   (`α = A₁.l1OpNorm ^ 2` under the single standing hypothesis `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`), and
   `ibsShiftedGram_l2_opNorm_sq_full_guarantees` (`α = ‖A₁‖ ^ 2`, additionally giving
   `l2CondNumber < 2`).
3. **Rectangular identity matrix `rectIdentity`**:
   `rectIdentity q n` (`I_{q × n}`), full-column-rank Gram identity `(c • rectIdentity q n)ᵀ *
   (c • rectIdentity q n) = (c ^ 2) • 1`, exact rank `n` for `n ≤ q` and `c ≠ 0`, and scaled
   synthesis `ibsShiftedGram_l1OpNorm_sq_rectIdentity_guarantees`.
4. **Joint non-degenerate intended-domain master witness**:
   `intended_domain_ils_ibs_master_witness` on `ι₁ = Fin 3`, `ι₂ = Fin 2`, `ι₃ = Fin 2` with
   overdetermined `A₁`, rank-deficient `A₂` (`rank = 1`, nontrivial kernel and cokernel),
   ill-conditioned `P = A₁ᵀ * A₁` (`κ₂(P) = 16 / 5 > 1`), strictly better-conditioned
   `Phat = ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁` (`κ₂(Phat) = 32 / 21`), genuine indefiniteness of
   `ilsObjective`, all six SPD hypotheses, exact unit multiplicities `(4, 5, 4, 5)`, stationary
   convergence, and `5`-step GMRES termination recovering the unique ILS global minimizer.

## Main declarations

- **Shifted-Gram kernel and unit-eigenspace multiplicities**:
  `ker_ibsShiftedGram_sub_eq_bot`,
  `finrank_eigenspace_ibs1PrecondMatrix_ibsShiftedGram_one`,
  `finrank_eigenspace_ibs2PrecondMatrix_ibsShiftedGram_one`,
  `finrank_eigenspace_ibs3PrecondMatrix_ibsShiftedGram_one`,
  `finrank_eigenspace_ibs4PrecondMatrix_ibsShiftedGram_one`.
- **End-to-end shifted-Gram synthesis**:
  `ibsShiftedGram_full_guarantees`,
  `ibsShiftedGram_l1OpNorm_sq_full_guarantees`,
  `ibsShiftedGram_l2_opNorm_sq_full_guarantees`.
- **Rectangular identity matrix `I_{q × n}`**:
  `rectIdentity`, `rectIdentity_def`, `rectIdentity_apply`,
  `rectIdentity_transpose`, `rectIdentity_self`,
  `transpose_rectIdentity_mul_self`, `transpose_smul_rectIdentity_mul_self`,
  `rank_smul_rectIdentity`, `rank_rectIdentity`,
  `ibsShiftedGram_l1OpNorm_sq_rectIdentity_guarantees`.
- **Joint intended-domain master witness**:
  `intended_domain_ils_ibs_master_witness`.

## Source correspondence

Corresponds to Mohaddese Kaveh Shaldehi and Davod Khojasteh Salkuyeh, *"Inexact versions of
several block-splitting preconditioners for indefinite least squares problems"*
(`arXiv:2603.00419`, `Kaveh-Salkuyeh-Rev2.tex`):
- Section 2.3 (`Choosing the matrix \hat{P}`, lines 414–431) and Section 3 (`\label{sec.3}`,
  Theorems `\label{Theorprec1}`–`\label{Theorminimal}`):
  `ker_ibsShiftedGram_sub_eq_bot`,
  `finrank_eigenspace_ibs1PrecondMatrix_ibsShiftedGram_one`–
  `finrank_eigenspace_ibs4PrecondMatrix_ibsShiftedGram_one`,
  `ibsShiftedGram_full_guarantees`, `ibsShiftedGram_l2_opNorm_sq_full_guarantees`.
- Section 4 (`\label{sec.4}`, lines 644–743, `\alpha = \|A_1\|_1^2` and `A_2 = 6 I_{q \times n}`
  in Examples `\label{ex:tols_model}` and `\label{ex:sherman_model}`):
  `ibsShiftedGram_l1OpNorm_sq_full_guarantees`, `rectIdentity`–
  `ibsShiftedGram_l1OpNorm_sq_rectIdentity_guarantees`,
  `intended_domain_ils_ibs_master_witness`.
-/

public section

namespace Papers.arxiv_2603_00419

open Filter Matrix
open scoped Topology

/-! ### 1. Shifted-Gram Kernel and Unit-Eigenspace Multiplicities -/

section ShiftedGramUnitEigenspaces

/-- For any positive shift `α > 0`, the difference `ibsShiftedGram α A₁ - A₁ᵀ * A₁ = α • 1` has
trivial kernel. -/
theorem ker_ibsShiftedGram_sub_eq_bot {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {α : ℝ} (hα : 0 < α) (A₁ : Matrix ι₁ ι₂ ℝ) :
    LinearMap.ker (ibsShiftedGram α A₁ - A₁ᵀ * A₁).mulVecLin = ⊥ := by
  rw [ibsShiftedGram_sub_transpose_mul_self, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, mulVecLin_apply, smul_mulVec, one_mulVec] at hv
  exact (smul_eq_zero.mp hv).resolve_left hα.ne'

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

/-- Under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and `α > 0`, the eigenvalue `1` of
`ibs1PrecondMatrix A₁ A₂ (ibsShiftedGram α A₁)` has geometric multiplicity
`Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank`. -/
theorem finrank_eigenspace_ibs1PrecondMatrix_ibsShiftedGram_one
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) {α : ℝ} (hα : 0 < α) :
    Module.finrank ℝ
        ↥(Module.End.eigenspace
          (ibs1PrecondMatrix A₁ A₂ (ibsShiftedGram α A₁)).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank :=
  finrank_eigenspace_ibs1PrecondMatrix_one (posDef_ibsShiftedGram hα A₁) hspd

/-- For any `α > 0`, the eigenvalue `1` of `ibs2PrecondMatrix A₁ A₂ (ibsShiftedGram α A₁)` has
geometric multiplicity `Fintype.card ι₁ + Fintype.card ι₃`. -/
theorem finrank_eigenspace_ibs2PrecondMatrix_ibsShiftedGram_one
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {α : ℝ} (hα : 0 < α) :
    Module.finrank ℝ
        ↥(Module.End.eigenspace
          (ibs2PrecondMatrix A₁ A₂ (ibsShiftedGram α A₁)).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ :=
  finrank_eigenspace_ibs2PrecondMatrix_one A₁ A₂ (isUnit_ibsShiftedGram hα A₁)

/-- For any `α > 0`, the eigenvalue `1` of `ibs3PrecondMatrix A₁ A₂ (ibsShiftedGram α A₁)` has
geometric multiplicity `Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank` (since
`ker (ibsShiftedGram α A₁ - A₁ᵀ * A₁) = ⊥`). -/
theorem finrank_eigenspace_ibs3PrecondMatrix_ibsShiftedGram_one
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {α : ℝ} (hα : 0 < α) :
    Module.finrank ℝ
        ↥(Module.End.eigenspace
          (ibs3PrecondMatrix A₁ A₂ (ibsShiftedGram α A₁)).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank := by
  rw [finrank_eigenspace_ibs3PrecondMatrix_one_of_sub_posSemidef (isUnit_ibsShiftedGram hα A₁)
      (posSemidef_ibsShiftedGram_sub hα A₁),
    ker_ibsShiftedGram_sub_eq_bot hα A₁, bot_inf_eq, finrank_bot, add_zero]

/-- For any `α > 0`, the eigenvalue `1` of `ibs4PrecondMatrix A₁ A₂ (ibsShiftedGram α A₁)` has
geometric multiplicity `Fintype.card ι₁ + Fintype.card ι₃` (since
`ker (ibsShiftedGram α A₁ - A₁ᵀ * A₁) = ⊥`). -/
theorem finrank_eigenspace_ibs4PrecondMatrix_ibsShiftedGram_one
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) {α : ℝ} (hα : 0 < α) :
    Module.finrank ℝ
        ↥(Module.End.eigenspace
          (ibs4PrecondMatrix A₁ A₂ (ibsShiftedGram α A₁)).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ := by
  rw [finrank_eigenspace_ibs4PrecondMatrix_one A₁ A₂ (isUnit_ibsShiftedGram hα A₁),
    ker_ibsShiftedGram_sub_eq_bot hα A₁, bot_inf_eq, finrank_bot, add_zero]

end ShiftedGramUnitEigenspaces

/-! ### 2. End-to-End Regularized Shifted-Gram Synthesis -/

private def ibsShiftedGramGuaranteesBody
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (A₁ : Matrix ι₁ ι₂ ℝ) (A₂ : Matrix ι₃ ι₂ ℝ) (Phat : Matrix ι₂ ι₂ ℝ) : Prop :=
  Phat.PosDef ∧ (Phat - A₁ᵀ * A₁).PosDef ∧
    ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧ (Phat - A₂ᵀ * A₂).PosDef ∧
    ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef ∧
    spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
    spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
    spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
    spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
    (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ),
      Tendsto (fun k : ℕ ↦
          (splittingStep (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
        atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
      Tendsto (fun k : ℕ ↦
          (splittingStep (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
        atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
      Tendsto (fun k : ℕ ↦
          (splittingStep (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
        atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
      Tendsto (fun k : ℕ ↦
          (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat) (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
        atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) ∧
    (∀ μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
      μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
    (∀ μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
      μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
    (∀ μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
      μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
    (∀ μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
      μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ ∧
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
    Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
      Fintype.card ι₁ + Fintype.card ι₃ ∧
    (minpoly ℝ (ibs1PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
    (minpoly ℝ (ibs2PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
    (minpoly ℝ (ibs3PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
    (minpoly ℝ (ibs4PrecondMatrix A₁ A₂ Phat)).natDegree ≤
      Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
    (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)),
      let m := Fintype.card ι₂ + Fintype.card ι₃ + 1
      let xstar := (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)
      (∃! x : ι₂ → ℝ, ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ x ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
      (ibs1PrecondRhs A₁ Phat b₁ b₂ -
          (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
            ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) = 0 ∧
        WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) =
          (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
        (fun j ↦ WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
        ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
      (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
          (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
            ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) = 0 ∧
        WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) =
          (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
        (fun j ↦ WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
        ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
      (ibs3PrecondRhs A₁ Phat b₁ b₂ -
          (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
            ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) = 0 ∧
        WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) =
          (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
        (fun j ↦ WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
        ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
      (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
          (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
            ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) = 0 ∧
        WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) =
          (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
        (fun j ↦ WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
            (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
        ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y))

section EndToEndSynthesis

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
variable [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

private lemma ibsShiftedGram_guarantees_aux
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) {α : ℝ} (hα : 0 < α) :
    ibsShiftedGramGuaranteesBody A₁ A₂ (ibsShiftedGram α A₁) := by
  set Phat := ibsShiftedGram α A₁
  have hPhat : Phat.PosDef := posDef_ibsShiftedGram hα A₁
  have hdiff_pd : (Phat - A₁ᵀ * A₁).PosDef := posDef_ibsShiftedGram_sub hα A₁
  have hdiff : (Phat - A₁ᵀ * A₁).PosSemidef := hdiff_pd.posSemidef
  have h1 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef :=
    posDef_two_smul_sub_sub_of_ils_posDef_of_sub_posSemidef hspd hdiff
  have h2 : (Phat - A₂ᵀ * A₂).PosDef :=
    posDef_sub_transpose_mul_self_of_ils_posDef_of_sub_posSemidef hspd hdiff
  have h24 : ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef :=
    posDef_two_smul_sub_add_of_ils_posDef_of_sub_posSemidef hspd hdiff
  obtain ⟨hr1, hr2, hr3, hr4, hconv⟩ := ibs_all_convergence_of_sub_posSemidef hspd hdiff
  refine ⟨hPhat, hdiff_pd, h1, h2, h24, hr1, hr2, hr3, hr4, hconv,
    fun _ hμ ↦ eigenvalue_ibs1PrecondMatrix_mem_Ioo_of_sub_posSemidef hspd hdiff hμ,
    fun _ hμ ↦ eigenvalue_ibs2PrecondMatrix_mem_Ioo hPhat hspd h24 hμ,
    fun _ hμ ↦ eigenvalue_ibs3PrecondMatrix_mem_Ioo_of_sub_posSemidef hspd hdiff hμ,
    fun _ hμ ↦ eigenvalue_ibs4PrecondMatrix_mem_Ioo hPhat hspd h24 hμ,
    finrank_eigenspace_ibs1PrecondMatrix_ibsShiftedGram_one hspd hα,
    finrank_eigenspace_ibs2PrecondMatrix_ibsShiftedGram_one A₁ A₂ hα,
    finrank_eigenspace_ibs3PrecondMatrix_ibsShiftedGram_one A₁ A₂ hα,
    finrank_eigenspace_ibs4PrecondMatrix_ibsShiftedGram_one A₁ A₂ hα,
    minpoly_ibs1PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat,
    minpoly_ibs2PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat,
    minpoly_ibs3PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat,
    minpoly_ibs4PrecondMatrix_natDegree_le_of_posDef A₁ A₂ hPhat,
    fun b₁ b₂ x₀ ↦ ?_⟩
  obtain ⟨hg1_res, hg1_sol, hg1_mid, hg1_min⟩ :=
    ibs1_gmres_termination_at_bound hPhat hspd b₁ b₂ x₀
  obtain ⟨hg2_res, hg2_sol, hg2_mid, hg2_min⟩ :=
    ibs2_gmres_termination_at_bound hPhat hspd b₁ b₂ x₀
  obtain ⟨hg3_res, hg3_sol, hg3_mid, hg3_min⟩ :=
    ibs3_gmres_termination_at_bound hPhat hspd b₁ b₂ x₀
  obtain ⟨hg4_res, hg4_sol, hg4_mid, hg4_min⟩ :=
    ibs4_gmres_termination_at_bound hPhat hspd b₁ b₂ x₀
  dsimp only at hg1_mid hg1_min hg2_mid hg2_min hg3_mid hg3_min hg4_mid hg4_min
  exact ⟨(existsUnique_minimizer_ilsObjective_iff_posDef A₁ A₂ b₁ b₂).mpr hspd,
    ⟨hg1_res, hg1_sol, hg1_mid, hg1_mid ▸ hg1_min⟩,
    ⟨hg2_res, hg2_sol, hg2_mid, hg2_mid ▸ hg2_min⟩,
    ⟨hg3_res, hg3_sol, hg3_mid, hg3_mid ▸ hg3_min⟩,
    ⟨hg4_res, hg4_sol, hg4_mid, hg4_mid ▸ hg4_min⟩⟩

/-- **End-to-end guarantees for `ibsShiftedGram α A₁` (`α > 0`)**: under the single standing
indefinite least squares assumption `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef` and any shift `α > 0`,
`Phat := ibsShiftedGram α A₁` satisfies every stationary positive-definiteness assumption, yields
`spectralRadius < 1` and global stationary convergence for `IBS1`–`IBS4`, confines all complex
preconditioned eigenvalues to `(0, 2) ⊂ ℝ`, attains exact unit-eigenspace geometric
multiplicities, has minimal polynomials of degree at most `card ι₂ + card ι₃ + 1`, and terminates
left-preconditioned GMRES in `card ι₂ + card ι₃ + 1` steps at the unique ILS global minimizer. -/
theorem ibsShiftedGram_full_guarantees
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) {α : ℝ} (hα : 0 < α) :
    (let Phat := ibsShiftedGram α A₁
    Phat.PosDef ∧ (Phat - A₁ᵀ * A₁).PosDef ∧
      ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧ (Phat - A₂ᵀ * A₂).PosDef ∧
      ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef ∧
      spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ),
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) ∧
      (∀ μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      (∀ μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      (∀ μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      (∀ μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ ∧
      (minpoly ℝ (ibs1PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (minpoly ℝ (ibs2PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (minpoly ℝ (ibs3PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (minpoly ℝ (ibs4PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)),
        let m := Fintype.card ι₂ + Fintype.card ι₃ + 1
        let xstar := (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)
        (∃! x : ι₂ → ℝ, ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ x ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs1PrecondRhs A₁ Phat b₁ b₂ -
            (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
            (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs3PrecondRhs A₁ Phat b₁ b₂ -
            (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
            (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y))) := by
  exact ibsShiftedGram_guarantees_aux hspd hα

section NormSquaredPipelines

variable [Nonempty ι₂]

/-- **End-to-end `1`-norm-squared shifted-Gram pipeline (`α = A₁.l1OpNorm ^ 2`)**: on any
nonempty column index type `ι₂` and under the single standing hypothesis
`(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the choice `Phat := ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁`
guarantees `0 < A₁.l1OpNorm ^ 2`, `Phat.l2CondNumber ≤ (A₁ᵀ * A₁).l2CondNumber`, global
stationary convergence (`spectralRadius < 1`) of `IBS1`–`IBS4`, real `(0, 2)` preconditioned
spectra, exact unit-eigenspace geometric multiplicities, minimal polynomial degrees at most
`card ι₂ + card ι₃ + 1`, and `(card ι₂ + card ι₃ + 1)`-step GMRES termination recovering the
unique ILS global minimizer. -/
theorem ibsShiftedGram_l1OpNorm_sq_full_guarantees
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (let Phat := ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁
    0 < A₁.l1OpNorm ^ 2 ∧ Phat.PosDef ∧ (Phat - A₁ᵀ * A₁).PosDef ∧
      Phat.l2CondNumber ≤ (A₁ᵀ * A₁).l2CondNumber ∧
      spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ),
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) ∧
      (∀ μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      (∀ μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      (∀ μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      (∀ μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ ∧
      (minpoly ℝ (ibs1PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (minpoly ℝ (ibs2PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (minpoly ℝ (ibs3PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (minpoly ℝ (ibs4PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)),
        let m := Fintype.card ι₂ + Fintype.card ι₃ + 1
        let xstar := (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)
        (∃! x : ι₂ → ℝ, ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ x ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs1PrecondRhs A₁ Phat b₁ b₂ -
            (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
            (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs3PrecondRhs A₁ Phat b₁ b₂ -
            (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
            (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y))) := by
  have hα : 0 < A₁.l1OpNorm ^ 2 := l1OpNorm_sq_pos_of_ils_posDef hspd
  obtain ⟨hP, hD, _, _, _, hr1, hr2, hr3, hr4, hconv, hs1, hs2, hs3, hs4,
      hm1, hm2, hm3, hm4, hd1, hd2, hd3, hd4, hgmres⟩ :=
    ibsShiftedGram_guarantees_aux hspd hα
  exact ⟨hα, hP, hD, l2CondNumber_ibsShiftedGram_le_of_ils_posDef hspd hα,
    hr1, hr2, hr3, hr4, hconv, hs1, hs2, hs3, hs4,
    hm1, hm2, hm3, hm4, hd1, hd2, hd3, hd4, hgmres⟩

section L2OpNormPipeline
open scoped Matrix.Norms.L2Operator

/-- **End-to-end spectral-norm-squared shifted-Gram pipeline (`α = ‖A₁‖ ^ 2`)**: on any nonempty
column index type `ι₂` and under `(A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef`, the choice
`Phat := ibsShiftedGram (‖A₁‖ ^ 2) A₁` guarantees `0 < ‖A₁‖ ^ 2`, `Phat.l2CondNumber < 2`,
`Phat.l2CondNumber ≤ (A₁ᵀ * A₁).l2CondNumber`, global stationary convergence (`spectralRadius < 1`),
real `(0, 2)` preconditioned spectra, exact unit-eigenspace multiplicities, minimal polynomial
degrees at most `card ι₂ + card ι₃ + 1`, and `(card ι₂ + card ι₃ + 1)`-step GMRES termination
recovering the unique ILS global minimizer. -/
theorem ibsShiftedGram_l2_opNorm_sq_full_guarantees
    {A₁ : Matrix ι₁ ι₂ ℝ} {A₂ : Matrix ι₃ ι₂ ℝ}
    (hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef) :
    (let Phat := ibsShiftedGram (‖A₁‖ ^ 2) A₁
    0 < ‖A₁‖ ^ 2 ∧ Phat.PosDef ∧ (Phat - A₁ᵀ * A₁).PosDef ∧
      Phat.l2CondNumber < 2 ∧ Phat.l2CondNumber ≤ (A₁ᵀ * A₁).l2CondNumber ∧
      spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : (ι₁ ⊕ ι₂) ⊕ ι₃ → ℝ),
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs1M ι₁ ι₃ Phat) (ibs1N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs2M ι₁ A₂ Phat) (ibs2N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs3M ι₃ A₁ Phat) (ibs3N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
        Tendsto (fun k : ℕ ↦
            (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat)
              (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
          atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) ∧
      (∀ μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      (∀ μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      (∀ μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      (∀ μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
        μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ - A₂.rank ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        Fintype.card ι₁ + Fintype.card ι₃ ∧
      (minpoly ℝ (ibs1PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (minpoly ℝ (ibs2PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (minpoly ℝ (ibs3PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (minpoly ℝ (ibs4PrecondMatrix A₁ A₂ Phat)).natDegree ≤
        Fintype.card ι₂ + Fintype.card ι₃ + 1 ∧
      (∀ (b₁ : ι₁ → ℝ) (b₂ : ι₃ → ℝ) (x₀ : EuclideanSpace ℝ ((ι₁ ⊕ ι₂) ⊕ ι₃)),
        let m := Fintype.card ι₂ + Fintype.card ι₃ + 1
        let xstar := (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)
        (∃! x : ι₂ → ℝ, ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ x ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs1PrecondRhs A₁ Phat b₁ b₂ -
            (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
            (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs3PrecondRhs A₁ Phat b₁ b₂ -
            (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
        (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
            (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) = 0 ∧
          WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) =
            (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
          (fun j ↦ WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ m) (Sum.inl (Sum.inr j))) = xstar ∧
          ∀ y : ι₂ → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y))) := by
  have hα : 0 < ‖A₁‖ ^ 2 := l2_opNorm_sq_pos_of_ils_posDef hspd
  obtain ⟨hP, hD, _, _, _, hr1, hr2, hr3, hr4, hconv, hs1, hs2, hs3, hs4,
      hm1, hm2, hm3, hm4, hd1, hd2, hd3, hd4, hgmres⟩ :=
    ibsShiftedGram_guarantees_aux hspd hα
  exact ⟨hα, hP, hD, l2CondNumber_ibsShiftedGram_l2_opNorm_sq_lt_two_of_ils_posDef hspd,
    l2CondNumber_ibsShiftedGram_le_of_ils_posDef hspd hα,
    hr1, hr2, hr3, hr4, hconv, hs1, hs2, hs3, hs4,
    hm1, hm2, hm3, hm4, hd1, hd2, hd3, hd4, hgmres⟩

end L2OpNormPipeline
end NormSquaredPipelines
end EndToEndSynthesis

/-! ### 3. Rectangular Identity Matrix `I_{q × n}` and Scaled Embeddings -/

section RectangularIdentity

/-- The `q × n` rectangular identity matrix `I_{q × n}` with `1` on the main diagonal `i = j`
and `0` elsewhere. -/
def rectIdentity (q n : ℕ) : Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun (i : Fin q) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Definitional unfolding of `rectIdentity`. -/
theorem rectIdentity_def (q n : ℕ) :
    rectIdentity q n =
      Matrix.of fun (i : Fin q) (j : Fin n) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

/-- Entry formula `(rectIdentity q n) i j = if (i : ℕ) = (j : ℕ) then 1 else 0`. -/
@[simp, grind =] theorem rectIdentity_apply (q n : ℕ) (i : Fin q) (j : Fin n) :
    rectIdentity q n i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

/-- Transposing `rectIdentity q n` swaps dimensions to `rectIdentity n q`. -/
@[simp, grind =] theorem rectIdentity_transpose (q n : ℕ) :
    (rectIdentity q n)ᵀ = rectIdentity n q := by
  ext i j; simp only [transpose_apply, rectIdentity_apply, eq_comm]

/-- For square dimensions `n = q`, `rectIdentity n n` equals the identity matrix `1`. -/
@[simp, grind =] theorem rectIdentity_self (n : ℕ) : rectIdentity n n = 1 := by
  ext i j; simp [Matrix.one_apply, Fin.ext_iff]

/-- Whenever `n ≤ q`, `(rectIdentity q n)ᵀ * rectIdentity q n = 1`. -/
theorem transpose_rectIdentity_mul_self {q n : ℕ} (hnq : n ≤ q) :
    (rectIdentity q n)ᵀ * rectIdentity q n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : ∑ k : Fin q, (rectIdentity q n)ᵀ i k * rectIdentity q n k j =
      ∑ k : Fin q, if k = Fin.castLE hnq i then rectIdentity q n k j else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transpose_apply, rectIdentity_apply]
    split_ifs with h1 h2 h2
    · rw [one_mul]
    · exact False.elim (h2 (Fin.ext h1))
    · exact False.elim (h1 (congrArg Fin.val h2))
    · rw [zero_mul]
  rw [hsum, Finset.sum_ite_eq' Finset.univ (Fin.castLE hnq i) (fun k ↦ rectIdentity q n k j),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ _))),
    rectIdentity_apply, Fin.val_castLE]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (Fin.ext h1))
  · exact False.elim (h1 (congrArg Fin.val h2))
  · rfl

/-- Whenever `n ≤ q`, scaling `rectIdentity q n` by `c : ℝ` satisfies
`((c : ℝ) • rectIdentity q n)ᵀ * ((c : ℝ) • rectIdentity q n) = (c ^ 2) • 1`. -/
theorem transpose_smul_rectIdentity_mul_self {q n : ℕ} (hnq : n ≤ q) (c : ℝ) :
    ((c : ℝ) • rectIdentity q n)ᵀ * ((c : ℝ) • rectIdentity q n) = (c ^ 2) • 1 := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    transpose_rectIdentity_mul_self hnq, ← sq]

/-- Whenever `n ≤ q` and `c ≠ 0`, the scaled rectangular identity `(c : ℝ) • rectIdentity q n`
has full column rank `n`. -/
theorem rank_smul_rectIdentity {q n : ℕ} (hnq : n ≤ q) {c : ℝ} (hc : c ≠ 0) :
    ((c : ℝ) • rectIdentity q n).rank = n := by
  rw [← rank_transpose_mul_self, transpose_smul_rectIdentity_mul_self hnq c,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 hc)),
    rank_one, Fintype.card_fin]

/-- Whenever `n ≤ q`, `rectIdentity q n` has full column rank `n`. -/
theorem rank_rectIdentity {q n : ℕ} (hnq : n ≤ q) : (rectIdentity q n).rank = n := by
  simpa using rank_smul_rectIdentity hnq one_ne_zero

/-- Normalized `1`-norm (`A₁.l1OpNorm = 1`) and scaled rectangular-identity bottom block
(`A₂ = c • rectIdentity q n` with `n ≤ q` and `c ≠ 0`) synthesis: `Phat = 1 + A₁ᵀ * A₁`,
`A₂.rank = n`, and all stationary, spectral, and `(n + q + 1)`-step GMRES termination guarantees
hold with unit-eigenspace geometric multiplicities `p + q - n` (`IBS1`/`IBS3`) and `p + q`
(`IBS2`/`IBS4`). -/
theorem ibsShiftedGram_l1OpNorm_sq_rectIdentity_guarantees
    {p q n : ℕ} (hnq : n ≤ q) {c : ℝ} (hc : c ≠ 0)
    {A₁ : Matrix (Fin p) (Fin n) ℝ} (h1 : A₁.l1OpNorm = 1)
    (hspd : (A₁ᵀ * A₁ - (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) :
    let A₂ : Matrix (Fin q) (Fin n) ℝ := (c : ℝ) • rectIdentity q n
    let Phat : Matrix (Fin n) (Fin n) ℝ := ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁
    Phat = 1 + A₁ᵀ * A₁ ∧ A₂.rank = n ∧ (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
      spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        p + q - n ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        p + q ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        p + q - n ∧
      Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) =
        p + q ∧
      (∀ (b₁ : Fin p → ℝ) (b₂ : Fin q → ℝ)
          (x₀ : EuclideanSpace ℝ ((Fin p ⊕ Fin n) ⊕ Fin q)),
        let xstar := (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)
        (ibs1PrecondRhs A₁ Phat b₁ b₂ -
            (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ (n + q + 1)) = 0 ∧
          (fun j ↦ WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ (n + q + 1)) (Sum.inl (Sum.inr j))) = xstar) ∧
        (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
            (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (n + q + 1)) = 0 ∧
          (fun j ↦ WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (n + q + 1)) (Sum.inl (Sum.inr j))) = xstar) ∧
        (ibs3PrecondRhs A₁ Phat b₁ b₂ -
            (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ (n + q + 1)) = 0 ∧
          (fun j ↦ WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ (n + q + 1)) (Sum.inl (Sum.inr j))) = xstar) ∧
        (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
            (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
              ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (n + q + 1)) = 0 ∧
          (fun j ↦ WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
              (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ (n + q + 1))
                (Sum.inl (Sum.inr j))) = xstar)) := by
  dsimp only
  have hn_pos : 0 < n := by
    by_contra h0; obtain rfl : n = 0 := Nat.eq_zero_of_not_pos h0
    have hl1 : A₁.l1OpNorm = 0 := by rw [l1OpNorm_eq_sup_sum]; simp
    exact zero_ne_one (hl1 ▸ h1)
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  set A₂ : Matrix (Fin q) (Fin n) ℝ := (c : ℝ) • rectIdentity q n
  set Phat : Matrix (Fin n) (Fin n) ℝ := ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁
  have hspd' : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
    rwa [show A₂ᵀ * A₂ = (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) from
      transpose_smul_rectIdentity_mul_self hnq c]
  have hrk : A₂.rank = n := rank_smul_rectIdentity hnq hc
  obtain ⟨_, _, _, _, hr1, hr2, hr3, hr4, _, _, _, _, _,
      hm1, hm2, hm3, hm4, _, _, _, _, hgmres⟩ := ibsShiftedGram_l1OpNorm_sq_full_guarantees hspd'
  rw [hrk] at hm1 hm3; simp only [Fintype.card_fin] at hm1 hm2 hm3 hm4
  refine ⟨ibsShiftedGram_l1OpNorm_sq_eq_one_add_of_eq_one h1, hrk, hspd',
    hr1, hr2, hr3, hr4, hm1, hm2, hm3, hm4, fun b₁ b₂ x₀ ↦ ?_⟩
  obtain ⟨_, ⟨g1a, _, g1c, _⟩, ⟨g2a, _, g2c, _⟩, ⟨g3a, _, g3c, _⟩, ⟨g4a, _, g4c, _⟩⟩ :=
    hgmres b₁ b₂ x₀
  simp only [Fintype.card_fin] at g1a g1c g2a g2c g3a g3c g4a g4c
  exact ⟨⟨g1a, g1c⟩, ⟨g2a, g2c⟩, ⟨g3a, g3c⟩, ⟨g4a, g4c⟩⟩

end RectangularIdentity

/-! ### 4. Joint Non-Degenerate Intended-Domain Master Witness -/

section MasterWitness

section DiagCondHelper
open scoped Matrix.Norms.L2Operator

private lemma l2CondNumber_diagonal_fin_two {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (diagonal ![a, b]).l2CondNumber = b / a := by
  have hb : 0 < b := ha.trans_le hab
  have hinv : (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_right_inv (by
    rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha.ne', hb.ne'])
  have hnorm1 : ‖(diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ = b := by
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hb.le).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, hab]
    · simpa [Real.norm_eq_abs, abs_of_pos hb] using norm_le_pi_norm ![a, b] 1
  have hnorm2 : ‖(diagonal ![a⁻¹, b⁻¹] : Matrix (Fin 2) (Fin 2) ℝ)‖ = a⁻¹ := by
    have hbinv : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr ha.le)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · simp [Real.norm_eq_abs, abs_of_pos ha]
      · simpa [Real.norm_eq_abs, abs_of_pos hb] using hbinv
    · simpa [Real.norm_eq_abs, abs_of_pos ha] using norm_le_pi_norm ![a⁻¹, b⁻¹] 0
  rw [l2CondNumber_def, hinv, hnorm1, hnorm2, div_eq_mul_inv]

end DiagCondHelper

/-- **Joint non-degenerate intended-domain master witness**: on `ι₁ = Fin 3`, `ι₂ = Fin 2`,
`ι₃ = Fin 2` (`p = 3 > n = 2`, `q = 2 > 0`, `m = 5 > 2`), the explicit rectangular overdetermined
system `A₁ = ![![2, 0], ![0, 4], ![1, 0]]`, rank-deficient `A₂ = ![![1, 0], ![0, 0]]` (`A₂ ≠ 0`,
`A₂.rank = 1`, `finrank(ker A₂) = 1`, `finrank(ker A₂ᵀ) = 1`), and
`Phat = ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ = diagonal ![21, 32]` jointly satisfy:
1. Genuine indefiniteness of `ilsObjective` alongside existence and uniqueness of global minimizers
   for every `(b₁, b₂)`;
2. All six positive-definiteness hypotheses across `IBS1`–`IBS4`;
3. Ill-conditioning of `A₁ᵀ * A₁` (`κ₂ = 16 / 5 > 1`) and strict condition-number improvement
   `κ₂(Phat) = 32 / 21 < 16 / 5`;
4. Non-degenerate rank `A₂.rank = 1` and exact unit-eigenspace geometric multiplicities
   `4` (`IBS1`), `5` (`IBS2`), `4` (`IBS3`), `5` (`IBS4`);
5. Spectral radii `< 1`, global stationary convergence, `(0, 2)` real preconditioned spectra,
   minimal polynomial degrees `≤ 5 < 7`, and exact `5`-step GMRES termination recovering the unique
   ILS global minimizer for all four preconditioners. -/
theorem intended_domain_ils_ibs_master_witness :
    let A₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 4], ![1, 0]]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let Phat : Matrix (Fin 2) (Fin 2) ℝ := ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁
    A₁ᵀ * A₁ = diagonal ![(5 : ℝ), 16] ∧
      A₁.l1OpNorm = 4 ∧
      Phat = diagonal ![(21 : ℝ), 32] ∧
      A₂ ≠ 0 ∧
      Module.finrank ℝ ↥(LinearMap.ker A₂.mulVecLin) = 1 ∧
      Module.finrank ℝ ↥(LinearMap.ker A₂ᵀ.mulVecLin) = 1 ∧
      ((∃ b₁ b₂, ilsObjective A₁ A₂ b₁ b₂ 0 > 0) ∧
        (∃ b₁ b₂, ilsObjective A₁ A₂ b₁ b₂ 0 < 0) ∧
        ∀ b₁ b₂, ∃! x : Fin 2 → ℝ, ∀ y : Fin 2 → ℝ,
          ilsObjective A₁ A₂ b₁ b₂ x ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
      ((A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
        Phat.PosDef ∧
        (Phat - A₁ᵀ * A₁).PosDef ∧
        ((2 : ℝ) • Phat - A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef ∧
        (Phat - A₂ᵀ * A₂).PosDef ∧
        ((2 : ℝ) • Phat - A₁ᵀ * A₁ + A₂ᵀ * A₂).PosDef) ∧
      (1 < (A₁ᵀ * A₁).l2CondNumber ∧ Phat.l2CondNumber < (A₁ᵀ * A₁).l2CondNumber) ∧
      (A₂.rank = 1 ∧
        Module.finrank ℝ ↥(Module.End.eigenspace (ibs1PrecondMatrix A₁ A₂ Phat).mulVecLin 1) = 4 ∧
        Module.finrank ℝ ↥(Module.End.eigenspace (ibs2PrecondMatrix A₁ A₂ Phat).mulVecLin 1) = 5 ∧
        Module.finrank ℝ ↥(Module.End.eigenspace (ibs3PrecondMatrix A₁ A₂ Phat).mulVecLin 1) = 4 ∧
        Module.finrank ℝ ↥(Module.End.eigenspace (ibs4PrecondMatrix A₁ A₂ Phat).mulVecLin 1) = 5) ∧
      (spectralRadius ℂ ((ibs1IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
        spectralRadius ℂ ((ibs2IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
        spectralRadius ℂ ((ibs3IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
        spectralRadius ℂ ((ibs4IterMatrix A₁ A₂ Phat).map Complex.ofReal) < 1 ∧
        (∀ (b₁ : Fin 3 → ℝ) (b₂ : Fin 2 → ℝ) (x₀ : (Fin 3 ⊕ Fin 2) ⊕ Fin 2 → ℝ),
          Tendsto (fun k : ℕ ↦
              (splittingStep (ibs1M (Fin 3) (Fin 2) Phat) (ibs1N A₁ A₂ Phat)
                (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
            atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
          Tendsto (fun k : ℕ ↦
              (splittingStep (ibs2M (Fin 3) A₂ Phat) (ibs2N A₁ A₂ Phat)
                (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
            atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
          Tendsto (fun k : ℕ ↦
              (splittingStep (ibs3M (Fin 2) A₁ Phat) (ibs3N A₁ A₂ Phat)
                (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
            atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂)) ∧
          Tendsto (fun k : ℕ ↦
              (splittingStep (ibs4M A₁ A₂ Phat) (ibs4N A₁ A₂ Phat)
                (ilsBlockRhs A₁ b₁ b₂))^[k] x₀)
            atTop (nhds ((ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂))) ∧
        (∀ μ ∈ spectrum ℂ ((ibs1PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
          μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
        (∀ μ ∈ spectrum ℂ ((ibs2PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
          μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
        (∀ μ ∈ spectrum ℂ ((ibs3PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
          μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
        (∀ μ ∈ spectrum ℂ ((ibs4PrecondMatrix A₁ A₂ Phat).map Complex.ofReal),
          μ.im = 0 ∧ μ.re ∈ Set.Ioo 0 2) ∧
        (minpoly ℝ (ibs1PrecondMatrix A₁ A₂ Phat)).natDegree ≤ 5 ∧
        (minpoly ℝ (ibs2PrecondMatrix A₁ A₂ Phat)).natDegree ≤ 5 ∧
        (minpoly ℝ (ibs3PrecondMatrix A₁ A₂ Phat)).natDegree ≤ 5 ∧
        (minpoly ℝ (ibs4PrecondMatrix A₁ A₂ Phat)).natDegree ≤ 5 ∧
        ∀ (b₁ : Fin 3 → ℝ) (b₂ : Fin 2 → ℝ)
            (x₀ : EuclideanSpace ℝ ((Fin 3 ⊕ Fin 2) ⊕ Fin 2)),
          let xstar := (A₁ᵀ * A₁ - A₂ᵀ * A₂)⁻¹ *ᵥ (A₁ᵀ *ᵥ b₁ - A₂ᵀ *ᵥ b₂)
          (ibs1PrecondRhs A₁ Phat b₁ b₂ -
              (ibs1PrecondMatrix A₁ A₂ Phat).toEuclideanLin
                ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
                  (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ 5) = 0 ∧
            WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ 5) =
              (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
            (fun j ↦ WithLp.ofLp ((ibs1PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs1PrecondRhs A₁ Phat b₁ b₂) x₀ 5) (Sum.inl (Sum.inr j))) = xstar ∧
            ∀ y : Fin 2 → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
          (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂ -
              (ibs2PrecondMatrix A₁ A₂ Phat).toEuclideanLin
                ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
                  (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ 5) = 0 ∧
            WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ 5) =
              (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
            (fun j ↦ WithLp.ofLp ((ibs2PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs2PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ 5) (Sum.inl (Sum.inr j))) = xstar ∧
            ∀ y : Fin 2 → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
          (ibs3PrecondRhs A₁ Phat b₁ b₂ -
              (ibs3PrecondMatrix A₁ A₂ Phat).toEuclideanLin
                ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
                  (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ 5) = 0 ∧
            WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ 5) =
              (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
            (fun j ↦ WithLp.ofLp ((ibs3PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs3PrecondRhs A₁ Phat b₁ b₂) x₀ 5) (Sum.inl (Sum.inr j))) = xstar ∧
            ∀ y : Fin 2 → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y) ∧
          (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂ -
              (ibs4PrecondMatrix A₁ A₂ Phat).toEuclideanLin
                ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
                  (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ 5) = 0 ∧
            WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ 5) =
              (ilsBlockMatrix A₁ A₂)⁻¹ *ᵥ ilsBlockRhs A₁ b₁ b₂ ∧
            (fun j ↦ WithLp.ofLp ((ibs4PrecondMatrix A₁ A₂ Phat).gmresIterate
                (ibs4PrecondRhs A₁ A₂ Phat b₁ b₂) x₀ 5) (Sum.inl (Sum.inr j))) = xstar ∧
            ∀ y : Fin 2 → ℝ, ilsObjective A₁ A₂ b₁ b₂ xstar ≤ ilsObjective A₁ A₂ b₁ b₂ y)) := by
  dsimp only
  set A₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 4], ![1, 0]]
  set A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  set Phat : Matrix (Fin 2) (Fin 2) ℝ := ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁
  have hgram : A₁ᵀ * A₁ = diagonal ![(5 : ℝ), 16] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, Matrix.mul_apply, Fin.sum_univ_three]
    · norm_num
    · norm_num
  have hl1 : A₁.l1OpNorm = 4 := by
    rw [l1OpNorm_eq_sup_sum]
    refine le_antisymm ?_ ?_
    · rw [show (4 : ℝ) = ((4 : NNReal) : ℝ) by norm_num, NNReal.coe_le_coe]
      refine Finset.sup_le fun j _ ↦ ?_
      fin_cases j <;> simp [A₁, Fin.sum_univ_three]; norm_num
    · calc (4 : ℝ) = ((∑ i : Fin 3, ‖A₁ i 1‖₊ : NNReal) : ℝ) := by simp [A₁, Fin.sum_univ_three]
        _ ≤ _ := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin 2 ↦ ∑ i : Fin 3, ‖A₁ i j‖₊)
            (Finset.mem_univ (1 : Fin 2)))
  have hPhat_diag : Phat = diagonal ![(21 : ℝ), 32] := by
    rw [show Phat = ibsShiftedGram (A₁.l1OpNorm ^ 2) A₁ from rfl, ibsShiftedGram_def, hl1, hgram]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hA₂_diag : A₂ = diagonal ![(1 : ℝ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hA₂_ne : A₂ ≠ 0 := fun h0 ↦ by have h00 := congr_fun (congr_fun h0 0) 0; simp [A₂] at h00
  have hrk : A₂.rank = 1 := by
    rw [hA₂_diag, Matrix.rank_diagonal]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ ↦ Subtype.ext ?_⟩
    fin_cases i
    · rfl
    · simp at hi
  have hkerA₂ : Module.finrank ℝ ↥(LinearMap.ker A₂.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A₂.mulVecLin
    have hrange : Module.finrank ℝ ↥(LinearMap.range A₂.mulVecLin) = A₂.rank := rfl
    rw [Module.finrank_pi ℝ, Fintype.card_fin, hrange, hrk] at hrn; omega
  have hkerA₂T : Module.finrank ℝ ↥(LinearMap.ker A₂ᵀ.mulVecLin) = 1 := by
    obtain ⟨_, hker⟩ := rank_le_card_height_and_finrank_ker_transpose A₂
    rwa [Fintype.card_fin, hrk] at hker
  have hspd : (A₁ᵀ * A₁ - A₂ᵀ * A₂).PosDef := by
    have hdiff : A₁ᵀ * A₁ - A₂ᵀ * A₂ = diagonal ![(4 : ℝ), 16] := by
      rw [hgram, hA₂_diag, diagonal_transpose, diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    rw [hdiff]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hindef : (∃ b₁ b₂, ilsObjective A₁ A₂ b₁ b₂ 0 > 0) ∧
      (∃ b₁ b₂, ilsObjective A₁ A₂ b₁ b₂ 0 < 0) ∧
      ∀ b₁ b₂, ∃! x : Fin 2 → ℝ, ∀ y : Fin 2 → ℝ,
        ilsObjective A₁ A₂ b₁ b₂ x ≤ ilsObjective A₁ A₂ b₁ b₂ y := by
    refine ⟨⟨![1, 0, 0], 0, ?_⟩, ⟨0, ![1, 0], ?_⟩,
      fun b₁ b₂ ↦ (existsUnique_minimizer_ilsObjective_iff_posDef A₁ A₂ b₁ b₂).mpr hspd⟩
    · rw [ilsObjective_eq_dotProduct_sub]; simp [dotProduct, Fin.sum_univ_three]
    · rw [ilsObjective_eq_dotProduct_sub]; simp [dotProduct, Fin.sum_univ_two]
  have hcond1 : 1 < (A₁ᵀ * A₁).l2CondNumber := by
    rw [hgram, l2CondNumber_diagonal_fin_two (by norm_num) (by norm_num)]; norm_num
  have hcond_lt : Phat.l2CondNumber < (A₁ᵀ * A₁).l2CondNumber := by
    rw [hPhat_diag, hgram, l2CondNumber_diagonal_fin_two (by norm_num) (by norm_num),
      l2CondNumber_diagonal_fin_two (by norm_num) (by norm_num)]; norm_num
  have hα : 0 < A₁.l1OpNorm ^ 2 := l1OpNorm_sq_pos_of_ils_posDef hspd
  obtain ⟨hP, hD, h2s, hP2, h2a, hr1, hr2, hr3, hr4, hconv, hs1, hs2, hs3, hs4,
      hm1, hm2, hm3, hm4, hd1, hd2, hd3, hd4, hgmres⟩ :=
    ibsShiftedGram_guarantees_aux hspd hα
  simp only [Fintype.card_fin] at hm1 hm2 hm3 hm4 hd1 hd2 hd3 hd4 hgmres
  rw [hrk] at hm1 hm3
  refine ⟨hgram, hl1, hPhat_diag, hA₂_ne, hkerA₂, hkerA₂T, hindef,
    ⟨hspd, hP, hD, h2s, hP2, h2a⟩, ⟨hcond1, hcond_lt⟩,
    ⟨hrk, hm1, hm2, hm3, hm4⟩,
    hr1, hr2, hr3, hr4, hconv, hs1, hs2, hs3, hs4, hd1, hd2, hd3, hd4, fun b₁ b₂ x₀ ↦ ?_⟩
  exact (hgmres b₁ b₂ x₀).2

end MasterWitness

end Papers.arxiv_2603_00419

