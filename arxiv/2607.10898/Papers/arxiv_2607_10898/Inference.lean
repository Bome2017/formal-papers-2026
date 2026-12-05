module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadja Gruber, Lukas Neumann, Ander Biguri,
   Gyeongha Hwang, Markus Haltmeier, Johannes Schwab, "Design Choices in Splitting-Based
   Self-Supervised Sparse-View CT Reconstruction", arXiv:2607.10898 (v1),
   https://arxiv.org/abs/2607.10898v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2607_10898.Defs

/-!
# Preprocessing Schemes, Self-Supervised Losses, and Inference Strategies

This module formalizes the sinogram preprocessing operators, self-supervised training losses, and
inference strategies from Section II-C–D and Section III-A of Gruber et al., *Design Choices in
Splitting-Based Self-Supervised Sparse-View CT Reconstruction* (`arXiv:2607.10898v1`). All results
in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_10898.zeroFillPreproc`, `Papers.arxiv_2607_10898.sinogramConv3x3`,
  `Papers.arxiv_2607_10898.latticeKernel`, `Papers.arxiv_2607_10898.angularKernel`,
  `Papers.arxiv_2607_10898.detectorKernel`, and `Papers.arxiv_2607_10898.interpPreproc`:
  zero-filling and $3 \times 3$ convolution-based linear interpolation preprocessing operators
  (`manuscript.tex:185-191,513-528`).
* `Papers.arxiv_2607_10898.dataDomainLoss` and `Papers.arxiv_2607_10898.imageDomainLoss`:
  self-supervised data-domain and reconstruction-domain training losses $\mathcal{L}^Y(\theta)$
  and $\mathcal{L}^X(\theta)$ (`manuscript.tex:193-204`).
* `Papers.arxiv_2607_10898.directInference`, `Papers.arxiv_2607_10898.averageInference`,
  `Papers.arxiv_2607_10898.averageInferenceCompl`, `Papers.arxiv_2607_10898.refinedEmbed`,
  and `Papers.arxiv_2607_10898.invariantInference`: Direct Inference (D-inf), Average Inference
  (A-inf), and refined-grid $\mathcal{P}$-invariant inference ($\mathcal{P}$-inf)
  (`manuscript.tex:206-264`).
* `Papers.arxiv_2607_10898.not_isPartitionInvariant_directInference_id`,
  `Papers.arxiv_2607_10898.not_isPartitionInvariant_averageInference_twoPoint`, and
  `Papers.arxiv_2607_10898.isPartitionInvariant_restrict_invariantInferenceSinogram`:
  non-invariance of D-inf and A-inf versus exact $\mathcal{P}$-invariance of split-indexed
  $\mathcal{P}$-inf on the embedded coarse sinogram grid.

## Source correspondence

* `manuscript.tex:185-204` and `manuscript.tex:513-528`:
  zero-filling and linear-interpolation preprocessing with kernels $\kappa_{\mathrm{lat}}$,
  $\kappa_{\mathrm{ang}}$, and $\kappa_{\mathrm{det}}$, together with $\mathcal{L}^Y$ and
  $\mathcal{L}^X$.
* `manuscript.tex:206-264`: Direct Inference (D-inf), Average Inference (A-inf), and refined-grid
  sinogram-space inference ($\mathcal{P}$-inf).

## Formalization Notes

* In `manuscript.tex:231-263`, the refined-grid inference ($\mathcal{P}$-inf) writes a fixed
  refined mask $\mathbf{M}_{\bar{\Omega}}$ inside the sum over $\Omega \in \mathcal{P}$ without
  dividing by $|\mathcal{P}|$ on $\bar{\Omega}$, while describing it as "ensuring the
  $\Omega$-component is never averaged into itself and thus restoring $\mathcal{P}$-invariance".
  Both the verbatim unindexed formula (`invariantInferenceObservedRaw`, proved to fail
  $\mathcal{P}$-invariance in `not_isPartitionInvariant_restrict_invariantInferenceObservedRaw`)
  and the split-indexed refined assembly (`invariantInferenceObserved` / `invariantInference`,
  where each split $\Omega \in \mathcal{P}$ receives predictions from $\mathbf{M}_{\Omega^c} y$ on
  its embedded support $\iota(\Omega)$) are formalized; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2607_10898

open Finset Matrix
open scoped BigOperators Matrix

section PreprocessingAndTraining

/-- Zero-filling preprocessing operator (`manuscript.tex:188`): leaves masked entries in $\Omega$
as zero, i.e., $g^{\Omega^c}(\mathbf{M}_{\Omega^c} y) = \mathbf{M}_{\Omega^c} y$. -/
def zeroFillPreproc {ι κ : Type*} (_Ω : Finset (ι × κ)) (z : Matrix ι κ ℝ) : Matrix ι κ ℝ := z

theorem zeroFillPreproc_def {ι κ : Type*} (Ω : Finset (ι × κ)) :
    zeroFillPreproc Ω = fun z : Matrix ι κ ℝ ↦ z := rfl

@[simp, grind =]
theorem zeroFillPreproc_apply {ι κ : Type*} (Ω : Finset (ι × κ)) (z : Matrix ι κ ℝ) :
    zeroFillPreproc Ω z = z := rfl

/-- Discrete two-dimensional zero-padded sinogram convolution $(y * \kappa)_{i, j}$ on
$\mathbb{R}^{m \times n}$ by a $3 \times 3$ kernel $\kappa \in \mathbb{R}^{3 \times 3}$ centered at
$(1, 1)$ (`manuscript.tex:515-527`). -/
def sinogramConv3x3 {m n : ℕ} (y : Matrix (Fin m) (Fin n) ℝ) (κ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦
    ∑ a : Fin 3, ∑ b : Fin 3,
      let row : ℤ := (i.1 : ℤ) + (a.1 : ℤ) - 1
      let col : ℤ := (j.1 : ℤ) + (b.1 : ℤ) - 1
      if hr : 0 ≤ row ∧ row < m then
        if hc : 0 ≤ col ∧ col < n then
          y ⟨row.toNat, by omega⟩ ⟨col.toNat, by omega⟩ * κ a b
        else 0
      else 0

theorem sinogramConv3x3_def {m n : ℕ} (y : Matrix (Fin m) (Fin n) ℝ)
    (κ : Matrix (Fin 3) (Fin 3) ℝ) :
    sinogramConv3x3 y κ =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦
        ∑ a : Fin 3, ∑ b : Fin 3,
          let row : ℤ := (i.1 : ℤ) + (a.1 : ℤ) - 1
          let col : ℤ := (j.1 : ℤ) + (b.1 : ℤ) - 1
          if hr : 0 ≤ row ∧ row < m then
            if hc : 0 ≤ col ∧ col < n then
              y ⟨row.toNat, by omega⟩ ⟨col.toNat, by omega⟩ * κ a b
            else 0
          else 0 := rfl

@[simp]
theorem sinogramConv3x3_apply {m n : ℕ} (y : Matrix (Fin m) (Fin n) ℝ)
    (κ : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin m) (j : Fin n) :
    sinogramConv3x3 y κ i j =
      ∑ a : Fin 3, ∑ b : Fin 3,
        let row : ℤ := (i.1 : ℤ) + (a.1 : ℤ) - 1
        let col : ℤ := (j.1 : ℤ) + (b.1 : ℤ) - 1
        if hr : 0 ≤ row ∧ row < m then
          if hc : 0 ≤ col ∧ col < n then
            y ⟨row.toNat, by omega⟩ ⟨col.toNat, by omega⟩ * κ a b
          else 0
        else 0 := rfl

/-- Four-neighbor lattice linear-interpolation kernel $\kappa_{\mathrm{lat}}$
(`manuscript.tex:519-524`). -/
noncomputable def latticeKernel : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 4 : ℝ) • Matrix.of fun a b : Fin 3 ↦
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0

/-- Angular linear-interpolation kernel $\kappa_{\mathrm{ang}} = \frac{1}{2}[1, 0, 1]$ along the
projection-angle axis (`manuscript.tex:525`). -/
noncomputable def angularKernel : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of fun a b : Fin 3 ↦
    if b = 1 ∧ (a = 0 ∨ a = 2) then 1 else 0

/-- Detector-direction linear-interpolation kernel $\kappa_{\mathrm{det}} = \frac{1}{2}[1, 0, 1]^T$
along the detector-bin axis (`manuscript.tex:526`). -/
noncomputable def detectorKernel : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • Matrix.of fun a b : Fin 3 ↦
    if a = 1 ∧ (b = 0 ∨ b = 2) then 1 else 0

@[simp]
theorem latticeKernel_center : latticeKernel 1 1 = 0 := by
  simp [latticeKernel]

@[simp]
theorem angularKernel_center : angularKernel 1 1 = 0 := by
  simp [angularKernel]

@[simp]
theorem detectorKernel_center : detectorKernel 1 1 = 0 := by
  simp [detectorKernel]

/-- Convolution-based interpolation preprocessing (`manuscript.tex:515`):
$\mathbf{M}_\Omega (z * \kappa) + \mathbf{M}_{\Omega^c} z$, replacing masked entries in $\Omega$ by
their local neighbor average while keeping unmasked entries in $\Omega^c$ intact. -/
noncomputable def interpPreproc {m n : ℕ} (κ : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω : Finset (Fin m × Fin n)) (z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  maskSinogram Ω (sinogramConv3x3 z κ) + maskSinogram Ωᶜ z

theorem interpPreproc_def {m n : ℕ} (κ : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω : Finset (Fin m × Fin n)) (z : Matrix (Fin m) (Fin n) ℝ) :
    interpPreproc κ Ω z = maskSinogram Ω (sinogramConv3x3 z κ) + maskSinogram Ωᶜ z := rfl

@[simp]
theorem interpPreproc_apply_of_mem {m n : ℕ} (κ : Matrix (Fin 3) (Fin 3) ℝ)
    {Ω : Finset (Fin m × Fin n)} (z : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} {j : Fin n}
    (h : (i, j) ∈ Ω) :
    interpPreproc κ Ω z i j = sinogramConv3x3 z κ i j := by
  have hnc : (i, j) ∉ Ωᶜ := by simp [h]
  rw [interpPreproc_def, Matrix.add_apply, maskSinogram_apply_of_mem _ h,
    maskSinogram_apply_of_notMem _ hnc, add_zero]

@[simp]
theorem interpPreproc_apply_of_notMem {m n : ℕ} (κ : Matrix (Fin 3) (Fin 3) ℝ)
    {Ω : Finset (Fin m × Fin n)} (z : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} {j : Fin n}
    (h : (i, j) ∉ Ω) :
    interpPreproc κ Ω z i j = z i j := by
  have hc : (i, j) ∈ Ωᶜ := by simp [h]
  rw [interpPreproc_def, Matrix.add_apply, maskSinogram_apply_of_notMem _ h,
    maskSinogram_apply_of_mem _ hc, zero_add]

/-- Self-supervised data-domain training objective $\mathcal{L}^Y(\theta)$ (`manuscript.tex:196`):
$\frac{1}{|\mathcal{P}|} \sum_{\Omega \in \mathcal{P}} \|\mathbf{M}_\Omega A(f_\theta((B \circ
g^{\Omega^c})(\mathbf{M}_{\Omega^c} y))) - \mathbf{M}_\Omega y\|_2^2$. -/
noncomputable def dataDomainLoss {X ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (A : X → Matrix ι κ ℝ) (B : Matrix ι κ ℝ → X)
    (g : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) : ℝ :=
  (P.parts.card : ℝ)⁻¹ *
    ∑ Ω ∈ P.parts,
      frobeniusNormSq
        (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ y))))) - maskSinogram Ω y)

theorem dataDomainLoss_def {X ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (A : X → Matrix ι κ ℝ) (B : Matrix ι κ ℝ → X)
    (g : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) :
    dataDomainLoss P A B g fθ y =
      (P.parts.card : ℝ)⁻¹ *
        ∑ Ω ∈ P.parts,
          frobeniusNormSq
            (maskSinogram Ω (A (fθ (B (g Ω (maskSinogram Ωᶜ y))))) - maskSinogram Ω y) := rfl

theorem dataDomainLoss_nonneg {X ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (A : X → Matrix ι κ ℝ) (B : Matrix ι κ ℝ → X)
    (g : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) :
    0 ≤ dataDomainLoss P A B g fθ y := by
  rw [dataDomainLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ frobeniusNormSq_nonneg _)

/-- Self-supervised reconstruction-domain (Noise2Inverse) training objective
$\mathcal{L}^X(\theta)$ (`manuscript.tex:201`) in a normed reconstruction space $X$:
$\frac{1}{|\mathcal{P}|} \sum_{\Omega \in \mathcal{P}}
\|f_\theta(B(g^{\Omega^c}(\mathbf{M}_{\Omega^c} y))) - B(g^{\Omega}(\mathbf{M}_\Omega y))\|^2$. -/
noncomputable def imageDomainLoss {X ι κ : Type*} [SeminormedAddCommGroup X]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (B : Matrix ι κ ℝ → X)
    (gCompl gObs : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) : ℝ :=
  (P.parts.card : ℝ)⁻¹ *
    ∑ Ω ∈ P.parts,
      ‖fθ (B (gCompl Ω (maskSinogram Ωᶜ y))) - B (gObs Ω (maskSinogram Ω y))‖ ^ 2

theorem imageDomainLoss_def {X ι κ : Type*} [SeminormedAddCommGroup X]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (B : Matrix ι κ ℝ → X)
    (gCompl gObs : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) :
    imageDomainLoss P B gCompl gObs fθ y =
      (P.parts.card : ℝ)⁻¹ *
        ∑ Ω ∈ P.parts,
          ‖fθ (B (gCompl Ω (maskSinogram Ωᶜ y))) - B (gObs Ω (maskSinogram Ω y))‖ ^ 2 := rfl

end PreprocessingAndTraining

section InferenceStrategies

/-- Direct Inference (D-inf, `manuscript.tex:218`): $\hat{x} = f_{\theta^*}(B y)$. -/
def directInference {X ι κ : Type*} (B : Matrix ι κ ℝ → X) (fθ : X → X) (y : Matrix ι κ ℝ) : X :=
  fθ (B y)

theorem directInference_def {X ι κ : Type*} (B : Matrix ι κ ℝ → X) (fθ : X → X) :
    directInference B fθ = fun y ↦ fθ (B y) := rfl

@[simp, grind =]
theorem directInference_apply {X ι κ : Type*} (B : Matrix ι κ ℝ → X) (fθ : X → X)
    (y : Matrix ι κ ℝ) :
    directInference B fθ y = fθ (B y) := rfl

/-- Average Inference (A-inf, `manuscript.tex:224-225`): averages sub-reconstructions
across all splits $\Omega \in \mathcal{P}$:
$\hat{x} = \frac{1}{|\mathcal{P}|} \sum_{\Omega \in \mathcal{P}} f_{\theta^*}((B \circ
g^{\Omega^c})(\mathbf{M}_\Omega y))$. -/
noncomputable def averageInference {X ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [AddCommMonoid X] [Module ℝ X]
    (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (B : Matrix ι κ ℝ → X)
    (g : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) : X :=
  (P.parts.card : ℝ)⁻¹ •
    ∑ Ω ∈ P.parts, fθ (B (g Ω (maskSinogram Ω y)))

theorem averageInference_def {X ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [AddCommMonoid X] [Module ℝ X]
    (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (B : Matrix ι κ ℝ → X)
    (g : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) :
    averageInference P B g fθ y =
      (P.parts.card : ℝ)⁻¹ • ∑ Ω ∈ P.parts, fθ (B (g Ω (maskSinogram Ω y))) := rfl

/-- Complementary-mask Average Inference variant, feeding $\mathbf{M}_{\Omega^c} y$ into
$B \circ g^{\Omega^c}$ on each split $\Omega \in \mathcal{P}$ so each branch matches the training
input distribution. -/
noncomputable def averageInferenceCompl {X ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [AddCommMonoid X] [Module ℝ X]
    (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (B : Matrix ι κ ℝ → X)
    (g : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) : X :=
  (P.parts.card : ℝ)⁻¹ •
    ∑ Ω ∈ P.parts, fθ (B (g Ω (maskSinogram Ωᶜ y)))

theorem averageInferenceCompl_def {X ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [AddCommMonoid X] [Module ℝ X]
    (P : Finpartition (Finset.univ : Finset (ι × κ)))
    (B : Matrix ι κ ℝ → X)
    (g : Finset (ι × κ) → Matrix ι κ ℝ → Matrix ι κ ℝ)
    (fθ : X → X) (y : Matrix ι κ ℝ) :
    averageInferenceCompl P B g fθ y =
      (P.parts.card : ℝ)⁻¹ • ∑ Ω ∈ P.parts, fθ (B (g Ω (maskSinogram Ωᶜ y))) := rfl

/-- Complementary-mask Average Inference (`averageInferenceCompl`) also fails
$\mathcal{P}$-invariance in general (`manuscript.tex:228`): for $|\mathcal{P}| \ge 3$, every split
$\Omega' \ne \Omega$ keeps $\Omega \subseteq (\Omega')^c$, so averaging the sub-reconstructions in
image space mixes $\mathbf{M}_\Omega y$ back into the $\Omega$-coordinates with weight
$(|\mathcal{P}| - 1) / |\mathcal{P}| \ne 0$. -/
theorem not_isPartitionInvariant_averageInferenceCompl_threePoint :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 3 × Fin 1)),
      ¬ IsPartitionInvariant P (averageInferenceCompl P id zeroFillPreproc id) := by
  let P₀ : Finpartition (Finset.univ : Finset (Fin 3 × Fin 1)) := ⊥
  refine ⟨P₀, ?_⟩
  intro hinv
  have hmem0 : ({((0 : Fin 3), (0 : Fin 1))} : Finset (Fin 3 × Fin 1)) ∈ P₀.parts := by
    rw [Finpartition.mem_bot_iff]
    exact ⟨(0, 0), Finset.mem_univ _, rfl⟩
  let z : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hcompl :
      maskSinogram ({((0 : Fin 3), (0 : Fin 1))} : Finset (Fin 3 × Fin 1))ᶜ
        (0 : Matrix (Fin 3) (Fin 1) ℝ) =
        maskSinogram ({((0 : Fin 3), (0 : Fin 1))} : Finset (Fin 3 × Fin 1))ᶜ z := by
    ext i j
    fin_cases j
    fin_cases i <;> simp [z, maskSinogram_apply]
  have heq := hinv _ hmem0 (0 : Matrix (Fin 3) (Fin 1) ℝ) z hcompl
  have h00 := congr_fun (congr_fun heq 0) 0
  have hcard : P₀.parts.card = 3 := by
    change #(⊥ : Finpartition (Finset.univ : Finset (Fin 3 × Fin 1))).parts = 3
    rw [Finpartition.card_bot]
    decide
  have hzero_sum :
      averageInferenceCompl P₀ (id : Matrix (Fin 3) (Fin 1) ℝ → Matrix (Fin 3) (Fin 1) ℝ)
        zeroFillPreproc id (0 : Matrix (Fin 3) (Fin 1) ℝ) = 0 := by
    simp [averageInferenceCompl_def]
  have hz_eval :
      averageInferenceCompl P₀ (id : Matrix (Fin 3) (Fin 1) ℝ → Matrix (Fin 3) (Fin 1) ℝ)
        zeroFillPreproc id z 0 0 = 2 / 3 := by
    rw [averageInferenceCompl_def, hcard]
    simp only [Nat.cast_ofNat, id_eq, zeroFillPreproc_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    have hparts : P₀.parts =
        {({((0 : Fin 3), (0 : Fin 1))} : Finset (Fin 3 × Fin 1)),
         {((1 : Fin 3), (0 : Fin 1))},
         {((2 : Fin 3), (0 : Fin 1))}} := by
      ext Ω
      rw [Finpartition.mem_bot_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and, Prod.exists,
        Fin.exists_fin_one]
      constructor
      · rintro ⟨a, rfl⟩
        fin_cases a <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    rw [hparts]
    simp [z, maskSinogram_apply]
    norm_num
  have hself : ((0 : Fin 3), (0 : Fin 1)) ∈
      ({((0 : Fin 3), (0 : Fin 1))} : Finset (Fin 3 × Fin 1)) := by simp
  rw [maskSinogram_apply_of_mem _ hself, maskSinogram_apply_of_mem _ hself,
    hzero_sum, hz_eval] at h00
  norm_num at h00

/-- Forward projections of Direct Inference are not $\mathcal{P}$-invariant in general
(`manuscript.tex:228`): for $A = B = \mathrm{id}$ and $f_\theta = \mathrm{id}$, $A(\hat{x}) = y$
fails $\mathcal{P}$-invariance on any nonempty grid. -/
theorem not_isPartitionInvariant_directInference_id :
    ¬ IsPartitionInvariant
      (Finpartition.indiscrete (Finset.univ_nonempty (α := Fin 1 × Fin 1)).ne_empty)
      (directInference id id) := by
  intro hinv
  have hpart : (Finset.univ : Finset (Fin 1 × Fin 1)) ∈
      (Finpartition.indiscrete (Finset.univ_nonempty (α := Fin 1 × Fin 1)).ne_empty).parts := by
    simp [Finpartition.indiscrete]
  have h01 := hinv Finset.univ hpart 0 (Matrix.of 1) (by simp)
  have hval := congr_fun (congr_fun h01 0) 0
  norm_num [directInference_apply, maskSinogram_univ] at hval

/-- Forward projections of Average Inference are not $\mathcal{P}$-invariant in general
(`manuscript.tex:228`): even on a two-element partition, averaging in image space mixes the
$\Omega$-branch into the $\Omega$-coordinates of $A(\hat{x})$. -/
theorem not_isPartitionInvariant_averageInference_twoPoint :
    ∃ P : Finpartition (Finset.univ : Finset (Fin 2 × Fin 1)),
      ¬ IsPartitionInvariant P (averageInference P id zeroFillPreproc id) := by
  let P₀ : Finpartition (Finset.univ : Finset (Fin 2 × Fin 1)) := ⊥
  refine ⟨P₀, ?_⟩
  intro hinv
  have hmem0 : ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1)) ∈ P₀.parts := by
    rw [Finpartition.mem_bot_iff]
    exact ⟨(0, 0), Finset.mem_univ _, rfl⟩
  let z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hcompl :
      maskSinogram ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1))ᶜ
        (0 : Matrix (Fin 2) (Fin 1) ℝ) =
        maskSinogram ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1))ᶜ z := by
    ext i j
    fin_cases j
    fin_cases i <;> simp [z, maskSinogram_apply]
  have heq := hinv _ hmem0 (0 : Matrix (Fin 2) (Fin 1) ℝ) z hcompl
  have h00 := congr_fun (congr_fun heq 0) 0
  have hcard : P₀.parts.card = 2 := by
    change #(⊥ : Finpartition (Finset.univ : Finset (Fin 2 × Fin 1))).parts = 2
    rw [Finpartition.card_bot]
    decide
  have hbot_sum :
      averageInference P₀ (id : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ)
        zeroFillPreproc id z = (2 : ℝ)⁻¹ • z := by
    rw [averageInference_def, hcard]
    simp only [Nat.cast_ofNat, id_eq, zeroFillPreproc_apply, sum_parts_maskSinogram]
  have hzero_sum :
      averageInference P₀ (id : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ)
        zeroFillPreproc id (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by
    simp [averageInference_def]
  have hself : ((0 : Fin 2), (0 : Fin 1)) ∈
      ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1)) := by simp
  rw [maskSinogram_apply_of_mem _ hself, maskSinogram_apply_of_mem _ hself,
    hzero_sum, hbot_sum] at h00
  simp [z] at h00

/-- Refined angular sampling embedding $\iota(i, j) = (r i, j)$ (0-indexed version of
$\iota(i, j) = (r(i - 1) + 1, j)$ in `manuscript.tex:234`) mapping coarse sinogram indices
`Fin m × Fin n` injectively into the refined grid `Fin (r * m) × Fin n` for $r > 0$. -/
def refinedEmbed {m n r : ℕ} (hr : 0 < r) (p : Fin m × Fin n) : Fin (r * m) × Fin n :=
  (⟨r * p.1.1, by nlinarith [p.1.2]⟩, p.2)

theorem refinedEmbed_def {m n r : ℕ} (hr : 0 < r) (p : Fin m × Fin n) :
    refinedEmbed hr p = (⟨r * p.1.1, by nlinarith [p.1.2]⟩, p.2) := rfl

@[simp]
theorem refinedEmbed_fst_val {m n r : ℕ} (hr : 0 < r) (p : Fin m × Fin n) :
    (refinedEmbed hr p).1.1 = r * p.1.1 := rfl

@[simp]
theorem refinedEmbed_snd {m n r : ℕ} (hr : 0 < r) (p : Fin m × Fin n) :
    (refinedEmbed hr p).2 = p.2 := rfl

theorem refinedEmbed_injective {m n r : ℕ} (hr : 0 < r) :
    Function.Injective (refinedEmbed (m := m) (n := n) hr) := by
  rintro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ h
  simp only [refinedEmbed, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨hri, rfl⟩ := h
  have hi_eq : i₁ = i₂ := Nat.eq_of_mul_eq_mul_left hr hri
  subst hi_eq
  rfl

/-- Embedded coordinate subset $\iota(\Omega) \subseteq [r m] \times [n]$ on the refined sinogram
grid (`manuscript.tex:235-238`). -/
def refinedSupport {m n r : ℕ} (hr : 0 < r) (Ω : Finset (Fin m × Fin n)) :
    Finset (Fin (r * m) × Fin n) :=
  Ω.map ⟨refinedEmbed hr, refinedEmbed_injective hr⟩

theorem mem_refinedSupport_iff {m n r : ℕ} (hr : 0 < r) {Ω : Finset (Fin m × Fin n)}
    {q : Fin (r * m) × Fin n} :
    q ∈ refinedSupport hr Ω ↔ ∃ p ∈ Ω, refinedEmbed hr p = q := by
  simp [refinedSupport]

@[simp]
theorem refinedEmbed_mem_refinedSupport_iff {m n r : ℕ} (hr : 0 < r)
    {Ω : Finset (Fin m × Fin n)} {p : Fin m × Fin n} :
    refinedEmbed hr p ∈ refinedSupport hr Ω ↔ p ∈ Ω := by
  simp [refinedSupport]

theorem refinedSupport_disjoint {m n r : ℕ} (hr : 0 < r) {Ω₁ Ω₂ : Finset (Fin m × Fin n)}
    (h : Disjoint Ω₁ Ω₂) :
    Disjoint (refinedSupport hr Ω₁) (refinedSupport hr Ω₂) := by
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  rw [mem_refinedSupport_iff] at hq₁ hq₂
  rcases hq₁ with ⟨p₁, hp₁, rfl⟩
  rcases hq₂ with ⟨p₂, hp₂, hp_eq⟩
  cases refinedEmbed_injective hr hp_eq
  exact Finset.disjoint_left.mp h hp₁ hp₂

/-- Restriction / pullback of a refined sinogram $\hat{y} \in \mathbb{R}^{(r m) \times n}$ along
the coarse-angle embedding $\iota$ (`manuscript.tex:234,263`). -/
def restrictRefinedSinogram {m n r : ℕ} (hr : 0 < r)
    (yRef : Matrix (Fin (r * m)) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ yRef (refinedEmbed hr (i, j)).1 (refinedEmbed hr (i, j)).2

theorem restrictRefinedSinogram_def {m n r : ℕ} (hr : 0 < r)
    (yRef : Matrix (Fin (r * m)) (Fin n) ℝ) :
    restrictRefinedSinogram hr yRef =
      Matrix.of fun i j ↦ yRef (refinedEmbed hr (i, j)).1 (refinedEmbed hr (i, j)).2 := rfl

@[simp]
theorem restrictRefinedSinogram_apply {m n r : ℕ} (hr : 0 < r)
    (yRef : Matrix (Fin (r * m)) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    restrictRefinedSinogram hr yRef i j =
      yRef (refinedEmbed hr (i, j)).1 (refinedEmbed hr (i, j)).2 := rfl

/-- Full coarse-angle embed support $\bar{\Omega}_{\mathrm{obs}} = \iota([m] \times [n]) \subseteq
[r m] \times [n]$ representing all observed projection angles in the refined sinogram grid
(`manuscript.tex:235-238`). -/
def refinedObservedGrid {m n r : ℕ} (hr : 0 < r) : Finset (Fin (r * m) × Fin n) :=
  refinedSupport hr Finset.univ

theorem refinedObservedGrid_def {m n r : ℕ} (hr : 0 < r) :
    refinedObservedGrid (m := m) (n := n) hr = refinedSupport hr Finset.univ := rfl

theorem refinedSupport_subset_refinedObservedGrid {m n r : ℕ} (hr : 0 < r)
    (Ω : Finset (Fin m × Fin n)) :
    refinedSupport hr Ω ⊆ refinedObservedGrid hr := by
  unfold refinedObservedGrid
  exact Finset.map_subset_map.mpr (Finset.subset_univ Ω)

/-- Partition-invariant refined sinogram prediction on the observed coarse angles
(`manuscript.tex:232,241-247`): for each split $\Omega \in \mathcal{P}$, the refined prediction on
$\iota(\Omega)$ is computed exclusively from the complementary measurements $\mathbf{M}_{\Omega^c}
y$, ensuring the $\Omega$-component is never averaged into itself. -/
noncomputable def invariantInferenceObserved {X : Type*} {m n r : ℕ} (hr : 0 < r)
    (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (Adense : X → Matrix (Fin (r * m)) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin (r * m)) (Fin n) ℝ :=
  ∑ Ω ∈ P.parts,
    maskSinogram (refinedSupport hr Ω) (Adense (fθ (B (g Ω (maskSinogram Ωᶜ y)))))

theorem invariantInferenceObserved_def {X : Type*} {m n r : ℕ} (hr : 0 < r)
    (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (Adense : X → Matrix (Fin (r * m)) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ) :
    invariantInferenceObserved hr P Adense B g fθ y =
      ∑ Ω ∈ P.parts,
        maskSinogram (refinedSupport hr Ω) (Adense (fθ (B (g Ω (maskSinogram Ωᶜ y))))) := rfl

/-- Refined sinogram prediction on the unobserved refined angles $\bar{\Omega}^c$
(`manuscript.tex:250-257`), averaging dense forward projections across splits. -/
noncomputable def invariantInferenceUnobserved {X : Type*} {m n r : ℕ} (hr : 0 < r)
    (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (Adense : X → Matrix (Fin (r * m)) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ)
    (subInputMask : Finset (Fin m × Fin n) → Finset (Fin m × Fin n)) :
    Matrix (Fin (r * m)) (Fin n) ℝ :=
  (P.parts.card : ℝ)⁻¹ •
    ∑ Ω ∈ P.parts,
      maskSinogram (refinedObservedGrid hr)ᶜ
        (Adense (fθ (B (g Ω (maskSinogram (subInputMask Ω) y)))))

theorem invariantInferenceUnobserved_def {X : Type*} {m n r : ℕ} (hr : 0 < r)
    (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (Adense : X → Matrix (Fin (r * m)) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ)
    (subInputMask : Finset (Fin m × Fin n) → Finset (Fin m × Fin n)) :
    invariantInferenceUnobserved hr P Adense B g fθ y subInputMask =
      (P.parts.card : ℝ)⁻¹ •
        ∑ Ω ∈ P.parts,
          maskSinogram (refinedObservedGrid hr)ᶜ
            (Adense (fθ (B (g Ω (maskSinogram (subInputMask Ω) y))))) := rfl

/-- Complete $\mathcal{P}$-invariant inference ($\mathcal{P}$-inf, `manuscript.tex:259-263`)
mapping sinograms $y \in \mathbb{R}^{m \times n}$ to reconstructed images $\hat{x} =
B_{\mathrm{dense}}(\hat{y}_{\bar{\Omega}} + \hat{y}_{\bar{\Omega}^c}) \in X$. -/
noncomputable def invariantInference {X : Type*} {m n r : ℕ} (hr : 0 < r)
    (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (Adense : X → Matrix (Fin (r * m)) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ → X)
    (Bdense : Matrix (Fin (r * m)) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ) : X :=
  Bdense (invariantInferenceObserved hr P Adense B g fθ y +
    invariantInferenceUnobserved hr P Adense B g fθ y compl)

theorem invariantInference_def {X : Type*} {m n r : ℕ} (hr : 0 < r)
    (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (Adense : X → Matrix (Fin (r * m)) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ → X)
    (Bdense : Matrix (Fin (r * m)) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ) :
    invariantInference hr P Adense B Bdense g fθ y =
      Bdense (invariantInferenceObserved hr P Adense B g fθ y +
        invariantInferenceUnobserved hr P Adense B g fθ y compl) := rfl

/-- On the observed coarse grid $[m] \times [n]$ embedded via $\iota$, the combined refined
sinogram $\hat{y}_{\bar{\Omega}} + \hat{y}_{\bar{\Omega}^c}$ of $\mathcal{P}$-invariant inference
is genuinely $\mathcal{P}$-invariant (`manuscript.tex:232,263`). -/
theorem isPartitionInvariant_restrict_invariantInferenceSinogram {X : Type*} {m n r : ℕ}
    (hr : 0 < r) (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (Adense : X → Matrix (Fin (r * m)) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (subInputMask : Finset (Fin m × Fin n) → Finset (Fin m × Fin n)) :
    IsPartitionInvariant P fun y ↦
      restrictRefinedSinogram hr
        (invariantInferenceObserved hr P Adense B g fθ y +
          invariantInferenceUnobserved hr P Adense B g fθ y subInputMask) := by
  intro Ω hΩ y z hyz
  rw [maskSinogram_eq_iff]
  intro i j hij
  have hemb_obs : refinedEmbed hr (i, j) ∈ refinedObservedGrid hr := by
    unfold refinedObservedGrid
    rw [refinedEmbed_mem_refinedSupport_iff]
    exact Finset.mem_univ _
  have hemb_not_compl : refinedEmbed hr (i, j) ∉ (refinedObservedGrid hr)ᶜ := by
    simp [hemb_obs]
  have hunobs_zero : ∀ w : Matrix (Fin m) (Fin n) ℝ,
      invariantInferenceUnobserved hr P Adense B g fθ w subInputMask
        (refinedEmbed hr (i, j)).1 (refinedEmbed hr (i, j)).2 = 0 := by
    intro w
    unfold invariantInferenceUnobserved
    rw [Matrix.smul_apply, Matrix.sum_apply]
    have hsum0 : ∑ Ω' ∈ P.parts,
        maskSinogram (refinedObservedGrid hr)ᶜ
          (Adense (fθ (B (g Ω' (maskSinogram (subInputMask Ω') w)))))
          (refinedEmbed hr (i, j)).1 (refinedEmbed hr (i, j)).2 = 0 := by
      refine Finset.sum_eq_zero fun Ω' _ ↦ ?_
      exact maskSinogram_apply_of_notMem _ hemb_not_compl
    rw [hsum0, smul_zero]
  have hobs_eval : ∀ w : Matrix (Fin m) (Fin n) ℝ,
      invariantInferenceObserved hr P Adense B g fθ w
        (refinedEmbed hr (i, j)).1 (refinedEmbed hr (i, j)).2 =
        Adense (fθ (B (g Ω (maskSinogram Ωᶜ w))))
          (refinedEmbed hr (i, j)).1 (refinedEmbed hr (i, j)).2 := by
    intro w
    unfold invariantInferenceObserved
    rw [Matrix.sum_apply, Finset.sum_eq_single Ω]
    · have hmem : refinedEmbed hr (i, j) ∈ refinedSupport hr Ω :=
        (refinedEmbed_mem_refinedSupport_iff hr).mpr hij
      exact maskSinogram_apply_of_mem _ hmem
    · intro Ω' hΩ' hne
      have hnot : (i, j) ∉ Ω' := fun hij' ↦ hne (P.eq_of_mem_parts hΩ' hΩ hij' hij)
      have hnot_emb : refinedEmbed hr (i, j) ∉ refinedSupport hr Ω' := by
        rwa [refinedEmbed_mem_refinedSupport_iff]
      exact maskSinogram_apply_of_notMem _ hnot_emb
    · intro hnotMem
      exact False.elim (hnotMem hΩ)
  change restrictRefinedSinogram hr
      (invariantInferenceObserved hr P Adense B g fθ y +
        invariantInferenceUnobserved hr P Adense B g fθ y subInputMask) i j =
    restrictRefinedSinogram hr
      (invariantInferenceObserved hr P Adense B g fθ z +
        invariantInferenceUnobserved hr P Adense B g fθ z subInputMask) i j
  rw [restrictRefinedSinogram_apply, restrictRefinedSinogram_apply,
    Matrix.add_apply, Matrix.add_apply,
    hunobs_zero y, hunobs_zero z, add_zero, add_zero, hobs_eval y, hobs_eval z, hyz]

/-- In sinogram coordinates (`Bdense = id`), pulling `invariantInference` ($\mathcal{P}$-inf,
`manuscript.tex:259-263`) back to the coarse observed grid via `restrictRefinedSinogram hr` is
unconditionally $\mathcal{P}$-invariant. -/
theorem isPartitionInvariant_restrict_invariantInference
    {m n r : ℕ} (hr : 0 < r)
    (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (Adense : Matrix (Fin (r * m)) (Fin n) ℝ → Matrix (Fin (r * m)) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin (r * m)) (Fin n) ℝ)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : Matrix (Fin (r * m)) (Fin n) ℝ → Matrix (Fin (r * m)) (Fin n) ℝ) :
    IsPartitionInvariant P fun y ↦
      restrictRefinedSinogram hr (invariantInference hr P Adense B id g fθ y) :=
  isPartitionInvariant_restrict_invariantInferenceSinogram hr P Adense B g fθ compl

/-- Verbatim unindexed observed-grid formula written in `manuscript.tex:241-247`:
$\hat{y}_{\bar{\Omega}}^{\mathrm{raw}} = \sum_{\Omega \in \mathcal{P}} \mathbf{M}_{\bar{\Omega}}
\mathcal{A}(f_{\theta^*}((B \circ g^{\Omega^c})(\mathbf{M}_\Omega y)))$ with a fixed mask
$\bar{\Omega} = \iota([m] \times [n])$. -/
noncomputable def invariantInferenceObservedRaw {X : Type*} {m n r : ℕ} (hr : 0 < r)
    (P : Finpartition (Finset.univ : Finset (Fin m × Fin n)))
    (Adense : X → Matrix (Fin (r * m)) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ → X)
    (g : Finset (Fin m × Fin n) → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fθ : X → X) (y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin (r * m)) (Fin n) ℝ :=
  ∑ Ω ∈ P.parts,
    maskSinogram (refinedObservedGrid hr) (Adense (fθ (B (g Ω (maskSinogram Ω y)))))

/-- Counterexample showing that the verbatim unindexed formula `invariantInferenceObservedRaw`
in `manuscript.tex:241-247` is *not* $\mathcal{P}$-invariant on the coarse observed grid: for
$r = 1$, $\mathcal{A} = B = f_\theta = \mathrm{id}$, and zero-filling, the sum over $\Omega \in
\mathcal{P}$ reconstructs $y$ itself, so the $\Omega$-output depends directly on $\mathbf{M}_\Omega
y$ (documented in `README.md#formalization-notes`). -/
theorem not_isPartitionInvariant_restrict_invariantInferenceObservedRaw :
    let P : Finpartition (Finset.univ : Finset (Fin 2 × Fin 1)) := ⊥
    ¬ IsPartitionInvariant P fun y ↦
      restrictRefinedSinogram Nat.one_pos
        (invariantInferenceObservedRaw Nat.one_pos P
          (fun x : Matrix (Fin 2) (Fin 1) ℝ ↦
            Matrix.of fun (i : Fin (1 * 2)) (j : Fin 1) ↦ x ⟨i.1, by omega⟩ j)
          id zeroFillPreproc id y) := by
  intro P hinv
  let Ad : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin (1 * 2)) (Fin 1) ℝ :=
    fun x ↦ Matrix.of fun (i : Fin (1 * 2)) (j : Fin 1) ↦ x ⟨i.1, by omega⟩ j
  let F : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun y ↦
    restrictRefinedSinogram Nat.one_pos
      (invariantInferenceObservedRaw Nat.one_pos P Ad id zeroFillPreproc id y)
  have hmem0 : ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1)) ∈ P.parts := by
    rw [Finpartition.mem_bot_iff]
    exact ⟨(0, 0), Finset.mem_univ _, rfl⟩
  let z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  have hcompl :
      maskSinogram ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1))ᶜ
        (0 : Matrix (Fin 2) (Fin 1) ℝ) =
        maskSinogram ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1))ᶜ z := by
    ext i j
    fin_cases j
    fin_cases i <;> simp [z, maskSinogram_apply]
  have heq : maskSinogram {((0 : Fin 2), (0 : Fin 1))} (F 0) =
      maskSinogram {((0 : Fin 2), (0 : Fin 1))} (F z) := hinv _ hmem0 0 z hcompl
  have h00 := congr_fun (congr_fun heq 0) 0
  have hemb0 : refinedEmbed Nat.one_pos ((0 : Fin 2), (0 : Fin 1)) ∈
      refinedObservedGrid (m := 2) (n := 1) Nat.one_pos := by
    unfold refinedObservedGrid
    exact (refinedEmbed_mem_refinedSupport_iff Nat.one_pos).mpr (Finset.mem_univ _)
  have hF_eval : ∀ w : Matrix (Fin 2) (Fin 1) ℝ, F w 0 0 = w 0 0 := by
    intro w
    dsimp only [F]
    rw [restrictRefinedSinogram_apply]
    unfold invariantInferenceObservedRaw
    rw [Matrix.sum_apply]
    have hterm : ∀ Ω ∈ P.parts,
        maskSinogram (refinedObservedGrid Nat.one_pos)
          (Ad (id (id (zeroFillPreproc Ω (maskSinogram Ω w)))))
          (refinedEmbed Nat.one_pos ((0 : Fin 2), (0 : Fin 1))).1
          (refinedEmbed Nat.one_pos ((0 : Fin 2), (0 : Fin 1))).2 =
        maskSinogram Ω w 0 0 := by
      intro Ω _
      exact (maskSinogram_apply_of_mem
        (Ad (id (id (zeroFillPreproc Ω (maskSinogram Ω w))))) hemb0).trans rfl
    rw [Finset.sum_congr rfl hterm]
    have htot := congr_fun (congr_fun (sum_parts_maskSinogram P w) 0) 0
    rwa [Matrix.sum_apply] at htot
  have hmem_self : ((0 : Fin 2), (0 : Fin 1)) ∈
      ({((0 : Fin 2), (0 : Fin 1))} : Finset (Fin 2 × Fin 1)) := by simp
  rw [maskSinogram_apply_of_mem _ hmem_self, maskSinogram_apply_of_mem _ hmem_self,
    hF_eval 0, hF_eval z] at h00
  simp [z] at h00

end InferenceStrategies

end Papers.arxiv_2607_10898
