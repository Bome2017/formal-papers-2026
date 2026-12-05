module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22903.ShiftedSymbolLFA
public import Papers.arxiv_2608_22903.SingleLevelLFA
public import Papers.arxiv_2608_22903.ThreeGridCycle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Edge-Harmonic Closure and Transfer Symbols (Proposition 4.2)

This module formalizes Proposition 4.2 of Shubin Fu's paper
(`arXiv:2608.22903v1`) under standard Lean axioms:

- The 8-alias edge-harmonic space `HarmonicEdgeIdx := AliasIdx × Fin 3` of dimension `24`,
  shifted fine-grid frequencies `aliasFreq` ($\bm\theta^{\bm\alpha} = \bm\theta + \pi\bm\alpha$),
  and coarse frequency `doubleFreq` ($2\bm\theta$).
- Fine and coarse unnormalized Fourier basis matrices `edgeHarmonicBasisMat` ($F$) and
  `coarseFourierBasisMat` ($G$) with exact Gram orthogonality $F^* F = 8 N_1 N_2 N_3 I_{24}$
  and $G^* G = N_1 N_2 N_3 I_3$.
- Block-diagonal harmonic symbols `harmonicBlockDiag`,
  geometric edge prolongation symbol `harmonicProlongationSymbol` ($\widehat{\bm P}_h$), and
  adjoint restriction symbol
  `harmonicRestrictionSymbol` ($\widehat{\bm R}_h = 8 \widehat{\bm P}_h^*$).
- Exact global-to-symbol closure identities: $P_h G = F \widehat{\bm P}_h$,
  $R_h F = G \widehat{\bm R}_h$, $B_h^\sigma F = F \widehat{\bm A}_h^\sigma(\bm\theta)$, and
  $B_{2h}^\sigma G = G \widehat A_{2h}^\sigma(2\bm\theta)$.

The Gauss Galerkin identity, blended non-Galerkin
counterexample, and idealized two-grid error symbol follow in
`Papers.arxiv_2608_22903.TwoGridSymbolLFA`.

## Main declarations

- `AliasIdx`, `HarmonicEdgeIdx`, `aliasBit`, `aliasFreq`, `doubleFreq`, `copyFactor1D`,
  `interpFactor1D`, `edgeTransferEntry`, `edgeTransferEntry_eq_prod`,
  `harmonicProlongationSymbol`, `harmonicRestrictionSymbol`, `harmonicBlockDiag`,
  `harmonicCurlCurlSymbol`, `harmonicMassSymbol`, `harmonicMaxwellSymbol`,
  `edgeHarmonicBasisMat`, `coarseFourierBasisMat`
- `isPeriodicGridFreq_aliasFreq`, `edgeHarmonicBasisMat_conjTranspose_mul`,
  `coarseFourierBasisMat_conjTranspose_mul`, `edgeProlongation_mul_coarseFourierBasisMat`,
  `edgeRestriction_mul_edgeHarmonicBasisMat`, `mul_edgeHarmonicBasisMat_of_mode_action`,
  `periodicShiftedMatrix_mul_edgeHarmonicBasisMat`, `prop_lfa_edge_harmonics`

## Source correspondence

- `maxwell3g.tex` (`arXiv:2608.22903v1`), Section 4.2
  (`\label{sec:lfa-harmonic-correction}`, lines 655--761: `\label{prop:lfa-edge-harmonics}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22903

open Complex Matrix Electromagnetism
open scoped Matrix

/-! ### 1. Harmonic Aliases, Transfer Symbols, and Fourier Basis Matrices -/

section HarmonicSymbols

/-- Three-dimensional binary alias index $\bm\alpha = (\alpha_0, \alpha_1, \alpha_2) \in \{0,1\}^3$
indexing the 8 fine-grid frequencies identified under factor-of-2 coarsening. -/
abbrev AliasIdx : Type := Fin 2 × Fin 2 × Fin 2

/-- 24-dimensional fine edge-harmonic index $(\bm\alpha, r) \in \{0,1\}^3 \times \mathrm{Fin}\,3$
combining alias index and edge orientation. -/
abbrev HarmonicEdgeIdx : Type := AliasIdx × Fin 3

theorem card_aliasIdx : Fintype.card AliasIdx = 8 := by decide

theorem card_harmonicEdgeIdx : Fintype.card HarmonicEdgeIdx = 24 := by decide

/-- Extract coordinate $j \in \{0, 1, 2\}$ of a 3D alias index $\bm\alpha \in \{0,1\}^3$. -/
def aliasBit (α : AliasIdx) : Fin 3 → Fin 2
  | 0 => α.1
  | 1 => α.2.1
  | 2 => α.2.2

@[simp, grind =] lemma aliasBit_zero (α : AliasIdx) : aliasBit α 0 = α.1 := by rfl
@[simp, grind =] lemma aliasBit_one (α : AliasIdx) : aliasBit α 1 = α.2.1 := by rfl
@[simp, grind =] lemma aliasBit_two (α : AliasIdx) : aliasBit α 2 = α.2.2 := by rfl

/-- Shifted fine-grid alias frequency $\bm\theta^{\bm\alpha} = \bm\theta + \pi\bm\alpha$. -/
noncomputable def aliasFreq (θ : Fin 3 → ℝ) (α : AliasIdx) (j : Fin 3) : ℝ :=
  θ j + Real.pi * ((aliasBit α j).val : ℝ)

lemma aliasFreq_def (θ : Fin 3 → ℝ) (α : AliasIdx) (j : Fin 3) :
    aliasFreq θ α j = θ j + Real.pi * ((aliasBit α j).val : ℝ) := by rfl

/-- Doubled coarse-grid frequency $2\bm\theta$. -/
def doubleFreq (θ : Fin 3 → ℝ) (j : Fin 3) : ℝ := 2 * θ j

lemma doubleFreq_def (θ : Fin 3 → ℝ) (j : Fin 3) : doubleFreq θ j = 2 * θ j := by rfl

/-- One-dimensional edge-direction copy transfer factor: $c_j = \cos(\theta_j/2)$ for $\alpha = 0$
and $s_j = \sin(\theta_j/2)$ for $\alpha = 1$. -/
noncomputable def copyFactor1D (t : ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then Real.cos (t / 2) else Real.sin (t / 2)

lemma copyFactor1D_def (t : ℝ) (a : Fin 2) :
    copyFactor1D t a = if a = 0 then Real.cos (t / 2) else Real.sin (t / 2) := by rfl

@[simp] lemma copyFactor1D_zero (t : ℝ) : copyFactor1D t 0 = Real.cos (t / 2) := by rfl
@[simp] lemma copyFactor1D_one (t : ℝ) : copyFactor1D t 1 = Real.sin (t / 2) := by rfl

/-- One-dimensional transverse linear interpolation factor: $c_j^2$ for $\alpha = 0$ and
$s_j^2$ for $\alpha = 1$. -/
noncomputable def interpFactor1D (t : ℝ) (a : Fin 2) : ℝ :=
  copyFactor1D t a ^ 2

lemma interpFactor1D_def (t : ℝ) (a : Fin 2) : interpFactor1D t a = copyFactor1D t a ^ 2 := by rfl

@[simp] lemma interpFactor1D_zero (t : ℝ) : interpFactor1D t 0 = Real.cos (t / 2) ^ 2 := by rfl
@[simp] lemma interpFactor1D_one (t : ℝ) : interpFactor1D t 1 = Real.sin (t / 2) ^ 2 := by rfl

/-- Edge prolongation symbol entry $p_r^{\bm\alpha}(\bm\theta)$:
copy factor in direction $r$ multiplied by linear interpolation factors in the two transverse
directions. -/
noncomputable def edgeTransferEntry (θ : Fin 3 → ℝ) (α : AliasIdx) (r : Fin 3) : ℝ :=
  if r = 0 then
    copyFactor1D (θ 0) α.1 * interpFactor1D (θ 1) α.2.1 * interpFactor1D (θ 2) α.2.2
  else if r = 1 then
    interpFactor1D (θ 0) α.1 * copyFactor1D (θ 1) α.2.1 * interpFactor1D (θ 2) α.2.2
  else
    interpFactor1D (θ 0) α.1 * interpFactor1D (θ 1) α.2.1 * copyFactor1D (θ 2) α.2.2

lemma edgeTransferEntry_def (θ : Fin 3 → ℝ) (α : AliasIdx) (r : Fin 3) :
    edgeTransferEntry θ α r =
      if r = 0 then
        copyFactor1D (θ 0) α.1 * interpFactor1D (θ 1) α.2.1 * interpFactor1D (θ 2) α.2.2
      else if r = 1 then
        interpFactor1D (θ 0) α.1 * copyFactor1D (θ 1) α.2.1 * interpFactor1D (θ 2) α.2.2
      else
        interpFactor1D (θ 0) α.1 * interpFactor1D (θ 1) α.2.1 * copyFactor1D (θ 2) α.2.2 := by rfl

@[simp] lemma edgeTransferEntry_zero (θ : Fin 3 → ℝ) (α : AliasIdx) :
    edgeTransferEntry θ α 0 =
      copyFactor1D (θ 0) α.1 * interpFactor1D (θ 1) α.2.1 * interpFactor1D (θ 2) α.2.2 := by rfl

@[simp] lemma edgeTransferEntry_one (θ : Fin 3 → ℝ) (α : AliasIdx) :
    edgeTransferEntry θ α 1 =
      interpFactor1D (θ 0) α.1 * copyFactor1D (θ 1) α.2.1 * interpFactor1D (θ 2) α.2.2 := by rfl

@[simp] lemma edgeTransferEntry_two (θ : Fin 3 → ℝ) (α : AliasIdx) :
    edgeTransferEntry θ α 2 =
      interpFactor1D (θ 0) α.1 * interpFactor1D (θ 1) α.2.1 * copyFactor1D (θ 2) α.2.2 := by rfl

/-- Explicit trigonometric product representation:
$p_r^{\bm\alpha}(\bm\theta) = c_r^{1-\alpha_r} s_r^{\alpha_r}
\prod_{j \ne r} c_j^{2(1-\alpha_j)} s_j^{2\alpha_j}$. -/
theorem edgeTransferEntry_eq_prod (θ : Fin 3 → ℝ) (α : AliasIdx) (r : Fin 3) :
    edgeTransferEntry θ α r =
      Real.cos (θ r / 2) ^ (1 - (aliasBit α r).val) *
        Real.sin (θ r / 2) ^ (aliasBit α r).val *
        ∏ j ∈ Finset.univ.erase r,
          (Real.cos (θ j / 2) ^ (2 * (1 - (aliasBit α j).val)) *
            Real.sin (θ j / 2) ^ (2 * (aliasBit α j).val)) := by
  have hcopy : ∀ (t : ℝ) (a : Fin 2),
      copyFactor1D t a = Real.cos (t / 2) ^ (1 - a.val) * Real.sin (t / 2) ^ a.val := by
    intro t a; fin_cases a <;> simp [copyFactor1D_def]
  have hinterp : ∀ (t : ℝ) (a : Fin 2),
      interpFactor1D t a =
        Real.cos (t / 2) ^ (2 * (1 - a.val)) * Real.sin (t / 2) ^ (2 * a.val) := by
    intro t a; fin_cases a <;> simp [interpFactor1D_def, copyFactor1D_def]
  rcases α with ⟨a₀, a₁, a₂⟩
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
  rcases hr with rfl | rfl | rfl
  · have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [edgeTransferEntry_zero, herase, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [aliasBit_zero, aliasBit_one, aliasBit_two, hcopy, hinterp]; ring
  · have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    rw [edgeTransferEntry_one, herase, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp only [aliasBit_zero, aliasBit_one, aliasBit_two, hcopy, hinterp]; ring
  · have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [edgeTransferEntry_two, herase, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp only [aliasBit_zero, aliasBit_one, aliasBit_two, hcopy, hinterp]; ring

/-- $24 \times 3$ harmonic prolongation symbol $\widehat{\bm P}_h(\bm\theta)$, diagonal in edge
orientation on each $3 \times 3$ alias block with entries $p_r^{\bm\alpha}(\bm\theta)$. -/
noncomputable def harmonicProlongationSymbol (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx (Fin 3) ℂ :=
  Matrix.of fun ⟨α, r⟩ s ↦ if r = s then (edgeTransferEntry θ α r : ℂ) else 0

lemma harmonicProlongationSymbol_def (θ : Fin 3 → ℝ) :
    harmonicProlongationSymbol θ =
      Matrix.of fun ⟨α, r⟩ s ↦ if r = s then (edgeTransferEntry θ α r : ℂ) else 0 := by rfl

@[simp, grind =] lemma harmonicProlongationSymbol_apply (θ : Fin 3 → ℝ) (α : AliasIdx)
    (r s : Fin 3) :
    harmonicProlongationSymbol θ (α, r) s =
      if r = s then (edgeTransferEntry θ α r : ℂ) else 0 := by rfl

/-- $3 \times 24$ harmonic restriction symbol $\widehat{\bm R}_h(\bm\theta) =
8 \widehat{\bm P}_h(\bm\theta)^*$ in the unnormalized Fourier basis. -/
noncomputable def harmonicRestrictionSymbol (θ : Fin 3 → ℝ) :
    Matrix (Fin 3) HarmonicEdgeIdx ℂ :=
  (8 : ℂ) • (harmonicProlongationSymbol θ)ᴴ

lemma harmonicRestrictionSymbol_def (θ : Fin 3 → ℝ) :
    harmonicRestrictionSymbol θ = (8 : ℂ) • (harmonicProlongationSymbol θ)ᴴ := by rfl

@[simp, grind =] lemma harmonicRestrictionSymbol_apply (θ : Fin 3 → ℝ) (s : Fin 3)
    (α : AliasIdx) (r : Fin 3) :
    harmonicRestrictionSymbol θ s (α, r) =
      if r = s then (8 : ℂ) * (edgeTransferEntry θ α r : ℂ) else 0 := by
  rw [harmonicRestrictionSymbol_def, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
    harmonicProlongationSymbol_apply]
  split_ifs <;> simp

/-- Block-diagonal $24 \times 24$ harmonic symbol from a family of $3 \times 3$ blocks. -/
def harmonicBlockDiag (S : AliasIdx → Mat3C) : Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ :=
  Matrix.of fun ⟨α, r⟩ ⟨β, s⟩ ↦ if α = β then S α r s else 0

lemma harmonicBlockDiag_def (S : AliasIdx → Mat3C) :
    harmonicBlockDiag S = Matrix.of fun ⟨α, r⟩ ⟨β, s⟩ ↦ if α = β then S α r s else 0 := by rfl

@[simp, grind =] lemma harmonicBlockDiag_apply (S : AliasIdx → Mat3C) (α β : AliasIdx)
    (r s : Fin 3) :
    harmonicBlockDiag S (α, r) (β, s) = if α = β then S α r s else 0 := by rfl

lemma harmonicBlockDiag_one : harmonicBlockDiag (fun _ ↦ (1 : Mat3C)) = 1 := by
  ext ⟨α, r⟩ ⟨β, s⟩
  by_cases hα : α = β <;> by_cases hr : r = s <;>
    simp [harmonicBlockDiag_apply, hα, hr, Matrix.one_apply]

lemma harmonicBlockDiag_add (S T : AliasIdx → Mat3C) :
    harmonicBlockDiag (fun α ↦ S α + T α) = harmonicBlockDiag S + harmonicBlockDiag T := by
  ext ⟨α, r⟩ ⟨β, s⟩; by_cases hα : α = β <;> simp [harmonicBlockDiag_apply, hα]

lemma harmonicBlockDiag_sub (S T : AliasIdx → Mat3C) :
    harmonicBlockDiag (fun α ↦ S α - T α) = harmonicBlockDiag S - harmonicBlockDiag T := by
  ext ⟨α, r⟩ ⟨β, s⟩; by_cases hα : α = β <;> simp [harmonicBlockDiag_apply, hα]

lemma harmonicBlockDiag_smul (c : ℂ) (S : AliasIdx → Mat3C) :
    harmonicBlockDiag (fun α ↦ c • S α) = c • harmonicBlockDiag S := by
  ext ⟨α, r⟩ ⟨β, s⟩; by_cases hα : α = β <;> simp [harmonicBlockDiag_apply, hα]

lemma harmonicBlockDiag_mul (S T : AliasIdx → Mat3C) :
    harmonicBlockDiag (fun α ↦ S α * T α) = harmonicBlockDiag S * harmonicBlockDiag T := by
  ext ⟨α, r⟩ ⟨β, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single α]
  · by_cases hα : α = β
    · subst hα; simp [harmonicBlockDiag_apply, Matrix.mul_apply]
    · simp [harmonicBlockDiag_apply, hα]
  · intro γ _ hγα
    exact Finset.sum_eq_zero fun t _ ↦ by simp [harmonicBlockDiag_apply, hγα.symm]
  · intro hm; exact (hm (Finset.mem_univ α)).elim

lemma harmonicBlockDiag_pow (S : AliasIdx → Mat3C) (n : ℕ) :
    harmonicBlockDiag (fun α ↦ S α ^ n) = harmonicBlockDiag S ^ n := by
  induction n with
  | zero => simp [harmonicBlockDiag_one]
  | succ n ih =>
    simp_rw [pow_succ]
    rw [harmonicBlockDiag_mul, ih]

/-- $24 \times 24$ harmonic curl--curl symbol $\widehat{\bm C}_h(\bm\theta)$. -/
noncomputable def harmonicCurlCurlSymbol (τ h : ℝ) (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ :=
  harmonicBlockDiag fun α ↦ edgeCurlCurlSymbol τ h (aliasFreq θ α)

lemma harmonicCurlCurlSymbol_def (τ h : ℝ) (θ : Fin 3 → ℝ) :
    harmonicCurlCurlSymbol τ h θ =
      harmonicBlockDiag fun α ↦ edgeCurlCurlSymbol τ h (aliasFreq θ α) := by rfl

/-- $24 \times 24$ harmonic mass symbol $\widehat{\bm M}_h(\bm\theta)$. -/
noncomputable def harmonicMassSymbol (τ h : ℝ) (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ :=
  harmonicBlockDiag fun α ↦ edgeMassSymbol τ h (aliasFreq θ α)

lemma harmonicMassSymbol_def (τ h : ℝ) (θ : Fin 3 → ℝ) :
    harmonicMassSymbol τ h θ =
      harmonicBlockDiag fun α ↦ edgeMassSymbol τ h (aliasFreq θ α) := by rfl

/-- $24 \times 24$ harmonic Maxwell symbol $\widehat{\bm A}_h^\sigma(\bm\theta)$. -/
noncomputable def harmonicMaxwellSymbol (τ h k₀ σ : ℝ) (θ : Fin 3 → ℝ) :
    Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ :=
  harmonicBlockDiag fun α ↦ edgeMaxwellSymbol τ h k₀ σ (aliasFreq θ α)

lemma harmonicMaxwellSymbol_def (τ h k₀ σ : ℝ) (θ : Fin 3 → ℝ) :
    harmonicMaxwellSymbol τ h k₀ σ θ =
      harmonicBlockDiag fun α ↦ edgeMaxwellSymbol τ h k₀ σ (aliasFreq θ α) := by rfl

lemma harmonicMaxwellSymbol_eq (τ h k₀ σ : ℝ) (θ : Fin 3 → ℝ) :
    harmonicMaxwellSymbol τ h k₀ σ θ =
      harmonicCurlCurlSymbol τ h θ -
        ((1 + Complex.I * (σ : ℂ)) * (k₀ ^ 2 : ℂ)) • harmonicMassSymbol τ h θ := by
  rw [harmonicMaxwellSymbol, harmonicCurlCurlSymbol, harmonicMassSymbol,
    ← harmonicBlockDiag_smul, ← harmonicBlockDiag_sub]
  rfl

/-- Unnormalized fine-grid edge-harmonic Fourier basis matrix
$F \in \mathbb{C}^{(24 N_1 N_2 N_3) \times 24}$ whose column $(\bm\alpha, s)$ is the edge-centered
Fourier mode at alias frequency $\bm\theta^{\bm\alpha}$ in orientation $s$. -/
noncomputable def edgeHarmonicBasisMat (N₁ N₂ N₃ : ℕ) (θ : Fin 3 → ℝ) :
    Matrix (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) HarmonicEdgeIdx ℂ :=
  Matrix.of fun p ⟨α, s⟩ ↦ edgeFourierMode (aliasFreq θ α) (Pi.single s 1) p

lemma edgeHarmonicBasisMat_def (N₁ N₂ N₃ : ℕ) (θ : Fin 3 → ℝ) :
    edgeHarmonicBasisMat N₁ N₂ N₃ θ =
      Matrix.of fun p ⟨α, s⟩ ↦ edgeFourierMode (aliasFreq θ α) (Pi.single s 1) p := by rfl

/-- Unnormalized coarse-grid three-component Fourier basis matrix
$G \in \mathbb{C}^{(3 N_1 N_2 N_3) \times 3}$ at coarse frequency $2\bm\theta$. -/
noncomputable def coarseFourierBasisMat (N₁ N₂ N₃ : ℕ) (θ : Fin 3 → ℝ) :
    Matrix (PeriodicEdgeIdx N₁ N₂ N₃) (Fin 3) ℂ :=
  Matrix.of fun p s ↦ edgeFourierMode (doubleFreq θ) (Pi.single s 1) p

lemma coarseFourierBasisMat_def (N₁ N₂ N₃ : ℕ) (θ : Fin 3 → ℝ) :
    coarseFourierBasisMat N₁ N₂ N₃ θ =
      Matrix.of fun p s ↦ edgeFourierMode (doubleFreq θ) (Pi.single s 1) p := by rfl

end HarmonicSymbols

/-! ### 2. Proposition 4.2: Edge-Harmonic Closure and Gram Orthogonality -/

section EdgeHarmonicClosure

/-- Grid compatibility transfers from coarse frequency $2\bm\theta$ on $(N_1, N_2, N_3)$ to every
fine alias frequency $\bm\theta^{\bm\alpha}$ on $(2 N_1, 2 N_2, 2 N_3)$. -/
theorem isPeriodicGridFreq_aliasFreq {N₁ N₂ N₃ : ℕ} {θ : Fin 3 → ℝ}
    (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (doubleFreq θ)) (α : AliasIdx) :
    IsPeriodicGridFreq (2 * N₁) (2 * N₂) (2 * N₃) (aliasFreq θ α) := by
  have h1d : ∀ (N : ℕ) (t : ℝ) (a : Fin 2),
      Complex.exp (Complex.I * ((N : ℝ) * (2 * t) : ℂ)) = 1 →
      Complex.exp (Complex.I * (((2 * N : ℕ) : ℝ) * (t + Real.pi * (a.val : ℝ)) : ℂ)) = 1 := by
    intro N t a hNt
    have harg : Complex.I * (((2 * N : ℕ) : ℝ) * (t + Real.pi * (a.val : ℝ)) : ℂ) =
        Complex.I * ((N : ℝ) * (2 * t) : ℂ) +
          (((N * a.val : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, hNt, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have h0 : Complex.exp (Complex.I * ((N₁ : ℝ) * (2 * θ 0) : ℂ)) = 1 := by
    simpa [doubleFreq_def] using hθ.1
  have h1 : Complex.exp (Complex.I * ((N₂ : ℝ) * (2 * θ 1) : ℂ)) = 1 := by
    simpa [doubleFreq_def] using hθ.2.1
  have h2 : Complex.exp (Complex.I * ((N₃ : ℝ) * (2 * θ 2) : ℂ)) = 1 := by
    simpa [doubleFreq_def] using hθ.2.2
  exact ⟨by simpa [aliasFreq_def] using h1d N₁ (θ 0) α.1 h0,
    by simpa [aliasFreq_def] using h1d N₂ (θ 1) α.2.1 h1,
    by simpa [aliasFreq_def] using h1d N₃ (θ 2) α.2.2 h2⟩

private lemma exp_pi_mul_nat_eq (k : ℕ) :
    Complex.exp (Complex.I * ((Real.pi * (k : ℝ) : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : Complex.I * ((Real.pi * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
        Complex.I * ((Real.pi * (k : ℝ) : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, ih, Complex.exp_pi_mul_I, pow_succ]

private lemma sum_zmod_two_mul_exp_alias (N : ℕ) [NeZero N] (a b : Fin 2) :
    (∑ m : ZMod (2 * N),
      Complex.exp (Complex.I *
        ((Real.pi * ((b.val : ℝ) - (a.val : ℝ)) * (m.val : ℝ) : ℝ) : ℂ))) =
      if a = b then ((2 * N : ℕ) : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab; simp [ZMod.card]
  · simp only [hab, ↓reduceIte]
    have hterm : ∀ m : ZMod (2 * N),
        Complex.exp (Complex.I *
          ((Real.pi * ((b.val : ℝ) - (a.val : ℝ)) * (m.val : ℝ) : ℝ) : ℂ)) =
          (-1 : ℂ) ^ m.val := fun m ↦ by
      have hd : (b.val : ℝ) - (a.val : ℝ) = 1 ∨ (b.val : ℝ) - (a.val : ℝ) = -1 := by
        fin_cases a <;> fin_cases b <;> simp_all
      rcases hd with h1 | hneg
      · rw [h1, mul_one, exp_pi_mul_nat_eq]
      · have harg : Complex.I *
              ((Real.pi * ((b.val : ℝ) - (a.val : ℝ)) * (m.val : ℝ) : ℝ) : ℂ) =
            Complex.I * ((Real.pi * (m.val : ℝ) : ℝ) : ℂ) +
              ((-(m.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hneg]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, exp_pi_mul_nat_eq]
    simp_rw [hterm]
    have hsum : (∑ m : ZMod (2 * N), (-1 : ℂ) ^ m.val) =
        ∑ k ∈ Finset.range (2 * N), (-1 : ℂ) ^ k := by
      refine Finset.sum_bij (fun m _ ↦ m.val) (fun m _ ↦ Finset.mem_range.mpr (ZMod.val_lt m))
        (fun _ _ _ _ h ↦ ZMod.val_injective (2 * N) h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      exact ⟨(k : ZMod (2 * N)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
    rw [hsum]
    clear hab hterm hsum
    induction N with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, zero_add, pow_succ, pow_mul]
      norm_num

private lemma star_exp_I_ofReal (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (-(Complex.I * (x : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma sum_prod3_factor {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → ℂ) (g : β → ℂ) (h : γ → ℂ) :
    (∑ x : α × β × γ, f x.1 * g x.2.1 * h x.2.2) =
      (∑ a : α, f a) * (∑ b : β, g b) * (∑ c : γ, h c) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : α, (∑ y : β × γ, f a * g y.1 * h y.2) =
      f a * ((∑ b : β, g b) * (∑ c : γ, h c)) := fun a ↦ by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ b : β, (∑ c : γ, f a * g b * h c) = (f a * g b) * (∑ c : γ, h c) :=
      fun b ↦ by rw [Finset.mul_sum]
    simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  simp_rw [hinner, ← Finset.sum_mul, mul_assoc]

/-- Fine-grid Fourier Gram matrix orthogonality: $F^* F = (8 N_1 N_2 N_3) I_{24}$. -/
theorem edgeHarmonicBasisMat_conjTranspose_mul (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] (θ : Fin 3 → ℝ) :
    (edgeHarmonicBasisMat N₁ N₂ N₃ θ)ᴴ * edgeHarmonicBasisMat N₁ N₂ N₃ θ =
      ((8 * N₁ * N₂ * N₃ : ℕ) : ℂ) • (1 : Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ) := by
  ext ⟨α, r⟩ ⟨β, s⟩
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.conjTranspose_apply, edgeHarmonicBasisMat_def, Matrix.of_apply,
        edgeFourierMode_def, Pi.single_eq_same, one_mul, star_exp_I_ofReal, ← Complex.exp_add]
      have hphase : ∀ x : ZMod (2 * N₁) × ZMod (2 * N₂) × ZMod (2 * N₃),
          Complex.exp (-(Complex.I *
                ((aliasFreq θ α 0 * ((x.1.val : ℝ) + if r = 0 then 1 / 2 else 0) +
                  aliasFreq θ α 1 * ((x.2.1.val : ℝ) + if r = 1 then 1 / 2 else 0) +
                  aliasFreq θ α 2 * ((x.2.2.val : ℝ) + if r = 2 then 1 / 2 else 0) : ℝ) : ℂ)) +
              Complex.I *
                ((aliasFreq θ β 0 * ((x.1.val : ℝ) + if r = 0 then 1 / 2 else 0) +
                  aliasFreq θ β 1 * ((x.2.1.val : ℝ) + if r = 1 then 1 / 2 else 0) +
                  aliasFreq θ β 2 * ((x.2.2.val : ℝ) + if r = 2 then 1 / 2 else 0) : ℝ) : ℂ)) =
            Complex.exp (Complex.I *
              ((Real.pi * (((aliasBit β r).val : ℝ) - ((aliasBit α r).val : ℝ)) / 2 : ℝ) : ℂ)) *
              (Complex.exp (Complex.I *
                  ((Real.pi * ((β.1.val : ℝ) - (α.1.val : ℝ)) * (x.1.val : ℝ) : ℝ) : ℂ)) *
                Complex.exp (Complex.I *
                  ((Real.pi * ((β.2.1.val : ℝ) - (α.2.1.val : ℝ)) * (x.2.1.val : ℝ) : ℝ) : ℂ)) *
                Complex.exp (Complex.I *
                  ((Real.pi * ((β.2.2.val : ℝ) - (α.2.2.val : ℝ)) *
                    (x.2.2.val : ℝ) : ℝ) : ℂ))) := by
        intro ⟨m₁, m₂, m₃⟩
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
        rcases hr with rfl | rfl | rfl
        · simp only [aliasFreq_def, aliasBit_zero, aliasBit_one, aliasBit_two, ↓reduceIte,
            show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide]
          push_cast; ring
        · simp only [aliasFreq_def, aliasBit_zero, aliasBit_one, aliasBit_two, ↓reduceIte,
            show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]
          push_cast; ring
        · simp only [aliasFreq_def, aliasBit_zero, aliasBit_one, aliasBit_two, ↓reduceIte,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
          push_cast; ring
      have hsum_eq : (∑ x : ZMod (2 * N₁) × ZMod (2 * N₂) × ZMod (2 * N₃),
          Complex.exp (-(Complex.I *
                ((aliasFreq θ α 0 * ((x.1.val : ℝ) + if r = 0 then 1 / 2 else 0) +
                  aliasFreq θ α 1 * ((x.2.1.val : ℝ) + if r = 1 then 1 / 2 else 0) +
                  aliasFreq θ α 2 * ((x.2.2.val : ℝ) + if r = 2 then 1 / 2 else 0) : ℝ) : ℂ)) +
              Complex.I *
                ((aliasFreq θ β 0 * ((x.1.val : ℝ) + if r = 0 then 1 / 2 else 0) +
                  aliasFreq θ β 1 * ((x.2.1.val : ℝ) + if r = 1 then 1 / 2 else 0) +
                  aliasFreq θ β 2 * ((x.2.2.val : ℝ) + if r = 2 then 1 / 2 else 0) : ℝ) : ℂ))) =
          Complex.exp (Complex.I *
            ((Real.pi * (((aliasBit β r).val : ℝ) - ((aliasBit α r).val : ℝ)) / 2 : ℝ) : ℂ)) *
          ((if α.1 = β.1 then ((2 * N₁ : ℕ) : ℂ) else 0) *
            (if α.2.1 = β.2.1 then ((2 * N₂ : ℕ) : ℂ) else 0) *
            (if α.2.2 = β.2.2 then ((2 * N₃ : ℕ) : ℂ) else 0)) := by
        simp_rw [hphase, ← Finset.mul_sum]
        congr 1
        rw [sum_prod3_factor
            (fun m₁ : ZMod (2 * N₁) ↦ Complex.exp (Complex.I *
              ((Real.pi * ((β.1.val : ℝ) - (α.1.val : ℝ)) * (m₁.val : ℝ) : ℝ) : ℂ)))
            (fun m₂ : ZMod (2 * N₂) ↦ Complex.exp (Complex.I *
              ((Real.pi * ((β.2.1.val : ℝ) - (α.2.1.val : ℝ)) * (m₂.val : ℝ) : ℝ) : ℂ)))
            (fun m₃ : ZMod (2 * N₃) ↦ Complex.exp (Complex.I *
              ((Real.pi * ((β.2.2.val : ℝ) - (α.2.2.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ))),
          sum_zmod_two_mul_exp_alias, sum_zmod_two_mul_exp_alias, sum_zmod_two_mul_exp_alias]
      rw [hsum_eq]
      by_cases hαβ : α = β
      · subst hαβ
        rw [Matrix.one_apply_eq, mul_one]
        simp only [↓reduceIte, sub_self, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero,
          one_mul]
        push_cast; ring
      · have hne : α.1 ≠ β.1 ∨ α.2.1 ≠ β.2.1 ∨ α.2.2 ≠ β.2.2 := by
          rcases α with ⟨a₁, a₂, a₃⟩; rcases β with ⟨b₁, b₂, b₃⟩
          by_contra h
          have h1 : a₁ = b₁ := by by_contra hc; exact h (Or.inl hc)
          have h2 : a₂ = b₂ := by by_contra hc; exact h (Or.inr (Or.inl hc))
          have h3 : a₃ = b₃ := by by_contra hc; exact h (Or.inr (Or.inr hc))
          exact hαβ (by subst h1 h2 h3; rfl)
        have hpair_ne : (α, r) ≠ (β, r) := fun h ↦ hαβ (congrArg Prod.fst h)
        rw [Matrix.one_apply_ne hpair_ne, mul_zero]
        rcases hne with h1 | h2 | h3
        · simp [h1]
        · simp [h2]
        · simp [h3]
    · intro t _ htr
      exact Finset.sum_eq_zero fun x _ ↦ by
        simp [Matrix.conjTranspose_apply, edgeHarmonicBasisMat_def, edgeFourierMode_def,
          Pi.single_eq_of_ne htr]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  · have hpair_ne : (α, r) ≠ (β, s) := fun h ↦ hrs (congrArg Prod.snd h)
    rw [Matrix.one_apply_ne hpair_ne, mul_zero]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases htr : t = r
    · subst htr
      simp [Matrix.conjTranspose_apply, edgeHarmonicBasisMat_def, edgeFourierMode_def,
        Pi.single_eq_of_ne hrs]
    · simp [Matrix.conjTranspose_apply, edgeHarmonicBasisMat_def, edgeFourierMode_def,
        Pi.single_eq_of_ne htr]

/-- Coarse-grid Fourier Gram matrix orthogonality: $G^* G = (N_1 N_2 N_3) I_3$. -/
theorem coarseFourierBasisMat_conjTranspose_mul (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] (θ : Fin 3 → ℝ) :
    (coarseFourierBasisMat N₁ N₂ N₃ θ)ᴴ * coarseFourierBasisMat N₁ N₂ N₃ θ =
      ((N₁ * N₂ * N₃ : ℕ) : ℂ) • (1 : Mat3C) := by
  ext r s
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.conjTranspose_apply, coarseFourierBasisMat_def, Matrix.of_apply,
        edgeFourierMode_def, Pi.single_eq_same, one_mul, star_exp_I_ofReal, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        ZMod.card, nsmul_eq_mul, mul_one, Matrix.one_apply_eq]
      push_cast; ring
    · intro t _ htr
      exact Finset.sum_eq_zero fun x _ ↦ by
        simp [Matrix.conjTranspose_apply, coarseFourierBasisMat_def, edgeFourierMode_def,
          Pi.single_eq_of_ne htr]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  · rw [Matrix.one_apply_ne hrs, mul_zero]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases htr : t = r
    · subst htr
      simp [Matrix.conjTranspose_apply, coarseFourierBasisMat_def, edgeFourierMode_def,
        Pi.single_eq_of_ne hrs]
    · simp [Matrix.conjTranspose_apply, coarseFourierBasisMat_def, edgeFourierMode_def,
        Pi.single_eq_of_ne htr]

private lemma zmod_two_mul_even_unique {N : ℕ} [NeZero N] (m : ZMod (2 * N)) (hm : m.val % 2 = 0) :
    let J₀ : ZMod N := ((m.val / 2 : ℕ) : ZMod N)
    J₀.val = m.val / 2 ∧
      ∀ J : ZMod N, (m = ((2 * J.val : ℕ) : ZMod (2 * N))) ↔ J = J₀ := by
  have hm_lt : m.val < 2 * N := ZMod.val_lt m
  let J₀ : ZMod N := ((m.val / 2 : ℕ) : ZMod N)
  have hJ₀_val : J₀.val = m.val / 2 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨hJ₀_val, fun J ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h2J : 2 * J.val < 2 * N := by have := ZMod.val_lt J; omega
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h2J] at hval
    exact ZMod.val_injective N (by rw [hJ₀_val]; omega)
  · subst h
    rw [show 2 * J₀.val = m.val by rw [hJ₀_val]; omega, ZMod.natCast_zmod_val]

private lemma zmod_two_mul_even_false {N : ℕ} [NeZero N] (m : ZMod (2 * N)) (hm : m.val % 2 = 1)
    (J : ZMod N) : m ≠ ((2 * J.val : ℕ) : ZMod (2 * N)) := by
  intro h
  have h2J : 2 * J.val < 2 * N := by have := ZMod.val_lt J; omega
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt h2J] at hval
  omega

private lemma exp_zmod_sub_one_mul {N : ℕ} [NeZero N] {t : ℝ}
    (ht : Complex.exp (Complex.I * ((N : ℝ) * (2 * t) : ℂ)) = 1) (m : ZMod (2 * N)) :
    Complex.exp (Complex.I * ((t * ((m - 1).val : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * ((m.val : ℝ) - 1) : ℝ) : ℂ)) := by
  have hm_lt : m.val < 2 * N := ZMod.val_lt m
  by_cases hm0 : m.val = 0
  · have hm_eq : m = 0 := ZMod.val_injective (2 * N) (by simp [hm0])
    have hsub_val : (m - 1).val = 2 * N - 1 := by
      rw [hm_eq, zero_sub]
      have h2N : 0 < 2 * N := by have := NeZero.pos N; omega
      have h1 : (-1 : ZMod (2 * N)) = ((2 * N - 1 : ℕ) : ZMod (2 * N)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * N), Nat.cast_one, ZMod.natCast_self, zero_sub]
      rw [h1, ZMod.val_natCast_of_lt (by omega)]
    rw [hsub_val, hm0]
    have h2N : 1 ≤ 2 * N := by have := NeZero.pos N; omega
    have harg : Complex.I * ((t * (((2 * N - 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
        Complex.I * ((N : ℝ) * (2 * t) : ℂ) +
          Complex.I * ((t * (((0 : ℕ) : ℝ) - 1) : ℝ) : ℂ) := by
      rw [Nat.cast_sub h2N]; push_cast; ring
    rw [harg, Complex.exp_add, ht, one_mul]
  · have hsub_eq : m - 1 = ((m.val - 1 : ℕ) : ZMod (2 * N)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m.val), Nat.cast_one, ZMod.natCast_zmod_val]
    have hsub_val : (m - 1).val = m.val - 1 := by
      rw [hsub_eq, ZMod.val_natCast_of_lt (by omega)]
    rw [hsub_val, Nat.cast_sub (by omega : 1 ≤ m.val), Nat.cast_one]

private lemma exp_zmod_add_one_mul {N : ℕ} [NeZero N] {t : ℝ}
    (ht : Complex.exp (Complex.I * ((N : ℝ) * (2 * t) : ℂ)) = 1) (m : ZMod (2 * N)) :
    Complex.exp (Complex.I * ((t * ((m + 1).val : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * ((m.val : ℝ) + 1) : ℝ) : ℂ)) := by
  have hm_lt : m.val < 2 * N := ZMod.val_lt m
  by_cases htop : m.val + 1 = 2 * N
  · have hadd : m + 1 = 0 := by
      have h1 : m + 1 = ((m.val + 1 : ℕ) : ZMod (2 * N)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [h1, htop, ZMod.natCast_self]
    rw [hadd, ZMod.val_zero]
    have harg : Complex.I * ((t * ((m.val : ℝ) + 1) : ℝ) : ℂ) =
        Complex.I * ((N : ℝ) * (2 * t) : ℂ) := by
      have hreal : (m.val : ℝ) + 1 = (2 * N : ℝ) := by exact_mod_cast htop
      rw [hreal]; push_cast; ring
    rw [harg, ht]; simp
  · have hadd_eq : m + 1 = ((m.val + 1 : ℕ) : ZMod (2 * N)) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    have hadd_val : (m + 1).val = m.val + 1 := by
      rw [hadd_eq, ZMod.val_natCast_of_lt (by omega)]
    rw [hadd_val, Nat.cast_add, Nat.cast_one]

private lemma copyTransfer1D_fourier_action (N : ℕ) [NeZero N] {t : ℝ}
    (ht : Complex.exp (Complex.I * ((N : ℝ) * (2 * t) : ℂ)) = 1) (m : ZMod (2 * N)) :
    (∑ J : ZMod N, copyTransfer1D N m J *
        Complex.exp (Complex.I * ((2 * t * ((J.val : ℝ) + 1 / 2) : ℝ) : ℂ))) =
      ∑ a : Fin 2, (copyFactor1D t a : ℂ) *
        Complex.exp (Complex.I *
          (((t + Real.pi * (a.val : ℝ)) * ((m.val : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  have hshift : ∀ J : ZMod N, (m = ((2 * J.val + 1 : ℕ) : ZMod (2 * N))) ↔
      (m - 1 = ((2 * J.val : ℕ) : ZMod (2 * N))) := fun _ ↦ by
    rw [Nat.cast_add, Nat.cast_one, sub_eq_iff_eq_add]
  have hL : (∑ J : ZMod N, copyTransfer1D N m J *
      Complex.exp (Complex.I * ((2 * t * ((J.val : ℝ) + 1 / 2) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((t * ((m.val : ℝ) + 1 / 2) : ℝ) : ℂ)) *
        (if m.val % 2 = 0 then Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))
         else Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ)))) := by
    simp only [copyTransfer1D_apply, add_mul, Finset.sum_add_distrib, hshift]
    have hpar_succ : (m - 1 + 1).val % 2 = 1 - (m - 1).val % 2 := by
      have hx := ZMod.val_lt (m - 1)
      rw [show m - 1 + 1 = (((m - 1).val + 1 : ℕ) : ZMod (2 * N)) by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val], ZMod.val_natCast]
      by_cases hlt : (m - 1).val + 1 < 2 * N
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show (m - 1).val + 1 = 2 * N by omega, Nat.mod_self]; omega
    rw [sub_add_cancel] at hpar_succ
    by_cases hpar : m.val % 2 = 0
    · have hsub_odd : (m - 1).val % 2 = 1 := by omega
      rcases zmod_two_mul_even_unique m hpar with ⟨hJ0, hiff⟩
      have hsum2 : (∑ J : ZMod N,
          (if m - 1 = ((2 * J.val : ℕ) : ZMod (2 * N)) then (1 : ℂ) else 0) *
            Complex.exp (Complex.I * ((2 * t * ((J.val : ℝ) + 1 / 2) : ℝ) : ℂ))) = 0 :=
        Finset.sum_eq_zero fun J _ ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ (zmod_two_mul_even_false (m - 1) hsub_odd J h).elim),
            zero_mul]
      rw [hsum2, add_zero, Finset.sum_eq_single ((m.val / 2 : ℕ) : ZMod N)]
      · have htrue : m = ((2 * ((m.val / 2 : ℕ) : ZMod N).val : ℕ) : ZMod (2 * N)) :=
          (hiff _).mpr rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ (h htrue).elim), one_mul,
          ite_eq_left_iff.mpr (fun h ↦ (h hpar).elim), hJ0, ← Complex.exp_add]
        have hm2 : 2 * (m.val / 2 : ℕ) = m.val := by omega
        have hm2c : (2 : ℂ) * (((m.val / 2 : ℕ) : ℂ)) = (m.val : ℂ) := by exact_mod_cast hm2
        congr 1; push_cast
        linear_combination (Complex.I * (t : ℂ)) * hm2c
      · intro J _ hJ
        rw [ite_eq_right_iff.mpr (fun h ↦ ((hiff J).not.mpr hJ h).elim), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have hm_odd : m.val % 2 = 1 := by omega
      have hsub_even : (m - 1).val % 2 = 0 := by omega
      rcases zmod_two_mul_even_unique (m - 1) hsub_even with ⟨hJ0, hiff⟩
      have hsum1 : (∑ J : ZMod N,
          (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) then (1 : ℂ) else 0) *
            Complex.exp (Complex.I * ((2 * t * ((J.val : ℝ) + 1 / 2) : ℝ) : ℂ))) = 0 :=
        Finset.sum_eq_zero fun J _ ↦ by
          rw [ite_eq_right_iff.mpr (fun h ↦ (zmod_two_mul_even_false m hm_odd J h).elim), zero_mul]
      rw [hsum1, zero_add, Finset.sum_eq_single (((m - 1).val / 2 : ℕ) : ZMod N)]
      · have htrue : m - 1 = ((2 * (((m - 1).val / 2 : ℕ) : ZMod N).val : ℕ) : ZMod (2 * N)) :=
          (hiff _).mpr rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ (h htrue).elim), one_mul,
          ite_eq_right_iff.mpr (fun h ↦ (hpar h).elim), hJ0]
        have hm2 : 2 * ((m - 1).val / 2 : ℕ) = (m - 1).val := by omega
        have hm2c : (2 : ℂ) * ((((m - 1).val / 2 : ℕ) : ℂ)) = ((m - 1).val : ℂ) := by
          exact_mod_cast hm2
        have hexp_eq :
            Complex.exp (Complex.I *
                ((2 * t * ((((m - 1).val / 2 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((t * ((m - 1).val : ℝ) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((t : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast
          linear_combination (Complex.I * (t : ℂ)) * hm2c
        rw [hexp_eq, exp_zmod_sub_one_mul ht m, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      · intro J _ hJ
        rw [ite_eq_right_iff.mpr (fun h ↦ ((hiff J).not.mpr hJ h).elim), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hL, Fin.sum_univ_two]
  simp only [copyFactor1D_zero, copyFactor1D_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, add_zero, mul_one]
  have hpi_half : Complex.exp (Complex.I * ((Real.pi * ((m.val : ℝ) + 1 / 2) : ℝ) : ℂ)) =
      (-1 : ℂ) ^ m.val * Complex.I := by
    have harg : Complex.I * ((Real.pi * ((m.val : ℝ) + 1 / 2) : ℝ) : ℂ) =
        Complex.I * ((Real.pi * (m.val : ℝ) : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, exp_pi_mul_nat_eq, Complex.exp_pi_div_two_mul_I]
  have hR1 : Complex.exp (Complex.I * (((t + Real.pi) * ((m.val : ℝ) + 1 / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * ((m.val : ℝ) + 1 / 2) : ℝ) : ℂ)) *
        ((-1 : ℂ) ^ m.val * Complex.I) := by
    rw [← hpi_half, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hR1]
  have hp : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) =
      (Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))) =
      (Real.cos (t / 2) : ℂ) - (Real.sin (t / 2) : ℂ) * Complex.I := by
    rw [show -(Complex.I * ((t / 2 : ℝ) : ℂ)) = ((-(t / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  by_cases hpar : m.val % 2 = 0
  · have hpow : (-1 : ℂ) ^ m.val = 1 := by
      rw [← Nat.div_add_mod m.val 2, hpar, add_zero, pow_mul]; norm_num
    simp only [hpar, ↓reduceIte, hpow, one_mul, hp]; ring
  · have hodd : m.val % 2 = 1 := by omega
    have hpow : (-1 : ℂ) ^ m.val = -1 := by
      rw [← Nat.div_add_mod m.val 2, hodd, pow_succ, pow_mul]; norm_num
    simp only [hpar, ↓reduceIte, hpow, hm]; ring

private lemma linearInterpTransfer1D_fourier_action (N : ℕ) [NeZero N] {t : ℝ}
    (ht : Complex.exp (Complex.I * ((N : ℝ) * (2 * t) : ℂ)) = 1) (m : ZMod (2 * N)) :
    (∑ J : ZMod N, linearInterpTransfer1D N m J *
        Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ))) =
      ∑ a : Fin 2, (interpFactor1D t a : ℂ) *
        Complex.exp (Complex.I * (((t + Real.pi * (a.val : ℝ)) * (m.val : ℝ) : ℝ) : ℂ)) := by
  have hminus : ∀ J : ZMod N, (m = ((2 * J.val : ℕ) : ZMod (2 * N)) - 1) ↔
      (m + 1 = ((2 * J.val : ℕ) : ZMod (2 * N))) := fun _ ↦ eq_sub_iff_add_eq
  have hplus : ∀ J : ZMod N, (m = ((2 * J.val : ℕ) : ZMod (2 * N)) + 1) ↔
      (m - 1 = ((2 * J.val : ℕ) : ZMod (2 * N))) := fun _ ↦ sub_eq_iff_eq_add.symm
  have heven_eval : ∀ x : ZMod (2 * N),
      (∑ J : ZMod N, (if x = ((2 * J.val : ℕ) : ZMod (2 * N)) then (1 : ℂ) else 0) *
          Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ))) =
        if x.val % 2 = 0 then Complex.exp (Complex.I * ((t * (x.val : ℝ) : ℝ) : ℂ)) else 0 := by
    intro x
    by_cases hx : x.val % 2 = 0
    · rcases zmod_two_mul_even_unique x hx with ⟨hJ0, hiff⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim),
        Finset.sum_eq_single ((x.val / 2 : ℕ) : ZMod N)]
      · have htrue : x = ((2 * ((x.val / 2 : ℕ) : ZMod N).val : ℕ) : ZMod (2 * N)) :=
          (hiff _).mpr rfl
        rw [ite_eq_left_iff.mpr (fun h ↦ (h htrue).elim), one_mul, hJ0]
        have hx2 : 2 * (x.val / 2 : ℕ) = x.val := by omega
        have hx2c : (2 : ℂ) * (((x.val / 2 : ℕ) : ℂ)) = (x.val : ℂ) := by exact_mod_cast hx2
        congr 1; push_cast; linear_combination (Complex.I * (t : ℂ)) * hx2c
      · intro J _ hJ
        rw [ite_eq_right_iff.mpr (fun h ↦ ((hiff J).not.mpr hJ h).elim), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]
      exact Finset.sum_eq_zero fun J _ ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ (zmod_two_mul_even_false x (by omega) J h).elim),
          zero_mul]
  have hL : (∑ J : ZMod N, linearInterpTransfer1D N m J *
        Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) *
        (if m.val % 2 = 0 then (1 : ℂ) else (Real.cos t : ℂ)) := by
    have hexp : (∑ J : ZMod N, linearInterpTransfer1D N m J *
          Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ))) =
        (1 / 2 : ℂ) * (∑ J : ZMod N,
            (if m + 1 = ((2 * J.val : ℕ) : ZMod (2 * N)) then (1 : ℂ) else 0) *
              Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ))) +
          (∑ J : ZMod N,
            (if m = ((2 * J.val : ℕ) : ZMod (2 * N)) then (1 : ℂ) else 0) *
              Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ))) +
          (1 / 2 : ℂ) * (∑ J : ZMod N,
            (if m - 1 = ((2 * J.val : ℕ) : ZMod (2 * N)) then (1 : ℂ) else 0) *
              Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ))) := by
      simp only [linearInterpTransfer1D_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum, hminus, hplus]
    rw [hexp, heven_eval, heven_eval, heven_eval]
    have hpar_succ : ∀ x : ZMod (2 * N), (x + 1).val % 2 = 1 - x.val % 2 := fun x ↦ by
      have hx := ZMod.val_lt x
      rw [show x + 1 = ((x.val + 1 : ℕ) : ZMod (2 * N)) by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val], ZMod.val_natCast]
      by_cases hlt : x.val + 1 < 2 * N
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show x.val + 1 = 2 * N by omega, Nat.mod_self]; omega
    have hp1 := hpar_succ m
    have hm1 := hpar_succ (m - 1); rw [sub_add_cancel] at hm1
    by_cases hpar : m.val % 2 = 0
    · simp only [hpar, ↓reduceIte, show (m + 1).val % 2 ≠ 0 by omega,
        show (m - 1).val % 2 ≠ 0 by omega, mul_zero, zero_add, add_zero, mul_one]
    · have hp0 : (m + 1).val % 2 = 0 := by omega
      have hm0 : (m - 1).val % 2 = 0 := by omega
      simp only [hpar, hp0, hm0, ↓reduceIte, add_zero]
      rw [exp_zmod_add_one_mul ht m, exp_zmod_sub_one_mul ht m]
      have he1 : Complex.exp (Complex.I * ((t * ((m.val : ℝ) + 1) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) *
            ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
        have hpos : Complex.exp ((t : ℂ) * Complex.I) =
            (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rw [← hpos, ← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (Complex.I * ((t * ((m.val : ℝ) - 1) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) *
            ((Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I) := by
        have hneg : Complex.exp (((-t : ℝ) : ℂ) * Complex.I) =
            (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
            Real.sin_neg]
          push_cast; ring
        rw [← hneg, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [he1, he2]; ring
  rw [hL, Fin.sum_univ_two]
  simp only [interpFactor1D_zero, interpFactor1D_one, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, mul_zero, add_zero, mul_one]
  have hR1 : Complex.exp (Complex.I * (((t + Real.pi) * (m.val : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) * (-1 : ℂ) ^ m.val := by
    rw [← exp_pi_mul_nat_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hR1]
  have hcos_sum : Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / 2)
  have hcos_sub : Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 = Real.cos t := by
    have h := Real.cos_two_mul' (t / 2); rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
    exact h.symm
  by_cases hpar : m.val % 2 = 0
  · have hpow : (-1 : ℂ) ^ m.val = 1 := by
      rw [← Nat.div_add_mod m.val 2, hpar, add_zero, pow_mul]; norm_num
    simp only [hpar, ↓reduceIte, hpow, mul_one]
    have hC : ((Real.cos (t / 2) ^ 2 : ℝ) : ℂ) + ((Real.sin (t / 2) ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast hcos_sum
    linear_combination -Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) * hC
  · have hodd : m.val % 2 = 1 := by omega
    have hpow : (-1 : ℂ) ^ m.val = -1 := by
      rw [← Nat.div_add_mod m.val 2, hodd, pow_succ, pow_mul]; norm_num
    simp only [hpar, ↓reduceIte, hpow]
    have hC : ((Real.cos (t / 2) ^ 2 : ℝ) : ℂ) - ((Real.sin (t / 2) ^ 2 : ℝ) : ℂ) =
        (Real.cos t : ℂ) := by
      exact_mod_cast hcos_sub
    linear_combination -Complex.exp (Complex.I * ((t * (m.val : ℝ) : ℝ) : ℂ)) * hC

/-- **Prolongation symbol identity** ($P_h G = F \widehat{\bm P}_h$): the geometric 3D Nédélec
prolongation `edgeProlongation` maps the coarse Fourier basis $G$ at frequency $2\bm\theta$ into
the 24D fine edge-harmonic space $F$ with coefficient matrix `harmonicProlongationSymbol θ`. -/
theorem edgeProlongation_mul_coarseFourierBasisMat (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] {θ : Fin 3 → ℝ}
    (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (doubleFreq θ)) :
    edgeProlongation N₁ N₂ N₃ * coarseFourierBasisMat N₁ N₂ N₃ θ =
      edgeHarmonicBasisMat N₁ N₂ N₃ θ * harmonicProlongationSymbol θ := by
  have hθ0 : Complex.exp (Complex.I * ((N₁ : ℝ) * (2 * θ 0) : ℂ)) = 1 := by
    simpa [doubleFreq_def] using hθ.1
  have hθ1 : Complex.exp (Complex.I * ((N₂ : ℝ) * (2 * θ 1) : ℂ)) = 1 := by
    simpa [doubleFreq_def] using hθ.2.1
  have hθ2 : Complex.exp (Complex.I * ((N₃ : ℝ) * (2 * θ 2) : ℂ)) = 1 := by
    simpa [doubleFreq_def] using hθ.2.2
  ext ⟨r, m₁, m₂, m₃⟩ s
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_eq_single r]
    · have hRHS : (∑ α : AliasIdx, ∑ t : Fin 3,
          edgeHarmonicBasisMat N₁ N₂ N₃ θ (r, m₁, m₂, m₃) (α, t) *
            harmonicProlongationSymbol θ (α, t) r) =
          ∑ α : AliasIdx, (edgeTransferEntry θ α r : ℂ) *
            edgeFourierMode (aliasFreq θ α) (Pi.single r 1) (r, m₁, m₂, m₃) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp [edgeHarmonicBasisMat_def, harmonicProlongationSymbol_apply, mul_comm]
        · intro t _ htr; simp [harmonicProlongationSymbol_apply, htr]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      rw [hRHS]
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
      rcases hr with rfl | rfl | rfl
      · have hL : (∑ x : ZMod N₁ × ZMod N₂ × ZMod N₃,
            edgeProlongation N₁ N₂ N₃ (0, m₁, m₂, m₃) (0, x) *
              coarseFourierBasisMat N₁ N₂ N₃ θ (0, x) 0) =
            (∑ J₁ : ZMod N₁, copyTransfer1D N₁ m₁ J₁ *
              Complex.exp (Complex.I * ((2 * θ 0 * ((J₁.val : ℝ) + 1 / 2) : ℝ) : ℂ))) *
            (∑ J₂ : ZMod N₂, linearInterpTransfer1D N₂ m₂ J₂ *
              Complex.exp (Complex.I * ((2 * θ 1 * (J₂.val : ℝ) : ℝ) : ℂ))) *
            (∑ J₃ : ZMod N₃, linearInterpTransfer1D N₃ m₃ J₃ *
              Complex.exp (Complex.I * ((2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ))) := by
          rw [← sum_prod3_factor]
          refine Finset.sum_congr rfl fun ⟨J₁, J₂, J₃⟩ _ ↦ ?_
          simp only [edgeProlongation_apply, coarseFourierBasisMat_def, Matrix.of_apply,
            edgeFourierMode_def, doubleFreq_def, Pi.single_eq_same, one_mul, ↓reduceIte,
            show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, add_zero]
          rw [show Complex.I * ((2 * θ 0 * ((J₁.val : ℝ) + 1 / 2) + 2 * θ 1 * (J₂.val : ℝ) +
                2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ) =
              Complex.I * ((2 * θ 0 * ((J₁.val : ℝ) + 1 / 2) : ℝ) : ℂ) +
                Complex.I * ((2 * θ 1 * (J₂.val : ℝ) : ℝ) : ℂ) +
                Complex.I * ((2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ) by push_cast; ring,
            Complex.exp_add, Complex.exp_add]; ring
        have hR : (∑ α : AliasIdx, (edgeTransferEntry θ α 0 : ℂ) *
              edgeFourierMode (aliasFreq θ α) (Pi.single 0 1) (0, m₁, m₂, m₃)) =
            (∑ a₀ : Fin 2, (copyFactor1D (θ 0) a₀ : ℂ) *
              Complex.exp (Complex.I *
                (((θ 0 + Real.pi * (a₀.val : ℝ)) * ((m₁.val : ℝ) + 1 / 2) : ℝ) : ℂ))) *
            (∑ a₁ : Fin 2, (interpFactor1D (θ 1) a₁ : ℂ) *
              Complex.exp (Complex.I *
                (((θ 1 + Real.pi * (a₁.val : ℝ)) * (m₂.val : ℝ) : ℝ) : ℂ))) *
            (∑ a₂ : Fin 2, (interpFactor1D (θ 2) a₂ : ℂ) *
              Complex.exp (Complex.I *
                (((θ 2 + Real.pi * (a₂.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ))) := by
          rw [← sum_prod3_factor]
          refine Finset.sum_congr rfl fun ⟨a₀, a₁, a₂⟩ _ ↦ ?_
          simp only [edgeTransferEntry_zero, edgeFourierMode_def, aliasFreq_def, aliasBit_zero,
            aliasBit_one, aliasBit_two, Pi.single_eq_same, one_mul, ↓reduceIte,
            show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, add_zero]
          rw [show Complex.I * (((θ 0 + Real.pi * (a₀.val : ℝ)) * ((m₁.val : ℝ) + 1 / 2) +
                (θ 1 + Real.pi * (a₁.val : ℝ)) * (m₂.val : ℝ) +
                (θ 2 + Real.pi * (a₂.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ) =
              Complex.I * (((θ 0 + Real.pi * (a₀.val : ℝ)) * ((m₁.val : ℝ) + 1 / 2) : ℝ) : ℂ) +
                Complex.I * (((θ 1 + Real.pi * (a₁.val : ℝ)) * (m₂.val : ℝ) : ℝ) : ℂ) +
                Complex.I * (((θ 2 + Real.pi * (a₂.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ) by
              push_cast; ring,
            Complex.exp_add, Complex.exp_add]; push_cast; ring
        rw [hL, hR, copyTransfer1D_fourier_action N₁ hθ0 m₁,
          linearInterpTransfer1D_fourier_action N₂ hθ1 m₂,
          linearInterpTransfer1D_fourier_action N₃ hθ2 m₃]
      · have hL : (∑ x : ZMod N₁ × ZMod N₂ × ZMod N₃,
            edgeProlongation N₁ N₂ N₃ (1, m₁, m₂, m₃) (1, x) *
              coarseFourierBasisMat N₁ N₂ N₃ θ (1, x) 1) =
            (∑ J₁ : ZMod N₁, linearInterpTransfer1D N₁ m₁ J₁ *
              Complex.exp (Complex.I * ((2 * θ 0 * (J₁.val : ℝ) : ℝ) : ℂ))) *
            (∑ J₂ : ZMod N₂, copyTransfer1D N₂ m₂ J₂ *
              Complex.exp (Complex.I * ((2 * θ 1 * ((J₂.val : ℝ) + 1 / 2) : ℝ) : ℂ))) *
            (∑ J₃ : ZMod N₃, linearInterpTransfer1D N₃ m₃ J₃ *
              Complex.exp (Complex.I * ((2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ))) := by
          rw [← sum_prod3_factor]
          refine Finset.sum_congr rfl fun ⟨J₁, J₂, J₃⟩ _ ↦ ?_
          simp only [edgeProlongation_apply, coarseFourierBasisMat_def, Matrix.of_apply,
            edgeFourierMode_def, doubleFreq_def, Pi.single_eq_same, one_mul, ↓reduceIte,
            show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, add_zero]
          rw [show Complex.I * ((2 * θ 0 * (J₁.val : ℝ) + 2 * θ 1 * ((J₂.val : ℝ) + 1 / 2) +
                2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ) =
              Complex.I * ((2 * θ 0 * (J₁.val : ℝ) : ℝ) : ℂ) +
                Complex.I * ((2 * θ 1 * ((J₂.val : ℝ) + 1 / 2) : ℝ) : ℂ) +
                Complex.I * ((2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ) by push_cast; ring,
            Complex.exp_add, Complex.exp_add]; ring
        have hR : (∑ α : AliasIdx, (edgeTransferEntry θ α 1 : ℂ) *
              edgeFourierMode (aliasFreq θ α) (Pi.single 1 1) (1, m₁, m₂, m₃)) =
            (∑ a₀ : Fin 2, (interpFactor1D (θ 0) a₀ : ℂ) *
              Complex.exp (Complex.I *
                (((θ 0 + Real.pi * (a₀.val : ℝ)) * (m₁.val : ℝ) : ℝ) : ℂ))) *
            (∑ a₁ : Fin 2, (copyFactor1D (θ 1) a₁ : ℂ) *
              Complex.exp (Complex.I *
                (((θ 1 + Real.pi * (a₁.val : ℝ)) * ((m₂.val : ℝ) + 1 / 2) : ℝ) : ℂ))) *
            (∑ a₂ : Fin 2, (interpFactor1D (θ 2) a₂ : ℂ) *
              Complex.exp (Complex.I *
                (((θ 2 + Real.pi * (a₂.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ))) := by
          rw [← sum_prod3_factor]
          refine Finset.sum_congr rfl fun ⟨a₀, a₁, a₂⟩ _ ↦ ?_
          simp only [edgeTransferEntry_one, edgeFourierMode_def, aliasFreq_def, aliasBit_zero,
            aliasBit_one, aliasBit_two, Pi.single_eq_same, one_mul, ↓reduceIte,
            show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, add_zero]
          rw [show Complex.I * (((θ 0 + Real.pi * (a₀.val : ℝ)) * (m₁.val : ℝ) +
                (θ 1 + Real.pi * (a₁.val : ℝ)) * ((m₂.val : ℝ) + 1 / 2) +
                (θ 2 + Real.pi * (a₂.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ) =
              Complex.I * (((θ 0 + Real.pi * (a₀.val : ℝ)) * (m₁.val : ℝ) : ℝ) : ℂ) +
                Complex.I * (((θ 1 + Real.pi * (a₁.val : ℝ)) * ((m₂.val : ℝ) + 1 / 2) : ℝ) : ℂ) +
                Complex.I * (((θ 2 + Real.pi * (a₂.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ) by
              push_cast; ring,
            Complex.exp_add, Complex.exp_add]; push_cast; ring
        rw [hL, hR, linearInterpTransfer1D_fourier_action N₁ hθ0 m₁,
          copyTransfer1D_fourier_action N₂ hθ1 m₂,
          linearInterpTransfer1D_fourier_action N₃ hθ2 m₃]
      · have hL : (∑ x : ZMod N₁ × ZMod N₂ × ZMod N₃,
            edgeProlongation N₁ N₂ N₃ (2, m₁, m₂, m₃) (2, x) *
              coarseFourierBasisMat N₁ N₂ N₃ θ (2, x) 2) =
            (∑ J₁ : ZMod N₁, linearInterpTransfer1D N₁ m₁ J₁ *
              Complex.exp (Complex.I * ((2 * θ 0 * (J₁.val : ℝ) : ℝ) : ℂ))) *
            (∑ J₂ : ZMod N₂, linearInterpTransfer1D N₂ m₂ J₂ *
              Complex.exp (Complex.I * ((2 * θ 1 * (J₂.val : ℝ) : ℝ) : ℂ))) *
            (∑ J₃ : ZMod N₃, copyTransfer1D N₃ m₃ J₃ *
              Complex.exp (Complex.I * ((2 * θ 2 * ((J₃.val : ℝ) + 1 / 2) : ℝ) : ℂ))) := by
          rw [← sum_prod3_factor]
          refine Finset.sum_congr rfl fun ⟨J₁, J₂, J₃⟩ _ ↦ ?_
          simp only [edgeProlongation_apply, coarseFourierBasisMat_def, Matrix.of_apply,
            edgeFourierMode_def, doubleFreq_def, Pi.single_eq_same, one_mul, ↓reduceIte,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero]
          rw [show Complex.I * ((2 * θ 0 * (J₁.val : ℝ) + 2 * θ 1 * (J₂.val : ℝ) +
                2 * θ 2 * ((J₃.val : ℝ) + 1 / 2) : ℝ) : ℂ) =
              Complex.I * ((2 * θ 0 * (J₁.val : ℝ) : ℝ) : ℂ) +
                Complex.I * ((2 * θ 1 * (J₂.val : ℝ) : ℝ) : ℂ) +
                Complex.I * ((2 * θ 2 * ((J₃.val : ℝ) + 1 / 2) : ℝ) : ℂ) by push_cast; ring,
            Complex.exp_add, Complex.exp_add]; ring
        have hR : (∑ α : AliasIdx, (edgeTransferEntry θ α 2 : ℂ) *
              edgeFourierMode (aliasFreq θ α) (Pi.single 2 1) (2, m₁, m₂, m₃)) =
            (∑ a₀ : Fin 2, (interpFactor1D (θ 0) a₀ : ℂ) *
              Complex.exp (Complex.I *
                (((θ 0 + Real.pi * (a₀.val : ℝ)) * (m₁.val : ℝ) : ℝ) : ℂ))) *
            (∑ a₁ : Fin 2, (interpFactor1D (θ 1) a₁ : ℂ) *
              Complex.exp (Complex.I *
                (((θ 1 + Real.pi * (a₁.val : ℝ)) * (m₂.val : ℝ) : ℝ) : ℂ))) *
            (∑ a₂ : Fin 2, (copyFactor1D (θ 2) a₂ : ℂ) *
              Complex.exp (Complex.I *
                (((θ 2 + Real.pi * (a₂.val : ℝ)) * ((m₃.val : ℝ) + 1 / 2) : ℝ) : ℂ))) := by
          rw [← sum_prod3_factor]
          refine Finset.sum_congr rfl fun ⟨a₀, a₁, a₂⟩ _ ↦ ?_
          simp only [edgeTransferEntry_two, edgeFourierMode_def, aliasFreq_def, aliasBit_zero,
            aliasBit_one, aliasBit_two, Pi.single_eq_same, one_mul, ↓reduceIte,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero]
          rw [show Complex.I * (((θ 0 + Real.pi * (a₀.val : ℝ)) * (m₁.val : ℝ) +
                (θ 1 + Real.pi * (a₁.val : ℝ)) * (m₂.val : ℝ) +
                (θ 2 + Real.pi * (a₂.val : ℝ)) * ((m₃.val : ℝ) + 1 / 2) : ℝ) : ℂ) =
              Complex.I * (((θ 0 + Real.pi * (a₀.val : ℝ)) * (m₁.val : ℝ) : ℝ) : ℂ) +
                Complex.I * (((θ 1 + Real.pi * (a₁.val : ℝ)) * (m₂.val : ℝ) : ℝ) : ℂ) +
                Complex.I * (((θ 2 + Real.pi * (a₂.val : ℝ)) * ((m₃.val : ℝ) + 1 / 2) : ℝ) : ℂ) by
              push_cast; ring,
            Complex.exp_add, Complex.exp_add]; push_cast; ring
        rw [hL, hR, linearInterpTransfer1D_fourier_action N₁ hθ0 m₁,
          linearInterpTransfer1D_fourier_action N₂ hθ1 m₂,
          copyTransfer1D_fourier_action N₃ hθ2 m₃]
    · intro t _ htr
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [edgeProlongation_apply_of_ne N₁ N₂ N₃ htr.symm, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  · have hL0 : (∑ t : Fin 3, ∑ x : ZMod N₁ × ZMod N₂ × ZMod N₃,
        edgeProlongation N₁ N₂ N₃ (r, m₁, m₂, m₃) (t, x) *
          coarseFourierBasisMat N₁ N₂ N₃ θ (t, x) s) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases htr : r = t
      · subst htr
        simp [coarseFourierBasisMat_def, edgeFourierMode_def, Pi.single_eq_of_ne hrs]
      · rw [edgeProlongation_apply_of_ne N₁ N₂ N₃ htr, zero_mul]
    have hR0 : (∑ α : AliasIdx, ∑ t : Fin 3,
        edgeHarmonicBasisMat N₁ N₂ N₃ θ (r, m₁, m₂, m₃) (α, t) *
          harmonicProlongationSymbol θ (α, t) s) = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hts : t = s
      · subst hts
        simp [edgeHarmonicBasisMat_def, edgeFourierMode_def, Pi.single_eq_of_ne hrs]
      · simp [harmonicProlongationSymbol_apply, hts]
    rw [hL0, hR0]

private lemma zmod_two_mul_copy_adjoint_sum (N : ℕ) [NeZero N] (t : ℝ) (a : Fin 2) (J : ZMod N) :
    (∑ m : ZMod (2 * N), copyTransfer1D N m J *
        Complex.exp (Complex.I *
          (((t + Real.pi * (a.val : ℝ)) * ((m.val : ℝ) + 1 / 2) : ℝ) : ℂ))) =
      (2 : ℂ) * (copyFactor1D t a : ℂ) *
        Complex.exp (Complex.I * ((2 * t * ((J.val : ℝ) + 1 / 2) : ℝ) : ℂ)) := by
  have h2J : 2 * J.val < 2 * N := by have := ZMod.val_lt J; omega
  have h2J1 : 2 * J.val + 1 < 2 * N := by have := ZMod.val_lt J; omega
  let g : ZMod (2 * N) → ℂ := fun m ↦
    Complex.exp (Complex.I *
      (((t + Real.pi * (a.val : ℝ)) * ((m.val : ℝ) + 1 / 2) : ℝ) : ℂ))
  have hsum : (∑ m : ZMod (2 * N), copyTransfer1D N m J * g m) =
      g ((2 * J.val : ℕ) : ZMod (2 * N)) + g ((2 * J.val + 1 : ℕ) : ZMod (2 * N)) := by
    simp only [copyTransfer1D_apply, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (∑ m : ZMod (2 * N), copyTransfer1D N m J * g m) = _
  rw [hsum]
  dsimp only [g]
  rw [ZMod.val_natCast_of_lt h2J, ZMod.val_natCast_of_lt h2J1]
  have hp : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) =
      (Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))) =
      (Real.cos (t / 2) : ℂ) - (Real.sin (t / 2) : ℂ) * Complex.I := by
    rw [show -(Complex.I * ((t / 2 : ℝ) : ℂ)) = ((-(t / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h_even_pi : Complex.exp (Complex.I * ((Real.pi * ((2 * J.val : ℕ) : ℝ) : ℝ) : ℂ)) = 1 := by
    rw [exp_pi_mul_nat_eq, pow_mul]; norm_num
  have h_odd_pi :
      Complex.exp (Complex.I * ((Real.pi * ((2 * J.val + 1 : ℕ) : ℝ) : ℝ) : ℂ)) = -1 := by
    rw [exp_pi_mul_nat_eq, pow_succ, pow_mul]; norm_num
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases ha with rfl | rfl
  · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, copyFactor1D_zero]
    have h1 : Complex.exp (Complex.I * ((t * (((2 * J.val : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * t * ((J.val : ℝ) + 1 / 2) : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * ((t * (((2 * J.val + 1 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * t * ((J.val : ℝ) + 1 / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2, hp, hm]; ring
  · simp only [Fin.val_one, Nat.cast_one, mul_one, copyFactor1D_one]
    have h1 :
        Complex.exp (Complex.I * (((t + Real.pi) * (((2 * J.val : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * t * ((J.val : ℝ) + 1 / 2) : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((Real.pi * ((2 * J.val : ℕ) : ℝ) : ℝ) : ℂ)) *
          Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 :
        Complex.exp (Complex.I *
            (((t + Real.pi) * (((2 * J.val + 1 : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * t * ((J.val : ℝ) + 1 / 2) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.pi * ((2 * J.val + 1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2, h_even_pi, h_odd_pi, Complex.exp_pi_div_two_mul_I, hp, hm]
    ring_nf; simp [Complex.I_sq]

private lemma zmod_two_mul_interp_adjoint_sum (N : ℕ) [NeZero N] {t : ℝ}
    (ht : Complex.exp (Complex.I * ((N : ℝ) * (2 * t) : ℂ)) = 1) (a : Fin 2) (J : ZMod N) :
    (∑ m : ZMod (2 * N), linearInterpTransfer1D N m J *
        Complex.exp (Complex.I * (((t + Real.pi * (a.val : ℝ)) * (m.val : ℝ) : ℝ) : ℂ))) =
      (2 : ℂ) * (interpFactor1D t a : ℂ) *
        Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ)) := by
  have h2J : 2 * J.val < 2 * N := by have := ZMod.val_lt J; omega
  set x0 : ZMod (2 * N) := ((2 * J.val : ℕ) : ZMod (2 * N))
  have hx0_val : x0.val = 2 * J.val := ZMod.val_natCast_of_lt h2J
  have hexp_a :
      Complex.exp (Complex.I * ((N : ℝ) * (2 * ((t + Real.pi * (a.val : ℝ) : ℝ) : ℂ)))) = 1 := by
    have harg : Complex.I * ((N : ℝ) * (2 * ((t + Real.pi * (a.val : ℝ) : ℝ) : ℂ))) =
        Complex.I * ((N : ℝ) * (2 * t) : ℂ) +
          (((N * a.val : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, ht, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  let g : ZMod (2 * N) → ℂ := fun m ↦
    Complex.exp (Complex.I * (((t + Real.pi * (a.val : ℝ)) * (m.val : ℝ) : ℝ) : ℂ))
  have hsum : (∑ m : ZMod (2 * N), linearInterpTransfer1D N m J * g m) =
      (1 / 2 : ℂ) * g (x0 - 1) + g x0 + (1 / 2 : ℂ) * g (x0 + 1) := by
    simp only [linearInterpTransfer1D_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, x0]
  change (∑ m : ZMod (2 * N), linearInterpTransfer1D N m J * g m) = _
  rw [hsum]
  dsimp only [g]
  rw [exp_zmod_sub_one_mul hexp_a x0, exp_zmod_add_one_mul hexp_a x0, hx0_val]
  have hbase :
      Complex.exp (Complex.I * (((t + Real.pi * (a.val : ℝ)) * ((2 * J.val : ℕ) : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ)) := by
    have harg : Complex.I * (((t + Real.pi * (a.val : ℝ)) * ((2 * J.val : ℕ) : ℝ) : ℝ) : ℂ) =
        Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ) +
          (((a.val * J.val : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsub :
      Complex.exp (Complex.I *
          (((t + Real.pi * (a.val : ℝ)) * (((2 * J.val : ℕ) : ℝ) - 1) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ)) *
        ((Real.cos (t + Real.pi * (a.val : ℝ)) : ℂ) -
          (Real.sin (t + Real.pi * (a.val : ℝ)) : ℂ) * Complex.I) := by
    have hneg : Complex.exp (((-(t + Real.pi * (a.val : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (Real.cos (t + Real.pi * (a.val : ℝ)) : ℂ) -
          (Real.sin (t + Real.pi * (a.val : ℝ)) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [← hneg, ← hbase, ← Complex.exp_add]; congr 1; push_cast; ring
  have hadd :
      Complex.exp (Complex.I *
          (((t + Real.pi * (a.val : ℝ)) * (((2 * J.val : ℕ) : ℝ) + 1) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ)) *
        ((Real.cos (t + Real.pi * (a.val : ℝ)) : ℂ) +
          (Real.sin (t + Real.pi * (a.val : ℝ)) : ℂ) * Complex.I) := by
    have hpos : Complex.exp (((t + Real.pi * (a.val : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Real.cos (t + Real.pi * (a.val : ℝ)) : ℂ) +
          (Real.sin (t + Real.pi * (a.val : ℝ)) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [← hpos, ← hbase, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hsub, hbase, hadd]
  have hcos_id : (1 + Real.cos (t + Real.pi * (a.val : ℝ))) = 2 * interpFactor1D t a := by
    have hsq := Real.cos_two_mul (t / 2)
    have h2t : 2 * (t / 2) = t := by ring
    rw [h2t] at hsq
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases ha with rfl | rfl
    · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, interpFactor1D_zero]; linarith
    · simp only [Fin.val_one, Nat.cast_one, mul_one, interpFactor1D_one, Real.cos_add_pi]
      have hsc := Real.cos_sq_add_sin_sq (t / 2); linarith
  have hC : (1 : ℂ) + (Real.cos (t + Real.pi * (a.val : ℝ)) : ℂ) =
      (2 : ℂ) * (interpFactor1D t a : ℂ) := by exact_mod_cast hcos_id
  linear_combination Complex.exp (Complex.I * ((2 * t * (J.val : ℝ) : ℝ) : ℂ)) * hC

/-- **Restriction symbol identity** ($R_h F = G \widehat{\bm R}_h$): the Euclidean adjoint
`edgeRestriction = (edgeProlongation)ᴴ` maps the 24D fine edge-harmonic basis $F$ into the
3D coarse Fourier basis $G$ with coefficient matrix $\widehat{\bm R}_h = 8 \widehat{\bm P}_h^*$. -/
theorem edgeRestriction_mul_edgeHarmonicBasisMat (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] {θ : Fin 3 → ℝ}
    (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (doubleFreq θ)) :
    edgeRestriction N₁ N₂ N₃ * edgeHarmonicBasisMat N₁ N₂ N₃ θ =
      coarseFourierBasisMat N₁ N₂ N₃ θ * harmonicRestrictionSymbol θ := by
  have hθ0 : Complex.exp (Complex.I * ((N₁ : ℝ) * (2 * θ 0) : ℂ)) = 1 := by
    simpa [doubleFreq_def] using hθ.1
  have hθ1 : Complex.exp (Complex.I * ((N₂ : ℝ) * (2 * θ 1) : ℂ)) = 1 := by
    simpa [doubleFreq_def] using hθ.2.1
  have hθ2 : Complex.exp (Complex.I * ((N₃ : ℝ) * (2 * θ 2) : ℂ)) = 1 := by
    simpa [doubleFreq_def] using hθ.2.2
  ext ⟨r, J₁, J₂, J₃⟩ ⟨α, s⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hrs : r = s
  · subst hrs
    rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
    · simp only [coarseFourierBasisMat_def, Matrix.of_apply, harmonicRestrictionSymbol_apply,
        ↓reduceIte]
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
      rcases hr with rfl | rfl | rfl
      · have hL : (∑ x : ZMod (2 * N₁) × ZMod (2 * N₂) × ZMod (2 * N₃),
            edgeRestriction N₁ N₂ N₃ (0, J₁, J₂, J₃) (0, x) *
              edgeHarmonicBasisMat N₁ N₂ N₃ θ (0, x) (α, 0)) =
            (∑ m₁ : ZMod (2 * N₁), copyTransfer1D N₁ m₁ J₁ *
              Complex.exp (Complex.I *
                (((θ 0 + Real.pi * (α.1.val : ℝ)) * ((m₁.val : ℝ) + 1 / 2) : ℝ) : ℂ))) *
            (∑ m₂ : ZMod (2 * N₂), linearInterpTransfer1D N₂ m₂ J₂ *
              Complex.exp (Complex.I *
                (((θ 1 + Real.pi * (α.2.1.val : ℝ)) * (m₂.val : ℝ) : ℝ) : ℂ))) *
            (∑ m₃ : ZMod (2 * N₃), linearInterpTransfer1D N₃ m₃ J₃ *
              Complex.exp (Complex.I *
                (((θ 2 + Real.pi * (α.2.2.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ))) := by
          rw [← sum_prod3_factor]
          refine Finset.sum_congr rfl fun ⟨m₁, m₂, m₃⟩ _ ↦ ?_
          simp only [edgeRestriction_apply, edgeProlongation_apply, edgeHarmonicBasisMat_def,
            Matrix.of_apply, edgeFourierMode_def, aliasFreq_def, aliasBit_zero, aliasBit_one,
            aliasBit_two, Pi.single_eq_same, one_mul, ↓reduceIte,
            show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, add_zero]
          rw [show Complex.I * (((θ 0 + Real.pi * (α.1.val : ℝ)) * ((m₁.val : ℝ) + 1 / 2) +
                (θ 1 + Real.pi * (α.2.1.val : ℝ)) * (m₂.val : ℝ) +
                (θ 2 + Real.pi * (α.2.2.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ) =
              Complex.I * (((θ 0 + Real.pi * (α.1.val : ℝ)) * ((m₁.val : ℝ) + 1 / 2) : ℝ) : ℂ) +
                Complex.I * (((θ 1 + Real.pi * (α.2.1.val : ℝ)) * (m₂.val : ℝ) : ℝ) : ℂ) +
                Complex.I * (((θ 2 + Real.pi * (α.2.2.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ) by
              push_cast; ring, Complex.exp_add, Complex.exp_add]; ring
        rw [hL, zmod_two_mul_copy_adjoint_sum N₁ (θ 0) α.1 J₁,
          zmod_two_mul_interp_adjoint_sum N₂ hθ1 α.2.1 J₂,
          zmod_two_mul_interp_adjoint_sum N₃ hθ2 α.2.2 J₃]
        simp only [edgeFourierMode_def, doubleFreq_def, Pi.single_eq_same, one_mul, ↓reduceIte,
          show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, add_zero,
          edgeTransferEntry_zero]
        rw [show Complex.I * ((2 * θ 0 * ((J₁.val : ℝ) + 1 / 2) + 2 * θ 1 * (J₂.val : ℝ) +
              2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ) =
            Complex.I * ((2 * θ 0 * ((J₁.val : ℝ) + 1 / 2) : ℝ) : ℂ) +
              Complex.I * ((2 * θ 1 * (J₂.val : ℝ) : ℝ) : ℂ) +
              Complex.I * ((2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, Complex.exp_add]; push_cast; ring
      · have hL : (∑ x : ZMod (2 * N₁) × ZMod (2 * N₂) × ZMod (2 * N₃),
            edgeRestriction N₁ N₂ N₃ (1, J₁, J₂, J₃) (1, x) *
              edgeHarmonicBasisMat N₁ N₂ N₃ θ (1, x) (α, 1)) =
            (∑ m₁ : ZMod (2 * N₁), linearInterpTransfer1D N₁ m₁ J₁ *
              Complex.exp (Complex.I *
                (((θ 0 + Real.pi * (α.1.val : ℝ)) * (m₁.val : ℝ) : ℝ) : ℂ))) *
            (∑ m₂ : ZMod (2 * N₂), copyTransfer1D N₂ m₂ J₂ *
              Complex.exp (Complex.I *
                (((θ 1 + Real.pi * (α.2.1.val : ℝ)) * ((m₂.val : ℝ) + 1 / 2) : ℝ) : ℂ))) *
            (∑ m₃ : ZMod (2 * N₃), linearInterpTransfer1D N₃ m₃ J₃ *
              Complex.exp (Complex.I *
                (((θ 2 + Real.pi * (α.2.2.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ))) := by
          rw [← sum_prod3_factor]
          refine Finset.sum_congr rfl fun ⟨m₁, m₂, m₃⟩ _ ↦ ?_
          simp only [edgeRestriction_apply, edgeProlongation_apply, edgeHarmonicBasisMat_def,
            Matrix.of_apply, edgeFourierMode_def, aliasFreq_def, aliasBit_zero, aliasBit_one,
            aliasBit_two, Pi.single_eq_same, one_mul, ↓reduceIte,
            show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, add_zero]
          rw [show Complex.I * (((θ 0 + Real.pi * (α.1.val : ℝ)) * (m₁.val : ℝ) +
                (θ 1 + Real.pi * (α.2.1.val : ℝ)) * ((m₂.val : ℝ) + 1 / 2) +
                (θ 2 + Real.pi * (α.2.2.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ) =
              Complex.I * (((θ 0 + Real.pi * (α.1.val : ℝ)) * (m₁.val : ℝ) : ℝ) : ℂ) +
                Complex.I * (((θ 1 + Real.pi * (α.2.1.val : ℝ)) * ((m₂.val : ℝ) + 1 / 2) : ℝ) : ℂ) +
                Complex.I * (((θ 2 + Real.pi * (α.2.2.val : ℝ)) * (m₃.val : ℝ) : ℝ) : ℂ) by
              push_cast; ring, Complex.exp_add, Complex.exp_add]; ring
        rw [hL, zmod_two_mul_interp_adjoint_sum N₁ hθ0 α.1 J₁,
          zmod_two_mul_copy_adjoint_sum N₂ (θ 1) α.2.1 J₂,
          zmod_two_mul_interp_adjoint_sum N₃ hθ2 α.2.2 J₃]
        simp only [edgeFourierMode_def, doubleFreq_def, Pi.single_eq_same, one_mul, ↓reduceIte,
          show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, add_zero,
          edgeTransferEntry_one]
        rw [show Complex.I * ((2 * θ 0 * (J₁.val : ℝ) + 2 * θ 1 * ((J₂.val : ℝ) + 1 / 2) +
              2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ) =
            Complex.I * ((2 * θ 0 * (J₁.val : ℝ) : ℝ) : ℂ) +
              Complex.I * ((2 * θ 1 * ((J₂.val : ℝ) + 1 / 2) : ℝ) : ℂ) +
              Complex.I * ((2 * θ 2 * (J₃.val : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, Complex.exp_add]; push_cast; ring
      · have hL : (∑ x : ZMod (2 * N₁) × ZMod (2 * N₂) × ZMod (2 * N₃),
            edgeRestriction N₁ N₂ N₃ (2, J₁, J₂, J₃) (2, x) *
              edgeHarmonicBasisMat N₁ N₂ N₃ θ (2, x) (α, 2)) =
            (∑ m₁ : ZMod (2 * N₁), linearInterpTransfer1D N₁ m₁ J₁ *
              Complex.exp (Complex.I *
                (((θ 0 + Real.pi * (α.1.val : ℝ)) * (m₁.val : ℝ) : ℝ) : ℂ))) *
            (∑ m₂ : ZMod (2 * N₂), linearInterpTransfer1D N₂ m₂ J₂ *
              Complex.exp (Complex.I *
                (((θ 1 + Real.pi * (α.2.1.val : ℝ)) * (m₂.val : ℝ) : ℝ) : ℂ))) *
            (∑ m₃ : ZMod (2 * N₃), copyTransfer1D N₃ m₃ J₃ *
              Complex.exp (Complex.I *
                (((θ 2 + Real.pi * (α.2.2.val : ℝ)) * ((m₃.val : ℝ) + 1 / 2) : ℝ) : ℂ))) := by
          rw [← sum_prod3_factor]
          refine Finset.sum_congr rfl fun ⟨m₁, m₂, m₃⟩ _ ↦ ?_
          simp only [edgeRestriction_apply, edgeProlongation_apply, edgeHarmonicBasisMat_def,
            Matrix.of_apply, edgeFourierMode_def, aliasFreq_def, aliasBit_zero, aliasBit_one,
            aliasBit_two, Pi.single_eq_same, one_mul, ↓reduceIte,
            show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero]
          rw [show Complex.I * (((θ 0 + Real.pi * (α.1.val : ℝ)) * (m₁.val : ℝ) +
                (θ 1 + Real.pi * (α.2.1.val : ℝ)) * (m₂.val : ℝ) +
                (θ 2 + Real.pi * (α.2.2.val : ℝ)) * ((m₃.val : ℝ) + 1 / 2) : ℝ) : ℂ) =
              Complex.I * (((θ 0 + Real.pi * (α.1.val : ℝ)) * (m₁.val : ℝ) : ℝ) : ℂ) +
                Complex.I * (((θ 1 + Real.pi * (α.2.1.val : ℝ)) * (m₂.val : ℝ) : ℝ) : ℂ) +
                Complex.I *
                  (((θ 2 + Real.pi * (α.2.2.val : ℝ)) * ((m₃.val : ℝ) + 1 / 2) : ℝ) : ℂ) by
              push_cast; ring, Complex.exp_add, Complex.exp_add]; ring
        rw [hL, zmod_two_mul_interp_adjoint_sum N₁ hθ0 α.1 J₁,
          zmod_two_mul_interp_adjoint_sum N₂ hθ1 α.2.1 J₂,
          zmod_two_mul_copy_adjoint_sum N₃ (θ 2) α.2.2 J₃]
        simp only [edgeFourierMode_def, doubleFreq_def, Pi.single_eq_same, one_mul, ↓reduceIte,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero,
          edgeTransferEntry_two]
        rw [show Complex.I * ((2 * θ 0 * (J₁.val : ℝ) + 2 * θ 1 * (J₂.val : ℝ) +
              2 * θ 2 * ((J₃.val : ℝ) + 1 / 2) : ℝ) : ℂ) =
            Complex.I * ((2 * θ 0 * (J₁.val : ℝ) : ℝ) : ℂ) +
              Complex.I * ((2 * θ 1 * (J₂.val : ℝ) : ℝ) : ℂ) +
              Complex.I * ((2 * θ 2 * ((J₃.val : ℝ) + 1 / 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.exp_add, Complex.exp_add]; push_cast; ring
    · intro t _ htr; simp [harmonicRestrictionSymbol_apply, htr.symm]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
    · intro t _ htr
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [edgeRestriction_apply, edgeProlongation_apply_of_ne N₁ N₂ N₃ htr, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ r)).elim
  · have hL0 : (∑ t : Fin 3, ∑ x : ZMod (2 * N₁) × ZMod (2 * N₂) × ZMod (2 * N₃),
        edgeRestriction N₁ N₂ N₃ (r, J₁, J₂, J₃) (t, x) *
          edgeHarmonicBasisMat N₁ N₂ N₃ θ (t, x) (α, s)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases htr : t = r
      · subst htr
        simp [edgeHarmonicBasisMat_def, edgeFourierMode_def, Pi.single_eq_of_ne hrs]
      · rw [edgeRestriction_apply, edgeProlongation_apply_of_ne N₁ N₂ N₃ htr, zero_mul]
    have hR0 : (∑ t : Fin 3, coarseFourierBasisMat N₁ N₂ N₃ θ (r, J₁, J₂, J₃) t *
        harmonicRestrictionSymbol θ t (α, s)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hts : s = t
      · subst hts
        simp [coarseFourierBasisMat_def, edgeFourierMode_def, Pi.single_eq_of_ne hrs]
      · simp [harmonicRestrictionSymbol_apply, hts]
    rw [hL0, hR0]

/-- Action of a fine-grid periodic operator on the 24-column Fourier basis $F$: if $L$ acts on
every alias mode $\bm\theta^{\bm\alpha}$ via $3 \times 3$ symbol $S(\bm\theta^{\bm\alpha})$, then
$L F = F \mathrm{diag}_{\bm\alpha} S(\bm\theta^{\bm\alpha})$. -/
theorem mul_edgeHarmonicBasisMat_of_mode_action (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (L : Matrix (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃))
      (PeriodicEdgeIdx (2 * N₁) (2 * N₂) (2 * N₃)) ℂ)
    (θ : Fin 3 → ℝ) (S : AliasIdx → Mat3C)
    (hL : ∀ (α : AliasIdx) (U : Fin 3 → ℂ),
      L *ᵥ edgeFourierMode (aliasFreq θ α) U =
        edgeFourierMode (aliasFreq θ α) (S α *ᵥ U)) :
    L * edgeHarmonicBasisMat N₁ N₂ N₃ θ =
      edgeHarmonicBasisMat N₁ N₂ N₃ θ * harmonicBlockDiag S := by
  ext p ⟨α, s⟩
  have hcol : (L * edgeHarmonicBasisMat N₁ N₂ N₃ θ) p (α, s) =
      (L *ᵥ edgeFourierMode (aliasFreq θ α) (Pi.single s 1)) p := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, edgeHarmonicBasisMat_def]
  rw [hcol, hL α (Pi.single s 1), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single α]
  · simp only [harmonicBlockDiag_apply, ↓reduceIte, edgeHarmonicBasisMat_def, Matrix.of_apply,
      edgeFourierMode_def]
    rw [Finset.sum_eq_single p.1]
    · simp [mul_comm]
    · intro t _ htp; simp [Pi.single_eq_of_ne (Ne.symm htp)]
    · intro hm; exact (hm (Finset.mem_univ p.1)).elim
  · intro β _ hβα
    exact Finset.sum_eq_zero fun t _ ↦ by simp [harmonicBlockDiag_apply, hβα]
  · intro hm; exact (hm (Finset.mem_univ α)).elim

/-- Exact harmonic block closure of the fine-grid shifted Maxwell operator:
$B_h^\sigma F = F \widehat{\bm A}_h^\sigma(\bm\theta)$. -/
theorem periodicShiftedMatrix_mul_edgeHarmonicBasisMat (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h)
    (k₀ σ : ℝ) {θ : Fin 3 → ℝ} (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (doubleFreq θ)) :
    periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ h k₀ σ * edgeHarmonicBasisMat N₁ N₂ N₃ θ =
      edgeHarmonicBasisMat N₁ N₂ N₃ θ * harmonicMaxwellSymbol τ h k₀ σ θ :=
  mul_edgeHarmonicBasisMat_of_mode_action N₁ N₂ N₃ _ θ _ fun α U ↦
    periodicShiftedMatrix_mulVec_edgeFourierMode (2 * N₁) (2 * N₂) (2 * N₃) hτ hh k₀ σ
      (isPeriodicGridFreq_aliasFreq hθ α) U

/-- **Edge-harmonic closure on two-level periodic Nédélec grids**:
On any periodic coarse grid $(N_1, N_2, N_3)$ with fine grid $(2N_1, 2N_2, 2N_3)$ and admissible
coarse frequency $2\bm\theta$:
1. $F^* F = 8 N_1 N_2 N_3 I_{24}$ and $G^* G = N_1 N_2 N_3 I_3$;
2. $A_h^\sigma F = F \widehat{\bm A}_h^\sigma(\bm\theta)$ and
   $A_{2h}^\sigma G = G \widehat A_{2h}^\sigma(2\bm\theta)$;
3. $P_h G = F \widehat{\bm P}_h(\bm\theta)$ and $R_h F = G \widehat{\bm R}_h(\bm\theta)$ with
   $\widehat{\bm R}_h = 8 \widehat{\bm P}_h^*$. -/
theorem prop_lfa_edge_harmonics (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    {τ h : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hh : 0 < h) (k₀ σ : ℝ) {θ : Fin 3 → ℝ}
    (hθ : IsPeriodicGridFreq N₁ N₂ N₃ (doubleFreq θ)) :
    let F := edgeHarmonicBasisMat N₁ N₂ N₃ θ
    let G := coarseFourierBasisMat N₁ N₂ N₃ θ
    Fᴴ * F = ((8 * N₁ * N₂ * N₃ : ℕ) : ℂ) • (1 : Matrix HarmonicEdgeIdx HarmonicEdgeIdx ℂ) ∧
      Gᴴ * G = ((N₁ * N₂ * N₃ : ℕ) : ℂ) • (1 : Mat3C) ∧
      periodicShiftedMatrix (2 * N₁) (2 * N₂) (2 * N₃) τ h k₀ σ * F =
        F * harmonicMaxwellSymbol τ h k₀ σ θ ∧
      periodicShiftedMatrix N₁ N₂ N₃ τ (2 * h) k₀ σ * G =
        G * edgeMaxwellSymbol τ (2 * h) k₀ σ (doubleFreq θ) ∧
      edgeProlongation N₁ N₂ N₃ * G = F * harmonicProlongationSymbol θ ∧
      edgeRestriction N₁ N₂ N₃ * F = G * harmonicRestrictionSymbol θ ∧
      harmonicRestrictionSymbol θ = (8 : ℂ) • (harmonicProlongationSymbol θ)ᴴ := by
  refine ⟨edgeHarmonicBasisMat_conjTranspose_mul N₁ N₂ N₃ θ,
    coarseFourierBasisMat_conjTranspose_mul N₁ N₂ N₃ θ,
    periodicShiftedMatrix_mul_edgeHarmonicBasisMat N₁ N₂ N₃ hτ hh k₀ σ hθ,
    ?_,
    edgeProlongation_mul_coarseFourierBasisMat N₁ N₂ N₃ hθ,
    edgeRestriction_mul_edgeHarmonicBasisMat N₁ N₂ N₃ hθ,
    harmonicRestrictionSymbol_def θ⟩
  ext p s
  have hcol : (periodicShiftedMatrix N₁ N₂ N₃ τ (2 * h) k₀ σ *
        coarseFourierBasisMat N₁ N₂ N₃ θ) p s =
      (periodicShiftedMatrix N₁ N₂ N₃ τ (2 * h) k₀ σ *ᵥ
        edgeFourierMode (doubleFreq θ) (Pi.single s 1)) p := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, coarseFourierBasisMat_def]
  rw [hcol, periodicShiftedMatrix_mulVec_edgeFourierMode N₁ N₂ N₃ hτ (by linarith) k₀ σ hθ,
    Matrix.mul_apply, Finset.sum_eq_single p.1]
  · simp [coarseFourierBasisMat_def, edgeFourierMode_def, Pi.single_apply, mul_comm]
  · intro t _ htp
    simp [coarseFourierBasisMat_def, edgeFourierMode_def, Pi.single_eq_of_ne (Ne.symm htp)]
  · intro hm; exact (hm (Finset.mem_univ p.1)).elim

end EdgeHarmonicClosure

end Papers.arxiv_2608_22903
