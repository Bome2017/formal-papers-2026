module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, Filip B. Maciejewski,
   Davide Venturelli, "Noise-Directed Adaptive Remapping for Integer Optimization: from qubits
   to (encoded) qudits", arXiv:2606.28234, https://arxiv.org/abs/2606.28234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2606_28234.AmplitudeDamping
public import Papers.arxiv_2606_28234.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Temperature Ladder Lindbladian and Gibbs Fixed Point (Section 3.1, Eq. (8))

Formalizes the finite-temperature generalization of amplitude damping in Section 3.1
(`sec:genAmpDamp`, Eq. (8) `eq:Lindblad`, lines 670–715) of `arXiv:2606.28234`:

- Ladder jump operators `L_j^- = |j-1⟩⟨j|`, `L_j^+ = |j⟩⟨j-1|` and dissipator `𝒟[L](ρ)`.
- Trace preservation `Tr(ℒ(ρ)) = 0`.
- Thermal Gibbs state `ρ_β = exp(-β H̃) / Tr(exp(-β H̃))` as a valid density matrix with strictly
  decreasing (exponentially suppressed) higher-level populations for `β > 0`.
- Under detailed balance `Γ_j^+ = Γ_j^- exp(-β (E_j - E_{j-1}))` with `Γ_j^- > 0`, `ρ_β` is the
  **unique** trace-1 (density-matrix) fixed point of `ℒ`.
- Exact second-order short-time Kraus expansion `shortTimeKrausChannel(t)(ρ) = ρ + t ℒ(ρ) + O(t²)`.

## Main definitions

- `Papers.arxiv_2606_28234.jumpDown`, `jumpUp`, `dissipator`, `lindbladian`.
- `Papers.arxiv_2606_28234.gibbsPartition`, `gibbsDensity`.
- `Papers.arxiv_2606_28234.lindbladDecayDiag`, `shortTimeKrausChannel`.

## Main results

- `Papers.arxiv_2606_28234.trace_lindbladian`.
- `Papers.arxiv_2606_28234.gibbsDensity_eq_exp_div_trace`,
  `Papers.arxiv_2606_28234.isDensityMatrix_gibbsDensity`,
  `Papers.arxiv_2606_28234.gibbsDensity_diag_strictAnti`.
- `Papers.arxiv_2606_28234.lindbladian_eq_zero_iff_eq_gibbsDensity`.
- `Papers.arxiv_2606_28234.shortTimeKrausChannel_eq`.
- `Papers.arxiv_2606_28234.amplitudeDamping_qutrit_witness`: unconditional qutrit (`d = 3`)
  witness combining zero-temperature amplitude damping and finite-temperature Gibbs equilibrium.
-/

public section

namespace Papers.arxiv_2606_28234

open Cslib.Quantum Matrix
open scoped ComplexOrder

/-- Lowering jump operator `L_{j+1}^- = |j⟩⟨j+1|` on a `d`-level qudit (Sec. 3.1, line 674). -/
noncomputable def jumpDown (d : ℕ) (j : Fin (d - 1)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.single ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ 1

/-- Raising jump operator `L_{j+1}^+ = |j+1⟩⟨j|` on a `d`-level qudit (Sec. 3.1, line 674). -/
noncomputable def jumpUp (d : ℕ) (j : Fin (d - 1)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.single ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩ 1

/-- `(L_j^-)† = L_j^+`. -/
theorem jumpDown_conjTranspose (d : ℕ) (j : Fin (d - 1)) :
    (jumpDown d j)ᴴ = jumpUp d j := by
  rw [jumpDown, jumpUp, Matrix.conjTranspose_single, star_one]

/-- `(L_j^+)† = L_j^-`. -/
theorem jumpUp_conjTranspose (d : ℕ) (j : Fin (d - 1)) :
    (jumpUp d j)ᴴ = jumpDown d j := by
  rw [← jumpDown_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Lindblad dissipator `𝒟[L](ρ) = L ρ L† - (1/2) (L† L ρ + ρ L† L)` (Sec. 3.1, lines 687–688). -/
noncomputable def dissipator {ι : Type*} [Fintype ι]
    (L ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  L * ρ * Lᴴ - ((1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L))

/-- Every Lindblad dissipator is traceless: `Tr(𝒟[L](ρ)) = 0`. -/
theorem trace_dissipator {ι : Type*} [Fintype ι] (L ρ : Matrix ι ι ℂ) :
    (dissipator L ρ).trace = 0 := by
  rw [dissipator, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_cycle L ρ Lᴴ, Matrix.mul_assoc ρ Lᴴ L, Matrix.trace_mul_comm ρ (Lᴴ * L)]
  simp only [smul_eq_mul]
  ring

/-- Finite-temperature ladder Lindbladian (Sec. 3.1, Eq. (8) `eq:Lindblad`, lines 676–685):
`ℒ(ρ) = ∑_{j=1}^{d-1} [Γ_j^- 𝒟[L_j^-](ρ) + Γ_j^+ 𝒟[L_j^+](ρ)]`. -/
noncomputable def lindbladian {d : ℕ} (Γm Γp : Fin (d - 1) → ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ j : Fin (d - 1),
    ((Γm j : ℂ) • dissipator (jumpDown d j) ρ + (Γp j : ℂ) • dissipator (jumpUp d j) ρ)

/-- The finite-temperature Lindbladian is traceless: `Tr(ℒ(ρ)) = 0`. -/
theorem trace_lindbladian {d : ℕ} (Γm Γp : Fin (d - 1) → ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (lindbladian Γm Γp ρ).trace = 0 := by
  rw [lindbladian, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_dissipator, trace_dissipator]
  simp

/-- Partition function `Z = ∑_{j=0}^{d-1} exp(-β E_j)`. -/
noncomputable def gibbsPartition {d : ℕ} (E : Fin d → ℝ) (β : ℝ) : ℝ :=
  ∑ j : Fin d, Real.exp (-β * E j)

/-- The partition function is strictly positive for `d ≥ 1`. -/
theorem gibbsPartition_pos {d : ℕ} [NeZero d] (E : Fin d → ℝ) (β : ℝ) :
    0 < gibbsPartition E β := by
  rw [gibbsPartition]
  exact Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs thermal density matrix `ρ_β = (1 / Z) ∑_j exp(-β E_j) |j⟩⟨j|`
(Sec. 3.1, lines 692–695). -/
noncomputable def gibbsDensity {d : ℕ} (E : Fin d → ℝ) (β : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ((gibbsPartition E β : ℂ)⁻¹) • Matrix.diagonal fun j ↦ (Real.exp (-β * E j) : ℂ)

/-- Entrywise evaluation of `gibbsDensity`. -/
theorem gibbsDensity_apply {d : ℕ} (E : Fin d → ℝ) (β : ℝ) (a b : Fin d) :
    gibbsDensity E β a b =
      if a = b then ((Real.exp (-β * E a) / gibbsPartition E β : ℝ) : ℂ) else 0 := by
  rw [gibbsDensity, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with h
  · push_cast; ring
  · simp

/-- `gibbsDensity` equals `exp(-β H̃) / Tr(exp(-β H̃))` (Sec. 3.1, Eq. at line 693). -/
theorem gibbsDensity_eq_exp_div_trace {d : ℕ} (E : Fin d → ℝ) (β : ℝ) :
    gibbsDensity E β =
      (NormedSpace.exp ((-(β : ℂ)) • costHamiltonian E)).trace⁻¹ •
        NormedSpace.exp ((-(β : ℂ)) • costHamiltonian E) := by
  have hdiag : (-(β : ℂ)) • costHamiltonian E =
      Matrix.diagonal fun j : Fin d ↦ ((-β * E j : ℝ) : ℂ) := by
    ext a b
    simp only [Matrix.smul_apply, costHamiltonian_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [hdiag, Matrix.exp_diagonal]
  have hexp : (NormedSpace.exp fun j : Fin d ↦ ((-β * E j : ℝ) : ℂ)) =
      fun j : Fin d ↦ (Real.exp (-β * E j) : ℂ) := by
    ext j
    simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [hexp]
  have htr : (Matrix.diagonal fun j : Fin d ↦ (Real.exp (-β * E j) : ℂ)).trace =
      (gibbsPartition E β : ℂ) := by
    simp [Matrix.trace, gibbsPartition]
  rw [htr, gibbsDensity]

/-- `gibbsDensity E β` is a genuine density matrix (`IsDensityMatrix`) for every `d ≥ 1`. -/
theorem isDensityMatrix_gibbsDensity {d : ℕ} [NeZero d] (E : Fin d → ℝ) (β : ℝ) :
    IsDensityMatrix (gibbsDensity E β) where
  posSemidef := by
    have hZ : 0 < gibbsPartition E β := gibbsPartition_pos E β
    have hdiag : gibbsDensity E β =
        Matrix.diagonal fun j ↦ ((Real.exp (-β * E j) / gibbsPartition E β : ℝ) : ℂ) := by
      ext a b
      rw [gibbsDensity_apply, Matrix.diagonal_apply]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro j
    rw [Complex.le_def]
    exact ⟨div_nonneg (Real.exp_pos _).le hZ.le, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag_apply, gibbsDensity_apply, ↓reduceIte]
    rw [← Complex.ofReal_sum, ← Finset.sum_div]
    have : ∑ x : Fin d, Real.exp (-β * E x) = gibbsPartition E β := rfl
    rw [this, div_self (gibbsPartition_pos E β).ne', Complex.ofReal_one]

/-- Exponential suppression of higher energy levels in the Gibbs state (Sec. 3.1,
lines 696–697): when `E` is strictly increasing and `β > 0`, the diagonal populations are
strictly decreasing in the level index `j`, with ratio `exp(-β (E_j - E_0))`. -/
theorem gibbsDensity_diag_strictAnti {d : ℕ} [NeZero d] {E : Fin d → ℝ}
    (hE : StrictMono E) {β : ℝ} (hβ : 0 < β) :
    StrictAnti fun j : Fin d ↦ (gibbsDensity E β j j).re := by
  intro i j hij
  simp only [gibbsDensity_apply, ↓reduceIte, Complex.ofReal_re]
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith [hE hij]))
    (gibbsPartition_pos E β)

private lemma single_mul_matrix_mul_single (d : ℕ) (p q r s : Fin d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    (Matrix.single p q (1 : ℂ) * ρ * Matrix.single r s (1 : ℂ)) a b =
      if a = p ∧ b = s then ρ q r else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases ha : a = p
  · subst ha
    by_cases hb : b = s
    · subst hb
      simp
    · have hb' : s ≠ b := Ne.symm hb
      simp [hb, hb']
  · have ha' : p ≠ a := Ne.symm ha
    simp [ha, ha']

private lemma jumpDown_mul_conjTranspose_apply (d : ℕ) (j : Fin (d - 1))
    (ρ : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    (jumpDown d j * ρ * (jumpDown d j)ᴴ) a b =
      if a.val = j.val ∧ b.val = j.val then
        ρ ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
      else 0 := by
  rw [jumpDown_conjTranspose, jumpDown, jumpUp, single_mul_matrix_mul_single]
  have hiff : (a = ⟨j.val, by omega⟩ ∧ b = ⟨j.val, by omega⟩) ↔
      (a.val = j.val ∧ b.val = j.val) := by
    simp [Fin.ext_iff]
  simp only [hiff]

private lemma jumpUp_mul_conjTranspose_apply (d : ℕ) (j : Fin (d - 1))
    (ρ : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    (jumpUp d j * ρ * (jumpUp d j)ᴴ) a b =
      if a.val = j.val + 1 ∧ b.val = j.val + 1 then
        ρ ⟨j.val, by omega⟩ ⟨j.val, by omega⟩
      else 0 := by
  rw [jumpUp_conjTranspose, jumpDown, jumpUp, single_mul_matrix_mul_single]
  have hiff : (a = ⟨j.val + 1, by omega⟩ ∧ b = ⟨j.val + 1, by omega⟩) ↔
      (a.val = j.val + 1 ∧ b.val = j.val + 1) := by
    simp [Fin.ext_iff]
  simp only [hiff]

private lemma jumpDown_conjTranspose_mul_self (d : ℕ) (j : Fin (d - 1)) :
    (jumpDown d j)ᴴ * jumpDown d j =
      Matrix.single ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ 1 := by
  rw [jumpDown_conjTranspose, jumpUp, jumpDown, Matrix.single_mul_single_same, mul_one]

private lemma jumpUp_conjTranspose_mul_self (d : ℕ) (j : Fin (d - 1)) :
    (jumpUp d j)ᴴ * jumpUp d j =
      Matrix.single ⟨j.val, by omega⟩ ⟨j.val, by omega⟩ 1 := by
  rw [jumpUp_conjTranspose, jumpDown, jumpUp, Matrix.single_mul_single_same, mul_one]

private lemma single_diag_mul_apply (d : ℕ) (p : Fin d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin d) :
    (Matrix.single p p (1 : ℂ) * ρ) a b = if a = p then ρ a b else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases ha : a = p
  · subst ha; simp
  · have ha' : p ≠ a := Ne.symm ha
    simp [ha, ha']

private lemma mul_single_diag_apply (d : ℕ) (p : Fin d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (a b : Fin d) :
    (ρ * Matrix.single p p (1 : ℂ)) a b = if b = p then ρ a b else 0 := by
  simp only [Matrix.mul_apply, Matrix.single_apply]
  by_cases hb : b = p
  · subst hb; simp
  · have hb' : p ≠ b := Ne.symm hb
    simp [hb, hb']

/-- Off-diagonal entry of the ladder Lindbladian: pure damping proportional to `ρ a b`. -/
private lemma lindbladian_offdiag_apply {d : ℕ} (Γm Γp : Fin (d - 1) → ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) {a b : Fin d} (hab : a ≠ b) :
    lindbladian Γm Γp ρ a b =
      -((1 / 2 : ℂ) *
        ((∑ j : Fin (d - 1),
          ((if a.val = j.val + 1 then Γm j else 0) + (if b.val = j.val + 1 then Γm j else 0) +
            (if a.val = j.val then Γp j else 0) + (if b.val = j.val then Γp j else 0) : ℝ) : ℂ))) *
        ρ a b := by
  rw [lindbladian, Matrix.sum_apply]
  have hterm : ∀ j : Fin (d - 1),
      ((Γm j : ℂ) • dissipator (jumpDown d j) ρ + (Γp j : ℂ) • dissipator (jumpUp d j) ρ) a b =
        -((1 / 2 : ℂ) *
          (((if a.val = j.val + 1 then Γm j else 0) + (if b.val = j.val + 1 then Γm j else 0) +
            (if a.val = j.val then Γp j else 0) + (if b.val = j.val then Γp j else 0) : ℝ) : ℂ)) *
          ρ a b := by
    intro j
    have hjd : (jumpDown d j * ρ * (jumpDown d j)ᴴ) a b = 0 := by
      rw [jumpDown_mul_conjTranspose_apply]
      have hnot : ¬ (a.val = j.val ∧ b.val = j.val) := by
        rintro ⟨ha, hb⟩; exact hab (Fin.ext (by omega))
      simp [hnot]
    have hju : (jumpUp d j * ρ * (jumpUp d j)ᴴ) a b = 0 := by
      rw [jumpUp_mul_conjTranspose_apply]
      have hnot : ¬ (a.val = j.val + 1 ∧ b.val = j.val + 1) := by
        rintro ⟨ha, hb⟩; exact hab (Fin.ext (by omega))
      simp [hnot]
    have hm1 : ((jumpDown d j)ᴴ * jumpDown d j * ρ) a b =
        if a.val = j.val + 1 then ρ a b else 0 := by
      rw [jumpDown_conjTranspose_mul_self, single_diag_mul_apply]
      simp [Fin.ext_iff]
    have hm2 : (ρ * (jumpDown d j)ᴴ * jumpDown d j) a b =
        if b.val = j.val + 1 then ρ a b else 0 := by
      rw [Matrix.mul_assoc, jumpDown_conjTranspose_mul_self, mul_single_diag_apply]
      simp [Fin.ext_iff]
    have hp1 : ((jumpUp d j)ᴴ * jumpUp d j * ρ) a b =
        if a.val = j.val then ρ a b else 0 := by
      rw [jumpUp_conjTranspose_mul_self, single_diag_mul_apply]
      simp [Fin.ext_iff]
    have hp2 : (ρ * (jumpUp d j)ᴴ * jumpUp d j) a b =
        if b.val = j.val then ρ a b else 0 := by
      rw [Matrix.mul_assoc, jumpUp_conjTranspose_mul_self, mul_single_diag_apply]
      simp [Fin.ext_iff]
    simp only [Matrix.add_apply, Matrix.smul_apply, dissipator, Matrix.sub_apply, hjd, hju,
      hm1, hm2, hp1, hp2, smul_eq_mul, zero_sub]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp_rw [← Finset.sum_mul, Finset.mul_sum, Finset.sum_neg_distrib]

/-- Diagonal entry of the ladder Lindbladian: telescoping net probability current
`J(a) - J(a - 1)` where `J(j) = Γ_j^- ρ_{j+1,j+1} - Γ_j^+ ρ_{j,j}`. -/
private lemma lindbladian_diag_apply {d : ℕ} (Γm Γp : Fin (d - 1) → ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (a : Fin d) :
    lindbladian Γm Γp ρ a a =
      ∑ j : Fin (d - 1),
        (((if a.val = j.val then (1 : ℂ) else 0) - (if a.val = j.val + 1 then (1 : ℂ) else 0)) *
          ((Γm j : ℂ) * ρ ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ -
            (Γp j : ℂ) * ρ ⟨j.val, by omega⟩ ⟨j.val, by omega⟩)) := by
  rw [lindbladian, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjd := jumpDown_mul_conjTranspose_apply d j ρ a a
  have hju := jumpUp_mul_conjTranspose_apply d j ρ a a
  have hm1 : ((jumpDown d j)ᴴ * jumpDown d j * ρ) a a =
      if a.val = j.val + 1 then ρ ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ else 0 := by
    rw [jumpDown_conjTranspose_mul_self, single_diag_mul_apply]
    by_cases ha : a = ⟨j.val + 1, by omega⟩
    · subst ha; simp
    · have hav : a.val ≠ j.val + 1 := fun h ↦ ha (Fin.ext h)
      simp [ha, hav]
  have hm2 : (ρ * (jumpDown d j)ᴴ * jumpDown d j) a a =
      if a.val = j.val + 1 then ρ ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ else 0 := by
    rw [Matrix.mul_assoc, jumpDown_conjTranspose_mul_self, mul_single_diag_apply]
    by_cases ha : a = ⟨j.val + 1, by omega⟩
    · subst ha; simp
    · have hav : a.val ≠ j.val + 1 := fun h ↦ ha (Fin.ext h)
      simp [ha, hav]
  have hp1 : ((jumpUp d j)ᴴ * jumpUp d j * ρ) a a =
      if a.val = j.val then ρ ⟨j.val, by omega⟩ ⟨j.val, by omega⟩ else 0 := by
    rw [jumpUp_conjTranspose_mul_self, single_diag_mul_apply]
    by_cases ha : a = ⟨j.val, by omega⟩
    · subst ha; simp
    · have hav : a.val ≠ j.val := fun h ↦ ha (Fin.ext h)
      simp [ha, hav]
  have hp2 : (ρ * (jumpUp d j)ᴴ * jumpUp d j) a a =
      if a.val = j.val then ρ ⟨j.val, by omega⟩ ⟨j.val, by omega⟩ else 0 := by
    rw [Matrix.mul_assoc, jumpUp_conjTranspose_mul_self, mul_single_diag_apply]
    by_cases ha : a = ⟨j.val, by omega⟩
    · subst ha; simp
    · have hav : a.val ≠ j.val := fun h ↦ ha (Fin.ext h)
      simp [ha, hav]
  simp only [Matrix.add_apply, Matrix.smul_apply, dissipator, Matrix.sub_apply, hjd, hju,
    hm1, hm2, hp1, hp2, smul_eq_mul, and_self]
  by_cases h1 : a.val = j.val
  · have hjne : j.val ≠ j.val + 1 := by omega
    simp only [h1, hjne, ↓reduceIte]
    ring
  · by_cases h2 : a.val = j.val + 1
    · have hjne : j.val + 1 ≠ j.val := by omega
      simp only [h2, hjne, ↓reduceIte]
      ring
    · simp [h1, h2]

/-- Under detailed balance `Γ_j^+ = Γ_j^- exp(-β (E_{j+1} - E_j))`, the Gibbs state `ρ_β` is a
fixed point of the Lindbladian: `ℒ(ρ_β) = 0` (Sec. 3.1, lines 689–695). -/
theorem lindbladian_gibbsDensity_eq_zero {d : ℕ} (E : Fin d → ℝ) (β : ℝ)
    (Γm Γp : Fin (d - 1) → ℝ)
    (hdb : ∀ j : Fin (d - 1),
      Γp j = Γm j * Real.exp (-β * (E ⟨j.val + 1, by omega⟩ - E ⟨j.val, by omega⟩))) :
    lindbladian Γm Γp (gibbsDensity E β) = 0 := by
  ext a b
  simp only [Matrix.zero_apply]
  by_cases hab : a = b
  · subst hab
    rw [lindbladian_diag_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hcur :
        (Γm j : ℂ) * gibbsDensity E β ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ -
          (Γp j : ℂ) * gibbsDensity E β ⟨j.val, by omega⟩ ⟨j.val, by omega⟩ = 0 := by
      simp only [gibbsDensity_apply, ↓reduceIte, hdb j]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_eq_zero]
      have hexp :
          Real.exp (-β * (E ⟨j.val + 1, by omega⟩ - E ⟨j.val, by omega⟩)) *
            Real.exp (-β * E ⟨j.val, by omega⟩) =
          Real.exp (-β * E ⟨j.val + 1, by omega⟩) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Γm j * (Real.exp (-β * E ⟨j.val + 1, by omega⟩) / gibbsPartition E β) -
            Γm j * Real.exp (-β * (E ⟨j.val + 1, by omega⟩ - E ⟨j.val, by omega⟩)) *
              (Real.exp (-β * E ⟨j.val, by omega⟩) / gibbsPartition E β)
            = Γm j * (Real.exp (-β * E ⟨j.val + 1, by omega⟩) -
                Real.exp (-β * (E ⟨j.val + 1, by omega⟩ - E ⟨j.val, by omega⟩)) *
                  Real.exp (-β * E ⟨j.val, by omega⟩)) / gibbsPartition E β := by ring
        _ = 0 := by rw [hexp, sub_self, mul_zero, zero_div]
    rw [hcur, mul_zero]
  · rw [lindbladian_offdiag_apply _ _ _ hab, gibbsDensity_apply]
    simp [hab]

/-- Uniqueness of the Gibbs fixed point under detailed balance (Sec. 3.1, lines 689–695):
for positive lowering rates `Γ_j^- > 0` satisfying detailed balance
`Γ_j^+ / Γ_j^- = exp(-β (E_{j+1} - E_j))`, a trace-1 matrix `ρ` (in particular any density matrix)
satisfies `ℒ(ρ) = 0` if and only if `ρ = ρ_β`. -/
theorem lindbladian_eq_zero_iff_eq_gibbsDensity {d : ℕ} [NeZero d] (E : Fin d → ℝ) (β : ℝ)
    (Γm Γp : Fin (d - 1) → ℝ)
    (hΓpos : ∀ j : Fin (d - 1), 0 < Γm j)
    (hdb : ∀ j : Fin (d - 1),
      Γp j = Γm j * Real.exp (-β * (E ⟨j.val + 1, by omega⟩ - E ⟨j.val, by omega⟩)))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (htr : ρ.trace = 1) :
    lindbladian Γm Γp ρ = 0 ↔ ρ = gibbsDensity E β := by
  constructor
  · intro hL
    have hΓp_pos : ∀ j : Fin (d - 1), 0 < Γp j := fun j ↦ by
      rw [hdb j]
      exact mul_pos (hΓpos j) (Real.exp_pos _)
    -- Step 1: all off-diagonal entries vanish.
    have hoff : ∀ a b : Fin d, a ≠ b → ρ a b = 0 := by
      intro a b hab
      have h0 : lindbladian Γm Γp ρ a b = 0 := congrArg (fun M ↦ M a b) hL
      rw [lindbladian_offdiag_apply _ _ _ hab] at h0
      have hd_gt : 2 ≤ d := by
        have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        omega
      have hrate_pos : 0 < ∑ j : Fin (d - 1),
          ((if a.val = j.val + 1 then Γm j else 0) + (if b.val = j.val + 1 then Γm j else 0) +
            (if a.val = j.val then Γp j else 0) + (if b.val = j.val then Γp j else 0)) := by
        refine Finset.sum_pos' (fun j _ ↦ ?_) ?_
        · have h1 := (hΓpos j).le
          have h2 := (hΓp_pos j).le
          split_ifs <;> linarith
        · by_cases ha0 : a.val = 0
          · refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
            have h1 := (hΓpos ⟨0, by omega⟩).le
            have h2 := hΓp_pos ⟨0, by omega⟩
            simp only [ha0, ↓reduceIte]
            split_ifs <;> linarith
          · refine ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            have h1 := hΓpos ⟨a.val - 1, by omega⟩
            have h2 := (hΓp_pos ⟨a.val - 1, by omega⟩).le
            dsimp only
            split_ifs <;> first | linarith | omega
      have hcoeff_ne : -((1 / 2 : ℂ) *
          ((∑ j : Fin (d - 1),
            ((if a.val = j.val + 1 then Γm j else 0) + (if b.val = j.val + 1 then Γm j else 0) +
              (if a.val = j.val then Γp j else 0) +
              (if b.val = j.val then Γp j else 0) : ℝ) : ℂ))) ≠ 0 := by
        rw [neg_ne_zero]
        refine mul_ne_zero (by norm_num) ?_
        rw [← Complex.ofReal_sum]
        exact Complex.ofReal_ne_zero.mpr hrate_pos.ne'
      exact (mul_eq_zero.mp h0).resolve_left hcoeff_ne
    -- Step 2: by induction on `k`, the net current `J_k = 0` at every bond.
    let Jcur : Fin (d - 1) → ℂ := fun j ↦
      (Γm j : ℂ) * ρ ⟨j.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ -
        (Γp j : ℂ) * ρ ⟨j.val, by omega⟩ ⟨j.val, by omega⟩
    have hJzero : ∀ k : ℕ, (hk : k < d - 1) → Jcur ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : lindbladian Γm Γp ρ ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 :=
          congrArg (fun M ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) hL
        rw [lindbladian_diag_apply] at h0
        have hsum0 :
            (∑ j : Fin (d - 1),
              (((if (0 : ℕ) = j.val then (1 : ℂ) else 0) -
                  (if (0 : ℕ) = j.val + 1 then (1 : ℂ) else 0)) * Jcur j)) =
            Jcur ⟨0, hk⟩ := by
          have hpt : ∀ j : Fin (d - 1),
              (((if (0 : ℕ) = j.val then (1 : ℂ) else 0) -
                  (if (0 : ℕ) = j.val + 1 then (1 : ℂ) else 0)) * Jcur j) =
                if j = ⟨0, hk⟩ then Jcur ⟨0, hk⟩ else 0 := by
            intro j
            by_cases hj : j = ⟨0, hk⟩
            · subst hj; simp
            · have hjv : (0 : ℕ) ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
              simp [hj, hjv]
          rw [Finset.sum_congr rfl fun j _ ↦ hpt j]
          simp
        exact hsum0.symm.trans h0
      | succ m ih =>
        intro hk
        have hm_prev : m < d - 1 := by omega
        have hprev : Jcur ⟨m, hm_prev⟩ = 0 := ih hm_prev
        have h0 : lindbladian Γm Γp ρ ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ = 0 :=
          congrArg (fun M ↦ M ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩) hL
        rw [lindbladian_diag_apply] at h0
        have hsum_m :
            (∑ j : Fin (d - 1),
              (((if m + 1 = j.val then (1 : ℂ) else 0) -
                  (if m + 1 = j.val + 1 then (1 : ℂ) else 0)) * Jcur j)) =
            Jcur ⟨m + 1, hk⟩ - Jcur ⟨m, hm_prev⟩ := by
          have hpt : ∀ j : Fin (d - 1),
              (((if m + 1 = j.val then (1 : ℂ) else 0) -
                  (if m + 1 = j.val + 1 then (1 : ℂ) else 0)) * Jcur j) =
                (if j = ⟨m + 1, hk⟩ then Jcur ⟨m + 1, hk⟩ else 0) -
                  (if j = ⟨m, hm_prev⟩ then Jcur ⟨m, hm_prev⟩ else 0) := by
            intro j
            by_cases h1 : j = ⟨m + 1, hk⟩
            · subst h1
              have hne : (⟨m + 1, hk⟩ : Fin (d - 1)) ≠ ⟨m, hm_prev⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp [hne]
            · by_cases h2 : j = ⟨m, hm_prev⟩
              · subst h2; simp [h1]
              · have hv1 : m + 1 ≠ j.val := fun h ↦ h1 (Fin.ext h.symm)
                have hv2 : m ≠ j.val := fun h ↦ h2 (Fin.ext h.symm)
                simp [h1, h2, hv1, hv2]
          rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_sub_distrib]
          simp
        rw [hsum_m, hprev, sub_zero] at h0
        exact h0
    -- Step 3: diagonal Boltzmann ratio `ρ k k = exp(-β (E k - E 0)) * ρ 0 0`.
    have hdiag : ∀ k : ℕ, (hk : k < d) →
        ρ ⟨k, hk⟩ ⟨k, hk⟩ =
          ((Real.exp (-β * (E ⟨k, hk⟩ - E 0)) : ℝ) : ℂ) * ρ 0 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hz : (⟨0, hk⟩ : Fin d) = 0 := Fin.ext rfl
        rw [hz]
        simp
      | succ m ih =>
        intro hk
        have hm : m < d := by omega
        have hm' : m < d - 1 := by omega
        have hstep := hJzero m hm'
        dsimp [Jcur] at hstep
        have hΓne : (Γm ⟨m, hm'⟩ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΓpos ⟨m, hm'⟩).ne'
        have hrel : ρ ⟨m + 1, hk⟩ ⟨m + 1, hk⟩ =
            ((Real.exp (-β * (E ⟨m + 1, hk⟩ - E ⟨m, hm⟩)) : ℝ) : ℂ) *
              ρ ⟨m, hm⟩ ⟨m, hm⟩ := by
          have heq : (Γm ⟨m, hm'⟩ : ℂ) * ρ ⟨m + 1, hk⟩ ⟨m + 1, hk⟩ =
              (Γm ⟨m, hm'⟩ : ℂ) *
                (((Real.exp (-β * (E ⟨m + 1, hk⟩ - E ⟨m, hm⟩)) : ℝ) : ℂ) *
                  ρ ⟨m, hm⟩ ⟨m, hm⟩) := by
            have hdbm := hdb ⟨m, hm'⟩
            have h0' : (Γm ⟨m, hm'⟩ : ℂ) * ρ ⟨m + 1, hk⟩ ⟨m + 1, hk⟩ =
                (Γp ⟨m, hm'⟩ : ℂ) * ρ ⟨m, hm⟩ ⟨m, hm⟩ := sub_eq_zero.mp hstep
            rw [h0', hdbm]
            push_cast
            ring
          exact mul_left_cancel₀ hΓne heq
        rw [hrel, ih hm, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 3
        ring
    -- Step 4: normalize using `ρ.trace = 1`.
    have hρ0 : ρ 0 0 = ((Real.exp (-β * E 0) / gibbsPartition E β : ℝ) : ℂ) := by
      have htr' : ∑ k : Fin d, ρ k k = 1 := htr
      have hsum :
          (∑ k : Fin d, ρ k k) =
            ((gibbsPartition E β / Real.exp (-β * E 0) : ℝ) : ℂ) * ρ 0 0 := by
        have hpt : ∀ k : Fin d, ρ k k =
            ((Real.exp (-β * E k) / Real.exp (-β * E 0) : ℝ) : ℂ) * ρ 0 0 := by
          intro k
          rw [hdiag k.val k.isLt]
          congr 2
          rw [← Real.exp_sub]
          congr 1
          ring
        rw [Finset.sum_congr rfl fun k _ ↦ hpt k, ← Finset.sum_mul, ← Complex.ofReal_sum,
          ← Finset.sum_div]
        rfl
      rw [hsum] at htr'
      have hZ : (gibbsPartition E β : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (gibbsPartition_pos E β).ne'
      have he0 : (Real.exp (-β * E 0) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      rw [Complex.ofReal_div] at htr' ⊢
      have hmul := congrArg (fun z : ℂ ↦ (Real.exp (-β * E 0) : ℂ) / (gibbsPartition E β : ℂ) * z)
        htr'
      simp only [mul_one] at hmul
      rw [← mul_assoc] at hmul
      have hcancel : (Real.exp (-β * E 0) : ℂ) / (gibbsPartition E β : ℂ) *
          ((gibbsPartition E β : ℂ) / (Real.exp (-β * E 0) : ℂ)) = 1 := by
        field_simp [hZ, he0]
      rw [hcancel, one_mul] at hmul
      exact hmul
    ext a b
    rw [gibbsDensity_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [hdiag a.val a.isLt, hρ0, ← Complex.ofReal_mul]
      congr 1
      rw [mul_div_assoc', ← Real.exp_add]
      congr 2
      ring
    · simp only [hab, ↓reduceIte]
      exact hoff a b hab
  · rintro rfl
    exact lindbladian_gibbsDensity_eq_zero E β Γm Γp hdb

/-- Diagonal total-rate matrix `D = ∑_{j=0}^{d-1} (Γ_j^- + Γ_{j+1}^+) |j⟩⟨j|` appearing in the
short-time Kraus operator `K_0(t) = I - (t / 2) D` (Sec. 3.1, line 704). -/
noncomputable def lindbladDecayDiag {d : ℕ} (Γm Γp : Fin (d - 1) → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ j : Fin (d - 1),
    ((Γm j : ℂ) • ((jumpDown d j)ᴴ * jumpDown d j) +
      (Γp j : ℂ) • ((jumpUp d j)ᴴ * jumpUp d j))

/-- Short-time Kraus channel `K_0 ρ K_0† + ∑_j (K_j^- ρ (K_j^-)† + K_j^+ ρ (K_j^+)†)`
approximating `exp(t ℒ)` (Sec. 3.1, lines 702–709). -/
noncomputable def shortTimeKrausChannel {d : ℕ} (Γm Γp : Fin (d - 1) → ℝ) (t : ℝ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  let K₀ := (1 : Matrix (Fin d) (Fin d) ℂ) - ((t / 2 : ℝ) : ℂ) • lindbladDecayDiag Γm Γp
  K₀ * ρ * K₀ᴴ +
    ∑ j : Fin (d - 1),
      (((Real.sqrt (Γm j * t) : ℂ) • jumpDown d j) * ρ *
          ((Real.sqrt (Γm j * t) : ℂ) • jumpDown d j)ᴴ +
        ((Real.sqrt (Γp j * t) : ℂ) • jumpUp d j) * ρ *
          ((Real.sqrt (Γp j * t) : ℂ) • jumpUp d j)ᴴ)

/-- Exact second-order expansion of `shortTimeKrausChannel` (Sec. 3.1, lines 699–709):
for `t ≥ 0` and nonnegative transition rates,
`shortTimeKrausChannel(t)(ρ) = ρ + t ℒ(ρ) + (t² / 4) D ρ D`. -/
theorem shortTimeKrausChannel_eq {d : ℕ} (Γm Γp : Fin (d - 1) → ℝ)
    (hΓm : ∀ j, 0 ≤ Γm j) (hΓp : ∀ j, 0 ≤ Γp j) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    shortTimeKrausChannel Γm Γp t ρ =
      ρ + (t : ℂ) • lindbladian Γm Γp ρ +
        (((t ^ 2 / 4 : ℝ) : ℂ) • (lindbladDecayDiag Γm Γp * ρ * lindbladDecayDiag Γm Γp)) := by
  have hD_herm : (lindbladDecayDiag Γm Γp).IsHermitian := by
    rw [lindbladDecayDiag, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      (Matrix.isHermitian_conjTranspose_mul_self (jumpDown d j)).eq,
      (Matrix.isHermitian_conjTranspose_mul_self (jumpUp d j)).eq]
  have hK0 :
      ((1 : Matrix (Fin d) (Fin d) ℂ) - ((t / 2 : ℝ) : ℂ) • lindbladDecayDiag Γm Γp) * ρ *
          ((1 : Matrix (Fin d) (Fin d) ℂ) - ((t / 2 : ℝ) : ℂ) • lindbladDecayDiag Γm Γp)ᴴ =
      ρ - ((t / 2 : ℝ) : ℂ) • (lindbladDecayDiag Γm Γp * ρ + ρ * lindbladDecayDiag Γm Γp) +
        (((t ^ 2 / 4 : ℝ) : ℂ) • (lindbladDecayDiag Γm Γp * ρ * lindbladDecayDiag Γm Γp)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hD_herm.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul, smul_add]
    have ht2 : ((t / 2 : ℝ) : ℂ) * ((t / 2 : ℝ) : ℂ) = ((t ^ 2 / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [ht2]
    abel
  have hsum_jumps :
      (∑ j : Fin (d - 1),
        (((Real.sqrt (Γm j * t) : ℂ) • jumpDown d j) * ρ *
            ((Real.sqrt (Γm j * t) : ℂ) • jumpDown d j)ᴴ +
          ((Real.sqrt (Γp j * t) : ℂ) • jumpUp d j) * ρ *
            ((Real.sqrt (Γp j * t) : ℂ) • jumpUp d j)ᴴ)) =
      (t : ℂ) • ∑ j : Fin (d - 1),
        ((Γm j : ℂ) • (jumpDown d j * ρ * (jumpDown d j)ᴴ) +
          (Γp j : ℂ) • (jumpUp d j * ρ * (jumpUp d j)ᴴ)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    have hsm : (Real.sqrt (Γm j * t) : ℂ) * (Real.sqrt (Γm j * t) : ℂ) = (t : ℂ) * (Γm j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hΓm j) ht)]
      push_cast; ring
    have hsp : (Real.sqrt (Γp j * t) : ℂ) * (Real.sqrt (Γp j * t) : ℂ) = (t : ℂ) * (Γp j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hΓp j) ht)]
      push_cast; ring
    rw [hsm, hsp]
  have hlind :
      (t : ℂ) • lindbladian Γm Γp ρ =
        (t : ℂ) • (∑ j : Fin (d - 1),
          ((Γm j : ℂ) • (jumpDown d j * ρ * (jumpDown d j)ᴴ) +
            (Γp j : ℂ) • (jumpUp d j * ρ * (jumpUp d j)ᴴ))) -
          ((t / 2 : ℝ) : ℂ) • (lindbladDecayDiag Γm Γp * ρ + ρ * lindbladDecayDiag Γm Γp) := by
    rw [lindbladian, lindbladDecayDiag, Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib,
      Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dissipator, smul_add, smul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have hc1 : ((t / 2 : ℝ) : ℂ) * (Γm j : ℂ) = (t : ℂ) * ((Γm j : ℂ) * (1 / 2 : ℂ)) := by
      push_cast; ring
    have hc2 : ((t / 2 : ℝ) : ℂ) * (Γp j : ℂ) = (t : ℂ) * ((Γp j : ℂ) * (1 / 2 : ℂ)) := by
      push_cast; ring
    rw [hc1, hc2]
    abel
  rw [shortTimeKrausChannel, hK0, hsum_jumps, hlind]
  abel

/-- Unconditional non-degenerate intended-domain witness for Section 3.1 on a qutrit (`d = 3`):
verifies CPTP, non-unitality, ground-state fixed point for `ampDampChannel`, and the unique
strictly-decreasing Gibbs fixed point for the detailed-balance thermal Lindbladian. -/
theorem amplitudeDamping_qutrit_witness :
    let E : Fin 3 → ℝ := fun j ↦ (j.val : ℝ)
    let β : ℝ := 1
    let Γm : Fin 2 → ℝ := fun _ ↦ 1
    let Γp : Fin 2 → ℝ := fun _ ↦ Real.exp (-1)
    IsDensityMatrix (ampDampChannel 3 (1 / 2) (pureState (ket (2 : Fin 3)))) ∧
    ampDampChannel 3 (1 / 2) 1 ≠ 1 ∧
    IsDensityMatrix (gibbsDensity E β) ∧
    lindbladian Γm Γp (gibbsDensity E β) = 0 ∧
    (gibbsDensity E β 2 2).re < (gibbsDensity E β 1 1).re ∧
    (gibbsDensity E β 1 1).re < (gibbsDensity E β 0 0).re := by
  dsimp only
  have hE : StrictMono (fun j : Fin 3 ↦ (j.val : ℝ)) := fun _ _ hab ↦ Nat.cast_lt.mpr hab
  have hanti := gibbsDensity_diag_strictAnti (d := 3) hE (β := 1) zero_lt_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isDensityMatrix_ampDampChannel 3 (by norm_num) (by norm_num)
      (isDensityMatrix_pureState (norm_ket (2 : Fin 3)))
  · exact ampDampChannel_nonunital (by norm_num) (by norm_num) (by norm_num)
  · exact isDensityMatrix_gibbsDensity _ _
  · refine lindbladian_gibbsDensity_eq_zero _ _ _ _ fun j ↦ ?_
    fin_cases j <;> norm_num
  · exact hanti (by decide : (1 : Fin 3) < 2)
  · exact hanti (by decide : (0 : Fin 3) < 1)

end Papers.arxiv_2606_28234
