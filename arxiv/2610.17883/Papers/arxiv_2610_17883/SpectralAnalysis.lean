module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Kwaśnicki, Marcin Napiórkowski,
   Sören Petrat, Michał Pietruszka, "Dynamics of low energy wave packets in the one-dimensional
   quantum Heisenberg ferromagnet", arXiv:2610.17883 (v1), https://arxiv.org/abs/2610.17883.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2610_17883.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Analysis of the Effective Relative Hamiltonian `h_δ`

This module formalizes Section 3 (Definition 3.1, Theorem 3.2, and Propositions 3.3–3.5) of
`arXiv:2610.17883v1`.

## Main declarations

- `Papers.arxiv_2610_17883.deltaParam`, `hDeltaDiag`, `hDeltaMat`, `hDeltaOp`, `hDeltaCLM`:
  coupling parameter $\delta = \cos(\pi K / L)$ and tridiagonal relative one-body Hamiltonian
  $h_\delta$ (`\eqref{eq:h_definition}`), together with the trivial $\delta = 0$ remark and the
  erratum counterexample for $|K| < L$ versus $2 |K| < L$.
- `Papers.arxiv_2610_17883.hDeltaBeta0`, `hDeltaBeta1`, `hDeltaAlpha`, `hDeltaEigVal`,
  `hDeltaEigVec`, `hDeltaEigVecNorm`, `hDeltaEigBasis`, `thm_spectral_decomposition`:
  exact spectral decomposition of $h_\delta$ (Theorem 3.2), including strict monotonicity and
  simplicity of the $L - 1$ eigenvalues, identification with `eigenvaluesInc`, orthonormal
  eigenbasis, and reflection parity `hDeltaEigVec_rev`.
- `Papers.arxiv_2610_17883.prop_3_8_a_regular`, `prop_3_8_a_uniform`:
  $\ell^\infty$ bounds on the normalized eigenvectors (Proposition 3.3).
- `Papers.arxiv_2610_17883.prop_3_8_b`:
  boundary-site bound at $X = 1$ (Proposition 3.4).
- `Papers.arxiv_2610_17883.approxEigVal`, `approxEigValDeriv`,
  `prop_hdelta_eigenvalues_comparison`, `prop_hdelta_eigenvalues_comparison_div`:
  comparison of exact eigenvalues with $E_n = 2 - 2\delta\cos(n\pi/(L-1))$ (Proposition 3.5).

## Source correspondence

- `Spin_waves_dynamics_12102026_v3_MK_SP_MN.tex`:
  Section 3, lines 582–844 (Definition 3.1, Theorem 3.2 `thm:spectral_decomposition`,
  Proposition 3.3 `prop:3:8:a`, Proposition 3.4 `prop:3:8:b`, and Proposition 3.5
  `prop:hdeltaeigenvaluescomparison`).

## Formalization Notes

- Definition 3.1 states `|K| < L` implies `δ = cos(π K / L) ∈ (0, 1]`, which fails whenever
  `L ≤ 2 |K| < 2 L` (witnessed by `deltaParam_four_two` and `deltaParam_four_three_neg`).
  The sharp positivity condition is `2 * |K| < L` (`deltaParam_pos_of_two_mul_abs_lt`).
-/

public section

namespace Papers.arxiv_2610_17883

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Definition 3.1: Coupling Parameter and Effective Hamiltonian `h_δ` -/

section DefHDelta

/-- Coupling parameter `δ = cos(π K / L)` from Definition 3.1. -/
noncomputable def deltaParam (L : ℕ) (K : ℤ) : ℝ := Real.cos (Real.pi * (K : ℝ) / (L : ℝ))
theorem deltaParam_def (L : ℕ) (K : ℤ) :
    deltaParam L K = Real.cos (Real.pi * (K : ℝ) / (L : ℝ)) := by rfl
theorem deltaParam_le_one (L : ℕ) (K : ℤ) : deltaParam L K ≤ 1 := by
  rw [deltaParam_def]; exact Real.cos_le_one _
theorem deltaParam_zero (L : ℕ) : deltaParam L 0 = 1 := by simp [deltaParam_def]
theorem deltaParam_neg (L : ℕ) (K : ℤ) : deltaParam L (-K) = deltaParam L K := by
  simp [deltaParam_def, neg_div, Real.cos_neg]

/-- Corrected positivity condition for Definition 3.1: `2 * |K| < L` ensures `0 < cos(π K / L)`. -/
theorem deltaParam_pos_of_two_mul_abs_lt {L : ℕ} {K : ℤ} (hL : 0 < L)
    (hK : 2 * |K| < (L : ℤ)) : 0 < deltaParam L K := by
  rw [deltaParam_def]
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hKreal : 2 * |(K : ℝ)| < (L : ℝ) := by simpa [Int.cast_abs] using Int.cast_lt (R := ℝ).mpr hK
  have habs : |Real.pi * (K : ℝ) / (L : ℝ)| < Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hLpos, div_lt_iff₀ hLpos]
    nlinarith [Real.pi_pos]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp habs)

/-- Erratum witness for Definition 3.1: `L = 4, K = 2` satisfies `|K| < L` yet `δ = 0`. -/
theorem deltaParam_four_two : deltaParam 4 2 = 0 := by
  rw [deltaParam_def, show Real.pi * ((2 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring,
    Real.cos_pi_div_two]

/-- Erratum witness for Definition 3.1: `L = 4, K = 3` satisfies `|K| < L` yet `δ < 0`. -/
theorem deltaParam_four_three_neg : deltaParam 4 3 < 0 := by
  rw [deltaParam_def,
    show Real.pi * ((3 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi - Real.pi / 4 by norm_num; ring,
    Real.cos_pi_sub, Real.cos_pi_div_four]
  linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]

/-- Definition 3.1 counterexample: `4 ≤ L` and `|K| < L` do not imply `0 < deltaParam L K`. -/
theorem def3_1_erratum_counterexample :
    ∃ (L : ℕ) (K : ℤ), 4 ≤ L ∧ |K| < (L : ℤ) ∧ ¬ (0 < deltaParam L K) :=
  ⟨4, 2, le_rfl, by decide, by rw [deltaParam_four_two]; exact lt_irrefl 0⟩

/-- Diagonal entries `(1, 2, ..., 2, 1)` of `h_δ` on `Fin (L - 1)`. -/
def hDeltaDiag (L : ℕ) (i : Fin (L - 1)) : ℝ := if i.1 = 0 ∨ i.1 + 1 = L - 1 then 1 else 2
theorem hDeltaDiag_def (L : ℕ) (i : Fin (L - 1)) :
    hDeltaDiag L i = if i.1 = 0 ∨ i.1 + 1 = L - 1 then 1 else 2 := by rfl

/-- Relative one-body Hamiltonian `h_δ` (`\eqref{eq:h_definition}`) as a real symmetric
tridiagonal matrix on `Fin (L - 1)`, where `i : Fin (L - 1)` represents `X = i.1 + 1`. -/
noncomputable def hDeltaMat (L : ℕ) (δ : ℝ) : Matrix (Fin (L - 1)) (Fin (L - 1)) ℝ :=
  Matrix.symTridiag (L - 1) (hDeltaDiag L) (fun _ ↦ -δ)
theorem hDeltaMat_def (L : ℕ) (δ : ℝ) :
    hDeltaMat L δ = Matrix.symTridiag (L - 1) (hDeltaDiag L) (fun _ ↦ -δ) := by rfl
theorem isSymm_hDeltaMat (L : ℕ) (δ : ℝ) : (hDeltaMat L δ).IsSymm := by
  rw [hDeltaMat_def]; exact Matrix.isSymm_symTridiag (L - 1) (hDeltaDiag L) (fun _ ↦ -δ)
theorem isHermitian_hDeltaMat (L : ℕ) (δ : ℝ) : (hDeltaMat L δ).IsHermitian := by
  rw [hDeltaMat_def]; exact Matrix.isHermitian_symTridiag (L - 1) (hDeltaDiag L) (fun _ ↦ -δ)

/-- Action of `hDeltaMat L δ` on `f : Fin (L - 1) → ℝ`, matching `\eqref{eq:h_definition}`. -/
theorem hDeltaMat_mulVec_apply {L : ℕ} (hL : 3 ≤ L) (δ : ℝ) (f : Fin (L - 1) → ℝ)
    (i : Fin (L - 1)) :
    (hDeltaMat L δ *ᵥ f) i =
      if h0 : i.1 = 0 then f i - δ * f ⟨1, by omega⟩
      else if hlast : i.1 + 1 = L - 1 then f i - δ * f ⟨i.1 - 1, by omega⟩
      else 2 * f i - δ * f ⟨i.1 - 1, by omega⟩ - δ * f ⟨i.1 + 1, by omega⟩ := by
  change ∑ j : Fin (L - 1), hDeltaMat L δ i j * f j = _
  have hdiag : hDeltaMat L δ i i = hDeltaDiag L i := by
    rw [hDeltaMat_def, Matrix.symTridiag_apply_self]
  have hpred : ∀ (hpos : 0 < i.1), hDeltaMat L δ i ⟨i.1 - 1, by omega⟩ = -δ := fun hpos ↦ by
    have hi' : (⟨i.1 - 1 + 1, by omega⟩ : Fin (L - 1)) = i := Fin.ext (by dsimp; omega)
    simpa [hi', hDeltaMat_def] using
      Matrix.symTridiag_pred (hDeltaDiag L) (fun _ : Fin (L - 1 - 1) ↦ -δ) ⟨i.1 - 1, by omega⟩
  have hsucc : ∀ (hlt : i.1 + 1 < L - 1), hDeltaMat L δ i ⟨i.1 + 1, hlt⟩ = -δ := fun hlt ↦ by
    simpa [hDeltaMat_def] using
      Matrix.symTridiag_succ (hDeltaDiag L) (fun _ : Fin (L - 1 - 1) ↦ -δ) ⟨i.1, by omega⟩
  split_ifs with h0 hlast
  · let j1 : Fin (L - 1) := ⟨1, by omega⟩
    rw [Finset.sum_eq_add i j1 (Fin.ne_of_val_ne (by dsimp [j1]; omega)) (fun k _ hk ↦ by
      have h1 : i.1 + 1 ≠ k.1 := fun h ↦ hk.2 (Fin.ext (by dsimp [j1]; omega))
      rw [hDeltaMat_def, Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ (Ne.symm hk.1) h1 (by omega),
        zero_mul]) (by simp) (by simp)]
    have ho : hDeltaMat L δ i j1 = -δ := by
      rw [show j1 = ⟨i.1 + 1, by omega⟩ from Fin.ext (by dsimp [j1]; omega)]; exact hsucc (by omega)
    rw [hdiag, hDeltaDiag_def, ho]; simp [h0]; ring
  · let jp : Fin (L - 1) := ⟨i.1 - 1, by omega⟩
    rw [Finset.sum_eq_add i jp (Fin.ne_of_val_ne (by dsimp [jp]; omega)) (fun k _ hk ↦ by
      have h2 : k.1 + 1 ≠ i.1 := fun h ↦ hk.2 (Fin.ext (by dsimp [jp]; omega))
      rw [hDeltaMat_def, Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ (Ne.symm hk.1) (by omega) h2,
        zero_mul]) (by simp) (by simp)]
    rw [hdiag, hDeltaDiag_def, hpred (by omega)]; simp [hlast]; ring
  · let jp : Fin (L - 1) := ⟨i.1 - 1, by omega⟩
    let jn : Fin (L - 1) := ⟨i.1 + 1, by omega⟩
    have hsub := Finset.subset_univ ({i, jp, jn} : Finset (Fin (L - 1)))
    rw [← Finset.sum_subset hsub (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have h1 : i.1 + 1 ≠ k.1 := fun h ↦ hk.2.2 (Fin.ext (by dsimp [jn]; omega))
      have h2 : k.1 + 1 ≠ i.1 := fun h ↦ hk.2.1 (Fin.ext (by dsimp [jp]; omega))
      rw [hDeltaMat_def, Matrix.symTridiag_eq_zero_of_dist_gt_one _ _ (Ne.symm hk.1) h1 h2,
        zero_mul])]
    rw [Finset.sum_insert (by simp [Fin.ne_of_val_ne (i := i) (j := jp) (by dsimp [jp]; omega),
          Fin.ne_of_val_ne (i := i) (j := jn) (by dsimp [jn]; omega)]),
      Finset.sum_insert (by simp [Fin.ne_of_val_ne (i := jp) (j := jn) (by dsimp [jp, jn]; omega)]),
      Finset.sum_singleton, hdiag, hDeltaDiag_def, hpred (by omega), hsucc (by omega)]
    simp [h0, hlast]; ring

/-- Real Euclidean continuous linear operator `h_δ` on `EuclideanSpace ℝ (Fin (L - 1))`. -/
noncomputable def hDeltaOp (L : ℕ) (δ : ℝ) :
    EuclideanSpace ℝ (Fin (L - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (L - 1)) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (hDeltaMat L δ)
theorem hDeltaOp_def (L : ℕ) (δ : ℝ) :
    hDeltaOp L δ = Matrix.toEuclideanCLM (𝕜 := ℝ) (hDeltaMat L δ) := by rfl
theorem hDeltaOp_toLp (L : ℕ) (δ : ℝ) (f : Fin (L - 1) → ℝ) :
    hDeltaOp L δ (WithLp.toLp 2 f) = WithLp.toLp 2 (hDeltaMat L δ *ᵥ f) := by
  rw [hDeltaOp_def]; exact Matrix.toEuclideanCLM_toLp (hDeltaMat L δ) f

/-- Complex Euclidean continuous linear operator `h_δ` on `EuclideanSpace ℂ (Fin (L - 1))`. -/
noncomputable def hDeltaCLM (L : ℕ) (δ : ℝ) :
    EuclideanSpace ℂ (Fin (L - 1)) →L[ℂ] EuclideanSpace ℂ (Fin (L - 1)) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) ((hDeltaMat L δ).map Complex.ofReal)
theorem hDeltaCLM_def (L : ℕ) (δ : ℝ) :
    hDeltaCLM L δ = Matrix.toEuclideanCLM (𝕜 := ℂ) ((hDeltaMat L δ).map Complex.ofReal) := by rfl

/-- Remark at line 584: when `δ = 0`, `h_0` is diagonal with entries `1, 2, ..., 2, 1`. -/
theorem hDeltaMat_zero (L : ℕ) : hDeltaMat L 0 = Matrix.diagonal (hDeltaDiag L) := by
  ext i j; rw [hDeltaMat_def, Matrix.symTridiag_def, Matrix.of_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- Remark at line 584: for `δ = 0`, the pairs `e_j + (-1)^K e_{L - 2 - j}` are eigenvectors
with eigenvalue `hDeltaDiag L j` (`1` at `j = 0`, `2` in the interior). -/
theorem hDeltaMat_zero_mulVec_pair {L : ℕ} (hL : 3 ≤ L) (K : ℤ) (j : Fin (L - 1)) :
    let v : Fin (L - 1) → ℝ := Pi.single j 1 + ((-1 : ℝ) ^ K) • Pi.single j.rev 1
    hDeltaMat L 0 *ᵥ v = hDeltaDiag L j • v := by
  intro v; ext i
  rw [hDeltaMat_zero, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  have hdiag_rev : hDeltaDiag L j.rev = hDeltaDiag L j := by
    simp only [hDeltaDiag_def, Fin.val_rev]
    by_cases h0 : j.1 = 0
    · simp [h0, show L - 1 - (0 + 1) + 1 = L - 1 by omega]
    · by_cases hl : j.1 + 1 = L - 1
      · simp [hl]
      · simp [h0, hl, show L - 1 - (j.1 + 1) ≠ 0 by omega,
          show L - 1 - (j.1 + 1) + 1 ≠ L - 1 by omega]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hir : i = j.rev
    · subst hir; rw [hdiag_rev]
    · simp [v, hij, hir]

/-- Remark at line 584: when `j ≠ j.rev` (`X ≠ L / 2`), `e_j + (-1)^K e_{L - 2 - j}` has
Euclidean norm `√2`. -/
theorem hDeltaMat_zero_pair_norm {L : ℕ} (K : ℤ) {j : Fin (L - 1)} (hrev : j ≠ j.rev) :
    ‖WithLp.toLp 2 (Pi.single j (1 : ℝ) + ((-1 : ℝ) ^ K) • Pi.single j.rev (1 : ℝ))‖ =
      Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]; congr 1
  rw [Finset.sum_eq_add j j.rev hrev (fun i _ hi ↦ by simp [hi.1, hi.2]) (by simp) (by simp)]
  have hsign : |(-1 : ℝ) ^ K| ^ 2 = 1 := by simp [abs_zpow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, hrev,
    hrev.symm, mul_zero, add_zero, zero_add, mul_one, Real.norm_eq_abs, abs_one, one_pow, hsign]
  norm_num

end DefHDelta

/-! ### 2. Centered Coordinate, Unified Eigenfunction Recurrence, and Spectral Parameters -/

section SpectralParams

/-- Centered lattice coordinate `t_i = (i.1 + 1) - L / 2` corresponding to `X - L / 2`. -/
noncomputable def siteCoord (L : ℕ) (i : Fin (L - 1)) : ℝ := (i.1 + 1 : ℝ) - (L : ℝ) / 2
theorem siteCoord_def (L : ℕ) (i : Fin (L - 1)) :
    siteCoord L i = (i.1 + 1 : ℝ) - (L : ℝ) / 2 := by rfl

theorem siteCoord_rev {L : ℕ} (i : Fin (L - 1)) : siteCoord L i.rev = -siteCoord L i := by
  rw [siteCoord_def, siteCoord_def, Fin.val_rev]
  have hL : 1 ≤ L := by have := i.2; omega
  have hcast : ((L - 1 - (i.1 + 1) : ℕ) : ℝ) = (L : ℝ) - 1 - ((i.1 : ℝ) + 1) := by
    rw [Nat.cast_sub i.2, Nat.cast_sub hL]; push_cast; ring
  rw [hcast]; ring

private theorem siteCoord_zero {L : ℕ} (hL : 3 ≤ L) :
    siteCoord L ⟨0, by omega⟩ = -(((L : ℝ) - 2) / 2) := by rw [siteCoord_def]; push_cast; ring
private theorem siteCoord_last {L : ℕ} (hL : 3 ≤ L) :
    siteCoord L ⟨L - 2, by omega⟩ = ((L : ℝ) - 2) / 2 := by
  rw [siteCoord_def, Nat.cast_sub (by omega : 2 ≤ L)]; push_cast; ring
private theorem nat_cast_le_sub_two {L n : ℕ} (hL : 4 ≤ L) (hn : n ≤ L - 2) :
    (n : ℝ) ≤ (L : ℝ) - 2 := by
  have := Nat.cast_le (α := ℝ).mpr hn; rwa [Nat.cast_sub (by omega : 2 ≤ L), Nat.cast_ofNat] at this
private theorem nat_cast_le_sub_one {L n : ℕ} (hL : 4 ≤ L) (hn : n ≤ L - 1) :
    (n : ℝ) ≤ (L : ℝ) - 1 := by
  have := Nat.cast_le (α := ℝ).mpr hn; rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at this
private theorem nat_cast_lt_sub_one {L n : ℕ} (hL : 4 ≤ L) (hn : n < L - 1) :
    (n : ℝ) < (L : ℝ) - 1 := by
  have := Nat.cast_lt (α := ℝ).mpr hn; rwa [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one] at this

/-- Unified eigenfunction verification for `hDeltaMat L δ`: any `g : ℝ → ℝ` satisfying
`g(t+1) + g(t-1) = 2 c g(t)`, parity `g(-t) = s g(t)`, and left BC `g(-(L-2)/2) = δ g(-L/2)`
yields an eigenvector with eigenvalue `2 - 2 δ c`. -/
private theorem hDeltaMat_mulVec_of_recurrence {L : ℕ} (hL : 4 ≤ L) (δ c s : ℝ) (g : ℝ → ℝ)
    (hrec : ∀ t : ℝ, g (t + 1) + g (t - 1) = 2 * c * g t)
    (hpar : ∀ t : ℝ, g (-t) = s * g t)
    (hbc : g (-(((L : ℝ) - 2) / 2)) = δ * g (-((L : ℝ) / 2))) :
    hDeltaMat L δ *ᵥ (fun i ↦ g (siteCoord L i)) =
      (2 - 2 * δ * c) • (fun i ↦ g (siteCoord L i)) := by
  ext i
  rw [hDeltaMat_mulVec_apply (by omega : 3 ≤ L), Pi.smul_apply, smul_eq_mul]
  let t0 : ℝ := -(((L : ℝ) - 2) / 2)
  have hleft : g t0 - δ * g (t0 + 1) = (2 - 2 * δ * c) * g t0 := by
    have hr := hrec t0
    rw [show t0 - 1 = -((L : ℝ) / 2) by simp only [t0]; ring] at hr
    linarith [congrArg (δ * ·) hr]
  split_ifs with h0 hlast
  · have hi0 : siteCoord L i = t0 := by rw [siteCoord_def, h0]; simp only [t0]; push_cast; ring
    have hi1 : siteCoord L ⟨1, by omega⟩ = t0 + 1 := by
      rw [siteCoord_def]; simp only [t0]; push_cast; ring
    rw [hi0, hi1, hleft]
  · have hrev : siteCoord L i = -t0 := by
      rw [show i = ⟨L - 2, by omega⟩ from Fin.ext (by dsimp; omega), siteCoord_last (by omega)]
      simp only [t0]; ring
    have hprev : siteCoord L ⟨i.1 - 1, by omega⟩ = -(t0 + 1) := by
      have hcast : ((i.1 - 1 : ℕ) : ℝ) = (L : ℝ) - 3 := by
        rw [show i.1 - 1 = L - 3 by omega, Nat.cast_sub (by omega : 3 ≤ L)]; norm_num
      rw [siteCoord_def]; dsimp only; rw [hcast]; simp only [t0]; ring
    rw [hrev, hprev, hpar t0, hpar (t0 + 1)]
    linarith [congrArg (s * ·) hleft]
  · have hp : siteCoord L ⟨i.1 - 1, by omega⟩ = siteCoord L i - 1 := by
      rw [siteCoord_def, siteCoord_def]; dsimp only
      rw [Nat.cast_sub (by omega : 1 ≤ i.1)]; push_cast; ring
    have hn : siteCoord L ⟨i.1 + 1, by omega⟩ = siteCoord L i + 1 := by
      rw [siteCoord_def, siteCoord_def]; push_cast; ring
    rw [hp, hn]
    linarith [congrArg (δ * ·) (hrec (siteCoord L i))]

private theorem cos_nat_mul_pi_add (n : ℕ) (x : ℝ) :
    Real.cos ((n : ℝ) * Real.pi + x) = (-1 : ℝ) ^ n * Real.cos x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) * Real.pi + x = ((k : ℝ) * Real.pi + x) + Real.pi by
      push_cast; ring, Real.cos_add_pi, ih, pow_succ]; ring

private theorem cos_nat_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.cos ((n : ℝ) * Real.pi - x) = (-1 : ℝ) ^ n * Real.cos x := by
  rw [sub_eq_add_neg, cos_nat_mul_pi_add, Real.cos_neg]

private theorem cosh_mul_cosh_le_cosh_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh a * Real.cosh b ≤ Real.cosh (a + b) := by
  rw [Real.cosh_add]; nlinarith [Real.sinh_nonneg_iff.mpr ha, Real.sinh_nonneg_iff.mpr hb]

private theorem exp_mul_sinh_le_sinh_add {a b : ℝ} (hb : 0 ≤ b) :
    Real.exp b * Real.sinh a ≤ Real.sinh (a + b) := by
  have hid : Real.sinh (a + b) - Real.exp b * Real.sinh a = Real.exp (-a) * Real.sinh b := by
    rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.exp_add, neg_add, Real.exp_add]; ring
  linarith [mul_nonneg (Real.exp_pos (-a)).le (Real.sinh_nonneg_iff.mpr hb)]

private theorem strictAntiOn_cosh_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAntiOn (fun β ↦ Real.cosh (a * β) / Real.cosh (b * β)) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun _ ↦ (Real.cosh_pos _).ne')).continuousOn) fun β hβ ↦ ?_
  rw [interior_Ici] at hβ
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.cosh (a * x)) (Real.sinh (a * β) * a) β := by
    simpa [mul_one] using ((hasDerivAt_id β).const_mul a).cosh
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.cosh (b * x)) (Real.sinh (b * β) * b) β := by
    simpa [mul_one] using ((hasDerivAt_id β).const_mul b).cosh
  rw [(h1.fun_div h2 (Real.cosh_pos (b * β)).ne').deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (Real.cosh_pos (b * β)))
  have hdiff : Real.sinh (a * β) * Real.cosh (b * β) -
      Real.cosh (a * β) * Real.sinh (b * β) = Real.sinh ((a - b) * β) := by
    rw [show (a - b) * β = a * β - b * β by ring, Real.sinh_sub]
  nlinarith [Real.sinh_neg_iff.mpr (mul_neg_of_neg_of_pos (by linarith : a - b < 0) hβ),
    mul_pos (Real.cosh_pos (a * β)) (Real.sinh_pos_iff.mpr (mul_pos (by linarith : 0 < b) hβ))]

private theorem exists_beta0 {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ β₀ ∈ Set.Icc 0 (Real.arcosh (1 / δ)),
      Real.cosh (((L : ℝ) - 2) / 2 * β₀) = δ * Real.cosh ((L : ℝ) / 2 * β₀) := by
  have hinv : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
  have hbound : 0 ≤ Real.arcosh (1 / δ) := by
    rw [← Real.arcosh_one]; exact (Real.arcosh_le_arcosh_iff le_rfl hinv).mpr hinv
  let F : ℝ → ℝ := fun β ↦ Real.cosh (((L : ℝ) - 2) / 2 * β) - δ * Real.cosh ((L : ℝ) / 2 * β)
  have hcont : ContinuousOn F (Set.Icc 0 (Real.arcosh (1 / δ))) :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).sub (continuous_const.mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)))).continuousOn
  have hFhi : F (Real.arcosh (1 / δ)) ≤ 0 := by
    simp only [F]
    have hL2 : (0 : ℝ) ≤ ((L : ℝ) - 2) / 2 := by
      have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
    have hle := cosh_mul_cosh_le_cosh_add (mul_nonneg hL2 hbound) hbound
    rw [show ((L : ℝ) - 2) / 2 * Real.arcosh (1 / δ) + Real.arcosh (1 / δ) =
        (L : ℝ) / 2 * Real.arcosh (1 / δ) by ring, Real.cosh_arcosh hinv] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hδ0.le
    have : δ * (Real.cosh (((L : ℝ) - 2) / 2 * Real.arcosh (1 / δ)) * (1 / δ)) =
        Real.cosh (((L : ℝ) - 2) / 2 * Real.arcosh (1 / δ)) := by field_simp
    linarith
  obtain ⟨β₀, hβ₀, hzero⟩ := intermediate_value_Icc' hbound hcont ⟨hFhi, by simp [F]; linarith⟩
  exact ⟨β₀, hβ₀, sub_eq_zero.mp hzero⟩

/-- Hyperbolic decay parameter `β₀ ∈ [0, arcosh(1/δ)]` for the `n = 0` (`cosh`) mode. -/
noncomputable def hDeltaBeta0 (L : ℕ) (δ : ℝ) : ℝ :=
  if h : 4 ≤ L ∧ 0 < δ ∧ δ ≤ 1 then Classical.choose (exists_beta0 h.1 h.2.1 h.2.2) else 0

theorem hDeltaBeta0_mem {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    hDeltaBeta0 L δ ∈ Set.Icc 0 (Real.arcosh (1 / δ)) := by
  rw [hDeltaBeta0]; simp only [hL, hδ0, hδ1, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_beta0 hL hδ0 hδ1)).1

theorem hDeltaBeta0_eq {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.cosh (((L : ℝ) - 2) / 2 * hDeltaBeta0 L δ) =
      δ * Real.cosh ((L : ℝ) / 2 * hDeltaBeta0 L δ) := by
  rw [hDeltaBeta0]; simp only [hL, hδ0, hδ1, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_beta0 hL hδ0 hδ1)).2

theorem hDeltaBeta0_pos_of_lt_one {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδlt : δ < 1) :
    0 < hDeltaBeta0 L δ := by
  rcases eq_or_lt_of_le (hDeltaBeta0_mem hL hδ0 hδlt.le).1 with h0 | hpos
  · have heq := hDeltaBeta0_eq hL hδ0 hδlt.le; rw [← h0] at heq; simp at heq; linarith
  · exact hpos

private theorem exists_pos_of_hasDerivAt_pos {F : ℝ → ℝ} {c b : ℝ}
    (hF0 : F 0 = 0) (hderiv : HasDerivAt F c 0) (hc : 0 < c) (hb : 0 < b) :
    ∃ ε ∈ Set.Ioo 0 b, 0 < F ε := by
  obtain ⟨ε, hpos_slope, hε_mem⟩ :=
    ((hderiv.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hc)).and (Ioo_mem_nhdsGT hb)).exists
  refine ⟨ε, hε_mem, ?_⟩
  simp only [hF0, sub_zero, zero_add, smul_eq_mul] at hpos_slope
  nlinarith [inv_pos.mpr hε_mem.1]

private theorem exists_beta1 {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ 1 - 2 / (L : ℝ)) :
    ∃ β₁ ∈ Set.Icc 0 (Real.log (1 / δ)),
      (β₁ = 0 ↔ δ = 1 - 2 / (L : ℝ)) ∧
      Real.sinh (((L : ℝ) - 2) / 2 * β₁) = δ * Real.sinh ((L : ℝ) / 2 * β₁) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogpos : 0 < Real.log (1 / δ) :=
    Real.log_pos ((one_lt_div hδ0).mpr (by linarith [div_pos two_pos hLpos]))
  rcases eq_or_lt_of_le hδle with hEq | hLt
  · exact ⟨0, ⟨le_rfl, hlogpos.le⟩, ⟨fun _ ↦ hEq, fun _ ↦ rfl⟩, by simp⟩
  · let F : ℝ → ℝ := fun β ↦ Real.sinh (((L : ℝ) - 2) / 2 * β) - δ * Real.sinh ((L : ℝ) / 2 * β)
    have hderiv : HasDerivAt F (((L : ℝ) - 2) / 2 - δ * ((L : ℝ) / 2)) 0 :=
      HasDerivAt.sub (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (((L : ℝ) - 2) / 2)).sinh)
        (by simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ((L : ℝ) / 2)).sinh).const_mul δ)
    have hc : 0 < ((L : ℝ) - 2) / 2 - δ * ((L : ℝ) / 2) := by
      have h1 := (mul_lt_mul_iff_left₀ hLpos).mpr hLt
      have : (1 - 2 / (L : ℝ)) * (L : ℝ) = (L : ℝ) - 2 := by field_simp
      linarith
    obtain ⟨ε, hε, hFε⟩ := exists_pos_of_hasDerivAt_pos (by simp [F]) hderiv hc hlogpos
    have hFhi : F (Real.log (1 / δ)) ≤ 0 := by
      simp only [F]
      have hle := exp_mul_sinh_le_sinh_add (a := ((L : ℝ) - 2) / 2 * Real.log (1 / δ)) hlogpos.le
      rw [show ((L : ℝ) - 2) / 2 * Real.log (1 / δ) + Real.log (1 / δ) =
          (L : ℝ) / 2 * Real.log (1 / δ) by ring, Real.exp_log (div_pos one_pos hδ0)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hδ0.le
      have : δ * (1 / δ * Real.sinh (((L : ℝ) - 2) / 2 * Real.log (1 / δ))) =
          Real.sinh (((L : ℝ) - 2) / 2 * Real.log (1 / δ)) := by field_simp
      linarith
    have hcont : ContinuousOn F (Set.Icc ε (Real.log (1 / δ))) :=
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).sub (continuous_const.mul
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id)))).continuousOn
    obtain ⟨β₁, hβ₁, hzero⟩ := intermediate_value_Icc' hε.2.le hcont ⟨hFhi, hFε.le⟩
    have hβ₁pos : 0 < β₁ := lt_of_lt_of_le hε.1 hβ₁.1
    exact ⟨β₁, ⟨hβ₁pos.le, hβ₁.2⟩, ⟨fun h ↦ absurd h hβ₁pos.ne', fun h ↦ absurd h hLt.ne⟩,
      sub_eq_zero.mp hzero⟩

/-- Hyperbolic decay parameter `β₁ ∈ [0, log(1/δ)]` for the `n = 1` (`sinh`) mode when
`δ ≤ 1 - 2 / L`. -/
noncomputable def hDeltaBeta1 (L : ℕ) (δ : ℝ) : ℝ :=
  if h : 4 ≤ L ∧ 0 < δ ∧ δ ≤ 1 - 2 / (L : ℝ) then
    Classical.choose (exists_beta1 h.1 h.2.1 h.2.2)
  else 0
theorem hDeltaBeta1_mem {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ 1 - 2 / (L : ℝ)) : hDeltaBeta1 L δ ∈ Set.Icc 0 (Real.log (1 / δ)) := by
  rw [hDeltaBeta1]; simp only [hL, hδ0, hδle, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_beta1 hL hδ0 hδle)).1
theorem hDeltaBeta1_eq_zero_iff {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ 1 - 2 / (L : ℝ)) : hDeltaBeta1 L δ = 0 ↔ δ = 1 - 2 / (L : ℝ) := by
  rw [hDeltaBeta1]; simp only [hL, hδ0, hδle, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_beta1 hL hδ0 hδle)).2.1
theorem hDeltaBeta1_eq {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ 1 - 2 / (L : ℝ)) :
    Real.sinh (((L : ℝ) - 2) / 2 * hDeltaBeta1 L δ) =
      δ * Real.sinh ((L : ℝ) / 2 * hDeltaBeta1 L δ) := by
  rw [hDeltaBeta1]; simp only [hL, hδ0, hδle, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_beta1 hL hδ0 hδle)).2.2

theorem hDeltaBeta1_lt_hDeltaBeta0 {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ 1 - 2 / (L : ℝ)) : hDeltaBeta1 L δ < hDeltaBeta0 L δ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδlt1 : δ < 1 := by linarith [div_pos two_pos hLpos]
  have hβ0_mem := hDeltaBeta0_mem hL hδ0 hδlt1.le
  have hβ1_mem := hDeltaBeta1_mem hL hδ0 hδle
  rcases eq_or_lt_of_le hβ1_mem.1 with h10 | h1pos
  · rw [← h10]; exact hDeltaBeta0_pos_of_lt_one hL hδ0 hδlt1
  · have ha : (0 : ℝ) < ((L : ℝ) - 2) / 2 := by
      have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
    have hanti := strictAntiOn_cosh_ratio ha (by linarith : ((L : ℝ) - 2) / 2 < (L : ℝ) / 2)
    have hdiff : Real.sinh (((L : ℝ) - 2) / 2 * hDeltaBeta1 L δ) *
        Real.cosh ((L : ℝ) / 2 * hDeltaBeta1 L δ) -
        Real.cosh (((L : ℝ) - 2) / 2 * hDeltaBeta1 L δ) *
        Real.sinh ((L : ℝ) / 2 * hDeltaBeta1 L δ) = -Real.sinh (hDeltaBeta1 L δ) := by
      rw [← Real.sinh_neg,
        show -hDeltaBeta1 L δ = (((L : ℝ) - 2) / 2 * hDeltaBeta1 L δ) -
          ((L : ℝ) / 2 * hDeltaBeta1 L δ) by ring, Real.sinh_sub]
    have hratio1 : δ < Real.cosh (((L : ℝ) - 2) / 2 * hDeltaBeta1 L δ) /
        Real.cosh ((L : ℝ) / 2 * hDeltaBeta1 L δ) := by
      rw [lt_div_iff₀ (Real.cosh_pos _)]; rw [hDeltaBeta1_eq hL hδ0 hδle] at hdiff
      nlinarith [Real.sinh_pos_iff.mpr h1pos,
        Real.sinh_pos_iff.mpr (mul_pos (by linarith : (0 : ℝ) < (L : ℝ) / 2) h1pos)]
    have hratio0 : Real.cosh (((L : ℝ) - 2) / 2 * hDeltaBeta0 L δ) /
        Real.cosh ((L : ℝ) / 2 * hDeltaBeta0 L δ) = δ :=
      (div_eq_iff (Real.cosh_pos _).ne').mpr (hDeltaBeta0_eq hL hδ0 hδlt1.le)
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hratio0] at hratio1; exact lt_irrefl _ hratio1
    · linarith [hanti hβ0_mem.1 hβ1_mem.1 hlt]

/-- Lower endpoint `α_n^- = (n - 1) π / (L - 2)` of the regular mode interval. -/
noncomputable def alphaLower (L n : ℕ) : ℝ := ((n - 1 : ℕ) : ℝ) * Real.pi / ((L : ℝ) - 2)
theorem alphaLower_def (L n : ℕ) :
    alphaLower L n = ((n - 1 : ℕ) : ℝ) * Real.pi / ((L : ℝ) - 2) := by rfl

/-- Upper endpoint `α_n^+ = n π / (L - 1)` of the regular mode interval. -/
noncomputable def alphaUpper (L n : ℕ) : ℝ := (n : ℝ) * Real.pi / ((L : ℝ) - 1)
theorem alphaUpper_def (L n : ℕ) :
    alphaUpper L n = (n : ℝ) * Real.pi / ((L : ℝ) - 1) := by rfl

private theorem alphaUpper_sub_alphaLower {L n : ℕ} (hL : 4 ≤ L) (hn1 : 1 ≤ n) :
    alphaUpper L n - alphaLower L n =
      ((L : ℝ) - 1 - (n : ℝ)) * Real.pi / (((L : ℝ) - 1) * ((L : ℝ) - 2)) := by
  rw [alphaUpper_def, alphaLower_def, Nat.cast_sub hn1]
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hL1 : (L : ℝ) - 1 ≠ 0 := by linarith
  have hL2 : (L : ℝ) - 2 ≠ 0 := by linarith
  push_cast; field_simp; ring

private theorem exists_alpha_regular {L n : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : (2 ≤ n ∧ n ≤ L - 2) ∨ (n = 1 ∧ 1 - 2 / (L : ℝ) < δ)) :
    ∃ α ∈ Set.Ioc (alphaLower L n) (alphaUpper L n),
      Real.cos (((L : ℝ) - 2) / 2 * α - (n : ℝ) * Real.pi / 2) =
        δ * Real.cos ((L : ℝ) / 2 * α - (n : ℝ) * Real.pi / 2) := by
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hL2 : (0 : ℝ) < (L : ℝ) - 2 := by linarith
  have hn1 : 1 ≤ n := by omega
  let H : ℝ → ℝ := fun α ↦
    Real.cos (((L : ℝ) - 2) / 2 * α - (n : ℝ) * Real.pi / 2) -
      δ * Real.cos ((L : ℝ) / 2 * α - (n : ℝ) * Real.pi / 2)
  have hcontH : Continuous H :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).sub continuous_const)).sub
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).sub continuous_const)))
  have hH_upper : 0 ≤ H (alphaUpper L n) := by
    simp only [H, alphaUpper_def]
    rw [show ((L : ℝ) - 2) / 2 * ((n : ℝ) * Real.pi / ((L : ℝ) - 1)) - (n : ℝ) * Real.pi / 2 =
        -((n : ℝ) * Real.pi / (2 * ((L : ℝ) - 1))) by field_simp; ring,
      show (L : ℝ) / 2 * ((n : ℝ) * Real.pi / ((L : ℝ) - 1)) - (n : ℝ) * Real.pi / 2 =
        (n : ℝ) * Real.pi / (2 * ((L : ℝ) - 1)) by field_simp; ring, Real.cos_neg]
    have hcos_pos : 0 < Real.cos ((n : ℝ) * Real.pi / (2 * ((L : ℝ) - 1))) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); linarith [Real.pi_pos,
            div_pos (mul_pos this Real.pi_pos) (by linarith : (0 : ℝ) < 2 * ((L : ℝ) - 1))],
         by rw [div_lt_div_iff₀ (by linarith) two_pos]
            nlinarith [nat_cast_lt_sub_one hL (by omega : n < L - 1), Real.pi_pos]⟩
    nlinarith
  rcases hn with ⟨hn_ge2, hn2⟩ | ⟨rfl, hδgt⟩
  · have hH_lower : H (alphaLower L n) < 0 := by
      simp only [H, alphaLower_def]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
      rw [show ((L : ℝ) - 2) / 2 * (((n - 1 : ℕ) : ℝ) * Real.pi / ((L : ℝ) - 2)) -
          (n : ℝ) * Real.pi / 2 = -(Real.pi / 2) by rw [hcast]; field_simp; ring,
        show (L : ℝ) / 2 * (((n - 1 : ℕ) : ℝ) * Real.pi / ((L : ℝ) - 2)) -
          (n : ℝ) * Real.pi / 2 = ((n - 1 : ℕ) : ℝ) * Real.pi / ((L : ℝ) - 2) - Real.pi / 2 by
          rw [hcast]; field_simp; ring,
        Real.cos_neg, Real.cos_pi_div_two, Real.cos_sub_pi_div_two]
      have hsin_pos : 0 < Real.sin (((n - 1 : ℕ) : ℝ) * Real.pi / ((L : ℝ) - 2)) := by
        refine Real.sin_pos_of_pos_of_lt_pi
          (by have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity) ?_
        rw [div_lt_iff₀ hL2]
        have hlt : ((n - 1 : ℕ) : ℝ) < (L : ℝ) - 2 := by
          have := Nat.cast_lt (α := ℝ).mpr (by omega : n - 1 < L - 2)
          rwa [Nat.cast_sub (by omega : 2 ≤ L), Nat.cast_ofNat] at this
        nlinarith [Real.pi_pos]
      nlinarith
    have hlt_end : alphaLower L n < alphaUpper L n := by
      have hsub := alphaUpper_sub_alphaLower hL hn1
      have hnum : (0 : ℝ) < (L : ℝ) - 1 - (n : ℝ) := by linarith [nat_cast_le_sub_two hL hn2]
      linarith [div_pos (mul_pos hnum Real.pi_pos) (mul_pos hL1 hL2)]
    obtain ⟨α, hα, hzero⟩ :=
      intermediate_value_Icc hlt_end.le hcontH.continuousOn ⟨hH_lower.le, hH_upper⟩
    exact ⟨α, ⟨lt_of_le_of_ne hα.1 fun heq ↦ by rw [← heq] at hzero; linarith, hα.2⟩,
      sub_eq_zero.mp hzero⟩
  · have hH_eq : ∀ α, H α = Real.sin (((L : ℝ) - 2) / 2 * α) - δ * Real.sin ((L : ℝ) / 2 * α) :=
      fun α ↦ by simp only [H, Nat.cast_one, one_mul, Real.cos_sub_pi_div_two]
    have hderiv : HasDerivAt (fun α ↦ -H α) (δ * ((L : ℝ) / 2) - ((L : ℝ) - 2) / 2) 0 := by
      rw [show (fun α ↦ -H α) =
          (fun α ↦ δ * Real.sin ((L : ℝ) / 2 * α) - Real.sin (((L : ℝ) - 2) / 2 * α)) from
        funext fun α ↦ by rw [hH_eq]; ring]
      exact HasDerivAt.sub
        (by simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ((L : ℝ) / 2)).sin).const_mul δ)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (((L : ℝ) - 2) / 2)).sin)
    have hc : 0 < δ * ((L : ℝ) / 2) - ((L : ℝ) - 2) / 2 := by
      have := (mul_lt_mul_iff_left₀ (by linarith : (0 : ℝ) < (L : ℝ))).mpr hδgt
      have : (1 - 2 / (L : ℝ)) * (L : ℝ) = (L : ℝ) - 2 := by field_simp
      linarith
    obtain ⟨ε, hε, hnegHε⟩ := exists_pos_of_hasDerivAt_pos (b := alphaUpper L 1) (by simp [hH_eq])
      hderiv hc (by rw [alphaUpper_def]; push_cast; positivity)
    obtain ⟨α, hα, hzero⟩ :=
      intermediate_value_Icc hε.2.le hcontH.continuousOn ⟨by linarith, hH_upper⟩
    exact ⟨α, ⟨by rw [alphaLower_def]; simp [lt_of_lt_of_le hε.1 hα.1], hα.2⟩,
      sub_eq_zero.mp hzero⟩

/-- Spectral wave number `α_n ∈ (α_n^-, α_n^+]` for the regular cosine modes. -/
noncomputable def hDeltaAlpha (L : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  if h : 4 ≤ L ∧ 0 < δ ∧ δ ≤ 1 ∧ ((2 ≤ n ∧ n ≤ L - 2) ∨ (n = 1 ∧ 1 - 2 / (L : ℝ) < δ)) then
    Classical.choose (exists_alpha_regular h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0
theorem hDeltaAlpha_mem {L n : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : (2 ≤ n ∧ n ≤ L - 2) ∨ (n = 1 ∧ 1 - 2 / (L : ℝ) < δ)) :
    hDeltaAlpha L δ n ∈ Set.Ioc (alphaLower L n) (alphaUpper L n) := by
  rw [hDeltaAlpha]; simp only [hL, hδ0, hδ1, hn, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_alpha_regular hL hδ0 hδ1 hn)).1
theorem hDeltaAlpha_eq {L n : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : (2 ≤ n ∧ n ≤ L - 2) ∨ (n = 1 ∧ 1 - 2 / (L : ℝ) < δ)) :
    Real.cos (((L : ℝ) - 2) / 2 * hDeltaAlpha L δ n - (n : ℝ) * Real.pi / 2) =
      δ * Real.cos ((L : ℝ) / 2 * hDeltaAlpha L δ n - (n : ℝ) * Real.pi / 2) := by
  rw [hDeltaAlpha]; simp only [hL, hδ0, hδ1, hn, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (exists_alpha_regular hL hδ0 hδ1 hn)).2
theorem hDeltaAlpha_pos {L n : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : (2 ≤ n ∧ n ≤ L - 2) ∨ (n = 1 ∧ 1 - 2 / (L : ℝ) < δ)) :
    0 < hDeltaAlpha L δ n := by
  have hL2 : (0 : ℝ) < (L : ℝ) - 2 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  exact lt_of_le_of_lt (by rw [alphaLower_def]; positivity) (hDeltaAlpha_mem hL hδ0 hδ1 hn).1
theorem hDeltaAlpha_lt_pi {L n : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hn : (2 ≤ n ∧ n ≤ L - 2) ∨ (n = 1 ∧ 1 - 2 / (L : ℝ) < δ)) :
    hDeltaAlpha L δ n < Real.pi := by
  refine lt_of_le_of_lt (hDeltaAlpha_mem hL hδ0 hδ1 hn).2 ?_
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  rw [alphaUpper_def, div_lt_iff₀ hL1]
  nlinarith [nat_cast_lt_sub_one hL (by omega : n < L - 1), Real.pi_pos]

end SpectralParams

/-! ### 3. Theorem 3.2: Spectral Decomposition of `h_δ` -/

section SpectralDecomp

/-- Exact `n`-th eigenvalue `λ_n` of `h_δ` from Theorem 3.2. -/
noncomputable def hDeltaEigVal (L : ℕ) (δ : ℝ) (n : Fin (L - 1)) : ℝ :=
  if n.1 = 0 then 2 - 2 * δ * Real.cosh (hDeltaBeta0 L δ)
  else if n.1 = 1 ∧ δ ≤ 1 - 2 / (L : ℝ) then 2 - 2 * δ * Real.cosh (hDeltaBeta1 L δ)
  else 2 - 2 * δ * Real.cos (hDeltaAlpha L δ n.1)
theorem hDeltaEigVal_def (L : ℕ) (δ : ℝ) (n : Fin (L - 1)) :
    hDeltaEigVal L δ n =
      if n.1 = 0 then 2 - 2 * δ * Real.cosh (hDeltaBeta0 L δ)
      else if n.1 = 1 ∧ δ ≤ 1 - 2 / (L : ℝ) then 2 - 2 * δ * Real.cosh (hDeltaBeta1 L δ)
      else 2 - 2 * δ * Real.cos (hDeltaAlpha L δ n.1) := by rfl
theorem hDeltaEigVal_of_two_le {L : ℕ} (δ : ℝ) {n : Fin (L - 1)} (hn : 2 ≤ n.1) :
    hDeltaEigVal L δ n = 2 - 2 * δ * Real.cos (hDeltaAlpha L δ n.1) := by
  rw [hDeltaEigVal_def]; simp [show n.1 ≠ 0 by omega, show n.1 ≠ 1 by omega]

/-- Unnormalized `n`-th eigenvector `f_n` of `h_δ` from Theorem 3.2. -/
noncomputable def hDeltaEigVec (L : ℕ) (δ : ℝ) (n : Fin (L - 1)) : Fin (L - 1) → ℝ :=
  if n.1 = 0 then fun i ↦ Real.cosh (hDeltaBeta0 L δ * siteCoord L i)
  else if n.1 = 1 ∧ δ ≤ 1 - 2 / (L : ℝ) then
    fun i ↦ if hDeltaBeta1 L δ = 0 then siteCoord L i
      else (hDeltaBeta1 L δ)⁻¹ * Real.sinh (hDeltaBeta1 L δ * siteCoord L i)
  else fun i ↦ Real.cos ((n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * siteCoord L i)
theorem hDeltaEigVec_def (L : ℕ) (δ : ℝ) (n : Fin (L - 1)) :
    hDeltaEigVec L δ n =
      if n.1 = 0 then fun i ↦ Real.cosh (hDeltaBeta0 L δ * siteCoord L i)
      else if n.1 = 1 ∧ δ ≤ 1 - 2 / (L : ℝ) then
        fun i ↦ if hDeltaBeta1 L δ = 0 then siteCoord L i
          else (hDeltaBeta1 L δ)⁻¹ * Real.sinh (hDeltaBeta1 L δ * siteCoord L i)
      else fun i ↦ Real.cos ((n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * siteCoord L i) := by
  rfl
theorem hDeltaEigVec_of_two_le {L : ℕ} (δ : ℝ) {n : Fin (L - 1)} (hn : 2 ≤ n.1) :
    hDeltaEigVec L δ n =
      fun i ↦ Real.cos ((n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * siteCoord L i) := by
  rw [hDeltaEigVec_def]; simp [show n.1 ≠ 0 by omega, show n.1 ≠ 1 by omega]

/-- Normalized `n`-th eigenvector `f̃_n = f_n / ‖f_n‖` in `EuclideanSpace ℝ (Fin (L - 1))`. -/
noncomputable def hDeltaEigVecNorm (L : ℕ) (δ : ℝ) (n : Fin (L - 1)) :
    EuclideanSpace ℝ (Fin (L - 1)) :=
  ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖⁻¹ • WithLp.toLp 2 (hDeltaEigVec L δ n)
theorem hDeltaEigVecNorm_def (L : ℕ) (δ : ℝ) (n : Fin (L - 1)) :
    hDeltaEigVecNorm L δ n =
      ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖⁻¹ • WithLp.toLp 2 (hDeltaEigVec L δ n) := by rfl
theorem abs_hDeltaEigVecNorm_ofLp (L : ℕ) (δ : ℝ) (n i : Fin (L - 1)) :
    |(hDeltaEigVecNorm L δ n).ofLp i| =
      |hDeltaEigVec L δ n i| / ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ := by
  rw [hDeltaEigVecNorm_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
    abs_mul, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_eq_div]

/-- Parity symmetry of the eigenvectors: `f_n(L - X) = (-1)^n f_n(X)`. -/
theorem hDeltaEigVec_rev (L : ℕ) (δ : ℝ) (n i : Fin (L - 1)) :
    hDeltaEigVec L δ n i.rev = (-1 : ℝ) ^ n.1 * hDeltaEigVec L δ n i := by
  rw [hDeltaEigVec_def]
  by_cases h0 : n.1 = 0
  · simp [h0, siteCoord_rev, Real.cosh_neg]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : n.1 = 1 ∧ δ ≤ 1 - 2 / (L : ℝ)
    · simp only [h1, pow_one, neg_one_mul]
      by_cases hb : hDeltaBeta1 L δ = 0
      · simp [hb, siteCoord_rev]
      · simp [hb, siteCoord_rev, Real.sinh_neg]
    · simp only [h1, ↓reduceIte, siteCoord_rev]
      rw [show (n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * -siteCoord L i =
        (n.1 : ℝ) * Real.pi - ((n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * siteCoord L i) by
          ring, cos_nat_mul_pi_sub]

/-- Parity symmetry of the normalized eigenvectors: `f̃_n(L - X) = (-1)^n f̃_n(X)`. -/
theorem hDeltaEigVecNorm_rev (L : ℕ) (δ : ℝ) (n i : Fin (L - 1)) :
    (hDeltaEigVecNorm L δ n).ofLp i.rev = (-1 : ℝ) ^ n.1 * (hDeltaEigVecNorm L δ n).ofLp i := by
  rw [hDeltaEigVecNorm_def, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, WithLp.ofLp_toLp, hDeltaEigVec_rev]; ring

/-- Eigenvalue equation `h_δ f_n = λ_n f_n` for every mode `n : Fin (L - 1)`. -/
theorem hDeltaEigVec_mulVec {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (n : Fin (L - 1)) :
    hDeltaMat L δ *ᵥ hDeltaEigVec L δ n = hDeltaEigVal L δ n • hDeltaEigVec L δ n := by
  rw [hDeltaEigVec_def, hDeltaEigVal_def]
  by_cases h0 : n.1 = 0
  · simp only [h0, ↓reduceIte]
    refine hDeltaMat_mulVec_of_recurrence hL δ (Real.cosh (hDeltaBeta0 L δ)) 1
      (fun t ↦ Real.cosh (hDeltaBeta0 L δ * t)) (fun t ↦ by
        rw [show hDeltaBeta0 L δ * (t + 1) = hDeltaBeta0 L δ * t + hDeltaBeta0 L δ by ring,
          show hDeltaBeta0 L δ * (t - 1) = hDeltaBeta0 L δ * t - hDeltaBeta0 L δ by ring,
          Real.cosh_add, Real.cosh_sub]; ring)
      (fun t ↦ by rw [mul_neg, Real.cosh_neg, one_mul]) ?_
    rw [show hDeltaBeta0 L δ * -(((L : ℝ) - 2) / 2) = -(((L : ℝ) - 2) / 2 * hDeltaBeta0 L δ) by
        ring, show hDeltaBeta0 L δ * -((L : ℝ) / 2) = -((L : ℝ) / 2 * hDeltaBeta0 L δ) by ring,
      Real.cosh_neg, Real.cosh_neg]
    exact hDeltaBeta0_eq hL hδ0 hδ1
  · simp only [h0, ↓reduceIte]
    by_cases h1 : n.1 = 1 ∧ δ ≤ 1 - 2 / (L : ℝ)
    · simp only [h1]
      by_cases hb0 : hDeltaBeta1 L δ = 0
      · simp only [hb0, ↓reduceIte, Real.cosh_zero]
        have hδeq := (hDeltaBeta1_eq_zero_iff hL hδ0 h1.2).mp hb0
        refine hDeltaMat_mulVec_of_recurrence hL δ 1 (-1) id (fun t ↦ by simp; ring)
          (fun t ↦ by simp) ?_
        have hLne : (L : ℝ) ≠ 0 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
        simp only [id, hδeq]; field_simp
      · simp only [hb0, ↓reduceIte]
        refine hDeltaMat_mulVec_of_recurrence hL δ (Real.cosh (hDeltaBeta1 L δ)) (-1)
          (fun t ↦ (hDeltaBeta1 L δ)⁻¹ * Real.sinh (hDeltaBeta1 L δ * t)) (fun t ↦ by
            rw [show hDeltaBeta1 L δ * (t + 1) = hDeltaBeta1 L δ * t + hDeltaBeta1 L δ by ring,
              show hDeltaBeta1 L δ * (t - 1) = hDeltaBeta1 L δ * t - hDeltaBeta1 L δ by ring,
              Real.sinh_add, Real.sinh_sub]; ring)
          (fun t ↦ by rw [mul_neg, Real.sinh_neg]; ring) ?_
        rw [show hDeltaBeta1 L δ * -(((L : ℝ) - 2) / 2) = -(((L : ℝ) - 2) / 2 * hDeltaBeta1 L δ) by
            ring, show hDeltaBeta1 L δ * -((L : ℝ) / 2) = -((L : ℝ) / 2 * hDeltaBeta1 L δ) by ring,
          Real.sinh_neg, Real.sinh_neg, hDeltaBeta1_eq hL hδ0 h1.2]; ring
    · simp only [h1, ↓reduceIte]
      have hn_reg : (2 ≤ n.1 ∧ n.1 ≤ L - 2) ∨ (n.1 = 1 ∧ 1 - 2 / (L : ℝ) < δ) := by
        by_cases h1n : n.1 = 1
        · exact Or.inr ⟨h1n, lt_of_not_ge fun hle ↦ h1 ⟨h1n, hle⟩⟩
        · exact Or.inl ⟨by omega, by omega⟩
      refine hDeltaMat_mulVec_of_recurrence hL δ (Real.cos (hDeltaAlpha L δ n.1)) ((-1 : ℝ) ^ n.1)
        (fun t ↦ Real.cos ((n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * t)) (fun t ↦ by
          rw [show (n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * (t + 1) =
              ((n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * t) + hDeltaAlpha L δ n.1 by ring,
            show (n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * (t - 1) =
              ((n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * t) - hDeltaAlpha L δ n.1 by ring,
            Real.cos_add, Real.cos_sub]; ring) (fun t ↦ by
          rw [show (n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * -t =
            (n.1 : ℝ) * Real.pi - ((n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * t) by ring,
            cos_nat_mul_pi_sub]) ?_
      rw [show (n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * -(((L : ℝ) - 2) / 2) =
          -(((L : ℝ) - 2) / 2 * hDeltaAlpha L δ n.1 - (n.1 : ℝ) * Real.pi / 2) by ring,
        show (n.1 : ℝ) * Real.pi / 2 + hDeltaAlpha L δ n.1 * -((L : ℝ) / 2) =
          -((L : ℝ) / 2 * hDeltaAlpha L δ n.1 - (n.1 : ℝ) * Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_neg]
      exact hDeltaAlpha_eq hL hδ0 hδ1 hn_reg

/-- Exact telescoping cosine sum `∑_{X=1}^{L-1} cos(α (2X - L)) = sin((L-1) α) / sin α`. -/
private theorem sum_cos_two_siteCoord {L : ℕ} (hL : 2 ≤ L) {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ∑ i : Fin (L - 1), Real.cos (α * (2 * siteCoord L i)) =
      Real.sin (((L : ℝ) - 1) * α) / Real.sin α := by
  have htelesc : ∀ m : ℕ, 2 * Real.sin α *
      ∑ k ∈ Finset.range m, Real.cos (α * (2 * ((k : ℝ) + 1) - ((m : ℝ) + 1))) =
      2 * Real.sin ((m : ℝ) * α) := fun m ↦ by
    rw [Finset.mul_sum]
    have hstep : ∀ k : ℕ, 2 * Real.sin α * Real.cos (α * (2 * ((k : ℝ) + 1) - ((m : ℝ) + 1))) =
        Real.sin (α * (2 * ((k + 1 : ℕ) : ℝ) - (m : ℝ))) -
          Real.sin (α * (2 * (k : ℝ) - (m : ℝ))) := fun k ↦ by
      rw [show α * (2 * ((k + 1 : ℕ) : ℝ) - (m : ℝ)) =
          α * (2 * ((k : ℝ) + 1) - ((m : ℝ) + 1)) + α by push_cast; ring,
        show α * (2 * (k : ℝ) - (m : ℝ)) =
          α * (2 * ((k : ℝ) + 1) - ((m : ℝ) + 1)) - α by ring, Real.sin_add, Real.sin_sub]; ring
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun k ↦ Real.sin (α * (2 * (k : ℝ) - (m : ℝ)))),
      show α * (2 * (m : ℝ) - (m : ℝ)) = (m : ℝ) * α by ring,
      show α * (2 * ((0 : ℕ) : ℝ) - (m : ℝ)) = -((m : ℝ) * α) by simp; ring, Real.sin_neg]; ring
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ L)]; simp
  have hsum_eq : ∑ i : Fin (L - 1), Real.cos (α * (2 * siteCoord L i)) =
      ∑ k ∈ Finset.range (L - 1),
        Real.cos (α * (2 * ((k : ℝ) + 1) - (((L - 1 : ℕ) : ℝ) + 1))) := by
    simp_rw [siteCoord_def]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Real.cos (α * (2 * (((k : ℝ) + 1) - (L : ℝ) / 2))))]
    exact Finset.sum_congr rfl fun k _ ↦ by congr 1; rw [hcast]; ring
  rw [hsum_eq, eq_div_iff hsin]
  have ht := htelesc (L - 1); rw [hcast] at ht; simp_rw [hcast]; linarith

/-- Exact squared Euclidean norm of a regular cosine mode. -/
theorem sum_sq_regular_cos {L : ℕ} (hL : 4 ≤ L) (n : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hαpi : α < Real.pi) :
    ∑ i : Fin (L - 1), (Real.cos ((n : ℝ) * Real.pi / 2 + α * siteCoord L i)) ^ 2 =
      ((L : ℝ) - 1) / 2 + (-1 : ℝ) ^ n * Real.sin (((L : ℝ) - 1) * α) / (2 * Real.sin α) := by
  have hsq : ∀ i : Fin (L - 1), (Real.cos ((n : ℝ) * Real.pi / 2 + α * siteCoord L i)) ^ 2 =
      1 / 2 + (-1 : ℝ) ^ n / 2 * Real.cos (α * (2 * siteCoord L i)) := fun i ↦ by
    have h2 := Real.cos_two_mul ((n : ℝ) * Real.pi / 2 + α * siteCoord L i)
    rw [show 2 * ((n : ℝ) * Real.pi / 2 + α * siteCoord L i) =
        (n : ℝ) * Real.pi + α * (2 * siteCoord L i) by ring, cos_nat_mul_pi_add] at h2
    linarith
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  rw [sum_cos_two_siteCoord (by omega) (Real.sin_pos_of_pos_of_lt_pi hα0 hαpi).ne',
    Nat.cast_sub (by omega : 1 ≤ L)]; push_cast; ring

private theorem sin_ge_two_div_of_mem_Icc {L : ℕ} (hL : 4 ≤ L) {α : ℝ}
    (hlo : Real.pi / ((L : ℝ) - 1) ≤ α) (hhi : α ≤ Real.pi - Real.pi / ((L : ℝ) - 1)) :
    2 / ((L : ℝ) - 1) ≤ Real.sin α := by
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  have hmul : 2 / Real.pi * (Real.pi / ((L : ℝ) - 1)) = 2 / ((L : ℝ) - 1) := by
    have := Real.pi_pos.ne'; field_simp
  by_cases hhalf : α ≤ Real.pi / 2
  · have hj := Real.mul_le_sin (le_trans (div_nonneg Real.pi_pos.le hL1.le) hlo) hhalf
    linarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
  · push Not at hhalf
    have hsub : Real.pi / ((L : ℝ) - 1) ≤ Real.pi - α := by linarith
    have hj := Real.mul_le_sin (le_trans (div_nonneg Real.pi_pos.le hL1.le) hsub) (by linarith)
    rw [Real.sin_pi_sub] at hj
    linarith [mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]

/-- Lower bound `‖f_n‖₂² ≥ (L - 1) / 4` for regular modes `2 ≤ n ≤ L - 2`. -/
theorem norm_sq_hDeltaEigVec_ge_quarter {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n : Fin (L - 1)} (hn : 2 ≤ n.1) :
    ((L : ℝ) - 1) / 4 ≤ ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ ^ 2 := by
  have hn_reg : (2 ≤ n.1 ∧ n.1 ≤ L - 2) ∨ (n.1 = 1 ∧ 1 - 2 / (L : ℝ) < δ) := Or.inl ⟨hn, by omega⟩
  have hmem := hDeltaAlpha_mem hL hδ0 hδ1 hn_reg
  have hα0 := hDeltaAlpha_pos hL hδ0 hδ1 hn_reg
  have hαpi := hDeltaAlpha_lt_pi hL hδ0 hδ1 hn_reg
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hL2 : (0 : ℝ) < (L : ℝ) - 2 := by linarith
  have hlo : Real.pi / ((L : ℝ) - 1) ≤ hDeltaAlpha L δ n.1 := by
    refine le_trans ?_ hmem.1.le; rw [alphaLower_def]
    have h1 : (1 : ℝ) ≤ ((n.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n.1 - 1)
    exact le_trans (div_le_div_of_nonneg_left Real.pi_pos.le hL2 (by linarith))
      ((div_le_div_iff_of_pos_right hL2).mpr (by nlinarith [Real.pi_pos]))
  have hhi : hDeltaAlpha L δ n.1 ≤ Real.pi - Real.pi / ((L : ℝ) - 1) := by
    refine le_trans hmem.2 ?_
    rw [alphaUpper_def, show Real.pi - Real.pi / ((L : ℝ) - 1) =
      ((L : ℝ) - 2) * Real.pi / ((L : ℝ) - 1) by field_simp; ring,
      div_le_div_iff_of_pos_right hL1]
    nlinarith [nat_cast_le_sub_two hL (by omega : n.1 ≤ L - 2), Real.pi_pos]
  have hsin_ge := sin_ge_two_div_of_mem_Icc hL hlo hhi
  have hsin_pos : 0 < Real.sin (hDeltaAlpha L δ n.1) := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  rw [EuclideanSpace.norm_sq_eq, hDeltaEigVec_of_two_le δ hn]
  simp only [Real.norm_eq_abs, sq_abs]; rw [sum_sq_regular_cos hL n.1 hα0 hαpi]
  have habs_term : |(-1 : ℝ) ^ n.1 * Real.sin (((L : ℝ) - 1) * hDeltaAlpha L δ n.1) /
      (2 * Real.sin (hDeltaAlpha L δ n.1))| ≤ ((L : ℝ) - 1) / 4 := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (mul_pos two_pos hsin_pos)]
    have h1 := div_le_div_of_nonneg_right
      (Real.abs_sin_le_one (((L : ℝ) - 1) * hDeltaAlpha L δ n.1)) (mul_pos two_pos hsin_pos).le
    have h4 : 4 / ((L : ℝ) - 1) ≤ 2 * Real.sin (hDeltaAlpha L δ n.1) := by
      rw [show (4 : ℝ) / ((L : ℝ) - 1) = 2 * (2 / ((L : ℝ) - 1)) by ring]; linarith
    have h2 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 4 / ((L : ℝ) - 1)) h4
    have h3 : (1 : ℝ) / (4 / ((L : ℝ) - 1)) = ((L : ℝ) - 1) / 4 := by field_simp
    linarith
  linarith [(abs_le.mp habs_term).1]

/-- Every eigenvector `hDeltaEigVec L δ n` is nonzero. -/
theorem hDeltaEigVec_ne_zero {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (n : Fin (L - 1)) : hDeltaEigVec L δ n ≠ 0 := by
  by_cases h0 : n.1 = 0
  · intro hzero; have hval := congrFun hzero ⟨0, by omega⟩
    rw [hDeltaEigVec_def] at hval; simp only [h0, ↓reduceIte, Pi.zero_apply] at hval
    exact (Real.cosh_pos _).ne' hval
  · by_cases h1 : n.1 = 1
    · have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
      by_cases hle : δ ≤ 1 - 2 / (L : ℝ)
      · intro hzero; have hval := congrFun hzero ⟨L - 2, by omega⟩
        rw [hDeltaEigVec_def] at hval; simp only [h0, ↓reduceIte, Pi.zero_apply] at hval
        simp only [h1, hle, and_self, ↓reduceIte] at hval
        rw [siteCoord_last (by omega : 3 ≤ L)] at hval
        split_ifs at hval with hb0
        · linarith
        · have hβ1pos := lt_of_le_of_ne (hDeltaBeta1_mem hL hδ0 hle).1 (Ne.symm hb0)
          linarith [mul_pos (inv_pos.mpr hβ1pos)
            (Real.sinh_pos_iff.mpr (mul_pos hβ1pos (by linarith : (0 : ℝ) < ((L : ℝ) - 2) / 2)))]
      · push Not at hle; intro hzero; have hval := congrFun hzero ⟨L - 2, by omega⟩
        rw [hDeltaEigVec_def] at hval
        have hnot : ¬ (n.1 = 1 ∧ δ ≤ 1 - 2 / (L : ℝ)) := fun hc ↦ by linarith [hc.2]
        simp only [h0, hnot, ↓reduceIte, Pi.zero_apply] at hval
        rw [h1, Nat.cast_one, one_mul, siteCoord_last (by omega : 3 ≤ L), add_comm,
          Real.cos_add_pi_div_two] at hval
        have hreg : (2 ≤ 1 ∧ 1 ≤ L - 2) ∨ (1 = 1 ∧ 1 - 2 / (L : ℝ) < δ) := Or.inr ⟨rfl, hle⟩
        have hα0 := hDeltaAlpha_pos hL hδ0 hδ1 hreg
        have hαhi := (hDeltaAlpha_mem hL hδ0 hδ1 hreg).2
        have harg_lt : hDeltaAlpha L δ 1 * (((L : ℝ) - 2) / 2) < Real.pi := by
          rw [alphaUpper_def] at hαhi; push_cast at hαhi
          have hle' := mul_le_mul_of_nonneg_right (by simpa using hαhi)
            (by linarith : (0 : ℝ) ≤ ((L : ℝ) - 2) / 2)
          have : Real.pi / ((L : ℝ) - 1) * (((L : ℝ) - 2) / 2) < Real.pi := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < (L : ℝ) - 1)]
            nlinarith [Real.pi_pos]
          linarith
        linarith [Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 (by linarith)) harg_lt]
    · intro hzero
      have hge := norm_sq_hDeltaEigVec_ge_quarter hL hδ0 hδ1 (n := n) (by omega)
      rw [show WithLp.toLp 2 (hDeltaEigVec L δ n) = 0 by rw [hzero]; rfl,
        norm_zero, zero_pow two_ne_zero] at hge
      have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith

private theorem cos_hDeltaAlpha_succ_lt {L k : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ L - 2)
    (hregk : (2 ≤ k ∧ k ≤ L - 2) ∨ (k = 1 ∧ 1 - 2 / (L : ℝ) < δ)) :
    Real.cos (hDeltaAlpha L δ (k + 1)) < Real.cos (hDeltaAlpha L δ k) := by
  have hL2 : (0 : ℝ) < (L : ℝ) - 2 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  have hregk1 : (2 ≤ k + 1 ∧ k + 1 ≤ L - 2) ∨ (k + 1 = 1 ∧ 1 - 2 / (L : ℝ) < δ) :=
    Or.inl ⟨by omega, hk2⟩
  have hαk_0 := hDeltaAlpha_pos hL hδ0 hδ1 hregk
  have hαk1_pi := hDeltaAlpha_lt_pi hL hδ0 hδ1 hregk1
  have hsep : alphaUpper L k < alphaLower L (k + 1) := by
    rw [alphaUpper_def, alphaLower_def, show k + 1 - 1 = k by omega]
    exact div_lt_div_of_pos_left
      (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) hL2 (by linarith)
  have hαlt : hDeltaAlpha L δ k < hDeltaAlpha L δ (k + 1) :=
    lt_of_le_of_lt (hDeltaAlpha_mem hL hδ0 hδ1 hregk).2
      (lt_trans hsep (hDeltaAlpha_mem hL hδ0 hδ1 hregk1).1)
  exact Real.strictAntiOn_cos ⟨hαk_0.le, (lt_trans hαlt hαk1_pi).le⟩
    ⟨(lt_trans hαk_0 hαlt).le, hαk1_pi.le⟩ hαlt

/-- Strict monotonicity of the eigenvalues `λ_0 < λ_1 < ... < λ_{L-2}`. -/
theorem hDeltaEigVal_strictMono {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    StrictMono (hDeltaEigVal L δ) := by
  have hstep : ∀ k : ℕ, (hk : k + 1 < L - 1) →
      hDeltaEigVal L δ ⟨k, by omega⟩ < hDeltaEigVal L δ ⟨k + 1, hk⟩ := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; rw [hDeltaEigVal_def, hDeltaEigVal_def]
      simp only [Nat.reduceAdd, ↓reduceIte, one_ne_zero, true_and]
      by_cases hle : δ ≤ 1 - 2 / (L : ℝ)
      · simp only [hle, ↓reduceIte]
        nlinarith [Real.strictMonoOn_cosh_Ici (hDeltaBeta1_mem hL hδ0 hle).1
          (hDeltaBeta0_mem hL hδ0 hδ1).1 (hDeltaBeta1_lt_hDeltaBeta0 hL hδ0 hle)]
      · simp only [hle, ↓reduceIte]; push Not at hle
        have hreg : (2 ≤ 1 ∧ 1 ≤ L - 2) ∨ (1 = 1 ∧ 1 - 2 / (L : ℝ) < δ) := Or.inr ⟨rfl, hle⟩
        have hα0 := hDeltaAlpha_pos hL hδ0 hδ1 hreg
        have hcos_lt : Real.cos (hDeltaAlpha L δ 1) < 1 := by
          simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
            ⟨hα0.le, (hDeltaAlpha_lt_pi hL hδ0 hδ1 hreg).le⟩ hα0
        nlinarith [Real.one_le_cosh (hDeltaBeta0 L δ)]
    · by_cases hk1 : k = 1
      · subst hk1; rw [hDeltaEigVal_def, hDeltaEigVal_of_two_le δ (by omega : 2 ≤ 1 + 1)]
        simp only [one_ne_zero, ↓reduceIte, true_and, Nat.reduceAdd]
        by_cases hle : δ ≤ 1 - 2 / (L : ℝ)
        · simp only [hle, ↓reduceIte]
          have hreg2 : (2 ≤ 2 ∧ 2 ≤ L - 2) ∨ (2 = 1 ∧ 1 - 2 / (L : ℝ) < δ) :=
            Or.inl ⟨le_rfl, by omega⟩
          have hα2_0 := hDeltaAlpha_pos hL hδ0 hδ1 hreg2
          have hcos_lt : Real.cos (hDeltaAlpha L δ 2) < 1 := by
            simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
              ⟨hα2_0.le, (hDeltaAlpha_lt_pi hL hδ0 hδ1 hreg2).le⟩ hα2_0
          nlinarith [Real.one_le_cosh (hDeltaBeta1 L δ)]
        · simp only [hle, ↓reduceIte]; push Not at hle
          nlinarith [cos_hDeltaAlpha_succ_lt (k := 1) hL hδ0 hδ1 le_rfl (by omega)
            (Or.inr ⟨rfl, hle⟩)]
      · rw [hDeltaEigVal_of_two_le δ (by omega : 2 ≤ k),
          hDeltaEigVal_of_two_le δ (by omega : 2 ≤ k + 1)]
        nlinarith [cos_hDeltaAlpha_succ_lt (k := k) hL hδ0 hδ1 (by omega) (by omega)
          (Or.inl ⟨by omega, by omega⟩)]
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hab : a.1 < b.1)
  have hind : ∀ (d : ℕ) (hd : a.1 + d + 1 < L - 1),
      hDeltaEigVal L δ a < hDeltaEigVal L δ ⟨a.1 + d + 1, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro hd0; simpa using hstep a.1 hd0
    | succ d' ih =>
      intro hds
      rw [show (⟨a.1 + (d' + 1) + 1, hds⟩ : Fin (L - 1)) = ⟨a.1 + d' + 1 + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      exact lt_trans (ih (by omega)) (hstep (a.1 + d' + 1) (by omega))
  rw [show b = ⟨a.1 + d + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hind d (by omega)

/-- Mutual orthogonality of the eigenvectors `f_0, ..., f_{L-2}`. -/
theorem hDeltaEigVec_orthogonal {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n m : Fin (L - 1)} (hnm : n ≠ m) :
    hDeltaEigVec L δ n ⬝ᵥ hDeltaEigVec L δ m = 0 := by
  have h1 : (hDeltaMat L δ *ᵥ hDeltaEigVec L δ n) ⬝ᵥ hDeltaEigVec L δ m =
      hDeltaEigVal L δ n * (hDeltaEigVec L δ n ⬝ᵥ hDeltaEigVec L δ m) := by
    rw [hDeltaEigVec_mulVec hL hδ0 hδ1 n, smul_dotProduct, smul_eq_mul]
  have h2 : hDeltaEigVec L δ n ⬝ᵥ (hDeltaMat L δ *ᵥ hDeltaEigVec L δ m) =
      hDeltaEigVal L δ m * (hDeltaEigVec L δ n ⬝ᵥ hDeltaEigVec L δ m) := by
    rw [hDeltaEigVec_mulVec hL hδ0 hδ1 m, dotProduct_smul, smul_eq_mul]
  have h3 : (hDeltaMat L δ *ᵥ hDeltaEigVec L δ n) ⬝ᵥ hDeltaEigVec L δ m =
      hDeltaEigVec L δ n ⬝ᵥ (hDeltaMat L δ *ᵥ hDeltaEigVec L δ m) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_hDeltaMat L δ).eq]
  have hne := (hDeltaEigVal_strictMono hL hδ0 hδ1).injective.ne hnm
  exact (mul_eq_zero.mp (by linarith :
    (hDeltaEigVal L δ n - hDeltaEigVal L δ m) *
      (hDeltaEigVec L δ n ⬝ᵥ hDeltaEigVec L δ m) = 0)).resolve_left (sub_ne_zero.mpr hne)

/-- Orthonormality of the normalized eigenvectors `f̃_0, ..., f̃_{L-2}` in `EuclideanSpace ℝ`. -/
theorem hDeltaEigVecNorm_orthonormal {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Orthonormal ℝ (hDeltaEigVecNorm L δ) := by
  rw [orthonormal_iff_ite]; intro n m
  have hpos_n : 0 < ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hDeltaEigVec_ne_zero hL hδ0 hδ1 n (congrArg WithLp.ofLp h0)
  rw [hDeltaEigVecNorm_def, hDeltaEigVecNorm_def, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  split_ifs with hnm
  · subst hnm; rw [real_inner_self_eq_norm_sq]; field_simp [hpos_n.ne']
  · have hdot : ⟪WithLp.toLp 2 (hDeltaEigVec L δ n), WithLp.toLp 2 (hDeltaEigVec L δ m)⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_comm, hDeltaEigVec_orthogonal hL hδ0 hδ1 hnm]
    rw [hdot, mul_zero, mul_zero]

/-- Eigenvalue equation for the normalized eigenvectors under `hDeltaOp L δ`. -/
theorem hDeltaOp_hDeltaEigVecNorm {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (n : Fin (L - 1)) :
    hDeltaOp L δ (hDeltaEigVecNorm L δ n) = hDeltaEigVal L δ n • hDeltaEigVecNorm L δ n := by
  rw [hDeltaEigVecNorm_def, map_smul, hDeltaOp_toLp, hDeltaEigVec_mulVec hL hδ0 hδ1 n]
  exact smul_comm (‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖⁻¹ : ℝ) (hDeltaEigVal L δ n)
    (WithLp.toLp 2 (hDeltaEigVec L δ n))

/-- Orthonormal eigenbasis of `EuclideanSpace ℝ (Fin (L - 1))` formed by `hDeltaEigVecNorm`. -/
noncomputable def hDeltaEigBasis {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    OrthonormalBasis (Fin (L - 1)) ℝ (EuclideanSpace ℝ (Fin (L - 1))) :=
  have : Nonempty (Fin (L - 1)) := ⟨⟨0, by omega⟩⟩
  have hon := hDeltaEigVecNorm_orthonormal hL hδ0 hδ1
  OrthonormalBasis.mk hon (le_of_eq (hon.linearIndependent.span_eq_top_of_card_eq_finrank
    (by rw [finrank_euclideanSpace])).symm)

theorem hDeltaEigBasis_apply {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (n : Fin (L - 1)) : hDeltaEigBasis hL hδ0 hδ1 n = hDeltaEigVecNorm L δ n := by
  rw [hDeltaEigBasis, OrthonormalBasis.coe_mk]

/-- Identification of `(isHermitian_hDeltaMat L δ).eigenvaluesInc` with `hDeltaEigVal L δ`. -/
theorem eigenvaluesInc_hDeltaMat_eq {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (i : Fin (Fintype.card (Fin (L - 1)))) :
    (isHermitian_hDeltaMat L δ).eigenvaluesInc i =
      hDeltaEigVal L δ (Fin.cast (Fintype.card_fin (L - 1)) i) := by
  let w := (hDeltaEigBasis hL hδ0 hδ1).reindex
    ((finCongr (Fintype.card_fin (L - 1))).symm.trans Fin.revPerm)
  let μ : Fin (Fintype.card (Fin (L - 1))) → ℝ :=
    fun r ↦ hDeltaEigVal L δ (Fin.cast (Fintype.card_fin (L - 1)) r.rev)
  have hμ : Antitone μ := fun _ _ hrs ↦
    (hDeltaEigVal_strictMono hL hδ0 hδ1).monotone
      (by simpa only [Fin.le_def, Fin.val_cast] using Fin.rev_le_rev.mpr hrs)
  have hw : ∀ r, (hDeltaMat L δ).toEuclideanLin (w r) = μ r • w r := fun r ↦ by
    have hwr : w r = hDeltaEigVecNorm L δ (Fin.cast (Fintype.card_fin (L - 1)) r.rev) := by
      simp [w, hDeltaEigBasis_apply]
    rw [hwr]; simpa [hDeltaOp_def, Matrix.toEuclideanCLM_apply] using
      hDeltaOp_hDeltaEigVecNorm hL hδ0 hδ1 (Fin.cast (Fintype.card_fin (L - 1)) r.rev)
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_hDeltaMat L δ))
    finrank_euclideanSpace w hμ hw
  simpa only [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀, μ,
    Fin.rev_rev] using congrFun heq i.rev

/-- Simplicity of the spectrum of `h_δ`: its ascending eigenvalues are strictly increasing. -/
theorem eigenvaluesInc_hDeltaMat_strictMono {L : ℕ} (hL : 4 ≤ L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    StrictMono (isHermitian_hDeltaMat L δ).eigenvaluesInc := by
  intro i j hij
  rw [eigenvaluesInc_hDeltaMat_eq hL hδ0 hδ1 i, eigenvaluesInc_hDeltaMat_eq hL hδ0 hδ1 j]
  exact hDeltaEigVal_strictMono hL hδ0 hδ1 (Fin.lt_def.mpr hij)

/-- Theorem 3.2 (`thm:spectral_decomposition`): complete spectral decomposition of `h_δ`. -/
theorem thm_spectral_decomposition {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (hDeltaMat L δ).IsSymm ∧
    StrictMono (hDeltaEigVal L δ) ∧
    (∀ n : Fin (L - 1), hDeltaEigVec L δ n ≠ 0) ∧
    (∀ n : Fin (L - 1), hDeltaMat L δ *ᵥ hDeltaEigVec L δ n =
      hDeltaEigVal L δ n • hDeltaEigVec L δ n) ∧
    (∀ {n m : Fin (L - 1)}, n ≠ m → hDeltaEigVec L δ n ⬝ᵥ hDeltaEigVec L δ m = 0) ∧
    (∀ n i : Fin (L - 1), hDeltaEigVec L δ n i.rev = (-1 : ℝ) ^ n.1 * hDeltaEigVec L δ n i) ∧
    (∀ i : Fin (Fintype.card (Fin (L - 1))),
      (isHermitian_hDeltaMat L δ).eigenvaluesInc i =
        hDeltaEigVal L δ (Fin.cast (Fintype.card_fin (L - 1)) i)) :=
  ⟨isSymm_hDeltaMat L δ, hDeltaEigVal_strictMono hL hδ0 hδ1,
   hDeltaEigVec_ne_zero hL hδ0 hδ1, hDeltaEigVec_mulVec hL hδ0 hδ1,
   fun hnm ↦ hDeltaEigVec_orthogonal hL hδ0 hδ1 hnm,
   hDeltaEigVec_rev L δ, eigenvaluesInc_hDeltaMat_eq hL hδ0 hδ1⟩

end SpectralDecomp

/-! ### 4. Propositions 3.3 and 3.4: `ℓ^∞` and Boundary Eigenvector Estimates -/

section EigenvectorBounds

private theorem norm_hDeltaEigVec_ge_half_sqrt {L : ℕ} (hL : 4 ≤ L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {n : Fin (L - 1)} (hn : 2 ≤ n.1) :
    Real.sqrt ((L : ℝ) - 1) / 2 ≤ ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ := by
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  have hsq : (Real.sqrt ((L : ℝ) - 1) / 2) ^ 2 ≤ ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hL1.le]; norm_num
    linarith [norm_sq_hDeltaEigVec_ge_quarter hL hδ0 hδ1 hn]
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq

/-- Proposition 3.3 (`prop:3:8:a`), first part: for `2 ≤ n ≤ L - 2`,
`|f̃_n(X)| ≤ 2 / √(L - 1)`. -/
theorem prop_3_8_a_regular {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n : Fin (L - 1)} (hn : 2 ≤ n.1) (i : Fin (L - 1)) :
    |(hDeltaEigVecNorm L δ n).ofLp i| ≤ 2 / Real.sqrt ((L : ℝ) - 1) := by
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  have hnorm_ge := norm_hDeltaEigVec_ge_half_sqrt hL hδ0 hδ1 hn
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ :=
    lt_of_lt_of_le (by positivity) hnorm_ge
  have hentry : |hDeltaEigVec L δ n i| ≤ 1 := by
    rw [hDeltaEigVec_of_two_le δ hn]; exact Real.abs_cos_le_one _
  rw [abs_hDeltaEigVecNorm_ofLp, div_le_div_iff₀ hnorm_pos (Real.sqrt_pos.mpr hL1)]
  nlinarith [Real.sqrt_nonneg ((L : ℝ) - 1)]

private theorem one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private theorem cosh_abs_eq (x : ℝ) : Real.cosh |x| = Real.cosh x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.cosh_neg]

private theorem sq_div_two_le_cosh_sub_one (x : ℝ) : x ^ 2 / 2 ≤ Real.cosh x - 1 := by
  have hsinh : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := fun u hu ↦ by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (Real.differentiable_sinh.sub differentiable_id).differentiableOn fun t _ ↦ by
        rw [((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).deriv]; linarith [Real.one_le_cosh t]
    have h := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [Pi.sub_apply, id_eq, Real.sinh_zero, sub_zero] at h; linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |x| / 2) (hsinh (|x| / 2) (by positivity)) 2
  have hdouble : Real.cosh (|x|) = 1 + 2 * Real.sinh (|x| / 2) ^ 2 := by
    have h := Real.cosh_add (|x| / 2) (|x| / 2)
    rw [show |x| / 2 + |x| / 2 = |x| by ring] at h; nlinarith [Real.cosh_sq (|x| / 2)]
  rw [← cosh_abs_eq x, hdouble]; rw [div_pow, sq_abs] at hsq; linarith

private theorem sum_siteCoord_sq (L : ℕ) (hL : 2 ≤ L) :
    ∑ i : Fin (L - 1), (siteCoord L i) ^ 2 = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) - 2) / 12 := by
  have hind : ∀ m : ℕ, (∑ k ∈ Finset.range m, ((k : ℝ) + 1 - ((m : ℝ) + 1) / 2) = 0) ∧
      (∑ k ∈ Finset.range m, ((k : ℝ) + 1 - ((m : ℝ) + 1) / 2) ^ 2 =
        ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) / 12) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      refine ⟨by
        rw [Finset.sum_range_succ, Finset.sum_congr rfl fun (k : ℕ) _ ↦
          show ((k : ℝ) + 1 - (((m + 1 : ℕ) : ℝ) + 1) / 2) =
            ((k : ℝ) + 1 - ((m : ℝ) + 1) / 2) - 1 / 2 by push_cast; ring,
          Finset.sum_sub_distrib, ih.1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring, by
        rw [Finset.sum_range_succ, Finset.sum_congr rfl fun (k : ℕ) _ ↦
          show ((k : ℝ) + 1 - (((m + 1 : ℕ) : ℝ) + 1) / 2) ^ 2 =
            ((k : ℝ) + 1 - ((m : ℝ) + 1) / 2) ^ 2 -
              ((k : ℝ) + 1 - ((m : ℝ) + 1) / 2) + 1 / 4 by push_cast; ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, ih.1, ih.2,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring⟩
  have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ L)]; simp
  have hsum : ∑ i : Fin (L - 1), (siteCoord L i) ^ 2 =
      ∑ k ∈ Finset.range (L - 1), ((k : ℝ) + 1 - (((L - 1 : ℕ) : ℝ) + 1) / 2) ^ 2 := by
    simp_rw [siteCoord_def]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (((k : ℝ) + 1) - (L : ℝ) / 2) ^ 2)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcast]; ring
  rw [hsum, (hind (L - 1)).2, hcast]; ring

/-- Proposition 3.3 (`prop:3:8:a`), second part: for any fixed `K : ℤ`, there exist `C` and `L₀`
(depending only on `K`) such that for all `L ≥ L₀` and all `n, X`,
`|f̃_n(X)| ≤ C / √(L - 1)` (where `δ = deltaParam L K`). -/
theorem prop_3_8_a_uniform (K : ℤ) :
    ∃ (C : ℝ) (L₀ : ℕ), 4 ≤ L₀ ∧ ∀ {L : ℕ}, L₀ ≤ L →
      0 < deltaParam L K ∧
      ∀ (n i : Fin (L - 1)),
        |(hDeltaEigVecNorm L (deltaParam L K) n).ofLp i| ≤ C / Real.sqrt ((L : ℝ) - 1) := by
  let C : ℝ := max 5 (Real.cosh (Real.pi * (K.natAbs : ℝ)))
  let L₀ : ℕ := max 4 (4 * K.natAbs ^ 2 + 3 * K.natAbs + 1)
  refine ⟨C, L₀, le_max_left _ _, fun {L} hLge ↦ ?_⟩
  have hL : 4 ≤ L := le_trans (le_max_left _ _) hLge
  have hLbig : 4 * K.natAbs ^ 2 + 3 * K.natAbs + 1 ≤ L := le_trans (le_max_right _ _) hLge
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  set δ : ℝ := deltaParam L K
  have hδ1 : δ ≤ 1 := deltaParam_le_one L K
  have habsK : |(K : ℝ)| = (K.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hsqK : (K : ℝ) ^ 2 = (K.natAbs : ℝ) ^ 2 := by rw [← sq_abs (K : ℝ), habsK]
  have harg_le : |Real.pi * (K : ℝ) / (L : ℝ)| ≤ Real.pi / 3 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hLpos, habsK, div_le_iff₀ hLpos]
    have : 3 * (K.natAbs : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 3 * K.natAbs ≤ L)
    nlinarith [Real.pi_pos]
  have hδ_ge_half : (1 / 2 : ℝ) ≤ δ := by
    rw [show δ = Real.cos (Real.pi * (K : ℝ) / (L : ℝ)) from rfl,
      ← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans harg_le (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ harg_le
  have hδ0 : 0 < δ := by linarith
  have h1subδ : 1 - δ ≤ (Real.pi * (K : ℝ) / (L : ℝ)) ^ 2 / 2 := one_sub_cos_le_half_sq _
  have hδ_gt : 1 - 2 / (L : ℝ) < δ := by
    have hKsq : 4 * (K.natAbs : ℝ) ^ 2 < (L : ℝ) := by
      exact_mod_cast (by omega : 4 * K.natAbs ^ 2 < L)
    have hbound : Real.pi ^ 2 * (K.natAbs : ℝ) ^ 2 < 4 * (L : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (by nlinarith [Real.pi_pos, Real.pi_lt_four] : Real.pi ^ 2 ≤ 16) (sq_nonneg _))
        (by linarith)
    have hnum : (Real.pi * (K : ℝ) / (L : ℝ)) ^ 2 / 2 < 2 / (L : ℝ) := by
      rw [div_pow, mul_pow, hsqK, div_div, div_lt_div_iff₀ (by positivity) hLpos]; nlinarith
    linarith
  refine ⟨hδ0, fun n i ↦ ?_⟩
  by_cases hn0 : n.1 = 0
  · have hnorm_ge : Real.sqrt ((L : ℝ) - 1) ≤ ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ := by
      have hsq : (Real.sqrt ((L : ℝ) - 1)) ^ 2 ≤ ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ ^ 2 := by
        rw [Real.sq_sqrt hL1.le, EuclideanSpace.norm_sq_eq, hDeltaEigVec_def]
        simp only [hn0, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        calc (L : ℝ) - 1 = ∑ _j : Fin (L - 1), (1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
          _ ≤ ∑ j : Fin (L - 1), (Real.cosh (hDeltaBeta0 L δ * siteCoord L j)) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ by
                nlinarith [Real.one_le_cosh (hDeltaBeta0 L δ * siteCoord L j)]
      rw [sq, sq] at hsq; exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq
    have hβ0_mem := hDeltaBeta0_mem hL hδ0 hδ1
    have hcosh_le : Real.cosh (hDeltaBeta0 L δ) ≤ 1 / δ :=
      le_trans (Real.strictMonoOn_cosh_Ici.monotoneOn hβ0_mem.1
        (le_trans hβ0_mem.1 hβ0_mem.2) hβ0_mem.2) (Real.cosh_arcosh ((one_le_div hδ0).mpr hδ1)).le
    have hβ0L : hDeltaBeta0 L δ * ((L : ℝ) / 2) ≤ Real.pi * (K.natAbs : ℝ) := by
      have h2 : 1 / δ - 1 ≤ 2 * (1 - δ) := by rw [div_sub_one hδ0.ne', div_le_iff₀ hδ0]; nlinarith
      have h3 : hDeltaBeta0 L δ ^ 2 ≤ 2 * (Real.pi * (K : ℝ) / (L : ℝ)) ^ 2 := by
        linarith [sq_div_two_le_cosh_sub_one (hDeltaBeta0 L δ)]
      have hmul : (hDeltaBeta0 L δ * (L : ℝ)) ^ 2 ≤ 2 * (Real.pi * (K.natAbs : ℝ)) ^ 2 := by
        have hLne := hLpos.ne'
        calc (hDeltaBeta0 L δ * (L : ℝ)) ^ 2 = hDeltaBeta0 L δ ^ 2 * (L : ℝ) ^ 2 := by ring
          _ ≤ 2 * (Real.pi * (K : ℝ) / (L : ℝ)) ^ 2 * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
          _ = 2 * (Real.pi * (K.natAbs : ℝ)) ^ 2 := by rw [div_pow, mul_pow, hsqK]; field_simp
      have hsq : (hDeltaBeta0 L δ * ((L : ℝ) / 2)) ^ 2 ≤ (Real.pi * (K.natAbs : ℝ)) ^ 2 := by
        nlinarith
      rw [sq, sq] at hsq; exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq
    have harg_bound : |hDeltaBeta0 L δ * siteCoord L i| ≤ Real.pi * (K.natAbs : ℝ) := by
      have hcoord_le : |siteCoord L i| ≤ (L : ℝ) / 2 := by
        rw [siteCoord_def, abs_le]
        have hi2 : (i.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast (by omega : i.1 + 1 ≤ L)
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.1], by linarith⟩
      rw [abs_mul, abs_of_nonneg hβ0_mem.1]
      exact le_trans (mul_le_mul_of_nonneg_left hcoord_le hβ0_mem.1) hβ0L
    have hentry : |hDeltaEigVec L δ n i| ≤ C := by
      rw [hDeltaEigVec_def]; simp only [hn0, ↓reduceIte, abs_of_pos (Real.cosh_pos _)]
      rw [← cosh_abs_eq (hDeltaBeta0 L δ * siteCoord L i)]
      exact le_trans (Real.strictMonoOn_cosh_Ici.monotoneOn (abs_nonneg _)
        (Set.mem_Ici.mpr (by positivity)) harg_bound) (le_max_right _ _)
    rw [abs_hDeltaEigVecNorm_ofLp, div_le_div_iff₀
      (lt_of_lt_of_le (Real.sqrt_pos.mpr hL1) hnorm_ge) (Real.sqrt_pos.mpr hL1)]
    have hC0 : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
    nlinarith [Real.sqrt_nonneg ((L : ℝ) - 1)]
  · by_cases hn1 : n.1 = 1
    · have hreg1 : (2 ≤ 1 ∧ 1 ≤ L - 2) ∨ (1 = 1 ∧ 1 - 2 / (L : ℝ) < δ) := Or.inr ⟨rfl, hδ_gt⟩
      have hα0 := hDeltaAlpha_pos hL hδ0 hδ1 hreg1
      have hαhi : hDeltaAlpha L δ 1 ≤ Real.pi / ((L : ℝ) - 1) := by
        have := (hDeltaAlpha_mem hL hδ0 hδ1 hreg1).2; rw [alphaUpper_def] at this; simpa using this
      have hvec_eq : ∀ j : Fin (L - 1),
          hDeltaEigVec L δ n j = -Real.sin (hDeltaAlpha L δ 1 * siteCoord L j) := fun j ↦ by
        rw [hDeltaEigVec_def]
        have hnot : ¬ (n.1 = 1 ∧ δ ≤ 1 - 2 / (L : ℝ)) := fun hc ↦ by linarith [hc.2]
        simp only [hn0, hnot, ↓reduceIte]; rw [hn1, Nat.cast_one, one_mul, add_comm,
          Real.cos_add_pi_div_two]
      have hcoord_abs : ∀ j : Fin (L - 1), |siteCoord L j| ≤ ((L : ℝ) - 2) / 2 := fun j ↦ by
        rw [siteCoord_def, abs_le]
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) j.1],
          by linarith [nat_cast_le_sub_two hL (by omega : j.1 ≤ L - 2)]⟩
      have hlower_sq : ((L : ℝ) - 1) ^ 3 * (hDeltaAlpha L δ 1) ^ 2 / (6 * Real.pi ^ 2) ≤
          ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, hvec_eq, neg_sq]
        have hpt : ∀ j : Fin (L - 1), (2 / Real.pi * hDeltaAlpha L δ 1) ^ 2 * (siteCoord L j) ^ 2 ≤
              (Real.sin (hDeltaAlpha L δ 1 * siteCoord L j)) ^ 2 := fun j ↦ by
          have hhalf : hDeltaAlpha L δ 1 * |siteCoord L j| ≤ Real.pi / 2 :=
            le_trans (mul_le_mul hαhi (hcoord_abs j) (abs_nonneg _) (by positivity))
              (by rw [div_mul_div_comm, div_le_div_iff₀ (by linarith) two_pos]
                  nlinarith [Real.pi_pos])
          have hsq := pow_le_pow_left₀ (by positivity)
            (Real.mul_le_sin (mul_nonneg hα0.le (abs_nonneg _)) hhalf) 2
          have hsin_sq : (Real.sin (hDeltaAlpha L δ 1 * |siteCoord L j|)) ^ 2 =
              (Real.sin (hDeltaAlpha L δ 1 * siteCoord L j)) ^ 2 := by
            rcases le_total 0 (siteCoord L j) with hs | hs
            · rw [abs_of_nonneg hs]
            · rw [abs_of_nonpos hs, mul_neg, Real.sin_neg, neg_sq]
          rw [hsin_sq, mul_pow, mul_pow, sq_abs] at hsq; linarith
        have hsum_ge := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt j
        rw [← Finset.mul_sum, sum_siteCoord_sq L (by omega)] at hsum_ge
        refine le_trans ?_ hsum_ge
        have heq : (2 / Real.pi * hDeltaAlpha L δ 1) ^ 2 *
            ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) - 2) / 12) =
            ((L : ℝ) * ((L : ℝ) - 2)) * ((L : ℝ) - 1) * (hDeltaAlpha L δ 1) ^ 2 /
              (3 * Real.pi ^ 2) := by field_simp; ring
        rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right
          (by nlinarith : ((L : ℝ) - 1) ^ 2 ≤ 2 * ((L : ℝ) * ((L : ℝ) - 2)))
          (by positivity : 0 ≤ ((L : ℝ) - 1) * (hDeltaAlpha L δ 1) ^ 2 * (3 * Real.pi ^ 2))]
      have hnorm_pos : 0 < ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ :=
        norm_pos_iff.mpr fun h0 ↦ hDeltaEigVec_ne_zero hL hδ0 hδ1 n (congrArg WithLp.ofLp h0)
      have hupper : |hDeltaEigVec L δ n i| ≤ hDeltaAlpha L δ 1 * (((L : ℝ) - 1) / 2) := by
        rw [hvec_eq i, abs_neg]; refine le_trans Real.abs_sin_le_abs ?_
        rw [abs_mul, abs_of_pos hα0]; nlinarith [hcoord_abs i]
      rw [abs_hDeltaEigVecNorm_ofLp, div_le_div_iff₀ hnorm_pos (Real.sqrt_pos.mpr hL1)]
      have hsq_goal : (|hDeltaEigVec L δ n i| * Real.sqrt ((L : ℝ) - 1)) ^ 2 ≤
          (5 * ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hL1.le]
        have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hupper 2) hL1.le
        have hcoeff : (1 / 4 : ℝ) ≤ 25 / (6 * Real.pi ^ 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith [Real.pi_pos, Real.pi_lt_four]
        have h2 := mul_le_mul_of_nonneg_right hcoeff
          (by positivity : 0 ≤ ((L : ℝ) - 1) ^ 3 * (hDeltaAlpha L δ 1) ^ 2)
        have h3 : (hDeltaAlpha L δ 1 * (((L : ℝ) - 1) / 2)) ^ 2 * ((L : ℝ) - 1) =
            (1 / 4 : ℝ) * (((L : ℝ) - 1) ^ 3 * (hDeltaAlpha L δ 1) ^ 2) := by ring
        have h4 : 25 / (6 * Real.pi ^ 2) * (((L : ℝ) - 1) ^ 3 * (hDeltaAlpha L δ 1) ^ 2) =
            5 ^ 2 * (((L : ℝ) - 1) ^ 3 * (hDeltaAlpha L δ 1) ^ 2 / (6 * Real.pi ^ 2)) := by ring
        linarith
      rw [sq, sq] at hsq_goal
      nlinarith [nonneg_le_nonneg_of_sq_le_sq (by positivity) hsq_goal,
        le_max_left 5 (Real.cosh (Real.pi * (K.natAbs : ℝ)))]
    · exact le_trans (prop_3_8_a_regular hL hδ0 hδ1 (by omega) i)
        (div_le_div_of_nonneg_right (le_trans (by norm_num) (le_max_left _ _)) (Real.sqrt_nonneg _))

/-- Proposition 3.4 (`prop:3:8:b`): boundary-site estimate at `X = 1` (index `0`) for
`2 ≤ n ≤ L - 2`: `|f̃_n(1)| ≤ (L - 1 - n) π / (L - 1)^(3/2)`. -/
theorem prop_3_8_b {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {n : Fin (L - 1)} (hn : 2 ≤ n.1) :
    |(hDeltaEigVecNorm L δ n).ofLp ⟨0, by omega⟩| ≤
      ((L : ℝ) - 1 - (n.1 : ℝ)) * Real.pi / ((L : ℝ) - 1) ^ (3 / 2 : ℝ) := by
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hL2 : (0 : ℝ) < (L : ℝ) - 2 := by linarith
  have hmem := hDeltaAlpha_mem hL hδ0 hδ1 (Or.inl ⟨hn, by omega⟩)
  have hnorm_ge := norm_hDeltaEigVec_ge_half_sqrt hL hδ0 hδ1 hn
  let θ : ℝ := hDeltaAlpha L δ n.1 * (((L : ℝ) - 2) / 2) - (n.1 : ℝ) * Real.pi / 2
  have hθ_lo : -(Real.pi / 2) ≤ θ := by
    have hlo := hmem.1.le
    rw [alphaLower_def, Nat.cast_sub (by omega : 1 ≤ n.1), Nat.cast_one] at hlo
    have := mul_le_mul_of_nonneg_right hlo (by linarith : (0 : ℝ) ≤ ((L : ℝ) - 2) / 2)
    have : (((n.1 : ℝ) - 1) * Real.pi / ((L : ℝ) - 2)) * (((L : ℝ) - 2) / 2) =
        ((n.1 : ℝ) - 1) * Real.pi / 2 := by field_simp
    simp only [θ]; linarith
  have hθ_hi : θ ≤ -((n.1 : ℝ) * Real.pi / (2 * ((L : ℝ) - 1))) := by
    have hhi := hmem.2; rw [alphaUpper_def] at hhi
    have := mul_le_mul_of_nonneg_right hhi (by linarith : (0 : ℝ) ≤ ((L : ℝ) - 2) / 2)
    have : ((n.1 : ℝ) * Real.pi / ((L : ℝ) - 1)) * (((L : ℝ) - 2) / 2) -
        (n.1 : ℝ) * Real.pi / 2 = -((n.1 : ℝ) * Real.pi / (2 * ((L : ℝ) - 1))) := by
      field_simp; ring
    simp only [θ]; linarith
  have hφ_pos : 0 ≤ (n.1 : ℝ) * Real.pi / (2 * ((L : ℝ) - 1)) := by positivity
  have hφ_le : (n.1 : ℝ) * Real.pi / (2 * ((L : ℝ) - 1)) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]
    nlinarith [nat_cast_le_sub_one hL (by omega : n.1 ≤ L - 1), Real.pi_pos]
  have hentry : |hDeltaEigVec L δ n ⟨0, by omega⟩| ≤
      ((L : ℝ) - 1 - (n.1 : ℝ)) * Real.pi / (2 * ((L : ℝ) - 1)) := by
    have hvec0 : hDeltaEigVec L δ n ⟨0, by omega⟩ = Real.cos θ := by
      rw [hDeltaEigVec_of_two_le δ hn]; dsimp only
      rw [siteCoord_zero (by omega : 3 ≤ L), ← Real.cos_neg]; congr 1; simp only [θ]; ring
    rw [hvec0, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨hθ_lo, by linarith⟩)]
    have h1 : Real.cos θ ≤ Real.cos ((n.1 : ℝ) * Real.pi / (2 * ((L : ℝ) - 1))) := by
      rw [← Real.cos_neg θ]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hφ_pos, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
    have := (Real.sin_pi_div_two_sub ((n.1 : ℝ) * Real.pi / (2 * ((L : ℝ) - 1)))).symm
    have := Real.sin_le (by linarith : 0 ≤ Real.pi / 2 - (n.1 : ℝ) * Real.pi / (2 * ((L : ℝ) - 1)))
    have : Real.pi / 2 - (n.1 : ℝ) * Real.pi / (2 * ((L : ℝ) - 1)) =
        ((L : ℝ) - 1 - (n.1 : ℝ)) * Real.pi / (2 * ((L : ℝ) - 1)) := by field_simp
    linarith
  have hrpow : ((L : ℝ) - 1) ^ (3 / 2 : ℝ) = ((L : ℝ) - 1) * Real.sqrt ((L : ℝ) - 1) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hL1, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [abs_hDeltaEigVecNorm_ofLp, hrpow, div_le_div_iff₀
    (lt_of_lt_of_le (by positivity) hnorm_ge) (mul_pos hL1 (Real.sqrt_pos.mpr hL1))]
  have hnum_nn : 0 ≤ ((L : ℝ) - 1 - (n.1 : ℝ)) * Real.pi :=
    mul_nonneg (by linarith [nat_cast_le_sub_one hL (by omega : n.1 ≤ L - 1)]) Real.pi_pos.le
  calc |hDeltaEigVec L δ n ⟨0, by omega⟩| * (((L : ℝ) - 1) * Real.sqrt ((L : ℝ) - 1))
      ≤ (((L : ℝ) - 1 - (n.1 : ℝ)) * Real.pi / (2 * ((L : ℝ) - 1))) *
          (((L : ℝ) - 1) * Real.sqrt ((L : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hentry (by positivity)
    _ = ((L : ℝ) - 1 - (n.1 : ℝ)) * Real.pi * (Real.sqrt ((L : ℝ) - 1) / 2) := by field_simp
    _ ≤ ((L : ℝ) - 1 - (n.1 : ℝ)) * Real.pi * ‖WithLp.toLp 2 (hDeltaEigVec L δ n)‖ :=
        mul_le_mul_of_nonneg_left hnorm_ge hnum_nn

end EigenvectorBounds

/-! ### 5. Proposition 3.5: Comparison of Exact Eigenvalues with `E_n` -/

section EigenvalueComparison

/-- Approximate free-pair eigenvalue `E_n = 2 - 2 δ cos(n π / (L - 1))` (Proposition 3.5). -/
noncomputable def approxEigVal (L : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  2 - 2 * δ * Real.cos ((n : ℝ) * Real.pi / ((L : ℝ) - 1))
theorem approxEigVal_def (L : ℕ) (δ : ℝ) (n : ℕ) :
    approxEigVal L δ n = 2 - 2 * δ * Real.cos ((n : ℝ) * Real.pi / ((L : ℝ) - 1)) := by rfl

/-- Scale factor `E_n' = (4 π / (L - 1)) δ sin(n π / (L - 1))` (Proposition 3.5). -/
noncomputable def approxEigValDeriv (L : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  4 * Real.pi / ((L : ℝ) - 1) * δ * Real.sin ((n : ℝ) * Real.pi / ((L : ℝ) - 1))
theorem approxEigValDeriv_def (L : ℕ) (δ : ℝ) (n : ℕ) :
    approxEigValDeriv L δ n =
      4 * Real.pi / ((L : ℝ) - 1) * δ * Real.sin ((n : ℝ) * Real.pi / ((L : ℝ) - 1)) := by rfl

theorem approxEigValDeriv_pos {L n : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ)
    (hn1 : 1 ≤ n) (hn2 : n ≤ L - 2) : 0 < approxEigValDeriv L δ n := by
  rw [approxEigValDeriv_def]
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by have : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
  have hsin : 0 < Real.sin ((n : ℝ) * Real.pi / ((L : ℝ) - 1)) :=
    Real.sin_pos_of_pos_of_lt_pi
      (by have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
      (by rw [div_lt_iff₀ hL1]; nlinarith [nat_cast_lt_sub_one hL (by omega : n < L - 1),
        Real.pi_pos])
  positivity

/-- Proposition 3.5 (`prop:hdeltaeigenvaluescomparison`): for `2 ≤ n ≤ L - 2`,
`|λ_n - E_n| ≤ E_n'`. -/
theorem prop_hdelta_eigenvalues_comparison {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {n : Fin (L - 1)} (hn : 2 ≤ n.1) :
    |hDeltaEigVal L δ n - approxEigVal L δ n.1| ≤ approxEigValDeriv L δ n.1 := by
  have hLreal : (4 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
  have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hL2 : (0 : ℝ) < (L : ℝ) - 2 := by linarith
  have hn_reg : (2 ≤ n.1 ∧ n.1 ≤ L - 2) ∨ (n.1 = 1 ∧ 1 - 2 / (L : ℝ) < δ) := Or.inl ⟨hn, by omega⟩
  have hmem := hDeltaAlpha_mem hL hδ0 hδ1 hn_reg
  have hα0 := hDeltaAlpha_pos hL hδ0 hδ1 hn_reg
  set α := hDeltaAlpha L δ n.1
  set αp := alphaUpper L n.1
  set αm := alphaLower L n.1
  have hαp_lt_pi : αp < Real.pi := by
    rw [show αp = (n.1 : ℝ) * Real.pi / ((L : ℝ) - 1) from rfl, div_lt_iff₀ hL1]
    nlinarith [nat_cast_lt_sub_one hL n.2, Real.pi_pos]
  have hgap : αp - αm ≤ Real.pi / ((L : ℝ) - 1) := by
    rw [show αp - αm = ((L : ℝ) - 1 - (n.1 : ℝ)) * Real.pi / (((L : ℝ) - 1) * ((L : ℝ) - 2))
      from alphaUpper_sub_alphaLower hL (by omega), div_le_div_iff₀ (mul_pos hL1 hL2) hL1]
    have hn2 : (2 : ℝ) ≤ (n.1 : ℝ) := by exact_mod_cast hn
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) - 1 - (n.1 : ℝ) ≤ (L : ℝ) - 2)
      Real.pi_pos.le
    nlinarith [mul_le_mul_of_nonneg_right h1 hL1.le]
  have hdiff_eq : hDeltaEigVal L δ n - approxEigVal L δ n.1 =
      -4 * δ * Real.sin ((αp + α) / 2) * Real.sin ((αp - α) / 2) := by
    rw [hDeltaEigVal_of_two_le δ hn, approxEigVal_def]
    have hcs : Real.cos αp - Real.cos α =
        -2 * Real.sin ((αp + α) / 2) * Real.sin ((αp - α) / 2) := by
      have h1' := Real.cos_add ((αp + α) / 2) ((αp - α) / 2)
      have h2' := Real.cos_sub ((αp + α) / 2) ((αp - α) / 2)
      rw [show (αp + α) / 2 + (αp - α) / 2 = αp by ring] at h1'
      rw [show (αp + α) / 2 - (αp - α) / 2 = α by ring] at h2'; linarith
    have := congrArg (2 * δ * ·) hcs
    change 2 - 2 * δ * Real.cos α - (2 - 2 * δ * Real.cos αp) = _; linarith
  have hsin_mid_pos : 0 < Real.sin ((αp + α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem.2])
      (by linarith [hDeltaAlpha_lt_pi hL hδ0 hδ1 hn_reg])
  have hsin_mid_le : Real.sin ((αp + α) / 2) ≤ 2 * Real.sin αp := by
    by_cases hhalf : αp ≤ Real.pi / 2
    · have := Real.strictMonoOn_sin.monotoneOn (a := (αp + α) / 2) (b := αp)
        ⟨by linarith [Real.pi_pos, hα0, hmem.2], by linarith [hmem.2]⟩
        ⟨by linarith [Real.pi_pos, hα0, hmem.2], hhalf⟩ (by linarith [hmem.2])
      linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hα0 hmem.2) hαp_lt_pi]
    · push Not at hhalf
      have hlip := Real.abs_sin_sub_sin_le ((αp + α) / 2) αp
      have hdist : |(αp + α) / 2 - αp| ≤ αp - αm :=
        abs_le.mpr ⟨by linarith [hmem.1, hmem.2], by linarith [hmem.1, hmem.2]⟩
      have hsin_lower : αp - αm ≤ Real.sin αp := by
        have hj := Real.mul_le_sin (by linarith : 0 ≤ Real.pi - αp) (by linarith)
        rw [Real.sin_pi_sub, show 2 / Real.pi * (Real.pi - αp) =
            2 * ((L : ℝ) - 1 - (n.1 : ℝ)) / ((L : ℝ) - 1) by
          rw [show αp = (n.1 : ℝ) * Real.pi / ((L : ℝ) - 1) from rfl]
          have := Real.pi_pos.ne'; field_simp] at hj
        rw [show αp - αm = ((L : ℝ) - 1 - (n.1 : ℝ)) * Real.pi / (((L : ℝ) - 1) * ((L : ℝ) - 2))
          from alphaUpper_sub_alphaLower hL (by omega)]
        refine le_trans ?_ hj; rw [div_le_div_iff₀ (mul_pos hL1 hL2) hL1]
        have h1 := mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_four] :
          Real.pi ≤ 2 * ((L : ℝ) - 2))
          (by linarith [nat_cast_le_sub_one hL (by omega : n.1 ≤ L - 1)] :
            0 ≤ (L : ℝ) - 1 - (n.1 : ℝ))
        nlinarith [mul_le_mul_of_nonneg_right h1 hL1.le]
      linarith [(abs_le.mp hlip).2]
  rw [hdiff_eq, approxEigValDeriv_def, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hδ0, abs_of_pos hsin_mid_pos]
  have hsin_diff : |Real.sin ((αp - α) / 2)| ≤ (αp - αm) / 2 :=
    le_trans Real.abs_sin_le_abs (by rw [abs_of_nonneg (by linarith [hmem.2])]; linarith [hmem.1])
  calc 4 * δ * Real.sin ((αp + α) / 2) * |Real.sin ((αp - α) / 2)|
      ≤ 4 * δ * Real.sin ((αp + α) / 2) * (Real.pi / ((L : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 4 * δ * (2 * Real.sin αp) * (Real.pi / ((L : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_mid_le (by positivity))
          (by positivity)
    _ = 4 * Real.pi / ((L : ℝ) - 1) * δ * Real.sin ((n.1 : ℝ) * Real.pi / ((L : ℝ) - 1)) := by
        change 4 * δ * (2 * Real.sin ((n.1 : ℝ) * Real.pi / ((L : ℝ) - 1))) *
          (Real.pi / ((L : ℝ) - 1) / 2) = _; ring

/-- Ratio form of Proposition 3.5 (`prop:hdeltaeigenvaluescomparison`):
`|(λ_n - E_n) / E_n'| ≤ 1` for `2 ≤ n ≤ L - 2`. -/
theorem prop_hdelta_eigenvalues_comparison_div {L : ℕ} (hL : 4 ≤ L) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {n : Fin (L - 1)} (hn : 2 ≤ n.1) :
    |(hDeltaEigVal L δ n - approxEigVal L δ n.1) / approxEigValDeriv L δ n.1| ≤ 1 := by
  have hpos := approxEigValDeriv_pos hL hδ0 (n := n.1) (by omega) (by omega)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  exact prop_hdelta_eigenvalues_comparison hL hδ0 hδ1 hn

end EigenvalueComparison

end Papers.arxiv_2610_17883
